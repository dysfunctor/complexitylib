/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg.BitSlice
import CslibFrontier.Tactic.Realize

/-!
# Arbitrary-Bit-Offset Bitstream Access on the Word RAM

This module builds arbitrary-bit-offset bitstream reads and writes (`readBitsAt`, `writeBitsAt`)
over `BitPackedArray.readBitSlice` and `BitPackedArray.writeBitSlice`, together with parameter-free
(`¬ReadsWidth`) `Memory.Prog` primitives (`readBitsAtGenProg`, `writeBitsAtGenProg`), their
`Memory.FramedTriple` specifications, and `Realizes .exact` certificates toward `#5349`
([LiLiangYuZhou2024], Sections 3.4 and 5.2, intermediate step). The bitstream-level `Memory.Prog`
wrappers and pure bit-interval frame lemmas are original formalization infrastructure over
`BitPackedArray`.

## Supported field width and bounds contract

* **Supported accessible field width (`k ≤ w`)**: `readBitsAt` and `writeBitsAt` access at most
  the two consecutive `w`-bit words `base + bitPos / w` and `base + bitPos / w + 1`. Any field of
  width `k ≤ w` at arbitrary bit offset `bitPos` lies inside those two words, and `BitAccessPre`
  enforces `a.width ≤ w`. When `k > w`, bits beyond those two words are not read: for example, on
  `8`-bit words `[0, 0, 1]` at offset `bitPos = 7` and width `k = 16`, `readBitsAt` reads only
  words `0` and `1` and returns `0`, whereas the logical `16`-bit slice across words `0..2` is
  `512`.
* **Padded-block word access bound vs. caller's logical end-of-stream bound**: allocating
  `packedWords totalBits 1 w = (totalBits + w - 1) / w + 2` words (ceiling division plus `2`,
  e.g., `totalBits = 9, w = 8` gives `4`) pads the end of the block so that whenever
  `0 < w` and `bitPos < totalBits`, both accessed words satisfy
  `bitPos / w + 1 < packedWords totalBits 1 w` (and lie below `s.frontier` when
  `base + packedWords totalBits 1 w ≤ s.frontier`). Thus `bitPos < totalBits` is only the
  padded-block word access bound keeping both touched words inside the allocated block; callers
  that want writes to stay strictly within `[0, totalBits)` without modifying trailing padding bits
  must separately maintain the logical end-of-stream bound `bitPos + k ≤ totalBits`.

## Main definitions

* `readBitsAt`, `writeBitsAt`: pure two-word bit-field read and write (supported for `k ≤ w`) at
  global bit offset `bitPos` inside a `packedWords totalBits 1 w`-word bitstream.
* `BitAccess`, `BitAccessPre`, `readBitsAtGenProg`, `writeBitsAtGenProg`: register record, safety
  domain (`a.width ≤ w` plus padded-block word access bound), and parameter-free `Memory.Prog`
  bitstream operations.

## Main results

* `readBitsAt_writeBitsAt_of_disjoint`, `Memory.WellFormed.writeBitsAt`, `readBitsAt_congr`,
  `readBitsAt_congr_of_add_le`, `readBitsAt_congr_ge`, `writeBitsAt_outside`,
  `pos_of_packedWords_le`: pure bitstream disjoint-preservation, well-formedness preservation,
  padded-block and lower-bounded congruence/word-frame, and positive word-width laws.
* `clientResult_readBitsAtGenProg`, `clientState_readBitsAtGenProg`,
  `memoryCost_readBitsAtGenProg`, `clientState_writeBitsAtGenProg`,
  `memoryCost_writeBitsAtGenProg`: `Memory.Prog` result, state, and cost equations for the opaque
  bitstream primitives.
* `readBitsAtGenProg_framedTriple`, `readBitsAtGenProg_framedTriple_bind`,
  `writeBitsAtGenProg_framedTriple`, `writeBitsAtGenProg_framedTriple_unit`: `Memory.FramedTriple`
  specifications of `readBitsAtGenProg` and `writeBitsAtGenProg`.
* `realizesBounded_readBitsAtGen`, `realizesBounded_writeBitsAtGen`: uniform parameter-free
  frontier-bounded `RealizesBounded .exact` certificates with zero residual local work.
* `realizes_readBitsAtGen`, `realizes_writeBitsAtGen`: uniform parameter-free `Realizes .exact`
  certificates with zero residual local work.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

private theorem div_add_one_lt_packedWords_one {totalBits w bitPos : ℕ} (hw : 0 < w)
    (hpos : bitPos < totalBits) :
    bitPos / w + 1 < packedWords totalBits 1 w := by
  have h := wordOffset_add_one_lt_packedWords (k := 1) hw hpos
  rwa [wordOffset_eq_mul_div hw, Nat.mul_one] at h

/-- Read a `k`-bit field (supported for `k ≤ w`) starting at global bit offset `bitPos` from at most
the two consecutive `w`-bit words `base + bitPos / w` and `base + bitPos / w + 1`. When `k > w`,
bits beyond those two words are not read (e.g., on `8`-bit words `[0, 0, 1]`, offset `7` and width
`16` returns `0` rather than the three-word logical slice `512`). -/
@[expose] def readBitsAt (base bitPos k w : ℕ) (mem : ℕ → ℕ) : ℕ :=
  readBitSlice base (bitPos / w) (bitPos % w) k w mem

/-- Write `val < 2 ^ k` into a `k`-bit field (uniform two-word contract: `k ≤ w`) starting at
global bit offset `bitPos`, modifying only the two consecutive `w`-bit words `base + bitPos / w`
and `base + bitPos / w + 1`. Bits above `min k (w - bitPos % w)` are placed into word
`base + bitPos / w + 1` rather than spilling into later words; the exact per-offset threshold for
word-boundedness (`< 2 ^ w`) is `k - min k (w - bitPos % w) ≤ w`, for which `k ≤ w` is the uniform
contract (see `writeBitsAt_lt_two_pow`). -/
@[expose] def writeBitsAt (base bitPos k w : ℕ) (mem : ℕ → ℕ) (val : ℕ) : ℕ → ℕ :=
  writeBitSlice base (bitPos / w) (bitPos % w) k w mem val

/-- Every value returned by `readBitsAt base bitPos k w mem` satisfies `< 2 ^ k`. -/
theorem readBitsAt_lt (base bitPos k w : ℕ) (mem : ℕ → ℕ) :
    readBitsAt base bitPos k w mem < 2 ^ k :=
  readBitSlice_lt _ _ _ _ _ _

/-- Reading back `k` bits immediately after `writeBitsAt` of `val < 2 ^ k` at the same offset gives
`val` (holds for all `k` in the pure two-word `ℕ` model; Word-RAM usage requires `k ≤ w`). -/
theorem readBitsAt_writeBitsAt_self (base bitPos k w : ℕ) (mem : ℕ → ℕ) {val : ℕ}
    (hval : val < 2 ^ k) :
    readBitsAt base bitPos k w (writeBitsAt base bitPos k w mem val) = val :=
  readBitSlice_writeBitSlice_self _ _ _ _ _ _ hval

/-- Writing `[bitPos, bitPos + k)` preserves `readBitsAt` on any disjoint interval
`[bitPos', bitPos' + k')` (in the pure two-word `ℕ` model; Word-RAM usage requires `k, k' ≤ w`). -/
theorem readBitsAt_writeBitsAt_of_disjoint {base bitPos k bitPos' k' w : ℕ}
    (hw : 0 < w) (hdisj : bitPos + k ≤ bitPos' ∨ bitPos' + k' ≤ bitPos)
    (mem : ℕ → ℕ) (val : ℕ) :
    readBitsAt base bitPos' k' w (writeBitsAt base bitPos k w mem val) =
      readBitsAt base bitPos' k' w mem := by
  refine readBitSlice_writeBitSlice_of_disjoint (Nat.mod_lt _ hw) (Nat.mod_lt _ hw) ?_ mem val
  have h1 : bitPos / w * w + bitPos % w = bitPos := by rw [Nat.mul_comm, Nat.div_add_mod]
  have h2 : bitPos' / w * w + bitPos' % w = bitPos' := by rw [Nat.mul_comm, Nat.div_add_mod]
  rwa [h1, h2]

/-- Under the padded-block word access bound `bitPos < totalBits` (with `0 < w`), `writeBitsAt`
only touches words `base + bitPos / w` and `base + bitPos / w + 1`, leaving all words outside
`[base, base + packedWords totalBits 1 w)` unchanged. Here `bitPos < totalBits` bounds word-block
access rather than a caller's logical end-of-stream bound `bitPos + k ≤ totalBits`. -/
theorem writeBitsAt_outside {base totalBits bitPos k w : ℕ} (hw : 0 < w)
    (hpos : bitPos < totalBits) (mem : ℕ → ℕ) (val : ℕ) {addr : ℕ}
    (haddr : ¬(base ≤ addr ∧ addr < base + packedWords totalBits 1 w)) :
    writeBitsAt base bitPos k w mem val addr = mem addr := by
  have hlt := div_add_one_lt_packedWords_one hw hpos
  unfold writeBitsAt
  generalize bitPos / w = wOff at hlt ⊢
  exact writeBitSlice_outside (by omega) (by omega)

/-- Within the supported field width `k ≤ w`, `writeBitsAt` preserves word-boundedness (`< 2 ^ w`)
at every address. -/
theorem writeBitsAt_lt_two_pow {base bitPos k w : ℕ} (hkw : k ≤ w) {mem : ℕ → ℕ}
    (hmem : ∀ addr, mem addr < 2 ^ w) (val addr : ℕ) :
    writeBitsAt base bitPos k w mem val addr < 2 ^ w :=
  writeBitSlice_lt_two_pow hkw hmem val addr

/-- Updating a memory state with `writeBitsAt` of field width `k ≤ w` preserves
`Memory.WellFormed w`. -/
theorem _root_.Cslib.DataStructure.Memory.WellFormed.writeBitsAt {w base bitPos k : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed w s) (hkw : k ≤ w) (val : ℕ) :
    Memory.WellFormed w { s with mem := writeBitsAt base bitPos k w s.mem val } :=
  ⟨hwf.frontier_fits, writeBitsAt_lt_two_pow hkw hwf.mem_fits val⟩

/-- Under the padded-block word access bound `pos < totalBits` (with `0 < w`), `readBitsAt`
depends only on words in `[base, base + packedWords totalBits 1 w)`. -/
theorem readBitsAt_congr {base pos k w totalBits : ℕ} {mem mem' : ℕ → ℕ}
    (hw : 0 < w) (hpos : pos < totalBits)
    (heq : ∀ a, base ≤ a → a < base + packedWords totalBits 1 w → mem' a = mem a) :
    readBitsAt base pos k w mem' = readBitsAt base pos k w mem := by
  have hlt := div_add_one_lt_packedWords_one hw hpos
  unfold readBitsAt
  generalize pos / w = wOff at hlt ⊢
  exact readBitSlice_congr (heq _ (by omega) (by omega)) (heq _ (by omega) (by omega))

/-- Under the logical end-of-stream bound `pos + k ≤ totalBits` (with `0 < w`), `readBitsAt`
depends only on words in `[base, base + packedWords totalBits 1 w)`, including at `k = 0`. -/
theorem readBitsAt_congr_of_add_le {base pos k w totalBits : ℕ} {mem mem' : ℕ → ℕ}
    (hw : 0 < w) (hbd : pos + k ≤ totalBits)
    (heq : ∀ a, base ≤ a → a < base + packedWords totalBits 1 w → mem' a = mem a) :
    readBitsAt base pos k w mem' = readBitsAt base pos k w mem := by
  by_cases hk0 : k = 0
  · subst hk0
    have hL := readBitsAt_lt base pos 0 w mem'
    have hR := readBitsAt_lt base pos 0 w mem
    rw [pow_zero] at hL hR
    omega
  · exact readBitsAt_congr hw (by omega) heq

/-- `readBitsAt` depends only on memory words at or above `sb`. -/
theorem readBitsAt_congr_ge {sb off width w : ℕ} {mem' mem : ℕ → ℕ}
    (heq : ∀ a, sb ≤ a → mem' a = mem a) :
    readBitsAt sb off width w mem' = readBitsAt sb off width w mem :=
  readBitSlice_congr (heq _ (Nat.le_add_right _ _))
    (heq _ ((Nat.le_add_right _ _).trans (Nat.le_succ _)))

/-- A well-formed state whose frontier accommodates a `packedWords totalBits 1 w`-word block
necessarily has positive word width `0 < w`. -/
theorem pos_of_packedWords_le {w base totalBits : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hfr : base + packedWords totalBits 1 w ≤ s.frontier) :
    0 < w := by
  have hlt : 2 < 2 ^ w :=
    lt_of_le_of_lt ((Nat.le_add_left 2 _).trans ((Nat.le_add_left _ base).trans hfr))
      hwf.frontier_fits
  exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hlt

/-- Register argument record `(base, bitPos, width, wordBits)` for bitstream reads and writes. -/
structure BitAccess where
  /-- Base word address of the bitstream. -/
  base : ℕ
  /-- Global bit offset from `base`. -/
  bitPos : ℕ
  /-- Field bit-width `k` (supported contract: `width ≤ wordBits`). -/
  width : ℕ
  /-- Machine word width `w`. -/
  wordBits : ℕ
  deriving DecidableEq

/-- Faithful four-word encoding of `BitAccess`. -/
@[expose] def encBitAccess : BitAccess ↪ (Fin 4 → ℕ) where
  toFun a
    | ⟨0, _⟩ => a.base
    | ⟨1, _⟩ => a.bitPos
    | ⟨2, _⟩ => a.width
    | ⟨3, _⟩ => a.wordBits
  inj' a b h := by
    rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
    have h0 : a0 = b0 := congrFun h ⟨0, by decide⟩
    have h1 : a1 = b1 := congrFun h ⟨1, by decide⟩
    have h2 : a2 = b2 := congrFun h ⟨2, by decide⟩
    have h3 : a3 = b3 := congrFun h ⟨3, by decide⟩
    subst h0 h1 h2 h3; rfl

instance : WordEncoding BitAccess := ⟨4, encBitAccess⟩

/-- Safety domain for `readBitsAtGenProg` and `writeBitsAtGenProg`: enforces the supported field
width `a.width ≤ w` and the padded-block word access bound `a.bitPos < totalBits` with
`a.base + packedWords totalBits 1 w ≤ s.frontier` (callers enforce any tighter logical
end-of-stream bound `a.bitPos + a.width ≤ totalBits` separately). -/
@[expose] def BitAccessPre (w : ℕ) (a : BitAccess) (s : Memory.State) : Prop :=
  ∃ totalBits,
    a.wordBits = w ∧ 0 < w ∧ a.width ≤ w ∧ a.bitPos < totalBits ∧
    a.base + packedWords totalBits 1 w ≤ s.frontier

/-- Parameter-free `Memory.Prog` reading `a.width` bits (supported for `a.width ≤ a.wordBits`) at
`a.bitPos` from the two consecutive words `a.base + a.bitPos / a.wordBits` and `+ 1`. -/
def readBitsAtGenProg (a : BitAccess) : Memory.Prog ℕ :=
  readBitSliceGenProg ((a.base, (a.bitPos / a.wordBits, a.bitPos % a.wordBits)),
    (a.width, a.wordBits))

/-- Parameter-free `Memory.Prog` writing `val` into `a.width` bits (supported for
`a.width ≤ a.wordBits`) at `a.bitPos` across the two consecutive words
`a.base + a.bitPos / a.wordBits` and `+ 1`. -/
def writeBitsAtGenProg : BitAccess × ℕ → Memory.Prog Unit
  | (a, val) =>
    writeBitSliceGenProg (((a.base, (a.bitPos / a.wordBits, a.bitPos % a.wordBits)),
      (a.width, a.wordBits)), val)

/-- `readBitsAtGenProg` returns `readBitsAt a.base a.bitPos a.width a.wordBits s.mem`. -/
@[simp] theorem clientResult_readBitsAtGenProg (a : BitAccess) (s : Memory.State) :
    (Memory.spec 0).clientResult s (readBitsAtGenProg a) =
      readBitsAt a.base a.bitPos a.width a.wordBits s.mem :=
  clientResult_readBitSliceGenProg a.base (a.bitPos / a.wordBits) (a.bitPos % a.wordBits)
    a.width a.wordBits s

/-- `readBitsAtGenProg` leaves the memory state unchanged. -/
theorem clientState_readBitsAtGenProg (a : BitAccess) (s : Memory.State) :
    (Memory.spec 0).clientState s (readBitsAtGenProg a) = s :=
  clientState_readBitSliceGenProg _ s

/-- `readBitsAtGenProg` issues exactly `2` memory operations. -/
@[simp] theorem memoryCost_readBitsAtGenProg (a : BitAccess) (s : Memory.State) :
    memoryCost (readBitsAtGenProg a) s = 2 :=
  memoryCost_readBitSliceGenProg _ s

/-- `writeBitsAtGenProg` updates memory via `writeBitsAt` while preserving `s.frontier`. -/
theorem clientState_writeBitsAtGenProg (a : BitAccess) (val : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (writeBitsAtGenProg (a, val)) =
      { mem := writeBitsAt a.base a.bitPos a.width a.wordBits s.mem val,
        frontier := s.frontier } :=
  clientState_writeBitSliceGenProg a.base (a.bitPos / a.wordBits) (a.bitPos % a.wordBits)
    a.width a.wordBits val s

/-- `writeBitsAtGenProg` issues exactly `4` memory operations. -/
@[simp] theorem memoryCost_writeBitsAtGenProg (a : BitAccess) (val : ℕ) (s : Memory.State) :
    memoryCost (writeBitsAtGenProg (a, val)) s = 4 :=
  memoryCost_writeBitSliceGenProg _ s

/-- `Memory.FramedTriple` specification for `readBitsAtGenProg` with empty modifies-set under the
padded-block word access bound `a.bitPos < totalBits` and
`a.base + packedWords totalBits 1 w ≤ s.frontier`. Because `readBitsAtGenProg` accesses only two
words, `ValidHistory` does not need `a.width ≤ w`; callers still require `a.width ≤ w` (enforced by
`BitAccessPre`) to read a full logical `a.width`-bit slice and must maintain any logical
end-of-stream bound `a.bitPos + a.width ≤ totalBits` separately. -/
theorem readBitsAtGenProg_framedTriple {w totalBits : ℕ} {a : BitAccess} {s : Memory.State}
    (hw_eq : a.wordBits = w) (hw : 0 < w) (hpos : a.bitPos < totalBits)
    (hfr : a.base + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (readBitsAtGenProg a) 2 ∅ fun r t =>
      r = readBitsAt a.base a.bitPos a.width w s.mem ∧ t = s := by
  subst hw_eq
  have hlt := div_add_one_lt_packedWords_one hw hpos
  refine Memory.FramedTriple.of_readOnly ?_ (clientState_readBitsAtGenProg a s)
    (clientResult_readBitsAtGenProg a s) (by simp)
  exact validHistory_readBitSliceGen (by omega)

/-- Sequential bind combinator for `readBitsAtGenProg_framedTriple`: reads `width` bits at
`(base, bitPos)` inside `[0, totalBits)` and passes the result to `k` with empty frame
overhead. -/
theorem readBitsAtGenProg_framedTriple_bind {w totalBits c₂ : ℕ} {s : Memory.State}
    {S : Set ℕ} {α : Type} {k : ℕ → Memory.Prog α} {Q : α → Memory.State → Prop}
    (hw_pos : 0 < w) (base bitPos width : ℕ) (hpos : bitPos < totalBits)
    (hfr : base + packedWords totalBits 1 w ≤ s.frontier)
    (hk : Memory.FramedTriple w s (k (readBitsAt base bitPos width w s.mem)) c₂ S Q) :
    Memory.FramedTriple w s
      (readBitsAtGenProg ⟨base, bitPos, width, w⟩ >>= k) (2 + c₂) S Q := by
  refine ((readBitsAtGenProg_framedTriple rfl hw_pos hpos hfr).mono le_rfl
    fun r t ⟨hr, ht⟩ => by
      dsimp only at hr
      exact hr ▸ ht ▸ hk).bind.frame_mono
    (Set.union_subset (Set.empty_subset _) Set.Subset.rfl)

/-- `Memory.FramedTriple` specification for `writeBitsAtGenProg` confined to
`[a.base, a.base + packedWords totalBits 1 w)`, requiring the supported field width `a.width ≤ w`
and the padded-block word access bound `a.bitPos < totalBits` with
`a.base + packedWords totalBits 1 w ≤ s.frontier`. Callers enforce any tighter logical
end-of-stream bound `a.bitPos + a.width ≤ totalBits` separately. -/
theorem writeBitsAtGenProg_framedTriple {w totalBits : ℕ} {a : BitAccess} {val : ℕ}
    {s : Memory.State} (hw_eq : a.wordBits = w) (hkw : a.width ≤ w)
    (hpos : a.bitPos < totalBits) (hwf : Memory.WellFormed w s)
    (hfr : a.base + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (writeBitsAtGenProg (a, val)) 4
      (Set.Ico a.base (a.base + packedWords totalBits 1 w)) fun _ t =>
      t = { mem := writeBitsAt a.base a.bitPos a.width w s.mem val, frontier := s.frontier } := by
  subst hw_eq
  have hw : 0 < a.wordBits := pos_of_packedWords_le hwf hfr
  have hlt := div_add_one_lt_packedWords_one hw hpos
  rw [framedTriple_iff_realization]
  have hst : (Memory.spec 0).clientState s (writeBitsAtGenProg (a, val)) =
      { mem := writeBitsAt a.base a.bitPos a.width a.wordBits s.mem val, frontier := s.frontier } :=
    clientState_writeBitsAtGenProg a val s
  refine ⟨validHistory_writeBitSliceGen hwf ⟨hw, rfl, hkw, Nat.mod_lt _ hw, by omega⟩, by simp,
    ⟨by rw [hst], fun addr _ hnot => by
      rw [hst]
      exact writeBitsAt_outside hw hpos s.mem val (by simpa only [Set.mem_Ico] using hnot)⟩, hst⟩

/-- Unit-result `Memory.FramedTriple` specialization of `writeBitsAtGenProg_framedTriple` over
explicit stream `base`, total bit length `endBit`, and frontier bound. -/
theorem writeBitsAtGenProg_framedTriple_unit {w base endBit bitPos width val : ℕ}
    {s : Memory.State} (hkw : width ≤ w) (hpos : bitPos < endBit) (hwf : Memory.WellFormed w s)
    (hfr : base + packedWords endBit 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (writeBitsAtGenProg (⟨base, bitPos, width, w⟩, val)) 4
      (Set.Ico base (base + packedWords endBit 1 w)) fun r t =>
      r = () ∧
        t = { mem := writeBitsAt base bitPos width w s.mem val, frontier := s.frontier } :=
  (writeBitsAtGenProg_framedTriple rfl hkw hpos hwf hfr).mono le_rfl fun _ _ h => ⟨rfl, h⟩

/-- Uniform parameter-free frontier-bounded `RealizesBounded .exact` certificate for
`readBitsAtGenProg`. -/
theorem realizesBounded_readBitsAtGen :
    RealizesBounded .exact readBitsAtGenProg WordEncoding.encode WordEncoding.encode
      BitAccessPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitSliceGen]
  all_goals (
    obtain ⟨totalBits, hw_eq, hw, hkw, hpos, hfr⟩ := h
    rw [hw_eq] at *
    have hlt := div_add_one_lt_packedWords_one hw hpos)
  all_goals first
    | exact hw.ne'
    | exact ⟨hw, rfl, hkw, Nat.mod_lt _ hw, by omega⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `readBitsAtGenProg`. -/
theorem realizes_readBitsAtGen :
    Realizes .exact readBitsAtGenProg WordEncoding.encode WordEncoding.encode
      BitAccessPre (fun _ _ => 0) :=
  realizesBounded_readBitsAtGen.toRealizes

/-- Uniform parameter-free frontier-bounded `RealizesBounded .exact` certificate for
`writeBitsAtGenProg`. -/
theorem realizesBounded_writeBitsAtGen :
    RealizesBounded .exact writeBitsAtGenProg WordEncoding.encode WordEncoding.encode
      (fun w (a, _) s => BitAccessPre w a s) (fun _ _ => 0) := by
  realize [realizesBounded_writeBitSliceGen]
  all_goals (
    rcases d with ⟨a, val⟩
    dsimp only at h
    obtain ⟨totalBits, hw_eq, hw, hkw, hpos, hfr⟩ := h
    rw [hw_eq] at *
    have hlt := div_add_one_lt_packedWords_one hw hpos)
  all_goals first
    | exact hw.ne'
    | exact ⟨hw, rfl, hkw, Nat.mod_lt _ hw, by dsimp only; omega⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `writeBitsAtGenProg`. -/
theorem realizes_writeBitsAtGen :
    Realizes .exact writeBitsAtGenProg WordEncoding.encode WordEncoding.encode
      (fun w (a, _) s => BitAccessPre w a s) (fun _ _ => 0) :=
  realizesBounded_writeBitsAtGen.toRealizes

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream

end
