/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.RWConfined
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg.BitSlice
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Overflow-Free Paged Bit-Slice Addressing and Access Wrappers

This module provides overflow-free Word-RAM bit-slice addressing (`PageSliceAddr`,
`pageSliceWordOff`, `pageSliceBitOff`, `pageSliceAddrProg`) and six-word paged bit-slice
read/write wrappers (`PageSliceLoc`, `pageSliceLocWords`, `PageSlicePre`, `readPageSliceGenProg`,
`writePageSliceGenProg`) for paged bit arenas whose total bit capacity
`pageIdx * pageBits + bitInPage` may exceed `2 ^ w` while total word capacity fits in `w` bits,
with `RealizesBounded .exact`, `Memory.ValidHistory`, `Memory.FramedTriple`, and
`Memory.RWConfined` specifications.

## Main definitions

* `PageSliceAddr`, `pageSliceAddrWords`: 5-word page-slice descriptor.
* `PageSliceAddr.wordOff`, `PageSliceAddr.bitOff`, `PageSliceAddr.Valid`: word/bit offset
  projections and validity predicate.
* `pageSliceWordOff`, `pageSliceBitOff`, `pageSliceAddrProg`: overflow-free `(wOff, bOff)`
  computation for `(pageIdx, pageBits, bitInPage)`.
* `PageSliceLoc`, `pageSliceLocWords`, `PageSlicePre`, `readPageSliceGenProg`,
  `writePageSliceGenProg`: six-word paged bit-slice descriptor and `Memory.Prog` read/write
  wrappers.

## Main results

* `pageSliceWordOff_eq_div`, `pageSliceBitOff_eq_mod`, `pageSliceWordOff_page_le`: exactness and
  page-bounded monotonicity of overflow-free addressing.
* `realizesBounded_pageSliceAddr`, `realizesBounded_readPageSliceGen`,
  `realizesBounded_writePageSliceGen`: `RealizesBounded .exact` compilation certificates.
* `framedTriple_readPageSliceGen`, `framedTriple_writePageSliceGen`,
  `validHistory_readPageSliceGen`, `validHistory_writePageSliceGen`,
  `rwConfined_readPageSliceGenProg`, `rwConfined_writePageSliceGenProg`:
  constant-cost framed specifications and read/write confinement.

## Implementation notes

* `framedTriple_pageSliceAddr`: zero-cost `Memory.FramedTriple` specification for
  `pageSliceAddrProg`.
* `PageSlicePre` retains `Fits w (pageSliceWordOff w d.sPage d.gPage d.bitOff)` so callers without
  `Memory.WellFormed` can reuse it standalone (inside `RealizesBounded`, `Fits` also follows from
  the `s.frontier` bound).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure.Memory

/-! ## Section 1: Overflow-free paged bit-slice addressing -/

/-- Five-word descriptor for reading or writing a `width`-bit (`≤ w`) slice inside a paged bit
arena at word offset `pageWordOff` plus bit offset `bitInPage`. -/
structure PageSliceAddr where
  /-- Base word address of the bit arena. -/
  base : ℕ
  /-- Pre-scaled word offset from `base`. -/
  pageWordOff : ℕ
  /-- Bit offset relative to `base + pageWordOff`. -/
  bitInPage : ℕ
  /-- Slice width in bits (`≤ w`). -/
  width : ℕ
  /-- Machine word width in bits (`0 < w`). -/
  w : ℕ
  deriving DecidableEq, Repr

/-- Explicit 5-word encoding of `PageSliceAddr`. -/
word_enc_structure pageSliceAddrWords : PageSliceAddr where
  base : wordWords,
  pageWordOff : wordWords,
  bitInPage : wordWords,
  width : wordWords,
  w : wordWords

/-- Combined word offset `a.pageWordOff + a.bitInPage / a.w` relative to `a.base`. -/
@[expose, wram_arith] def PageSliceAddr.wordOff (a : PageSliceAddr) : ℕ :=
  a.pageWordOff + a.bitInPage / a.w

/-- Bit offset `a.bitInPage % a.w` within word `a.base + a.wordOff`. -/
@[expose, wram_arith] def PageSliceAddr.bitOff (a : PageSliceAddr) : ℕ :=
  a.bitInPage % a.w

/-- Validity predicate for `PageSliceAddr` against memory state `s`. -/
structure PageSliceAddr.Valid (a : PageSliceAddr) (s : Memory.State) : Prop where
  /-- Word width is positive. -/
  w_pos : 0 < a.w
  /-- Slice width fits in one word. -/
  width_le : a.width ≤ a.w
  /-- Both accessed words lie strictly below `s.frontier`. -/
  in_bounds : a.base + a.wordOff + 1 < s.frontier

/-- Overflow-free word offset equal to `(pageIdx * pageBits + bitInPage) / w`. -/
@[expose, wram_arith] def pageSliceWordOff (w pageBits pageIdx bitInPage : ℕ) : ℕ :=
  let prodR := (pageIdx % w) * (pageBits % w)
  let sumMod := prodR % w + bitInPage % w
  (pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) + prodR / w +
    bitInPage / w + sumMod / w

/-- Overflow-free bit offset equal to `(pageIdx * pageBits + bitInPage) % w`. -/
@[expose, wram_arith] def pageSliceBitOff (w pageBits pageIdx bitInPage : ℕ) : ℕ :=
  (((pageIdx % w) * (pageBits % w)) % w + bitInPage % w) % w

private theorem pageIdx_mul_pageBits_decomp (w pageBits pageIdx : ℕ) :
    pageIdx * pageBits =
      ((pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) +
        ((pageIdx % w) * (pageBits % w)) / w) * w +
      ((pageIdx % w) * (pageBits % w)) % w := by
  have h1 : pageIdx = (pageIdx / w) * w + pageIdx % w := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have h2 : pageBits = (pageBits / w) * w + pageBits % w := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have h3 : (pageIdx % w) * (pageBits % w) =
      (((pageIdx % w) * (pageBits % w)) / w) * w + ((pageIdx % w) * (pageBits % w)) % w := by
    rw [Nat.mul_comm _ w, Nat.div_add_mod]
  calc pageIdx * pageBits
      = ((pageIdx / w) * w + pageIdx % w) * pageBits := by rw [← h1]
    _ = (pageIdx / w) * pageBits * w + (pageIdx % w) * ((pageBits / w) * w + pageBits % w) := by
        conv_lhs => rw [Nat.add_mul]
        conv_lhs =>
          arg 2
          rw [h2]
        ring
    _ = (pageIdx / w) * pageBits * w + (pageIdx % w) * (pageBits / w) * w +
        ((pageIdx % w) * (pageBits % w)) := by ring
    _ = ((pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w)) * w +
        ((((pageIdx % w) * (pageBits % w)) / w) * w +
          ((pageIdx % w) * (pageBits % w)) % w) := by
        rw [← h3]
        ring
    _ = _ := by ring

/-- Exact global bit identity `pageSliceWordOff * w + pageSliceBitOff =
pageIdx * pageBits + bitInPage`. -/
theorem pageSliceWordOff_mul_add_bitOff (w pageBits pageIdx bitInPage : ℕ) :
    pageSliceWordOff w pageBits pageIdx bitInPage * w +
      pageSliceBitOff w pageBits pageIdx bitInPage =
    pageIdx * pageBits + bitInPage := by
  unfold pageSliceWordOff pageSliceBitOff
  set prodR := (pageIdx % w) * (pageBits % w)
  set sumMod := prodR % w + bitInPage % w
  have hb : bitInPage = (bitInPage / w) * w + bitInPage % w := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hs : sumMod = (sumMod / w) * w + sumMod % w := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hp := pageIdx_mul_pageBits_decomp w pageBits pageIdx
  calc ((pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) + prodR / w +
        bitInPage / w + sumMod / w) * w + sumMod % w
      = (((pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) + prodR / w) * w) +
          (bitInPage / w) * w + ((sumMod / w) * w + sumMod % w) := by ring
    _ = (((pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) + prodR / w) * w +
          prodR % w) + ((bitInPage / w) * w + bitInPage % w) := by
        rw [← hs]
        dsimp only [sumMod]
        ring
    _ = pageIdx * pageBits + bitInPage := by rw [← hp, ← hb]

/-- `pageSliceWordOff` equals `(pageIdx * pageBits + bitInPage) / w`. -/
theorem pageSliceWordOff_eq_div {w : ℕ} (hw : 0 < w)
    (pageBits pageIdx bitInPage : ℕ) :
    pageSliceWordOff w pageBits pageIdx bitInPage = (pageIdx * pageBits + bitInPage) / w := by
  rw [← pageSliceWordOff_mul_add_bitOff w]
  stride_omega [show pageSliceBitOff w pageBits pageIdx bitInPage < w from Nat.mod_lt _ hw]

/-- `pageSliceBitOff` equals `(pageIdx * pageBits + bitInPage) % w`. -/
theorem pageSliceBitOff_eq_mod {w : ℕ} (hw : 0 < w)
    (pageBits pageIdx bitInPage : ℕ) :
    pageSliceBitOff w pageBits pageIdx bitInPage = (pageIdx * pageBits + bitInPage) % w := by
  rw [← pageSliceWordOff_mul_add_bitOff w]
  stride_omega [show pageSliceBitOff w pageBits pageIdx bitInPage < w from Nat.mod_lt _ hw]

/-- Monotonicity of `pageSliceWordOff` within a `pageBits`-bit page
`(instIdx * maxPages + g, bitInPage)` against `((instIdx + 1) * maxPages * pageBits) / w`. -/
theorem pageSliceWordOff_page_le {w : ℕ} (hw : 0 < w)
    {pageBits instIdx maxPages g bitInPage : ℕ}
    (hg : g < maxPages) (hb : bitInPage ≤ pageBits) :
    pageSliceWordOff w pageBits (instIdx * maxPages + g) bitInPage ≤
      (((instIdx + 1) * maxPages) * pageBits) / w := by
  rw [pageSliceWordOff_eq_div hw]
  refine Nat.div_le_div_right ?_
  have h1 : (instIdx * maxPages + g) * pageBits + bitInPage ≤
      (instIdx * maxPages + g + 1) * pageBits := by
    rw [Nat.add_mul (instIdx * maxPages + g) 1 pageBits, Nat.one_mul]
    exact Nat.add_le_add_left hb _
  refine h1.trans (Nat.mul_le_mul_right _ ?_)
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Overflow-free Word-RAM program computing `PageSliceAddr` from
`((base, (pageBits, pageIdx)), (bitInPage, (width, w)))`. -/
@[expose] def pageSliceAddrProg : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) → Memory.Prog PageSliceAddr
  | ((base, (pageBits, pageIdx)), (bitInPage, (width, w))) => do
    let qp ← pure (pageBits / w)
    let rp ← pure (pageBits % w)
    let qid ← pure (pageIdx / w)
    let rid ← pure (pageIdx % w)
    let prodR ← pure (rid * rp)
    let qb ← pure (bitInPage / w)
    let rb ← pure (bitInPage % w)
    let sumMod ← pure (prodR % w + rb)
    let wOff ← pure (qid * pageBits + rid * qp + prodR / w + qb + sumMod / w)
    let bOff ← pure (sumMod % w)
    pure ⟨base, wOff, bOff, width, w⟩

/-- Precondition for `pageSliceAddrProg`: `2 ≤ w` and the resulting word offset fits in `w`. -/
@[expose] def PageSliceCoordPre (w : ℕ) :
    (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) → Memory.State → Prop
  | ((_, (pageBits, pageIdx)), (bitInPage, (_, wVal))), _ =>
    w = wVal ∧ 2 ≤ w ∧ Fits w (pageSliceWordOff w pageBits pageIdx bitInPage)

/-- `pageSliceAddrProg` leaves memory unchanged at zero memory cost. -/
theorem clientState_pageSliceAddrProg (d : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) (s : Memory.State) :
    (Memory.spec 0).clientState s (pageSliceAddrProg d) = s := by
  rcases d with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  rfl

/-- `pageSliceAddrProg` returns the pure `PageSliceAddr` with `pageSliceWordOff` and
`pageSliceBitOff`. -/
@[simp] theorem clientResult_pageSliceAddrProg (base pageBits pageIdx bitInPage width w : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s
        (pageSliceAddrProg ((base, (pageBits, pageIdx)), (bitInPage, (width, w)))) =
      ⟨base, pageSliceWordOff w pageBits pageIdx bitInPage,
        pageSliceBitOff w pageBits pageIdx bitInPage, width, w⟩ := rfl

/-- Framed zero-cost specification of `pageSliceAddrProg`. -/
theorem framedTriple_pageSliceAddr {w base pageBits pageIdx bitInPage width wVal : ℕ}
    {s : Memory.State} :
    Memory.FramedTriple w s
      (pageSliceAddrProg ((base, (pageBits, pageIdx)), (bitInPage, (width, wVal)))) 0 ∅
      fun res s' => s' = s ∧ res = ⟨base, pageSliceWordOff wVal pageBits pageIdx bitInPage,
        pageSliceBitOff wVal pageBits pageIdx bitInPage, width, wVal⟩ := by
  unfold pageSliceAddrProg
  simp only [pure_bind]
  exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private theorem pageSliceCoord_arith {w : ℕ} (hw2 : 2 ≤ w) {pageBits pageIdx bitInPage : ℕ}
    (hfit : Fits w (pageSliceWordOff w pageBits pageIdx bitInPage)) :
    (pageIdx % w) * (pageBits % w) < 2 ^ w ∧
      ((pageIdx % w) * (pageBits % w)) % w + bitInPage % w < 2 ^ w ∧
      (pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) +
        ((pageIdx % w) * (pageBits % w)) / w + bitInPage / w < 2 ^ w ∧
      (pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) +
        ((pageIdx % w) * (pageBits % w)) / w < 2 ^ w ∧
      (pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) < 2 ^ w := by
  have hw : 0 < w := by omega
  have h1 : (pageIdx % w) * (pageBits % w) < 2 ^ w :=
    mod_mul_lt_two_pow hw (Nat.mod_lt _ hw).le pageIdx
  have h2w : 2 * w ≤ 2 ^ w := Nat.mul_le_pow (a := 2) (by decide) w
  have h2 : ((pageIdx % w) * (pageBits % w)) % w + bitInPage % w < 2 ^ w := by stride_omega
  have hwo : pageSliceWordOff w pageBits pageIdx bitInPage < 2 ^ w := hfit
  unfold pageSliceWordOff at hwo
  dsimp only at hwo
  have hlt3 : (pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) +
      ((pageIdx % w) * (pageBits % w)) / w + bitInPage / w < 2 ^ w :=
    (Nat.le_add_right _ _).trans_lt hwo
  have hlt4 : (pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) +
      ((pageIdx % w) * (pageBits % w)) / w < 2 ^ w :=
    (Nat.le_add_right _ _).trans_lt hlt3
  have hlt5 : (pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) < 2 ^ w :=
    (Nat.le_add_right _ _).trans_lt hlt4
  exact ⟨h1, h2, hlt3, hlt4, hlt5⟩

/-- Frontier-bounded `RealizesBounded .exact` certificate for `pageSliceAddrProg`. -/
theorem realizesBounded_pageSliceAddr :
    RealizesBounded .exact pageSliceAddrProg
      (WordEncoding.encode (α := (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)))) pageSliceAddrWords
      PageSliceCoordPre (fun _ _ => 0) := by
  realize
  all_goals (
    rcases d with ⟨⟨base, ⟨pageBits, pageIdx⟩⟩, ⟨bitInPage, ⟨width, wVal⟩⟩⟩
    obtain ⟨hwEq, hw2, hfit⟩ := h
    subst hwEq
    have har := pageSliceCoord_arith hw2 hfit
    have hw0 : w ≠ 0 := by omega
    have hwo : pageSliceWordOff w pageBits pageIdx bitInPage < 2 ^ w := hfit
    unfold pageSliceWordOff at hwo
    dsimp only at hwo
    try unfold Fits)
  all_goals first
    | exact hw0
    | exact har.1
    | exact har.2.1
    | omega

/-! ## Section 2: Paged Bit-Slice Read and Write Wrappers -/

/-- Six-word page-slice location inside a paged bit arena. -/
structure PageSliceLoc where
  /-- Base word address of the paged region. -/
  metaAddr : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Page bit capacity `sPage`. -/
  sPage : ℕ
  /-- Global page index `gPage`. -/
  gPage : ℕ
  /-- Bit offset inside page `gPage`. -/
  bitOff : ℕ
  /-- Bit width of the slice (`≤ w`). -/
  slabW : ℕ
deriving Repr, DecidableEq

/-- Explicit `6`-word register encoding of `PageSliceLoc`. -/
word_enc_structure pageSliceLocWords : PageSliceLoc where
  metaAddr : wordWords, w : wordWords, sPage : wordWords,
  gPage : wordWords, bitOff : wordWords, slabW : wordWords

/-- Frontier-bounded safety domain for `readPageSliceGenProg` and `writePageSliceGenProg`. -/
@[expose] def PageSlicePre (w : ℕ) (d : PageSliceLoc) (s : Memory.State) : Prop :=
  d.w = w ∧ 2 ≤ w ∧ d.slabW ≤ w ∧ Fits w (pageSliceWordOff w d.sPage d.gPage d.bitOff) ∧
    d.metaAddr + pageSliceWordOff w d.sPage d.gPage d.bitOff + 1 < s.frontier

private theorem pageSlicePre_subgoals {w : ℕ} {d : PageSliceLoc} {s : Memory.State}
    (h : PageSlicePre w d s) :
    PageSliceCoordPre w ((d.metaAddr, (d.sPage, d.gPage)), (d.bitOff, (d.slabW, d.w))) s ∧
      ReadBitSlicePre w
        ((d.metaAddr, (pageSliceWordOff d.w d.sPage d.gPage d.bitOff,
          pageSliceBitOff d.w d.sPage d.gPage d.bitOff)), (d.slabW, d.w)) s := by
  obtain ⟨hwEq, hw2, hslab, hfit, hfr⟩ := h
  subst hwEq
  have hw : 0 < d.w := by omega
  exact ⟨⟨rfl, hw2, hfit⟩,
    ⟨hw, rfl, hslab, (pageSliceBitOff_eq_mod hw d.sPage d.gPage d.bitOff).symm ▸ Nat.mod_lt _ hw,
      hfr⟩⟩

/-- Read the `d.slabW`-bit slice at `(d.gPage, d.bitOff)` from paged region `d.metaAddr`. -/
def readPageSliceGenProg (d : PageSliceLoc) : Memory.Prog ℕ := do
  let addr ← pageSliceAddrProg ((d.metaAddr, (d.sPage, d.gPage)), (d.bitOff, (d.slabW, d.w)))
  readBitSliceGenProg ((addr.base, (addr.pageWordOff, addr.bitInPage)), (addr.width, addr.w))

/-- `readPageSliceGenProg` returns the pure `readBitSlice` value at `(d.gPage, d.bitOff)`. -/
theorem clientResult_readPageSliceGenProg (d : PageSliceLoc) (s : Memory.State) :
    (Memory.spec 0).clientResult s (readPageSliceGenProg d) =
      readBitSlice d.metaAddr (pageSliceWordOff d.w d.sPage d.gPage d.bitOff)
        (pageSliceBitOff d.w d.sPage d.gPage d.bitOff) d.slabW d.w s.mem := by
  unfold readPageSliceGenProg
  rw [(Memory.spec 0).clientResult_bind, clientState_pageSliceAddrProg,
    clientResult_pageSliceAddrProg, clientResult_readBitSliceGenProg]

/-- `readPageSliceGenProg` leaves the memory state unchanged. -/
theorem clientState_readPageSliceGenProg (d : PageSliceLoc) (s : Memory.State) :
    (Memory.spec 0).clientState s (readPageSliceGenProg d) = s := by
  unfold readPageSliceGenProg
  rw [(Memory.spec 0).clientState_bind, clientState_pageSliceAddrProg,
    clientResult_pageSliceAddrProg, clientState_readBitSliceGenProg]

/-- `readPageSliceGenProg` issues `2` memory operations. -/
theorem memoryCost_readPageSliceGenProg (d : PageSliceLoc) (s : Memory.State) :
    memoryCost (readPageSliceGenProg d) s = 2 := by
  unfold readPageSliceGenProg
  rw [memoryCost_bind', clientState_pageSliceAddrProg, clientResult_pageSliceAddrProg,
    memoryCost_readBitSliceGenProg]
  rfl

/-- `readPageSliceGenProg` has a valid history whenever both accessed words lie below
`s.frontier`. -/
theorem validHistory_readPageSliceGen {w : ℕ} {d : PageSliceLoc} {s : Memory.State}
    (hw : d.w = w)
    (hfr : d.metaAddr + pageSliceWordOff w d.sPage d.gPage d.bitOff + 1 < s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (readPageSliceGenProg d)) := by
  subst hw
  unfold readPageSliceGenProg
  simp only [pageSliceAddrProg, pure_bind]
  exact validHistory_readBitSliceGen hfr

/-- `Memory.FramedTriple` specification for `readPageSliceGenProg` (`cost = 2`, frame `∅`). -/
theorem framedTriple_readPageSliceGen {w : ℕ} {d : PageSliceLoc} {s : Memory.State}
    (hw : d.w = w)
    (hfr : d.metaAddr + pageSliceWordOff w d.sPage d.gPage d.bitOff + 1 < s.frontier) :
    Memory.FramedTriple w s (readPageSliceGenProg d) 2 ∅ fun res s' =>
      s' = s ∧ res = readBitSlice d.metaAddr (pageSliceWordOff w d.sPage d.gPage d.bitOff)
        (pageSliceBitOff w d.sPage d.gPage d.bitOff) d.slabW w s.mem := by
  have hst := clientState_readPageSliceGenProg d s
  have hres := clientResult_readPageSliceGenProg d s
  subst hw
  rw [framedTriple_iff_realization, hst, hres]
  exact ⟨validHistory_readPageSliceGen rfl hfr, (memoryCost_readPageSliceGenProg d s).le,
    Memory.Modifies.refl ∅ s, rfl, rfl⟩

/-- Read confinement for `readPageSliceGenProg` on `{metaAddr + wOff, metaAddr + wOff + 1}`. -/
theorem rwConfined_readPageSliceGenProg {d : PageSliceLoc} {R : Set ℕ} {s : Memory.State}
    (h0 : d.metaAddr + pageSliceWordOff d.w d.sPage d.gPage d.bitOff ∈ R)
    (h1 : d.metaAddr + pageSliceWordOff d.w d.sPage d.gPage d.bitOff + 1 ∈ R) :
    Memory.RWConfined R ∅ s (readPageSliceGenProg d) := by
  unfold readPageSliceGenProg
  simp only [pageSliceAddrProg, pure_bind]
  exact rwConfined_readBitSliceGenProg h0 h1

/-- Frontier-bounded `RealizesBounded .exact` certificate for `readPageSliceGenProg`. -/
theorem realizesBounded_readPageSliceGen :
    RealizesBounded .exact readPageSliceGenProg pageSliceLocWords
      (WordEncoding.encode (α := ℕ)) PageSlicePre (fun _ _ => 0) := by
  realize [realizesBounded_pageSliceAddr, realizesBounded_readBitSliceGen]
  all_goals (
    have hsub := pageSlicePre_subgoals h
    try rw [clientResult_pageSliceAddrProg]
    try rw [clientState_pageSliceAddrProg]
    first | exact hsub.1 | exact hsub.2)

attribute [irreducible] readPageSliceGenProg

/-- Write `d.2` into the `d.1.slabW`-bit slice at `(d.1.gPage, d.1.bitOff)` in `d.1.metaAddr`. -/
def writePageSliceGenProg (d : PageSliceLoc × ℕ) : Memory.Prog Unit := do
  let loc := d.1
  let addr ← pageSliceAddrProg
    ((loc.metaAddr, (loc.sPage, loc.gPage)), (loc.bitOff, (loc.slabW, loc.w)))
  writeBitSliceGenProg
    (((addr.base, (addr.pageWordOff, addr.bitInPage)), (addr.width, addr.w)), d.2)

/-- `writePageSliceGenProg` updates memory via `writeBitSlice` and preserves `s.frontier`. -/
theorem clientState_writePageSliceGenProg (d : PageSliceLoc × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (writePageSliceGenProg d) =
      { mem := writeBitSlice d.1.metaAddr (pageSliceWordOff d.1.w d.1.sPage d.1.gPage d.1.bitOff)
          (pageSliceBitOff d.1.w d.1.sPage d.1.gPage d.1.bitOff) d.1.slabW d.1.w s.mem d.2
        frontier := s.frontier } := by
  unfold writePageSliceGenProg
  dsimp only
  rw [(Memory.spec 0).clientState_bind, clientState_pageSliceAddrProg,
    clientResult_pageSliceAddrProg, clientState_writeBitSliceGenProg]

/-- `writePageSliceGenProg` issues `4` memory operations. -/
theorem memoryCost_writePageSliceGenProg (d : PageSliceLoc × ℕ) (s : Memory.State) :
    memoryCost (writePageSliceGenProg d) s = 4 := by
  unfold writePageSliceGenProg
  rw [memoryCost_bind', clientState_pageSliceAddrProg, clientResult_pageSliceAddrProg,
    memoryCost_writeBitSliceGenProg]
  rfl

/-- `writePageSliceGenProg` has a valid history under `Memory.WellFormed` and slice bounds. -/
theorem validHistory_writePageSliceGen {w : ℕ} {d : PageSliceLoc × ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hw : d.1.w = w) (hw_pos : 0 < w) (hslab : d.1.slabW ≤ w)
    (hfr : d.1.metaAddr + pageSliceWordOff w d.1.sPage d.1.gPage d.1.bitOff + 1 < s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (writePageSliceGenProg d)) := by
  rcases d with ⟨loc, val⟩
  dsimp only at hw hslab hfr
  subst hw
  unfold writePageSliceGenProg
  simp only [pageSliceAddrProg, pure_bind]
  have hbo : pageSliceBitOff loc.w loc.sPage loc.gPage loc.bitOff < loc.w :=
    (pageSliceBitOff_eq_mod hw_pos loc.sPage loc.gPage loc.bitOff).symm ▸ Nat.mod_lt _ hw_pos
  exact validHistory_writeBitSliceGen hwf ⟨hw_pos, rfl, hslab, hbo, hfr⟩

/-- `Memory.FramedTriple` specification for `writePageSliceGenProg` (`cost = 4`, confined to
`Set.Ico (d.1.metaAddr + wOff) (d.1.metaAddr + wOff + 2)`). -/
theorem framedTriple_writePageSliceGen {w : ℕ} {d : PageSliceLoc × ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hw : d.1.w = w) (hw_pos : 0 < w) (hslab : d.1.slabW ≤ w)
    (hfr : d.1.metaAddr + pageSliceWordOff w d.1.sPage d.1.gPage d.1.bitOff + 1 < s.frontier) :
    let wOff := pageSliceWordOff w d.1.sPage d.1.gPage d.1.bitOff
    Memory.FramedTriple w s (writePageSliceGenProg d) 4
      (Set.Ico (d.1.metaAddr + wOff) (d.1.metaAddr + wOff + 2)) fun _ s' =>
        s' = ⟨writeBitSlice d.1.metaAddr wOff
          (pageSliceBitOff w d.1.sPage d.1.gPage d.1.bitOff) d.1.slabW w s.mem d.2,
          s.frontier⟩ := by
  rcases d with ⟨loc, val⟩
  dsimp only at hw hslab hfr ⊢
  subst hw
  unfold writePageSliceGenProg
  simp only [pageSliceAddrProg, pure_bind]
  have hbo : pageSliceBitOff loc.w loc.sPage loc.gPage loc.bitOff < loc.w :=
    (pageSliceBitOff_eq_mod hw_pos loc.sPage loc.gPage loc.bitOff).symm ▸ Nat.mod_lt _ hw_pos
  exact framedTriple_writeBitSliceGen hwf ⟨hw_pos, rfl, hslab, hbo, hfr⟩

/-- Read/write confinement for `writePageSliceGenProg` on
`{metaAddr + wOff, metaAddr + wOff + 1}`. -/
theorem rwConfined_writePageSliceGenProg {d : PageSliceLoc × ℕ} {R W : Set ℕ} {s : Memory.State}
    (h0R : d.1.metaAddr + pageSliceWordOff d.1.w d.1.sPage d.1.gPage d.1.bitOff ∈ R)
    (h1R : d.1.metaAddr + pageSliceWordOff d.1.w d.1.sPage d.1.gPage d.1.bitOff + 1 ∈ R)
    (h0W : d.1.metaAddr + pageSliceWordOff d.1.w d.1.sPage d.1.gPage d.1.bitOff ∈ W)
    (h1W : d.1.metaAddr + pageSliceWordOff d.1.w d.1.sPage d.1.gPage d.1.bitOff + 1 ∈ W) :
    Memory.RWConfined R W s (writePageSliceGenProg d) := by
  unfold writePageSliceGenProg
  simp only [pageSliceAddrProg, pure_bind]
  exact rwConfined_writeBitSliceGenProg h0R h1R h0W h1W

/-- Frontier-bounded `RealizesBounded .exact` certificate for `writePageSliceGenProg`. -/
theorem realizesBounded_writePageSliceGen :
    RealizesBounded .exact writePageSliceGenProg
      (appendWords pageSliceLocWords wordWords) (WordEncoding.encode (α := Unit))
      (fun w p s => PageSlicePre w p.1 s) (fun _ _ => 0) := by
  realize [realizesBounded_pageSliceAddr, realizesBounded_writeBitSliceGen]
  all_goals (
    have hsub := pageSlicePre_subgoals h
    try rw [clientResult_pageSliceAddrProg]
    try rw [clientState_pageSliceAddrProg]
    first | exact hsub.1 | exact hsub.2)

attribute [irreducible] writePageSliceGenProg

end Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

end
