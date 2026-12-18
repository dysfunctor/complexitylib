/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.FlatSnap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Verified Quasilinear Decoder for Flat Sparse Word-RAM Snapshots

Defines the total verified decoder `decodeFlatSparseSnap` from raw bitstrings to
`Option FlatSparseSnap`, proves its soundness (`decodeFlatSparseSnap_sound`) and completeness on
valid encodings (`decodeFlatSparseSnap_enc`), and establishes its quasilinear multi-tape
Turing-machine time and space bound (`computableInO_decodeFlatSparseSnap`).

## Main definitions

* `Cslib.WordRAM.decodeFlatSparseSnap`: total verified decoder checking header length bounds,
  register bounds, frame prefiltering, and strictly sorted well-formed write entries.
* `Cslib.WordRAM.DecSnapBounds`, `Cslib.WordRAM.DecSnapInput`, `Cslib.WordRAM.encDecSnapIn`:
  named input record for `decodeFlatSparseSnap` preserving the exact bit-level layout of
  `((maxPC, r), (w, raw))`.
* `Cslib.WordRAM.decSnapW`, `Cslib.WordRAM.decSnapT`, `Cslib.WordRAM.DecComp`: width parameter
  and quasilinear budget family for snapshot decoding.

## Main results

* `Cslib.WordRAM.decodeFlatSparseSnap_sound`: every decoded snapshot obeys the PC, register-count,
  `RAMSparseSnapshot.WellFormed`, write-length, and `FlatSnap` encoding bounds.
* `Cslib.WordRAM.decodeFlatSparseSnap_enc`: `decodeFlatSparseSnap` inverts `encFlatSparseSnap` on
  every well-formed snapshot within bounds.
* `Cslib.WordRAM.computableInO_decodeFlatSparseSnap`: `decodeFlatSparseSnap` is computable in time
  and space `O(|raw| * (decSnapW q) ^ D)`.

## Implementation notes

* `DecSnapInput` pairs `bounds : DecSnapBounds` with `w` and `raw` so `enc_structure encDecSnapIn`
  produces the exact bit layout `encProd (encProd encNat encNat) (encProd encNat encBits)` while
  exposing named field projections (`q.maxPC`, `q.regs`, `q.w`, `q.raw`) everywhere.
* Internal header parsing uses dedicated `DecHdrInput` / `DecHdrOutput` / `DecHdrLenInput`
  structures with `enc_structure`, avoiding nested product projection chains.
-/

public section

namespace Cslib.WordRAM

open _root_.Turing _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapeTM.ComputableInOWithOutput (weaken_same)

private abbrev TMCompO {γ β : Type*} (f : γ → β) (encA : γ ↪ List Bool) (encB : β ↪ List Bool)
    (T S : γ → ℕ) : Prop := MultiTapeTM.ComputableInOWithOutput f encA encB T S

private abbrev TMPoly {γ β : Type*} (f : γ → β) (encA : γ ↪ List Bool) (encB : β ↪ List Bool) :
    Prop := MultiTapeTM.ComputableInPolyTime f encA encB

/-! ### 1. Write-entry decoder and total snapshot decoder -/

private def decodeRAMWriteEntry (u : List Bool) : RAMWriteEntry :=
  ⟨ofBits (undelimit u), ofBits (dropDelimited u)⟩

private theorem decodeRAMWriteEntry_enc (e : RAMWriteEntry) :
    decodeRAMWriteEntry (encRAMWriteEntry e) = e := by
  rcases e with ⟨a, v⟩
  unfold decodeRAMWriteEntry
  rw [encRAMWriteEntry_apply, encRAMWriteEntryFields, encProd_apply, undelimit_delimit_append,
    dropDelimited_delimit_append]
  simp only [encNat_apply]
  exact congrArg₂ RAMWriteEntry.mk (Nat.foldr_bit_bits a) (Nat.foldr_bit_bits v)

private theorem length_encRAMWriteEntry_decode_le (u : List Bool) :
    (encRAMWriteEntry (decodeRAMWriteEntry u)).length ≤ 3 * u.length + 1 := by
  rw [encRAMWriteEntry_apply, encRAMWriteEntryFields, length_encProd]
  dsimp only [decodeRAMWriteEntry]
  have h1 : (encNat (ofBits (undelimit u))).length ≤ u.length :=
    (MultiTapeTM.length_encNat_ofBits_le _).trans (length_undelimit_le u)
  have h2 : (encNat (ofBits (dropDelimited u))).length ≤ u.length :=
    (MultiTapeTM.length_encNat_ofBits_le _).trans (length_dropDelimited_le u)
  omega

private theorem decodeRAMWriteEntry_polyTime :
    TMPoly decodeRAMWriteEntry encBits encRAMWriteEntry := by
  open MultiTapeTM.ComputableInPolyTime in
  have ha := bitsToNat.comp (ComputableInDegree.of_undelimit (encIn := encBits) (encMid := encBits)
    fun _ => rfl).computableInPolyTime
  have hv := bitsToNat.comp (ComputableInDegree.of_dropDelimited
    (encIn := encBits) (encMid := encBits)
    fun _ => rfl).computableInPolyTime
  exact encRAMWriteEntry_mk_polyTime ha hv

/-- Total verified decoder from raw bits to `Option FlatSparseSnap`. -/
def decodeFlatSparseSnap (maxPC r w : ℕ) (raw : List Bool) : Option FlatSparseSnap :=
  let pcRaw := undelimit raw
  let rest1 := dropDelimited raw
  let regsRaw := undelimit rest1
  let writesRaw := dropDelimited rest1
  if decide (pcRaw.length ≤ maxPC.size) && decide (regsRaw.length ≤ r * (2 * w + 1) + 4) then
    let pc := ofBits pcRaw
    let regs := (frames regsRaw).map ofBits
    let hdrOk := decide (pc ≤ maxPC) && decide (regs.length = r) &&
      regs.all (fun v => decide (Fits w v))
    if hdrOk && prefilterFrames (3 * w + 2) raw.length writesRaw then
      let writes := (frames writesRaw).map decodeRAMWriteEntry
      if checkWritesWF w writes then some ⟨pc, regs, writes⟩ else none
    else none
  else none

/-- Soundness of `decodeFlatSparseSnap`. -/
theorem decodeFlatSparseSnap_sound {maxPC r w : ℕ} {raw : List Bool} {s : FlatSparseSnap}
    (h : decodeFlatSparseSnap maxPC r w raw = some s) :
    s.pc ≤ maxPC ∧ s.regs.length = r ∧ (s.toRAMSparse r).WellFormed w ∧
    s.writes.length ≤ raw.length ∧
    (∀ e ∈ s.writes, (encRAMWriteEntry e).length ≤ 3 * w + 1) ∧
    (encFlatSnap ⟨s.pc, s.regs⟩).length ≤ additiveTraceSnapBound maxPC r w := by
  unfold decodeFlatSparseSnap at h
  dsimp only at h
  split_ifs at h with hlen hpre hwf
  simp only [Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpre
  obtain ⟨⟨⟨hpc, hrlen⟩, hregs_fit⟩, hpf⟩ := hpre
  obtain ⟨hsort, haddr_fit, hval_fit⟩ := (checkWritesWF_iff w _).mp hwf
  have hwf_ram : (FlatSparseSnap.toRAMSparse r ⟨ofBits (undelimit raw),
      (frames (undelimit (dropDelimited raw))).map ofBits,
      (frames (dropDelimited (dropDelimited raw))).map decodeRAMWriteEntry⟩).WellFormed w := by
    refine ⟨fun i => ?_, hsort, haddr_fit, hval_fit⟩
    dsimp only [FlatSparseSnap.toRAMSparse]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact hregs_fit _ (List.getElem_mem _)
  refine ⟨hpc, hrlen, hwf_ram, ?_, fun e he => ?_, ?_⟩
  · rw [List.length_map]
    exact (prefilterFrames_sound hpf).1
  · exact length_encRAMWriteEntry_le w e (haddr_fit e he) (hval_fit e he)
  · exact length_encFlatSnap_le _ hpc hrlen hregs_fit

/-- Completeness of `decodeFlatSparseSnap` on valid encodings. -/
theorem decodeFlatSparseSnap_enc {maxPC r w : ℕ} (s : FlatSparseSnap)
    (hpc : s.pc ≤ maxPC) (hrlen : s.regs.length = r)
    (hwf : (s.toRAMSparse r).WellFormed w) :
    decodeFlatSparseSnap maxPC r w (encFlatSparseSnap s) = some s := by
  -- Phase 1: Unpack the delimited fields of `encFlatSparseSnap s`.
  unfold decodeFlatSparseSnap
  have henc : encFlatSparseSnap s =
      delimit (encNat s.pc) ++ (delimit (encList encNat s.regs) ++
        encList encRAMWriteEntry s.writes) := by
    rw [encFlatSparseSnap_apply, encFlatSparseSnapFields, encProd_apply, encProd_apply]
  have h1 : undelimit (encFlatSparseSnap s) = encNat s.pc := by
    rw [henc, undelimit_delimit_append]
  have h2 : dropDelimited (encFlatSparseSnap s) =
      delimit (encList encNat s.regs) ++ encList encRAMWriteEntry s.writes := by
    rw [henc, dropDelimited_delimit_append]
  have h3 : undelimit (dropDelimited (encFlatSparseSnap s)) = encList encNat s.regs := by
    rw [h2, undelimit_delimit_append]
  have h4 :
      dropDelimited (dropDelimited (encFlatSparseSnap s)) = encList encRAMWriteEntry s.writes := by
    rw [h2, dropDelimited_delimit_append]
  -- Phase 2: Verify header lengths and round-trip decoding of PC, registers, and writes.
  have hpc_len : (encNat s.pc).length ≤ maxPC.size := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le_size hpc
  have hregs_fit : ∀ v ∈ s.regs, Fits w v := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hi := hwf.regs_fit ⟨j, by omega⟩
    simpa only [FlatSparseSnap.toRAMSparse, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some] using hi
  have hregs_len : (encList encNat s.regs).length ≤ r * (2 * w + 1) + 4 := by
    have hle := length_encList_le encNat s.regs (b := w) fun v hv =>
      length_encNat_le_of_lt_two_pow (hregs_fit v hv)
    rw [hrlen] at hle
    omega
  have hpc_dec : ofBits (encNat s.pc) = s.pc := Nat.foldr_bit_bits s.pc
  have hregs_dec : (frames (encList encNat s.regs)).map ofBits = s.regs := by
    rw [frames_encList, List.map_map]
    conv_rhs => rw [← List.map_id s.regs]
    exact List.map_congr_left fun v _ => Nat.foldr_bit_bits v
  have hws_dec : (frames (encList encRAMWriteEntry s.writes)).map decodeRAMWriteEntry = s.writes :=
      by
    rw [frames_encList, List.map_map]
    conv_rhs => rw [← List.map_id s.writes]
    exact List.map_congr_left fun e _ => decodeRAMWriteEntry_enc e
  -- Phase 3: Discharge frame prefiltering and write-list well-formedness guards.
  have hws_len_le : s.writes.length ≤ (encFlatSparseSnap s).length := by
    have hle := length_le_length_encList encRAMWriteEntry s.writes
    rw [henc, List.length_append, List.length_append]
    omega
  have hpf : prefilterFrames (3 * w + 2) (encFlatSparseSnap s).length
      (encList encRAMWriteEntry s.writes) = true := by
    rw [MultiTapeTM.encList_eq_encList_bits_map encRAMWriteEntry s.writes]
    refine prefilterFrames_encList (s.writes.map encRAMWriteEntry)
      (by
        rw [List.length_map]
        exact hws_len_le) fun u hu => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
    exact (length_encRAMWriteEntry_le w e (hwf.addr_fit e he) (hwf.val_fit e he)).trans (by omega)
  have hall_fit : s.regs.all (fun v => decide (Fits w v)) = true :=
    List.all_eq_true.mpr fun v hv => decide_eq_true (hregs_fit v hv)
  have hwf_b : checkWritesWF w s.writes = true :=
    (checkWritesWF_iff w s.writes).mpr ⟨hwf.writes_sorted, hwf.addr_fit, hwf.val_fit⟩
  have hhdr_ok : (decide (s.pc ≤ maxPC) && decide (s.regs.length = r) &&
      s.regs.all (fun v => decide (Fits w v))) = true := by
    simp [hpc, hrlen, hall_fit]
  dsimp only
  rw [h1, h3, h4, decide_eq_true hpc_len, decide_eq_true hregs_len, Bool.and_self]
  simp only [↓reduceIte, hpc_dec, hregs_dec, hhdr_ok, hpf, Bool.and_self, hws_dec, hwf_b]

/-! ### 2. Input structure and quasilinear complexity of `decodeFlatSparseSnap` -/

/-- Header dimension parameters `(maxPC, regs)` for `decodeFlatSparseSnap`. -/
structure DecSnapBounds where
  /-- Maximum allowed program counter. -/
  maxPC : ℕ
  /-- Expected register file length. -/
  regs : ℕ
  deriving DecidableEq

/-- Framed binary pair encoding of `DecSnapBounds`. -/
enc_structure encDecSnapBounds : DecSnapBounds where
  maxPC : encNat, regs : encNat

/-- Input record for `decodeFlatSparseSnap`, with the exact encoded bitstring layout of
`((maxPC, r), (w, raw))`. -/
structure DecSnapInput where
  /-- Maximum PC and register count bounds. -/
  bounds : DecSnapBounds
  /-- Word width `w`. -/
  w : ℕ
  /-- Raw encoded snapshot bitstring. -/
  raw : List Bool
  deriving DecidableEq

/-- Input encoding for `decodeFlatSparseSnap` (encoded words identical to
`encProd (encProd encNat encNat) (encProd encNat encBits)`). -/
enc_structure encDecSnapIn : DecSnapInput where
  bounds : encDecSnapBounds, w : encNat, raw : encBits

/-- Encoded words of `encDecSnapIn` match the nested tuple encoding identically. -/
private example (maxPC r w : ℕ) (raw : List Bool) :
    encDecSnapIn ⟨⟨maxPC, r⟩, w, raw⟩ =
      encProd (encProd encNat encNat) (encProd encNat encBits) ((maxPC, r), (w, raw)) :=
  rfl

/-- Maximum allowed program counter of a `DecSnapInput`. -/
abbrev DecSnapInput.maxPC (q : DecSnapInput) : ℕ := q.bounds.maxPC

/-- Expected register count of a `DecSnapInput`. -/
abbrev DecSnapInput.regs (q : DecSnapInput) : ℕ := q.bounds.regs

/-- Width parameter for `decodeFlatSparseSnap` complexity bounds. -/
@[expose] def decSnapW (q : DecSnapInput) : ℕ :=
  q.maxPC.size + q.regs + q.w + Nat.size (q.raw.length + q.w + 1) + 1

/-- Time/space bound function for `decodeFlatSparseSnap`. -/
@[expose] def decSnapT (d : ℕ) (q : DecSnapInput) : ℕ :=
  (encDecSnapIn q).length + (q.raw.length + 1) * (decSnapW q) ^ d

/-- Shorthand for `MultiTapeTM.ComputableInOWithOutput` under `encDecSnapIn` and `decSnapT`. -/
abbrev DecComp {β : Type} (f : DecSnapInput → β) (encB : β ↪ List Bool) (D : ℕ) : Prop :=
  MultiTapeTM.ComputableInOWithOutput f encDecSnapIn encB (decSnapT D) (decSnapT D)

section DecoderComplexity

private theorem decSnapW_pos (q : DecSnapInput) : 1 ≤ decSnapW q := by
  unfold decSnapW
  omega

private theorem decSnapT_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (q : DecSnapInput) :
    decSnapT d₁ q ≤ decSnapT d₂ q :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (decSnapW_pos q) h)) _

private theorem dec_lift {β : Type} {encB : β ↪ List Bool}
    {f : DecSnapInput → β} {d D : ℕ} (h : d ≤ D) (hf : DecComp f encB d) :
    DecComp f encB D :=
  weaken_same hf 1 fun q => by
    have := decSnapT_mono h q
    omega

private theorem dec_of_lin {β : Type} {encB : β ↪ List Bool}
    {f : DecSnapInput → β} {D : ℕ}
    (hf : TMCompO f encDecSnapIn encB (fun q => (encDecSnapIn q).length)
      (fun q => (encDecSnapIn q).length)) : DecComp f encB D :=
  weaken_same hf 1 fun _ => by
    unfold decSnapT
    omega

private theorem dec_prod {β γ : Type} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : DecSnapInput → β} {g : DecSnapInput → γ} {D : ℕ}
    (hf : DecComp f encB D) (hg : DecComp g encC D) :
    DecComp (fun q => (f q, g q)) (encProd encB encC) D :=
  weaken_same (hf.prod hg) 4 fun _ => by omega

private theorem dec_const {β : Type} {encB : β ↪ List Bool} (b : β) (D : ℕ) :
    DecComp (fun _ => b) encB D :=
  dec_of_lin (MultiTapeTM.ComputableInOWithOutput.const b)

private theorem dec_ite {β : Type} {encB : β ↪ List Bool}
    {c : DecSnapInput → Bool} {f g : DecSnapInput → β} {D : ℕ}
    (hc : DecComp c encBool D) (hf : DecComp f encB D) (hg : DecComp g encB D) :
    DecComp (fun q => if c q then f q else g q) encB D :=
  weaken_same (hc.ite hf hg) 8 fun q => by
    have h0 : (encDecSnapIn q).length ≤ decSnapT D q := Nat.le_add_right _ _
    split_ifs <;> omega

private theorem dec_w {D : ℕ} : DecComp (fun q => q.w) encNat D :=
  dec_of_lin encDecSnapIn_w_inO

private theorem dec_raw {D : ℕ} : DecComp (fun q => q.raw) encBits D :=
  dec_of_lin encDecSnapIn_raw_inO

private theorem dec_writesRaw {D : ℕ} :
    DecComp (fun q => dropDelimited (dropDelimited q.raw)) encBits D :=
  (ComputableInDegree.of_dropDelimited (encIn := encBits) (encMid := encBits)
    fun _ => rfl).inO_one.comp_linear
    ((ComputableInDegree.of_dropDelimited (encIn := encBits) (encMid := encBits)
      fun _ => rfl).inO_one.comp_linear dec_raw)

private theorem decSnapW_mul_le_decSnapT {D : ℕ} (hD : 1 ≤ D) (q : DecSnapInput) :
    (q.raw.length + 1) * decSnapW q ≤ decSnapT D q := by
  unfold decSnapT
  exact (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : D ≠ 0) _)).trans (Nat.le_add_left _ _)

private theorem dec_comp_pow {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} {g : DecSnapInput → α} {T_f : α → ℕ}
    {e_f w_f : DecSnapInput → ℕ} {D d D' C K_l c_l : ℕ}
    (hC : 1 ≤ C) (hDD' : D ≤ D') (hdD' : d ≤ D')
    (hf : TMCompO f encA encB T_f T_f) (hg : DecComp g encA D)
    (hTf : ∀ q, T_f (g q) ≤ e_f q + (q.raw.length + 1) * (w_f q) ^ d)
    (he_f : ∀ q, e_f q ≤ K_l * decSnapT D' q + c_l)
    (hw_f : ∀ q, w_f q ≤ C * decSnapW q) :
    DecComp (fun q => f (g q)) encB D' :=
  comp_of_pow_budget (T := decSnapT) (len := fun q => q.raw.length) (W := decSnapW) (c_n := 1)
    hC decSnapW_pos hdD' (decSnapT_mono hDD')
    (fun _ => Nat.le_add_left _ _) hf hg
    (by simpa only [one_mul] using hTf) he_f hw_f

private theorem dec_poly_of_W {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {g : DecSnapInput → α} {h : α → β} {D K k : ℕ}
    (hg : DecComp g encA D) (hbd : ∀ q, (encA (g q)).length + 1 ≤ K * (decSnapW q) ^ k)
    (hh : TMPoly h encA encB) :
    ∃ d, DecComp (fun q => h (g q)) encB (max D (k * d)) := by
  obtain ⟨d, _, hdeg⟩ := hh.exists_degree
  refine ⟨d, weaken_same (hdeg.inO.comp hg) (K ^ d + 4) fun q => ?_⟩
  have h1 : ((encA (g q)).length + 1) ^ d ≤ K ^ d * (decSnapW q) ^ (k * d) := by
    calc ((encA (g q)).length + 1) ^ d
        ≤ (K * (decSnapW q) ^ k) ^ d := Nat.pow_le_pow_left (hbd q) d
      _ = K ^ d * (decSnapW q) ^ (k * d) := by rw [mul_pow, ← pow_mul]
  have h2 : (decSnapW q) ^ (k * d) ≤ decSnapT (max D (k * d)) q := by
    have hpow := Nat.pow_le_pow_right (decSnapW_pos q) (le_max_right D (k * d))
    exact (hpow.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans (Nat.le_add_left _ _)
  have h3 := decSnapT_mono (le_max_left D (k * d)) q
  have h4 := Nat.mul_le_mul_left (K ^ d) h2
  have hsp : (K ^ d + 4) * (decSnapT (max D (k * d)) q + 1) =
      K ^ d * decSnapT (max D (k * d)) q + 4 * decSnapT (max D (k * d)) q + K ^ d + 4 := by ring
  omega

/-- Local input record for polynomial-time snapshot header length checking. -/
private structure DecHdrLenInput where
  pcLen : ℕ
  maxPCSize : ℕ
  regsLen : ℕ
  regs : ℕ
  w : ℕ
  deriving DecidableEq

private enc_structure encDecHdrLenInput : DecHdrLenInput where
  pcLen : encNat, maxPCSize : encNat, regsLen : encNat, regs : encNat, w : encNat

/-- Local input record for polynomial-time snapshot header parsing. -/
private structure DecHdrInput where
  maxPC : ℕ
  regs : ℕ
  w : ℕ
  pcRaw : List Bool
  regsRaw : List Bool
  deriving DecidableEq

private enc_structure encDecHdrInput : DecHdrInput where
  maxPC : encNat, regs : encNat, w : encNat, pcRaw : encBits, regsRaw : encBits

/-- Local output record for polynomial-time snapshot header parsing. -/
private structure DecHdrOutput where
  ok : Bool
  pc : ℕ
  regs : List ℕ
  deriving DecidableEq

private enc_structure encDecHdrOutput : DecHdrOutput where
  ok : encBool, pc : encNat, regs : (encList encNat)

private def decHdrEval (p : DecHdrInput) : DecHdrOutput :=
  let pc := ofBits p.pcRaw
  let regs := (frames p.regsRaw).map ofBits
  ⟨decide (pc ≤ p.maxPC) && decide (regs.length = p.regs) &&
      regs.all (fun v => decide (Fits p.w v)),
    pc, regs⟩

private theorem dec_hdr_poly :
    TMPoly decHdrEval encDecHdrInput encDecHdrOutput := by
  open MultiTapeTM.ComputableInPolyTime in
  have hmaxPC := encDecHdrInput_maxPC_polyTime id'
  have hr := encDecHdrInput_regs_polyTime id'
  have hw := encDecHdrInput_w_polyTime id'
  have hpc := bitsToNat.comp (encDecHdrInput_pcRaw_polyTime id')
  have hregs := (map bitsToNat).comp (computableInPolyTime_frames.comp
    (encDecHdrInput_regsRaw_polyTime id'))
  have hlen := unary_to_binary.comp ((length_list encNat).comp hregs)
  have hfit_all : TMPoly (fun p : DecHdrInput =>
      ((frames p.regsRaw).map ofBits).all fun v => decide (Fits p.w v))
      encDecHdrInput encBool := by
    have hnot := anyWithEncoding (encA := encNat) (encL := encList encNat)
      (htest := bool_not.comp (nat_fits_polyTime (fst encNat encNat) (snd encNat encNat)))
      hw hregs
    exact (bool_not.comp hnot).of_enc_eq fun p => congrArg encBool (by
      have hall_any : ∀ (l : List ℕ) (f : ℕ → Bool), l.all f = !l.any fun x => !f x := by
        intro l f
        induction l with
        | nil => rfl
        | cons x t ih => cases f x <;> simp [ih]
      simpa only [Function.comp_apply] using hall_any _ _)
  have hok := bool_and' (bool_and' (binary_le' hpc hmaxPC) (decide_eq' hlen hr)) hfit_all
  exact (encDecHdrOutput_mk_polyTime hok hpc hregs).of_enc_eq fun _ => rfl

private def decHdrLenOk (q : DecSnapInput) : Bool :=
  decide ((undelimit q.raw).length ≤ q.maxPC.size) &&
    decide ((undelimit (dropDelimited q.raw)).length ≤ q.regs * (2 * q.w + 1) + 4)

private def decSafeWrites (q : DecSnapInput) : List RAMWriteEntry :=
  if prefilterFrames (3 * q.w + 2) q.raw.length (dropDelimited (dropDelimited q.raw)) then
    (frames (dropDelimited (dropDelimited q.raw))).map decodeRAMWriteEntry
  else []

private def decHdrResult (q : DecSnapInput) : DecHdrOutput :=
  if decHdrLenOk q then
    decHdrEval ⟨q.maxPC, q.regs, q.w, undelimit q.raw, undelimit (dropDelimited q.raw)⟩
  else ⟨false, 0, []⟩

private theorem dec_hdr_inO :
    ∃ D : ℕ, 2 ≤ D ∧ DecComp decHdrResult encDecHdrOutput D := by
  -- Phase 1: Linear-time extraction of header bounds and raw header slices.
  have hmaxPC : DecComp (fun q => q.maxPC) encNat 2 :=
    dec_of_lin (encDecSnapBounds_maxPC_inO.comp_linear encDecSnapIn_bounds_inO)
  have hr : DecComp (fun q => q.regs) encNat 2 :=
    dec_of_lin (encDecSnapBounds_regs_inO.comp_linear encDecSnapIn_bounds_inO)
  have hpcRaw : DecComp (fun q => undelimit q.raw) encBits 2 :=
    (ComputableInDegree.of_undelimit (encIn := encBits) (encMid := encBits)
      fun _ => rfl).inO_one.comp_linear dec_raw
  have hregsRaw : DecComp (fun q => undelimit (dropDelimited q.raw)) encBits 2 :=
    (ComputableInDegree.of_undelimit (encIn := encBits) (encMid := encBits)
      fun _ => rfl).inO_one.comp_linear
      ((ComputableInDegree.of_dropDelimited (encIn := encBits) (encMid := encBits)
        fun _ => rfl).inO_one.comp_linear dec_raw)
  have hmaxPC_sz : DecComp (fun q => q.maxPC.size) encNat 2 :=
    (MultiTapeTM.ComputableInOWithOutput.lengthNat.comp_linear
      ((MultiTapeTM.ComputableInOWithOutput.of_eq (encIn := encNat) (encMid := encBits)
        fun _ => rfl).comp_linear hmaxPC)).of_enc_eq fun q =>
      congrArg encNat (Nat.size_eq_bits_len q.maxPC).symm
  -- Phase 2: Check header length bounds in poly(`decSnapW q`) time.
  have hlenOk_poly : TMPoly (fun p : DecHdrLenInput =>
      decide (p.pcLen ≤ p.maxPCSize) && decide (p.regsLen ≤ p.regs * (2 * p.w + 1) + 4))
      encDecHdrLenInput encBool := by
    open MultiTapeTM.ComputableInPolyTime in
    have h1 := binary_le' (encDecHdrLenInput_pcLen_polyTime id')
      (encDecHdrLenInput_maxPCSize_polyTime id')
    have h2 := binary_le' (encDecHdrLenInput_regsLen_polyTime id')
      (binary_add'
        (binary_mul' (encDecHdrLenInput_regs_polyTime id')
          (binary_add' (binary_mul' (const 2) (encDecHdrLenInput_w_polyTime id')) (const 1)))
        (const 4))
    exact bool_and' h1 h2
  have hlenIn : DecComp (fun q =>
      (⟨(undelimit q.raw).length, q.maxPC.size,
        (undelimit (dropDelimited q.raw)).length, q.regs, q.w⟩ : DecHdrLenInput))
      encDecHdrLenInput 2 :=
    weaken_same (T' := decSnapT 2)
      (encDecHdrLenInput_mk_inO
        (MultiTapeTM.ComputableInOWithOutput.lengthNat.comp_linear hpcRaw) hmaxPC_sz
        (MultiTapeTM.ComputableInOWithOutput.lengthNat.comp_linear hregsRaw) hr (dec_w (D := 2)))
      8 fun _ => by omega
  obtain ⟨dlen, hhdrLenOk⟩ := dec_poly_of_W (k := 1) (K := 32) hlenIn (fun q => by
    rw [encDecHdrLenInput_apply, encDecHdrLenInputFields,
      length_encProd, length_encProd, length_encProd, length_encProd]
    dsimp only [Function.comp_apply]
    have h1 : (encNat (undelimit q.raw).length).length ≤ (q.raw.length + q.w + 1).size := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le_size ((length_undelimit_le q.raw).trans (by omega))
    have h3 : (encNat (undelimit (dropDelimited q.raw)).length).length ≤
        (q.raw.length + q.w + 1).size := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le_size
        (((length_undelimit_le _).trans (length_dropDelimited_le q.raw)).trans (by omega))
    have := length_encNat_le_self q.maxPC.size
    have := length_encNat_le_self q.regs
    have := length_encNat_le_self q.w
    unfold decSnapW
    simp only [pow_one]
    omega) hlenOk_poly
  let D1 := max 2 dlen
  have h2_D1 : 2 ≤ D1 := le_max_left _ _
  have hhdrLenOk1 : DecComp decHdrLenOk encBool D1 :=
    (dec_lift (d := max 2 (1 * dlen)) (D := D1) (by rw [one_mul]) hhdrLenOk).of_enc_eq
      fun _ => rfl
  -- Phase 3: Guarded header decoding via `dec_hdr_poly`.
  have hsafeHdrIn : DecComp (fun q =>
      if decHdrLenOk q then
        (⟨q.maxPC, q.regs, q.w, undelimit q.raw, undelimit (dropDelimited q.raw)⟩ : DecHdrInput)
      else ⟨0, 0, 0, [], []⟩)
      encDecHdrInput D1 :=
    dec_ite hhdrLenOk1
      (weaken_same (T' := decSnapT D1)
        (encDecHdrInput_mk_inO (dec_lift h2_D1 hmaxPC) (dec_lift h2_D1 hr) (dec_w (D := D1))
          (dec_lift h2_D1 hpcRaw) (dec_lift h2_D1 hregsRaw))
        8 fun _ => by omega)
      (dec_const (⟨0, 0, 0, [], []⟩ : DecHdrInput) D1)
  obtain ⟨dhdr, hhdrRes0⟩ := dec_poly_of_W (k := 2) (K := 64) hsafeHdrIn (fun q => by
    have hWsq : decSnapW q ≤ (decSnapW q) ^ 2 := Nat.le_self_pow two_ne_zero _
    rw [encDecHdrInput_apply, encDecHdrInputFields,
      length_encProd, length_encProd, length_encProd, length_encProd]
    split_ifs with h
    · simp only [decHdrLenOk, Bool.and_eq_true, decide_eq_true_eq] at h
      dsimp only
      have h1 : (encNat q.maxPC).length = q.maxPC.size := by rw [encNat_apply, Nat.size_eq_bits_len]
      have := length_encNat_le_self q.regs
      have := length_encNat_le_self q.w
      have hW_def : q.maxPC.size + q.regs + q.w + Nat.size (q.raw.length + q.w + 1) + 1 =
          decSnapW q := rfl
      have hrw : q.regs * (2 * q.w + 1) ≤ 3 * (decSnapW q) ^ 2 := by
        nlinarith [decSnapW_pos q]
      simp only [encBits_apply]
      nlinarith [decSnapW_pos q]
    · simp only [encNat_apply, encBits_apply, Nat.zero_bits, List.length_nil]
      nlinarith [decSnapW_pos q]) dec_hdr_poly
  let D2 := max D1 (2 * dhdr)
  refine ⟨D2, h2_D1.trans (le_max_left _ _),
    (dec_ite (dec_lift (D := D2) (le_max_left _ _) hhdrLenOk1) hhdrRes0
      (dec_const (⟨false, 0, []⟩ : DecHdrOutput) D2)).of_enc_eq fun q =>
        congrArg encDecHdrOutput (by
          dsimp only [Function.comp_apply, decHdrResult]
          split_ifs <;> rfl)⟩

private theorem dec_prefilter_inO :
    ∃ D : ℕ, 2 ≤ D ∧
      DecComp (fun q =>
        prefilterFrames (3 * q.w + 2) q.raw.length (dropDelimited (dropDelimited q.raw)))
        encBool D := by
  have hrawLen : DecComp (fun q => q.raw.length) encNat 2 :=
    MultiTapeTM.ComputableInOWithOutput.lengthNat.comp_linear dec_raw
  obtain ⟨dw3, hw3⟩ := dec_poly_of_W (k := 1) (K := 4) (dec_w (D := 2))
    (fun q => by
      have hw_le : q.w ≤ decSnapW q := by
        unfold decSnapW
        omega
      have := (length_encNat_le_self q.w).trans hw_le
      have := decSnapW_pos q
      simp only [pow_one]
      omega)
    (by polytime : MultiTapeTM.ComputableInPolyTime (fun x : ℕ => 3 * x + 2) encNat encNat)
  obtain ⟨dpf, hpf0⟩ := computableInO_prefilterFrames
  let D3 := max (max 2 dw3) dpf
  have h2_D3 : 2 ≤ D3 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hsz1 : ∀ q : DecSnapInput, (3 * q.w + 2).size ≤ 4 * decSnapW q := fun q => by
    have := Nat.size_le_self (3 * q.w + 2)
    have : q.w + 1 ≤ decSnapW q := by
      unfold decSnapW
      omega
    omega
  have hsz2 : ∀ q : DecSnapInput, q.raw.length.size ≤ decSnapW q := fun q =>
    (Nat.size_le_size (by omega : q.raw.length ≤ q.raw.length + q.w + 1)).trans (by
      unfold decSnapW
      omega)
  refine ⟨D3, h2_D3, dec_comp_pow (D' := D3) (C := 8) (K_l := 32) (c_l := 16) (by decide) le_rfl
    (le_max_right _ _) hpf0
    (dec_prod (dec_prod
      (dec_lift (d := max 2 (1 * dw3)) (D := D3) (by
        dsimp only [D3]
        omega) hw3)
      (dec_lift h2_D3 hrawLen)) (dec_writesRaw (D := D3)))
    (fun q => Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
      dsimp only
      have := (length_dropDelimited_le (dropDelimited q.raw)).trans (length_dropDelimited_le q.raw)
      omega)) _)
    (fun q => ?_) (fun q => by
      dsimp only
      have := hsz1 q
      have := hsz2 q
      have := decSnapW_pos q
      omega)⟩
  rw [length_encProd, length_encProd]
  dsimp only
  rw [encNat_apply, Nat.size_eq_bits_len, encNat_apply, Nat.size_eq_bits_len, encBits_apply]
  have hWT := decSnapW_mul_le_decSnapT (by omega : 1 ≤ D3) q
  have hW_T : decSnapW q ≤ decSnapT D3 q :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hWT
  have hq_T : q.raw.length + 1 ≤ decSnapT D3 q :=
    (Nat.le_mul_of_pos_right _ (decSnapW_pos q)).trans hWT
  have := (length_dropDelimited_le (dropDelimited q.raw)).trans (length_dropDelimited_le q.raw)
  have := hsz1 q
  have := hsz2 q
  omega

private theorem dec_safeWrites_inO :
    ∃ D : ℕ, 2 ≤ D ∧
      DecComp (fun q =>
        prefilterFrames (3 * q.w + 2) q.raw.length (dropDelimited (dropDelimited q.raw)))
        encBool D ∧
      DecComp decSafeWrites (encList encRAMWriteEntry) D := by
  obtain ⟨D3, h2_D3, hpreW⟩ := dec_prefilter_inO
  obtain ⟨dmap, hmapW⟩ := ComputableInOWithOutput.streamMap decodeRAMWriteEntry_polyTime
  let D4 := max D3 dmap
  have hD3_D4 : D3 ≤ D4 := le_max_left _ _
  have hsafeFrames : DecComp (fun q =>
      if prefilterFrames (3 * q.w + 2) q.raw.length (dropDelimited (dropDelimited q.raw)) then
        frames (dropDelimited (dropDelimited q.raw)) else []) (encList encBits) D3 :=
    dec_ite hpreW (computableInDegree_frames.inO_one.comp_linear (dec_writesRaw (D := D3)))
      (dec_const [] D3)
  have hsafeWsW : DecComp decSafeWrites (encList encRAMWriteEntry) D4 :=
    (dec_comp_pow (C := 8) (K_l := 16) (c_l := 0) (by decide) hD3_D4 (le_max_right _ _)
      hmapW hsafeFrames
      (fun q => Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
        split_ifs with h
        · have := (prefilterFrames_sound h).1
          omega
        · simp)) _)
      (fun q => by
        split_ifs with h
        · obtain ⟨hflen, hfel⟩ := prefilterFrames_sound h
          have hw_le_W : q.w + 1 ≤ decSnapW q := by
            unfold decSnapW
            omega
          have hl := (length_encList_le encBits _ (b := 6 * decSnapW q) fun u hu => by
              have := hfel u hu
              simp only [encBits_apply]
              omega).trans
            (Nat.mul_le_mul hflen (by omega : 2 * (6 * decSnapW q) + 1 ≤ 16 * decSnapW q))
          have hWT := decSnapW_mul_le_decSnapT (by omega : 1 ≤ D4) q
          have h16 := Nat.mul_le_mul_left 16 hWT
          nlinarith
        · simp)
      (fun q => by
        have hW1 := decSnapW_pos q
        split_ifs with h
        · have hw_le_W : q.w + 1 ≤ decSnapW q := by
            unfold decSnapW
            omega
          have := listMax_le (f := fun a : List Bool => (encBits a).length) fun u hu => by
            have := (prefilterFrames_sound h).2 u hu
            simp only [encBits_apply]
            omega
          omega
        · simp only [listMax, List.map_nil, List.foldr_nil]
          omega)).of_enc_eq fun q =>
      congrArg (encList encRAMWriteEntry) (by
        dsimp only [Function.comp_apply, decSafeWrites]
        split_ifs <;> rfl)
  exact ⟨D4, h2_D3.trans hD3_D4, dec_lift hD3_D4 hpreW, hsafeWsW⟩

/-- Quasilinear time/space bound for `decodeFlatSparseSnap`. -/
theorem computableInO_decodeFlatSparseSnap :
    ∃ D : ℕ, 2 ≤ D ∧
      DecComp (fun q => decodeFlatSparseSnap q.maxPC q.regs q.w q.raw)
        (encOption encFlatSparseSnap) D := by
  -- Phase 1: Combine header decoding, frame prefiltering, and write decoding.
  obtain ⟨D2, h2_D2, hhdr⟩ := dec_hdr_inO
  obtain ⟨D4, h2_D4, hpreW, hsafeWsW⟩ := dec_safeWrites_inO
  obtain ⟨dwf, hwf0⟩ := computableInO_checkWritesWF
  let D5 := max (max D2 D4) dwf
  have hD2_D5 : D2 ≤ D5 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hD4_D5 : D4 ≤ D5 := le_trans (le_max_right _ _) (le_max_left _ _)
  have h2_D5 : 2 ≤ D5 := h2_D2.trans hD2_D5
  -- Phase 2: Bound `decSafeWrites` entries to run `checkWritesWF` within `decSnapT D5`.
  have hel : ∀ q (e : RAMWriteEntry), e ∈ decSafeWrites q →
      (encRAMWriteEntry e).length ≤ 16 * decSnapW q := fun q e he => by
    dsimp only [decSafeWrites] at he
    split_ifs at he with h
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
      have := (prefilterFrames_sound h).2 u hu
      have := length_encRAMWriteEntry_decode_le u
      have : q.w + 1 ≤ decSnapW q := by
        unfold decSnapW
        omega
      omega
    · simp at he
  have hlen : ∀ q, (decSafeWrites q).length ≤ q.raw.length := fun q => by
    dsimp only [decSafeWrites]
    split_ifs with h
    · rw [List.length_map]
      exact (prefilterFrames_sound h).1
    · exact Nat.zero_le _
  have hwfW : DecComp (fun q => checkWritesWF q.w (decSafeWrites q)) encBool D5 :=
    dec_comp_pow (f := fun p : ℕ × List RAMWriteEntry => checkWritesWF p.1 p.2)
      (D' := D5) (C := 20) (K_l := 35) (c_l := 4) (by decide) le_rfl (le_max_right _ _) hwf0
      (dec_prod (dec_w (D := D5)) (dec_lift hD4_D5 hsafeWsW))
      (fun q => Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
        dsimp only
        have := hlen q
        omega)) _)
      (fun q => by
        rw [length_encProd]
        dsimp only
        have hWT := decSnapW_mul_le_decSnapT (Nat.le_trans (by decide : 1 ≤ 2) h2_D5) q
        have := decSnapW_pos q
        have hl := (length_encList_le encRAMWriteEntry (decSafeWrites q) (hel q)).trans
          (Nat.mul_le_mul (hlen q) (by omega : 2 * (16 * decSnapW q) + 1 ≤ 33 * decSnapW q))
        have hwl : (encNat q.w).length ≤ decSnapT D5 q :=
          ((length_encNat_le_self _).trans (by
            unfold decSnapW
            omega)).trans
            ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hWT)
        have h33 := Nat.mul_le_mul_left 33 hWT
        nlinarith)
      (fun q => by
        dsimp only
        have := listMax_le (hel q)
        have hws : q.w.size ≤ decSnapW q :=
          (Nat.size_le_self _).trans (by
            unfold decSnapW
            omega)
        have := decSnapW_pos q
        omega)
  -- Phase 3: Assemble the final guarded `Option FlatSparseSnap` output.
  have hhdr5 := dec_lift hD2_D5 hhdr
  have hsnapW := weaken_same (T' := decSnapT D5)
    (encFlatSparseSnap_mk_inO (encDecHdrOutput_pc_inO.comp_linear hhdr5)
      (encDecHdrOutput_regs_inO.comp_linear hhdr5)
      (dec_lift hD4_D5 hsafeWsW)) 8 fun _ => by omega
  have hboolAnd := (ComputableInDegree.of_finite (encIn := encProd encBool encBool)
    (encMid := encBool) fun p : Bool × Bool => p.1 && p.2).inO_one
  have hallOk := hboolAnd.comp_linear (dec_prod (hboolAnd.comp_linear (dec_prod
    (encDecHdrOutput_ok_inO.comp_linear hhdr5) (dec_lift hD4_D5 hpreW))) hwfW)
  have hfin := dec_ite hallOk
    ((ComputableInDegree.optionSome (enc₁ := encFlatSparseSnap)
      (enc := encOption encFlatSparseSnap)).inO_one.comp_linear hsnapW)
    (dec_const none D5)
  refine ⟨D5, h2_D5, hfin.of_enc_eq (g := fun q => decodeFlatSparseSnap q.maxPC q.regs q.w q.raw)
    fun q => congrArg (encOption encFlatSparseSnap) ?_⟩
  simp only [decodeFlatSparseSnap, Function.comp_apply, decSafeWrites, decHdrResult, decHdrEval]
  have h1_def : (decide ((undelimit q.raw).length ≤ q.maxPC.size) &&
      decide ((undelimit (dropDelimited q.raw)).length ≤ q.regs * (2 * q.w + 1) + 4)) =
      decHdrLenOk q := rfl
  rw [h1_def]
  by_cases h1 : decHdrLenOk q = true
  · simp only [h1, ↓reduceIte]
    by_cases h3 : prefilterFrames (3 * q.w + 2) q.raw.length
        (dropDelimited (dropDelimited q.raw)) = true
    · simp only [h3, ↓reduceIte]
      by_cases hwf : checkWritesWF q.w
          ((frames (dropDelimited (dropDelimited q.raw))).map decodeRAMWriteEntry) = true <;>
        simp [hwf]
    · simp [h3]
  · simp [h1]

end DecoderComplexity

end Cslib.WordRAM
