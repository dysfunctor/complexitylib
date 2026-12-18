/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.CSP.Model
public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.Scan
public import CslibFrontier.Computability.WordRAM.Realization.Structure
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Node descriptor framing invariants and generic DP table-fill lemma

This module provides the shared node-descriptor machinery used across all three parallel node
handler modules (`LeafIntro`, `Forget`, and `Join`) as well as `NodeStep`/`Pass`:

* `writeDescProg`: writes a 4-word node descriptor `[bagPtr, bagLen, tblPtr, tblLen]`.
* `FrameOutsideRange`: framing invariant preserving all previously allocated words outside a
  single descriptor slice `[lo, hi)`.
* `NodeDescAt`: semantic invariant tying a 4-word descriptor slot to `bagList S` and
  `dpInstTree counting q cs vars S`.
* `tableFillProg_framed`: generic indexed loop specification used by `introFillProg`,
  `forgetFillProg`, and `joinFillProg`.

## Main definitions

* `Cslib.Algorithms.WordRAM.TreeDecomposition.DescWriteArgs`: arguments for `writeDescProg`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.writeDescProg`: 4-word node descriptor writer.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.NodeDescAt`: descriptor-slot invariant for a subtree.

## Main results

* `Cslib.Algorithms.WordRAM.TreeDecomposition.writeDescProg_framed`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.writeDescProg_spec`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.writeDescProg_realizes`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.writeDescProg_nodeDescAt`: correctness, framing,
  `NodeDescAt` establishment, and realization of `writeDescProg`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.NodeDescAt.frame`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.NodeDescAt.mono_frontier`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.nodeHandler_of_framedTriple`: descriptor framing and
  handler unpacking lemmas.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.tableFillProg_spec`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.tableFillProg_framed`: shared DP table-fill lemmas.
-/

public section

namespace Cslib.Algorithms.WordRAM.TreeDecomposition

open SimpleGraph
open Cslib.Algorithms.Lean.TreeDecomposition
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Descriptor writes, framing invariants, and the four nice-tree node handlers -/

/-- Register arguments for the 4-word node descriptor writer `writeDescProg`. -/
structure DescWriteArgs where
  /-- Base address of the 4-word descriptor slot for the current tree node. -/
  dCur : ℕ
  /-- Base address of the materialized bag slice. -/
  bagPtr : ℕ
  /-- Length of the materialized bag slice. -/
  bagLen : ℕ
  /-- Base address of the DP table slice. -/
  tblPtr : ℕ
  /-- Length of the DP table slice (`q ^ bagLen`). -/
  tblLen : ℕ

/-- Faithful five-word encoding of `DescWriteArgs`. -/
word_enc_structure encDescWriteArgs : DescWriteArgs where
  dCur : wordWords, bagPtr : wordWords, bagLen : wordWords, tblPtr : wordWords, tblLen : wordWords

instance : WordEncoding DescWriteArgs := ⟨5, encDescWriteArgs⟩

/-- Write the 4-word descriptor `[bagPtr, bagLen, tblPtr, tblLen]` at `a.dCur`. -/
def writeDescProg (a : DescWriteArgs) : Memory.Prog Unit := do
  Memory.write a.dCur a.bagPtr
  Memory.write (a.dCur + 1) a.bagLen
  Memory.write (a.dCur + 2) a.tblPtr
  Memory.write (a.dCur + 3) a.tblLen

/-- Framed-triple specification for `writeDescProg`: writes `[bagPtr, bagLen, tblPtr, tblLen]`
into `[a.dCur, a.dCur + 4)` in 4 memory operations without changing the frontier. -/
theorem writeDescProg_framed {w : ℕ} (a : DescWriteArgs) {s : Memory.State}
    (hd : a.dCur + 4 ≤ s.frontier)
    (hbp : Fits w a.bagPtr) (hbl : Fits w a.bagLen)
    (htp : Fits w a.tblPtr) (htl : Fits w a.tblLen) :
    Memory.FramedTriple w s (writeDescProg a) 4 (Set.Ico a.dCur (a.dCur + 4)) fun _ s₁ =>
      s₁.frontier = s.frontier ∧
      s₁.mem a.dCur = a.bagPtr ∧
      s₁.mem (a.dCur + 1) = a.bagLen ∧
      s₁.mem (a.dCur + 2) = a.tblPtr ∧
      s₁.mem (a.dCur + 3) = a.tblLen := by
  unfold writeDescProg
  framed_triple
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := omega) only [Function.update_of_ne, Function.update_self]

/-- Convert `Memory.Modifies (Set.Ico lo hi)` into `FrameOutsideRange lo hi`. -/
private theorem frameOutsideRange_of_modifies_Ico {lo hi : ℕ} {s₀ s₁ : Memory.State}
    (h : Memory.Modifies (Set.Ico lo hi) s₀ s₁) : FrameOutsideRange lo hi s₀ s₁ :=
  ⟨h.1, fun x hx hout => h.2 x hx (by simp; omega)⟩

/-- Memory validity, descriptor storage, and range-framing spec for `writeDescProg`. -/
theorem writeDescProg_spec {w : ℕ} (a : DescWriteArgs) {s : Memory.State}
    (hd : a.dCur + 4 ≤ s.frontier)
    (hbp : Fits w a.bagPtr) (hbl : Fits w a.bagLen)
    (htp : Fits w a.tblPtr) (htl : Fits w a.tblLen) :
    let s₁ := (Memory.spec 0).clientState s (writeDescProg a)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (writeDescProg a)) ∧
    s₁.frontier = s.frontier ∧
    FrameOutsideRange a.dCur (a.dCur + 4) s s₁ ∧
    s₁.mem a.dCur = a.bagPtr ∧
    s₁.mem (a.dCur + 1) = a.bagLen ∧
    s₁.mem (a.dCur + 2) = a.tblPtr ∧
    s₁.mem (a.dCur + 3) = a.tblLen ∧
    memoryCost (writeDescProg a) s ≤ 4 := by
  obtain ⟨hv, hc, hm, hfr, h0, h1, h2, h3⟩ :=
    framedTriple_iff_realization.mp (writeDescProg_framed a hd hbp hbl htp htl)
  exact ⟨hv, hfr, frameOutsideRange_of_modifies_Ico hm, h0, h1, h2, h3, hc⟩

/-- Exact-basis Word-RAM realization certificate for `writeDescProg`. -/
theorem writeDescProg_realizes :
    Realizes .exact writeDescProg WordEncoding.encode WordEncoding.encode
      (fun w a _ => Fits w (a.dCur + 3))
      (fun _ _ => 0) := by
  unfold writeDescProg
  realize
  · exact h.of_le (by omega)
  · exact h.of_le (by omega)
  · exact h

/-- Invariant asserting that descriptor slot `[d, d + 4)` in memory `s` correctly references
the materialized bag and DP table of subtree `S`, both allocated at or above `F_lo`. -/
structure NodeDescAt (F_lo : ℕ) (counting : Bool) (q : ℕ)
    (cs : List (ConstraintTable q)) (vars : List ℕ) (S : NiceTree ℕ) (d : ℕ)
    (s : Memory.State) : Prop where
  /-- Descriptor slot lies strictly below the dynamic allocation threshold `F_lo`. -/
  desc_hi : d + 4 ≤ F_lo
  /-- Materialized bag pointer lies at or above `F_lo`. -/
  bag_lo : F_lo ≤ s.mem d
  /-- Stored bag length equals `(bagList S).length`. -/
  bag_len : s.mem (d + 1) = (bagList S).length
  /-- Materialized bag slice agrees with `bagList S`. -/
  bag_holds : HoldsIn (s.mem d) (bagList S) s
  /-- Materialized DP table pointer lies at or above `F_lo`. -/
  tbl_lo : F_lo ≤ s.mem (d + 2)
  /-- Stored DP table length equals `q ^ (bagList S).length`. -/
  tbl_len : s.mem (d + 3) = q ^ (bagList S).length
  /-- Materialized DP table slice agrees with `dpInstTree counting q cs vars S`. -/
  tbl_holds : HoldsIn (s.mem (d + 2)) (dpInstTree counting q cs vars S) s

/-- The descriptor's materialized bag slice ends at or below `s.frontier`. -/
theorem NodeDescAt.bag_end_le {F_lo : ℕ} {counting : Bool} {q : ℕ}
    {cs : List (ConstraintTable q)} {vars : List ℕ} {S : NiceTree ℕ} {d : ℕ}
    {s : Memory.State} (h : NodeDescAt F_lo counting q cs vars S d s) :
    s.mem d + (bagList S).length ≤ s.frontier :=
  h.bag_holds.1

/-- The descriptor's materialized DP table slice ends at or below `s.frontier`. -/
theorem NodeDescAt.tbl_end_le {F_lo : ℕ} {counting : Bool} {q : ℕ}
    {cs : List (ConstraintTable q)} {vars : List ℕ} {S : NiceTree ℕ} {d : ℕ}
    {s : Memory.State} (h : NodeDescAt F_lo counting q cs vars S d s) :
    s.mem (d + 2) + q ^ (bagList S).length ≤ s.frontier :=
  length_dpInstTree counting q cs vars S ▸ h.tbl_holds.1

/-- Any valid `NodeDescAt F_lo` implies `F_lo ≤ s.frontier`. -/
theorem NodeDescAt.frontier_ge {F_lo : ℕ} {counting : Bool} {q : ℕ}
    {cs : List (ConstraintTable q)} {vars : List ℕ} {S : NiceTree ℕ} {d : ℕ}
    {s : Memory.State} (h : NodeDescAt F_lo counting q cs vars S d s) :
    F_lo ≤ s.frontier :=
  h.bag_lo.trans ((Nat.le_add_right _ _).trans h.bag_holds.1)

/-- Frame `NodeDescAt` across writes strictly restricted to `[lo, hi)` (with `hi ≤ F_lo`). -/
theorem NodeDescAt.frame {F_lo : ℕ} {counting : Bool} {q : ℕ}
    {cs : List (ConstraintTable q)} {vars : List ℕ} {S : NiceTree ℕ} {d lo hi : ℕ}
    {s₀ s₁ : Memory.State} (h : NodeDescAt F_lo counting q cs vars S d s₀)
    (hd : d + 4 ≤ lo ∨ hi ≤ d) (hhi : hi ≤ F_lo)
    (hf : FrameOutsideRange lo hi s₀ s₁) :
    NodeDescAt F_lo counting q cs vars S d s₁ := by
  have hFlo_fr := h.frontier_ge
  have hdesc := h.desc_hi
  obtain ⟨hm0, hm1, hm2, hm3⟩ : s₁.mem d = s₀.mem d ∧ s₁.mem (d + 1) = s₀.mem (d + 1) ∧
      s₁.mem (d + 2) = s₀.mem (d + 2) ∧ s₁.mem (d + 3) = s₀.mem (d + 3) := by
    refine ⟨hf.2 _ ?_ ?_, hf.2 _ ?_ ?_, hf.2 _ ?_ ?_, hf.2 _ ?_ ?_⟩ <;> omega
  exact
    ⟨h.desc_hi,
     hm0 ▸ h.bag_lo,
     hm1 ▸ h.bag_len,
     hm0 ▸ h.bag_holds.frame_outsideRange (.inr (le_trans hhi h.bag_lo)) hf,
     hm2 ▸ h.tbl_lo,
     hm3 ▸ h.tbl_len,
     hm2 ▸ h.tbl_holds.frame_outsideRange (.inr (le_trans hhi h.tbl_lo)) hf⟩

/-- Lift `NodeDescAt` monotonically across frontier-preserving allocations/writes. -/
theorem NodeDescAt.mono_frontier {F_lo : ℕ} {counting : Bool} {q : ℕ}
    {cs : List (ConstraintTable q)} {vars : List ℕ} {S : NiceTree ℕ} {d : ℕ}
    {s₀ s₁ : Memory.State}
    (h : NodeDescAt F_lo counting q cs vars S d s₀)
    (hp : PreservesBelow s₀.frontier s₀ s₁) :
    NodeDescAt F_lo counting q cs vars S d s₁ :=
  h.frame (.inr le_rfl) (by have := h.desc_hi; omega)
    (FrameOutsideRange.of_preservesBelow d d hp)

/-- Framed-triple rule writing a 4-word descriptor at `dCur` and establishing `NodeDescAt`
for subtree `S` while preserving `s.frontier`. -/
theorem writeDescProg_nodeDescAt {w F_lo : ℕ} {counting : Bool} {q : ℕ}
    {cs : List (ConstraintTable q)} {vars : List ℕ} {S : NiceTree ℕ}
    {dCur bagPtr tblPtr : ℕ} {s : Memory.State}
    (hdCur : dCur + 4 ≤ F_lo)
    (hbag_lo : F_lo ≤ bagPtr) (hbag : HoldsIn bagPtr (bagList S) s)
    (htbl_lo : F_lo ≤ tblPtr) (htbl : HoldsIn tblPtr (dpInstTree counting q cs vars S) s)
    (hbp : Fits w bagPtr) (hbl : Fits w (bagList S).length)
    (htp : Fits w tblPtr) (htl : Fits w (q ^ (bagList S).length)) :
    Memory.FramedTriple w s
      (writeDescProg ⟨dCur, bagPtr, (bagList S).length, tblPtr, q ^ (bagList S).length⟩) 4
      (Set.Ico dCur (dCur + 4)) fun _ sEnd =>
        sEnd.frontier = s.frontier ∧ NodeDescAt F_lo counting q cs vars S dCur sEnd := by
  have hd : dCur + 4 ≤ s.frontier :=
    hdCur.trans (hbag_lo.trans ((Nat.le_add_right _ _).trans hbag.1))
  refine (writeDescProg_framed (w := w)
    ⟨dCur, bagPtr, (bagList S).length, tblPtr, q ^ (bagList S).length⟩
    hd hbp hbl htp htl).weaken subset_rfl fun _ sEnd ⟨hfr, hm0, hm1, hm2, hm3⟩ hmod => ?_
  have hframe := frameOutsideRange_of_modifies_Ico hmod
  exact ⟨hfr, hdCur, hm0 ▸ hbag_lo, hm1,
    hm0 ▸ hbag.frame_outsideRange (.inr (hdCur.trans hbag_lo)) hframe,
    hm2 ▸ htbl_lo, hm3,
    hm2 ▸ htbl.frame_outsideRange (.inr (hdCur.trans htbl_lo)) hframe⟩

/-- Unpack a node-handler `FramedTriple` modifying `[dCur, dCur + 4)` into validity, frontier
bound, `FrameOutsideRange`, `NodeDescAt`, and cost bound. -/
theorem nodeHandler_of_framedTriple {w F_lo dCur cost frBound : ℕ} {counting : Bool} {q : ℕ}
    {cs : List (ConstraintTable q)} {vars : List ℕ} {S : NiceTree ℕ}
    {prog : Memory.Prog Unit} {s : Memory.State}
    (hft : Memory.FramedTriple w s prog cost (Set.Ico dCur (dCur + 4)) fun _ sEnd =>
      sEnd.frontier ≤ frBound ∧ NodeDescAt F_lo counting q cs vars S dCur sEnd) :
    let sEnd := (Memory.spec 0).clientState s prog
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    sEnd.frontier ≤ frBound ∧
    FrameOutsideRange dCur (dCur + 4) s sEnd ∧
    NodeDescAt F_lo counting q cs vars S dCur sEnd ∧
    memoryCost prog s ≤ cost := by
  obtain ⟨hv, hc, hm, hfr, hdesc⟩ := framedTriple_iff_realization.mp hft
  exact ⟨hv, hfr, frameOutsideRange_of_modifies_Ico hm, hdesc, hc⟩

/-- Generic invariant-preserving loop specification for filling a contiguous DP table slice
`[tblPtr, tblPtr + tblLen)` in index order `0, 1, ..., tblLen - 1`. -/
theorem tableFillProg_spec {α : Type} {w : ℕ} (step : α × ℕ → Memory.Prog ℕ)
    (a : α) (tblPtr tblLen stepCost : ℕ) (targetTbl : List ℕ) (s : Memory.State)
    (Inv : Memory.State → Prop) (hinv : Inv s)
    (htarget_len : targetTbl.length = tblLen) (htbl_hi : tblPtr + tblLen ≤ s.frontier)
    (hstep : ∀ (k : ℕ) (t : Memory.State), (hk : k < tblLen) →
      let m := tblLen - (k + 1)
      Inv t → t.frontier = s.frontier → PreservesBelow tblPtr s t →
      HoldsIn tblPtr (targetTbl.take m) t →
      let entryVal := targetTbl[m]'(by
        have hm : tblLen - (k + 1) < tblLen := Nat.sub_lt (Nat.zero_lt_of_lt hk) (Nat.succ_pos k)
        simpa only [htarget_len] using hm)
      let t₁ : Memory.State := ⟨Function.update t.mem (tblPtr + m) entryVal, t.frontier⟩
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (step (a, m))) ∧
      (Memory.spec 0).clientState t (step (a, m)) = t₁ ∧
      (Memory.spec 0).clientResult t (step (a, m)) = m + 1 ∧
      Inv t₁ ∧
      memoryCost (step (a, m)) t ≤ stepCost) :
    let prog : Memory.Prog Unit := do let _ ← iterate step a tblLen 0; pure ()
    let s₁ := (Memory.spec 0).clientState s prog
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    s₁.frontier = s.frontier ∧
    PreservesBelow tblPtr s s₁ ∧
    HoldsIn tblPtr targetTbl s₁ ∧
    memoryCost prog s ≤ tblLen * stepCost := by
  have hloop := iterate_spec step (fun _ _ _ => True) w a stepCost tblLen
    (fun k c t => k = c ∧ Inv t ∧ t.frontier = s.frontier ∧ PreservesBelow tblPtr s t ∧
      HoldsIn tblPtr (targetTbl.take k) t) (fun _ => True) ?_ 0 s
    ⟨rfl, hinv, rfl, PreservesBelow.refl (by omega),
      by rw [List.take_zero]; exact HoldsIn.nil (by omega)⟩
  · obtain ⟨-, hv, hc, -, -, -, -, hfr, hp, hh⟩ := hloop
    rw [List.take_of_length_le htarget_len.le] at hh
    refine ⟨validHistory_bind_step hv (validHistory_pure w _ ()), ?_⟩
    rw [StateTransitionSpec.clientState_bind, memoryCost_bind', memoryCost_pure, Nat.add_zero]
    exact ⟨hfr, hp, hh, hc.trans_eq (Nat.mul_comm _ _)⟩
  rintro k hk _ t ⟨rfl, hI, hfr, hp, hh⟩
  have hm : tblLen - (tblLen - (k + 1) + 1) = k := by omega
  obtain ⟨hv, hst, hres, hI₁, hc⟩ := hstep (tblLen - (k + 1)) t (by omega) hI hfr hp (by rwa [hm])
  simp only [hm] at hv hst hres hI₁ hc
  have hk' : k < targetTbl.length := htarget_len ▸ hk
  have htake_len : (targetTbl.take k).length = k := List.length_take_of_le (by omega)
  have hh₁ := holdsIn_append_one (v := targetTbl[k]'hk') hh (by rw [htake_len, hfr]; omega)
  rw [htake_len, ← List.take_succ_eq_append_getElem hk'] at hh₁
  refine ⟨trivial, hv, hc, ?_⟩
  rw [hst, hres]
  exact ⟨rfl, fun _ h => absurd trivial h, rfl, hI₁, hfr,
    hp.trans (preservesBelow_write (Nat.le_add_right _ _) (by omega)), hh₁⟩

/-- `FramedTriple` wrapper around `tableFillProg_spec`: fills `[tblPtr, tblPtr + tblLen)` in
index order `m = 0, ..., tblLen - 1` when each step is given as a `Memory.FramedTriple`. -/
theorem tableFillProg_framed {α : Type} {w : ℕ} (step : α × ℕ → Memory.Prog ℕ)
    (a : α) (tblPtr tblLen stepCost : ℕ) (targetTbl : List ℕ) (s : Memory.State)
    (htarget_len : targetTbl.length = tblLen) (htbl_hi : tblPtr + tblLen ≤ s.frontier)
    (hstep : ∀ (m : ℕ) (hm : m < tblLen) (t : Memory.State),
      t.frontier = s.frontier → PreservesBelow tblPtr s t →
      HoldsIn tblPtr (targetTbl.take m) t →
      Memory.FramedTriple w t (step (a, m)) stepCost Set.univ fun r t' =>
        r = m + 1 ∧
        t' = ⟨Function.update t.mem (tblPtr + m) (targetTbl[m]'(htarget_len ▸ hm)),
          t.frontier⟩) :
    Memory.FramedTriple w s (do let _ ← iterate step a tblLen 0; pure ())
      (tblLen * stepCost) (Set.Ici tblPtr) fun _ s₁ =>
        s₁.frontier = s.frontier ∧ HoldsIn tblPtr targetTbl s₁ := by
  obtain ⟨hv, hfr, hp, htbl, hc⟩ :=
    tableFillProg_spec step a tblPtr tblLen stepCost targetTbl s (fun _ => True) trivial
      htarget_len htbl_hi fun k t hk _ hfr_t hp_t hh_t => by
        have hm : tblLen - (k + 1) < tblLen :=
          Nat.sub_lt (Nat.zero_lt_of_lt hk) (Nat.succ_pos k)
        obtain ⟨hv, hc, -, -, hr, hst⟩ :=
          Memory.FramedTriple.realization_of_frontier_eq
            ((hstep _ hm t hfr_t hp_t hh_t).mono le_rfl fun _ _ h => ⟨h.2 ▸ rfl, h⟩)
        exact ⟨hv, hst, hr, trivial, hc⟩
  exact framedTriple_iff_realization.mpr
    ⟨hv, hc, ⟨hfr.ge, fun x _ hx => hp.2.2 x (Nat.lt_of_not_ge hx)⟩, hfr, htbl⟩

end Cslib.Algorithms.WordRAM.TreeDecomposition
