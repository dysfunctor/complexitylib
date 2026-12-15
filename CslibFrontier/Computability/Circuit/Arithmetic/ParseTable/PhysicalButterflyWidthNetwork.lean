/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalButterflyNumbering
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyNetwork
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalClock

/-!
# The actual butterfly clock on the padded variable-width level

Only the two original slots carry full physical port strings. Extra arcs
carry the unique empty word. Restricting the padded words to the actual
ports is a bijection on assignments and preserves each local tensor, hence
also the contraction.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly.NativeWeightedBucket

/-- Every physical butterfly slot carries its port word. All padding slots
have width zero. -/
@[expose] def paddedButterflyWidth {h d : ℕ} (portWidth : ℕ) : Arc h d h → ℕ
  | ((_, slot), _) => if slot.val < 2 then portWidth else 0

/-- No padded arc is wider than the physical port. -/
theorem paddedButterflyWidth_le {h d : ℕ} (portWidth : ℕ) (a : Arc h d h) :
    paddedButterflyWidth portWidth a ≤ portWidth := by
  obtain ⟨⟨cursor, slot⟩, lane⟩ := a
  rw [paddedButterflyWidth]
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- An embedded actual arc has exactly the physical port width. -/
@[simp] theorem paddedButterflyWidth_numbered {h d : ℕ} (hd : 2 ≤ d) (portWidth : ℕ)
    (a : Butterfly.Arc h) :
    paddedButterflyWidth portWidth (numberedButterflyArc hd a) = portWidth := by
  obtain ⟨⟨cursor, lane⟩, side⟩ := a
  exact ite_eq_left (Bool.toNat_lt side)

/-- A padding slot contributes exactly one empty word to the contraction. -/
@[instance_reducible] def paddedButterflyWidth_padding {h d : ℕ} {portWidth : ℕ}
    {cursor : Fin h} {slot : Fin d} {lane : BitString h} (hSlot : 2 ≤ slot.val) :
    Unique (BitString (paddedButterflyWidth portWidth ((cursor, slot), lane))) := by
  rw [paddedButterflyWidth, ite_eq_right (Nat.not_lt_of_ge hSlot)]
  exact ⟨⟨fun _ => false⟩, fun x => funext fun i => i.elim0⟩

private def projectedButterflyArc {h d : ℕ} : Arc h d h → Butterfly.Arc h
  | ((cursor, slot), lane) => ((cursor, BitString.equivFin h lane), decide (slot.val = 1))

private theorem projected_numberedArc {h d : ℕ} (hd : 2 ≤ d) (a : Butterfly.Arc h) :
    projectedButterflyArc (numberedButterflyArc hd a) = a := by
  obtain ⟨⟨cursor, lane⟩, side⟩ := a
  cases side
  · change ((cursor, BitString.equivFin h ((BitString.equivFin h).symm lane)), false) = _
    rw [Equiv.apply_symm_apply]
  · change ((cursor, BitString.equivFin h ((BitString.equivFin h).symm lane)), true) = _
    rw [Equiv.apply_symm_apply]

private theorem numbered_projectedArc {h d : ℕ} (hd : 2 ≤ d)
    (cursor : Fin h) (slot : Fin d) (lane : BitString h) (live : slot.val < 2) :
    numberedButterflyArc hd (projectedButterflyArc ((cursor, slot), lane)) =
      ((cursor, slot), lane) := by
  have slotEq : butterflyPortSlot hd (decide (slot.val = 1)) = slot := by
    apply Fin.ext
    change (decide (slot.val = 1)).toNat = _
    by_cases he : slot.val = 1
    · simp only [he, decide_true, Bool.toNat_true]
    · have hz : slot.val = 0 := by omega
      simp only [hz, Nat.zero_ne_one, decide_false, Bool.toNat_false]
  change ((cursor, butterflyPortSlot hd (decide (slot.val = 1))),
      (BitString.equivFin h).symm (BitString.equivFin h lane)) = _
  rw [slotEq, Equiv.symm_apply_apply]

/-- Read the exact old word at a physical arc from the numbered assignment. -/
def readPaddedButterflyWord {h d portWidth : ℕ} (hd : 2 ≤ d)
    (words : (a : Arc h d h) → BitString (paddedButterflyWidth portWidth a))
    (a : Butterfly.Arc h) : BitString portWidth :=
  paddedButterflyWidth_numbered hd portWidth a ▸ words (numberedButterflyArc hd a)

private theorem word_cast_injective {a b : ℕ} (eq : a = b) :
    Function.Injective (fun x : BitString a => (eq ▸ x : BitString b)) := by
  cases eq
  exact fun _ _ h => h

private theorem word_cast_back {a b : ℕ} (eq : a = b) (x : BitString b) :
    (eq ▸ (eq.symm ▸ x : BitString a) : BitString b) = x := by
  cases eq
  rfl

/-- Discard the padding coordinates. The physical words uniquely determine
the entire padded assignment. -/
noncomputable def paddedButterflyWordsEquiv {h d portWidth : ℕ} (hd : 2 ≤ d) :
    ((a : Arc h d h) → BitString (paddedButterflyWidth portWidth a)) ≃
      (Butterfly.Arc h → BitString portWidth) :=
  Equiv.ofBijective (readPaddedButterflyWord hd) (by
    constructor
    · intro x y eq
      funext a
      obtain ⟨⟨cursor, slot⟩, lane⟩ := a
      by_cases live : slot.val < 2
      · have ha := numbered_projectedArc hd cursor slot lane live
        rw [← ha]
        have read := congrFun eq (projectedButterflyArc ((cursor, slot), lane))
        exact word_cast_injective (paddedButterflyWidth_numbered hd portWidth _) read
      · let _ := paddedButterflyWidth_padding (portWidth := portWidth)
          (cursor := cursor) (lane := lane) (Nat.le_of_not_gt live)
        exact Subsingleton.elim _ _
    · intro words
      let fill (a : Arc h d h) : BitString (paddedButterflyWidth portWidth a) :=
        let ((cursor, slot), lane) := a
        if live : slot.val < 2 then
          (show paddedButterflyWidth portWidth ((cursor, slot), lane) = portWidth
            from ite_eq_left live).symm ▸ words (projectedButterflyArc ((cursor, slot), lane))
        else fun _ => false
      refine ⟨fill, ?_⟩
      funext a
      obtain ⟨⟨cursor, lane⟩, side⟩ := a
      change paddedButterflyWidth_numbered hd portWidth ((cursor, lane), side) ▸
        fill (numberedButterflyArc hd ((cursor, lane), side)) = _
      have hl : (butterflyPortSlot hd side).val < 2 := Bool.toNat_lt side
      simp only [fill, numberedButterflyArc, Function.Embedding.coeFn_mk, hl, dite_true]
      change paddedButterflyWidth_numbered hd portWidth ((cursor, lane), side) ▸
        (paddedButterflyWidth_numbered hd portWidth ((cursor, lane), side)).symm ▸
          words (projectedButterflyArc (numberedButterflyArc hd ((cursor, lane), side))) = _
      rw [projected_numberedArc]
      exact word_cast_back (paddedButterflyWidth_numbered hd portWidth ((cursor, lane), side)) _)

/-- Express the old words as the arrays of physical slot bits used by the clock. -/
noncomputable def readPaddedButterflyBits {h d low r k w : ℕ} (hd : 2 ≤ d)
    (words : (a : Arc h d h) → BitString (paddedButterflyWidth (inputPortSize h low r k w) a)) :
    Butterfly.Arc h → Butterfly.Clock.Port h low r k w → Bool :=
  fun a s => readPaddedButterflyWord hd words a (portIndex s)

/-- The same assignment bijection in the actual slot alphabet. -/
noncomputable def paddedButterflyBitsEquiv {h d low r k w : ℕ} (hd : 2 ≤ d) :
    ((a : Arc h d h) → BitString (paddedButterflyWidth (inputPortSize h low r k w) a)) ≃
      (Butterfly.Arc h → Butterfly.Clock.Port h low r k w → Bool) :=
  (paddedButterflyWordsEquiv hd).trans
    (Equiv.piCongrRight fun _ => (portIndex.arrowCongr (Equiv.refl Bool)).symm)

private theorem word_cast_eq_of_key {I : Type} {w : I → ℕ} (words : (a : I) → BitString (w a))
    {a b : I} (key : a = b) {size : ℕ} (ha : w a = size) (hb : w b = size) :
    (ha ▸ words a : BitString size) = (hb ▸ words b : BitString size) := by
  subst b
  rfl

/-- A numbered half-slot read has exactly the bit consumed by the bucket verifier. -/
theorem paddedButterfly_bucket_read {h j low r k w : ℕ} (hh : 2 ≤ h) (hd : 2 ≤ 2 ^ j)
    (v : Butterfly.Position h)
    (words : (a : Arc h (2 ^ j) h) →
      BitString (paddedButterflyWidth (inputPortSize h low r k w) a))
    (i : Fin 4) (b : Fin (inputPortSize h low r k w)) :
    let slots := butterflyPortSlot hd
    let a := paddedButterflyHalfArc hh v (ShrinkVertexStep.bucketHalfSlot slots slots i)
    let width := (congrArg (paddedButterflyWidth (inputPortSize h low r k w))
      (paddedButterfly_bucket_arcs hh hd v i)).trans (paddedButterflyWidth_numbered hd _ _)
    (width ▸ words a : BitString (inputPortSize h low r k w)) b =
      readPaddedButterflyBits hd words (packetArc v i) (portIndex.symm b) := by
  intro slots a width
  have e : a = numberedButterflyArc hd (packetArc v i) := paddedButterfly_bucket_arcs hh hd v i
  rw [show readPaddedButterflyBits hd words (packetArc v i) (portIndex.symm b) =
      readPaddedButterflyWord hd words (packetArc v i) b from
    congrArg (readPaddedButterflyWord hd words (packetArc v i)) (Equiv.apply_symm_apply _ _)]
  exact congrFun (word_cast_eq_of_key words e width (paddedButterflyWidth_numbered hd _ _)) b

open Butterfly Butterfly.Clock Butterfly.Layers

/-- Agreement on the numbered incident words gives agreement in the original clock tensor. -/
theorem paddedButterflyPhysicalNetwork_local {h d low t r k w : ℕ} {R : Type}
    [CommSemiring R] (hh : 2 ≤ h) (hd : 2 ≤ d)
    (pre : List (BitString (EventOutput.outputWidth w))) (cap : pre.length + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (start : RowAdjacency.Row r k) (g : Result r → R)
    (v : NumberedPosition h h)
    (x y : (a : Arc h d h) → BitString (paddedButterflyWidth (inputPortSize h low r k w) a))
    (agrees : ∀ a, site a = v ∨ (site ∘ (paddedButterflyLevel hh d).route) a = v → x a = y a) :
    (Clock.physicalNetwork pre cap cmp control alu p start g).tensor
        ((numberedButterflyPosition h).symm v) (readPaddedButterflyBits hd x) =
      (Clock.physicalNetwork pre cap cmp control alu p start g).tensor
        ((numberedButterflyPosition h).symm v) (readPaddedButterflyBits hd y) := by
  apply TensorNetwork.tensor_congr
  intro a ha
  change a.1 = (numberedButterflyPosition h).symm v ∨
    Butterfly.target a = (numberedButterflyPosition h).symm v at ha
  obtain ⟨origin, side⟩ := a
  have slotAgree : site (numberedButterflyArc hd (origin, side)) = v ∨
      site ((paddedButterflyLevel hh d).route (numberedButterflyArc hd (origin, side))) = v := by
    rcases ha with source | target
    · left
      exact (congrArg (numberedButterflyPosition h) source).trans (Equiv.apply_symm_apply _ _)
    · right
      rw [paddedButterfly_route_arc]
      exact (congrArg (numberedButterflyPosition h) target).trans (Equiv.apply_symm_apply _ _)
  have same := agrees _ slotAgree
  unfold readPaddedButterflyBits readPaddedButterflyWord
  exact congrArg (fun z =>
    (fun s => (paddedButterflyWidth_numbered hd (inputPortSize h low r k w) (origin, side) ▸
      z : BitString (inputPortSize h low r k w)) (portIndex s))) same

/-- The actual weighted clock on the padded numbered level. Only incidences of
the original clock determine its tensor values. -/
@[expose] noncomputable def paddedButterflyPhysicalNetwork {h d low t r k w : ℕ} {R : Type}
    [CommSemiring R] (hh : 2 ≤ h) (hd : 2 ≤ d)
    (pre : List (BitString (EventOutput.outputWidth w))) (cap : pre.length + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (start : RowAdjacency.Row r k) (g : Result r → R) :
    (paddedButterflyLevel hh d).Network R where
  width := paddedButterflyWidth (inputPortSize h low r k w)
  tensor v words := (Clock.physicalNetwork pre cap cmp control alu p start g).tensor
    ((numberedButterflyPosition h).symm v) (readPaddedButterflyBits hd words)
  local_eq := paddedButterflyPhysicalNetwork_local hh hd pre cap cmp control alu p start g

/-- Every local tensor, including the cursor-zero bucket, reads the same
original vertex and four physical words in the padded numbering. -/
theorem paddedButterflyPhysicalNetwork_tensor {h d low t r k w : ℕ} {R : Type}
    [CommSemiring R] (hh : 2 ≤ h) (hd : 2 ≤ d)
    (pre : List (BitString (EventOutput.outputWidth w))) (cap : pre.length + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (start : RowAdjacency.Row r k) (g : Result r → R)
    (v : Butterfly.Position h)
    (words : (a : Arc h d h) →
      BitString (paddedButterflyWidth (inputPortSize h low r k w) a)) :
    (paddedButterflyPhysicalNetwork hh hd pre cap cmp control alu p start g).tensor
        (numberedButterflyPosition h v) words =
      (Clock.physicalNetwork pre cap cmp control alu p start g).tensor v
        (readPaddedButterflyBits hd words) := by
  change (Clock.physicalNetwork pre cap cmp control alu p start g).tensor
    ((numberedButterflyPosition h).symm (numberedButterflyPosition h v)) _ = _
  rw [Equiv.symm_apply_apply]

/-- Zero-width padding adds no multiplicity to the actual clock contraction. -/
theorem paddedButterflyPhysicalNetwork_value {h d low t r k w : ℕ} {R : Type}
    [CommSemiring R] (hh : 2 ≤ h) (hd : 2 ≤ d)
    (pre : List (BitString (EventOutput.outputWidth w))) (cap : pre.length + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (start : RowAdjacency.Row r k) (g : Result r → R) :
    (paddedButterflyPhysicalNetwork hh hd pre cap cmp control alu p start g).value =
      (Clock.physicalNetwork pre cap cmp control alu p start g).contraction := by
  classical
  let old := Clock.physicalNetwork pre cap cmp control alu p start g
  rw [WidthNetwork.value_eq_evaluate, WidthNetwork.evaluate, TensorNetwork.contraction]
  let equiv := paddedButterflyBitsEquiv (h := h) (low := low) (r := r) (k := k) (w := w) hd
  change (∑ words, ∏ v : NumberedPosition h h, old.tensor ((numberedButterflyPosition h).symm v)
    (readPaddedButterflyBits hd words)) =
      ∑ bits : Butterfly.Arc h → Port h low r k w → Bool, ∏ v, old.tensor v bits
  have carried (words) : equiv words = readPaddedButterflyBits hd words := rfl
  calc
    _ = ∑ words, ∏ v, old.tensor v (equiv words) := by
      apply Finset.sum_congr rfl
      intro words _
      rw [carried]
      exact (numberedButterflyPosition h).symm.prod_comp
        (fun v => old.tensor v (readPaddedButterflyBits hd words))
    _ = _ := equiv.sum_comp (fun bits => ∏ v, old.tensor v bits)

open Classical in
/-- A cursor-zero vertex in the padded level uses the exact issued weighted
bucket tensor, with the same clipped literal words and selected mask sides. -/
theorem paddedButterfly_tensor_eq_issuedBucket {h d low t r k w : ℕ} {R : Type}
    [CommSemiring R] (hh : 2 ≤ h) (hd : 2 ≤ d)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (bound : advice.length + t ≤ 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (start : RowAdjacency.Row r k) (g : Result r → R)
    (v : Butterfly.Position h) (hv : v.1.val = 0)
    (words : (a : Arc h d h) →
      BitString (paddedButterflyWidth (inputPortSize h low r k w) a)) :
    let pre := Clock.literals h low t advice
    let cap := Clock.length_literals advice bound
    let mask := Neighbors.mask (physicalSchedule h low r k w)
    let bits := readPaddedButterflyBits hd words
    let out := fun b => bits (v, b)
    let inc := fun b => bits (Butterfly.incoming v b)
    let pad := 2 ^ (h + low) - (advice.length + t)
    let base := v.2.val * 2 ^ low
    let literal := issuedLiteral (low := low) base pad (LiteralSlices.cut pad advice.length base)
      (bucketAdvice h low t advice v.2)
    (paddedButterflyPhysicalNetwork hh hd pre cap cmp control alu p start g).tensor
        (numberedButterflyPosition h v) words =
      if Butterfly.checks mask (fun _ _ => true) v out inc then
        weightedBucket pre.length cap cmp control alu p start g v.2 literal
          (Butterfly.selected mask v.1 out) (Butterfly.selected mask ((finRotate _).symm v.1) inc)
      else 0 := by
  intro pre cap mask bits out inc pad base literal
  rw [paddedButterflyPhysicalNetwork_tensor]
  exact tensor_eq_issuedBucket advice bound cmp control alu p start g v hv bits

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
