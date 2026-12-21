/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalButterflyWidthNetwork
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedContraction

/-!
# Boolean old factors of the physical coefficient graph

Relay and bucket factors of the initial coefficient graph are Boolean indicators.
The product over a terminal owner fiber is therefore the exact conjunction of
these original local predicates on the assignments retained by the contraction.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Layers RowAdjacency

/-- A halt-one coefficient graph has Boolean weights at every original vertex. -/
theorem tensor_haltOne_zero_or_one {h low t r k w : ℕ} {R : Type} [CommSemiring R]
    (pre : List (BitString (EventOutput.outputWidth w))) (cap : pre.length + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (start : PublicWiring.Row r k)
    (v : Butterfly.Position h) (bits : Butterfly.Arc h → Port h low r k w → Bool) :
    let N := physicalNetwork pre cap cmp control alu p start
      (fun a => (BucketTerminal.haltOne a : R))
    N.tensor v bits = 0 ∨ N.tensor v bits = 1 := by
  classical
  dsimp only
  by_cases bucket : v.1.val = 0
  · rw [tensor_eq_weightedBucket pre cap cmp control alu p start _ v bucket bits]
    split
    · rw [weightedBucket_eq_checks]
      split
      · unfold lastWeight
        dsimp only
        split
        · generalize readRow _ = term
          cases term with
          | none => exact Or.inl rfl
          | some a =>
            cases a with
            | halt value =>
              by_cases accept : value = 1 <;> simp [BucketTerminal.haltOne, accept]
            | _ => simp [BucketTerminal.haltOne]
        · exact Or.inr rfl
      · exact Or.inl rfl
    · exact Or.inl rfl
  · rw [physicalNetwork, Butterfly.tensor_of_relay _ _ _ v bucket bits]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers Butterfly.NativeWeightedBucket

/-- Reading the padded original graph leaves every coefficient factor Boolean. -/
theorem paddedButterfly_haltOne_zero_or_one {h d low t r k w : ℕ} {R : Type} [CommSemiring R]
    (hh : 2 ≤ h) (hd : 2 ≤ d)
    (pre : List (BitString (EventOutput.outputWidth w))) (cap : pre.length + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (start : PublicWiring.Row r k)
    (v : NumberedPosition h h)
    (bits : (e : Arc h d h) → BitString (paddedButterflyWidth (inputPortSize h low r k w) e)) :
    let N := paddedButterflyPhysicalNetwork hh hd pre cap cmp control alu p start
      (fun a => (BucketTerminal.haltOne a : R))
    N.tensor v bits = 0 ∨ N.tensor v bits = 1 :=
  tensor_haltOne_zero_or_one pre cap cmp control alu p start
    ((numberedButterflyPosition h).symm v) (readPaddedButterflyBits hd bits)

/-- For the actual retained assignments, the product of original factors in one terminal
fiber is the indicator of all original relay and bucket factors accepting. -/
theorem paddedButterfly_oldProduct_eq_indicator {h d low t r k w : ℕ} {R W F : Type}
    [CommSemiring R] {src dst : F → W} {M : WidthNetwork src dst R}
    {place : NumberedPosition h h → W} {A : W → Type} (hh : 2 ≤ h) (hd : 2 ≤ d)
    (pre : List (BitString (EventOutput.outputWidth w))) (cap : pre.length + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (start : PublicWiring.Row r k)
    (eval : PreparedContraction (paddedButterflyPhysicalNetwork hh hd pre cap cmp control alu
      p start (fun a => (BucketTerminal.haltOne a : R))) M place A)
    (v : W) (hidden : eval.Hidden v) (bits : (e : F) → BitString (M.width e)) :
    let N := paddedButterflyPhysicalNetwork hh hd pre cap cmp control alu p start
      (fun a => (BucketTerminal.haltOne a : R))
    letI := Fintype.ofFinite {u // place u = v}
    let accepts := fun u : {u // place u = v} =>
      N.tensor u.val (eval.oldAssignment v hidden bits u) = 1
    (∏ u : {u // place u = v}, N.tensor u.val (eval.oldAssignment v hidden bits u)) =
      @ite R (∀ u, accepts u) (Classical.propDecidable _) 1 0 := by
  classical
  intro N accepts
  let : Fintype {u // place u = v} := Fintype.ofFinite _
  by_cases good : ∀ u, accepts u
  · rw [ite_eq_left good]
    exact Finset.prod_eq_one (fun u _ => good u)
  · rw [ite_eq_right good]
    obtain ⟨u, bad⟩ := not_forall.mp good
    apply Finset.prod_eq_zero (Finset.mem_univ u)
    exact (paddedButterfly_haltOne_zero_or_one hh hd pre cap cmp control alu p start u.val
      (eval.oldAssignment v hidden bits u)).resolve_right bad

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
