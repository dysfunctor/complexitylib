/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorClaims
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedGlobalMonomial
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedGlobalMonomial

/-! # Exact local claim fibers of the numbered terminal contraction -/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

open Cslib.Circuits.Arithmetic.ParseTable CompressorClaims

variable {V E W F K : Type} [Finite V] [Field K]
    {src dst : E → V} {src' dst' : F → W}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
    {place : V → W} {Address : W → Type}
    (eval : PreparedContraction N M place Address) (v : W)
    {k digits : ℕ} {scalar : Fin k → K} (bank : eval.ScalarBank v scalar)
    (bits : (e : F) → BitString (M.width e))

/-- The selected history has one claim precisely when its old factors and local maps accept.
A claim has one fixed-width word per scalar in their original physical order. -/
noncomputable def claimTest (oldFactorsAccept : eval.Hidden v → Prop)
    (width : ∀ z j, eval.claim v bank z bits j < 2 ^ digits)
    (z : eval.Hidden v) : Option (Claim k digits) := by
  classical
  exact if oldFactorsAccept z ∧ ∀ m, (eval.selectParameters v z bits m).isSome then
    some (fun j => ⟨eval.claim v bank z bits j, width z j⟩) else none

/-- The semantic claim read by a successful test is exactly the declared dense count. -/
theorem claimTest_eq_some_iff (oldFactorsAccept : eval.Hidden v → Prop)
    (width : ∀ z j, eval.claim v bank z bits j < 2 ^ digits)
    (z : eval.Hidden v) (word : Claim k digits) :
    eval.claimTest v bank bits oldFactorsAccept width z = some word ↔
      oldFactorsAccept z ∧ (∀ m, (eval.selectParameters v z bits m).isSome) ∧
        ∀ j, eval.claim v bank z bits j = (word j).val := by
  simp only [claimTest, Option.ite_some_none_eq_some, funext_iff, Fin.ext_iff, and_assoc]

/-- The original Boolean old factors and the verified local maps give exactly the sum
weighted by the number of typed histories returning each claim. -/
theorem tensor_eq_claim_fibers (oldFactorsAccept : eval.Hidden v → Prop)
    (width : ∀ z j, eval.claim v bank z bits j < 2 ^ digits)
    (oldValue : ∀ z,
      letI := Fintype.ofFinite {u : V // place u = v}
      (∏ u : {u : V // place u = v}, N.tensor u.val (eval.oldAssignment v z bits u)) =
        @ite K (oldFactorsAccept z) (Classical.propDecidable _) 1 0) :
    M.tensor v bits = ∑ word : Claim k digits,
      (multiplicity (eval.claimTest v bank bits oldFactorsAccept width) word : K) *
        ∏ j, scalar j ^ (word j).val := by
  classical
  let : Finite (eval.Hidden v) := eval.hiddenFinite v
  let : Fintype (eval.Hidden v) := Fintype.ofFinite _
  rw [← sum_by_claim (eval.claimTest v bank bits oldFactorsAccept width)]
  rw [eval.tensor_eq_claimProducts v bank bits]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [oldValue]
  by_cases ho : oldFactorsAccept z
  · simp only [claimTest, ho, true_and, ite_true, one_mul]
    split <;> rfl
  · simp [claimTest, ho]

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction
