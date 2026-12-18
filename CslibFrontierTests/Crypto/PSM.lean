/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.PSM.Concrete
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Additive
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import Mathlib.Algebra.Field.ZMod

/-!
# Witnesses for Private Simultaneous Messages (PSM) and Conditional Disclosure of Secrets (CDS)

External non-vacuity and execution witnesses for `Cslib.Crypto.Protocols.MPC.PSM`,
`Cslib.Crypto.Protocols.MPC.PSM.Concrete`, and `Cslib.Crypto.Protocols.MPC.CDS`:
* `fknAddPSM` over `ZMod 5` and `fknEqPSM` over finite fields `ZMod 5` and `ZMod 7`;
* `fknTruthTablePSM` concrete decoder and privacy witness on `Bool × Fin 3`;
* `kilianMonoidPSM` 2-party `S₅` AND witness and `L = 0` empty-program privacy boundary witness;
* Bidirectional `cdsOfPSM` / `cdsOfPSMBool` and `additiveUniformAccessScheme 1 (ZMod 2)` round-trip.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PSM

open Cslib Cslib.BranchingPrograms Cslib.Circuits.Boolean Cslib.Communication Cslib.Crypto
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped NNReal ENNReal Cslib.Probability.PMF

/-- Concrete execution and indistinguishability witness for `fknAddPSM (ZMod 5)`. -/
theorem witness_fknAdd_mod5 :
    (fknAddPSM (ZMod 5)).dec ((fknAddPSM (ZMod 5)).msg ![2, 4] 3) = 1 ∧
      (fknAddPSM (ZMod 5)).msgDist ![2, 4] = (fknAddPSM (ZMod 5)).msgDist ![1, 0] := by
  refine ⟨?_, (fknAddPSM (ZMod 5)).msgDist_eq_of_isPerfectlyPrivate (fknAddPSM_private _)
    (by decide)⟩
  change (2 + 3 : ZMod 5) + (4 - 3 : ZMod 5) = 1
  decide

/-- Concrete execution and privacy witness for `fknEqPSM` instantiated on two distinct finite
fields (`ZMod 5` and `ZMod 7`), including nonzero unit multiplier checks. -/
theorem witness_fknEq_fields :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
    let c5 : (ZMod 5)ˣ := Units.mk0 2 (by decide +revert)
    let c7 : (ZMod 7)ˣ := Units.mk0 3 (by decide +revert)
    (fknEqPSM (ZMod 5)).dec ((fknEqPSM (ZMod 5)).msg ![2, 2] (c5, 1)) = true ∧
      (fknEqPSM (ZMod 5)).dec ((fknEqPSM (ZMod 5)).msg ![1, 3] (c5, 1)) = false ∧
      (fknEqPSM (ZMod 5)).msgDist ![2, 2] = (fknEqPSM (ZMod 5)).msgDist ![4, 4] ∧
      (fknEqPSM (ZMod 5)).msgDist ![1, 3] = (fknEqPSM (ZMod 5)).msgDist ![0, 4] ∧
      (fknEqPSM (ZMod 7)).dec ((fknEqPSM (ZMod 7)).msg ![6, 6] (c7, 4)) = true ∧
      (fknEqPSM (ZMod 7)).dec ((fknEqPSM (ZMod 7)).msg ![6, 1] (c7, 4)) = false := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hpriv5 := fknEqPSM_private (ZMod 5)
  refine ⟨by decide, by decide,
    (fknEqPSM (ZMod 5)).msgDist_eq_of_isPerfectlyPrivate hpriv5 (by decide),
    (fknEqPSM (ZMod 5)).msgDist_eq_of_isPerfectlyPrivate hpriv5 (by decide),
    by decide, by decide⟩

/-- Concrete execution and privacy witness for `fknTruthTablePSM` on `Bool × Fin 3 → Bool`. -/
theorem witness_fknTruthTable_fin3 :
    let f : Bool × Fin 3 → Bool := fun p => p.1 && decide (p.2 = 2)
    (fknTruthTablePSM f).dec
        ((fknTruthTablePSM f).msg (twoPartyTuple true (2 : Fin 3)) (1, fun _ => false)) = true ∧
      (fknTruthTablePSM f).dec
        ((fknTruthTablePSM f).msg (twoPartyTuple false (2 : Fin 3)) (1, fun _ => true)) = false ∧
      (fknTruthTablePSM f).msgDist (twoPartyTuple false (2 : Fin 3)) =
        (fknTruthTablePSM f).msgDist (twoPartyTuple true (0 : Fin 3)) := by
  let f : Bool × Fin 3 → Bool := fun p => p.1 && decide (p.2 = 2)
  exact ⟨by decide, by decide,
    (fknTruthTablePSM f).msgDist_eq_of_isPerfectlyPrivate (fknTruthTablePSM_private f) rfl⟩

private def kilianS5CycleA : Equiv.Perm (Fin 5) :=
  List.formPerm ([0, 1, 2, 3, 4] : List (Fin 5))

private def kilianS5CycleB : Equiv.Perm (Fin 5) :=
  List.formPerm ([0, 2, 4, 3, 1] : List (Fin 5))

private def kilianS5Comm : Equiv.Perm (Fin 5) :=
  kilianS5CycleA * kilianS5CycleB * kilianS5CycleA⁻¹ * kilianS5CycleB⁻¹

private def kilianS5AndProg : MonoidProgram (Fin 2) Bool (Equiv.Perm (Fin 5)) :=
  let P₀ : MonoidProgram (Fin 2) Bool (Equiv.Perm (Fin 5)) :=
    FreeMonoid.of (Instruction.cond 0 kilianS5CycleA 1)
  let P₁ : MonoidProgram (Fin 2) Bool (Equiv.Perm (Fin 5)) :=
    FreeMonoid.of (Instruction.cond 1 kilianS5CycleB 1)
  P₀ * P₁ * P₀.inv * P₁.inv

private theorem kilianS5AndProg_computes :
    kilianS5AndProg.Computes kilianS5Comm (fun x : Fin 2 → Bool => x 0 && x 1) := by
  have hP0 : MonoidProgram.Computes
      (FreeMonoid.of (Instruction.cond (0 : Fin 2) kilianS5CycleA 1))
      kilianS5CycleA (fun x : Fin 2 → Bool => x 0) := fun x => by
    cases hx : x 0 <;> simp [hx]
  have hP1 : MonoidProgram.Computes
      (FreeMonoid.of (Instruction.cond (1 : Fin 2) kilianS5CycleB 1))
      kilianS5CycleB (fun x : Fin 2 → Bool => x 1) := fun x => by
    cases hx : x 1 <;> simp [hx]
  exact MonoidProgram.Computes.and hP0 hP1

/-- Concrete execution and privacy witness for 2-party AND via `kilianMonoidPSM` over
`Equiv.Perm (Fin 5)`, checking all 4 Boolean pairs and equality of the 3 `false`-output laws. -/
theorem witness_kilian_S5_and :
    let psm := kilianMonoidPSM kilianS5AndProg kilianS5Comm
    psm.dec (psm.msg ![false, false] (fun _ => 1)) = false ∧
      psm.dec (psm.msg ![false, true] (fun _ => Equiv.swap 0 1)) = false ∧
      psm.dec (psm.msg ![true, false] (fun _ => Equiv.swap 1 2)) = false ∧
      psm.dec (psm.msg ![true, true] (fun _ => Equiv.swap 0 2)) = true ∧
      psm.msgDist ![false, false] = psm.msgDist ![false, true] ∧
      psm.msgDist ![false, true] = psm.msgDist ![true, false] := by
  have hpriv := kilianMonoidPSM_private kilianS5AndProg_computes
  refine ⟨by decide, by decide, by decide, by decide,
    (kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist_eq_of_isPerfectlyPrivate hpriv rfl,
    (kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist_eq_of_isPerfectlyPrivate hpriv rfl⟩

/-- Boundary witness for `kilianMonoidPSM_private` at `P.toList.length = 0`: the empty
monoid program `(1 : MonoidProgram ...)` computes `fun _ => false` correctly and privately. -/
theorem witness_kilian_empty_program :
    let P : MonoidProgram (Fin 2) Bool (Equiv.Perm (Fin 5)) := 1
    P.toList.length = 0 ∧
      (kilianMonoidPSM P kilianS5Comm).IsCorrect (fun _ => false) ∧
      (kilianMonoidPSM P kilianS5Comm).IsPerfectlyPrivate (fun _ => false) := by
  let P : MonoidProgram (Fin 2) Bool (Equiv.Perm (Fin 5)) := 1
  have hcomp : P.Computes kilianS5Comm (fun _ : Fin 2 → Bool => false) := fun _ => by simp [P]
  have hne : kilianS5Comm ≠ 1 := by decide
  exact ⟨rfl, kilianMonoidPSM_correct hne hcomp, kilianMonoidPSM_private hcomp⟩

/-- Concrete round-trip non-vacuity witness for `cds_of_accessScheme` and `accessSchemeOfCDS`
over `(2, 2)` additive secret sharing (`additiveUniformAccessScheme 1 (ZMod 2)`). -/
theorem witness_cds_additive_roundtrip :
    let base := additiveUniformAccessScheme 1 (ZMod 2)
    let cds := cdsOfAccessScheme base (PMF.uniformOfFintype (Fin 1 → ZMod 2))
    let scheme := accessSchemeOfCDS (additiveAccessStructure 1) cds (fun _ => none)
      (fun _ _ _ => rfl)
      (cds_of_accessScheme base (Set.mem_singleton _)).1
      (cds_of_accessScheme base (Set.mem_singleton _)).2.1
    cds.dec ![true, true] (cds.msg ![true, true] (1 : ZMod 2) (fun _ => 0)) = 1 ∧
      cds.enc 0 false (1 : ZMod 2) (fun _ => 0) = none ∧
      ¬ (additiveAccessStructure 1).authorized {0} ∧
      scheme.access = additiveAccessStructure 1 ∧
      scheme.PerfectlyPrivate := by
  let base := additiveUniformAccessScheme 1 (ZMod 2)
  have hbridge := cds_of_accessScheme base (Set.mem_singleton _)
  let cds := cdsOfAccessScheme base (PMF.uniformOfFintype (Fin 1 → ZMod 2))
  let scheme := accessSchemeOfCDS (additiveAccessStructure 1) cds (fun _ => none)
    hbridge.2.2 hbridge.1 hbridge.2.1
  have hauth : accessPred base.access ![true, true] := by
    simp only [accessPred, base, additiveUniformAccessScheme_access,
      additiveAccessStructure_authorized_iff]
    ext i
    fin_cases i <;> simp [cdsActiveCoalition]
  have hdec : cds.dec ![true, true] (cds.msg ![true, true] (1 : ZMod 2) (fun _ => 0)) = 1 :=
    (CDSScheme.isCorrect_iff_forall_support cds (accessPred base.access)).mp hbridge.1
      ![true, true] hauth 1 (fun _ => 0) (PMF.mem_support_uniformOfFintype _)
  have hunauth : ¬ (additiveAccessStructure 1).authorized {0} := by
    rw [additiveAccessStructure_authorized_iff]
    exact ne_of_apply_ne Finset.card (by decide)
  exact ⟨hdec, rfl, hunauth, accessSchemeOfCDS_access _ _ _ _ _ _, scheme.perfectlyPrivate⟩

/-- Concrete `cds_of_psm_bool` execution and privacy witness instantiating a 1-bit `PSMScheme`
via `kilianMonoidPSM` over `Equiv.Perm (Fin 5)`. -/
theorem witness_cds_of_psm_bool :
    let P : (∀ _ : Fin 2, Bool) → Bool := fun x => x 0 && x 1
    let P₀ : MonoidProgram (Fin 2) (Bool × Bool) (Equiv.Perm (Fin 5)) :=
      FreeMonoid.of ⟨0, fun xs => if xs.1 && xs.2 then kilianS5CycleA else 1⟩
    let P₁ : MonoidProgram (Fin 2) (Bool × Bool) (Equiv.Perm (Fin 5)) :=
      FreeMonoid.of ⟨1, fun xs => if xs.1 then kilianS5CycleB else 1⟩
    let Pand := P₀ * P₁ * P₀.inv * P₁.inv
    let cds := cdsOfPSMBool (kilianMonoidPSM Pand kilianS5Comm)
    cds.dec ![true, true] (cds.msg ![true, true] true (fun _ => 1)) = true ∧
      cds.IsCorrect (fun x => P x = true) ∧
      cds.IsPrivate (fun x => P x = true) := by
  let P : (∀ _ : Fin 2, Bool) → Bool := fun x => x 0 && x 1
  let P₀ : MonoidProgram (Fin 2) (Bool × Bool) (Equiv.Perm (Fin 5)) :=
    FreeMonoid.of ⟨0, fun xs => if xs.1 && xs.2 then kilianS5CycleA else 1⟩
  let P₁ : MonoidProgram (Fin 2) (Bool × Bool) (Equiv.Perm (Fin 5)) :=
    FreeMonoid.of ⟨1, fun xs => if xs.1 then kilianS5CycleB else 1⟩
  let Pand := P₀ * P₁ * P₀.inv * P₁.inv
  have hP0 : P₀.Computes kilianS5CycleA (fun xs : Fin 2 → Bool × Bool => (xs 0).1 && (xs 0).2) :=
    fun _ => rfl
  have hP1 : P₁.Computes kilianS5CycleB (fun xs : Fin 2 → Bool × Bool => (xs 1).1) :=
    fun _ => rfl
  have hand := MonoidProgram.Computes.and hP0 hP1
  have hcomp : Pand.Computes kilianS5Comm (fun xs => P (fun i => (xs i).1) && (xs 0).2) := by
    intro xs
    rw [hand xs]
    cases h01 : (xs 0).1 <;> cases h11 : (xs 1).1 <;> cases h02 : (xs 0).2 <;>
      simp [P, h01, h11, h02, kilianS5Comm]
  have hne : kilianS5Comm ≠ 1 := by decide
  have hcds := cds_of_psm_bool (kilianMonoidPSM Pand kilianS5Comm) P 0
    (kilianMonoidPSM_correct hne hcomp) (kilianMonoidPSM_private hcomp)
  exact ⟨by decide, hcds.1, hcds.2⟩

/-- Concrete `cds_of_psm` execution and privacy witness for conditional release (`Option Bool`). -/
theorem witness_cds_of_psm_opt :
    let P : (Unit → Bool) → Bool := fun x => x ()
    let psm : PSMScheme Unit (fun _ => Bool × Bool) (fun _ => Option Bool) Unit (Option Bool) :=
      { randDist := PMF.pure ()
        enc := fun _ xs _ => if xs.1 then some xs.2 else none
        dec := fun m => m () }
    (cdsOfPSM psm false).dec (fun _ => true) ((cdsOfPSM psm false).msg (fun _ => true) true ()) =
        true ∧
      (cdsOfPSM psm false).msgDist (fun _ => false) true =
        (cdsOfPSM psm false).msgDist (fun _ => false) false ∧
      (cdsOfPSM psm false).IsCorrect (fun x => P x = true) := by
  let P : (Unit → Bool) → Bool := fun x => x ()
  let psm : PSMScheme Unit (fun _ => Bool × Bool) (fun _ => Option Bool) Unit (Option Bool) :=
    { randDist := PMF.pure ()
      enc := fun _ xs _ => if xs.1 then some xs.2 else none
      dec := fun m => m () }
  have hcorr : psm.IsCorrect fun xs => if P (fun i => (xs i).1) then some (xs ()).2 else none := by
    refine psm.isCorrect_of_forall _ fun xs _ => ?_
    change (if (xs ()).1 then some (xs ()).2 else none) =
      if (xs ()).1 then some (xs ()).2 else none
    rfl
  have hpriv : psm.IsPerfectlyPrivate
      fun xs => if P (fun i => (xs i).1) then some (xs ()).2 else none := by
    refine ⟨fun y => _root_.PMF.pure (fun _ => y), fun xs => ?_⟩
    simp only [PSMScheme.msgDist, psm, P, _root_.PMF.pure_map]
    rfl
  have hcds := cds_of_psm psm P () false hcorr hpriv
  exact ⟨rfl, hcds.2 (fun _ => false) true false (by decide), hcds.1⟩

/-- Concrete statistical PSM (`IsApproxCorrect`, `IsStatisticallyPrivate`), randomness-perturbation
(`withRandDist`, `mixWith`), `Game` lifts, and `K = 3` fiber-guessing on `fknAddPSM (ZMod 5)`. -/
example :
    let hp15 : (1 / 5 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
    let base := fknAddPSM (ZMod 5)
    let ch : PMF Bool := PMF.coin ⟨1 / 5, (1 / 5 : ℝ≥0).coe_nonneg, hp15⟩
    let Q := mixWith ch (PMF.pure (0 : ZMod 5)) (PMF.uniformOfFintype (ZMod 5))
    let S := base.withRandDist Q
    let f : (Fin 2 → ZMod 5) → ZMod 5 := fun x => x 0 + x 1
    let p : Fin 3 → Fin 2 → ZMod 5 := ![ ![2, 4], ![1, 0], ![3, 3] ]
    let Within : ℕ → Unit → (∀ _ : ℕ, (Fin 2 → ZMod 5) → Game) → Prop := fun _ _ _ => True
    let WithinA : ℕ → Unit → (∀ _ : ℕ, ProbComp (Fin 2 → ZMod 5)) → Prop := fun _ _ _ => True
    let WithinG : ℕ → Unit → (∀ _ : ℕ, (Fin 2 → ZMod 5) → PMF (Fin 3)) → Prop := fun _ _ _ => True
    CloseTo (S.msgDist ![2, 4]) (base.msgDist ![2, 4]) (ch true) ∧
      CloseTo (S.outDist ![2, 4]) (base.outDist ![2, 4]) (ch true) ∧
      S.IsApproxCorrect f (1 / 4 : ℝ≥0) ∧
      S.IsStatisticallyPrivate f (1 / 4 : ℝ≥0) ∧
      S.IsStatisticallyPrivate f (2 * (ch true)) ∧
      Game.SuccWithin (psmCorrectErrorGame (fun _ => S) (fun _ => f)) WithinA
        (fun _ _ => (1 / 5 : ℝ≥0)) ∧
      Game.SuccWithin (psmCorrectErrorGame (fun _ => S) (fun _ => f)) WithinA
        (fun _ _ => (0 : ℝ≥0) + (1 / 5 : ℝ≥0)) ∧
      Game.IndistinguishableWithin
        (psmMsgGame (fun _ => S) (fun _ => ![2, 4]) (fun _ => ![1, 0]) false)
        (psmMsgGame (fun _ => S) (fun _ => ![2, 4]) (fun _ => ![1, 0]) true)
        Within (fun _ _ => 2 * (0 : ℝ≥0) + 2 * (1 / 5 : ℝ≥0)) ∧
      CloseTo (S.msgDist ![2, 4]) (S.msgDist ![1, 0]) (2 * (1 / 5 : ℝ≥0)) ∧
      Game.SuccWithin (psmFiberGuessGame (fun _ => S) (fun _ => p)) WithinG
        (fun _ _ => (3 : ℝ≥0)⁻¹ + (1 / 5 : ℝ≥0)) := by
  intro hp15 base ch Q S f p Within WithinA WithinG
  have hp14 : ((1 / 5 : ℝ≥0) : ℝ≥0∞) ≤ (1 / 4 : ℝ≥0) := by
    refine ENNReal.coe_le_coe.mpr ?_; rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have hQ : CloseTo Q base.randDist (ch true) := closeTo_mixWith_right ch _ _
  have hch : ch true = (1 / 5 : ℝ≥0) := by
    rw [PMF.coin_apply, ite_eq_left rfl]
    change ENNReal.ofReal (1 / 5 : ℝ) = ((1 / 5 : ℝ≥0) : ℝ≥0∞)
    rw [show (1 / 5 : ℝ) = ((1 / 5 : ℝ≥0) : ℝ) by push_cast; rfl, ENNReal.ofReal_coe_nnreal]
  have hQ' : CloseTo Q base.randDist (1 / 5 : ℝ≥0) := by simpa [hch] using hQ
  have hc0 := (base.isCorrect_iff_isApproxCorrect_zero _).mp (fknAddPSM_correct (ZMod 5))
  have hp0 := (base.isPerfectlyPrivate_iff_isStatisticallyPrivate_zero _).mp
    (fknAddPSM_private (ZMod 5))
  have hSc : S.IsApproxCorrect f (1 / 5 : ℝ≥0) := by
    simpa only [zero_add] using base.isApproxCorrect_withRandDist hc0 hQ'
  have hSp : S.IsStatisticallyPrivate f (1 / 5 : ℝ≥0) := by
    simpa only [zero_add] using base.isStatisticallyPrivate_withRandDist hp0 hQ'
  have hSp_ch : S.IsStatisticallyPrivate f (ch true) := by simpa [hch] using hSp
  have hsum : f ![2, 4] = f ![1, 0] := by decide
  have hInd2 := psmMsg_indistinguishableWithin_of_isStatisticallyPrivate
    (fun _ => S) (fun _ => f) (fun _ => hSp) (fun _ => hsum) Within
  refine ⟨base.closeTo_withRandDist_msgDist hQ ![2, 4],
    base.closeTo_withRandDist_outDist hQ ![2, 4],
    S.isApproxCorrect_mono hSc hp14,
    S.isStatisticallyPrivate_mono hSp hp14,
    S.isStatisticallyPrivate_of_closeTo_eq _ fun _ _ hfx =>
      S.closeTo_msgDist_of_isStatisticallyPrivate hSp_ch hfx,
    psmCorrectError_succWithin (fun _ => S) (fun _ => f) (fun _ => hSc) WithinA,
    psmCorrectError_succWithin_withRandDist (fun _ => base) (fun _ => f) (fun _ => Q)
      (fun _ => hc0) (fun _ => hQ') WithinA,
    psmMsg_indistinguishableWithin_withRandDist (fun _ => base) (fun _ => f) (fun _ => Q)
      (fun _ => hp0) (fun _ => hQ') (fun _ => hsum) Within,
    ?_,
    psmFiberGuess_succWithin (K := 3) (fun _ => S) (fun _ => f) (fun _ => p) (fun _ => (1 : ZMod 5))
      (fun _ k => by fin_cases k <;> decide) (fun _ => hSp) WithinG⟩
  simpa only [ENNReal.coe_mul, ENNReal.coe_ofNat] using
    (psmMsg_indistinguishableWithin_iff_closeTo (Resource := Unit)
      (fun _ => S) (fun _ => ![2, 4]) (fun _ => ![1, 0]) (fun _ => 2 * (1 / 5 : ℝ≥0))).mp hInd2 0

/-- Concrete exact `1/3` and `1/4` distinguishing tightness (`mixWith`, `PMF.uniformOfFinset`,
`PMF.dist_uniformOfFinset_of_card_le`, and `not_fknAddPSM_mixWith_indistinguishableWithin_lt`) on
`fknAddPSM (ZMod 5)`. -/
example :
    let hp13 : (1 / 3 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
    let base := fknAddPSM (ZMod 5)
    let ch : PMF Bool := PMF.coin ⟨1 / 3, (1 / 3 : ℝ≥0).coe_nonneg, hp13⟩
    let Sbias :=
      base.withRandDist (mixWith ch (PMF.pure (0 : ZMod 5)) (PMF.uniformOfFintype (ZMod 5)))
    let hne : (Finset.univ.erase (0 : ZMod 5)).Nonempty := ⟨1, by decide⟩
    let Serase := base.withRandDist (PMF.uniformOfFinset (Finset.univ.erase (0 : ZMod 5)) hne)
    let Within : ℕ → Unit → (∀ _ : ℕ, (Fin 2 → ZMod 5) → Game) → Prop := fun _ _ _ => True
    Game.advantage ((Sbias.msgDist ![0, 0]).bind fun m => ProbComp.eval (pure (decide (m 0 = 0))))
        ((Sbias.msgDist ![1, -1]).bind fun m => ProbComp.eval (pure (decide (m 0 = 0)))) =
        (1 / 3 : ℝ≥0) ∧
      ¬ Game.IndistinguishableWithin
        (psmMsgGame (fun _ => Sbias) (fun _ => ![0, 0]) (fun _ => ![1, -1]) false)
        (psmMsgGame (fun _ => Sbias) (fun _ => ![0, 0]) (fun _ => ![1, -1]) true)
        Within (fun _ _ => (1 / 4 : ℝ≥0)) ∧
      CloseTo (PMF.uniformOfFinset (Finset.univ.erase (0 : ZMod 5)) hne)
        (PMF.uniformOfFintype (ZMod 5)) (5 : ℝ≥0)⁻¹ ∧
      Game.advantage
        ((Serase.msgDist ![0, 0]).bind fun m => ProbComp.eval (pure (decide (m 0 = 0))))
        ((Serase.msgDist ![1, -1]).bind fun m => ProbComp.eval (pure (decide (m 0 = 0)))) =
        ((Fintype.card (ZMod 5) - 1 : ℕ) : ℝ≥0)⁻¹ := by
  intro hp13 base ch Sbias hne Serase Within
  have hch : (ch true).toNNReal = (1 / 3 : ℝ≥0) := by
    rw [← ENNReal.coe_inj, ENNReal.coe_toNNReal (ch.apply_ne_top _), PMF.coin_apply,
      ite_eq_left rfl]
    change ENNReal.ofReal (1 / 3 : ℝ) = ((1 / 3 : ℝ≥0) : ℝ≥0∞)
    rw [show (1 / 3 : ℝ) = ((1 / 3 : ℝ≥0) : ℝ) by push_cast; rfl, ENNReal.ofReal_coe_nnreal]
  have hlt : (1 / 4 : ℝ≥0) < (ch true).toNNReal := by
    rw [hch, ← NNReal.coe_lt_coe]; push_cast; norm_num
  have hclose_erase : CloseTo (PMF.uniformOfFinset (Finset.univ.erase (0 : ZMod 5)) hne)
      (PMF.uniformOfFintype (ZMod 5)) (5 : ℝ≥0)⁻¹ := by
    rw [← ENNReal.coe_inv (by norm_num)]
    refine closeTo_of_dist_le (ε := (5 : ℝ≥0)⁻¹) ?_
    change dist (PMF.uniformOfFinset (Finset.univ.erase (0 : ZMod 5)) hne)
      (PMF.uniformOfFinset Finset.univ Finset.univ_nonempty) ≤ ((5 : ℝ≥0)⁻¹ : ℝ)
    rw [PMF.dist_uniformOfFinset_of_card_le _ _ (Finset.card_le_univ _)]
    have hcard : (Finset.univ \ Finset.univ.erase (0 : ZMod 5)).card = 1 := by decide
    rw [hcard, Finset.card_univ, ZMod.card]
    norm_num
  refine ⟨by
      simpa [Sbias, base, hch] using advantage_fknAddPSM_mixWith ch (0 : ZMod 5) 1 (by decide),
    not_fknAddPSM_mixWith_indistinguishableWithin_lt (ZMod 5) ch 0 1 (by decide) Within
      (fun _ _ => (1 / 4 : ℝ≥0)) 0 () trivial hlt,
    hclose_erase,
    advantage_fknAddPSM_erase_uniform (0 : ZMod 5) 1 (by decide) hne⟩

/-- Concrete statistical `cdsOfPSM` and `cdsOfPSMBool` correctness and privacy transfer under
perturbed `mixWith` randomness (`1 / 6` statistical error). -/
example :
    let hp16 : (1 / 6 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
    let ch : PMF Bool := PMF.coin ⟨1 / 6, (1 / 6 : ℝ≥0).coe_nonneg, hp16⟩
    let Q := mixWith ch (PMF.pure false) (PMF.pure true)
    let psmOpt : PSMScheme Unit (fun _ => Bool × Bool) (fun _ => Option Bool) Bool (Option Bool) :=
      { randDist := Q
        enc := fun _ xs r => if r && xs.1 then some xs.2 else none
        dec := fun m => m () }
    let psmBool : PSMScheme Unit (fun _ => Bool × Bool) (fun _ => Bool) Bool Bool :=
      { randDist := Q, enc := fun _ xs r => r && xs.1 && xs.2, dec := fun m => m () }
    CloseTo (((cdsOfPSM psmOpt false).msgDist (fun _ => true) true).map
        ((cdsOfPSM psmOpt false).dec (fun _ => true))) (PMF.pure true) (1 / 6 : ℝ≥0) ∧
      CloseTo ((cdsOfPSM psmOpt false).msgDist (fun _ => false) true)
        ((cdsOfPSM psmOpt false).msgDist (fun _ => false) false) (2 * ((1 / 6 : ℝ≥0) : ℝ≥0∞)) ∧
      CloseTo (((cdsOfPSMBool psmBool).msgDist (fun _ => true) true).map
        ((cdsOfPSMBool psmBool).dec (fun _ => true))) (PMF.pure true) (1 / 6 : ℝ≥0) ∧
      CloseTo ((cdsOfPSMBool psmBool).msgDist (fun _ => false) true)
        ((cdsOfPSMBool psmBool).msgDist (fun _ => false) false) (2 * ((1 / 6 : ℝ≥0) : ℝ≥0∞)) := by
  intro hp16 ch Q psmOpt psmBool
  let baseOpt : PSMScheme Unit (fun _ => Bool × Bool) (fun _ => Option Bool) Bool (Option Bool) :=
    { randDist := PMF.pure true
      enc := fun _ xs r => if r && xs.1 then some xs.2 else none
      dec := fun m => m () }
  let baseBool : PSMScheme Unit (fun _ => Bool × Bool) (fun _ => Bool) Bool Bool :=
    { randDist := PMF.pure true
      enc := fun _ xs r => r && xs.1 && xs.2
      dec := fun m => m () }
  have hQ : CloseTo Q (PMF.pure true) (1 / 6 : ℝ≥0) := by
    have hch : ch true = (1 / 6 : ℝ≥0) := by
      rw [PMF.coin_apply, ite_eq_left rfl]
      change ENNReal.ofReal (1 / 6 : ℝ) = ((1 / 6 : ℝ≥0) : ℝ≥0∞)
      rw [show (1 / 6 : ℝ) = ((1 / 6 : ℝ≥0) : ℝ) by push_cast; rfl, ENNReal.ofReal_coe_nnreal]
    simpa [hch] using closeTo_mixWith_right ch (PMF.pure false) (PMF.pure true)
  have hcOpt : baseOpt.IsApproxCorrect
      (fun xs => if (fun x : Unit → Bool => x ()) (fun i => (xs i).1)
        then some (xs ()).2 else none) 0 :=
    (baseOpt.isCorrect_iff_isApproxCorrect_zero _).mp
      ((baseOpt.isCorrect_iff_forall_support _).mpr fun xs r hr => by
        have hr' : r = true := by simpa [baseOpt] using hr
        subst hr'; simp [baseOpt, PSMScheme.msg])
  have hpOpt : baseOpt.IsStatisticallyPrivate
      (fun xs => if (fun x : Unit → Bool => x ()) (fun i => (xs i).1)
        then some (xs ()).2 else none) 0 :=
    (baseOpt.isPerfectlyPrivate_iff_isStatisticallyPrivate_zero _).mp
      ⟨fun y => _root_.PMF.pure (fun _ => y), fun _ => by
        rw [PSMScheme.msgDist, _root_.PMF.pure_map]
        exact congrArg _root_.PMF.pure (funext fun _ => by simp [PSMScheme.msg, baseOpt])⟩
  have hcBool : baseBool.IsApproxCorrect (fun xs => (xs ()).1 && (xs ()).2) 0 :=
    (baseBool.isCorrect_iff_isApproxCorrect_zero _).mp
      ((baseBool.isCorrect_iff_forall_support _).mpr fun xs r hr => by
        have hr' : r = true := by simpa [baseBool] using hr
        subst hr'; simp [baseBool, PSMScheme.msg])
  have hpBool : baseBool.IsStatisticallyPrivate (fun xs => (xs ()).1 && (xs ()).2) 0 :=
    (baseBool.isPerfectlyPrivate_iff_isStatisticallyPrivate_zero _).mp
      ⟨fun y => _root_.PMF.pure (fun _ => y), fun _ => by
        rw [PSMScheme.msgDist, _root_.PMF.pure_map]
        exact congrArg _root_.PMF.pure (funext fun _ => by simp [PSMScheme.msg, baseBool])⟩
  exact ⟨cdsOfPSM_isApproxCorrect (baseOpt.withRandDist Q) (fun x => x ()) () false
      (by simpa only [zero_add] using baseOpt.isApproxCorrect_withRandDist hcOpt hQ)
      (fun _ => true) rfl true,
    cdsOfPSM_msgDist_closeTo (baseOpt.withRandDist Q) (fun x => x ()) () false
      (by simpa only [zero_add] using baseOpt.isStatisticallyPrivate_withRandDist hpOpt hQ)
      (fun _ => false) (by decide) true false,
    cdsOfPSMBool_isApproxCorrect (baseBool.withRandDist Q) (fun x => x ()) ()
      (by simpa only [zero_add] using baseBool.isApproxCorrect_withRandDist hcBool hQ)
      (fun _ => true) rfl true,
    cdsOfPSMBool_msgDist_closeTo (baseBool.withRandDist Q) (fun x => x ()) ()
      (by simpa only [zero_add] using baseBool.isStatisticallyPrivate_withRandDist hpBool hQ)
      (fun _ => false) (by decide) true false⟩

/-- Concrete 2-party PSM fooling-set bounds: per-party `foolingSet_enc_injOn` /
`foolingSet_card_enc_le`, squared `foolingSet_card_msg_le` / `add_card_msg_ge`,
`foolingSet_card_rand_le`, `add_card_rand_ge`, `equality_card_rand_ge`,
`disjointness_card_rand_ge`, `and_card_rand_ge`, and privacy-free
`kilianMonoidPSM_foolingSet_card_le`. -/
example :
    (∀ i : Fin 2, Set.InjOn (fun q : ZMod 3 × ZMod 3 =>
        (fknAddPSM (ZMod 3)).enc i ((piFinTwoEquiv (fun _ => ZMod 3)).symm q i) 0)
        (Finset.univ.image fun g : ZMod 3 => (g, -g))) ∧
      Set.InjOn (fun q : ZMod 3 × ZMod 3 =>
        (fknAddPSM (ZMod 3)).msg ((piFinTwoEquiv (fun _ => ZMod 3)).symm q) 0)
        (Finset.univ.image fun g : ZMod 3 => (g, -g)) ∧
      (∀ i : Fin 2, 3 ≤ Fintype.card ((fun _ : Fin 2 => ZMod 3) i)) ∧
      3 ^ 2 ≤ Fintype.card (Fin 2 → ZMod 3) ∧
      3 ≤ Fintype.card (ZMod 3) ∧
      5 ≤ Fintype.card (ZMod 5) ∧
      5 ^ 2 ≤ Fintype.card (Fin 2 → ZMod 5) ∧
      5 ≤ Fintype.card ((ZMod 5)ˣ × ZMod 5) ∧
      2 ≤ Fintype.card (Fin (kilianS5AndProg.toList.length - 1) → Equiv.Perm (Fin 5)) ∧
      2 ^ 1 ≤ Fintype.card (Fin (kilianS5AndProg.toList.length - 1) → Equiv.Perm (Fin 5)) ∧
      2 ≤ Fintype.card (Equiv.Perm (Fin 5)) ^ (kilianS5AndProg.toList.length / 2) := by
  have hS3 : (Finset.univ.image (fun g : ZMod 3 => (g, -g))).card = 3 := by
    rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1, Finset.card_univ,
      ZMod.card]
  have hadd_inj := (fknAddPSM (ZMod 3)).foolingSet_msg_injOn (fknAddPSM_correct (ZMod 3))
    (isFoolingSet_add (Finset.univ : Finset (ZMod 3)))
    (PMF.mem_support_uniformOfFintype (0 : ZMod 3))
  have hadd_msg := add_card_msg_ge (fknAddPSM (ZMod 5)) (fknAddPSM_correct (ZMod 5))
  let Pk := kilianMonoidPSM kilianS5AndProg kilianS5Comm
  let Pdisj : PSMScheme (Fin 2) (fun _ => BitString 1) (KilianMsg 2 kilianS5AndProg)
      (Fin (kilianS5AndProg.toList.length - 1) → Equiv.Perm (Fin 5)) Bool :=
    { randDist := Pk.randDist, enc := fun i x r => Pk.enc i (x 0) r, dec := fun m => !(Pk.dec m) }
  have hk_corr := kilianMonoidPSM_correct (by decide : kilianS5Comm ≠ 1) kilianS5AndProg_computes
  have hk_priv := kilianMonoidPSM_private kilianS5AndProg_computes
  have hdisj_corr : Pdisj.IsCorrect (fun x => disjointness (x 0) (x 1)) := by
    refine (Pdisj.isCorrect_iff_forall_support _).mpr fun x r hr => ?_
    have h0 := (Pk.isCorrect_iff_forall_support _).mp hk_corr (fun i => (x i) 0) r hr
    change (!Pk.dec (Pk.msg (fun i => x i 0) r)) = disjointness (x 0) (x 1)
    rw [h0]
    cases hx0 : x 0 0 <;> cases hx1 : x 1 0 <;> simp [disjointness, Fin.forall_fin_one, hx0, hx1]
  have hdisj_priv : Pdisj.IsPerfectlyPrivate (fun x => disjointness (x 0) (x 1)) := by
    obtain ⟨Sim, hSim⟩ := hk_priv
    refine ⟨fun b => Sim (!b), fun x => ?_⟩
    have hfx : (x 0 0 && x 1 0) = !disjointness (x 0) (x 1) := by
      cases hx0 : x 0 0 <;> cases hx1 : x 1 0 <;> simp [disjointness, Fin.forall_fin_one, hx0, hx1]
    change (Pk.msgDist fun i => x i 0) = Sim (!disjointness (x 0) (x 1))
    rw [← hfx]
    exact hSim (fun i => x i 0)
  have hcard2 : ({(false, true), (true, false)} : Finset (Bool × Bool)).card = 2 := by decide
  have hadd_enc (i : Fin 2) : 3 ≤ Fintype.card ((fun _ : Fin 2 => ZMod 3) i) := by
    have h := (fknAddPSM (ZMod 3)).foolingSet_card_enc_le (fknAddPSM_correct (ZMod 3))
      (isFoolingSet_add (Finset.univ : Finset (ZMod 3))) i
    simp only [hS3] at h
    exact h
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨fun i => (fknAddPSM (ZMod 3)).foolingSet_enc_injOn (fknAddPSM_correct (ZMod 3))
      (isFoolingSet_add (Finset.univ : Finset (ZMod 3)))
      (PMF.mem_support_uniformOfFintype (0 : ZMod 3)) i,
    hadd_inj, hadd_enc,
    by
      simpa only [hS3] using ((fknAddPSM (ZMod 3)).foolingSet_card_msg_le
        (fknAddPSM_correct (ZMod 3)) (isFoolingSet_add (Finset.univ : Finset (ZMod 3)))),
    by
      simpa only [hS3] using ((fknAddPSM (ZMod 3)).foolingSet_card_rand_le
        (fknAddPSM_correct (ZMod 3)) (fknAddPSM_private (ZMod 3))
        (isFoolingSet_add (Finset.univ : Finset (ZMod 3)))),
    by
      have h := add_card_rand_ge (fknAddPSM (ZMod 5)) (fknAddPSM_correct (ZMod 5))
        (fknAddPSM_private (ZMod 5))
      simp only [ZMod.card] at h
      exact h,
    by simp only [ZMod.card] at hadd_msg; exact hadd_msg,
    by
      simpa [ZMod.card] using (equality_card_rand_ge (fknEqPSM (ZMod 5))
        (fknEqPSM_correct (ZMod 5)) (fknEqPSM_private (ZMod 5))),
    and_card_rand_ge Pk hk_corr hk_priv,
    disjointness_card_rand_ge Pdisj hdisj_corr hdisj_priv,
    by
      simpa only [hcard2] using (kilianMonoidPSM_foolingSet_card_le kilianS5AndProg
        kilianS5Comm hk_corr isFoolingSet_boolAnd)⟩

/-- Concrete 2-party PSM randomness-shortage and concentrated-coin lower bounds (`detAnd`,
`shortAdd`, `coinAnd`): `foolingSet_sum_msgDist_le_one`, `advantage_psmPoint_subsingleton_eq_one`,
`exists_foolingSet_advantage_ge_of_card_rand_lt`,
`not_foolingSet_indistinguishableWithin_of_card_rand_lt`, and `foolingSet_advantage_ge_of_rand_ge`
(`PMF.coin (2 / 3)` gives advantage `≥ 1 / 3`). -/
example :
    let detAnd : PSMScheme (Fin 2) (fun _ => Bool) (fun _ => Bool) Unit Bool :=
      { randDist := _root_.PMF.pure (), enc := fun _ b _ => b, dec := fun m => m 0 && m 1 }
    let shortAdd : PSMScheme (Fin 2) (fun _ => ZMod 3) (fun _ => ZMod 3) (Fin 2) (ZMod 3) :=
      { randDist := PMF.uniformOfFintype (Fin 2), enc := fun _ x _ => x, dec := fun m => m 0 + m 1 }
    let coinAnd : PSMScheme (Fin 2) (fun _ => Bool) (fun _ => Bool) Bool Bool :=
      { randDist := PMF.coin ⟨2 / 3, by constructor <;> norm_num⟩
        enc := fun _ b _ => b, dec := fun m => m 0 && m 1 }
    (∑ q ∈ ({(false, true), (true, false)} : Finset (Bool × Bool)),
        detAnd.msgDist ((piFinTwoEquiv (fun _ => Bool)).symm q) ![false, true] ≤ 1) ∧
      Game.advantage
        ((detAnd.msgDist ((piFinTwoEquiv (fun _ => Bool)).symm (false, true))).bind
          (fun m => ProbComp.eval (psmPointDistinguisher
            (detAnd.msg ((piFinTwoEquiv (fun _ => Bool)).symm (false, true)) ()) m)))
        ((detAnd.msgDist ((piFinTwoEquiv (fun _ => Bool)).symm (true, false))).bind
          (fun m => ProbComp.eval (psmPointDistinguisher
            (detAnd.msg ((piFinTwoEquiv (fun _ => Bool)).symm (false, true)) ()) m))) = 1 ∧
      (∃ q₁ ∈ (Finset.univ.image (fun g : ZMod 3 => (g, -g))), q₁ ≠ (0, 0) ∧
        (((3 : ℝ≥0) - (2 : ℝ≥0)) / ((3 : ℝ≥0) - 1) ≤ Game.advantage
          ((shortAdd.msgDist ((piFinTwoEquiv (fun _ => ZMod 3)).symm (0, 0))).bind
            (fun m => ProbComp.eval (psmImageDistinguisher
              (Finset.univ.image
                (shortAdd.msg ((piFinTwoEquiv (fun _ => ZMod 3)).symm (0, 0)))) m)))
          ((shortAdd.msgDist ((piFinTwoEquiv (fun _ => ZMod 3)).symm q₁)).bind
            (fun m => ProbComp.eval (psmImageDistinguisher
              (Finset.univ.image (shortAdd.msg ((piFinTwoEquiv (fun _ => ZMod 3)).symm (0, 0))))
                m))))) ∧
      (∃ q₁ ∈ ({(false, true), (true, false)} : Finset (Bool × Bool)), q₁ ≠ (false, true) ∧
        ¬ Game.IndistinguishableWithin
          (psmMsgGame (fun _ => detAnd)
            (fun _ => (piFinTwoEquiv (fun _ => Bool)).symm (false, true))
            (fun _ => (piFinTwoEquiv (fun _ => Bool)).symm q₁) false)
          (psmMsgGame (fun _ => detAnd)
            (fun _ => (piFinTwoEquiv (fun _ => Bool)).symm (false, true))
            (fun _ => (piFinTwoEquiv (fun _ => Bool)).symm q₁) true)
          (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0))) ∧
      (1 / 3 : ℝ≥0) ≤ Game.advantage
        ((coinAnd.msgDist ((piFinTwoEquiv (fun _ => Bool)).symm (false, true))).bind
          (fun m => ProbComp.eval (psmPointDistinguisher
            (coinAnd.msg ((piFinTwoEquiv (fun _ => Bool)).symm (false, true)) true) m)))
        ((coinAnd.msgDist ((piFinTwoEquiv (fun _ => Bool)).symm (true, false))).bind
          (fun m => ProbComp.eval (psmPointDistinguisher
            (coinAnd.msg ((piFinTwoEquiv (fun _ => Bool)).symm (false, true)) true) m))) := by
  let detAnd : PSMScheme (Fin 2) (fun _ => Bool) (fun _ => Bool) Unit Bool :=
    { randDist := _root_.PMF.pure (), enc := fun _ b _ => b, dec := fun m => m 0 && m 1 }
  let shortAdd : PSMScheme (Fin 2) (fun _ => ZMod 3) (fun _ => ZMod 3) (Fin 2) (ZMod 3) :=
    { randDist := PMF.uniformOfFintype (Fin 2), enc := fun _ x _ => x, dec := fun m => m 0 + m 1 }
  let coinAnd : PSMScheme (Fin 2) (fun _ => Bool) (fun _ => Bool) Bool Bool :=
    { randDist := PMF.coin ⟨2 / 3, by constructor <;> norm_num⟩
      enc := fun _ b _ => b, dec := fun m => m 0 && m 1 }
  have hdet_corr : detAnd.IsCorrect (fun x => x 0 && x 1) :=
    PSMScheme.isCorrect_of_forall _ _ fun _ _ => rfl
  have hshort_corr : shortAdd.IsCorrect (fun x => x 0 + x 1) :=
    PSMScheme.isCorrect_of_forall _ _ fun _ _ => rfl
  have hcoin_corr : coinAnd.IsCorrect (fun x => x 0 && x 1) :=
    PSMScheme.isCorrect_of_forall _ _ fun _ _ => rfl
  have hS3 : (Finset.univ.image (fun g : ZMod 3 => (g, -g))).card = 3 := by
    rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1, Finset.card_univ,
      ZMod.card]
  have hshort_adv := shortAdd.exists_foolingSet_advantage_ge_of_card_rand_lt hshort_corr
    (isFoolingSet_add (Finset.univ : Finset (ZMod 3))) (q₀ := ((0 : ZMod 3), (0 : ZMod 3)))
    (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩) (by decide)
  have hval : (coinAnd.randDist true).toNNReal = (2 / 3 : ℝ≥0) := by
    rw [← ENNReal.coe_inj, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    change (PMF.coin ⟨2 / 3, _⟩ true : ℝ≥0∞) = (2 / 3 : ℝ≥0)
    rw [PMF.coin_apply, ite_eq_left rfl,
      show (((⟨2 / 3, by constructor <;> norm_num⟩ : Set.Icc (0 : ℝ) 1) : ℝ)) =
        ((2 / 3 : ℝ≥0) : ℝ) by push_cast; rfl,
      ENNReal.ofReal_coe_nnreal]
  have hw23 : 2 * (coinAnd.randDist true).toNNReal - 1 = (1 / 3 : ℝ≥0) := by
    rw [hval, ← NNReal.coe_inj,
      NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
    push_cast; norm_num
  exact ⟨detAnd.foolingSet_sum_msgDist_le_one hdet_corr isFoolingSet_boolAnd ![false, true],
    detAnd.advantage_psmPoint_subsingleton_eq_one hdet_corr isFoolingSet_boolAnd
      (by simp) (by simp) (by decide) (),
    by simpa only [hS3, Fintype.card_fin, Nat.cast_ofNat] using hshort_adv,
    not_foolingSet_indistinguishableWithin_of_card_rand_lt (fun _ => detAnd)
      (fun x => x 0 && x 1) 0 hdet_corr isFoolingSet_boolAnd (by simp) (by decide)
      (fun (_ : ℕ) (_ : Unit) _ => True) () trivial (fun _ _ => (1 / 2 : ℝ≥0))
      (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num),
    by
      rw [← hw23]
      exact coinAnd.foolingSet_advantage_ge_of_rand_ge hcoin_corr isFoolingSet_boolAnd
        (by simp) (by simp) (by decide) true⟩

/-- Concrete `exists_psmOfEncScheme_advantage_ge` key-shortage witness (`|K| = 2 < 3 = |M|`
with `Bool` keys and `Fin 3` messages): `psmPointDistinguisher` achieves advantage `≥ 1/2`. -/
example :
    let enc : Bool → Fin 3 → Bool × Fin 3 := fun k m => (k, m)
    let sampleKey : ProbComp Bool := pure false
    ∃ m₁ : Fin 3, ∃ c₀ : Bool × Fin 3, m₁ ≠ 0 ∧
      (2 : ℝ≥0)⁻¹ ≤ Game.advantage
        (((psmOfEncScheme (ProbComp.eval sampleKey) enc).msgDist (fun _ => (0 : Fin 3))).bind
          (fun m => ProbComp.eval (psmPointDistinguisher (fun _ => c₀) m)))
        (((psmOfEncScheme (ProbComp.eval sampleKey) enc).msgDist (fun _ => m₁)).bind
          (fun m => ProbComp.eval (psmPointDistinguisher (fun _ => c₀) m))) := by
  simpa using exists_psmOfEncScheme_advantage_ge (fun (k : Bool) (m : Fin 3) => (k, m))
    (fun _ c => c.2) (fun _ _ => rfl) (by decide) (pure false) (0 : Fin 3)

end CslibFrontierTests.Crypto.PSM
