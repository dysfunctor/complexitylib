/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DiffieHellman.WordControlConcrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PolyTime

/-!
# Finite-control concrete CDH bounds and word-to-typed CDH reduction

Provides finite-control `ControlProfile` admissibility `PrimeOrderGroupFamily.WithinCDHControl`
for typed CDH adversaries, asymptotic recovery `PrimeOrderGroupFamily.cdh_of_controlWithin`, and
adversary-independent finite-control overhead certificates lifting `WithinWordCDHControl` to
`WithinCDHControl` for `DecodablePrimeOrderGroupFamily.wordToTypedCDHAdversary` (both
`ControlProfile` and length-capped scalar `StageControlBudget` forms).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.WithinCDHControl`: finite-control `ControlProfile`
  admissibility predicate for typed CDH adversaries.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.cdh_of_controlWithin`: asymptotic recovery of
  `PrimeOrderGroupFamily.CDH` from `WithinCDHControl` bounds negligible on polynomial step
  profiles.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.exists_withinCDHControl_wordToTypedCDHAdversary`:
  adversary-independent `(kGlue, sGlue, c, d)` finite-control lift for `wordToTypedCDHAdversary`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.withinCDHControlUpTo_wordToTypedCDHAdversary`:
  scalar length-capped finite-control lift for `wordToTypedCDHAdversary`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.wordCDH_succWithin_of_cdh`: concrete finite-control
  `SuccWithin` reduction from `WithinWordCDHControl` to `WithinCDHControl`.
-/

public section

namespace Cslib.Crypto

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

namespace PrimeOrderGroupFamily

/-- A typed CDH adversary over `F` runs within `ControlProfile` `B` on `F.encCDHInput`. -/
abbrev WithinCDHControl (F : PrimeOrderGroupFamily) (n : ℕ) (B : ControlProfile)
    (adversary : F.CDHAdversary) : Prop :=
  WithinControlProfile F.encCDHInput encBits n B fun x =>
    F.encode x.groupParameters <$> adversary x.secParam x.groupParameters x.leftPublic x.rightPublic

/-- Recover asymptotic `PrimeOrderGroupFamily.CDH` from finite-control `WithinCDHControl` bounds
that are negligible on every polynomially bounded step profile. -/
theorem cdh_of_controlWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hcdh : Game.SuccWithin (F.cdhGame setup) (WithinCDHControl F) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    F.CDH setup := by
  intro A hA
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg b hb) fun n => hcdh n b A (hw n)

-- Checked input-reading non-vacuity witness for `WithinCDHControl`: encodes
-- `leftPublic + rightPublic` under `groupParameters`, reading `F.encCDHInput` across every `n`.
private example (F : PrimeOrderGroupFamily) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, WithinCDHControl F n B fun _ _ u v => pure (u + v) := by
  have hd : ComputableInPolyTime (fun x : F.CDHInput => x.groupParameters)
      F.encCDHInput F.encDesc := F.encCDHInput_groupParameters_polyTime .id'
  have hu : ComputableInPolyTime (fun x : F.CDHInput => F.encode x.groupParameters x.leftPublic)
      F.encCDHInput encBits := F.encCDHInput_leftPublic_polyTime .id'
  have hv : ComputableInPolyTime (fun x : F.CDHInput => F.encode x.groupParameters x.rightPublic)
      F.encCDHInput encBits := F.encCDHInput_rightPublic_polyTime .id'
  have hadd : IsPPTOn F.encCDHInput encBits fun x : F.CDHInput =>
      F.encode x.groupParameters <$> (pure (x.leftPublic + x.rightPublic) : ProbComp _) :=
    (F.computableInPolyTime_add_comp hd hu hv).isPPTOn.congr fun x => by
      simp [PrimeOrderGroupFamily.add_encode]
  exact exists_withinControlProfile_of_isPPTOn hadd

end PrimeOrderGroupFamily

namespace DecodablePrimeOrderGroupFamily

attribute [local fun_prop]
  Cslib.Crypto.PrimeOrderGroupFamily.encCDHInput_secParam_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encCDHInput_groupParameters_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encCDHInput_leftPublic_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encCDHInput_rightPublic_polyTime

/-- **Adversary-independent finite-control overhead for `wordToTypedCDHAdversary`:** fixed
overheads `(kGlue, sGlue, c, d)` lift `WithinWordCDHControl` to `WithinCDHControl`. -/
theorem exists_withinCDHControl_wordToTypedCDHAdversary (F : DecodablePrimeOrderGroupFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (n : ℕ) (B : ControlProfile)
      (adversary : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool)),
      PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily n B adversary →
      PrimeOrderGroupFamily.WithinCDHControl F.toPrimeOrderGroupFamily n
        (keepPrepPostControlProfile kGlue sGlue c d B)
        (F.wordToTypedCDHAdversary adversary) := by
  let prep (x : F.toPrimeOrderGroupFamily.CDHInput) : ℕ × F.Desc × List Bool × List Bool :=
    (x.secParam, x.groupParameters, F.encode x.groupParameters x.leftPublic,
      F.encode x.groupParameters x.rightPublic)
  let post (w : F.toPrimeOrderGroupFamily.CDHInput × List Bool) : List Bool :=
    if F.isElem (w.1.groupParameters, w.2) then w.2 else F.encode w.1.groupParameters 0
  have hprep : ComputableInPolyTime prep F.toPrimeOrderGroupFamily.encCDHInput
      F.toPrimeOrderGroupFamily.encWordCDHInput := by
    polytime [prep]
  have hpost : ComputableInPolyTime post
      (encProd F.toPrimeOrderGroupFamily.encCDHInput encBits) encBits := by
    polytime [post]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hpp⟩ :=
    exists_withinControlProfile_keepPrepPost
      (ComputableInPolyTime.id' (encIn := F.toPrimeOrderGroupFamily.encCDHInput)) hprep hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hA => ?_⟩
  refine (hpp n B (fun x => adversary x.1 x.2) hA).congr fun x => ?_
  simp only [DecodablePrimeOrderGroupFamily.wordToTypedCDHAdversary, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, pmf_norm, Function.comp_def, prep, post]
  refine congrArg (PMF.map · _) (funext fun guess => ?_)
  exact (F.encode_decode_getD x.groupParameters guess 0).symm

/-- Scalar length-capped lift for `wordToTypedCDHAdversary`. -/
theorem withinCDHControlUpTo_wordToTypedCDHAdversary
    {F : DecodablePrimeOrderGroupFamily} {maxLen : ℕ → ℕ} {n kGlue sGlue c d : ℕ}
    {B : StageControlBudget}
    {adversary : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool)}
    (hwrap : ∀ B' : ControlProfile,
      PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily n B' adversary →
      PrimeOrderGroupFamily.WithinCDHControl F.toPrimeOrderGroupFamily n
        (keepPrepPostControlProfile kGlue sGlue c d B')
        (F.wordToTypedCDHAdversary adversary))
    (hA : WithinControlProfileUpTo F.toPrimeOrderGroupFamily.encWordCDHInput encBits
      (fun k => gluePoly c d (maxLen k)) n B fun x => adversary x.1 x.2) :
    WithinControlProfileUpTo F.toPrimeOrderGroupFamily.encCDHInput encBits maxLen n
      (keepPrepPostControlBudget kGlue sGlue c d B (maxLen n))
      (fun x => F.encode x.groupParameters <$>
        F.wordToTypedCDHAdversary adversary x.secParam x.groupParameters x.leftPublic
          x.rightPublic) := by
  rcases hA with ⟨T, hT, hc⟩
  exact ⟨keepPrepPostSteps c d T, fun _ hm => keepPrepPostSteps_le_const hm hT,
    hwrap ⟨B.tapes, B.states, T⟩ hc⟩

/-- Concrete finite-control `SuccWithin` reduction from `WithinWordCDHControl` to `WithinCDHControl`
for every `DecodablePrimeOrderGroupFamily`. -/
theorem wordCDH_succWithin_of_cdh (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hcdh : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhGame setup)
      (PrimeOrderGroupFamily.WithinCDHControl F.toPrimeOrderGroupFamily) ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ Game.SuccWithin
      (F.toPrimeOrderGroupFamily.cdhWordGame setup)
      (PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily)
      fun n B => ε n (keepPrepPostControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinCDHControl_wordToTypedCDHAdversary F
  refine ⟨kGlue, sGlue, c, d, hc, hd, ?_⟩
  simpa using Game.SuccWithin.of_reduction hcdh
    F.wordToTypedCDHAdversary
    (fun _ B => keepPrepPostControlProfile kGlue sGlue c d B)
    (fun _ _ => 1) (fun _ _ => 0)
    hmap
    (fun n _ A _ => by
      simpa using F.succProbability_cdhWordGame_le_cdhGame setup A n)

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
