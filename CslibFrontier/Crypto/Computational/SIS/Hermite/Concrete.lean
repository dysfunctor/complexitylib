/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.SIS.Hermite
public import CslibFrontier.Crypto.Game.Concrete

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Crypto.Computational.SIS.Ajtai.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Finite-Control Hermite Module-SIS and Degenerate-Parameter Refutations

Provides finite-control admissibility (`WithinHermiteModuleSISControl`), asymptotic recovery of
`HermiteModuleSIS` from finite-control bounds (`hermiteModuleSIS_of_controlWithin`), and the
deterministic `q · e₀` solver (`hermiteBasisSolver`) refuting `HermiteModuleSIS M` when
`0 < M.d κ + M.k κ`, `0 < M.n κ`, and `M.q κ ≤ M.β κ` hold infinitely often
(`not_hermiteModuleSIS_of_q_le_beta`).

## Main definitions

* `Cslib.Crypto.WithinHermiteModuleSISControl`: finite-control admissibility predicate for
  `ModuleSISParams.HermiteSolver` over `M.encInput`.
* `Cslib.Crypto.hermiteBasisSolver`: uniform strict-PPT `q · e₀` solver for Hermite Module-SIS.

## Main results

* `Cslib.Crypto.hermiteModuleSIS_of_controlWithin`: recovers asymptotic `HermiteModuleSIS M` from
  negligible `WithinHermiteModuleSISControl` success bounds.
* `Cslib.Crypto.isPPT_hermiteBasisSolver`: uniform strict-PPT efficiency witness for
  `hermiteBasisSolver M`.
* `Cslib.Crypto.not_hermiteModuleSIS_of_q_le_beta`: asymptotic refutation of `HermiteModuleSIS M`
  when `0 < M.d κ + M.k κ ∧ 0 < M.n κ ∧ M.q κ ≤ M.β κ` holds infinitely often.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-- Finite-control admissibility predicate for `ModuleSISParams.HermiteSolver` over
`M.encInput`. -/
abbrev WithinHermiteModuleSISControl (M : ModuleSISParams) (_κ : ℕ) (B : ControlProfile)
    (S : M.HermiteSolver) : Prop :=
  WithinControlProfile M.encInput encBits _κ B fun x =>
    ModuleSIS.encodeVec <$> S x.secParam x.matrix

/-- Recover asymptotic `HermiteModuleSIS M` from concrete `WithinHermiteModuleSISControl`
bounds that are negligible along every polynomially bounded step profile. -/
theorem hermiteModuleSIS_of_controlWithin (M : ModuleSISParams) {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.SuccWithin
      (fun (S : M.HermiteSolver) κ => ProbComp.eval (ModuleSIS.hermiteExperiment (M.β κ) (S κ)))
      (WithinHermiteModuleSISControl M) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    HermiteModuleSIS M := by
  intro S hS; obtain ⟨B, hpoly, hB⟩ := exists_withinControlProfile_of_isPPTOn hS
  exact negligible_of_le (hneg B hpoly) fun κ => hconc κ B S (hB κ)

/-- Deterministic uniform strict-PPT Hermite Module-SIS solver returning `q · e₀` (all entries
zero except constant coefficient `q` at coordinate `(0, 0)`). -/
@[expose] def hermiteBasisSolver (M : ModuleSISParams) : M.HermiteSolver :=
  fun κ _ => pure fun j t => if j.val = 0 ∧ t.val = 0 then (M.q κ : ℤ) else 0

/-- `hermiteBasisSolver M` is uniform strict PPT whenever `M.k, M.n` (unary) and `M.q`
(binary) are poly-time (`M.d κ * M.n κ` is read from `rows.length` of `x.matrix`). -/
theorem isPPT_hermiteBasisSolver (M : ModuleSISParams)
    (hk : ComputableInPolyTime M.k encUnary encUnary)
    (hn : ComputableInPolyTime M.n encUnary encUnary)
    (hq : ComputableInPolyTime M.q encUnary encNat) :
    ModuleSISParams.HermiteSolver.IsPPT (hermiteBasisSolver M) := by
  have hwords : ComputableInPolyTime (ModuleSISParams.Input.words (M := M))
      M.encInput (encProd encUnary encBits) := ComputableInPolyTime.of_eq fun _ => rfl
  have hsec : ComputableInPolyTime (fun x : M.Input => x.secParam) M.encInput encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp' hwords
  have hmat : ComputableInPolyTime (fun x : M.Input => ModuleSIS.encodeMatrix x.matrix)
      M.encInput encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp' hwords
  have hrows : ComputableInPolyTime
      (fun x : M.Input => (Decoder.list (Decoder.list Decoder.nat)).decode
        (ModuleSIS.encodeMatrix x.matrix))
      M.encInput (encList (encList encNat)) :=
    (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime.comp hmat
  have hdn : ComputableInPolyTime
      (fun x : M.Input => ((Decoder.list (Decoder.list Decoder.nat)).decode
        (ModuleSIS.encodeMatrix x.matrix)).length)
      M.encInput encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp hrows
  have hlist : ComputableInPolyTime
      (fun x : M.Input =>
        (List.range (((Decoder.list (Decoder.list Decoder.nat)).decode
            (ModuleSIS.encodeMatrix x.matrix)).length + M.k x.secParam * M.n x.secParam)).map
          fun i => if i = 0 then (M.q x.secParam : ℤ) else 0)
      M.encInput (encList encIntBin) := by
    have _ := hdn.unary_add' ((hk.comp' hsec).unary_mul' (hn.comp' hsec))
    have _ := hq.comp' hsec
    realize_ppt
  have hcomp : ComputableInPolyTime
      (fun x : M.Input => ModuleSIS.encodeVec
        (fun (j : Fin (M.d x.secParam + M.k x.secParam)) (t : Fin (M.n x.secParam)) =>
          if j.val = 0 ∧ t.val = 0 then (M.q x.secParam : ℤ) else 0))
      M.encInput encBits := by
    refine hlist.of_enc_eq fun x => ?_
    change encList encIntBin _ = encList encIntBin _
    congr 1
    have hlen : ((Decoder.list (Decoder.list Decoder.nat)).decode
        (ModuleSIS.encodeMatrix x.matrix)).length + M.k x.secParam * M.n x.secParam =
        (M.d x.secParam + M.k x.secParam) * M.n x.secParam := by
      rw [ModuleSIS.encodeMatrix, SIS.encodeMatrix, Decoder.decode_enc, List.length_ofFn,
        Nat.add_mul]
    rw [hlen]
    apply List.ext_getElem (by simp) fun c hc _ => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, flattenPolyVec,
      Function.comp_apply, Function.uncurry, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
    congr 1
    by_cases hc0 : c = 0
    · simp [hc0]
    · have hne : ¬ (c / M.n x.secParam = 0 ∧ c % M.n x.secParam = 0) := fun ⟨h1, h2⟩ =>
        hc0 (by rw [← Nat.div_add_mod c (M.n x.secParam), h1, h2]; ring)
      simp only [hc0, hne]
  simpa [ModuleSISParams.HermiteSolver.IsPPT, hermiteBasisSolver] using hcomp.isPPTOn

/-- Asymptotic Hermite Module-SIS refutation: whenever `0 < M.d κ + M.k κ`, `0 < M.n κ`, and
`M.q κ ≤ M.β κ` hold infinitely often with poly-time `M.k, M.n, M.q`, `HermiteModuleSIS M`
fails. -/
theorem not_hermiteModuleSIS_of_q_le_beta (M : ModuleSISParams)
    (hk : ComputableInPolyTime M.k encUnary encUnary)
    (hn : ComputableInPolyTime M.n encUnary encUnary)
    (hq : ComputableInPolyTime M.q encUnary encNat)
    (hfreq : ∃ᶠ κ in Filter.atTop, 0 < M.d κ + M.k κ ∧ 0 < M.n κ ∧ M.q κ ≤ M.β κ) :
    ¬ HermiteModuleSIS M := by
  intro hSIS
  refine not_negligible_of_frequently_ge (c := 1) one_ne_zero
    (hfreq.mono fun κ ⟨hdk, hnκ, hqb⟩ => ?_)
    (hSIS (hermiteBasisSolver M) (isPPT_hermiteBasisSolver M hk hn hq))
  rw [ModuleSIS.hermiteAdvantage, ModuleSIS.hermiteExperiment]
  simp only [hermiteBasisSolver, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  refine le_of_eq (Game.succProbability_bind_eq_of_support _ fun A _ =>
    Game.succProbability_eq_one_iff.mpr ?_).symm
  have hvec : (fun (j : Fin (M.d κ + M.k κ)) (t : Fin (M.n κ)) =>
      if j.val = 0 ∧ t.val = 0 then (M.q κ : ℤ) else 0) =
      unflattenPolyVec (qBasisVec (M.q κ) ((M.d κ + M.k κ) * M.n κ)) := by
    funext j t
    simp only [unflattenPolyVec, qBasisVec]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      apply h2
      rw [finProdFinEquiv_apply_val, h1.1, h1.2]
      ring
    · exfalso
      rw [finProdFinEquiv_apply_val] at h2
      dsimp only at h2
      exact h1 ⟨(Nat.mul_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left h2)).resolve_left hnκ.ne',
        Nat.eq_zero_of_add_eq_zero_right h2⟩
    · rfl
  have hsol : ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix A) (M.β κ)
      (fun j t => if j.val = 0 ∧ t.val = 0 then (M.q κ : ℤ) else 0) := by
    rw [hvec, ← ModuleSIS.isSolution_expandModuleMatrix_iff, flattenPolyVec_unflattenPolyVec]
    exact isSolution_qBasisVec (Nat.mul_pos hdk hnκ) hqb _
  exact congrArg PMF.pure (decide_eq_true_iff.mpr hsol)

end Cslib.Crypto
