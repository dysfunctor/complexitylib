/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment.BDLOP.Basic
public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.SIS.Native
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Crypto.Computational.Commitment.BDLOP.Binding
import CslibFrontier.Crypto.Computational.LWE.Module.Native
import CslibFrontier.Crypto.Computational.SIS.Module.ApproximateSampling
import CslibFrontier.Crypto.Computational.StatisticalIndistinguishability
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# BDLOP Computational Hiding from Decision Module-LWE

Proves both concrete and asymptotic computational hiding for systematic BDLOP commitments under
`DecisionModuleLWEWith`:

* `bdlop_hiding_advantage_le_moduleLWE`: exact game-equivalence reduction bounding the concrete
  hiding advantage between `bdlopHidingGame` and `bdlopUniformGame` by `ModuleLWE.advantage` via
  `bdlopFromLWESample`.
* `bdlop_hiding_indistinguishable_uniform`: asymptotic indistinguishability of encoded real BDLOP
  commitments (`bdlopHidingEnsemble`) from independent uniform commitments (`bdlopUniformEnsemble`)
  via the uniform strict-PPT word processor `bdlopHidingWordProc`.
* `bdlop_hiding_indistinguishable`: asymptotic indistinguishability between any two poly-time
  message families `m₀` and `m₁`.

## Main definitions

* `Cslib.Crypto.bdlopHidingGame`, `Cslib.Crypto.bdlopUniformGame`: concrete hiding and ideal
  uniform games under `bdlopSystematicKeyLaw`.
* `Cslib.Crypto.polyMatMul`, `Cslib.Crypto.bdlopCombineError`, `Cslib.Crypto.bdlopFromLWESample`:
  polynomial matrix multiplication, joint error law, and the explicit Module-LWE-to-BDLOP sample
  embedding.
* `Cslib.Crypto.bdlopHidingEnsemble`, `Cslib.Crypto.bdlopUniformEnsemble`: asymptotic encoded
  real and uniform `(key, com)` ensembles.

## Main results

* `Cslib.Crypto.bdlop_hiding_advantage_le_moduleLWE`: concrete hiding bound from Module-LWE.
* `Cslib.Crypto.bdlop_hiding_indistinguishable_uniform`: asymptotic uniform hiding from
  `DecisionModuleLWEWith`.
* `Cslib.Crypto.bdlop_hiding_indistinguishable`: asymptotic message-pair hiding from
  `DecisionModuleLWEWith`.

## Implementation notes

* The Module-LWE-to-BDLOP embedding `bdlopFromLWESample` is factored once and reused across both
  the concrete game hop (`bdlop_hiding_advantage_le_moduleLWE`) and the asymptotic word-level
  encoding proof (`bdlopMkView`), avoiding duplicated `let A_top / A_bot / b₁ / b₂ / A₁_right`
  blocks in theorem statements.
* The concrete and ensemble equivalences rely on three explicit bijections
  (`bdlopRightSplitEquiv`, `bdlopRealEquiv`, `bdlopTargetEquiv`) applied via `relabel_uniform`
  and `pmf_swap`.

## References

Background construction (primary PDF was not locally opened for internal locators):

* [C. Baum, I. Damgård, V. Lyubashevsky, S. Oechsner, and C. Peikert, *More Efficient
  Commitments from Structured Lattice Assumptions*][BaumDLOP2018], SCN 2018.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped _root_.Matrix ENNReal NNReal

/-! ### Concrete Hiding Games and Module-LWE Reduction -/

section ConcreteHiding

variable {n_b l k_s d q : ℕ}

/-- BDLOP computational hiding game under the systematic key distribution `bdlopSystematicKeyLaw`:
draw uniform `(A₁_right, A₂_right)`, build `key = bdlopSystematicKey A₁_right A₂_right`, draw
randomness `(r₁, r₂, r₃)` from `(r₁Law, r₂Law, r₃Law)`, and run `D` on `(key, commit key r m)`. -/
@[expose] noncomputable def bdlopHidingGame [NeZero q]
    (r₁Law : PMF (Fin n_b → Fin d → ZMod q))
    (r₂Law : PMF (Fin l → Fin d → ZMod q))
    (r₃Law : PMF (Fin k_s → Fin d → ZMod q))
    (m : Fin l → Fin d → ZMod q)
    (D : BDLOPKey d q n_b l (n_b + (l + k_s)) × BDLOPCommitment d q n_b l → ProbComp Bool) :
    Game :=
  (PMF.uniformOfFintype (Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))).bind
    fun A₁_right =>
      (PMF.uniformOfFintype (Matrix (Fin l) (Fin k_s) (Fin d → ZMod q))).bind fun A₂_right =>
        r₁Law.bind fun r₁ =>
          r₂Law.bind fun r₂ =>
            r₃Law.bind fun r₃ =>
              let key := bdlopSystematicKey A₁_right A₂_right
              ProbComp.eval (D (key, bdlopCommit key (Fin.append r₁ (Fin.append r₂ r₃)) m))

/-- Ideal uniform BDLOP hiding game under the same systematic key distribution: uniform
`(A₁_right, A₂_right)` and an independent uniform commitment `com : BDLOPCommitment`. -/
@[expose] noncomputable def bdlopUniformGame [NeZero q]
    (D : BDLOPKey d q n_b l (n_b + (l + k_s)) × BDLOPCommitment d q n_b l → ProbComp Bool) :
    Game :=
  (PMF.uniformOfFintype (Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))).bind
    fun A₁_right =>
      (PMF.uniformOfFintype (Matrix (Fin l) (Fin k_s) (Fin d → ZMod q))).bind fun A₂_right =>
        (PMF.uniformOfFintype (BDLOPCommitment d q n_b l)).bind fun com =>
          ProbComp.eval (D (bdlopSystematicKey A₁_right A₂_right, com))

/-- Module-polynomial matrix product `(M ⬝ N) i k = ∑ j, negacyclicMul (M i j) (N j k)`. -/
@[expose] def polyMatMul {R : Type*} [Ring R]
    (M : Matrix (Fin n_b) (Fin l) (Fin d → R))
    (N : Matrix (Fin l) (Fin k_s) (Fin d → R)) : Matrix (Fin n_b) (Fin k_s) (Fin d → R) :=
  fun i k => ∑ j : Fin l, negacyclicMul (M i j) (N j k)

private theorem moduleSISMap_polyMatMul
    (M : Matrix (Fin n_b) (Fin l) (Fin d → ZMod q))
    (N : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q))
    (s : Fin k_s → Fin d → ZMod q) :
    moduleSISMap (polyMatMul M N) s = moduleSISMap M (moduleSISMap N s) := by
  funext i
  simp only [moduleSISMap, polyMatMul, sum_negacyclicMul, negacyclicMul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  exact negacyclicMul_assoc (M i j) (N j k) (s k)

/-- Joint BDLOP error distribution appending `r₁` (`n_b` rows) and `r₂` (`l` rows). -/
@[expose] noncomputable def bdlopCombineError
    (r₁Law : PMF (Fin n_b → Fin d → ZMod q))
    (r₂Law : PMF (Fin l → Fin d → ZMod q)) : PMF (Fin (n_b + l) → Fin d → ZMod q) :=
  r₁Law.bind fun r₁ => r₂Law.map fun r₂ => Fin.append r₁ r₂

/-- Embed a Module-LWE sample `(A_lwe, b_lwe)` on `(n_b + l) × k_s` together with an auxiliary
block `A₁₁` and message `m` into a systematic BDLOP key and commitment:
`A₁_right = [A₁₁ | A_top + A₁₁ · A_bot]`, `A₂_right = A_bot`,
`com = ⟨b₁ + A₁₁ · b₂, b₂ + m⟩`. -/
@[expose] def bdlopFromLWESample
    (m : Fin l → Fin d → ZMod q)
    (A₁₁ : Matrix (Fin n_b) (Fin l) (Fin d → ZMod q))
    (A_lwe : Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q))
    (b_lwe : Fin (n_b + l) → Fin d → ZMod q) :
    BDLOPKey d q n_b l (n_b + (l + k_s)) × BDLOPCommitment d q n_b l :=
  let A_top : Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.castAdd l i)
  let A_bot : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.natAdd n_b i)
  let b₁ : Fin n_b → Fin d → ZMod q := fun i => b_lwe (Fin.castAdd l i)
  let b₂ : Fin l → Fin d → ZMod q := fun i => b_lwe (Fin.natAdd n_b i)
  let A₁_right : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q) :=
    fun i => Fin.append (A₁₁ i) (A_top i + polyMatMul A₁₁ A_bot i)
  (bdlopSystematicKey A₁_right A_bot, ⟨b₁ + moduleSISMap A₁₁ b₂, b₂ + m⟩)

private theorem bdlopHiding_algebra_t1
    (A₁₁ : Matrix (Fin n_b) (Fin l) (Fin d → ZMod q))
    (A_lwe : Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q))
    (s : Fin k_s → Fin d → ZMod q) (e₁ : Fin n_b → Fin d → ZMod q)
    (e₂ : Fin l → Fin d → ZMod q) :
    moduleSISMap
        (bdlopFromLWESample 0 A₁₁ A_lwe (ModuleLWE.sample A_lwe s (Fin.append e₁ e₂))).1.A₁
        (Fin.append e₁ (Fin.append e₂ s)) =
      (bdlopFromLWESample 0 A₁₁ A_lwe (ModuleLWE.sample A_lwe s (Fin.append e₁ e₂))).2.t₁ := by
  dsimp only [bdlopFromLWESample, bdlopSystematicKey, ModuleLWE.sample]
  let A_top : Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.castAdd l i)
  let A_bot : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.natAdd n_b i)
  let M : Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q) := A_top + polyMatMul A₁₁ A_bot
  -- Step 1: expand the Hermite matrix action `[I | A₁₁ | A_top + A₁₁ · A_bot] · (e₁, e₂, s)`.
  have hherm := ModuleSIS.moduleSISMap_hermiteMatrix
    (fun i => Fin.append (A₁₁ i) (M i)) e₁ (Fin.append e₂ s)
  conv_lhs =>
    change moduleSISMap (ModuleSIS.hermiteMatrix (fun i => Fin.append (A₁₁ i) (M i)))
      (Fin.append e₁ (Fin.append e₂ s))
    rw [hherm]
  have hsplit : moduleSISMap (fun i => Fin.append (A₁₁ i) (M i)) (Fin.append e₂ s) =
      moduleSISMap A₁₁ e₂ + moduleSISMap A_top s +
        moduleSISMap A₁₁ (moduleSISMap A_bot s) := by
    funext r
    simp only [moduleSISMap, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    have hpoly : (∑ j : Fin k_s, negacyclicMul (M r j) (s j)) =
        moduleSISMap A_top s r + moduleSISMap (polyMatMul A₁₁ A_bot) s r := by
      change ∑ j : Fin k_s, negacyclicMul (A_top r j + polyMatMul A₁₁ A_bot r j) (s j) = _
      simp only [add_negacyclicMul, Finset.sum_add_distrib, moduleSISMap]
    rw [hpoly, moduleSISMap_polyMatMul A₁₁ A_bot s]
    change moduleSISMap A₁₁ e₂ r + _ = _
    simp only [Pi.add_apply]
    abel
  -- Step 2: regroup terms to match `b₁ + A₁₁ · b₂`.
  rw [hsplit]
  funext i c
  have ha := congrFun (congrFun (moduleSISMap_add A₁₁
    (fun r => moduleSISMap A_lwe s (Fin.natAdd n_b r)) e₂) i) c
  simp only [Pi.add_apply, Fin.append_left, Fin.append_right] at ha ⊢
  have hb : moduleSISMap A₁₁ (fun i => moduleSISMap A_lwe s (Fin.natAdd n_b i) + e₂ i) i c =
      moduleSISMap A₁₁ (fun r => moduleSISMap A_lwe s (Fin.natAdd n_b r)) i c +
        moduleSISMap A₁₁ e₂ i c := ha
  rw [hb]
  change e₁ i c + (moduleSISMap A₁₁ e₂ i c + moduleSISMap A_lwe s (Fin.castAdd l i) c +
      moduleSISMap A₁₁ (fun r => moduleSISMap A_lwe s (Fin.natAdd n_b r)) i c) = _
  abel

private theorem bdlopHiding_algebra
    (A₁₁ : Matrix (Fin n_b) (Fin l) (Fin d → ZMod q))
    (A_lwe : Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q))
    (m : Fin l → Fin d → ZMod q) (s : Fin k_s → Fin d → ZMod q)
    (e₁ : Fin n_b → Fin d → ZMod q) (e₂ : Fin l → Fin d → ZMod q) :
    ((bdlopFromLWESample m A₁₁ A_lwe (ModuleLWE.sample A_lwe s (Fin.append e₁ e₂))).1,
      bdlopCommit
        (bdlopFromLWESample m A₁₁ A_lwe (ModuleLWE.sample A_lwe s (Fin.append e₁ e₂))).1
        (Fin.append e₁ (Fin.append e₂ s)) m) =
      bdlopFromLWESample m A₁₁ A_lwe (ModuleLWE.sample A_lwe s (Fin.append e₁ e₂)) := by
  congr 1
  ext i c
  · exact congrFun (congrFun (bdlopHiding_algebra_t1 A₁₁ A_lwe s e₁ e₂) i) c
  · simp only [bdlopFromLWESample, bdlopCommit, bdlopSystematicKey, ModuleLWE.sample,
      Fin.append_right, Pi.add_apply]
    have h2 : moduleSISMap (fun i => Fin.append (0 : Fin n_b → Fin d → ZMod q)
        (Fin.append (fun j => if j = i then (1 : Negacyclic (ZMod q) d).coeffs else 0)
          (A_lwe (Fin.natAdd n_b i)))) (Fin.append e₁ (Fin.append e₂ s)) =
        e₂ + moduleSISMap (fun i => A_lwe (Fin.natAdd n_b i)) s := by
      funext r
      simp only [moduleSISMap, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.add_apply]
      rw [Finset.sum_eq_single r]
      · simp
      · intro j _ hjr
        simp [hjr]
      · simp
    have h2' := congrFun (congrFun h2 i) c
    simp only [Pi.add_apply] at h2' ⊢
    rw [h2']
    simp only [moduleSISMap]
    ring

private def bdlopRealEquiv
    (A₁₁ : Matrix (Fin n_b) (Fin l) (Fin d → ZMod q)) :
    Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q) ≃
      Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q) × Matrix (Fin l) (Fin k_s) (Fin d → ZMod q) where
  toFun A :=
    let A_top : Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q) := fun i => A (Fin.castAdd l i)
    let A_bot : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q) := fun i => A (Fin.natAdd n_b i)
    (A_top + polyMatMul A₁₁ A_bot, A_bot)
  invFun p i := Fin.addCases (fun i₁ => p.1 i₁ - polyMatMul A₁₁ p.2 i₁) (fun i₂ => p.2 i₂) i
  left_inv A := by
    ext i c x
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · dsimp only
      simp only [Fin.addCases_left, Pi.sub_apply]
      exact add_sub_cancel_right _ _
    · simp
  right_inv p := by
    rcases p with ⟨A₁₂, A₂⟩
    ext i c x
    · dsimp only
      simp only [Fin.addCases_left, Fin.addCases_right]
      exact sub_add_cancel _ _
    · simp

private def bdlopRightSplitEquiv :
    ((Fin n_b → Fin l → Fin d → ZMod q) × Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q)) ≃
      Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q) where
  toFun p i := Fin.append (p.1 i) (p.2 i)
  invFun A := (fun i j => A i (Fin.castAdd k_s j), fun i j => A i (Fin.natAdd l j))
  left_inv p := by
    rcases p with ⟨M, N⟩
    ext i j <;> simp
  right_inv A := by
    ext i j
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;> simp

private def bdlopTargetEquiv
    (A₁₁ : Fin n_b → Fin l → Fin d → ZMod q) (m : Fin l → Fin d → ZMod q) :
    (Fin (n_b + l) → Fin d → ZMod q) ≃ BDLOPCommitment d q n_b l where
  toFun b :=
    let b₁ : Fin n_b → Fin d → ZMod q := fun i => b (Fin.castAdd l i)
    let b₂ : Fin l → Fin d → ZMod q := fun i => b (Fin.natAdd n_b i)
    ⟨b₁ + moduleSISMap A₁₁ b₂, b₂ + m⟩
  invFun com := Fin.addCases
    (fun i₁ => (com.t₁ - moduleSISMap A₁₁ (com.t₂ - m)) i₁)
    (fun i₂ => (com.t₂ - m) i₂)
  left_inv b := by
    ext i c
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;> simp
  right_inv com := by
    ext i c
    · simp only [Fin.addCases_left, Fin.addCases_right, Pi.add_apply, Pi.sub_apply]
      change com.t₁ i c - moduleSISMap A₁₁ (com.t₂ - m) i c +
          moduleSISMap A₁₁ (com.t₂ - m) i c = com.t₁ i c
      exact sub_add_cancel _ _
    · simp

private theorem uniform_bdlopRightSplit_bind [NeZero q] {γ : Type*}
    (f : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q) → PMF γ) :
    (PMF.uniformOfFintype (Fin n_b → Fin l → Fin d → ZMod q)).bind (fun A₁₁ =>
      (PMF.uniformOfFintype (Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q))).bind fun A₁₂ =>
        f (bdlopRightSplitEquiv (n_b := n_b) (l := l) (k_s := k_s) (d := d) (q := q)
          (A₁₁, A₁₂))) =
      (PMF.uniformOfFintype (Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))).bind f := by
  relabel_uniform (bdlopRightSplitEquiv (n_b := n_b) (l := l) (k_s := k_s) (d := d) (q := q))

private theorem uniform_bdlopReal_bind [NeZero q] {γ : Type*}
    (A₁₁ : Fin n_b → Fin l → Fin d → ZMod q)
    (f : Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q) →
      Matrix (Fin l) (Fin k_s) (Fin d → ZMod q) → PMF γ) :
    (PMF.uniformOfFintype (Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q))).bind (fun A₁₂ =>
      (PMF.uniformOfFintype (Matrix (Fin l) (Fin k_s) (Fin d → ZMod q))).bind (f A₁₂)) =
      (PMF.uniformOfFintype (Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q))).bind fun A =>
        f (bdlopRealEquiv A₁₁ A).1 (bdlopRealEquiv A₁₁ A).2 := by
  relabel_uniform ← (bdlopRealEquiv A₁₁)

private theorem uniform_bdlopTarget_bind [NeZero q] {γ : Type*}
    (A₁₁ : Fin n_b → Fin l → Fin d → ZMod q) (m : Fin l → Fin d → ZMod q)
    (f : BDLOPCommitment d q n_b l → PMF γ) :
    (PMF.uniformOfFintype (Fin (n_b + l) → Fin d → ZMod q)).bind (fun b =>
      f (bdlopTargetEquiv A₁₁ m b)) =
      (PMF.uniformOfFintype (BDLOPCommitment d q n_b l)).bind f := by
  relabel_uniform (bdlopTargetEquiv A₁₁ m)

private theorem bdlopHidingGame_eq_moduleLWE_realGame [NeZero q]
    (r₁Law : PMF (Fin n_b → Fin d → ZMod q))
    (r₂Law : PMF (Fin l → Fin d → ZMod q))
    (r₃Law : PMF (Fin k_s → Fin d → ZMod q))
    (m : Fin l → Fin d → ZMod q)
    (D : BDLOPKey d q n_b l (n_b + (l + k_s)) × BDLOPCommitment d q n_b l → ProbComp Bool) :
    bdlopHidingGame r₁Law r₂Law r₃Law m D =
      ModuleLWE.realGame r₃Law (bdlopCombineError r₁Law r₂Law) (fun A_lwe b_lwe => do
        let A₁₁ ← ProbComp.uniform (Matrix (Fin n_b) (Fin l) (Fin d → ZMod q))
        D (bdlopFromLWESample m A₁₁ A_lwe b_lwe)) := by
  unfold bdlopHidingGame ModuleLWE.realGame bdlopCombineError
  simp only [ModuleLWE.eval_realExperiment, pmf_norm, ProbComp.eval_uniform]
  rw [← uniform_bdlopRightSplit_bind]
  conv_lhs =>
    arg 2
    ext A₁₁
    rw [uniform_bdlopReal_bind A₁₁]
  have huni : PMF.uniformOfFintype (Matrix (Fin n_b) (Fin l) (Fin d → ZMod q)) =
      PMF.uniformOfFintype (Fin n_b → Fin l → Fin d → ZMod q) := rfl
  conv_rhs => rw [huni]
  pmf_swap
  exact congrArg (fun x => ProbComp.eval (D x)) (bdlopHiding_algebra _ _ m _ _ _)

private theorem bdlopUniformGame_eq_moduleLWE_randomGame [NeZero q]
    (m : Fin l → Fin d → ZMod q)
    (D : BDLOPKey d q n_b l (n_b + (l + k_s)) × BDLOPCommitment d q n_b l → ProbComp Bool) :
    bdlopUniformGame D =
      ModuleLWE.randomGame (fun A_lwe b_lwe => do
        let A₁₁ ← ProbComp.uniform (Matrix (Fin n_b) (Fin l) (Fin d → ZMod q))
        D (bdlopFromLWESample m A₁₁ A_lwe b_lwe)) := by
  unfold bdlopUniformGame ModuleLWE.randomGame
  simp only [ModuleLWE.eval_randomExperiment, pmf_norm, ProbComp.eval_uniform]
  rw [← uniform_bdlopRightSplit_bind]
  conv_lhs =>
    arg 2
    ext A₁₁
    arg 2
    ext A₁₂
    arg 2
    ext A₂
    rw [← uniform_bdlopTarget_bind A₁₁ m]
  conv_lhs =>
    arg 2
    ext A₁₁
    rw [uniform_bdlopReal_bind A₁₁]
  have huni : PMF.uniformOfFintype (Matrix (Fin n_b) (Fin l) (Fin d → ZMod q)) =
      PMF.uniformOfFintype (Fin n_b → Fin l → Fin d → ZMod q) := rfl
  conv_rhs => rw [huni]
  pmf_swap

/-- **Concrete BDLOP Hiding Advantage Bound from Decision Module-LWE**: for any distinguisher `D`
and message `m`, the hiding advantage under `bdlopSystematicKeyLaw` between `bdlopHidingGame`
and `bdlopUniformGame` is bounded by `ModuleLWE.advantage`. -/
theorem bdlop_hiding_advantage_le_moduleLWE [NeZero q]
    (r₁Law : PMF (Fin n_b → Fin d → ZMod q))
    (r₂Law : PMF (Fin l → Fin d → ZMod q))
    (r₃Law : PMF (Fin k_s → Fin d → ZMod q))
    (m : Fin l → Fin d → ZMod q)
    (D : BDLOPKey d q n_b l (n_b + (l + k_s)) × BDLOPCommitment d q n_b l → ProbComp Bool) :
    Game.advantage (bdlopHidingGame r₁Law r₂Law r₃Law m D) (bdlopUniformGame D) ≤
      ModuleLWE.advantage r₃Law (bdlopCombineError r₁Law r₂Law) (fun A_lwe b_lwe => do
        let A₁₁ ← ProbComp.uniform (Matrix (Fin n_b) (Fin l) (Fin d → ZMod q))
        D (bdlopFromLWESample m A₁₁ A_lwe b_lwe)) := by
  rw [bdlopHidingGame_eq_moduleLWE_realGame, bdlopUniformGame_eq_moduleLWE_randomGame]
  exact le_rfl

end ConcreteHiding

/-! ### Asymptotic Hiding Ensembles and Word-Level PPT Reduction -/

/-- Encoded real BDLOP `(key, commit key r (m κ))` ensemble under `bdlopSystematicKeyLaw`. -/
@[expose] noncomputable def bdlopHidingEnsemble (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ)) (κ : ℕ) : PMF (List Bool) :=
  (bdlopSystematicKeyLaw (n_b κ) (l κ) (k_s κ) (d κ) (q κ)).bind fun key =>
    (r₁Law κ).bind fun r₁ =>
      (r₂Law κ).bind fun r₂ =>
        (r₃Law κ).map fun r₃ =>
          encProd encBits encBits
            (encodeBDLOPKey key,
              encodeBDLOPCom (bdlopCommit key (Fin.append r₁ (Fin.append r₂ r₃)) (m κ)))

/-- Encoded ideal uniform BDLOP `(key, com)` ensemble under `bdlopSystematicKeyLaw`. -/
@[expose] noncomputable def bdlopUniformEnsemble (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) : PMF (List Bool) :=
  (bdlopSystematicKeyLaw (n_b κ) (l κ) (k_s κ) (d κ) (q κ)).bind fun key =>
    (PMF.uniformOfFintype (BDLOPCommitment (d κ) (q κ) (n_b κ) (l κ))).map fun com =>
      encProd encBits encBits (encodeBDLOPKey key, encodeBDLOPCom com)

namespace BDLOP

private def bdlopHidingA12Residues (nb ks dd qq : ℕ)
    (A_top A_bot A₁₁_res : List (List (List ℕ))) : List (List (List ℕ)) :=
  (List.range nb).map fun i => (List.range ks).map fun c =>
    addResidues qq ((A_top.getD i []).getD c [])
      (negacyclicInnerResidues dd qq (A₁₁_res.getD i []) (A_bot.map fun row => row.getD c []))

private noncomputable def bdlopHidingBuildWord
    (nb ll ks dd qq : ℕ) (mRes : List (List ℕ)) (A₁₁_res : List (List (List ℕ)))
    (sw : List Bool) : List Bool :=
  let expand := Classical.choose exists_computableInPolyTime_encodeModuleMatrix
  let p := ModuleLWE.sampleDecoder.decode sw
  let A_res := ModuleLWE.entryResidues (nb + ll) ks dd
    ((Decoder.list (Decoder.list Decoder.nat)).decode p.1)
  let b_res := ModuleLWE.chunkResidues (nb + ll) dd p.2
  let A_top := (List.range nb).map fun i => A_res.getD i []
  let A_bot := (List.range ll).map fun i => A_res.getD (nb + i) []
  let b₁ := (List.range nb).map fun i => b_res.getD i []
  let b₂ := (List.range ll).map fun i => b_res.getD (nb + i) []
  let A₁₂_res := bdlopHidingA12Residues nb ks dd qq A_top A_bot A₁₁_res
  let A₁_right_res := (List.range nb).map fun i => A₁₁_res.getD i [] ++ A₁₂_res.getD i []
  let keyWord := encProd encBits encBits
    (expand ((((nb, nb + (ll + ks)), dd), qq), BDLOP.hermiteResidues nb dd qq A₁_right_res),
     expand ((((ll, nb + (ll + ks)), dd), qq), BDLOP.a2Residues nb ll dd qq A_bot))
  let t₁_res := (List.range nb).map fun i =>
    addResidues qq (b₁.getD i []) (negacyclicInnerResidues dd qq (A₁₁_res.getD i []) b₂)
  let t₂_res := (List.range ll).map fun i =>
    addResidues qq (b₂.getD i []) (mRes.getD i [])
  encProd encBits encBits
    (keyWord, encProd (encList (encList encNat)) (encList (encList encNat)) (t₁_res, t₂_res))

@[fun_prop]
private theorem computableInPolyTime_bdlopHidingA12Residues {α : Type} {encIn : α ↪ List Bool}
    {nb ks dd qq : α → ℕ} {A_top A_bot A₁₁_res : α → List (List (List ℕ))}
    (hnb : ComputableInPolyTime nb encIn encUnary)
    (hks : ComputableInPolyTime ks encIn encUnary)
    (hdd : ComputableInPolyTime dd encIn encUnary)
    (hqq : ComputableInPolyTime qq encIn encNat)
    (h1 : ComputableInPolyTime A_top encIn (encList encPolyVecResidues))
    (h2 : ComputableInPolyTime A_bot encIn (encList encPolyVecResidues))
    (h3 : ComputableInPolyTime A₁₁_res encIn (encList encPolyVecResidues)) :
    ComputableInPolyTime
      (fun x => bdlopHidingA12Residues (nb x) (ks x) (dd x) (qq x) (A_top x) (A_bot x)
        (A₁₁_res x)) encIn (encList encPolyVecResidues) := by
  realize_ppt [bdlopHidingA12Residues]

@[fun_prop]
private theorem computableInPolyTime_bdlopHidingBuildWord {α : Type} {encIn : α ↪ List Bool}
    {nb ll ks dd qq : α → ℕ} {mRes : α → List (List ℕ)} {A₁₁_res : α → List (List (List ℕ))}
    {sw : α → List Bool}
    (hnb : ComputableInPolyTime nb encIn encUnary)
    (hll : ComputableInPolyTime ll encIn encUnary)
    (hks : ComputableInPolyTime ks encIn encUnary)
    (hdd : ComputableInPolyTime dd encIn encUnary)
    (hqq : ComputableInPolyTime qq encIn encNat)
    (hm : ComputableInPolyTime mRes encIn (encList (encList encNat)))
    (h11 : ComputableInPolyTime A₁₁_res encIn (encList (encList (encList encNat))))
    (hsw : ComputableInPolyTime sw encIn encBits) :
    ComputableInPolyTime
      (fun x => bdlopHidingBuildWord (nb x) (ll x) (ks x) (dd x) (qq x) (mRes x)
        (A₁₁_res x) (sw x)) encIn encBits := by
  have _ := (Classical.choose_spec exists_computableInPolyTime_encodeModuleMatrix).1
  have _ := ModuleLWE.sampleDecoder.computableInPolyTime
  have _ := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
  realize_ppt [bdlopHidingBuildWord]

/-- Randomized PPT word processor embedding an encoded Module-LWE sample `sw` into an encoded
systematic BDLOP `(key, com)` sample by sampling `A₁₁` via `sampleModNat`. -/
noncomputable def bdlopHidingWordProc
    (n_b l k_s d q : ℕ → ℕ) (mRes : ℕ → List (List ℕ))
    (κ : ℕ) (sw : List Bool) : ProbComp (List Bool) := do
  let A₁₁_res ← OracleComp.replicate (n_b κ) (OracleComp.replicate (l κ)
    (OracleComp.replicate (d κ) (ProbComp.sampleModNat ((q κ).size + κ) (q κ))))
  return bdlopHidingBuildWord (n_b κ) (l κ) (k_s κ) (d κ) (q κ) (mRes κ) A₁₁_res sw

/-- Uniform strict-PPT witness for `bdlopHidingWordProc`. -/
theorem isPPT_bdlopHidingWordProc (n_b l k_s d q : ℕ → ℕ) (mRes : ℕ → List (List ℕ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mRes encUnary encPolyVecResidues) :
    IsPPT encBits (bdlopHidingWordProc n_b l k_s d q mRes) := by
  have hfst : ComputableInPolyTime (fun x : ℕ × List Bool => x.1)
      (encProd encUnary encBits) encUnary := ComputableInPolyTime.fst encUnary encBits
  have hq' : ComputableInPolyTime (fun x : ℕ × List Bool => q x.1)
      (encProd encUnary encBits) encNat := hq.comp' hfst
  have hsize : ComputableInPolyTime (fun x : ℕ × List Bool => (q x.1).size + x.1)
      (encProd encUnary encBits) encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.binary_size.comp hq') hfst
  have _ : IsPPTOn (encProd encUnary encBits) encNat
      (fun x : ℕ × List Bool => ProbComp.sampleModNat ((q x.1).size + x.1) (q x.1)) :=
    isPPTOn_sampleModNat hsize hq'
  realize_ppt [bdlopHidingWordProc]

end BDLOP

private theorem bdlopHidingBuildWord_eq_A12 {n_b l k_s d q : ℕ} [NeZero q]
    (A₁₁ : Matrix (Fin n_b) (Fin l) (Fin d → ZMod q))
    (A_lwe : Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q)) :
    BDLOP.bdlopHidingA12Residues n_b k_s d q
      (List.ofFn fun i : Fin n_b => polyVecResidues (A_lwe (Fin.castAdd l i)))
      (List.ofFn fun i : Fin l => polyVecResidues (A_lwe (Fin.natAdd n_b i)))
      (List.ofFn fun i => List.ofFn fun j => List.ofFn fun t => (A₁₁ i j t).val) =
      List.ofFn fun i : Fin n_b => polyVecResidues
        (A_lwe (Fin.castAdd l i) + polyMatMul A₁₁ (fun j => A_lwe (Fin.natAdd n_b j)) i) := by
  apply List.ext_getElem (by simp [BDLOP.bdlopHidingA12Residues]) fun i hi _ => ?_
  have hi' : i < n_b := by simpa [BDLOP.bdlopHidingA12Residues] using hi
  apply List.ext_getElem (by simp [BDLOP.bdlopHidingA12Residues, polyVecResidues]) fun c hc _ => ?_
  have hc' : c < k_s := by simpa [BDLOP.bdlopHidingA12Residues] using hc
  simp only [BDLOP.bdlopHidingA12Residues, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getD_ofFn_of_lt _ hi', polyVecResidues, List.getD_ofFn_of_lt _ hc']
  have hcol : (List.ofFn fun i => polyVecResidues (A_lwe (Fin.natAdd n_b i))).map
      (fun row => row.getD c []) =
      polyVecResidues (fun j : Fin l => A_lwe (Fin.natAdd n_b j) ⟨c, hc'⟩) := by
    apply List.ext_getElem (by simp [polyVecResidues]) fun j hj _ => ?_
    simp [polyVecResidues, hc']
  dsimp only [polyVecResidues] at hcol
  rw [hcol]
  change addResidues q (polyResidues (A_lwe (Fin.castAdd l ⟨i, hi'⟩) ⟨c, hc'⟩))
      (negacyclicInnerResidues d q (polyVecResidues (A₁₁ ⟨i, hi'⟩))
        (polyVecResidues fun j => A_lwe (Fin.natAdd n_b j) ⟨c, hc'⟩)) =
    polyResidues (A_lwe (Fin.castAdd l ⟨i, hi'⟩) ⟨c, hc'⟩ +
      ∑ x, negacyclicMul (A₁₁ ⟨i, hi'⟩ x) (A_lwe (Fin.natAdd n_b x) ⟨c, hc'⟩))
  rw [negacyclicInnerResidues_polyVecResidues, addResidues_polyResidues]
  rfl

private theorem list_range_getD_ofFn_castAdd {α : Type*} (n_b l : ℕ) (dflt : α)
    (f : Fin (n_b + l) → α) :
    (List.range n_b).map (fun i => (List.ofFn f).getD i dflt) =
      List.ofFn fun i : Fin n_b => f (Fin.castAdd l i) := by
  rw [List.map_range_eq_ofFn]
  exact congrArg List.ofFn (funext fun i => List.getD_ofFn f (Fin.castAdd l i) dflt)

private theorem list_range_getD_ofFn_natAdd {α : Type*} (n_b l : ℕ) (dflt : α)
    (f : Fin (n_b + l) → α) :
    (List.range l).map (fun i => (List.ofFn f).getD (n_b + i) dflt) =
      List.ofFn fun i : Fin l => f (Fin.natAdd n_b i) := by
  rw [List.map_range_eq_ofFn]
  exact congrArg List.ofFn (funext fun i => List.getD_ofFn f (Fin.natAdd n_b i) dflt)

private theorem bdlopHidingBuildWord_eq_key1 {n_b l k_s d q : ℕ}
    (A₁₁ : Matrix (Fin n_b) (Fin l) (Fin d → ZMod q))
    (A_lwe : Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q)) :
    BDLOP.hermiteResidues n_b d q ((List.range n_b).map fun i =>
      (List.ofFn fun i => List.ofFn fun j => List.ofFn fun t => (A₁₁ i j t).val).getD i [] ++
        (List.ofFn fun i : Fin n_b => polyVecResidues (A_lwe (Fin.castAdd l i) +
          polyMatMul A₁₁ (fun j => A_lwe (Fin.natAdd n_b j)) i)).getD i []) =
      List.ofFn fun i => List.ofFn fun j => List.ofFn fun t =>
        ((bdlopFromLWESample 0 A₁₁ A_lwe 0).1.A₁ i j t).val := by
  have hrows : ((List.range n_b).map fun i =>
      (List.ofFn fun i => List.ofFn fun j => List.ofFn fun t => (A₁₁ i j t).val).getD i [] ++
        (List.ofFn fun i : Fin n_b => polyVecResidues (A_lwe (Fin.castAdd l i) +
          polyMatMul A₁₁ (fun j => A_lwe (Fin.natAdd n_b j)) i)).getD i []) =
      List.ofFn fun i : Fin n_b => List.ofFn fun j : Fin (l + k_s) => List.ofFn fun t =>
        (Fin.append (A₁₁ i) (A_lwe (Fin.castAdd l i) +
          polyMatMul A₁₁ (fun j => A_lwe (Fin.natAdd n_b j)) i) j t).val := by
    apply List.ext_getElem (by simp) fun i hi _ => ?_
    have hi' : i < n_b := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_ofFn_of_lt _ hi', polyVecResidues]
    change _ = List.ofFn (polyResidues ∘ Fin.append _ _)
    rw [← List.map_ofFn, List.ofFn_fin_append, List.map_append, List.map_ofFn, List.map_ofFn]
    rfl
  rw [hrows]
  exact BDLOP.hermiteResidues_eq _

private theorem bdlopHidingBuildWord_eq_targets {n_b l d q : ℕ} [NeZero q]
    (m : Fin l → Fin d → ZMod q)
    (A₁₁ : Matrix (Fin n_b) (Fin l) (Fin d → ZMod q))
    (b_lwe : Fin (n_b + l) → Fin d → ZMod q) :
    ((List.range n_b).map (fun i => addResidues q
        ((List.ofFn fun i => polyResidues (b_lwe (Fin.castAdd l i))).getD i [])
        (negacyclicInnerResidues d q ((List.ofFn fun i => List.ofFn fun j =>
          List.ofFn fun t => (A₁₁ i j t).val).getD i [])
          (List.ofFn fun i => polyResidues (b_lwe (Fin.natAdd n_b i))))) =
      List.ofFn fun i => List.ofFn fun t => ((b_lwe (Fin.castAdd l i) +
        moduleSISMap A₁₁ (fun j => b_lwe (Fin.natAdd n_b j)) i) t).val) ∧
    ((List.range l).map (fun i => addResidues q
        ((List.ofFn fun i => polyResidues (b_lwe (Fin.natAdd n_b i))).getD i [])
        ((polyVecResidues m).getD i [])) =
      List.ofFn fun i => List.ofFn fun t => ((b_lwe (Fin.natAdd n_b i) + m i) t).val) := by
  refine ⟨?_, ?_⟩
  · apply List.ext_getElem (by simp) fun i hi _ => ?_
    have hi' : i < n_b := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_ofFn_of_lt _ hi']
    change addResidues q (polyResidues (b_lwe (Fin.castAdd l ⟨i, hi'⟩)))
        (negacyclicInnerResidues d q (polyVecResidues (A₁₁ ⟨i, hi'⟩))
          (polyVecResidues fun j => b_lwe (Fin.natAdd n_b j))) = _
    rw [negacyclicInnerResidues_polyVecResidues, addResidues_polyResidues]
    rfl
  · apply List.ext_getElem (by simp) fun i hi _ => ?_
    have hi' : i < l := by simpa using hi
    simp only [polyVecResidues, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_ofFn_of_lt _ hi']
    rw [addResidues_polyResidues]
    rfl

private def bdlopMkView (n_b l k_s d q : ℕ) (m : Fin l → Fin d → ZMod q)
    (A₁₁ : Fin n_b → Fin l → Fin d → ZMod q)
    (A_lwe : Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q))
    (b_lwe : Fin (n_b + l) → Fin d → ZMod q) : List Bool :=
  let view := bdlopFromLWESample m A₁₁ A_lwe b_lwe
  encProd encBits encBits (encodeBDLOPKey view.1, encodeBDLOPCom view.2)

private theorem bdlopHidingBuildWord_eq {n_b l k_s d q : ℕ} [NeZero q]
    (m : Fin l → Fin d → ZMod q)
    (A₁₁ : Matrix (Fin n_b) (Fin l) (Fin d → ZMod q))
    (A_lwe : Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q))
    (b_lwe : Fin (n_b + l) → Fin d → ZMod q) :
    BDLOP.bdlopHidingBuildWord n_b l k_s d q (polyVecResidues m)
      (List.ofFn fun i => List.ofFn fun j => List.ofFn fun t => (A₁₁ i j t).val)
      (ModuleLWE.encodeSample (A_lwe, b_lwe)) =
      bdlopMkView n_b l k_s d q m A₁₁ A_lwe b_lwe := by
  unfold BDLOP.bdlopHidingBuildWord bdlopMkView
  -- Step 1: decode the Module-LWE sample `(A_lwe, b_lwe)` into its residue blocks.
  have hdec1 : ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (A_lwe, b_lwe)) =
      (ModuleSIS.encodeMatrix A_lwe,
        List.ofFn fun c : Fin ((n_b + l) * d) => (flattenPolyVec b_lwe c).val) :=
    Decoder.decode_enc _ _
  rw [hdec1]
  dsimp only
  rw [ModuleLWE.entryResidues_encodeMatrix, ModuleLWE.chunkResidues_flattenPolyVec,
    list_range_getD_ofFn_castAdd, list_range_getD_ofFn_natAdd]
  have hb : polyVecResidues b_lwe = List.ofFn fun i => polyResidues (b_lwe i) := rfl
  -- Step 2: rewrite the systematic key blocks and commitment targets to their algebraic forms.
  obtain ⟨ht₁, ht₂⟩ := bdlopHidingBuildWord_eq_targets m A₁₁ b_lwe
  rw [hb, list_range_getD_ofFn_castAdd, list_range_getD_ofFn_natAdd,
    bdlopHidingBuildWord_eq_A12 A₁₁ A_lwe,
    bdlopHidingBuildWord_eq_key1 A₁₁ A_lwe, ht₁, ht₂]
  have ha2 := BDLOP.a2Residues_eq
    (fun i => Fin.append (A₁₁ i)
      (A_lwe (Fin.castAdd l i) + polyMatMul A₁₁ (fun j => A_lwe (Fin.natAdd n_b j)) i))
    (fun i => A_lwe (Fin.natAdd n_b i))
  change encProd encBits encBits
      (encProd encBits encBits
        (Classical.choose exists_computableInPolyTime_encodeModuleMatrix (_, _),
         Classical.choose exists_computableInPolyTime_encodeModuleMatrix
           (_, BDLOP.a2Residues n_b l d q
             (List.ofFn fun i => List.ofFn fun j => List.ofFn fun t =>
               (A_lwe (Fin.natAdd n_b i) j t).val))), _) = _
  rw [ha2]
  have hexpand := (Classical.choose_spec exists_computableInPolyTime_encodeModuleMatrix).2
  have h1 := hexpand n_b (n_b + (l + k_s)) d q (NeZero.pos q)
    (bdlopFromLWESample 0 A₁₁ A_lwe 0).1.A₁
  have h2 := hexpand l (n_b + (l + k_s)) d q (NeZero.pos q)
    (bdlopSystematicKey (fun i => Fin.append (A₁₁ i)
      (A_lwe (Fin.castAdd l i) + polyMatMul A₁₁ (fun j => A_lwe (Fin.natAdd n_b j)) i))
      (fun i => A_lwe (Fin.natAdd n_b i))).A₂
  rw [h1, h2]
  rfl

private theorem eval_bdlopHidingWordProc {n_b l k_s d q : ℕ} [NeZero q] (κ : ℕ)
    (m : Fin l → Fin d → ZMod q)
    (A_lwe : Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q))
    (b_lwe : Fin (n_b + l) → Fin d → ZMod q) :
    ProbComp.eval (BDLOP.bdlopHidingWordProc (fun _ => n_b) (fun _ => l) (fun _ => k_s)
      (fun _ => d) (fun _ => q) (fun _ => polyVecResidues m) κ
      (ModuleLWE.encodeSample (A_lwe, b_lwe))) =
      (PMF.pi fun _ : Fin n_b => PMF.pi fun _ : Fin l => PMF.pi fun _ : Fin d =>
        (ProbComp.eval (ProbComp.sampleModNat (q.size + κ) q)).map (Nat.cast : ℕ → ZMod q)).map
          fun A₁₁ : Fin n_b → Fin l → Fin d → ZMod q =>
            bdlopMkView n_b l k_s d q m A₁₁ A_lwe b_lwe := by
  unfold BDLOP.bdlopHidingWordProc
  rw [ProbComp.eval_bind, eval_sampleModNat_coefficients, PMF.bind_map]
  simp only [ProbComp.eval_pure]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext A₁₁
  exact congrArg PMF.pure (bdlopHidingBuildWord_eq m A₁₁ A_lwe b_lwe)

section AsymptoticHiding

variable (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]

private theorem bdlopHidingEnsemble_eq_cont
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ)) (κ : ℕ) :
    bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m κ =
      (PMF.uniformOfFintype (Fin (n_b κ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))).bind
        fun A₁₁ =>
          (ModuleLWE.sampleLaw (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ))).map fun pair =>
            bdlopMkView (n_b κ) (l κ) (k_s κ) (d κ) (q κ) (m κ) A₁₁ pair.1 pair.2 := by
  unfold bdlopHidingEnsemble bdlopSystematicKeyLaw ModuleLWE.sampleLaw bdlopCombineError
  simp only [pmf_norm, Function.comp_def]
  rw [← uniform_bdlopRightSplit_bind]
  conv_lhs =>
    arg 2
    ext A₁₁
    rw [uniform_bdlopReal_bind A₁₁]
  simp only [bdlopMkView, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def]
  pmf_swap
  refine congrArg PMF.pure (congrArg (encProd encBits encBits) (Prod.ext ?_ ?_))
  · exact congrArg encodeBDLOPKey rfl
  · exact congrArg encodeBDLOPCom (congrArg Prod.snd (bdlopHiding_algebra _ _ (m κ) _ _ _))

private theorem eval_bdlopHidingWordProc_bind_map
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ)) (κ : ℕ)
    (ν : PMF (Matrix (Fin (n_b κ + l κ)) (Fin (k_s κ)) (Fin (d κ) → ZMod (q κ)) ×
      (Fin (n_b κ + l κ) → Fin (d κ) → ZMod (q κ)))) :
    (ν.map ModuleLWE.encodeSample).bind (fun sw =>
      ProbComp.eval (BDLOP.bdlopHidingWordProc n_b l k_s d q
        (fun κ => polyVecResidues (m κ)) κ sw)) =
    (PMF.pi fun _ : Fin (n_b κ) => PMF.pi fun _ : Fin (l κ) => PMF.pi fun _ : Fin (d κ) =>
      (ProbComp.eval (ProbComp.sampleModNat ((q κ).size + κ) (q κ))).map
        (Nat.cast : ℕ → ZMod (q κ))).bind fun A₁₁ =>
      ν.map fun pair => bdlopMkView (n_b κ) (l κ) (k_s κ) (d κ) (q κ) (m κ) A₁₁ pair.1 pair.2 := by
  simp only [PMF.bind_map, Function.comp_def]
  have hev (p : Matrix (Fin (n_b κ + l κ)) (Fin (k_s κ)) (Fin (d κ) → ZMod (q κ)) ×
      (Fin (n_b κ + l κ) → Fin (d κ) → ZMod (q κ))) :
      ProbComp.eval (BDLOP.bdlopHidingWordProc n_b l k_s d q
        (fun κ => polyVecResidues (m κ)) κ (ModuleLWE.encodeSample p)) =
      ProbComp.eval (BDLOP.bdlopHidingWordProc (fun _ => n_b κ) (fun _ => l κ) (fun _ => k_s κ)
        (fun _ => d κ) (fun _ => q κ) (fun _ => polyVecResidues (m κ)) κ
        (ModuleLWE.encodeSample (p.1, p.2))) := rfl
  simp_rw [hev, eval_bdlopHidingWordProc]
  simp only [← PMF.bind_pure_comp, Function.comp_def]
  pmf_swap

/-- Pointwise `CloseTo` bridge between `bdlopHidingEnsemble` and `BDLOP.bdlopHidingWordProc`
applied to `ModuleLWE.realEnsemble` at security parameter `κ`. -/
theorem bdlop_hiding_closeTo_real_at
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ)) (κ : ℕ) :
    CloseTo
      (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m κ)
      ((ModuleLWE.realEnsemble (fun κ => n_b κ + l κ) k_s d q r₃Law
        (fun κ => bdlopCombineError (r₁Law κ) (r₂Law κ)) κ).bind fun sw =>
          ProbComp.eval (BDLOP.bdlopHidingWordProc n_b l k_s d q
            (fun κ => List.ofFn fun j => List.ofFn fun i => (m κ j i).val) κ sw))
      ((((n_b κ * l κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  let cont (A₁₁ : Fin (n_b κ) → Fin (l κ) → Fin (d κ) → ZMod (q κ)) : PMF (List Bool) :=
    (ModuleLWE.sampleLaw (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ))).map fun pair =>
      bdlopMkView (n_b κ) (l κ) (k_s κ) (d κ) (q κ) (m κ) A₁₁ pair.1 pair.2
  have h1 : bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m κ =
      (PMF.uniformOfFintype _).bind cont := bdlopHidingEnsemble_eq_cont _ _ _ _ _ _ _ _ _ _
  have h2 :
      (ModuleLWE.realEnsemble (fun κ => n_b κ + l κ) k_s d q r₃Law
        (fun κ => bdlopCombineError (r₁Law κ) (r₂Law κ)) κ).bind (fun sw =>
          ProbComp.eval (BDLOP.bdlopHidingWordProc n_b l k_s d q
            (fun κ => List.ofFn fun j => List.ofFn fun i => (m κ j i).val) κ sw)) =
      (PMF.pi fun _ : Fin (n_b κ) => PMF.pi fun _ : Fin (l κ) => PMF.pi fun _ : Fin (d κ) =>
        (ProbComp.eval (ProbComp.sampleModNat ((q κ).size + κ) (q κ))).map
          (Nat.cast : ℕ → ZMod (q κ))).bind cont := by
    unfold ModuleLWE.realEnsemble
    exact eval_bdlopHidingWordProc_bind_map n_b l k_s d q m κ _
  rw [h1, h2]
  refine ((closeTo_uniform_pi_sampleModNat_precision (n_b κ) (l κ) (d κ) κ (q κ)).bind_left
    cont).mono (le_of_eq ?_)
  push_cast [ENNReal.coe_div (pow_ne_zero _ two_ne_zero)]
  ring

private theorem bdlop_hiding_closeTo_real
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary) :
    StatisticallyIndistinguishable
      (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m)
      (fun κ => (ModuleLWE.realEnsemble (fun κ => n_b κ + l κ) k_s d q r₃Law
        (fun κ => bdlopCombineError (r₁Law κ) (r₂Law κ)) κ).bind fun sw =>
          ProbComp.eval (BDLOP.bdlopHidingWordProc n_b l k_s d q
            (fun κ => List.ofFn fun j => List.ofFn fun i => (m κ j i).val) κ sw)) := by
  refine ⟨_, (by negligible : Negligible fun κ => ((n_b κ * l κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ),
    fun κ => ?_⟩
  simpa using bdlop_hiding_closeTo_real_at n_b l k_s d q r₁Law r₂Law r₃Law m κ

private theorem bdlopUniformEnsemble_eq_cont (κ : ℕ)
    (m : Fin (l κ) → Fin (d κ) → ZMod (q κ)) :
    bdlopUniformEnsemble n_b l k_s d q κ =
      (PMF.uniformOfFintype (Fin (n_b κ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))).bind
        fun A₁₁ =>
          (PMF.uniformOfFintype (Matrix (Fin (n_b κ + l κ)) (Fin (k_s κ)) (Fin (d κ) → ZMod (q κ)) ×
            (Fin (n_b κ + l κ) → Fin (d κ) → ZMod (q κ)))).map fun pair =>
            bdlopMkView (n_b κ) (l κ) (k_s κ) (d κ) (q κ) m A₁₁ pair.1 pair.2 := by
  unfold bdlopUniformEnsemble bdlopSystematicKeyLaw
  simp only [pmf_norm, Function.comp_def]
  rw [← uniform_bdlopRightSplit_bind]
  conv_lhs =>
    arg 2
    ext A₁₁
    arg 2
    ext A₁₂
    arg 2
    ext A₂
    rw [← PMF.bind_pure_comp, ← uniform_bdlopTarget_bind A₁₁ m]
  conv_lhs =>
    arg 2
    ext A₁₁
    rw [uniform_bdlopReal_bind A₁₁]
  simp only [bdlopMkView, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def,
    ← PMF.uniformOfFintype_prod]
  pmf_swap

/-- Pointwise `CloseTo` bridge between `BDLOP.bdlopHidingWordProc` applied to
`ModuleLWE.uniformEnsemble` and `bdlopUniformEnsemble` at security parameter `κ`. -/
theorem bdlop_hiding_closeTo_uniform_at
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ)) (κ : ℕ) :
    CloseTo
      ((ModuleLWE.uniformEnsemble (fun κ => n_b κ + l κ) k_s d q κ).bind fun sw =>
        ProbComp.eval (BDLOP.bdlopHidingWordProc n_b l k_s d q
          (fun κ => List.ofFn fun j => List.ofFn fun i => (m κ j i).val) κ sw))
      (bdlopUniformEnsemble n_b l k_s d q κ)
      ((((n_b κ * l κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  let cont (A₁₁ : Fin (n_b κ) → Fin (l κ) → Fin (d κ) → ZMod (q κ)) : PMF (List Bool) :=
    (PMF.uniformOfFintype (Matrix (Fin (n_b κ + l κ)) (Fin (k_s κ)) (Fin (d κ) → ZMod (q κ)) ×
      (Fin (n_b κ + l κ) → Fin (d κ) → ZMod (q κ)))).map fun pair =>
      bdlopMkView (n_b κ) (l κ) (k_s κ) (d κ) (q κ) (m κ) A₁₁ pair.1 pair.2
  have h1 :
      (ModuleLWE.uniformEnsemble (fun κ => n_b κ + l κ) k_s d q κ).bind (fun sw =>
        ProbComp.eval (BDLOP.bdlopHidingWordProc n_b l k_s d q
          (fun κ => List.ofFn fun j => List.ofFn fun i => (m κ j i).val) κ sw)) =
      (PMF.pi fun _ : Fin (n_b κ) => PMF.pi fun _ : Fin (l κ) => PMF.pi fun _ : Fin (d κ) =>
        (ProbComp.eval (ProbComp.sampleModNat ((q κ).size + κ) (q κ))).map
          (Nat.cast : ℕ → ZMod (q κ))).bind cont := by
    unfold ModuleLWE.uniformEnsemble
    exact eval_bdlopHidingWordProc_bind_map n_b l k_s d q m κ _
  have h2 : bdlopUniformEnsemble n_b l k_s d q κ = (PMF.uniformOfFintype _).bind cont :=
    bdlopUniformEnsemble_eq_cont n_b l k_s d q κ (m κ)
  rw [h1, h2]
  refine ((closeTo_uniform_pi_sampleModNat_precision (n_b κ) (l κ) (d κ) κ
    (q κ)).symm.bind_left cont).mono (le_of_eq ?_)
  push_cast [ENNReal.coe_div (pow_ne_zero _ two_ne_zero)]
  ring

private theorem bdlop_hiding_closeTo_uniform
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary) :
    StatisticallyIndistinguishable
      (fun κ => (ModuleLWE.uniformEnsemble (fun κ => n_b κ + l κ) k_s d q κ).bind fun sw =>
        ProbComp.eval (BDLOP.bdlopHidingWordProc n_b l k_s d q
          (fun κ => List.ofFn fun j => List.ofFn fun i => (m κ j i).val) κ sw))
      (bdlopUniformEnsemble n_b l k_s d q) := by
  refine ⟨_, (by negligible : Negligible fun κ => ((n_b κ * l κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ),
    fun κ => ?_⟩
  simpa using bdlop_hiding_closeTo_uniform_at n_b l k_s d q m κ

/-- **Asymptotic BDLOP Computational Hiding (Uniform Indistinguishability)**: under
`DecisionModuleLWEWith` on `(n_b + l) × k_s` over `R_q` with secret law `r₃Law` and joint error law
`r₁Law ⊗ r₂Law`, for any poly-time parameter schedules and poly-time message `m`, the real encoded
BDLOP commitment ensemble `bdlopHidingEnsemble` is computationally indistinguishable from the
message-independent uniform ensemble `bdlopUniformEnsemble`. -/
theorem bdlop_hiding_indistinguishable_uniform
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime (fun κ => List.ofFn fun j => List.ofFn fun i => (m κ j i).val)
      encUnary encPolyVecResidues)
    (hMLWE : DecisionModuleLWEWith (fun κ => n_b κ + l κ) k_s d q r₃Law
      (fun κ => bdlopCombineError (r₁Law κ) (r₂Law κ))) :
    ComputationallyIndistinguishable (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m)
      (bdlopUniformEnsemble n_b l k_s d q) := by
  have hproc := BDLOP.isPPT_bdlopHidingWordProc n_b l k_s d q (fun κ => polyVecResidues (m κ))
    hn_b hl hks hd hq hm
  exact ((bdlop_hiding_closeTo_real n_b l k_s d q r₁Law r₂Law r₃Law m hn_b hl
    hd).computationallyIndistinguishable.trans (hMLWE.encoded.bind hproc)).trans
    (bdlop_hiding_closeTo_uniform n_b l k_s d q m hn_b hl hd).computationallyIndistinguishable

/-- **Asymptotic BDLOP Computational Hiding (Pair Indistinguishability)**: under
`DecisionModuleLWEWith`, any two poly-time computable message families `m₀` and `m₁` yield
computationally indistinguishable encoded BDLOP `(key, com)` ensembles. -/
theorem bdlop_hiding_indistinguishable
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => List.ofFn fun j => List.ofFn fun i => (m₀ κ j i).val)
      encUnary encPolyVecResidues)
    (hm₁ : ComputableInPolyTime (fun κ => List.ofFn fun j => List.ofFn fun i => (m₁ κ j i).val)
      encUnary encPolyVecResidues)
    (hMLWE : DecisionModuleLWEWith (fun κ => n_b κ + l κ) k_s d q r₃Law
      (fun κ => bdlopCombineError (r₁Law κ) (r₂Law κ))) :
    ComputationallyIndistinguishable (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₀)
      (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₁) :=
  (bdlop_hiding_indistinguishable_uniform n_b l k_s d q r₁Law r₂Law r₃Law m₀
      hn_b hl hks hd hq hm₀ hMLWE).trans
    (bdlop_hiding_indistinguishable_uniform n_b l k_s d q r₁Law r₂Law r₃Law m₁
      hn_b hl hks hd hq hm₁ hMLWE).symm

end AsymptoticHiding

end Cslib.Crypto
