/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.NearStar
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Atom
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierRecovery
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierThreshold
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierDilate
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.Softplus
import Mathlib.LinearAlgebra.Vandermonde
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierRank
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierSubmodFamily

/-!
# The near-star estimate for a supplier value

**[OpenAI2026HamiltonianPermanent, Theorem 8.1]**, for additive supplier values, given facts
about the exterior value that the paper establishes in Sections 8 and 10: the single-column law,
the centering estimate (10.3) at the dyadic thresholds, and the asymptotics of Section 10.1
(`Cslib.SubspaceExpr.AdditiveSupplierValue.exists_vandermonde_deficit_le`). With `N = 2b` columns at
sites `y_i` with biases `|θ_i| ≤ M`, a Vandermonde matrix with distinct parameters has star
deficit `Σ_i A(1, θ_i) - λ(C; y, θ) ≤ 2 M (3 + (L + 2) (√(5N) + ε N)² / (2N)) + (N + b) e^{-M}`;
with `ε = O(1/q)` and `L ≈ log₂ N` this is the paper's `O(M (1 + N/q²) log N)`.

The proof assembles the recovery formula (10.1)
(`Cslib.SubspaceExpr.SupplierValue.tendsto_recovery_of_tendsto_rootVal`), the integral of the
logistic tail (`Real.tendsto_intervalIntegral_sigmoid_sub`) and the random-insertion step
(`Cslib.SubspaceExpr.exists_vandermonde_rankLoss_le_of_tails`) in the dimension calculus of the
supplier value. There the column rank of the label atoms is the threshold rank of the columns
(`Cslib.SubspaceExpr.AdditiveSupplierValue.dim_addImg_atom`), an atom has the rank of its label
in a line (`Cslib.SubspaceExpr.AdditiveSupplierValue.dim_atom`), as does every nonzero column
(`Cslib.SubspaceExpr.AdditiveSupplierValue.rank_single`), and diminishing increments bound the
rank gained by raising all biases by the single-column gains
(`Cslib.SubspaceExpr.AdditiveSupplierValue.rank_sub_le_sum_single`), so the rank loss is antitone
in the threshold.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Theorem 8.1 and
  Section 10][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Set Filter Topology Module MeasureTheory
open scoped BigOperators

namespace Cslib.SubspaceExpr

variable {K : Type} [Field K]

namespace AdditiveSupplierValue

open SupplierValue

variable {Y : Type} [TopologicalSpace Y] {C : SiteCone Y} (V : AdditiveSupplierValue K C)

/-- **The column rank of atoms is the threshold rank of the columns.** -/
theorem dim_addImg_atom {b N : ℕ} (lab : Fin N → Y × ℝ) (c : Fin N → Fin b → K) :
    V.toDimCalculus.dim (PPExpr.addImg (PPExpr.zero (Fin b)) (fun i => PPExpr.atom (lab i)) c) =
      V.rank (colSub (Matrix.of fun r i => c i r)) lab := by
  change V.toThresholdRank.dim _ = _
  rw [ThresholdRank.dim_addImg_atom]
  rfl

theorem span_singleton_one_eq_top : (K ∙ fun _ : Unit => (1 : K)) = ⊤ := by
  refine eq_top_iff.mpr fun w _ => ?_
  rw [Submodule.mem_span_singleton]
  exact ⟨w (), funext fun u => by cases u; simp⟩

/-- **The dimension of an atom is the rank of the label in a line** `E = K`. -/
theorem dim_atom (j : Y × ℝ) :
    V.toDimCalculus.dim (PPExpr.atom j) =
      V.rank (fun _ : Unit => (⊤ : Submodule K (Unit → K))) (fun _ => j) := by
  change V.toThresholdRank.dim (PPExpr.atom j) = _
  rw [V.toThresholdRank.dim_of_isEmpty_constraints]
  change V.rank (colSub (1 : Matrix Unit Unit K)) (fun s => labOf C (some j)) = _
  congr 1
  funext u
  rw [colSub, ← span_singleton_one_eq_top]
  congr 1

variable {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- **A nonzero column has the rank of its label in a line.** -/
theorem rank_single {v : E} (hv : v ≠ 0) (j : Y × ℝ) :
    V.rank (fun _ : Unit => K ∙ v) (fun _ => j) =
      V.rank (fun _ : Unit => (⊤ : Submodule K (Unit → K))) (fun _ => j) := by
  rw [V.rank_restrict _ _ (K ∙ v) fun _ => le_rfl]
  simp only [Submodule.comap_subtype_self]
  have h1 : finrank K (K ∙ v) = finrank K (Unit → K) := by
    rw [finrank_span_singleton hv, Module.finrank_fintype_fun_eq_card, Fintype.card_unit]
  set φ := LinearEquiv.ofFinrankEq (K ∙ v) (Unit → K) h1
  rw [← V.rank_map (fun _ : Unit => (⊤ : Submodule K (K ∙ v))) (fun _ => j) φ]
  congr 1
  funext u
  simp [Submodule.map_top, LinearEquiv.range]

/-- **Raising the biases gains at most the sum of the single-supplier gains**, by diminishing
increments. -/
theorem rank_sub_le_sum_single {N : ℕ} (A : Fin N → Submodule K E) (lab lab' : Fin N → Y × ℝ)
    (h : ∀ i, (lab' i).1 = (lab i).1 ∧ (lab' i).2 ≤ (lab i).2) :
    V.rank A lab - V.rank A lab' ≤ ∑ i, (V.rank (fun _ : Unit => A i) (fun _ => lab i) -
      V.rank (fun _ : Unit => A i) (fun _ => lab' i)) := by
  classical
  -- the list `L' ∪ L` has the rank of `L`
  have hLL : V.rank (Sum.elim A A) (Sum.elim lab' lab) = V.rank A lab := by
    rw [← V.rank_add_lower A lab' lab h]
    exact V.rank_congr _ _ _ _ fun ℓ => by simp only [labSum_sumElim, sup_comm]
  -- telescoping over the suppliers of `L`
  have key : ∀ F : Finset (Fin N),
      V.rank (Sum.elim A fun i => if i ∈ F then A i else ⊥) (Sum.elim lab' lab) - V.rank A lab' ≤
        ∑ i ∈ F, (V.rank (Sum.elim A fun _ : Unit => A i) (Sum.elim lab' fun _ => lab i) -
          V.rank A lab') := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      have : V.rank (Sum.elim A fun i => if i ∈ (∅ : Finset (Fin N)) then A i else ⊥)
          (Sum.elim lab' lab) = V.rank A lab' := V.rank_congr _ _ _ _ fun ℓ => by
        rw [labSum_sumElim]
        have : labSum (fun i => if i ∈ (∅ : Finset (Fin N)) then A i else ⊥) lab ℓ = ⊥ := by
          simp [labSum]
        rw [this, sup_bot_eq]
      rw [this, sub_self, Finset.sum_empty]
    | insert j F hj ih =>
      have hstep := V.rank_submod A lab' (Sum.elim A fun i => if i ∈ F then A i else ⊥)
        (Sum.elim lab' lab) (fun ℓ => by rw [labSum_sumElim]; exact le_sup_left)
        (fun _ : Unit => A j) (fun _ => lab j)
      have hcongr : V.rank (Sum.elim A fun i => if i ∈ insert j F then A i else ⊥)
          (Sum.elim lab' lab) = V.rank (Sum.elim (Sum.elim A fun i => if i ∈ F then A i else ⊥)
            fun _ : Unit => A j) (Sum.elim (Sum.elim lab' lab) fun _ => lab j) :=
        V.rank_congr _ _ _ _ fun ℓ => by
          simp only [labSum_sumElim]
          rw [labSum_update_insert, sup_assoc]
      rw [Finset.sum_insert hj, hcongr]
      linarith
  have hsingle : ∀ i, V.rank (Sum.elim A fun _ : Unit => A i) (Sum.elim lab' fun _ => lab i) -
      V.rank A lab' ≤ V.rank (fun _ : Unit => A i) (fun _ => lab i) -
        V.rank (fun _ : Unit => A i) (fun _ => lab' i) := fun i => by
    have h1 := V.rank_submod (fun _ : Unit => A i) (fun _ => lab' i) A lab'
      (fun ℓ => iSup₂_le fun _ hs => hs ▸ le_labSum A lab' i) (fun _ : Unit => A i)
      (fun _ => lab i)
    have h2 : V.rank (Sum.elim (fun _ : Unit => A i) fun _ : Unit => A i)
        (Sum.elim (fun _ => lab' i) fun _ => lab i) =
          V.rank (fun _ : Unit => A i) (fun _ => lab i) := by
      rw [← V.rank_add_lower (fun _ : Unit => A i) (fun _ => lab' i) (fun _ => lab i)
        fun _ => h i]
      exact V.rank_congr _ _ _ _ fun ℓ => by simp only [labSum_sumElim, sup_comm]
    rw [h2] at h1
    exact h1
  have hfull := key Finset.univ
  have huniv : (fun i => if i ∈ (Finset.univ : Finset (Fin N)) then A i else ⊥) = A := by
    funext i; simp
  rw [huniv, hLL] at hfull
  exact hfull.trans (Finset.sum_le_sum fun i _ => hsingle i)

/-- The `b × N` Vandermonde matrix with columns `v(t_i) = (1, t_i, …, t_i^{b-1})`. -/
@[expose] def vandMat {N : ℕ} (b : ℕ) (t : Fin N → K) : Matrix (Fin b) (Fin N) K :=
  Matrix.of fun r i => powVec b (t i) r

/-- Any rectangular Vandermonde matrix with distinct parameters and at least as many
columns as rows has columns spanning the full coordinate space. -/
theorem iSup_colSub_vandMat {N b : ℕ} (t : Fin N → K) (ht : Function.Injective t) (hb : b ≤ N) :
    ⨆ i, colSub (vandMat b t) i = ⊤ := by
  let e := Fin.castLEEmb hb
  let M := (Matrix.vandermonde fun i : Fin b => t (e i)).transpose
  have hd : M.det ≠ 0 := by
    dsimp only [M]
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (ht.comp e.injective)
  have htop := (Matrix.linearIndependent_cols_of_det_ne_zero hd).span_eq_top_of_card_eq_finrank'
    (by simp)
  rw [Submodule.span_range_eq_iSup] at htop
  apply eq_top_iff.mpr
  rw [← htop]
  exact iSup_le fun i => le_iSup_of_le (e i) le_rfl

theorem dim_top : V.toDimCalculus.dim (PPExpr.top : PPExpr K (Y × ℝ) Unit) = 1 := by
  change V.toThresholdRank.dim PPExpr.top = _
  rw [V.toThresholdRank.dim_of_isEmpty_constraints]
  change V.rank (colSub (1 : Matrix Unit Unit K)) (fun _ => labOf C none) = _
  have hc : colSub (1 : Matrix Unit Unit K) = fun _ => ⊤ := by
    funext u
    rw [colSub, ← span_singleton_one_eq_top]
    congr 1
  rw [hc, show (fun _ : Unit => labOf C none) = fun _ => (C.tip, 1) from rfl,
    V.rank_tip _ zero_lt_one, iSup_const, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_unit]
  simp

variable {N b : ℕ} (y : Fin N → Y) (θ : Fin N → ℝ)

/-- The atoms of the columns at threshold `s`: the label `(y_i, θ_i - s)`. -/
@[expose] def colAtom (i : Fin N) (s : ℝ) : PPExpr K (Y × ℝ) Unit := PPExpr.atom (y i, θ i - s)

theorem vandRank_colAtom (t : Fin N → K) (s : ℝ) :
    vandRank V.toDimCalculus b (colAtom (K := K) y θ) t s =
      V.rank (colSub (vandMat b t)) (lower (fun i => (y i, θ i)) s) :=
  V.dim_addImg_atom (fun i => (y i, θ i - s)) fun i => powVec b (t i)

theorem dim_colAtom (hb : 0 < b) (t : Fin N → K) (i : Fin N) (s : ℝ) :
    V.toDimCalculus.dim (colAtom (K := K) y θ i s) =
      V.rank (fun _ : Unit => colSub (vandMat b t) i)
        (fun _ => lower (fun i => (y i, θ i)) s i) := by
  rw [colAtom, dim_atom, colSub, V.rank_single]
  · rfl
  · intro h
    have := congrFun h ⟨0, hb⟩
    simp [vandMat, powVec] at this

/-- The rank loss and the missing dimension of the columns are antitone in `|s|`. -/
theorem antitoneOn_colAtom (hb : 0 < b) (t : Fin N → K) :
    AntitoneOn (fun s => ∑ i, V.toDimCalculus.dim (colAtom (K := K) y θ i s) -
        vandRank V.toDimCalculus b (colAtom y θ) t s) (Ici 0) ∧
      AntitoneOn (fun u => (b : ℝ) - vandRank V.toDimCalculus b (colAtom (K := K) y θ) t (-u))
        (Ici 0) := by
  refine ⟨fun x _ x' _ hxx' => ?_, fun x _ x' _ hxx' => ?_⟩
  · simp only [vandRank_colAtom, V.dim_colAtom y θ hb t]
    have := V.rank_sub_le_sum_single (colSub (vandMat b t)) (lower (fun i => (y i, θ i)) x)
      (lower (fun i => (y i, θ i)) x') fun i => ⟨rfl, by simp only [lower]; linarith⟩
    rw [Finset.sum_sub_distrib] at this
    linarith
  · simp only [vandRank_colAtom]
    apply sub_le_sub_left
    apply V.rank_mono_bias
    exact fun i => ⟨rfl, by simp only [lower]; linarith⟩

/-- **The near-star estimate** [OpenAI2026HamiltonianPermanent, Theorem 8.1], for a supplier value,
relative to the facts about the exterior value established in its Sections 8 and 10: the threshold
rank of a single column in a line is the logistic tail (`hline`), the centered indicators of the
column atoms are centered against the flag completion up to `ε` at the dyadic thresholds
(`hcenter`, Equation (10.3)), and the rooted values of the Vandermonde columns have the asymptotics
of Section 10.1 (`hrecov`). With biases `|θ_i| ≤ M`, some Vandermonde matrix with pairwise distinct
parameters has star deficit `Σ_i A(1, θ_i) - λ(C; y, θ)` at most
`2 M (3 + (L + 2) (√(5N) + ε N)² / (2N)) + (N + b) e^{-M}`, `N = 2b`. -/
theorem exists_vandermonde_deficit_le [Infinite K] (hNb : N = 2 * b) (hb : 0 < b) {M ε : ℝ}
    (hM : 0 < M) {L : ℕ} (hNL : (N : ℝ) ≤ 2 ^ L) (hθ : ∀ i, |θ i| ≤ M)
    (hline : ∀ i s, V.rank (fun _ : Unit => (⊤ : Submodule K (Unit → K)))
      (fun _ => (y i, θ i - s)) = Real.sigmoid (θ i - s))
    (hcenter : ∀ j : ℕ, 1 ≤ j → j ≤ L → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ Q : FlagCompletion V.toDimCalculus,
        𝔼 i, (FlagCompletion.insertionSpace V.toDimCalculus).pair Q
          (Flag.centeredInd (fun i => colAtom y θ i (σ * (M / 2 ^ j))) V.toDimCalculus
            (1 / 2 - σ / 2 ^ (j + 1)) i ()) ≤
          ε * dist Q (FlagCompletion.insertionSpace V.toDimCalculus).base)
    (hrecov : ∀ t : Fin N → K, Function.Injective t →
      Tendsto (fun s => V.rootVal (colSub (vandMat b t)) (fun i => (y i, θ i)) s -
        s * finrank K (Fin b → K)) atTop (𝓝 0) ∧
      Tendsto (V.rootVal (colSub (vandMat b t)) (fun i => (y i, θ i))) atBot
        (𝓝 (V.val (colSub (vandMat b t)) fun i => (y i, θ i)))) :
    ∃ t : Fin N → K, Function.Injective t ∧
      ∑ i, Real.softplus (θ i) - V.val (colSub (vandMat b t)) (fun i => (y i, θ i)) ≤
        2 * (M * (1 + 2 * 1 + (L + 2) * ((√(5 * (N : ℝ)) + ε * N) ^ 2 / (2 * (N : ℝ))))) +
          (N + b) * Real.exp (-M) := by
  have hdimH : ∀ i s, V.toDimCalculus.dim (colAtom (K := K) y θ i s) = Real.sigmoid (θ i - s) :=
    fun i s => by rw [colAtom, dim_atom, hline]
  obtain ⟨t, ht, hbound⟩ := exists_vandermonde_rankLoss_le_of_tails V.toDimCalculus V.dim_top hNb
    hb hM.le hNL (colAtom y θ) (fun t => V.antitoneOn_colAtom y θ hb t) hcenter
    (fun i s hs => by
      rw [hdimH]
      refine (Real.sigmoid_le_exp _).trans (Real.exp_le_exp.mpr ?_)
      linarith [(abs_le.mp (hθ i)).2])
    (fun i s hs => by
      rw [hdimH]
      refine (Real.one_sub_sigmoid_le_exp_neg _).trans (Real.exp_le_exp.mpr ?_)
      linarith [(abs_le.mp (hθ i)).1])
  refine ⟨t, ht, ?_⟩
  obtain ⟨hhi, hlo⟩ := hrecov t ht
  have hrec := V.tendsto_recovery_of_tendsto_rootVal
    (colSub (vandMat b t)) (fun i => (y i, θ i)) hhi hlo
  have hbud : Tendsto (fun T => ∑ i, ∫ s in (0 : ℝ)..T, Real.sigmoid (θ i - s)) atTop
      (𝓝 (∑ i, Real.softplus (θ i))) :=
    tendsto_finsetSum _ fun i _ => Real.tendsto_intervalIntegral_sigmoid_sub (θ i)
  rw [Module.finrank_fin_fun] at hrec
  have hranti : Antitone fun s => V.rank (colSub (vandMat b t)) (lower (fun i => (y i, θ i)) s) :=
    fun s s' hss' => V.rank_mono_bias (colSub (vandMat b t)) _ _
      fun i => ⟨rfl, by simp only [lower]; linarith⟩
  refine le_of_tendsto (hbud.sub hrec) ?_
  filter_upwards [eventually_ge_atTop (2 * M)] with T hT
  have h := hbound T hT
  simp only [hdimH, V.vandRank_colAtom] at h
  have hsumint : IntervalIntegrable (fun s => ∑ i, Real.sigmoid (θ i - s)) volume 0 T := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_comp_neg (f := fun s => (b : ℝ) -
      V.rank (colSub (vandMat b t)) (lower (fun i => (y i, θ i)) s)), neg_zero,
    intervalIntegral.integral_sub hsumint hranti.intervalIntegrable,
    intervalIntegral.integral_finsetSum
      (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)] at h
  linarith only [h]

end AdditiveSupplierValue

end Cslib.SubspaceExpr
