/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.PairedPorts
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Endpoint
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.EnvironmentCode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPrime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RewardBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.BitString.MajorityVote

/-!
# Deciding randomized logarithmic space by the estimates

The paired-port family of a problem in `BPL` gives a hierarchy, a reward and a start vertex for each
input. Over the environments that retain the primary copy of the start vertex, at least three
quarters of the estimates are within `1 / 32` of the acceptance probability. A Boolean evaluator of
the estimates then decides membership by a strict majority over those environments.

The preprint takes the median of dyadic approximations over retained frames and raw salt strings.
Here the estimator uses three salt-free frames and a fixed error bound from its fourth moment.
The decision criterion directly counts Boolean votes at a fixed gap.

`EvaluatorInLogSpace` states that the threshold is computable in logarithmic space.

## Main definitions

* `PairedTimeLayerFamily.logSize`, `PairedTimeLayerFamily.hierarchyBase`,
  `PairedTimeLayerFamily.fieldReward`, `PairedTimeLayerFamily.startCopy`: the data of an input.
* `PairedTimeLayerFamily.startEstimate`: the estimate at the start vertex.
* `PairedTimeLayerFamily.encQuery`: the encoding of an input and an environment.
* `PairedTimeLayerFamily.EvaluatorInLogSpace`: the estimates are evaluated in logarithmic space.

## Main results

* `PairedTimeLayerFamily.three_quarters_startEstimate`: most estimates are close to the potential.
* `PairedTimeLayerFamily.retainedMajority_iff_of_evaluator`: the majority decides.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 12.2 for conditioning on the retained start and Section 12.3 for thresholding at `1 / 2`
  (preprint, not peer reviewed).
-/

public section

open Matrix Cslib.LogSpaceDerandomization Turing.MultiTapeTM Cslib.Probability Finset
  Cslib.LogSpaceDerandomization.HierarchyParams
  Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

namespace Cslib.Complexity.PairedTimeLayerFamily

open scoped Matrix

private theorem one_sub_submatrix_mulVec {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (e : m ≃ n) (M : Matrix n n ℝ) (v : n → ℝ) :
    (1 - M.submatrix e e) *ᵥ (v ∘ e) = ((1 - M) *ᵥ v) ∘ e := by
  have h : 1 - M.submatrix e e = (1 - M).submatrix e e := by
    rw [← submatrix_one_equiv e]
    rfl
  rw [h, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

variable (F : PairedTimeLayerFamily enc) (HP : FourthRootHierarchyParams 16 1 16 32 8)
  (c : StartParams)

/-- The exponent `L` of a dyadic upper bound on the number of vertices, with slack. -/
@[expose] def logSize (a : α) : ℕ := F.dimExp * (Nat.size (enc a).length + 1) + 3

theorem three_le_logSize (a : α) : 3 ≤ F.logSize a := Nat.le_add_left _ _

theorem dim_le_two_pow (a : α) : F.dim a ≤ 2 ^ F.logSize a := by
  refine (F.dim_le_pow a).trans ?_
  have h : 2 * ((enc a).length + 1) ≤ 2 ^ (Nat.size (enc a).length + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.lt_size_self _)
  calc (2 * ((enc a).length + 1)) ^ F.dimExp
      ≤ (2 ^ (Nat.size (enc a).length + 1)) ^ F.dimExp := Nat.pow_le_pow_left h _
    _ = 2 ^ (F.dimExp * (Nat.size (enc a).length + 1)) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)

/-- `L` is at most a constant times the logarithm of the length of the input. -/
theorem logSize_le : F.logSize ≼ fun a => Nat.log2 (enc a).length := by
  refine .of_le_linear F.dimExp (2 * F.dimExp + 3) fun a => ?_
  have h : Nat.size (enc a).length ≤ Nat.log2 (enc a).length + 1 := by
    rw [← length_encNat_eq_size]
    exact length_encNat_le_log2 le_rfl
  unfold logSize
  nlinarith [Nat.mul_le_mul_left F.dimExp h]

/-- The number of vertices of the first stage. -/
theorem size_zero (a : α) : F.dim a * (HP.m + 1) ^ 0 = F.dim a := by rw [pow_zero, mul_one]

/-- The first stage of the hierarchy of an input. -/
@[expose] noncomputable def hierarchyBase (a : α) : HierarchyBase HP where
  n := F.dim a
  matrix := (F.matrix a).submatrix (Fin.cast (F.size_zero HP a)) (Fin.cast (F.size_zero HP a))
  upper := fun _ _ h => F.isStrictUpperTriangular a h
  nonneg _ _ := F.matrix_nonneg a _ _
  row x := by
    have h := F.matrix_mulVec_one_le a (Fin.cast (F.size_zero HP a) x)
    refine le_of_eq_of_le ?_ h
    exact (finCongr (F.size_zero HP a)).sum_comp
      fun y => F.matrix a (Fin.cast (F.size_zero HP a) x) y * 1

/-- The modulus of an input. -/
@[expose] def modulus (a : α) : ℕ :=
  ComputableInSpaceWithOutput.PrimeSearch.firstPrimeAboveTwoPow (c.field * F.logSize a)

instance (a : α) : Fact (F.modulus c a).Prime :=
  ⟨(ComputableInSpaceWithOutput.PrimeSearch.firstPrimeAboveTwoPow_spec _).1⟩

/-- The reward of an input, on the field. -/
@[expose] noncomputable def fieldReward (P : ℕ) (a : α) (y : ZMod P) : ℝ :=
  ((F.acceptBool a y.val).toNat : ℝ)

/-- The primary copy of the start vertex at the last stage, as a number. -/
@[expose] def startCopy (a : α) : ℕ := F.startNat a * (HP.m + 1) ^ F.logSize a

/-- The environment retains the primary copy of the start vertex. -/
@[expose] def RetainsStart (a : α) (σ : Environment (F.modulus c a) 3) : Prop :=
  (startTask (F.modulus c a) (F.logSize a)).frame.X (copyBase (F.modulus c a) HP) σ
    (F.startCopy HP a : ZMod (F.modulus c a))

/-- The estimate at the primary copy of the start vertex. -/
@[expose] noncomputable def startEstimate (a : α) (σ : Environment (F.modulus c a) 3) : ℝ :=
  (estimates (c.toParams (F.logSize a)) (F.hierarchyBase HP a) (F.fieldReward (F.modulus c a) a)
    (8 * c.budget * F.logSize a)).vec (startTask (F.modulus c a) (F.logSize a)) σ
      (F.startCopy HP a : ZMod (F.modulus c a))

open Cslib.Encoding (encProd) in
/-- Frame the list of binary environment coordinates (`environmentCode`) before the input. -/
@[expose] def encQuery : (Σ a : α, Environment (F.modulus c a) 3) ↪ List Bool where
  toFun q := encProd (encList encNat) enc (environmentCode q.2, q.1)
  inj' := by
    rintro ⟨a, σ⟩ ⟨b, τ⟩ h
    obtain ⟨h₁, rfl⟩ := Prod.mk.inj ((encProd (encList encNat) enc).injective h)
    exact congrArg _ (environmentCode_injective h₁)

/-- `eval` tells the large estimates from the small ones. -/
structure IsEvaluator (eval : (Σ a : α, Environment (F.modulus c a) 3) → Bool) : Prop where
  eval_of_le : ∀ a σ, F.RetainsStart HP c a σ → 5 / 8 ≤ F.startEstimate HP c a σ →
    eval ⟨a, σ⟩ = true
  eval_of_ge : ∀ a σ, F.RetainsStart HP c a σ → F.startEstimate HP c a σ ≤ 3 / 8 →
    eval ⟨a, σ⟩ = false

/-- The evaluator hypothesis for the native decision step tracked by issue #9624.
On environments retaining the start, a log-space Boolean evaluator returns true for estimates
at least `5 / 8` and false for estimates at most `3 / 8`. -/
@[expose] def EvaluatorInLogSpace : Prop :=
  ∃ eval : (Σ a : α, Environment (F.modulus c a) 3) → Bool,
    ComputableInLogSpace eval (F.encQuery c) encBool ∧ F.IsEvaluator HP c eval

variable {F HP c}

theorem modulus_le (a : α) : F.modulus c a ≤ 2 ^ (c.field * F.logSize a + 1) :=
  (ComputableInSpaceWithOutput.PrimeSearch.firstPrimeAboveTwoPow_spec _).2.2

theorem lt_modulus (a : α) : 2 ^ (c.field * F.logSize a) < F.modulus c a :=
  (ComputableInSpaceWithOutput.PrimeSearch.firstPrimeAboveTwoPow_spec _).2.1

open Classical in
/-- **Most estimates are close to the potential** of the start vertex. -/
theorem three_quarters_startEstimate (hv : c.Valid HP) (a : α) :
    F.startCopy HP a < F.modulus c a ∧
    (univ.filter fun σ => F.RetainsStart HP c a σ).Nonempty ∧
    (#{σ ∈ univ.filter fun σ => F.RetainsStart HP c a σ | 1 / 32 <
      |F.potential a (F.start a) - F.startEstimate HP c a σ|} : ℝ) ≤
        1 / 4 * #(univ.filter fun σ => F.RetainsStart HP c a σ) := by
  let B := F.hierarchyBase HP a
  let P := F.modulus c a
  let L := F.logSize a
  have hs := F.size_zero HP a
  obtain ⟨h0, hL, h⟩ := hv L P B (F.three_le_logSize a) (F.dim_le_two_pow a) (lt_modulus a)
    (modulus_le a)
  let cst : Fin (B.size 0) → Fin (F.dim a) := Fin.cast hs
  let x : Fin (B.size 0) := Fin.cast hs.symm (F.start a)
  have hlin : (1 - B.matrix) *ᵥ (F.potential a ∘ cst) = F.reward a ∘ cst :=
    (one_sub_submatrix_mulVec (finCongr hs) (F.matrix a) (F.potential a)).trans
      (congrArg (· ∘ finCongr hs) (F.one_sub_mulVec_potential a))
  have he0 (y : Fin (F.dim a)) : 0 ≤ F.reward a y := by
    rcases F.reward_eq_zero_or_one a y with h | h <;> simp [h]
  have hpot := F.potential_mem_Icc a
  have hx : (primary B x L).val = F.startCopy HP a := by
    rw [primary_val]
    change (F.start a).val * _ = _
    rw [F.val_start]
    rfl
  have hz : B.embed P L hL (primary B x L) = (F.startCopy HP a : ZMod P) :=
    congrArg (Nat.cast : ℕ → ZMod P) hx
  have hrew : Function.extend (B.embed P 0 h0) (F.reward a ∘ cst) 0 = F.fieldReward P a := by
    funext y
    by_cases hy : ∃ v, B.embed P 0 h0 v = y
    · obtain ⟨v, rfl⟩ := hy
      rw [(B.embed P 0 h0).injective.extend_apply, fieldReward, HierarchyBase.embed_val]
      exact F.reward_eq_acceptBool a (cst v)
    · rw [Function.extend_apply' _ _ _ hy, fieldReward, F.acceptBool_eq_false_of_ge a ?_]
      · simp
      · rw [HierarchyBase.exists_embed_iff, not_lt] at hy
        exact hs.symm.le.trans hy
  have key := h (F.potential a ∘ cst) (F.reward a ∘ cst) hlin (fun y => hpot.1 _)
    (fun y => hpot.2 _) (fun y => he0 (cst y)) x
  refine ⟨hx ▸ (primary B x L).isLt.trans_le hL, ?_⟩
  simp only [hz, hrew] at key
  exact key

open Classical in
/-- Given a Boolean estimate evaluator, membership is equivalent to a strict majority of
true votes over the environments retaining the start, for the `1 / 3` and `2 / 3` gap. -/
theorem retainedMajority_iff_of_evaluator (hv : c.Valid HP)
    {eval : (Σ a : α, Environment (F.modulus c a) 3) → Bool}
    (he : F.IsEvaluator HP c eval)
    (hA : ∀ a, (a ∈ A → 2 / 3 ≤ F.potential a (F.start a)) ∧
      (a ∉ A → F.potential a (F.start a) ≤ 1 / 3)) (a : α) :
    a ∈ A ↔ #(univ.filter fun σ => F.RetainsStart HP c a σ) <
      2 * #(univ.filter fun σ => F.RetainsStart HP c a σ ∧ eval ⟨a, σ⟩ = true) := by
  obtain ⟨-, hne, hbad⟩ := three_quarters_startEstimate (F := F) hv a
  let R := univ.filter fun σ => F.RetainsStart HP c a σ
  let bad := R.filter fun σ => 1 / 32 < |F.potential a (F.start a) - F.startEstimate HP c a σ|
  let vote (σ : Environment (F.modulus c a) 3) := eval ⟨a, σ⟩
  have hR : 0 < #R := hne.card_pos
  have hquarter : 4 * #bad ≤ #R := by
    have hr : (#bad : ℝ) ≤ 1 / 4 * #R := hbad
    exact_mod_cast (show (4 : ℝ) * #bad ≤ #R by linarith)
  have hmajor : Cslib.BitString.strictMajorityOn R vote = decide (a ∈ A) := by
    refine Cslib.BitString.strictMajorityOn_eq_of_forall_notMem (F := bad) ?_ (by omega)
    intro σ hσ hσbad
    have hr : F.RetainsStart HP c a σ := (mem_filter.1 hσ).2
    have hg : |F.potential a (F.start a) - F.startEstimate HP c a σ| ≤ 1 / 32 :=
      le_of_not_gt fun h => hσbad (mem_filter.2 ⟨hσ, h⟩)
    obtain ⟨hl, hu⟩ := abs_le.1 hg
    by_cases ha : a ∈ A
    · have hgap := (hA a).1 ha
      simpa only [vote, decide_eq_true ha] using he.eval_of_le a σ hr (by linarith)
    · have hgap := (hA a).2 ha
      simpa only [vote, decide_eq_false ha] using he.eval_of_ge a σ hr (by linarith)
  have hT : (univ.filter fun σ => F.RetainsStart HP c a σ ∧ eval ⟨a, σ⟩ = true) =
      R.filter fun σ => vote σ = true := (filter_filter _ _ _).symm
  have hiff : Cslib.BitString.strictMajorityOn R vote = true ↔
      #R < 2 * #(R.filter fun σ => vote σ = true) := by
    simp only [Cslib.BitString.strictMajorityOn, decide_eq_true_eq]
    omega
  rw [hT, ← hiff, hmajor, decide_eq_true_eq]

end Cslib.Complexity.PairedTimeLayerFamily
