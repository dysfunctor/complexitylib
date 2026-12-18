/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.PietrzakVDF
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.ToReal

/-!
# Concrete Security for Pietrzak's Halving VDF

This module lifts the algebraic halving-fork theorems of
`CslibFrontier.Crypto.Protocols.PietrzakVDF` into concrete `Game.succProbability` bounds and
asymptotic `Cslib.Crypto.Game.Indistinguishable` soundness guarantees over arbitrary group
families `G : ℕ → Type`:

1. **Interactive `k`-round halving protocol (`VdfProver`, `vdfSoundnessGame`):** models adaptive
   probabilistic provers interacting over `k n` halving rounds with `Fin (M n)` challenges.
2. **Low-order-free soundness (`succProbability_vdfSoundnessGame_le_of_noSmallOrder`,
   `vdfProtocol_indistinguishable_of_noLowOrder`):** proves that when `G n` has no nontrivial
   element of order `< M n`, any cheating `k n`-round prover succeeds with probability at most
   `k n / M n`, yielding unconditional asymptotic soundness whenever `k n / M n` is negligible
   (the concrete low-order hardness experiment, single-pass fork extraction, and word-level
   `IsPPT` certification over concrete group encodings are deferred to `#5293`).
3. **Order-`2` non-vacuity refutations (`vdfOrderTwoProver`, `succProbability_vdfOrderTwoProver_ge`,
   `not_vdfProtocol_indistinguishable_orderTwo`):** exhibits an explicit `1 / 2` order-`2` attack
   for arbitrary even challenge spaces `M n` whenever `G n` has an element `ω n` of exact order
   `2` (`ω n ≠ 1`, `ω n ^ 2 = 1`), where every odd challenge `r : Fin (M n)` verifies even when
   `1 / M n` is negligible (e.g. `M n = 2 ^ (n + 1)`).

## Main definitions

* `Cslib.Crypto.Protocols.PietrzakVDF.VdfProver`: adaptive stateful `k`-round halving prover.
* `Cslib.Crypto.Protocols.PietrzakVDF.vdfSoundnessGame`: interactive `k`-round cheating-prover
  soundness experiment.
* `Cslib.Crypto.Protocols.PietrzakVDF.NoSmallOrder`: group-wide small-order-free predicate
  (equivalently, every non-identity element satisfies `BatchVerify.NoSmallOrder M`).

## Main results

* `Cslib.Crypto.Protocols.PietrzakVDF.succProbability_vdfSoundnessGame_le_of_noSmallOrder`:
  `k n / M n` soundness bound in groups without `< M n`-order elements.
* `Cslib.Crypto.Protocols.PietrzakVDF.vdfProtocol_indistinguishable_of_noLowOrder`: unconditional
  asymptotic soundness in groups without `< M n`-order elements.
* `Cslib.Crypto.Protocols.PietrzakVDF.succProbability_vdfOrderTwoProver_ge`,
  `Cslib.Crypto.Protocols.PietrzakVDF.not_vdfProtocol_indistinguishable_orderTwo`: explicit
  `1 / 2` order-`2` concrete and asymptotic refutations for arbitrary even challenge spaces `M n`.
-/

public section

namespace Cslib.Crypto.Protocols.PietrzakVDF

open Cslib.Crypto Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

section Games

/-- Adaptive probabilistic prover for the `k`-round Pietrzak halving protocol over group family
`G : ℕ → Type`. At round `m` (counting down remaining rounds), `step n m s` proposes a midpoint
`μ` and state continuation `next : ℕ → State n` receiving the verifier's integer challenge. -/
structure VdfProver (G : ℕ → Type) (k : ℕ → ℕ) where
  /-- Prover state type indexed by security parameter `n`. -/
  State : ℕ → Type
  /-- Samples initial state and claimed VDF instance `(x, y)`. -/
  init : (n : ℕ) → PMF (State n × VdfInstance (G n))
  /-- Emits round midpoint `μ` and challenge-indexed state transition. -/
  step : (n : ℕ) → ℕ → State n → PMF (G n × (ℕ → State n))

/-- Predicate asserting that `inst` claims `y = x ^ (2 ^ (2 ^ rem))` honestly. -/
@[expose] def isHonestInstance {G : Type*} [CommGroup G] (rem : ℕ) (inst : VdfInstance G) :
    Prop :=
  inst.y = eval inst.x (2 ^ rem)

open Classical in
/-- Recursive execution of `rem` remaining halving rounds with challenge space `Fin M`. -/
@[expose] noncomputable def runVdfRounds {G S : Type} [CommGroup G] (M : ℕ) [NeZero M]
    (step : ℕ → S → PMF (G × (ℕ → S))) : ℕ → S → VdfInstance G → PMF Bool
  | 0, _, inst => PMF.pure (decide (inst.y = inst.x ^ 2))
  | m + 1, s, inst => do
    let ⟨μ, next⟩ ← step (m + 1) s
    let r ← PMF.uniformOfFintype (Fin M)
    runVdfRounds M step m (next r.val) (foldInstance inst μ r.val)

open Classical in
/-- Interactive `k n`-round Pietrzak VDF soundness experiment: the prover wins iff it starts with a
false instance (`¬ isHonestInstance (k n) inst`) and convinces the verifier in `runVdfRounds`. -/
@[expose] noncomputable def vdfSoundnessGame (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (k M : ℕ → ℕ) [∀ n, NeZero (M n)] (prover : VdfProver G k) (n : ℕ) : Game := do
  let ⟨s, inst⟩ ← prover.init n
  let ok ← runVdfRounds (M n) (prover.step n) (k n) s inst
  return ok && decide (¬ isHonestInstance (k n) inst)

/-- Group `G` has no nontrivial element of positive order strictly less than `M` (equivalently,
every `u ≠ 1` satisfies `Cslib.Crypto.Protocols.BatchVerify.NoSmallOrder M u`). -/
@[expose] def NoSmallOrder (G : Type*) [CommGroup G] (M : ℕ) : Prop :=
  ∀ u : G, ∀ e : ℕ, 0 < e → e < M → u ^ e = 1 → u = 1

end Games

section LowOrderFreeSoundness

open Classical in
private noncomputable def honestFoldSet {G : Type} [CommGroup G] (M m : ℕ)
    (inst : VdfInstance G) (μ : G) : Finset (Fin M) :=
  Finset.univ.filter fun r : Fin M => isHonestInstance m (foldInstance inst μ r.val)

private theorem mem_honestFoldSet {G : Type} [CommGroup G] {M m : ℕ}
    {inst : VdfInstance G} {μ : G} {r : Fin M} :
    r ∈ honestFoldSet M m inst μ ↔ isHonestInstance m (foldInstance inst μ r.val) := by
  classical
  simp [honestFoldSet]

private theorem honestFoldSet_card_le_one_of_noSmallOrder {G : Type} [CommGroup G] {M m : ℕ}
    (inst : VdfInstance G) (μ : G) (hNo : NoSmallOrder G M)
    (hDis : ¬ isHonestInstance (m + 1) inst) :
    (honestFoldSet M m inst μ).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => ?_
  by_contra hne
  have h₁ : isHonestInstance m (foldInstance inst μ r₁.val) := mem_honestFoldSet.mp hr₁
  have h₂ : isHonestInstance m (foldInstance inst μ r₂.val) := mem_honestFoldSet.mp hr₂
  have hfork : inst.y ≠ eval inst.x (2 * 2 ^ m) := by
    simpa [isHonestInstance, pow_succ, mul_comm 2 (2 ^ m)] using hDis
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h12 | h21
  · obtain ⟨_, hu1, hpow⟩ := halving_lowOrder_of_fork inst (2 ^ m) hfork h12 h₁ h₂
    exact hu1 (hNo _ (r₂.val - r₁.val) (by omega) (by omega) hpow)
  · obtain ⟨_, hu1, hpow⟩ := halving_lowOrder_of_fork inst (2 ^ m) hfork h21 h₂ h₁
    exact hu1 (hNo _ (r₁.val - r₂.val) (by omega) (by omega) hpow)

open Classical in
private theorem runVdfRounds_succProbability_le_of_noSmallOrder {G S : Type} [CommGroup G]
    (M : ℕ) [NeZero M] (step : ℕ → S → PMF (G × (ℕ → S))) (hNo : NoSmallOrder G M) :
    ∀ (rem : ℕ) (s : S) (inst : VdfInstance G), ¬ isHonestInstance rem inst →
      (runVdfRounds M step rem s inst true).toReal ≤ (rem : ℝ) / (M : ℝ)
  | 0, _, inst, hDis => by
    simp only [runVdfRounds, PMF.pure_apply, isHonestInstance, eval, pow_zero, pow_one] at hDis ⊢
    simp [hDis]
  | m + 1, s, inst, hDis => by
    have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
    simp only [runVdfRounds, monad_bind_eq_bind]
    rw [bind_apply_toReal_tsum]
    refine tsum_toReal_mul_le_of_support (step (m + 1) s)
      (summable_toReal_mul_of_abs_le _ _ (C := 1) fun _ _ =>
        (abs_of_nonneg ENNReal.toReal_nonneg).trans_le (toReal_apply_le_one _ _))
      fun p _ => ?_
    rw [toReal_uniformOfFintype_bind_apply, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    have hpt : ∀ r : Fin M,
        (runVdfRounds M step m (p.2 r.val) (foldInstance inst p.1 r.val) true).toReal ≤
          (if r ∈ honestFoldSet M m inst p.1 then (1 : ℝ) else 0) + (m : ℝ) / M := by
      intro r
      split_ifs with hr
      · exact (toReal_apply_le_one _ _).trans (le_add_of_nonneg_right (by positivity))
      · simpa only [zero_add] using
          runVdfRounds_succProbability_le_of_noSmallOrder M step hNo m _ _
            (mt mem_honestFoldSet.mpr hr)
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => hpt r) hMp.le).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hMp.ne']
    have hnum : ((honestFoldSet M m inst p.1).card : ℝ) + m ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_le_add_right
        (honestFoldSet_card_le_one_of_noSmallOrder inst p.1 hNo hDis) m).trans_eq (Nat.add_comm 1 m)
    exact div_le_div_of_nonneg_right hnum hMp.le

/-- **Low-order-free soundness:** when `G n` has no nontrivial `< M n`-order elements, every
adaptive `k n`-round prover cheating on `vdfSoundnessGame` succeeds with probability at most
`k n / M n`. -/
theorem succProbability_vdfSoundnessGame_le_of_noSmallOrder (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (k M : ℕ → ℕ) [∀ n, NeZero (M n)] (prover : VdfProver G k) (n : ℕ)
    (hNo : NoSmallOrder (G n) (M n)) :
    Game.succProbability (vdfSoundnessGame G k M prover n) ≤
      (k n : ℝ≥0) / (M n : ℝ≥0) := by
  classical
  refine NNReal.coe_le_coe.mp ?_
  rw [Game.coe_succProbability, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  simp only [vdfSoundnessGame, monad_bind_eq_bind, monad_pure_eq_pure]
  rw [bind_apply_toReal_tsum]
  refine tsum_toReal_mul_le_of_support (prover.init n)
    (summable_toReal_mul_of_abs_le _ _ (C := 1) fun _ _ =>
      (abs_of_nonneg ENNReal.toReal_nonneg).trans_le (toReal_apply_le_one _ _))
    fun x _ => ?_
  rw [bind_apply_toReal, Fintype.sum_bool]
  by_cases hH : isHonestInstance (k n) x.2
  · simp only [hH, not_true_eq_false, decide_false, Bool.and_false, PMF.pure_apply_of_ne false true
      (by decide), ENNReal.toReal_zero, mul_zero, add_zero]
    positivity
  · simp only [hH, not_false_eq_true, decide_true, Bool.and_true, PMF.pure_apply_self,
      PMF.pure_apply_of_ne false true (by decide), ENNReal.toReal_one, ENNReal.toReal_zero,
      mul_one, mul_zero, add_zero]
    exact runVdfRounds_succProbability_le_of_noSmallOrder (M n) (prover.step n) hNo (k n)
      x.1 x.2 hH

end LowOrderFreeSoundness

section AsymptoticAndNonVacuity

/-- **Unconditional low-order-free asymptotic soundness:** whenever `G n` has no nontrivial
element of positive order `< M n` and `k n / M n` is negligible, `vdfSoundnessGame` is
asymptotically indistinguishable from `PMF.pure false` against arbitrary provers. -/
theorem vdfProtocol_indistinguishable_of_noLowOrder (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (k M : ℕ → ℕ) [∀ n, NeZero (M n)] (hNo : ∀ n, NoSmallOrder (G n) (M n))
    (hNegl : Negligible (fun n => (k n : ℝ≥0) / (M n : ℝ≥0))) :
    Game.Indistinguishable (vdfSoundnessGame G k M) (fun _ _ => PMF.pure false)
      (fun _ => True) := by
  intro prover _
  exact negligible_of_le hNegl fun n => by
    simpa only [Game.advantage_pure_false] using
      succProbability_vdfSoundnessGame_le_of_noSmallOrder G k M prover n (hNo n)

/-- Deterministic `1`-round prover attacking `vdfSoundnessGame` with probability `1 / 2` for any
even challenge space `M n` using an element `ω : G n` of exact order `2` (`ω ≠ 1`, `ω ^ 2 = 1`)
and false claim `inst = ⟨1, ω⟩`. -/
@[expose] noncomputable def vdfOrderTwoProver (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (ω : ∀ n, G n) : VdfProver G (fun _ => 1) where
  State := fun _ => Unit
  init := fun n => PMF.pure ((), ⟨1, ω n⟩)
  step := fun n _ _ => PMF.pure (ω n, fun (_ : ℕ) => ())

/-- **Concrete `1 / 2` order-`2` attack for any even challenge space `M n`:** whenever `ω n` has
exact order `2` (`ω n ≠ 1`, `ω n ^ 2 = 1`), every odd challenge `r : Fin (M n)` passes the final
check `(ω n) ^ (r.val + 1) = (ω n) ^ 2`, giving success probability at least `1 / 2` even when
`1 / M n` is negligible. -/
theorem succProbability_vdfOrderTwoProver_ge (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (M : ℕ → ℕ) [∀ n, NeZero (M n)] (ω : ∀ n, G n) (n : ℕ)
    (hEven : Even (M n)) (hNe : ω n ≠ 1) (hSq : ω n ^ 2 = 1) :
    (1 : ℝ≥0) / 2 ≤ Game.succProbability (vdfSoundnessGame G (fun _ => 1) M
      (vdfOrderTwoProver G ω) n) := by
  classical
  refine NNReal.coe_le_coe.mp ?_
  rw [Game.coe_succProbability]
  push_cast
  have hdis : ¬ isHonestInstance 1 (⟨1, ω n⟩ : VdfInstance (G n)) := by
    simp [isHonestInstance, eval, hNe]
  have hgame : vdfSoundnessGame G (fun _ => 1) M (vdfOrderTwoProver G ω) n =
      (PMF.uniformOfFintype (Fin (M n))).bind fun r =>
        PMF.pure (decide ((foldInstance (⟨1, ω n⟩ : VdfInstance (G n)) (ω n) r.val).y =
          (foldInstance (⟨1, ω n⟩ : VdfInstance (G n)) (ω n) r.val).x ^ 2)) := by
    simp only [vdfSoundnessGame, vdfOrderTwoProver, runVdfRounds, monad_bind_eq_bind,
      monad_pure_eq_pure, PMF.pure_bind, PMF.bind_bind, hdis, not_false_eq_true, decide_true,
      Bool.and_true]
  rw [hgame, toReal_uniformOfFintype_bind_apply, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  rcases hEven with ⟨t, ht⟩
  have hMp : (0 : ℝ) < M n := Nat.cast_pos.mpr (NeZero.pos (M n))
  let f : Fin t → Fin (M n) := fun i => ⟨2 * i.val + 1, by omega⟩
  have hfinj : Function.Injective f := fun i j hij =>
    Fin.ext (by have := congrArg Fin.val hij; dsimp only [f] at this; omega)
  let odds : Finset (Fin (M n)) := Finset.univ.image f
  have hcard : (odds.card : ℝ) = t := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hsum : (t : ℝ) ≤ ∑ r : Fin (M n),
      (PMF.pure (decide ((foldInstance (⟨1, ω n⟩ : VdfInstance (G n)) (ω n) r.val).y =
        (foldInstance (⟨1, ω n⟩ : VdfInstance (G n)) (ω n) r.val).x ^ 2)) true).toReal := by
    calc (t : ℝ) = ∑ _r ∈ odds, (1 : ℝ) := by simp [hcard]
      _ ≤ ∑ r ∈ odds, (PMF.pure (decide ((foldInstance (⟨1, ω n⟩ : VdfInstance (G n)) (ω n)
            r.val).y = (foldInstance (⟨1, ω n⟩ : VdfInstance (G n)) (ω n) r.val).x ^ 2))
            true).toReal := by
          refine Finset.sum_le_sum fun r hr => ?_
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
          have hok : (foldInstance (⟨1, ω n⟩ : VdfInstance (G n)) (ω n) (f i).val).y =
              (foldInstance (⟨1, ω n⟩ : VdfInstance (G n)) (ω n) (f i).val).x ^ 2 := by
            simp only [f, foldInstance, one_pow, one_mul, ← pow_succ,
              show 2 * i.val + 1 + 1 = 2 * (i.val + 1) by omega, pow_mul, hSq, one_pow]
          simp [hok]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => ENNReal.toReal_nonneg
  have ht0 : t ≠ 0 := by have := NeZero.ne (M n); omega
  have hhalf : (1 : ℝ) / 2 = (t : ℝ) / (M n : ℝ) := by
    rw [ht]; push_cast; field_simp [show (t : ℝ) ≠ 0 by exact_mod_cast ht0]
    ring
  rw [hhalf]
  exact div_le_div_of_nonneg_right hsum hMp.le

/-- **Asymptotic order-`2` non-vacuity refutation:** for any even challenge space schedule `M n`
(including exponentially large `M n = 2 ^ (n + 1)`), any group family possessing an element `ω n`
of exact order `2` fails asymptotic soundness with constant probability at least `1 / 2`. -/
theorem not_vdfProtocol_indistinguishable_orderTwo (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (M : ℕ → ℕ) [∀ n, NeZero (M n)] (hEven : ∀ n, Even (M n))
    (ω : ∀ n, G n) (hNe : ∀ n, ω n ≠ 1) (hSq : ∀ n, ω n ^ 2 = 1) :
    ¬ Game.Indistinguishable (vdfSoundnessGame G (fun _ => 1) M)
        (fun _ _ => PMF.pure false) (fun _ => True) := by
  intro h
  have hneg := h (vdfOrderTwoProver G ω) trivial
  have hpos : (1 : ℝ≥0) / 2 ≠ 0 := by norm_num
  exact not_negligible_const hpos (negligible_of_le hneg fun n => by
    simpa only [Game.advantage_pure_false] using
      succProbability_vdfOrderTwoProver_ge G M ω n (hEven n) (hNe n) (hSq n))

end AsymptoticAndNonVacuity

end Cslib.Crypto.Protocols.PietrzakVDF
