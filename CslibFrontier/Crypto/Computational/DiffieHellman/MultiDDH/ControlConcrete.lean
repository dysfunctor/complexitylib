/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-control concrete security and sharpness witnesses for Multi-DDH (I)

Provides resource-indexed finite-control concrete security bounds (`Game.IndistinguishableWithin`)
and a matching zero-block refutation witness for two-parameter $(n, m)$ Multi-DDH (I) over
`PrimeOrderGroupFamily` (`CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH`, `#4088`,
`#5285`, `#11120`):

* **Finite-control Multi-DDH (`WithinMultiDDHControl`, `multiDDH_of_controlWithin`,
  `exists_withinControlProfile_multiDDHToDDHDistinguisher`, `multiDDHControlWithin_of_ddh`)**:
  tracks finite work-tape counts, control-state cardinalities, and step schedules (`ControlProfile`)
  for `MultiDDHDistinguisher`s, transfers any concrete `WithinDDHControl` bound to
  `WithinMultiDDHControl` via `ControlTime.exists_withinControlProfile_samplePrepare` with fixed
  reduction overheads independent of `setup`, `ε`, `n`, `B`, and the distinguisher, and recovers
  uniform strict-PPT `PrimeOrderGroupFamily.MultiDDH`.
* **Sharpness and refutation witnesses (`multiDDHZeroBlockDistinguisher`)**: detects
  `(u = 0, w = 0)` on the first secret block, achieving exact advantage
  `(F.order (d n) : ℝ≥0)⁻¹ - ((F.order (d n) : ℝ≥0) ^ 2)⁻¹` for deterministic group schedules when
  `1 ≤ secretCount n` and `1 ≤ pairCount n`, refuting tighter `WithinMultiDDHControl` bounds
  from an explicit hoisted polynomial `ControlProfile` and refuting asymptotic `MultiDDH` whenever
  bounded-order conditions hold frequently.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.WithinMultiDDHControl`: finite-control `ControlProfile`
  admissibility predicate on `MultiDDHDistinguisher`s.
* `Cslib.Crypto.PrimeOrderGroupFamily.multiDDHZeroBlockDistinguisher`: zero-block sharpness and
  refutation distinguisher for `MultiDDH`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.multiDDH_of_controlWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinControlProfile_multiDDHToDDHDistinguisher`,
  `Cslib.Crypto.PrimeOrderGroupFamily.multiDDHControlWithin_of_ddh`: finite-control Multi-DDH (I)
  transfer from `DDH` and asymptotic recovery.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_multiDDHGame_zeroBlock`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_multiDDHControlWithin_zeroBlock`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_multiDDH_of_order_le`: exact zero-block advantage,
  hoisted-profile `WithinMultiDDHControl` refutation, and asymptotic frequently-bounded-order
  refutation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.11 (Exercise 10.11, p. 426).
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.ControlTime Game Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Finite-control Multi-DDH bounds -/

section MultiDDHControl

/-- A `MultiDDHDistinguisher` over `F` runs within finite-control profile `B` on
`F.encMultiDDHInput` (ignoring the security-parameter index passed to `WithinControlProfile`). -/
abbrev WithinMultiDDHControl (F : PrimeOrderGroupFamily) (n : ℕ) (B : ControlProfile)
    (distinguisher : F.MultiDDHDistinguisher) : Prop :=
  WithinControlProfile F.encMultiDDHInput encBool n B fun x =>
    distinguisher x.secParam x.groupParameters x.blocks

/-- Recover asymptotic `PrimeOrderGroupFamily.MultiDDH` from finite-control concrete
`WithinMultiDDHControl` bounds that are negligible for every polynomially bounded step profile. -/
theorem multiDDH_of_controlWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {secretCount pairCount : ℕ → ℕ} {ε : ℕ → ControlProfile → ℝ≥0}
    (hMDDH : Game.IndistinguishableWithin (F.multiDDHRealGame setup secretCount pairCount)
      (F.multiDDHRandomGame setup secretCount pairCount) (WithinMultiDDHControl F) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    F.MultiDDH setup secretCount pairCount := by
  intro distinguisher hD
  rw [MultiDDHDistinguisher.isPPT_iff] at hD
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg B hB) fun n => hMDDH n B distinguisher (hw n)

/-- Adversary-independent finite-control lift for `F.multiDDHToDDHDistinguisher`:
fixed `samplePrepareControlProfile` overheads `(kGlue, sGlue, c, d)` depending only on
`(F, secretCount, pairCount)` lift every `WithinMultiDDHControl` distinguisher to
`WithinDDHControl F`. -/
theorem exists_withinControlProfile_multiDDHToDDHDistinguisher (F : PrimeOrderGroupFamily)
    {secretCount pairCount : ℕ → ℕ}
    (hsecret : ComputableInPolyTime secretCount encUnary encUnary)
    (hpair : ComputableInPolyTime pairCount encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (distinguisher : F.MultiDDHDistinguisher),
        WithinMultiDDHControl F n B distinguisher →
        WithinDDHControl F n (samplePrepareControlProfile kGlue sGlue c d B)
          (F.multiDDHToDDHDistinguisher secretCount pairCount distinguisher) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ :=
    exists_withinControlProfile_samplePrepare (F.isPPTOn_sampleMultiDDHInput hsecret hpair)
      (ComputableInPolyTime.snd F.encDDHInput F.encMultiDDHInput)
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B distinguisher hD => ?_⟩
  exact (hwrap n B _ hD).congr fun x => by
    simp only [multiDDHToDDHDistinguisher, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]

/-- **Finite-control concrete Multi-DDH (I) transfer from `WithinDDHControl`**: an original `#4088`
finite-control concrete transfer over the registered `DDH.multiDDH` asymptotic reduction after
[BonehShoup2023], Exercise 10.11, p. 426. Compared with the textbook exercise, this formalization
allows arbitrary setup distributions `setup`, permits zero `secretCount`/`pairCount` schedules (`0`
advantage), adds fair-coin `sampleExp` sampling loss
`(2 * secretCount n * (1 + 2 * pairCount n) : ℝ≥0) / 2 ^ n`, and hoists fixed reduction overheads
`(kGlue, sGlue, c, d)` outside `setup` and `ε`. -/
theorem multiDDHControlWithin_of_ddh (F : PrimeOrderGroupFamily)
    {secretCount pairCount : ℕ → ℕ}
    (hsecret : ComputableInPolyTime secretCount encUnary encUnary)
    (hpair : ComputableInPolyTime pairCount encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {setup : ℕ → PMF F.Desc} {ε : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
          (WithinDDHControl F) ε →
        Game.IndistinguishableWithin (F.multiDDHRealGame setup secretCount pairCount)
          (F.multiDDHRandomGame setup secretCount pairCount) (WithinMultiDDHControl F)
          fun n B =>
            ε n (samplePrepareControlProfile kGlue sGlue c d B) +
              (∑' desc, setup n desc * (F.order desc : ℝ≥0∞)⁻¹).toNNReal +
              (2 * secretCount n * (1 + 2 * pairCount n) : ℝ≥0) / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, htime⟩ :=
    F.exists_withinControlProfile_multiDDHToDDHDistinguisher hsecret hpair
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun {setup ε} hDDH n B distinguisher hD => ?_⟩
  refine (F.advantage_multiDDHGame_le setup secretCount pairCount distinguisher n).trans ?_
  exact add_le_add
    (add_le_add (hDDH n _ _ (htime n B distinguisher hD)) le_rfl) le_rfl

end MultiDDHControl

/-! ### Zero-block sharpness and refutation witnesses -/

section Refutations

/-- Multi-DDH (I) distinguisher checking whether the first secret block `(u, (v, w) :: _)` has
`u = 0` and `w = 0`. In `multiDDHRealGame`, `w = (α₀ * β₀) • g` vanishes whenever `u = 0`,
whereas in `multiDDHRandomGame`, `w` vanishes independently with probability `(F.order d)⁻¹`. -/
@[expose] def multiDDHZeroBlockDistinguisher (F : PrimeOrderGroupFamily) :
    F.MultiDDHDistinguisher :=
  fun _ _ blocks =>
    pure <| !blocks.isEmpty && !(blocks.headD (0, [])).2.isEmpty &&
      decide ((blocks.headD (0, [])).1 = 0) &&
      decide (((blocks.headD (0, [])).2.headD (0, 0)).2 = 0)

/-- `multiDDHZeroBlockDistinguisher F` is uniform strict PPT. -/
theorem isPPT_multiDDHZeroBlockDistinguisher (F : PrimeOrderGroupFamily) :
    F.multiDDHZeroBlockDistinguisher.IsPPT := by
  rw [MultiDDHDistinguisher.isPPT_iff]
  let encRaw := encProd encUnary (encProd F.encDesc
    (encList (encProd encBits (encList (encProd encBits encBits)))))
  let toRaw : F.MultiDDHInput →
      ℕ × F.Desc × List (List Bool × List (List Bool × List Bool)) :=
    fun x => (x.secParam, x.groupParameters, x.blocks.map fun b =>
      (F.encode x.groupParameters b.1,
        b.2.map fun p => (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)))
  have htoRaw : ComputableInPolyTime toRaw F.encMultiDDHInput encRaw :=
    ComputableInPolyTime.of_eq fun x => by
      simp [toRaw, encRaw, F.encMultiDDHInput_apply, encProd_apply, F.encList_encMultiDDHBlock]
  let rawCheck : ℕ × F.Desc × List (List Bool × List (List Bool × List Bool)) → Bool :=
    fun r =>
      let z := F.encode r.2.1 0
      let b0 := r.2.2.headD ([], [])
      !r.2.2.isEmpty && !b0.2.isEmpty &&
        decide (b0.1 = z) && decide ((b0.2.headD ([], [])).2 = z)
  have hraw : ComputableInPolyTime rawCheck encRaw encBool := by
    polytime
  have hprog : ComputableInPolyTime (fun x => rawCheck (toRaw x)) F.encMultiDDHInput encBool :=
    hraw.comp htoRaw
  refine hprog.isPPTOn.congr fun x => congrArg PMF.pure ?_
  rcases x with ⟨n, d, blocks⟩
  rcases blocks with _ | ⟨⟨u, pairs⟩, tl⟩
  · dsimp only [multiDDHZeroBlockDistinguisher, rawCheck, toRaw]
    simp
  · rcases pairs with _ | ⟨⟨v, w⟩, ptl⟩
    · simp [rawCheck, toRaw]
    · simp [rawCheck, toRaw, (F.encode_injective d).eq_iff]

private theorem bind_iid_multiDDHZeroBlock (F : PrimeOrderGroupFamily) (d : F.Desc)
    (n u : ℕ) (blockLaw : PMF (F.Carrier d × List (F.Carrier d × F.Carrier d))) :
    (PMF.iid blockLaw (u + 1)).bind
        (fun blocks => ProbComp.eval (F.multiDDHZeroBlockDistinguisher n d (List.ofFn blocks))) =
      blockLaw.bind fun blk =>
        PMF.pure (!blk.2.isEmpty && decide (blk.1 = 0) &&
          decide ((blk.2.headD (0, 0)).2 = 0)) := by
  have hfirst := Probability.PMF.iid_map_eval blockLaw (0 : Fin (u + 1))
  conv_rhs => rw [← hfirst]
  rw [PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun blocks _ => ?_
  simp [multiDDHZeroBlockDistinguisher, List.ofFn_succ, ProbComp.eval_pure]

private theorem prob_multiDDHRealGame_zeroBlock (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {secretCount pairCount : ℕ → ℕ} {n : ℕ}
    (hs : 1 ≤ secretCount n) (hp : 1 ≤ pairCount n) :
    F.multiDDHRealGame (PMF.pure ∘ d) secretCount pairCount F.multiDDHZeroBlockDistinguisher n =
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).map (fun α => decide (α = 0)) := by
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : secretCount n ≠ 0)
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : pairCount n ≠ 0)
  unfold multiDDHRealGame
  rw [hu, hq]
  simp only [Function.comp_apply, PMF.monad_bind_eq_bind, PMF.pure_bind]
  rw [F.bind_iid_multiDDHZeroBlock (d n) n u]
  simp only [multiDDHRealBlockLaw, multiDDHRealTupleLaw, PMF.monad_bind_eq_bind, pmf_norm,
    Function.comp_def, List.ofFn_succ]
  rw [PMF.map]
  refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
  by_cases hα : α = 0
  · simp [hα, PMF.bind_const]
  · simp [hα, smul_eq_zero_iff_left (F.generator_ne_zero (d n)), PMF.bind_const]

private theorem prob_multiDDHRandomGame_zeroBlock (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {secretCount pairCount : ℕ → ℕ} {n : ℕ}
    (hs : 1 ≤ secretCount n) (hp : 1 ≤ pairCount n) :
    F.multiDDHRandomGame (PMF.pure ∘ d) secretCount pairCount F.multiDDHZeroBlockDistinguisher n =
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun γ =>
          PMF.pure (decide (α = 0) && decide (γ = 0)) := by
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : secretCount n ≠ 0)
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : pairCount n ≠ 0)
  unfold multiDDHRandomGame
  rw [hu, hq]
  simp only [Function.comp_apply, PMF.monad_bind_eq_bind, PMF.pure_bind]
  rw [F.bind_iid_multiDDHZeroBlock (d n) n u]
  simp only [multiDDHRandomBlockLaw, multiDDHRandomTupleLaw, PMF.monad_bind_eq_bind, pmf_norm,
    Function.comp_def, List.ofFn_succ]
  refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
  have hg₀ :
      (PMF.uniformOfFintype (Fin (q + 1) → ZMod (F.order (d n)) × ZMod (F.order (d n)))).map
          (fun f => (f 0).2) =
        PMF.uniformOfFintype (ZMod (F.order (d n))) := by
    have h1 := Probability.PMF.uniformOfFintype_pi_map_eval
      (π := fun _ : Fin (q + 1) => ZMod (F.order (d n)) × ZMod (F.order (d n))) 0
    have h2 : (fun f : Fin (q + 1) → ZMod (F.order (d n)) × ZMod (F.order (d n)) => (f 0).2) =
        Prod.snd ∘ fun f => f 0 := rfl
    rw [h2, ← PMF.map_comp, h1, Probability.PMF.uniformOfFintype_prod_map_snd]
  conv_rhs => rw [← hg₀, PMF.bind_map]
  simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.headD_cons,
    smul_eq_zero_iff_left (F.generator_ne_zero (d n))]
  rfl

/-- For any deterministic group schedule `d` with `1 ≤ secretCount n` and `1 ≤ pairCount n`,
`multiDDHZeroBlockDistinguisher F` achieves exact advantage
`(F.order (d n) : ℝ≥0)⁻¹ - ((F.order (d n) : ℝ≥0) ^ 2)⁻¹` in `MultiDDH`. -/
theorem advantage_multiDDHGame_zeroBlock (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {secretCount pairCount : ℕ → ℕ} {n : ℕ}
    (hs : 1 ≤ secretCount n) (hp : 1 ≤ pairCount n) :
    Game.advantage
        (F.multiDDHRealGame (PMF.pure ∘ d) secretCount pairCount
          F.multiDDHZeroBlockDistinguisher n)
        (F.multiDDHRandomGame (PMF.pure ∘ d) secretCount pairCount
          F.multiDDHZeroBlockDistinguisher n) =
      (F.order (d n) : ℝ≥0)⁻¹ - ((F.order (d n) : ℝ≥0) ^ 2)⁻¹ := by
  rw [F.prob_multiDDHRealGame_zeroBlock d hs hp, F.prob_multiDDHRandomGame_zeroBlock d hs hp]
  have hp1 : (((PMF.uniformOfFintype (ZMod (F.order (d n)))).map
      (fun α => decide (α = 0))) true).toNNReal = (F.order (d n) : ℝ≥0)⁻¹ := by
    rw [Probability.PMF.map_decide_eq_apply_true]
    simp [PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toNNReal_inv]
  have hp2 : (((PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun γ =>
        PMF.pure (decide (α = 0) && decide (γ = 0))) true).toNNReal =
      ((F.order (d n) : ℝ≥0) ^ 2)⁻¹ := by
    rw [Probability.PMF.bind_bind_pure_decide_eq_and_decide_eq_apply_true]
    simp [PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toNNReal_mul, ENNReal.toNNReal_inv,
      sq]
  have hle : ((F.order (d n) : ℝ≥0) ^ 2)⁻¹ ≤ (F.order (d n) : ℝ≥0)⁻¹ := by
    have hge1 : (1 : ℝ≥0) ≤ F.order (d n) := by
      exact_mod_cast (F.prime_order (d n)).one_lt.le
    exact inv_anti₀ (Nat.cast_pos.mpr (F.prime_order (d n)).pos)
      (by simpa [sq] using mul_le_mul_of_nonneg_left hge1 zero_le)
  rw [← NNReal.coe_inj, Game.coe_advantage, Game.succProbability, Game.succProbability, hp1, hp2,
    NNReal.coe_sub hle, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))]

/-- Hoisted finite-control `WithinMultiDDHControl` refutation: there exists one polynomially
bounded `ControlProfile` `B` covering `F.multiDDHZeroBlockDistinguisher` at every security
parameter `m`, refuting any `Game.IndistinguishableWithin` bound strictly below
`(F.order (d n) : ℝ≥0)⁻¹ - ((F.order (d n) : ℝ≥0) ^ 2)⁻¹` whenever `1 ≤ secretCount n` and
`1 ≤ pairCount n`. -/
theorem not_multiDDHControlWithin_zeroBlock (F : PrimeOrderGroupFamily) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinMultiDDHControl F m B F.multiDDHZeroBlockDistinguisher) ∧
      ∀ (d : ℕ → F.Desc) {secretCount pairCount : ℕ → ℕ} {ε : ℕ → ControlProfile → ℝ≥0}
        (n : ℕ), 1 ≤ secretCount n → 1 ≤ pairCount n →
        ε n B < (F.order (d n) : ℝ≥0)⁻¹ - ((F.order (d n) : ℝ≥0) ^ 2)⁻¹ →
        ¬ Game.IndistinguishableWithin (F.multiDDHRealGame (PMF.pure ∘ d) secretCount pairCount)
            (F.multiDDHRandomGame (PMF.pure ∘ d) secretCount pairCount)
            (WithinMultiDDHControl F) ε := by
  have hppt := F.isPPT_multiDDHZeroBlockDistinguisher
  rw [MultiDDHDistinguisher.isPPT_iff] at hppt
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hppt
  exact ⟨B, hB, hw, fun d secretCount pairCount ε n hs hp hlt =>
    Game.IndistinguishableWithin.not_of_lt n B F.multiDDHZeroBlockDistinguisher (hw n)
      (hlt.trans_eq (F.advantage_multiDDHGame_zeroBlock d hs hp).symm)⟩

/-- Group schedules whose order and non-zero block/pair counts are frequently bounded
(`∃ᶠ n in Filter.atTop, F.order (d n) ≤ M ∧ 1 ≤ secretCount n ∧ 1 ≤ pairCount n`) cannot
satisfy `F.MultiDDH`. -/
theorem not_multiDDH_of_order_le (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    {secretCount pairCount : ℕ → ℕ} {M : ℕ}
    (hfreq : ∃ᶠ n in Filter.atTop,
      F.order (d n) ≤ M ∧ 1 ≤ secretCount n ∧ 1 ≤ pairCount n) :
    ¬ F.MultiDDH (PMF.pure ∘ d) secretCount pairCount := by
  intro hMDDH
  obtain ⟨n₀, hn₀⟩ := hfreq.exists
  have hMpos : 0 < M := lt_of_lt_of_le (F.prime_order (d n₀)).pos hn₀.1
  let δ : ℝ≥0 := (1 : ℝ≥0) / (2 * (M : ℝ≥0))
  have hδne : δ ≠ 0 := by positivity
  refine not_negligible_of_frequently_ge hδne (hfreq.mono fun n hn => ?_)
    (hMDDH F.multiDDHZeroBlockDistinguisher F.isPPT_multiDDHZeroBlockDistinguisher)
  rw [F.advantage_multiDDHGame_zeroBlock d hn.2.1 hn.2.2]
  have hqpos : (0 : ℝ≥0) < F.order (d n) := Nat.cast_pos.mpr (F.prime_order (d n)).pos
  have hq_ge2 : (2 : ℝ≥0) ≤ F.order (d n) := by exact_mod_cast (F.prime_order (d n)).two_le
  have hq_le : (F.order (d n) : ℝ≥0) ≤ (M : ℝ≥0) := by exact_mod_cast hn.1
  have hhalf : (1 : ℝ≥0) / 2 ≤ 1 - (F.order (d n) : ℝ≥0)⁻¹ := by
    have hinv : (F.order (d n) : ℝ≥0)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hqpos (by norm_num)]
      simpa using hq_ge2
    have hsum : (F.order (d n) : ℝ≥0)⁻¹ + (1 : ℝ≥0) / 2 ≤ 1 := by
      calc (F.order (d n) : ℝ≥0)⁻¹ + (1 : ℝ≥0) / 2
          ≤ 1 / 2 + 1 / 2 := add_le_add hinv le_rfl
        _ = 1 := by norm_num
    exact le_tsub_of_add_le_left hsum
  calc δ = (M : ℝ≥0)⁻¹ * (1 / 2) := by simp only [δ]; ring
    _ ≤ (F.order (d n) : ℝ≥0)⁻¹ * (1 - (F.order (d n) : ℝ≥0)⁻¹) :=
        mul_le_mul (inv_anti₀ hqpos hq_le) hhalf (by norm_num) zero_le
    _ = (F.order (d n) : ℝ≥0)⁻¹ - ((F.order (d n) : ℝ≥0) ^ 2)⁻¹ := by
        rw [mul_tsub, mul_one, sq, mul_inv]

end Refutations

end Cslib.Crypto.PrimeOrderGroupFamily
