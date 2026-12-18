/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinearSigmaProtocol
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Concrete
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Interactive.Concrete

/-!
# Concrete SHVZK transfers and challenge-guessing bounds for fair-coin linear Sigma protocols

This module equips `PrimeOrderGroupFamily.linearProbFamily`
(`CslibFrontier.Crypto.Computational.LinearSigmaProtocol`) with concrete
`Game.IndistinguishableWithin` transfer lemmas and algebraic zero-response challenge-guessing
bounds:

* **Concrete Attack Game 20.4 SHVZK transfers** (`chvzkRealGame` vs `chvzkSimGame`):
  `indistinguishableWithin_chvzkGame_linearProbFamily_parallelRepetition` and
  `indistinguishableWithin_chvzkGame_linearProbFamily_andProof` lift any caller-supplied
  ideal-nonce `SpecialHVZK` simulator (`hS`) and `SimulatorRealizedBy simulate sim δ` realization
  (`hreal`) into `Game.IndistinguishableWithin` over arbitrary `(Resource, Within)` with `1 / 2 ^ n`
  fair-coin nonce distance per copy.
* **Algebraic zero-response challenge-guessing attacks**: setting commitment `-(ι i c₀ • u i y)` and
  response `0` satisfies `Accepts` at `c₀` and—when `u i y ≠ 0`—at no other challenge, yielding
  exact `(Fintype.card (C i) : ℝ≥0)⁻¹` plain `soundGame` winning-probability equality
  (`succProbability_soundGame_linearProbFamily_zeroGuess`) and a
  `((Fintype.card (C i₀) : ℝ≥0)⁻¹) ^ (k i₀)` lower bound for word-encoded `k`-fold parallel
  `acceptanceGame` (`inv_card_pow_le_acceptanceGame_linearProbFamily_zeroGuess`). At any budget
  that admits the corresponding prover, `Game.SuccWithin.not_of_lt` rules out a smaller bound.

## Scope and limitations

* `linearProbFamily` covers single-scalar witnesses in `ZMod (F.order i.2)`, and
  `chvzkRealGame`, `chvzkSimGame`, `soundGame`, and the `acceptanceGame` instantiation here draw
  verifier challenges from exact `PMF.uniformOfFintype` (on `C i`, or `Fin (k i) → C i` for
  parallel repetition) rather than a fair-coin bit-string sampler.
* `indistinguishableWithin_chvzkGame_linearProbFamily_parallelRepetition` and
  `indistinguishableWithin_chvzkGame_linearProbFamily_andProof` are conditional **statistical /
  information-theoretic** transfer lemmas (not standalone `[BonehShoup2023]` Theorem 19.12 or
  Definition 20.6 `ComputationalSpecialHVZK` endpoints): they take caller-supplied `SpecialHVZK`
  simulators and realization bounds `hreal` (`δ ≤ εS`), with no `Simulator.IsPPT` or
  acceptance-probability conclusion, and are valid for every `(Resource, Within)`.
* `inv_card_pow_le_acceptanceGame_linearProbFamily_zeroGuess` uses `constantProver`, which
  hardwires `yFn` and `c₀`, ignores its input statement word, and carries no `IsPPT` or
  finite-control witness; `succProbability_soundGame_linearProbFamily_zeroGuess` uses the
  plain-model `interactiveFixedProver`.

## Main results

In namespace `Cslib.Crypto.PrimeOrderGroupFamily`:

* `indistinguishableWithin_chvzkGame_linearProbFamily_parallelRepetition`
* `indistinguishableWithin_chvzkGame_linearProbFamily_andProof`
* `succProbability_soundGame_linearProbFamily_zeroGuess`
* `inv_card_pow_le_acceptanceGame_linearProbFamily_zeroGuess`

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Theorem 19.12 and Section 20.4.2 (Attack Game 20.4).
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Protocols Protocols.SigmaProtocol
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Concrete Attack Game 20.4 SHVZK transfers -/

section ConcreteSHVZK

/-- Conditional statistical Attack Game 20.4 indistinguishability transfer for `k`-fold parallel
repetition of `F.linearProbFamily ψ u ι` against `parallelSimulator sim k`: given caller-supplied
`SpecialHVZK` (`hS`) and `SimulatorRealizedBy simulate sim δ` (`hreal`) with `k (n, d) ≤ K n` and
`δ (n, d) ≤ εS n r` across `(setup n).support`, distinguishing advantage is at most
`(K n : ℝ≥0) * (1 / 2) ^ n + (K n : ℝ≥0) * εS n r` over every `(Resource, Within)`, with no
`Simulator.IsPPT` or acceptance-probability conclusion. -/
theorem indistinguishableWithin_chvzkGame_linearProbFamily_parallelRepetition
    {Y N C : ℕ × F.Desc → Type} {σ : Type} {Resource : Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module (ZMod (F.order i.2)) (N i)] [∀ i, DecidableEq (N i)]
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {ψ : ∀ i, Y i → ZMod (F.order i.2) →ₗ[ZMod (F.order i.2)] N i}
    {u : ∀ i, Y i → N i} {ι : ∀ i : ℕ × F.Desc, C i ↪ ZMod (F.order i.2)}
    {R : ∀ i, ZMod (F.order i.2) → Y i → Prop}
    {simulate : ∀ i, Y i → C i → PMF (N i × ZMod (F.order i.2))}
    {sim : Simulator (ℕ × F.Desc) Y N C (fun i => ZMod (F.order i.2))}
    {δ : ℕ × F.Desc → ℝ≥0∞} {εS : ℕ → Resource → ℝ≥0}
    (setup : ℕ → PMF F.Desc) (k : ℕ × F.Desc → ℕ) (K : ℕ → ℕ)
    (hS : ∀ i, (linear (ψ i) (u i) (ι i)).SpecialHVZK (R i) (simulate i))
    (hreal : SimulatorRealizedBy simulate sim δ)
    (hk : ∀ n, ∀ d ∈ (setup n).support, k (n, d) ≤ K n)
    (hδ : ∀ n r, ∀ d ∈ (setup n).support, δ (n, d) ≤ εS n r)
    {Within : ℕ → Resource → CHVZKAdversary (ℕ × F.Desc) (fun i => ZMod (F.order i.2)) Y
      (fun i => Fin (k i) → N i) (fun i => Fin (k i) → C i)
      (fun i => Fin (k i) → ZMod (F.order i.2)) σ → Prop} :
    Game.IndistinguishableWithin
      (chvzkRealGame (fun i => (F.linearProbFamily ψ u ι i).parallelRepetition (k i)) R
        (fun n => (setup n).map (n, ·)))
      (chvzkSimGame R (fun n => (setup n).map (n, ·)) (parallelSimulator sim k))
      Within (fun n r => (K n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n + (K n : ℝ≥0) * εS n r) := by
  refine indistinguishableWithin_chvzkGame_parallelRepetition k K hS hreal
    (fun n i hi => ?_) (fun n _ i hi x y _ c => ?_) (fun n r i hi => ?_)
  · obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    exact hk n d hd
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    simpa [one_div_pow] using F.closeTo_transcript_linearProbFamily ψ u ι (n, d) x y c
  · obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    exact hδ n r d hd

/-- Conditional statistical Attack Game 20.4 indistinguishability transfer for `AND`-composition of
two fair-coin linear Sigma protocol families against `andSimulator sim₀ sim₁`: given
caller-supplied `SpecialHVZK` (`hS₀`, `hS₁`) and `SimulatorRealizedBy` (`hreal₀`, `hreal₁`) with
`hδ₀ : δ₀ (n, d) ≤ εS₀ n r` and `hδ₁ : δ₁ (n, d) ≤ εS₁ n r` across `(setup n).support`,
distinguishing advantage is at most `2 * (1 / 2) ^ n + (εS₀ n r + εS₁ n r)` over every
`(Resource, Within)`, with no `Simulator.IsPPT` or acceptance-probability conclusion. -/
theorem indistinguishableWithin_chvzkGame_linearProbFamily_andProof
    {Y₀ N₀ Y₁ N₁ C : ℕ × F.Desc → Type} {σ : Type} {Resource : Type*}
    [∀ i, AddCommGroup (N₀ i)] [∀ i, Module (ZMod (F.order i.2)) (N₀ i)] [∀ i, DecidableEq (N₀ i)]
    [∀ i, AddCommGroup (N₁ i)] [∀ i, Module (ZMod (F.order i.2)) (N₁ i)] [∀ i, DecidableEq (N₁ i)]
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {ψ₀ : ∀ i, Y₀ i → ZMod (F.order i.2) →ₗ[ZMod (F.order i.2)] N₀ i}
    {u₀ : ∀ i, Y₀ i → N₀ i} {ι₀ : ∀ i : ℕ × F.Desc, C i ↪ ZMod (F.order i.2)}
    {ψ₁ : ∀ i, Y₁ i → ZMod (F.order i.2) →ₗ[ZMod (F.order i.2)] N₁ i}
    {u₁ : ∀ i, Y₁ i → N₁ i} {ι₁ : ∀ i : ℕ × F.Desc, C i ↪ ZMod (F.order i.2)}
    {R₀ : ∀ i, ZMod (F.order i.2) → Y₀ i → Prop}
    {R₁ : ∀ i, ZMod (F.order i.2) → Y₁ i → Prop}
    {simulate₀ : ∀ i, Y₀ i → C i → PMF (N₀ i × ZMod (F.order i.2))}
    {simulate₁ : ∀ i, Y₁ i → C i → PMF (N₁ i × ZMod (F.order i.2))}
    {sim₀ : Simulator (ℕ × F.Desc) Y₀ N₀ C (fun i => ZMod (F.order i.2))}
    {sim₁ : Simulator (ℕ × F.Desc) Y₁ N₁ C (fun i => ZMod (F.order i.2))}
    {δ₀ δ₁ : ℕ × F.Desc → ℝ≥0∞} {εS₀ εS₁ : ℕ → Resource → ℝ≥0}
    (setup : ℕ → PMF F.Desc)
    (hS₀ : ∀ i, (linear (ψ₀ i) (u₀ i) (ι₀ i)).SpecialHVZK (R₀ i) (simulate₀ i))
    (hS₁ : ∀ i, (linear (ψ₁ i) (u₁ i) (ι₁ i)).SpecialHVZK (R₁ i) (simulate₁ i))
    (hreal₀ : SimulatorRealizedBy simulate₀ sim₀ δ₀)
    (hreal₁ : SimulatorRealizedBy simulate₁ sim₁ δ₁)
    (hδ₀ : ∀ n r, ∀ d ∈ (setup n).support, δ₀ (n, d) ≤ εS₀ n r)
    (hδ₁ : ∀ n r, ∀ d ∈ (setup n).support, δ₁ (n, d) ≤ εS₁ n r)
    {Within : ℕ → Resource →
      CHVZKAdversary (ℕ × F.Desc)
        (fun i => ZMod (F.order i.2) × ZMod (F.order i.2))
        (fun i => Y₀ i × Y₁ i) (fun i => N₀ i × N₁ i) C
        (fun i => ZMod (F.order i.2) × ZMod (F.order i.2)) σ → Prop} :
    Game.IndistinguishableWithin
      (chvzkRealGame
        (fun i => (F.linearProbFamily ψ₀ u₀ ι₀ i).andProof (F.linearProbFamily ψ₁ u₁ ι₁ i))
        (fun i x y => R₀ i x.1 y.1 ∧ R₁ i x.2 y.2) (fun n => (setup n).map (n, ·)))
      (chvzkSimGame
        (fun i x y => R₀ i x.1 y.1 ∧ R₁ i x.2 y.2) (fun n => (setup n).map (n, ·))
        (andSimulator sim₀ sim₁))
      Within (fun n r => 2 * (1 / 2 : ℝ≥0) ^ n + (εS₀ n r + εS₁ n r)) := by
  refine (indistinguishableWithin_chvzkGame_andProof (Within := Within)
    (εP₀ := fun n _ => (1 / 2 : ℝ≥0) ^ n) (εP₁ := fun n _ => (1 / 2 : ℝ≥0) ^ n)
    (εS₀ := εS₀) (εS₁ := εS₁) hS₀ hS₁ hreal₀ hreal₁
    (fun n _ i hi x y _ c => ?_) (fun n _ i hi x y _ c => ?_)
    (fun n r i hi => ?_) (fun n r i hi => ?_)).mono fun n r => ?_
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    simpa [one_div_pow] using F.closeTo_transcript_linearProbFamily ψ₀ u₀ ι₀ (n, d) x y c
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    simpa [one_div_pow] using F.closeTo_transcript_linearProbFamily ψ₁ u₁ ι₁ (n, d) x y c
  · obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    exact hδ₀ n r d hd
  · obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    exact hδ₁ n r d hd
  · rw [two_mul]

end ConcreteSHVZK

/-! ### Algebraic zero-response challenge-guessing bounds -/

section ChallengeGuessing

/-- **Sharp plain-model challenge-guessing attack equality**: whenever `u i y ≠ 0`, the
algebraic zero-response prover `interactiveFixedProver (-(ι i c₀ • u i y)) 0` passes verification
at challenge `c₀` and no other challenge (by prime group order and injectivity of `ι i`), winning
`soundGame` with exact probability `(Fintype.card (C i) : ℝ≥0)⁻¹`. This rules out a smaller
`Game.SuccWithin` bound at any budget that admits this fixed prover. -/
theorem succProbability_soundGame_linearProbFamily_zeroGuess {Y N C : ℕ × F.Desc → Type}
    [∀ i, AddCommGroup (N i)] [∀ i, Module (ZMod (F.order i.2)) (N i)] [∀ i, DecidableEq (N i)]
    (ψ : ∀ i, Y i → ZMod (F.order i.2) →ₗ[ZMod (F.order i.2)] N i)
    (u : ∀ i, Y i → N i) (ι : ∀ i : ℕ × F.Desc, C i ↪ ZMod (F.order i.2))
    (i : ℕ × F.Desc) [Fintype (C i)] [Nonempty (C i)] {y : Y i} (hu : u i y ≠ 0)
    (c₀ : C i) (n : ℕ) :
    Game.succProbability
        ((F.linearProbFamily ψ u ι i).soundGame y
          ((F.linearProbFamily ψ u ι i).interactiveFixedProver (-(ι i c₀ • u i y)) 0) n) =
      (Fintype.card (C i) : ℝ≥0)⁻¹ := by
  have : Fact (F.order i.2).Prime := ⟨F.prime_order i.2⟩
  refine (F.linearProbFamily ψ u ι i).succProbability_soundGame_fixedProver_of_unique
    (c₀ := c₀) (fun c => ?_) n
  rw [F.linearProbFamily_accepts_iff, map_zero]
  constructor
  · intro hc
    have hdiff : (ι i c - ι i c₀) • u i y = 0 := by
      rw [sub_smul, sub_eq_add_neg, add_comm]
      exact hc.symm
    rcases smul_eq_zero.mp hdiff with hzero | hzero
    · exact (ι i).injective (sub_eq_zero.mp hzero)
    · exact absurd hzero hu
  · rintro rfl
    rw [neg_add_cancel]

/-- **Encoded parallel challenge-guessing lower bound**: `constantProver (enc.parallelRepetition k)`
with commitment `fun i j => -(ι i (c₀ i j) • u i (yFn i))` and zero response (ignoring its input
statement word and carrying no `IsPPT` or finite-control witness) succeeds in `k`-fold parallel
`acceptanceGame` at `i₀` (under exact `PMF.uniformOfFintype` challenges) with probability at least
`((Fintype.card (C i₀) : ℝ≥0)⁻¹) ^ (k i₀)`. This rules out a smaller
`Game.SuccWithin` bound at any budget that admits this constant prover. -/
theorem inv_card_pow_le_acceptanceGame_linearProbFamily_zeroGuess
    {Y N C : ℕ × F.Desc → Type}
    [∀ i, AddCommGroup (N i)] [∀ i, Module (ZMod (F.order i.2)) (N i)] [∀ i, DecidableEq (N i)]
    (ψ : ∀ i, Y i → ZMod (F.order i.2) →ₗ[ZMod (F.order i.2)] N i)
    (u : ∀ i, Y i → N i) (ι : ∀ i : ℕ × F.Desc, C i ↪ ZMod (F.order i.2))
    (enc : Encoding (ℕ × F.Desc) Y N C fun i => ZMod (F.order i.2))
    (k : ℕ × F.Desc → ℕ) (yFn : ∀ i, Y i)
    (c₀ : ∀ i, Fin (k i) → C i) (i₀ : ℕ × F.Desc) [Fintype (C i₀)] [Nonempty (C i₀)] :
    ((Fintype.card (C i₀) : ℝ≥0)⁻¹) ^ (k i₀) ≤
      Game.succProbability
        (acceptanceGame (fun i => (F.linearProbFamily ψ u ι i).parallelRepetition (k i))
          (enc.parallelRepetition k)
          (constantProver (enc.parallelRepetition k)
            (fun i j => -(ι i (c₀ i j) • u i (yFn i))) (fun _ _ => 0))
          i₀ (yFn i₀) (PMF.uniformOfFintype (Fin (k i₀) → C i₀))) := by
  let t₀ : Fin (k i₀) → N i₀ := fun j => -(ι i₀ (c₀ i₀ j) • u i₀ (yFn i₀))
  let z₀ : Fin (k i₀) → ZMod (F.order i₀.2) := fun _ => 0
  have hacc : AcceptsWord (fun i => (F.linearProbFamily ψ u ι i).parallelRepetition (k i))
      (enc.parallelRepetition k) i₀ (yFn i₀)
      ((enc.parallelRepetition k).commitment i₀ t₀) (c₀ i₀)
      ((enc.parallelRepetition k).response i₀ z₀) := by
    refine ⟨t₀, z₀, rfl, rfl, parallelRepetition_accepts_iff.mpr fun j => ?_⟩
    simp [t₀, z₀]
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, inv_pow] using
    inv_card_le_succProbability_acceptanceGame_of_word
      (P := fun i => (F.linearProbFamily ψ u ι i).parallelRepetition (k i))
      (enc := enc.parallelRepetition k)
      (constantProver (enc.parallelRepetition k)
        (fun i j => -(ι i (c₀ i j) • u i (yFn i))) (fun _ _ => 0))
      (constantProver_commit _ _ _ i₀ _) (constantProver_respond _ _ _ i₀ _ _) hacc

end ChallengeGuessing

end Cslib.Crypto.PrimeOrderGroupFamily
