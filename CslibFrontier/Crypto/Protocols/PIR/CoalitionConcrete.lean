/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Concrete
public import CslibFrontier.Crypto.Protocols.PIR.Cube
public import CslibFrontier.Crypto.Protocols.PIR.Shamir
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.StatisticalDistance.Zero

/-!
# Concrete Coalition Privacy, Scheme Bounds, and CGKS Refutations for Non-Interactive PIR

This module extends the shared single-server non-interactive PIR layer in
`CslibFrontier/Crypto/Protocols/PIR/Concrete.lean` (`serverPrivacyGame`, `correctnessFailureGame`,
`queryPredicateDistinguisher`, `advantage_serverPrivacyGame_le_of_closeTo`,
`indistinguishableWithin_serverPrivacyGame_of_isStatPrivateAt`,
`indistinguishableWithin_serverPrivacyGame_of_isStatPrivate`,
`indistinguishableWithin_serverPrivacyGame_of_isPrivate`,
`succWithin_correctnessFailureGame_of_isCorrect`, `advantage_queryPredicateDistinguisher_eq_one`,
`advantage_serverPrivacyGame_predicate_eq_one`, and
`not_indistinguishableWithin_serverPrivacyGame_of_sep`) to coalition distinguishers, bidirectional
`t`-privacy converses, and sharp CGKS/Shamir lower-bound refutations (Part of #4088; smooth-code
converse reductions live in `CslibFrontier/Crypto/Protocols/PIR/SmoothConverse/Concrete.lean`):

## Main definitions

* `Cslib.Crypto.Protocols.PIR.coalitionPrivacyGame`: concrete distinguishing game on a coalition
  `T : Finset S`'s joint query marginal `P.coalitionQuery T i` for one-round `PIR.Scheme`.
* `Cslib.Crypto.Protocols.PIR.twoServerXorDistinguisher`: explicit `advantage = 1` parity
  distinguisher on full two-server query pairs built from `queryPredicateDistinguisher`.
* `Cslib.Crypto.Protocols.PIR.shamirReconstructDistinguisher`,
  `Cslib.Crypto.Protocols.PIR.shamirCubeReconstructDistinguisher`: explicit `advantage = 1`
  Lagrange-reconstruction distinguishers on authorized `(t + 1)`-server coalitions for `PIR.shamir`
  and `PIR.shamirCube`.

## Main results

* `Cslib.Crypto.Protocols.PIR.indistinguishableWithin_coalitionPrivacyGame_of_isTPrivate`,
  `Cslib.Crypto.Protocols.PIR.closeTo_coalitionQuery_of_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.PIR.isTPrivate_of_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.PIR.isTPrivate_iff_forall_indistinguishableWithin`: `0`-error concrete
  `t`-collusion security and its parametric converse characterizations.
* `Cslib.Crypto.Protocols.PIR.advantage_coalitionPrivacyGame_predicate_eq_one`,
  `Cslib.Crypto.Protocols.PIR.not_indistinguishableWithin_coalitionPrivacyGame_of_sep`: exact
  `advantage = 1` coalition query separation and concrete refutation via
  `queryPredicateDistinguisher`.
* Sharp parametric lower-bound refutations (`advantage_twoServerXorDistinguisher_eq_one`,
  `not_indistinguishableWithin_twoServer_full`,
  `advantage_shamirReconstructDistinguisher_eq_one`, `not_indistinguishableWithin_shamir_succ`,
  `advantage_shamirCubeReconstructDistinguisher_eq_one`,
  `not_indistinguishableWithin_shamirCube_succ`,
  `not_indistinguishableWithin_coalition_of_communication_lt`;
  [Chor, Goldreich, Kushilevitz and Sudan][ChorGoldreichKushilevitzSudan1998]).

## References

* [B. Chor, O. Goldreich, E. Kushilevitz, M. Sudan, *Private information retrieval*, J. ACM 45(6),
  1998][ChorGoldreichKushilevitzSudan1998].
-/

public section

namespace Cslib.Crypto.Protocols.PIR

open Cslib.Crypto
open Cslib.Crypto.Game
open Cslib.Probability
open scoped ENNReal NNReal

section Helpers

private theorem advantage_pmf_map_eq_one_of_pure {α β : Type} [DecidableEq β]
    {μ₀ μ₁ : PMF α} (f : α → β) (v₀ v₁ : β) (hne : v₀ ≠ v₁)
    (h0 : μ₀.map f = PMF.pure v₀) (h1 : μ₁.map f = PMF.pure v₁) (n : ℕ) :
    Game.advantage
        (μ₀.bind fun a =>
          ProbComp.eval (queryPredicateDistinguisher (fun a => decide (f a = v₀)) n a))
        (μ₁.bind fun a =>
          ProbComp.eval (queryPredicateDistinguisher (fun a => decide (f a = v₀)) n a)) =
      1 := by
  have hsup (μ : PMF α) (v : β) (h : μ.map f = PMF.pure v) (a : α) (ha : a ∈ μ.support) :
      f a = v := by
    have hm : f a ∈ (μ.map f).support := (PMF.mem_support_map_iff f μ (f a)).2 ⟨a, ha, rfl⟩
    rw [h, PMF.support_pure, Set.mem_singleton_iff] at hm
    exact hm
  rw [Game.advantage_comm]
  exact advantage_queryPredicateDistinguisher_eq_one _ _ _
    (fun a ha => decide_eq_false (by rw [hsup μ₁ v₁ h1 a ha]; exact hne.symm))
    (fun a ha => decide_eq_true (hsup μ₀ v₀ h0 a ha)) n

end Helpers

section NonInteractiveAndCoalition

variable {ι S R Q A β : Type}

/-- Concrete distinguishing game on a coalition `T : Finset S`'s joint query distribution. -/
@[expose] noncomputable def coalitionPrivacyGame (P : Scheme ι S R Q A β) (T : Finset S) (i : ι)
    (adv : ℕ → (T → Q) → ProbComp Bool) (n : ℕ) : Game :=
  (ProbComp.eval (P.coalitionQuery T i)).bind fun qs => ProbComp.eval (adv n qs)

/-- **Exact `t`-collusion concrete security (`ε = 0`):** whenever `P.IsTPrivate t` and
`T.card ≤ t`, any two queried indices are `0`-indistinguishable under every `Within`. -/
theorem indistinguishableWithin_coalitionPrivacyGame_of_isTPrivate {Resource : Type*}
    {P : Scheme ι S R Q A β} {t : ℕ} (hpriv : P.IsTPrivate t) (T : Finset S)
    {Within : ℕ → Resource → (ℕ → (T → Q) → ProbComp Bool) → Prop}
    (hT : T.card ≤ t) (i i' : ι) :
    Game.IndistinguishableWithin (coalitionPrivacyGame P T i) (coalitionPrivacyGame P T i')
      Within (fun _ _ => 0) := by
  intro n _ adv _
  simp only [coalitionPrivacyGame, hpriv.eval_coalitionQuery_eq T hT i i']
  exact (Game.advantage_self _).le

/-- Concrete `Game.IndistinguishableWithin` for `coalitionPrivacyGame` at `(n, r)` recovers
`CloseTo (ProbComp.eval (P.coalitionQuery T i₀)) (ProbComp.eval (P.coalitionQuery T i₁)) (δ n r)`
whenever every deterministic Boolean coalition-query predicate `queryPredicateDistinguisher p` is
admitted at `(n, r)`. -/
theorem closeTo_coalitionQuery_of_indistinguishableWithin {Resource : Type*}
    {P : Scheme ι S R Q A β} {T : Finset S}
    {Within : ℕ → Resource → (ℕ → (T → Q) → ProbComp Bool) → Prop}
    {i₀ i₁ : ι} {δ : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hadm : ∀ p : (T → Q) → Bool, Within n r (queryPredicateDistinguisher p))
    (hsec : Game.IndistinguishableWithin (coalitionPrivacyGame P T i₀)
      (coalitionPrivacyGame P T i₁) Within δ) :
    CloseTo (ProbComp.eval (P.coalitionQuery T i₀))
      (ProbComp.eval (P.coalitionQuery T i₁)) (δ n r : ℝ≥0∞) := by
  refine (Game.closeTo_iff_forall_advantage_map_le (ε := δ n r)).mpr fun p => ?_
  simpa only [coalitionPrivacyGame, queryPredicateDistinguisher, ProbComp.eval_pure, PMF.map,
    Function.comp_def] using hsec n r (queryPredicateDistinguisher p) (hadm p)

/-- Concrete `0`-indistinguishability across all coalitions `T.card ≤ t` at `(n, r)` implies
`P.IsTPrivate t` whenever every deterministic Boolean coalition-query predicate
`queryPredicateDistinguisher p` is admitted at `(n, r)` and `δ n r = 0`. -/
theorem isTPrivate_of_indistinguishableWithin {Resource : Type*}
    {Within : ∀ T : Finset S, ℕ → Resource → (ℕ → (T → Q) → ProbComp Bool) → Prop}
    {P : Scheme ι S R Q A β} {t : ℕ} {δ : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hδ : δ n r = 0)
    (hadm : ∀ (T : Finset S) (p : (T → Q) → Bool), Within T n r (queryPredicateDistinguisher p))
    (hsec : ∀ (T : Finset S), T.card ≤ t → ∀ i i',
      Game.IndistinguishableWithin (coalitionPrivacyGame P T i) (coalitionPrivacyGame P T i')
        (Within T) δ) :
    P.IsTPrivate t := by
  rw [IndexedScheme.isTPrivate_iff]
  intro T hT i i'
  have hclose := closeTo_coalitionQuery_of_indistinguishableWithin (hadm T) (hsec T hT i i')
  rw [hδ, ENNReal.coe_zero] at hclose
  exact Probability.eq_of_closeTo_zero hclose

/-- **Parametric characterization of `t`-collusion privacy:** whenever `(Within T)` admits every
deterministic Boolean coalition-query predicate at `(n, r)`, `P.IsTPrivate t` is equivalent to
concrete `0`-indistinguishability across all coalitions `T.card ≤ t`. -/
theorem isTPrivate_iff_forall_indistinguishableWithin {Resource : Type*}
    (Within : ∀ T : Finset S, ℕ → Resource → (ℕ → (T → Q) → ProbComp Bool) → Prop)
    (P : Scheme ι S R Q A β) (t : ℕ) {n : ℕ} {r : Resource}
    (hadm : ∀ (T : Finset S) (p : (T → Q) → Bool), Within T n r (queryPredicateDistinguisher p)) :
    P.IsTPrivate t ↔
      ∀ (T : Finset S), T.card ≤ t → ∀ i i',
        Game.IndistinguishableWithin (coalitionPrivacyGame P T i) (coalitionPrivacyGame P T i')
          (Within T) (fun _ _ => 0) :=
  ⟨fun h T hT i i' => indistinguishableWithin_coalitionPrivacyGame_of_isTPrivate h T hT i i',
    isTPrivate_of_indistinguishableWithin rfl hadm⟩

/-- Coalition query counterpart of `advantage_serverPrivacyGame_predicate_eq_one`: any predicate
`p` separating the support of `P.coalitionQuery T i₀` (`false`) from `P.coalitionQuery T i₁`
(`true`) achieves exact advantage `1` via `queryPredicateDistinguisher p`. -/
theorem advantage_coalitionPrivacyGame_predicate_eq_one {P : Scheme ι S R Q A β} {T : Finset S}
    {i₀ i₁ : ι} {p : (T → Q) → Bool}
    (h0 : ∀ qs ∈ (ProbComp.eval (P.coalitionQuery T i₀)).support, p qs = false)
    (h1 : ∀ qs ∈ (ProbComp.eval (P.coalitionQuery T i₁)).support, p qs = true) (n : ℕ) :
    Game.advantage (coalitionPrivacyGame P T i₀ (queryPredicateDistinguisher p) n)
      (coalitionPrivacyGame P T i₁ (queryPredicateDistinguisher p) n) = 1 :=
  advantage_queryPredicateDistinguisher_eq_one _ _ p h0 h1 n

/-- Coalition query counterpart of `not_indistinguishableWithin_serverPrivacyGame_of_sep`: refutes
`Game.IndistinguishableWithin` over any `Within` admitting `queryPredicateDistinguisher p` with
`ε n r < 1`. -/
theorem not_indistinguishableWithin_coalitionPrivacyGame_of_sep {Resource : Type*}
    {P : Scheme ι S R Q A β} {T : Finset S}
    {Within : ℕ → Resource → (ℕ → (T → Q) → ProbComp Bool) → Prop}
    {i₀ i₁ : ι} {p : (T → Q) → Bool}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (h0 : ∀ qs ∈ (ProbComp.eval (P.coalitionQuery T i₀)).support, p qs = false)
    (h1 : ∀ qs ∈ (ProbComp.eval (P.coalitionQuery T i₁)).support, p qs = true)
    (hw : Within n r (queryPredicateDistinguisher p)) (hlt : ε n r < 1) :
    ¬ Game.IndistinguishableWithin (coalitionPrivacyGame P T i₀) (coalitionPrivacyGame P T i₁)
        Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r (queryPredicateDistinguisher p) hw
    (lt_of_lt_of_eq hlt (advantage_coalitionPrivacyGame_predicate_eq_one h0 h1 n).symm)

end NonInteractiveAndCoalition

section ConcreteSchemesAndLowerBounds

variable {Resource : Type*}

/-- Explicit XOR distinguisher on the full two-server query pair testing whether the two servers'
queries differ at coordinate `i₀`. -/
@[expose] def twoServerXorDistinguisher (ι : Type) (i₀ : ι) :
    ℕ → (↥(Finset.univ : Finset Bool) → (ι → Bool)) → ProbComp Bool :=
  queryPredicateDistinguisher fun qs =>
    xor (qs ⟨false, Finset.mem_univ _⟩ i₀) (qs ⟨true, Finset.mem_univ _⟩ i₀)

private theorem twoServer_full_support_xor {ι : Type} [Fintype ι] [DecidableEq ι]
    {i₀ i : ι} {b : Bool} (hb : (Pi.single i true : ι → Bool) i₀ = b)
    (qs : ↥(Finset.univ : Finset Bool) → (ι → Bool))
    (hqs : qs ∈ (ProbComp.eval ((twoServer ι).coalitionQuery Finset.univ i)).support) :
    xor (qs ⟨false, Finset.mem_univ _⟩ i₀) (qs ⟨true, Finset.mem_univ _⟩ i₀) = b := by
  rw [IndexedScheme.eval_coalitionQuery] at hqs
  obtain ⟨⟨r, q⟩, hrq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hqs
  have h0 := congrFun (query_add_query_twoServer hrq) i₀
  rw [Pi.add_apply, hb] at h0
  rwa [Bool.add_eq_xor] at h0

/-- **Full-coalition `twoServer` break (`advantage = 1`):** for any distinct `i₀ ≠ i₁`,
`twoServerXorDistinguisher` achieves advantage `1` against the two-server coalition
`Finset.univ`. -/
theorem advantage_twoServerXorDistinguisher_eq_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {i₀ i₁ : ι} (hne : i₀ ≠ i₁) (n : ℕ) :
    Game.advantage
        (coalitionPrivacyGame (twoServer ι) Finset.univ i₀ (twoServerXorDistinguisher ι i₀) n)
        (coalitionPrivacyGame (twoServer ι) Finset.univ i₁ (twoServerXorDistinguisher ι i₀) n) =
      1 := by
  rw [Game.advantage_comm]
  exact advantage_coalitionPrivacyGame_predicate_eq_one
    (twoServer_full_support_xor (by rw [Pi.single_eq_of_ne hne]; rfl))
    (twoServer_full_support_xor (Pi.single_eq_same (M := fun _ => Bool) i₀ true)) n

/-- **Concrete refutation of full-coalition `twoServer` privacy:** no concrete bound `ε < 1`
admitting `twoServerXorDistinguisher` can hold. -/
theorem not_indistinguishableWithin_twoServer_full {ι : Type} [Fintype ι] [DecidableEq ι]
    {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    {Within : ℕ → Resource → (ℕ → (↥(Finset.univ : Finset Bool) → (ι → Bool)) → ProbComp Bool) →
      Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hwith : ∃ n r, Within n r (twoServerXorDistinguisher ι i₀) ∧ ε n r < 1) :
    ¬ Game.IndistinguishableWithin (coalitionPrivacyGame (twoServer ι) Finset.univ i₀)
        (coalitionPrivacyGame (twoServer ι) Finset.univ i₁) Within ε := by
  obtain ⟨n, r, hw, hlt⟩ := hwith
  exact Game.IndistinguishableWithin.not_of_lt n r (twoServerXorDistinguisher ι i₀) hw
    (lt_of_lt_of_eq hlt (advantage_twoServerXorDistinguisher_eq_one hne n).symm)

/-- Explicit Lagrange-reconstruction distinguisher on an authorized coalition `T` for `PIR.shamir`:
reconstructs coordinate `i₀` from `T`'s query shares and tests whether it equals `1`. -/
@[expose] noncomputable def shamirReconstructDistinguisher {ι F S : Type} [Field F] [DecidableEq F]
    [Fintype S] (params : SecretSharing.Shamir.Params F S) (T : Finset S) (i₀ : ι) :
    ℕ → (T → ι → F) → ProbComp Bool :=
  queryPredicateDistinguisher fun qT =>
    decide (SecretSharing.Shamir.reconstruct params T (fun s => qT s i₀) = 1)

/-- **`PIR.shamir` authorized-coalition break (`advantage = 1`):** for any coalition `T` with
`params.threshold + 1 ≤ T.card` and distinct `i₀ ≠ i₁`, `shamirReconstructDistinguisher` achieves
exact advantage `1`. -/
theorem advantage_shamirReconstructDistinguisher_eq_one {ι F S : Type} [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F] [Fintype S] (params : SecretSharing.Shamir.Params F S)
    {T : Finset S} (hT : params.threshold + 1 ≤ T.card) {i₀ i₁ : ι} (hne : i₀ ≠ i₁) (n : ℕ) :
    Game.advantage
        (coalitionPrivacyGame (shamir ι params) T i₀
          (shamirReconstructDistinguisher params T i₀) n)
        (coalitionPrivacyGame (shamir ι params) T i₁
          (shamirReconstructDistinguisher params T i₀) n) =
      1 := by
  have h0 := reconstruct_coalitionQuery_shamir params hT i₀ i₀
  have h1 := reconstruct_coalitionQuery_shamir params hT i₀ i₁
  simp only [↓reduceIte, hne] at h0 h1
  exact advantage_pmf_map_eq_one_of_pure
    (fun qT : T → ι → F => SecretSharing.Shamir.reconstruct params T (fun s => qT s i₀))
    1 0 one_ne_zero h0 h1 n

/-- **Refutation of `(t + 1)`-collusion privacy for `shamir`:** any authorized coalition `T`
(`params.threshold + 1 ≤ T.card`) and distinct `i₀ ≠ i₁` refute every concrete bound `ε < 1` over
any `Within` admitting `shamirReconstructDistinguisher params T i₀`. -/
theorem not_indistinguishableWithin_shamir_succ {ι F S : Type} [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F] [Fintype S] (params : SecretSharing.Shamir.Params F S)
    {T : Finset S} (hT : params.threshold + 1 ≤ T.card) {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    {Within : ℕ → Resource → (ℕ → (T → ι → F) → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hwith : ∃ n r, Within n r (shamirReconstructDistinguisher params T i₀) ∧ ε n r < 1) :
    ¬ Game.IndistinguishableWithin (coalitionPrivacyGame (shamir ι params) T i₀)
        (coalitionPrivacyGame (shamir ι params) T i₁) Within ε := by
  obtain ⟨n, r, hw, hlt⟩ := hwith
  exact Game.IndistinguishableWithin.not_of_lt n r (shamirReconstructDistinguisher params T i₀) hw
    (lt_of_lt_of_eq hlt (advantage_shamirReconstructDistinguisher_eq_one params hT hne n).symm)

/-- Explicit Lagrange-reconstruction distinguisher on an authorized coalition `T` for
`PIR.shamirCube`: reconstructs coordinate `(l₀, u₀)` from `T`'s query shares and tests whether it
equals `1`. -/
@[expose] noncomputable def shamirCubeReconstructDistinguisher {D ι F S : Type} [Field F]
    [DecidableEq F] [Fintype S] (params : SecretSharing.Shamir.Params F S) (T : Finset S) (l₀ : D)
    (u₀ : ι) : ℕ → (T → D → ι → F) → ProbComp Bool :=
  queryPredicateDistinguisher fun qT =>
    decide (SecretSharing.Shamir.reconstruct params T (fun s => qT s l₀ u₀) = 1)

/-- **`PIR.shamirCube` authorized-coalition break (`advantage = 1`):** for any coalition `T` with
`params.threshold + 1 ≤ T.card` and indices `i₀, i₁ : D → ι` differing at coordinate `l₀`,
`shamirCubeReconstructDistinguisher params T l₀ (i₀ l₀)` achieves exact advantage `1`. -/
theorem advantage_shamirCubeReconstructDistinguisher_eq_one {D ι F S : Type} [Fintype D]
    [DecidableEq D] [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F] [Fintype S]
    (params : SecretSharing.Shamir.Params F S) {T : Finset S} (hT : params.threshold + 1 ≤ T.card)
    (l₀ : D) {i₀ i₁ : D → ι} (hne : i₀ l₀ ≠ i₁ l₀) (n : ℕ) :
    Game.advantage
        (coalitionPrivacyGame (shamirCube D ι params) T i₀
          (shamirCubeReconstructDistinguisher params T l₀ (i₀ l₀)) n)
        (coalitionPrivacyGame (shamirCube D ι params) T i₁
          (shamirCubeReconstructDistinguisher params T l₀ (i₀ l₀)) n) =
      1 := by
  have h0 := reconstruct_coalitionQuery_shamirCube params hT l₀ (i₀ l₀) i₀
  have h1 := reconstruct_coalitionQuery_shamirCube params hT l₀ (i₀ l₀) i₁
  simp only [↓reduceIte, hne] at h0 h1
  exact advantage_pmf_map_eq_one_of_pure
    (fun qT : T → D → ι → F =>
      SecretSharing.Shamir.reconstruct params T (fun s => qT s l₀ (i₀ l₀)))
    1 0 one_ne_zero h0 h1 n

/-- **Refutation of `(t + 1)`-collusion privacy for `shamirCube`:** any authorized coalition `T`
(`params.threshold + 1 ≤ T.card`) and indices `i₀, i₁` differing at `l₀` refute every concrete
bound `ε < 1` over any `Within` admitting `shamirCubeReconstructDistinguisher`. -/
theorem not_indistinguishableWithin_shamirCube_succ {D ι F S : Type} [Fintype D] [DecidableEq D]
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F] [Fintype S]
    (params : SecretSharing.Shamir.Params F S) {T : Finset S} (hT : params.threshold + 1 ≤ T.card)
    (l₀ : D) {i₀ i₁ : D → ι} (hne : i₀ l₀ ≠ i₁ l₀)
    {Within : ℕ → Resource → (ℕ → (T → D → ι → F) → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hwith : ∃ n r,
      Within n r (shamirCubeReconstructDistinguisher params T l₀ (i₀ l₀)) ∧ ε n r < 1) :
    ¬ Game.IndistinguishableWithin (coalitionPrivacyGame (shamirCube D ι params) T i₀)
        (coalitionPrivacyGame (shamirCube D ι params) T i₁) Within ε := by
  obtain ⟨n, r, hw, hlt⟩ := hwith
  exact Game.IndistinguishableWithin.not_of_lt n r
    (shamirCubeReconstructDistinguisher params T l₀ (i₀ l₀)) hw
    (lt_of_lt_of_eq hlt
      (advantage_shamirCubeReconstructDistinguisher_eq_one params hT l₀ hne n).symm)

/-- **CGKS full-coalition communication lower-bound refutation:** any correct PIR scheme with total
communication strictly below `Fintype.card ι` refutes concrete `0`-indistinguishability on the
full-server coalition `Finset.univ` over any `Within` admitting all deterministic Boolean predicates
`queryPredicateDistinguisher p` at `(n, r)` with `ε n r = 0`. -/
theorem not_indistinguishableWithin_coalition_of_communication_lt
    {ι S R Q A : Type} [Fintype ι] [Fintype S] [Fintype Q] [Fintype A]
    {Within : ℕ → Resource → (ℕ → (↥(Finset.univ : Finset S) → Q) → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (P : Scheme ι S R Q A Bool) (hcorrect : P.IsCorrect)
    (hcomm : communication S Q A < Fintype.card ι) (hε : ε n r = 0)
    (hadm : ∀ p : (↥(Finset.univ : Finset S) → Q) → Bool,
      Within n r (queryPredicateDistinguisher p)) :
    ¬ ∀ i i', Game.IndistinguishableWithin (coalitionPrivacyGame P Finset.univ i)
        (coalitionPrivacyGame P Finset.univ i') Within ε := by
  classical
  intro hsec
  have huniv : ∀ i i',
      ProbComp.eval (P.coalitionQuery Finset.univ i) =
        ProbComp.eval (P.coalitionQuery Finset.univ i') := by
    intro i i'
    have hclose := closeTo_coalitionQuery_of_indistinguishableWithin hadm (hsec i i')
    rw [hε, ENNReal.coe_zero] at hclose
    exact Probability.eq_of_closeTo_zero hclose
  have hT_eq (T : Finset S) (i : ι) :
      ProbComp.eval (P.coalitionQuery T i) =
        (ProbComp.eval (P.coalitionQuery Finset.univ i)).map
          (fun qs (s : T) => qs ⟨s.val, Finset.mem_univ s.val⟩) := by
    rw [IndexedScheme.eval_coalitionQuery, IndexedScheme.eval_coalitionQuery, PMF.map_comp]
    rfl
  have hpriv : P.IsTPrivate (Fintype.card S) :=
    (IndexedScheme.isTPrivate_iff _ _).2 fun T _ i i' => by
    rw [hT_eq T i, hT_eq T i', huniv i i']
  exact absurd (IndexedScheme.card_le_communication_of_card_le hcorrect hpriv le_rfl) hcomm.not_ge

end ConcreteSchemesAndLowerBounds

end Cslib.Crypto.Protocols.PIR
