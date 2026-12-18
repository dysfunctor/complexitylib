/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.AggregateMAC.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.PseudorandomFunction.XorConcrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Query-Budget Bounds and Separations for Restricted XOR Aggregate MACs

Packages the finite single-key (`aggMacEufCmaGame`) and fixed-sender-count (`aggMacMultiEufCmaGame`)
XOR aggregate-MAC security reductions of
`CslibFrontier/Crypto/Computational/AggregateMAC/Security.lean` into concrete `Game.SuccWithin`
bounds, boundary collapses, ideal-guessing tightness, and sharp `⟨0, 1⟩`-vs-`⟨1, 1⟩`
query-threshold separations:

* **Separated signing-query and batch-length budgets (`AggMacQueryBudget`):** Because
  `prfToAggMacDistinguisher` and `prfToAggMacMultiDistinguisher` re-query every entry of the
  output batch at verification time, a forger making `signQueries` signing calls and outputting a
  batch of length at most `batchLength` reduces to a PRF distinguisher making at most
  `signQueries + batchLength` queries (`WithinAggMacQueries`, `WithinMultiAggMacQueries`).
* **Query-bounded concrete PRF transfers:** `aggMacEufCma_succWithin_queries`,
  `aggMacMultiEufCma_succWithin_multiPrf_queries`, and `aggMacMultiEufCma_succWithin_queries`
  transfer `Game.IndistinguishableWithin` over `Game.WithinQueries` to `Game.SuccWithin` over
  `WithinAggMacQueries` / `WithinMultiAggMacQueries` with additive guessing floor `1 / 2 ^ n`
  (and factor `t` over single-key PRF hybrids).
* **Resource model caveat (`#4088`, `#5285`, `#5293`, `#640`):** `WithinAggMacQueries`,
  `WithinMultiAggMacQueries`, and `Game.WithinQueries` bound oracle queries and output batch
  length without bounding Turing-machine runtime or finite-control description size, so any
  length-preserving `n`-bit-key PRF already has distinguishing error `≥ 1 - 2 ^ (-n)` at `2`
  queries. Non-trivial positive instantiations under query budgets are information-theoretic
  `(Q + L)`-wise unpredictable families (demonstrated at `Q + L ≤ 1` via `aggXorFamily`). Also, as
  in `Security.lean`, all games here are restricted to fixed-width words, list batches under
  `hasOddFreshEntry`, constant sender counts `t`, and signing-only access—distinct from Definition 2
  and Theorem 1 of [KatzLindell2008] (pp. 4–6 of the full version).
* **Boundary collapses & exact `1 / 2 ^ n` floor:** `batchLength = 0` gives exact `0` forgery
  probability for every function family and signing budget, `t = 0` gives exact `0` forgery
  probability for every budget, and `zeroGuessForger` achieves exact `1 / 2 ^ n` against an ideal
  random function at budget `⟨0, 1⟩`.
* **Sharp `⟨0, 1⟩` vs `⟨1, 1⟩` separation (`aggXorFamily`):** The polynomial-time,
  length-preserving XOR family `aggXorFamily key msg = List.zipWith xor key msg` is
  indistinguishable from a random function with exact `0` error at `≤ 1` query, yielding tight
  concrete `1 / 2 ^ n` security at budget `⟨0, 1⟩` for both single-key (`< 1` for `n ≥ 1`) and
  arbitrary `t`-sender games, while `1`-signing-query key recovery (`oneQueryXorForger`,
  `oneQueryMultiXorForger`) breaks `aggXorFamily` with probability `1` at budget `⟨1, 1⟩` (for
  `n ≥ 1` and `0 < t`) and refutes both `AggMacEUFCMA` and `AggMacMultiEUFCMA`.

## Main definitions

* `Cslib.Crypto.AggregateMAC.AggMacQueryBudget`: separated signing-query and output-batch budgets.
* `Cslib.Crypto.AggregateMAC.WithinAggMacQueries`,
  `Cslib.Crypto.AggregateMAC.WithinMultiAggMacQueries`: concrete forgery admissibility predicates.
* `Cslib.Crypto.AggregateMAC.zeroGuessForger`, `Cslib.Crypto.AggregateMAC.aggXorFamily`,
  `Cslib.Crypto.AggregateMAC.oneQueryXorForger`,
  `Cslib.Crypto.AggregateMAC.oneQueryMultiXorForger`: concrete ideal-tightness witness,
  one-query-PRF key-XOR family, and `(1, 1)`-query key-recovery forgers.

## Main results

* `Cslib.Crypto.AggregateMAC.isQueryBounded_prfToAggMacDistinguisher_of_within`,
  `Cslib.Crypto.AggregateMAC.isQueryBounded_prfToAggMacMultiDistinguisher_of_within`:
  `signQueries + batchLength` PRF query bounds.
* `Cslib.Crypto.AggregateMAC.aggMacEufCma_succWithin_queries`,
  `Cslib.Crypto.AggregateMAC.aggMacMultiEufCma_succWithin_multiPrf_queries`,
  `Cslib.Crypto.AggregateMAC.aggMacMultiEufCma_succWithin_queries`: concrete query-bounded
  `Game.SuccWithin` transfers.
* `Cslib.Crypto.AggregateMAC.succProbability_aggMacEufCmaGame_eq_zero_of_batchLength_zero`,
  `Cslib.Crypto.AggregateMAC.aggMacMultiEufCma_zero_succWithin`,
  `Cslib.Crypto.AggregateMAC.succProbability_prfIdealGame_zeroGuessForger_eq`: zero-batch and
  zero-sender collapses plus exact `1 / 2 ^ n` ideal tightness.
* `Cslib.Crypto.AggregateMAC.prf_aggXorFamily_indistinguishableWithin_oneQuery`,
  `Cslib.Crypto.AggregateMAC.aggMacEufCma_aggXorFamily_zeroOne_succWithin`,
  `Cslib.Crypto.AggregateMAC.aggMacMultiEufCma_aggXorFamily_zeroOne_succWithin`,
  `Cslib.Crypto.AggregateMAC.succProbability_aggMacEufCmaGame_oneQueryXorForger`,
  `Cslib.Crypto.AggregateMAC.succProbability_aggMacMultiEufCmaGame_oneQueryMultiXorForger`,
  `Cslib.Crypto.AggregateMAC.not_aggMacEufCma_succWithin_aggXorFamily`,
  `Cslib.Crypto.AggregateMAC.not_aggMacMultiEufCma_succWithin_aggXorFamily`,
  `Cslib.Crypto.AggregateMAC.not_aggMacEufCma_aggXorFamily`,
  `Cslib.Crypto.AggregateMAC.not_aggMacMultiEufCma_aggXorFamily`: exact `0`-advantage `1`-query
  PRF theorem, tight `⟨0, 1⟩` positive bounds, and sharp `⟨1, 1⟩` / asymptotic breaks.
* `Cslib.Crypto.AggregateMAC.not_aggMacEufCma_succWithin_constZero`,
  `Cslib.Crypto.AggregateMAC.not_aggMacMultiEufCma_succWithin_constZero`: concrete `⟨0, 1⟩`
  non-vacuity refutations for `constZero`.

## References

* [KatzLindell2008]: Jonathan Katz and Yehuda Lindell, *Aggregate Message Authentication Codes*,
  CT-RSA 2008 (full version: Section 3, p. 5 PRF example and Construction 1, p. 6).
-/

public section

namespace Cslib.Crypto.AggregateMAC

open Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Primitives.AggregateMAC
open scoped ENNReal NNReal

/-! ### Concrete query-budget records and admissibility predicates -/

/-- Concrete resource budget for XOR aggregate-MAC forgers, separating signing queries from the
maximum length of the candidate forgery's batch (each entry of which triggers a verification
query in `prfToAggMacDistinguisher` / `prfToAggMacMultiDistinguisher`). -/
structure AggMacQueryBudget where
  /-- Maximum number of signing-oracle queries made by `adversary n []`. -/
  signQueries : ℕ
  /-- Maximum `batch.length` among candidate forgeries in `(adversary n []).support`. -/
  batchLength : ℕ
  deriving DecidableEq

/-- Concrete query- and batch-length admissibility for a single-key `AggMacForger` on empty
auxiliary input `[]`. -/
@[expose] def WithinAggMacQueries (n : ℕ) (r : AggMacQueryBudget)
    (adversary : AggMacForger) : Prop :=
  (adversary n []).IsQueryBounded r.signQueries ∧
    ∀ f ∈ (adversary n []).support, f.batch.length ≤ r.batchLength

/-- Concrete query- and batch-length admissibility for a `t`-sender `MultiAggMacForger t` on
empty auxiliary input `[]`. -/
@[expose] def WithinMultiAggMacQueries (t n : ℕ) (r : AggMacQueryBudget)
    (adversary : MultiAggMacForger t) : Prop :=
  (adversary n []).IsQueryBounded r.signQueries ∧
    ∀ f ∈ (adversary n []).support, f.batch.length ≤ r.batchLength

/-- Monotonicity of `WithinAggMacQueries` in both signing queries and batch length. -/
theorem WithinAggMacQueries.mono {n : ℕ} {r₁ r₂ : AggMacQueryBudget}
    (hq : r₁.signQueries ≤ r₂.signQueries) (hL : r₁.batchLength ≤ r₂.batchLength)
    {adversary : AggMacForger} (h : WithinAggMacQueries n r₁ adversary) :
    WithinAggMacQueries n r₂ adversary :=
  ⟨h.1.mono hq, fun f hf => (h.2 f hf).trans hL⟩

/-- Monotonicity of `WithinMultiAggMacQueries` in both signing queries and batch length. -/
theorem WithinMultiAggMacQueries.mono {t n : ℕ} {r₁ r₂ : AggMacQueryBudget}
    (hq : r₁.signQueries ≤ r₂.signQueries) (hL : r₁.batchLength ≤ r₂.batchLength)
    {adversary : MultiAggMacForger t} (h : WithinMultiAggMacQueries t n r₁ adversary) :
    WithinMultiAggMacQueries t n r₂ adversary :=
  ⟨h.1.mono hq, fun f hf => (h.2 f hf).trans hL⟩

/-- `WithinAggMacQueries n r` bounds `prfToAggMacDistinguisher adversary n []` by
`r.signQueries + r.batchLength` PRF queries. -/
theorem isQueryBounded_prfToAggMacDistinguisher_of_within {n : ℕ} {r : AggMacQueryBudget}
    {adversary : AggMacForger} (h : WithinAggMacQueries n r adversary) :
    (prfToAggMacDistinguisher adversary n []).IsQueryBounded (r.signQueries + r.batchLength) :=
  isQueryBounded_prfToAggMacDistinguisher h.1 h.2

/-- `WithinMultiAggMacQueries t n r` bounds `prfToAggMacMultiDistinguisher t adversary n []` by
`r.signQueries + r.batchLength` multi-key PRF queries. -/
theorem isQueryBounded_prfToAggMacMultiDistinguisher_of_within {t n : ℕ} {r : AggMacQueryBudget}
    {adversary : MultiAggMacForger t} (h : WithinMultiAggMacQueries t n r adversary) :
    (prfToAggMacMultiDistinguisher t adversary n []).IsQueryBounded
      (r.signQueries + r.batchLength) :=
  isQueryBounded_prfToAggMacMultiDistinguisher h.1 h.2

/-! ### Query-bounded concrete PRF-to-AggMac transfers -/

/-- **Single-key query-bounded concrete security transfer:** if `family` is `(Game.WithinQueries,
εPRF)`-indistinguishable from a random function, then every forger within `AggMacQueryBudget`
`r` succeeds in `aggMacEufCmaGame` with probability at most
`εPRF n (r.signQueries + r.batchLength) + 1 / 2 ^ n`.

Because `Game.WithinQueries` leaves runtime and description size unbounded (`#5285`), small `εPRF`
requires an information-theoretic `(r.signQueries + r.batchLength)`-wise unpredictable family. -/
theorem aggMacEufCma_succWithin_queries {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {εPRF : ℕ → ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prfRealGame id family D n))
      (fun D n => ProbComp.eval (prfIdealGame id id D n))
      Game.WithinQueries εPRF) :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval (aggMacEufCmaGame family adversary n))
      WithinAggMacQueries
      (fun n r => εPRF n (r.signQueries + r.batchLength) + 1 / 2 ^ n) := by
  intro n r adversary hw
  have hred := hPRF n (r.signQueries + r.batchLength) (prfToAggMacDistinguisher adversary)
    (isQueryBounded_prfToAggMacDistinguisher_of_within hw)
  exact (succProbability_aggMacEufCmaGame_le hlen adversary n).trans (add_le_add hred le_rfl)

private theorem succProbability_aggMacMultiEufCmaGame_le_prfMulti
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (t : ℕ) (adversary : MultiAggMacForger t) (n : ℕ) :
    Game.succProbability (ProbComp.eval (aggMacMultiEufCmaGame family t adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfMultiRealGame family t (prfToAggMacMultiDistinguisher t adversary) n))
        (ProbComp.eval (prfMultiIdealGame t (prfToAggMacMultiDistinguisher t adversary) n)) +
        1 / 2 ^ n := by
  rw [← eval_prfMultiRealGame_prfToAggMacMultiDistinguisher hlen t adversary n]
  have h := Game.advantage_triangle
    (ProbComp.eval (prfMultiRealGame family t (prfToAggMacMultiDistinguisher t adversary) n))
    (ProbComp.eval (prfMultiIdealGame t (prfToAggMacMultiDistinguisher t adversary) n))
    (PMF.pure false)
  rw [Game.advantage_pure_false, Game.advantage_pure_false] at h
  exact h.trans (add_le_add le_rfl
    (succProbability_prfMultiIdealGame_prfToAggMacMultiDistinguisher_le t adversary n))

/-- **Multi-sender query-bounded concrete security transfer from a multi-key PRF bound:** if `t`
keyed copies of `family` are `(Game.WithinQueries, εMulti)`-indistinguishable from `t` independent
random functions, then every `t`-sender forger within `AggMacQueryBudget` `r` succeeds in
`aggMacMultiEufCmaGame` with probability at most
`εMulti n (r.signQueries + r.batchLength) + 1 / 2 ^ n`. -/
theorem aggMacMultiEufCma_succWithin_multiPrf_queries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (t : ℕ) {εMulti : ℕ → ℕ → ℝ≥0}
    (hMulti : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prfMultiRealGame family t D n))
      (fun D n => ProbComp.eval (prfMultiIdealGame t D n))
      Game.WithinQueries εMulti) :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval (aggMacMultiEufCmaGame family t adversary n))
      (WithinMultiAggMacQueries t)
      (fun n r => εMulti n (r.signQueries + r.batchLength) + 1 / 2 ^ n) := by
  intro n r adversary hw
  have hred := hMulti n (r.signQueries + r.batchLength) (prfToAggMacMultiDistinguisher t adversary)
    (isQueryBounded_prfToAggMacMultiDistinguisher_of_within hw)
  exact (succProbability_aggMacMultiEufCmaGame_le_prfMulti hlen t adversary n).trans
    (add_le_add hred le_rfl)

/-- **Multi-sender query-bounded concrete security transfer via `t`-key PRF hybrids:** from a
single-key `(Game.WithinQueries, εPRF)` PRF bound on `family`, every `t`-sender forger within
`AggMacQueryBudget` `r` succeeds in `aggMacMultiEufCmaGame` with probability at most
`t * εPRF n (r.signQueries + r.batchLength) + 1 / 2 ^ n`. -/
theorem aggMacMultiEufCma_succWithin_queries {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (t : ℕ) {εPRF : ℕ → ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prfRealGame id family D n))
      (fun D n => ProbComp.eval (prfIdealGame id id D n))
      Game.WithinQueries εPRF) :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval (aggMacMultiEufCmaGame family t adversary n))
      (WithinMultiAggMacQueries t)
      (fun n r => t * εPRF n (r.signQueries + r.batchLength) + 1 / 2 ^ n) := by
  refine aggMacMultiEufCma_succWithin_multiPrf_queries hlen t
    (εMulti := fun n q => t * εPRF n q) fun n q D hq => ?_
  refine (advantage_prfMultiRealGame_prfMultiIdealGame_le hlen D n).trans ?_
  calc ∑ j ∈ Finset.range t,
        Game.advantage (ProbComp.eval (prfRealGame id family (prfMultiReduction family t j D) n))
          (ProbComp.eval (prfIdealGame id id (prfMultiReduction family t j D) n))
      ≤ ∑ _j ∈ Finset.range t, εPRF n q :=
        Finset.sum_le_sum fun j _ =>
          hPRF n q _ (isQueryBounded_prfMultiReduction family t j n q D [] hq)
    _ = t * εPRF n q := by simp

/-! ### Boundary collapses (`batchLength = 0`, `t = 0`) and ideal `1 / 2 ^ n` tightness -/

private theorem mem_support_eval_run_interpret_first {K α σ : Type}
    (handler : (K × List Bool) → StateT σ ProbComp (List Bool))
    (prog : FunctionOracleComp K α) (s₀ : σ) {out : α × σ}
    (hmem : out ∈ (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) handler)
      prog).run s₀)).support) :
    out.1 ∈ prog.support := by
  induction prog using OracleComp.induction generalizing s₀ with
  | pure a =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hmem
    subst hmem
    simp [OracleComp.support]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind] at hmem ⊢
    rcases q with k | req
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, StateT.run_lift, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
      obtain ⟨⟨a, s₁⟩, ⟨x, -, ha⟩, hrest⟩ := hmem
      obtain ⟨rfl, rfl⟩ := ha
      exact OracleComp.mem_supportWith_bind_iff.mpr ⟨_, by simp, ih _ _ hrest⟩
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
      obtain ⟨⟨r, s₁⟩, _, hrest⟩ := hmem
      exact OracleComp.mem_supportWith_bind_iff.mpr ⟨r, by simp, ih r s₁ hrest⟩

/-- Any single-key forger restricted to empty batches (`batchLength = 0`) has exact forgery
probability `0` for every function family and every signing-query budget. -/
theorem succProbability_aggMacEufCmaGame_eq_zero_of_batchLength_zero
    (family : List Bool → List Bool → List Bool) {n q : ℕ} {adversary : AggMacForger}
    (hw : WithinAggMacQueries n ⟨q, 0⟩ adversary) :
    Game.succProbability (ProbComp.eval (aggMacEufCmaGame family adversary n)) = 0 := by
  have hev : ProbComp.eval (aggMacEufCmaGame family adversary n) = PMF.pure false := by
    simp only [aggMacEufCmaGame, ProbComp.eval_bind, ProbComp.eval_pure]
    have hinner : ∀ key : List Bool,
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (macSigningOracleOn (fun n msg => msg.length == n) (prfOracle family n) n key))
          (adversary n [])).run [])).bind
            (fun x => PMF.pure (aggMacVerifyWord family n key x.1 &&
              hasOddFreshEntry x.2 x.1.batch)) = PMF.pure false := by
      intro key
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun x hx => ?_).trans
        (PMF.bind_const _ (PMF.pure false))
      have hlen : x.1.batch.length ≤ 0 := hw.2 x.1 (mem_support_eval_run_interpret_first _ _ [] hx)
      rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)]
      simp [hasOddFreshEntry]
    simp_rw [hinner, PMF.bind_const]
  simp [hev, Game.succProbability]

/-- Zero-sender concrete collapse: for `t = 0` senders, `aggMacMultiEufCmaGame family 0` has
exact `0` forgery probability for every function family and every concrete resource predicate. -/
theorem aggMacMultiEufCma_zero_succWithin (family : List Bool → List Bool → List Bool)
    {Resource : Type*} (Within : ℕ → Resource → MultiAggMacForger 0 → Prop) :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval (aggMacMultiEufCmaGame family 0 adversary n))
      Within (fun _ _ => 0) := by
  intro n _ adversary _
  have hev : ProbComp.eval (aggMacMultiEufCmaGame family 0 adversary n) = PMF.pure false := by
    simp only [aggMacMultiEufCmaGame, ProbComp.eval_bind, ProbComp.eval_pure]
    have hfalse : ∀ x : AggMacForgery (Entry (Fin 0) (List Bool)) ×
        List (Entry (Fin 0) (List Bool)), hasOddFreshEntry x.2 x.1.batch = false := by
      rintro ⟨⟨batch, _⟩, _⟩
      cases batch with
      | nil => simp [hasOddFreshEntry]
      | cons e _ => exact Fin.elim0 e.key
    have hinner : ∀ keys : List Bool,
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (aggMacMultiSigningOracle family n keys))
          (adversary n [])).run [])).bind
            (fun x => PMF.pure (aggMacMultiVerifyWord family n keys x.1 &&
              hasOddFreshEntry x.2 x.1.batch)) = PMF.pure false := by
      intro keys
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun x _ => ?_).trans
        (PMF.bind_const _ (PMF.pure false))
      simp [hfalse x]
    simp_rw [hinner, PMF.bind_const]
  simp [hev, Game.succProbability]

/-- Zero-query singleton forgery guess returning `⟨[0ⁿ], 0ⁿ⟩` with no signing calls. -/
def zeroGuessForger : AggMacForger :=
  fun n _ => pure ⟨[List.replicate n false], List.replicate n false⟩

/-- `zeroGuessForger` meets the `⟨0, 1⟩` budget (`0` signing queries, batch length `1`). -/
theorem withinAggMacQueries_zeroGuessForger (n : ℕ) :
    WithinAggMacQueries n ⟨0, 1⟩ zeroGuessForger := by
  refine ⟨.pure _ 0, fun f hf => ?_⟩
  simp only [zeroGuessForger, OracleComp.support, OracleComp.supportWith_pure,
    Set.mem_singleton_iff] at hf
  subst hf
  simp

/-- `zeroGuessForger` is strict oracle PPT. -/
theorem isOraclePPT_zeroGuessForger : IsOraclePPT encAggForgery zeroGuessForger := by
  realize_ppt [zeroGuessForger]

private theorem xor_zero_eq_self (key : List Bool) :
    List.zipWith xor key (List.replicate key.length false) = key := by
  refine List.ext_getElem (by simp) fun i _ hi => ?_
  simp

private theorem listXor_singleton_of_length {n : ℕ} {tag : List Bool} (htag : tag.length = n) :
    Cslib.BitString.listXor n [tag] = tag := by
  have hof : List.ofFn (BitString.ofList n tag) = tag := BitString.ofFn_ofList htag
  have heq : [tag] = List.ofFn (fun _ : Fin 1 => List.ofFn (BitString.ofList n tag)) := by
    simp [hof]
  rw [heq, Cslib.BitString.listXor_eq_ofFn_sum, Fin.sum_univ_one, BitString.ofList_ofFn]
  exact hof

/-! ### Non-trivial `1`-query `aggXorFamily` security and `(1, 1)`-query separation -/

/-- Key-XOR function family `aggXorFamily key msg = List.zipWith xor key msg`. -/
@[expose] def aggXorFamily (key msg : List Bool) : List Bool :=
  List.zipWith xor key msg

/-- `aggXorFamily` preserves lengths when `query.length = key.length`. -/
theorem length_aggXorFamily (key query : List Bool) (h : query.length = key.length) :
    (aggXorFamily key query).length = key.length := by
  simp [aggXorFamily, h]

/-- `aggXorFamily` is computable in plain polynomial time. -/
theorem computableInPolyTime_aggXorFamily :
    ComputableInPolyTime (fun p : List Bool × List Bool => aggXorFamily p.1 p.2)
      (encProd encBits encBits) encBits := by
  realize_ppt [aggXorFamily]

/-- **Exact `0`-advantage `1`-query PRF theorem for `aggXorFamily`:** every distinguisher making
at most `1` external query has exact `0` distinguishing advantage between `aggXorFamily` and a
uniform random function. -/
theorem prf_aggXorFamily_indistinguishableWithin_oneQuery :
    Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prfRealGame id aggXorFamily D n))
      (fun D n => ProbComp.eval (prfIdealGame id id D n))
      (fun n q D => q ≤ 1 ∧ Game.WithinQueries n q D) (fun _ _ => 0) := by
  rw [show aggXorFamily = List.zipWith xor from rfl]
  exact PRF.prf_zipWithXor_indistinguishableWithin_oneQuery id (fun _ => le_rfl)

/-- **Exact `1 / 2 ^ n` ideal guessing tightness:** against an ideal random function (and
equally against `aggXorFamily`), the `0`-query forger `zeroGuessForger` succeeds with probability
**exactly** `1 / 2 ^ n`, matching `succProbability_prfIdealGame_prfToAggMacDistinguisher_le` even
at budget `⟨0, 1⟩`. -/
theorem succProbability_prfIdealGame_zeroGuessForger_eq (n : ℕ) :
    Game.succProbability
        (ProbComp.eval (prfIdealGame id id (prfToAggMacDistinguisher zeroGuessForger) n)) =
      1 / 2 ^ n := by
  have heq_real :
      ProbComp.eval (prfIdealGame id id (prfToAggMacDistinguisher zeroGuessForger) n) =
        ProbComp.eval (aggMacEufCmaGame aggXorFamily zeroGuessForger n) := by
    rw [← eval_prfRealGame_prfToAggMacDistinguisher length_aggXorFamily zeroGuessForger n]
    simp only [prfRealGame, prfIdealGame, id_eq, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_uniform]
    symm
    rw [show aggXorFamily = List.zipWith xor from rfl]
    exact PRF.eval_prfRealGame_zipWithXor_eq_ideal id le_rfl
      (prfToAggMacDistinguisher zeroGuessForger n [])
      (isQueryBounded_prfToAggMacDistinguisher_of_within (withinAggMacQueries_zeroGuessForger n))
  have heval_game : ProbComp.eval (aggMacEufCmaGame aggXorFamily zeroGuessForger n) =
      (PMF.uniformOfFintype (BitString n)).map (fun v => decide (v = 0)) := by
    simp only [aggMacEufCmaGame, zeroGuessForger, OracleComp.interpret_pure, StateT.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, BitString.eval_sampleList]
    have hinner : (BitString.uniformList n).bind (fun key => PMF.pure
        (aggMacVerifyWord aggXorFamily n key ⟨[List.replicate n false], List.replicate n false⟩ &&
          hasOddFreshEntry [] [List.replicate n false])) =
        (BitString.uniformList n).map (fun key => decide (BitString.ofList n key = 0)) := by
      refine PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
      have hk := BitString.length_of_mem_support_uniformList hkey
      have hq0 : prfOracle aggXorFamily n key (List.replicate n false) = key := by
        simpa only [prfOracle, List.length_replicate, ↓reduceIte, aggXorFamily, hk] using
          xor_zero_eq_self key
      have hxor :
          Cslib.BitString.listXor n [prfOracle aggXorFamily n key (List.replicate n false)] =
            key := by
        rw [hq0]
        exact listXor_singleton_of_length hk
      have hfresh : hasOddFreshEntry [] [List.replicate n false] = true := by
        simp [hasOddFreshEntry]
      have hbeq : (key == List.replicate n false) = decide (BitString.ofList n key = 0) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, decide_eq_true_eq]
        constructor
        · rintro rfl
          ext i
          simp [BitString.ofList, show (0 : Bool) = false from rfl]
        · intro h
          have h' := congrArg List.ofFn h
          rw [BitString.ofFn_ofList hk] at h'
          rw [h']
          exact List.ext_getElem (by simp) fun i _ hi => by simp [show (0 : Bool) = false from rfl]
      simp [aggMacVerifyWord, aggMacVerifyWith, hxor, hfresh, hbeq]
    rw [hinner, ← BitString.uniformList_ofList n, PMF.map_comp]
    rfl
  have hprob : ProbComp.eval (prfIdealGame id id (prfToAggMacDistinguisher zeroGuessForger) n)
      true = (2 ^ n : ℝ≥0∞)⁻¹ := by
    rw [heq_real, heval_game, PMF.map_apply, tsum_fintype]
    rw [Finset.sum_eq_single (0 : BitString n) (fun b _ hb => by simp [eq_comm, hb])
      (fun h0 => absurd (Finset.mem_univ (0 : BitString n)) h0)]
    simp [PMF.uniformOfFintype_apply]
  rw [Game.succProbability, hprob]
  ennreal_to_nnreal
  simp [one_div]

/-- **Positive `(0, 1)`-query concrete security of `aggXorFamily` (single key):** every forger
making `0` signing queries and outputting a batch of length `≤ 1` succeeds in `aggMacEufCmaGame`
with probability at most `1 / 2 ^ n` (non-trivial `< 1` for every `n ≥ 1`, and tight at
`zeroGuessForger`). -/
theorem aggMacEufCma_aggXorFamily_zeroOne_succWithin :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval (aggMacEufCmaGame aggXorFamily adversary n))
      (fun n (_ : Unit) adversary => WithinAggMacQueries n ⟨0, 1⟩ adversary)
      (fun n _ => 1 / 2 ^ n) := by
  intro n _ adversary hw
  have h1 : (prfToAggMacDistinguisher adversary n []).IsQueryBounded 1 := by
    simpa using isQueryBounded_prfToAggMacDistinguisher_of_within hw
  have hadv : Game.advantage
      (ProbComp.eval (prfRealGame id aggXorFamily (prfToAggMacDistinguisher adversary) n))
      (ProbComp.eval (prfIdealGame id id (prfToAggMacDistinguisher adversary) n)) ≤ 0 :=
    prf_aggXorFamily_indistinguishableWithin_oneQuery n 1
      (prfToAggMacDistinguisher adversary) ⟨le_rfl, h1⟩
  exact (succProbability_aggMacEufCmaGame_le length_aggXorFamily adversary n).trans
    ((add_le_add hadv (le_refl (1 / 2 ^ n))).trans_eq (zero_add _))

/-- **Positive `(0, 1)`-query concrete security of `aggXorFamily` (`t` senders):** for arbitrary
sender count `t : ℕ`, every forger making `0` signing queries and outputting a batch of length
`≤ 1` succeeds in `aggMacMultiEufCmaGame` with probability at most `1 / 2 ^ n`. -/
theorem aggMacMultiEufCma_aggXorFamily_zeroOne_succWithin (t : ℕ) :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval (aggMacMultiEufCmaGame aggXorFamily t adversary n))
      (fun n (_ : Unit) adversary => WithinMultiAggMacQueries t n ⟨0, 1⟩ adversary)
      (fun n _ => 1 / 2 ^ n) := by
  intro n _ adversary hw
  have hq : (prfToAggMacMultiDistinguisher t adversary n []).IsQueryBounded 1 := by
    simpa using isQueryBounded_prfToAggMacMultiDistinguisher_of_within hw
  have hadv :
      Game.advantage
        (ProbComp.eval (prfMultiRealGame aggXorFamily t
          (prfToAggMacMultiDistinguisher t adversary) n))
        (ProbComp.eval (prfMultiIdealGame t
          (prfToAggMacMultiDistinguisher t adversary) n)) ≤ 0 := by
    refine (advantage_prfMultiRealGame_prfMultiIdealGame_le length_aggXorFamily _ n).trans ?_
    calc ∑ j ∈ Finset.range t,
          Game.advantage
            (ProbComp.eval (prfRealGame id aggXorFamily
              (prfMultiReduction aggXorFamily t j (prfToAggMacMultiDistinguisher t adversary)) n))
            (ProbComp.eval (prfIdealGame id id
              (prfMultiReduction aggXorFamily t j (prfToAggMacMultiDistinguisher t adversary)) n))
        ≤ ∑ _j ∈ Finset.range t, (0 : ℝ≥0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact prf_aggXorFamily_indistinguishableWithin_oneQuery n 1 _
            ⟨le_rfl, isQueryBounded_prfMultiReduction aggXorFamily t j n 1 _ [] hq⟩
      _ = 0 := by simp
  exact (succProbability_aggMacMultiEufCmaGame_le_prfMulti length_aggXorFamily t adversary n).trans
    ((add_le_add hadv (le_refl (1 / 2 ^ n))).trans_eq (zero_add _))

/-- `1`-signing-query key-recovery forger against `aggXorFamily`: queries `0ⁿ` to recover `key`
and outputs the fresh `1ⁿ` batch with tag `key ⊕ 1ⁿ`. -/
def oneQueryXorForger : AggMacForger := fun n _ => do
  let tag ← List.take n <$> ProbOracleComp.query ((), List.replicate n false)
  pure ⟨[List.replicate n true], List.zipWith xor tag (List.replicate n true)⟩

/-- `1`-signing-query key-recovery forger against `aggXorFamily` on sender channel `⟨0, ht⟩`. -/
def oneQueryMultiXorForger {t : ℕ} (ht : 0 < t) : MultiAggMacForger t := fun n _ => do
  let tag ← List.take n <$> ProbOracleComp.query ((⟨0, ht⟩ : Fin t), List.replicate n false)
  pure ⟨[⟨⟨0, ht⟩, List.replicate n true⟩], List.zipWith xor tag (List.replicate n true)⟩

/-- `oneQueryXorForger` satisfies `WithinAggMacQueries n ⟨1, 1⟩` for every `n`. -/
theorem withinAggMacQueries_oneQueryXorForger (n : ℕ) :
    WithinAggMacQueries n ⟨1, 1⟩ oneQueryXorForger := by
  refine ⟨?_, fun f hf => ?_⟩
  · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query
        (spec := fun _ : Unit × List Bool => List Bool)
        ((), List.replicate n false))).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  · simp only [oneQueryXorForger, OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hf
    rcases hf with ⟨_, _, rfl⟩
    simp

/-- `oneQueryMultiXorForger ht` satisfies `WithinMultiAggMacQueries t n ⟨1, 1⟩` for every `n`. -/
theorem withinMultiAggMacQueries_oneQueryMultiXorForger {t : ℕ} (ht : 0 < t) (n : ℕ) :
    WithinMultiAggMacQueries t n ⟨1, 1⟩ (oneQueryMultiXorForger ht) := by
  refine ⟨?_, fun f hf => ?_⟩
  · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query
        (spec := fun _ : Fin t × List Bool => List Bool)
        ((⟨0, ht⟩ : Fin t), List.replicate n false))).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
  · simp only [oneQueryMultiXorForger, OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hf
    rcases hf with ⟨_, _, rfl⟩
    simp

/-- `oneQueryXorForger` is strict oracle PPT. -/
theorem isOraclePPT_oneQueryXorForger : IsOraclePPT encAggForgery oneQueryXorForger := by
  have hq : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        List.take p.1 <$> ProbOracleComp.query ((), List.replicate p.1 false)) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  realize_ppt [oneQueryXorForger]

/-- `oneQueryMultiXorForger ht` is strict oracle PPT. -/
theorem isOraclePPT_oneQueryMultiXorForger {t : ℕ} (ht : 0 < t) :
    IsOraclePPT (encMultiAggForgery t) (oneQueryMultiXorForger ht) := by
  have hq : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        List.take p.1 <$> ProbOracleComp.query ((⟨0, ht⟩ : Fin t), List.replicate p.1 false)) :=
    IsOraclePPTOn.query_take (⟨0, ht⟩ : Fin t) (by realize_ppt) (by realize_ppt)
  realize_ppt [oneQueryMultiXorForger]

/-- At budget `⟨1, 1⟩`, `oneQueryXorForger` breaks `aggMacEufCmaGame aggXorFamily` with exact
probability `1` for every `n ≥ 1`. -/
theorem succProbability_aggMacEufCmaGame_oneQueryXorForger {n : ℕ} (hn : 0 < n) :
    Game.succProbability (ProbComp.eval (aggMacEufCmaGame aggXorFamily oneQueryXorForger n)) =
      1 := by
  have hev : ProbComp.eval (aggMacEufCmaGame aggXorFamily oneQueryXorForger n) = PMF.pure true := by
    simp only [aggMacEufCmaGame, oneQueryXorForger, OracleComp.interpret_bind,
      OracleComp.interpret_map, ProbOracleComp.interpret_query, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_pure]
    dsimp only [StateT.run, Functor.map, StateT.map, macSigningOracleOn, macChannelSigningOracleOn]
    simp only [List.length_replicate, beq_self_eq_true, ↓reduceIte, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun key hkey => ?_).trans
      (PMF.bind_const _ (PMF.pure true))
    have hk := BitString.length_of_mem_support_uniformList hkey
    have hq0 : (prfOracle aggXorFamily n key (List.replicate n false)).take n = key := by
      have hzip : prfOracle aggXorFamily n key (List.replicate n false) = key := by
        simpa only [prfOracle, List.length_replicate, ↓reduceIte, aggXorFamily, hk] using
          xor_zero_eq_self key
      rw [hzip, List.take_of_length_le hk.le]
    have htagLen : (List.zipWith xor key (List.replicate n true)).length = n := by simp [hk]
    have hxor : Cslib.BitString.listXor n
        [prfOracle aggXorFamily n key (List.replicate n true)] =
        List.zipWith xor key (List.replicate n true) := by
      simpa [prfOracle, aggXorFamily] using listXor_singleton_of_length htagLen
    have hfresh : hasOddFreshEntry [List.replicate n false] [List.replicate n true] = true := by
      simp [hasOddFreshEntry, hn.ne']
    simp [aggMacVerifyWord, aggMacVerifyWith, hq0, htagLen, hxor, hfresh]
  simp [hev, Game.succProbability]

/-- At budget `⟨1, 1⟩`, `oneQueryMultiXorForger ht` breaks `aggMacMultiEufCmaGame aggXorFamily t`
with exact probability `1` for every `0 < t` and every `n ≥ 1`. -/
theorem succProbability_aggMacMultiEufCmaGame_oneQueryMultiXorForger {t n : ℕ} (ht : 0 < t)
    (hn : 0 < n) :
    Game.succProbability
        (ProbComp.eval (aggMacMultiEufCmaGame aggXorFamily t (oneQueryMultiXorForger ht) n)) =
      1 := by
  have hev :
      ProbComp.eval (aggMacMultiEufCmaGame aggXorFamily t (oneQueryMultiXorForger ht) n) =
        PMF.pure true := by
    simp only [aggMacMultiEufCmaGame, oneQueryMultiXorForger, OracleComp.interpret_bind,
      OracleComp.interpret_map, ProbOracleComp.interpret_query, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_pure]
    dsimp only [StateT.run, Functor.map, StateT.map, aggMacMultiSigningOracle,
      macChannelSigningOracleOn]
    simp only [List.length_replicate, beq_self_eq_true, ↓reduceIte, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun keys hkeys => ?_).trans
      (PMF.bind_const _ (PMF.pure true))
    have hkb : (keyBlock n (⟨0, ht⟩ : Fin t).val keys).length = n :=
      length_keyBlock (BitString.length_of_mem_support_uniformList hkeys) ht
    have hq0 : (aggMacMultiTagWord aggXorFamily n keys
        ⟨⟨0, ht⟩, List.replicate n false⟩).take n = keyBlock n (⟨0, ht⟩ : Fin t).val keys := by
      have hzip : aggMacMultiTagWord aggXorFamily n keys ⟨⟨0, ht⟩, List.replicate n false⟩ =
          keyBlock n (⟨0, ht⟩ : Fin t).val keys := by
        simpa only [aggMacMultiTagWord, prfOracle, List.length_replicate, ↓reduceIte,
          aggXorFamily, hkb] using xor_zero_eq_self (keyBlock n (⟨0, ht⟩ : Fin t).val keys)
      rw [hzip, List.take_of_length_le hkb.le]
    have htagLen :
        (List.zipWith xor (keyBlock n (⟨0, ht⟩ : Fin t).val keys)
          (List.replicate n true)).length = n := by
      simp [hkb]
    have hxor : Cslib.BitString.listXor n
        [aggMacMultiTagWord aggXorFamily n keys ⟨⟨0, ht⟩, List.replicate n true⟩] =
        List.zipWith xor (keyBlock n (⟨0, ht⟩ : Fin t).val keys) (List.replicate n true) := by
      simpa [aggMacMultiTagWord, prfOracle, aggXorFamily] using listXor_singleton_of_length htagLen
    have hfresh : hasOddFreshEntry [Entry.mk (⟨0, ht⟩ : Fin t) (List.replicate n false)]
        [Entry.mk (⟨0, ht⟩ : Fin t) (List.replicate n true)] = true := by
      simp [hasOddFreshEntry, hn.ne']
    simp [aggMacMultiVerifyWord, aggMacVerifyWith, hq0, htagLen, hxor, hfresh]
  simp [hev, Game.succProbability]

/-- **Concrete `⟨1, 1⟩` separation for `aggXorFamily` (single key):** while `⟨0, 1⟩`-bounded
forgers succeed with probability at most `1 / 2 ^ n`, any `Game.SuccWithin` bound strictly below
`1` at `(n, ⟨1, 1⟩)` (`n ≥ 1`) fails. -/
theorem not_aggMacEufCma_succWithin_aggXorFamily {n : ℕ} (hn : 0 < n)
    {ε : ℕ → AggMacQueryBudget → ℝ≥0} (hε : ε n ⟨1, 1⟩ < 1) :
    ¬ Game.SuccWithin (fun adv m => ProbComp.eval (aggMacEufCmaGame aggXorFamily adv m))
        WithinAggMacQueries ε :=
  Game.SuccWithin.not_of_lt n ⟨1, 1⟩ oneQueryXorForger
    (withinAggMacQueries_oneQueryXorForger n)
    (by simpa [succProbability_aggMacEufCmaGame_oneQueryXorForger hn] using hε)

/-- **Concrete `⟨1, 1⟩` separation for `aggXorFamily` (`t` senders):** for every `0 < t` and
`0 < n`, any `Game.SuccWithin` bound strictly below `1` at `(n, ⟨1, 1⟩)` fails. -/
theorem not_aggMacMultiEufCma_succWithin_aggXorFamily {t n : ℕ} (ht : 0 < t) (hn : 0 < n)
    {ε : ℕ → AggMacQueryBudget → ℝ≥0} (hε : ε n ⟨1, 1⟩ < 1) :
    ¬ Game.SuccWithin (fun adv m => ProbComp.eval (aggMacMultiEufCmaGame aggXorFamily t adv m))
        (WithinMultiAggMacQueries t) ε :=
  Game.SuccWithin.not_of_lt n ⟨1, 1⟩ (oneQueryMultiXorForger ht)
    (withinMultiAggMacQueries_oneQueryMultiXorForger ht n)
    (by simpa [succProbability_aggMacMultiEufCmaGame_oneQueryMultiXorForger ht hn] using hε)

/-- `aggXorFamily` is polynomial-time and length-preserving, yet violates `AggMacEUFCMA` via
`oneQueryXorForger`. -/
theorem not_aggMacEufCma_aggXorFamily : ¬ AggMacEUFCMA aggXorFamily := by
  intro heuf
  have hneg := heuf oneQueryXorForger isOraclePPT_oneQueryXorForger
  have h1 : ∀ᶠ n in Filter.atTop,
      (1 : ℝ≥0) ≤ Game.succProbability
        (ProbComp.eval (aggMacEufCmaGame aggXorFamily oneQueryXorForger n)) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn =>
      (succProbability_aggMacEufCmaGame_oneQueryXorForger hn).ge⟩
  have hconst : Negligible (fun _ : ℕ => (1 : ℝ≥0)) := negligible_of_eventually_le hneg h1
  exact not_negligible_const one_ne_zero hconst

/-- For every `0 < t`, `aggXorFamily` violates `AggMacMultiEUFCMA _ t` via
`oneQueryMultiXorForger`. -/
theorem not_aggMacMultiEufCma_aggXorFamily {t : ℕ} (ht : 0 < t) :
    ¬ AggMacMultiEUFCMA aggXorFamily t := by
  intro heuf
  have hneg := heuf (oneQueryMultiXorForger ht) (isOraclePPT_oneQueryMultiXorForger ht)
  have h1 : ∀ᶠ n in Filter.atTop,
      (1 : ℝ≥0) ≤ Game.succProbability
        (ProbComp.eval (aggMacMultiEufCmaGame aggXorFamily t (oneQueryMultiXorForger ht) n)) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn =>
      (succProbability_aggMacMultiEufCmaGame_oneQueryMultiXorForger ht hn).ge⟩
  have hconst : Negligible (fun _ : ℕ => (1 : ℝ≥0)) := negligible_of_eventually_le hneg h1
  exact not_negligible_const one_ne_zero hconst

/-! ### Concrete `⟨0, 1⟩` refutations for the constant-zero family -/

/-- The constant-zero family violates every single-key `Game.SuccWithin WithinAggMacQueries ε`
bound with `ε n ⟨0, 1⟩ < 1` at `zeroGuessForger`. -/
theorem not_aggMacEufCma_succWithin_constZero {n : ℕ} {ε : ℕ → AggMacQueryBudget → ℝ≥0}
    (hε : ε n ⟨0, 1⟩ < 1) :
    ¬ Game.SuccWithin
        (fun adv m => ProbComp.eval
          (aggMacEufCmaGame (fun key _ => List.replicate key.length false) adv m))
        WithinAggMacQueries ε := by
  refine Game.SuccWithin.not_of_lt n ⟨0, 1⟩ zeroGuessForger
    (withinAggMacQueries_zeroGuessForger n) ?_
  have hwin : Game.succProbability (ProbComp.eval
      (aggMacEufCmaGame (fun key _ => List.replicate key.length false) zeroGuessForger n)) = 1 := by
    simp only [aggMacEufCmaGame, zeroGuessForger, OracleComp.interpret_pure, StateT.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, BitString.eval_sampleList]
    have h1 : ∀ key ∈ (BitString.uniformList n).support,
        aggMacVerifyWord (fun key _ => List.replicate key.length false) n key
            ⟨[List.replicate n false], List.replicate n false⟩ &&
          hasOddFreshEntry [] [List.replicate n false] = true := by
      intro key hkey
      have hk := BitString.length_of_mem_support_uniformList hkey
      have hxor : Cslib.BitString.listXor n [List.replicate n false] =
          List.replicate n false :=
        listXor_singleton_of_length List.length_replicate
      simp [aggMacVerifyWord, aggMacVerifyWith, prfOracle, hk, hxor, hasOddFreshEntry]
    have hconst : ((BitString.uniformList n).bind fun key => PMF.pure
        (aggMacVerifyWord (fun key _ => List.replicate key.length false) n key
            ⟨[List.replicate n false], List.replicate n false⟩ &&
          hasOddFreshEntry [] [List.replicate n false])) = PMF.pure true :=
      (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun key hkey =>
        congrArg PMF.pure (h1 key hkey)).trans (PMF.bind_const _ (PMF.pure true))
    rw [hconst]
    simp [Game.succProbability]
  simpa [hwin] using hε

/-- For every `0 < t`, the constant-zero family violates every `t`-sender
`Game.SuccWithin (WithinMultiAggMacQueries t) ε` bound with `ε n ⟨0, 1⟩ < 1`. -/
theorem not_aggMacMultiEufCma_succWithin_constZero {t n : ℕ} (ht : 0 < t)
    {ε : ℕ → AggMacQueryBudget → ℝ≥0} (hε : ε n ⟨0, 1⟩ < 1) :
    ¬ Game.SuccWithin
        (fun adv m => ProbComp.eval
          (aggMacMultiEufCmaGame (fun key _ => List.replicate key.length false) t adv m))
        (WithinMultiAggMacQueries t) ε := by
  let adv : MultiAggMacForger t :=
    fun m _ => pure ⟨[⟨⟨0, ht⟩, List.replicate m false⟩], List.replicate m false⟩
  have hadv : WithinMultiAggMacQueries t n ⟨0, 1⟩ adv := by
    refine ⟨.pure _ 0, fun f hf => ?_⟩
    simp only [adv, OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hf
    subst hf
    simp
  refine Game.SuccWithin.not_of_lt n ⟨0, 1⟩ adv hadv ?_
  have hwin : Game.succProbability (ProbComp.eval
      (aggMacMultiEufCmaGame (fun key _ => List.replicate key.length false) t adv n)) = 1 := by
    simp only [aggMacMultiEufCmaGame, adv, OracleComp.interpret_pure, StateT.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, BitString.eval_sampleList]
    have h1 : ∀ keys ∈ (BitString.uniformList (t * n)).support,
        aggMacMultiVerifyWord (fun key _ => List.replicate key.length false) n keys
            ⟨[⟨⟨0, ht⟩, List.replicate n false⟩], List.replicate n false⟩ &&
          hasOddFreshEntry [] [Entry.mk (⟨0, ht⟩ : Fin t) (List.replicate n false)] = true := by
      intro keys hkeys
      have hkb : (keyBlock n (⟨0, ht⟩ : Fin t).val keys).length = n :=
        length_keyBlock (BitString.length_of_mem_support_uniformList hkeys) ht
      have hxor : Cslib.BitString.listXor n [List.replicate n false] = List.replicate n false :=
        listXor_singleton_of_length List.length_replicate
      simp [aggMacMultiVerifyWord, aggMacVerifyWith, aggMacMultiTagWord, prfOracle, hkb, hxor,
        hasOddFreshEntry]
    have hconst : ((BitString.uniformList (t * n)).bind fun keys => PMF.pure
        (aggMacMultiVerifyWord (fun key _ => List.replicate key.length false) n keys
            ⟨[⟨⟨0, ht⟩, List.replicate n false⟩], List.replicate n false⟩ &&
          hasOddFreshEntry [] [Entry.mk (⟨0, ht⟩ : Fin t) (List.replicate n false)])) =
        PMF.pure true :=
      (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun keys hkeys =>
        congrArg PMF.pure (h1 keys hkeys)).trans (PMF.bind_const _ (PMF.pure true))
    rw [hconst]
    simp [Game.succProbability]
  simpa [hwin] using hε

end Cslib.Crypto.AggregateMAC
