/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.UniformRelabel

/-!
# Batching private samples between external queries

Between two oracle queries, private draws form a finite probability tree. A single
uniform draw can select the first branch and supply a seed for each possible continuation.
Keeping the seed for the selected branch preserves the joint law of the output and
the final oracle state for every stateful handler.

The bound counts calls, including private draws. It gives no bound on the bit length of
the joint seed or the time needed to sample it.

## Main results

* `exists_batched_samples` replaces a program making at most `n` external calls by one making
  at most `2 * n + 1` calls in total.
-/

public section

namespace Cslib.ProbOracleComp

open Probability

variable {ι α : Type} {spec : ι → Type}

private theorem splitSeed (j : ℕ) (r : Fin (j + 1) → ℕ) :
    ∃ (m : ℕ) (e : Fin (m + 1) → Fin (j + 1) × (∀ i, Fin (r i + 1))),
      ∀ {β : Type} (f : ∀ i, Fin (r i + 1) → PMF β),
        (PMF.uniformOfFintype (Fin (m + 1))).bind (fun x => f (e x).1 ((e x).2 (e x).1)) =
        (PMF.uniformOfFintype (Fin (j + 1))).bind fun i =>
          (PMF.uniformOfFintype (Fin (r i + 1))).bind (f i) := by
  let Ω := Fin (j + 1) × (∀ i, Fin (r i + 1))
  let e := (finCongr (Nat.sub_add_cancel (Fintype.card_pos (α := Ω)))).trans
    (Fintype.equivFin Ω).symm
  refine ⟨_, e, fun {β} f => ?_⟩
  trans (PMF.uniformOfFintype Ω).bind (fun x => f x.1 (x.2 x.1))
  · relabel_uniform e
  rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
  refine congrArg _ (funext fun i => ?_)
  rw [PMF.bind_map, ← PMF.pi_uniformOfFintype]
  change (PMF.pi _).bind (f i ∘ (fun a : ∀ b, Fin (r b + 1) => a i)) = _
  rw [← PMF.bind_map, PMF.pi_map_eval]

private theorem seedForm (ok : ℕ ⊕ ι → Prop) (hs : ∀ i, ok (.inl i))
    (p : ProbOracleComp spec α) {n : ℕ} (h : IsQueryBounded p n)
    (hp : OracleComp.QueriesSatisfy ok p) :
    ∃ (j : ℕ) (f : Fin (j + 1) → ProbOracleComp spec α),
      (∀ i, OracleComp.IsQueryBounded (f i) (2 * n)) ∧
      (∀ i, OracleComp.QueriesSatisfy ok (f i)) ∧
      ∀ (σ : Type) (H : ∀ q, StateT σ PMF (spec q)) (s : σ),
        (PMF.uniformOfFintype (Fin (j + 1))).bind (fun i => runWith H (f i) s) =
          runWith H p s := by
  induction p using ProbOracleComp.induction generalizing n with
  | pure a =>
    exact ⟨0, fun _ => pure a, fun _ => .pure .., fun _ => .pure _, fun _ _ _ => PMF.bind_const ..⟩
  | sample_bind j cont ih =>
    change IsQueryBounded (PFunctor.FreeM.liftBind (.inl j) cont) n at h
    choose r f hb hok he using fun i => ih i (OracleComp.IsCostBounded.liftBind_iff.mp h |>.2 i)
      (OracleComp.QueriesSatisfy.liftBind_iff.mp hp |>.2 i)
    obtain ⟨m, e, hm⟩ := splitSeed j r
    refine ⟨m, fun x => f (e x).1 ((e x).2 (e x).1), fun _ => hb _ _, fun _ => hok _ _,
      fun σ H s => ?_⟩
    rw [runWith_sample_bind, ProbComp.eval_unifFin]
    exact (hm (fun i a => runWith H (f i a) s)).trans
      (congrArg _ (funext fun i => he i σ H s))
  | query_bind q cont ih =>
    change IsQueryBounded (PFunctor.FreeM.liftBind (.inr q) cont) n at h
    obtain ⟨hn, hc⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    obtain ⟨hq, hp⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
    change 1 ≤ n at hn
    choose r f hb hok he using fun a => ih a (n := n - 1) (hc a) (hp a)
    refine ⟨0, fun _ => query q >>= fun a => sample (ProbComp.unifFin (r a)) >>= f a,
      fun _ => ?_, fun _ => ?_, fun σ H s => ?_⟩
    · refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by omega, fun a => ?_⟩
      refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by omega, fun x => ?_⟩
      exact (hb a x).mono (by omega)
    · exact OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨hq, fun a =>
        OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨hs _, hok a⟩⟩
    · rw [PMF.bind_const, runWith_bind, runWith_bind]
      refine congrArg _ (funext fun x => ?_)
      rw [runWith_sample_bind, ProbComp.eval_unifFin, he]

/-- Every randomized oracle program with at most `n` external calls has a representative
with at most `2 * n + 1` total calls, preserving any predicate admitting all private draws. -/
theorem exists_batched_samples (ok : ℕ ⊕ ι → Prop) (hs : ∀ i, ok (.inl i))
    (p : ProbOracleComp spec α) {n : ℕ} (h : IsQueryBounded p n)
    (hp : OracleComp.QueriesSatisfy ok p) :
    ∃ t : ProbOracleComp spec α, OracleComp.IsQueryBounded t (2 * n + 1) ∧
      OracleComp.QueriesSatisfy ok t ∧
      ∀ (σ : Type) (H : ∀ q, StateT σ PMF (spec q)) (s : σ), runWith H t s = runWith H p s := by
  obtain ⟨j, f, hb, hok, he⟩ := seedForm ok hs p h hp
  refine ⟨sample (ProbComp.unifFin j) >>= f, ?_, ?_, fun σ H s => ?_⟩
  · exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by omega, fun i => (hb i).mono (by omega)⟩
  · exact OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨hs _, hok⟩
  · rw [runWith_sample_bind, ProbComp.eval_unifFin, he]

end Cslib.ProbOracleComp
