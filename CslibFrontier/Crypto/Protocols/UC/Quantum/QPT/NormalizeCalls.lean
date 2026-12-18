/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.NormalizeDevice
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Closed
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Normalize
import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds
import CslibFrontier.Languages.Probabilistic.Oracle.BatchSamples

/-!
# Native call bounds from a word interpreter

At a reply limit covering the interface, every typed reply can be supplied by the
word interpreter. An elementary gate costs one device request, and a measurement
of a nonempty register costs at least one. Erase empty measurements and group
private draws to bound the total number of native calls, including samples.

## Main results

* `bound_eraseZeroMeasurements` transfers a word query bound to the remaining typed queries.
* `exists_bounded_caller` also counts private draws and preserves the execution law against
  every machine, including with a reference register.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability

variable {ι V α : Type} {L E : ι → Type}

/-- A word-level query budget bounds all external requests after erasing empty measurements. -/
theorem bound_eraseZeroMeasurements (i : WordInterface E) {card : ι → ℕ}
    (lend : ∀ q, L q ≃ Fin (card q)) (pos : WirePos V) (limit : ℕ)
    (fits : ∀ q r, (i.reply q r).length ≤ limit) (p : ProbOracleComp (QPorts V L E) α)
    {n : ℕ} (h : ProbOracleComp.IsQueryBounded (qLowerWith i lend pos limit p) n)
    (he : OracleComp.QueriesSatisfy IsElementaryReq p) :
    ProbOracleComp.IsQueryBounded (eraseZeroMeasurements p) n ∧
      OracleComp.QueriesSatisfy IsElementaryReq (eraseZeroMeasurements p) := by
  induction p using ProbOracleComp.induction generalizing n with
  | pure a => exact ⟨.pure .., .pure _⟩
  | sample_bind j f ih =>
    rw [qLowerWith_bind, qLowerWith_sample] at h
    rw [eraseZeroMeasurements, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
    have step := fun a => ih a (OracleComp.IsCostBounded.liftBind_iff.mp h |>.2 a)
      (OracleComp.QueriesSatisfy.liftBind_iff.mp he |>.2 a)
    exact ⟨OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.zero_le _, fun a => (step a).1⟩,
      OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨trivial, fun a => (step a).2⟩⟩
  | query_bind q f ih =>
    obtain ⟨hq, hf⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp he
    rw [qLowerWith_bind, qLowerWith, ProbOracleComp.simulate_query] at h
    rw [eraseZeroMeasurements, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
    rcases q with ⟨k, w, U | _⟩ | ⟨j, e⟩
    · rw [qLowerQuery, lowerOp_unitary pos w hq] at h
      rw [eraseZeroMeasureQuery]
      obtain ⟨hn, hc⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
      have step := ih () (hc []) (hf ())
      exact ⟨OracleComp.IsCostBounded.liftBind_iff.mpr ⟨hn, fun () => step.1⟩,
        OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨hq, fun () => step.2⟩⟩
    · rw [qLowerQuery, lowerOp] at h
      obtain ⟨hk, hc⟩ := isQueryBounded_after_measureBits _ _ _ h
      cases k with
      | zero =>
        rw [eraseZeroMeasureQuery, pure_bind]
        exact ih Fin.elim0 (hc _) (hf _)
      | succ k =>
        rw [eraseZeroMeasureQuery]
        have step := fun a => ih a ((hc a).mono (show n - (k + 1) ≤ n - 1 by omega)) (hf a)
        exact ⟨OracleComp.IsCostBounded.liftBind_iff.mpr ⟨show 1 ≤ n by omega, fun a => (step a).1⟩,
          OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨hq, fun a => (step a).2⟩⟩
    · rw [eraseZeroMeasureQuery]
      obtain ⟨hn, hc⟩ := isQueryBounded_after_qLowerPort i lend pos limit j e
        (fun r => qLowerWith i lend pos limit (f r)) h
      have step (a : E j) := by
        have ha := hc a
        rw [normalizeImportedReply_eq i (fits j a)] at ha
        exact ih a ha (hf a)
      exact ⟨OracleComp.IsCostBounded.liftBind_iff.mpr ⟨hn, fun a => (step a).1⟩,
        OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨hq, fun a => (step a).2⟩⟩

/-- With a word budget of `n`, one representative uses at most `2 * n + 1` native calls,
counting private draws. It agrees with the caller against every typed machine, including
when the initial device state is entangled with a reference. At the word level it agrees
at every reply limit, so the original interpreter can implement it at every limit. -/
theorem exists_bounded_caller [Wires V] (i : WordInterface E) {card : ι → ℕ}
    (lend : ∀ q, L q ≃ Fin (card q)) (pos : WirePos V) (limit : ℕ)
    (fits : ∀ q r, (i.reply q r).length ≤ limit) (p : ProbOracleComp (QPorts V L E) α)
    {n : ℕ} (h : ProbOracleComp.IsQueryBounded (qLowerWith i lend pos limit p) n)
    (he : OracleComp.QueriesSatisfy IsElementaryReq p) :
    ∃ t : ProbOracleComp (QPorts V L E) α, OracleComp.IsQueryBounded t (2 * n + 1) ∧
      OracleComp.QueriesSatisfy IsElementaryReq t ∧
      (∀ (b : ℕ) (σ : Type)
        (H : (DeviceOperation ⊕ i.Channel) × List Bool → StateT σ PMF (List Bool)) (s : σ),
        ProbOracleComp.runWith H (qLowerWith i lend pos b t) s =
          ProbOracleComp.runWith H (qLowerWith i lend pos b p) s) ∧
      ∀ (O : Type) [Wires O] (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty L E)
        (Ref : Type) [Fintype Ref] [DecidableEq Ref]
        (ρ : DeviceState (Wires.card V) Ref Unit), M.run t ρ = M.run p ρ := by
  obtain ⟨hb, hok⟩ := bound_eraseZeroMeasurements i lend pos limit fits p h he
  obtain ⟨t, ht, hgate, eq⟩ := ProbOracleComp.exists_batched_samples IsElementaryReq
    (fun _ => trivial) _ hb hok
  refine ⟨t, ht, hgate, ?_, ?_⟩
  · intro b σ H s
    conv => rhs; rw [← qLowerWith_eraseZeroMeasurements i lend pos b p]
    rw [qLowerWith, qLowerWith, ProbOracleComp.runWith_simulate,
      ProbOracleComp.runWith_simulate, eq]
  · intro O _ M Ref _ _ ρ
    rw [QMachine.run_eq_closedCall, QMachine.run_eq_closedCall]
    refine congrArg _ (funext fun st => ?_)
    rw [eq, runWith_eraseZeroMeasurements]
    intro w s
    rw [QMachine.closedCall_inl]
    change PMF.map (fun x => (x.1, s.1, x.2))
      (s.2.measure (fun x => x ∘ (w.trans Function.Embedding.inl).trans
        (Wires.equiv (W := V ⊕ O)).toEmbedding)) = _
    rw [measure_eq_pure_of_subsingleton _ (Fin.elim0 : Fin 0 → Bool) s.2, PMF.pure_map]

end Cslib.Crypto.Protocols.UC.Quantum
