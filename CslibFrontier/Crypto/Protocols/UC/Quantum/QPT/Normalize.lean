/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Lowering
public import CslibFrontier.Crypto.Protocols.UC.Quantum.MapReply

/-!
# Reply normalization for typed quantum programs

A word handler reads only the prefix of a reply up to its input cap. To transfer its
query bound back to a typed program, first give each typed continuation the decoded
prefix it would have received from lowering. Each resulting port call costs one word
query. If every reply fits, the normalization is the identity.

## Main results

* `isCostBounded_normalizeImports` bounds the number of imported calls at any reply cap.
* `isCostBounded_of_qLowerWith` transfers the bound to the original program when replies fit.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability

variable {ι V α : Type} {LI I : ι → Type}

/-- Decode the prefix of the encoded reply read by the word activation. -/
@[expose] def normalizeImportedReply (iI : WordInterface I) (limit : ℕ) (i : ι) (r : I i) : I i :=
  iI.decodeReply i ((iI.reply i r).take limit)

/-- A reply fitting in the prefix decodes to the original value. -/
theorem normalizeImportedReply_eq (iI : WordInterface I) {limit : ℕ} {i : ι} {r : I i}
    (h : (iI.reply i r).length ≤ limit) :
    normalizeImportedReply iI limit i r = r := by
  rw [normalizeImportedReply, List.take_of_length_le h, iI.decodeReply_reply]

/-- Normalize the replies seen by an activation, independently of the handler's actual state. -/
@[expose] def normalizeImports (iI : WordInterface I) (limit : ℕ)
    (p : ProbOracleComp (QPorts V LI I) α) : ProbOracleComp (QPorts V LI I) α :=
  Extraction.liftReply (normalizeImportedReply iI limit) p

/-- If every port reply fits, the program itself is unchanged. -/
theorem normalizeImports_eq (i : WordInterface I) (limit : ℕ)
    (fits : ∀ q r, (i.reply q r).length ≤ limit) (p : ProbOracleComp (QPorts V LI I) α) :
    normalizeImports i limit p = p := by
  have h : Extraction.replyMap (LE := LI) (WZ := V) (normalizeImportedReply i limit) =
      ProbOracleComp.query (spec := QPorts V LI I) := by
    funext q
    rcases q with op | ⟨j, e⟩
    · rfl
    · rw [Extraction.replyMap, show normalizeImportedReply i limit j = id from
        funext fun r => normalizeImportedReply_eq i (fits j r), id_map]
  rw [normalizeImports, Extraction.liftReply, h, ProbOracleComp.simulate_query_self]

/-- A measurement makes one query per wire. Every bit string can be supplied by the
word oracle, so every continuation fits in the remaining budget. -/
theorem isQueryBounded_after_measureBits {Ch : Type} (k : ℕ) (p : Fin k → ℕ)
    (f : (Fin k → Bool) → FunctionOracleComp (DeviceOperation ⊕ Ch) α) {n : ℕ}
    (h : ProbOracleComp.IsQueryBounded (measureBits k p >>= f) n) :
    k ≤ n ∧ ∀ a, ProbOracleComp.IsQueryBounded (f a) (n - k) := by
  induction k generalizing n with
  | zero =>
    rw [measureBits, pure_bind] at h
    exact ⟨Nat.zero_le _, fun a => by rw [Subsingleton.elim a Fin.elim0]; exact h⟩
  | succ k ih =>
    rw [measureBits, bind_assoc] at h
    have hc := OracleComp.IsCostBounded.liftBind_iff.mp h
    have step (b : Bool) : ProbOracleComp.IsQueryBounded
        (measureBits k (fun i => p i.succ) >>= fun a => f (Fin.cons b a)) (n - 1) := by
      have ht := hc.2 [b]
      simp only [bind_assoc, pure_bind] at ht
      exact ht
    have hn : 1 ≤ n := hc.1
    have hk := (ih _ _ (step false)).1
    refine ⟨by omega, fun a => ?_⟩
    have ha := (ih _ _ (step (a 0))).2 (fun i => a i.succ)
    rw [show Fin.cons (a 0) (fun i => a i.succ) = a from
      funext (Fin.cases rfl (fun _ => rfl)), show n - 1 - k = n - (k + 1) by omega] at ha
    exact ha

/-- A lowered port call spends one word query. The continuation gets the decoded
prefix of the reply, even when the reply does not fit in the activation's input cap. -/
theorem isQueryBounded_after_qLowerPort (iI : WordInterface I) {card : ι → ℕ}
    (lend : ∀ i, LI i ≃ Fin (card i)) (pos : WirePos V) (limit : ℕ) (i : ι) (e : LI i ↪ V)
    (f : I i → FunctionOracleComp (DeviceOperation ⊕ iI.Channel) α) {n : ℕ}
    (h : ProbOracleComp.IsQueryBounded (qLowerQuery iI lend pos limit (.inr ⟨i, e⟩) >>= f) n) :
    1 ≤ n ∧ ∀ r,
      ProbOracleComp.IsQueryBounded (f (normalizeImportedReply iI limit i r)) (n - 1) := by
  change ProbOracleComp.IsQueryBounded (PFunctor.FreeM.liftBind (Sum.inr _)
    (fun w => f (iI.decodeReply i (w.take limit)))) n at h
  obtain ⟨hle, hnext⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
  exact ⟨hle, fun r => hnext (iI.reply i r)⟩

/-- Every path of the reply-normalized program has at most as many imported port calls as the
word-program budget. Device calls are free for the typed port count. -/
theorem isCostBounded_normalizeImports (iI : WordInterface I) {card : ι → ℕ}
    (lend : ∀ i, LI i ≃ Fin (card i)) (pos : WirePos V) (limit : ℕ)
    (p : ProbOracleComp (QPorts V LI I) α) {n : ℕ}
    (h : ProbOracleComp.IsQueryBounded (qLowerWith iI lend pos limit p) n) :
    OracleComp.IsCostBounded (portCost (fun _ => 1)) (normalizeImports iI limit p) n := by
  induction p using ProbOracleComp.induction generalizing n with
  | pure a => exact .pure a n
  | sample_bind j next ih =>
    rw [qLowerWith_bind, qLowerWith_sample] at h
    change OracleComp.IsCostBounded _ (PFunctor.FreeM.liftBind (Sum.inl j)
      (fun a => qLowerWith iI lend pos limit (next a))) n at h
    refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.zero_le n, fun a => ?_⟩
    exact ih a (by simpa [portCost] using (OracleComp.IsCostBounded.liftBind_iff.mp h).2 a)
  | query_bind q next ih =>
    rw [qLowerWith_bind, qLowerWith, ProbOracleComp.simulate_query] at h
    unfold normalizeImports Extraction.liftReply
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
    rcases q with op | ⟨i, e⟩
    · refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.zero_le n, fun a => ?_⟩
      apply ih a
      rcases op with ⟨k, w, U | _⟩
      · cases a
        rw [qLowerQuery, lowerOp] at h
        split at h
        · exact ((OracleComp.IsCostBounded.liftBind_iff.mp h).2 []).mono (Nat.sub_le _ _)
        · exact h
      · rw [qLowerQuery, lowerOp] at h
        exact ((isQueryBounded_after_measureBits _ _ _ h).2 a).mono (Nat.sub_le _ _)
    · obtain ⟨hle, hnext⟩ := isQueryBounded_after_qLowerPort iI lend pos limit i e
        (fun r => qLowerWith iI lend pos limit (next r)) h
      exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨hle, fun r => ih _ (hnext r)⟩

/-- If all replies fit the cap, a word query bound also bounds the original typed
program's port cost. Private samples and device operations have zero port cost. -/
theorem isCostBounded_of_qLowerWith (i : WordInterface I) {card : ι → ℕ}
    (lend : ∀ j, LI j ≃ Fin (card j)) (pos : WirePos V) (limit : ℕ)
    (fits : ∀ j r, (i.reply j r).length ≤ limit) (p : ProbOracleComp (QPorts V LI I) α)
    {n : ℕ} (h : ProbOracleComp.IsQueryBounded (qLowerWith i lend pos limit p) n) :
    OracleComp.IsCostBounded (portCost (fun _ => 1)) p n :=
  normalizeImports_eq i limit fits p ▸ isCostBounded_normalizeImports i lend pos limit p h

end Cslib.Crypto.Protocols.UC.Quantum
