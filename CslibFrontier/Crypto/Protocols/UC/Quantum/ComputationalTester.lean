/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalDummy
import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalDummyCertificate
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.NormalizeCalls
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial

/-!
# Removing the explicit call bound on strict QPT testers

Private draws and zero-wire measurements cost no external word queries. A polynomial
bound on reply width lets us choose a limit at which to read off a clock for an equivalent
tester. The same strict QPT interpreter still implements it at every reply limit.

## Main results

* `Tester.exists_bounded` gives a single replacement for all native executions.
* `WitnessWith.all_testers` removes the tester clock while keeping the simulator.
* `dummy_of_bounded` also retains the simulator's imported-call bound.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface

variable {n : ℕ} {B : Boundary n} {N N' : Network}

private theorem clock_poly (c d : ℕ) (b : Polynomial ℕ) (z : ℕ → List Bool)
    (hz : PolynomiallyBounded (fun k => (z k).length)) :
    PolynomiallyBounded (fun k =>
      2 * (c * ((encEnvParam ⟨k, b.eval k, z k⟩).length + 1) ^ d) + 1) := by
  change PolynomiallyBounded (fun k =>
    2 * (c * ((encProd encUnary (encProd encUnary encBits)
      (k, b.eval k, z k)).length + 1) ^ d) + 1)
  have unary (a : ℕ) : (encUnary a).length = a := List.length_replicate
  simp only [length_encProd, unary, encBits_apply]
  fun_prop

private noncomputable def replaceAt {ι : Type} {L : ℕ → ι → Type} {E : ι → Type}
    (Z : QEnvironmentOn L E) (k : ℕ)
    (t : List Bool → ProbOracleComp (QPorts (Z.Reg k) (L k) E) Bool) : QEnvironmentOn L E :=
  { Z with prog := Function.update Z.prog k t }

/-- For a fixed QPT tester and polynomial reply width, one call-bounded QPT tester has
the same law in every native execution. The representative is independent of the
protocol, adversary, corruption set and auxiliary input distribution. -/
theorem Tester.exists_bounded (Z : Tester B)
    (hZ : (DepQEnvironmentOn.diagonal Z).IsQPT (B.party.words.sum B.control.words)
      (lendSum B.party.lend B.control.lend))
    (b : Polynomial ℕ) (fits : ∀ k q r,
      ((B.party.words.sum B.control.words).reply k q r).length ≤ b.eval k) :
    ∃ T : Tester B, (DepQEnvironmentOn.diagonal T).IsQPT (B.party.words.sum B.control.words)
        (lendSum B.party.lend B.control.lend) ∧ T.PolyCalls ∧
      ∀ {M : Network} (X : Family B M) (A : Adversary B M) (C : Corruptions n),
        run X A C Z = run X A C T := by
  obtain ⟨pos, htime, he, hzero⟩ := hZ
  obtain ⟨c, d, hclock⟩ := htime.query_bounds
  choose t ht hok hword hrun using fun k z =>
    exists_bounded_caller ((B.party.words.sum B.control.words).atParam k)
      (lendSum B.party.lend B.control.lend k) (pos k) (b.eval k) (fits k)
      (Z k k z) (hclock ⟨k, b.eval k, z⟩).1 (he k z)
  let T : Tester B := fun k => replaceAt (Z k) k (t k)
  have eq (k : ℕ) (z : List Bool) : T k k z = t k z :=
    by simp [T, replaceAt]
  refine ⟨T, ⟨pos, ?_, ?_, hzero⟩, ?_, ?_⟩
  · refine htime.congr ?_
    intro e σ H s
    change _ = ProbOracleComp.runWith H (qLowerWith
      ((B.party.words.sum B.control.words).atParam e.secParam)
      (lendSum B.party.lend B.control.lend e.secParam) (pos e.secParam) e.replyBound
      (T e.secParam e.secParam e.aux)) s
    rw [eq]
    exact (hword e.secParam e.aux e.replyBound σ H s).symm
  · intro k z
    change OracleComp.QueriesSatisfy _ (T k k z)
    rw [eq]
    exact hok k z
  · intro z hz
    obtain ⟨p, hp⟩ := (clock_poly c d b z hz).exists_polynomial_le
    refine ⟨p, fun k => ?_⟩
    rw [eq]
    exact (ht k (z k)).mono (hp k).2
  · intro M X A C
    funext k z
    unfold run qExec
    rw [eq]
    exact (hrun k z _ _ Unit _).symm

/-- On a boundary of polynomial reply width the explicit tester clock in a bounded
witness can be discharged. The same simulator works for all strict QPT testers. -/
theorem WitnessWith.all_testers {w : RoutedPort B N} {w' : RoutedPort B N'}
    {X : Family B N} {F : Family B N'} {A : Adversary B N} {S : Adversary B N'}
    {rel : Run → Run → Prop}
    (h : WitnessWith rel (Profile.bounded w) (Profile.importBounded w') X F A S)
    (b : Polynomial ℕ) (fits : ∀ k q r,
      ((B.party.words.sum B.control.words).reply k q r).length ≤ b.eval k) :
    WitnessWith rel (Profile.all w) (Profile.all w') X F A S := by
  refine h.transport ⟨h.eligible.1, trivial⟩ (fun _ _ hz => hz) ?_
  intro C Z hz
  obtain ⟨T, ht, hcalls, heq⟩ := Tester.exists_bounded Z hz.1 b fits
  exact ⟨C, T, ⟨ht, hcalls⟩, heq X A C, heq F S C⟩

/-- The forwarding adversary makes one port call per activation. Its reply length
is bounded by the cost of normalizing the word returned by that call. -/
theorem Profile.eligible_bounded_dummy (w : RoutedPort B N)
    (hnorm : w.words.UniformNormalization) (hcard : HasLendCard n w.words w.card) :
    (Profile.bounded (B := dummyBoundary w) w).Eligible (dummyAdversary w) := by
  refine ⟨(Profile.eligible_all_dummy w hnorm hcard).1,
    dummyAdversary_replyBounded w hnorm, 1, ?_⟩
  intro k C
  rw [Polynomial.eval_one]
  refine ⟨.pure .., fun q s => ?_⟩
  exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨le_rfl, fun _ => .pure ..⟩

/-- Specialize a bounded emulation to the dummy adversary and remove all additional
tester conditions. Preserve the simulator's imported-call bound for a subsequent lift. -/
theorem dummy_of_bounded {w : RoutedPort B N} {w' : RoutedPort B N'}
    {X : Family B N} {F : Family B N'} {rel : Run → Run → Prop}
    (b : Polynomial ℕ) (fits : ∀ k q r,
      ((B.party.words.sum w.words).reply k q r).length ≤ b.eval k)
    (hnorm : w.words.UniformNormalization) (hcard : HasLendCard n w.words w.card)
    (h : ∀ A, (Profile.bounded (B := dummyBoundary w) w).Eligible A →
      ∃ S, WitnessWith rel
        (Profile.bounded (B := dummyBoundary w) w) (Profile.importBounded (B := dummyBoundary w) w')
        (X.onDummy w) (F.onDummy w) A S) :
    ∃ S, WitnessWith rel
      (Profile.all (B := dummyBoundary w) w) (Profile.all (B := dummyBoundary w) w')
      (X.onDummy w) (F.onDummy w) (dummyAdversary w) S ∧
      ∃ p, Adversary.ImportedCalls (B := dummyBoundary w) (N := N') S p := by
  obtain ⟨S, hs⟩ := h _ (Profile.eligible_bounded_dummy w hnorm hcard)
  exact ⟨S, hs.all_testers b fits, hs.eligible.2.2⟩

end Cslib.Crypto.Protocols.UC.Quantum.Computational
