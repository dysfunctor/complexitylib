/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.MachineEquivalence
import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Classical replacement in quantum execution

Closed classical machines that agree on every classical program also agree when lifted for
a quantum caller. Ordinary port calls change only the machine's classical state. Device
operations change only the caller's device state. The proof tracks unnormalized weights on
classical states after each reply. Equal acceptance probabilities for all classical tests
persist through a private sample, a device operation or a port call.

## Main results

* `QMachine.runEq_ofMachine_of_eval_run_eq` lifts exact agreement on all classical Boolean
  programs to arbitrary quantum callers, including those with an entangled reference.
* `QMachine.runEq_comp_ofMachine` commutes lifting with composition at a classical port.
-/

namespace Cslib

open scoped ENNReal
open ProbOracleComp (acceptProbWith acceptProbWith_query_bind acceptProbWith_pure)

private abbrev Kernel {ι : Type} (E : ι → Type) (S : Type) :=
  (q : ι) → S → PMF (E q × S)

private noncomputable def weightAfter {S R : Type} (weight : S → ℝ≥0∞)
    (step : S → PMF (R × S)) (r : R) (next : S) : ℝ≥0∞ :=
  ∑' s, weight s * step s (r, next)

private theorem weighted_bind {S R T : Type} (weight : S → ℝ≥0∞)
    (step : S → PMF (R × T)) (value : R × T → ℝ≥0∞) :
    (∑' s, weight s * ∑' x, step s x * value x) =
      ∑' x, (∑' s, weight s * step s x) * value x := by
  simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, mul_assoc]
  exact tsum_comm

private def SameTests {ι S T : Type} {E : ι → Type} (first : Kernel E S) (second : Kernel E T)
    (w : S → ℝ≥0∞) (v : T → ℝ≥0∞) : Prop :=
  ∀ probe : ProbOracleComp E Bool, (∑' s, w s * acceptProbWith first probe s) =
    ∑' t, v t * acceptProbWith second probe t

private theorem sameTests_after {ι S T : Type} {E : ι → Type} {first : Kernel E S}
    {second : Kernel E T} {w : S → ℝ≥0∞} {v : T → ℝ≥0∞}
    (h : SameTests first second w v) (q : ι) (r : E q) :
    SameTests first second (weightAfter w (first q) r) (weightAfter v (second q) r) := by
  classical
  intro probe
  let next (x : E q) : ProbOracleComp E Bool := if x = r then probe else pure false
  have hr {U : Type} (kernel : Kernel E U) (d : U → ℝ≥0∞) :
      (∑' s, d s * acceptProbWith kernel (ProbOracleComp.query (spec := E) q >>= next) s) =
        ∑' t, weightAfter d (kernel q) r t * acceptProbWith kernel probe t := by
    simp only [acceptProbWith_query_bind, weighted_bind]
    rw [tsum_prod (f := fun x t =>
      (∑' s, d s * kernel q s (x, t)) * acceptProbWith kernel (next x) t)]
    rw [tsum_eq_single r]
    · simp [next, weightAfter]
    · intro x hx
      simp [next, hx, acceptProbWith_pure]
  simpa only [hr] using h (ProbOracleComp.query (spec := E) q >>= next)

end Cslib

namespace Cslib.Crypto.Protocols.UC.Quantum

open _root_.Cslib.Quantum
open scoped ENNReal
open ProbOracleComp (acceptProbWith acceptProbWith_query_bind acceptProbWith_pure)

namespace QMachine

variable {ι : Type} {L E : ι → Type}

private noncomputable abbrev classicalKernel (M : Machine OracleSpec.empty E) : Kernel E M.State :=
  fun q s => Machine.closeEval ((M.handle q).run s)

private theorem closedCall_ofMachine {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (M : Machine OracleSpec.empty E) (q : ι) (e : L q ↪ W)
    (s : M.State × DeviceState (Wires.card (W ⊕ Empty)) Ref Unit) :
    closedCall (ofMachine (fun _ => Empty) L M) W Ref (.inr ⟨q, e⟩) s =
      (classicalKernel M q s.1).map fun (r, s') => (r, s', s.2) := by
  rw [closedCall_inr]
  change (ProbOracleComp.runWith _ (ProbOracleComp.simulate (wireMap (resolve e))
    (ProbOracleComp.simulate liftC ((M.handle q).run s.1))) s.2).map _ = _
  rw [simulate_wireMap_liftC, Machine.simulate_closed, ProbOracleComp.runWith_sample, PMF.map_comp]
  rfl

private theorem exchange {U R : Type} (weight : U → ℝ≥0∞) (p : PMF R) (f : U → R → ℝ≥0∞) :
    (∑' s, weight s * ∑' x, p x * f s x) = ∑' x, p x * ∑' s, weight s * f s x := by
  simp only [← ENNReal.tsum_mul_left, mul_left_comm (weight _) (p _)]
  exact tsum_comm

private theorem sameTests_closed {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (M N : Machine OracleSpec.empty E) (Z : ProbOracleComp (QPorts W L E) Bool)
    (w : M.State → ℝ≥0∞) (v : N.State → ℝ≥0∞)
    (h : SameTests (classicalKernel M) (classicalKernel N) w v)
    (d : DeviceState (Wires.card (W ⊕ Empty)) Ref Unit) :
    (∑' s, w s * acceptProbWith (closedCall (ofMachine (fun _ => Empty) L M) W Ref) Z (s, d)) =
      ∑' t, v t * acceptProbWith (closedCall (ofMachine (fun _ => Empty) L N) W Ref) Z (t, d) := by
  induction Z using ProbOracleComp.induction generalizing w v d with
  | pure b => simpa only [acceptProbWith_pure] using h (pure b)
  | sample_bind n next ih =>
    simp only [ProbOracleComp.acceptProbWith_sample_bind]
    rw [exchange, exchange]
    exact tsum_congr fun x => congrArg (_ * ·) (ih x w v h d)
  | query_bind request next ih =>
    cases request with
    | inl op =>
      simp only [acceptProbWith_query_bind, closedCall_inl, Probability.PMF.tsum_map_mul]
      rw [exchange, exchange]
      exact tsum_congr fun x => congrArg (_ * ·) (ih x.1 w v h x.2)
    | inr port =>
      obtain ⟨q, e⟩ := port
      simp only [acceptProbWith_query_bind, closedCall_ofMachine, Probability.PMF.tsum_map_mul,
        weighted_bind]
      rw [tsum_prod (f := fun r s =>
          (∑' u, w u * classicalKernel M q u (r, s)) *
            acceptProbWith (closedCall (ofMachine (fun _ => Empty) L M) W Ref) (next r) (s, d)),
        tsum_prod (f := fun r t =>
          (∑' u, v u * classicalKernel N q u (r, t)) *
            acceptProbWith (closedCall (ofMachine (fun _ => Empty) L N) W Ref) (next r) (t, d))]
      exact tsum_congr fun r => ih r _ _ (sameTests_after h q r) d

public section

/-- Agreement for every classical Boolean test implies agreement for any quantum caller of the
lifted closed machines. Each machine ignores the caller's lent wires, and the caller can use
arbitrary device operations and an arbitrary entangled initial state. -/
theorem runEq_ofMachine_of_eval_run_eq (M N : Machine OracleSpec.empty E)
    (h : ∀ Z : ProbOracleComp E Bool, (M.run Z).eval = (N.run Z).eval) :
    RunEq (ofMachine (fun _ => Empty) L M) (ofMachine (fun _ => Empty) L N) := by
  classical
  intro W Ref α _ _ _ Z ρ
  have htests : SameTests (classicalKernel M) (classicalKernel N) M.init.eval N.init.eval := by
    intro test
    have h' := congrArg (fun p : PMF Bool => p true) (h test)
    simpa only [Machine.eval_run_eq_bind_closeEval, Machine.closeEval_runFrom,
      PMF.bind_apply, acceptProbWith] using h'
  rw [run_eq_closedCall, run_eq_closedCall]
  ext a
  simp only [PMF.bind_apply]
  let f (x : α) := decide (x = a)
  have ht := sameTests_closed M N (f <$> Z) M.init.eval N.init.eval htests
    (zeroExtend ρ (Wires.card Empty))
  have observer {j S : Type} {F : j → Type} (kernel : Kernel F S)
      (program : ProbOracleComp F α) (s : S) :
      acceptProbWith kernel (f <$> program) s =
        ((ProbOracleComp.runWith kernel program s).map Prod.fst) a := by
    rw [acceptProbWith, ProbOracleComp.runWith_map, PMF.map_comp,
      show Prod.fst ∘ Prod.map f id = f ∘ Prod.fst from rfl, ← PMF.map_comp]
    exact Cslib.Probability.PMF.map_decide_eq_apply_true _ a
  simpa only [observer] using ht

/-- Composing two lifted classical machines, with no lending at their shared port, has the
same run law as lifting the classical composition. -/
theorem runEq_comp_ofMachine {j : Type} {LJ J : j → Type} [∀ q, IsEmpty (LJ q)]
    (A : Machine J E) (P : Machine OracleSpec.empty J) :
    RunEq ((ofMachine LJ L A).comp (ofMachine (fun _ => Empty) LJ P))
      (ofMachine (fun _ => Empty) L (A.comp P)) := by
  let e : Empty ⊕ Empty ≃ Empty := Equiv.equivOfIsEmpty _ _
  intro W Ref α _ _ _ Z ρ
  refine runEq_of_place (M := (ofMachine LJ L A).comp (ofMachine (fun _ => Empty) LJ P))
    (N := ofMachine (fun _ => Empty) L (A.comp P)) e id ?_ ?_ Z ρ
  · change (A.comp P).init.eval = (A.comp P).init.eval.map id
    exact (PMF.map_id _).symm
  · intro q s
    rcases s with ⟨a, b⟩
    change (fun x => (x.1, id x.2)) <$> ProbOracleComp.simulate
      (wireMap (Equiv.sumCongr e (Equiv.refl (L q))).toEmbedding)
      ((((ofMachine LJ L A).comp (ofMachine (fun _ => Empty) LJ P)).handle q).run (a, b)) =
      ProbOracleComp.simulate liftC (((A.comp P).handle q).run (a, b))
    rw [show (fun x : E q × (A.State × P.State) => (x.1, id x.2)) = id from rfl, id_map,
      comp_handle_run]
    change ProbOracleComp.simulate _ (ProbOracleComp.simulate _
      (Equiv.prodAssoc _ _ _ <$> ((ofMachine (fun _ => Empty) LJ P).host (L q ⊕ Empty)).runFrom
        (ProbOracleComp.simulate _ (ProbOracleComp.simulate liftC ((A.handle q).run a))) b)) = _
    rw [simulate_wireMap_liftC, ofMachine_host_runFrom, ProbOracleComp.simulate_map,
      simulate_wireMap_liftC, ProbOracleComp.simulate_map, simulate_wireMap_liftC]
    exact (ProbOracleComp.simulate_map _ _ _).symm
end
end QMachine
end Cslib.Crypto.Protocols.UC.Quantum
