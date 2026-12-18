/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.QuantumSample
import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Closed
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# Eliminating a read-only classical port

## Main definitions

`eraseRead` simulates the typed reader. Its handler `answerRead` passes device
operations through and returns a fixed value on every read.

## Main results

`readOnlyTest_eq_runWith_eraseRead` identifies the native law with the output of
this closed program, including when later requests depend on earlier answers.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto

open Protocols.UC Protocols.UC.Quantum Turing.MultiTapeTM Cslib.Probability Cslib.Quantum

/-- Inline a fixed classical reply and retain only the device. -/
def answerRead {ι V Y : Type} (y : Y) :
    (q : QOp V ⊕ (Σ _ : ι, Empty ↪ V)) →
      ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty)
        (QPorts V (fun _ : ι => Empty) (fun _ => Y) q)
  | .inl op => ProbOracleComp.query
      (spec := QPorts V (fun _ : Empty => Empty) OracleSpec.empty) (.inl op)
  | .inr _ => pure y

/-- Remove the read-only input from the typed program. -/
def eraseRead {ι V Y α : Type} (y : Y)
    (prog : ProbOracleComp (QPorts V (fun _ : ι => Empty) (fun _ => Y)) α) :
    ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) α :=
  ProbOracleComp.simulate (answerRead y) prog

/-! ## Native execution -/

section Native

variable {ι V Y α : Type}

private theorem run_readOnlyInput [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (y : Y) (p : ProbOracleComp (QPorts V (fun _ : ι => Empty) (fun _ => Y)) α)
    (s : DeviceState (Wires.card V) Ref Unit) :
    (readOnlyInput y).run p s =
      (ProbOracleComp.runWith (closedHandler V) (eraseRead y p) s).map Prod.fst := by
  have hinit : (readOnlyInput (ι := ι) y).init.eval =
      PMF.pure (α := (readOnlyInput (ι := ι) y).State) y := ProbComp.eval_pure y
  rw [QMachine.run_eq_closedCall, hinit, eraseRead, ProbOracleComp.runWith_simulate]
  erw [PMF.pure_bind]
  have hstep (q : QOp V ⊕ (Σ _ : ι, Empty ↪ V))
      (t : DeviceState (Wires.card V) Ref Unit) :
      (ProbOracleComp.runWith (closedHandler V) (answerRead y q) t).map
          (fun x => (x.1, y, zeroExtend x.2 (Wires.card Empty))) =
        QMachine.closedCall (readOnlyInput y) V Ref q (y, zeroExtend t (Wires.card Empty)) := by
    rcases q with op | ⟨i, e⟩
    · rw [QMachine.closedCall_inl, answerRead, ProbOracleComp.runWith_query,
        ← closedHandler_zeroExtend, PMF.map_comp]
      rfl
    · rw [QMachine.closedCall_inr, answerRead, ProbOracleComp.runWith_pure]
      change (PMF.pure (y, t)).map (fun x => (x.1, y, zeroExtend x.2 (Wires.card Empty))) =
        (ProbOracleComp.runWith (closedHandler (V ⊕ Empty))
          (ProbOracleComp.simulate (wireMap (resolve e)) (pure (y, y)))
            (zeroExtend t (Wires.card Empty))).map
            (fun x => (x.1.1, x.1.2, x.2))
      simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map]
  have h := ProbOracleComp.runWith_map_state
    (fun q => ProbOracleComp.runWith (closedHandler V) (answerRead y q))
    (QMachine.closedCall (readOnlyInput (ι := ι) y) V Ref)
    (fun t => (y, zeroExtend t (Wires.card Empty))) hstep p s
  rw [← h, PMF.map_comp]
  rfl

/-- Reading a fixed sample is the native closed execution of the substituted test. -/
theorem readOnlyTest_eq_runWith_eraseRead (D : QEnvironmentOn (fun _ (_ : ι) => Empty)
    (fun _ => Y)) (k : ℕ) (z : List Bool) (y : Y) :
    readOnlyTest D k z y =
      (ProbOracleComp.runWith (closedHandler (D.Reg k)) (eraseRead y (D k z))
        (D.init k z)).map Prod.fst :=
  run_readOnlyInput y (D k z) (D.init k z)

end Native

end Cslib.Crypto
