/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.CallSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Finding the original input length by queries

A silent state-returning subroutine scans the original input until the first missing bit. Its
fixed initial state contains no input-dependent data. After exactly `input.length + 1` clocks,
the returned binary counter is the input length. Every physical state occupies logarithmic
space; all five components have native linear-space certificates.
-/

public section

namespace Turing.QueryMachine.InputLength

open MultiTapeTM ComputableInSpaceWithOutput

/-- Current input index and whether the first missing bit has been encountered. -/
structure State where
  /-- Binary input index scanned so far. -/
  index : ℕ
  /-- Whether the first missing bit has been encountered. -/
  halted : Bool
  deriving @[expose] DecidableEq

/-- Binary encoding of `State`, encoding `(index, halted)` in field order as
`encProd encNat encBool`: binary index followed by the stopping flag. -/
enc_structure encState : State where
  index : encNat,
  halted : encBool

/-- Scan the original input, retaining only a binary counter. No word is emitted. -/
@[expose] def machine : QueryMachine State where
  init := ⟨0, false⟩
  query := State.index
  next := fun (s, bit) => if bit.isSome then ⟨s.index + 1, false⟩ else ⟨s.index, true⟩
  emit _ := []
  halted := State.halted
  finish _ := []

/-- Every present input bit increments the counter once. -/
theorem run_before_end (w : List Bool) (t : ℕ) (ht : t ≤ w.length) :
    machine.run w t = ⟨t, false⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [QueryMachine.run_succ, ih (by omega)]
    have hlt : t < w.length := by omega
    have hget : w[t]? = some (w[t]) := List.getElem?_eq_getElem hlt
    have hsome : (w[t]?).isSome = true := by rw [hget]; rfl
    simp [QueryMachine.step, QueryMachine.read, machine, hsome]

/-- The first absent bit returns the actual length, without copying the input. -/
theorem run_at_end (w : List Bool) : machine.run w (w.length + 1) = ⟨w.length, true⟩ := by
  rw [QueryMachine.run_succ, run_before_end w _ le_rfl]
  simp [QueryMachine.step, QueryMachine.read, machine]

/-- The subroutine has not stopped before its first absent-bit query. -/
theorem live (w : List Bool) {t : ℕ} (ht : t < w.length + 1) :
    machine.halted (machine.run w t) = false := by
  rw [run_before_end w t (by omega)]
  rfl

/-- The first absent-bit query stops the scan. -/
theorem halted (w : List Bool) : machine.halted (machine.run w (w.length + 1)) = true := by
  rw [run_at_end]
  rfl

/-- The scan counter is bounded by the input length even after it stops. -/
theorem counter_le (w : List Bool) (t : ℕ) : (machine.run w t).index ≤ w.length := by
  by_cases ht : t ≤ w.length
  · rw [run_before_end w t ht]
    exact ht
  · rw [machine.run_eq_of_le w (halted w) (by omega), run_at_end]

/-- Every clock, including clocks after stopping, stores only a logarithmic counter and flag. -/
theorem length_run_le (w : List Bool) (t : ℕ) :
    (encState (machine.run w t)).length ≤ 2 * (Nat.log2 w.length + 1) + 2 := by
  have hn := length_encNat_le_log2 (counter_le w t)
  enc_len [encState_apply]

/-- The original-input query is the stored binary counter. -/
theorem query_inSpace : ComputableInSpaceWithOutput machine.query encState encNat
    (fun s => (encState s).length) := by
  space [machine]

/-- The halt test is the stored flag. -/
theorem halted_inSpace : ComputableInSpaceWithOutput machine.halted encState encBool
    (fun s => (encState s).length) := by
  space [machine]

/-- Silent emission has constant native space. -/
theorem emit_inSpace :
    ComputableInSpaceWithOutput machine.emit (encProd encState (encSilentOption encBool))
    encBits (fun p => (encProd encState (encSilentOption encBool) p).length) :=
  budget_const []

/-- Silent final output has constant native space; callers read the returned counter. -/
theorem finish_inSpace : ComputableInSpaceWithOutput machine.finish encState encBits
    (fun s => (encState s).length) := budget_const []

/-- The native update only increments the binary index or sets the stopping flag. -/
theorem next_inSpace :
    ComputableInSpaceWithOutput machine.next (encProd encState (encSilentOption encBool))
    encState (fun p => (encProd encState (encSilentOption encBool) p).length) := by
  space [machine]

end Turing.QueryMachine.InputLength
