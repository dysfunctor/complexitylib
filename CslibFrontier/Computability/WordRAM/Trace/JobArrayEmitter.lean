/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobWordEmitter

/-!
# Issuing consecutive packed public words

A single flat native program reads a bounded slice of public memory and appends
its bits to the current private job. A zero-length slice emits no command. The
code advances its pointer and preserves its source memory and width register.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.WordEmitter

/-- High-bit-first job payload of consecutive packed public words. -/
def payload (mem : ℕ → ℕ) (src width : ℕ) (words : ℕ) : List Bool :=
  (List.ofFn fun i : Fin words => digits (mem (src + i.val)) width).flatten

private theorem payload_succ (mem : ℕ → ℕ) (src width n : ℕ) :
    payload mem src width (n + 1) = digits (mem src) width ++ payload mem (src + 1) width n := by
  simp only [payload, List.ofFn_succ, Fin.val_zero, Nat.add_zero, List.flatten_cons, Fin.val_succ]
  congr 2
  apply congrArg List.ofFn
  funext i
  rw [show src + (i.val + 1) = src + 1 + i.val by omega]

@[simp] theorem length_payload (mem : ℕ → ℕ) (src width words : ℕ) :
    (payload mem src width words).length = words * width := by
  induction words generalizing src with
  | zero => simp [payload]
  | succ n ih => simp [payload_succ, ih, digits, Nat.succ_mul, Nat.add_comm]

end Cslib.WordRAM.RegisterTrace.Jobs.WordEmitter
