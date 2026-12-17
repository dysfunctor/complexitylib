/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.ButterflyCoefficient
public import CslibFrontier.Computability.WordRAM.Trace.AdviceRecords

/-!
# Literal initialization of the coefficient program on the butterfly

The diagram writes only its endpoint tape, wiring bits and monomial query. The
number of initial writes is bounded by the actual larger coefficient clock.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler LinkerWords NativeVerifier

/-- Number of words needed by the endpoint, literal and exponent data. -/
def adviceLength (s n k p : ℕ) := p * k * 6 + (p * n + counterSpan (n * 2) s n)

/-- The literal image fits the allocated address range and takes at most one
initialization row per verifier tick. -/
theorem adviceLength_bounds (w s n k p links : ℕ) :
    adviceLength s n k p ≤ space s n k p ∧ adviceLength s n k p ≤ pathTicks w s n k p links := by
  rw [space_eq, pathTicks, NativeVerifier.pathTicks, ticks_eq]
  unfold adviceLength
  constructor <;> grind -ring

/-- Load the first m words by ascending literal addresses, starting with blank memory. -/
def literalAdvice {w : ℕ} (m : ℕ) (hm : m ≤ 2 ^ w) (v : ℕ → ℕ) (hb : ∀ a, Fits w (v a)) :
    List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)) :=
  List.ofFn fun i : Fin m =>
    (⟨i.val, lt_of_lt_of_le (i.isLt.trans_le hm) (Nat.pow_le_pow_right (by decide) (by omega))⟩,
      ⟨v i.val, hb i.val⟩)

/-- The ascending writes reconstruct exactly the supplied words and leave all higher
addresses at zero. -/
theorem read_literalAdvice {w : ℕ} (m : ℕ) (hm : m ≤ 2 ^ w) (v : ℕ → ℕ)
    (hb : ∀ a, Fits w (v a)) (a : ℕ) :
    Probe.adviceMemory (literalAdvice m hm v hb) a = if a < m then v a else 0 := by
  induction m with
  | zero => simp [literalAdvice, Probe.adviceMemory]
  | succ m ih =>
    have hm' : m ≤ 2 ^ w := by omega
    have eqn : literalAdvice (m + 1) hm v hb =
        literalAdvice m hm' v hb ++ [⟨⟨m, by rw [pow_succ]; omega⟩, ⟨v m, hb m⟩⟩] := by
      unfold literalAdvice
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    rw [eqn]
    simp only [Probe.adviceMemory, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change Function.update (Probe.adviceMemory (literalAdvice m hm' v hb)) m (v m) a = _
    by_cases he : a = m
    · simp [he]
    · rw [Function.update_of_ne he, ih hm']
      have : a < m + 1 ↔ a < m := by omega
      simp [this]

/-- Literal addresses are consecutive, bounded, and reconstruct any memory zero past `m`. -/
theorem literalAdvice_spec {w m : ℕ} (hm : m ≤ 2 ^ w) {mem : ℕ → ℕ}
    (hb : ∀ a, Fits w (mem a)) (zero : ∀ a, m ≤ a → mem a = 0) :
    let advice := literalAdvice m hm mem hb
    (∀ e ∈ advice, e.1.val < 2 ^ w) ∧
      Probe.adviceMemory advice = mem ∧ ∀ i : Fin advice.length, advice[i.val].1.val = i.val := by
  intro advice
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact i.isLt.trans_le hm
  · funext a
    rw [read_literalAdvice]
    exact ite_eq_left_iff.mpr fun h => (zero a (Nat.le_of_not_gt h)).symm
  · intro i
    simp only [advice, literalAdvice, List.getElem_ofFn]

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
