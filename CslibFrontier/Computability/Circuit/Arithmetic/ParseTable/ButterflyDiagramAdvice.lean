/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.ButterflyCoefficient
public import CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLinkedRecordPath
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordInput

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

/-- Above the literal image the entire start memory of the actual 115-register
coefficient program is zero. -/
theorem start_zero_after {p n links s : ℕ} (w : ℕ) (D : Diagram p n links)
    (ν : Param (n * 2) s n →₀ ℕ) (hn : 0 < n) {a : ℕ}
    (ha : adviceLength s n (2 * n - 1) p ≤ a) :
    (start w s n (2 * n - 1) p links 0 (diagramInput w (2 * n - 1) D ν)).mem a = 0 := by
  change diagramInput w (2 * n - 1) D ν a = 0
  have he := endpoint_tape_le D hn
  have hi : ¬ a / 4 < links := by unfold adviceLength at ha; omega
  simp only [diagramInput, hi, ↓reduceDIte, inputMemory]
  exact dite_eq_right (Nat.not_lt.mpr ha)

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

/-- A zero-padded memory image fits the butterfly when its literal prefix fits the clock. -/
theorem exists_literalAdvice {w m clock : ℕ} (hm : m ≤ 2 ^ w) (short : m ≤ clock)
    (low : ℕ) {mem : ℕ → ℕ} (hb : ∀ a, Fits w (mem a)) (zero : ∀ a, m ≤ a → mem a = 0) :
    ∃ advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)),
      advice.length = m ∧ advice.length ≤ clock ∧
      (∀ e ∈ advice, e.1.val < 2 ^ w) ∧ Probe.adviceMemory advice = mem ∧
      let high := laneBits (advice.length + clock) low
      advice.length + clock ≤ 2 ^ (high + low) ∧ 2 ^ (high + low) ≤ 4 * max clock (2 ^ low) := by
  have len : (literalAdvice m hm mem hb).length = m := List.length_ofFn
  obtain ⟨bounded, image, _⟩ := literalAdvice_spec hm hb zero
  refine ⟨_, len, len.le.trans short, bounded, image, ?_⟩
  rw [len]
  obtain ⟨lo, hi⟩ := capacity_laneBits (m + clock) low
  exact ⟨lo, hi.trans (by omega)⟩

/-- A literal initialization for the exact larger native coefficient program. Its length
is charged to the clock, every written address fits an ordinary word, and its blank-RAM
replay recovers the entire initial memory. With power-of-two rounding the clock plus
initialization still uses at most four times the larger of the clock and one bucket. -/
theorem exists_diagram_advice {w s n p links : ℕ} (D : Diagram p n links)
    (ν : Param (n * 2) s n →₀ ℕ) (hn : 0 < n)
    (hf : Fits w (space s n (2 * n - 1) p + p * (2 * n - 1) + p +
      6 * ((2 * n - 1) + 1) + s + 2 * n + 2)) (hq : ∀ a, Fits w (ν a))
    (clock low : ℕ) (ht : pathTicks w s n (2 * n - 1) p links ≤ clock) :
    let x := start w s n (2 * n - 1) p links 0 (diagramInput w (2 * n - 1) D ν)
    ∃ advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)),
      advice.length = adviceLength s n (2 * n - 1) p ∧ advice.length ≤ clock ∧
      (∀ e ∈ advice, e.1.val < 2 ^ w) ∧ Probe.adviceMemory advice = x.mem ∧
      let high := laneBits (advice.length + clock) low
      advice.length + clock ≤ 2 ^ (high + low) ∧ 2 ^ (high + low) ≤ 4 * max clock (2 ^ low) := by
  intro x
  let m := adviceLength s n (2 * n - 1) p
  have ⟨hs, hclock⟩ := adviceLength_bounds w s n (2 * n - 1) p links
  have hm : m ≤ 2 ^ w := (hf.of_le (by dsimp [m]; omega) : Fits w m).le
  have hb := (diagram_start_bounded D ν hn hf hq).2
  exact exists_literalAdvice hm (hclock.trans ht) low hb fun _ => start_zero_after w D ν hn

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
