/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.Compile
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.Problems.CircuitSAT
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.List.Fold
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Williams's faster-than-brute-force algorithm for `ACC⁰-SAT`

This module formalizes Williams's algorithmic `ACC⁰-SAT` theorem ([Williams2014], Theorem 4.1,
Section 4.2, p. 17 in the author's full version of 31 July 2012): for every constant depth bound
`d` and modulus `m > 0`, there exist constants `0 < ε < δ < 1` and `c₀ > 0` such that
satisfiability of single-output `ACC⁰[m]` circuits (`Unbounded.extSignature` with `MOD_m` gates)
of depth at most `d` and encoding length at most `2 ^ (n ^ ε)` on `n` inputs is decided by a native
multi-tape Turing machine in time `O(2 ^ (n - c₀ * n ^ δ))` (`exists_acc0SAT_decider`).

## Proof outline

Following [Williams2014], Section 4.2:

1. **Partial-assignment OR-expansion (`orExpand`)**: given a circuit `C` on `n` inputs and a
   parameter `ℓ`, enumerate all `2 ^ k` assignments (`k = min ℓ n`) to the last `k` inputs of `C`
   and feed them into `2 ^ k` copies of `C`, combined by a single top-level unbounded fan-in OR
   gate. This reduces the number of free inputs from `n` to `n - k`, multiplies the gate count by
   `2 ^ k` (plus 3 gates: two nullary constant gates `false`/`true` and the top OR gate), increases
   depth by at most `2` (one layer for nullary constants in `Unbounded.extSignature`, one for the
   top OR gate; in [Williams2014] hardwired constants add depth `1`, which is absorbed into the
   existential exponents `ε, δ`), and preserves satisfiability
   (`orExpand_mem_SignatureCircuitSAT_iff`).
2. **Algorithmic `ACC⁰ → SYM ∘ AND` compilation (`compileSymAndFixed`)**: apply Williams's
   Lemma 4.1 (`computableInO_compileSymAndFixed`) at depth `d + 2` and modulus `m` to obtain an
   equivalent `SYM ∘ AND` instance `(x, p)` on `n - k` inputs in quasi-polynomial time.
3. **Multi-tape Yates evaluation (`symAndSAT`)**: evaluate the satisfied-AND counts across all
   `2 ^ (n - k)` inputs in time `O((2 ^ (n - k) + |enc x| ^ c) * (n + 1) ^ c)` via
   `SymAnd.computableInO_countList` ([Williams2014], Lemma 4.2), then stream-evaluate the symmetric
   output gate `p.eval` over the count list via `ComputableInOWithOutput.streamAnyWith` with
   per-element cost
   polynomial in `|enc p| + x.gates.length.size` (which is polynomial in `n`, avoiding any
   quasipolynomial blowup multiplying `2 ^ (n - k)`).

## Encoding convention

In `Unbounded.encExtCircuit 1`, the encoding length `|enc c|` bounds input count, gate count, and
total wire count (matching the circuit description size `s = |C|` in [Williams2014], Theorem 4.1).
We also provide a `Cslib.Complexity.DecidableInTimeO` language corollary
(`decidableInTimeO_ACC0SAT`) for the exact polynomial-time-guarded language `ACC0SAT d m q`, which
contains all satisfiable circuits of depth at most `d` and encoding length at most
`2 ^ (n ^ (1 / q))`.

## Main definitions

* `Cslib.Circuits.Boolean.SymAnd.orExpand`: OR-expansion of the last `min ℓ n` inputs of a circuit.
* `Cslib.Circuits.Boolean.SymAnd.symAndSAT`: satisfiability of a `(SymAndInstance, SymOutParam)`
  pair.
* `Cslib.Circuits.Boolean.SymAnd.ACC0SAT`: bounded-depth, bounded-size `ACC⁰[m]` satisfiability.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.orExpand_mem_SignatureCircuitSAT_iff`: `orExpand` preserves
  satisfiability.
* `Cslib.Circuits.Boolean.SymAnd.depth_orExpand_le`: `orExpand` increases depth by at most `2`.
* `Cslib.Circuits.Boolean.SymAnd.computableInO_orExpand`: multi-tape TM complexity of `orExpand`.
* `Cslib.Circuits.Boolean.SymAnd.symAndSAT_eq_true_iff`: correctness of `symAndSAT`.
* `Cslib.Circuits.Boolean.SymAnd.computableInO_symAndSAT`: multi-tape TM complexity of `symAndSAT`.
* `Cslib.Circuits.Boolean.SymAnd.exists_acc0SAT_decider`: Williams's Theorem 4.1 (promise form).
* `Cslib.Circuits.Boolean.SymAnd.decidableInTimeO_ACC0SAT`: `DecidableInTimeO` language corollary.
* `Cslib.Circuits.Boolean.SymAnd.exists_acc0_sharpSatCounter`: exact native multi-tape Turing
  machine `#ACC⁰[m]-SAT` counter in time and space `O(2 ^ (n - c₀ * n ^ δ))` via
  `compileMultiSumFixed` (step toward [Williams2014Thr], Theorem 1.2; extending to `ACC⁰ ∘ THR`
  circuits is tracked in `#13025`).

## References

* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
* [R. R. Williams, *New Algorithms and Lower Bounds for Circuits With Linear Threshold Gates*,
  Theorem 1.2][Williams2014Thr]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

/-! ### 1. Partial-assignment OR-expansion (`orExpand`) -/

/-- Gate count of `constProg` followed by `N` copies of a size-`s` program. -/
private abbrev copySize (s : ℕ) : ℕ → ℕ
  | 0 => 2
  | N + 1 => copySize s N + s

private theorem copySize_eq (s N : ℕ) : copySize s N = 2 + N * s := by
  induction N with
  | zero => simp [copySize]
  | succ N ih => simp only [copySize, ih, Nat.succ_mul]; omega

/-- A 2-gate program computing the constants `false` (gate 0) and `true` (gate 1). -/
private def constProg (n' : ℕ) : Program Unbounded.extSignature n' 2 :=
  Program.gate
    (Program.gate Program.empty ⟨Unbounded.ExtOp.ac (.or 0), Fin.elim0⟩)
    ⟨Unbounded.ExtOp.ac (.and 0), Fin.elim0⟩

private def constFalseWire (n' : ℕ) : Wire n' 2 := Wire.gate ⟨0, by decide⟩

private def constTrueWire (n' : ℕ) : Wire n' 2 := Wire.gate ⟨1, by decide⟩

private theorem constProg_trace_false {g : ∀ k, BitString k → Bool} {n' : ℕ}
    (x : BitString n') :
    (constProg n').trace (Unbounded.extInterpretation g) x (constFalseWire n') = false :=
  rfl

private theorem constProg_trace_true {g : ∀ k, BitString k → Bool} {n' : ℕ}
    (x : BitString n') :
    (constProg n').trace (Unbounded.extInterpretation g) x (constTrueWire n') = true :=
  rfl

private theorem constProg_wireDepths_le (n' : ℕ) (w : Wire n' 2) :
    (constProg n').wireDepths w ≤ 1 := by
  cases w with
  | input i => simp [Program.wireDepths]
  | gate j => fin_cases j <;> exact le_of_eq rfl

private theorem constProg_code (n' : ℕ) :
    (constProg n').code = [(.ac (.or 0), []), (.ac (.and 0), [])] := by
  simp [constProg, Program.code_gate, Program.code_empty, Line.code]

/-- Lift a wire of `constProg n'` past `N` appended copies of a size-`s` program. -/
private def liftConstWire {n' s : ℕ} : (N : ℕ) → Wire n' 2 → Wire n' (copySize s N)
  | 0, w => w
  | N + 1, w => (liftConstWire N w).castAdd s

private theorem wire_castAdd_toNat {n g k : ℕ} (w : Wire n g) :
    (w.castAdd k).toNat = w.toNat := by
  cases w <;> rfl

private theorem liftConstWire_toNat {n' s : ℕ} (N : ℕ) (w : Wire n' 2) :
    (liftConstWire (s := s) N w).toNat = w.toNat := by
  induction N with
  | zero => rfl
  | succ N ih => rw [liftConstWire, wire_castAdd_toNat, ih]

/-- Feed wire `i : Fin n` of copy `a` either from free input `i` (when `i < n'`) or from the
constant wire encoding bit `i - n'` of `a`. -/
private def feedWire (n' n s N : ℕ) (a : ℕ) (i : Fin n) : Wire n' (copySize s N) :=
  if hi : i.val < n' then
    Wire.input ⟨i.val, hi⟩
  else if a.testBit (i.val - n') then
    liftConstWire N (constTrueWire n')
  else
    liftConstWire N (constFalseWire n')

private theorem feedWire_toNat (n' n s N a : ℕ) (i : Fin n) :
    (feedWire n' n s N a i).toNat =
      if i.val < n' then i.val else if a.testBit (i.val - n') then n' + 1 else n' := by
  unfold feedWire
  split_ifs with h1 h2
  · rfl
  · rw [liftConstWire_toNat]; rfl
  · rw [liftConstWire_toNat]; rfl

/-- Raw wire renumbering induced by appending copy `a` of a size-`s`, `n`-input program after
`constProg n'` and `a` prior copies. -/
private def orExpandWire (n' n s a wire : ℕ) : ℕ :=
  if wire < n' then wire
  else if wire < n then (if a.testBit (min (wire - n') n) then n' + 1 else n')
  else n' + (2 + a * s) + (wire - n)

private theorem appendWireCode_feedWire {n' n : ℕ} (hn' : n' ≤ n) (s a wire : ℕ) :
    Program.appendWireCode n' n (copySize s a) (feedWire n' n s a a) wire =
      orExpandWire n' n s a wire := by
  unfold Program.appendWireCode orExpandWire
  by_cases h1 : wire < n
  · simp only [h1, ↓reduceDIte, feedWire_toNat]
    by_cases h2 : wire < n'
    · simp only [h2, ↓reduceIte]
    · have hmin : min (wire - n') n = wire - n' := Nat.min_eq_left (by omega)
      simp only [h2, ↓reduceIte, hmin]
  · have h2 : ¬ wire < n' := by omega
    simp only [h1, h2, ↓reduceDIte, ↓reduceIte, copySize_eq]

/-- Append `N` copies of `P` onto `constProg n'`, feeding copy `a` with `feedWire ... a`. -/
private def appendCopies (n' n s : ℕ) (P : Program Unbounded.extSignature n s) :
    (N : ℕ) → Program Unbounded.extSignature n' (copySize s N)
  | 0 => constProg n'
  | N + 1 => (appendCopies n' n s P N).append (feedWire n' n s N N) P

/-- The output wire of copy `a : Fin N` inside `appendCopies n' n s P N`. -/
private def copyOutWire (n' n s : ℕ) (out : Wire n s) :
    (N : ℕ) → Fin N → Wire n' (copySize s N)
  | 0 => Fin.elim0
  | N + 1 =>
    Fin.lastCases
      (Program.appendedWire (feedWire n' n s N N) out)
      (fun j => (copyOutWire n' n s out N j).castAdd s)

/-- Assignment to `Fin n` taking free bits from `x : BitString n'` and fixed bits from `a : ℕ`. -/
private def assignOfNat (n' n : ℕ) (x : BitString n') (a : ℕ) : BitString n :=
  fun i => if hi : i.val < n' then x ⟨i.val, hi⟩ else a.testBit (i.val - n')

private def splitBitStringEquiv (n k : ℕ) (hk : k ≤ n) :
    BitString (n - k) × Fin (2 ^ k) ≃ BitString n where
  toFun p := assignOfNat (n - k) n p.1 p.2.val
  invFun y := (fun i => y ⟨i.val, by omega⟩,
    BitString.equivFin k fun j => y ⟨n - k + j.val, by omega⟩)
  left_inv := by
    rintro ⟨x, a⟩
    refine Prod.ext (funext fun i => ?_) ?_
    · simp only [assignOfNat, i.isLt, ↓reduceDIte, Fin.eta]
    · apply (BitString.equivFin k).symm.injective
      rw [Equiv.symm_apply_apply]
      funext j
      simp only [assignOfNat, BitString.equivFin_symm_apply,
        show ¬ (n - k + j.val < n - k) by omega, ↓reduceDIte,
        show n - k + j.val - (n - k) = j.val by omega]
  right_inv y := by
    funext i
    dsimp only
    unfold assignOfNat
    split_ifs with hi
    · rfl
    · have hj : i.val - (n - k) < k := by omega
      have hbit := congrFun ((BitString.equivFin k).symm_apply_apply
        (fun j : Fin k => y ⟨n - k + j.val, by omega⟩)) ⟨i.val - (n - k), hj⟩
      simp only [BitString.equivFin_symm_apply] at hbit
      rw [hbit]
      exact congrArg y (Fin.ext (by dsimp only; omega))

private theorem appendCopies_trace_liftConst {U : Type*}
    (I : Interpretation Unbounded.extSignature U)
    (n' n s : ℕ) (P : Program Unbounded.extSignature n s) (x : Fin n' → U)
    (N : ℕ) (w : Wire n' 2) :
    (appendCopies n' n s P N).trace I x (liftConstWire N w) = (constProg n').trace I x w := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [appendCopies, liftConstWire, Program.trace_append_castAdd, ih]

private theorem appendCopies_trace_feedWire {g : ∀ k, BitString k → Bool}
    (n' n s : ℕ) (P : Program Unbounded.extSignature n s) (x : BitString n')
    (N a : ℕ) (i : Fin n) :
    (appendCopies n' n s P N).trace (Unbounded.extInterpretation g) x (feedWire n' n s N a i) =
      assignOfNat n' n x a i := by
  unfold feedWire assignOfNat
  split_ifs with h1 h2
  · rfl
  · rw [appendCopies_trace_liftConst, constProg_trace_true, h2]
  · rw [appendCopies_trace_liftConst, constProg_trace_false]
    cases hb : a.testBit (i.val - n') <;> simp_all

private theorem appendCopies_trace_copyOutWire {g : ∀ k, BitString k → Bool}
    (n' n s : ℕ) (P : Program Unbounded.extSignature n s) (out : Wire n s)
    (x : BitString n') (N : ℕ) (a : Fin N) :
    (appendCopies n' n s P N).trace (Unbounded.extInterpretation g) x
        (copyOutWire n' n s out N a) =
      P.trace (Unbounded.extInterpretation g) (assignOfNat n' n x a.val) out := by
  induction N with
  | zero => exact a.elim0
  | succ N ih =>
    refine Fin.lastCases ?_ (fun j => ?_) a
    · simp only [appendCopies, copyOutWire, Fin.lastCases_last, Fin.val_last]
      rw [Program.trace_append_appendedWire]
      congr 1
      funext i
      exact appendCopies_trace_feedWire n' n s P x N N i
    · simp only [appendCopies, copyOutWire, Fin.lastCases_castSucc, Fin.val_castSucc]
      rw [Program.trace_append_castAdd]
      exact ih j

private theorem program_wireDepths_eq_trace {σ : Signature} {n s : ℕ} (p : Program σ n s)
    (w : Wire n s) :
    p.wireDepths w = p.trace (depthInterpretation 1) (fun _ => 0) w := by
  rw [← p.wireDepthsWith_one]
  cases w <;> rfl

private theorem trace_depth_le_add {σ : Signature} {n s : ℕ} (q : Program σ n s)
    (d_in : Fin n → ℕ) (D : ℕ) (hd : ∀ i, d_in i ≤ D) (w : Wire n s) :
    q.trace (depthInterpretation 1) d_in w ≤ q.wireDepths w + D := by
  induction q with
  | empty =>
    cases w with
    | input i => simpa [Program.wireDepths] using hd i
    | gate j => exact j.elim0
  | gate q line ih =>
    cases w with
    | input i => simpa [Program.wireDepths] using hd i
    | gate j =>
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [Program.trace_gate_last, Program.wireDepths_gateWire, Program.depths_gate_last,
          ← Line.depthWith_one]
        exact depthInterpretation_le_add 1 line.op fun a => ih (line.wires a)
      · change (q.gate line).trace (depthInterpretation 1) d_in (Wire.gate k).castSucc ≤
            (q.gate line).wireDepths (Wire.gate k.castSucc) + D
        rw [Program.trace_gate_castSucc, Program.wireDepths_gateWire, Program.depths_gate_castSucc]
        exact ih (Wire.gate k)

private theorem appendCopies_wireDepths_copyOutWire (n' n s : ℕ)
    (P : Program Unbounded.extSignature n s) (out : Wire n s) (N : ℕ) (a : Fin N) :
    (appendCopies n' n s P N).wireDepths (copyOutWire n' n s out N a) ≤ P.wireDepths out + 1 := by
  induction N with
  | zero => exact a.elim0
  | succ N ih =>
    refine Fin.lastCases ?_ (fun j => ?_) a
    · simp only [appendCopies, copyOutWire, Fin.lastCases_last]
      rw [program_wireDepths_eq_trace, Program.trace_append_appendedWire]
      refine trace_depth_le_add P _ 1 (fun i => ?_) out
      unfold feedWire
      split_ifs with h1 h2
      · simp
      · rw [appendCopies_trace_liftConst, ← program_wireDepths_eq_trace]
        exact constProg_wireDepths_le n' _
      · rw [appendCopies_trace_liftConst, ← program_wireDepths_eq_trace]
        exact constProg_wireDepths_le n' _
    · simp only [appendCopies, copyOutWire, Fin.lastCases_castSucc]
      rw [program_wireDepths_eq_trace, Program.trace_append_castAdd, ← program_wireDepths_eq_trace]
      exact ih j

private theorem appendCopies_code {n' n : ℕ} (hn' : n' ≤ n) (s : ℕ)
    (P : Program Unbounded.extSignature n s) (N : ℕ) :
    (appendCopies n' n s P N).code =
      [(.ac (.or 0), []), (.ac (.and 0), [])] ++
        ((List.range N).flatMap fun a =>
          P.code.map fun g => (g.1, g.2.map (orExpandWire n' n s a))) := by
  induction N with
  | zero =>
    simp only [appendCopies, List.range_zero, List.flatMap_nil, List.append_nil]
    exact constProg_code n'
  | succ N ih =>
    rw [appendCopies, Program.code_append, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.append_assoc]
    congr 2
    refine List.map_congr_left fun g _ => ?_
    congr 1
    refine List.map_congr_left fun wire _ => ?_
    exact appendWireCode_feedWire hn' s N wire

private theorem copyOutWire_toNat {n' n : ℕ} (hn' : n' ≤ n) (s : ℕ) (out : Wire n s)
    (N : ℕ) (a : Fin N) :
    (copyOutWire n' n s out N a).toNat = orExpandWire n' n s a.val out.toNat := by
  induction N with
  | zero => exact a.elim0
  | succ N ih =>
    refine Fin.lastCases ?_ (fun j => ?_) a
    · simp only [copyOutWire, Fin.lastCases_last, Fin.val_last, Program.appendedWire_toNat]
      exact appendWireCode_feedWire hn' s N out.toNat
    · simp only [copyOutWire, Fin.lastCases_castSucc, Fin.val_castSucc, wire_castAdd_toNat]
      exact ih j

/-- **Partial-assignment OR-expansion** ([Williams2014], Section 4.2): fix the last `min ℓ c.1`
inputs of `c` in all `2 ^ min ℓ c.1` ways and combine the resulting `2 ^ min ℓ c.1` copies of `c`
with a single top-level unbounded fan-in OR gate. -/
def orExpand (ℓ : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    Σ n, Circuit Unbounded.extSignature n 1 :=
  let k := min ℓ c.1
  let n' := c.1 - k
  let N := 2 ^ k
  let prog := (appendCopies n' c.1 c.2.size c.2.program N).gate
    ⟨.ac (.or N), copyOutWire n' c.1 c.2.size (c.2.outputs 0) N⟩
  ⟨n', ⟨prog, fun _ => Wire.gate (Fin.last (copySize c.2.size N))⟩⟩

/-- `orExpand ℓ c` has `c.1 - min ℓ c.1` inputs. -/
theorem orExpand_n (ℓ : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    (orExpand ℓ c).1 = c.1 - min ℓ c.1 := by rfl

/-- `orExpand ℓ c` has `2 ^ min ℓ c.1 * c.2.size + 3` gates. -/
theorem orExpand_size (ℓ : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    (orExpand ℓ c).2.size = 2 ^ min ℓ c.1 * c.2.size + 3 := by
  simp only [orExpand, copySize_eq]
  omega

/-- `orExpand ℓ c` increases circuit depth by at most `2` (one layer for nullary constants, one for
the top-level OR gate). -/
theorem depth_orExpand_le (ℓ : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    (orExpand ℓ c).2.depth ≤ c.2.depth + 2 := by
  rw [← Circuit.depthWith_one, Circuit.depthWith_le_iff]
  intro j
  simp only [orExpand, Program.wireDepthsWith_one, Program.wireDepths_gateWire,
    Program.depths_gate_last, ← Line.depthWith_one, Line.depthWith_eq_sup, Pi.one_apply]
  have hsup : (Finset.univ.sup fun a : Fin (2 ^ min ℓ c.1) =>
      (appendCopies (c.1 - min ℓ c.1) c.1 c.2.size c.2.program (2 ^ min ℓ c.1)).wireDepths
        (copyOutWire (c.1 - min ℓ c.1) c.1 c.2.size (c.2.outputs 0) (2 ^ min ℓ c.1) a)) ≤
      c.2.depth + 1 :=
    Finset.sup_le fun a _ =>
      (appendCopies_wireDepths_copyOutWire (c.1 - min ℓ c.1) c.1 c.2.size c.2.program
          (c.2.outputs 0) (2 ^ min ℓ c.1) a).trans
        (Nat.add_le_add_right (c.2.outputDepths_le_depth 0) 1)
  exact Nat.add_le_add_right hsup 1

private theorem eval_orExpand {g : ∀ k, BitString k → Bool} (ℓ : ℕ)
    (c : Σ n, Circuit Unbounded.extSignature n 1) (x : BitString (c.1 - min ℓ c.1)) :
    (orExpand ℓ c).2.eval (Unbounded.extInterpretation g) x 0 = true ↔
      ∃ a : Fin (2 ^ min ℓ c.1),
        c.2.eval (Unbounded.extInterpretation g)
          (assignOfNat (c.1 - min ℓ c.1) c.1 x a.val) 0 = true := by
  dsimp only [orExpand, Circuit.eval, Function.comp_apply]
  rw [Program.trace_gate_last]
  simp only [Unbounded.extInterpretation, Unbounded.interpretation_or, decide_eq_true_eq]
  constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨a, ?_⟩
  · rwa [appendCopies_trace_copyOutWire] at ha
  · rwa [appendCopies_trace_copyOutWire]

/-- `orExpand ℓ c` preserves satisfiability under any extra-gate interpretation. -/
theorem orExpand_mem_SignatureCircuitSAT_iff {g : ∀ k, BitString k → Bool} (ℓ : ℕ)
    (c : Σ n, Circuit Unbounded.extSignature n 1) :
    orExpand ℓ c ∈ SignatureCircuitSAT (Unbounded.extInterpretation g) ↔
      c ∈ SignatureCircuitSAT (Unbounded.extInterpretation g) := by
  simp only [mem_SignatureCircuitSAT]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨a, ha⟩ := (eval_orExpand ℓ c x).1 hx
    exact ⟨assignOfNat (c.1 - min ℓ c.1) c.1 x a.val, ha⟩
  · rintro ⟨y, hy⟩
    let e := splitBitStringEquiv c.1 (min ℓ c.1) (Nat.min_le_right ℓ c.1)
    refine ⟨(e.symm y).1, (eval_orExpand ℓ c (e.symm y).1).2 ⟨(e.symm y).2, ?_⟩⟩
    have hass : assignOfNat (c.1 - min ℓ c.1) c.1 (e.symm y).1 (e.symm y).2.val = y :=
      e.apply_symm_apply y
    rwa [hass]

private def orExpandCodeFromRaw
    (p : (ℕ × (List (Unbounded.ExtOp × List ℕ) × List ℕ)) × (ℕ × ℕ)) :
    ℕ × (List (Unbounded.ExtOp × List ℕ) × List ℕ) :=
  let n := p.1.1
  let gatesRaw := p.1.2.1
  let s := gatesRaw.length
  let out0 := p.1.2.2.getD 0 0
  let k := p.2.1
  let N := p.2.2
  let n' := n - k
  let body := (List.range N).flatMap fun a =>
    gatesRaw.map fun g => (g.1, g.2.map (orExpandWire n' n s a))
  let orWires := (List.range N).map fun a => orExpandWire n' n s a out0
  let gates := [(.ac (.or 0), []), (.ac (.and 0), [])] ++ body ++ [(.ac (.or N), orWires)]
  (n', (gates, [n' + (2 + N * s)]))

private theorem orExpandCodeFromRaw_eq (ℓ : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    orExpandCodeFromRaw ((c.1, c.2.code), (min ℓ c.1, 2 ^ min ℓ c.1)) =
      ((orExpand ℓ c).1, (orExpand ℓ c).2.code) := by
  set k := min ℓ c.1
  set n' := c.1 - k
  set N := 2 ^ k
  have hn' : n' ≤ c.1 := Nat.sub_le c.1 k
  have hs : c.2.code.1.length = c.2.size := Circuit.length_code_fst c.2
  have hout0 : c.2.code.2.getD 0 0 = (c.2.outputs 0).toNat := by
    simp [Circuit.code]
  have hcode : (orExpand ℓ c).2.code =
      (([(.ac (.or 0), []), (.ac (.and 0), [])] ++
        ((List.range N).flatMap fun a =>
          c.2.code.1.map fun g => (g.1, g.2.map (orExpandWire n' c.1 c.2.size a)))) ++
        [(.ac (.or N), (List.range N).map fun a =>
          orExpandWire n' c.1 c.2.size a (c.2.outputs 0).toNat)],
       [n' + (2 + N * c.2.size)]) := by
    refine Prod.ext ?_ ?_
    · simp only [orExpand, Circuit.code, Program.code_gate, Line.code]
      have hbody := appendCopies_code hn' c.2.size c.2.program N
      dsimp only [k, n', N] at hbody ⊢
      rw [hbody]
      congr 2
      refine Prod.ext rfl ?_
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      exact copyOutWire_toNat hn' c.2.size (c.2.outputs 0) N ⟨i, by simpa using hi1⟩
    · simp only [orExpand, Circuit.code, List.ofFn_succ, List.ofFn_zero, Wire.toNat_gate,
        Fin.val_last, copySize_eq, k, n', N]
  rw [orExpandCodeFromRaw, hcode]
  simp only [hs, hout0, orExpand_n, k, n', N]

section OrExpandPolyTime

open ComputableInPolyTime in
private theorem computableInPolyTime_orExpandWire :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => orExpandWire q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary)) encNat)
      encNat := by
  have _ := @binary_min_unary_left'
  polytime [orExpandWire]

private abbrev RawCirc := ℕ × (List (Unbounded.ExtOp × List ℕ) × List ℕ)

private abbrev encRawCirc : RawCirc ↪ List Bool :=
  encProd encUnary (Circuit.encCode Unbounded.encExtOp)

private theorem computableInPolyTime_orExpandCodeFromRaw :
    ComputableInPolyTime orExpandCodeFromRaw
      (encProd encRawCirc (encProd encUnary encUnary)) encRawCirc := by
  have := computableInPolyTime_orExpandWire
  have := Unbounded.computableInPolyTime_extOr
  realize_ppt [orExpandCodeFromRaw]

private theorem computableInPolyTime_orExpandCode :
    ComputableInPolyTime
      (fun p : (Σ n, Circuit Unbounded.extSignature n 1) × (ℕ × ℕ) =>
        orExpandCodeFromRaw ((p.1.1, p.1.2.code), p.2))
      (encProd (Unbounded.encExtCircuit 1) (encProd encUnary encUnary)) encRawCirc := by
  have := computableInPolyTime_orExpandCodeFromRaw
  have := Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature) Unbounded.encExtOp 1
  realize_ppt

end OrExpandPolyTime

/-- Shared `ComputableInOWithOutput` wrapper for partial-assignment expansion builders (`orExpand`
and
`copyExpand`) that run a polynomial-time code builder on `(c, (min ℓ c.1, 2 ^ min ℓ c.1))`. -/
private theorem computableInO_expand_core {β γ : Type}
    {encOut : β ↪ List Bool} {encRaw : γ ↪ List Bool}
    {f : (Σ n, Circuit Unbounded.extSignature n 1) × ℕ → β}
    {buildRaw : (Σ n, Circuit Unbounded.extSignature n 1) × (ℕ × ℕ) → γ}
    (hbuild : ComputableInPolyTime buildRaw
      (encProd (Unbounded.encExtCircuit 1) (encProd encUnary encUnary)) encRaw)
    (heq : ∀ p, encRaw (buildRaw (p.1, (min p.2 p.1.1, 2 ^ min p.2 p.1.1))) = encOut (f p)) :
    ∃ C, ComputableInOWithOutput f
      (encProd (Unbounded.encExtCircuit 1) encUnary) encOut
      (fun p => ((Unbounded.encExtCircuit 1 p.1).length + 2 ^ min p.2 p.1.1 + p.2 + 1) ^ C)
      (fun p => ((Unbounded.encExtCircuit 1 p.1).length + 2 ^ min p.2 p.1.1 + p.2 + 1) ^ C) := by
  let encC := Unbounded.encExtCircuit 1
  let encIn := encProd encC encUnary
  have hkP : ComputableInPolyTime
      (fun p : (Σ n, Circuit Unbounded.extSignature n 1) × ℕ => min p.2 p.1.1) encIn encUnary := by
    have _ := (Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature)
      Unbounded.encExtOp 1).fst'
    polytime
  have hkBinP : ComputableInPolyTime
      (fun p : (Σ n, Circuit Unbounded.extSignature n 1) × ℕ => min p.2 p.1.1) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hkP
  obtain ⟨dk, _, hkDeg⟩ := hkP.exists_degree
  obtain ⟨dkb, _, hkbDeg⟩ := hkBinP.exists_degree
  obtain ⟨dr, _, hrDeg⟩ := hbuild.exists_degree
  have hpow : ComputableInOWithOutput
      (fun p : (Σ n, Circuit Unbounded.extSignature n 1) × ℕ => 2 ^ min p.2 p.1.1)
      encIn encUnary _ _ :=
    computableInO_pow2_unary.comp hkbDeg.inO
  have hargs : ComputableInOWithOutput
      (fun p : (Σ n, Circuit Unbounded.extSignature n 1) × ℕ =>
        (p.1, (min p.2 p.1.1, 2 ^ min p.2 p.1.1)))
      encIn (encProd encC (encProd encUnary encUnary)) _ _ :=
    (ComputableInOWithOutput.fst encC encUnary).prod (hkDeg.inO.prod hpow)
  have hcomp : ComputableInOWithOutput f encIn encOut _ _ :=
    (hrDeg.inO.comp hargs).of_enc_eq fun p => (heq p).symm
  let D := max (max dk dkb) 3 + 1
  let C := D * (dr + 1) + 4
  let Kconst := 8 ^ dr + 2 * 3 ^ D + 16
  have hdom : ∀ p : (Σ n, Circuit Unbounded.extSignature n 1) × ℕ,
      (encIn p).length + (((encIn p).length + 1) ^ dk + (((encIn p).length + 1) ^ dkb +
        (min p.2 p.1.1 + 1) * (2 ^ min p.2 p.1.1 + (min p.2 p.1.1 + 1) ^ 2))) +
        ((encProd encC (encProd encUnary encUnary)
          (p.1, (min p.2 p.1.1, 2 ^ min p.2 p.1.1))).length + 1) ^ dr ≤
      Kconst * (((Unbounded.encExtCircuit 1 p.1).length + 2 ^ min p.2 p.1.1 + p.2 + 1) ^ C + 1) :=
    fun p => by
      set E := (Unbounded.encExtCircuit 1 p.1).length
      set k := min p.2 p.1.1
      set B := E + 2 ^ k + p.2 + 1
      have hB1 : 1 ≤ B := Nat.succ_pos _
      have hD4 : 4 ≤ D := by dsimp only [D]; omega
      have hBC : ∀ e ≤ C, B ^ e ≤ B ^ C := fun e he => Nat.pow_le_pow_right hB1 he
      have hk_le : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
      have hlen_in : (encIn p).length + 1 ≤ 3 * B := by enc_len [encIn, encC, E, B]
      have hpow_le : ∀ e ≤ D, ((encIn p).length + 1) ^ e ≤ 3 ^ D * B ^ C := fun e he =>
        ((Nat.pow_le_pow_left hlen_in e).trans (Nat.pow_le_pow_right (by omega) he)).trans <|
          (Nat.mul_pow 3 B D).trans_le
            (Nat.mul_le_mul_left _ (hBC D (by dsimp only [C]; nlinarith)))
      have hpad_le : (k + 1) * (2 ^ k + (k + 1) ^ 2) ≤ 4 * B ^ C := by
        have hk1 : k + 1 ≤ B := by dsimp only [B]; omega
        have : B ≤ B ^ 2 := Nat.le_self_pow two_ne_zero B
        have h1 : (k + 1) * (2 ^ k + (k + 1) ^ 2) ≤ 4 * B ^ 3 := by
          have := Nat.pow_le_pow_left hk1 2
          nlinarith [show 2 ^ k ≤ B by dsimp only [B]; omega]
        exact h1.trans (Nat.mul_le_mul_left 4 (hBC 3 (by dsimp only [C]; nlinarith)))
      have harg_len : (encProd encC (encProd encUnary encUnary)
          (p.1, (k, 2 ^ k))).length + 1 ≤ 8 * B := by enc_len [encC, E, B]
      have hdr_le : ((encProd encC (encProd encUnary encUnary)
          (p.1, (k, 2 ^ k))).length + 1) ^ dr ≤ 8 ^ dr * B ^ C :=
        ((Nat.pow_le_pow_left harg_len dr).trans_eq (Nat.mul_pow 8 B dr)).trans
          (Nat.mul_le_mul_left _ (hBC dr (by dsimp only [C]; nlinarith)))
      have hin_C : (encIn p).length ≤ 3 * B ^ C := by
        have h1 := hBC 1 (by dsimp only [C]; omega)
        rw [pow_one] at h1
        omega
      have hdk := hpow_le dk (by dsimp only [D]; omega)
      have hdkb := hpow_le dkb (by dsimp only [D]; omega)
      have hdist : Kconst * (B ^ C + 1) =
          8 ^ dr * B ^ C + 3 ^ D * B ^ C + 3 ^ D * B ^ C + 16 * B ^ C + Kconst := by
        dsimp only [Kconst]
        ring
      rw [hdist]
      linarith only [hin_C, hdk, hdkb, hpad_le, hdr_le]
  refine ⟨C, hcomp.mono Kconst hdom fun p => ?_⟩
  have hsp : 2 ^ min p.2 p.1.1 + min p.2 p.1.1 ≤
      (min p.2 p.1.1 + 1) * (2 ^ min p.2 p.1.1 + (min p.2 p.1.1 + 1) ^ 2) :=
    (by nlinarith : 2 ^ min p.2 p.1.1 + min p.2 p.1.1 ≤
        1 * (2 ^ min p.2 p.1.1 + (min p.2 p.1.1 + 1) ^ 2)).trans
      (Nat.mul_le_mul_right _ (Nat.succ_pos _))
  exact (by dsimp only [Function.comp_apply, encIn, encC]; omega : _ ≤ _).trans (hdom p)

/-- **Multi-tape TM complexity of `orExpand`**: expanding the last `min ℓ c.1` inputs of `c` runs
in time and space `O((|enc c| + 2 ^ min ℓ c.1 + ℓ + 1) ^ C)` for a universal constant `C`. -/
theorem computableInO_orExpand :
    ∃ C, ComputableInOWithOutput
      (fun p : (Σ n, Circuit Unbounded.extSignature n 1) × ℕ => orExpand p.2 p.1)
      (encProd (Unbounded.encExtCircuit 1) encUnary) (Unbounded.encExtCircuit 1)
      (fun p => ((Unbounded.encExtCircuit 1 p.1).length + 2 ^ min p.2 p.1.1 + p.2 + 1) ^ C)
      (fun p => ((Unbounded.encExtCircuit 1 p.1).length + 2 ^ min p.2 p.1.1 + p.2 + 1) ^ C) :=
  computableInO_expand_core computableInPolyTime_orExpandCode fun p => by
    rw [Circuit.encCircuit_apply, ← orExpandCodeFromRaw_eq p.2 p.1]

/-! ### 2. Evaluating `SYM ∘ AND` satisfiability via Yates's algorithm (`symAndSAT`) -/

/-- Satisfiability of a compiled `(SymAndInstance, SymOutParam)` pair: checks whether some entry of
the Yates satisfied-AND count list `q.1.countList` is accepted by `q.2.eval`. -/
@[expose] def symAndSAT (q : SymAndInstance × SymOutParam) : Bool :=
  q.1.countList.any q.2.eval

/-- `symAndSAT (x, p)` is `true` iff `x.toSymAnd p.eval` is satisfiable. -/
theorem symAndSAT_eq_true_iff (q : SymAndInstance × SymOutParam) :
    symAndSAT q = true ↔ ∃ v : BitString q.1.n, (q.1.toSymAnd q.2.eval).eval v = true := by
  simp only [symAndSAT, List.any_eq_true]
  constructor
  · rintro ⟨cnt, hmem, hev⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hmem
    have hget := q.1.getElem_countList q.2.eval k hk
    refine ⟨(BitString.equivFin q.1.n).symm ⟨k, by simpa using hk⟩, ?_⟩
    simpa only [SymAnd.eval, SymAndInstance.toSymAnd, hget] using hev
  · rintro ⟨v, hv⟩
    let k : Fin (2 ^ q.1.n) := BitString.equivFin q.1.n v
    have hk : k.val < q.1.countList.length := by simp [k.isLt]
    refine ⟨q.1.countList[k.val]'hk, List.getElem_mem hk, ?_⟩
    rw [q.1.getElem_countList q.2.eval k.val hk]
    have hv' : (BitString.equivFin q.1.n).symm ⟨k.val, by simp [k.isLt]⟩ = v :=
      (BitString.equivFin q.1.n).symm_apply_apply v
    simpa only [SymAnd.eval, SymAndInstance.toSymAnd, hv'] using hv

/-- Shared monotonicity bounds for streaming an evaluation or fold over `x.countList` in time
`O((2 ^ x.n + (|enc x| + 1) ^ c) * (x.n + pLen + x.gates.length.size + 1) ^ c)`. -/
private theorem symAnd_countList_bounds (x : SymAndInstance) (inLen : ℕ) {pLen c₁ c K L_s : ℕ}
    (hc₁ : c₁ ≤ c) (hc1 : 1 ≤ c)
    (hin : inLen ≤ 2 * ((encSymAndInstance x).length + 1) +
      (x.n + pLen + x.gates.length.size + 1))
    (hLs : L_s ≤ K * (x.n + pLen + x.gates.length.size + 1) ^ c) :
    let E := (encSymAndInstance x).length + 1
    let P := x.n + pLen + x.gates.length.size + 1
    let T := (2 ^ x.n + E ^ c) * P ^ c
    inLen ≤ 3 * T ∧
      (2 ^ x.n + E ^ c₁) * (x.n + 1) ^ c₁ ≤ T ∧
      (x.countList.length + 1) * L_s ≤ 2 * K * T ∧
      L_s ≤ 2 * K * T ∧
      1 ≤ T := by
  set E := (encSymAndInstance x).length + 1
  set P := x.n + pLen + x.gates.length.size + 1
  set T := (2 ^ x.n + E ^ c) * P ^ c
  have hP1 : 1 ≤ P := Nat.succ_pos _
  have h2n : 1 ≤ 2 ^ x.n := Nat.one_le_pow _ _ (by decide)
  have hT1 : 1 ≤ T := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hP1)
  have hcnt : (2 ^ x.n + E ^ c₁) * (x.n + 1) ^ c₁ ≤ T :=
    Nat.mul_le_mul (Nat.add_le_add_left (Nat.pow_le_pow_right (Nat.succ_pos _) hc₁) _)
      ((Nat.pow_le_pow_left (by dsimp only [P]; omega) c₁).trans (Nat.pow_le_pow_right hP1 hc₁))
  have hstream : (x.countList.length + 1) * L_s ≤ 2 * K * T := by
    rw [SymAndInstance.length_countList]
    calc (2 ^ x.n + 1) * L_s
        ≤ (2 * 2 ^ x.n) * (K * P ^ c) := Nat.mul_le_mul (by omega) hLs
      _ = 2 * K * (2 ^ x.n * P ^ c) := by ring
      _ ≤ 2 * K * T := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have hE_T : E ≤ T := ((Nat.le_self_pow (by omega) E).trans (Nat.le_add_left _ _)).trans
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hP1))
  have hP_T : P ≤ T := (Nat.le_self_pow (by omega) P).trans (Nat.le_mul_of_pos_left _ (by omega))
  exact ⟨by omega, hcnt, hstream, (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hstream, hT1⟩

/-- **Multi-tape TM complexity of `symAndSAT`** ([Williams2014], Lemma 4.2 + streaming evaluation):
checking whether a compiled `(SymAndInstance, SymOutParam)` pair is satisfiable runs in time and
space `O((2 ^ x.n + (|enc x| + 1) ^ c) * (x.n + |enc p| + x.gates.length.size + 1) ^ c)`.
Crucially, the factor multiplying `2 ^ x.n` depends only on `x.n`, `|enc p|`, and the bit-length
`x.gates.length.size`, never on the full size `|enc x|`. -/
theorem computableInO_symAndSAT :
    ∃ c, ComputableInOWithOutput symAndSAT (encProd encSymAndInstance encSymOutParam) encBool
      (fun q => (2 ^ q.1.n + ((encSymAndInstance q.1).length + 1) ^ c) *
        (q.1.n + (encSymOutParam q.2).length + q.1.gates.length.size + 1) ^ c)
      (fun q => (2 ^ q.1.n + ((encSymAndInstance q.1).length + 1) ^ c) *
        (q.1.n + (encSymOutParam q.2).length + q.1.gates.length.size + 1) ^ c) := by
  obtain ⟨c₁, hcnt⟩ := computableInO_countList
  obtain ⟨d₂, hany⟩ := ComputableInOWithOutput.streamAnyWith SymOutParam.computableInPolyTime_eval
  have hstage1 : ComputableInOWithOutput
      (fun q : SymAndInstance × SymOutParam => (q.2, q.1.countList))
      (encProd encSymAndInstance encSymOutParam) (encProd encSymOutParam (encList encNat)) _ _ :=
    (ComputableInOWithOutput.snd encSymAndInstance encSymOutParam).prod
      (hcnt.comp (ComputableInOWithOutput.fst encSymAndInstance encSymOutParam))
  have hcomp :
    ComputableInOWithOutput symAndSAT (encProd encSymAndInstance encSymOutParam) encBool _ _ :=
    (hany.comp hstage1).of_enc_eq fun q => congrArg encBool rfl
  let c := max c₁ (d₂ + 2) + 1
  refine ⟨c, hcomp.mono 16 (fun q => ?_) (fun q => ?_)⟩
  all_goals
    set E := (encSymAndInstance q.1).length + 1
    set P := q.1.n + (encSymOutParam q.2).length + q.1.gates.length.size + 1
    set T := (2 ^ q.1.n + E ^ c) * P ^ c
    have hz : ∀ z ∈ q.1.countList, (encNat z).length ≤ q.1.gates.length.size := fun z hz => by
      rw [encNat_apply]
      simpa only [← Nat.size_eq_bits_len] using
        Nat.size_le_size (q.1.countList_le_gates_length hz)
    have hmaxLen : listMax (fun z => (encNat z).length) q.1.countList ≤ q.1.gates.length.size :=
      listMax_le hz
    have hP_d2 : ((encSymOutParam q.2).length +
        listMax (fun z => (encNat z).length) q.1.countList + 1) ^ d₂ ≤ 1 * P ^ c := by
      rw [one_mul]
      have hle : (encSymOutParam q.2).length +
          listMax (fun z => (encNat z).length) q.1.countList + 1 ≤ P := by dsimp only [P]; omega
      exact (Nat.pow_le_pow_left hle d₂).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [c]; omega))
    obtain ⟨hin_T, hcnt_le, hstream_le, hP_d2_T, hT1⟩ := symAnd_countList_bounds q.1
      (encProd encSymAndInstance encSymOutParam q).length
      (c₁ := c₁) (c := c) (K := 1) (by dsimp only [c]; omega) (by dsimp only [c]; omega)
      (by enc_len) hP_d2
    have hlist_T : (encList encNat q.1.countList).length ≤ 2 * T := by
      have hlistLen : (encList encNat q.1.countList).length ≤
          2 ^ q.1.n * (2 * q.1.gates.length.size + 1) := by
        simpa only [SymAndInstance.length_countList] using length_encList_le encNat _ hz
      have h1 : 2 ^ q.1.n * (2 * q.1.gates.length.size + 1) ≤ 2 * (2 ^ q.1.n * P) := by
        calc 2 ^ q.1.n * (2 * q.1.gates.length.size + 1)
            ≤ 2 ^ q.1.n * (2 * P) := Nat.mul_le_mul_left _ (by dsimp only [P]; omega)
          _ = 2 * (2 ^ q.1.n * P) := by ring
      have h2 : 2 ^ q.1.n * P ≤ T := Nat.mul_le_mul (Nat.le_add_right _ _)
        (Nat.le_self_pow (by dsimp only [c]; omega) P)
      omega
    dsimp only [E, P, T] at hT1 hcnt_le hstream_le hlist_T hP_d2_T hin_T ⊢
    omega

/-! ### 3. Elementary real-analysis dominance helpers -/

private theorem nthRoot_anti {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) (n : ℕ) :
    Nat.nthRoot r₂ n ≤ Nat.nthRoot r₁ n := by
  by_cases h0 : Nat.nthRoot r₂ n = 0
  · omega
  · have hpow2 : (Nat.nthRoot r₂ n) ^ r₂ ≤ n :=
      Nat.pow_nthRoot_le (n := r₂) (a := n) (Or.inl (by omega))
    have hpow1 : (Nat.nthRoot r₂ n) ^ r₁ ≤ n :=
      (Nat.pow_le_pow_right (by omega) hle).trans hpow2
    have hlt := Nat.lt_pow_nthRoot_add_one hr₁.ne' n
    by_contra hgt
    push Not at hgt
    have hge : Nat.nthRoot r₁ n + 1 ≤ Nat.nthRoot r₂ n := by omega
    have := (Nat.pow_le_pow_left hge r₁).trans hpow1
    omega

private theorem add_one_pow_le_two_pow_mul (y : ℝ) (K : ℕ) (hy : 0 ≤ y) :
    (y + 1) ^ K ≤ (2 : ℝ) ^ K * (y ^ K + 1) := by
  by_cases h1 : y ≤ 1
  · have hle : (y + 1) ^ K ≤ (2 : ℝ) ^ K :=
      pow_le_pow_left₀ (by linarith) (by linarith) K
    have hyK : 0 ≤ y ^ K := pow_nonneg hy K
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) K]
  · push Not at h1
    have hle : (y + 1) ^ K ≤ (2 * y) ^ K :=
      pow_le_pow_left₀ (by linarith) (by linarith) K
    rw [mul_pow] at hle
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) K]

private theorem nat_rpow_le_rpow_add_one (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (n : ℝ) ^ a ≤ (n : ℝ) ^ b + 1 := by
  cases n with
  | zero =>
    rw [Nat.cast_zero, Real.zero_rpow ha.ne', Real.zero_rpow (ha.trans_le hab).ne']
    norm_num
  | succ k =>
    have h1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hle := Real.rpow_le_rpow_of_exponent_le h1 hab
    linarith

private theorem pow_le_mul_two_rpow_half_rpow (p D : ℕ) (hp : 0 < p) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
      ((n : ℝ) + 1) ^ D ≤ M * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹)) := by
  set c : ℝ := (1 / 2 : ℝ) * Real.log 2
  have hc : 0 < c := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hcp : 0 < c ^ (p * D) := pow_pos hc (p * D)
  set M : ℝ := (2 : ℝ) ^ D * (((p * D).factorial : ℝ) / c ^ (p * D)) + 1
  have hM : 0 < M := by positivity
  refine ⟨M, hM, fun n => ?_⟩
  cases n with
  | zero =>
    have hinv : ((p : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hp.ne')
    simp only [Nat.cast_zero, zero_add, one_pow, Real.zero_rpow hinv, mul_zero, Real.rpow_zero,
      mul_one]
    have h0 : 0 ≤ (2 : ℝ) ^ D * (((p * D).factorial : ℝ) / c ^ (p * D)) := by positivity
    linarith
  | succ k =>
    set r : ℝ := ((k + 1 : ℕ) : ℝ)
    have hr1 : 1 ≤ r := by dsimp only [r]; cast_linarith
    have hr0 : 0 ≤ r := by linarith
    set x : ℝ := c * r ^ ((p : ℝ)⁻¹)
    have hx : 0 ≤ x := mul_nonneg hc.le (Real.rpow_nonneg hr0 _)
    have hexp : Real.exp x = (2 : ℝ) ^ ((1 / 2 : ℝ) * r ^ ((p : ℝ)⁻¹)) := by real_log [x, c]
    have hfac := Real.pow_div_factorial_le_exp x hx (p * D)
    rw [hexp] at hfac
    have hxpow : x ^ (p * D) = c ^ (p * D) * r ^ D := by real_log [x]
    rw [hxpow] at hfac
    have hfac_pos : (0 : ℝ) < ((p * D).factorial : ℝ) := by positivity
    have hrD : r ^ D ≤ (((p * D).factorial : ℝ) / c ^ (p * D)) *
        (2 : ℝ) ^ ((1 / 2 : ℝ) * r ^ ((p : ℝ)⁻¹)) := by
      have hmul := (div_le_iff₀ hfac_pos).1 hfac
      rw [div_mul_eq_mul_div, le_div_iff₀ hcp]
      linarith
    have hstep : (r + 1) ^ D ≤ (2 : ℝ) ^ D * r ^ D := by
      have : (r + 1) ^ D ≤ (2 * r) ^ D := pow_le_pow_left₀ (by linarith) (by linarith) D
      rwa [mul_pow] at this
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((1 / 2 : ℝ) * r ^ ((p : ℝ)⁻¹)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have h1 := mul_le_mul_of_nonneg_left hrD (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) D)
    dsimp only [M]
    nlinarith only [hstep, h1, h2pos]

private theorem two_rpow_sqrt_le_mul_two_rpow_sub (A B : ℝ) (hA : 0 ≤ A) (p : ℕ) (hp : 2 ≤ p) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
      (2 : ℝ) ^ (A * (n : ℝ) ^ (1 / 2 : ℝ) + B) ≤
        M * (2 : ℝ) ^ ((n : ℝ) - (1 / 2 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹)) := by
  set C : ℝ := (A + 1 / 2) ^ 2 + B + 1 / 2
  refine ⟨(2 : ℝ) ^ C, Real.rpow_pos_of_pos (by norm_num) C, fun n => ?_⟩
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
  have hp_inv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hp)
  have hroot : (n : ℝ) ^ ((p : ℝ)⁻¹) ≤ (n : ℝ) ^ (1 / 2 : ℝ) + 1 :=
    nat_rpow_le_rpow_add_one n (by positivity) hp_inv
  set t : ℝ := (n : ℝ) ^ (1 / 2 : ℝ)
  have ht0 : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have htsq : t ^ 2 = (n : ℝ) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hquad : 0 ≤ (t - (A + 1 / 2)) ^ 2 := sq_nonneg _
  have hmul_nonneg : 0 ≤ (A + 1 / 2) * t := mul_nonneg (by linarith) ht0
  dsimp only [C]
  nlinarith only [hroot, htsq, hquad, hmul_nonneg]

/-! ### 4. Williams's Theorem 4.1: faster-than-brute-force `ACC⁰-SAT` -/

/-- **Bounded-depth, bounded-size `ACC⁰[m]` circuit satisfiability**: single-output circuits over
`Unbounded.extSignature` with `MOD_m` gates of depth at most `d` and encoding length at most
`2 ^ (Nat.nthRoot q n + 1)` that are satisfiable. Because `n ^ (1 / q) < Nat.nthRoot q n + 1`,
every circuit of depth at most `d` and encoding length at most `2 ^ (n ^ (1 / q))` satisfies the
size bound. -/
@[expose] def ACC0SAT (d m q : ℕ) : Set (Σ n, Circuit Unbounded.extSignature n 1) :=
  {c | c ∈ SignatureCircuitSAT (Unbounded.extInterpretation (modGate m)) ∧
    c.2.depth ≤ d ∧
    (Unbounded.encExtCircuit 1 c).length ≤ 2 ^ (Nat.nthRoot q c.1 + 1)}

private def acc0GuardRaw (d q : ℕ) (p : (ℕ × ℕ) × ℕ) : Bool :=
  decide (p.1.1 ≤ d) && decide ((p.1.2 - 1).size ≤ Nat.nthRoot q p.2 + 1)

private def acc0Guard (d q : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) : Bool :=
  acc0GuardRaw d q ((c.2.depth, (Unbounded.encExtCircuit 1 c).length), c.1)

private theorem acc0Guard_eq_true_iff (d q : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    acc0Guard d q c = true ↔
      c.2.depth ≤ d ∧ (Unbounded.encExtCircuit 1 c).length ≤ 2 ^ (Nat.nthRoot q c.1 + 1) := by
  simp only [acc0Guard, acc0GuardRaw, Bool.and_eq_true, decide_eq_true_eq, Nat.size_sub_one_le_iff]

private theorem acc0Guard_of_rpow {d q : ℕ} (hq : q ≠ 0)
    (c : Σ n, Circuit Unbounded.extSignature n 1) (hd : c.2.depth ≤ d)
    (hsize : ((Unbounded.encExtCircuit 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ((q : ℝ)⁻¹))) :
    acc0Guard d q c = true := by
  rw [acc0Guard_eq_true_iff]
  refine ⟨hd, ?_⟩
  have hlt := Real.rpow_lt_natCast_nthRoot_add_one q c.1 hq
  have hpow : (2 : ℝ) ^ ((c.1 : ℝ) ^ ((q : ℝ)⁻¹)) ≤ ((2 ^ (Nat.nthRoot q c.1 + 1) : ℕ) : ℝ) := by
    real_log [hlt]
  exact_mod_cast hsize.trans hpow

section GuardPolyTime

private theorem computableInPolyTime_acc0GuardRaw (d q : ℕ) :
    ComputableInPolyTime (acc0GuardRaw d q)
      (encProd (encProd encUnary encUnary) encUnary) encBool := by
  realize_ppt [acc0GuardRaw]

private theorem computableInPolyTime_acc0Guard (d q : ℕ) :
    ComputableInPolyTime (acc0Guard d q) (Unbounded.encExtCircuit 1) encBool := by
  have := computableInPolyTime_acc0GuardRaw d q
  have := Circuit.computableInPolyTime_circuitDepth (σ := Unbounded.extSignature)
    Unbounded.encExtOp 1
  have := ComputableInPolyTime.encoding_length (Unbounded.encExtCircuit 1)
  have := (Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature)
    Unbounded.encExtOp 1).fst'
  realize_ppt [acc0Guard]

private theorem computableInPolyTime_nthRoot_unary (p_root : ℕ) :
    ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 => Nat.nthRoot p_root c.1)
      (Unbounded.encExtCircuit 1) encUnary :=
  .unary_nthRoot' (.const p_root)
    (Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature)
      Unbounded.encExtOp 1).fst'

end GuardPolyTime

private def acc0Pipeline (d m p_root : ℕ)
    (c : Σ n, Circuit Unbounded.extSignature n 1) : Bool :=
  symAndSAT (compileSymAndFixed (d + 2) m (orExpand (Nat.nthRoot p_root c.1) c))

private def acc0Decider (d m p_root q_root : ℕ)
    (c : Σ n, Circuit Unbounded.extSignature n 1) : Bool :=
  if acc0Guard d q_root c then acc0Pipeline d m p_root c else false

private theorem acc0Pipeline_eq_true_iff (d : ℕ) {m : ℕ} (hm : 0 < m) (p_root : ℕ)
    (c : Σ n, Circuit Unbounded.extSignature n 1) (hd : c.2.depth ≤ d) :
    acc0Pipeline d m p_root c = true ↔
      c ∈ SignatureCircuitSAT (Unbounded.extInterpretation (modGate m)) := by
  set c' := orExpand (Nat.nthRoot p_root c.1) c
  have hd' : c'.2.depth ≤ d + 2 := (depth_orExpand_le _ c).trans (Nat.add_le_add_right hd 2)
  rw [acc0Pipeline, symAndSAT_eq_true_iff,
    ← orExpand_mem_SignatureCircuitSAT_iff (Nat.nthRoot p_root c.1) c, mem_SignatureCircuitSAT]
  have hev := eval_compileSymAndFixed (d + 2) hm c' hd'
  set inst := (compileSymAndFixed (d + 2) m c').1
  set out := (compileSymAndFixed (d + 2) m c').2.eval
  have hn : inst.n = c'.1 := compileSymAndFixed_n (d + 2) m c'
  have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (S : SymAnd (Fin n₁)),
      (∃ v : BitString n₁, S.eval v = true) ↔
        ∃ v : BitString n₂, (h ▸ S : SymAnd (Fin n₂)).eval v = true := by
    rintro n _ rfl S; exact Iff.rfl
  rw [hcast inst.n c'.1 hn (inst.toSymAnd out), hev]

private theorem acc0Decider_eq_true_iff (d : ℕ) {m : ℕ} (hm : 0 < m) (p_root q_root : ℕ)
    (c : Σ n, Circuit Unbounded.extSignature n 1) :
    acc0Decider d m p_root q_root c = true ↔ c ∈ ACC0SAT d m q_root := by
  simp only [acc0Decider, ACC0SAT, Set.mem_ofPred_eq]
  cases h : acc0Guard d q_root c
  · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
    rintro ⟨_, hd, hsize⟩
    have := (acc0Guard_eq_true_iff d q_root c).2 ⟨hd, hsize⟩
    rw [h] at this
    exact Bool.false_ne_true this
  · obtain ⟨hd, hsize⟩ := (acc0Guard_eq_true_iff d q_root c).1 h
    simp only [↓reduceIte, acc0Pipeline_eq_true_iff d hm p_root c hd]
    exact ⟨fun hsat => ⟨hsat, hd, hsize⟩, fun ⟨hsat, _, _⟩ => hsat⟩

private abbrev acc0PipePolyConst (d m cL : ℕ) : ℕ :=
  let K := 5 ^ ((d + 2) * (m + 2)) + 1
  let B₀c := 3 * cL * ((m + 1) ^ 2 + 2)
  (4 * cL + 8) + (d + 2) * (m + 2) * (2 * ((B₀c + 2) * (2 * B₀c) ^ K + 1) + 1) +
    ((2 * B₀c) ^ K + 1) + 4

/-- Shared polynomial bound on the streaming parameter `n' + paramLen + gatesLen.size + 1` of a
compiled `SYM ∘ AND` circuit (`compileSymAndFixed` or `compileMultiSumFixed`). -/
private theorem acc0_compiled_poly_bound (d m n n' ℓ' cL headLen paramLen gatesLen : ℕ)
    (mods : List ℕ) (hcL : 1 ≤ cL) (hn' : n' ≤ n) (hℓ'_le : ℓ' + 1 ≤ cL * (n + 1))
    (hhead : headLen ≤ (2 * cL + 3) * (n + 1))
    (hgates : gatesLen ≤ 2 ^ (2 * (3 * ((m + 1) ^ 2 + ℓ' + 1))) ^ 5 ^ ((d + 2) * (m + 2)))
    (hmods_len : mods.length ≤ (d + 2) * (m + 2))
    (hmods_bound : ∀ M₀ ∈ mods,
      M₀ ≤ 2 ^ ((3 * ((m + 1) ^ 2 + ℓ' + 1) + 2) *
        (2 * (3 * ((m + 1) ^ 2 + ℓ' + 1))) ^ 5 ^ ((d + 2) * (m + 2))))
    (hparam : ∀ B, (∀ M₀ ∈ mods, M₀.size ≤ B) →
      paramLen ≤ 2 * headLen + mods.length * (2 * B + 1) + 1) :
    n' + paramLen + gatesLen.size + 1 ≤
      acc0PipePolyConst d m cL * (n + 1) ^ (5 ^ ((d + 2) * (m + 2)) + 1) := by
  set K0 := 5 ^ ((d + 2) * (m + 2))
  set K := K0 + 1
  set B₀c := 3 * cL * ((m + 1) ^ 2 + 2)
  set B₀ := 3 * ((m + 1) ^ 2 + ℓ' + 1)
  have hK2 : 2 ≤ K := by
    have : 1 ≤ K0 := Nat.one_le_pow _ _ (by decide)
    omega
  have hB₀_le : B₀ ≤ B₀c * (n + 1) := by
    have h1 : (m + 1) ^ 2 ≤ cL * ((m + 1) ^ 2 * (n + 1)) := by
      have : 1 ≤ cL * (n + 1) := Nat.mul_pos hcL (Nat.succ_pos n)
      nlinarith
    dsimp only [B₀, B₀c]
    nlinarith only [hℓ'_le, h1]
  have hsize_pow2 : ∀ a b : ℕ, a ≤ 2 ^ b → a.size ≤ b + 1 := fun a b hab =>
    Nat.size_le.2 (hab.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self b)))
  have h1_nK : 1 ≤ (n + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hn1_K : n + 1 ≤ (n + 1) ^ K := Nat.le_self_pow (by omega) (n + 1)
  have h2B₀_K0 : (2 * B₀) ^ K0 ≤ (2 * B₀c) ^ K * (n + 1) ^ K0 :=
    ((Nat.pow_le_pow_left (by nlinarith only [hB₀_le] : 2 * B₀ ≤ 2 * B₀c * (n + 1)) K0).trans_eq
      (Nat.mul_pow _ _ _)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by dsimp only [B₀c]; positivity) (by omega)))
  have hgates_sz : gatesLen.size ≤ ((2 * B₀c) ^ K + 1) * (n + 1) ^ K := by
    have h1 := hsize_pow2 _ _ hgates
    have h2 : (2 * B₀) ^ K0 ≤ (2 * B₀c) ^ K * (n + 1) ^ K :=
      h2B₀_K0.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)))
    nlinarith only [h1, h2, h1_nK]
  have hmods_sz : ∀ M₀ ∈ mods,
      M₀.size ≤ ((B₀c + 2) * (2 * B₀c) ^ K + 1) * (n + 1) ^ K := fun M₀ hM₀ => by
    have h1 := hsize_pow2 _ _ (hmods_bound M₀ hM₀)
    have hmul : (B₀ + 2) * (2 * B₀) ^ K0 ≤ (B₀c + 2) * (2 * B₀c) ^ K * (n + 1) ^ K := by
      calc (B₀ + 2) * (2 * B₀) ^ K0
          ≤ ((B₀c + 2) * (n + 1)) * ((2 * B₀c) ^ K * (n + 1) ^ K0) :=
            Nat.mul_le_mul (by nlinarith only [hB₀_le]) h2B₀_K0
        _ = (B₀c + 2) * (2 * B₀c) ^ K * (n + 1) ^ K := by
            rw [show K = K0 + 1 from rfl, pow_succ]
            ring
    nlinarith only [h1, hmul, h1_nK]
  have hout_len : paramLen ≤
      (2 * (2 * cL + 3) + (d + 2) * (m + 2) * (2 * ((B₀c + 2) * (2 * B₀c) ^ K + 1) + 1) + 1) *
        (n + 1) ^ K := by
    have h1 := hparam _ hmods_sz
    have hinner : 2 * (((B₀c + 2) * (2 * B₀c) ^ K + 1) * (n + 1) ^ K) + 1 ≤
        (2 * ((B₀c + 2) * (2 * B₀c) ^ K + 1) + 1) * (n + 1) ^ K := by
      nlinarith only [h1_nK]
    have h2 : mods.length * (2 * (((B₀c + 2) * (2 * B₀c) ^ K + 1) * (n + 1) ^ K) + 1) ≤
        (d + 2) * (m + 2) * (2 * ((B₀c + 2) * (2 * B₀c) ^ K + 1) + 1) * (n + 1) ^ K :=
      (Nat.mul_le_mul hmods_len hinner).trans_eq (by ring)
    have hhead_K : headLen ≤ (2 * cL + 3) * (n + 1) ^ K :=
      hhead.trans (Nat.mul_le_mul_left _ hn1_K)
    nlinarith only [h1, hhead_K, h2, h1_nK]
  have hn'_le : n' ≤ (n + 1) ^ K := by omega
  dsimp only [acc0PipePolyConst, K, K0, B₀c] at hn'_le hout_len hgates_sz h1_nK ⊢
  nlinarith only [hn'_le, hout_len, hgates_sz, h1_nK]

/-- Polynomial bound on the per-element streaming parameter
`q.1.n + |enc q.2| + q.1.gates.length.size + 1` of the compiled `SYM ∘ AND` circuit. -/
private theorem acc0_pipe_poly_bound (d : ℕ) {m : ℕ} (hm : 0 < m) (n ℓ : ℕ)
    (c : Σ n', Circuit Unbounded.extSignature n' 1) (hn : c.1 = n) (hℓ_le_n : ℓ ≤ n)
    (hlog_c' : Nat.log 2 ((orExpand ℓ c).1 + (orExpand ℓ c).2.size) + 2 ≤ 8 * (ℓ + 1)) :
    let q := compileSymAndFixed (d + 2) m (orExpand ℓ c)
    q.1.n + (encSymOutParam q.2).length + q.1.gates.length.size + 1 ≤
      acc0PipePolyConst d m 8 * (n + 1) ^ (5 ^ ((d + 2) * (m + 2)) + 1) := by
  set c' := orExpand ℓ c
  obtain ⟨hqn, _, hqgates, hqth, hqmods_len, hqmods_bound⟩ :=
    compileSymAndFixed_bounds (d + 2) hm c'
  have hℓ'_le : (Nat.log 2 (c'.1 + c'.2.size) + 1) + 1 ≤ 8 * (n + 1) :=
    hlog_c'.trans (Nat.mul_le_mul_left 8 (by omega))
  have hth_sz : (compileSymAndFixed (d + 2) m c').2.thresh.size ≤ (2 * 8 + 3) * (n + 1) := by
    have h1 : (compileSymAndFixed (d + 2) m c').2.thresh.size ≤
        2 * (Nat.log 2 (c'.1 + c'.2.size) + 1) + 2 + 1 :=
      Nat.size_le.2 (hqth.le.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
    omega
  exact acc0_compiled_poly_bound d m n (compileSymAndFixed (d + 2) m c').1.n
    (Nat.log 2 (c'.1 + c'.2.size) + 1) 8 (compileSymAndFixed (d + 2) m c').2.thresh.size
    (encSymOutParam (compileSymAndFixed (d + 2) m c').2).length
    (compileSymAndFixed (d + 2) m c').1.gates.length (compileSymAndFixed (d + 2) m c').2.mods
    (by decide) (by rw [hqn, orExpand_n, hn]; omega) hℓ'_le hth_sz hqgates hqmods_len hqmods_bound
    fun _ hB => length_encSymOutParam_le _ hB

/-- An upper bound `x ≤ a * 2 ^ ℓ` raised to the `k`-th power. -/
private theorem pow_le_pow_mul_two_pow {x a ℓ : ℕ} (h : x ≤ a * 2 ^ ℓ) (k : ℕ) :
    x ^ k ≤ a ^ k * 2 ^ (k * ℓ) :=
  (Nat.pow_le_pow_left h k).trans_eq (by rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm ℓ])

/-- Pure arithmetic integer bounds on every pipeline stage for a guarded input. -/
private theorem acc0_guarded_nat_bounds (K dg dr C_exp C_comp C_sat c_expLen c_compLen : ℕ)
    (hK2 : 2 ≤ K) (n ℓ L s c'n c's len_c' len_x : ℕ)
    (hL_le : L ≤ 2 ^ (ℓ + 1)) (hn_le_L : n ≤ L) (hs_le_L : s ≤ L)
    (hc'n : c'n = n - ℓ) (hc's : c's ≤ 2 ^ ℓ * (s + 1) + 4)
    (hexpLen : len_c' ≤ c_expLen * ((L + (L + 1) ^ dr + (L + 2 ^ ℓ + ℓ + 1) ^ C_exp) + 1))
    (hcompLen : len_x ≤ c_compLen *
      ((L + (L + 1) ^ dr + (L + 2 ^ ℓ + ℓ + 1) ^ C_exp) +
        (len_c' + 1) ^ C_comp * 2 ^ (C_comp * (Nat.log 2 (c'n + c's) + 2) ^ K) + 1)) :
    let E_exp := C_exp * (dr + 1) + dr + 10
    let E_comp := C_comp * (C_exp + dr + 1) + C_comp * 8 ^ K + 10
    let E_all := (C_sat + 1) * (E_comp + E_exp + dg + dr + 10)
    let C_raw := 4 * (c_compLen + 2) *
      ((2 * c_expLen + 2) * (6 ^ (C_exp + dr + dg + 2) + 2)) ^ (C_comp + 2) + 4
    let T_e := L + (L + 1) ^ dr + (L + 2 ^ ℓ + ℓ + 1) ^ C_exp
    let T_c := (len_c' + 1) ^ C_comp * 2 ^ (C_comp * (Nat.log 2 (c'n + c's) + 2) ^ K)
    Nat.log 2 (c'n + c's) + 2 ≤ 8 * (ℓ + 1) ∧
      (L + 1) ^ dg ≤ C_raw * 2 ^ (E_all * (ℓ + 1) ^ K) ∧
      T_e ≤ C_raw * 2 ^ ((E_comp + E_exp) * (ℓ + 1) ^ K) ∧
      T_c ≤ C_raw * 2 ^ ((E_comp + E_exp) * (ℓ + 1) ^ K) ∧
      len_x + 1 ≤ C_raw * 2 ^ ((E_comp + E_exp) * (ℓ + 1) ^ K) := by
  intro E_exp E_comp E_all C_raw T_e T_c
  have h2ℓ : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by ring
  have h2ℓ_pos : 1 ≤ 2 ^ ℓ := Nat.one_le_pow _ _ (by decide)
  have hℓ_le_2ℓ : ℓ ≤ 2 ^ ℓ := Nat.lt_two_pow_self.le
  have hL1_le : L + 1 ≤ 3 * 2 ^ ℓ := by omega
  have hlog_c' : Nat.log 2 (c'n + c's) + 2 ≤ 8 * (ℓ + 1) := by
    have h4 : 2 ^ (2 * ℓ + 4) = 16 * (2 ^ ℓ * 2 ^ ℓ) := by ring
    have h5 : 2 ^ ℓ * (s + 1) ≤ 2 ^ ℓ * (3 * 2 ^ ℓ) := Nat.mul_le_mul_left _ (by omega)
    have hlog : Nat.log 2 (c'n + c's) < 2 * ℓ + 4 := by
      rcases Nat.eq_zero_or_pos (c'n + c's) with h0 | hpos
      · rw [h0, Nat.log_zero_right]
        omega
      · exact (Nat.log_lt_iff_lt_pow (by decide) hpos.ne').2 (by
          rw [h4]
          nlinarith only [hc's, h5, h2ℓ_pos, (by omega : c'n ≤ 2 * 2 ^ ℓ)])
    omega
  have h2le : ∀ k ≤ C_exp + dr + 1, 2 ^ (k * ℓ) ≤ 2 ^ ((C_exp + dr + 1) * ℓ) := fun k hk =>
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right ℓ hk)
  have h6le : ∀ a k, a ≤ 6 → k ≤ C_exp + dr → a ^ k ≤ 6 ^ (C_exp + dr) := fun a k ha hk =>
    (Nat.pow_le_pow_left ha k).trans (Nat.pow_le_pow_right (by decide) hk)
  have hT_exp_le : T_e ≤ 6 ^ (C_exp + dr + 1) * 2 ^ ((C_exp + dr + 1) * ℓ) := by
    have hA1 : L ≤ 2 * (6 ^ (C_exp + dr) * 2 ^ ((C_exp + dr + 1) * ℓ)) :=
      (by rw [Nat.one_mul]; omega : L ≤ 2 * 2 ^ (1 * ℓ)).trans (Nat.mul_le_mul_left 2
        ((h2le 1 (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide)))))
    have hA2 := (pow_le_pow_mul_two_pow hL1_le dr).trans
      (Nat.mul_le_mul (h6le 3 dr (by decide) (by omega)) (h2le dr (by omega)))
    have hA3 := (pow_le_pow_mul_two_pow (by omega : L + 2 ^ ℓ + ℓ + 1 ≤ 5 * 2 ^ ℓ) C_exp).trans
      (Nat.mul_le_mul (h6le 5 C_exp (by decide) (by omega)) (h2le C_exp (by omega)))
    dsimp only [T_e]
    rw [pow_succ', Nat.mul_assoc]
    omega
  have hlen_c' : len_c' + 1 ≤
      (2 * c_expLen + 2) * 6 ^ (C_exp + dr + 1) * 2 ^ ((C_exp + dr + 1) * ℓ) := by
    have h1 : 1 ≤ 6 ^ (C_exp + dr + 1) * 2 ^ ((C_exp + dr + 1) * ℓ) :=
      Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.two_pow_pos _)
    have hle1 :=
      hexpLen.trans (Nat.mul_le_mul_left c_expLen (Nat.add_le_add_right hT_exp_le 1))
    rw [Nat.mul_assoc]
    nlinarith only [hle1, h1]
  have hℓ_powK : ℓ ≤ (ℓ + 1) ^ K :=
    (Nat.le_succ ℓ).trans (Nat.le_self_pow (by omega) (ℓ + 1))
  have hT_comp_le : T_c ≤
      ((2 * c_expLen + 2) * 6 ^ (C_exp + dr + 1)) ^ C_comp *
        2 ^ ((C_comp * (C_exp + dr + 1) + C_comp * 8 ^ K) * (ℓ + 1) ^ K) := by
    have hlog_pow : (Nat.log 2 (c'n + c's) + 2) ^ K ≤ 8 ^ K * (ℓ + 1) ^ K :=
      (Nat.pow_le_pow_left hlog_c' K).trans_eq (Nat.mul_pow _ _ _)
    have hexp_le : C_comp * ((C_exp + dr + 1) * ℓ) +
        C_comp * (Nat.log 2 (c'n + c's) + 2) ^ K ≤
        (C_comp * (C_exp + dr + 1) + C_comp * 8 ^ K) * (ℓ + 1) ^ K := by
      nlinarith only [Nat.mul_le_mul_left (C_comp * (C_exp + dr + 1)) hℓ_powK,
        Nat.mul_le_mul_left C_comp hlog_pow]
    dsimp only [T_c]
    calc _ ≤ ((2 * c_expLen + 2) * 6 ^ (C_exp + dr + 1)) ^ C_comp *
          2 ^ (C_comp * ((C_exp + dr + 1) * ℓ) + C_comp * (Nat.log 2 (c'n + c's) + 2) ^ K) := by
          rw [pow_add 2 (C_comp * ((C_exp + dr + 1) * ℓ)), ← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (pow_le_pow_mul_two_pow hlen_c' C_comp)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp_le)
  have hE_exp_ge : (C_exp + dr + 1) * ℓ ≤ (E_comp + E_exp) * (ℓ + 1) ^ K := by
    have hA : C_exp + dr + 1 ≤ E_comp + E_exp := by
      dsimp only [E_comp, E_exp]
      have hce : C_exp ≤ C_exp * (dr + 1) := Nat.le_mul_of_pos_right C_exp (Nat.succ_pos dr)
      omega
    exact Nat.mul_le_mul hA hℓ_powK
  have hE_comp_ge : (C_comp * (C_exp + dr + 1) + C_comp * 8 ^ K) * (ℓ + 1) ^ K ≤
      (E_comp + E_exp) * (ℓ + 1) ^ K := by
    refine Nat.mul_le_mul_right _ ?_
    dsimp only [E_comp, E_exp]; omega
  set base := (2 * c_expLen + 2) * (6 ^ (C_exp + dr + dg + 2) + 2)
  have hbase_pos : 1 ≤ base := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have h6_base : ∀ k ≤ C_exp + dr + dg + 2, 6 ^ k ≤ 6 ^ (C_exp + dr + dg + 2) + 2 := fun k hk =>
    (Nat.pow_le_pow_right (by decide) hk).trans (Nat.le_add_right _ 2)
  have hbase_self : base ≤ base ^ (C_comp + 2) := Nat.le_self_pow (by omega) base
  have hpow_le : ((2 * c_expLen + 2) * 6 ^ (C_exp + dr + 1)) ^ C_comp ≤ base ^ (C_comp + 2) :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (h6_base _ (by omega))) C_comp).trans
      (Nat.pow_le_pow_right hbase_pos (by omega))
  have h6_le_pow : 6 ^ (C_exp + dr + 1) ≤ base ^ (C_comp + 2) :=
    ((h6_base _ (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans hbase_self
  have hC_raw_eq : C_raw = 4 * (c_compLen + 2) * base ^ (C_comp + 2) + 4 := rfl
  have hpow_le_Craw : base ^ (C_comp + 2) ≤ C_raw := by
    rw [hC_raw_eq]
    exact (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_right _ 4)
  have hguard_le : (L + 1) ^ dg ≤ C_raw * 2 ^ (E_all * (ℓ + 1) ^ K) := by
    have h2 : 3 ^ dg ≤ C_raw := (Nat.pow_le_pow_left (by decide : 3 ≤ 6) dg).trans
      ((h6_base dg (by omega)).trans
        ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (hbase_self.trans hpow_le_Craw)))
    have h3 : dg * ℓ ≤ E_all * (ℓ + 1) ^ K :=
      Nat.mul_le_mul (by
        dsimp only [E_all]
        exact (by omega : dg ≤ E_comp + E_exp + dg + dr + 10).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos C_sat))) hℓ_powK
    exact (pow_le_pow_mul_two_pow hL1_le dg).trans
      (Nat.mul_le_mul h2 (Nat.pow_le_pow_right (by decide) h3))
  set W := 2 ^ ((E_comp + E_exp) * (ℓ + 1) ^ K)
  have hT1' : T_e ≤ base ^ (C_comp + 2) * W :=
    hT_exp_le.trans (Nat.mul_le_mul h6_le_pow (Nat.pow_le_pow_right (by decide) hE_exp_ge))
  have hT2' : T_c ≤ base ^ (C_comp + 2) * W :=
    hT_comp_le.trans (Nat.mul_le_mul hpow_le (Nat.pow_le_pow_right (by decide) hE_comp_ge))
  have hlen_x : len_x + 1 ≤ C_raw * W := by
    have h1_BW : 1 ≤ base ^ (C_comp + 2) * W :=
      Nat.mul_pos (Nat.one_le_pow _ _ hbase_pos) (Nat.two_pow_pos _)
    have hle := hcompLen.trans (Nat.mul_le_mul_left c_compLen
      (by omega : T_e + T_c + 1 ≤ 3 * (base ^ (C_comp + 2) * W)))
    rw [hC_raw_eq]
    nlinarith only [hle, h1_BW]
  exact ⟨hlog_c', hguard_le, hT1'.trans (Nat.mul_le_mul_right _ hpow_le_Craw),
    hT2'.trans (Nat.mul_le_mul_right _ hpow_le_Craw), hlen_x⟩

/-- Pure real-analytic combination of the guarded pipeline stage bounds into the Williams
`O(2 ^ (n - (1 / 2) * n ^ (1 / p_root)))` envelope. -/
private theorem acc0_guarded_real_combine (K p_root C_sat E_sum E_all C_raw P_const : ℕ)
    (hK_pos : 0 < K) (hp_pos : 0 < p_root) (hp2 : 2 ≤ p_root) (h2K_le : 2 * K ≤ p_root)
    (hE_le : E_sum ≤ E_all) (hE_sat_le : C_sat * E_sum ≤ E_all) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ (n T_g T_e T_c len_x P_term : ℕ),
      let ℓ := Nat.nthRoot p_root n
      T_g ≤ C_raw * 2 ^ (E_all * (ℓ + 1) ^ K) →
      T_e ≤ C_raw * 2 ^ (E_sum * (ℓ + 1) ^ K) →
      T_c ≤ C_raw * 2 ^ (E_sum * (ℓ + 1) ^ K) →
      len_x + 1 ≤ C_raw * 2 ^ (E_sum * (ℓ + 1) ^ K) →
      P_term ≤ P_const * (n + 1) ^ K →
      ((T_g + (T_e + T_c + (2 ^ (n - ℓ) + (len_x + 1) ^ C_sat) * P_term ^ C_sat) : ℕ) : ℝ) ≤
        M * (2 : ℝ) ^ ((n : ℝ) - (1 / 2 : ℝ) * (n : ℝ) ^ ((p_root : ℝ)⁻¹)) + M := by
  let D_poly : ℕ := K * C_sat + 1
  obtain ⟨M_poly, hM_poly_pos, hM_poly⟩ := pow_le_mul_two_rpow_half_rpow p_root D_poly hp_pos
  let A_real : ℝ := (E_all : ℝ) * (2 : ℝ) ^ K + 1
  let B_real : ℝ := 2 * (E_all : ℝ) * (2 : ℝ) ^ K + 10
  obtain ⟨M_sub, hM_sub_pos, hM_sub⟩ :=
    two_rpow_sqrt_le_mul_two_rpow_sub A_real B_real (by positivity) p_root hp2
  let M_real : ℝ := 3 * (C_raw : ℝ) * M_sub +
      (P_const : ℝ) ^ C_sat * (2 * M_poly + (C_raw : ℝ) ^ C_sat * M_poly * M_sub) + 2
  obtain ⟨M, hM⟩ := exists_nat_ge M_real
  have hM2 : 2 ≤ M := by
    have hnn : (0 : ℝ) ≤ 3 * (C_raw : ℝ) * M_sub +
        (P_const : ℝ) ^ C_sat * (2 * M_poly + (C_raw : ℝ) ^ C_sat * M_poly * M_sub) := by
      positivity
    have hle : (2 : ℝ) ≤ (M : ℝ) := by dsimp only [M_real] at hM; linarith
    exact_mod_cast hle
  refine ⟨M, hM2, fun n T_g T_e T_c len_x P_term hguard_le hT1_le hT2_le hlen_x hP_le => ?_⟩
  set ℓ := Nat.nthRoot p_root n
  have hℓ_le_n : ℓ ≤ n := Nat.nthRoot_le_self hp_pos n
  set target : ℝ := (2 : ℝ) ^ ((n : ℝ) - (1 / 2 : ℝ) * (n : ℝ) ^ ((p_root : ℝ)⁻¹))
  have htarget_pos : 0 < target := Real.rpow_pos_of_pos (by norm_num) _
  have hpow2_ell : ((2 ^ (E_all * (ℓ + 1) ^ K) : ℕ) : ℝ) *
      (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) ^ ((p_root : ℝ)⁻¹)) ≤ M_sub * target := by
    have hℓ_rpow : (ℓ : ℝ) ≤ (n : ℝ) ^ ((p_root : ℝ)⁻¹) :=
      Nat.cast_nthRoot_le_rpow p_root n hp_pos.ne'
    have hℓ1_pow : ((ℓ : ℝ) + 1) ^ K ≤
        (2 : ℝ) ^ K * (((n : ℝ) ^ ((p_root : ℝ)⁻¹)) ^ K + 1) := by
      have h1 : ((ℓ : ℝ) + 1) ^ K ≤ ((n : ℝ) ^ ((p_root : ℝ)⁻¹) + 1) ^ K :=
        pow_le_pow_left₀ (by positivity) (by linarith) K
      exact h1.trans (add_one_pow_le_two_pow_mul _ K (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    have hrpow_K : ((n : ℝ) ^ ((p_root : ℝ)⁻¹)) ^ K ≤ (n : ℝ) ^ (1 / 2 : ℝ) + 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      have hpos : (0 : ℝ) < (p_root : ℝ)⁻¹ * (K : ℝ) := by positivity
      have hle : (p_root : ℝ)⁻¹ * (K : ℝ) ≤ 1 / 2 := by
        rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        cast_linarith
      exact nat_rpow_le_rpow_add_one n hpos hle
    have hroot_half : (n : ℝ) ^ ((p_root : ℝ)⁻¹) ≤ (n : ℝ) ^ (1 / 2 : ℝ) + 1 := by
      have hp_inv : (p_root : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp2)
      exact nat_rpow_le_rpow_add_one n (by positivity) hp_inv
    have hexp_bound : ((E_all * (ℓ + 1) ^ K : ℕ) : ℝ) +
        (1 / 2 : ℝ) * (n : ℝ) ^ ((p_root : ℝ)⁻¹) ≤
        A_real * (n : ℝ) ^ (1 / 2 : ℝ) + B_real := by
      push_cast
      have hE0 : (0 : ℝ) ≤ (E_all : ℝ) := Nat.cast_nonneg E_all
      have h2K0 : (0 : ℝ) ≤ (2 : ℝ) ^ K := by positivity
      have hn_half : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_nonneg (Nat.cast_nonneg n) _
      have hcomb : ((ℓ : ℝ) + 1) ^ K ≤ (2 : ℝ) ^ K * ((n : ℝ) ^ (1 / 2 : ℝ) + 2) := by
        nlinarith only [hℓ1_pow, hrpow_K, h2K0]
      have hmul := mul_le_mul_of_nonneg_left hcomb hE0
      dsimp only [A_real, B_real]
      nlinarith only [hmul, hroot_half, hn_half]
    exact (by real_log [hexp_bound] : _ ≤ (2 : ℝ) ^ (A_real * (n : ℝ) ^ (1 / 2 : ℝ) + B_real)).trans
      (hM_sub n)
  have hpow2_ell_alone : ((2 ^ (E_all * (ℓ + 1) ^ K) : ℕ) : ℝ) ≤ M_sub * target := by
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) ^ ((p_root : ℝ)⁻¹)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hpos : (0 : ℝ) ≤ ((2 ^ (E_all * (ℓ + 1) ^ K) : ℕ) : ℝ) := by positivity
    nlinarith only [hpow2_ell, hge1, hpos]
  have hpoly_real : (((n + 1) ^ (K * C_sat) : ℕ) : ℝ) ≤
      M_poly * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) ^ ((p_root : ℝ)⁻¹)) := by
    have h1 : (((n + 1) ^ (K * C_sat) : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ D_poly := by
      push_cast
      have hge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact pow_le_pow_right₀ hge (by dsimp only [D_poly]; omega)
    exact h1.trans (hM_poly n)
  have h2sub_real : ((2 ^ (n - ℓ) : ℕ) : ℝ) ≤
      2 * (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) ^ ((p_root : ℝ)⁻¹)) := by
    have hlt := Real.rpow_lt_natCast_nthRoot_add_one p_root n hp_pos.ne'
    have hsub : ((n - ℓ : ℕ) : ℝ) ≤ (n : ℝ) - (n : ℝ) ^ ((p_root : ℝ)⁻¹) + 1 := by
      rw [Nat.cast_sub hℓ_le_n]
      linarith
    real_log [hsub]
  have hE_sat : C_sat * (E_sum * (ℓ + 1) ^ K) ≤ E_all * (ℓ + 1) ^ K := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hE_sat_le
  have hterm : ∀ v E : ℕ, E ≤ E_all → v ≤ C_raw * 2 ^ (E * (ℓ + 1) ^ K) →
      (v : ℝ) ≤ (C_raw : ℝ) * M_sub * target := fun v E hE hv => by
    have hcast : (v : ℝ) ≤ (C_raw : ℝ) * ((2 ^ (E_all * (ℓ + 1) ^ K) : ℕ) : ℝ) := by
      exact_mod_cast hv.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hE)))
    nlinarith only [hcast, hpow2_ell_alone, (Nat.cast_nonneg C_raw : (0 : ℝ) ≤ C_raw)]
  set T_s : ℕ := (2 ^ (n - ℓ) + (len_x + 1) ^ C_sat) * P_term ^ C_sat
  have hterm_sat : (T_s : ℝ) ≤
      ((P_const : ℝ) ^ C_sat * (2 * M_poly + (C_raw : ℝ) ^ C_sat * M_poly * M_sub)) * target := by
    have hP_pow : P_term ^ C_sat ≤ P_const ^ C_sat * (n + 1) ^ (K * C_sat) := by
      calc _ ≤ (P_const * (n + 1) ^ K) ^ C_sat := Nat.pow_le_pow_left hP_le C_sat
        _ = P_const ^ C_sat * ((n + 1) ^ K) ^ C_sat := Nat.mul_pow _ _ _
        _ = P_const ^ C_sat * (n + 1) ^ (K * C_sat) := by rw [← pow_mul]
    have hx_pow : (len_x + 1) ^ C_sat ≤ C_raw ^ C_sat * 2 ^ (E_all * (ℓ + 1) ^ K) := by
      calc _ ≤ (C_raw * 2 ^ (E_sum * (ℓ + 1) ^ K)) ^ C_sat := Nat.pow_le_pow_left hlen_x C_sat
        _ = C_raw ^ C_sat * (2 ^ (E_sum * (ℓ + 1) ^ K)) ^ C_sat := Nat.mul_pow _ _ _
        _ = C_raw ^ C_sat * 2 ^ (C_sat * (E_sum * (ℓ + 1) ^ K)) := by
            rw [← pow_mul, Nat.mul_comm _ C_sat]
        _ ≤ C_raw ^ C_sat * 2 ^ (E_all * (ℓ + 1) ^ K) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hE_sat)
    have hnat : T_s ≤ (2 ^ (n - ℓ) + C_raw ^ C_sat * 2 ^ (E_all * (ℓ + 1) ^ K)) *
        (P_const ^ C_sat * (n + 1) ^ (K * C_sat)) :=
      Nat.mul_le_mul (Nat.add_le_add_left hx_pow _) hP_pow
    have hcast : (T_s : ℝ) ≤
        (((2 ^ (n - ℓ) : ℕ) : ℝ) +
          (C_raw : ℝ) ^ C_sat * ((2 ^ (E_all * (ℓ + 1) ^ K) : ℕ) : ℝ)) *
          ((P_const : ℝ) ^ C_sat * (((n + 1) ^ (K * C_sat) : ℕ) : ℝ)) := by
      exact_mod_cast hnat
    have hpart1 : ((2 ^ (n - ℓ) : ℕ) : ℝ) * (((n + 1) ^ (K * C_sat) : ℕ) : ℝ) ≤
        2 * M_poly * target := by real_log [target, h2sub_real, hpoly_real]
    have hpart2 : ((2 ^ (E_all * (ℓ + 1) ^ K) : ℕ) : ℝ) * (((n + 1) ^ (K * C_sat) : ℕ) : ℝ) ≤
        M_poly * M_sub * target :=
      (mul_le_mul_of_nonneg_left hpoly_real
        (by positivity : (0 : ℝ) ≤ ((2 ^ (E_all * (ℓ + 1) ^ K) : ℕ) : ℝ))).trans
        (by nlinarith only [hpow2_ell, hM_poly_pos])
    have hP0 : (0 : ℝ) ≤ (P_const : ℝ) ^ C_sat := by positivity
    linarith only [hcast, mul_le_mul_of_nonneg_left hpart1 hP0, mul_le_mul_of_nonneg_left hpart2
      (mul_nonneg hP0 (by positivity : (0 : ℝ) ≤ (C_raw : ℝ) ^ C_sat))]
  have hcoeff_le : 3 * (C_raw : ℝ) * M_sub +
      (P_const : ℝ) ^ C_sat * (2 * M_poly + (C_raw : ℝ) ^ C_sat * M_poly * M_sub) ≤ M_real :=
    le_add_of_nonneg_right zero_le_two
  have hM_nonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hsum_cast : ((T_g + (T_e + T_c + T_s) : ℕ) : ℝ) =
      (T_g : ℝ) + (T_e : ℝ) + (T_c : ℝ) + (T_s : ℝ) := by push_cast; ring
  nlinarith only [hsum_cast, hterm T_g E_all le_rfl hguard_le, hterm T_e E_sum hE_le hT1_le,
    hterm T_c E_sum hE_le hT2_le, hterm_sat, hcoeff_le, hM, htarget_pos, hM_nonneg]

/-- Shared guarded-pipeline stage combiner backing both `acc0_guarded_real_bound` (`ACC⁰-SAT`) and
`exists_acc0_sharpSatCounter` (`#ACC⁰-SAT`). -/
private theorem acc0_guarded_pipeline_real_bound (d m dg dr C_exp C_comp C_sat
    c_expLen c_compLen P_const : ℕ) :
    let K := 5 ^ ((d + 2) * (m + 2)) + 1
    let p_root := 2 * K + 2
    let q_root := 4 * K + 4
    ∃ M : ℕ, 2 ≤ M ∧ ∀ (c : Σ n, Circuit Unbounded.extSignature n 1)
      (c'n c's len_c' len_x P_term : ℕ),
      acc0Guard d q_root c = true →
      let ℓ := Nat.nthRoot p_root c.1
      let L := (Unbounded.encExtCircuit 1 c).length
      let T_e := L + (L + 1) ^ dr + (L + 2 ^ ℓ + ℓ + 1) ^ C_exp
      let T_c := (len_c' + 1) ^ C_comp * 2 ^ (C_comp * (Nat.log 2 (c'n + c's) + 2) ^ K)
      c'n = c.1 - ℓ →
      c's ≤ 2 ^ ℓ * (c.2.size + 1) + 4 →
      len_c' ≤ c_expLen * (T_e + 1) →
      len_x ≤ c_compLen * (T_e + T_c + 1) →
      (Nat.log 2 (c'n + c's) + 2 ≤ 8 * (ℓ + 1) → P_term ≤ P_const * (c.1 + 1) ^ K) →
      ((((L + 1) ^ dg + (T_e + T_c + (2 ^ (c.1 - ℓ) + (len_x + 1) ^ C_sat) * P_term ^ C_sat)) :
        ℕ) : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - (1 / 2 : ℝ) * (c.1 : ℝ) ^ ((p_root : ℝ)⁻¹)) + M := by
  intro K p_root q_root
  have hK2 : 2 ≤ K := by
    have : 1 ≤ 5 ^ ((d + 2) * (m + 2)) := Nat.one_le_pow _ _ (by decide)
    dsimp only [K]
    omega
  have hp_pos : 0 < p_root := by dsimp only [p_root]; omega
  let E_exp : ℕ := C_exp * (dr + 1) + dr + 10
  let E_comp : ℕ := C_comp * (C_exp + dr + 1) + C_comp * 8 ^ K + 10
  let E_all : ℕ := (C_sat + 1) * (E_comp + E_exp + dg + dr + 10)
  let C_raw : ℕ := 4 * (c_compLen + 2) *
    ((2 * c_expLen + 2) * (6 ^ (C_exp + dr + dg + 2) + 2)) ^ (C_comp + 2) + 4
  have hE_sum_le : E_comp + E_exp ≤ E_comp + E_exp + dg + dr + 10 := by omega
  obtain ⟨M, hM2, hcomb⟩ := acc0_guarded_real_combine K p_root C_sat (E_comp + E_exp) E_all
    C_raw P_const (by omega) hp_pos (by dsimp only [p_root]; omega) (by dsimp only [p_root]; omega)
    (hE_sum_le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos C_sat)))
    (Nat.mul_le_mul (Nat.le_succ C_sat) hE_sum_le)
  refine ⟨M, hM2, fun c c'n c's len_c' len_x P_term hguard hc'n hc's hexp hcomp hP => ?_⟩
  obtain ⟨_, hL_bound⟩ := (acc0Guard_eq_true_iff d q_root c).1 hguard
  have hL_le : (Unbounded.encExtCircuit 1 c).length ≤ 2 ^ (Nat.nthRoot p_root c.1 + 1) :=
    hL_bound.trans (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (nthRoot_anti hp_pos (by dsimp only [p_root, q_root]; omega) c.1) 1))
  obtain ⟨hlog_c', hguard_le, hT1_le, hT2_le, hlen_x⟩ :=
    acc0_guarded_nat_bounds K dg dr C_exp C_comp C_sat c_expLen c_compLen hK2 c.1
      (Nat.nthRoot p_root c.1) (Unbounded.encExtCircuit 1 c).length c.2.size c'n c's len_c' len_x
      hL_le (Circuit.le_length_encCircuit (σ := Unbounded.extSignature) Unbounded.encExtOp c)
      (Circuit.size_le_length_encCircuit (σ := Unbounded.extSignature) Unbounded.encExtOp c)
      hc'n hc's hexp hcomp
  exact hcomb c.1 _ _ _ _ _ hguard_le hT1_le hT2_le hlen_x (hP hlog_c')

private abbrev acc0RootP (d m : ℕ) : ℕ := 2 * (5 ^ ((d + 2) * (m + 2)) + 1) + 2
private abbrev acc0RootQ (d m : ℕ) : ℕ := 4 * (5 ^ ((d + 2) * (m + 2)) + 1) + 4

private theorem acc0RootParams_spec (d m : ℕ) :
    0 < acc0RootQ d m ∧ (0 : ℝ) < acc0RootQ d m ∧
      (acc0RootQ d m : ℝ)⁻¹ < (acc0RootP d m : ℝ)⁻¹ ∧ (acc0RootP d m : ℝ)⁻¹ < 1 := by
  have hp_pos : (0 : ℝ) < acc0RootP d m := by positivity
  have hq_pos : (0 : ℝ) < acc0RootQ d m := by positivity
  have hp_lt_q : (acc0RootP d m : ℝ) < acc0RootQ d m := by
    exact_mod_cast (by unfold acc0RootP acc0RootQ; omega : acc0RootP d m < acc0RootQ d m)
  have hp_gt1 : (1 : ℝ) < acc0RootP d m := by
    exact_mod_cast (by unfold acc0RootP; omega : 1 < acc0RootP d m)
  exact ⟨by unfold acc0RootQ; omega, hq_pos, inv_strictAnti₀ hp_pos hp_lt_q,
    inv_lt_one_of_one_lt₀ hp_gt1⟩

/-- Shared guarded three-stage (`expand → compile → evalSym`) pipeline complexity and real-analytic
envelope backing both `computableInO_acc0Decider` (`ACC⁰-SAT`) and `exists_acc0_sharpSatCounter`
(`#ACC⁰-SAT`). -/
private theorem computableInO_acc0_guarded_pipeline {α π γ : Type}
    {encA : α ↪ List Bool} {encP : π ↪ List Bool} {encOut : γ ↪ List Bool}
    (d m : ℕ)
    (expand : (Σ n, Circuit Unbounded.extSignature n 1) × ℕ → α)
    (expandN expandS : α → ℕ)
    (compile : α → SymAndInstance × π)
    (evalSym : SymAndInstance × π → γ)
    (defaultOut : γ) (P_const : ℕ)
    (hexp : ∃ C_exp,
      ComputableInOWithOutput expand (encProd (Unbounded.encExtCircuit 1) encUnary) encA
      (fun p => ((Unbounded.encExtCircuit 1 p.1).length + 2 ^ min p.2 p.1.1 + p.2 + 1) ^ C_exp)
      (fun p => ((Unbounded.encExtCircuit 1 p.1).length + 2 ^ min p.2 p.1.1 + p.2 + 1) ^ C_exp))
    (hcomp : ∃ C_comp, ComputableInOWithOutput compile encA (encProd encSymAndInstance encP)
      (fun a => ((encA a).length + 1) ^ C_comp *
        2 ^ (C_comp * (Nat.log 2 (expandN a + expandS a) + 2) ^ (5 ^ ((d + 2) * (m + 2)) + 1)))
      (fun a => ((encA a).length + 1) ^ C_comp *
        2 ^ (C_comp * (Nat.log 2 (expandN a + expandS a) + 2) ^ (5 ^ ((d + 2) * (m + 2)) + 1))))
    (hsat : ∃ C_sat, ComputableInOWithOutput evalSym (encProd encSymAndInstance encP) encOut
      (fun q => (2 ^ q.1.n + ((encSymAndInstance q.1).length + 1) ^ C_sat) *
        (q.1.n + (encP q.2).length + q.1.gates.length.size + 1) ^ C_sat)
      (fun q => (2 ^ q.1.n + ((encSymAndInstance q.1).length + 1) ^ C_sat) *
        (q.1.n + (encP q.2).length + q.1.gates.length.size + 1) ^ C_sat))
    (hexpN : ∀ ℓ c, expandN (expand (c, ℓ)) = c.1 - min ℓ c.1)
    (hexpS : ∀ ℓ c, expandS (expand (c, ℓ)) ≤ 2 ^ min ℓ c.1 * (c.2.size + 1) + 4)
    (hcompN : ∀ a, (compile a).1.n = expandN a)
    (hpoly : ∀ c ℓ, ℓ ≤ c.1 →
      Nat.log 2 (expandN (expand (c, ℓ)) + expandS (expand (c, ℓ))) + 2 ≤ 8 * (ℓ + 1) →
      let q := compile (expand (c, ℓ))
      q.1.n + (encP q.2).length + q.1.gates.length.size + 1 ≤
        P_const * (c.1 + 1) ^ (5 ^ ((d + 2) * (m + 2)) + 1)) :
    let p_root := acc0RootP d m
    let q_root := acc0RootQ d m
    ∃ (T : (Σ n, Circuit Unbounded.extSignature n 1) → ℕ) (e M : ℕ),
      ComputableInOWithOutput
        (fun c => if acc0Guard d q_root c then
            evalSym (compile (expand (c, Nat.nthRoot p_root c.1)))
          else defaultOut)
        (Unbounded.encExtCircuit 1) encOut T T ∧
      (∀ c, acc0Guard d q_root c = true →
        (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - (1 / 2 : ℝ) * (c.1 : ℝ) ^ ((p_root : ℝ)⁻¹)) + M) ∧
      (∀ c, acc0Guard d q_root c = false →
        (T c : ℝ) ≤ M * ((Unbounded.encExtCircuit 1 c).length + 1 : ℝ) ^ e + M) := by
  obtain ⟨dg, _, hguardDeg⟩ := (computableInPolyTime_acc0Guard d (acc0RootQ d m)).exists_degree
  obtain ⟨dr, _, hrootDeg⟩ := (computableInPolyTime_nthRoot_unary (acc0RootP d m)).exists_degree
  obtain ⟨C_exp, hexp⟩ := hexp
  have hstage1 := hexp.comp
    ((ComputableInOWithOutput.id' (encMid := Unbounded.encExtCircuit 1)).prod hrootDeg.inO)
  obtain ⟨c_expLen, hexpLen⟩ := hstage1.length_le
  obtain ⟨C_comp, hcomp⟩ := hcomp
  have hstage2 := hcomp.comp hstage1
  obtain ⟨c_compLen, hcompLen⟩ := hstage2.length_le
  obtain ⟨C_sat, hsat⟩ := hsat
  have hite := hguardDeg.inO.ite ((hsat.comp hstage2).of_enc_eq fun _ => rfl)
    (ComputableInOWithOutput.const defaultOut)
  let T (c : Σ n, Circuit Unbounded.extSignature n 1) : ℕ :=
    let L := (Unbounded.encExtCircuit 1 c).length
    let ℓ := Nat.nthRoot (acc0RootP d m) c.1
    let c' := expand (c, ℓ)
    let q := compile c'
    (L + 1) ^ dg + if acc0Guard d (acc0RootQ d m) c then
      (L + (L + 1) ^ dr + (L + 2 ^ min ℓ c.1 + ℓ + 1) ^ C_exp) +
        ((encA c').length + 1) ^ C_comp *
          2 ^ (C_comp * (Nat.log 2 (expandN c' + expandS c') + 2) ^ (5 ^ ((d + 2) * (m + 2)) + 1)) +
        (2 ^ q.1.n + ((encSymAndInstance q.1).length + 1) ^ C_sat) *
          (q.1.n + (encP q.2).length + q.1.gates.length.size + 1) ^ C_sat
    else L
  have hT_machine : ComputableInOWithOutput
      (fun c => if acc0Guard d (acc0RootQ d m) c then
          evalSym (compile (expand (c, Nat.nthRoot (acc0RootP d m) c.1)))
        else defaultOut)
      (Unbounded.encExtCircuit 1) encOut T T := by
    refine hite.mono 2 (fun c => ?_) (fun c => ?_)
    all_goals
      dsimp only [T, Function.comp_apply]
      split_ifs <;> omega
  obtain ⟨M, hM2, hpipe⟩ := acc0_guarded_pipeline_real_bound d m dg dr C_exp C_comp C_sat
    c_expLen c_compLen P_const
  refine ⟨T, dg + 1, M, hT_machine, fun c hguard => ?_, fun c hnoguard => ?_⟩
  · have hℓ_le_n : Nat.nthRoot (acc0RootP d m) c.1 ≤ c.1 :=
      Nat.nthRoot_le_self (by unfold acc0RootP; omega) c.1
    have hmin_ℓ : min (Nat.nthRoot (acc0RootP d m) c.1) c.1 = Nat.nthRoot (acc0RootP d m) c.1 :=
      Nat.min_eq_left hℓ_le_n
    set c' := expand (c, Nat.nthRoot (acc0RootP d m) c.1)
    set q := compile c'
    have hqn : q.1.n = c.1 - Nat.nthRoot (acc0RootP d m) c.1 := by rw [hcompN, hexpN, hmin_ℓ]
    have hlen_x_le : (encSymAndInstance q.1).length ≤
        (encProd encSymAndInstance encP q).length := by enc_len
    have hexp_c := hexpLen c
    have hcomp_c := hlen_x_le.trans (hcompLen c)
    dsimp only [Function.comp_apply] at hexp_c hcomp_c
    dsimp only [T]
    rw [hguard, hmin_ℓ, hqn]
    rw [hmin_ℓ] at hexp_c hcomp_c
    simp only [↓reduceIte]
    exact hpipe c (expandN c') (expandS c') (encA c').length (encSymAndInstance q.1).length
      (c.1 - Nat.nthRoot (acc0RootP d m) c.1 + (encP q.2).length + q.1.gates.length.size + 1)
      hguard (by rw [hexpN, hmin_ℓ]) (by rw [← hmin_ℓ]; exact hexpS _ c) hexp_c hcomp_c fun hlog =>
        by rw [← hqn]; exact hpoly c (Nat.nthRoot (acc0RootP d m) c.1) hℓ_le_n hlog
  · dsimp only [T] at hnoguard ⊢
    rw [hnoguard]
    simp only [Bool.false_eq_true, ↓reduceIte]
    set E := (Unbounded.encExtCircuit 1 c).length
    have hge : (1 : ℝ) ≤ (E : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) E]
    have h1 : (E : ℝ) + 1 ≤ ((E : ℝ) + 1) ^ (dg + 1) := le_self_pow₀ hge (Nat.succ_ne_zero dg)
    have h2 : ((E : ℝ) + 1) ^ dg ≤ ((E : ℝ) + 1) ^ (dg + 1) := pow_le_pow_right₀ hge dg.le_succ
    cast_nlinarith [h1, h2, hge]

/-- Combined resource bound for `acc0Decider`: on guarded inputs (`acc0Guard d q_root c = true`)
both time and space are `O(2 ^ (c.1 - (1 / 2) * c.1 ^ (1 / p_root)))`, and on unguarded inputs
both are polynomial in `|enc c|`. -/
private theorem computableInO_acc0Decider (d : ℕ) {m : ℕ} (hm : 0 < m) :
    let p_root := acc0RootP d m
    let q_root := acc0RootQ d m
    ∃ (T : (Σ n, Circuit Unbounded.extSignature n 1) → ℕ) (e M : ℕ),
      ComputableInOWithOutput (acc0Decider d m p_root q_root)
        (Unbounded.encExtCircuit 1) encBool T T ∧
      (∀ c, acc0Guard d q_root c = true →
        (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - (1 / 2 : ℝ) * (c.1 : ℝ) ^ ((p_root : ℝ)⁻¹)) + M) ∧
      (∀ c, acc0Guard d q_root c = false →
        (T c : ℝ) ≤ M * ((Unbounded.encExtCircuit 1 c).length + 1 : ℝ) ^ e + M) :=
  computableInO_acc0_guarded_pipeline d m (fun p => orExpand p.2 p.1)
    (fun a => a.1) (fun a => a.2.size) (compileSymAndFixed (d + 2) m) symAndSAT false
    (acc0PipePolyConst d m 8) computableInO_orExpand (computableInO_compileSymAndFixed (d + 2) m)
    computableInO_symAndSAT orExpand_n
    (fun ℓ c => by
      rw [orExpand_size]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_succ _)) (by decide))
    (compileSymAndFixed_n (d + 2) m)
    (fun c ℓ hℓ hlog => acc0_pipe_poly_bound d hm c.1 ℓ c rfl hℓ hlog)

/-- **Williams's Theorem 4.1 (promise form)** ([Williams2014], Theorem 4.1, Section 4.2, p. 17):
for every constant depth `d` and modulus `m > 0`, there exist `0 < ε < δ < 1` and `c₀ > 0` and a
native multi-tape Turing machine decider `decideSAT` (running in time and space `O(T)`) such that
for every single-output `ACC⁰[m]` circuit `c` of depth at most `d` and encoding length at most
`2 ^ (c.1 ^ ε)`, `decideSAT c` decides satisfiability of `c` in time and space
`O(2 ^ (c.1 - c₀ * c.1 ^ δ))`. -/
theorem exists_acc0SAT_decider (d : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      ∃ (decideSAT : (Σ n, Circuit Unbounded.extSignature n 1) → Bool)
        (T : (Σ n, Circuit Unbounded.extSignature n 1) → ℕ),
        ComputableInOWithOutput decideSAT (Unbounded.encExtCircuit 1) encBool T T ∧
        (∀ c, c.2.depth ≤ d →
          ((Unbounded.encExtCircuit 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
          (decideSAT c = true ↔
            c ∈ SignatureCircuitSAT (Unbounded.extInterpretation (modGate m)))) ∧
        ∃ M : ℕ, ∀ c, c.2.depth ≤ d →
          ((Unbounded.encExtCircuit 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
          (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M := by
  obtain ⟨hq_nat, hq_pos, hpq_inv, hp_inv_lt1⟩ := acc0RootParams_spec d m
  obtain ⟨T, _, M, hcomp, hT_guard, _⟩ := computableInO_acc0Decider d hm
  refine ⟨(acc0RootQ d m : ℝ)⁻¹, (acc0RootP d m : ℝ)⁻¹, 1 / 2,
    inv_pos.2 hq_pos, hpq_inv, hp_inv_lt1, by norm_num,
    acc0Decider d m (acc0RootP d m) (acc0RootQ d m), T, hcomp,
    fun c hd hsize => ?_, M, fun c hd hsize => ?_⟩
  · have hguard := acc0Guard_of_rpow hq_nat.ne' c hd hsize
    rw [acc0Decider_eq_true_iff d hm (acc0RootP d m) (acc0RootQ d m) c]
    have hL := (acc0Guard_eq_true_iff d (acc0RootQ d m) c).1 hguard
    simp only [ACC0SAT, Set.mem_ofPred_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, hd, hL.2⟩⟩
  · exact hT_guard c (acc0Guard_of_rpow hq_nat.ne' c hd hsize)

/-- **Williams's Theorem 4.1 (`DecidableInTimeO` language form)**: for every constant depth `d` and
modulus `m > 0`, there exist `q > 0`, `0 < δ < 1`, `c₀ > 0`, and `e` such that `ACC0SAT d m q`
(which contains all satisfiable depth-`≤ d` `ACC⁰[m]` circuits of encoding length at most
`2 ^ (n ^ (1 / q))`) is decidable in time `O(2 ^ (n - c₀ * n ^ δ))` on guarded instances plus
`O((|enc c| + 1) ^ e)`. -/
theorem decidableInTimeO_ACC0SAT (d : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ (q : ℕ) (δ c₀ : ℝ) (e : ℕ), 0 < q ∧ (q : ℝ)⁻¹ < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      DecidableInTimeO (ACC0SAT d m q) (Unbounded.encExtCircuit 1) fun c =>
        (if c.2.depth ≤ d ∧ (Unbounded.encExtCircuit 1 c).length ≤ 2 ^ (Nat.nthRoot q c.1 + 1)
          then (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) else 0) +
        ((Unbounded.encExtCircuit 1 c).length + 1 : ℝ) ^ e := by
  obtain ⟨hq_nat, _, hpq_inv, hp_inv_lt1⟩ := acc0RootParams_spec d m
  obtain ⟨T, e, M, hcomp, hT_guard, hT_noguard⟩ := computableInO_acc0Decider d hm
  refine ⟨acc0RootQ d m, (acc0RootP d m : ℝ)⁻¹, 1 / 2, e, hq_nat,
    hpq_inv, hp_inv_lt1, by norm_num, ?_⟩
  have hbase : DecidableInTimeO (ACC0SAT d m (acc0RootQ d m)) (Unbounded.encExtCircuit 1)
      (fun c => (T c : ℝ)) :=
    DecidableInTimeO.of_computableInO hcomp
      (fun c => (acc0Decider_eq_true_iff d hm (acc0RootP d m) (acc0RootQ d m) c).symm)
      (fun _ => le_rfl)
  refine hbase.mono M (fun c => ?_) (fun c => by split_ifs <;> positivity)
  by_cases hg : c.2.depth ≤ d ∧
      (Unbounded.encExtCircuit 1 c).length ≤ 2 ^ (Nat.nthRoot (acc0RootQ d m) c.1 + 1)
  · have htrue : acc0Guard d (acc0RootQ d m) c = true :=
      (acc0Guard_eq_true_iff d (acc0RootQ d m) c).2 hg
    have hle := hT_guard c htrue
    simp only [hg, and_self, ↓reduceIte]
    have hpos : (0 : ℝ) ≤ ((Unbounded.encExtCircuit 1 c).length + 1 : ℝ) ^ e := by positivity
    nlinarith only [hle, hpos, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  · have hfalse : acc0Guard d (acc0RootQ d m) c = false := by
      cases h : acc0Guard d (acc0RootQ d m) c
      · rfl
      · exact absurd ((acc0Guard_eq_true_iff d (acc0RootQ d m) c).1 h) hg
    have hle := hT_noguard c hfalse
    simp only [hg, ↓reduceIte, zero_add]
    exact hle

/-! ### 5. Exact `#ACC⁰[m]-SAT` via multi-output Beigel–Tarui sum compilation -/

private def copyExpand (ℓ : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) : MultiOutACC0 :=
  let k := min ℓ c.1
  let n' := c.1 - k
  let N := 2 ^ k
  ⟨n', N, ⟨appendCopies n' c.1 c.2.size c.2.program N,
    copyOutWire n' c.1 c.2.size (c.2.outputs 0) N⟩⟩

private theorem depth_copyExpand_le (ℓ : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    (copyExpand ℓ c).circuit.depth ≤ c.2.depth + 1 := by
  rw [← Circuit.depthWith_one, Circuit.depthWith_le_iff]
  intro a
  rw [Program.wireDepthsWith_one]
  exact (appendCopies_wireDepths_copyOutWire _ _ _ _ _ _ a).trans
    (Nat.add_le_add_right (c.2.outputDepths_le_depth 0) 1)

private theorem sum_sumEval_copyExpand (ℓ m : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    ∑ x : BitString (c.1 - min ℓ c.1), (copyExpand ℓ c).sumEval m x =
      (Finset.univ.filter fun y : BitString c.1 =>
        c.2.eval (Unbounded.extInterpretation (modGate m)) y 0 = true).card := by
  have heq : ∑ x : BitString (c.1 - min ℓ c.1), (copyExpand ℓ c).sumEval m x =
      ∑ p : BitString (c.1 - min ℓ c.1) × Fin (2 ^ min ℓ c.1),
        (c.2.eval (Unbounded.extInterpretation (modGate m))
          (splitBitStringEquiv c.1 (min ℓ c.1) (Nat.min_le_right ℓ c.1) p) 0).toNat := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => congrArg Bool.toNat ?_
    exact appendCopies_trace_copyOutWire _ _ _ _ _ _ _ _
  rw [heq, Equiv.sum_comp (splitBitStringEquiv c.1 (min ℓ c.1) (Nat.min_le_right ℓ c.1))
    (fun y => (c.2.eval (Unbounded.extInterpretation (modGate m)) y 0).toNat),
    Finset.card_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  cases c.2.eval (Unbounded.extInterpretation (modGate m)) y 0 <;> rfl

private def copyExpandCodeFromRaw
    (p : (ℕ × (List (Unbounded.ExtOp × List ℕ) × List ℕ)) × (ℕ × ℕ)) :
    ℕ × (ℕ × (List (Unbounded.ExtOp × List ℕ) × List ℕ)) :=
  let n := p.1.1
  let gatesRaw := p.1.2.1
  let s := gatesRaw.length
  let out0 := p.1.2.2.getD 0 0
  let k := p.2.1
  let N := p.2.2
  let n' := n - k
  let body := (List.range N).flatMap fun a =>
    gatesRaw.map fun g => (g.1, g.2.map (orExpandWire n' n s a))
  let outs := (List.range N).map fun a => orExpandWire n' n s a out0
  (n', (N, ([(.ac (.or 0), []), (.ac (.and 0), [])] ++ body, outs)))

private theorem copyExpandCodeFromRaw_eq (ℓ : ℕ)
    (c : Σ n, Circuit Unbounded.extSignature n 1) :
    copyExpandCodeFromRaw ((c.1, c.2.code), (min ℓ c.1, 2 ^ min ℓ c.1)) =
      ((copyExpand ℓ c).numInputs,
        ((copyExpand ℓ c).numOutputs, (copyExpand ℓ c).circuit.code)) := by
  set k := min ℓ c.1
  set n' := c.1 - k
  set N := 2 ^ k
  have hn' : n' ≤ c.1 := Nat.sub_le c.1 k
  have hs : c.2.code.1.length = c.2.size := Circuit.length_code_fst c.2
  have hout0 : c.2.code.2.getD 0 0 = (c.2.outputs 0).toNat := by simp [Circuit.code]
  rw [copyExpandCodeFromRaw]
  simp only [hs, hout0, copyExpand]
  dsimp only [k, n', N]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · simpa only [Circuit.code] using (appendCopies_code hn' c.2.size c.2.program N).symm
  · refine List.ext_getElem (by simp [Circuit.code]) fun i hi1 _ => ?_
    simp only [Circuit.code, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact (copyOutWire_toNat hn' c.2.size (c.2.outputs 0) N ⟨i, by simpa using hi1⟩).symm

private theorem computableInPolyTime_copyExpandCode :
    ComputableInPolyTime
      (fun p : (Σ n, Circuit Unbounded.extSignature n 1) × (ℕ × ℕ) =>
        copyExpandCodeFromRaw ((p.1.1, p.1.2.code), p.2))
      (encProd (Unbounded.encExtCircuit 1) (encProd encUnary encUnary))
      (encProd encUnary (encProd encUnary (Circuit.encCode Unbounded.encExtOp))) := by
  have hraw : ComputableInPolyTime copyExpandCodeFromRaw
      (encProd encRawCirc (encProd encUnary encUnary))
      (encProd encUnary (encProd encUnary (Circuit.encCode Unbounded.encExtOp))) := by
    have := computableInPolyTime_orExpandWire
    realize_ppt [copyExpandCodeFromRaw]
  have := Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature) Unbounded.encExtOp 1
  realize_ppt

private theorem computableInO_copyExpand :
    ∃ C, ComputableInOWithOutput
      (fun p : (Σ n, Circuit Unbounded.extSignature n 1) × ℕ => copyExpand p.2 p.1)
      (encProd (Unbounded.encExtCircuit 1) encUnary) encMultiOutACC0
      (fun p => ((Unbounded.encExtCircuit 1 p.1).length + 2 ^ min p.2 p.1.1 + p.2 + 1) ^ C)
      (fun p => ((Unbounded.encExtCircuit 1 p.1).length + 2 ^ min p.2 p.1.1 + p.2 + 1) ^ C) :=
  computableInO_expand_core computableInPolyTime_copyExpandCode fun p => by
    rw [encMultiOutACC0_apply, ← copyExpandCodeFromRaw_eq p.2 p.1]

private def symAndSharpSAT (q : SymAndInstance × SymCountParam) : ℕ :=
  q.1.countList.foldl (fun acc cnt => acc + q.2.decodeCount cnt) 0

private theorem symAndSharpSAT_eq_sum (q : SymAndInstance × SymCountParam) :
    symAndSharpSAT q =
      ∑ x : BitString q.1.n, q.2.decodeCount ((q.1.toSymAnd (fun _ => false)).count x) := by
  have hcl : q.1.countList = List.ofFn fun k : Fin (2 ^ q.1.n) =>
      (q.1.toSymAnd (fun _ => false)).count ((BitString.equivFin q.1.n).symm k) := by
    refine List.ext_getElem (by simp) fun k hk _ => ?_
    rw [List.getElem_ofFn, q.1.getElem_countList (fun _ => false) k hk]
  rw [symAndSharpSAT, ← List.foldl_map (f := q.2.decodeCount) (g := (· + ·)),
    ← List.sum_eq_foldl, hcl, List.map_ofFn, List.sum_ofFn]
  exact Equiv.sum_comp (BitString.equivFin q.1.n).symm
    (fun x => q.2.decodeCount ((q.1.toSymAnd (fun _ => false)).count x))

private theorem nestedMod_le (mods : List ℕ) (z : ℕ) : SymOutParam.nestedMod mods z ≤ z := by
  induction mods with
  | nil => exact le_rfl
  | cons M rest ih => exact (Nat.mod_le _ _).trans ih

private theorem decodeCount_le (p : SymCountParam) (z : ℕ) : p.decodeCount z ≤ z + 1 := by
  rw [SymCountParam.decodeCount]
  refine Nat.div_le_of_le_mul ?_
  have h1 : SymOutParam.nestedMod p.mods z ≤ z := nestedMod_le p.mods z
  have h2 : 2 ^ (p.seedBits - 1) ≤ 2 ^ p.seedBits :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have h3 : 1 ≤ 2 ^ p.seedBits := Nat.one_le_pow _ _ (by decide)
  nlinarith

private theorem computableInO_symAndSharpSAT :
    ∃ c, ComputableInOWithOutput symAndSharpSAT (encProd encSymAndInstance encSymCountParam) encNat
      (fun q => (2 ^ q.1.n + ((encSymAndInstance q.1).length + 1) ^ c) *
        (q.1.n + (encSymCountParam q.2).length + q.1.gates.length.size + 1) ^ c)
      (fun q => (2 ^ q.1.n + ((encSymAndInstance q.1).length + 1) ^ c) *
        (q.1.n + (encSymCountParam q.2).length + q.1.gates.length.size + 1) ^ c) := by
  let next : (SymCountParam × ℕ) × ℕ → SymCountParam × ℕ :=
    fun s => (s.1.1, s.1.2 + s.1.1.decodeCount s.2)
  have hnext : ComputableInPolyTime next
      (encProd (encProd encSymCountParam encNat) encNat) (encProd encSymCountParam encNat) := by
    have := SymCountParam.computableInPolyTime_decodeCount
    polytime [next]
  let lMax : (SymCountParam × ℕ) × List ℕ → ℕ := fun p =>
    2 * (encSymCountParam p.1.1).length + 2 * (encNat p.1.2).length +
      2 * p.2.length.size + 2 * listMax (fun z => (encNat z).length) p.2 + 8
  have hS : ∀ (p : (SymCountParam × ℕ) × List ℕ) (j : ℕ), j ≤ p.2.length →
      (encProd encSymCountParam encNat (streamState p.1 next p.2 j)).length ≤ lMax p := by
    rintro ⟨⟨par, acc⟩, L⟩ j hj
    dsimp only [Turing.MultiTapeTM.streamState, next]
    rw [List.foldl_keep_fst (step := fun (par : SymCountParam) a z => a + par.decodeCount z)]
    set B := listMax (fun z => (encNat z).length) L
    have hval : (L.take j).foldl (fun a z => a + par.decodeCount z) acc ≤
        acc + L.length * 2 ^ B := by
      rw [← List.foldl_map (f := par.decodeCount) (g := (· + ·)),
        ← Nat.add_zero acc, List.foldl_assoc, ← List.sum_eq_foldl, Nat.add_zero]
      refine Nat.add_le_add_left ((List.sum_le_length_nsmul _ (2 ^ B) fun y hy => ?_).trans <| by
        rw [smul_eq_mul, List.length_map, List.length_take]
        exact Nat.mul_le_mul_right _ (by omega)) acc
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      have hzB := length_encNat_eq_size z ▸
        le_listMax (f := fun z => (encNat z).length) (List.mem_of_mem_take hz)
      exact (decodeCount_le par z).trans (Nat.succ_le_of_lt
        ((Nat.size_le.1 le_rfl).trans_le (Nat.pow_le_pow_right (by decide) hzB)))
    have hacc_len : (encNat ((L.take j).foldl (fun a z => a + par.decodeCount z) acc)).length ≤
        (encNat acc).length + L.length.size + B + 2 := by
      rw [length_encNat_eq_size, length_encNat_eq_size]
      have h1 := ((Nat.size_le_size hval).trans (Nat.size_add_le acc _)).trans
        (Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_mul_le _ _) _) 1)
      have h2 := Nat.size_le.2 (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self B))
      omega
    dsimp only [lMax]
    enc_len
  obtain ⟨D, hfold⟩ := ComputableInOWithOutput.streamFold_pair_final (lMax := lMax) hnext
    (ComputableInPolyTime.snd encSymCountParam encNat) hS fun p j hj =>
      le_trans (le_listMax (f := fun z => (encNat z).length) (List.getElem_mem hj))
        (by dsimp only [lMax]; omega)
  obtain ⟨c₁, hcnt⟩ := computableInO_countList
  have hcomp : ComputableInOWithOutput symAndSharpSAT
      (encProd encSymAndInstance encSymCountParam) encNat _ _ :=
    (hfold.comp (((ComputableInOWithOutput.snd encSymAndInstance encSymCountParam).prod
      (ComputableInOWithOutput.const 0)).prod
      (hcnt.comp (ComputableInOWithOutput.fst encSymAndInstance encSymCountParam)))).of_enc_eq
        fun q =>
        congrArg encNat <| by
          simpa only [Function.comp_apply, next, symAndSharpSAT] using
            (congrArg Prod.snd (List.foldl_keep_fst
              (step := fun (par : SymCountParam) acc z => acc + par.decodeCount z)
              q.2 q.1.countList 0)).symm
  let c := max c₁ (D + 2) + 1
  have hPD : ∀ q : SymAndInstance × SymCountParam,
      (lMax ((q.2, 0), q.1.countList) + 1) ^ D ≤
        12 ^ D * (q.1.n + (encSymCountParam q.2).length + q.1.gates.length.size + 1) ^ c :=
    fun q => by
      have hmaxLen : listMax (fun z => (encNat z).length) q.1.countList ≤ q.1.gates.length.size :=
        listMax_le fun z hz => length_encNat_eq_size z ▸
          Nat.size_le_size (q.1.countList_le_gates_length hz)
      have hsz : q.1.countList.length.size ≤ q.1.n + 1 := SymAndInstance.length_countList q.1 ▸
        Nat.size_le.2 (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
      have hlMax : lMax ((q.2, 0), q.1.countList) + 1 ≤
          12 * (q.1.n + (encSymCountParam q.2).length + q.1.gates.length.size + 1) := by
        have h0 : (encNat 0).length = 0 := by simp
        dsimp only [lMax]
        omega
      exact ((Nat.pow_le_pow_left hlMax D).trans_eq (Nat.mul_pow 12 _ D)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [c]; omega)))
  refine ⟨c, hcomp.mono (16 * 12 ^ D) (fun q => ?_) (fun q => ?_)⟩
  all_goals
    have h12pos : 1 ≤ 12 ^ D := Nat.one_le_pow _ _ (by decide)
    obtain ⟨hin_T, hcnt_le, hfold_le, hPD_T, hT1⟩ := symAnd_countList_bounds q.1
      (encProd encSymAndInstance encSymCountParam q).length
      (c₁ := c₁) (c := c) (K := 12 ^ D) (by dsimp only [c]; omega) (by dsimp only [c]; omega)
      (by enc_len) (hPD q)
    dsimp only [Function.comp_apply] at hT1 hcnt_le hfold_le hin_T hPD_T ⊢
    nlinarith

private def acc0SharpPipeline (d m p_root : ℕ)
    (c : Σ n, Circuit Unbounded.extSignature n 1) : ℕ :=
  symAndSharpSAT (compileMultiSumFixed (d + 2) m (copyExpand (Nat.nthRoot p_root c.1) c))

private def acc0SharpCounter (d m p_root q_root : ℕ)
    (c : Σ n, Circuit Unbounded.extSignature n 1) : ℕ :=
  if acc0Guard d q_root c then acc0SharpPipeline d m p_root c else 0

private theorem acc0SharpPipeline_eq_card (d : ℕ) {m : ℕ} (hm : 0 < m) (p_root : ℕ)
    (c : Σ n, Circuit Unbounded.extSignature n 1) (hd : c.2.depth ≤ d) :
    acc0SharpPipeline d m p_root c =
      (Finset.univ.filter fun y : BitString c.1 =>
        c.2.eval (Unbounded.extInterpretation (modGate m)) y 0 = true).card := by
  set c' := copyExpand (Nat.nthRoot p_root c.1) c
  have hd' : c'.circuit.depth ≤ d + 2 := (depth_copyExpand_le _ c).trans (by omega)
  rw [acc0SharpPipeline, symAndSharpSAT_eq_sum]
  have hn : (compileMultiSumFixed (d + 2) m c').1.n = c'.numInputs :=
    (compileMultiSumFixed_bounds (d + 2) hm c').1
  have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (f : BitString n₁ → ℕ),
      ∑ x : BitString n₁, f x = ∑ x : BitString n₂, f (h.symm ▸ x) := by
    rintro n _ rfl f
    rfl
  rw [hcast _ _ hn, ← sum_sumEval_copyExpand (Nat.nthRoot p_root c.1) m c]
  exact Finset.sum_congr rfl fun x _ => decodeCount_compileMultiSumFixed (d + 2) hm c' hd' x

private theorem length_encSymCountParam_le (p : SymCountParam) {B : ℕ}
    (hB : ∀ M ∈ p.mods, M.size ≤ B) :
    (encSymCountParam p).length ≤ 2 * p.seedBits + p.mods.length * (2 * B + 1) + 1 := by
  have hmods := length_encList_le encNat p.mods (b := B) fun M hM => by
    rw [length_encNat_eq_size]
    exact hB M hM
  enc_len [encSymCountParam_apply]

private theorem acc0Sharp_pipe_poly_bound (d : ℕ) {m : ℕ} (hm : 0 < m) (n ℓ : ℕ)
    (c : Σ n', Circuit Unbounded.extSignature n' 1) (hn : c.1 = n) (hℓ_le_n : ℓ ≤ n)
    (hlog_c' : Nat.log 2 ((copyExpand ℓ c).numInputs + (copyExpand ℓ c).numOutputs +
      (copyExpand ℓ c).circuit.size + 2) + 2 ≤ 8 * (ℓ + 1)) :
    let q := compileMultiSumFixed (d + 2) m (copyExpand ℓ c)
    q.1.n + (encSymCountParam q.2).length + q.1.gates.length.size + 1 ≤
      acc0PipePolyConst d m 16 * (n + 1) ^ (5 ^ ((d + 2) * (m + 2)) + 1) := by
  set c' := copyExpand ℓ c
  obtain ⟨hqn, _, hqgates, _, hqseed, hqmods_len, hqmods_bound⟩ :=
    compileMultiSumFixed_bounds (d + 2) hm c'
  set q := compileMultiSumFixed (d + 2) m c'
  set S := c'.numInputs + c'.numOutputs + c'.circuit.size + 2
  have hlog1 : Nat.log 2 (c'.numInputs + c'.circuit.size) ≤ Nat.log 2 S :=
    Nat.log_mono_right (by omega)
  have hlog2 : Nat.log 2 (c'.numOutputs + 1) ≤ Nat.log 2 S := Nat.log_mono_right (by omega)
  exact acc0_compiled_poly_bound d m n q.1.n
    (Nat.log 2 (c'.numInputs + c'.circuit.size) + Nat.log 2 (c'.numOutputs + 1) + 3) 16
    q.2.seedBits (encSymCountParam q.2).length q.1.gates.length q.2.mods (by decide)
    (by rw [hqn]; dsimp only [c', copyExpand]; omega) (by omega) (by rw [hqseed]; omega) hqgates
    hqmods_len hqmods_bound fun _ hB => length_encSymCountParam_le _ hB

/-- **Exact `#ACC⁰[m]-SAT` on native multi-tape Turing machines** (step toward [Williams2014Thr],
Theorem 1.2; cf. [Williams2014], Theorem 4.1; extending to `ACC⁰ ∘ THR` circuits is tracked in
`#13025`): for every constant depth `d` and modulus `m > 0`, there exist `0 < ε < δ < 1`, `c₀ > 0`,
and a native multi-tape Turing machine counter `countSAT` (running in time and space `O(T)`) such
that for every single-output `ACC⁰[m]` circuit `c` of depth at most `d` and encoding length at most
`2 ^ (c.1 ^ ε)`, `countSAT c` equals the exact number of satisfying assignments of `c` in time and
space `O(2 ^ (c.1 - c₀ * c.1 ^ δ))`. -/
theorem exists_acc0_sharpSatCounter (d : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      ∃ (countSAT : (Σ n, Circuit Unbounded.extSignature n 1) → ℕ)
        (T : (Σ n, Circuit Unbounded.extSignature n 1) → ℕ),
        ComputableInOWithOutput countSAT (Unbounded.encExtCircuit 1) encNat T T ∧
        (∀ c, c.2.depth ≤ d →
          ((Unbounded.encExtCircuit 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
          countSAT c =
            (Finset.univ.filter fun x : BitString c.1 =>
              c.2.eval (Unbounded.extInterpretation (modGate m)) x 0 = true).card) ∧
        ∃ M : ℕ, ∀ c, c.2.depth ≤ d →
          ((Unbounded.encExtCircuit 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
          (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M := by
  obtain ⟨hq_nat, hq_pos, hpq_inv, hp_inv_lt1⟩ := acc0RootParams_spec d m
  obtain ⟨T, _, M, hT_machine, hT_guard, _⟩ := computableInO_acc0_guarded_pipeline d m
    (fun p => copyExpand p.2 p.1) (fun a => a.numInputs)
    (fun a => a.numOutputs + a.circuit.size + 2) (compileMultiSumFixed (d + 2) m)
    symAndSharpSAT 0 (acc0PipePolyConst d m 16) computableInO_copyExpand
    (by
      obtain ⟨C, h⟩ := computableInO_compileMultiSumFixed (d + 2) m
      exact ⟨C, by simpa only [Nat.add_assoc] using h⟩)
    computableInO_symAndSharpSAT (fun _ _ => rfl)
    (fun ℓ c => by simp only [copyExpand, copySize_eq]; exact le_of_eq (by ring))
    (fun a => (compileMultiSumFixed_bounds (d + 2) hm a).1)
    (fun c ℓ hℓ hlog => acc0Sharp_pipe_poly_bound d hm c.1 ℓ c rfl hℓ
      (by simpa only [Nat.add_assoc] using hlog))
  refine ⟨(acc0RootQ d m : ℝ)⁻¹, (acc0RootP d m : ℝ)⁻¹, 1 / 2, inv_pos.2 hq_pos, hpq_inv,
    hp_inv_lt1, by norm_num, acc0SharpCounter d m (acc0RootP d m) (acc0RootQ d m), T, hT_machine,
    fun c hd hsize => ?_, M, fun c hd hsize => hT_guard c (acc0Guard_of_rpow hq_nat.ne' c hd hsize)⟩
  rw [acc0SharpCounter, acc0Guard_of_rpow hq_nat.ne' c hd hsize]
  simp only [↓reduceIte]
  exact acc0SharpPipeline_eq_card d hm (acc0RootP d m) c hd

end Cslib.Circuits.Boolean.SymAnd
