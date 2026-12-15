/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BatcherOutputs
public import CslibFrontier.Computability.WordRAM.Trace.BitonicCircuit
import all CslibFrontier.Computability.Circuit.Boolean.Comparison.KeyEncoding
import all CslibFrontier.Computability.Circuit.Encoding.Combinators
import all CslibFrontier.Computability.WordRAM.Trace.GraphDescription

/-!
# Literal gate rows of the Batcher sort checker's equality tail
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.EqualityTail

open Circuits Circuits.Boolean

/-- The five serialized gates of one equality test, at the next free gate wire. -/
def head (frontier a b : ℕ) : List (Circuits.Boolean.Op × List ℕ) :=
  [(.and, [a, b]), (.not, [a]), (.not, [b]),
    (.and, [frontier + 1, frontier + 2]), (.or, [frontier, frontier + 3])]

/-- Equality tests in input order, with the beginning of their gate-wire namespace. -/
def heads {t : ℕ} (frontier : ℕ) (a b : Fin t → ℕ) :
    List (Circuits.Boolean.Op × List ℕ) :=
  (List.ofFn fun i => head (frontier + 5 * i.val) (a i) (b i)).flatten

/-- Conjoin the equality tests in reverse order after the true constant. -/
def joins (frontier t : ℕ) : List (Circuits.Boolean.Op × List ℕ) :=
  List.ofFn fun i : Fin t =>
    (.and, [frontier + 5 * (t - 1 - i.val) + 4, frontier + 5 * t + i.val])

/-- The complete equality suffix with two designated input wire lists. -/
def gates {t : ℕ} (frontier : ℕ) (a b : Fin t → ℕ) :
    List (Circuits.Boolean.Op × List ℕ) :=
  heads frontier a b ++ [(.const true, [])] ++ joins frontier t

private def mapWires (f : ℕ → ℕ) (g : Circuits.Boolean.Op × List ℕ) :
    Circuits.Boolean.Op × List ℕ := (g.1, g.2.map f)

private theorem head_map (f : ℕ → ℕ) (x y a b : ℕ)
    (h : ∀ j < 4, f (x + j) = y + j) :
    (head x a b).map (mapWires f) = head y (f a) (f b) := by
  have h0 : f x = y := by simpa only [Nat.add_zero] using h 0 (by decide)
  simp [head, mapWires, h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

private theorem head_code {n : ℕ} (a b : Fin n) :
    ((((Formula.input a : Formula signature n).and (.input b)).or
      ((Formula.input a).not.and (Formula.input b).not)).toCircuit).code =
        (head n a.val b.val, [n + 4]) := by
  have h (j : ℕ) : ¬ n + j < n := by omega
  have ha := a.isLt
  have hb := b.isLt
  simp only [Formula.and, Formula.or, Formula.not, Formula.toCircuit, Circuit.code_comp,
    Circuit.code_pi, Circuit.code_oneGate, Circuit.code_wiring, List.ofFn_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_zero]
  simp [head, Circuit.appendCodes, Circuit.appendCode, Circuit.compCode, Circuit.compCodeWire,
    Circuit.shiftCodeWire, List.getD_eq_getElem?_getD, ha, hb, h]

private theorem and_code {n : ℕ} (f g : Formula signature n) :
    (f.and g).toCircuit.code =
      Circuit.compCode n (Circuit.oneGate (σ := signature) .and id).code
        (Circuit.appendCode n f.toCircuit.code g.toCircuit.code) := by
  have hs : Circuit.shiftCodeWire n 0 = id := by
    funext i
    by_cases h : i < n <;> simp [Circuit.shiftCodeWire, h]
  simp [Formula.and, Formula.toCircuit, Circuit.code_comp, Circuit.code_pi,
    List.ofFn_succ, Circuit.appendCodes, Circuit.appendCode, hs]

private theorem cons_code {n : ℕ} (a b : Fin n) (tail : Formula signature n)
    (size : ℕ) (hs : tail.toCircuit.code.1.length = size)
    (ho : tail.toCircuit.code.2 = [n + size - 1]) (hpos : 0 < size) :
    ((((Formula.input a : Formula signature n).and (.input b)).or
      ((Formula.input a).not.and (Formula.input b).not)).and tail).toCircuit.code =
      (head n a.val b.val ++ tail.toCircuit.code.1.map (mapWires (Circuit.shiftCodeWire n 5)) ++
        [(.and, [n + 4, n + 5 + size - 1])], [n + 5 + size]) := by
  have hgate : ¬ n + size - 1 < n := by omega
  have he : n + size - 1 + 5 = n + 5 + size - 1 := by omega
  rw [and_code, head_code]
  simp [Circuit.code_oneGate, Circuit.compCode, Circuit.appendCode, Circuit.compCodeWire,
    Circuit.shiftCodeWire, head, mapWires, List.ofFn_succ, List.getD_eq_getElem?_getD,
    hs, ho, hgate, he, Nat.add_assoc, Nat.add_comm size 5]

private theorem heads_succ {t : ℕ} (frontier : ℕ) (a b : Fin (t + 1) → ℕ) :
    heads frontier a b =
      head frontier (a 0) (b 0) ++ heads (frontier + 5) (a ∘ Fin.succ) (b ∘ Fin.succ) := by
  unfold heads
  rw [List.ofFn_succ, List.flatten_cons]
  simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, Function.comp_apply]
  congr 3
  funext j
  congr 1
  simp only [Fin.val_succ]
  omega

private theorem joins_succ (frontier t : ℕ) :
    joins frontier (t + 1) = joins (frontier + 5) t ++
      [(.and, [frontier + 4, frontier + 6 * t + 5])] := by
  unfold joins
  rw [List.ofFn_succ']
  have h (i : Fin t) : frontier + 5 * (t - i.val) + 4 =
      frontier + 5 + 5 * (t - 1 - i.val) + 4 := by have := i.isLt; omega
  have h' (i : Fin t) : frontier + 5 * (t + 1) + i.val =
      frontier + 5 + 5 * t + i.val := by omega
  have he : frontier + 5 * (t + 1) + t = frontier + 6 * t + 5 := by omega
  simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, h, h', he,
    Nat.mul_zero, Nat.add_zero, List.concat_eq_append]

/-- Transport every local gate reference to the same ordinal in a new wire namespace. -/
private theorem gates_map {t n f : ℕ} (a b : Fin t → ℕ) (ren : ℕ → ℕ)
    (hg : ∀ j, ren (n + j) = f + j) :
    (gates n a b).map (mapWires ren) = gates f (ren ∘ a) (ren ∘ b) := by
  have hh : (heads n a b).map (mapWires ren) =
      heads f (ren ∘ a) (ren ∘ b) := by
    simp only [heads, List.map_flatten, List.map_ofFn, Function.comp_def]
    congr 2
    funext i
    refine head_map ren _ _ _ _ fun j hj => ?_
    simp only [Nat.add_assoc, hg]
  have hj : (joins n t).map (mapWires ren) = joins f t := by
    simp only [joins, List.map_ofFn, Function.comp_def, mapWires, List.map_cons, List.map_nil,
      Nat.add_assoc, hg]
  simp [gates, hh, hj, mapWires]

/-- The equality formula serializes as all bit tests followed by the true constant and
the reverse chain of conjunctions. The last gate is the designated output. -/
theorem equalBits_code {n t : ℕ} (a b : Fin t → Fin n) :
    (Formula.equalBits a b).toCircuit.code =
      (gates n (fun i => (a i).val) (fun i => (b i).val), [n + 6 * t]) := by
  induction t with
  | zero =>
    simp [Formula.equalBits, Formula.const, Formula.toCircuit, Circuit.code_comp, Circuit.code_pi,
      Circuit.code_oneGate, Circuit.appendCodes, Circuit.compCode, Circuit.compCodeWire,
      gates, heads, joins, List.ofFn_zero]
  | succ t ih =>
    let tail := Formula.equalBits (a ∘ Fin.succ) (b ∘ Fin.succ)
    let a' := fun i : Fin t => (a i.succ).val
    let b' := fun i : Fin t => (b i.succ).val
    have hcode : tail.toCircuit.code = (gates n a' b', [n + 6 * t]) :=
      ih (a ∘ Fin.succ) (b ∘ Fin.succ)
    have hsize : tail.toCircuit.code.1.length = 6 * t + 1 := by
      change tail.toCircuit.program.code.length = _
      rw [Program.length_code, Formula.size_toCircuit, Formula.size_equalBits]
    have hout : tail.toCircuit.code.2 = [n + (6 * t + 1) - 1] := by
      rw [hcode]
      simp
    have hrel : ∀ j, Circuit.shiftCodeWire n 5 (n + j) = n + 5 + j := by
      intro j
      rw [Circuit.shiftCodeWire, ite_eq_right (by omega)]
      omega
    have ha (i : Fin t) : Circuit.shiftCodeWire n 5 (a' i) = a' i := by
      rw [Circuit.shiftCodeWire, ite_eq_left (a i.succ).isLt]
    have hb (i : Fin t) : Circuit.shiftCodeWire n 5 (b' i) = b' i := by
      rw [Circuit.shiftCodeWire, ite_eq_left (b i.succ).isLt]
    rw [Formula.equalBits, cons_code (a 0) (b 0) tail _ hsize hout (by omega)]
    have hmap : (gates n a' b').map (mapWires (Circuit.shiftCodeWire n 5)) =
        gates (n + 5) a' b' := by
      rw [gates_map a' b' (Circuit.shiftCodeWire n 5) hrel]
      congr 1
      · exact funext ha
      · exact funext hb
    rw [hcode, hmap]
    unfold gates
    rw [heads_succ, joins_succ]
    have h₀ : n + 6 * (t + 1) - 1 = n + 6 * t + 5 := by omega
    have h₁ : n + 5 + (6 * t + 1) = n + 6 * (t + 1) := by omega
    simp only [Function.comp_def, a', b', List.append_assoc, h₀, h₁]

/-- The suffix uses the currently live wire for each selected position and appends exactly
one new final output wire. -/
theorem composed_code {n m t : ℕ} (before : Circuit signature n m) (a b : Fin t → Fin m) :
    ((Formula.equalBits a b).toCircuit.comp before).code =
      (before.code.1 ++ gates (n + before.size)
        (fun i => (before.outputs (a i)).toNat) (fun i => (before.outputs (b i)).toNat),
        [n + before.size + 6 * t]) := by
  let ren := Circuit.compCodeWire n before.code
  have hgate (j : ℕ) : ren (m + j) = n + before.size + j := by
    change Circuit.compCodeWire n before.code (m + j) = _
    rw [Circuit.compCodeWire_code, Program.appendWireCode]
    rw [dite_eq_right (by omega)]
    omega
  have hinput (i : Fin m) : ren i.val = (before.outputs i).toNat := by
    change Circuit.compCodeWire n before.code i.val = _
    rw [Circuit.compCodeWire_code, Program.appendWireCode, dite_eq_left i.isLt]
  rw [Circuit.code_comp, equalBits_code]
  change (before.code.1 ++ (gates m (fun i => (a i).val) (fun i => (b i).val)).map
      (mapWires ren), [ren (m + 6 * t)]) = _
  rw [gates_map _ _ ren hgate, hgate]
  simp only [Function.comp_def, hinput]

private theorem parallel_id_output {n m p : ℕ} (before : Circuit signature n m) (j : Fin p) :
    ((before.parallel (Circuit.id signature p)).outputs (Fin.natAdd m j)).toNat = n + j.val := by
  simp [Circuit.parallel, Circuit.append, Circuit.id, Program.appendedWire, Function.comp_def,
    -Fin.natAdd_eq_addNat]

/-- The actual sorting checker compares the live sorter outputs with the untouched candidate
input wires. The suffix is contiguous and its final wire is the unique designated output. -/
theorem sortCheck_code {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) :
    let t := BitonicSort.arity d * r
    let prior := (bitonicSortCircuit key d true).parallel (Circuit.id signature t)
    (sortCheck key d).code =
      (prior.code.1 ++ gates (t + t + prior.size)
        (fun i => (prior.outputs (Fin.castAdd t i)).toNat) (fun i => t + i.val),
        [t + t + prior.size + 6 * t]) := by
  intro t prior
  rw [sortCheck]
  change ((Formula.equalBits (Fin.castAdd t) (Fin.natAdd t)).toCircuit.comp prior).code = _
  rw [composed_code]
  have h (i : Fin t) : (prior.outputs (Fin.natAdd t i)).toNat = t + i.val :=
    parallel_id_output (bitonicSortCircuit key d true) i
  simp only [h, t]

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.EqualityTail
