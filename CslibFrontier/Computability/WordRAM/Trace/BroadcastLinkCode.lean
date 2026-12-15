/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BroadcastSourceCode
import all CslibFrontier.Computability.WordRAM.Trace.BroadcastSourceCode
import all CslibFrontier.Computability.WordRAM.Trace.AdjacentRowCode
import all CslibFrontier.Computability.WordRAM.Trace.BatcherEqualityTail
import all CslibFrontier.Computability.Circuit.Encoding.Combinators
import all CslibFrontier.Computability.Circuit.Boolean.Equality

/-!
# Exact shared adjacent-key links of the original broadcast circuit
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BroadcastNative

open Circuits Circuits.Boolean
open Probe.AdjacentCode (compile compile_equalBits Fragment codeFragment)

private def linkTerm {n count k : ℕ} (key : Fin count → Fin k → Fin n)
    (j : Fin count) : Formula signature n :=
  if h : 0 < j.val then
    Formula.equalBits (key ⟨j.val - 1, by have := j.isLt; omega⟩) (key j)
  else Formula.const false

private theorem linkTerm_size {n count k : ℕ} (key : Fin count → Fin k → Fin n)
    (j : Fin count) : (linkTerm key j).toCircuit.size =
      if j.val = 0 then 1 else 6 * k + 1 := by
  rw [Formula.size_toCircuit]
  by_cases he : j.val = 0
  · simp [linkTerm, he, Formula.const]
  · simp [linkTerm, Nat.zero_lt_of_ne_zero he, he]

private theorem link_offset {n count k : ℕ} (key : Fin count → Fin k → Fin n)
    (j : ℕ) (hj : j ≤ count) :
    (((List.ofFn fun i => (linkTerm key i).toCircuit.code).take j).flatMap Prod.fst).length =
      if j = 0 then 0 else 1 + (j - 1) * (6 * k + 1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hget : j < (List.ofFn fun i => (linkTerm key i).toCircuit.code).length := by
      rw [List.length_ofFn]
      omega
    rw [List.take_succ_eq_append_getElem hget, List.flatMap_append, List.flatMap_singleton,
      List.length_append, ih (by omega), List.getElem_ofFn, Circuit.length_code_fst, linkTerm_size]
    cases j
    · simp
    · simp [Nat.succ_mul, Nat.add_assoc]

private theorem shiftedEquality {n k : ℕ} (a b : Fin k → Fin n) (o : ℕ) :
    Circuit.shiftCode n o (Formula.equalBits a b).toCircuit.code =
      (EqualityTail.gates (n + o) (fun i => (a i).val) (fun i => (b i).val),
        [n + o + 6 * k]) := by
  have h := compile_equalBits a b o
  rw [EqualityTail.equalBits_code]
  have hF (j : ℕ) : Circuit.shiftCodeWire n o (n + j) = n + o + j := by
    simp [Circuit.shiftCodeWire, show ¬ n + j < n by omega, Nat.add_right_comm]
  have hG := congrArg Fragment.gates h
  rw [compile, EqualityTail.equalBits_code] at hG
  change (Circuit.shiftCode n o (EqualityTail.gates n (fun i => (a i).val)
    (fun i => (b i).val), [n + 6 * k])).1 = _ at hG
  exact Prod.ext hG (by simp [Circuit.shiftCode, hF])

/-- The original links hold each adjacent-key equality after the false initial link. -/
def linkRows {count k : ℕ} (frontier : ℕ) (key : Fin count → Fin k → ℕ) (j : Fin count) :
    List (Circuits.Boolean.Op × List ℕ) :=
  if h : 0 < j.val then
    let i : Fin count := ⟨j.val - 1, by have := j.isLt; omega⟩
    EqualityTail.gates (frontier + 1 + (j.val - 1) * (6 * k + 1)) (key i) (key j)
  else [(.const false, [])]

private theorem linkTerm_shift {n count k : ℕ} (key : Fin count → Fin k → Fin n)
    (j : Fin count) :
    Circuit.shiftCode n (if j.val = 0 then 0 else 1 + (j.val - 1) * (6 * k + 1))
        (linkTerm key j).toCircuit.code =
      (linkRows n (fun p i => (key p i).val) j, [n + j.val * (6 * k + 1)]) := by
  by_cases h : j.val = 0
  · simp only [linkTerm, linkRows, h, Nat.zero_mul, Nat.add_zero]
    simp [Formula.const, Formula.toCircuit, Circuit.code_comp, Circuit.code_pi,
      Circuit.code_oneGate, Circuit.appendCodes, Circuit.compCode, Circuit.compCodeWire,
      Circuit.shiftCode, Circuit.shiftCodeWire]
  · have hf : 0 < j.val := Nat.zero_lt_of_ne_zero h
    simp only [linkTerm, linkRows, dite_eq_left hf, ite_eq_right h]
    rw [shiftedEquality]
    have he : (j.val - 1) * (6 * k + 1) + (6 * k + 1) = j.val * (6 * k + 1) := by
      rw [← Nat.succ_mul (j.val - 1)]
      change (j.val - 1 + 1) * (6 * k + 1) = _
      rw [Nat.sub_add_cancel hf]
    congr 2 <;> omega

private theorem flatten_ofFn_single {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn (fun i => [f i])).flatten = List.ofFn f := by
  have h : List.ofFn (fun i => [f i]) = (List.ofFn f).map (fun v => [v]) := by
    rw [List.map_ofFn]
    rfl
  rw [h, List.flatten_eq_flatMap, List.flatMap_map]
  exact List.flatMap_singleton' _

/-- Every incoming link of the original circuit has one affine physical output formula,
including the initial false link at ordinal zero. -/
theorem adjacentLinks_code {n count k : ℕ} (key : Fin count → Fin k → Fin n) :
    (adjacentEqualityCircuit key).code =
      ((List.ofFn fun j => linkRows n (fun p i => (key p i).val) j).flatten,
        List.ofFn fun j : Fin count => n + j.val * (6 * k + 1)) := by
  have hTerm : adjacentEqualityCircuit key = Circuit.pi (fun j => (linkTerm key j).toCircuit) := by
    unfold adjacentEqualityCircuit
    congr 1
    funext j
    by_cases h : 0 < j.val <;> simp [linkTerm, h]
  rw [hTerm]
  rw [Circuit.code_pi, ← Circuit.appendCodesDirect_eq_appendCodes]
  simp only [Circuit.appendCodesDirect, zipIdx_ofFn, List.flatMap_def, List.map_ofFn,
    Function.comp_def]
  let f := fun (j : Fin count) =>
    Circuit.shiftCode n (((List.ofFn fun i => (linkTerm key i).toCircuit.code).take j.val).flatMap
      Prod.fst).length (linkTerm key j).toCircuit.code
  let g := fun j => linkRows n (fun p i => (key p i).val) j
  let z := fun j : Fin count => n + j.val * (6 * k + 1)
  have he (j : Fin count) : f j = (g j, [z j]) := by
    unfold f
    rw [link_offset key j.val j.isLt.le]
    exact linkTerm_shift key j
  apply Prod.ext
  · change (List.ofFn fun j => (f j).1).flatten = (List.ofFn g).flatten
    simp only [he]
  · change (List.ofFn fun j => (f j).2).flatten = List.ofFn z
    simp only [he]
    exact flatten_ofFn_single z

private theorem mapped_linkRows {n count k : ℕ} (key : Fin count → Fin k → Fin n)
    (read : Fin n → ℕ) (global : ℕ) (pre : List (Circuits.Boolean.Op × List ℕ))
    (j : Fin count) :
    let ren := Circuit.compCodeWire global (pre, List.ofFn read)
    (linkRows n (fun p i => (key p i).val) j).map (fun g => (g.1, g.2.map ren)) =
      linkRows (global + pre.length) (fun p i => read (key p i)) j := by
  intro ren
  unfold linkRows
  by_cases hj : 0 < j.val
  · simp only [dite_eq_left hj]
    have hg (i : ℕ) : ren (n + 1 + (j.val - 1) * (6 * k + 1) + i) =
        global + pre.length + 1 + (j.val - 1) * (6 * k + 1) + i := by
      unfold ren
      rw [show n + 1 + (j.val - 1) * (6 * k + 1) + i =
        n + (1 + (j.val - 1) * (6 * k + 1) + i) by omega, source_reloc_gate]
      omega
    change List.map (EqualityTail.mapWires ren) _ = _
    rw [EqualityTail.gates_map _ _ ren hg]
    congr 1 <;> funext i <;> exact source_reloc_input global pre read _
  · simp only [dite_eq_right hj, List.map_cons, List.map_nil]

/-- Under composition the incoming-link groups read the two actual sorted key arrays. -/
theorem adjacentLinks_reloc {n count k : ℕ} (key : Fin count → Fin k → Fin n)
    (read : Fin n → ℕ) (global : ℕ) (pre : List (Circuits.Boolean.Op × List ℕ)) :
    Circuit.compCode global (adjacentEqualityCircuit key).code (pre, List.ofFn read) =
      (pre ++ (List.ofFn fun j =>
        linkRows (global + pre.length) (fun p i => read (key p i)) j).flatten,
        List.ofFn fun j : Fin count => global + pre.length + j.val * (6 * k + 1)) := by
  rw [adjacentLinks_code]
  simp only [Circuit.compCode, List.map_flatten, List.map_ofFn, Function.comp_def, mapped_linkRows,
    source_reloc_gate]

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BroadcastNative
