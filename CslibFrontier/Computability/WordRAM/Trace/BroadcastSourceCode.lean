/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Broadcast.PolyTime
public import CslibFrontier.Computability.WordRAM.Trace.AdjacentRowCode
import all CslibFrontier.Computability.WordRAM.Trace.AdjacentRowCode
import all CslibFrontier.Computability.Circuit.Boolean.Broadcast.PolyTime
import all CslibFrontier.Computability.Circuit.Encoding.Combinators

/-!
# Exact source seeding and incoming links of the original broadcast circuit
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BroadcastNative

open Circuits Circuits.Boolean broadcastCircuit
open Probe.AdjacentCode

/-- The source pair negates its record's tag and gates that bit's value. -/
def sourcePair (frontier tag value : ℕ) : List (Circuits.Boolean.Op × List ℕ) :=
  [(.not, [tag]), (.and, [frontier, value])]

private def sourceTerm {n : ℕ} (tag value : Fin n) : Formula signature n :=
  (Formula.input tag).not.and (Formula.input value)

private theorem sourceTerm_compile {n : ℕ} (tag value : Fin n) (offset : ℕ) :
    compile (sourceTerm tag value) offset =
      ⟨sourcePair (n + offset) tag.val value.val, n + offset + 1⟩ := by
  change compile (Formula.gate₂ .and (by decide) (Formula.input tag).not (Formula.input value))
    offset = _
  rw [compile_binary, compile_not, compile_input, compile_input]
  simp [binary, negate, sourcePair, Probe.AdjacentCode.input]

private theorem sourceTerm_code {n : ℕ} (tag value : Fin n) :
    (sourceTerm tag value).toCircuit.code =
      (sourcePair n tag.val value.val, [n + 1]) := by
  have h := sourceTerm_compile tag value 0
  have hShift : Circuit.shiftCodeWire n 0 = id := by
    funext a
    by_cases ha : a < n <;> simp [Circuit.shiftCodeWire, ha]
  have hG := congrArg Fragment.gates h
  have hO := congrArg Fragment.output h
  simp only [compile, codeFragment, Circuit.shiftCode, hShift, List.map_id, Nat.add_zero] at hG hO
  apply Prod.ext hG
  have hlen : (sourceTerm tag value).toCircuit.code.2.length = 1 := by
    simp only [Circuit.code, List.length_ofFn]
  rcases he : (sourceTerm tag value).toCircuit.code.2 with _ | ⟨v, _ | ⟨v', vs⟩⟩
  · simp [he] at hlen
  · simpa [he] using hO
  · simp [he] at hlen

private theorem zipIdx_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).zipIdx = List.ofFn (fun i => (f i, i.val)) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_zipIdx, List.getElem_ofFn, Nat.zero_add]

private theorem sourceTerm_shift {n : ℕ} (tag value : Fin n) (offset : ℕ) :
    Circuit.shiftCode n offset (sourceTerm tag value).toCircuit.code =
      (sourcePair (n + offset) tag.val value.val, [n + offset + 1]) := by
  rw [sourceTerm_code]
  have hh : ¬ n + 1 < n := by omega
  simp [Circuit.shiftCode, sourcePair, Circuit.shiftCodeWire, tag.isLt, value.isLt, hh,
    Nat.add_right_comm]

/-- The source bank's exact two-gate groups and output wires after any physical gate prefix. -/
def sourceCode {n earlier count width : ℕ} (tag : Fin count → Fin n)
    (values : Fin count → Fin width → Fin n) : GateDescription :=
  let pair := fun i : Fin (width * count) => finProdFinEquiv.symm i
  ((List.ofFn fun i =>
    sourcePair (n + earlier + 2 * i.val) (tag (pair i).2).val
      (values (pair i).2 (pair i).1).val).flatten,
    List.ofFn (fun i : Fin (width * count) => n + earlier + 2 * i.val + 1))

/-- The actual broadcast sources write records in the physical order of the value-bit scans. -/
theorem sourceCode_eq {n count width : ℕ} (tag : Fin count → Fin n)
    (values : Fin count → Fin width → Fin n) :
    (sources tag values).code = sourceCode (earlier := 0) tag values := by
  let pair := fun i : Fin (width * count) => finProdFinEquiv.symm i
  let component := fun i => (sourceTerm (tag (pair i).2) (values (pair i).2 (pair i).1)).toCircuit
  have hs (i : Fin (width * count)) : (component i).size = 2 := by
    rw [← Circuit.length_code_fst]
    exact congrArg (fun c : GateDescription => c.1.length) (sourceTerm_code _ _)
  change (Circuit.pi component).code = _
  rw [Circuit.code_pi_bundle component 2 hs]
  simp only [Circuit.bundleCode, zipIdx_ofFn, List.flatMap_def, List.map_ofFn,
    Function.comp_def, sourceCode, Nat.add_zero, Nat.mul_comm 2]
  let j := fun i : Fin (width * count) => n + i.val * 2 + 1
  let g := fun i => sourcePair (n + i.val * 2) (tag (pair i).2).val
    (values (pair i).2 (pair i).1).val
  have he (i : Fin (width * count)) :
      Circuit.shiftCode n (i.val * 2) (component i).code = (g i, [j i]) :=
    sourceTerm_shift (tag (pair i).2) (values (pair i).2 (pair i).1) (i.val * 2)
  apply Prod.ext
  · change (List.ofFn (fun i => (Circuit.shiftCode n (i.val * 2) (component i).code).1)).flatten =
      (List.ofFn g).flatten
    simp only [he]
  · change (List.ofFn (fun i => (Circuit.shiftCode n (i.val * 2) (component i).code).2)).flatten =
      List.ofFn j
    simp only [he]
    have hp : List.ofFn (fun i => [j i]) = (List.ofFn j).map (fun a => [a]) := by
      rw [List.map_ofFn]
      rfl
    rw [hp, List.flatten_eq_flatMap, List.flatMap_map]
    exact List.flatMap_singleton' _

private theorem source_reloc_input {n : ℕ} (global : ℕ)
    (pre : List (Circuits.Boolean.Op × List ℕ)) (live : Fin n → ℕ) (p : Fin n) :
    Circuit.compCodeWire global (pre, List.ofFn live) p.val = live p := by
  simp only [Circuit.compCodeWire, List.length_ofFn, p.isLt, ite_true,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_true, Option.getD_some, Fin.eta]

private theorem source_reloc_gate {n : ℕ} (global : ℕ)
    (pre : List (Circuits.Boolean.Op × List ℕ)) (live : Fin n → ℕ) (k : ℕ) :
    Circuit.compCodeWire global (pre, List.ofFn live) (n + k) = global + pre.length + k := by
  simp only [Circuit.compCodeWire, List.length_ofFn,
    ite_eq_right (by omega : ¬ n + k < n), Nat.add_sub_cancel_left]

/-- Seed pairs use the actual sorted tag and payload references, and their AND outputs
lie at the affine ordinals consumed by the native propagation bank. -/
theorem sourceCode_reloc {n count width : ℕ} (global : ℕ)
    (pre : List (Circuits.Boolean.Op × List ℕ)) (live : Fin n → ℕ)
    (tag : Fin count → Fin n) (values : Fin count → Fin width → Fin n) :
    Circuit.compCode global (sources tag values).code (pre, List.ofFn live) =
      let F := global + pre.length
      let q := fun i : Fin (width * count) => finProdFinEquiv.symm i
      (pre ++ (List.ofFn fun i =>
        sourcePair (F + 2 * i.val) (live (tag (q i).2)) (live (values (q i).2 (q i).1))).flatten,
        List.ofFn fun i : Fin (width * count) => F + 2 * i.val + 1) := by
  rw [sourceCode_eq]
  simp only [Circuit.compCode, sourceCode, Nat.add_zero, List.map_flatten,
    List.map_ofFn, Function.comp_def, sourcePair, List.map_cons, List.map_nil,
    source_reloc_input, source_reloc_gate, Nat.add_assoc]

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BroadcastNative
