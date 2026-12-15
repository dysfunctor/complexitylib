/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CharTwoColumnResources
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBoundaryDescription
public import CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
import CslibFrontier.Foundations.Logic.Function.FoldlUpdate
import CslibFrontier.Foundations.Data.List.FoldMax

/-! # The fixed verifier's literal public memory in the signed-column diagonal -/

public noncomputable section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeBoundary

open WordRAM WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open CartierRow

/-- Append the actual cut-row and basis-arithmetic inputs to the original fixed data. -/
@[expose] def Stored.appendColumnAdvice {r v p b : ℕ} {I F : Type} [Fintype I] [Field F]
    [Fact p.Prime] [Algebra (ZMod p) F]
    (D : Stored r v) (B : Module.Basis (Fin b) (ZMod p) F) (a : GraphEvaluatorAdvice I F) :
    Stored r v :=
  ⟨D.program, D.advice, D.fixed ++ graphColumnAdviceWords B a⟩

/-- The graph advice immediately follows the original program, advice, and fixed
data in the physical description. -/
theorem Stored.appendColumnAdvice_read {r v p b : ℕ} {I F : Type} [Fintype I] [Field F]
    [Fact p.Prime] [Algebra (ZMod p) F]
    (D : Stored r v) (B : Module.Basis (Fin b) (ZMod p) F) (a : GraphEvaluatorAdvice I F)
    (j : ℕ) :
    (D.appendColumnAdvice B a).serialize[3 + 4 * D.program.length + 2 * D.advice.length +
      D.fixed.length + j]? = (graphColumnAdviceWords B a)[j]? := by
  obtain ⟨front, size, split⟩ := (D.appendColumnAdvice B a).serialize_split
  simp only [Stored.appendColumnAdvice] at size split ⊢
  rw [split, ← size, Nat.add_assoc, ← List.getElem?_drop, List.drop_left,
    ← List.getElem?_drop, List.drop_left]

/-- One typed chronological advice write per word of the supplied normalized input.
The lower address bound leaves the special blank-read address available. -/
def contiguousAdvice (v start : ℕ) (input : List ℕ)
    (hEnd : Fits v (start + input.length)) (hInput : ∀ x ∈ input, Fits v x) :
    List (Fin (2 ^ (v + 1)) × Fin (2 ^ v)) :=
  List.ofFn fun j : Fin input.length =>
    let i := start + j.val
    (⟨i, (hEnd.of_le (Nat.add_le_add_left j.isLt.le start)).mono (Nat.le_succ v)⟩,
      ⟨input[j.val], hInput _ (List.getElem_mem j.isLt)⟩)

@[simp] theorem contiguousAdvice_length (v start : ℕ) (input : List ℕ)
    (hEnd : Fits v (start + input.length)) (hInput : ∀ x ∈ input, Fits v x) :
    (contiguousAdvice v start input hEnd hInput).length = input.length := List.length_ofFn

/-- Each literal input address satisfies the real public graph's advice convention. -/
theorem contiguousAdvice_addresses (v start : ℕ) (input : List ℕ)
    (hEnd : Fits v (start + input.length)) (hInput : ∀ x ∈ input, Fits v x) :
    ∀ e ∈ contiguousAdvice v start input hEnd hInput, Fits v e.1.val := by
  intro e he
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
  exact hEnd.of_le (Nat.add_le_add_left j.isLt.le start)

/-- The installed advice is exactly the supplied input at its designated addresses
and zero elsewhere, as required by the original public computation. -/
theorem contiguousAdvice_memory (v start : ℕ) (input : List ℕ)
    (hEnd : Fits v (start + input.length)) (hInput : ∀ x ∈ input, Fits v x) :
    Probe.adviceMemory (contiguousAdvice v start input hEnd hInput) =
      fun i => if start ≤ i then input[i - start]?.getD 0 else 0 := by
  let address : Fin input.length → ℕ := fun j => start + j.val
  let value : Fin input.length → ℕ := fun j => input[j.val]
  have hi : Function.Injective address := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel h)
  let emit (j : Fin input.length) : Fin (2 ^ (v + 1)) × Fin (2 ^ v) :=
    (⟨address j, (hEnd.of_le (Nat.add_le_add_left j.isLt.le start)).mono (Nat.le_succ v)⟩,
      ⟨value j, hInput _ (List.getElem_mem j.isLt)⟩)
  change (List.ofFn emit).foldl (fun m e => Function.update m e.1.val e.2.val)
    (fun _ => 0) = _
  have hRows : List.ofFn emit =
      (List.ofFn (id : Fin input.length → Fin input.length)).map emit := by
    rw [List.map_ofFn]
    rfl
  rw [hRows, List.foldl_map]
  change (List.ofFn (id : Fin input.length → Fin input.length)).foldl
    (fun m j => Function.update m (address j) (value j)) (fun _ => 0) = _
  refine (Function.foldl_update_eq_extend hi value (s := List.ofFn id)
    (fun j => List.mem_ofFn.mpr ⟨j, rfl⟩) (fun _ => 0)).trans ?_
  funext i
  by_cases hs : start ≤ i
  · by_cases hj : i - start < input.length
    · let j : Fin input.length := ⟨i - start, hj⟩
      have he : address j = i := by dsimp only [address, j]; omega
      rw [ite_eq_left hs, ← he]
      have hsub : address j - start = j.val := Nat.add_sub_cancel_left ..
      rw [hi.extend_apply, hsub, List.getElem?_eq_getElem j.isLt]
      rfl
    · rw [ite_eq_left hs, List.getElem?_eq_none (Nat.le_of_not_gt hj)]
      exact Function.extend_apply' _ _ _ (by
        rintro ⟨j, hj'⟩
        have hval := j.isLt
        dsimp only [address] at hj'
        omega)
  · rw [ite_eq_right hs]
    exact Function.extend_apply' _ _ _ (by
      rintro ⟨j, hj⟩
      dsimp only [address] at hj
      omega)

/-- A scalar bound on every operand of the same fixed source program, including its
job begin, append and end instructions. -/
def fixedVerifierOperandBound {r : ℕ} (program : List (Instruction .exact r)) : ℕ :=
  (program.map fun i => let f := fields (some i); max f.a (max f.b f.c)).foldl max 0

/-- The fixed program's actual instruction fields fit whenever its finite operand
bound fits. Missing instruction slots have the original zero semantics. -/
theorem fixedVerifier_fields_fit {r v : ℕ} (program : List (Instruction .exact r))
    (hfit : Fits v (fixedVerifierOperandBound program)) (pc : ℕ) :
    let f := fields program[pc]?
    Fits v f.a ∧ Fits v f.b ∧ Fits v f.c := by
  intro f
  by_cases hi : pc < program.length
  · let g := fields (some program[pc])
    have hf : f = g := by simp only [f, g, List.getElem?_eq_getElem hi]
    have he : max g.a (max g.b g.c) ≤ fixedVerifierOperandBound program :=
      List.mem_le_foldl_max (List.mem_map.mpr ⟨program[pc], List.getElem_mem hi, rfl⟩)
    rw [hf]
    simp only [max_le_iff] at he
    exact ⟨hfit.of_le he.1, hfit.of_le he.2.1, hfit.of_le he.2.2⟩
  · have hf : f = fields (none : Option (Instruction .exact r)) := by
      simp only [f, List.getElem?_eq_none (Nat.le_of_not_gt hi)]
    rw [hf]
    exact ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, Nat.two_pow_pos _⟩

/-- Every physical description word fits once its genuine fixed data, framed lengths,
ordinary advice addresses, and the original source operands fit. -/
theorem Stored.description_fits {r v h a H : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Stored r v) (param : ι ≃ Fin h) (target : Index ι (Fin a) H)
    (hSize : Fits v D.serialize.length) (hSmall : 5 ≤ v)
    (hOperands : Fits v (fixedVerifierOperandBound D.program))
    (hAdvice : ∀ x ∈ D.advice, Fits v x.1.val) (hFixed : ∀ x ∈ D.fixed, Fits v x)
    (hIndex : 2 * H < 2 ^ v) (hBasis : a ≤ 2 ^ v) :
    ∀ x ∈ description D param target, Fits v x := by
  have hs : D.serialize.length = 3 + 4 * D.program.length + 2 * D.advice.length + D.fixed.length :=
    D.serialize_length
  have hp : ∀ x ∈ D.programWords, Fits v x := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    let f := fields D.program[i.val / 4]?
    obtain ⟨ha, hb, hc⟩ := fixedVerifier_fields_fit D.program hOperands (i.val / 4)
    let j : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
    change Fits v (fieldWord f j)
    have ho : Fits v f.opcode.val :=
      f.opcode.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hSmall)
    have hWord (k : Fin 4) : Fits v (fieldWord f k) := by
      fin_cases k <;> first | exact ho | exact ha | exact hb | exact hc
    exact hWord j
  have ha : ∀ x ∈ D.adviceWords, Fits v x := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rcases hSome : D.advice[i.val / 2]? with _ | e
    · simp only [Option.map_none, Option.getD_none]
      exact Nat.two_pow_pos _
    · simp only [Option.map_some, Option.getD_some]
      split
      · exact hAdvice e (List.mem_of_getElem? hSome)
      · exact e.2.isLt
  simp only [description, Stored.serialize, List.forall_mem_append]
  refine ⟨⟨?_, hp, ha, hFixed⟩, List.forall_mem_ofFn_iff.mpr ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact hSize.of_le (by omega)
  · exact indexWords_fits param (Equiv.refl _) target v hIndex hBasis

/-- The two graph-advice headers fit with their whole input, and all subsequent
words are actual Boolean data. -/
theorem graphColumnAdviceWords_fits {v p b : ℕ} {I F : Type} [Fintype I] [Field F]
    [Fact p.Prime] [Algebra (ZMod p) F]
    (B : Module.Basis (Fin b) (ZMod p) F) (e : GraphEvaluatorAdvice I F)
    (hLength : Fits v (graphColumnAdviceWords B e).length) (hOne : Fits v 1) :
    ∀ x ∈ graphColumnAdviceWords B e, Fits v x := by
  have hl := graphColumnAdviceWords_length B e
  simp only [graphColumnAdviceWords, List.forall_mem_append, List.forall_mem_map]
  refine ⟨?_, (fun b _ => hOne.of_le (Bool.toNat_le b)),
    (fun b _ => hOne.of_le (Bool.toNat_le b))⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> exact hLength.of_le (by omega)

end Cslib.Circuits.Arithmetic.ParseTable.NativeBoundary
