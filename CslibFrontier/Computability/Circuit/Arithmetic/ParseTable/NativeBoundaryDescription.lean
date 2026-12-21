/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusEntryInput
public import CslibFrontier.Computability.WordRAM.DescriptionAppend
public import CslibFrontier.Computability.WordRAM.Trace.InstructionFetch

/-!
# The actual Section 19 description copy

The source serialization uses the native opcode and operand words, address-value
advice records, and the remaining fixed data. The index is one contiguous final
field. The new compressor input is the active description for the guessed index
immediately followed by the dense exponent in parameter order.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 19][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeBoundary

open Cslib.ForMathlib.FiniteField.Laurent

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler CartierRow
open Cslib.WordRAM.DescriptionCopy.Append
open Turing.MultiTapeTM

/-- The fixed native program, its addressed advice, and the remaining fixed data.
The latter includes parameters and the distinguished boundary index. -/
structure Stored (r w : ℕ) where
  /-- Exact-basis public instructions and job commands. -/
  program : List (Cslib.WordRAM.RegisterTrace.Jobs.Instruction .exact r)
  /-- The address and data words supplied to the public RAM. -/
  advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))
  /-- Other data that do not change with the variable index. -/
  fixed : List ℕ

/-- One of the four native instruction fields in memory order. -/
def fieldWord (f : Uniform.Record) (j : Fin 4) : ℕ := ![f.opcode, f.first, f.second, f.third] j

/-- The raw instruction words have exactly the compiler's opcode and operand format. -/
def Stored.programWords {r w : ℕ} (D : Stored r w) : List ℕ :=
  List.ofFn fun a : Fin (4 * D.program.length) =>
    fieldWord (fields D.program[a.val / 4]?) ⟨a.val % 4, Nat.mod_lt _ (by decide)⟩

/-- Address-value advice records use the same order as the public trace advice. -/
def Stored.adviceWords {r w : ℕ} (D : Stored r w) : List ℕ :=
  List.ofFn fun a : Fin (2 * D.advice.length) =>
    (D.advice[a.val / 2]?.map fun pair =>
      if a.val % 2 = 0 then pair.1.val else pair.2.val).getD 0

/-- The lengths precede the instruction, advice and fixed-data regions. -/
def Stored.serialize {r w : ℕ} (D : Stored r w) : List ℕ :=
  [D.program.length, D.advice.length, D.fixed.length] ++
    (D.programWords ++ (D.adviceWords ++ D.fixed))

/-- Serialization places the fixed data immediately after the lengths, program and advice. -/
theorem Stored.serialize_split {r w : ℕ} (D : Stored r w) :
    ∃ front : List ℕ, front.length = 3 + 4 * D.program.length + 2 * D.advice.length ∧
      D.serialize = front ++ D.fixed := by
  rw [Stored.serialize, ← List.append_assoc, ← List.append_assoc]
  refine ⟨_, ?_, rfl⟩
  simp only [List.length_append, Stored.programWords, Stored.adviceWords, List.length_ofFn]
  rfl

/-- Number of fixed words, including the three length headers. -/
theorem Stored.serialize_length {r w : ℕ} (D : Stored r w) :
    D.serialize.length = 3 + 4 * D.program.length + 2 * D.advice.length + D.fixed.length := by
  obtain ⟨front, size, split⟩ := D.serialize_split
  rw [split, List.length_append, size]

private theorem list_word_suffix {α : Type*} {xs ys : List α} {j : ℕ} :
    (xs ++ ys)[xs.length + j]? = ys[j]? := by
  rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]

section Boundary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r w h a H L : ℕ}

/-- Contiguous serialization of the active part of the description with a chosen index. -/
def description (D : Stored r w) (param : ι ≃ Fin h) (i : Index ι (Fin a) H) : List ℕ :=
  D.serialize ++ List.ofFn (indexWords param (Equiv.refl _) i)

/-- The compressor receives precisely the active description followed by the dense exponents. -/
def compressorWords (D : Stored r w) (param : ι ≃ Fin h) (i : Index ι (Fin a) H)
    (m : ι → Fin (L + 1)) : List ℕ :=
  description D param i ++ List.ofFn (fun a : Fin h => (m (param.symm a)).val)

/-- Concrete layout with one native word per field and per exponent. -/
def layout (D : Stored r w) (h source guess exponent dest : ℕ) : Layout :=
  ⟨source, guess, exponent, dest, D.serialize.length, h + 2, h⟩

/-- The compressor input length includes the dense exponent words and skips unused padding. -/
theorem compressorWords_length (D : Stored r w) (param : ι ≃ Fin h) (i : Index ι (Fin a) H)
    (m : ι → Fin (L + 1)) (src guess exponent dest : ℕ) :
    (compressorWords D param i m).length = (layout D h src guess exponent dest).activeWords := by
  simp only [compressorWords, description, layout, Layout.activeWords, Layout.descriptionWords,
    List.length_append, List.length_ofFn]

/-- The memory holds the serialized active description for the input index, the guessed
replacement, and the dense exponent words. -/
structure SourceImage (D : Stored r w) (param : ι ≃ Fin h) (target i : Index ι (Fin a) H)
    (m : ι → Fin (L + 1)) (src guess exponent : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The old active description, including its original boundary index. -/
  description : ∀ j < (description D param target).length,
    mem (src + j) = (description D param target)[j]?.getD 0
  /-- The accepted source index words. -/
  index : ∀ j : Fin (h + 2), mem (guess + j.val) = indexWords param (Equiv.refl _) i j
  /-- The dense exponent supplied in parameter order. -/
  exponents : ∀ j : Fin h, mem (exponent + j.val) = (m (param.symm j)).val

/-- The virtual description reads physically present active words and zero padding. -/
def descriptionView (L : Layout) (mem : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j < L.descriptionWords then mem (L.output + j) else 0

/-- The compressor sees one combined array followed by zero padding. -/
def compressorView (L : Layout) (mem : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j < L.activeWords then mem (L.output + j) else 0

/-- The same completed copy supplies the source row, original target row, and monomial
to the native entry packer. The original target remains in the old description. -/
def entrySources (L : Layout) : TorusEntryInput.Layout :=
  ⟨L.indexOutput, L.source + L.fixedWords, L.exponentOutput⟩

private theorem list_word_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (j : Fin n) :
    (List.ofFn f)[j.val]? = some (f j) := by
  simp only [List.getElem?_ofFn, dite_eq_left j.isLt, Fin.eta]

/-- Read the unchanged serialized prefix from the original description. -/
theorem SourceImage.prefix {D : Stored r w} {param : ι ≃ Fin h}
    {target i : Index ι (Fin a) H} {m : ι → Fin (L + 1)} {src guess exponent : ℕ} {mem : ℕ → ℕ}
    (input : SourceImage D param target i m src guess exponent mem) (j : ℕ)
    (hj : j < D.serialize.length) : mem (src + j) = D.serialize[j]?.getD 0 := by
  have hdesc : j < (NativeBoundary.description D param target).length := by
    rw [NativeBoundary.description, List.length_append]
    omega
  rw [input.description j hdesc, NativeBoundary.description, List.getElem?_append_left hj]

/-- Read the original boundary row from the old description. -/
theorem SourceImage.targetIndex {D : Stored r w} {param : ι ≃ Fin h}
    {target i : Index ι (Fin a) H} {m : ι → Fin (L + 1)} {src guess exponent : ℕ} {mem : ℕ → ℕ}
    (input : SourceImage D param target i m src guess exponent mem) (j : Fin (h + 2)) :
    mem (src + D.serialize.length + j.val) = indexWords param (Equiv.refl _) target j := by
  have hdesc : D.serialize.length + j.val < (NativeBoundary.description D param target).length := by
    simpa only [NativeBoundary.description, List.length_append, List.length_ofFn,
      Nat.add_lt_add_iff_left] using j.isLt
  rw [Nat.add_assoc, input.description _ hdesc, NativeBoundary.description, list_word_suffix,
    list_word_ofFn, Option.getD_some]

/-- Exact read agreement for both consumers of the native copy. -/
structure Prepared (D : Stored r w) (param : ι ≃ Fin h) (target i : Index ι (Fin a) H)
    (m : ι → Fin (L + 1)) (L' : Layout) (mem output : ℕ → ℕ) : Prop where
  /-- All three physical blocks were copied and all other cells are framed. -/
  image : Image L' mem output
  /-- The verifier reads the exact description for the replacement index, with zero padding. -/
  description : ∀ j, descriptionView L' output j = (description D param i)[j]?.getD 0
  /-- The combined active compressor input followed by zero padding. -/
  compressor : ∀ j, compressorView L' output j = (compressorWords D param i m)[j]?.getD 0
  /-- The same index and exponent words are ready to feed the native Cartier packer. -/
  entry : TorusEntryInput.Boxed (entrySources L') param i target (fun a => (m a).val) output

/-- One exact native program rewrites the active description and appends the dense exponents,
while keeping the original target for the entry test. -/
theorem exec {wordSize reserved : ℕ} (D : Stored r w) (param : ι ≃ Fin h)
    (target i : Index ι (Fin a) H) (m : ι → Fin (L + 1))
    (src guess exponent dest : ℕ) (mem : ℕ → ℕ)
    (input : SourceImage D param target i m src guess exponent mem)
    (valid : (layout D h src guess exponent dest).Valid wordSize reserved)
    (hOriginal : src + D.serialize.length + (h + 2) ≤ dest)
    (hmem : ∀ j, Fits wordSize (mem j)) :
    let P := layout D h src guess exponent dest
    ∃ y, ExecWithin wordSize code (initial P mem) y (ticks P) ∧
      y.Bounded wordSize ∧ Prepared D param target i m P mem y.mem := by
  intro P
  have ha : D.serialize.length + (h + 2) + h ≤ reserved := valid.active_le
  have h1 : Fits wordSize 1 := valid.end_fits.of_le (by
    change 1 ≤ dest + reserved
    omega)
  obtain ⟨y, hy, hyMem⟩ := Cslib.WordRAM.DescriptionCopy.Append.exec valid mem h1
  have described (j : ℕ) (hj : j < P.descriptionWords) :
      y.mem (P.output + j) = (description D param i)[j]?.getD 0 := by
    change j < D.serialize.length + (h + 2) at hj
    unfold description
    by_cases hp : j < D.serialize.length
    · rw [hyMem.fixedRead _ hp]
      change mem (src + j) = _
      rw [input.prefix _ hp, List.getElem?_append_left hp]
    · let k : Fin (h + 2) := ⟨j - D.serialize.length, by omega⟩
      have hk : D.serialize.length + k.val = j := by dsimp only [k]; omega
      have hd : P.output + j = P.indexOutput + k.val := by
        change dest + j = dest + D.serialize.length + k.val
        omega
      rw [hd, hyMem.indexRead _ k.isLt]
      change mem (guess + k.val) = _
      rw [input.index k, ← hk, list_word_suffix, list_word_ofFn, Option.getD_some]
  refine ⟨y, hy, hy.bounded (initial_bounded valid mem hmem), ⟨hyMem, ?_, ?_, ?_⟩⟩
  · intro j
    unfold descriptionView
    by_cases hj : j < P.descriptionWords
    · exact (ite_eq_left hj).trans (described j hj)
    · rw [ite_eq_right hj, List.getElem?_eq_none (by
        simpa only [P, layout, Layout.descriptionWords, description, List.length_append,
          List.length_ofFn] using Nat.le_of_not_gt hj)]
      rfl
  · intro j
    unfold compressorView
    by_cases hj : j < P.activeWords
    · rw [ite_eq_left hj]
      by_cases hd : j < P.descriptionWords
      · rw [compressorWords, List.getElem?_append_left (by
          simpa only [P, layout, Layout.descriptionWords, description, List.length_append,
            List.length_ofFn] using hd)]
        exact described j hd
      · have hj' : j < D.serialize.length + (h + 2) + h := hj
        have hd' : ¬ j < D.serialize.length + (h + 2) := hd
        let k : Fin h := ⟨j - P.descriptionWords, by
          change j - (D.serialize.length + (h + 2)) < h
          omega⟩
        have hk : (description D param i).length + k.val = j := by
          simp only [description, List.length_append, List.length_ofFn, k, P, layout,
            Layout.descriptionWords]
          omega
        have he : P.output + j = P.exponentOutput + k.val := by
          change dest + j = dest + (D.serialize.length + (h + 2)) + k.val
          rw [description, List.length_append, List.length_ofFn] at hk
          omega
        rw [he, hyMem.exponentRead _ k.isLt]
        change mem (exponent + k.val) = _
        rw [input.exponents k, compressorWords, ← hk, list_word_suffix, list_word_ofFn,
          Option.getD_some]
    · rw [ite_eq_right hj, List.getElem?_eq_none (by
        rw [compressorWords_length D param i m src guess exponent dest]
        exact Nat.le_of_not_gt hj)]
      rfl
  · constructor
    · intro j
      exact (hyMem.indexRead _ j.isLt).trans (input.index j)
    · intro j
      rw [entrySources, hyMem.outside _ (Or.inl (by
        change src + D.serialize.length + j.val < dest
        have := j.isLt
        omega))]
      exact input.targetIndex j
    · intro t
      rw [entrySources, hyMem.exponentRead _ (param t).isLt]
      change mem (exponent + (param t).val) = _
      rw [input.exponents (param t), Equiv.symm_apply_apply]

variable {k : Type*} [Field k] [Finite k] {p b c : ℕ}
  [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

end Boundary

end Cslib.Circuits.Arithmetic.ParseTable.NativeBoundary

end
