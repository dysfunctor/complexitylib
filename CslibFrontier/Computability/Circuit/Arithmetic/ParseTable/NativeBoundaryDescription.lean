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

open FiniteField.Laurent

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
def fieldWord (f : Fields) (j : Fin 4) : ℕ := ![f.opcode.val, f.a, f.b, f.c] j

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

/-- The prefix starts with the exact native instruction count. -/
theorem Stored.programCount {r w : ℕ} (D : Stored r w) :
    D.serialize[0]?.getD 0 = D.program.length := rfl

/-- The prefix starts with the exact advice record count at its second word. -/
theorem Stored.adviceCount {r w : ℕ} (D : Stored r w) :
    D.serialize[1]?.getD 0 = D.advice.length := rfl

private theorem list_word_suffix {α : Type*} {xs ys : List α} {j : ℕ} :
    (xs ++ ys)[xs.length + j]? = ys[j]? := by
  rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]

/-- The four words at one instruction position are its real native fields. -/
theorem Stored.field_read {r w : ℕ} (D : Stored r w) (i : Fin D.program.length) (j : Fin 4) :
    D.serialize[3 + 4 * i.val + j.val]?.getD 0 = fieldWord (fields D.program[i.val]?) j := by
  have h : 4 * i.val + j.val < 4 * D.program.length := by omega
  have hdiv : (4 * i.val + j.val) / 4 = i.val := by omega
  have hmod : (4 * i.val + j.val) % 4 = j.val := by omega
  erw [Nat.add_assoc, Stored.serialize, list_word_suffix]
  rw [List.getElem?_append_left (by simpa only [Stored.programWords, List.length_ofFn] using h)]
  simp only [Stored.programWords, List.getElem?_ofFn, dite_eq_left h, Option.getD_some, hdiv, hmod,
    Fin.eta]

/-- The two words at one advice position are its actual address and value. -/
theorem Stored.advice_read {r w : ℕ} (D : Stored r w) (i : Fin D.advice.length) (j : Fin 2) :
    D.serialize[3 + 4 * D.program.length + 2 * i.val + j.val]?.getD 0 =
      if j.val = 0 then D.advice[i].1.val else D.advice[i].2.val := by
  have h : 2 * i.val + j.val < 2 * D.advice.length := by omega
  have hdiv : (2 * i.val + j.val) / 2 = i.val := by omega
  have hmod : (2 * i.val + j.val) % 2 = j.val := by omega
  have hp : D.programWords.length = 4 * D.program.length := List.length_ofFn
  erw [Nat.add_assoc, Nat.add_assoc, Stored.serialize, list_word_suffix, ← hp, list_word_suffix]
  rw [List.getElem?_append_left (by simpa only [Stored.adviceWords, List.length_ofFn] using h)]
  simp only [Stored.adviceWords, List.getElem?_ofFn, dite_eq_left h, Option.getD_some, hdiv, hmod,
    List.getElem?_eq_getElem i.isLt, Option.map_some]
  rfl

/-- Decode a physical group of four instruction words, rejecting invalid opcodes. -/
def fetch (r : ℕ) (mem : ℕ → ℕ) (base pc : ℕ) :
    Option (Cslib.WordRAM.RegisterTrace.Jobs.Instruction .exact r) :=
  let pos := base + (3 + 4 * pc)
  if pc < mem base then
    if hp : mem pos < 32 then
      decode r ⟨⟨mem pos, hp⟩, mem (pos + 1), mem (pos + 2), mem (pos + 3)⟩
    else none
  else none

/-- A physical active prefix agrees with the typed native program at every PC. -/
theorem Stored.fetch_eq {r w : ℕ} (D : Stored r w) (mem : ℕ → ℕ) (base pc : ℕ)
    (hmem : ∀ j < D.serialize.length, mem (base + j) = D.serialize[j]?.getD 0) :
    fetch r mem base pc = D.program[pc]? := by
  have hlen : mem base = D.program.length := by
    have h := hmem 0 (by rw [D.serialize_length]; omega)
    simpa only [Nat.add_zero, D.programCount] using h
  dsimp only [fetch]
  rw [hlen]
  by_cases hpc : pc < D.program.length
  · rw [ite_eq_left hpc]
    let f := fields D.program[pc]?
    have hword (j : Fin 4) : mem (base + (3 + 4 * pc) + j.val) = fieldWord f j := by
      rw [Nat.add_assoc, hmem _ (by
        rw [D.serialize_length]
        have := j.isLt
        omega), D.field_read ⟨pc, hpc⟩ j]
    have h0 : mem (base + (3 + 4 * pc)) = f.opcode.val := by
      have he : mem (base + (3 + 4 * pc) + 0) = f.opcode.val := hword 0
      simpa only [Nat.add_zero] using he
    have h1 : mem (base + (3 + 4 * pc) + 1) = f.a := hword 1
    have h2 : mem (base + (3 + 4 * pc) + 2) = f.b := hword 2
    have h3 : mem (base + (3 + 4 * pc) + 3) = f.c := hword 3
    rw [h0, dite_eq_left f.opcode.isLt, h1, h2, h3]
    exact decode_fields _
  · rw [ite_eq_right hpc, List.getElem?_eq_none (by omega)]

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

/-- The same canonical binary guesses used in the column supply the replacement and query. -/
theorem SourceImage.of_bits (D : Stored r w) (param : ι ≃ Fin h)
    (target i : Index ι (Fin a) H) (m : {m : ι → Fin (L + 1) // InDegree m})
    (src guess exponent : ℕ) (mem : ℕ → ℕ) (guessWidth : ℕ)
    (hH : 2 * H < 2 ^ guessWidth) (ha : a ≤ 2 ^ guessWidth) (hL : L < 2 ^ guessWidth)
    (hdesc : ∀ j < (NativeBoundary.description D param target).length,
      mem (src + j) = (NativeBoundary.description D param target)[j]?.getD 0)
    (hindex : ∀ j : Fin (h + 2), mem (guess + j.val) = (Cslib.BitString.equivFin guessWidth
      ((indexBitsEquiv param (Equiv.refl _) guessWidth hH ha i).val j)).val)
    (hquery : ∀ j : Fin h, mem (exponent + j.val) = (Cslib.BitString.equivFin guessWidth
      ((exponentBitsEquiv L guessWidth hL m).val (param.symm j))).val) :
    SourceImage D param target i m.val src guess exponent mem := by
  refine ⟨hdesc, fun j => ?_, fun j => ?_⟩
  · simpa only [indexBitsEquiv_apply] using hindex j
  · simpa only [exponentBitsEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply] using hquery j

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

/-- The physical fixed prefix in the completed copy is the active native program and advice. -/
theorem Prepared.fixedRead {D : Stored r w} {param : ι ≃ Fin h}
    {target i : Index ι (Fin a) H} {m : ι → Fin (L + 1)} {L' : Layout} {mem out : ℕ → ℕ}
    (ready : Prepared D param target i m L' mem out) (hsize : L'.fixedWords = D.serialize.length)
    (j : ℕ) (hj : j < D.serialize.length) : out (L'.output + j) = D.serialize[j]?.getD 0 := by
  have hread := ready.description j
  have hj' : j < L'.descriptionWords := by
    unfold Layout.descriptionWords
    omega
  rw [descriptionView, ite_eq_left hj', NativeBoundary.description,
    List.getElem?_append_left hj] at hread
  exact hread

/-- The next consumer fetches the same typed program at every program counter. -/
theorem Prepared.fetch_eq {D : Stored r w} {param : ι ≃ Fin h}
    {target i : Index ι (Fin a) H} {m : ι → Fin (L + 1)} {L' : Layout} {mem out : ℕ → ℕ}
    (ready : Prepared D param target i m L' mem out) (hsize : L'.fixedWords = D.serialize.length)
    (pc : ℕ) : fetch r out L'.output pc = D.program[pc]? :=
  D.fetch_eq out L'.output pc (ready.fixedRead hsize)

/-- The next consumer also reads the original address and value of every advice record. -/
theorem Prepared.advice_eq {D : Stored r w} {param : ι ≃ Fin h}
    {target i : Index ι (Fin a) H} {m : ι → Fin (L + 1)} {L' : Layout} {mem out : ℕ → ℕ}
    (ready : Prepared D param target i m L' mem out) (hsize : L'.fixedWords = D.serialize.length)
    (j : Fin D.advice.length) (k : Fin 2) :
    out (L'.output + (3 + 4 * D.program.length + 2 * j.val + k.val)) =
      if k.val = 0 then D.advice[j].1.val else D.advice[j].2.val := by
  rw [ready.fixedRead hsize _ (by
    rw [D.serialize_length]
    have := j.isLt
    have := k.isLt
    omega), D.advice_read]

/-- The Cartier block can be put directly after the copied compressor input. -/
theorem entrySources_below (D : Stored r w) (src guess exp dest entry : ℕ)
    (hOriginal : src + D.serialize.length + (h + 2) ≤ dest)
    (hsep : dest + (layout D h src guess exp dest).activeWords ≤ entry) :
    let E := entrySources (layout D h src guess exp dest)
    E.source + (h + 2) ≤ entry ∧ E.target + (h + 2) ≤ entry ∧ E.exponent + h ≤ entry := by
  simp only [entrySources, layout, Layout.indexOutput, Layout.exponentOutput,
    Layout.activeWords, Layout.descriptionWords] at hsep ⊢
  exact ⟨by omega, by omega, by omega⟩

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

/-- Prepare the copy, then pack its Cartier input in the first four copy registers. -/
def withEntryCode (P : Layout) (param : ι ≃ Fin h) {c : ℕ} (axes : Option ι ≃ Fin c)
    (I M A entryBase : ℕ) : Code .exact 21 :=
  .seq code ((TorusEntryInput.code entryBase I M A
    (TorusEntryInput.addresses param axes (entrySources P))).rename (Fin.castAdd 17))

omit [Fintype ι] [DecidableEq ι] in
/-- The code is fixed once the common caller layout and word dimensions have been chosen. -/
theorem withEntryCode_size (P : Layout) (param : ι ≃ Fin h) {c : ℕ}
    (axes : Option ι ≃ Fin c) (I M A entryBase : ℕ) :
    (withEntryCode P param axes I M A entryBase).size ≤
      30 + (8 * TorusEntryInput.span c I M A + 1) := by
  simp only [withEntryCode, Code.seq, Program.Code.size, Code.size_rename, code_size]
  exact Nat.add_le_add_left (TorusEntryInput.code_size_le _ _ _ _ _) _

variable {k : Type*} [Field k] [Finite k] {p b c : ℕ}
  [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

/-- The description copy and Cartier pack run in sequence from the same physical words.
The compressor can still read the full combined input after both blocks finish. -/
theorem exec_with_entry {wordSize reserved : ℕ} (D : Stored r w) (param : ι ≃ Fin h)
    (target i : Index ι (Fin a) H) (m : ι → Fin (L + 1))
    (src guess exponent dest : ℕ) (mem : ℕ → ℕ)
    (input : SourceImage D param target i m src guess exponent mem)
    (valid : (layout D h src guess exponent dest).Valid wordSize reserved)
    (hOriginal : src + D.serialize.length + (h + 2) ≤ dest)
    (hmem : ∀ j, Fits wordSize (mem j))
    (axes : Option ι ≃ Fin c) (B : Module.Basis (Fin a) (ZMod p) k)
    (u S W I M entryBase : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (entryCode : List (ArithOp ℕ × List ℕ) × List ℕ)
    (hsep : dest + (layout D h src guess exponent dest).activeWords ≤ entryBase)
    (hFit : Fits wordSize (entryBase + TorusEntryInput.span c I M (Nat.clog 2 a))) :
    let P := layout D h src guess exponent dest
    let μ := fun z : Option ι => z.elim 0 (fun j => (m j).val)
    let addr := TorusEntryAddresses.packed c I M (Nat.clog 2 a) entryBase
    let axis := torusEntryAxis (k := k) (p := p) axes u S H I M i target μ
    let fixed := publicTorusEntryOfGuesses axes B u S H W I M V i target μ
      (fun _ _ _ => false) entryCode (fun _ => false)
    let length := TorusEntryInput.span c I M (Nat.clog 2 a)
    ∃ y, ExecWithin wordSize (withEntryCode P param axes I M (Nat.clog 2 a) entryBase)
        (initial P mem) y (ticks P + (8 * length + 1)) ∧ y.Bounded wordSize ∧
      addr.Ready axis fixed b (Nat.clog 2 p) y ∧
      (∀ j, compressorView P y.mem j = (compressorWords D param i m)[j]?.getD 0) ∧
      ∀ j, j < dest ∨
        (dest + P.activeWords ≤ j ∧ j < entryBase) ∨ entryBase + length ≤ j → y.mem j = mem j := by
  intro P μ addr axis fixed length
  obtain ⟨x, hCopy, hBound, prepared⟩ := exec D param target i m src guess exponent dest mem
    input valid hOriginal hmem
  obtain ⟨hs, ht, he⟩ := entrySources_below D src guess exponent dest entryBase hOriginal hsep
  let bank : Fin 4 ↪ Fin 21 := ⟨Fin.castAdd 17, Fin.castAdd_injective 4 17⟩
  obtain ⟨y, hy, hY, hReady, hFrame, _⟩ := TorusEntryInput.boxed_exec_in bank param axes
    (entrySources P) B u S W I M entryBase V i target (fun j => (m j).val) entryCode x
    prepared.entry hBound hs ht he hFit
  have hLeft : dest + P.activeWords ≤ entryBase := hsep
  refine ⟨y, hCopy.seq hy, hY, hReady, ?_, ?_⟩
  · intro j
    rw [← prepared.compressor j]
    unfold compressorView
    by_cases hj : j < P.activeWords
    · rw [ite_eq_left hj, ite_eq_left hj]
      exact hFrame _ (Or.inl (by change dest + j < entryBase; omega))
    · rw [ite_eq_right hj, ite_eq_right hj]
  · intro j hj
    rcases hj with hj | ⟨hj, hj'⟩ | hj
    · exact (hFrame _ (Or.inl (by omega))).trans (prepared.image.outside _ (Or.inl hj))
    · exact (hFrame _ (Or.inl hj')).trans (prepared.image.outside _ (Or.inr hj))
    · refine (hFrame _ (Or.inr hj)).trans (prepared.image.outside _ (Or.inr ?_))
      change dest + P.activeWords ≤ j
      omega

end Boundary

end Cslib.Circuits.Arithmetic.ParseTable.NativeBoundary

end
