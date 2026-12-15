/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeGraphColumn
public import CslibFrontier.Computability.WordRAM.ScratchInput.BitFrame
import CslibFrontier.Computability.WordRAM.RegisterFrame
import Mathlib.Data.List.GetD

/-!
# Pack the caller inputs of a native Cartier entry

The shared prefix holds a little-endian basis index for each of the two boundary
rows and the three little-endian words of each axis. It is populated from the
already checked boxed source row, target row, and monomial exponent words.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.TorusEntryInput

open FiniteField.Laurent

open Cslib.BitString Cslib.WordRAM CartierRow

/-- The shared words in the same axis order as the native entry template. -/
structure Fields (c : ℕ) (α : Type*) where
  /-- Basis index of the source row. -/
  sourceBasis : α
  /-- Basis index of the target row. -/
  targetBasis : α
  /-- Shifted source coordinate. -/
  source : Fin c → α
  /-- Shifted target coordinate. -/
  target : Fin c → α
  /-- Monomial coordinate. -/
  monomial : Fin c → α

/-- Number of bit cells in the caller prefix. -/
@[expose] def span (c I M A : ℕ) : ℕ := 2 * A + c * (2 * I + M)

/-- The caller prefix is covered by the entry's existing frame-size bound. -/
theorem span_le_frameBound (p a b c W I M box advice : ℕ) :
    span c I M (Nat.clog 2 a) ≤ torusEntryFrameBound p a b c W I M box advice := by
  let C := b * (2 * Nat.clog 2 p + 1)
  have h := Nat.mul_le_mul_left c
    (show 2 * I + M ≤ 2 * (box + 4 * I + 2 * M + C + 1) + 1 by omega)
  change 2 * Nat.clog 2 a + c * (2 * I + M) ≤
    11 + 3 * Nat.clog 2 p + 2 * W + 2 * (c * (2 * (box + 4 * I + 2 * M + C + 1) + 1)) +
      2 * C + 4 * (a * (2 * C + 1)) + 4 * Nat.clog 2 a + 2 * advice
  omega

private def select {c : ℕ} {α β : Type*} (I M A : ℕ) (f : Fields c α)
    (digit : α → ℕ → β) (default : β) (x : ℕ) : β :=
  if x < A then digit f.sourceBasis x
  else if x < 2 * A then digit f.targetBasis (x - A)
  else
    let stride := 2 * I + M
    let row := (x - 2 * A) / stride
    let j := (x - 2 * A) % stride
    if h : row < c then
      if j < I then digit (f.source ⟨row, h⟩) j
      else if j < 2 * I then digit (f.target ⟨row, h⟩) (j - I)
      else digit (f.monomial ⟨row, h⟩) (j - 2 * I)
    else default

private theorem select_axis {c I M A : ℕ} {α β : Type*} (f : Fields c α)
    (digit : α → ℕ → β) (default : β) (l : Fin c) {j : ℕ} (hj : j < 2 * I + M) :
    select I M A f digit default (2 * A + l.val * (2 * I + M) + j) =
      if j < I then digit (f.source l) j
      else if j < 2 * I then digit (f.target l) (j - I)
      else digit (f.monomial l) (j - 2 * I) := by
  have hup : 0 < 2 * I + M := by omega
  have h1 : ¬ (2 * A + l.val * (2 * I + M) + j < A) := by omega
  have h2 : ¬ (2 * A + l.val * (2 * I + M) + j < 2 * A) := by omega
  have h3 : 2 * A + l.val * (2 * I + M) + j - 2 * A = (2 * I + M) * l.val + j := by
    rw [Nat.mul_comm (2 * I + M) l.val]
    omega
  simp only [select, ite_eq_right h1, ite_eq_right h2, h3, Nat.mul_add_div hup, Nat.mul_add_mod,
    Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.add_zero, dite_eq_left l.isLt, Fin.eta]

/-- The bit held at this physical address according to the caller's boxed values. -/
def read {c : ℕ} (base I M A : ℕ) (f : Fields c ℕ) (address : ℕ) : Bool :=
  select I M A f Nat.testBit false (address - base)

/-- Install the shared input prefix, retaining memory outside the prefix. -/
def install {c : ℕ} (mem : ℕ → ℕ) (base I M A : ℕ) (f : Fields c ℕ) : ℕ → ℕ :=
  ScratchInput.installPrefix mem
    (fun z => (select I M A f Nat.testBit false z).toNat) base (span c I M A)

/-- A caller can concatenate native scratch directly above the packed prefix. -/
theorem install_outside {c base I M A a : ℕ} (mem : ℕ → ℕ) (f : Fields c ℕ)
    (ha : a < base ∨ base + span c I M A ≤ a) :
    install mem base I M A f a = mem a := by
  exact ScratchInput.installPrefix_outside (by omega)

/-- The installed shared bits satisfy the entry reader whenever they are the five boxed
values used by its fixed template. -/
theorem reads {c I M A : ℕ} (base : ℕ) (f : Fields c ℕ)
    (axis : Fin c → PublicTorusAxis) (fixed : PublicTorusEntry)
    (hSB : fixed.source = lowBits A f.sourceBasis) (hTB : fixed.target = lowBits A f.targetBasis)
    (hS : ∀ l, (axis l).source = lowBits I (f.source l))
    (hT : ∀ l, (axis l).target = lowBits I (f.target l))
    (hM : ∀ l, (axis l).monomial = lowBits M (f.monomial l)) :
    (TorusEntryAddresses.packed c I M A base).Reads axis fixed (read base I M A f) := by
  constructor
  · rw [hSB, lowBits_eq_ofFn]
    apply congrArg List.ofFn
    funext j
    simp only [Function.comp_apply, TorusEntryAddresses.packed, read, Nat.add_sub_cancel_left,
      select, ite_eq_left j.isLt]
  · rw [hTB, lowBits_eq_ofFn]
    apply congrArg List.ofFn
    funext j
    have h : ¬ A + j.val < A := by omega
    have h' : A + j.val < 2 * A := by have := j.isLt; omega
    simp only [Function.comp_apply, TorusEntryAddresses.packed, Nat.add_assoc, read,
      Nat.add_sub_cancel_left, select, ite_eq_right h, ite_eq_left h', Nat.add_sub_cancel_left]
  · intro l
    rw [hS, lowBits_eq_ofFn]
    apply congrArg List.ofFn
    funext j
    have hj : j.val < 2 * I + M := by have := j.isLt; omega
    simpa only [Function.comp_apply, TorusEntryAddresses.packed, Nat.add_assoc, read,
      Nat.add_sub_cancel_left] using
      (select_axis (A := A) f Nat.testBit false l hj).trans (ite_eq_left j.isLt)
  · intro l
    rw [hT, lowBits_eq_ofFn]
    apply congrArg List.ofFn
    funext j
    have hj : I + j.val < 2 * I + M := by have := j.isLt; omega
    have h : ¬ I + j.val < I := by omega
    have h' : I + j.val < 2 * I := by have := j.isLt; omega
    have he := select_axis (A := A) f Nat.testBit false l hj
    simp only [ite_eq_right h, ite_eq_left h', Nat.add_sub_cancel_left] at he
    simpa only [Function.comp_apply, TorusEntryAddresses.packed, Nat.add_assoc, read,
      Nat.add_sub_cancel_left] using he
  · intro l
    rw [hM, lowBits_eq_ofFn]
    apply congrArg List.ofFn
    funext j
    have hj : 2 * I + j.val < 2 * I + M := by have := j.isLt; omega
    have h : ¬ 2 * I + j.val < I := by omega
    have h' : ¬ 2 * I + j.val < 2 * I := by omega
    have he := select_axis (A := A) f Nat.testBit false l hj
    simp only [ite_eq_right h, ite_eq_right h', Nat.add_sub_cancel_left] at he
    simpa only [Function.comp_apply, TorusEntryAddresses.packed, Nat.add_assoc, read,
      Nat.add_sub_cancel_left] using he

/-- The exact caller state can be supplied at any word width admitting a Boolean cell. -/
theorem ready {c I M A r : ℕ} (base : ℕ) (x : Data r) (f : Fields c ℕ)
    (axis : Fin c → PublicTorusAxis) (fixed : PublicTorusEntry) (b k : ℕ)
    (hr : (TorusEntryAddresses.packed c I M A base).Reads axis fixed (read base I M A f)) :
    (TorusEntryAddresses.packed c I M A base).Ready axis fixed b k
      (⟨x.regs, install x.mem base I M A f⟩ : Data r) := by
  unfold TorusEntryAddresses.Ready
  refine ⟨read base I M A f, hr, ?_⟩
  intro z hz
  obtain ⟨hl, hu⟩ := TorusEntryAddresses.packed_read_bounds base z axis fixed hz
  have h := ScratchInput.installPrefix_read (mem := x.mem)
    (input := fun a => (select I M A f Nat.testBit false a).toNat)
    (base := base) (n := span c I M A) (j := z - base) (by unfold span; omega)
  simpa only [Nat.add_sub_of_le hl, install, read] using h

/-- Packing changes only Boolean cells and leaves all registers untouched. -/
theorem install_bounded {c r w : ℕ} (base I M A : ℕ) (x : Data r) (f : Fields c ℕ)
    (hx : x.Bounded w) (h1 : Fits w 1) :
    (⟨x.regs, install x.mem base I M A f⟩ : Data r).Bounded w := by
  refine ⟨hx.1, fun j => ?_⟩
  by_cases hj : base ≤ j ∧ j < base + span c I M A
  · have h := ScratchInput.installPrefix_read (mem := x.mem)
      (input := fun a => (select I M A f Nat.testBit false a).toNat)
      (base := base) (n := span c I M A) (j := j - base) (by omega)
    rw [Nat.add_sub_of_le hj.1] at h
    change Fits w (install x.mem base I M A f j)
    rw [install, h]
    exact h1.of_le (Bool.toNat_le _)
  · change Fits w (install x.mem base I M A f j)
    rw [show install x.mem base I M A f j = x.mem j from install_outside _ _ (by omega)]
    exact hx.2 j

/-- Each source word either occupies a caller address or is the distinguished zero exponent. -/
@[expose] def Fields.load {c : ℕ} (f : Fields c (Option ℕ)) (mem : ℕ → ℕ) : Fields c ℕ where
  sourceBasis := f.sourceBasis.elim 0 mem
  targetBasis := f.targetBasis.elim 0 mem
  source l := (f.source l).elim 0 mem
  target l := (f.target l).elim 0 mem
  monomial l := (f.monomial l).elim 0 mem

/-- The source addresses are strictly below the destination prefix. -/
structure Fields.Below {c : ℕ} (f : Fields c (Option ℕ)) (base : ℕ) : Prop where
  /-- Source basis address. -/
  sourceBasis : ∀ a ∈ f.sourceBasis, a < base
  /-- Target basis address. -/
  targetBasis : ∀ a ∈ f.targetBasis, a < base
  /-- Source coordinate addresses. -/
  source : ∀ l a, a ∈ f.source l → a < base
  /-- Target coordinate addresses. -/
  target : ∀ l a, a ∈ f.target l → a < base
  /-- Monomial coordinate addresses. -/
  monomial : ∀ l a, a ∈ f.monomial l → a < base

private def wordBit (source : Option ℕ) (j : ℕ) : BitFrame.Source :=
  source.elim (.literal false) (fun a => .bit a j)

private theorem value_wordBit (mem : ℕ → ℕ) (word : Option ℕ) (j : ℕ) :
    (wordBit word j).value mem = (word.elim 0 mem).testBit j := by
  cases word <;> simp [wordBit, BitFrame.Source.value]

private theorem value_select {c I M A : ℕ} (f : Fields c (Option ℕ)) (mem : ℕ → ℕ) (j : ℕ) :
    (select I M A f wordBit (.literal false) j).value mem =
      select I M A (f.load mem) Nat.testBit false j := by
  unfold select
  split
  · exact value_wordBit _ _ _
  split
  · exact value_wordBit _ _ _
  dsimp only
  split
  · split
    · exact value_wordBit _ _ _
    split
    · exact value_wordBit _ _ _
    · exact value_wordBit _ _ _
  · rfl

private theorem wordBit_bounds {source : Option ℕ} {j a i base : ℕ}
    (h : wordBit source j = .bit a i) (hmem : ∀ q ∈ source, q < base) :
    a < base ∧ i = j := by
  cases source with
  | none => cases h
  | some q =>
    obtain ⟨rfl, rfl⟩ := BitFrame.Source.bit.inj h
    exact ⟨hmem q rfl, rfl⟩

private theorem select_bounds {c I M A base : ℕ} (f : Fields c (Option ℕ))
    (hf : f.Below base) {j a i : ℕ} (hin : j < span c I M A)
    (h : select I M A f wordBit (.literal false) j = .bit a i) :
    a < base ∧ i < max A (max I M) := by
  unfold select at h
  split at h
  · rename_i hj
    obtain ⟨ha, rfl⟩ := wordBit_bounds h hf.sourceBasis
    exact ⟨ha, hj.trans_le (le_max_left ..)⟩
  split at h
  · rename_i hj
    obtain ⟨ha, rfl⟩ := wordBit_bounds h hf.targetBasis
    exact ⟨ha, (show j - A < A by omega).trans_le (le_max_left ..)⟩
  rename_i hout
  dsimp only at h
  split at h
  · split at h
    · rename_i hj
      obtain ⟨ha, rfl⟩ := wordBit_bounds h (hf.source _)
      exact ⟨ha, hj.trans_le ((le_max_left I M).trans (le_max_right ..))⟩
    split at h
    · rename_i hj
      obtain ⟨ha, rfl⟩ := wordBit_bounds h (hf.target _)
      have h' : (j - 2 * A) % (2 * I + M) - I < I := by omega
      exact ⟨ha, h'.trans_le ((le_max_left I M).trans (le_max_right ..))⟩
    · obtain ⟨ha, rfl⟩ := wordBit_bounds h (hf.monomial _)
      have hblock : 0 < 2 * I + M := by
        by_contra! hzero
        rw [span, show 2 * I + M = 0 by omega, Nat.mul_zero, Nat.add_zero] at hin
        omega
      have hj := Nat.mod_lt (j - 2 * A) hblock
      have h' : (j - 2 * A) % (2 * I + M) - 2 * I < M := by omega
      exact ⟨ha, h'.trans_le ((le_max_right I M).trans (le_max_right ..))⟩
  · cases h

/-- In memory order, the bit sources for the two basis indices and all axis triples.
The fixed loop and the unrolled writer use exactly this same list. -/
def pins {c : ℕ} (I M A : ℕ) (f : Fields c (Option ℕ)) : List BitFrame.Source :=
  List.ofFn fun j : Fin (span c I M A) => select I M A f wordBit (.literal false) j.val

theorem pins_length {c I M A : ℕ} (f : Fields c (Option ℕ)) :
    (pins I M A f).length = span c I M A := List.length_ofFn

/-- Every pin reading a word uses a source below the destination and a bit within
one of the three advertised widths. -/
theorem bit_mem_pins {c I M A base a i : ℕ} {f : Fields c (Option ℕ)}
    (hf : f.Below base) (ha : BitFrame.Source.bit a i ∈ pins I M A f) :
    a < base ∧ i < max A (max I M) := by
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp ha
  exact select_bounds f hf j.isLt hj

/-- Writing the pin values realizes the shared input layout at every address. -/
theorem install_pins {c I M A : ℕ} (base : ℕ) (f : Fields c (Option ℕ)) (mem : ℕ → ℕ) :
    ScratchInput.installPrefix mem
      (((pins I M A f).map (Bool.toNat ∘ BitFrame.Source.value mem)).getD · 0)
      base (span c I M A) = install mem base I M A (f.load mem) := by
  funext a
  by_cases ha : base ≤ a ∧ a < base + span c I M A
  · have hj : a - base < span c I M A := by omega
    have get_eq : ((pins I M A f).map (Bool.toNat ∘ BitFrame.Source.value mem)).getD
        (a - base) 0 = (select I M A (f.load mem) Nat.testBit false (a - base)).toNat := by
      rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map, pins_length] using hj)]
      simp only [pins, List.getElem_map, List.getElem_ofFn, Function.comp_apply, value_select]
    simpa only [install, ScratchInput.installPrefix, ite_eq_left ha] using get_eq
  · simp only [install, ScratchInput.installPrefix, ite_eq_right ha]

/-- A fixed packing block for the given caller address layout. Its code does not depend on
the selected boundary indices or exponent. -/
def code {c : ℕ} (base I M A : ℕ) (f : Fields c (Option ℕ)) : Code .exact 4 :=
  BitFrame.program base (pins I M A f)

/-- Linear instruction bound in the number of shared input bits. -/
theorem code_size_le {c : ℕ} (base I M A : ℕ) (f : Fields c (Option ℕ)) :
    (code base I M A f).size ≤ 8 * span c I M A + 1 := by
  simpa only [code, pins_length] using BitFrame.program_size_le base (pins I M A f)

/-- A deterministic native prefix writes the exact shared bit frame, with linear clock and
with unchanged memory outside that frame. -/
theorem exec {c w : ℕ} (base I M A : ℕ) (f : Fields c (Option ℕ)) (x : Data 4)
    (hf : f.Below base) (hx : x.Bounded w)
    (hwidth : Fits w (max A (max I M))) (hend : Fits w (base + span c I M A)) :
    ∃ y, ExecWithin w (code base I M A f) x y (8 * span c I M A + 1) ∧
      y.Bounded w ∧ y.mem = install x.mem base I M A (f.load x.mem) := by
  have hread (a i : ℕ) (ha : BitFrame.Source.bit a i ∈ pins I M A f) :
      a < base ∧ Fits w i ∧ Fits w (x.mem a) := by
    obtain ⟨haddr, hi⟩ := bit_mem_pins hf ha
    exact ⟨haddr, hwidth.of_le hi.le, hx.2 a⟩
  obtain ⟨y, hy, hm⟩ := BitFrame.exec (pins I M A f) x
    (by simpa only [pins_length] using hend) hread
  refine ⟨y, by simpa only [code, pins_length] using hy, hy.bounded hx, ?_⟩
  rw [hm, pins_length]
  exact install_pins base f x.mem

/-- Bases of the two checked boundary rows and the bounded exponent vector. -/
structure Layout where
  /-- Base of the source row in `CartierRow.indexWords` order. -/
  source : ℕ
  /-- Base of the target row in `CartierRow.indexWords` order. -/
  target : ℕ
  /-- Base of the exponent vector in parameter order. -/
  exponent : ℕ

section Boxed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {h a H c : ℕ}

private def axisWord (param : ι ≃ Fin h) : Option ι → Fin (h + 2)
  | none => 0
  | some t => (param t).succ.succ

/-- Select the source words from the existing boundary and exponent storage. The distinguished
axis has monomial exponent zero. -/
def addresses (param : ι ≃ Fin h) (axes : Option ι ≃ Fin c) (L : Layout) :
    Fields c (Option ℕ) where
  sourceBasis := some (L.source + (0 : Fin (h + 1)).succ.val)
  targetBasis := some (L.target + (0 : Fin (h + 1)).succ.val)
  source l := some (L.source + (axisWord param (axes.symm l)).val)
  target l := some (L.target + (axisWord param (axes.symm l)).val)
  monomial l := (axes.symm l).map fun t => L.exponent + (param t).val

/-- The source and target rectangles match the actual words of the boxed indices.
The exponent words use the same parameter enumeration. -/
structure Boxed (L : Layout) (param : ι ≃ Fin h) (i j : Index ι (Fin a) H) (m : ι → ℕ)
    (mem : ℕ → ℕ) : Prop where
  /-- Source row word image. -/
  source : ∀ t : Fin (h + 2), mem (L.source + t.val) = indexWords param (Equiv.refl _) i t
  /-- Target row word image. -/
  target : ∀ t : Fin (h + 2), mem (L.target + t.val) = indexWords param (Equiv.refl _) j t
  /-- Checked exponent word image. -/
  exponent : ∀ t : ι, mem (L.exponent + (param t).val) = m t

/-- Agreement on the three physical reads of the Cartier packer. -/
structure Layout.Agrees (box : Layout) (size : ℕ)
    (before after : ℕ → ℕ) : Prop where
  /-- Agreement on the copied source row, including its basis coordinate. -/
  source : ∀ a, box.source ≤ a → a < box.source + (size + 2) → after a = before a
  /-- Agreement on the retained target row, including its basis coordinate. -/
  target : ∀ a, box.target ≤ a → a < box.target + (size + 2) → after a = before a
  /-- Agreement on the copied exponents in parameter order. -/
  exponent : ∀ a, box.exponent ≤ a → a < box.exponent + size → after a = before a

/-- Transferring a boxed input only needs agreement on the words it reads. -/
theorem Boxed.of_agree {L : Layout} {param : ι ≃ Fin h} {i j : Index ι (Fin a) H}
    {m : ι → ℕ} {before after : ℕ → ℕ} (boxed : Boxed L param i j m before)
    (same : L.Agrees h before after) : Boxed L param i j m after := by
  have keep {base len : ℕ} (hs : ∀ q, base ≤ q → q < base + len → after q = before q)
      (t : Fin len) : after (base + t.val) = before (base + t.val) :=
    hs _ (Nat.le_add_right ..) (Nat.add_lt_add_left t.isLt _)
  exact ⟨fun t => (keep same.source t).trans (boxed.source t),
    fun t => (keep same.target t).trans (boxed.target t),
    fun t => (keep same.exponent (param t)).trans (boxed.exponent t)⟩

/-- All physical words read by the boxed entry lie in the same half-open interval. -/
structure Layout.Spans (L : Layout) (size lo hi : ℕ) : Prop where
  /-- Shifted source row and its basis coordinate. -/
  source : lo ≤ L.source ∧ L.source + (size + 2) ≤ hi
  /-- Shifted target row and its basis coordinate. -/
  target : lo ≤ L.target ∧ L.target + (size + 2) ≤ hi
  /-- Dense exponent in parameter order. -/
  exponent : lo ≤ L.exponent ∧ L.exponent + size ≤ hi

/-- Increasing the upper end of the protected interval keeps all three spans inside. -/
theorem Layout.Spans.mono {L : Layout} {d lo first last : ℕ}
    (h : L.Spans d lo first) (hle : first ≤ last) :
    L.Spans d lo last :=
  ⟨⟨h.source.1, h.source.2.trans hle⟩, ⟨h.target.1, h.target.2.trans hle⟩,
    ⟨h.exponent.1, h.exponent.2.trans hle⟩⟩

/-- Agreement on the interval containing all three ranges preserves the boxed input. -/
theorem Layout.Spans.frame {lo hi : ℕ} {L : Layout} {param : ι ≃ Fin h}
    {i j : Index ι (Fin a) H} {m : ι → ℕ} {mem out : ℕ → ℕ}
    (spans : L.Spans h lo hi) (same : ∀ k, lo ≤ k → k < hi → out k = mem k)
    (boxed : Boxed L param i j m mem) : Boxed L param i j m out := by
  have keep {a len : ℕ} (bound : lo ≤ a ∧ a + len ≤ hi) (k : ℕ) (ha : a ≤ k)
      (hb : k < a + len) : out k = mem k := same _ (bound.1.trans ha) (hb.trans_le bound.2)
  exact boxed.of_agree ⟨keep spans.source, keep spans.target, keep spans.exponent⟩

/-- Frame a boxed input below a single scratch boundary. -/
theorem Boxed.of_agree_below {L : Layout} {param : ι ≃ Fin h} {i j : Index ι (Fin a) H}
    {m : ι → ℕ} {mem out : ℕ → ℕ} {top : ℕ} (hb : Boxed L param i j m mem)
    (hs : L.source + (h + 2) ≤ top) (ht : L.target + (h + 2) ≤ top)
    (he : L.exponent + h ≤ top) (same : ∀ q < top, out q = mem q) :
    Boxed L param i j m out :=
  hb.of_agree ⟨fun q _ hq => same q (hq.trans_le hs), fun q _ hq => same q (hq.trans_le ht),
    fun q _ hq => same q (hq.trans_le he)⟩

/-- The canonical binary row and exponent choices load exactly the caller words. -/
theorem Boxed.of_bits {L₀ w : ℕ} (L : Layout) (param : ι ≃ Fin h)
    (i j : Index ι (Fin a) H) (m : {m : ι → Fin (L₀ + 1) // InDegree m}) (mem : ℕ → ℕ)
    (hH : 2 * H < 2 ^ w) (ha : a ≤ 2 ^ w) (hL : L₀ < 2 ^ w)
    (hs : ∀ t : Fin (h + 2), mem (L.source + t.val) =
      (BitString.equivFin w ((indexBitsEquiv param (Equiv.refl _) w hH ha i).val t)).val)
    (ht : ∀ t : Fin (h + 2), mem (L.target + t.val) =
      (BitString.equivFin w ((indexBitsEquiv param (Equiv.refl _) w hH ha j).val t)).val)
    (hm : ∀ t, mem (L.exponent + (param t).val) =
      (BitString.equivFin w ((exponentBitsEquiv L₀ w hL m).val t)).val) :
    Boxed L param i j (fun t => (m.val t).val) mem := by
  simp only [indexBitsEquiv_apply] at hs ht
  refine ⟨hs, ht, fun t => ?_⟩
  simpa only [exponentBitsEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply] using hm t

omit [Fintype ι] [DecidableEq ι] in
/-- The original rows and exponent addresses are read-only below the new prefix. -/
theorem addresses_below (param : ι ≃ Fin h) (axes : Option ι ≃ Fin c) (L : Layout) (base : ℕ)
    (hs : L.source + (h + 2) ≤ base) (ht : L.target + (h + 2) ≤ base)
    (hm : L.exponent + h ≤ base) : (addresses param axes L).Below base := by
  constructor
  · intro z hz
    have hz' : L.source + 1 = z := Option.mem_some_iff.mp hz
    omega
  · intro z hz
    have hz' : L.target + 1 = z := Option.mem_some_iff.mp hz
    omega
  · intro l z hz
    have hz' : L.source + (axisWord param (axes.symm l)).val = z := Option.mem_some_iff.mp hz
    have := (axisWord param (axes.symm l)).isLt
    omega
  · intro l z hz
    have hz' : L.target + (axisWord param (axes.symm l)).val = z := Option.mem_some_iff.mp hz
    have := (axisWord param (axes.symm l)).isLt
    omega
  · intro l z hz
    cases he : axes.symm l with
    | none =>
      simp only [addresses, he, Option.map_none, Option.not_mem_none] at hz
    | some t =>
      have hz' : L.exponent + (param t).val = z := by simpa only [addresses, he,
        Option.map_some, Option.mem_some_iff] using hz
      have := (param t).isLt
      omega

private theorem indexWords_axis (param : ι ≃ Fin h) (i : Index ι (Fin a) H) (l : Option ι) :
    indexWords param (Equiv.refl _) i (axisWord param l) =
      (i.1.val l + (l.elim H (fun _ => 0) : ℕ)).toNat := by
  cases l with
  | none => rfl
  | some t => simp only [axisWord, indexWords, Fin.cons_succ, Equiv.symm_apply_apply,
      Option.elim_some, Nat.cast_zero, Int.add_zero]

variable {k : Type*} [Field k] [Finite k] {p b : ℕ}
  [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

/-- The concrete packed memory image is ready for the exact native graph entry template. -/
theorem boxed_ready {r : ℕ} (param : ι ≃ Fin h) (axes : Option ι ≃ Fin c)
    (L : Layout) (B : Module.Basis (Fin a) (ZMod p) k) (u S W I M base : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (i j : Index ι (Fin a) H) (m : ι → ℕ)
    (entryCode : List (ArithOp ℕ × List ℕ) × List ℕ) (x : Data r)
    (hx : Boxed L param i j m x.mem) :
    let μ := fun l : Option ι => l.elim 0 m
    let addr := TorusEntryAddresses.packed c I M (Nat.clog 2 a) base
    let axis := torusEntryAxis (k := k) (p := p) axes u S H I M i j μ
    let fixed := publicTorusEntryOfGuesses axes B u S H W I M V i j μ
      (fun _ _ _ => false) entryCode (fun _ => false)
    let f := (addresses param axes L).load x.mem
    addr.Ready axis fixed b (Nat.clog 2 p)
      (⟨x.regs, install x.mem base I M (Nat.clog 2 a) f⟩ : Data r) := by
  intro μ addr axis fixed f
  apply ready
  apply reads
  · unfold f Fields.load addresses fixed publicTorusEntryOfGuesses
    rw [show (some (L.source + (0 : Fin (h + 1)).succ.val)).elim 0 x.mem =
      indexWords param (Equiv.refl _) i (0 : Fin (h + 1)).succ from hx.source _]
    rfl
  · unfold f Fields.load addresses fixed publicTorusEntryOfGuesses
    rw [show (some (L.target + (0 : Fin (h + 1)).succ.val)).elim 0 x.mem =
      indexWords param (Equiv.refl _) j (0 : Fin (h + 1)).succ from hx.target _]
    rfl
  · intro l
    simp only [axis, torusEntryAxis, publicTorusAxisOfBits, entryCoordinateOfIndices,
      f, Fields.load, addresses, Option.elim_some, hx.source, indexWords_axis]
  · intro l
    simp only [axis, torusEntryAxis, publicTorusAxisOfBits, entryCoordinateOfIndices,
      f, Fields.load, addresses, Option.elim_some, hx.target, indexWords_axis]
  · intro l
    simp only [axis, torusEntryAxis, publicTorusAxisOfBits, entryCoordinateOfIndices,
      f, Fields.load, addresses, μ]
    cases he : axes.symm l with
    | none => rfl
    | some t => simp only [Option.elim_some, Option.map_some, hx.exponent]

/-- A fixed deterministic prefix prepares the native graph entry from the same boxed words
used by the signed column. Source words, the exterior, and the entry reservation are framed. -/
theorem boxed_exec {w : ℕ} (param : ι ≃ Fin h) (axes : Option ι ≃ Fin c)
    (L : Layout) (B : Module.Basis (Fin a) (ZMod p) k) (u S W I M base : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (i j : Index ι (Fin a) H) (m : ι → ℕ)
    (entryCode : List (ArithOp ℕ × List ℕ) × List ℕ) (x : Data 4)
    (hx : Boxed L param i j m x.mem) (hbound : x.Bounded w)
    (hs : L.source + (h + 2) ≤ base) (ht : L.target + (h + 2) ≤ base)
    (hm : L.exponent + h ≤ base) (hend : Fits w (base + span c I M (Nat.clog 2 a))) :
    let μ := fun l : Option ι => l.elim 0 m
    let addr := TorusEntryAddresses.packed c I M (Nat.clog 2 a) base
    let axis := torusEntryAxis (k := k) (p := p) axes u S H I M i j μ
    let fixed := publicTorusEntryOfGuesses axes B u S H W I M V i j μ
      (fun _ _ _ => false) entryCode (fun _ => false)
    let len := span c I M (Nat.clog 2 a)
    ∃ y, ExecWithin w (code base I M (Nat.clog 2 a) (addresses param axes L)) x y (8 * len + 1) ∧
      y.Bounded w ∧ addr.Ready axis fixed b (Nat.clog 2 p) y ∧
      ∀ z, z < base ∨ base + len ≤ z → y.mem z = x.mem z := by
  intro μ addr axis fixed len
  have hpos : 1 ≤ c := Nat.zero_lt_of_lt (axes none).isLt
  have hc := Nat.mul_le_mul_right (2 * I + M) hpos
  rw [Nat.one_mul] at hc
  have hwidth : Fits w (max (Nat.clog 2 a) (max I M)) := hend.of_le (by
    rw [max_le_iff, max_le_iff, span]
    omega)
  let f := addresses param axes L
  obtain ⟨y, hy, hb, hmem⟩ :=
    exec base I M (Nat.clog 2 a) f x (addresses_below param axes L base hs ht hm)
      hbound hwidth hend
  refine ⟨y, hy, hb, ?_, ?_⟩
  · have he : y = (⟨y.regs, install x.mem base I M (Nat.clog 2 a) (f.load x.mem)⟩ : Data 4) :=
      Data.ext rfl hmem
    rw [he]
    exact boxed_ready param axes L B u S W I M base V i j m entryCode
      ⟨y.regs, x.mem⟩ hx
  · intro z hz
    rw [hmem]
    exact install_outside _ _ hz

/-- The same packing block can run in any four-register bank. The entry evaluator's
preinitialized registers and all other registers outside that bank are preserved. -/
theorem boxed_exec_in {r w : ℕ} (bank : Fin 4 ↪ Fin r) (param : ι ≃ Fin h)
    (axes : Option ι ≃ Fin c) (L : Layout) (B : Module.Basis (Fin a) (ZMod p) k)
    (u S W I M base : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (i j : Index ι (Fin a) H) (m : ι → ℕ)
    (entryCode : List (ArithOp ℕ × List ℕ) × List ℕ) (x : Data r)
    (hx : Boxed L param i j m x.mem) (hbound : x.Bounded w)
    (hs : L.source + (h + 2) ≤ base) (ht : L.target + (h + 2) ≤ base)
    (hm : L.exponent + h ≤ base) (hend : Fits w (base + span c I M (Nat.clog 2 a))) :
    let μ := fun l : Option ι => l.elim 0 m
    let addr := TorusEntryAddresses.packed c I M (Nat.clog 2 a) base
    let axis := torusEntryAxis (k := k) (p := p) axes u S H I M i j μ
    let fixed := publicTorusEntryOfGuesses axes B u S H W I M V i j μ
      (fun _ _ _ => false) entryCode (fun _ => false)
    let len := span c I M (Nat.clog 2 a)
    let pack := (code base I M (Nat.clog 2 a) (addresses param axes L)).rename bank
    ∃ y, ExecWithin w pack x y (8 * len + 1) ∧ y.Bounded w ∧
      addr.Ready axis fixed b (Nat.clog 2 p) y ∧
      (∀ z, z < base ∨ base + len ≤ z → y.mem z = x.mem z) ∧
      ∀ t, t ∉ Set.range bank → y.regs t = x.regs t := by
  obtain ⟨y, hy, _, hr, hf⟩ :=
    boxed_exec param axes L B u S W I M base V i j m entryCode (x.comap bank)
      hx ⟨fun t => hbound.1 (bank t), hbound.2⟩ hs ht hm hend
  have he := hy.rename (x := x) bank.injective
  exact ⟨y.extend bank x, he, he.bounded hbound, hr, hf,
    fun _ ht' => Data.extend_regs_of_notMem y x ht'⟩

end Boxed

end Cslib.Circuits.Arithmetic.ParseTable.TorusEntryInput

end
