/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RawEntryFrame
public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.Resolve

/-!
# Public pins for the torus source frame

The encoding keeps fixed-width bit slots at static positions. Its framing
can therefore be precompiled from advice, with separate pins for shared
caller words and independent torus guesses.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.Encoding Turing.MultiTapeTM

/-- The variable words of an axis, in their fixed bit order. -/
structure PublicAxisLayout (σ : Type*) where
  /-- Shifted source coordinate. -/
  source : List σ
  /-- Shifted target coordinate. -/
  target : List σ
  /-- Monomial coordinate. -/
  monomial : List σ
  /-- Prime coordinates of the torus guess. -/
  point : List (List σ)

/-- Use the fixed support parameters and the supplied values of the variable pins. -/
@[expose] def PublicAxisLayout.read {σ : Type*} (layout : PublicAxisLayout σ)
    (fixed : PublicTorusAxis) (v : σ → Bool) : PublicTorusAxis :=
  { fixed with
    source := layout.source.map v
    target := layout.target.map v
    monomial := layout.monomial.map v
    point := layout.point.map (List.map v) }

/-- Axis records with their fixed parameters, and the words outside the axis records. -/
structure PublicTorusLayout (σ : Type*) where
  /-- The fixed part and variable bit locations of each axis. -/
  axes : List (PublicTorusAxis × PublicAxisLayout σ)
  /-- Source basis index. -/
  source : List σ
  /-- Target basis index. -/
  target : List σ
  /-- Comparison guess. -/
  guess : List σ

/-- Interpret the public pin layout as an input to the native raw-frame encoder. -/
@[expose] def PublicTorusLayout.read {σ : Type*} (layout : PublicTorusLayout σ)
    (fixed : PublicTorusEntry) (v : σ → Bool) : PublicTorusEntry :=
  { fixed with
    axes := layout.axes.map fun a => a.2.read a.1 v
    source := layout.source.map v
    target := layout.target.map v
    guess := layout.guess.map v }

/-- Insert the literal delimiters around a symbolic bit word. -/
@[expose] def frame {σ : Type*} (pins : List (σ ⊕ Bool)) : List (σ ⊕ Bool) :=
  pins.flatMap (fun b => [.inr true, b]) ++ [.inr false]

private theorem map_frame {σ : Type*} (v : σ → Bool) (l : List (σ ⊕ Bool)) :
    (frame l).map (Sum.elim v id) = delimit (l.map (Sum.elim v id)) := by
  simp [frame, delimit, List.map_flatMap, List.flatMap_map]

/-- The symbolic encoding of an axis. -/
@[expose] def axisPins {σ : Type*} (layout : PublicAxisLayout σ) (fixed : PublicTorusAxis) :
    List (σ ⊕ Bool) :=
  [encNat fixed.power, encNat fixed.width, encNat fixed.unitOrder, encNat fixed.offset].flatMap
      (fun w => frame (w.map Sum.inr)) ++
    [layout.source, layout.target, layout.monomial].flatMap (fun w => frame (w.map Sum.inl)) ++
    layout.point.flatMap (fun w => frame (w.map Sum.inl))

private theorem map_axisPins {σ : Type*} (layout : PublicAxisLayout σ) (fixed : PublicTorusAxis)
    (v : σ → Bool) :
    (axisPins layout fixed).map (Sum.elim v id) = encPublicTorusAxis (layout.read fixed v) := by
  simp [axisPins, map_frame, encPublicTorusAxis_apply, encPublicTorusAxisFields,
    Cslib.Encoding.encProd_apply, Cslib.Encoding.encList, PublicAxisLayout.read,
    List.map_flatMap, List.flatMap_map, List.append_assoc, Function.comp_def]

/-- The exact encoding pins, separating the literal framing from the variable bit sources. -/
@[expose] def PublicTorusLayout.pins {σ : Type*} (layout : PublicTorusLayout σ)
    (fixed : PublicTorusEntry) : List (σ ⊕ Bool) :=
  frame ((encNat fixed.modulus).map Sum.inr) ++
  frame ((encUnary fixed.digits).map Sum.inr) ++
  frame (layout.axes.flatMap fun a => frame (axisPins a.2 a.1)) ++
  frame ((encList encNat fixed.one).map Sum.inr) ++
  frame ((encList (encList encNat) fixed.sourceRows).map Sum.inr) ++
  frame ((encList (encList encNat) fixed.targetRows).map Sum.inr) ++
  frame (layout.source.map Sum.inl) ++
  frame (layout.target.map Sum.inl) ++
  frame ((Circuit.encCode (ArithOp.encoding encNat) fixed.code).map Sum.inr) ++
  layout.guess.map Sum.inl

/-- Interpreting the pins yields exactly the framed input of the native encoder. -/
theorem PublicTorusLayout.map_pins {σ : Type*} (layout : PublicTorusLayout σ)
    (fixed : PublicTorusEntry) (v : σ → Bool) :
    (layout.pins fixed).map (Sum.elim v id) = encPublicTorusEntry (layout.read fixed v) := by
  simp [PublicTorusLayout.pins, map_frame, map_axisPins, encPublicTorusEntry_apply,
    encPublicTorusEntryFields, Cslib.Encoding.encProd_apply, Cslib.Encoding.encList,
    PublicTorusLayout.read, List.map_flatMap, List.flatMap_map, List.append_assoc,
    Function.comp_def]

/-- The public array has a predetermined length shared by every assignment. -/
theorem PublicTorusLayout.length_pins {σ : Type*} (layout : PublicTorusLayout σ)
    (fixed : PublicTorusEntry) (v : σ → Bool) :
    (layout.pins fixed).length = (encPublicTorusEntry (layout.read fixed v)).length := by
  rw [← layout.map_pins fixed v, List.length_map]

/-- Compile each variable pin as a shared read or as a fresh choice. The other
pins, including all encoding markers, are fixed literals. -/
@[expose] def PublicTorusLayout.nativePins {σ : Type*} (layout : PublicTorusLayout σ)
    (fixed : PublicTorusEntry) (source : σ → Cslib.WordRAM.GuessFrame.Pin) :
    List Cslib.WordRAM.GuessFrame.Pin :=
  (layout.pins fixed).map (Sum.elim source Cslib.WordRAM.GuessFrame.Pin.literal)

open Cslib.WordRAM.GuessFrame

/-- The selected bit at a fresh choice pin. -/
def choiceAt {σ : Type*} (source : σ → Pin) (v : σ → Bool) :
    (σ ⊕ Bool) → Option (Fin 2)
  | .inr _ => none
  | .inl name =>
    match source name with
    | .choose => some ⟨(v name).toNat, (Bool.toNat_le _).trans_lt (by decide)⟩
    | _ => none

private theorem wordsOfSymbolicPins {σ : Type*} (source : σ → Pin) (v : σ → Bool)
    (mem : ℕ → ℕ) (pins : List (σ ⊕ Bool))
    (h : ∀ i, Sum.inl i ∈ pins → match source i with
      | .literal b => v i = b
      | .read a => mem a = (v i).toNat
      | .choose => True) :
    wordsOfPins (pins.map (Sum.elim source Pin.literal)) (pins.filterMap (choiceAt source v)) mem =
      pins.map (Bool.toNat ∘ Sum.elim v id) := by
  induction pins with
  | nil => rfl
  | cons pin pins ih =>
    have ht := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    cases pin with
    | inr b => simp [List.filterMap_cons, choiceAt, wordsOfPins, ht]
    | inl i =>
      have hi := h i (List.mem_cons_self ..)
      cases hs : source i with
      | literal b =>
        have hv : v i = b := by simpa [hs] using hi
        simp [choiceAt, wordsOfPins, hs, ht, hv]
      | read a =>
        have hv : mem a = (v i).toNat := by simpa [hs] using hi
        simp [choiceAt, wordsOfPins, hs, ht, hv]
      | choose => simp [choiceAt, wordsOfPins, hs, ht]

/-- The literal branch bits are taken in the order in which their pins appear. -/
def PublicTorusLayout.choices {σ : Type*} (layout : PublicTorusLayout σ)
    (fixed : PublicTorusEntry) (source : σ → Pin) (v : σ → Bool) : List (Fin 2) :=
  (layout.pins fixed).filterMap (choiceAt source v)

/-- The ordered choice word charges exactly the empty native pins. -/
theorem PublicTorusLayout.length_choices {σ : Type*} (layout : PublicTorusLayout σ)
    (fixed : PublicTorusEntry) (source : σ → Pin) (v : σ → Bool) :
    (layout.choices fixed source v).length = choiceCount (layout.nativePins fixed source) := by
  unfold PublicTorusLayout.nativePins PublicTorusLayout.choices
  induction layout.pins fixed with
  | nil => rfl
  | cons p pins ih =>
    cases p with
    | inr b =>
      simpa [List.filterMap_cons, choiceAt, choiceCount] using ih
    | inl i =>
      cases hs : source i <;> simp [choiceAt, choiceCount, hs] at ih ⊢ <;> omega

/-- Evaluating the mixed native pins at the caller's shared words and the ordered
branch choices supplies exactly the bits expected by the raw source-frame compiler. -/
theorem PublicTorusLayout.wordsOfPins_eq {σ : Type*} (layout : PublicTorusLayout σ)
    (fixed : PublicTorusEntry) (source : σ → Pin) (v : σ → Bool) (mem : ℕ → ℕ)
    (h : ∀ i, match source i with
      | .literal b => v i = b
      | .read a => mem a = (v i).toNat
      | .choose => True) :
    wordsOfPins (layout.nativePins fixed source) (layout.choices fixed source v) mem =
      (encPublicTorusEntry (layout.read fixed v)).map Bool.toNat := by
  unfold PublicTorusLayout.nativePins PublicTorusLayout.choices
  rw [wordsOfSymbolicPins source v mem _ (fun i _ => h i), ← List.map_map, layout.map_pins]

/-- The writer only needs consistency of the labels actually present in the layout. -/
theorem PublicTorusLayout.wordsOfPins_eq_of_mem {σ : Type*} (layout : PublicTorusLayout σ)
    (fixed : PublicTorusEntry) (source : σ → Pin) (v : σ → Bool) (mem : ℕ → ℕ)
    (h : ∀ i, Sum.inl i ∈ layout.pins fixed → match source i with
      | .literal b => v i = b
      | .read a => mem a = (v i).toNat
      | .choose => True) :
    wordsOfPins (layout.nativePins fixed source) (layout.choices fixed source v) mem =
      (encPublicTorusEntry (layout.read fixed v)).map Bool.toNat := by
  unfold PublicTorusLayout.nativePins PublicTorusLayout.choices
  rw [wordsOfSymbolicPins source v mem _ h, ← List.map_map, layout.map_pins]

private def choiceLabel {σ : Type*} (source : σ → Pin) : (σ ⊕ Bool) → Option σ
  | .inr _ => none
  | .inl name => if source name = .choose then some name else none

/-- The labels of the fresh choices, in the order in which the native writer reads them. -/
def PublicTorusLayout.choiceLabels {σ : Type*} (layout : PublicTorusLayout σ)
    (fixed : PublicTorusEntry) (source : σ → Pin) : List σ :=
  (layout.pins fixed).filterMap (choiceLabel source)

private def bitWord (b : Bool) : Fin 2 := ⟨b.toNat, (Bool.toNat_le b).trans_lt (by decide)⟩

private theorem bitWord_decide (b : Fin 2) : bitWord (decide (b.val = 1)) = b := by
  fin_cases b <;> rfl

private theorem PublicTorusLayout.choices_eq_map_labels {σ : Type*} (layout : PublicTorusLayout σ)
    (fixed : PublicTorusEntry) (source : σ → Pin) (v : σ → Bool) :
    layout.choices fixed source v = (layout.choiceLabels fixed source).map (bitWord ∘ v) := by
  unfold PublicTorusLayout.choices PublicTorusLayout.choiceLabels
  induction layout.pins fixed with
  | nil => rfl
  | cons p pins ih =>
    cases p with
    | inr b => exact ih
    | inl i => cases hs : source i <;> simp [choiceLabel, choiceAt, bitWord, hs, ih]

private theorem exists_assignment_of_labels {σ : Type*} (labels : List σ) (v : σ → Bool)
    (h : labels.Nodup) (bits : Fin labels.length → Fin 2) :
    ∃ a : σ → Bool, (∀ l, l ∉ labels → a l = v l) ∧
      labels.map (bitWord ∘ a) = List.ofFn bits := by
  classical
  let a (l : σ) := if hl : l ∈ labels then
    decide ((bits ⟨labels.idxOf l, List.idxOf_lt_length_of_mem hl⟩).val = 1) else v l
  refine ⟨a, fun l hl => dite_eq_right hl, ?_⟩
  apply List.ext_getElem
  · simp only [List.length_map, List.length_ofFn]
  · intro j hj _
    have hjLabel : j < labels.length := by simpa only [List.length_map] using hj
    rw [List.getElem_map, List.getElem_ofFn, Function.comp_apply]
    have hm : labels[j] ∈ labels := List.getElem_mem hjLabel
    unfold a
    rw [dite_eq_left hm, bitWord_decide]
    apply congrArg bits
    apply Fin.ext
    exact h.idxOf_getElem j hjLabel

/-- If each fresh choice label occurs once, every ordered binary word extends the caller's
assignment on shared reads and literals. -/
theorem PublicTorusLayout.exists_choice_assignment {σ : Type*} (layout : PublicTorusLayout σ)
    (fixed : PublicTorusEntry) (source : σ → Pin) (v : σ → Bool)
    (h : (layout.choiceLabels fixed source).Nodup)
    (bits : Fin (choiceCount (layout.nativePins fixed source)) → Fin 2) :
    ∃ a : σ → Bool, (∀ label, source label ≠ .choose → a label = v label) ∧
      layout.choices fixed source a = List.ofFn bits := by
  classical
  let labels := layout.choiceLabels fixed source
  have hLen : labels.length = choiceCount (layout.nativePins fixed source) := by
    have hv := layout.length_choices fixed source v
    rwa [layout.choices_eq_map_labels, List.length_map] at hv
  have hLabel (l : σ) (hl : l ∈ labels) : source l = .choose := by
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hl
    cases p with
    | inr b => simp [choiceLabel] at hp
    | inl s =>
      by_cases hs : source s = .choose
      · simp only [choiceLabel, hs, ↓reduceIte, Option.some.injEq] at hp
        exact hp ▸ hs
      · simp [choiceLabel, hs] at hp
  obtain ⟨a, ha, hw⟩ := exists_assignment_of_labels labels v h (bits ∘ Fin.cast hLen)
  refine ⟨a, fun l hl => ha l (fun hm => hl (hLabel l hm)), ?_⟩
  rw [layout.choices_eq_map_labels, hw]
  exact (List.ofFn_congr hLen.symm bits).symm

/-- Location of a fresh torus digit or a final comparison digit in the public entry. -/
abbrev TorusDrawBit (c b k : ℕ) := (Fin c × Fin b × Fin k) ⊕ Fin k

/-- Physical addresses of the shared little-endian entry words in the caller's prefix. -/
structure TorusEntryAddresses (c I M A : ℕ) where
  /-- Source basis index. -/
  sourceBasis : Fin A → ℕ
  /-- Target basis index. -/
  targetBasis : Fin A → ℕ
  /-- Shifted source exponent for each axis. -/
  source : Fin c → Fin I → ℕ
  /-- Shifted target exponent for each axis. -/
  target : Fin c → Fin I → ℕ
  /-- Monomial exponent for each axis. -/
  monomial : Fin c → Fin M → ℕ

/-- Shared labels are memory reads. Each torus or comparison label gets its own binary draw. -/
@[expose] def torusReadOrDraw {c b k : ℕ} : ℕ ⊕ TorusDrawBit c b k → Pin :=
  Sum.elim Pin.read (fun _ => .choose)

/-- Arrange shared exponent and basis-index words beside independently guessed torus digits
and a comparison word, using the same axis order as the entry evaluator. -/
@[expose] def TorusEntryAddresses.layout {c I M A : ℕ} (addr : TorusEntryAddresses c I M A)
    (axis : Fin c → PublicTorusAxis) (b k : ℕ) : PublicTorusLayout (ℕ ⊕ TorusDrawBit c b k) where
  axes := List.ofFn fun l => (axis l, {
    source := List.ofFn (Sum.inl ∘ addr.source l)
    target := List.ofFn (Sum.inl ∘ addr.target l)
    monomial := List.ofFn (Sum.inl ∘ addr.monomial l)
    point := List.ofFn fun d => List.ofFn fun z => .inr (.inl (l, d, z)) })
  source := List.ofFn (Sum.inl ∘ addr.sourceBasis)
  target := List.ofFn (Sum.inl ∘ addr.targetBasis)
  guess := List.ofFn fun z => .inr (.inr z)

private theorem filter_choices_frame {σ : Type*} (source : σ → Pin) (xs : List (σ ⊕ Bool)) :
    (frame xs).filterMap (choiceLabel source) = xs.filterMap (choiceLabel source) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [frame] at ih ⊢
    cases choiceLabel source x <;> simp [choiceLabel, ih, List.filterMap_cons]

private theorem filterMap_ofFn_none {α β : Type*} {n : ℕ} (f : Fin n → α)
    (g : α → Option β) (h : ∀ j, g (f j) = none) : (List.ofFn f).filterMap g = [] :=
  List.filterMap_eq_nil_iff.mpr fun _ hj => let ⟨j, hj⟩ := List.mem_ofFn.mp hj; hj ▸ h j

private theorem filterMap_ofFn_some {α β : Type*} {n : ℕ} (f : Fin n → α)
    (g : α → Option β) (v : Fin n → β) (h : ∀ j, g (f j) = some (v j)) :
    (List.ofFn f).filterMap g = List.ofFn v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.filterMap_cons, h]
    exact congrArg (v 0 :: ·) (ih (fun j => f j.succ) (fun j => v j.succ) (fun j => h j.succ))

/-- The native draw order is lexicographic in axis, prime coordinate and digit, followed
by the digits of the comparison word. -/
theorem TorusEntryAddresses.choiceLabels_layout {c I M A : ℕ}
    (addr : TorusEntryAddresses c I M A) (axis : Fin c → PublicTorusAxis)
    (fixed : PublicTorusEntry) (b k : ℕ) :
    ((addr.layout axis b k).choiceLabels fixed torusReadOrDraw) =
      (List.ofFn (fun l : Fin c => (List.ofFn (fun d : Fin b =>
        List.ofFn fun z : Fin k => Sum.inr (Sum.inl (l, d, z)))).flatten)).flatten ++
      List.ofFn (fun z : Fin k => Sum.inr (Sum.inr z)) := by
  have hLit : ∀ x : Bool, choiceLabel (torusReadOrDraw (c := c) (b := b) (k := k)) (.inr x) =
      none := fun _ => rfl
  have hRead (x : ℕ) : choiceLabel (torusReadOrDraw (c := c) (b := b) (k := k))
      (.inl (.inl x)) = none := rfl
  have hDraw : ∀ x : TorusDrawBit c b k,
      choiceLabel torusReadOrDraw (.inl (.inr x)) = some (.inr x) := by
    simp [choiceLabel, torusReadOrDraw]
  simp [PublicTorusLayout.choiceLabels, PublicTorusLayout.pins, TorusEntryAddresses.layout,
    axisPins, filter_choices_frame, List.flatMap_def, List.map_ofFn,
    List.filterMap_map, Function.comp_def, filterMap_ofFn_none _ _ (fun _ => hRead _),
    filterMap_ofFn_some _ _ _ (fun _ => hDraw _), hLit]

/-- The lexicographic draw order, with all comparison digits following the torus digits. -/
def torusDrawOrder (c b k : ℕ) : Fin (c * (b * k) + k) ≃ TorusDrawBit c b k :=
  (finSumFinEquiv (m := c * (b * k)) (n := k)).symm.trans
    (Equiv.sumCongr (finProdFinEquiv.symm.trans
      (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)) (Equiv.refl _))

private theorem flatten_ofFn_prod {α : Type*} {c d : ℕ} (x : Fin c × Fin d → α) :
    (List.ofFn fun i : Fin c => List.ofFn fun j : Fin d => x (i, j)).flatten =
      List.ofFn (x ∘ finProdFinEquiv.symm) := by
  rw [List.ofFn_mul (x ∘ finProdFinEquiv.symm)]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have h : (⟨i.val * d + j.val, by
      calc
        i.val * d + j.val < (i.val + 1) * d := by rw [Nat.succ_mul]; omega
        _ ≤ c * d := Nat.mul_le_mul_right d i.isLt⟩ : Fin (c * d)) = finProdFinEquiv (i, j) := by
    apply Fin.ext
    simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
  simp only [Function.comp_apply, h, Equiv.symm_apply_apply]

/-- Each geometric guess bit appears at the unique position given by the finite draw order. -/
theorem TorusEntryAddresses.choiceLabels_eq_order {c I M A : ℕ}
    (addr : TorusEntryAddresses c I M A) (axis : Fin c → PublicTorusAxis)
    (fixed : PublicTorusEntry) (b k : ℕ) :
    (addr.layout axis b k).choiceLabels fixed torusReadOrDraw =
      List.ofFn (fun j => .inr (torusDrawOrder c b k j)) := by
  rw [addr.choiceLabels_layout]
  have h (l : Fin c) := flatten_ofFn_prod (fun x : Fin b × Fin k =>
    (Sum.inr (Sum.inl (l, x)) : ℕ ⊕ TorusDrawBit c b k))
  simp only [Function.comp_def] at h
  simp_rw [h]
  rw [flatten_ofFn_prod (fun x : Fin c × Fin (b * k) =>
    (Sum.inr (Sum.inl (x.1, finProdFinEquiv.symm x.2)) : ℕ ⊕ TorusDrawBit c b k)),
    List.ofFn_add]
  apply congrArg₂ (· ++ ·)
  · apply congrArg List.ofFn
    funext i
    change _ = Sum.inr (torusDrawOrder c b k (Fin.castAdd k i))
    simp [torusDrawOrder, Equiv.sumCongr_apply, Function.comp_def]
  · apply congrArg List.ofFn
    funext i
    simp [torusDrawOrder, Equiv.sumCongr_apply]

/-- The guess clock uses one public bit for each torus digit and comparison digit. -/
theorem TorusEntryAddresses.choiceCount_layout {c I M A : ℕ}
    (addr : TorusEntryAddresses c I M A) (axis : Fin c → PublicTorusAxis)
    (fixed : PublicTorusEntry) (b k : ℕ) :
    choiceCount ((addr.layout axis b k).nativePins fixed torusReadOrDraw) = c * (b * k) + k := by
  have h := (addr.layout axis b k).length_choices fixed torusReadOrDraw (fun _ => false)
  rw [PublicTorusLayout.choices_eq_map_labels, addr.choiceLabels_eq_order,
    List.length_map, List.length_ofFn] at h
  exact h.symm

/-- Reading back the native guess word uses the same order at all entries. -/
theorem TorusEntryAddresses.choices_layout {c I M A : ℕ}
    (addr : TorusEntryAddresses c I M A) (axis : Fin c → PublicTorusAxis)
    (fixed : PublicTorusEntry) (b k : ℕ) (v : ℕ ⊕ TorusDrawBit c b k → Bool)
    (bits : Fin (c * (b * k) + k) → Fin 2)
    (hv : ∀ j, v (.inr (torusDrawOrder c b k j)) = decide ((bits j).val = 1)) :
    (addr.layout axis b k).choices fixed torusReadOrDraw v = List.ofFn bits := by
  rw [PublicTorusLayout.choices_eq_map_labels, addr.choiceLabels_eq_order, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply, hv, bitWord_decide]

/-- Allocate contiguous caller words for the two basis indices, then one block per axis
with the shifted source, shifted target, and monomial coordinates in that order. -/
@[expose] def TorusEntryAddresses.packed (c I M A base : ℕ) : TorusEntryAddresses c I M A where
  sourceBasis j := base + j.val
  targetBasis j := base + A + j.val
  source l j := base + 2 * A + l.val * (2 * I + M) + j.val
  target l j := base + 2 * A + l.val * (2 * I + M) + I + j.val
  monomial l j := base + 2 * A + l.val * (2 * I + M) + 2 * I + j.val

private theorem inl_mem_frame {σ : Type*} (label : σ) (xs : List (σ ⊕ Bool)) :
    Sum.inl label ∈ frame xs ↔ Sum.inl label ∈ xs := by
  simp [frame, List.mem_flatMap]

/-- All reads of the packed native entry occur in one caller interval with the explicit
length `2 * A + c * (2 * I + M)`. Placing the entry reservation immediately afterwards
makes the reader's shared inputs disjoint from all writable scratch. -/
theorem TorusEntryAddresses.packed_read_bounds {c I M A b k : ℕ} (base address : ℕ)
    (axis : Fin c → PublicTorusAxis) (fixed : PublicTorusEntry)
    (h : Pin.read address ∈
      ((TorusEntryAddresses.packed c I M A base).layout axis b k).nativePins
        fixed torusReadOrDraw) :
    base ≤ address ∧ address < base + 2 * A + c * (2 * I + M) := by
  unfold PublicTorusLayout.nativePins at h
  obtain ⟨p, hp, hp'⟩ := List.mem_map.mp h
  have hlabel : p = .inl (.inl address) := by
    cases p with
    | inr b => cases hp'
    | inl t =>
      cases t with
      | inl a => simpa [torusReadOrDraw] using hp'
      | inr d => cases hp'
  subst p
  clear h hp'
  simp only [TorusEntryAddresses.layout, PublicTorusLayout.pins, inl_mem_frame,
    List.mem_append, List.mem_flatMap, List.mem_map, List.mem_ofFn,
    Sum.inl.injEq, reduceCtorEq, and_false, exists_false,
    false_or, or_false] at hp
  rcases hp with ((hAxis | hSrc) | hDst) | hGuess
  · obtain ⟨pair, ⟨l, rfl⟩, hAxis⟩ := hAxis
    simp only [axisPins, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil, inl_mem_frame, List.mem_ofFn, reduceCtorEq, and_false, exists_false,
      false_or, or_false] at hAxis
    have hblock : l.val * (2 * I + M) + (2 * I + M) ≤ c * (2 * I + M) := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (2 * I + M) l.isLt
    rcases hAxis with ⟨xs, hxs, q, hq, hEq⟩ | ⟨_, ⟨d, rfl⟩, q, hq, hEq⟩
    · have hread : Sum.inl address ∈ xs := (Sum.inl.inj hEq) ▸ hq
      rcases hxs with rfl | rfl | rfl
      all_goals
        obtain ⟨j, hj⟩ := List.mem_ofFn.mp hread
        simp only [Function.comp_apply, Sum.inl.injEq, packed] at hj
        have hLt := j.isLt
        omega
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
      cases Sum.inl.inj hEq
  · obtain ⟨_, ⟨d, rfl⟩, he⟩ := hSrc
    have hadd : base + d.val = address := Sum.inl.inj he
    have hLt := d.isLt
    omega
  · obtain ⟨_, ⟨d, rfl⟩, he⟩ := hDst
    have hadd : base + A + d.val = address := Sum.inl.inj he
    have hLt := d.isLt
    omega
  · obtain ⟨_, ⟨d, rfl⟩, he⟩ := hGuess
    cases he

end Cslib.Circuits.Arithmetic.ParseTable

end
