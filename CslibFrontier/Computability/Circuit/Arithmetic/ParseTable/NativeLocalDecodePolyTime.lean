/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalDecodeSteps

/-!
# The local decoder runs in polynomial time

The generic local decoder `Recipe.decodeRecipe` is computed by a multi-tape Turing machine in
time polynomial in its encoded head, layout bits and halo bits, and its recipe is polynomially
long in the encoded head alone.

The postfix recipe program is a fold over a stack of recipes, so the time bound rests on a
bound for every reachable stack. Sizes do not blow up, even for adversarial programs:

* the substitutions of a composition map each source to one source, so source lists keep their
  lengths, and every source index stays below the total hidden width of the stack;
* each recipe on the stack is consumed by at most one composition, so the total hidden width
  and the total number of selector maps of the stack never exceed what the leaves pushed;
* the field and old output lists of a recipe are routed copies, at most as many as the route
  lists, and copies of fields keep their lengths.

`Recipe.LocalRecipe.Small S` records these bounds by one number `S`, the encoded length of the
program. A small recipe is at most `376 * (S + 1) ^ 4` long, and every reachable stack at most
`753 * (S + 1) ^ 5` (`Recipe.StackInv`).

## Main definitions

* `Recipe.Src.idx`, `Recipe.SrcsSmall`, `Recipe.SelectorMap.Small`, `Recipe.LocalRecipe.Small`:
  size bounds of sources, selector maps and recipes.
* `Recipe.StackInv`: the invariant of the stack after a prefix of a postfix program.

## Main results

* `Recipe.length_eLocalRecipe_le`: a small recipe is polynomially long.
* `Recipe.LocalRecipe.Small.compose`: composition keeps recipes small.
* `Recipe.computableInPolyTime_evalOps`, `Recipe.evalOps_small`: a postfix recipe program.
* `Recipe.computableInPolyTime_decodeRecipe`: **the decoder is polynomial-time**.
* `Recipe.length_eLocalRecipe_decodeRecipe_le`: its recipe is polynomially long in the head.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Lists -/

section Lists

/-- An entry of a list read with a default is a member or the default. -/
theorem getD_mem_or {α : Type} (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : l[i]? with _ | a
  · exact Or.inr rfl
  · exact Or.inl (List.mem_of_getElem? h)

/-- A framed list of entries at most `b` long. -/
theorem length_encList_le_mul {α : Type} (enc : α ↪ List Bool) (l : List α) {b : ℕ}
    (h : ∀ a ∈ l, (enc a).length ≤ b) : (encList enc l).length ≤ l.length * (2 * b + 1) := by
  rw [Cslib.Encoding.length_encList]
  have := List.sum_le_length_nsmul (l.map fun a => (enc a).length) b (by simpa using h)
  simp only [List.length_map, smul_eq_mul] at this
  nlinarith

/-- A framed list of at most `S` entries, each at most `c * (S + 1) ^ k` long. -/
theorem length_encList_le_pow {α : Type} (enc : α ↪ List Bool) {l : List α} {S c k : ℕ}
    (hl : l.length ≤ S) (h : ∀ a ∈ l, (enc a).length ≤ c * (S + 1) ^ k) :
    (encList enc l).length ≤ (2 * c + 1) * (S + 1) ^ (k + 1) := by
  have h1 := length_encList_le_mul enc l h
  have h2 : S + 1 ≤ (S + 1) ^ (k + 1) := Nat.le_self_pow (by omega) _
  calc (encList enc l).length ≤ l.length * (2 * (c * (S + 1) ^ k) + 1) := h1
    _ ≤ (S + 1) * (2 * (c * (S + 1) ^ k) + 1) := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * c * (S + 1) ^ (k + 1) + (S + 1) := by ring
    _ ≤ (2 * c + 1) * (S + 1) ^ (k + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left h2 _

/-- The sum of a function over the lower recipes at the first `n` owners is at most its sum over
the list, when it vanishes on the empty recipe. -/
theorem sum_range_lowerAt_le (f : LocalRecipe → ℕ) (hf : f .empty = 0) :
    ∀ (Ra : List LocalRecipe) (n : ℕ),
      ((List.range n).map fun l => f (LocalRecipe.lowerAt Ra l)).sum ≤ (Ra.map f).sum
  | [], n => by simp [LocalRecipe.lowerAt, hf]
  | R :: Ra, 0 => by simp
  | R :: Ra, n + 1 => by
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.sum_cons, Function.comp_def,
      LocalRecipe.lowerAt, List.getD_cons_zero, List.getD_cons_succ]
    exact Nat.add_le_add_left (sum_range_lowerAt_le f hf Ra n) _

/-- A function vanishing on the empty recipe sums over a stack as its head plus its tail. -/
theorem sum_map_headD_tail (f : LocalRecipe → ℕ) (hf : f .empty = 0) (st : List LocalRecipe) :
    f (st.headD .empty) + (st.tail.map f).sum = (st.map f).sum := by
  cases st <;> simp [hf]

end Lists

/-! ### Small recipes -/

/-- The index of a source: its bit index, `0` for a constant. -/
def Src.idx : Src → ℕ
  | .hid i => i
  | .recv i => i
  | .const _ => 0

theorem length_eSrc_le (s : Src) : (eSrc s).length ≤ s.idx + 3 := by
  cases s <;> simp [eSrc_apply, eSrc_toSum, Src.idx]

/-- A list of at most `S` sources, each of index at most `S`. -/
def SrcsSmall (S : ℕ) (l : List Src) : Prop :=
  l.length ≤ S ∧ ∀ s ∈ l, s.idx ≤ S

theorem SrcsSmall.mono {S T : ℕ} {l : List Src} (h : SrcsSmall S l) (hST : S ≤ T) :
    SrcsSmall T l :=
  ⟨h.1.trans hST, fun s hs => (h.2 s hs).trans hST⟩

theorem SrcsSmall.nil (S : ℕ) : SrcsSmall S [] :=
  ⟨by simp, by simp⟩

theorem SrcsSmall.map {S : ℕ} {l : List Src} {f : Src → Src} (hl : l.length ≤ S)
    (hf : ∀ s ∈ l, (f s).idx ≤ S) : SrcsSmall S (l.map f) :=
  ⟨by simpa using hl, by simpa using hf⟩

/-- An entry of a list of small source lists, read with the empty default, is small. -/
theorem SrcsSmall.getD {S : ℕ} {ls : List (List Src)} (h : ∀ l ∈ ls, SrcsSmall S l) (i : ℕ) :
    SrcsSmall S (ls.getD i []) := by
  rcases getD_mem_or ls i [] with hm | hm
  · exact h _ hm
  · rw [hm]
    exact SrcsSmall.nil S

/-- A small list of sources is at most `7 * (S + 1) ^ 2` long. -/
theorem length_encList_eSrc_le {S : ℕ} {l : List Src} (h : SrcsSmall S l) :
    (encList eSrc l).length ≤ 7 * (S + 1) ^ 2 :=
  length_encList_le_pow eSrc (c := 3) (k := 1) h.1 fun s hs => by
    have := length_eSrc_le s
    have := h.2 s hs
    rw [pow_one]
    omega

/-- At most `S` small lists of sources are at most `15 * (S + 1) ^ 3` long. -/
theorem length_encList_srcs_le {S : ℕ} {ls : List (List Src)} (hl : ls.length ≤ S)
    (h : ∀ l ∈ ls, SrcsSmall S l) : (encList (encList eSrc) ls).length ≤ 15 * (S + 1) ^ 3 :=
  length_encList_le_pow (encList eSrc) (c := 7) (k := 2) hl fun l hl =>
    length_encList_eSrc_le (h l hl)

/-- A selector map whose numbers, tables and source lists are bounded by `S`. -/
structure SelectorMap.Small (S : ℕ) (d : SelectorMap) : Prop where
  copies : d.copies ≤ S
  headerBits : d.headerBits ≤ S
  selectors : d.selectors ≤ S
  anchor : d.anchor ≤ S
  widths : (encList (encList encUnary) d.widths).length ≤ S
  checks : (encList (encProd (encList encUnary) encUnary) d.checks).length ≤ S
  table : (encList (encList encUnary) d.table).length ≤ S
  supplyLength : d.supply.length ≤ S
  demandLength : d.demand.length ≤ S
  supply : ∀ l ∈ d.supply, SrcsSmall S l
  demand : ∀ l ∈ d.demand, SrcsSmall S l

/-- A small selector map is at most `81 * (S + 1) ^ 3` long. -/
theorem length_eSelectorMap_le {S : ℕ} {d : SelectorMap} (h : d.Small S) :
    (eSelectorMap d).length ≤ 81 * (S + 1) ^ 3 := by
  have h1 := length_encList_srcs_le h.supplyLength h.supply
  have h2 := length_encList_srcs_le h.demandLength h.demand
  have h3 : S + 1 ≤ (S + 1) ^ 3 := Nat.le_self_pow (by omega) _
  have := h.copies
  have := h.headerBits
  have := h.selectors
  have := h.anchor
  have := h.widths
  have := h.checks
  have := h.table
  simp only [eSelectorMap_apply, length_encProd, encUnary_apply, List.length_replicate]
  omega

/-- A recipe whose hidden width, list lengths, sources and maps are bounded by `S`. -/
structure LocalRecipe.Small (S : ℕ) (R : LocalRecipe) : Prop where
  hidden : R.hidden ≤ S
  fieldsLength : R.fields.length ≤ S
  oldOutLength : R.oldOut.length ≤ S
  mapsLength : R.maps.length ≤ S
  fields : ∀ l ∈ R.fields, SrcsSmall S l
  oldOut : ∀ l ∈ R.oldOut, SrcsSmall S l
  maps : ∀ d ∈ R.maps, d.Small S

/-- **A small recipe is at most `376 * (S + 1) ^ 4` long.** -/
theorem length_eLocalRecipe_le {S : ℕ} {R : LocalRecipe} (h : R.Small S) :
    (eLocalRecipe R).length ≤ 376 * (S + 1) ^ 4 := by
  have hf := length_encList_srcs_le h.fieldsLength h.fields
  have ho := length_encList_srcs_le h.oldOutLength h.oldOut
  have hm : (encList eSelectorMap R.maps).length ≤ 163 * (S + 1) ^ 4 :=
    length_encList_le_pow eSelectorMap (c := 81) (k := 3) h.mapsLength
      fun d hd => length_eSelectorMap_le (h.maps d hd)
  have h3 : (S + 1) ^ 3 ≤ (S + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : S + 1 ≤ (S + 1) ^ 4 := Nat.le_self_pow (by omega) _
  have := h.hidden
  simp only [eLocalRecipe_apply, LocalRecipe.tuple, length_encProd, encUnary_apply,
    List.length_replicate]
  omega

namespace SelectorMap.Small

variable {S T : ℕ} {d : SelectorMap}

theorem mono (h : d.Small S) (hST : S ≤ T) : d.Small T where
  copies := h.copies.trans hST
  headerBits := h.headerBits.trans hST
  selectors := h.selectors.trans hST
  anchor := h.anchor.trans hST
  widths := h.widths.trans hST
  checks := h.checks.trans hST
  table := h.table.trans hST
  supplyLength := h.supplyLength.trans hST
  demandLength := h.demandLength.trans hST
  supply l hl := (h.supply l hl).mono hST
  demand l hl := (h.demand l hl).mono hST

/-- Substituting sources keeps a map small, when the substituted sources are small. -/
theorem subst (h : d.Small S) {f : Src → Src}
    (hsup : ∀ l ∈ d.supply, ∀ s ∈ l, (f s).idx ≤ S)
    (hdem : ∀ l ∈ d.demand, ∀ s ∈ l, (f s).idx ≤ S) : (d.subst f).Small S where
  copies := h.copies
  headerBits := h.headerBits
  selectors := h.selectors
  anchor := h.anchor
  widths := h.widths
  checks := h.checks
  table := h.table
  supplyLength := by simpa [SelectorMap.subst] using h.supplyLength
  demandLength := by simpa [SelectorMap.subst] using h.demandLength
  supply l hl := by
    simp only [SelectorMap.subst, List.mem_map] at hl
    obtain ⟨l', hl', rfl⟩ := hl
    exact SrcsSmall.map (h.supply l' hl').1 (hsup l' hl')
  demand l hl := by
    simp only [SelectorMap.subst, List.mem_map] at hl
    obtain ⟨l', hl', rfl⟩ := hl
    exact SrcsSmall.map (h.demand l' hl').1 (hdem l' hl')

end SelectorMap.Small

namespace LocalRecipe

theorem Small.mono {S T : ℕ} {R : LocalRecipe} (h : R.Small S) (hST : S ≤ T) : R.Small T where
  hidden := h.hidden.trans hST
  fieldsLength := h.fieldsLength.trans hST
  oldOutLength := h.oldOutLength.trans hST
  mapsLength := h.mapsLength.trans hST
  fields l hl := (h.fields l hl).mono hST
  oldOut l hl := (h.oldOut l hl).mono hST
  maps d hd := (h.maps d hd).mono hST

theorem small_empty (S : ℕ) : empty.Small S where
  hidden := Nat.zero_le _
  fieldsLength := Nat.zero_le _
  oldOutLength := Nat.zero_le _
  mapsLength := Nat.zero_le _
  fields _ h := by simp [empty] at h
  oldOut _ h := by simp [empty] at h
  maps _ h := by simp [empty] at h

/-- The lower recipe at any owner of small recipes is small. -/
theorem small_lowerAt {S : ℕ} {Ra : List LocalRecipe} (h : ∀ R ∈ Ra, R.Small S) (i : ℕ) :
    (lowerAt Ra i).Small S := by
  rcases getD_mem_or Ra i empty with hm | hm
  · exact h _ hm
  · rw [lowerAt, hm]
    exact small_empty S

/-- A rekeyed small recipe is small, for a route of at most `S` fields. -/
theorem Small.rekey {S : ℕ} {R : LocalRecipe} (h : R.Small S) {route : List (Option ℕ)}
    (hroute : route.length ≤ S) : (R.rekey route).Small S where
  hidden := h.hidden
  fieldsLength := by simpa using hroute
  oldOutLength := h.oldOutLength
  mapsLength := h.mapsLength
  fields l hl := by
    simp only [LocalRecipe.rekey, List.mem_map] at hl
    obtain ⟨o, -, rfl⟩ := hl
    cases o with
    | none => exact SrcsSmall.nil S
    | some p => exact SrcsSmall.getD h.fields p
  oldOut := h.oldOut
  maps := h.maps

/-- An identity recipe with at most `S` fields and width is small, for positive `S`. -/
theorem small_identity {S fields width : ℕ} (hf : fields ≤ S) (hw : width ≤ S) (hS : 1 ≤ S) :
    (identity fields width).Small S where
  hidden := Nat.zero_le _
  fieldsLength := by simpa using hf
  oldOutLength := by simpa using hS
  mapsLength := Nat.zero_le _
  fields l hl := by
    rw [identity, List.mem_replicate] at hl
    rw [hl.2]
    exact SrcsSmall.nil S
  oldOut l hl := by
    simp only [identity, List.mem_singleton] at hl
    subst hl
    refine ⟨by simpa using hw, fun s hs => ?_⟩
    simp only [List.mem_map, List.mem_range] at hs
    obtain ⟨i, hi, rfl⟩ := hs
    simp only [Src.idx]
    omega
  maps _ h := by simp [identity] at h

/-! #### Composition -/

variable {S : ℕ} {Rb : LocalRecipe} {Ra : List LocalRecipe}

theorem lowerOffset_succ (Rb : LocalRecipe) (Ra : List LocalRecipe) (i : ℕ) :
    lowerOffset Rb Ra (i + 1) = lowerOffset Rb Ra i + (lowerAt Ra i).hidden := by
  simp only [lowerOffset, List.range_succ, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem lowerOffset_le (Rb : LocalRecipe) (Ra : List LocalRecipe) (n : ℕ) :
    lowerOffset Rb Ra n ≤ Rb.hidden + (Ra.map (·.hidden)).sum :=
  Nat.add_le_add_left (sum_range_lowerAt_le (·.hidden) rfl Ra n) _

theorem idx_upperSubst_le (Rb : LocalRecipe) (s : Src) : (Rb.upperSubst s).idx ≤ s.idx := by
  cases s with
  | hid i =>
    by_cases hi : i < Rb.hidden
    · simp [upperSubst, Src.subst, hi, Src.idx]
    · simp [upperSubst, Src.subst, hi, Src.idx]
  | recv i => simp [upperSubst, Src.subst, Src.idx]
  | const b => simp [upperSubst, Src.subst, Src.idx]

/-- Every lower source has a small index in the composite. -/
theorem idx_lowerSubst_le (hb : Rb.Small S) (hh : Rb.hidden + (Ra.map (·.hidden)).sum ≤ S)
    (i : ℕ) (s : Src) : (lowerSubst Rb Ra i s).idx ≤ S := by
  cases s with
  | hid j =>
    simp only [lowerSubst, Src.subst]
    split_ifs with hj
    · have := lowerOffset_le Rb Ra (i + 1)
      rw [lowerOffset_succ] at this
      simp only [Src.idx]
      omega
    · simp [Src.idx]
  | recv j =>
    simp only [lowerSubst, Src.subst]
    refine (idx_upperSubst_le Rb _).trans ?_
    rcases getD_mem_or (Rb.oldOut.getD i []) j (.const false) with hm | hm
    · exact (SrcsSmall.getD hb.oldOut i).2 _ hm
    · rw [hm]
      exact Nat.zero_le _
  | const b => simp [lowerSubst, Src.subst, Src.idx]

/-- **Composition keeps recipes small**, when the hidden widths and the maps of the upper and
lower recipes add up to at most `S` and the route lists have at most `S` entries. -/
theorem Small.compose (hb : Rb.Small S) (ha : ∀ R ∈ Ra, R.Small S)
    (hh : Rb.hidden + (Ra.map (·.hidden)).sum ≤ S)
    (hm : Rb.maps.length + (Ra.map (·.maps.length)).sum ≤ S) {route : Route}
    (hf : route.fields.length ≤ S) (ho : route.old.length ≤ S) :
    (Rb.compose Ra route).Small S where
  hidden := (lowerOffset_le Rb Ra _).trans hh
  fieldsLength := by simpa [LocalRecipe.compose] using hf
  oldOutLength := by simpa [LocalRecipe.compose] using ho
  mapsLength := by
    have := sum_range_lowerAt_le (·.maps.length) rfl Ra Rb.oldOut.length
    simp only [LocalRecipe.compose, List.length_append, List.length_map, List.length_flatMap]
    omega
  fields l hl := by
    simp only [LocalRecipe.compose, List.mem_map] at hl
    obtain ⟨r, -, rfl⟩ := hl
    rcases r with p | ⟨i, q⟩
    · have hp := SrcsSmall.getD hb.fields p
      exact SrcsSmall.map hp.1 fun s hs => (idx_upperSubst_le Rb s).trans (hp.2 s hs)
    · exact SrcsSmall.map (SrcsSmall.getD (small_lowerAt ha i).fields q).1
        fun s _ => idx_lowerSubst_le hb hh i s
  oldOut l hl := by
    simp only [LocalRecipe.compose, List.mem_map] at hl
    obtain ⟨r, -, rfl⟩ := hl
    exact SrcsSmall.map (SrcsSmall.getD (small_lowerAt ha r.1).oldOut r.2).1
      fun s _ => idx_lowerSubst_le hb hh r.1 s
  maps d hd := by
    simp only [LocalRecipe.compose, List.mem_append, List.mem_map, List.mem_flatMap] at hd
    rcases hd with ⟨d', hd', rfl⟩ | ⟨i, -, d', hd', rfl⟩
    · have h' := hb.maps d' hd'
      exact h'.subst (fun l hl s hs => (idx_upperSubst_le Rb s).trans ((h'.supply l hl).2 s hs))
        (fun l hl s hs => (idx_upperSubst_le Rb s).trans ((h'.demand l hl).2 s hs))
    · exact ((small_lowerAt ha i).maps d' hd').subst (fun _ _ s _ => idx_lowerSubst_le hb hh i s)
        (fun _ _ s _ => idx_lowerSubst_le hb hh i s)

theorem compose_hidden_le (Rb : LocalRecipe) (Ra : List LocalRecipe) (route : Route) :
    (Rb.compose Ra route).hidden ≤ Rb.hidden + (Ra.map (·.hidden)).sum :=
  lowerOffset_le Rb Ra _

theorem compose_maps_le (Rb : LocalRecipe) (Ra : List LocalRecipe) (route : Route) :
    (Rb.compose Ra route).maps.length ≤ Rb.maps.length + (Ra.map (·.maps.length)).sum := by
  have := sum_range_lowerAt_le (·.maps.length) rfl Ra Rb.oldOut.length
  simp only [LocalRecipe.compose, List.length_append, List.length_map, List.length_flatMap]
  omega

end LocalRecipe

/-! ### Small leaves -/

section Leaves

theorem length_resolve_le (fields : List (List Piece)) (p : Piece) :
    (p.resolve fields).length ≤ (ePiece p).length := by
  cases p <;> simp [Piece.resolve, Piece.direct, ePiece_apply, ePiece_toSum] <;> omega

theorem idx_le_of_mem_direct {p : Piece} {s : Src} (h : s ∈ p.direct) :
    s.idx ≤ (ePiece p).length := by
  rcases p with ⟨off, w⟩ | ⟨off, w⟩ | w | ⟨ks, off, w⟩
  · simp only [Piece.direct, List.mem_map, List.mem_range] at h
    obtain ⟨i, hi, rfl⟩ := h
    simp [Src.idx, ePiece_apply, ePiece_toSum]
    omega
  · simp only [Piece.direct, List.mem_map, List.mem_range] at h
    obtain ⟨i, hi, rfl⟩ := h
    simp [Src.idx, ePiece_apply, ePiece_toSum]
    omega
  · simp only [Piece.direct, List.mem_replicate] at h
    rw [h.2]
    exact Nat.zero_le _
  · simp [Piece.direct] at h

theorem length_fieldSrc_le (fields : List (List Piece)) (pieces : List Piece) :
    (fieldSrc fields pieces).length ≤ (encList ePiece pieces).length := by
  unfold fieldSrc
  rw [List.length_flatMap]
  exact (List.sum_le_sum fun p _ => length_resolve_le fields p).trans
    (sum_length_le_length_encList ePiece pieces)

/-- The sources of field pieces have small indices, when the pieces and the pieces of the direct
fields are short. -/
theorem idx_le_of_mem_fieldSrc {fields : List (List Piece)} {pieces : List Piece} {B : ℕ}
    (hp : ∀ p ∈ pieces, (ePiece p).length ≤ B)
    (hf : ∀ f ∈ fields, ∀ p ∈ f, (ePiece p).length ≤ B) {s : Src}
    (hs : s ∈ fieldSrc fields pieces) : s.idx ≤ B := by
  simp only [fieldSrc, List.mem_flatMap] at hs
  obtain ⟨p, hp', hs⟩ := hs
  rcases p with ⟨off, w⟩ | ⟨off, w⟩ | w | ⟨ks, off, w⟩
  · exact (idx_le_of_mem_direct hs).trans (hp _ hp')
  · exact (idx_le_of_mem_direct hs).trans (hp _ hp')
  · exact (idx_le_of_mem_direct hs).trans (hp _ hp')
  · simp only [Piece.resolve] at hs
    have hs := List.mem_of_mem_drop (List.mem_of_mem_take hs)
    simp only [List.mem_flatMap, baseField] at hs
    obtain ⟨k, -, p', hp'', hs⟩ := hs
    rcases getD_mem_or fields k [] with hk | hk
    · exact (idx_le_of_mem_direct hs).trans (hf _ hk p' hp'')
    · rw [hk] at hp''
      simp at hp''

/-- The pieces of an entry of field pieces read with the empty default. -/
theorem length_getD_le (fields : List (List Piece)) (k : ℕ) :
    (encList ePiece (fields.getD k [])).length ≤ (eFieldPieces fields).length := by
  rcases getD_mem_or fields k [] with hk | hk
  · exact length_le_encList_of_mem _ hk
  · rw [hk]
    simp

/-- The sources of field pieces are small, when the pieces and the direct fields are short. -/
theorem srcsSmall_fieldSrc {fields : List (List Piece)} {pieces : List Piece} {P : ℕ}
    (hlen : (encList ePiece pieces).length ≤ P)
    (hF : (eFieldPieces fields).length ≤ P) :
    SrcsSmall P (fieldSrc fields pieces) :=
  ⟨(length_fieldSrc_le _ _).trans hlen, fun _ hs => idx_le_of_mem_fieldSrc
    (fun _ hp => (length_le_encList_of_mem _ hp).trans hlen)
    (fun _ hf _ hp => ((length_le_encList_of_mem _ hp).trans
      (length_le_encList_of_mem _ hf)).trans hF) hs⟩

private theorem unary_le {n P : ℕ} (h : (encUnary n).length ≤ P) : n ≤ P := by
  simpa only [encUnary_apply, List.length_replicate] using h

private theorem small_supply {fields : List (List Piece)} {P : ℕ}
    (hF : (eFieldPieces fields).length ≤ P) (supply : List ℕ) :
    ∀ l ∈ supply.map (fun k => fieldSrc fields (fields.getD k [])), SrcsSmall P l := by
  intro l hl
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl
  exact srcsSmall_fieldSrc ((length_getD_le fields k).trans hF) hF

/-- The selector map of a map specification is small. -/
theorem MapSpec.small_toSelectorMap {fields : List (List Piece)} {d : MapSpec} {P : ℕ}
    (hd : (eMapSpec d).length ≤ P) (hF : (eFieldPieces fields).length ≤ P) :
    (d.toSelectorMap fields).Small P where
  copies := unary_le ((eMapSpec_copies_length_le d).trans hd)
  headerBits := unary_le ((eMapSpec_headerBits_length_le d).trans hd)
  selectors := unary_le ((eMapSpec_selectors_length_le d).trans hd)
  anchor := unary_le ((eMapSpec_anchor_length_le d).trans hd)
  widths := (eMapSpec_widths_length_le d).trans hd
  checks := (eMapSpec_checks_length_le d).trans hd
  table := (eMapSpec_table_length_le d).trans hd
  supplyLength := by
    simp only [MapSpec.toSelectorMap, List.length_map]
    exact ((length_le_length_encList encUnary d.supply).trans
      (eMapSpec_supply_length_le d)).trans hd
  demandLength := by
    simp only [MapSpec.toSelectorMap, List.length_map, List.length_range]
    exact unary_le ((eMapSpec_copies_length_le d).trans hd)
  supply := small_supply hF d.supply
  demand l hl := by
    simp only [MapSpec.toSelectorMap, List.mem_map, List.mem_range] at hl
    obtain ⟨i, -, rfl⟩ := hl
    have hsrc := srcsSmall_fieldSrc (pieces := fields.getD d.demand [])
      ((length_getD_le fields _).trans hF) hF
    exact ⟨(List.length_take_le ..).trans (unary_le ((eMapSpec_chunk_length_le d).trans hd)),
      fun s hs => hsrc.2 s (List.mem_of_mem_drop (List.mem_of_mem_take hs))⟩

/-- The selector map of a map specification with output pieces is small. -/
theorem CopyMapSpec.small_toSelectorMap {fields : List (List Piece)} {d : CopyMapSpec} {P : ℕ}
    (hd : (eCopyMapSpec d).length ≤ P) (hF : (eFieldPieces fields).length ≤ P) :
    (d.toSelectorMap fields).Small P where
  copies := unary_le ((eCopyMapSpec_copies_length_le d).trans hd)
  headerBits := unary_le ((eCopyMapSpec_headerBits_length_le d).trans hd)
  selectors := unary_le ((eCopyMapSpec_selectors_length_le d).trans hd)
  anchor := unary_le ((eCopyMapSpec_anchor_length_le d).trans hd)
  widths := (eCopyMapSpec_widths_length_le d).trans hd
  checks := (eCopyMapSpec_checks_length_le d).trans hd
  table := (eCopyMapSpec_table_length_le d).trans hd
  supplyLength := by
    simp only [CopyMapSpec.toSelectorMap, List.length_map]
    exact ((length_le_length_encList encUnary d.supply).trans
      (eCopyMapSpec_supply_length_le d)).trans hd
  demandLength := by
    simp only [CopyMapSpec.toSelectorMap, List.length_map]
    exact ((length_le_length_encList (encList ePiece) d.demand).trans
      (eCopyMapSpec_demand_length_le d)).trans hd
  supply := small_supply hF d.supply
  demand l hl := by
    simp only [CopyMapSpec.toSelectorMap, List.mem_map] at hl
    obtain ⟨pieces, hp, rfl⟩ := hl
    exact srcsSmall_fieldSrc (((length_le_encList_of_mem _ hp).trans
      (eCopyMapSpec_demand_length_le d)).trans hd) hF

/-- Both kinds of stage resolve their fields and outputs identically.
Only the encoding and interpretation of each selector map depend on the stage. -/
private theorem small_stage {α : Type} (enc : α ↪ List Bool)
    (hidden : ℕ) (fields oldOut : List (List Piece)) (maps : List α)
    (resolve : α → SelectorMap)
    (hresolve : ∀ {P} d, (enc d).length ≤ P → (eFieldPieces fields).length ≤ P →
      (resolve d).Small P) :
    let bits := encProd encUnary (encProd eFieldPieces (encProd (encList enc) eFieldPieces))
      (hidden, fields, maps, oldOut)
    LocalRecipe.Small bits.length
      { hidden, fields := fields.map (fieldSrc fields), maps := maps.map resolve,
        oldOut := oldOut.map (fieldSrc fields) } := by
  intro bits
  have parts : hidden ≤ bits.length ∧ (eFieldPieces fields).length ≤ bits.length ∧
      (encList enc maps).length ≤ bits.length ∧ (eFieldPieces oldOut).length ≤ bits.length := by
    simp only [bits, length_encProd, encUnary_apply, List.length_replicate]
    omega
  obtain ⟨hH, hF, hM, hO⟩ := parts
  refine ⟨hH, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_map]
    exact (length_le_length_encList (encList ePiece) fields).trans hF
  · rw [List.length_map]
    exact (length_le_length_encList (encList ePiece) oldOut).trans hO
  · rw [List.length_map]
    exact (length_le_length_encList enc maps).trans hM
  · intro l hl
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hl
    exact srcsSmall_fieldSrc ((length_le_encList_of_mem _ hf).trans hF) hF
  · intro l hl
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hl
    exact srcsSmall_fieldSrc ((length_le_encList_of_mem _ hf).trans hO) hF
  · intro d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    exact hresolve d' ((length_le_encList_of_mem _ hd').trans hM) hF

/-- **The recipe of stage data is small**, at the length of its encoding. -/
theorem StageData.small_recipe (D : StageData) : D.recipe.Small (eStageData D).length :=
  small_stage eMapSpec D.hidden D.fields D.oldOut D.maps (MapSpec.toSelectorMap D.fields)
    (fun _ => MapSpec.small_toSelectorMap)

/-- **The recipe of copy stage data is small**, at the length of its encoding. -/
theorem CopyStageData.small_recipe (D : CopyStageData) :
    D.recipe.Small (eCopyStageData D).length :=
  small_stage eCopyMapSpec D.hidden D.fields D.oldOut D.maps (CopyMapSpec.toSelectorMap D.fields)
    (fun _ => CopyMapSpec.small_toSelectorMap)

end Leaves

/-! ### The stack invariant -/

section Stack

/-- The total encoded length of the operations of a postfix program. -/
def opsWeight (ops : List TOp) : ℕ :=
  (ops.map fun o => (eTOp o).length).sum

theorem opsWeight_append_singleton (c : List TOp) (o : TOp) :
    opsWeight (c ++ [o]) = opsWeight c + (eTOp o).length := by
  simp [opsWeight]

theorem opsWeight_le_of_prefix {c ops : List TOp} (h : c <+: ops) :
    opsWeight c ≤ (encList eTOp ops).length :=
  ((h.sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _).trans
    (sum_length_le_length_encList eTOp ops)

/-- The invariant of the stack after the prefix `consumed` of a postfix program: it has at most
one recipe per operation, its hidden widths and its numbers of maps add up to at most the
encoded length of the prefix, and each of its recipes is small for `S`. -/
structure StackInv (S : ℕ) (consumed : List TOp) (stack : List LocalRecipe) : Prop where
  length : stack.length ≤ consumed.length
  hidden : (stack.map (·.hidden)).sum ≤ opsWeight consumed
  maps : (stack.map (·.maps.length)).sum ≤ opsWeight consumed
  small : ∀ R ∈ stack, R.Small S

theorem StackInv.nil (S : ℕ) : StackInv S [] [] :=
  ⟨le_rfl, by simp [opsWeight], by simp [opsWeight], by simp⟩

theorem small_headD {S : ℕ} {st : List LocalRecipe} (h : ∀ R ∈ st, R.Small S) :
    (st.headD .empty).Small S := by
  cases st with
  | nil => exact LocalRecipe.small_empty S
  | cons R st => exact h R List.mem_cons_self

/-- Pushing a recipe that is small for the length of the operation. -/
theorem StackInv.push {S : ℕ} {c : List TOp} {st : List LocalRecipe} (h : StackInv S c st)
    {o : TOp} {L : LocalRecipe} (hL : L.Small (eTOp o).length) (hS : (eTOp o).length ≤ S) :
    StackInv S (c ++ [o]) (L :: st) where
  length := by simpa using h.length
  hidden := by
    have := hL.hidden
    have := h.hidden
    simp only [List.map_cons, List.sum_cons, opsWeight_append_singleton]
    omega
  maps := by
    have := hL.mapsLength
    have := h.maps
    simp only [List.map_cons, List.sum_cons, opsWeight_append_singleton]
    omega
  small R hR := by
    rcases List.mem_cons.1 hR with rfl | hR
    · exact hL.mono hS
    · exact h.small R hR

theorem small_shrinkLeaf (regs keys : List ℕ) (alts : List (List ℕ × StageData)) :
    (((alts.lookup (keyOfRegs regs keys)).map StageData.recipe).getD .empty).Small
      (eTOp (.shrink keys alts)).length := by
  rcases hl : alts.lookup (keyOfRegs regs keys) with _ | D
  · exact LocalRecipe.small_empty _
  · refine (StageData.small_recipe D).mono
      ((length_le_of_lookup (encList encNat) eStageData hl).trans ?_)
    simp [eTOp_apply, eTOp_toSum]
    omega

theorem small_refreshLeaf (regs keys : List ℕ) (alts : List (List ℕ × CopyStageData)) :
    (((alts.lookup (keyOfRegs regs keys)).map CopyStageData.recipe).getD .empty).Small
      (eTOp (.refresh keys alts)).length := by
  rcases hl : alts.lookup (keyOfRegs regs keys) with _ | D
  · exact LocalRecipe.small_empty _
  · refine (CopyStageData.small_recipe D).mono
      ((length_le_of_lookup (encList encNat) eCopyStageData hl).trans ?_)
    simp [eTOp_apply, eTOp_toSum]
    omega

theorem small_identityLeaf (regs keys : List ℕ) (fields : ℕ) (alts : List (List ℕ × ℕ)) :
    (LocalRecipe.identity fields ((alts.lookup (keyOfRegs regs keys)).getD 0)).Small
      (eTOp (.identity fields keys alts)).length := by
  have hlen : fields + (encList (encProd (encList encNat) encUnary) alts).length + 1 ≤
      (eTOp (.identity fields keys alts)).length := by
    simp [eTOp_apply, eTOp_toSum]
    omega
  refine LocalRecipe.small_identity (by omega) ?_ (by omega)
  rcases hl : alts.lookup (keyOfRegs regs keys) with _ | w
  · exact Nat.zero_le _
  · have := length_le_of_lookup (encList encNat) encUnary hl
    simp only [encUnary_apply, List.length_replicate] at this
    simp only [Option.getD_some]
    omega

/-- Splitting a stack at an append: its head, the reversed lower recipes and the rest. -/
theorem sum_split_append (f : LocalRecipe → ℕ) (hf : f .empty = 0) (st : List LocalRecipe)
    (lower : ℕ) : f (st.headD .empty) + (((st.tail.take lower).reverse).map f).sum +
      ((st.tail.drop lower).map f).sum = (st.map f).sum := by
  rw [← sum_map_headD_tail f hf st, List.map_reverse, List.sum_reverse, Nat.add_assoc,
    ← List.sum_append, ← List.map_append, List.take_append_drop]

/-- **One step keeps the stack invariant**, for an operation and a prefix of encoded length at
most `S`. -/
theorem StackInv.step {S : ℕ} {c : List TOp} {st : List LocalRecipe} (h : StackInv S c st)
    (regs : List ℕ) (o : TOp) (hS : (eTOp o).length ≤ S) (hc : opsWeight c ≤ S) :
    StackInv S (c ++ [o]) (o.step regs st) := by
  have hhead := small_headD h.small
  have hle : opsWeight c ≤ opsWeight (c ++ [o]) := by
    rw [opsWeight_append_singleton]
    omega
  cases o with
  | shrink keys alts => exact h.push (small_shrinkLeaf regs keys alts) hS
  | refresh keys alts => exact h.push (small_refreshLeaf regs keys alts) hS
  | identity fields keys alts => exact h.push (small_identityLeaf regs keys fields alts) hS
  | rekey route =>
    have hroute : route.length ≤ S := by
      refine le_trans ?_ hS
      simp [eTOp_apply, eTOp_toSum]
      omega
    have hsh := sum_map_headD_tail (·.hidden) rfl st
    have hsm := sum_map_headD_tail (·.maps.length) rfl st
    have := h.hidden
    have := h.maps
    have := h.length
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [TOp.step, List.length_cons, List.length_tail, List.length_append]
      omega
    · simp only [TOp.step, List.map_cons, List.sum_cons, LocalRecipe.rekey]
      omega
    · simp only [TOp.step, List.map_cons, List.sum_cons, LocalRecipe.rekey]
      omega
    · intro R hR
      simp only [TOp.step, List.mem_cons] at hR
      rcases hR with rfl | hR
      · exact hhead.rekey hroute
      · exact h.small R (List.mem_of_mem_tail hR)
  | append lower route =>
    have hroute : route.fields.length + route.old.length ≤ S := by
      refine le_trans ?_ hS
      simp [eTOp_apply, eTOp_toSum, eRoute_apply]
      omega
    have hsh := sum_split_append (·.hidden) rfl st lower
    have hsm := sum_split_append (·.maps.length) rfl st lower
    have hch := LocalRecipe.compose_hidden_le (st.headD .empty) (st.tail.take lower).reverse
      route
    have hcm := LocalRecipe.compose_maps_le (st.headD .empty) (st.tail.take lower).reverse
      route
    have := h.hidden
    have := h.maps
    have := h.length
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [TOp.step, List.length_cons, List.length_drop, List.length_tail,
        List.length_append]
      omega
    · simp only [TOp.step, List.map_cons, List.sum_cons]
      omega
    · simp only [TOp.step, List.map_cons, List.sum_cons]
      omega
    · intro R hR
      simp only [TOp.step, List.mem_cons] at hR
      rcases hR with rfl | hR
      · refine hhead.compose (fun R hR => h.small R ?_) (by omega) (by omega) (by omega)
          (by omega)
        exact List.mem_of_mem_tail (List.mem_of_mem_take (List.mem_reverse.1 hR))
      · exact h.small R (List.mem_of_mem_tail (List.mem_of_mem_drop hR))

/-- A stack satisfying the invariant for a prefix of a program is at most
`753 * (S + 1) ^ 5` long, for `S` the encoded length of the program. -/
theorem StackInv.length_le {c ops : List TOp} {st : List LocalRecipe}
    (h : StackInv (encList eTOp ops).length c st) (hc : c <+: ops) :
    (eStack st).length ≤ 753 * ((encList eTOp ops).length + 1) ^ 5 :=
  length_encList_le_pow eLocalRecipe (c := 376) (k := 4)
    (h.length.trans (hc.length_le.trans (length_le_length_encList eTOp ops)))
    fun R hR => length_eLocalRecipe_le (h.small R hR)

end Stack

/-! ### The decoder -/

/-- The run of a postfix recipe program is polynomial-time, and every reachable stack satisfies
the invariant. -/
theorem evalOps_fold_spec :
    ComputableInPolyTime (fun p : List ℕ × List TOp => p.2.foldl (TOp.step p.1) [])
      (encProd (encList encNat) (encList eTOp)) eStack ∧
    ∀ p : List ℕ × List TOp,
      StackInv (encList eTOp p.2).length p.2 (p.2.foldl (TOp.step p.1) []) := by
  refine foldlWith_spec (par := fun p : List ℕ × List TOp => p.1) (list := fun p => p.2)
    (init := fun _ => []) (step := TOp.step) (fst _ _) (snd _ _) (const [])
    computableInPolyTime_step
    (fun p c st => StackInv (encList eTOp p.2).length c st) (fun _ => StackInv.nil _) ?_
    (size := fun p => 753 * ((encList eTOp p.2).length + 1) ^ 5) ?_ ?_
  · intro p c st o hpre h
    have hc := opsWeight_le_of_prefix hpre
    rw [opsWeight_append_singleton] at hc
    exact h.step p.1 o (by omega) (by omega)
  · refine ((PolyBounded.const 753).mul ((PolyBounded.self.add (.const 1)).pow 5)).mono
      fun p => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right ?_ 1) 5)
    exact length_le_encProd_right _ _ p
  · intro p c st hpre h
    exact h.length_le hpre

/-- **A postfix recipe program is polynomial-time**, on binary registers and the program. -/
theorem computableInPolyTime_evalOps :
    ComputableInPolyTime (fun p : List ℕ × List TOp => evalOps p.1 p.2)
      (encProd (encList encNat) (encList eTOp)) eLocalRecipe := by
  unfold evalOps
  exact listHeadDWithInput evalOps_fold_spec.1 (const _)

/-- The recipe of a postfix program is small for the encoded length of the program. -/
theorem evalOps_small (regs : List ℕ) (ops : List TOp) :
    (evalOps regs ops).Small (encList eTOp ops).length :=
  small_headD (evalOps_fold_spec.2 (regs, ops)).small

/-- **The local decoder is polynomial-time**: on a head, layout bits and halo bits, it computes
the recipe in time polynomial in the encoded head and the bits. The entry is read at the binary
value of the layout bits. -/
theorem computableInPolyTime_decodeRecipe :
    ComputableInPolyTime
      (fun p : List (List Reg × List TOp) × List Bool × List Bool => decodeRecipe p.1 p.2.1 p.2.2)
      (encProd eHead (encProd encBits encBits)) eLocalRecipe := by
  unfold decodeRecipe
  have hentry : ComputableInPolyTime
      (fun p : List (List Reg × List TOp) × List Bool × List Bool =>
        p.1.getD (BitString.lsbValue p.2.1) ([], []))
      (encProd eHead (encProd encBits encBits)) (encProd (encList eReg) (encList eTOp)) :=
    listGetD_binary ([], []) (fst _ _) (lsbValue_polyTime (snd _ _).fst')
  exact computableInPolyTime_evalOps.comp
    ((computableInPolyTime_runRegs.comp ((snd _ _).snd'.prod hentry.fst')).prod hentry.snd')

/-- The recipe of the decoder is small for the encoded length of the head. -/
theorem decodeRecipe_small (head : List (List Reg × List TOp)) (lam halo : List Bool) :
    (decodeRecipe head lam halo).Small (eHead head).length := by
  refine (evalOps_small _ _).mono ?_
  rcases getD_mem_or head (BitString.lsbValue lam) ([], []) with hm | hm
  · exact (length_le_encProd_right _ _ _).trans (length_le_encList_of_mem _ hm)
  · rw [hm]
    simp

/-- **The recipe of the decoder is polynomially long in the encoded head**, whatever the layout
and halo bits. -/
theorem length_eLocalRecipe_decodeRecipe_le (head : List (List Reg × List TOp))
    (lam halo : List Bool) :
    (eLocalRecipe (decodeRecipe head lam halo)).length ≤ 376 * ((eHead head).length + 1) ^ 4 :=
  length_eLocalRecipe_le (decodeRecipe_small head lam halo)

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
