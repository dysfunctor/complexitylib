/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipe
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshPortTemplate
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# Selector maps of local recipes decode the actual selector maps

The list interpreter `SelectorMap.admit`/`SelectorMap.labels` mirrors the dependent decoders of
the shrinking grid maps (`ShrinkGrid.partyEntryLabels`, through `localEntry`) and of the refresh
port maps (`RefreshTable.portParameterLabelsAt`, through `readPortSelectors`). Both decoders read
`u` selectors from an anchor header, check that all incident headers agree, reject unused
selector codes, check the announced payload widths, and cut one base slice per copy and incident
field. The list interpreter does the same on physical words, with the base widths, the width
checks, the padded output chunks and the scalar numbers given as tables.

A table key is one copy's base slices followed by its output chunk, so its length is bounded by
the base widths of the fixed table, not by the payload widths.

## Main definitions

* `Recipe.SelectorMap.Encodes`: a selector map admits exactly when a typed selection succeeds,
  and then lists the numbers of the selected parameters.
* `Recipe.Represents.ofMaps`: a `Represents` structure from encoded maps.

## Main results

* `Recipe.SelectorMap.encodes_partyEntryLabels`: the bridge for a six-party grid map.
* `Recipe.SelectorMap.encodes_portParameterLabelsAt`,
  `Recipe.SelectorMap.encodes_portTemplateSelect`: the bridge for a refresh port map.
* `Recipe.LocalRecipe.admit_iff_of_encodes`, `Recipe.LocalRecipe.count_labels_of_encodes`: the
  admission and the label histogram of a recipe whose maps are encoded.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Cslib Circuits.Frontier.SixPartyLayout

section Lists

private theorem ofFn_drop_take {α : Type} {n : ℕ} (x : Fin n → α) (o w : ℕ) (h : o + w ≤ n) :
    ((List.ofFn x).drop o).take w = List.ofFn fun j : Fin w => x ⟨o + j, by omega⟩ := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro i _ _
    simp [List.getElem_take, List.getElem_drop]

private theorem map_range_eq_ofFn {α : Type} (f : ℕ → α) (n : ℕ) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem <;> simp

private theorem sum_take_ofFn {u : ℕ} (f : Fin u → ℕ) :
    ∀ (t : ℕ) (ht : t ≤ u), ((List.ofFn f).take t).sum = ∑ j : Fin t, f (Fin.castLE ht j)
  | 0, _ => by simp
  | t + 1, ht => by
    rw [List.take_add_one, List.sum_append, sum_take_ofFn f t (by omega), Fin.sum_univ_castSucc]
    simp only [List.length_ofFn, show t < u by omega, getElem?_pos, List.getElem_ofFn,
      Option.toList_some, List.sum_cons, List.sum_nil, add_zero, Fin.castLE_castSucc,
      Nat.add_left_cancel_iff]
    rfl

/-- The physical header bits of a selector field, in copy order. -/
private def headerWord {u s p : ℕ} (y : SelectorField u s p) : Fin (u * s) → Bool :=
  fun k => y.header (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

private theorem ofFn_equivBits {u s p : ℕ} (y : SelectorField u s p) :
    List.ofFn (SelectorField.equivBits u s p y) = List.ofFn (headerWord y) ++ List.ofFn y.bits := by
  rw [List.ofFn_add]
  congr 1
  · congr 1
    funext k
    change (finSumFinEquiv.symm (Fin.castAdd p k)).elim _ _ = _
    simp [headerWord]
  · congr 1
    funext k
    simp [SelectorField.equivBits]

private theorem header_slice {u s p : ℕ} (y : SelectorField u s p) (i : Fin u) :
    ((List.ofFn (headerWord y)).drop (i * s)).take s = List.ofFn (y.header i) := by
  have hi : i.val * s + s ≤ u * s := by
    have := Nat.mul_le_mul_right s (Nat.succ_le_of_lt i.isLt)
    simpa [Nat.succ_mul] using this
  rw [ofFn_drop_take _ _ _ hi]
  congr 1
  funext j
  have hp : finProdFinEquiv.symm ⟨i.val * s + j.val, by omega⟩ = (i, j) := by
    rw [Equiv.symm_apply_eq]
    ext
    simp [finProdFinEquiv_apply_val]
    ring
  simp only [headerWord, hp]

private theorem ofFn_headerWord_iff {u s p q : ℕ} (y : SelectorField u s p)
    (y' : SelectorField u s q) :
    List.ofFn (headerWord y) = List.ofFn (headerWord y') ↔ y.header = y'.header := by
  constructor
  · intro h
    have h' := List.ofFn_injective h
    funext i j
    simpa [headerWord] using congrFun h' (finProdFinEquiv (i, j))
  · intro h
    unfold headerWord
    rw [h]

private theorem ofFn_sliceAtWidth {u b : ℕ} (width : Fin u → ℕ) (h : ∑ i, width i = b)
    (x : BitString b) (i : Fin u) :
    List.ofFn (sliceAtWidth width h x i) =
      ((List.ofFn x).drop (∑ j : Fin i, width (Fin.castLE i.isLt.le j))).take (width i) := by
  subst h
  have hle : (∑ j : Fin i, width (Fin.castLE i.isLt.le j)) + width i ≤ ∑ j, width j := by
    have hs : (∑ j : Fin (i + 1), width (Fin.castLE i.isLt j)) ≤ ∑ j, width j := by
      have hm : (∑ j : Fin (i + 1), width (Fin.castLE i.isLt j)) =
          ∑ j ∈ Finset.univ.map (Fin.castLEEmb i.isLt), width j := by
        rw [Finset.sum_map]
        rfl
      rw [hm]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hl : Fin.castLE i.isLt (Fin.last i) = i := Fin.ext rfl
    rw [Fin.sum_univ_castSucc, hl] at hs
    simpa using hs
  rw [ofFn_drop_take _ _ _ hle]
  congr 1
  funext j
  simp only [sliceAtWidth, Equiv.cast_refl, Equiv.refl_trans, sliceFields, Equiv.coe_fn_mk]
  congr 1
  ext
  simp

end Lists

namespace SelectorMap

/-- The selector map `d` decodes the typed selection `sel` on `env`: it admits exactly when
`sel` succeeds, and then its labels are the numbers of the selected parameters in copy order. -/
def Encodes (d : SelectorMap) {P : Type} {u : ℕ} (sel : Option (Fin u → P)) (number : P → ℕ)
    (env : Env) : Prop :=
  (d.admit env = true ↔ sel.isSome) ∧ ∀ l, sel = some l → d.labels env = List.ofFn (number ∘ l)

section Generic

variable {E : Type} {I : E → Prop} {N u s : ℕ}

open Classical in
/-- The typed decoder shared by the shrinking and the refresh maps: agreeing headers, admitted
selectors, announced payload widths, then one parameter per copy from its payload slices. -/
private noncomputable def decodeFields (width : Fin N → E → ℕ) (payload : E → ℕ)
    (anchor : Subtype I) (x : (e : Subtype I) → SelectorField u s (payload e.val))
    {Out Par : Type} (output : Fin u → Out)
    (mk : (sel : Fin N) → ((e : Subtype I) → BitString (width sel e.val)) → Out → Par) :
    Option (Fin u → Par) :=
  if ∀ e, (x e).header = (x anchor).header then
    (decodeSelectors N (x anchor).header).bind fun seq =>
      if h : payloadWidth width seq = payload then
        some fun i => mk (seq i) (fun e => sliceAtWidth (fun j => width (seq j) e.val)
          (congrFun h e.val) (x e).bits i) (output i)
      else none
  else none

private theorem encodes_decodeFields (d : SelectorMap) (env : Env) {m : ℕ}
    (inc : Fin m ≃ Subtype I) (anchor : Subtype I) (width : Fin N → E → ℕ) (payload : E → ℕ)
    (x : (e : Subtype I) → SelectorField u s (payload e.val)) {Out Par : Type}
    (outBits : Out → List Bool) (output : Fin u → Out)
    (mk : (sel : Fin N) → ((e : Subtype I) → BitString (width sel e.val)) → Out → Par)
    (number : Par → ℕ)
    (hcopies : d.copies = u) (hheader : d.headerBits = s) (hselectors : d.selectors = N)
    (hsupply : d.supplyBits env =
      List.ofFn fun k => List.ofFn (SelectorField.equivBits u s _ (x (inc k))))
    (hanchor : d.anchor = inc.symm anchor)
    (hwidths : ∀ (k : Fin m) (sel : Fin N), (d.widths.getD k []).getD sel 0 = width sel (inc k).val)
    (hchecks : ∀ c, c ∈ d.checks ↔ ∃ e, c = (List.ofFn fun sel => width sel e, payload e))
    (hdemand : ∀ i : Fin u, Src.readAll env (d.demand.getD i []) = outBits (output i))
    (htable : ∀ (sel : Fin N) src o, (d.table.getD sel []).getD (BitString.lsbValue
      ((List.ofFn fun k => List.ofFn (src (inc k))).flatten ++ outBits o)) 0 =
        number (mk sel src o)) :
    d.Encodes (decodeFields width payload anchor x output mk) number env := by
  have hword (k : Fin m) : (d.supplyBits env).getD k [] =
      List.ofFn (headerWord (x (inc k))) ++ List.ofFn (x (inc k)).bits := by
    rw [hsupply, ← ofFn_equivBits]
    simp
  have hhead (k : Fin m) : ((d.supplyBits env).getD k []).take (u * s) =
      List.ofFn (headerWord (x (inc k))) := by
    rw [hword]
    exact List.take_left' (by simp)
  have hlen : d.supply.length = m := by
    simpa [supplyBits] using congrArg List.length hsupply
  have hanchorHeader : d.anchorHeader env = List.ofFn (headerWord (x anchor)) := by
    unfold anchorHeader headerLength
    rw [hcopies, hheader, hanchor, hhead, Equiv.apply_symm_apply]
  have hnums : d.selectorNumbers env =
      List.ofFn fun i => (BitString.equivFin s ((x anchor).header i)).val := by
    unfold selectorNumbers
    rw [hanchorHeader, hcopies, hheader, map_range_eq_ofFn]
    congr 1
    funext i
    rw [header_slice, BitString.lsbValue_ofFn]
  have hagree : ((d.supplyBits env).all fun bits =>
      bits.take d.headerLength == d.anchorHeader env) = true ↔
        ∀ e, (x e).header = (x anchor).header := by
    rw [List.all_eq_true, hsupply, List.forall_mem_ofFn_iff, hanchorHeader,
      ← inc.forall_congr_right]
    refine forall_congr' fun k => ?_
    have hk := hhead k
    rw [hsupply] at hk
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte,
      Option.getD_some] at hk
    unfold headerLength
    rw [hcopies, hheader, hk, beq_iff_eq, ofFn_headerWord_iff]
  have hrange : ((d.selectorNumbers env).all (· < d.selectors)) = true ↔
      ∀ i, (BitString.equivFin s ((x anchor).header i)).val < N := by
    rw [List.all_eq_true, hnums, List.forall_mem_ofFn_iff, hselectors]
    simp
  unfold Encodes
  by_cases hA : ∀ e, (x e).header = (x anchor).header
  · by_cases hR : ∀ i, (BitString.equivFin s ((x anchor).header i)).val < N
    · let seq : Fin u → Fin N := fun i => ⟨_, hR i⟩
      have hdec : decodeSelectors N (x anchor).header = some seq := by
        unfold decodeSelectors
        rw [dite_eq_left hR]
      have hrow (e : E) :
          (d.selectorNumbers env).map ((List.ofFn fun sel => width sel e).getD · 0) =
            List.ofFn fun i => width (seq i) e := by
        rw [hnums, List.map_ofFn]
        congr 1
        funext i
        simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hR i, seq]
      have hcheck : (d.checks.all fun c =>
          ((d.selectorNumbers env).map (c.1.getD · 0)).sum == c.2) = true ↔
            payloadWidth width seq = payload := by
        rw [List.all_eq_true]
        constructor
        · intro h
          funext e
          have he := h _ ((hchecks _).2 ⟨e, rfl⟩)
          rw [beq_iff_eq, hrow, List.sum_ofFn] at he
          exact he
        · intro h c hc
          obtain ⟨e, rfl⟩ := (hchecks c).1 hc
          rw [beq_iff_eq, hrow, List.sum_ofFn]
          exact congrFun h e
      have hadmit : d.admit env = true ↔ payloadWidth width seq = payload := by
        unfold admit
        rw [Bool.and_eq_true, Bool.and_eq_true, hagree, hrange, hcheck]
        exact ⟨fun h => h.2, fun h => ⟨⟨hA, hR⟩, h⟩⟩
      by_cases hW : payloadWidth width seq = payload
      · let src (i : Fin u) (e : Subtype I) : BitString (width (seq i) e.val) :=
          sliceAtWidth (fun j => width (seq j) e.val) (congrFun hW e.val) (x e).bits i
        have hD : decodeFields width payload anchor x output mk =
            some fun i => mk (seq i) (src i) (output i) := by
          unfold decodeFields
          rw [ite_eq_left hA, hdec, Option.bind_some, dite_eq_left hW]
        rw [hD]
        refine ⟨by simpa using hadmit.2 hW, ?_⟩
        rintro l ⟨⟩
        have hsel (i : Fin u) : (d.selectorNumbers env).getD i 0 = seq i := by
          rw [hnums]
          simp [List.getD_eq_getElem?_getD, seq]
        have hslice (k : Fin m) (i : Fin u) : d.slice env k i = List.ofFn (src i (inc k)) := by
          have hoff : (((d.selectorNumbers env).take i).map ((d.widths.getD k []).getD · 0)).sum =
              ∑ j : Fin i, width (seq (Fin.castLE i.isLt.le j)) (inc k).val := by
            have hfun : ((fun n => (d.widths.getD k []).getD n 0) ∘
                fun i => (BitString.equivFin s ((x anchor).header i)).val) =
                  fun j => width (seq j) (inc k).val :=
              funext fun j => hwidths k (seq j)
            rw [List.map_take, hnums, List.map_ofFn, hfun]
            exact sum_take_ofFn _ i i.isLt.le
          unfold slice headerLength
          simp only
          rw [hsel, hwidths, hoff, hword, hcopies, hheader, ← List.drop_drop,
            List.drop_left' (by simp)]
          exact (ofFn_sliceAtWidth (fun j => width (seq j) (inc k).val) (congrFun hW (inc k).val)
            (x (inc k)).bits i).symm
        unfold labels
        rw [hcopies, map_range_eq_ofFn]
        congr 1
        funext i
        have hkey : d.key env i =
            (List.ofFn fun k => List.ofFn (src i (inc k))).flatten ++ outBits (output i) := by
          unfold key
          rw [hdemand i, hlen, List.flatMap_def, map_range_eq_ofFn]
          rw [show (fun k : Fin m => d.slice env k i) = fun k => List.ofFn (src i (inc k)) from
            funext fun k => hslice k i]
        rw [Function.comp_apply, hsel, hkey, htable]
      · have hD : decodeFields width payload anchor x output mk = none := by
          unfold decodeFields
          rw [ite_eq_left hA, hdec, Option.bind_some, dite_eq_right hW]
        rw [hD]
        exact ⟨by simpa [hadmit] using hW, by simp⟩
    · have hD : decodeFields width payload anchor x output mk = none := by
        unfold decodeFields decodeSelectors
        rw [ite_eq_left hA, dite_eq_right hR, Option.bind_none]
      rw [hD]
      refine ⟨?_, by simp⟩
      unfold admit
      simp only [Bool.and_eq_true, Option.isSome_none, Bool.false_eq_true, iff_false]
      exact fun h => hR (hrange.1 h.1.2)
  · have hD : decodeFields width payload anchor x output mk = none := by
      unfold decodeFields
      rw [ite_eq_right hA]
    rw [hD]
    refine ⟨?_, by simp⟩
    unfold admit
    simp only [Bool.and_eq_true, Option.isSome_none, Bool.false_eq_true, iff_false]
    exact fun h => hA (hagree.1 h.1.1)

end Generic

section Shrink

open ShrinkGrid

variable {K : Type} (S : ShrinkGrid K) {u : ℕ} (old : Demand → ℕ)
  (z : Demand → Fin (S.resolution + 1))
  (fits : ∀ p, targetWidth old p ≤ ∑ _ : Fin u, targetWidth (fun e => S.power * (z e).val) p)
  (v : PayloadVector u (S.shape z).bound) (p : Party) (x : BitString (targetWidth old p))
  (input : SourceFields (fun e => u * S.power + (v e).val) p)

private theorem partyEntryLabels_eq_decodeFields :
    S.partyEntryLabels old z fits v p x input =
      decodeFields (S.shape z).width (fun e => (v e).val) (SixPartyLayout.anchor p)
        (fun e => (SelectorField.equivBits u S.power (v e.val).val).symm (input e))
        (sliceFields (fun _ : Fin u => targetWidth (fun e => S.power * (z e).val) p)
          (BitString.zeroExtend x))
        (fun sel src o => (⟨sel, p, src, o⟩ : S.PartyParameters z)) := by
  unfold partyEntryLabels localEntry decodeFields
  by_cases h : ∀ e : Incident p,
      ((SelectorField.equivBits u S.power (v e.val).val).symm (input e)).header =
        ((SelectorField.equivBits u S.power (v (SixPartyLayout.anchor p).val).val).symm
          (input (SixPartyLayout.anchor p))).header
  · rw [ite_eq_left (show HeadersAgree p _ from h), ite_eq_left h]
    congr 1
    funext seq
    by_cases hw : payloadWidth (S.shape z).width seq = fun e => (v e).val
    · rw [dite_eq_left hw, dite_eq_left hw]
      rfl
    · rw [dite_eq_right hw, dite_eq_right hw]
  · rw [ite_eq_right (show ¬HeadersAgree p _ from h), ite_eq_right h]

/-- A selector map decodes an actual six-party grid map.

The incident supply fields are listed by `inc`; field `k` holds the physical word of incident
edge `inc k`, and the anchor is the party's anchor edge. Selectors have `S.power` bits and range
over the base terms of direction `z`. The width rows are the base widths of the incident
edges, the checks are the base width rows with the announced payloads of all supply edges, and
output chunk `i` is the `i`-th slice of the padded old demand field. The table lists the
number of each base entry, keyed by its source slices in incident order followed by its output
slice. -/
theorem encodes_partyEntryLabels (d : SelectorMap) (env : Env)
    (number : S.PartyParameters z → ℕ) {m : ℕ} (inc : Fin m ≃ Incident p)
    (hcopies : d.copies = u) (hheader : d.headerBits = S.power)
    (hselectors : d.selectors = (S.shape z).count)
    (hsupply : d.supplyBits env = List.ofFn fun k => List.ofFn (input (inc k)))
    (hanchor : d.anchor = inc.symm (SixPartyLayout.anchor p))
    (hwidths : ∀ (k : Fin m) (sel : Fin (S.shape z).count),
      (d.widths.getD k []).getD sel 0 = (S.shape z).width sel (inc k).val)
    (hchecks : ∀ c, c ∈ d.checks ↔
      ∃ e, c = (List.ofFn fun sel => (S.shape z).width sel e, (v e).val))
    (hdemand : ∀ i : Fin u, Src.readAll env (d.demand.getD i []) = List.ofFn
      (sliceFields (fun _ : Fin u => targetWidth (fun e => S.power * (z e).val) p)
        (BitString.zeroExtend x) i))
    (htable : ∀ (sel : Fin (S.shape z).count) (src : SourceFields ((S.shape z).width sel) p)
      (o : BitString (targetWidth (fun e => S.power * (z e).val) p)),
      (d.table.getD sel []).getD (BitString.lsbValue
        ((List.ofFn fun k => List.ofFn (src (inc k))).flatten ++ List.ofFn o)) 0 =
          number ⟨sel, p, src, o⟩) :
    d.Encodes (S.partyEntryLabels old z fits v p x input) number env := by
  rw [partyEntryLabels_eq_decodeFields]
  refine encodes_decodeFields d env inc (SixPartyLayout.anchor p) _ _ _ List.ofFn _ _ number
    hcopies hheader hselectors ?_ hanchor hwidths hchecks hdemand htable
  rw [hsupply]
  simp only [Equiv.apply_symm_apply]

end Shrink

section Refresh

open RotationMap PartyTensor PortRefresh

variable {V D K : Type} [Fintype V] [DecidableEq V] [Fintype D] {G : RotationMap V D}
  {base : RefreshTie V → ℕ} (S : RefreshTable G base K) (i₀ : D) {u s : ℕ}
  (old : RefreshTie V → ℕ) (payload : V × D → ℕ)
  (v : V) (bits : (e : G.PortArcs v) → BitString (u * s + payload e.val))
  (exterior : WireEnds tieSrc tieDst old v)

private theorem portParameterLabelsAt_eq_decodeFields :
    S.portParameterLabelsAt i₀ old payload v bits exterior =
      decodeFields S.width payload ⟨(v, i₀), Or.inl rfl⟩
        (fun e => (SelectorField.equivBits u s (payload e.val)).symm (bits e))
        (fun i a j => sliceFields (fun _ : Fin u => base a) (BitString.zeroExtend (exterior a j)) i)
        (fun sel src o => (⟨sel, v, o, src⟩ : S.PortParameter)) := by
  unfold RefreshTable.portParameterLabelsAt RefreshTable.portParameterLabels readPortSelectors
    decodeFields
  dsimp only
  by_cases h : ∀ e : G.PortArcs v,
      ((SelectorField.equivBits u s (payload e.val)).symm (bits e)).header =
        ((SelectorField.equivBits u s (payload (v, i₀))).symm (bits ⟨(v, i₀), Or.inl rfl⟩)).header
  · rw [ite_eq_left h, ite_eq_left h]
    cases decodeSelectors S.count _ with
    | none => rfl
    | some seq =>
      simp only [Option.bind_some]
      by_cases hw : payloadWidth S.width seq = payload
      · rw [dite_eq_left hw, dite_eq_left hw, Option.map_some]
        congr 1
        funext i
        congr 1
        funext a j
        unfold demandSlice
        dsimp only
        rw [dite_eq_left rfl]
      · rw [dite_eq_right hw, dite_eq_right hw]
        rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

/-- A selector map decodes an actual refresh port map at its own exterior word.

The incident arcs are listed by `inc`; field `k` holds the physical word of arc `inc k`, and
the anchor is the outgoing slot `i₀`. Selectors have `s` bits and range over the table's
terms. The width rows are the term widths of the incident arcs, the checks are the term width
rows with the announced payloads of all arcs, and output chunk `i` is the `i`-th slice of the
padded exterior word, serialized by `demandBits`. The table lists the number of each port
parameter, keyed by its supply slices in incident order followed by its serialized demand. -/
theorem encodes_portParameterLabelsAt (d : SelectorMap) (env : Env)
    (demandBits : WireEnds tieSrc tieDst base v → List Bool) (number : S.PortParameter → ℕ)
    {m : ℕ} (inc : Fin m ≃ G.PortArcs v)
    (hcopies : d.copies = u) (hheader : d.headerBits = s) (hselectors : d.selectors = S.count)
    (hsupply : d.supplyBits env = List.ofFn fun k => List.ofFn (bits (inc k)))
    (hanchor : d.anchor = inc.symm ⟨(v, i₀), Or.inl rfl⟩)
    (hwidths : ∀ (k : Fin m) (sel : Fin S.count),
      (d.widths.getD k []).getD sel 0 = S.width sel (inc k).val)
    (hchecks : ∀ c, c ∈ d.checks ↔ ∃ e, c = (List.ofFn fun sel => S.width sel e, payload e))
    (hdemand : ∀ i : Fin u, Src.readAll env (d.demand.getD i []) =
      demandBits fun a j =>
        sliceFields (fun _ : Fin u => base a) (BitString.zeroExtend (exterior a j)) i)
    (htable : ∀ (sel : Fin S.count) (src : (e : G.PortArcs v) → BitString (S.width sel e.val))
      (o : WireEnds tieSrc tieDst base v),
      (d.table.getD sel []).getD (BitString.lsbValue
        ((List.ofFn fun k => List.ofFn (src (inc k))).flatten ++ demandBits o)) 0 =
          number ⟨sel, v, o, src⟩) :
    d.Encodes (S.portParameterLabelsAt i₀ old payload v bits exterior) number env := by
  rw [portParameterLabelsAt_eq_decodeFields]
  refine encodes_decodeFields d env inc _ _ _ _ demandBits _ _ number hcopies hheader
    hselectors ?_ hanchor hwidths hchecks hdemand htable
  rw [hsupply]
  simp only [Equiv.apply_symm_apply]

end Refresh

section Template

open RotationMap PartyTensor PortRefresh

private theorem ofFn_of_heq {a b : ℕ} (h : a = b) (f : BitString a) (g : BitString b)
    (hfg : f ≍ g) : List.ofFn f = List.ofFn g := by
  subst h
  rw [eq_of_heq hfg]

variable {n : ℕ} {D K : Type} {G : RotationMap (Fin n) D} {old : RefreshTie (Fin n) → ℕ}
  {announced : Fin n × D → ℕ} (T : G.PortTemplate old announced K) (v : Fin n)
  (demand : WireEnds tieSrc tieDst old v) (bits : (e : G.PortArcs v) → BitString (announced e.val))

/-- A selector map decodes the selected refresh table of a port template, read on the announced
physical arc words. The hypotheses are those of `encodes_portParameterLabelsAt` for the
template's anchor, header width, copies, base demand, table and payloads. -/
theorem encodes_portTemplateSelect (d : SelectorMap) (env : Env)
    (demandBits : WireEnds tieSrc tieDst T.base v → List Bool)
    (number : T.table.PortParameter → ℕ) {m : ℕ} (inc : Fin m ≃ G.PortArcs v)
    (hcopies : d.copies = T.copies) (hheader : d.headerBits = T.headerWidth)
    (hselectors : d.selectors = T.table.count)
    (hsupply : d.supplyBits env = List.ofFn fun k => List.ofFn (bits (inc k)))
    (hanchor : d.anchor = inc.symm ⟨(v, T.anchor), Or.inl rfl⟩)
    (hwidths : ∀ (k : Fin m) (sel : Fin T.table.count),
      (d.widths.getD k []).getD sel 0 = T.table.width sel (inc k).val)
    (hchecks : ∀ c, c ∈ d.checks ↔
      ∃ e, c = (List.ofFn fun sel => T.table.width sel e, T.payload e))
    (hdemand : ∀ i : Fin T.copies, Src.readAll env (d.demand.getD i []) =
      demandBits fun a j =>
        sliceFields (fun _ : Fin T.copies => T.base a) (BitString.zeroExtend (demand a j)) i)
    (htable : ∀ (sel : Fin T.table.count)
      (src : (e : G.PortArcs v) → BitString (T.table.width sel e.val))
      (o : WireEnds tieSrc tieDst T.base v),
      (d.table.getD sel []).getD (BitString.lsbValue
        ((List.ofFn fun k => List.ofFn (src (inc k))).flatten ++ demandBits o)) 0 =
          number ⟨sel, v, o, src⟩) :
    d.Encodes (T.select v demand bits) number env := by
  let := T.finite
  refine encodes_portParameterLabelsAt T.table T.anchor old T.payload v _ demand d env
    demandBits number inc hcopies hheader hselectors ?_ hanchor hwidths hchecks hdemand htable
  rw [hsupply]
  congr 1
  funext k
  exact ofFn_of_heq (T.width_eq (inc k).val) _ _ (by simp)

end Template

end SelectorMap

section Maps

open Compressor

variable {V E W F K : Type} [Finite V] [CommSemiring K] {src dst : E → V} {src' dst' : F → W}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place : V → W} {A : W → Type}
  {k : ℕ} {scalar : Fin k → K} (R : LocalRecipe) (eval : PreparedContraction N M place A)
  (v : W) (bank : eval.ScalarBank v scalar) (mapOrder : eval.Map v ≃ Fin R.maps.length)
  (z : eval.Hidden v) (bits : (e : F) → BitString (M.width e)) (env : Env)

/-- If every map of the contraction is decoded by its selector map, the recipe admits exactly
when every map selects its parameters. -/
theorem LocalRecipe.admit_iff_of_encodes (each : ∀ m, R.maps[mapOrder m].Encodes
      (eval.selectParameters v z bits m) (fun a => (bank.number m a).val) env) :
    R.admit env = true ↔ ∀ m, (eval.selectParameters v z bits m).isSome := by
  unfold LocalRecipe.admit
  rw [List.all_eq_true]
  constructor
  · intro h m
    exact (each m).1.1 (h _ (List.getElem_mem _))
  · intro h d hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    simpa using (each (mapOrder.symm ⟨i, hi⟩)).1.2 (h _)

/-- If every map of the contraction is decoded by its selector map, then on admission each
scalar occurs among the recipe's labels as often as the dense claim says. -/
theorem LocalRecipe.count_labels_of_encodes (each : ∀ m, R.maps[mapOrder m].Encodes
      (eval.selectParameters v z bits m) (fun a => (bank.number m a).val) env)
    (admit : R.admit env = true) (j : Fin k) :
    (R.labels env).count j.val = eval.claim v bank z bits j := by
  let : Fintype (eval.Map v) := @Fintype.ofFinite _ (eval.mapFinite v)
  have hsome := (R.admit_iff_of_encodes eval v bank mapOrder z bits env each).1 admit
  unfold LocalRecipe.labels PreparedContraction.claim
  have hsum : (R.maps.map (List.count j.val ∘ fun d => d.labels env)).sum =
      ∑ i : Fin R.maps.length, (R.maps[i].labels env).count j.val := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  rw [List.count_flatMap, hsum, ← mapOrder.sum_comp]
  refine Finset.sum_congr rfl fun m _ => ?_
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (hsome m)
  rw [(each m).2 l hl, PreparedContraction.occurrenceCount, hl, Option.elim_some,
    exponent, List.count_ofFn]
  simp only [Function.comp_apply, Fin.val_inj]

/-- Build `Represents` from its word, field and old-assignment data when every map of the
contraction is decoded by the selector map at its place in `mapOrder`. -/
def Represents.ofMaps
    {recOf : ((e : F) → BitString (M.width e)) → List Bool}
    {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    {order : A v ≃ Fin R.fields.length} {owners : {u : V // place u = v} ≃ Fin R.oldOut.length}
    (word : eval.Hidden v ≃ BitString R.hidden)
    (field : ∀ z bits a, List.ofFn (eval.sourceWord v z bits a).2 =
      Src.readAll (List.ofFn (word z), recOf bits) R.fields[order a])
    (old : ∀ z bits u, lowerRec u (eval.oldAssignment v z bits u) =
      Src.readAll (List.ofFn (word z), recOf bits) R.oldOut[owners u])
    (each : ∀ z bits m, R.maps[mapOrder m].Encodes (eval.selectParameters v z bits m)
      (fun a => (bank.number m a).val) (List.ofFn (word z), recOf bits)) :
    Represents R eval v bank recOf lowerRec order owners where
  word := word
  field := field
  «admit» z bits := R.admit_iff_of_encodes eval v bank mapOrder z bits _ (each z bits)
  count z bits := R.count_labels_of_encodes eval v bank mapOrder z bits _ (each z bits)
  old := old

end Maps

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
