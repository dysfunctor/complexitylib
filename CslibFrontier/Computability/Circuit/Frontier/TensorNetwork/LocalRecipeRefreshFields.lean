/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshData
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrink
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshOriginalPorts

/-!
# The fields of one refresh stage

Every prepared word of a selected refresh term is read by the pieces of its field in
`RefreshNumbering.refreshData`, on the hidden word and the received bits of the restored
position. The received bits are the oriented half-wires of the position, departures before
arrivals (`BinaryLane.levelRec`); each external bundle and each incident expander arc is one of
them. The old half-fields are read from the hidden word, and a tie end is an old half-field or a
segment of an external bundle.

## Main results

* `BinaryLane.Level.halfArc_inl_of_site`, `BinaryLane.Level.halfArc_inr_of_route`: every dart
  is an oriented half-wire of its source and of its target.
* `PortRefresh.BundlePlan.localEnds_word`: the four kinds of tie ends.
* `RefreshNumbering.read_recordPieces`: the field of each record reads its prepared word.
* `RefreshNumbering.read_oldOut`: the received bits of the original tensor are the hidden word.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier

namespace ShrinkPacking.BinaryLane

/-- Every dart is the outgoing half-wire of its source at its own slot. -/
theorem Level.halfArc_inl_of_site {n d r : ℕ} (L : Level n d r) {a : Arc n d r}
    {u : NumberedPosition n r} (h : site a = u) : L.halfArc u (.inl a.1.2) = a := by
  subst h
  rfl

/-- Every dart is the incoming half-wire of its target at its arrival slot. -/
theorem Level.halfArc_inr_of_route {n d r : ℕ} (L : Level n d r) {a : Arc n d r}
    {u : NumberedPosition n r} (h : site (L.route a) = u) :
    L.halfArc u (.inr (L.route a).1.2) = a := by
  subst h
  have key : ∀ b, L.route a = b → L.halfArc (site b) (.inr b.1.2) = a := by
    rintro ⟨⟨x, i⟩, g⟩ hb
    change L.route.symm ((x, i), g) = a
    rw [← hb, Equiv.symm_apply_apply]
  exact key _ rfl

end ShrinkPacking.BinaryLane

namespace PortRefresh.BundlePlan

open ShrinkPacking PartyTensor RotationMap SixPartyLayout

private theorem mpr_heq {α β : Sort _} (h : α = β) (b : β) : HEq (h.mpr b) b := by
  subst h
  rfl

variable {X : Type} {n : ℕ} (P : BundlePlan X n) (v : X × Fin n) (h : P.Half v)
  (out : BitString (∑ j, P.width v j)) (inc : BitString (∑ j, P.width (P.base.symm v) j))

/-- A tie end at its source reads an old half-field, at its destination a segment of an
external bundle. -/
theorem localEnds_word (t : Fin 2) (j k : Fin n)
    (l : {l : Fin 2 // ![tieSrc (t, j, k), tieDst (t, j, k)] l = v.2}) :
    (⟨_, P.localEnds v h out inc (t, j, k) l⟩ : PreparedWord) =
      if l.val = 0 then (if t = 0 then ⟨_, h.1 k⟩ else ⟨_, h.2 k⟩)
      else if t = 0 then ⟨_, sliceFields (P.width v) out j⟩
      else ⟨_, destinationSegment (P.arrival (P.base.symm v)) (P.width (P.base.symm v))
        inc j⟩ := by
  obtain ⟨l, hl⟩ := l
  fin_cases l
  · change j = v.2 at hl
    subst hl
    by_cases ht : t = 0
    · subst ht
      simp only [Fin.isValue, blockWidth, ↓dreduceIte, localEnds, Fin.zero_eta, ↓reduceDIte,
        ↓reduceIte, Sigma.mk.injEq, heq_eq_eq, true_and]
      rfl
    · simp only [blockWidth, Fin.isValue, ht, localEnds, Fin.zero_eta, ↓reduceDIte, ↓reduceIte,
        Sigma.mk.injEq, true_and]
      exact mpr_heq _ _
  · change k = v.2 at hl
    subst hl
    by_cases ht : t = 0
    · subst ht
      simp only [Fin.isValue, blockWidth, ↓dreduceIte, localEnds, Fin.mk_one, one_ne_zero,
        ↓reduceDIte, ↓reduceIte, Sigma.mk.injEq, Prod.mk.eta, heq_eq_eq, true_and]
      rfl
    · simp only [blockWidth, Fin.isValue, ht, localEnds, Fin.mk_one, one_ne_zero, ↓reduceDIte,
        ↓reduceIte, Sigma.mk.injEq, Prod.mk.eta, true_and]
      exact mpr_heq _ _

end PortRefresh.BundlePlan

namespace ShrinkPacking

namespace Recipe

open SixPartyLayout

/-- A field of one direct piece reads that piece. -/
theorem readAll_single (E : Env) (F : List (List Piece)) (piece : Piece)
    (direct : piece.resolve F = piece.direct) :
    Src.readAll E (fieldSrc F [piece]) = Src.readAll E piece.direct := by
  rw [readAll_fieldSrc, List.flatMap_cons, List.flatMap_nil, List.append_nil, direct]

/-- Equal indices give equal prepared words. -/
theorem word_congr {α : Type} {W : α → ℕ} (f : (a : α) → BitString (W a)) {a b : α}
    (h : a = b) : (⟨W a, f a⟩ : PreparedWord) = ⟨W b, f b⟩ := by
  subst h
  rfl

/-- A window inside a window of the received bits. -/
theorem readAll_recv_window (env : Env) {o W : ℕ} {x : List Bool}
    (hx : (env.2.drop o).take W = x) {a b : ℕ} (hab : a + b ≤ x.length) :
    Src.readAll env (Piece.recv (o + a) b).direct = (x.drop a).take b := by
  have hlen : x.length = min W (env.2.length - o) := by
    rw [← hx, List.length_take, List.length_drop]
  have h₁ : a + b ≤ W := hab.trans (hlen ▸ min_le_left _ _)
  have h₂ : a + b ≤ env.2.length - o := hab.trans (hlen ▸ min_le_right _ _)
  by_cases hb : b = 0
  · subst hb
    simp [Piece.direct, Src.readAll]
  rw [Piece.readAll_recv _ (by omega), ← hx, List.drop_take, List.take_take, List.drop_drop]
  congr 1
  omega

/-- A block of a padded list. -/
theorem drop_take_append_replicate (x : List Bool) (m o b : ℕ) (h : o + b ≤ x.length + m) :
    ((x ++ List.replicate m false).drop o).take b =
      (x.drop o).take b ++ List.replicate (b - (x.length - o)) false := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_append, List.length_replicate]
    omega
  · intro t h₁ h₂
    simp only [List.length_take, List.length_drop, List.length_append,
      List.length_replicate] at h₁ h₂
    simp only [List.getElem_take, List.getElem_drop]
    by_cases ht : o + t < x.length
    · rw [List.getElem_append_left ht, List.getElem_append_left (by simp; omega)]
      simp
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp; omega)]
      simp

/-- Copy `i` of a padded field: its block of the field, then zero bits. -/
theorem ofFn_sliceFields_zeroExtend {u b a : ℕ} (fits : a ≤ ∑ _ : Fin u, b) (x : BitString a)
    (i : Fin u) :
    List.ofFn (sliceFields (fun _ : Fin u => b) (BitString.zeroExtend x) i) =
      ((List.ofFn x).drop (i * b)).take b ++ List.replicate (b - (a - i * b)) false := by
  rw [← BinaryLane.ShrinkVertexStep.drop_take_ofFn_const, ofFn_zeroExtend fits,
    drop_take_append_replicate _ _ _ _ (by
      have hi : i.val * b + b ≤ u * b := by
        have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt i.isLt)
        simpa [Nat.succ_mul] using this
      simp only [List.length_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at fits ⊢
      omega), List.length_ofFn]

end Recipe

namespace BinaryLane.RefreshNumbering

open Recipe PortRefresh RotationMap PartyTensor SixPartyLayout

variable {K D : Type} [Field K] {n p r d₀ pad : ℕ}
  (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r)

local notation "P" => plan L N
local notation "here" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v
local notation "outNum" => output L ports hn nl slots
local notation "next" => L.refresh ports hn nl slots

section Hidden

variable (z : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)

omit [Field K] in
private theorem ofFn_hiddenWord :
    List.ofFn (hiddenWord L N ports hn nl slots v z) =
      List.ofFn ((sliceFields (outHalfWidth L N ports hn nl slots v)).symm z.1) ++
        List.ofFn ((sliceFields (inHalfWidth L N ports hn nl slots v)).symm z.2) :=
  List.ofFn_fin_append _ _

omit [Field K] in
theorem length_hiddenWord :
    (List.ofFn (hiddenWord L N ports hn nl slots v z)).length =
      hiddenWidth L N ports hn nl slots v :=
  List.length_ofFn

omit [Field K] in
/-- The hidden word is the old outgoing half-fields, then the old incoming ones. -/
theorem ofFn_hiddenWord_flatten :
    List.ofFn (hiddenWord L N ports hn nl slots v z) =
      (List.ofFn fun k => List.ofFn (z.1 k)).flatten ++
        (List.ofFn fun k => List.ofFn (z.2 k)).flatten := by
  rw [ofFn_hiddenWord]
  congr 1 <;> exact ofFn_sliceFields_symm _ _

omit [Field K] in
/-- The hidden bits of an old half-field. -/
theorem readAll_halfPiece (side : Fin 2) (k : Fin (2 ^ p)) (recv : List Bool) :
    Src.readAll (List.ofFn (hiddenWord L N ports hn nl slots v z), recv)
        (halfPiece L N ports hn nl slots v side k).direct =
      if side = 0 then List.ofFn (z.1 k) else List.ofFn (z.2 k) := by
  have hout := Packing.offset_add_le_sum (outHalfWidth L N ports hn nl slots v) id k
  have hin := Packing.offset_add_le_sum (inHalfWidth L N ports hn nl slots v) id k
  unfold halfPiece
  by_cases hs : side = 0
  · rw [ite_eq_left hs, ite_eq_left hs, Piece.readAll_hid _ (by
      rw [length_hiddenWord]; unfold hiddenWidth; omega), ofFn_hiddenWord,
      drop_take_append_left _ _ (by rw [List.length_ofFn]; exact hout)]
    exact drop_take_ofFn_sliceFields_symm_block _ _ k
  · rw [ite_eq_right hs, ite_eq_right hs, Piece.readAll_hid _ (by
      rw [length_hiddenWord]; unfold hiddenWidth; omega), ofFn_hiddenWord]
    have split := drop_take_append_right
      (List.ofFn ((sliceFields (outHalfWidth L N ports hn nl slots v)).symm z.1))
      (List.ofFn ((sliceFields (inHalfWidth L N ports hn nl slots v)).symm z.2))
      (Packing.offset (inHalfWidth L N ports hn nl slots v) id k)
      (inHalfWidth L N ports hn nl slots v k)
    rw [List.length_ofFn] at split
    rw [split]
    exact drop_take_ofFn_sliceFields_symm_block _ _ k

end Hidden

variable (term : (plan L N).PortTerm (G := ports) (K := K))

local notation "eval" => preparedTerm (hn := hn) (nl := nl) (slots := slots) term
local notation "args" => incidentArguments L N hn nl slots term v

theorem restoredWidth_eq :
    restoredWidth L N ports hn nl slots term =
      WidthNetwork.width (termNetwork L N hn nl slots term) :=
  rfl

section Arcs

/-- The outgoing external bundle is an oriented half-wire of the position. -/
theorem halfArc_outSide :
    (next).halfArc v (outSide L ports hn nl slots v) = (outNum).edges (here, .inl ()) :=
  (next).halfArc_inl_of_site
    (((outNum).source_eq _).trans ((outNum).nodes.apply_symm_apply v))

omit [Field K] in
/-- The incoming external bundle is an oriented half-wire of the position. -/
theorem halfArc_incSide :
    (next).halfArc v (incSide L N ports hn nl slots v) =
      (outNum).edges ((P).base.symm (here), .inl ()) := by
  refine (next).halfArc_inr_of_route ?_
  refine ((outNum).target_eq _).trans ?_
  change (outNum).nodes ((base L) ((base L).symm (here))) = v
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- An incident expander arc is an oriented half-wire of the position. -/
theorem halfArc_arcSide (e : ports.PortArcs (finProdFinEquiv.symm v.1).2) :
    (next).halfArc v (arcSide L ports hn nl slots v e) =
      (outNum).edges (BundlePlan.internalArc (pad := pad) (here).1 e.val) := by
  unfold arcSide
  by_cases he : e.val.1 = (finProdFinEquiv.symm v.1).2
  · rw [ite_eq_left he]
    refine (next).halfArc_inl_of_site (((outNum).source_eq _).trans ?_)
    change (outNum).nodes ((here).1, e.val.1) = v
    rw [he]
    exact (outNum).nodes.apply_symm_apply v
  · rw [ite_eq_right he]
    refine (next).halfArc_inr_of_route (((outNum).target_eq _).trans ?_)
    change (outNum).nodes ((here).1, (ports.rot e.val).1) = v
    rw [e.property.resolve_left he]
    exact (outNum).nodes.apply_symm_apply v

end Arcs

variable (bits : (e : Arc (n * 2 ^ p) d₀ r) →
  BitString (WidthNetwork.width (termNetwork L N hn nl slots term) e))

section Words

private theorem word_piCongrLeft' {A B : Type} (e : A ≃ B) (S : A → ℕ)
    (f : (b : B) → BitString (S (e.symm b))) (a : A) :
    (⟨S a, (Equiv.piCongrLeft' (fun a => BitString (S a)) e).symm f a⟩ : PreparedWord) =
      ⟨S (e.symm (e a)), f (e a)⟩ := by
  rw [Equiv.piCongrLeft'_symm_apply]
  have key : ∀ (b : A) (h : b = a) (w : BitString (S b)),
      (⟨S a, h ▸ w⟩ : PreparedWord) = ⟨S b, w⟩ := by
    rintro _ rfl w
    rfl
  exact key _ _ _

/-- A physical slot read through the numbering is the word of its numbered dart. -/
theorem word_physical (a : ((Fin n × BitString r) × Fin (2 ^ p)) × Slot D pad) :
    (⟨_, ((Equiv.piCongrLeft' (fun a => BitString ((P).slotWidth term.width a))
      (outNum).edges).symm bits) a⟩ : PreparedWord) =
      ⟨_, bits ((outNum).edges a)⟩ := by
  exact word_piCongrLeft' (outNum).edges (fun a => (P).slotWidth term.width a) bits a

theorem word_out :
    (⟨_, (args bits).out⟩ : PreparedWord) =
      ⟨_, bits ((next).halfArc v (outSide L ports hn nl slots v))⟩ :=
  (word_physical L N ports hn nl slots term bits _).trans
    (word_congr bits (halfArc_outSide L ports hn nl slots v).symm)

theorem word_inc :
    (⟨_, (args bits).inc⟩ : PreparedWord) =
      ⟨_, bits ((next).halfArc v (incSide L N ports hn nl slots v))⟩ :=
  (word_physical L N ports hn nl slots term bits _).trans
    (word_congr bits (halfArc_incSide L N ports hn nl slots v).symm)

theorem word_internal (e : ports.PortArcs (finProdFinEquiv.symm v.1).2) :
    (⟨_, (args bits).internal e⟩ : PreparedWord) =
      ⟨_, bits ((next).halfArc v (arcSide L ports hn nl slots v e))⟩ :=
  (word_physical L N ports hn nl slots term bits _).trans
    (word_congr bits (halfArc_arcSide L ports hn nl slots v e).symm)

end Words

variable (z : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)

/-- The values read by the recipe of a refresh stage: the hidden word, then the received bits
of the position. -/
noncomputable abbrev refreshEnv : Env :=
  (List.ofFn (hiddenWord L N ports hn nl slots v z), levelRec (L.refresh ports hn nl slots) v bits)

local notation "env" => refreshEnv L N ports hn nl slots v term bits z

/-- The received bits of an oriented half-wire. -/
theorem readAll_recvPiece (s : Fin d₀ ⊕ Fin d₀) :
    Src.readAll env (recvPiece L N ports hn nl slots v term s).direct =
      List.ofFn (bits ((next).halfArc v s)) := by
  unfold recvPiece
  rw [Piece.readAll_recv _ (levelRec_end (next) v bits s)]
  exact read_levelRec (next) v bits s

/-- The window of the received bits holding an oriented half-wire. -/
theorem recv_window (s : Fin d₀ ⊕ Fin d₀) :
    ((env).2.drop (recvOffset L N ports hn nl slots v term s)).take
        (levelRecWidth (next) v (restoredWidth L N ports hn nl slots term) (finSumFinEquiv s)) =
      List.ofFn (bits ((next).halfArc v s)) := by
  have := readAll_recvPiece L N ports hn nl slots v term bits z s
  rw [recvPiece, Piece.readAll_recv _ (levelRec_end (next) v bits s)] at this
  exact this

/-- An outgoing bundle segment, read as a window of the received bits. -/
theorem readAll_outSegment (j : Fin (2 ^ p)) :
    Src.readAll env (Piece.recv (recvOffset L N ports hn nl slots v term
        (outSide L ports hn nl slots v) + Packing.offset ((P).width (here)) id j)
        ((P).width (here) j)).direct =
      List.ofFn (sliceFields ((P).width (here)) (args bits).out j) := by
  have word := ShrinkVertexStep.ofFn_snd_of_eq (word_out L N ports hn nl slots v term bits)
  have whole := (recv_window L N ports hn nl slots v term bits z _).trans word.symm
  rw [readAll_recv_window env whole (by
    rw [List.length_ofFn]; exact Packing.offset_add_le_sum _ id j)]
  have := drop_take_ofFn_sliceFields_symm_block ((P).width (here))
    (sliceFields ((P).width (here)) (args bits).out) j
  rwa [Equiv.symm_apply_apply] at this

/-- An incoming bundle segment, read as a window of the received bits. -/
theorem readAll_incSegment (j : Fin (2 ^ p)) :
    Src.readAll env (Piece.recv (recvOffset L N ports hn nl slots v term
        (incSide L N ports hn nl slots v) + Packing.offset ((P).width ((P).base.symm (here))) id
          (((P).arrival ((P).base.symm (here))).symm j))
        ((P).width ((P).base.symm (here)) (((P).arrival ((P).base.symm (here))).symm j))).direct =
      List.ofFn (destinationSegment ((P).arrival ((P).base.symm (here)))
        ((P).width ((P).base.symm (here))) (args bits).inc j) := by
  have word := ShrinkVertexStep.ofFn_snd_of_eq (word_inc L N ports hn nl slots v term bits)
  have whole := (recv_window L N ports hn nl slots v term bits z _).trans word.symm
  rw [readAll_recv_window env whole (by
    rw [List.length_ofFn]; exact Packing.offset_add_le_sum _ id _)]
  have := drop_take_ofFn_sliceFields_symm_block ((P).width ((P).base.symm (here)))
    (sliceFields ((P).width ((P).base.symm (here))) (args bits).inc)
    (((P).arrival ((P).base.symm (here))).symm j)
  rw [Equiv.symm_apply_apply] at this
  exact this

/-- The field of a tie end reads its exterior word. -/
theorem readAll_tiePiece (q : TieEnd (finProdFinEquiv.symm v.1).2) :
    Src.readAll env (tiePiece L N ports hn nl slots v term q).direct =
      List.ofFn ((P).localEnds (here) z (args bits).out (args bits).inc q.1 q.2) := by
  obtain ⟨⟨t, j, k⟩, l⟩ := q
  have word := (P).localEnds_word (here) z (args bits).out (args bits).inc t j k l
  dsimp only [tiePiece]
  by_cases hl : l.val = 0 <;> by_cases ht : t = 0
  · rw [ite_eq_left hl, ite_eq_left ht] at word
    rw [ite_eq_left hl, ite_eq_left ht, readAll_halfPiece, ite_eq_left rfl]
    exact (ShrinkVertexStep.ofFn_snd_of_eq word).symm
  · rw [ite_eq_left hl, ite_eq_right ht] at word
    rw [ite_eq_left hl, ite_eq_right ht, readAll_halfPiece, ite_eq_right (by decide)]
    exact (ShrinkVertexStep.ofFn_snd_of_eq word).symm
  · rw [ite_eq_right hl, ite_eq_left ht] at word
    rw [ite_eq_right hl, ite_eq_left ht]
    exact (readAll_outSegment L N ports hn nl slots v term bits z j).trans
      (ShrinkVertexStep.ofFn_snd_of_eq word).symm
  · rw [ite_eq_right hl, ite_eq_right ht] at word
    rw [ite_eq_right hl, ite_eq_right ht]
    exact (readAll_incSegment L N ports hn nl slots v term bits z j).trans
      (ShrinkVertexStep.ofFn_snd_of_eq word).symm


section Records

omit [Field K] in
theorem resolve_halfPiece (F : List (List Piece)) (side : Fin 2) (k : Fin (2 ^ p)) :
    (halfPiece L N ports hn nl slots v side k).resolve F =
      (halfPiece L N ports hn nl slots v side k).direct := by
  unfold halfPiece
  split <;> rfl

theorem resolve_tiePiece (F : List (List Piece)) (q : TieEnd (finProdFinEquiv.symm v.1).2) :
    (tiePiece L N ports hn nl slots v term q).resolve F =
      (tiePiece L N ports hn nl slots v term q).direct := by
  obtain ⟨⟨t, j, k⟩, l⟩ := q
  dsimp only [tiePiece]
  split
  · split <;> exact resolve_halfPiece L N ports hn nl slots v F _ k
  · split <;> rfl

/-- A prepared word present at a key is its source word. -/
theorem sourceWord_of_prepare {key : Records (ports := ports) (pad := pad) v} {w : PreparedWord}
    (h : prepareWord term v z bits key = some w) : (eval).sourceWord v z bits key = w := by
  unfold PreparedContraction.sourceWord
  change (prepareWord term v z bits key).getD _ = _
  rw [h, Option.getD_some]

variable (O : RefreshOrders ports pad v)

local notation "fields" => refreshFields L N ports hn nl slots v term O

theorem refreshFields_getD (key : Records (ports := ports) (pad := pad) v) :
    (fields).getD (O.order key).val [] = recordPieces L N ports hn nl slots v term key := by
  rw [refreshFields, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

/-- The field of every immediate record reads its prepared word. -/
theorem read_recordPieces (key : Records (ports := ports) (pad := pad) v) :
    Src.readAll env (fieldSrc fields (recordPieces L N ports hn nl slots v term key)) =
      List.ofFn ((eval).sourceWord v z bits key).2 := by
  match key with
  | .localMap => rfl
  | .bundle side =>
    rw [recordPieces, readAll_single _ _ _ rfl, readAll_recvPiece]
    by_cases hs : side = 0
    · subst hs
      exact ShrinkVertexStep.ofFn_snd_of_eq
        ((word_out L N ports hn nl slots v term bits).symm.trans
          (sourceWord_of_prepare L N ports hn nl slots v term bits z rfl).symm)
    · rw [ite_eq_right hs]
      have word : (eval).sourceWord v z bits (.bundle side) = ⟨_, (args bits).inc⟩ :=
        sourceWord_of_prepare L N ports hn nl slots v term bits z (by
          change (if side = 0 then _ else _) = _
          rw [ite_eq_right hs])
      exact ShrinkVertexStep.ofFn_snd_of_eq
        ((word_inc L N ports hn nl slots v term bits).symm.trans word.symm)
  | .half side k =>
    rw [recordPieces, readAll_single _ _ _ (resolve_halfPiece L N ports hn nl slots v _ side k),
      readAll_halfPiece]
    by_cases hs : side = 0
    · subst hs
      rfl
    · rw [ite_eq_right hs]
      have word : (eval).sourceWord v z bits (.half side k) = ⟨_, z.2 k⟩ :=
        sourceWord_of_prepare L N ports hn nl slots v term bits z (by
          change (if side = 0 then _ else _) = _
          rw [ite_eq_right hs])
      exact ShrinkVertexStep.ofFn_snd_of_eq word.symm
  | .restored side slot =>
    rw [recordPieces, readAll_single _ _ _ rfl, readAll_recvPiece]
    by_cases hs : side = 0
    · subst hs
      rfl
    · rw [ite_eq_right hs]
      have word : (eval).sourceWord v z bits (.restored side slot) =
          ⟨_, bits ((next).halfArc v (.inr (slots slot)))⟩ :=
        sourceWord_of_prepare L N ports hn nl slots v term bits z (by
          change (if side = 0 then _ else _) = _
          rw [ite_eq_right hs]
          rfl)
      exact ShrinkVertexStep.ofFn_snd_of_eq word.symm
  | .tie e l =>
    rw [recordPieces, readAll_single _ _ _ (resolve_tiePiece L N ports hn nl slots v term _ ⟨e, l⟩),
      readAll_tiePiece]
    rfl
  | .arc e =>
    rw [recordPieces, readAll_single _ _ _ rfl, readAll_recvPiece]
    exact ShrinkVertexStep.ofFn_snd_of_eq
      ((word_internal L N ports hn nl slots v term bits e).symm.trans
        (sourceWord_of_prepare L N ports hn nl slots v term bits z rfl).symm)

/-- The received bits of the original tensor, on its old assignment, are the hidden word. -/
theorem read_oldOut (u : {u // vertices L ports hn nl slots u = v}) :
    levelRec L u.val ((eval).oldAssignment v z bits u) =
      Src.readAll env (fieldSrc fields [.hid 0 (hiddenWidth L N ports hn nl slots v)]) := by
  rw [readAll_single _ _ _ rfl, Piece.readAll_hid _ (by
    rw [Nat.zero_add, length_hiddenWord]), List.drop_zero,
    List.take_of_length_le (by rw [length_hiddenWord])]
  change _ = List.ofFn (hiddenWord L N ports hn nl slots v z)
  rw [ofFn_hiddenWord_flatten]
  obtain ⟨u, rfl⟩ := u
  change levelRec L u (originalArguments L N hn nl slots _ z) = _
  rw [levelRec, List.ofFn_add, List.flatten_append]
  congr 1
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun k => ?_))
    exact ShrinkVertexStep.ofFn_snd_of_eq ((word_congr (originalArguments L N hn nl slots _ z)
      (congrArg (L.halfArc u) (finSumFinEquiv.symm_apply_eq.mpr (Fin.ext rfl)))).trans
        (original_departure u k z))
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun k => ?_))
    exact ShrinkVertexStep.ofFn_snd_of_eq ((word_congr (originalArguments L N hn nl slots _ z)
      (congrArg (L.halfArc u) (finSumFinEquiv.symm_apply_eq.mpr (Fin.ext rfl)))).trans
        (original_arrival u k z))

end Records

end BinaryLane.RefreshNumbering

end ShrinkPacking

end Cslib.Circuits.Frontier
