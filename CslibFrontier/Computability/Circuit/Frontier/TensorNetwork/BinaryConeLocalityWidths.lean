/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIteratedNetworks

/-!
# Width-local packed tensors

The packed tensor at a position reads the input widths only at the darts of the old positions
it owns, and the motif widths only at the motifs with a site at that position. Two shrinking
terms whose local data agree, up to the transport of these widths, have the same packed tensor
at that position. Widths at other darts and other motifs may differ.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open SixPartyLayout

/-- Transport a bit string along an equality of widths. -/
def castBits {a b : ℕ} (h : a = b) : BitString a ≃ BitString b :=
  Equiv.cast (congrArg BitString h)

theorem castBits_heq {a b : ℕ} (h : a = b) (x : BitString a) : HEq (castBits h x) x :=
  cast_heq _ _

/-- The zero strings of equal widths agree. -/
theorem zeroBits_heq {a b : ℕ} (h : a = b) :
    HEq (fun _ : Fin a => false) (fun _ : Fin b => false) := by
  subst h
  rfl

/-- A sum along an equivalence, for any enumerations of the two types. -/
theorem sum_equiv_any {α β M : Type*} [AddCommMonoid M] {_ : Fintype α} {_ : Fintype β}
    (e : α ≃ β) (f : α → M) (g : β → M) (h : ∀ a, f a = g (e a)) :
    ∑ a, f a = ∑ b, g b :=
  Fintype.sum_equiv e f g h

/-- A product over one type, for any two enumerations of it. -/
theorem prod_congr_any {α M : Type*} [CommMonoid M] {s s' : Fintype α}
    (f g : α → M) (h : ∀ a, f a = g a) :
    (@Finset.prod α M _ (@Finset.univ α s) f) = @Finset.prod α M _ (@Finset.univ α s') g := by
  obtain rfl : s = s' := Subsingleton.elim _ _
  exact Finset.prod_congr rfl fun a _ => h a

/-- The balanced pieces of two equal bundles agree when their strings agree. -/
theorem bundlePieces_heq {h q : ℕ} {thick thick' : Fin h → ℕ} (ht : thick = thick')
    (hq hq' : 0 < q) {x : (j : Fin h) → BitString (thick j)}
    {x' : (j : Fin h) → BitString (thick' j)} (hx : ∀ j, HEq (x j) (x' j)) (i : Fin q) :
    HEq (bundlePieces thick hq x i) (bundlePieces thick' hq' x' i) := by
  subst ht
  obtain rfl : x = x' := funext fun j => eq_of_heq (hx j)
  rfl

/-- Reassembled balanced slices of equal widths agree when their slices agree. -/
theorem balancedSlices_heq {W W' k : ℕ} (hW : W = W') (hk : 0 < k)
    {f : (j : Fin k) → BitString (Fin.balancedBlockSize W k j)}
    {f' : (j : Fin k) → BitString (Fin.balancedBlockSize W' k j)} (hf : ∀ j, HEq (f j) (f' j)) :
    HEq ((sliceAtWidth _ (Fin.sum_balancedBlockSize W hk)).symm f)
      ((sliceAtWidth _ (Fin.sum_balancedBlockSize W' hk)).symm f') := by
  subst hW
  obtain rfl : f = f' := funext fun j => eq_of_heq (hf j)
  rfl

namespace Geometry

variable {X T L : Type} {d : ℕ} [AddGroup T] {G : Geometry X T L d}

theorem place_incidentDart (first : Bool) (u : OldPosition X T L d) (i : Fin d) :
    G.place first (incidentDart u i) = G.relocate first u := by
  obtain ⟨x, lane⟩ := u
  rfl

/-- The widths read by the old tensors owned by a position: those of the darts that start or
end at an owned old position. -/
def WidthsAgreeAt (first : Bool) (v : Position X T L) (w w' : Dart X T L d → ℕ) : Prop :=
  ∀ e, G.place first e = v ∨ G.place first (G.move e) = v → w e = w' e

/-- Transport the old arguments of an owned position. -/
def oldArgsEquiv {first : Bool} {v : Position X T L} {w w' : Dart X T L d → ℕ}
    (hw : G.WidthsAgreeAt first v w w') (u : {u // G.relocate first u = v}) :
    G.OldArgs w u.val ≃ G.OldArgs w' u.val :=
  (Equiv.piCongrRight fun i => castBits
      (hw _ (Or.inl ((G.place_incidentDart first u.val i).trans u.property)))).prodCongr
    (Equiv.piCongrRight fun i => castBits (hw _ (Or.inr (by
      rw [Equiv.apply_symm_apply]
      exact (G.place_incidentDart first u.val i).trans u.property))))

/-- Transport the old arguments of all positions owned by one position. -/
def fiberArgsEquiv {first : Bool} {v : Position X T L} {w w' : Dart X T L d → ℕ}
    (hw : G.WidthsAgreeAt first v w w') : G.FiberArgs w first v ≃ G.FiberArgs w' first v :=
  Equiv.piCongrRight fun u => oldArgsEquiv hw u

/-- Transport the private strings of the motif sites at one position. -/
def localPrivateEquiv {first : Bool} {v : Position X T L} {width width' : G.Motif → Supply → ℕ}
    (hwidth : ∀ m s, G.roleSite first m s = v → width m = width' m) :
    G.LocalPrivateFields first width v ≃ G.LocalPrivateFields first width' v :=
  Equiv.piCongrRight fun a => Equiv.piCongrRight fun e =>
    castBits (congrFun (hwidth a.val.1 a.val.2 a.property) e.val)

theorem rec_heq {α : Sort*} {β : α → Sort*} {a b : α} (h : a = b) (x : β a) :
    HEq (h ▸ x) x := by
  subst h
  rfl

/-- **Width-local exterior fields.** The exterior field of a party read at a position depends
only on the widths and old half-wires of the darts at that position. -/
theorem exterior_heq_at (O : G.BundleOrder) (hd : 0 < d) (first : Bool)
    {w w' : Dart X T L d → ℕ}
    (src : (e : Dart X T L d) → BitString (w e))
    (dst : (z : Dart X T L d) → BitString (w (G.move.symm z)))
    (src' : (e : Dart X T L d) → BitString (w' e))
    (dst' : (z : Dart X T L d) → BitString (w' (G.move.symm z)))
    (b : Bundle X T L d) (i : Fin (3 * quarter d)) (p : Party) {v : Position X T L}
    (hv : G.roleSite first (O.motif b i).val (site first p) = v)
    (hw : G.WidthsAgreeAt first v w w')
    (hs : ∀ e, G.place first e = v → HEq (src e) (src' e))
    (ht : ∀ z, G.place first z = v → HEq (dst z) (dst' z)) :
    HEq (O.exterior w hd src dst b i p) (O.exterior w' hd src' dst' b i p) := by
  let m := (O.motif b i).val
  have hin (e) (h : G.place first (G.move e) = v) :
      HEq (G.move.symm_apply_apply e ▸ dst (G.move e) : BitString (w e))
        (G.move.symm_apply_apply e ▸ dst' (G.move e) : BitString (w' e)) :=
    (rec_heq (β := fun x => BitString (w x)) (G.move.symm_apply_apply e) _).trans
      ((ht _ h).trans (rec_heq (β := fun x => BitString (w' x)) _ _).symm)
  have heavy (side : Bool) (hp : p = if side then .a else .b) (j : Fin (quarter d)) :
      G.place first (if side then O.abArc b j else G.move (O.abArc b j)) = v :=
    (place_heavyEnd O first side b j).trans ((roleSite_AB O first side b i).symm.trans
      (hp ▸ hv))
  cases p with
  | a =>
    have hab : w ∘ O.abArc b = w' ∘ O.abArc b :=
      funext fun j => hw _ (Or.inl (heavy true rfl j))
    change HEq (bundlePieces (w ∘ O.abArc b) _ (fun j => src (O.abArc b j)) i)
      (bundlePieces (w' ∘ O.abArc b) _ (fun j => src' (O.abArc b j)) i)
    exact bundlePieces_heq hab _ _ (fun j => hs _ (heavy true rfl j)) i
  | b =>
    have hab : w ∘ O.abArc b = w' ∘ O.abArc b :=
      funext fun j => hw _ (Or.inr (heavy false rfl j))
    change HEq (bundlePieces (w ∘ O.abArc b) _
        (fun j => (G.move.symm_apply_apply (O.abArc b j) ▸ dst (G.move (O.abArc b j)) :
          BitString (w (O.abArc b j)))) i)
      (bundlePieces (w' ∘ O.abArc b) _
        (fun j => (G.move.symm_apply_apply (O.abArc b j) ▸ dst' (G.move (O.abArc b j)) :
          BitString (w' (O.abArc b j)))) i)
    exact bundlePieces_heq hab _ _ (fun j => hin _ (heavy false rfl j)) i
  | c =>
    change HEq (if G.thick m.val then (G.move.symm_apply_apply m.val ▸ dst (G.move m.val) :
        BitString (w m.val)) else src m.val)
      (if G.thick m.val then (G.move.symm_apply_apply m.val ▸ dst' (G.move m.val) :
        BitString (w' m.val)) else src' m.val)
    have hc : G.place first (G.thinEnd m) = v := (G.place_thinEnd first m).trans hv
    cases h : G.thick m.val
    · exact hs _ (by simpa [thinEnd, h] using hc)
    · exact hin _ (by simpa [thinEnd, h] using hc)
  | d =>
    change HEq (if G.thick m.val then src m.val else
        (G.move.symm_apply_apply m.val ▸ dst (G.move m.val) : BitString (w m.val)))
      (if G.thick m.val then src' m.val else
        (G.move.symm_apply_apply m.val ▸ dst' (G.move m.val) : BitString (w' m.val)))
    have hd' : G.place first (G.otherEnd m) = v := hv
    cases h : G.thick m.val
    · exact hin _ (by simpa [otherEnd, h] using hd')
    · exact hs _ (by simpa [otherEnd, h] using hd')
  | m => exact HEq.rfl
  | n => exact HEq.rfl

/-- **Width-local exterior fields of a motif.** -/
theorem fieldsAt_heq (O : G.BundleOrder) (hd : 0 < d) (first : Bool)
    {w w' : Dart X T L d → ℕ}
    (src : (e : Dart X T L d) → BitString (w e))
    (dst : (z : Dart X T L d) → BitString (w (G.move.symm z)))
    (src' : (e : Dart X T L d) → BitString (w' e))
    (dst' : (z : Dart X T L d) → BitString (w' (G.move.symm z)))
    (m : G.Motif) (p : Party) {v : Position X T L}
    (hv : G.roleSite first m (site first p) = v) (hw : G.WidthsAgreeAt first v w w')
    (hs : ∀ e, G.place first e = v → HEq (src e) (src' e))
    (ht : ∀ z, G.place first z = v → HEq (dst z) (dst' z)) :
    HEq (O.fieldsAt w hd src dst m p) (O.fieldsAt w' hd src' dst' m p) := by
  let bi := O.motifOrder.symm m
  have hm : (O.motif bi.1 bi.2).val = m := O.motifOrder.apply_symm_apply m
  exact exterior_heq_at O hd first src dst src' dst' bi.1 bi.2 p (by rw [hm]; exact hv) hw hs ht

variable [DecidableEq X] [DecidableEq T] [DecidableEq L]

/-- The outgoing half-wires at an owned old position are transported with the arguments. -/
theorem srcField_extend_heq {first : Bool} {v : Position X T L} {w w' : Dart X T L d → ℕ}
    (hw : G.WidthsAgreeAt first v w w') (a : G.FiberArgs w first v) (e : Dart X T L d)
    (he : G.place first e = v) :
    HEq (srcField (extendArgs a) e) (srcField (extendArgs (fiberArgsEquiv hw a)) e) := by
  obtain ⟨⟨x, i⟩, lane⟩ := e
  have h : G.relocate first (x, lane) = v := he
  change HEq ((extendArgs a (x, lane)).1 i) ((extendArgs (fiberArgsEquiv hw a) (x, lane)).1 i)
  unfold extendArgs
  simp only [h, ↓reduceDIte]
  exact (cast_heq _ _).symm

/-- The incoming half-wires at an owned old position are transported with the arguments. -/
theorem dstField_extend_heq {first : Bool} {v : Position X T L} {w w' : Dart X T L d → ℕ}
    (hw : G.WidthsAgreeAt first v w w') (a : G.FiberArgs w first v) (z : Dart X T L d)
    (hz : G.place first z = v) :
    HEq (dstField (extendArgs a) z) (dstField (extendArgs (fiberArgsEquiv hw a)) z) := by
  obtain ⟨⟨x, i⟩, lane⟩ := z
  have h : G.relocate first (x, lane) = v := hz
  change HEq ((extendArgs a (x, lane)).2 i) ((extendArgs (fiberArgsEquiv hw a) (x, lane)).2 i)
  unfold extendArgs
  simp only [h, ↓reduceDIte]
  exact (cast_heq _ _).symm

omit [AddGroup T] [DecidableEq X] [DecidableEq T] [DecidableEq L] in
/-- The shared strings of one motif read only the slots of that motif and its widths. -/
theorem sharedSlotEquiv_symm_heq {first : Bool} {out : ℕ} {width width' : G.Motif → Supply → ℕ}
    (pos : ∀ e : Shared first, 0 < keptCount d out first e) (m : G.Motif)
    (hm : width m = width' m)
    (bits : (a : G.PaddedSlot first out) → BitString (G.paddedWidth width a))
    (bits' : (a : G.PaddedSlot first out) → BitString (G.paddedWidth width' a))
    (hb : ∀ e (j : Fin (keptCount d out first e)), HEq (bits (.inl ⟨e, m, j⟩))
      (bits' (.inl ⟨e, m, j⟩)))
    (e : Shared first) :
    HEq ((G.sharedSlotEquiv width pos).symm bits m e)
      ((G.sharedSlotEquiv width' pos).symm bits' m e) :=
  balancedSlices_heq (congrFun hm e.val) (pos e) fun j => hb e.val j

/-- The supply arguments of a local party map read only the incident slots and private strings
of its motif, and the widths of that motif. -/
theorem localMapInput_heq {first : Bool} {out : ℕ} {width width' : G.Motif → Supply → ℕ}
    (pos : ∀ e : Shared first, 0 < keptCount d out first e) (next : Equiv.Perm T)
    (v : Position X T L) (hwidth : ∀ m s, G.roleSite first m s = v → width m = width' m)
    (z : (a : G.IncidentSlots (first := first) (out := out) next v) →
      BitString (G.paddedWidth width a.val))
    (z' : (a : G.IncidentSlots (first := first) (out := out) next v) →
      BitString (G.paddedWidth width' a.val))
    (hz : ∀ a, HEq (z a) (z' a)) (y : G.LocalPrivateFields first width v)
    (m : G.LocalMap first v) (e : Incident m.party) :
    HEq (G.localMapInput width pos next v z y m e)
      (G.localMapInput width' pos next v z' (localPrivateEquiv hwidth y) m e) := by
  obtain ⟨⟨⟨mo, s⟩, hs⟩, ⟨p, hp⟩⟩ := m
  dsimp only at hp
  subst hp
  have hmo := hwidth mo _ hs
  unfold localMapInput
  dsimp only
  unfold readFields
  by_cases h : firstGroup e.val = first
  · simp only [h, ↓reduceDIte]
    exact (cast_heq _ _).symm
  · simp only [h, ↓reduceDIte]
    refine sharedSlotEquiv_symm_heq pos mo hmo _ _ (fun e j => ?_) ⟨e.val, h⟩
    by_cases hi : G.paddedEnd next first true (.inl ⟨e, mo, j⟩) = v ∨
      G.paddedEnd next first false (.inl ⟨e, mo, j⟩) = v
    · simp only [hi, ↓reduceDIte]
      exact hz _
    · simp only [hi, ↓reduceDIte]
      refine zeroBits_heq ?_
      change Fin.balancedBlockSize (width mo e) _ j = Fin.balancedBlockSize (width' mo e) _ j
      rw [hmo]

/-- The old tensor reads its transported arguments on its own incident darts. -/
theorem oldAssignment_heq {first : Bool} {v : Position X T L} {w w' : Dart X T L d → ℕ}
    (hw : G.WidthsAgreeAt first v w w') (u : {u // G.relocate first u = v})
    (a : G.OldArgs w u.val) (e : Dart X T L d)
    (he : oldPosition e = u.val ∨ oldPosition (G.move e) = u.val) :
    HEq (G.oldAssignment w u.val a e) (G.oldAssignment w' u.val (oldArgsEquiv hw u a) e) := by
  unfold oldAssignment
  by_cases h₁ : oldPosition e = u.val
  · simp only [h₁, ↓reduceDIte]
    exact (rec_heq (β := fun x => BitString (w x)) _ _).trans
      ((cast_heq _ _).symm.trans (rec_heq (β := fun x => BitString (w' x)) _ _).symm)
  · have h₂ : oldPosition (G.move e) = u.val := he.resolve_left h₁
    simp only [h₁, h₂, ↓reduceDIte]
    exact (rec_heq (β := fun x => BitString (w x)) _ _).trans
      ((cast_heq _ _).symm.trans (rec_heq (β := fun x => BitString (w' x)) _ _).symm)

variable [Fintype X] [Fintype T] [Fintype L] {R : Type} [CommSemiring R]

/-- **One shrinking level, width-local packed tensor.** Two packed tensors at a position
agree if the input widths agree on the darts of the old positions it owns, the motif widths agree
at the motifs with a site at it, the old tensors on the owned positions agree after transporting
their arguments, the party maps at its sites agree on transported arguments, and the incident
slot strings agree. Widths elsewhere may differ. -/
theorem packedTensor_eq_of_widthLocal (O : G.BundleOrder) (hd : 0 < d) {first : Bool}
    {out : ℕ} (pos : ∀ e : Shared first, 0 < keptCount d out first e) (next : Equiv.Perm T)
    {w w' : Dart X T L d → ℕ} {width width' : G.Motif → Supply → ℕ}
    (original : (u : OldPosition X T L d) → G.OldArgs w u → R)
    (original' : (u : OldPosition X T L d) → G.OldArgs w' u → R)
    (F : (m : G.Motif) → (p : Party) → BitString (targetWidth (O.demandAt w m) p) →
      SourceFields (width m) p → R)
    (F' : (m : G.Motif) → (p : Party) → BitString (targetWidth (O.demandAt w' m) p) →
      SourceFields (width' m) p → R) (v : Position X T L)
    (z : (a : G.IncidentSlots (first := first) (out := out) next v) →
      BitString (G.paddedWidth width a.val))
    (z' : (a : G.IncidentSlots (first := first) (out := out) next v) →
      BitString (G.paddedWidth width' a.val))
    (hw : G.WidthsAgreeAt first v w w')
    (hwidth : ∀ m s, G.roleSite first m s = v → width m = width' m)
    (owners : ∀ u (hu : G.relocate first u = v) (a : G.OldArgs w u),
      original u a = original' u (oldArgsEquiv hw ⟨u, hu⟩ a))
    (maps : ∀ m p, G.roleSite first m (site first p) = v → ∀ x x'
      (s : SourceFields (width m) p) (s' : SourceFields (width' m) p),
      HEq x x' → (∀ e, HEq (s e) (s' e)) → F m p x s = F' m p x' s')
    (hz : ∀ a, HEq (z a) (z' a)) :
    packedTensor O w hd width pos next original F v z =
      packedTensor O w' hd width' pos next original' F' v z' := by
  classical
  refine (G.packedTensor_eq_localMaps width pos next v z O w hd original F).trans
    (Eq.trans ?_ (G.packedTensor_eq_localMaps width' pos next v z' O w' hd original' F').symm)
  unfold contractLocalFactors
  refine sum_equiv_any (fiberArgsEquiv hw) _ _ fun a =>
    sum_equiv_any (localPrivateEquiv hwidth) _ _ fun y => ?_
  refine congrArg₂ (· * ·) (prod_congr_any _ _ fun u => ?_) (prod_congr_any _ _ fun m => ?_)
  · exact owners u.val u.property (a u)
  · beta_reduce
    unfold partyMaps
    exact maps m.motif m.party m.roleSite_eq _ _ _ _
      (fieldsAt_heq O hd first _ _ _ _ m.motif m.party m.roleSite_eq hw
        (srcField_extend_heq hw a) (dstField_extend_heq hw a))
      (localMapInput_heq pos next v hwidth z z' hz y m)

end Geometry

namespace ShrinkGrid

open Geometry

variable {K : Type} [Field K] (S : ShrinkGrid K)

/-- Grid entries agree when their demand widths, directions, payloads and arguments agree up to
the induced transport. -/
theorem partyEntry_heq {old old' : Demand → ℕ} (ho : old = old') {u u' : ℕ} (hu : u = u')
    {z z' : Demand → Fin (S.resolution + 1)} (hz : z = z')
    (fits : ∀ p, targetWidth old p ≤ ∑ _ : Fin u, targetWidth (fun e => S.power * (z e).val) p)
    (fits' : ∀ p,
      targetWidth old' p ≤ ∑ _ : Fin u', targetWidth (fun e => S.power * (z' e).val) p)
    (c : AdmittedPayload old S.rate S.allowance u S.power (S.shape z).bound)
    (c' : AdmittedPayload old' S.rate S.allowance u' S.power (S.shape z').bound) (hc : HEq c c')
    (p : Party) (x : BitString (targetWidth old p)) (x' : BitString (targetWidth old' p))
    (hx : HEq x x') (input : SourceFields c.width p) (input' : SourceFields c'.width p)
    (hin : HEq input input') :
    S.partyEntry old z fits c.val p x input = S.partyEntry old' z' fits' c'.val p x' input' := by
  subst ho hu hz
  cases hc
  cases hx
  cases hin
  rfl

omit [Field K] in
/-- Payloads that agree up to transport have the same widths. -/
theorem admittedWidth_eq {old old' : Demand → ℕ} (ho : old = old') {u u' : ℕ} (hu : u = u')
    {b b' : ℕ} (hb : b = b') (c : AdmittedPayload old S.rate S.allowance u S.power b)
    (c' : AdmittedPayload old' S.rate S.allowance u' S.power b') (hc : HEq c c') :
    c.width = c'.width := by
  subst ho hu hb
  cases hc
  rfl

variable {X T L : Type} [AddGroup T] {d : ℕ} {G : Geometry X T L d}
    [Fintype X] [Fintype T] [Fintype L] [DecidableEq X] [DecidableEq T] [DecidableEq L]

/-- **One shrinking level, width-local and guess-local.** Take two selected grid terms of one
layout and bundle order. Suppose that at a position `v`
* the input widths agree on the darts of the old positions owned by `v`,
* the demand widths agree at the motifs with a site at `v` (these include the widths of the
  thick bundle of such a motif, whose ends may lie at other positions),
* the input tensors of the owned old positions agree on their incident strings, and
* the selected payloads agree at the motifs with a party site at `v`.
Then the packed tensors at `v` agree on any two assignments that agree on its incident slots. -/
theorem SelectedGridTerm.tensor_eq_of_widthLocal {N N' : G.InputNetwork K} {first : Bool}
    {out : ℕ} {next : Equiv.Perm T} {term : G.PackedTerm N first out next}
    {term' : G.PackedTerm N' first out next}
    (data : S.SelectedGridTerm N term) (data' : S.SelectedGridTerm N' term')
    (horder : term.order = term'.order) (v : Position X T L)
    (hw : G.WidthsAgreeAt first v N.width N'.width)
    (hdemand : ∀ m s, G.roleSite first m s = v →
      term.order.demandAt N.width m = term.order.demandAt N'.width m)
    (owners : ∀ u, G.relocate first u = v → ∀ b b',
      (∀ e, oldPosition e = u ∨ oldPosition (G.move e) = u → HEq (b e) (b' e)) →
        N.tensor u b = N'.tensor u b')
    (choices : ∀ m s, G.roleSite first m s = v → HEq (data.choice m) (data'.choice m))
    (a : (e : G.PaddedSlot first out) → BitString (term.network.width e))
    (a' : (e : G.PaddedSlot first out) → BitString (term'.network.width e))
    (ha : ∀ e, G.paddedEnd next first true e = v ∨ G.paddedEnd next first false e = v →
      HEq (a e) (a' e)) :
    term.network.tensor v a = term'.network.tensor v a' := by
  obtain ⟨o, dp, wd, kp, en⟩ := term
  obtain ⟨o', dp', wd', kp', en'⟩ := term'
  change o = o' at horder
  subst horder
  have hdir (m : G.Motif) (s) (hm : G.roleSite first m s = v) :
      data.direction m = data'.direction m := funext fun e => Fin.ext
    ((data.direction_eq m e).trans ((congrArg (fun old => gridDirection old S.resolution S.power
      e) (hdemand m s hm)).trans (data'.direction_eq m e).symm))
  have hwidth (m : G.Motif) (s) (hm : G.roleSite first m s = v) : wd m = wd' m :=
    (data.width_eq m).trans ((admittedWidth_eq S (hdemand m s hm)
      (congrArg (fun old => gridCopies old S.resolution S.power) (hdemand m s hm))
      (congrArg (fun z => (S.shape z).bound) (hdir m s hm)) _ _ (choices m s hm)).trans
        (data'.width_eq m).symm)
  refine packedTensor_eq_of_widthLocal o dp kp next _ _ en en' v _ _ hw hwidth
    (fun u hu b => owners u hu _ _ fun e he => oldAssignment_heq hw ⟨u, hu⟩ b e he)
    (fun m p hm x x' s s' hx hs => ?_) (fun e => ha e.val e.property)
  refine (data.entry_eq m p x s).trans (Eq.trans ?_ (data'.entry_eq m p x' s').symm)
  have hd := hdemand m _ hm
  refine S.partyEntry_heq hd (congrArg (fun old => gridCopies old S.resolution S.power) hd)
    (hdir m _ hm) _ _ _ _ (choices m _ hm) p x x' hx _ _ ?_
  refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
  exact Function.hfunext rfl fun e e' same => by
    cases same
    exact hs e

end ShrinkGrid

end Cslib.Circuits.Frontier.ShrinkPacking
