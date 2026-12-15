/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryConeLocality
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryConeLocalityWidths
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySelectedFiberCharge

/-!
# Local agreement of numbered networks through one block

Two networks on one graph agree at a vertex when their tensors there have equal values on any
two assignments that agree on its incident strings, up to the transport of widths. This
relation passes through every numbering. Hence the width-local shrinking lemma holds for the
numbered output of a shrinking step: the output tensor at a numbered position depends only on
the input tensors at the positions it owns and the local data of the step there. The same holds
through all shrinking levels of a selected summand, for a refresh with possibly different old
widths outside the region of a port, and so for one whole selected block.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

namespace WidthNetwork

variable {V E V' E' K : Type} {src dst : E → V}

/-- Two networks on one graph agree at a vertex: their tensors there have equal values on any
two assignments that agree on its incident strings, up to the transport of widths. -/
def AgreeAt (M M' : WidthNetwork src dst K) (v : V) : Prop :=
  ∀ a a', (∀ e, src e = v ∨ dst e = v → HEq (a e) (a' e)) → M.tensor v a = M'.tensor v a'

/-- Reading a renumbered assignment returns the original string, up to transport. -/
theorem piCongrLeft'_symm_heq {α β : Type*} (P : α → Type*) (e : α ≃ β)
    (g : (b : β) → P (e.symm b)) (a : α) :
    HEq ((Equiv.piCongrLeft' P e).symm g a) (g (e a)) := by
  rw [Equiv.piCongrLeft'_symm_apply]
  exact eqRec_heq _ _

/-- **Agreement passes through a renumbering.** -/
theorem AgreeAt.reindex {src' dst' : E' → V'} (nodes : V ≃ V') (edges : E ≃ E')
    (hs : ∀ e, src' (edges e) = nodes (src e)) (ht : ∀ e, dst' (edges e) = nodes (dst e))
    {M M' : WidthNetwork src dst K} {v : V'} (h : M.AgreeAt M' (nodes.symm v)) :
    (M.reindex nodes edges hs ht).AgreeAt (M'.reindex nodes edges hs ht) v := by
  intro a a' ha
  refine h _ _ fun e he => ?_
  refine (piCongrLeft'_symm_heq _ _ _ e).trans (HEq.trans ?_ (piCongrLeft'_symm_heq _ _ _ e).symm)
  refine ha (edges e) ?_
  rw [hs e, ht e]
  rcases he with he | he
  · exact Or.inl (by rw [he, Equiv.apply_symm_apply])
  · exact Or.inr (by rw [he, Equiv.apply_symm_apply])

end WidthNetwork

namespace BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout WidthNetwork

variable {K : Type} [Field K] (S : ShrinkGrid K) {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B)

omit [Field K] in
/-- A numbered position owns an old position exactly when the selected geometry relocates it
to the corresponding physical position. -/
theorem place_eq_iff (u : Fin n × BitString (shrinkBits j r))
    (x : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) :
    step.place u = x ↔ step.geometry.relocate step.layout
      ((inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute).nodes u) =
        step.outputNumbering.nodes.symm x :=
  Equiv.eq_symm_apply _ |>.symm

/-- **One numbered shrinking step, locality.** Take two selected grid terms of one step with the
same bundle order. At a numbered output position `x`, write `v` for its physical position.
Suppose the input widths agree on the darts owned by `v`, the demand widths and the selected
payloads agree at the motifs with a site at `v`, and the numbered input networks agree at every
old position owned by `x`. Then the numbered outputs agree at `x`. -/
theorem output_agreeAt {N N' : A.Network K}
    {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
    {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
    (data : S.SelectedGridTerm (step.inputNetwork N) term)
    (data' : S.SelectedGridTerm (step.inputNetwork N') term')
    (horder : term.order = term'.order) (x : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (hw : step.geometry.WidthsAgreeAt step.layout (step.outputNumbering.nodes.symm x)
      (step.inputNetwork N).width (step.inputNetwork N').width)
    (hdemand : ∀ m s,
      step.geometry.roleSite step.layout m s = step.outputNumbering.nodes.symm x →
        term.order.demandAt (step.inputNetwork N).width m =
          term.order.demandAt (step.inputNetwork N').width m)
    (choices : ∀ m s,
      step.geometry.roleSite step.layout m s = step.outputNumbering.nodes.symm x →
        HEq (data.choice m) (data'.choice m))
    (owners : ∀ u, step.place u = x → N.AgreeAt N' u) :
    (step.outputNumbering.network term.network).AgreeAt
      (step.outputNumbering.network term'.network) x := by
  refine AgreeAt.reindex _ _ _ _ fun a a' ha =>
    data.tensor_eq_of_widthLocal S data' horder _ hw hdemand (fun u hu => ?_) choices a a' ha
  let input := inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute
  refine AgreeAt.reindex input.nodes input.edges input.source_eq input.target_eq
    (owners _ ((step.place_eq_iff _ x).mpr ?_))
  rw [Equiv.apply_symm_apply]
  exact hu

/-- The local data of two selected grid terms of one step agree at a numbered output position:
the input widths on the darts it owns, and the demand widths and selected payloads at the
motifs with a site at its physical position. -/
def LocalAgree {N N' : A.Network K}
    {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
    {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
    (data : S.SelectedGridTerm (step.inputNetwork N) term)
    (data' : S.SelectedGridTerm (step.inputNetwork N') term')
    (x : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) : Prop :=
  step.geometry.WidthsAgreeAt step.layout (step.outputNumbering.nodes.symm x)
      (step.inputNetwork N).width (step.inputNetwork N').width ∧
    (∀ m s, step.geometry.roleSite step.layout m s = step.outputNumbering.nodes.symm x →
      term.order.demandAt (step.inputNetwork N).width m =
        term.order.demandAt (step.inputNetwork N').width m) ∧
    ∀ m s, step.geometry.roleSite step.layout m s = step.outputNumbering.nodes.symm x →
      HEq (data.choice m) (data'.choice m)

end BinaryLane.ShrinkVertexStep

namespace BinaryLane.NativeOwnerSchedule.SelectedShrinks

open Geometry SixPartyLayout WidthNetwork

variable {K : Type} [Field K] {S : ShrinkGrid K} {port suffix : ℕ}

/-- Two selected shrinking summands of one placement history agree locally at a terminal
position: at every level, every position in the cone of the terminal position has the same
local data. -/
inductive Agree : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    {hist : ShrinkVertexHistory port suffix js A C} → {N N' : A.Network K} →
    {M M' : C.Network K} → {words words' : PayloadTape (guessRows port suffix js n)} →
    SelectedShrinks S port suffix hist N M words →
    SelectedShrinks S port suffix hist N' M' words' →
    Fin (beforeRefresh js n) × BitString (port + suffix) → Prop
  /-- Without shrinking levels there is nothing to compare. -/
  | nil {n : ℕ} {A : Level n (2 ^ port) (port + suffix)} (N N' : A.Network K)
      (words words' : PayloadTape 0) (x : Fin n × BitString (port + suffix)) :
      Agree (.nil N words) (.nil N' words') x
  /-- The first level agrees on the cone and the remaining levels agree. -/
  | cons {n j : ℕ} {js : List ℕ}
      {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
      {C : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}
      {step : ShrinkVertexStep A B} {rest : ShrinkVertexHistory port suffix js B C}
      {N N' : A.Network K} {M M' : C.Network K}
      {words words' : PayloadTape (guessRows port suffix (j :: js) n)}
      {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ js.headD port)
        (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
      {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout (2 ^ js.headD port)
        (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
      {order : term.order = ShrinkVertexStep.relativeBundleOrder step.geometry}
      {order' : term'.order = ShrinkVertexStep.relativeBundleOrder step.geometry}
      {layout : step.layout = cheaperLayout term.width}
      {layout' : step.layout = cheaperLayout term'.width}
      {grid : S.SelectedGridTerm (step.inputNetwork N) term}
      {grid' : S.SelectedGridTerm (step.inputNetwork N') term'}
      {stored : ∀ (i : Fin (ShrinkVertexStep.bundleCount n j (laneBits port suffix js) *
          (3 * quarter (2 ^ j)))) e,
        ((grid.choice (step.motifAt i)).val e).val =
          words (Fin.castAdd (guessRows port suffix js _) i) (NativeAdmission.supplyOrder.symm e)}
      {stored' : ∀ (i : Fin (ShrinkVertexStep.bundleCount n j (laneBits port suffix js) *
          (3 * quarter (2 ^ j)))) e,
        ((grid'.choice (step.motifAt i)).val e).val =
          words' (Fin.castAdd (guessRows port suffix js _) i) (NativeAdmission.supplyOrder.symm e)}
      {later : SelectedShrinks S port suffix rest (step.outputNumbering.network term.network) M
        (words ∘ Fin.natAdd (ShrinkVertexStep.bundleCount n j (laneBits port suffix js) *
          (3 * quarter (2 ^ j))))}
      {later' : SelectedShrinks S port suffix rest (step.outputNumbering.network term'.network)
        M' (words' ∘ Fin.natAdd (ShrinkVertexStep.bundleCount n j (laneBits port suffix js) *
          (3 * quarter (2 ^ j))))}
      {x : Fin (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) × BitString (port + suffix)}
      (here : ∀ y, rest.place y = x → step.LocalAgree S grid grid' y)
      (tail : Agree later later' x) :
      Agree (.cons term order layout grid stored later)
        (.cons term' order' layout' grid' stored' later') x

/-- **A selected shrinking summand is cone-local.** If two selected summands of one placement
history agree locally at a terminal position, and their input networks agree at every original
position it owns, then their outputs agree at that position. -/
theorem Agree.agreeAt {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {hist : ShrinkVertexHistory port suffix js A C} {N N' : A.Network K} {M M' : C.Network K}
    {words words' : PayloadTape (guessRows port suffix js n)}
    {sh : SelectedShrinks S port suffix hist N M words}
    {sh' : SelectedShrinks S port suffix hist N' M' words'}
    {x : Fin (beforeRefresh js n) × BitString (port + suffix)} (agree : Agree sh sh' x)
    (owners : ∀ u, hist.place u = x → N.AgreeAt N' u) : M.AgreeAt M' x := by
  induction agree with
  | nil N N' words words' x => exact owners x rfl
  | @cons n j js A B C step rest N N' M M' words words' term term' order order' layout layout'
      grid grid' stored stored' later later' x here tail ih =>
    refine ih fun y hy => step.output_agreeAt S grid grid' (order.trans order'.symm) y
      (here y hy).1 (here y hy).2.1 (here y hy).2.2 fun u hu => owners u ?_
    change rest.place (step.place u) = x
    rw [hu]
    exact hy

end BinaryLane.NativeOwnerSchedule.SelectedShrinks

end Cslib.Circuits.Frontier.ShrinkPacking

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan

open Finset PartyTensor RotationMap ShrinkPacking

/-- A cast along an equality of types is heterogeneously equal to its argument. -/
theorem mpr_heq {α β : Sort _} (h : α = β) (b : β) : HEq (Eq.mpr h b) b := by
  subst h
  rfl

/-- Slicing transported strings along equal widths gives transported slices. -/
theorem sliceFields_heq {u : ℕ} {w w' : Fin u → ℕ} (hw : w = w') {x : BitString (∑ i, w i)}
    {x' : BitString (∑ i, w' i)} (hx : HEq x x') (i : Fin u) :
    HEq (SixPartyLayout.sliceFields w x i) (SixPartyLayout.sliceFields w' x' i) := by
  subst hw
  cases hx
  rfl

/-- Destination segments of transported strings along equal widths are transported. -/
theorem destinationSegment_heq {u : ℕ} {J : Type} (arrival : Fin u ≃ J) {w w' : Fin u → ℕ}
    (hw : w = w') {x : BitString (∑ i, w i)} {x' : BitString (∑ i, w' i)} (hx : HEq x x')
    (j : J) : HEq (destinationSegment arrival w x j) (destinationSegment arrival w' x' j) := by
  subst hw
  cases hx
  rfl

variable {X : Type} {n : ℕ}

/-- The widths of the darts at the region of a port: the old darts leaving and entering its old
vertex. -/
def RegionWidthsAgree (P P' : BundlePlan X n) (x : X) : Prop :=
  ∀ k j, P.width (x, k) j = P'.width (x, k) j ∧
    P.width (P.base.symm (x, k)) j = P'.width (P.base.symm (x, k)) j

/-- The exterior ends of a port read only the widths of its region. -/
theorem localEnds_heq {P P' : BundlePlan X n} (hbase : P.base = P'.base)
    (harr : P.arrival = P'.arrival) (v : X × Fin n) (hw : RegionWidthsAgree P P' v.1)
    (h : P.Half v) (h' : P'.Half v) (h₁ : ∀ k, HEq (h.1 k) (h'.1 k))
    (h₂ : ∀ k, HEq (h.2 k) (h'.2 k))
    (out : BitString (∑ j, P.width v j)) (out' : BitString (∑ j, P'.width v j))
    (hout : HEq out out')
    (inc : BitString (∑ j, P.width (P.base.symm v) j))
    (inc' : BitString (∑ j, P'.width (P'.base.symm v) j)) (hinc : HEq inc inc')
    (e : RefreshTie (Fin n)) (l) :
    HEq (P.localEnds v h out inc e l) (P'.localEnds v h' out' inc' e l) := by
  obtain ⟨b, a, w⟩ := P
  obtain ⟨b', a', w'⟩ := P'
  change b = b' at hbase
  change a = a' at harr
  subst hbase harr
  obtain ⟨t, j, k⟩ := e
  by_cases hl : l.val = 0
  · have hj : j = v.2 := by simpa [hl, tieSrc] using l.property
    subst hj
    unfold localEnds
    simp only [hl, dite_true]
    by_cases ht : t = 0
    · simp only [ht, dite_true]
      exact (mpr_heq _ _).trans ((h₁ k).trans (mpr_heq _ _).symm)
    · simp only [ht, dite_false]
      exact (mpr_heq _ _).trans ((h₂ k).trans (mpr_heq _ _).symm)
  · have hl' : l.val = 1 := Fin.eq_one_of_ne_zero l.val hl
    have hk : k = v.2 := by simpa [hl', tieDst] using l.property
    subst hk
    unfold localEnds
    simp only [hl, dite_false]
    by_cases ht : t = 0
    · simp only [ht, dite_true]
      refine (mpr_heq _ _).trans (HEq.trans ?_ (mpr_heq _ _).symm)
      exact sliceFields_heq (funext fun j => (hw v.2 j).1) hout j
    · simp only [ht, dite_false]
      refine (mpr_heq _ _).trans (HEq.trans ?_ (mpr_heq _ _).symm)
      exact destinationSegment_heq _ (funext fun j => (hw v.2 j).2) hinc j

/-- Transport the old half-wires of a port along the widths of its region. -/
def halfEquiv {P P' : BundlePlan X n} {v : X × Fin n} (hbase : P.base = P'.base)
    (harr : P.arrival = P'.arrival) (hw : RegionWidthsAgree P P' v.1) : P.Half v ≃ P'.Half v :=
  (Equiv.piCongrRight fun k => castBits (hw k v.2).1).prodCongr
    (Equiv.piCongrRight fun k => castBits (by rw [← hbase, ← harr]; exact (hw k _).2))

variable [DecidableEq X]

/-- The old assignment of a port is transported on its incident darts. -/
theorem oldAssignment_heq {P P' : BundlePlan X n} (hbase : P.base = P'.base)
    (harr : P.arrival = P'.arrival) (v : X × Fin n) (hw : RegionWidthsAgree P P' v.1)
    (h : P.Half v) (a : (X × Fin n) × Fin n)
    (ha : oldSite a = v ∨ oldTarget P.base P.arrival a = v) :
    HEq (P.oldAssignment v h a) (P'.oldAssignment v (halfEquiv hbase harr hw h) a) := by
  obtain ⟨b, ar, w⟩ := P
  obtain ⟨b', ar', w'⟩ := P'
  change b = b' at hbase
  change ar = ar' at harr
  subst hbase harr
  obtain ⟨⟨x, k⟩, j⟩ := a
  unfold oldAssignment
  dsimp only
  by_cases h₁ : v = oldSite ((x, k), j)
  · simp only [h₁, ↓reduceDIte]
    subst h₁
    exact (cast_heq _ _).symm
  · have h₂ : v = oldTarget b ar ((x, k), j) := (ha.resolve_left (Ne.symm h₁)).symm
    simp only [h₁, ↓reduceDIte]
    simp only [h₂, ↓reduceDIte]
    subst h₂
    refine (cast_heq _ _).trans ((cast_heq _ _).trans (HEq.trans ?_
      ((cast_heq _ _).trans (cast_heq _ _)).symm))
    exact (cast_heq _ _).symm

variable {D K : Type} [Field K] {pad : ℕ} {G : RotationMap (Fin n) D}

omit [DecidableEq X] [Field K] in
/-- Template values agree when the templates, the old block widths, and the expander arguments
agree up to transport. -/
theorem templateValue_heq [CommSemiring K] {old old' : RefreshTie (Fin n) → ℕ} (ho : old = old')
    {a a' : Fin n × D → ℕ} (ha : a = a') {T : G.PortTemplate old a K}
    {T' : G.PortTemplate old' a' K} (hT : HEq T T') (p : Fin n)
    {ext : WireEnds tieSrc tieDst old p} {ext' : WireEnds tieSrc tieDst old' p}
    (he : HEq ext ext') {z : (e : G.PortArcs p) → BitString (a e.val)}
    {z' : (e : G.PortArcs p) → BitString (a' e.val)} (hz : HEq z z') :
    T.parameters.value (T.select p ext z) = T'.parameters.value (T'.select p ext' z') := by
  subst ho ha
  cases hT
  cases he
  cases hz
  rfl

omit [DecidableEq X] in
/-- The old block widths of a region read only the widths of its region. -/
theorem blockWidth_eq {P P' : BundlePlan X n} (hbase : P.base = P'.base)
    (harr : P.arrival = P'.arrival) {x : X} (hw : RegionWidthsAgree P P' x) :
    P.blockWidth x = P'.blockWidth x := by
  obtain ⟨b, a, w⟩ := P
  obtain ⟨b', a', w'⟩ := P'
  change b = b' at hbase
  change a = a' at harr
  subst hbase harr
  funext e
  obtain ⟨s, j, k⟩ := e
  simp only [blockWidth]
  split
  · exact (hw k j).1
  · exact (hw k _).2

/-- **One refresh, width-local.** Two refreshes with the same bundle pairing, possibly different
old widths and different selected terms, give the same restored tensor at a port when they agree
on the widths of its region, on its template and expander widths, on the old tensor at the port
(up to transport of its incident fields), and on the incident slots. -/
theorem PortTerm.network_tensor_eq_of_widthLocal {P P' : BundlePlan X n}
    (hbase : P.base = P'.base) (harr : P.arrival = P'.arrival)
    (t : P.PortTerm (G := G) (K := K)) (t' : P'.PortTerm (G := G) (K := K))
    (tensor : (X × Fin n) → ((a : (X × Fin n) × Fin n) → BitString (P.width a.1 a.2)) → K)
    (tensor' : (X × Fin n) → ((a : (X × Fin n) × Fin n) → BitString (P'.width a.1 a.2)) → K)
    (v : X × Fin n) (hw : RegionWidthsAgree P P' v.1) (hwidth : t.width v.1 = t'.width v.1)
    (htemplate : HEq (t.template v.1) (t'.template v.1))
    (hold : ∀ a a', (∀ e, oldSite e = v ∨ oldTarget P.base P.arrival e = v →
      HEq (a e) (a' e)) → tensor v a = tensor' v a')
    (b : (e : (X × Fin n) × Slot D pad) → BitString ((t.network (pad := pad) tensor).width e))
    (b' : (e : (X × Fin n) × Slot D pad) → BitString ((t'.network (pad := pad) tensor').width e))
    (hb : ∀ e, e.1 = v ∨ (PortRefresh.route P.base G (finRotate n) pad e).1 = v →
      HEq (b e) (b' e)) :
    (t.network tensor).tensor v b = (t'.network tensor').tensor v b' := by
  have hblock := blockWidth_eq hbase harr hw
  obtain ⟨bs, ar, w⟩ := P
  obtain ⟨bs', ar', w'⟩ := P'
  change bs = bs' at hbase
  change ar = ar' at harr
  subst hbase harr
  change t.evaluateWith v (t.arguments v b) (oldCoefficient _ tensor v) =
    t'.evaluateWith v (t'.arguments v b') (oldCoefficient _ tensor' v)
  have e₀ : bs = bs := rfl
  have e₁ : ar = ar := rfl
  refine sum_equiv_any (halfEquiv (P := ⟨bs, ar, w⟩) (P' := ⟨bs, ar, w'⟩) e₀ e₁ hw) _ _
    fun h => ?_
  refine congrArg₂ (· * ·) (hold _ _ fun e he =>
    oldAssignment_heq (P := ⟨bs, ar, w⟩) (P' := ⟨bs, ar, w'⟩) e₀ e₁ v hw h e he) ?_
  obtain ⟨x, j⟩ := v
  refine (t.entry_eq _ _ _).trans (Eq.trans ?_ (t'.entry_eq _ _ _).symm)
  refine templateValue_heq hblock hwidth htemplate j ?_ ?_
  · refine Function.hfunext rfl fun e e' same => ?_
    cases same
    refine Function.hfunext rfl fun l l' same => ?_
    cases same
    exact localEnds_heq (P := ⟨bs, ar, w⟩) (P' := ⟨bs, ar, w'⟩) e₀ e₁ (x, j) hw h
        (halfEquiv (P := ⟨bs, ar, w⟩) (P' := ⟨bs, ar, w'⟩) e₀ e₁ hw h)
        (fun k => (cast_heq _ (h.1 k)).symm)
        (fun k => (cast_heq _ (h.2 k)).symm) (b ((x, j), .inl ())) (b' ((x, j), .inl ()))
        (hb ((x, j), .inl ()) (Or.inl rfl)) (b (bs.symm (x, j), .inl ()))
        (b' (bs.symm (x, j), .inl ()))
        (hb (bs.symm (x, j), .inl ()) (Or.inr (bs.apply_symm_apply (x, j)))) e l
  · refine Function.hfunext rfl fun a a' same => ?_
    cases same
    exact hb _ (a.property.imp (congrArg (x, ·)) (congrArg (x, ·)))

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open PortRefresh RotationMap WidthNetwork

variable {K D : Type} [Field K] {n p r d₀ pad : ℕ}
  (L : Level n (2 ^ p) (p + r)) {ports : RotationMap (Fin (2 ^ p)) D} (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)

/-- **One numbered refresh, locality.** At a numbered restored position `x`, whose port is
`y`, two selected refresh terms on two incoming networks give agreeing restored networks when
the incoming widths of the region of `y` agree, the expander widths and templates of that
region agree, and the incoming networks agree at the original position of `x`. -/
theorem termNetwork_agreeAt {N N' : L.Network K} (t : (plan L N).PortTerm (G := ports) (K := K))
    (t' : (plan L N').PortTerm (G := ports) (K := K)) (x : Fin (n * 2 ^ p) × BitString r)
    (hw : BundlePlan.RegionWidthsAgree (plan L N) (plan L N')
      ((output L ports hn nl slots).nodes.symm x).1)
    (hwidth : t.width ((output L ports hn nl slots).nodes.symm x).1 =
      t'.width ((output L ports hn nl slots).nodes.symm x).1)
    (htemplate : HEq (t.template ((output L ports hn nl slots).nodes.symm x).1)
      (t'.template ((output L ports hn nl slots).nodes.symm x).1))
    (hold : N.AgreeAt N' ((vertices L ports hn nl slots).symm x)) :
    (termNetwork L N hn nl slots t).AgreeAt (termNetwork L N' hn nl slots t') x := by
  have hin : ((input L).network N).AgreeAt ((input L).network N')
      ((output L ports hn nl slots).nodes.symm x) :=
    AgreeAt.reindex _ _ (input L).source_eq (input L).target_eq hold
  refine AgreeAt.reindex _ _ (output L ports hn nl slots).source_eq
    (output L ports hn nl slots).target_eq fun b b' hb => ?_
  let := Classical.decEq (Fin n × BitString r)
  exact BundlePlan.PortTerm.network_tensor_eq_of_widthLocal (P := plan L N) (P' := plan L N')
    rfl rfl t t' _ _ _ hw hwidth htemplate (fun a a' ha => hin _ _ ha) b b' hb

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open WidthNetwork

/-- Agreement passes to networks equal to agreeing networks on an equal level. -/
theorem Level.agreeAt_of_heq {K : Type} {n d r : ℕ} {F₀ F : Level n d r} (h : F₀ = F)
    {T T' : F₀.Network K} {M M' : F.Network K} (hM : HEq M T) (hM' : HEq M' T')
    {x : Fin n × BitString r} (hT : T.AgreeAt T' x) : M.AgreeAt M' x := by
  subst h
  cases hM
  cases hM'
  exact hT

namespace BlockTables

open NativeOwnerSchedule RefreshNumbering

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}

/-- The pre-refresh port of a numbered restored position of a placed block. -/
def refreshPort {n r : ℕ} {hn : 2 ≤ 2 ^ B.port} {nl : ∀ v i, B.graph.neighbor v i ≠ v}
    {L : Level n B.degree (laneBits B.port r B.degrees)} {F : Level (B.nextBases n) B.degree r}
    (place : BlockVertexHistory B.graph hn nl B.slots B.degrees L F)
    (x : Fin (B.nextBases n) × BitString r) :
    (Fin (beforeRefresh B.degrees n) × BitString r) × Fin (2 ^ B.port) :=
  (RefreshNumbering.output place.middle B.graph hn nl B.slots).nodes.symm x

/-- **One block, locality.** Take two selected summands of one placed block, each with its
selected shrinking summand. At a numbered restored position `x`, with port `y` on the
pre-refresh graph, the two outputs agree when the two shrinking summands agree locally at the
pre-refresh position of `x`, the pre-refresh widths of the region of `y` and the refresh
templates and expander widths of that region agree, and the inputs agree at every original
position that the block places at `x`. -/
theorem BlockSelection.agreeAt {v : B.Valid} {n r : ℕ}
    {L : Level n B.degree (laneBits B.port r B.degrees)} {F : Level (B.nextBases n) B.degree r}
    {place : BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L F}
    {N N' : L.Network K} {M M' : F.Network K}
    (c : B.BlockSelection v place N M) (c' : B.BlockSelection v place N' M')
    {sh : SelectedShrinks B.grid B.port r place.shrinking N c.middle c.tape}
    {sh' : SelectedShrinks B.grid B.port r place.shrinking N' c'.middle c'.tape}
    (x : Fin (B.nextBases n) × BitString r)
    (agree : sh.Agree sh'
      ((vertices place.middle B.graph v.portOrder v.loopless B.slots).symm x))
    (hw : PortRefresh.BundlePlan.RegionWidthsAgree (plan place.middle c.middle)
      (plan place.middle c'.middle) (refreshPort place x).1)
    (hwidth : c.term.width (refreshPort place x).1 = c'.term.width (refreshPort place x).1)
    (htemplate : HEq (c.term.template (refreshPort place x).1)
      (c'.term.template (refreshPort place x).1))
    (owners : ∀ u, place.place u = x → N.AgreeAt N' u) : M.AgreeAt M' x := by
  have hmid := agree.agreeAt fun u hu => owners u (by
    change vertices place.middle B.graph v.portOrder v.loopless B.slots
      (place.shrinking.place u) = x
    rw [hu]
    exact Equiv.apply_symm_apply _ x)
  exact Level.agreeAt_of_heq place.restored c.output c'.output
    (termNetwork_agreeAt place.middle _ _ _ c.term c'.term x hw hwidth htemplate hmid)

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
