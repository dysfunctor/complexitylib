/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryConeLocalityBlocks
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChronologicalIteration

/-!
# The local data of one stage, from widths on a halo and from the selection words

The local agreement of a shrinking step at a position needs equal input widths on its halo:
the darts with an end at the position, together with the demand darts of every motif with a
site there. The demand darts of a motif are the thick wires of its bundle, whose ends may lie
elsewhere, and its own CD wire. The selected payloads at these motifs are their stored words.

Output widths are local too. A numbered output dart of a shrinking step has the width of the
selected supply field of the motif owning its slot, which is fixed by the demand and the payload
of that motif. A restored dart has the width of the external bundle at its port or of an
expander arc of its region. The template and the expander widths of a region are fixed by the
pre-refresh widths of the region and the refresh word of the region.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open SixPartyLayout

namespace Geometry.BundleOrder

variable {X T L : Type} {d : ℕ} [AddGroup T] {G : Geometry X T L d} (O : G.BundleOrder)

/-- The old darts whose widths enter the demand of a motif: the thick wires of its bundle and
its own CD wire. -/
def DemandDart (m : G.Motif) (e : Dart X T L d) : Prop :=
  (∃ i, e = O.abArc (O.motifOrder.symm m).1 i) ∨
    e = O.cdArc (O.motifOrder.symm m).1 (O.motifOrder.symm m).2

/-- The demand of a motif reads the widths only on its demand darts. -/
theorem demandAt_congr {w w' : Dart X T L d → ℕ} (m : G.Motif)
    (h : ∀ e, O.DemandDart m e → w e = w' e) : O.demandAt w m = O.demandAt w' m := by
  funext p
  cases p
  · simp only [demandAt, demandWidths, pairWidth, Function.comp_apply]
    exact congrArg (fun s => Fin.balancedBlockSize s _ _)
      (Finset.sum_congr rfl fun i _ => h _ (Or.inl ⟨i, rfl⟩))
  · exact h _ (Or.inr rfl)

end Geometry.BundleOrder

namespace ShrinkGrid

variable {K : Type} [Field K] (S : ShrinkGrid K)

omit [Field K] in
/-- Admitted payloads with the same demand and the same numerical payload are equal up to the
transport of their types. -/
theorem admitted_heq {old old' : Demand → ℕ} (ho : old = old') {u u' : ℕ} (hu : u = u')
    {b b' : ℕ} (hb : b = b') (c : AdmittedPayload old S.rate S.allowance u S.power b)
    (c' : AdmittedPayload old' S.rate S.allowance u' S.power b')
    (hv : ∀ e, (c.val e).val = (c'.val e).val) : HEq c c' := by
  subst ho hu hb
  exact heq_of_eq (Subtype.ext (funext fun e => Fin.ext (hv e)))

variable {X T L : Type} [AddGroup T] {d : ℕ} {G : Geometry X T L d}
  {N N' : G.InputNetwork K} {first : Bool} {out : ℕ} {next : Equiv.Perm T}
  {term : G.PackedTerm N first out next} {term' : G.PackedTerm N' first out next}

/-- The grid direction of a motif is fixed by its demand. -/
theorem SelectedGridTerm.direction_congr (data : S.SelectedGridTerm N term)
    (data' : S.SelectedGridTerm N' term') (m : G.Motif)
    (hd : term.order.demandAt N.width m = term'.order.demandAt N'.width m) :
    data.direction m = data'.direction m :=
  funext fun e => Fin.ext ((data.direction_eq m e).trans
    ((congrArg (fun old => gridDirection old S.resolution S.power e) hd).trans
      (data'.direction_eq m e).symm))

/-- The selected payload of a motif is fixed by its demand and its numerical payload. -/
theorem SelectedGridTerm.choice_heq (data : S.SelectedGridTerm N term)
    (data' : S.SelectedGridTerm N' term') (m : G.Motif)
    (hd : term.order.demandAt N.width m = term'.order.demandAt N'.width m)
    (hv : ∀ p, ((data.choice m).val p).val = ((data'.choice m).val p).val) :
    HEq (data.choice m) (data'.choice m) :=
  admitted_heq S hd (congrArg (fun old => gridCopies old S.resolution S.power) hd)
    (congrArg (fun z => (S.shape z).bound) (data.direction_congr S data' m hd)) _ _ hv

/-- The selected supply widths of a motif are fixed by its demand and its numerical payload. -/
theorem SelectedGridTerm.width_congr (data : S.SelectedGridTerm N term)
    (data' : S.SelectedGridTerm N' term') (m : G.Motif)
    (hd : term.order.demandAt N.width m = term'.order.demandAt N'.width m)
    (hv : ∀ p, ((data.choice m).val p).val = ((data'.choice m).val p).val) :
    term.width m = term'.width m :=
  (data.width_eq m).trans ((admittedWidth_eq S hd
    (congrArg (fun old => gridCopies old S.resolution S.power) hd)
    (congrArg (fun z => (S.shape z).bound) (data.direction_congr S data' m hd)) _ _
    (data.choice_heq S data' m hd hv)).trans (data'.width_eq m).symm)

end ShrinkGrid

namespace BinaryLane.ShrinkVertexStep

open Geometry WidthNetwork

variable {K : Type} [Field K] (S : ShrinkGrid K) {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B)

/-- The halo of a numbered output position among the input darts of a step: the darts with an
end at its physical position, and the demand darts of the motifs with a site there. -/
def HaloDart (O : step.geometry.BundleOrder) (x : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (e : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)) : Prop :=
  (step.geometry.place step.layout e = step.outputNumbering.nodes.symm x ∨
      step.geometry.place step.layout (step.geometry.move e) =
        step.outputNumbering.nodes.symm x) ∨
    ∃ m s, step.geometry.roleSite step.layout m s = step.outputNumbering.nodes.symm x ∧
      O.DemandDart m e

/-- **Output widths of a step are local.** The width of a numbered output dart reads only the
selected supply widths of the motif owning its slot. Padding slots have width zero. -/
theorem outputWidth_eq {N N' : A.Network K}
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r)
    (h : ∀ s m i, step.outputNumbering.edges.symm e = .inl ⟨s, m, i⟩ →
      term.width m = term'.width m) :
    (step.outputNumbering.network term.network).width e =
      (step.outputNumbering.network term'.network).width e := by
  change step.geometry.paddedWidth term.width (step.outputNumbering.edges.symm e) =
    step.geometry.paddedWidth term'.width (step.outputNumbering.edges.symm e)
  generalize step.outputNumbering.edges.symm e = a at h ⊢
  rcases a with ⟨s, m, i⟩ | p
  · simp only [paddedWidth, h s m i rfl]
  · rfl

/-- The output width of a numbered dart is fixed by the demand and the numerical payload of the
motif owning its slot. -/
theorem outputWidth_eq_of_choice {N N' : A.Network K}
    {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
    {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
    (data : S.SelectedGridTerm (step.inputNetwork N) term)
    (data' : S.SelectedGridTerm (step.inputNetwork N') term')
    (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r)
    (h : ∀ s m i, step.outputNumbering.edges.symm e = .inl ⟨s, m, i⟩ →
      term.order.demandAt (step.inputNetwork N).width m =
        term'.order.demandAt (step.inputNetwork N').width m ∧
      ∀ p, ((data.choice m).val p).val = ((data'.choice m).val p).val) :
    (step.outputNumbering.network term.network).width e =
      (step.outputNumbering.network term'.network).width e :=
  step.outputWidth_eq term term' e fun s m i hs =>
    data.width_congr S data' m (h s m i hs).1 (h s m i hs).2

/-- **Payloads are the stored rows.** If the payload of every motif is stored in its descriptor
row, two selections whose rows agree at a motif have the same numerical payload there. -/
theorem choice_val_eq_of_row {N N' : A.Network K}
    {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
    {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
    (data : S.SelectedGridTerm (step.inputNetwork N) term)
    (data' : S.SelectedGridTerm (step.inputNetwork N') term') {R : ℕ}
    (row : Fin (bundleCount n j r * (3 * quarter (2 ^ j))) → Fin R)
    (words words' : PayloadTape R)
    (stored : ∀ i e, ((data.choice (step.motifAt i)).val e).val =
      words (row i) (supplyOrder.symm e))
    (stored' : ∀ i e, ((data'.choice (step.motifAt i)).val e).val =
      words' (row i) (supplyOrder.symm e))
    (m : step.geometry.Motif) (hrow : words (row (step.motifAt.symm m)) =
      words' (row (step.motifAt.symm m))) (p : Supply) :
    ((data.choice m).val p).val = ((data'.choice m).val p).val := by
  have h₁ := stored (step.motifAt.symm m) p
  have h₂ := stored' (step.motifAt.symm m) p
  rw [Equiv.apply_symm_apply] at h₁ h₂
  rw [h₁, h₂, hrow]

end BinaryLane.ShrinkVertexStep

end Cslib.Circuits.Frontier.ShrinkPacking

namespace Cslib.RotationMap.PortTemplate

variable {n : ℕ} {D K : Type} {G : RotationMap (Fin n) D}

/-- A port template is fixed, together with its announced widths, by its anchor, header, copy
count, base widths, table and payload. -/
theorem heq_of_fields {old old' : RefreshTie (Fin n) → ℕ} (ho : old = old')
    {a a' : Fin n × D → ℕ} (T : G.PortTemplate old a K) (T' : G.PortTemplate old' a' K)
    (hanchor : T.anchor = T'.anchor) (hheader : T.headerWidth = T'.headerWidth)
    (hcopies : T.copies = T'.copies) (hbase : T.base = T'.base) (htable : HEq T.table T'.table)
    (hpayload : T.payload = T'.payload) : a = a' ∧ HEq T T' := by
  subst ho
  obtain ⟨f, an, hw, cp, bs, tb, fi, pl, we⟩ := T
  obtain ⟨f', an', hw', cp', bs', tb', fi', pl', we'⟩ := T'
  dsimp only at hanchor hheader hcopies hbase htable hpayload
  subst hanchor hheader hcopies hbase hpayload
  obtain rfl := eq_of_heq htable
  obtain rfl : a = a' := funext fun e => (we e).trans (we' e).symm
  obtain rfl : f = f' := Subsingleton.elim _ _
  exact ⟨rfl, HEq.rfl⟩

end Cslib.RotationMap.PortTemplate

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan.PortTerm

open PartyTensor RotationMap

variable {X D K : Type} [Fintype D] [Field K] {n : ℕ}
  {G : RotationMap (Fin n) D} {P P' : BundlePlan X n}

/-- **The template of a region is fixed by its old widths and its refresh word.** Two indexed
terms following the same fixed grid, at a region with the same old block widths, the same grid
direction and the same numerical indices, have the same expander widths and template there. -/
theorem template_heq_of_indexed {t : P.PortTerm (G := G) (K := K)}
    {t' : P'.PortTerm (G := G) (K := K)} {d₀ B s C : ℕ} {rate : ℚ}
    (ip : t.IndexedPayload d₀ B s rate C) (ip' : t'.IndexedPayload d₀ B s rate C) {i₀ : D}
    {S : (z : RefreshTie (Fin n) → Fin (B + 1)) → RefreshTable G (fun a => s * (z a).val) K}
    {dir dir' : X → RefreshTie (Fin n) → Fin (B + 1)} (fg : t.FollowsGrid i₀ S dir)
    (fg' : t'.FollowsGrid i₀ S dir') (x : X) (hblock : P.blockWidth x = P'.blockWidth x)
    (hdir : dir x = dir' x) (hidx : ∀ e, ((ip.indices x).val e).val = ((ip'.indices x).val e).val) :
    t.width x = t'.width x ∧ HEq (t.template x) (t'.template x) := by
  refine PortTemplate.heq_of_fields hblock _ _ ((fg.anchor x).trans (fg'.anchor x).symm)
    ((ip.header_eq x).symm.trans (ip'.header_eq x)) ?_ ?_ ?_
    (funext fun e => (ip.payload_eq x e).symm.trans ((hidx e).trans (ip'.payload_eq x e)))
  · rw [← ip.copies_eq x, ← ip'.copies_eq x, hblock]
  · rw [fg.base x, fg'.base x, hdir]
  · refine (fg.table_eq x).trans ?_
    rw [hdir]
    exact (fg'.table_eq x).symm

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan.PortTerm

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan

variable {X D K : Type} [Field K] {n pad : ℕ} {G : RotationMap (Fin n) D} {P P' : BundlePlan X n}

/-- **A restored slot incident to a port reads only its region.** A restored dart leaving or
entering the port `y` has the same width in two selected terms that agree on the widths of the
region of `y` and on its expander widths. -/
theorem slotWidth_eq_of_incident {t : P.PortTerm (G := G) (K := K)}
    {t' : P'.PortTerm (G := G) (K := K)} {y : X × Fin n} (hw : RegionWidthsAgree P P' y.1)
    (hwidth : t.width y.1 = t'.width y.1) (a : (X × Fin n) × Slot D pad)
    (ha : a.1 = y ∨ (PortRefresh.route P.base G (finRotate n) pad a).1 = y) :
    P.slotWidth t.width a = P'.slotWidth t'.width a := by
  obtain ⟨⟨x, j⟩, s⟩ := a
  rcases s with ⟨⟩ | i | q
  · change ∑ k, P.width (x, j) k = ∑ k, P'.width (x, j) k
    rcases ha with ha | ha
    · rw [show (x, j) = y from ha]
      exact Finset.sum_congr rfl fun k _ => (hw y.2 k).1
    · rw [show (x, j) = P.base.symm y from P.base.eq_symm_apply.mpr ha]
      exact Finset.sum_congr rfl fun k _ => (hw y.2 k).2
  · have hx : x = y.1 := by
      rcases ha with h | h <;> exact congrArg Prod.fst h
    change t.width x (j, i) = t'.width x (j, i)
    rw [hx, hwidth]
  · rfl

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open WidthNetwork NativeOwnerSchedule RefreshNumbering PortRefresh

namespace RefreshNumbering

variable {K D : Type} [Field K] {n p r d₀ pad : ℕ} (L : Level n (2 ^ p) (p + r))
  {ports : RotationMap (Fin (2 ^ p)) D} (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v)
  (slots : Slot D pad ≃ Fin d₀)

end RefreshNumbering

namespace BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}

/-- **The refresh data of one block, from its old widths and its refresh word.** Two selections
of one placed block following the fixed grid, with the same pre-refresh widths on a region and
the same refresh word there, have the same expander widths and template on
that region. -/
theorem BlockSelection.refresh_of_words {v : B.Valid} {n r : ℕ}
    {L : Level n B.degree (laneBits B.port r B.degrees)} {F : Level (B.nextBases n) B.degree r}
    {place : BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L F}
    {N N' : L.Network K} {M M' : F.Network K}
    (c : B.BlockSelection v place N M) (c' : B.BlockSelection v place N' M')
    (fc : c.FollowsFixedGrid) (fc' : c'.FollowsFixedGrid)
    (y : Fin (beforeRefresh B.degrees n) × BitString r)
    (hw : BundlePlan.RegionWidthsAgree (plan place.middle c.middle)
      (plan place.middle c'.middle) y)
    (hwords : (c.words B).2 y = (c'.words B).2 y) :
    c.term.width y = c'.term.width y ∧ HEq (c.term.template y) (c'.term.template y) := by
  obtain ⟨dir, hdir, hf⟩ := fc
  obtain ⟨dir', hdir', hf'⟩ := fc'
  have hblock := BundlePlan.blockWidth_eq (P := plan place.middle c.middle)
    (P' := plan place.middle c'.middle) rfl rfl hw
  refine BundlePlan.PortTerm.template_heq_of_indexed c.indexed c'.indexed hf hf' _ hblock ?_
    fun e => congrFun hwords e
  funext a
  exact Fin.ext ((hdir _ a).trans ((congrArg (fun w => WireEnergyGrid.direction (w a)
    (Finset.univ.sup w) B.resolution B.power) hblock).trans (hdir' _ a).symm))

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

namespace ShrinkVertexStep

open Geometry

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- The motifs of a step whose selected payload is read: those with a site at a position of
`X`, and those owning the slot of an output arc in `W`. -/
def NeedMotif (W : Set (Arc (n * 2 ^ tagBits (2 ^ j)) out r))
    (X : Set (Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)) (m : step.geometry.Motif) : Prop :=
  (∃ y ∈ X, ∃ s, step.geometry.roleSite step.layout m s = step.outputNumbering.nodes.symm y) ∨
    ∃ b ∈ W, ∃ s i, step.outputNumbering.edges.symm b = .inl ⟨s, m, i⟩

/-- The input darts of a step whose width is read: those with an end at a position of `X`, and
the demand darts of the motifs whose payload is read. -/
def NeedDart (W : Set (Arc (n * 2 ^ tagBits (2 ^ j)) out r))
    (X : Set (Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r))
    (e : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)) : Prop :=
  (∃ y ∈ X, step.geometry.place step.layout e = step.outputNumbering.nodes.symm y ∨
      step.geometry.place step.layout (step.geometry.move e) =
        step.outputNumbering.nodes.symm y) ∨
    ∃ m, step.NeedMotif W X m ∧ (relativeBundleOrder step.geometry).DemandDart m e

end ShrinkVertexStep

namespace ShrinkVertexHistory

variable {port suffix : ℕ}

/-- **The width halo of a shrinking history.** The input arcs whose widths a selected summand
reads, to produce the widths of the terminal arcs in `W` and the local data at the terminal
positions in `X`. It depends only on the placement history. -/
def need : {js : List ℕ} → {n : ℕ} → {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    ShrinkVertexHistory port suffix js A C →
    Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix)) →
    Set (Fin (beforeRefresh js n) × BitString (port + suffix)) →
    Set (Arc n (2 ^ js.headD port) (laneBits port suffix js))
  | _, _, _, _, .nil _, W, _ => W
  | _, _, _, _, .cons step rest, W, X =>
    {a | step.NeedDart (rest.need W X) {y | rest.place y ∈ X}
      (step.inputNumbering.edges a)}

end ShrinkVertexHistory

namespace NativeOwnerSchedule.SelectedShrinks

open Geometry SixPartyLayout ShrinkVertexStep

variable {K : Type} [Field K] {S : ShrinkGrid K} {port suffix : ℕ}

end NativeOwnerSchedule.SelectedShrinks

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
