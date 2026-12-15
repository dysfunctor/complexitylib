/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftTape

/-!
# Widths under translation of a whole level

The widths of a shrinking step and of a refresh, read at every position at once. When the input
widths agree under translation, so do the output widths, as soon as the selected payload widths
of the translated motifs (or the expander widths of the translated regions) agree.

* `SixPartyLayout.cheaperLayout_comp_equiv`: the layout bit does not see a relabeling of motifs.
* `ShrinkGrid.SelectedGridTerm.width_eq_across`: a selected payload width is fixed by its demand
  and its words, across two geometries.
* `ShrinkVertexStep.inputWidth_shiftDart`, `ShrinkVertexStep.demandAt_rowShift`: input widths
  and demands of translated darts and rows.
* `ShrinkVertexStep.outputWidth_shift`, `ShrinkVertexStep.layout_eq_of_rows`: output widths and
  layout bits of two steps whose rows agree under translation.
* `RefreshNumbering.planWidth_shift`, `RefreshNumbering.blockWidth_shift`,
  `RefreshNumbering.termNetwork_width_shift`: the refresh widths under translation.
* `SelectionDecoder.refresh_read_comp`: legal refresh words, read through a region map that
  preserves the block widths.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout

/-- **The layout bit does not see a relabeling of the motifs.** -/
theorem cheaperLayout_comp_equiv {J J' : Type*} [Fintype J] [Fintype J'] (f : J' ≃ J)
    (w : J → Supply → ℕ) : cheaperLayout (w ∘ f) = cheaperLayout w := by
  have h (first : Bool) : retainedCost first (w ∘ f) = retainedCost first w :=
    Fintype.sum_equiv f _ _ fun _ => rfl
  simp only [cheaperLayout, h]

end Cslib.Circuits.Frontier.SixPartyLayout

namespace Cslib.Circuits.Frontier.ShrinkPacking

open SixPartyLayout

namespace ShrinkGrid

variable {K : Type} [Field K] (S : ShrinkGrid K)

/-- **A selected payload width is fixed by its demand and its words**, across two geometries,
layouts and terms. -/
theorem SelectedGridTerm.width_eq_across {X T L : Type} [AddGroup T] {d : ℕ}
    {G : Geometry X T L d} {N : G.InputNetwork K} {first : Bool} {out : ℕ}
    {next : Equiv.Perm T} {term : G.PackedTerm N first out next}
    {X' T' L' : Type} [AddGroup T'] {d' : ℕ} {G' : Geometry X' T' L' d'}
    {N' : G'.InputNetwork K} {first' : Bool} {out' : ℕ} {next' : Equiv.Perm T'}
    {term' : G'.PackedTerm N' first' out' next'}
    (data : S.SelectedGridTerm N term) (data' : S.SelectedGridTerm N' term')
    {m : G.Motif} {m' : G'.Motif}
    (hd : term'.order.demandAt N'.width m' = term.order.demandAt N.width m)
    (hv : ∀ p, ((data'.choice m').val p).val = ((data.choice m).val p).val) :
    term'.width m' = term.width m := by
  have hdir : data'.direction m' = data.direction m :=
    funext fun e => Fin.ext ((data'.direction_eq m' e).trans
      ((congrArg (fun old => gridDirection old S.resolution S.power e) hd).trans
        (data.direction_eq m e).symm))
  have hu := congrArg (fun old => gridCopies old S.resolution S.power) hd
  have hb := congrArg (fun z => (S.shape z).bound) hdir
  exact (data'.width_eq m').trans ((admittedWidth_eq S hd hu hb _ _
    (admitted_heq S hd hu hb _ _ hv)).trans (data.width_eq m).symm)

end ShrinkGrid

namespace BinaryLane

/-- Translation agreement of two width functions is symmetric. -/
theorem width_shiftNum_symm {α : Type} {bits : ℕ} {t : BitString bits}
    {w w' : α × BitString bits → ℕ} (h : ∀ a, w' (shiftNum t a) = w a) (a : α × BitString bits) :
    w (shiftNum t a) = w' a := by
  rw [← h (shiftNum t a), shiftNum_shiftNum_self]

namespace ShrinkVertexStep

open Geometry

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}

/-- Translating a motif twice gives it back. -/
theorem shiftMotif_shiftMotif_self (step : ShrinkVertexStep A B) (t : BitString r)
    (m : step.geometry.Motif) :
    step.geometry.shiftMotif t (step.geometry.shiftMotif t m) = m := by
  obtain ⟨i, rfl⟩ := step.motifAt.surjective m
  rw [← motifAt_rowShift, ← motifAt_rowShift, rowShift_rowShift]

variable {K : Type}

/-- **The input widths of translated darts**, from the translated widths of the level. -/
theorem inputWidth_shiftDart (step : ShrinkVertexStep A B) (t : BitString r) {N N' : A.Network K}
    (hw : ∀ a, N'.width (shiftNum (shrinkLaneEmbed j r t) a) = N.width a)
    (e : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)) :
    WidthNetwork.width (step.inputNetwork N') (shiftDart t e) =
      WidthNetwork.width (step.inputNetwork N) e := by
  change N'.width ((inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute).edges.symm
      (shiftDart t e)) =
    N.width ((inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute).edges.symm e)
  rw [step.inputEdges_symm_shiftDart]
  exact hw _

/-- **The demand of a translated row**, from the translated widths of the level. -/
theorem demandAt_rowShift (step : ShrinkVertexStep A B) (t : BitString r) {N N' : A.Network K}
    (hw : ∀ a, N.width (shiftNum (shrinkLaneEmbed j r t) a) = N'.width a)
    (i : Fin (bundleCount n j r * (3 * quarter (2 ^ j)))) :
    (relativeBundleOrder step.geometry).demandAt (WidthNetwork.width (step.inputNetwork N))
        (step.motifAt (rowShift n j r (3 * quarter (2 ^ j)) t i)) =
      (relativeBundleOrder step.geometry).demandAt (WidthNetwork.width (step.inputNetwork N'))
        (step.motifAt i) := by
  rw [motifAt_rowShift]
  exact demandAt_laneShift step.geometry step.commute t _
    fun e _ => step.inputWidth_shiftDart t hw e

/-- **Two steps from one level read the same demands** at every row. -/
theorem demandAt_motifAt_congr {out₁ out₂ : ℕ} {B₁ : Level (n * 2 ^ tagBits (2 ^ j)) out₁ r}
    {B₂ : Level (n * 2 ^ tagBits (2 ^ j)) out₂ r} (s₁ : ShrinkVertexStep A B₁)
    (s₂ : ShrinkVertexStep A B₂) (N : A.Network K)
    (i : Fin (bundleCount n j r * (3 * quarter (2 ^ j)))) :
    (relativeBundleOrder s₂.geometry).demandAt (WidthNetwork.width (s₂.inputNetwork N))
        (s₂.motifAt i) =
      (relativeBundleOrder s₁.geometry).demandAt (WidthNetwork.width (s₁.inputNetwork N))
        (s₁.motifAt i) := by
  obtain ⟨g₁, c₁, _, _, _, _⟩ := s₁
  obtain ⟨g₂, c₂, _, _, _, _⟩ := s₂
  subst c₁ c₂
  rfl

/-- **The layout bits of two steps from one level agree** when their payload widths agree row by
row under translation. -/
theorem layout_eq_of_rows {out₁ out₂ : ℕ} {B₁ : Level (n * 2 ^ tagBits (2 ^ j)) out₁ r}
    {B₂ : Level (n * 2 ^ tagBits (2 ^ j)) out₂ r} (s₁ : ShrinkVertexStep A B₁)
    (s₂ : ShrinkVertexStep A B₂) {N₁ N₂ : A.Network K}
    {term₁ : s₁.geometry.PackedTerm (s₁.inputNetwork N₁) s₁.layout out₁
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
    {term₂ : s₂.geometry.PackedTerm (s₂.inputNetwork N₂) s₂.layout out₂
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
    (h₁ : s₁.layout = cheaperLayout term₁.width) (h₂ : s₂.layout = cheaperLayout term₂.width)
    (R : Equiv.Perm (Fin (bundleCount n j r * (3 * quarter (2 ^ j)))))
    (h : ∀ i, term₂.width (s₂.motifAt i) = term₁.width (s₁.motifAt (R i))) :
    s₂.layout = s₁.layout :=
  h₂.trans ((cheaperLayout_comp_equiv s₂.motifAt _).symm.trans
    ((congrArg cheaperLayout (funext h)).trans
      ((cheaperLayout_comp_equiv (R.trans s₁.motifAt) _).trans h₁.symm)))

variable [Field K]

/-- **The output widths of a translated level**, from the payload widths of translated motifs. -/
theorem outputWidth_shift (step : ShrinkVertexStep A B) (t : BitString r) {N N' : A.Network K}
    {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
    {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
    (h : ∀ m, term'.width (step.geometry.shiftMotif t m) = term.width m)
    (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) :
    WidthNetwork.width (step.outputNumbering.network term'.network) (shiftNum t a) =
      WidthNetwork.width (step.outputNumbering.network term.network) a := by
  let num := step.outputNumbering (out := out)
  have hsym : num.edges.symm (shiftNum t a) = step.geometry.shiftSlot t (num.edges.symm a) := by
    apply num.edges.injective
    rw [Equiv.apply_symm_apply, outputEdges_shiftSlot, Equiv.apply_symm_apply]
  change step.geometry.paddedWidth term'.width (num.edges.symm (shiftNum t a)) =
    step.geometry.paddedWidth term.width (num.edges.symm a)
  rw [hsym]
  generalize num.edges.symm a = c
  rcases c with ⟨e, mo, i⟩ | ⟨p, i⟩
  · change Fin.balancedBlockSize (term'.width (step.geometry.shiftMotif t mo) e) _ i =
      Fin.balancedBlockSize (term.width mo e) _ i
    rw [h]
  · rfl

/-- **The output widths of two steps from one level**, with the same layout bit and payload
widths agreeing row by row under translation: the steps reach one level, and its widths agree
under translation. -/
theorem outputWidth_shift_of_rows {B₁ B₂ : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (s₁ : ShrinkVertexStep A B₁) (s₂ : ShrinkVertexStep A B₂) (hl : s₁.layout = s₂.layout)
    (t : BitString r) {N₁ N₂ : A.Network K}
    (term₁ : s₁.geometry.PackedTerm (s₁.inputNetwork N₁) s₁.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
    (term₂ : s₂.geometry.PackedTerm (s₂.inputNetwork N₂) s₂.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
    (h : ∀ i, term₂.width (s₂.motifAt i) =
      term₁.width (s₁.motifAt (rowShift n j r (3 * quarter (2 ^ j)) t i))) :
    B₁ = B₂ ∧ ∀ a, WidthNetwork.width (s₂.outputNumbering.network term₂.network) (shiftNum t a) =
      WidthNetwork.width (s₁.outputNumbering.network term₁.network) a := by
  obtain ⟨rfl, same⟩ := s₁.eq_of_layout s₂ hl
  cases eq_of_heq same
  refine ⟨rfl, s₁.outputWidth_shift t fun m => ?_⟩
  have hi := h (s₁.motifAt.symm (s₁.geometry.shiftMotif t m))
  rwa [motifAt_rowShift, Equiv.apply_symm_apply, shiftMotif_shiftMotif_self] at hi

end ShrinkVertexStep

namespace RefreshNumbering

open PortRefresh RotationMap

variable {K D : Type} {n p r d₀ pad : ℕ} (L : Level n (2 ^ p) (p + r)) (t : BitString r)
  {N N' : L.Network K}

/-- **The bundle widths of a translated region**, from the translated widths of the level. -/
theorem planWidth_shift (hw : ∀ a, N'.width (shiftNum (refreshLaneEmbed p r t) a) = N.width a)
    (y : Fin n × BitString r) (k j : Fin (2 ^ p)) :
    (plan L N').width (shiftNum t y, k) j = (plan L N).width (y, k) j := by
  obtain ⟨x, g⟩ := y
  change N'.width ((x, k), (portSplit p r).symm (j, g + t)) =
    N.width ((x, k), (portSplit p r).symm (j, g))
  rw [portSplit_symm_add_embed]
  exact hw ((x, k), (portSplit p r).symm (j, g))

/-- **The block widths of a translated region**, from the translated widths of the level. -/
theorem blockWidth_shift (hw : ∀ a, N'.width (shiftNum (refreshLaneEmbed p r t) a) = N.width a)
    (y : Fin n × BitString r) :
    (plan L N').blockWidth (shiftNum t y) = (plan L N).blockWidth y := by
  funext e
  obtain ⟨s, j, k⟩ := e
  simp only [BundlePlan.blockWidth]
  split
  · exact planWidth_shift L t hw y k j
  · change (plan L N').width ((base L).symm (shiftNum t y, k))
        ((arrival L ((base L).symm (shiftNum t y, k))).symm j) =
      (plan L N).width ((base L).symm (y, k)) ((arrival L ((base L).symm (y, k))).symm j)
    rw [base_symm_shiftNum L t (y, k), arrival_shiftNum]
    exact planWidth_shift L t hw _ _ _

variable [Field K] {ports : RotationMap (Fin (2 ^ p)) D}
  (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)

omit [Field K] in
/-- The restored slot of a translated dart. -/
theorem outputEdges_symm_shiftNum (a : Arc (n * 2 ^ p) d₀ r) :
    (output L ports hn nl slots).edges.symm (shiftNum t a) =
      ((shiftNum t ((output L ports hn nl slots).edges.symm a).1.1,
        ((output L ports hn nl slots).edges.symm a).1.2),
        ((output L ports hn nl slots).edges.symm a).2) := by
  obtain ⟨⟨b, c⟩, g⟩ := a
  rfl

/-- **The restored widths of a translated level**, from the translated widths of the level and
the expander widths of the translated regions. -/
theorem termNetwork_width_shift
    (hw : ∀ a, N'.width (shiftNum (refreshLaneEmbed p r t) a) = N.width a)
    (term : (plan L N).PortTerm (G := ports) (K := K))
    (term' : (plan L N').PortTerm (G := ports) (K := K))
    (hwidth : ∀ y, term'.width (shiftNum t y) = term.width y) (a : Arc (n * 2 ^ p) d₀ r) :
    (termNetwork L N' hn nl slots term').width (shiftNum t a) =
      (termNetwork L N hn nl slots term).width a := by
  change BundlePlan.slotWidth (plan L N') term'.width
      ((output L ports hn nl slots).edges.symm (shiftNum t a)) =
    BundlePlan.slotWidth (plan L N) term.width ((output L ports hn nl slots).edges.symm a)
  rw [outputEdges_symm_shiftNum]
  generalize (output L ports hn nl slots).edges.symm a = c
  obtain ⟨⟨y, j⟩, s⟩ := c
  rcases s with ⟨⟩ | i | q
  · exact Finset.sum_congr rfl fun k _ => planWidth_shift L t hw y j k
  · exact congrFun (hwidth y) (j, i)
  · rfl

end RefreshNumbering

end BinaryLane

/-! ### Refresh words -/

namespace SelectionDecoder

open PortRefresh RotationMap

/-- **Legal refresh words read through a region map that preserves the block widths** are legal
for the second plan. -/
theorem refresh_read_comp {X X' D K I I' : Type} [Fintype D] [Field K] {n B s d₀ C : ℕ}
    {rate : ℚ} {G : RotationMap (Fin n) D} {P : BundlePlan X n} {P' : BundlePlan X' n}
    {S : (z : RefreshTie (Fin n) → Fin (B + 1)) → RefreshTable G (fun a => s * (z a).val) K}
    (idx : P.RawIndex S d₀ rate C I) (idx' : P'.RawIndex S d₀ rate C I') (σ : X' → X)
    (hblock : ∀ y, P'.blockWidth y = P.blockWidth (σ y)) {w : X → Fin n × D → ℕ} {k : I}
    (h : (refresh idx).read w = some k) :
    ∃ k', (refresh idx').read (fun y => w (σ y)) = some k' ∧
      ∀ y, (idx'.rows k' y).val = (idx.rows k (σ y)).val := by
  have hwrite : ∀ x, (idx.rows k x).val = w x :=
    fun x => congrFun ((refresh idx).write_read w k h) x
  have hdir (y : X') : idx'.direction y = idx.direction (σ y) :=
    funext fun a => Fin.ext ((idx'.direction_eq y a).trans
      ((congrArg (fun b => WireEnergyGrid.direction (b a) (Finset.univ.sup b) B s)
        (hblock y)).trans (idx.direction_eq (σ y) a).symm))
  have legal (y : X') : BundlePlan.LegalRaw (P'.blockWidth y) d₀ rate C
      (WireEnergyGrid.copies (Finset.univ.sup (P'.blockWidth y)) B s) s
      (S (idx'.direction y)).bound (w (σ y)) := by
    rw [hdir y, hblock y, ← hwrite]
    exact (idx.rows k (σ y)).property
  let k' := idx'.rows.symm fun y => ⟨w (σ y), legal y⟩
  have hk : ∀ y, (idx'.rows k' y).val = w (σ y) := fun y => by
    simp only [k', Equiv.apply_symm_apply]
  refine ⟨k', (read_eq_some _ _ _).mpr (funext hk), fun y => (hk y).trans (hwrite _).symm⟩

end SelectionDecoder

end Cslib.Circuits.Frontier.ShrinkPacking

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan.PortTerm

open RotationMap

/-- **The expander widths of an indexed term**: copies of the header plus the refresh word. -/
theorem width_eq_indexed {X D K : Type} [Fintype D] [Field K] {n : ℕ} {P : BundlePlan X n}
    {G : RotationMap (Fin n) D} {t : P.PortTerm (G := G) (K := K)} {d₀ B s C : ℕ} {rate : ℚ}
    (ip : t.IndexedPayload d₀ B s rate C) (x : X) (e : Fin n × D) :
    t.width x e = WireEnergyGrid.copies (Finset.univ.sup (P.blockWidth x)) B s * s +
      ((ip.indices x).val e).val := by
  rw [(t.template x).width_eq e, ← ip.copies_eq x, ← ip.header_eq x, ← ip.payload_eq x e]

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan.PortTerm
