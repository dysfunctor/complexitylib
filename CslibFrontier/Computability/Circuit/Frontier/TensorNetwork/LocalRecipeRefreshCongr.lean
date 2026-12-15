/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkCongr
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeWidths

/-!
# The stage data of one refresh stage, from its region

The stage data `RefreshNumbering.refreshData` of a selected refresh term at a restored position
`v`, whose port is `y = (here).1`, reads only a few numbers of the selection:

* the pre-refresh widths of the region of `y`: the old darts leaving or entering its old
  vertices (`BundlePlan.RegionWidthsAgree`), for the hidden word, the tie ends and the padding;
* the expander widths of the region, for the received bits of the position;
* the template of the region: its anchor, header, copy count, base widths, table and payload;
* the scalar numbers of the base table, through the scalar bank.

For any scalar bank with a left inverse `idx`, the template table, the port and the incident
and tie orders determine the port map's scalar table
(`RefreshNumbering.table_mapSpec_eq_refreshCatalog`). A term following the grid uses the fixed
table at the region's grid direction (`RefreshNumbering.table_mapSpec_eq_grid`).

`RefreshNumbering.RefreshDataAgree` collects these numbers for two selections at one position.
For two selections of one placed block following the fixed grid, the expander widths and the
template of a region are fixed by its pre-refresh widths and its refresh word
(`BlockTables.BlockSelection.refresh_of_words`), and the pre-refresh widths of a region are the
widths of its arcs `BlockVertexHistory.regionArcs`.

## Main definitions

* `RefreshNumbering.refreshCatalog`: the scalar table of one refresh table at one port.
* `RefreshNumbering.refreshMapSpecOf`: the selector map of the port map from its template.
* `RefreshNumbering.RefreshDataAgree`: the numbers read by the stage data agree.

## Main results

* `RefreshNumbering.mapSpec_eq_refreshMapSpecOf`: the selector map is bank-free.
* `RefreshNumbering.RefreshDataAgree.refreshData_eq`: agreeing selections have equal stage data.
* `RefreshNumbering.refreshData_congr_of_index` works with any indexed scalar list.
* `BlockTables.BlockSelection.refreshDataAgree` derives agreement from the pre-refresh widths
  and refresh words of the region.
* `BlockVertexHistory.regionWidthsAgree_of_regionArcs`, `BlockVertexHistory.mem_regions_of_mem`:
  the numbers read lie in the width halo `midArcs` and the regions `regions`.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier

/-! ### Restored widths at a port -/

namespace PortRefresh.BundlePlan

variable {X D K : Type} [Field K] {n pad : ℕ} {G : RotationMap (Fin n) D} {P P' : BundlePlan X n}

/-- **A restored slot incident to a port reads only its region.** A restored dart leaving or
entering the port `y` has the same width in two selected terms that agree on the widths of the
region of `y` and on its expander widths. -/
theorem slotWidth_eq_of_incident {t : P.PortTerm (G := G) (K := K)}
    {t' : P'.PortTerm (G := G) (K := K)} {y : X × Fin n} (hw : RegionWidthsAgree P P' y.1)
    (hwidth : t.width y.1 = t'.width y.1) (a : (X × Fin n) × Slot D pad)
    (ha : a.1 = y ∨ (PortRefresh.route P.base G (finRotate n) pad a).1 = y) :
    P.slotWidth t.width a = P'.slotWidth t'.width a := by
  obtain ⟨y₁, y₂⟩ := y
  obtain ⟨⟨x, j⟩, s⟩ := a
  rcases s with ⟨⟩ | i | q
  · change ∑ k, P.width (x, j) k = ∑ k, P'.width (x, j) k
    rcases ha with ha | ha
    · change (x, j) = (y₁, y₂) at ha
      rw [ha]
      exact Finset.sum_congr rfl fun k _ => (hw y₂ k).1
    · change P.base (x, j) = (y₁, y₂) at ha
      rw [P.base.eq_symm_apply.mpr ha]
      exact Finset.sum_congr rfl fun k _ => (hw y₂ k).2
  · change t.width x (j, i) = t'.width x (j, i)
    have hx : x = y₁ := by
      rcases ha with ha | ha
      · exact congrArg Prod.fst ha
      · change (x, (G.rot (j, i)).1) = (y₁, y₂) at ha
        exact congrArg Prod.fst ha
    subst hx
    exact congrFun hwidth (j, i)
  · rfl

end PortRefresh.BundlePlan

/-! ### The scalar catalog of one refresh table -/

namespace ShrinkPacking.BinaryLane.RefreshNumbering

open Recipe PortRefresh RotationMap PartyTensor SixPartyLayout

section Catalog

variable {D K : Type} {p : ℕ} {ports : RotationMap (Fin (2 ^ p)) D}
  {base : RefreshTie (Fin (2 ^ p)) → ℕ} (R : RefreshTable ports base K) (j : Fin (2 ^ p))
  {c t : ℕ} (inc : Fin c ≃ ports.PortArcs j) (ties : Fin t ≃ TieEnd j)

/-- The width of a key of selector `sel` of a refresh table at port `j`: its supply slices in
incident order, then its demand in tie order. -/
def refreshKeyWidth (sel : Fin R.count) : ℕ :=
  (∑ k : Fin c, R.width sel (inc k).val) + ∑ q : Fin t, base (ties q).1

/-- The port parameter with selector `sel` and key `w`. -/
def refreshCatalogKey (sel : Fin R.count) (w : Fin (2 ^ refreshKeyWidth R j inc ties sel)) :
    R.PortParameter :=
  let x := (Fin.appendEquiv _ _).symm
    ((BitString.equivFin (refreshKeyWidth R j inc ties sel)).symm w)
  ⟨sel, j,
    fun e l => Equiv.piCongrLeft (fun s : TieEnd j => BitString (base s.1)) ties
      (sliceFields (fun q => base (ties q).1) x.2) ⟨e, l⟩,
    Equiv.piCongrLeft (fun e : ports.PortArcs j => BitString (R.width sel e.val)) inc
      (sliceFields (fun k => R.width sel (inc k).val) x.1)⟩

/-- The scalar table of a refresh table at port `j`, numbered by `idx`: `table[sel][key]`. -/
def refreshCatalog (idx : K → ℕ) : List (List ℕ) :=
  List.ofFn fun sel => List.ofFn fun w =>
    idx (R.entry (refreshCatalogKey R j inc ties sel w).term
      (refreshCatalogKey R j inc ties sel w).port (refreshCatalogKey R j inc ties sel w).demand
      (refreshCatalogKey R j inc ties sel w).supply)

omit R in
/-- The catalog depends only on the table, transported along its base widths. -/
theorem refreshCatalog_heq {base' : RefreshTie (Fin (2 ^ p)) → ℕ} (hb : base = base')
    {R : RefreshTable ports base K} {R' : RefreshTable ports base' K} (hR : HEq R R')
    (idx : K → ℕ) : refreshCatalog R j inc ties idx = refreshCatalog R' j inc ties idx := by
  subst hb
  cases hR
  rfl

end Catalog

/-! ### The selector map without the bank -/

section MapSpecOf

variable {K D : Type} {n p r pad : ℕ} {ports : RotationMap (Fin (2 ^ p)) D}
  (v : Fin (n * 2 ^ p) × BitString r) (O : RefreshOrders ports pad v)
  {old : RefreshTie (Fin (2 ^ p)) → ℕ} {ann : Fin (2 ^ p) × D → ℕ}
  (T : ports.PortTemplate old ann K) (idx : K → ℕ)

/-- The output chunk of copy `i` of a template with old block widths `old`. -/
def refreshDemandOf (i : ℕ) : List Piece :=
  (List.ofFn fun q : Fin O.tieCount =>
    [.slice [(O.order (tieKey ports v (O.ties q))).val] (i * T.base (O.ties q).1)
        (T.base (O.ties q).1),
      .zero (T.base (O.ties q).1 - (old (O.ties q).1 - i * T.base (O.ties q).1))]).flatten

/-- The width rows of all arcs of a template, with their announced payloads. -/
def refreshChecksOf : List (List ℕ × ℕ) :=
  ((List.finRange (2 ^ p)).flatMap fun a => List.ofFn fun d : Fin O.dirCount =>
    (List.ofFn fun sel => T.table.width sel (a, O.dirs.symm d),
      T.payload (a, O.dirs.symm d))).dedup

/-- The selector map of the grouped port map with template `T`, its scalars numbered by
`idx`. -/
def refreshMapSpecOf : CopyMapSpec where
  copies := T.copies
  headerBits := T.headerWidth
  selectors := T.table.count
  anchor := (O.inc.symm ⟨((finProdFinEquiv.symm v.1).2, T.anchor), Or.inl rfl⟩).val
  supply := List.ofFn fun i => (O.order (arcKey ports v (O.inc i))).val
  widths := List.ofFn fun i => List.ofFn fun sel => T.table.width sel (O.inc i).val
  checks := refreshChecksOf v O T
  demand := (List.range T.copies).map (refreshDemandOf v O T)
  table := refreshCatalog T.table (finProdFinEquiv.symm v.1).2 O.inc O.ties idx

omit T in
/-- **The bank-free selector map is fixed by the template**, up to transport of its widths. -/
theorem refreshMapSpecOf_congr {old' : RefreshTie (Fin (2 ^ p)) → ℕ}
    {ann' : Fin (2 ^ p) × D → ℕ} (ho : old = old') (ha : ann = ann')
    {T : ports.PortTemplate old ann K} {T' : ports.PortTemplate old' ann' K} (hT : HEq T T') :
    refreshMapSpecOf v O T idx = refreshMapSpecOf v O T' idx := by
  subst ho ha
  cases hT
  rfl

end MapSpecOf

/-! ### The scalar table of a refresh stage is a catalog -/

section Table

variable {K D : Type} [Field K] {n p r d₀ pad : ℕ}
  (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r)
  (term : (plan L N).PortTerm (G := ports) (K := K)) (O : RefreshOrders ports pad v)
  {k : ℕ} {scalar : Fin k → K} (idx : K → ℕ) (hidx : ∀ i, idx (scalar i) = i.val)
  (bank : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term).ScalarBank v scalar)

local notation "here" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v

include hidx in
/-- **The scalar table is a catalog.** With a left inverse `idx` of the scalar list, the scalar
table of the selector map is the catalog of the template table of the region at the port. -/
theorem table_mapSpec_eq_refreshCatalog :
    (mapSpec L N ports hn nl slots v term O bank).table =
      refreshCatalog (term.template (here).1).table (finProdFinEquiv.symm v.1).2 O.inc O.ties
        idx :=
  congrArg List.ofFn (funext fun _ => congrArg List.ofFn (funext fun _ =>
    bank.number_val_of_index idx hidx () _))

include hidx in
/-- **The selector map is bank-free.** It is fixed by the template of the region. -/
theorem mapSpec_eq_refreshMapSpecOf :
    mapSpec L N ports hn nl slots v term O bank =
      refreshMapSpecOf v O (term.template (here).1) idx := by
  have ht := table_mapSpec_eq_refreshCatalog L N ports hn nl slots v term O idx hidx bank
  change CopyMapSpec.mk _ _ _ _ _ _ _ _ (mapSpec L N ports hn nl slots v term O bank).table = _
  rw [ht]
  rfl

include hidx in
/-- **The scalar table of a term following the grid** is the catalog of the fixed table at the
grid direction of the region. -/
theorem table_mapSpec_eq_grid [Fintype D] {B s : ℕ} {i₀ : D}
    {S : (z : RefreshTie (Fin (2 ^ p)) → Fin (B + 1)) →
      RefreshTable ports (fun a => s * (z a).val) K}
    {dir : Fin n × BitString r → RefreshTie (Fin (2 ^ p)) → Fin (B + 1)}
    (fg : term.FollowsGrid i₀ S dir) :
    (mapSpec L N ports hn nl slots v term O bank).table =
      refreshCatalog (S (dir (here).1)) (finProdFinEquiv.symm v.1).2 O.inc O.ties idx :=
  (table_mapSpec_eq_refreshCatalog L N ports hn nl slots v term O idx hidx bank).trans
    (refreshCatalog_heq _ _ _ (fg.base _) (fg.table_eq _) idx)

end Table

/-! ### The numbers read by the stage data -/

/-- Every restored half-arc incident to `v` has its source or target at `here`. -/
theorem halfArc_incident_region {D : Type} {n p r d₀ pad : ℕ}
    (L_lvl : Level n (2 ^ p) (p + r))
    (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (v : Fin (n * 2 ^ p) × BitString r) (s : Fin d₀ ⊕ Fin d₀) :
    let outNum := output L_lvl ports hn nl slots
    let next := L_lvl.refresh ports hn nl slots
    let here := outNum.nodes.symm v
    let a := outNum.edges.symm (next.halfArc v s)
    a.1 = here ∨
      (PortRefresh.route (base L_lvl) ports (finRotate (2 ^ p)) pad a).1 = here := by
  intro outNum next here a
  rcases s with i | i
  · left
    have hsrc := outNum.source_eq a
    rw [Equiv.apply_symm_apply] at hsrc
    have : outNum.nodes a.1 = v := hsrc.symm
    exact (Equiv.eq_symm_apply _).mpr this
  · right
    have htgt := outNum.target_eq a
    simp only [Function.comp_apply] at htgt
    have hsite : site (next.route (next.halfArc v (.inr i))) = v := by
      change site (next.route (next.route.symm ((v.1, i), v.2))) = v
      rw [Equiv.apply_symm_apply]; rfl
    rw [Equiv.apply_symm_apply, hsite] at htgt
    exact (Equiv.eq_symm_apply _).mpr htgt.symm

variable {K D : Type} [Field K] {n p r d₀ pad : ℕ}
  {L : Level n (2 ^ p) (p + r)} {N N' : L.Network K}
  {ports : RotationMap (Fin (2 ^ p)) D} (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r)
  (term : (plan L N).PortTerm (G := ports) (K := K))
  (term' : (plan L N').PortTerm (G := ports) (K := K))

local notation "here" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v
local notation "next" => L.refresh ports hn nl slots
local notation "outNum" => output L ports hn nl slots

/-- The numbers read by the stage data of two selected refresh terms at one restored position
agree: the pre-refresh widths of the region of its port, the expander widths of that region and
its template. -/
structure RefreshDataAgree : Prop where
  /-- The pre-refresh widths of the region agree. -/
  region : BundlePlan.RegionWidthsAgree (plan L N) (plan L N') (here).1
  /-- The expander widths of the region agree. -/
  width : term.width (here).1 = term'.width (here).1
  /-- The templates of the region agree. -/
  template : HEq (term.template (here).1) (term'.template (here).1)

namespace RefreshDataAgree

variable {hn nl slots v term term'} (h : RefreshDataAgree hn nl slots v term term')
include h

/-! #### The hidden word -/

theorem outHalfWidth_eq :
    outHalfWidth L N ports hn nl slots v = outHalfWidth L N' ports hn nl slots v :=
  funext fun k => (h.region k (here).2).1

theorem inHalfWidth_eq :
    inHalfWidth L N ports hn nl slots v = inHalfWidth L N' ports hn nl slots v :=
  funext fun k => (h.region k _).2

theorem hiddenWidth_eq :
    hiddenWidth L N ports hn nl slots v = hiddenWidth L N' ports hn nl slots v := by
  unfold hiddenWidth
  rw [h.outHalfWidth_eq, h.inHalfWidth_eq]

theorem halfPiece_eq :
    halfPiece L N ports hn nl slots v = halfPiece L N' ports hn nl slots v := by
  funext side k
  unfold halfPiece
  rw [h.outHalfWidth_eq, h.inHalfWidth_eq]

/-! #### The received bits -/

/-- A restored half-wire of the position has the same width in both selections. -/
theorem restoredWidth_halfArc_eq (s : Fin d₀ ⊕ Fin d₀) :
    restoredWidth L N ports hn nl slots term ((next).halfArc v s) =
      restoredWidth L N' ports hn nl slots term' ((next).halfArc v s) := by
  exact BundlePlan.slotWidth_eq_of_incident (P := plan L N) (P' := plan L N') (y := here)
    h.region h.width _ (halfArc_incident_region L ports hn nl slots v s)

theorem levelRecWidth_eq :
    levelRecWidth (next) v (restoredWidth L N ports hn nl slots term) =
      levelRecWidth (next) v (restoredWidth L N' ports hn nl slots term') :=
  funext fun i => h.restoredWidth_halfArc_eq (finSumFinEquiv.symm i)

theorem recvPiece_eq :
    recvPiece L N ports hn nl slots v term = recvPiece L N' ports hn nl slots v term' := by
  funext s
  unfold recvPiece
  rw [h.levelRecWidth_eq]

theorem recvOffset_eq :
    recvOffset L N ports hn nl slots v term = recvOffset L N' ports hn nl slots v term' := by
  funext s
  unfold recvOffset
  rw [h.levelRecWidth_eq]

/-! #### The fields -/

theorem bundleWidth_eq : (plan L N).width (here) = (plan L N').width (here) :=
  funext fun j => (h.region (here).2 j).1

theorem incWidth_eq (j : Fin (2 ^ p)) :
    (plan L N).width ((plan L N).base.symm (here)) j =
      (plan L N').width ((plan L N').base.symm (here)) j :=
  (h.region (here).2 j).2

theorem incWidth_fun_eq :
    (plan L N).width ((plan L N).base.symm (here)) =
      (plan L N').width ((plan L N').base.symm (here)) :=
  funext h.incWidth_eq

theorem tiePiece_eq :
    tiePiece L N ports hn nl slots v term = tiePiece L N' ports hn nl slots v term' := by
  funext q
  obtain ⟨⟨t, j, k⟩, l⟩ := q
  unfold tiePiece
  simp only [h.halfPiece_eq, h.recvOffset_eq, h.bundleWidth_eq, h.incWidth_eq,
    h.incWidth_fun_eq]
  rfl

theorem recordPieces_eq :
    recordPieces L N ports hn nl slots v term = recordPieces L N' ports hn nl slots v term' := by
  funext key
  unfold recordPieces
  rw [h.recvPiece_eq, h.halfPiece_eq, h.tiePiece_eq]
  rfl

theorem refreshFields_eq (O : RefreshOrders ports pad v) :
    refreshFields L N ports hn nl slots v term O =
      refreshFields L N' ports hn nl slots v term' O := by
  unfold refreshFields
  rw [h.recordPieces_eq]

/-! #### The map and the stage data -/

variable (O : RefreshOrders ports pad v) {k : ℕ} {scalar : Fin k → K} (idx : K → ℕ)
  (hidx : ∀ i, idx (scalar i) = i.val)
  (bank : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term).ScalarBank v scalar)
  (bank' : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term').ScalarBank v scalar)

include hidx in
theorem mapSpec_eq :
    mapSpec L N ports hn nl slots v term O bank =
      mapSpec L N' ports hn nl slots v term' O bank' := by
  rw [mapSpec_eq_refreshMapSpecOf L N ports hn nl slots v term O idx hidx bank,
    mapSpec_eq_refreshMapSpecOf L N' ports hn nl slots v term' O idx hidx bank']
  exact refreshMapSpecOf_congr v O idx (T := term.template (here).1)
    (T' := term'.template (here).1)
    (BundlePlan.blockWidth_eq (P := plan L N) (P' := plan L N') rfl rfl h.region) h.width
    h.template

include hidx in
/-- **Agreeing selections have equal stage data.** -/
theorem refreshData_eq :
    refreshData L N ports hn nl slots v term O bank =
      refreshData L N' ports hn nl slots v term' O bank' := by
  unfold refreshData
  rw [h.hiddenWidth_eq, h.refreshFields_eq O, h.mapSpec_eq O idx hidx bank bank']

end RefreshDataAgree

/-- **The stage data of a refresh stage is local**, in any bank whose scalar list has a left
inverse: two selected refresh terms have equal stage data at a restored position when they agree
on the pre-refresh widths of the region of its port, on the expander widths of that region and
on its template. -/
theorem refreshData_congr_of_index
    (hw : BundlePlan.RegionWidthsAgree (plan L N) (plan L N') (here).1)
    (hwidth : term.width (here).1 = term'.width (here).1)
    (htemplate : HEq (term.template (here).1) (term'.template (here).1))
    (O : RefreshOrders ports pad v) {k : ℕ} {scalar : Fin k → K} (idx : K → ℕ)
    (hidx : ∀ i, idx (scalar i) = i.val)
    (bank : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term).ScalarBank v scalar)
    (bank' : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term').ScalarBank v scalar) :
    refreshData L N ports hn nl slots v term O bank =
      refreshData L N' ports hn nl slots v term' O bank' :=
  (RefreshDataAgree.mk hw hwidth htemplate).refreshData_eq O idx hidx bank bank'

/-- Two indexed terms following the same fixed grid, with the same pre-refresh widths on the
region of a position, the same grid direction there and the same numerical indices there, agree
on the numbers read by the stage data at the position. -/
theorem RefreshDataAgree.of_indexed [Fintype D] {d B s C : ℕ} {rate : ℚ}
    (ip : term.IndexedPayload d B s rate C) (ip' : term'.IndexedPayload d B s rate C) {i₀ : D}
    {S : (z : RefreshTie (Fin (2 ^ p)) → Fin (B + 1)) →
      RefreshTable ports (fun a => s * (z a).val) K}
    {dir dir' : Fin n × BitString r → RefreshTie (Fin (2 ^ p)) → Fin (B + 1)}
    (fg : term.FollowsGrid i₀ S dir) (fg' : term'.FollowsGrid i₀ S dir')
    (hw : BundlePlan.RegionWidthsAgree (plan L N) (plan L N') (here).1)
    (hdir : dir (here).1 = dir' (here).1)
    (hidx : ∀ e, ((ip.indices (here).1).val e).val = ((ip'.indices (here).1).val e).val) :
    RefreshDataAgree hn nl slots v term term' :=
  have ht := BundlePlan.PortTerm.template_heq_of_indexed ip ip' fg fg' (here).1
    (BundlePlan.blockWidth_eq (P := plan L N) (P' := plan L N') rfl rfl hw) hdir hidx
  ⟨hw, ht.1, ht.2⟩

end ShrinkPacking.BinaryLane.RefreshNumbering

/-! ### Selections of a placed block -/

namespace ShrinkPacking.BinaryLane

open RefreshNumbering PortRefresh PartyTensor RotationMap Compressor

namespace BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}

/-- **The numbers read by the stage data of a placed block, from its region.** Two selections
of one placed block following the fixed grid, with the same pre-refresh widths on the region of
the port of a restored position and the same refresh word there, agree on the numbers read by
the refresh stage data at the position. -/
theorem BlockSelection.refreshDataAgree {valid : B.Valid} {n r : ℕ}
    {L : Level n B.degree (laneBits B.port r B.degrees)} {F : Level (B.nextBases n) B.degree r}
    {place : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L F}
    {N N' : L.Network K} {M M' : F.Network K}
    (c : B.BlockSelection valid place N M) (c' : B.BlockSelection valid place N' M')
    (fc : c.FollowsFixedGrid) (fc' : c'.FollowsFixedGrid)
    (x : Fin (B.nextBases n) × BitString r)
    (hw : BundlePlan.RegionWidthsAgree (plan place.middle c.middle)
      (plan place.middle c'.middle) (refreshPort place x).1)
    (hwords : (c.words B).2 (refreshPort place x).1 = (c'.words B).2 (refreshPort place x).1) :
    RefreshDataAgree valid.portOrder valid.loopless B.slots x c.term c'.term :=
  have ht := c.refresh_of_words c' fc fc' _ hw hwords
  ⟨hw, ht.1, ht.2⟩

end BlockTables

/-! ### The numbers read lie in the halo -/

namespace BlockVertexHistory

variable {K D : Type} {port d₀ pad suffix n : ℕ}
  {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {F : Level (beforeRefresh js n * 2 ^ port) d₀ suffix}
  (place : BlockVertexHistory ports hn nl slots js A F)

/-- **The pre-refresh widths of a region are the widths of its arcs.** Two pre-refresh networks
with the same widths on the arcs `regionArcs y` agree on the widths of the region of `y`. -/
theorem regionWidthsAgree_of_regionArcs {N N' : place.middle.Network K}
    {y : Fin (beforeRefresh js n) × BitString suffix}
    (hw : ∀ a ∈ place.regionArcs y, N.width a = N'.width a) :
    BundlePlan.RegionWidthsAgree (plan place.middle N) (plan place.middle N') y := by
  intro k j
  constructor
  · refine hw ((RefreshNumbering.input place.middle).edges.symm ((y, k), j)) (Or.inl ?_)
    rw [Equiv.apply_symm_apply]
  · refine hw ((RefreshNumbering.input place.middle).edges.symm
      ((RefreshNumbering.base place.middle).symm (y, k), j)) (Or.inr ?_)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The region of the port of a position of `X` is a region whose refresh word is read. -/
theorem mem_regions_of_mem {W : Set (Arc (beforeRefresh js n * 2 ^ port) d₀ suffix)}
    {X : Set (Fin (beforeRefresh js n * 2 ^ port) × BitString suffix)}
    {x : Fin (beforeRefresh js n * 2 ^ port) × BitString suffix} (hx : x ∈ X) :
    ((RefreshNumbering.output place.middle ports hn nl slots).nodes.symm x).1 ∈
      place.regions W X :=
  Or.inl ⟨x, hx, rfl⟩

/-- The arcs of the region of the port of a position of `X` lie in the width halo `midArcs`. -/
theorem regionArcs_subset_midArcs_of_mem
    {W : Set (Arc (beforeRefresh js n * 2 ^ port) d₀ suffix)}
    {X : Set (Fin (beforeRefresh js n * 2 ^ port) × BitString suffix)}
    {x : Fin (beforeRefresh js n * 2 ^ port) × BitString suffix} (hx : x ∈ X) :
    place.regionArcs ((RefreshNumbering.output place.middle ports hn nl slots).nodes.symm x).1 ⊆
      place.midArcs W X :=
  place.regionArcs_subset_midArcs (place.mem_regions_of_mem hx)

/-- **The width keys of a refresh stage are few.** The region of the port of a restored position
has at most twice the square of the number of ports of arcs. -/
theorem ncard_regionArcs_le (x : Fin (beforeRefresh js n * 2 ^ port) × BitString suffix) :
    (place.regionArcs
      ((RefreshNumbering.output place.middle ports hn nl slots).nodes.symm x).1).ncard ≤
      2 * (2 ^ port) ^ 2 :=
  (Set.ncard_le_ncard (place.regionArcs_subset_midArcs_of_mem (W := ∅)
    (Set.mem_singleton x))).trans (by simpa using place.ncard_midArcs ∅ {x})

end BlockVertexHistory

end ShrinkPacking.BinaryLane

end Cslib.Circuits.Frontier
