/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeStageLeaves
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftNumbering
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshRegionWidths
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftReceivedWidths
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRefreshDemand
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRefreshPieces
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRefreshWidths

/-!
# The stage data of a refresh stage reads only its region

The stage data `RefreshNumbering.refreshStageData` of a selected refresh term at a restored
position `v`, whose port lies in the region `(here).1`, reads only a few numbers of the
selection: the widths of the old darts leaving and entering the region, the expander widths of
the region, its template, and the numbers of the parameters at the port. Main's lane-shift
lemmas compare the fields, the per-copy demand pieces and the selector map of a refresh at `v`
with those at the translate `shiftNum t v`. This file assembles them into the stage data, which
also keeps the address of every incident supply and the pieces of every output chunk.

The numbering of the port map enters the stage data only through its table. When the parameters
at the port are numbered through their scalars by one function `label`, the table is the catalog
of the template table (`RefreshNumbering.table_refreshCopyMap`), so two numberings through the
same `label` give the same stage data.

Two selected refresh terms at one restored position whose numbers agree are the case of the zero
translate (`RefreshNumbering.refreshStageData_congr`). Their received words have the same widths
when the plans agree on the region and the expander widths agree there
(`RefreshNumbering.levelRecWidth_eq_of_region`).

## Main results

* `RefreshNumbering.refreshStageData_shift`: translated selections whose regions agree have
  equal stage data.
* `RefreshNumbering.refreshStageData_congr`: selections at one position whose regions agree have
  equal stage data.
* `RefreshNumbering.levelRecWidth_eq_of_region`: plans that agree on the region of a position
  give received words of the same widths there.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Recipe PortRefresh RotationMap

variable {K D : Type} {n p r d₀ pad : ℕ}

/-- Translating by the zero lane fixes every position. -/
private theorem shiftNum_zero {α : Type*} (y : α × BitString r) : shiftNum 0 y = y :=
  Prod.ext rfl (add_zero y.2)

section Label

variable (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r) (term : (plan L N).PortTerm (G := ports) (K := K))
  {count : ℕ} (order : Records (ports := ports) (pad := pad) v ≃ Fin count)
  {m tc b : ℕ} (inc : Fin m ≃ ports.PortArcs (finProdFinEquiv.symm v.1).2)
  (ties : Fin tc ≃ RefreshTable.TieEnd (finProdFinEquiv.symm v.1).2) (dirs : D ≃ Fin b)

local notation "here" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v
local notation "T" => BundlePlan.PortTerm.template term (Prod.fst (here))

/-- The stage data reads its numbering only at the port, through the table of the port map. -/
private theorem refreshStageData_label (label : K → ℕ) {number : (T).table.PortParameter → ℕ}
    (hnumber : ∀ x : (T).table.PortParameter, x.port = (finProdFinEquiv.symm v.1).2 →
      number x = label ((T).parameters.scalar x)) :
    refreshStageData L N ports hn nl slots v term order inc ties dirs number =
      refreshStageData L N ports hn nl slots v term order inc ties dirs
        fun x => label ((T).parameters.scalar x) := by
  have table := (table_refreshCopyMap L N ports hn nl slots v term order inc ties dirs number
    label hnumber).trans (table_refreshCopyMap L N ports hn nl slots v term order inc ties dirs
      _ label fun _ _ => rfl).symm
  unfold refreshStageData
  congr 2
  unfold refreshCopyMap
  dsimp only
  -- Only the tables differ, and `congr` closes their goal with `table`.
  congr 1

end Label

section Shift

variable (L : Level n (2 ^ p) (p + r)) {N N' : L.Network K}
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r) (t : BitString r)
  {term : (plan L N).PortTerm (G := ports) (K := K)}
  {term' : (plan L N').PortTerm (G := ports) (K := K)}
  {count : ℕ} (order : Records (ports := ports) (pad := pad) v ≃ Fin count)
  {m tc b : ℕ} (inc : Fin m ≃ ports.PortArcs (finProdFinEquiv.symm v.1).2)
  (ties : Fin tc ≃ RefreshTable.TieEnd (finProdFinEquiv.symm v.1).2) (dirs : D ≃ Fin b)

local notation "here" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v
local notation "here'" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) (shiftNum t v)
local notation "T" => BundlePlan.PortTerm.template term (Prod.fst (here))
local notation "T'" => BundlePlan.PortTerm.template term' (Prod.fst (here'))

/-- **Translated selections have equal stage data.** A selected refresh term at `v` and one at
`shiftNum t v`, in the same orders, have equal stage data when the old widths of the translated
region and of the region agree, and so do their expander widths and templates, and when both
number the parameters at the port through their scalars by one function `label`. -/
theorem refreshStageData_shift (label : K → ℕ) {number : (T).table.PortParameter → ℕ}
    {number' : (T').table.PortParameter → ℕ}
    (hnumber : ∀ x : (T).table.PortParameter, x.port = (finProdFinEquiv.symm v.1).2 →
      number x = label ((T).parameters.scalar x))
    (hnumber' : ∀ x : (T').table.PortParameter, x.port = (finProdFinEquiv.symm v.1).2 →
      number' x = label ((T').parameters.scalar x))
    (region : ∀ k j,
      (plan L N').width (shiftNum t (here).1, k) j = (plan L N).width ((here).1, k) j ∧
      (plan L N').width ((base L).symm (shiftNum t (here).1, k)) j =
        (plan L N).width ((base L).symm ((here).1, k)) j)
    (internal : term'.width (shiftNum t (here).1) = term.width (here).1)
    (template : HEq (T') (T)) :
    refreshStageData L N' ports hn nl slots (shiftNum t v) term' order inc ties dirs number' =
      refreshStageData L N ports hn nl slots v term order inc ties dirs number := by
  rw [refreshStageData_label L N ports hn nl slots v term order inc ties dirs label hnumber,
    refreshStageData_label L N' ports hn nl slots (shiftNum t v) term' order inc ties dirs label
      hnumber']
  have hw : (plan L N').blockWidth (here').1 = (plan L N).blockWidth (here).1 :=
    blockWidth_shift_of_region L t (here).1 region
  obtain ⟨bases, port⟩ :=
    SelectorMap.base_eq_and_tabulatedPort_eq_of_heq hw internal template _ inc ties dirs label
  obtain ⟨fields, demands⟩ := refreshFields_demand_shift L ports hn nl slots v t
    (term := term) (term' := term') order ties region internal (fun q => congrFun bases _)
  -- The entries of the port map other than its demand do not read the chunks.
  have same := port [] fun _ => []
  have copies : (T').copies = (T).copies := congrArg SelectorMap.copies same
  unfold refreshStageData
  rw [hiddenWidth_shift L ports hn nl slots v t hw, fields]
  congr 2
  unfold refreshCopyMap
  dsimp only
  -- `congr` closes the goal of the copy counts with `copies`.
  congr 1
  case e_headerBits => exact (congrArg SelectorMap.headerBits same :)
  case e_selectors => exact (congrArg SelectorMap.selectors same :)
  case e_anchor => exact (congrArg SelectorMap.anchor same :)
  case e_widths => exact (congrArg SelectorMap.widths same :)
  case e_checks => exact (congrArg SelectorMap.checks same :)
  case e_table => exact (congrArg SelectorMap.table same :)
  case e_demand =>
    rw [copies]
    exact congrArg List.ofFn (funext fun i => demands i)

end Shift

/-! ### Two selections at one position -/

section Congr

variable (L : Level n (2 ^ p) (p + r)) {N N' : L.Network K}
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r)

local notation "here" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v
local notation "next" => Level.refresh L ports hn nl slots
local notation "outNum" => output L ports hn nl slots

/-- **Plans that agree on the region of a position give received words of the same widths**
there, for expander widths that agree on the region. -/
theorem levelRecWidth_eq_of_region {w w' : Fin n × BitString r → Fin (2 ^ p) × D → ℕ}
    (region : BundlePlan.RegionWidthsAgree (plan L N) (plan L N') (here).1)
    (width : w (here).1 = w' (here).1) :
    levelRecWidth (next) v (fun a => (plan L N).slotWidth w ((outNum).edges.symm a)) =
      levelRecWidth (next) v (fun a => (plan L N').slotWidth w' ((outNum).edges.symm a)) :=
  funext fun i => BundlePlan.slotWidth_eq_of_incident (G := ports) (y := here) region width _
    (halfArc_incident L ports hn nl slots v (finSumFinEquiv.symm i))

variable {term : (plan L N).PortTerm (G := ports) (K := K)}
  {term' : (plan L N').PortTerm (G := ports) (K := K)}
  {count : ℕ} (order : Records (ports := ports) (pad := pad) v ≃ Fin count)
  {m tc b : ℕ} (inc : Fin m ≃ ports.PortArcs (finProdFinEquiv.symm v.1).2)
  (ties : Fin tc ≃ RefreshTable.TieEnd (finProdFinEquiv.symm v.1).2) (dirs : D ≃ Fin b)

local notation "T" => BundlePlan.PortTerm.template term (Prod.fst (here))
local notation "T'" => BundlePlan.PortTerm.template term' (Prod.fst (here))

/-- **Selections at one position whose regions agree have equal stage data.** Two selected
refresh terms at `v`, in the same orders, have equal stage data when the old widths of the region
agree, and so do their expander widths and templates there, and when both number the parameters
at the port through their scalars by one function `label`. -/
theorem refreshStageData_congr (label : K → ℕ) {number : (T).table.PortParameter → ℕ}
    {number' : (T').table.PortParameter → ℕ}
    (hnumber : ∀ x : (T).table.PortParameter, x.port = (finProdFinEquiv.symm v.1).2 →
      number x = label ((T).parameters.scalar x))
    (hnumber' : ∀ x : (T').table.PortParameter, x.port = (finProdFinEquiv.symm v.1).2 →
      number' x = label ((T').parameters.scalar x))
    (region : BundlePlan.RegionWidthsAgree (plan L N) (plan L N') (here).1)
    (width : term.width (here).1 = term'.width (here).1) (template : HEq (T) (T')) :
    refreshStageData L N ports hn nl slots v term order inc ties dirs number =
      refreshStageData L N' ports hn nl slots v term' order inc ties dirs number' := by
  rw [refreshStageData_label L N ports hn nl slots v term order inc ties dirs label hnumber,
    refreshStageData_label L N' ports hn nl slots v term' order inc ties dirs label hnumber']
  obtain ⟨x, s⟩ := v
  -- The orders read only `v.1`, so they serve at `(x, s + 0) = shiftNum 0 (x, s)`; rewriting `s`
  -- to `s + 0` makes the goal the zero translate.
  conv_rhs => rw [← add_zero s]
  refine (refreshStageData_shift L ports hn nl slots (x, s) 0 order inc ties dirs label
    (fun _ _ => rfl) (fun _ _ => rfl) (fun k j => ?_) ?_ ?_).symm
  · rw [shiftNum_zero]
    exact ⟨(region k j).1.symm, (region k j).2.symm⟩
  · rw [shiftNum_zero]
    exact width.symm
  · rw [shiftNum_zero]
    exact template.symm

end Congr

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
