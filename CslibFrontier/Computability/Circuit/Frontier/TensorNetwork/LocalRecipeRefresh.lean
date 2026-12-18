/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshFields
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# The recipe of one refresh stage

The recipe of the stage data `RefreshNumbering.refreshData` represents the selected refresh term
`RefreshNumbering.preparedTerm` at a restored position: its hidden choices are the words of
`RefreshNumbering.hiddenWord`, its fields read the prepared words, its single selector map
decodes the parameters of the grouped port map, and its old output reads the received bits of the
original tensor.

The received bits of a position are its departures, then its arrivals (`BinaryLane.levelRec`),
both at this stage and at the original tensor.

## Main results

* `RefreshNumbering.read_demandPieces`: each output chunk reads the slices of the padded tie ends.
* `RefreshNumbering.encodes_mapSpec`: the selector map decodes the grouped port map.
* `RefreshNumbering.refreshRepresents`: the recipe represents the selected refresh term.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Recipe PortRefresh RotationMap PartyTensor SixPartyLayout

variable {K D : Type} [Field K] {n p r d₀ pad : ℕ}
  (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r)

local notation "P" => plan L N
local notation "here" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v
local notation "next" => L.refresh ports hn nl slots

/-- The original tensor is the only owner of a restored position. -/
def ownerOrder : {u // vertices L ports hn nl slots u = v} ≃ Fin 1 where
  toFun _ := 0
  invFun _ := original L hn nl slots v
  left_inv u := Subtype.ext ((vertices L ports hn nl slots).injective
    ((original L hn nl slots v).property.trans u.property.symm))
  right_inv _ := Subsingleton.elim _ _

omit [Field K] in
private theorem resolve_zero (F : List (List Piece)) (w : ℕ) :
    (Piece.zero w).resolve F = (Piece.zero w).direct :=
  rfl

private theorem flatMap_flatten_ofFn {α β : Type} {u : ℕ} (f : Fin u → List α)
    (g : α → List β) :
    (List.ofFn f).flatten.flatMap g = (List.ofFn fun q => (f q).flatMap g).flatten := by
  simp [List.flatMap_def, List.map_flatten, List.flatten_flatten, List.map_ofFn,
    Function.comp_def]

variable (term : (plan L N).PortTerm (G := ports) (K := K)) (O : RefreshOrders ports pad v)

local notation "eval" => preparedTerm (hn := hn) (nl := nl) (slots := slots) term
local notation "args" => incidentArguments L N hn nl slots term v
local notation "fields" => refreshFields L N ports hn nl slots v term O
local notation "T" => BundlePlan.PortTerm.template term
  (Prod.fst (Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v))

/-- The output bits of a key: its tie ends in tie order. -/
def demandBits (o : WireEnds tieSrc tieDst (T).base (here).2) : List Bool :=
  (List.ofFn fun q => List.ofFn (o (O.ties q).1 (O.ties q).2)).flatten

section Demand

variable (bits : (e : Arc (n * 2 ^ p) d₀ r) →
    BitString (WidthNetwork.width (termNetwork L N hn nl slots term) e))
  (z : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)

/-- The output chunk of copy `i` reads the `i`-th slice of every padded tie end. -/
theorem read_demandPieces (i : Fin (T).copies) :
    Src.readAll (refreshEnv L N ports hn nl slots v term bits z)
        (fieldSrc fields (demandPieces L N ports hn nl slots v term O i)) =
      demandBits L N ports hn nl slots v term O fun a j =>
        sliceFields (fun _ : Fin (T).copies => (T).base a)
          (BitString.zeroExtend
            ((P).localEnds (here) z (args bits).out (args bits).inc a j)) i := by
  rw [readAll_fieldSrc, demandPieces, flatMap_flatten_ofFn, demandBits]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun q => ?_))
  have base : baseField fields (O.order (tieKey ports v (O.ties q))).val =
      (tiePiece L N ports hn nl slots v term (O.ties q)).direct :=
    (baseField_of_getD _ (refreshFields_getD L N ports hn nl slots v term O _)).trans
      (List.append_nil _)
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [Piece.readAll_slice, List.flatMap_cons, List.flatMap_nil, List.append_nil, base,
    readAll_tiePiece, resolve_zero, Piece.readAll_zero]
  exact (ofFn_sliceFields_zeroExtend ((T).fits (O.ties q).1) _ i).symm

end Demand

variable {k : ℕ} {scalar : Fin k → K}
  (bank : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term).ScalarBank v scalar)

/-- The scalar table of the selector map numbers every key of the grouped port map. -/
theorem table_mapSpec (sel : Fin (T).table.count)
    (src : (e : ports.PortArcs (here).2) → BitString ((T).table.width sel e.val))
    (o : WireEnds tieSrc tieDst (T).base (here).2) :
    ((mapSpec L N ports hn nl slots v term O bank).table.getD sel []).getD
      (BitString.lsbValue ((List.ofFn fun k => List.ofFn (src (O.inc k))).flatten ++
        demandBits L N ports hn nl slots v term O o)) 0 =
      (bank.number () ⟨sel, (here).2, o, src⟩).val := by
  let Q := fun s : TieEnd (finProdFinEquiv.symm v.1).2 => BitString ((T).base s.1)
  let R := fun e : ports.PortArcs (finProdFinEquiv.symm v.1).2 =>
    BitString ((T).table.width sel e.val)
  let Wi := fun k => (T).table.width sel (O.inc k).val
  let Wt := fun q => (T).base (O.ties q).1
  let key : BitString (keyWidth L N ports hn nl slots v term O sel) :=
    Fin.appendEquiv _ _ ((sliceFields Wi).symm ((Equiv.piCongrLeft R O.inc).symm src),
      (sliceFields Wt).symm ((Equiv.piCongrLeft Q O.ties).symm fun s => o s.1 s.2))
  have hkey : List.ofFn key = (List.ofFn fun k => List.ofFn (src (O.inc k))).flatten ++
      demandBits L N ports hn nl slots v term O o := by
    change List.ofFn (Fin.append _ _) = _
    rw [List.ofFn_fin_append, ofFn_sliceFields_symm, ofFn_sliceFields_symm]
    simp only [Equiv.piCongrLeft_symm_apply]
    rfl
  have decode : decodeKey L N ports hn nl slots v term O sel (BitString.equivFin _ key) =
      ⟨sel, (here).2, o, src⟩ := by
    unfold decodeKey
    rw [Equiv.symm_apply_apply]
    simp only [key, Wi, Wt, Q, R, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    congr 1
    exact Equiv.apply_symm_apply _ src
  rw [← hkey, BitString.lsbValue_ofFn, mapSpec]
  simp only [List.getD_ofFn]
  rw [decode]

variable (bits : (e : Arc (n * 2 ^ p) d₀ r) →
    BitString (WidthNetwork.width (termNetwork L N hn nl slots term) e))
  (z : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)

/-- The selector map decodes the parameters of the grouped port map. -/
theorem encodes_mapSpec :
    ((mapSpec L N ports hn nl slots v term O bank).toSelectorMap fields).Encodes
      ((eval).selectParameters v z bits ()) (fun a => (bank.number () a).val)
      (refreshEnv L N ports hn nl slots v term bits z) := by
  refine SelectorMap.encodes_portTemplateSelect (T) (here).2
    ((P).localEnds (here) z (args bits).out (args bits).inc) (args bits).internal _ _
    (demandBits L N ports hn nl slots v term O) (fun a => (bank.number () a).val) O.inc
    rfl rfl rfl ?_ rfl ?_ ?_ ?_ ?_
  · simp only [SelectorMap.supplyBits, CopyMapSpec.toSelectorMap, mapSpec, List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_apply]
    rw [refreshFields_getD, read_recordPieces]
    exact ShrinkVertexStep.ofFn_snd_of_eq
      (sourceWord_of_prepare L N ports hn nl slots v term bits z
        (key := arcKey ports v (O.inc i)) rfl)
  · intro i sel
    simp only [CopyMapSpec.toSelectorMap, mapSpec, List.getD_ofFn]
    rfl
  · intro c
    simp only [CopyMapSpec.toSelectorMap, mapSpec, refreshChecks, List.mem_dedup,
      List.mem_flatMap, List.mem_finRange, true_and, List.mem_ofFn]
    constructor
    · rintro ⟨a, d, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨⟨a, x⟩, rfl⟩
      exact ⟨a, O.dirs x, by simp⟩
  · intro i
    simp only [CopyMapSpec.toSelectorMap, mapSpec]
    rw [List.getD_eq_getElem?_getD, List.map_map, List.getElem?_map, List.getElem?_range i.isLt,
      Option.map_some, Option.getD_some, Function.comp_apply]
    exact read_demandPieces L N ports hn nl slots v term O bits z i
  · intro sel src o
    exact table_mapSpec L N ports hn nl slots v term O bank sel src o

omit bits z

/-- The recipe of the stage data represents the selected refresh term at its position. -/
noncomputable def refreshRepresents :
    Represents (refreshData L N ports hn nl slots v term O bank).recipe (eval) v bank
      (fun bits => levelRec (next) v bits) (fun u bits => levelRec L u.val bits)
      (O.order.trans (finCongr (by simp [refreshData, refreshFields, CopyStageData.recipe])))
      ((ownerOrder L ports hn nl slots v).trans
        (finCongr (by simp [refreshData, CopyStageData.recipe]))) :=
  Represents.ofMaps _ _ v bank
    ((Equiv.ofUnique Unit (Fin 1)).trans
      (finCongr (by simp [refreshData, CopyStageData.recipe])))
    (hiddenWord L N ports hn nl slots v)
    (fun z bits key => by
      refine (read_recordPieces L N ports hn nl slots v term bits z O key).symm.trans ?_
      congr 1
      simp only [Fin.getElem_fin, CopyStageData.recipe, refreshData, refreshFields,
        List.getElem_map, List.getElem_ofFn]
      congr 2
      exact O.order.eq_symm_apply.mpr (Fin.ext rfl))
    (fun z bits u => by
      refine (read_oldOut L N ports hn nl slots v term bits z O u).trans ?_
      congr 1)
    (fun z bits m => by
      cases m
      convert encodes_mapSpec L N ports hn nl slots v term O bank bits z using 2
      · simp [CopyStageData.recipe, refreshData]
      · rfl)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
