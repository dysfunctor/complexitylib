/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRecordAddresses
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnedShrinking
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexPlacement

/-!
# The numbered port records of original tensor callbacks

The selected shrinking callback assembles the original dart assignment from
its two lists of independent half-fields. The selected record at each original
port keeps its exact key and word through later contraction and refresh steps.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

private theorem transport_packedWord {A : Type} (width : A → ℕ) {a b : A}
    (h : a = b) (word : BitString (width a)) :
    (⟨width b, h ▸ word⟩ : PreparedWord) = ⟨width a, word⟩ := by
  cases h
  rfl

private theorem oldAssignment_departure {X T L : Type} {d : ℕ} [AddGroup T]
    [DecidableEq X] [DecidableEq T] [DecidableEq L] (G : Geometry X T L d)
    (width : Dart X T L d → ℕ) (u : OldPosition X T L d) (args : G.OldArgs width u)
    (slot : Fin d) :
    G.oldAssignment width u args (incidentDart u slot) = args.1 slot := by
  cases u
  simp [Geometry.oldAssignment, incidentDart, oldPosition, incidentSlot]

private theorem oldAssignment_arrival {X T L : Type} {d : ℕ} [AddGroup T]
    [DecidableEq X] [DecidableEq T] [DecidableEq L] (G : Geometry X T L d)
    (width : Dart X T L d → ℕ) (u : OldPosition X T L d) (args : G.OldArgs width u)
    (slot : Fin d) (noLoop : oldPosition (G.move.symm (incidentDart u slot)) ≠ u) :
    G.oldAssignment width u args (G.move.symm (incidentDart u slot)) = args.2 slot := by
  let e := G.move.symm (incidentDart u slot)
  have hit : G.move e = incidentDart u slot := G.move.apply_symm_apply _
  have hAt : oldPosition (G.move e) = u := (congrArg oldPosition hit).trans (by cases u; rfl)
  have hSlot : incidentSlot (G.move e) = slot := (congrArg incidentSlot hit).trans (by cases u; rfl)
  change G.oldAssignment width u args e = _
  rw [Geometry.oldAssignment, dite_eq_right noLoop, dite_eq_left hAt]
  have hDart := (congrArg G.move.symm (incident_eq (G.move e) u hAt)).trans
    (G.move.symm_apply_apply e)
  exact eq_of_heq ((eqRec_heq (φ := fun a => BitString (width a)) hDart
    (args.2 (incidentSlot (G.move e)))).trans (congr_arg_heq args.2 hSlot))

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  (v : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r)
  {K : Type} (N : A.Network K)
  (u : {u // step.place u = v})
  (args : step.geometry.OldArgs (step.inputNetwork N).width (step.fiberEquiv v u).val)

private theorem originalArguments_numberedWord (e : Arc n (2 ^ j) (shrinkBits j r)) :
    let num := inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute
    let assignment := step.geometry.oldAssignment (step.inputNetwork N).width
      (step.fiberEquiv v u).val args
    (⟨N.width e, step.originalArguments N v (step.fiberEquiv v u) args e⟩ :
      PreparedWord) = ⟨(step.inputNetwork N).width (num.edges e), assignment (num.edges e)⟩ := by
  intro num assignment
  let transported (b) : BitString (N.width (num.edges.symm b)) := assignment b
  change (⟨N.width e, (Equiv.piCongrLeft' (fun a => BitString (N.width a)) num.edges).symm
    transported e⟩ : PreparedWord) = ⟨N.width (num.edges.symm (num.edges e)),
      transported (num.edges e)⟩
  rw [Equiv.piCongrLeft'_symm_apply]
  exact transport_packedWord N.width (num.edges.symm_apply_apply e) _

/-- The original callback reads the supplied departure half-field on that
same numbered dart. Equality of packed words includes equality of widths. -/
theorem originalArguments_departure (slot : Fin (2 ^ j)) :
    let a := ((u.val.1, slot), u.val.2)
    (⟨N.width a, step.originalArguments N v (step.fiberEquiv v u) args a⟩ : PreparedWord) =
      ⟨_, args.1 slot⟩ := by
  intro a
  apply (step.originalArguments_numberedWord v N u args a).trans
  let num := inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute
  let site := (step.fiberEquiv v u).val
  change (⟨(step.inputNetwork N).width (incidentDart site slot),
    step.geometry.oldAssignment (step.inputNetwork N).width site args (incidentDart site slot)⟩ :
    PreparedWord) = ⟨_, args.1 slot⟩
  rw [oldAssignment_departure]

/-- The original callback reads the supplied arrival half-field on the
inverse-routed dart. The level's loop-free base forces the arrival branch. -/
theorem originalArguments_arrival (slot : Fin (2 ^ j)) :
    let atSlot := ((u.val.1, slot), u.val.2)
    let a := A.route.symm atSlot
    (⟨N.width a, step.originalArguments N v (step.fiberEquiv v u) args a⟩ : PreparedWord) =
      ⟨_, args.2 slot⟩ := by
  intro atSlot a
  apply (step.originalArguments_numberedWord v N u args a).trans
  let num := inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute
  let pos := (step.fiberEquiv v u).val
  let dest := incidentDart pos slot
  have route : step.geometry.move (num.edges a) = num.edges (A.route a) :=
    step.inputRoute a.1 a.2
  have arrives : A.route a = atSlot := A.route.apply_symm_apply atSlot
  have oldArc : num.edges a = step.geometry.move.symm dest := by
    apply step.geometry.move.injective
    rw [route, arrives, Equiv.apply_symm_apply]
    rfl
  have noLoop : oldPosition (step.geometry.move.symm dest) ≠ pos := by
    intro same
    rw [← oldArc, num.source_eq] at same
    have hSite : BinaryLane.site a = u.val := num.nodes.injective same
    have hOrigin := congrArg Prod.fst hSite
    have hTarget := congrArg (fun e => (BinaryLane.site e).1) arrives
    exact A.loopless a.1 (hTarget.trans hOrigin.symm)
  change (⟨(step.inputNetwork N).width (num.edges a),
    step.geometry.oldAssignment (step.inputNetwork N).width pos args (num.edges a)⟩ :
    PreparedWord) = _
  rw [oldArc]
  rw [oldAssignment_arrival _ _ _ _ _ noLoop]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

/-- An outgoing slot reads its dart and an incoming slot reads its inverse-routed dart. -/
@[expose] def Level.halfArc {n degree bits : ℕ} (A : Level n degree bits)
    (v : NumberedPosition n bits) (slot : Fin degree ⊕ Fin degree) : Arc n degree bits :=
  slot.elim (fun i => ((v.1, i), v.2)) (fun i => A.route.symm ((v.1, i), v.2))


variable {n degree bits : ℕ} {K W F : Type} [CommSemiring K]
  {A : Level n degree bits} {N : A.Network K}
  {src dst : F → W} {M : WidthNetwork src dst K}
  {place : NumberedPosition n bits → W} {records : RecordFamily W}

/-- One physical prepared key for each original half-port, carrying the
exact width and word read by that original occurrence. -/
structure OriginalPortRecords
    (eval : PreparedContraction N M place records.Address) where
  /-- The terminal key of this original outgoing or incoming slot. -/
  key : ∀ v, {u // place u = v} → Fin degree ⊕ Fin degree → records.Address v
  /-- The key reads the corresponding word of the same callback on every hidden choice. -/
  read_at : ∀ v h edgeBits u i,
    eval.prepare v h edgeBits (key v u i) =
      some ⟨N.width (A.halfArc u.val i), eval.oldAssignment v h edgeBits u (A.halfArc u.val i)⟩

namespace OriginalPortRecords

/-- Transport the selected records along equality of the numbered output network. -/
def castNetwork {a : PreparedContraction N M place records.Address}
    (ports : OriginalPortRecords a) {M' : WidthNetwork src dst K} (eq : M = M') :
    OriginalPortRecords (eq ▸ a : PreparedContraction N M' place records.Address) := by
  cases eq
  exact ports

variable {U H : Type} [Finite W] {outSrc outDst : H → U} {T : WidthNetwork outSrc outDst K}
  {last : W → U} {final : RecordFamily U}

/-- Lift every original key through the actual record transfer, keeping the
word read by the composed callback. -/
noncomputable def append
    {a : PreparedContraction N M place records.Address}
    (initial : OriginalPortRecords a)
    (b : PreparedContraction M T last final.Address)
    (transfer : RecordTransfer records final last) :
    OriginalPortRecords (a.append b transfer.embedAt transfer.recover) where
  key v u i :=
    let owned := PreparedContraction.composeFiber place last v u
    transfer.embedAt v owned.1 (initial.key owned.1.val owned.2 i)
  read_at v h edgeBits u i := by
    simp only [PreparedContraction.append]
    rw [transfer.recover_embedAt]
    let owned := PreparedContraction.composeFiber place last v u
    exact initial.read_at owned.1.val (h.2 owned.1)
      (b.oldAssignment v h.1 edgeBits owned.1) owned.2 i

end OriginalPortRecords

namespace ShrinkVertexStep

open Geometry SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  {K : Type} [Field K] (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (source : RecordFamily (NumberedPosition n (shrinkBits j r)))

/-- The first shrinking step uses its actual half-slot records for the
original callback's outgoing and incoming words. -/
noncomputable def originalPortRecords :
    OriginalPortRecords
      (records := step.terminalRecords source)
      ((step.preparedTerm N term S grid).rekey (fun _ => Sum.inl)
        (fun _ => Sum.elim some (fun _ => none))) where
  key v u i := .inl (step.halfKey v u i)
  read_at v h _ u i := by
    let args := h.1 (step.fiberEquiv v u)
    cases i with
    | inl slot => exact congrArg some (step.originalArguments_departure v N u args slot).symm
    | inr slot => exact congrArg some (step.originalArguments_arrival v N u args slot).symm

end ShrinkVertexStep

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
