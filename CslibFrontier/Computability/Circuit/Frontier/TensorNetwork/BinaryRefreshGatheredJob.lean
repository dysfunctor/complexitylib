/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedSourceImage

/-!
# The gathered argument tape of a selected refresh port

The dense tie and incident expander arguments are physical slices of the
prepared record tape. After the native gather, the port reads its actual
selected scalar coordinates through the same references and record order.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Cslib.WordRAM PartyTensor PortRefresh RotationMap
open SixPartyLayout.NativeMotifInput SixPartyLayout.NativeMotifInput.TerminalRecordGather

variable {K D : Type} [Field K] {n p r d₀ pad : ℕ}
  {L : Level n (2 ^ p) (p + r)} {N : L.Network K}
  {ports : RotationMap (Fin (2 ^ p)) D} {hn : 2 ≤ 2 ^ p}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀}
  (term : (plan L N).PortTerm (G := ports) (K := K))
  (v : Fin (n * 2 ^ p) × BitString r)

/-- The physical refresh node of the selected numbered position. -/
abbrev physicalNode := (output L ports hn nl slots).nodes.symm v

local notation "node" => physicalNode (L := L) (ports := ports) (hn := hn)
  (nl := nl) (slots := slots) v
local notation "evaluator" => preparedTerm (hn := hn) (nl := nl) (slots := slots) term

/-- References to every dense tie and expander field consumed by one port. -/
structure JobFields (outside extent : ℕ) where
  /-- Literal slice of the numbered dense tie word. -/
  tie : (e : RefreshTie (Fin (2 ^ p))) → (i : {j : Fin 2 //
    ![tieSrc e, tieDst e] j = (finProdFinEquiv.symm v.1).2}) →
    FieldRef outside extent ((plan L N).blockWidth (node).1 e)
  /-- Literal slice of the numbered incident field, including its selector header. -/
  arc : (e : ports.PortArcs (finProdFinEquiv.symm v.1).2) →
    FieldRef outside extent (term.width (node).1 e.val)

variable (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)
  (bits : (e : Arc (n * 2 ^ p) d₀ r) → BitString ((termNetwork L N hn nl slots term).width e))
  {count : ℕ} (order : Records (ports := ports) (pad := pad) v ≃ Fin count)
  {outside : ℕ}

/-- Build the references at the actual record locations and argument widths. -/
noncomputable def jobFields :
    JobFields (hn := hn) (nl := nl) (slots := slots) term v outside
      ((evaluator).sourceLayout v h bits order).extent where
  tie e i :=
    let args := incidentArguments L N hn nl slots term v bits
    let word := (plan L N).localEnds node h args.out args.inc e i
    (evaluator).preparedRef v h bits order (.tie e i) word rfl
  arc e :=
    let args := incidentArguments L N hn nl slots term v bits
    (evaluator).preparedRef v h bits order (.arc e)
      (args.internal e) rfl

/-- Decode one port's selected labels by reading only its physical argument references. -/
def JobFields.labels {extent : ℕ}
    (ref : JobFields (hn := hn) (nl := nl) (slots := slots) term v outside extent)
    (exterior : BitString outside) (tape : BitString extent) :
    Option (Fin (term.parameters node).copies → (term.parameters node).Parameter) :=
  term.select node (fun e i => FieldRef.read exterior tape (ref.tie e i))
    (fun e => FieldRef.read exterior tape (ref.arc e))

/-- The referenced fields supply the original tie words and arc strings on the packed tape. -/
theorem jobFields_labels (exterior : BitString outside) :
    JobFields.labels term v (jobFields term v h bits order) exterior
      (((evaluator).sourceLayout v h bits order).pack ((evaluator).sourceWords v h bits order)) =
      (evaluator).selectParameters v h bits () := by
  unfold JobFields.labels jobFields
  let args := incidentArguments L N hn nl slots term v bits
  change _ = term.select node ((plan L N).localEnds node h args.out args.inc) args.internal
  apply congrArg₂ (term.select node)
  · funext e i
    exact (evaluator).read_preparedRef v h bits order exterior
      (.tie e i)
      ((plan L N).localEnds node h args.out args.inc e i) rfl
  · funext e
    exact (evaluator).read_preparedRef v h bits order exterior
      (.arc e) (args.internal e) rfl

/-- The charged native gather installs a tape whose referenced port arguments decode the
exact refresh coordinates of the same selected contraction term. -/
theorem gather_jobFields_labels (exterior : BitString outside) {w : ℕ} (hOne : Fits w 1)
    (hEnd : Fits w ((evaluator).outputBase v h bits order +
      ((evaluator).sourceLayout v h bits order).extent)) :
    let layout := (evaluator).sourceLayout v h bits order
    let mem := (evaluator).sourceMemory v h bits order
    let dst := (evaluator).outputBase v h bits order
    ∃ y, ExecWithin w code (initial 0 count mem) y (7 * layout.extent + 13 * count + 2) ∧
      JobFields.labels term v (jobFields term v h bits order) exterior (readTape layout dst y.mem) =
        (evaluator).selectParameters v h bits () ∧
      ∀ q, q < dst ∨ dst + layout.extent ≤ q → y.mem q = mem q := by
  obtain ⟨y, run, packed, frame⟩ := (evaluator).preparedGather_exec v h bits order hOne hEnd
  exact ⟨y, run, by rw [packed]; exact jobFields_labels term v h bits order exterior, frame⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
