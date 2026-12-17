/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDSource
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkExteriorPlacement

/-!
# Read the actual ordered thick-wire arguments of a prepared AB demand

A reads outgoing thick halves. B reads incoming thick halves. Both take the
same balanced slice of the old bundle's concatenation.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout NativeMotifInput

variable {X T L : Type} {d : ℕ} [AddGroup T] {G : Geometry X T L d}

/-- The outgoing thick end is party A and the incoming thick end is party B. -/
def abParty (outgoing : Bool) : Party := if outgoing then .a else .b

variable (O : G.BundleOrder) (w : Dart X T L d → ℕ)

/-- The original thick widths in their concatenation order for this motif. -/
def BundleOrder.abWidths (m : G.Motif) (j : Fin (quarter d)) : ℕ :=
  w (O.abArc (O.motifOrder.symm m).fst j)

/-- The actual end of the thick half-wire used by A or B. -/
def BundleOrder.abDart (m : G.Motif) (outgoing : Bool) (j : Fin (quarter d)) :
    Dart X T L d :=
  let a := O.abArc (O.motifOrder.symm m).fst j
  if outgoing then a else G.move a

/-- The selected thick half is owned by exactly the party's packed tensor. -/
theorem BundleOrder.abDart_owner (m : G.Motif) (first outgoing : Bool) (j : Fin (quarter d)) :
    G.relocate first (oldPosition (O.abDart m outgoing j)) =
      G.roleSite first m (site first (abParty outgoing)) := by
  rw [relocate_oldPosition]
  let bi := O.motifOrder.symm m
  have h : (O.motif bi.fst bi.snd).val = m := O.motifOrder.apply_symm_apply m
  change G.place first (if outgoing then O.abArc bi.fst j else G.move (O.abArc bi.fst j)) = _
  rw [O.place_abArc_eq_roleSite first outgoing bi.fst bi.snd j, h]
  rfl

/-- A or B's old words, in the original thick widths and order. -/
def BundleOrder.abWords (x : (u : OldPosition X T L d) → G.OldArgs w u)
    (m : G.Motif) (outgoing : Bool) (j : Fin (quarter d)) : BitString (O.abWidths w m j) :=
  let a := O.abArc (O.motifOrder.symm m).fst j
  show BitString (w a) from
    if outgoing then srcField x a else G.move.symm_apply_apply a ▸ dstField x (G.move a)

/-- The true demand argument is the balanced slice of the true thick half-words. -/
theorem BundleOrder.fieldsAt_ab
    (x : (u : OldPosition X T L d) → G.OldArgs w u) (m : G.Motif) (outgoing : Bool) :
    (⟨targetWidth (O.demandAt w m) (abParty outgoing),
      O.fieldsAt w (srcField x) (dstField x) m (abParty outgoing)⟩ : PreparedWord) =
      ⟨_, bundlePieces (O.abWidths w m) (by have := (O.motifOrder.symm m).snd.isLt; omega)
        (O.abWords w x m outgoing) (O.motifOrder.symm m).snd⟩ := by
  cases outgoing <;> rfl

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout NativeMotifInput WordRAM PlacementTable

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  {K : Type} [Field K] (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
  (outgoing : Bool)

local notation "d" => 2 ^ j
local notation "wires" => quarter d
local notation "wide" => WidthNetwork.width (step.inputNetwork N)

omit [Field K] in
private theorem abHalf_owner (partyEq : m.party = abParty outgoing) (i : Fin wires) :
    step.geometry.relocate step.layout
      (oldPosition (term.order.abDart m.motif outgoing i)) = step.outputNumbering.nodes.symm v := by
  rw [term.order.abDart_owner, ← partyEq, m.roleSite_eq]

/-- Each thick component of the AB bundle has an actual canonical old-half record. -/
def abHalfKey (partyEq : m.party = abParty outgoing) (i : Fin wires) : step.Records v :=
  step.orientedHalfKey v (term.order.abDart m.motif outgoing i) (!outgoing)
    (step.abHalf_owner v N term m outgoing partyEq i)

variable (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (h : step.PreparedHidden N term v)
  (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
    BitString ((step.outputNumbering.network term.network).width a))
  (partyEq : m.party = abParty outgoing)

local notation "eval" => step.preparedTerm N term S grid
local notation "size" => term.order.abWidths wide m.motif
local notation "oldWords" => term.order.abWords wide (extendArgs (Prod.fst h)) m.motif outgoing

/-- The ordered canonical old-half record has the exact bits and width of its thick word. -/
theorem sourceWord_abHalf (i : Fin wires) :
    (eval).sourceWord v h bits (step.abHalfKey v N term m outgoing partyEq i) =
      ⟨size i, oldWords i⟩ := by
  have read := step.sourceWord_orientedHalf v (term.order.abDart m.motif outgoing i)
    N term S grid h bits (!outgoing) (step.abHalf_owner v N term m outgoing partyEq i)
  refine read.trans ?_
  let a := term.order.abArc (term.order.motifOrder.symm m.motif).fst i
  cases outgoing
  · rw [ite_eq_left (show (!false) = true from rfl)]
    change (⟨wide (step.geometry.move.symm (step.geometry.move a)),
      dstField (extendArgs h.1) (step.geometry.move a)⟩ : PreparedWord) =
      ⟨wide a, step.geometry.move.symm_apply_apply a ▸ dstField (extendArgs h.1)
        (step.geometry.move a)⟩
    have transfer {b c} (eq : b = c) (x : BitString (wide b)) :
        (⟨wide b, x⟩ : PreparedWord) = ⟨wide c, eq ▸ x⟩ := by
      cases eq
      rfl
    exact transfer (step.geometry.move.symm_apply_apply a) _
  · rw [ite_eq_right (by decide : ¬ (!true) = true)]
    rfl

/-- The physical concatenation of the thick old words in the selected bundle. -/
abbrev abTape : FieldTape (Fin wires) wires := ⟨Equiv.refl _, size⟩

local notation "tape" => step.abTape v N term m
local notation "src[" order "]" =>
  step.abSourceAddress v N term m outgoing S grid h bits partyEq order

local notation "piece" => Prod.snd (term.order.motifOrder.symm m.motif)
local notation "chunks" =>
  fun i : Fin (3 * wires) => Fin.balancedBlockSize (FieldTape.extent (tape)) (3 * wires) i
local notation "old" => term.order.demandAt wide m.motif
local notation "padded" =>
  gridCopies old S.resolution S.power *
    targetWidth (fun e => S.power * Fin.val (grid.direction m.motif e)) m.party
local notation "demand" => step.partyKey v m (Sum.inr (Sum.inl ()))

omit [Field K] in
/-- The selected AB slice length is its actual unpadded demand width. -/
theorem abDemand_width (partyEq : m.party = abParty outgoing) :
    targetWidth old m.party = (chunks) piece := by
  rw [partyEq]
  cases outgoing <;> rfl

omit [Field K] in
/-- The selected AB field reads at its exclusive-prefix offset, even across old wires. -/
theorem abDemand_bit (partyEq : m.party = abParty outgoing) (b : Fin (targetWidth old m.party)) :
    let offset := Packing.offset (chunks) id piece
    let idx : Fin (tape).extent := ⟨offset + b.val, by
      have hb := Nat.lt_of_lt_of_eq b.isLt (step.abDemand_width v N term m outgoing partyEq)
      exact (Nat.add_lt_add_left hb offset).trans_le (pieceOffset_add_le _ piece)⟩
    step.demandWord v N term (ContractionReads.actual _ _) h.1 m b =
      (tape).pack (oldWords) idx := by
  intro offset idx
  let arg := step.demandWord v N term (ContractionReads.actual _ _) h.1 m
  have fields :
      (⟨targetWidth old m.party, arg⟩ : PreparedWord) =
      ⟨(chunks) piece, sliceAtWidth (chunks) (Fin.sum_balancedBlockSize (tape).extent (piece).pos)
        ((tape).pack (oldWords)) piece⟩ := by
    change (⟨targetWidth old m.party,
      term.order.fieldsAt wide (srcField (extendArgs h.1))
        (dstField (extendArgs h.1)) m.motif m.party⟩ : PreparedWord) = _
    rw [partyEq]
    exact Geometry.BundleOrder.fieldsAt_ab term.order wide (extendArgs h.1)
      m.motif outgoing
  have transfer (u v : PreparedWord) (eq : u = v) (a : Fin u.1) (c : Fin v.1)
      (index : a.val = c.val) : u.2 a = v.2 c := by
    subst v
    exact congrArg u.2 (Fin.ext index)
  let k : Fin ((chunks) piece) :=
    ⟨b.val, Nat.lt_of_lt_of_eq b.isLt (step.abDemand_width v N term m outgoing partyEq)⟩
  exact (transfer _ _ fields b k rfl).trans
    (sliceAtWidth_apply (chunks) (Fin.sum_balancedBlockSize (tape).extent (piece).pos)
      ((tape).pack (oldWords)) piece k)

omit [Field K] in
/-- The gathered bundle contains the selected demand slice within the packed tape. -/
theorem abDemand_read {w scratch : ℕ} (partyEq : m.party = abParty outgoing) (mem : ℕ → ℕ)
    (packed : ∀ j : Fin (tape).extent, mem (scratch + j.val) = ((tape).pack (oldWords) j).toNat)
    (fit : Fits w (scratch + (tape).extent)) :
    let pos := scratch + Packing.offset (chunks) id piece
    Fits w (pos + targetWidth old m.party) ∧ ∀ j : Fin (targetWidth old m.party),
      mem (pos + j.val) =
        (step.demandWord v N term (ContractionReads.actual _ _) h.1 m j).toNat := by
  constructor
  · rw [step.abDemand_width v N term m outgoing partyEq, Nat.add_assoc]
    exact fit.of_le (Nat.add_le_add_left (pieceOffset_add_le _ piece) scratch)
  · intro j
    rw [Nat.add_assoc]
    exact (packed _).trans (congrArg Bool.toNat
      (step.abDemand_bit v N term m outgoing h partyEq j).symm)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
