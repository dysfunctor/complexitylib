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
  rw [place_heavyEnd O first outgoing bi.fst j, ← roleSite_AB O first outgoing bi.fst bi.snd, h]
  rfl

/-- A or B's old words, in the original thick widths and order. -/
def BundleOrder.abWords (x : (u : OldPosition X T L d) → G.OldArgs w u)
    (m : G.Motif) (outgoing : Bool) (j : Fin (quarter d)) : BitString (O.abWidths w m j) :=
  let a := O.abArc (O.motifOrder.symm m).fst j
  show BitString (w a) from
    if outgoing then srcField x a else G.move.symm_apply_apply a ▸ dstField x (G.move a)

/-- The true demand argument is the balanced slice of the true thick half-words. -/
theorem BundleOrder.fieldsAt_ab (hd : 0 < d)
    (x : (u : OldPosition X T L d) → G.OldArgs w u) (m : G.Motif) (outgoing : Bool) :
    (⟨targetWidth (O.demandAt w m) (abParty outgoing),
      O.fieldsAt w hd (srcField x) (dstField x) m (abParty outgoing)⟩ : PreparedWord) =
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

/-- Addresses of the already-produced old fields, in the thick concatenation order. -/
noncomputable def abSourceAddress {count : ℕ} (order : step.Records v ≃ Fin count)
    (i : Fin wires) : ℕ :=
  let key := step.abHalfKey v N term m outgoing partyEq i
  (eval).sourceAddress v h bits order (order key)

local notation "tape" => step.abTape v N term m
local notation "src[" order "]" =>
  step.abSourceAddress v N term m outgoing S grid h bits partyEq order

/-- Gather the selected bundle from the literal source bits of all its old half records. -/
theorem abGather_exec {w count rows dst : ℕ} (order : step.Records v ≃ Fin count)
    (mem : ℕ → ℕ) (image : TerminalRecordGather.RowImage (tape) rows dst mem src[order])
    (oldReads : ∀ (i : Fin wires) (j : Fin (size i)),
      mem (src[order] i + j.val) = (eval).sourceMemory v h bits order (src[order] i + j.val))
    (one : Fits w 1) (fit : Fits w (dst + (tape).extent)) :
    ∃ y, ExecWithin w TerminalRecordGather.code
      (TerminalRecordGather.initial rows wires mem) y (7 * (tape).extent + 13 * wires + 2) ∧
      (∀ j : Fin (tape).extent,
        y.mem (dst + j.val) = ((tape).pack (oldWords) j).toNat) ∧
      ∀ a, a < dst ∨ dst + (tape).extent ≤ a → y.mem a = mem a := by
  obtain ⟨y, run, reads, frame⟩ :=
    TerminalRecordGather.gather_exec (tape) mem src[order] image one fit
  refine ⟨y, run, fun j => ?_, frame⟩
  have loc := congrArg Fin.val ((finSigmaFinEquiv (n := (tape).lengths)).apply_symm_apply j)
  change (finSigmaFinEquiv (n := (tape).lengths)
    ((finSigmaFinEquiv (n := (tape).lengths)).symm j)).val = j.val at loc
  let cut := (finSigmaFinEquiv (n := (tape).lengths)).symm j
  let i := cut.fst
  let bit := cut.snd
  rw [finSigmaFinEquiv_apply, ← Packing.offset_id_eq_sum] at loc
  change Packing.offset (tape).lengths id i + bit.val = j.val at loc
  have value := step.sourceWord_abHalf v N term m outgoing S grid h bits partyEq i
  obtain ⟨_, oldBit⟩ := (eval).sourceMemory_word v h bits order
    (step.abHalfKey v N term m outgoing partyEq i) (oldWords i) value
  have packBit := congrFun ((tape).read_numberedSlice (oldWords) i) bit
  change (tape).pack (oldWords) ⟨Packing.offset (tape).lengths id i + bit.val, _⟩ =
    oldWords i bit at packBit
  have idx : (⟨Packing.offset (tape).lengths id i + bit.val, by rw [loc]; exact j.isLt⟩ :
      Fin (tape).extent) = j := Fin.ext loc
  rw [idx] at packBit
  rw [← loc, ← Nat.add_assoc]
  exact (reads i bit).trans ((oldReads i bit).trans ((oldBit bit).trans
    (congrArg Bool.toNat packBit).symm))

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
      have hp : 0 < 3 * wires := Nat.zero_lt_of_lt (Fin.isLt piece)
      have stop := (Packing.offset_add_le_sum (chunks) id piece).trans_eq
        (Fin.sum_balancedBlockSize (tape).extent hp)
      have hb := Nat.lt_of_lt_of_eq b.isLt (step.abDemand_width v N term m outgoing partyEq)
      exact (Nat.add_lt_add_left hb offset).trans_le stop⟩
    step.demandWord v N term (ContractionReads.actual _ _) h.1 m b =
      (tape).pack (oldWords) idx := by
  intro offset idx
  let Q := 3 * wires
  let hs : 0 < Q := Nat.zero_lt_of_lt (Fin.isLt piece)
  let arg := step.demandWord v N term (ContractionReads.actual _ _) h.1 m
  have fields :
      (⟨targetWidth old m.party, arg⟩ : PreparedWord) =
      ⟨(chunks) piece, sliceAtWidth (chunks) (Fin.sum_balancedBlockSize (tape).extent hs)
        ((tape).pack (oldWords)) piece⟩ := by
    change (⟨targetWidth old m.party,
      term.order.fieldsAt wide term.degree_pos (srcField (extendArgs h.1))
        (dstField (extendArgs h.1)) m.motif m.party⟩ : PreparedWord) = _
    rw [partyEq]
    exact Geometry.BundleOrder.fieldsAt_ab term.order wide term.degree_pos (extendArgs h.1)
      m.motif outgoing
  have transfer (u v : PreparedWord) (eq : u = v) (a : Fin u.1) (c : Fin v.1)
      (index : a.val = c.val) : u.2 a = v.2 c := by
    subst v
    exact congrArg u.2 (Fin.ext index)
  let k : Fin ((chunks) piece) :=
    ⟨b.val, Nat.lt_of_lt_of_eq b.isLt (step.abDemand_width v N term m outgoing partyEq)⟩
  exact (transfer _ _ fields b k rfl).trans
    (sliceAtWidth_apply (chunks) (Fin.sum_balancedBlockSize (tape).extent hs)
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
  · have hs : 0 < 3 * wires := Nat.zero_lt_of_lt (Fin.isLt piece)
    rw [step.abDemand_width v N term m outgoing partyEq, Nat.add_assoc]
    exact fit.of_le (Nat.add_le_add_left ((Packing.offset_add_le_sum (chunks) id piece).trans_eq
      (Fin.sum_balancedBlockSize (tape).extent hs)) scratch)
  · intro j
    rw [Nat.add_assoc]
    exact (packed _).trans (congrArg Bool.toNat
      (step.abDemand_bit v N term m outgoing h partyEq j).symm)

/-- Gather the authentic old thick halves, then pad precisely the selected balanced slice. -/
theorem abDemandRecord_exec {w count rows scratch : ℕ} (order : step.Records v ≃ Fin count)
    (mem : ℕ → ℕ) (image : TerminalRecordGather.RowImage (tape) rows scratch mem src[order])
    (oldReads : ∀ (i : Fin wires) (j : Fin (size i)),
      mem (src[order] i + j.val) = (eval).sourceMemory v h bits order (src[order] i + j.val))
    (one : Fits w 1) (fit : Fits w (scratch + (tape).extent)) :
    let raw := scratch + Packing.offset (chunks) id piece
    let dst := (eval).sourceAddress v h bits order (order demand)
    dst + padded ≤ scratch →
    ∃ y, ExecWithin w (NativeOrdered.followedBy TerminalRecordGather.code
        RotationMap.NativeRefreshPadding.code)
      (NativeOrdered.banks (TerminalRecordGather.initial rows wires mem)
        (RotationMap.NativeRefreshPadding.initial raw dst (targetWidth old m.party)
          padded mem).regs) y
          (7 * (tape).extent + 13 * wires + 2 +
            (7 * targetWidth old m.party + 4 * (padded - targetWidth old m.party) + 6)) ∧
      (∀ j : Fin padded, y.mem (dst + j.val) = (eval).sourceMemory v h bits order (dst + j.val)) ∧
      ∀ a, (a < dst ∨ dst + padded ≤ a) → (a < scratch ∨ scratch + (tape).extent ≤ a) →
        y.mem a = mem a := by
  intro raw dst before
  obtain ⟨g, gather, reads, gatherFrame⟩ :=
    step.abGather_exec v N term m outgoing S grid h bits partyEq order mem image oldReads one fit
  obtain ⟨sourceFit, rawRead⟩ := step.abDemand_read v N term m outgoing h partyEq g.mem reads fit
  obtain ⟨p, pad, value, padFrame⟩ := step.demandRecord_exec_separated N term S grid v h bits m
    order raw g.mem rawRead one (Or.inr (before.trans (Nat.le_add_right ..))) sourceFit
    (fit.of_le (before.trans (Nat.le_add_right ..)))
  obtain ⟨y, run, output⟩ := NativeOrdered.followedBy_exec gather pad
  refine ⟨y, run, ?_, ?_⟩
  · rw [output]
    exact value
  · intro a oa ob
    rw [output, padFrame a oa, gatherFrame a ob]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
