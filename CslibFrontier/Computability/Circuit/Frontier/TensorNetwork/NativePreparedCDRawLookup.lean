/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDOrdinal
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnedShrinking
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDSource
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPhysicalExpansion
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkOldWireKernel
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkBundleDemand
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyLayout

/-!
# Native raw pointer and width of a CD argument

A CD request reads the selected original endpoint from the actual numbered
route. Its width uses the original departure. Its pointer uses the globally
numbered oriented old half-wire, exactly like the old-record writer.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativePreparedCDRawLookup

open WordRAM Geometry SixPartyLayout PlacementTable

/-- The original numbered route, width and raw hidden pointer tables. -/
structure Arrays where
  routes : ℕ
  widths : ℕ
  hidden : ℕ

private abbrev routes : Fin 19 := 0
private abbrev widths : Fin 19 := 1
private abbrev hidden : Fin 19 := 2
private abbrev wire : Fin 19 := 3
private abbrev incoming : Fin 19 := 4
private abbrev degree : Fin 19 := 5
private abbrev lanes : Fin 19 := 6
private abbrev zero : Fin 19 := 7
private abbrev endpoint : Fin 19 := 8
private abbrev ptr : Fin 19 := 9
private abbrev baseSlot : Fin 19 := 10
private abbrev pos : Fin 19 := 11
private abbrev lane : Fin 19 := 12
private abbrev slot : Fin 19 := 13
private abbrev stride : Fin 19 := 14
private abbrev offset : Fin 19 := 15

/-- Oriented index in the old hidden pointer bank. -/
abbrev halfWire : Fin 19 := 16

/-- Raw input pointer to this CD half-wire. -/
abbrev raw : Fin 19 := 17

/-- The original unpadded CD argument width. -/
abbrev fieldWidth : Fin 19 := 18

private def choose : Code .exact 19 := .branch (.lt zero incoming)
  (ram_exact[ptr ← routes + wire; endpoint ← *ptr])
  (.op (.copy endpoint wire))

private def read : Code .exact 19 := ram_exact[
  baseSlot ← endpoint / lanes; lane ← endpoint % lanes;
  pos ← baseSlot / degree; pos ← pos * lanes; pos ← pos + lane;
  slot ← baseSlot % degree; stride ← degree + degree; halfWire ← pos * stride;
  offset ← incoming * degree; halfWire ← halfWire + offset; halfWire ← halfWire + slot;
  ptr ← hidden + halfWire; raw ← *ptr;
  ptr ← widths + wire; fieldWidth ← *ptr]

/-- Fixed lookup for either endpoint of the same original CD arc. -/
def code : Code .exact 19 := .seq choose read

/-- Start from the actual numbered CD source ordinal and side bit. -/
@[expose] def initial (T : Arrays) (d h wire : ℕ) (toTarget : Bool) (mem : ℕ → ℕ) : Data 19 :=
  ⟨![T.routes, T.widths, T.hidden, wire, toTarget.toNat, d, h, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem⟩

private theorem halfWire_lt {n d r : ℕ} (a : Arc n d r) (atTarget : Bool) :
    halfWireOrdinal d (2 ^ r) (arcNumber n d r a).val atTarget < n * 2 ^ r * (d + d) := by
  let s : Fin d := let ((_, s), _) := a; s
  let p := positionNumber n r (site a)
  let k := finSumFinEquiv (if atTarget then .inr s else .inl s : Fin d ⊕ Fin d)
  have decoded := halfWireOrdinal_arc a atTarget
  change halfWireOrdinal d (2 ^ r) (arcNumber n d r a).val atTarget =
    p.val * (d + d) + k.val at decoded
  rw [decoded]
  simpa only [Nat.mul_comm (d + d)] using Nat.mul_add_lt_mul_of_lt_of_lt p.isLt k.isLt

/-- Read the actual raw hidden pointer and original width from the runtime numbered tapes. -/
theorem exec {n d r w : ℕ} {A : Level n d r} {K : Type} (N : A.Network K)
    (T : Arrays) (a : Arc n d r) (toTarget : Bool) (mem : ℕ → ℕ)
    (routeAt : mem (T.routes + (arcNumber n d r a).val) =
      (arcNumber n d r (A.route a)).val)
    (widthAt : mem (T.widths + (arcNumber n d r a).val) = N.width a)
    (routeFit : Fits w (T.routes + n * d * 2 ^ r))
    (widthFit : Fits w (T.widths + n * d * 2 ^ r))
    (hiddenFit : Fits w (T.hidden + n * 2 ^ r * (d + d))) :
    let e := if toTarget then A.route a else a
    let ordinal := halfWireOrdinal d (2 ^ r) (arcNumber n d r e).val toTarget
    ∃ y, ExecWithin w code (initial T d (2 ^ r) (arcNumber n d r a).val toTarget mem) y 18 ∧
      y.regs halfWire = ordinal ∧ y.regs raw = mem (T.hidden + ordinal) ∧
      y.regs fieldWidth = N.width a ∧ y.mem = mem := by
  intro e ordinal
  let aWord := (arcNumber n d r a).val
  let eWord := (arcNumber n d r e).val
  let L := 2 ^ r
  let x := initial T d L aWord toTarget mem
  have aLt := (arcNumber n d r a).isLt
  have eLt := (arcNumber n d r e).isLt
  have dPos : 0 < d := by obtain ⟨⟨_, k⟩, _⟩ := a; exact Nat.zero_lt_of_lt k.isLt
  have lPos : 0 < L := Nat.two_pow_pos _
  have source' : Fits w (n * d * L) := widthFit.of_le (Nat.le_add_left ..)
  have endpointFit : Fits w eWord := source'.of_le eLt.le
  have routeRoom : Fits w (T.routes + aWord) := routeFit.of_le (Nat.add_le_add_left aLt.le _)
  have widthRoom : Fits w (T.widths + aWord) := widthFit.of_le (Nat.add_le_add_left aLt.le _)
  obtain ⟨z, select, zEnd, zMem⟩ : ∃ z, ExecWithin w choose x z 3 ∧
      z.regs endpoint = eWord ∧ z.mem = mem := by
    apply WP.exists_execWithin
    cases toTarget <;>
      wram_exec [choose, x, initial, zero, incoming, routes, wire, Matrix.cons_val, routeRoom]
    · exact ⟨rfl, rfl⟩
    · exact ⟨routeAt, rfl⟩
  have keep (i : Fin 19) (hi : i.val < 8) : z.regs i = x.regs i :=
    select.regs_eq (Code.preserves_of_preservesAllPred (P := fun k => k.val < 8) (by decide) i hi)
  have atHidden : z.regs hidden = T.hidden := keep hidden (by decide)
  have atWidths : z.regs widths = T.widths := keep widths (by decide)
  have atWire : z.regs wire = aWord := keep wire (by decide)
  have atDegree : z.regs degree = d := keep degree (by decide)
  have atLanes : z.regs lanes = L := keep lanes (by decide)
  have atIncoming : z.regs incoming = toTarget.toNat := keep incoming (by decide)
  let b := eWord / L
  let p := b / d * L + eWord % L
  let s := b % d
  let off := toTarget.toNat * d
  have ordinalEq : p * (d + d) + off + s = ordinal := by
    change p * (d + d) + off + s = p * (d + d) + (if toTarget then d else 0) + s
    cases toTarget <;> simp [off]
  have halfLt := halfWire_lt e toTarget
  have halfFit : Fits w ordinal := hiddenFit.of_le
    (halfLt.le.trans (Nat.le_add_left ..))
  have boundB : Fits w b := endpointFit.of_le (Nat.div_le_self ..)
  have boundLane : Fits w (eWord % L) := endpointFit.of_le (Nat.mod_le ..)
  have boundBase : Fits w (b / d) := boundB.of_le (Nat.div_le_self ..)
  have scaled : b / d * L ≤ b * L := Nat.mul_le_mul_right _ (Nat.div_le_self ..)
  have sum : b * L + eWord % L = eWord := by
    dsimp [b]
    rw [Nat.mul_comm (eWord / L) L, Nat.add_comm]
    exact Nat.mod_add_div ..
  have boundPos : Fits w p := endpointFit.of_le ((Nat.add_le_add_right scaled _).trans_eq sum)
  have boundScaled : Fits w (b / d * L) := boundPos.of_le (Nat.le_add_right ..)
  have boundSlot : Fits w s := boundB.of_le (Nat.mod_le ..)
  have dLe : d + d ≤ n * L * (d + d) := by
    have nPos : 0 < n := by obtain ⟨⟨u, _⟩, _⟩ := a; exact Nat.zero_lt_of_lt u.isLt
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (d + d) (Nat.mul_pos nPos lPos)
  have strideRoom : Fits w (d + d) := hiddenFit.of_le (dLe.trans (Nat.le_add_left ..))
  have boundOffset : Fits w off := strideRoom.of_le (by
    dsimp [off]
    cases toTarget <;> simp)
  have boundStart : Fits w (p * (d + d)) := halfFit.of_le (by omega)
  have boundMiddle : Fits w (p * (d + d) + off) := halfFit.of_le (by omega)
  have halfRoom : Fits w (T.hidden + ordinal) := hiddenFit.of_le
    (Nat.add_le_add_left halfLt.le _)
  have nativeWidth : mem (T.widths + aWord) = N.width a := widthAt
  obtain ⟨y, run, id, pointer, width, frame⟩ : ∃ y, ExecWithin w read z y 15 ∧
      y.regs halfWire = ordinal ∧ y.regs raw = mem (T.hidden + ordinal) ∧
      y.regs fieldWidth = N.width a ∧ y.mem = mem := by
    wram_exec [read, zEnd, zMem, atHidden, atWidths, atWire, atDegree, atLanes, atIncoming,
      dPos, lPos, boundB, boundLane, boundBase, boundScaled, boundPos, boundSlot, strideRoom,
      boundStart, boundOffset, boundMiddle, ordinalEq, halfFit, halfRoom, widthRoom, nativeWidth,
      b, p, s, off]
    exact ⟨rfl, rfl, rfl, zMem⟩
  exact ⟨y, select.seq run, id, pointer, width, frame⟩

/-- The original raw lookup bank after loading the supplied table cell. -/
abbrev bank (i : Fin 19) : Fin 20 := Fin.castAdd 1 i

/-- Load the original departing ordinal, then look up its oriented half-wire. -/
def fromAddressCode : Code .exact 20 :=
  .seq (.op (.load (bank wire) 19)) (code.rename bank)

/-- The initial address denotes the literal ordered-bundle or CD-descriptor word. -/
def fromAddressInitial (T : Arrays) (d h address : ℕ) (toTarget : Bool) (mem : ℕ → ℕ) :
    Data 20 :=
  NativeOrdered.banks (initial T d h 0 toTarget mem) (fun _ : Fin 1 => address)

/-- The literal stored ordinal enters the native lookup without an initialized wire register. -/
theorem exec_fromAddress {n d r w : ℕ} {A : Level n d r} {K : Type} (N : A.Network K)
    (T : Arrays) (a : Arc n d r) (toTarget : Bool) (address : ℕ) (mem : ℕ → ℕ)
    (sourceAt : mem address = (arcNumber n d r a).val)
    (routeAt : mem (T.routes + (arcNumber n d r a).val) =
      (arcNumber n d r (A.route a)).val)
    (widthAt : mem (T.widths + (arcNumber n d r a).val) = N.width a)
    (routeFit : Fits w (T.routes + n * d * 2 ^ r))
    (widthFit : Fits w (T.widths + n * d * 2 ^ r))
    (hiddenFit : Fits w (T.hidden + n * 2 ^ r * (d + d))) :
    let endp := if toTarget then A.route a else a
    let ordinal := halfWireOrdinal d (2 ^ r) (arcNumber n d r endp).val toTarget
    ∃ y, ExecWithin w fromAddressCode (fromAddressInitial T d (2 ^ r) address toTarget mem) y 19 ∧
      y.regs (bank halfWire) = ordinal ∧ y.regs (bank raw) = mem (T.hidden + ordinal) ∧
      y.regs (bank fieldWidth) = N.width a ∧ y.mem = mem := by
  intro endp ordinal
  let aWord := (arcNumber n d r a).val
  let x := fromAddressInitial T d (2 ^ r) address toTarget mem
  let z := x.set (bank wire) aWord
  have inj : Function.Injective bank := Fin.castAdd_injective 19 1
  have originalView : x.comap bank = initial T d (2 ^ r) 0 toTarget mem := by
    apply Data.ext
    · funext i
      change Fin.append (initial T d (2 ^ r) 0 toTarget mem).regs
        (fun _ : Fin 1 => address) (Fin.castAdd 1 i) = _
      exact Fin.append_left ..
    · rfl
  have pointerAt : x.regs 19 = address := by
    change Fin.append (initial T d (2 ^ r) 0 toTarget mem).regs
      (fun _ : Fin 1 => address) (Fin.natAdd 19 0) = address
    exact Fin.append_right ..
  have load : ExecWithin w (.op (.load (bank wire) 19) : Code .exact 20) x z 1 := by
    change ExecWithin w _ x (x.set (bank wire) ((arcNumber n d r a).val)) 1
    rw [← sourceAt, ← pointerAt]
    exact ExecWithin.load
  have updated : z.comap bank = initial T d (2 ^ r) aWord toTarget mem := by
    rw [Data.comap_set inj, originalView]
    apply Data.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  obtain ⟨a', run, indexAt, rawAt, width, frame⟩ :=
    exec N T a toTarget mem routeAt widthAt routeFit widthFit hiddenFit
  let y := a'.extend bank z
  have lifted : ExecWithin w (code.rename bank) z y 18 := (updated.symm ▸ run).rename inj
  have view : y.comap bank = a' := Data.comap_extend inj a' z
  refine ⟨y, load.seq lifted, ?_, ?_, ?_, congrArg Data.mem view |>.trans frame⟩
  · exact (congrFun (congrArg Data.regs view) halfWire).trans indexAt
  · exact (congrFun (congrArg Data.regs view) raw).trans rawAt
  · exact (congrFun (congrArg Data.regs view) fieldWidth).trans width

variable {K : Type} [Field K] {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
    (atC : Bool)

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "old" => term.order.demandAt (WidthNetwork.width (step.inputNetwork N)) m.motif
local notation "original" => step.motifArc m.motif
local notation "arrives" => step.geometry.cdIncoming m.motif atC

omit [Field K] in
/-- Both parties use the width of the very same original departure. -/
theorem cdArgument_width (partyEq : m.party = cdParty atC) :
    targetWidth old m.party = N.width (original) := by
  let i := term.order.motifOrder.symm m.motif
  have same : term.order.cdArc i.fst i.snd = m.motif.val :=
    congrArg Subtype.val (term.order.motifOrder.apply_symm_apply m.motif)
  have width : old .cd = N.width (original) := by
    change (step.inputNetwork N).width (term.order.cdArc i.fst i.snd) = _
    rw [same]
    rfl
  rw [partyEq]
  cases atC <;> simpa [cdParty, targetWidth] using width

omit [Field K] in
/-- The native lookup returns the actual unpadded argument width and addressed raw pointer
for the selected C or D party, with the original full hidden-bank numbering. -/
theorem exec_motif {w : ℕ} (partyEq : m.party = cdParty atC) (T : Arrays) (mem : ℕ → ℕ)
    (routeAt : mem (T.routes + (arcNumber n _ _ (original)).val) =
      (arcNumber n _ _ (A.route (original))).val)
    (widthAt : mem (T.widths + (arcNumber n _ _ (original)).val) = N.width (original))
    (routeFit : Fits w (T.routes + n * D * H)) (widthFit : Fits w (T.widths + n * D * H))
    (hiddenFit : Fits w (T.hidden + n * H * (D + D))) :
    let endp := step.cdEndpoint v m atC
    let k := let ((_, k), _) := endp; k
    let index := (positionNumber n _ (site endp)).val * (D + D) +
      (finSumFinEquiv (if arrives then Sum.inr k else Sum.inl k : Fin D ⊕ Fin D)).val
    ∃ y, ExecWithin w code (initial T D H (arcNumber n _ _ (original)).val arrives mem) y 18 ∧
      y.regs halfWire = index ∧ y.regs raw = mem (T.hidden + index) ∧
      y.regs fieldWidth = targetWidth old m.party ∧ y.mem = mem := by
  intro endp k index
  obtain ⟨y, run, half, pointer, width, frame⟩ :=
    exec N T (original) arrives mem routeAt widthAt routeFit widthFit hiddenFit
  have exactHalf : halfWireOrdinal D H (arcNumber n _ _
      (if arrives then A.route (original) else original)).val arrives = index :=
    step.cdHalfWireOrdinal v m atC
  exact ⟨y, run, half.trans exactHalf, pointer.trans (congrArg (fun i => mem (T.hidden + i))
    exactHalf), width.trans (cdArgument_width step N term v m atC partyEq).symm, frame⟩

omit [Field K] in
/-- Read the actual CD source ordinal from the third word of its native descriptor. -/
theorem exec_motifFromDescriptor {w : ℕ} (partyEq : m.party = cdParty atC) (T : Arrays)
    (descriptor : ℕ) (mem : ℕ → ℕ)
    (ordinalAt : mem (descriptor + 2) = (arcNumber n _ _ (original)).val)
    (routeAt : mem (T.routes + (arcNumber n _ _ (original)).val) =
      (arcNumber n _ _ (A.route (original))).val)
    (widthAt : mem (T.widths + (arcNumber n _ _ (original)).val) = N.width (original))
    (routeFit : Fits w (T.routes + n * D * H)) (widthFit : Fits w (T.widths + n * D * H))
    (hiddenFit : Fits w (T.hidden + n * H * (D + D))) :
    let endp := step.cdEndpoint v m atC
    let k := let ((_, k), _) := endp; k
    let index := (positionNumber n _ (site endp)).val * (D + D) +
      (finSumFinEquiv (if arrives then Sum.inr k else Sum.inl k : Fin D ⊕ Fin D)).val
    ∃ y, ExecWithin w fromAddressCode (fromAddressInitial T D H (descriptor + 2) arrives mem)
        y 19 ∧ y.regs (bank halfWire) = index ∧ y.regs (bank raw) = mem (T.hidden + index) ∧
      y.regs (bank fieldWidth) = targetWidth old m.party ∧ y.mem = mem := by
  intro endp k index
  obtain ⟨y, run, half, pointer, width, frame⟩ := exec_fromAddress N T (original) arrives
    (descriptor + 2) mem ordinalAt routeAt widthAt routeFit widthFit hiddenFit
  have exactHalf : halfWireOrdinal D H (arcNumber n _ _
      (if arrives then A.route (original) else original)).val arrives = index :=
    step.cdHalfWireOrdinal v m atC
  exact ⟨y, run, half.trans exactHalf, pointer.trans (congrArg (fun i => mem (T.hidden + i))
    exactHalf), width.trans (cdArgument_width step N term v m atC partyEq).symm, frame⟩

end NativePreparedCDRawLookup
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
