/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedPartyBankReads
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedRetainedCopy
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedPartyBankReads
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedSupplyWord
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedLevelReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedRetainedCopy
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedSupplyReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySlotEnumeration
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRankedChildArc
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyOffsets

/-!
# The canonical retained supply tape from the numbered child slots

Balanced pieces enumerate the bits of an original supply in cut order.
Their native offsets partition exactly the canonical tape. The retained
prefix of the public slot table supplies their actual execution order.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open WordRAM Geometry SixPartyLayout NativeMotifInput TerminalRecordGather
open NativePreparedPartyBanks

/-- Distinct typed field bits have distinct physical coordinates. -/
theorem slice_location_injective {X : Type} {count : ℕ} (L : FieldTape X count) :
    Function.Injective fun x : (a : X) × Fin (L.width a) => (L.slice x.fst).start + x.snd.val := by
  let numbered := Equiv.sigmaCongrLeft (β := fun a => Fin (L.width a)) L.order.symm
  intro a b eq
  obtain ⟨⟨i, u⟩, rfl⟩ := numbered.surjective a
  obtain ⟨⟨j, v⟩, rfl⟩ := numbered.surjective b
  change (L.slice (L.order.symm i)).start + u.val =
    (L.slice (L.order.symm j)).start + v.val at eq
  rw [L.slice_start, L.slice_start, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at eq
  exact congrArg numbered (L.location_injective eq)

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))

local notation "Nodes" => n * 2 ^ tagBits (2 ^ j)
local notation "Motifs" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "Counts" => cutCounts (2 ^ j) out step.layout
local notation "Retained" => Motifs * (∑ c, Counts c)
local notation "Padding" => (Nodes * 2 ^ r) * (out - physicalDegree (2 ^ j) out step.layout)
local notation "Slots" => Retained + Padding
local notation "Arcs" => Nodes * out * 2 ^ r
local notation "Slot" => step.geometry.PhysicalSlot step.layout out
local notation "child" => step.outputNumbering.network term.network
local notation "tape" => step.supplyTape N term
local notation "cutWidth(" m "," e ")" => Fin.balancedBlockSize (term.width m e)
  (keptCount (2 ^ j) out step.layout e)

/-- The actual retained prefix of the public slot enumeration. -/
def retainedSlot : Fin Retained ≃ Slot :=
  finProdFinEquiv.symm.trans
    (((Equiv.refl (Fin Motifs)).prodCongr finSigmaFinEquiv.symm).trans step.retainedCoordinates)

/-- The remaining slot rows are padding and need no source or destination. -/
theorem slotRow_retainedPrefix (i : Fin Retained) :
    step.slotRow (Fin.castAdd Padding i) = .inl (step.retainedSlot i) := by
  simp [slotRow, retainedSlot]

/-- The exact physical child pointer and canonical cut encoded by a retained row. -/
def retainedRow (a : Slot) : NativePreparedRetainedCopy.Row :=
  let ⟨e, m, s⟩ := a
  ⟨(step.motifAt.symm m).val, (NativeAdmission.supplyOrder.symm e).val,
    pieceStart (term.width m e) (keptCount (2 ^ j) out step.layout e) s.val,
    cutWidth(m,e) s, (arcNumber Nodes out r (step.outputNumbering.edges (.inl a))).val⟩

/-- The canonical destination start of this original subdivision. -/
def retainedDestination (base : ℕ) (a : Slot) : ℕ :=
  let ⟨e, m, s⟩ := a
  supplyAddress step N term base m e +
    pieceStart (term.width m e) (keptCount (2 ^ j) out step.layout e) s.val

omit [Field K] in
/-- One retained piece lies entirely inside its original supply word. -/
theorem retainedPiece_end (m : step.geometry.Motif) (e : Supply)
    (s : Fin (keptCount (2 ^ j) out step.layout e)) :
    pieceStart (term.width m e) (keptCount (2 ^ j) out step.layout e) s.val +
      cutWidth(m,e) s ≤ term.width m e := by
  let p := term.kept_pos ⟨e, retained s⟩
  rw [pieceStart_eq_offset]
  exact (Packing.offset_add_le_sum (cutWidth(m,e)) id s).trans_eq
    (Fin.sum_balancedBlockSize _ p)

omit [Field K] in
/-- Two literal bits at the same canonical address are in the same original supply field. -/
theorem supplyAddress_sameField (base : ℕ) {m u : step.geometry.Motif} {e f : Supply}
    (x : Fin (term.width m e)) (y : Fin (term.width u f))
    (eq : supplyAddress step N term base m e + x.val =
      supplyAddress step N term base u f + y.val) : m = u ∧ e = f := by
  have width (m : step.geometry.Motif) (e : Supply) :
      (tape).width (step.motifAt.symm m, e) = term.width m e :=
    congrFun (congrArg term.width (step.motifAt.apply_symm_apply m)) e
  let X : (i : Fin Motifs × Supply) × Fin ((tape).width i) :=
    ⟨(step.motifAt.symm m, e), Fin.cast (width m e).symm x⟩
  let Y : (i : Fin Motifs × Supply) × Fin ((tape).width i) :=
    ⟨(step.motifAt.symm u, f), Fin.cast (width u f).symm y⟩
  have key := congrArg Sigma.fst (show X = Y from slice_location_injective (tape)
    (Nat.add_left_cancel (n := base) ((Nat.add_assoc ..).symm.trans (eq.trans (Nat.add_assoc ..)))))
  exact ⟨step.motifAt.symm.injective (congrArg Prod.fst key), congrArg Prod.snd key⟩

omit [Field K] in
/-- A canonical supply bit has only one retained input subdivision. -/
theorem retainedDestination_injective (base : ℕ) :
    Function.Injective fun z : (a : Slot) × Fin (step.retainedRow N term a).len =>
      step.retainedDestination N term base z.fst + z.snd.val := by
  rintro ⟨⟨e, m, s⟩, x⟩ ⟨⟨f, u, t⟩, y⟩ h
  change Fin (cutWidth(m,e) s) at x
  change Fin (cutWidth(u,f) t) at y
  have addr : supplyAddress step N term base m e +
      (pieceStart (term.width m e) (keptCount (2 ^ j) out step.layout e) s.val + x.val) =
    supplyAddress step N term base u f +
      (pieceStart (term.width u f) (keptCount (2 ^ j) out step.layout f) t.val + y.val) := by
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact h
  obtain ⟨rfl, rfl⟩ := step.supplyAddress_sameField N term base
    ⟨_, (Nat.add_lt_add_left x.isLt _).trans_le (step.retainedPiece_end N term m e s)⟩
    ⟨_, (Nat.add_lt_add_left y.isLt _).trans_le (step.retainedPiece_end N term u f t)⟩ addr
  let pos := pieceBitEquiv (term.width m e) (term.kept_pos ⟨e, retained s⟩)
  have eq : pos ⟨s, x⟩ = pos ⟨t, y⟩ := by
    apply Fin.ext
    simp only [pos, pieceBitEquiv_val]
    exact Nat.add_left_cancel addr
  cases pos.injective eq
  rfl

/-- The canonical retained word at this physical cut is the chosen child subdivision. -/
theorem retainedRawWord_cut (bits : (a : Arc Nodes out r) → BitString ((child).width a))
    (m : step.geometry.Motif) (e : Shared step.layout)
    (s : Fin (keptCount (2 ^ j) out step.layout e.val)) (b : Fin (cutWidth(m,e.val) s)) :
    step.retainedRawWord N term bits m e
      ⟨pieceStart (term.width m e.val) (keptCount (2 ^ j) out step.layout e.val) s.val + b.val,
        (Nat.add_lt_add_left b.isLt _).trans_le (step.retainedPiece_end N term m e.val s)⟩ =
      step.retainedRawPiece N term bits m e s b := by
  let L := sliceAtWidth (cutWidth(m,e.val)) (Fin.sum_balancedBlockSize _ (term.kept_pos e))
  have h := congrFun (congrFun (L.apply_symm_apply (step.retainedRawPiece N term bits m e)) s) b
  change (L (step.retainedRawWord N term bits m e) s) b = _
    at h
  rw [sliceAtWidth_apply] at h
  apply Eq.trans _ h
  apply congrArg (step.retainedRawWord N term bits m e)
  apply Fin.ext
  change pieceStart (term.width m e.val) _ s.val + b.val =
    Packing.offset (cutWidth(m,e.val)) id s + b.val
  rw [pieceStart_eq_offset]

/-- Exact physical values for the scratch slot, ranked arc and canonical pointer banks. -/
structure RetainedInputs (T : NativePreparedRetainedCopy.Arrays) (base : ℕ) (mem : ℕ → ℕ) :
    Prop where
  slots : ∀ (i : Fin Slots) (c : Fin 6),
    mem (T.slots + i.val * 6 + c.val) = NativeSlotRecord.fields step term.width (step.slotRow i) c
  departures : ∀ i : Fin Slots,
    mem (T.departures + i.val) = (arcNumber Nodes out r (step.sourceDart i)).val
  supply : ∀ m e, mem (step.supplyPointerAddress T.supply m e) =
    supplyAddress step N term base m e

omit [Field K] in
/-- The native load computes the literal destination of the retained cut. -/
theorem retainedDestination_read {T : NativePreparedRetainedCopy.Arrays} {base : ℕ}
    {mem : ℕ → ℕ} (inputs : RetainedInputs step N term T base mem) (a : Slot) :
    NativePreparedRetainedCopy.destination T mem (step.retainedRow N term a) =
      step.retainedDestination N term base a := by
  rcases a with ⟨e, m, s⟩
  unfold NativePreparedRetainedCopy.destination retainedRow retainedDestination
  exact congrArg (· + pieceStart (term.width m e) _ s.val) (inputs.supply m e)

-- Normalize the actual numbered level and the two slot enumerations.
/-- Copy all retained pieces from the real numbered child assignment and keep the already
prepared absorbed bits. The memory outside the canonical supply band is preserved. -/
theorem retainedPayload_exec {w base U : ℕ} (T : NativePreparedRetainedCopy.Arrays)
    (bits : (a : Arc Nodes out r) → BitString ((child).width a)) (mem : ℕ → ℕ)
    (inputs : RetainedInputs step N term T base mem)
    (childRead : step.RawChildImage N term bits T.child mem)
    (childBefore : ∀ a : Arc Nodes out r,
      mem (T.child + (arcNumber Nodes out r a).val) + (child).width a ≤ base)
    (before : NativePreparedRetainedCopy.Before T Retained Arcs Motifs base)
    (bound : ∀ a, (child).width a ≤ U)
    (_one : Fits w 1) (_countFit : Fits w Retained) (room : Fits w (base + (tape).extent)) :
    ∃ y, ExecWithin w NativePreparedRetainedCopy.code
      (NativePreparedRetainedCopy.initial T Retained mem) y (Retained * (7 * U + 26) + 2) ∧
      RetainedPayload step N term bits base y.mem ∧
      (∀ (m : step.geometry.Motif) (e : Supply), firstGroup e = step.layout →
        ∀ b : Fin (term.width m e),
          y.mem (supplyAddress step N term base m e + b.val) =
            mem (supplyAddress step N term base m e + b.val)) ∧
      ∀ a, a < base ∨ base + (tape).extent ≤ a → y.mem a = mem a := by
  let rows i := step.retainedRow N term (step.retainedSlot i)
  have dst (i : Fin Retained) : NativePreparedRetainedCopy.destination T mem (rows i) =
      step.retainedDestination N term base (step.retainedSlot i) :=
    step.retainedDestination_read N term inputs _
  have stored (i : Fin Retained) : NativePreparedRetainedCopy.Stored T mem i.val (rows i) := by
    let ii := Fin.castAdd Padding i
    have data (c : Fin 6) := inputs.slots ii c
    have graph := inputs.departures ii
    change _ = (arcNumber Nodes out r (step.outputNumbering.edges (step.slotRow ii))).val
      at graph
    rw [step.slotRow_retainedPrefix] at graph
    simp only [ii, Fin.val_castAdd, step.slotRow_retainedPrefix] at data
    change NativePreparedRetainedCopy.Stored T mem i.val
      (step.retainedRow N term (step.retainedSlot i))
    generalize step.retainedSlot i = a at graph data ⊢
    rcases a with ⟨e, m, p⟩
    exact ⟨data 1, data 2, data 4, data 5, graph⟩
  have space (a : Slot) :
      NativePreparedRetainedCopy.Range T mem Arcs Motifs base (base + (tape).extent)
        (step.retainedRow N term a) := by
    rcases a with ⟨e, m, p⟩
    let a : Slot := ⟨e, m, p⟩
    let arc := step.outputNumbering.edges (.inl a)
    have len : (step.retainedRow N term a).len = (child).width arc :=
      NativeSlotRecord.fields_width step N term (.inl a)
    refine ⟨(step.motifAt.symm m).isLt, (NativeAdmission.supplyOrder.symm e).isLt,
      (arcNumber Nodes out r arc).isLt, ?_, ?_, ?_⟩
    · change mem (T.child + (arcNumber Nodes out r arc).val) +
        (step.retainedRow N term a).len ≤ base
      rw [len]
      exact childBefore arc
    · rw [step.retainedDestination_read N term inputs]
      change base ≤ (base + _) + _
      omega
    · rw [step.retainedDestination_read N term inputs]
      have aEnd := supplyAddress_end step N term base m e
      have pEnd := step.retainedPiece_end N term m e p
      change supplyAddress step N term base m e +
        pieceStart (term.width m e) _ p.val + cutWidth(m,e) p ≤ _
      omega
  have widths (i : Fin Retained) : (rows i).len ≤ U := by
    rcases h : step.retainedSlot i with ⟨e, m, p⟩
    change (step.retainedRow N term (step.retainedSlot i)).len ≤ U
    rw [h]
    exact (NativeSlotRecord.fields_width step N term (.inl ⟨e, m, p⟩)).trans_le (bound _)
  have distinct : Function.Injective fun b : (i : Fin Retained) × Fin (rows i).len =>
      NativePreparedRetainedCopy.destination T mem (rows b.fst) + b.snd.val := by
    intro a b eq
    change NativePreparedRetainedCopy.destination T mem (rows a.fst) + a.snd.val =
      NativePreparedRetainedCopy.destination T mem (rows b.fst) + b.snd.val at eq
    rw [dst, dst] at eq
    let ord := Equiv.sigmaCongrLeft (β := fun a : Slot => Fin (step.retainedRow N term a).len)
      step.retainedSlot
    apply ord.injective
    exact step.retainedDestination_injective N term base eq
  obtain ⟨y, run, read, frame⟩ := NativePreparedRetainedCopy.exec T mem rows before stored
    (fun i => space (step.retainedSlot i)) widths distinct room
  refine ⟨y, run, ?_, ?_, ?_⟩
  · intro m e bit
    let pieces := keptCount (2 ^ j) out step.layout e.val
    have pos := term.kept_pos e
    obtain ⟨⟨p, b⟩, rfl⟩ := (pieceBitEquiv (term.width m e.val) pos).surjective bit
    have index := (pieceBitEquiv_val _ pos p b).symm
    let a : Slot := ⟨e.val, m, p⟩
    have get (s : Slot) : ∀ b : Fin (step.retainedRow N term s).len,
        y.mem (step.retainedDestination N term base s + b.val) =
          mem (NativePreparedRetainedCopy.source T mem (step.retainedRow N term s) + b.val) := by
      obtain ⟨k, rfl⟩ := step.retainedSlot.surjective s
      intro c
      exact (congrArg (fun x => y.mem (x + c.val)) (dst k)).symm.trans (read k c)
    have atCut := get a b
    let arc := step.retainedRawArc m e p
    have piece := step.retainedRawPiece_read N term bits m e p
      (fun b => mem (mem (T.child + (arcNumber Nodes out r arc).val) + b)) (childRead arc)
    have wanted := step.retainedRawWord_cut N term bits m e p b
    have eqBit : (⟨pieceStart (term.width m e.val) pieces p.val + b.val,
        (Nat.add_lt_add_left b.isLt _).trans_le (step.retainedPiece_end N term m e.val p)⟩ :
        Fin (term.width m e.val)) = pieceBitEquiv _ pos ⟨p, b⟩ := Fin.ext index
    rw [eqBit] at wanted
    change y.mem ((supplyAddress step N term base m e.val +
      pieceStart (term.width m e.val) pieces p.val) + b.val) = _ at atCut
    rw [Nat.add_assoc, index] at atCut
    exact atCut.trans ((piece b).trans (congrArg Bool.toNat wanted).symm)
  · intro m e absorbed b
    apply frame
    intro i
    rw [dst]
    change ¬(step.retainedDestination N term base (step.retainedSlot i) ≤ _ ∧
      _ < step.retainedDestination N term base (step.retainedSlot i) +
        (step.retainedRow N term (step.retainedSlot i)).len)
    rcases h : step.retainedSlot i with ⟨f, u, part⟩
    intro inside
    let addr := supplyAddress step N term base m e + b.val
    let src := supplyAddress step N term base u f
    let off := pieceStart (term.width u f) (keptCount (2 ^ j) out step.layout f) part.val
    have lo : src ≤ addr := (Nat.le_add_right _ off).trans inside.1
    have hi : addr < src + term.width u f := by
      apply lt_of_lt_of_le inside.2
      exact (Nat.add_assoc src off _).le.trans
        (Nat.add_le_add_left (step.retainedPiece_end N term u f part) src)
    have wires := step.supplyAddress_sameField N term base b
      ⟨addr - src, by omega⟩ (Nat.add_sub_of_le lo).symm
    exact retained part (wires.2 ▸ absorbed)
  · intro a apart
    apply frame
    intro i hm
    have h := space (step.retainedSlot i)
    exact apart.elim (fun p => (Nat.not_le_of_lt p) (h.destinationStart.trans hm.1))
      (fun p => (Nat.not_lt_of_ge (h.destinationEnd.trans p)) hm.2)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
