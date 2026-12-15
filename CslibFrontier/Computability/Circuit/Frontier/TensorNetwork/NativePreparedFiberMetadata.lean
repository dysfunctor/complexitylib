/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedGraphWidths
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedOwnerMasks
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedFiberExpansion
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedGraphWidths
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedOwnerMasks
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedFiberExpansion

/-!
# Produce the actual graph metadata for one restricted fiber guess

The four fixed scans materialize the old widths, old flags, absorbed widths
and absorbed flags from existing numbered graph and owner rows. They feed
the deterministic fiber expansion without supplied field-level masks.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativePreparedFiberMetadata

open Geometry SixPartyLayout NativeMotifInput PlacementTable WordRAM

/-- Live inputs from the preceding graph construction and the suffix ownership pass. -/
structure Graph where
  oldWidths : ℕ
  inverse : ℕ
  supplyWidths : ℕ
  placement : ℕ
  parties : ℕ
  activity : ℕ

/-- The old width bank and exact old half-wire activity flags. -/
def oldTables (base oldCount : ℕ) : NativePreparedMaskedChoice.Tables :=
  ⟨base, base + oldCount⟩

/-- Compact absorbed fields use one width and flag per four-column motif row. -/
def absTables (base oldCount absCount : ℕ) : NativePreparedMaskedChoice.Tables :=
  ⟨base + 2 * oldCount, base + 2 * oldCount + absCount⟩

/-- End of the four disjoint consecutive output arrays. -/
def limit (base oldCount absCount : ℕ) : ℕ := base + 2 * oldCount + 2 * absCount

/-- Four graph-side passes with a fixed number of registers. -/
def code : Code .exact 116 :=
  NativeOrdered.followedBy NativePreparedGraphWidths.oldCode
    (NativeOrdered.followedBy NativePreparedOwnerMasks.projectCode
      (NativeOrdered.followedBy NativePreparedGraphWidths.absorbedCode
        NativePreparedOwnerMasks.projectCode))

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (active : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r → Prop) [DecidablePred active]

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "Nodes" => n * 2 ^ tagBits D
local notation "OldSites" => n * H
local notation "Sites" => Nodes * 2 ^ r
local notation "Arcs" => n * D * H
local notation "OldCount" => OldSites * (D + D)
local notation "Motifs" => bundleCount n j r * (3 * quarter D)
local notation "AbsCount" => Motifs * 4
local notation "OldTape" => oldChoiceTape N
local notation "AbsTape" => step.absorbedChoiceTape N term
local notation "AbsGroup" => NativePreparedAbsorbedProjection.groupStart step.layout

/-- The four scans keep the original metadata in their common immutable prefix. -/
structure Before (G : Graph) (n j r base : ℕ) : Prop where
  oldWidths : G.oldWidths + n * (2 ^ j) * 2 ^ shrinkBits j r ≤ base
  inverse : G.inverse + n * (2 ^ j) * 2 ^ shrinkBits j r ≤ base
  supplyWidths : G.supplyWidths + bundleCount n j r * (3 * quarter (2 ^ j)) * 8 ≤ base
  placement : G.placement + 2 * (n * 2 ^ shrinkBits j r) ≤ base
  parties : G.parties + 2 * (bundleCount n j r * (3 * quarter (2 ^ j)) * 32) ≤ base
  activity : G.activity + (n * 2 ^ tagBits (2 ^ j)) * 2 ^ r ≤ base

/-- The original numbered graph and its native placement and party owner rows. -/
structure GraphImage (G : Graph) (mem : ℕ → ℕ) : Prop where
  oldWidths : ∀ e : Arc n D (shrinkBits j r),
    mem (G.oldWidths + (arcNumber n D (shrinkBits j r) e).val) = N.width e
  inverse : ∀ e : Arc n D (shrinkBits j r),
    mem (G.inverse + (arcNumber n D (shrinkBits j r) e).val) =
      (arcNumber n D (shrinkBits j r) (A.route.symm e)).val
  supplyWidths : ∀ (i : Fin Motifs) (e : Supply),
    mem (G.supplyWidths + (i.val * 8 + (NativeAdmission.supplyOrder.symm e).val)) =
      term.width (step.motifAt i) e
  placement : ∀ u : Fin OldSites, mem (G.placement + 2 * u.val) = (step.ownerKey u).val
  parties : ∀ u : Fin (Motifs * 32), mem (G.parties + 2 * u.val) = (step.partyRowOwner u).val

omit [Field K] in
/-- The actual graph tables are stable under a frame below the scratch boundary. -/
theorem GraphImage.congr_prefix {G : Graph} {base : ℕ} {mem next : ℕ → ℕ}
    (image : GraphImage step N term G mem) (before : Before G n j r base)
    (frame : ∀ a < base, next a = mem a) :
    GraphImage step N term G next := by
  constructor
  · intro e
    have room := ((arcNumber n D (shrinkBits j r)) e).isLt
    exact (frame _ ((Nat.add_lt_add_left room _).trans_le before.oldWidths)).trans
      (image.oldWidths e)
  · intro e
    have room := ((arcNumber n D (shrinkBits j r)) e).isLt
    exact (frame _ ((Nat.add_lt_add_left room _).trans_le before.inverse)).trans (image.inverse e)
  · intro i e
    have hi := i.isLt
    have he := (NativeAdmission.supplyOrder.symm e).isLt
    exact (frame _ (by have := before.supplyWidths; omega)).trans (image.supplyWidths i e)
  · intro i
    have hi := i.isLt
    exact (frame _ (by have := before.placement; omega)).trans (image.placement i)
  · intro i
    have hi := i.isLt
    exact (frame _ (by have := before.parties; omega)).trans (image.parties i)

/-- The graph image and the mask computed by traversing the selected suffix. -/
structure Inputs (G : Graph) (mem : ℕ → ℕ) : Prop extends GraphImage step N term G mem where
  activity : NativePreparedOwnerMasks.ChildMask Nodes r active G.activity mem

/-- The four exact images consumed by the existing two-tape restricted expansion. -/
structure Result (base : ℕ) (mem : ℕ → ℕ) : Prop where
  oldWidths : ∀ i : Fin OldCount,
    mem ((oldTables base OldCount).widths + i.val) = (OldTape).lengths i
  absorbedWidths : ∀ i : Fin AbsCount,
    mem ((absTables base OldCount AbsCount).widths + i.val) = (AbsTape).lengths i
  oldFlags : ∀ i : Fin OldCount, mem ((oldTables base OldCount).flags + i.val) =
    (decide (active (step.place (Prod.fst ((OldTape).order.symm i))))).toNat
  absorbedFlags : ∀ i : Fin AbsCount, mem ((absTables base OldCount AbsCount).flags + i.val) =
    (decide (active (step.absorbedChoiceOwner ((AbsTape).order.symm i)))).toNat

/-- The same initializer expressed in the numerical arguments consumed by the four scans. -/
def initialFor (G : Graph) (degree span old absorbed group columns base : ℕ)
    (mem : ℕ → ℕ) : Data 116 :=
  let o := oldTables base old
  let p := absTables base old absorbed
  let a := NativePreparedGraphWidths.oldInitial
    G.oldWidths G.inverse degree span o.widths old mem
  let b := NativePreparedOwnerMasks.projectInitial
    (NativePreparedOwnerMasks.oldProjection (degree + degree)) G.placement G.activity
    o.flags old mem
  let c := NativePreparedGraphWidths.absorbedInitial G.supplyWidths group p.widths absorbed mem
  let d := NativePreparedOwnerMasks.projectInitial
    ⟨4, 32, columns⟩ G.parties G.activity p.flags absorbed mem
  NativeOrdered.banks a (NativeOrdered.banks b (NativeOrdered.banks c d.regs).regs).regs

/-- All four passes read their live data from the preceding graph records. -/
def initial (G : Graph) (base : ℕ) (mem : ℕ → ℕ) : Data 116 :=
  initialFor G D H OldCount AbsCount (AbsGroup)
    (NativePreparedOwnerMasks.absorbedColumnsWord step.layout) base mem

/-- Include every scan and exit instruction. -/
def ticks (oldCount absCount : ℕ) : ℕ :=
  (35 * oldCount + 2) + ((32 * oldCount + 2) + ((22 * absCount + 2) + (32 * absCount + 2)))

omit [Field K] in
/-- Produce the real old/absorbed field width and activity arrays on one memory. -/
theorem exec_framed {w base : ℕ} (G : Graph) (mem : ℕ → ℕ)
    (before : Before G n j r base) (input : Inputs step N term active G mem)
    (dRoom : Fits w (D + D)) (small : Fits w 32) (packed : Fits w (2 ^ 20))
    (room : Fits w (limit base OldCount AbsCount)) :
    ∃ y, ExecWithin w code (initial step G base mem) y (ticks OldCount AbsCount) ∧
      Result step N term active base y.mem ∧
      ∀ a, a < base ∨ limit base OldCount AbsCount ≤ a → y.mem a = mem a := by
  let o := oldTables base OldCount
  let p := absTables base OldCount AbsCount
  have ob : o.widths = base := rfl
  have ofl : o.flags = base + OldCount := rfl
  have pwid : p.widths = base + 2 * OldCount := rfl
  have pfl : p.flags = base + 2 * OldCount + AbsCount := rfl
  have endEq : limit base OldCount AbsCount = p.flags + AbsCount := by
    unfold limit
    omega
  have room' : Fits w (p.flags + AbsCount) := endEq ▸ room
  have beforeOF : base ≤ o.flags := by omega
  have beforePW : o.flags + OldCount ≤ p.widths := by omega
  have beforePF : p.widths + AbsCount ≤ p.flags := by omega
  obtain ⟨a, ow, owAt, fa⟩ := NativePreparedGraphWidths.old_exec N mem input.oldWidths input.inverse
    before.oldWidths before.inverse dRoom (room'.of_le (by omega))
  have ao (u : Fin OldSites) :
      a.mem (G.placement + 2 * u.val) = (step.ownerKey u).val := by
    have ult := u.isLt
    have fit := before.placement
    exact (fa _ (.inl (by omega))).trans (input.placement u)
  have maskA : NativePreparedOwnerMasks.ChildMask Nodes r active G.activity a.mem := by
    intro i
    exact (fa _ (.inl ((Nat.add_lt_add_left i.isLt _).trans_le before.activity))).trans
      (input.activity i)
  obtain ⟨b, ofRun, ofAt, fb⟩ := NativePreparedOwnerMasks.oldFlags_exec step active a.mem ao
    maskA (before.placement.trans beforeOF) (before.activity.trans beforeOF)
    (room'.of_le (by omega)) small
  have first (l : ℕ) (hl : l < base) : b.mem l = mem l :=
    (fb _ (.inl (hl.trans_le beforeOF))).trans (fa _ (.inl hl))
  have sw (i : Fin Motifs) (e : Supply) :
      b.mem (G.supplyWidths + (i.val * 8 + (NativeAdmission.supplyOrder.symm e).val)) =
        term.width (step.motifAt i) e := by
    have ilt := i.isLt
    have elt := (NativeAdmission.supplyOrder.symm e).isLt
    have cap := before.supplyWidths
    exact (first _ (by omega)).trans (input.supplyWidths i e)
  have basePW : base ≤ p.widths := by omega
  obtain ⟨c, aw, awAt, fc⟩ := NativePreparedGraphWidths.absorbed_exec N step term b.mem sw
    (before.supplyWidths.trans basePW) (room'.of_le (by omega))
  have second (l : ℕ) (hl : l < base) : c.mem l = mem l :=
    (fc _ (.inl (hl.trans_le basePW))).trans (first l hl)
  have ap (u : Fin (Motifs * 32)) :
      c.mem (G.parties + 2 * u.val) = (step.partyRowOwner u).val := by
    have ult := u.isLt
    have fit := before.parties
    exact (second _ (by omega)).trans (input.parties u)
  have maskC : NativePreparedOwnerMasks.ChildMask Nodes r active G.activity c.mem := by
    intro i
    exact (second _ ((Nat.add_lt_add_left i.isLt _).trans_le before.activity)).trans
      (input.activity i)
  have basePF : base ≤ p.flags := by omega
  obtain ⟨d, af, afAt, fd⟩ := NativePreparedOwnerMasks.absorbedFlags_exec step active c.mem ap
    maskC (before.parties.trans basePF) (before.activity.trans basePF) room' small packed
  obtain ⟨cd, cdRun, cdMem⟩ := NativeOrdered.followedBy_exec aw af
  obtain ⟨bcd, bcdRun, bcdMem⟩ := NativeOrdered.followedBy_exec ofRun cdRun
  obtain ⟨y, run, lastMem⟩ := NativeOrdered.followedBy_exec ow bcdRun
  have memY : y.mem = d.mem :=
    lastMem.trans (bcdMem.trans cdMem)
  have preserved (l : ℕ) (hl : l < base ∨ limit base OldCount AbsCount ≤ l) :
      y.mem l = mem l := by
    rw [memY]
    rcases hl with early | late
    · exact (fd _ (.inl (early.trans_le basePF))).trans (second l early)
    · have limitAt : p.flags + AbsCount ≤ l := endEq.symm ▸ late
      have cap : base + 2 * OldCount + 2 * AbsCount ≤ l := late
      have endOld : o.widths + OldCount ≤ l := by rw [ob]; omega
      have endOldFlag : o.flags + OldCount ≤ l := by rw [ofl]; omega
      have endAbs : p.widths + AbsCount ≤ l := by rw [pwid]; omega
      exact (fd _ (.inr limitAt)).trans ((fc _ (.inr endAbs)).trans
        ((fb _ (.inr endOldFlag)).trans (fa _ (.inr endOld))))
  refine ⟨y, run, ?_, preserved⟩
  rw [memY]
  have oWidth : o.widths = base := rfl
  have oFlag : o.flags = base + OldCount := rfl
  have pWidth : p.widths = base + 2 * OldCount := rfl
  have pFlag : p.flags = base + 2 * OldCount + AbsCount := rfl
  refine ⟨?_, ?_, ?_, afAt⟩
  · intro i
    have ilt := i.isLt
    change d.mem (o.widths + i.val) = _
    exact (fd _ (.inl (by omega))).trans
      ((fc _ (.inl (by omega))).trans ((fb _ (.inl (by omega))).trans (owAt i)))
  · intro i
    have ilt := i.isLt
    change d.mem (p.widths + i.val) = _
    exact (fd _ (.inl (by omega))).trans (awAt i)
  · intro i
    have ilt := i.isLt
    change d.mem (o.flags + i.val) = _
    exact (fd _ (.inl (by omega))).trans ((fc _ (.inl (by omega))).trans (ofAt i))

omit [Field K] in
/-- Produce the physical width and owner arrays while preserving the earlier graph prefix. -/
theorem exec {w base : ℕ} (G : Graph) (mem : ℕ → ℕ)
    (before : Before G n j r base) (input : Inputs step N term active G mem)
    (dRoom : Fits w (D + D)) (small : Fits w 32) (packed : Fits w (2 ^ 20))
    (room : Fits w (limit base OldCount AbsCount)) :
    ∃ y, ExecWithin w code (initial step G base mem) y (ticks OldCount AbsCount) ∧
      Result step N term active base y.mem ∧
      ∀ a < base, y.mem a = mem a := by
  obtain ⟨y, run, result, frame⟩ :=
    exec_framed step N term active G mem before input dRoom small packed room
  exact ⟨y, run, result, fun a ha => frame a (.inl ha)⟩

/-- Exactly the old half-wire ordinals owned by the contributing child fiber. -/
def activeOld : Finset (Fin OldCount) :=
  Finset.univ.filter fun i => active (step.place (Prod.fst ((halfChoiceNumber n j r).symm i)))

/-- Exactly the compact absorbed ordinals owned by the contributing child fiber. -/
def activeAbsorbed : Finset (Fin AbsCount) :=
  Finset.univ.filter fun i => active (step.absorbedChoiceOwner (finProdFinEquiv.symm i))

omit [Field K] in
/-- The only guessed bits are the actual widths of the two selected field families. -/
theorem fiber_charge_eq :
    (step.fiberOldTape N active).extent + (step.fiberAbsorbedTape N term active).extent =
      (∑ i ∈ activeOld step active, (OldTape).lengths i) +
        (∑ i ∈ activeAbsorbed step active, (AbsTape).lengths i) := by
  unfold fiberOldTape fiberAbsorbedTape
  rw [RestrictedGuess.extent_eq, RestrictedGuess.extent_eq]
  rfl

omit [Field K] in
/-- The bit charge depends on the contributing fields, even though the deterministic
native scan visits the original numbered level. -/
theorem fiber_charge_le (U : ℕ) (oldBound : ∀ e, N.width e ≤ U)
    (supplyBound : ∀ m e, term.width m e ≤ U) :
    (step.fiberOldTape N active).extent + (step.fiberAbsorbedTape N term active).extent ≤
      ((activeOld step active).card + (activeAbsorbed step active).card) * U := by
  rw [fiber_charge_eq, Nat.add_mul]
  apply Nat.add_le_add
  · calc
      _ ≤ ∑ _ ∈ activeOld step active, U := Finset.sum_le_sum fun _ _ => oldBound _
      _ = _ := by simp
  · calc
      _ ≤ ∑ _ ∈ activeAbsorbed step active, U := Finset.sum_le_sum fun _ _ => supplyBound _ _
      _ = _ := by simp

/-- Generate the real graph metadata, then expand the compact fiber guess. -/
def prepareCode : Code .exact 166 := NativeOrdered.followedBy code NativePreparedFiberExpansion.code

/-- The four generated arrays are the direct physical inputs to the deterministic expansion. -/
def prepareInitial (G : Graph) (bank raw base : ℕ) (mem : ℕ → ℕ) : Data 166 :=
  let left := initial step G bank mem
  let right := NativePreparedFiberExpansion.initial step N term active (oldTables bank OldCount)
    (absTables bank OldCount AbsCount) raw base mem
  NativeOrdered.banks left right.regs

/-- Clock of the original-width and flag scans followed by the two deterministic expansions. -/
def prepareTicks (oldCount absCount oldWidth absWidth U : ℕ) : ℕ :=
  ticks oldCount absCount + (((9 * oldWidth + 2) + (oldCount * (7 * U + 16) + 2)) +
    ((9 * absWidth + 2) + (absCount * (7 * U + 16) + 2)))

omit [Field K] in
/-- Starting from the actual graph and suffix owner mask, produce the precise full input
expected by the native choice witness from only the contributing ownership fiber guess. -/
theorem prepare_exec {w bank raw base U : ℕ} (G : Graph)
    (h : step.FiberChoice N term active) (mem : ℕ → ℕ)
    (before : Before G n j r bank) (input : Inputs step N term active G mem)
    (rawBefore : raw + (step.fiberOldTape N active).extent +
      (step.fiberAbsorbedTape N term active).extent ≤ bank)
    (guess : ChoiceTapeAt (step.fiberChoiceBits N term active h) raw mem)
    (bankBefore : limit bank OldCount AbsCount ≤ base)
    (dRoom : Fits w (D + D)) (small : Fits w 32) (packed : Fits w (2 ^ 20))
    (fit : Fits w (base + (OldTape).extent + (AbsTape).extent))
    (oldBound : ∀ e, N.width e ≤ U) (absBound : ∀ m e, term.width m e ≤ U) :
    ∃ y, ExecWithin w prepareCode (prepareInitial step N term active G bank raw base mem) y
      (prepareTicks OldCount AbsCount (OldTape).extent (AbsTape).extent U) ∧
      ChoiceTapeAt (step.privateChoiceBits N term (step.extendFiberChoice N term active h))
        base y.mem ∧
      Result step N term active bank y.mem ∧
      ∀ a < bank, y.mem a = mem a := by
  let o := oldTables bank OldCount
  let p := absTables bank OldCount AbsCount
  have cap : limit bank OldCount AbsCount ≤ base + (OldTape).extent + (AbsTape).extent :=
    bankBefore.trans (by omega)
  have bankFit := fit.of_le cap
  have endEq : limit bank OldCount AbsCount = bank + 2 * OldCount + 2 * AbsCount := rfl
  have bankBase : bank ≤ base := by omega
  obtain ⟨a, produce, tables, graphFrame⟩ := exec step N term active G mem before input
    dRoom small packed bankFit
  have source : ChoiceTapeAt (step.fiberChoiceBits N term active h) raw a.mem :=
    guess.congr_before (by simpa only [Nat.add_assoc] using rawBefore) graphFrame
  have space : NativePreparedFiberExpansion.Before o p raw base OldCount AbsCount
      (step.fiberOldTape N active).extent (step.fiberAbsorbedTape N term active).extent := by
    have ow : o.widths = bank := rfl
    have ofl : o.flags = bank + OldCount := rfl
    have aw : p.widths = bank + 2 * OldCount := rfl
    have afl : p.flags = bank + 2 * OldCount + AbsCount := rfl
    exact ⟨by omega, by omega, by omega, by omega, rawBefore.trans bankBase⟩
  obtain ⟨b, expand, prepared, expansionFrame⟩ := NativePreparedFiberExpansion.exec
    step N term active o p h a.mem space tables.oldWidths tables.absorbedWidths
    tables.oldFlags tables.absorbedFlags (fun _ => oldBound _) (fun _ => absBound _ _)
    source fit (bankFit.of_le (by omega)) (bankFit.of_le (by omega)) (small.of_le (by decide))
  obtain ⟨y, run, out⟩ := NativeOrdered.followedBy_exec produce expand
  have prefixFrame (a₀ : ℕ) (ha : a₀ < base) : y.mem a₀ = a.mem a₀ :=
    (congrFun out a₀).trans (expansionFrame _ (.inl ha))
  refine ⟨y, run, out.symm ▸ prepared, ?_, fun a₀ ha => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      exact (prefixFrame _ ((Nat.add_lt_add_left i.isLt _).trans_le space.oldWidths)).trans
        (tables.oldWidths i)
    · intro i
      exact (prefixFrame _ ((Nat.add_lt_add_left i.isLt _).trans_le space.absorbedWidths)).trans
        (tables.absorbedWidths i)
    · intro i
      exact (prefixFrame _ ((Nat.add_lt_add_left i.isLt _).trans_le space.oldFlags)).trans
        (tables.oldFlags i)
    · intro i
      exact (prefixFrame _ ((Nat.add_lt_add_left i.isLt _).trans_le space.absorbedFlags)).trans
        (tables.absorbedFlags i)
  · exact (prefixFrame _ (ha.trans_le bankBase)).trans (graphFrame _ ha)

end NativePreparedFiberMetadata
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
