/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshNativeShape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshGatheredJob
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeMixedHistory

/-!
# Execute the native job of the same selected physical port

The actual chosen port template supplies the local scalar table, selector
width, arities and native register image. The aggregate counter result
therefore names the original prepared contraction's scalar references.
-/

@[expose] public section

namespace Cslib.RotationMap.PortTemplate

open Cslib.WordRAM PartyTensor Cslib.Circuits.Frontier.SixPartyLayout
open NativeRefreshScalar NativeOccurrenceReplay Cslib.Circuits.Frontier.PortRefresh

variable {n : ℕ} {D K : Type} {G : RotationMap (Fin n) D}
  {old : RefreshTie (Fin n) → ℕ} {announced : Fin n × D → ℕ}
  (T : G.PortTemplate old announced K)

/-- Number of incident fields of the fixed port graph. -/
abbrev probes := 2 * @Fintype.card D T.finite

/-- Number of declared width columns of the full graph. -/
abbrev arcCount := n * @Fintype.card D T.finite

/-- Extra columns beyond the first coordinate of a scalar row. -/
abbrev extra := (4 * n + T.probes) - 1

/-- The shape of a refresh entry at the fixed positive number of digit columns. -/
noncomputable def rowShape (v : Fin n) (nl : ∀ i, G.neighbor v i ≠ v) :
    Shape T.table v (T.extra + 1) :=
  let h : 1 ≤ 4 * n + T.probes := by have := v.isLt; omega
  (Nat.sub_add_cancel h).symm ▸ T.nativeShape v nl

/-- Transport the exact gathered internal widths to the template's admission widths. -/
def inputBits (v : Fin n) (bits : (e : G.PortArcs v) → BitString (announced e.val)) :
    (e : G.PortArcs v) → BitString (T.copies * T.headerWidth + T.payload e.val) :=
  fun e => T.width_eq e.val ▸ bits e

/-- Native selector admission and counting for this exact installed table. -/
theorem template_exec {w k : ℕ} (v : Fin n) (nl : ∀ i, G.neighbor v i ≠ v)
    (adm : SelectorAdmission.Layout (G.PortArcs v)) (rows : RowsLayout T.extra)
    (number : T.parameters.Parameter → Fin k)
    (demand : WireEnds tieSrc tieDst old v)
    (bits : (e : G.PortArcs v) → BitString (announced e.val)) (mem : ℕ → ℕ)
    (source : CopySources (G := G) (columnCount := T.arcCount) v)
    (valid : adm.Valid T.arcCount w T.table.count T.copies T.headerWidth)
    (sumFit : Fits w (T.copies * (T.rowShape v nl).bits))
    (hCap : (T.rowShape v nl).bits ≤ w)
    (sameNumbers : rows.scatter.selectors = adm.numbers)
    (hEnd : Fits w (rows.scatter.rows + (T.extra + 1) + T.copies * (T.extra + 1)))
    (hNumbers : adm.numbers + T.copies ≤ rows.scatter.rows)
    (hTable : rows.table + slots T.table v (T.rowShape v nl) ≤ adm.numbers)
    (hRows : rows.scatter.rows + T.copies * (T.extra + 1) ≤ rows.output)
    (hOutput : Fits w (rows.output + T.copies)) (hCounters : Fits w (rows.counters + k))
    (separate : rows.output + T.copies ≤ rows.counters)
    (hWidths : ∀ (j : Fin T.table.count) (e : Fin T.arcCount),
      mem (adm.table + T.arcCount * j.val + e.val) = T.table.width j (T.arcOrder e))
    (hHeaders : ∀ (e : G.PortArcs v) (i : Fin T.copies) (j : Fin T.headerWidth),
      mem (adm.header e + i.val * T.headerWidth + j.val) =
        (((SelectorField.equivBits T.copies T.headerWidth (T.payload e.val)).symm
          (T.inputBits v bits e)).header i j).toNat)
    (hTableRead : ∀ j : Fin (slots T.table v (T.rowShape v nl)),
      mem (rows.table + j.val) = tableWord T.table v (T.rowShape v nl) number j)
    (image : CopySources.Image T.table v rows (T.rowShape v nl) old T.payload demand
      (T.inputBits v bits) mem source)
    (prefixReady : CopySources.Before T.table v T.payload source
      (u := T.copies) (s := T.headerWidth) adm.numbers)
    (hRoom : ∀ j : Fin k, Fits w (mem (rows.counters + j.val) + T.copies)) :
    let selected := T.select v demand bits
    ∃ y, ExecWithin w (NativeRefreshJob.code T.probes T.arcCount T.extra)
        (NativeRefreshJob.initial T.table v T.anchor (T.incidentOrder v nl) T.arcOrder adm rows
          T.copies T.headerWidth (T.rowShape v nl).bits T.payload mem) y
        (NativeRefreshJob.ticks T.probes T.arcCount T.extra T.copies T.headerWidth
          (T.rowShape v nl).bits) ∧
      y.regs (NativeRefreshJob.verdict T.probes T.arcCount T.extra) = selected.isSome.toNat ∧
      (∀ j : Fin k, y.mem (rows.counters + j.val) = mem (rows.counters + j.val) +
        selected.elim 0 (fun labels => exponent (number ∘ labels) j)) ∧
      ∀ a, (a < adm.numbers ∨ adm.numbers + T.copies ≤ a) →
        (a < rows.scatter.rows ∨ rows.output + T.copies ≤ a) →
        (a < rows.counters ∨ rows.counters + k ≤ a) → y.mem a = mem a := by
  let : Fintype D := T.finite
  exact NativeRefreshJob.exec T.table v T.anchor (T.incidentOrder v nl) T.arcOrder adm rows
    (T.rowShape v nl) number old T.payload demand (T.inputBits v bits) mem source
    valid sumFit hCap sameNumbers hEnd hNumbers hTable hRows hOutput hCounters separate
    hWidths hHeaders
    hTableRead image prefixReady hRoom

/-- The physical arguments and selected coordinates of the installed refresh template. -/
noncomputable def replayRow {k : ℕ} (v : Fin n) (nl : ∀ i, G.neighbor v i ≠ v)
    (adm : SelectorAdmission.Layout (G.PortArcs v)) (rows : RowsLayout T.extra)
    (number : T.parameters.Parameter → Fin k) (demand : WireEnds tieSrc tieDst old v)
    (bits : (e : G.PortArcs v) → BitString (announced e.val)) :
    Row (NativeRefreshJob.admitRegs T.probes T.arcCount + (NativeRefreshJob.scanRegs T.extra + 7)) k
    where
  words := (NativeRefreshJob.initial T.table v T.anchor (T.incidentOrder v nl) T.arcOrder adm rows
    T.copies T.headerWidth (T.rowShape v nl).bits T.payload (fun _ => 0)).regs
  clock := NativeRefreshJob.ticks T.probes T.arcCount T.extra T.copies T.headerWidth
    (T.rowShape v nl).bits
  copies := T.copies
  selected := (T.select v demand bits).map (fun labels => number ∘ labels)

/-- Attach the checked refresh template to the mixed supervisor's protected prefix. -/
theorem replay_runs {w k : ℕ} (v : Fin n) (nl : ∀ i, G.neighbor v i ≠ v)
    (adm : SelectorAdmission.Layout (G.PortArcs v)) (rows : RowsLayout T.extra)
    (number : T.parameters.Parameter → Fin k) (demand : WireEnds tieSrc tieDst old v)
    (bits : (e : G.PortArcs v) → BitString (announced e.val)) (L : Layout) (mem : ℕ → ℕ)
    (source : CopySources (G := G) (columnCount := T.arcCount) v)
    (valid : adm.Valid T.arcCount w T.table.count T.copies T.headerWidth)
    (sumFit : Fits w (T.copies * (T.rowShape v nl).bits))
    (cap : (T.rowShape v nl).bits ≤ w) (sameNumbers : rows.scatter.selectors = adm.numbers)
    (hEnd : Fits w (rows.scatter.rows + (T.extra + 1) + T.copies * (T.extra + 1)))
    (hNumbers : adm.numbers + T.copies ≤ rows.scatter.rows)
    (hRows : rows.scatter.rows + T.copies * (T.extra + 1) ≤ rows.output)
    (hOutput : Fits w (rows.output + T.copies)) (hCounters : Fits w (rows.counters + k))
    (separate : rows.output + T.copies ≤ rows.counters)
    (sameBank : rows.counters = L.counters) (hScratch : L.inputsEnd ≤ adm.numbers)
    (hTable : rows.table + slots T.table v (T.rowShape v nl) ≤ L.inputsEnd)
    (hWidthBefore : adm.table + T.arcCount * T.table.count ≤ L.inputsEnd)
    (hHeaderBefore : ∀ e, adm.header e + T.copies * T.headerWidth ≤ L.inputsEnd)
    (hWidths : ∀ (j : Fin T.table.count) (e : Fin T.arcCount),
      mem (adm.table + T.arcCount * j.val + e.val) = T.table.width j (T.arcOrder e))
    (hHeaders : ∀ (e : G.PortArcs v) (i : Fin T.copies) (j : Fin T.headerWidth),
      mem (adm.header e + i.val * T.headerWidth + j.val) =
        (((SelectorField.equivBits T.copies T.headerWidth (T.payload e.val)).symm
          (T.inputBits v bits e)).header i j).toNat)
    (hTableRead : ∀ j : Fin (slots T.table v (T.rowShape v nl)),
      mem (rows.table + j.val) = tableWord T.table v (T.rowShape v nl) number j)
    (image : CopySources.Image T.table v rows (T.rowShape v nl) old T.payload demand
      (T.inputBits v bits) mem source)
    (prefixReady : CopySources.Before T.table v T.payload source
      (u := T.copies) (s := T.headerWidth) L.inputsEnd)
    (current : ℕ → ℕ) (preserves : ∀ a < L.inputsEnd, current a = mem a)
    (hRoom : ∀ j : Fin k, Fits w (current (L.counters + j.val) + T.copies)) :
    Runs (refreshActor T.probes T.arcCount T.extra) L w
      (T.replayRow v nl adm rows number demand bits) current := by
  let shape := T.rowShape v nl
  have prefixAdmit : CopySources.Before T.table v T.payload source
      (u := T.copies) (s := T.headerWidth) adm.numbers :=
    ⟨fun e => (prefixReady.tie_widths e).trans_le hScratch,
      fun e => (prefixReady.tie_words e).trans hScratch,
      prefixReady.width_table.trans hScratch, fun e => (prefixReady.arc_words e).trans hScratch⟩
  have widths (j : Fin T.table.count) (e : Fin T.arcCount) :
      current (adm.table + T.arcCount * j.val + e.val) = T.table.width j (T.arcOrder e) := by
    have row : T.arcCount * j.val + T.arcCount ≤ T.arcCount * T.table.count := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left T.arcCount j.isLt
    exact (preserves _ (by have := e.isLt; omega)).trans (hWidths j e)
  have headers (e : G.PortArcs v) (i : Fin T.copies) (j : Fin T.headerWidth) :
      current (adm.header e + i.val * T.headerWidth + j.val) =
        (((SelectorField.equivBits T.copies T.headerWidth (T.payload e.val)).symm
          (T.inputBits v bits e)).header i j).toNat := by
    have limit := hHeaderBefore e
    have row : i.val * T.headerWidth + T.headerWidth ≤ T.copies * T.headerWidth := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right T.headerWidth i.isLt
    exact (preserves _ (by have := j.isLt; omega)).trans (hHeaders e i j)
  have table (j : Fin (slots T.table v shape)) :
      current (rows.table + j.val) = tableWord T.table v shape number j := by
    have extent : rows.table + slots T.table v shape ≤ L.inputsEnd := hTable
    exact (preserves _ (by have := j.isLt; omega)).trans (hTableRead j)
  obtain ⟨y, run, bit, counts, frame⟩ :=
    T.template_exec v nl adm rows number demand bits current source valid sumFit cap sameNumbers
      hEnd hNumbers (hTable.trans hScratch) hRows hOutput hCounters
    separate widths headers table
    (CopySources.Image.transport T.table v rows shape old T.payload demand
      (T.inputBits v bits) mem source image prefixReady preserves)
    prefixAdmit (fun j => by rw [sameBank]; exact hRoom j)
  have sameInput : NativeRefreshJob.initial T.table v T.anchor (T.incidentOrder v nl) T.arcOrder
      adm rows T.copies T.headerWidth shape.bits T.payload current =
        ⟨(T.replayRow v nl adm rows number demand bits).words, current⟩ := rfl
  refine ⟨y, sameInput ▸ run, ?_, ?_, ?_⟩
  · change _ = ((T.select v demand bits).map (fun labels => number ∘ labels)).isSome.toNat
    cases eq : T.select v demand bits <;> rw [eq] at bit <;> exact bit
  · intro j
    have count := counts j
    rw [sameBank] at count
    change _ = _ + (T.select v demand bits).elim 0
      (fun names => exponent (number ∘ names) j) at count
    change _ = _ + ((T.select v demand bits).map (fun labels => number ∘ labels)).elim 0 _
    cases eq : T.select v demand bits <;> rw [eq] at count <;> exact count
  · intro a ha
    have lo : L.inputsEnd ≤ rows.scatter.rows :=
      hScratch.trans ((Nat.le_add_right ..).trans hNumbers)
    have hi : adm.numbers + T.copies ≤ rows.counters :=
      by omega
    rw [← sameBank] at ha
    rcases ha with loA | hiA
    · exact frame a (Or.inl (loA.trans_le hScratch)) (Or.inl (loA.trans_le lo))
        (Or.inl (loA.trans_le (hScratch.trans ((Nat.le_add_right ..).trans hi))))
    · exact frame a (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr hiA)

end Cslib.RotationMap.PortTemplate

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open PartyTensor PortRefresh RotationMap

variable {K D : Type} [Field K] {n p r d₀ pad : ℕ}
  {L : Level n (2 ^ p) (p + r)} {N : L.Network K}
  {ports : RotationMap (Fin (2 ^ p)) D} {hn : 2 ≤ 2 ^ p}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀}
  (term : (plan L N).PortTerm (G := ports) (K := K))
  (v : Fin (n * 2 ^ p) × BitString r)

local notation "physical" => physicalNode (L := L) (ports := ports) (hn := hn)
  (nl := nl) (slots := slots) v

/-- The actual native template attached to this numbered term position. -/
def nativeTemplate := term.template (physical).1

variable (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)
  (bits : (e : Arc (n * 2 ^ p) d₀ r) → BitString ((termNetwork L N hn nl slots term).width e))

/-- The literal demand words addressed at this numbered port. -/
def nativeDemand : WireEnds tieSrc tieDst ((plan L N).blockWidth (physical).1) (physical).2 :=
  let z := incidentArguments L N hn nl slots term v bits
  (plan L N).localEnds physical h z.out z.inc

/-- The exact incident fields of this numbered port. -/
def nativeArcBits (e : ports.PortArcs (physical).2) : BitString (term.width (physical).1 e.val) :=
  (incidentArguments L N hn nl slots term v bits).internal e

/-- The native template consumes the original addressed prepared map occurrence. -/
theorem nativeTemplate_select_eq :
    (nativeTemplate (hn := hn) (nl := nl) (slots := slots) term v).select (physical).2
      (nativeDemand term v h bits) (nativeArcBits term v bits) =
      (preparedTerm (hn := hn) (nl := nl) (slots := slots) term).selectParameters v h bits () :=
  rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
