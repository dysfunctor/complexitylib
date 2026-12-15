/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalEventReplay
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalGeometry
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalAction
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalDatapath
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalGeometry
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalEventReplay
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalCommand
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalProbe
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.RegisterCopy
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# Native installation of chronological event replay

The live predecessor status and action packet determine the memory probe and
job command. From the selected physical row the caller places the two reader
addresses and passes the action words in native registers.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.EventReplay.Caller

open Layers Clock

private abbrev left {s : ℕ} : Fin s → Fin (s + 42) := Fin.castAdd 42
private abbrev right {s : ℕ} : Fin 42 → Fin (s + 42) := Fin.natAdd s
private abbrev probeAt : Fin 42 := 15
private abbrev commandEnd : Fin 42 := 26
private abbrev probeLength : Fin 42 := 13
private abbrev commandLength : Fin 42 := 27

private def argument : Fin 7 → Fin 42 := ![0, 1, 2, 3, 4, 34, 35]

/-- The native probe and command banks share the status and action mode inputs. -/
@[expose] def values (status : ℕ) (p : PublicControl.Packet) : Fin 7 → ℕ :=
  ![status, p.mode, p.a, p.b, p.c, status, p.mode]

/-- Clean event scratch with zero packet inputs and unselected addresses. -/
def template (w : ℕ) (mem : ℕ → ℕ) : Data 42 :=
  EventReplay.initial w 0 0 ⟨0, 0, 0, 0⟩ mem

private def addresses {s : ℕ} (row eventOffset : Fin s) : Code .exact (s + 42) :=
  .seq (.op (.exactBin .add (right probeAt) (left row) (left eventOffset))) <|
    .seq (.op (.exactBin .add (right commandEnd) (right probeAt) (right probeLength)))
      (.op (.exactBin .add (right commandEnd) (right commandEnd) (right commandLength)))

/-- Compute both physical reader addresses and copy the seven live inputs. -/
def load {s : ℕ} (source : Fin 7 → Fin s) (row eventOffset : Fin s) : Code .exact (s + 42) :=
  .seq (addresses row eventOffset)
    (copyBank (left ∘ source) (right ∘ argument) (right commandEnd))

private theorem argument_value (w atProbe status : ℕ) (p : PublicControl.Packet)
    (mem : ℕ → ℕ) (j : Fin 7) :
    (EventReplay.initial w atProbe status p mem).regs (argument j) = values status p j := by
  fin_cases j <;> rfl

private theorem addresses_value (w atProbe status : ℕ) (p : PublicControl.Packet)
    (mem : ℕ → ℕ) :
    (EventReplay.initial w atProbe status p mem).regs probeAt = atProbe ∧
      (EventReplay.initial w atProbe status p mem).regs commandEnd =
        atProbe + EventOutput.probeWidth w + 3 := ⟨rfl, rfl⟩

private theorem template_frame (w atProbe status : ℕ) (p : PublicControl.Packet)
    (mem : ℕ → ℕ) (j : Fin 42) (hArg : ∀ i, argument i ≠ j)
    (hProbe : j ≠ probeAt) (hEnd : j ≠ commandEnd) :
    (EventReplay.initial w atProbe status p mem).regs j = (template w mem).regs j := by
  fin_cases j <;> first | rfl | exact False.elim (hArg 0 rfl) | exact False.elim (hArg 1 rfl) |
    exact False.elim (hArg 2 rfl) | exact False.elim (hArg 3 rfl) | exact False.elim (hArg 4 rfl) |
    exact False.elim (hArg 5 rfl) | exact False.elim (hArg 6 rfl) | exact False.elim (hProbe rfl) |
    exact False.elim (hEnd rfl)

/-- Install the native arguments and preserve the caller registers and all memory. -/
theorem load_exec {m s w atProbe status : ℕ} (p : PublicControl.Packet)
    (source : Fin 7 → Fin s) (row eventOffset : Fin s) (x : Data s)
    (hStart : x.regs row + x.regs eventOffset = atProbe)
    (hSource : ∀ i, x.regs (source i) = values status p i)
    (room : Fits m (atProbe + EventOutput.outputWidth w)) :
    ∃ y, ExecWithin m (load source row eventOffset) (BucketLaunch.pair x (template w x.mem)) y 11 ∧
      y.mem = x.mem ∧ y.comap (Fin.castAdd 42) = x ∧
      y.comap (Fin.natAdd s) = EventReplay.initial w atProbe status p x.mem := by
  let a := BucketLaunch.pair x (template w x.mem)
  let n := atProbe + EventOutput.probeWidth w + 3
  let b := (a.set (right probeAt) atProbe).set (right commandEnd) n
  have hRow (i : Fin s) : a.regs (left i) = x.regs i := by
    simp only [a, BucketLaunch.pair, Fin.addCases_left]
  have hProbeLength : a.regs (right probeLength) = EventOutput.probeWidth w := by
    simp only [a, BucketLaunch.pair, Fin.addCases_right]
    rfl
  have hCommandLength : a.regs (right commandLength) = 3 := by
    simp only [a, BucketLaunch.pair, Fin.addCases_right]
    rfl
  have hn : Fits m n := by simpa only [n, EventOutput.outputWidth, Nat.add_assoc] using room
  have hs := hn.of_le (show atProbe ≤ n by dsimp only [n]; omega)
  have hp := hn.of_le (show atProbe + EventOutput.probeWidth w ≤ n by exact Nat.le_add_right ..)
  have inj : (right : Fin 42 → Fin (s + 42)).Injective := Fin.natAdd_injective _ _
  have hPL : (right probeLength : Fin (s + 42)) ≠ right probeAt := inj.ne (by decide)
  have hCL : (right commandLength : Fin (s + 42)) ≠ right probeAt := inj.ne (by decide)
  have hCE : (right commandLength : Fin (s + 42)) ≠ right commandEnd := inj.ne (by decide)
  have runA : ExecWithin m (addresses row eventOffset) a b 3 := by
    wram_exec [addresses, hRow, hStart, hProbeLength, hCommandLength, hs, hp, hn, n, hPL, hCL, hCE]
    wram_simp [b, n, Data.set, Function.update_idem]
  have hArg : argument.Injective := by
    change ∀ (i j : Fin 7), argument i = argument j → i = j
    decide
  have sep (i : Fin s) (j : Fin 42) : left i ≠ right j :=
    Fin.castAdd_ne_natAdd i j
  obtain ⟨y, hy, hm, hRead, hWrite⟩ := copyBank_exec (B := .exact)
    (left ∘ source) (right ∘ argument) (right commandEnd) (inj.comp hArg)
    (fun i j => sep (source i) (argument j)) m b
  have hFront (i : Fin s) : b.regs (left i) = x.regs i := by
    rw [show b = (a.set (right probeAt) atProbe).set (right commandEnd) n from rfl]
    simp only [Data.set_regs, Function.update_of_ne (sep i commandEnd),
      Function.update_of_ne (sep i probeAt), hRow]
  have hViews : b.comap right = ((template w x.mem).set probeAt atProbe).set commandEnd n := by
    unfold b
    rw [Data.comap_set inj, Data.comap_set inj]
    congr 1
    congr 1
    apply Data.ext
    · funext j
      simp only [a, BucketLaunch.pair, Data.comap_regs, Fin.addCases_right]
    · rfl
  obtain ⟨hProbe, hEnd⟩ := addresses_value w atProbe status p x.mem
  refine ⟨y, runA.seq hy, hm, Data.ext ?_ hm, Data.ext ?_ hm⟩
  · funext j
    rw [Data.comap_regs, hWrite _ (fun i => (sep j (argument i)).symm), hFront]
  · funext j
    by_cases h : ∃ i, argument i = j
    · obtain ⟨i, rfl⟩ := h
      change y.regs ((right ∘ argument) i) = _
      rw [hRead, Function.comp_apply, hFront, hSource, argument_value]
    · have hArg' (i : Fin 7) : argument i ≠ j := fun e => h ⟨i, e⟩
      rw [Data.comap_regs, hWrite _ (fun i e => hArg' i (inj e))]
      change (b.comap right).regs j = _
      rw [hViews]
      by_cases hEndReg : j = commandEnd
      · subst j
        rw [Data.set_regs_self]
        exact hEnd.symm
      · rw [Data.set_regs, Function.update_of_ne hEndReg]
        by_cases hProbeReg : j = probeAt
        · subst j
          rw [Data.set_regs_self]
          exact hProbe.symm
        · rw [Data.set_regs, Function.update_of_ne hProbeReg]
          exact (template_frame w atProbe status p x.mem j hArg' hProbeReg hEndReg).symm

/-- Set up and check the complete physical event from its live caller registers. -/
def check {s : ℕ} (source : Fin 7 → Fin s) (row eventOffset : Fin s) : Code .exact (s + 42) :=
  .seq (load source row eventOffset) (EventReplay.code.rename (Fin.natAdd s))

/-- The event comparison's result in the caller's enlarged register file. -/
abbrev verdict (s : ℕ) : Fin (s + 42) := Fin.natAdd s EventReplay.verdict

/-- The event check from actual runtime arguments has the exact Boolean verdict on the physical
terminal row and preserves the original caller frame. -/
theorem physical_exec {h low r k w base m s : ℕ} (v : Position h) (o : Offset low)
    (fixedAt pre ticks status : ℕ) (p : PublicControl.Packet) (x : Data s)
    (source : Fin 7 → Fin s) (row eventOffset : Fin s)
    (out : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let atProbe := L.current o.val + ((r + 2) * k + (w + 1))
    Fits m (2 ^ w) → Fits m 13 → Fits m (atProbe + EventOutput.outputWidth w) →
    (∀ b i, x.mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (∀ i, x.regs (source i) = values status p i) → x.regs row + x.regs eventOffset = atProbe →
    ∃ y, ExecWithin m (check source row eventOffset) (BucketLaunch.pair x (template w x.mem)) y
        (16 * EventOutput.probeWidth w + 77) ∧ y.mem = x.mem ∧
      y.comap (Fin.castAdd 42) = x ∧
      y.regs (verdict s) ≤ 1 ∧ (y.regs (verdict s) = 1 ↔
        List.ofFn (eventPart (terminalTick v out o)) = EventOutput.format w status p) := by
  intro L P atProbe wide constants room ho hs hAddress
  obtain ⟨a, ha, ham, haLeft, haRight⟩ := load_exec p source row eventOffset x hAddress hs room
  obtain ⟨b, hb, hbm, hbb, hbv⟩ := EventReplay.physical_exec (base := base)
    v o fixedAt pre ticks status p x.mem out wide constants room ho
  have inj : (right : Fin 42 → Fin (s + 42)).Injective := Fin.natAdd_injective _ _
  let y := b.extend right a
  have runB : ExecWithin m (EventReplay.code.rename right) a y
      (16 * EventOutput.probeWidth w + 66) := (haRight.symm ▸ hb).rename inj
  have hRead : y.regs (verdict s) = b.regs EventReplay.verdict :=
    Data.extend_regs_of_eq inj b a _ _ rfl
  refine ⟨y, (ha.seq runB).mono (by omega), hbm, Data.ext ?_ hbm, hRead ▸ hbb, hRead ▸ hbv⟩
  funext j
  rw [Data.comap_regs, Data.extend_regs_of_forall_ne b a _ (fun i =>
    (Fin.castAdd_ne_natAdd j i).symm)]
  exact congrArg (fun d : Data s => d.regs j) haLeft

private abbrev geom : Fin 195 → Fin 196 := Fin.castAdd 1

private def eventInputs : Fin 7 → Fin 196 :=
  let state := geom (Geometry.datapath Datapath.status)
  ![state, geom (Geometry.datapath 7), geom (Geometry.datapath 8), geom (Geometry.datapath 9),
    geom (Geometry.datapath 10), state, geom (Geometry.datapath 7)]

private def layout (r k w : ℕ) (x : Data 195) : Data 196 :=
  BucketLaunch.pair x (⟨fun _ => (r + 2) * k + (w + 1), x.mem⟩ : Data 1)

/-- The physical event call on the same live geometry registers as the column replay. -/
def fromGeometry : Code .exact 238 := check eventInputs (geom Geometry.currentAddress) 195

/-- Retain the complete chronological datapath and prepare the event scratch. -/
def geometryInitial (r k w : ℕ) (x : Data 195) : Data 238 :=
  BucketLaunch.pair (layout r k w x) (template w x.mem)

/-- The ready native datapath supplies every run-specific argument to event replay. -/
theorem geometry_exec {h low r k w base m : ℕ} (v : Position h) (o : Offset low)
    (fixedAt pre ticks status : ℕ) (p : PublicControl.Packet) (x : Data 195)
    (out : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let result := x.comap Geometry.datapath
    Fits m (2 ^ w) → Fits m 13 → Fits m (L.current o.val + tickWidth r k w) →
    (∀ b i, x.mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    x.regs Geometry.currentAddress = L.current o.val →
    result.regs Datapath.status = status → Datapath.action result = p →
    ∃ y, ExecWithin m fromGeometry (geometryInitial r k w x) y
        (16 * EventOutput.probeWidth w + 77) ∧ y.mem = x.mem ∧
      y.comap (Fin.castAdd 43) = x ∧ y.regs (verdict 196) ≤ 1 ∧ (y.regs (verdict 196) = 1 ↔
        List.ofFn (eventPart (terminalTick v out o)) = EventOutput.format w status p) := by
  intro L P result wide constants room ho hCur hStatus hPacket
  let a := layout r k w x
  have hRead (i : Fin 195) : a.regs (geom i) = x.regs i := by
    simp only [a, layout, BucketLaunch.pair, Fin.addCases_left]
  have hMode : Datapath.action result = ⟨x.regs (Geometry.datapath 7),
      x.regs (Geometry.datapath 8), x.regs (Geometry.datapath 9),
      x.regs (Geometry.datapath 10)⟩ := by
    simp only [result, Datapath.action, Action.Clocked.output, Action.output, Data.comap_regs]
    rfl
  have hSrc (i : Fin 7) : a.regs (eventInputs i) = values status p i := by
    have hp := hMode.symm.trans hPacket
    fin_cases i
    · exact (hRead _).trans hStatus
    · exact (hRead _).trans (congrArg PublicControl.Packet.mode hp)
    · exact (hRead _).trans (congrArg PublicControl.Packet.a hp)
    · exact (hRead _).trans (congrArg PublicControl.Packet.b hp)
    · exact (hRead _).trans (congrArg PublicControl.Packet.c hp)
    · exact (hRead _).trans hStatus
    · exact (hRead _).trans (congrArg PublicControl.Packet.mode hp)
  have hAddr : a.regs (geom Geometry.currentAddress) + a.regs 195 =
      L.current o.val + ((r + 2) * k + (w + 1)) := by
    rw [hRead, hCur]
    rfl
  have hRoom : Fits m (L.current o.val + ((r + 2) * k + (w + 1)) +
      EventOutput.outputWidth w) := by simpa only [tickWidth, Nat.add_assoc] using room
  obtain ⟨y, hy, hm, frame, bit, correct⟩ := physical_exec (base := base)
    v o fixedAt pre ticks status p a eventInputs (geom Geometry.currentAddress) 195 out
      wide constants hRoom ho hSrc hAddr
  refine ⟨y, hy, hm, Data.ext ?_ hm, bit, correct⟩
  funext j
  change y.regs (Fin.castAdd 42 (geom j)) = x.regs j
  exact (congrArg (fun d : Data 196 => d.regs (geom j)) frame).trans (hRead j)

private abbrev geometryBank : Fin 195 → Fin 238 := Fin.castAdd 42 ∘ geom

private theorem geometryBank_injective : geometryBank.Injective :=
  (Fin.castAdd_injective 196 42).comp (Fin.castAdd_injective 195 1)

private theorem geometry_view (r k w : ℕ) (x : Data 195) :
    (geometryInitial r k w x).comap geometryBank = x := by
  apply Data.ext
  · funext i
    rw [Data.comap_regs]
    simp only [geometryInitial, layout, BucketLaunch.pair, Function.comp_apply, Fin.addCases_left]
  · rfl

private theorem geometry_replace (r k w : ℕ) (a b : Data 195) (hm : b.mem = a.mem) :
    b.extend geometryBank (geometryInitial r k w a) = geometryInitial r k w b := by
  apply Data.ext
  · funext i
    refine Fin.addCases (m := 195) (n := 43) (fun j => ?_) (fun j => ?_) i
    · rw [show Fin.castAdd 43 j = geometryBank j from Fin.ext rfl]
      rw [Data.extend_regs_of_eq geometryBank_injective b _ _ _ rfl]
      rw [← Data.comap_regs, geometry_view]
    · rw [Data.extend_regs_of_forall_ne (f := geometryBank) b _ _
          (fun k => Fin.castAdd_ne_natAdd k j)]
      refine Fin.addCases (m := 1) (n := 42) (fun j => ?_) (fun j => ?_) j
      · change (geometryInitial r k w a).regs (Fin.castAdd 42 (Fin.natAdd 195 j)) =
          (geometryInitial r k w b).regs (Fin.castAdd 42 (Fin.natAdd 195 j))
        simp only [geometryInitial, layout, BucketLaunch.pair,
          Fin.addCases_left, Fin.addCases_right]
      · have hj : Fin.natAdd 195 (Fin.natAdd 1 j) = (Fin.natAdd 196 j : Fin 238) :=
          Fin.ext (Nat.add_assoc 195 1 j.val).symm
        rw [hj]
        simp only [geometryInitial, BucketLaunch.pair, Fin.addCases_right, hm]
  · rfl

private abbrev guard : Fin 238 := 196

/-- Only active chronological offsets read a datapath and an event. -/
def step {r : ℕ} (p : List (Jobs.Instruction .exact r)) : Code .exact 238 :=
  .seq ((Geometry.evaluate p).rename geometryBank) <|
    .branch (.eq (geometryBank Geometry.active) guard)
      (.op (.const (verdict 196) 1)) fromGeometry

/-- Check one active offset using the selected instruction source. -/
def stepWith (lookup : Code .exact 7) : Code .exact 238 :=
  .seq ((Geometry.evaluateWith lookup).rename geometryBank) <|
    .branch (.eq (geometryBank Geometry.active) guard)
      (.op (.const (verdict 196) 1)) fromGeometry

/-- Embedded dispatch gives the original step code. -/
theorem stepWith_embedded {r : ℕ} (p : List (Jobs.Instruction .exact r)) :
    stepWith (Fetch.Backend.embedded p).program = step p := by
  simp only [stepWith, step, Geometry.evaluateWith_embedded]

/-- Scratch and fixed geometry for a single physical offset. -/
def stepInitial (L : Layout) (o r k w : ℕ) (mem : ℕ → ℕ) : Data 238 :=
  geometryInitial r k w (Geometry.selectInput L o r k w mem)

/-- An event's row template includes the physical program tape arguments. -/
def stepInitialWith (dispatch : Fetch.Backend) (L : Layout) (o r k w : ℕ)
    (mem : ℕ → ℕ) : Data 238 :=
  geometryInitial r k w (Geometry.selectInputWith dispatch L o r k w mem)

/-- Embedded dispatch gives the original step template. -/
theorem stepInitialWith_embedded {q : ℕ} (p : List (Jobs.Instruction .exact q))
    (L : Layout) (o r k w : ℕ) (mem : ℕ → ℕ) :
    stepInitialWith (Fetch.Backend.embedded p) L o r k w mem = stepInitial L o r k w mem := by
  simp only [stepInitialWith, stepInitial, Geometry.selectInputWith_embedded]

/-- Starting from a physical offset, the native program checks the corresponding event when that
row is in the chronological window. It leaves the entire packet and fixed image intact. -/
theorem step_exec_with {h low r k w base m : ℕ} (dispatch : Fetch.Backend)
    (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (v : Position h) (o : Offset low)
    (fixedAt pre ticks : ℕ) (start : RowAdjacency.Row r k) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let before := predecessorTick v pre start out inc o
    let now := terminalTick v out o
    let row := rowPart before
    let z := RowAdjacency.clockSignals control alu w p (RowAdjacency.readRow row) (slotPart now)
    Fits m (L.origin + o.val) → Fits m (r + 2) → Fits m (L.previous o.val + (r + 2) * k) →
    Fits m (L.current o.val + tickWidth r k w) → k ≤ m → w + 1 ≤ m →
    Fits m (Arithmetic.budget w) → Fits m 13 →
    (∀ b a, mem (P.outBase b + SlotDirection.ordinal a) = (out b a).toNat) →
    (∀ b a, mem (P.incBase b + SlotDirection.ordinal a) = (inc b a).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat) →
    dispatch.Sound m p mem →
    ∃ y, ExecWithin m (stepWith dispatch.program) (stepInitialWith dispatch L o.val r k w mem) y
        (88 * k + 3 * dispatch.ticks + 11 * (w + 1) + 16 * EventOutput.probeWidth w + 259) ∧
      y.mem = mem ∧ y.regs (verdict 196) ≤ 1 ∧ (y.regs (verdict 196) = 1 ↔
        ((L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop) →
          List.ofFn (eventPart now) = EventOutput.format w (row .status).val z.action)) := by
  intro L P before now row z hAbs hR hPrev hRow hk hw hBudget h13 ho hi hf sound
  let g := Geometry.selectInputWith dispatch L o.val r k w mem
  have hSlot : Fits m (L.current o.val + (r + 2) * k + (w + 1)) := hRow.of_le (by
    rw [tickWidth]
    omega)
  obtain ⟨a, ha, ham, hab, haOk, haReady⟩ := Geometry.evaluate_exec_with (base := base)
    dispatch control alu p v o fixedAt pre ticks start mem out inc hAbs hR hPrev hSlot hk hw hBudget
      sound ho hi hf
  have runA : ExecWithin m ((Geometry.evaluateWith dispatch.program).rename geometryBank)
      (stepInitialWith dispatch L o.val r k w mem) (geometryInitial r k w a)
      (88 * k + 3 * dispatch.ticks + 11 * (w + 1) + 180) := by
    have ready : ExecWithin m (Geometry.evaluateWith dispatch.program)
        ((geometryInitial r k w g).comap geometryBank) a
        (88 * k + 3 * dispatch.ticks + 11 * (w + 1) + 180) := by
      rw [geometry_view]
      exact ha
    have hg : g.mem = mem := rfl
    rw [stepInitialWith, ← geometry_replace r k w g a (ham.trans hg.symm)]
    exact ready.rename geometryBank_injective
  let mid := geometryInitial r k w a
  have hActive : mid.regs (geometryBank Geometry.active) = a.regs Geometry.active := by
    change ((geometryInitial r k w a).comap geometryBank).regs Geometry.active = _
    rw [geometry_view]
  have hZero : mid.regs guard = 0 := rfl
  by_cases hc : a.regs Geometry.active = 1
  · obtain ⟨hPacket, _, _, _, hStatus, _, _, _, hCurrent⟩ := haReady hc
    have hGuard : ¬ (Cond.eq (geometryBank Geometry.active) guard).Holds mid := by
      change ¬ mid.regs (geometryBank Geometry.active) = mid.regs guard
      rw [hActive, hZero, hc]
      exact Nat.one_ne_zero
    have span : Fits m (2 ^ w) := hBudget.of_le (by unfold Arithmetic.budget; omega)
    have outImage (b i) : a.mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat := by
      rw [ham]
      exact ho b i
    obtain ⟨y, hy, hym, _, hyb, hyv⟩ := geometry_exec (base := base)
      v o fixedAt pre ticks (row .status).val z.action a out span h13 hRow outImage
        hCurrent hStatus hPacket
    refine ⟨y, (runA.seq (ExecWithin.branch_neg hGuard hy)).mono (by omega), hym.trans ham, hyb, ?_⟩
    refine hyv.trans ⟨fun he _ => he, fun h => h (haOk.mp hc)⟩
  · have hOff : a.regs Geometry.active = 0 := by omega
    have hGuard : (Cond.eq (geometryBank Geometry.active) guard).Holds mid := by
      change mid.regs (geometryBank Geometry.active) = mid.regs guard
      rw [hActive, hZero, hOff]
    let y := mid.set (verdict 196) 1
    have runB : ExecWithin m (.op (B := .exact) (.const (verdict 196) 1)) mid y 1 :=
      ExecWithin.const (h13.of_le (by decide : 1 ≤ 13))
    have hy : y.regs (verdict 196) = 1 := Data.set_regs_self _ _ _
    refine ⟨y, (runA.seq (ExecWithin.branch_pos hGuard runB)).mono (by omega), ham, hy.le, ?_⟩
    constructor
    · exact fun _ h => (hc (haOk.mpr h)).elim
    · exact fun _ => hy

/-- Starting from a physical offset, the native program checks the corresponding event when that
row is in the chronological window. It leaves the entire packet and fixed image intact. -/
theorem step_exec {h low r k w base m : ℕ}
    (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (v : Position h) (o : Offset low)
    (fixedAt pre ticks : ℕ) (start : RowAdjacency.Row r k) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let before := predecessorTick v pre start out inc o
    let now := terminalTick v out o
    let row := rowPart before
    let z := RowAdjacency.clockSignals control alu w p (RowAdjacency.readRow row) (slotPart now)
    Fits m (L.origin + o.val) → Fits m (r + 2) → Fits m (L.previous o.val + (r + 2) * k) →
    Fits m (L.current o.val + tickWidth r k w) → k ≤ m → w + 1 ≤ m →
    Fits m (Arithmetic.budget w) → Fits m 13 →
    (∀ b a, mem (P.outBase b + SlotDirection.ordinal a) = (out b a).toNat) →
    (∀ b a, mem (P.incBase b + SlotDirection.ordinal a) = (inc b a).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat) →
    (∀ ins ∈ p, Fetch.FitsFields m (fields (some ins))) →
    ∃ y, ExecWithin m (step p) (stepInitial L o.val r k w mem) y
        (88 * k + 9 * p.length + 11 * (w + 1) + 16 * EventOutput.probeWidth w + 271) ∧
      y.mem = mem ∧ y.regs (verdict 196) ≤ 1 ∧ (y.regs (verdict 196) = 1 ↔
        ((L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop) →
          List.ofFn (eventPart now) = EventOutput.format w (row .status).val z.action)) := by
  intro L P before now row z hAbs hR hPrev hRow hk hw hBudget h13 ho hi hf hFits
  obtain ⟨y, hr, hm, hb, hv⟩ := step_exec_with (base := base) (Fetch.Backend.embedded p)
    control alu p v o fixedAt pre ticks start mem out inc
      hAbs hR hPrev hRow hk hw hBudget h13 ho hi hf
        (Fetch.Backend.embedded_sound p mem hFits)
  rw [stepWith_embedded, stepInitialWith_embedded] at hr
  refine ⟨y, hr.mono ?_, hm, hb, hv⟩
  simp only [Fetch.Backend.embedded]
  omega

/-- Event scratch initialization retains the source memory. -/
@[simp] theorem stepInitial_mem_with (dispatch : Fetch.Backend) (L : Layout) (o r k w : ℕ)
    (mem : ℕ → ℕ) :
    (stepInitialWith dispatch L o r k w mem).mem = mem := by
  change (Geometry.selectInputWith dispatch L o r k w mem).mem = mem
  exact Geometry.selectInput_mem_with dispatch L o r k w mem

@[simp] theorem stepInitial_mem (L : Layout) (o r k w : ℕ) (mem : ℕ → ℕ) :
    (stepInitial L o r k w mem).mem = mem := by
  simpa only [stepInitialWith_embedded] using stepInitial_mem_with
    (Fetch.Backend.embedded ([] : List (Jobs.Instruction .exact 0))) L o r k w mem

/-- The reset template for a chronological event changes only its offset register. -/
theorem stepInitial_set_offset_with (dispatch : Fetch.Backend) (L : Layout) (old o r k w : ℕ)
    (mem : ℕ → ℕ) :
    (stepInitialWith dispatch L old r k w mem).set 0 o =
      stepInitialWith dispatch L o r k w mem := by
  change (stepInitialWith dispatch L old r k w mem).set
    (Fin.castAdd 42 (Fin.castAdd 1 (0 : Fin 195))) o = _
  simp only [stepInitialWith, geometryInitial, layout, BucketLaunch.pair_set_left,
    Geometry.selectInput_set_offset_with, Geometry.selectInput_mem_with]

theorem stepInitial_set_offset (L : Layout) (old o r k w : ℕ) (mem : ℕ → ℕ) :
    (stepInitial L old r k w mem).set 0 o = stepInitial L o r k w mem := by
  simpa only [stepInitialWith_embedded] using stepInitial_set_offset_with
    (Fetch.Backend.embedded ([] : List (Jobs.Instruction .exact 0))) L old o r k w mem

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.EventReplay.Caller
