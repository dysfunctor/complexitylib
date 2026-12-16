/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalColumnInput
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalGeometry
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalNormalize
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalAction
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalDatapath
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalGeometry
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalNormalize
import CslibFrontier.Computability.WordRAM.RegisterFrame
import Mathlib.Tactic.FinCases

/-!
# Native chronological column replay from the live datapath

The register file from chronological evaluation supplies the actual predecessor
and current addresses, packet, status, PC, destination and arithmetic result.
The per-column call uses them to read the old and claimed words at runtime.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.ColumnReplay

open Layers Clock RowAdjacency Circuits Circuits.Boolean

private abbrev geo : Fin 195 → Fin 197 := Fin.castAdd 2
private abbrev retained : Fin 197 → Fin 227 := Fin.castAdd 30
private abbrev columnBank : Fin 30 → Fin 227 := Fin.natAdd 197
private abbrev dp (i : Fin 51) : Fin 197 := geo (Geometry.datapath i)
private abbrev lane : Fin 197 := 195
private abbrev endOffset : Fin 197 := 196

private def arguments : Fin 5 → Fin 197 :=
  ![geo Geometry.previousAddress, dp Datapath.status, dp Datapath.pcWord,
    dp Datapath.destination, dp Datapath.value]

private def source : Fin 9 → Fin 227 :=
  ![retained (dp 7), retained (dp 8), retained (dp 9), retained (dp 10), retained lane,
    columnBank ColumnInput.FromRow.pcWord, columnBank ColumnInput.FromRow.previousWord,
    columnBank ColumnInput.FromRow.resultWord, retained (dp Datapath.fault)]

private abbrev current : Fin 227 := retained (geo Geometry.currentAddress)

/-- The checked datapath feeds one physical register column or header column. -/
def code : Code .exact 267 :=
  .seq ((ColumnInput.FromRow.Caller.read arguments).rename (Fin.castAdd 40))
    (Normalize.Caller.check source current (retained endOffset))

private def geometry {r : ℕ} (k : ℕ) (c : Column r) (x : Data 195) : Data 197 :=
  BucketLaunch.pair x (⟨![c.index, (c.index + 1) * k], x.mem⟩ : Data 2)

private def colTemplate {r : ℕ} (k w : ℕ) (c : Column r) (mem : ℕ → ℕ) : Data 30 :=
  ColumnInput.FromRow.initial r k w 0 0 0 0 0 (ColumnInput.FromRow.registerIndex c) mem

private def cmpTemplate (r k : ℕ) (mem : ℕ → ℕ) : Data 40 :=
  Normalize.initial r k 0 (fun _ => 0) mem

/-- The live geometry and datapath state are used directly; only the lane and scratch banks
are initialized for the selected column. -/
def initial {r : ℕ} (k w : ℕ) (c : Column r) (x : Data 195) : Data 267 :=
  BucketLaunch.pair (BucketLaunch.pair (geometry k c x) (colTemplate k w c x.mem))
    (cmpTemplate r k x.mem)

/-- Verdict of one chronological column. -/
abbrev verdict : Fin 267 := Normalize.Caller.verdict 227

/-- Run both physical reads from the live datapath, in the same memory used by
`Geometry.evaluate_exec`. The chronological caller registers retain their values. -/
theorem physical_exec {h low r k w base m : ℕ} (cmp : RowAdjacency.Family) (z : Signals r)
    (c : Column r) (v : Position h) (o : Offset low) (fixedAt pre ticks dest : ℕ)
    (start : Row r k) (x : Data 195) (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let before := predecessorTick v pre start out inc o
    let now := terminalTick v out o
    let row := rowPart before
    let a : Registers r := ⟨(row .value).val, fun j => (row (.reg j)).val⟩
    let state := (row .status).val
    let result := x.comap Geometry.datapath
    Fits m (r + 2) → Fits m (L.previous o.val + (r + 2) * k) → k ≤ m →
    Fits m (2 ^ k) → Fits m (2 ^ w) → Fits m 13 → Fits m (L.current o.val + c.index * k + k) →
    (∀ b i, x.mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (∀ b i, x.mem (P.incBase b + SlotDirection.ordinal i) = (inc b i).toNat) →
    (∀ j : Fin ((r + 2) * k), x.mem (fixedAt + j.val) = (packedRow start j).toNat) →
    x.regs Geometry.previousAddress = L.previous o.val →
    x.regs Geometry.currentAddress = L.current o.val →
    result.regs Datapath.status = state → result.regs Datapath.pcWord = (row .value).val →
    result.regs Datapath.destination = dest → Datapath.action result = z.action →
    result.regs Datapath.fault = z.fault.toNat →
    (z.current = if state = 0 then a else ⟨0, fun _ => 0⟩) →
    (∀ j, z.arithmetic j = if state = 0 then
      (if j.val = dest then result.regs Datapath.value else a.regs j % 2 ^ w) else 0) →
    ∃ y, ExecWithin m code (initial k w c x) y (22 * k + 78) ∧ y.mem = x.mem ∧
      y.comap (Fin.castAdd 72) = x ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ (cmp.circuitry r k).eval interpretation
        (encode k (RowAdjacency.input z.action z.current z.arithmetic z.fault c
          (rowPart now c).val)) 0 = true) := by
  intro L P before now row a state result hr hPrevRoom width hk hw wide hEndRoom
    ho hi hf hPrev hCur hState hPC hDest hAction hFault hCurrent hALU
  let g := geometry k c x
  have initialRead (j : Fin 195) : g.regs (geo j) = x.regs j := by
    simp only [g, geometry, BucketLaunch.pair, Fin.addCases_left]
  have arg (i : Fin 5) : g.regs (arguments i) =
      ColumnInput.FromRow.Caller.values (L.previous o.val) state (row .value).val dest
        (result.regs Datapath.value) i := by
    fin_cases i
    · exact (initialRead _).trans hPrev
    · exact (initialRead _).trans hState
    · exact (initialRead _).trans hPC
    · exact (initialRead _).trans hDest
    · exact initialRead _
  obtain ⟨u, hu, hum, huGeo, huPC, huOld, huALU⟩ :=
    ColumnInput.FromRow.Caller.physical_exec (base := base)
      z c v o fixedAt pre ticks dest (result.regs Datapath.value) start g arguments out inc
        hr hPrevRoom width hk hw ho hi hf hCurrent hALU arg
  have front (i : Fin 197) : u.regs (retained i) = g.regs i :=
    congrArg (fun d : Data 197 => d.regs i) huGeo
  have hPacket : Datapath.action result = ⟨x.regs (Geometry.datapath 7),
      x.regs (Geometry.datapath 8), x.regs (Geometry.datapath 9),
      x.regs (Geometry.datapath 10)⟩ := by
    simp only [result, Datapath.action, Action.Clocked.output, Action.output, Data.comap_regs]
    rfl
  have loaded (i : Fin 9) : u.regs (source i) = Normalize.buses z c i := by
    have packet := hPacket.symm.trans hAction
    fin_cases i
    · exact (front _).trans ((initialRead _).trans (congrArg PublicControl.Packet.mode packet))
    · exact (front _).trans ((initialRead _).trans (congrArg PublicControl.Packet.a packet))
    · exact (front _).trans ((initialRead _).trans (congrArg PublicControl.Packet.b packet))
    · exact (front _).trans ((initialRead _).trans (congrArg PublicControl.Packet.c packet))
    · exact (front _).trans rfl
    · exact huPC
    · exact huOld
    · exact huALU
    · exact (front _).trans ((initialRead _).trans hFault)
  have hEnd : u.regs current + u.regs (retained endOffset) = L.current o.val + c.index * k + k := by
    rw [show u.regs current = L.current o.val from
      (front _).trans ((initialRead _).trans hCur)]
    rw [show u.regs (retained endOffset) = (c.index + 1) * k from (front _).trans rfl]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have outImage (b i) : u.mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat := by
    rw [hum]
    exact ho b i
  obtain ⟨y, hy, hym, hyFront, hyBit, hyVal⟩ := Normalize.Caller.physical_exec (base := base)
    cmp z c v o fixedAt pre ticks u source current (retained endOffset) out hk hr wide hEndRoom
      width outImage loaded hEnd
  have runU := Prepare.run_left (cmpTemplate r k x.mem) hu
  rw [show u.mem = x.mem from hum] at hy
  have hm := hym.trans hum
  refine ⟨y, (runU.seq hy).mono (by omega), hm, Data.ext ?_ hm, hyBit, hyVal⟩
  funext j
  change y.regs (Fin.castAdd 40 (retained (geo j))) = x.regs j
  exact (congrArg (fun d : Data 227 => d.regs (retained (geo j))) hyFront).trans
    ((front _).trans (initialRead j))

private abbrev geometryBank : Fin 195 → Fin 267 := Fin.castAdd 40 ∘ retained ∘ geo

private theorem geometryBank_injective : geometryBank.Injective :=
  (Fin.castAdd_injective 227 40).comp
    ((Fin.castAdd_injective 197 30).comp (Fin.castAdd_injective 195 2))

private theorem geometry_view {r : ℕ} (k w : ℕ) (c : Column r) (x : Data 195) :
    (initial k w c x).comap geometryBank = x := by
  apply Data.ext
  · funext i
    simp only [Data.comap_regs, initial, geometry, BucketLaunch.pair,
      Function.comp_apply, Fin.addCases_left]
  · rfl

private theorem geometry_replace {r : ℕ} (k w : ℕ) (c : Column r) (a b : Data 195)
    (hm : b.mem = a.mem) : b.extend geometryBank (initial k w c a) = initial k w c b := by
  apply Data.ext
  · funext i
    refine Fin.addCases (m := 195) (n := 72) (fun j => ?_) (fun j => ?_) i
    · rw [show Fin.castAdd 72 j = geometryBank j from Fin.ext rfl]
      rw [Data.extend_regs_of_eq geometryBank_injective b _ _ _ rfl]
      rw [← Data.comap_regs, geometry_view]
    · rw [Data.extend_regs_of_forall_ne (f := geometryBank) b _ _
          (fun k => Fin.castAdd_ne_natAdd k j)]
      refine Fin.addCases (m := 32) (n := 40) (fun j => ?_) (fun j => ?_) j
      · refine Fin.addCases (m := 2) (n := 30) (fun j => ?_) (fun j => ?_) j
        · have he : Fin.natAdd 195 (Fin.castAdd 40 (Fin.castAdd 30 j)) =
              Fin.castAdd 40 (retained (Fin.natAdd 195 j)) := Fin.ext rfl
          rw [he]
          simp only [initial, geometry, BucketLaunch.pair, Fin.addCases_left,
            Fin.addCases_right]
        · have he : Fin.natAdd 195 (Fin.castAdd 40 (Fin.natAdd 2 j)) =
              (Fin.castAdd 40 (Fin.natAdd 197 j) : Fin 267) :=
            Fin.ext (Nat.add_assoc 195 2 j.val).symm
          rw [he]
          simp only [initial, BucketLaunch.pair, Fin.addCases_left, Fin.addCases_right, hm]
      · have he : Fin.natAdd 195 (Fin.natAdd 32 j) = (Fin.natAdd 227 j : Fin 267) :=
          Fin.ext (Nat.add_assoc 195 32 j.val).symm
        rw [he]
        simp only [initial, BucketLaunch.pair, Fin.addCases_right, hm]
  · rfl

private abbrev guard : Fin 267 := 227

/-- Evaluate one offset and check one physical successor column when the offset is active. -/
def step {r : ℕ} (p : List (Jobs.Instruction .exact r)) : Code .exact 267 :=
  .seq ((Geometry.evaluate p).rename geometryBank) <|
    .branch (.eq (geometryBank Geometry.active) guard) (.op (.const verdict 1)) code

/-- Check one active offset using the selected instruction source. -/
def stepWith (lookup : Code .exact 7) : Code .exact 267 :=
  .seq ((Geometry.evaluateWith lookup).rename geometryBank) <|
    .branch (.eq (geometryBank Geometry.active) guard) (.op (.const verdict 1)) code

/-- Embedded dispatch gives the original step code. -/
theorem stepWith_embedded {r : ℕ} (p : List (Jobs.Instruction .exact r)) :
    stepWith (Fetch.Backend.embedded p).program = step p := by
  simp only [stepWith, step, Geometry.evaluateWith_embedded]

/-- The immutable geometry and selected column template for a native offset. -/
def stepInitial {r : ℕ} (L : Layout) (o k w : ℕ) (c : Column r) (mem : ℕ → ℕ) : Data 267 :=
  initial k w c (Geometry.selectInput L o r k w mem)

/-- A column's row template includes the physical program tape arguments. -/
def stepInitialWith {r : ℕ} (dispatch : Fetch.Backend) (L : Layout) (o k w : ℕ)
    (c : Column r) (mem : ℕ → ℕ) : Data 267 :=
  initial k w c (Geometry.selectInputWith dispatch L o r k w mem)

/-- Embedded dispatch gives the original step template. -/
theorem stepInitialWith_embedded {q r : ℕ} (p : List (Jobs.Instruction .exact q))
    (L : Layout) (o k w : ℕ) (c : Column r) (mem : ℕ → ℕ) :
    stepInitialWith (Fetch.Backend.embedded p) L o k w c mem = stepInitial L o k w c mem := by
  simp only [stepInitialWith, stepInitial, Geometry.selectInputWith_embedded]

/-- Changing the physical offset only changes the native offset register. -/
theorem stepInitial_set_offset_with {r : ℕ} (dispatch : Fetch.Backend) (L : Layout)
    (old o k w : ℕ) (c : Column r) (mem : ℕ → ℕ) :
    (stepInitialWith dispatch L old k w c mem).set 0 o =
      stepInitialWith dispatch L o k w c mem := by
  change (stepInitialWith dispatch L old k w c mem).set
    (Fin.castAdd 40 (Fin.castAdd 30 (Fin.castAdd 2 (0 : Fin 195)))) o = _
  simp only [stepInitialWith, initial, geometry, BucketLaunch.pair_set_left,
    Geometry.selectInput_set_offset_with, Geometry.selectInput_mem_with]

theorem stepInitial_set_offset {r : ℕ} (L : Layout) (old o k w : ℕ) (c : Column r)
    (mem : ℕ → ℕ) : (stepInitial L old k w c mem).set 0 o = stepInitial L o k w c mem := by
  simpa only [stepInitialWith_embedded] using stepInitial_set_offset_with
    (Fetch.Backend.embedded ([] : List (Jobs.Instruction .exact 0))) L old o k w c mem

/-- The column number, relative word end, and both copies of the selected register index. -/
@[expose] def columnRegister : Fin 4 → Fin 267 := ![195, 196, 198, 219]

/-- The next column retains the geometry and changes only the four live column arguments. -/
theorem stepInitial_set_column_with {r : ℕ} (dispatch : Fetch.Backend) (L : Layout)
    (o k w : ℕ) (c d : Column r) (mem : ℕ → ℕ) :
    ((((stepInitialWith dispatch L o k w c mem).set (columnRegister 0) d.index).set
      (columnRegister 1) ((d.index + 1) * k)).set (columnRegister 2)
      (ColumnInput.FromRow.registerIndex d)).set (columnRegister 3)
      (ColumnInput.FromRow.registerIndex d) = stepInitialWith dispatch L o k w d mem := by
  let g := Geometry.selectInputWith dispatch L o r k w mem
  have hPair : (((⟨![c.index, (c.index + 1) * k], g.mem⟩ : Data 2).set 0 d.index).set 1
      ((d.index + 1) * k)) = ⟨![d.index, (d.index + 1) * k], g.mem⟩ := by
    apply Data.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  change ((((initial k w c g).set (Fin.castAdd 40 (Fin.castAdd 30 (Fin.natAdd 195 (0 : Fin 2))))
      d.index).set (Fin.castAdd 40 (Fin.castAdd 30 (Fin.natAdd 195 (1 : Fin 2))))
      ((d.index + 1) * k)).set (Fin.castAdd 40 (Fin.natAdd 197 (1 : Fin 30)))
      (ColumnInput.FromRow.registerIndex d)).set (Fin.castAdd 40 (Fin.natAdd 197 (22 : Fin 30)))
      (ColumnInput.FromRow.registerIndex d) = initial k w d g
  simp only [initial, geometry, colTemplate, BucketLaunch.pair_set_left,
    BucketLaunch.pair_set_right, hPair, ColumnInput.FromRow.initial_set_selector]

theorem stepInitial_set_column {r : ℕ} (L : Layout) (o k w : ℕ) (c d : Column r)
    (mem : ℕ → ℕ) :
    ((((stepInitial L o k w c mem).set (columnRegister 0) d.index).set
      (columnRegister 1) ((d.index + 1) * k)).set (columnRegister 2)
      (ColumnInput.FromRow.registerIndex d)).set (columnRegister 3)
      (ColumnInput.FromRow.registerIndex d) = stepInitial L o k w d mem := by
  simpa only [stepInitialWith_embedded] using stepInitial_set_column_with
    (Fetch.Backend.embedded ([] : List (Jobs.Instruction .exact 0))) L o k w c d mem

/-- Initializing the native column step preserves its physical memory. -/
@[simp] theorem stepInitial_mem_with {r : ℕ} (dispatch : Fetch.Backend) (L : Layout)
    (o k w : ℕ) (c : Column r) (mem : ℕ → ℕ) :
    (stepInitialWith dispatch L o k w c mem).mem = mem := by
  change (Geometry.selectInputWith dispatch L o r k w mem).mem = mem
  exact Geometry.selectInput_mem_with dispatch L o r k w mem

@[simp] theorem stepInitial_mem {r : ℕ} (L : Layout) (o k w : ℕ) (c : Column r) (mem : ℕ → ℕ) :
    (stepInitial L o k w c mem).mem = mem := by
  simpa only [stepInitialWith_embedded] using stepInitial_mem_with
    (Fetch.Backend.embedded ([] : List (Jobs.Instruction .exact 0))) L o k w c mem

/-- The physical offset selects its own addresses and instruction. At active offsets the result
is exactly the Boolean successor comparison for the selected column. -/
theorem step_exec_with {h low r k w base m : ℕ} (dispatch : Fetch.Backend)
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (c : Column r) (v : Position h) (o : Offset low)
    (fixedAt pre ticks : ℕ) (start : Row r k) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let before := predecessorTick v pre start out inc o
    let now := terminalTick v out o
    let row := rowPart before
    let z := clockSignals control alu w p (readRow row) (slotPart now)
    Fits m (L.origin + o.val) → Fits m (r + 2) → Fits m (L.previous o.val + (r + 2) * k) →
    Fits m (L.current o.val + tickWidth r k w) → k ≤ m → w + 1 ≤ m →
    Fits m (Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
    (∀ b i, mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (∀ b i, mem (P.incBase b + SlotDirection.ordinal i) = (inc b i).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (packedRow start j).toNat) →
    dispatch.Sound m p mem →
    ∃ y, ExecWithin m (stepWith dispatch.program) (stepInitialWith dispatch L o.val k w c mem) y
        (110 * k + 3 * dispatch.ticks + 11 * (w + 1) + 260) ∧ y.mem = mem ∧
      y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        ((L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop) →
          (cmp.circuitry r k).eval interpretation
            (encode k (RowAdjacency.input z.action z.current z.arithmetic z.fault c
              (rowPart now c).val)) 0 = true)) := by
  intro L P before now row z hAbs hR hPrev hRow hk hw hBudget hK h13 ho hi hf sound
  let f := Action.boundedFields w (fields p[(row .value).val]?)
  let g := Geometry.selectInputWith dispatch L o.val r k w mem
  have hSlot : Fits m (L.current o.val + (r + 2) * k + (w + 1)) := hRow.of_le (by
    rw [tickWidth]
    omega)
  obtain ⟨b, hb, hbm, hbb, hbOk, hbReady⟩ := Geometry.evaluate_exec_with (base := base)
    dispatch control alu p v o fixedAt pre ticks start mem out inc hAbs hR hPrev hSlot hk hw hBudget
      sound ho hi hf
  have runA : ExecWithin m ((Geometry.evaluateWith dispatch.program).rename geometryBank)
      (stepInitialWith dispatch L o.val k w c mem) (initial k w c b)
      (88 * k + 3 * dispatch.ticks + 11 * (w + 1) + 180) := by
    have hView : ExecWithin m (Geometry.evaluateWith dispatch.program)
        ((initial k w c g).comap geometryBank) b
        (88 * k + 3 * dispatch.ticks + 11 * (w + 1) + 180) := by
      rw [geometry_view]
      exact hb
    rw [stepInitialWith, ← geometry_replace k w c g b (hbm.trans (by rfl : g.mem = mem).symm)]
    exact hView.rename geometryBank_injective
  let mid := initial k w c b
  have hActive : mid.regs (geometryBank Geometry.active) = b.regs Geometry.active := by
    change ((initial k w c b).comap geometryBank).regs Geometry.active = _
    rw [geometry_view]
  have hZero : mid.regs guard = 0 := rfl
  by_cases hc : b.regs Geometry.active = 1
  · obtain ⟨hPacket, hFault, hCurrent, hArithmetic, hState, hPC, hDest, hPrev', hCur'⟩ := hbReady hc
    have hGuard : ¬ (Cond.eq (geometryBank Geometry.active) guard).Holds mid := by
      change ¬ mid.regs (geometryBank Geometry.active) = mid.regs guard
      rw [hActive, hZero, hc]
      exact Nat.one_ne_zero
    have span : Fits m (2 ^ w) := hBudget.of_le (by unfold Arithmetic.budget; omega)
    have hj : c.index + 1 ≤ r + 2 := by
      cases c with
      | status | value => simp only [Column.index]; omega
      | reg j =>
        simp only [Column.index]
        have := j.isLt
        omega
    have hbnd := Nat.mul_le_mul_right k hj
    rw [Nat.add_mul, Nat.one_mul] at hbnd
    have hClaim : Fits m (L.current o.val + c.index * k + k) := hRow.of_le (by
      rw [tickWidth]
      omega)
    have outImage (b' i) : b.mem (P.outBase b' + SlotDirection.ordinal i) = (out b' i).toNat := by
      rw [hbm]
      exact ho b' i
    have incImage (b' i) : b.mem (P.incBase b' + SlotDirection.ordinal i) = (inc b' i).toNat := by
      rw [hbm]
      exact hi b' i
    have fixedImage (i : Fin ((r + 2) * k)) :
        b.mem (fixedAt + i.val) = (packedRow start i).toNat := by
      rw [hbm]
      exact hf i
    obtain ⟨y, hy, hym, _, hyb, hyv⟩ := physical_exec (base := base) cmp z c v o
      fixedAt pre ticks f.first start b out inc hR hPrev hk hK span h13 hClaim outImage incImage
        fixedImage hPrev' hCur' hState hPC hDest hPacket hFault hCurrent hArithmetic
    refine ⟨y, (runA.seq (ExecWithin.branch_neg hGuard hy)).mono (by omega), hym.trans hbm,
      hyb, hyv.trans ⟨fun he _ => he, fun he => he (hbOk.mp hc)⟩⟩
  · have hOff : b.regs Geometry.active = 0 := by omega
    have hGuard : (Cond.eq (geometryBank Geometry.active) guard).Holds mid := by
      change mid.regs (geometryBank Geometry.active) = mid.regs guard
      rw [hActive, hZero, hOff]
    let y := mid.set verdict 1
    have runB : ExecWithin m (.op (B := .exact) (.const verdict 1)) mid y 1 :=
      ExecWithin.const (h13.of_le (by decide : 1 ≤ 13))
    have hy : y.regs verdict = 1 := Data.set_regs_self _ _ _
    refine ⟨y, (runA.seq (ExecWithin.branch_pos hGuard runB)).mono (by omega), hbm, hy.le, ?_⟩
    exact ⟨fun _ h => (hc (hbOk.mpr h)).elim, fun _ => hy⟩
/-- The physical offset selects its own addresses and instruction. At active offsets the result
is exactly the Boolean successor comparison for the selected column. -/
theorem step_exec {h low r k w base m : ℕ} (cmp : RowAdjacency.Family)
    (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (c : Column r) (v : Position h) (o : Offset low)
    (fixedAt pre ticks : ℕ) (start : Row r k) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let before := predecessorTick v pre start out inc o
    let now := terminalTick v out o
    let row := rowPart before
    let z := clockSignals control alu w p (readRow row) (slotPart now)
    Fits m (L.origin + o.val) → Fits m (r + 2) → Fits m (L.previous o.val + (r + 2) * k) →
    Fits m (L.current o.val + tickWidth r k w) → k ≤ m → w + 1 ≤ m →
    Fits m (Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
    (∀ b i, mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (∀ b i, mem (P.incBase b + SlotDirection.ordinal i) = (inc b i).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (packedRow start j).toNat) →
    (∀ ins ∈ p, Fetch.FitsFields m (fields (some ins))) →
    ∃ y, ExecWithin m (step p) (stepInitial L o.val k w c mem) y
        (110 * k + 9 * p.length + 11 * (w + 1) + 272) ∧ y.mem = mem ∧
      y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        ((L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop) →
          (cmp.circuitry r k).eval interpretation
            (encode k (RowAdjacency.input z.action z.current z.arithmetic z.fault c
              (rowPart now c).val)) 0 = true)) := by
  intro L P before now row z hAbs hR hPrev hRow hk hw hBudget hK h13 ho hi hf hFits
  obtain ⟨y, hr, hm, hb, hv⟩ := step_exec_with (base := base) (Fetch.Backend.embedded p)
    cmp control alu p c v o fixedAt pre ticks start mem out inc
      hAbs hR hPrev hRow hk hw hBudget hK h13 ho hi hf
        (Fetch.Backend.embedded_sound p mem hFits)
  rw [stepWith_embedded, stepInitialWith_embedded] at hr
  refine ⟨y, hr.mono ?_, hm, hb, hv⟩
  simp only [Fetch.Backend.embedded]
  omega


end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.ColumnReplay
