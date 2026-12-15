/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalEventCaller
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.RegisterCopy
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native chronological offset sweep

The same scratch bank is reset from a fixed template before each physical
offset. A native loop supplies the offset and computes the conjunction of
the resulting chronological checks, with a frame for the original memory.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.OffsetSweep

private abbrev control {r : ℕ} : Fin 4 → Fin (4 + r + r) := Fin.castAdd r ∘ Fin.castAdd r
private abbrev saved {r : ℕ} : Fin r → Fin (4 + r + r) := Fin.castAdd r ∘ Fin.natAdd 4
private abbrev work {r : ℕ} : Fin r → Fin (4 + r + r) := Fin.natAdd (4 + r)
private abbrev index {r : ℕ} : Fin (4 + r + r) := control 0
private abbrev limit {r : ℕ} : Fin (4 + r + r) := control 1
private abbrev one {r : ℕ} : Fin (4 + r + r) := control 2

/-- Conjunction over the offsets checked by the loop so far. -/
abbrev verdict (r : ℕ) : Fin (4 + r + r) := Fin.castAdd r (Fin.castAdd r (3 : Fin 4))

private def reset (r : ℕ) : Code .exact (4 + r + r) := copyBank saved work (verdict r)

private def move {r : ℕ} (offset : Fin r) : Code .exact (4 + r + r) :=
  .op (.copy (work offset) index)

private def tally {r : ℕ} (result : Fin r) : Code .exact (4 + r + r) :=
  .op (.exactBin .mul (verdict r) (verdict r) (work result))

private def bump (r : ℕ) : Code .exact (4 + r + r) :=
  .op (.exactBin .add index index one)

private def body {r : ℕ} (step : Code .exact r) (offset result : Fin r) :
    Code .exact (4 + r + r) :=
  .seq (reset r) <| .seq (move offset) <| .seq (step.rename work) <|
    .seq (tally result) (bump r)

/-- One fixed counting loop, with fresh scratch at every physical offset. -/
def code {r : ℕ} (step : Code .exact r) (offset result : Fin r) :
    Code .exact (4 + r + r) :=
  .loop (.lt index limit) (body step offset result)

/-- The clean template is stored once. Each iteration can begin with arbitrary scratch. -/
def initial {r : ℕ} (count : ℕ) (template scratch : Data r) : Data (4 + r + r) :=
  BucketLaunch.pair
    (BucketLaunch.pair (⟨![0, count, 1, 1], template.mem⟩ : Data 4) template) scratch

private theorem saved_sep {r : ℕ} (i j : Fin r) : saved i ≠ work j :=
  Fin.castAdd_ne_natAdd (Fin.natAdd 4 i) j

private theorem control_sep {r : ℕ} (i : Fin 4) (j : Fin r) : control i ≠ work j :=
  Fin.castAdd_ne_natAdd (Fin.castAdd r i) j

private structure Prefix {r : ℕ} (accept : ℕ → Prop) (N : ℕ) (template : Data r)
    (i : ℕ) (x : Data (4 + r + r)) : Prop where
  mem : x.mem = template.mem
  savedEq : ∀ j, x.regs (saved j) = template.regs j
  stop : x.regs limit = N
  unit : x.regs one = 1
  bit : x.regs (verdict r) ≤ 1
  correct : x.regs (verdict r) = 1 ↔ ∀ j < i, accept j

private theorem prefix_body {m r N T : ℕ} (step : Code .exact r)
    (offset result : Fin r) (accept : ℕ → Prop) (template : Data r)
    (hN : Fits m N) (hOne : Fits m 1)
    (hStep : ∀ i < N, ∃ b, ExecWithin m step (template.set offset i) b T ∧
      b.mem = template.mem ∧ b.regs result ≤ 1 ∧ (b.regs result = 1 ↔ accept i))
    (x : Data (4 + r + r)) (ready : Prefix accept N template (x.regs index) x)
    (hi : x.regs index < N) :
    ∃ y, ExecWithin m (body step offset result) x y (T + r + 4) ∧
      Prefix accept N template (x.regs index + 1) y ∧ y.regs index = x.regs index + 1 := by
  let i := x.regs index
  have inj : (work : Fin r → Fin (4 + r + r)).Injective := Fin.natAdd_injective _ _
  obtain ⟨a, ha, ham, haWork, haFrame⟩ :=
    copyBank_exec (B := .exact) saved work (verdict r) inj saved_sep m x
  have haControl (j : Fin 4) : a.regs (control j) = x.regs (control j) :=
    haFrame _ (fun k => (control_sep j k).symm)
  let b := a.set (work offset) (a.regs index)
  have hb : ExecWithin m (move offset) a b 1 := ExecWithin.copy
  have haView : a.comap work = template :=
    Data.ext (funext fun j => (haWork j).trans (ready.savedEq j)) (ham.trans ready.mem)
  have hbView : b.comap work = template.set offset i := by
    dsimp only [b]
    rw [Data.comap_set inj, haView, haControl 0]
  obtain ⟨d, hd, hdm, hBit, hAccept⟩ := hStep i hi
  let c := d.extend work b
  have runD : ExecWithin m (step.rename work) b c T := (hbView.symm ▸ hd).rename inj
  have cFrame (j : Fin (4 + r + r)) (hj : ∀ k, work k ≠ j) : c.regs j = x.regs j := by
    rw [Data.extend_regs_of_forall_ne d b _ hj]
    simp only [b, Data.set_regs, Function.update_of_ne (hj offset).symm, haFrame _ hj]
  have cControl (j : Fin 4) : c.regs (control j) = x.regs (control j) :=
    cFrame _ (fun k => (control_sep j k).symm)
  have cResult : c.regs (work result) = d.regs result :=
    Data.extend_regs_of_eq inj d b _ _ rfl
  let product := x.regs (verdict r) * d.regs result
  have hProduct : product ≤ 1 := Nat.mul_le_mul ready.bit hBit
  have hProdFit := hOne.of_le hProduct
  let e := c.set (verdict r) product
  let y := e.set index (i + 1)
  have eRun : ExecWithin m (tally result) c e 1 := by
    have hVerdict : c.regs (verdict r) = x.regs (verdict r) := cControl 3
    wram_exec [tally, hVerdict, cResult, hProdFit]
  have hEIndex : e.regs index = i := by
    have hn : (index : Fin (4 + r + r)) ≠ verdict r :=
      Fin.ne_of_val_ne (by decide : 0 ≠ 3)
    simp only [e, Data.set_regs, Function.update_of_ne hn, i, cControl 0]
  have hEOne : e.regs one = 1 := by
    have hn : (one : Fin (4 + r + r)) ≠ verdict r :=
      Fin.ne_of_val_ne (by decide : 2 ≠ 3)
    simp only [e, Data.set_regs, Function.update_of_ne hn, cControl 2, ready.unit]
  have yRun : ExecWithin m (bump r) e y 1 := by
    have hFit := hN.of_le (Nat.succ_le_of_lt hi)
    wram_exec [bump, hEIndex, hEOne, hFit]
  have hY (j : Fin (4 + r + r)) (hv : j ≠ verdict r) (hc : j ≠ index)
      (hj : ∀ k, work k ≠ j) : y.regs j = x.regs j := by
    simp only [y, e, Data.set_regs, Function.update_of_ne hc, Function.update_of_ne hv, cFrame j hj]
  have hyCtrl (j : Fin 4) (h₁ : j.val ≠ 3) (h₀ : j.val ≠ 0) :
      y.regs (control j) = x.regs (control j) :=
    hY _ (fun h => h₁ (congrArg Fin.val h)) (fun h => h₀ (congrArg Fin.val h))
      (fun k => (control_sep j k).symm)
  have hySave (j : Fin r) : y.regs (saved j) = template.regs j := by
    have different (i : Fin 4) : saved j ≠ control i :=
      (Fin.castAdd_injective (4 + r) r).ne (Fin.castAdd_ne_natAdd i j).symm
    rw [hY _ (different 3) (different 0) (fun k => (saved_sep j k).symm), ready.savedEq]
  have hyVerdict : y.regs (verdict r) = product := by
    have hn : verdict r ≠ (index : Fin (4 + r + r)) :=
      Fin.ne_of_val_ne (by decide : 3 ≠ 0)
    simp only [y, e, Data.set_regs, Function.update_of_ne hn, Function.update_self]
  refine ⟨y, (ha.seq (hb.seq (runD.seq (eRun.seq yRun)))).mono (by omega), ?_,
    Data.set_regs_self _ _ _⟩
  refine ⟨hdm, hySave, (hyCtrl 1 (by decide) (by decide)).trans ready.stop,
    (hyCtrl 2 (by decide) (by decide)).trans ready.unit, hyVerdict ▸ hProduct, ?_⟩
  have hLeft : x.regs (verdict r) = 0 ∨ x.regs (verdict r) = 1 := by
    have := ready.bit
    omega
  have hRight : d.regs result = 0 ∨ d.regs result = 1 := by omega
  have hMul : product = 1 ↔ x.regs (verdict r) = 1 ∧ d.regs result = 1 := by
    rcases hLeft with h | h <;> rcases hRight with g | g <;> simp [product, h, g]
  rw [hyVerdict, hMul, ready.correct, hAccept]
  constructor
  · rintro ⟨before, here⟩ j hj
    by_cases h : j = i
    · exact h.symm ▸ here
    · exact before j (by omega)
  · exact fun h => ⟨fun j hj => h j (by omega), h i (Nat.lt_succ_self _)⟩

/-- The counting loop returns a single exact conjunction over the physical offsets. -/
theorem exec {m r N T : ℕ} (step : Code .exact r) (offset result : Fin r)
    (accept : ℕ → Prop) (template scratch : Data r) (hN : Fits m N) (hOne : Fits m 1)
    (hStep : ∀ i < N, ∃ b, ExecWithin m step (template.set offset i) b T ∧
      b.mem = template.mem ∧ b.regs result ≤ 1 ∧ (b.regs result = 1 ↔ accept i)) :
    ∃ y, ExecWithin m (code step offset result) (initial N template scratch) y
        (N * (T + r + 6) + 2) ∧ y.mem = template.mem ∧ y.regs (verdict r) ≤ 1 ∧
      (y.regs (verdict r) = 1 ↔ ∀ i < N, accept i) := by
  let x := initial N template scratch
  have hControl (j : Fin 4) : x.regs (control j) = ![0, N, 1, 1] j := by
    simp only [x, initial, BucketLaunch.pair, Function.comp_apply, Fin.addCases_left]
  have hIndex : x.regs index = 0 := hControl 0
  have hLimit : x.regs limit = N := hControl 1
  have hUnit : x.regs one = 1 := hControl 2
  have hVerdict : x.regs (verdict r) = 1 := hControl 3
  have hSaved (j : Fin r) : x.regs (saved j) = template.regs j := by
    simp only [x, initial, BucketLaunch.pair, Function.comp_apply, Fin.addCases_left,
      Fin.addCases_right]
  have hStart : Prefix accept N template (x.regs index) x :=
    ⟨rfl, hSaved, hLimit, hUnit, hVerdict.le,
      ⟨fun _ j hj => (Nat.not_lt_zero j (hIndex ▸ hj)).elim, fun _ => hVerdict⟩⟩
  obtain ⟨y, hy, hP, _⟩ := ExecWithin.loop_count (T := T + r + 4)
    (Prefix accept N template) (fun _ h => h.stop) (prefix_body step offset result accept
      template hN hOne hStep) (by rw [hIndex]; omega) hStart
  exact ⟨y, by simpa only [code, x, hIndex, Nat.sub_zero, Nat.add_assoc] using hy,
    hP.mem, hP.bit, hP.correct⟩

open Layers Clock

/-- The chronological event sweep uses a fixed register bank for all dynamic offsets. -/
def eventCode {r : ℕ} (p : List (Jobs.Instruction .exact r)) : Code .exact (4 + 238 + 238) :=
  code (EventReplay.Caller.step p) (0 : Fin 238) (EventReplay.Caller.verdict 196)

/-- Start a physical event sweep over every terminal offset in the bucket. -/
def eventInitial (L : Layout) (low r k w : ℕ) (mem : ℕ → ℕ) (scratch : Data 238) :
    Data (4 + 238 + 238) :=
  initial (2 ^ low) (EventReplay.Caller.stepInitial L 0 r k w mem) scratch

/-- Run the complete event sweep using the selected executable instruction fetch. -/
def eventCodeWith (lookup : Code .exact 7) : Code .exact (4 + 238 + 238) :=
  code (EventReplay.Caller.stepWith lookup) (0 : Fin 238) (EventReplay.Caller.verdict 196)

/-- Initialize the reset template with the runtime instruction tape arguments. -/
def eventInitialWith (dispatch : Fetch.Backend) (L : Layout) (low r k w : ℕ)
    (mem : ℕ → ℕ) (scratch : Data 238) : Data (4 + 238 + 238) :=
  initial (2 ^ low) (EventReplay.Caller.stepInitialWith dispatch L 0 r k w mem) scratch

/-- Embedded dispatch gives the original sweep code. -/
theorem eventCodeWith_embedded {r : ℕ} (p : List (Jobs.Instruction .exact r)) :
    eventCodeWith (Fetch.Backend.embedded p).program = eventCode p := by
  simp only [eventCodeWith, eventCode, EventReplay.Caller.stepWith_embedded]

/-- Embedded dispatch gives the original sweep's register template. -/
theorem eventInitialWith_embedded {q : ℕ} (p : List (Jobs.Instruction .exact q))
    (L : Layout) (low r k w : ℕ) (mem : ℕ → ℕ) (scratch : Data 238) :
    eventInitialWith (Fetch.Backend.embedded p) L low r k w mem scratch =
      eventInitial L low r k w mem scratch := by
  simp only [eventInitialWith, eventInitial, EventReplay.Caller.stepInitialWith_embedded]

/-- Check the event clause at every active offset, using one resettable scratch bank and a
fixed native loop. All packet and fixed-image cells retain their input values. -/
theorem event_exec_with {h low r k w base m : ℕ} (dispatch : Fetch.Backend)
    (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (v : Position h) (fixedAt pre ticks : ℕ)
    (start : RowAdjacency.Row r k) (mem : ℕ → ℕ) (scratch : Data 238)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let perOffset := 88 * k + 3 * dispatch.ticks + 11 * (w + 1) + 16 * EventOutput.probeWidth w
    Fits m (2 ^ low) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
    Fits m (Arithmetic.budget w) → Fits m 13 →
    (∀ o : Offset low, Fits m (L.origin + o.val) ∧ Fits m (L.previous o.val + (r + 2) * k) ∧
      Fits m (L.current o.val + tickWidth r k w)) →
    (∀ b a, mem (P.outBase b + SlotDirection.ordinal a) = (out b a).toNat) →
    (∀ b a, mem (P.incBase b + SlotDirection.ordinal a) = (inc b a).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat) →
    dispatch.Sound m p mem →
    ∃ y, ExecWithin m (eventCodeWith dispatch.program)
        (eventInitialWith dispatch L low r k w mem scratch) y
        (2 ^ low * (perOffset + 503) + 2) ∧
      y.mem = mem ∧ y.regs (verdict 238) ≤ 1 ∧ (y.regs (verdict 238) = 1 ↔ ∀ o : Offset low,
        let before := predecessorTick v pre start out inc o
        let now := terminalTick v out o
        let row := rowPart before
        let z := RowAdjacency.clockSignals control alu w p (RowAdjacency.readRow row) (slotPart now)
        L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop →
          List.ofFn (eventPart now) = EventOutput.format w (row .status).val z.action) := by
  intro L P perOffset hN hR hk hw hBudget h13 hRoom ho hi hf sound
  let valid (o : Offset low) : Prop :=
    let before := predecessorTick v pre start out inc o
    let now := terminalTick v out o
    let row := rowPart before
    let z := RowAdjacency.clockSignals control alu w p (RowAdjacency.readRow row) (slotPart now)
    L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop →
      List.ofFn (eventPart now) = EventOutput.format w (row .status).val z.action
  let accept (i : ℕ) : Prop := ∀ hi : i < 2 ^ low, valid ⟨i, hi⟩
  let template := EventReplay.Caller.stepInitialWith dispatch L 0 r k w mem
  let time := perOffset + 259
  have hMem : template.mem = mem := EventReplay.Caller.stepInitial_mem_with dispatch L 0 r k w mem
  have hStep (i : ℕ) (hi' : i < 2 ^ low) : ∃ b,
      ExecWithin m (EventReplay.Caller.stepWith dispatch.program) (template.set 0 i) b time ∧
      b.mem = template.mem ∧ b.regs (EventReplay.Caller.verdict 196) ≤ 1 ∧
      (b.regs (EventReplay.Caller.verdict 196) = 1 ↔ accept i) := by
    let o : Offset low := ⟨i, hi'⟩
    obtain ⟨hAbs, hPrev, hRow⟩ := hRoom o
    obtain ⟨b, hb, hbm, hbb, hbv⟩ := EventReplay.Caller.step_exec_with (base := base)
      dispatch control alu p v o fixedAt pre ticks start mem out inc hAbs hR hPrev hRow hk hw
        hBudget h13 ho hi hf sound
    refine ⟨b, ?_, ?_, hbb, hbv.trans ?_⟩
    · dsimp only [template]
      rw [EventReplay.Caller.stepInitial_set_offset_with]
      exact hb
    · exact hbm.trans hMem.symm
    · change valid o ↔ accept i
      exact ⟨fun h _ => h, fun h => h hi'⟩
  obtain ⟨y, hy, hm, hbit, hv⟩ := exec (EventReplay.Caller.stepWith dispatch.program) (0 : Fin 238)
    (EventReplay.Caller.verdict 196) accept template scratch hN (h13.of_le (by decide : 1 ≤ 13))
      hStep
  refine ⟨y, ?_, hm.trans hMem, hbit, hv.trans ?_⟩
  · have hTime : time + 238 + 6 = perOffset + 503 := by dsimp only [time]
    simpa only [eventCodeWith, eventInitialWith, hTime] using hy
  · change (∀ i < 2 ^ low, accept i) ↔ ∀ o, valid o
    exact ⟨fun h o => h o.val o.isLt o.isLt, fun h i _ hi' => h ⟨i, hi'⟩⟩
/-- Check the event clause at every active offset, using one resettable scratch bank and a
fixed native loop. All packet and fixed-image cells retain their input values. -/
theorem event_exec {h low r k w base m : ℕ}
    (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (v : Position h) (fixedAt pre ticks : ℕ)
    (start : RowAdjacency.Row r k) (mem : ℕ → ℕ) (scratch : Data 238)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let perOffset := 88 * k + 9 * p.length + 11 * (w + 1) + 16 * EventOutput.probeWidth w
    Fits m (2 ^ low) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
    Fits m (Arithmetic.budget w) → Fits m 13 →
    (∀ o : Offset low, Fits m (L.origin + o.val) ∧ Fits m (L.previous o.val + (r + 2) * k) ∧
      Fits m (L.current o.val + tickWidth r k w)) →
    (∀ b a, mem (P.outBase b + SlotDirection.ordinal a) = (out b a).toNat) →
    (∀ b a, mem (P.incBase b + SlotDirection.ordinal a) = (inc b a).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat) →
    (∀ ins ∈ p, Fetch.FitsFields m (fields (some ins))) →
    ∃ y, ExecWithin m (eventCode p) (eventInitial L low r k w mem scratch) y
        (2 ^ low * (perOffset + 515) + 2) ∧
      y.mem = mem ∧ y.regs (verdict 238) ≤ 1 ∧ (y.regs (verdict 238) = 1 ↔ ∀ o : Offset low,
        let before := predecessorTick v pre start out inc o
        let now := terminalTick v out o
        let row := rowPart before
        let z := RowAdjacency.clockSignals control alu w p (RowAdjacency.readRow row) (slotPart now)
        L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop →
          List.ofFn (eventPart now) = EventOutput.format w (row .status).val z.action) := by
  intro L P perOffset hN hR hk hw hBudget h13 hRoom ho hi hf hFits
  obtain ⟨y, hr, hm, hb, hv⟩ := event_exec_with (base := base) (Fetch.Backend.embedded p)
    control alu p v fixedAt pre ticks start mem scratch out inc
      hN hR hk hw hBudget h13 hRoom ho hi hf
        (Fetch.Backend.embedded_sound p mem hFits)
  rw [eventCodeWith_embedded, eventInitialWith_embedded] at hr
  have hTime : 88 * k + 3 * (3 * p.length + 4) + 11 * (w + 1) +
      16 * EventOutput.probeWidth w + 503 = perOffset + 515 := by
    dsimp only [perOffset]
    omega
  simp only [Fetch.Backend.embedded, hTime] at hr
  exact ⟨y, hr, hm, hb, hv⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.OffsetSweep
