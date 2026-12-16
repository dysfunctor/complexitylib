/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalPrepare
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronological
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.RegisterCopy
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# Dynamic placement of chronological reader addresses

The private verifier turns the current and predecessor address registers into
the nine live pointer arguments of the read-and-evaluate code. It uses a fixed
number of instructions and leaves the packet memory unchanged.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketLaunch

/-- Updating a register in the left bank updates its paired register. -/
theorem pair_set_left {r s : ℕ} (a : Data r) (b : Data s) (j : Fin r) (value : ℕ) :
    (pair a b).set (Fin.castAdd s j) value = pair (a.set j value) b := by
  apply Data.ext
  · funext i
    refine Fin.addCases (m := r) (n := s) (fun k => ?_) (fun k => ?_) i
    · by_cases e : k = j
      · subst k
        simp only [Data.set_regs, pair, Function.update_self, Fin.addCases_left]
      · have en := (Fin.castAdd_injective r s).ne e
        simp only [Data.set_regs, Function.update_of_ne e, Function.update_of_ne en,
          pair, Fin.addCases_left]
    · have en : Fin.natAdd r k ≠ Fin.castAdd s j :=
        (Fin.castAdd_ne_natAdd j k).symm
      simp only [Data.set_regs, Function.update_of_ne en, pair, Fin.addCases_right]
  · rfl

/-- Updating a register in the right bank updates its paired register. -/
theorem pair_set_right {r s : ℕ} (a : Data r) (b : Data s) (j : Fin s) (value : ℕ) :
    (pair a b).set (Fin.natAdd r j) value = pair a (b.set j value) := by
  apply Data.ext
  · funext i
    refine Fin.addCases (m := r) (n := s) (fun k => ?_) (fun k => ?_) i
    · have en : Fin.castAdd s k ≠ Fin.natAdd r j :=
        Fin.castAdd_ne_natAdd k j
      simp only [Data.set_regs, Function.update_of_ne en, pair, Fin.addCases_left]
    · by_cases e : k = j
      · subst k
        simp only [Data.set_regs, pair, Function.update_self, Fin.addCases_right]
      · have en := (Fin.natAdd_injective s r).ne e
        simp only [Data.set_regs, Function.update_of_ne e, Function.update_of_ne en,
          pair, Fin.addCases_right]
  · rfl

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketLaunch

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Geometry

private abbrev control : Fin 18 → Fin 195 := Fin.castAdd 177
private abbrev work : Fin 177 → Fin 195 := Fin.natAdd 18
private abbrev cursor : Fin 13 → Fin 18 := Fin.castAdd 5
private abbrev kWord : Fin 18 := 13
private abbrev slotTail : Fin 18 := 14
private abbrev firstEnd : Fin 18 := 15
private abbrev secondEnd : Fin 18 := 16
private abbrev slotEnd : Fin 18 := 17

private abbrev prevReg : Fin 18 := cursor Chronological.previous
private abbrev curReg : Fin 18 := cursor Chronological.current
private abbrev inPrev := control prevReg
private abbrev inCur := control curReg
private abbrev inWidth := control kWord
private abbrev inTail := control slotTail
private abbrev firstPtr := control firstEnd
private abbrev secondPtr := control secondEnd
private abbrev slotPtr := control slotEnd

private def addresses : Code .exact 195 :=
  ram_exact[firstPtr ← inPrev + inWidth; secondPtr ← firstPtr + inWidth;
    slotPtr ← inCur + inTail]

private def source : Fin 9 → Fin 195 :=
  ![firstPtr, secondPtr, secondPtr, inPrev, secondPtr, inPrev, secondPtr, inPrev, slotPtr]

private def destination (i : Fin 9) : Fin 195 := work (Prepare.pointer i)

/-- Install the nine pointer registers starting from a clean zero-address template.
The active row selector supplies the current and previous addresses. -/
def code : Code .exact 195 :=
  .seq addresses (copyBank source destination slotPtr)

/-- Place the zero-address reader template beside the selected row geometry. -/
def initial (r k w : ℕ) (x : Data 18) : Data 195 :=
  BucketLaunch.pair x (Prepare.initial r k w 0 0 x.mem)

/-- Place the selected lookup's reader template beside the physical geometry. -/
def initialWith (dispatch : Fetch.Backend) (r k w : ℕ) (x : Data 18) : Data 195 :=
  BucketLaunch.pair x (Prepare.initialWith dispatch r k w 0 0 x.mem)

private theorem initialWith_embedded {q : ℕ} (p : List (Jobs.Instruction .exact q))
    (r k w : ℕ) (x : Data 18) :
    initialWith (Fetch.Backend.embedded p) r k w x = initial r k w x := by
  simp only [initialWith, initial, Prepare.initialWith_embedded]

/-- The two live addresses and two dimensions used by the placement code. -/
def Inputs (r k w prev cur : ℕ) (x : Data 18) : Prop :=
  x.regs prevReg = prev ∧ x.regs curReg = cur ∧
    x.regs kWord = k ∧ x.regs slotTail = (r + 2) * k + (w + 1)

/-- Install the actual addresses in thirteen ticks, including the arithmetic.
The outgoing view on the reader bank is exactly the physical initialized state. -/
theorem exec_with {m r k w prev cur : ℕ} (dispatch : Fetch.Backend) (x : Data 18)
    (H : Inputs r k w prev cur x)
    (hPrev : Fits m (prev + k + k)) (hSlot : Fits m (cur + ((r + 2) * k + (w + 1)))) :
    ∃ y, ExecWithin m code (initialWith dispatch r k w x) y 13 ∧ y.mem = x.mem ∧
      y.comap (Fin.natAdd 18) =
        Prepare.initialWith dispatch r k w prev (cur + (r + 2) * k) x.mem := by
  obtain ⟨hp, hc, hk, ht⟩ := H
  let a := initialWith dispatch r k w x
  let stop := cur + ((r + 2) * k + (w + 1))
  let b := ((a.set firstPtr (prev + k)).set secondPtr (prev + k + k)).set slotPtr stop
  have hp' : a.regs inPrev = prev := by
    simpa only [a, initialWith, BucketLaunch.pair, Fin.addCases_left] using hp
  have hc' : a.regs inCur = cur := by
    simpa only [a, initialWith, BucketLaunch.pair, Fin.addCases_left] using hc
  have hk' : a.regs inWidth = k := by
    simpa only [a, initialWith, BucketLaunch.pair, Fin.addCases_left] using hk
  have ht' : a.regs inTail = (r + 2) * k + (w + 1) := by
    simpa only [a, initialWith, BucketLaunch.pair, Fin.addCases_left] using ht
  have hFirst := hPrev.of_le (Nat.le_add_right (prev + k) k)
  have runA : ExecWithin m addresses a b 3 := by
    wram_exec [addresses, hp', hc', hk', ht', hFirst, hPrev, hSlot]
  have hWritten (i : Fin 9) :
      b.regs (source i) = Prepare.pointerValue k w prev (cur + (r + 2) * k) i := by
    fin_cases i <;>
      wram_simp [b, source, Prepare.pointerValue, stop, Nat.add_assoc] <;> first | exact hp' | rfl
  have inj : destination.Injective := by
    change ∀ (i j : Fin 9), destination i = destination j → i = j
    decide
  have sh : (work : Fin 177 → Fin 195).Injective := Fin.natAdd_injective _ _
  have hSrc (i : Fin 9) : (source i).val < 18 := by
    fin_cases i <;> decide
  have sep (i j : Fin 9) : source i ≠ destination j := by
    intro e
    have he := congrArg Fin.val e
    change (source i).val = 18 + (Prepare.pointer j).val at he
    have := hSrc i
    omega
  obtain ⟨y, hy, hym, hInstall, hOther⟩ :=
    copyBank_exec (B := .exact) source destination slotPtr inj sep m b
  refine ⟨y, runA.seq hy, hym, ?_⟩
  apply Data.ext
  · funext j
    by_cases h : ∃ i, Prepare.pointer i = j
    · obtain ⟨i, rfl⟩ := h
      change y.regs (destination i) = _
      rw [hInstall, hWritten, Prepare.pointer_regs_with]
    · have hn (i : Fin 9) : Prepare.pointer i ≠ j := fun he => h ⟨i, he⟩
      rw [Data.comap_regs, hOther _ (fun i e => hn i (sh e))]
      have hleft (reg : Fin 18) : work j ≠ control reg :=
        (Fin.castAdd_ne_natAdd reg j).symm
      rw [show b.regs (work j) = a.regs (work j) from by
        simp only [b, Data.set_regs, Function.update_of_ne (hleft firstEnd),
          Function.update_of_ne (hleft secondEnd), Function.update_of_ne (hleft slotEnd)]]
      simp only [a, initialWith, BucketLaunch.pair, Fin.addCases_right]
      exact Prepare.initial_frame_with dispatch r k w 0 prev 0 (cur + (r + 2) * k) x.mem j hn
  · exact hym.trans (Prepare.initial_mem_with dispatch r k w prev (cur + (r + 2) * k) x.mem).symm

/-- Install the actual addresses in thirteen ticks, including the arithmetic.
The outgoing view on the reader bank is exactly the physical initialized state. -/
theorem exec {m r k w prev cur : ℕ} (x : Data 18) (H : Inputs r k w prev cur x)
    (hPrev : Fits m (prev + k + k)) (hSlot : Fits m (cur + ((r + 2) * k + (w + 1)))) :
    ∃ y, ExecWithin m code (initial r k w x) y 13 ∧ y.mem = x.mem ∧
      y.comap (Fin.natAdd 18) = Prepare.initial r k w prev (cur + (r + 2) * k) x.mem :=
  by simpa only [initialWith_embedded, Prepare.initialWith_embedded] using
    exec_with (Fetch.Backend.embedded ([] : List (Jobs.Instruction .exact 0))) x H hPrev hSlot

private def arguments (r k w : ℕ) (mem : ℕ → ℕ) : Data 5 :=
  ⟨![k, (r + 2) * k + (w + 1), 0, 0, 0], mem⟩

/-- The physical selector's active flag, retained throughout placement. -/
abbrev active : Fin 195 := Fin.castAdd 177 (Fin.castAdd 5 Chronological.active)

/-- The selected physical predecessor address. -/
abbrev previousAddress : Fin 195 := 12

/-- The selected physical current row address. -/
abbrev currentAddress : Fin 195 := 11

private abbrev zero : Fin 195 := control firstEnd

private def skip : Code .exact 195 := .op (.copy active active)

/-- Select the row addresses, then fill the pointer bank if the offset is active. -/
def select : Code .exact 195 :=
  .seq ((Chronological.code.rename cursor).rename control) (.branch (.eq active zero) skip code)

/-- Fixed arguments and a zero-address reader bank, before computing the active row. -/
def selectInput (L : Layout) (o r k w : ℕ) (mem : ℕ → ℕ) : Data 195 :=
  initial r k w (BucketLaunch.pair (Chronological.initial L o mem) (arguments r k w mem))

/-- The physical selector seed includes the chosen instruction tape arguments. -/
def selectInputWith (dispatch : Fetch.Backend) (L : Layout) (o r k w : ℕ)
    (mem : ℕ → ℕ) : Data 195 :=
  initialWith dispatch r k w
    (BucketLaunch.pair (Chronological.initial L o mem) (arguments r k w mem))

/-- Embedded dispatch gives the original selected register image. -/
theorem selectInputWith_embedded {q : ℕ} (p : List (Jobs.Instruction .exact q)) (L : Layout)
    (o r k w : ℕ) (mem : ℕ → ℕ) :
    selectInputWith (Fetch.Backend.embedded p) L o r k w mem = selectInput L o r k w mem := by
  simp only [selectInputWith, selectInput, initialWith_embedded]

/-- The chosen fetch backend does not change the selector's memory. -/
@[simp] theorem selectInput_mem_with (dispatch : Fetch.Backend) (L : Layout) (o r k w : ℕ)
    (mem : ℕ → ℕ) : (selectInputWith dispatch L o r k w mem).mem = mem := by
  rw [selectInputWith, initialWith]
  rfl

/-- The native selector input contains the original physical memory. -/
@[simp] theorem selectInput_mem (L : Layout) (o r k w : ℕ) (mem : ℕ → ℕ) :
    (selectInput L o r k w mem).mem = mem := by
  rw [selectInput, initial]
  rfl

/-- Only the offset register changes when selecting the next physical row. -/
theorem selectInput_set_offset_with (dispatch : Fetch.Backend) (L : Layout) (old o r k w : ℕ)
    (mem : ℕ → ℕ) :
    (selectInputWith dispatch L old r k w mem).set 0 o =
      selectInputWith dispatch L o r k w mem := by
  have hc : (Chronological.initial L old mem).set 0 o = Chronological.initial L o mem := by
    apply Data.ext
    · funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [Data.set_regs_self]
        rfl
      · rw [Data.set_regs, Function.update_of_ne (Fin.succ_ne_zero j)]
        rfl
    · rfl
  change (selectInputWith dispatch L old r k w mem).set
    (Fin.castAdd 177 (Fin.castAdd 5 (0 : Fin 13))) o = _
  simp only [selectInputWith, initialWith, BucketLaunch.pair_set_left, hc]
  rfl

/-- Only the offset register changes when selecting the next physical row. -/
theorem selectInput_set_offset (L : Layout) (old o r k w : ℕ) (mem : ℕ → ℕ) :
    (selectInput L old r k w mem).set 0 o = selectInput L o r k w mem :=
  by simpa only [selectInputWith_embedded] using
    selectInput_set_offset_with (Fetch.Backend.embedded ([] : List (Jobs.Instruction .exact 0)))
      L old o r k w mem

private theorem preserves_active : code.Preserves active := by decide

/-- The selected native row addresses initialize the exact active datapath frame.
Inactive offsets issue no reader call. -/
theorem select_exec_with {m o r k w : ℕ} (dispatch : Fetch.Backend) (L : Layout) (mem : ℕ → ℕ)
    (hAbs : Fits m (L.origin + o)) (hCur : Fits m (L.current o)) (hOne : Fits m 1)
    (hPrev : Fits m (L.previous o + k + k))
    (hSlot : Fits m (L.current o + ((r + 2) * k + (w + 1)))) :
    ∃ y, ExecWithin m select (selectInputWith dispatch L o r k w mem) y 29 ∧ y.mem = mem ∧
      y.regs active ≤ 1 ∧ (y.regs active = 1 ↔ L.first ≤ L.origin + o ∧ L.origin + o < L.stop) ∧
      (y.regs active = 1 → y.comap (Fin.natAdd 18) =
          Prepare.initialWith dispatch r k w (L.previous o) (L.current o + (r + 2) * k) mem ∧
        y.regs previousAddress = L.previous o ∧ y.regs currentAddress = L.current o) := by
  obtain ⟨a, ha, ham, hab, hav, haa⟩ := Chronological.exec_from
    (Chronological.initial L o mem) (fun _ _ => rfl) hAbs hCur hOne
  let args := arguments r k w mem
  let x := BucketLaunch.pair (Chronological.initial L o mem) args
  let b := BucketLaunch.pair a args
  let mid := initialWith dispatch r k w b
  have runA : ExecWithin m ((Chronological.code.rename cursor).rename control)
      (selectInputWith dispatch L o r k w mem) mid 14 := by
    have h₀ := Prepare.run_left args ha
    have h₁ := Prepare.run_left (Prepare.initialWith dispatch r k w 0 0 mem) h₀
    have hxMem : x.mem = mem := rfl
    have hbMem : b.mem = mem := ham
    change ExecWithin m ((Chronological.code.rename cursor).rename control)
      (initialWith dispatch r k w x) (initialWith dispatch r k w b) 14
    simpa only [initialWith, hxMem, hbMem, x, b, args] using h₁
  have hbAct : mid.regs active = a.regs Chronological.active := by
    simp only [mid, initialWith, b, BucketLaunch.pair, Fin.addCases_left, active]
  have hbZero : mid.regs zero = 0 := rfl
  by_cases hActive : a.regs Chronological.active = 1
  · obtain ⟨hCur', hPrev'⟩ := haa hActive
    have hInputs : Inputs r k w (L.previous o) (L.current o) b := by
      exact ⟨by simpa only [b, prevReg, BucketLaunch.pair, Fin.addCases_left] using hPrev',
        by simpa only [b, curReg, BucketLaunch.pair, Fin.addCases_left] using hCur', rfl, rfl⟩
    obtain ⟨y, hy, hmm, hReady⟩ := exec_with dispatch b hInputs hPrev hSlot
    have hBranch : ¬ (Cond.eq active zero).Holds mid := by
      simp [Cond.Holds, hbAct, hbZero, hActive]
    have hz := hy.regs_eq preserves_active
    refine ⟨y, runA.seq (ExecWithin.branch_neg hBranch hy), hmm.trans ham, ?_, ?_, ?_⟩
    · rw [hz, hbAct]
      exact hab
    · rw [hz, hbAct, hav]
    · intro _
      refine ⟨?_, (hy.regs_eq (by decide : code.Preserves previousAddress)).trans hPrev',
        (hy.regs_eq (by decide : code.Preserves currentAddress)).trans hCur'⟩
      simpa only [show b.mem = mem from ham] using hReady
  · have hb : a.regs Chronological.active = 0 := by omega
    have hBranch : (Cond.eq active zero).Holds mid := by
      simp only [Cond.Holds, hbAct, hbZero, hb]
    have hSkip : ExecWithin m skip mid mid 1 := ExecWithin.copy_self
    refine ⟨mid, (runA.seq (ExecWithin.branch_pos hBranch hSkip)).mono (by decide), ham, ?_, ?_, ?_⟩
    · rw [hbAct]
      exact hab
    · rw [hbAct, hav]
    · rw [hbAct, hb]
      omega

/-- The selected native row addresses initialize the exact active datapath frame.
Inactive offsets issue no reader call. -/
theorem select_exec {m o r k w : ℕ} (L : Layout) (mem : ℕ → ℕ)
    (hAbs : Fits m (L.origin + o)) (hCur : Fits m (L.current o)) (hOne : Fits m 1)
    (hPrev : Fits m (L.previous o + k + k))
    (hSlot : Fits m (L.current o + ((r + 2) * k + (w + 1)))) :
    ∃ y, ExecWithin m select (selectInput L o r k w mem) y 29 ∧ y.mem = mem ∧
      y.regs active ≤ 1 ∧ (y.regs active = 1 ↔ L.first ≤ L.origin + o ∧ L.origin + o < L.stop) ∧
      (y.regs active = 1 → y.comap (Fin.natAdd 18) =
          Prepare.initial r k w (L.previous o) (L.current o + (r + 2) * k) mem ∧
        y.regs previousAddress = L.previous o ∧ y.regs currentAddress = L.current o) :=
  by simpa only [selectInputWith_embedded, Prepare.initialWith_embedded] using
    select_exec_with (Fetch.Backend.embedded ([] : List (Jobs.Instruction .exact 0))) L mem
      hAbs hCur hOne hPrev hSlot

private abbrev guardZero : Fin 195 := control (cursor (8 : Fin 13))

private theorem select_preserves_guard : select.Preserves guardZero := by decide

private theorem selectInput_guard_with (dispatch : Fetch.Backend) (L : Layout) (o r k w : ℕ)
    (mem : ℕ → ℕ) : (selectInputWith dispatch L o r k w mem).regs guardZero = 0 := rfl

/-- The live datapath occupies this view after the active branch runs. -/
abbrev datapath : Fin 51 → Fin 195 := Fin.natAdd 18 ∘ Fin.natAdd 126

/-- Select the predecessor row before running the requested instruction backend. -/
def evaluateWith (lookup : Code .exact 7) : Code .exact 195 :=
  .seq select (.branch (.eq active guardZero) skip ((Prepare.evaluateWith lookup).rename work))

/-- Select the physical row and run the complete datapath only for an active offset. -/
def evaluate {r : ℕ} (p : List (Jobs.Instruction .exact r)) : Code .exact 195 :=
  .seq select (.branch (.eq active guardZero) skip ((Prepare.evaluate p).rename work))

/-- Embedded lookup leaves the original active-branch code unchanged. -/
theorem evaluateWith_embedded {r : ℕ} (p : List (Jobs.Instruction .exact r)) :
    evaluateWith (Fetch.Backend.embedded p).program = evaluate p := by
  simp only [evaluateWith, evaluate, Prepare.evaluateWith_embedded]

open Layers Clock in
/-- A native call uses the layout and the offset to locate its own physical inputs. Its
result includes the active flag and the datapath buses of the selected chronological step. -/
theorem evaluate_exec_with {h low r k w base m : ℕ} (dispatch : Fetch.Backend)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (v : Position h) (o : Offset low)
    (fixedAt pre ticks : ℕ) (start : RowAdjacency.Row r k) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let prev := L.previous o.val
    let atSlot := L.current o.val + (r + 2) * k
    let before := predecessorTick v pre start out inc o
    let now := terminalTick v out o
    let row := rowPart before
    let s : Registers r := ⟨(row .value).val, fun i => (row (.reg i)).val⟩
    let f := Action.boundedFields w (fields p[s.pc]?)
    let z := RowAdjacency.clockSignals family alu w p (RowAdjacency.readRow row) (slotPart now)
    Fits m (L.origin + o.val) → Fits m (r + 2) → Fits m (prev + (r + 2) * k) →
    Fits m (atSlot + (w + 1)) → k ≤ m → w + 1 ≤ m → Fits m (Arithmetic.budget w) →
    dispatch.Sound m p mem →
    (∀ b a, mem (P.outBase b + SlotDirection.ordinal a) = (out b a).toNat) →
    (∀ b a, mem (P.incBase b + SlotDirection.ordinal a) = (inc b a).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat) →
    ∃ y, ExecWithin m (evaluateWith dispatch.program) (selectInputWith dispatch L o.val r k w mem) y
        (88 * k + 3 * dispatch.ticks + 11 * (w + 1) + 180) ∧ y.mem = mem ∧
      y.regs active ≤ 1 ∧
      (y.regs active = 1 ↔ L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop) ∧
      (y.regs active = 1 →
        let result := y.comap datapath
        Datapath.action result = z.action ∧ result.regs Datapath.fault = z.fault.toNat ∧
        (z.current = if (row .status).val = 0 then s else ⟨0, fun _ => 0⟩) ∧
        (∀ i, z.arithmetic i = if (row .status).val = 0 then
          (if i.val = f.first then result.regs Datapath.value else s.regs i % 2 ^ w) else 0) ∧
        result.regs Datapath.status = (row .status).val ∧
        result.regs Datapath.pcWord = (row .value).val ∧
          result.regs Datapath.destination = f.first ∧
        y.regs previousAddress = prev ∧ y.regs currentAddress = L.current o.val) := by
  intro L P prev atSlot before now row s f z hAbs hR hPrev hSlot hk hw wide sound ho hi hf
  have hCur := hSlot.of_le (show L.current o.val ≤ atSlot + (w + 1) by dsimp [atSlot]; omega)
  have hOne := wide.of_le (show 1 ≤ Arithmetic.budget w by unfold Arithmetic.budget; omega)
  have hShort := hPrev.of_le (show prev + k + k ≤ prev + (r + 2) * k by
    rw [Nat.add_assoc, ← Nat.two_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega : 2 ≤ r + 2)) _)
  obtain ⟨a, ha, ham, hab, hav, hReady⟩ := select_exec_with (r := r) (k := k) (w := w)
    dispatch L mem hAbs hCur hOne hShort
    (by simpa only [atSlot, Nat.add_assoc] using hSlot)
  have hZero : a.regs guardZero = 0 :=
    (ha.regs_eq select_preserves_guard).trans (selectInput_guard_with dispatch L o.val r k w mem)
  by_cases hActive : a.regs active = 1
  · obtain ⟨b, hb, hbm, hba, hbf, hbc, hbv, hbState, hbPc, hbDest⟩ :=
      Prepare.evaluate_exec_with (base := base) dispatch family alu p v o fixedAt pre ticks
        start mem out inc hR hPrev hSlot hk hw wide sound ho hi hf
    have hinj : work.Injective := Fin.natAdd_injective _ _
    let y := b.extend work a
    obtain ⟨haView, haPrev, haCur⟩ := hReady hActive
    have runB' : ExecWithin m (Prepare.evaluateWith dispatch.program) (a.comap work) b
        (88 * k + 3 * dispatch.ticks + 11 * (w + 1) + 149) := by
      rw [haView]
      exact hb
    have runB : ExecWithin m ((Prepare.evaluateWith dispatch.program).rename work) a y
        (88 * k + 3 * dispatch.ticks + 11 * (w + 1) + 149) := runB'.rename hinj
    have hGuard : ¬ (Cond.eq active guardZero).Holds a := by
      simp [Cond.Holds, hActive, hZero]
    have frame (i : Fin 18) : y.regs (control i) = a.regs (control i) :=
      Data.extend_regs_of_forall_ne b a _ (fun j => (Fin.castAdd_ne_natAdd i j).symm)
    have hry : y.regs active = a.regs active := frame 10
    refine ⟨y, (ha.seq (ExecWithin.branch_neg hGuard runB)).mono (by omega),
      hbm, hry ▸ hab, hry ▸ hav, fun _ => ?_⟩
    have hView : y.comap datapath = b.comap (Fin.natAdd 126) := by
      change (y.comap work).comap (Fin.natAdd 126 : Fin 51 → Fin 177) = _
      rw [Data.comap_extend hinj b a]
    dsimp only
    rw [hView]
    exact ⟨hba, hbf, hbc, hbv, hbState, hbPc, hbDest,
      (frame 12).trans haPrev, (frame 11).trans haCur⟩
  · have hInactive : a.regs active = 0 := by omega
    have hGuard : (Cond.eq active guardZero).Holds a := by
      simp only [Cond.Holds, hInactive, hZero]
    have runB : ExecWithin m skip a a 1 := ExecWithin.copy_self
    refine ⟨a, (ha.seq (ExecWithin.branch_pos hGuard runB)).mono (by omega), ham, hab, hav, ?_⟩
    exact fun h => False.elim (hActive h)
open Layers Clock in
/-- A native call uses the layout and the offset to locate its own physical inputs. Its
result includes the active flag and the datapath buses of the selected chronological step. -/
theorem evaluate_exec {h low r k w base m : ℕ}
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (v : Position h) (o : Offset low)
    (fixedAt pre ticks : ℕ) (start : RowAdjacency.Row r k) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let prev := L.previous o.val
    let atSlot := L.current o.val + (r + 2) * k
    let before := predecessorTick v pre start out inc o
    let now := terminalTick v out o
    let row := rowPart before
    let s : Registers r := ⟨(row .value).val, fun i => (row (.reg i)).val⟩
    let f := Action.boundedFields w (fields p[s.pc]?)
    let z := RowAdjacency.clockSignals family alu w p (RowAdjacency.readRow row) (slotPart now)
    Fits m (L.origin + o.val) → Fits m (r + 2) → Fits m (prev + (r + 2) * k) →
    Fits m (atSlot + (w + 1)) → k ≤ m → w + 1 ≤ m → Fits m (Arithmetic.budget w) →
    (∀ ins ∈ p, Fetch.FitsFields m (fields (some ins))) →
    (∀ b a, mem (P.outBase b + SlotDirection.ordinal a) = (out b a).toNat) →
    (∀ b a, mem (P.incBase b + SlotDirection.ordinal a) = (inc b a).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat) →
    ∃ y, ExecWithin m (evaluate p) (selectInput L o.val r k w mem) y
        (88 * k + 9 * p.length + 11 * (w + 1) + 192) ∧ y.mem = mem ∧
      y.regs active ≤ 1 ∧
      (y.regs active = 1 ↔ L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop) ∧
      (y.regs active = 1 →
        let result := y.comap datapath
        Datapath.action result = z.action ∧ result.regs Datapath.fault = z.fault.toNat ∧
        (z.current = if (row .status).val = 0 then s else ⟨0, fun _ => 0⟩) ∧
        (∀ i, z.arithmetic i = if (row .status).val = 0 then
          (if i.val = f.first then result.regs Datapath.value else s.regs i % 2 ^ w) else 0) ∧
        result.regs Datapath.status = (row .status).val ∧
        result.regs Datapath.pcWord = (row .value).val ∧
          result.regs Datapath.destination = f.first ∧
        y.regs previousAddress = prev ∧ y.regs currentAddress = L.current o.val) := by
  intro L P prev atSlot before now row s f z hAbs hR hPrev hSlot hk hw wide hFits ho hi hf
  obtain ⟨y, hr, hm, hy, ha, hLive⟩ := evaluate_exec_with (base := base)
    (Fetch.Backend.embedded p) family alu p v o fixedAt pre ticks start mem out inc
      hAbs hR hPrev hSlot hk hw wide (Fetch.Backend.embedded_sound p mem hFits) ho hi hf
  rw [evaluateWith_embedded, selectInputWith_embedded] at hr
  refine ⟨y, hr.mono ?_, hm, hy, ha, hLive⟩
  simp only [Fetch.Backend.embedded]
  omega

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Geometry
