/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalColumnSweep
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalColumnInput
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalColumnSweep
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalOffsetSweep
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native traversal of every chronological successor column

A fixed outer counting loop updates the column arguments of the native offset
sweep. It reuses the same scratch at every column and conjoins the successor
predicates across the entire physical bucket.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.AllColumns

open Layers Clock RowAdjacency Circuits Circuits.Boolean

private abbrev columnBank : Fin 538 → Fin 544 := Fin.natAdd 6
private abbrev head : Fin 6 → Fin 544 := Fin.castAdd 538
private abbrev lane : Fin 544 := head 0
private abbrev wordWidth : Fin 544 := head 1
private abbrev arity : Fin 544 := head 2
private abbrev one : Fin 544 := head 3
private abbrev two : Fin 544 := head 4
private abbrev selected : Fin 544 := head 5
private abbrev saved (i : Fin 267) : Fin 538 := Fin.castAdd 267 (Fin.natAdd 4 i)
private abbrev dst (i : Fin 4) : Fin 544 := columnBank (saved (ColumnReplay.columnRegister i))

private def select : Code .exact 544 :=
  .branch (.lt lane two) (.op (.copy selected arity))
    (.op (.exactBin .sub selected lane two))

private def place : Code .exact 544 :=
  .seq (.op (.copy (dst 0) lane)) <|
    .seq (.op (.exactBin .add (dst 1) lane one)) <|
    .seq (.op (.exactBin .mul (dst 1) (dst 1) wordWidth)) <|
    .seq (.op (.copy (dst 2) selected)) (.op (.copy (dst 3) selected))

private def prepare : Code .exact 544 := .seq select place

private def seed (L : Layout) (low r k w : ℕ) (mem : ℕ → ℕ) (scratch : Data 267) : Data 544 :=
  BucketLaunch.pair (⟨![0, k, r, 1, 2, 0], mem⟩ : Data 6)
    (OffsetSweep.columnInitial L low k w (.status : Column r) mem scratch)

private def seedWith (dispatch : Fetch.Backend) (L : Layout) (low r k w : ℕ)
    (mem : ℕ → ℕ) (scratch : Data 267) : Data 544 :=
  BucketLaunch.pair (⟨![0, k, r, 1, 2, 0], mem⟩ : Data 6)
    (OffsetSweep.columnInitialWith dispatch L low k w (.status : Column r) mem scratch)

private theorem column_index {r : ℕ} (i : Fin (r + 2)) : (columnAt i).index = i.val := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i <;> rfl

private theorem register_index {r : ℕ} (i : Fin (r + 2)) :
    ColumnInput.FromRow.registerIndex (columnAt i) = if i.val < 2 then r else i.val - 2 := by
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun j => ?_) j) i
  simp [columnAt, ColumnInput.FromRow.registerIndex]

private theorem prepare_exec {m r low k w : ℕ} (dispatch : Fetch.Backend) (L : Layout)
    (mem : ℕ → ℕ) (scratch : Data 267) (i : Fin (r + 2))
    (indices : Fits m (r + 2)) (room : Fits m ((r + 2) * k)) :
    ∃ y, ExecWithin m prepare ((seedWith dispatch L low r k w mem scratch).set lane i.val) y 8 ∧
      y.comap columnBank =
        OffsetSweep.columnInitialWith dispatch L low k w (columnAt i) mem scratch := by
  let x := seedWith dispatch L low r k w mem scratch
  let a := x.set lane i.val
  let j := ColumnInput.FromRow.registerIndex (columnAt i)
  let b := a.set selected j
  have hArg : a.regs lane = i.val := Data.set_regs_self _ _ _
  have ar (t : Fin 6) (ht : t ≠ 0) : a.regs (head t) = ![0, k, r, 1, 2, 0] t := by
    rw [show a = x.set lane i.val from rfl, Data.set_regs,
      Function.update_of_ne ((Fin.castAdd_injective 6 538).ne ht)]
    simp only [x, seedWith, BucketLaunch.pair, Fin.addCases_left]
  have hK : a.regs wordWidth = k := ar 1 (by decide)
  have hArity : a.regs arity = r := ar 2 (by decide)
  have hOne : a.regs one = 1 := ar 3 (by decide)
  have hTwo : a.regs two = 2 := ar 4 (by decide)
  have hSelect : ExecWithin m select a b 3 := by
    have hej : j = if i.val < 2 then r else i.val - 2 := register_index i
    by_cases hi : i.val < 2
    · exact (ExecWithin.branch_pos (by simpa [Cond.Holds, hArg, hTwo] using hi)
        (by simpa only [b, hej, ite_eq_left hi, ← hArity] using
          (ExecWithin.copy : ExecWithin m (.op (.copy selected arity)) a _ 1))).mono (by decide)
    · refine ExecWithin.branch_neg (by simpa [Cond.Holds, hArg, hTwo] using hi) (WP.execWithin ?_)
      have hFit : Fits m (i.val - 2) := indices.of_le (by have := i.isLt; omega)
      wram_exec [hArg, hTwo, show 2 ≤ i.val by omega, hFit]
      simp only [b, hej, ite_eq_right hi]
  let y := ((((b.set (dst 0) i.val).set (dst 1) ((i.val + 1) * k)).set (dst 2) j).set (dst 3) j)
  have hPlace : ExecWithin m place b y 5 := by
    apply WP.execWithin
    wram_exec [place, show b.regs lane = i.val by wram_simp [b, hArg],
      show b.regs wordWidth = k by wram_simp [b, hK],
      show b.regs one = 1 by wram_simp [b, hOne],
      show b.regs selected = j from Data.set_regs_self _ _ _,
      indices.of_le i.isLt, room.of_le (Nat.mul_le_mul_right k i.isLt)]
    wram_simp [y, Data.set, Function.update_idem]
  have inj : columnBank.Injective := Fin.natAdd_injective _ _
  have hView : b.comap columnBank =
      OffsetSweep.columnInitialWith dispatch L low k w (.status : Column r) mem scratch := by
    dsimp only [b, a]
    rw [Data.comap_set_of_forall_ne _ _ _ (fun t => (Fin.castAdd_ne_natAdd 5 t).symm),
      Data.comap_set_of_forall_ne _ _ _ (fun t => (Fin.castAdd_ne_natAdd 0 t).symm)]
    exact Data.ext (funext fun _ => by simp only [x, seedWith, BucketLaunch.pair, Data.comap_regs,
        Fin.addCases_right])
      (ColumnReplay.stepInitial_mem_with dispatch L 0 k w (.status : Column r) mem).symm
  refine ⟨y, hSelect.seq hPlace, ?_⟩
  dsimp only [y, dst]
  simp only [Data.comap_set inj, hView, OffsetSweep.columnInitialWith, OffsetSweep.initial,
    saved, BucketLaunch.pair_set_left, BucketLaunch.pair_set_right, (column_index i).symm, j,
    ColumnReplay.stepInitial_set_column_with, ColumnReplay.stepInitial_mem_with]

private abbrev stepVerdict : Fin 544 := columnBank (OffsetSweep.verdict 267)

/-- Initialize the reusable column template and both scratch banks. -/
def initial (L : Layout) (low r k w : ℕ) (mem : ℕ → ℕ) (offsetScratch : Data 267)
    (columnScratch : Data 544) : Data (4 + 544 + 544) :=
  OffsetSweep.initial (r + 2) (seed L low r k w mem offsetScratch) columnScratch

private def stepWith (lookup : Code .exact 7) : Code .exact 544 :=
  .seq prepare ((OffsetSweep.columnCodeWith lookup).rename columnBank)

/-- Verify the complete successor rectangle using the chosen executable instruction fetch. -/
def codeWith (lookup : Code .exact 7) : Code .exact (4 + 544 + 544) :=
  OffsetSweep.code (stepWith lookup) lane stepVerdict

/-- Both reset templates retain the instruction tape arguments. -/
def initialWith (dispatch : Fetch.Backend) (L : Layout) (low r k w : ℕ) (mem : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544) : Data (4 + 544 + 544) :=
  OffsetSweep.initial (r + 2) (seedWith dispatch L low r k w mem offsetScratch) columnScratch

/-- Single verdict of the complete successor-column traversal. -/
abbrev verdict : Fin (4 + 544 + 544) := OffsetSweep.verdict 544

/-- The native column loop checks every physical successor word at every active offset. -/
theorem exec_with {h low r k w base m : ℕ} (dispatch : Fetch.Backend) (cmp : Family)
    (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (v : Position h)
    (fixedAt pre ticks : ℕ) (start : PublicWiring.Row r k) (mem : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let perOffset := 110 * k + 3 * dispatch.ticks + 11 * (w + 1)
    Fits m (2 ^ low) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
    Fits m (Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
    (∀ o : Offset low, Fits m (L.origin + o.val) ∧ Fits m (L.previous o.val + (r + 2) * k) ∧
      Fits m (L.current o.val + tickWidth r k w)) →
    (∀ b i, mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (∀ b i, mem (P.incBase b + SlotDirection.ordinal i) = (inc b i).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (packedRow start j).toNat) →
    dispatch.Sound m p mem →
    ∃ y, ExecWithin m (codeWith dispatch.program)
        (initialWith dispatch L low r k w mem offsetScratch columnScratch) y
        ((r + 2) * (2 ^ low * (perOffset + 533) + 560) + 2) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔ ∀ o : Offset low,
        let before := predecessorTick v pre start out inc o
        let now := terminalTick v out o
        let z := clockSignals control alu w p (readRow (rowPart before)) (slotPart now)
        L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop →
          RowAdjacency.Checks cmp k z (rowPart now)) := by
  intro L P perOffset hN hR hk hw hBudget hK h13 hRoom ho hi hf sound
  let valid (c : Column r) (o : Offset low) : Prop :=
    let before := predecessorTick v pre start out inc o
    let now := terminalTick v out o
    let z := clockSignals control alu w p (readRow (rowPart before)) (slotPart now)
    L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop →
      (cmp.circuitry r k).eval interpretation
        (encode k (RowAdjacency.input z.action z.current z.arithmetic z.fault c
          (rowPart now c).val)) 0 = true
  let accept (i : ℕ) : Prop := ∀ hi : i < r + 2, ∀ o, valid (columnAt ⟨i, hi⟩) o
  let a := seedWith dispatch L low r k w mem offsetScratch
  let time := 2 ^ low * (perOffset + 533) + 2 + 8
  have hRoomCols : Fits m ((r + 2) * k) := by
    obtain ⟨_, _, hBound⟩ := hRoom 0
    exact hBound.of_le (by rw [tickWidth]; omega)
  have hStep (i : ℕ) (hi' : i < r + 2) : ∃ b,
      ExecWithin m (stepWith dispatch.program) (a.set lane i) b time ∧ b.mem = mem ∧
      b.regs stepVerdict ≤ 1 ∧ (b.regs stepVerdict = 1 ↔ accept i) := by
    let j : Fin (r + 2) := ⟨i, hi'⟩
    obtain ⟨b, hb, hView⟩ := prepare_exec dispatch L mem offsetScratch j hR hRoomCols
    obtain ⟨d, hd, hdm, hdb, hdv⟩ := OffsetSweep.column_exec_with (base := base)
      dispatch cmp control alu p (columnAt j) v fixedAt pre ticks start mem offsetScratch out inc
        hN hR hk hw hBudget hK h13 hRoom ho hi hf sound
    have inj : columnBank.Injective := Fin.natAdd_injective _ _
    have read := Data.extend_regs_of_eq inj d b (OffsetSweep.verdict 267) _ rfl
    exact ⟨d.extend columnBank b,
      (hb.seq ((hView.symm ▸ hd).rename inj)).mono (by dsimp only [time, perOffset]; omega),
      hdm, read ▸ hdb, (read ▸ hdv).trans ⟨fun h _ => h, fun h => h hi'⟩⟩
  obtain ⟨y, hy, hm, hyb, hyv⟩ := OffsetSweep.exec (stepWith dispatch.program) lane stepVerdict
    accept a columnScratch hR (h13.of_le (by decide : 1 ≤ 13)) hStep
  refine ⟨y, hy, hm, hyb, hyv.trans ⟨fun h o hw c => ?_, fun h i _ hj o hw => h o hw _⟩⟩
  rcases c with _ | _ | j
  · have hc : columnAt (⟨0, by omega⟩ : Fin (r + 2)) = .status := rfl
    exact hc ▸ h 0 (by omega) (by omega) o hw
  · have hc : columnAt (⟨1, by omega⟩ : Fin (r + 2)) = .value := rfl
    exact hc ▸ h 1 (by omega) (by omega) o hw
  · have hc : columnAt (⟨j.val + 2, by omega⟩ : Fin (r + 2)) = .reg j := by simp [columnAt]
    exact hc ▸ h (j.val + 2) (by omega) (by omega) o hw

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.AllColumns
