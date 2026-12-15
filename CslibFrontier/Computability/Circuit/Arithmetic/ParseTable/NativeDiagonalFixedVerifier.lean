/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalEntryBridge
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalGatherBridges
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalDirectoryGather
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeFreeDiagramWindow
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalPublicAdmission
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeFixedTallyCartier
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalGuardJobColumn
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorFieldTally
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RawGraphEntry
public import CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmented
import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.RowMajor
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalDirectoryGather
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalWindowGather
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalPublicAdmission
import Mathlib.Data.List.GetD
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalEncPrimitives

/-!
# Fixed-before-`n` diagonal verifier program and static store (`E2`)

This module instantiates the single fixed-before-`n` diagonal verifier
`NativeJobColumnSingleton.program (fixedTail ...)` from:
* `AdmissionAndDirectory.code` (`D2b`),
* `LocalDirectoryGather.code` (`D4b`),
* `SegmentIssuer.code`,
* `FixedClaimFieldTally.branchCode` (`D5a`), and
* `FixedCartierEntry.exists_fixed_cartier_entry` (`D5a`),

constructs the Region-0 static store word table (`words : List (Fin (2 ^ V))`) placed inside
`diagonalStore`, proves the pure gather bridges (`computeRangesSpec` ↔ `freeWindowForLane`,
`WriteLocalJobLane.SeedSpec`, and `jobSeg = orbitLocalJobSegments`), and derives the complete
`verifyJobs` decomposition expected by `E1`.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.MultiTapeTM.Universal
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer
open Cslib.WordRAM.Probe.NativeTraceCheck
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
open NativeBoundary CartierRow
open RecordWords
open CompressorClaims
open NativeFixedTallyCartier

/-! ### Part 1: Pure flat-table serializers and `diagonalStore` offset lemmas -/

private theorem read_flatMap_row {α : Type} {w : ℕ} (f : α → List ℕ) (hw : ∀ x, (f x).length = w)
    (xs : List α) (mem : ℕ → ℕ) (base : ℕ)
    (hRead : ∀ k (hk : k < (xs.flatMap f).length), mem (base + k) = (xs.flatMap f)[k])
    (i : ℕ) (hi : i < xs.length) (j : ℕ) (hj : j < w) :
    mem (base + w * i + j) = (f xs[i])[j]'(by rw [hw]; exact hj) := by
  have he := List.getElem?_flatMap_mul_add xs f w (fun x _ => hw x) hi hj
  rw [Nat.mul_comm i w] at he
  rw [List.getElem?_eq_getElem (show j < (f xs[i]).length by rwa [hw])] at he
  obtain ⟨hk, heq⟩ := List.getElem?_eq_some_iff.mp he
  rw [Nat.add_assoc, hRead _ hk, heq]

/-- Serialize `BitFrame.Loop.Table` pins into `2 * pins.length` words. -/
def bitFrameWords (pins : List BitFrame.Source) : List ℕ :=
  pins.flatMap fun p => [BitFrame.Loop.entryTag p, BitFrame.Loop.entryArg p]

theorem bitFrameWords_length (pins : List BitFrame.Source) :
    (bitFrameWords pins).length = 2 * pins.length := by
  rw [bitFrameWords, Nat.mul_comm 2]
  exact List.length_flatMap_of_forall_length_eq fun _ _ => rfl

private theorem bitFrameTable_of_read (mem : ℕ → ℕ) (base : ℕ) (pins : List BitFrame.Source)
    (hRead : ∀ k (hk : k < (bitFrameWords pins).length), mem (base + k) = (bitFrameWords pins)[k]) :
    BitFrame.Loop.Table mem base pins := by
  intro i hi
  have r := read_flatMap_row (w := 2)
    (fun p : BitFrame.Source => [BitFrame.Loop.entryTag p, BitFrame.Loop.entryArg p])
    (fun _ => rfl) pins mem base hRead i hi
  exact ⟨r 0 (by decide), r 1 (by decide)⟩

/-- Serialize `GuessFrame.Loop.Table` pins into `2 * pins.length` words. -/
def guessFrameWords (pins : List GuessFrame.Pin) : List ℕ :=
  pins.flatMap fun p => [GuessFrame.Loop.pinTag p, GuessFrame.Loop.pinArg p]

theorem guessFrameWords_length (pins : List GuessFrame.Pin) :
    (guessFrameWords pins).length = 2 * pins.length := by
  rw [guessFrameWords, Nat.mul_comm 2]
  exact List.length_flatMap_of_forall_length_eq fun _ _ => rfl

private theorem guessFrameTable_of_read (mem : ℕ → ℕ) (base : ℕ) (pins : List GuessFrame.Pin)
    (hRead : ∀ k (hk : k < (guessFrameWords pins).length),
      mem (base + k) = (guessFrameWords pins)[k]) :
    GuessFrame.Loop.Table mem base pins := by
  intro i hi
  have r := read_flatMap_row (w := 2)
    (fun p : GuessFrame.Pin => [GuessFrame.Loop.pinTag p, GuessFrame.Loop.pinArg p])
    (fun _ => rfl) pins mem base hRead i hi
  exact ⟨r 0 (by decide), r 1 (by decide)⟩

/-- Serialize a list of pairs `(a, b)` into `2 * xs.length` words. -/
def pairWords (xs : List (ℕ × ℕ)) : List ℕ :=
  xs.flatMap fun p => [p.1, p.2]

theorem pairWords_length (xs : List (ℕ × ℕ)) : (pairWords xs).length = 2 * xs.length := by
  rw [pairWords, Nat.mul_comm 2]
  exact List.length_flatMap_of_forall_length_eq fun _ _ => rfl

private theorem pairWords_read (mem : ℕ → ℕ) (base : ℕ) (xs : List (ℕ × ℕ))
    (hRead : ∀ k (hk : k < (pairWords xs).length), mem (base + k) = (pairWords xs)[k]) :
    ∀ i : Fin xs.length, mem (base + 2 * i.val) = xs[i.val].1 ∧
      mem (base + 2 * i.val + 1) = xs[i.val].2 := by
  intro ⟨i, hi⟩
  have r := read_flatMap_row (w := 2)
    (fun p : (ℕ × ℕ) => [p.1, p.2])
    (fun _ => rfl) xs mem base hRead i hi
  exact ⟨r 0 (by decide), r 1 (by decide)⟩

/-- Serialize a list of triples `(a, b, c)` into `3 * xs.length` words. -/
def tripleWords (xs : List (ℕ × ℕ × ℕ)) : List ℕ :=
  xs.flatMap fun (a, b, c) => [a, b, c]

theorem tripleWords_length (xs : List (ℕ × ℕ × ℕ)) : (tripleWords xs).length = 3 * xs.length := by
  rw [tripleWords, Nat.mul_comm 3]
  exact List.length_flatMap_of_forall_length_eq fun _ _ => rfl

private theorem tripleWords_read (mem : ℕ → ℕ) (base : ℕ) (xs : List (ℕ × ℕ × ℕ))
    (hRead : ∀ k (hk : k < (tripleWords xs).length), mem (base + k) = (tripleWords xs)[k]) :
    ∀ i : Fin xs.length,
      let (a, b, c) := xs[i.val]
      mem (base + 3 * i.val) = a ∧
      mem (base + 3 * i.val + 1) = b ∧
      mem (base + 3 * i.val + 2) = c := by
  intro ⟨i, hi⟩
  have r := read_flatMap_row (α := ℕ × ℕ × ℕ) (w := 3)
    (fun (a, b, c) => [a, b, c])
    (fun _ => rfl) xs mem base hRead i hi
  exact ⟨r 0 (by decide), r 1 (by decide), r 2 (by decide)⟩

/-- Convert a list of Booleans to `{0, 1}` words. -/
def boolWords (bs : List Bool) : List ℕ := bs.map Bool.toNat

theorem memBits_of_read (mem : ℕ → ℕ) (base : ℕ) (bs : List Bool)
    (hRead : ∀ k (hk : k < (boolWords bs).length), mem (base + k) = (boolWords bs)[k]) :
    MemBits mem base bs := by
  intro ⟨i, hi⟩
  have hk : i < (boolWords bs).length := by simpa [boolWords] using hi
  simpa [boolWords] using hRead i hk

/-! ### `diagonalStore` exact address offsets -/

/-- The fixed start address of `words` inside `description (diagonalStore ...) param target`
when loaded at memory address `0`. -/
@[expose] def diagonalWordsPtr {r : ℕ} (program : List (Jobs.Instruction .exact r)) : ℕ :=
  3 + 4 * program.length + 8

theorem diagonalStore_serialize_length {r v h a H : ℕ} {ι F : Type} [Fintype ι] [DecidableEq ι]
    [Field F] {p₀ : ℕ} [Fact p₀.Prime] [Algebra (ZMod p₀) F] (n R s L : ℕ)
    (program : List (Jobs.Instruction .exact r))
    (words : List (Fin (2 ^ v))) (param : ι ≃ Fin h) (seed : Index ι (Fin a) H)
    (B : Module.Basis (Fin a) (ZMod p₀) F) (e : GraphEvaluatorAdvice ι F) :
    (diagonalStore n R s L program words param seed B e).serialize.length =
      diagonalWordsPtr program + words.length + (h + 2) + (graphColumnAdviceWords B e).length := by
  obtain ⟨front, size, split⟩ := diagonalStore_split n R s L program words param seed B e
  rw [split]
  simp only [List.length_append, List.length_map, List.length_ofFn, diagonalWordsPtr, size,
    Nat.add_assoc]

theorem diagonalStore_read_word {r v h a H : ℕ} {ι F : Type} [Fintype ι] [DecidableEq ι]
    [Field F] {p₀ : ℕ} [Fact p₀.Prime] [Algebra (ZMod p₀) F] (n R s L : ℕ)
    (program : List (Jobs.Instruction .exact r))
    (words : List (Fin (2 ^ v))) (param : ι ≃ Fin h) (seed target : Index ι (Fin a) H)
    (B : Module.Basis (Fin a) (ZMod p₀) F) (e : GraphEvaluatorAdvice ι F)
    {j : ℕ} (hj : j < words.length) :
    let desc := description (diagonalStore n R s L program words param seed B e) param target
    desc[diagonalWordsPtr program + j]?.getD 0 = (words[j]).val := by
  obtain ⟨front, size, split⟩ := diagonalStore_split n R s L program words param seed B e
  dsimp only [description]
  rw [split, diagonalWordsPtr, ← size, List.append_assoc, ← List.getElem?_drop, List.drop_left,
    List.append_assoc, List.getElem?_append_left (by simpa using hj)]
  simp [List.getElem?_eq_getElem hj]

theorem diagonalStore_read_seed {r v h a H : ℕ} {ι F : Type} [Fintype ι] [DecidableEq ι]
    [Field F] {p₀ : ℕ} [Fact p₀.Prime] [Algebra (ZMod p₀) F] (n R s L : ℕ)
    (program : List (Jobs.Instruction .exact r))
    (words : List (Fin (2 ^ v))) (param : ι ≃ Fin h) (seed target : Index ι (Fin a) H)
    (B : Module.Basis (Fin a) (ZMod p₀) F) (e : GraphEvaluatorAdvice ι F)
    (j : Fin (h + 2)) :
    let desc := description (diagonalStore n R s L program words param seed B e) param target
    desc[diagonalWordsPtr program + words.length + j.val]?.getD 0 =
      indexWords param (Equiv.refl _) seed j := by
  obtain ⟨front, size, split⟩ := diagonalStore_split n R s L program words param seed B e
  dsimp only [description]
  rw [split, diagonalWordsPtr, ← size, List.append_assoc, Nat.add_assoc,
    ← List.getElem?_drop, List.drop_left, List.append_assoc, List.getElem?_append_right (by simp)]
  simp only [List.length_map, Nat.add_sub_cancel_left]
  rw [List.append_assoc, List.getElem?_append_left (by simpa only [List.length_ofFn] using j.isLt)]
  simp only [List.getElem?_ofFn, dite_eq_left j.isLt, Option.getD_some, Fin.eta]

theorem diagonalStore_read_target {r v h a H : ℕ} {ι F : Type} [Fintype ι] [DecidableEq ι]
    [Field F] {p₀ : ℕ} [Fact p₀.Prime] [Algebra (ZMod p₀) F] (n R s L : ℕ)
    (program : List (Jobs.Instruction .exact r))
    (words : List (Fin (2 ^ v))) (param : ι ≃ Fin h) (seed target : Index ι (Fin a) H)
    (B : Module.Basis (Fin a) (ZMod p₀) F) (e : GraphEvaluatorAdvice ι F)
    (j : Fin (h + 2)) :
    let store := diagonalStore n R s L program words param seed B e
    (description store param target)[store.serialize.length + j.val]?.getD 0 =
      indexWords param (Equiv.refl _) target j := by
  intro store
  rw [description, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
  simp only [List.getElem?_ofFn, dite_eq_left j.isLt, Option.getD_some, Fin.eta]

/-! ### Part 2: Single fixed-before-`n` diagonal verifier program -/

/-- The 13 input registers of `AdmissionAndDirectory.code` in `LocalGuardTail.AdmCfg` order. -/
@[expose] def admInReg {K D : Type} [Fintype D] (T : BlockTables K D)
    (iDec tDec : Params) (extraDec : ℕ) :
    Fin 13 → Fin (AdmissionAndDirectory.regs T iDec tDec extraDec) :=
  fun j => AdmissionAndDirectory.hi T iDec tDec extraDec (Fin.castLE (by decide) j)

theorem admInReg_injective {K D : Type} [Fintype D] (T : BlockTables K D) (iDec tDec : Params)
    (extraDec : ℕ) : Function.Injective (admInReg T iDec tDec extraDec) := by
  intro a b h
  have hv := congrArg Fin.val h
  simp only [admInReg, AdmissionAndDirectory.hi, Fin.val_natAdd, Fin.val_castLE] at hv
  exact Fin.ext (by omega)

/-- Assemble the full verifier using only the fixed instructions of the tally. -/
@[expose] def fixedDiagonalProgram (branch : ∀ rA rC, LocalGuardTail.TallyCode rA rC)
    {K D : Type} [Fintype D] (T : BlockTables K D)
    (eD : D ≃ Fin (Fintype.card D)) {iDec tDec : Params} {extraDec rCartier : ℕ}
    (prep : Code .exact (24 + Visit.Control.regs extraDec))
    (shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size iDec tDec js))
    (cartierCode : Code .exact rCartier) (cartierCfgReg cartierOut : Fin rCartier) :
    List (Jobs.Instruction .exact
      (LocalGuardTail.totalRegs (AdmissionAndDirectory.regs T iDec tDec extraDec) rCartier)) :=
  NativeJobColumnSingleton.program
    (LocalGuardTail.tailCodeWith (branch (AdmissionAndDirectory.regs T iDec tDec extraDec) rCartier)
      (AdmissionAndDirectory.code T eD prep shrink)
      (admInReg T iDec tDec extraDec)
      (AdmissionAndDirectory.hi T iDec tDec extraDec AdmissionAndDirectory.pOkOut)
      (AdmissionAndDirectory.hi T iDec tDec extraDec AdmissionAndDirectory.pLamOut)
      cartierCode cartierCfgReg cartierOut)

/-! ### Part 3: Pure gather bridges (`WindowCfg`, `SeedSpec`, `jobSeg = orbitLocalJobSegments`) -/

/-- Construct the 20-word static `WindowCfg` matching `freeWindowForLane` on the empty-slice
augmented DAG for `adviceLen`. -/
@[expose] def mkWindowCfg (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Jobs.Instruction .exact rV)) (pc : ℕ) (dst : Fin 23)
    (checker : Desc) (adviceLen R sz hLanes low clock mLit : ℕ)
    (winConstPtr winConstLen argTblPtr gateTblPtr mBase : ℕ) : WindowCfg :=
  let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
  let d := Nat.clog 2 (adviceLen + t)
  { winConstPtr := winConstPtr
    winConstLen := winConstLen
    mLit := mLit
    pad := 2 ^ (hLanes + low) - (mLit + clock)
    twoLow := 2 ^ low
    adviceLen := adviceLen
    litBase := R * (2 * n - 1) * 6
    nVal := n
    headLen := (Cslib.Encoding.delimit (eDesc checker)).length
    inputs := augInputCount rV (w + 1) n t pc
    gOff := D0.cache.size (augmentedDagAdviceSubIdx t p - 3) + 2
    kOff := D0.cache.arity (augmentedDagAdviceSubIdx t p - 3)
    zPad := 2 ^ d - (adviceLen + t)
    dSub1 := d - 1
    twoPowDSub1 := 2 ^ (d - 1)
    gateTblPtr := gateTblPtr
    argTblPtr := argTblPtr
    qBase := R * (2 * n - 1) * 6 + R * n
    qSpan := counterSpan (n * 2) sz n
    mBase := mBase }

/-- `computeRangesSpec` on `mkWindowCfg` reproduces every dynamic field of `freeWindowForLane`. -/
theorem computeRangesSpec_eq_freeWindowForLane
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Jobs.Instruction .exact rV)) (pc : ℕ) (dst : Fin 23)
    (origStartRow : List ℕ)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (checker : Desc) (R wc sz hLanes low clock mLit : ℕ)
    (ν : Param (n * 2) sz n →₀ ℕ) (ℓ : ℕ)
    (winConstPtr winConstLen argTblPtr gateTblPtr mBase : ℕ)
    (ht : 2 ≤ t) (hfit : WriterFits rV (w + 1) n t) :
    let cfg := mkWindowCfg emit addr sel cmp family alu w n t p pc dst checker adviceV.length R
      sz hLanes low clock mLit winConstPtr winConstLen argTblPtr gateTblPtr mBase
    let argTbl := windowArgTable emit addr sel cmp family alu w n t p pc dst adviceV.length
    let gateTbl := windowGateTable emit addr sel cmp family alu w n t p pc dst adviceV.length
    let res := computeRangesSpec cfg argTbl gateTbl ℓ
    let win := freeWindowForLane emit addr sel cmp family alu w n t p pc origStartRow adviceV dst
      checker R wc sz hLanes low clock mLit ν ℓ
    let (first, count, baseL, lenL, baseG, lenG, _, queryLen) := res
    win.first = first ∧ win.count = count ∧
    win.baseL = baseL ∧ win.addrsL.length = lenL ∧
    win.baseG = baseG ∧ win.addrsG.length = lenG ∧
    win.querySlice.length = queryLen ∧
    win.baseL + win.addrsL.length ≤ adviceV.length ∧
    win.baseG + win.addrsG.length ≤ adviceV.length ∧
    (windowLinkRange emit addr sel cmp family alu w n t p pc dst adviceV.length win.first
      win.count).2 = win.addrsL.length ∧
    (windowGateRange emit addr sel cmp family alu w n t p pc dst checker adviceV.length R
      win.first win.count).2 = win.addrsG.length := by
  intro cfg argTbl gateTbl res win
  have hLink := windowLinkRange_eq_findLeafRec emit addr sel cmp family alu w n t p pc dst ht hfit
    adviceV.length win.first win.count
  have hGate := windowGateRange_eq_findLeafRec emit addr sel cmp family alu w n t p pc dst checker
    ht hfit adviceV.length R win.first win.count
  have hFirst : win.first = res.1 := rfl
  have hCount : win.count = res.2.1 := rfl
  have hL : windowLinkRange emit addr sel cmp family alu w n t p pc dst adviceV.length win.first
      win.count = (res.2.2.1, res.2.2.2.1) := by
    simpa only [res, computeRangesSpec, cfg, mkWindowCfg, argTbl, hFirst, hCount] using hLink.2
  have hG : windowGateRange emit addr sel cmp family alu w n t p pc dst checker adviceV.length R
      win.first win.count = (res.2.2.2.2.1, res.2.2.2.2.2.1) := by
    simpa only [res, computeRangesSpec, cfg, mkWindowCfg, gateTbl, hFirst, hCount] using hGate.2
  have hBaseL : win.baseL = res.2.2.1 := by
    change (windowLinkRange emit addr sel cmp family alu w n t p pc dst adviceV.length
      win.first win.count).1 = res.2.2.1
    rw [hL]
  have hBaseG : win.baseG = res.2.2.2.2.1 := by
    change (windowGateRange emit addr sel cmp family alu w n t p pc dst checker adviceV.length R
      win.first win.count).1 = res.2.2.2.2.1
    rw [hG]
  have hLBound : res.2.2.1 + res.2.2.2.1 ≤ adviceV.length := by
    dsimp only [res, computeRangesSpec, cfg, mkWindowCfg]; omega
  have hGBound : res.2.2.2.2.1 + res.2.2.2.2.2.1 ≤ adviceV.length := by
    dsimp only [res, computeRangesSpec, cfg, mkWindowCfg]; omega
  have hAddrsLLen : win.addrsL.length = res.2.2.2.1 := by
    change (((adviceV.map (·.1.val)).drop
      (windowLinkRange emit addr sel cmp family alu w n t p pc dst adviceV.length
        win.first win.count).1).take
      (windowLinkRange emit addr sel cmp family alu w n t p pc dst adviceV.length
        win.first win.count).2).length = res.2.2.2.1
    rw [hL, List.length_take, List.length_drop, List.length_map]
    omega
  have hAddrsGLen : win.addrsG.length = res.2.2.2.2.2.1 := by
    change (((adviceV.map (·.1.val)).drop
      (windowGateRange emit addr sel cmp family alu w n t p pc dst checker adviceV.length R
        win.first win.count).1).take
      (windowGateRange emit addr sel cmp family alu w n t p pc dst checker adviceV.length R
        win.first win.count).2).length = res.2.2.2.2.2.1
    rw [hG, List.length_take, List.length_drop, List.length_map]
    omega
  have hQLen : win.querySlice.length = res.2.2.2.2.2.2.2 := by
    simp only [win, freeWindowForLane, res, computeRangesSpec, cfg, mkWindowCfg, List.length_map,
      List.length_range]
    rfl
  exact ⟨hFirst, hCount, hBaseL, hAddrsLLen, hBaseG, hAddrsGLen, hQLen,
    by rw [hBaseL, hAddrsLLen]; exact hLBound, by rw [hBaseG, hAddrsGLen]; exact hGBound,
    by rw [hL, hAddrsLLen], by rw [hG, hAddrsGLen]⟩

/-- Every seed entry in `orbitSeedBits` has lane bit-vector length equal to
`T.inputLanes r depth`. -/
theorem orbitSeedBits_snd_length {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} [IndexedTables T]
    (v : T.Valid) {r depth : ℕ} {hhigh : 2 ≤ T.inputLanes r depth}
    {N : (paddedButterflyLevel (h := T.inputLanes r depth) hhigh T.degree).Network K}
    {I : Type} {F : I → Level (T.outputBases depth (T.inputLanes r depth)) T.degree r}
    {M : (i : I) → (F i).Network K}
    {paths : (i : I) → VertexIteration T r depth (paddedButterflyLevel hhigh T.degree) (F i)}
    {dec : SelectionDecoder (T.IterationTape r depth (T.inputLanes r depth)) I}
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (b : Fin (T.outputBases depth (T.inputLanes r depth))) (l : ℕ)
    (p : ℕ × List Bool) (hp : p ∈ orbitSeedBits canonicalOrders v fixed b l) :
    p.2.length = T.inputLanes r depth := by
  simp only [orbitSeedBits, ownerSeedBits, List.mem_map] at hp
  obtain ⟨q, _, rfl⟩ := hp
  simp only [List.length_ofFn]

/-- Build `WriteLocalJobLane.SeedSpec` for every seed of `orbitLocalJobLane`. -/
theorem orbitSeedSpec {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} [IndexedTables T]
    (v : T.Valid) {r depth : ℕ} {hhigh : 2 ≤ T.inputLanes r depth}
    {N : (paddedButterflyLevel (h := T.inputLanes r depth) hhigh T.degree).Network K}
    {I : Type} {F : I → Level (T.outputBases depth (T.inputLanes r depth)) T.degree r}
    {M : (i : I) → (F i).Network K}
    {paths : (i : I) → VertexIteration T r depth (paddedButterflyLevel hhigh T.degree) (F i)}
    {dec : SelectionDecoder (T.IterationTape r depth (T.inputLanes r depth)) I}
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Jobs.Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (checker : Desc) (R wc sz low clock mLit : ℕ)
    (ν : Param (n * 2) sz n →₀ ℕ) (lam : List (List Bool))
    (b : Fin (T.outputBases depth (T.inputLanes r depth))) (s : BitString r)
    (wMem cfg0 out0 inp0 winBuf0 winConstPtr argTblPtr gateTblPtr mBase : ℕ)
    (mem : ℕ → ℕ)
    (ht : 2 ≤ t) (hfit : WriterFits rV (w + 1) n t)
    (hmLit : mLit = R * (2 * n - 1) * 6 + R * n + counterSpan (n * 2) sz n)
    (hAddrs : adviceV.map (·.1.val) = List.range adviceV.length)
    (hVals : ∀ j (hj : j < adviceV.length),
      mem (inp0 + j) = (adviceV.map (·.2.val))[j]'(by simp only [List.length_map]; exact hj))
    (hMBase : ∀ j : Fin (counterSpan (n * 2) sz n),
      mem (mBase + j.val) = ν ((counterIndex (n * 2) sz n).symm j))
    (hBelowInp : inp0 + adviceV.length ≤ out0)
    (hBelowM : mBase + counterSpan (n * 2) sz n ≤ out0)
    (hFitShift : Fits wMem ((BitString.equivFin r s).val <<< (T.inputLanes r depth - r)))
    (hFit2H : Fits wMem (2 ^ T.inputLanes r depth))
    (hFitComp : ∀ ℓ < 2 ^ T.inputLanes r depth,
      let prefBits := freeWindowConstPrefix w n t pc origStartRow adviceV.length R sz wc
      let cfg := mkWindowCfg emit addr sel cmp family alu w n t p pc dst checker adviceV.length R
        sz (T.inputLanes r depth) low clock mLit winConstPtr prefBits.length argTblPtr gateTblPtr
        mBase
      let argTbl := windowArgTable emit addr sel cmp family alu w n t p pc dst adviceV.length
      let gateTbl := windowGateTable emit addr sel cmp family alu w n t p pc dst adviceV.length
      ComputeWindowRanges.FitsSpec wMem cfg0 out0 ℓ cfg argTbl gateTbl)
    (hFitAdvLen : Fits wMem adviceV.length)
    (hFitInpEnd : Fits wMem (inp0 + adviceV.length))
    (hFitMEnd : Fits wMem (mBase + counterSpan (n * 2) sz n))
    (hFitVals : ∀ e ∈ adviceV, Fits wMem e.2.val)
    (hFitNu : ∀ j : Fin (counterSpan (n * 2) sz n),
      Fits wMem (ν ((counterIndex (n * 2) sz n).symm j)))
    (hFitWinBuf : ∀ win,
      win ∈ (orbitLocalJobLane v fixed emit addr sel cmp family alu w n t p pc origStartRow adviceV
        dst checker R wc sz low clock mLit ν lam (b, s)).windowParams.filterMap id →
      Fits wMem (winBuf0 + (eFreeWindowParamsBin win).length)) :
    let prefBits := freeWindowConstPrefix w n t pc origStartRow adviceV.length R sz wc
    let cfg := mkWindowCfg emit addr sel cmp family alu w n t p pc dst checker adviceV.length R
      sz (T.inputLanes r depth) low clock mLit winConstPtr prefBits.length argTblPtr gateTblPtr
      mBase
    let argTbl := windowArgTable emit addr sel cmp family alu w n t p pc dst adviceV.length
    let gateTbl := windowGateTable emit addr sel cmp family alu w n t p pc dst adviceV.length
    let rawSeeds := orbitSeedBits canonicalOrders v fixed b (BitString.lsbValue (layoutBits lam))
    let seedPairs := rawSeeds.map fun q => (q.1, BitString.lsbValue q.2)
    let wps := (orbitLocalJobLane v fixed emit addr sel cmp family alu w n t p pc origStartRow
      adviceV dst checker R wc sz low clock mLit ν lam (b, s)).windowParams
    ∀ i : Fin wps.length,
      WriteLocalJobLane.SeedSpec wMem cfg0 out0 inp0 winBuf0 cfg argTbl gateTbl prefBits
        (BitString.equivFin r s).val (T.inputLanes r depth - r) mem
        (seedPairs[i.val]!).1 (seedPairs[i.val]!).2 wps[i.val] := by
  intro prefBits cfg argTbl gateTbl rawSeeds seedPairs wps i
  have hLenEq : wps.length = rawSeeds.length := by
    simp only [wps, orbitLocalJobLane, rawSeeds, List.length_map]
  have hiRaw : i.val < rawSeeds.length := hLenEq ▸ i.isLt
  have hSP : seedPairs[i.val]! = (rawSeeds[i.val].1, BitString.lsbValue rawSeeds[i.val].2) := by
    have hlt : i.val < seedPairs.length := by simp only [seedPairs, List.length_map]; exact hiRaw
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    simp only [seedPairs, List.getElem_map]
  have hWP : wps[i.val] =
      if rawSeeds[i.val].1 = 0 then
        some (freeWindowForLane emit addr sel cmp family alu w n t p pc origStartRow adviceV dst
          checker R wc sz (T.inputLanes r depth) low clock mLit ν
          (BitString.lsbValue (laneXor rawSeeds[i.val].2
            (List.ofFn (T.iterationLaneEmbed r depth s)))))
      else none := by
    simp only [wps, orbitLocalJobLane, rawSeeds, List.getElem_map]
  rw [hSP, hWP]
  dsimp only
  by_cases hCur : rawSeeds[i.val].1 = 0
  · rw [ite_eq_left hCur]
    have hSeedLen : rawSeeds[i.val].2.length = T.inputLanes r depth :=
      orbitSeedBits_snd_length v fixed b _ _ (List.getElem_mem hiRaw)
    have hPrefZero := isPrefixZeroEmbed_iterationLaneEmbed T r depth
    have hEllEq : BitString.lsbValue (laneXor rawSeeds[i.val].2
          (List.ofFn (T.iterationLaneEmbed r depth s))) =
        BitString.lsbValue rawSeeds[i.val].2 ^^^
          ((BitString.equivFin r s).val <<< (T.inputLanes r depth - r)) :=
      lsbValue_laneXor_prefixZeroEmbed hPrefZero hSeedLen s
    have hEllLt : BitString.lsbValue rawSeeds[i.val].2 ^^^
        ((BitString.equivFin r s).val <<< (T.inputLanes r depth - r)) <
        2 ^ T.inputLanes r depth := by
      rw [← hEllEq]
      have hLaneLen : (laneXor rawSeeds[i.val].2
          (List.ofFn (T.iterationLaneEmbed r depth s))).length = T.inputLanes r depth := by
        simp only [laneXor, List.length_zipWith, hSeedLen, List.length_ofFn, min_self]
      simpa only [hLaneLen] using BitString.lsbValue_lt
        (laneXor rawSeeds[i.val].2 (List.ofFn (T.iterationLaneEmbed r depth s)))
    rw [hEllEq]
    set ℓ := BitString.lsbValue rawSeeds[i.val].2 ^^^
      ((BitString.equivFin r s).val <<< (T.inputLanes r depth - r))
    set win := freeWindowForLane emit addr sel cmp family alu w n t p pc origStartRow adviceV dst
      checker R wc sz (T.inputLanes r depth) low clock mLit ν ℓ
    have hRng := computeRangesSpec_eq_freeWindowForLane emit addr sel cmp family alu w n t p pc dst
      origStartRow adviceV checker R wc sz (T.inputLanes r depth) low clock mLit ν ℓ
      winConstPtr prefBits.length argTblPtr gateTblPtr mBase ht hfit
    obtain ⟨hW0, hW1, hW2, hW3, hW4, hW5, hW6, hLB0, hGB0, hL2, hG2⟩ := hRng
    have hLB : win.baseL + win.addrsL.length ≤ adviceV.length := hLB0
    have hGB : win.baseG + win.addrsG.length ≤ adviceV.length := hGB0
    have hMBaseEq : cfg.mBase = mBase := rfl
    have hQOff : (computeRangesSpec cfg argTbl gateTbl ℓ).2.2.2.2.2.2.1 =
        max win.first (R * (2 * n - 1) * 6 + R * n) - (R * (2 * n - 1) * 6 + R * n) := rfl
    have hQLen' : win.querySlice.length =
        min (win.first + win.count) (R * (2 * n - 1) * 6 + R * n + counterSpan (n * 2) sz n) -
          max win.first (R * (2 * n - 1) * 6 + R * n) := by
      rw [hW6]; rfl
    have hFirstLe : win.first ≤ mLit := by
      rw [hW0]; dsimp only [computeRangesSpec, cfg, mkWindowCfg]; omega
    have hQSum : (computeRangesSpec cfg argTbl gateTbl ℓ).2.2.2.2.2.2.1 + win.querySlice.length ≤
        counterSpan (n * 2) sz n := by
      rw [hQOff, hQLen']; omega
    have hLenVL : win.valsL.length = win.addrsL.length := by
      simp only [win, freeWindowForLane, List.length_take, List.length_drop, List.length_map]
    have hLenVG : win.valsG.length = win.addrsG.length := by
      simp only [win, freeWindowForLane, List.length_take, List.length_drop, List.length_map]
    have hWinIn : win ∈ wps.filterMap id := by
      rw [List.mem_filterMap]
      refine ⟨some win, ?_, rfl⟩
      have hmem : wps[i.val] ∈ wps := List.getElem_mem i.isLt
      rw [hWP, ite_eq_left hCur, hEllEq] at hmem
      exact hmem
    refine WriteLocalJobLane.SeedSpec.mkSome win hCur rfl
      ⟨hW0, hW1, hW2, hW3, hW4, hW5, hW6⟩ ?_ ?_ hLenVL hLenVG ?_ ?_ ?_ ?_ ?_ ?_
      hFitShift (hFit2H.of_le (le_of_lt hEllLt)) (hFitComp ℓ hEllLt)
      (hFitAdvLen.of_le hLB) (hFitAdvLen.of_le hGB) ?_ ?_ ?_
      (hFitInpEnd.of_le (by omega))
      (hFitInpEnd.of_le (by omega))
      (by
        change Fits wMem (cfg.mBase +
          (computeRangesSpec cfg argTbl gateTbl ℓ).2.2.2.2.2.2.1 + win.querySlice.length)
        rw [hMBaseEq]; exact hFitMEnd.of_le (by omega))
      (hFitWinBuf win hWinIn)
    · calc win.addrsL
          = ((List.range adviceV.length).drop win.baseL).take
              (windowLinkRange emit addr sel cmp family alu w n t p pc dst adviceV.length
                win.first win.count).2 := by
            change ((adviceV.map (·.1.val)).drop win.baseL).take _ = _
            rw [hAddrs]; rfl
        _ = ((List.range adviceV.length).drop win.baseL).take win.addrsL.length := by
            exact congrArg (List.take · _) hL2
        _ = List.range' win.baseL win.addrsL.length := drop_take_range_eq_range' hLB
    · calc win.addrsG
          = ((List.range adviceV.length).drop win.baseG).take
              (windowGateRange emit addr sel cmp family alu w n t p pc dst checker adviceV.length R
                win.first win.count).2 := by
            change ((adviceV.map (·.1.val)).drop win.baseG).take _ = _
            rw [hAddrs]; rfl
        _ = ((List.range adviceV.length).drop win.baseG).take win.addrsG.length := by
            exact congrArg (List.take · _) hG2
        _ = List.range' win.baseG win.addrsG.length := drop_take_range_eq_range' hGB
    · intro k
      have hk : win.baseL + k.val < adviceV.length := by have := k.isLt; omega
      rw [Nat.add_assoc, hVals (win.baseL + k.val) hk]
      simp only [win, freeWindowForLane, List.getElem_take, List.getElem_drop]
    · intro k
      have hk : win.baseG + k.val < adviceV.length := by have := k.isLt; omega
      rw [Nat.add_assoc, hVals (win.baseG + k.val) hk]
      simp only [win, freeWindowForLane, List.getElem_take, List.getElem_drop]
    · intro k
      have hkLt : k.val < win.querySlice.length := k.isLt
      have hIdxLt : (computeRangesSpec cfg argTbl gateTbl ℓ).2.2.2.2.2.2.1 + k.val <
          counterSpan (n * 2) sz n := by omega
      change mem (cfg.mBase +
        (computeRangesSpec cfg argTbl gateTbl ℓ).2.2.2.2.2.2.1 + k.val) = win.querySlice[k.val]
      rw [hMBaseEq, Nat.add_assoc, hMBase ⟨_, hIdxLt⟩]
      have hWinQ : win.querySlice[k.val] =
          if ha : max win.first (R * (2 * n - 1) * 6 + R * n) + k.val -
              (R * (2 * n - 1) * 6 + R * n) < counterSpan (n * 2) sz n then
            ν ((counterIndex (n * 2) sz n).symm ⟨_, ha⟩)
          else 0 := by
        simp only [win, freeWindowForLane, List.getElem_map, List.getElem_range]
      have hSubEq : max win.first (R * (2 * n - 1) * 6 + R * n) + k.val -
          (R * (2 * n - 1) * 6 + R * n) =
          (computeRangesSpec cfg argTbl gateTbl ℓ).2.2.2.2.2.2.1 + k.val := by
        rw [hQOff]; omega
      rw [hWinQ]
      simp only [hSubEq, dite_eq_left hIdxLt]
    · omega
    · omega
    · change cfg.mBase +
        (computeRangesSpec cfg argTbl gateTbl ℓ).2.2.2.2.2.2.1 + win.querySlice.length ≤ out0
      rw [hMBaseEq]; omega
    · intro x hx
      have hx' := List.mem_of_mem_drop (List.mem_of_mem_take hx)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx'
      exact hFitVals e he
    · intro x hx
      have hx' := List.mem_of_mem_drop (List.mem_of_mem_take hx)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx'
      exact hFitVals e he
    · intro x hx
      simp only [win, freeWindowForLane, List.mem_map, List.mem_range] at hx
      obtain ⟨k, _, rfl⟩ := hx
      split
      · rename_i hk; exact hFitNu ⟨_, hk⟩
      · exact hFit2H.of_le (Nat.zero_le _)
  · rw [ite_eq_right hCur]
    exact WriteLocalJobLane.SeedSpec.mkNone (Nat.pos_of_ne_zero hCur)

/-- `LocalDirectoryGather.jobSeg` produces the exact `orbitLocalJobSegments` record when fed the
halo entries from `orbitHaloEntry`, half-arc entries from `levelArcEntry`, and directory/payload
slices of `dir`. -/
theorem jobSeg_eq_orbitLocalJobSegments
    {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} [IndexedTables T]
    (v : T.Valid) (eD : D ≃ Fin (Fintype.card D))
    {r depth : ℕ} {hhigh : 2 ≤ T.inputLanes r depth}
    {N : (paddedButterflyLevel (h := T.inputLanes r depth) hhigh T.degree).Network K}
    {I : Type} {F : I → Level (T.outputBases depth (T.inputLanes r depth)) T.degree r}
    {M : (i : I) → (F i).Network K}
    {paths : (i : I) → VertexIteration T r depth (paddedButterflyLevel hhigh T.degree) (F i)}
    {dec : SelectionDecoder (T.IterationTape r depth (T.inputLanes r depth)) I}
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Jobs.Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (checker innerProcessor : Desc)
    (Wd root m padded qDir Rc R wc sz low clock kBus mLit : ℕ)
    (startRow : RowAdjacency.Row 115 kBus) (ν : Param (n * 2) sz n →₀ ℕ)
    (lam : List (List Bool))
    (L : Level (T.outputBases depth (T.inputLanes r depth)) T.degree r)
    (c : BitString (guessBitCharge T r depth (T.inputLanes r depth) Wd))
    (dir : DirectoryTape.Rec (T.outputBases depth (T.inputLanes r depth)) T.degree r qDir Rc)
    {digits : ℕ} (claim : Claim (ScalarIndex.size K) digits)
    (gcfg : GatherCfg) (mem : ℕ → ℕ)
    (b : Fin (T.outputBases depth (T.inputLanes r depth))) (s : BitString r)
    (hrEq : gcfg.rVal = r)
    (hPrefEq : gcfg.prefZeros = T.inputLanes r depth - r)
    (hCBMem : ∀ q : Fin (guessBitCharge T r depth (T.inputLanes r depth) Wd),
      mem (gcfg.cBBase + q.val) = (c q).toNat) :
    let outB := T.outputBases depth (T.inputLanes r depth)
    let E := outB * T.degree * 2 ^ r
    let baseObj := orbitLocalJobBase v eD fixed checker innerProcessor Wd root m padded qDir low
      clock kBus wc mLit startRow lam b
    let haloEntries := List.ofFn (orbitHaloEntry v eD hhigh Wd b)
    let recvEntries := List.ofFn (levelArcEntry L b)
    let wps := (orbitLocalJobLane v fixed emit addr sel cmp family alu w n t p pc origStartRow
      adviceV dst checker R wc sz low clock mLit ν lam (b, s)).windowParams
    let dirBits (idx : ℕ) : List Bool :=
      if h : idx < E then List.ofFn (dir.1 ((arcNumber outB T.degree r).symm ⟨idx, h⟩)) else []
    let payBits (idx : ℕ) : List Bool :=
      if h : idx < E then DirectoryTape.slice dir ((arcNumber outB T.degree r).symm ⟨idx, h⟩)
      else []
    LocalDirectoryGather.jobSeg gcfg baseObj haloEntries recvEntries wps
        (CompressorClaimRow.words claim) dirBits payBits mem (hrEq.symm ▸ s) =
      orbitLocalJobSegments v eD fixed emit addr sel cmp family alu w n t p pc origStartRow
        adviceV dst checker innerProcessor Wd root m padded qDir R wc sz low clock kBus mLit
        startRow ν lam c (b, s) (DirectoryTape.recvList L (b, s) dir) claim := by
  subst hrEq
  intro outB E baseObj haloEntries recvEntries wps dirBits payBits
  unfold LocalDirectoryGather.jobSeg orbitLocalJobSegments
  dsimp only
  have shift : List.replicate gcfg.prefZeros false ++ List.ofFn s =
      List.ofFn (T.iterationLaneEmbed gcfg.rVal depth s) := by
    rw [hPrefEq]
    exact ((isPrefixZeroEmbed_iterationLaneEmbed T gcfg.rVal depth).2 s).symm
  rw [shift]
  refine congrArg₂ (localJobSegments _ _) ?_ ?_
  · unfold orbitHaloWords
    rw [List.map_ofFn, List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_apply]
    rw [← orbitHaloEntry_eq v eD hhigh Wd b s i]
    exact hCBMem _
  · unfold DirectoryTape.recvList
    rw [List.flatMap_def, List.map_ofFn]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun side => ?_))
    simp only [Function.comp_apply]
    rw [← arcNumber_halfArc_eq_xor L b s side]
    simp only [dirBits, payBits, E, outB, Fin.isLt, dite_true, Fin.eta, Equiv.symm_apply_apply]
    rfl

/-! ### Part 4: Width-invariance of `orbitCompactHead` and `orbitSeedBits`, and block packer -/

mutual

/-- `LocalData.compileWith` depends only on the skeleton `d.skel` and the leaf compiler `f`. -/
private theorem compileWith_congr_skel
    (f g : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (hfg : ∀ p prog, f p prog = g p prog) :
    ∀ (d₁ d₂ : LocalData) (prog : List CompactReg),
      d₁.skel = d₂.skel → d₁.compileWith f prog = d₂.compileWith g prog
  | .shrink _, .shrink _, prog, _ => by simp only [LocalData.compileWith, hfg]
  | .refresh _, .refresh _, prog, _ => by simp only [LocalData.compileWith, hfg]
  | .identity _ _, .identity _ _, prog, _ => by simp only [LocalData.compileWith, hfg]
  | .rekey d₁ r₁, .rekey d₂ r₂, prog, h => by
    simp only [LocalData.skel, LocalData.rekey.injEq] at h
    rcases h with ⟨hd, rfl⟩
    simp only [LocalData.compileWith]
    rw [compileWith_congr_skel (fun p => f (0 :: p)) (fun p => g (0 :: p))
      (fun p => hfg (0 :: p)) d₁ d₂ prog hd]
  | .append u₁ l₁ r₁, .append u₂ l₂ r₂, prog, h => by
    simp only [LocalData.skel, LocalData.append.injEq] at h
    rcases h with ⟨hu, hl, rfl⟩
    have hLen : l₁.length = l₂.length := by
      have := congrArg List.length hl
      simpa only [LocalData.length_skelList] using this
    simp only [LocalData.compileWith, hLen]
    rw [compileWithList_congr_skel f g hfg l₁ l₂ 0 prog hl,
      compileWith_congr_skel (fun p => f (0 :: p)) (fun p => g (0 :: p))
        (fun p => hfg (0 :: p)) u₁ u₂ _ hu]
  | .shrink _, .refresh _, _, h | .shrink _, .identity _ _, _, h
  | .shrink _, .rekey _ _, _, h | .shrink _, .append _ _ _, _, h
  | .refresh _, .shrink _, _, h | .refresh _, .identity _ _, _, h
  | .refresh _, .rekey _ _, _, h | .refresh _, .append _ _ _, _, h
  | .identity _ _, .shrink _, _, h | .identity _ _, .refresh _, _, h
  | .identity _ _, .rekey _ _, _, h | .identity _ _, .append _ _ _, _, h
  | .rekey _ _, .shrink _, _, h | .rekey _ _, .refresh _, _, h
  | .rekey _ _, .identity _ _, _, h | .rekey _ _, .append _ _ _, _, h
  | .append _ _ _, .shrink _, _, h | .append _ _ _, .refresh _, _, h
  | .append _ _ _, .identity _ _, _, h | .append _ _ _, .rekey _ _, _, h => by
    simp [LocalData.skel] at h

private theorem compileWithList_congr_skel
    (f g : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (hfg : ∀ p prog, f p prog = g p prog) :
    ∀ (a b : List LocalData) (i : ℕ) (p0 : List CompactReg),
      LocalData.skelList a = LocalData.skelList b →
      LocalData.compileWithList f a i p0 = LocalData.compileWithList g b i p0
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hab => by simp [LocalData.skelList] at hab
  | _ :: _, [], _, _, hab => by simp [LocalData.skelList] at hab
  | a₀ :: as, b₀ :: bs, i, p0, hab => by
    simp only [LocalData.skelList, List.cons.injEq] at hab
    simp only [LocalData.compileWithList]
    have h1 := compileWith_congr_skel (fun p => f ((i + 1) :: p)) (fun p => g ((i + 1) :: p))
      (fun p => hfg ((i + 1) :: p)) a₀ b₀ p0 hab.1
    rw [h1]
    have h2 := compileWithList_congr_skel f g hfg as bs (i + 1)
      (b₀.compileWith (fun p => g ((i + 1) :: p)) p0).2 hab.2
    rw [h2]

end

-- Two enumerations assigning the same ordinal to every owner also agree on lookup.
private theorem owner_cases {α : Type} {m n : ℕ} {p : α ≃ Fin m} {q : α ≃ Fin n}
    (same : ∀ x, (p x).val = (q x).val) (i : ℕ) :
    (∃ (hi : i < m) (hj : i < n), p.symm ⟨i, hi⟩ = q.symm ⟨i, hj⟩) ∨
      (¬ i < m ∧ ¬ i < n) := by
  have len : m = n := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (p.symm.trans q)
  subst n
  have eq : p = q := Equiv.ext fun x => Fin.ext (same x)
  subst q
  by_cases hi : i < m
  · exact .inl ⟨hi, hi, rfl⟩
  · exact .inr ⟨hi, hi⟩

private theorem compileShrinksLeafAt_eq_of_pair {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    (T : BlockTables K D) [IndexedGrid T.grid] {port suffix : ℕ} :
    ∀ {js : List ℕ} {n : ℕ}
      {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
      {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
      {hist : ShrinkVertexHistory port suffix js A C}
      {N₁ N₂ : A.Network K} {M₁ M₂ : C.Network K}
      {w₁ w₂ : PayloadTape (guessRows port suffix js n)}
      (sel₁ : SelectedShrinks T.grid port suffix hist N₁ M₁ w₁)
      (sel₂ : SelectedShrinks T.grid port suffix hist N₂ M₂ w₂)
      (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) (ord : AddrOrder old)
      (v : NumberedPosition (beforeRefresh js n) (port + suffix))
      (wMap : ℕ → ℕ → ℕ) (rMap : Fin (guessRows port suffix js n) → Fin 8 → ℕ)
      (p : List ℕ) (prog : List CompactReg),
      compileShrinksLeafAt T sel₁ old ord v wMap rMap p prog =
        compileShrinksLeafAt T sel₂ old ord v wMap rMap p prog
  | [], _, _, _, .nil _, _, _, _, _, _, _, .nil .., .nil .., _, _, _, _, _, _, _ => rfl
  | _ :: _, _, _, _, .cons stp _, _, _, _, _, _, _,
      .cons _ _ _ _ _ later₁, .cons _ _ _ _ _ later₂, old, ord, v, wMap, rMap, p, prog => by
    cases p with
    | nil => rfl
    | cons i q =>
      cases i with
      | zero =>
        exact compileShrinksLeafAt_eq_of_pair T later₁ later₂ _ _ v _ _ q prog
      | succ i =>
        classical
        rw [compileShrinksLeafAt_cons_succ, compileShrinksLeafAt_cons_succ]
        have hM := (later₁.bundle_pair (laneOrders canonicalOrders) later₂
          (stp.terminalRecords old)
          (stp.addrOrder ((laneOrders canonicalOrders).shrink stp) ord) v
          (later₁.indexBank _ v) (later₂.indexBank _ v)).1
        rcases owner_cases hM.owners i with ⟨hi, hi2, hOwn⟩ | ⟨hi, hi2⟩
        · rw [dite_eq_left hi, dite_eq_left hi2, hOwn]
        · rw [dite_eq_right hi, dite_eq_right hi2]

private theorem compileBlocksLeafAt_eq_of_pair {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    [DecidableEq D] (T : BlockTables K D) [IndexedTables T]
    (v : T.Valid) (eD : D ≃ Fin (Fintype.card D)) {r : ℕ} :
    ∀ {t n : ℕ} {A : Level n T.degree (T.inputLanes r t)}
      {F : Level (T.outputBases t n) T.degree r}
      {history : VertexIteration T r t A F}
      {N₁ N₂ : A.Network K} {M₁ M₂ : F.Network K} {tp₁ tp₂ : T.IterationTape r t n}
      (sel₁ : SelectedBlocks v r history N₁ M₁ tp₁)
      (sel₂ : SelectedBlocks v r history N₂ M₂ tp₂),
      sel₁.AllFollowGrid → sel₂.AllFollowGrid →
      (t = 0 → ∀ a, N₁.width a = N₂.width a) →
      ∀ (old : RecordFamily (NumberedPosition n (T.inputLanes r t))) (ord : AddrOrder old)
      (x : NumberedPosition (T.outputBases t n) r)
      (qMap : T.HaloQuantity r t n → ℕ) (p : List ℕ) (prog : List CompactReg),
      compileBlocksLeafAt T v eD sel₁ old ord x qMap p prog =
        compileBlocksLeafAt T v eD sel₂ old ord x qMap p prog
  | 0, _, _, _, _, _, _, _, _, _, _, .nil .., .nil .., _, _, hW, _, _, _, _, _, _ => by
    simp only [compileBlocksLeafAt, hW rfl]
  | k + 1, _, _, _, _, _, _, _, _, _, _,
      .cons (block := block) _ _ shrinking₁ later₁,
      .cons _ _ shrinking₂ later₂, hg₁, hg₂, _, old, ord, x, qMap, p, prog => by
    cases p with
    | nil =>
      rw [compileBlocksLeafAt_cons_nil, compileBlocksLeafAt_cons_nil]
    | cons i q =>
      cases i with
      | zero =>
        cases k with
        | zero =>
          rw [compileBlocksLeafAt_cons_zero_zero, compileBlocksLeafAt_cons_zero_zero]
        | succ k =>
          rw [compileBlocksLeafAt_cons_zero_succ, compileBlocksLeafAt_cons_zero_succ]
          exact compileBlocksLeafAt_eq_of_pair T v eD later₁ later₂ hg₁.2 hg₂.2
            (fun h => by omega) _ _ x _ q prog
      | succ i =>
        classical
        rw [compileBlocksLeafAt_cons_succ, compileBlocksLeafAt_cons_succ]
        rw [ScalarIndex.withBank_eq (later₁.indexBank (block.terminalRecords old) hg₁.2 x),
          ScalarIndex.withBank_eq (later₂.indexBank (block.terminalRecords old) hg₂.2 x)]
        dsimp only
        have hM := (later₁.bundle_pair eD (laneOrders canonicalOrders) later₂ hg₁.2 hg₂.2
          (block.terminalRecords old) (block.addrOrder (laneOrders canonicalOrders) ord) x
          (later₁.indexBank _ hg₁.2 x) (later₂.indexBank _ hg₂.2 x)).1
        rcases owner_cases hM.owners i with ⟨hi, hi2, hOwn⟩ | ⟨hi, hi2⟩
        · rw [dite_eq_left hi, dite_eq_left hi2, hOwn]
          cases q with
          | nil => rfl
          | cons j q' =>
            cases j with
            | zero => rfl
            | succ j =>
              exact compileShrinksLeafAt_eq_of_pair T shrinking₁ shrinking₂ _ _ _ _ _ q' prog
        · rw [dite_eq_right hi, dite_eq_right hi2]

private theorem emitDepartureArc_eq_of_width_eq {K D : Type} [Field K] [Fintype D]
    [DecidableEq D] {T : BlockTables K D} (v : T.Valid) (eD : D ≃ Fin (Fintype.card D))
    {r k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r}
    (hist : VertexIteration T r k L F) {N₁ N₂ : L.Network K}
    (hW : ∀ a, N₁.width a = N₂.width a) (x : Fin (T.outputBases k n) × BitString r)
    (qMap : T.HaloQuantity r k n → ℕ) (d : Fin T.degree) (prog : List CompactReg) :
    hist.emitDepartureArc v eD N₁ x qMap d prog =
      hist.emitDepartureArc v eD N₂ x qMap d prog := by
  cases hist with
  | nil _ => simp only [VertexIteration.emitDepartureArc, hW]
  | cons _ _ => rfl

/-- Both `orbitCompactHead` and `orbitSeedBits` depend on `N` only through `N.width` (and not on
the tensor entries of `N` or `M`), so one static Region-0 table serves every `(source, m)`. -/
theorem orbitCompactHead_and_seedBits_eq_of_width_eq
    {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} [IndexedTables T]
    (v : T.Valid) (eD : D ≃ Fin (Fintype.card D))
    {r depth : ℕ} {hhigh : 2 ≤ T.inputLanes r depth}
    {N₁ N₂ : (paddedButterflyLevel (h := T.inputLanes r depth) hhigh T.degree).Network K}
    (hW : ∀ a, N₁.width a = N₂.width a)
    {I : Type} {F : I → Level (T.outputBases depth (T.inputLanes r depth)) T.degree r}
    {M₁ M₂ : (i : I) → (F i).Network K}
    {paths : (i : I) → VertexIteration T r depth (paddedButterflyLevel hhigh T.degree) (F i)}
    {dec : SelectionDecoder (T.IterationTape r depth (T.inputLanes r depth)) I}
    (fixed₁ : ∀ i, (paths i).MatchesGridWords T v N₁ (M₁ i) (dec.write i))
    (fixed₂ : ∀ i, (paths i).MatchesGridWords T v N₂ (M₂ i) (dec.write i)) (Wd : ℕ) :
    (∀ lam b, orbitCompactHead v eD fixed₁ Wd lam b = orbitCompactHead v eD fixed₂ Wd lam b) ∧
    (∀ b l, orbitSeedBits canonicalOrders v fixed₁ b l =
      orbitSeedBits canonicalOrders v fixed₂ b l) := by
  constructor
  · intro lam b
    unfold orbitCompactHead
    by_cases h : ∃ j, (paths j).layouts = lam
    · rw [dite_eq_left h, dite_eq_left h]
      set j₀ := h.choose
      set x₀ : Fin (T.outputBases depth (T.inputLanes r depth)) × BitString r := (b, 0)
      have hQ : (paths j₀).compileQuantities v eD N₁ Wd x₀ =
          (paths j₀).compileQuantities v eD N₂ Wd x₀ := by
        unfold VertexIteration.compileQuantities
        suffices ∀ qs prog qMap,
            (paths j₀).compileQuantityList v eD N₁ Wd x₀ qs prog qMap =
              (paths j₀).compileQuantityList v eD N₂ Wd x₀ qs prog qMap from this _ _ _
        intro qs
        induction qs with
        | nil => intro _ _; rfl
        | cons q qs ih =>
          intro prog qMap
          simp only [VertexIteration.compileQuantityList, VertexIteration.emitQuantity,
            widthNum, funext hW]
          exact ih _ _
      -- The skeleton and leaf compiler agree when supplied the same quantity program.
      have hSkel : ((decodedSelection v fixed₁ j₀).extract (laneOrders canonicalOrders) x₀
            (decodedBank v fixed₁ j₀ x₀)).skel =
          ((decodedSelection v fixed₂ j₀).extract (laneOrders canonicalOrders) x₀
            (decodedBank v fixed₂ j₀ x₀)).skel :=
        ((decodedSelection v fixed₁ j₀).bundle_pair eD (laneOrders canonicalOrders)
          (decodedSelection v fixed₂ j₀) (decodedSelection_allFollowGrid v fixed₁ j₀)
          (decodedSelection_allFollowGrid v fixed₂ j₀) (RecordFamily.original _)
          (AddrOrder.original _) x₀ (decodedBank v fixed₁ j₀ x₀)
          (decodedBank v fixed₂ j₀ x₀)).1.skel
      have hLeaf := compileBlocksLeafAt_eq_of_pair T v eD (decodedSelection v fixed₁ j₀)
        (decodedSelection v fixed₂ j₀) (decodedSelection_allFollowGrid v fixed₁ j₀)
        (decodedSelection_allFollowGrid v fixed₂ j₀) (fun _ => hW) (RecordFamily.original _)
        (AddrOrder.original _) x₀ ((paths j₀).compileQuantities v eD N₂ Wd x₀).2
      have hResL := compileWith_congr_skel _ _ hLeaf _ _
        ((paths j₀).compileQuantities v eD N₂ Wd x₀).1 hSkel
      dsimp only
      rw [hQ, hResL]
      simp only [VertexIteration.appendDepartureWidths,
        emitDepartureArc_eq_of_width_eq v eD (paths j₀) hW]
    · rw [dite_eq_right h, dite_eq_right h]
  · intro b l
    unfold orbitSeedBits
    have hTab : orbitOwnerTable canonicalOrders v fixed₁ b =
        orbitOwnerTable canonicalOrders v fixed₂ b := by
      unfold orbitOwnerTable
      apply layoutTable_congr
      intro j
      rw [orbitOwnerRow_eq, orbitOwnerRow_eq]
      apply congrArg (List.map ownerSeed)
      exact ownerList_eq_of_layouts v (laneOrders canonicalOrders) rfl
        (decodedSelection v fixed₁ j) (decodedSelection v fixed₂ j)
        (decodedSelection_allFollowGrid v fixed₁ j)
        (decodedSelection_allFollowGrid v fixed₂ j) (b, 0)
    rw [hTab]

/-! ### Generic contiguous block packer for Region-0 static tables -/

/-- Pack address-dependent word blocks contiguously starting at `cur`, passing each block its own
start address and returning `(ptrs, flatWords)`. -/
def packLayouts : ℕ → List (ℕ → List ℕ) → List ℕ × List ℕ
  | _, [] => ([], [])
  | cur, f :: fs =>
    let blk := f cur
    let res := packLayouts (cur + blk.length) fs
    (cur :: res.1, blk ++ res.2)

theorem packLayouts_ptrs_length (cur : ℕ) (fs : List (ℕ → List ℕ)) :
    (packLayouts cur fs).1.length = fs.length := by
  induction fs generalizing cur with
  | nil => rfl
  | cons f fs ih => simp only [packLayouts, List.length_cons, ih]

private theorem packLayouts_ptr_bounds (cur : ℕ) (fs : List (ℕ → List ℕ))
    {i : ℕ} (hi : i < fs.length) :
    let p := (packLayouts cur fs).1[i]'(by rw [packLayouts_ptrs_length]; exact hi)
    cur ≤ p ∧ p + (fs[i] p).length ≤ cur + (packLayouts cur fs).2.length := by
  induction fs generalizing cur i with
  | nil => simp at hi
  | cons f fs ih =>
    cases i with
    | zero =>
      simp only [packLayouts, List.getElem_cons_zero, List.length_append]
      omega
    | succ i =>
      simp only [packLayouts, List.getElem_cons_succ, List.length_append]
      have h := ih (cur + (f cur).length) (i := i) (Nat.lt_of_succ_lt_succ hi)
      dsimp only at h
      omega

theorem packLayouts_ptr_ge (cur : ℕ) (fs : List (ℕ → List ℕ)) {i : ℕ} (hi : i < fs.length) :
    cur ≤ (packLayouts cur fs).1[i]'(by rw [packLayouts_ptrs_length]; exact hi) := by
  exact (packLayouts_ptr_bounds cur fs hi).1

theorem packLayouts_ptr_add_le (cur : ℕ) (fs : List (ℕ → List ℕ)) {i : ℕ} (hi : i < fs.length) :
    let p := (packLayouts cur fs).1[i]'(by rw [packLayouts_ptrs_length]; exact hi)
    p + (fs[i] p).length ≤ cur + (packLayouts cur fs).2.length := by
  exact (packLayouts_ptr_bounds cur fs hi).2

theorem packLayouts_read (mem : ℕ → ℕ) (cur : ℕ) (fs : List (ℕ → List ℕ))
    (hRead : ∀ k (hk : k < (packLayouts cur fs).2.length),
      mem (cur + k) = (packLayouts cur fs).2[k]) :
    ∀ {i : ℕ} (hi : i < fs.length),
      let p := (packLayouts cur fs).1[i]'(by rw [packLayouts_ptrs_length]; exact hi)
      ∀ {j : ℕ} (hj : j < (fs[i] p).length), mem (p + j) = (fs[i] p)[j] := by
  induction fs generalizing cur with
  | nil => simp
  | cons f fs ih =>
    have h : WordRAM.Block.HoldsList cur
        (f cur ++ (packLayouts (cur + (f cur).length) fs).2) mem := fun j => hRead j.val j.isLt
    obtain ⟨head, tail⟩ := WordRAM.Block.holdsList_append_iff.mp h
    intro i hi
    cases i with
    | zero => exact fun {_} hj => head.get _ hj
    | succ i => exact ih _ tail.get (Nat.lt_of_succ_lt_succ hi)

theorem packLayouts_words_length_le (cur : ℕ) (fs : List (ℕ → List ℕ)) (B : ℕ)
    (hB : ∀ f ∈ fs, ∀ c, (f c).length ≤ B) :
    (packLayouts cur fs).2.length ≤ fs.length * B := by
  induction fs generalizing cur with
  | nil => simp [packLayouts]
  | cons f fs ih =>
    simp only [packLayouts, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := hB f (List.mem_cons_self) cur
    have h2 := ih (cur + (f cur).length) (fun g hg => hB g (List.mem_cons_of_mem f hg))
    omega

theorem packLayouts_mem_words {cur : ℕ} {fs : List (ℕ → List ℕ)} {x : ℕ}
    (hx : x ∈ (packLayouts cur fs).2) : ∃ (i : ℕ) (hi : i < fs.length),
      let p := (packLayouts cur fs).1[i]'(by rw [packLayouts_ptrs_length]; exact hi)
      x ∈ fs[i] p := by
  induction fs generalizing cur with
  | nil => simp [packLayouts] at hx
  | cons f fs ih =>
    simp only [packLayouts, List.mem_append] at hx
    rcases hx with h1 | h2
    · exact ⟨0, Nat.succ_pos _, h1⟩
    · obtain ⟨i, hi, hmem⟩ := ih h2
      exact ⟨i + 1, Nat.succ_lt_succ hi, hmem⟩

/-- Address-independent blocks are layouts that ignore their assigned start address. -/
def packBlocks (cur : ℕ) (bs : List (List ℕ)) : List ℕ × List ℕ :=
  packLayouts cur (bs.map fun b _ => b)

theorem packBlocks_ptrs_length (cur : ℕ) (bs : List (List ℕ)) :
    (packBlocks cur bs).1.length = bs.length := by
  rw [packBlocks, packLayouts_ptrs_length, List.length_map]

private theorem packBlocks_words (cur : ℕ) (bs : List (List ℕ)) :
    (packBlocks cur bs).2 = bs.flatten := by
  induction bs generalizing cur with
  | nil => rfl
  | cons b bs ih => exact congrArg (b ++ ·) (ih (cur + b.length))

theorem packBlocks_words_length (cur : ℕ) (bs : List (List ℕ)) :
    (packBlocks cur bs).2.length = (bs.map List.length).sum := by
  rw [packBlocks_words, List.length_flatten]

theorem packBlocks_ptr_ge (cur : ℕ) (bs : List (List ℕ)) {i : ℕ} (hi : i < bs.length) :
    cur ≤ (packBlocks cur bs).1[i]'(by rw [packBlocks_ptrs_length]; exact hi) := by
  exact packLayouts_ptr_ge cur (bs.map fun b _ => b) (i := i) (by simpa using hi)

theorem packBlocks_ptr_add_le (cur : ℕ) (bs : List (List ℕ)) {i : ℕ} (hi : i < bs.length) :
    (packBlocks cur bs).1[i]'(by rw [packBlocks_ptrs_length]; exact hi) + bs[i].length ≤
      cur + (packBlocks cur bs).2.length := by
  have h := packLayouts_ptr_add_le cur (bs.map fun b _ => b) (i := i) (by simpa using hi)
  rw [List.getElem_map] at h
  exact h

theorem packBlocks_read (mem : ℕ → ℕ) (cur : ℕ) (bs : List (List ℕ))
    (hRead : ∀ k (hk : k < (packBlocks cur bs).2.length),
      mem (cur + k) = (packBlocks cur bs).2[k]) :
    ∀ {i : ℕ} (hi : i < bs.length) {j : ℕ} (hj : j < bs[i].length),
      mem ((packBlocks cur bs).1[i]'(by rw [packBlocks_ptrs_length]; exact hi) + j) = bs[i][j] := by
  intro i hi j
  have h := packLayouts_read mem cur (bs.map fun b _ => b) hRead
    (i := i) (by simpa using hi) (j := j)
  rw [List.getElem_map] at h
  exact h

theorem packBlocks_mem_words {cur : ℕ} {bs : List (List ℕ)} {x : ℕ} :
    x ∈ (packBlocks cur bs).2 ↔ ∃ b ∈ bs, x ∈ b := by
  rw [packBlocks_words, List.mem_flatten]

/-! ### Per-layout `BaseEntry` and blob serializer -/

/-- The 4 variable-size word blobs of a single base `b` (`baseTag`, `seedTbl`, `haloTbl`,
`recvTbl`). -/
def baseBlobs (baseObj : LocalJobBase) (seeds : List (ℕ × ℕ)) (halos : List (ℕ × ℕ × ℕ))
    (recvs : List (ℕ × ℕ)) : List (List ℕ) :=
  [boolWords (tagged (Cslib.Encoding.delimit (eLocalJobBase baseObj))),
   pairWords seeds,
   tripleWords halos,
   pairWords recvs]

/-- Pack one layout's `outB` 7-word `BaseEntry` headers followed by all `4 * outB` per-base blobs
starting at `baseTbl0`. -/
def packOneLayout {outB : ℕ} (baseTbl0 : ℕ)
    (baseObjs : Fin outB → LocalJobBase)
    (seeds : Fin outB → List (ℕ × ℕ))
    (halos : Fin outB → List (ℕ × ℕ × ℕ))
    (recvs : Fin outB → List (ℕ × ℕ)) :
    (Fin outB → BaseEntry) × List ℕ :=
  let allBlobs : List (List ℕ) :=
    (List.finRange outB).flatMap fun b => baseBlobs (baseObjs b) (seeds b) (halos b) (recvs b)
  let packed := packBlocks (baseTbl0 + 7 * outB) allBlobs
  let entries (b : Fin outB) : BaseEntry :=
    { baseTagPtr := packed.1[4 * b.val]?.getD 0
      baseTagLen := (tagged (Cslib.Encoding.delimit (eLocalJobBase (baseObjs b)))).length
      seedTblPtr := packed.1[4 * b.val + 1]?.getD 0
      seedCount := (seeds b).length
      haloTblPtr := packed.1[4 * b.val + 2]?.getD 0
      haloLen := (halos b).length
      recvTblPtr := packed.1[4 * b.val + 3]?.getD 0 }
  let hdrWords : List ℕ := ((List.finRange outB).flatMap fun b => (entries b).toList)
  (entries, hdrWords ++ packed.2)

private theorem flatMap_fixed_length {α : Type*} {n c : ℕ} (f : Fin n → List α)
    (hc : ∀ b, (f b).length = c) : ((List.finRange n).flatMap f).length = c * n := by
  rw [List.length_flatMap_of_forall_length_eq (fun x _ => hc x), List.length_finRange, Nat.mul_comm]

private theorem flatMap_fixed_getElem {α : Type*} {n c : ℕ} (f : Fin n → List α)
    (hc : ∀ b, (f b).length = c) (b : Fin n) (j : Fin c) :
    ((List.finRange n).flatMap f)[c * b.val + j.val]'(by
      rw [flatMap_fixed_length f hc]
      exact (Nat.add_lt_add_left j.isLt _).trans_le
        ((Nat.mul_succ c b.val).symm.le.trans (Nat.mul_le_mul_left c b.isLt))) =
      (f b)[j.val]'(by rw [hc b]; exact j.isLt) := by
  have hb : b.val < (List.finRange n).length := by simp
  have h := List.getElem?_flatMap_mul_add (List.finRange n) f c (fun x _ => hc x) hb j.isLt
  rw [Nat.mul_comm b.val c, List.getElem_finRange] at h
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
  simpa only [Fin.cast_mk, Fin.eta] using h

-- The serializer indexes its pointer list with a default. An in-range block always
-- uses its real pointer, both for reading and for bounding the end of the block.
private theorem packBlocks_holdsList {cur : ℕ} {bs : List (List ℕ)} {mem : ℕ → ℕ}
    (h : WordRAM.Block.HoldsList cur (packBlocks cur bs).2 mem) {i : ℕ} (hi : i < bs.length) :
    WordRAM.Block.HoldsList ((packBlocks cur bs).1[i]?.getD 0) bs[i] mem := by
  rw [List.getElem?_eq_getElem (by rw [packBlocks_ptrs_length]; exact hi), Option.getD_some]
  exact fun j => packBlocks_read mem cur bs h.get hi j.isLt

private theorem packBlocks_end (cur : ℕ) (bs : List (List ℕ)) {i : ℕ} (hi : i < bs.length) :
    (packBlocks cur bs).1[i]?.getD 0 + bs[i].length ≤ cur + (packBlocks cur bs).2.length := by
  rw [List.getElem?_eq_getElem (by rw [packBlocks_ptrs_length]; exact hi), Option.getD_some]
  exact packBlocks_ptr_add_le cur bs hi

private theorem packedRow_end {n c : ℕ} (cur : ℕ) (f : Fin n → List (List ℕ))
    (hc : ∀ b, (f b).length = c) (b : Fin n) (k : Fin c) :
    let blocks := packBlocks cur ((List.finRange n).flatMap f)
    blocks.1[c * b.val + k.val]?.getD 0 + ((f b)[k.val]'(by rw [hc]; exact k.isLt)).length ≤
      cur + blocks.2.length := by
  rw [← flatMap_fixed_getElem f hc b k]
  exact packBlocks_end cur _ _

/-- Read-back and separation guarantees for `packOneLayout`. -/
theorem packOneLayout_spec {outB : ℕ} (baseTbl0 : ℕ) (mem : ℕ → ℕ)
    (baseObjs : Fin outB → LocalJobBase)
    (seeds : Fin outB → List (ℕ × ℕ))
    (halos : Fin outB → List (ℕ × ℕ × ℕ))
    (recvs : Fin outB → List (ℕ × ℕ))
    (hRead : ∀ k (hk : k < (packOneLayout baseTbl0 baseObjs seeds halos recvs).2.length),
      mem (baseTbl0 + k) = (packOneLayout baseTbl0 baseObjs seeds halos recvs).2[k]) :
    let res := packOneLayout baseTbl0 baseObjs seeds halos recvs
    let entries := res.1
    let endPtr := baseTbl0 + res.2.length
    (∀ (b : Fin outB) (i : Fin 7),
      mem (baseTbl0 + 7 * b.val + i.val) = (entries b).toList[i.val]!) ∧
    (∀ b : Fin outB,
      MemBits mem (entries b).baseTagPtr
        (tagged (Cslib.Encoding.delimit (eLocalJobBase (baseObjs b)))) ∧
      (∀ i : Fin (seeds b).length,
        mem ((entries b).seedTblPtr + 2 * i.val) = (seeds b)[i.val]!.1 ∧
        mem ((entries b).seedTblPtr + 2 * i.val + 1) = (seeds b)[i.val]!.2) ∧
      (∀ i : Fin (halos b).length,
        let (offset, mask, stride) := (halos b)[i.val]
        mem ((entries b).haloTblPtr + 3 * i.val) = offset ∧
        mem ((entries b).haloTblPtr + 3 * i.val + 1) = mask ∧
        mem ((entries b).haloTblPtr + 3 * i.val + 2) = stride) ∧
      (∀ i : Fin (recvs b).length,
        mem ((entries b).recvTblPtr + 2 * i.val) = (recvs b)[i.val].1 ∧
        mem ((entries b).recvTblPtr + 2 * i.val + 1) = (recvs b)[i.val].2)) ∧
    (baseTbl0 + 7 * outB ≤ endPtr) ∧
    (∀ b : Fin outB,
      (entries b).baseTagPtr + (entries b).baseTagLen ≤ endPtr ∧
      (entries b).seedTblPtr + 2 * (seeds b).length ≤ endPtr ∧
      (entries b).haloTblPtr + 3 * (halos b).length ≤ endPtr ∧
      (entries b).recvTblPtr + 2 * (recvs b).length ≤ endPtr) := by
  intro res entries endPtr
  let row (b : Fin outB) := baseBlobs (baseObjs b) (seeds b) (halos b) (recvs b)
  let packed := packBlocks (baseTbl0 + 7 * outB) ((List.finRange outB).flatMap row)
  let hdr := (List.finRange outB).flatMap fun b => (entries b).toList
  have hHdrLen : hdr.length = 7 * outB := flatMap_fixed_length (c := 7) _ (fun _ => rfl)
  have hEnd : endPtr = baseTbl0 + 7 * outB + packed.2.length := by
    change baseTbl0 + (hdr ++ packed.2).length = _
    rw [List.length_append, hHdrLen, Nat.add_assoc]
  have h : WordRAM.Block.HoldsList baseTbl0 (hdr ++ packed.2) mem := fun i => hRead i.val i.isLt
  rw [WordRAM.Block.holdsList_append_iff, hHdrLen] at h
  obtain ⟨hHead, hBody⟩ := h
  have hc (b) : (row b).length = 4 := rfl
  have hBlob (b : Fin outB) (k : Fin 4) :
      WordRAM.Block.HoldsList (packed.1[4 * b.val + k.val]?.getD 0)
        ((row b)[k.val]'(by rw [hc]; exact k.isLt)) mem := by
    rw [← flatMap_fixed_getElem row hc b k]
    exact packBlocks_holdsList hBody _
  rw [hEnd]
  refine ⟨?_, ?_, Nat.le_add_right _ _, ?_⟩
  · intro b i
    have hk : 7 * b.val + i.val < hdr.length := by
      rw [hHdrLen, Nat.mul_comm 7 outB]
      exact Nat.mul_add_lt_mul_of_lt_of_lt b.isLt i.isLt
    rw [Nat.add_assoc, hHead.get _ hk,
      flatMap_fixed_getElem (c := 7) (fun b => (entries b).toList) (fun _ => rfl) b i,
      List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [BaseEntry.toList]),
      Option.getD_some]
  · intro b
    refine ⟨memBits_of_read _ _ _ (hBlob b 0).get, ?_,
      tripleWords_read _ _ _ (hBlob b 2).get, pairWords_read _ _ _ (hBlob b 3).get⟩
    intro i
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
    exact pairWords_read mem (entries b).seedTblPtr (seeds b) (hBlob b 1).get i
  · intro b
    have ends := packedRow_end (c := 4) (baseTbl0 + 7 * outB) row (fun _ => rfl) b
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := ends 0
      change (entries b).baseTagPtr + (boolWords (tagged (Cslib.Encoding.delimit
        (eLocalJobBase (baseObjs b))))).length ≤ _ at h
      rw [boolWords, List.length_map] at h
      exact h
    · rw [← pairWords_length]
      exact ends 1
    · rw [← tripleWords_length]
      exact ends 2
    · rw [← pairWords_length]
      exact ends 3

private theorem sum_flatMap_nat {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a ls ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem packOneLayout_length {outB : ℕ} (baseTbl0 : ℕ)
    (baseObjs : Fin outB → LocalJobBase)
    (seeds : Fin outB → List (ℕ × ℕ))
    (halos : Fin outB → List (ℕ × ℕ × ℕ))
    (recvs : Fin outB → List (ℕ × ℕ)) :
    (packOneLayout baseTbl0 baseObjs seeds halos recvs).2.length =
      7 * outB +
        ∑ b : Fin outB,
          ((tagged (Cslib.Encoding.delimit (eLocalJobBase (baseObjs b)))).length +
            2 * (seeds b).length + 3 * (halos b).length + 2 * (recvs b).length) := by
  dsimp only [packOneLayout]
  rw [List.length_append, flatMap_fixed_length (c := 7) _ (fun _ => rfl), packBlocks_words_length,
    List.map_flatMap, sum_flatMap_nat, ← Fin.sum_univ_def]
  congr 1
  rw [← List.sum_ofFn]
  congr 1
  rw [List.ofFn_eq_map]
  refine List.map_congr_left fun b _ => ?_
  simp only [baseBlobs, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, boolWords, List.length_map, pairWords_length, tripleWords_length]
  omega

theorem packOneLayout_mem_fits {outB w : ℕ} (baseTbl0 : ℕ)
    (baseObjs : Fin outB → LocalJobBase)
    (seeds : Fin outB → List (ℕ × ℕ))
    (halos : Fin outB → List (ℕ × ℕ × ℕ))
    (recvs : Fin outB → List (ℕ × ℕ))
    (hEnd : Fits w (baseTbl0 + (packOneLayout baseTbl0 baseObjs seeds halos recvs).2.length))
    (hSeeds : ∀ b, ∀ e ∈ seeds b, Fits w e.1 ∧ Fits w e.2)
    (hHalos : ∀ b, ∀ e ∈ halos b,
      let (offset, mask, stride) := e
      Fits w offset ∧ Fits w mask ∧ Fits w stride)
    (hRecvs : ∀ b, ∀ e ∈ recvs b, Fits w e.1 ∧ Fits w e.2)
    (hFit1 : Fits w 1) :
    ∀ x ∈ (packOneLayout baseTbl0 baseObjs seeds halos recvs).2, Fits w x := by
  let row (b : Fin outB) := baseBlobs (baseObjs b) (seeds b) (halos b) (recvs b)
  let packed := packBlocks (baseTbl0 + 7 * outB) ((List.finRange outB).flatMap row)
  let entries := (packOneLayout baseTbl0 baseObjs seeds halos recvs).1
  let hdr := (List.finRange outB).flatMap fun b => (entries b).toList
  have hHdrLen : hdr.length = 7 * outB := flatMap_fixed_length (c := 7) _ (fun _ => rfl)
  change Fits w (baseTbl0 + (hdr ++ packed.2).length) at hEnd
  rw [List.length_append, hHdrLen, ← Nat.add_assoc] at hEnd
  change ∀ x ∈ hdr ++ packed.2, Fits w x
  rw [List.forall_mem_append]
  constructor
  · refine List.forall_mem_flatMap.mpr fun b _ => ?_
    have fits (k : Fin 4) : Fits w (packed.1[4 * b.val + k.val]?.getD 0 +
        ((row b)[k.val]'k.isLt).length) :=
      hEnd.of_le (packedRow_end (c := 4) (baseTbl0 + 7 * outB) row (fun _ => rfl) b k)
    have ptr (k : Fin 4) := (fits k).of_le (Nat.le_add_right _ _)
    have len (k : Fin 4) := (fits k).of_le (Nat.le_add_left _ _)
    simp only [BaseEntry.toList, List.forall_mem_cons, List.not_mem_nil, false_implies,
      forall_const, and_true]
    refine ⟨ptr 0, ?_, ptr 1, ?_, ptr 2, ?_, ptr 3⟩
    · have h := len 0
      change Fits w (boolWords (tagged (Cslib.Encoding.delimit (eLocalJobBase
        (baseObjs b))))).length at h
      rw [boolWords, List.length_map] at h
      exact h
    · have h := len 1
      change Fits w (pairWords (seeds b)).length at h
      rw [pairWords_length] at h
      exact h.of_le (show (seeds b).length ≤ _ by omega)
    · have h := len 2
      change Fits w (tripleWords (halos b)).length at h
      rw [tripleWords_length] at h
      exact h.of_le (show (halos b).length ≤ _ by omega)
  · dsimp only [packed]
    rw [packBlocks_words, List.forall_mem_flatten, List.forall_mem_flatMap]
    intro b _
    simp only [row, baseBlobs, boolWords, pairWords, tripleWords, List.forall_mem_map,
      List.forall_mem_flatMap, List.forall_mem_cons, List.not_mem_nil, false_implies,
      forall_const, and_true]
    exact ⟨fun bit _ => hFit1.of_le (Bool.toNat_le bit), hSeeds b, hHalos b, hRecvs b⟩

/-! ### Full Region-0 static store packer -/

/-- Pure inputs for packing all Region-0 static headers and tables starting at `topPtr`. -/
structure StaticRegionInput where
  topPtr : ℕ
  cABase : ℕ
  kTimesJ : ℕ
  digits : ℕ
  cBBase : ℕ
  guardBits : ℕ
  srcAddr : ℕ
  gLen : ℕ
  dirBase : ℕ
  payBase : ℕ
  widthBase : ℕ
  startBase : ℕ
  eCnt : ℕ
  qDir : ℕ
  Rc : ℕ
  inputBase : ℕ
  outFrame : ℕ
  winBuf : ℕ
  laneBuf : ℕ
  recsBase : ℕ
  arenaBase : ℕ
  outB : ℕ
  twoPowR : ℕ
  rVal : ℕ
  prefZeros : ℕ
  recvCount : ℕ
  claimsSpan : ℕ
  J : ℕ
  Kcard : ℕ
  q : ℕ
  oneCode : ℕ
  bitBase : ℕ
  sdN : ℕ
  uN : ℕ
  seU : ℕ
  wcfgTemplate : WindowCfg
  initTab : List ℕ
  stages : List (ℕ × ℕ)
  scalars : List ℕ
  fieldTbl : List ℕ
  argTbl : List (ℕ × ℕ)
  gateTbl : List (ℕ × ℕ)
  prefBits : List Bool
  pinsBit : List BitFrame.Source
  pinsGuess : List GuessFrame.Pin
  numLayouts : ℕ
  baseObjs : Fin numLayouts → Fin outB → LocalJobBase
  seeds : Fin numLayouts → Fin outB → List (ℕ × ℕ)
  halos : Fin numLayouts → Fin outB → List (ℕ × ℕ × ℕ)
  recvs : Fin numLayouts → Fin outB → List (ℕ × ℕ)

/-- Outputs of packing all Region-0 static headers and tables starting at `inp.topPtr`. -/
structure StaticRegionOutput (inp : StaticRegionInput) where
  tcfg : LocalGuardTail.TailCfg
  acfg : LocalGuardTail.AdmCfg
  gcfg : GatherCfg
  wcfg : WindowCfg
  tallyCfg : FixedClaimFieldTally.TallyCfg
  cartierCfg : FixedCartierEntry.CartierCfg
  pipeWords : List ℕ
  layoutPtrs : Fin inp.numLayouts → ℕ
  baseEntries : Fin inp.numLayouts → Fin inp.outB → BaseEntry
  rawWords : List ℕ

/-- The 9 variable-length Region-0 leaf word blocks. -/
def StaticRegionInput.leafBlocks (inp : StaticRegionInput) : List (List ℕ) :=
  [inp.initTab, pairWords inp.stages, inp.scalars, inp.fieldTbl,
   pairWords inp.argTbl, pairWords inp.gateTbl, boolWords inp.prefBits,
   bitFrameWords inp.pinsBit, guessFrameWords inp.pinsGuess]

/-- Packed `(ptrs, flatWords)` for the 9 Region-0 leaf blocks starting at `topPtr + 95`. -/
def StaticRegionInput.leafPacked (inp : StaticRegionInput) : List ℕ × List ℕ :=
  packBlocks (inp.topPtr + 95) inp.leafBlocks

/-- Start address of the `numLayouts`-word `layoutTbl`. -/
def StaticRegionInput.layoutTblPtr (inp : StaticRegionInput) : ℕ :=
  inp.topPtr + 95 + inp.leafPacked.2.length

/-- Start address of the per-layout `BaseEntry` and blob region. -/
def StaticRegionInput.allLayoutsPtr (inp : StaticRegionInput) : ℕ :=
  inp.layoutTblPtr + inp.numLayouts

/-- Address-dependent layout serializer list for `packLayouts`. -/
def StaticRegionInput.layoutFns (inp : StaticRegionInput) : List (ℕ → List ℕ) :=
  List.ofFn fun lam : Fin inp.numLayouts =>
    fun p => (packOneLayout p (inp.baseObjs lam) (inp.seeds lam) (inp.halos lam) (inp.recvs lam)).2

/-- Packed `(layoutPtrs, allLayoutWords)` for all `numLayouts` layouts. -/
def StaticRegionInput.layoutsPacked (inp : StaticRegionInput) : List ℕ × List ℕ :=
  packLayouts inp.allLayoutsPtr inp.layoutFns

/-- Packed `TailCfg` for `inp`. -/
@[expose] def StaticRegionInput.tcfg (inp : StaticRegionInput) : LocalGuardTail.TailCfg :=
  { cABase := inp.cABase
    kTimesJ := inp.kTimesJ
    digits := inp.digits
    cBBase := inp.cBBase
    guardBits := inp.guardBits
    admCfgPtr := inp.topPtr + 12
    gatherHdr := inp.topPtr + 25
    recsBase := inp.recsBase
    recsEnd := inp.recsBase + 12 * inp.J
    J := inp.J
    tallyCfgPtr := inp.topPtr + 68
    cartierCfgPtr := inp.topPtr + 77 }

/-- Packed `AdmCfg` for `inp`. -/
@[expose] def StaticRegionInput.acfg (inp : StaticRegionInput) : LocalGuardTail.AdmCfg :=
  { cBBase := inp.cBBase
    srcAddr := inp.srcAddr
    gLen := inp.gLen
    initTab := inp.leafPacked.1[0]?.getD 0
    stageTab := inp.leafPacked.1[1]?.getD 0
    stageCnt := inp.stages.length
    dirBase := inp.dirBase
    payBase := inp.payBase
    widthBase := inp.widthBase
    startBase := inp.startBase
    eCnt := inp.eCnt
    qDir := inp.qDir
    Rc := inp.Rc }

/-- Packed `GatherCfg` for `inp`. -/
@[expose] def StaticRegionInput.gcfg (inp : StaticRegionInput) : GatherCfg :=
  { cABase := inp.cABase
    cBBase := inp.cBBase
    dirBase := inp.dirBase
    payBase := inp.payBase
    widthArr := inp.widthBase
    startArr := inp.startBase
    inputBase := inp.inputBase
    winCfgBase := inp.topPtr + 48
    outFrame := inp.outFrame
    winBuf := inp.winBuf
    laneBuf := inp.laneBuf
    midPtr := inp.topPtr + 90
    postPtr := inp.topPtr + 92
    recsBase := inp.recsBase
    arenaBase := inp.arenaBase
    layoutTblPtr := inp.layoutTblPtr
    outB := inp.outB
    twoPowR := inp.twoPowR
    rVal := inp.rVal
    prefZeros := inp.prefZeros
    qDir := inp.qDir
    recvCount := inp.recvCount
    claimsSpan := inp.claimsSpan }

/-- Packed `WindowCfg` for `inp`. -/
@[expose] def StaticRegionInput.wcfg (inp : StaticRegionInput) : WindowCfg :=
  { inp.wcfgTemplate with
    argTblPtr := inp.leafPacked.1[4]?.getD 0
    gateTblPtr := inp.leafPacked.1[5]?.getD 0
    winConstPtr := inp.leafPacked.1[6]?.getD 0
    winConstLen := inp.prefBits.length }

/-- The scalar block follows the fixed header, initialization words and stage table. -/
@[expose] def scalarBlockStart (top : ℕ) (init : List ℕ) (stages : List (ℕ × ℕ)) : ℕ :=
  top + 95 + init.length + (pairWords stages).length

/-- The matrix scan header occupies the scalar block of the same packed region. -/
@[expose] def StaticRegionInput.scanBase (inp : StaticRegionInput) :=
  scalarBlockStart inp.topPtr inp.initTab inp.stages

/-- Packed `TallyCfg` for `inp`. -/
@[expose] def StaticRegionInput.tallyCfg (inp : StaticRegionInput) :
    FixedClaimFieldTally.TallyCfg :=
  let fieldTblPtr := inp.scanBase + inp.scalars.length
  { cABase := inp.cABase
    J := inp.J
    K := inp.Kcard
    scalarsPtr := inp.scanBase
    powPtr := fieldTblPtr
    mulPtr := fieldTblPtr + inp.q * inp.q
    phiPtr := fieldTblPtr + 2 * (inp.q * inp.q)
    oneCode := inp.oneCode
    q := inp.q }

/-- Packed `CartierCfg` for `inp`. -/
@[expose] def StaticRegionInput.cartierCfg (inp : StaticRegionInput) :
    FixedCartierEntry.CartierCfg :=
  { bitBase := inp.bitBase
    bitTbl := inp.leafPacked.1[7]?.getD 0
    bitLen := inp.pinsBit.length
    guessBase := inp.bitBase + inp.pinsBit.length
    guessTbl := inp.leafPacked.1[8]?.getD 0
    guessLen := inp.pinsGuess.length
    pipeCfg := inp.topPtr + 84 }

/-- Packed 6-word `PipeCfg` block for `inp`. -/
def StaticRegionInput.pipeWords (inp : StaticRegionInput) : List ℕ :=
  let guessBase := inp.bitBase + inp.pinsBit.length
  let nGuess := inp.pinsGuess.length
  [guessBase,
   entryDecodeBase guessBase nGuess,
   inp.sdN,
   entryRawBase guessBase nGuess inp.sdN,
   entryEvalBase guessBase nGuess inp.sdN inp.uN,
   inp.seU]

/-- Packed 95-word fixed header prefix for `inp`. -/
def StaticRegionInput.hdrWords (inp : StaticRegionInput) : List ℕ :=
  inp.tcfg.words ++ inp.acfg.words ++ inp.gcfg.toList ++ inp.wcfg.toList ++ inp.tallyCfg.words ++
    inp.cartierCfg.words ++ inp.pipeWords ++ [1, 0] ++ [1, 0, 0]

/-- Layout table pointer for layout `lam`. -/
def StaticRegionInput.layoutPtrs (inp : StaticRegionInput) (lam : Fin inp.numLayouts) : ℕ :=
  inp.layoutsPacked.1[lam.val]?.getD 0

/-- Per-base 7-word `BaseEntry` headers for layout `lam`. -/
@[expose] def StaticRegionInput.baseEntries (inp : StaticRegionInput) (lam : Fin inp.numLayouts) :
    Fin inp.outB → BaseEntry :=
  (packOneLayout (inp.layoutPtrs lam) (inp.baseObjs lam) (inp.seeds lam) (inp.halos lam)
    (inp.recvs lam)).1

/-- Complete Region-0 raw word list for `inp`. -/
def StaticRegionInput.rawWords (inp : StaticRegionInput) : List ℕ :=
  inp.hdrWords ++ inp.leafPacked.2 ++ inp.layoutsPacked.1 ++ inp.layoutsPacked.2

/-- Assemble the 95-word fixed header prefix, 9 variable leaf tables, `layoutTbl`, and per-layout
`BaseEntry` + blob tables contiguously starting at `inp.topPtr`. -/
@[expose] def packStaticRegion (inp : StaticRegionInput) : StaticRegionOutput inp :=
  ⟨inp.tcfg, inp.acfg, inp.gcfg, inp.wcfg, inp.tallyCfg, inp.cartierCfg, inp.pipeWords,
   inp.layoutPtrs, inp.baseEntries, inp.rawWords⟩

theorem StaticRegionInput.hdrWords_length (inp : StaticRegionInput) :
    inp.hdrWords.length = 95 := by
  simp only [StaticRegionInput.hdrWords, List.length_append, LocalGuardTail.TailCfg.words,
    LocalGuardTail.AdmCfg.words, GatherCfg.toList, WindowCfg.toList,
    FixedClaimFieldTally.TallyCfg.words, FixedCartierEntry.CartierCfg.words,
    StaticRegionInput.pipeWords, List.length_cons, List.length_nil, List.length_ofFn]

private theorem StaticRegionInput.layoutFns_getElem (inp : StaticRegionInput) {i : ℕ}
    (hi : i < inp.layoutFns.length) :
    inp.layoutFns[i]'hi = fun p =>
      (packOneLayout p
        (inp.baseObjs ⟨i, by simpa only [StaticRegionInput.layoutFns, List.length_ofFn] using hi⟩)
        (inp.seeds ⟨i, by simpa only [StaticRegionInput.layoutFns, List.length_ofFn] using hi⟩)
        (inp.halos ⟨i, by simpa only [StaticRegionInput.layoutFns, List.length_ofFn] using hi⟩)
        (inp.recvs
          ⟨i, by simpa only [StaticRegionInput.layoutFns, List.length_ofFn] using hi⟩)).2 :=
  List.getElem_ofFn (h := by simpa only [StaticRegionInput.layoutFns] using hi)

private theorem StaticRegionInput.ptrs_length (inp : StaticRegionInput) :
    inp.layoutsPacked.1.length = inp.numLayouts := by
  rw [layoutsPacked, packLayouts_ptrs_length, layoutFns, List.length_ofFn]

private theorem StaticRegionInput.ptr_eq (inp : StaticRegionInput) (lam : Fin inp.numLayouts) :
    (packLayouts inp.allLayoutsPtr inp.layoutFns).1[lam.val]'(by
      rw [packLayouts_ptrs_length, layoutFns, List.length_ofFn]; exact lam.isLt) =
      inp.layoutPtrs lam := by
  rw [layoutPtrs, List.getElem?_eq_getElem (by rw [inp.ptrs_length]; exact lam.isLt)]
  rfl

private theorem StaticRegionInput.end_eq (inp : StaticRegionInput) :
    inp.topPtr + inp.rawWords.length = inp.allLayoutsPtr + inp.layoutsPacked.2.length := by
  simp only [rawWords, List.length_append, inp.hdrWords_length, inp.ptrs_length,
    allLayoutsPtr, layoutTblPtr, Nat.add_assoc]

private theorem StaticRegionInput.leaf_end (inp : StaticRegionInput) (i : Fin 9) :
    inp.leafPacked.1[i.val]?.getD 0 + (inp.leafBlocks[i.val]'i.isLt).length ≤
      inp.topPtr + inp.rawWords.length := by
  rw [inp.end_eq]
  exact (packBlocks_end (inp.topPtr + 95) inp.leafBlocks (i := i.val) i.isLt).trans
    ((Nat.le_add_right inp.layoutTblPtr inp.numLayouts).trans (Nat.le_add_right ..))

/-- The table immediately after the scalar block fits in the packed region. -/
theorem StaticRegionInput.table_end (inp : StaticRegionInput) :
    inp.scanBase + inp.scalars.length + inp.fieldTbl.length ≤
      inp.topPtr + (packStaticRegion inp).rawWords.length :=
  inp.leaf_end 3

/-- The two square blocks and the linear functional occupy the field table. -/
theorem StaticRegionInput.field_end (inp : StaticRegionInput)
    (h : 2 * (inp.q * inp.q) + inp.q ≤ inp.fieldTbl.length) :
    inp.q + (packStaticRegion inp).tallyCfg.phiPtr ≤
      inp.topPtr + (packStaticRegion inp).rawWords.length := by
  change inp.q + (inp.scanBase + inp.scalars.length + 2 * (inp.q * inp.q)) ≤ _
  exact le_trans (by omega) inp.table_end

private theorem StaticRegionInput.layout_end (inp : StaticRegionInput) (lam : Fin inp.numLayouts) :
    inp.layoutPtrs lam + (packOneLayout (inp.layoutPtrs lam) (inp.baseObjs lam)
      (inp.seeds lam) (inp.halos lam) (inp.recvs lam)).2.length ≤
      inp.topPtr + inp.rawWords.length := by
  have hi : lam.val < inp.layoutFns.length := by rw [layoutFns, List.length_ofFn]; exact lam.isLt
  have h := packLayouts_ptr_add_le inp.allLayoutsPtr inp.layoutFns hi
  dsimp only at h
  rw [inp.ptr_eq lam, inp.layoutFns_getElem hi] at h
  rw [inp.end_eq]
  exact h

/-- Exact length of the packed Region-0 word list. -/
theorem packStaticRegion_length (inp : StaticRegionInput) :
    let out := packStaticRegion inp
    out.rawWords.length =
      95 + inp.initTab.length + 2 * inp.stages.length + inp.scalars.length +
        inp.fieldTbl.length + 2 * inp.argTbl.length + 2 * inp.gateTbl.length +
        inp.prefBits.length + 2 * inp.pinsBit.length + 2 * inp.pinsGuess.length +
        inp.numLayouts +
        ∑ lam : Fin inp.numLayouts,
          (7 * inp.outB +
            ∑ b : Fin inp.outB,
              ((tagged (Cslib.Encoding.delimit (eLocalJobBase (inp.baseObjs lam b)))).length +
                2 * (inp.seeds lam b).length + 3 * (inp.halos lam b).length +
                2 * (inp.recvs lam b).length)) := by
  have hLeaf : inp.leafPacked.2.length =
      inp.initTab.length + 2 * inp.stages.length + inp.scalars.length + inp.fieldTbl.length +
        2 * inp.argTbl.length + 2 * inp.gateTbl.length + inp.prefBits.length +
        2 * inp.pinsBit.length + 2 * inp.pinsGuess.length := by
    rw [StaticRegionInput.leafPacked, packBlocks_words_length, StaticRegionInput.leafBlocks]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      pairWords_length, boolWords, List.length_map, bitFrameWords_length, guessFrameWords_length]
    omega
  have hLWords : inp.layoutsPacked.2.length =
      ∑ lam : Fin inp.numLayouts,
        (7 * inp.outB +
          ∑ b : Fin inp.outB,
            ((tagged (Cslib.Encoding.delimit (eLocalJobBase (inp.baseObjs lam b)))).length +
              2 * (inp.seeds lam b).length + 3 * (inp.halos lam b).length +
              2 * (inp.recvs lam b).length)) := by
    suffices hL : ∀ (cur : ℕ) (fs : List (ℕ → List ℕ)) (lens : List ℕ)
        (hlen : fs.length = lens.length),
        (∀ (i : ℕ) (hi : i < fs.length) c, (fs[i] c).length = lens[i]'(by omega)) →
        (packLayouts cur fs).2.length = lens.sum by
      rw [StaticRegionInput.layoutsPacked, hL inp.allLayoutsPtr inp.layoutFns
        (List.ofFn fun lam : Fin inp.numLayouts =>
          7 * inp.outB +
            ∑ b : Fin inp.outB,
              ((tagged (Cslib.Encoding.delimit (eLocalJobBase (inp.baseObjs lam b)))).length +
                2 * (inp.seeds lam b).length + 3 * (inp.halos lam b).length +
                2 * (inp.recvs lam b).length))
        (by simp [StaticRegionInput.layoutFns])
        (fun i hi c => by
          have h1 := congrFun (inp.layoutFns_getElem hi) c
          rw [h1, List.getElem_ofFn]
          exact packOneLayout_length c _ _ _ _),
        List.sum_ofFn]
    intro cur fs
    induction fs generalizing cur with
    | nil =>
      intro lens hlen _
      cases lens with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons f fs ih =>
      intro lens hlen hEq
      cases lens with
      | nil => simp at hlen
      | cons l ls =>
        simp only [packLayouts, List.length_append, List.sum_cons]
        have h0 := hEq 0 (Nat.succ_pos _) cur
        simp only [List.getElem_cons_zero] at h0
        rw [h0, ih (cur + l) ls (by simpa using hlen)
          (fun i hi c => by simpa using hEq (i + 1) (Nat.succ_lt_succ hi) c)]
  change inp.rawWords.length = _
  rw [StaticRegionInput.rawWords, List.length_append, List.length_append, List.length_append,
    inp.hdrWords_length, hLeaf, inp.ptrs_length, hLWords]
  omega

theorem packStaticRegion_baseTagLen (inp : StaticRegionInput)
    (lam : Fin inp.numLayouts) (b : Fin inp.outB) :
    ((packStaticRegion inp).baseEntries lam b).baseTagLen =
      (tagged (Cslib.Encoding.delimit (eLocalJobBase (inp.baseObjs lam b)))).length := by
  rfl

theorem packStaticRegion_seedCount (inp : StaticRegionInput)
    (lam : Fin inp.numLayouts) (b : Fin inp.outB) :
    ((packStaticRegion inp).baseEntries lam b).seedCount = (inp.seeds lam b).length := by
  rfl

theorem packStaticRegion_haloLen (inp : StaticRegionInput)
    (lam : Fin inp.numLayouts) (b : Fin inp.outB) :
    (inp.halos lam b).length = ((packStaticRegion inp).baseEntries lam b).haloLen := by
  rfl

/-- Zero-pad `rawWords` to fixed length `W_pad` as `List (Fin (2 ^ V))`. -/
@[expose] def padWords (V W_pad : ℕ) (rawWords : List ℕ) (_hLen : rawWords.length ≤ W_pad)
    (hFits : ∀ x ∈ rawWords, Fits V x) : List (Fin (2 ^ V)) :=
  List.ofFn fun i : Fin W_pad =>
    if h : i.val < rawWords.length then
      ⟨rawWords[i.val], hFits _ (List.getElem_mem h)⟩
    else ⟨0, Nat.two_pow_pos V⟩

theorem padWords_length (V W_pad : ℕ) (rawWords : List ℕ) (hLen : rawWords.length ≤ W_pad)
    (hFits : ∀ x ∈ rawWords, Fits V x) :
    (padWords V W_pad rawWords hLen hFits).length = W_pad :=
  List.length_ofFn

theorem padWords_read (V W_pad : ℕ) (rawWords : List ℕ) (hLen : rawWords.length ≤ W_pad)
    (hFits : ∀ x ∈ rawWords, Fits V x) {k : ℕ} (hk : k < rawWords.length) :
    (padWords V W_pad rawWords hLen hFits)[k]'(by rw [padWords_length]; omega) =
      ⟨rawWords[k], hFits _ (List.getElem_mem hk)⟩ := by
  simp only [padWords, List.getElem_ofFn, dite_eq_left hk]

/-- Complete read-back and upper-bound guarantees for `packStaticRegion`. -/
structure StaticRegionRead (inp : StaticRegionInput) (mem : ℕ → ℕ) : Prop where
  tcfgStored : (packStaticRegion inp).tcfg.Stored mem inp.topPtr
  acfgStored : (packStaticRegion inp).acfg.Stored mem (packStaticRegion inp).tcfg.admCfgPtr
  gcfgMem : ∀ i : Fin 23,
    mem ((packStaticRegion inp).tcfg.gatherHdr + i.val) =
      (packStaticRegion inp).gcfg.toList[i.val]!
  wcfgMem : ∀ i : Fin 20,
    mem ((packStaticRegion inp).gcfg.winCfgBase + i.val) =
      (packStaticRegion inp).wcfg.toList[i.val]!
  tallyStored :
    (packStaticRegion inp).tallyCfg.Stored mem (packStaticRegion inp).tcfg.tallyCfgPtr
  cartierStored :
    (packStaticRegion inp).cartierCfg.Stored mem (packStaticRegion inp).tcfg.cartierCfgPtr
  pipeStored : FixedCartierEntry.PipeCfgStored mem (packStaticRegion inp).cartierCfg.pipeCfg
    (packStaticRegion inp).cartierCfg.guessBase inp.pinsGuess.length inp.sdN inp.uN inp.seU
  midMem : MemBits mem (packStaticRegion inp).gcfg.midPtr [true, false]
  postMem : MemBits mem (packStaticRegion inp).gcfg.postPtr [true, false, false]
  initTabMem : ∀ i : Fin inp.initTab.length,
    mem ((packStaticRegion inp).acfg.initTab + i.val) = inp.initTab[i.val]
  stageTabMem : ∀ i : Fin inp.stages.length,
    mem ((packStaticRegion inp).acfg.stageTab + 2 * i.val) = inp.stages[i.val].1 ∧
    mem ((packStaticRegion inp).acfg.stageTab + 2 * i.val + 1) = inp.stages[i.val].2
  scalarsMem : ∀ i : Fin inp.scalars.length,
    mem ((packStaticRegion inp).tallyCfg.scalarsPtr + i.val) = inp.scalars[i.val]
  fieldTblMem : ∀ k (hk : k < inp.fieldTbl.length),
    mem ((packStaticRegion inp).tallyCfg.powPtr + k) = inp.fieldTbl[k]
  argTblMem : ∀ i : Fin inp.argTbl.length,
    mem ((packStaticRegion inp).wcfg.argTblPtr + 2 * i.val) = inp.argTbl[i.val].1 ∧
    mem ((packStaticRegion inp).wcfg.argTblPtr + 2 * i.val + 1) = inp.argTbl[i.val].2
  gateTblMem : ∀ i : Fin inp.gateTbl.length,
    mem ((packStaticRegion inp).wcfg.gateTblPtr + 2 * i.val) = inp.gateTbl[i.val].1 ∧
    mem ((packStaticRegion inp).wcfg.gateTblPtr + 2 * i.val + 1) = inp.gateTbl[i.val].2
  prefMem : MemBits mem (packStaticRegion inp).wcfg.winConstPtr inp.prefBits
  bitTblMem : BitFrame.Loop.Table mem (packStaticRegion inp).cartierCfg.bitTbl inp.pinsBit
  guessTblMem : GuessFrame.Loop.Table mem (packStaticRegion inp).cartierCfg.guessTbl inp.pinsGuess
  layoutTblMem : ∀ lam : Fin inp.numLayouts,
    mem ((packStaticRegion inp).gcfg.layoutTblPtr + lam.val) =
      (packStaticRegion inp).layoutPtrs lam
  layoutBaseMem : ∀ (lam : Fin inp.numLayouts) (b : Fin inp.outB) (i : Fin 7),
    mem ((packStaticRegion inp).layoutPtrs lam + 7 * b.val + i.val) =
      ((packStaticRegion inp).baseEntries lam b).toList[i.val]!
  layoutBaseTagMem : ∀ (lam : Fin inp.numLayouts) (b : Fin inp.outB),
    MemBits mem ((packStaticRegion inp).baseEntries lam b).baseTagPtr
      (tagged (Cslib.Encoding.delimit (eLocalJobBase (inp.baseObjs lam b))))
  layoutSeedsMem : ∀ (lam : Fin inp.numLayouts) (b : Fin inp.outB)
      (i : Fin (inp.seeds lam b).length),
    mem (((packStaticRegion inp).baseEntries lam b).seedTblPtr + 2 * i.val) =
      (inp.seeds lam b)[i.val]!.1 ∧
    mem (((packStaticRegion inp).baseEntries lam b).seedTblPtr + 2 * i.val + 1) =
      (inp.seeds lam b)[i.val]!.2
  layoutHalosMem : ∀ (lam : Fin inp.numLayouts) (b : Fin inp.outB)
      (i : Fin (inp.halos lam b).length),
    let (offset, mask, stride) := (inp.halos lam b)[i.val]
    mem (((packStaticRegion inp).baseEntries lam b).haloTblPtr + 3 * i.val) = offset ∧
    mem (((packStaticRegion inp).baseEntries lam b).haloTblPtr + 3 * i.val + 1) = mask ∧
    mem (((packStaticRegion inp).baseEntries lam b).haloTblPtr + 3 * i.val + 2) = stride
  layoutRecvsMem : ∀ (lam : Fin inp.numLayouts) (b : Fin inp.outB)
      (i : Fin (inp.recvs lam b).length),
    mem (((packStaticRegion inp).baseEntries lam b).recvTblPtr + 2 * i.val) =
      (inp.recvs lam b)[i.val].1 ∧
    mem (((packStaticRegion inp).baseEntries lam b).recvTblPtr + 2 * i.val + 1) =
      (inp.recvs lam b)[i.val].2
  hdrEnd : inp.topPtr + 95 ≤ inp.topPtr + (packStaticRegion inp).rawWords.length
  initTabEnd :
    (packStaticRegion inp).acfg.initTab + inp.initTab.length ≤
      inp.topPtr + (packStaticRegion inp).rawWords.length
  stageTabEnd :
    (packStaticRegion inp).acfg.stageTab + 2 * inp.stages.length ≤
      inp.topPtr + (packStaticRegion inp).rawWords.length
  scalarsEnd :
    (packStaticRegion inp).tallyCfg.scalarsPtr + inp.scalars.length ≤
      inp.topPtr + (packStaticRegion inp).rawWords.length
  fieldTblEnd :
    (packStaticRegion inp).tallyCfg.powPtr + inp.fieldTbl.length ≤
      inp.topPtr + (packStaticRegion inp).rawWords.length
  argTblEnd :
    (packStaticRegion inp).wcfg.argTblPtr + 2 * inp.argTbl.length ≤
      inp.topPtr + (packStaticRegion inp).rawWords.length
  gateTblEnd :
    (packStaticRegion inp).wcfg.gateTblPtr + 2 * inp.gateTbl.length ≤
      inp.topPtr + (packStaticRegion inp).rawWords.length
  prefEnd :
    (packStaticRegion inp).wcfg.winConstPtr + inp.prefBits.length ≤
      inp.topPtr + (packStaticRegion inp).rawWords.length
  bitTblEnd :
    (packStaticRegion inp).cartierCfg.bitTbl + 2 * inp.pinsBit.length ≤
      inp.topPtr + (packStaticRegion inp).rawWords.length
  guessTblEnd :
    (packStaticRegion inp).cartierCfg.guessTbl + 2 * inp.pinsGuess.length ≤
      inp.topPtr + (packStaticRegion inp).rawWords.length
  layoutTblEnd :
    (packStaticRegion inp).gcfg.layoutTblPtr + inp.numLayouts ≤
      inp.topPtr + (packStaticRegion inp).rawWords.length
  layoutEnd : ∀ lam : Fin inp.numLayouts,
    (packStaticRegion inp).layoutPtrs lam + 7 * inp.outB ≤
      inp.topPtr + (packStaticRegion inp).rawWords.length ∧
    ∀ b : Fin inp.outB,
      ((packStaticRegion inp).baseEntries lam b).baseTagPtr +
        ((packStaticRegion inp).baseEntries lam b).baseTagLen ≤
          inp.topPtr + (packStaticRegion inp).rawWords.length ∧
      ((packStaticRegion inp).baseEntries lam b).seedTblPtr +
        2 * (inp.seeds lam b).length ≤
          inp.topPtr + (packStaticRegion inp).rawWords.length ∧
      ((packStaticRegion inp).baseEntries lam b).haloTblPtr +
        3 * (inp.halos lam b).length ≤
          inp.topPtr + (packStaticRegion inp).rawWords.length ∧
      ((packStaticRegion inp).baseEntries lam b).recvTblPtr +
        2 * (inp.recvs lam b).length ≤
          inp.topPtr + (packStaticRegion inp).rawWords.length

/-- Read-back of `packStaticRegion`: if `mem` agrees with `rawWords` on `[topPtr, endPtr)`, then
all 20 static Region-0 structures and tables read back cleanly and lie below `endPtr`. -/
theorem packStaticRegion_read (inp : StaticRegionInput) (mem : ℕ → ℕ)
    (hRead : ∀ k (hk : k < (packStaticRegion inp).rawWords.length),
      mem (inp.topPtr + k) = (packStaticRegion inp).rawWords[k]) :
    StaticRegionRead inp mem := by
  -- The serializer writes the header, leaf data, pointer table and layouts consecutively.
  have whole : WordRAM.Block.HoldsList inp.topPtr inp.rawWords mem :=
    fun i => hRead i.val i.isLt
  simp only [StaticRegionInput.rawWords, WordRAM.Block.holdsList_append_iff, List.length_append,
    inp.hdrWords_length, inp.ptrs_length, ← Nat.add_assoc] at whole
  obtain ⟨⟨⟨header, leaves⟩, pointers⟩, layouts⟩ := whole
  have leaf (i : Fin 9) := packBlocks_holdsList (cur := inp.topPtr + 95) (bs := inp.leafBlocks)
    leaves (i := i.val) i.isLt
  have layoutRead (lam : Fin inp.numLayouts) :
      WordRAM.Block.HoldsList (inp.layoutPtrs lam)
        (packOneLayout (inp.layoutPtrs lam) (inp.baseObjs lam) (inp.seeds lam)
          (inp.halos lam) (inp.recvs lam)).2 mem := by
    have hi : lam.val < inp.layoutFns.length := by
      rw [StaticRegionInput.layoutFns, List.length_ofFn]
      exact lam.isLt
    have h := @packLayouts_read mem inp.allLayoutsPtr inp.layoutFns layouts.get lam.val hi
    dsimp only at h
    rw [inp.ptr_eq lam, inp.layoutFns_getElem hi] at h
    exact fun j => h j.isLt
  have layout (lam : Fin inp.numLayouts) :=
    packOneLayout_spec (inp.layoutPtrs lam) mem (inp.baseObjs lam) (inp.seeds lam)
      (inp.halos lam) (inp.recvs lam) (layoutRead lam).get
  -- Split the header in serialization order. Each block starts where its predecessor ends.
  simp only [StaticRegionInput.hdrWords, List.append_assoc, WordRAM.Block.holdsList_append_iff]
    at header
  obtain ⟨tail, adm, gather, win, tally, cartier, pipe, mid, post⟩ := header
  have readD {ptr : ℕ} {xs : List ℕ} (h : WordRAM.Block.HoldsList ptr xs mem)
      (k : ℕ) (hk : k < xs.length) : mem (ptr + k) = xs.getD k 0 :=
    (h.get k hk).trans (List.getD_eq_getElem _ _ hk).symm
  have readBang {ptr : ℕ} {xs : List ℕ} (h : WordRAM.Block.HoldsList ptr xs mem)
      (k : ℕ) (hk : k < xs.length) : mem (ptr + k) = xs[k]! := by
    rw [h.get k hk, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rfl
  refine
    { tcfgStored := LocalGuardTail.TailCfg.Stored.of_read (readD tail)
      acfgStored := fun i => by
        have h := adm.get i.val (by
          rw [LocalGuardTail.AdmCfg.words, List.length_ofFn]
          exact i.isLt)
        simp only [LocalGuardTail.AdmCfg.words, List.getElem_ofFn] at h
        exact h
      gcfgMem := fun i => readBang gather i.val i.isLt
      wcfgMem := fun i => readBang win i.val i.isLt
      tallyStored := FixedClaimFieldTally.TallyCfg.Stored.of_read (readD tally)
      cartierStored := FixedCartierEntry.CartierCfg.Stored.of_read (readD cartier)
      pipeStored := by
        have p (i : Fin 6) := pipe.get i.val i.isLt
        exact ⟨p 0, p 1, p 2, p 3, p 4, p 5⟩
      midMem := memBits_of_read _ _ _ mid.get
      postMem := memBits_of_read _ _ _ post.get
      initTabMem := fun i => (leaf 0).get i.val i.isLt
      stageTabMem := pairWords_read _ _ _ (leaf 1).get
      scalarsMem := fun i => (leaf 2).get i.val i.isLt
      fieldTblMem := (leaf 3).get
      argTblMem := pairWords_read _ _ _ (leaf 4).get
      gateTblMem := pairWords_read _ _ _ (leaf 5).get
      prefMem := memBits_of_read _ _ _ (leaf 6).get
      bitTblMem := bitFrameTable_of_read mem _ inp.pinsBit (leaf 7).get
      guessTblMem := guessFrameTable_of_read mem _ inp.pinsGuess (leaf 8).get
      layoutTblMem := fun lam => (pointers.get lam.val _).trans (inp.ptr_eq lam)
      layoutBaseMem := fun lam => (layout lam).1
      layoutBaseTagMem := fun lam b => ((layout lam).2.1 b).1
      layoutSeedsMem := fun lam b => ((layout lam).2.1 b).2.1
      layoutHalosMem := fun lam b => ((layout lam).2.1 b).2.2.1
      layoutRecvsMem := fun lam b => ((layout lam).2.1 b).2.2.2
      hdrEnd := ?_
      initTabEnd := inp.leaf_end 0
      stageTabEnd := ?_
      scalarsEnd := inp.leaf_end 2
      fieldTblEnd := inp.leaf_end 3
      argTblEnd := ?_
      gateTblEnd := ?_
      prefEnd := ?_
      bitTblEnd := ?_
      guessTblEnd := ?_
      layoutTblEnd := ?_
      layoutEnd := fun lam => ⟨(layout lam).2.2.1.trans (inp.layout_end lam), fun b => ?_⟩ }
  · change _ ≤ inp.topPtr + inp.rawWords.length
    rw [inp.end_eq, StaticRegionInput.allLayoutsPtr, StaticRegionInput.layoutTblPtr]
    omega
  · rw [← pairWords_length]
    exact inp.leaf_end 1
  · rw [← pairWords_length]
    exact inp.leaf_end 4
  · rw [← pairWords_length]
    exact inp.leaf_end 5
  · rw [← List.length_map (f := Bool.toNat)]
    exact inp.leaf_end 6
  · rw [← bitFrameWords_length]
    exact inp.leaf_end 7
  · rw [← guessFrameWords_length]
    exact inp.leaf_end 8
  · change inp.allLayoutsPtr ≤ inp.topPtr + inp.rawWords.length
    rw [inp.end_eq]
    exact Nat.le_add_right ..
  · obtain ⟨tag, seed, halo, recv⟩ := (layout lam).2.2.2 b
    have h := inp.layout_end lam
    exact ⟨tag.trans h, seed.trans h, halo.trans h, recv.trans h⟩

/-- Every word in `(packStaticRegion inp).rawWords` fits in `w` bits once the region end,
scalar/header fields, and table payloads fit. -/
theorem packStaticRegion_mem_fits {w : ℕ} (inp : StaticRegionInput)
    (hEnd : Fits w (inp.topPtr + (packStaticRegion inp).rawWords.length))
    (hFit1 : Fits w 1)
    (hFieldLen : 2 * (inp.q * inp.q) + inp.q ≤ inp.fieldTbl.length)
    (hHdrFields :
      Fits w inp.cABase ∧ Fits w inp.kTimesJ ∧ Fits w inp.digits ∧ Fits w inp.cBBase ∧
      Fits w inp.guardBits ∧ Fits w inp.srcAddr ∧ Fits w inp.gLen ∧
      Fits w inp.dirBase ∧ Fits w inp.payBase ∧ Fits w inp.widthBase ∧ Fits w inp.startBase ∧
      Fits w inp.eCnt ∧ Fits w inp.qDir ∧ Fits w inp.Rc ∧ Fits w inp.inputBase ∧
      Fits w inp.outFrame ∧ Fits w inp.winBuf ∧ Fits w inp.laneBuf ∧
      Fits w (inp.recsBase + 12 * inp.J) ∧ Fits w inp.arenaBase ∧
      Fits w inp.outB ∧ Fits w inp.twoPowR ∧ Fits w inp.rVal ∧ Fits w inp.prefZeros ∧
      Fits w inp.recvCount ∧ Fits w inp.claimsSpan ∧ Fits w inp.J ∧ Fits w inp.Kcard ∧
      Fits w inp.oneCode ∧ Fits w inp.q ∧
      Fits w (inp.bitBase + inp.pinsBit.length) ∧
      Fits w (entryDecodeBase (inp.bitBase + inp.pinsBit.length) inp.pinsGuess.length) ∧
      Fits w inp.sdN ∧
      Fits w (entryRawBase (inp.bitBase + inp.pinsBit.length) inp.pinsGuess.length inp.sdN) ∧
      Fits w (entryEvalBase (inp.bitBase + inp.pinsBit.length) inp.pinsGuess.length
        inp.sdN inp.uN) ∧
      Fits w inp.seU)
    (hWcfg : ∀ x ∈ inp.wcfgTemplate.toList, Fits w x)
    (hInit : ∀ x ∈ inp.initTab, Fits w x)
    (hStages : ∀ e ∈ inp.stages, Fits w e.1 ∧ Fits w e.2)
    (hScalars : ∀ x ∈ inp.scalars, Fits w x)
    (hField : ∀ x ∈ inp.fieldTbl, Fits w x)
    (hArg : ∀ e ∈ inp.argTbl, Fits w e.1 ∧ Fits w e.2)
    (hGate : ∀ e ∈ inp.gateTbl, Fits w e.1 ∧ Fits w e.2)
    (hBit : ∀ p ∈ inp.pinsBit,
      Fits w (BitFrame.Loop.entryTag p) ∧ Fits w (BitFrame.Loop.entryArg p))
    (hGuess : ∀ p ∈ inp.pinsGuess,
      Fits w (GuessFrame.Loop.pinTag p) ∧ Fits w (GuessFrame.Loop.pinArg p))
    (hSeeds : ∀ lam b, ∀ e ∈ inp.seeds lam b, Fits w e.1 ∧ Fits w e.2)
    (hHalos : ∀ lam b, ∀ e ∈ inp.halos lam b,
      let (offset, mask, stride) := e
      Fits w offset ∧ Fits w mask ∧ Fits w stride)
    (hRecvs : ∀ lam b, ∀ e ∈ inp.recvs lam b, Fits w e.1 ∧ Fits w e.2) :
    ∀ x ∈ (packStaticRegion inp).rawWords, Fits w x := by
  change Fits w (inp.topPtr + inp.rawWords.length) at hEnd
  have leafPtr (i : Fin 9) := hEnd.of_le ((Nat.le_add_right ..).trans (inp.leaf_end i))
  have leafLen (i : Fin 9) := hEnd.of_le ((Nat.le_add_left ..).trans (inp.leaf_end i))
  have hStagesLen : Fits w inp.stages.length := by
    have h := leafLen 1
    change Fits w (pairWords inp.stages).length at h
    rw [pairWords_length] at h
    exact h.of_le (by omega)
  have hPrefLen : Fits w inp.prefBits.length := by
    rw [← List.length_map (f := Bool.toNat)]
    exact leafLen 6
  have hBitLen : Fits w inp.pinsBit.length := by
    have h := leafLen 7
    change Fits w (bitFrameWords inp.pinsBit).length at h
    rw [bitFrameWords_length] at h
    exact h.of_le (by omega)
  have hGuessLen : Fits w inp.pinsGuess.length := by
    have h := leafLen 8
    change Fits w (guessFrameWords inp.pinsGuess).length at h
    rw [guessFrameWords_length] at h
    exact h.of_le (by omega)
  rcases hHdrFields with
    ⟨hCA, hKJ, hDig, hCB, hGB, hSrc, hGLen, hDir, hPay, hW, hSt, hE, hQDir, hRc, hInp, hOutF,
     hWBuf, hLBuf, hRecsEnd, hAr, hOutB, hTwoPow, hR, hPrefZ, hRecvC, hClSp, hJ, hK, hOneC, hQ,
     hGBase, hDecBase, hSd, hRawBase, hEvalBase, hSe⟩
  have hLTblPtrFit : Fits w inp.layoutTblPtr := hEnd.of_le (by
    rw [inp.end_eq, StaticRegionInput.allLayoutsPtr]
    omega)
  have header {k : ℕ} (hk : k ≤ 95) : Fits w (inp.topPtr + k) := hLTblPtrFit.of_le (by
    unfold StaticRegionInput.layoutTblPtr
    omega)
  have hRecsBaseFit : Fits w inp.recsBase := hRecsEnd.of_le (by omega)
  have hZero : Fits w 0 := hFit1.of_le (Nat.zero_le _)
  change ∀ x ∈ inp.rawWords, Fits w x
  simp only [StaticRegionInput.rawWords, StaticRegionInput.hdrWords, List.append_assoc,
    List.forall_mem_append]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [LocalGuardTail.TailCfg.words, List.forall_mem_cons]
    exact ⟨hCA, hKJ, hDig, hCB, hGB, header (k := 12) (by decide), header (k := 25) (by decide),
      hRecsBaseFit, hRecsEnd, hJ, header (k := 68) (by decide), header (k := 77) (by decide),
      List.forall_mem_nil _⟩
  · simp only [LocalGuardTail.AdmCfg.words, List.forall_mem_ofFn_iff]
    intro i
    fin_cases i
    · exact hCB
    · exact hSrc
    · exact hGLen
    · exact leafPtr 0
    · exact leafPtr 1
    · exact hStagesLen
    · exact hDir
    · exact hPay
    · exact hW
    · exact hSt
    · exact hE
    · exact hQDir
    · exact hRc
  · simp only [GatherCfg.toList, List.forall_mem_cons]
    exact ⟨hCA, hCB, hDir, hPay, hW, hSt, hInp, header (k := 48) (by decide), hOutF, hWBuf,
      hLBuf, header (k := 90) (by decide), header (k := 92) (by decide), hRecsBaseFit, hAr,
      hLTblPtrFit, hOutB, hTwoPow, hR, hPrefZ, hQDir, hRecvC, hClSp, List.forall_mem_nil _⟩
  · simp only [WindowCfg.toList, List.forall_mem_cons] at hWcfg ⊢
    obtain ⟨_, _, lit, pad, lo, adv, litBase, n, head, inputs, g, k, z, d, pow, _, _,
      qBase, qSpan, m, _⟩ := hWcfg
    exact ⟨leafPtr 6, hPrefLen, lit, pad, lo, adv, litBase, n, head, inputs, g, k, z, d, pow,
      leafPtr 5, leafPtr 4, qBase, qSpan, m, List.forall_mem_nil _⟩
  · have hPhi := hEnd.of_le (inp.field_end hFieldLen)
    change Fits w (inp.q + (inp.scanBase + inp.scalars.length + 2 * (inp.q * inp.q))) at hPhi
    simp only [StaticRegionInput.tallyCfg, FixedClaimFieldTally.TallyCfg.words,
      List.forall_mem_cons]
    exact ⟨hCA, hJ, hK, leafPtr 2, leafPtr 3, hPhi.of_le (by omega),
      hPhi.of_le (by omega), hOneC, hQ, List.forall_mem_nil _⟩
  · simp only [FixedCartierEntry.CartierCfg.words, List.forall_mem_cons]
    exact ⟨hGBase.of_le (Nat.le_add_right ..), leafPtr 7, hBitLen, hGBase, leafPtr 8,
      hGuessLen, header (k := 84) (by decide), List.forall_mem_nil _⟩
  · simp only [StaticRegionInput.pipeWords, List.forall_mem_cons]
    exact ⟨hGBase, hDecBase, hSd, hRawBase, hEvalBase, hSe, List.forall_mem_nil _⟩
  · simp [hFit1, hZero]
  · simp [hFit1, hZero]
  · rw [StaticRegionInput.leafPacked, packBlocks_words, List.forall_mem_flatten]
    simp only [StaticRegionInput.leafBlocks, pairWords, boolWords, bitFrameWords, guessFrameWords,
      List.forall_mem_cons, List.forall_mem_map, List.forall_mem_flatMap,
      List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨hInit, hStages, hScalars, hField, hArg, hGate,
      fun bit _ => hFit1.of_le (Bool.toNat_le bit), hBit, hGuess⟩
  · rw [List.forall_mem_iff_forall_getElem, StaticRegionInput.layoutsPacked]
    intro i hi
    let lam : Fin inp.numLayouts := ⟨i, by
      simpa only [packLayouts_ptrs_length, StaticRegionInput.layoutFns, List.length_ofFn] using hi⟩
    rw [inp.ptr_eq lam]
    exact hEnd.of_le ((Nat.le_add_right ..).trans (inp.layout_end lam))
  · intro x hx
    obtain ⟨i, hi, h⟩ := packLayouts_mem_words (cur := inp.allLayoutsPtr) (fs := inp.layoutFns) hx
    let lam : Fin inp.numLayouts := ⟨i, by
      simpa only [StaticRegionInput.layoutFns, List.length_ofFn] using hi⟩
    dsimp only at h
    rw [inp.ptr_eq lam, inp.layoutFns_getElem hi] at h
    exact packOneLayout_mem_fits _ _ _ _ _ (hEnd.of_le (inp.layout_end lam))
      (hSeeds lam) (hHalos lam) (hRecvs lam) hFit1 x h

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end
