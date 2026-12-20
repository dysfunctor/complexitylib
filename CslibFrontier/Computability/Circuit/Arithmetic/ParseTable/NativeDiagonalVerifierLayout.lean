/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalTally

/-!
# Memory layout of the diagonal verifier

The public dimensions determine the memory addresses before the static region is packed.
The initial registers and row are independent of the target. A single reference network
supplies the layout tables shared by all column queries.

The static input and the resource estimates both use this layout. Their common instance
is defined in `NativeDiagonalInstance`.
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open FiniteField.Laurent

open Turing.MultiTapeTM.Universal
open Cslib.WordRAM Cslib.WordRAM.GuessFrame Cslib.WordRAM.RegisterTrace
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.Circuits.Frontier.ShrinkPacking
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
open NativeBoundary CartierRow
open RecordWords
open NativeFixedTallyCartier

attribute [local instance] degreeIndexFintype

/-! ### Part 1: Non-circular 4-tier memory map -/

/-- Pure 4-tier address layout for the fixed diagonal verifier, fully determined before packing
the Region-0 static words (depending only on `W_pad`, `h`, `graphAdvLen`, and public counts). -/
structure DiagonalLayout where
  topPtr : ℕ
  W_pad : ℕ
  h : ℕ
  graphAdvLen : ℕ
  Kcard : ℕ
  outB : ℕ
  deg : ℕ
  r : ℕ
  G : ℕ
  qDir : ℕ
  Rc : ℕ
  winCap : ℕ
  laneCap : ℕ

namespace DiagonalLayout

def seedBase (L : DiagonalLayout) : ℕ := L.topPtr + L.W_pad
def storeLen (L : DiagonalLayout) : ℕ := L.seedBase + (L.h + 2) + L.graphAdvLen
def targetBase (L : DiagonalLayout) : ℕ := L.storeLen
def adviceLen (L : DiagonalLayout) : ℕ := L.storeLen + (L.h + 2)
def base (L : DiagonalLayout) : ℕ := L.adviceLen
def dest (L : DiagonalLayout) : ℕ := L.base + NativeColumnGuess.words L.h
def mBase (L : DiagonalLayout) : ℕ := L.dest + L.adviceLen
def cABase (L : DiagonalLayout) : ℕ := L.mBase + L.h
def J (L : DiagonalLayout) : ℕ := L.outB * 2 ^ L.r
def E (L : DiagonalLayout) : ℕ := L.outB * L.deg * 2 ^ L.r
def guardBits (L : DiagonalLayout) : ℕ := guardBitCount L.G L.outB L.deg L.r L.qDir L.Rc
def cBBase (L : DiagonalLayout) : ℕ := L.cABase + L.Kcard * L.J
def dirBase (L : DiagonalLayout) : ℕ := L.cBBase + L.G
def payBase (L : DiagonalLayout) : ℕ := L.dirBase + L.E * L.qDir
def widthBase (L : DiagonalLayout) : ℕ := L.cBBase + L.guardBits
def startBase (L : DiagonalLayout) : ℕ := L.widthBase + L.E
def tier3Base (L : DiagonalLayout) : ℕ := L.startBase + L.E
def winBuf (L : DiagonalLayout) : ℕ := L.tier3Base + 8
def laneBuf (L : DiagonalLayout) : ℕ := L.winBuf + L.winCap
def recsBase (L : DiagonalLayout) : ℕ := L.laneBuf + L.laneCap
def arenaBase (L : DiagonalLayout) : ℕ := L.recsBase + 12 * L.J

/-- The `DescriptionCopy.Append.Layout` matching `NativeColumnGuessCopy.layout D L.h 0 L.base
L.dest` when `D.serialize.length = L.storeLen`. -/
def copyLayout (L : DiagonalLayout) : DescriptionCopy.Append.Layout :=
  ⟨0, L.base, L.base + (L.h + 2), L.dest, L.storeLen, L.h + 2, L.h⟩

/-- The `TorusEntryInput.Layout` matching `NativeBoundary.entrySources L.copyLayout`. -/
def entrySrc (L : DiagonalLayout) : TorusEntryInput.Layout :=
  entrySources L.copyLayout

theorem copyLayout_eq {rD dw : ℕ} (D : Stored rD dw) (L : DiagonalLayout)
    (hLen : D.serialize.length = L.storeLen) :
    NativeColumnGuessCopy.layout D L.h 0 L.base L.dest = L.copyLayout := by
  simp only [NativeColumnGuessCopy.layout, NativeBoundary.layout, copyLayout, hLen]

theorem copyLayout_activeWords (L : DiagonalLayout) :
    L.copyLayout.activeWords = L.adviceLen + L.h := by
  simp only [copyLayout, DescriptionCopy.Append.Layout.activeWords,
    DescriptionCopy.Append.Layout.descriptionWords, adviceLen]

theorem copyLayout_end (L : DiagonalLayout) :
    L.dest + L.copyLayout.activeWords = L.cABase := by
  rw [copyLayout_activeWords]
  simp only [cABase, mBase]
  omega

theorem entrySrc_below_cABase (L : DiagonalLayout) :
    L.entrySrc.source + (L.h + 2) ≤ L.cABase ∧
    L.entrySrc.target + (L.h + 2) ≤ L.cABase ∧
    L.entrySrc.exponent + L.h ≤ L.cABase := by
  simp only [entrySrc, entrySources, copyLayout, DescriptionCopy.Append.Layout.indexOutput,
    DescriptionCopy.Append.Layout.exponentOutput, DescriptionCopy.Append.Layout.descriptionWords,
    cABase, mBase, adviceLen, dest, base, NativeColumnGuess.words]
  exact ⟨by omega, by omega, by omega⟩

theorem copyLayout_valid (L : DiagonalLayout) (w : ℕ) (hFitCA : Fits w L.cABase) :
    L.copyLayout.Valid w L.copyLayout.activeWords := by
  refine ⟨?_, ?_, ?_, le_refl _, ?_⟩
  · simp only [copyLayout, dest, base, adviceLen]; omega
  · simp only [copyLayout, dest, NativeColumnGuess.words]; omega
  · simp only [copyLayout, dest, NativeColumnGuess.words]; omega
  · change Fits w (L.dest + L.copyLayout.activeWords)
    rw [copyLayout_end]; exact hFitCA

theorem topPtr_add_W_pad_le_storeLen (L : DiagonalLayout) :
    L.topPtr + L.W_pad ≤ L.storeLen := by
  simp only [storeLen, seedBase]; omega

theorem storeLen_le_base (L : DiagonalLayout) : L.storeLen ≤ L.base := by
  simp only [base, adviceLen]; omega

theorem base_le_dest (L : DiagonalLayout) : L.base ≤ L.dest := by
  simp only [dest]; omega

theorem dest_le_cABase (L : DiagonalLayout) : L.dest ≤ L.cABase := by
  simp only [cABase, mBase]; omega

theorem cABase_le_cBBase (L : DiagonalLayout) : L.cABase ≤ L.cBBase := by
  simp only [cBBase]; omega

theorem cBBase_add_guard_eq_widthBase (L : DiagonalLayout) :
    L.cBBase + L.guardBits = L.widthBase := by simp only [widthBase]

theorem widthBase_le_startBase (L : DiagonalLayout) : L.widthBase ≤ L.startBase := by
  simp only [startBase]; omega

theorem startBase_le_tier3Base (L : DiagonalLayout) : L.startBase ≤ L.tier3Base := by
  simp only [tier3Base]; omega

theorem cABase_le_tier3Base (L : DiagonalLayout) : L.cABase ≤ L.tier3Base := by
  simp only [tier3Base, startBase, widthBase, cBBase]; omega

theorem tier3Base_le_arenaBase (L : DiagonalLayout) : L.tier3Base ≤ L.arenaBase := by
  simp only [arenaBase, recsBase, laneBuf, winBuf]; omega

theorem widthBase_le_tier3Base (L : DiagonalLayout) : L.widthBase ≤ L.tier3Base := by
  simp only [tier3Base, startBase]; omega

theorem cBBase_le_widthBase (L : DiagonalLayout) : L.cBBase ≤ L.widthBase := by
  simp only [widthBase]; omega

theorem cABase_add_KJ_eq_cBBase (L : DiagonalLayout) : L.cABase + L.Kcard * L.J = L.cBBase := rfl

theorem dest_add_advice_le_cABase (L : DiagonalLayout) : L.dest + L.adviceLen ≤ L.cABase := by
  simp only [cABase, mBase]; omega

theorem adviceLen_le_cABase (L : DiagonalLayout) : L.adviceLen ≤ L.cABase := by
  simp only [cABase, mBase]; omega

theorem cBBase_add_lt_widthBase (L : DiagonalLayout) {a : ℕ} (ha : a < L.G) :
    L.cBBase + a < L.widthBase := by
  simp only [widthBase, guardBits, guardBitCount]; omega

theorem dirBase_add_le_widthBase (L : DiagonalLayout) {a : ℕ} (ha : a ≤ L.E * L.qDir) :
    L.dirBase + a ≤ L.widthBase := by
  simp only [widthBase, guardBits, dirBase, guardBitCount, E] at ha ⊢; omega

theorem dirBase_add_lt_widthBase (L : DiagonalLayout) {a : ℕ} (ha : a < L.E * L.qDir) :
    L.dirBase + a < L.widthBase := by
  simp only [widthBase, guardBits, dirBase, guardBitCount, E] at ha ⊢; omega

theorem payBase_add_le_widthBase (L : DiagonalLayout) {a : ℕ} (ha : a ≤ L.Rc) :
    L.payBase + a ≤ L.widthBase := by
  simp only [widthBase, guardBits, payBase, dirBase, guardBitCount, E]; omega

theorem payBase_add_lt_widthBase (L : DiagonalLayout) {a : ℕ} (ha : a < L.Rc) :
    L.payBase + a < L.widthBase := by
  simp only [widthBase, guardBits, payBase, dirBase, guardBitCount, E]; omega

theorem widthBase_add_lt_tier3Base (L : DiagonalLayout) {a : ℕ} (ha : a < L.E) :
    L.widthBase + a < L.tier3Base := by
  simp only [tier3Base, startBase]; omega

theorem startBase_add_lt_tier3Base (L : DiagonalLayout) {a : ℕ} (ha : a < L.E) :
    L.startBase + a < L.tier3Base := by
  simp only [tier3Base]; omega

theorem winBuf_le_laneBuf (L : DiagonalLayout) : L.winBuf ≤ L.laneBuf := by
  simp only [laneBuf]; omega

theorem laneBuf_le_recsBase (L : DiagonalLayout) : L.laneBuf ≤ L.recsBase := by
  simp only [recsBase]; omega

theorem laneBuf_le_arenaBase (L : DiagonalLayout) : L.laneBuf ≤ L.arenaBase := by
  simp only [arenaBase, recsBase]; omega

theorem recsBase_add_le_arenaBase (L : DiagonalLayout) : L.recsBase + 12 * L.J ≤ L.arenaBase := by
  simp only [arenaBase]; omega

end DiagonalLayout

/-! ### Part 2: Target-independent initial registers and `origStartRow` -/

/-- The initial register vector of `fixedDiagonalProgram`
depends only on the public layout parameters (and not on `target` or `mem`). -/
def diagonalStartRegs (rAdm rCartier w a H colL : ℕ) (L : DiagonalLayout) :
    Fin (LocalGuardTail.totalRegs rAdm rCartier) → ℕ :=
  let x := LocalGuardTail.initialCaller rAdm rCartier L.topPtr (fun _ => 0)
  let high := NativeJobColumnSingleton.caller L.h L.targetBase L.seedBase x
  (NativeJobColumnGuess.initial w L.h a H colL L.base L.copyLayout high).regs

theorem diagonalStartRegs_eq {rD dw : ℕ} (D : Stored rD dw) (rAdm rCartier w a H colL : ℕ)
    (L : DiagonalLayout) (mem : ℕ → ℕ) (hLen : D.serialize.length = L.storeLen) :
    let P := NativeColumnGuessCopy.layout D L.h 0 L.base L.dest
    let x := LocalGuardTail.initialCaller rAdm rCartier L.topPtr mem
    let high := NativeJobColumnSingleton.caller L.h L.targetBase L.seedBase x
    (NativeJobColumnGuess.initial w L.h a H colL L.base P high).regs =
      diagonalStartRegs rAdm rCartier w a H colL L := by
  intro P x high
  have hP : P = L.copyLayout := L.copyLayout_eq D hLen
  rw [hP]
  simp only [diagonalStartRegs, NativeJobColumnGuess.initial, NativeJobColumnSingleton.caller,
    LocalGuardTail.initialCaller, Cslib.WordRAM.ArrayCompare.initial, PackedWords.checkedInput,
    Data.banks, NativeColumnGuessCopy.initial, NativeColumnGuess.initial, NativeColumnGuess.stages,
    BoundedWordScan.initial, DescriptionCopy.Append.initial, PackedWords.initial, high, x]
  congr 1
  funext i
  congr 1
  funext j
  congr 1
  funext j'
  generalize ((finProdFinEquiv (m := 4) (n := 8)).symm j').1 = q
  fin_cases q <;> rfl

/-- Constant initial row of the fixed diagonal verifier for `freeWindowConstPrefix` and
`freeDiagramCoefficient_eq_localGuardFlatSum`. -/
def diagonalOrigStartRow (rAdm rCartier w a H colL : ℕ) (L : DiagonalLayout) : List ℕ :=
  let rV := LocalGuardTail.totalRegs rAdm rCartier
  let s : Registers rV := ⟨0, diagonalStartRegs rAdm rCartier w a H colL L⟩
  List.ofFn fun c : Fin (rV + 2) => (RowAdjacency.columnAt c).observe (some (.next s))

theorem diagonalOrigStartRow_getD (rAdm rCartier w a H colL : ℕ) (L : DiagonalLayout)
    (c : Fin (LocalGuardTail.totalRegs rAdm rCartier + 2)) :
    (diagonalOrigStartRow rAdm rCartier w a H colL L).getD c.val 0 =
      (RowAdjacency.columnAt c).observe
        (some (.next ⟨0, diagonalStartRegs rAdm rCartier w a H colL L⟩)) := by
  simp only [diagonalOrigStartRow, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dite_eq_left c.isLt, Option.getD_some, Fin.eta]

/-! ### Part 3: Concrete `StaticRegionInput` from a width-only reference network -/

attribute [local irreducible] BlockTables.widthIteration

/-- Canonical `Fin (2 ^ ((k + 1) * T.degrees.length))` index of a `widthIteration` layout. -/
noncomputable def planLayoutFin {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (v : T.Valid) {r k : ℕ} (hhigh : 2 ≤ T.inputLanes r (k + 1))
    (width : BinaryLane.Arc (T.inputLanes r (k + 1)) T.degree (T.inputLanes r (k + 1)) → ℕ)
    (idx : (T.widthIteration v r (k + 1) (by omega)
      (paddedButterflyLevel hhigh T.degree) width).Index) :
    Fin (2 ^ ((k + 1) * T.degrees.length)) :=
  ⟨BitString.lsbValue (layoutBits ((T.widthIteration v r (k + 1) (by omega)
    (paddedButterflyLevel hhigh T.degree) width).paths idx).layouts), by
    rw [← BlockTables.length_layoutBits ((T.widthIteration v r (k + 1) (by omega)
      (paddedButterflyLevel hhigh T.degree) width).paths idx)]
    exact BitString.lsbValue_lt _⟩

/-- Pick an index `idx : plan.Index` matching layout number `lam : Fin (2 ^ ((k + 1) * degs))` if
one exists, or an arbitrary fallback index from `plan.Index` otherwise. -/
noncomputable def pickPlanIndex {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (v : T.Valid) {r k : ℕ} (hhigh : 2 ≤ T.inputLanes r (k + 1))
    (width : BinaryLane.Arc (T.inputLanes r (k + 1)) T.degree (T.inputLanes r (k + 1)) → ℕ)
    (lam : Fin (2 ^ ((k + 1) * T.degrees.length))) :
    (T.widthIteration v r (k + 1) (by omega)
      (paddedButterflyLevel hhigh T.degree) width).Index := by
  let := (T.widthIteration_selects v r (k + 1) (by omega)
    (paddedButterflyLevel hhigh T.degree) width).nonempty
  exact Function.invFun (planLayoutFin T v hhigh width) lam

theorem pickPlanIndex_layouts_eq {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (v : T.Valid) {r k : ℕ} (hhigh : 2 ≤ T.inputLanes r (k + 1))
    (width : BinaryLane.Arc (T.inputLanes r (k + 1)) T.degree (T.inputLanes r (k + 1)) → ℕ)
    (idx : (T.widthIteration v r (k + 1) (by omega)
      (paddedButterflyLevel hhigh T.degree) width).Index) :
    let plan := T.widthIteration v r (k + 1) (by omega)
      (paddedButterflyLevel hhigh T.degree) width
    (plan.paths (pickPlanIndex T v hhigh width (planLayoutFin T v hhigh width idx))).layouts =
      (plan.paths idx).layouts := by
  intro plan
  exact BlockTables.layouts_eq_of_lsbValue _ _
    (congrArg Fin.val (Function.apply_invFun_apply (f := planLayoutFin T v hhigh width) (a := idx)))

/-- Build the concrete `StaticRegionInput` for the fixed diagonal verifier from a single width-only
reference network `N0` (independent of `(source, target, m)`). -/
noncomputable def diagonalStaticInput
    {p₀ : ℕ} [Fact p₀.Prime]
    {K D_tab F_e : Type} [Field K] [ScalarIndex K]
    [Fintype D_tab] [DecidableEq D_tab]
    [Field F_e] [Finite F_e] [CharP F_e p₀] [Algebra (ZMod p₀) F_e]
    (T : BlockTables K D_tab) [IndexedTables T] (v : T.Valid)
    (eD : D_tab ≃ Fin (Fintype.card D_tab))
    (branch : ∀ rA rC, LocalGuardTail.TallyCode rA rC)
    (payload : TallyData (ScalarIndex.size K))
    {iDec tDec : Params} {extraDec rCartier : ℕ}
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (prep : Code .exact (24 + Visit.Control.regs extraDec))
    (shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size iDec tDec js))
    (cartierCode : Code .exact rCartier) (cartierCfgReg cartierOut : Fin rCartier)
    (sd se U : ℕ → ℕ)
    (dst : Fin 23) (checker innerProcessor : Desc)
    {n sz a H u S b_e : ℕ} (R colL W_e I_e M_e w clock : ℕ)
    (B_e : Module.Basis (Fin a) (ZMod p₀) F_e)
    (axes : Option (Param (n * 2) sz n) ≃ Fin (counterSpan (n * 2) sz n + 1))
    (V_e : Module.Basis (Fin b_e) (ZMod p₀) (EvaluationField F_e p₀ ((p₀ ^ u - 1) * S)))
    (seed : Index (Param (n * 2) sz n) (Fin a) H)
    (circuit : List (ArithOp ℕ × List ℕ) × List ℕ)
    {r k kBus : ℕ} (Wd root m padded qDir digits low clockC wc mLit : ℕ)
    (startRow : RowAdjacency.Row 115 kBus)
    (hhigh : 2 ≤ T.inputLanes r (k + 1))
    (N0 : (paddedButterflyLevel (h := T.inputLanes r (k + 1)) hhigh T.degree).Network K)
    (M0 : (idx : (T.widthIteration v r (k + 1) (by omega)
      (paddedButterflyLevel hhigh T.degree) N0.width).Index) →
      ((T.widthIteration v r (k + 1) (by omega)
        (paddedButterflyLevel hhigh T.degree) N0.width).final idx).Network K)
    (fixed0 : ∀ idx,
      ((T.widthIteration v r (k + 1) (by omega)
        (paddedButterflyLevel hhigh T.degree) N0.width).paths idx).MatchesGridWords
          T v N0 (M0 idx)
          ((T.widthIteration v r (k + 1) (by omega)
            (paddedButterflyLevel hhigh T.degree) N0.width).decoder.write idx))
    (L : DiagonalLayout) : StaticRegionInput :=
  let prog := fixedDiagonalProgram branch T eD prep shrink cartierCode cartierCfgReg cartierOut
  let rAdm := AdmissionAndDirectory.regs T iDec tDec extraDec
  let start := diagonalOrigStartRow rAdm rCartier (w + 1) a H colL L
  let pref := freeWindowConstPrefix w n clock 0 start L.adviceLen R sz wc
  let init := List.ofFn (shiftedInitRegs T iDec tDec extraDec L.tier3Base r k Wd)
  let stages := shiftedLayoutStages T iDec tDec L.tier3Base r k Wd
  let pins := (TorusEntryAddresses.packed (counterSpan (n * 2) sz n + 1) I_e M_e (Nat.clog 2 a)
    L.tier3Base |>.layout
      (torusEntryAxis (k := F_e) (p := p₀) axes u S H I_e M_e seed seed (fun _ => 0))
      b_e (Nat.clog 2 p₀)).nativePins
    (publicTorusEntryOfGuesses axes B_e u S H W_e I_e M_e V_e seed seed (fun _ => 0)
      (fun _ _ _ => false) circuit (fun _ => false)) torusReadOrDraw
  { topPtr := L.topPtr
    cABase := L.cABase
    kTimesJ := L.Kcard * L.J
    digits := digits
    cBBase := L.cBBase
    guardBits := L.guardBits
    srcAddr := shiftedSource L.tier3Base (k + 1)
    gLen := L.G
    dirBase := L.dirBase
    payBase := L.payBase
    widthBase := L.widthBase
    startBase := L.startBase
    eCnt := L.E
    qDir := L.qDir
    Rc := L.Rc
    inputBase := L.dest
    outFrame := L.tier3Base
    winBuf := L.winBuf
    laneBuf := L.laneBuf
    recsBase := L.recsBase
    arenaBase := L.arenaBase
    outB := T.outputBases (k + 1) (T.inputLanes r (k + 1))
    twoPowR := 2 ^ r
    rVal := r
    prefZeros := T.inputLanes r (k + 1) - r
    recvCount := 2 * T.degree
    claimsSpan := L.Kcard * L.J
    J := L.J
    Kcard := L.Kcard
    q := payload.q
    oneCode := payload.oneCode
    bitBase := L.tier3Base
    sdN := sd pins.length
    uN := U pins.length
    seU := se (U pins.length)
    wcfgTemplate := mkWindowCfg emit addr sel cmp family alu w n clock prog 0 dst checker
      L.adviceLen R sz (T.inputLanes r (k + 1)) low clockC mLit 0 pref.length 0 0 L.mBase
    initTab := init
    stages := stages
    scalars := payload.scalars L.J L.cABase (scalarBlockStart L.topPtr init stages)
    fieldTbl := payload.table
    argTbl := windowArgTable emit addr sel cmp family alu w n clock prog 0 dst L.adviceLen
    gateTbl := windowGateTable emit addr sel cmp family alu w n clock prog 0 dst L.adviceLen
    prefBits := pref
    pinsBit := TorusEntryInput.pins I_e M_e (Nat.clog 2 a)
      (TorusEntryInput.addresses (counterIndex (n * 2) sz n) axes L.entrySrc)
    pinsGuess := pins
    numLayouts := 2 ^ ((k + 1) * T.degrees.length)
    baseObjs := fun lam b =>
      let plan := T.widthIteration v r (k + 1) (by omega)
        (paddedButterflyLevel hhigh T.degree) N0.width
      orbitLocalJobBase v eD fixed0 checker innerProcessor Wd root m padded qDir low clockC kBus
        wc mLit startRow (plan.paths (pickPlanIndex T v hhigh N0.width lam)).layouts b
    seeds := fun lam b =>
      let plan := T.widthIteration v r (k + 1) (by omega)
        (paddedButterflyLevel hhigh T.degree) N0.width
      (orbitSeedBits canonicalOrders v fixed0 b
        (BitString.lsbValue
          (layoutBits (plan.paths (pickPlanIndex T v hhigh N0.width lam)).layouts))).map
        fun q => (q.1, BitString.lsbValue q.2)
    halos := fun _lam b => List.ofFn (orbitHaloEntry v eD hhigh Wd b)
    recvs := fun lam b =>
      let plan := T.widthIteration v r (k + 1) (by omega)
        (paddedButterflyLevel hhigh T.degree) N0.width
      List.ofFn (levelArcEntry (plan.final (pickPlanIndex T v hhigh N0.width lam)) b) }

/-! ### Resource bounds and the Cartier machine -/

/-- The fixed Cartier machine works for arbitrary finite fields, layouts and input boxes. -/
def DiagonalCartier {rCartier : ℕ}
    (cartierCode : Code .exact rCartier) (cartierCfgReg cartierOut : Fin rCartier)
    (T_entry sd se U : ℕ → ℕ) : Prop :=
  ∀ {ι k : Type} [Fintype ι] [DecidableEq ι] [Field k] [Finite k]
    {p a b h c H : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
    (param : ι ≃ Fin h) (axes : Option ι ≃ Fin c) (src : TorusEntryInput.Layout)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S W I M : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (g : ι → MvPolynomial (Option ι) k) (i j : Index ι (Fin a) H) (m : ι → ℕ)
    (circuit : List (ArithOp ℕ × List ℕ) × List ℕ)
    (w cfgPtr : ℕ) (cfg : FixedCartierEntry.CartierCfg) (x : Data rCartier),
    let μ := fun l : Option ι => l.elim 0 m
    let bitLen := TorusEntryInput.span c I M (Nat.clog 2 a)
    let addr := TorusEntryAddresses.packed c I M (Nat.clog 2 a) cfg.bitBase
    let axis := torusEntryAxis (k := k) (p := p) axes u S H I M i j μ
    let fixed := publicTorusEntryOfGuesses axes B u S H W I M V i j μ
      (fun _ _ _ => false) circuit (fun _ => false)
    let pinsBit := TorusEntryInput.pins I M (Nat.clog 2 a)
      (TorusEntryInput.addresses param axes src)
    let pinsGuess := (addr.layout axis b (Nat.clog 2 p)).nativePins fixed torusReadOrDraw
    let n := pinsGuess.length
    let R := c * (b * Nat.clog 2 p) + Nat.clog 2 p
    let res := entryReservation n (sd n) (U n) (se (U n))
    x.regs cartierCfgReg = cfgPtr →
    cfg.Stored x.mem cfgPtr →
    cfg.bitLen = bitLen →
    cfg.guessBase = cfg.bitBase + bitLen →
    cfg.guessLen = n →
    BitFrame.Loop.Table x.mem cfg.bitTbl pinsBit →
    GuessFrame.Loop.Table x.mem cfg.guessTbl pinsGuess →
    FixedCartierEntry.PipeCfgStored x.mem cfg.pipeCfg cfg.guessBase n (sd n) (U n)
      (se (U n)) →
    TorusEntryInput.Boxed src param i j m x.mem →
    2 * H < 2 ^ I →
    (∀ l, μ l < 2 ^ M) →
    (∀ z guess, (rawTorusEntryOfIndices axes B u S H W V i j μ z circuit guess).accepts =
      decide (guess < polynomialEntryThreshold B u S H g (fun l => (μ l : ℤ)) i j z)) →
    cfgPtr + 6 < cfg.bitBase →
    cfg.bitTbl + 2 * bitLen ≤ cfg.bitBase →
    cfg.guessTbl + 2 * n ≤ cfg.bitBase →
    cfg.pipeCfg + 5 < cfg.bitBase →
    src.source + (h + 2) ≤ cfg.bitBase →
    src.target + (h + 2) ≤ cfg.bitBase →
    src.exponent + h ≤ cfg.bitBase →
    Fits w 6 →
    Fits w (cfg.guessBase + res) →
    (∀ t, Fits w (x.mem t)) →
    ∃ law : PMF Bool,
      ExecRandLaw w cartierCode x
        (fun y => ∀ z, z < cfg.bitBase ∨ cfg.guessBase + res ≤ z → y.mem z = x.mem z)
        (17 * bitLen + 14 + (14 * n + 17 + (3 + T_entry n))) R
        (fun y => decide (y.regs cartierOut = 1)) law ∧
      AtDepth R (codeComp w cartierCode x) ∧
      law true = (Nat.card (BinaryPolynomialEntryChoices B u S H V g
        (fun l => (μ l : ℤ)) i j) : ENNReal) / 2 ^ R

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end
