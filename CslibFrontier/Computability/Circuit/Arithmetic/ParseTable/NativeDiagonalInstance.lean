/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalTallyBounds
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalJobRoom
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalOutput

/-!
# A verifier instance at one diagonal seed

The block tables determine a fixed collection of machines. Once the input length, advice,
entry circuit and template expansion are chosen, they determine a single static layout.
The source, target and exponent of an individual query can still vary.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.ForMathlib.FiniteField.Laurent

open Turing Turing.MultiTapeTM.Universal
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
open CartierRow RecordWords RecordWords.NativeLinked
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

attribute [local instance] degreeIndexFintype

/-- The machines and encodings chosen once for a set of binary block tables.
The input length, graph advice, seed and entry circuit are chosen later. -/
structure DiagonalMachines {K D : Type} [Field K]
    [Fintype D] [DecidableEq D] (T : BlockTables K D) where
  -- Table encodings and the fixed tally program.
  v : T.Valid
  encT : T.Encoding
  eD : D ≃ Fin (Fintype.card D)
  branch : ∀ rA rC, LocalGuardTail.TallyCode rA rC
  -- Local checks for the first layer and the remaining layers.
  BQ : Type
  RQ : Type
  bucketStates : Fintype BQ
  relayStates : Fintype RQ
  eBucket : BQ ↪ ℕ
  eRelay : RQ ↪ ℕ
  bucketTapes : ℕ
  relayTapes : ℕ
  bucketMachine : MultiTapeTM bucketTapes Bool BQ
  relayMachine : MultiTapeTM relayTapes Bool RQ
  bucketThreshold : ℕ
  relayThreshold : ℕ
  hBucket : VerifiesHistoryBucket bucketThreshold bucketMachine
  hRelay : VerifiesOldRelay relayThreshold relayMachine
  -- Public wiring and arithmetic.
  emit : EventOutput.Family
  addr : PublicWiring.AddressFamily
  sel : PublicWiring.SelectFamily
  cmp : RowAdjacency.Family
  family : PublicControl.Family
  alu : ExactArithmetic.Family
  dst : Fin 23
  -- Preparation and shrinking.
  iDec : Params
  tDec : Params
  extraDec : ℕ
  perDec : ℕ
  prep : Code .exact (24 + Visit.Control.regs extraDec)
  generate : PrepProgram T iDec tDec extraDec perDec prep
  shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size iDec tDec js)
  machine : ∀ js, Decides iDec tDec shrink js
  -- Cartier entry evaluation.
  rCartier : ℕ
  cartierCode : Code .exact rCartier
  cartierCfgReg : Fin rCartier
  cartierOut : Fin rCartier
  T_entry : ℕ → ℕ
  sd : ℕ → ℕ
  se : ℕ → ℕ
  U : ℕ → ℕ
  hCartier : DiagonalCartier cartierCode cartierCfgReg cartierOut T_entry sd se U

namespace DiagonalMachines

variable {K D : Type} [Field K]
  [Fintype D] [DecidableEq D] {T : BlockTables K D} (P : DiagonalMachines T)

/-- Register count of the complete verifier. -/
abbrev registerCount : ℕ :=
  LocalGuardTail.totalRegs (AdmissionAndDirectory.regs T P.iDec P.tDec P.extraDec) P.rCartier

/-- The program used both for resource estimates and for execution. -/
noncomputable abbrev program : List (Jobs.Instruction .exact P.registerCount) :=
  fixedDiagonalProgram P.branch T P.eD P.prep P.shrink P.cartierCode P.cartierCfgReg P.cartierOut

end DiagonalMachines

variable {p₀ : ℕ} [Fact p₀.Prime]
  {K D F_e : Type} [Field K] [ScalarIndex K]
  [Fintype D] [DecidableEq D] {T : BlockTables K D} [IndexedTables T]

/-- The data for one run, before any target or source is selected. The template expansion
uses the same lane count, word width and clock as the verifier. -/
structure DiagonalInstance (P : DiagonalMachines T) (F_e : Type)
    [Field F_e] [Finite F_e] [CharP F_e p₀] [Algebra (ZMod p₀) F_e] where
  checker : Desc
  innerProcessor : Desc
  n : ℕ
  R : ℕ
  sz : ℕ
  w : ℕ
  clock : ℕ
  clockC : ℕ
  tally : TallyData (ScalarIndex.size K)
  valid : tally.Valid P.branch (w + 1)
  red : CompressorMatrix.ReducesTo (ScalarIndex.scalar (K := K))
    (fun t => (tally.eval t : ZMod p₀)) (2 ^ (w + 1))
  m : ℕ
  r : ℕ
  k : ℕ
  Rc : ℕ
  pad : ℕ
  -- Advice and the entry circuit at the selected seed.
  a : ℕ
  H : ℕ
  u : ℕ
  S : ℕ
  b_e : ℕ
  B_e : Module.Basis (Fin a) (ZMod p₀) F_e
  eAdv : GraphEvaluatorAdvice (Param (n * 2) sz n) F_e
  axes : Option (Param (n * 2) sz n) ≃ Fin (counterSpan (n * 2) sz n + 1)
  V_e : Module.Basis (Fin b_e) (ZMod p₀) (EvaluationField F_e p₀ ((p₀ ^ u - 1) * S))
  seed : Index (Param (n * 2) sz n) (Fin a) H
  circuit : List (ArithOp ℕ × List ℕ) × List ℕ
  hhigh : 2 ≤ T.inputLanes r (k + 1)
  expansion :
    let W := inputPortSize (T.inputLanes r (k + 1)) (m.log2 / 20) 115
      (RowAdjacency.busWidth 115 (w + 1) 0 clockC) (w + 1)
    DiagonalExpansion P.v P.eD hhigh W Rc m.log2 (diagonalTemplateNetwork K hhigh T.degree W)

namespace DiagonalInstance

variable [Field F_e] [Finite F_e] [CharP F_e p₀] [Algebra (ZMod p₀) F_e]
  {P : DiagonalMachines T}
  (X : DiagonalInstance (p₀ := p₀) P F_e)

-- Use the same column length as the signed column on the alphabet Fin X.R.
abbrev colL := Fintype.card (Fin X.R) * (2 * X.n - 1)

-- The entry circuit uses the least widths covering its field, indices and exponents.
noncomputable abbrev W_e := Nat.clog 2 (Nat.card (EvaluationField F_e p₀ ((p₀ ^ X.u - 1) * X.S)))
abbrev I_e := Nat.clog 2 (2 * X.H + 1)
abbrev M_e := Nat.clog 2 (X.colL + 1)

abbrev wc := X.w + 1
abbrev low := X.m.log2 / 20
abbrev lanes := T.inputLanes X.r (X.k + 1)
abbrev kBus := RowAdjacency.busWidth 115 X.wc 0 X.clockC
abbrev Wd := inputPortSize X.lanes X.low 115 X.kBus X.wc
abbrev mLit := (NativeVerifier.packedLayout X.sz X.n (2 * X.n - 1) X.R).leaves
noncomputable abbrev padded := localPadded T (X.k + 1) X.Wd
noncomputable abbrev template := diagonalTemplateNetwork K X.hhigh T.degree X.Wd

/-- The width iteration used by every query with this template. -/
noncomputable abbrev plan :=
  T.widthIteration P.v X.r (X.k + 1) (Nat.lt_trans Nat.zero_lt_one X.hhigh)
    (paddedButterflyLevel X.hhigh T.degree) X.template.width

/-- All addresses are determined by public dimensions and the length of the graph advice. -/
noncomputable abbrev layout : DiagonalLayout where
  topPtr := diagonalWordsPtr P.program
  W_pad := X.pad
  h := counterSpan (X.n * 2) X.sz X.n
  graphAdvLen := (graphColumnAdviceWords X.B_e X.eAdv).length
  Kcard := ScalarIndex.size K
  outB := T.outputBases (X.k + 1) X.lanes
  deg := T.degree
  r := X.r
  G := guessBitCharge T X.r (X.k + 1) X.lanes X.Wd
  qDir := Nat.clog 2 (T.fieldGrowth ^ (X.k + 1) * (X.Wd + 1) + 1)
  Rc := X.Rc
  winCap := X.n
  laneCap := X.n

/-- The initial row depends only on the length of the advice. -/
noncomputable abbrev startRow : PublicWiring.Row 115 X.kBus :=
  let links := diagonalLinkCount P.emit P.addr P.sel P.cmp P.family P.alu
    X.w X.n X.clock P.program 0 P.dst X.layout.adviceLen
  let common := start X.wc X.sz X.n (2 * X.n - 1) X.R links 0 (fun _ => 0)
  PublicBuses.initialRow X.kBus (⟨0, common.regs⟩ : Registers 115)

/-- The static input shared by the verifier and all the wiring queries. -/
noncomputable abbrev input : StaticRegionInput :=
  diagonalStaticInput T P.v P.eD P.branch X.tally P.emit P.addr P.sel P.cmp P.family P.alu
    P.prep P.shrink P.cartierCode P.cartierCfgReg P.cartierOut P.sd P.se P.U P.dst X.checker
    X.innerProcessor X.R X.colL X.W_e X.I_e X.M_e X.w X.clock X.B_e X.axes X.V_e X.seed
    X.circuit X.Wd (clockRoot X.m) X.m X.padded X.layout.qDir X.m.log2 X.low X.clockC X.wc
    X.mLit X.startRow X.hhigh X.template X.expansion.terminal X.expansion.fixed X.layout

/-- The fixed input already contains this tally, with its header at the packed address. -/
theorem install_input : X.tally.install X.input = X.input := by
  simp only [TallyData.install, StaticRegionInput.scanBase, input, diagonalStaticInput]

/-- Exact bit count of the entry input. -/
abbrev bits :=
  TorusEntryInput.span (counterSpan (X.n * 2) X.sz X.n + 1) X.I_e X.M_e (Nat.clog 2 X.a)

theorem pinsBit_length : X.input.pinsBit.length = X.bits := by
  simp only [input, diagonalStaticInput, TorusEntryInput.pins_length, bits]

theorem mLit_eq :
    X.mLit = X.R * (2 * X.n - 1) * 6 + X.R * X.n + counterSpan (X.n * 2) X.sz X.n := by
  rfl

/-- The suffix bits are among the input lanes. -/
theorem r_le_lanes : X.r ≤ X.lanes :=
  (Nat.le_add_left ..).trans (T.inputLanes_eq X.r (X.k + 1)).ge

/-- Space and time of the entry machine at the actual number of guesses. -/
noncomputable abbrev entrySpace :=
  let ng := X.input.pinsGuess.length
  entryReservation ng (P.sd ng) (P.U ng) (P.se (P.U ng))

noncomputable abbrev entryTime :=
  let ng := X.input.pinsGuess.length
  17 * X.bits + 14 + (14 * ng + 17 + (3 + P.T_entry ng))

/-- Initial registers shared by all source queries. -/
noncomputable abbrev regs : Fin P.registerCount → ℕ :=
  diagonalStartRegs (AdmissionAndDirectory.regs T P.iDec P.tDec P.extraDec)
    P.rCartier X.wc X.a X.H X.colL X.layout

noncomputable abbrev row :=
  diagonalOrigStartRow (AdmissionAndDirectory.regs T P.iDec P.tDec P.extraDec)
    P.rCartier X.wc X.a X.H X.colL X.layout

abbrev Advice := List (Fin (2 ^ (X.wc + 1)) × Fin (2 ^ X.wc))

/-- The processor count is bounded uniformly in the contents of the advice. -/
abbrev Packed (hfit : WriterFits P.registerCount X.wc X.n X.clock) : Prop :=
  ∀ adv : X.Advice, adv.length = X.layout.adviceLen →
    packedProcessorCount (augmentedGraphCircuit P.emit P.addr P.sel P.cmp P.family P.alu
      X.w X.n X.clock P.program ⟨0, X.regs⟩ adv P.dst hfit) X.wc X.n X.clock ≤ X.R

/-- Every requested coefficient has a window within the reserved space. -/
abbrev WindowRoom : Prop :=
  ∀ adv : X.Advice, adv.length = X.layout.adviceLen →
    ∀ (m_e : Param (X.n * 2) X.sz X.n → Fin (X.colL + 1)) ℓ,
      DiagonalWindowRoom P.registerCount X.wc X.low
        (freeWindowForLane P.emit P.addr P.sel P.cmp P.family P.alu X.w X.n X.clock
          P.program 0 X.row adv P.dst X.checker X.R X.wc X.sz X.lanes X.low X.clockC X.mLit
          (codedExponent m_e) ℓ)

end DiagonalInstance

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
