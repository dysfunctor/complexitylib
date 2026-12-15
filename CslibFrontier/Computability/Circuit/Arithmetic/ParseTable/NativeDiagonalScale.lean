/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalResources
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalVerifierClock

/-! # Numerical hypotheses at one input length -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PublicWiring
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
open RecordWords RecordWords.NativeLinked

attribute [local instance] degreeIndexFintype

/-- Word bounds for decoding a layout and checking its directory. The two scans
range over arcs and numbered positions respectively. -/
structure DiagonalDirectoryFits (wc stageWidth work stages q E J digits Rc : ℕ) : Prop where
  stage : stageWidth ≤ wc
  decision : Fits wc work
  layouts : Fits wc (2 ^ stages)
  width : Fits wc (2 ^ q)
  arcs : Fits wc (E * 2 ^ q)
  totals : Fits wc (J * 2 ^ digits)
  records : Fits wc Rc

/-- The layout has an output, its tables and header fit in the static store,
and running the verifier uses at most a quarter of the clock. -/
structure DiagonalLayoutFits (outB tableWords headerWords ticks pad clock : ℕ) : Prop where
  outputs : 0 < outB
  tables : tableWords ≤ pad / 4
  header : headerWords + pad / 4 ≤ pad
  time : ticks ≤ clock / 4

/-- The part of the asymptotic reservation used at a chosen positive depth and suffix.
It only involves the public dimensions, before choosing graph advice. -/
structure DiagonalScale {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (i t : Params)
    (per C e rV hdrBound c_loc d_loc n R sz wc clock clockC m r k Rc pad budget : ℕ) : Prop where
  large : 4096 ≤ n
  word : 40 ≤ wc
  registers : rV ≤ wc
  clockMin : 2 ≤ clock
  inputTime : n ≤ clock
  clockMax : clock ≤ n * R
  grid : R * (2 * n) ≤ 2 ^ wc
  operand : Fits wc operandBound
  space : Fits wc (NativeVerifier.space sz n (2 * n - 1) R + R * (2 * n - 1) + R +
    6 * ((2 * n - 1) + 1) + sz + 2 * n + 2)
  digits : m.log2 ≤ wc
  ambient : 256 ≤ m
  size : m ≤ n
  lanes : 2 ≤ T.inputLanes r (k + 1)
  degree : 2 ≤ T.degree
  profile : BorderBucketBounds m R (T.inputLanes r (k + 1)) (m.log2 / 20) clockC
    (RowAdjacency.busWidth 115 wc 0 clockC) wc (T.contractionGrowth ^ (k + 1))
    (T.kernelGrowth ^ (k + 1))
  parser : R * n * (84 * wc + 418) + 14 * columnParameterBudget (sz + n + wc) + 21 ≤ clockC
  tape : R * (2 * n - 1) * 6 + R * n + columnParameterBudget (sz + n + wc) + clockC ≤
    2 ^ (T.inputLanes r (k + 1) + m.log2 / 20)
  base : Fits wc (2 ^ T.inputLanes r (k + 1) * 2 ^ (m.log2 / 20) + 2 ^ (m.log2 / 20))
  first : Fits wc (R * (2 * n - 1) * 6 + R * n + columnParameterBudget (sz + n + wc) +
    2 ^ (m.log2 / 20) + 7)
  /-- Local compilation and the signed processor share a root and a padding bound. -/
  jobs :
    let depth := k + 1
    let low := m.log2 / 20
    let W := inputPortSize (T.inputLanes r depth) low 115 (RowAdjacency.busWidth 115 wc 0 clockC) wc
    DiagonalJobRoom T depth W rV wc m hdrBound c_loc d_loc n
  /-- The layout tables, fixed headers and execution fit their respective reservations. -/
  layout :
    let depth := k + 1
    let h := T.inputLanes r depth
    let W := inputPortSize h (m.log2 / 20) 115 (RowAdjacency.busWidth 115 wc 0 clockC) wc
    let q := Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1)
    let baseB := diagonalBaseLength T depth W (clockRoot m) m (localPadded T depth W) q wc hdrBound
    let haloB := unionLengthBound T depth W
    let outB := T.outputBases depth h
    let stages := depth * T.degrees.length
    let card := ScalarIndex.size K
    let work := diagonalWork (outB * 2 ^ r) (outB * T.degree * 2 ^ r)
      (guessBitCharge T r depth h W) Rc T.degree q baseB haloB wc card m.log2 (h * 2 ^ h)
      (DecisionRoot.ticksPerPosition T i t per W) C
    let tables := 2 ^ stages * (1 + outB * (4 * baseB + 2 * BinaryLane.divisor T.degrees ^ depth +
      3 * haloB + 2 * (T.degree + T.degree) + 10))
    let header := 95 + rV + 2 * stages + card + (2 * card * card + card) + 4 * (wc + 1) +
      diagonalPrefixBudget rV wc + 6 * budget
    DiagonalLayoutFits outB tables header (2 * budget + 1000 * (wc + 1) ^ 4 * work) pad clock
  /-- Arithmetic for the chosen decision tree and the public directory fits one word. -/
  directory :
    let depth := k + 1
    let h := T.inputLanes r depth
    let W := inputPortSize h (m.log2 / 20) 115 (RowAdjacency.busWidth 115 wc 0 clockC) wc
    let q := Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1)
    let outB := T.outputBases depth h
    let work := C * (n * R * (wc + 1) ^ 2 + 1) *
      (h + depth + Capacity.width T depth W + outB + 10) ^ e
    DiagonalDirectoryFits wc (stageBits T W + depth * growthBits T + 2) work
      (depth * T.degrees.length) q (outB * T.degree * 2 ^ r) (outB * 2 ^ r) m.log2 Rc

/-- Width-controlled expansions at the record budget selected for this suffix. -/
@[expose] def DiagonalExpands {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} [IndexedTables T] (v : T.Valid) (eD : D ≃ Fin (Fintype.card D))
    (r k m wc clockC Rc : ℕ) : Prop :=
  let h := T.inputLanes r (k + 1)
  let Wd := inputPortSize h (m.log2 / 20) 115 (RowAdjacency.busWidth 115 wc 0 clockC) wc
  ∀ (hhigh : 2 ≤ h) (N : (paddedButterflyLevel hhigh T.degree).Network K),
    (∀ x, N.width x = paddedButterflyWidth Wd x) →
    Nonempty (DiagonalExpansion v eD hhigh Wd Rc m.log2 N)

/-- All bounded advice lists use the same physical writer. -/
@[expose] def DiagonalCapacity
    (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV w n clock : ℕ} (prog : List (Instruction .exact rV)) (dst : Fin 23)
    (hwriter : WriterFits rV (w + 1) n clock) (R limit : ℕ) : Prop :=
  ∀ (regs : Fin rV → ℕ) (adv : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))),
    prog.length + adv.length ≤ limit →
    packedProcessorCount (augmentedGraphCircuit emit addr sel cmp family alu w n clock prog
      ⟨0, regs⟩ adv dst hwriter) (w + 1) n clock ≤ R

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
