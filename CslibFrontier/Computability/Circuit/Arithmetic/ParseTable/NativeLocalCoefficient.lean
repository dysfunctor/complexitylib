/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalProcessor
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMatrixTally
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeFreeDiagramEvaluator
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeFreeDiagramEvaluator
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WidthOnlyIteratedNetworks
public import CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDirectoryTally
import Mathlib.LinearAlgebra.Basis.VectorSpace
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD

/-!
# Local coefficient identity for the augmented `FreeDiagram` (`B2`)

This module connects the wiring-record count of `diagramWords` (modulo `q`) to the local
directory-tape tally of `privateWeight n P_loc` on compact `LocalJob` words:

1. `freeCoefficientClock` evaluates the exact wiring-record count in the compressor field.
   The integral tally can be reduced by a linear functional in positive characteristic or
   by matrix path counts at the chosen prime in characteristic zero.
2. `BlockTables.weighted_iteration_decision_of_widths` expands the padded butterfly network at
   the width-only iteration plan `plan := T.widthIteration ...`.
3. `DirectoryTape.sum_value_eq_directoryTally` converts the sum over decoded tapes into a sum
   over admitted halo tapes `c`, public-valid directory tapes `rec`, and per-vertex claims
   `claims`:
   * `stray` is discharged in a few lines by `DirectoryTape.lsbValue_parseBlocks_departure` and
     `runCompactRegs_orbitCompactHead_departure`;
   * `expand` is discharged by `DirectoryTape.parseBlocks_cleanList`,
     `DirectoryTape.flatten_parseBlocks_cleanList`, `decodeCompactRecipe_orbitCompactHead`,
     `ownerVerdictRoot_eq`, `cappedValue_eq`, `augmentedBucketLiterals_eq`,
     `ownerLeads_eq_orbit`, and `Recipe.tensor_eq_ownerPlanRecipeCounts`.
4. `privateWeight_polyJobs` replaces the vertex product of local counts with `privateWeight n
   P_loc` on the list of encoded `LocalJob` words.
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing Turing.MultiTapeTM Universal
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
open Cslib.WordRAM.RegisterTrace.Compiler.VerifierDiagram
open Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Fetch
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
open Cslib.WordRAM.RegisterTrace.Jobs Cslib.WordRAM.RegisterTrace.Jobs.Writer
open Cslib.WordRAM.Probe.NativeTraceCheck
open Cslib.Circuits.Frontier.ShrinkPacking
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.SixPartyLayout.NativeShrinkLookupBatch
open Cslib.Circuits.Arithmetic.ParseTable
open Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

/-! ### `ZMod q`-linear coordinate extracting `1 ↦ 1` from a field of characteristic `q` -/

/-- Any field `K` with `Algebra (ZMod q) K` admits a `ZMod q`-linear functional sending `1 ↦ 1`
(and hence `(m : K) ↦ (m : ZMod q)` for every natural `m`). -/
theorem exists_zmod_linear_one (q : ℕ) [Fact q.Prime] (K : Type) [Field K] [Algebra (ZMod q) K] :
    ∃ φ : K →ₗ[ZMod q] ZMod q, φ 1 = 1 := by
  have hinj : LinearMap.ker (Algebra.linearMap (ZMod q) K) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap (ZMod q) K))
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap (ZMod q) K) hinj
  refine ⟨φ, ?_⟩
  have h1 := LinearMap.congr_fun hφ (1 : ZMod q)
  simpa using h1

theorem linear_one_natCast {q : ℕ} [Fact q.Prime] {K : Type} [Field K] [Algebra (ZMod q) K]
    (φ : K →ₗ[ZMod q] ZMod q) (h1 : φ 1 = 1) (m : ℕ) :
    φ (m : K) = (m : ZMod q) := by
  simpa only [nsmul_eq_mul, h1, mul_one] using map_nsmul φ m (1 : K)

theorem linear_one_natCast_mul {q : ℕ} [Fact q.Prime] {K : Type} [Field K] [Algebra (ZMod q) K]
    (φ : K →ₗ[ZMod q] ZMod q) (m : ℕ) (x : K) :
    φ ((m : K) * x) = (m : ZMod q) * φ x := by
  simpa only [nsmul_eq_mul] using map_nsmul φ m x

/-- In positive characteristic the residue is obtained by projecting each monomial
onto a coordinate that fixes the prime field. -/
theorem reducesTo_linear_one {q : ℕ} [Fact q.Prime] {K : Type} [Field K] [Algebra (ZMod q) K]
    (φ : K →ₗ[ZMod q] ZMod q) (hφ : φ 1 = 1) {s : ℕ} (scalar : Fin s → K) (cap : ℕ) :
    CompressorMatrix.ReducesTo scalar (fun t => φ (∏ i, scalar i ^ t i)) cap := by
  intro ι _ w t k _ hk
  have h := congrArg φ hk
  rw [map_sum, linear_one_natCast φ hφ] at h
  simpa only [linear_one_natCast_mul] using h

/-! ### `FreeWindowParams` builder for a single cursor-zero lane -/

/-- Build the `FreeWindowParams` for a cursor-zero bucket `ℓ` of `augmentedFreeDiagramComputable`
with `m_lit = adviceLength sz n (2 * n - 1) R` literal words. -/
def freeWindowForLane (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (checker : Desc) (R wc sz h low clock m_lit : ℕ)
    (ν : Param (n * 2) sz n →₀ ℕ) (ℓ : ℕ) : FreeWindowParams :=
  let pad := 2 ^ (h + low) - (m_lit + clock)
  let base := ℓ * 2 ^ low
  let first := LiteralSlices.cut pad m_lit base
  let count := LiteralSlices.count pad m_lit base (2 ^ low)
  let rL := windowLinkRange emit addr sel cmp family alu w n t p pc dst adviceV.length first count
  let rG := windowGateRange emit addr sel cmp family alu w n t p pc dst checker adviceV.length R
    first count
  let qBase := R * (2 * n - 1) * 6 + R * n
  let qStart := max first qBase
  let qEnd := min (first + count) (qBase + counterSpan (n * 2) sz n)
  let querySlice := (List.range (qEnd - qStart)).map fun i =>
    let a := qStart + i
    if ha : a - qBase < counterSpan (n * 2) sz n then
      ν ((counterIndex (n * 2) sz n).symm ⟨a - qBase, ha⟩)
    else 0
  { w := w, n := n, t := t, pc := pc, origStartRow := origStartRow,
    adviceLen := adviceV.length, R := R, sz := sz, wc := wc, first := first, count := count,
    baseL := rL.1,
    addrsL := ((adviceV.map (·.1.val)).drop rL.1).take rL.2,
    valsL := ((adviceV.map (·.2.val)).drop rL.1).take rL.2,
    baseG := rG.1,
    addrsG := ((adviceV.map (·.1.val)).drop rG.1).take rG.2,
    valsG := ((adviceV.map (·.2.val)).drop rG.1).take rG.2,
    querySlice := querySlice }

theorem freeWindowForLane_count_le (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (checker : Desc) (R wc sz h low clock m_lit : ℕ)
    (ν : Param (n * 2) sz n →₀ ℕ) (ℓ : ℕ) :
    (freeWindowForLane emit addr sel cmp family alu w n t p pc origStartRow adviceV dst checker
      R wc sz h low clock m_lit ν ℓ).count ≤ 2 ^ low := by
  unfold freeWindowForLane LiteralSlices.count LiteralSlices.cut
  have hle : ∀ pad m base k : ℕ, min m (base + k - pad) - min m (base - pad) ≤ k :=
    fun _ _ _ _ => by omega
  exact hle ..

theorem freeWindowForLane_querySlice_getD (emit : EventOutput.Family)
    (addr : PublicWiring.AddressFamily) (sel : PublicWiring.SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (checker : Desc) (R wc sz h low clock m_lit : ℕ)
    (ν : Param (n * 2) sz n →₀ ℕ) (ℓ : ℕ) :
    let x := freeWindowForLane emit addr sel cmp family alu w n t p pc origStartRow adviceV dst
      checker R wc sz h low clock m_lit ν ℓ
    ∀ a, x.first ≤ a → a < x.first + x.count →
      (ha1 : R * (2 * n - 1) * 6 + R * n ≤ a) →
      (ha2 : a < R * (2 * n - 1) * 6 + R * n + counterSpan (n * 2) sz n) →
      x.querySlice.getD (a - max x.first (R * (2 * n - 1) * 6 + R * n)) 0 =
        ν ((counterIndex (n * 2) sz n).symm ⟨a - (R * (2 * n - 1) * 6 + R * n), by omega⟩) := by
  intro x a h1 h2 ha1 ha2
  set qBase := R * (2 * n - 1) * 6 + R * n
  set qStart := max x.first qBase
  set qEnd := min (x.first + x.count) (qBase + counterSpan (n * 2) sz n)
  have hlt : a - qStart < qEnd - qStart := by omega
  have hq : qStart + (a - qStart) = a := by omega
  have hsub : a - qBase < counterSpan (n * 2) sz n := by omega
  have hget : x.querySlice.getD (a - qStart) 0 =
      if ha : qStart + (a - qStart) - qBase < counterSpan (n * 2) sz n then
        ν ((counterIndex (n * 2) sz n).symm ⟨qStart + (a - qStart) - qBase, ha⟩)
      else 0 := by
    dsimp only [x, freeWindowForLane]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact hlt),
      Option.getD_some, List.getElem_map, List.getElem_range]
    rfl
  rw [hget]
  simp only [hq, hsub, ↓reduceDIte]
  rfl

/-! ### Orbit `LocalJobBase` / `LocalJobLane` assembly -/

/-- Halo bits of terminal position `x` read from `c`, encoded as `0`/`1` natural words for
`SegmentIssuer`. -/
noncomputable def orbitHaloWords {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    {r depth Wd : ℕ} (hhigh : 2 ≤ T.inputLanes r depth)
    (c : BitString (guessBitCharge T r depth (T.inputLanes r depth) Wd))
    (x : NumberedPosition (T.outputBases depth (T.inputLanes r depth)) r) : List ℕ :=
  (List.ofFn (c ∘ orbitEmbedding v e (paddedButterflyLevel hhigh T.degree) Wd x)).map Bool.toNat

private theorem decode_bool_words (bits : List Bool) :
    (bits.map Bool.toNat).map (fun w => decide (w ≠ 0)) = bits := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id bits]
  exact List.map_congr_left fun b _ => by cases b <;> rfl

theorem map_decide_ne_zero_orbitHaloWords {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    {r depth Wd : ℕ} (hhigh : 2 ≤ T.inputLanes r depth)
    (c : BitString (guessBitCharge T r depth (T.inputLanes r depth) Wd))
    (x : NumberedPosition (T.outputBases depth (T.inputLanes r depth)) r) :
    (orbitHaloWords v e hhigh c x).map (fun w => decide (w ≠ 0)) =
      List.ofFn (c ∘ orbitEmbedding v e (paddedButterflyLevel hhigh T.degree) Wd x) := by
  exact decode_bool_words _

section OrbitLocalJobs

variable {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} [IndexedTables T] (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
  {r depth : ℕ} {hhigh : 2 ≤ T.inputLanes r depth}
  {N : (paddedButterflyLevel (h := T.inputLanes r depth) hhigh T.degree).Network K}
  {I : Type} {F : I → Level (T.outputBases depth (T.inputLanes r depth)) T.degree r}
  {M : (i : I) → (F i).Network K}
  {paths : (i : I) → VertexIteration T r depth (paddedButterflyLevel hhigh T.degree) (F i)}
  {dec : SelectionDecoder (T.IterationTape r depth (T.inputLanes r depth)) I}

/-- The `(lam, b)`-dependent `LocalJobBase` for an orbit of the compressed butterfly network. -/
noncomputable def orbitLocalJobBase
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (checker innerProcessor : Desc)
    (Wd root m padded qDir low clock k wc adviceLen : ℕ)
    (startRow : RowAdjacency.Row 115 k)
    (lam : List (List Bool)) (b : Fin (T.outputBases depth (T.inputLanes r depth))) :
    LocalJobBase where
  root := root
  clockBin := m
  capBin := padded
  qDir := qDir
  head := orbitCompactHead v e fixed Wd lam b
  consts := ownerConsts (T.inputLanes r depth) low clock k wc adviceLen startRow
  checkerHdr := Cslib.Encoding.delimit (eDesc checker)
  procHdr := Cslib.Encoding.delimit (eDesc innerProcessor)
  seeds := orbitSeedBits canonicalOrders v fixed b (BitString.lsbValue (layoutBits lam))

/-- The `(lam, x)`-dependent `LocalJobLane` for a terminal vertex `x = (b, s)`. -/
noncomputable def orbitLocalJobLane
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (checker : Desc) (R wc sz low clock m_lit : ℕ)
    (ν : Param (n * 2) sz n →₀ ℕ)
    (lam : List (List Bool)) (x : NumberedPosition (T.outputBases depth (T.inputLanes r depth)) r) :
    LocalJobLane :=
  let shift := List.ofFn (T.iterationLaneEmbed r depth x.2)
  let seeds := orbitSeedBits canonicalOrders v fixed x.1 (BitString.lsbValue (layoutBits lam))
  let winParams := seeds.map fun seed =>
    if seed.1 = 0 then
      some (freeWindowForLane emit addr sel cmp family alu w n t p pc origStartRow adviceV dst
        checker R wc sz (T.inputLanes r depth) low clock m_lit ν
        (BitString.lsbValue (laneXor seed.2 shift)))
    else none
  { shift := shift, windowParams := winParams }

/-- The full `LocalJob` assembled at terminal vertex `x` for halo tape `c`, directory received
list `recv`, and claim `claim`. -/
noncomputable def orbitLocalJob
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (checker innerProcessor : Desc)
    (Wd root m padded qDir R wc sz low clock k m_lit : ℕ)
    (startRow : RowAdjacency.Row 115 k)
    (ν : Param (n * 2) sz n →₀ ℕ)
    (lam : List (List Bool))
    (c : BitString (guessBitCharge T r depth (T.inputLanes r depth) Wd))
    (x : NumberedPosition (T.outputBases depth (T.inputLanes r depth)) r)
    (recv : List Bool) {digits : ℕ} (claim : Claim (ScalarIndex.size K) digits) : LocalJob :=
  mkLocalJob
    (orbitLocalJobBase v e fixed checker innerProcessor Wd root m padded qDir low clock k wc m_lit
      startRow lam x.1)
    (orbitLocalJobLane v fixed emit addr sel cmp family alu w n t p pc origStartRow adviceV dst
      checker R wc sz low clock m_lit ν lam x)
    (CompressorClaimRow.words claim)
    (orbitHaloWords v e hhigh c x)
    recv

end OrbitLocalJobs

/-! ### Main `B2` theorem: `freeDiagramCoefficient` equals the local processor tally -/

/-- **Field-valued coefficient bridge (`B2` Step 1)**: over any field of characteristic `q` `K` with
`Algebra (ZMod q) K` and any `ZMod q`-linear functional `φ : K →ₗ[ZMod q] ZMod q` sending `1 ↦ 1`,
the wiring-record count of `diagramWords` modulo `q` equals `φ` applied to the value of
`freeCoefficientClock (R := K)`. -/
theorem card_wiringRecords_eq_phi_freeCoefficientClock
    {q : ℕ} [Fact q.Prime] {K : Type} [Field K] [Algebra (ZMod q) K]
    (φ : K →ₗ[ZMod q] ZMod q) (hφ1 : φ 1 = 1)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (s : Registers rV)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (ht1 : 1 ≤ t) (h : WriterFits rV (w + 1) n t)
    (checker processor : Desc) (src R : ℕ)
    (hn : 4096 ≤ n) (hh : 2 * ((Cslib.Encoding.delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n) (description : ℕ → ℕ) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst h
    let spec := augmentedExteriorSpec w n t s
    let Nl := nativeLayout C (rectangle C checker processor src n R).circuitBase
    let links := 2 * (PairSweep.consumerLayout C Nl.consumers).count +
      processorCount (w + 1) n t * (n / 8)
    let free := augFreeSiteCount rV (w + 1) n t s.pc C.size
    ∀ (hcap : (rectangle C checker processor src n R).checkerCount +
        processorCount (w + 1) n t ≤ R)
      {wc sz high low degree : ℕ} (ν : Param (n * 2) sz n →₀ ℕ)
      (hhigh : 2 ≤ high) (hdeg : 2 ≤ degree),
      Fits wc operandBound →
      Fits wc (NativeVerifier.space sz n (2 * n - 1) R + R * (2 * n - 1) + R +
        6 * ((2 * n - 1) + 1) + sz + 2 * n + 2) →
      (∀ a, Fits wc (ν a)) →
      ∀ (clock : ℕ), pathTicks wc sz n (2 * n - 1) R (links + free) ≤ clock →
      ∀ (adviceC : List (Fin (2 ^ (wc + 1)) × Fin (2 ^ wc))),
      (∀ e ∈ adviceC, e.1.val < 2 ^ wc) →
      ∀ (cap : adviceC.length + clock ≤ 2 ^ (high + low)),
      let F := augmentedFreeDiagramComputable emit addr sel cmp family alu w n t p s adviceV dst
        ht1 h checker processor src R hn hh hp description hcap
      Probe.adviceMemory adviceC =
        (start wc sz n (2 * n - 1) R (links + free) 0
          (freeDiagramInput wc (2 * n - 1) F ν)).mem →
      ∀ (cmpC : RowAdjacency.Family) (controlC : PublicControl.Family)
        (aluC : ExactArithmetic.Family),
      let Dg := verifierDiagram spec hn hh hp
        (augmentedReadOutputIndex rV (w + 1) n t)
        (augmentedReadOutputIndex_injective rV (w + 1) n t) description hcap
      ((wiringRecords sz (diagramWords Dg) ν).card : ZMod q) =
        φ (freeCoefficientClock (R := K) F ν hhigh hdeg clock adviceC cap
          cmpC controlC aluC).value := by
  intro C spec Nl links free hcap wc sz high low degree ν hhigh hdeg hop hf hq
    clock ht adviceC ha cap F hmem cmpC controlC aluC Dg
  rw [← card_wiringRecords_diagramWords_eq_freeCoefficientClock (R₀ := K)
    emit addr sel cmp family alu w n t p s adviceV dst ht1 h checker processor src R hn hh hp
    description hcap ν hhigh hdeg hop hf hq clock ht adviceC ha cap hmem cmpC controlC aluC,
    linear_one_natCast φ hφ1]

/-- A successful decode already identifies the terminal level. Rejected tapes
contribute zero, so any level of the same plan suffices for them. -/
noncomputable def decodedLevel {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (v : T.Valid) {r depth : ℕ} (hhigh : 2 ≤ T.inputLanes r depth)
    (width : BinaryLane.Arc (T.inputLanes r depth) T.degree (T.inputLanes r depth) → ℕ)
    (idx : Option (T.widthIteration v r depth (by omega)
      (paddedButterflyLevel hhigh T.degree) width).Index) :
    Level (T.outputBases depth (T.inputLanes r depth)) T.degree r :=
  let plan := T.widthIteration v r depth (by omega) (paddedButterflyLevel hhigh T.degree) width
  plan.final (idx.getD (Classical.choice (T.widthIteration_selects v r depth (by omega)
    (paddedButterflyLevel hhigh T.degree) width).nonempty))

/-- **Local directory-tape coefficient identity (`B2`)**: for the width-only iterated compression
of `freeCoefficientClock (R := K)`, the modulo-`q` wiring-record count equals the tally over
admitted halo tapes `c`, public-valid directory tapes `rec`, and per-vertex claims `claims` of
`privateWeight n P_loc` on the encoded compact `LocalJob` words times the residue evaluator
applied to the summed exponents. -/
theorem freeDiagramCoefficient_eq_localCoefficient
    {q : ℕ} [Fact q.Prime] {K D : Type} [Field K] [ScalarIndex K]
    [Fintype D] [DecidableEq D]
    (T : BlockTables K D) [IndexedTables T] (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    {bucketTapes relayTapes : ℕ} {BQ RQ : Type} [Fintype BQ] [Fintype RQ]
    (eBucket : BQ ↪ ℕ) (eRelay : RQ ↪ ℕ)
    (bucketMachine : MultiTapeTM bucketTapes Bool BQ)
    (relayMachine : MultiTapeTM relayTapes Bool RQ)
    {bucketThreshold relayThreshold : ℕ}
    (hBucket : VerifiesHistoryBucket bucketThreshold bucketMachine)
    (hRelay : VerifiesOldRelay relayThreshold relayMachine)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (s : Registers rV)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (hrV : 1 ≤ rV) (ht2 : 2 ≤ t) (hfit : WriterFits rV (w + 1) n t)
    (checker innerProcessor : Desc) (src R : ℕ)
    (hn : 4096 ≤ n) (hh : 2 * ((Cslib.Encoding.delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc innerProcessor).length + 64 ≤ n) (description : ℕ → ℕ)
    (origStartRow : List ℕ)
    (hstart : ∀ c : Fin (rV + 2),
      origStartRow.getD c.val 0 = (RowAdjacency.columnAt c).observe (some (.next s)))
    {c_loc d_loc : ℕ} {P_loc : Desc}
    (hLoc : ∀ (j : LocalJob) (n' : ℕ),
      c_loc * ((eLocalJob j).length + localJobLen j + 1) ^ d_loc ≤ n' ^ 20 →
        privateWeight n' P_loc [eLocalJob j] =
          (Nat.card {g : BitString (localJobLen j) //
            localJobVerdict (compactCatalog T) T.degree
              (desc eBucket eBit bucketMachine) (desc eRelay eBit relayMachine)
              emit addr sel cmp family alu p dst (j, List.ofFn g) = true} :
            ℤ)) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst hfit
    let spec := augmentedExteriorSpec w n t s
    let Nl := nativeLayout C (rectangle C checker innerProcessor src n R).circuitBase
    let links := 2 * (PairSweep.consumerLayout C Nl.consumers).count +
      processorCount (w + 1) n t * (n / 8)
    let free := augFreeSiteCount rV (w + 1) n t s.pc C.size
    ∀ (hcap : (rectangle C checker innerProcessor src n R).checkerCount +
        processorCount (w + 1) n t ≤ R)
      (hlinks : 4 * (links + free) ≤ R * (2 * n - 1) * 6)
      {wc sz r depth low clock m root Wd qDir Rc digits padded : ℕ}
      (ν : Param (n * 2) sz n →₀ ℕ)
      (hhigh : 2 ≤ T.inputLanes r depth) (hdeg : 2 ≤ T.degree)
      (hop : Fits wc operandBound)
      (hf : Fits wc (NativeVerifier.space sz n (2 * n - 1) R + R * (2 * n - 1) + R +
        6 * ((2 * n - 1) + 1) + sz + 2 * n + 2))
      (hqν : ∀ a, Fits wc (ν a))
      (hclock : pathTicks wc sz n (2 * n - 1) R (links + free) ≤ clock),
      let F_aug := augmentedFreeDiagramComputable emit addr sel cmp family alu w n t p s adviceV dst
        (by omega) hfit checker innerProcessor src R hn hh hp description hcap
      let m_lit := adviceLength sz n (2 * n - 1) R
      ∀ (hm_lit : m_lit ≤ 2 ^ wc)
        (hb_lit : ∀ a, Fits wc (freeDiagramInput wc (2 * n - 1) F_aug ν a)),
      let adviceC := literalAdvice m_lit hm_lit (freeDiagramInput wc (2 * n - 1) F_aug ν) hb_lit
      ∀ (hcapC : adviceC.length + clock ≤ 2 ^ (T.inputLanes r depth + low))
      (cmpC : RowAdjacency.Family) (controlC : PublicControl.Family)
      (aluC : ExactArithmetic.Family),
      let N := freeCoefficientClock (R := K) F_aug ν hhigh hdeg clock adviceC hcapC
        cmpC controlC aluC
      let kBus := RowAdjacency.busWidth 115 wc 0 clock
      let xStart := start wc sz n (2 * n - 1) R (links + free) 0
        (freeDiagramInput wc (2 * n - 1) F_aug ν)
      let startRow := PublicBuses.initialRow kBus (⟨0, xStart.regs⟩ : Registers 115)
      let W0 := inputPortSize (T.inputLanes r depth) low 115 kBus wc
      let plan := T.widthIteration v r depth (by omega)
        (paddedButterflyLevel hhigh T.degree) N.width
      ∀ (M : (i : plan.Index) → (plan.final i).Network K)
        (hd : T.IterationDecision v r depth (paddedButterflyLevel hhigh T.degree) N
          plan.Index plan.final M plan.paths plan.decoder)
        (fixed : ∀ i, (plan.paths i).MatchesGridWords T v N (M i) (plan.decoder.write i))
        (hval : N.value = ∑ i, (M i).value)
        (bound : ∀ i, TapeFits v e r depth (T.inputLanes r depth) Wd (plan.decoder.write i))
        (hMwidth : ∀ i e', (M i).width e' < 2 ^ qDir)
        (hMext : ∀ i, (ShrinkVertexStep.NativeChildSiteTape.tape (M i)).extent ≤ Rc)
        (profile : BorderBucketBounds m R (T.inputLanes r depth) low clock kBus wc
          (T.contractionGrowth ^ depth) (T.kernelGrowth ^ depth))
        (hBReady : bucketThreshold ≤ m) (hRReady : relayThreshold ≤ m)
        (hCompile : compileCeiling T depth W0 Wd ≤ root ^ 10)
        (hClockRoot : m ≤ root ^ 40) (hCapRoot : padded ≤ root ^ 10)
        (hLowRoot : 2 ^ low ≤ root ^ 10)
        (hFitsHid : ∀ i x,
          ((decodedSelection v fixed i).extract (laneOrders canonicalOrders) x
            (decodedBank v fixed i x)).recipe.hidden ≤ padded)
        (hClaimWidth : ∀ i x z bits c',
          ((decodedSelection v fixed i).prepared (RecordFamily.original _)).claim x
            (decodedBank v fixed i x) z bits c' < 2 ^ digits),
        let decode := (chargedDecoder v e plan.decoder bound).read
        let admit : BitString (guessBitCharge T r depth (T.inputLanes r depth) Wd) → Prop :=
          fun c => (decode c).isSome
        let lam : BitString (guessBitCharge T r depth (T.inputLanes r depth) Wd) →
            List (List Bool) :=
          fun c => (decode c).elim [] fun j => (plan.paths j).layouts
        let finalAt := fun c => decodedLevel T v hhigh N.width (decode c)
        let job := fun c u rec claim =>
          orbitLocalJob v e fixed emit addr sel cmp family alu w n t p s.pc origStartRow adviceV
            dst checker innerProcessor Wd root m padded qDir R wc sz low clock kBus m_lit startRow
            ν (lam c) c u (DirectoryTape.recvList (finalAt c) u rec) claim
        (hRoom : ∀ c, admit c → ∀ (rec : DirectoryTape.Rec
            (T.outputBases depth (T.inputLanes r depth)) T.degree r qDir Rc),
          DirectoryTape.PubOK rec →
          ∀ (claims : NumberedPosition (T.outputBases depth (T.inputLanes r depth)) r →
            Claim (ScalarIndex.size K) digits) u,
            c_loc * ((eLocalJob (job c u rec (claims u))).length +
              localJobLen (job c u rec (claims u)) + 1) ^ d_loc ≤ n ^ 20) →
        ∀ eval : (Fin (ScalarIndex.size K) → ℕ) → ZMod q,
        CompressorMatrix.ReducesTo (ScalarIndex.scalar (K := K)) eval
          (Fintype.card (NumberedPosition (T.outputBases depth (T.inputLanes r depth)) r) *
            (2 ^ digits - 1) + 1) →
        let Dg := verifierDiagram spec hn hh hp
          (augmentedReadOutputIndex rV (w + 1) n t)
          (augmentedReadOutputIndex_injective rV (w + 1) n t) description hcap
        ((wiringRecords sz (diagramWords Dg) ν).card : ZMod q) =
          ∑ c : BitString (guessBitCharge T r depth (T.inputLanes r depth) Wd),
            if admit c then
              ∑ rec : DirectoryTape.Rec (T.outputBases depth (T.inputLanes r depth)) T.degree r
                  qDir Rc,
                if DirectoryTape.PubOK rec then
                  ∑ claims : NumberedPosition (T.outputBases depth (T.inputLanes r depth)) r →
                      Claim (ScalarIndex.size K) digits,
                    ((privateWeight n P_loc
                      ((Finset.univ.toList : List (NumberedPosition
                          (T.outputBases depth (T.inputLanes r depth)) r)).map
                        fun u => eLocalJob (job c u rec (claims u))) : ℤ) : ZMod q) *
                      eval (fun i => ∑ u, (claims u i).val)
                else 0
            else 0 := by
  classical
  intro C spec Nl links free hcap hlinks
    wc sz r depth low clock m root Wd qDir Rc digits padded ν
    hhigh hdeg hop hf hqν hclock F_aug m_lit hm_lit hb_lit adviceC hcapC cmpC controlC aluC
    N kBus xStart startRow W0 plan M hd fixed hval bound hMwidth hMext profile
    hBReady hRReady hCompile hClockRoot hCapRoot hLowRoot hFitsHid hClaimWidth
    decode admit lam finalAt job hRoom eval hred Dg
  have hadvLen : adviceC.length = m_lit := by simp [adviceC, F_aug, literalAdvice]
  obtain ⟨haC, hmemC, hdense⟩ := literalAdvice_spec hm_lit hb_lit
    (fun a ha => freeDiagramInput_of_cells_le wc (2 * n - 1) F_aug ν
      (F_aug.endpoint_tape_le (by omega)) a ha)
  have hstep1 := card_wiringRecords_diagramWords_eq_freeCoefficientClock (R₀ := K)
    emit addr sel cmp family alu
    w n t p s adviceV dst (by omega) hfit checker innerProcessor src R hn hh hp description
    hcap ν hhigh hdeg hop hf hqν clock hclock adviceC haC hcapC
    (hmemC.trans (start_mem ..).symm) cmpC controlC aluC
  have hN_shift : ∀ s' a, N.width (shiftNum (T.iterationLaneEmbed r depth s') a) = N.width a :=
    fun _ _ => rfl
  have hN_W0 : ∀ a, N.width a ≤ W0 := fun a => paddedButterflyWidth_le W0 a
  have hlevel : ∀ c j, decode c = some j → plan.final j = finalAt c := by
    intro c j hj
    dsimp only [finalAt]
    rw [hj]
    rfl
  -- Local count function indexed by `(u, l, haloBits, recv, claim)`
  let cnt : (u : NumberedPosition (T.outputBases depth (T.inputLanes r depth)) r) →
      List (List Bool) →
      BitString (unionLength v e (paddedButterflyLevel hhigh T.degree) Wd (u.1, 0)) →
      List Bool → Claim (ScalarIndex.size K) digits → ℕ :=
    fun u l hbits recv claim =>
      let j_u := mkLocalJob
        (orbitLocalJobBase v e fixed checker innerProcessor Wd root m padded qDir low clock kBus
          wc m_lit startRow l u.1)
        (orbitLocalJobLane v fixed emit addr sel cmp family alu w n t p s.pc origStartRow
          adviceV dst checker R wc sz low clock m_lit ν l u)
        (CompressorClaimRow.words claim)
        ((List.ofFn hbits).map Bool.toNat)
        recv
      Nat.card {g : BitString (localJobLen j_u) //
        localJobVerdict (compactCatalog T) T.degree
          (desc eBucket eBit bucketMachine) (desc eRelay eBit relayMachine)
          emit addr sel cmp family alu p dst (j_u, List.ofFn g) = true}
  -- Reduce after summing all legal directories. Individual summands may be nonintegral.
  refine hred.directoryTally admit DirectoryTape.PubOK
    (fun c rec claims => ∏ u, cnt u (lam c)
      (c ∘ orbitEmbedding v e (paddedButterflyLevel hhigh T.degree) Wd u)
      (DirectoryTape.recvList (finalAt c) u rec) (claims u))
    (fun c rec claims => privateWeight n P_loc (Finset.univ.toList.map fun u =>
      eLocalJob (job c u rec (claims u)))) ?_ (Nat.lt_succ_self _) _ ?_
  · intro c hadm rec hpub claims
    rw [privateWeight_polyJobs eLocalJob localJobLen
      (localJobVerdict (compactCatalog T) T.degree
        (desc eBucket eBit bucketMachine) (desc eRelay eBit relayMachine)
        emit addr sel cmp family alu p dst)
      hLoc n (fun u => job c u rec (claims u)) (hRoom c hadm rec hpub claims), Nat.cast_prod]
    rfl
  simp only [Nat.cast_prod]
  refine hstep1.trans ?_
  change N.value = _
  rw [hval, (chargedDecoder v e plan.decoder bound).sum_read]
  refine DirectoryTape.sum_value_eq_directoryTally (digits := digits) plan.final M
    hMwidth hMext decode admit (fun _ => Iff.rfl) (ScalarIndex.scalar (K := K))
    (fun c => c) finalAt hlevel (orbitEmbedding v e (paddedButterflyLevel hhigh T.degree) Wd)
    (fun u c => cnt u (lam c)) ?_ ?_
  · -- On a clean directory, the local verdict counts the corresponding tensor entries.
    intro c j hj u words
    have hlam : lam c = (plan.paths j).layouts := by simp [lam, hj]
    set bund := summandBundle canonicalOrders v fixed j u
    have hR : decodeCompactRecipe (compactCatalog T) root
        (orbitCompactHead v e fixed Wd (lam c) u.1)
        (List.ofFn (c ∘ orbitEmbedding v e (paddedButterflyLevel hhigh T.degree) Wd u)) =
        bund.data.recipe := by
      rw [hlam]
      exact decodeCompactRecipe_orbitCompactHead v e fixed bound hd hN_shift hN_W0 hCompile hj u
        (decodedBank v fixed j u)
    have hdep_regs := runCompactRegs_orbitCompactHead_departure v e fixed bound hd hN_shift
      hN_W0 hCompile hj u
    rw [← hlam] at hdep_regs
    let shift := List.ofFn (T.iterationLaneEmbed r depth u.2)
    let seeds := orbitSeedBits canonicalOrders v fixed u.1 (BitString.lsbValue (layoutBits (lam c)))
    let winParams := (orbitLocalJobLane v fixed emit addr sel cmp family alu w n t p s.pc
      origStartRow adviceV dst checker R wc sz low clock m_lit ν (lam c) u).windowParams
    let lits := winParams.map
      (evalOptionWindowLits emit addr sel cmp family alu p dst
        (Cslib.Encoding.delimit (eDesc checker)) (Cslib.Encoding.delimit (eDesc innerProcessor))
        root)
    have ownerSeed := owner_eq_orbitSeedBits canonicalOrders v fixed hd hN_shift j u
    dsimp only at ownerSeed
    rw [← hlam] at ownerSeed
    have hlits : ∀ owner : {w' // (plan.paths j).place w' = u}, owner.val.1.val = 0 →
        lits.getD (bund.owners owner) [] =
          BinaryLane.NativeRetainedOldFactors.retainedBucketLiterals
            (Clock.bucketAdvice (T.inputLanes r depth) low clock adviceC
              ((numberedButterflyPosition (T.inputLanes r depth)).symm owner.val).2) := by
      intro owner hzero
      obtain ⟨hi, hcur, hlane⟩ := ownerSeed owner
      have hwin : (bund.owners owner : ℕ) < winParams.length := by
        have hlen : winParams.length = seeds.length := List.length_map ..
        exact hlen ▸ hi
      unfold lits
      rw [List.getD_map_of_lt _ _ none _ hwin]
      dsimp only [winParams, orbitLocalJobLane]
      rw [List.getD_map_of_lt _ _ (0, []) _ hi, ite_eq_left (hcur.trans hzero)]
      unfold evalOptionWindowLits
      dsimp only [Option.elim]
      have hcnt_le : (freeWindowForLane emit addr sel cmp family alu w n t p s.pc origStartRow
          adviceV dst checker R wc sz (T.inputLanes r depth) low clock m_lit ν
          (BitString.lsbValue (laneXor (seeds.getD (bund.owners owner) (0, [])).2 shift))).count
          ≤ root ^ 10 :=
        (freeWindowForLane_count_le ..).trans hLowRoot
      rw [capWindowCount_eq hcnt_le, hlane, lsbValue_ofFn_numbered]
      exact augmentedBucketLiterals_eq emit addr sel cmp family alu w n t p s adviceV dst hrV ht2
        hfit checker innerProcessor src R wc sz (T.inputLanes r depth) low clock m_lit hn hh hp
        description ν hm_lit
        ((numberedButterflyPosition (T.inputLanes r depth)).symm owner.val).2
        origStartRow hstart _ hcap hlinks hb_lit
        (freeWindowForLane_querySlice_getD emit addr sel cmp family alu w n t p s.pc origStartRow
          adviceV dst checker R wc sz (T.inputLanes r depth) low clock m_lit ν _)
    have hten := Recipe.tensor_eq_ownerPlanRecipeCounts (K := K) hhigh hdeg cmpC controlC aluC
      adviceC hcapC startRow eBucket eRelay bucketMachine relayMachine hBucket hRelay profile
      hBReady hRReady hdense bund.rep seeds shift lits
      (fun owner => (ownerSeed owner).1)
      (fun owner => (ownerSeed owner).2.1)
      (fun owner => (ownerSeed owner).2.2)
      hlits words (hFitsHid j u) (fun z => hClaimWidth j u z words)
    rw [hten]
    refine Finset.sum_congr rfl fun claim _ => ?_
    congr 2
    have hlen_eq : localJobLen (mkLocalJob
        (orbitLocalJobBase v e fixed checker innerProcessor Wd root m padded qDir low clock kBus
          wc m_lit startRow (lam c) u.1)
        (orbitLocalJobLane v fixed emit addr sel cmp family alu w n t p s.pc origStartRow
          adviceV dst checker R wc sz low clock m_lit ν (lam c) u)
        (CompressorClaimRow.words claim)
        ((List.ofFn (c ∘ orbitEmbedding v e (paddedButterflyLevel hhigh T.degree) Wd u)).map
          Bool.toNat)
        (DirectoryTape.cleanList qDir (plan.final j) (M j).width u words)) = padded :=
      cappedValue_eq hCapRoot
    have hdepOK :
        departureWidthsOK T.degree (orbitCompactHead v e fixed Wd (lam c) u.1).1.length
          (runCompactRegs (root ^ 10)
            (List.ofFn (c ∘ orbitEmbedding v e (paddedButterflyLevel hhigh T.degree) Wd u))
            (orbitCompactHead v e fixed Wd (lam c) u.1).1)
          (DirectoryTape.parseBlocks qDir (T.degree + T.degree)
            (DirectoryTape.cleanList qDir (plan.final j) (M j).width u words)) = true := by
      unfold departureWidthsOK
      rw [List.all_eq_true]
      intro k _
      rw [beq_iff_eq, hdep_regs.2 k, DirectoryTape.lsbValue_parseBlocks_cleanList
        (plan.final j) (hMwidth j) u words]
    have hslices :
        ((DirectoryTape.parseBlocks qDir (T.degree + T.degree)
          (DirectoryTape.cleanList qDir (plan.final j) (M j).width u words)).map
            Prod.snd).flatten = levelRec (plan.final j) u words :=
      DirectoryTape.flatten_parseBlocks_cleanList (plan.final j) (hMwidth j) u words
    refine (Nat.card_congr ?_).symm
    refine Equiv.subtypeEquiv (Equiv.cast (congrArg BitString hlen_eq)) fun g => ?_
    have hg_ofFn : ∀ {a b : ℕ} (hab : a = b) (x : BitString a),
        List.ofFn (Equiv.cast (congrArg BitString hab) x) = List.ofFn x := by
      intro a b hab x; subst hab; rfl
    rw [hg_ofFn hlen_eq g]
    generalize List.ofFn g = w'
    have hov : ownerVerdictRoot (desc eBucket eBit bucketMachine) (desc eRelay eBit relayMachine)
        m root =
        ownerVerdict (desc eBucket eBit bucketMachine) (desc eRelay eBit relayMachine) m := by
      funext plan' env'
      exact ownerVerdictRoot_eq _ _ hClockRoot plan' env'
    unfold localJobVerdict
    dsimp only [mkLocalJob, orbitLocalJobBase, orbitLocalJobLane]
    rw [decode_bool_words, hdepOK, Bool.true_and, hslices, hR, cappedValue_eq hCapRoot,
      hov, hadvLen]
    rfl
  · -- Every counted witness verifies the claimed departure widths.
    intro c j hj u rec claim hpub hne k
    have hlam : lam c = (plan.paths j).layouts := by simp [lam, hj]
    obtain ⟨⟨g, hg⟩⟩ := (Nat.card_ne_zero.mp hne).1
    unfold localJobVerdict at hg
    have hdep_true := (Bool.and_eq_true ..).mp hg |>.1
    unfold departureWidthsOK at hdep_true
    rw [List.all_eq_true] at hdep_true
    have hk := beq_iff_eq.mp (hdep_true k (List.mem_finRange k))
    dsimp only [mkLocalJob, orbitLocalJobBase] at hk
    rw [decode_bool_words] at hk
    have hrec_k := DirectoryTape.lsbValue_parseBlocks_departure (finalAt c) u rec hpub k
    have hreg_k := (runCompactRegs_orbitCompactHead_departure v e fixed bound hd hN_shift
      hN_W0 hCompile hj u).2 k
    rw [← hlam] at hreg_k
    exact hrec_k.symm.trans (hk.trans hreg_k)

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end
