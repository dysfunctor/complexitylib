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
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WidthOnlyIteratedNetworks
public import CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.List.GetD

/-!
# Local jobs for the augmented `FreeDiagram`

The definitions below package the orbit data, window queries and directory decoding
used in the flat guard coefficient identity in `NativeLocalGuardColumn`.
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.SignedReplay.PrivateBatch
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

/-- In positive characteristic the residue is obtained by projecting each monomial
onto a coordinate that fixes the prime field. -/
theorem reducesTo_linear_one {q : ℕ} [Fact q.Prime] {K : Type} [Field K] [Algebra (ZMod q) K]
    (φ : K →ₗ[ZMod q] ZMod q) (hφ : φ 1 = 1) {s : ℕ} (scalar : Fin s → K) (cap : ℕ) :
    CompressorMatrix.ReducesTo scalar (fun t => φ (∏ i, scalar i ^ t i)) cap := by
  intro ι _ w t k _ hk
  have h := congrArg φ hk
  rw [map_sum, map_natCast' φ hφ] at h
  simpa only [← nsmul_eq_mul, map_nsmul] using h

/-! ### `FreeWindowParams` builder for a single cursor-zero lane -/

/-- Build the `FreeWindowParams` for a cursor-zero bucket `ℓ` of `augmentedFreeDiagramComputable`
with `m_lit = (NativeVerifier.packedLayout sz n (2 * n - 1) R).leaves` literal words. -/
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
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hlt),
      List.getElem_map, List.getElem_range]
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
    (startRow : PublicWiring.Row 115 k)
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
    (startRow : PublicWiring.Row 115 k)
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

/-! ### Decoding the terminal level -/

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

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end
