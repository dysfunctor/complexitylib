/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalCoefficient
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorClaimWords
public import CslibFrontier.Computability.WordRAM.Trace.JobSegmentIssuer
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeFreeDiagramEvaluator
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDirectoryTally
import CslibFrontier.Foundations.Data.List.GetD

/-!
# Local guard coefficient and flat guessed-array reindexing (`D1`)

The two guessed arrays store the claims and the admission and directory bits.
`flatGuardEquiv` splits the second array into the two tapes, and
`orbitLocalJobSegments_bits` identifies the issued bits with the local job encoding.

In `freeDiagramCoefficient_eq_localGuardFlatSum`, the coefficient clock gives the wiring
count in the compressor field. Its width plan expands the network over decoded tapes.
`DirectoryTape.sum_value_eq_directoryTally` then sums over admitted tapes, valid directories
and per-vertex claims. Every counted witness verifies its departure widths, so inconsistent
directories contribute zero. Finally, `privateWeight_polyJobs` combines the local counts.
The residue evaluator weights each term by its total exponents.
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
open Cslib.WordRAM.RegisterTrace.Jobs Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer
open Cslib.WordRAM.RegisterTrace.Jobs.Writer
open Cslib.WordRAM.Probe.NativeTraceCheck
open Cslib.Circuits.Frontier.ShrinkPacking
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
open Cslib.Circuits.Frontier.SixPartyLayout.NativeShrinkLookupBatch
open Cslib.Circuits.Arithmetic.ParseTable
open Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

/-! ### Order-invariance of `privateWeight` and `SegmentIssuer` job records -/

/-- Reindexing `Finset.univ.toList.map f` along an equivalence `e : α ≃ Fin J` into
`List.ofFn (f ∘ e.symm)` preserves `privateWeight`. -/
private theorem privateWeight_univ_toList_eq_ofFn {α : Type*} [Fintype α] {J n : ℕ} {d : Desc}
    (e : α ≃ Fin J) (f : α → List Bool) :
    privateWeight n d (Finset.univ.toList.map f) =
      privateWeight n d (List.ofFn (fun i : Fin J => f (e.symm i))) := by
  rw [privateWeight_univ, privateWeight_ofFn]
  exact Fintype.prod_equiv e _ _ fun a => by rw [e.symm_apply_apply]

section OrbitSegments

variable {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} [IndexedTables T] (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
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
  {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
  (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
  (dst : Fin 23) (checker innerProcessor : Desc)
  (Wd root m padded qDir R wc sz low clock k m_lit : ℕ)
  (startRow : RowAdjacency.Row 115 k) (ν : Param (n * 2) sz n →₀ ℕ)
  (lam : List (List Bool))
  (c : BitString (guessBitCharge T r depth (T.inputLanes r depth) Wd))
  (x : NumberedPosition (T.outputBases depth (T.inputLanes r depth)) r)
  (recv : List Bool) {digits : ℕ} (claim : Claim (ScalarIndex.size K) digits)

/-- The `SegmentIssuer.Segments` record corresponding to `orbitLocalJob`. -/
noncomputable def orbitLocalJobSegments : Segments :=
  localJobSegments
    (orbitLocalJobBase v e fixed checker innerProcessor Wd root m padded qDir low clock k wc m_lit
        startRow lam x.1,
      orbitLocalJobLane v fixed emit addr sel cmp family alu w n t p pc origStartRow adviceV
        dst checker R wc sz low clock m_lit ν lam x)
    (CompressorClaimRow.words claim)
    (orbitHaloWords v e hhigh c x)
    recv

theorem orbitLocalJobSegments_bits :
    (orbitLocalJobSegments v e fixed emit addr sel cmp family alu w n t p pc origStartRow
        adviceV dst checker innerProcessor Wd root m padded qDir R wc sz low clock k m_lit
        startRow ν lam c x recv claim).bits =
      eLocalJob (orbitLocalJob v e fixed emit addr sel cmp family alu w n t p pc origStartRow
        adviceV dst checker innerProcessor Wd root m padded qDir R wc sz low clock k m_lit
        startRow ν lam c x recv claim) :=
  localJobSegments_bits ..

end OrbitSegments

/-! ### Flat bit-array reindexing for `(c, dir)` -/

/-- Total number of single bits guessed in `cB` for the admission tape `c`, the arc directory
widths `dir.1`, and the packed received payload `dir.2`. -/
def guardBitCount (G outB deg r qDir Rc : ℕ) : ℕ :=
  G + outB * deg * 2 ^ r * qDir + Rc

/-- Extract the admission tape `c : BitString G` from the first `G` bits of `cB`. -/
def flatAdmitBits (G outB deg r qDir Rc : ℕ)
    (cB : Fin (guardBitCount G outB deg r qDir Rc) → BitString 1) : BitString G :=
  fun i => cB ((i.castAdd (outB * deg * 2 ^ r * qDir)).castAdd Rc) 0

/-- Extract the directory widths `dir.1` from positions `[G, G + outB * deg * 2^r * qDir)`. -/
def flatDirWidths (G outB deg r qDir Rc : ℕ)
    (cB : Fin (guardBitCount G outB deg r qDir Rc) → BitString 1) :
    BinaryLane.Arc outB deg r → BitString qDir :=
  fun a j => cB ((Fin.natAdd G (finProdFinEquiv (arcNumber outB deg r a, j))).castAdd Rc) 0

/-- Extract the packed payload `dir.2` from the final `Rc` bits of `cB`. -/
def flatRecPayload (G outB deg r qDir Rc : ℕ)
    (cB : Fin (guardBitCount G outB deg r qDir Rc) → BitString 1) : BitString Rc :=
  fun i => cB (Fin.natAdd (G + outB * deg * 2 ^ r * qDir) i) 0

/-- Decode a flat guessed bit array `cB` into a `DirectoryTape.Rec`. -/
def flatDirectoryRec (G outB deg r qDir Rc : ℕ)
    (cB : Fin (guardBitCount G outB deg r qDir Rc) → BitString 1) :
    DirectoryTape.Rec outB deg r qDir Rc :=
  (flatDirWidths G outB deg r qDir Rc cB, flatRecPayload G outB deg r qDir Rc cB)

/-- Equivalence between the flat single-bit array `cB` drawn by `PackedWords.code` and pairs
`(c, dir)` of an admission tape and a `DirectoryTape.Rec`. -/
noncomputable def flatGuardEquiv (G outB deg r qDir Rc : ℕ) :
    (Fin (guardBitCount G outB deg r qDir Rc) → BitString 1) ≃
      BitString G × DirectoryTape.Rec outB deg r qDir Rc :=
  let E := outB * deg * 2 ^ r
  have h1 : (Fin (G + E * qDir + Rc) → BitString 1) ≃
      BitString (G + E * qDir) × BitString Rc :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.funUnique (Fin 1) Bool)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  have h2 : BitString (G + E * qDir) ≃ BitString G × BitString (E * qDir) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  have h3 : BitString (E * qDir) ≃ (BinaryLane.Arc outB deg r → BitString qDir) :=
    ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.curry (Fin E) (Fin qDir) Bool)).trans
        (Equiv.arrowCongr (arcNumber outB deg r).symm (Equiv.refl _))
  (h1.trans (Equiv.prodCongr (h2.trans (Equiv.prodCongr (Equiv.refl _) h3)) (Equiv.refl _))).trans
    (Equiv.prodAssoc _ _ _)

theorem flatGuardEquiv_apply (G outB deg r qDir Rc : ℕ)
    (cB : Fin (guardBitCount G outB deg r qDir Rc) → BitString 1) :
    flatGuardEquiv G outB deg r qDir Rc cB =
      (flatAdmitBits G outB deg r qDir Rc cB, flatDirectoryRec G outB deg r qDir Rc cB) :=
  rfl

/-- Reindex the flat `(cA, cB)` sum guarded by `admit c ∧ PubOK dir` into the structured
`(c, dir, claims)` local tally modulo `q`. -/
private theorem flatGuard_sum_cast {q : ℕ} [Fact q.Prime] {scalars : ℕ}
    {G outB deg r qDir Rc digits : ℕ}
    (eval : (Fin scalars → ℕ) → ℕ)
    (admit : BitString G → Prop) [DecidablePred admit]
    (F : BitString G → DirectoryTape.Rec outB deg r qDir Rc →
      (NumberedPosition outB r → Claim scalars digits) → ℤ) :
    let J := outB * 2 ^ r
    let pos := positionNumber outB r
    ((∑ cA : Fin (scalars * J) → BitString digits,
        ∑ cB : Fin (guardBitCount G outB deg r qDir Rc) → BitString 1,
          let c := flatAdmitBits G outB deg r qDir Rc cB
          let dir := flatDirectoryRec G outB deg r qDir Rc cB
          if admit c ∧ DirectoryTape.PubOK dir then
            (eval (totals (guessedClaims cA)) : ℤ) *
              F c dir (fun u => guessedClaims cA (pos u))
          else 0 : ℤ) : ZMod q) =
      ∑ c : BitString G, if admit c then
        ∑ dir : DirectoryTape.Rec outB deg r qDir Rc, if DirectoryTape.PubOK dir then
          ∑ claims : NumberedPosition outB r → Claim scalars digits,
            (F c dir claims : ZMod q) *
              (eval (fun i => ∑ u, (claims u i).val) : ZMod q)
        else 0
      else 0 := by
  intro J pos
  push_cast
  rw [Finset.sum_comm]
  simp only [Finset.ite_sum_zero]
  conv_rhs => rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (flatGuardEquiv G outB deg r qDir Rc) _ _ fun cB => ?_
  refine Fintype.sum_equiv (guessedClaimsEquiv scalars digits pos) _ _ fun cA => ?_
  simp only [flatGuardEquiv_apply, totals_guessedClaims pos, guessedClaimsEquiv_apply,
    ite_and, mul_comm]

/-! ### `D1` Master Identity: `freeDiagramCoefficient` = flat `SegmentIssuer` guard sum -/

private theorem decode_bool_words (bits : List Bool) :
    (bits.map Bool.toNat).map (fun w => decide (w ≠ 0)) = bits := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id bits]
  exact List.map_congr_left fun b _ => by cases b <;> rfl

/-- **Flat `SegmentIssuer` local guard coefficient identity (`D1`)**: modulo `q`, the
wiring-record count of `diagramWords` equals the flat `(cA, cB)` sum over admitted,
`PubOK` pairs of the evaluated multiplicity times `privateWeight n P_loc` on the `List.ofFn`
list of `orbitLocalJobSegments`. -/
theorem freeDiagramCoefficient_eq_localGuardFlatSum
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
        let G := guessBitCharge T r depth (T.inputLanes r depth) Wd
        let outB := T.outputBases depth (T.inputLanes r depth)
        let J := outB * 2 ^ r
        let pos := positionNumber outB r
        let decode := (chargedDecoder v e plan.decoder bound).read
        let admit : BitString G → Prop := fun c => (decode c).isSome
        let lam : BitString G → List (List Bool) :=
          fun c => (decode c).elim [] fun j => (plan.paths j).layouts
        let finalAt := fun c => decodedLevel T v hhigh N.width (decode c)
        let segs : (Fin (ScalarIndex.size K * J) → BitString digits) →
            (Fin (guardBitCount G outB T.degree r qDir Rc) → BitString 1) → List Segments :=
          fun cA cB =>
            let c := flatAdmitBits G outB T.degree r qDir Rc cB
            let dir := flatDirectoryRec G outB T.degree r qDir Rc cB
            List.ofFn fun idx : Fin J =>
              let u := pos.symm idx
              orbitLocalJobSegments v e fixed emit addr sel cmp family alu w n t p s.pc
                origStartRow adviceV dst checker innerProcessor Wd root m padded qDir R wc sz low
                clock kBus m_lit startRow ν (lam c) c u (DirectoryTape.recvList (finalAt c) u dir)
                (guessedClaims cA idx)
        let job := fun c u dir claim =>
          orbitLocalJob v e fixed emit addr sel cmp family alu w n t p s.pc origStartRow adviceV
            dst checker innerProcessor Wd root m padded qDir R wc sz low clock kBus m_lit startRow
            ν (lam c) c u (DirectoryTape.recvList (finalAt c) u dir) claim
        (hRoom : ∀ c, admit c → ∀ (dir : DirectoryTape.Rec outB T.degree r qDir Rc),
          DirectoryTape.PubOK dir →
          ∀ (claims : NumberedPosition outB r → Claim (ScalarIndex.size K) digits) u,
            c_loc * ((eLocalJob (job c u dir (claims u))).length +
              localJobLen (job c u dir (claims u)) + 1) ^ d_loc ≤ n ^ 20) →
        ∀ eval : (Fin (ScalarIndex.size K) → ℕ) → ℕ,
        CompressorMatrix.ReducesTo (ScalarIndex.scalar (K := K)) (fun t => (eval t : ZMod q))
          (Fintype.card (NumberedPosition outB r) * (2 ^ digits - 1) + 1) →
        let Dg := verifierDiagram spec hn hh hp
          (augmentedReadOutputIndex rV (w + 1) n t)
          (augmentedReadOutputIndex_injective rV (w + 1) n t) description hcap
        ((wiringRecords sz (diagramWords Dg) ν).card : ZMod q) =
          ((∑ cA : Fin (ScalarIndex.size K * J) → BitString digits,
              ∑ cB : Fin (guardBitCount G outB T.degree r qDir Rc) → BitString 1,
                if admit (flatAdmitBits G outB T.degree r qDir Rc cB) ∧
                    DirectoryTape.PubOK (flatDirectoryRec G outB T.degree r qDir Rc cB) then
                  (eval (totals (guessedClaims cA)) : ℤ) *
                    privateWeight n P_loc ((segs cA cB).map Segments.bits)
                else 0 : ℤ) : ZMod q) := by
  classical
  intro C spec Nl links free hcap hlinks
    wc sz r depth low clock m root Wd qDir Rc digits padded ν
    hhigh hdeg hop hf hqν hclock F_aug m_lit hm_lit hb_lit adviceC hcapC cmpC controlC aluC
    N kBus xStart startRow W0 plan M hd fixed hval bound hMwidth hMext profile
    hBReady hRReady hCompile hClockRoot hCapRoot hLowRoot hFitsHid hClaimWidth
    G outB J pos decode admit lam finalAt segs job hRoom eval hred Dg
  -- Reindex the flat guard arrays before applying the directory tally.
  have flat := flatGuard_sum_cast (q := q) (G := G) (outB := outB) (deg := T.degree)
    (r := r) (qDir := qDir) (Rc := Rc) (digits := digits) eval admit
    (fun c dir claims => privateWeight n P_loc
      ((Finset.univ.toList : List (NumberedPosition outB r)).map fun u =>
        eLocalJob (job c u dir (claims u))))
  refine Eq.trans ?_ (flat.symm.trans ?_)
  swap
  · simp only [segs, job, pos, privateWeight_univ_toList_eq_ofFn (positionNumber outB r),
      List.map_ofFn, Function.comp_def, Equiv.apply_symm_apply, orbitLocalJobSegments_bits]
    rfl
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
    simp [finalAt, hj, decodedLevel, plan]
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
      rw [capWindowCount_eq (by exact (freeWindowForLane_count_le ..).trans hLowRoot),
        hlane, lsbValue_ofFn_numbered]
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
    have hslices := DirectoryTape.flatten_parseBlocks_cleanList (plan.final j) (hMwidth j) u words
    refine (Nat.card_congr ?_).symm
    refine Equiv.subtypeEquiv (Equiv.cast (congrArg BitString ?_)) fun g => ?_
    · exact cappedValue_eq hCapRoot
    have hg_ofFn : ∀ {a b : ℕ} (hab : a = b) (x : BitString a),
        List.ofFn (Equiv.cast (congrArg BitString hab) x) = List.ofFn x := by
      rintro _ _ rfl _
      rfl
    rw [hg_ofFn (b := padded) (by exact cappedValue_eq hCapRoot) g]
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
