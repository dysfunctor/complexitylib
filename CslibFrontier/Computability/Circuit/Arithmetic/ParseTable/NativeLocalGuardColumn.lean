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

/-!
# Local guard coefficient and flat guessed-array reindexing (`D1`)

This module connects the local directory-tape coefficient identity (`B2`) to the flat two-array
`(cA, cB)` sum issued by `SegmentIssuer` and tallied by `CompressorFieldTally`:

* `orbitLocalJobSegments` constructs the `SegmentIssuer.Segments` record whose `.bits` equals
  `eLocalJob (orbitLocalJob ...)` bit-for-bit.
* `flatGuardEquiv` reindexes a single flat bit array
  `cB : Fin (G + outB * deg * 2 ^ r * qDir + Rc) → BitString 1` into an admission tape
  `c : BitString G` and a directory-received tape `dir : DirectoryTape.Rec outB deg r qDir Rc`.
* `freeDiagramCoefficient_eq_localGuardFlatSum` proves that modulo `q`, the wiring-record count
  of `diagramWords` equals the `(cA, cB)` sum over admitted, `PubOK` pairs of the field-claim
  coordinate times `privateWeight n P_loc` on the `List.ofFn`-ordered `SegmentIssuer` job list.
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
theorem privateWeight_univ_toList_eq_ofFn {α : Type*} [Fintype α] {J n : ℕ} {d : Desc}
    (e : α ≃ Fin J) (f : α → List Bool) :
    privateWeight n d (Finset.univ.toList.map f) =
      privateWeight n d (List.ofFn (fun i : Fin J => f (e.symm i))) := by
  rw [privateWeight_univ, privateWeight_ofFn]
  exact Fintype.prod_equiv e _ _ fun a => by rw [e.symm_apply_apply]

/-- The `SegmentIssuer.Segments` record corresponding to `orbitLocalJob`. -/
noncomputable def orbitLocalJobSegments
    {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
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
    (recv : List Bool) {digits : ℕ} (claim : Claim (ScalarIndex.size K) digits) :
    Segments :=
  localJobSegments
    (orbitLocalJobBase v e fixed checker innerProcessor Wd root m padded qDir low clock k wc m_lit
        startRow lam x.1,
      orbitLocalJobLane v fixed emit addr sel cmp family alu w n t p pc origStartRow adviceV
        dst checker R wc sz low clock m_lit ν lam x)
    (CompressorClaimRow.words claim)
    (orbitHaloWords v e hhigh c x)
    recv

theorem orbitLocalJobSegments_bits
    {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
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
    (recv : List Bool) {digits : ℕ} (claim : Claim (ScalarIndex.size K) digits) :
    (orbitLocalJobSegments v e fixed emit addr sel cmp family alu w n t p pc origStartRow
        adviceV dst checker innerProcessor Wd root m padded qDir R wc sz low clock k m_lit
        startRow ν lam c x recv claim).bits =
      eLocalJob (orbitLocalJob v e fixed emit addr sel cmp family alu w n t p pc origStartRow
        adviceV dst checker innerProcessor Wd root m padded qDir R wc sz low clock k m_lit
        startRow ν lam c x recv claim) :=
  localJobSegments_bits ..

/-! ### Flat bit-array reindexing for `(c, dir)` -/

/-- Total number of single bits guessed in `cB` for the admission tape `c`, the arc directory
widths `dir.1`, and the packed received payload `dir.2`. -/
def guardBitCount (G outB deg r qDir Rc : ℕ) : ℕ :=
  G + outB * deg * 2 ^ r * qDir + Rc

/-- Extract the admission tape `c : BitString G` from the first `G` bits of `cB`. -/
def flatAdmitBits (G outB deg r qDir Rc : ℕ)
    (cB : Fin (guardBitCount G outB deg r qDir Rc) → BitString 1) : BitString G :=
  fun i => cB ⟨i.val, by unfold guardBitCount; omega⟩ 0

/-- Extract the directory widths `dir.1` from positions `[G, G + outB * deg * 2^r * qDir)`. -/
def flatDirWidths (G outB deg r qDir Rc : ℕ)
    (cB : Fin (guardBitCount G outB deg r qDir Rc) → BitString 1) :
    BinaryLane.Arc outB deg r → BitString qDir :=
  fun a j =>
    cB ⟨G + ((arcNumber outB deg r a).val * qDir + j.val), by
      have hi := (arcNumber outB deg r a).isLt
      have hj := j.isLt
      have hmul : (arcNumber outB deg r a).val * qDir + j.val <
          outB * deg * 2 ^ r * qDir := by
        have hle := Nat.mul_le_mul_right qDir (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at hle
        omega
      unfold guardBitCount
      omega⟩ 0

/-- Extract the packed payload `dir.2` from the final `Rc` bits of `cB`. -/
def flatRecPayload (G outB deg r qDir Rc : ℕ)
    (cB : Fin (guardBitCount G outB deg r qDir Rc) → BitString 1) : BitString Rc :=
  fun i => cB ⟨G + outB * deg * 2 ^ r * qDir + i.val, by
    have hi := i.isLt
    unfold guardBitCount
    omega⟩ 0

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
      (flatAdmitBits G outB deg r qDir Rc cB, flatDirectoryRec G outB deg r qDir Rc cB) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    dsimp only [flatGuardEquiv, flatAdmitBits]
    change cB _ 0 = cB _ 0
    congr 2
  · funext a j
    dsimp only [flatGuardEquiv, flatDirectoryRec, flatDirWidths]
    change cB _ 0 = cB _ 0
    congr 2
    apply Fin.ext
    simp only [Equiv.symm_symm, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd, finProdFinEquiv_apply_val]
    rw [Nat.mul_comm]
    omega
  · funext i
    dsimp only [flatGuardEquiv, flatDirectoryRec, flatRecPayload]
    change cB _ 0 = cB _ 0
    congr 2

/-- Reindex the flat `(cA, cB)` sum guarded by `admit c ∧ PubOK dir` into the structured
`(c, dir, claims)` local tally modulo `q`. -/
theorem flatGuard_sum_cast {q : ℕ} [Fact q.Prime] {scalars : ℕ}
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
  simp only [totals_guessedClaims pos, ← guessedClaimsEquiv_apply]
  rw [Fintype.sum_equiv (guessedClaimsEquiv scalars digits pos) _
    (fun claims => ∑ cB : Fin (guardBitCount G outB deg r qDir Rc) → BitString 1,
      let c := flatAdmitBits G outB deg r qDir Rc cB
      let dir := flatDirectoryRec G outB deg r qDir Rc cB
      if admit c ∧ DirectoryTape.PubOK dir then
        (eval (fun i => ∑ u, (claims u i).val) : ZMod q) *
          (F c dir claims : ZMod q)
      else 0) (fun _ => rfl)]
  rw [Finset.sum_comm]
  rw [Fintype.sum_equiv (flatGuardEquiv G outB deg r qDir Rc) _
    (fun p : BitString G × DirectoryTape.Rec outB deg r qDir Rc =>
      ∑ claims : NumberedPosition outB r → Claim scalars digits,
        if admit p.1 ∧ DirectoryTape.PubOK p.2 then
          (eval (fun i => ∑ u, (claims u i).val) : ZMod q) *
            (F p.1 p.2 claims : ZMod q)
        else 0)
    (fun cB => by simp only [flatGuardEquiv_apply])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : admit c
  · rw [ite_eq_left hc]
    refine Finset.sum_congr rfl fun dir _ => ?_
    by_cases hdir : DirectoryTape.PubOK dir
    · rw [ite_eq_left hdir]
      refine Finset.sum_congr rfl fun claims _ => ?_
      rw [ite_eq_left ⟨hc, hdir⟩, mul_comm]
    · rw [ite_eq_right hdir]
      refine Finset.sum_eq_zero fun claims _ => ?_
      exact ite_eq_right (fun h => hdir h.2)
  · rw [ite_eq_right hc]
    refine Finset.sum_eq_zero fun dir _ => Finset.sum_eq_zero fun claims _ => ?_
    exact ite_eq_right (fun h => hc h.1)

/-! ### `D1` Master Identity: `freeDiagramCoefficient` = flat `SegmentIssuer` guard sum -/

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
  have hB2 := freeDiagramCoefficient_eq_localCoefficient T v e eBucket eRelay
    bucketMachine relayMachine hBucket hRelay emit addr sel cmp family alu w n t p s adviceV dst
    hrV ht2 hfit checker innerProcessor src R hn hh hp description origStartRow hstart hLoc
    hcap hlinks ν hhigh hdeg hop hf hqν hclock hm_lit hb_lit hcapC cmpC controlC
    aluC M hd fixed hval bound hMwidth hMext profile hBReady hRReady hCompile hClockRoot hCapRoot
    hLowRoot hFitsHid hClaimWidth hRoom _ hred
  rw [hB2]
  symm
  have hseg_eq : ∀ cA cB,
      privateWeight n P_loc ((segs cA cB).map Segments.bits) =
        privateWeight n P_loc
          ((Finset.univ.toList : List (NumberedPosition outB r)).map fun u =>
            eLocalJob (job (flatAdmitBits G outB T.degree r qDir Rc cB) u
              (flatDirectoryRec G outB T.degree r qDir Rc cB) (guessedClaims cA (pos u)))) := by
    intro cA cB
    rw [privateWeight_univ_toList_eq_ofFn pos]
    congr 1
    simp only [segs, List.map_ofFn]
    congr 1
    funext idx
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact orbitLocalJobSegments_bits v e fixed emit addr sel cmp family alu w n t p s.pc
      origStartRow adviceV dst checker innerProcessor Wd root m padded qDir R wc sz low clock kBus
      m_lit startRow ν _ _ _ _ _
  have hcongr :
      (∑ cA : Fin (ScalarIndex.size K * J) → BitString digits,
        ∑ cB : Fin (guardBitCount G outB T.degree r qDir Rc) → BitString 1,
          if admit (flatAdmitBits G outB T.degree r qDir Rc cB) ∧
              DirectoryTape.PubOK (flatDirectoryRec G outB T.degree r qDir Rc cB) then
            (eval (totals (guessedClaims cA)) : ℤ) *
              privateWeight n P_loc ((segs cA cB).map Segments.bits)
          else 0) =
      ∑ cA : Fin (ScalarIndex.size K * J) → BitString digits,
        ∑ cB : Fin (guardBitCount G outB T.degree r qDir Rc) → BitString 1,
          let c := flatAdmitBits G outB T.degree r qDir Rc cB
          let dir := flatDirectoryRec G outB T.degree r qDir Rc cB
          if admit c ∧ DirectoryTape.PubOK dir then
            (eval (totals (guessedClaims cA)) : ℤ) *
              privateWeight n P_loc
                ((Finset.univ.toList : List (NumberedPosition outB r)).map fun u =>
                  eLocalJob (job c u dir (guessedClaims cA (pos u))))
          else 0 := by
    refine Finset.sum_congr rfl fun cA _ => Finset.sum_congr rfl fun cB _ => ?_
    dsimp only
    split_ifs with h
    · rw [hseg_eq cA cB]
    · rfl
  rw [hcongr]
  exact flatGuard_sum_cast (G := G) (outB := outB) (deg := T.degree) (r := r)
    (qDir := qDir) (Rc := Rc) (digits := digits)
    eval admit
    (fun c dir claims => privateWeight n P_loc
      ((Finset.univ.toList : List (NumberedPosition outB r)).map fun u =>
        eLocalJob (job c u dir (claims u))))

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
