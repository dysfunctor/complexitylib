/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalJobLaneWriter
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalOwnerPlan
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBucketLiteralWindow
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryDirectoryBlocks
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PrivateWeight
public import CslibFrontier.Computability.WordRAM.Trace.JobSegmentIssuer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime

/-!
# One fixed signed processor for the local jobs

A local job of the local verifier carries the data of one terminal vertex of the compressed
butterfly. This file fixes its format, its verdict, and one signed processor that counts the
accepted witnesses of every job.

A job is a static part followed by the guessed claims, the halo words and the received bits. The
static part is a base `LocalJobBase`, shared by a whole lane orbit, and the lane data
`LocalJobLane`. The base holds the root `root`, the clock and the witness cap in binary, the
header width `qDir` of the directory blocks, the compact head, the bucket constants, the two
description headers and the owner seeds. The encoding `eLocalJob` is exactly the bit stream
`SegmentIssuer.Segments.bits` of the six segments `localJobSegments`, so the public segment issuer
writes encoded jobs.

The verdict `localJobVerdict` parses the received bits into `d + d` directory blocks with
`DirectoryTape.parseBlocks`, checks the first `d` headers against the departure widths that the
compact registers compute, decodes the recipe, evaluates the literal windows of the cursor-zero
owners, builds the owner plan, and runs `recipeVerdict` at the witness width
`min (root ^ 10) capBin`. The register cap, the window lengths and the witness width are all at
most `root ^ 10`, and `root` is unary, so the verdict runs in time polynomial in the job length.
`exists_privateWeight_eq_card_of_polyTime` then gives one signed processor, fixed before the
private clock, whose private weight on a job is its number of accepted witnesses.

## Main definitions

* `LocalJobBase`, `LocalJob`: the base of a local job and the whole job, with encodings
  `eLocalJobBase` and `eLocalJob`.
* `localJobSegments`: the six issuer segments of a job.
* `localJobLen`: the witness width `min (root ^ 10) capBin`.
* `departureWidthsOK`, `localJobVerdict`: the departure-width check and the verdict.

## Main results

* `localJobSegments_bits`: the issuer segments emit `eLocalJob` bit for bit.
* `exists_localProcessor`: one signed processor counts the accepted witnesses of every job.
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.SignedReplay.PrivateBatch
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Universal
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.Probe.NativeTraceCheck
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

/-- The literal bits of an optional window record: `[]` without a record, and otherwise the
`augmentedBucketLiterals` of the record on the window length `min (root ^ 10) x.count`. The cap
lets the length be read in unary in time polynomial in `root`. -/
def evalOptionWindowLits (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23) (checkerHdr procHdr : List Bool)
    (root : ℕ) (ox : Option FreeWindowParams) : List Bool :=
  ox.elim [] fun x =>
    augmentedBucketLiterals emit addr sel cmp family alu p dst checkerHdr procHdr x
      (min (root ^ 10) x.count)

/-! ### The job format -/

/-- The part of a local job shared by a whole lane orbit. -/
structure LocalJobBase where
  /-- The root; unary reads are capped at `root ^ 10`. -/
  root : ℕ
  /-- The clock of the owner verdict, in binary. -/
  clockBin : ℕ
  /-- The witness cap, in binary. -/
  capBin : ℕ
  /-- The header width of a directory block. -/
  qDir : ℕ
  /-- The compact head of the recipe. -/
  head : CompactHead
  /-- The public constants of the owner leads. -/
  consts : BucketConsts
  /-- The encoded description of the checker. -/
  checkerHdr : List Bool
  /-- The encoded description of the inner processor. -/
  procHdr : List Bool
  /-- One seed per owner, in owner order. -/
  seeds : List OwnerSeed

/-- Encoding of `LocalJobBase`: `root` and `qDir` in unary, `clockBin` and `capBin` in
binary. -/
enc_structure eLocalJobBase : LocalJobBase where
  root : encUnary, clockBin : encNat, capBin : encNat, qDir : encUnary,
  head : eCompactHead, consts : eBucketConsts, checkerHdr : encBits, procHdr : encBits,
  seeds : (encList eOwnerSeed)

/-- The static part of a local job: its base and its lane data. -/
abbrev LocalJobStatic := LocalJobBase × LocalJobLane

/-- Encoding of `LocalJobStatic`. -/
abbrev eLocalJobStatic : LocalJobStatic ↪ List Bool :=
  encProd eLocalJobBase eLocalJobLane

/-- A local job: the static part, the claims, the halo words and the received bits, nested as
the segments of `SegmentIssuer.Segments.bits`. -/
abbrev LocalJob :=
  LocalJobStatic × ((List ℕ × (List ℕ × Unit)) × (List Bool × Unit))

/-- Encoding of `LocalJob`, equal to the issuer's bit stream by `localJobSegments_bits`. -/
abbrev eLocalJob : LocalJob ↪ List Bool :=
  encProd eLocalJobStatic
    (encProd
      (encProd (encList encNat) (encProd (encList encNat) encUnit))
      (encProd encBits encUnit))

/-- The local job with the given base, lane data, claims, halo words and received bits. -/
def mkLocalJob (base : LocalJobBase) (lane : LocalJobLane) (claims haloWords : List ℕ)
    (recv : List Bool) : LocalJob :=
  ((base, lane), ((claims, (haloWords, ())), (recv, ())))

/-- The six issuer segments of a local job. -/
def localJobSegments (st : LocalJobStatic) (claims haloWords : List ℕ) (recv : List Bool) :
    SegmentIssuer.Segments where
  pre := Cslib.Encoding.delimit (eLocalJobStatic st)
  claims := claims
  mid := [true, false]
  adm := haloWords
  post := [true, false, false]
  recv := recv

private theorem stream_stream_encList_encNat (l : List ℕ) :
    WordEmitter.stream true (WordEmitter.stream true (encList encNat l)) =
      SegmentIssuer.numbersBits l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [show x :: l = [x] ++ l from rfl, encList_append]
    simp only [WordEmitter.stream, ↓reduceIte, List.flatMap_append, List.flatMap_assoc] at ih ⊢
    rw [ih]
    change _ = SegmentIssuer.numberBits x ++ SegmentIssuer.numbersBits l
    congr 1
    simp [encList_cons, encList_nil, Cslib.Encoding.delimit, SegmentIssuer.numberBits,
      SegmentIssuer.digitBits, encNat_apply, List.flatMap_assoc]

/-- **The issuer segments of a job emit its encoding bit for bit.** -/
theorem localJobSegments_bits (st : LocalJobStatic) (claims haloWords : List ℕ)
    (recv : List Bool) :
    (localJobSegments st claims haloWords recv).bits =
      eLocalJob (st, ((claims, (haloWords, ())), (recv, ()))) := by
  simp only [SegmentIssuer.Segments.bits, localJobSegments, eLocalJob, encProd_apply,
    encBits_apply, encUnit_apply, List.append_nil, ← stream_stream_encList_encNat,
    Cslib.Encoding.delimit, WordEmitter.stream, ↓reduceIte, List.flatMap_append,
    List.append_assoc]
  rfl

/-! ### Parsing the directory blocks in polynomial time -/

/-- Parsing a fixed number `k` of directory blocks, as header and payload pairs, is
polynomial-time in a unary header width and the received bits. Each payload length is capped by
the remaining input, so a large header value costs nothing. -/
private theorem parseBlocks_polyTime (k : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (DirectoryTape.parseBlocks p.1 k p.2).map fun b => (b.header, b.payload))
      (encProd encUnary encBits) (encList (encProd encBits encBits)) := by
  induction k with
  | zero => exact const []
  | succ k ih =>
    have hdir := bitsTakeWithInput (snd encUnary encBits) (fst encUnary encBits)
    have hrest := bitsDropWithInput (snd encUnary encBits) (fst encUnary encBits)
    have hlen := binary_min_unary' (length_bits_comp hrest) (bitsLsbValue hdir)
    refine ((cons (encProd encBits encBits)).comp
      ((hdir.prod (bitsTakeWithInput hrest hlen)).prod
        (ih.comp ((fst encUnary encBits).prod (bitsDropWithInput hrest hlen))))).of_enc_eq fun p =>
      congrArg (encList (encProd encBits encBits)) (by
        simp only [Function.comp_apply, DirectoryTape.parseBlocks, List.map_cons]
        rw [min_comm, ← List.take_eq_take_min, ← List.drop_eq_drop_min])

private theorem jobBlocks_polyTime (k : ℕ) :
    ComputableInPolyTime
      (fun x : LocalJob × List Bool =>
        (DirectoryTape.parseBlocks x.1.1.1.qDir k x.1.2.2.1).map fun b => (b.header, b.payload))
      (encProd eLocalJob encBits) (encList (encProd encBits encBits)) :=
  (parseBlocks_polyTime k).comp
    (g := fun x : LocalJob × List Bool => (x.1.1.1.qDir, x.1.2.2.1)) (by polytime)

private theorem jobHalo_polyTime :
    ComputableInPolyTime
      (fun x : LocalJob × List Bool => x.1.2.1.2.1.map fun w => decide (w ≠ 0))
      (encProd eLocalJob encBits) encBits :=
  mapToBitsWithInput (by fun_prop) (decide_ne (snd _ encNat) (const 0))

/-! ### The verdict and the processor -/

/-- The witness width of a local job: `min (root ^ 10) capBin`. -/
def localJobLen (j : LocalJob) : ℕ :=
  let ((base, _), _) := j
  min (base.root ^ 10) base.capBin

/-- The departure check: for each `k < d`, the little-endian value of the header of block `k`
equals register `progLen - d + k`, with truncated subtraction (the callers have `d ≤ progLen`).
A missing block reads as empty and a missing register as `0`. -/
def departureWidthsOK (d progLen : ℕ) (regs : List ℕ) (blocks : List DirectoryTape.Block) :
    Bool :=
  (List.finRange d).all fun k =>
    BitString.lsbValue (blocks.getD k.val ⟨[], []⟩).header == regs.getD (progLen - d + k.val) 0

/-- **The verdict of a local job on a witness.** The received bits are parsed into `d + d`
directory blocks with header width `qDir`. The halo bits mark the nonzero halo words. The
verdict checks the departure widths (`departureWidthsOK`) against the compact registers run with
cap `root ^ 10` on the halo bits, decodes the recipe, and accepts when `recipeVerdict` accepts the
claims, the block payloads and the witness at the width `min (root ^ 10) capBin`, against the
owner verdict at the clock `clockBin` of the owner plan. The plan uses the lead `bucketLeadC`
and the literal windows `evalOptionWindowLits` of the lane. -/
noncomputable def localJobVerdict (cat : CompactCatalog) (d : ℕ) (bucket relay : Desc)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23)
    (input : LocalJob × List Bool) : Bool :=
  let (((base, lane), ((claims, haloWords, _), recv, _)), witness) := input
  let halo := haloWords.map fun x => decide (x ≠ 0)
  let regs := runCompactRegs (base.root ^ 10) halo base.head.1
  let blocks := DirectoryTape.parseBlocks base.qDir (d + d) recv
  let depOK := departureWidthsOK d base.head.1.length regs blocks
  let recSlices := (blocks.map DirectoryTape.Block.payload).flatten
  let R := decodeCompactRecipe cat base.root base.head halo
  let lits := lane.windowParams.map
    (evalOptionWindowLits emit addr sel cmp family alu p dst base.checkerHdr base.procHdr
      base.root)
  let plan := ownerPlan bucketLeadC base.consts R base.seeds lane.shift lits
  depOK &&
    recipeVerdict R (ownerVerdictRoot bucket relay base.clockBin base.root plan)
      (min (base.root ^ 10) base.capBin) claims recSlices witness

private theorem departureWidthsOK_polyTime (d : ℕ) :
    ComputableInPolyTime
      (fun x : LocalJob × List Bool =>
        departureWidthsOK d x.1.1.1.head.1.length
          (runCompactRegs (x.1.1.1.root ^ 10) (x.1.2.1.2.1.map fun w => decide (w ≠ 0))
            x.1.1.1.head.1)
          (DirectoryTape.parseBlocks x.1.1.1.qDir (d + d) x.1.2.2.1))
      (encProd eLocalJob encBits) encBool := by
  let encIn := encProd eLocalJob encBits
  have hregs : ComputableInPolyTime
      (fun x : LocalJob × List Bool =>
        runCompactRegs (x.1.1.1.root ^ 10) (x.1.2.1.2.1.map fun w => decide (w ≠ 0))
          x.1.1.1.head.1)
      encIn (encList encNat) :=
    computableInPolyTime_runCompactRegs.comp
      ((((unary_pow 10).comp (by fun_prop)).prod jobHalo_polyTime).prod (by fun_prop))
  unfold departureWidthsOK
  refine allConst (List.finRange d) fun k _ =>
    (decide_eq'
      (bitsLsbValue (listGetDWithInput (jobBlocks_polyTime (d + d)) (const k.val) ([], [])).fst')
      (listGetDWithInput hregs
        (by polytime : ComputableInPolyTime
          (fun x : LocalJob × List Bool => x.1.1.1.head.1.length - d + k.val) encIn encUnary)
        0)).of_enc_eq fun x =>
        congrArg encBool (Bool.eq_iff_iff.mpr (by
          simp only [beq_iff_eq, decide_eq_true_eq, List.getD_eq_getElem?_getD,
            List.getElem?_map]
          cases (DirectoryTape.parseBlocks x.1.1.1.qDir (d + d) x.1.2.2.1)[k.val]? <;> rfl))

private theorem computableInPolyTime_localJobVerdict (cat : CompactCatalog) (d : ℕ)
    (bucket relay : Desc)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23) :
    ComputableInPolyTime
      (localJobVerdict cat d bucket relay emit addr sel cmp family alu p dst)
      (encProd eLocalJob encBits) encBool := by
  let encIn := encProd eLocalJob encBits
  have hrecSlices : ComputableInPolyTime
      (fun x : LocalJob × List Bool =>
        ((DirectoryTape.parseBlocks x.1.1.1.qDir (d + d) x.1.2.2.1).map
          DirectoryTape.Block.payload).flatten)
      encIn encBits :=
    (bitsFlatten ((map (snd encBits encBits)).comp (jobBlocks_polyTime (d + d)))).of_enc_eq
      fun x => by
      simp only [Function.comp_apply, List.map_map]
      rfl
  have hlits : ComputableInPolyTime
      (fun x : LocalJob × List Bool =>
        x.1.1.2.windowParams.map
          (evalOptionWindowLits emit addr sel cmp family alu p dst x.1.1.1.checkerHdr
            x.1.1.1.procHdr x.1.1.1.root))
      encIn (encList encBits) := by
    have := augmentedBucketLiterals_polyTime emit addr sel cmp family alu p dst
    unfold evalOptionWindowLits
    polytime
  have hzero : ComputableInPolyTime
      (fun q : BucketConsts × ℕ × List Bool => bucketLeadC q.1 q.2.1 q.2.2)
      (encProd eBucketConsts (encProd encNat encBits)) encBits :=
    bucketLeadC_polyTime (fst _ _) (snd _ _).fst' (snd _ _).snd'
  exact (bool_and' (departureWidthsOK_polyTime d)
    (computableInPolyTime_compactLocalVerdict cat bucket relay
      (root := fun x : LocalJob × List Bool => x.1.1.1.root)
      (clockBin := fun x => x.1.1.1.clockBin) (capBin := fun x => x.1.1.1.capBin)
      (head := fun x => x.1.1.1.head)
      (claims := fun x => x.1.2.1.1) (c := fun x => x.1.1.1.consts)
      (seeds := fun x => x.1.1.1.seeds) (shift := fun x => x.1.1.2.shift) (word := fun x => x.2)
      hzero (by polytime) (by polytime) (by polytime) (by polytime) jobHalo_polyTime (by polytime)
      hrecSlices (by polytime) (by polytime) (by polytime) hlits (by polytime))).of_enc_eq
    fun x => by simp only [localJobVerdict]

/-- **One signed processor for all local jobs.** There are constants `c_loc`, `d_loc` and a
signed description `P_loc`, chosen before the private clock `n`, such that for every local job
`j` with `c_loc * ((eLocalJob j).length + 1) ^ d_loc ≤ n ^ 20`, the private weight of `P_loc` on
the encoded job is the number of witnesses of width `localJobLen j` accepted by
`localJobVerdict`. -/
theorem exists_localProcessor (cat : CompactCatalog) (d : ℕ) (bucket relay : Desc)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23) :
    ∃ (c_loc d_loc : ℕ) (P_loc : Desc), ∀ (j : LocalJob) (n : ℕ),
      c_loc * ((eLocalJob j).length + 1) ^ d_loc ≤ n ^ 20 →
        privateWeight n P_loc [eLocalJob j] =
          (Nat.card {g : BitString (localJobLen j) //
            localJobVerdict cat d bucket relay emit addr sel cmp family alu p dst
              (j, List.ofFn g) = true} : ℤ) :=
  exists_privateWeight_eq_card_of_polyTime eLocalJob localJobLen
    (by unfold localJobLen; polytime)
    (localJobVerdict cat d bucket relay emit addr sel cmp family alu p dst)
    ((computableInPolyTime_localJobVerdict cat d bucket relay emit addr sel cmp family alu p
      dst).comp (ComputableInPolyTime.of_eq fun _ => rfl))

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
