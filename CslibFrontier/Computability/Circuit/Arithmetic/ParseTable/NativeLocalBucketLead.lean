/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalBucketHead
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalOwnersPorts
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalOwnersRetained
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedBucketBody
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketHistoryInput
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketDescriptor
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifFrame
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifSlice
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketInput
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyNativeWeightedBucket
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalButterflyNumbering

/-!
# The lead of a cursor-zero owner, computed from public constants

A cursor-zero owner of a local job sends the literal bucket lead `bucketLead` before its old
output (`portLead`). The lead consists of the framed unary width `2 * w + 16`, the framed binary
clock `3878 + serializedTicks` and the framed serialized bucket frame. This file computes it from:

* a record `BucketConsts` of public constants: the dimensions `h, low, k, w`, the clock length
  `t`, the advice length and the bits of the fixed initial row;
* the lane `ℓ` of the bucket;
* the literal bits `retainedBucketLiterals (Clock.bucketAdvice h low t advice ℓ)` of the advice
  slice of the bucket, which the caller supplies.

The register head and the clock come from the thirteen scalars of `bucketBase`
(`ofFn_retainedBucketHead`). The nine cuts are explicit, with the four ports at `0, D, 2D, 3D` of
the history tape.

## Main definitions

* `Recipe.BucketConsts`, `Recipe.eBucketConsts`: the public constants; `h, low, k, w` are unary,
  `t` and the advice length binary, the fixed row raw bits.
* `Recipe.bucketConsts`: the constants of the original public parameters.
* `Recipe.bucketFrameC`, `Recipe.bucketLeadC`: the bucket frame and the lead.

## Main results

* `Recipe.bucketLead_eq_bucketLeadC`, `Recipe.portLead_eq_bucketLeadC`: at cursor zero the lead
  of the owner is `bucketLeadC` on the constants, the lane and the literal bits of its slice.
* `Recipe.computableInPolyTime_bucketLeadC`: the lead is polynomial-time, with the lane in
  binary and the literal bits raw.
* `Recipe.length_bucketLeadC_le`: its length is polynomial in the length of the encoded input.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers Butterfly.NativeWeightedBucket
open Butterfly.Chronological.Fetch SixPartyLayout.NativeMotifInput
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked (program)
open BinaryLane BinaryLane.NativeRetainedOldFactors BucketHead

/-- The public constants of the cursor-zero bucket leads. -/
structure BucketConsts where
  /-- The butterfly height. -/
  h : ℕ
  /-- The bucket exponent: each bucket has `2 ^ low` rows. -/
  low : ℕ
  /-- The register count of a row. -/
  k : ℕ
  /-- The word width. -/
  w : ℕ
  /-- The clock length. -/
  t : ℕ
  /-- The length of the public advice. -/
  adviceLength : ℕ
  /-- The bits of the fixed initial row, `BucketLiterals.fixedWord w start`. -/
  fixedRow : List Bool
  deriving DecidableEq, Repr

/-- Encoding of the bucket constants: `h, low, k, w` in unary, the clock and advice lengths in
binary, then the fixed row as raw bits. The dimensions are unary because the head uses the powers
`2 ^ (h + low)`, `2 ^ w` and `2 ^ k`. -/
enc_structure eBucketConsts : BucketConsts where
  h : encUnary, low : encUnary, k : encUnary, w : encUnary, t : encNat,
  adviceLength : encNat, fixedRow : encBits

/-- The constants of the original public parameters. -/
def bucketConsts (h low t k w adviceLength : ℕ) (start : RowAdjacency.Row 115 k) :
    BucketConsts :=
  ⟨h, low, k, w, t, adviceLength, List.ofFn (BucketLiterals.fixedWord w start)⟩

/-- The thirteen scalars of the bucket at lane `ℓ`. -/
def BucketConsts.base (c : BucketConsts) (ℓ : ℕ) : Fin 13 → ℕ :=
  bucketBase c.h c.low c.k c.w c.t c.adviceLength ℓ

/-- The nine cuts of a bucket frame with ports of `D` bits, a fixed row of `F` bits and `L`
literal bits: the four ports at `0, D, 2D, 3D` of the history tape, the fixed row and the
literal bits on the public tape, then three empty cuts. -/
def bucketLeadCuts (D F L : ℕ) (i : Fin 9) : RawCut :=
  if i.val < 4 then ⟨true, i.val * D, D, 0⟩
  else if i.val = 4 then ⟨false, 0, F, 0⟩
  else if i.val = 5 then ⟨false, F, L, 0⟩
  else ⟨false, 0, 0, 0⟩

/-- The width `(115 + 2) * k + (w + 1)` of the fixed row, as an expression. -/
def fixedRowE : BucketExpr 13 := (115 + 2) * vK + (vW + 1)

/-- The serialized frame of the bucket at lane `ℓ` with literal bits `lits`: the gathered head,
the nine cuts, no scratch, the program words, and the fixed row followed by `lits`. -/
def bucketFrameC (c : BucketConsts) (ℓ : ℕ) (lits : List Bool) : RawFrame :=
  ⟨bucketHeadList (c.base ℓ), bucketLeadCuts (portE.eval (c.base ℓ)) (fixedRowE.eval (c.base ℓ))
    lits.length, 0, ProgramTape.words (Memory.ordinary program), c.fixedRow ++ lits⟩

/-- **The lead of the cursor-zero bucket at lane `ℓ`** with literal bits `lits`: the framed unary
width `2 * w + 16`, the framed binary clock, and the framed serialized frame. -/
noncomputable def bucketLeadC (c : BucketConsts) (ℓ : ℕ) (lits : List Bool) : List Bool :=
  delimit (encUnary (2 * c.w + 16)) ++ delimit (encNat (bucketTicksExpr.eval (c.base ℓ))) ++
    delimit (RawFrame.encoding (bucketFrameC c ℓ lits))

section Equation

/-- The public tape of a bucket is its fixed row followed by the literal bits of its slice. -/
theorem ofFn_publicTape {r k w : ℕ} (start : RowAdjacency.Row r k)
    (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) :
    List.ofFn (publicTape start slice) =
      List.ofFn (BucketLiterals.fixedWord w start) ++ retainedBucketLiterals slice := by
  unfold publicTape retainedBucketLiterals
  rw [List.ofFn_fin_append, List.ofFn_mul]
  refine congrArg (_ ++ ·) <| congrArg List.flatten
    (congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => ?_)))
  have key : finProdFinEquiv.symm (⟨i.val * w + j.val, by
      have := i.isLt; have := j.isLt; nlinarith⟩ : Fin (slice.length * w)) = (i, j) := by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    simp only [finProdFinEquiv_apply_val]
    ring
  simp only [BitString.blocksEquiv_symm_apply, key]

/-- The literal bits of a slice have `w` bits per word. -/
theorem length_retainedBucketLiterals {w : ℕ} (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) :
    (retainedBucketLiterals slice).length = slice.length * w := by
  have h := congrArg List.length (ofFn_publicTape (r := 0) (k := 0) (fun _ => 0) slice)
  simp only [List.length_ofFn, List.length_append] at h
  omega

/-- **The bucket lead at cursor zero is `bucketLeadC`** on the constants of the public
parameters, the lane, and the literal bits of the advice slice of the lane. -/
theorem bucketLead_eq_bucketLeadC {h low t k w : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (start : RowAdjacency.Row 115 k)
    (pos : Position h) (zero : pos.1.val = 0) :
    bucketLead h low t k w advice start pos (portStarts (inputPortSize h low 115 k w)) =
      bucketLeadC (bucketConsts h low t k w advice.length start) pos.2.val
        (retainedBucketLiterals (Clock.bucketAdvice h low t advice pos.2)) := by
  let slice := Clock.bucketAdvice h low t advice pos.2
  let c := bucketConsts h low t k w advice.length start
  have hlen := length_retainedBucketLiterals slice
  have hhead := ofFn_retainedBucketHead t k low pos zero advice
  have hticks := bucketTicksExpr_eval h low k w t advice.length pos.2.val pos rfl
  have hframe : historyRawFrame h low (retainedBucketHead t k pos advice low) start slice
      (Memory.ordinary program)
      (startCuts (inputPortSize h low 115 k w) (portStarts (inputPortSize h low 115 k w))) =
      bucketFrameC c pos.2.val (retainedBucketLiterals slice) := by
    unfold bucketFrameC
    rw [hlen]
    unfold historyRawFrame rawFrame
    simp only [hhead, ofFn_publicTape]
    congr 1
  unfold bucketLead bucketLeadC
  rw [← hframe, ← hticks]
  rfl

/-- **The lead of a cursor-zero owner is `bucketLeadC`**, tagged for the bucket verifier. -/
theorem portLead_eq_bucketLeadC {h low t k w : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (start : RowAdjacency.Row 115 k)
    (u : NumberedPosition h h) (zero : u.1.val = 0) :
    portLead h low t k w advice start u =
      (false, bucketLeadC (bucketConsts h low t k w advice.length start)
        ((numberedButterflyPosition h).symm u).2.val
        (retainedBucketLiterals
          (Clock.bucketAdvice h low t advice ((numberedButterflyPosition h).symm u).2))) := by
  unfold portLead
  rw [ite_eq_left zero]
  exact congrArg _ (bucketLead_eq_bucketLeadC advice start _ zero)

end Equation

section PolyTime

/-- The tuple encoding of a serialized frame: the framed head words, the framed table of nine
cuts, the framed scratch count, the framed claim words, then the raw public tape. -/
noncomputable abbrev rawFrameTupleEncoding :
    List ℕ × ((Fin 9 → RawCut) × (ℕ × (List ℕ × List Bool))) ↪ List Bool :=
  encProd (encList encNat) (encProd (encPi RawCut.encoding)
    (encProd encNat (encProd (encList encNat) encBits)))

/-- A serialized frame is the tuple encoding of its fields. -/
private theorem rawFrame_encoding_eq (f : RawFrame) :
    RawFrame.encoding f =
      rawFrameTupleEncoding (f.head, (f.cuts, (f.scratch, (f.claim, f.exterior)))) := rfl

variable {α : Type} {input : α ↪ List Bool}

private theorem rawCut_polyTime (b : Bool) {s l : α → ℕ}
    (hs : ComputableInPolyTime s input encNat) (hl : ComputableInPolyTime l input encNat) :
    ComputableInPolyTime (fun a => (⟨b, s a, l a, 0⟩ : RawCut)) input RawCut.encoding :=
  (of_eq (f := fun q : Bool × (ℕ × (ℕ × ℕ)) => (⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩ : RawCut))
    (encIn := encProd encBool (encProd encNat (encProd encNat encNat)))
    (encOut := RawCut.encoding) fun _ => rfl).comp
    ((const b).prod (hs.prod (hl.prod (const 0))))

/-- The nine cuts are polynomial-time in their binary sizes. -/
theorem bucketLeadCuts_polyTime {D F L : α → ℕ} (hD : ComputableInPolyTime D input encNat)
    (hF : ComputableInPolyTime F input encNat) (hL : ComputableInPolyTime L input encNat) :
    ComputableInPolyTime (fun a => bucketLeadCuts (D a) (F a) (L a)) input
      (encPi RawCut.encoding) := by
  refine pi fun i => ?_
  fin_cases i
  · exact rawCut_polyTime true (binary_mul' (const 0) hD) hD
  · exact rawCut_polyTime true (binary_mul' (const 1) hD) hD
  · exact rawCut_polyTime true (binary_mul' (const 2) hD) hD
  · exact rawCut_polyTime true (binary_mul' (const 3) hD) hD
  · exact rawCut_polyTime false (const 0) hF
  · exact rawCut_polyTime false hF hL
  · exact rawCut_polyTime false (const 0) (const 0)
  · exact rawCut_polyTime false (const 0) (const 0)
  · exact rawCut_polyTime false (const 0) (const 0)

/-- The thirteen scalars of computed constants and a computed binary lane. -/
theorem BucketConsts.base_polyTime {c : α → BucketConsts} {ℓ : α → ℕ}
    (hc : ComputableInPolyTime c input eBucketConsts) (hℓ : ComputableInPolyTime ℓ input encNat)
    (i : Fin 13) :
    ComputableInPolyTime (fun a => (c a).base (ℓ a) i) input encNat :=
  bucketBase_polyTime (eBucketConsts_h_polyTime hc) (eBucketConsts_low_polyTime hc)
    (eBucketConsts_k_polyTime hc) (eBucketConsts_w_polyTime hc) (eBucketConsts_t_polyTime hc)
    (eBucketConsts_adviceLength_polyTime hc) hℓ i

/-- **The bucket lead is polynomial-time** on computed constants, a computed binary lane and
computed literal bits. -/
theorem bucketLeadC_polyTime {c : α → BucketConsts} {ℓ : α → ℕ} {lits : α → List Bool}
    (hc : ComputableInPolyTime c input eBucketConsts) (hℓ : ComputableInPolyTime ℓ input encNat)
    (hlits : ComputableInPolyTime lits input encBits) :
    ComputableInPolyTime (fun a => bucketLeadC (c a) (ℓ a) (lits a)) input encBits := by
  have hb := BucketConsts.base_polyTime hc hℓ
  have hwidth : ComputableInPolyTime (fun a => 2 * (c a).w + 16) input encUnary :=
    unary_add' (unary_mul' (const 2) (eBucketConsts_w_polyTime hc)) (const 16)
  have hcuts := bucketLeadCuts_polyTime (BucketExpr.eval_polyTime hb portE)
    (BucketExpr.eval_polyTime hb fixedRowE) (unary_to_binary.comp (length_bits_comp hlits))
  have htuple : ComputableInPolyTime
      (fun a => (bucketHeadList ((c a).base (ℓ a)), (bucketLeadCuts (portE.eval ((c a).base (ℓ a)))
        (fixedRowE.eval ((c a).base (ℓ a))) (lits a).length,
        (0, (ProgramTape.words (Memory.ordinary program), (c a).fixedRow ++ lits a)))))
      input rawFrameTupleEncoding :=
    (bucketHeadList_polyTime hb).prod (hcuts.prod ((const 0).prod ((const _).prod
      (bitsAppend (eBucketConsts_fixedRow_polyTime hc) hlits))))
  have hfun : (fun a => bucketLeadC (c a) (ℓ a) (lits a)) = fun a =>
      delimit (encUnary (2 * (c a).w + 16)) ++
        delimit (encNat (bucketTicksExpr.eval ((c a).base (ℓ a)))) ++
        delimit (rawFrameTupleEncoding (bucketHeadList ((c a).base (ℓ a)),
          (bucketLeadCuts (portE.eval ((c a).base (ℓ a))) (fixedRowE.eval ((c a).base (ℓ a)))
            (lits a).length,
          (0, (ProgramTape.words (Memory.ordinary program), (c a).fixedRow ++ lits a))))) := by
    funext a
    simp only [bucketLeadC, rawFrame_encoding_eq, bucketFrameC]
  rw [hfun]
  exact bitsAppend (bitsAppend ((bitsFrame encUnary).comp hwidth)
    ((bitsFrame encNat).comp (bucketTicksExpr_polyTime hb)))
    ((bitsFrame rawFrameTupleEncoding).comp htuple)

/-- **The bucket lead is polynomial-time** in the constants (`eBucketConsts`), the binary lane
and the raw literal bits. -/
theorem computableInPolyTime_bucketLeadC :
    ComputableInPolyTime (fun p : BucketConsts × ℕ × List Bool => bucketLeadC p.1 p.2.1 p.2.2)
      (encProd eBucketConsts (encProd encNat encBits)) encBits :=
  bucketLeadC_polyTime (fst _ _) (snd _ _).fst' (snd _ _).snd'

/-- **The bucket lead has polynomial length** in the encoded constants, lane and literal bits. -/
theorem length_bucketLeadC_le : ∃ P : Polynomial ℕ, ∀ (c : BucketConsts) (ℓ : ℕ)
    (lits : List Bool), (bucketLeadC c ℓ lits).length ≤
      P.eval (encProd eBucketConsts (encProd encNat encBits) (c, ℓ, lits)).length := by
  obtain ⟨P, hP⟩ := computableInPolyTime_bucketLeadC.exists_polynomial_eval_length_le
    Polynomial.X
  exact ⟨P, fun c ℓ lits => by simpa using hP (c, ℓ, lits)⟩

end PolyTime

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
