/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.OwnerPortCounts
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BucketHeadTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# The lead of a cursor-zero bucket from public constants

A cursor-zero owner of a local job sends the literal bucket lead `Recipe.bucketLead` before its
four ports. The lead is the framed unary width `2 * w + 16`, the framed binary step budget
`PhysicalBucket.ticks` and the framed history frame, whose header is the initial register image
of the bucket verifier. This file computes the lead from

* the public constants `Recipe.BucketConsts` of the owner plan: the dimensions `h, low, k, w`,
  the clock length, the advice length and the bits of the fixed initial row;
* the lane of the bucket;
* the literal bits of the advice slice of the lane, `Recipe.bucketLiteralBits`, which the caller
  supplies.

The head and the budget are the expressions `Recipe.bucketHeadExpr` and `Recipe.bucketTicksExpr`
on the thirteen scalars `Recipe.bucketBase`. The nine cuts of the frame are the cuts of the
packet whose four ports are the slices `Recipe.portCut` of the history tape, in the port size, the
width of the fixed row and the number of literal bits. The result `Recipe.bucketLeadC` is the
cursor-zero lead that the owner plan `Recipe.ownerPlan` takes as its parameter `zeroLead`; it is
the port lead `Recipe.portLead` of every cursor-zero owner, and it is polynomial-time.

## Main definitions

* `Recipe.bucketConsts`: the constants of the public parameters.
* `Recipe.bucketLiteralBits`: the literal bits of an advice slice.
* `Recipe.bucketLeadC`: the lead of the cursor-zero bucket at a lane.

## Main results

* `Recipe.portLead_eq_bucketLeadC`: the port lead of a cursor-zero owner is `Recipe.bucketLeadC`
  on the constants, its lane and the literal bits of its advice slice.
* `Recipe.bucketLeadC_polyTime`: the lead is polynomial-time.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, proof of Theorem 14.1(2), “Checking the private counts” (p. 62)]
  [OpenAI2026HamiltonianPermanent]
-/

public section

open Cslib.BitString.TapeField

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Layers Butterfly.PhysicalBucket
open Butterfly.Chronological.Fetch SixPartyLayout.NativeMotifInput
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked (program)

/-! ### The lead -/

/-- The constants of the public parameters: the dimensions `h, low, k, w`, the clock length `t`,
the advice length and the bits of the fixed word of the initial row `start`. -/
@[expose] def bucketConsts {r : ℕ} (h low t k w adviceLength : ℕ)
    (start : PublicWiring.Row r k) : BucketConsts :=
  ⟨h, low, k, w, t, adviceLength, List.ofFn (BucketLiterals.fixedWord w start)⟩

/-- The literal bits of an advice slice: its clipped tape `PhysicalBucket.clipTape` as a list.
On the public tape of a bucket (`PhysicalBucket.publicTape`) they follow the fixed word. -/
@[expose] def bucketLiteralBits {w : ℕ} (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) :
    List Bool :=
  List.ofFn (clipTape slice)

/-- The thirteen scalars of the bucket at lane `ℓ`. -/
private def BucketConsts.base (c : BucketConsts) (ℓ : ℕ) : Fin 13 → ℕ :=
  bucketBase c.h c.low c.k c.w c.t c.adviceLength ℓ

/-- The nine cuts of a bucket frame with ports of `D` bits, a fixed row of `F` bits and `L`
literal bits: the cuts of the packet whose four ports are the slices `portCut D` of the history
tape, as in `PhysicalBucket.historyRawFrame`. -/
private def leadCuts (D F L : ℕ) : Fin 9 → RawCut :=
  (packetRefs (fixedSize := F) (clipSize := L) fun i => .hidden (portCut D i)).cuts

/-- The frame of the bucket at lane `ℓ` with literal bits `lits`: the head, the nine cuts, no
scratch, the program words, and the fixed row followed by `lits`. -/
private def leadFrame (c : BucketConsts) (ℓ : ℕ) (lits : List Bool) : RawFrame :=
  ⟨List.ofFn fun j => (bucketHeadExpr j).eval (c.base ℓ),
    leadCuts (bucketPortSizeExpr.eval (c.base ℓ)) (bucketRowWidthExpr.eval (c.base ℓ))
      lits.length,
    0, ProgramTape.words (program.map Jobs.Instruction.native), c.fixedRow ++ lits⟩

/-- **The lead of the cursor-zero bucket at lane `ℓ`** with literal bits `lits`, on the
constants `c`: the bucket request `PhysicalBucket.requestEncoding` of the unary width
`2 * w + 16`, the binary step budget and the frame, with an empty private tape. -/
noncomputable def bucketLeadC (c : BucketConsts) (ℓ : ℕ) (lits : List Bool) : List Bool :=
  requestEncoding (2 * c.w + 16, bucketTicksExpr.eval (c.base ℓ), leadFrame c ℓ lits, [])

/-! ### The equation -/

/-- The bucket lead at cursor zero is `bucketLeadC` on the constants of the public parameters,
the lane, and the literal bits of the advice slice of the lane. -/
private theorem bucketLead_eq_bucketLeadC {h low t k w : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (start : PublicWiring.Row 115 k)
    (pos : Position h) (zero : pos.1.val = 0) :
    bucketLead h low t k w advice start pos =
      bucketLeadC (bucketConsts h low t k w advice.length start) pos.2.val
        (bucketLiteralBits (Clock.bucketAdvice h low t advice pos.2)) := by
  let slice := Clock.bucketAdvice h low t advice pos.2
  let c := bucketConsts h low t k w advice.length start
  let head := (BucketVerifier.initial (instructionArea h low 115 k w slice.length
      (program.map Jobs.Instruction.native).length) pos low t 115 k inputBase
    (inputFixed h low 115 k w) (inputClip h low 115 k w) advice (fun _ => 0)
    ⟨fun _ => 0, fun _ => 0⟩ ⟨fun _ => 0, fun _ => 0⟩ ⟨fun _ => 0, fun _ => 0⟩
    ⟨fun _ => 0, fun _ => 0⟩).regs
  have hhead (j : Fin BucketVerifier.registers) :
      (bucketHeadExpr j).eval (c.base pos.2.val) = head j :=
    bucketHeadExpr_eval t k low pos zero advice j
  have hlen : (bucketLiteralBits slice).length = slice.length * w := List.length_ofFn
  have hframe : historyRawFrame h low head start slice (program.map Jobs.Instruction.native)
      (portCut (inputPortSize h low 115 k w)) =
      leadFrame c pos.2.val (bucketLiteralBits slice) := by
    rw [leadFrame, hlen]
    unfold historyRawFrame rawFrame
    simp only [hhead, publicTape, List.ofFn_fin_append]
    rfl
  unfold bucketLead bucketLeadC
  rw [← hframe, ← bucketTicksExpr_eval pos.2 low t k w advice.length]
  rfl

open BinaryLane in
/-- **The lead of a cursor-zero owner is `bucketLeadC`**: at a numbered position `u` of cursor
zero, the port lead is the bucket lead `bucketLeadC`, tagged `false` for the bucket verifier, on
the constants of the public parameters, the lane of `u` and the literal bits of its advice slice. -/
theorem portLead_eq_bucketLeadC {h low t k w : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (start : PublicWiring.Row 115 k)
    (u : NumberedPosition h h) (zero : u.1.val = 0) :
    portLead h low t k w advice start u =
      (false, bucketLeadC (bucketConsts h low t k w advice.length start)
        ((numberedButterflyPosition h).symm u).2.val
        (bucketLiteralBits
          (Clock.bucketAdvice h low t advice ((numberedButterflyPosition h).symm u).2))) := by
  rw [portLead, ite_eq_left zero]
  exact congrArg _ (bucketLead_eq_bucketLeadC advice start _ zero)

/-! ### Polynomial time -/

variable {α : Type} {input : α ↪ List Bool}

/-- The thirteen scalars of computed constants and a computed binary lane are polynomial-time
in binary. -/
private theorem base_polyTime {c : α → BucketConsts} {ℓ : α → ℕ}
    (hc : ComputableInPolyTime c input eBucketConsts) (hℓ : ComputableInPolyTime ℓ input encNat)
    (i : Fin 13) :
    ComputableInPolyTime (fun a => (c a).base (ℓ a) i) input encNat := by
  have hh := eBucketConsts_h_polyTime hc
  have hlow := eBucketConsts_low_polyTime hc
  have hk := eBucketConsts_k_polyTime hc
  have hw := eBucketConsts_w_polyTime hc
  fin_cases i <;> first
    | exact unary_to_binary.comp hh | exact unary_to_binary.comp hlow
    | exact unary_to_binary.comp hk | exact unary_to_binary.comp hw
    | exact eBucketConsts_t_polyTime hc | exact eBucketConsts_adviceLength_polyTime hc
    | exact hℓ | exact laneCarry_polyTime hh hℓ
    | exact binary_two_pow.comp hlow | exact binary_two_pow.comp hw
    | exact binary_two_pow.comp hk | exact binary_two_pow.comp (unary_add' hh hlow)
    | exact binary_two_pow.comp hh

/-- The nine cuts are polynomial-time in their binary sizes. -/
private theorem leadCuts_polyTime {D F L : α → ℕ} (hD : ComputableInPolyTime D input encNat)
    (hF : ComputableInPolyTime F input encNat) (hL : ComputableInPolyTime L input encNat) :
    ComputableInPolyTime (fun a => leadCuts (D a) (F a) (L a)) input (encPi RawCut.encoding) :=
  pi fun i => by
    fin_cases i <;> polytime [leadCuts, packetRefs, PacketRefs.cuts, FieldRef.rawCut, portCut]

/-- **The bucket lead is polynomial-time** on computed constants, a computed binary lane and
computed literal bits. -/
theorem bucketLeadC_polyTime {c : α → BucketConsts} {ℓ : α → ℕ} {lits : α → List Bool}
    (hc : ComputableInPolyTime c input eBucketConsts) (hℓ : ComputableInPolyTime ℓ input encNat)
    (hlits : ComputableInPolyTime lits input encBits) :
    ComputableInPolyTime (fun a => bucketLeadC (c a) (ℓ a) (lits a)) input encBits := by
  have hb := base_polyTime hc hℓ
  have hhead := ComputableInPolyTime.ofFn fun j => BucketExpr.eval_polyTime hb (bucketHeadExpr j)
  have hcuts := leadCuts_polyTime (BucketExpr.eval_polyTime hb bucketPortSizeExpr)
    (BucketExpr.eval_polyTime hb bucketRowWidthExpr) (unary_to_binary.comp (length_bits_comp hlits))
  have hframe := RawFrame.encoding_mk_polyTime hhead hcuts (const (encOut := encNat) 0)
    (const (encOut := encList encNat) (ProgramTape.words (program.map Jobs.Instruction.native)))
    (bitsAppend (eBucketConsts_fixedRow_polyTime hc) hlits)
  exact (of_eq (f := requestEncoding) (encOut := encBits) fun _ => rfl).comp
    ((unary_add' (unary_mul' (const 2) (eBucketConsts_w_polyTime hc)) (const 16)).prod
      ((BucketExpr.eval_polyTime hb bucketTicksExpr).prod (hframe.prod (const []))))

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
