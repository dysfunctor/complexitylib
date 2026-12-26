/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.AugmentedFreeDiagram
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.AugmentedFreeInput
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BucketLeadTable
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.ButterflyDiagramAdvice
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowLane
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.AugmentedFreeInputEq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.WordRAM.Trace.EventDecode

/-!
# The literal bits of a bucket of the augmented free diagram in polynomial time

The local verifier places the literals of the free diagram `augmentedFreeDiagram` on the rows of
the butterfly buckets. The literal bits of bucket `ℓ` are `bucketLiteralBits` of its advice slice
`Clock.bucketAdvice`. For the literal advice `literalAdvice` of the free input
`freeDiagramInput`, this slice holds the cells of the window of lane `ℓ`, so its bits are those
cells written high bit first. This file computes them from the window record `freeWindowForLane`
of the lane, in polynomial time.

`augmentedBucketLiterals` writes the cells of the window, high bit first, each in `x.wc` bits,
evaluating each cell with `evalAugFreeInput`. Its window length is an argument of its own and
not the field `count` of the record: the record is encoded by `eFreeWindowParamsBin`, with
`count` in binary, while the output has at least `count * x.wc` bits, so the length is read in
unary.

## Main definitions

* `augmentedBucketLiterals`: the high-bit-first words of a window of cells of the free input.

## Main results

* `augmentedBucketLiterals_polyTime`: `augmentedBucketLiterals` is polynomial-time in the two
  headers, the record encoded by `eFreeWindowParamsBin` and the window length in unary.
* `augmentedBucketLiterals_eq`: on the window record `freeWindowForLane` of lane `ℓ`,
  `augmentedBucketLiterals` gives the literal bits `bucketLiteralBits` of bucket `ℓ` of the
  literal advice of `freeDiagramInput`.
-/

public section

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal ComputableInPolyTime RegisterTrace
open RegisterTrace.Jobs RegisterTrace.Compiler RegisterTrace.Compiler.PairSweep
open RegisterTrace.Compiler.PublicCount RegisterTrace.Compiler.RowAdjacency
open RegisterTrace.Compiler.Butterfly
open Circuits.Arithmetic.ParseTable Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
open Circuits.Arithmetic.ParseTable.NativeLocalJob (FreeWindowParams eFreeWindowParamsBin
  eFreeWindowParamsBin_wc_polyTime eFreeWindowParamsBin_first_polyTime freeWindowForLane
  freeWindowForLane_querySlice_getD)
open Circuits.Frontier.ShrinkPacking.Recipe (bucketLiteralBits)

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23)

/-- The cells `x.first, …, x.first + count - 1` of the free input as evaluated by
`evalAugFreeInput` from the record `x`, each written high bit first in `x.wc` bits. The window
length `count` is an argument rather than `x.count`, so that `augmentedBucketLiterals_polyTime`
can read it in unary while the record keeps its binary encoding `eFreeWindowParamsBin`.
`x.count` is not read; `augmentedBucketLiterals_eq` takes `count := x.count`. -/
def augmentedBucketLiterals (checkerHdr procHdr : List Bool) (x : FreeWindowParams)
    (count : ℕ) : List Bool :=
  (List.range count).flatMap fun j =>
    BitString.binaryWord x.wc
      (evalAugFreeInput emit addr sel cmp family alu p dst checkerHdr procHdr x (x.first + j))

/-- `augmentedBucketLiterals` is polynomial-time in the two headers, the record encoded by
`eFreeWindowParamsBin` and the window length in unary. -/
theorem augmentedBucketLiterals_polyTime :
    ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × FreeWindowParams) × ℕ =>
        augmentedBucketLiterals emit addr sel cmp family alu p dst q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encBits encBits) eFreeWindowParamsBin) encUnary) encBits := by
  let encQ := encProd (encProd (encProd encBits encBits) eFreeWindowParamsBin) encUnary
  have hq := fst encQ encNat
  have hx := hq.fst'.snd'
  refine flatMapToBitsWithInput (range_binary.comp (snd _ encUnary)) ?_
  exact Complexity.binaryWord_polyTime (eFreeWindowParamsBin_wc_polyTime hx)
    ((evalAugFreeInput_polyTime emit addr sel cmp family alu p dst).comp
      (hq.fst'.fst'.prod (hx.prod
        (binary_add' (eFreeWindowParamsBin_first_polyTime hx) (snd encQ encNat)))))

/-- The literal bits of bucket `ℓ` of the literal advice of `v` are the high-bit-first `w`-bit
words of `v` on the clipped window of the bucket. -/
private theorem bucketLiteralBits_literalAdvice {h low t w m : ℕ} (hm : m ≤ 2 ^ w) (v : ℕ → ℕ)
    (hb : ∀ a < m, Fits w (v a)) (ℓ : Layers.Lane h) :
    let pad := 2 ^ (h + low) - (m + t)
    let first := LiteralSlices.cut pad m (ℓ.val * 2 ^ low)
    bucketLiteralBits (Clock.bucketAdvice h low t (literalAdvice m hm v hb) ℓ) =
      (List.range (LiteralSlices.count pad m (ℓ.val * 2 ^ low) (2 ^ low))).flatMap
        fun j => BitString.binaryWord w (v (first + j)) := by
  intro pad first
  let advice := literalAdvice m hm v hb
  have hlen : advice.length = m := List.length_ofFn
  let slice := Clock.bucketAdvice h low t advice ℓ
  have len : slice.length = LiteralSlices.count pad m (ℓ.val * 2 ^ low) (2 ^ low) := by
    simpa only [hlen] using Clock.bucketAdvice_length h low t advice ℓ
  unfold bucketLiteralBits PhysicalBucket.clipTape
  rw [BitString.ofFn_blocksEquiv_symm, List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simpa only [List.length_ofFn, List.length_map, List.length_range])
  intro j hj hj'
  simp only [List.length_ofFn] at hj
  have hjm : first + j < m :=
    (LiteralSlices.mem_slice_iff.1 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (len ▸ hj) _⟩).1
  have get : (slice[j]'hj).2.val = v (first + j) := by
    have e : slice[j]'hj = advice[first + j]'(hlen ▸ hjm) := by
      simp only [slice, Clock.bucketAdvice, List.getElem_take, List.getElem_drop, hlen]
      rfl
    rw [e]
    simp [advice, literalAdvice]
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  change List.ofFn (BitString.highBits w (slice[j]'hj).2.val) = _
  rw [get, ← EventOutput.highBits_list ⟨v (first + j), hb _ hjm⟩,
    ← BitString.binaryWord_reverse_eq_lowBits (hb _ hjm), List.reverse_reverse]

/-- **The literal bits of a bucket.** Let `r` be positive and `2 ≤ t`, let `F` be the augmented
free diagram `augmentedFreeDiagram` (under its premises `hfit`, `hn`, `hh`, `hp` and `hcap`), and
let the observed initial registers `origStartRow` be those of `s`. Let `m ≤ 2 ^ wc` and let the
first `m` cells of the free input `freeDiagramInput` of `F` fit in `wc` bits. Then on the window
record `x` that `freeWindowForLane` gives lane `ℓ`, with the header length of the checker,
`augmentedBucketLiterals` over the window length `x.count` gives the literal bits
`bucketLiteralBits` of bucket `ℓ` of the literal advice of the first `m` cells. -/
theorem augmentedBucketLiterals_eq {w n t : ℕ} (s : Registers r)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (hr : 0 < r) (ht : 2 ≤ t)
    (hfit : WriterFits r (w + 1) n t) (checker processor : Desc) (src R : ℕ)
    (hn : 4096 ≤ n) (hh : 2 * ((Encoding.delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (hcap : checkerWordCount (augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV
      dst hfit) n + processorCount (w + 1) n t ≤ R)
    {sz : ℕ} (ν : Param (n * 2) sz n →₀ ℕ) (origStartRow : List ℕ)
    (hstart : ∀ c : Fin (r + 2),
      origStartRow.getD c.val 0 = (columnAt c).observe (some (.next s)))
    {wc h low clock m : ℕ} (hm : m ≤ 2 ^ wc)
    (hb : ∀ a < m, Fits wc (freeDiagramInput (2 * n - 1) (augmentedFreeDiagram emit addr sel cmp
      family alu w n t p s adviceV dst (by omega) hfit checker processor src R hn hh hp hcap) ν a))
    (ℓ : Layers.Lane h) :
    let x := freeWindowForLane emit addr sel cmp family alu w n t p s.pc dst origStartRow adviceV
      (Encoding.delimit (eDesc checker)).length R wc sz h low clock m ν ℓ.val
    augmentedBucketLiterals emit addr sel cmp family alu p dst
        (Encoding.delimit (eDesc checker)) (Encoding.delimit (eDesc processor)) x x.count =
      bucketLiteralBits (Clock.bucketAdvice h low clock (literalAdvice m hm
        (freeDiagramInput (2 * n - 1) (augmentedFreeDiagram emit addr sel cmp family alu w n t p
          s adviceV dst (by omega) hfit checker processor src R hn hh hp hcap) ν) hb) ℓ) := by
  intro x
  rw [bucketLiteralBits_literalAdvice hm _ hb ℓ, augmentedBucketLiterals]
  refine List.flatMap_congr fun j hj => ?_
  have hlo : x.first ≤ x.first + j := Nat.le_add_right _ _
  have hhi : x.first + j < x.first + x.count :=
    Nat.add_lt_add_left (List.mem_range.1 hj) _
  exact congrArg (BitString.binaryWord wc)
    (evalAugFreeInput_eq emit addr sel cmp family alu w n t p s adviceV dst hfit checker processor
      src R hn hh hp hcap ν hr ht x hstart (x.first + j) hlo hhi
      (freeWindowForLane_querySlice_getD emit addr sel cmp family alu w n t p s.pc dst
        origStartRow adviceV _ R wc sz h low clock m ν ℓ.val (x.first + j) hlo hhi))

end Cslib.WordRAM.Probe.NativeTraceCheck

end
