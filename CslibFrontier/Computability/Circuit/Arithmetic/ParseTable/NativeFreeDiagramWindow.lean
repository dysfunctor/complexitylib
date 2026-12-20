/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeFreeDiagramSites
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalLiteralWindow
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeFreeDiagramEvaluator
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordInput
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordAddresses
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.CheckerPins
import all CslibFrontier.Computability.WordRAM.Trace.CheckerSlots
import all CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmented
import all CslibFrontier.Computability.WordRAM.Trace.CircuitDagBuildPolyTime
import all CslibFrontier.Computability.WordRAM.Trace.CircuitDagSliceLocality
import CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
import CslibFrontier.Computability.WordRAM.Trace.CheckerWords
import all CslibFrontier.Computability.WordRAM.Trace.JobWordEmitter
import all CslibFrontier.Computability.WordRAM.Trace.LinkerWords.PackedGraph
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleDiagram
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleLinker
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleTerminal
import all CslibFrontier.Computability.WordRAM.Trace.PackedAddress
import all CslibFrontier.Computability.WordRAM.Trace.PackedCheckerGraph
import all CslibFrontier.Computability.WordRAM.Trace.PairSweep
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepCircuit
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepMatching
import all CslibFrontier.Computability.WordRAM.Trace.TerminalFanoutPorts
import all CslibFrontier.Computability.WordRAM.Trace.VerifierDiagram
import all CslibFrontier.Computability.WordRAM.Trace.VerifierDiagramRows

/-!
# Polynomial-time local bucket literal window for the augmented `FreeDiagram`

This module completes the local bucket literal-window evaluator for
`augmentedFreeDiagramComputable`:

* `windowLinkRange` and `windowGateRange`: compute contiguous advice slices `(base, len)` of length
  `O(count)` covering all Band-1 consumer links and Band-5 checker gates touched by a bucket window
  `[first, first + count)`.
* `evalAugFreeInput`: evaluates `freeDiagramInput wc (2 * n - 1) F ν a` in polynomial time using
  only the empty-slice DAG, the two `O(count)` advice slices, and the `O(count)` query slice
  `querySlice`.
* `augmentedBucketLiterals`: emits the exact `retainedBucketLiterals` bit-string of any cursor-zero
  bucket in polynomial time (`augmentedBucketLiterals_eq`, `augmentedBucketLiterals_polyTime`).
-/

@[expose] public section

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Turing.MultiTapeTM.ComputableInPolyTime
open RegisterTrace RegisterTrace.Jobs RegisterTrace.Jobs.Writer RegisterTrace.Jobs.CheckerPins
open RegisterTrace.Compiler RegisterTrace.Compiler.PairSweep RegisterTrace.Compiler.VerifierDiagram
open RegisterTrace.Compiler.PublicCount RegisterTrace.Compiler.RowAdjacency
open RegisterTrace.Compiler.PublicBuses RegisterTrace.Compiler.EventOutput
open RegisterTrace.Compiler.PublicClock RegisterTrace.Compiler.OutputBuses
open RegisterTrace.Compiler.PublicWiring RegisterTrace.Compiler.LinkerWords
open RegisterTrace.Compiler.DagPolyTime
open Circuits.Arithmetic.ParseTable Circuits.Arithmetic.ParseTable.RecordWords
open Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
open RegisterTrace.Compiler.Butterfly RegisterTrace.Compiler.Butterfly.Clock
open scoped Nat

/-! ### Section 1: Empty-slice DAG counts, window slice ranges, and `vertBound` -/

section WindowRanges

/-- Number of outputs of `augmentedGraphCircuit` (for `W = w + 1`). -/
def augOutputCount (r W n t : ℕ) : ℕ :=
  let o1 := t * ((r + 2) * 1)
  let f1 := t * outputWidth W
  let u := writerTicks W n t
  let o2 := u * ((40 + 2) * 1)
  let f2 := u * outputWidth W
  (((o1 + f1 + 1) + (o2 + f2)) + StreamPipeline.bitCount W n t) + 1

/-- Monotone 1-Lipschitz vertex-index upper envelope for Band-5 literal addresses. -/
def vertBound (litBase n headLen a : ℕ) : ℕ :=
  let rel := a - litBase
  (rel / n) * (n / 24) + min (n / 24) (((rel % n) - headLen) / 12)

private theorem vertBound_succ (litBase n headLen a : ℕ) (hn : 4096 ≤ n)
    (hh : 2 * (headLen + 1) ≤ n) :
    vertBound litBase n headLen a ≤ vertBound litBase n headLen (a + 1) ∧
      vertBound litBase n headLen (a + 1) ≤ vertBound litBase n headLen a + 1 := by
  unfold vertBound
  dsimp only
  by_cases ha : a < litBase
  · rw [show a + 1 - litBase = a - litBase by omega]
    exact ⟨le_rfl, Nat.le_succ _⟩
  rw [show a + 1 - litBase = a - litBase + 1 by omega]
  set rel := a - litBase
  have pos : 0 < n := by omega
  have sum := Nat.mod_add_div rel n
  by_cases same : rel % n + 1 < n
  · obtain ⟨div, mod⟩ : (rel + 1) / n = rel / n ∧ (rel + 1) % n = rel % n + 1 :=
      (Nat.div_mod_unique pos).mpr ⟨by omega, same⟩
    rw [div, mod]
    omega
  · have rem := Nat.mod_lt rel pos
    obtain ⟨div, mod⟩ : (rel + 1) / n = rel / n + 1 ∧ (rel + 1) % n = 0 :=
      (Nat.div_mod_unique pos).mpr ⟨by rw [Nat.mul_succ]; omega, pos⟩
    rw [div, mod, Nat.succ_mul]
    omega

theorem vertBound_step (litBase n headLen a : ℕ) (hn : 4096 ≤ n)
    (hh : 2 * (headLen + 1) ≤ n) :
    vertBound litBase n headLen (a + 1) ≤ vertBound litBase n headLen a + 1 := by
  exact (vertBound_succ litBase n headLen a hn hh).2

theorem vertBound_mono (litBase n headLen : ℕ) (hn : 4096 ≤ n) (hh : 2 * (headLen + 1) ≤ n)
    {a b : ℕ} (hab : a ≤ b) :
    vertBound litBase n headLen a ≤ vertBound litBase n headLen b := by
  exact monotone_nat_of_le_succ (f := vertBound litBase n headLen)
    (fun i => (vertBound_succ litBase n headLen i hn hh).1) hab

theorem vertBound_add_le (litBase n headLen first j : ℕ) (hn : 4096 ≤ n)
    (hh : 2 * (headLen + 1) ≤ n) :
    vertBound litBase n headLen (first + j) ≤ vertBound litBase n headLen first + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    exact (vertBound_step litBase n headLen (first + j) hn hh).trans (Nat.succ_le_succ ih)

theorem vertBound_at_cell (litBase n headLen row col : ℕ)
    (hcol1 : headLen ≤ col) (hcol2 : col < n) (hloc : (col - headLen) / 12 < n / 24) :
    vertBound litBase n headLen (litBase + row * n + col) =
      row * (n / 24) + (col - headLen) / 12 := by
  unfold vertBound
  dsimp only
  let rel := litBase + row * n + col - litBase
  obtain ⟨div, mod⟩ : rel / n = row ∧ rel % n = col :=
    (Nat.div_mod_unique (by omega : 0 < n)).mpr
      ⟨by dsimp [rel]; rw [Nat.mul_comm n row]; omega, hcol2⟩
  rw [div, mod, Nat.min_eq_right hloc.le]

private theorem circuit_arity_add_outputs {a o : ℕ}
    (C : Cslib.Circuits.Circuit signature a o) :
    (C.code.1.map (fun g => g.2.length)).sum + C.code.2.length =
      (PairSweep.orderedConsumers C).length := by
  unfold PairSweep.orderedConsumers PairSweep.gateConsumers
  simp only [Cslib.Circuits.Circuit.code, Cslib.Circuits.Program.code_eq_ofFn_lines,
    Cslib.Circuits.Line.code, List.length_append, List.length_flatMap, List.length_ofFn,
    List.map_ofFn, Function.comp_def]
  congr 1
  rw [List.ofFn_eq_map]

/-- Empty-slice DAG cache quantities equal those of `augmentedGraphCircuit`. -/
theorem augEmptyDag_cache_eq (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (hfit : WriterFits r (w + 1) n t) :
    let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length 0 [] []
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit
    D0.cache.size D0.root = C.size ∧
      D0.cache.outputCount D0.root = augOutputCount r (w + 1) n t ∧
      D0.cache.arity D0.root + D0.cache.outputCount D0.root =
        (PairSweep.orderedConsumers C).length := by
  intro D0 C
  set D := augmentedDag emit addr sel cmp family alu w n t p s advice dst
  have hfull := augmentedDagSlice_full_eq emit addr sel cmp family alu w n t p s advice dst
  obtain ⟨hroot, -, -, hcache, -⟩ :=
    augmentedDagSlice_cache_eq emit addr sel cmp family alu w n t p s.pc dst
      advice.length 0 0 [] [] (advice.map (·.1.val)) (advice.map (·.2.val))
  rw [hfull] at hroot hcache
  obtain ⟨hsize, hout, hargs⟩ := Dag.cache_valid D D.root
  have hcode : D.code D.root = C.code :=
    augmentedDag_rootCode emit addr sel cmp family alu w n t p s advice dst hfit
  rw [hcache, hroot, hsize, hout, hargs, hcode, Cslib.Circuits.Circuit.length_argSlots]
  exact ⟨Cslib.Circuits.Circuit.length_code_fst C, List.length_ofFn, circuit_arity_add_outputs C⟩

/-- Contiguous advice slice `(base, len)` covering all Band-1 links in `[first, first + count)`. -/
def windowLinkRange (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (adviceLen first count : ℕ) : ℕ × ℕ :=
  let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
  let kLo := first / 8
  let kHi := (first + count + 7) / 8
  adviceLinkSliceRange D0 D0.cache (augmentedDagAdviceSubIdx t p) adviceLen t kLo (kHi - kLo)

/-- Contiguous advice slice `(base, len)` covering all Band-5 gates in `[first, first + count)`. -/
def windowGateRange (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (checker : Desc) (adviceLen R first count : ℕ) : ℕ × ℕ :=
  let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
  let litBase := R * (2 * n - 1) * 6
  let headLen := (Encoding.delimit (eDesc checker)).length
  let inputs := augInputCount r (w + 1) n t pc
  let gLo := vertBound litBase n headLen first - inputs
  adviceGateSliceRange D0 D0.cache (augmentedDagAdviceSubIdx t p) adviceLen t gLo (count + 1)

theorem windowLinkRange_len_le (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t) (adviceLen first count : ℕ) :
    (windowLinkRange emit addr sel cmp family alu w n t p pc dst adviceLen first count).2 ≤
      2 * count + 8 := by
  unfold windowLinkRange
  have hle := adviceLinkSliceRange_len_le emit addr sel cmp family alu w n t p pc dst ht hfit
    adviceLen 0 [] [] (first / 8) ((first + count + 7) / 8 - first / 8)
  dsimp only at hle ⊢
  omega

theorem windowGateRange_len_le (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (checker : Desc) (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    (adviceLen R first count : ℕ) :
    (windowGateRange emit addr sel cmp family alu w n t p pc dst checker adviceLen R first
        count).2 ≤ 2 * count + 4 := by
  unfold windowGateRange
  have hle := adviceGateSliceRange_len_le emit addr sel cmp family alu w n t p pc dst ht hfit
    adviceLen 0 [] []
    (vertBound (R * (2 * n - 1) * 6) n (Encoding.delimit (eDesc checker)).length first -
      augInputCount r (w + 1) n t pc)
    (count + 1)
  dsimp only at hle ⊢
  omega

/-! ### Section 2: Polynomial-time helpers for `windowLinkRange` and `windowGateRange` -/

theorem augOutputCount_polyTime (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {w n t : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime
      (fun x => augOutputCount r (w x + 1) (n x) (t x)) encIn encNat := by
  unfold augOutputCount
  have hW := unary_to_binary.comp (unary_add' hw (const 1))
  obtain ⟨ho1, hf1⟩ := clockOutputWidths_polyTime r hW ht
  obtain ⟨ho2, hf2⟩ := clockOutputWidths_polyTime 40 hW (writerTicks_polyTime hW hn ht)
  have hb := bitCount_polyTime hW hn ht
  exact binary_add' (binary_add' (binary_add' (binary_add' (binary_add' ho1 hf1) (const 1))
    (binary_add' ho2 hf2)) hb) (const 1)

end WindowRanges

/-! ### Section 3: Six-band pointwise evaluator `evalAugFreeInput` and correctness -/

section Evaluator

/-- Runtime inputs to the polynomial-time local bucket literal-window evaluator. -/
structure FreeWindowParams where
  w : ℕ
  n : ℕ
  t : ℕ
  pc : ℕ
  origStartRow : List ℕ
  adviceLen : ℕ
  R : ℕ
  sz : ℕ
  wc : ℕ
  first : ℕ
  count : ℕ
  baseL : ℕ
  addrsL : List ℕ
  valsL : List ℕ
  baseG : ℕ
  addrsG : List ℕ
  valsG : List ℕ
  querySlice : List ℕ

enc_structure eFreeWindowParams : FreeWindowParams where
  w : encUnary, n : encNat, t : encNat, pc : encNat, origStartRow : (encList encNat),
  adviceLen : encNat, R : encNat, sz : encNat, wc : encUnary, first : encNat, count : encUnary,
  baseL : encNat, addrsL : (encList encNat), valsL : (encList encNat),
  baseG : encNat, addrsG : (encList encNat), valsG : (encList encNat),
  querySlice : (encList encNat)

/-- Pick component `q ∈ {0, 1, 2, 3}` of a 4-tuple of raw graph ports. -/
def pickPairWord (tup : ℕ × ℕ × ℕ × ℕ) (q : ℕ) : ℕ :=
  let (a, b, c, d) := tup
  if q = 0 then a else if q = 1 then b else if q = 2 then c else d

/-- Band-1 evaluator (internal consumer links). -/
def evalAugBand1 (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23) (checkerHdrLen : ℕ)
    (x : FreeWindowParams) (inputs wireCount a : ℕ) : ℕ :=
  let raw := match augSlicePairWords emit addr sel cmp family alu x.w x.n x.t p x.pc dst
      x.adviceLen x.baseL x.addrsL x.valsL inputs wireCount (a / 8) with
    | some tup => pickPairWord tup ((a / 2) % 4)
    | none => 0
  let slot := PackedAddress.endpoint x.n checkerHdrLen raw
  if a % 2 = 0 then slot.1 else slot.2

/-- Band-2 evaluator (stream links). -/
def evalAugBand2 (r : ℕ) (checkerHdrLen procHdrLen : ℕ) (x : FreeWindowParams)
    (inputs Csize Lcount checkerCount a : ℕ) : ℕ :=
  let W := x.w + 1
  let i := (a - 8 * Lcount) / 4
  let slot :=
    if (a / 2) % 2 = 0 then
      let o1 := x.t * ((r + 2) * 1)
      let f1 := x.t * outputWidth W
      let u := writerTicks W x.n x.t
      let o2 := u * ((40 + 2) * 1)
      let f2 := u * outputWidth W
      PackedAddress.address x.n checkerHdrLen
        (inputs + Csize + ((o1 + f1 + 1) + (o2 + f2) + i)) 10
    else
      (checkerCount + i / (x.n / 8), processorSlotAddrFastBits procHdrLen x.n (i % (x.n / 8)))
  if a % 2 = 0 then slot.1 else slot.2

/-- Band-3 evaluator (free exterior self-links). -/
def evalAugBand3 (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23) (checkerHdrLen : ℕ)
    (x : FreeWindowParams) (inputs Csize wireCount links freeIn a : ℕ) : ℕ :=
  let W := x.w + 1
  let idx := a / 4 - links
  let slot :=
    if idx < inputs + Csize then
      let raw := (augSliceTerminalPort emit addr sel cmp family alu x.w x.n x.t p x.pc dst
        x.adviceLen 0 [] [] wireCount idx).getD 0
      PackedAddress.endpoint x.n checkerHdrLen raw
    else if idx < (inputs + Csize) + freeIn then
      let inIdx := augFreeInputAt r W x.n x.t x.pc (idx - (inputs + Csize))
      PackedAddress.address x.n checkerHdrLen inIdx 9
    else
      let outIdx := augFreeOutputAt r W x.n x.t (idx - ((inputs + Csize) + freeIn))
      PackedAddress.address x.n checkerHdrLen (inputs + Csize + outIdx) 10
  if a % 2 = 0 then slot.1 else slot.2

/-- Band-5 evaluator (literal template cells for checker and processor rows). -/
def evalAugBand5 (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23) (checkerHdr procHdr : List Bool)
    (x : FreeWindowParams) (inputs Csize wireCount V checkerCount litBase a : ℕ) : ℕ :=
  let W := x.w + 1
  let headLen := checkerHdr.length
  let cap := x.n / 24
  let rel := a - litBase
  let row := rel / x.n
  let col := rel % x.n
  if checkerCount ≤ row then
    (processorRowLiteralBits procHdr x.n col).toNat
  else if col < headLen then
    (checkerHdr.getD col false).toNat
  else
    let off := col - headLen
    let localIdx := off / 12
    let f := off % 12
    let v := row * cap + localIdx
    if localIdx < cap ∧ v < V then
      if f = 0 then 1
      else if f ≤ 8 then
        let mask :=
          if v < inputs then 165
          else if v < inputs + Csize then
            match augSliceGateDesc emit addr sel cmp family alu x.w x.n x.t p x.pc dst x.adviceLen
                x.baseG x.addrsG x.valsG (v - inputs) with
            | some (op, _) => opMask op
            | none => 0
          else if v < wireCount then 153
          else 129
        (mask.testBit (f - 1)).toNat
      else if f = 9 then
        if v < inputs then
          ((evalAugInputPin r W x.n x.t x.pc x.origStartRow v).getD false).toNat
        else 0
      else if f = 10 then
        if inputs + Csize ≤ v ∧ v < wireCount then
          ((evalAugOutputPin r W x.n x.t (v - (inputs + Csize))).getD false).toNat
        else 0
      else 0
    else 0

/-- Evaluate one memory cell `a` of `freeDiagramInput wc (2 * n - 1) F ν` across all 6 bands. -/
def evalAugFreeInput (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23) (checkerHdr procHdr : List Bool)
    (x : FreeWindowParams) (a : ℕ) : ℕ :=
  let W := x.w + 1
  let D0 := augmentedDagSlice emit addr sel cmp family alu x.w x.n x.t p x.pc dst x.adviceLen
    0 [] []
  let K0 := D0.cache
  let inputs := augInputCount r W x.n x.t x.pc
  let outputs := augOutputCount r W x.n x.t
  let Csize := K0.size D0.root
  let Lcount := K0.arity D0.root + K0.outputCount D0.root
  let wireCount := inputs + Csize + outputs
  let V := wireCount + Lcount
  let cap := x.n / 24
  let checkerCount := (V + cap - 1) / cap
  let links := 2 * Lcount + StreamPipeline.bitCount W x.n x.t
  let freeIn := augFreeInputCount r W x.n x.t x.pc
  let free := augFreeSiteCount r W x.n x.t x.pc Csize
  let litBase := x.R * (2 * x.n - 1) * 6
  let qBase := litBase + x.R * x.n
  if a < 8 * Lcount then
    evalAugBand1 emit addr sel cmp family alu p dst checkerHdr.length x inputs wireCount a
  else if a < 4 * links then
    evalAugBand2 r checkerHdr.length procHdr.length x inputs Csize Lcount checkerCount a
  else if a < 4 * (links + free) then
    evalAugBand3 emit addr sel cmp family alu p dst checkerHdr.length x inputs Csize wireCount
      links freeIn a
  else if a < litBase then
    0
  else if a < qBase then
    evalAugBand5 emit addr sel cmp family alu p dst checkerHdr procHdr x inputs Csize wireCount V
      checkerCount litBase a
  else if a < qBase + counterSpan (x.n * 2) x.sz x.n then
    x.querySlice.getD (a - max x.first qBase) 0
  else 0

/-! #### Band-by-band helper lemmas for `evalAugFreeInput_eq` -/

private theorem recordSlots_getElem? {α : Type} (k : Kind) (p : Fin 3 → α) (f : ℕ)
    (hf : f < 12) :
    ((recordSlots k p).map (Sum.elim id fun _ => false))[f]? =
      some (if f = 0 then true
            else if f ≤ 8 then k.mask.testBit (f - 1)
            else false) := by
  unfold recordSlots
  simp only [List.map_cons, List.map_append, List.map_ofFn, Sum.elim_inl, id_eq, Function.comp_def,
    Sum.elim_inr]
  cases f with
  | zero => simp
  | succ f' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.getElem?_cons_succ]
    by_cases h8 : f' + 1 ≤ 8
    · rw [ite_eq_left h8, List.getElem?_append_left (by simp; omega), List.getElem?_ofFn,
        dite_eq_left (by omega)]
      congr 1
      have := Kind.mask_pin k ⟨f', by omega⟩
      simpa using this.symm
    · rw [ite_eq_right h8, List.getElem?_append_right (by simp; omega), List.length_ofFn,
        List.getElem?_ofFn, dite_eq_left (by omega)]

private theorem flatMap_recordSlots_getElem? {α : Type}
    (vs : List (Kind × (Fin 3 → α))) (off : ℕ) :
    ((vs.flatMap fun v => recordSlots v.1 v.2).map (Sum.elim id fun _ => false))[off]? =
      if h : off / 12 < vs.length then
        some (if off % 12 = 0 then true
              else if off % 12 ≤ 8 then (vs[off / 12]'h).1.mask.testBit (off % 12 - 1)
              else false)
      else none := by
  rw [List.getElem?_map, getElem?_flatMap_div_mod _ _ (by decide : 0 < 12)
    (fun _ _ => by simp [recordSlots])]
  split
  · rw [← List.getElem?_map]
    exact recordSlots_getElem? _ _ _ (Nat.mod_lt _ (by decide))
  · rfl

private theorem checkerSlots_literal_getElem? {α : Type} (checker : Desc) (n : ℕ)
    (vs : List (Kind × (Fin 3 → α))) (col : ℕ) :
    (((checkerSlots checker n vs).map (Sum.elim id fun _ => false))[col]?).getD false =
      let headLen := (Encoding.delimit (eDesc checker)).length
      if col < headLen then (Encoding.delimit (eDesc checker)).getD col false
      else
        let off := col - headLen
        if h : off / 12 < vs.length then
          if off % 12 = 0 then true
          else if off % 12 ≤ 8 then (vs[off / 12]'h).1.mask.testBit (off % 12 - 1)
          else false
        else false := by
  unfold checkerSlots
  dsimp only
  rw [slotLiteral_getD, flatMap_recordSlots_getElem?]
  split
  · rfl
  · split <;> rfl

private theorem checkerLiteral_eq_closed {a o : ℕ} (C : Cslib.Circuits.Circuit signature a o)
    (checker : Desc) (n row col : ℕ)
    (hrow : row < (a + C.size + o + (orderedConsumers C).length) ⌈/⌉ (n / 24)) :
    checkerLiteral C checker n (row, col) =
      let headLen := (Encoding.delimit (eDesc checker)).length
      let cap := n / 24
      if col < headLen then (Encoding.delimit (eDesc checker)).getD col false
      else
        let off := col - headLen
        let localIdx := off / 12
        let f := off % 12
        let v := row * cap + localIdx
        if h : localIdx < cap ∧ v < checkerVertexCount C then
          if f = 0 then true
          else if f ≤ 8 then (circuitKind C ⟨v, h.2⟩).mask.testBit (f - 1)
          else false
        else false := by
  unfold checkerLiteral checkerWords
  dsimp only
  set recs := checkerRecords C
  have hrow' : row < (vertexBatches n recs).length := by
    rwa [vertexBatches_length, checkerRecords_length]
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hrow',
    vertexBatches_getElem, Nat.mul_comm (n / 24) row]
  simp only [Option.map_some, Option.bind_some]
  rw [checkerSlots_literal_getElem?]
  dsimp only
  by_cases h1 : col < (Encoding.delimit (eDesc checker)).length
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    set off := col - (Encoding.delimit (eDesc checker)).length
    have hvalid :
        off / 12 < ((recs.drop (row * (n / 24))).take (n / 24)).length ↔
          off / 12 < n / 24 ∧ row * (n / 24) + off / 12 <
            checkerVertexCount C := by
      rw [List.length_take, List.length_drop, Nat.lt_min, Nat.lt_sub_iff_add_lt',
        checkerRecords_length]
    split
    next h =>
      rw [dite_eq_left (hvalid.mp h), List.getElem_take, List.getElem_drop]
      simp only [recs, checkerRecords, List.getElem_ofFn]
    next h => rw [dite_eq_right (mt hvalid.mpr h)]

private theorem circuitKind_eq_closed {a o : ℕ} (C : Cslib.Circuits.Circuit signature a o)
    (v : Fin (checkerVertexCount C)) :
    (circuitKind C v).mask =
      if h1 : v.val < a then 165
      else if h2 : v.val < a + C.size then opMask (C.program.lines ⟨v.val - a, by omega⟩).op
      else if v.val < a + C.size + o then 153
      else 129 := by
  unfold circuitKind
  split_ifs <;> rfl

private theorem rectanglePin_eq_closed {a o R n : ℕ} (C : Cslib.Circuits.Circuit signature a o)
    (checker processor : Desc) (src : ℕ) (spec : ExteriorSpec a o) (hn : 24 ≤ n)
    (hh : 2 * ((Encoding.delimit (eDesc checker)).length + 1) ≤ n)
    (hR : (rectangle C checker processor src n R).checkerCount ≤ R)
    (s : LinkerWords.Slot R n) :
    rectanglePin spec hn hh hR s =
      let headLen := (Encoding.delimit (eDesc checker)).length
      let cap := n / 24
      if s.2.val < headLen then none
      else
        let off := s.2.val - headLen
        let localIdx := off / 12
        let f := off % 12
        let v := s.1.val * cap + localIdx
        if h1 : localIdx < cap ∧ f = 9 ∧ v < a then
          spec.input ⟨v, h1.2.2⟩
        else if h2 : localIdx < cap ∧ f = 10 ∧ a + C.size ≤ v ∧ v < a + C.size + o then
          spec.output ⟨v - (a + C.size), by omega⟩
        else none := by
  unfold rectanglePin
  dsimp only
  set headLen := (Encoding.delimit (eDesc checker)).length
  set cap := n / 24
  set off := s.2.val - headLen
  set localIdx := off / 12
  set f := off % 12
  set v := s.1.val * cap + localIdx
  have hcap : 0 < cap := by omega
  -- Read and reconstruct a packed cell by the two quotient/remainder decompositions.
  have cell (p : LinkerWords.Slot R n) (idx field : ℕ) (hf : field < 12)
      (hr : p.1.val = idx / cap) (hc : p.2.val = headLen + 12 * (idx % cap) + field) :
      p = s ↔ headLen ≤ s.2.val ∧ localIdx < cap ∧ f = field ∧ v = idx := by
    constructor
    · rintro rfl
      obtain ⟨hq, hrm⟩ : localIdx = idx % cap ∧ f = field :=
        (Nat.div_mod_unique (by decide : 0 < 12)).mpr ⟨by dsimp [off]; omega, hf⟩
      refine ⟨by omega, hq.trans_lt (Nat.mod_lt idx hcap), hrm, ?_⟩
      rw [show v = p.1.val * cap + localIdx from rfl, hr, hq, Nat.div_add_mod']
    · rintro ⟨hh, hl, rfl, rfl⟩
      obtain ⟨hq, hrm⟩ : v / cap = s.1.val ∧ v % cap = localIdx :=
        (Nat.div_mod_unique hcap).mpr ⟨by dsimp [v]; ac_rfl, hl⟩
      refine Prod.ext (Fin.ext (hr.trans hq)) (Fin.ext ?_)
      rw [hc, hrm, Nat.add_assoc, Nat.div_add_mod]
      exact Nat.add_sub_of_le hh
  set input := rectangleInputCell C checker processor src n R hn hh hR
  set output := rectangleOutputCell C checker processor src n R hn hh hR
  have hin (i : Fin a) := cell (input i) i.val 9 (by decide) rfl rfl
  have hout (j : Fin o) := cell (output j) (a + C.size + j.val) 10 (by decide) rfl rfl
  by_cases hIn : s ∈ Set.range input
  · obtain ⟨i, hi⟩ := hIn
    obtain ⟨hh, hl, hf, hv⟩ := (hin i).mp hi
    have hei : (⟨v, hv.trans_lt i.isLt⟩ : Fin a) = i := Fin.ext hv
    rw [ite_eq_right hh.not_gt, dite_eq_left ⟨hl, hf, hv.trans_lt i.isLt⟩, hei,
      ← hi, spec.pin_input _ input.injective]
  by_cases hOut : s ∈ Set.range output
  · obtain ⟨j, hj⟩ := hOut
    obtain ⟨hh', hl, hf, hv⟩ := (hout j).mp hj
    have hjv : v - (a + C.size) = j.val := by rw [hv, Nat.add_sub_cancel_left]
    have hej : (⟨v - (a + C.size), hjv.trans_lt j.isLt⟩ : Fin o) = j := Fin.ext hjv
    have hlo : a + C.size ≤ v := (Nat.le_add_right ..).trans hv.ge
    have hhi : v < a + C.size + o := hv.trans_lt (Nat.add_lt_add_left j.isLt _)
    rw [ite_eq_right hh'.not_gt, dite_eq_right (by omega),
      dite_eq_left ⟨hl, hf, hlo, hhi⟩, hej, ← hj,
      spec.pin_output output.injective (rectangleInputCell_ne_outputCell hn hh hR)]
  rw [spec.pin_of_not_mem _ hIn hOut]
  split
  · rfl
  next h =>
    split
    next h1 =>
      obtain ⟨hl, hf, hv⟩ := h1
      exact (hIn ⟨⟨v, hv⟩, (hin _).mpr ⟨le_of_not_gt h, hl, hf, rfl⟩⟩).elim
    split
    next h2 =>
      obtain ⟨hl, hf, hlo, hhi⟩ := h2
      exact (hOut ⟨⟨v - (a + C.size), (Nat.sub_lt_iff_lt_add' hlo).mpr hhi⟩,
        (hout _).mpr ⟨le_of_not_gt h, hl, hf, (Nat.add_sub_of_le hlo).symm⟩⟩).elim
    · rfl

private theorem packedIncidenceSlot_rawCoordinates_coord (program : Desc) (n count : ℕ)
    (hn : 24 ≤ n) (hh : 2 * ((Encoding.delimit (eDesc program)).length + 1) ≤ n)
    (x : Fin (3 * count)) :
    (packedIncidenceSlot program n count hn hh (PairSweep.rawCoordinates count x)).1.val =
      (PackedAddress.endpoint n (Encoding.delimit (eDesc program)).length x.val).1 ∧
    (packedIncidenceSlot program n count hn hh (PairSweep.rawCoordinates count x)).2.val =
      (PackedAddress.endpoint n (Encoding.delimit (eDesc program)).length x.val).2 := by
  have h := PackedAddress.endpoint_eq_packedIncidenceSlot program n count hn hh
    (PairSweep.rawCoordinates count x).1 (PairSweep.rawCoordinates count x).2
  rw [PairSweep.rawCoordinates_val] at h
  exact ⟨congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩

private theorem writtenCheckerDiagram_endpoint_coord {a o R n : ℕ}
    (C : Cslib.Circuits.Circuit signature a o) (checker processor : Desc) (src : ℕ)
    (hn : 24 ≤ n) (hh : 2 * ((Encoding.delimit (eDesc checker)).length + 1) ≤ n)
    (description : ℕ → ℕ)
    (u : Fin (2 * (consumerLayout C (nativeLayout C
      (rectangle C checker processor src n R).circuitBase).consumers).count) × Fin 2) :
    let N := nativeLayout C (rectangle C checker processor src n R).circuitBase
    let G := consumerLayout C N.consumers
    let after := consumersAfterRows C N description
    let headLen := (Encoding.delimit (eDesc checker)).length
    let eOrd := endpointOrder G.count u
    ((writtenCheckerDiagram C checker processor src n R hn hh description).endpoint u).1.val =
      (PackedAddress.endpoint n headLen (PairSweep.pairWords G
        (PairSweep.circuitConsumerMemory C G (PairSweep.consumerOrder C) after)
        eOrd.1.val eOrd.2)).1 ∧
    ((writtenCheckerDiagram C checker processor src n R hn hh description).endpoint u).2.val =
      (PackedAddress.endpoint n headLen (PairSweep.pairWords G
        (PairSweep.circuitConsumerMemory C G (PairSweep.consumerOrder C) after)
        eOrd.1.val eOrd.2)).2 := by
  intro N G after headLen eOrd
  let m := PairSweep.circuitConsumerMemory C G (PairSweep.consumerOrder C) after
  let h := PairSweep.circuitConsumerMemory_valid C G (PairSweep.consumerOrder C) after le_rfl
  exact packedIncidenceSlot_rawCoordinates_coord checker n (G.wireCount + G.count) hn hh
    (PairSweep.matchedPorts G m h (eOrd.1, eOrd.2))

private theorem rectangleTerminalSites_coord {a o R n : ℕ}
    (C : Cslib.Circuits.Circuit signature a o) (checker processor : Desc) (src : ℕ)
    (hn : 24 ≤ n) (hh : 2 * ((Encoding.delimit (eDesc checker)).length + 1) ≤ n)
    (description : ℕ → ℕ) (hR : (rectangle C checker processor src n R).checkerCount ≤ R)
    (idx : Fin (a + C.size)) :
    let N := nativeLayout C (rectangle C checker processor src n R).circuitBase
    let G := consumerLayout C N.consumers
    let after := consumersAfterRows C N description
    let headLen := (Encoding.delimit (eDesc checker)).length
    (rectangleTerminalSites C checker processor src n R hn hh description hR idx).1.val =
      (PackedAddress.endpoint n headLen (PairSweep.upstream G
        (PairSweep.circuitConsumerMemory C G
          ((finCongr rfl).trans (PairSweep.consumerOrder C)) after) idx.val G.count)).1 ∧
    (rectangleTerminalSites C checker processor src n R hn hh description hR idx).2.val =
      (PackedAddress.endpoint n headLen (PairSweep.upstream G
        (PairSweep.circuitConsumerMemory C G
          ((finCongr rfl).trans (PairSweep.consumerOrder C)) after) idx.val G.count)).2 := by
  dsimp only [finCongr_refl, Equiv.refl_trans]
  let N := nativeLayout C (rectangle C checker processor src n R).circuitBase
  let G := consumerLayout C N.consumers
  let after := consumersAfterRows C N description
  let m := PairSweep.circuitConsumerMemory C G (PairSweep.consumerOrder C) after
  exact packedIncidenceSlot_rawCoordinates_coord checker n (G.wireCount + G.count) hn hh
    (PairSweep.terminalFanoutPorts G m ((Fin.castAddEmb o) idx))

private theorem pickPairWord_apply (v : Fin 4 → ℕ) (j : Fin 4) :
    pickPairWord (v 0, v 1, v 2, v 3) j.val = v j := by
  fin_cases j <;> rfl

private theorem circuitConsumerMemory_finCongr_refl {a o : ℕ}
    (C : Cslib.Circuits.Circuit signature a o) (consumers : ℕ) (rest : ℕ → ℕ) :
    let G := consumerLayout C consumers
    PairSweep.circuitConsumerMemory C G ((finCongr rfl).trans (PairSweep.consumerOrder C)) rest =
      PairSweep.circuitConsumerMemory C G (PairSweep.consumerOrder C) rest := by
  intro G
  exact congrArg (fun e => PairSweep.circuitConsumerMemory C G e rest) (by ext i; rfl)

private theorem circuit_code_op_getElem? {a o : ℕ} (C : Cslib.Circuits.Circuit signature a o)
    (i : ℕ) (hi : i < C.size) :
    (match C.code.1[i]? with | some (op, _) => opMask op | none => 0) =
      opMask (C.program.lines ⟨i, hi⟩).op := by
  simp only [Cslib.Circuits.Circuit.code, Cslib.Circuits.Program.code_eq_ofFn_lines,
    Cslib.Circuits.Line.code, List.getElem?_ofFn, dite_eq_left hi]

private theorem augmentedSiteEquiv_cases {r : ℕ} (w n t : ℕ) (s : Registers r) (sz : ℕ)
    (ht : 1 ≤ t) (idxFin : Fin (augFreeSiteCount r (w + 1) n t s.pc sz)) :
    let inpC := augInputCount r (w + 1) n t s.pc + sz
    let freeIn := augFreeInputCount r (w + 1) n t s.pc
    (∀ hTerm : idxFin.val < inpC,
      augmentedSiteEquiv w n t s sz ht idxFin = Sum.inl ⟨idxFin.val, hTerm⟩) ∧
    (∀ (hTerm : ¬ idxFin.val < inpC) (hIn : idxFin.val < inpC + freeIn),
      augmentedSiteEquiv w n t s sz ht idxFin =
        Sum.inr (Sum.inl (augmentedFreeInputEquiv w n t s ht
          ⟨idxFin.val - inpC, by omega⟩))) ∧
    (∀ (hIn : ¬ idxFin.val < inpC + freeIn),
      augmentedSiteEquiv w n t s sz ht idxFin =
        Sum.inr (Sum.inr (augmentedFreeOutputEquiv w n t s
          ⟨idxFin.val - (inpC + freeIn), by
            have : augFreeSiteCount r (w + 1) n t s.pc sz =
                inpC + freeIn + augFreeOutputCount (w + 1) n t := rfl
            have := idxFin.isLt; omega⟩))) := by
  intro inpC freeIn
  let idx' : Fin ((inpC + freeIn) + augFreeOutputCount (w + 1) n t) := idxFin
  refine ⟨fun hTerm => ?_, fun hTerm hIn => ?_, fun hIn => ?_⟩
  all_goals
    change (((finSumFinEquiv.symm idx').map finSumFinEquiv.symm id |>
      Equiv.sumAssoc _ _ _).map id
        (Sum.map (augmentedFreeInputEquiv w n t s ht) (augmentedFreeOutputEquiv w n t s))) = _
  · have h : idx' = Fin.castAdd _ (Fin.castAdd freeIn (⟨idxFin.val, hTerm⟩ : Fin inpC)) := rfl
    rw [h, finSumFinEquiv_symm_apply_castAdd, Sum.map_inl, finSumFinEquiv_symm_apply_castAdd]
    rfl
  · let j : Fin freeIn := ⟨idxFin.val - inpC, by omega⟩
    have h : idx' = Fin.castAdd _ (Fin.natAdd inpC j) :=
      Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hTerm)).symm
    rw [h, finSumFinEquiv_symm_apply_castAdd, Sum.map_inl, finSumFinEquiv_symm_apply_natAdd]
    rfl
  · let j : Fin (augFreeOutputCount (w + 1) n t) :=
      ⟨idxFin.val - (inpC + freeIn), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hIn) idx'.isLt⟩
    have h : idx' = Fin.natAdd (inpC + freeIn) j :=
      Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hIn)).symm
    rw [h, finSumFinEquiv_symm_apply_natAdd]
    rfl

private theorem evalAugBand5_eq (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (hr : 1 ≤ r) (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    (checker processor : Desc) (src R wc sz first count : ℕ)
    (hn : 4096 ≤ n) (hh : 2 * ((Encoding.delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n) (description : ℕ → ℕ)
    (ν : Param (n * 2) sz n →₀ ℕ) (origStartRow : List ℕ)
    (hstart : ∀ c : Fin (r + 2), origStartRow.getD c.val 0 = (columnAt c).observe (some (.next s)))
    (querySlice : List ℕ) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst hfit
    let J := rectangle C checker processor src n R
    let N := nativeLayout C J.circuitBase
    let G := consumerLayout C N.consumers
    ∀ (hcap : J.checkerCount + processorCount (w + 1) n t ≤ R),
      4 * ((2 * G.count + processorCount (w + 1) n t * (n / 8)) +
        augFreeSiteCount r (w + 1) n t s.pc C.size) ≤ R * (2 * n - 1) * 6 →
    let F := augmentedFreeDiagramComputable emit addr sel cmp family alu w n t p s adviceV dst
      (by omega) hfit checker processor src R hn hh hp description hcap
    let rL := windowLinkRange emit addr sel cmp family alu w n t p s.pc dst adviceV.length first
      count
    let rG := windowGateRange emit addr sel cmp family alu w n t p s.pc dst checker adviceV.length
      R first count
    let x : FreeWindowParams :=
      { w := w, n := n, t := t, pc := s.pc, origStartRow := origStartRow,
        adviceLen := adviceV.length, R := R, sz := sz, wc := wc, first := first, count := count,
        baseL := rL.1, addrsL := ((adviceV.map (·.1.val)).drop rL.1).take rL.2,
        valsL := ((adviceV.map (·.2.val)).drop rL.1).take rL.2,
        baseG := rG.1, addrsG := ((adviceV.map (·.1.val)).drop rG.1).take rG.2,
        valsG := ((adviceV.map (·.2.val)).drop rG.1).take rG.2, querySlice := querySlice }
    ∀ a, first ≤ a → a < first + count → R * (2 * n - 1) * 6 ≤ a →
      a < R * (2 * n - 1) * 6 + R * n →
      evalAugBand5 emit addr sel cmp family alu p dst (Encoding.delimit (eDesc checker))
        (Encoding.delimit (eDesc processor)) x (augInputCount r (w + 1) n t s.pc) C.size G.wireCount
        (G.wireCount + G.count) J.checkerCount (R * (2 * n - 1) * 6) a =
        freeDiagramInput wc (2 * n - 1) F ν a := by
  intro C J N G hcap hlinks F rL rG x a hlo hhi hlo5 hhi5
  have hR : J.checkerCount ≤ R := (Nat.le_add_right ..).trans hcap
  set headLen := (Encoding.delimit (eDesc checker)).length
  set litBase := R * (2 * n - 1) * 6
  unfold evalAugBand5; dsimp only [x]
  set rel := a - litBase
  set row := rel / n
  set col := rel % n
  have hrowLt : row < R := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have hcolLt : col < n := Nat.mod_lt rel (by omega)
  have haEq : a = litBase + row * n + col := by
    rw [Nat.add_assoc, Nat.div_add_mod' rel n]; exact (Nat.add_sub_of_le (by omega)).symm
  rw [haEq, freeDiagramInput_literal wc (2 * n - 1) F ν hlinks ⟨row, hrowLt⟩ ⟨col, hcolLt⟩]
  change _ = ((pinnedDiagram (rectangleDiagram C checker processor src n R
    (processorCount (w + 1) n t) hn hh hp (augmentedReadOutputIndex r (w + 1) n t)
    (augmentedReadOutputIndex_injective r (w + 1) n t) description hcap)
    (rectanglePin (augmentedExteriorSpec w n t s) (by omega) hh hR)).literal
    (⟨row, hrowLt⟩, ⟨col, hcolLt⟩)).toNat
  by_cases hProc : J.checkerCount ≤ row
  · rw [ite_eq_left hProc, pinnedDiagram_literal_processorRow]
    · exact congrArg Bool.toNat (processorRowLiteral_eq processor n col)
    · exact hProc
  · rw [ite_eq_right hProc, pinnedDiagram_literal]
    have hRowChk : row < J.checkerCount := lt_of_not_ge hProc
    rw [rectanglePin_eq_closed C checker processor src (augmentedExteriorSpec w n t s)
      (by omega) hh hR (⟨row, hrowLt⟩, ⟨col, hcolLt⟩)]
    change _ = (Option.getD _ (rectangleLiteral checker processor J.checkerCount
      C (⟨row, hrowLt⟩, ⟨col, hcolLt⟩))).toNat
    unfold rectangleLiteral
    rw [ite_eq_left hRowChk, checkerLiteral_eq_closed C checker n row col hRowChk]
    by_cases hH : col < headLen
    · rw [ite_eq_left hH, ite_eq_left hH, ite_eq_left hH, Option.getD_none]
    · rw [ite_eq_right hH, ite_eq_right hH, ite_eq_right hH]; dsimp only
      set off := col - headLen
      set localIdx := off / 12
      set f := off % 12
      set v := row * (n / 24) + localIdx
      have hwireEq : augInputCount r (w + 1) n t s.pc + C.size + augOutputCount r (w + 1) n t =
          G.wireCount := rfl
      change _ = ((if h1 : localIdx < n / 24 ∧ f = 9 ∧
            v < augInputCount r (w + 1) n t s.pc then
          (augmentedExteriorSpec w n t s).input ⟨v, h1.2.2⟩
        else if h2 : localIdx < n / 24 ∧ f = 10 ∧
            augInputCount r (w + 1) n t s.pc + C.size ≤ v ∧
            v < augInputCount r (w + 1) n t s.pc + C.size +
              augOutputCount r (w + 1) n t then
          (augmentedExteriorSpec w n t s).output
            ⟨v - (augInputCount r (w + 1) n t s.pc + C.size),
              by change _ < augOutputCount r (w + 1) n t; omega⟩
        else none).getD
        (if h : localIdx < n / 24 ∧ v < G.wireCount + G.count then
          if f = 0 then true
          else if f ≤ 8 then (circuitKind C ⟨v, h.2⟩).mask.testBit (f - 1)
          else false
        else false)).toNat
      by_cases hOk : localIdx < n / 24 ∧ v < G.wireCount + G.count
      · rw [ite_eq_left hOk, dite_eq_left hOk]
        by_cases hf8 : f ≤ 8
        · rw [dite_eq_right (by omega), dite_eq_right (by omega), Option.getD_none]
          by_cases hf0 : f = 0
          · rw [ite_eq_left hf0, ite_eq_left hf0]; rfl
          · rw [ite_eq_right hf0, ite_eq_right hf0, ite_eq_left hf8, ite_eq_left hf8,
              circuitKind_eq_closed C ⟨v, hOk.2⟩]
            apply congrArg (fun m : ℕ => (m.testBit (f - 1)).toNat)
            change _ = if h1 : v < augInputCount r (w + 1) n t s.pc then 165
              else if h2 : v < augInputCount r (w + 1) n t s.pc + C.size then
                opMask (C.program.lines ⟨v - augInputCount r (w + 1) n t s.pc, by omega⟩).op
              else if v < G.wireCount then 153 else 129
            split_ifs with hv1 hv2
            · rfl
            · have hvb : vertBound litBase n headLen a = v := by
                rw [haEq]
                exact vertBound_at_cell litBase n headLen row col (le_of_not_gt hH) hcolLt hOk.1
              have hloB := (vertBound_mono litBase n headLen hn hh hlo).trans_eq hvb
              have hhiB := vertBound_add_le litBase n headLen first (a - first) hn hh
              rw [Nat.add_sub_of_le hlo, hvb] at hhiB
              have hgd := augSliceGateDesc_eq_slice emit addr sel cmp family alu w n t p s
                adviceV dst hr ht hfit
                (vertBound litBase n headLen first - augInputCount r (w + 1) n t s.pc)
                (count + 1) (v - augInputCount r (w + 1) n t s.pc) (by omega) (by omega)
              set Dfull := augmentedDag emit addr sel cmp family alu w n t p s adviceV dst
              erw [hgd]
              have hVfull := augmentedDagSlice_valid emit addr sel cmp family alu w n t p s.pc dst
                hfit adviceV.length 0 (adviceV.map (·.1.val)) (adviceV.map (·.2.val))
              rw [augmentedDagSlice_full_eq] at hVfull
              rw [Dag.gateDesc_eq hVfull.1 (Dag.cache_valid _) Dfull.nodes.length
                Dfull.root hVfull.2.2.1,
                augmentedDag_rootCode emit addr sel cmp family alu w n t p s adviceV dst hfit]
              exact circuit_code_op_getElem? C (v - augInputCount r (w + 1) n t s.pc) (by omega)
            · rfl
            · rfl
        · have hf0 : f ≠ 0 := by omega
          rw [ite_eq_right hf0, ite_eq_right hf0, ite_eq_right hf8, ite_eq_right hf8]
          by_cases hf9 : f = 9
          · rw [ite_eq_left hf9]
            by_cases hv1 : v < augInputCount r (w + 1) n t s.pc
            · rw [ite_eq_left hv1, dite_eq_left (by omega),
                evalAugInputPin_eq w n t s origStartRow hstart ⟨v, hv1⟩]
            · rw [ite_eq_right hv1, dite_eq_right (by omega), dite_eq_right (by omega)]; rfl
          · rw [ite_eq_right hf9, dite_eq_right (by omega)]
            by_cases hf10 : f = 10
            · rw [ite_eq_left hf10]
              by_cases hvOut : augInputCount r (w + 1) n t s.pc + C.size ≤ v ∧ v < G.wireCount
              · rw [ite_eq_left hvOut, dite_eq_left (by omega),
                  evalAugOutputPin_eq w n t s ⟨v - (augInputCount r (w + 1) n t s.pc + C.size),
                    by change _ < augOutputCount r (w + 1) n t; omega⟩]
              · rw [ite_eq_right hvOut, dite_eq_right (by omega)]; rfl
            · rw [ite_eq_right hf10, dite_eq_right (by omega)]; rfl
      · rw [ite_eq_right hOk, dite_eq_right hOk, dite_eq_right (by omega),
          dite_eq_right (by omega)]; rfl

/-- Pointwise agreement of `evalAugFreeInput` with `freeDiagramInput wc (2 * n - 1) F ν a` on
every address `a ∈ [first, first + count)`. -/
theorem evalAugFreeInput_eq (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (hr : 1 ≤ r) (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    (checker processor : Desc) (src R wc sz first count : ℕ)
    (hn : 4096 ≤ n) (hh : 2 * ((Encoding.delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n) (description : ℕ → ℕ)
    (ν : Param (n * 2) sz n →₀ ℕ)
    (origStartRow : List ℕ) (hstart : ∀ c : Fin (r + 2),
      origStartRow.getD c.val 0 = (columnAt c).observe (some (.next s)))
    (querySlice : List ℕ)
    (hquery : ∀ a, first ≤ a → a < first + count →
      (ha1 : R * (2 * n - 1) * 6 + R * n ≤ a) →
      (ha2 : a < R * (2 * n - 1) * 6 + R * n + counterSpan (n * 2) sz n) →
      querySlice.getD (a - max first (R * (2 * n - 1) * 6 + R * n)) 0 =
        ν ((counterIndex (n * 2) sz n).symm ⟨a - (R * (2 * n - 1) * 6 + R * n), by omega⟩)) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst hfit
    let J := rectangle C checker processor src n R
    let N := nativeLayout C J.circuitBase
    let G := consumerLayout C N.consumers
    ∀ (hcap : J.checkerCount + processorCount (w + 1) n t ≤ R),
      4 * ((2 * G.count + processorCount (w + 1) n t * (n / 8)) +
        augFreeSiteCount r (w + 1) n t s.pc C.size) ≤ R * (2 * n - 1) * 6 →
    let F := augmentedFreeDiagramComputable emit addr sel cmp family alu w n t p s adviceV dst
      (by omega) hfit checker processor src R hn hh hp description hcap
    let rL := windowLinkRange emit addr sel cmp family alu w n t p s.pc dst adviceV.length first
      count
    let rG := windowGateRange emit addr sel cmp family alu w n t p s.pc dst checker adviceV.length
      R first count
    let x : FreeWindowParams :=
      { w := w, n := n, t := t, pc := s.pc, origStartRow := origStartRow,
        adviceLen := adviceV.length, R := R, sz := sz, wc := wc, first := first, count := count,
        baseL := rL.1,
        addrsL := ((adviceV.map (·.1.val)).drop rL.1).take rL.2,
        valsL := ((adviceV.map (·.2.val)).drop rL.1).take rL.2,
        baseG := rG.1,
        addrsG := ((adviceV.map (·.1.val)).drop rG.1).take rG.2,
        valsG := ((adviceV.map (·.2.val)).drop rG.1).take rG.2,
        querySlice := querySlice }
    ∀ a, first ≤ a → a < first + count →
      evalAugFreeInput emit addr sel cmp family alu p dst
        (Encoding.delimit (eDesc checker)) (Encoding.delimit (eDesc processor)) x a =
        freeDiagramInput wc (2 * n - 1) F ν a := by
  intro C J N G hcap hlinks F rL rG x a hlo hhi
  set D0 := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst adviceV.length 0 [] []
  have hK := augEmptyDag_cache_eq emit addr sel cmp family alu w n t p s adviceV dst hfit
  have hCsize : D0.cache.size D0.root = C.size := hK.1
  have hLcount : D0.cache.arity D0.root + D0.cache.outputCount D0.root = G.count := hK.2.2
  have hwireEq : augInputCount r (w + 1) n t s.pc + C.size + augOutputCount r (w + 1) n t =
      G.wireCount := rfl
  have hChk : (G.wireCount + G.count + n / 24 - 1) / (n / 24) = J.checkerCount :=
    (Nat.ceilDiv_eq_add_pred_div (G.wireCount + G.count) (n / 24)).symm
  have hR : J.checkerCount ≤ R := (Nat.le_add_right ..).trans hcap
  unfold evalAugFreeInput
  dsimp only [x]
  rw [hCsize, hLcount, hwireEq, hChk]
  conv_lhs =>
    simp only [show StreamPipeline.bitCount (w + 1) n t =
      processorCount (w + 1) n t * (n / 8) from rfl]
  set links := 2 * G.count + processorCount (w + 1) n t * (n / 8)
  set free := augFreeSiteCount r (w + 1) n t s.pc C.size
  set headLen := (Encoding.delimit (eDesc checker)).length
  set litBase := R * (2 * n - 1) * 6
  set qBase := litBase + R * n
  split_ifs with hB1 hB2 hB3 hB4 hB5 hB6
  · -- Band 1: internal consumer links
    unfold evalAugBand1; dsimp only
    have hdivL : a / 4 < links := by omega
    rw [freeDiagramInput_of_div_lt_links wc (2 * n - 1) F ν a hdivL]; dsimp only
    set after := consumersAfterRows C N description
    have hpw := augSlicePairWords_eq_slice emit addr sel cmp family alu w n t p s adviceV dst
      hr ht hfit (L := G) rfl after (show first / 8 ≤ a / 8 by omega)
      (show a / 8 < first / 8 + ((first + count + 7) / 8 - first / 8) by omega) (by omega)
    let words := PairSweep.pairWords G (PairSweep.circuitConsumerMemory C G
      ((finCongr rfl).trans (PairSweep.consumerOrder C)) after)
    erw [hpw]; dsimp only
    let u : Fin links × Fin 2 := (⟨a / 4, hdivL⟩, ⟨(a / 2) % 2, Nat.mod_lt _ (by decide)⟩)
    have hdivL1 : a / 4 < 2 * G.count := by omega
    have hFend : F.diagram.endpoint u =
        liftSlots hR ((writtenCheckerDiagram C checker processor src n R (by omega) hh
          description).endpoint (⟨a / 4, hdivL1⟩, u.2)) := by
      have hu : u = (Fin.castAdd (processorCount (w + 1) n t * (n / 8)) ⟨a / 4, hdivL1⟩, u.2) :=
        Prod.ext (Fin.ext rfl) rfl
      rw [hu]
      dsimp only [F, augmentedFreeDiagramComputable, pinnedDiagram, rectangleDiagram, id_eq]
      exact appendEndpoints_left ..
    rw [hFend]
    let eOrd := endpointOrder G.count (⟨a / 4, hdivL1⟩, u.2)
    have haddr := endpointOrder_address G.count (⟨a / 4, hdivL1⟩, u.2)
    have : eOrd.2.val < 4 := eOrd.2.isLt
    change 8 * eOrd.1.val + 2 * eOrd.2.val = 4 * (a / 4) + 2 * ((a / 2) % 2) at haddr
    have hpick : pickPairWord
        (words (a / 8) 0, words (a / 8) 1, words (a / 8) 2, words (a / 8) 3) ((a / 2) % 4) =
        PairSweep.pairWords G (PairSweep.circuitConsumerMemory C G (PairSweep.consumerOrder C)
          after) eOrd.1.val eOrd.2 := by
      unfold words
      rw [show (a / 2) % 4 = eOrd.2.val by omega, show a / 8 = eOrd.1.val by omega,
        circuitConsumerMemory_finCongr_refl C N.consumers after]
      exact pickPairWord_apply _ eOrd.2
    erw [hpick]
    have hslot := writtenCheckerDiagram_endpoint_coord C checker processor src (by omega) hh
      description (⟨a / 4, hdivL1⟩, u.2)
    split_ifs <;> [exact hslot.1.symm; exact hslot.2.symm]
  · -- Band 2: stream links
    unfold evalAugBand2; dsimp only
    have hdivL : a / 4 < links := by omega
    rw [freeDiagramInput_of_div_lt_links wc (2 * n - 1) F ν a hdivL]; dsimp only
    let iFin : Fin (processorCount (w + 1) n t * (n / 8)) := ⟨(a - 8 * G.count) / 4, by omega⟩
    let u : Fin links × Fin 2 := (⟨a / 4, hdivL⟩, ⟨(a / 2) % 2, Nat.mod_lt _ (by decide)⟩)
    have huR : u = (Fin.natAdd (2 * G.count) iFin, u.2) := Prod.ext (Fin.ext (by
      change a / 4 = 2 * G.count + (a - 8 * G.count) / 4
      rw [show 8 * G.count = 4 * (2 * G.count) from Nat.mul_assoc 4 2 G.count,
        Nat.sub_mul_div, Nat.add_sub_of_le (by omega)])) rfl
    have hFend : F.diagram.endpoint u =
        streamEndpoints C checker processor n N.consumers (processorCount (w + 1) n t) R
          hn hh hp (augmentedReadOutputIndex r (w + 1) n t)
          (augmentedReadOutputIndex_injective r (w + 1) n t) hcap (iFin, u.2) := by
      rw [huR]
      dsimp only [F, augmentedFreeDiagramComputable, pinnedDiagram, rectangleDiagram, id_eq]
      exact appendEndpoints_right ..
    rw [hFend]
    have hfld := finalStreamLink_fields C checker processor n N.consumers
      (processorCount (w + 1) n t) (by omega) hh (augmentedReadOutputIndex r (w + 1) n t) iFin
    by_cases hep : (a / 2) % 2 = 0
    · rw [ite_eq_left hep, show u.2 = 0 from Fin.ext hep]
      split_ifs <;> [exact hfld.1.symm; exact hfld.2.1.symm]
    · rw [ite_eq_right hep, show u.2 = 1 from Fin.ext (by change (a / 2) % 2 = 1; omega)]
      split_ifs
      · exact hfld.2.2.1.symm
      · exact (processorSlotAddrFast_eq processor n (finProdFinEquiv.symm iFin).2).trans
          hfld.2.2.2.symm
  · -- Band 3: free exterior self-links
    unfold evalAugBand3; dsimp only
    rw [freeDiagramInput_of_div_site wc (2 * n - 1) F ν a (show links ≤ a / 4 by omega)
      (show a / 4 < links + free by omega)]
    set idx := a / 4 - links
    set idxFin : Fin free := ⟨idx, by omega⟩
    set inpC := augInputCount r (w + 1) n t s.pc + C.size
    set freeIn := augFreeInputCount r (w + 1) n t s.pc
    have hcases := augmentedSiteEquiv_cases w n t s C.size (by omega) idxFin
    by_cases hTerm : idx < inpC
    · rw [ite_eq_left hTerm]
      have hsiteEq : F.site idxFin =
          rectangleTerminalSites C checker processor src n R (by omega) hh description hR
            ⟨idx, hTerm⟩ := by
        simp only [F, augmentedFreeDiagramComputable, Function.Embedding.trans_apply,
          Equiv.toEmbedding_apply]
        erw [hcases.1 hTerm]
        rw [rectangleExteriorSites, ExteriorSpec.sites_terminal]
      rw [hsiteEq, augSliceTerminalPort_eq_empty_slice emit addr sel cmp family alu w n t p s
        adviceV dst hr ht hfit (L := G) rfl (consumersAfterRows C N description) idx,
        Option.getD_some]
      have hcoord := rectangleTerminalSites_coord C checker processor src (by omega) hh
        description hR ⟨idx, hTerm⟩
      split_ifs <;> [exact hcoord.1.symm; exact hcoord.2.symm]
    · rw [ite_eq_right hTerm]
      by_cases hIn : idx < inpC + freeIn
      · rw [ite_eq_left hIn]
        set jIn : Fin freeIn := ⟨idx - inpC, by omega⟩
        have hsiteEq : F.site idxFin =
            rectangleInputCell C checker processor src n R (by omega) hh hR
              (augmentedFreeInputEquiv w n t s (by omega) jIn).val := by
          simp only [F, augmentedFreeDiagramComputable, Function.Embedding.trans_apply,
            Equiv.toEmbedding_apply]
          erw [hcases.2.1 hTerm hIn]
          rw [rectangleExteriorSites, ExteriorSpec.sites_input]
        have hcoord : ∀ {a o} (C' : Cslib.Circuits.Circuit signature a o) hR' (i : Fin a),
            (rectangleInputCell C' checker processor src n R (by omega) hh hR' i).1.val =
              (PackedAddress.address n headLen i.val 9).1 ∧
            (rectangleInputCell C' checker processor src n R (by omega) hh hR' i).2.val =
              (PackedAddress.address n headLen i.val 9).2 := fun _ _ _ => ⟨rfl, rfl⟩
        rw [hsiteEq]; dsimp only
        rw [(hcoord C hR _).1, (hcoord C hR _).2,
          augmentedFreeInputEquiv_val w n t s (by omega) jIn]
      · rw [ite_eq_right hIn]
        set jOut : Fin (augFreeOutputCount (w + 1) n t) := ⟨idx - (inpC + freeIn), by
          have : free = inpC + freeIn + augFreeOutputCount (w + 1) n t := rfl; omega⟩
        have hsiteEq : F.site idxFin =
            rectangleOutputCell C checker processor src n R (by omega) hh hR
              (augmentedFreeOutputEquiv w n t s jOut).val := by
          simp only [F, augmentedFreeDiagramComputable, Function.Embedding.trans_apply,
            Equiv.toEmbedding_apply]
          erw [hcases.2.2 hIn]
          rw [rectangleExteriorSites, ExteriorSpec.sites_output]
        have hcoord : ∀ {a o} (C' : Cslib.Circuits.Circuit signature a o) hR' (j : Fin o),
            (rectangleOutputCell C' checker processor src n R (by omega) hh hR' j).1.val =
              (PackedAddress.address n headLen (a + C'.size + j.val) 10).1 ∧
            (rectangleOutputCell C' checker processor src n R (by omega) hh hR' j).2.val =
              (PackedAddress.address n headLen (a + C'.size + j.val) 10).2 :=
          fun _ _ _ => ⟨rfl, rfl⟩
        rw [hsiteEq]; dsimp only
        rw [(hcoord C hR _).1, (hcoord C hR _).2,
          augmentedFreeOutputEquiv_val w n t s jOut]; rfl
  · -- Band 4: blank record cells
    exact (freeDiagramInput_blank wc (2 * n - 1) F ν a
      (show 4 * (links + free) ≤ a by omega) hB4).symm
  · -- Band 5: literal template cells
    exact evalAugBand5_eq emit addr sel cmp family alu w n t p s adviceV dst hr ht hfit checker
      processor src R wc sz first count hn hh hp description ν origStartRow hstart querySlice hcap
      hlinks a hlo hhi (by omega) hB5
  · -- Band 6: monomial query cells
    rw [hquery a hlo hhi (by omega) hB6]
    let idx : Fin (counterSpan (n * 2) sz n) := ⟨a - qBase, by omega⟩
    have haQ : a = litBase + R * n + (counterIndex (n * 2) sz n
        ((counterIndex (n * 2) sz n).symm idx)).val := by
      rw [Equiv.apply_symm_apply]; dsimp only [idx, qBase]; omega
    conv_rhs => rw [haQ]
    exact (freeDiagramInput_query wc (2 * n - 1) F ν hlinks _).symm
  · -- Zero above
    exact (freeDiagramInput_of_cells_le wc (2 * n - 1) F ν hlinks a (by omega)).symm

end Evaluator

/-! ### Section 4: Polynomial-time `evalAugFreeInput` and `augmentedBucketLiterals` -/

section BucketLiterals

attribute [local fun_prop] binary_testBit_bin bitsGetD_polyTime processorRowLiteralBits_polyTime
  processorSlotAddrFastBits_polyTime augFreeInputAt_polyTime augFreeOutputAt_polyTime
  augFreeInputCount_polyTime augFreeSiteCount_polyTime augInputCount_polyTime
  augOutputCount_polyTime evalAugInputPin_polyTime evalAugOutputPin_polyTime opMask_polyTime
  writerTicks_polyTime bitCount_polyTime DagPolyTime.binary_max'
  binary_add' binary_sub' binary_mul' binary_div' binary_mod' binary_lt' binary_le' binary_eq'
  decide_eq_binary_polyTime decide_and_polyTime ite_decide option_some_polyTime
  eFreeWindowParams_w_polyTime eFreeWindowParams_n_polyTime eFreeWindowParams_t_polyTime
  eFreeWindowParams_pc_polyTime eFreeWindowParams_origStartRow_polyTime
  eFreeWindowParams_adviceLen_polyTime eFreeWindowParams_R_polyTime eFreeWindowParams_sz_polyTime
  eFreeWindowParams_wc_polyTime eFreeWindowParams_first_polyTime eFreeWindowParams_count_polyTime
  eFreeWindowParams_baseL_polyTime eFreeWindowParams_addrsL_polyTime
  eFreeWindowParams_valsL_polyTime eFreeWindowParams_baseG_polyTime
  eFreeWindowParams_addrsG_polyTime eFreeWindowParams_valsG_polyTime
  eFreeWindowParams_querySlice_polyTime

section Helpers

variable {γ : Type} {encIn : γ ↪ List Bool}

@[local fun_prop]
private theorem boolToNat_polyTime {b : γ → Bool} (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => (b x).toNat) encIn encNat :=
  (hb.ite (const (encOut := encNat) 1) (const 0)).of_enc_eq fun x => by
    apply congrArg encNat; cases b x <;> rfl

@[local fun_prop]
private theorem bitsLength_bin_polyTime {b : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encBits) :
    ComputableInPolyTime (fun x => (b x).length) encIn encNat :=
  unary_to_binary.comp (length_bits.comp hb)

@[local fun_prop]
private theorem succ_unary_to_bin_polyTime {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => f x + 1) encIn encNat :=
  unary_to_binary.comp (unary_add' hf (const 1))

@[local fun_prop]
private theorem optionGetD_bool_polyTime {o : γ → Option Bool}
    (ho : ComputableInPolyTime o encIn (encOption encBool)) :
    ComputableInPolyTime (fun x => (o x).getD false) encIn encBool :=
  optionGetDWithInput ho (const false)

@[local fun_prop]
private theorem pickPairWord_polyTime {tup : γ → ℕ × ℕ × ℕ × ℕ} {q : γ → ℕ}
    (htup : ComputableInPolyTime tup encIn ePairWords4) (hq : ComputableInPolyTime q encIn encNat) :
    ComputableInPolyTime (fun x => pickPairWord (tup x) (q x)) encIn encNat := by
  unfold pickPairWord; fun_prop

@[local fun_prop]
private theorem packedAddress_polyTime {n head v f : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat) (hh : ComputableInPolyTime head encIn encNat)
    (hv : ComputableInPolyTime v encIn encNat) (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x => PackedAddress.address (n x) (head x) (v x) (f x))
      encIn (encProd encNat encNat) := by
  unfold PackedAddress.address; fun_prop

@[local fun_prop]
private theorem packedEndpoint_polyTime {n head raw : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat) (hh : ComputableInPolyTime head encIn encNat)
    (hraw : ComputableInPolyTime raw encIn encNat) :
    ComputableInPolyTime (fun x => PackedAddress.endpoint (n x) (head x) (raw x))
      encIn (encProd encNat encNat) := by
  unfold PackedAddress.endpoint; fun_prop

@[local fun_prop]
private theorem counterSpan_polyTime {m s n : γ → ℕ}
    (hm : ComputableInPolyTime m encIn encNat) (hs : ComputableInPolyTime s encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => counterSpan (m x) (s x) (n x)) encIn encNat := by
  unfold counterSpan; fun_prop

@[local fun_prop]
private theorem selectParity_polyTime {a : γ → ℕ} {slot : γ → ℕ × ℕ}
    (ha : ComputableInPolyTime a encIn encNat)
    (hslot : ComputableInPolyTime slot encIn (encProd encNat encNat)) :
    ComputableInPolyTime (fun x => if a x % 2 = 0 then (slot x).1 else (slot x).2)
      encIn encNat := by
  fun_prop

@[local fun_prop]
private theorem natListGetD_polyTime {l : γ → List ℕ} {idx : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat))
    (hidx : ComputableInPolyTime idx encIn encNat) :
    ComputableInPolyTime (fun x => (l x).getD (idx x) 0) encIn encNat :=
  listGetD_binary (encA := encNat) (encL := encList encNat) 0 hl hidx

@[local fun_prop]
private theorem evalAugBand1_polyTime (emit : EventOutput.Family)
    (addr : PublicWiring.AddressFamily) (sel : PublicWiring.SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23)
    {chkLen : γ → ℕ} {x : γ → FreeWindowParams} {inputs wireCount a : γ → ℕ}
    (hchkLen : ComputableInPolyTime chkLen encIn encNat)
    (hx : ComputableInPolyTime x encIn eFreeWindowParams)
    (hinp : ComputableInPolyTime inputs encIn encNat)
    (hwc : ComputableInPolyTime wireCount encIn encNat)
    (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime
      (fun z => evalAugBand1 emit addr sel cmp family alu p dst (chkLen z) (x z) (inputs z)
        (wireCount z) (a z)) encIn encNat := by
  dsimp only [evalAugBand1]
  have hopt := augSlicePairWords_polyTime emit addr sel cmp family alu p dst
    (eFreeWindowParams_w_polyTime hx) (eFreeWindowParams_n_polyTime hx)
    (eFreeWindowParams_t_polyTime hx) (eFreeWindowParams_pc_polyTime hx)
    (eFreeWindowParams_adviceLen_polyTime hx) (eFreeWindowParams_baseL_polyTime hx)
    (eFreeWindowParams_addrsL_polyTime hx) (eFreeWindowParams_valsL_polyTime hx)
    hinp hwc (binary_div' ha (const 8))
  have hraw : ComputableInPolyTime
      (fun z => match augSlicePairWords emit addr sel cmp family alu (x z).w (x z).n (x z).t p
          (x z).pc dst (x z).adviceLen (x z).baseL (x z).addrsL (x z).valsL (inputs z)
          (wireCount z) (a z / 8) with
        | some tup => pickPairWord tup ((a z / 2) % 4)
        | none => 0) encIn encNat :=
    (optionElimPair hopt (const (encOut := encNat) 0)
      (pickPairWord_polyTime (snd _ _)
        (binary_mod' (binary_div' (ha.comp (fst _ _)) (const 2)) (const 4)))).of_enc_eq fun z => by
      apply congrArg encNat; cases augSlicePairWords .. <;> rfl
  fun_prop

@[local fun_prop]
private theorem evalAugBand2_polyTime (r : ℕ)
    {chkLen procLen : γ → ℕ} {x : γ → FreeWindowParams}
    {inputs Csize Lcount checkerCount a : γ → ℕ}
    (hchkLen : ComputableInPolyTime chkLen encIn encNat)
    (hprocLen : ComputableInPolyTime procLen encIn encNat)
    (hx : ComputableInPolyTime x encIn eFreeWindowParams)
    (hinp : ComputableInPolyTime inputs encIn encNat)
    (hC : ComputableInPolyTime Csize encIn encNat)
    (hL : ComputableInPolyTime Lcount encIn encNat)
    (hChk : ComputableInPolyTime checkerCount encIn encNat)
    (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime
      (fun z => evalAugBand2 r (chkLen z) (procLen z) (x z) (inputs z) (Csize z) (Lcount z)
        (checkerCount z) (a z)) encIn encNat := by
  dsimp only [evalAugBand2, outputWidth, probeWidth]; fun_prop

@[local fun_prop]
private theorem evalAugBand3_polyTime (emit : EventOutput.Family)
    (addr : PublicWiring.AddressFamily) (sel : PublicWiring.SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23)
    {chkLen : γ → ℕ} {x : γ → FreeWindowParams}
    {inputs Csize wireCount links freeIn a : γ → ℕ}
    (hchkLen : ComputableInPolyTime chkLen encIn encNat)
    (hx : ComputableInPolyTime x encIn eFreeWindowParams)
    (hinp : ComputableInPolyTime inputs encIn encNat)
    (hC : ComputableInPolyTime Csize encIn encNat)
    (hwc : ComputableInPolyTime wireCount encIn encNat)
    (hlinks : ComputableInPolyTime links encIn encNat)
    (hfreeIn : ComputableInPolyTime freeIn encIn encNat)
    (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime
      (fun z => evalAugBand3 emit addr sel cmp family alu p dst (chkLen z) (x z) (inputs z)
        (Csize z) (wireCount z) (links z) (freeIn z) (a z)) encIn encNat := by
  dsimp only [evalAugBand3]
  have hraw := optionGetDWithInput (augSliceTerminalPort_polyTime emit addr sel cmp family alu p dst
    (eFreeWindowParams_w_polyTime hx) (eFreeWindowParams_n_polyTime hx)
    (eFreeWindowParams_t_polyTime hx) (eFreeWindowParams_pc_polyTime hx)
    (eFreeWindowParams_adviceLen_polyTime hx) (const 0)
    (const (encOut := encList encNat) []) (const (encOut := encList encNat) []) hwc
    (binary_sub' (binary_div' ha (const 4)) hlinks)) (const 0)
  apply selectParity_polyTime ha
  repeat' apply ite_decide
  all_goals fun_prop

@[local fun_prop]
private theorem evalAugBand5_polyTime (emit : EventOutput.Family)
    (addr : PublicWiring.AddressFamily) (sel : PublicWiring.SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23)
    {chkHdr procHdr : γ → List Bool} {x : γ → FreeWindowParams}
    {inputs Csize wireCount V checkerCount litBase a : γ → ℕ}
    (hchkHdr : ComputableInPolyTime chkHdr encIn encBits)
    (hprocHdr : ComputableInPolyTime procHdr encIn encBits)
    (hx : ComputableInPolyTime x encIn eFreeWindowParams)
    (hinp : ComputableInPolyTime inputs encIn encNat)
    (hC : ComputableInPolyTime Csize encIn encNat)
    (hwc : ComputableInPolyTime wireCount encIn encNat)
    (hV : ComputableInPolyTime V encIn encNat)
    (hChk : ComputableInPolyTime checkerCount encIn encNat)
    (hlit : ComputableInPolyTime litBase encIn encNat)
    (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime
      (fun z => evalAugBand5 emit addr sel cmp family alu p dst (chkHdr z) (procHdr z) (x z)
        (inputs z) (Csize z) (wireCount z) (V z) (checkerCount z) (litBase z) (a z))
      encIn encNat := by
  dsimp only [evalAugBand5]
  have hgdOpt := augSliceGateDesc_polyTime emit addr sel cmp family alu p dst
    (eFreeWindowParams_w_polyTime hx) (eFreeWindowParams_n_polyTime hx)
    (eFreeWindowParams_t_polyTime hx) (eFreeWindowParams_pc_polyTime hx)
    (eFreeWindowParams_adviceLen_polyTime hx) (eFreeWindowParams_baseG_polyTime hx)
    (eFreeWindowParams_addrsG_polyTime hx) (eFreeWindowParams_valsG_polyTime hx)
    (g := fun z => (a z - litBase z) / (x z).n * ((x z).n / 24) +
      ((a z - litBase z) % (x z).n - (chkHdr z).length) / 12 - inputs z) (by fun_prop)
  have hgateMask : ComputableInPolyTime
      (fun z => match augSliceGateDesc emit addr sel cmp family alu (x z).w (x z).n (x z).t p
          (x z).pc dst (x z).adviceLen (x z).baseG (x z).addrsG (x z).valsG
          ((a z - litBase z) / (x z).n * ((x z).n / 24) +
            ((a z - litBase z) % (x z).n - (chkHdr z).length) / 12 - inputs z) with
        | some (op, _) => opMask op
        | none => 0) encIn encNat :=
    (optionElimPair hgdOpt (const (encOut := encNat) 0)
      (opMask_polyTime (fst' (snd encIn encGate)))).of_enc_eq fun z => by
        apply congrArg encNat; cases augSliceGateDesc .. <;> rfl
  repeat' apply ite_decide
  all_goals fun_prop

end Helpers

theorem evalAugFreeInput_polyTime (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23) :
    ComputableInPolyTime
      (fun q : (List Bool × List Bool) × (FreeWindowParams × ℕ) =>
        evalAugFreeInput emit addr sel cmp family alu p dst q.1.1 q.1.2 q.2.1 q.2.2)
      (encProd (encProd encBits encBits) (encProd eFreeWindowParams encNat)) encNat := by
  dsimp only [evalAugFreeInput]
  have hx := (snd (encProd encBits encBits) (encProd eFreeWindowParams encNat)).fst'
  have ha := (snd (encProd encBits encBits) (encProd eFreeWindowParams encNat)).snd'
  have hchkHdr := (fst (encProd encBits encBits) (encProd eFreeWindowParams encNat)).fst'
  have hprocHdr := (fst (encProd encBits encBits) (encProd eFreeWindowParams encNat)).snd'
  have hD0 := augmentedDagSlice_polyTime emit addr sel cmp family alu p dst
    (eFreeWindowParams_w_polyTime hx) (eFreeWindowParams_n_polyTime hx)
    (eFreeWindowParams_t_polyTime hx) (eFreeWindowParams_pc_polyTime hx)
    (eFreeWindowParams_adviceLen_polyTime hx) (const 0)
    (const (encOut := encList encNat) []) (const (encOut := encList encNat) [])
  have hCsize := listGetDWithInput (eDagCache_sizes_polyTime (dag_cache_polyTime hD0))
    (augDag_root_polyTime hD0) 0
  have hLcount := binary_add'
    (listGetDWithInput (eDagCache_arities_polyTime (dag_cache_polyTime hD0))
      (augDag_root_polyTime hD0) 0)
    (listGetDWithInput (eDagCache_outputs_polyTime (dag_cache_polyTime hD0))
      (augDag_root_polyTime hD0) 0)
  have hw := eFreeWindowParams_w_polyTime hx
  have hn := eFreeWindowParams_n_polyTime hx
  have ht := eFreeWindowParams_t_polyTime hx
  have hpc := eFreeWindowParams_pc_polyTime hx
  have hinp := augInputCount_polyTime r hw hn ht hpc
  have hout := augOutputCount_polyTime r hw hn ht
  have hwc := binary_add' (binary_add' hinp hCsize) hout
  have hV := binary_add' hwc hLcount
  have hcap := binary_div' hn (const 24)
  have hChk := binary_div' (binary_sub' (binary_add' hV hcap) (const 1)) hcap
  have hlinks := binary_add' (binary_mul' (const 2) hLcount)
    (bitCount_polyTime (succ_unary_to_bin_polyTime hw) hn ht)
  have hfreeIn := augFreeInputCount_polyTime r hw hn ht hpc
  have hfree := augFreeSiteCount_polyTime r hw hn ht hpc hCsize
  have hlit := binary_mul' (binary_mul' (eFreeWindowParams_R_polyTime hx)
    (binary_sub' (binary_mul' (const 2) hn) (const 1))) (const 6)
  have hqBase := binary_add' hlit (binary_mul' (eFreeWindowParams_R_polyTime hx) hn)
  refine ite_decide (binary_lt' ha (binary_mul' (const 8) hLcount))
    (evalAugBand1_polyTime emit addr sel cmp family alu p dst
      (bitsLength_bin_polyTime hchkHdr) hx hinp hwc ha)
    (ite_decide (binary_lt' ha (binary_mul' (const 4) hlinks))
      (evalAugBand2_polyTime r (bitsLength_bin_polyTime hchkHdr) (bitsLength_bin_polyTime hprocHdr)
        hx hinp hCsize hLcount hChk ha)
      (ite_decide (binary_lt' ha (binary_mul' (const 4) (binary_add' hlinks hfree)))
        (evalAugBand3_polyTime emit addr sel cmp family alu p dst
          (bitsLength_bin_polyTime hchkHdr) hx hinp hCsize hwc hlinks hfreeIn ha)
        (ite_decide (binary_lt' ha hlit) (const 0)
          (ite_decide (binary_lt' ha hqBase)
            (evalAugBand5_polyTime emit addr sel cmp family alu p dst hchkHdr hprocHdr hx hinp
              hCsize hwc hV hChk hlit ha)
            (ite_decide (binary_lt' ha (binary_add' hqBase
                (counterSpan_polyTime (binary_mul' hn (const 2))
                  (eFreeWindowParams_sz_polyTime hx) hn)))
              (natListGetD_polyTime (eFreeWindowParams_querySlice_polyTime hx)
                (binary_sub' ha (DagPolyTime.binary_max' (eFreeWindowParams_first_polyTime hx)
                  hqBase)))
              (const 0))))))

/-- Polynomial-time emission of `WordEmitter.digits v bits` (high-bit-first). -/
theorem wordDigits_polyTime {γ : Type} {encIn : γ ↪ List Bool} {v bits : γ → ℕ}
    (hv : ComputableInPolyTime v encIn encNat)
    (hbits : ComputableInPolyTime bits encIn encUnary) :
    ComputableInPolyTime (fun x => WordEmitter.digits (v x) (bits x))
      encIn encBits := by
  have hmap : ComputableInPolyTime
      (fun x => (List.range (bits x)).map fun j => (v x).testBit (bits x - 1 - j))
      encIn encBits :=
    mapToBitsWithInput (range_binary.comp hbits)
      (binary_testBit_bin (hv.comp (fst encIn encNat))
        (binary_sub' (binary_sub' ((unary_to_binary.comp hbits).comp (fst encIn encNat)) (const 1))
          (snd encIn encNat)))
  refine hmap.of_enc_eq fun x => ?_
  apply congrArg encBits
  unfold WordEmitter.digits
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_ofFn]
  · intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Fin.val_rev]
    congr 1; omega

/-- Emit the entire bit-string of retained literal words for a bucket window
`[x.first, x.first + x.count)` of `augmentedFreeDiagramComputable`. -/
def augmentedBucketLiterals (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23) (checkerHdr procHdr : List Bool)
    (x : FreeWindowParams) : List Bool :=
  (List.range x.count).flatMap fun j =>
    WordEmitter.digits
      (evalAugFreeInput emit addr sel cmp family alu p dst checkerHdr procHdr x (x.first + j))
      x.wc

theorem augmentedBucketLiterals_polyTime (emit : EventOutput.Family)
    (addr : PublicWiring.AddressFamily) (sel : PublicWiring.SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23) :
    ComputableInPolyTime
      (fun q : (List Bool × List Bool) × FreeWindowParams =>
        augmentedBucketLiterals emit addr sel cmp family alu p dst q.1.1 q.1.2 q.2)
      (encProd (encProd encBits encBits) eFreeWindowParams) encBits := by
  let encH := encProd encBits encBits
  let encIn := encProd encH eFreeWindowParams
  unfold augmentedBucketLiterals
  have hx := snd encH eFreeWindowParams
  have hpair := ((fst encH eFreeWindowParams).comp (fst encIn encNat)).prod
    ((hx.comp (fst encIn encNat)).prod
      (binary_add' ((eFreeWindowParams_first_polyTime hx).comp (fst encIn encNat))
        (snd encIn encNat)))
  exact flatMapToBitsWithInput (range_binary.comp (eFreeWindowParams_count_polyTime hx))
    ((wordDigits_polyTime
      ((evalAugFreeInput_polyTime emit addr sel cmp family alu p dst).comp hpair)
      ((eFreeWindowParams_wc_polyTime hx).comp (fst encIn encNat))).of_enc_eq fun _ => rfl)

open _root_.Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors in
/-- `augmentedBucketLiterals` equals `retainedBucketLiterals` for any cursor-zero bucket `ℓ` of
the literal advice of `augmentedFreeDiagramComputable`. -/
theorem augmentedBucketLiterals_eq (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (hr : 1 ≤ r) (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    (checker processor : Desc) (src R wc sz h low clock m : ℕ)
    (hn : 4096 ≤ n) (hh : 2 * ((Encoding.delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n) (description : ℕ → ℕ)
    (ν : Param (n * 2) sz n →₀ ℕ) (hm : m ≤ 2 ^ wc) (ℓ : Layers.Lane h)
    (origStartRow : List ℕ)
    (hstart : ∀ c : Fin (r + 2),
      origStartRow.getD c.val 0 = (columnAt c).observe (some (.next s)))
    (querySlice : List ℕ) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst hfit
    let J := rectangle C checker processor src n R
    let N := nativeLayout C J.circuitBase
    let G := consumerLayout C N.consumers
    ∀ (hcap : J.checkerCount + processorCount (w + 1) n t ≤ R),
      4 * ((2 * G.count + processorCount (w + 1) n t * (n / 8)) +
        augFreeSiteCount r (w + 1) n t s.pc C.size) ≤ R * (2 * n - 1) * 6 →
    let F := augmentedFreeDiagramComputable emit addr sel cmp family alu w n t p s adviceV dst
      (by omega) hfit checker processor src R hn hh hp description hcap
    ∀ (hb : ∀ a, Fits wc (freeDiagramInput wc (2 * n - 1) F ν a)),
    let pad := 2 ^ (h + low) - (m + clock)
    let base := ℓ.val * 2 ^ low
    let first := LiteralSlices.cut pad m base
    let count := LiteralSlices.count pad m base (2 ^ low)
    let rL := windowLinkRange emit addr sel cmp family alu w n t p s.pc dst adviceV.length first
      count
    let rG := windowGateRange emit addr sel cmp family alu w n t p s.pc dst checker adviceV.length
      R first count
    let x : FreeWindowParams :=
      { w := w, n := n, t := t, pc := s.pc, origStartRow := origStartRow,
        adviceLen := adviceV.length, R := R, sz := sz, wc := wc, first := first, count := count,
        baseL := rL.1,
        addrsL := ((adviceV.map (·.1.val)).drop rL.1).take rL.2,
        valsL := ((adviceV.map (·.2.val)).drop rL.1).take rL.2,
        baseG := rG.1,
        addrsG := ((adviceV.map (·.1.val)).drop rG.1).take rG.2,
        valsG := ((adviceV.map (·.2.val)).drop rG.1).take rG.2,
        querySlice := querySlice }
    (∀ a, first ≤ a → a < first + count →
      (ha1 : R * (2 * n - 1) * 6 + R * n ≤ a) →
      (ha2 : a < R * (2 * n - 1) * 6 + R * n + counterSpan (n * 2) sz n) →
      querySlice.getD (a - max first (R * (2 * n - 1) * 6 + R * n)) 0 =
        ν ((counterIndex (n * 2) sz n).symm ⟨a - (R * (2 * n - 1) * 6 + R * n), by omega⟩)) →
    augmentedBucketLiterals emit addr sel cmp family alu p dst
        (Encoding.delimit (eDesc checker)) (Encoding.delimit (eDesc processor)) x =
      retainedBucketLiterals
        (Clock.bucketAdvice h low clock
          (literalAdvice m hm (freeDiagramInput wc (2 * n - 1) F ν) hb) ℓ) := by
  intro C J N G hcap hlinks F hb pad base first count rL rG x hquery
  rw [retainedBucketLiterals_literalAdvice hm (freeDiagramInput wc (2 * n - 1) F ν) hb ℓ]
  unfold augmentedBucketLiterals WordEmitter.payload
  rw [List.flatMap_def]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_ofFn]; rfl
  · intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hlt : j < count := by simpa using hj1
    have heq := evalAugFreeInput_eq emit addr sel cmp family alu w n t p s adviceV dst hr ht hfit
      checker processor src R wc sz first count hn hh hp description ν origStartRow hstart
      querySlice hquery hcap hlinks (first + j) (Nat.le_add_right _ _) (by omega)
    dsimp only [F, rL, rG, x] at heq ⊢
    rw [heq]

end BucketLiterals

end Cslib.WordRAM.Probe.NativeTraceCheck
