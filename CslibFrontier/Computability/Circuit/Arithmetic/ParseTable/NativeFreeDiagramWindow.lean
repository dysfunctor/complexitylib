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
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalLiteralWindow
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordInput
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordAddresses
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.CheckerPins
import all CslibFrontier.Computability.WordRAM.Trace.CheckerSlots
import all CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmented
import all CslibFrontier.Computability.WordRAM.Trace.CircuitDagBuildPolyTime
import all CslibFrontier.Computability.WordRAM.Trace.CircuitDagSliceLocality
import all CslibFrontier.Computability.WordRAM.Trace.GraphPinTags
import all CslibFrontier.Computability.WordRAM.Trace.JobWordEmitter
import all CslibFrontier.Computability.WordRAM.Trace.LinkerWords.PackedGraph
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleBoundary
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleDiagram
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleLinker
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleTerminal
import all CslibFrontier.Computability.WordRAM.Trace.PackedAddress
import all CslibFrontier.Computability.WordRAM.Trace.PackedCheckerGraph
import all CslibFrontier.Computability.WordRAM.Trace.PackedVertex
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
  have hVF := augmentedDagSlice_valid emit addr sel cmp family alu w n t p s.pc dst hfit
    advice.length 0 (advice.map (·.1.val)) (advice.map (·.2.val))
  have hCeq := augmentedDagSlice_cache_eq emit addr sel cmp family alu w n t p s.pc dst
    advice.length 0 0 [] [] (advice.map (·.1.val)) (advice.map (·.2.val))
  dsimp only at hCeq
  have hroot : D0.root = D.root := by
    dsimp only [D0, D]; rw [← hfull]; exact hCeq.1
  have hce : D0.cache = D.cache := by
    dsimp only [D0, D]; rw [← hfull]; exact hCeq.2.2.2.1
  have hVD : D.ChildrenEarlier ∧ D.root < D.nodes.length := by
    dsimp only [D]; rw [← hfull]; exact ⟨hVF.1, hVF.2.2.1⟩
  have hKD := Dag.cache_valid D D.root
  have hrc : D.code D.root = C.code :=
    augmentedDag_rootCode emit addr sel cmp family alu w n t p s advice dst hfit
  rw [hce, hroot]
  have hsize : D.cache.size D.root = C.size := by
    rw [hKD.1, hrc]
    simp only [Cslib.Circuits.Circuit.code, Cslib.Circuits.Program.code_eq_ofFn_lines,
      List.length_ofFn]
  have hout : D.cache.outputCount D.root = augOutputCount r (w + 1) n t := by
    rw [hKD.2.1, hrc]; simp only [Cslib.Circuits.Circuit.code, List.length_ofFn]; rfl
  have hcons : D.cache.arity D.root + D.cache.outputCount D.root =
      (PairSweep.orderedConsumers C).length := by
    rw [hKD.2.2, hKD.2.1, hrc, Cslib.Circuits.Circuit.length_argSlots]
    exact circuit_arity_add_outputs C
  exact ⟨hsize, hout, hcons⟩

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
    (hw : Turing.MultiTapeTM.ComputableInPolyTime w encIn encUnary)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (ht : Turing.MultiTapeTM.ComputableInPolyTime t encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => augOutputCount r (w x + 1) (n x) (t x)) encIn encNat := by
  unfold augOutputCount outputWidth probeWidth StreamPipeline.bitCount processorCount
  have hW := unary_to_binary.comp (unary_add' hw (const 1))
  have ho1 := binary_mul' ht (const ((r + 2) * 1))
  have how := binary_add' (binary_add' (binary_add' (binary_add' hW (const 1)) hW) (const 1))
    (const 3)
  have hf1 := binary_mul' ht how
  have hu := writerTicks_polyTime hW hn ht
  have ho2 := binary_mul' hu (const ((40 + 2) * 1))
  have hf2 := binary_mul' hu how
  have hq := binary_div' hn (const 8)
  have hb := binary_mul' (binary_div' (binary_add' (binary_mul'
    (binary_mul' (const 2) (binary_add' hW (const 1))) ht) hq) hq) hq
  exact binary_add' (binary_add' (binary_add' (binary_add' (binary_add' ho1 hf1) (const 1))
    (binary_add' ho2 hf2)) hb) (const 1)

theorem vertBound_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {litBase n headLen a : γ → ℕ}
    (hL : Turing.MultiTapeTM.ComputableInPolyTime litBase encIn encNat)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (hh : Turing.MultiTapeTM.ComputableInPolyTime headLen encIn encNat)
    (ha : Turing.MultiTapeTM.ComputableInPolyTime a encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => vertBound (litBase x) (n x) (headLen x) (a x)) encIn encNat := by
  unfold vertBound
  have hrel := binary_sub' ha hL
  have hcap := binary_div' hn (const 24)
  exact binary_add' (binary_mul' (binary_div' hrel hn) hcap)
    (binary_min' hcap (binary_div' (binary_sub' (binary_mod' hrel hn) hh) (const 12)))

private theorem augmentedDagAdviceSubIdx_polyTime {r : ℕ} (p : List (Instruction .exact r))
    {γ : Type} {encIn : γ ↪ List Bool} {t : γ → ℕ}
    (ht : Turing.MultiTapeTM.ComputableInPolyTime t encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => augmentedDagAdviceSubIdx (t x) p)
      encIn encUnary := by
  unfold augmentedDagAdviceSubIdx
  exact unary_add' (const 104)
    (unary_mul.comp ((const 68).prod
      (batchLookupDepth_polyTime ht (const (encOut := encUnary) (pcBits p.length)))))

theorem windowLinkRange_polyTime (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23)
    {γ : Type} {encIn : γ ↪ List Bool}
    {w n t pc adviceLen first count : γ → ℕ}
    (hw : Turing.MultiTapeTM.ComputableInPolyTime w encIn encUnary)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (ht : Turing.MultiTapeTM.ComputableInPolyTime t encIn encNat)
    (hpc : Turing.MultiTapeTM.ComputableInPolyTime pc encIn encNat)
    (hadv : Turing.MultiTapeTM.ComputableInPolyTime adviceLen encIn encNat)
    (hfirst : Turing.MultiTapeTM.ComputableInPolyTime first encIn encNat)
    (hcount : Turing.MultiTapeTM.ComputableInPolyTime count encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => windowLinkRange emit addr sel cmp family alu (w x) (n x) (t x) p (pc x) dst
        (adviceLen x) (first x) (count x))
      encIn (encProd encNat encNat) := by
  unfold windowLinkRange
  have hD := augmentedDagSlice_polyTime emit addr sel cmp family alu p dst hw hn ht hpc hadv
    (const 0) (const (encOut := encList encNat) []) (const (encOut := encList encNat) [])
  have hkLo := binary_div' hfirst (const 8)
  have hkHi := binary_div' (binary_add' (binary_add' hfirst hcount) (const 7)) (const 8)
  exact adviceLinkSliceRange_polyTime hD (dag_cache_polyTime hD)
    (augmentedDagAdviceSubIdx_polyTime p ht) hadv ht hkLo (binary_sub' hkHi hkLo)

theorem windowGateRange_polyTime (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23) (checker : Desc)
    {γ : Type} {encIn : γ ↪ List Bool}
    {w n t pc adviceLen R first count : γ → ℕ}
    (hw : Turing.MultiTapeTM.ComputableInPolyTime w encIn encUnary)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (ht : Turing.MultiTapeTM.ComputableInPolyTime t encIn encNat)
    (hpc : Turing.MultiTapeTM.ComputableInPolyTime pc encIn encNat)
    (hadv : Turing.MultiTapeTM.ComputableInPolyTime adviceLen encIn encNat)
    (hR : Turing.MultiTapeTM.ComputableInPolyTime R encIn encNat)
    (hfirst : Turing.MultiTapeTM.ComputableInPolyTime first encIn encNat)
    (hcount : Turing.MultiTapeTM.ComputableInPolyTime count encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => windowGateRange emit addr sel cmp family alu (w x) (n x) (t x) p (pc x) dst
        checker (adviceLen x) (R x) (first x) (count x))
      encIn (encProd encNat encNat) := by
  unfold windowGateRange
  have hD := augmentedDagSlice_polyTime emit addr sel cmp family alu p dst hw hn ht hpc hadv
    (const 0) (const (encOut := encList encNat) []) (const (encOut := encList encNat) [])
  have hlit := binary_mul' (binary_mul' hR (binary_sub' (binary_mul' (const 2) hn) (const 1)))
    (const 6)
  have hgLo := binary_sub'
    (vertBound_polyTime hlit hn (const (Encoding.delimit (eDesc checker)).length) hfirst)
    (augInputCount_polyTime r hw hn ht hpc)
  exact adviceGateSliceRange_polyTime hD (dag_cache_polyTime hD)
    (augmentedDagAdviceSubIdx_polyTime p ht) hadv ht hgLo (binary_add' hcount (const 1))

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

private theorem ceilDiv_eq_add_sub_div (a b : ℕ) :
    a ⌈/⌉ b = (a + b - 1) / b := by
  rw [Nat.ceilDiv_eq_add_pred_div]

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
  induction vs generalizing off with
  | nil => simp
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.map_append]
    have hlen : ((recordSlots v.1 v.2).map (Sum.elim id fun _ => false)).length = 12 := by
      simp [recordSlots]
    by_cases h12 : off < 12
    · rw [List.getElem?_append_left (by omega)]
      have hdiv : off / 12 = 0 := Nat.div_eq_of_lt h12
      have hmod : off % 12 = off := Nat.mod_eq_of_lt h12
      rw [dite_eq_left (by simp [hdiv])]
      simp only [hdiv, hmod, List.getElem_cons_zero]
      exact recordSlots_getElem? v.1 v.2 off h12
    · rw [List.getElem?_append_right (by omega), hlen, ih (off - 12)]
      have hdiv : off / 12 = (off - 12) / 12 + 1 := by omega
      have hmod : off % 12 = (off - 12) % 12 := by omega
      by_cases hlt : (off - 12) / 12 < vs.length
      · rw [dite_eq_left hlt, dite_eq_left (by simp [hdiv]; omega)]
        simp only [hdiv, hmod, List.getElem_cons_succ]
      · rw [dite_eq_right hlt, dite_eq_right (by simp [hdiv]; omega)]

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
  set hdr := Encoding.delimit (eDesc checker)
  set recsRaw : List (Bool ⊕ α) :=
    vs.flatMap fun v : Kind × (Fin 3 → α) => recordSlots v.1 v.2
  have h1 : (hdr.map (Sum.inl : Bool → Bool ⊕ α)).map (Sum.elim id fun _ => false) = hdr := by
    simp [List.map_map, Function.comp_def]
  have hmap : (((hdr.map (Sum.inl : Bool → Bool ⊕ α) ++ recsRaw) ++
      Sum.inl false :: List.replicate (n - ((hdr.map (Sum.inl : Bool → Bool ⊕ α) ++
        recsRaw).length + 1)) (Sum.inl false)).map (Sum.elim id fun _ => false)) =
      hdr ++ (recsRaw.map (Sum.elim id fun _ => false)) ++
        (false :: List.replicate (n - ((hdr.map (Sum.inl : Bool → Bool ⊕ α) ++
          recsRaw).length + 1)) false) := by
    simp only [List.map_append, h1, List.map_cons, Sum.elim_inl, id_eq, List.map_replicate]
  rw [hmap]
  by_cases hc : col < hdr.length
  · rw [ite_eq_left hc, List.append_assoc, List.getElem?_append_left hc,
      List.getD_eq_getElem?_getD]
  · rw [ite_eq_right hc, List.append_assoc, List.getElem?_append_right (by omega)]
    set body := recsRaw.map (Sum.elim id fun _ => false)
    have hblen : body.length = 12 * vs.length := by
      simp only [body, recsRaw, List.length_map, List.length_flatMap]
      have h12 : ∀ x ∈ vs, (recordSlots x.1 x.2).length = 12 := fun x _ => by simp [recordSlots]
      rw [List.map_congr_left h12]
      have hsum : ∀ l : List (Kind × (Fin 3 → α)),
          (l.map fun _ => 12).sum = 12 * l.length := by
        intro l
        induction l with
        | nil => rfl
        | cons _ tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
      exact hsum vs
    by_cases h2 : (col - hdr.length) / 12 < vs.length
    · have hlt : col - hdr.length < body.length := by omega
      rw [List.getElem?_append_left hlt, dite_eq_left h2]
      dsimp only [body, recsRaw]
      rw [flatMap_recordSlots_getElem?, dite_eq_left h2]
      rfl
    · have hge : body.length ≤ col - hdr.length := by omega
      rw [List.getElem?_append_right hge, dite_eq_right h2]
      cases col - hdr.length - body.length with
      | zero => rfl
      | succ k => simp only [List.getElem?_cons_succ, List.getElem?_replicate]; split_ifs <;> rfl

private theorem checkerLiteral_eq_closed {a o : ℕ} (C : Cslib.Circuits.Circuit signature a o)
    (checker : Desc) (n ops tags row col : ℕ) (hn : 24 ≤ n)
    (hrow : row < (a + C.size + o + (orderedConsumers C).length) ⌈/⌉ (n / 24)) :
    checkerLiteral C checker n ops tags (row, col) =
      let headLen := (Encoding.delimit (eDesc checker)).length
      let cap := n / 24
      if col < headLen then (Encoding.delimit (eDesc checker)).getD col false
      else
        let off := col - headLen
        let localIdx := off / 12
        let f := off % 12
        let v := row * cap + localIdx
        if h : localIdx < cap ∧ v < (TagTape.circuitLayout C ops tags).count then
          if f = 0 then true
          else if f ≤ 8 then (TagTape.circuitKind C ops tags ⟨v, h.2⟩).mask.testBit (f - 1)
          else false
        else false := by
  unfold checkerLiteral checkerWords
  dsimp only
  set recs := checkerRecords C ops tags
  have hcap : 0 < n / 24 := by omega
  have hlen : recs.length = a + C.size + o + (orderedConsumers C).length :=
    checkerRecords_length C ops tags
  have hrow' : row < (vertexBatches n recs).length := by
    rw [vertexBatches_length, hlen]; exact hrow
  have hbatch : (vertexBatches n recs)[row]'hrow' =
      (recs.drop (n / 24 * row)).take (n / 24) := by
    unfold vertexBatches
    have hrow'' : row < recs.length ⌈/⌉ (n / 24) := by rw [hlen]; exact hrow
    exact splitReplicate_get (n / 24) (recs.length ⌈/⌉ (n / 24)) row hrow'' recs
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hrow', hbatch]
  simp only [Option.map_some, Option.bind_some]
  rw [checkerSlots_literal_getElem?]
  dsimp only
  by_cases h1 : col < (Encoding.delimit (eDesc checker)).length
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    set off := col - (Encoding.delimit (eDesc checker)).length
    have hblen : ((recs.drop (n / 24 * row)).take (n / 24)).length =
        min (n / 24) (recs.length - n / 24 * row) := by
      simp [List.length_take, List.length_drop]
    have hcnt : (TagTape.circuitLayout C ops tags).count = recs.length := by
      rw [hlen]; rfl
    have hmulC : n / 24 * row = row * (n / 24) := Nat.mul_comm _ _
    by_cases hok : off / 12 < n / 24 ∧ row * (n / 24) + off / 12 <
        (TagTape.circuitLayout C ops tags).count
    · have hlt : off / 12 < ((recs.drop (n / 24 * row)).take (n / 24)).length := by
        rw [hblen, Nat.lt_min, hmulC]; omega
      rw [dite_eq_left hlt, dite_eq_left hok]
      have hget : ((recs.drop (n / 24 * row)).take (n / 24))[off / 12]'hlt =
          recs[row * (n / 24) + off / 12]'(by omega) := by
        rw [List.getElem_take, List.getElem_drop]
        congr 1; ring
      rw [hget]
      simp only [recs, checkerRecords, List.getElem_ofFn]
    · have hge : ¬ off / 12 < ((recs.drop (n / 24 * row)).take (n / 24)).length := by
        rw [hblen, Nat.lt_min, hmulC]; omega
      rw [dite_eq_right hge, dite_eq_right hok]

private theorem circuitKind_eq_closed {a o : ℕ} (C : Cslib.Circuits.Circuit signature a o)
    (ops tags : ℕ) (v : Fin (TagTape.circuitLayout C ops tags).count) :
    (TagTape.circuitKind C ops tags v).mask =
      if h1 : v.val < a then 165
      else if h2 : v.val < a + C.size then opMask (C.program.lines ⟨v.val - a, by omega⟩).op
      else if v.val < a + C.size + o then 153
      else 129 := by
  unfold TagTape.circuitKind
  by_cases h1 : v.val < a
  · rw [dite_eq_left h1, dite_eq_left h1]; rfl
  · rw [dite_eq_right h1, dite_eq_right h1]
    by_cases h2 : v.val < a + C.size
    · rw [dite_eq_left h2, dite_eq_left h2]; rfl
    · rw [dite_eq_right h2, dite_eq_right h2]
      by_cases h3 : v.val < a + C.size + o
      · rw [ite_eq_left h3, ite_eq_left h3]; rfl
      · rw [ite_eq_right h3, ite_eq_right h3]; rfl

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
  set headLen := (Encoding.delimit (eDesc checker)).length
  set cap := n / 24
  have hcap : 0 < cap := by omega
  unfold rectanglePin
  by_cases hIn : s ∈ Set.range (rectangleInputCell C checker processor src n R hn hh hR)
  · obtain ⟨i, hi⟩ := hIn
    rw [← hi,
      spec.pin_input _ (rectangleInputCell C checker processor src n R hn hh hR).injective]
    have hrowEq : (rectangleInputCell C checker processor src n R hn hh hR i).1.val = i.val / cap :=
      rfl
    have hcolEq : (rectangleInputCell C checker processor src n R hn hh hR i).2.val =
        headLen + 12 * (i.val % cap) + 9 := rfl
    have hge : ¬ (headLen + 12 * (i.val % cap) + 9 < headLen) := by omega
    have hoff : headLen + 12 * (i.val % cap) + 9 - headLen = 12 * (i.val % cap) + 9 := by omega
    have hloc : (12 * (i.val % cap) + 9) / 12 = i.val % cap := by omega
    have hf : (12 * (i.val % cap) + 9) % 12 = 9 := by omega
    have hv : (i.val / cap) * cap + i.val % cap = i.val := Nat.div_add_mod' i.val cap
    have hcond : i.val % (n / 24) < n / 24 ∧ True ∧ i.val < a :=
      ⟨Nat.mod_lt _ hcap, trivial, i.isLt⟩
    dsimp only [headLen, cap] at hrowEq hcolEq hge hoff hloc hf hv ⊢
    simp only [hrowEq, hcolEq, ite_eq_right hge, hoff, hloc, hf, hv]
    rw [dite_eq_left hcond]
  · by_cases hOut : s ∈ Set.range (rectangleOutputCell C checker processor src n R hn hh hR)
    · obtain ⟨j, hj⟩ := hOut
      rw [← hj, spec.pin_output
        (rectangleOutputCell C checker processor src n R hn hh hR).injective
        (rectangleInputCell_ne_outputCell hn hh hR)]
      set v0 := a + C.size + j.val
      have hrowEq : (rectangleOutputCell C checker processor src n R hn hh hR j).1.val =
          v0 / cap := rfl
      have hcolEq : (rectangleOutputCell C checker processor src n R hn hh hR j).2.val =
          headLen + 12 * (v0 % cap) + 10 := rfl
      have hge : ¬ (headLen + 12 * (v0 % cap) + 10 < headLen) := by omega
      have hoff : headLen + 12 * (v0 % cap) + 10 - headLen = 12 * (v0 % cap) + 10 := by omega
      have hloc : (12 * (v0 % cap) + 10) / 12 = v0 % cap := by omega
      have hf : (12 * (v0 % cap) + 10) % 12 = 10 := by omega
      have hv : (v0 / cap) * cap + v0 % cap = v0 := Nat.div_add_mod' v0 cap
      have hnot1 : ¬ (v0 % cap < cap ∧ (10 : ℕ) = 9 ∧ v0 < a) := by omega
      have hcond2 :
          v0 % (n / 24) < n / 24 ∧ True ∧ a + C.size ≤ v0 ∧ v0 < a + C.size + o :=
        ⟨Nat.mod_lt _ hcap, trivial, by omega, by have := j.isLt; omega⟩
      dsimp only [headLen, cap] at hrowEq hcolEq hge hoff hloc hf hv hnot1 ⊢
      simp only [hrowEq, hcolEq, ite_eq_right hge, hoff, hloc, hf, hv, dite_eq_right hnot1]
      rw [dite_eq_left hcond2]
      have hjEq : (⟨v0 - (a + C.size), by have := j.isLt; omega⟩ : Fin o) = j := by
        apply Fin.ext; dsimp only [v0]; omega
      rw [hjEq]
    · rw [ExteriorSpec.pin_of_not_mem _ _ hIn hOut]
      dsimp only
      change none = if s.2.val < headLen then none else _
      by_cases hltH : s.2.val < headLen
      · rw [ite_eq_left hltH]
      · rw [ite_eq_right hltH]
        set off := s.2.val - headLen
        set localIdx := off / 12
        set f := off % 12
        set v := s.1.val * cap + localIdx
        have cell (hlc : localIdx < cap) :
            v / cap = s.1.val ∧ headLen + 12 * (v % cap) + f = s.2.val := by
          obtain ⟨div, mod⟩ : v / cap = s.1.val ∧ v % cap = localIdx :=
            (Nat.div_mod_unique hcap).mpr ⟨by dsimp [v]; ac_rfl, hlc⟩
          refine ⟨div, ?_⟩
          rw [mod, Nat.add_assoc, Nat.div_add_mod]
          exact Nat.add_sub_of_le (by omega)
        have hnot1 : ¬ (localIdx < cap ∧ f = 9 ∧ v < a) := by
          rintro ⟨hlc, hf9, hva⟩
          apply hIn
          refine ⟨⟨v, hva⟩, Prod.ext (Fin.ext (cell hlc).1) (Fin.ext ?_)⟩
          change headLen + 12 * (v % cap) + 9 = s.2.val
          rw [← hf9]
          exact (cell hlc).2
        have hnot2 :
            ¬ (localIdx < cap ∧ f = 10 ∧ a + C.size ≤ v ∧ v < a + C.size + o) := by
          rintro ⟨hlc, hf10, hv1, hv2⟩
          apply hOut
          refine ⟨⟨v - (a + C.size), by omega⟩, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
          · change (a + C.size + (v - (a + C.size))) / cap = s.1.val
            rw [Nat.add_sub_of_le hv1]
            exact (cell hlc).1
          · change headLen + 12 * ((a + C.size + (v - (a + C.size))) % cap) + 10 = s.2.val
            rw [Nat.add_sub_of_le hv1, ← hf10]
            exact (cell hlc).2
        rw [dite_eq_right hnot1, dite_eq_right hnot2]

private theorem packedIncidenceSlot_rawCoordinates_coord (program : Desc) (n count : ℕ)
    (hn : 24 ≤ n) (hh : 2 * ((Encoding.delimit (eDesc program)).length + 1) ≤ n)
    (x : Fin (3 * count)) :
    (packedIncidenceSlot program n count hn hh (PairSweep.rawCoordinates count x)).1.val =
      (PackedAddress.endpoint n (Encoding.delimit (eDesc program)).length x.val).1 ∧
    (packedIncidenceSlot program n count hn hh (PairSweep.rawCoordinates count x)).2.val =
      (PackedAddress.endpoint n (Encoding.delimit (eDesc program)).length x.val).2 := by
  have hv := PairSweep.rawCoordinates_val count x
  have h2lt : (PairSweep.rawCoordinates count x).2.val < 3 :=
    (PairSweep.rawCoordinates count x).2.isLt
  have hdiv : (PairSweep.rawCoordinates count x).1.val = x.val / 3 := by omega
  have hmod : (PairSweep.rawCoordinates count x).2.val = x.val % 3 := by omega
  constructor
  · change (PairSweep.rawCoordinates count x).1.val / (n / 24) = (x.val / 3) / (n / 24)
    rw [hdiv]
  · change (Encoding.delimit (eDesc program)).length +
        12 * ((PairSweep.rawCoordinates count x).1.val % (n / 24)) + 9 +
        (PairSweep.rawCoordinates count x).2.val =
      (Encoding.delimit (eDesc program)).length +
        12 * ((x.val / 3) % (n / 24)) + (9 + x.val % 3)
    rw [hdiv, hmod]
    omega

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

private theorem rectangleDiagram_endpoint_left {a o R n count : ℕ}
    (C : Cslib.Circuits.Circuit signature a o) (checker processor : Desc) (src : ℕ)
    (hn : 4096 ≤ n) (hh : 2 * ((Encoding.delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (readOut : Fin (count * (n / 8)) → Fin o) (hread : Function.Injective readOut)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)
    (i : Fin (2 * (consumerLayout C (nativeLayout C
      (rectangle C checker processor src n R).circuitBase).consumers).count))
    (side : Fin 2) :
    (rectangleDiagram C checker processor src n R count hn hh hp readOut hread description
      hcap).endpoint (Fin.castAdd (count * (n / 8)) i, side) =
      liftSlots ((Nat.le_add_right ..).trans hcap)
        ((writtenCheckerDiagram C checker processor src n R (by omega) hh description).endpoint
          (i, side)) := by
  dsimp only [rectangleDiagram, id_eq]
  apply appendEndpoints_left

private theorem rectangleDiagram_endpoint_right {a o R n count : ℕ}
    (C : Cslib.Circuits.Circuit signature a o) (checker processor : Desc) (src : ℕ)
    (hn : 4096 ≤ n) (hh : 2 * ((Encoding.delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (readOut : Fin (count * (n / 8)) → Fin o) (hread : Function.Injective readOut)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)
    (i : Fin (count * (n / 8))) (side : Fin 2) :
    (rectangleDiagram C checker processor src n R count hn hh hp readOut hread description
      hcap).endpoint
      (Fin.natAdd (2 * (consumerLayout C (nativeLayout C
        (rectangle C checker processor src n R).circuitBase).consumers).count) i, side) =
      streamEndpoints C checker processor n (nativeLayout C
        (rectangle C checker processor src n R).circuitBase).consumers count R hn hh hp readOut
        hread hcap (i, side) := by
  dsimp only [rectangleDiagram, id_eq]
  apply appendEndpoints_right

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

private theorem rectangleInputCell_coord {a o R n : ℕ}
    (C : Cslib.Circuits.Circuit signature a o) (checker processor : Desc) (src : ℕ)
    (hn : 24 ≤ n) (hh : 2 * ((Encoding.delimit (eDesc checker)).length + 1) ≤ n)
    (hR : (rectangle C checker processor src n R).checkerCount ≤ R) (i : Fin a) :
    let headLen := (Encoding.delimit (eDesc checker)).length
    (rectangleInputCell C checker processor src n R hn hh hR i).1.val =
      (PackedAddress.address n headLen i.val 9).1 ∧
    (rectangleInputCell C checker processor src n R hn hh hR i).2.val =
      (PackedAddress.address n headLen i.val 9).2 :=
  ⟨rfl, rfl⟩

private theorem circuit_code_op_getElem? {a o : ℕ} (C : Cslib.Circuits.Circuit signature a o)
    (i : ℕ) (hi : i < C.size) :
    (match C.code.1[i]? with | some (op, _) => opMask op | none => 0) =
      opMask (C.program.lines ⟨i, hi⟩).op := by
  simp only [Cslib.Circuits.Circuit.code, Cslib.Circuits.Program.code_eq_ofFn_lines,
    Cslib.Circuits.Line.code, List.getElem?_ofFn, dite_eq_left hi]

private theorem rectangleOutputCell_coord {a o R n : ℕ}
    (C : Cslib.Circuits.Circuit signature a o) (checker processor : Desc) (src : ℕ)
    (hn : 24 ≤ n) (hh : 2 * ((Encoding.delimit (eDesc checker)).length + 1) ≤ n)
    (hR : (rectangle C checker processor src n R).checkerCount ≤ R) (j : Fin o) :
    let headLen := (Encoding.delimit (eDesc checker)).length
    (rectangleOutputCell C checker processor src n R hn hh hR j).1.val =
      (PackedAddress.address n headLen (a + C.size + j.val) 10).1 ∧
    (rectangleOutputCell C checker processor src n R hn hh hR j).2.val =
      (PackedAddress.address n headLen (a + C.size + j.val) 10).2 :=
  ⟨rfl, rfl⟩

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

private theorem evalAugBand3_eq (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (hr : 1 ≤ r) (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    (checker processor : Desc) (src R wc sz : ℕ)
    (hn : 4096 ≤ n) (hh : 2 * ((Encoding.delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n) (description : ℕ → ℕ)
    (ν : Param (n * 2) sz n →₀ ℕ) (x : FreeWindowParams)
    (hxw : x.w = w) (hxn : x.n = n) (hxt : x.t = t) (hxpc : x.pc = s.pc)
    (hxadv : x.adviceLen = adviceV.length) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst hfit
    let J := rectangle C checker processor src n R
    let N := nativeLayout C J.circuitBase
    let G := consumerLayout C N.consumers
    ∀ (hcap : J.checkerCount + processorCount (w + 1) n t ≤ R),
    let F := augmentedFreeDiagramComputable emit addr sel cmp family alu w n t p s adviceV dst
      (by omega) hfit checker processor src R hn hh hp description hcap
    let links := 2 * G.count + processorCount (w + 1) n t * (n / 8)
    let free := augFreeSiteCount r (w + 1) n t s.pc C.size
    ∀ a, 4 * links ≤ a → a < 4 * (links + free) →
      evalAugBand3 emit addr sel cmp family alu p dst (Encoding.delimit (eDesc checker)).length x
          (augInputCount r (w + 1) n t s.pc) C.size G.wireCount links
          (augFreeInputCount r (w + 1) n t s.pc) a =
        freeDiagramInput wc (2 * n - 1) F ν a := by
  intro C J N G hcap F links free a hlo3 hhi3
  have hR : J.checkerCount ≤ R := (Nat.le_add_right ..).trans hcap
  set headLen := (Encoding.delimit (eDesc checker)).length
  unfold evalAugBand3
  dsimp only
  rw [hxw, hxn, hxt, hxpc, hxadv]
  have hdiv1 : links ≤ a / 4 := by omega
  have hdiv2 : a / 4 < links + free := by omega
  rw [freeDiagramInput_of_div_site wc (2 * n - 1) F ν a hdiv1 hdiv2]
  set idx := a / 4 - links
  have hidxLt : idx < free := by omega
  set idxFin : Fin free := ⟨idx, hidxLt⟩
  set inpC := augInputCount r (w + 1) n t s.pc + C.size
  set freeIn := augFreeInputCount r (w + 1) n t s.pc
  have hcases := augmentedSiteEquiv_cases w n t s C.size (by omega) idxFin
  by_cases hTerm : idx < inpC
  · rw [ite_eq_left hTerm]
    have hsiteEq : F.site idxFin =
        rectangleTerminalSites C checker processor src n R (by omega) hh description hR
          ⟨idx, hTerm⟩ := by
      change rectangleExteriorSites (augmentedExteriorSpec w n t s) (by omega) hh description
        hR (augmentedSiteEquiv w n t s C.size (by omega) idxFin) = _
      rw [hcases.1 hTerm, rectangleExteriorSites, ExteriorSpec.sites_terminal]
    rw [hsiteEq]
    set after := consumersAfterRows C N description
    have htp := augSliceTerminalPort_eq_empty_slice emit addr sel cmp family alu w n t p s
      adviceV dst hr ht hfit (L := G) rfl after idx
    rw [htp, Option.getD_some]
    have hcoord := rectangleTerminalSites_coord C checker processor src (by omega) hh
      description hR ⟨idx, hTerm⟩
    split_ifs
    · exact hcoord.1.symm
    · exact hcoord.2.symm
  · rw [ite_eq_right hTerm]
    by_cases hIn : idx < inpC + freeIn
    · rw [ite_eq_left hIn]
      set jIn : Fin freeIn := ⟨idx - inpC, by omega⟩
      have hsiteEq : F.site idxFin =
          rectangleInputCell C checker processor src n R (by omega) hh hR
            (augmentedFreeInputEquiv w n t s (by omega) jIn).val := by
        change rectangleExteriorSites (augmentedExteriorSpec w n t s) (by omega) hh
          description hR (augmentedSiteEquiv w n t s C.size (by omega) idxFin) = _
        rw [hcases.2.1 hTerm hIn, rectangleExteriorSites, ExteriorSpec.sites_input]
      rw [hsiteEq]
      have hval := augmentedFreeInputEquiv_val w n t s (by omega) jIn
      have hcoord := rectangleInputCell_coord C checker processor src (by omega) hh hR
        (augmentedFreeInputEquiv w n t s (by omega) jIn).val
      rw [hval] at hcoord
      split_ifs
      · exact hcoord.1.symm
      · exact hcoord.2.symm
    · rw [ite_eq_right hIn]
      set jOut : Fin (augFreeOutputCount (w + 1) n t) := ⟨idx - (inpC + freeIn), by
        have : free = inpC + freeIn + augFreeOutputCount (w + 1) n t := rfl
        omega⟩
      have hsiteEq : F.site idxFin =
          rectangleOutputCell C checker processor src n R (by omega) hh hR
            (augmentedFreeOutputEquiv w n t s jOut).val := by
        change rectangleExteriorSites (augmentedExteriorSpec w n t s) (by omega) hh
          description hR (augmentedSiteEquiv w n t s C.size (by omega) idxFin) = _
        rw [hcases.2.2 hIn, rectangleExteriorSites, ExteriorSpec.sites_output]
      rw [hsiteEq]
      have hval := augmentedFreeOutputEquiv_val w n t s jOut
      have hcoord := rectangleOutputCell_coord C checker processor src (by omega) hh hR
        (augmentedFreeOutputEquiv w n t s jOut).val
      rw [hval] at hcoord
      split_ifs
      · exact hcoord.1.symm
      · exact hcoord.2.symm

private theorem evalAugBand5_eq (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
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
      origStartRow.getD c.val 0 = (columnAt c).observe (some (.next s))) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst hfit
    let J := rectangle C checker processor src n R
    let N := nativeLayout C J.circuitBase
    let G := consumerLayout C N.consumers
    ∀ (hcap : J.checkerCount + processorCount (w + 1) n t ≤ R),
      4 * ((2 * G.count + processorCount (w + 1) n t * (n / 8)) +
        augFreeSiteCount r (w + 1) n t s.pc C.size) ≤ R * (2 * n - 1) * 6 →
    let F := augmentedFreeDiagramComputable emit addr sel cmp family alu w n t p s adviceV dst
      (by omega) hfit checker processor src R hn hh hp description hcap
    let rG := windowGateRange emit addr sel cmp family alu w n t p s.pc dst checker adviceV.length
      R first count
    ∀ (x : FreeWindowParams),
      x.w = w → x.n = n → x.t = t → x.pc = s.pc → x.origStartRow = origStartRow →
      x.adviceLen = adviceV.length → x.baseG = rG.1 →
      x.addrsG = ((adviceV.map (·.1.val)).drop rG.1).take rG.2 →
      x.valsG = ((adviceV.map (·.2.val)).drop rG.1).take rG.2 →
      ∀ a, first ≤ a → a < first + count →
        R * (2 * n - 1) * 6 ≤ a → a < R * (2 * n - 1) * 6 + R * n →
        evalAugBand5 emit addr sel cmp family alu p dst
            (Encoding.delimit (eDesc checker)) (Encoding.delimit (eDesc processor)) x
            (augInputCount r (w + 1) n t s.pc) C.size G.wireCount (G.wireCount + G.count)
            J.checkerCount (R * (2 * n - 1) * 6) a =
          freeDiagramInput wc (2 * n - 1) F ν a := by
  intro C J N G hcap hlinks F rG x hxw hxn hxt hxpc hxst hxadv hxbG hxaG hxvG a hlo hhi hlo5 hhi5
  have hR : J.checkerCount ≤ R := (Nat.le_add_right ..).trans hcap
  set headLen := (Encoding.delimit (eDesc checker)).length
  set litBase := R * (2 * n - 1) * 6
  unfold evalAugBand5
  dsimp only
  rw [hxw, hxn, hxt, hxpc, hxst, hxadv, hxbG, hxaG, hxvG]
  set rel := a - litBase
  set row := rel / n
  set col := rel % n
  have hrowLt : row < R := by
    have hrelLt : rel < n * R := by rw [Nat.mul_comm]; omega
    exact Nat.div_lt_of_lt_mul hrelLt
  have hcolLt : col < n := Nat.mod_lt rel (by omega)
  have haEq : a = litBase + row * n + col := by
    have := Nat.div_add_mod rel n
    rw [Nat.mul_comm] at this
    dsimp only [row, col, rel] at this ⊢
    omega
  rw [haEq, freeDiagramInput_literal wc (2 * n - 1) F ν hlinks ⟨row, hrowLt⟩ ⟨col, hcolLt⟩]
  change _ = ((pinnedDiagram (rectangleDiagram C checker processor src n R
    (processorCount (w + 1) n t) hn hh hp (augmentedReadOutputIndex r (w + 1) n t)
    (augmentedReadOutputIndex_injective r (w + 1) n t) description hcap)
    (rectanglePin (augmentedExteriorSpec w n t s) (by omega) hh hR)).literal
    (⟨row, hrowLt⟩, ⟨col, hcolLt⟩)).toNat
  rw [pinnedDiagram_literal]
  by_cases hProc : J.checkerCount ≤ row
  · rw [ite_eq_left hProc]
    have hpinNone : rectanglePin (augmentedExteriorSpec w n t s) (by omega) hh hR
        (⟨row, hrowLt⟩, ⟨col, hcolLt⟩) = none := by
      unfold rectanglePin
      apply ExteriorSpec.pin_of_not_mem
      all_goals
        rintro ⟨idx, hidx⟩
        have hv := congrArg (fun z : LinkerWords.Slot R n => z.1.val) hidx
        change (checkerBoundary C checker processor src n R (by omega) hh _).1.val = row at hv
        apply hProc.not_gt
        rw [← hv]
        exact Fin.isLt _
    rw [hpinNone, Option.getD_none]
    congr 1
    change processorRowLiteral processor n col =
      rectangleLiteral checker processor J.checkerCount N.opcodes N.tags C
        (⟨row, hrowLt⟩, ⟨col, hcolLt⟩)
    unfold rectangleLiteral
    rw [ite_eq_right (Nat.not_lt.mpr hProc)]
    exact processorRowLiteral_eq processor n col
  · rw [ite_eq_right hProc]
    have hRowChk : row < J.checkerCount := by omega
    rw [rectanglePin_eq_closed C checker processor src (augmentedExteriorSpec w n t s)
      (by omega) hh hR (⟨row, hrowLt⟩, ⟨col, hcolLt⟩)]
    change _ = (Option.getD _ (rectangleLiteral checker processor J.checkerCount
      N.opcodes N.tags C (⟨row, hrowLt⟩, ⟨col, hcolLt⟩))).toNat
    unfold rectangleLiteral
    rw [ite_eq_left hRowChk, checkerLiteral_eq_closed C checker n N.opcodes N.tags row col
      (by omega) hRowChk]
    by_cases hH : col < headLen
    · rw [ite_eq_left hH, ite_eq_left hH, ite_eq_left hH, Option.getD_none]
    · rw [ite_eq_right hH, ite_eq_right hH, ite_eq_right hH]
      dsimp only
      set off := col - headLen
      set localIdx := off / 12
      set f := off % 12
      set v := row * (n / 24) + localIdx
      have hwireEq : G.wireCount =
          augInputCount r (w + 1) n t s.pc + C.size + augOutputCount r (w + 1) n t := rfl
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
          else if f ≤ 8 then
            (TagTape.circuitKind C N.opcodes N.tags ⟨v, h.2⟩).mask.testBit (f - 1)
          else false
        else false)).toNat
      by_cases hOk : localIdx < n / 24 ∧ v < G.wireCount + G.count
      · rw [ite_eq_left hOk, dite_eq_left hOk]
        by_cases hf8 : f ≤ 8
        · -- Only fields 9 and 10 can carry exterior pins.
          rw [dite_eq_right (by omega), dite_eq_right (by omega), Option.getD_none]
          by_cases hf0 : f = 0
          · rw [ite_eq_left hf0, ite_eq_left hf0]
            rfl
          · rw [ite_eq_right hf0, ite_eq_right hf0, ite_eq_left hf8, ite_eq_left hf8,
              circuitKind_eq_closed C N.opcodes N.tags ⟨v, hOk.2⟩]
            apply congrArg (fun m : ℕ => (m.testBit (f - 1)).toNat)
            change _ = if h1 : v < augInputCount r (w + 1) n t s.pc then 165
              else if h2 : v < augInputCount r (w + 1) n t s.pc + C.size then
                opMask (C.program.lines ⟨v - augInputCount r (w + 1) n t s.pc, by omega⟩).op
              else if v < G.wireCount then 153 else 129
            by_cases hv1 : v < augInputCount r (w + 1) n t s.pc
            · rw [ite_eq_left hv1, dite_eq_left hv1]
            · rw [ite_eq_right hv1, dite_eq_right hv1]
              by_cases hv2 : v < augInputCount r (w + 1) n t s.pc + C.size
              · rw [ite_eq_left hv2, dite_eq_left hv2]
                have hvb : vertBound litBase n headLen (litBase + row * n + col) = v :=
                  vertBound_at_cell litBase n headLen row col (by omega) hcolLt hOk.1
                have hloB : vertBound litBase n headLen first ≤ v := by
                  rw [← hvb, ← haEq]
                  exact vertBound_mono litBase n headLen hn hh hlo
                have hhiB : v ≤ vertBound litBase n headLen first + (a - first) := by
                  rw [← hvb]
                  have hadd : first + (a - first) = litBase + row * n + col := by omega
                  rw [← hadd]
                  exact vertBound_add_le litBase n headLen first (a - first) hn hh
                have hgd := augSliceGateDesc_eq_slice emit addr sel cmp family alu w n t p s
                  adviceV dst hr ht hfit
                  (vertBound litBase n headLen first - augInputCount r (w + 1) n t s.pc)
                  (count + 1) (v - augInputCount r (w + 1) n t s.pc) (by omega) (by omega)
                set Dfull := augmentedDag emit addr sel cmp family alu w n t p s adviceV dst
                have hgd' : augSliceGateDesc emit addr sel cmp family alu w n t p s.pc dst
                    adviceV.length rG.1 (((adviceV.map (·.1.val)).drop rG.1).take rG.2)
                    (((adviceV.map (·.2.val)).drop rG.1).take rG.2)
                    (v - augInputCount r (w + 1) n t s.pc) =
                    Dfull.gateDesc Dfull.cache Dfull.nodes.length Dfull.root
                      (v - augInputCount r (w + 1) n t s.pc) := hgd
                rw [hgd']
                have hVfull := augmentedDagSlice_valid emit addr sel cmp family alu w n t p s.pc dst
                  hfit adviceV.length 0 (adviceV.map (·.1.val)) (adviceV.map (·.2.val))
                have hfullEq := augmentedDagSlice_full_eq emit addr sel cmp family alu w n t p s
                  adviceV dst
                rw [hfullEq] at hVfull
                have hrc : Dfull.code Dfull.root = C.code :=
                  augmentedDag_rootCode emit addr sel cmp family alu w n t p s adviceV dst hfit
                rw [Dag.gateDesc_eq hVfull.1 (Dag.cache_valid _) Dfull.nodes.length
                  Dfull.root hVfull.2.2.1, hrc]
                exact circuit_code_op_getElem? C (v - augInputCount r (w + 1) n t s.pc) (by omega)
              · rw [ite_eq_right hv2, dite_eq_right hv2]
        · have hf0 : f ≠ 0 := by omega
          rw [ite_eq_right hf0, ite_eq_right hf0, ite_eq_right hf8, ite_eq_right hf8]
          by_cases hf9 : f = 9
          · rw [ite_eq_left hf9]
            by_cases hv1 : v < augInputCount r (w + 1) n t s.pc
            · rw [ite_eq_left hv1, dite_eq_left (by omega),
                evalAugInputPin_eq w n t s origStartRow hstart ⟨v, hv1⟩]
            · rw [ite_eq_right hv1, dite_eq_right (by omega), dite_eq_right (by omega)]
              rfl
          · rw [ite_eq_right hf9, dite_eq_right (by omega)]
            by_cases hf10 : f = 10
            · rw [ite_eq_left hf10]
              by_cases hvOut : augInputCount r (w + 1) n t s.pc + C.size ≤ v ∧
                  v < G.wireCount
              · rw [ite_eq_left hvOut, dite_eq_left (by omega),
                  evalAugOutputPin_eq w n t s ⟨v - (augInputCount r (w + 1) n t s.pc + C.size),
                    by change _ < augOutputCount r (w + 1) n t; omega⟩]
              · rw [ite_eq_right hvOut, dite_eq_right (by omega)]
                rfl
            · rw [ite_eq_right hf10, dite_eq_right (by omega)]
              rfl
      · rw [ite_eq_right hOk, dite_eq_right hOk, dite_eq_right (by omega),
          dite_eq_right (by omega)]
        rfl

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
  have hcapPos : 0 < n / 24 := by omega
  have hwireEq : augInputCount r (w + 1) n t s.pc + C.size + augOutputCount r (w + 1) n t =
      G.wireCount := rfl
  have hChk : (G.wireCount + G.count + n / 24 - 1) / (n / 24) = J.checkerCount :=
    (ceilDiv_eq_add_sub_div (G.wireCount + G.count) (n / 24)).symm
  have hR : J.checkerCount ≤ R := (Nat.le_add_right ..).trans hcap
  have hbits : StreamPipeline.bitCount (w + 1) n t = processorCount (w + 1) n t * (n / 8) := rfl
  unfold evalAugFreeInput
  dsimp only [x]
  rw [hCsize, hLcount, hwireEq, hChk]
  set links := 2 * G.count + processorCount (w + 1) n t * (n / 8)
  set free := augFreeSiteCount r (w + 1) n t s.pc C.size
  set headLen := (Encoding.delimit (eDesc checker)).length
  set litBase := R * (2 * n - 1) * 6
  set qBase := litBase + R * n
  -- Band 1: internal consumer links
  by_cases hB1 : a < 8 * G.count
  · rw [ite_eq_left hB1]
    unfold evalAugBand1
    dsimp only
    have hdivL : a / 4 < links := by omega
    rw [freeDiagramInput_of_div_lt_links wc (2 * n - 1) F ν a hdivL]
    dsimp only
    have hkLt : a / 8 < G.count := by omega
    have hkLo : first / 8 ≤ a / 8 := Nat.div_le_div_right hlo
    have hkHi : a / 8 < first / 8 + ((first + count + 7) / 8 - first / 8) := by omega
    set after := consumersAfterRows C N description
    have hpw := augSlicePairWords_eq_slice emit addr sel cmp family alu w n t p s adviceV dst
      hr ht hfit (L := G) rfl after hkLo hkHi hkLt
    let words := PairSweep.pairWords G (PairSweep.circuitConsumerMemory C G
      ((finCongr rfl).trans (PairSweep.consumerOrder C)) after)
    have hpw' : augSlicePairWords emit addr sel cmp family alu w n t p s.pc dst adviceV.length
        rL.1 (((adviceV.map (·.1.val)).drop rL.1).take rL.2)
        (((adviceV.map (·.2.val)).drop rL.1).take rL.2)
        (augInputCount r (w + 1) n t s.pc) G.wireCount (a / 8) =
        some (words (a / 8) 0, words (a / 8) 1, words (a / 8) 2, words (a / 8) 3) := hpw
    rw [hpw']
    dsimp only
    let u : Fin links × Fin 2 :=
      (⟨a / 4, hdivL⟩, ⟨(a / 2) % 2, Nat.mod_lt _ (by decide)⟩)
    have hdivL1 : a / 4 < 2 * (consumerLayout C N.consumers).count := by
      change a / 4 < 2 * G.count; omega
    have hFend : F.diagram.endpoint u =
        liftSlots hR ((writtenCheckerDiagram C checker processor src n R (by omega) hh
          description).endpoint (⟨a / 4, hdivL1⟩, u.2)) :=
      rectangleDiagram_endpoint_left C checker processor src hn hh hp
        (augmentedReadOutputIndex r (w + 1) n t) (augmentedReadOutputIndex_injective r (w + 1) n t)
        description hcap ⟨a / 4, hdivL1⟩ u.2
    rw [hFend]
    let eOrd := endpointOrder G.count (⟨a / 4, hdivL1⟩, u.2)
    have haddr := endpointOrder_address G.count (⟨a / 4, hdivL1⟩, u.2)
    have : eOrd.2.val < 4 := eOrd.2.isLt
    change 8 * eOrd.1.val + 2 * eOrd.2.val = 4 * (a / 4) + 2 * ((a / 2) % 2) at haddr
    have hfst : eOrd.1.val = a / 8 := by omega
    have hsnd : eOrd.2.val = (a / 2) % 4 := by omega
    have hpick : pickPairWord
        (words (a / 8) 0, words (a / 8) 1, words (a / 8) 2, words (a / 8) 3) ((a / 2) % 4) =
        PairSweep.pairWords G (PairSweep.circuitConsumerMemory C G (PairSweep.consumerOrder C)
          after) eOrd.1.val eOrd.2 := by
      unfold words
      rw [← hsnd, ← hfst, circuitConsumerMemory_finCongr_refl C N.consumers after]
      exact pickPairWord_apply _ eOrd.2
    rw [hpick]
    have hslot := writtenCheckerDiagram_endpoint_coord C checker processor src (by omega) hh
      description (⟨a / 4, hdivL1⟩, u.2)
    split_ifs
    · exact hslot.1.symm
    · exact hslot.2.symm
  · rw [ite_eq_right hB1]
    -- Band 2: stream links
    by_cases hB2 : a < 4 * links
    · rw [ite_eq_left hB2]
      unfold evalAugBand2
      dsimp only
      have hdivL : a / 4 < links := by omega
      rw [freeDiagramInput_of_div_lt_links wc (2 * n - 1) F ν a hdivL]
      dsimp only
      set iVal := (a - 8 * G.count) / 4
      have hiLt : iVal < processorCount (w + 1) n t * (n / 8) := by omega
      let iFin : Fin (processorCount (w + 1) n t * (n / 8)) := ⟨iVal, hiLt⟩
      let u : Fin links × Fin 2 :=
        (⟨a / 4, hdivL⟩, ⟨(a / 2) % 2, Nat.mod_lt _ (by decide)⟩)
      have huR : u.1 = Fin.natAdd (2 * G.count) iFin := by
        apply Fin.ext; dsimp only [u, iFin, iVal]
        have hsplit : a = 4 * (2 * G.count) + (a - 8 * G.count) := by omega
        calc a / 4 = (4 * (2 * G.count) + (a - 8 * G.count)) / 4 := congrArg (· / 4) hsplit
          _ = 2 * G.count + (a - 8 * G.count) / 4 := Nat.mul_add_div (by omega) _ _
      have hFend : F.diagram.endpoint u =
          streamEndpoints C checker processor n N.consumers (processorCount (w + 1) n t) R
            hn hh hp (augmentedReadOutputIndex r (w + 1) n t)
            (augmentedReadOutputIndex_injective r (w + 1) n t) hcap (iFin, u.2) := by
        have h1 := rectangleDiagram_endpoint_right C checker processor src hn hh hp
          (augmentedReadOutputIndex r (w + 1) n t)
          (augmentedReadOutputIndex_injective r (w + 1) n t) description hcap iFin u.2
        rw [show u = (Fin.natAdd (2 * G.count) iFin, u.2) from Prod.ext huR rfl]
        exact h1
      rw [hFend]
      have hfld := finalStreamLink_fields C checker processor n N.consumers
        (processorCount (w + 1) n t) (by omega) hh (augmentedReadOutputIndex r (w + 1) n t) iFin
      by_cases hep : (a / 2) % 2 = 0
      · have hu2 : u.2 = 0 := Fin.ext hep
        rw [ite_eq_left hep, hu2]
        split_ifs
        · exact hfld.1.symm
        · exact hfld.2.1.symm
      · have hu2 : u.2 = 1 := Fin.ext (by change (a / 2) % 2 = 1; omega)
        rw [ite_eq_right hep, hu2]
        split_ifs
        · exact hfld.2.2.1.symm
        · exact (processorSlotAddrFast_eq processor n (finProdFinEquiv.symm iFin).2).trans
            hfld.2.2.2.symm
    · rw [ite_eq_right hB2]
      -- Band 3: free exterior self-links
      by_cases hB3 : a < 4 * (links + free)
      · rw [ite_eq_left hB3]
        exact evalAugBand3_eq emit addr sel cmp family alu w n t p s adviceV dst hr ht hfit
          checker processor src R wc sz hn hh hp description ν x rfl rfl rfl rfl rfl hcap a
          (by change 4 * links ≤ a; omega) (by change a < 4 * (links + free); omega)
      · rw [ite_eq_right hB3]
        -- Band 4: blank record cells
        by_cases hB4 : a < litBase
        · rw [ite_eq_left hB4]
          exact (freeDiagramInput_blank wc (2 * n - 1) F ν a
            (by change 4 * (links + free) ≤ a; omega) hB4).symm
        · rw [ite_eq_right hB4]
          -- Band 5: literal template cells
          by_cases hB5 : a < qBase
          · rw [ite_eq_left hB5]
            exact evalAugBand5_eq emit addr sel cmp family alu w n t p s adviceV dst hr ht hfit
              checker processor src R wc sz first count hn hh hp description ν origStartRow hstart
              hcap hlinks x rfl rfl rfl rfl rfl rfl rfl rfl rfl a hlo hhi (by omega) hB5
          · rw [ite_eq_right hB5]
            -- Band 6: monomial query cells & zero above
            by_cases hB6 : a < qBase + counterSpan (n * 2) sz n
            · rw [ite_eq_left hB6, hquery a hlo hhi (by omega) hB6]
              let idx : Fin (counterSpan (n * 2) sz n) := ⟨a - qBase, by omega⟩
              have haQ : a = litBase + R * n + (counterIndex (n * 2) sz n
                  ((counterIndex (n * 2) sz n).symm idx)).val := by
                rw [Equiv.apply_symm_apply]; dsimp only [idx, qBase]; omega
              conv_rhs => rw [haQ]
              exact (freeDiagramInput_query wc (2 * n - 1) F ν hlinks _).symm
            · rw [ite_eq_right hB6]
              exact (freeDiagramInput_of_cells_le wc (2 * n - 1) F ν hlinks a (by omega)).symm

end Evaluator

/-! ### Section 4: Polynomial-time `evalAugFreeInput` and `augmentedBucketLiterals` -/

section BucketLiterals

private theorem boolToNat_polyTime {γ : Type} {encIn : γ ↪ List Bool} {b : γ → Bool}
    (hb : Turing.MultiTapeTM.ComputableInPolyTime b encIn encBool) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => (b x).toNat) encIn encNat :=
  (hb.ite (const (encOut := encNat) 1) (const 0)).of_enc_eq fun x => by
    apply congrArg encNat; cases b x <;> rfl

private theorem binary_testBit_bin_w {γ : Type} {encIn : γ ↪ List Bool} {v i : γ → ℕ}
    (hv : Turing.MultiTapeTM.ComputableInPolyTime v encIn encNat)
    (hi : Turing.MultiTapeTM.ComputableInPolyTime i encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => (v x).testBit (i x)) encIn encBool :=
  (binary_beq' (binary_and' (binary_shiftRight' hv hi) (const 1)) (const 1)).of_enc_eq fun x => by
    apply congrArg encBool
    simp [Nat.testBit]

private theorem pickPairWord_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {tup : γ → ℕ × ℕ × ℕ × ℕ} {q : γ → ℕ}
    (htup : Turing.MultiTapeTM.ComputableInPolyTime tup encIn ePairWords4)
    (hq : Turing.MultiTapeTM.ComputableInPolyTime q encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => pickPairWord (tup x) (q x))
      encIn encNat := by
  unfold pickPairWord
  poly_fields ⟨h0, h1, h2, h3⟩ := htup
  exact ite_decide (binary_beq' hq (const 0)) h0
    (ite_decide (binary_beq' hq (const 1)) h1
      (ite_decide (binary_beq' hq (const 2)) h2 h3)) |>.of_enc_eq fun x => by
    apply congrArg encNat; simp

private theorem packedAddress_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {n head v f : γ → ℕ}
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (hh : Turing.MultiTapeTM.ComputableInPolyTime head encIn encNat)
    (hv : Turing.MultiTapeTM.ComputableInPolyTime v encIn encNat)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => PackedAddress.address (n x) (head x) (v x) (f x))
      encIn (encProd encNat encNat) := by
  unfold PackedAddress.address
  have hcap := binary_div' hn (const 24)
  exact (binary_div' hv hcap).prod
    (binary_add' (binary_add' hh (binary_mul' (const 12) (binary_mod' hv hcap))) hf)

private theorem packedEndpoint_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {n head raw : γ → ℕ}
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (hh : Turing.MultiTapeTM.ComputableInPolyTime head encIn encNat)
    (hraw : Turing.MultiTapeTM.ComputableInPolyTime raw encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => PackedAddress.endpoint (n x) (head x) (raw x))
      encIn (encProd encNat encNat) := by
  unfold PackedAddress.endpoint
  exact packedAddress_polyTime hn hh (binary_div' hraw (const 3))
    (binary_add' (const 9) (binary_mod' hraw (const 3)))

private theorem counterSpan_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {m s n : γ → ℕ}
    (hm : Turing.MultiTapeTM.ComputableInPolyTime m encIn encNat)
    (hs : Turing.MultiTapeTM.ComputableInPolyTime s encIn encNat)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => counterSpan (m x) (s x) (n x))
      encIn encNat := by
  unfold counterSpan
  have hs1 := binary_add' hs (const 1)
  have hn1 := binary_add' hn (const 1)
  exact binary_add' (binary_mul' hs1 hm)
    (binary_mul' hs1 (binary_mul' hn1 (binary_mul' hn1 (binary_mul' hs1 hs1))))

private theorem selectParity_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {a : γ → ℕ} {slot : γ → ℕ × ℕ}
    (ha : Turing.MultiTapeTM.ComputableInPolyTime a encIn encNat)
    (hslot : Turing.MultiTapeTM.ComputableInPolyTime slot encIn (encProd encNat encNat)) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => if a x % 2 = 0 then (slot x).1 else (slot x).2) encIn encNat :=
  ((binary_beq' (binary_mod' ha (const 2)) (const 0)).ite
    ((fst encNat encNat).comp hslot) ((snd encNat encNat).comp hslot)).of_enc_eq fun x => by
      apply congrArg encNat
      by_cases hp : a x % 2 = 0
      · simp [hp]
      · simp [hp, beq_false_of_ne hp]

private theorem evalAugBand1_polyTime (emit : EventOutput.Family)
    (addr : PublicWiring.AddressFamily) (sel : PublicWiring.SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23)
    {γ : Type} {encIn : γ ↪ List Bool}
    {chkLen : γ → ℕ} {x : γ → FreeWindowParams} {inputs wireCount a : γ → ℕ}
    (hchkLen : Turing.MultiTapeTM.ComputableInPolyTime chkLen encIn encNat)
    (hx : Turing.MultiTapeTM.ComputableInPolyTime x encIn eFreeWindowParams)
    (hinp : Turing.MultiTapeTM.ComputableInPolyTime inputs encIn encNat)
    (hwc : Turing.MultiTapeTM.ComputableInPolyTime wireCount encIn encNat)
    (ha : Turing.MultiTapeTM.ComputableInPolyTime a encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun z => evalAugBand1 emit addr sel cmp family alu p dst (chkLen z) (x z) (inputs z)
        (wireCount z) (a z)) encIn encNat := by
  unfold evalAugBand1
  have hw := eFreeWindowParams_w_polyTime hx
  have hn := eFreeWindowParams_n_polyTime hx
  have ht := eFreeWindowParams_t_polyTime hx
  have hpc := eFreeWindowParams_pc_polyTime hx
  have hadv := eFreeWindowParams_adviceLen_polyTime hx
  have hbaseL := eFreeWindowParams_baseL_polyTime hx
  have haddrsL := eFreeWindowParams_addrsL_polyTime hx
  have hvalsL := eFreeWindowParams_valsL_polyTime hx
  have hopt := augSlicePairWords_polyTime emit addr sel cmp family alu p dst hw hn ht hpc hadv
    hbaseL haddrsL hvalsL hinp hwc (binary_div' ha (const 8))
  have hidx := binary_mod' (binary_div' ha (const 2)) (const 4)
  have hraw : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z => match augSlicePairWords emit addr sel cmp family alu (x z).w (x z).n (x z).t p
          (x z).pc dst (x z).adviceLen (x z).baseL (x z).addrsL (x z).valsL (inputs z)
          (wireCount z) (a z / 8) with
        | some tup => pickPairWord tup ((a z / 2) % 4)
        | none => 0) encIn encNat :=
    (optionElimPair hopt (const (encOut := encNat) 0)
      (pickPairWord_polyTime (snd encIn ePairWords4) (hidx.comp (fst _ _)))).of_enc_eq
      fun z => by
        apply congrArg encNat
        cases augSlicePairWords emit addr sel cmp family alu (x z).w (x z).n (x z).t p (x z).pc dst
          (x z).adviceLen (x z).baseL (x z).addrsL (x z).valsL (inputs z) (wireCount z)
          (a z / 8) <;> rfl
  exact selectParity_polyTime ha (packedEndpoint_polyTime hn hchkLen hraw)

private theorem evalAugBand2_polyTime (r : ℕ)
    {γ : Type} {encIn : γ ↪ List Bool}
    {chkLen procLen : γ → ℕ} {x : γ → FreeWindowParams}
    {inputs Csize Lcount checkerCount a : γ → ℕ}
    (hchkLen : Turing.MultiTapeTM.ComputableInPolyTime chkLen encIn encNat)
    (hprocLen : Turing.MultiTapeTM.ComputableInPolyTime procLen encIn encNat)
    (hx : Turing.MultiTapeTM.ComputableInPolyTime x encIn eFreeWindowParams)
    (hinp : Turing.MultiTapeTM.ComputableInPolyTime inputs encIn encNat)
    (hC : Turing.MultiTapeTM.ComputableInPolyTime Csize encIn encNat)
    (hL : Turing.MultiTapeTM.ComputableInPolyTime Lcount encIn encNat)
    (hChk : Turing.MultiTapeTM.ComputableInPolyTime checkerCount encIn encNat)
    (ha : Turing.MultiTapeTM.ComputableInPolyTime a encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun z => evalAugBand2 r (chkLen z) (procLen z) (x z) (inputs z) (Csize z) (Lcount z)
        (checkerCount z) (a z)) encIn encNat := by
  unfold evalAugBand2
  have hw := eFreeWindowParams_w_polyTime hx
  have hn := eFreeWindowParams_n_polyTime hx
  have ht := eFreeWindowParams_t_polyTime hx
  have hW := unary_to_binary.comp (unary_add' hw (const 1))
  have hq8 := binary_div' hn (const 8)
  have hi := binary_div' (binary_sub' ha (binary_mul' (const 8) hL)) (const 4)
  have how : Turing.MultiTapeTM.ComputableInPolyTime (fun z => outputWidth ((x z).w + 1))
      encIn encNat := by
    unfold outputWidth probeWidth
    exact binary_add' (binary_add' (binary_add' (binary_add' hW (const 1)) hW) (const 1)) (const 3)
  have ho1 := binary_mul' ht (const ((r + 2) * 1))
  have hf1 := binary_mul' ht how
  have hu := writerTicks_polyTime hW hn ht
  have ho2 := binary_mul' hu (const ((40 + 2) * 1))
  have hf2 := binary_mul' hu how
  have houtIdx := binary_add' (binary_add' (binary_add' (binary_add' ho1 hf1) (const 1))
    (binary_add' ho2 hf2)) hi
  have hs0 := packedAddress_polyTime hn hchkLen
    (binary_add' (binary_add' hinp hC) houtIdx) (const 10)
  have hs1 := (binary_add' hChk (binary_div' hi hq8)).prod
    (processorSlotAddrFastBits_polyTime hprocLen hn (binary_mod' hi hq8))
  have hslot : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z =>
        let W := (x z).w + 1
        let i := (a z - 8 * Lcount z) / 4
        if (a z / 2) % 2 = 0 then
          let o1 := (x z).t * ((r + 2) * 1)
          let f1 := (x z).t * outputWidth W
          let u := writerTicks W (x z).n (x z).t
          let o2 := u * ((40 + 2) * 1)
          let f2 := u * outputWidth W
          PackedAddress.address (x z).n (chkLen z)
            (inputs z + Csize z + ((o1 + f1 + 1) + (o2 + f2) + i)) 10
        else
          (checkerCount z + i / ((x z).n / 8),
            processorSlotAddrFastBits (procLen z) (x z).n (i % ((x z).n / 8))))
      encIn (encProd encNat encNat) :=
    ((binary_beq' (binary_mod' (binary_div' ha (const 2)) (const 2)) (const 0)).ite hs0 hs1
      |>.of_enc_eq fun z => by
        apply congrArg (encProd encNat encNat)
        by_cases hp : (a z / 2) % 2 = 0
        · simp [hp]
        · simp [hp, beq_false_of_ne hp])
  exact selectParity_polyTime ha hslot

private theorem evalAugBand3_polyTime (emit : EventOutput.Family)
    (addr : PublicWiring.AddressFamily) (sel : PublicWiring.SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23)
    {γ : Type} {encIn : γ ↪ List Bool}
    {chkLen : γ → ℕ} {x : γ → FreeWindowParams}
    {inputs Csize wireCount links freeIn a : γ → ℕ}
    (hchkLen : Turing.MultiTapeTM.ComputableInPolyTime chkLen encIn encNat)
    (hx : Turing.MultiTapeTM.ComputableInPolyTime x encIn eFreeWindowParams)
    (hinp : Turing.MultiTapeTM.ComputableInPolyTime inputs encIn encNat)
    (hC : Turing.MultiTapeTM.ComputableInPolyTime Csize encIn encNat)
    (hwc : Turing.MultiTapeTM.ComputableInPolyTime wireCount encIn encNat)
    (hlinks : Turing.MultiTapeTM.ComputableInPolyTime links encIn encNat)
    (hfreeIn : Turing.MultiTapeTM.ComputableInPolyTime freeIn encIn encNat)
    (ha : Turing.MultiTapeTM.ComputableInPolyTime a encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun z => evalAugBand3 emit addr sel cmp family alu p dst (chkLen z) (x z) (inputs z)
        (Csize z) (wireCount z) (links z) (freeIn z) (a z)) encIn encNat := by
  unfold evalAugBand3
  have hw := eFreeWindowParams_w_polyTime hx
  have hn := eFreeWindowParams_n_polyTime hx
  have ht := eFreeWindowParams_t_polyTime hx
  have hpc := eFreeWindowParams_pc_polyTime hx
  have hadv := eFreeWindowParams_adviceLen_polyTime hx
  have hheadLen := hchkLen
  have hidx := binary_sub' (binary_div' ha (const 4)) hlinks
  have hinpC := binary_add' hinp hC
  have htpOpt := augSliceTerminalPort_polyTime emit addr sel cmp family alu p dst hw hn ht hpc hadv
    (const 0) (const (encOut := encList encNat) []) (const (encOut := encList encNat) []) hwc hidx
  have hraw := optionGetDWithInput htpOpt (const 0)
  have hsTerm := packedEndpoint_polyTime hn hheadLen hraw
  have hsIn := packedAddress_polyTime hn hheadLen
    (augFreeInputAt_polyTime r hw hn ht hpc (binary_sub' hidx hinpC)) (const 9)
  have hsOut := packedAddress_polyTime hn hheadLen
    (binary_add' hinpC (augFreeOutputAt_polyTime r hw hn ht
      (binary_sub' hidx (binary_add' hinpC hfreeIn)))) (const 10)
  have hslot := ite_decide (binary_lt' hidx hinpC) hsTerm
    (ite_decide (binary_lt' hidx (binary_add' hinpC hfreeIn)) hsIn hsOut)
  exact selectParity_polyTime ha hslot

private theorem evalAugBand5_polyTime (emit : EventOutput.Family)
    (addr : PublicWiring.AddressFamily) (sel : PublicWiring.SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23)
    {γ : Type} {encIn : γ ↪ List Bool}
    {chkHdr procHdr : γ → List Bool} {x : γ → FreeWindowParams}
    {inputs Csize wireCount V checkerCount litBase a : γ → ℕ}
    (hchkHdr : Turing.MultiTapeTM.ComputableInPolyTime chkHdr encIn encBits)
    (hprocHdr : Turing.MultiTapeTM.ComputableInPolyTime procHdr encIn encBits)
    (hx : Turing.MultiTapeTM.ComputableInPolyTime x encIn eFreeWindowParams)
    (hinp : Turing.MultiTapeTM.ComputableInPolyTime inputs encIn encNat)
    (hC : Turing.MultiTapeTM.ComputableInPolyTime Csize encIn encNat)
    (hwc : Turing.MultiTapeTM.ComputableInPolyTime wireCount encIn encNat)
    (hV : Turing.MultiTapeTM.ComputableInPolyTime V encIn encNat)
    (hChk : Turing.MultiTapeTM.ComputableInPolyTime checkerCount encIn encNat)
    (hlit : Turing.MultiTapeTM.ComputableInPolyTime litBase encIn encNat)
    (ha : Turing.MultiTapeTM.ComputableInPolyTime a encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun z => evalAugBand5 emit addr sel cmp family alu p dst (chkHdr z) (procHdr z) (x z)
        (inputs z) (Csize z) (wireCount z) (V z) (checkerCount z) (litBase z) (a z))
      encIn encNat := by
  unfold evalAugBand5
  have hw := eFreeWindowParams_w_polyTime hx
  have hn := eFreeWindowParams_n_polyTime hx
  have ht := eFreeWindowParams_t_polyTime hx
  have hpc := eFreeWindowParams_pc_polyTime hx
  have hstart := eFreeWindowParams_origStartRow_polyTime hx
  have hadv := eFreeWindowParams_adviceLen_polyTime hx
  have hbaseG := eFreeWindowParams_baseG_polyTime hx
  have haddrsG := eFreeWindowParams_addrsG_polyTime hx
  have hvalsG := eFreeWindowParams_valsG_polyTime hx
  have hheadLen : Turing.MultiTapeTM.ComputableInPolyTime (fun z => (chkHdr z).length)
      encIn encNat :=
    unary_to_binary.comp (length_bits.comp hchkHdr)
  have hcap := binary_div' hn (const 24)
  have hrel := binary_sub' ha hlit
  have hrow := binary_div' hrel hn
  have hcol := binary_mod' hrel hn
  have hoff := binary_sub' hcol hheadLen
  have hloc := binary_div' hoff (const 12)
  have hf := binary_mod' hoff (const 12)
  have hv := binary_add' (binary_mul' hrow hcap) hloc
  have hgdOpt := augSliceGateDesc_polyTime emit addr sel cmp family alu p dst hw hn ht hpc hadv
    hbaseG haddrsG hvalsG (binary_sub' hv hinp)
  have hgateMask : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z => match augSliceGateDesc emit addr sel cmp family alu (x z).w (x z).n (x z).t p
          (x z).pc dst (x z).adviceLen (x z).baseG (x z).addrsG (x z).valsG
          ((a z - litBase z) / (x z).n * ((x z).n / 24) +
            ((a z - litBase z) % (x z).n - (chkHdr z).length) / 12 -
            inputs z) with
        | some (op, _) => opMask op
        | none => 0) encIn encNat :=
    (optionElimPair hgdOpt (const (encOut := encNat) 0)
      (opMask_polyTime ((fst encOp (encList encNat)).comp (snd encIn encGate)))).of_enc_eq
      fun z => by
        apply congrArg encNat
        cases augSliceGateDesc emit addr sel cmp family alu (x z).w (x z).n (x z).t p (x z).pc dst
          (x z).adviceLen (x z).baseG (x z).addrsG (x z).valsG _ <;> rfl
  have hmask := ite_decide (binary_lt' hv hinp) (const 165)
    (ite_decide (binary_lt' hv (binary_add' hinp hC)) hgateMask
      (ite_decide (binary_lt' hv hwc) (const 153) (const 129)))
  have hmaskBit := boolToNat_polyTime (binary_testBit_bin_w hmask (binary_sub' hf (const 1)))
  have hinPinOpt := evalAugInputPin_polyTime r hw hn ht hpc hstart hv
  have hinPinVal := boolToNat_polyTime (optionGetDWithInput hinPinOpt (const false))
  have houtPinOpt := evalAugOutputPin_polyTime r hw hn ht (binary_sub' hv (binary_add' hinp hC))
  have houtPinVal := boolToNat_polyTime (optionGetDWithInput houtPinOpt (const false))
  have hbr10 := (bool_and' (binary_le' (binary_add' hinp hC) hv) (binary_lt' hv hwc)).ite
    houtPinVal (const 0)
  have hbr9 := ite_decide (binary_lt' hv hinp) hinPinVal (const 0)
  have hf10 := (binary_beq' hf (const 10)).ite hbr10 (const 0)
  have hf9 := (binary_beq' hf (const 9)).ite hbr9 hf10
  have hf8 := ite_decide (binary_le' hf (const 8)) hmaskBit hf9
  have hf0 := (binary_beq' hf (const 0)).ite (const 1) hf8
  have hcell := (bool_and' (binary_lt' hloc hcap) (binary_lt' hv hV)).ite hf0 (const 0)
  have hfull := ite_decide (binary_le' hChk hrow)
    (boolToNat_polyTime (processorRowLiteralBits_polyTime hprocHdr hn hcol))
    (ite_decide (binary_lt' hcol hheadLen)
      (boolToNat_polyTime (bitsGetD_polyTime false hchkHdr hcol))
      hcell)
  refine hfull.of_enc_eq fun z => ?_
  apply congrArg encNat
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

theorem evalAugFreeInput_polyTime (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (List Bool × List Bool) × (FreeWindowParams × ℕ) =>
        evalAugFreeInput emit addr sel cmp family alu p dst q.1.1 q.1.2 q.2.1 q.2.2)
      (encProd (encProd encBits encBits) (encProd eFreeWindowParams encNat)) encNat := by
  let encH := encProd encBits encBits
  let encXN := encProd eFreeWindowParams encNat
  let encQ := encProd encH encXN
  poly_fields ⟨⟨hchkHdr, hprocHdr⟩, hx, ha⟩ from encQ
  have hchkLen := unary_to_binary.comp (length_bits.comp hchkHdr)
  have hprocLen := unary_to_binary.comp (length_bits.comp hprocHdr)
  have hw := eFreeWindowParams_w_polyTime hx
  have hn := eFreeWindowParams_n_polyTime hx
  have ht := eFreeWindowParams_t_polyTime hx
  have hpc := eFreeWindowParams_pc_polyTime hx
  have hadv := eFreeWindowParams_adviceLen_polyTime hx
  have hR := eFreeWindowParams_R_polyTime hx
  have hsz := eFreeWindowParams_sz_polyTime hx
  have hfirst := eFreeWindowParams_first_polyTime hx
  have hqSlice := eFreeWindowParams_querySlice_polyTime hx
  unfold evalAugFreeInput
  have hW := unary_to_binary.comp (unary_add' hw (const 1))
  have hD0 := augmentedDagSlice_polyTime emit addr sel cmp family alu p dst hw hn ht hpc hadv
    (const 0) (const (encOut := encList encNat) []) (const (encOut := encList encNat) [])
  have hK0 := dag_cache_polyTime hD0
  have hroot := augDag_root_polyTime hD0
  have hinputs := augInputCount_polyTime r hw hn ht hpc
  have houtputs := augOutputCount_polyTime r hw hn ht
  have hCsize := listGetDWithInput (eDagCache_sizes_polyTime hK0) hroot 0
  have hArity := listGetDWithInput (eDagCache_arities_polyTime hK0) hroot 0
  have hOutC := listGetDWithInput (eDagCache_outputs_polyTime hK0) hroot 0
  have hLcount := binary_add' hArity hOutC
  have hwireCount := binary_add' (binary_add' hinputs hCsize) houtputs
  have hV := binary_add' hwireCount hLcount
  have hcap := binary_div' hn (const 24)
  have hChk := binary_div' (binary_sub' (binary_add' hV hcap) (const 1)) hcap
  have hq8 := binary_div' hn (const 8)
  have hbits : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (List Bool × List Bool) × (FreeWindowParams × ℕ) =>
        StreamPipeline.bitCount (q.2.1.w + 1) q.2.1.n q.2.1.t)
      encQ encNat := by
    unfold StreamPipeline.bitCount processorCount
    exact binary_mul' (binary_div' (binary_add' (binary_mul'
      (binary_mul' (const 2) (binary_add' hW (const 1))) ht) hq8) hq8) hq8
  have hlinks := binary_add' (binary_mul' (const 2) hLcount) hbits
  have hfreeIn := augFreeInputCount_polyTime r hw hn ht hpc
  have hfree := augFreeSiteCount_polyTime r hw hn ht hpc hCsize
  have hlitBase := binary_mul' (binary_mul' hR (binary_sub' (binary_mul' (const 2) hn) (const 1)))
    (const 6)
  have hqBase := binary_add' hlitBase (binary_mul' hR hn)
  have hB1 := evalAugBand1_polyTime emit addr sel cmp family alu p dst hchkLen hx hinputs hwireCount
    ha
  have hB2 := evalAugBand2_polyTime r hchkLen hprocLen hx hinputs hCsize hLcount hChk ha
  have hB3 := evalAugBand3_polyTime emit addr sel cmp family alu p dst hchkLen hx hinputs hCsize
    hwireCount hlinks hfreeIn ha
  have hB5 := evalAugBand5_polyTime emit addr sel cmp family alu p dst hchkHdr hprocHdr hx hinputs
    hCsize hwireCount hV hChk hlitBase ha
  have hB6 := listGetD_binary (encA := encNat) (encL := encList encNat) 0 hqSlice
    (binary_sub' ha (DagPolyTime.binary_max' hfirst hqBase))
  have hqEnd := binary_add' hqBase (counterSpan_polyTime (binary_mul' hn (const 2)) hsz hn)
  exact ite_decide (binary_lt' ha (binary_mul' (const 8) hLcount)) hB1
    (ite_decide (binary_lt' ha (binary_mul' (const 4) hlinks)) hB2
      (ite_decide (binary_lt' ha (binary_mul' (const 4) (binary_add' hlinks hfree))) hB3
        (ite_decide (binary_lt' ha hlitBase) (const 0)
          (ite_decide (binary_lt' ha hqBase) hB5
            (ite_decide (binary_lt' ha hqEnd) hB6 (const 0))))))

/-- Polynomial-time emission of `WordEmitter.digits v bits` (high-bit-first). -/
theorem wordDigits_polyTime {γ : Type} {encIn : γ ↪ List Bool} {v bits : γ → ℕ}
    (hv : Turing.MultiTapeTM.ComputableInPolyTime v encIn encNat)
    (hbits : Turing.MultiTapeTM.ComputableInPolyTime bits encIn encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => WordEmitter.digits (v x) (bits x))
      encIn encBits := by
  have hmap : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => (List.range (bits x)).map fun j => (v x).testBit (bits x - 1 - j))
      encIn encBits :=
    mapToBitsWithInput (range_binary.comp hbits)
      (binary_testBit_bin_w (hv.comp (fst encIn encNat))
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
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (List Bool × List Bool) × FreeWindowParams =>
        augmentedBucketLiterals emit addr sel cmp family alu p dst q.1.1 q.1.2 q.2)
      (encProd (encProd encBits encBits) eFreeWindowParams) encBits := by
  let encH := encProd encBits encBits
  let encIn := encProd encH eFreeWindowParams
  unfold augmentedBucketLiterals
  have hx := snd encH eFreeWindowParams
  have hcount := eFreeWindowParams_count_polyTime hx
  have hfirst := eFreeWindowParams_first_polyTime hx
  have hwc := eFreeWindowParams_wc_polyTime hx
  have hpair := ((fst encH eFreeWindowParams).comp (fst encIn encNat)).prod
    ((hx.comp (fst encIn encNat)).prod
      (binary_add' (hfirst.comp (fst encIn encNat)) (snd encIn encNat)))
  have heval :=
    (evalAugFreeInput_polyTime emit addr sel cmp family alu p dst).comp hpair
  have hwd := wordDigits_polyTime heval (hwc.comp (fst encIn encNat))
  have hwd' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × FreeWindowParams) × ℕ =>
        WordEmitter.digits
          (evalAugFreeInput emit addr sel cmp family alu p dst q.1.1.1 q.1.1.2 q.1.2
            (q.1.2.first + q.2))
          q.1.2.wc)
      (encProd encIn encNat) encBits :=
    hwd.of_enc_eq fun _ => by dsimp only [Function.comp_apply]
  exact flatMapToBitsWithInput (range_binary.comp hcount) hwd'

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
