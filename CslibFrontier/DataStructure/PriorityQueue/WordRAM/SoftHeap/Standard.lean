/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Params
public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Program
public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Model
public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Insert
public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.ExtractMin
public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Collect
public import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Equiv
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.Loop
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Memory.Frame -- shake: keep
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Realize
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.Perm
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Flat `Program .standard` Batch Driver for the Parametric Word-RAM Soft Heap

Single-heap Word-RAM batch driver step toward #8624, after [Chazelle2000], Theorem 1.1 and
Section 5.1, Lemmas 5.1–5.2 (NECI TR 99-097 preprint, pp. 2, 12–13), and [PettieRamachandran2002],
Section 2.4, p. 19, Lemma 2.2 and Section 3.2, pp. 21–22, Figure 1 and Lemma 3.3. Packages
`shInsert`, `shExtractMin`, and batch `shCollectCorrupted` (without
`meld` or arbitrary-handle `delete`) into a single flat deterministic width-blind standard-basis
program (`Program .standard r`, `¬prog.ReadsWidth`, `prog.IsRandFree`) operating directly on
`State.init I.encode` under `Fits w I.wordBound`, hiding `shFuelBound` internally and certifying
`O(N * (r + 1) + M + 1)` (and `O(N * (rankThresholdForEps ε + 1) + M + 1)` for arbitrary
`0 < ε : ℚ`, where `rankThresholdForEps ε = Nat.log 2 (Nat.ceil (12 / ε)) + 1`) native Word-RAM
step counts alongside per-step corruption bounds and multiset-coupled `ckey` monotonicity.

## Main definitions

* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.SHOp`, `SHBatchInput`: batch operation type
  and flat input encoding (`[rankThreshold, ops.length] ++ ops.flatMap SHOp.encode`) with fit
  envelope `SHBatchInput.wordBound`.
* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.SHBatchResult`, `SHBatchExtract`,
  `SHBatchEntry`, `SHBatchStepRel`, `SHBatchTrace`: named output/trace structures
  (`SHBatchResult.equiv`), single-step transition relation, and trace witness.
* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.shBatchProg`, `SHBatchProgSafe`:
  self-contained `Memory.Prog` batch driver hiding `shFuelBound` internally.

## Main results

* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.realizes_shBatchProg`: uniform
  `Realizes .exact` (`work := 0`) certificate for `shBatchProg`.
* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.shBatchProg_spec`: end-to-end correctness,
  exact extract/corrupted output array layout, trace minimality/permutation/`ckey` monotonicity,
  per-step corruption bound, and amortized `memoryCost` bound for `shBatchProg`.
* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.exists_singleSoftHeap_batch_standard_program`
  and `exists_singleSoftHeap_batch_standard_program_eps`: single-heap batch step
  `Program .standard r` for arbitrary `rankThreshold : ℕ` or `0 < ε : ℚ` (extending PR02
  Lemma 2.2's `0 < ε < 1 / 2`) with `O(N * (r + 1) + M + 1)` native steps and per-step bounds.

## References

* [B. Chazelle, *The Soft Heap: An Approximate Priority Queue with Optimal Error Rate*,
  Journal of the ACM 47(6), 2000][Chazelle2000], Theorem 1.1 and Section 5.1, Lemmas 5.1–5.2
  (NECI TR 99-097 preprint, pp. 2, 12–13).
* [S. Pettie and V. Ramachandran, *An Optimal Minimum Spanning Tree Algorithm*,
  Journal of the ACM 49(1), 2002][PettieRamachandran2002], Section 2.4, p. 19, Lemma 2.2 and
  Section 3.2, pp. 21–22, Figure 1 and Lemma 3.3.
-/

namespace Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory

public section

/-! ### Batch Input and Output Types -/

/-- Batch operation for a Word-RAM soft heap: insert `(val, origKey)` or extract minimum. -/
inductive SHOp where
  /-- Insert payload `val` with original key `origKey`. -/
  | insert (val origKey : ℕ)
  /-- Extract an item with minimum corrupted key. -/
  | extractMin
  deriving DecidableEq

/-- 3-word flat encoding of a batch operation (`[0, val, origKey]` or `[1, 0, 0]`). -/
@[expose, simp] def SHOp.encode : SHOp → List ℕ
  | .insert v k => [0, v, k]
  | .extractMin => [1, 0, 0]

/-- `true` iff the operation is an insertion. -/
@[expose, simp] def SHOp.isInsert : SHOp → Bool
  | .insert _ _ => true
  | .extractMin => false

/-- `true` iff the operation is a minimum extraction. -/
@[expose, simp] def SHOp.isExtract : SHOp → Bool
  | .insert _ _ => false
  | .extractMin => true

/-- Batch Soft-Heap problem instance with corruption rank threshold `rankThreshold` and operation
list `ops`. -/
structure SHBatchInput where
  /-- Corruption rank threshold `r` (corrupted items bounded by `12 / 2 ^ r` times inserts). -/
  rankThreshold : ℕ
  /-- Sequence of `insert` and `extractMin` operations. -/
  ops : List SHOp

namespace SHBatchInput

/-- Number of insert operations in `I.ops`. -/
@[expose] def numInserts (I : SHBatchInput) : ℕ :=
  I.ops.countP SHOp.isInsert

/-- Number of extract-min operations in `I.ops`. -/
@[expose] def numExtracts (I : SHBatchInput) : ℕ :=
  I.ops.countP SHOp.isExtract

/-- Sequence of `(val, origKey)` pairs inserted by `I.ops`. -/
@[expose] def insertedItems (I : SHBatchInput) : List (ℕ × ℕ) :=
  I.ops.filterMap fun
    | .insert v k => some (v, k)
    | .extractMin => none

/-- Flat Word-RAM input word list `[rankThreshold, ops.length] ++ ops.flatMap SHOp.encode`. -/
@[expose] def encode (I : SHBatchInput) : List ℕ :=
  [I.rankThreshold, I.ops.length] ++ I.ops.flatMap SHOp.encode

/-- Maximum payload value or original key occurring in `I.ops`. -/
@[expose] def maxWord (I : SHBatchInput) : ℕ :=
  I.ops.foldl
    (fun acc op => match op with
      | .insert v k => max acc (max v k)
      | .extractMin => acc)
    0

/-- Word-value envelope sufficient for `I.encode`, internal pools, `shFuelBound`, and output
arrays (`w = O(log maxWord + log (r + 1) + log (ops.length + 1))`). -/
@[expose] def wordBound (I : SHBatchInput) : ℕ :=
  I.maxWord + shFuelBound I.rankThreshold I.ops.length + 34 * I.ops.length + 34

private theorem flatMap_encode_length (ops : List SHOp) :
    (ops.flatMap SHOp.encode).length = 3 * ops.length := by
  rw [Nat.mul_comm]
  exact List.length_flatMap_of_forall_length_eq fun op _ => by cases op <;> rfl

/-- Length of `I.encode` (`2 + 3 * I.ops.length`). -/
theorem encode_length (I : SHBatchInput) :
    I.encode.length = 2 + 3 * I.ops.length := by
  simp only [encode, List.length_append, List.length_cons, List.length_nil,
    flatMap_encode_length]

/-- Insert count plus extract count equals total operation count. -/
theorem numInserts_add_numExtracts (I : SHBatchInput) :
    I.numInserts + I.numExtracts = I.ops.length := by
  dsimp only [numInserts, numExtracts]
  induction I.ops with
  | nil => rfl
  | cons op rest ih =>
    cases op <;> simp [List.countP_cons] <;> omega

/-- Number of inserted items equals `I.numInserts`. -/
theorem insertedItems_length (I : SHBatchInput) :
    I.insertedItems.length = I.numInserts := by
  dsimp only [insertedItems, numInserts]
  induction I.ops with
  | nil => rfl
  | cons op rest ih => cases op <;> simp [List.countP_cons, ih]

/-- Every inserted `(val, origKey)` in `I.ops` is bounded by `I.maxWord`. -/
theorem le_maxWord_of_mem {I : SHBatchInput} {v k : ℕ} (hmem : SHOp.insert v k ∈ I.ops) :
    v ≤ I.maxWord ∧ k ≤ I.maxWord := by
  let words : SHOp → Option ℕ
    | .insert v k => some (max v k)
    | .extractMin => none
  have hword : max v k ∈ I.ops.filterMap words :=
    List.mem_filterMap.mpr ⟨.insert v k, hmem, rfl⟩
  have hmax : (I.ops.filterMap words).foldl max 0 = I.maxWord := by
    rw [List.foldl_filterMap, maxWord]
    congr 1
    funext acc op
    cases op <;> rfl
  have hle := hmax ▸ List.mem_le_foldl_max (a := 0) hword
  exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

/-- Every word and length of `I.encode` fits in `w` bits when `Fits w I.wordBound`. -/
theorem inputFits_encode {w : ℕ} (I : SHBatchInput) (hw : Fits w I.wordBound) :
    InputFits w I.encode := by
  have := rank_le_shFuelBound I.rankThreshold I.ops.length
  have hlen := I.encode_length
  dsimp only [wordBound] at hw
  refine ⟨by fits, fun x hx => ?_⟩
  simp only [encode, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    List.mem_flatMap] at hx
  rcases hx with (rfl | rfl) | ⟨op, hop, hxin⟩
  · fits
  · fits
  · cases op with
    | insert v k =>
      have := le_maxWord_of_mem hop
      simp only [SHOp.encode, List.mem_cons, List.mem_nil_iff, or_false] at hxin
      rcases hxin with rfl | rfl | rfl <;> fits
    | extractMin =>
      simp only [SHOp.encode, List.mem_cons, List.mem_nil_iff, or_false] at hxin
      rcases hxin with rfl | rfl | rfl <;> fits

private theorem flatMap_encode_getD (ops : List SHOp) (j c : ℕ) (hj : j < ops.length)
    (hc : c < 3) :
    (ops.flatMap SHOp.encode).getD (3 * j + c) 0 = (ops[j].encode).getD c 0 := by
  induction ops generalizing j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons op rest ih =>
    have hlen : op.encode.length = 3 := by cases op <;> rfl
    cases j with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      exact List.getD_append _ _ _ _ (by omega)
    | succ j' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hge : op.encode.length ≤ 3 * (j' + 1) + c := by omega
      rw [List.getD_append_right _ _ _ _ hge, hlen,
        show 3 * (j' + 1) + c - 3 = 3 * j' + c by omega]
      exact ih j' (Nat.lt_of_succ_lt_succ hj)

/-- Initial memory readout for operation `j < I.ops.length` at offset `c < 3`. -/
private theorem mem_init_op (I : SHBatchInput) (j c : ℕ) (hj : j < I.ops.length) (hc : c < 3) :
    (Memory.State.init I.encode).mem (3 + 3 * j + c) = (I.ops[j].encode).getD c 0 := by
  rw [show 3 + 3 * j + c = (2 + 3 * j + c) + 1 by omega]
  change (Data.init (r := 0) I.encode).mem ((2 + 3 * j + c) + 1) = _
  rw [Data.init_mem_succ]
  dsimp only [encode]
  rw [List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
  simp only [List.length_cons, List.length_nil, show 2 + 3 * j + c - 2 = 3 * j + c by omega]
  exact flatMap_encode_getD I.ops j c hj hc

end SHBatchInput

/-- Output summary returned by `shBatchProg`: base address `extBase` of the `numExtracts`
3-word extract records `(found, val, key)`, base address `corBase` of the harvested corrupted
payload array, and its length `corCount`. -/
structure SHBatchResult where
  /-- Base address of the extract records array (`(found, val, key)` of stride `3`). -/
  extBase : ℕ
  /-- Base address of the harvested corrupted item payloads array. -/
  corBase : ℕ
  /-- Number of corrupted items written to `corBase[0..corCount)`. -/
  corCount : ℕ
  deriving DecidableEq

/-- Canonical 3-word tuple equivalence for `SHBatchResult`. -/
@[expose] def SHBatchResult.equiv : SHBatchResult ≃ ℕ × ℕ × ℕ where
  toFun r := (r.extBase, r.corBase, r.corCount)
  invFun := fun (extBase, corBase, corCount) => ⟨extBase, corBase, corCount⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding SHBatchResult := .ofEquiv SHBatchResult.equiv

/-- Single extraction outcome `(found, val, key)` stored at `extBase + 3 * j`. -/
structure SHBatchExtract where
  /-- `1` if an item was extracted, `0` if the heap was empty at that operation. -/
  found : ℕ
  /-- Extracted payload value (`0` if empty). -/
  val : ℕ
  /-- Extracted corrupted key (`0` if empty). -/
  key : ℕ
  deriving DecidableEq

/-- Read the `j`-th 3-word extraction record from `mem` at base address `base`. -/
@[expose] def SHBatchExtract.readFrom (mem : ℕ → ℕ) (base j : ℕ) : SHBatchExtract :=
  ⟨mem (base + 3 * j), mem (base + 3 * j + 1), mem (base + 3 * j + 2)⟩

/-- Surviving or extracted soft-heap entry `(val, origKey, ckey)`. -/
structure SHBatchEntry where
  /-- Item payload value. -/
  val : ℕ
  /-- Original key at insertion time. -/
  origKey : ℕ
  /-- Current (possibly corrupted) upper-bound key. -/
  ckey : ℕ
  deriving DecidableEq

/-- Single-step algebraic transition relation for `I.ops[j]?` from heap state `st` to `st'`,
with extraction sequence `extracts`. Enforces multiset-coupled `ckey` non-decrease
(`List.Forall₂` on a permutation) across both `.insert` and `.extractMin`, non-degradation
(`origKey ≤ ckey`), and minimum-`ckey` extraction. -/
@[expose] def SHBatchStepRel (I : SHBatchInput) (extracts : List SHBatchExtract) (j : ℕ)
    (st st' : List SHBatchEntry) : Prop :=
  match I.ops[j]? with
  | some (.insert v k) =>
      ∃ (e_new : SHBatchEntry) (st'_rest : List SHBatchEntry),
        e_new.val = v ∧ e_new.origKey = k ∧
        st'.Perm (e_new :: st'_rest) ∧
        List.Forall₂ (fun a b => a.val = b.val ∧ a.origKey = b.origKey ∧ a.ckey ≤ b.ckey)
          st st'_rest ∧
        ∀ e ∈ st', e.origKey ≤ e.ckey
  | some .extractMin =>
      ∃ ex : SHBatchExtract,
        extracts[(I.ops.take j).countP SHOp.isExtract]? = some ex ∧
        (st = [] → ex = ⟨0, 0, 0⟩ ∧ st' = []) ∧
        (st ≠ [] →
          ∃ (e : SHBatchEntry) (st_rest st'_perm : List SHBatchEntry),
            st.Perm (e :: st_rest) ∧
            ex = ⟨1, e.val, e.ckey⟩ ∧ e.origKey ≤ e.ckey ∧
            (∀ p ∈ st, e.ckey ≤ p.ckey) ∧
            st'.Perm st'_perm ∧
            List.Forall₂ (fun a b => a.val = b.val ∧ a.origKey = b.origKey ∧ a.ckey ≤ b.ckey)
              st_rest st'_perm)
  | none => False

/-- Full algebraic execution trace for `I : SHBatchInput`, certifying extract-min minimality,
key non-degradation (`origKey ≤ ckey`), multiset-coupled `ckey` monotonicity (`SHBatchStepRel`),
item conservation (`Perm I.insertedItems`), and the per-step corruption bound
`2 ^ I.rankThreshold * #corrupted ≤ 12 * #inserts`. -/
structure SHBatchTrace (I : SHBatchInput) where
  /-- Sequence of extraction outcomes in operation order. -/
  extracts : List SHBatchExtract
  /-- Items returned by non-empty extractions (`found = 1`). -/
  extractedEntries : List SHBatchEntry
  /-- Surviving items remaining in the soft heap after all operations. -/
  remaining : List SHBatchEntry
  /-- Payload values of surviving corrupted items (`origKey < ckey`). -/
  corrupted : List ℕ
  /-- Step-by-step heap entry states of length `I.ops.length + 1`. -/
  states : List (List SHBatchEntry)
  /-- Extract list length equals `I.numExtracts`. -/
  extracts_length : extracts.length = I.numExtracts
  /-- Non-empty extract records match `extractedEntries` in order. -/
  extracts_found :
    (extracts.filter (fun ex => decide (ex.found = 1))).map (fun ex => (ex.val, ex.key)) =
      extractedEntries.map (fun e => (e.val, e.ckey))
  /-- Extracted items satisfy `origKey ≤ ckey`. -/
  extracted_origKey_le : ∀ e ∈ extractedEntries, e.origKey ≤ e.ckey
  /-- Surviving items satisfy `origKey ≤ ckey`. -/
  remaining_origKey_le : ∀ e ∈ remaining, e.origKey ≤ e.ckey
  /-- Harvested corrupted list consists of `val` for surviving items with `origKey < ckey`. -/
  corrupted_eq :
    corrupted = (remaining.filter (fun e => decide (e.origKey < e.ckey))).map SHBatchEntry.val
  /-- All extracted and surviving `(val, origKey)` pairs form a permutation of `I.insertedItems`. -/
  items_perm :
    ((extractedEntries ++ remaining).map (fun e => (e.val, e.origKey))).Perm I.insertedItems
  /-- Final corruption bound after all operations. -/
  corrupted_bound : 2 ^ I.rankThreshold * corrupted.length ≤ 12 * I.numInserts
  /-- State trace length equals `I.ops.length + 1`. -/
  states_length : states.length = I.ops.length + 1
  /-- Initial heap state is empty. -/
  states_head : states.head? = some []
  /-- Final heap state equals `remaining`. -/
  states_last : states.getLast? = some remaining
  /-- Every intermediate heap state satisfies `origKey ≤ ckey` on all surviving items. -/
  states_origKey_le : ∀ j ≤ I.ops.length, ∀ st : List SHBatchEntry,
    states[j]? = some st → ∀ e ∈ st, e.origKey ≤ e.ckey
  /-- Per-step corruption bound at every step `j ≤ I.ops.length`. -/
  states_corrupted_bound : ∀ j ≤ I.ops.length, ∀ st : List SHBatchEntry,
    states[j]? = some st →
    2 ^ I.rankThreshold * (st.filter (fun e => decide (e.origKey < e.ckey))).length ≤
      12 * (I.ops.take j).countP SHOp.isInsert
  /-- Every operation step preserves heap membership with non-decreasing `ckey` and extracts a
  minimum `ckey`. -/
  step_spec : ∀ j : ℕ, j < I.ops.length →
    ∃ st st' : List SHBatchEntry,
      states[j]? = some st ∧ states[j + 1]? = some st' ∧
      SHBatchStepRel I extracts j st st'

/-- Rational per-step corruption bound when `I.rankThreshold = rankThresholdForEps ε`
with `0 < ε`. -/
theorem SHBatchTrace.states_corrupted_le_eps {I : SHBatchInput} (trace : SHBatchTrace I)
    {ε : ℚ} (hε : 0 < ε) (hrt : I.rankThreshold = rankThresholdForEps ε)
    {j : ℕ} (hj : j ≤ I.ops.length) {st : List SHBatchEntry}
    (hst : trace.states[j]? = some st) :
    ((st.filter (fun e => decide (e.origKey < e.ckey))).length : ℚ) ≤
      ε * (((I.ops.take j).countP SHOp.isInsert : ℕ) : ℚ) :=
  rat_le_eps_mul_of_pow_mul_le hε (hrt ▸ trace.states_corrupted_bound j hj st hst)

end

/-! ### Private Batch Driver and `realize` Certificates -/

private structure SHBatchEnv where
  fuel : ℕ
  extBase : ℕ
  deriving DecidableEq

private def SHBatchEnv.equiv : SHBatchEnv ≃ ℕ × ℕ where
  toFun e := (e.fuel, e.extBase)
  invFun := fun (fuel, extBase) => ⟨fuel, extBase⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : WordEncoding SHBatchEnv := .ofEquiv SHBatchEnv.equiv

private structure SHBatchState where
  opIdx : ℕ
  extCount : ℕ
  handle : SHHandle
  deriving DecidableEq

private def SHBatchState.equiv : SHBatchState ≃ ℕ × ℕ × SHHandle where
  toFun s := (s.opIdx, s.extCount, s.handle)
  invFun := fun (opIdx, extCount, handle) => ⟨opIdx, extCount, handle⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : WordEncoding SHBatchState := .ofEquiv SHBatchState.equiv

private theorem realizes_allocPool_pair : Realizes .exact
    (fun p : ℕ × ℕ => allocPool p.1 p.2)
    (WordEncoding.encode (α := ℕ × ℕ))
    (WordEncoding.encode (α := ℕ × ℕ))
    (fun w p s => Fits w (s.frontier + 3 * (p.1 + 1) + 12 * (p.2 + 1) + 16))
    (fun _ _ => 0) :=
  realizes_allocPool.reindex
    (fun p : ℕ × ℕ => fun i : Fin 2 => if i.val = 0 then p.1 else p.2)
    (WordEncoding.encode (α := ℕ × ℕ)) id
    (fun p i => by fin_cases i <;> rfl)

private def shBatchStep (x : SHBatchEnv × SHBatchState) : Memory.Prog SHBatchState := do
  let env := x.1
  let st := x.2
  let tag ← Memory.read (3 + 3 * st.opIdx)
  if tag = 0 then
    let val ← Memory.read (3 + 3 * st.opIdx + 1)
    let origKey ← Memory.read (3 + 3 * st.opIdx + 2)
    let h' ← shInsert (st.handle, val, origKey, env.fuel)
    pure ⟨st.opIdx + 1, st.extCount, h'⟩
  else
    let res ← shExtractMin (st.handle, env.fuel)
    Memory.write (env.extBase + 3 * st.extCount) res.found
    Memory.write (env.extBase + 3 * st.extCount + 1) res.val
    Memory.write (env.extBase + 3 * st.extCount + 2) res.key
    pure ⟨st.opIdx + 1, st.extCount + 1, res.handle⟩

private def SHBatchStepSafe (w : ℕ) (x : SHBatchEnv × SHBatchState) (s : Memory.State) : Prop :=
  let env := x.1
  let st := x.2
  Fits w (3 + 3 * st.opIdx + 2) ∧
  Fits w (st.opIdx + 1) ∧
  (s.mem (3 + 3 * st.opIdx) = 0 →
    shInsertSafe w (st.handle, s.mem (3 + 3 * st.opIdx + 1),
      s.mem (3 + 3 * st.opIdx + 2), env.fuel) s) ∧
  (s.mem (3 + 3 * st.opIdx) ≠ 0 →
    shExtractMinSafe w (st.handle, env.fuel) s ∧
    Fits w (env.extBase + 3 * st.extCount + 2) ∧
    Fits w (st.extCount + 1))

private theorem realizes_shBatchStep : Realizes .exact
    shBatchStep
    (appendWords (WordEncoding.encode (α := SHBatchEnv))
      (WordEncoding.encode (α := SHBatchState)))
    (WordEncoding.encode (α := SHBatchState))
    SHBatchStepSafe (fun _ _ => 0) := by
  realize [realizes_shInsert, realizes_shExtractMin] rewriting [shBatchStep]
  all_goals
    obtain ⟨hop, hidx, hins, hext⟩ := h
    first | fits | exact hins (by assumption) | exact (hext (by assumption)).1

/-! ### Public Batch Program and Certificates -/

public section

/-- Self-contained `Memory.Prog` batch Soft-Heap driver (`d = (rankThreshold, ops.length)`),
hiding `shFuelBound` internally and returning `(extBase, corBase, corCount)`. -/
def shBatchProg (d : ℕ × ℕ) : Memory.Prog SHBatchResult := do
  let pool ← allocPool d.2 (2 * d.2)
  let extBase ← Memory.allocDirty (3 * d.2)
  let corBase ← Memory.allocDirty d.2
  let fuel := shFuelBound d.1 d.2
  let initHandle : SHHandle := ⟨pool.1, pool.2, 0, 0, 0, d.1⟩
  let st ← iterate shBatchStep ⟨fuel, extBase⟩ d.2 ⟨0, 0, initHandle⟩
  let corCount ← shCollectCorrupted (st.handle, 0, corBase, 0, fuel)
  pure ⟨extBase, corBase, corCount⟩

/-- Native safety domain for `shBatchProg`. -/
def SHBatchProgSafe (w : ℕ) (d : ℕ × ℕ) (s : Memory.State) : Prop :=
  let pool := (Memory.spec 0).clientResult s (allocPool d.2 (2 * d.2))
  let s₁ := (Memory.spec 0).clientState s (allocPool d.2 (2 * d.2))
  let extBase := s₁.frontier
  let s₂ : Memory.State := ⟨s₁.mem, s₁.frontier + 3 * d.2⟩
  let corBase := s₂.frontier
  let s₃ : Memory.State := ⟨s₂.mem, s₂.frontier + d.2⟩
  let fuel := shFuelBound d.1 d.2
  let env : SHBatchEnv := ⟨fuel, extBase⟩
  let initSt : SHBatchState := ⟨0, 0, ⟨pool.1, pool.2, 0, 0, 0, d.1⟩⟩
  let st := (Memory.spec 0).clientResult s₃ (iterate shBatchStep env d.2 initSt)
  let s₄ := (Memory.spec 0).clientState s₃ (iterate shBatchStep env d.2 initSt)
  Fits w 16 ∧
  Fits w (s.frontier + 3 * (d.2 + 1) + 12 * (2 * d.2 + 1) + 16) ∧
  Fits w fuel ∧
  iterationSafe shBatchStep SHBatchStepSafe w env d.2 initSt s₃ ∧
  shCollectCorruptedSafe w (st.handle, 0, corBase, 0, fuel) s₄

/-- `shBatchProg` admits a uniform `Realizes .exact` compilation certificate (`work := 0`). -/
theorem realizes_shBatchProg : Realizes .exact
    shBatchProg
    (WordEncoding.encode (α := ℕ × ℕ))
    (WordEncoding.encode (α := SHBatchResult))
    SHBatchProgSafe (fun _ _ => 0) := by
  set_option realize.stageLoopEnv true in
  realize [realizes_allocPool_pair, realizes_shBatchStep, realizes_shCollectCorrupted]
    rewriting [shBatchProg, shFuelBound]
  all_goals
    obtain ⟨h16, hpool, hfuel, hiter, hcol⟩ := h
    dsimp only [shFuelBound] at hfuel
    first | exact hiter | exact hcol | fits

end

/-! ### Framing and Proof Helpers for `shBatchProg_spec` -/

private theorem itemListRep_fits {w itemBase : ℕ} {mem : ℕ → ℕ} {head tail : ℕ}
    {items : List SHItem} (hmem_fits : ∀ a, Fits w (mem a))
    (hrep : ItemListRep itemBase mem head tail items) :
    ∀ it ∈ items, Fits w it.val := by
  induction items generalizing head tail with
  | nil => exact fun _ h => nomatch h
  | cons it rest ih =>
    obtain ⟨_, h0, _, hrest⟩ := ItemListRep.pop hrep
    rintro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h0 ▸ hmem_fits _
    · exact ih hrest x hx'

private theorem treeMemRep_fits {w rt itemBase nodeBase : ℕ} {s : Memory.State} {t : SHTree}
    (hwf : Memory.WellFormed w s) (hrep : TreeMemRep rt itemBase nodeBase s.mem t) :
    ∀ p ∈ t.allEntries, Fits w p.1.val ∧ Fits w p.2 := by
  induction hrep with
  | @node id r ck items l r' _ h0 _ _ _ h45 _ _ _ _ ihL ihR =>
    intro p hp
    simp only [SHTree.allEntries_node, List.mem_append, List.mem_map] at hp
    rcases hp with (⟨it, hit, rfl⟩ | hL) | hR
    · exact ⟨itemListRep_fits hwf.mem_fits h45 it hit, h0 ▸ hwf.mem_fits _⟩
    · cases l with | none => simp at hL | some c => exact ihL c rfl p hL
    · cases r' with | none => simp at hR | some c => exact ihR c rfl p hR

private theorem shInv_fits_entry {w ic₀ nc₀ maxItems maxNodes : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s) :
    ∀ p ∈ forestEntries roots, Fits w p.1.val ∧ Fits w p.2 := by
  intro p hp
  rcases List.mem_flatMap.mp hp with ⟨t, ht, hpt⟩
  exact treeMemRep_fits hinv.wf (hinv.trees_mem t ht) p hpt

/-- Batch entry `(val, origKey, ckey)` of a forest entry `(item, ckey)`. -/
private def SHBatchEntry.ofPair (p : SHItem × ℕ) : SHBatchEntry :=
  ⟨p.1.val, p.1.origKey, p.2⟩

private def rootsToEntries (roots : List SHTree) : List SHBatchEntry :=
  (forestEntries roots).map SHBatchEntry.ofPair

private theorem rootsToEntries_map_pair (roots : List SHTree) :
    (rootsToEntries roots).map (fun e => (e.val, e.origKey)) =
      (forestItems roots).map (fun it => (it.val, it.origKey)) := by
  simp only [rootsToEntries, forestItems, List.map_map]
  rfl

private theorem forestItems_nodup {w ic₀ nc₀ maxItems maxNodes : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s) :
    (forestItems roots).Nodup := by
  refine List.Nodup.of_map SHItem.id ?_
  have hmap : (forestItems roots).map SHItem.id = forestItemIds roots := by
    simp only [forestItems, forestEntries, forestItemIds, List.map_flatMap]
    rfl
  rw [hmap]
  exact hinv.itemIds_nodup

private theorem rootsToEntries_origKey_le {w ic₀ nc₀ maxItems maxNodes : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s) :
    ∀ e ∈ rootsToEntries roots, e.origKey ≤ e.ckey := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  exact hinv.origKey_le_ckey p hp

private theorem rootsToEntries_corrupted_le {w nc₀ maxItems maxNodes : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w 0 nc₀ maxItems maxNodes h roots created s) :
    2 ^ h.rankThreshold *
      ((rootsToEntries roots).filter (fun e => decide (e.origKey < e.ckey))).length ≤
      12 * h.itemCount := by
  have hcb := shInv_corrupted_le hinv
  rw [Nat.sub_zero] at hcb
  rw [rootsToEntries, List.filter_map, List.length_map]
  exact hcb

/-- Entry coupling across a soft-heap operation: if the items of `B` permute those of `A`, the
items of some `C ⊇ A` are distinct, and every entry of `B` dominates the key of its item in `C`,
then a permutation of the batch entries of `B` is coupled entrywise to those of `A`, with equal
payloads and non-decreasing keys. -/
private theorem exists_forall₂_entries {A B C : List (SHItem × ℕ)}
    (hperm : (B.map Prod.fst).Perm (A.map Prod.fst)) (hsub : A ⊆ C)
    (hnd : (C.map Prod.fst).Nodup) (hle : ∀ p ∈ B, ∃ c₀, (p.1, c₀) ∈ C ∧ c₀ ≤ p.2) :
    ∃ B' : List SHBatchEntry, (B.map SHBatchEntry.ofPair).Perm B' ∧
      List.Forall₂ (fun a b => a.val = b.val ∧ a.origKey = b.origKey ∧ a.ckey ≤ b.ckey)
        (A.map SHBatchEntry.ofPair) B' := by
  obtain ⟨B₁, hperm', hmap⟩ := hperm.symm.exists_perm_map_eq
  refine ⟨B₁.map SHBatchEntry.ofPair, hperm'.symm.map _, List.forall₂_map_left_iff.mpr
    (List.forall₂_map_right_iff.mpr (List.forall₂_of_length_eq_of_get ?_ fun i hi₀ hi₁ => ?_))⟩
  · simpa only [List.length_map] using (congrArg List.length hmap).symm
  have hk : (A.get ⟨i, hi₀⟩).1 = (B₁.get ⟨i, hi₁⟩).1 := by
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hi₀, List.getElem?_eq_getElem hi₁,
      Option.map_some, Option.some.injEq, List.get_eq_getElem] using
      (congrArg (fun l => l[i]?) hmap).symm
  obtain ⟨c, hc, hcb⟩ := hle _ (hperm'.subset (List.get_mem B₁ ⟨i, hi₁⟩))
  have hpair : ((B₁.get ⟨i, hi₁⟩).1, c) = A.get ⟨i, hi₀⟩ :=
    List.inj_on_of_nodup_map hnd hc (hsub (List.get_mem A ⟨i, hi₀⟩)) hk.symm
  exact ⟨congrArg SHItem.val hk, congrArg SHItem.origKey hk,
    show (A.get ⟨i, hi₀⟩).2 ≤ (B₁.get ⟨i, hi₁⟩).2 from (congrArg Prod.snd hpair) ▸ hcb⟩

private theorem shBatchStepRel_mono_extracts {I : SHBatchInput}
    {extracts₀ extracts₁ : List SHBatchExtract} {m' j extCount : ℕ}
    {st st' : List SHBatchEntry}
    (hj_lt : j < I.ops.length) (hm_lt : m' < j)
    (hext_cnt : (I.ops.take j).countP SHOp.isExtract = extCount)
    (hext_sub : ∀ k < extCount, extracts₁[k]? = extracts₀[k]?)
    (hrel : SHBatchStepRel I extracts₀ m' st st') :
    SHBatchStepRel I extracts₁ m' st st' := by
  dsimp only [SHBatchStepRel] at hrel ⊢
  cases hop : I.ops[m']? with
  | none => rwa [hop] at hrel
  | some op =>
    rw [hop] at hrel
    cases op with
    | insert v k => exact hrel
    | extractMin =>
      rcases hrel with ⟨ex, hex_m, h1, h2⟩
      have hcnt_lt : (I.ops.take m').countP SHOp.isExtract < extCount := by
        have hm_lt_len : m' < I.ops.length := by omega
        have hpre : I.ops.take (m' + 1) <+: I.ops.take j := by
          rw [show m' + 1 = min (m' + 1) j by omega, ← List.take_take]
          exact List.take_prefix _ _
        rcases (List.take_append_getElem hm_lt_len).symm ▸ hpre with ⟨tail, htail⟩
        have hget : I.ops[m'] = SHOp.extractMin :=
          Option.some.inj ((List.getElem?_eq_getElem hm_lt_len).symm.trans hop)
        rw [← hext_cnt, ← htail, hget]
        simp only [List.countP_append, List.countP_singleton, SHOp.isExtract, ↓reduceIte]
        omega
      exact ⟨ex, (hext_sub _ hcnt_lt).trans hex_m, h1, h2⟩

private theorem SHBatchExtract.readFrom_congr {m₁ m₂ : ℕ → ℕ} {base j : ℕ}
    (h : ∀ a, base + 3 * j ≤ a → a < base + 3 * j + 3 → m₁ a = m₂ a) :
    SHBatchExtract.readFrom m₁ base j = SHBatchExtract.readFrom m₂ base j := by
  simp only [SHBatchExtract.readFrom]
  congr 1 <;> exact h _ (by omega) (by omega)

/-! ### Loop Invariant of the Batch Driver -/

/-- Constant address-layout bounds of the batch driver: the item and node pools sit above the
encoded input and below `extBase`. -/
private structure SHBatchLayout (I : SHBatchInput) (ib nb extBase : ℕ) : Prop where
  item_ge : I.encode.length + 1 ≤ ib
  node_ge : I.encode.length + 1 ≤ nb
  item_ext : ib + 3 * (I.ops.length + 1) ≤ extBase
  node_ext : nb + 12 * (2 * I.ops.length + 1) ≤ extBase

/-- Cells below the input frontier or at or above the extraction records lie outside the pools. -/
private theorem SHBatchLayout.not_inPool {I : SHBatchInput} {ib nb extBase : ℕ}
    (hL : SHBatchLayout I ib nb extBase) {h : SHHandle}
    (hib : h.itemBase = ib) (hnb : h.nodeBase = nb) {a : ℕ}
    (ha : a < I.encode.length + 1 ∨ extBase ≤ a) :
    ¬ InSHPool 0 0 I.ops.length (2 * I.ops.length) h a := by
  rcases hL with ⟨_, _, _, _⟩
  rw [InSHPool, hib, hnb]
  omega

/-- Ghost state of the batch loop: the soft-heap forest and its rank birth counts, the extraction
records and extracted entries so far, and the heap state after each operation so far. -/
private structure SHBatchGhost where
  roots : List SHTree
  created : ℕ → ℕ
  extracts : List SHBatchExtract
  entries : List SHBatchEntry
  states : List (List SHBatchEntry)

/-- Invariant of the batch loop after `k` operations, with item pool `ib`, node pool `nb` and
extraction records at `extBase`: memory below the input frontier still holds the input, the soft
heap meets `SHInv`, the records written so far read back as `g.extracts`, and `g` is a prefix of
the trace of `SHBatchTrace`. -/
private structure SHBatchIterInv (w : ℕ) (I : SHBatchInput) (ib nb extBase k : ℕ)
    (g : SHBatchGhost) (st : SHBatchState) (s : Memory.State) : Prop where
  opIdx_eq : st.opIdx = k
  ib_eq : st.handle.itemBase = ib
  nb_eq : st.handle.nodeBase = nb
  rt_eq : st.handle.rankThreshold = I.rankThreshold
  fr_eq : s.frontier = extBase + 3 * I.ops.length + I.ops.length
  s_mem : ∀ a < I.encode.length + 1, s.mem a = (Memory.State.init I.encode).mem a
  ext_cnt : st.extCount = (I.ops.take k).countP SHOp.isExtract
  ic_cnt : st.handle.itemCount = (I.ops.take k).countP SHOp.isInsert
  inv : SHInv w 0 0 I.ops.length (2 * I.ops.length) st.handle g.roots g.created s
  exts_eq : (List.range st.extCount).map (SHBatchExtract.readFrom s.mem extBase) = g.extracts
  exts_found :
    (g.extracts.filter (fun ex => decide (ex.found = 1))).map (fun ex => (ex.val, ex.key)) =
      g.entries.map (fun e => (e.val, e.ckey))
  exts_orig : ∀ e ∈ g.entries, e.origKey ≤ e.ckey
  perm :
    ((g.entries ++ rootsToEntries g.roots).map (fun e => (e.val, e.origKey))).Perm
      (SHBatchInput.insertedItems ⟨I.rankThreshold, I.ops.take k⟩)
  states_len : g.states.length = k + 1
  states_head : g.states.head? = some []
  states_last : g.states[k]? = some (rootsToEntries g.roots)
  states_orig : ∀ m ≤ k, ∀ st : List SHBatchEntry,
    g.states[m]? = some st → ∀ e ∈ st, e.origKey ≤ e.ckey
  states_cor : ∀ m ≤ k, ∀ st : List SHBatchEntry,
    g.states[m]? = some st →
    2 ^ I.rankThreshold * (st.filter (fun e => decide (e.origKey < e.ckey))).length ≤
      12 * (I.ops.take m).countP SHOp.isInsert
  step : ∀ m < k,
    ∃ st st' : List SHBatchEntry,
      g.states[m]? = some st ∧ g.states[m + 1]? = some st' ∧
      SHBatchStepRel I g.extracts m st st'

/-- One batch operation re-establishes the loop invariant. From the invariant after `k`
operations, the new loop state and memory, the step's frame, the new soft-heap invariant and the
new trace facts, it gives the invariant after `k + 1` operations. -/
private theorem SHBatchIterInv.next {w : ℕ} {I : SHBatchInput} {ib nb extBase k : ℕ}
    {g : SHBatchGhost} {st st' : SHBatchState} {s s' : Memory.State}
    (hL : SHBatchLayout I ib nb extBase)
    (hI : SHBatchIterInv w I ib nb extBase k g st s) (hk : k < I.ops.length)
    (hop : st'.opIdx = k + 1)
    (hib : st'.handle.itemBase = st.handle.itemBase)
    (hnb : st'.handle.nodeBase = st.handle.nodeBase)
    (hrt : st'.handle.rankThreshold = st.handle.rankThreshold)
    (hic : st'.handle.itemCount = st.handle.itemCount + if I.ops[k].isInsert then 1 else 0)
    (new : List SHBatchExtract)
    (hext : st'.extCount = st.extCount + new.length)
    (hnew_len : new.length = if I.ops[k].isExtract then 1 else 0)
    (added : List (ℕ × ℕ))
    (hadded : SHBatchInput.insertedItems ⟨I.rankThreshold, [I.ops[k]]⟩ = added)
    (hfr : s'.frontier = s.frontier)
    (hmod : Memory.Modifies ({a | InSHPool 0 0 I.ops.length (2 * I.ops.length) st.handle a} ∪
      Set.Ico (extBase + 3 * st.extCount) (extBase + 3 * st.extCount + 3)) s s')
    (hnew : (List.range new.length).map
      (fun j => SHBatchExtract.readFrom s'.mem extBase (st.extCount + j)) = new)
    (g' : SHBatchGhost)
    (hexts : g'.extracts = g.extracts ++ new)
    (hstates : g'.states = g.states ++ [rootsToEntries g'.roots])
    (hinv : SHInv w 0 0 I.ops.length (2 * I.ops.length) st'.handle g'.roots g'.created s')
    (hfound :
      (g'.extracts.filter (fun ex => decide (ex.found = 1))).map (fun ex => (ex.val, ex.key)) =
        g'.entries.map (fun e => (e.val, e.ckey)))
    (horig : ∀ e ∈ g'.entries, e.origKey ≤ e.ckey)
    (hperm : ((g'.entries ++ rootsToEntries g'.roots).map (fun e => (e.val, e.origKey))).Perm
      ((g.entries ++ rootsToEntries g.roots).map (fun e => (e.val, e.origKey)) ++ added))
    (hrel : SHBatchStepRel I g'.extracts k (rootsToEntries g.roots) (rootsToEntries g'.roots)) :
    SHBatchIterInv w I ib nb extBase (k + 1) g' st' s' := by
  have htake : I.ops.take (k + 1) = I.ops.take k ++ [I.ops[k]] :=
    (List.take_append_getElem hk).symm
  have hcnt (p : SHOp → Bool) : (I.ops.take (k + 1)).countP p =
      (I.ops.take k).countP p + if p I.ops[k] then 1 else 0 := by
    rw [htake, List.countP_append, List.countP_singleton]
  have hext_le : st.extCount ≤ k :=
    hI.ext_cnt ▸ List.countP_le_length.trans (List.length_take_le _ _)
  have hlen : g.extracts.length = st.extCount := by
    rw [← hI.exts_eq, List.length_map, List.length_range]
  have hslen := hI.states_len
  have hold : ∀ a, a < I.encode.length + 1 ∨ (extBase ≤ a ∧ a < extBase + 3 * st.extCount) →
      s'.mem a = s.mem a := fun a ha => by
    have ⟨_, _, _⟩ : _ ∧ _ ∧ _ := ⟨hI.fr_eq, hL.item_ge, hL.item_ext⟩
    refine hmod.mem_eq_of_not_mem (by omega) ?_
    rintro (hp | ⟨h1, h2⟩)
    · exact hL.not_inPool hI.ib_eq hI.nb_eq (by omega) hp
    · omega
  have hstate : ∀ m ≤ k + 1, ∀ x, g'.states[m]? = some x →
      (m ≤ k ∧ g.states[m]? = some x) ∨ (m = k + 1 ∧ x = rootsToEntries g'.roots) :=
    fun m hm x hx => by
      rw [hstates] at hx
      rcases Nat.lt_or_ge m (k + 1) with hm' | hm'
      · exact .inl ⟨by omega, (List.getElem?_append_left (by omega)).symm.trans hx⟩
      · obtain rfl : m = k + 1 := by omega
        exact .inr ⟨rfl, Eq.symm (by simpa [hI.states_len] using hx)⟩
  refine ⟨hop, hib.trans hI.ib_eq, hnb.trans hI.nb_eq, hrt.trans hI.rt_eq, hfr.trans hI.fr_eq,
    fun a ha => (hold a (.inl ha)).trans (hI.s_mem a ha),
    by rw [hext, hnew_len, hcnt, hI.ext_cnt], by rw [hic, hcnt, hI.ic_cnt], hinv, ?_, hfound,
    horig, ?_, by rw [hstates, List.length_append, hI.states_len, List.length_singleton],
    by simp [hstates, hI.states_head], by simp [hstates, hI.states_len],
    fun m hm x hx => (hstate m hm x hx).elim (fun ⟨hm', hx'⟩ => hI.states_orig m hm' x hx')
      fun ⟨_, hx'⟩ => hx' ▸ rootsToEntries_origKey_le hinv,
    fun m hm x hx => (hstate m hm x hx).elim (fun ⟨hm', hx'⟩ => hI.states_cor m hm' x hx')
      fun ⟨hm', hx'⟩ => by
        rw [hm', hx', hcnt, ← hI.ic_cnt, ← hic, ← hI.rt_eq, ← hrt]
        exact rootsToEntries_corrupted_le hinv,
    fun m hm => ?_⟩
  · rw [hexts, hext, List.range_add, List.map_append, ← hI.exts_eq, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun j hj => ?_) hnew
    rw [List.mem_range] at hj
    exact SHBatchExtract.readFrom_congr fun a h1 h2 => hold a (.inr ⟨by omega, by omega⟩)
  · rw [htake]
    exact hperm.trans ((hI.perm.append_right added).trans
      (.of_eq (hadded ▸ (List.filterMap_append ..).symm)))
  · have hsub : ∀ j < st.extCount, g'.extracts[j]? = g.extracts[j]? := fun j hj => by
      rw [hexts, List.getElem?_append_left (by omega)]
    rw [hstates]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | rfl
    · obtain ⟨x, x', hx, hx', hrel'⟩ := hI.step m hm'
      exact ⟨x, x', (List.getElem?_append_left (by omega)).trans hx,
        (List.getElem?_append_left (by omega)).trans hx',
        shBatchStepRel_mono_extracts hk hm' hI.ext_cnt.symm hsub hrel'⟩
    · exact ⟨rootsToEntries g.roots, rootsToEntries g'.roots,
        (List.getElem?_append_left (by omega)).trans hI.states_last,
        by simp [hI.states_len], hrel⟩

/-- Operation `k` of `I` occupies cells `3 + 3 * k + c` for `c < 3` below the input frontier, and
the loop invariant bounds the word sizes the step needs. -/
private theorem shBatch_op_setup {w : ℕ} (I : SHBatchInput) (hw : Fits w I.wordBound)
    {ib nb extBase k : ℕ} {g : SHBatchGhost} {st : SHBatchState} {s : Memory.State}
    (hL : SHBatchLayout I ib nb extBase)
    (hI : SHBatchIterInv w I ib nb extBase k g st s) (hk : k < I.ops.length) :
    3 + 3 * st.opIdx + 2 < s.frontier ∧ Fits w (3 + 3 * st.opIdx + 2) ∧
    Fits w (st.opIdx + 1) ∧ Fits w (st.extCount + 1) ∧
    extBase + 3 * st.extCount + 3 ≤ s.frontier ∧ Fits w (extBase + 3 * st.extCount + 2) ∧
    shFuelBound st.handle.rankThreshold I.ops.length ≤
      shFuelBound I.rankThreshold I.ops.length ∧
    Fits w (shFuelBound I.rankThreshold I.ops.length) ∧
    ∀ c < 3, s.mem (3 + 3 * st.opIdx + c) = (I.ops[k].encode).getD c 0 := by
  have ⟨hlen, hext_le, _, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨I.encode_length, hI.ext_cnt ▸ List.countP_le_length.trans (List.length_take_le _ _),
      hI.fr_eq, hL.item_ge, hL.item_ext, hI.opIdx_eq⟩
  dsimp only [SHBatchInput.wordBound] at hw
  exact ⟨by omega, by fits, by fits, by fits, by omega, hI.inv.wf.fits_of_lt_frontier (by omega),
    hI.rt_eq ▸ le_rfl, hI.rt_eq ▸ hI.inv.fits_fuel,
    fun c hc => (hI.s_mem _ (by omega)).trans (hI.opIdx_eq ▸ I.mem_init_op k c hk hc)⟩

/-- An insert operation: the step runs `shInsert` on the operation's words and re-establishes the
loop invariant, at amortized cost `240 * r + 523`. -/
private theorem shBatch_insert_step {w v key : ℕ} (I : SHBatchInput) (hw : Fits w I.wordBound)
    {ib nb extBase k : ℕ} {g : SHBatchGhost} {st : SHBatchState} {s : Memory.State}
    (hL : SHBatchLayout I ib nb extBase)
    (hI : SHBatchIterInv w I ib nb extBase k g st s) (hk : k < I.ops.length)
    (hop : I.ops[k] = .insert v key) :
    let env : SHBatchEnv := ⟨shFuelBound I.rankThreshold I.ops.length, extBase⟩
    SHBatchStepSafe w (env, st) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (shBatchStep (env, st))) ∧
    ∃ g', SHBatchIterInv w I ib nb extBase (k + 1) g'
        ((Memory.spec 0).clientResult s (shBatchStep (env, st)))
        ((Memory.spec 0).clientState s (shBatchStep (env, st))) ∧
      (memoryCost (shBatchStep (env, st)) s : ℚ) + totalPhi I.rankThreshold g'.roots ≤
        totalPhi I.rankThreshold g.roots + (240 * (I.rankThreshold : ℚ) + 523) := by
  intro env
  obtain ⟨haddr_lt, haddr_fit, hidx_fit, -, -, -, hfuel_ge, hfuel_fit, hmem_op⟩ :=
    shBatch_op_setup I hw hL hI hk
  have htag : s.mem (3 + 3 * st.opIdx) = 0 := by simpa [hop] using hmem_op 0 (by decide)
  have hval : s.mem (3 + 3 * st.opIdx + 1) = v := by simpa [hop] using hmem_op 1 (by decide)
  have hkey : s.mem (3 + 3 * st.opIdx + 2) = key := by simpa [hop] using hmem_op 2 (by decide)
  obtain ⟨hv_le, hk_le⟩ := SHBatchInput.le_maxWord_of_mem (hop ▸ List.getElem_mem hk)
  dsimp only [SHBatchInput.wordBound] at hw
  obtain ⟨hv_ins, hsafe_ins, hib, hnb, hic, _, hrt, hfr, hmem_ins, roots₁, created₁, hinv₁,
      hperm₁, hentries₁, hcost_ins⟩ :=
    shInsert_spec (val := v) (origKey := key) hI.inv
      (hI.ic_cnt ▸ List.countP_le_length.trans_lt ((List.length_take_le _ _).trans_lt hk))
      (by fits) (by fits) hfuel_ge hfuel_fit
  let d := (st.handle, v, key, shFuelBound I.rankThreshold I.ops.length)
  let h₁ := (Memory.spec 0).clientResult s (shInsert d)
  obtain ⟨hv, hc, hmod, hr, hs'⟩ := framedTriple_iff_realization.mp (show
      Memory.FramedTriple w s (shBatchStep (env, st)) (memoryCost (shInsert d) s + 1 + 1 + 1)
        {a | InSHPool 0 0 I.ops.length (2 * I.ops.length) st.handle a}
        fun r t => r = ⟨st.opIdx + 1, st.extCount, h₁⟩ ∧ t = (Memory.spec 0).clientState s
          (shInsert d) by
    have := FramedTriple.of_realization
      (S := {a | InSHPool 0 0 I.ops.length (2 * I.ops.length) st.handle a}) hv_ins hfr hmem_ins
    dsimp only [shBatchStep, env]
    framed_triple [htag, hval, hkey])
  refine ⟨⟨haddr_fit, hidx_fit, fun _ => hval ▸ hkey ▸ hsafe_ins,
    fun hne => absurd htag hne⟩, hv, ?_⟩
  rw [hs'] at hmod
  rw [hr, hs']
  obtain ⟨B', hB', hF⟩ := exists_forall₂_entries (A := (⟨st.handle.itemCount + 1, v, key⟩, 0) ::
    forestEntries g.roots) (C := (⟨st.handle.itemCount + 1, v, key⟩, 0) :: forestEntries g.roots)
    (B := forestEntries roots₁) hperm₁ (List.Subset.refl _)
    (hperm₁.nodup_iff.mp (forestItems_nodup hinv₁)) fun p hp =>
      (hentries₁ p hp).elim (fun h => ⟨0, h.1 ▸ List.mem_cons_self, Nat.zero_le _⟩)
        fun ⟨c, hc, hle⟩ => ⟨c, List.mem_cons_of_mem _ hc, hle⟩
  obtain ⟨b, B'', hb, hF', rfl⟩ := List.forall₂_cons_left_iff.mp hF
  refine ⟨⟨roots₁, created₁, g.extracts, g.entries, g.states ++ [rootsToEntries roots₁]⟩,
    hI.next hL hk (st' := ⟨st.opIdx + 1, st.extCount, h₁⟩) (by rw [hI.opIdx_eq]) hib hnb hrt
      (by simpa [h₁, d, hop, SHOp.isInsert] using hic) [] rfl (by simp [hop, SHOp.isExtract])
      [(v, key)] (by simp [hop, SHBatchInput.insertedItems]) hfr (hmod.mono Set.subset_union_left)
      rfl _ (List.append_nil _).symm rfl hinv₁ hI.exts_found hI.exts_orig ?_ ?_, ?_⟩
  · simpa only [List.map_append, rootsToEntries_map_pair, List.append_assoc] using
      ((hperm₁.map fun it => (it.val, it.origKey)).trans
        (List.perm_append_singleton _ _).symm).append_left
        (g.entries.map fun e => (e.val, e.origKey))
  · dsimp only [SHBatchStepRel]
    rw [List.getElem?_eq_getElem hk, hop]
    exact ⟨b, B'', hb.1.symm, hb.2.1.symm, hB', hF', rootsToEntries_origKey_le hinv₁⟩
  · rw [hI.rt_eq] at hcost_ins
    cast_linarith

/-- An extract-min operation: the step runs `shExtractMin`, writes the 3-word record, and
re-establishes the loop invariant, at amortized cost `254`. -/
private theorem shBatch_extract_step {w : ℕ} (I : SHBatchInput) (hw : Fits w I.wordBound)
    {ib nb extBase k : ℕ} {g : SHBatchGhost} {st : SHBatchState} {s : Memory.State}
    (hL : SHBatchLayout I ib nb extBase)
    (hI : SHBatchIterInv w I ib nb extBase k g st s) (hk : k < I.ops.length)
    (hop : I.ops[k] = .extractMin) :
    let env : SHBatchEnv := ⟨shFuelBound I.rankThreshold I.ops.length, extBase⟩
    SHBatchStepSafe w (env, st) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (shBatchStep (env, st))) ∧
    ∃ g', SHBatchIterInv w I ib nb extBase (k + 1) g'
        ((Memory.spec 0).clientResult s (shBatchStep (env, st)))
        ((Memory.spec 0).clientState s (shBatchStep (env, st))) ∧
      (memoryCost (shBatchStep (env, st)) s : ℚ) + totalPhi I.rankThreshold g'.roots ≤
        totalPhi I.rankThreshold g.roots + 254 := by
  intro env
  obtain ⟨haddr_lt, haddr_fit, hidx_fit, hcnt_fit, hslot, hslot_fit, hfuel_ge, hfuel_fit,
    hmem_op⟩ := shBatch_op_setup I hw hL hI hk
  have htag : s.mem (3 + 3 * st.opIdx) ≠ 0 :=
    (by simpa [hop, SHOp.encode] using hmem_op 0 (by decide) :
      s.mem (3 + 3 * st.opIdx) = 1) ▸ Nat.one_ne_zero
  obtain ⟨hv_ext, hsafe_ext, hib, hnb, hic, -, hrt, hfr, hmem_ext, hemp_ext, hne_ext⟩ :=
    shExtractMin_spec hI.inv hfuel_ge hfuel_fit
  let d := (st.handle, shFuelBound I.rankThreshold I.ops.length)
  let res := (Memory.spec 0).clientResult s (shExtractMin d)
  let s_mid := (Memory.spec 0).clientState s (shExtractMin d)
  let a₀ := extBase + 3 * st.extCount
  obtain ⟨hf_fit, hv_fit, hk_fit⟩ : Fits w res.found ∧ Fits w res.val ∧ Fits w res.key := by
    by_cases hemp : g.roots = []
    · obtain ⟨hf0, hv0, hk0, _⟩ := hemp_ext hemp
      exact ⟨hf0.symm ▸ fits_zero w, hv0.symm ▸ fits_zero w, hk0.symm ▸ fits_zero w⟩
    · obtain ⟨hf1, it₀, -, hit_in, hval_it, _⟩ := hne_ext hemp
      have hfits := shInv_fits_entry hI.inv (it₀, res.key) hit_in
      exact ⟨hf1.symm ▸ hI.inv.fits16.of_le (by decide), hval_it ▸ hfits.1, hfits.2⟩
  let s₁ : Memory.State :=
    ⟨Function.update (Function.update (Function.update s_mid.mem a₀ res.found)
      (a₀ + 1) res.val) (a₀ + 2) res.key, s_mid.frontier⟩
  obtain ⟨hv, hc, hmod, ⟨hr, hs'⟩, hwf₁⟩ := framedTriple_iff_realization.mp ((show
      Memory.FramedTriple w s (shBatchStep (env, st))
        (memoryCost (shExtractMin d) s + (0 + 1 + 1 + 1) + 1)
        ({a | InSHPool 0 0 I.ops.length (2 * I.ops.length) st.handle a} ∪ Set.Ico a₀ (a₀ + 3))
        fun r t => r = ⟨st.opIdx + 1, st.extCount + 1, res.handle⟩ ∧ t = s₁ by
    have := FramedTriple.of_realization
      (S := {a | InSHPool 0 0 I.ops.length (2 * I.ops.length) st.handle a}) hv_ext hfr hmem_ext
    dsimp only [shBatchStep, env]
    framed_triple [htag]
    exact Set.subset_union_left).wellFormed hI.inv.wf)
  refine ⟨⟨haddr_fit, hidx_fit, fun h => absurd h htag, fun _ => ⟨hsafe_ext, hslot_fit,
    hcnt_fit⟩⟩, hv, ?_⟩
  rw [hs'] at hmod hwf₁
  rw [hr, hs']
  have hagree : ∀ a, InSHPool 0 0 I.ops.length (2 * I.ops.length) res.handle a →
      s₁.mem a = s_mid.mem a := fun a ha => by
    have : a < extBase := Nat.lt_of_not_le fun hge =>
      hL.not_inPool (hib.trans hI.ib_eq) (hnb.trans hI.nb_eq) (.inr hge) ha
    simp (disch := omega) only [s₁, Function.update_of_ne]
  let ex_cur : SHBatchExtract := ⟨res.found, res.val, res.key⟩
  have hnext := hI.next hL hk (st' := ⟨st.opIdx + 1, st.extCount + 1, res.handle⟩) (s' := s₁)
    (by rw [hI.opIdx_eq]) hib hnb hrt (by simpa [res, d, hop, SHOp.isInsert] using hic)
    [ex_cur] rfl
    (by simp [hop, SHOp.isExtract]) [] (by simp [hop, SHBatchInput.insertedItems]) hfr hmod
    (by simp [ex_cur, s₁, a₀, SHBatchExtract.readFrom])
  have hex_idx :
      (g.extracts ++ [ex_cur])[(I.ops.take k).countP SHOp.isExtract]? = some ex_cur := by
    rw [← hI.ext_cnt, ← hI.exts_eq, List.getElem?_append_right (by simp), List.length_map,
      List.length_range, Nat.sub_self]
    rfl
  by_cases hemp : g.roots = []
  · obtain ⟨hf0, hv0, hk0, hh_eq, hs_mid_eq, hm0⟩ := hemp_ext hemp
    refine ⟨⟨g.roots, g.created, g.extracts ++ [ex_cur], g.entries,
        g.states ++ [rootsToEntries g.roots]⟩,
      hnext _ rfl rfl (((show res.handle = st.handle from hh_eq) ▸
            (show s_mid = s from hs_mid_eq) ▸ hI.inv).congr_outside hwf₁ rfl hagree)
        (by simp [ex_cur, show res.found = 0 from hf0, hI.exts_found]) hI.exts_orig
        (by rw [List.append_nil]) ?_, by
          rw [hemp]
          cast_linarith only [hc, hm0]⟩
    dsimp only [SHBatchStepRel]
    rw [List.getElem?_eq_getElem hk, hop]
    exact ⟨ex_cur, hex_idx, fun _ => ⟨by simp [ex_cur, show res.found = 0 from hf0,
      show res.val = 0 from hv0, show res.key = 0 from hk0], by simp [hemp, rootsToEntries]⟩,
      fun hne => absurd (by simp [hemp, rootsToEntries]) hne⟩
  · obtain ⟨hf1, it₀, roots₁, hit_in, hval_it, horig_it, hmin_it, hinv_mid,
        hperm_it, hentries_ext, hcost_ext⟩ := hne_ext hemp
    let e_pop : SHBatchEntry := ⟨it₀.val, it₀.origKey, res.key⟩
    refine ⟨⟨roots₁, g.created, g.extracts ++ [ex_cur], g.entries ++ [e_pop],
        g.states ++ [rootsToEntries roots₁]⟩,
      hnext _ rfl rfl (hinv_mid.congr_outside hwf₁ rfl hagree)
        (by simp [ex_cur, e_pop, show res.found = 1 from hf1, show it₀.val = res.val from hval_it,
          hI.exts_found])
        (by simpa [or_imp, forall_and, e_pop] using ⟨hI.exts_orig, horig_it⟩)
        (by simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
            List.singleton_append, List.append_nil, rootsToEntries_map_pair] using
            (hperm_it.map fun it => (it.val, it.origKey)).append_left
              (g.entries.map fun e => (e.val, e.origKey))) ?_, ?_⟩
    · dsimp only [SHBatchStepRel]
      rw [List.getElem?_eq_getElem hk, hop]
      refine ⟨ex_cur, hex_idx, fun hemp' => absurd ?_ hemp, fun _ => ?_⟩
      · exact absurd ((List.map_eq_nil_iff.mp hemp') ▸ hit_in) List.not_mem_nil
      obtain ⟨pre₀, suf₀, hfe₀⟩ := List.append_of_mem hit_in
      have hfe₀_perm : (forestEntries g.roots).Perm ((it₀, res.key) :: (pre₀ ++ suf₀)) :=
        hfe₀ ▸ List.perm_middle
      obtain ⟨B', hB', hF⟩ := exists_forall₂_entries
        ((hperm_it.trans (hfe₀_perm.map Prod.fst)).cons_inv)
        (fun _ hp => hfe₀_perm.symm.subset (List.mem_cons_of_mem _ hp)) (forestItems_nodup hI.inv)
        hentries_ext
      exact ⟨e_pop, (pre₀ ++ suf₀).map SHBatchEntry.ofPair, B',
        hfe₀_perm.map SHBatchEntry.ofPair,
        by simp [ex_cur, e_pop, show res.found = 1 from hf1, show it₀.val = res.val from hval_it],
        horig_it, fun p hp => match List.mem_map.mp hp with | ⟨q, hq, hEq⟩ => hEq ▸ hmin_it q hq,
        hB', hF⟩
    · rw [hI.rt_eq] at hcost_ext
      cast_linarith only [hc, hcost_ext]

/-- Potential of the batch loop after `k` operations: the soft-heap potential plus the amortized
credit of the remaining operations. -/
private def shBatchPot (I : SHBatchInput) (k : ℕ) (g : SHBatchGhost) : ℚ :=
  totalPhi I.rankThreshold g.roots +
    ((240 * (I.rankThreshold : ℚ) + 523) * ((I.ops.drop k).countP SHOp.isInsert : ℕ) +
      254 * ((I.ops.drop k).countP SHOp.isExtract : ℕ))

/-- One step of the batch loop in the form `iterate_rat_witness_spec` takes. -/
private theorem shBatch_step {w : ℕ} (I : SHBatchInput) (hw : Fits w I.wordBound)
    {ib nb extBase k : ℕ} {g : SHBatchGhost} {st : SHBatchState} {s : Memory.State}
    (hL : SHBatchLayout I ib nb extBase)
    (hI : SHBatchIterInv w I ib nb extBase k g st s) (hk : k < I.ops.length) :
    let env : SHBatchEnv := ⟨shFuelBound I.rankThreshold I.ops.length, extBase⟩
    SHBatchStepSafe w (env, st) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (shBatchStep (env, st))) ∧
    let st' := (Memory.spec 0).clientResult s (shBatchStep (env, st))
    let s' := (Memory.spec 0).clientState s (shBatchStep (env, st))
    ∃ g', SHBatchIterInv w I ib nb extBase (k + 1) g' st' s' ∧
      (memoryCost (shBatchStep (env, st)) s : ℚ) + shBatchPot I (k + 1) g' ≤
        shBatchPot I k g + 0 ∧
      Memory.Modifies Set.univ s s' := by
  intro env
  have hmod : Memory.Modifies Set.univ s ((Memory.spec 0).clientState s (shBatchStep (env, st))) :=
    ⟨frontier_le_clientState s _, fun _ _ h => (h trivial).elim⟩
  simp only [shBatchPot, List.drop_eq_getElem_cons hk, List.countP_cons]
  cases hop : I.ops[k] with
  | insert v key =>
    obtain ⟨hsafe, hv, g', hI', hcost⟩ := shBatch_insert_step I hw hL hI hk hop
    refine ⟨hsafe, hv, g', hI', ?_, hmod⟩
    simp only [SHOp.isInsert, SHOp.isExtract, ↓reduceIte, Bool.false_eq_true]
    cast_linarith
  | extractMin =>
    obtain ⟨hsafe, hv, g', hI', hcost⟩ := shBatch_extract_step I hw hL hI hk hop
    refine ⟨hsafe, hv, g', hI', ?_, hmod⟩
    simp only [SHOp.isInsert, SHOp.isExtract, ↓reduceIte, Bool.false_eq_true]
    cast_linarith

public section

/-- Full end-to-end specification of `shBatchProg` on `Memory.State.init I.encode` whenever
`Fits w I.wordBound`: proves `SHBatchProgSafe`, `ValidHistory`, output array bounds, exact trace
existence (`SHBatchTrace I`), per-step corruption bounds and `ckey` monotonicity, and
`O(N * (r + 1) + M + 1)` amortized `memoryCost`. -/
theorem shBatchProg_spec {w : ℕ} (I : SHBatchInput) (hw : Fits w I.wordBound) :
    let d := (I.rankThreshold, I.ops.length)
    let s₀ := Memory.State.init I.encode
    let res := (Memory.spec 0).clientResult s₀ (shBatchProg d)
    let s' := (Memory.spec 0).clientState s₀ (shBatchProg d)
    SHBatchProgSafe w d s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (shBatchProg d)) ∧
    memoryCost (shBatchProg d) s₀ ≤
      4 + (240 * I.rankThreshold + 531) * I.numInserts + 254 * I.numExtracts ∧
    res.extBase + 3 * I.numExtracts ≤ s'.frontier ∧
    res.corBase + res.corCount ≤ s'.frontier ∧
    ∃ trace : SHBatchTrace I,
      (List.range I.numExtracts).map (SHBatchExtract.readFrom s'.mem res.extBase) =
        trace.extracts ∧
      ((List.range res.corCount).map (fun i => s'.mem (res.corBase + i))).Perm
        trace.corrupted ∧
      res.corCount = trace.corrupted.length ∧
      2 ^ I.rankThreshold * res.corCount ≤ 12 * I.numInserts := by
  have hfr₀ : (Memory.State.init I.encode).frontier = I.encode.length + 1 := rfl
  have hlen := I.encode_length
  have hin := I.inputFits_encode hw
  dsimp only [SHBatchInput.wordBound] at hw
  have hwf₀ := Memory.wellFormed_init hin (by fits)
  obtain ⟨hv_alloc, hmc_alloc, hpool1, hpool2, hs₁_fr, hs₁_mem, hwf₁⟩ :=
    allocPool_spec (maxItems := I.ops.length) (maxNodes := 2 * I.ops.length) hwf₀ (by fits)
  set pool := (Memory.spec 0).clientResult (Memory.State.init I.encode)
    (allocPool I.ops.length (2 * I.ops.length))
  set s₁ := (Memory.spec 0).clientState (Memory.State.init I.encode)
    (allocPool I.ops.length (2 * I.ops.length))
  let extBase := s₁.frontier
  let corBase := extBase + 3 * I.ops.length
  let s₃ : Memory.State := ⟨s₁.mem, corBase + I.ops.length⟩
  let initHandle : SHHandle := ⟨pool.1, pool.2, 0, 0, 0, I.rankThreshold⟩
  let env : SHBatchEnv := ⟨shFuelBound I.rankThreshold I.ops.length, extBase⟩
  have hL : SHBatchLayout I pool.1 pool.2 extBase := ⟨by omega, by omega, by omega, by omega⟩
  have hs₂_fit : Fits w (s₁.frontier + 3 * I.ops.length) := by fits
  have hs₃_fit : Fits w (corBase + I.ops.length) := by
    dsimp only [corBase, extBase]
    fits
  have hs₃_fr : s₃.frontier = s₁.frontier + 3 * I.ops.length + I.ops.length := rfl
  have hI₀ : SHBatchIterInv w I pool.1 pool.2 extBase 0 ⟨[], fun _ => 0, [], [], [[]]⟩
      ⟨0, 0, initHandle⟩ s₃ :=
    ⟨rfl, rfl, rfl, rfl, rfl, hs₁_mem, rfl, rfl,
      shInit_inv (by fits) ⟨hs₃_fit, hwf₁.mem_fits⟩ (Nat.zero_le _) (by omega)
        (by omega) (by omega) (.inl (by omega)) (by fits),
      rfl, rfl, fun _ h => (nomatch h),
      by simp [rootsToEntries, forestEntries, SHBatchInput.insertedItems],
      rfl, rfl, rfl,
      (fun m hm _ hx _ he => by
        obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
        cases Option.some.inj hx
        cases he),
      (fun m hm _ hx => by
        obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
        cases Option.some.inj hx
        simp),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨hsafe_it, hv_it, -, g, hI, hcost_it⟩ :=
    iterate_rat_witness_spec shBatchStep SHBatchStepSafe w env 0 I.ops.length
      (SHBatchIterInv w I pool.1 pool.2 extBase) (shBatchPot I) Set.univ
      (fun _ hk _ _ _ hI => shBatch_step I hw hL hI hk) _ _ s₃ hI₀
  set st_end := (Memory.spec 0).clientResult s₃
    (iterate shBatchStep env I.ops.length ⟨0, 0, initHandle⟩)
  set s₄ := (Memory.spec 0).clientState s₃
    (iterate shBatchStep env I.ops.length ⟨0, 0, initHandle⟩)
  have htake : I.ops.take I.ops.length = I.ops := List.take_length
  have hic_end : st_end.handle.itemCount = I.numInserts :=
    hI.ic_cnt.trans (congrArg (List.countP SHOp.isInsert) htake)
  have hext_end : st_end.extCount = I.numExtracts :=
    hI.ext_cnt.trans (congrArg (List.countP SHOp.isExtract) htake)
  have hit_cost : memoryCost (iterate shBatchStep env I.ops.length ⟨0, 0, initHandle⟩) s₃ ≤
      (240 * I.rankThreshold + 523) * I.numInserts + 254 * I.numExtracts := by
    have hnn := totalPhi_nonneg I.rankThreshold g.roots
    simp only [shBatchPot, List.drop_zero, List.drop_length, List.countP_nil, totalPhi_nil,
      Nat.cast_zero, mul_zero, add_zero, zero_add, zero_mul] at hcost_it
    dsimp only [SHBatchInput.numInserts, SHBatchInput.numExtracts]
    exact_mod_cast (show (memoryCost
        (iterate shBatchStep env I.ops.length ⟨0, 0, initHandle⟩) s₃ : ℚ) ≤
      (240 * I.rankThreshold + 523) * (I.ops.countP SHOp.isInsert : ℕ) +
        254 * (I.ops.countP SHOp.isExtract : ℕ) by linarith)
  have hcor_len_le : ((forestEntries g.roots).filter
      (fun p => decide (p.1.origKey < p.2))).length ≤ I.ops.length :=
    (List.length_filter_le _ _).trans
      (hI.inv.forestEntries_length_le.trans (Nat.sub_le .. |>.trans hI.inv.ic_max))
  obtain ⟨hv_col, hsafe_col, hnewOut, hs₅_fr, hmem_col, hinv₅, hperm_col, hcost_col⟩ :=
    shCollectCorrupted_spec (outBase := corBase) (outCount := 0) (outCap := I.ops.length)
      (fuel := shFuelBound I.rankThreshold I.ops.length) hI.inv
      ((Nat.sub_le ..).trans <| hI.inv.ic_max.trans <|
        (by omega : I.ops.length ≤ 100 * (I.ops.length + 1)).trans (mul_le_shFuelBound ..))
      (by simpa only [Nat.zero_add] using hcor_len_le) hI.fr_eq.ge (by fits)
      fun a h1 _ => hL.not_inPool hI.ib_eq hI.nb_eq (.inr (by omega))
  set corCount := (Memory.spec 0).clientResult s₄
    (shCollectCorrupted (st_end.handle, 0, corBase, 0, shFuelBound I.rankThreshold I.ops.length))
  set s₅ := (Memory.spec 0).clientState s₄
    (shCollectCorrupted (st_end.handle, 0, corBase, 0, shFuelBound I.rankThreshold I.ops.length))
  obtain ⟨hv, hc, -, hr, hs⟩ := framedTriple_iff_realization.mp (show
      Memory.FramedTriple w (Memory.State.init I.encode)
        (shBatchProg (I.rankThreshold, I.ops.length))
        (2 + ((memoryCost (iterate shBatchStep env I.ops.length ⟨0, 0, initHandle⟩) s₃ +
          (8 * (st_end.handle.itemCount - 0) + 0)) + 1 + 1)) Set.univ
        fun r t => r = ⟨extBase, corBase, corCount⟩ ∧ t = s₅ by
    have hft_alloc := FramedTriple.univ_of_realization hv_alloc hmc_alloc.le rfl rfl
    have hft_it := FramedTriple.univ_of_realization hv_it le_rfl rfl rfl
    have hft_col := FramedTriple.univ_of_realization hv_col hcost_col rfl rfl
    dsimp only [shBatchProg]
    framed_triple)
  have hext_s₅ : (List.range I.numExtracts).map (SHBatchExtract.readFrom s₅.mem extBase) =
      g.extracts := by
    rw [← hI.exts_eq, ← hext_end]
    refine List.map_congr_left fun j hj => SHBatchExtract.readFrom_congr fun a h1 h2 =>
      by_contra fun hne => by
        have ⟨_, _⟩ : _ ∧ _ := ⟨(hmem_col a hne).1, I.numInserts_add_numExtracts⟩
        rw [List.mem_range] at hj
        omega
  let corList := ((rootsToEntries g.roots).filter
    (fun e => decide (e.origKey < e.ckey))).map SHBatchEntry.val
  have hcor_list_eq : corList =
      ((forestEntries g.roots).filter (fun p => decide (p.1.origKey < p.2))).map (·.1.val) := by
    simp only [corList, rootsToEntries, List.filter_map, List.map_map, Function.comp_def,
      SHBatchEntry.ofPair]
    rfl
  have hcor_bound : 2 ^ I.rankThreshold * corList.length ≤ 12 * I.numInserts := by
    have hcb := rootsToEntries_corrupted_le hinv₅
    rwa [hI.rt_eq, hic_end, ← List.length_map (f := SHBatchEntry.val)] at hcb
  let trace : SHBatchTrace I :=
    ⟨g.extracts, g.entries, rootsToEntries g.roots, corList, g.states,
      by rw [← hI.exts_eq, List.length_map, List.length_range, hext_end], hI.exts_found,
      hI.exts_orig, rootsToEntries_origKey_le hinv₅, rfl, by simpa only [htake] using hI.perm,
      hcor_bound, hI.states_len, hI.states_head,
      by
        rw [List.getLast?_eq_getElem?, hI.states_len, Nat.add_sub_cancel]
        exact hI.states_last,
      hI.states_orig, hI.states_cor, hI.step⟩
  have hcount : corCount = corList.length := by
    rw [hnewOut, Nat.zero_add, hcor_list_eq, List.length_map]
  have ⟨_, _⟩ : _ ∧ _ := ⟨I.numInserts_add_numExtracts, hI.fr_eq⟩
  dsimp only
  rw [hr, hs]
  dsimp only
  refine ⟨⟨by fits, by fits, by fits, hsafe_it, hsafe_col⟩, hv, ?_, by omega, by omega,
    trace, hext_s₅,
    by simpa only [trace, hcor_list_eq, Nat.sub_zero, Nat.add_zero] using hperm_col,
    hcount, hcount ▸ hcor_bound⟩
  have : (240 * I.rankThreshold + 523) * I.numInserts + 8 * I.numInserts =
      (240 * I.rankThreshold + 531) * I.numInserts := by ring
  rw [hic_end] at hc
  omega

/-! ### Uniform Standard-Basis Lowered Theorems -/

/-- Single-heap batch step toward `#8624` (supporting `insert`, `extractMin`, and
`collectCorrupted`, without `meld` or arbitrary-handle `delete`, matching
`[PettieRamachandran2002]`, Section 3.2, pp. 21–22, Figure 1 and the remark after Lemma 3.3 on
p. 22), after `[Chazelle2000]`, Theorem 1.1 and Section 5.1, Lemmas 5.1–5.2 (NECI TR 99-097
preprint, pp. 2, 12–13), and `[PettieRamachandran2002]`, Section 2.4, p. 19, Lemma 2.2. There is a
fixed deterministic width-blind standard-basis program
(`¬prog.ReadsWidth`, `prog.IsRandFree`) that, given `State.init I.encode` for any
`I : SHBatchInput` and any word width `w` satisfying `Fits w I.wordBound`, executes `I.ops` in
`n + 1 ≤ C * (I.numInserts * (I.rankThreshold + 1) + I.numExtracts + 1)` native instructions,
producing the exact extraction array at `res.extBase`, harvested corrupted array at
`res.corBase[0..res.corCount)` in `memoryState frontier y`, and trace witness `trace` with per-step
corruption bounds (`12 / 2 ^ r` self-contained `sizeCap` recurrence) and `ckey` monotonicity. -/
theorem exists_singleSoftHeap_batch_standard_program :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r,
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∃ frontier : Fin r, ∃ out : Fin 3 → Fin r,
      ∀ {w : ℕ} (I : SHBatchInput), Fits w I.wordBound →
        ∃ y n, Runs w prog (State.init I.encode) ⟨pc, y⟩ n ∧
          let res : SHBatchResult := ⟨y.regs (out 0), y.regs (out 1), y.regs (out 2)⟩
          step w prog ⟨pc, y⟩ = .halt res.extBase ∧
          Memory.WellFormed w (memoryState frontier y) ∧
          res.extBase + 3 * I.numExtracts ≤ (memoryState frontier y).frontier ∧
          res.corBase + res.corCount ≤ (memoryState frontier y).frontier ∧
          (∃ trace : SHBatchTrace I,
            (List.range I.numExtracts).map
              (SHBatchExtract.readFrom (memoryState frontier y).mem res.extBase) =
              trace.extracts ∧
            ((List.range res.corCount).map
              (fun i => (memoryState frontier y).mem (res.corBase + i))).Perm
              trace.corrupted ∧
            res.corCount = trace.corrupted.length ∧
            2 ^ I.rankThreshold * res.corCount ≤ 12 * I.numInserts) ∧
          n + 1 ≤ C * (I.numInserts * (I.rankThreshold + 1) + I.numExtracts + 1) := by
  obtain ⟨r, C₁, pc, prog₀, hnw₀, frontier, out, he⟩ :=
    realizes_shBatchProg.exists_standard_basis_init_program_state_from_words (0 : Fin 3)
  refine ⟨r, 531 * C₁ + 1, pc, stripRand prog₀, not_readsWidth_stripRand hnw₀,
    isRandFree_stripRand prog₀, frontier, out, ?_⟩
  intro w I hw
  have hin : InputFits w I.encode := I.inputFits_encode hw
  have hlen := I.encode_length
  have hfit_len : Fits w (I.encode.length + 1) := by
    dsimp only [SHBatchInput.wordBound] at hw
    fits
  have hlayout : ∀ j : Fin 2,
      I.encode.getD j.val 0 =
        WordEncoding.encode (α := ℕ × ℕ) (I.rankThreshold, I.ops.length) j := by
    rintro ⟨_ | _ | _, hj⟩ <;> first | rfl | omega
  obtain ⟨hsafe, hv, hmc, hext_lt, hcor_lt, trace, htrace_ext, htrace_cor, htrace_len,
      htrace_bnd⟩ := shBatchProg_spec I hw
  obtain ⟨y, n, hruns₀, hhalt₀, hmem, hout, hsteps⟩ :=
    he w (I.rankThreshold, I.ops.length) I.encode hlayout
      (I.encode_length ▸ Nat.le_add_right 2 _) hfit_len hin hsafe hv
  rw [clientState_width w] at hmem
  rw [clientResult_width w] at hhalt₀ hout
  have hsteps_bound : n + 1 ≤
      (531 * C₁ + 1) * (I.numInserts * (I.rankThreshold + 1) + I.numExtracts + 1) := by
    have : (240 * I.rankThreshold + 531) * I.numInserts ≤
        531 * (I.numInserts * (I.rankThreshold + 1)) := by nlinarith only
    have := Nat.mul_le_mul_left C₁ (show memoryCost (shBatchProg (I.rankThreshold, I.ops.length))
        (Memory.State.init I.encode) + 0 + 1 ≤
        531 * (I.numInserts * (I.rankThreshold + 1) + I.numExtracts + 1) by omega)
    nlinarith only [hsteps, this]
  refine ⟨y, n, runs_stripRand hruns₀, ?_⟩
  dsimp only
  rw [hout 0, hout 1, hout 2, hmem]
  exact ⟨step_stripRand_of_halt hhalt₀,
    wellFormed_clientState (Memory.wellFormed_init hin hfit_len) hv,
    hext_lt, hcor_lt, ⟨trace, htrace_ext, htrace_cor, htrace_len, htrace_bnd⟩, hsteps_bound⟩

/-- Single-heap batch step toward `#8624` (supporting `insert`, `extractMin`, and
`collectCorrupted`, without `meld` or arbitrary-handle `delete`, matching
`[PettieRamachandran2002]`, Section 3.2, pp. 21–22, Figure 1 and the remark after Lemma 3.3 on
p. 22), after `[Chazelle2000]`, Theorem 1.1 and Section 5.1, Lemmas 5.1–5.2 (NECI TR 99-097
preprint, pp. 2, 12–13), and `[PettieRamachandran2002]`, Section 2.4, p. 19, Lemma 2.2.
Specializes `exists_singleSoftHeap_batch_standard_program` to any rational `0 < ε` (extending
Chazelle Theorem 1.1's `0 < ε ≤ 1 / 2` and PR02 Lemma 2.2's `0 < ε < 1 / 2` via this module's
self-contained `rankThresholdForEps ε` parameterization), guaranteeing at most `ε * #inserts`
corrupted items at every step and
`O(I.numInserts * (rankThresholdForEps ε + 1) + I.numExtracts + 1)` instructions. -/
theorem exists_singleSoftHeap_batch_standard_program_eps :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r,
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∃ frontier : Fin r, ∃ out : Fin 3 → Fin r,
      ∀ (ε : ℚ), 0 < ε → ∀ {w : ℕ} (I : SHBatchInput),
        I.rankThreshold = rankThresholdForEps ε → Fits w I.wordBound →
        ∃ y n, Runs w prog (State.init I.encode) ⟨pc, y⟩ n ∧
          let res : SHBatchResult := ⟨y.regs (out 0), y.regs (out 1), y.regs (out 2)⟩
          step w prog ⟨pc, y⟩ = .halt res.extBase ∧
          Memory.WellFormed w (memoryState frontier y) ∧
          res.extBase + 3 * I.numExtracts ≤ (memoryState frontier y).frontier ∧
          res.corBase + res.corCount ≤ (memoryState frontier y).frontier ∧
          (∃ trace : SHBatchTrace I,
            (List.range I.numExtracts).map
              (SHBatchExtract.readFrom (memoryState frontier y).mem res.extBase) =
              trace.extracts ∧
            ((List.range res.corCount).map
              (fun i => (memoryState frontier y).mem (res.corBase + i))).Perm
              trace.corrupted ∧
            res.corCount = trace.corrupted.length ∧
            (res.corCount : ℚ) ≤ ε * (I.numInserts : ℚ) ∧
            (∀ j ≤ I.ops.length, ∀ st : List SHBatchEntry,
              trace.states[j]? = some st →
              ((st.filter (fun e => decide (e.origKey < e.ckey))).length : ℚ) ≤
                ε * (((I.ops.take j).countP SHOp.isInsert : ℕ) : ℚ))) ∧
          n + 1 ≤ C * (I.numInserts * (rankThresholdForEps ε + 1) + I.numExtracts + 1) := by
  obtain ⟨r, C, pc, prog, hnw, hrf, frontier, out, hmain⟩ :=
    exists_singleSoftHeap_batch_standard_program
  refine ⟨r, C, pc, prog, hnw, hrf, frontier, out, ?_⟩
  intro ε hε w I hrt hw
  obtain ⟨y, n, hruns, hhalt, hwf, hext_lt, hcor_lt,
      ⟨trace, hexts, hcor_perm, hcor_len, hcor_bnd⟩, hsteps⟩ := hmain I hw
  exact ⟨y, n, hruns, hhalt, hwf, hext_lt, hcor_lt,
    ⟨trace, hexts, hcor_perm, hcor_len, rat_le_eps_mul_of_pow_mul_le hε (hrt ▸ hcor_bnd),
      fun _ hj _ hst => trace.states_corrupted_le_eps hε hrt hj hst⟩,
    hrt ▸ hsteps⟩

end

end Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap
