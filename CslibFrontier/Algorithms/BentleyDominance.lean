/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Filter
import CslibFrontier.Foundations.Data.List.KeyedFlatMap
import CslibFrontier.Foundations.Data.List.Perm
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flat-Point Bentley Multidimensional Dominance Engine

Offline Bentley multidimensional red-blue dominance counting engine on flat worklists
(`List DomPoint`), compiled to native `Turing.MultiTapeTM.ComputableInOWithOutput` streaming
radix-sort and
median-split passes following the dominance-reduction method of [ImpagliazzoPaturiSchneider2013].

## Main definitions

* `Cslib.Algorithms.BentleyDominance.DomPoint`, `encDomPoint`, `DomPassParams`,
  `encDomPassParams`: flat-worklist red/blue point and pass-parameter records with `MultiTapeTM`
  encodings.
* `Cslib.Algorithms.BentleyDominance.bentleyPass`: one complete radix-sort + run-length +
  median-split dominance pass on a flat worklist.
* `Cslib.Algorithms.BentleyDominance.domScore`, `domPairMatch`, `domPairCount`,
  `countLeafSorted`: exact dominance pair count and 1D leaf tally.
* `Cslib.Algorithms.BentleyDominance.BentleyInv`, `potFactor`, `groupPot`, `totalPot`,
  `passScale`: structural invariant, binomial work potential `2 * C(k + d + 1, d + 1) - 1`, and
  per-pass encoding scale parameter.

## Main results

* `Cslib.Algorithms.BentleyDominance.bentleyPass_iterate_spec`: multi-round exactness of
  `domPairCount`, preservation of `BentleyInv`, and monotonicity of `totalPot`.
* `Cslib.Algorithms.BentleyDominance.countLeafSorted_flatMap_range_eq_domPairCount`: leaf-tally
  exactness on grouped leaf streams.
* `Cslib.Algorithms.BentleyDominance.computableInO_bentleyPass`,
  `computableInO_countLeafSorted`: native `MultiTapeTM` `ComputableInOWithOutput` bounds for one
  dominance
  pass and the final leaf tally.
* `Cslib.Algorithms.BentleyDominance.domPairCount_perm`, `domScore_reverse_map`,
  `length_le_totalPot`, `length_encDomPoint_le`, `length_encDomPassParams_le`: permutation,
  forward-sum, worklist-length, and encoding-size interface lemmas.

## References

* [ImpagliazzoPaturiSchneider2013]: Russell Impagliazzo, Ramamohan Paturi, and Stefan Schneider,
  *A Satisfiability Algorithm for Sparse Depth Two Threshold Circuits*, FOCS 2013, pp. 479–488.
-/

public section

namespace Cslib.Algorithms.BentleyDominance

open Finset Cslib.BitString Turing.MultiTapeTM

/-! ### Flat-Point Bentley Multidimensional Dominance Engine -/

/-- A point in the flat-list Bentley multidimensional dominance worklist: belongs to subproblem
`subId`, has color `isRed` (`true` = left-half red point, `false` = right-half blue point),
carries remaining dominance coordinates `coords` (in reverse order, head = active split coordinate),
and accumulated scalar score `acc`. -/
structure DomPoint where
  /-- Binary subproblem identifier (`0` initially, mapped to `4 * subId + c` per split). -/
  subId : ℕ
  /-- `true` for left-half red points, `false` for right-half blue points. -/
  isRed : Bool
  /-- Remaining dominance coordinates (head = active split coordinate, empty at leaf). -/
  coords : List ℤ
  /-- Accumulated scalar score (red) or threshold (blue). -/
  acc : ℤ
  deriving DecidableEq

instance : Inhabited DomPoint := ⟨⟨0, false, [], 0⟩⟩

/-- Encoding of `DomPoint` (binary `encNat` `subId`, signed binary `encIntBin` `coords`/`acc`).
Encodes fields in order `(subId, isRed, coords, acc)` with `encBool` for `isRed`. -/
enc_structure encDomPoint : DomPoint where
  subId : encNat,
  isRed : encBool,
  coords : (encList encIntBin),
  acc : encIntBin

/-- Static pass parameters shared across all points during one Bentley dominance split pass. -/
structure DomPassParams where
  /-- Coordinate weights in forward order (`topWeights.getD rest.length 0` is the weight of the
  active head coordinate when `coords = _ :: rest`). -/
  topWeights : List ℤ
  /-- Bit width for `subId` keys in `radixSortLSB`. -/
  bSub : ℕ
  /-- Bit width for shifted coordinate keys in `radixSortLSB`. -/
  bCoord : ℕ
  /-- Offset shifting every coordinate into `[0, 2 ^ bCoord)`. -/
  coordShift : ℤ
  deriving DecidableEq

instance : Inhabited DomPassParams := ⟨⟨[], 0, 0, 0⟩⟩

/-- Multi-tape encoding of `DomPassParams` (unary bit-widths `bSub`, `bCoord` so
`BitString.lowBits` keys have polynomial output size). -/
enc_structure encDomPassParams : DomPassParams where
  topWeights : (encList encIntBin),
  bSub : encUnary,
  bCoord : encUnary,
  coordShift : encIntBin

/-- Build the LSB-first sort key `[isRed] ++ BitString.lowBits bCoord (head + shift) ++
BitString.lowBits bSub subId`
so `radixSortLSB (1 + bCoord + bSub)` sorts lexicographically by `(subId, headCoord, isRed)` with
**blue (`false`) strictly before red (`true`) on coordinate ties**. -/
private def domSortKey (par : DomPassParams) (p : DomPoint) : List Bool :=
  p.isRed :: (BitString.lowBits par.bCoord (p.coords.headD 0 + par.coordShift).toNat ++
    BitString.lowBits par.bSub p.subId)

/-- Run-length counting state `(hasCur, curId, curCnt)` for `runLengthsPass`. -/
private structure RunLenState where
  /-- Whether an active run is currently open. -/
  hasCur : Bool
  /-- Subproblem identifier `subId` of the active run. -/
  curId : ℕ
  /-- Number of points seen so far in the active run. -/
  curCnt : ℕ
  deriving DecidableEq

private instance : Inhabited RunLenState := ⟨⟨false, 0, 0⟩⟩

/-- Multi-tape encoding of `RunLenState` (`encBool`, `encNat`, `encNat`). -/
private enc_structure encRunLenState : RunLenState where
  hasCur : encBool,
  curId : encNat,
  curCnt : encNat

/-- Next state of streaming run-length counting on `Option DomPoint` (ending with `none`). -/
private def runLenNext (st : RunLenState) : Option DomPoint → RunLenState
  | some p =>
      if st.hasCur && p.subId == st.curId then ⟨true, st.curId, st.curCnt + 1⟩
      else ⟨true, p.subId, 1⟩
  | none => ⟨false, 0, 0⟩

/-- Emitted `(subId, len)` run-length header on transition. -/
private def runLenEmit (st : RunLenState) : Option DomPoint → List (ℕ × ℕ)
  | some p =>
      if st.hasCur && p.subId == st.curId then []
      else if st.hasCur then [(st.curId, st.curCnt)]
      else []
  | none => if st.hasCur then [(st.curId, st.curCnt)] else []

/-- Recursive streaming helper for `computeRunLengths`. -/
private def computeRunLengths.go (st : RunLenState) : List (Option DomPoint) → List (ℕ × ℕ)
  | [] => []
  | x :: xs => runLenEmit st x ++ computeRunLengths.go (runLenNext st x) xs

/-- Streaming run-length computation over `pts` (already grouped by `subId`). -/
private def computeRunLengths (pts : List DomPoint) : List (ℕ × ℕ) :=
  computeRunLengths.go ⟨false, 0, 0⟩ (pts.map some ++ [none])

/-- Median-split state `(curLen, pos)` for emitting the 4 Bentley quadrants. -/
private structure SplitState where
  /-- Total size `|G|` of the current `subId` group. -/
  curLen : ℕ
  /-- Zero-based index of the next point within the current `subId` group. -/
  pos : ℕ
  deriving DecidableEq

private instance : Inhabited SplitState := ⟨⟨0, 0⟩⟩

/-- Multi-tape encoding of `SplitState` (`encNat`, `encNat`). -/
private enc_structure encSplitState : SplitState where
  curLen : encNat,
  pos : encNat

/-- Next state during the median-split pass over header-merged `Sum ℕ DomPoint` stream. -/
private def splitNext (st : SplitState) : Sum ℕ DomPoint → SplitState
  | .inl len => ⟨len, 0⟩
  | .inr _ => ⟨st.curLen, st.pos + 1⟩

/-- Emit child `DomPoint`s for one item of the header-merged `Sum ℕ DomPoint` stream:
* Leaf (`coords = []`): preserve with `subId := 4 * subId`.
* Singleton (`curLen ≤ 1`): drop (zero red-blue pairs).
* Internal (`coords = _ :: rest`, `curLen ≥ 2`, `mid = curLen / 2`):
  - `pos < mid` (left half `L`): emit into Child `0` (`L`), plus Child `2` (`R_red × L_blue`) if
    blue or Child `3` (`L_red × R_blue`) if red.
  - `pos ≥ mid` (right half `R`): emit into Child `1` (`R`), plus Child `2` (`R_red × L_blue`,
    adding `topWeights.getD rest.length 0` to `acc`) if red or Child `3` (`L_red × R_blue`) if
    blue. -/
private def splitEmit (topW : List ℤ) (st : SplitState) : Sum ℕ DomPoint → List DomPoint
  | .inl _ => []
  | .inr p =>
      match p.coords with
      | [] => [⟨4 * p.subId, p.isRed, [], p.acc⟩]
      | _ :: rest =>
          if st.curLen ≤ 1 then []
          else
            let mid := st.curLen / 2
            let wj := topW.getD rest.length 0
            if st.pos < mid then
              if p.isRed then
                [⟨4 * p.subId, true, p.coords, p.acc⟩,
                 ⟨4 * p.subId + 3, true, rest, p.acc⟩]
              else
                [⟨4 * p.subId, false, p.coords, p.acc⟩,
                 ⟨4 * p.subId + 2, false, rest, p.acc⟩]
            else
              if p.isRed then
                [⟨4 * p.subId + 1, true, p.coords, p.acc⟩,
                 ⟨4 * p.subId + 2, true, rest, p.acc + wj⟩]
              else
                [⟨4 * p.subId + 1, false, p.coords, p.acc⟩,
                 ⟨4 * p.subId + 3, false, rest, p.acc⟩]

/-- Recursive streaming helper for `runSplitStream`. -/
private def runSplitStream.go (topW : List ℤ) (st : SplitState) :
    List (Sum ℕ DomPoint) → List DomPoint
  | [] => []
  | x :: xs => splitEmit topW st x ++ runSplitStream.go topW (splitNext st x) xs

/-- Streaming median-split over a header-merged `List (Sum ℕ DomPoint)`. -/
private def runSplitStream (topW : List ℤ) (items : List (Sum ℕ DomPoint)) : List DomPoint :=
  runSplitStream.go topW ⟨0, 0⟩ items

/-- Stage 1 of `bentleyPass`: sort `pts` by `(subId, headCoord, isRed)` via `radixSortLSB`. -/
private def bentleySorted (par : DomPassParams) (pts : List DomPoint) : List DomPoint :=
  (radixSortLSB (1 + par.bCoord + par.bSub) (pts.map fun p => (domSortKey par p, p))).map Prod.snd

/-- **One complete Bentley multidimensional dominance pass**:
1. Sort `pts` by `(subId, headCoord, isRed)` via `radixSortLSB (1 + bCoord + bSub)` (blue before red
   on coordinate ties).
2. Compute contiguous run lengths `(subId, len)` via `computeRunLengths`.
3. Stable-merge headers (`false :: BitString.lowBits bSub id`) immediately before each `subId` run
   (`true :: BitString.lowBits bSub p.subId`) via `radixSortLSB (1 + bSub)`.
4. Stream-emit the 4 median-split children via `runSplitStream`. -/
def bentleyPass (par : DomPassParams) (pts : List DomPoint) : List DomPoint :=
  let sorted := bentleySorted par pts
  let rls := computeRunLengths sorted
  let hdrItems : List (List Bool × Sum ℕ DomPoint) :=
    rls.map fun q => (false :: BitString.lowBits par.bSub q.1, Sum.inl q.2)
  let ptItems : List (List Bool × Sum ℕ DomPoint) :=
    sorted.map fun p => (true :: BitString.lowBits par.bSub p.subId, Sum.inr p)
  let merged := (radixSortLSB (1 + par.bSub) (hdrItems ++ ptItems)).map Prod.snd
  runSplitStream par.topWeights merged

/-- Leaf tally state `(hasCur, curId, seenRed, total)` for 1D dominance counting within each
`subId` group. -/
private structure LeafTallyState where
  /-- Whether at least one point has been scanned. -/
  hasCur : Bool
  /-- Active leaf subproblem identifier `subId`. -/
  curId : ℕ
  /-- Count of red points already scanned in the current `subId` group. -/
  seenRed : ℕ
  /-- Cumulative count of dominated red-blue pairs across all groups scanned so far. -/
  total : ℕ
  deriving DecidableEq

private instance : Inhabited LeafTallyState := ⟨⟨false, 0, 0, 0⟩⟩

/-- Multi-tape encoding of `LeafTallyState` (`encBool`, `encNat`, `encNat`, `encNat`). -/
private enc_structure encLeafTallyState : LeafTallyState where
  hasCur : encBool,
  curId : encNat,
  seenRed : encNat,
  total : encNat

/-- Single-point tally step: resets `seenRed` on `subId` change, increments `seenRed` on red points,
and adds `seenRed` to `total` on blue points. -/
private def leafTallyStep (st : LeafTallyState) (p : DomPoint) : LeafTallyState :=
  let seen := if st.hasCur && p.subId == st.curId then st.seenRed else 0
  if p.isRed then ⟨true, p.subId, seen + 1, st.total⟩
  else ⟨true, p.subId, seen, st.total + seen⟩

/-- Count `(r, b)` pairs with `r` red, `b` blue, same `subId`, and `r` preceding `b` in `pts`. -/
def countLeafSorted (pts : List DomPoint) : ℕ :=
  (pts.foldl leafTallyStep ⟨false, 0, 0, 0⟩).total

/-! ### Functional Exactness & Potential Bound of `bentleyPass` -/

/-- Exact dominance score contributed by remaining coordinates `csR` (red) vs `csB` (blue) stored
in reverse order (`head` = index `rest.length`). -/
@[expose] def domScore (topW : List ℤ) : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _, [] => 0
  | a :: ra, b :: rb => (if b ≤ a then topW.getD ra.length 0 else 0) + domScore topW ra rb

/-- Whether red point `r` and blue point `b` belong to the same subproblem and satisfy leaf
predicate `P` after accounting for all remaining dominance coordinates. -/
@[expose] def domPairMatch (topW : List ℤ) (P : ℤ → ℤ → Bool) (r b : DomPoint) : Bool :=
  decide (r.subId = b.subId) && r.isRed && !b.isRed &&
    P (r.acc + domScore topW r.coords b.coords) b.acc

/-- Total number of matching `(r, b)` pairs in `pts`. -/
@[expose] def domPairCount (topW : List ℤ) (P : ℤ → ℤ → Bool) (pts : List DomPoint) : ℕ :=
  (pts.map fun r => (pts.map fun b => if domPairMatch topW P r b then 1 else 0).sum).sum

/-- `domPairCount` is invariant under list permutations. -/
lemma domPairCount_perm (topW : List ℤ) (P : ℤ → ℤ → Bool) {l₁ l₂ : List DomPoint}
    (h : l₁.Perm l₂) : domPairCount topW P l₁ = domPairCount topW P l₂ := by
  unfold domPairCount
  have hinner (r : DomPoint) :
      (l₁.map fun b => if domPairMatch topW P r b then 1 else 0).sum =
        (l₂.map fun b => if domPairMatch topW P r b then 1 else 0).sum :=
    (h.map _).sum_eq
  simp_rw [hinner]
  exact (h.map _).sum_eq

private lemma domPairCount_append_disjoint (topW : List ℤ) (P : ℤ → ℤ → Bool)
    {l₁ l₂ : List DomPoint} (hdisj : ∀ p ∈ l₁, ∀ q ∈ l₂, p.subId ≠ q.subId) :
    domPairCount topW P (l₁ ++ l₂) = domPairCount topW P l₁ + domPairCount topW P l₂ := by
  have hzero (A B : List DomPoint) (hAB : ∀ p ∈ A, ∀ q ∈ B, p.subId ≠ q.subId) :
      (A.map fun r => (B.map fun b => if domPairMatch topW P r b then 1 else 0).sum).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    simp only [domPairMatch, decide_eq_false (hAB r hr b hb), Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
  unfold domPairCount
  simp only [List.map_append, List.sum_append, List.sum_map_add]
  rw [hzero l₁ l₂ hdisj, hzero l₂ l₁ fun p hp q hq => (hdisj q hq p hp).symm]
  omega

private lemma domPairCount_flatMap_disjoint {α : Type*} (topW : List ℤ) (P : ℤ → ℤ → Bool)
    (xs : List α) (f : α → List DomPoint)
    (hdisj : ∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≠ j →
      ∀ p ∈ f xs[i], ∀ q ∈ f xs[j], p.subId ≠ q.subId) :
    domPairCount topW P (xs.flatMap f) = (xs.map fun a => domPairCount topW P (f a)).sum := by
  induction xs with
  | nil => simp [domPairCount]
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, domPairCount_append_disjoint]
    · rw [ih fun i j hi hj hne => hdisj (i + 1) (j + 1) (Nat.succ_lt_succ hi)
        (Nat.succ_lt_succ hj) (by omega)]
    · intro p hp q hq
      obtain ⟨y, hy, hqy⟩ := List.mem_flatMap.mp hq
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
      exact hdisj 0 (j + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hj) (by omega) p hp q hqy

/-- Potential factor `F(k, d) = 2 * C(k + d + 1, d + 1) - 1`, satisfying
`1 + F(k - 1, d) + F(k, d - 1) = F(k, d)` by Pascal's identity. -/
@[expose] def potFactor (k d : ℕ) : ℕ :=
  2 * Nat.choose (k + d + 1) (d + 1) - 1

private lemma potFactor_pos (k d : ℕ) : 1 ≤ potFactor k d := by
  have h1 : 1 ≤ Nat.choose (k + d + 1) (d + 1) :=
    Nat.choose_pos (by omega)
  dsimp only [potFactor]; omega

private lemma potFactor_pascal (k d : ℕ) :
    1 + potFactor k (d + 1) + potFactor (k + 1) d = potFactor (k + 1) (d + 1) := by
  have h1 := potFactor_pos k (d + 1)
  have h2 := potFactor_pos (k + 1) d
  have hch : Nat.choose (k + (d + 1) + 1) (d + 1 + 1) + Nat.choose (k + 1 + d + 1) (d + 1) =
      Nat.choose (k + 1 + (d + 1) + 1) (d + 1 + 1) := by
    have heq1 : k + (d + 1) + 1 = k + d + 2 := by omega
    have heq2 : k + 1 + d + 1 = k + d + 2 := by omega
    have heq3 : k + 1 + (d + 1) + 1 = (k + d + 2) + 1 := by omega
    rw [heq1, heq2, heq3, Nat.choose_succ_succ (k + d + 2) (d + 1), add_comm]
  dsimp only [potFactor] at h1 h2 ⊢
  omega

/-- Potential of a single uniform-dimension `subId` group `G`:
`G.length * potFactor (Nat.clog 2 G.length) d`. -/
@[expose] def groupPot (G : List DomPoint) : ℕ :=
  G.length * potFactor (Nat.clog 2 G.length) (G.headD default).coords.length

/-- Monotonicity of `m * potFactor k d` in the log-size budget `k`. -/
private lemma groupPot_mono_k {m k₁ k₂ d : ℕ} (hk : k₁ ≤ k₂) :
    m * potFactor k₁ d ≤ m * potFactor k₂ d := by
  refine Nat.mul_le_mul_left m ?_
  have hch : Nat.choose (k₁ + d + 1) (d + 1) ≤ Nat.choose (k₂ + d + 1) (d + 1) :=
    Nat.choose_le_choose (d + 1) (by omega)
  dsimp only [potFactor]
  omega

private lemma length_le_groupPot (G : List DomPoint) : G.length ≤ groupPot G := by
  unfold groupPot
  exact Nat.le_mul_of_pos_right _ (potFactor_pos _ _)

/-- Prefix sum of absolute integer weights advances by `|ws.getD d 0|`. -/
private lemma sum_natAbs_take_succ (ws : List ℤ) (d : ℕ) :
    ((ws.take (d + 1)).map Int.natAbs).sum =
      ((ws.take d).map Int.natAbs).sum + (ws.getD d 0).natAbs := by
  by_cases hd : d < ws.length
  · rw [List.take_succ_eq_append_getElem hd, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hd, Option.getD_some]
  · have hge : ws.length ≤ d := by omega
    rw [List.take_of_length_le (by omega), List.take_of_length_le hge,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none,
      Int.natAbs_zero, add_zero]

/-- Exact structural invariant maintained across all `R` iterations of `bentleyPass par`:
* `subId < 4 ^ t`;
* every `coords.length ≤ D₀` and every coordinate lies inside `[-coordShift, 2^bCoord -
  coordShift)`;
* every `acc` plus the sum of remaining `|topWeights|` stays within `A`;
* every `subId` group has uniform `coords.length`, and every non-leaf group satisfies
  `Nat.clog 2 G.length + d ≤ R - t`. -/
structure BentleyInv (par : DomPassParams) (R A D₀ t : ℕ) (pts : List DomPoint) : Prop where
  hsub : ∀ p ∈ pts, p.subId < 4 ^ t
  hlen : ∀ p ∈ pts, p.coords.length ≤ D₀
  hcoord : ∀ p ∈ pts, ∀ c ∈ p.coords,
    0 ≤ c + par.coordShift ∧ (c + par.coordShift).toNat < 2 ^ par.bCoord
  hacc : ∀ p ∈ pts,
    p.acc.natAbs + ((par.topWeights.take p.coords.length).map Int.natAbs).sum ≤ A
  hunif : ∀ p ∈ pts, ∀ q ∈ pts, p.subId = q.subId → p.coords.length = q.coords.length
  hbud : ∀ id < 4 ^ t,
    let G := pts.filter fun p => p.subId == id
    ∀ p ∈ G, p.coords.length = 0 ∨ Nat.clog 2 G.length + p.coords.length ≤ R - t

/-- Sum of `groupPot` across all `id < M`. -/
@[expose] def totalPot (M : ℕ) (pts : List DomPoint) : ℕ :=
  ((List.range M).map fun id => groupPot (pts.filter fun p => p.subId == id)).sum

/-- Total active point count is bounded by `totalPot M pts`. -/
lemma length_le_totalPot {M : ℕ} {pts : List DomPoint}
    (hsub : ∀ p ∈ pts, p.subId < M) : pts.length ≤ totalPot M pts := by
  have hperm := List.flatMap_filter_key_perm DomPoint.subId (keys := List.range M)
    List.nodup_range fun p hp => List.mem_range.mpr (hsub p hp)
  have hpart : pts.length =
      ((List.range M).map fun id => (pts.filter fun p => p.subId == id).length).sum := by
    rw [← hperm.length_eq, List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun id _ =>
      congrArg List.length (List.filter_congr fun p _ => Bool.eq_iff_iff.mpr (by simp)))
  rw [hpart, totalPot]
  exact List.sum_le_sum fun _ _ => length_le_groupPot _

/-- Raw integer sort key matching the low `1 + bCoord` bits of `domSortKey`. -/
private def sortKeyVal (par : DomPassParams) (p : DomPoint) : ℕ :=
  let k := (p.coords.headD 0 + par.coordShift).toNat
  p.isRed.toNat + 2 * evalBits par.bCoord (BitString.lowBits par.bCoord k)

private lemma sortKeyVal_lt (par : DomPassParams) (p : DomPoint) :
    sortKeyVal par p < 2 ^ (1 + par.bCoord) := by
  have h1 := evalBits_lt par.bCoord
    (BitString.lowBits par.bCoord (p.coords.headD 0 + par.coordShift).toNat)
  have h2 : p.isRed.toNat ≤ 1 := by cases p.isRed <;> decide
  dsimp only [sortKeyVal]
  rw [Nat.add_comm 1 par.bCoord, pow_succ']
  omega

/-- Sort a single `subId` group `G` by `(headCoord, isRed)` (blue before red on ties). -/
private def sortGroup (par : DomPassParams) (G : List DomPoint) : List DomPoint :=
  (List.range (2 ^ (1 + par.bCoord))).flatMap fun u =>
    G.filter fun p => decide (sortKeyVal par p = u)

/-- Split a single sorted `subId` group `G` into its Bentley children (emitted in order of `G`). -/
private def splitGroupGo (topW : List ℤ) (len : ℕ) : ℕ → List DomPoint → List DomPoint
  | _, [] => []
  | pos, p :: rest => splitEmit topW ⟨len, pos⟩ (.inr p) ++ splitGroupGo topW len (pos + 1) rest

/-- Median-split a sorted `subId` group into its four Bentley children. -/
private def splitGroup (topW : List ℤ) (G : List DomPoint) : List DomPoint :=
  splitGroupGo topW G.length 0 G

private lemma evalBits_domSortKey (par : DomPassParams) (p : DomPoint)
    (hs : p.subId < 2 ^ par.bSub) :
    evalBits (1 + par.bCoord + par.bSub) (domSortKey par p) =
      sortKeyVal par p + 2 ^ (1 + par.bCoord) * p.subId := by
  unfold domSortKey sortKeyVal
  have hlen1 : (BitString.lowBits par.bCoord (p.coords.headD 0 + par.coordShift).toNat).length =
      par.bCoord := length_lowBits _ _
  have h1 : 1 + par.bCoord + par.bSub = (par.bCoord + par.bSub) + 1 := by omega
  have h2 : 2 ^ (1 + par.bCoord) = 2 * 2 ^ par.bCoord := by
    rw [Nat.add_comm 1 par.bCoord, pow_succ']
  rw [h1, evalBits_cons, evalBits_append par.bSub hlen1, evalBits_lowBits par.bSub _ hs, h2,
    mul_add]
  cases p.isRed <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> ring

private lemma sortGroup_sorted (par : DomPassParams) (G : List DomPoint)
    (hc0 : ∀ p ∈ G, 0 ≤ p.coords.headD 0 + par.coordShift)
    (hc : ∀ p ∈ G, (p.coords.headD 0 + par.coordShift).toNat < 2 ^ par.bCoord) :
    let S := sortGroup par G
    ∀ i j (hi : i < S.length) (hj : j < S.length), i < j →
      S[i].coords.headD 0 < S[j].coords.headD 0 ∨
        (S[i].coords.headD 0 = S[j].coords.headD 0 ∧ (S[i].isRed = false ∨ S[j].isRed = true)) := by
  intro S i j hi hj hij
  have hpw : S.Pairwise (fun x y => sortKeyVal par x ≤ sortKeyVal par y) := by
    rw [show S = sortGroup par G from rfl, sortGroup, List.pairwise_flatMap]
    refine ⟨fun u _ => List.Pairwise.imp_of_mem (R := fun _ _ => True)
      (fun {x y} hx hy _ => by
        rw [List.mem_filter, decide_eq_true_eq] at hx hy
        omega)
      (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial),
      List.pairwise_lt_range.imp fun {u₁ u₂} hu x hx y hy => by
        rw [List.mem_filter, decide_eq_true_eq] at hx hy
        omega⟩
  have hle := List.pairwise_iff_getElem.mp hpw i j hi hj hij
  have hperm := List.flatMap_filter_key_perm (xs := G) (sortKeyVal par) List.nodup_range
    fun p _ => List.mem_range.mpr (sortKeyVal_lt par p)
  have hmi := hperm.subset (List.getElem_mem hi)
  have hmj := hperm.subset (List.getElem_mem hj)
  have hci := hc0 S[i] hmi
  have hcj := hc0 S[j] hmj
  dsimp only [sortKeyVal] at hle
  rw [evalBits_lowBits par.bCoord _ (hc S[i] hmi),
    evalBits_lowBits par.bCoord _ (hc S[j] hmj)] at hle
  rcases lt_trichotomy (S[i].coords.headD 0) (S[j].coords.headD 0) with hlt | heq | hgt
  · exact Or.inl hlt
  · right
    refine ⟨heq, ?_⟩
    rw [heq] at hle
    cases hri : S[i].isRed <;> cases hrj : S[j].isRed <;> simp_all
  · exfalso
    have hri : S[i].isRed.toNat ≤ 1 := by cases S[i].isRed <;> decide
    have hrj : S[j].isRed.toNat ≤ 1 := by cases S[j].isRed <;> decide
    omega

private lemma splitGroup_of_coords_nil (topW : List ℤ) (G : List DomPoint)
    (h : ∀ p ∈ G, p.coords = []) :
    splitGroup topW G = G.map fun p => ⟨4 * p.subId, p.isRed, [], p.acc⟩ := by
  have hgo : ∀ (pos : ℕ) (xs : List DomPoint), (∀ p ∈ xs, p.coords = []) →
      splitGroupGo topW G.length pos xs = xs.map fun p => ⟨4 * p.subId, p.isRed, [], p.acc⟩ := by
    intro pos xs hnil
    induction xs generalizing pos with
    | nil => rfl
    | cons p xs ih =>
      have hp0 := hnil p (List.mem_cons_self ..)
      simp only [splitGroupGo, splitEmit, hp0, List.singleton_append, List.map_cons,
        ih (pos + 1) fun q hq => hnil q (List.mem_cons_of_mem _ hq)]
  exact hgo 0 G h

private lemma splitGroup_of_length_le_one (topW : List ℤ) (G : List DomPoint)
    (hlen : G.length ≤ 1) (h : ∀ p ∈ G, p.coords ≠ []) :
    splitGroup topW G = [] := by
  have hgo : ∀ (pos : ℕ) (xs : List DomPoint), (∀ p ∈ xs, p.coords ≠ []) →
      splitGroupGo topW G.length pos xs = [] := by
    intro pos xs hxs
    induction xs generalizing pos with
    | nil => rfl
    | cons p xs ih =>
      have hp := hxs p (List.mem_cons_self ..)
      cases hc : p.coords with
      | nil => exact absurd hc hp
      | cons a rest =>
        simp only [splitGroupGo, splitEmit, hc, hlen, ↓reduceIte, List.nil_append]
        exact ih (pos + 1) fun q hq => hxs q (List.mem_cons_of_mem _ hq)
  exact hgo 0 G h

/-- The four Bentley median-split children `0..3` of a sorted internal `subId` group `G`. -/
private def splitChild (topW : List ℤ) (d' : ℕ) (G : List DomPoint) : Fin 4 → List DomPoint
  | ⟨0, _⟩ => (G.take (G.length / 2)).map fun p => ⟨4 * p.subId, p.isRed, p.coords, p.acc⟩
  | ⟨1, _⟩ => (G.drop (G.length / 2)).map fun p => ⟨4 * p.subId + 1, p.isRed, p.coords, p.acc⟩
  | ⟨2, _⟩ =>
    ((G.take (G.length / 2)).filter (!·.isRed)).map
      (fun p => ⟨4 * p.subId + 2, false, p.coords.tail, p.acc⟩) ++
    ((G.drop (G.length / 2)).filter (·.isRed)).map
      (fun p => ⟨4 * p.subId + 2, true, p.coords.tail, p.acc + topW.getD d' 0⟩)
  | ⟨3, _⟩ =>
    ((G.take (G.length / 2)).filter (·.isRed)).map
      (fun p => ⟨4 * p.subId + 3, true, p.coords.tail, p.acc⟩) ++
    ((G.drop (G.length / 2)).filter (!·.isRed)).map
      (fun p => ⟨4 * p.subId + 3, false, p.coords.tail, p.acc⟩)

private lemma flatMap_finRange4 {α : Type*} (f : Fin 4 → List α) :
    (List.finRange 4).flatMap f = f 0 ++ (f 1 ++ (f 2 ++ f 3)) := by
  change f 0 ++ (f 1 ++ (f 2 ++ (f 3 ++ []))) = _
  rw [List.append_nil]

private lemma perm_splitGroup_half (topW : List ℤ) (d' len : ℕ) (hlen : 2 ≤ len)
    (isRight : Bool) (pos : ℕ) (xs : List DomPoint)
    (hpos : if isRight then len / 2 ≤ pos else pos + xs.length ≤ len / 2)
    (hxs : ∀ p ∈ xs, p.coords.length = d' + 1) :
    let wj : ℤ := if isRight then topW.getD d' 0 else 0
    let cSelf : ℕ := if isRight then 1 else 0
    (splitGroupGo topW len pos xs).Perm
      ((xs.map fun p => ⟨4 * p.subId + cSelf, p.isRed, p.coords, p.acc⟩) ++
       ((xs.filter fun p => p.isRed == isRight).map
         fun p => ⟨4 * p.subId + 2, isRight, p.coords.tail, p.acc + wj⟩) ++
       ((xs.filter fun p => p.isRed != isRight).map
         fun p => ⟨4 * p.subId + 3, !isRight, p.coords.tail, p.acc⟩)) := by
  have hlen_not : ¬ len ≤ 1 := by omega
  induction xs generalizing pos with
  | nil => simp [splitGroupGo]
  | cons p xs ih =>
    have hp := hxs p (List.mem_cons_self ..)
    cases hc : p.coords with
    | nil =>
      rw [hc] at hp
      simp at hp
    | cons a rest =>
      have hrest_len : rest.length = d' := by
        rw [hc, List.length_cons] at hp
        omega
      have hpos' : if isRight then len / 2 ≤ pos + 1 else pos + 1 + xs.length ≤ len / 2 := by
        cases isRight <;>
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at hpos ⊢ <;> omega
      have ih' := ih (pos + 1) hpos' fun q hq => hxs q (List.mem_cons_of_mem _ hq)
      cases isRight
      · have hlt : pos < len / 2 := by
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at hpos
          omega
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.not_false, Bool.bne_false,
          splitGroupGo, splitEmit, hc, hlen_not, hlt, List.map_cons, List.filter_cons] at ih' ⊢
        cases hred : p.isRed
        · simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, List.map_cons, hc,
            List.tail_cons]
          refine (List.Perm.append_left _ ih').trans ?_
          simp only [List.cons_append, List.nil_append, List.append_assoc]
          exact List.Perm.cons _ List.perm_middle.symm
        · simp only [↓reduceIte, Bool.true_beq, Bool.false_eq_true, List.map_cons, hc,
            List.tail_cons]
          refine (List.Perm.append_left _ ih').trans ?_
          simp only [List.cons_append, List.nil_append, List.append_assoc]
          exact List.Perm.cons _ (List.perm_middle.symm.trans
            (List.Perm.append_left _ List.perm_middle.symm))
      · have hnot_lt : ¬ pos < len / 2 := by
          simp only [↓reduceIte] at hpos
          omega
        simp only [↓reduceIte, Bool.not_true, Bool.bne_true, splitGroupGo, splitEmit, hc, hlen_not,
          hnot_lt, hrest_len, List.map_cons, List.filter_cons] at ih' ⊢
        cases hred : p.isRed
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_beq, Bool.not_true, Bool.not_false,
            List.map_cons, hc, List.tail_cons]
          refine (List.Perm.append_left _ ih').trans ?_
          simp only [List.cons_append, List.nil_append, List.append_assoc]
          exact List.Perm.cons _ (List.perm_middle.symm.trans
            (List.Perm.append_left _ List.perm_middle.symm))
        · simp only [↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
            List.map_cons, hc, List.tail_cons]
          refine (List.Perm.append_left _ ih').trans ?_
          simp only [List.cons_append, List.nil_append, List.append_assoc]
          exact List.Perm.cons _ List.perm_middle.symm

/-- Exact permutation of `splitGroup` on a uniform-dimension internal group `G` (`G.length ≥ 2`)
into its four disjoint Bentley children `splitChild topW d' G 0..3`. -/
private lemma perm_splitGroup_children (topW : List ℤ) (d' : ℕ) (G : List DomPoint)
    (hlen : 2 ≤ G.length) (hdim : ∀ p ∈ G, p.coords.length = d' + 1) :
    (splitGroup topW G).Perm ((List.finRange 4).flatMap (splitChild topW d' G)) := by
  set mid := G.length / 2
  let L := G.take mid
  let R := G.drop mid
  have hLlen : L.length = mid := List.length_take_of_le (Nat.div_le_self _ _)
  have hgo_append : ∀ (pos : ℕ) (xs ys : List DomPoint),
      splitGroupGo topW G.length pos (xs ++ ys) =
        splitGroupGo topW G.length pos xs ++ splitGroupGo topW G.length (pos + xs.length) ys := by
    intro pos xs ys
    induction xs generalizing pos with
    | nil => simp [splitGroupGo]
    | cons p xs ih =>
      simp only [List.cons_append, splitGroupGo, List.append_assoc, List.length_cons]
      congr 1
      simpa only [Nat.add_assoc, Nat.add_comm 1 xs.length] using ih (pos + 1)
  have hsg_lr : splitGroup topW G = splitGroupGo topW G.length 0 (L ++ R) :=
    congrArg (splitGroupGo topW G.length 0) (List.take_append_drop mid G).symm
  rw [hsg_lr, hgo_append, Nat.zero_add, hLlen, flatMap_finRange4]
  have hpL := perm_splitGroup_half topW d' G.length hlen false 0 L (by simp [hLlen, mid])
    fun p hp => hdim p (List.mem_of_mem_take hp)
  have hpR := perm_splitGroup_half topW d' G.length hlen true mid R (by simp [mid])
    fun p hp => hdim p (List.mem_of_mem_drop hp)
  have hL_f : (fun p : DomPoint => p.isRed == false) = (fun p => !p.isRed) := by
    funext p; cases p.isRed <;> rfl
  have hL_t : (fun p : DomPoint => p.isRed != false) = (fun p => p.isRed) := by
    funext p; cases p.isRed <;> rfl
  have hR_t : (fun p : DomPoint => p.isRed == true) = (fun p => p.isRed) := by
    funext p; cases p.isRed <;> rfl
  have hR_f : (fun p : DomPoint => p.isRed != true) = (fun p => !p.isRed) := by
    funext p; cases p.isRed <;> rfl
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.not_false,
    Bool.not_true, hL_f, hL_t, hR_t, hR_f] at hpL hpR
  refine (hpL.append hpR).trans ?_
  simp only [splitChild, List.append_assoc]
  refine List.Perm.append_left _ ?_
  have h1 := List.perm_append_comm_assoc
    ((L.filter fun p => !p.isRed).map
        (fun p => DomPoint.mk (4 * p.subId + 2) false p.coords.tail p.acc) ++
      (L.filter fun p => p.isRed).map
        (fun p => DomPoint.mk (4 * p.subId + 3) true p.coords.tail p.acc))
    (R.map (fun p => DomPoint.mk (4 * p.subId + 1) p.isRed p.coords p.acc))
    ((R.filter fun p => p.isRed).map
        (fun p => DomPoint.mk (4 * p.subId + 2) true p.coords.tail (p.acc + topW.getD d' 0)) ++
      (R.filter fun p => !p.isRed).map
        (fun p => DomPoint.mk (4 * p.subId + 3) false p.coords.tail p.acc))
  simp only [List.append_assoc] at h1
  exact h1.trans (List.Perm.append_left _
    (List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)))

/-- Exactness of `splitGroup` on a single sorted uniform-dimension group `G`:
`domPairCount topW P (splitGroup topW G) = domPairCount topW P G`. -/
private lemma domPairCount_map_shift_subId (topW : List ℤ) (P : ℤ → ℤ → Bool) (c : ℕ)
    (xs : List DomPoint) :
    domPairCount topW P (xs.map fun p => ⟨4 * p.subId + c, p.isRed, p.coords, p.acc⟩) =
      domPairCount topW P xs := by
  unfold domPairCount; simp only [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun r _ => congrArg List.sum
    (List.map_congr_left fun b _ => ?_))
  refine if_congr (Iff.of_eq (congrArg (· = true) ?_)) rfl rfl
  dsimp only [Function.comp_apply, domPairMatch]
  rw [decide_eq_decide.mpr (show 4 * r.subId + c = 4 * b.subId + c ↔ r.subId = b.subId by omega)]

private lemma splitChild_mem_subId {topW : List ℤ} {d' id : ℕ} {G : List DomPoint}
    (hid : ∀ p ∈ G, p.subId = id) (c : Fin 4) :
    ∀ p ∈ splitChild topW d' G c, p.subId = 4 * id + c.val := by
  rcases c with ⟨_ | _ | _ | _ | _, hc⟩ <;> intro p hp
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    simpa only [Nat.add_zero] using congrArg (4 * ·) (hid q (List.mem_of_mem_take hq))
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact congrArg (4 * · + 1) (hid q (List.mem_of_mem_drop hq))
  · rcases List.mem_append.mp hp with h | h <;>
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      exact congrArg (4 * · + 2) (hid q (by
        first | exact List.mem_of_mem_take (List.mem_filter.mp hq).1
              | exact List.mem_of_mem_drop (List.mem_filter.mp hq).1))
  · rcases List.mem_append.mp hp with h | h <;>
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      exact congrArg (4 * · + 3) (hid q (by
        first | exact List.mem_of_mem_take (List.mem_filter.mp hq).1
              | exact List.mem_of_mem_drop (List.mem_filter.mp hq).1))
  · omega

private lemma splitChild_mem_length {topW : List ℤ} {d' : ℕ} {G : List DomPoint}
    (hdim : ∀ p ∈ G, p.coords.length = d' + 1) (c : Fin 4) :
    ∀ p ∈ splitChild topW d' G c, p.coords.length = if c.val < 2 then d' + 1 else d' := by
  rcases c with ⟨_ | _ | _ | _ | _, hc⟩ <;> intro p hp
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hdim q (List.mem_of_mem_take hq)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hdim q (List.mem_of_mem_drop hq)
  · rcases List.mem_append.mp hp with h | h <;>
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      have hqd := hdim q (by
        first | exact List.mem_of_mem_take (List.mem_filter.mp hq).1
              | exact List.mem_of_mem_drop (List.mem_filter.mp hq).1)
      simp only [List.length_tail, hqd, Nat.add_sub_cancel, show ¬ (2 < 2) by decide, ↓reduceIte]
  · rcases List.mem_append.mp hp with h | h <;>
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      have hqd := hdim q (by
        first | exact List.mem_of_mem_take (List.mem_filter.mp hq).1
              | exact List.mem_of_mem_drop (List.mem_filter.mp hq).1)
      simp only [List.length_tail, hqd, Nat.add_sub_cancel, show ¬ (3 < 2) by decide, ↓reduceIte]
  · omega

private lemma domScore_eq_of_length_succ (topW : List ℤ) {d' : ℕ} {csR csB : List ℤ}
    (hR : csR.length = d' + 1) (hB : csB.length = d' + 1) :
    domScore topW csR csB =
      (if csB.headD 0 ≤ csR.headD 0 then topW.getD d' 0 else 0) +
        domScore topW csR.tail csB.tail := by
  rcases csR with _ | ⟨ra, rrest⟩
  · simp at hR
  rcases csB with _ | ⟨ba, brest⟩
  · simp at hB
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hR
  simp [domScore, hR]

private lemma domPairCount_cross_eq (topW : List ℤ) (P : ℤ → ℤ → Bool)
    (A B : List DomPoint) (off : ℕ) (δ : ℤ)
    (hmatch : ∀ r ∈ A, r.isRed = true → ∀ b ∈ B, b.isRed = false →
      r.acc + δ + domScore topW r.coords.tail b.coords.tail =
        r.acc + domScore topW r.coords b.coords) :
    domPairCount topW P
      ((A.filter fun p => p.isRed).map
          (fun p => ⟨4 * p.subId + off, true, p.coords.tail, p.acc + δ⟩) ++
        (B.filter fun p => !p.isRed).map
          (fun p => ⟨4 * p.subId + off, false, p.coords.tail, p.acc⟩)) =
      (A.map fun r => (B.map fun b => if domPairMatch topW P r b then 1 else 0).sum).sum := by
  unfold domPairCount
  simp only [List.map_append, List.sum_append]
  have hzero_blue (l : List DomPoint) :
      (((B.filter fun p => !p.isRed).map
          fun p => DomPoint.mk (4 * p.subId + off) false p.coords.tail p.acc).map fun r =>
        (l.map fun b => if domPairMatch topW P r b then 1 else 0).sum).sum = 0 :=
    List.sum_eq_zero fun _ hx => by
      obtain ⟨_, h1, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
      exact List.sum_eq_zero fun _ hy => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
        simp [domPairMatch]
  have hzb := hzero_blue
    ((A.filter fun p => p.isRed).map
        (fun p => ⟨4 * p.subId + off, true, p.coords.tail, p.acc + δ⟩) ++
      (B.filter fun p => !p.isRed).map
        (fun p => ⟨4 * p.subId + off, false, p.coords.tail, p.acc⟩))
  simp only [List.map_append, List.sum_append] at hzb
  rw [hzb, add_zero]
  have hzero_red (r : DomPoint) :
      (((A.filter fun p => p.isRed).map fun p =>
        DomPoint.mk (4 * p.subId + off) true p.coords.tail (p.acc + δ)).map fun b =>
        if domPairMatch topW P r b then 1 else 0).sum = 0 :=
    List.sum_eq_zero fun _ hy => by
      obtain ⟨_, h1, rfl⟩ := List.mem_map.mp hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
      simp [domPairMatch]
  simp_rw [hzero_red, zero_add, List.map_map]
  rw [List.sum_map_filter]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  cases hrT : r.isRed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (List.sum_eq_zero fun _ hy => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; simp [domPairMatch, hrT]).symm
  · simp only [↓reduceIte, Function.comp_apply, List.sum_map_filter]
    refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
    cases hbF : b.isRed
    · simp only [Bool.not_false, ↓reduceIte, domPairMatch, hrT, hbF, Bool.and_true,
        hmatch r hr hrT b hb hbF,
        show (4 * r.subId + off = 4 * b.subId + off) ↔ (r.subId = b.subId) by omega]
    · simp [domPairMatch, hbF]

private lemma domPairCount_splitGroup_eq (topW : List ℤ) (P : ℤ → ℤ → Bool)
    (id : ℕ) (G : List DomPoint)
    (hid : ∀ p ∈ G, p.subId = id)
    (hunif : ∀ p ∈ G, ∀ q ∈ G, p.coords.length = q.coords.length)
    (hsort : (∀ p ∈ G, p.coords ≠ []) →
      ∀ i j (hi : i < G.length) (hj : j < G.length), i < j →
        G[i].coords.headD 0 < G[j].coords.headD 0 ∨
          (G[i].coords.headD 0 = G[j].coords.headD 0 ∧ (G[i].isRed = false ∨ G[j].isRed = true))) :
    domPairCount topW P (splitGroup topW G) = domPairCount topW P G := by
  cases hG : G with
  | nil => simp [splitGroup, splitGroupGo, domPairCount]
  | cons p₀ rest =>
    rw [← hG]
    have hdim : ∀ p ∈ G, p.coords.length = p₀.coords.length :=
      fun p hp => hunif p hp p₀ (hG ▸ List.mem_cons_self ..)
    cases hd : p₀.coords.length with
    | zero =>
      rw [splitGroup_of_coords_nil topW G fun p hp =>
        List.eq_nil_of_length_eq_zero ((hdim p hp).trans hd)]
      have hmap : (G.map fun p => DomPoint.mk (4 * p.subId) p.isRed [] p.acc) =
          G.map fun p => ⟨4 * p.subId + 0, p.isRed, p.coords, p.acc⟩ :=
        List.map_congr_left fun p hp => by
          simp [List.eq_nil_of_length_eq_zero ((hdim p hp).trans hd)]
      rw [hmap, domPairCount_map_shift_subId]
    | succ d' =>
      have hdim' : ∀ p ∈ G, p.coords.length = d' + 1 := fun p hp => (hdim p hp).trans hd
      have hnonnil : ∀ p ∈ G, p.coords ≠ [] := fun p hp h => by
        have := hdim' p hp
        simp [h] at this
      by_cases hlen : G.length ≤ 1
      · rw [splitGroup_of_length_le_one topW G hlen hnonnil]
        unfold domPairCount
        rcases G with _ | ⟨p, _ | ⟨q, t⟩⟩
        · rfl
        · simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, add_zero,
            domPairMatch]
          cases p.isRed <;> rfl
        · simp at hlen
      · set mid := G.length / 2
        let L := G.take mid
        let R := G.drop mid
        have hLlen : L.length = mid := List.length_take_of_le (Nat.div_le_self _ _)
        let C := splitChild topW d' G
        rw [domPairCount_perm topW P (perm_splitGroup_children topW d' G (by omega) hdim'),
          domPairCount_flatMap_disjoint topW P (List.finRange 4) C
            (fun i j hi hj hne p hp q hq => by
              rw [splitChild_mem_subId hid _ p hp, splitChild_mem_subId hid _ q hq]
              simp only [List.getElem_finRange, Fin.val_cast]
              omega)]
        have hsum4 : ((List.finRange 4).map fun c => domPairCount topW P (C c)).sum =
            domPairCount topW P (C 0) + domPairCount topW P (C 1) +
              domPairCount topW P (C 2) + domPairCount topW P (C 3) := by
          change domPairCount topW P (C 0) + (domPairCount topW P (C 1) +
            (domPairCount topW P (C 2) + (domPairCount topW P (C 3) + 0))) = _
          omega
        rw [hsum4]
        let pairSum (A B : List DomPoint) : ℕ :=
          (A.map fun r => (B.map fun b => if domPairMatch topW P r b then 1 else 0).sum).sum
        have hG_quad : domPairCount topW P G =
            pairSum L L + pairSum R R + pairSum R L + pairSum L R := by
          conv_lhs => rw [(List.take_append_drop mid G).symm]
          unfold domPairCount pairSum
          simp only [L, R, List.map_append, List.sum_append, List.sum_map_add]
          omega
        have hLR_ord : ∀ b ∈ L, ∀ r ∈ R,
            b.coords.headD 0 < r.coords.headD 0 ∨
              (b.coords.headD 0 = r.coords.headD 0 ∧ (b.isRed = false ∨ r.isRed = true)) := by
          intro b hb r hr
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
          have hjG : mid + j < G.length := by
            simp only [R, List.length_drop] at hj
            omega
          simpa only [L, R, List.getElem_take, List.getElem_drop] using
            hsort hnonnil i (mid + j) (by rw [hLlen] at hi; omega) hjG
              (by rw [hLlen] at hi; omega)
        have hC0_eq : domPairCount topW P (C 0) = pairSum L L :=
          domPairCount_map_shift_subId topW P 0 L
        have hC1_eq : domPairCount topW P (C 1) = pairSum R R :=
          domPairCount_map_shift_subId topW P 1 R
        have hC2_eq : domPairCount topW P (C 2) = pairSum R L := by
          dsimp only [C, splitChild]
          rw [domPairCount_perm topW P List.perm_append_comm]
          refine domPairCount_cross_eq topW P R L 2 (topW.getD d' 0) fun r hrR _ b hbL _ => ?_
          have hle_hd : b.coords.headD 0 ≤ r.coords.headD 0 := by
            rcases hLR_ord b hbL r hrR with hlt | ⟨heq, _⟩ <;> omega
          rw [domScore_eq_of_length_succ topW (hdim' r (List.mem_of_mem_drop hrR))
            (hdim' b (List.mem_of_mem_take hbL)), ite_eq_left hle_hd]
          ring
        have hC3_eq : domPairCount topW P (C 3) = pairSum L R := by
          simpa only [C, splitChild, L, R, mid, add_zero] using
            domPairCount_cross_eq topW P L R 3 0 fun r hrL hrT b hbR hbF => by
              have hlt_hd : r.coords.headD 0 < b.coords.headD 0 := by
                rcases hLR_ord r hrL b hbR with hlt | ⟨_, hcol⟩
                · exact hlt
                · simp [hrT, hbF] at hcol
              rw [domScore_eq_of_length_succ topW (hdim' r (List.mem_of_mem_take hrL))
                (hdim' b (List.mem_of_mem_drop hbR)), ite_eq_right (not_le.mpr hlt_hd)]
              ring
        rw [hC0_eq, hC1_eq, hC2_eq, hC3_eq, hG_quad]

private lemma computeRunLengths_groups (groups : List (ℕ × List DomPoint))
    (hnd : (groups.map Prod.fst).Nodup)
    (hmem : ∀ g ∈ groups, ∀ p ∈ g.2, p.subId = g.1) :
    computeRunLengths (groups.flatMap Prod.snd) =
      (groups.filter fun g => !g.2.isEmpty).map fun g => (g.1, g.2.length) := by
  have hgo_same : ∀ (id cnt : ℕ) (xs : List DomPoint) (tail : List (Option DomPoint)),
      (∀ p ∈ xs, p.subId = id) →
      computeRunLengths.go ⟨true, id, cnt⟩ (xs.map some ++ tail) =
        computeRunLengths.go ⟨true, id, cnt + xs.length⟩ tail := by
    intro id cnt xs tail hxs
    induction xs generalizing cnt with
    | nil => simp
    | cons p xs ih =>
      have hp : p.subId = id := hxs p (List.mem_cons_self ..)
      simp only [List.map_cons, List.cons_append, computeRunLengths.go, runLenEmit, runLenNext,
        hp, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.nil_append, List.length_cons]
      simpa only [Nat.add_assoc, Nat.add_comm 1 xs.length] using
        ih (cnt + 1) fun q hq => hxs q (List.mem_cons_of_mem _ hq)
  have hgo_groups : ∀ (gs : List (ℕ × List DomPoint)) (st : RunLenState),
      (gs.map Prod.fst).Nodup →
      (∀ g ∈ gs, ∀ p ∈ g.2, p.subId = g.1) →
      (st.hasCur = true → st.curId ∉ gs.map Prod.fst) →
      computeRunLengths.go st ((gs.flatMap Prod.snd).map some ++ [none]) =
        (if st.hasCur then [(st.curId, st.curCnt)] else []) ++
          (gs.filter fun g => !g.2.isEmpty).map fun g => (g.1, g.2.length) := by
    intro gs
    induction gs with
    | nil =>
      intro st _ _ _
      simp only [List.flatMap_nil, List.map_nil, List.nil_append, computeRunLengths.go, runLenEmit,
        List.filter_nil, List.append_nil]
    | cons g gs ih =>
      intro st hndg hmemg hnot
      rw [List.map_cons, List.nodup_cons] at hndg
      simp only [List.flatMap_cons, List.map_append, List.append_assoc, List.filter_cons]
      cases hg : g.2 with
      | nil =>
        simp only [List.map_nil, List.nil_append, List.isEmpty_nil, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        exact ih st hndg.2 (fun x hx => hmemg x (List.mem_cons_of_mem _ hx))
          (fun h hm => hnot h (List.mem_cons_of_mem _ hm))
      | cons p ps =>
        have hp_id : p.subId = g.1 := hmemg g (List.mem_cons_self ..) p (hg ▸ List.mem_cons_self ..)
        have hps_id : ∀ q ∈ ps, q.subId = g.1 := fun q hq =>
          hmemg g (List.mem_cons_self ..) q (hg ▸ List.mem_cons_of_mem _ hq)
        have hreset : (st.hasCur && (g.1 == st.curId)) = false := by
          cases hhas : st.hasCur
          · rfl
          · have hne : g.1 ≠ st.curId := fun heq => hnot hhas (heq ▸ List.mem_cons_self ..)
            simp [beq_eq_false_iff_ne.mpr hne]
        simp only [List.map_cons, List.cons_append, computeRunLengths.go, runLenEmit, runLenNext,
          hp_id, hreset, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, Bool.not_false, hg,
          List.length_cons]
        rw [hgo_same g.1 1 ps _ hps_id, Nat.add_comm 1 ps.length]
        have hih := ih ⟨true, g.1, ps.length + 1⟩ hndg.2
          (fun x hx => hmemg x (List.mem_cons_of_mem _ hx)) (fun _ => hndg.1)
        simpa only [↓reduceIte, List.singleton_append] using
          congrArg ((if st.hasCur then [(st.curId, st.curCnt)] else []) ++ ·) hih
  simpa only [computeRunLengths, Bool.false_eq_true, ↓reduceIte, List.nil_append] using
    hgo_groups groups ⟨false, 0, 0⟩ hnd hmem (fun h => by cases h)

/-- Structural factorization of `bentleyPass`: every pass decomposes cleanly as a disjoint
`flatMap` of `splitGroup ∘ sortGroup` over all `id < 2 ^ par.bSub`. -/
private lemma bentleyPass_eq_flatMap_splitGroup (par : DomPassParams) (pts : List DomPoint)
    (hsub : ∀ p ∈ pts, p.subId < 2 ^ par.bSub) :
    bentleyPass par pts =
      (List.range (2 ^ par.bSub)).flatMap fun id =>
        splitGroup par.topWeights (sortGroup par (pts.filter fun p => p.subId == id)) := by
  dsimp only [bentleyPass]
  let grp (id : ℕ) : List DomPoint := sortGroup par (pts.filter fun p => p.subId == id)
  have hsorted : bentleySorted par pts = (List.range (2 ^ par.bSub)).flatMap grp := by
    rw [bentleySorted, radixSortLSB_eq, List.map_flatMap,
      show 2 ^ (1 + par.bCoord + par.bSub) = 2 ^ par.bSub * 2 ^ (1 + par.bCoord) by
        rw [← pow_add, Nat.add_comm],
      ← List.flatMap_range_mul, List.flatMap_assoc]
    refine List.flatMap_congr fun id _ => ?_
    rw [List.flatMap_map]
    refine List.flatMap_congr fun u hu => ?_
    have hu_lt : u < 2 ^ (1 + par.bCoord) := List.mem_range.mp hu
    rw [List.filter_map, List.map_map, List.filter_filter]
    simpa only [Function.comp_def, List.map_id'] using List.filter_congr (l := pts) fun p hp => by
      rw [evalBits_domSortKey par p (hsub p hp)]
      have hkey_lt := sortKeyVal_lt par p
      rw [Bool.eq_iff_iff, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      constructor
      · intro h
        have hid : p.subId = id := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with _ | _ <;> nlinarith
        exact ⟨by nlinarith, hid⟩
      · rintro ⟨rfl, rfl⟩
        ring
  have hgrp_id (id : ℕ) : ∀ p ∈ grp id, p.subId = id := fun p hp =>
    beq_iff_eq.mp (List.mem_filter.mp ((List.flatMap_filter_key_perm (sortKeyVal par)
      List.nodup_range fun q _ => List.mem_range.mpr (sortKeyVal_lt par q)).subset hp)).2
  have hrls : computeRunLengths ((List.range (2 ^ par.bSub)).flatMap grp) =
      ((List.range (2 ^ par.bSub)).filter fun id => !(grp id).isEmpty).map
        fun id => (id, (grp id).length) := by
    rw [← List.flatMap_map (f := fun id => (id, grp id)) (g := Prod.snd),
      computeRunLengths_groups _ (by
        rw [List.map_map]
        simpa only [Function.comp_def, List.map_id'] using List.nodup_range (n := 2 ^ par.bSub))
        (fun g hg p hp => by
          obtain ⟨id, _, rfl⟩ := List.mem_map.mp hg
          exact hgrp_id id p hp),
      List.filter_map, List.map_map]
    rfl
  rw [hsorted, hrls]
  have hsplit_go (len pos : ℕ) (xs : List DomPoint) (rest : List (Sum ℕ DomPoint)) :
      runSplitStream.go par.topWeights ⟨len, pos⟩ (xs.map Sum.inr ++ rest) =
        splitGroupGo par.topWeights len pos xs ++
          runSplitStream.go par.topWeights ⟨len, pos + xs.length⟩ rest := by
    induction xs generalizing pos with
    | nil => simp [splitGroupGo]
    | cons p xs ih =>
      simp only [List.map_cons, List.cons_append, runSplitStream.go, splitNext, splitGroupGo,
        List.append_assoc, List.length_cons, ih (pos + 1), Nat.add_assoc, Nat.add_comm 1 xs.length]
  have hsplit_all (xs : List ℕ) : ∀ st : SplitState,
      runSplitStream.go par.topWeights st
        (xs.flatMap fun id =>
          if (grp id).isEmpty then [] else Sum.inl (grp id).length :: (grp id).map Sum.inr) =
      xs.flatMap fun id => splitGroup par.topWeights (grp id) := by
    induction xs with
    | nil => exact fun _ => rfl
    | cons id xs ih =>
      intro st
      simp only [List.flatMap_cons]
      cases hemp : (grp id).isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, runSplitStream.go, splitEmit,
          splitNext, List.nil_append, hsplit_go, ih]
        rfl
      · simp only [↓reduceIte, List.nil_append, List.isEmpty_iff.mp hemp, splitGroup, splitGroupGo]
        exact ih st
  refine (congrArg (runSplitStream par.topWeights) ?_).trans
    (hsplit_all (List.range (2 ^ par.bSub)) ⟨0, 0⟩)
  rw [radixSortLSB_interleaved_even_odd (1 + par.bSub) _ _
        (fun x => evalBits par.bSub x.1.tail) (fun x => Sum.elim (fun _ => 0) DomPoint.subId x.2)
        (fun x hx => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
          rw [Nat.add_comm 1 par.bSub, evalBits_cons]
          simp)
        (fun x hx => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          obtain ⟨id', hid', hpg⟩ := List.mem_flatMap.mp hp
          rw [Nat.add_comm 1 par.bSub, evalBits_cons,
            evalBits_lowBits par.bSub _ (hgrp_id id' p hpg ▸ List.mem_range.mp hid')]
          rfl),
      Nat.add_sub_cancel_left, List.map_flatMap]
  refine List.flatMap_congr fun id hid => ?_
  rw [List.map_append]
  refine (congrArg₂ (· ++ ·) (x' := if (grp id).isEmpty then [] else [Sum.inl (grp id).length])
    (y' := (grp id).map Sum.inr) ?_ ?_).trans ?_
  · rw [List.map_map, List.filter_map, List.map_map,
      List.filter_congr (q := fun k => k == id) fun k hk => by
        simp only [Function.comp_apply, List.tail_cons,
          evalBits_lowBits par.bSub k (List.mem_range.mp (List.mem_filter.mp hk).1)],
      List.filter_comm,
      list_range_filter_unique (List.mem_range.mp hid) (· == id) (by simp)
        fun _ _ hne => beq_eq_false_iff_ne.mpr hne]
    cases hemp : (grp id).isEmpty <;> simp [hemp]
  · rw [List.filter_map, List.map_map, List.filter_flatMap,
      List.flatMap_eq_if_mem_of_eq_nil List.nodup_range _ id fun k _ hne =>
        List.filter_eq_nil_iff.mpr fun p hp => by simp [hgrp_id k p hp, hne],
      ite_eq_left hid, List.filter_eq_self.mpr fun p hp => by simp [hgrp_id id p hp]]
    rfl
  · cases hemp : (grp id).isEmpty
    · rfl
    · simp [List.isEmpty_iff.mp hemp]

private lemma filter_splitChild_subId {SG : List DomPoint} {C : Fin 4 → List DomPoint} {id : ℕ}
    (hperm : SG.Perm ((List.finRange 4).flatMap C))
    (hsub : ∀ c : Fin 4, ∀ p ∈ C c, p.subId = 4 * id + c.val) (c : Fin 4) :
    (SG.filter fun p => p.subId == 4 * id + c.val).Perm (C c) := by
  have hf := hperm.filter (fun p => p.subId == 4 * id + c.val)
  rw [List.filter_flatMap,
    List.flatMap_eq_if_mem_of_eq_nil (List.nodup_finRange 4) _ c fun k _ hne =>
      List.filter_eq_nil_iff.mpr fun p hp => by
        rw [hsub k p hp]
        have := Fin.val_ne_of_ne hne
        simp only [beq_iff_eq]
        omega,
    ite_eq_left (List.mem_finRange c),
    List.filter_eq_self.mpr fun p hp => beq_iff_eq.mpr (hsub c p hp)] at hf
  exact hf

private lemma groupPot_of_perm {Gc Cc : List DomPoint} {dc : ℕ} (hp : Gc.Perm Cc)
    (hd : ∀ p ∈ Cc, p.coords.length = dc) :
    groupPot Gc = Cc.length * potFactor (Nat.clog 2 Cc.length) dc := by
  unfold groupPot
  rw [hp.length_eq]
  cases hGc : Gc with
  | nil =>
    have hlen0 : Cc.length = 0 := by rw [← hp.length_eq, hGc]; rfl
    rw [hlen0, zero_mul, zero_mul]
  | cons q rest =>
    have hq : q ∈ Cc := hp.subset (hGc ▸ List.mem_cons_self ..)
    simp only [List.headD_cons, hd q hq]

private lemma groupPot_perm {l₁ l₂ : List DomPoint} (hp : l₁.Perm l₂)
    (hunif : ∀ p ∈ l₂, ∀ q ∈ l₂, p.coords.length = q.coords.length) :
    groupPot l₁ = groupPot l₂ := by
  cases hl₂ : l₂ with
  | nil => rw [(hp.trans (hl₂ ▸ .refl _)).eq_nil]
  | cons q _ =>
    rw [groupPot_of_perm hp fun p h => hunif p h q (hl₂ ▸ List.mem_cons_self ..)]
    simp [groupPot, hl₂]

private lemma splitGroup_mem_source (topW : List ℤ) {G : List DomPoint} {p : DomPoint}
    (hp : p ∈ splitGroup topW G) :
    ∃ q ∈ G, 4 * q.subId ≤ p.subId ∧ p.subId < 4 * q.subId + 4 ∧
      ((p.coords = q.coords ∧ p.acc = q.acc) ∨
        (p.coords = q.coords.tail ∧ 0 < q.coords.length ∧
          (p.acc = q.acc ∨ p.acc = q.acc + topW.getD (q.coords.length - 1) 0))) := by
  have hgo : ∀ (pos : ℕ) (xs : List DomPoint),
      p ∈ splitGroupGo topW G.length pos xs →
      ∃ q ∈ xs, 4 * q.subId ≤ p.subId ∧ p.subId < 4 * q.subId + 4 ∧
        ((p.coords = q.coords ∧ p.acc = q.acc) ∨
          (p.coords = q.coords.tail ∧ 0 < q.coords.length ∧
            (p.acc = q.acc ∨ p.acc = q.acc + topW.getD (q.coords.length - 1) 0))) := by
    intro pos xs hmem
    induction xs generalizing pos with
    | nil => simp [splitGroupGo] at hmem
    | cons q xs ih =>
      rcases List.mem_append.mp hmem with h1 | h2
      · refine ⟨q, List.mem_cons_self .., ?_⟩
        dsimp only [splitEmit] at h1
        cases hqc : q.coords with
        | nil =>
          rw [hqc] at h1
          simp only [List.mem_singleton] at h1
          subst h1
          exact ⟨by dsimp only; omega, by dsimp only; omega, Or.inl ⟨rfl, rfl⟩⟩
        | cons a rest =>
          rw [hqc] at h1
          split_ifs at h1 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          all_goals
            rcases h1 with rfl | rfl
            · exact ⟨by dsimp only; omega, by dsimp only; omega, Or.inl ⟨rfl, rfl⟩⟩
            · refine ⟨by dsimp only; omega, by dsimp only; omega, Or.inr ⟨rfl, by simp, ?_⟩⟩
              first | exact Or.inl rfl | exact Or.inr (by simp)
      · obtain ⟨q, hq, hres⟩ := ih (pos + 1) h2
        exact ⟨q, List.mem_cons_of_mem _ hq, hres⟩
  exact hgo 0 G hp

/-- Per-group invariant and potential obligations produced by one `splitGroup` step. -/
private structure SplitGroupStep (par : DomPassParams) (R A D₀ t id : ℕ)
    (G SG : List DomPoint) : Prop where
  hlen : ∀ p ∈ SG, p.coords.length ≤ D₀
  hcoord : ∀ p ∈ SG, ∀ a ∈ p.coords,
    0 ≤ a + par.coordShift ∧ (a + par.coordShift).toNat < 2 ^ par.bCoord
  hacc : ∀ p ∈ SG,
    p.acc.natAbs + ((par.topWeights.take p.coords.length).map Int.natAbs).sum ≤ A
  hchild : ∀ c < 4, let Gc := SG.filter fun p => p.subId == 4 * id + c
    (∀ p ∈ Gc, ∀ q ∈ Gc, p.coords.length = q.coords.length) ∧
    (∀ p ∈ Gc, p.coords.length = 0 ∨ Nat.clog 2 Gc.length + p.coords.length ≤ R - (t + 1))
  hpot : ((List.range 4).map fun c => groupPot (SG.filter fun p => p.subId == 4 * id + c)).sum ≤
    groupPot G

/-- Per-group invariant and potential preservation across `splitGroup`. -/
private lemma splitGroup_step_props (par : DomPassParams) (R A D₀ t id : ℕ) (ht : t < R)
    (G : List DomPoint) (hG_id : ∀ p ∈ G, p.subId = id)
    (hG_len : ∀ p ∈ G, p.coords.length ≤ D₀)
    (hG_coord : ∀ p ∈ G, ∀ a ∈ p.coords,
      0 ≤ a + par.coordShift ∧ (a + par.coordShift).toNat < 2 ^ par.bCoord)
    (hG_acc : ∀ p ∈ G,
      p.acc.natAbs + ((par.topWeights.take p.coords.length).map Int.natAbs).sum ≤ A)
    (hG_unif : ∀ p ∈ G, ∀ q ∈ G, p.coords.length = q.coords.length)
    (hG_bud : ∀ p ∈ G, p.coords.length = 0 ∨ Nat.clog 2 G.length + p.coords.length ≤ R - t) :
    SplitGroupStep par R A D₀ t id G (splitGroup par.topWeights G) := by
  set SG := splitGroup par.topWeights G
  have hsrc_props (p : DomPoint) (hp : p ∈ SG) :
      p.coords.length ≤ D₀ ∧
      (∀ a ∈ p.coords, 0 ≤ a + par.coordShift ∧ (a + par.coordShift).toNat < 2 ^ par.bCoord) ∧
      p.acc.natAbs + ((par.topWeights.take p.coords.length).map Int.natAbs).sum ≤ A := by
    obtain ⟨q, hq, _, _, ⟨hcs, hacc⟩ | ⟨hcs, hpos, hacc⟩⟩ := splitGroup_mem_source par.topWeights hp
    · exact ⟨hcs ▸ hG_len q hq, fun a ha => hG_coord q hq a (hcs ▸ ha), hcs ▸ hacc ▸ hG_acc q hq⟩
    · have haccq := hG_acc q hq
      rw [show q.coords.length = (q.coords.length - 1) + 1 by omega, sum_natAbs_take_succ] at haccq
      have := Int.natAbs_add_le q.acc (par.topWeights.getD (q.coords.length - 1) 0)
      have := hG_len q hq
      rw [hcs, List.length_tail]
      exact ⟨by omega, fun a ha => hG_coord q hq a (List.mem_of_mem_tail (hcs ▸ ha)),
        by rcases hacc with h | h <;> rw [h] <;> omega⟩
  suffices hcp : (∀ c < 4, let Gc := SG.filter fun p => p.subId == 4 * id + c
      (∀ p ∈ Gc, ∀ q ∈ Gc, p.coords.length = q.coords.length) ∧
      (∀ p ∈ Gc, p.coords.length = 0 ∨ Nat.clog 2 Gc.length + p.coords.length ≤ R - (t + 1))) ∧
      ((List.range 4).map fun c => groupPot (SG.filter fun p => p.subId == 4 * id + c)).sum ≤
        groupPot G from
    ⟨fun p hp => (hsrc_props p hp).1, fun p hp => (hsrc_props p hp).2.1,
      fun p hp => (hsrc_props p hp).2.2, hcp.1, hcp.2⟩
  cases hG_nil : G with
  | nil => simp [SG, hG_nil, splitGroup, splitGroupGo, groupPot, List.range_succ]
  | cons p₀ restG =>
    have hp₀_G : p₀ ∈ G := hG_nil ▸ List.mem_cons_self ..
    have hdim_all (p : DomPoint) (hp : p ∈ G) : p.coords.length = p₀.coords.length :=
      hG_unif p hp p₀ hp₀_G
    cases hd0 : p₀.coords.length with
    | zero =>
      have hSG_eq : SG = G.map fun p => ⟨4 * p.subId, p.isRed, [], p.acc⟩ :=
        splitGroup_of_coords_nil par.topWeights G fun p hp =>
          List.eq_nil_of_length_eq_zero ((hdim_all p hp).trans hd0)
      have hSG_id : ∀ p ∈ SG, p.subId = 4 * id := fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hSG_eq ▸ hp)
        simp [hG_id q hq]
      have hfilt (c : ℕ) :
          SG.filter (fun p => p.subId == 4 * id + c) = if c = 0 then SG else [] := by
        split_ifs with hc
        · exact List.filter_eq_self.mpr fun p hp => by simp [hSG_id p hp, hc]
        · exact List.filter_eq_nil_iff.mpr fun p hp => by simp [hSG_id p hp, hc]
      refine ⟨fun c _ => ?_, ?_⟩
      · rw [hfilt c]
        split_ifs <;> simp [hSG_eq]
      · rw [List.map_congr_left fun c _ => congrArg groupPot (hfilt c)]
        simp [groupPot, hSG_eq, hG_nil, hd0, List.range_succ]
    | succ d' =>
      have hG_d (p : DomPoint) (hp : p ∈ G) : p.coords.length = d' + 1 := (hdim_all p hp).trans hd0
      have hbud_nz : Nat.clog 2 G.length + (d' + 1) ≤ R - t :=
        (hd0 ▸ hG_bud p₀ hp₀_G).resolve_left (Nat.succ_ne_zero d')
      by_cases hlen1 : G.length ≤ 1
      · have hSG : SG = [] := splitGroup_of_length_le_one par.topWeights G hlen1 fun p hp h =>
          Nat.succ_ne_zero d' ((hG_d p hp).symm.trans (congrArg List.length h))
        simp [hSG, groupPot, List.range_succ]
      · set C := splitChild par.topWeights d' G
        have hP (c : Fin 4) := filter_splitChild_subId
          (perm_splitGroup_children par.topWeights d' G (by omega) hG_d)
          (splitChild_mem_subId hG_id) c
        have hC_d (c : Fin 4) := splitChild_mem_length (topW := par.topWeights) hG_d c
        set k := Nat.clog 2 G.length
        have hk1 : 1 ≤ k := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < G.length)
        have hC0_len : (C 0).length = G.length / 2 := by simp [C, splitChild, Nat.div_le_self]
        have hC1_len : (C 1).length = G.length - G.length / 2 := by simp [C, splitChild]
        have hC23_len : (C 2).length + (C 3).length = G.length := by
          have hL := List.length_eq_length_filter_add (l := G.take (G.length / 2)) (·.isRed)
          have hR := List.length_eq_length_filter_add (l := G.drop (G.length / 2)) (·.isRed)
          simp only [C, splitChild, List.length_append, List.length_map, List.length_take,
            List.length_drop, Nat.min_eq_left (Nat.div_le_self _ _)] at hL hR ⊢
          omega
        have hclog (c : Fin 4) : Nat.clog 2 (C c).length + (if c.val < 2 then 1 else 0) ≤ k := by
          match c with
          | 0 | 1 => exact Nat.clog_add_one_le_of_le_div (by decide) (by omega) (by omega)
          | 2 | 3 => exact Nat.clog_mono_right 2 (by omega)
        refine ⟨fun c hc4 => ?_, ?_⟩
        · have hcl := hclog ⟨c, hc4⟩
          dsimp only [C] at hcl
          exact ⟨fun p hp q hq =>
              (hC_d ⟨c, hc4⟩ p ((hP ⟨c, hc4⟩).subset hp)).trans
                (hC_d ⟨c, hc4⟩ q ((hP ⟨c, hc4⟩).subset hq)).symm,
            fun p hp => Or.inr (by
              rw [(hP ⟨c, hc4⟩).length_eq, hC_d ⟨c, hc4⟩ p ((hP ⟨c, hc4⟩).subset hp)]
              split_ifs at hcl ⊢ <;> omega)⟩
        · let gp (c : ℕ) := groupPot (SG.filter fun p => p.subId == 4 * id + c)
          have hC_pot (c : Fin 4) :
              gp c.val ≤ (C c).length * potFactor (if c.val < 2 then k - 1 else k)
                (if c.val < 2 then d' + 1 else d') := by
            dsimp only [gp]
            rw [groupPot_of_perm (hP c) (hC_d c)]
            have hcl := hclog c
            dsimp only [C] at hcl
            exact groupPot_mono_k (by split_ifs at hcl ⊢ <;> omega)
          have hpas := potFactor_pascal (k - 1) d'
          rw [Nat.sub_add_cancel hk1] at hpas
          have h01 : (C 0).length + (C 1).length = G.length := by omega
          have h0 : gp 0 ≤ (C 0).length * potFactor (k - 1) (d' + 1) := hC_pot 0
          have h1 : gp 1 ≤ (C 1).length * potFactor (k - 1) (d' + 1) := hC_pot 1
          have h2 : gp 2 ≤ (C 2).length * potFactor k d' := hC_pot 2
          have h3 : gp 3 ≤ (C 3).length * potFactor k d' := hC_pot 3
          change ((List.range 4).map gp).sum ≤ groupPot (p₀ :: restG)
          rw [show List.range 4 = [0, 1, 2, 3] from rfl,
            show groupPot (p₀ :: restG) = G.length * potFactor k (d' + 1) by
              simp [groupPot, hG_nil, hd0, k]]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          nlinarith

/-- Preservation of `domPairCount`, `BentleyInv`, and `totalPot` across one `bentleyPass`. -/
private lemma bentleyPass_step_spec (par : DomPassParams) (P : ℤ → ℤ → Bool) (R A D₀ t : ℕ)
    (ht : t < R) (hbSub : 4 ^ t ≤ 2 ^ par.bSub)
    (pts : List DomPoint) (hinv : BentleyInv par R A D₀ t pts) :
    domPairCount par.topWeights P (bentleyPass par pts) = domPairCount par.topWeights P pts ∧
      BentleyInv par R A D₀ (t + 1) (bentleyPass par pts) ∧
      totalPot (4 ^ (t + 1)) (bentleyPass par pts) ≤ totalPot (4 ^ t) pts := by
  let grp (id : ℕ) : List DomPoint := sortGroup par (pts.filter fun p => p.subId == id)
  have hpass_4t : bentleyPass par pts =
      (List.range (4 ^ t)).flatMap fun id => splitGroup par.topWeights (grp id) := by
    rw [bentleyPass_eq_flatMap_splitGroup par pts (fun p hp => (hinv.hsub p hp).trans_le hbSub),
      show 2 ^ par.bSub = 4 ^ t + (2 ^ par.bSub - 4 ^ t) by omega, List.range_add,
      List.flatMap_append,
      (List.flatMap_eq_nil_iff (l := (List.range (2 ^ par.bSub - 4 ^ t)).map (4 ^ t + ·))).mpr
        fun id hid => by
          obtain ⟨k, _, rfl⟩ := List.mem_map.mp hid
          have hf : (pts.filter fun p => p.subId == 4 ^ t + k) = [] :=
            List.filter_eq_nil_iff.mpr fun p hp => by
              have := hinv.hsub p hp
              simp only [beq_iff_eq]
              omega
          rw [hf, show sortGroup par [] = [] from List.flatMap_eq_nil_iff.mpr fun _ _ => rfl]
          rfl,
      List.append_nil]
  have hgrp_perm (id : ℕ) : (grp id).Perm (pts.filter fun p => p.subId == id) :=
    List.flatMap_filter_key_perm (sortKeyVal par) List.nodup_range fun p _ =>
      List.mem_range.mpr (sortKeyVal_lt par p)
  have hgrp_id (id : ℕ) : ∀ p ∈ grp id, p.subId = id := fun p hp =>
    beq_iff_eq.mp (List.mem_filter.mp ((hgrp_perm id).subset hp)).2
  have hgrp_mem (id : ℕ) : ∀ p ∈ grp id, p ∈ pts := fun p hp =>
    (List.mem_filter.mp ((hgrp_perm id).subset hp)).1
  have hgrp_unif (id : ℕ) : ∀ p ∈ grp id, ∀ q ∈ grp id, p.coords.length = q.coords.length :=
    fun p hp q hq => hinv.hunif p (hgrp_mem id p hp) q (hgrp_mem id q hq)
      ((hgrp_id id p hp).trans (hgrp_id id q hq).symm)
  have hsg_mem_id (id : ℕ) {p : DomPoint} (hp : p ∈ splitGroup par.topWeights (grp id)) :
      4 * id ≤ p.subId ∧ p.subId < 4 * id + 4 := by
    obtain ⟨q, hq, hlo, hhi, _⟩ := splitGroup_mem_source par.topWeights hp
    rw [hgrp_id id q hq] at hlo hhi
    exact ⟨hlo, hhi⟩
  have hpts_perm : pts.Perm ((List.range (4 ^ t)).flatMap grp) := by
    have hkey := List.flatMap_filter_key_perm DomPoint.subId (keys := List.range (4 ^ t))
      List.nodup_range fun p hp => List.mem_range.mpr (hinv.hsub p hp)
    have hcongr : ((List.range (4 ^ t)).flatMap fun id => pts.filter fun p => p.subId == id) =
        (List.range (4 ^ t)).flatMap fun id => pts.filter fun p => decide (p.subId = id) :=
      List.flatMap_congr fun _ _ => List.filter_congr fun _ _ => Bool.eq_iff_iff.mpr (by simp)
    exact ((List.Perm.flatMap_left _ fun id _ => hgrp_perm id).trans (hcongr ▸ hkey)).symm
  have hfilter_pass (id : ℕ) (hid : id < 4 ^ t) (c : ℕ) (hc4 : c < 4) :
      ((bentleyPass par pts).filter fun p => p.subId == 4 * id + c) =
        (splitGroup par.topWeights (grp id)).filter fun p => p.subId == 4 * id + c := by
    rw [hpass_4t, List.filter_flatMap,
      List.flatMap_eq_if_mem_of_eq_nil List.nodup_range _ id fun k _ hne =>
        List.filter_eq_nil_iff.mpr fun p hp => by
          have := hsg_mem_id k hp
          simp only [beq_iff_eq]
          omega,
      ite_eq_left (List.mem_range.mpr hid)]
  have hgroup_props (id : ℕ) (hid : id < 4 ^ t) :=
    splitGroup_step_props par R A D₀ t id ht (grp id) (hgrp_id id)
      (fun p hp => hinv.hlen p (hgrp_mem id p hp))
      (fun p hp a ha => hinv.hcoord p (hgrp_mem id p hp) a ha)
      (fun p hp => hinv.hacc p (hgrp_mem id p hp)) (hgrp_unif id)
      (fun p hp => (hgrp_perm id).length_eq ▸ hinv.hbud id hid p ((hgrp_perm id).subset hp))
  have hmem_pass {p : DomPoint} (hp : p ∈ bentleyPass par pts) :
      ∃ id < 4 ^ t, p ∈ splitGroup par.topWeights (grp id) := by
    obtain ⟨id, hid, hpsg⟩ := List.mem_flatMap.mp (hpass_4t ▸ hp)
    exact ⟨id, List.mem_range.mp hid, hpsg⟩
  refine ⟨?_, ⟨fun p hp => ?_,
      fun p hp => match hmem_pass hp with | ⟨id, hid, hpsg⟩ => (hgroup_props id hid).hlen p hpsg,
      fun p hp a ha =>
        match hmem_pass hp with | ⟨id, hid, hpsg⟩ => (hgroup_props id hid).hcoord p hpsg a ha,
      fun p hp => match hmem_pass hp with | ⟨id, hid, hpsg⟩ => (hgroup_props id hid).hacc p hpsg,
      fun p hp q hq heq => ?_, fun id' hid' p hp => ?_⟩, ?_⟩
  · rw [hpass_4t, domPairCount_perm par.topWeights P hpts_perm,
      domPairCount_flatMap_disjoint par.topWeights P (List.range (4 ^ t)) _
        (fun i j hi hj hne p hp q hq => by
          have hi' := hsg_mem_id (List.range (4 ^ t))[i] hp
          have hj' := hsg_mem_id (List.range (4 ^ t))[j] hq
          simp only [List.getElem_range] at hi' hj'
          omega),
      domPairCount_flatMap_disjoint par.topWeights P (List.range (4 ^ t)) grp
        (fun i j hi hj hne p hp q hq => by
          rw [hgrp_id _ p hp, hgrp_id _ q hq]
          simpa only [List.getElem_range] using hne)]
    refine congrArg List.sum (List.map_congr_left fun id _ =>
      domPairCount_splitGroup_eq par.topWeights P id (grp id) (hgrp_id id) (hgrp_unif id)
        fun hnonnil => ?_)
    have hhd (p : DomPoint) (hp : p ∈ pts.filter fun p => p.subId == id) :
        0 ≤ p.coords.headD 0 + par.coordShift ∧
          (p.coords.headD 0 + par.coordShift).toNat < 2 ^ par.bCoord := by
      cases hpc : p.coords with
      | nil => exact absurd hpc (hnonnil p ((hgrp_perm id).symm.subset hp))
      | cons a _ => exact hinv.hcoord p (List.mem_filter.mp hp).1 a (hpc ▸ List.mem_cons_self ..)
    exact sortGroup_sorted par _ (fun p hp => (hhd p hp).1) (fun p hp => (hhd p hp).2)
  · obtain ⟨id, hid, hpsg⟩ := hmem_pass hp
    have := hsg_mem_id id hpsg
    rw [pow_succ]
    omega
  · obtain ⟨id, hid, hpsg⟩ := hmem_pass hp
    have hpid := hsg_mem_id id hpsg
    have hfilt := hfilter_pass id hid (p.subId - 4 * id) (by omega)
    exact ((hgroup_props id hid).hchild (p.subId - 4 * id) (by omega)).1
      p (hfilt ▸ List.mem_filter.mpr ⟨hp, beq_iff_eq.mpr (by omega)⟩)
      q (hfilt ▸ List.mem_filter.mpr ⟨hq, beq_iff_eq.mpr (by omega)⟩)
  · have hdiv_lt : id' / 4 < 4 ^ t := Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← pow_succ])
    have hdecomp : 4 * (id' / 4) + id' % 4 = id' := Nat.div_add_mod id' 4
    have hfilt := hdecomp ▸ hfilter_pass (id' / 4) hdiv_lt (id' % 4) (Nat.mod_lt _ (by decide))
    simpa only [hdecomp, ← hfilt] using
      ((hgroup_props (id' / 4) hdiv_lt).hchild (id' % 4) (Nat.mod_lt _ (by decide))).2 p
        (by rwa [hdecomp, ← hfilt])
  · unfold totalPot
    rw [pow_succ, ← List.flatMap_range_mul, List.map_flatMap, List.flatMap, List.sum_flatten,
      List.map_map]
    refine List.sum_le_sum fun id hid => ?_
    have hid_lt : id < 4 ^ t := List.mem_range.mp hid
    dsimp only [Function.comp_apply]
    rw [groupPot_perm (hgrp_perm id).symm (hgrp_unif id), List.map_map,
      List.map_congr_left (g := fun c => groupPot ((splitGroup par.topWeights (grp id)).filter
        fun p => p.subId == 4 * id + c)) fun c hc => by
          dsimp only [Function.comp_apply]
          rw [Nat.mul_comm id 4, hfilter_pass id hid_lt c (List.mem_range.mp hc)]]
    exact (hgroup_props id hid_lt).hpot

/-- Multi-round Bentley dominance invariant across all `t ≤ R` iterations. -/
lemma bentleyPass_iterate_spec (par : DomPassParams) (P : ℤ → ℤ → Bool) (R A D₀ : ℕ)
    (hbSub : 4 ^ (R - 1) ≤ 2 ^ par.bSub)
    (pts : List DomPoint) (hinv0 : BentleyInv par R A D₀ 0 pts) :
    ∀ t ≤ R,
      domPairCount par.topWeights P ((bentleyPass par)^[t] pts) =
        domPairCount par.topWeights P pts ∧
      BentleyInv par R A D₀ t ((bentleyPass par)^[t] pts) ∧
      totalPot (4 ^ t) ((bentleyPass par)^[t] pts) ≤ totalPot 1 pts := by
  intro t ht
  induction t with
  | zero => exact ⟨rfl, hinv0, le_rfl⟩
  | succ t ih =>
    obtain ⟨hc, hi, hp⟩ := ih (by omega)
    have h4t : 4 ^ t ≤ 2 ^ par.bSub :=
      (Nat.pow_le_pow_right (by omega) (by omega : t ≤ R - 1)).trans hbSub
    obtain ⟨hc', hi', hp'⟩ := bentleyPass_step_spec par P R A D₀ t (by omega) h4t _ hi
    rw [Function.iterate_succ_apply']
    exact ⟨hc'.trans hc, hi', hp'.trans hp⟩


/-! #### Leaf Tally Correctness & Initial Split Equivalence -/

/-- Exact number of ordered `(r, b)` index pairs `i < j` with `r` red and `b` blue in `G`. -/
private def redBeforeBlueCount : List DomPoint → ℕ
  | [] => 0
  | p :: xs => (if p.isRed then (xs.filter fun q => !q.isRed).length else 0) + redBeforeBlueCount xs

private lemma foldl_leafTallyStep_same (id seen tot : ℕ) (xs : List DomPoint)
    (hxs : ∀ p ∈ xs, p.subId = id) :
    xs.foldl leafTallyStep ⟨true, id, seen, tot⟩ =
      ⟨true, id, seen + (xs.filter fun p => p.isRed).length,
        tot + seen * (xs.filter fun p => !p.isRed).length + redBeforeBlueCount xs⟩ := by
  induction xs generalizing seen tot with
  | nil => simp [redBeforeBlueCount]
  | cons p xs ih =>
    have hp : p.subId = id := hxs p (List.mem_cons_self ..)
    have hxs' : ∀ q ∈ xs, q.subId = id := fun q hq => hxs q (List.mem_cons_of_mem _ hq)
    simp only [List.foldl_cons, leafTallyStep, hp, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      List.filter_cons, redBeforeBlueCount]
    cases hred : p.isRed
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons, zero_add]
      rw [ih seen (tot + seen) hxs']
      congr 1; ring
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.length_cons]
      rw [ih (seen + 1) tot hxs']
      congr 1 <;> ring

private lemma countLeafSorted_groups (groups : List (ℕ × List DomPoint))
    (hnd : (groups.map Prod.fst).Nodup)
    (hmem : ∀ g ∈ groups, ∀ p ∈ g.2, p.subId = g.1) :
    countLeafSorted (groups.flatMap Prod.snd) =
      (groups.map fun g => redBeforeBlueCount g.2).sum := by
  have hgo : ∀ (gs : List (ℕ × List DomPoint)) (st : LeafTallyState),
      (gs.map Prod.fst).Nodup →
      (∀ g ∈ gs, ∀ p ∈ g.2, p.subId = g.1) →
      (st.hasCur = true → st.curId ∉ gs.map Prod.fst) →
      ((gs.flatMap Prod.snd).foldl leafTallyStep st).total =
        st.total + (gs.map fun g => redBeforeBlueCount g.2).sum := by
    intro gs
    induction gs with
    | nil => intro st _ _ _; simp
    | cons g gs ih =>
      intro st hndg hmemg hnot
      rw [List.map_cons, List.nodup_cons] at hndg
      simp only [List.flatMap_cons, List.foldl_append, List.map_cons, List.sum_cons]
      cases hg : g.2 with
      | nil =>
        simp only [List.foldl_nil, redBeforeBlueCount, zero_add]
        exact ih st hndg.2 (fun x hx => hmemg x (List.mem_cons_of_mem _ hx))
          (fun h hm => hnot h (List.mem_cons_of_mem _ hm))
      | cons p ps =>
        have hp_id : p.subId = g.1 := hmemg g (List.mem_cons_self ..) p (hg ▸ List.mem_cons_self ..)
        have hps_id : ∀ q ∈ ps, q.subId = g.1 := fun q hq =>
          hmemg g (List.mem_cons_self ..) q (hg ▸ List.mem_cons_of_mem _ hq)
        have hreset : (st.hasCur && (p.subId == st.curId)) = false := by
          cases hhas : st.hasCur
          · rfl
          · have hne : p.subId ≠ st.curId := fun heq =>
              hnot hhas (heq ▸ hp_id ▸ List.mem_cons_self ..)
            simp [beq_eq_false_iff_ne.mpr hne]
        simp only [List.foldl_cons, leafTallyStep, redBeforeBlueCount]
        rw [hreset]
        simp only [Bool.false_eq_true, ↓reduceIte, hp_id]
        cases hred : p.isRed
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
          rw [foldl_leafTallyStep_same g.1 0 st.total ps hps_id]
          rw [ih _ hndg.2 (fun x hx => hmemg x (List.mem_cons_of_mem _ hx)) (fun _ => hndg.1)]
          dsimp only; omega
        · simp only [↓reduceIte, zero_add]
          rw [foldl_leafTallyStep_same g.1 1 st.total ps hps_id]
          rw [ih _ hndg.2 (fun x hx => hmemg x (List.mem_cons_of_mem _ hx)) (fun _ => hndg.1)]
          dsimp only; omega
  simpa only [countLeafSorted, zero_add] using
    hgo groups ⟨false, 0, 0, 0⟩ hnd hmem (fun h => by cases h)

/-- `redBeforeBlueCount` equals `domPairCount` on a single sorted leaf `subId` group whenever
red precedes blue iff `P r.acc b.acc = true`. -/
private lemma redBeforeBlueCount_eq_domPairCount (topW : List ℤ) (P : ℤ → ℤ → Bool) (id : ℕ)
    (G : List DomPoint) (hid : ∀ p ∈ G, p.subId = id) (hleaf : ∀ p ∈ G, p.coords = [])
    (hiff : ∀ i j (hi : i < G.length) (hj : j < G.length),
      G[i].isRed = true → G[j].isRed = false → (i < j ↔ P G[i].acc G[j].acc = true)) :
    redBeforeBlueCount G = domPairCount topW P G := by
  induction G with
  | nil => rfl
  | cons p xs ih =>
    have hp_id := hid p (List.mem_cons_self ..)
    have hp_leaf := hleaf p (List.mem_cons_self ..)
    have hxs_id : ∀ q ∈ xs, q.subId = id := fun q hq => hid q (List.mem_cons_of_mem _ hq)
    have hxs_leaf : ∀ q ∈ xs, q.coords = [] := fun q hq => hleaf q (List.mem_cons_of_mem _ hq)
    have hih := ih hxs_id hxs_leaf fun i j hi hj hri hbj =>
      hiff (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) hri hbj |>
        (by simpa only [Nat.succ_lt_succ_iff, List.getElem_cons_succ] using ·)
    -- Unfold `domPairCount` on `p :: xs` into 4 pieces: `(p, p)`, `(p, xs)`, `(xs, p)`, `(xs, xs)`.
    unfold domPairCount at hih ⊢
    simp only [List.map_cons, List.sum_cons, redBeforeBlueCount]
    have hpp : (if domPairMatch topW P p p then 1 else 0) = 0 := by
      cases hp_r : p.isRed <;> simp [domPairMatch, hp_r]
    rw [hpp, zero_add, List.sum_map_add, ← hih]
    -- Show `(xs, p)` contributes 0 (no `r` at index `j+1` precedes `p` at index `0`).
    have hxs_p : (xs.map fun r => if domPairMatch topW P r p then 1 else 0).sum = 0 := by
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      cases hrr : xs[i].isRed
      · simp [domPairMatch, hrr]
      · cases hpr : p.isRed
        · have hnot : ¬ (i + 1 < 0) := Nat.not_lt_zero _
          have hPf : P xs[i].acc p.acc = false := by
            have h1 := hiff (i + 1) 0 (Nat.succ_lt_succ hi) (Nat.succ_pos _) hrr hpr
            exact Bool.eq_false_iff.mpr fun ht => hnot (h1.mpr ht)
          simp only [domPairMatch, hxs_leaf xs[i] (List.getElem_mem hi), hp_leaf, domScore,
            add_zero, hPf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        · simp [domPairMatch, hpr]
    -- Show `(p, xs)` contributes `if p.isRed then (xs.filter fun q => !q.isRed).length else 0`.
    have hp_xs : (xs.map fun b => if domPairMatch topW P p b then 1 else 0).sum =
        if p.isRed then (xs.filter fun q => !q.isRed).length else 0 := by
      cases hpr : p.isRed
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
        simp [domPairMatch, hpr]
      · simp only [↓reduceIte, List.length_filter_eq_sum]
        refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
        cases hbr : xs[j].isRed
        · have hP := (hiff 0 (j + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hj) hpr hbr).mp
            (Nat.succ_pos _)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hP
          simp [domPairMatch, hp_id, hxs_id _ hb, hp_leaf, hxs_leaf _ hb, domScore, hpr, hbr, hP]
        · simp [domPairMatch, hbr]
    rw [hxs_p, hp_xs, zero_add]


/-- `domScore` on reversed `gs.map fR` and `gs.map fB` equals the forward sum over `Fin gs.length`.
-/
lemma domScore_reverse_map {α : Type*} (topW : List ℤ) (gs : List α)
    (fR fB : α → ℤ) :
    domScore topW (gs.map fR).reverse (gs.map fB).reverse =
      ∑ r : Fin gs.length,
        if fB (gs.get r) ≤ fR (gs.get r) then topW.getD r.val 0 else 0 := by
  induction gs using List.reverseRecOn with
  | nil => simp [domScore]
  | append_singleton xs g ih =>
    simp only [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
      List.singleton_append, domScore, List.length_reverse, List.length_map, ih]
    have hlen : (xs ++ [g]).length = xs.length + 1 := by simp
    have hsum : (∑ r : Fin (xs ++ [g]).length,
        if fB ((xs ++ [g]).get r) ≤ fR ((xs ++ [g]).get r) then topW.getD r.val 0 else 0) =
      ∑ r : Fin (xs.length + 1),
        if fB ((xs ++ [g]).get ⟨r.val, r.isLt.trans_eq hlen.symm⟩) ≤
            fR ((xs ++ [g]).get ⟨r.val, r.isLt.trans_eq hlen.symm⟩) then topW.getD r.val 0 else 0 :=
      Finset.sum_bij (fun r _ => ⟨r.val, r.isLt.trans_eq hlen⟩) (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun r _ => ⟨⟨r.val, r.isLt.trans_eq hlen.symm⟩, mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
    rw [hsum, Fin.sum_univ_castSucc, add_comm]
    congr 1
    · refine sum_congr rfl fun r _ => ?_
      have hget : (xs ++ [g]).get ⟨r.castSucc.val, r.castSucc.isLt.trans_eq hlen.symm⟩ = xs.get r :=
        by
        simp only [List.get_eq_getElem, Fin.val_castSucc, List.getElem_append_left r.isLt]
      rw [hget]; rfl
    · have hget : (xs ++ [g]).get
          ⟨(Fin.last xs.length).val, (Fin.last xs.length).isLt.trans_eq hlen.symm⟩ = g := by
        simp only [List.get_eq_getElem, Fin.val_last,
          List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
      rw [hget]; rfl


/-- `countLeafSorted` on a grouped leaf stream equals `domPairCount`. -/
lemma countLeafSorted_flatMap_range_eq_domPairCount (topW : List ℤ) (P : ℤ → ℤ → Bool)
    (N : ℕ) (grp : ℕ → List DomPoint)
    (hsub : ∀ id < N, ∀ p ∈ grp id, p.subId = id)
    (hleaf : ∀ id < N, ∀ p ∈ grp id, p.coords = [])
    (hord : ∀ id < N, ∀ (i j : ℕ) (hi : i < (grp id).length) (hj : j < (grp id).length),
      (grp id)[i].isRed = true → (grp id)[j].isRed = false →
        (i < j ↔ P (grp id)[i].acc (grp id)[j].acc = true)) :
    countLeafSorted ((List.range N).flatMap grp) =
      domPairCount topW P ((List.range N).flatMap grp) := by
  let groups : List (ℕ × List DomPoint) := (List.range N).map fun id => (id, grp id)
  have hflat : (List.range N).flatMap grp = groups.flatMap Prod.snd := by
    dsimp only [groups]; rw [List.flatMap_map]
  have hnd_g : (groups.map Prod.fst).Nodup := by
    dsimp only [groups]; rw [List.map_map]
    simpa only [Function.comp_def, List.map_id'] using List.nodup_range (n := N)
  rw [hflat, countLeafSorted_groups groups hnd_g
    (fun g hg p hp => by
      obtain ⟨id, hid, rfl⟩ := List.mem_map.mp hg
      exact hsub id (List.mem_range.mp hid) p hp)]
  rw [← hflat, domPairCount_flatMap_disjoint topW P (List.range N) grp
    (fun i j hi hj hne p hp q hq => by
      have hi' : i < N := by simpa only [List.length_range] using hi
      have hj' : j < N := by simpa only [List.length_range] using hj
      rw [hsub _ (by simpa only [List.getElem_range] using hi') p hp,
        hsub _ (by simpa only [List.getElem_range] using hj') q hq]
      simp only [List.getElem_range]; exact hne)]
  dsimp only [groups]; rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun id hid => ?_)
  have hid' : id < N := List.mem_range.mp hid
  exact redBeforeBlueCount_eq_domPairCount topW P id (grp id) (hsub id hid') (hleaf id hid')
    (hord id hid')



section MultiTapeComplexity

open Turing.MultiTapeTM.ComputableInPolyTime

/-- Encoded bit-length bound for `DomPoint`. -/
lemma length_encDomPoint_le (p : DomPoint) {Bsub Bcoord Bacc D : ℕ}
    (hsub : p.subId.size ≤ Bsub) (hlen : p.coords.length ≤ D)
    (hc : ∀ c ∈ p.coords, c.natAbs.size ≤ Bcoord) (hacc : p.acc.natAbs.size ≤ Bacc) :
    (encDomPoint p).length ≤ 10 * Bsub + 10 * D * (2 * Bcoord + 3) + 10 * Bacc + 30 := by
  have hcs : (encList encIntBin p.coords).length ≤ D * (2 * Bcoord + 3) := by
    have h1 := length_encList_le encIntBin p.coords (b := Bcoord + 1) fun c hcm => by
      rw [length_encIntBin]
      have := hc c hcm
      omega
    exact h1.trans (Nat.mul_le_mul hlen (by omega))
  have hcs' : 2 * (encList encIntBin p.coords).length ≤ 10 * D * (2 * Bcoord + 3) := by nlinarith
  have hbool := encBool_length_le_two p.isRed
  enc_len [encDomPoint_apply, encDomPointFields, length_encNat_eq_size, length_encIntBin]

/-- Encoded bit-length bound for `DomPassParams`. -/
lemma length_encDomPassParams_le (par : DomPassParams) :
    (encDomPassParams par).length ≤
      2 * (encList encIntBin par.topWeights).length + 2 * par.bSub + 2 * par.bCoord +
        par.coordShift.natAbs.size + 10 := by
  enc_len [encDomPassParams_apply, encDomPassParamsFields, length_encIntBin]

private theorem computableInPolyTime_domSortKeyItem :
    ComputableInPolyTime (fun q : DomPassParams × DomPoint => (domSortKey q.1 q.2, q.2))
      (encProd encDomPassParams encDomPoint) (encProd encBits encDomPoint) := by
  polytime [domSortKey]

private theorem computableInPolyTime_hdrItem :
    ComputableInPolyTime
      (fun r : ℕ × (ℕ × ℕ) =>
        (false :: BitString.lowBits r.1 r.2.1, (Sum.inl r.2.2 : Sum ℕ DomPoint)))
      (encProd encUnary (encProd encNat encNat))
      (encProd encBits (encSum encNat encDomPoint)) := by
  polytime

private theorem computableInPolyTime_ptItem :
    ComputableInPolyTime
      (fun r : ℕ × DomPoint =>
        (true :: BitString.lowBits r.1 r.2.subId, (Sum.inr r.2 : Sum ℕ DomPoint)))
      (encProd encUnary encDomPoint) (encProd encBits (encSum encNat encDomPoint)) := by
  polytime

private theorem computableInPolyTime_oneAddBSub :
    ComputableInPolyTime (fun par : DomPassParams => 1 + par.bSub)
      encDomPassParams encNat := by
  polytime

private theorem computableInPolyTime_runLenNext :
    ComputableInPolyTime (fun q : RunLenState × Option DomPoint => runLenNext q.1 q.2)
      (encProd encRunLenState (encOption encDomPoint)) encRunLenState := by
  have h : ComputableInPolyTime
      (fun q : RunLenState × Option DomPoint =>
        Option.elim q.2 (⟨false, 0, 0⟩ : RunLenState) fun p =>
          if q.1.hasCur && (p.subId == q.1.curId) then ⟨true, q.1.curId, q.1.curCnt + 1⟩
          else ⟨true, p.subId, 1⟩)
      (encProd encRunLenState (encOption encDomPoint)) encRunLenState := by
    polytime
  exact h.of_enc_eq fun ⟨_, o⟩ => by cases o <;> rfl

private theorem computableInPolyTime_runLenEmit :
    ComputableInPolyTime (fun q : RunLenState × Option DomPoint => runLenEmit q.1 q.2)
      (encProd encRunLenState (encOption encDomPoint)) (encList (encProd encNat encNat)) := by
  have h : ComputableInPolyTime
      (fun q : RunLenState × Option DomPoint =>
        Option.elim q.2 (if q.1.hasCur then [(q.1.curId, q.1.curCnt)] else []) fun p =>
          if q.1.hasCur && (p.subId == q.1.curId) then []
          else if q.1.hasCur then [(q.1.curId, q.1.curCnt)] else [])
      (encProd encRunLenState (encOption encDomPoint)) (encList (encProd encNat encNat)) := by
    polytime
  exact h.of_enc_eq fun ⟨_, o⟩ => by cases o <;> rfl

private theorem computableInPolyTime_splitNextPair :
    ComputableInPolyTime
      (fun q : (List ℤ × SplitState) × Sum ℕ DomPoint => (q.1.1, splitNext q.1.2 q.2))
      (encProd (encProd (encList encIntBin) encSplitState) (encSum encNat encDomPoint))
      (encProd (encList encIntBin) encSplitState) := by
  have h : ComputableInPolyTime
      (fun q : (List ℤ × SplitState) × Sum ℕ DomPoint =>
        (q.1.1, Sum.elim (fun len => (⟨len, 0⟩ : SplitState))
          (fun _ => ⟨q.1.2.curLen, q.1.2.pos + 1⟩) q.2))
      (encProd (encProd (encList encIntBin) encSplitState) (encSum encNat encDomPoint))
      (encProd (encList encIntBin) encSplitState) := by
    polytime
  exact h.of_enc_eq fun ⟨⟨_, _⟩, x⟩ => by cases x <;> rfl

private theorem computableInPolyTime_splitEmitPair :
    ComputableInPolyTime
      (fun q : (List ℤ × SplitState) × Sum ℕ DomPoint => splitEmit q.1.1 q.1.2 q.2)
      (encProd (encProd (encList encIntBin) encSplitState) (encSum encNat encDomPoint))
      (encList encDomPoint) := by
  let encQ := encProd (encProd (encList encIntBin) encSplitState) (encSum encNat encDomPoint)
  let encR := encProd encQ encDomPoint
  have hmid : ComputableInPolyTime
      (fun r : ((List ℤ × SplitState) × Sum ℕ DomPoint) × DomPoint =>
        decide (r.1.1.2.pos < r.1.1.2.curLen >>> 1)) encR encBool :=
    binary_lt' (by polytime) (binary_shiftRight' (by polytime) (const 1))
  have hle1 : ComputableInPolyTime
      (fun r : ((List ℤ × SplitState) × Sum ℕ DomPoint) × DomPoint =>
        decide (r.1.1.2.curLen ≤ 1)) encR encBool :=
    binary_le' (by polytime) (const 1)
  have hidx : ComputableInPolyTime
      (fun r : ((List ℤ × SplitState) × Sum ℕ DomPoint) × DomPoint =>
        (r.1.1.1, r.2.coords.tail.length)) encR (encProd (encList encIntBin) encUnary) := by
    polytime
  have hwj : ComputableInPolyTime
      (fun r : ((List ℤ × SplitState) × Sum ℕ DomPoint) × DomPoint =>
        r.1.1.1.getD r.2.coords.tail.length 0) encR encIntBin :=
    (listGetD (encA := encIntBin) (encL := encList encIntBin) (0 : ℤ)).comp hidx
  have hisRed : ComputableInPolyTime
      (fun r : ((List ℤ × SplitState) × Sum ℕ DomPoint) × DomPoint => r.2.isRed) encR encBool := by
    polytime
  have hpt1 : ComputableInPolyTime
      (fun r : ((List ℤ × SplitState) × Sum ℕ DomPoint) × DomPoint =>
        (⟨4 * r.2.subId + 1, true, r.2.coords, r.2.acc⟩ : DomPoint)) encR encDomPoint := by
    polytime
  let gR (q : (List ℤ × SplitState) × Sum ℕ DomPoint) (p : DomPoint) : List DomPoint :=
    if p.coords.isEmpty then [⟨4 * p.subId, p.isRed, [], p.acc⟩]
    else if decide (q.1.2.curLen ≤ 1) then []
    else if decide (q.1.2.pos < q.1.2.curLen >>> 1) then
      if p.isRed then
        [⟨4 * p.subId, true, p.coords, p.acc⟩, ⟨4 * p.subId + 3, true, p.coords.tail, p.acc⟩]
      else
        [⟨4 * p.subId, false, p.coords, p.acc⟩, ⟨4 * p.subId + 2, false, p.coords.tail, p.acc⟩]
    else if p.isRed then
      [⟨4 * p.subId + 1, true, p.coords, p.acc⟩,
       ⟨4 * p.subId + 2, true, p.coords.tail, p.acc + q.1.1.getD p.coords.tail.length 0⟩]
    else
      [⟨4 * p.subId + 1, false, p.coords, p.acc⟩, ⟨4 * p.subId + 3, false, p.coords.tail, p.acc⟩]
  have hright : ComputableInPolyTime (fun r => gR r.1 r.2) encR (encList encDomPoint) := by
    refine ((listIsEmpty' encIntBin).comp (by polytime)).ite' (by polytime)
      (hle1.ite' (by polytime)
        (hmid.ite'
          (hisRed.ite' (by polytime) (by polytime))
          (hisRed.ite'
            (hpt1.cons'
              ((encDomPoint_mk_polyTime (by polytime) (by polytime) (by polytime)
                (intBin_add' (by polytime) hwj)).cons' (const [])))
            (by polytime))))
  have h := (ComputableInPolyTime.snd (encProd (encList encIntBin) encSplitState)
      (encSum encNat encDomPoint)).sumElimWithInput (left := fun _ _ => []) (right := gR)
      (const ([] : List DomPoint)) hright
  refine h.of_enc_eq fun ⟨⟨tw, st⟩, x⟩ => congrArg (encList encDomPoint) ?_
  cases x with
  | inl _ => rfl
  | inr p =>
    simp only [Sum.elim_inr, gR, splitEmit]
    cases hc : p.coords with
    | nil => simp
    | cons a rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
        decide_eq_true_eq, Nat.shiftRight_one]

private lemma runLen_step_bounds (st : RunLenState) (x : Option DomPoint) :
    (runLenEmit st x).length ≤ 1 ∧
    (∀ q ∈ runLenEmit st x, q = (st.curId, st.curCnt)) ∧
    ((runLenNext st x).curId = 0 ∨ (runLenNext st x).curId = st.curId ∨
      ∃ p, x = some p ∧ (runLenNext st x).curId = p.subId) ∧
    (runLenNext st x).curCnt ≤ st.curCnt + 1 := by
  cases x with
  | none =>
    dsimp only [runLenEmit, runLenNext]
    split_ifs <;> simp
  | some p =>
    dsimp only [runLenEmit, runLenNext]
    split_ifs <;> simp

private lemma computeRunLengths_go_bounds (xs : List (Option DomPoint)) (st : RunLenState) :
    (computeRunLengths.go st xs).length ≤ xs.length ∧
    (∀ q ∈ computeRunLengths.go st xs,
      (q.1 = 0 ∨ q.1 = st.curId ∨ ∃ p, some p ∈ xs ∧ q.1 = p.subId) ∧
      q.2 ≤ st.curCnt + xs.length) ∧
    ((xs.foldl runLenNext st).curId = 0 ∨ (xs.foldl runLenNext st).curId = st.curId ∨
      ∃ p, some p ∈ xs ∧ (xs.foldl runLenNext st).curId = p.subId) ∧
    (xs.foldl runLenNext st).curCnt ≤ st.curCnt + xs.length := by
  induction xs generalizing st with
  | nil => simp [computeRunLengths.go]
  | cons x xs ih =>
    obtain ⟨heLen, heMem, hnId, hnCnt⟩ := runLen_step_bounds st x
    obtain ⟨hgLen, hgMem, hfId, hfCnt⟩ := ih (runLenNext st x)
    have hlift {v : ℕ} (hv : v = 0 ∨ v = (runLenNext st x).curId ∨
        ∃ p, some p ∈ xs ∧ v = p.subId) :
        v = 0 ∨ v = st.curId ∨ ∃ p, some p ∈ x :: xs ∧ v = p.subId := by
      rcases hv with rfl | rfl | ⟨p, hp, rfl⟩
      · exact Or.inl rfl
      · rcases hnId with h0 | hst | ⟨p, rfl, hp⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl hst)
        · exact Or.inr (Or.inr ⟨p, List.mem_cons_self .., hp⟩)
      · exact Or.inr (Or.inr ⟨p, List.mem_cons_of_mem _ hp, rfl⟩)
    refine ⟨?_, ?_, hlift hfId, by simp only [List.foldl_cons, List.length_cons]; omega⟩
    · simp only [computeRunLengths.go, List.length_append, List.length_cons]
      omega
    · intro q hq
      rw [computeRunLengths.go, List.mem_append] at hq
      rcases hq with h1 | h2
      · rw [heMem q h1]
        exact ⟨Or.inr (Or.inl rfl), by simp⟩
      · obtain ⟨hq1, hq2⟩ := hgMem q h2
        exact ⟨hlift hq1, by simp only [List.length_cons]; omega⟩

private lemma computeRunLengths_bounds (pts : List DomPoint) :
    (computeRunLengths pts).length ≤ pts.length + 1 ∧
      ∀ q ∈ computeRunLengths pts,
        q.1 ≤ listMax (fun p => p.subId) pts ∧ q.2 ≤ pts.length + 1 := by
  obtain ⟨hlen, hmem, _, _⟩ := computeRunLengths_go_bounds (pts.map some ++ [none]) ⟨false, 0, 0⟩
  simp only [List.length_append, List.length_map, List.length_singleton, zero_add] at hlen hmem
  refine ⟨hlen, fun q hq => ?_⟩
  obtain ⟨hq1, hq2⟩ := hmem q hq
  refine ⟨?_, hq2⟩
  rcases hq1 with h0 | h0 | ⟨p, hp, h0⟩
  · rw [h0]; exact Nat.zero_le _
  · rw [h0]; exact Nat.zero_le _
  · rw [h0]
    rcases List.mem_append.mp hp with h1 | h1
    · obtain ⟨r, hr, heq⟩ := List.mem_map.mp h1
      cases heq
      exact le_listMax (f := fun p => p.subId) hr
    · simp at h1

/-- Combined scale parameter bounding parameter, element, and log-list-length sizes in one pass. -/
@[expose] def passScale (par : DomPassParams) (pts : List DomPoint) : ℕ :=
  (encDomPassParams par).length + listMax (fun p => (encDomPoint p).length) pts +
    Nat.size (pts.length + 1) + 1

private lemma subId_size_le_encDomPoint (p : DomPoint) :
    p.subId.size ≤ (encDomPoint p).length := by
  simpa only [length_encNat_eq_size] using encDomPoint_subId_length_le p

private lemma listMax_subId_size_le (pts : List DomPoint) :
    (listMax (fun p => p.subId) pts).size ≤ listMax (fun p => (encDomPoint p).length) pts := by
  induction pts with
  | nil => simp [listMax]
  | cons p xs ih =>
    simp only [listMax, List.map_cons, List.foldr_cons]
    have h1 := subId_size_le_encDomPoint p
    rcases le_total p.subId (List.foldr max 0 (List.map (fun q => q.subId) xs)) with hle | hle
    · rw [Nat.max_eq_right hle]; exact ih.trans (Nat.le_max_right _ _)
    · rw [Nat.max_eq_left hle]; exact h1.trans (Nat.le_max_left _ _)

private lemma encList_domPoint_linearPolyBox {D : ℕ} (hD : 1 ≤ D) :
    (fun pts : List DomPoint => (encList encDomPoint pts).length) ≼
      fun pts => linearPolyBox 0 pts.length
        (listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1)) D :=
  BigOLe.encList_linearPolyBox encDomPoint (BigOLe.refl _)
    ⟨1, fun _ _ hp => by
      have := le_listMax (f := fun r => (encDomPoint r).length) hp
      omega⟩ hD

private theorem computableInO_computeRunLengths_box {ι : Type} {encIn : ι ↪ List Bool}
    {N W : ι → ℕ} {dP : ℕ} {ptsFn : ι → List DomPoint}
    (hpts : ComputableInOWithOutput ptsFn encIn (encList encDomPoint)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dP)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dP))
    (hNsz : (fun x => Nat.size ((ptsFn x).length + 1)) ≼ W)
    (hpts_len : (fun x => (ptsFn x).length) ≼ N)
    (hpts_mem : ∃ c, ∀ x, ∀ p ∈ ptsFn x, (encDomPoint p).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput (fun x => computeRunLengths (ptsFn x)) encIn
      (encList (encProd encNat encNat))
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d) := by
  let encO := encOption encDomPoint
  let lMaxSt (q : RunLenState × List (Option DomPoint)) : ℕ :=
    (encRunLenState q.1).length + listMax (fun o => (encO o).length) q.2 +
      Nat.size (q.2.length + 1)
  have hgo_emit (st : RunLenState) (ys : List (Option DomPoint)) :
      encList (encProd encNat encNat) (computeRunLengths.go st ys) =
        streamEmit (fun r : RunLenState × Option DomPoint => runLenNext r.1 r.2)
          (fun r => encList (encProd encNat encNat) (runLenEmit r.1 r.2)) st ys := by
    induction ys generalizing st with
    | nil => rfl
    | cons x ys ih => simp only [computeRunLengths.go, encList_append, streamEmit, ih]
  have hid_le {st : RunLenState} {xs : List (Option DomPoint)} {v : ℕ}
      (hv : v = 0 ∨ v = st.curId ∨ ∃ p, some p ∈ xs ∧ v = p.subId) :
      v.size ≤ (encRunLenState st).length + listMax (fun o => (encO o).length) xs := by
    rcases hv with rfl | rfl | ⟨p, hp, rfl⟩
    · simp
    · have := encRunLenState_curId_length_le st
      rw [length_encNat_eq_size] at this
      omega
    · have h1 := subId_size_le_encDomPoint p
      have h2 := le_listMax (f := fun o => (encO o).length) hp
      rw [show encO (some p) = _ from rfl, encOption_some, List.length_cons] at h2
      omega
  have hcnt_le (st : RunLenState) (n v : ℕ) (hv : v ≤ st.curCnt + n) :
      v.size ≤ (encRunLenState st).length + Nat.size (n + 1) + 1 := by
    have hq := encRunLenState_curCnt_length_le st
    rw [length_encNat_eq_size] at hq
    have h1 := (Nat.size_le_size hv).trans (Nat.size_add_le_max st.curCnt n)
    have h2 := Nat.size_le_size (by omega : n ≤ n + 1)
    omega
  have hstate_le (q : RunLenState × List (Option DomPoint)) (j : ℕ) (_ : j ≤ q.2.length) :
      (encRunLenState (streamState q.1
        (fun r : RunLenState × Option DomPoint => runLenNext r.1 r.2) q.2 j)).length ≤
      7 * (lMaxSt q + 1) := by
    obtain ⟨_, _, hfId, hfCnt⟩ := computeRunLengths_go_bounds (q.2.take j) q.1
    set s := streamState q.1 (fun r : RunLenState × Option DomPoint => runLenNext r.1 r.2) q.2 j
    have hs_eq : s = (q.2.take j).foldl runLenNext q.1 := rfl
    rw [← hs_eq] at hfId hfCnt
    have htk : listMax (fun o => (encO o).length) (q.2.take j) ≤
        listMax (fun o => (encO o).length) q.2 :=
      listMax_le fun _ hx => le_listMax (f := fun o => (encO o).length) (List.mem_of_mem_take hx)
    have hid := (hid_le hfId).trans (Nat.add_le_add_left htk _)
    have hcnt := hcnt_le q.1 q.2.length s.curCnt (hfCnt.trans (by rw [List.length_take]; omega))
    have hb := encBool_length_le_two s.hasCur
    have hs_len : (encRunLenState s).length ≤ 2 * s.curId.size + s.curCnt.size + 6 := by
      enc_len [encRunLenState_apply, encRunLenStateFields, length_encNat_eq_size]
    dsimp only [lMaxSt]
    omega
  obtain ⟨df, hsf⟩ := ComputableInOWithOutput.streamFold Prod.fst Prod.snd (fun _ => rfl)
    computableInPolyTime_runLenNext computableInPolyTime_runLenEmit (fun q => hgo_emit q.1 q.2)
    (lMax := lMaxSt) (B := fun q => (q.2.length + 1) * (lMaxSt q + 1)) 7 hstate_le
    (fun q j hj => by
      have := le_listMax (f := fun o => (encO o).length) (List.getElem_mem hj)
      dsimp only [encO, lMaxSt] at this ⊢
      omega)
    ⟨12, fun q => by
      obtain ⟨hba, hbb, _, _⟩ := computeRunLengths_go_bounds q.2 q.1
      have hitem : ∀ p ∈ computeRunLengths.go q.1 q.2,
          (encProd encNat encNat p).length ≤ 4 * (lMaxSt q + 1) := fun p hp => by
        obtain ⟨ha, hb⟩ := hbb p hp
        have h1 := hid_le ha
        have h2 := hcnt_le q.1 q.2.length p.2 hb
        enc_len [length_encNat_eq_size, lMaxSt]
      exact (length_encList_le (encProd encNat encNat) _ hitem).trans (by nlinarith)⟩
  obtain ⟨cP, hcP⟩ := hpts_mem
  obtain ⟨dm, hmap⟩ := computableInO_streamMap_box hpts (optionSome encDomPoint) hpts_len ⟨cP, hcP⟩
  have hxs_box := computableInO_append_box hmap
    (computableInO_const_box (encIn := encIn) (encA := encList encO) (N := N) (W := W) 0 [none])
  have hinit_box := computableInO_const_box (encIn := encIn) (encA := encRunLenState)
    (N := N) (W := W) 0 (⟨false, 0, 0⟩ : RunLenState)
  have hopt_mem (x : ι) (o : Option DomPoint) (ho : o ∈ (ptsFn x).map some ++ [none]) :
      (encO o).length ≤ (cP + 2) * (W x + 1) := by
    rcases List.mem_append.mp ho with h1 | h1
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
      have := hcP x p hp
      rw [show encO (some p) = _ from rfl, encOption_some, List.length_cons]
      nlinarith
    · rw [List.mem_singleton.mp h1]
      simp [encO, encOption_none]
  have hxs_len : (fun x => ((ptsFn x).map some ++ [none]).length) ≼ N := by
    simpa only [List.length_append, List.length_map, List.length_singleton] using
      hpts_len.add (BigOLe.const 1 N)
  have hsz_xs : (fun x => Nat.size (((ptsFn x).map some ++ [none]).length + 1)) ≼ W := by
    obtain ⟨cS, hcS⟩ := hNsz
    refine ⟨cS + 2, fun x => ?_⟩
    have h1 := (Nat.size_le_size (by simp : ((ptsFn x).map some ++ [none]).length + 1 ≤
      2 * ((ptsFn x).length + 1))).trans (Nat.size_mul_le 2 ((ptsFn x).length + 1))
    have h2 : (2 : ℕ).size = 2 := by decide
    have h3 := hcS x
    dsimp only at h3 ⊢
    nlinarith
  exact computableInO_streamFold_box hsf hinit_box hxs_box
    (BigOLe.const (encRunLenState ⟨false, 0, 0⟩).length W) hxs_len ⟨cP + 2, hopt_mem⟩
    (((BigOLe.const (encRunLenState ⟨false, 0, 0⟩).length W).add
      (BigOLe.listMax_of_mem_le hopt_mem)).add hsz_xs)

private lemma splitEmit_item_bound (tw : List ℤ) (st : SplitState) (x : Sum ℕ DomPoint) :
    (splitEmit tw st x).length ≤ 2 ∧
    ∀ p ∈ splitEmit tw st x, (encDomPoint p).length ≤
      2 * (encList encIntBin tw).length + 6 * (encSum encNat encDomPoint x).length + 30 := by
  cases x with
  | inl _ => simp [splitEmit]
  | inr pt =>
    have hpt_enc : (encDomPoint pt).length ≤ (encSum encNat encDomPoint (.inr pt)).length := by
      enc_len
    have hsub_pt : pt.subId.size ≤ (encDomPoint pt).length := subId_size_le_encDomPoint pt
    have hacc_pt : pt.acc.natAbs.size + 1 ≤ (encDomPoint pt).length := by
      simpa only [length_encIntBin] using encDomPoint_acc_length_le pt
    have hcs_pt : (encList encIntBin pt.coords).length ≤ (encDomPoint pt).length :=
      encDomPoint_coords_length_le pt
    have h4s (c : ℕ) (hc : c ≤ 3) : (4 * pt.subId + c).size ≤ pt.subId.size + 4 := by
      have h1 := Nat.size_add_le_max (4 * pt.subId) c
      have h2 := Nat.size_mul_le 4 pt.subId
      have h4 : (4 : ℕ).size = 3 := by decide
      have hc3 : c.size ≤ 2 := (Nat.size_le_size hc).trans (by decide)
      omega
    have hrec_bound (s' : ℕ) (r' : Bool) (cs' : List ℤ) (a' : ℤ)
        (hs' : s'.size ≤ pt.subId.size + 4)
        (hcs' : (encList encIntBin cs').length ≤ (encDomPoint pt).length)
        (ha' : a'.natAbs.size + 1 ≤
          (encList encIntBin tw).length + (encDomPoint pt).length + 2) :
        (encDomPoint ⟨s', r', cs', a'⟩).length ≤
          2 * (encList encIntBin tw).length + 6 * (encSum encNat encDomPoint (.inr pt)).length +
            30 := by
      have hb := encBool_length_le_two r'
      have hlen_p : (encDomPoint ⟨s', r', cs', a'⟩).length ≤
          2 * s'.size + 2 * (encList encIntBin cs').length + (a'.natAbs.size + 1) + 7 := by
        enc_len [encDomPoint_apply, encDomPointFields, length_encNat_eq_size, length_encIntBin]
      omega
    have hwj_sz (k : ℕ) : (tw.getD k 0).natAbs.size + 1 ≤ (encList encIntBin tw).length + 1 := by
      rw [List.getD_eq_getElem?_getD]
      cases h : tw[k]? with
      | none => simp
      | some w =>
        have hw := length_le_encList_of_mem encIntBin (List.mem_of_getElem? h)
        rw [length_encIntBin] at hw; simp only [Option.getD_some]; omega
    dsimp only [splitEmit]
    cases hc : pt.coords with
    | nil =>
      refine ⟨by simp, fun p hp => ?_⟩
      rw [List.mem_singleton.mp hp]
      exact hrec_bound _ _ _ _ (by simpa using h4s 0 (by decide)) (by simp) (by omega)
    | cons a rest =>
      have hcs_cons : (encList encIntBin (a :: rest)).length ≤ (encDomPoint pt).length :=
        hc ▸ hcs_pt
      have hrest_le : (encList encIntBin rest).length ≤ (encDomPoint pt).length := by
        rw [encList_cons, List.length_append] at hcs_cons; omega
      split_ifs
      · simp
      all_goals
        refine ⟨by simp, fun p hp => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · first
          | exact hrec_bound _ _ _ _ (by simpa using h4s 0 (by decide)) hcs_cons (by omega)
          | exact hrec_bound _ _ _ _ (h4s 1 (by decide)) hcs_cons (by omega)
        · first
          | exact hrec_bound _ _ _ _ (h4s 2 (by decide)) hrest_le (by omega)
          | exact hrec_bound _ _ _ _ (h4s 3 (by decide)) hrest_le (by omega)
          | (have ha_add := Int.size_natAbs_add_le pt.acc (tw.getD rest.length 0)
             have hw := hwj_sz rest.length
             exact hrec_bound _ _ _ _ (h4s 2 (by decide)) hrest_le (by omega))

private theorem computableInO_runSplitStream_box {ι : Type} {encIn : ι ↪ List Bool}
    {N W : ι → ℕ} {dT dM : ℕ}
    {twFn : ι → List ℤ} {mFn : ι → List (Sum ℕ DomPoint)}
    (htw : ComputableInOWithOutput twFn encIn (encList encIntBin)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dT)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dT))
    (hm : ComputableInOWithOutput mFn encIn (encList (encSum encNat encDomPoint))
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dM)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dM))
    (hNsz : (fun x => Nat.size ((mFn x).length + 1)) ≼ W)
    (htw_len : (fun x => (encList encIntBin (twFn x)).length) ≼ W)
    (hm_len : (fun x => (mFn x).length) ≼ N)
    (hm_mem : ∃ c, ∀ x, ∀ a ∈ mFn x, (encSum encNat encDomPoint a).length ≤ c * (W x + 1)) :
    ∃ d,
      ComputableInOWithOutput (fun x => runSplitStream (twFn x) (mFn x)) encIn (encList encDomPoint)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d) := by
  let encS := encProd (encList encIntBin) encSplitState
  let encI := encSum encNat encDomPoint
  have hgo_emit : ∀ q : (List ℤ × SplitState) × List (Sum ℕ DomPoint),
      encList encDomPoint (runSplitStream.go q.1.1 q.1.2 q.2) =
        streamEmit (fun r : (List ℤ × SplitState) × Sum ℕ DomPoint => (r.1.1, splitNext r.1.2 r.2))
          (fun r => encList encDomPoint (splitEmit r.1.1 r.1.2 r.2)) q.1 q.2 := by
    rintro ⟨⟨tw, st⟩, xs⟩
    induction xs generalizing st with
    | nil => rfl
    | cons x xs ih => simp only [runSplitStream.go, encList_append, streamEmit, ih]
  let lMaxS (q : (List ℤ × SplitState) × List (Sum ℕ DomPoint)) : ℕ :=
    10 * ((encS q.1).length + listMax (fun x => (encI x).length) q.2 +
      Nat.size (q.2.length + 1) + 1)
  have hfold (xs : List (Sum ℕ DomPoint)) (tw : List ℤ) (st : SplitState) :
      (xs.foldl (fun p x => (p.1, splitNext p.2 x)) (tw, st)).1 = tw ∧
      (xs.foldl (fun p x => (p.1, splitNext p.2 x)) (tw, st)).2.curLen.size ≤
        max st.curLen.size (listMax (fun x => (encI x).length) xs) ∧
      (xs.foldl (fun p x => (p.1, splitNext p.2 x)) (tw, st)).2.pos ≤ st.pos + xs.length := by
    induction xs generalizing st with
    | nil => exact ⟨rfl, le_max_left _ _, Nat.le_add_right _ _⟩
    | cons x xs ih =>
      rw [List.foldl_cons, List.length_cons]
      cases x with
      | inl len =>
        obtain ⟨h1a, h1b, h1c⟩ := ih ⟨len, 0⟩
        have hlen_sz : len.size ≤ (encI (.inl len)).length := by
          enc_len [encI, length_encNat_eq_size]
        simp only [splitNext, listMax, List.map_cons, List.foldr_cons] at h1b h1c ⊢
        exact ⟨h1a, by omega, by omega⟩
      | inr p =>
        obtain ⟨h1a, h1b, h1c⟩ := ih ⟨st.curLen, st.pos + 1⟩
        simp only [splitNext, listMax, List.map_cons, List.foldr_cons] at h1b h1c ⊢
        exact ⟨h1a, by omega, by omega⟩
  have hstate_le (q : (List ℤ × SplitState) × List (Sum ℕ DomPoint)) (j : ℕ) (_ : j ≤ q.2.length) :
      (encS (streamState q.1
        (fun r : (List ℤ × SplitState) × Sum ℕ DomPoint => (r.1.1, splitNext r.1.2 r.2))
        q.2 j)).length ≤ 1 * (lMaxS q + 1) := by
    obtain ⟨h1a, h1b, h1c⟩ := hfold (q.2.take j) q.1.1 q.1.2
    set s := streamState q.1
      (fun r : (List ℤ × SplitState) × Sum ℕ DomPoint => (r.1.1, splitNext r.1.2 r.2)) q.2 j
    have hs_eq : s = (q.2.take j).foldl (fun p x => (p.1, splitNext p.2 x)) (q.1.1, q.1.2) := rfl
    rw [← hs_eq] at h1a h1b h1c
    have htk_max : listMax (fun x => (encI x).length) (q.2.take j) ≤
        listMax (fun x => (encI x).length) q.2 :=
      listMax_le fun _ hx => le_listMax (f := fun x => (encI x).length) (List.mem_of_mem_take hx)
    have hcl := encSplitState_curLen_length_le q.1.2
    have hpos := encSplitState_pos_length_le q.1.2
    simp only [length_encNat_eq_size] at hcl hpos
    have hq1_le : (encList encIntBin q.1.1).length + q.1.2.curLen.size + q.1.2.pos.size ≤
        3 * (encS q.1).length := by enc_len [encS]
    have ha := (Nat.size_le_size (h1c.trans (by rw [List.length_take]; omega))).trans
      (Nat.size_add_le_max q.1.2.pos q.2.length)
    have hq2 := Nat.size_le_size (by omega : q.2.length ≤ q.2.length + 1)
    have hs_len : (encS s).length ≤
        2 * (encList encIntBin q.1.1).length + 2 * s.2.curLen.size + s.2.pos.size + 2 := by
      enc_len [encS, encSplitState_apply, encSplitStateFields, length_encNat_eq_size, h1a]
    dsimp only [lMaxS]
    omega
  obtain ⟨df, hsf⟩ := ComputableInOWithOutput.streamFold Prod.fst Prod.snd (fun _ => rfl)
    computableInPolyTime_splitNextPair computableInPolyTime_splitEmitPair hgo_emit
    (lMax := lMaxS) (B := fun q => (q.2.length + 1) * (lMaxS q + 1)) 1 hstate_le
    (fun q j hj => by
      have := le_listMax (f := fun x => (encI x).length) (List.getElem_mem hj)
      dsimp only [encI, lMaxS] at this ⊢
      omega)
    ⟨300, fun q => by
      have htw_le : (encList encIntBin q.1.1).length ≤ (encS q.1).length := by enc_len [encS]
      have hgo_b (xs : List (Sum ℕ DomPoint)) (st : SplitState)
          (hxs : ∀ y ∈ xs, (encI y).length ≤ listMax (fun z => (encI z).length) q.2) :
          (runSplitStream.go q.1.1 st xs).length ≤ 2 * xs.length ∧
          ∀ p ∈ runSplitStream.go q.1.1 st xs, (encDomPoint p).length ≤ 6 * lMaxS q + 30 := by
        induction xs generalizing st with
        | nil => simp [runSplitStream.go]
        | cons x xs ih =>
          obtain ⟨h1a, h1b⟩ := splitEmit_item_bound q.1.1 st x
          obtain ⟨h2a, h2b⟩ := ih (splitNext st x) fun y hy => hxs y (List.mem_cons_of_mem _ hy)
          refine ⟨by rw [runSplitStream.go, List.length_append, List.length_cons]; omega,
            fun p hp => (List.mem_append.mp hp).elim (fun hp1 => ?_) (h2b p)⟩
          have hx_max := hxs x (List.mem_cons_self ..)
          have hp_len := h1b p hp1
          dsimp only [lMaxS, encI] at hx_max ⊢
          omega
      obtain ⟨hba, hbb⟩ := hgo_b q.2 q.1.2 fun y hy => le_listMax (f := fun z => (encI z).length) hy
      exact (length_encList_le encDomPoint _ hbb).trans (by nlinarith)⟩
  obtain ⟨cM, hcM⟩ := hm_mem
  have hinit_box := computableInO_prod_box htw
    (computableInO_const_box (encIn := encIn) (encA := encSplitState) (N := N) (W := W) 0 ⟨0, 0⟩)
  have hinit_len : (fun x => (encS (twFn x, ⟨0, 0⟩)).length) ≼ W :=
    (BigOLe.of_le fun x => by
      have hst0 : (encSplitState ⟨0, 0⟩).length ≤ 6 := by decide
      enc_len [encS]).trans ((htw_len.const_mul 2).add (BigOLe.const 7 W))
  exact computableInO_streamFold_box hsf hinit_box hm hinit_len hm_len ⟨cM, hcM⟩
    (((hinit_len.add (BigOLe.listMax_of_mem_le hcM)).add
      (hNsz.add (BigOLe.const 1 W))).const_mul 10)

private lemma bSub_le_encDomPassParams (par : DomPassParams) :
    par.bSub ≤ (encDomPassParams par).length := by
  have h := encDomPassParams_bSub_length_le par
  simpa only [encUnary_apply, List.length_replicate] using h

private lemma bCoord_le_encDomPassParams (par : DomPassParams) :
    par.bCoord ≤ (encDomPassParams par).length := by
  have h := encDomPassParams_bCoord_length_le par
  simpa only [encUnary_apply, List.length_replicate] using h

private theorem weaken_passScaleBox {β : Type} {encOut : β ↪ List Bool}
    {f : DomPassParams × List DomPoint → β} {d : ℕ}
    (hf : ComputableInOWithOutput f (encProd encDomPassParams (encList encDomPoint)) encOut
      (fun q => linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) d)
      (fun q => linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) d)) :
    ComputableInOWithOutput f (encProd encDomPassParams (encList encDomPoint)) encOut
      (fun q => (q.2.length + 1) * (passScale q.1 q.2) ^ (max d 1))
      (fun q => (q.2.length + 1) * (passScale q.1 q.2) ^ (max d 1)) := by
  let D := max d 1
  have hbound : (fun q : DomPassParams × List DomPoint =>
      linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) d) ≼
      fun q => (q.2.length + 1) * (passScale q.1 q.2) ^ D := by
    refine ⟨2 ^ D + 6, fun q => ?_⟩
    set M := passScale q.1 q.2
    have hM1 : 1 ≤ M := by dsimp only [M, passScale]; omega
    have hlen : (encProd encDomPassParams (encList encDomPoint) q).length ≤
        6 * ((q.2.length + 1) * M) := by
      have hl := length_encList_le encDomPoint q.2 fun p hp =>
        le_listMax (f := fun r => (encDomPoint r).length) hp
      rw [length_encProd]
      dsimp only [M, passScale]
      nlinarith
    have hM_D : M ≤ M ^ D := Nat.le_self_pow (by dsimp only [D]; omega) M
    have hpow : (M + 1) ^ d ≤ 2 ^ D * M ^ D :=
      ((Nat.pow_le_pow_left (by omega : M + 1 ≤ 2 * M) d).trans_eq (Nat.mul_pow 2 M d)).trans
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (le_max_left d 1))
          (Nat.pow_le_pow_right hM1 (le_max_left d 1)))
    have h1 := hlen.trans (Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left _ hM_D))
    have h2 : (q.2.length + 1) * (M + 1) ^ d ≤ 2 ^ D * ((q.2.length + 1) * M ^ D) :=
      (Nat.mul_le_mul_left _ hpow).trans_eq (by ring)
    have h12 := Nat.add_le_add h1 h2
    rw [← Nat.add_mul, Nat.add_comm 6] at h12
    exact h12.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  exact hf.weaken hbound hbound

private theorem computableInO_passParams_box :
    ComputableInOWithOutput (fun q : DomPassParams × List DomPoint => q.1)
      (encProd encDomPassParams (encList encDomPoint)) encDomPassParams
      (fun q => linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) 0)
      (fun q => linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) 0) :=
  (ComputableInOWithOutput.fst encDomPassParams (encList encDomPoint)).weaken
    BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base

private theorem computableInO_bentleySorted_box :
    ∃ d, ComputableInOWithOutput (fun q : DomPassParams × List DomPoint => bentleySorted q.1 q.2)
      (encProd encDomPassParams (encList encDomPoint)) (encList encDomPoint)
      (fun q => linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) d)
      (fun q => linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) d) := by
  let encIn := encProd encDomPassParams (encList encDomPoint)
  let E (q : DomPassParams × List DomPoint) := (encIn q).length
  let N (q : DomPassParams × List DomPoint) := q.2.length
  let W (q : DomPassParams × List DomPoint) := passScale q.1 q.2
  have hpts_box : ComputableInOWithOutput (fun q : DomPassParams × List DomPoint => q.2)
      encIn (encList encDomPoint)
      (fun q => linearPolyBox (E q) (N q) (W q) 0)
      (fun q => linearPolyBox (E q) (N q) (W q) 0) :=
    (ComputableInOWithOutput.snd encDomPassParams (encList encDomPoint)).weaken
      BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  obtain ⟨dk, hkeyed⟩ := computableInO_streamMapWith_box computableInO_passParams_box hpts_box
    computableInPolyTime_domSortKeyItem
    ⟨1, fun q => by dsimp only [passScale]; omega⟩ (BigOLe.refl _)
    ⟨1, fun q p hp => by
      have := le_listMax (f := fun r => (encDomPoint r).length) hp
      dsimp only [passScale]
      omega⟩
  have hb1_pt : ComputableInPolyTime (fun par : DomPassParams => 1 + par.bCoord + par.bSub)
      encDomPassParams encNat := by polytime
  obtain ⟨db1, _, hdb1⟩ := hb1_pt.exists_degree
  have hb1_box := computableInO_comp_polyBox computableInO_passParams_box hdb1.inO
    ⟨1, fun q => by dsimp only [W, passScale]; omega⟩
  have hkey_mem : ∀ q : DomPassParams × List DomPoint,
      ∀ r ∈ q.2.map fun p => (domSortKey q.1 p, p),
        (encProd encBits encDomPoint r).length ≤ 8 * (W q + 1) := by
    intro q r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have hp_le := le_listMax (f := fun r => (encDomPoint r).length) hp
    have h1 := bSub_le_encDomPassParams q.1
    have h2 := bCoord_le_encDomPassParams q.1
    enc_len [domSortKey, length_lowBits, W, passScale]
  obtain ⟨dr, _, hrad⟩ := computableInO_radixSortLSB_box hb1_box hkeyed (BigOLe.refl _)
    ⟨3, fun q => by
      have := bSub_le_encDomPassParams q.1
      have := bCoord_le_encDomPassParams q.1
      dsimp only [W, passScale]
      omega⟩
    (BigOLe.of_le fun q => by simp) ⟨8, hkey_mem⟩
  obtain ⟨ds, hsnd⟩ := computableInO_streamMap_box hrad
    (ComputableInPolyTime.snd encBits encDomPoint)
    (BigOLe.of_le fun q => by rw [(perm_radixSortLSB _ _).length_eq, List.length_map])
    ⟨8, fun q r hr => hkey_mem q r ((perm_radixSortLSB _ _).subset hr)⟩
  exact ⟨ds, hsnd.of_enc_eq fun _ => rfl⟩

private theorem computableInO_passField_box {β : Type} {encB : β ↪ List Bool}
    {f : DomPassParams → β}
    (hf : ComputableInOWithOutput f encDomPassParams encB (fun p => (encDomPassParams p).length)
      (fun p => (encDomPassParams p).length)) :
    ComputableInOWithOutput (fun q : DomPassParams × List DomPoint => f q.1)
      (encProd encDomPassParams (encList encDomPoint)) encB
      (fun q => linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) 0)
      (fun q => linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) 0) :=
  have hw : (fun q : DomPassParams × List DomPoint =>
      (encProd encDomPassParams (encList encDomPoint) q).length +
        (encDomPassParams q.1).length) ≼
      fun q => linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) 0 :=
    ⟨2, fun _ => by enc_len [linearPolyBox]⟩
  (hf.comp (ComputableInOWithOutput.fst encDomPassParams (encList encDomPoint))).weaken hw hw

/-- Native `MultiTapeTM` complexity of one complete `bentleyPass`. -/
theorem computableInO_bentleyPass :
    ∃ d, ComputableInOWithOutput (fun q : DomPassParams × List DomPoint => bentleyPass q.1 q.2)
      (encProd encDomPassParams (encList encDomPoint)) (encList encDomPoint)
      (fun q => (q.2.length + 1) * (passScale q.1 q.2) ^ d)
      (fun q => (q.2.length + 1) * (passScale q.1 q.2) ^ d) := by
  let encSI := encSum encNat encDomPoint
  let W (q : DomPassParams × List DomPoint) := passScale q.1 q.2
  have hbSub_box := computableInO_passField_box encDomPassParams_bSub_inO
  have htw_box := computableInO_passField_box encDomPassParams_topWeights_inO
  obtain ⟨ds, hsorted_box⟩ := computableInO_bentleySorted_box
  have hsorted_perm (q : DomPassParams × List DomPoint) : (bentleySorted q.1 q.2).Perm q.2 := by
    simpa only [bentleySorted, List.map_map, Function.comp_def, List.map_id'] using
      (perm_radixSortLSB (1 + q.1.bCoord + q.1.bSub)
        (q.2.map fun p => (domSortKey q.1 p, p))).map Prod.snd
  have hsorted_mem (q : DomPassParams × List DomPoint) (p : DomPoint)
      (hp : p ∈ bentleySorted q.1 q.2) : (encDomPoint p).length ≤ 1 * (W q + 1) := by
    have := le_listMax (f := fun r => (encDomPoint r).length) ((hsorted_perm q).subset hp)
    dsimp only [W, passScale]
    omega
  have hrls_b (q : DomPassParams × List DomPoint) :
      (computeRunLengths (bentleySorted q.1 q.2)).length ≤ q.2.length + 1 ∧
      ∀ r ∈ computeRunLengths (bentleySorted q.1 q.2),
        r.1 ≤ listMax (fun p => p.subId) (bentleySorted q.1 q.2) ∧ r.2 ≤ q.2.length + 1 := by
    simpa only [(hsorted_perm q).length_eq] using computeRunLengths_bounds (bentleySorted q.1 q.2)
  obtain ⟨drl, hrls_box⟩ := computableInO_computeRunLengths_box hsorted_box
    ⟨1, fun q => by
      dsimp only [W, passScale]
      rw [(hsorted_perm q).length_eq]
      omega⟩
    (BigOLe.of_le fun q => (hsorted_perm q).length_eq.le) ⟨1, hsorted_mem⟩
  have hrls_mem (q : DomPassParams × List DomPoint) (r : ℕ × ℕ)
      (hr : r ∈ computeRunLengths (bentleySorted q.1 q.2)) :
      (encProd encNat encNat r).length ≤ 4 * (W q + 1) := by
    have hr' := (hrls_b q).2 r hr
    have h1 := ((Nat.size_le_size hr'.1).trans
      (listMax_subId_size_le (bentleySorted q.1 q.2))).trans
      (listMax_le fun p hp => le_listMax (f := fun s => (encDomPoint s).length)
        ((hsorted_perm q).subset hp))
    have h2 := Nat.size_le_size hr'.2
    enc_len [length_encNat_eq_size, W, passScale]
  have hpar_le (q : DomPassParams × List DomPoint) : (encDomPassParams q.1).length ≤ W q :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hbSub_W : (fun q : DomPassParams × List DomPoint => (encUnary q.1.bSub).length) ≼ W :=
    BigOLe.of_le fun q => (encDomPassParams_bSub_length_le q.1).trans (hpar_le q)
  obtain ⟨dhdr, hhdr_box⟩ := computableInO_streamMapWith_box hbSub_box hrls_box
    computableInPolyTime_hdrItem hbSub_W
    ⟨1, fun q => by simpa only [one_mul] using (hrls_b q).1⟩ ⟨4, hrls_mem⟩
  obtain ⟨dpt, hpt_box⟩ := computableInO_streamMapWith_box hbSub_box hsorted_box
    computableInPolyTime_ptItem hbSub_W (BigOLe.of_le fun q => (hsorted_perm q).length_eq.le)
    ⟨1, hsorted_mem⟩
  let items (q : DomPassParams × List DomPoint) : List (List Bool × Sum ℕ DomPoint) :=
    ((computeRunLengths (bentleySorted q.1 q.2)).map fun r : ℕ × ℕ =>
        (false :: BitString.lowBits q.1.bSub r.1, Sum.inl r.2)) ++
      ((bentleySorted q.1 q.2).map fun p : DomPoint =>
        (true :: BitString.lowBits q.1.bSub p.subId, Sum.inr p))
  obtain ⟨db2, _, hdb2⟩ := computableInPolyTime_oneAddBSub.exists_degree
  have hb2_box := computableInO_comp_polyBox computableInO_passParams_box hdb2.inO
    ((BigOLe.of_le hpar_le).add (BigOLe.const 1 W))
  have hitem_mem : ∀ q x, x ∈ items q → (encProd encBits encSI x).length ≤ 10 * (W q + 1) := by
    intro q x hx
    have hb := bSub_le_encDomPassParams q.1
    rcases List.mem_append.mp hx with h1 | h2
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h1
      have hr2 := Nat.size_le_size ((hrls_b q).2 r hr).2
      enc_len [encSI, length_lowBits, length_encNat_eq_size, W, passScale]
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
      have hp_le := hsorted_mem q p hp
      dsimp only [W, passScale] at hp_le
      enc_len [encSI, length_lowBits, W, passScale]
  have hitems_len_le (q : DomPassParams × List DomPoint) :
      (items q).length ≤ 2 * (q.2.length + 1) := by
    have h := (hrls_b q).1
    simp only [items, List.length_append, List.length_map, (hsorted_perm q).length_eq]
    omega
  obtain ⟨dr2, _, hrad2_box⟩ := computableInO_radixSortLSB_box hb2_box
    (computableInO_append_box hhdr_box hpt_box) (BigOLe.refl _)
    ((BigOLe.const 1 W).add
      (BigOLe.of_le fun q => (bSub_le_encDomPassParams q.1).trans (hpar_le q)))
    ⟨2, hitems_len_le⟩ ⟨10, hitem_mem⟩
  obtain ⟨dm2, hmerged_box⟩ := computableInO_streamMap_box hrad2_box
    (ComputableInPolyTime.snd encBits encSI)
    (BigOLe.of_le (fun q => (perm_radixSortLSB _ _).length_eq.le) |>.trans ⟨2, hitems_len_le⟩)
    ⟨10, fun q x hx => hitem_mem q x ((perm_radixSortLSB _ _).subset hx)⟩
  have hmlen (q : DomPassParams × List DomPoint) :
      ((radixSortLSB (1 + q.1.bSub) (items q)).map fun p => p.2).length ≤ 2 * (q.2.length + 1) := by
    simpa only [List.length_map, (perm_radixSortLSB _ _).length_eq] using hitems_len_le q
  obtain ⟨dfin, hfinal_box⟩ := computableInO_runSplitStream_box htw_box hmerged_box
    ⟨3, fun q => by
      have hml := hmlen q
      have h1 := (Nat.size_le_size (by omega :
        ((radixSortLSB (1 + q.1.bSub) (items q)).map fun p => p.2).length + 1 ≤
          4 * (q.2.length + 1))).trans (Nat.size_mul_le 4 (q.2.length + 1))
      have h4 : (4 : ℕ).size = 3 := by decide
      dsimp only [Function.comp_apply, W, passScale, items] at h1 ⊢
      omega⟩
    (BigOLe.of_le fun q => (encDomPassParams_topWeights_length_le q.1).trans (hpar_le q))
    ⟨2, hmlen⟩
    ⟨10, fun q x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have h1 := hitem_mem q y ((perm_radixSortLSB _ _).subset hy)
      have h2 := length_encProd encBits encSI y
      dsimp only [encSI, W] at h1 h2
      omega⟩
  exact ⟨max dfin 1, weaken_passScaleBox (hfinal_box.of_enc_eq fun _ => rfl)⟩

private lemma leafTally_total_size_le {st : LeafTallyState} {len v : ℕ}
    (hv : v ≤ st.total + len * (st.seenRed + len)) :
    v.size ≤ 2 * (encLeafTallyState st).length + 3 * Nat.size (len + 1) + 4 := by
  have hsr := encLeafTallyState_seenRed_length_le st
  have htot := encLeafTallyState_total_length_le st
  simp only [length_encNat_eq_size] at hsr htot
  have ha1 := (Nat.size_le_size hv).trans (Nat.size_add_le_max _ _)
  have hm1 := Nat.size_mul_le len (st.seenRed + len)
  have ha2 := Nat.size_add_le_max st.seenRed len
  have hlen := Nat.size_le_size (by omega : len ≤ len + 1)
  omega

/-- Native `MultiTapeTM` complexity of `countLeafSorted` via
`ComputableInOWithOutput.streamFold_pair_final`.
-/
theorem computableInO_countLeafSorted :
    ∃ d, ComputableInOWithOutput countLeafSorted (encList encDomPoint) encNat
      (fun pts => (pts.length + 1) *
        (listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1) + 1) ^ d)
      (fun pts => (pts.length + 1) *
        (listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1) + 1) ^ d) := by
  have hnext : ComputableInPolyTime (fun q : LeafTallyState × DomPoint => leafTallyStep q.1 q.2)
      (encProd encLeafTallyState encDomPoint) encLeafTallyState := by
    polytime [leafTallyStep]
  have hfinish : ComputableInPolyTime LeafTallyState.total encLeafTallyState encNat := by
    polytime
  have hfold (xs : List DomPoint) (st : LeafTallyState) :
      let f := xs.foldl leafTallyStep st
      f.curId.size ≤ max st.curId.size (listMax (fun p => (encDomPoint p).length) xs) ∧
      f.seenRed ≤ st.seenRed + xs.length ∧
      f.total ≤ st.total + xs.length * (st.seenRed + xs.length) := by
    induction xs generalizing st with
    | nil => simp
    | cons p xs ih =>
      rw [List.foldl_cons, List.length_cons]
      have hp_sz := subId_size_le_encDomPoint p
      dsimp only [leafTallyStep]
      set seen := if st.hasCur && (p.subId == st.curId) then st.seenRed else 0
      have hseen : seen ≤ st.seenRed := by
        dsimp only [seen]
        split_ifs <;> omega
      set st' : LeafTallyState :=
        if p.isRed then ⟨true, p.subId, seen + 1, st.total⟩
        else ⟨true, p.subId, seen, st.total + seen⟩
      have hst'_id : st'.curId = p.subId := by
        dsimp only [st']
        cases p.isRed <;> rfl
      have hst'_sr : st'.seenRed ≤ st.seenRed + 1 := by
        dsimp only [st']
        cases p.isRed <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      have hst'_tot : st'.total + xs.length * (st'.seenRed + xs.length) ≤
          st.total + (xs.length + 1) * (st.seenRed + (xs.length + 1)) := by
        dsimp only [st']
        cases p.isRed <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> nlinarith
      obtain ⟨h1, h2, h3⟩ := ih st'
      rw [hst'_id] at h1
      simp only [listMax, List.map_cons, List.foldr_cons] at h1 ⊢
      exact ⟨by omega, by omega, by omega⟩
  let lMaxL (q : LeafTallyState × List DomPoint) : ℕ :=
    14 * ((encLeafTallyState q.1).length + listMax (fun p => (encDomPoint p).length) q.2 +
      Nat.size (q.2.length + 1) + 1)
  have hstate_le (q : LeafTallyState × List DomPoint) (j : ℕ) (_ : j ≤ q.2.length) :
      (encLeafTallyState (streamState q.1 (fun r => leafTallyStep r.1 r.2) q.2 j)).length ≤
      lMaxL q := by
    obtain ⟨h1a, h1b, h1c⟩ := hfold (q.2.take j) q.1
    set s := streamState q.1 (fun r => leafTallyStep r.1 r.2) q.2 j
    have hs_eq : s = (q.2.take j).foldl leafTallyStep q.1 := rfl
    rw [← hs_eq] at h1a h1b h1c
    have htk_max : listMax (fun p => (encDomPoint p).length) (q.2.take j) ≤
        listMax (fun p => (encDomPoint p).length) q.2 :=
      listMax_le fun _ hx => le_listMax (f := fun p => (encDomPoint p).length)
        (List.mem_of_mem_take hx)
    have htk_len : (q.2.take j).length ≤ q.2.length := by
      rw [List.length_take]
      exact Nat.min_le_right _ _
    have hst_id := encLeafTallyState_curId_length_le q.1
    have hst_sr := encLeafTallyState_seenRed_length_le q.1
    simp only [length_encNat_eq_size] at hst_id hst_sr
    have hq2_sz := Nat.size_le_size (by omega : q.2.length ≤ q.2.length + 1)
    have hsr_sz : s.seenRed.size ≤ (encLeafTallyState q.1).length + Nat.size (q.2.length + 1) + 1 :=
      ((Nat.size_le_size (h1b.trans (by omega))).trans
        (Nat.size_add_le_max q.1.seenRed q.2.length)).trans (by omega)
    have htot_sz := leafTally_total_size_le
      (h1c.trans (Nat.add_le_add_left (Nat.mul_le_mul htk_len (by omega)) _))
    have hb := encBool_length_le_two s.hasCur
    have hs_len : (encLeafTallyState s).length ≤
        2 * s.curId.size + 2 * s.seenRed.size + s.total.size + 7 := by
      enc_len [encLeafTallyState_apply, encLeafTallyStateFields, length_encNat_eq_size]
    dsimp only [lMaxL]
    omega
  obtain ⟨D, hsf⟩ :=
    ComputableInOWithOutput.streamFold_pair_final hnext hfinish (lMax := lMaxL) hstate_le
    fun q j hj => by
      have := le_listMax (f := fun p => (encDomPoint p).length) (List.getElem_mem hj)
      dsimp only [lMaxL]
      omega
  let s₀ : LeafTallyState := ⟨false, 0, 0, 0⟩
  let W (pts : List DomPoint) :=
    listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1)
  let D' := max D 1
  have hcomp := (hsf.comp (computableInO_pair_const_id (encS := encLeafTallyState) s₀)).of_enc_eq
    (f := countLeafSorted) fun _ => rfl
  have hlen := encList_domPoint_linearPolyBox (le_max_right D 1)
  have hlmax : (fun pts => lMaxL (s₀, pts) + 1) ≼ W :=
    ⟨200, fun pts => by
      have hst0 : (encLeafTallyState s₀).length ≤ 12 := by decide
      dsimp only [lMaxL, W]
      omega⟩
  exact ⟨D', hcomp.weaken
    (by simpa only [linearPolyBox, zero_add] using
      hlen.add (BigOLe.mul_pow_linearPolyBox ⟨1, fun _ => by omega⟩ hlmax (le_max_left D 1)))
    (by simpa only [linearPolyBox, zero_add] using
      hlen.add (BigOLe.pow_linearPolyBox hlmax (le_max_left D 1)))⟩

end MultiTapeComplexity

/-! ### Non-Vacuity & Boundary Witnesses -/

section Witnesses

-- Positive 2D instance with negative coordinates, coordinate ties, and a negative weight:
-- verifies `BentleyInv`, exact `domPairCount` preservation through `R = 4` passes, and leaf
-- termination (`coords = []`).
private example :
    let par : DomPassParams :=
      { topWeights := [-2, 5], bSub := 6, bCoord := 4, coordShift := 4 }
    let pts : List DomPoint :=
      [ ⟨0, true,  [1, -2], 0⟩,
        ⟨0, true,  [-1, 2], 2⟩,
        ⟨0, false, [-1, -2], 3⟩,
        ⟨0, false, [1, 0], 1⟩ ]
    let P (s t : ℤ) : Bool := decide (t ≤ s)
    BentleyInv par 4 20 2 0 pts ∧
    domPairCount par.topWeights P ((bentleyPass par)^[4] pts) = 3 ∧
    (∀ p ∈ (bentleyPass par)^[4] pts, p.coords = []) := by
  intro par pts P
  have hinv : BentleyInv par 4 20 2 0 pts := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  have h := bentleyPass_iterate_spec par P 4 20 2 (by decide) pts hinv 4 le_rfl
  refine ⟨hinv, by rw [h.1]; decide, fun p hp => ?_⟩
  have hsub := h.2.1.hsub p hp
  have hbud := h.2.1.hbud p.subId hsub p (List.mem_filter.mpr ⟨hp, beq_self_eq_true _⟩)
  rcases hbud with h0 | hle
  · exact List.eq_nil_of_length_eq_zero h0
  · exact List.eq_nil_of_length_eq_zero (by omega)

-- Boundary witness at `R = 1`, `bSub = 0` (`4 ^ (1 - 1) = 1 ≤ 2 ^ 0`) with negative `coordShift`:
-- verifies exactness when `bSub = 0` is tight and `coordShift < 0` (no `hshift` restriction).
private example :
    let par : DomPassParams := { topWeights := [4], bSub := 0, bCoord := 2, coordShift := -2 }
    let pts : List DomPoint := [⟨0, true, [], 5⟩, ⟨0, false, [], 4⟩]
    let P (s t : ℤ) : Bool := decide (t ≤ s)
    domPairCount par.topWeights P ((bentleyPass par)^[1] pts) = 1 := by
  intro par pts P
  have h := bentleyPass_iterate_spec par P 1 10 0 (by decide) pts
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide) 1 le_rfl
  rw [h.1]
  decide

-- Non-leaf witness with negative `coordShift = -10` on positive coordinates `[10, 13]` and
-- `bCoord = 2`: verifies `bentleyPass_iterate_spec` holds without any sign/range bound on
-- `coordShift` itself.
private example :
    let par : DomPassParams := { topWeights := [3], bSub := 4, bCoord := 2, coordShift := -10 }
    let pts : List DomPoint := [⟨0, true, [12], 0⟩, ⟨0, false, [10], 3⟩, ⟨0, false, [13], 3⟩]
    let P (s t : ℤ) : Bool := decide (t ≤ s)
    domPairCount par.topWeights P ((bentleyPass par)^[3] pts) = 1 := by
  intro par pts P
  have h := bentleyPass_iterate_spec par P 3 10 1 (by decide) pts
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide) 3 le_rfl
  rw [h.1]
  decide

-- Negative witness: mixed `coords.length` within the same `subId` violates `BentleyInv`.
private example :
    let par : DomPassParams := { topWeights := [3, 5], bSub := 6, bCoord := 4, coordShift := 4 }
    ¬ BentleyInv par 4 20 2 0 [⟨0, true, [2], 0⟩, ⟨0, false, [1, 1], 0⟩] := by
  intro par h
  have := h.hunif ⟨0, true, [2], 0⟩ (by simp) ⟨0, false, [1, 1], 0⟩ (by simp) rfl
  simp at this

-- Leaf tally witness across two groups exercising `countLeafSorted_flatMap_range_eq_domPairCount`.
private example :
    let P (s t : ℤ) : Bool := decide (t ≤ s)
    let grp : ℕ → List DomPoint := fun id =>
      if id == 0 then [⟨0, true, [], 5⟩, ⟨0, false, [], 4⟩, ⟨0, true, [], 1⟩]
      else if id == 1 then [⟨1, true, [], 6⟩, ⟨1, false, [], 6⟩]
      else []
    countLeafSorted ((List.range 2).flatMap grp) =
      domPairCount [3, 5] P ((List.range 2).flatMap grp) ∧
    countLeafSorted ((List.range 2).flatMap grp) = 2 := by
  intro P grp
  have h := countLeafSorted_flatMap_range_eq_domPairCount [3, 5] P 2 grp
    (by decide) (by decide) (by
      intro id hid i j hi hj hri hbj
      rcases (by omega : id = 0 ∨ id = 1) with rfl | rfl
      · have h3 : i < 3 ∧ j < 3 := by
          simp [grp] at hi hj
          omega
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
          simp [grp, P] at hri hbj ⊢
      · have h2 : i < 2 ∧ j < 2 := by
          simp [grp] at hi hj
          omega
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
          simp [grp, P] at hri hbj ⊢)
  exact ⟨h, by rw [h]; decide⟩

end Witnesses

end Cslib.Algorithms.BentleyDominance
