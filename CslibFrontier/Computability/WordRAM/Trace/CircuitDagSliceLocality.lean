/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmentedDensity
import all CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmented
import all CslibFrontier.Computability.Circuit.Boolean.CircuitDag
import all CslibFrontier.Computability.WordRAM.Trace.CircuitDagWireClock
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph

import all CslibFrontier.Computability.WordRAM.Trace.BatcherDescriptor

/-!
# Advice-slice locality for `augmentedDagSlice`

In `augmentedDagSlice`, only the single advice-substitution node `subIdx = augmentedDagAdviceSubIdx`
depends on the advice slice `(base, addrsSlice, valsSlice)`. Every node's cache `(size, outputCount,
arity)` and `allGates` flag are identical across all slices, and the two constant gates of `subIdx`
never escape `atc = buildAdviceTraceCheckSlice` (since `atc` has `AllGatesTrue`).

This module provides two `O(d_adv)` binary-tree descent helpers over `(D, K)`:
* `adviceGateSliceRange`: given a contiguous gate window `[gLo, gLo + cnt)`, computes a contiguous
  advice slice `(base, len)` with `len ≤ 2 * cnt + 2` on which `gateDesc` agrees identically with
  the full `augmentedDag` at every `g ∈ [gLo, gLo + cnt)`.
* `adviceLinkSliceRange`: given a contiguous consumer window `[kLo, kLo + cnt)`, computes a
  contiguous advice slice `(base, len)` with `len ≤ 2 * cnt + 4` on which `pairWordsWith` (at
  `budget = 4`, `rem ≥ augRemBound`) agrees identically with the full `augmentedDag` at every
  `k ∈ [kLo, kLo + cnt)`.

Furthermore, `outDesc` and `terminalPortWith` (for every wire `w` in the circuit!) agree identically
with the full `augmentedDag` on **any** advice slice, including the empty slice `(0, [], [])`,
whenever `2 ≤ t`.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open PairSweep.DescriptorRelocation (comparator)

open Circuits Circuits.Boolean Circuits.Boolean.WireExpr Circuits.Boolean.Dag
open BitonicSort (arity arity_eq_two_pow sortTraceSize)
open Jobs PublicCount
open Circuit (argSlots)

private theorem dagRelabel_mk (f : ℕ → ℕ) (op : Circuits.Boolean.Op) (args : List ℕ) :
    dagRelabel f (op, args) = (op, args.map f) := rfl

/-! ### Section 1: `O(d_adv)` slice-range queries over `(D, K)` -/

/-- Project one child of a composition. -/
def compChild? (D : AugDag) (pick : ℕ × ℕ → ℕ) (i : ℕ) : Option ℕ :=
  match D.nodes[i]? with
  | some (.comp _ a b) => some (pick (a, b))
  | _ => none

/-- Extract both children of a parallel node. -/
def parallelChildren? (D : AugDag) (i : ℕ) : Option (ℕ × ℕ) :=
  match D.nodes[i]? with
  | some (.parallel _ _ l r) => some (l, r)
  | _ => none

/-- The two half-sorters are the parallel children under three compositions. -/
def sortTraceChildren (D : AugDag) (node : ℕ) : Option (ℕ × ℕ) := do
  let inner ← compChild? D Prod.snd node
  let hs ← compChild? D Prod.snd inner
  let par ← compChild? D Prod.snd hs
  parallelChildren? D par

/-- Follow the advice check to the sorter at the head of its trace check. -/
def sortTraceOfAtc (D : AugDag) (atc : ℕ) : Option ℕ := do
  let tc ← compChild? D Prod.fst atc
  let mid ← compChild? D Prod.snd tc
  let srt ← compChild? D Prod.snd mid
  compChild? D Prod.snd srt

/-- The two children lie under a parallel node reached by following the three
input edges of the compositions above it. -/
theorem sortTraceChildren_path {D : AugDag} {node l r : ℕ}
    (h : sortTraceChildren D node = some (l, r)) :
    ∃ i j k, compChild? D Prod.snd node = some i ∧ compChild? D Prod.snd i = some j ∧
      compChild? D Prod.snd j = some k ∧ ∃ n m, D.nodes[k]? = some (.parallel n m l r) := by
  obtain ⟨i, hi, hj⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨k, hk, hpar⟩ := Option.bind_eq_some_iff.mp hk
  refine ⟨i, j, k, hi, hj, hk, ?_⟩
  unfold parallelChildren? at hpar
  grind only

/-- Count the leaves whose starting position precedes a cut in the flattened tree.
The two uses measure subtrees by gate count and by argument count, respectively. -/
def countSortLeaves (children : ℕ → Option (ℕ × ℕ)) (weight : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, _, cut => if cut = 0 then 0 else 1
  | d + 2, node, cut =>
    match children node with
    | none => 0
    | some (l, r) =>
      if cut ≤ weight l then countSortLeaves children weight (d + 1) l cut
      else if cut ≤ weight l + weight r then
        2 ^ d + countSortLeaves children weight (d + 1) r (cut - weight l)
      else 2 ^ (d + 1)

/-- Count leaves whose starting gate index is less than the cut. -/
abbrev findLeafForGate (D : AugDag) (K : DagCache) : ℕ → ℕ → ℕ → ℕ :=
  countSortLeaves (sortTraceChildren D) K.size

/-- Count leaves whose starting argument slot is less than the cut. -/
abbrev findLeafForArg (D : AugDag) (K : DagCache) : ℕ → ℕ → ℕ → ℕ :=
  countSortLeaves (sortTraceChildren D) K.arity

/-- Convert a window of positions to advice rows. The offset skips the fixed
prefix. For links, the predecessor query needs one more leaf of lookback. -/
def adviceSliceRange (D : AugDag) (leaves : ℕ → ℕ → ℕ → ℕ)
    (off back subIdx adviceLen t lo cnt : ℕ) : ℕ × ℕ :=
  let d := Nat.clog 2 (adviceLen + t)
  let Z := 2 ^ d - (adviceLen + t)
  let st := (sortTraceOfAtc D (subIdx + 12 + 39 * d)).getD 0
  let qLo := leaves d st (lo - off + 1) - back
  let qHi := leaves d st (lo + cnt - off)
  let base := min adviceLen (2 * qLo - Z)
  let hiRow := min adviceLen (2 * qHi - Z)
  (base, hiRow - base)

/-- Advice slice for the gate window starting at the given gate index. -/
def adviceGateSliceRange (D : AugDag) (K : DagCache) (subIdx adviceLen t gLo cnt : ℕ) : ℕ × ℕ :=
  adviceSliceRange D (findLeafForGate D K) (K.size (subIdx - 3) + 2) 1 subIdx adviceLen t gLo cnt

/-- Advice slice for the consumer window starting at the given argument index. -/
def adviceLinkSliceRange (D : AugDag) (K : DagCache) (subIdx adviceLen t kLo cnt : ℕ) : ℕ × ℕ :=
  adviceSliceRange D (findLeafForArg D K) (K.arity (subIdx - 3)) 2 subIdx adviceLen t kLo cnt

/-! ### Section 2: `listPrevIdx` locality, structural equality, and substitution locality -/

/-- Only the two constant wires can change across slices. A changed argument
cannot affect the last occurrence if both constants occur again in common slots
before the cutoff. The trailing outputs are identical. -/
private theorem listPrevIdx_eq_of_common_hits {xs ys outs₁ outs₂ : List ℕ} {w₀ w k : ℕ}
    (hlen : xs.length = ys.length) (hout : outs₁ = outs₂)
    (diff : ∀ j : ℕ, xs[j]? ≠ ys[j]? →
      (xs[j]? = some w₀ ∨ xs[j]? = some (w₀ + 1)) ∧
      (ys[j]? = some w₀ ∨ ys[j]? = some (w₀ + 1)))
    (hit : ∀ j, j < k → xs[j]? ≠ ys[j]? → ∀ b : Bool,
      ∃ i, j ≤ i ∧ i < k ∧ xs[i]? = some (w₀ + if b then 1 else 0) ∧
        ys[i]? = some (w₀ + if b then 1 else 0)) :
    listPrevIdx (xs ++ outs₁) (· == w) k = listPrevIdx (ys ++ outs₂) (· == w) k := by
  apply eq_of_exists_mem_ge_iff
  intro a
  rw [exists_mem_listPrevIdx_append_iff, exists_mem_listPrevIdx_append_iff, hlen, hout]
  refine or_congr ?_ Iff.rfl
  rw [exists_mem_listPrevIdx_iff, exists_mem_listPrevIdx_iff]
  simp only [beq_iff_eq, exists_eq_right]
  have common (j : ℕ) (hj : j < k) (hw : xs[j]? = some w ∨ ys[j]? = some w) :
      ∃ i, j ≤ i ∧ i < k ∧ xs[i]? = some w ∧ ys[i]? = some w := by
    by_cases h : xs[j]? = ys[j]?
    · rw [h, or_self] at hw
      exact ⟨j, le_rfl, hj, h.trans hw, hw⟩
    have hconst : w = w₀ ∨ w = w₀ + 1 := by
      obtain ⟨hx, hy⟩ := diff j h
      rcases hw with hx' | hy'
      · simpa [hx'] using hx
      · simpa [hy'] using hy
    rcases hconst with rfl | rfl
    · simpa using hit j hj h false
    · simpa using hit j hj h true
  constructor
  · rintro ⟨j, haj, hj, hw⟩
    obtain ⟨i, hji, hi, _, hy⟩ := common j (by omega) (.inl hw)
    exact ⟨i, haj.trans hji, lt_min hi (List.getElem?_eq_some_iff.mp hy).1, hy⟩
  · rintro ⟨j, haj, hj, hw⟩
    obtain ⟨i, hji, hi, hx, _⟩ := common j (by omega) (.inr hw)
    exact ⟨i, haj.trans hji, lt_min hi (List.getElem?_eq_some_iff.mp hx).1, hx⟩

private theorem table_eq_of_subst_diff {α : Type} {D₁ D₂ : AugDag}
    (step : AugNode → (ℕ → α) → α) (junk : α)
    {subIdx inp mid : ℕ} {ρ₁ ρ₂ : SubstExpr}
    (hlen : D₁.nodes.length = D₂.nodes.length)
    (hne : ∀ i, i ≠ subIdx → D₁.nodes[i]? = D₂.nodes[i]?)
    (hs₁ : D₁.nodes[subIdx]? = some (.subst inp mid ρ₁))
    (hs₂ : D₂.nodes[subIdx]? = some (.subst inp mid ρ₂))
    (hstepSub : ∀ get, step (.subst inp mid ρ₁) get = step (.subst inp mid ρ₂) get) :
    D₁.table step junk = D₂.table step junk := by
  rw [Dag.table_eq_map, Dag.table_eq_map, hlen]
  congr 1
  funext i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    conv_lhs => rw [Dag.fold]
    conv_rhs => rw [Dag.fold]
    have children : (fun j => if _h : j < i then D₁.fold step junk j else junk) =
        (fun j => if _h : j < i then D₂.fold step junk j else junk) := by
      funext j
      split_ifs with hj
      · exact ih j hj
      · rfl
    rw [children]
    by_cases hi : i = subIdx
    · subst i
      rw [hs₁, hs₂]
      exact hstepSub _
    · rw [hne i hi]

/-- Two DAGs that agree on all nodes except `subIdx` (where both hold `.subst inp mid _`)
have identical `cache` and `allGates`. -/
theorem cache_allGates_eq_of_subst_diff {D₁ D₂ : AugDag}
    {subIdx inp mid : ℕ} {ρ₁ ρ₂ : SubstExpr}
    (hlen : D₁.nodes.length = D₂.nodes.length)
    (hne : ∀ i, i ≠ subIdx → D₁.nodes[i]? = D₂.nodes[i]?)
    (hs₁ : D₁.nodes[subIdx]? = some (.subst inp mid ρ₁))
    (hs₂ : D₂.nodes[subIdx]? = some (.subst inp mid ρ₂)) :
    D₁.cache = D₂.cache ∧ D₁.allGates = D₂.allGates := by
  refine ⟨?_, ?_⟩
  · unfold Dag.cache
    rw [table_eq_of_subst_diff DagNode.sizeStepFast 0 hlen hne hs₁ hs₂ (fun _ => rfl),
      table_eq_of_subst_diff DagNode.outputsStepFast 0 hlen hne hs₁ hs₂ (fun _ => rfl),
      table_eq_of_subst_diff DagNode.aritySumStepFast 0 hlen hne hs₁ hs₂ (fun _ => rfl)]
  · exact table_eq_of_subst_diff DagNode.allGatesStep false hlen hne hs₁ hs₂ (fun _ => rfl)

private theorem recordExpr_inl_div (d a w o p : ℕ)
    (he : (DagWires.recordExpr d a w).eval o = .inl p) :
    let RW := (a + d) + ((a + (w + w)) + 1)
    let raw := (a + w) + 1
    p / raw = o / RW := by
  dsimp only
  set RW := (a + d) + ((a + (w + w)) + 1)
  set raw := (a + w) + 1
  have hRW : 0 < RW := by omega
  have hraw : 0 < raw := by omega
  have hdiv : ∀ (b : ℕ) (loE : WireExpr) (col : ℕ), col < RW → b + loE.eval col < raw →
      (digits RW (affine raw b) loE).eval (col + RW * (o / RW)) / raw = o / RW := by
    intro b loE col hcol hlt
    rw [eval_digits_add_mul hcol, eval_affine]
    have h1 : raw * (o / RW) + b + loE.eval col = raw * (o / RW) + (b + loE.eval col) := by omega
    rw [h1, Nat.mul_add_div hraw, Nat.div_eq_of_lt hlt, Nat.add_zero]
  have ho : o = o % RW + RW * (o / RW) := by have := Nat.div_add_mod o RW; omega
  have hmod : o % RW < RW := Nat.mod_lt o hRW
  rw [ho] at he
  unfold DagWires.recordExpr at he; dsimp only at he
  by_cases h1 : o % RW < a
  · rw [SubstExpr.eval_cond_of_lt h1, SubstExpr.eval_inp, Sum.inl.injEq] at he
    rw [← he]
    exact hdiv 1 idE (o % RW) hmod (by simp [eval_affine]; omega)
  · rw [show o % RW + RW * (o / RW) = a + (o % RW - a) + RW * (o / RW) by omega,
      SubstExpr.eval_cond_add (by omega)] at he
    by_cases h2 : o % RW - a < d
    · rw [SubstExpr.eval_cond_of_lt h2] at he; cases he
    · rw [show o % RW - a + RW * (o / RW) = d + (o % RW - a - d) + RW * (o / RW) by omega,
        SubstExpr.eval_cond_add (by omega)] at he
      by_cases h3 : o % RW - a - d < 1
      · rw [SubstExpr.eval_cond_of_lt h3, SubstExpr.eval_inp, Sum.inl.injEq] at he
        rw [← he]
        exact hdiv 0 (affine 0 0) (o % RW - a - d) (by omega) (by simp [eval_affine]; omega)
      · rw [show o % RW - a - d + RW * (o / RW) =
            1 + (o % RW - a - d - 1) + RW * (o / RW) by omega,
          SubstExpr.eval_cond_add (by omega)] at he
        by_cases h4 : o % RW - a - d - 1 < a
        · rw [SubstExpr.eval_cond_of_lt h4, SubstExpr.eval_inp, Sum.inl.injEq] at he
          rw [← he]
          exact hdiv 1 idE (o % RW - a - d - 1) (by omega) (by simp [eval_affine]; omega)
        · rw [show o % RW - a - d - 1 + RW * (o / RW) =
              a + (o % RW - a - d - 1 - a) + RW * (o / RW) by omega,
            SubstExpr.eval_cond_add (by omega)] at he
          by_cases h5 : o % RW - a - d - 1 - a < w
          · rw [SubstExpr.eval_cond_of_lt h5, SubstExpr.eval_inp, Sum.inl.injEq] at he
            rw [← he]
            exact hdiv (1 + a) idE (o % RW - a - d - 1 - a) (by omega)
              (by simp [eval_affine]; omega)
          · rw [show o % RW - a - d - 1 - a + RW * (o / RW) =
                w + (o % RW - a - d - 1 - a - w) + RW * (o / RW) by omega,
              SubstExpr.eval_cond_add (by omega)] at he
            cases he

/-- If `row = o / RW` is either outside `[Z, Z + adviceLen)` or inside `[Z + base, Z + base + len)`,
then `adviceSubstSliceExpr` agrees identically with the full slice at `o`. -/
theorem adviceSubstSliceExpr_eval_eq_of_covered {a w adviceLen n base len : ℕ}
    {addrsFull valsFull : List ℕ} {o : ℕ}
    (hcov :
      let d := Nat.clog 2 (adviceLen + n)
      let RW := (a + d) + ((a + (w + w)) + 1)
      let Z := 2 ^ d - (adviceLen + n)
      let row := o / RW
      row < Z ∨ Z + adviceLen ≤ row ∨ (base ≤ row - Z ∧ row - Z < base + len)) :
    (DagWires.adviceSubstSliceExpr a w adviceLen n base
        ((addrsFull.drop base).take len) ((valsFull.drop base).take len)).eval o =
      (DagWires.adviceSubstSliceExpr a w adviceLen n 0 addrsFull valsFull).eval o := by
  dsimp only at hcov
  set d := Nat.clog 2 (adviceLen + n)
  set RW := (a + d) + ((a + (w + w)) + 1)
  set raw := (a + w) + 1
  set Z := 2 ^ d - (adviceLen + n)
  have hraw : 0 < raw := by omega
  unfold DagWires.adviceSubstSliceExpr
  dsimp only
  simp only [SubstExpr.eval_bind]
  cases hr : (DagWires.recordExpr d a w).eval o with
  | inr b => rfl
  | inl p =>
    dsimp only [Sum.elim_inl]
    have hdiv : p / raw = o / RW := recordExpr_inl_div d a w o p hr
    unfold DagWires.advicePrefixSliceExpr
    dsimp only
    by_cases h1 : p < (Z + adviceLen) * raw
    · rw [SubstExpr.eval_cond_zero_of_lt h1, SubstExpr.eval_cond_zero_of_lt h1]
      by_cases h2 : p < Z * raw
      · rw [SubstExpr.eval_cond_zero_of_lt h2, SubstExpr.eval_cond_zero_of_lt h2]
      · have hpEq : p = Z * raw + (p - Z * raw) := by omega
        rw [hpEq, SubstExpr.eval_cond_zero_add, SubstExpr.eval_cond_zero_add]
        have hrowGe : Z ≤ p / raw := (Nat.le_div_iff_mul_le hraw).2 (by omega)
        have hrowLt : p / raw < Z + adviceLen := (Nat.div_lt_iff_lt_mul hraw).2 h1
        set j := p - Z * raw
        have hidx : base ≤ j / raw ∧ j / raw < base + len := by
          have hsubDiv : j / raw = p / raw - Z := by
            have := Nat.div_add_mod j raw
            have hrem := Nat.mod_lt j hraw
            have hmul : p = raw * (Z + j / raw) + j % raw := by
              rw [Nat.mul_add, Nat.mul_comm raw Z]; omega
            have hdivP : p / raw = Z + j / raw := by
              rw [hmul, Nat.mul_add_div hraw, Nat.div_eq_of_lt hrem, Nat.add_zero]
            omega
          rw [hsubDiv, hdiv]
          rcases hcov with h | h | h <;> omega
        have hjDecomp : j = j % raw + raw * (j / raw) := by have := Nat.div_add_mod j raw; omega
        have hjMod : j % raw < raw := Nat.mod_lt j hraw
        rw [hjDecomp]
        by_cases hm0 : j % raw < 1
        · rw [SubstExpr.eval_cond_of_lt hm0, SubstExpr.eval_cond_of_lt hm0]
        · rw [show j % raw + raw * (j / raw) = 1 + (j % raw - 1) + raw * (j / raw) by omega,
            SubstExpr.eval_cond_add (by omega), SubstExpr.eval_cond_add (by omega)]
          by_cases hm1 : j % raw - 1 < a
          · rw [SubstExpr.eval_cond_of_lt hm1, SubstExpr.eval_cond_of_lt hm1]
            have hfe : (divE raw).eval ((j % raw - 1) + raw * (j / raw)) = j / raw := by
              rw [divE, eval_digits_add_mul (by omega)]; simp [eval_affine]
            exact SubstExpr.eval_adv_slice (by rw [hfe]; exact hidx.1) (by rw [hfe]; exact hidx.2)
          · rw [show j % raw - 1 + raw * (j / raw) =
                a + (j % raw - 1 - a) + raw * (j / raw) by omega,
              SubstExpr.eval_cond_add (by omega), SubstExpr.eval_cond_add (by omega)]
            have hfe : (divE raw).eval ((j % raw - 1 - a) + raw * (j / raw)) = j / raw := by
              rw [divE, eval_digits_add_mul (by omega)]; simp [eval_affine]
            exact SubstExpr.eval_adv_slice (by rw [hfe]; exact hidx.1) (by rw [hfe]; exact hidx.2)
    · have hpEq : p = (Z + adviceLen) * raw + (p - (Z + adviceLen) * raw) := by omega
      rw [hpEq, SubstExpr.eval_cond_zero_add, SubstExpr.eval_cond_zero_add]

/-- Whenever `o / RW ≥ Z + adviceLen`, `adviceSubstSliceExpr` is independent of the slice. -/
theorem adviceSubstSliceExpr_eval_eq_of_ge {a w adviceLen n base₁ base₂ : ℕ}
    {addrs₁ vals₁ addrs₂ vals₂ : List ℕ} {o : ℕ}
    (hge :
      let d := Nat.clog 2 (adviceLen + n)
      let RW := (a + d) + ((a + (w + w)) + 1)
      let Z := 2 ^ d - (adviceLen + n)
      Z + adviceLen ≤ o / RW) :
    (DagWires.adviceSubstSliceExpr a w adviceLen n base₁ addrs₁ vals₁).eval o =
      (DagWires.adviceSubstSliceExpr a w adviceLen n base₂ addrs₂ vals₂).eval o := by
  dsimp only at hge
  set d := Nat.clog 2 (adviceLen + n)
  set RW := (a + d) + ((a + (w + w)) + 1)
  set raw := (a + w) + 1
  set Z := 2 ^ d - (adviceLen + n)
  have hraw : 0 < raw := by omega
  unfold DagWires.adviceSubstSliceExpr
  dsimp only
  simp only [SubstExpr.eval_bind]
  cases hr : (DagWires.recordExpr d a w).eval o with
  | inr b => rfl
  | inl p =>
    dsimp only [Sum.elim_inl]
    have hdiv : p / raw = o / RW := recordExpr_inl_div d a w o p hr
    have hgep : (Z + adviceLen) * raw ≤ p := (Nat.le_div_iff_mul_le hraw).1 (by omega)
    have hpEq : p = (Z + adviceLen) * raw + (p - (Z + adviceLen) * raw) := by omega
    unfold DagWires.advicePrefixSliceExpr
    dsimp only
    rw [hpEq, SubstExpr.eval_cond_zero_add, SubstExpr.eval_cond_zero_add]

/-- Whenever two slices of `adviceSubstSliceExpr` differ at `o`, both evaluate to `.inr _`. -/
theorem adviceSubstSliceExpr_eval_diff_inr {a w adviceLen n base₁ base₂ : ℕ}
    {addrs₁ vals₁ addrs₂ vals₂ : List ℕ} {o : ℕ}
    (hne : (DagWires.adviceSubstSliceExpr a w adviceLen n base₁ addrs₁ vals₁).eval o ≠
      (DagWires.adviceSubstSliceExpr a w adviceLen n base₂ addrs₂ vals₂).eval o) :
    (∃ b₁, (DagWires.adviceSubstSliceExpr a w adviceLen n base₁ addrs₁ vals₁).eval o = .inr b₁) ∧
    (∃ b₂, (DagWires.adviceSubstSliceExpr a w adviceLen n base₂ addrs₂ vals₂).eval o =
      .inr b₂) := by
  unfold DagWires.adviceSubstSliceExpr at hne ⊢
  dsimp only at hne ⊢
  simp only [SubstExpr.eval_bind] at hne ⊢
  cases hr : (DagWires.recordExpr (Nat.clog 2 (adviceLen + n)) a w).eval o with
  | inr b => simp [hr] at hne
  | inl p =>
    rw [hr] at hne
    dsimp only [Sum.elim_inl] at hne ⊢
    set d := Nat.clog 2 (adviceLen + n)
    set raw := (a + w) + 1
    set Z := 2 ^ d - (adviceLen + n)
    unfold DagWires.advicePrefixSliceExpr at hne ⊢
    dsimp only at hne ⊢
    by_cases h1 : p < (Z + adviceLen) * raw
    · rw [SubstExpr.eval_cond_zero_of_lt h1, SubstExpr.eval_cond_zero_of_lt h1] at hne
      rw [SubstExpr.eval_cond_zero_of_lt h1, SubstExpr.eval_cond_zero_of_lt h1]
      by_cases h2 : p < Z * raw
      · rw [SubstExpr.eval_cond_zero_of_lt h2, SubstExpr.eval_cond_zero_of_lt h2] at hne
        exact absurd rfl hne
      · have hpEq : p = Z * raw + (p - Z * raw) := by omega
        rw [hpEq, SubstExpr.eval_cond_zero_add, SubstExpr.eval_cond_zero_add] at hne
        rw [hpEq, SubstExpr.eval_cond_zero_add, SubstExpr.eval_cond_zero_add]
        set j := p - Z * raw
        have hraw : 0 < raw := by omega
        have hjDecomp : j = j % raw + raw * (j / raw) := by have := Nat.div_add_mod j raw; omega
        have hjMod : j % raw < raw := Nat.mod_lt j hraw
        rw [hjDecomp] at hne ⊢
        by_cases hm0 : j % raw < 1
        · rw [SubstExpr.eval_cond_of_lt hm0, SubstExpr.eval_cond_of_lt hm0] at hne
          exact absurd rfl hne
        · rw [show j % raw + raw * (j / raw) = 1 + (j % raw - 1) + raw * (j / raw) by omega,
            SubstExpr.eval_cond_add (by omega), SubstExpr.eval_cond_add (by omega)] at hne
          rw [show j % raw + raw * (j / raw) = 1 + (j % raw - 1) + raw * (j / raw) by omega,
            SubstExpr.eval_cond_add (by omega), SubstExpr.eval_cond_add (by omega)]
          by_cases hm1 : j % raw - 1 < a
          · rw [SubstExpr.eval_cond_of_lt hm1, SubstExpr.eval_cond_of_lt hm1]
            exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
          · rw [show j % raw - 1 + raw * (j / raw) =
                a + (j % raw - 1 - a) + raw * (j / raw) by omega,
              SubstExpr.eval_cond_add (by omega), SubstExpr.eval_cond_add (by omega)]
            exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · have hpEq : p = (Z + adviceLen) * raw + (p - (Z + adviceLen) * raw) := by omega
      rw [hpEq, SubstExpr.eval_cond_zero_add, SubstExpr.eval_cond_zero_add] at hne
      exact absurd rfl hne

/-! ### Section 3: Leaf-block geometry of `buildSortTraceAux` -/

/-- Prefix counts start at zero, cover the tree and change by at most one per slot. -/
structure LeafCountSpec (d width : ℕ) (count : ℕ → ℕ) : Prop where
  weight_pos : 1 ≤ width
  pos : ∀ j, 1 ≤ j → 1 ≤ count j
  full : count width = 2 ^ (d - 1)
  lip : ∀ a b, a ≤ b → count b - count a ≤ b - a ∧ count a ≤ count b

/-- Code-level leaf specification for a `buildSortTraceAux` node `node` at depth `d ≥ 1`. -/
structure SortLeafSpec (D : AugDag) (K : DagCache) (r d node : ℕ) : Prop where
  gates : LeafCountSpec d (K.size node) (findLeafForGate D K d node)
  args : LeafCountSpec d (K.arity node) (findLeafForArg D K d node)
  gate_wires : ∀ g op args, (D.code node).1[g]? = some (op, args) →
    ∀ u ∈ args, u < 2 ^ d * r →
      let q := findLeafForGate D K d node (g + 1) - 1
      q < 2 ^ (d - 1) ∧ 2 * q * r ≤ u ∧ u < (2 * q + 2) * r
  arg_wires : ∀ k u, (argWires (D.code node))[k]? = some u → u < 2 ^ d * r →
    let q := findLeafForArg D K d node (k + 1) - 1
    q < 2 ^ (d - 1) ∧ 2 * q * r ≤ u ∧ u < (2 * q + 2) * r
  leaf_hit : ∀ q < 2 ^ (d - 1), ∀ u, 2 * q * r ≤ u → u < (2 * q + 2) * r →
    ∃ k < K.arity node, (argWires (D.code node))[k]? = some u ∧
      findLeafForArg D K d node (k + 1) = q + 1

private theorem countSortLeaves_zero (children : ℕ → Option (ℕ × ℕ)) (w : ℕ → ℕ) :
    ∀ d node, countSortLeaves children w d node 0 = 0
  | 0, _ | 1, _ => rfl
  | d + 2, node => by
    unfold countSortLeaves
    cases children node with
    | none => rfl
    | some p =>
      simp only [Nat.zero_le, ↓reduceIte]
      exact countSortLeaves_zero children w (d + 1) p.1

private theorem LeafCountSpec.one {D : AugDag} {w : ℕ → ℕ} {node : ℕ}
    (h : 1 ≤ w node) : LeafCountSpec 1 (w node) (countSortLeaves (sortTraceChildren D) w 1 node) :=
  ⟨h, fun _ _ => by unfold countSortLeaves; split_ifs <;> omega,
    by unfold countSortLeaves; split_ifs <;> omega,
    fun _ _ _ => by unfold countSortLeaves; split_ifs <;> omega⟩

/-- Split a prefix into its portions in the left and right subtrees. Slots
following both subtrees do not add any new leaves. -/
private theorem LeafCountSpec.step {D : AugDag} {w : ℕ → ℕ} {d node l r : ℕ}
    (hl : LeafCountSpec (d + 1) (w l) (countSortLeaves (sortTraceChildren D) w (d + 1) l))
    (hr : LeafCountSpec (d + 1) (w r) (countSortLeaves (sortTraceChildren D) w (d + 1) r))
    (hpar : sortTraceChildren D node = some (l, r)) (hs : w l + w r ≤ w node) :
    LeafCountSpec (d + 2) (w node) (countSortLeaves (sortTraceChildren D) w (d + 2) node) := by
  let count := countSortLeaves (sortTraceChildren D) w (d + 1)
  have hsplit (j : ℕ) : countSortLeaves (sortTraceChildren D) w (d + 2) node j =
      count l (min j (w l)) + count r (min (j - w l) (w r)) := by
    rw [countSortLeaves, hpar]
    dsimp only [count]
    split_ifs with h₁ h₂
    · simp only [min_eq_left h₁, Nat.sub_eq_zero_of_le h₁, Nat.zero_min, countSortLeaves_zero,
        Nat.add_zero]
    · rw [min_eq_right (by omega : w l ≤ j), min_eq_left (by omega : j - w l ≤ w r), hl.full]
      rfl
    · rw [min_eq_right (by omega : w l ≤ j), min_eq_right (by omega : w r ≤ j - w l),
        hl.full, hr.full, pow_succ, mul_two]
      rfl
  have hpos := hl.weight_pos
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro j hj
    rw [hsplit]
    exact (hl.pos _ (by omega)).trans (Nat.le_add_right ..)
  · rw [hsplit, min_eq_right (by omega : w l ≤ w node),
      min_eq_right (by omega : w r ≤ w node - w l)]
    dsimp only [count]
    rw [hl.full, hr.full]
    simp [pow_succ, mul_two]
  · intro a b hab
    rw [hsplit, hsplit]
    have h₁ := hl.lip (min a (w l)) (min b (w l)) (by omega)
    have h₂ := hr.lip (min (a - w l) (w r)) (min (b - w l) (w r)) (by omega)
    dsimp only [count]
    omega

/-! ### Pure `DagState` builders (`PureBuilder`) -/

private def dummyState (m : ℕ) : DagState :=
  ⟨List.replicate m (.wire 0 0 idE)⟩

private def PureBuilder {α : Type} (F : DagState → DagState × α) : Prop :=
  ∃ (tail : ℕ → List AugNode) (ret : ℕ → α),
    ∀ s : DagState, F s = (⟨s.nodes ++ tail s.nodes.length⟩, ret s.nodes.length)

private theorem PureBuilder.extends {α : Type} {F : DagState → DagState × α}
    (hF : PureBuilder F) (s : DagState) : s.Extends (F s).1 := by
  obtain ⟨tF, rF, hFeq⟩ := hF
  rw [hFeq s]
  exact ⟨by simp, fun i hi => by simp [List.getElem?_append_left hi]⟩

private theorem PureBuilder.inDag {α : Type} {F : DagState → DagState × α}
    (hF : PureBuilder F) {s t : DagState} {x : α} {D : AugDag}
    (heq : F s = (t, x)) (ht : t.InDag D) : s.InDag D :=
  (hF.extends s).inDag (by rw [heq]; exact ht)

private theorem pureBuilder_of_eq {α : Type} {F : DagState → DagState × α}
    (h : ∀ s : DagState, F s =
      (⟨s.nodes ++ ((F (dummyState s.nodes.length)).1.nodes.drop s.nodes.length)⟩,
        (F (dummyState s.nodes.length)).2)) :
    PureBuilder F :=
  ⟨fun m => (F (dummyState m)).1.nodes.drop m, fun m => (F (dummyState m)).2, h⟩

private theorem drop_replicate_append (m : ℕ) (x : AugNode) (l : List AugNode) :
    (List.replicate m x ++ l).drop m = l :=
  List.drop_left' (List.length_replicate ..)

private theorem pureBuilder_buildLayer (r n cmp : ℕ) :
    PureBuilder (fun s => s.buildLayer r n cmp) := by
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildLayer, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildHalves (a b n r l rt : ℕ) :
    PureBuilder (fun s => s.buildHalves a b n r l rt) := by
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildHalves, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildChain (inp a b n m r fst snd : ℕ) :
    PureBuilder (fun s => s.buildChain inp a b n m r fst snd) := by
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildChain, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildSortTraceAux (r cmpT cmpF : ℕ) :
    ∀ d, PureBuilder (fun s => DagState.buildSortTraceAux r cmpT cmpF d s)
  | 0 => by
    refine pureBuilder_of_eq fun s => ?_
    simp only [DagState.buildSortTraceAux, DagState.push, dummyState,
      List.length_replicate, drop_replicate_append]
  | d + 1 => by
    obtain ⟨t0, r0, h0⟩ := pureBuilder_buildSortTraceAux r cmpT cmpF d
    obtain ⟨tL1, rL1, hL1⟩ := pureBuilder_buildLayer r (arity d) cmpT
    obtain ⟨tL2, rL2, hL2⟩ := pureBuilder_buildLayer r (arity d) cmpF
    refine pureBuilder_of_eq fun s => ?_
    simp only [DagState.buildSortTraceAux, h0, hL1, hL2, dummyState, List.length_replicate]
    rcases r0 s.nodes.length with ⟨mT, mF, sT, sF⟩
    obtain ⟨tH1, rH1, hH1⟩ := pureBuilder_buildHalves (BitonicSort.mergeTraceSize d)
      (BitonicSort.mergeTraceSize d) (arity d) r mT mT
    obtain ⟨tH2, rH2, hH2⟩ := pureBuilder_buildHalves (BitonicSort.mergeTraceSize d)
      (BitonicSort.mergeTraceSize d) (arity d) r mF mF
    obtain ⟨tH3, rH3, hH3⟩ := pureBuilder_buildHalves (sortTraceSize d)
      (sortTraceSize d) (arity d) r sT sF
    simp only [hH1, hH2, List.length_append, List.length_replicate]
    obtain ⟨tC1, rC1, hC1⟩ := pureBuilder_buildChain ((arity d + arity d) * r) (arity d)
      (BitonicSort.mergeTraceSize d + BitonicSort.mergeTraceSize d) (arity d + arity d)
      (arity d + arity d) r (rL1 (s.nodes.length + (t0 s.nodes.length).length))
      (rH1 (s.nodes.length + (t0 s.nodes.length).length +
        (tL1 (s.nodes.length + (t0 s.nodes.length).length)).length +
        (tL2 (s.nodes.length + (t0 s.nodes.length).length +
          (tL1 (s.nodes.length + (t0 s.nodes.length).length)).length)).length))
    simp only [hC1, List.length_append, List.length_replicate]
    set n4 := s.nodes.length + (t0 s.nodes.length).length +
      (tL1 (s.nodes.length + (t0 s.nodes.length).length)).length +
      (tL2 (s.nodes.length + (t0 s.nodes.length).length +
        (tL1 (s.nodes.length + (t0 s.nodes.length).length)).length)).length
    set lF := rL2 (s.nodes.length + (t0 s.nodes.length).length +
      (tL1 (s.nodes.length + (t0 s.nodes.length).length)).length)
    set hmF := rH2 (n4 + (tH1 n4).length)
    obtain ⟨tC2, rC2, hC2⟩ := pureBuilder_buildChain ((arity d + arity d) * r) (arity d)
      (BitonicSort.mergeTraceSize d + BitonicSort.mergeTraceSize d) (arity d + arity d)
      (arity d + arity d) r lF hmF
    simp only [hC2, hH3, List.length_append, List.length_replicate]
    set n6 := n4 + (tH1 n4).length + (tH2 (n4 + (tH1 n4).length)).length
    set mT' := rC1 n6
    set n7 := n6 + (tC1 n6).length
    set mF' := rC2 n7
    set n8 := n7 + (tC2 n7).length
    set hs := rH3 n8
    obtain ⟨tS1, rS1, hS1⟩ := pureBuilder_buildChain ((arity d + arity d) * r)
      (sortTraceSize d + sortTraceSize d) (BitonicSort.mergeTraceSize (d + 1))
      (arity d + arity d) (arity d + arity d) r hs mT'
    obtain ⟨tS2, rS2, hS2⟩ := pureBuilder_buildChain ((arity d + arity d) * r)
      (sortTraceSize d + sortTraceSize d) (BitonicSort.mergeTraceSize (d + 1))
      (arity d + arity d) (arity d + arity d) r hs mF'
    simp only [hS1, hS2, List.append_assoc, List.length_append, List.length_replicate,
      drop_replicate_append]

private theorem pureBuilder_buildSortTrace {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) :
    PureBuilder (fun s => s.buildSortTrace key d) := by
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildSortTrace, DagState.push, dummyState, List.length_append,
    List.length_cons, List.length_nil, List.length_replicate]
  obtain ⟨t, ret, h⟩ := pureBuilder_buildSortTraceAux r s.nodes.length (s.nodes.length + 1) d
  simp only [h, List.append_assoc, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, drop_replicate_append]

private theorem pureBuilder_buildBitonicSort {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) :
    PureBuilder (fun s => s.buildBitonicSort key d) := by
  obtain ⟨t, ret, h⟩ := pureBuilder_buildSortTrace key d
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildBitonicSort, h, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildTraceCheck (d a w : ℕ) :
    PureBuilder (fun s => s.buildTraceCheck d a w) := by
  obtain ⟨t, ret, h⟩ := pureBuilder_buildBitonicSort
    (Fin.castAdd (a + (w + w) + 1) : Fin (a + d) → Fin ((a + d) + (a + (w + w) + 1))) d
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildTraceCheck, h, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildUnlayer (r n sw : ℕ) :
    PureBuilder (fun s => s.buildUnlayer r n sw) := by
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildUnlayer, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildUnhalves (a b n r l rt : ℕ) :
    PureBuilder (fun s => s.buildUnhalves a b n r l rt) := by
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildUnhalves, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildUnchain (a b n r fst snd : ℕ) :
    PureBuilder (fun s => s.buildUnchain a b n r fst snd) := by
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildUnchain, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildUnsortAux (r sw : ℕ) :
    ∀ d, PureBuilder (fun s => DagState.buildUnsortAux r sw d s)
  | 0 => by
    refine pureBuilder_of_eq fun s => ?_
    simp only [DagState.buildUnsortAux, DagState.push, dummyState,
      List.length_replicate, drop_replicate_append]
  | d + 1 => by
    obtain ⟨t0, r0, h0⟩ := pureBuilder_buildUnsortAux r sw d
    obtain ⟨tL, rL, hL⟩ := pureBuilder_buildUnlayer r (arity d) sw
    refine pureBuilder_of_eq fun s => ?_
    simp only [DagState.buildUnsortAux, h0, dummyState, List.length_replicate]
    rcases r0 s.nodes.length with ⟨um, us⟩
    obtain ⟨tH1, rH1, hH1⟩ := pureBuilder_buildUnhalves (BitonicSort.mergeTraceSize d)
      (BitonicSort.mergeTraceSize d) (arity d) r um um
    obtain ⟨tH2, rH2, hH2⟩ := pureBuilder_buildUnhalves (sortTraceSize d)
      (sortTraceSize d) (arity d) r us us
    simp only [hL, hH1, List.length_append, List.length_replicate]
    set n1 := s.nodes.length + (t0 s.nodes.length).length
    set ul := rL n1
    set n2 := n1 + (tL n1).length
    set uhm := rH1 n2
    obtain ⟨tC1, rC1, hC1⟩ := pureBuilder_buildUnchain (arity d)
      (BitonicSort.mergeTraceSize d + BitonicSort.mergeTraceSize d) (arity d + arity d) r ul uhm
    simp only [hC1, hH2, List.length_append, List.length_replicate]
    set n3 := n2 + (tH1 n2).length
    set um' := rC1 n3
    set n4 := n3 + (tC1 n3).length
    set uhs := rH2 n4
    obtain ⟨tC2, rC2, hC2⟩ := pureBuilder_buildUnchain (sortTraceSize d + sortTraceSize d)
      (BitonicSort.mergeTraceSize (d + 1)) (arity d + arity d) r uhs um'
    simp only [hC2, List.append_assoc, List.length_append, List.length_replicate,
      drop_replicate_append]

private theorem pureBuilder_buildUnsort (width d : ℕ) :
    PureBuilder (fun s => s.buildUnsort width d) := by
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildUnsort, DagState.push, dummyState, List.length_replicate]
  obtain ⟨t, ret, h⟩ := pureBuilder_buildUnsortAux width s.nodes.length d
  simp only [h, List.append_assoc, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, drop_replicate_append]

private theorem pureBuilder_buildBroadcast (count k width : ℕ) :
    PureBuilder (fun s => s.buildBroadcast count k width) := by
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildBroadcast, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildRouteValues (k d width : ℕ) :
    PureBuilder (fun s => s.buildRouteValues k d width) := by
  obtain ⟨t1, r1, h1⟩ := pureBuilder_buildSortTrace
    (routeValuesCircuit.matchingSelector (Fin.castSucc : Fin k → Fin (k + 1))
      (Fin.last k) width) d
  obtain ⟨t2, r2, h2⟩ := pureBuilder_buildBroadcast (arity d) k width
  obtain ⟨t3, r3, h3⟩ := pureBuilder_buildUnsort width d
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildRouteValues, h1, h2, h3, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildShiftRows (D S t : ℕ) :
    PureBuilder (fun s => s.buildShiftRows D S t) := by
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildShiftRows, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildJoin (n t a b l r : ℕ) :
    PureBuilder (fun s => s.buildJoin n t a b l r) := by
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildJoin, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildPrepare (r w k t : ℕ) :
    PureBuilder (fun s => s.buildPrepare r w k t) := by
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildPrepare, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildInstructionDecoder (w : ℕ) :
    PureBuilder (fun s => s.buildInstructionDecoder w) := by
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildInstructionDecoder, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildCompactLookupRaw (w ticks : ℕ) (L : ClockLeaves) :
    PureBuilder (fun s => s.buildCompactLookupRaw w ticks L) := by
  obtain ⟨t1, r1, h1⟩ := pureBuilder_buildRouteValues (pcBits L.progLen)
    (batchLookupCircuit.depth ticks (pcBits L.progLen)) (5 + (w + (w + w)))
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildCompactLookupRaw, h1, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildFetchRaw (w ticks : ℕ) (L : ClockLeaves) :
    PureBuilder (fun s => s.buildFetchRaw w ticks L) := by
  obtain ⟨t1, r1, h1⟩ := pureBuilder_buildCompactLookupRaw w ticks L
  obtain ⟨t2, r2, h2⟩ := pureBuilder_buildInstructionDecoder w
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildFetchRaw, h1, h2, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildFetchRowsRaw (w k ticks : ℕ) (L : ClockLeaves) :
    PureBuilder (fun s => s.buildFetchRowsRaw w k ticks L) := by
  obtain ⟨t1, r1, h1⟩ := pureBuilder_buildFetchRaw w ticks L
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildFetchRowsRaw, h1, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildJointRaw (r w : ℕ) (L : ClockLeaves) :
    PureBuilder (fun s => s.buildJointRaw r w L) := by
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildJointRaw, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildAfterFetch (a q n t rom c : ℕ) :
    PureBuilder (fun s => s.buildAfterFetch a q n t rom c) := by
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildAfterFetch, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildActionClockRaw (r w k t : ℕ) (L : ClockLeaves) :
    PureBuilder (fun s => s.buildActionClockRaw r w k t L) := by
  obtain ⟨t1, r1, h1⟩ := pureBuilder_buildShiftRows ((r + 2) * k) (w + 1) t
  obtain ⟨t2, r2, h2⟩ := pureBuilder_buildPrepare r w k t
  obtain ⟨t3, r3, h3⟩ := pureBuilder_buildFetchRowsRaw w k t L
  obtain ⟨t4, r4, h4⟩ := pureBuilder_buildJointRaw r w L
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildActionClockRaw, h1, h2, h3, h4, dummyState, List.length_append,
    List.length_replicate]
  set n2 := s.nodes.length + (t1 s.nodes.length).length +
    (t2 (s.nodes.length + (t1 s.nodes.length).length)).length
  set fr := r3 n2
  set jt := r4 (n2 + (t3 n2).length)
  obtain ⟨t5, r5, h5⟩ := pureBuilder_buildAfterFetch (2 * k) (aluWidth w) (r * w + (w + 1)) t fr jt
  simp only [h5, DagState.push, List.append_assoc, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate, drop_replicate_append]

private theorem pureBuilder_buildRowAux (D S t : ℕ) :
    PureBuilder (fun s => s.buildRowAux D S t) := by
  obtain ⟨t1, r1, h1⟩ := pureBuilder_buildShiftRows D S t
  dsimp only at h1
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildRowAux, h1, DagState.push, dummyState, List.length_append,
    List.length_cons, List.length_nil, List.length_replicate, Nat.zero_add]
  obtain ⟨t2, r2, h2⟩ := pureBuilder_buildJoin (PublicClock.clockWidth D S t) t D S
    (s.nodes.length + (t1 s.nodes.length).length + 1 + 1 + 1 + 1)
    (s.nodes.length + (t1 s.nodes.length).length + 1 + 1 + 1 + 1 + 1)
  dsimp only at h2
  simp only [h2, List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    Nat.zero_add]
  obtain ⟨t3, r3, h3⟩ := pureBuilder_buildJoin (PublicClock.clockWidth D S t) t D (D + S)
    (s.nodes.length + (t1 s.nodes.length).length + 1)
    (r2 (s.nodes.length + (t1 s.nodes.length).length + 1 + 1 + 1 + 1 + 1 + 1))
  dsimp only at h3
  simp only [h3, List.append_assoc, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, Nat.zero_add, drop_replicate_append]

private theorem pureBuilder_buildComparisonBankRaw (r w k : ℕ) (L : ClockLeaves) :
    PureBuilder (fun s => s.buildComparisonBankRaw r w k L) := by
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildComparisonBankRaw, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildEmitRowRaw (r w k : ℕ) (L : ClockLeaves) :
    PureBuilder (fun s => s.buildEmitRowRaw r w k L) := by
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildEmitRowRaw, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildEventCircuitryRaw (r w k t : ℕ) (L : ClockLeaves) :
    PureBuilder (fun s => s.buildEventCircuitryRaw r w k t L) := by
  obtain ⟨t1, r1, h1⟩ := pureBuilder_buildActionClockRaw r w k t L
  obtain ⟨t2, r2, h2⟩ := pureBuilder_buildRowAux (OutputBuses.rowWidth r k) (w + 1) t
  obtain ⟨t4, r4, h4⟩ := pureBuilder_buildComparisonBankRaw r w k L
  obtain ⟨t5, r5, h5⟩ := pureBuilder_buildEmitRowRaw r w k L
  dsimp only at h1 h2 h4 h5
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildEventCircuitryRaw, h1, h2, dummyState, List.length_append,
    List.length_replicate]
  obtain ⟨t3, r3, h3⟩ := pureBuilder_buildJoin
    (PublicClock.clockWidth (OutputBuses.rowWidth r k) (w + 1) t) t
    (OutputBuses.actionWidth r w)
    (OutputBuses.rowWidth r k + (OutputBuses.rowWidth r k + (w + 1)))
    (r1 s.nodes.length) (r2 (s.nodes.length + (t1 s.nodes.length).length))
  dsimp only at h3
  simp only [h3, h4, h5, DagState.push, List.append_assoc, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate, Nat.zero_add, drop_replicate_append]

private theorem pureBuilder_buildClockOutputs (x y n orig writ : ℕ) :
    PureBuilder (fun s => s.buildClockOutputs x y n orig writ) := by
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildClockOutputs, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildAdviceTraceCheck {a w : ℕ} (n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) :
    PureBuilder (fun s => s.buildAdviceTraceCheck n advice) := by
  obtain ⟨t1, r1, h1⟩ := pureBuilder_buildTraceCheck (Nat.clog 2 (advice.length + n)) a w
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildAdviceTraceCheck, h1, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildAugmentedReadCheck {a w : ℕ} (u n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))) (base : ℕ) :
    PureBuilder (fun s => s.buildAugmentedReadCheck u n advice base) := by
  obtain ⟨t1, r1, h1⟩ := pureBuilder_buildAdviceTraceCheck (u + n) advice
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildAugmentedReadCheck, h1, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem pureBuilder_buildAugmentedWriterCheck {a w : ℕ} (d u n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))) (srcE : WireExpr) (base : ℕ) :
    PureBuilder (fun s => s.buildAugmentedWriterCheck d u n advice srcE base) := by
  obtain ⟨t1, r1, h1⟩ := pureBuilder_buildAugmentedReadCheck (d + u) n advice base
  refine pureBuilder_of_eq fun s => ?_
  simp only [DagState.buildAugmentedWriterCheck, h1, DagState.push, dummyState, List.append_assoc,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    drop_replicate_append]

private theorem buildSortTraceAux_one_code_eq {D : AugDag} (hD : D.ChildrenEarlier)
    {k r cmpT cmpF : ℕ} {key : Fin k → Fin r} {st : DagState}
    (hT : D.code cmpT = (comparator key true).code)
    (hF : D.code cmpF = (comparator key false).code)
    (hIn : (DagState.buildSortTraceAux r cmpT cmpF 1 st).1.InDag D) :
    let res := DagState.buildSortTraceAux r cmpT cmpF 1 st
    (D.code res.2.2.2.1).1 = (D.code cmpT).1 ∧
      (D.code res.2.2.2.2).1 = (D.code cmpF).1 := by
  refine buildSortTraceAux_succ_cases hIn ?_
  clear hIn
  intro n mt sts s0 mT mF sT sF hPrev hIn0 s1 lT hL1 hIn1 s2 lF hL2 hIn2
    s3 hmT hH1 hIn3 s4 hmF hH2 hIn4 s5 mT' hC1 hIn5 s6 mF' hC2 hIn6
    s7 hs hHs hIn7 s8 sT' hS1 hIn8 s9 sF' hS2 hIn hres
  rw [hres]
  dsimp only
  rcases hp : st.push (.wire r r idE) with ⟨s, id0⟩
  simp only [DagState.buildSortTraceAux, hp, Prod.mk.injEq] at hPrev
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hPrev
  have compId (n : ℕ) : @Circuit.compCodeWire Circuits.Boolean.Op n ([], List.range n) = id := by
    funext u
    simp only [Circuit.compCodeWire, List.length_range, List.length_nil, Nat.add_zero, id_eq]
    split_ifs with hlt
    · simp [List.getElem?_range hlt]
    · omega
  have replicateId (n m : ℕ) : Circuit.replicateWire n m 1 0 = id := by
    funext u
    simp only [Circuit.replicateWire, id_eq]
    split <;> omega
  have shiftId (n : ℕ) : Circuit.shiftCodeWire n 0 = id := by
    funext u
    simp [Circuit.shiftCodeWire]
  obtain ⟨-, hid0x⟩ := hIn0.of_push hp
  have hIdCode : D.code id0 = ([], List.range r) := by
    rw [hD.code_eq hid0x]
    have hidEval : idE.eval = id := by
      funext x; simp [idE, WireExpr.eval_affine]
    simp [DagNode.eval, DagWireMap.wire, hidEval]
  have hHalvesId : ∀ (sx sy : DagState) (h : ℕ), sx.buildHalves 0 0 1 r id0 id0 = (sy, h) →
      sy.InDag D → D.code h = ([], List.range ((1 + 1) * r)) := by
    intro sx sy h hh hInY
    dsimp only [DagState.buildHalves] at hh
    rcases hp1 : sx.push (.parallel (1 * r) (1 * r) id0 id0) with ⟨sp1, par⟩
    rcases hp2 : sp1.push (.wire (0 * 2 + 1 * r + (0 * 2 + 1 * r))
        ((0 + 0) * 2 + (1 + 1) * r) (DagSort.collectExpr 0 0 1 r)) with ⟨sp2, w⟩
    simp only [hp1, hp2] at hh
    obtain ⟨hBefore3, h3x⟩ := hInY.of_push hh
    obtain ⟨hBefore2, h2x⟩ := hBefore3.of_push hp2
    obtain ⟨-, h1x⟩ := hBefore2.of_push hp1
    have hpar : D.code par = ([], List.range ((1 + 1) * r)) := by
      rw [hD.code_eq h1x]
      simp only [DagNode.eval, hIdCode, parallelCode, Circuit.compCode, Circuit.appendCode,
        List.nil_append, List.map_nil, List.length_nil, Nat.one_mul]
      congr 1
      rw [show (1 + 1) * r = r + r by omega, List.range_add]
      simp only [shiftId, List.map_id]
      apply congrArg₂ List.append
      · conv_rhs => rw [← List.map_id (List.range r)]
        refine List.map_congr_left fun j hj => ?_
        simp [Circuit.compCodeWire, List.mem_range.mp hj]
      · refine List.map_congr_left fun j hj => ?_
        simp [Circuit.compCodeWire, List.mem_range.mp hj]
    have collectId : (DagSort.collectExpr 0 0 1 r).eval = id := by
      funext j
      simp only [DagSort.collectExpr, WireExpr.eval, Nat.mod_zero, id_eq]
      split_ifs <;> omega
    rw [hD.code_eq h3x, DagNode.eval, hD.code_eq h2x, hpar]
    simp [DagNode.eval, Circuit.compCode, DagWireMap.wire, collectId, compId]
  have hhmT := hHalvesId s2 s3 hmT hH1 hIn3
  have hhmF := hHalvesId s3 s4 hmF hH2 hIn4
  have hhs := hHalvesId s6 s7 hs hHs hIn7
  have hLayer1 : ∀ (sx sy : DagState) (l c : ℕ), sx.buildLayer r 1 c = (sy, l) →
      sy.InDag D → (D.code l).1 = (D.code c).1 := by
    intro sx sy l c hl hInY
    dsimp only [DagState.buildLayer] at hl
    rcases hp1 : sx.push (.wire ((1 + 1) * r) (1 * (r + r)) (DagSort.gatherExpr 1 r)) with ⟨sp1, g⟩
    rcases hp2 : sp1.push (.replicate (r + r) 1 c) with ⟨sp2, rep⟩
    rcases hp3 : sp2.push (.comp ((1 + 1) * r) rep g) with ⟨sp3, inner⟩
    rcases hp4 : sp3.push (.wire (1 * (2 + (r + r))) (1 * 2 + (1 + 1) * r)
        (DagSort.layerScatterExpr 1 r)) with ⟨sp4, w⟩
    simp only [hp1, hp2, hp3, hp4] at hl
    obtain ⟨hBefore5, h5x⟩ := hInY.of_push hl
    obtain ⟨hBefore4, h4x⟩ := hBefore5.of_push hp4
    obtain ⟨hBefore3, h3x⟩ := hBefore4.of_push hp3
    obtain ⟨hBefore2, h2x⟩ := hBefore3.of_push hp2
    obtain ⟨-, h1x⟩ := hBefore2.of_push hp1
    have hgat : D.code g = ([], List.range (r + r)) := by
      rw [hD.code_eq h1x]
      simp only [DagNode.eval, Nat.one_mul]
      congr 1
      conv_rhs => rw [← List.map_id (List.range (r + r))]
      refine List.map_congr_left fun j hj => ?_
      change (DagSort.gatherExpr 1 r).eval j = j
      have hj' := List.mem_range.mp hj
      simp only [DagSort.gatherExpr, WireExpr.eval_cond, Nat.mod_eq_of_lt hj']
      split_ifs <;> simp [WireExpr.eval_digits, WireExpr.eval_affine, Nat.div_eq_of_lt hj',
        Nat.mod_eq_of_lt hj', Nat.div_eq_of_lt (show j - r < r + r by omega),
        Nat.mod_eq_of_lt (show j - r < r + r by omega)]
      omega
    have hrep : (D.code rep).1 = (D.code c).1 := by
      rw [hD.code_eq h2x]
      simp [DagNode.eval, Circuit.replicateCode, List.range_one, replicateId]
    rw [hD.code_eq h5x, DagNode.eval, hD.code_eq h4x, DagNode.eval, Boolean.compCode,
      Circuit.compCode, List.map_nil, List.append_nil, hD.code_eq h3x, DagNode.eval, hgat,
      Boolean.compCode, Circuit.compCode, List.nil_append, hrep]
    simp [show (1 + 1) * r = r + r by omega, compId]
  have hChainRightId : ∀ (sx sy : DagState) (ch fst snd : ℕ),
      sx.buildChain ((1 + 1) * r) 1 0 2 2 r fst snd = (sy, ch) →
      sy.InDag D → (D.code snd).1 = [] → (D.code ch).1 = (D.code fst).1 := by
    intro sx sy ch fst snd hc hInY hsnd
    dsimp only [DagState.buildChain] at hc
    rcases hp1 : sx.push (.wire (1 * 2) (1 * 2) idE) with ⟨sp1, idn⟩
    rcases hp2 : sp1.push (.parallel (1 * 2) (2 * r) idn snd) with ⟨sp2, par⟩
    rcases hp3 : sp2.push (.comp ((1 + 1) * r) par fst) with ⟨sp3, inner⟩
    rcases hp4 : sp3.push (.wire (1 * 2 + (0 * 2 + 2 * r)) ((1 + 0) * 2 + 2 * r) idE) with ⟨sp4, w⟩
    simp only [hp1, hp2, hp3, hp4] at hc
    obtain ⟨hBefore5, h5x⟩ := hInY.of_push hc
    obtain ⟨hBefore4, h4x⟩ := hBefore5.of_push hp4
    obtain ⟨hBefore3, h3x⟩ := hBefore4.of_push hp3
    obtain ⟨hBefore2, h2x⟩ := hBefore3.of_push hp2
    obtain ⟨-, h1x⟩ := hBefore2.of_push hp1
    have hparNil : (D.code par).1 = [] := by
      rw [hD.code_eq h2x, DagNode.eval, hD.code_eq h1x]
      simp [DagNode.eval, parallelCode, Circuit.appendCode, Circuit.compCode, hsnd]
    rw [hD.code_eq h5x, DagNode.eval, hD.code_eq h4x, DagNode.eval, Boolean.compCode,
      Circuit.compCode, List.map_nil, List.append_nil, hD.code_eq h3x, DagNode.eval,
      Boolean.compCode, Circuit.compCode, hparNil, List.map_nil, List.append_nil]
  have hChainLeftId : ∀ (sx sy : DagState) (ch fst snd : ℕ),
      sx.buildChain ((1 + 1) * r) 0 1 2 2 r fst snd = (sy, ch) →
      sy.InDag D → D.code fst = ([], List.range ((1 + 1) * r)) →
      (D.code ch).1 = (D.code snd).1 := by
    intro sx sy ch fst snd hc hInY hfst
    dsimp only [DagState.buildChain] at hc
    rcases hp1 : sx.push (.wire (0 * 2) (0 * 2) idE) with ⟨sp1, idn⟩
    rcases hp2 : sp1.push (.parallel (0 * 2) (2 * r) idn snd) with ⟨sp2, par⟩
    rcases hp3 : sp2.push (.comp ((1 + 1) * r) par fst) with ⟨sp3, inner⟩
    rcases hp4 : sp3.push (.wire (0 * 2 + (1 * 2 + 2 * r)) ((0 + 1) * 2 + 2 * r) idE) with ⟨sp4, w⟩
    simp only [hp1, hp2, hp3, hp4] at hc
    obtain ⟨-, h1x, h2x, h3x, h4x, h5x⟩ := dag_pushes hInY [hp1, hp2, hp3, hp4, hc]
    have hparGates : (D.code par).1 = (D.code snd).1 := by
      rw [hD.code_eq h2x, DagNode.eval, hD.code_eq h1x]
      simp [DagNode.eval, parallelCode, Circuit.appendCode, Circuit.compCode, compId, shiftId]
    rw [hD.code_eq h5x, DagNode.eval, hD.code_eq h4x, DagNode.eval, Boolean.compCode,
      Circuit.compCode, List.map_nil, List.append_nil, hD.code_eq h3x, DagNode.eval, hfst,
      Boolean.compCode, Circuit.compCode, List.nil_append, hparGates]
    simp [compId]
  have hlT1 : (D.code lT).1 = (D.code cmpT).1 := hLayer1 s s1 lT cmpT hL1 hIn1
  have hlF1 : (D.code lF).1 = (D.code cmpF).1 := hLayer1 s1 s2 lF cmpF hL2 hIn2
  have hmT1 : (D.code mT').1 = (D.code cmpT).1 :=
    (hChainRightId s4 s5 mT' lT hmT hC1 hIn5 (by rw [hhmT])).trans hlT1
  have hmF1 : (D.code mF').1 = (D.code cmpF).1 :=
    (hChainRightId s5 s6 mF' lF hmF hC2 hIn6 (by rw [hhmF])).trans hlF1
  rw [hT] at hmT1 ⊢
  rw [hF] at hmF1 ⊢
  exact ⟨(hChainLeftId s7 s8 sT' hs mT' hS1 hIn8 hhs).trans hmT1,
    (hChainLeftId s8 s9 sF' hs mF' hS2 hIn hhs).trans hmF1⟩

private theorem buildSortTraceAux_step_leafSpec {D : AugDag}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {r d' sT sF hs mX sX : ℕ}
    (hAGhs : AllGatesTrue D hs)
    (hpar : sortTraceChildren D sX = some (sT, sF))
    (hsX : ∃ (w1 inner par idn w2 parH : ℕ),
      D.nodes[sX]? = some (.comp ((arity (d' + 1) + arity (d' + 1)) * r) w1 inner) ∧
      D.nodes[w1]? = some (.wire ((sortTraceSize (d' + 1) + sortTraceSize (d' + 1)) * 2 +
        (BitonicSort.mergeTraceSize (d' + 2) * 2 + (arity (d' + 1) + arity (d' + 1)) * r))
        (((sortTraceSize (d' + 1) + sortTraceSize (d' + 1)) + BitonicSort.mergeTraceSize (d' + 2)) *
          2 + (arity (d' + 1) + arity (d' + 1)) * r) idE) ∧
      D.nodes[inner]? = some (.comp ((arity (d' + 1) + arity (d' + 1)) * r) par hs) ∧
      D.nodes[par]? = some (.parallel ((sortTraceSize (d' + 1) + sortTraceSize (d' + 1)) * 2)
        ((arity (d' + 1) + arity (d' + 1)) * r) idn mX) ∧
      D.nodes[idn]? = some (.wire ((sortTraceSize (d' + 1) + sortTraceSize (d' + 1)) * 2)
        ((sortTraceSize (d' + 1) + sortTraceSize (d' + 1)) * 2) idE) ∧
      D.nodes[hs]? = some (.comp ((arity (d' + 1) + arity (d' + 1)) * r) w2 parH) ∧
      D.nodes[w2]? = some (.wire (sortTraceSize (d' + 1) * 2 + arity (d' + 1) * r +
        (sortTraceSize (d' + 1) * 2 + arity (d' + 1) * r))
        ((sortTraceSize (d' + 1) + sortTraceSize (d' + 1)) * 2 +
          (arity (d' + 1) + arity (d' + 1)) * r)
        (DagSort.collectExpr (sortTraceSize (d' + 1)) (sortTraceSize (d' + 1))
          (arity (d' + 1)) r)) ∧
      D.nodes[parH]? = some (.parallel (arity (d' + 1) * r) (arity (d' + 1) * r) sT sF))
    (hL : SortLeafSpec D K r (d' + 1) sT) (hR : SortLeafSpec D K r (d' + 1) sF) :
    SortLeafSpec D K r (d' + 2) sX := by
  obtain ⟨w1, inner, par, idn, w2, parH, hxSX, hxW1, hxIn, hxPar, hxIdn, hxHs, hxW2, hxParH⟩ := hsX
  set N := arity (d' + 1) * r
  have h2N : (arity (d' + 1) + arity (d' + 1)) * r = N + N := by ring
  have hpow2 : 2 ^ (d' + 2) * r = N + N := by
    simp only [N, arity_eq_two_pow]; rw [pow_succ]; ring
  have hpow1 : 2 ^ (d' + 1) * r = N := by simp only [N, arity_eq_two_pow]
  have h2d : 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' := by rw [pow_succ]; omega
  have hHsGates : (D.code hs).1 = (D.code parH).1 := by
    rw [hD.code_eq hxHs, DagNode.eval, hD.code_eq hxW2]
    simp [DagNode.eval, Circuit.compCode]
  have hSXGates : (D.code sX).1 =
      (D.code parH).1 ++
        (D.code par).1.map (dagRelabel (Circuit.compCodeWire (N + N) (D.code hs))) := by
    rw [hD.code_eq hxSX, DagNode.eval, hD.code_eq hxW1]
    simp only [DagNode.eval, Circuit.compCode, List.map_nil, List.append_nil]
    rw [hD.code_eq hxIn, DagNode.eval, Boolean.compCode, Circuit.compCode, hHsGates, h2N]
    rfl
  have hParHGates : (D.code parH).1 =
      (D.code sT).1.map (dagRelabel (dagParLeft N N)) ++
      (D.code sF).1.map (dagRelabel
        (Circuit.shiftCodeWire (N + N) (D.code sT).1.length ∘ dagParRight N N)) := by
    rw [hD.code_eq hxParH, DagNode.eval, dagParallelCode_eq, Boolean.appendCode, Circuit.appendCode,
      List.length_map, List.map_map]
    dsimp only
    congr 1
    refine List.map_congr_left fun g _ => ?_
    cases g; simp [dagRelabel, List.map_map]
  have hSTlen : K.size sT = (D.code sT).1.length := (hK sT).1
  have hSFlen : K.size sF = (D.code sF).1.length := (hK sF).1
  have hSXlen : K.size sX = (D.code sX).1.length := (hK sX).1
  have hSXge : K.size sT + K.size sF ≤ K.size sX := by
    rw [hSXlen, hSXGates, hParHGates, List.length_append, List.length_append, List.length_map,
      List.length_map, hSTlen, hSFlen]
    omega
  have hSTa : K.arity sT = (argWires (D.code sT)).length := by
    rw [cacheArity hK sT, length_argWires]
  have hSFa : K.arity sF = (argWires (D.code sF)).length := by
    rw [cacheArity hK sF, length_argWires]
  have hSXa : K.arity sX = (argWires (D.code sX)).length := by
    rw [cacheArity hK sX, length_argWires]
  have hSXargW : argWires (D.code sX) =
      (argWires (D.code sT)).map (dagParLeft N N) ++
      (argWires (D.code sF)).map (Circuit.shiftCodeWire (N + N) (D.code sT).1.length ∘
        dagParRight N N) ++
      (argWires (D.code par)).map (Circuit.compCodeWire (N + N) (D.code hs)) := by
    rw [show argWires (D.code sX) = argWires ((D.code sX).1, []) from rfl, hSXGates,
      argWires_append_fst, hParHGates, argWires_append_fst, argWires_map_dagRelabel,
      argWires_map_dagRelabel, argWires_map_dagRelabel]
    rfl
  have hSXage : K.arity sT + K.arity sF ≤ K.arity sX := by
    rw [hSXa, hSXargW, List.length_append, List.length_append, List.length_map, List.length_map,
      hSTa, hSFa]
    omega
  have hHsOutGe : ∀ w ∈ (D.code hs).2, N + N ≤ w := by
    intro w hw
    have hge := allGates_spec hD hB hs hAGhs w hw
    rw [D.inputs_of_getElem? hxHs, DagNode.inputs, h2N] at hge
    exact hge
  have hCompGe : ∀ w, N + N ≤ Circuit.compCodeWire (N + N) (D.code hs) w := by
    intro w
    simp only [Circuit.compCodeWire]
    split_ifs with hlt
    · have hmem : (D.code hs).2[w] ∈ (D.code hs).2 := List.getElem_mem hlt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact hHsOutGe _ hmem
    · omega
  -- Both queries locate the same leaf interval, with different weights for the cut.
  let covers (d count u : ℕ) :=
    let q := count - 1
    q < 2 ^ (d - 1) ∧ 2 * q * r ≤ u ∧ u < (2 * q + 2) * r
  let count := countSortLeaves (sortTraceChildren D)
  have left (weight : ℕ → ℕ) {i u v : ℕ} (hi : i < weight sT) (hu : u < N + N)
      (he : dagParLeft N N v = u)
      (child : v < 2 ^ (d' + 1) * r → covers (d' + 1) (count weight (d' + 1) sT (i + 1)) v) :
      covers (d' + 2) (count weight (d' + 2) sX (i + 1)) u := by
    have hv : v < N := by unfold dagParLeft at he; split at he <;> omega
    have heq : u = v := by simpa [dagParLeft, hv] using he.symm
    have h := child (by rwa [hpow1])
    dsimp only [covers, count] at h ⊢
    rw [countSortLeaves, hpar, heq]
    simp only [show i + 1 ≤ weight sT from hi, ↓reduceIte]
    exact ⟨by simp at h ⊢; omega, h.2.1, h.2.2⟩
  have offset (q : ℕ) : 2 * (2 ^ d' + q) * r = N + 2 * q * r := by
    rw [← hpow1, pow_succ]; ring
  have offsetEnd (q : ℕ) : (2 * (2 ^ d' + q) + 2) * r = N + (2 * q + 2) * r := by
    rw [Nat.add_mul, offset, Nat.add_assoc, ← Nat.add_mul]
  have right (weight : ℕ → ℕ) (spec : LeafCountSpec (d' + 1) (weight sF)
      (count weight (d' + 1) sF)) {i u v : ℕ} (hlo : weight sT ≤ i)
      (hi : i < weight sT + weight sF) (hu : u < N + N)
      (he : (Circuit.shiftCodeWire (N + N) (D.code sT).1.length ∘ dagParRight N N) v = u)
      (child : v < 2 ^ (d' + 1) * r →
        covers (d' + 1) (count weight (d' + 1) sF (i - weight sT + 1)) v) :
      covers (d' + 2) (count weight (d' + 2) sX (i + 1)) u := by
    simp only [Function.comp_apply, Circuit.shiftCodeWire, dagParRight] at he
    have hv : v < N ∧ u = N + v := by split_ifs at he <;> omega
    have h := child (by rw [hpow1]; exact hv.1)
    have hpos := spec.pos (i - weight sT + 1) (by omega)
    dsimp only [covers, count] at h hpos ⊢
    rw [countSortLeaves, hpar]
    simp only [show ¬ i + 1 ≤ weight sT by omega, show i + 1 ≤ weight sT + weight sF from hi,
      ↓reduceIte, show i + 1 - weight sT = i - weight sT + 1 by omega]
    rw [Nat.add_sub_assoc hpos, hv.2]
    refine ⟨by simp at h ⊢; omega, ?_, ?_⟩
    · rw [offset]; omega
    · rw [offsetEnd]; omega
  refine ⟨hL.gates.step hR.gates hpar hSXge, hL.args.step hR.args hpar hSXage, ?_, ?_, ?_⟩
  · intro g op args hg u hu huLt
    rw [hpow2] at huLt
    rw [hSXGates, List.getElem?_append] at hg
    by_cases hg1 : g < (D.code parH).1.length
    · simp only [hg1, ↓reduceIte] at hg
      rw [hParHGates, List.getElem?_append] at hg
      rw [hParHGates, List.length_append, List.length_map, List.length_map] at hg1
      by_cases hgL : g < (D.code sT).1.length
      · simp only [List.length_map, hgL, ↓reduceIte, List.getElem?_map] at hg
        obtain ⟨⟨op0, args0⟩, hx, he⟩ := Option.map_eq_some_iff.mp hg
        simp only [dagRelabel_mk, Prod.mk.injEq] at he
        rw [← he.2] at hu
        obtain ⟨v, hv, heq⟩ := List.mem_map.mp hu
        exact left K.size (i := g) (by omega) huLt heq (hL.gate_wires g op0 args0 hx v hv)
      · simp only [List.length_map, hgL, ↓reduceIte, List.getElem?_map] at hg
        obtain ⟨⟨op0, args0⟩, hx, he⟩ := Option.map_eq_some_iff.mp hg
        simp only [dagRelabel_mk, Prod.mk.injEq] at he
        rw [← he.2] at hu
        obtain ⟨v, hv, heq⟩ := List.mem_map.mp hu
        refine right K.size hR.gates (i := g) (by omega) (by omega) huLt heq ?_
        rw [hSTlen]
        exact hR.gate_wires _ op0 args0 hx v hv
    · simp only [hg1, ↓reduceIte, List.getElem?_map] at hg
      obtain ⟨⟨_, _⟩, _, he⟩ := Option.map_eq_some_iff.mp hg
      simp only [dagRelabel_mk, Prod.mk.injEq] at he
      rw [← he.2] at hu
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
      exact absurd huLt (hCompGe v).not_gt
  · intro k u hk huLt
    rw [hpow2] at huLt
    rw [hSXargW, List.getElem?_append] at hk
    simp only [List.length_append, List.length_map] at hk
    split at hk
    · rw [List.getElem?_append, List.length_map] at hk
      split at hk
      · rw [List.getElem?_map] at hk
        obtain ⟨v, hx, he⟩ := Option.map_eq_some_iff.mp hk
        exact left K.arity (i := k) (by omega) huLt he (hL.arg_wires k v hx)
      · rw [List.getElem?_map] at hk
        obtain ⟨v, hx, he⟩ := Option.map_eq_some_iff.mp hk
        refine right K.arity hR.args (i := k) (by omega) (by omega) huLt he ?_
        rw [hSTa]
        exact hR.arg_wires _ v hx
    · rw [List.getElem?_map] at hk
      obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp hk
      exact absurd huLt (hCompGe v).not_gt
  · intro q hq u hu1 hu2
    have inHalf {j v : ℕ} (hj : j < 2 ^ d') (hv : v < (2 * j + 2) * r) : v < N := by
      rw [← hpow1, pow_succ]
      exact hv.trans_le (Nat.mul_le_mul_right r (by omega))
    by_cases hqL : q < 2 ^ d'
    · obtain ⟨k, hkLt, hkEq, hkLeaf⟩ := hL.leaf_hit q (by simpa using hqL) u hu1 hu2
      refine ⟨k, lt_of_lt_of_le hkLt (by omega), ?_, ?_⟩
      · have huLtN := inHalf hqL hu2
        rw [hSXargW,
          List.getElem?_append_left
            (by simp only [List.length_append, List.length_map, ← hSTa]; omega),
          List.getElem?_append_left (by simp only [List.length_map, ← hSTa]; omega),
          List.getElem?_map, hkEq]
        simp [dagParLeft, huLtN]
      · unfold findLeafForArg countSortLeaves; rw [hpar]; dsimp only
        simp only [show k + 1 ≤ K.arity sT by omega, ↓reduceIte]
        exact hkLeaf
    · set q' := q - 2 ^ d'
      have hq'Lt : q' < 2 ^ d' := by
        have hq2 : q < 2 ^ d' + 2 ^ d' := by simpa [h2d] using hq
        omega
      have hqEq : q = 2 ^ d' + q' := by omega
      rw [hqEq, offset] at hu1
      rw [hqEq, offsetEnd] at hu2
      have hu'1 : 2 * q' * r ≤ u - N := by omega
      have hu'2 : u - N < (2 * q' + 2) * r := by omega
      obtain ⟨k', hk'Lt, hk'Eq, hk'Leaf⟩ := hR.leaf_hit q' (by simpa using hq'Lt) (u - N) hu'1 hu'2
      refine ⟨K.arity sT + k', lt_of_lt_of_le (by omega) hSXage, ?_, ?_⟩
      · have hu'LtN := inHalf hq'Lt hu'2
        rw [hSXargW,
          List.getElem?_append_left
            (by simp only [List.length_append, List.length_map, ← hSTa, ← hSFa]; omega),
          List.getElem?_append_right (by simp only [List.length_map, ← hSTa]; omega),
          List.getElem?_map,
          show K.arity sT + k' - ((argWires (D.code sT)).map (dagParLeft N N)).length = k'
            by simp only [List.length_map, ← hSTa]; omega,
          hk'Eq]
        simp only [Option.map_some, Function.comp_apply, Circuit.shiftCodeWire, dagParRight,
          hu'LtN, ↓reduceIte, show N + (u - N) < N + N by omega, Option.some.injEq]
        omega
      · unfold findLeafForArg countSortLeaves; rw [hpar]; dsimp only
        simp only [show ¬ K.arity sT + k' + 1 ≤ K.arity sT by omega,
          show K.arity sT + k' + 1 ≤ K.arity sT + K.arity sF by omega, ↓reduceIte,
          show K.arity sT + k' + 1 - K.arity sT = k' + 1 by omega, hk'Leaf]
        omega

/-- The last two chains of a nontrivial sort both use the parallel pair from the
preceding sort. The node equations also record the intermediate wires used for gate counts. -/
private def SortChainNodes (D : AugDag) (r d sT sF sX : ℕ) : Prop :=
  let n := arity (d + 1)
  let a := sortTraceSize (d + 1)
  let b := BitonicSort.mergeTraceSize (d + 2)
  ∃ (hs mX w1 inner par idn w2 parH : ℕ),
    D.nodes[sX]? = some (.comp ((n + n) * r) w1 inner) ∧
    D.nodes[w1]? = some (.wire ((a + a) * 2 + (b * 2 + (n + n) * r))
      (((a + a) + b) * 2 + (n + n) * r) idE) ∧
    D.nodes[inner]? = some (.comp ((n + n) * r) par hs) ∧
    D.nodes[par]? = some (.parallel ((a + a) * 2) ((n + n) * r) idn mX) ∧
    D.nodes[idn]? = some (.wire ((a + a) * 2) ((a + a) * 2) idE) ∧
    D.nodes[hs]? = some (.comp ((n + n) * r) w2 parH) ∧
    D.nodes[w2]? = some (.wire (a * 2 + n * r + (a * 2 + n * r)) ((a + a) * 2 + (n + n) * r)
      (DagSort.collectExpr a a n r)) ∧
    D.nodes[parH]? = some (.parallel (n * r) (n * r) sT sF)

private theorem SortChainNodes.children {D : AugDag} {r d sT sF sX : ℕ}
    (nodes : SortChainNodes D r d sT sF sX) : sortTraceChildren D sX = some (sT, sF) := by
  obtain ⟨_, _, _, _, _, _, _, _, hxSX, -, hxIn, -, -, hxHs, -, hxParH⟩ := nodes
  simp [sortTraceChildren, compChild?, parallelChildren?, hxSX, hxIn, hxHs, hxParH]

private theorem buildSortTraceAux_chains {D : AugDag} {r cmpT cmpF d : ℕ} {st : DagState}
    (hIn : (DagState.buildSortTraceAux r cmpT cmpF (d + 2) st).1.InDag D) :
    let res := DagState.buildSortTraceAux r cmpT cmpF (d + 2) st
    let prev := DagState.buildSortTraceAux r cmpT cmpF (d + 1) st
    prev.1.InDag D ∧
      SortChainNodes D r d prev.2.2.2.1 prev.2.2.2.2 res.2.2.2.1 ∧
      SortChainNodes D r d prev.2.2.2.1 prev.2.2.2.2 res.2.2.2.2 := by
  refine buildSortTraceAux_succ_cases hIn ?_
  clear hIn
  intro n mt sts s0 mT mF sT sF hPrev hIn0 s1 lT hL1 hIn1 s2 lF hL2 hIn2
    s3 hmT hH1 hIn3 s4 hmF hH2 hIn4 s5 mT' hC1 hIn5 s6 mF' hC2 hIn6
    s7 hs hHs hIn7 s8 sT' hS1 hIn8 s9 sF' hS2 hIn hres
  rw [hres, hPrev]
  dsimp only
  -- Peel `hs = buildHalves sts sts n r sT sF`
  dsimp only [DagState.buildHalves] at hHs
  rcases hh1 : s6.push (.parallel (n * r) (n * r) sT sF) with ⟨sh1, parH⟩
  rcases hh2 : sh1.push (.wire (sts * 2 + n * r + (sts * 2 + n * r))
      ((sts + sts) * 2 + (n + n) * r) (DagSort.collectExpr sts sts n r)) with ⟨sh2, w2⟩
  simp only [hh1, hh2] at hHs
  obtain ⟨-, hxParH, hxW2, hxHs⟩ := dag_pushes hIn7 [hh1, hh2, hHs]
  have mkStep : ∀ (sx sy : DagState) (mX sX : ℕ),
      sx.buildChain ((n + n) * r) (sts + sts) (BitonicSort.mergeTraceSize (d + 2))
        (n + n) (n + n) r hs mX = (sy, sX) → sy.InDag D →
      SortChainNodes D r d sT sF sX := by
    intro sx sy mX sX hch hInY
    dsimp only [DagState.buildChain] at hch
    rcases hc1 : sx.push (.wire ((sts + sts) * 2) ((sts + sts) * 2) idE) with ⟨sc1, idn⟩
    rcases hc2 : sc1.push (.parallel ((sts + sts) * 2) ((n + n) * r) idn mX) with ⟨sc2, par⟩
    rcases hc3 : sc2.push (.comp ((n + n) * r) par hs) with ⟨sc3, inner⟩
    rcases hc4 : sc3.push (.wire ((sts + sts) * 2 + (BitonicSort.mergeTraceSize (d + 2) * 2 +
        (n + n) * r)) (((sts + sts) + BitonicSort.mergeTraceSize (d + 2)) * 2 + (n + n) * r)
        idE) with ⟨sc4, w1⟩
    simp only [hc1, hc2, hc3, hc4] at hch
    obtain ⟨-, hxIdn, hxPar, hxIn, hxW1, hxSX⟩ := dag_pushes hInY [hc1, hc2, hc3, hc4, hch]
    exact ⟨hs, mX, w1, inner, par, idn, w2, parH, hxSX, hxW1, hxIn, hxPar, hxIdn,
      hxHs, hxW2, hxParH⟩
  exact ⟨hIn0, mkStep s7 s8 mT' sT' hS1 hIn8, mkStep s8 s9 mF' sF' hS2 hIn⟩

/-- Every `buildSortTraceAux` at depth `d ≥ 1` satisfies `SortLeafSpec` and `AllGatesTrue`. -/
theorem buildSortTraceAux_leafSpec {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {k r cmpT cmpF : ℕ} {key : Fin k → Fin r}
    (hr : 0 < r)
    (hcmpT : D.nodes[cmpT]? = some (.leaf (r + r) (comparator key true).code))
    (hcmpF : D.nodes[cmpF]? = some (.leaf (r + r) (comparator key false).code)) :
    ∀ d (st : DagState), 1 ≤ d →
      (DagState.buildSortTraceAux r cmpT cmpF d st).1.InDag D →
      let roots := sortTraceRoots (DagState.buildSortTraceAux r cmpT cmpF d st)
      SortLeafSpec D K r d roots.1 ∧ SortLeafSpec D K r d roots.2 ∧
        AllGatesTrue D roots.1 ∧ AllGatesTrue D roots.2 := by
  have hT : D.code cmpT = (comparator key true).code := by
    rw [hD.code_eq hcmpT]; rfl
  have hF : D.code cmpF = (comparator key false).code := by
    rw [hD.code_eq hcmpF]; rfl
  have hcpT := comparator_props key true
  have hcpF := comparator_props key false
  have hAG_T : AllGatesTrue D cmpT := allGates_leaf hD hcmpT hcpT.1
  have hAG_F : AllGatesTrue D cmpF := allGates_leaf hD hcmpF hcpF.1
  intro d
  induction d with
  | zero => intro _ hd; omega
  | succ d' ih =>
    cases d' with
    | zero =>
      intro st _ hIn
      have hcode := buildSortTraceAux_one_code_eq hD hT hF hIn
      have hInv := buildSortTraceAux_invariants hD hB hK (budget := 1) hAG_T hAG_F
        (outPreBound_leaf_nodup hcmpT hcpT.2.1) (outPreBound_leaf_nodup hcmpF hcpF.2.1)
        (argPrevOk_leaf hcmpT) (argPrevOk_leaf hcmpF) 1 st hIn
      set res := DagState.buildSortTraceAux r cmpT cmpF 1 st
      have mkOne : ∀ (node cmp : ℕ) (b : Bool), (D.code node).1 = (D.code cmp).1 →
          D.code cmp = (comparator key b).code → SortLeafSpec D K r 1 node := by
        intro node cmp b h1 hC
        have hcp := comparator_props key b
        have h0mem : 0 ∈ argWires (D.code node) := by
          have : argWires (D.code node) = argWires (comparator key b).code := by
            simp only [argWires, h1, hC]
          rw [this]; exact hcp.2.2 0 (by omega)
        have hApos : 1 ≤ K.arity node := by
          rw [cacheArity hK node, ← length_argWires]
          exact List.length_pos_iff_exists_mem.2 ⟨0, h0mem⟩
        have hSpos : 1 ≤ K.size node := by
          rw [(hK node).1]
          cases hg : (D.code node).1 with
          | nil => simp [argWires, hg] at h0mem
          | cons _ _ => simp
        refine ⟨.one hSpos, .one hApos,
          fun g op args _ u _ huLt => by unfold findLeafForGate countSortLeaves; simp; omega,
          fun k u _ huLt => by unfold findLeafForArg countSortLeaves; simp; omega,
          fun q hq u hu1 hu2 => by
            have hq0 : q = 0 := by simp at hq; omega
            subst hq0
            have huMem : u ∈ argWires (D.code node) := by
              have : argWires (D.code node) = argWires (comparator key b).code := by
                simp only [argWires, h1, hC]
              rw [this]; exact hcp.2.2 u (by omega)
            obtain ⟨idx, hidxLt, hidxEq⟩ := List.mem_iff_getElem.1 huMem
            refine ⟨idx, by rw [cacheArity hK node, ← length_argWires]; exact hidxLt,
              by rw [List.getElem?_eq_getElem hidxLt, hidxEq], ?_⟩
            unfold findLeafForArg countSortLeaves; simp⟩
      exact ⟨mkOne res.2.2.2.1 cmpT true hcode.1 hT, mkOne res.2.2.2.2 cmpF false hcode.2 hF,
        (hInv.2 le_rfl).2.2.1, (hInv.2 le_rfl).2.2.2.1⟩
    | succ d'' =>
      intro st _ hIn
      obtain ⟨hPrev, hT', hF'⟩ := buildSortTraceAux_chains hIn
      obtain ⟨hL, hR, hGL, hGR⟩ := ih st (by omega) hPrev
      have mkStep {sT sF sX : ℕ} (nodes : SortChainNodes D r d'' sT sF sX)
          (hl : SortLeafSpec D K r (d'' + 1) sT) (hr : SortLeafSpec D K r (d'' + 1) sF)
          (hgl : AllGatesTrue D sT) (hgr : AllGatesTrue D sF) :
          SortLeafSpec D K r (d'' + 2) sX ∧ AllGatesTrue D sX := by
        have hch := nodes.children
        obtain ⟨hs, mX, w1, inner, par, idn, w2, parH, hxSX, hxW1, hxIn, hxPar, hxIdn,
          hxHs, hxW2, hxParH⟩ := nodes
        have hAGhs := allGates_comp_right hD hxHs (allGates_parallel hD hxParH hgl hgr)
        exact ⟨buildSortTraceAux_step_leafSpec hD hB hK hAGhs hch
          ⟨w1, inner, par, idn, w2, parH, hxSX, hxW1, hxIn, hxPar, hxIdn, hxHs, hxW2, hxParH⟩
          hl hr, allGates_comp_right hD hxSX (allGates_comp_right hD hxIn hAGhs)⟩
      obtain ⟨hST, hGT⟩ := mkStep hT' hL hR hGL hGR
      obtain ⟨hSF, hGF⟩ := mkStep hF' hL hR hGL hGR
      exact ⟨hST, hSF, hGT, hGF⟩

/-! ### Section 4: `buildAugmentedGraphRaw_sameExcept` and flat-code comparison at `D.root` -/

private def augTailBuilder (writL : ClockLeaves) (r w n t pc adviceLen origClock idOut0 pins0
    subIdx : ℕ) (s : DagState) : DagState × ℕ :=
  let W := w + 1
  let kOrig := RowAdjacency.busWidth r W pc t
  let u := writerTicks W n t
  let kWriter := RowAdjacency.busWidth 40 W 0 u
  let x := PublicClock.clockWidth (OutputBuses.rowWidth r kOrig) (W + 1) t
  let y := PublicClock.clockWidth (OutputBuses.rowWidth 40 kWriter) (W + 1) u
  let o := t * ((r + 2) * 1) + t * EventOutput.outputWidth W + 1
  let c := u * ((40 + 2) * 1)
  let v := c + u * EventOutput.outputWidth W
  let nReads := Jobs.Writer.StreamPipeline.bitCount W n t
  let outW := (o + v) + nReads
  let d := Nat.clog 2 (adviceLen + t)
  let inpA := t * (((W + 1) + W) + 1)
  let (s, tc) := s.buildTraceCheck d (W + 1) W
  let (s, atc) := s.push (.comp inpA tc subIdx)
  let (s, chk0) := s.push (.comp (t * ((r + 2) * 1) + t * EventOutput.outputWidth W) atc pins0)
  let (s, app0) :=
    s.push (.append (t * ((r + 2) * 1) + t * EventOutput.outputWidth W) idOut0 chk0)
  let (s, orig) := s.push (.comp x app0 origClock)
  let (s, writ) := s.buildEventCircuitryRaw 40 W kWriter u writL
  let (s, clkOut) := s.buildClockOutputs x y nReads orig writ
  let (s, idOutW) := s.push (.wire outW outW idE)
  let (s, wIn) := s.push (.wire outW (t * 3 + (u * EventOutput.probeWidth W + nReads))
    (DagWires.writerInputsExpr (t * 3) o c u w (DagWires.writerSourceExpr r W t)))
  let (s, wChk) := s.buildAugmentedWriterCheck (a := W + 1) (w := w) (t * 3) u nReads []
    (DagWires.writerSourceExpr r W t) (writerBase r W t)
  let (s, chkW) := s.push (.comp outW wChk wIn)
  let (s, appW) := s.push (.append outW idOutW chkW)
  s.push (.comp ((x + y) + nReads) appW clkOut)

private theorem pureBuilder_augTail (writL : ClockLeaves)
    (r w n t pc adviceLen origClock idOut0 pins0 subIdx : ℕ) :
    PureBuilder (augTailBuilder writL r w n t pc adviceLen origClock idOut0 pins0 subIdx) := by
  obtain ⟨t1, r1, h1⟩ := pureBuilder_buildTraceCheck (Nat.clog 2 (adviceLen + t)) ((w + 1) + 1)
    (w + 1)
  obtain ⟨t2, r2, h2⟩ := pureBuilder_buildEventCircuitryRaw 40 (w + 1)
    (RowAdjacency.busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t)) (writerTicks (w + 1) n t) writL
  obtain ⟨t4, r4, h4⟩ := pureBuilder_buildAugmentedWriterCheck (a := (w + 1) + 1) (w := w) (t * 3)
    (writerTicks (w + 1) n t) (Jobs.Writer.StreamPipeline.bitCount (w + 1) n t) []
    (DagWires.writerSourceExpr r (w + 1) t) (writerBase r (w + 1) t)
  dsimp only at h1 h2 h4
  refine pureBuilder_of_eq fun s => ?_
  simp only [augTailBuilder, h1, DagState.push, dummyState, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate, Nat.zero_add]
  set n1 := s.nodes.length + (t1 s.nodes.length).length
  simp only [h2, List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    Nat.zero_add]
  set orig := n1 + 1 + 1 + 1
  set writ := r2 (orig + 1)
  obtain ⟨t3, r3, h3⟩ := pureBuilder_buildClockOutputs
    (PublicClock.clockWidth (OutputBuses.rowWidth r (RowAdjacency.busWidth r (w + 1) pc t))
      ((w + 1) + 1) t)
    (PublicClock.clockWidth (OutputBuses.rowWidth 40
      (RowAdjacency.busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t)))
      ((w + 1) + 1) (writerTicks (w + 1) n t))
    (Jobs.Writer.StreamPipeline.bitCount (w + 1) n t) orig writ
  dsimp only at h3
  simp only [h3, h4, List.append_assoc, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate, Nat.zero_add, drop_replicate_append]

/-- Any two `buildAugmentedGraphRaw` calls differing only in their advice slice produce DAGs with
identical `nodes.length`, `root`, `subIdx`, `cache`, `allGates`, identical nodes at all
`i ≠ subIdx`, and the expected `.subst` node at `subIdx`. -/
theorem buildAugmentedGraphRaw_sameExcept (origL writL : ClockLeaves)
    (r w n t pc adviceLen base₁ base₂ : ℕ) (addrs₁ vals₁ addrs₂ vals₂ : List ℕ) :
    let res₁ := DagState.buildAugmentedGraphRaw origL writL r w n t pc adviceLen base₁ addrs₁ vals₁
    let res₂ := DagState.buildAugmentedGraphRaw origL writL r w n t pc adviceLen base₂ addrs₂ vals₂
    let D₁ := res₁.1
    let D₂ := res₂.1
    let subIdx := res₁.2
    let W := w + 1
    let d := Nat.clog 2 (adviceLen + t)
    let RW := ((W + 1) + d) + (((W + 1) + (W + W)) + 1)
    res₁.2 = res₂.2 ∧ D₁.root = D₂.root ∧ D₁.nodes.length = D₂.nodes.length ∧
      (∀ i, i ≠ subIdx → D₁.nodes[i]? = D₂.nodes[i]?) ∧
      D₁.cache = D₂.cache ∧ D₁.allGates = D₂.allGates ∧
      D₁.nodes[subIdx]? = some (.subst (t * (((W + 1) + W) + 1)) (arity d * RW)
        (DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base₁ addrs₁ vals₁)) := by
  dsimp only
  set W := w + 1
  set kOrig := RowAdjacency.busWidth r W pc t
  set d := Nat.clog 2 (adviceLen + t)
  set inpA := t * (((W + 1) + W) + 1)
  set midA := arity d * (((W + 1) + d) + (((W + 1) + (W + W)) + 1))
  set expr₁ := DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base₁ addrs₁ vals₁
  set expr₂ := DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base₂ addrs₂ vals₂
  have hEq : ∀ (base : ℕ) (addrs vals : List ℕ),
      DagState.buildAugmentedGraphRaw origL writL r w n t pc adviceLen base addrs vals =
        let (s1, origClock) := DagState.empty.buildEventCircuitryRaw r W kOrig t origL
        let (s2, idOut0) := s1.push (.wire (t * ((r + 2) * 1) + t * EventOutput.outputWidth W)
          (t * ((r + 2) * 1) + t * EventOutput.outputWidth W) idE)
        let (s3, pins0) := s2.push (.wire (t * ((r + 2) * 1) + t * EventOutput.outputWidth W)
          (t * EventOutput.probeWidth W) (DagWires.probePinsExpr (t * ((r + 2) * 1)) W))
        let (s4, subIdx) := s3.push (.subst inpA midA
          (DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base addrs vals))
        let (sFin, root) := augTailBuilder writL r w n t pc adviceLen origClock idOut0 pins0
          subIdx s4
        (sFin.toDag root, subIdx) := by
    intro base addrs vals
    simp only [DagState.buildAugmentedGraphRaw, DagState.buildCheckMemorySlice,
      DagState.buildAdviceTraceCheckSlice, augTailBuilder, W, kOrig, d, inpA, midA]
  rw [hEq base₁ addrs₁ vals₁, hEq base₂ addrs₂ vals₂]
  rcases h1 : DagState.empty.buildEventCircuitryRaw r W kOrig t origL with ⟨s1, origClock⟩
  rcases h2 : s1.push (.wire (t * ((r + 2) * 1) + t * EventOutput.outputWidth W)
    (t * ((r + 2) * 1) + t * EventOutput.outputWidth W) idE) with ⟨s2, idOut0⟩
  rcases h3 : s2.push (.wire (t * ((r + 2) * 1) + t * EventOutput.outputWidth W)
    (t * EventOutput.probeWidth W) (DagWires.probePinsExpr (t * ((r + 2) * 1)) W)) with ⟨s3, pins0⟩
  simp only [h2, h3]
  set subIdx := s3.nodes.length
  obtain ⟨tailFn, retFn, hTail⟩ := pureBuilder_augTail writL r w n t pc adviceLen origClock idOut0
    pins0 subIdx
  have h4₁ : s3.push (.subst inpA midA expr₁) = (⟨s3.nodes ++ [.subst inpA midA expr₁]⟩, subIdx) :=
    rfl
  have h4₂ : s3.push (.subst inpA midA expr₂) = (⟨s3.nodes ++ [.subst inpA midA expr₂]⟩, subIdx) :=
    rfl
  rw [show DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base₁ addrs₁ vals₁ = expr₁ from rfl,
    show DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base₂ addrs₂ vals₂ = expr₂ from rfl,
    h4₁, h4₂]
  dsimp only
  rw [hTail, hTail]
  simp only [DagState.toDag, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  set tail := tailFn (subIdx + 1)
  set rootN := retFn (subIdx + 1)
  set D₁ : AugDag := ⟨s3.nodes ++ [.subst inpA midA expr₁] ++ tail, rootN⟩
  set D₂ : AugDag := ⟨s3.nodes ++ [.subst inpA midA expr₂] ++ tail, rootN⟩
  have hlen : D₁.nodes.length = D₂.nodes.length := by simp [D₁, D₂]
  have hne : ∀ i, i ≠ subIdx → D₁.nodes[i]? = D₂.nodes[i]? := by
    intro i hi
    dsimp only [D₁, D₂]
    by_cases hlt1 : i < subIdx
    · simp only [List.append_assoc, List.getElem?_append_left hlt1]
    · rw [List.getElem?_append_right
            (show (s3.nodes ++ [DagNode.subst inpA midA expr₁]).length ≤ i by simp; omega),
          List.getElem?_append_right
            (show (s3.nodes ++ [DagNode.subst inpA midA expr₂]).length ≤ i by simp; omega)]
      simp only [List.length_append, List.length_cons, List.length_nil]
  have hs1 : D₁.nodes[subIdx]? = some (.subst inpA midA expr₁) := by
    dsimp only [D₁]
    rw [List.getElem?_append_left (by simp [subIdx]),
      List.getElem?_append_right (show s3.nodes.length ≤ subIdx from le_rfl), Nat.sub_self]
    rfl
  have hs2 : D₂.nodes[subIdx]? = some (.subst inpA midA expr₂) := by
    dsimp only [D₂]
    rw [List.getElem?_append_left (by simp [subIdx]),
      List.getElem?_append_right (show s3.nodes.length ≤ subIdx from le_rfl), Nat.sub_self]
    rfl
  have hca := cache_allGates_eq_of_subst_diff hlen hne hs1 hs2
  exact ⟨trivial, trivial, trivial, hne, hca.1, hca.2, hs1⟩

private theorem inDag_realizes {s : DagState} {D : AugDag} (hWF : s.WF) (hIn : s.InDag D)
    {i n m : ℕ} {C : Circuit signature n m} (hC : s.Has i C) : D.Realizes i C := by
  have he : s.Extends ⟨D.nodes⟩ := hIn
  exact DagState.toDag_realizes (he.has hWF hC) D.root

private theorem augmentedDagSlice_eq_raw
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (adviceLen base : ℕ) (addrs vals : List ℕ) :
    let W := w + 1
    let kOrig := RowAdjacency.busWidth r W pc t
    let u := writerTicks W n t
    let kWriter := RowAdjacency.busWidth 40 W 0 u
    augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen base addrs vals =
      (DagState.buildAugmentedGraphRaw
        (ClockLeaves.ofFamilies emit addr sel cmp family alu W kOrig p)
        (ClockLeaves.ofFamilies emit addr sel cmp family alu W kWriter (writerInstructions dst))
        r w n t pc adviceLen base addrs vals).1 := rfl

private theorem push_spec_of_eq {s s' : DagState} {x : AugNode} {i : ℕ}
    (h : s.push x = (s', i)) :
    s.Extends s' ∧ s'.nodes.length = s.nodes.length + 1 ∧ i = s.nodes.length := by
  simpa only [h] using
    And.intro (s.push_extends x) (And.intro (s.push_length x) (s.push_index x))

private abbrev SliceCode := List (Circuits.Boolean.Op × List ℕ) × List ℕ

/-- The part of the flat circuit that stays fixed when the advice slice varies.
Only the substitution feeding the trace check changes. -/
private structure SliceSpine where
  x : ℕ
  y : ℕ
  inputs : ℕ
  outputs : ℕ
  probeWidth : ℕ
  traceWidth : ℕ
  orig : SliceCode
  pins : List ℕ
  trace : SliceCode
  writer : SliceCode
  reads : List ℕ
  check : SliceCode

namespace SliceSpine

private def subst (S : SliceSpine) (e : SubstExpr) : SliceCode :=
  ([(.const false, []), (.const true, [])],
    (List.range S.traceWidth).map fun i => dagSubstWire S.probeWidth (e.eval i))

private def clock (S : SliceSpine) (e : SubstExpr) : SliceCode :=
  let checked := Circuit.compCode S.outputs
    (Circuit.compCode S.probeWidth S.trace (S.subst e)) ([], S.pins)
  let main := Circuit.compCode S.x
    (Circuit.appendCode S.outputs ([], List.range S.outputs) checked) S.orig
  let left := Circuit.compCode (S.x + S.y) main ([], List.range S.x)
  let both := Circuit.compCode S.inputs (Circuit.appendCode (S.x + S.y) left S.writer)
    ([], List.range (S.x + S.y))
  Circuit.appendCode S.inputs both ([], S.reads)

private def code (S : SliceSpine) (e : SubstExpr) : SliceCode :=
  Circuit.compCode S.inputs S.check (S.clock e)

private def shift (S : SliceSpine) (i : ℕ) : ℕ :=
  Circuit.compCodeWire S.inputs (([], List.range (S.x + S.y)) : SliceCode)
    (Circuit.compCodeWire (S.x + S.y) (([], List.range S.x) : SliceCode) i)

private def mapWire (S : SliceSpine) (e : SubstExpr) (i : ℕ) : ℕ :=
  S.shift (Circuit.compCodeWire S.x S.orig
    (Circuit.compCodeWire S.outputs (([], S.pins) : SliceCode)
      (Circuit.compCodeWire S.probeWidth (S.subst e) i)))

private def tailGates (S : SliceSpine) (e : SubstExpr) : List (Circuits.Boolean.Op × List ℕ) :=
  S.writer.1.map (dagRelabel
    (Circuit.compCodeWire S.inputs (([], List.range (S.x + S.y)) : SliceCode) ∘
      Circuit.shiftCodeWire (S.x + S.y) (S.orig.1.length + (2 + S.trace.1.length)))) ++
    S.check.1.map (dagRelabel (Circuit.compCodeWire S.inputs (S.clock e)))

private theorem subst_wire (S : SliceSpine) (e : SubstExpr) (i : ℕ) :
    Circuit.compCodeWire S.probeWidth (S.subst e) i =
      if i < S.traceWidth then dagSubstWire S.probeWidth (e.eval i)
      else S.probeWidth + 2 + (i - S.traceWidth) := by
  by_cases h : i < S.traceWidth
  · simp [Circuit.compCodeWire, subst, h, List.getD_eq_getElem?_getD]
  · simp [Circuit.compCodeWire, subst, h]

/-- All trace outputs come from gates, so no substituted input is a clock output. -/
private theorem clock_wire_eq (S : SliceSpine) (e f : SubstExpr)
    (h : ∀ i ∈ S.trace.2, S.traceWidth ≤ i) :
    Circuit.compCodeWire S.inputs (S.clock e) = Circuit.compCodeWire S.inputs (S.clock f) := by
  have hout :
      S.trace.2.map (Circuit.compCodeWire S.probeWidth (S.subst e)) =
      S.trace.2.map (Circuit.compCodeWire S.probeWidth (S.subst f)) := by
    refine List.map_congr_left fun i hi => ?_
    simp only [S.subst_wire, not_lt.mpr (h i hi), ↓reduceIte]
  have hlen : (S.clock e).1.length = (S.clock f).1.length := by
    simp only [clock, Circuit.appendCode, Circuit.compCode, List.length_append, List.length_map]
    rfl
  have houtputs : (S.clock e).2 = (S.clock f).2 := by
    simp only [clock, Circuit.appendCode, Circuit.compCode, List.length_append, List.length_map,
      hout]
    rfl
  funext i
  simp only [Circuit.compCodeWire, hlen, houtputs]

private theorem gates (S : SliceSpine) (e : SubstExpr) :
    (S.code e).1 = S.orig.1.map (dagRelabel S.shift) ++
      [(.const false, []), (.const true, [])] ++
      S.trace.1.map (dagRelabel (S.mapWire e)) ++ S.tailGates e := by
  have hrel : ∀ (f : ℕ → ℕ) (l : List (Circuits.Boolean.Op × List ℕ)),
      l.map (fun g => (g.1, g.2.map f)) = l.map (dagRelabel f) := fun _ _ => rfl
  have hcomp : ∀ (f g : ℕ → ℕ) (l : List (Circuits.Boolean.Op × List ℕ)),
      (l.map (dagRelabel g)).map (dagRelabel f) =
        l.map (dagRelabel (f ∘ g)) := by
    intro f g l
    rw [List.map_map]
    exact List.map_congr_left fun a _ => by cases a; simp [dagRelabel_mk]
  have hconst : ∀ (f : ℕ → ℕ),
      ([(.const false, []), (.const true, [])] : List (Circuits.Boolean.Op × List ℕ)).map
        (dagRelabel f) = [(.const false, []), (.const true, [])] := fun _ => rfl
  have hzero : ∀ n, Circuit.shiftCodeWire n 0 = id := by
    intro n; funext u; simp [Circuit.shiftCodeWire]
  have hid : ∀ (l : List (Circuits.Boolean.Op × List ℕ)),
      l.map (fun g => (g.1, g.2)) = l := fun l => by simp
  rw [code, Circuit.compCode, hrel]
  have hsub : (S.subst e).1 = [(.const false, []), (.const true, [])] := rfl
  simp only [clock, Circuit.appendCode, Circuit.compCode, hsub, hrel, List.length_append,
    List.length_map, List.length_cons, List.length_nil, List.map_nil, List.nil_append,
    List.append_nil, Nat.zero_add, hzero, hid, List.map_id, List.map_append, hcomp, hconst,
    List.append_assoc, tailGates]
  rfl

private theorem lift_wire (S : SliceSpine) (hp : S.pins.length = S.probeWidth)
    (ho : S.orig.2.length = S.outputs) (v : ℕ) :
    S.shift (Circuit.compCodeWire S.x S.orig
      (Circuit.compCodeWire S.outputs (([], S.pins) : SliceCode) (S.probeWidth + v))) =
        S.inputs + S.orig.1.length + v := by
  simp only [shift, Circuit.compCodeWire, hp, ho, List.length_nil, List.length_range]
  split_ifs <;> omega

private theorem mapWire_inr (S : SliceSpine) (hp : S.pins.length = S.probeWidth)
    (ho : S.orig.2.length = S.outputs) (e : SubstExpr) (i : ℕ) (c : Bool)
    (hi : i < S.traceWidth) (he : e.eval i = .inr c) :
    S.mapWire e i = S.inputs + S.orig.1.length + if c then 1 else 0 := by
  simp only [mapWire, S.subst_wire, hi, ↓reduceIte, he, dagSubstWire, Sum.elim_inr]
  exact S.lift_wire hp ho _

private theorem mapWire_congr (S : SliceSpine) (e f : SubstExpr) (i : ℕ)
    (h : i < S.traceWidth → e.eval i = f.eval i) : S.mapWire e i = S.mapWire f i := by
  unfold mapWire
  rw [S.subst_wire, S.subst_wire]
  split <;> simp_all only

private theorem args (S : SliceSpine) (e : SubstExpr) :
    argWires (S.code e) = (argWires S.orig).map S.shift ++
      (argWires S.trace).map (S.mapWire e) ++ argWires (S.tailGates e, []) := by
  rw [show argWires (S.code e) = argWires ((S.code e).1, []) from rfl, S.gates,
    argWires_append_fst, argWires_append_fst, argWires_append_fst,
    argWires_map_dagRelabel, argWires_map_dagRelabel]
  rw [show argWires ([(.const false, []), (.const true, [])], []) = [] from rfl, List.append_nil]
  rfl

end SliceSpine

private def sliceSpine
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (hfit : WriterFits r (w + 1) n t) (adviceLen : ℕ) : SliceSpine :=
  let W := w + 1
  let kOrig := RowAdjacency.busWidth r W pc t
  let u := writerTicks W n t
  let kWriter := RowAdjacency.busWidth 40 W 0 u
  let x := PublicClock.clockWidth (OutputBuses.rowWidth r kOrig) (W + 1) t
  let y := PublicClock.clockWidth (OutputBuses.rowWidth 40 kWriter) (W + 1) u
  let o := t * ((r + 2) * 1) + t * EventOutput.outputWidth W + 1
  let c := u * ((40 + 2) * 1)
  let v := c + u * EventOutput.outputWidth W
  let nReads := Jobs.Writer.StreamPipeline.bitCount W n t
  let outW := (o + v) + nReads
  let d := Nat.clog 2 (adviceLen + t)
  let RW := ((W + 1) + d) + (((W + 1) + (W + W)) + 1)
  let inpA := t * (((W + 1) + W) + 1)
  let midA := arity d * RW
  let outW0 := t * ((r + 2) * 1) + t * EventOutput.outputWidth W
  let wIn := DagWires.writerInputsExpr (t * 3) o c u w (DagWires.writerSourceExpr r W t)
  let wChk := Jobs.augmentedWriterCheck (W + 1) w (t * 3) u nReads []
    (writerSource r W t (hfit.of_le (Nat.le_add_right _ _))) (writerReadAddress r W n t hfit)
  { x, y
    inputs := (x + y) + nReads
    outputs := outW0
    probeWidth := inpA
    traceWidth := midA
    orig := (EventOutput.circuitry emit addr sel cmp family alu W kOrig t
      (PublicBuses.word_le_busWidth r W pc t) p).code
    pins := (List.range (t * EventOutput.probeWidth W)).map
      (DagWires.probePinsExpr (t * ((r + 2) * 1)) W).eval
    trace := (Probe.traceCheck d (W + 1) W).code
    writer := Circuit.compCode (x + y) (writerClock emit addr sel cmp family alu W n t dst).code
      ([], (List.range y).map (shiftE x).eval)
    reads := (List.range nReads).map (shiftE (x + y)).eval
    check := Circuit.appendCode outW ([], List.range outW)
      (Circuit.compCode outW wChk.code
        ([], (List.range (t * 3 + (u * EventOutput.probeWidth W + nReads))).map wIn.eval)) }

/-- Locate the sort rooted inside a trace check. Its projection and payload pin are wires,
so the same decomposition also identifies the initial segment of the gate list. -/
private theorem buildTraceCheck_sort {D : AugDag} {s4 s5 : DagState} {d W tcN : ℕ}
    (hr5 : s4.buildTraceCheck d (W + 1) W = (s5, tcN)) (hIn5 : s5.InDag D) :
    let RW := ((W + 1) + d) + (((W + 1) + (W + W)) + 1)
    let midA := arity d * RW
    let key : Fin ((W + 1) + d) → Fin RW := Fin.castAdd (((W + 1) + (W + W)) + 1)
    ∃ (st2 st3 : DagState) (cmpT cmpF mT mF stN sF adjN midN pinN srtN projN : ℕ),
      DagState.buildSortTraceAux RW cmpT cmpF d st2 = (st3, mT, mF, stN, sF) ∧ st3.InDag D ∧
      D.nodes[cmpT]? = some (.leaf (RW + RW) (comparator key true).code) ∧
      D.nodes[cmpF]? = some (.leaf (RW + RW) (comparator key false).code) ∧
      D.nodes[tcN]? = some (.comp midA adjN midN) ∧
      D.nodes[midN]? = some (.comp midA pinN srtN) ∧
      D.nodes[pinN]? = some (.wire midA (2 ^ d * (((W + 1) + (W + W)) + 1))
        (payloadPinExpr ((W + 1) + d) (((W + 1) + (W + W)) + 1))) ∧
      D.nodes[srtN]? = some (.comp midA projN stN) ∧
      D.nodes[projN]? = some (.wire (sortTraceSize d * 2 + midA) midA
        (shiftE (sortTraceSize d * 2))) := by
  let RW := ((W + 1) + d) + (((W + 1) + (W + W)) + 1)
  let midA := arity d * RW
  dsimp only [DagState.buildTraceCheck, DagState.buildBitonicSort, DagState.buildSortTrace] at hr5
  set key : Fin ((W + 1) + d) → Fin RW := Fin.castAdd (((W + 1) + (W + W)) + 1)
  rcases ht1 : s4.push (.leaf (RW + RW) (comparator key true).code) with ⟨st1, cmpT⟩
  rcases ht2 : st1.push (.leaf (RW + RW) (comparator key false).code) with ⟨st2, cmpF⟩
  rcases ht3 : DagState.buildSortTraceAux RW cmpT cmpF d st2 with ⟨st3, mT, mF, stN, sF⟩
  rcases ht4 : st3.push (.wire (sortTraceSize d * 2 + arity d * RW) (arity d * RW)
    (shiftE (sortTraceSize d * 2))) with ⟨st4, projN⟩
  rcases ht5 : st4.push (.comp (arity d * RW) projN stN) with ⟨st5, srtN⟩
  rcases ht6 : st5.push (.wire midA (2 ^ d * (((W + 1) + (W + W)) + 1))
    (payloadPinExpr ((W + 1) + d) (((W + 1) + (W + W)) + 1))) with ⟨st6, pinN⟩
  rcases ht7 : st6.push (.comp midA pinN srtN) with ⟨st7, midN⟩
  rcases ht8 : st7.push (.leaf 2 (Circuit.oneGate (σ := signature) .and id).code) with ⟨st8, opN⟩
  rcases ht9 : st8.push (.leaf (2 ^ d * (((W + 1) + (W + W)) + 1))
    (Formula.const (n := 2 ^ d * (((W + 1) + (W + W)) + 1)) true).toCircuit.code) with
    ⟨st9, unitN⟩
  rcases ht10 : st9.push (.balanced (2 ^ d * (((W + 1) + (W + W)) + 1)) opN unitN (2 ^ d)
    (.adjacentRow (2 ^ d) (W + 1) W)) with ⟨st10, adjN⟩
  rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10] at hr5
  dsimp only at hr5
  obtain ⟨hInSt3, hxProj, hxSrt, hxPin, hxMid, -, -, -, hxTc⟩ :=
    dag_pushes hIn5 [ht4, ht5, ht6, ht7, ht8, ht9, ht10, hr5]
  have hInSt2 := (pureBuilder_buildSortTraceAux ..).inDag ht3 hInSt3
  obtain ⟨-, hxCmpT, hxCmpF⟩ := dag_pushes hInSt2 [ht1, ht2]
  exact ⟨st2, st3, cmpT, cmpF, mT, mF, stN, sF, adjN, midN, pinN, srtN, projN, ht3,
    hInSt3, hxCmpT, hxCmpF, hxTc, hxMid, hxPin, hxSrt, hxProj⟩

/-- The trace-check subprogram is present for every slice. When there are at least
two ticks, the sort leaves also determine the gate and argument windows. -/
private theorem augmentedDagSlice_decomp
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (hfit : WriterFits r (w + 1) n t)
    (adviceLen base : ℕ) (addrs vals : List ℕ)
    (D : AugDag)
    (hDeq : D = augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base addrs vals) :
    let S := sliceSpine emit addr sel cmp family alu w n t p pc dst hfit adviceLen
    let K := D.cache
    let W := w + 1
    let d := Nat.clog 2 (adviceLen + t)
    let RW := ((W + 1) + d) + (((W + 1) + (W + W)) + 1)
    let subIdx := augmentedDagAdviceSubIdx t p
    let origClock := subIdx - 3
    let atc := subIdx + 12 + 39 * d
    let expr := DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base addrs vals
    (∃ (s₄ s₅ : DagState) (tc : ℕ),
      s₄.buildTraceCheck d (W + 1) W = (s₅, tc) ∧
      D.nodes[atc]? = some (.comp (t * (W + 1 + W + 1)) tc subIdx) ∧ s₅.InDag D) ∧
    (2 ≤ t → ∃ stN, sortTraceOfAtc D atc = some stN ∧ SortLeafSpec D K RW d stN ∧
      D.code D.root = S.code expr ∧ D.code origClock = S.orig ∧
      (∀ w' ∈ S.trace.2, S.traceWidth ≤ w') ∧
      S.trace.1.take (K.size stN) = (D.code stN).1 ∧
      (∀ g, K.size stN ≤ g → ∀ op args, S.trace.1[g]? = some (op, args) →
        ∀ w' ∈ args, S.traceWidth ≤ w') ∧
      (argWires S.trace).take (K.arity stN) = argWires (D.code stN) ∧
      (∀ j, K.arity stN ≤ j → ∀ w', (argWires S.trace)[j]? = some w' → S.traceWidth ≤ w') ∧
      D.Realizes origClock (EventOutput.circuitry emit addr sel cmp family alu W
        (RowAdjacency.busWidth r W pc t) t (PublicBuses.word_le_busWidth r W pc t) p)) := by
  dsimp only
  set S := sliceSpine emit addr sel cmp family alu w n t p pc dst hfit adviceLen
  set K := D.cache
  set W := w + 1
  set kOrig := RowAdjacency.busWidth r W pc t
  set u := writerTicks W n t
  set kWriter := RowAdjacency.busWidth 40 W 0 u
  set x := PublicClock.clockWidth (OutputBuses.rowWidth r kOrig) (W + 1) t
  set y := PublicClock.clockWidth (OutputBuses.rowWidth 40 kWriter) (W + 1) u
  set o := t * ((r + 2) * 1) + t * EventOutput.outputWidth W + 1
  set c := u * ((40 + 2) * 1)
  set v := c + u * EventOutput.outputWidth W
  set nReads := Jobs.Writer.StreamPipeline.bitCount W n t
  set outW := (o + v) + nReads
  set origL := ClockLeaves.ofFamilies emit addr sel cmp family alu W kOrig p
  set writL :=
    ClockLeaves.ofFamilies emit addr sel cmp family alu W kWriter (writerInstructions dst)
  set d := Nat.clog 2 (adviceLen + t)
  set RW := ((W + 1) + d) + (((W + 1) + (W + W)) + 1)
  set inpA := t * (((W + 1) + W) + 1)
  set midA := arity d * RW
  set outW0 := t * ((r + 2) * 1) + t * EventOutput.outputWidth W
  set subIdx := augmentedDagAdviceSubIdx t p
  set origClock := subIdx - 3
  set atc := subIdx + 12 + 39 * d
  set inp := (x + y) + nReads
  set expr := DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base addrs vals
  have hDraw : D = (DagState.buildAugmentedGraphRaw origL writL r w n t pc adviceLen base
      addrs vals).1 := hDeq.trans (augmentedDagSlice_eq_raw emit addr sel cmp family alu
        w n t p pc dst adviceLen base addrs vals)
  have hV := augmentedDagSlice_valid emit addr sel cmp family alu w n t p pc dst hfit
    adviceLen base addrs vals
  dsimp only at hV
  rw [← hDeq] at hV
  have hKD : K.Valid D := D.cache_valid
  -- Retain the node indices only while walking the raw builder.
  rcases hr1 : DagState.empty.buildEventCircuitryRaw r W kOrig t origL with ⟨s1, origClockN⟩
  have h1Spec := DagState.buildEventCircuitryRaw_spec DagState.empty_valid emit addr sel cmp
    family alu W kOrig t (PublicBuses.word_le_busWidth r W pc t) p
  rw [show ClockLeaves.ofFamilies emit addr sel cmp family alu W kOrig p = origL from rfl,
    hr1] at h1Spec
  obtain ⟨-, v1, horigClk, hlen1⟩ := h1Spec
  have h1len : s1.nodes.length = 102 + 68 * batchLookupCircuit.depth t (pcBits p.length) := by
    simpa [DagState.empty] using hlen1
  have horigClkIdx : origClockN = origClock := by
    -- The original clock is the last node pushed by the event builder.
    have hidx : origClockN = s1.nodes.length - 1 := by
      dsimp only [DagState.buildEventCircuitryRaw] at hr1
      obtain ⟨-, hlen, hidx⟩ := push_spec_of_eq hr1
      rw [hlen, hidx, Nat.add_sub_cancel]
    dsimp only [origClock, subIdx, augmentedDagAdviceSubIdx]; omega
  rcases hr2 : s1.push (.wire outW0 outW0 idE) with ⟨s2, idOut0⟩
  rcases hr3 : s2.push (.wire outW0 (t * EventOutput.probeWidth W)
    (DagWires.probePinsExpr (t * ((r + 2) * 1)) W)) with ⟨s3, pins0⟩
  rcases hr4 : s3.push (.subst inpA midA expr) with ⟨s4, subN⟩
  obtain ⟨-, h4len, h4i⟩ := push_spec_of_eq hr4
  -- Unfold `buildTraceCheck`
  rcases hr5 : s4.buildTraceCheck d (W + 1) W with ⟨s5, tcN⟩
  rcases hr6 : s5.push (.comp inpA tcN subN) with ⟨s6, atcN⟩
  have hv2_has := DagState.push_id v1 outW0; rw [hr2] at hv2_has
  have hv3_has := DagState.push_wire_of_realizes hv2_has.1
    (DagWires.probePinsExpr (t * ((r + 2) * 1)) W)
    (Circuit.wiring signature (EventOutput.probePins (t * ((r + 2) * 1)) t W))
    (Dag.realizes_probePins (DagState.push_getElem?_self s2 _)); rw [hr3] at hv3_has
  have hfn : ∀ o : Fin midA, ∃ f : Fin inpA ⊕ Bool, expr.eval o.val = f.map Fin.val id := by
    intro o
    rcases he : expr.eval o.val with p' | b'
    · exact ⟨.inl ⟨p', DagWires.adviceSubstSliceExpr_inl_lt (W + 1) W adviceLen t base
        addrs vals o.val o.isLt p' he⟩, by simp⟩
    · exact ⟨.inr b', by simp⟩
  have hv4_has := DagState.push_subst hv3_has.1 expr (fun o => (hfn o).choose)
    (fun o => (hfn o).choose_spec); rw [hr4] at hv4_has
  have h5Spec := DagState.buildTraceCheck_spec hv4_has.1 d (W + 1) W
  rw [hr5] at h5Spec
  dsimp only at h5Spec
  obtain ⟨-, v5, htcHas, h5len⟩ := h5Spec
  rcases hr7 : s6.push (.comp outW0 atcN pins0) with ⟨s7, chk0⟩
  rcases hr8 : s7.push (.append outW0 idOut0 chk0) with ⟨s8, app0⟩
  rcases hr9 : s8.push (.comp x app0 origClockN) with ⟨s9, origN⟩
  rcases hr10 : s9.buildEventCircuitryRaw 40 W kWriter u writL with ⟨s10, writN⟩
  rcases hr11 : s10.push (.wire (x + y) x idE) with ⟨s11, ca1⟩
  rcases hr12 : s11.push (.comp (x + y) origN ca1) with ⟨s12, left1⟩
  rcases hr13 : s12.push (.wire (x + y) y (shiftE x)) with ⟨s13, na1⟩
  rcases hr14 : s13.push (.comp (x + y) writN na1) with ⟨s14, right1⟩
  rcases hr15 : s14.push (.append (x + y) left1 right1) with ⟨s15, app1⟩
  rcases hr16 : s15.push (.wire inp (x + y) idE) with ⟨s16, ca2⟩
  rcases hr17 : s16.push (.comp inp app1 ca2) with ⟨s17, mid1⟩
  rcases hr18 : s17.push (.wire inp nReads (shiftE (x + y))) with ⟨s18, na2⟩
  rcases hr19 : s18.push (.append inp mid1 na2) with ⟨s19, clkOutN⟩
  rcases hr20 : s19.push (.wire outW outW idE) with ⟨s20, idOutW⟩
  rcases hr21 : s20.push (.wire outW (t * 3 + (u * EventOutput.probeWidth W + nReads))
    (DagWires.writerInputsExpr (t * 3) o c u w (DagWires.writerSourceExpr r W t))) with ⟨s21, wIn⟩
  rcases hr22 : s21.buildAugmentedWriterCheck (a := W + 1) (w := w) (t * 3) u nReads []
    (DagWires.writerSourceExpr r W t) (writerBase r W t) with ⟨s22, wChk⟩
  rcases hr23 : s22.push (.comp outW wChk wIn) with ⟨s23, chkW⟩
  rcases hr24 : s23.push (.append outW idOutW chkW) with ⟨s24, appW⟩
  rcases hr25 : s24.push (.comp inp appW clkOutN) with ⟨s25, rootN⟩
  have hAtc : s3.buildAdviceTraceCheckSlice (W + 1) W t adviceLen base addrs vals =
      ((s6, atcN), subN) := by
    simp only [DagState.buildAdviceTraceCheckSlice,
      show DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base addrs vals = expr from rfl,
      show Nat.clog 2 (adviceLen + t) = d from rfl,
      show t * (((W + 1) + W) + 1) = inpA from rfl,
      show arity d * (((W + 1) + d) + (((W + 1) + (W + W)) + 1)) = midA from rfl,
      hr4, hr5, hr6]
  have hChk : s1.buildCheckMemorySlice x (t * ((r + 2) * 1)) t W adviceLen base addrs vals
      origClockN = ((s9, origN), subN) := by
    simp only [DagState.buildCheckMemorySlice,
      show t * ((r + 2) * 1) + t * EventOutput.outputWidth W = outW0 from rfl,
      hr2, hr3, hAtc, hr7, hr8, hr9]
  have hChecked := DagState.buildCheckMemorySlice_has (adviceLen := adviceLen) (base := base)
    v1 addrs vals horigClk
  change s1.Extends (s1.buildCheckMemorySlice x (t * ((r + 2) * 1)) t W adviceLen base
    addrs vals origClockN).1.1 ∧ _ at hChecked
  rw [hChk] at hChecked
  obtain ⟨_, v9, ⟨_, horig⟩, hsub, _⟩ := hChecked
  have hsubNIdx : subN = subIdx := by
    dsimp only [subIdx, augmentedDagAdviceSubIdx] at hsub ⊢
    omega
  have hatcNIdx : atcN = atc := by
    rw [(push_spec_of_eq hr6).2.2, h5len, h4len, ← h4i, hsubNIdx]
  have hClk : s10.buildClockOutputs x y nReads origN writN = (s19, clkOutN) := by
    simp only [DagState.buildClockOutputs, show (x + y) + nReads = inp from rfl,
      hr11, hr12, hr13, hr14, hr15, hr16, hr17, hr18, hr19]
  have hRaw : DagState.buildAugmentedGraphRaw origL writL r w n t pc adviceLen base addrs vals =
      (s25.toDag rootN, subN) := by
    simp only [DagState.buildAugmentedGraphRaw,
      show w + 1 = W from rfl, show RowAdjacency.busWidth r W pc t = kOrig from rfl,
      show writerTicks W n t = u from rfl, show RowAdjacency.busWidth 40 W 0 u = kWriter from rfl,
      show PublicClock.clockWidth (OutputBuses.rowWidth r kOrig) (W + 1) t = x from rfl,
      show PublicClock.clockWidth (OutputBuses.rowWidth 40 kWriter) (W + 1) u = y from rfl,
      show t * ((r + 2) * 1) + t * EventOutput.outputWidth W + 1 = o from rfl,
      show u * ((40 + 2) * 1) = c from rfl,
      show c + u * EventOutput.outputWidth W = v from rfl,
      show Jobs.Writer.StreamPipeline.bitCount W n t = nReads from rfl,
      show (o + v) + nReads = outW from rfl, show (x + y) + nReads = inp from rfl,
      hr1, hChk, hr10, hClk, hr20, hr21, hr22, hr23, hr24, hr25]
  rw [hRaw] at hDraw; dsimp only at hDraw
  have hIn25 : s25.InDag D := by rw [hDraw]; exact DagState.inDag_toDag _ _
  obtain ⟨hIn24, hxRoot⟩ := hIn25.of_push hr25
  have hre : D.root = rootN := by rw [hDraw]; rfl
  rw [← hre] at hxRoot
  obtain ⟨hIn22, hxChkW, hxAppW⟩ := dag_pushes hIn24 [hr23, hr24]
  have hIn21 := (pureBuilder_buildAugmentedWriterCheck ..).inDag hr22 hIn22
  obtain ⟨hIn10, hxCa1, hxLeft1, hxNa1, hxRight1, hxApp1, hxCa2, hxMid1, hxNa2, hxClkOut,
    hxIdOutW, hxWIn⟩ :=
    dag_pushes hIn21 [hr11, hr12, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21]
  have hIn9 := (pureBuilder_buildEventCircuitryRaw ..).inDag hr10 hIn10
  obtain ⟨hIn5, hxAtc, hxChk0, hxApp0, hxOrig⟩ := dag_pushes hIn9 [hr6, hr7, hr8, hr9]
  refine ⟨⟨s4, s5, tcN, hr5, ?_, hIn5⟩, ?_⟩
  · rw [← hatcNIdx, ← hsubNIdx]
    exact hxAtc
  intro ht
  have hIn4 := (pureBuilder_buildTraceCheck ..).inDag hr5 hIn5
  obtain ⟨hIn1, hxIdOut0, hxPins0, hxSub⟩ := dag_pushes hIn4 [hr2, hr3, hr4]
  obtain ⟨st2, st3, cmpT, cmpF, mT, mF, stN, sF, adjN, midN, pinN, srtN, projN, ht3,
    hInSt3, hxCmpT, hxCmpF, hxTc, hxMid, hxPin, hxSrt, hxProj⟩ := buildTraceCheck_sort hr5 hIn5
  have hdPos : 1 ≤ d := le_trans (by decide : 1 ≤ Nat.clog 2 2) (Nat.clog_mono_right 2 (by omega))
  have hLeaf := buildSortTraceAux_leafSpec hV.1 hV.2.1 hKD (by omega) hxCmpT hxCmpF d st2 hdPos
    (by rw [ht3]; exact hInSt3)
  rw [ht3] at hLeaf; dsimp only at hLeaf
  have hAGst : AllGatesTrue D stN := hLeaf.2.2.1
  have hAGsrt : AllGatesTrue D srtN := allGates_comp_right hV.1 hxSrt hAGst
  have hAGmid : AllGatesTrue D midN := allGates_comp_right hV.1 hxMid hAGsrt
  have hAGtc : AllGatesTrue D tcN := allGates_comp_right hV.1 hxTc hAGmid
  have hMidGates : (D.code midN).1 = (D.code stN).1 := by
    rw [hV.1.code_eq hxMid, DagNode.eval, hV.1.code_eq hxPin, DagNode.eval, Boolean.compCode,
      Circuit.compCode, List.map_nil, List.append_nil, hV.1.code_eq hxSrt, DagNode.eval,
      hV.1.code_eq hxProj, DagNode.eval, Boolean.compCode, Circuit.compCode, List.map_nil,
      List.append_nil]
  have hTcGates : (D.code tcN).1 = (D.code stN).1 ++
      (D.code adjN).1.map (dagRelabel (Circuit.compCodeWire midA (D.code midN))) := by
    rw [hV.1.code_eq hxTc, DagNode.eval, Boolean.compCode, Circuit.compCode, hMidGates]; rfl
  have hTcArgs : argWires (D.code tcN) = argWires (D.code stN) ++
      (argWires (D.code adjN)).map (Circuit.compCodeWire midA (D.code midN)) := by
    rw [show argWires (D.code tcN) = argWires ((D.code tcN).1, []) from rfl, hTcGates,
      argWires_append_fst, argWires_map_dagRelabel]; rfl
  have hMidCompGe : ∀ w', midA ≤ Circuit.compCodeWire midA (D.code midN) w' := by
    intro w'
    simp only [Circuit.compCodeWire]
    split_ifs with hlt
    · have hmem : (D.code midN).2[w'] ∈ (D.code midN).2 := List.getElem_mem hlt
      have hget : (D.code midN).2[w']? = some (D.code midN).2[w'] := List.getElem?_eq_getElem hlt
      rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
      have hge := allGates_spec hV.1 hV.2.1 midN hAGmid _ hmem
      rwa [D.inputs_of_getElem? hxMid, DagNode.inputs] at hge
    · omega
  -- `Realizes` facts for `origClock`, `tcN`, `writN`, `wChk`:
  have hRealOrig : D.Realizes origClock (EventOutput.circuitry emit addr sel cmp family alu W
      kOrig t (PublicBuses.word_le_busWidth r W pc t) p) := by
    rw [← horigClkIdx]
    exact inDag_realizes v1.1 hIn1 horigClk
  have hRealTc : D.Realizes tcN (Probe.traceCheck d (W + 1) W) :=
    inDag_realizes v5.1 hIn5 htcHas
  have h10Spec := DagState.buildEventCircuitryRaw_spec v9 emit addr sel cmp family alu W
    kWriter u (PublicBuses.word_le_busWidth 40 W 0 u) (writerInstructions dst)
  rw [show ClockLeaves.ofFamilies emit addr sel cmp family alu W kWriter
    (writerInstructions dst) = writL from rfl, hr10] at h10Spec
  obtain ⟨e10, v10, hwritHas, _⟩ := h10Spec
  have hRealWrit : D.Realizes writN (writerClock emit addr sel cmp family alu W n t dst) :=
    inDag_realizes v10.1 hIn10 hwritHas
  have h11Spec := DagState.buildClockOutputs_spec (n := nReads) v10
    (e10.has v9.1 horig) hwritHas
  rw [hClk] at h11Spec
  obtain ⟨_, v19, _, _⟩ := h11Spec
  have hv20 := DagState.push_id v19 outW; rw [hr20] at hv20
  have hv21 := DagState.push_wire hv20.1
    (DagWires.writerInputsExpr (t * 3) o c u w (DagWires.writerSourceExpr r W t))
    (EventOutput.writerInputs (t * 3) o c u w nReads (writerSourceIndex r W t))
    (DagWires.eval_writerInputsExpr (writerSourceIndex r W t)
      (DagWires.eval_writerSourceExpr r W t)); rw [hr21] at hv21
  have h22Spec := DagState.buildAugmentedWriterCheck_spec (a := W + 1) (w := w) hv21.1
    (t * 3) u nReads ([] : List (Fin (2 ^ (W + 1)) × Fin (2 ^ (w + 1))))
    (writerSource r W t (hfit.of_le (Nat.le_add_right _ _))) (DagWires.writerSourceExpr r W t)
    (fun j => DagWires.eval_writerSourceExpr r W t j)
    (writerReadAddress r W n t hfit) (writerBase r W t) (fun _ => rfl)
  rw [hr22] at h22Spec; dsimp only at h22Spec
  obtain ⟨_, v22, hwChkHas, _⟩ := h22Spec
  have hRealWChk : D.Realizes wChk (Jobs.augmentedWriterCheck (W + 1) w (t * 3) u nReads []
      (writerSource r W t (hfit.of_le (Nat.le_add_right _ _)))
      (writerReadAddress r W n t hfit)) :=
    inDag_realizes v22.1 hIn22 hwChkHas
  have hTrace : D.code tcN = S.trace := hRealTc.code
  refine ⟨stN, ?_, hLeaf.1, ?_, hRealOrig.code, ?_, ?_, ?_, ?_, ?_, hRealOrig⟩
  · rw [← hatcNIdx]
    simp [sortTraceOfAtc, compChild?, hxAtc, hxTc, hxMid, hxSrt]
  · have hid : idE.eval = id := by funext i; simp [idE, WireExpr.eval_affine]
    rw [hV.1.code_eq hxRoot, DagNode.eval, hV.1.code_eq hxAppW, DagNode.eval,
      hV.1.code_eq hxIdOutW, DagNode.eval, hV.1.code_eq hxChkW, DagNode.eval,
      hRealWChk.code, hV.1.code_eq hxWIn, DagNode.eval, hV.1.code_eq hxClkOut, DagNode.eval,
      hV.1.code_eq hxMid1, DagNode.eval, hV.1.code_eq hxNa2, DagNode.eval,
      hV.1.code_eq hxCa2, DagNode.eval, hV.1.code_eq hxApp1, DagNode.eval,
      hV.1.code_eq hxRight1, DagNode.eval, hRealWrit.code, hV.1.code_eq hxNa1, DagNode.eval,
      hV.1.code_eq hxLeft1, DagNode.eval, hV.1.code_eq hxCa1, DagNode.eval,
      hV.1.code_eq hxOrig, DagNode.eval, horigClkIdx, hRealOrig.code,
      hV.1.code_eq hxApp0, DagNode.eval, hV.1.code_eq hxIdOut0, DagNode.eval,
      hV.1.code_eq hxChk0, DagNode.eval, hV.1.code_eq hxPins0, DagNode.eval,
      hV.1.code_eq hxAtc, DagNode.eval, hRealTc.code, hV.1.code_eq hxSub, DagNode.eval]
    simp only [DagWireMap.wire, hid, List.map_id, SubstExpr.subst_eq_eval]
    rfl
  · rw [← hTrace]
    intro w' hw'
    have hge := allGates_spec hV.1 hV.2.1 tcN hAGtc w' hw'
    rwa [D.inputs_of_getElem? hxTc, DagNode.inputs] at hge
  · rw [← hTrace, hTcGates, (hKD stN).1, List.take_left]
  · intro g hg op args hget w' hw'
    rw [← hTrace, hTcGates, List.getElem?_append_right (by rw [← (hKD stN).1]; exact hg),
      List.getElem?_map] at hget
    obtain ⟨⟨_, _⟩, _, he⟩ := Option.map_eq_some_iff.mp hget
    simp only [dagRelabel_mk, Prod.mk.injEq] at he
    rw [← he.2, List.mem_map] at hw'
    obtain ⟨u, _, rfl⟩ := hw'
    exact hMidCompGe u
  · rw [← hTrace, hTcArgs, cacheArity hKD stN, ← length_argWires, List.take_left]
  · intro j hj w' hget
    rw [← hTrace, hTcArgs, List.getElem?_append_right
      (by rw [length_argWires, ← cacheArity hKD stN]; exact hj), List.getElem?_map] at hget
    obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp hget
    exact hMidCompGe u

/-- Locate the trace-check subprogram even when the trace has fewer than two ticks. -/
theorem augmentedDagSlice_traceCheck
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (hfit : WriterFits r (w + 1) n t) (adviceLen base : ℕ) (addrs vals : List ℕ) :
    let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen base addrs vals
    let W := w + 1
    let d := Nat.clog 2 (adviceLen + t)
    let sub := augmentedDagAdviceSubIdx t p
    ∃ (s₄ s₅ : DagState) (tc : ℕ),
      s₄.buildTraceCheck d (W + 1) W = (s₅, tc) ∧
      D.nodes[sub + 12 + 39 * d]? = some (.comp (t * (W + 1 + W + 1)) tc sub) ∧ s₅.InDag D :=
  (augmentedDagSlice_decomp emit addr sel cmp family alu w n t p pc dst hfit
    adviceLen base addrs vals _ rfl).1

/-- The original clock keeps its code. Together with the sorting trace it fits
inside the root, both for gates and for argument slots. -/
theorem augmentedDagSlice_clock_trace
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    (adviceLen base : ℕ) (addrs vals : List ℕ) :
    let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base addrs vals
    let W := w + 1
    let kOrig := RowAdjacency.busWidth r W pc t
    let subIdx := augmentedDagAdviceSubIdx t p
    let orig := subIdx - 3
    let atc := subIdx + 12 + 39 * Nat.clog 2 (adviceLen + t)
    let K := D.cache
    D.Realizes orig (EventOutput.circuitry emit addr sel cmp family alu W kOrig t
      (PublicBuses.word_le_busWidth r W pc t) p) ∧
      ∀ st, sortTraceOfAtc D atc = some st →
        K.size orig + K.size st ≤ K.size D.root ∧ K.arity orig + K.arity st ≤ K.arity D.root := by
  intro D W kOrig subIdx orig atc K
  obtain ⟨st, hST, _, hCode, hOrig, _, hGates, _, hArgs, _, hOrigR⟩ :=
    (augmentedDagSlice_decomp emit addr sel cmp family alu w n t p pc dst hfit
      adviceLen base addrs vals D rfl).2 ht
  refine ⟨hOrigR, ?_⟩
  intro i hi
  obtain rfl := Option.some.inj (hi.symm.trans hST)
  have hK : K.Valid D := D.cache_valid
  constructor
  · rw [(hK orig).1, (hK i).1, (hK D.root).1, hCode, SliceSpine.gates, hOrig, ← hGates]
    simp only [List.length_take, List.length_append, List.length_map]
    omega
  · rw [cacheArity hK orig, cacheArity hK i, cacheArity hK D.root,
      ← length_argWires, ← length_argWires,
      ← length_argWires, hCode, SliceSpine.args, hOrig, ← hArgs]
    simp only [List.length_take, List.length_append, List.length_map]
    omega

/-- A changed entry of a mapped block must come from that block, at the same index
in both source lists. -/
private theorem mappedBlock_ne {α β : Type} {pre post : List β} {l : List α}
    {f g : α → β} {j off : ℕ} (hp : pre.length = off)
    (hne : (pre ++ l.map f ++ post)[j]? ≠ (pre ++ l.map g ++ post)[j]?) :
    off ≤ j ∧ ∃ u, l[j - off]? = some u ∧ f u ≠ g u ∧
      (pre ++ l.map f ++ post)[j]? = some (f u) ∧
      (pre ++ l.map g ++ post)[j]? = some (g u) := by
  simp only [List.getElem?_append, List.length_append, List.length_map, hp] at hne ⊢
  split_ifs at hne ⊢ with hj hk <;> try exact absurd rfl hne
  simp only [List.getElem?_map] at hne ⊢
  cases he : l[j - off]? with
  | none => simp [he] at hne
  | some u =>
    simp only [he, Option.map_some, ne_eq, Option.some.injEq] at hne
    exact ⟨by omega, u, rfl, hne, rfl, rfl⟩

private theorem getElem?_mappedBlock {α β : Type} {pre : List β} {l ys : List α}
    {off len j : ℕ} (hp : pre.length = off) (ht : l.take len = ys) (hl : ys.length = len)
    (hj : j < len) (f : α → β) (post : List β) :
    (pre ++ l.map f ++ post)[off + j]? = ys[j]?.map f := by
  have h : j < l.length := by
    rw [← hl, ← ht] at hj
    rw [List.length_take] at hj
    exact hj.trans_le (min_le_right ..)
  rw [List.getElem?_append_left (by rw [List.length_append, hp, List.length_map]; omega),
    List.getElem?_append_right (by omega), hp, Nat.add_sub_cancel_left,
    List.getElem?_map, ← ht, List.getElem?_take_of_lt hj]

/-- Two slices have the same consumer layout. Their advice substitutions may
change individual wires inside the sorting trace. -/
private structure SliceAgreement (D₁ D₂ : AugDag) (st subIdx d RW w0 : ℕ)
    (expr₁ expr₂ : SubstExpr) : Prop where
  earlier₁ : D₁.ChildrenEarlier
  earlier₂ : D₂.ChildrenEarlier
  root₁ : D₁.root < D₁.nodes.length
  root₂ : D₂.root < D₂.nodes.length
  trace : sortTraceOfAtc D₁ (subIdx + 12 + 39 * d) = some st
  leaves : SortLeafSpec D₁ D₁.cache RW d st
  gates : (D₁.code D₁.root).1.length = (D₂.code D₂.root).1.length
  outputs : (D₁.code D₁.root).2 = (D₂.code D₂.root).2
  arguments : (argWires (D₁.code D₁.root)).length = (argWires (D₂.code D₂.root)).length
  /-- Gate indices outside the trace are unaffected. -/
  gate_out : ∀ g, (g < D₁.cache.size (subIdx - 3) + 2 ∨
      D₁.cache.size (subIdx - 3) + 2 + D₁.cache.size st ≤ g) →
    (D₁.code D₁.root).1[g]? = (D₂.code D₂.root).1[g]?
  /-- Inside the trace only the two rows of the relevant leaf matter. -/
  gate_in : ∀ g, g < D₁.cache.size st →
    (let q := findLeafForGate D₁ D₁.cache d st (g + 1) - 1
     ∀ o, 2 * q * RW ≤ o → o < (2 * q + 2) * RW → expr₁.eval o = expr₂.eval o) →
    (D₁.code D₁.root).1[D₁.cache.size (subIdx - 3) + 2 + g]? =
      (D₂.code D₂.root).1[D₁.cache.size (subIdx - 3) + 2 + g]?
  arg_out : ∀ j, (j < D₁.cache.arity (subIdx - 3) ∨
      D₁.cache.arity (subIdx - 3) + D₁.cache.arity st ≤ j) →
    (argWires (D₁.code D₁.root))[j]? = (argWires (D₂.code D₂.root))[j]?
  arg_in : ∀ j, j < D₁.cache.arity st →
    (let q := findLeafForArg D₁ D₁.cache d st (j + 1) - 1
     ∀ o, 2 * q * RW ≤ o → o < (2 * q + 2) * RW → expr₁.eval o = expr₂.eval o) →
    (argWires (D₁.code D₁.root))[D₁.cache.arity (subIdx - 3) + j]? =
      (argWires (D₂.code D₂.root))[D₁.cache.arity (subIdx - 3) + j]?
  /-- Only the two constant wires can replace each other. -/
  diff : ∀ j : ℕ, (argWires (D₁.code D₁.root))[j]? ≠ (argWires (D₂.code D₂.root))[j]? →
    ((argWires (D₁.code D₁.root))[j]? = some w0 ∨
      (argWires (D₁.code D₁.root))[j]? = some (w0 + 1)) ∧
    ((argWires (D₂.code D₂.root))[j]? = some w0 ∨
      (argWires (D₂.code D₂.root))[j]? = some (w0 + 1))
  /-- Every comparator leaf reads each constant at a common argument slot. -/
  hit : ∀ q < 2 ^ (d - 1), ∀ b : Bool,
    ∃ j < D₁.cache.arity st, findLeafForArg D₁ D₁.cache d st (j + 1) = q + 1 ∧
      (argWires (D₁.code D₁.root))[D₁.cache.arity (subIdx - 3) + j]? =
        some (w0 + if b then 1 else 0) ∧
      (argWires (D₂.code D₂.root))[D₁.cache.arity (subIdx - 3) + j]? =
        some (w0 + if b then 1 else 0)
  bound : D₁.cache.arity (subIdx - 3) + D₁.cache.arity st ≤ D₁.cache.arity D₁.root
  arities : (D₁.code D₁.root).1.map (fun g => g.2.length) =
    (D₂.code D₂.root).1.map (fun g => g.2.length)

/-- Core flat-code comparison between two `augmentedDagSlice`s with different advice slices
(parameterized by opaque `D₁, D₂` so kernel checking never unfolds `augmentedDagSlice`). -/
private theorem augmentedDagSlice_code_structure
    {emit : EventOutput.Family} {addr : PublicWiring.AddressFamily}
    {sel : PublicWiring.SelectFamily} {cmp : RowAdjacency.Family}
    {family : PublicControl.Family} {alu : ExactArithmetic.Family}
    {r : ℕ} {w n t : ℕ} {p : List (Instruction .exact r)} {pc : ℕ} {dst : Fin 23}
    (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    {adviceLen base₁ base₂ : ℕ} {addrs₁ vals₁ addrs₂ vals₂ : List ℕ}
    {D₁ D₂ : AugDag}
    (hD₁eq : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₁ addrs₁ vals₁ = D₁)
    (hD₂eq : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₂ addrs₂ vals₂ = D₂) :
    let subIdx := augmentedDagAdviceSubIdx t p
    let W := w + 1
    let d := Nat.clog 2 (adviceLen + t)
    let RW := ((W + 1) + d) + (((W + 1) + (W + W)) + 1)
    let w0 := (sliceSpine emit addr sel cmp family alu w n t p pc dst hfit adviceLen).inputs +
      D₁.cache.size (subIdx - 3)
    let expr₁ := DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base₁ addrs₁ vals₁
    let expr₂ := DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base₂ addrs₂ vals₂
    ∃ st, SliceAgreement D₁ D₂ st subIdx d RW w0 expr₁ expr₂ := by
  dsimp only
  obtain ⟨st₁, hST₁, hLeaf, hCode₁, hOrig, hOut, hTcTake₁, hTcRest₁, hTcArgTake₁, hTcArgRest₁,
    -⟩ :=
    (augmentedDagSlice_decomp emit addr sel cmp family alu w n t p pc dst hfit
      adviceLen base₁ addrs₁ vals₁ D₁ hD₁eq.symm).2 ht
  obtain ⟨_, _, _, hCode₂, _⟩ :=
    (augmentedDagSlice_decomp emit addr sel cmp family alu w n t p pc dst hfit
      adviceLen base₂ addrs₂ vals₂ D₂ hD₂eq.symm).2 ht
  set W := w + 1
  set S := sliceSpine emit addr sel cmp family alu w n t p pc dst hfit adviceLen
  set d := Nat.clog 2 (adviceLen + t)
  set RW := ((W + 1) + d) + (((W + 1) + (W + W)) + 1)
  set subIdx := augmentedDagAdviceSubIdx t p
  set expr₁ := DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base₁ addrs₁ vals₁
  set expr₂ := DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base₂ addrs₂ vals₂
  have hV₁ := augmentedDagSlice_valid emit addr sel cmp family alu w n t p pc dst hfit
    adviceLen base₁ addrs₁ vals₁
  dsimp only at hV₁
  rw [hD₁eq] at hV₁
  have hV₂ := augmentedDagSlice_valid emit addr sel cmp family alu w n t p pc dst hfit
    adviceLen base₂ addrs₂ vals₂
  dsimp only at hV₂
  rw [hD₂eq] at hV₂
  have hK₁ : D₁.cache.Valid D₁ := D₁.cache_valid
  set S_orig := D₁.cache.size (subIdx - 3)
  set A_orig := D₁.cache.arity (subIdx - 3)
  set w0 := S.inputs + S_orig
  have hSorig : S.orig.1.length = S_orig := by rw [← hOrig]; exact (hK₁ (subIdx - 3)).1.symm
  have hAorig : (argWires S.orig).length = A_orig := by
    rw [← hOrig, length_argWires, ← cacheArity hK₁ (subIdx - 3)]
  have hp : S.pins.length = S.probeWidth := by simp [S, sliceSpine, EventOutput.probeWidth]
  have ho : S.orig.2.length = S.outputs := by simp [S, sliceSpine, Circuit.code]
  have hwidth : S.traceWidth = arity d * RW := rfl
  have hClk := S.clock_wire_eq expr₁ expr₂ hOut
  have hTail : S.tailGates expr₂ = S.tailGates expr₁ := by
    rw [SliceSpine.tailGates, SliceSpine.tailGates, hClk]
  have hOutEq : (D₁.code D₁.root).2 = (D₂.code D₂.root).2 := by
    rw [hCode₁, hCode₂]
    rw [SliceSpine.code, SliceSpine.code, Circuit.compCode, Circuit.compCode, hClk]
  have hGates₁ := (congrArg Prod.fst hCode₁).trans (S.gates expr₁)
  have hGates₂ := (congrArg Prod.fst hCode₂).trans (S.gates expr₂)
  have hArgW₁ := (congrArg argWires hCode₁).trans (S.args expr₁)
  have hArgW₂ := (congrArg argWires hCode₂).trans (S.args expr₂)
  rw [hTail] at hGates₂ hArgW₂
  have hMapEq := S.mapWire_congr expr₁ expr₂
  have hMapInr : ∀ (e : SubstExpr) (u : ℕ) (c : Bool), u < S.traceWidth → e.eval u = .inr c →
      S.mapWire e u = w0 + if c then 1 else 0 := by
    intro e u c hu he
    rw [S.mapWire_inr hp ho e u c hu he, hSorig]
  have hMapDiff : ∀ (u : ℕ), S.mapWire expr₁ u ≠ S.mapWire expr₂ u →
      (S.mapWire expr₁ u = w0 ∨ S.mapWire expr₁ u = w0 + 1) ∧
      (S.mapWire expr₂ u = w0 ∨ S.mapWire expr₂ u = w0 + 1) := by
    intro u hne
    have hu : u < S.traceWidth := by
      by_contra hge
      exact hne (hMapEq u fun hlt => (hge hlt).elim)
    have hevNe : expr₁.eval u ≠ expr₂.eval u := fun heq => hne (hMapEq u fun _ => heq)
    obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := adviceSubstSliceExpr_eval_diff_inr hevNe
    rw [hMapInr expr₁ u c₁ hu hc₁, hMapInr expr₂ u c₂ hu hc₂]
    constructor <;> cases c₁ <;> cases c₂ <;> simp
  have hOrigMapLen : (S.orig.1.map (dagRelabel S.shift)).length = S_orig := by
    rw [List.length_map, hSorig]
  have hOrigArgLen : ((argWires S.orig).map S.shift).length = A_orig := by
    rw [List.length_map, hAorig]
  have hStLen : (D₁.code st₁).1.length = D₁.cache.size st₁ := (hK₁ st₁).1.symm
  have hStArgLen : (argWires (D₁.code st₁)).length = D₁.cache.arity st₁ := by
    rw [length_argWires, ← cacheArity hK₁ st₁]
  have hStArgLe : D₁.cache.arity st₁ ≤ (argWires S.trace).length := by
    rw [← hStArgLen, ← hTcArgTake₁]
    rw [List.length_take]
    exact min_le_right ..
  have hdPos : 1 ≤ d := le_trans (by decide : 1 ≤ Nat.clog 2 2) (Nat.clog_mono_right 2 (by omega))
  have hlenP : (S.orig.1.map (dagRelabel S.shift) ++
      ([(.const false, []), (.const true, [])] : List (Circuits.Boolean.Op × List ℕ))).length =
      S_orig + 2 := by simp [hOrigMapLen]
  refine ⟨st₁, {
    earlier₁ := hV₁.1, earlier₂ := hV₂.1
    root₁ := hV₁.2.2.1, root₂ := hV₂.2.2.1
    trace := hST₁, leaves := hLeaf, outputs := hOutEq
    gates := ?_, arguments := ?_
    gate_out := ?_, gate_in := ?_, arg_out := ?_, arg_in := ?_
    diff := ?_, hit := ?_, bound := ?_, arities := ?_ }⟩
  -- Gate count equality
  · rw [hGates₁, hGates₂]; simp
  -- Arg count equality
  · rw [hArgW₁, hArgW₂]; simp
  -- Gate locality outside `[S_orig + 2, S_orig + 2 + D₁.cache.size st₁)`
  · intro g hg
    rw [hGates₁, hGates₂]
    by_contra hne
    obtain ⟨hlo, ⟨op, args⟩, hget, hdiff, _⟩ := mappedBlock_ne hlenP hne
    apply hdiff
    simp only [dagRelabel_mk, Prod.mk.injEq, true_and]
    refine List.map_congr_left fun u hu => hMapEq u fun hlt => ?_
    exact absurd hlt (not_lt.mpr (hTcRest₁ _ (by omega) op args hget u hu))
  -- Gate locality inside `[S_orig + 2, S_orig + 2 + D₁.cache.size st₁)`
  · intro g' hg' hcov
    rw [hGates₁, hGates₂, getElem?_mappedBlock hlenP hTcTake₁ hStLen hg',
      getElem?_mappedBlock hlenP hTcTake₁ hStLen hg']
    cases hgx : (D₁.code st₁).1[g']? with
    | none => simp only [Option.map_none]
    | some gate =>
      cases gate with
      | mk op args =>
        simp only [Option.map_some, Option.some.injEq, dagRelabel_mk, Prod.mk.injEq, true_and]
        refine List.map_congr_left fun u hu => hMapEq u fun hlt => ?_
        have hW := hLeaf.gate_wires g' op args hgx u hu
          (by simpa [hwidth, arity_eq_two_pow, d, RW, W] using hlt)
        exact hcov u hW.2.1 hW.2.2
  -- Arg locality outside `[A_orig, A_orig + D₁.cache.arity st₁)`
  · intro j hj
    rw [hArgW₁, hArgW₂]
    by_contra hne
    obtain ⟨hlo, u, hget, hdiff, _⟩ := mappedBlock_ne hOrigArgLen hne
    exact hdiff (hMapEq u fun hlt => absurd hlt (not_lt.mpr (hTcArgRest₁ _ (by omega) u hget)))
  -- Arg locality inside `[A_orig, A_orig + D₁.cache.arity st₁)`
  · intro k' hk' hcov
    rw [hArgW₁, hArgW₂, getElem?_mappedBlock hOrigArgLen hTcArgTake₁ hStArgLen hk',
      getElem?_mappedBlock hOrigArgLen hTcArgTake₁ hStArgLen hk']
    cases hgx : (argWires (D₁.code st₁))[k']? with
    | none => simp only [Option.map_none]
    | some u =>
      simp only [Option.map_some, Option.some.injEq]
      refine hMapEq u fun hlt => ?_
      have hW := hLeaf.arg_wires k' u hgx
        (by simpa [hwidth, arity_eq_two_pow, d, RW, W] using hlt)
      exact hcov u hW.2.1 hW.2.2
  -- Every differing arg slot has both wires in `{w0, w0 + 1}`
  · intro j hne
    rw [hArgW₁, hArgW₂] at hne ⊢
    obtain ⟨_, u, _, hdiff, h₁, h₂⟩ := mappedBlock_ne hOrigArgLen hne
    rw [h₁, h₂]
    simp only [Option.some.injEq]
    exact hMapDiff u hdiff
  -- Every leaf `q < 2 ^ (d - 1)` hits both `w0` and `w0 + 1` in both `D₁` and `D₂`
  · intro q hq c
    obtain ⟨u, hu1, hu2, hev⟩ := adviceSubstSliceExpr_leaf_const (a := W + 1) (w := W) hdPos c q
    have huLt : u < S.traceWidth := by
      rw [hwidth]
      exact lt_traceWidth_of_lt_leaf_end hdPos hq hu2
    obtain ⟨k', hk'Lt, hk'Eq, hk'Leaf⟩ := hLeaf.leaf_hit q hq u hu1 hu2
    refine ⟨k', hk'Lt, hk'Leaf, ?_, ?_⟩
    · rw [hArgW₁, getElem?_mappedBlock hOrigArgLen hTcArgTake₁ hStArgLen hk'Lt,
        hk'Eq, Option.map_some, hMapInr expr₁ u c huLt (hev base₁ addrs₁ vals₁)]
    · rw [hArgW₂, getElem?_mappedBlock hOrigArgLen hTcArgTake₁ hStArgLen hk'Lt,
        hk'Eq, Option.map_some, hMapInr expr₂ u c huLt (hev base₂ addrs₂ vals₂)]
  -- `A_orig + D₁.cache.arity st₁ ≤ D₁.cache.arity D₁.root`
  · have hlenR : D₁.cache.arity D₁.root = (argWires (D₁.code D₁.root)).length := by
      rw [cacheArity hK₁ D₁.root, length_argWires]
    rw [hlenR, hArgW₁]; simp only [List.length_append, List.length_map, hOrigArgLen]; omega
  -- Gate arities coincide identically
  · have hmapEq :
        (S.trace.1.map (dagRelabel (S.mapWire expr₁))).map (fun g => g.2.length) =
        (S.trace.1.map (dagRelabel (S.mapWire expr₂))).map (fun g => g.2.length) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun gate _ => ?_
      cases gate; simp [dagRelabel]
    rw [hGates₁, hGates₂]; simp only [List.map_append, hmapEq]

/-! ### Section 5: Public slice-locality theorems for `augmentedDagSlice` and `augmentedDag` -/

/-- All slices of `augmentedDagSlice` share the same `root`, node count, non-`subIdx` nodes,
`cache`, and `allGates`. -/
theorem augmentedDagSlice_cache_eq
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (adviceLen base₁ base₂ : ℕ) (addrs₁ vals₁ addrs₂ vals₂ : List ℕ) :
    let D₁ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₁ addrs₁ vals₁
    let D₂ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₂ addrs₂ vals₂
    let subIdx := augmentedDagAdviceSubIdx t p
    D₁.root = D₂.root ∧ D₁.nodes.length = D₂.nodes.length ∧
      (∀ i, i ≠ subIdx → D₁.nodes[i]? = D₂.nodes[i]?) ∧
      D₁.cache = D₂.cache ∧ D₁.allGates = D₂.allGates := by
  dsimp only
  rw [augmentedDagSlice_eq_raw, augmentedDagSlice_eq_raw]
  set W := w + 1
  set kOrig := RowAdjacency.busWidth r W pc t
  set u := writerTicks W n t
  set kWriter := RowAdjacency.busWidth 40 W 0 u
  set origL := ClockLeaves.ofFamilies emit addr sel cmp family alu W kOrig p
  set writL :=
    ClockLeaves.ofFamilies emit addr sel cmp family alu W kWriter (writerInstructions dst)
  have hSE := buildAugmentedGraphRaw_sameExcept origL writL r w n t pc adviceLen base₁ base₂
    addrs₁ vals₁ addrs₂ vals₂
  dsimp only at hSE
  have hsub := buildAugmentedGraphRaw_subIdx emit addr sel cmp family alu w n t p pc dst
    adviceLen base₁ addrs₁ vals₁
  dsimp only at hsub
  rw [hsub] at hSE
  exact ⟨hSE.2.1, hSE.2.2.1, hSE.2.2.2.1, hSE.2.2.2.2.1, hSE.2.2.2.2.2.1⟩

/-- The paths to the sort root and its children never inspect substitution data. -/
private theorem sortTrace_eq_of_subst_diff {D₁ D₂ : AugDag}
    {subIdx inp mid : ℕ} {ρ₁ ρ₂ : SubstExpr}
    (hne : ∀ i, i ≠ subIdx → D₁.nodes[i]? = D₂.nodes[i]?)
    (hs₁ : D₁.nodes[subIdx]? = some (.subst inp mid ρ₁))
    (hs₂ : D₂.nodes[subIdx]? = some (.subst inp mid ρ₂)) :
    sortTraceOfAtc D₁ = sortTraceOfAtc D₂ ∧ sortTraceChildren D₁ = sortTraceChildren D₂ := by
  have comp : compChild? D₁ = compChild? D₂ := by
    funext pick i
    unfold compChild?
    by_cases hi : i = subIdx
    · subst i; rw [hs₁, hs₂]
    · rw [hne i hi]
  have par : parallelChildren? D₁ = parallelChildren? D₂ := by
    funext i
    unfold parallelChildren?
    by_cases hi : i = subIdx
    · subst i; rw [hs₁, hs₂]
    · rw [hne i hi]
  constructor <;> funext i
  · unfold sortTraceOfAtc; rw [comp]
  · unfold sortTraceChildren; rw [comp, par]

private theorem augmentedDagSlice_subIdx_node
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (adviceLen base : ℕ) (addrs vals : List ℕ) :
    let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base addrs vals
    let W := w + 1
    let d := Nat.clog 2 (adviceLen + t)
    let RW := ((W + 1) + d) + (((W + 1) + (W + W)) + 1)
    D.nodes[augmentedDagAdviceSubIdx t p]? = some (.subst (t * (((W + 1) + W) + 1))
      (arity d * RW) (DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base addrs vals)) := by
  dsimp only
  rw [augmentedDagSlice_eq_raw]
  set W := w + 1
  set kOrig := RowAdjacency.busWidth r W pc t
  set u := writerTicks W n t
  set kWriter := RowAdjacency.busWidth 40 W 0 u
  set origL := ClockLeaves.ofFamilies emit addr sel cmp family alu W kOrig p
  set writL :=
    ClockLeaves.ofFamilies emit addr sel cmp family alu W kWriter (writerInstructions dst)
  have hSE := buildAugmentedGraphRaw_sameExcept origL writL r w n t pc adviceLen base base
    addrs vals addrs vals
  dsimp only at hSE
  have hsub := buildAugmentedGraphRaw_subIdx emit addr sel cmp family alu w n t p pc dst
    adviceLen base addrs vals
  dsimp only at hsub
  rw [hsub] at hSE
  exact hSE.2.2.2.2.2.2

/-- `adviceGateSliceRange` is invariant across slices (hence can be computed on the empty slice). -/
theorem adviceGateSliceRange_eq
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (adviceLen base₁ base₂ : ℕ) (addrs₁ vals₁ addrs₂ vals₂ : List ℕ) (gLo cnt : ℕ) :
    let D₁ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₁ addrs₁ vals₁
    let D₂ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₂ addrs₂ vals₂
    let subIdx := augmentedDagAdviceSubIdx t p
    adviceGateSliceRange D₁ D₁.cache subIdx adviceLen t gLo cnt =
      adviceGateSliceRange D₂ D₂.cache subIdx adviceLen t gLo cnt := by
  dsimp only
  have hC := augmentedDagSlice_cache_eq emit addr sel cmp family alu w n t p pc dst
    adviceLen base₁ base₂ addrs₁ vals₁ addrs₂ vals₂
  dsimp only at hC
  have hs₁ := augmentedDagSlice_subIdx_node emit addr sel cmp family alu w n t p pc dst
    adviceLen base₁ addrs₁ vals₁
  have hs₂ := augmentedDagSlice_subIdx_node emit addr sel cmp family alu w n t p pc dst
    adviceLen base₂ addrs₂ vals₂
  dsimp only at hs₁ hs₂
  unfold adviceGateSliceRange adviceSliceRange
  dsimp only
  obtain ⟨hroot, hchildren⟩ := sortTrace_eq_of_subst_diff hC.2.2.1 hs₁ hs₂
  unfold findLeafForGate
  rw [hC.2.2.2.1, hroot, hchildren]

/-- `adviceLinkSliceRange` is invariant across slices (hence can be computed on the empty slice). -/
theorem adviceLinkSliceRange_eq
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (adviceLen base₁ base₂ : ℕ) (addrs₁ vals₁ addrs₂ vals₂ : List ℕ) (kLo cnt : ℕ) :
    let D₁ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₁ addrs₁ vals₁
    let D₂ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₂ addrs₂ vals₂
    let subIdx := augmentedDagAdviceSubIdx t p
    adviceLinkSliceRange D₁ D₁.cache subIdx adviceLen t kLo cnt =
      adviceLinkSliceRange D₂ D₂.cache subIdx adviceLen t kLo cnt := by
  dsimp only
  have hC := augmentedDagSlice_cache_eq emit addr sel cmp family alu w n t p pc dst
    adviceLen base₁ base₂ addrs₁ vals₁ addrs₂ vals₂
  dsimp only at hC
  have hs₁ := augmentedDagSlice_subIdx_node emit addr sel cmp family alu w n t p pc dst
    adviceLen base₁ addrs₁ vals₁
  have hs₂ := augmentedDagSlice_subIdx_node emit addr sel cmp family alu w n t p pc dst
    adviceLen base₂ addrs₂ vals₂
  dsimp only at hs₁ hs₂
  unfold adviceLinkSliceRange adviceSliceRange
  dsimp only
  obtain ⟨hroot, hchildren⟩ := sortTrace_eq_of_subst_diff hC.2.2.1 hs₁ hs₂
  unfold findLeafForArg
  rw [hC.2.2.2.1, hroot, hchildren]

private theorem LeafCountSpec.range_len {d width : ℕ} {count : ℕ → ℕ}
    (h : LeafCountSpec d width count) (N Z lo cnt off back : ℕ) :
    min N (2 * count (lo + cnt - off) - Z) -
      min N (2 * (count (lo - off + 1) - back) - Z) ≤ 2 * cnt + 2 * back := by
  by_cases hle : lo + cnt - off ≤ lo - off + 1
  · have := (h.lip _ _ hle).2
    omega
  · have := (h.lip (lo - off + 1) (lo + cnt - off) (by omega)).1
    omega

/-- The advice slice computed by `adviceGateSliceRange` has length at most `2 * cnt + 2`. -/
theorem adviceGateSliceRange_len_le
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    (adviceLen base : ℕ) (addrs vals : List ℕ) (gLo cnt : ℕ) :
    let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base addrs vals
    (adviceGateSliceRange D D.cache (augmentedDagAdviceSubIdx t p) adviceLen t gLo cnt).2 ≤
      2 * cnt + 2 := by
  dsimp only
  obtain ⟨st, hST, hLeaf, _⟩ := (augmentedDagSlice_decomp emit addr sel cmp family alu
    w n t p pc dst hfit adviceLen base addrs vals _ rfl).2 ht
  unfold adviceGateSliceRange adviceSliceRange
  dsimp only
  rw [hST, Option.getD_some]
  exact hLeaf.gates.range_len _ _ _ _ _ 1

/-- The advice slice computed by `adviceLinkSliceRange` has length at most `2 * cnt + 4`. -/
theorem adviceLinkSliceRange_len_le
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    (adviceLen base : ℕ) (addrs vals : List ℕ) (kLo cnt : ℕ) :
    let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base addrs vals
    (adviceLinkSliceRange D D.cache (augmentedDagAdviceSubIdx t p) adviceLen t kLo cnt).2 ≤
      2 * cnt + 4 := by
  dsimp only
  obtain ⟨st, hST, hLeaf, _⟩ := (augmentedDagSlice_decomp emit addr sel cmp family alu
    w n t p pc dst hfit adviceLen base addrs vals _ rfl).2 ht
  unfold adviceLinkSliceRange adviceSliceRange
  dsimp only
  rw [hST, Option.getD_some]
  exact hLeaf.args.range_len _ _ _ _ _ 2

/-- `outDesc` at the root agrees across ANY two advice slices (including the empty slice). -/
theorem augmentedDagSlice_outDesc_eq
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    (adviceLen base₁ base₂ : ℕ) (addrs₁ vals₁ addrs₂ vals₂ : List ℕ) (o : ℕ) :
    let D₁ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₁ addrs₁ vals₁
    let D₂ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₂ addrs₂ vals₂
    D₁.outDesc D₁.cache D₁.nodes.length D₁.root o =
      D₂.outDesc D₂.cache D₂.nodes.length D₂.root o := by
  dsimp only
  generalize hD₁eq : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
    adviceLen base₁ addrs₁ vals₁ = D₁
  generalize hD₂eq : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
    adviceLen base₂ addrs₂ vals₂ = D₂
  obtain ⟨_, h⟩ := augmentedDagSlice_code_structure ht hfit hD₁eq hD₂eq
  rw [outDesc_eq h.earlier₁ D₁.cache_valid _ _ h.root₁,
    outDesc_eq h.earlier₂ D₂.cache_valid _ _ h.root₂, h.outputs]

/-- Both gate and argument windows select pairs of consecutive rows.
Clipping the row interval to the advice leaves every selected slot either
inside the slice or outside the advice altogether. -/
private theorem covered_of_leaf {width Z adviceLen first last base len q o : ℕ}
    (hbase : base = min adviceLen (2 * first - Z))
    (hlen : len = min adviceLen (2 * last - Z) - base)
    (hl : first ≤ q) (hr : q < last)
    (ho₁ : 2 * q * width ≤ o) (ho₂ : o < (2 * q + 2) * width) :
    o / width < Z ∨ Z + adviceLen ≤ o / width ∨
      (base ≤ o / width - Z ∧ o / width - Z < base + len) := by
  have hw : 0 < width := Nat.pos_of_ne_zero fun h => by simp [h] at ho₂
  have := (Nat.le_div_iff_mul_le hw).2 ho₁
  have := (Nat.div_lt_iff_lt_mul hw).2 ho₂
  omega

/-- `gateDesc` at the root agrees on `[gLo, gLo + cnt)` between the slice given by
`adviceGateSliceRange` and the full advice. -/
theorem augmentedDagSlice_gateDesc_eq
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    (adviceLen : ℕ) (addrsFull valsFull : List ℕ) (gLo cnt g : ℕ)
    (hg1 : gLo ≤ g) (hg2 : g < gLo + cnt) :
    let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
    let range := adviceGateSliceRange D0 D0.cache (augmentedDagAdviceSubIdx t p) adviceLen t gLo cnt
    let D₁ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen range.1
      ((addrsFull.drop range.1).take range.2) ((valsFull.drop range.1).take range.2)
    let D₂ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0
      addrsFull valsFull
    D₁.gateDesc D₁.cache D₁.nodes.length D₁.root g =
      D₂.gateDesc D₂.cache D₂.nodes.length D₂.root g := by
  dsimp only
  generalize hD0eq : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
    adviceLen 0 [] [] = D0
  set range := adviceGateSliceRange D0 D0.cache (augmentedDagAdviceSubIdx t p) adviceLen t gLo cnt
  generalize hD₁eq : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen range.1
    ((addrsFull.drop range.1).take range.2) ((valsFull.drop range.1).take range.2) = D₁
  generalize hD₂eq : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0
    addrsFull valsFull = D₂
  obtain ⟨st, h⟩ := augmentedDagSlice_code_structure ht hfit hD₁eq hD₂eq
  rw [gateDesc_eq h.earlier₁ D₁.cache_valid _ _ h.root₁,
    gateDesc_eq h.earlier₂ D₂.cache_valid _ _ h.root₂]
  set subIdx := augmentedDagAdviceSubIdx t p
  set S_orig := D₁.cache.size (subIdx - 3)
  by_cases hgOut : g < S_orig + 2 ∨ S_orig + 2 + D₁.cache.size st ≤ g
  · exact h.gate_out g hgOut
  · have hgIn1 : S_orig + 2 ≤ g := by omega
    have hgIn2 : g - (S_orig + 2) < D₁.cache.size st := by omega
    have hrangeEq : range = adviceGateSliceRange D₁ D₁.cache subIdx adviceLen t gLo cnt := by
      have h := adviceGateSliceRange_eq emit addr sel cmp family alu w n t p pc dst adviceLen 0
        range.1 [] [] ((addrsFull.drop range.1).take range.2) ((valsFull.drop range.1).take range.2)
        gLo cnt
      dsimp only at h
      rwa [hD0eq, hD₁eq] at h
    have hEq := h.gate_in (g - (S_orig + 2)) hgIn2 ?_
    · rwa [Nat.add_sub_cancel' hgIn1] at hEq
    · set d := Nat.clog 2 (adviceLen + t)
      set Z := 2 ^ d - (adviceLen + t)
      set g' := g - (S_orig + 2)
      set gLo' := gLo - (S_orig + 2)
      set gHi' := (gLo + cnt) - (S_orig + 2)
      set q := findLeafForGate D₁ D₁.cache d st (g' + 1) - 1
      have hpos : 1 ≤ findLeafForGate D₁ D₁.cache d st (g' + 1) :=
        h.leaves.gates.pos (g' + 1) (by omega)
      have hqLo : findLeafForGate D₁ D₁.cache d st (gLo' + 1) - 1 ≤ q := by
        have := (h.leaves.gates.lip (gLo' + 1) (g' + 1) (by omega)).2; omega
      have hqHi : q + 1 ≤ findLeafForGate D₁ D₁.cache d st gHi' := by
        have := (h.leaves.gates.lip (g' + 1) gHi' (by omega)).2; omega
      have hr1 : range.1 =
          min adviceLen (2 * (findLeafForGate D₁ D₁.cache d st (gLo' + 1) - 1) - Z) := by
        rw [hrangeEq]; unfold adviceGateSliceRange adviceSliceRange
        dsimp only; rw [h.trace, Option.getD_some]
      have hr2 : range.2 =
          min adviceLen (2 * findLeafForGate D₁ D₁.cache d st gHi' - Z) - range.1 := by
        rw [hrangeEq]; unfold adviceGateSliceRange adviceSliceRange
        dsimp only; rw [h.trace, Option.getD_some]
      intro _ o ho₁ ho₂
      exact adviceSubstSliceExpr_eval_eq_of_covered
        (covered_of_leaf hr1 hr2 hqLo hqHi ho₁ ho₂)

/-- Past the sorting trace the last leaf supplies both constants. -/
private theorem SliceAgreement.prev_eq {D₁ D₂ : AugDag}
    {st subIdx W adviceLen t base₁ base₂ w0 : ℕ} {addrs₁ vals₁ addrs₂ vals₂ : List ℕ}
    (h : SliceAgreement D₁ D₂ st subIdx (Nat.clog 2 (adviceLen + t))
      (((W + 1) + Nat.clog 2 (adviceLen + t)) + (((W + 1) + (W + W)) + 1)) w0
      (DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base₁ addrs₁ vals₁)
      (DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base₂ addrs₂ vals₂))
    (ht : 2 ≤ t) {k : ℕ} (wire : ℕ)
    (hkGe : D₁.cache.arity (subIdx - 3) + D₁.cache.arity st ≤ k) :
    listPrevIdx (argWires (D₁.code D₁.root) ++ (D₁.code D₁.root).2) (· == wire) k =
      listPrevIdx (argWires (D₂.code D₂.root) ++ (D₂.code D₂.root).2) (· == wire) k := by
  set d := Nat.clog 2 (adviceLen + t)
  set RW := ((W + 1) + d) + (((W + 1) + (W + W)) + 1)
  set A_orig := D₁.cache.arity (subIdx - 3)
  refine listPrevIdx_eq_of_common_hits h.arguments h.outputs h.diff ?_
  intro j _ hne c
  have hj : A_orig ≤ j ∧ j < A_orig + D₁.cache.arity st := by
    have hout := mt (h.arg_out j) hne
    omega
  have hd : 1 ≤ d := le_trans (by decide : 1 ≤ Nat.clog 2 2) (Nat.clog_mono_right 2 (by omega))
  have hpow := Nat.two_pow_pos (d - 1)
  let qLast := 2 ^ (d - 1) - 1
  obtain ⟨i, hi, hleaf, hx, hy⟩ := h.hit qLast (by omega) c
  refine ⟨A_orig + i, ?_, by omega, hx, hy⟩
  -- Every argument from the last common hit to the end of the trace lies
  -- in the final leaf, beyond the advice rows.
  by_contra hlt
  apply hne
  have heq := h.arg_in (j - A_orig) (by omega) ?_
  · rwa [Nat.add_sub_cancel' hj.1] at heq
  · have hmono := (h.leaves.args.lip (i + 1) (j - A_orig + 1) (by omega)).2
    rw [hleaf] at hmono
    intro _ o ho _
    refine adviceSubstSliceExpr_eval_eq_of_ge ?_
    dsimp only
    have hrow : 2 * qLast ≤ o / RW := (Nat.le_div_iff_mul_le (by omega)).2
      ((Nat.mul_le_mul_right RW (by omega)).trans ho)
    have hpow2 := mul_pow_sub_one (Nat.ne_of_gt hd) (2 : ℕ)
    have hclog : adviceLen + t ≤ 2 ^ d := Nat.le_pow_clog (by decide) _
    dsimp only [RW, d, qLast] at hrow hpow2 hclog ⊢
    omega

/-- At the proved budget, lookup on a slice always returns the exact previous
consumer port, or the source port of the wire if there is no previous consumer. -/
private theorem upstreamWith_eq_listPrevIdx
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (hr : 1 ≤ r) (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    {adviceLen base : ℕ} {addrs vals : List ℕ}
    {rem : ℕ}
    (hrem : augRemBound
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth r (w + 1) pc t) p)
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t)) (writerInstructions dst))
      r w n t pc adviceLen ≤ rem)
    {D : AugDag} (h : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base addrs vals = D) (wireCount wire k : ℕ) :
    (D.upstreamWith D.cache D.allGates 4 rem D.root wireCount wire k).1 =
      some (match listPrevIdx (argWires (D.code D.root) ++ (D.code D.root).2) (· == wire) k with
        | some j => 3 * (wireCount + j) + 2
        | none => 3 * wire + 2) := by
  have valid := augmentedDagSlice_valid emit addr sel cmp family alu w n t p pc dst hfit
    adviceLen base addrs vals
  dsimp only at valid
  rw [h] at valid
  have inv := buildAugmentedGraphRaw_invariants hr ht hfit valid.1 valid.2.1 D.cache_valid (D := D)
    (h.symm.trans (augmentedDagSlice_eq_raw emit addr sel cmp family alu w n t p pc dst
      adviceLen base addrs vals))
  have hne := prevConsumerWith_ne_unknown valid.2.2.1 inv.1 inv.2 hrem (w := wire) (k := k)
  have hs := prevConsumerWith_sound valid.1 valid.2.1 D.cache_valid 4 rem D.root wire k
  unfold upstreamWith
  dsimp only
  cases hp : (D.prevConsumerWith D.cache D.allGates 4 rem D.root wire k).1 with
  | unknown => exact absurd hp hne
  | miss | hit _ =>
    rw [hp] at hs
    simp only [PrevResult.Sound] at hs
    rw [hs]

/-- `terminalPortWith` at the root agrees for EVERY wire across ANY two advice slices (including
the empty slice `(0, [], [])`) at `budget = 4` and `rem ≥ augRemBound`. -/
theorem augmentedDagSlice_terminalPortWith_eq
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (hr : 1 ≤ r) (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    (adviceLen base₁ base₂ : ℕ) (addrs₁ vals₁ addrs₂ vals₂ : List ℕ)
    {rem wireCount wire : ℕ}
    (hrem : augRemBound
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth r (w + 1) pc t) p)
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t)) (writerInstructions dst))
      r w n t pc adviceLen ≤ rem) :
    let D₁ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₁ addrs₁ vals₁
    let D₂ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₂ addrs₂ vals₂
    (D₁.terminalPortWith D₁.cache D₁.allGates 4 rem D₁.root wireCount wire).1 =
      (D₂.terminalPortWith D₂.cache D₂.allGates 4 rem D₂.root wireCount wire).1 := by
  dsimp only
  generalize hD₁eq : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
    adviceLen base₁ addrs₁ vals₁ = D₁
  generalize hD₂eq : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
    adviceLen base₂ addrs₂ vals₂ = D₂
  have hC := augmentedDagSlice_cache_eq emit addr sel cmp family alu w n t p pc dst
    adviceLen base₁ base₂ addrs₁ vals₁ addrs₂ vals₂
  dsimp only at hC
  rw [hD₁eq, hD₂eq] at hC
  set k := D₁.cache.arity D₁.root + D₁.cache.outputCount D₁.root
  have hkEq : D₂.cache.arity D₂.root + D₂.cache.outputCount D₂.root = k := by
    rw [← hC.1, ← hC.2.2.2.1]
  obtain ⟨st, h⟩ := augmentedDagSlice_code_structure ht hfit hD₁eq hD₂eq
  have hprev' := h.prev_eq ht wire (k := k) (h.bound.trans (Nat.le_add_right _ _))
  unfold terminalPortWith
  rw [hkEq, upstreamWith_eq_listPrevIdx emit addr sel cmp family alu w n t p pc dst
    hr ht hfit hrem hD₁eq, upstreamWith_eq_listPrevIdx emit addr sel cmp family alu w n t p pc dst
    hr ht hfit hrem hD₂eq, hprev']

private theorem argSlots_eq_of_gate_arities_eq {g₁ g₂ : List (Circuits.Boolean.Op × List ℕ)}
    (h : g₁.map (fun x => x.2.length) = g₂.map (fun x => x.2.length)) :
    argSlots g₁ = argSlots g₂ := by
  induction g₁ generalizing g₂ with
  | nil =>
    cases g₂ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases g₂ with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [argSlots, h.1, ih h.2]

/-- `pairWordsWith` at the root agrees on `[kLo, kLo + cnt)` between the slice given by
`adviceLinkSliceRange` and the full advice, at `budget = 4` and `rem ≥ augRemBound`. -/
theorem augmentedDagSlice_pairWordsWith_eq
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (hr : 1 ≤ r) (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    (adviceLen : ℕ) (addrsFull valsFull : List ℕ)
    {rem inp wireCount kLo cnt k : ℕ} (hk1 : kLo ≤ k) (hk2 : k < kLo + cnt)
    (hrem : augRemBound
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth r (w + 1) pc t) p)
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t)) (writerInstructions dst))
      r w n t pc adviceLen ≤ rem) :
    let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
    let range := adviceLinkSliceRange D0 D0.cache (augmentedDagAdviceSubIdx t p) adviceLen t kLo cnt
    let D₁ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen range.1
      ((addrsFull.drop range.1).take range.2) ((valsFull.drop range.1).take range.2)
    let D₂ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0
      addrsFull valsFull
    (D₁.pairWordsWith D₁.cache D₁.allGates 4 rem inp D₁.root wireCount k).1 =
      (D₂.pairWordsWith D₂.cache D₂.allGates 4 rem inp D₂.root wireCount k).1 := by
  dsimp only
  generalize hD0eq : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
    adviceLen 0 [] [] = D0
  set range := adviceLinkSliceRange D0 D0.cache (augmentedDagAdviceSubIdx t p) adviceLen t kLo cnt
  generalize hD₁eq : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen range.1
    ((addrsFull.drop range.1).take range.2) ((valsFull.drop range.1).take range.2) = D₁
  generalize hD₂eq : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0
    addrsFull valsFull = D₂
  obtain ⟨st, h⟩ := augmentedDagSlice_code_structure ht hfit hD₁eq hD₂eq
  have hK₁ := D₁.cache_valid
  have hK₂ := D₂.cache_valid
  set subIdx := augmentedDagAdviceSubIdx t p
  set d := Nat.clog 2 (adviceLen + t)
  set Z := 2 ^ d - (adviceLen + t)
  set A_orig := D₁.cache.arity (subIdx - 3)
  set L₁ := argWires (D₁.code D₁.root) ++ (D₁.code D₁.root).2
  set L₂ := argWires (D₂.code D₂.root) ++ (D₂.code D₂.root).2
  have hrangeEq : range = adviceLinkSliceRange D₁ D₁.cache subIdx adviceLen t kLo cnt := by
    have h := adviceLinkSliceRange_eq emit addr sel cmp family alu w n t p pc dst adviceLen 0
      range.1 [] [] ((addrsFull.drop range.1).take range.2) ((valsFull.drop range.1).take range.2)
      kLo cnt
    dsimp only at h
    rwa [hD0eq, hD₁eq] at h
  set kLo' := kLo - A_orig
  set kHi' := (kLo + cnt) - A_orig
  set qStart := findLeafForArg D₁ D₁.cache d st (kLo' + 1) - 2
  set qEnd := findLeafForArg D₁ D₁.cache d st kHi'
  have hrange : range.1 = min adviceLen (2 * qStart - Z) ∧
      range.2 = min adviceLen (2 * qEnd - Z) - range.1 := by
    rw [hrangeEq]
    unfold adviceLinkSliceRange adviceSliceRange
    dsimp only
    rw [h.trace, Option.getD_some]
    exact ⟨rfl, rfl⟩
  -- The slice preserves all argument slots in the selected leaves.
  have hSlotCov : ∀ j, A_orig ≤ j → j < A_orig + D₁.cache.arity st →
      qStart ≤ findLeafForArg D₁ D₁.cache d st (j - A_orig + 1) - 1 →
      findLeafForArg D₁ D₁.cache d st (j - A_orig + 1) ≤ qEnd →
      (argWires (D₁.code D₁.root))[j]? = (argWires (D₂.code D₂.root))[j]? := by
    intro j hj1 hj2 hq1 hq2
    have hEq := h.arg_in (j - A_orig) (by omega) ?_
    · rwa [Nat.add_sub_cancel' hj1] at hEq
    · set q := findLeafForArg D₁ D₁.cache d st (j - A_orig + 1) - 1
      have hpos : 1 ≤ findLeafForArg D₁ D₁.cache d st (j - A_orig + 1) :=
        h.leaves.args.pos (j - A_orig + 1) (by omega)
      have hlast : q < qEnd := by omega
      intro _ o ho₁ ho₂
      exact adviceSubstSliceExpr_eval_eq_of_covered
        (covered_of_leaf hrange.1 hrange.2 hq1 hlast ho₁ ho₂)
  have hSlotsEq : argSlots (D₁.code D₁.root).1 = argSlots (D₂.code D₂.root).1 :=
    argSlots_eq_of_gate_arities_eq h.arities
  have hLkEq : L₁[k]? = L₂[k]? := by
    rw [List.getElem?_append, List.getElem?_append, h.arguments, h.outputs]
    split
    · by_cases hkOut : k < A_orig ∨ A_orig + D₁.cache.arity st ≤ k
      · exact h.arg_out k hkOut
      have := (h.leaves.args.lip (kLo' + 1) (k - A_orig + 1) (by omega)).2
      exact hSlotCov k (by omega) (by omega) (by omega)
        (h.leaves.args.lip (k - A_orig + 1) kHi' (by omega)).2
    · rfl
  have hPrevEq : ∀ wire, listPrevIdx L₁ (· == wire) k = listPrevIdx L₂ (· == wire) k := by
    intro wire
    by_cases hkGe : A_orig + D₁.cache.arity st ≤ k
    · exact h.prev_eq ht wire hkGe
    refine listPrevIdx_eq_of_common_hits h.arguments h.outputs h.diff ?_
    intro j hj hne c
    have hjA : A_orig ≤ j := le_of_not_gt fun hj => hne (h.arg_out j (.inl hj))
    -- Disagreements are strictly before the extra lookback leaf.
    have hjLeaf : findLeafForArg D₁ D₁.cache d st (j - A_orig + 1) ≤ qStart := by
      by_contra hbad
      exact hne (hSlotCov j hjA (by omega) (by omega)
        (h.leaves.args.lip (j - A_orig + 1) kHi' (by omega)).2)
    have hpos := h.leaves.args.pos (j - A_orig + 1) (by omega)
    have hmax := (h.leaves.args.lip (kLo' + 1) (D₁.cache.arity st) (by omega)).2
    rw [h.leaves.args.full] at hmax
    obtain ⟨i, hi, heq, hx, hy⟩ := h.hit qStart (by omega) c
    refine ⟨A_orig + i, ?_, ?_, hx, hy⟩
    · by_contra hbad
      have := (h.leaves.args.lip (i + 1) (j - A_orig + 1) (by omega)).2
      omega
    · by_contra hbad
      have := (h.leaves.args.lip (kLo' + 1) (i + 1) (by omega)).2
      omega
  -- The consumer, the current wire and its preceding occurrence determine all four words.
  have hupEq : ∀ wire, (D₁.upstreamWith D₁.cache D₁.allGates 4 rem D₁.root wireCount wire k).1 =
      (D₂.upstreamWith D₂.cache D₂.allGates 4 rem D₂.root wireCount wire k).1 := by
    intro wire
    rw [upstreamWith_eq_listPrevIdx emit addr sel cmp family alu w n t p pc dst
      hr ht hfit hrem hD₁eq, upstreamWith_eq_listPrevIdx emit addr sel cmp family alu w n t p pc dst
      hr ht hfit hrem hD₂eq, hPrevEq wire]
  have hCons : D₁.consumerAt D₁.root k = D₂.consumerAt D₂.root k := by
    rw [consumerAt_eq_slots h.earlier₁, consumerAt_eq_slots h.earlier₂, hSlotsEq, h.outputs]
  have hWire : D₁.consumerWire D₁.root k = D₂.consumerWire D₂.root k := by
    rw [consumerWire_eq_allWires h.earlier₁, consumerWire_eq_allWires h.earlier₂]
    exact hLkEq
  have hSize : D₁.cache.size D₁.root = D₂.cache.size D₂.root := by
    rw [(hK₁ _).1, (hK₂ _).1, h.gates]
  rw [pairWordsWith_fst h.earlier₁ hK₁ h.root₁, pairWordsWith_fst h.earlier₂ hK₂ h.root₂,
    hCons, hWire, hSize]
  simp only [hupEq]

/-! ### Exact corollaries connecting sliced queries to `augmentedDag` and `augmentedGraphCircuit` -/

/-- `outDesc` on the empty-slice DAG equals `outDesc` on `augmentedDag`. -/
theorem augmentedDag_outDesc_eq_empty_slice
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t) (o : ℕ) :
    let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length 0 [] []
    let D := augmentedDag emit addr sel cmp family alu w n t p s advice dst
    D0.outDesc D0.cache D0.nodes.length D0.root o =
      D.outDesc D.cache D.nodes.length D.root o := by
  dsimp only
  have hfull := augmentedDagSlice_full_eq emit addr sel cmp family alu w n t p s advice dst
  have h := augmentedDagSlice_outDesc_eq emit addr sel cmp family alu w n t p s.pc dst ht hfit
    advice.length 0 0 [] [] (advice.map (·.1.val)) (advice.map (·.2.val)) o
  dsimp only at h
  rw [hfull] at h
  exact h

/-- `gateDesc` on the `adviceGateSliceRange` slice equals `gateDesc` on `augmentedDag` for every
`g ∈ [gLo, gLo + cnt)`. -/
theorem augmentedDag_gateDesc_eq_slice
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    (gLo cnt g : ℕ) (hg1 : gLo ≤ g) (hg2 : g < gLo + cnt) :
    let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length 0 [] []
    let range :=
      adviceGateSliceRange D0 D0.cache (augmentedDagAdviceSubIdx t p) advice.length t gLo cnt
    let D₁ := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length range.1
      (((advice.map (·.1.val)).drop range.1).take range.2)
      (((advice.map (·.2.val)).drop range.1).take range.2)
    let D := augmentedDag emit addr sel cmp family alu w n t p s advice dst
    D₁.gateDesc D₁.cache D₁.nodes.length D₁.root g =
      D.gateDesc D.cache D.nodes.length D.root g := by
  dsimp only
  have hfull := augmentedDagSlice_full_eq emit addr sel cmp family alu w n t p s advice dst
  have h := augmentedDagSlice_gateDesc_eq emit addr sel cmp family alu w n t p s.pc dst ht hfit
    advice.length (advice.map (·.1.val)) (advice.map (·.2.val)) gLo cnt g hg1 hg2
  dsimp only at h
  rw [hfull] at h
  exact h

/-- `terminalPortWith` on the **empty-slice** DAG equals `PairSweep.upstream` at `L.count` for
every wire `w` of `augmentedGraphCircuit`! -/
theorem augmentedDag_terminalPort_eq_empty_slice
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (hr : 1 ≤ r) (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    {L : PairSweep.Layout}
    (hcount : L.count = (PairSweep.orderedConsumers
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit)).length)
    (rest : ℕ → ℕ) {rem wire : ℕ}
    (hrem : augRemBound
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth r (w + 1) s.pc t) p)
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t)) (writerInstructions dst))
      r w n t s.pc advice.length ≤ rem) :
    let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length 0 [] []
    (D0.terminalPortWith D0.cache D0.allGates 4 rem D0.root L.wireCount wire).1 =
      some (PairSweep.upstream L (PairSweep.circuitConsumerMemory
        (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit) L
        ((finCongr hcount).trans (PairSweep.consumerOrder _)) rest) wire L.count) := by
  dsimp only
  have h1 := augmentedDagSlice_terminalPortWith_eq emit addr sel cmp family alu w n t p s.pc dst
    hr ht hfit advice.length 0 0 [] [] (advice.map (·.1.val)) (advice.map (·.2.val))
    (wireCount := L.wireCount) (wire := wire) hrem
  dsimp only at h1
  rw [augmentedDagSlice_full_eq] at h1
  rw [h1]
  exact augmentedDag_terminalPort_eq emit addr sel cmp family alu w n t p s advice dst
    hr ht hfit hcount rest hrem

/-- `pairWordsWith` on the `adviceLinkSliceRange` slice equals `PairSweep.pairWords` for every
`k ∈ [kLo, kLo + cnt)` with `k < L.count`! -/
theorem augmentedDag_pairWords_eq_slice
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (hr : 1 ≤ r) (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    {L : PairSweep.Layout}
    (hcount : L.count = (PairSweep.orderedConsumers
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit)).length)
    (rest : ℕ → ℕ) {rem kLo cnt k : ℕ} (hk1 : kLo ≤ k) (hk2 : k < kLo + cnt) (hk : k < L.count)
    (hrem : augRemBound
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth r (w + 1) s.pc t) p)
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t)) (writerInstructions dst))
      r w n t s.pc advice.length ≤ rem) :
    let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length 0 [] []
    let range :=
      adviceLinkSliceRange D0 D0.cache (augmentedDagAdviceSubIdx t p) advice.length t kLo cnt
    let D₁ := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length range.1
      (((advice.map (·.1.val)).drop range.1).take range.2)
      (((advice.map (·.2.val)).drop range.1).take range.2)
    let inp := (PublicClock.clockWidth (OutputBuses.rowWidth r (RowAdjacency.busWidth r (w + 1)
      s.pc t)) ((w + 1) + 1) t + PublicClock.clockWidth (OutputBuses.rowWidth 40
      (RowAdjacency.busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t))) ((w + 1) + 1)
      (writerTicks (w + 1) n t)) + Jobs.Writer.StreamPipeline.bitCount (w + 1) n t
    (D₁.pairWordsWith D₁.cache D₁.allGates 4 rem inp D₁.root L.wireCount k).1 =
      some (PairSweep.pairWords L (PairSweep.circuitConsumerMemory
        (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit) L
        ((finCongr hcount).trans (PairSweep.consumerOrder _)) rest) k) := by
  dsimp only
  have h1 := augmentedDagSlice_pairWordsWith_eq emit addr sel cmp family alu w n t p s.pc dst
    hr ht hfit advice.length (advice.map (·.1.val)) (advice.map (·.2.val))
    (inp := (PublicClock.clockWidth (OutputBuses.rowWidth r (RowAdjacency.busWidth r (w + 1)
      s.pc t)) ((w + 1) + 1) t + PublicClock.clockWidth (OutputBuses.rowWidth 40
      (RowAdjacency.busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t))) ((w + 1) + 1)
      (writerTicks (w + 1) n t)) + Jobs.Writer.StreamPipeline.bitCount (w + 1) n t)
    (wireCount := L.wireCount) hk1 hk2 hrem
  dsimp only at h1
  rw [augmentedDagSlice_full_eq] at h1
  rw [h1]
  exact augmentedDag_pairWords_eq emit addr sel cmp family alu w n t p s advice dst
    hr ht hfit hcount rest hk hrem

end Cslib.WordRAM.RegisterTrace.Compiler
