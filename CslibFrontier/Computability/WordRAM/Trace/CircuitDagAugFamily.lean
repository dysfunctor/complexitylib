/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPrevSearch
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagRealizes
public import CslibFrontier.Computability.Circuit.Boolean.CodeTemplate
public import CslibFrontier.Computability.WordRAM.Trace.BroadcastSourceCode
import all CslibFrontier.Computability.WordRAM.Trace.RecordGeneration
import all CslibFrontier.Computability.WordRAM.Trace.BroadcastSourceCode
import all CslibFrontier.Computability.WordRAM.Trace.AdjacentRowCode
import all CslibFrontier.Computability.WordRAM.Trace.BatcherEqualityTail
import all CslibFrontier.Computability.WordRAM.Trace.AdjacentCircuit
import all CslibFrontier.Computability.Circuit.Boolean.Broadcast
import all CslibFrontier.Computability.Circuit.Boolean.Equality

/-!
# Concrete `DagCodeFamily` for `augmentedGraphCircuit`

Every `pi` and `balanced` family node inside `augmentedGraphCircuit` belongs to one of three
parametric families:

* `AugFamily.broadcastSources count k width`: the source-seeding `Circuit.pi` inside
  `broadcastCircuit Fin.castSucc (Fin.last k) count width`.
* `AugFamily.broadcastLinks count k width`: the adjacent-key equality `Circuit.pi` inside
  `adjacentEqualityCircuit` for the same broadcast parameters.
* `AugFamily.adjacentRow n a w`: the per-row adjacency formulas `Probe.rowCheck` combined by
  `Formula.andList` (`DagNode.balanced`) inside `Probe.traceCheck`.

Each member is generated directly in binary arithmetic via `BroadcastNative.sourcePair`,
`EqualityTail.gates`, and `Probe.AdjacentCode.row`, without constructing unary `Formula` trees.
This supplies `DagCodeFamily`, `DagCodeFamilySums` (closed-form `O(1)` prefix sums), and
`DagCodeFamilyPrev` (small `inputMembers` and `outputsAllGates = true`) for `U6`, `U7`, and `U5`.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits Circuits.Boolean
open PairSweep.DescriptorRelocation
open BroadcastNative

/-- The three parametric code families appearing in `pi` and `balanced` nodes of
`augmentedGraphCircuit`. -/
inductive AugFamily where
  /-- Source-seeding family of `broadcastCircuit Fin.castSucc (Fin.last k) count width`. -/
  | broadcastSources (count k width : ℕ)
  /-- Adjacent-key link family of `broadcastCircuit Fin.castSucc (Fin.last k) count width`. -/
  | broadcastLinks (count k width : ℕ)
  /-- Per-row adjacency check family of `Probe.adjacentCheck n a w`. -/
  | adjacentRow (n a w : ℕ)
  deriving DecidableEq, Inhabited

namespace AugFamily

/-- Member `t` raw circuit code for `AugFamily`. -/
def memberCode : AugFamily → ℕ → List (Circuits.Boolean.Op × List ℕ) × List ℕ
  | .broadcastSources count k width, t =>
    let R := k + 1 + width
    let n := count * R
    let bit := t / count
    let r := t % count
    (sourcePair n (k + R * r) (k + 1 + bit + R * r), [n + 1])
  | .broadcastLinks count k width, t =>
    let R := k + 1 + width
    let n := count * R
    if t = 0 then ([(.const false, [])], [n])
    else
      (EqualityTail.gates n (fun j : Fin k => j.val + R * (t - 1))
        (fun j : Fin k => j.val + R * t), [n + 6 * k])
  | .adjacentRow n a w, t =>
    let R := (a + (w + w)) + 1
    let frag := Probe.AdjacentCode.row a w t (n * R)
    (frag.gates, [frag.output])

instance : DagCodeFamily AugFamily where
  member := memberCode

/-- Closed-form prefix sum of member gate counts. -/
def sizeSum : AugFamily → ℕ → ℕ
  | .broadcastSources _ _ _, m => 2 * m
  | .broadcastLinks _ k _, m => if m = 0 then 0 else 1 + (m - 1) * (6 * k + 1)
  | .adjacentRow _ a w, m => if m = 0 then 0 else (6 * w + 2) + (m - 1) * (12 * a + 12 * w + 9)

/-- Closed-form prefix sum of member output counts (every member has 1 output). -/
def outputSum : AugFamily → ℕ → ℕ
  | _, m => m

/-- Closed-form prefix sum of member argument counts. -/
def aritySum : AugFamily → ℕ → ℕ
  | .broadcastSources _ _ _, m => 3 * m
  | .broadcastLinks _ k _, m => if m = 0 then 0 else (m - 1) * (10 * k)
  | .adjacentRow _ a w, m => if m = 0 then 0 else (10 * w + 2) + (m - 1) * (20 * a + 20 * w + 9)

/-- Candidate members `t < m` referencing input wire `w < n`. -/
def inputMembers : AugFamily → ℕ → ℕ → ℕ → List ℕ
  | .broadcastSources count k width, n, m, w =>
    let R := k + 1 + width
    if count = 0 ∨ count * R < n ∨ width * count < m then List.range m
    else
      let r := w / R
      let off := w % R
      if off = k then (List.range width).map fun bit => r + count * bit
      else if k + 1 ≤ off then [r + count * (off - (k + 1))]
      else []
  | .broadcastLinks count k width, n, m, w =>
    let R := k + 1 + width
    if count * R < n then List.range m
    else
      let r := w / R
      let off := w % R
      if off < k then [r, r + 1] else []
  | .adjacentRow n' a w, n, m, wire =>
    let R := (a + (w + w)) + 1
    if n' * R < n then List.range m
    else
      let r := wire / R
      [r, r + 1]

/-! ### Gate counts, arities, and wire ranges of `EqualityTail.gates` and `AdjacentCode.row` -/

theorem length_equalityTail_heads {k : ℕ} (frontier : ℕ) (a b : Fin k → ℕ) :
    (EqualityTail.heads frontier a b).length = 5 * k := by
  simp only [EqualityTail.heads, List.length_flatten, List.map_ofFn, Function.comp_def,
    EqualityTail.head, List.length_cons, List.length_nil]
  simp
  omega

theorem length_equalityTail_joins (frontier k : ℕ) :
    (EqualityTail.joins frontier k).length = k := by
  simp [EqualityTail.joins]

theorem length_equalityTail_gates {k : ℕ} (frontier : ℕ) (a b : Fin k → ℕ) :
    (EqualityTail.gates frontier a b).length = 6 * k + 1 := by
  simp only [EqualityTail.gates, List.length_append, length_equalityTail_heads,
    length_equalityTail_joins, List.length_singleton]
  omega

private theorem dagArity_nil : dagArity [] = 0 := rfl

private theorem dagArity_cons (x : Circuits.Boolean.Op × List ℕ)
    (xs : List (Circuits.Boolean.Op × List ℕ)) :
    dagArity (x :: xs) = x.2.length + dagArity xs := by simp [dagArity]

private theorem dagArity_append (xs ys : List (Circuits.Boolean.Op × List ℕ)) :
    dagArity (xs ++ ys) = dagArity xs + dagArity ys := by simp [dagArity]

theorem dagArity_equalityTail_heads {k : ℕ} (frontier : ℕ) (a b : Fin k → ℕ) :
    dagArity (EqualityTail.heads frontier a b) = 8 * k := by
  simp only [EqualityTail.heads, dagArity, List.map_flatten, List.sum_flatten, List.map_ofFn,
    Function.comp_def, EqualityTail.head, List.map_cons, List.map_nil, List.length_cons,
    List.length_nil, List.sum_cons, List.sum_nil]
  simp
  omega

theorem dagArity_equalityTail_joins (frontier k : ℕ) :
    dagArity (EqualityTail.joins frontier k) = 2 * k := by
  simp only [EqualityTail.joins, dagArity, List.map_ofFn, Function.comp_def, List.length_cons,
    List.length_nil]
  simp
  omega

theorem dagArity_equalityTail_gates {k : ℕ} (frontier : ℕ) (a b : Fin k → ℕ) :
    dagArity (EqualityTail.gates frontier a b) = 10 * k := by
  simp only [EqualityTail.gates, dagArity_append, dagArity_equalityTail_heads,
    dagArity_equalityTail_joins, dagArity_cons, dagArity_nil, List.length_nil]
  omega

theorem mem_argWires_equalityTail_gates {k : ℕ} {frontier : ℕ} {a b : Fin k → ℕ} {x : ℕ}
    (hx : x ∈ argWires (EqualityTail.gates frontier a b, [])) :
    (∃ j : Fin k, x = a j ∨ x = b j) ∨ (frontier ≤ x ∧ x < frontier + 6 * k) := by
  rw [EqualityTail.gates, argWires, List.mem_flatMap] at hx
  obtain ⟨g, hg, hxg⟩ := hx
  simp only [List.mem_append, List.mem_singleton] at hg
  rcases hg with (hH | rfl) | hJ
  · rw [EqualityTail.heads, List.mem_flatten] at hH
    obtain ⟨l, hl, hgl⟩ := hH
    rw [List.mem_ofFn] at hl
    obtain ⟨j, rfl⟩ := hl
    simp only [EqualityTail.head, List.mem_cons, List.not_mem_nil, or_false] at hgl
    rcases hgl with rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxg
    · exact Or.inl ⟨j, hxg⟩
    · exact Or.inl ⟨j, Or.inl hxg⟩
    · exact Or.inl ⟨j, Or.inr hxg⟩
    · rcases hxg with rfl | rfl <;> exact Or.inr ⟨by omega, by have := j.isLt; omega⟩
    · rcases hxg with rfl | rfl <;> exact Or.inr ⟨by omega, by have := j.isLt; omega⟩
  · simp at hxg
  · rw [EqualityTail.joins, List.mem_ofFn] at hJ
    obtain ⟨j, rfl⟩ := hJ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxg
    rcases hxg with rfl | rfl <;> exact Or.inr ⟨by omega, by have := j.isLt; omega⟩

theorem length_row_gates (a w t frontier : ℕ) :
    (Probe.AdjacentCode.row a w t frontier).gates.length =
      if t = 0 then 6 * w + 2 else 12 * a + 12 * w + 9 := by
  unfold Probe.AdjacentCode.row
  split_ifs with ht
  · simp [Probe.AdjacentCode.join, Probe.AdjacentCode.binary, Probe.AdjacentCode.input,
      Probe.AdjacentCode.compare, length_equalityTail_gates]
  · simp [Probe.AdjacentCode.join, Probe.AdjacentCode.binary, Probe.AdjacentCode.neg,
      Probe.AdjacentCode.negate, Probe.AdjacentCode.input, Probe.AdjacentCode.compare,
      length_equalityTail_gates]; omega

theorem output_row (a w t frontier : ℕ) :
    (Probe.AdjacentCode.row a w t frontier).output =
      frontier + (if t = 0 then 6 * w + 1 else 12 * a + 12 * w + 8) := by
  unfold Probe.AdjacentCode.row
  split_ifs with ht
  · simp [Probe.AdjacentCode.join, Probe.AdjacentCode.binary, Probe.AdjacentCode.input,
      Probe.AdjacentCode.compare, length_equalityTail_gates]
  · simp [Probe.AdjacentCode.join, Probe.AdjacentCode.binary, Probe.AdjacentCode.neg,
      Probe.AdjacentCode.negate, Probe.AdjacentCode.input, Probe.AdjacentCode.compare,
      length_equalityTail_gates]; omega

theorem dagArity_row_gates (a w t frontier : ℕ) :
    dagArity (Probe.AdjacentCode.row a w t frontier).gates =
      if t = 0 then 10 * w + 2 else 20 * a + 20 * w + 9 := by
  unfold Probe.AdjacentCode.row
  split_ifs with ht
  · simp [Probe.AdjacentCode.join, Probe.AdjacentCode.binary, Probe.AdjacentCode.input,
      Probe.AdjacentCode.compare, dagArity_append, dagArity_cons, dagArity_nil,
      dagArity_equalityTail_gates]
  · simp [Probe.AdjacentCode.join, Probe.AdjacentCode.binary, Probe.AdjacentCode.neg,
      Probe.AdjacentCode.negate, Probe.AdjacentCode.input, Probe.AdjacentCode.compare,
      dagArity_append, dagArity_cons, dagArity_nil, dagArity_equalityTail_gates]; omega

private theorem mem_argWires_row_lt (a w t frontier x : ℕ)
    (hx : x ∈ argWires ((Probe.AdjacentCode.row a w t frontier).gates, [])) :
    (frontier ≤ x ∧ x < frontier + (Probe.AdjacentCode.row a w t frontier).gates.length) ∨
      let R := (a + (w + w)) + 1
      (R * t ≤ x ∧ x < R * (t + 1)) ∨ (0 < t ∧ R * (t - 1) ≤ x ∧ x < R * t) := by
  have hCmp : ∀ k l r f g, g ∈ (Probe.AdjacentCode.compare k l r f).gates → x ∈ g.2 →
      (f ≤ x ∧ x < f + 6 * k) ∨ (l ≤ x ∧ x < l + k) ∨ (r ≤ x ∧ x < r + k) := by
    intro k l r f g hg hxg
    have hmem : x ∈ argWires (EqualityTail.gates f (fun i : Fin k => l + i.val)
        (fun i => r + i.val), []) :=
      List.mem_flatMap.2 ⟨g, hg, hxg⟩
    rcases mem_argWires_equalityTail_gates hmem with ⟨j, rfl | rfl⟩ | hge
    · exact Or.inr (Or.inl ⟨by omega, by have := j.isLt; omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by have := j.isLt; omega⟩)
    · exact Or.inl hge
  rw [length_row_gates]
  rw [argWires, List.mem_flatMap] at hx
  obtain ⟨g, hg, hxg⟩ := hx
  unfold Probe.AdjacentCode.row at hg
  split_ifs at hg with ht
  · subst ht
    simp only [Probe.AdjacentCode.join, Probe.AdjacentCode.binary, Probe.AdjacentCode.input,
      List.nil_append, List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.add_zero,
      List.mem_append, List.mem_singleton] at hg
    simp only [Nat.mul_zero, Nat.zero_add, ↓reduceIte, lt_self_iff_false, false_and, or_false]
    rcases hg with hG | rfl
    · rcases hCmp w (a + 1) (a + w + 1) frontier g hG hxg with h1 | h2 | h3
      · exact Or.inl ⟨h1.1, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · simp only [Probe.AdjacentCode.compare, List.mem_cons, List.not_mem_nil, or_false] at hxg
      rcases hxg with rfl | rfl
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
  · have htPos : 0 < t := Nat.pos_of_ne_zero ht
    simp only [ht, ↓reduceIte]
    simp only [Probe.AdjacentCode.join, Probe.AdjacentCode.binary, Probe.AdjacentCode.neg,
      Probe.AdjacentCode.negate, Probe.AdjacentCode.input, List.nil_append, List.length_nil,
      Nat.add_zero, List.mem_append, List.mem_singleton] at hg
    set R := a + (w + w) + 1
    have hMul : R * (t + 1) = R * t + R := by rw [Nat.mul_add, Nat.mul_one]
    have hSub : R * t = R * (t - 1) + R := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
    rcases hg with ((((hSame1 | hPrev) | rfl) | (((hSame2 | rfl) | hFirst) | rfl)) | rfl) | rfl
    · rcases hCmp a _ _ _ g hSame1 hxg with h1 | h2 | h3
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr ⟨htPos, by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · rcases hCmp w _ _ _ g hPrev hxg with h1 | h2 | h3
      · simp only [Probe.AdjacentCode.compare, length_equalityTail_gates] at h1
        exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨htPos, by omega, by omega⟩)
    · simp only [Probe.AdjacentCode.compare, length_equalityTail_gates, List.mem_cons,
        List.not_mem_nil, or_false] at hxg
      rcases hxg with rfl | rfl <;> exact Or.inl ⟨by omega, by omega⟩
    · rcases hCmp a _ _ _ g hSame2 hxg with h1 | h2 | h3
      · simp only [Probe.AdjacentCode.compare, length_equalityTail_gates, List.length_append,
          List.length_singleton] at h1
        exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr ⟨htPos, by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · simp only [Probe.AdjacentCode.compare, length_equalityTail_gates, List.length_append,
        List.length_singleton, List.mem_singleton] at hxg
      subst hxg; exact Or.inl ⟨by omega, by omega⟩
    · rcases hCmp w _ _ _ g hFirst hxg with h1 | h2 | h3
      · simp only [Probe.AdjacentCode.compare, length_equalityTail_gates, List.length_append,
          List.length_singleton] at h1
        exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · simp only [Probe.AdjacentCode.compare, length_equalityTail_gates, List.length_append,
        List.length_singleton, List.mem_cons, List.not_mem_nil, or_false] at hxg
      rcases hxg with rfl | rfl <;> exact Or.inl ⟨by omega, by omega⟩
    · simp only [Probe.AdjacentCode.compare, length_equalityTail_gates, List.length_append,
        List.length_singleton, List.mem_cons, List.not_mem_nil, or_false] at hxg
      rcases hxg with rfl | rfl <;> exact Or.inl ⟨by omega, by omega⟩
    · simp only [Probe.AdjacentCode.compare, length_equalityTail_gates, List.length_append,
        List.length_singleton, List.mem_cons, List.not_mem_nil, or_false] at hxg
      rcases hxg with rfl | rfl
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inl ⟨by omega, by omega⟩

/-! ### `DagCodeFamilySums` and `DagCodeFamilyPrev` instances -/

instance : DagCodeFamilySums AugFamily where
  memberSizeSum := sizeSum
  memberSizeSum_eq fam k := by
    induction k with
    | zero => cases fam <;> rfl
    | succ m ih =>
      rw [Dag.dagPrefix_succ, ← ih]
      cases fam with
      | broadcastSources count k width =>
        simp [sizeSum, DagCodeFamily.member, memberCode, sourcePair]; omega
      | broadcastLinks count k width =>
        cases m with
        | zero => simp [sizeSum, DagCodeFamily.member, memberCode]
        | succ m =>
          simp only [sizeSum, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            DagCodeFamily.member, memberCode, length_equalityTail_gates]
          ring
      | adjacentRow n a w =>
        cases m with
        | zero => simp [sizeSum, DagCodeFamily.member, memberCode, length_row_gates]
        | succ m =>
          simp only [sizeSum, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            DagCodeFamily.member, memberCode, length_row_gates]
          ring
  memberOutputSum := outputSum
  memberOutputSum_eq fam k := by
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [Dag.dagPrefix_succ, ← ih]
      cases fam with
      | broadcastSources _ _ _ => simp [outputSum, DagCodeFamily.member, memberCode]
      | broadcastLinks _ _ _ =>
        cases m <;> simp [outputSum, DagCodeFamily.member, memberCode]
      | adjacentRow _ _ _ => simp [outputSum, DagCodeFamily.member, memberCode]
  memberAritySum := aritySum
  memberAritySum_eq fam k := by
    induction k with
    | zero => cases fam <;> rfl
    | succ m ih =>
      rw [Dag.dagPrefix_succ, ← ih]
      cases fam with
      | broadcastSources count k width =>
        simp [aritySum, DagCodeFamily.member, memberCode, sourcePair, dagArity]; omega
      | broadcastLinks count k width =>
        cases m with
        | zero => simp [aritySum, DagCodeFamily.member, memberCode, dagArity]
        | succ m =>
          simp only [aritySum, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            DagCodeFamily.member, memberCode, dagArity_equalityTail_gates]
          ring
      | adjacentRow n a w =>
        cases m with
        | zero => simp [aritySum, DagCodeFamily.member, memberCode, dagArity_row_gates]
        | succ m =>
          simp only [aritySum, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            DagCodeFamily.member, memberCode, dagArity_row_gates]
          ring

instance : DagCodeFamilyPrev AugFamily where
  inputMembers := inputMembers
  mem_inputMembers fam n m wire t hwn ht hmem := by
    cases fam with
    | broadcastSources count k width =>
      simp only [DagCodeFamily.member, memberCode, sourcePair, argWires, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      unfold inputMembers
      dsimp only
      set R := k + 1 + width
      have hRpos : 0 < R := by omega
      by_cases hbad : count = 0 ∨ count * R < n ∨ width * count < m
      · rw [ite_eq_left hbad]; exact List.mem_range.2 ht
      · rw [ite_eq_right hbad]
        have hcPos : 0 < count := by omega
        have hnLe : n ≤ count * R := by omega
        have hmLe : m ≤ width * count := by omega
        have hbit : t / count < width := by
          rw [Nat.div_lt_iff_lt_mul hcPos]
          exact lt_of_lt_of_le ht hmLe
        have hrecomp : t % count + count * (t / count) = t := by
          have := Nat.div_add_mod t count; omega
        rcases hmem with rfl | rfl | rfl | rfl
        · omega
        · have hmod : (k + R * (t % count)) % R = k := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          have hdiv : (k + R * (t % count)) / R = t % count := by
            rw [Nat.add_mul_div_left _ _ hRpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
          rw [hmod, ite_eq_left rfl, hdiv, List.mem_map]
          exact ⟨t / count, List.mem_range.2 hbit, hrecomp⟩
        · omega
        · have hoffLt : k + 1 + t / count < R := by omega
          have hmod : (k + 1 + t / count + R * (t % count)) % R = k + 1 + t / count := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hoffLt]
          have hdiv : (k + 1 + t / count + R * (t % count)) / R = t % count := by
            rw [Nat.add_mul_div_left _ _ hRpos, Nat.div_eq_of_lt hoffLt, Nat.zero_add]
          rw [hmod,
            ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
              (Nat.le_add_right (k + 1) (t / count)))),
            ite_eq_left (Nat.le_add_right (k + 1) (t / count)), hdiv]
          simp [hrecomp]
    | broadcastLinks count k width =>
      simp only [DagCodeFamily.member, memberCode] at hmem
      unfold inputMembers
      dsimp only
      set R := k + 1 + width
      have hRpos : 0 < R := by omega
      by_cases hbad : count * R < n
      · rw [ite_eq_left hbad]; exact List.mem_range.2 ht
      · rw [ite_eq_right hbad]
        have hnLe : n ≤ count * R := by omega
        split_ifs at hmem with ht0
        · simp only [argWires, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.mem_singleton, List.not_mem_nil, or_false] at hmem
          omega
        · rcases hmem with hout | harg
          · simp only [List.mem_singleton] at hout; omega
          · rcases mem_argWires_equalityTail_gates harg with ⟨j, rfl | rfl⟩ | hge
            · have hj : j.val < k := j.isLt
              have hmod : (j.val + R * (t - 1)) % R = j.val := by
                rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              have hdiv : (j.val + R * (t - 1)) / R = t - 1 := by
                rw [Nat.add_mul_div_left _ _ hRpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
              rw [hmod, ite_eq_left hj, hdiv]
              simp [show t - 1 + 1 = t by omega]
            · have hj : j.val < k := j.isLt
              have hmod : (j.val + R * t) % R = j.val := by
                rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              have hdiv : (j.val + R * t) / R = t := by
                rw [Nat.add_mul_div_left _ _ hRpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
              rw [hmod, ite_eq_left hj, hdiv]
              simp
            · omega
    | adjacentRow n' a w =>
      simp only [DagCodeFamily.member, memberCode] at hmem
      unfold inputMembers
      dsimp only
      set R := a + (w + w) + 1
      have hRpos : 0 < R := by omega
      by_cases hbad : n' * R < n
      · rw [ite_eq_left hbad]; exact List.mem_range.2 ht
      · rw [ite_eq_right hbad]
        have hnLe : n ≤ n' * R := by omega
        rcases hmem with hout | harg
        · simp only [List.mem_singleton, output_row] at hout; omega
        · rcases mem_argWires_row_lt a w t (n' * R) wire harg with hge | hcur | ⟨htPos, hprev⟩
          · omega
          · have hdiv : wire / R = t := by
              have h1 : t ≤ wire / R := by
                rw [Nat.le_div_iff_mul_le hRpos]; rw [Nat.mul_comm]; exact hcur.1
              have h2 : wire / R < t + 1 := by
                rw [Nat.div_lt_iff_lt_mul hRpos]; rw [Nat.mul_comm]; exact hcur.2
              omega
            rw [hdiv]; simp
          · have hdiv : wire / R = t - 1 := by
              have h1 : t - 1 ≤ wire / R := by
                rw [Nat.le_div_iff_mul_le hRpos]; rw [Nat.mul_comm]; exact hprev.1
              have h2 : wire / R < t := by
                rw [Nat.div_lt_iff_lt_mul hRpos]; rw [Nat.mul_comm]; exact hprev.2
              omega
            rw [hdiv]; simp [show t - 1 + 1 = t by omega]
  outputsAllGates fam n _ :=
    match fam with
    | .broadcastSources count k width => decide (n ≤ count * (k + 1 + width) + 1)
    | .broadcastLinks count k width => decide (n ≤ count * (k + 1 + width))
    | .adjacentRow n' a w => decide (n ≤ n' * ((a + (w + w)) + 1))
  outputsAllGates_spec fam n m h t _ w hw := by
    cases fam with
    | broadcastSources count k width =>
      simp only [decide_eq_true_eq] at h
      simp only [DagCodeFamily.member, memberCode, List.mem_singleton] at hw
      omega
    | broadcastLinks count k width =>
      simp only [decide_eq_true_eq] at h
      simp only [DagCodeFamily.member, memberCode] at hw
      split_ifs at hw <;> simp only [List.mem_singleton] at hw <;> omega
    | adjacentRow n' a w =>
      simp only [decide_eq_true_eq] at h
      simp only [DagCodeFamily.member, memberCode, List.mem_singleton, output_row] at hw
      omega

/-! ### Realization of `broadcastCircuit.sources`, `adjacentEqualityCircuit`, `adjacentCheck` -/

theorem member_broadcastSources_eq (count k width : ℕ) (t : Fin (width * count)) :
    DagCodeFamily.member (AugFamily.broadcastSources count k width) t.val =
      ((Formula.input (finProdFinEquiv
          ((finProdFinEquiv.symm t).2, Fin.castAdd width (Fin.last k)))).not.and
        (Formula.input (finProdFinEquiv
          ((finProdFinEquiv.symm t).2,
            Fin.natAdd (k + 1) (finProdFinEquiv.symm t).1)))).toCircuit.code := by
  have hcode := sourceTerm_code
    (finProdFinEquiv ((finProdFinEquiv.symm t).2, Fin.castAdd width (Fin.last k)))
    (finProdFinEquiv ((finProdFinEquiv.symm t).2, Fin.natAdd (k + 1) (finProdFinEquiv.symm t).1))
  dsimp only [sourceTerm] at hcode
  rw [hcode]
  simp only [DagCodeFamily.member, memberCode, finProdFinEquiv_apply_val,
    finProdFinEquiv_symm_apply, Fin.val_castAdd, Fin.val_last, Fin.val_natAdd,
    Fin.divNat, Fin.modNat]

theorem member_broadcastLinks_eq (count k width : ℕ) (t : Fin count) :
    DagCodeFamily.member (AugFamily.broadcastLinks count k width) t.val =
      (if h : 0 < t.val then
        (Formula.equalBits
          (fun bit : Fin k => finProdFinEquiv
            ((⟨t.val - 1, by omega⟩ : Fin count), Fin.castAdd width (Fin.castSucc bit)))
          (fun bit : Fin k => finProdFinEquiv
            (t, Fin.castAdd width (Fin.castSucc bit)))).toCircuit
      else (Formula.const false).toCircuit).code := by
  simp only [DagCodeFamily.member, memberCode]
  by_cases ht : t.val = 0
  · simp [ht, Formula.const, Formula.toCircuit, Circuit.code_comp, Circuit.code_pi,
      Circuit.code_oneGate, Circuit.appendCodes, Circuit.compCode, Circuit.compCodeWire]
  · have hpos : 0 < t.val := Nat.pos_of_ne_zero ht
    simp only [ht, ↓reduceIte, hpos, ↓reduceDIte]
    rw [EqualityTail.equalBits_code]
    simp only [finProdFinEquiv_apply_val, Fin.val_castAdd, Fin.val_castSucc, Nat.mul_comm]

theorem member_adjacentRow_eq (n a w : ℕ) (t : Fin n) :
    DagCodeFamily.member (AugFamily.adjacentRow n a w) t.val =
      (Probe.AdjacentCode.rowFormula a w t).toCircuit.code := by
  have h := Probe.AdjacentCode.row_exact a w t 0
  have hShift : Circuit.shiftCodeWire (n * ((a + (w + w)) + 1)) 0 = id := by
    funext x; by_cases hx : x < n * ((a + (w + w)) + 1) <;> simp [Circuit.shiftCodeWire, hx]
  have hG := congrArg Probe.AdjacentCode.Fragment.gates h
  have hO := congrArg Probe.AdjacentCode.Fragment.output h
  simp only [Probe.AdjacentCode.compile, Probe.AdjacentCode.codeFragment, Circuit.shiftCode,
    hShift, List.map_id, Prod.mk.eta, List.map_id', Nat.add_zero] at hG hO
  simp only [DagCodeFamily.member, memberCode]
  apply Prod.ext hG.symm
  have hlen : (Probe.AdjacentCode.rowFormula a w t).toCircuit.code.2.length = 1 := by
    simp [Circuit.code]
  rcases he : (Probe.AdjacentCode.rowFormula a w t).toCircuit.code.2 with _ | ⟨v, _ | ⟨v', vs⟩⟩
  · simp [he] at hlen
  · simp [he] at hO; exact congrArg (fun x => [x]) hO.symm
  · simp [he] at hlen

/-- Every member of `AugFamily.broadcastSources` is `CodeBounded`. -/
theorem codeBounded_broadcastSources (count k width t : ℕ) (ht : t < width * count) :
    CodeBounded (count * (k + 1 + width))
      (DagCodeFamily.member (AugFamily.broadcastSources count k width) t) := by
  rw [member_broadcastSources_eq count k width ⟨t, ht⟩]
  exact codeBounded_circuit _

/-- Every member of `AugFamily.broadcastLinks` is `CodeBounded`. -/
theorem codeBounded_broadcastLinks (count k width t : ℕ) (ht : t < count) :
    CodeBounded (count * (k + 1 + width))
      (DagCodeFamily.member (AugFamily.broadcastLinks count k width) t) := by
  rw [member_broadcastLinks_eq count k width ⟨t, ht⟩]
  exact codeBounded_circuit _

/-- Every member of `AugFamily.adjacentRow` is `CodeBounded`. -/
theorem codeBounded_adjacentRow (n a w t : ℕ) (ht : t < n) :
    CodeBounded (n * ((a + (w + w)) + 1))
      (DagCodeFamily.member (AugFamily.adjacentRow n a w) t) := by
  rw [member_adjacentRow_eq n a w ⟨t, ht⟩]
  exact codeBounded_circuit _

/-- Realization of `broadcastCircuit.sources` by a `DagNode.pi` node with `AugFamily`. -/
theorem realizes_broadcastSources {W S : Type} [DagWireMap W] [DagSubstMap S]
    {D : Dag W S AugFamily} {i count k width : ℕ}
    (h : D.nodes[i]? = some (.pi (count * (k + 1 + width)) (width * count)
      (.broadcastSources count k width))) :
    D.Realizes i (broadcastCircuit.sources
      (fun record : Fin count => finProdFinEquiv (record, Fin.castAdd width (Fin.last k)))
      (fun record (bit : Fin width) => finProdFinEquiv (record, Fin.natAdd (k + 1) bit))) :=
  Dag.realizes_pi _ h (member_broadcastSources_eq count k width)

/-- Realization of `adjacentEqualityCircuit` by a `DagNode.pi` node with `AugFamily`. -/
theorem realizes_broadcastLinks {W S : Type} [DagWireMap W] [DagSubstMap S]
    {D : Dag W S AugFamily} {i count k width : ℕ}
    (h : D.nodes[i]? = some (.pi (count * (k + 1 + width)) count
      (.broadcastLinks count k width))) :
    D.Realizes i (adjacentEqualityCircuit
      (fun (record : Fin count) (bit : Fin k) =>
        finProdFinEquiv (record, Fin.castAdd width (Fin.castSucc bit)))) :=
  Dag.realizes_pi _ h (member_broadcastLinks_eq count k width)

/-- Realization of `(Probe.adjacentCheck n a w).toCircuit` by a `DagNode.balanced` node. -/
theorem realizes_adjacentCheck {W S : Type} [DagWireMap W] [DagSubstMap S]
    {D : Dag W S AugFamily} {i op unit n a w : ℕ}
    (h : D.nodes[i]? = some (.balanced (n * ((a + (w + w)) + 1)) op unit n (.adjacentRow n a w)))
    (hop : op < i) (hunit : unit < i)
    (Hop : D.Realizes op (Circuit.oneGate .and id))
    (Hunit : D.Realizes unit (Formula.const (n := n * ((a + (w + w)) + 1)) true).toCircuit) :
    D.Realizes i (Probe.adjacentCheck n a w).toCircuit := by
  rw [Probe.adjacentCheck, andList_toCircuit_eq, List.map_ofFn]
  exact Dag.realizes_balanced (opC := Circuit.oneGate (σ := signature) .and id) _
    h hop hunit Hop Hunit (member_adjacentRow_eq n a w)

end AugFamily

end Cslib.WordRAM.RegisterTrace.Compiler
