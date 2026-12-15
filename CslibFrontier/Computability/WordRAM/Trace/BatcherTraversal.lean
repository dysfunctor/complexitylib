/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.BatcherPayload
public import CslibFrontier.Computability.WordRAM.Trace.ParallelContinuation
public import CslibFrontier.Computability.WordRAM.Trace.ContinuationPadding
import all CslibFrontier.Computability.Circuit.Boolean.ParallelCode
import all CslibFrontier.Computability.WordRAM.Trace.BatcherDescriptor
import all CslibFrontier.Computability.WordRAM.Trace.GraphDescription

/-!
# Recursive sorter work and its postorder allocation
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BatcherTraversal

open Circuits Circuits.Boolean
open BitonicSort (mergeTraceSize sortTraceSize)

/-- A sorter construction evaluates square record circuits in postorder. -/
inductive Tree where
  /-- The identity on one record. -/
  | identity
  /-- A single comparison layer with a specified number of physical pairs. -/
  | layer (pairs : ℕ) (ascending : Bool)
  /-- Two disjoint record intervals. -/
  | parallel (left right : Tree)
  /-- Compose two circuits on the same record interval. -/
  | sequential (first second : Tree)

/-- The record count of a sorter construction. -/
def Tree.records : Tree → ℕ
  | .identity => 1
  | .layer n _ => n + n
  | .parallel l r => l.records + r.records
  | .sequential l _ => l.records

/-- The number of physical comparators in the circuit produced by a construction. -/
def Tree.comparisons : Tree → ℕ
  | .identity => 0
  | .layer n _ => n
  | .parallel l r | .sequential l r => l.comparisons + r.comparisons

/-- Build a merge layer, its two independent submerges, and their sequential join. -/
def merge : ℕ → Bool → Tree
  | 0, _ => .identity
  | d + 1, up => .sequential (.layer (BitonicSort.arity d) up) (.parallel (merge d up) (merge d up))

/-- Build the two independent subsorts and then their merge. -/
def sort : ℕ → Bool → Tree
  | 0, _ => .identity
  | d + 1, up => .sequential (.parallel (sort d true) (sort d false)) (merge (d + 1) up)

@[simp] theorem merge_records (d : ℕ) (up : Bool) :
    (merge d up).records = BitonicSort.arity d := by
  cases d <;> rfl

@[simp] theorem sort_records (d : ℕ) (up : Bool) : (sort d up).records = BitonicSort.arity d := by
  induction d generalizing up with
  | zero => rfl
  | succ d ih =>
    simp only [sort, Tree.records, BitonicSort.arity, ih]

@[simp] theorem merge_comparisons (d : ℕ) (up : Bool) :
    (merge d up).comparisons = mergeTraceSize d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [merge, mergeTraceSize, Tree.comparisons, ih]

@[simp] theorem sort_comparisons (d : ℕ) (up : Bool) :
    (sort d up).comparisons = sortTraceSize d := by
  induction d generalizing up with
  | zero => rfl
  | succ d ih =>
    simp only [sort, sortTraceSize, Tree.comparisons, merge_comparisons, ih]

/-- Evaluate the construction as raw code, in the actual gate and designated-output order. -/
def Tree.raw {k r : ℕ} (key : Fin k → Fin r) : Tree → GateDescription
  | .identity => ([], List.range r)
  | .layer n up => (bitonicLayerCircuit key n up).code
  | .parallel a b =>
    Circuits.Boolean.parallelCode (a.records * r) (b.records * r) (a.raw key) (b.raw key)
  | .sequential a b => Circuit.compCode (a.records * r) (b.raw key) (a.raw key)

/-- The recursive construction encodes the actual merge circuit. -/
theorem merge_raw {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) (up : Bool) (hr : r ≠ 0) :
    (merge d up).raw key = (bitonicMergeCircuit key d up).code := by
  induction d with
  | zero => exact (BatcherSchedule.merge_code_zero key up hr).symm
  | succ d ih =>
    simp only [merge, Tree.raw, Tree.records, ih]
    have h := BatcherSchedule.merge_code_succ key d up hr
    rw [← Circuits.Boolean.parallelCode_code] at h
    simpa only [merge_records, BitonicSort.arity] using h.symm

/-- The recursive construction encodes the actual sorting circuit. -/
theorem sort_raw {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) (up : Bool) (hr : r ≠ 0) :
    (sort d up).raw key = (bitonicSortCircuit key d up).code := by
  induction d generalizing up with
  | zero => exact (BatcherSchedule.sort_code_zero key up hr).symm
  | succ d ih =>
    simp only [sort, Tree.raw, Tree.records, sort_records, ih]
    change Circuit.compCode _ ((merge (d + 1) up).raw key) _ = _
    rw [merge_raw key (d + 1) up hr]
    have h := BatcherSchedule.sort_code_succ key d up hr
    rw [← Circuits.Boolean.parallelCode_code] at h
    simpa only [BitonicSort.arity] using h.symm

/-- One local work region. Compact outputs and the input feed precede the padded row tape.
The last word gives separation between adjacent source and destination regions. -/
structure Region where
  /-- First address of the compact output wire tape. -/
  base : ℕ
  /-- Number of input and output wires. -/
  width : ℕ
  /-- Number of emitted gates. -/
  gates : ℕ

/-- Start of the compact input substitution tape. -/
def Region.feed (R : Region) : ℕ := R.base + R.width

/-- Start of the normalized row tape. -/
def Region.rows (R : Region) : ℕ := R.feed + R.width

/-- Start of the opcode tape. -/
def Region.ops (R : Region) : ℕ := R.rows + 3 * (R.gates + R.width)

/-- End of this work region. -/
def Region.stop (R : Region) : ℕ := R.ops + R.gates + 1

/-- The root work region for a construction. -/
def Tree.region (t : Tree) (r g base : ℕ) : Region :=
  ⟨base, t.records * r, t.comparisons * g⟩

/-- Scratch words reserved for this node alone. -/
def Tree.localWords (t : Tree) (r g : ℕ) : ℕ :=
  4 * (t.comparisons * g) + 5 * (t.records * r) + 1

/-- Scratch words reserved by a postorder allocation of the whole construction. -/
def Tree.words (r g : ℕ) : Tree → ℕ
  | .identity => Tree.localWords .identity r g
  | .layer n up => Tree.localWords (.layer n up) r g
  | .parallel a b => a.words r g + b.words r g + Tree.localWords (.parallel a b) r g
  | .sequential a b => a.words r g + b.words r g + Tree.localWords (.sequential a b) r g

private theorem local_pos (t : Tree) (r g : ℕ) : 0 < t.localWords r g := by
  unfold Tree.localWords
  omega

/-- The root work region ends at the end of its entire postorder reservation. -/
def Tree.root (t : Tree) (r g base : ℕ) : Region :=
  t.region r g (base + (t.words r g - t.localWords r g))

theorem Tree.root_stop (t : Tree) (r g base : ℕ) :
    (t.root r g base).stop = base + t.words r g := by
  have h : t.localWords r g ≤ t.words r g := by
    cases t <;> simp only [Tree.words] <;> omega
  simp only [Tree.root, Tree.region, Region.stop, Region.ops, Region.rows, Region.feed]
  unfold Tree.localWords at h ⊢
  omega

theorem Tree.root_base_ge (t : Tree) (r g base : ℕ) : base ≤ (t.root r g base).base := by
  exact Nat.le_add_right _ _

/-- Sequential children agree on their record interval. -/
inductive Tree.Valid : Tree → Prop where
  | identity : Valid .identity
  | layer (n : ℕ) (up : Bool) : Valid (.layer n up)
  | parallel {a b : Tree} : Valid a → Valid b → Valid (.parallel a b)
  | sequential {a b : Tree} : Valid a → Valid b → a.records = b.records →
      Valid (.sequential a b)

theorem merge_valid (d : ℕ) (up : Bool) : (merge d up).Valid := by
  induction d with
  | zero => exact .identity
  | succ d ih =>
    refine .sequential (.layer _ _) (.parallel ih ih) ?_
    simp only [Tree.records, merge_records]

theorem sort_valid (d : ℕ) (up : Bool) : (sort d up).Valid := by
  induction d generalizing up with
  | zero => exact .identity
  | succ d ih =>
    refine .sequential (.parallel (ih true) (ih false)) (merge_valid (d + 1) up) ?_
    simp only [Tree.records, sort_records, merge_records, BitonicSort.arity]

/-- A valid construction's region accounts for every raw gate and output. -/
theorem Tree.raw_lengths {k r : ℕ} (key : Fin k → Fin r) (hr : r ≠ 0)
    {t : Tree} (hv : t.Valid) :
    (t.raw key).1.length = t.comparisons * (6 * k + 6 * r + 2) ∧
      (t.raw key).2.length = t.records * r := by
  induction hv with
  | identity => simp [Tree.raw, Tree.comparisons, Tree.records]
  | layer n up =>
    have he := BatcherLayer.untraced_gates key n up hr
    have hsize := layer_size key n up
    rw [BatcherLayer.comparator_size] at hsize
    constructor
    · change (bitonicLayerCircuit key n up).code.1.length = _
      rw [he]
      exact (Program.length_code _).trans hsize
    · simp [Tree.raw, Tree.records, Circuit.code]
  | parallel ha hb ia ib =>
    simp [Tree.raw, Circuits.Boolean.parallelCode, Tree.records, Tree.comparisons,
      Nat.add_mul, ia.1, ia.2, ib.1, ib.2]
  | sequential ha hb hw ia ib =>
    simp [Tree.raw, Tree.records, Tree.comparisons, Nat.add_mul, ia.1, ib.1, ib.2, hw]

/-- The row and opcode tapes of this region have exactly the normalized graph dimensions. -/
theorem Tree.region_dimensions {k r : ℕ} (key : Fin k → Fin r) (hr : r ≠ 0)
    {t : Tree} (hv : t.Valid) (base : ℕ) :
    let R := t.region r (6 * k + 6 * r + 2) base
    (graphDescription (t.raw key)).1.length + R.rows = R.ops ∧
      (graphDescription (t.raw key)).2.length + R.ops + 1 = R.stop := by
  intro R
  have h := Tree.raw_lengths key hr hv
  simp only [graphDescription, List.length_append, List.length_map, List.length_flatMap,
    paddedGate, paddedOutput, List.length_cons, List.length_nil, List.map_const',
    List.sum_replicate, smul_eq_mul, h.1, h.2]
  dsimp only [R, Tree.region, Region.ops, Region.stop]
  constructor <;> omega

/-- The two circuit joins have distinct native operand conventions. -/
inductive Join where
  /-- Concatenate the inputs and designate both children's outputs. -/
  | parallel
  /-- Feed the first child's outputs into the second child. -/
  | sequential

/-- Descriptors of earlier tasks supply the sources of a join. -/
inductive Action where
  /-- Write an identity descriptor. -/
  | identity
  /-- Write one local Batcher comparison layer. -/
  | layer (pairs : ℕ) (ascending : Bool)
  /-- Combine the two previously completed child roots. -/
  | join (kind : Join) (left right : Region)

/-- A postorder task has a native operation and an allocated destination. -/
structure Task where
  /-- The fresh destination region. -/
  target : Region
  /-- The native operation at the destination. -/
  action : Action

/-- The child descriptors read by a task. -/
def Task.sources (x : Task) : List Region :=
  match x.action with
  | .identity | .layer _ _ => []
  | .join _ l r => [l, r]

private def joinTask (kind : Join) (r g base : ℕ) (a b : Tree) : Task :=
  let whole := match kind with
    | .parallel => Tree.parallel a b
    | .sequential => Tree.sequential a b
  ⟨whole.root r g base, .join kind (a.root r g base)
    (b.root r g (base + a.words r g))⟩

/-- Give every node a disjoint region after all of its descendants. -/
def Tree.tasks (r g base : ℕ) : Tree → List Task
  | .identity => [⟨Tree.identity.root r g base, .identity⟩]
  | .layer n up => [⟨(Tree.layer n up).root r g base, .layer n up⟩]
  | .parallel a b =>
    a.tasks r g base ++ b.tasks r g (base + a.words r g) ++
      [joinTask .parallel r g base a b]
  | .sequential a b =>
    a.tasks r g base ++ b.tasks r g (base + a.words r g) ++
      [joinTask .sequential r g base a b]

private theorem root_par_base (a b : Tree) (r g base : ℕ) :
    ((Tree.parallel a b).root r g base).base = base + a.words r g + b.words r g := by
  simp only [Tree.root, Tree.region, Tree.words, Nat.add_sub_cancel]
  omega

private theorem root_seq_base (a b : Tree) (r g base : ℕ) :
    ((Tree.sequential a b).root r g base).base = base + a.words r g + b.words r g := by
  simp only [Tree.root, Tree.region, Tree.words, Nat.add_sub_cancel]
  omega

/-- Both source regions of every task end before its compact destination begins. -/
theorem Tree.tasks_sources (r g base : ℕ) (t : Tree) {task : Task}
    (ht : task ∈ t.tasks r g base) (src : Region) (hs : src ∈ task.sources) :
    src.stop ≤ task.target.base := by
  induction t generalizing base with
  | identity | layer =>
    obtain rfl := List.mem_singleton.mp ht
    simp [Task.sources] at hs
  | parallel a b ia ib | sequential a b ia ib =>
    simp only [Tree.tasks, List.mem_append, List.mem_singleton] at ht
    rcases ht with (h | h) | rfl
    · exact ia _ h
    · exact ib _ h
    · simp only [joinTask, Task.sources, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;>
        simp only [joinTask, Tree.root_stop, root_par_base, root_seq_base] <;>
        omega

/-- Every emitted destination lies inside its construction's reservation. -/
theorem Tree.tasks_bounds (r g base : ℕ) (t : Tree) {task : Task}
    (h : task ∈ t.tasks r g base) :
    base ≤ task.target.base ∧ task.target.stop ≤ base + t.words r g := by
  induction t generalizing base with
  | identity | layer =>
    obtain rfl := List.mem_singleton.mp h
    exact ⟨Tree.root_base_ge .., (Tree.root_stop ..).le⟩
  | parallel a b ia ib | sequential a b ia ib =>
    simp only [Tree.tasks, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | rfl
    · have := ia base h
      rw [Tree.words]
      omega
    · have := ib (base + a.words r g) h
      rw [Tree.words]
      omega
    · exact ⟨Tree.root_base_ge .., (Tree.root_stop ..).le⟩

private theorem local_bound (t : Tree) (r g depth : ℕ)
    (h : t.comparisons ≤ t.records * depth) (hp : 0 < t.records) :
    t.localWords r g ≤ t.records * (r + g + 1) * (4 * depth + 6) := by
  have hg : depth * g ≤ depth * (r + g + 1) := Nat.mul_le_mul_left _ (by omega)
  have a := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right g h)
  have b : 5 * r ≤ 5 * (r + g + 1) := Nat.mul_le_mul_left _ (by omega)
  unfold Tree.localWords
  calc
    _ ≤ 4 * (t.records * depth * g) + 5 * (t.records * r) + t.records := by omega
    _ = t.records * (4 * (depth * g) + 5 * r + 1) := by ring
    _ ≤ t.records * (4 * (depth * (r + g + 1)) + 5 * (r + g + 1) + (r + g + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

private theorem arity_pos (d : ℕ) : 0 < BitonicSort.arity d := by
  rw [BitonicSort.arity_eq_two_pow]
  positivity

private theorem merge_count_le (d : ℕ) :
    mergeTraceSize d ≤ BitonicSort.arity d * d := by
  have h := BitonicSort.two_mul_mergeTraceSize d
  rw [← BitonicSort.arity_eq_two_pow, Nat.mul_comm d] at h
  omega

private theorem sort_count_le (d : ℕ) :
    sortTraceSize d ≤ BitonicSort.arity d * (d + 1) ^ 2 := by
  have h := BitonicSort.four_mul_sortTraceSize d
  rw [← BitonicSort.arity_eq_two_pow, Nat.mul_comm (d * (d + 1)), ← Nat.mul_assoc] at h
  have hc := Nat.mul_le_mul_right (d + 1) (show d ≤ d + 1 by omega)
  have hh := Nat.mul_le_mul_left (BitonicSort.arity d) hc
  rw [← Nat.mul_assoc, ← pow_two] at hh
  omega

/-- The complete postorder allocation for a merge uses linear record space times a
quadratic polynomial in its depth and a linear factor in the local circuit dimensions. -/
theorem merge_words_le (d r g : ℕ) (up : Bool) :
    (merge d up).words r g ≤
      30 * BitonicSort.arity d * (r + g + 1) * (d + 1) ^ 2 := by
  induction d with
  | zero =>
    simp [merge, Tree.words, Tree.localWords, Tree.records, Tree.comparisons, BitonicSort.arity]
    omega
  | succ d ih =>
    let n := BitonicSort.arity (d + 1)
    let mass := r + g + 1
    let a := Tree.layer (BitonicSort.arity d) up
    let b := Tree.parallel (merge d up) (merge d up)
    let c := merge (d + 1) up
    have hc : c = .sequential a b := rfl
    have hn : n = BitonicSort.arity d + BitonicSort.arity d := rfl
    have ha : a.records = n := rfl
    have hb : b.records = n := by simp only [b, Tree.records, merge_records, hn]
    have hC : c.records = n := merge_records _ _
    have hA : a.comparisons ≤ n * (d + 1) := by
      have hh : BitonicSort.arity d ≤ n := by rw [hn]; exact Nat.le_add_right _ _
      exact hh.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hB : b.comparisons ≤ n * (d + 1) := by
      simp only [b, Tree.comparisons, merge_comparisons]
      have he := merge_count_le (d + 1)
      rw [mergeTraceSize] at he
      exact (Nat.le_add_left _ _).trans he
    have hc' : c.comparisons ≤ n * (d + 1) := by
      simpa only [c, merge_comparisons] using merge_count_le (d + 1)
    have h₁ := local_bound a r g (d + 1) (ha ▸ hA) (ha.symm ▸ arity_pos (d + 1))
    have h₂ := local_bound b r g (d + 1) (hb ▸ hB) (hb.symm ▸ arity_pos (d + 1))
    have h₃ := local_bound c r g (d + 1) (hC ▸ hc') (hC.symm ▸ arity_pos (d + 1))
    rw [ha] at h₁
    rw [hb] at h₂
    rw [hC] at h₃
    have hsum : a.localWords r g + b.localWords r g + c.localWords r g ≤
        n * mass * (30 * (d + 1)) := calc
      _ ≤ n * mass * (4 * (d + 1) + 6) * 3 := by dsimp only [mass]; omega
      _ = n * mass * ((4 * (d + 1) + 6) * 3) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have hchild : (merge d up).words r g + (merge d up).words r g ≤
        n * mass * (30 * (d + 1)^2) := calc
      _ ≤ 30 * BitonicSort.arity d * mass * (d + 1)^2 * 2 := by dsimp only [mass]; omega
      _ = _ := by rw [hn]; ring
    change c.words r g ≤ 30 * n * mass * (d + 1 + 1)^2
    have hwords : c.words r g =
        ((merge d up).words r g + (merge d up).words r g) +
          (a.localWords r g + b.localWords r g + c.localWords r g) := by
      simp only [c, merge, Tree.words, a, b]
      omega
    rw [hwords]
    calc
      _ ≤ n * mass * (30 * (d + 1)^2) + n * mass * (30 * (d + 1)) := Nat.add_le_add hchild hsum
      _ = n * mass * (30 * (d + 1)^2 + 30 * (d + 1)) := by ring
      _ ≤ n * mass * (30 * (d + 1 + 1)^2) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = _ := by ring

/-- The recursive sorter reserves a record-linear number of words times a cubic
polynomial in depth and a linear factor in the local circuit dimensions. -/
theorem sort_words_le (d r g : ℕ) (up : Bool) :
    (sort d up).words r g ≤
      90 * BitonicSort.arity d * (r + g + 1) * (d + 1) ^ 3 := by
  induction d generalizing up with
  | zero =>
    simp [sort, Tree.words, Tree.localWords, Tree.records, Tree.comparisons, BitonicSort.arity]
    omega
  | succ d ih =>
    let n := BitonicSort.arity (d + 1)
    let mass := r + g + 1
    let a := Tree.parallel (sort d true) (sort d false)
    let c := sort (d + 1) up
    let p := (d + 2) ^ 2
    have hn : n = BitonicSort.arity d + BitonicSort.arity d := rfl
    have ha : a.records = n := by simp only [a, Tree.records, sort_records, hn]
    have hc : c.records = n := sort_records _ _
    have hC : c.comparisons ≤ n * p := by
      simpa only [c, sort_comparisons] using sort_count_le (d + 1)
    have hA : a.comparisons ≤ n * p := by
      have h : a.comparisons ≤ c.comparisons := Nat.le_add_right _ _
      exact h.trans hC
    have h₁ := local_bound a r g p (ha ▸ hA) (ha.symm ▸ arity_pos (d + 1))
    have h₂ := local_bound c r g p (hc ▸ hC) (hc.symm ▸ arity_pos (d + 1))
    rw [ha] at h₁
    rw [hc] at h₂
    have hp : 1 ≤ p := by
      dsimp only [p]
      exact Nat.succ_le_of_lt (by positivity)
    have hbudget : a.localWords r g + c.localWords r g ≤ n * mass * (20 * p) := calc
      _ ≤ n * mass * (4 * p + 6) * 2 := by dsimp only [mass]; omega
      _ = n * mass * ((4 * p + 6) * 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have hmerge : (merge (d + 1) up).words r g ≤ n * mass * (30 * p) := calc
      _ ≤ 30 * n * mass * (d + 1 + 1)^2 := merge_words_le (d + 1) r g up
      _ = _ := by dsimp only [p]; ring
    have hchildren : (sort d true).words r g + (sort d false).words r g ≤
        n * mass * (90 * (d + 1)^3) := calc
      _ ≤ 90 * BitonicSort.arity d * mass * (d + 1)^3 * 2 := by
        exact (Nat.add_le_add (ih true) (ih false)).trans_eq (Nat.mul_two _).symm
      _ = _ := by rw [hn]; ring
    have hw : c.words r g =
        ((sort d true).words r g + (sort d false).words r g) +
          ((merge (d + 1) up).words r g + (a.localWords r g + c.localWords r g)) := by
      change ((sort d true).words r g + (sort d false).words r g + a.localWords r g) +
        (merge (d + 1) up).words r g + c.localWords r g = _
      omega
    change c.words r g ≤ 90 * n * mass * (d + 1 + 1)^3
    rw [hw]
    calc
      _ ≤ n * mass * (90 * (d + 1)^3) + (n * mass * (30 * p) + n * mass * (20 * p)) :=
        Nat.add_le_add hchildren (Nat.add_le_add hmerge hbudget)
      _ = n * mass * (90 * (d + 1)^3 + 50 * p) := by ring
      _ ≤ n * mass * (90 * (d + 1 + 1)^3) := Nat.mul_le_mul_left _ (by
        dsimp only [p]
        calc
          _ ≤ 90 * (d + 1)^3 + 50 * (d + 2)^2 + (220 * d^2 + 610 * d + 430) :=
            Nat.le_add_right _ _
          _ = _ := by ring)
      _ = _ := by ring

private theorem pairwise_join (a b : Tree) (r g base : ℕ) (root : Task)
    (hroot : root.target.base = base + a.words r g + b.words r g)
    (ha : (a.tasks r g base).Pairwise (fun x y => x.target.stop ≤ y.target.base))
    (hb : (b.tasks r g (base + a.words r g)).Pairwise
      (fun x y => x.target.stop ≤ y.target.base)) :
    (a.tasks r g base ++ b.tasks r g (base + a.words r g) ++ [root]).Pairwise
      (fun x y => x.target.stop ≤ y.target.base) := by
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨ha, hb, ?_⟩, by simp, ?_⟩
  · intro x hx y hy
    exact (Tree.tasks_bounds r g base a hx).2.trans
      (Tree.tasks_bounds r g (base + a.words r g) b hy).1
  · intro x hx y hy
    have he : y = root := List.mem_singleton.mp hy
    subst y
    rw [hroot]
    rcases List.mem_append.mp hx with hl | hr
    · exact (Tree.tasks_bounds r g base a hl).2.trans (Nat.le_add_right _ _)
    · exact (Tree.tasks_bounds r g (base + a.words r g) b hr).2

/-- Postorder tasks have pairwise disjoint destination regions, in increasing address order. -/
theorem Tree.tasks_ordered (r g base : ℕ) (t : Tree) :
    (t.tasks r g base).Pairwise (fun x y => x.target.stop ≤ y.target.base) := by
  induction t generalizing base with
  | identity | layer => simp [Tree.tasks]
  | parallel a b ia ib =>
    exact pairwise_join a b r g base _ (root_par_base a b r g base) (ia base) (ib _)
  | sequential a b ia ib =>
    exact pairwise_join a b r g base _ (root_seq_base a b r g base) (ia base) (ib _)

/-- Every task consumes at least one reserved word. -/
theorem Tree.tasks_length_le_words (r g base : ℕ) (t : Tree) :
    (t.tasks r g base).length ≤ t.words r g := by
  induction t generalizing base with
  | identity | layer => exact local_pos ..
  | parallel a b ia ib | sequential a b ia ib =>
    simp only [Tree.tasks, List.length_append, List.length_cons, List.length_nil, Tree.words]
    exact Nat.add_le_add (Nat.add_le_add (ia base) (ib _)) (local_pos ..)

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BatcherTraversal
