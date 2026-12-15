/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BatcherTraversalRoute
import all CslibFrontier.Computability.WordRAM.Trace.BatcherTraversal
import all CslibFrontier.Computability.WordRAM.Trace.BatcherTraversalSizes
import all CslibFrontier.Computability.WordRAM.Trace.BatcherTraversalRoute

/-!
# Address arithmetic for native Batcher postorder routing
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BatcherTraversal

open BitonicSort (sortTraceSize)

/-- Construct a region from its end and its two dimensions. -/
def Region.ending (e width gates : ℕ) : Region :=
  ⟨e - (4 * gates + 5 * width + 1), width, gates⟩

theorem Region.stop_eq (R : Region) : R.stop = R.base + (4 * R.gates + 5 * R.width + 1) := by
  simp only [Region.stop, Region.ops, Region.rows, Region.feed]
  omega

@[simp] theorem Region.ending_stop (R : Region) : Region.ending R.stop R.width R.gates = R := by
  cases R
  simp only [Region.ending, Region.stop_eq, Nat.add_sub_cancel]

private theorem root_ending (r g b : ℕ) (t : Tree) :
    Region.ending (b + t.words r g) (t.records * r) (t.comparisons * g) = t.root r g b := by
  rw [← Tree.root_stop]
  exact (t.root r g b).ending_stop

/-- Scratch offsets obtained from the metadata row immediately below a merge. -/
structure MergeGeometry where
  /-- The comparison layer's output region. -/
  layer : Region
  /-- Start of the first recursive child. -/
  first : ℕ
  /-- Start of the second recursive child. -/
  second : ℕ
  /-- Output region of the first recursive child. -/
  left : Region
  /-- Output region of the second recursive child. -/
  right : Region
  /-- Output region for the parallel composition of the children. -/
  parallel : Region
  /-- Output region for the comparison layer followed by the parallel join. -/
  result : Region

/-- The addresses for a merge use the previous row alone. -/
def mergeGeometry (r g base : ℕ) (child : Sizes) : MergeGeometry :=
  let width := child.records * r
  let childGates := child.mergePairs * g
  let layerGates := child.records * g
  let layer : Region := ⟨base, width + width, layerGates⟩
  let first := layer.stop
  let second := first + child.mergeWords
  let stop := second + child.mergeWords
  let left := Region.ending second width childGates
  let right := Region.ending stop width childGates
  let parallel : Region := ⟨stop, width + width, childGates + childGates⟩
  let result : Region := ⟨parallel.stop, width + width, layerGates + (childGates + childGates)⟩
  ⟨layer, first, second, left, right, parallel, result⟩

/-- Scratch offsets obtained from the current row and previous row of the sort. -/
structure SortGeometry where
  /-- Start of the first recursive child, equal to the current base. -/
  first : ℕ
  /-- Start of the second recursive child. -/
  second : ℕ
  /-- Output region of the first recursive child. -/
  left : Region
  /-- Output region of the second recursive child. -/
  right : Region
  /-- Output region of the parallel join. -/
  parallel : Region
  /-- Start of the final merge. -/
  mergeBase : ℕ
  /-- Output region of the final merge. -/
  merge : Region
  /-- Output region of the entire sort. -/
  result : Region

/-- The addresses for a sort use only consecutive metadata rows. -/
def sortGeometry (r g base : ℕ) (child current : Sizes) : SortGeometry :=
  let width := child.records * r
  let childGates := child.sortPairs * g
  let second := base + child.sortWords
  let stop := second + child.sortWords
  let left := Region.ending second width childGates
  let right := Region.ending stop width childGates
  let parallel : Region := ⟨stop, width + width, childGates + childGates⟩
  let mergeBase := parallel.stop
  let resultBase := mergeBase + current.mergeWords
  let finalMerge := Region.ending resultBase (width + width) (current.mergePairs * g)
  let result : Region := ⟨resultBase, width + width, current.sortPairs * g⟩
  ⟨base, second, left, right, parallel, mergeBase, finalMerge, result⟩

private theorem region_local (r g b : ℕ) (t : Tree) :
    (t.region r g b).stop = b + t.localWords r g := by
  rw [Region.stop_eq]
  rfl

private theorem region_leaf_layer (r g b n : ℕ) (up : Bool) :
    (Tree.layer n up).root r g b = (Tree.layer n up).region r g b := by
  simp [Tree.root, Tree.words]

private theorem parallel_region (a b : Tree) (r g base : ℕ) :
    (a.parallel b).root r g base =
      (a.parallel b).region r g (base + a.words r g + b.words r g) := by
  simp only [Tree.root, Tree.words, Nat.add_sub_cancel, ← Nat.add_assoc]

private theorem sequential_region (a b : Tree) (r g base : ℕ) :
    (a.sequential b).root r g base =
      (a.sequential b).region r g (base + a.words r g + b.words r g) := by
  simp only [Tree.root, Tree.words, Nat.add_sub_cancel, ← Nat.add_assoc]

/-- The merge geometry agrees with every root of the exact allocation. -/
theorem mergeGeometry_roots (r g d b : ℕ) (up : Bool) :
    let G := mergeGeometry r g b (sizes r g d)
    let a := Tree.layer (BitonicSort.arity d) up
    let m := merge d up
    let p := m.parallel m
    G.layer = a.root r g b ∧
      G.first = b + a.words r g ∧ G.second = G.first + m.words r g ∧
      G.left = m.root r g G.first ∧ G.right = m.root r g G.second ∧
      G.parallel = p.root r g G.first ∧ G.result = (merge (d + 1) up).root r g b := by
  intro G a m p
  have ha : G.layer = a.region r g b := by
    simp only [G, mergeGeometry, sizes, Tree.region, a, Tree.records, Tree.comparisons,
      ← Nat.add_mul]
  have hfirst : G.first = b + a.words r g := by
    change G.layer.stop = _
    rw [ha, region_local]
    rfl
  have hwords : (sizes r g d).mergeWords = m.words r g := (merge_words_up ..).symm
  have hsecond : G.second = G.first + m.words r g := by
    change G.first + (sizes r g d).mergeWords = _
    rw [hwords]
  have hleft : G.left = m.root r g G.first := by
    rw [← root_ending r g G.first m, ← hsecond]
    simp only [G, mergeGeometry, sizes, m, merge_records, merge_comparisons]
  have hright : G.right = m.root r g G.second := by
    rw [← root_ending r g G.second m, ← hwords]
    simp only [G, mergeGeometry, sizes, m, merge_records, merge_comparisons]
  have hparallel : G.parallel = p.root r g G.first := by
    rw [show p = m.parallel m from rfl, parallel_region, ← hsecond, ← hwords]
    simp only [G, mergeGeometry, Tree.region, Tree.records, Tree.comparisons, m, merge_records,
      merge_comparisons, Nat.add_mul, sizes]
  have hresult : G.result = (merge (d + 1) up).root r g b := by
    rw [show merge (d + 1) up = a.sequential p from rfl, sequential_region, ← hfirst]
    have hstop : G.parallel.stop = G.first + p.words r g := by rw [hparallel, Tree.root_stop]
    rw [← hstop]
    change (⟨G.parallel.stop, _, _⟩ : Region) = _
    simp only [G, mergeGeometry, Tree.region, Tree.records, Tree.comparisons, a, p, m,
      merge_comparisons, Nat.add_mul, sizes]
  exact ⟨ha.trans (region_leaf_layer ..).symm, hfirst, hsecond, hleft, hright, hparallel,
    hresult⟩

/-- The sort geometry agrees with the root of each recursive join and the final merge. -/
theorem sortGeometry_roots (r g d b : ℕ) (up : Bool) :
    let G := sortGeometry r g b (sizes r g d) (sizes r g (d + 1))
    let l := sort d true
    let h := sort d false
    let p := l.parallel h
    let m := merge (d + 1) up
    G.first = b ∧ G.second = b + l.words r g ∧
      G.left = l.root r g b ∧ G.right = h.root r g G.second ∧
      G.parallel = p.root r g b ∧ G.mergeBase = b + p.words r g ∧
      G.merge = m.root r g G.mergeBase ∧ G.result = (sort (d + 1) up).root r g b := by
  intro G l h p m
  have hws : (sizes r g d).sortWords = h.words r g := (sort_words_up ..).symm
  have hwm : (sizes r g (d + 1)).mergeWords = m.words r g := (merge_words_up ..).symm
  have hb : G.second = b + l.words r g := rfl
  have hleft : G.left = l.root r g b := by
    rw [← root_ending r g b l]
    simp only [G, sortGeometry, sizes, l, sort_records, sort_comparisons]
  have hright : G.right = h.root r g G.second := by
    rw [← root_ending r g G.second h, ← hws]
    simp only [G, sortGeometry, sizes, h, sort_records, sort_comparisons]
  have hparallel : G.parallel = p.root r g b := by
    rw [show p = l.parallel h from rfl, parallel_region, ← hws, ← hb]
    simp only [G, sortGeometry, Tree.region, Tree.records, Tree.comparisons, l, h, sort_records,
      sort_comparisons, Nat.add_mul, sizes]
  have hm : G.mergeBase = b + p.words r g := by
    change G.parallel.stop = _
    rw [hparallel, Tree.root_stop]
  have hmerge : G.merge = m.root r g G.mergeBase := by
    rw [← root_ending r g G.mergeBase m, ← hwm]
    simp only [G, sortGeometry, sizes, m, merge_records, merge_comparisons, BitonicSort.arity,
      Nat.add_mul]
  have hresult : G.result = (sort (d + 1) up).root r g b := by
    rw [show sort (d + 1) up = p.sequential m from rfl, sequential_region, ← hm, ← hwm]
    simp only [G, sortGeometry, Tree.region, Tree.records, Tree.comparisons, l, h, p, m,
      sort_records, sort_comparisons, merge_comparisons, sortTraceSize, Nat.add_mul, sizes]
  exact ⟨rfl, hb, hleft, hright, hparallel, hm, hmerge, hresult⟩

/-- The rank tests identify which child to descend into or which local task to write. -/
inductive Choice where
  /-- The merge's first comparison layer. -/
  | layer
  /-- First recursive child and its rank. -/
  | left (rank : ℕ)
  /-- Second recursive child and its rank. -/
  | right (rank : ℕ)
  /-- The parallel join of both recursive children. -/
  | parallel
  /-- The sort's final merge and its rank. -/
  | merge (rank : ℕ)
  /-- The current subproblem's sequential composition. -/
  | sequential

/-- A stable register tag for a branch of the postorder routing. -/
def Choice.tag : Choice → ℕ
  | .layer => 0
  | .left _ => 1
  | .right _ => 2
  | .parallel => 3
  | .merge _ => 4
  | .sequential => 5

/-- Child rank returned by the routing test, or the old rank for a local task. -/
def Choice.rank (fallback : ℕ) : Choice → ℕ
  | .left j | .right j | .merge j => j
  | _ => fallback

/-- The positive-depth merge's rank decision. -/
def chooseMerge (m i : ℕ) : Choice :=
  if i = 0 then .layer
  else if i < 1 + m then .left (i - 1)
  else if i < 1 + 2 * m then .right (i - (1 + m))
  else if i = 1 + 2 * m then .parallel
  else .sequential

/-- The positive-depth sort's rank decision. -/
def chooseSort (s m i : ℕ) : Choice :=
  if i < s then .left i
  else if i < 2 * s then .right (i - s)
  else if i = 2 * s then .parallel
  else if i < 2 * s + 1 + m then .merge (i - (2 * s + 1))
  else .sequential

/-- Register holding the requested rank and then the selected child's rank. -/
abbrev rankReg : Fin 9 := 0
/-- Child merge task-count register. -/
abbrev childM : Fin 9 := 1
/-- Child sort task-count register. -/
abbrev childS : Fin 9 := 2
/-- Current merge task-count register. -/
abbrev currentM : Fin 9 := 3
/-- Register holding the selected branch's native tag. -/
abbrev choiceReg : Fin 9 := 4
private abbrev firstCut : Fin 9 := 5
private abbrev secondCut : Fin 9 := 6
/-- Zero register for merge rank tests. -/
abbrev zero : Fin 9 := 7
/-- One register for rank tests. -/
abbrev one : Fin 9 := 8

private def setChoice (tag : ℕ) : Code .exact 9 := .op (.const choiceReg tag)

private def takeChild (tag : ℕ) (offset : Fin 9) : Code .exact 9 :=
  .seq (.op (.exactBin .sub rankReg rankReg offset)) (setChoice tag)

/-- Native rank selection within a positive-depth merge. -/
def mergeTest : Code .exact 9 :=
  .branch (.eq rankReg zero) (setChoice 0) <|
    .seq (.op (.exactBin .add firstCut one childM)) <|
      .branch (.lt rankReg firstCut) (takeChild 1 one) <|
        .seq (.op (.exactBin .add secondCut firstCut childM)) <|
          .branch (.lt rankReg secondCut) (takeChild 2 firstCut) <|
            .branch (.eq rankReg secondCut) (setChoice 3) (setChoice 5)

/-- Native rank selection within a positive-depth sort. -/
def sortTest : Code .exact 9 :=
  .branch (.lt rankReg childS) (setChoice 1) <|
    .seq (.op (.exactBin .add firstCut childS childS)) <|
      .branch (.lt rankReg firstCut) (takeChild 2 childS) <|
        .branch (.eq rankReg firstCut) (setChoice 3) <|
          .seq (.op (.exactBin .add firstCut firstCut one)) <|
          .seq (.op (.exactBin .add secondCut firstCut currentM)) <|
            .branch (.lt rankReg secondCut) (takeChild 4 firstCut) (setChoice 5)

/-- The native merge rank test returns the selected branch and corrected child rank. -/
theorem mergeTest_exec (w m i : ℕ) (x : Data 9)
    (hi : x.regs rankReg = i) (hm : x.regs childM = m)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1)
    (hf : Fits w (i + (1 + 2 * m) + 5)) :
    ∃ y, ExecWithin w mergeTest x y 12 ∧ y.mem = x.mem ∧
      y.regs choiceReg = (chooseMerge m i).tag ∧
      y.regs rankReg = (chooseMerge m i).rank i := by
  suffices h : WP.Exact w mergeTest x fun y t => t ≤ 12 ∧ y.mem = x.mem ∧
      y.regs choiceReg = (chooseMerge m i).tag ∧ y.regs rankReg = (chooseMerge m i).rank i by
    obtain ⟨y, t, he, hb, hrest⟩ := h
    exact ⟨y, ⟨t, hb, he⟩, hrest⟩
  wram_exec (disch := first | omega | (apply hf.of_le; omega) | fits)
    [mergeTest, takeChild, setChoice, hi, hm, h0, h1, show 1 + m + m = 1 + 2 * m by omega]
  all_goals
    simp only [chooseMerge, Choice.tag, Choice.rank]
    split_ifs; try omega
    simp [Data.set_regs, Function.update, Fin.ext_iff, hi]

/-- The native sort rank test returns the selected branch and corrected child rank. -/
theorem sortTest_exec (w s m i : ℕ) (x : Data 9)
    (hi : x.regs rankReg = i) (hs : x.regs childS = s) (hm : x.regs currentM = m)
    (h1 : x.regs one = 1) (hf : Fits w (i + (2 * s + 1 + m) + 5)) :
    ∃ y, ExecWithin w sortTest x y 13 ∧ y.mem = x.mem ∧
      y.regs choiceReg = (chooseSort s m i).tag ∧
      y.regs rankReg = (chooseSort s m i).rank i := by
  suffices h : WP.Exact w sortTest x fun y t => t ≤ 13 ∧ y.mem = x.mem ∧
      y.regs choiceReg = (chooseSort s m i).tag ∧ y.regs rankReg = (chooseSort s m i).rank i by
    obtain ⟨y, t, he, hb, hrest⟩ := h
    exact ⟨y, ⟨t, hb, he⟩, hrest⟩
  wram_exec (disch := first | omega | (apply hf.of_le; omega) | fits)
    [sortTest, takeChild, setChoice, hi, hs, hm, h1, show s + s = 2 * s by omega]
  all_goals
    simp only [chooseSort, Choice.tag, Choice.rank]
    split_ifs; try omega
    simp [Data.set_regs, Function.update, Fin.ext_iff, hi]

/-- Turn a merge's choice and its computed regions into the next traversal action. -/
def mergeDecision (d n : ℕ) (up : Bool) (G : MergeGeometry) : Choice → Route
  | .layer => .ready ⟨G.layer, .layer n up⟩
  | .left j => .descend ⟨.merge, d, G.first, up, j⟩
  | .right j => .descend ⟨.merge, d, G.second, up, j⟩
  | .parallel => .ready ⟨G.parallel, .join .parallel G.left G.right⟩
  | .sequential | .merge _ => .ready ⟨G.result, .join .sequential G.layer G.parallel⟩

/-- Turn a sort's choice and its computed regions into the next traversal action. -/
def sortDecision (d : ℕ) (up : Bool) (G : SortGeometry) : Choice → Route
  | .left j => .descend ⟨.sort, d, G.first, true, j⟩
  | .right j => .descend ⟨.sort, d, G.second, false, j⟩
  | .parallel => .ready ⟨G.parallel, .join .parallel G.left G.right⟩
  | .merge j => .descend ⟨.merge, d + 1, G.mergeBase, up, j⟩
  | .sequential | .layer => .ready ⟨G.result, .join .sequential G.parallel G.merge⟩

/-- A rank decision and the merge's seven child metadata words give its exact route. -/
theorem mergeRoute_geometry (r g d b i : ℕ) (up : Bool) :
    let child := sizes r g d
    (Cursor.mk .merge (d + 1) b up i).route r g =
      mergeDecision d child.records up (mergeGeometry r g b child)
        (chooseMerge child.mergeTasks i) := by
  dsimp only
  obtain ⟨ha, hf, hs, hl, hr, hp, ht⟩ := mergeGeometry_roots r g d b up
  have hwords := merge_words_up r g d up
  have ha' : (Tree.layer (BitonicSort.arity d) up).words r g =
      (Tree.layer (BitonicSort.arity d) up).localWords r g := rfl
  simp only [Cursor.route, mergeRoute, chooseMerge]
  split_ifs <;> simp only [mergeDecision, joinTask, ha, hf, hs, hl, hr, hp, ht, ha', hwords] <;> rfl

/-- The two adjacent rows and one rank decision determine the exact sort route. -/
theorem sortRoute_geometry (r g d b i : ℕ) (up : Bool) :
    let child := sizes r g d
    let current := sizes r g (d + 1)
    (Cursor.mk .sort (d + 1) b up i).route r g =
      sortDecision d up (sortGeometry r g b child current)
        (chooseSort child.sortTasks current.mergeTasks i) := by
  dsimp only
  obtain ⟨hf, hs, hl, hr, hp, hb, hm, ht⟩ := sortGeometry_roots r g d b up
  have hwords := sort_words_up r g d false
  have he : b + ((sort d true).parallel (sort d false)).words r g =
      b + 2 * (sizes r g d).sortWords + ((sort d true).parallel (sort d false)).localWords r g := by
    simp only [Tree.words, hwords, sizes]
    omega
  simp only [Cursor.route, sortRoute, chooseSort]
  split_ifs <;> simp only [sortDecision, joinTask, hf, hs, hl, hr, hp, hb, hm, ht, he] <;> rfl

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BatcherTraversal
