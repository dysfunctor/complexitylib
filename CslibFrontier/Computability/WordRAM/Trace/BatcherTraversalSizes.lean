/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BatcherTraversal
import all CslibFrontier.Computability.WordRAM.Trace.BatcherTraversal

/-!
# Native capacity metadata for postorder traversal
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BatcherTraversal

open BitonicSort (mergeTraceSize sortTraceSize)

/-- Postorder nodes of a depth-indexed merge, including its identity leaves. -/
def mergeNodes : ℕ → ℕ
  | 0 => 1
  | d + 1 => mergeNodes d * 2 + 3

/-- Postorder nodes of a depth-indexed sort. -/
def sortNodes : ℕ → ℕ
  | 0 => 1
  | d + 1 => sortNodes d * 2 + mergeNodes (d + 1) + 2

theorem merge_task_count (r g base d : ℕ) (up : Bool) :
    ((merge d up).tasks r g base).length = mergeNodes d := by
  induction d generalizing base with
  | zero => rfl
  | succ d ih =>
    simp only [merge, Tree.tasks, List.length_append, List.length_cons, List.length_nil,
      mergeNodes, ih]
    omega

theorem sort_task_count (r g base d : ℕ) (up : Bool) :
    ((sort d up).tasks r g base).length = sortNodes d := by
  induction d generalizing base up with
  | zero => rfl
  | succ d ih =>
    simp only [sort, Tree.tasks, List.length_append, List.length_cons, List.length_nil,
      sortNodes, ih, merge_task_count]
    omega

private theorem merge_words_up (r g d : ℕ) (up : Bool) :
    (merge d up).words r g = (merge d true).words r g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [merge, Tree.words, Tree.localWords, Tree.comparisons, Tree.records,
      merge_comparisons, merge_records, ih]

private theorem sort_words_up (r g d : ℕ) (up : Bool) :
    (sort d up).words r g = (sort d true).words r g := by
  cases d with
  | zero => rfl
  | succ d =>
    simp only [sort, Tree.words, Tree.localWords, Tree.comparisons, Tree.records,
      merge_comparisons, merge_words_up]

/-- Seven scalars summarize one depth of the recursion. -/
structure Sizes where
  /-- Number of records in this subproblem. -/
  records : ℕ
  /-- Comparators used by its merge. -/
  mergePairs : ℕ
  /-- Comparators used by its sort. -/
  sortPairs : ℕ
  /-- Entire postorder merge reservation. -/
  mergeWords : ℕ
  /-- Entire postorder sort reservation. -/
  sortWords : ℕ
  /-- Number of postorder merge tasks. -/
  mergeTasks : ℕ
  /-- Number of postorder sort tasks. -/
  sortTasks : ℕ

/-- Exact capacities and cardinalities of the allocated work. -/
def sizes (r g d : ℕ) : Sizes :=
  ⟨BitonicSort.arity d, mergeTraceSize d, sortTraceSize d, (merge d true).words r g,
    (sort d true).words r g, mergeNodes d, sortNodes d⟩

/-- The next row of native capacity metadata uses a fixed number of arithmetic operations. -/
def Sizes.next (x : Sizes) (r g : ℕ) : Sizes :=
  let n := x.records * 2
  let m := x.mergePairs * 2 + x.records
  let s := x.sortPairs * 2 + m
  let row := n * r * 5 + 1
  let mw := x.mergeWords * 2 + m * g * 8 + row * 3
  let sw := x.sortWords * 2 + x.sortPairs * g * 8 + s * g * 4 + mw + row * 2
  let tm := x.mergeTasks * 2 + 3
  let ts := x.sortTasks * 2 + tm + 2
  ⟨n, m, s, mw, sw, tm, ts⟩

private theorem size_records_step (d : ℕ) :
    BitonicSort.arity (d + 1) = BitonicSort.arity d * 2 := by
  rw [BitonicSort.arity, Nat.mul_two]

private theorem pair_merge_step (d : ℕ) :
    mergeTraceSize (d + 1) = mergeTraceSize d * 2 + BitonicSort.arity d := by
  rw [mergeTraceSize]
  omega

private theorem pair_sort_step (d : ℕ) :
    sortTraceSize (d + 1) = sortTraceSize d * 2 + mergeTraceSize (d + 1) := by
  rw [sortTraceSize]
  omega

private theorem merge_words_step (r g d : ℕ) (up : Bool) :
    (merge (d + 1) up).words r g =
      (merge d up).words r g * 2 + mergeTraceSize (d + 1) * g * 8 +
        (BitonicSort.arity (d + 1) * r * 5 + 1) * 3 := by
  simp only [merge, Tree.words, Tree.localWords, Tree.comparisons, Tree.records, merge_records,
    merge_comparisons, BitonicSort.arity, mergeTraceSize]
  ring

private theorem sort_words_step (r g d : ℕ) (up : Bool) :
    (sort (d + 1) up).words r g =
      (sort d true).words r g * 2 + sortTraceSize d * g * 8 + sortTraceSize (d + 1) * g * 4 +
        (merge (d + 1) up).words r g + (BitonicSort.arity (d + 1) * r * 5 + 1) * 2 := by
  change (sort d true).words r g + (sort d false).words r g +
    (Tree.parallel (sort d true) (sort d false)).localWords r g +
      (merge (d + 1) up).words r g + (sort (d + 1) up).localWords r g = _
  simp only [Tree.localWords, Tree.comparisons, Tree.records, sort_comparisons, sort_records,
    BitonicSort.arity, sort_words_up r g d false]
  ring

/-- The fixed arithmetic recurrence matches the exact recursive allocation. -/
theorem sizes_next (r g d : ℕ) : (sizes r g d).next r g = sizes r g (d + 1) := by
  simp only [Sizes.next, sizes, merge_words_step r g d true, sort_words_step r g d true,
    size_records_step, pair_merge_step, pair_sort_step, mergeNodes, sortNodes]

/-- An upper bound for every intermediate value of one metadata advance. -/
def Sizes.bound (x : Sizes) : ℕ :=
  x.records + x.mergePairs + x.sortPairs + x.mergeWords + x.sortWords +
    x.mergeTasks + x.sortTasks

private abbrev recordsReg : Fin 17 := 0
private abbrev mergePairsReg : Fin 17 := 1
private abbrev sortPairsReg : Fin 17 := 2
private abbrev mergeWordsReg : Fin 17 := 3
private abbrev sortWordsReg : Fin 17 := 4
private abbrev mergeTasksReg : Fin 17 := 5
private abbrev sortTasksReg : Fin 17 := 6
private abbrev widthReg : Fin 17 := 7
private abbrev gateReg : Fin 17 := 8
private abbrev one : Fin 17 := 9
private abbrev two : Fin 17 := 10
private abbrev three : Fin 17 := 11
private abbrev four : Fin 17 := 12
private abbrev five : Fin 17 := 13
private abbrev eight : Fin 17 := 14
private abbrev row : Fin 17 := 15
private abbrev temp : Fin 17 := 16

/-- Fixed exact arithmetic for one level of recursive-sorter capacities. -/
def growCode : Code .exact 17 :=
  .seq (.op (.exactBin .mul mergePairsReg mergePairsReg two)) <|
  .seq (.op (.exactBin .add mergePairsReg mergePairsReg recordsReg)) <|
  .seq (.op (.exactBin .mul recordsReg recordsReg two)) <|
  .seq (.op (.exactBin .mul row recordsReg widthReg)) <|
  .seq (.op (.exactBin .mul row row five)) <|
  .seq (.op (.exactBin .add row row one)) <|
  .seq (.op (.exactBin .mul temp mergePairsReg gateReg)) <|
  .seq (.op (.exactBin .mul temp temp eight)) <|
  .seq (.op (.exactBin .mul mergeWordsReg mergeWordsReg two)) <|
  .seq (.op (.exactBin .add mergeWordsReg mergeWordsReg temp)) <|
  .seq (.op (.exactBin .mul temp row three)) <|
  .seq (.op (.exactBin .add mergeWordsReg mergeWordsReg temp)) <|
  .seq (.op (.exactBin .mul temp sortPairsReg gateReg)) <|
  .seq (.op (.exactBin .mul temp temp eight)) <|
  .seq (.op (.exactBin .mul sortWordsReg sortWordsReg two)) <|
  .seq (.op (.exactBin .add sortWordsReg sortWordsReg temp)) <|
  .seq (.op (.exactBin .mul sortPairsReg sortPairsReg two)) <|
  .seq (.op (.exactBin .add sortPairsReg sortPairsReg mergePairsReg)) <|
  .seq (.op (.exactBin .mul temp sortPairsReg gateReg)) <|
  .seq (.op (.exactBin .mul temp temp four)) <|
  .seq (.op (.exactBin .add sortWordsReg sortWordsReg temp)) <|
  .seq (.op (.exactBin .add sortWordsReg sortWordsReg mergeWordsReg)) <|
  .seq (.op (.exactBin .mul temp row two)) <|
  .seq (.op (.exactBin .add sortWordsReg sortWordsReg temp)) <|
  .seq (.op (.exactBin .mul mergeTasksReg mergeTasksReg two)) <|
  .seq (.op (.exactBin .add mergeTasksReg mergeTasksReg three)) <|
  .seq (.op (.exactBin .mul sortTasksReg sortTasksReg two)) <|
  .seq (.op (.exactBin .add sortTasksReg sortTasksReg mergeTasksReg))
    (.op (.exactBin .add sortTasksReg sortTasksReg two))

private def growFields (r g : ℕ) (s : Sizes) : Fin 15 → ℕ :=
  ![s.records, s.mergePairs, s.sortPairs, s.mergeWords, s.sortWords, s.mergeTasks, s.sortTasks,
    r, g, 1, 2, 3, 4, 5, 8]

/-- The register state of the size advance, leaving its two scratch registers unspecified. -/
def GrowImage (r g : ℕ) (s : Sizes) (x : Data 17) : Prop :=
  x.regs ∘ Fin.castAddEmb 2 = growFields r g s

private theorem grow_reg {r g : ℕ} {s : Sizes} {x : Data 17} (h : GrowImage r g s x)
    (j : Fin 15) : x.regs (Fin.castAddEmb 2 j) = growFields r g s j := congrFun h j

/-- Each depth advances with fixed native cost and no memory changes. -/
theorem grow_exec (w r g : ℕ) (s : Sizes) (x : Data 17) (h : GrowImage r g s x)
    (hf : Fits w ((s.next r g).bound)) :
    ∃ y, Exec w growCode x y 29 ∧ GrowImage r g (s.next r g) y ∧ y.mem = x.mem := by
  have hn : x.regs recordsReg = s.records := grow_reg h 0
  have hm : x.regs mergePairsReg = s.mergePairs := grow_reg h 1
  have hs : x.regs sortPairsReg = s.sortPairs := grow_reg h 2
  have hmw : x.regs mergeWordsReg = s.mergeWords := grow_reg h 3
  have hsw : x.regs sortWordsReg = s.sortWords := grow_reg h 4
  have hmt : x.regs mergeTasksReg = s.mergeTasks := grow_reg h 5
  have hst : x.regs sortTasksReg = s.sortTasks := grow_reg h 6
  have hr : x.regs widthReg = r := grow_reg h 7
  have hg : x.regs gateReg = g := grow_reg h 8
  have h1 : x.regs one = 1 := grow_reg h 9
  have h2 : x.regs two = 2 := grow_reg h 10
  have h3 : x.regs three = 3 := grow_reg h 11
  have h4 : x.regs four = 4 := grow_reg h 12
  have h5 : x.regs five = 5 := grow_reg h 13
  have h8 : x.regs eight = 8 := grow_reg h 14
  apply WP.Exact.exists_exec
  wram_exec (disch := first | (apply hf.of_le; dsimp only [Sizes.bound, Sizes.next]; omega) | fits)
    [growCode, hn, hm, hs, hmw, hsw, hmt, hst, hr, hg, h1, h2, h3, h4, h5, h8]
  refine ⟨?_, rfl⟩
  unfold GrowImage
  funext j
  fin_cases j <;> simp [growFields, Sizes.next, Data.set_regs, Function.update,
    Fin.ext_iff, Fin.castAddEmb, hr, hg, h1, h2, h3, h4, h5, h8]

/-- The seven consecutive words of the depth metadata tape. -/
def Sizes.word (s : Sizes) : Fin 7 → ℕ :=
  ![s.records, s.mergePairs, s.sortPairs, s.mergeWords, s.sortWords, s.mergeTasks, s.sortTasks]

private abbrev work : Fin 17 ↪ Fin 21 := Fin.castAddEmb 4
private abbrev ctrl : Fin 4 ↪ Fin 21 := Fin.natAddEmb 17
private abbrev ptr := ctrl 0
private abbrev remaining := ctrl 1
private abbrev zeroReg := ctrl 2
private abbrev oneReg := ctrl 3

private def initSizes : Code .exact 21 :=
  .seq (.op (.exactBin .mul (work mergeWordsReg) (work widthReg) (work five))) <|
  .seq (.op (.exactBin .add (work mergeWordsReg) (work mergeWordsReg) (work one)))
    (.op (.copy (work sortWordsReg) (work mergeWordsReg)))

private def put (j : Fin 17) : Code .exact 21 :=
  .seq (.op (.store ptr (work j))) (.op (.exactBin .add ptr ptr oneReg))

private def putRow : Code .exact 21 :=
  .seq (put recordsReg) <|
  .seq (put mergePairsReg) <|
  .seq (put sortPairsReg) <|
  .seq (put mergeWordsReg) <|
  .seq (put sortWordsReg) (.seq (put mergeTasksReg) (put sortTasksReg))

private def emitMore : Code .exact 21 :=
  .seq (growCode.rename work) <|
  .seq putRow (.op (.exactBin .sub remaining remaining oneReg))

private def depthLoop : Code .exact 21 := .loop (.lt zeroReg remaining) emitMore

/-- Produce the exact capacity metadata at depths zero through the public depth. -/
def tableCode : Code .exact 21 := .seq initSizes (.seq putRow depthLoop)

/-- The metadata writer is initialized only from width, comparator gates, depth, and a tape base. -/
def tableInitial (r g depth base : ℕ) (mem : ℕ → ℕ) : Data 21 :=
  ⟨Fin.append (Fin.append (growFields r g ⟨1, 0, 0, 0, 0, 1, 1⟩) (fun _ : Fin 2 => 0))
    ![base, depth, 0, 1], mem⟩

private theorem next_bound (s : Sizes) (r g : ℕ) : s.bound ≤ (s.next r g).bound := by
  dsimp only [Sizes.bound, Sizes.next]
  omega

private theorem capacity_mono (r g : ℕ) : Monotone (fun d => (sizes r g d).bound) := by
  apply monotone_nat_of_le_succ
  intro d
  rw [← sizes_next]
  exact next_bound ..

private theorem base_sizes (r g : ℕ) :
    sizes r g 0 = ⟨1, 0, 0, r * 5 + 1, r * 5 + 1, 1, 1⟩ := by
  simp [sizes, BitonicSort.arity, mergeTraceSize, sortTraceSize, merge, sort,
    Tree.words, Tree.localWords, Tree.records, Tree.comparisons, mergeNodes, sortNodes,
    Nat.mul_comm]

private theorem initializedSizes_exec (w r g d base : ℕ) (mem : ℕ → ℕ)
    (hf : Fits w ((sizes r g 0).bound)) :
    ∃ y, Exec w initSizes (tableInitial r g d base mem) y 3 ∧
      GrowImage r g (sizes r g 0) (y.comap work) ∧
      y.regs ∘ ctrl = (![base, d, 0, 1] : Fin 4 → ℕ) ∧ y.mem = mem := by
  let x := tableInitial r g d base mem
  have hw : x.regs (work widthReg) = r := rfl
  have h5 : x.regs (work five) = 5 := rfl
  have h1 : x.regs (work one) = 1 := rfl
  have hsum : Fits w (r * 5 + 1) := hf.of_le (by rw [base_sizes]; simp [Sizes.bound]; omega)
  have hm : Fits w (r * 5) := hsum.of_le (Nat.le_add_right _ _)
  let y := (x.set (work mergeWordsReg) (r * 5 + 1)).set (work sortWordsReg) (r * 5 + 1)
  refine ⟨y, WP.Exact.exec ?_, ?_, ?_, rfl⟩
  · change WP.Exact w initSizes x (fun y' t => t = 3 ∧ y' = y)
    wram_exec [initSizes, hw, h5, h1, hm, hsum]
    simp [y, Data.set, Function.update_idem]
  · unfold GrowImage
    funext j
    fin_cases j <;> simp [y, growFields, base_sizes, Data.set_regs, Data.comap,
      Function.update, Fin.ext_iff, Fin.castAddEmb, work, mergeWordsReg, sortWordsReg,
      x, tableInitial] <;> rfl
  · funext j
    have hh (i : Fin 17) : ctrl j ≠ work i := by
      intro h
      have h' := congrArg Fin.val h
      change 17 + j.val = i.val at h'
      omega
    change y.regs (ctrl j) = _
    simp only [y, Data.set_regs, Function.update_of_ne (hh _)]
    exact Fin.append_right _ _ j

private def storeValues (mem : ℕ → ℕ) (base : ℕ) (s : Sizes) : ℕ → ℕ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update mem base s.records) (base + 1) s.mergePairs)
      (base + 2) s.sortPairs) (base + 3) s.mergeWords) (base + 4) s.sortWords)
      (base + 5) s.mergeTasks) (base + 6) s.sortTasks

private theorem emitSizes_exec (w r g base : ℕ) (s : Sizes) (x : Data 21)
    (h : GrowImage r g s (x.comap work)) (hb : x.regs ptr = base)
    (h1 : x.regs oneReg = 1) (hf : Fits w (base + 7)) :
    ∃ y, Exec w putRow x y 14 ∧ y.comap work = ⟨(x.comap work).regs, y.mem⟩ ∧
      y.regs ptr = base + 7 ∧ y.regs remaining = x.regs remaining ∧
      y.regs zeroReg = x.regs zeroReg ∧ y.regs oneReg = 1 ∧
      (∀ j : Fin 7, y.mem (base + j.val) = s.word j) ∧
      ∀ a, a < base ∨ base + 7 ≤ a → y.mem a = x.mem a := by
  have hv (i : ℕ) (hi : i ≤ 7) : Fits w (base + i) := hf.of_le (by omega)
  have hN : x.regs (work recordsReg) = s.records := grow_reg h 0
  have hM : x.regs (work mergePairsReg) = s.mergePairs := grow_reg h 1
  have hS : x.regs (work sortPairsReg) = s.sortPairs := grow_reg h 2
  have hm : x.regs (work mergeWordsReg) = s.mergeWords := grow_reg h 3
  have hs : x.regs (work sortWordsReg) = s.sortWords := grow_reg h 4
  have ht : x.regs (work mergeTasksReg) = s.mergeTasks := grow_reg h 5
  have hu : x.regs (work sortTasksReg) = s.sortTasks := grow_reg h 6
  let y := {x.set ptr (base + 7) with mem := storeValues x.mem base s}
  refine ⟨y, WP.Exact.exec ?_, ?_, rfl, rfl, rfl, h1, ?_, ?_⟩
  · wram_exec (disch := first | (apply hf.of_le; omega) | fits)
      [putRow, put, hb, h1, hN, hM, hS, hm, hs, ht, hu]
    simp [y, Data.set, Data.write, Function.update_idem, storeValues, Nat.add_assoc]
  · ext j : 2
    · have he : work j ≠ ptr := by
        intro h
        have hh := congrArg Fin.val h
        change j.val = 17 at hh
        omega
      exact Function.update_of_ne he _ _
    · rfl
  · intro j
    change storeValues x.mem base s (base + j.val) = _
    fin_cases j <;> simp [storeValues, Sizes.word, Function.update]
  · intro a ha
    have he (i : ℕ) (hi : i < 7) : a ≠ base + i := by omega
    have hz : a ≠ base := by omega
    change storeValues x.mem base s a = _
    simp only [storeValues, Function.update_of_ne hz, Function.update_of_ne (he 1 (by decide)),
      Function.update_of_ne (he 2 (by decide)), Function.update_of_ne (he 3 (by decide)),
      Function.update_of_ne (he 4 (by decide)), Function.update_of_ne (he 5 (by decide)),
      Function.update_of_ne (he 6 (by decide))]

private theorem keptCtrl (u : Data 17) (x : Data 21) (i : Fin 4) :
    (u.extend work x).regs (ctrl i) = x.regs (ctrl i) :=
  Data.extend_castLE_regs_of_le (hrs := by decide) u x _ (Nat.le_add_right _ _)

private theorem depthLoop_exec (w r g d base : ℕ) (x : Data 21) (i count : ℕ)
    (hd : i + count = d)
    (hx : GrowImage r g (sizes r g i) (x.comap work))
    (hptr : x.regs ptr = base + 7 * (i + 1)) (hcount : x.regs remaining = count)
    (h0 : x.regs zeroReg = 0) (h1 : x.regs oneReg = 1)
    (hcap : Fits w ((sizes r g d).bound)) (ha : Fits w (base + 7 * (d + 1))) :
    ∃ y, Exec w depthLoop x y (46 * count + 2) ∧
      (∀ j, i < j → j ≤ d → ∀ cell : Fin 7,
        y.mem (base + 7 * j + cell.val) = (sizes r g j).word cell) ∧
      ∀ a, a < base + 7 * (i + 1) ∨ base + 7 * (d + 1) ≤ a → y.mem a = x.mem a := by
  induction count generalizing i x with
  | zero =>
    have hg : ¬ (Cond.lt zeroReg remaining).Holds x := by simp [Cond.Holds, h0, hcount]
    exact ⟨x, Exec.loop_exit hg, fun _ _ _ _ => by omega, fun _ _ => rfl⟩
  | succ count ih =>
    have hi : i + 1 ≤ d := by omega
    have hf := hcap.of_le (capacity_mono r g hi)
    have hf' : Fits w (((sizes r g i).next r g).bound) := by rwa [sizes_next]
    obtain ⟨u, hu, huGrow, huMem⟩ := grow_exec w r g _ (x.comap work) hx hf'
    let z := u.extend work x
    have hz : Exec w (growCode.rename work) x z 29 := Exec.rename work.injective hu
    have hc : z.comap work = u := Data.comap_extend work.injective u x
    have hzGrow : GrowImage r g (sizes r g (i + 1)) (z.comap work) := by
      rw [hc, ← sizes_next]
      exact huGrow
    have hzp : z.regs ptr = base + 7 * (i + 1) := (keptCtrl u x 0).trans hptr
    have hz1 : z.regs oneReg = 1 := (keptCtrl u x 3).trans h1
    have ha' : Fits w (base + 7 * (i + 1) + 7) := ha.of_le (by omega)
    obtain ⟨v, hv, hvBank, hvPtr, hvCount, hvZero, hvOne, hvRow, hvMem⟩ :=
      emitSizes_exec w r g (base + 7 * (i + 1)) (sizes r g (i + 1)) z hzGrow hzp hz1 ha'
    have hvCount' : v.regs remaining = count + 1 :=
      hvCount.trans ((keptCtrl u x 1).trans hcount)
    let a := v.set remaining count
    have haddr : Fits w count := ha.of_le (by omega)
    have hsub : 1 ≤ v.regs remaining := by omega
    have hdec : Exec w (.op (.exactBin .sub remaining remaining oneReg) : Code .exact 21)
        v a 1 := by
      refine WP.Exact.exec ?_
      wram_exec [hvCount', hvOne, hsub, haddr]
      rfl
    have hbank : (a.comap work).regs = (z.comap work).regs := by
      funext j
      have hne : work j ≠ remaining := by
        intro h
        have he := congrArg Fin.val h
        change j.val = 18 at he
        omega
      change (Function.update v.regs remaining count) (work j) = z.regs (work j)
      rw [Function.update_of_ne hne]
      exact congrArg (fun data : Data 17 => data.regs j) hvBank
    have haGrow : GrowImage r g (sizes r g (i + 1)) (a.comap work) := by
      unfold GrowImage at hzGrow ⊢
      rw [hbank]
      exact hzGrow
    have haPtr : a.regs ptr = base + 7 * (i + 1 + 1) := by
      change v.regs ptr = _
      omega
    have haCount : a.regs remaining = count := rfl
    have ha0 : a.regs zeroReg = 0 := hvZero.trans ((keptCtrl u x 2).trans h0)
    have ha1 : a.regs oneReg = 1 := hvOne
    obtain ⟨y, hy, hyRows, hyMem⟩ := ih a (i + 1) (by omega)
      haGrow haPtr haCount ha0 ha1
    have hguard : (Cond.lt zeroReg remaining).Holds x := by simp [Cond.Holds, h0, hcount]
    have hbody : Exec w emitMore x a 44 := hz.seq (hv.seq hdec)
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [show 46 * (count + 1) + 2 = 44 + (46 * count + 2) + 2 by omega]
      exact Exec.loop_iter hguard hbody hy
    · intro j h₁ h₂ cell
      by_cases he : j = i + 1
      · subst j
        have hs : base + 7 * (i + 1) + cell.val < base + 7 * (i + 1 + 1) := by
          have := cell.isLt
          omega
        exact (hyMem _ (.inl hs)).trans (hvRow cell)
      · exact hyRows j (by omega) h₂ cell
    · intro p hp
      have ha' : p < base + 7 * (i + 1 + 1) ∨ base + 7 * (d + 1) ≤ p :=
        hp.imp (by omega) id
      have hz' : p < base + 7 * (i + 1) ∨ base + 7 * (i + 1) + 7 ≤ p :=
        hp.imp_right (by omega)
      exact (hyMem p ha').trans ((hvMem p hz').trans (congrFun huMem p))

/-- The metadata table is populated natively, in linear depth time, with exact allocation
and cardinality words at each depth. -/
theorem tableCode_exec (w r g depth base : ℕ) (mem : ℕ → ℕ)
    (hcap : Fits w ((sizes r g depth).bound)) (ha : Fits w (base + 7 * (depth + 1))) :
    ∃ y, Exec w tableCode (tableInitial r g depth base mem) y (46 * depth + 19) ∧
      (∀ i ≤ depth, ∀ j : Fin 7, y.mem (base + 7 * i + j.val) = (sizes r g i).word j) ∧
      ∀ a, a < base ∨ base + 7 * (depth + 1) ≤ a → y.mem a = mem a := by
  have h₀ := hcap.of_le (capacity_mono r g (Nat.zero_le depth))
  obtain ⟨u, hu, huAt, huCtrl, huMem⟩ := initializedSizes_exec w r g depth base mem h₀
  have hb : u.regs ptr = base := congrFun huCtrl 0
  have hc : u.regs remaining = depth := congrFun huCtrl 1
  have hz : u.regs zeroReg = 0 := congrFun huCtrl 2
  have h1 : u.regs oneReg = 1 := congrFun huCtrl 3
  obtain ⟨v, hv, hvBank, hvPtr, hvCount, hvZero, hvOne, hvRow, hvMem⟩ :=
    emitSizes_exec w r g base _ u huAt hb h1 (ha.of_le (by omega))
  have hvAt : GrowImage r g (sizes r g 0) (v.comap work) := by
    unfold GrowImage at huAt ⊢
    rw [hvBank]
    exact huAt
  obtain ⟨y, hy, hyRows, hyMem⟩ := depthLoop_exec w r g depth base v 0 depth (Nat.zero_add _)
    hvAt hvPtr (hvCount.trans hc) (hvZero.trans hz) hvOne hcap ha
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [show 46 * depth + 19 = 3 + (14 + (46 * depth + 2)) by omega]
    exact hu.seq (hv.seq hy)
  · intro i hi j
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero]
      have hj : base + j.val < base + 7 * (0 + 1) := by have := j.isLt; omega
      exact (hyMem _ (.inl hj)).trans (hvRow j)
    | succ i => exact hyRows _ (Nat.zero_lt_succ _) hi j
  · intro a hh
    have hf : a < base + 7 * (0 + 1) ∨ base + 7 * (depth + 1) ≤ a :=
      hh.imp_left (by omega)
    exact (hyMem a hf).trans ((hvMem a (hh.imp_right (by omega))).trans (congrFun huMem a))

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BatcherTraversal
