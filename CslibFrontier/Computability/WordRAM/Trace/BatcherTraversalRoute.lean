/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BatcherTraversalSizes
import all CslibFrontier.Computability.WordRAM.Trace.BatcherTraversal
import all CslibFrontier.Computability.WordRAM.Trace.BatcherTraversalSizes

/-!
# Stack-free routing to a sorter postorder task
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BatcherTraversal

/-- The two subroutines identified by a traversal cursor. -/
inductive Routine where
  /-- Process a merge subproblem. -/
  | merge
  /-- Process a full sort subproblem. -/
  | sort

/-- A rank within the postorder of a merge or a sort. -/
structure Cursor where
  /-- The selected subroutine. -/
  routine : Routine
  /-- Recursion depth of the subroutine. -/
  depth : ℕ
  /-- Start of the subroutine's reservation. -/
  base : ℕ
  /-- Direction of this sort or merge. -/
  ascending : Bool
  /-- Zero-based task number within the subroutine. -/
  rank : ℕ

/-- The subtree described by a cursor. -/
def Cursor.tree (c : Cursor) : Tree :=
  match c.routine with
  | .merge => merge c.depth c.ascending
  | .sort => sort c.depth c.ascending

/-- Upper bound on the number of descent steps, allowing a switch from a sort
to its final merge at the same depth. -/
def Cursor.remaining (c : Cursor) : ℕ :=
  2 * c.depth + (match c.routine with | .merge => 0 | .sort => 1)

/-- Well-formed ranks are exactly the indices of that subtree's postorder. -/
def Cursor.Valid (r g : ℕ) (c : Cursor) : Prop :=
  c.rank < (c.tree.tasks r g c.base).length

/-- The designated task, expressed as a specification with a list lookup. -/
def Cursor.task (r g : ℕ) (c : Cursor) : Option Task :=
  (c.tree.tasks r g c.base)[c.rank]?

/-- Either select the task at this depth or replace the cursor by a child. -/
inductive Route where
  /-- The requested task is formed directly at this cursor. -/
  | ready (task : Task)
  /-- The requested task lies in another subproblem. -/
  | descend (cursor : Cursor)

private def identityTask (r g base : ℕ) : Task :=
  ⟨Tree.identity.root r g base, .identity⟩

private def mergeRoute (r g depth base : ℕ) (up : Bool) (i : ℕ) : Route :=
  match depth with
  | 0 => .ready (identityTask r g base)
  | d + 1 =>
    let m := merge d up
    let p := Tree.parallel m m
    let a := Tree.layer (BitonicSort.arity d) up
    let s := sizes r g d
    let leftBase := base + a.localWords r g
    let rightBase := leftBase + s.mergeWords
    if i = 0 then .ready ⟨a.root r g base, .layer s.records up⟩
    else if i < 1 + s.mergeTasks then
      .descend ⟨.merge, d, leftBase, up, i - 1⟩
    else if i < 1 + 2 * s.mergeTasks then
      .descend ⟨.merge, d, rightBase, up, i - (1 + s.mergeTasks)⟩
    else if i = 1 + 2 * s.mergeTasks then
      .ready (joinTask .parallel r g leftBase m m)
    else
      .ready (joinTask .sequential r g base a p)

private def sortRoute (r g depth base : ℕ) (up : Bool) (i : ℕ) : Route :=
  match depth with
  | 0 => .ready (identityTask r g base)
  | d + 1 =>
    let l := sort d true
    let h := sort d false
    let p := Tree.parallel l h
    let m := merge (d + 1) up
    let s := sizes r g d
    let finish := 2 * s.sortTasks
    let mergeBase := base + 2 * s.sortWords + p.localWords r g
    if i < s.sortTasks then
      .descend ⟨.sort, d, base, true, i⟩
    else if i < finish then
      .descend ⟨.sort, d, base + s.sortWords, false, i - s.sortTasks⟩
    else if i = finish then
      .ready (joinTask .parallel r g base l h)
    else if i < finish + 1 + (sizes r g (d + 1)).mergeTasks then
      .descend ⟨.merge, d + 1, mergeBase, up, i - (finish + 1)⟩
    else
      .ready (joinTask .sequential r g base p m)

/-- A single routing decision uses the two depths' capacity words and the current cursor. -/
def Cursor.route (r g : ℕ) (c : Cursor) : Route :=
  match c.routine with
  | .merge => mergeRoute r g c.depth c.base c.ascending c.rank
  | .sort => sortRoute r g c.depth c.base c.ascending c.rank

private theorem valid_of_task {r g : ℕ} {c : Cursor} {t : Task}
    (h : c.task r g = some t) : c.Valid r g :=
  List.getElem?_eq_some_iff.mp h |>.choose

/-- A routing decision preserves the selected task and decreases the descent budget. -/
def Routed (r g : ℕ) (c : Cursor) : Route → Prop
  | .ready t => c.task r g = some t
  | .descend next => next.Valid r g ∧ c.task r g = next.task r g ∧
      next.remaining < c.remaining

private theorem routed_descend {r g : ℕ} {c next : Cursor}
    (hc : c.Valid r g) (he : c.task r g = next.task r g)
    (hd : next.remaining < c.remaining) : Routed r g c (.descend next) := by
  refine ⟨?_, he, hd⟩
  have h : c.task r g = some ((c.tree.tasks r g c.base)[c.rank]'hc) :=
    List.getElem?_eq_getElem hc
  exact valid_of_task (he.symm.trans h)

private theorem mergeRoute_correct (r g d b i : ℕ) (up : Bool)
    (h : (Cursor.mk .merge d b up i).Valid r g) :
    Routed r g ⟨.merge, d, b, up, i⟩ (mergeRoute r g d b up i) := by
  cases d with
  | zero =>
    have hi : i = 0 := by
      have hh : i < 1 := h
      omega
    subst i
    rfl
  | succ d =>
    let m := merge d up
    let p := Tree.parallel m m
    let a := Tree.layer (BitonicSort.arity d) up
    let lb := b + a.localWords r g
    let rb := lb + (sizes r g d).mergeWords
    let x := m.tasks r g lb
    let y := m.tasks r g rb
    let pa := joinTask .parallel r g lb m m
    let sa := joinTask .sequential r g b a p
    let layer : Task := ⟨a.root r g b, .layer (BitonicSort.arity d) up⟩
    let post := [layer] ++ (x ++ y ++ [pa]) ++ [sa]
    have hs : m.words r g = (sizes r g d).mergeWords := merge_words_up r g d up
    have ht : (merge (d + 1) up).tasks r g b = post := by
      unfold post x y rb lb
      simp only [merge, Tree.tasks, Tree.words, ← hs]
      rfl
    have hx : x.length = (sizes r g d).mergeTasks := merge_task_count r g lb d up
    have hy : y.length = (sizes r g d).mergeTasks := merge_task_count r g rb d up
    have hi : i < post.length := by
      change i < ((merge (d + 1) up).tasks r g b).length at h
      rwa [ht] at h
    have hp : i < 2 * (sizes r g d).mergeTasks + 3 := by
      simp only [post, List.length_append, List.length_singleton, hx, hy] at hi
      omega
    rw [mergeRoute]
    dsimp only
    split
    · rename_i hzero
      subst i
      change ((merge (d + 1) up).tasks r g b)[0]? = some layer
      rw [ht]
      rfl
    · rename_i hzero
      split
      · rename_i hleft
        apply routed_descend h
        · change ((merge (d + 1) up).tasks r g b)[i]? = x[i - 1]?
          simp only [ht, post, List.getElem?_append, List.length_append,
            List.length_singleton, hx, hy]
          repeat' split <;> try omega
          rfl
        · change 2 * d + 0 < 2 * (d + 1) + 0
          omega
      · rename_i hleft
        split
        · rename_i hright
          apply routed_descend h
          · change ((merge (d + 1) up).tasks r g b)[i]? = y[i - (1 + (sizes r g d).mergeTasks)]?
            simp only [ht, post, List.getElem?_append, List.length_append,
              List.length_singleton, hx, hy]
            repeat' split <;> try omega
            congr 1
            omega
          · change 2 * d + 0 < 2 * (d + 1) + 0
            omega
        · rename_i hright
          split
          · rename_i hlast
            change ((merge (d + 1) up).tasks r g b)[i]? = some pa
            simp only [ht, post, List.getElem?_append, List.length_append,
              List.length_singleton, hx, hy]
            repeat' split <;> try omega
            rw [show i - 1 - ((sizes r g d).mergeTasks + (sizes r g d).mergeTasks) = 0 by omega]
            rfl
          · rename_i hlast
            change ((merge (d + 1) up).tasks r g b)[i]? = some sa
            simp only [ht, post, List.getElem?_append, List.length_append,
              List.length_singleton, hx, hy]
            repeat' split <;> try omega
            rw [show i - (1 + ((sizes r g d).mergeTasks + (sizes r g d).mergeTasks + 1)) = 0
              by omega]
            rfl

private theorem sortRoute_correct (r g d b i : ℕ) (up : Bool)
    (h : (Cursor.mk .sort d b up i).Valid r g) :
    Routed r g ⟨.sort, d, b, up, i⟩ (sortRoute r g d b up i) := by
  cases d with
  | zero =>
    have hi : i = 0 := by
      have hh : i < 1 := h
      omega
    subst i
    rfl
  | succ d =>
    let l := sort d true
    let m := sort d false
    let p := Tree.parallel l m
    let a := merge (d + 1) up
    let mb := b + (l.words r g + m.words r g + p.localWords r g)
    let x := l.tasks r g b
    let y := m.tasks r g (b + (sizes r g d).sortWords)
    let z := a.tasks r g mb
    let pa := joinTask .parallel r g b l m
    let sa := joinTask .sequential r g b p a
    let post := (x ++ y ++ [pa]) ++ z ++ [sa]
    let ns := (sizes r g d).sortTasks
    let nm := (sizes r g (d + 1)).mergeTasks
    have hm : m.words r g = (sizes r g d).sortWords := sort_words_up r g d false
    have ht : (sort (d + 1) up).tasks r g b = post := rfl
    have hx : x.length = ns := sort_task_count r g b d true
    have hy : y.length = ns := sort_task_count r g _ d false
    have hz : z.length = nm := merge_task_count r g mb (d + 1) up
    have hi : i < 2 * ns + nm + 2 := by
      change i < ((sort (d + 1) up).tasks r g b).length at h
      rw [ht] at h
      simp only [post, List.length_append, List.length_singleton, hx, hy, hz] at h
      omega
    rw [sortRoute]
    dsimp only
    split
    · rename_i hh
      apply routed_descend h
      · change ((sort (d + 1) up).tasks r g b)[i]? = x[i]?
        simp only [ht, post, List.getElem?_append, List.length_append,
          List.length_singleton, hx, hy, hz]
        change i < ns at hh
        repeat' split <;> try omega
        rfl
      · change 2 * d + 1 < 2 * (d + 1) + 1
        omega
    · rename_i h₀
      change ¬i < ns at h₀
      split
      · rename_i hh
        change i < 2 * ns at hh
        apply routed_descend h
        · change ((sort (d + 1) up).tasks r g b)[i]? = y[i - ns]?
          simp only [ht, post, List.getElem?_append, List.length_append,
            List.length_singleton, hx, hy, hz]
          repeat' split <;> try omega
          rfl
        · change 2 * d + 1 < 2 * (d + 1) + 1
          omega
      · rename_i h₁
        change ¬i < 2 * ns at h₁
        split
        · rename_i hh
          change i = 2 * ns at hh
          change ((sort (d + 1) up).tasks r g b)[i]? = some pa
          simp only [ht, post, List.getElem?_append, List.length_append,
            List.length_singleton, hx, hy, hz]
          repeat' split <;> try omega
          rw [show i - (ns + ns) = 0 by omega]
          rfl
        · rename_i h₂
          change i ≠ 2 * ns at h₂
          split
          · rename_i hh
            change i < 2 * ns + 1 + nm at hh
            apply routed_descend h
            · let entry := b + 2 * (sizes r g d).sortWords + p.localWords r g
              have hb : entry = mb := by
                change _ = b + ((sizes r g d).sortWords + m.words r g + p.localWords r g)
                rw [hm]
                omega
              change ((sort (d + 1) up).tasks r g b)[i]? =
                (a.tasks r g entry)[i - (2 * ns + 1)]?
              rw [hb]
              change _ = z[i - (2 * ns + 1)]?
              simp only [ht, post, List.getElem?_append, List.length_append,
                List.length_singleton, hx, hy, hz]
              repeat' split <;> try omega
              congr 1
              omega
            · change 2 * (d + 1) + 0 < 2 * (d + 1) + 1
              omega
          · rename_i hh
            change ¬i < 2 * ns + 1 + nm at hh
            change ((sort (d + 1) up).tasks r g b)[i]? = some sa
            simp only [ht, post, List.getElem?_append, List.length_append,
              List.length_singleton, hx, hy, hz]
            repeat' split <;> try omega
            rw [show i - (ns + ns + 1 + nm) = 0 by omega]
            rfl

/-- The cursor chooses precisely the task allocated by the recursive postorder. -/
theorem Cursor.route_correct (r g : ℕ) (c : Cursor) (h : c.Valid r g) :
    Routed r g c (c.route r g) := by
  obtain ⟨routine, depth, base, up, rank⟩ := c
  cases routine
  · exact mergeRoute_correct r g depth base rank up h
  · exact sortRoute_correct r g depth base rank up h

/-- Bounded postorder lookup. The budget counts routing decisions, including the final
decision at the cursor where the task is formed. -/
def Cursor.lookup (r g : ℕ) : ℕ → Cursor → Option Task
  | 0, _ => none
  | fuel + 1, c =>
    match c.route r g with
    | .ready t => some t
    | .descend child => child.lookup r g fuel

/-- A depth-linear descent suffices for exact lookup and does not require the task list. -/
theorem Cursor.lookup_eq (r g fuel : ℕ) (c : Cursor) (h : c.Valid r g)
    (hf : c.remaining < fuel) : c.lookup r g fuel = c.task r g := by
  induction fuel generalizing c with
  | zero => omega
  | succ fuel ih =>
    have hc := c.route_correct r g h
    rw [Cursor.lookup]
    cases hroute : c.route r g with
    | ready t =>
      simp only [Routed, hroute] at hc
      exact hc.symm
    | descend child =>
      simp only [Routed, hroute] at hc
      exact (ih _ hc.1 (by have hm := hc.2.2; omega)).trans hc.2.1.symm

/-- Additive cost of traversing all allocated regions. -/
def Task.span (t : Task) : ℕ :=
  4 * t.target.gates + 5 * t.target.width + 1

/-- Each local reservation is charged exactly once to the postorder. -/
theorem Tree.tasks_span_sum (r g base : ℕ) (t : Tree) :
    ((t.tasks r g base).map Task.span).sum = t.words r g := by
  induction t generalizing base with
  | identity | layer => rfl
  | parallel a b ha hb | sequential a b ha hb =>
    simp only [Tree.tasks, List.map_append, List.sum_append, ha, hb, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Tree.words]
    rfl

/-- A single bound covers the sum of arithmetic lookup overhead and all work local to
the task regions. -/
theorem Tree.tasks_charge (r g base overhead coefficient : ℕ) (t : Tree) :
    ((t.tasks r g base).map (fun a => overhead + coefficient * a.span)).sum ≤
      (overhead + coefficient) * t.words r g := by
  rw [List.sum_map_add, List.sum_map_mul_left, Tree.tasks_span_sum, List.map_const',
    List.sum_replicate, smul_eq_mul, Nat.mul_comm _ overhead, Nat.add_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (t.tasks_length_le_words r g base)) _

/-- The seven words for each depth, produced by the native metadata writer. -/
def SizeTape (r g depth base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ d ≤ depth, ∀ j : Fin 7, mem (base + 7 * d + j.val) = (sizes r g d).word j

private abbrev tableBase : Fin 12 := 7
private abbrev tableDepth : Fin 12 := 8
private abbrev tableStride : Fin 12 := 9
private abbrev one : Fin 12 := 10
private abbrev readPtr : Fin 12 := 11

private abbrev fields : Fin 7 ↪ Fin 12 := Fin.castAddEmb 5

private def readField (j : Fin 7) : Code .exact 12 :=
  .seq (.op (.load (fields j) readPtr)) (.op (.exactBin .add readPtr readPtr one))

private def readFields : Code .exact 12 :=
  .seq (readField 0) <|
  .seq (readField 1) <|
  .seq (readField 2) <|
  .seq (readField 3) <|
  .seq (readField 4) <|
  .seq (readField 5) (readField 6)

/-- Read a row of the depth table. The destination words occupy registers zero to six. -/
def readSizeCode : Code .exact 12 :=
  .seq (.op (.exactBin .mul readPtr tableDepth tableStride)) <|
  .seq (.op (.exactBin .add readPtr tableBase readPtr)) readFields

/-- The row reader's table address, depth, and arithmetic constants. -/
def ReadsSize (base d : ℕ) (x : Data 12) : Prop :=
  x.regs tableBase = base ∧ x.regs tableDepth = d ∧
    x.regs tableStride = 7 ∧ x.regs one = 1

/-- The returned row in register order, together with the unchanged reader inputs. -/
def RowsRead (r g base d : ℕ) (x : Data 12) : Prop :=
  x.regs ∘ fields = (sizes r g d).word ∧ ReadsSize base d x

/-- The depth-table lookup preserves its address inputs and reads the seven exact output
words in a fixed sixteen native steps. -/
theorem readSizeCode_exec (w r g depth base d : ℕ) (x : Data 12)
    (xAt : ReadsSize base d x) (ht : SizeTape r g depth base x.mem)
    (hd : d ≤ depth) (hf : Fits w (base + 7 * (depth + 1))) :
    ∃ y, Exec w readSizeCode x y 16 ∧ RowsRead r g base d y ∧ y.mem = x.mem := by
  obtain ⟨hb, hi, hstride, h1⟩ := xAt
  have hl (j : Fin 7) : x.mem (base + 7 * d + j.val) = (sizes r g d).word j := ht d hd j
  apply WP.Exact.exists_exec
  wram_exec (disch := first | (apply hf.of_le; omega) | fits)
    [readSizeCode, readFields, readField, hb, hi, hstride, h1, Nat.mul_comm d 7]
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · funext j
    fin_cases j
    · exact hl 0
    · exact hl 1
    · exact hl 2
    · exact hl 3
    · exact hl 4
    · exact hl 5
    · exact hl 6
  · simp [ReadsSize, Data.set_regs, Function.update, Fin.ext_iff, Fin.castAddEmb,
      hb, hi, hstride, h1]

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BatcherTraversal
