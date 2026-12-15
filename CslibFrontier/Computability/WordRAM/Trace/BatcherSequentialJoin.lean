/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BatcherTraversalGeometry
import all CslibFrontier.Computability.WordRAM.Trace.BatcherTraversal
import all CslibFrontier.Computability.WordRAM.Trace.BatcherTraversalRoute
public import CslibFrontier.Computability.WordRAM.Trace.ContinuationPadding
import all CslibFrontier.Computability.WordRAM.Trace.ContinuationPadding
import all CslibFrontier.Computability.WordRAM.Trace.BatcherLiveWires
import all CslibFrontier.Computability.WordRAM.Trace.GraphDescription
import all CslibFrontier.Computability.WordRAM.Trace.BatcherTraversalGeometry

/-!
# Native sequential joins of two allocated sorter descriptors
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BatcherTraversal

open Circuits Circuits.Boolean

/-- A completed child region stores its exact normalized descriptor and compact outputs. -/
structure RegionImage {n m : ℕ} (C : Circuit signature n m) (R : Region) (mem : ℕ → ℕ) :
    Prop where
  /-- Exact normalized row words and gate opcodes. -/
  description : DescriptionImage C R.rows R.ops mem
  /-- The designated wires in their original order. -/
  compact : ∀ i : Fin m, mem (R.base + i.val) = (C.outputs i).toNat

/-- A later task that leaves this region unchanged also leaves the child's image unchanged. -/
theorem RegionImage.frame {n m : ℕ} {C : Circuit signature n m} {R : Region}
    {mem mem' : ℕ → ℕ} (h : RegionImage C R mem) (hw : R.width = m)
    (hg : R.gates = C.size) (hframe : ∀ a < R.stop, mem' a = mem a) :
    RegionImage C R mem' := by
  have hrows : R.ops = R.rows + 3 * (C.size + m) := by rw [Region.ops, hw, hg]
  have hstop : R.stop = R.ops + C.size + 1 := by rw [Region.stop, hg]
  have hfeed : R.feed = R.base + m := by rw [Region.feed, hw]
  have hbefore : R.feed ≤ R.rows := Nat.le_add_right ..
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j hj
    rw [(graphDescription_lengths C).1] at hj
    exact (hframe _ (by omega)).trans (h.description.rows _ (by
      rw [(graphDescription_lengths C).1]
      exact hj))
  · intro j hj
    exact (hframe _ (by omega)).trans (h.description.opcodes j hj)
  · intro j
    have := j.isLt
    exact (hframe _ (by omega)).trans (h.compact j)

namespace SequentialJoin

private abbrev rowBank : Fin 6 ↪ Fin 58 := Fin.castAddEmb 52
private abbrev opBank : Fin 6 ↪ Fin 58 :=
  ⟨fun j => ⟨6 + j.val, by have := j.isLt; omega⟩,
    fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
private abbrev feedBank : Fin 6 ↪ Fin 58 :=
  ⟨fun j => ⟨12 + j.val, by have := j.isLt; omega⟩,
    fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
private abbrev continueBank : Fin 40 ↪ Fin 58 := Fin.natAddEmb 18

/-- Copy the first child's descriptor and output feed, then relocate the second
child against that feed and emit the new normalized output rows. -/
def code : Code .exact 58 :=
  .seq (LiveWires.copyRange.rename rowBank) <|
  .seq (LiveWires.copyRange.rename opBank) <|
  .seq (LiveWires.copyRange.rename feedBank) (descriptionContinuationCode.rename continueBank)

/-- Numeric layout of the second child relative to its new sequential prefix. -/
def layout (left right target : Region) : Layout :=
  ⟨right.rows, target.rows + 3 * left.gates, right.ops, target.ops + left.gates,
    target.feed, target.width, target.width + left.gates, right.gates⟩

/-- Initialize the fixed copy and continuation stages at the three selected regions. -/
def initial (left right target : Region) (mem : ℕ → ℕ) : Data 58 :=
  ⟨Fin.append (Fin.append (Fin.append
      (LiveWires.copyInitial left.rows target.rows (3 * (left.gates + left.width)) mem).regs
      (LiveWires.copyInitial left.ops target.ops left.gates mem).regs)
      (LiveWires.copyInitial left.base target.feed left.width mem).regs)
    (descriptionContinuationInitial (layout left right target) target.base target.width mem).regs,
    mem⟩

private theorem clone_exec (w : ℕ) (f : Fin 6 ↪ Fin 58) (x : Data 58)
    (src dst n : ℕ) (h : x.comap f = LiveWires.copyInitial src dst n x.mem)
    (hsep : src + n ≤ dst) (hf : Fits w (dst + n)) :
    ∃ y, Exec w (LiveWires.copyRange.rename f) x y (7 * n + 2) ∧
      (∀ i < n, y.mem (dst + i) = x.mem (src + i)) ∧
      ∀ a, a < dst ∨ dst + n ≤ a → y.mem a = x.mem a := by
  obtain ⟨v, hv, hvVals, hvMem⟩ :=
    LiveWires.copyRange_exec w n (LiveWires.copyInitial src dst n x.mem) rfl rfl rfl
      (hf.of_le (by change src + n ≤ dst + n; omega)) hf hsep
  exact ⟨v.extend f x, Exec.rename f.injective (by rw [h]; exact hv), hvVals, hvMem⟩

private theorem rowBank_lt (i : Fin 6) : (rowBank i).val < 6 := i.isLt
private theorem opBank_val (i : Fin 6) : (opBank i).val = 6 + i.val := rfl
private theorem feedBank_val (i : Fin 6) : (feedBank i).val = 12 + i.val := rfl
private theorem continueBank_val (i : Fin 40) : (continueBank i).val = 18 + i.val := rfl

private theorem clone_keeps {w T : ℕ} {f : Fin 6 ↪ Fin 58} {x y : Data 58}
    (h : Exec w (LiveWires.copyRange.rename f) x y T) (i : Fin 58)
    (hi : ∀ j, f j ≠ i) : y.regs i = x.regs i :=
  h.regs_eq (Code.preserves_rename_of_forall_ne _ _ _ hi)

/-- The native sequential writer produces the composition of two complete child
images. Its three writes and the continuation remain inside the fresh parent span. -/
theorem code_exec {m : ℕ} (w : ℕ) (before block : Circuit signature m m)
    (left right target : Region) (mem : ℕ → ℕ)
    (hLeft : RegionImage before left mem) (hRight : RegionImage block right mem)
    (hwl : left.width = m) (hwr : right.width = m) (hwt : target.width = m)
    (hgl : left.gates = before.size) (hgr : right.gates = block.size)
    (hgt : target.gates = before.size + block.size)
    (hleft : left.stop ≤ target.base) (hright : right.stop ≤ target.base)
    (hf : Fits w target.stop) :
    ∃ y, ExecWithin w code (initial left right target mem) y
        (28 * before.size + 33 * block.size + 50 * m + 12) ∧
      RegionImage (block.comp before) target y.mem ∧
      ∀ a, a < target.base ∨ target.stop ≤ a → y.mem a = mem a := by
  let x := initial left right target mem
  let L := layout left right target
  let nRows := 3 * (left.gates + left.width)
  have hLo : left.ops = left.rows + nRows := rfl
  have hLs : left.stop = left.ops + left.gates + 1 := rfl
  have hLf : left.feed = left.base + left.width := rfl
  have hLr : left.rows = left.feed + left.width := rfl
  have hRo : right.ops = right.rows + 3 * (right.gates + right.width) := rfl
  have hRs : right.stop = right.ops + right.gates + 1 := rfl
  have hTf : target.feed = target.base + target.width := rfl
  have hTr : target.rows = target.feed + target.width := rfl
  have hTo : target.ops = target.rows + 3 * (target.gates + target.width) := rfl
  have hTs : target.stop = target.ops + target.gates + 1 := rfl
  have hBeforeRow : target.rows + nRows ≤ target.ops := by
    dsimp only [nRows]
    omega
  have hx : x.comap rowBank = LiveWires.copyInitial left.rows target.rows nRows mem := by
    ext j : 2
    · exact ((Fin.append_left _ _ (Fin.castAddEmb 6 (Fin.castAddEmb 6 j))).trans
        (Fin.append_left _ _ (Fin.castAddEmb 6 j))).trans (Fin.append_left _ _ j)
    · rfl
  obtain ⟨a, ha, haRows, haMem⟩ := clone_exec w rowBank x left.rows target.rows nRows hx
    (by omega) (hf.of_le (by omega))
  have haOp : a.comap opBank = LiveWires.copyInitial left.ops target.ops left.gates a.mem := by
    ext j : 2
    · change a.regs (opBank j) = _
      rw [clone_keeps ha _ (by
        intro i he
        have he' := congrArg Fin.val he
        have hi := rowBank_lt i
        have hj := opBank_val j
        omega)]
      exact ((Fin.append_left _ _ (Fin.castAddEmb 6 (Fin.natAddEmb 6 j))).trans
        (Fin.append_left _ _ (Fin.natAddEmb 6 j))).trans (Fin.append_right _ _ j)
    · rfl
  obtain ⟨b, hb, hbOps, hbMem⟩ := clone_exec w opBank a left.ops target.ops left.gates haOp
    (by omega) (hf.of_le (by omega))
  have hbFeed : b.comap feedBank =
      LiveWires.copyInitial left.base target.feed left.width b.mem := by
    ext j : 2
    · change b.regs (feedBank j) = _
      rw [clone_keeps hb _ (by
        intro i he
        have he' := congrArg Fin.val he
        have hi := opBank_val i
        have hj := feedBank_val j
        have := i.isLt
        omega), clone_keeps ha _ (by
        intro i he
        have he' := congrArg Fin.val he
        have hi := rowBank_lt i
        have hj := feedBank_val j
        omega)]
      exact (Fin.append_left _ _ (Fin.natAddEmb 12 j)).trans (Fin.append_right _ _ j)
    · rfl
  obtain ⟨u, hu, huFeed, huMem⟩ := clone_exec w feedBank b left.base target.feed
    left.width hbFeed (by omega) (hf.of_le (by omega))
  have huBank : u.comap continueBank =
      descriptionContinuationInitial L target.base target.width u.mem := by
    ext j : 2
    · change u.regs (continueBank j) = _
      rw [clone_keeps hu _ (by
        intro i he
        have he' := congrArg Fin.val he
        have hi := feedBank_val i
        have hj := continueBank_val j
        have := i.isLt
        omega), clone_keeps hb _ (by
        intro i he
        have he' := congrArg Fin.val he
        have hi := opBank_val i
        have hj := continueBank_val j
        have := i.isLt
        omega), clone_keeps ha _ (by
        intro i he
        have he' := congrArg Fin.val he
        have hi := rowBank_lt i
        have hj := continueBank_val j
        omega)]
      exact Fin.append_right _ _ j
    · rfl
  have huOutside (p : ℕ) (h : p < target.base ∨ target.stop ≤ p) : u.mem p = mem p :=
    (huMem p (h.imp (by omega) (by omega))).trans
      ((hbMem p (h.imp (by omega) (by omega))).trans (haMem p (h.imp (by omega) (by omega))))
  have huBefore : DescriptionImage before target.rows target.ops u.mem := by
    constructor
    · intro j hj
      have hj' : j < nRows := by
        change j < 3 * (left.gates + left.width)
        rw [hgl, hwl, ← (graphDescription_lengths before).1]
        exact hj
      rw [huMem _ (.inr (by omega)), hbMem _ (.inl (by omega)), haRows j hj']
      exact hLeft.description.rows j hj
    · intro j hj
      rw [huMem _ (.inr (by omega)), hbOps j (by omega), haMem _ (.inl (by omega))]
      exact hLeft.description.opcodes j hj
  have huRight : DescriptionImage block L.sourceRows L.sourceOps u.mem :=
    (hRight.frame hwr hgr (fun p hp => huOutside p (.inl (hp.trans_le hright)))).description
  have hFeed (j : Fin m) : u.mem (L.feed + j.val) = (before.outputs j).toNat := by
    change u.mem (target.feed + j.val) = _
    have hj := j.isLt
    rw [huFeed j.val (by omega), hbMem _ (.inl (by omega)), haMem _ (.inl (by omega))]
    exact hLeft.compact j
  have hLr' : L.targetRows = target.rows + 3 * before.size := by
    change _ + 3 * left.gates = _
    rw [hgl]
  have hLo' : L.targetOps = target.ops + before.size := by
    change _ + left.gates = _
    rw [hgl]
  have hLay : L.gates = block.size := hgr
  have hFront : L.frontier = m + before.size := by
    change target.width + left.gates = _
    rw [hwt, hgl]
  have hSource : L.sourceRows + (graphDescription block.code).1.length + 1 ≤ target.base := by
    change right.rows + _ + 1 ≤ _
    rw [(graphDescription_lengths block).1]
    omega
  have hOut : L.targetRows + 3 * (block.size + m) ≤ target.ops := by
    rw [hLr']
    omega
  have hSep : Separated L := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change right.rows + 3 * right.gates ≤ _
      rw [hLr']
      omega
    · change right.ops + right.gates ≤ _
      rw [hLr']
      omega
    · change target.feed + target.width ≤ _
      rw [hLr']
      omega
    · rw [hLr', hLo', hLay]
      omega
  have hAddr : Fits w (L.targetOps + L.gates) := by
    rw [hLo', hLay]
    exact hf.of_le (by omega)
  have hlocal : Fits w (m + block.size) := hf.of_le (by omega)
  have hglobal : Fits w (m + before.size + block.size) := hf.of_le (by omega)
  obtain ⟨v, hv, hvDesc, hvWires, hvMem⟩ :=
    descriptionContinuation_exec w target.base target.rows target.ops before block L u.mem
      huBefore huRight hwt hLay hFront hFeed hSource
      (by omega) (by change _ ≤ target.feed; omega) hLr' hLo' hOut hSep hAddr hlocal hglobal
  have huw : u.comap continueBank =
      descriptionContinuationInitial L target.base m u.mem := by rw [← hwt]; exact huBank
  let y := v.extend continueBank u
  have hy := ExecWithin.rename continueBank.injective (by rw [huw]; exact hv)
  refine ⟨y, ?_, ⟨hvDesc, hvWires⟩, ?_⟩
  · refine (ha.within.seq (hb.within.seq (hu.within.seq hy))).mono ?_
    dsimp only [nRows]
    omega
  · intro p hh
    have hp₀ : p < target.base ∨ target.base + m ≤ p := hh.imp_right (by omega)
    have hp₁ : p < L.targetRows ∨ L.targetRows + 3 * (block.size + m) ≤ p :=
      hh.imp (by rw [hLr']; omega) (by omega)
    have hp₂ : p < L.targetOps ∨ L.targetOps + block.size ≤ p := by
      rw [hLo']
      exact hh.imp (by omega) (by omega)
    exact (hvMem p hp₀ hp₁ hp₂).trans (huOutside p hh)

end SequentialJoin

/-- Every join has the sum of its child gate counts. Sequential children use the
same payload width, and a parallel region concatenates the two widths. -/
theorem Tree.task_join_shape {tree : Tree} (hv : tree.Valid) (r g b : ℕ)
    {t : Task} {kind : Join} {left right : Region} (ht : t ∈ tree.tasks r g b)
    (ha : t.action = .join kind left right) :
    t.target.gates = left.gates + right.gates ∧
      match kind with
      | .parallel => t.target.width = left.width + right.width
      | .sequential => t.target.width = left.width ∧ t.target.width = right.width := by
  induction hv generalizing b with
  | identity =>
    simp only [Tree.tasks, List.mem_singleton] at ht
    subst t
    cases ha
  | layer n up =>
    simp only [Tree.tasks, List.mem_singleton] at ht
    subst t
    cases ha
  | @parallel a b' ha' hb' h₁ h₂ =>
    simp only [Tree.tasks, List.mem_append, List.mem_singleton] at ht
    rcases ht with (hl | hr) | rfl
    · exact h₁ _ hl
    · exact h₂ _ hr
    · cases ha
      simp [joinTask, Tree.root, Tree.region, Tree.records, Tree.comparisons, Nat.add_mul]
  | @sequential a b' ha' hb' hw h₁ h₂ =>
    simp only [Tree.tasks, List.mem_append, List.mem_singleton] at ht
    rcases ht with (hl | hr) | rfl
    · exact h₁ _ hl
    · exact h₂ _ hr
    · cases ha
      simp [joinTask, Tree.root, Tree.region, Tree.records, Tree.comparisons, Nat.add_mul, hw]

/-- A sequential task joins precisely the two earlier child regions in its allocation,
with a native cost linear in the parent span. -/
theorem SequentialJoin.task_exec {m : ℕ} (w r g b : ℕ) (tree : Tree) (hv : tree.Valid)
    (t : Task) (left right : Region) (before block : Circuit signature m m) (mem : ℕ → ℕ)
    (ht : t ∈ tree.tasks r g b) (h : t.action = .join .sequential left right)
    (hLeft : RegionImage before left mem) (hRight : RegionImage block right mem)
    (hw : left.width = m) (hgl : left.gates = before.size) (hgr : right.gates = block.size)
    (hf : Fits w t.target.stop) :
    ∃ y, ExecWithin w SequentialJoin.code (SequentialJoin.initial left right t.target mem)
        y (12 * t.span) ∧
      RegionImage (block.comp before) t.target y.mem ∧
      ∀ a, a < t.target.base ∨ t.target.stop ≤ a → y.mem a = mem a := by
  obtain ⟨hg, hwl, hwr⟩ := tree.task_join_shape hv r g b ht h
  have hL := tree.tasks_sources r g b ht left (by simp [Task.sources, h])
  have hR := tree.tasks_sources r g b ht right (by simp [Task.sources, h])
  have hwt : t.target.width = m := hwl.trans hw
  have hgt : t.target.gates = before.size + block.size := by rwa [hgl, hgr] at hg
  obtain ⟨y, hy, hyImage, hyMem⟩ := SequentialJoin.code_exec w before block left right
    t.target mem hLeft hRight hw (hwr.symm.trans hwt) hwt hgl hgr hgt hL hR hf
  refine ⟨y, hy.mono ?_, hyImage, hyMem⟩
  change _ ≤ 12 * (4 * t.target.gates + 5 * t.target.width + 1)
  rw [hgt, hwt]
  omega

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BatcherTraversal
