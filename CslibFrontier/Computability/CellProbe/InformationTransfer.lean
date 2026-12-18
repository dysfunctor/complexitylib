/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.CellProbe.Chronogram
public import CslibFrontier.Computability.CellProbe.Scheme
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Tauto

/-!
# The information transfer method for dynamic cell-probe schemes

The **information transfer method** of Pătraşcu and Demaine [PatrascuDemaine2006] proves
logarithmic and trade-off lower bounds for dynamic cell-probe data structures by tracking, across
every internal node of a balanced tree over the operation timeline, the set of memory cells
written during the left half of the node's interval and read before being overwritten during the
right half.

This module provides the problem-independent information transfer framework for step-indexed
deterministic cell-probe schemes (`Cslib.CellProbe.IndexedScheme`):

1. **Per-tree and per-interval read/write tracking:**
   * `Cslib.CellProbe.ProbeTree.writtenCells` and
     `Cslib.CellProbe.IndexedScheme.writtenCellsInterval`: cells overwritten during an execution.
   * `Cslib.CellProbe.ProbeTree.readBeforeWriteCells` and
     `Cslib.CellProbe.IndexedScheme.readBeforeWriteInterval`: cells whose initial value before the
     execution is read prior to any overwrite.
   * **Locality and replay** (`run_eq_of_eq_on_readBeforeWriteCells`,
     `runInterval_eq_of_eq_on_readBeforeWriteInterval`): two memories agreeing on
     `readBeforeWriteInterval` produce identical transcripts, probe counts, and post-memory
     contents on `writtenCellsInterval`.
2. **Information transfer and overlay encoding:**
   * `Cslib.CellProbe.IndexedScheme.infoTransfer`: cells written in `ops₁` and read before
     overwrite in `ops₂` (`writtenCellsInterval ops₁ ∩ readBeforeWriteInterval ops₂`).
   * **Overlay simulation** (`runInterval_transferOverlay_eq`): replaying `ops₂` from
     `transferOverlay` (the memory before `ops₁` patched only on `infoTransfer`) produces the exact
     same transcript as replaying from the true post-memory of `ops₁`.
   * **Counting / encoding lower bound** (`card_filter_infoTransfer_le_le_pow`,
     `card_mul_le_sum_card_infoTransfer`): if varying `ops₁` over `X` yields injective `ops₂`
     transcripts, at most `(cells * (2 ^ w - 1) + 1) ^ r` inputs have `#infoTransfer ≤ r`.
3. **Binary-tree potential summation:**
   * From the single-split potential inequality
     `#IT + #rbw(ops₁ ++ ops₂) ≤ #rbw(ops₁) + #rbw(ops₂)`
     (`card_infoTransfer_add_readBeforeWriteInterval_le`), telescoping induction over a complete
     binary tree of height `k` over `2 ^ k` segments yields
     `∑ d < k, ∑ j < 2 ^ d, #nodeInfoTransfer k d j ≤ seqProbes`
     (`sum_nodeInfoTransfer_le_seqProbes`).

## Main definitions

* `Cslib.CellProbe.ProbeTree.writtenCells`, `Cslib.CellProbe.ProbeTree.readBeforeWriteCells`
* `Cslib.CellProbe.IndexedScheme.writtenCellsInterval`,
  `Cslib.CellProbe.IndexedScheme.readBeforeWriteInterval`
* `Cslib.CellProbe.IndexedScheme.infoTransfer`, `Cslib.CellProbe.IndexedScheme.transferOverlay`
* `Cslib.CellProbe.IndexedScheme.segBlock`, `Cslib.CellProbe.IndexedScheme.nodeInfoTransfer`

## Main results

* `Cslib.CellProbe.IndexedScheme.runInterval_eq_of_eq_on_readBeforeWriteInterval`
* `Cslib.CellProbe.IndexedScheme.runInterval_transferOverlay_eq`
* `Cslib.CellProbe.IndexedScheme.card_filter_infoTransfer_le_le_pow`
* `Cslib.CellProbe.IndexedScheme.card_mul_le_sum_card_infoTransfer`
* `Cslib.CellProbe.IndexedScheme.card_infoTransfer_add_readBeforeWriteInterval_le`
* `Cslib.CellProbe.IndexedScheme.sum_nodeInfoTransfer_le_seqProbes`

## References

* [M. Pătraşcu and E. D. Demaine, *Logarithmic Lower Bounds in the Cell-Probe
  Model*][PatrascuDemaine2006]
-/

public section

namespace Cslib.CellProbe

open Finset

namespace ProbeTree

variable {S w : ℕ} {α : Type}

/-- Set of cells overwritten while executing `t` from memory `m`. -/
@[expose] def writtenCells : ProbeTree S w α → Mem S w → Finset (Fin S)
  | .pure _, _ => ∅
  | .liftBind (.read i) cont, m => writtenCells (cont (m i)) m
  | .liftBind (.write i v) cont, m =>
      insert i (writtenCells (cont PUnit.unit) (Function.update m i v))

/-- Set of cells read before being overwritten while executing `t` from memory `m`. These are the
only cells whose initial contents in `m` can influence the execution of `t`. -/
@[expose] def readBeforeWriteCells : ProbeTree S w α → Mem S w → Finset (Fin S)
  | .pure _, _ => ∅
  | .liftBind (.read i) cont, m => insert i (readBeforeWriteCells (cont (m i)) m)
  | .liftBind (.write i v) cont, m =>
      (readBeforeWriteCells (cont PUnit.unit) (Function.update m i v)).erase i

@[simp]
theorem writtenCells_pure (a : α) (m : Mem S w) :
    (pure a : ProbeTree S w α).writtenCells m = ∅ :=
  rfl

@[simp]
theorem readBeforeWriteCells_pure (a : α) (m : Mem S w) :
    (pure a : ProbeTree S w α).readBeforeWriteCells m = ∅ :=
  rfl

/-- Every cell read before overwrite is probed; in particular,
`#(t.readBeforeWriteCells m) ≤ t.probes m`. -/
theorem card_readBeforeWriteCells_le_probes (t : ProbeTree S w α) (m : Mem S w) :
    #(t.readBeforeWriteCells m) ≤ t.probes m := by
  refine (Finset.card_le_card ?_).trans (t.card_probedCells_le_probes m)
  induction t generalizing m with
  | pure _ => exact Finset.Subset.refl _
  | liftBind q cont ih =>
    cases q with
    | read i => exact Finset.insert_subset_insert i (ih (m i) m)
    | write i v =>
      exact (Finset.erase_subset i _).trans
        ((ih PUnit.unit (Function.update m i v)).trans (Finset.subset_insert i _))

/-- Cells outside `t.writtenCells m` retain their contents in `(t.run m).2`. -/
theorem nextMem_eq_of_notMem_writtenCells (t : ProbeTree S w α) (m : Mem S w) {c : Fin S}
    (hc : c ∉ t.writtenCells m) :
    (t.run m).2 c = m c := by
  induction t generalizing m with
  | pure a => rfl
  | liftBind q cont ih =>
    cases q with
    | read i =>
      exact ih (m i) m hc
    | write i v =>
      change c ∉ insert i (writtenCells (cont PUnit.unit) (Function.update m i v)) at hc
      rw [Finset.mem_insert, not_or] at hc
      change (run (cont PUnit.unit) (Function.update m i v)).2 c = m c
      rw [ih PUnit.unit (Function.update m i v) hc.2, Function.update_of_ne hc.1]

/-- **Sharp read-before-write locality for deterministic `ProbeTree`s:** if `m₂` agrees with `m₁`
on `t.readBeforeWriteCells m₁`, then running `t` from `m₂` produces the same return value, probe
count, written-cell set, read-before-write set, and post-memory values on `t.writtenCells m₁`. -/
theorem run_eq_of_eq_on_readBeforeWriteCells (t : ProbeTree S w α) {m₁ m₂ : Mem S w}
    (h : ∀ c ∈ t.readBeforeWriteCells m₁, m₂ c = m₁ c) :
    (t.run m₂).1 = (t.run m₁).1 ∧
      t.probes m₂ = t.probes m₁ ∧
      t.writtenCells m₂ = t.writtenCells m₁ ∧
      t.readBeforeWriteCells m₂ = t.readBeforeWriteCells m₁ ∧
      (∀ c ∈ t.writtenCells m₁, (t.run m₂).2 c = (t.run m₁).2 c) := by
  induction t generalizing m₁ m₂ with
  | pure a =>
    simp
  | liftBind q cont ih =>
    cases q with
    | read j =>
      change ∀ c ∈ insert j (readBeforeWriteCells (cont (m₁ j)) m₁), m₂ c = m₁ c at h
      have hj : m₂ j = m₁ j := h j (Finset.mem_insert_self j _)
      have hsub : ∀ c ∈ readBeforeWriteCells (cont (m₁ j)) m₁, m₂ c = m₁ c :=
        fun c hc => h c (Finset.mem_insert_of_mem hc)
      obtain ⟨hout, hpr, hw, hrbw, hmem⟩ := ih (m₁ j) hsub
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change (run (cont (m₂ j)) m₂).1 = (run (cont (m₁ j)) m₁).1
        rw [hj, hout]
      · change 1 + probes (cont (m₂ j)) m₂ = 1 + probes (cont (m₁ j)) m₁
        rw [hj, hpr]
      · change writtenCells (cont (m₂ j)) m₂ = writtenCells (cont (m₁ j)) m₁
        rw [hj, hw]
      · change insert j (readBeforeWriteCells (cont (m₂ j)) m₂) =
          insert j (readBeforeWriteCells (cont (m₁ j)) m₁)
        rw [hj, hrbw]
      · intro c hc
        change (run (cont (m₂ j)) m₂).2 c = (run (cont (m₁ j)) m₁).2 c
        rw [hj]
        exact hmem c hc
    | write j v =>
      change ∀ c ∈ (readBeforeWriteCells (cont PUnit.unit)
        (Function.update m₁ j v)).erase j, m₂ c = m₁ c at h
      set m₁' := Function.update m₁ j v
      set m₂' := Function.update m₂ j v
      have hsub : ∀ c ∈ readBeforeWriteCells (cont PUnit.unit) m₁', m₂' c = m₁' c := by
        intro c hc
        by_cases hcj : c = j
        · subst hcj
          simp [m₁', m₂']
        · simp only [m₁', m₂', Function.update_of_ne hcj]
          exact h c (Finset.mem_erase.mpr ⟨hcj, hc⟩)
      obtain ⟨hout, hpr, hw, hrbw, hmem⟩ := ih PUnit.unit hsub
      refine ⟨hout, ?_, ?_, ?_, ?_⟩
      · change 1 + probes (cont PUnit.unit) m₂' = 1 + probes (cont PUnit.unit) m₁'
        rw [hpr]
      · change insert j (writtenCells (cont PUnit.unit) m₂') =
          insert j (writtenCells (cont PUnit.unit) m₁')
        rw [hw]
      · change (readBeforeWriteCells (cont PUnit.unit) m₂').erase j =
          (readBeforeWriteCells (cont PUnit.unit) m₁').erase j
        rw [hrbw]
      · intro c hc
        change (run (cont PUnit.unit) m₂').2 c = (run (cont PUnit.unit) m₁').2 c
        by_cases hcw : c ∈ writtenCells (cont PUnit.unit) m₁'
        · exact hmem c hcw
        · have hcj : c = j := (Finset.mem_insert.mp hc).resolve_right hcw
          subst hcj
          have hcw₂ : c ∉ writtenCells (cont PUnit.unit) m₂' := by rwa [hw]
          rw [nextMem_eq_of_notMem_writtenCells (cont PUnit.unit) m₂' hcw₂,
            nextMem_eq_of_notMem_writtenCells (cont PUnit.unit) m₁' hcw]
          simp [m₁', m₂']

end ProbeTree

namespace IndexedScheme

variable {Op : Type*} {Result : Op → Type} {cells w : ℕ}

/-! ### Interval written cells and read-before-write cells -/

/-- Set of cells overwritten while executing `ops` starting at `(t₀, m)`. -/
@[expose] def writtenCellsInterval (D : IndexedScheme Op Result cells w) :
    ℕ → Mem cells w → List Op → Finset (Fin cells)
  | _, _, [] => ∅
  | t₀, m, o :: rest =>
      (D.step t₀ o).writtenCells m ∪
        D.writtenCellsInterval (t₀ + 1) ((D.step t₀ o).run m).2 rest

/-- Set of cells read before being overwritten while executing `ops` starting at `(t₀, m)`. -/
@[expose] def readBeforeWriteInterval (D : IndexedScheme Op Result cells w) :
    ℕ → Mem cells w → List Op → Finset (Fin cells)
  | _, _, [] => ∅
  | t₀, m, o :: rest =>
      (D.step t₀ o).readBeforeWriteCells m ∪
        (D.readBeforeWriteInterval (t₀ + 1) ((D.step t₀ o).run m).2 rest \
          (D.step t₀ o).writtenCells m)

@[simp]
theorem writtenCellsInterval_nil (D : IndexedScheme Op Result cells w) (t₀ : ℕ) (m : Mem cells w) :
    D.writtenCellsInterval t₀ m [] = ∅ :=
  rfl

@[simp]
theorem writtenCellsInterval_cons (D : IndexedScheme Op Result cells w) (t₀ : ℕ) (m : Mem cells w)
    (o : Op) (rest : List Op) :
    D.writtenCellsInterval t₀ m (o :: rest) =
      (D.step t₀ o).writtenCells m ∪
        D.writtenCellsInterval (t₀ + 1) ((D.step t₀ o).run m).2 rest :=
  rfl

@[simp]
theorem readBeforeWriteInterval_nil (D : IndexedScheme Op Result cells w) (t₀ : ℕ)
    (m : Mem cells w) :
    D.readBeforeWriteInterval t₀ m [] = ∅ :=
  rfl

@[simp]
theorem readBeforeWriteInterval_cons (D : IndexedScheme Op Result cells w) (t₀ : ℕ)
    (m : Mem cells w) (o : Op) (rest : List Op) :
    D.readBeforeWriteInterval t₀ m (o :: rest) =
      (D.step t₀ o).readBeforeWriteCells m ∪
        (D.readBeforeWriteInterval (t₀ + 1) ((D.step t₀ o).run m).2 rest \
          (D.step t₀ o).writtenCells m) :=
  rfl

theorem writtenCellsInterval_append (D : IndexedScheme Op Result cells w) (t₀ : ℕ) (m : Mem cells w)
    (ops₁ ops₂ : List Op) :
    D.writtenCellsInterval t₀ m (ops₁ ++ ops₂) =
      D.writtenCellsInterval t₀ m ops₁ ∪
        D.writtenCellsInterval (t₀ + ops₁.length) (D.runInterval t₀ m ops₁).2 ops₂ := by
  induction ops₁ generalizing t₀ m with
  | nil => simp
  | cons o rest ih =>
    simp only [List.cons_append, writtenCellsInterval_cons, runInterval_cons, List.length_cons, ih]
    have hidx : t₀ + 1 + rest.length = t₀ + (rest.length + 1) := by omega
    rw [hidx, Finset.union_assoc]

theorem readBeforeWriteInterval_append (D : IndexedScheme Op Result cells w) (t₀ : ℕ)
    (m : Mem cells w) (ops₁ ops₂ : List Op) :
    D.readBeforeWriteInterval t₀ m (ops₁ ++ ops₂) =
      D.readBeforeWriteInterval t₀ m ops₁ ∪
        (D.readBeforeWriteInterval (t₀ + ops₁.length) (D.runInterval t₀ m ops₁).2 ops₂ \
          D.writtenCellsInterval t₀ m ops₁) := by
  induction ops₁ generalizing t₀ m with
  | nil => simp
  | cons o rest ih =>
    simp only [List.cons_append, readBeforeWriteInterval_cons, writtenCellsInterval_cons,
      runInterval_cons, List.length_cons, ih]
    have hidx : t₀ + 1 + rest.length = t₀ + (rest.length + 1) := by omega
    rw [hidx]
    ext c
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto

/-- Every cell read before overwrite during `ops` accounts for at least one probe. -/
theorem card_readBeforeWriteInterval_le_probesInterval (D : IndexedScheme Op Result cells w)
    (t₀ : ℕ) (m : Mem cells w) (ops : List Op) :
    #(D.readBeforeWriteInterval t₀ m ops) ≤ D.probesInterval t₀ m ops := by
  induction ops generalizing t₀ m with
  | nil => simp
  | cons o rest ih =>
    simp only [readBeforeWriteInterval_cons, probesInterval_cons]
    have h1 := Finset.card_union_le ((D.step t₀ o).readBeforeWriteCells m)
      (D.readBeforeWriteInterval (t₀ + 1) ((D.step t₀ o).run m).2 rest \
        (D.step t₀ o).writtenCells m)
    have h2 : #(D.readBeforeWriteInterval (t₀ + 1) ((D.step t₀ o).run m).2 rest \
        (D.step t₀ o).writtenCells m) ≤
        #(D.readBeforeWriteInterval (t₀ + 1) ((D.step t₀ o).run m).2 rest) :=
      Finset.card_le_card Finset.sdiff_subset
    have h3 := (D.step t₀ o).card_readBeforeWriteCells_le_probes m
    have h4 := ih (t₀ + 1) ((D.step t₀ o).run m).2
    omega

/-- Cells outside `D.writtenCellsInterval t₀ m ops` retain their initial contents after `ops`. -/
theorem nextMem_runInterval_eq_of_notMem_writtenCellsInterval (D : IndexedScheme Op Result cells w)
    (t₀ : ℕ) (m : Mem cells w) (ops : List Op) {c : Fin cells}
    (hc : c ∉ D.writtenCellsInterval t₀ m ops) :
    (D.runInterval t₀ m ops).2 c = m c :=
  D.nextMem_runInterval_eq_of_notMem_cells (fun _ _ _ _ => rfl)
    (fun t m o _ hc => (D.step t o).nextMem_eq_of_notMem_writtenCells m hc) t₀ m ops hc

/-- **Multi-step read-before-write locality and replay:** if `m₂` agrees with `m₁` on
`D.readBeforeWriteInterval t₀ m₁ ops`, then running `ops` from `(t₀, m₂)` yields the same
transcript, probe count, written-cell set, read-before-write set, and post-memory values on
`D.writtenCellsInterval t₀ m₁ ops`. -/
theorem runInterval_eq_of_eq_on_readBeforeWriteInterval (D : IndexedScheme Op Result cells w)
    (t₀ : ℕ) {m₁ m₂ : Mem cells w} (ops : List Op)
    (h : ∀ c ∈ D.readBeforeWriteInterval t₀ m₁ ops, m₂ c = m₁ c) :
    (D.runInterval t₀ m₂ ops).1 = (D.runInterval t₀ m₁ ops).1 ∧
      D.probesInterval t₀ m₂ ops = D.probesInterval t₀ m₁ ops ∧
      D.writtenCellsInterval t₀ m₂ ops = D.writtenCellsInterval t₀ m₁ ops ∧
      D.readBeforeWriteInterval t₀ m₂ ops = D.readBeforeWriteInterval t₀ m₁ ops ∧
      (∀ c ∈ D.writtenCellsInterval t₀ m₁ ops,
        (D.runInterval t₀ m₂ ops).2 c = (D.runInterval t₀ m₁ ops).2 c) :=
  D.runInterval_eq_of_eq_on_cells (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun t m o _ hc => (D.step t o).nextMem_eq_of_notMem_writtenCells m hc)
    (fun t _ _ o hs => (D.step t o).run_eq_of_eq_on_readBeforeWriteCells hs) t₀ ops h

/-! ### Information transfer and overlay simulation -/

/-- **Information transfer** between consecutive operation intervals `ops₁` and `ops₂` starting at
`(t₀, m₀)`: cells overwritten during `ops₁` and read before being overwritten during `ops₂`. -/
@[expose] def infoTransfer (D : IndexedScheme Op Result cells w) (t₀ : ℕ) (m₀ : Mem cells w)
    (ops₁ ops₂ : List Op) : Finset (Fin cells) :=
  D.writtenCellsInterval t₀ m₀ ops₁ ∩
    D.readBeforeWriteInterval (t₀ + ops₁.length) (D.runInterval t₀ m₀ ops₁).2 ops₂

/-- **Single-split telescoping potential inequality:** every cell in `infoTransfer` is read before
overwrite in `ops₂` yet absorbed (no longer read before overwrite from `m₀`) in `ops₁ ++ ops₂`. -/
theorem card_infoTransfer_add_readBeforeWriteInterval_le (D : IndexedScheme Op Result cells w)
    (t₀ : ℕ) (m₀ : Mem cells w) (ops₁ ops₂ : List Op) :
    #(D.infoTransfer t₀ m₀ ops₁ ops₂) + #(D.readBeforeWriteInterval t₀ m₀ (ops₁ ++ ops₂)) ≤
      #(D.readBeforeWriteInterval t₀ m₀ ops₁) +
        #(D.readBeforeWriteInterval (t₀ + ops₁.length) (D.runInterval t₀ m₀ ops₁).2 ops₂) := by
  rw [readBeforeWriteInterval_append, infoTransfer]
  finset_card

/-- Memory obtained by patching `m₀` with the post-`ops₁` contents only on `infoTransfer`. -/
@[expose] def transferOverlay (D : IndexedScheme Op Result cells w) (t₀ : ℕ) (m₀ : Mem cells w)
    (ops₁ ops₂ : List Op) : Mem cells w :=
  fun c => if c ∈ D.infoTransfer t₀ m₀ ops₁ ops₂ then (D.runInterval t₀ m₀ ops₁).2 c else m₀ c

/-- `transferOverlay` agrees with the post-`ops₁` memory on every cell read before overwrite during
`ops₂`. -/
theorem transferOverlay_eq_of_mem_readBeforeWriteInterval (D : IndexedScheme Op Result cells w)
    (t₀ : ℕ) (m₀ : Mem cells w) (ops₁ ops₂ : List Op) {c : Fin cells}
    (hc : c ∈ D.readBeforeWriteInterval (t₀ + ops₁.length) (D.runInterval t₀ m₀ ops₁).2 ops₂) :
    D.transferOverlay t₀ m₀ ops₁ ops₂ c = (D.runInterval t₀ m₀ ops₁).2 c := by
  by_cases hw : c ∈ D.writtenCellsInterval t₀ m₀ ops₁
  · have hmem : c ∈ D.infoTransfer t₀ m₀ ops₁ ops₂ := Finset.mem_inter.mpr ⟨hw, hc⟩
    simp [transferOverlay, hmem]
  · have hnot : c ∉ D.infoTransfer t₀ m₀ ops₁ ops₂ := fun h => hw (Finset.mem_inter.mp h).1
    simp only [transferOverlay, hnot, ↓reduceIte]
    exact (D.nextMem_runInterval_eq_of_notMem_writtenCellsInterval t₀ m₀ ops₁ hw).symm

/-- **Overlay simulation:** running `ops₂` from `transferOverlay` produces the exact same
transcript as running `ops₂` from the true post-`ops₁` memory. -/
theorem runInterval_transferOverlay_eq (D : IndexedScheme Op Result cells w) (t₀ : ℕ)
    (m₀ : Mem cells w) (ops₁ ops₂ : List Op) :
    (D.runInterval (t₀ + ops₁.length) (D.transferOverlay t₀ m₀ ops₁ ops₂) ops₂).1 =
      (D.runInterval (t₀ + ops₁.length) (D.runInterval t₀ m₀ ops₁).2 ops₂).1 :=
  (D.runInterval_eq_of_eq_on_readBeforeWriteInterval (t₀ + ops₁.length) ops₂ fun _ hc =>
    D.transferOverlay_eq_of_mem_readBeforeWriteInterval t₀ m₀ ops₁ ops₂ hc).1

/-- `transferOverlay` differs from `m₀` on at most `#(infoTransfer)` cells. -/
theorem hammingDist_transferOverlay_le (D : IndexedScheme Op Result cells w) (t₀ : ℕ)
    (m₀ : Mem cells w) (ops₁ ops₂ : List Op) :
    hammingDist m₀ (D.transferOverlay t₀ m₀ ops₁ ops₂) ≤
      #(D.infoTransfer t₀ m₀ ops₁ ops₂) := by
  refine Finset.card_le_card fun c hc => ?_
  by_contra hnot
  exact (Finset.mem_filter.mp hc).2 (by simp [transferOverlay, hnot])

/-- **Encoding / counting lower bound for information transfer:** if varying `ops₁` over a finite
type `X` (all of fixed length `len₁`) yields injective `ops₂`-transcripts from fixed `(t₀, m₀)`,
then at most `(cells * (2 ^ w - 1) + 1) ^ r` inputs `x : X` have `#(infoTransfer) ≤ r`. -/
theorem card_filter_infoTransfer_le_le_pow {X : Type*} [Fintype X]
    (D : IndexedScheme Op Result cells w) (t₀ : ℕ) (m₀ : Mem cells w)
    (ops₁ : X → List Op) (ops₂ : List Op) (len₁ : ℕ) (hlen : ∀ x, (ops₁ x).length = len₁)
    (hinj : Function.Injective fun x =>
      (D.runInterval (t₀ + len₁) (D.runInterval t₀ m₀ (ops₁ x)).2 ops₂).1)
    (r : ℕ) :
    #{x : X | #(D.infoTransfer t₀ m₀ (ops₁ x) ops₂) ≤ r} ≤
      (cells * (2 ^ w - 1) + 1) ^ r := by
  let f : X → Mem cells w := fun x => D.transferOverlay t₀ m₀ (ops₁ x) ops₂
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply hinj
    dsimp only
    have hx := D.runInterval_transferOverlay_eq t₀ m₀ (ops₁ x) ops₂
    have hy := D.runInterval_transferOverlay_eq t₀ m₀ (ops₁ y) ops₂
    rw [hlen x] at hx
    rw [hlen y] at hy
    rw [← hx, ← hy]
    exact congrArg (fun m => (D.runInterval (t₀ + len₁) m ops₂).1) hxy
  have hmaps : ∀ x ∈ Finset.univ.filter (fun x : X => #(D.infoTransfer t₀ m₀ (ops₁ x) ops₂) ≤ r),
      f x ∈ Finset.univ.filter (fun m' : Mem cells w => hammingDist m₀ m' ≤ r) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, (D.hammingDist_transferOverlay_le t₀ m₀ (ops₁ x) ops₂).trans hx.2⟩
  calc #{x : X | #(D.infoTransfer t₀ m₀ (ops₁ x) ops₂) ≤ r}
      ≤ #{m' : Mem cells w | hammingDist m₀ m' ≤ r} :=
        Finset.card_le_card_of_injOn f hmaps (fun _ _ _ _ h => hf_inj h)
    _ ≤ (cells * (2 ^ w - 1) + 1) ^ r := card_filter_hammingDist_le_le_pow m₀ r

/-- **Average information transfer lower bound:** under the injectivity hypothesis of
`card_filter_infoTransfer_le_le_pow`, if `2 * (cells * (2 ^ w - 1) + 1) ^ r ≤ Fintype.card X`,
then at least half of all inputs in `X` incur at least `r + 1` transferred cells, so
`Fintype.card X * (r + 1) ≤ 2 * ∑ x : X, #(D.infoTransfer t₀ m₀ (ops₁ x) ops₂)`. -/
theorem card_mul_le_sum_card_infoTransfer {X : Type*} [Fintype X]
    (D : IndexedScheme Op Result cells w) (t₀ : ℕ) (m₀ : Mem cells w)
    (ops₁ : X → List Op) (ops₂ : List Op) (len₁ : ℕ) (hlen : ∀ x, (ops₁ x).length = len₁)
    (hinj : Function.Injective fun x =>
      (D.runInterval (t₀ + len₁) (D.runInterval t₀ m₀ (ops₁ x)).2 ops₂).1)
    {r : ℕ} (hcard : 2 * (cells * (2 ^ w - 1) + 1) ^ r ≤ Fintype.card X) :
    Fintype.card X * (r + 1) ≤
      2 * ∑ x : X, #(D.infoTransfer t₀ m₀ (ops₁ x) ops₂) := by
  have hlow := D.card_filter_infoTransfer_le_le_pow t₀ m₀ ops₁ ops₂ len₁ hlen hinj r
  let S := Finset.univ.filter fun x : X => r < #(D.infoTransfer t₀ m₀ (ops₁ x) ops₂)
  have hpart : #{x : X | #(D.infoTransfer t₀ m₀ (ops₁ x) ops₂) ≤ r} + #S = Fintype.card X := by
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X))
      (fun x => #(D.infoTransfer t₀ m₀ (ops₁ x) ops₂) ≤ r)
    simpa only [S, not_le, Finset.card_univ] using hcomp
  have hS : Fintype.card X ≤ 2 * #S := by omega
  have hsum : #S * (r + 1) ≤ ∑ x : X, #(D.infoTransfer t₀ m₀ (ops₁ x) ops₂) := by
    calc #S * (r + 1)
        = ∑ _x ∈ S, (r + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ S, #(D.infoTransfer t₀ m₀ (ops₁ x) ops₂) :=
          Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x : X, #(D.infoTransfer t₀ m₀ (ops₁ x) ops₂) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hmul := Nat.mul_le_mul_right (r + 1) hS
  calc Fintype.card X * (r + 1)
      ≤ (2 * #S) * (r + 1) := hmul
    _ = 2 * (#S * (r + 1)) := Nat.mul_assoc 2 #S (r + 1)
    _ ≤ 2 * ∑ x : X, #(D.infoTransfer t₀ m₀ (ops₁ x) ops₂) := Nat.mul_le_mul_left 2 hsum

/-! ### Binary information transfer tree over `2 ^ k` segments -/

/-- Concatenation of `len` consecutive segments starting at index `a`:
`seg a ++ seg (a + 1) ++ … ++ seg (a + len - 1)`. -/
@[expose] def segBlock (seg : ℕ → List Op) (a len : ℕ) : List Op :=
  (List.range len).flatMap fun i => seg (a + i)

@[simp]
theorem segBlock_zero (seg : ℕ → List Op) (a : ℕ) :
    segBlock seg a 0 = [] :=
  rfl

@[simp]
theorem segBlock_one (seg : ℕ → List Op) (a : ℕ) :
    segBlock seg a 1 = seg a := by
  simp [segBlock]

theorem segBlock_zero_eq_flatMap (seg : ℕ → List Op) (n : ℕ) :
    segBlock seg 0 n = (List.range n).flatMap seg := by
  simp [segBlock]

theorem segBlock_append (seg : ℕ → List Op) (a len₁ len₂ : ℕ) :
    segBlock seg a (len₁ + len₂) = segBlock seg a len₁ ++ segBlock seg (a + len₁) len₂ := by
  unfold segBlock
  rw [List.range_add, List.flatMap_append, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro i _
  simp only [Nat.add_assoc]

theorem segStart_add_length_segBlock (seg : ℕ → List Op) (t₀ a len : ℕ) :
    segStart seg t₀ a + (segBlock seg a len).length = segStart seg t₀ (a + len) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [segBlock_append, List.length_append, segBlock_one, ← Nat.add_assoc, ih,
      ← Nat.add_assoc, segStart_succ]

theorem runInterval_segBlock_snd (D : IndexedScheme Op Result cells w) (seg : ℕ → List Op)
    (t₀ : ℕ) (m₀ : Mem cells w) (a len : ℕ) :
    (D.runInterval (segStart seg t₀ a) (D.segMem seg t₀ m₀ a) (segBlock seg a len)).2 =
      D.segMem seg t₀ m₀ (a + len) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [segBlock_append, segBlock_one, runInterval_append, ih, segStart_add_length_segBlock,
      ← Nat.add_assoc, segMem_succ]

theorem segBlock_congr {seg seg' : ℕ → List Op} {a len : ℕ}
    (h : ∀ i < len, seg (a + i) = seg' (a + i)) :
    segBlock seg a len = segBlock seg' a len := by
  unfold segBlock
  apply List.flatMap_congr
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem length_segBlock_of_const {seg : ℕ → List Op} {a len c : ℕ}
    (h : ∀ i < len, (seg (a + i)).length = c) :
    (segBlock seg a len).length = len * c := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [segBlock_append, segBlock_one, List.length_append,
      ih (fun i hi => h i (by omega)), h len (by omega), Nat.succ_mul]

/-- Extracting the transcript slice of segments `[a, a + len)` from the full run over `[0, n)`. -/
theorem runInterval_segBlock_slice (D : IndexedScheme Op Result cells w) (seg : ℕ → List Op)
    (t₀ : ℕ) (m₀ : Mem cells w) {a len n : ℕ} (hle : a + len ≤ n) :
    ((D.runInterval t₀ m₀ (segBlock seg 0 n)).1.drop (segBlock seg 0 a).length).take
        (segBlock seg a len).length =
      (D.runInterval (segStart seg t₀ a) (D.segMem seg t₀ m₀ a) (segBlock seg a len)).1 := by
  have hn : n = a + len + (n - (a + len)) := by omega
  rw [hn, segBlock_append, segBlock_append]
  simp only [Nat.zero_add]
  rw [runInterval_append, runInterval_append]
  have hlenA : (D.runInterval t₀ m₀ (segBlock seg 0 a)).1.length = (segBlock seg 0 a).length :=
    D.length_runInterval_fst _ _ _
  have hstartA : t₀ + (segBlock seg 0 a).length = segStart seg t₀ a := by
    simpa [segStart_zero] using segStart_add_length_segBlock seg t₀ 0 a
  have hmemA : (D.runInterval t₀ m₀ (segBlock seg 0 a)).2 = D.segMem seg t₀ m₀ a := by
    simpa [segStart_zero, segMem_zero] using D.runInterval_segBlock_snd seg t₀ m₀ 0 a
  rw [List.append_assoc, hstartA, hmemA]
  have hlenB : (D.runInterval (segStart seg t₀ a) (D.segMem seg t₀ m₀ a)
      (segBlock seg a len)).1.length = (segBlock seg a len).length :=
    D.length_runInterval_fst _ _ _
  rw [← hlenA, List.drop_left, ← hlenB, List.take_left]

/-- Information transfer across internal node `(d, j)` of the complete binary tree of height `k`
over segments `seg 0, …, seg (2 ^ k - 1)`, with half-width `m = 2 ^ (k - d - 1)` and left child
starting at segment `2 * j * m`. -/
@[expose] def nodeInfoTransfer (D : IndexedScheme Op Result cells w) (seg : ℕ → List Op)
    (t₀ : ℕ) (m₀ : Mem cells w) (k d j : ℕ) : Finset (Fin cells) :=
  let m := 2 ^ (k - d - 1)
  let a := 2 * j * m
  D.infoTransfer (segStart seg t₀ a) (D.segMem seg t₀ m₀ a)
    (segBlock seg a m) (segBlock seg (a + m) m)

/-- Number of transferred cells between consecutive `m`-segment blocks starting at `a`. -/
private def blockTransferCard (D : IndexedScheme Op Result cells w) (seg : ℕ → List Op)
    (t₀ : ℕ) (m₀ : Mem cells w) (a m : ℕ) : ℕ :=
  #(D.infoTransfer (segStart seg t₀ a) (D.segMem seg t₀ m₀ a)
    (segBlock seg a m) (segBlock seg (a + m) m))

/-- Generic recursive sum over all internal nodes of a height-`h` binary tree starting at `a`. -/
private def binTreeSum (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | a, h + 1 => f a (2 ^ h) + binTreeSum f a h + binTreeSum f (a + 2 ^ h) h

/-- Express `binTreeSum f a h` as a double sum over depths `d < h` and node indices `j < 2 ^ d`. -/
private theorem binTreeSum_eq_double_sum (f : ℕ → ℕ → ℕ) (h : ℕ) :
    ∀ a : ℕ,
      binTreeSum f a h =
        ∑ d ∈ Finset.range h, ∑ j ∈ Finset.range (2 ^ d),
          f (a + 2 * j * 2 ^ (h - d - 1)) (2 ^ (h - d - 1)) := by
  induction h with
  | zero =>
    intro a
    simp [binTreeSum]
  | succ h ih =>
    intro a
    have hstep :
        ∑ d ∈ Finset.range (h + 1), ∑ j ∈ Finset.range (2 ^ d),
            f (a + 2 * j * 2 ^ (h + 1 - d - 1)) (2 ^ (h + 1 - d - 1)) =
          f a (2 ^ h) +
            ∑ d ∈ Finset.range h, ∑ j ∈ Finset.range (2 ^ (d + 1)),
              f (a + 2 * j * 2 ^ (h - d - 1)) (2 ^ (h - d - 1)) := by
      rw [Finset.sum_range_succ', Nat.add_comm]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hd_lt : d < h := Finset.mem_range.mp hd
        have hsub : h + 1 - (d + 1) - 1 = h - d - 1 := by omega
        simp only [hsub]
    rw [hstep]
    simp only [binTreeSum, ih a, ih (a + 2 ^ h)]
    rw [Nat.add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_lt : d < h := Finset.mem_range.mp hd
    have h2pow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
      rw [Nat.pow_succ, Nat.mul_two]
    rw [h2pow, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpow_add : 2 * 2 ^ d * 2 ^ (h - d - 1) = 2 ^ h := by
      have hexp : 1 + d + (h - d - 1) = h := by omega
      calc 2 * 2 ^ d * 2 ^ (h - d - 1)
          = 2 ^ 1 * 2 ^ d * 2 ^ (h - d - 1) := by rw [pow_one]
        _ = 2 ^ (1 + d) * 2 ^ (h - d - 1) := by rw [← pow_add]
        _ = 2 ^ (1 + d + (h - d - 1)) := by rw [← pow_add]
        _ = 2 ^ h := by rw [hexp]
    have hoff : a + 2 ^ h + 2 * j * 2 ^ (h - d - 1) =
        a + 2 * (2 ^ d + j) * 2 ^ (h - d - 1) := by
      calc a + 2 ^ h + 2 * j * 2 ^ (h - d - 1)
          = a + (2 * 2 ^ d * 2 ^ (h - d - 1) + 2 * j * 2 ^ (h - d - 1)) := by
              rw [hpow_add, Nat.add_assoc]
        _ = a + (2 * 2 ^ d + 2 * j) * 2 ^ (h - d - 1) := by rw [← Nat.add_mul]
        _ = a + 2 * (2 ^ d + j) * 2 ^ (h - d - 1) := by rw [← Nat.mul_add]
    rw [hoff]

/-- Telescoping potential bound across a binary subtree of height `h` starting at segment `a`. -/
private theorem binTreeSum_blockTransferCard_add_readBeforeWrite_le
    (D : IndexedScheme Op Result cells w) (seg : ℕ → List Op) (t₀ : ℕ) (m₀ : Mem cells w)
    (h : ℕ) :
    ∀ a : ℕ,
      binTreeSum (D.blockTransferCard seg t₀ m₀) a h +
        #(D.readBeforeWriteInterval (segStart seg t₀ a) (D.segMem seg t₀ m₀ a)
          (segBlock seg a (2 ^ h))) ≤
        D.probesInterval (segStart seg t₀ a) (D.segMem seg t₀ m₀ a)
          (segBlock seg a (2 ^ h)) := by
  induction h with
  | zero =>
    intro a
    simp only [binTreeSum, zero_add, pow_zero]
    exact D.card_readBeforeWriteInterval_le_probesInterval _ _ _
  | succ h ih =>
    intro a
    have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by
      rw [Nat.pow_succ, Nat.mul_two]
    rw [h2, segBlock_append]
    have hsplit := D.card_infoTransfer_add_readBeforeWriteInterval_le
      (segStart seg t₀ a) (D.segMem seg t₀ m₀ a)
      (segBlock seg a (2 ^ h)) (segBlock seg (a + 2 ^ h) (2 ^ h))
    rw [segStart_add_length_segBlock, D.runInterval_segBlock_snd] at hsplit
    have hprobes := D.probesInterval_append
      (segStart seg t₀ a) (D.segMem seg t₀ m₀ a)
      (segBlock seg a (2 ^ h)) (segBlock seg (a + 2 ^ h) (2 ^ h))
    rw [segStart_add_length_segBlock, D.runInterval_segBlock_snd] at hprobes
    have ihL := ih a
    have ihR := ih (a + 2 ^ h)
    simp only [binTreeSum, blockTransferCard]
    omega

/-- **Binary Information Transfer Tree Theorem** [PatrascuDemaine2006]: summing `#nodeInfoTransfer`
over all internal nodes `(d, j)` (`d < k`, `j < 2 ^ d`) of the height-`k` binary tree over `2 ^ k`
segments is bounded above by the total probe count across those segments. -/
theorem sum_nodeInfoTransfer_le_probesInterval (D : IndexedScheme Op Result cells w)
    (seg : ℕ → List Op) (t₀ : ℕ) (m₀ : Mem cells w) (k : ℕ) :
    ∑ d ∈ Finset.range k, ∑ j ∈ Finset.range (2 ^ d),
      #(D.nodeInfoTransfer seg t₀ m₀ k d j) ≤
      D.probesInterval t₀ m₀ ((List.range (2 ^ k)).flatMap seg) := by
  have h1 := D.binTreeSum_blockTransferCard_add_readBeforeWrite_le seg t₀ m₀ k 0
  have h2 := binTreeSum_eq_double_sum (D.blockTransferCard seg t₀ m₀) k 0
  simp only [segStart_zero, segMem_zero, segBlock_zero_eq_flatMap, Nat.zero_add] at h1 h2
  have h3 : binTreeSum (D.blockTransferCard seg t₀ m₀) 0 k =
      ∑ d ∈ Finset.range k, ∑ j ∈ Finset.range (2 ^ d),
        #(D.nodeInfoTransfer seg t₀ m₀ k d j) := by
    simpa only [blockTransferCard, nodeInfoTransfer] using h2
  omega

/-- **Sequence-level Binary Information Transfer Tree Theorem:** specialized to step `0` and
initial memory `D.init`. -/
theorem sum_nodeInfoTransfer_le_seqProbes (D : IndexedScheme Op Result cells w)
    (seg : ℕ → List Op) (k : ℕ) :
    ∑ d ∈ Finset.range k, ∑ j ∈ Finset.range (2 ^ d),
      #(D.nodeInfoTransfer seg 0 D.init k d j) ≤
      D.seqProbes ((List.range (2 ^ k)).flatMap seg) :=
  D.sum_nodeInfoTransfer_le_probesInterval seg 0 D.init k

end IndexedScheme

end Cslib.CellProbe
