/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.CellProbe.Basic

/-!
# Multi-Step Execution, Interval Locality, and Padding for Deterministic Cell-Probe Schemes

This module develops multi-operation execution, probe accounting, interval frame/locality/replay,
and cell padding for deterministic step-indexed cell-probe schemes (`Cslib.CellProbe.IndexedScheme`)
and time-invariant deterministic schemes (`Cslib.CellProbe.Scheme`), remaining free of `PMF`.

## Main definitions

* `Cslib.CellProbe.IndexedScheme.runInterval`, `Cslib.CellProbe.IndexedScheme.probesInterval`,
  `Cslib.CellProbe.IndexedScheme.probedCellsInterval`, `Cslib.CellProbe.IndexedScheme.runSeq`,
  `Cslib.CellProbe.IndexedScheme.seqProbes`, `Cslib.CellProbe.IndexedScheme.probedCellsSeq`,
  `Cslib.CellProbe.IndexedScheme.padCells`: multi-step interval and full-sequence execution, probe
  accounting, and cell padding on `IndexedScheme`.
* `Cslib.CellProbe.Scheme.runFrom`, `Cslib.CellProbe.Scheme.probesFrom`,
  `Cslib.CellProbe.Scheme.probedCellsFrom`, `Cslib.CellProbe.Scheme.runSeq`,
  `Cslib.CellProbe.Scheme.seqProbes`, `Cslib.CellProbe.Scheme.probedCellsSeq`,
  `Cslib.CellProbe.Scheme.padCells`: execution, probe accounting, and cell padding on `Scheme`.

## Main results

* `Cslib.CellProbe.IndexedScheme.runInterval_append`,
  `Cslib.CellProbe.IndexedScheme.probesInterval_append`,
  `Cslib.CellProbe.IndexedScheme.probedCellsInterval_append`: append laws for interval runs, probe
  counts, and probed-cell sets.
* `Cslib.CellProbe.IndexedScheme.nextMem_runInterval_eq_of_notMem_probedCellsInterval`,
  `Cslib.CellProbe.IndexedScheme.runInterval_eq_of_eq_on_probedCellsInterval`: multi-operation
  interval lifts of the frame and locality/replay theorems.
* `Cslib.CellProbe.IndexedScheme.runInterval_eq_of_eq_on_cells`: generic read/write cell-set
  multi-step interval locality and replay.

## References

* [P. B. Miltersen, *Cell Probe Complexity — a Survey*][Miltersen1999]
-/

public section

namespace Cslib.CellProbe

universe u

namespace IndexedScheme

variable {Op : Type u} {Result : Op → Type} {cells cells' w : ℕ}

/-- Execute an operation slice `ops : List Op` starting at step index `t₀` and memory `m`,
returning `(transcript, postMem)`. -/
@[expose] def runInterval (D : IndexedScheme Op Result cells w) :
    ℕ → Mem cells w → List Op → List (Sigma Result) × Mem cells w
  | _, m, [] => ([], m)
  | t₀, m, o :: ops =>
      let res := (D.step t₀ o).run m
      let tail := D.runInterval (t₀ + 1) res.2 ops
      (⟨o, res.1⟩ :: tail.1, tail.2)

/-- Total number of cell probes incurred while executing `ops` from step index `t₀` and `m`. -/
@[expose] def probesInterval (D : IndexedScheme Op Result cells w) :
    ℕ → Mem cells w → List Op → ℕ
  | _, _, [] => 0
  | t₀, m, o :: ops =>
      (D.step t₀ o).probes m + D.probesInterval (t₀ + 1) ((D.step t₀ o).run m).2 ops

/-- Set of distinct cell indices probed during `ops` starting at step index `t₀` and memory `m`. -/
@[expose] def probedCellsInterval (D : IndexedScheme Op Result cells w) :
    ℕ → Mem cells w → List Op → Finset (Fin cells)
  | _, _, [] => ∅
  | t₀, m, o :: ops =>
      (D.step t₀ o).probedCells m ∪
        D.probedCellsInterval (t₀ + 1) ((D.step t₀ o).run m).2 ops

/-- Execute `ops` from step `0` and initial memory `D.init`, returning `(transcript, postMem)`. -/
@[expose] def runSeq (D : IndexedScheme Op Result cells w) (ops : List Op) :
    List (Sigma Result) × Mem cells w :=
  D.runInterval 0 D.init ops

/-- Total number of cell probes executed across `ops` starting from `D.init`. -/
@[expose] def seqProbes (D : IndexedScheme Op Result cells w) (ops : List Op) : ℕ :=
  D.probesInterval 0 D.init ops

/-- Set of distinct cells probed across `ops` starting from `D.init`. -/
@[expose] def probedCellsSeq (D : IndexedScheme Op Result cells w) (ops : List Op) :
    Finset (Fin cells) :=
  D.probedCellsInterval 0 D.init ops

@[simp, scoped grind =]
theorem runInterval_nil (D : IndexedScheme Op Result cells w) (t₀ : ℕ) (m : Mem cells w) :
    D.runInterval t₀ m [] = ([], m) :=
  rfl

@[simp, scoped grind =]
theorem runInterval_cons (D : IndexedScheme Op Result cells w) (t₀ : ℕ) (m : Mem cells w)
    (o : Op) (ops : List Op) :
    D.runInterval t₀ m (o :: ops) =
      (⟨o, ((D.step t₀ o).run m).1⟩ ::
        (D.runInterval (t₀ + 1) ((D.step t₀ o).run m).2 ops).1,
       (D.runInterval (t₀ + 1) ((D.step t₀ o).run m).2 ops).2) :=
  rfl

@[simp, scoped grind =]
theorem length_runInterval_fst (D : IndexedScheme Op Result cells w) (t₀ : ℕ) (m : Mem cells w)
    (ops : List Op) :
    (D.runInterval t₀ m ops).1.length = ops.length := by
  induction ops generalizing t₀ m with
  | nil => rfl
  | cons _ _ ih => simp [runInterval_cons, ih]

@[simp, scoped grind =]
theorem probesInterval_nil (D : IndexedScheme Op Result cells w) (t₀ : ℕ) (m : Mem cells w) :
    D.probesInterval t₀ m [] = 0 :=
  rfl

@[simp, scoped grind =]
theorem probesInterval_cons (D : IndexedScheme Op Result cells w) (t₀ : ℕ) (m : Mem cells w)
    (o : Op) (ops : List Op) :
    D.probesInterval t₀ m (o :: ops) =
      (D.step t₀ o).probes m + D.probesInterval (t₀ + 1) ((D.step t₀ o).run m).2 ops :=
  rfl

@[simp, scoped grind =]
theorem probedCellsInterval_nil (D : IndexedScheme Op Result cells w) (t₀ : ℕ) (m : Mem cells w) :
    D.probedCellsInterval t₀ m [] = ∅ :=
  rfl

@[simp, scoped grind =]
theorem probedCellsInterval_cons (D : IndexedScheme Op Result cells w) (t₀ : ℕ) (m : Mem cells w)
    (o : Op) (ops : List Op) :
    D.probedCellsInterval t₀ m (o :: ops) =
      (D.step t₀ o).probedCells m ∪
        D.probedCellsInterval (t₀ + 1) ((D.step t₀ o).run m).2 ops :=
  rfl

@[scoped grind =]
theorem runInterval_append (D : IndexedScheme Op Result cells w) (t₀ : ℕ) (m : Mem cells w)
    (ops₁ ops₂ : List Op) :
    D.runInterval t₀ m (ops₁ ++ ops₂) =
      ((D.runInterval t₀ m ops₁).1 ++
        (D.runInterval (t₀ + ops₁.length) (D.runInterval t₀ m ops₁).2 ops₂).1,
       (D.runInterval (t₀ + ops₁.length) (D.runInterval t₀ m ops₁).2 ops₂).2) := by
  induction ops₁ generalizing t₀ m with
  | nil => simp
  | cons o rest ih =>
    simp only [List.cons_append, runInterval_cons, List.length_cons, ih]
    have hidx : t₀ + 1 + rest.length = t₀ + (rest.length + 1) := by omega
    rw [hidx]

@[scoped grind =]
theorem probesInterval_append (D : IndexedScheme Op Result cells w) (t₀ : ℕ) (m : Mem cells w)
    (ops₁ ops₂ : List Op) :
    D.probesInterval t₀ m (ops₁ ++ ops₂) =
      D.probesInterval t₀ m ops₁ +
        D.probesInterval (t₀ + ops₁.length) (D.runInterval t₀ m ops₁).2 ops₂ := by
  induction ops₁ generalizing t₀ m with
  | nil => simp
  | cons o rest ih =>
    simp only [List.cons_append, probesInterval_cons, runInterval_cons, List.length_cons, ih]
    have hidx : t₀ + 1 + rest.length = t₀ + (rest.length + 1) := by omega
    rw [hidx, Nat.add_assoc]

@[scoped grind =]
theorem probedCellsInterval_append (D : IndexedScheme Op Result cells w) (t₀ : ℕ) (m : Mem cells w)
    (ops₁ ops₂ : List Op) :
    D.probedCellsInterval t₀ m (ops₁ ++ ops₂) =
      D.probedCellsInterval t₀ m ops₁ ∪
        D.probedCellsInterval (t₀ + ops₁.length) (D.runInterval t₀ m ops₁).2 ops₂ := by
  induction ops₁ generalizing t₀ m with
  | nil => simp
  | cons o rest ih =>
    simp only [List.cons_append, probedCellsInterval_cons, runInterval_cons, List.length_cons, ih]
    have hidx : t₀ + 1 + rest.length = t₀ + (rest.length + 1) := by omega
    rw [hidx, Finset.union_assoc]

/-- The number of distinct cells probed across an interval is at most the interval probe count. -/
theorem card_probedCellsInterval_le_probesInterval (D : IndexedScheme Op Result cells w)
    (t₀ : ℕ) (m : Mem cells w) (ops : List Op) :
    (D.probedCellsInterval t₀ m ops).card ≤ D.probesInterval t₀ m ops := by
  induction ops generalizing t₀ m with
  | nil => simp
  | cons o rest ih =>
    simp only [probedCellsInterval_cons, probesInterval_cons]
    calc
      ((D.step t₀ o).probedCells m ∪
          D.probedCellsInterval (t₀ + 1) ((D.step t₀ o).run m).2 rest).card
        ≤ ((D.step t₀ o).probedCells m).card +
            (D.probedCellsInterval (t₀ + 1) ((D.step t₀ o).run m).2 rest).card :=
          Finset.card_union_le _ _
      _ ≤ (D.step t₀ o).probes m +
            D.probesInterval (t₀ + 1) ((D.step t₀ o).run m).2 rest :=
          Nat.add_le_add ((D.step t₀ o).card_probedCells_le_probes m) (ih _ _)

scoped grind_pattern card_probedCellsInterval_le_probesInterval =>
  (D.probedCellsInterval t₀ m ops).card

/-- Cells outside a write-set extension `WInt` (`WInt (o :: rest) = W ∪ WInt rest`) retain their
initial contents after `D.runInterval t₀ m ops`. -/
theorem nextMem_runInterval_eq_of_notMem_cells (D : IndexedScheme Op Result cells w)
    {W : ℕ → Mem cells w → Op → Finset (Fin cells)}
    {WInt : ℕ → Mem cells w → List Op → Finset (Fin cells)}
    (hWcons : ∀ t₀ m o rest,
      WInt t₀ m (o :: rest) = W t₀ m o ∪ WInt (t₀ + 1) ((D.step t₀ o).run m).2 rest)
    (hframe : ∀ t₀ m o {c}, c ∉ W t₀ m o → ((D.step t₀ o).run m).2 c = m c)
    (t₀ : ℕ) (m : Mem cells w) (ops : List Op) {c : Fin cells} (hc : c ∉ WInt t₀ m ops) :
    (D.runInterval t₀ m ops).2 c = m c := by
  induction ops generalizing t₀ m with
  | nil => rfl
  | cons o rest ih =>
    rw [hWcons, Finset.mem_union, not_or] at hc
    simp only [runInterval_cons]
    rw [ih (t₀ + 1) _ hc.2, hframe t₀ m o hc.1]

/-- Cells outside `D.probedCellsInterval t₀ m ops` are unchanged in `(D.runInterval t₀ m ops).2`. -/
theorem nextMem_runInterval_eq_of_notMem_probedCellsInterval (D : IndexedScheme Op Result cells w)
    (t₀ : ℕ) (m : Mem cells w) (ops : List Op) {i : Fin cells}
    (hi : i ∉ D.probedCellsInterval t₀ m ops) :
    (D.runInterval t₀ m ops).2 i = m i :=
  D.nextMem_runInterval_eq_of_notMem_cells (fun _ _ _ _ => rfl)
    (fun t m o _ hc => (D.step t o).nextMem_eq_of_notMem_probedCells m hc) t₀ m ops hi

/-- Cells outside `D.probedCellsSeq ops` retain `D.init` in `(D.runSeq ops).2`. -/
theorem nextMem_runSeq_eq_of_notMem_probedCellsSeq (D : IndexedScheme Op Result cells w)
    (ops : List Op) {i : Fin cells} (hi : i ∉ D.probedCellsSeq ops) :
    (D.runSeq ops).2 i = D.init i :=
  D.nextMem_runInterval_eq_of_notMem_probedCellsInterval 0 D.init ops hi

/-- Generic multi-step interval locality and replay for any step read/write cell sets `R`, `W`
whose interval extensions satisfy `WInt (o :: rest) = W ∪ WInt rest` and
`RInt (o :: rest) = R ∪ (RInt rest \ W)`. -/
theorem runInterval_eq_of_eq_on_cells (D : IndexedScheme Op Result cells w)
    {R W : ℕ → Mem cells w → Op → Finset (Fin cells)}
    {RInt WInt : ℕ → Mem cells w → List Op → Finset (Fin cells)}
    (hWnil : ∀ t₀ m, WInt t₀ m [] = ∅)
    (hWcons : ∀ t₀ m o rest,
      WInt t₀ m (o :: rest) = W t₀ m o ∪ WInt (t₀ + 1) ((D.step t₀ o).run m).2 rest)
    (hRnil : ∀ t₀ m, RInt t₀ m [] = ∅)
    (hRcons : ∀ t₀ m o rest,
      RInt t₀ m (o :: rest) = R t₀ m o ∪ (RInt (t₀ + 1) ((D.step t₀ o).run m).2 rest \ W t₀ m o))
    (hframe : ∀ t₀ m o {c}, c ∉ W t₀ m o → ((D.step t₀ o).run m).2 c = m c)
    (hstep : ∀ t₀ {m₁ m₂} o, (∀ c ∈ R t₀ m₁ o, m₂ c = m₁ c) →
      ((D.step t₀ o).run m₂).1 = ((D.step t₀ o).run m₁).1 ∧
        (D.step t₀ o).probes m₂ = (D.step t₀ o).probes m₁ ∧
        W t₀ m₂ o = W t₀ m₁ o ∧ R t₀ m₂ o = R t₀ m₁ o ∧
        ∀ c ∈ W t₀ m₁ o, ((D.step t₀ o).run m₂).2 c = ((D.step t₀ o).run m₁).2 c)
    (t₀ : ℕ) {m₁ m₂ : Mem cells w} (ops : List Op)
    (h : ∀ c ∈ RInt t₀ m₁ ops, m₂ c = m₁ c) :
    (D.runInterval t₀ m₂ ops).1 = (D.runInterval t₀ m₁ ops).1 ∧
      D.probesInterval t₀ m₂ ops = D.probesInterval t₀ m₁ ops ∧
      WInt t₀ m₂ ops = WInt t₀ m₁ ops ∧
      RInt t₀ m₂ ops = RInt t₀ m₁ ops ∧
      ∀ c ∈ WInt t₀ m₁ ops, (D.runInterval t₀ m₂ ops).2 c = (D.runInterval t₀ m₁ ops).2 c := by
  induction ops generalizing t₀ m₁ m₂ with
  | nil => simp [hWnil, hRnil]
  | cons o rest ih =>
    obtain ⟨hout₁, hpr₁, hw₁, hr₁, hmem₁⟩ := hstep t₀ (m₁ := m₁) (m₂ := m₂) o fun c hc => by
      rw [hRcons] at h; exact h c (Finset.mem_union_left _ hc)
    have hrest : ∀ c ∈ RInt (t₀ + 1) ((D.step t₀ o).run m₁).2 rest,
        ((D.step t₀ o).run m₂).2 c = ((D.step t₀ o).run m₁).2 c := by
      intro c hc
      by_cases hcw : c ∈ W t₀ m₁ o
      · exact hmem₁ c hcw
      · have hcw₂ : c ∉ W t₀ m₂ o := by rwa [hw₁]
        rw [hframe t₀ m₂ o hcw₂, hframe t₀ m₁ o hcw]
        rw [hRcons] at h
        exact h c (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hc, hcw⟩))
    obtain ⟨hout₂, hpr₂, hw₂, hr₂, hmem₂⟩ := ih (t₀ + 1) hrest
    refine ⟨by simp only [runInterval_cons]; rw [hout₁, hout₂],
      by simp only [probesInterval_cons]; rw [hpr₁, hpr₂],
      by rw [hWcons, hWcons, hw₁, hw₂],
      by rw [hRcons, hRcons, hr₁, hr₂, hw₁], fun c hc => ?_⟩
    simp only [runInterval_cons]
    rw [hWcons] at hc
    by_cases hcw₂ : c ∈ WInt (t₀ + 1) ((D.step t₀ o).run m₁).2 rest
    · exact hmem₂ c hcw₂
    · have hcw₁ : c ∈ W t₀ m₁ o := (Finset.mem_union.mp hc).resolve_right hcw₂
      have hcw₂' : c ∉ WInt (t₀ + 1) ((D.step t₀ o).run m₂).2 rest := by rwa [hw₂]
      rw [D.nextMem_runInterval_eq_of_notMem_cells hWcons hframe _ _ _ hcw₂',
        D.nextMem_runInterval_eq_of_notMem_cells hWcons hframe _ _ _ hcw₂]
      exact hmem₁ c hcw₁

/-- **Multi-step interval locality and replay:** if `m₂` agrees with `m₁` on
`D.probedCellsInterval t₀ m₁ ops`, then simulating `ops` from `(t₀, m₂)` produces the exact same
transcript, probe count, probed-cell set, and post-memory contents on
`D.probedCellsInterval t₀ m₁ ops` (for cells outside `D.probedCellsInterval t₀ m₁ ops`, see
`nextMem_runInterval_eq_of_notMem_probedCellsInterval`). -/
theorem runInterval_eq_of_eq_on_probedCellsInterval (D : IndexedScheme Op Result cells w)
    (t₀ : ℕ) {m₁ m₂ : Mem cells w} (ops : List Op)
    (h : ∀ i ∈ D.probedCellsInterval t₀ m₁ ops, m₂ i = m₁ i) :
    (D.runInterval t₀ m₂ ops).1 = (D.runInterval t₀ m₁ ops).1 ∧
      D.probesInterval t₀ m₂ ops = D.probesInterval t₀ m₁ ops ∧
      D.probedCellsInterval t₀ m₂ ops = D.probedCellsInterval t₀ m₁ ops ∧
      (∀ i ∈ D.probedCellsInterval t₀ m₁ ops,
        (D.runInterval t₀ m₂ ops).2 i = (D.runInterval t₀ m₁ ops).2 i) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := D.runInterval_eq_of_eq_on_cells
    (R := fun t m o => (D.step t o).probedCells m) (W := fun t m o => (D.step t o).probedCells m)
    (RInt := D.probedCellsInterval) (WInt := D.probedCellsInterval)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ => by simp only [probedCellsInterval_cons, Finset.union_sdiff_self_eq_union])
    (fun t m o _ hc => (D.step t o).nextMem_eq_of_notMem_probedCells m hc)
    (fun t _ _ o hs => by
      obtain ⟨a, b, c, d⟩ := (D.step t o).run_eq_of_eq_on_probedCells hs; exact ⟨a, b, c, c, d⟩)
    t₀ ops h
  exact ⟨h1, h2, h3, h5⟩

/-- Pad an `IndexedScheme` from `cells` cells to `cells'` cells (`cells ≤ cells'`). -/
@[expose] def padCells (h : cells ≤ cells') (D : IndexedScheme Op Result cells w) :
    IndexedScheme Op Result cells' w where
  init := padMem D.init
  step t o := (D.step t o).padCells h

@[simp, scoped grind =]
theorem padCells_init (h : cells ≤ cells') (D : IndexedScheme Op Result cells w) :
    (D.padCells h).init = padMem D.init :=
  rfl

@[simp, scoped grind =]
theorem padCells_step (h : cells ≤ cells') (D : IndexedScheme Op Result cells w) (t : ℕ) (o : Op) :
    (D.padCells h).step t o = (D.step t o).padCells h :=
  rfl

@[scoped grind =]
theorem runInterval_padCells (h : cells ≤ cells') (D : IndexedScheme Op Result cells w)
    (t₀ : ℕ) (m : Mem cells w) (ops : List Op) :
    (D.padCells h).runInterval t₀ (padMem m) ops =
      ((D.runInterval t₀ m ops).1, padMem (D.runInterval t₀ m ops).2) := by
  induction ops generalizing t₀ m with
  | nil => rfl
  | cons o rest ih =>
    simp only [runInterval_cons, padCells_step, ProbeTree.run_padCells, ih]

@[scoped grind =]
theorem probesInterval_padCells (h : cells ≤ cells') (D : IndexedScheme Op Result cells w)
    (t₀ : ℕ) (m : Mem cells w) (ops : List Op) :
    (D.padCells h).probesInterval t₀ (padMem m) ops = D.probesInterval t₀ m ops := by
  induction ops generalizing t₀ m with
  | nil => rfl
  | cons o rest ih =>
    simp only [probesInterval_cons, padCells_step, ProbeTree.probes_padCells,
      ProbeTree.run_padCells, ih]

@[simp, scoped grind =]
theorem runSeq_padCells (h : cells ≤ cells') (D : IndexedScheme Op Result cells w)
    (ops : List Op) :
    (D.padCells h).runSeq ops = ((D.runSeq ops).1, padMem (D.runSeq ops).2) :=
  D.runInterval_padCells h 0 D.init ops

@[simp, scoped grind =]
theorem seqProbes_padCells (h : cells ≤ cells') (D : IndexedScheme Op Result cells w)
    (ops : List Op) :
    (D.padCells h).seqProbes ops = D.seqProbes ops :=
  D.probesInterval_padCells h 0 D.init ops

end IndexedScheme

namespace Scheme

variable {Op : Type u} {Result : Op → Type} {cells cells' w : ℕ}

/-- Execute `ops` from memory `m` under a time-invariant `Scheme`. -/
@[expose] def runFrom (P : Scheme Op Result cells w) (m : Mem cells w) (ops : List Op) :
    List (Sigma Result) × Mem cells w :=
  P.toIndexed.runInterval 0 m ops

/-- Total probes incurred while executing `ops` from memory `m` under `P`. -/
@[expose] def probesFrom (P : Scheme Op Result cells w) (m : Mem cells w) (ops : List Op) : ℕ :=
  P.toIndexed.probesInterval 0 m ops

/-- Distinct cells probed while executing `ops` from memory `m` under `P`. -/
@[expose] def probedCellsFrom (P : Scheme Op Result cells w) (m : Mem cells w) (ops : List Op) :
    Finset (Fin cells) :=
  P.toIndexed.probedCellsInterval 0 m ops

/-- Execute `ops` from initial memory `P.init`, returning `(transcript, postMem)`. -/
@[expose] def runSeq (P : Scheme Op Result cells w) (ops : List Op) :
    List (Sigma Result) × Mem cells w :=
  P.toIndexed.runSeq ops

/-- Total number of cell probes executed across `ops` starting from `P.init`. -/
@[expose] def seqProbes (P : Scheme Op Result cells w) (ops : List Op) : ℕ :=
  P.toIndexed.seqProbes ops

/-- Set of distinct cells probed across `ops` starting from `P.init`. -/
@[expose] def probedCellsSeq (P : Scheme Op Result cells w) (ops : List Op) :
    Finset (Fin cells) :=
  P.toIndexed.probedCellsSeq ops

/-- Pad a time-invariant `Scheme` from `cells` cells to `cells'` cells (`cells ≤ cells'`). -/
@[expose] def padCells (h : cells ≤ cells') (P : Scheme Op Result cells w) :
    Scheme Op Result cells' w where
  init := padMem P.init
  step o := (P.step o).padCells h

@[simp, scoped grind =]
theorem toIndexed_padCells (h : cells ≤ cells') (P : Scheme Op Result cells w) :
    (P.padCells h).toIndexed = P.toIndexed.padCells h :=
  rfl

@[simp, scoped grind =]
theorem toIndexed_runSeq (P : Scheme Op Result cells w) (ops : List Op) :
    P.toIndexed.runSeq ops = P.runSeq ops :=
  rfl

@[simp, scoped grind =]
theorem toIndexed_seqProbes (P : Scheme Op Result cells w) (ops : List Op) :
    P.toIndexed.seqProbes ops = P.seqProbes ops :=
  rfl

@[scoped grind =]
theorem toIndexed_runInterval_eq (P : Scheme Op Result cells w) (t₀ : ℕ) (m : Mem cells w)
    (ops : List Op) :
    P.toIndexed.runInterval t₀ m ops = P.runFrom m ops := by
  have hgen : ∀ (t₁ t₂ : ℕ) (m : Mem cells w),
      P.toIndexed.runInterval t₁ m ops = P.toIndexed.runInterval t₂ m ops := by
    induction ops with
    | nil => intro _ _ _; rfl
    | cons o rest ih =>
      intro t₁ t₂ m
      simp only [IndexedScheme.runInterval_cons, toIndexed_step, ih (t₁ + 1) (t₂ + 1)]
  exact hgen t₀ 0 m

@[scoped grind =]
theorem toIndexed_probesInterval_eq (P : Scheme Op Result cells w) (t₀ : ℕ) (m : Mem cells w)
    (ops : List Op) :
    P.toIndexed.probesInterval t₀ m ops = P.probesFrom m ops := by
  have hgen : ∀ (t₁ t₂ : ℕ) (m : Mem cells w),
      P.toIndexed.probesInterval t₁ m ops = P.toIndexed.probesInterval t₂ m ops := by
    induction ops with
    | nil => intro _ _ _; rfl
    | cons o rest ih =>
      intro t₁ t₂ m
      simp only [IndexedScheme.probesInterval_cons, toIndexed_step, ih (t₁ + 1) (t₂ + 1)]
  exact hgen t₀ 0 m

@[scoped grind =]
theorem toIndexed_probedCellsInterval_eq (P : Scheme Op Result cells w) (t₀ : ℕ) (m : Mem cells w)
    (ops : List Op) :
    P.toIndexed.probedCellsInterval t₀ m ops = P.probedCellsFrom m ops := by
  have hgen : ∀ (t₁ t₂ : ℕ) (m : Mem cells w),
      P.toIndexed.probedCellsInterval t₁ m ops = P.toIndexed.probedCellsInterval t₂ m ops := by
    induction ops with
    | nil => intro _ _ _; rfl
    | cons o rest ih =>
      intro t₁ t₂ m
      simp only [IndexedScheme.probedCellsInterval_cons, toIndexed_step, ih (t₁ + 1) (t₂ + 1)]
  exact hgen t₀ 0 m

@[simp, scoped grind =]
theorem runFrom_nil (P : Scheme Op Result cells w) (m : Mem cells w) :
    P.runFrom m [] = ([], m) :=
  rfl

@[simp, scoped grind =]
theorem runFrom_cons (P : Scheme Op Result cells w) (m : Mem cells w) (o : Op) (ops : List Op) :
    P.runFrom m (o :: ops) =
      (⟨o, ((P.step o).run m).1⟩ :: (P.runFrom ((P.step o).run m).2 ops).1,
       (P.runFrom ((P.step o).run m).2 ops).2) := by
  change P.toIndexed.runInterval 0 m (o :: ops) = _
  rw [IndexedScheme.runInterval_cons, toIndexed_step, toIndexed_runInterval_eq]

@[simp, scoped grind =]
theorem probesFrom_nil (P : Scheme Op Result cells w) (m : Mem cells w) :
    P.probesFrom m [] = 0 :=
  rfl

@[simp, scoped grind =]
theorem probesFrom_cons (P : Scheme Op Result cells w) (m : Mem cells w) (o : Op)
    (ops : List Op) :
    P.probesFrom m (o :: ops) =
      (P.step o).probes m + P.probesFrom ((P.step o).run m).2 ops := by
  change P.toIndexed.probesInterval 0 m (o :: ops) = _
  rw [IndexedScheme.probesInterval_cons, toIndexed_step, toIndexed_probesInterval_eq]

/-- Cells outside `P.probedCellsFrom m ops` are unchanged in `(P.runFrom m ops).2`. -/
theorem nextMem_runFrom_eq_of_notMem_probedCellsFrom (P : Scheme Op Result cells w)
    (m : Mem cells w) (ops : List Op) {i : Fin cells} (hi : i ∉ P.probedCellsFrom m ops) :
    (P.runFrom m ops).2 i = m i :=
  P.toIndexed.nextMem_runInterval_eq_of_notMem_probedCellsInterval 0 m ops hi

/-- Cells outside `P.probedCellsSeq ops` retain `P.init` in `(P.runSeq ops).2`. -/
theorem nextMem_runSeq_eq_of_notMem_probedCellsSeq (P : Scheme Op Result cells w)
    (ops : List Op) {i : Fin cells} (hi : i ∉ P.probedCellsSeq ops) :
    (P.runSeq ops).2 i = P.init i :=
  P.toIndexed.nextMem_runSeq_eq_of_notMem_probedCellsSeq ops hi

/-- Multi-step locality and replay for time-invariant `Scheme`s. -/
theorem runFrom_eq_of_eq_on_probedCellsFrom (P : Scheme Op Result cells w) {m₁ m₂ : Mem cells w}
    (ops : List Op) (h : ∀ i ∈ P.probedCellsFrom m₁ ops, m₂ i = m₁ i) :
    (P.runFrom m₂ ops).1 = (P.runFrom m₁ ops).1 ∧
      P.probesFrom m₂ ops = P.probesFrom m₁ ops ∧
      P.probedCellsFrom m₂ ops = P.probedCellsFrom m₁ ops ∧
      (∀ i ∈ P.probedCellsFrom m₁ ops, (P.runFrom m₂ ops).2 i = (P.runFrom m₁ ops).2 i) :=
  P.toIndexed.runInterval_eq_of_eq_on_probedCellsInterval 0 ops h

@[simp, scoped grind =]
theorem runSeq_padCells (h : cells ≤ cells') (P : Scheme Op Result cells w) (ops : List Op) :
    (P.padCells h).runSeq ops = ((P.runSeq ops).1, padMem (P.runSeq ops).2) :=
  P.toIndexed.runSeq_padCells h ops

@[simp, scoped grind =]
theorem seqProbes_padCells (h : cells ≤ cells') (P : Scheme Op Result cells w) (ops : List Op) :
    (P.padCells h).seqProbes ops = P.seqProbes ops :=
  P.toIndexed.seqProbes_padCells h ops

end Scheme

end Cslib.CellProbe
