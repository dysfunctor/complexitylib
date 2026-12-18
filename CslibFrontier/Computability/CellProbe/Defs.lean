/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.OracleComp
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Core Definitions for Adaptive Cell-Probe Trees and Deterministic Schemes

The cell-probe model originates in Minsky and Papert [MinskyPapert1969] and was developed for
dynamic data structures by Fredman and for static data structures by Yao [Yao1981] (see
[Miltersen1999], §1.2, pp. 1–2; §1.5, p. 4; §2.1, pp. 4–5). In a time-invariant deterministic
`Scheme`, persistent state between operations consists solely of `S` cells of `w`-bit words
(`Mem S w := Fin S → BitVec w`, total space `S * w` bits, with no persistent registers across
operations). `IndexedScheme` is a **time-aware relaxation** whose `step` additionally receives the
global operation index `t : ℕ` (a free clock outside cell memory); because per-operation coin
fixing (`Randomized.Scheme.exists_det_indexedScheme_le_expectedSeqProbes`) returns an
`IndexedScheme` (only the coin-free-step variant returns a time-invariant `Scheme`), deterministic
lower bounds used with it must hold against step-indexed schemes.

Each operation is answered by an adaptive read/write decision tree
(`ProbeTree S w α := OracleComp (@ProbeOp.Result S w) α`) whose internal nodes either read a cell
`i : Fin S` (branching `2 ^ w` ways on its `w`-bit content) or overwrite a cell `i : Fin S` with a
`w`-bit value, while all local computation between probes is uncharged. Three conventions differ
slightly from Miltersen's presentation ([Miltersen1999], §1.2, pp. 1–2):
* **Separate read and write probes:** reads and writes each cost `1` probe, whereas a combined
  decision-assignment node in [Miltersen1999] reads and overwrites the same cell at cost `1`, so
  probe counts here are at most twice Miltersen's.
* **Arbitrary initial memory `init`:** `Scheme.init` and `IndexedScheme.init` allow any initial
  `Mem cells w` rather than requiring `zeroMem`. For deterministic schemes this adds no power, as
  each tree can XOR-relabel reads and writes against a fixed `init` at zero probe cost
  ([Miltersen1999], §1.3, p. 3).
* **Finite cell domain:** memory has `S` cells (`Fin S`) rather than an unbounded sequence
  `C_0, C_1, …`, with `padCells` embedding `S ≤ S'`.

This module contains only the `PMF`-free core definitions and basic compositional equations. For
structural bounds, frame/locality/replay, branching lower bounds, and `ProbeTree.padCells` lemmas,
see `CslibFrontier.Computability.CellProbe.Basic`; for multi-step `IndexedScheme` and `Scheme`
execution and interval locality, see `CslibFrontier.Computability.CellProbe.Scheme`; for the
read-only embedding of static Boolean `DecisionTree`s into `ProbeTree S 1 α`, see
`CslibFrontier.Computability.CellProbe.DecisionTree`.

## Main definitions

* `Cslib.CellProbe.Mem`, `Cslib.CellProbe.zeroMem`, `Cslib.CellProbe.restrictMem`,
  `Cslib.CellProbe.padMem`: `S`-cell `w`-bit memory configurations, subset snapshots, and cell
  padding.
* `Cslib.CellProbe.ProbeOp`, `Cslib.CellProbe.ProbeOp.Result`, `Cslib.CellProbe.ProbeOp.cell`:
  elementary read/write cell probes and their reply types.
* `Cslib.CellProbe.ProbeTree`, `Cslib.CellProbe.ProbeTree.read`, `Cslib.CellProbe.ProbeTree.write`,
  `Cslib.CellProbe.ProbeTree.run`, `Cslib.CellProbe.ProbeTree.eval`,
  `Cslib.CellProbe.ProbeTree.nextMem`, `Cslib.CellProbe.ProbeTree.probes`,
  `Cslib.CellProbe.ProbeTree.probedCells`, `Cslib.CellProbe.ProbeTree.depth`,
  `Cslib.CellProbe.ProbeTree.padCells`: deterministic adaptive cell-probe trees, stateful execution,
  probe counts, probed-cell sets, worst-case depth, and cell padding.
* `Cslib.CellProbe.Scheme`, `Cslib.CellProbe.IndexedScheme`, `Cslib.CellProbe.Scheme.toIndexed`:
  time-invariant deterministic cell-probe schemes and their time-aware step-indexed relaxation over
  arbitrary operation signatures `(Op, Result)`.

## Main results

* `Cslib.CellProbe.ProbeTree.run_bind`, `Cslib.CellProbe.ProbeTree.probes_bind`,
  `Cslib.CellProbe.ProbeTree.probedCells_bind`: monadic composition laws for stateful runs, probe
  counts, and probed-cell sets.

## References

* [M. Minsky, S. Papert, *Perceptrons: An Introduction to Computational Geometry*][MinskyPapert1969]
* [A. C.-C. Yao, *Should Tables Be Sorted?*][Yao1981]
* [P. B. Miltersen, *Cell Probe Complexity — a Survey*][Miltersen1999]
* [A. C.-C. Yao, *Probabilistic Computations: Toward a Unified Measure of Complexity*][Yao1977]
-/

public section

namespace Cslib.CellProbe

universe u

/-! ### Cell memory and subset snapshots -/

/-- Cardinality of `w`-bit machine words `BitVec w`. -/
@[scoped simp, scoped grind =]
theorem card_bitVec (w : ℕ) : Fintype.card (BitVec w) = 2 ^ w :=
  FinEnum.card_eq_fintypeCard.symm.trans (FinEnum.card_bitVec w)

/-- Memory state of a cell-probe data structure with `S` cells of `w`-bit words (`S * w` bits
total, with no persistent registers between operations). -/
abbrev Mem (S w : ℕ) : Type := Fin S → BitVec w

/-- All-zero initial memory of `S` cells of `w`-bit words. -/
@[expose] def zeroMem (S w : ℕ) : Mem S w :=
  fun _ => 0

/-- Every cell of `zeroMem S w` holds `0`. -/
@[simp, scoped grind =]
theorem zeroMem_apply (S w : ℕ) (i : Fin S) : zeroMem S w i = 0 :=
  rfl

/-- Cardinality of the `S`-cell `w`-bit memory state space `Mem S w`. -/
theorem card_mem (S w : ℕ) : Fintype.card (Mem S w) = (2 ^ w) ^ S := by
  simp [Mem]

/-- Subset snapshot of memory `m` restricted to a cell set `I : Finset (Fin S)`, defined via
`Finset.restrict`. -/
@[expose] def restrictMem {S w : ℕ} (m : Mem S w) (I : Finset (Fin S)) :
    (i : I) → BitVec w :=
  I.restrict m

@[simp, scoped grind =]
theorem restrictMem_apply {S w : ℕ} (m : Mem S w) (I : Finset (Fin S)) (i : I) :
    restrictMem m I i = m i.val :=
  rfl

/-- Two memories have equal snapshots on `I` iff they agree at every cell in `I`. -/
theorem restrictMem_eq_iff {S w : ℕ} {m₁ m₂ : Mem S w} {I : Finset (Fin S)} :
    restrictMem m₁ I = restrictMem m₂ I ↔ ∀ i ∈ I, m₁ i = m₂ i := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    funext ⟨i, hi⟩
    exact h i hi

/-- Pad (or truncate) an `S`-cell memory to `S'` cells by keeping cells `< S` and filling cells
`≥ S` with `0`. -/
@[expose] def padMem {S S' w : ℕ} (m : Mem S w) : Mem S' w :=
  fun i => if hi : i.val < S then m ⟨i.val, hi⟩ else 0

@[simp, scoped grind =]
theorem padMem_castLE {S S' w : ℕ} (h : S ≤ S') (m : Mem S w) (i : Fin S) :
    padMem m (Fin.castLE h i) = m i := by
  simp [padMem, i.isLt]

/-- Cells at index `≥ S` in `padMem m` are `0`. -/
@[scoped grind =]
theorem padMem_of_ge {S S' w : ℕ} (m : Mem S w) {i : Fin S'} (hi : S ≤ i.val) :
    padMem m i = 0 := by
  have hnot : ¬ i.val < S := Nat.not_lt.mpr hi
  simp [padMem, hnot]

@[simp, scoped grind =]
theorem padMem_update {S S' w : ℕ} (h : S ≤ S') (m : Mem S w) (i : Fin S) (v : BitVec w) :
    Function.update (padMem m) (Fin.castLE h i) v = padMem (Function.update m i v) := by
  funext j
  by_cases hj : j = Fin.castLE h i
  · subst hj
    simp [padMem, i.isLt]
  · rw [Function.update_of_ne hj]
    by_cases hlt : j.val < S
    · have hij : (⟨j.val, hlt⟩ : Fin S) ≠ i := by
        intro heq
        have hval : j.val = i.val := congrArg Fin.val heq
        exact hj (Fin.ext hval)
      simp [padMem, hlt, Function.update_of_ne hij]
    · simp [padMem, hlt]

/-! ### Elementary cell-probe operations -/

/-- Elementary cell-probe actions on `S` cells of `w`-bit words. -/
inductive ProbeOp (S w : ℕ) : Type where
  /-- Read the `w`-bit word currently stored in `cell`. -/
  | read (cell : Fin S)
  /-- Overwrite `cell` with `val` (`w`-bit word). -/
  | write (cell : Fin S) (val : BitVec w)
  deriving DecidableEq, Repr

instance (S w : ℕ) : Fintype (ProbeOp S w) :=
  Fintype.ofEquiv (Fin S ⊕ (Fin S × BitVec w))
    { toFun := fun
        | .inl i => .read i
        | .inr (i, v) => .write i v
      invFun := fun
        | .read i => .inl i
        | .write i v => .inr (i, v)
      left_inv := fun s => by rcases s with i | ⟨i, v⟩ <;> rfl
      right_inv := fun q => by cases q <;> rfl }

/-- Response type of a single cell probe: `BitVec w` for a read, `PUnit` for a write. -/
abbrev ProbeOp.Result {S w : ℕ} : ProbeOp S w → Type
  | .read _ => BitVec w
  | .write _ _ => PUnit

instance {S w : ℕ} (q : ProbeOp S w) : Fintype (ProbeOp.Result q) := by
  cases q <;> dsimp [ProbeOp.Result] <;> infer_instance

instance {S w : ℕ} (q : ProbeOp S w) : DecidableEq (ProbeOp.Result q) := by
  cases q <;> dsimp [ProbeOp.Result] <;> infer_instance

instance {S w : ℕ} (q : ProbeOp S w) : Inhabited (ProbeOp.Result q) := by
  cases q with
  | read _ => exact ⟨0⟩
  | write _ _ => exact ⟨PUnit.unit⟩

/-- Every cell-probe reply type has at most `2 ^ w` values. -/
theorem ProbeOp.card_result_le {S w : ℕ} (q : ProbeOp S w) :
    Fintype.card (ProbeOp.Result q) ≤ 2 ^ w := by
  cases q with
  | read _ => simp [ProbeOp.Result]
  | write _ _ =>
    simp only [ProbeOp.Result, Fintype.card_unit]
    exact Nat.two_pow_pos w

/-- Cell index accessed by a `ProbeOp`. -/
@[expose] def ProbeOp.cell {S w : ℕ} : ProbeOp S w → Fin S
  | .read i => i
  | .write i _ => i

@[simp, scoped grind =]
theorem ProbeOp.cell_read {S w : ℕ} (i : Fin S) : (ProbeOp.read (w := w) i).cell = i :=
  rfl

@[simp, scoped grind =]
theorem ProbeOp.cell_write {S w : ℕ} (i : Fin S) (v : BitVec w) :
    (ProbeOp.write i v).cell = i :=
  rfl

/-! ### Deterministic adaptive cell-probe trees -/

/-- Deterministic adaptive cell-probe decision tree returning `α : Type` on `S` cells of `w` bits.
Defined as `OracleComp (@ProbeOp.Result S w) α`
(`= (PFunctor.mk (ProbeOp S w) ProbeOp.Result).FreeM α`), inheriting `LawfulMonad`, `do`-notation,
and arbitrary uncharged computation in continuations. -/
abbrev ProbeTree (S w : ℕ) (α : Type) : Type :=
  OracleComp (@ProbeOp.Result S w) α

namespace ProbeTree

variable {S S' w : ℕ} {α β : Type}

/-- Read cell `i : Fin S` (`1` probe). -/
@[expose] def read (i : Fin S) : ProbeTree S w (BitVec w) :=
  OracleComp.query (ProbeOp.read (w := w) i)

/-- Write `v : BitVec w` to cell `i : Fin S` (`1` probe). -/
@[expose] def write (i : Fin S) (v : BitVec w) : ProbeTree S w PUnit :=
  OracleComp.query (ProbeOp.write i v)

/-- Execute a deterministic `ProbeTree` from memory `m`, returning `(result, nextMem)`. -/
@[expose] def run : ProbeTree S w α → Mem S w → α × Mem S w
  | .pure a, m => (a, m)
  | .liftBind (.read i) k, m => run (k (m i)) m
  | .liftBind (.write i v) k, m => run (k PUnit.unit) (Function.update m i v)

/-- Return value produced by executing `t` from memory `m`. -/
@[expose] def eval (t : ProbeTree S w α) (m : Mem S w) : α :=
  (t.run m).1

/-- Updated memory state after executing `t` from memory `m`. -/
@[expose] def nextMem (t : ProbeTree S w α) (m : Mem S w) : Mem S w :=
  (t.run m).2

/-- Pathwise number of cell probes (reads plus writes, each charged `1`) executed from `m`. -/
@[expose] def probes : ProbeTree S w α → Mem S w → ℕ
  | .pure _, _ => 0
  | .liftBind (.read i) k, m => 1 + probes (k (m i)) m
  | .liftBind (.write i v) k, m => 1 + probes (k PUnit.unit) (Function.update m i v)

/-- Set of distinct cell indices probed (read or written) along the path executed from `m`. -/
@[expose] def probedCells : ProbeTree S w α → Mem S w → Finset (Fin S)
  | .pure _, _ => ∅
  | .liftBind (.read i) k, m => insert i (probedCells (k (m i)) m)
  | .liftBind (.write i v) k, m =>
      insert i (probedCells (k PUnit.unit) (Function.update m i v))

/-- Worst-case structural depth of a `ProbeTree` across all cell replies. -/
@[expose] def depth : ProbeTree S w α → ℕ
  | .pure _ => 0
  | .liftBind (.read _) k => Finset.univ.sup (fun v => depth (k v)) + 1
  | .liftBind (.write _ _) k => depth (k PUnit.unit) + 1

/-- Lift a `ProbeTree S w α` to `S'` cells (`S ≤ S'`) by embedding cell indices via `Fin.castLE`. -/
@[expose] def padCells (h : S ≤ S') : ProbeTree S w α → ProbeTree S' w α
  | .pure a => .pure a
  | .liftBind (.read i) k => .liftBind (.read (Fin.castLE h i)) fun v => padCells h (k v)
  | .liftBind (.write i v) k => .liftBind (.write (Fin.castLE h i) v) fun u => padCells h (k u)

/-! ### Compositional equations for `ProbeTree` -/

@[simp, scoped grind =]
theorem run_pure (a : α) (m : Mem S w) : run (pure a : ProbeTree S w α) m = (a, m) :=
  rfl

@[simp, scoped grind =]
theorem run_read (i : Fin S) (m : Mem S w) : run (read i : ProbeTree S w _) m = (m i, m) :=
  rfl

@[simp, scoped grind =]
theorem run_write (i : Fin S) (v : BitVec w) (m : Mem S w) :
    run (write i v) m = (PUnit.unit, Function.update m i v) :=
  rfl

@[simp, scoped grind =]
theorem run_bind (t : ProbeTree S w α) (k : α → ProbeTree S w β) (m : Mem S w) :
    run (t >>= k) m = run (k (t.run m).1) (t.run m).2 := by
  induction t generalizing m with
  | pure a => rfl
  | liftBind q cont ih =>
    cases q with
    | read i => exact ih (m i) m
    | write i v => exact ih PUnit.unit (Function.update m i v)

@[simp, scoped grind =]
theorem run_map (f : α → β) (t : ProbeTree S w α) (m : Mem S w) :
    run (f <$> t) m = (f (t.run m).1, (t.run m).2) := by
  rw [← bind_pure_comp, run_bind]
  rfl

@[simp, scoped grind =]
theorem eval_pure (a : α) (m : Mem S w) : (pure a : ProbeTree S w α).eval m = a :=
  rfl

@[simp, scoped grind =]
theorem eval_read (i : Fin S) (m : Mem S w) : (read i : ProbeTree S w _).eval m = m i :=
  rfl

@[simp, scoped grind =]
theorem eval_write (i : Fin S) (v : BitVec w) (m : Mem S w) :
    (write i v).eval m = PUnit.unit :=
  rfl

@[simp, scoped grind =]
theorem eval_bind (t : ProbeTree S w α) (k : α → ProbeTree S w β) (m : Mem S w) :
    (t >>= k).eval m = (k (t.eval m)).eval (t.nextMem m) := by
  simp [eval, nextMem]

@[simp, scoped grind =]
theorem nextMem_pure (a : α) (m : Mem S w) : (pure a : ProbeTree S w α).nextMem m = m :=
  rfl

@[simp, scoped grind =]
theorem nextMem_read (i : Fin S) (m : Mem S w) : (read i : ProbeTree S w _).nextMem m = m :=
  rfl

@[simp, scoped grind =]
theorem nextMem_write (i : Fin S) (v : BitVec w) (m : Mem S w) :
    (write i v).nextMem m = Function.update m i v :=
  rfl

@[simp, scoped grind =]
theorem nextMem_bind (t : ProbeTree S w α) (k : α → ProbeTree S w β) (m : Mem S w) :
    (t >>= k).nextMem m = (k (t.eval m)).nextMem (t.nextMem m) := by
  simp [eval, nextMem]

@[simp, scoped grind =]
theorem probes_pure (a : α) (m : Mem S w) : (pure a : ProbeTree S w α).probes m = 0 :=
  rfl

@[simp, scoped grind =]
theorem probes_read (i : Fin S) (m : Mem S w) : (read i : ProbeTree S w _).probes m = 1 :=
  rfl

@[simp, scoped grind =]
theorem probes_write (i : Fin S) (v : BitVec w) (m : Mem S w) :
    (write i v).probes m = 1 :=
  rfl

@[simp, scoped grind =]
theorem probes_bind (t : ProbeTree S w α) (k : α → ProbeTree S w β) (m : Mem S w) :
    (t >>= k).probes m = t.probes m + (k (t.run m).1).probes (t.run m).2 := by
  induction t generalizing m with
  | pure a => simp
  | liftBind q cont ih =>
    cases q with
    | read i =>
      change 1 + probes ((cont (m i)) >>= k) m = 1 + probes (cont (m i)) m + _
      rw [ih (m i) m, Nat.add_assoc]; rfl
    | write i v =>
      change 1 + probes ((cont PUnit.unit) >>= k) (Function.update m i v) =
        1 + probes (cont PUnit.unit) (Function.update m i v) + _
      rw [ih PUnit.unit (Function.update m i v), Nat.add_assoc]; rfl

@[simp, scoped grind =]
theorem probes_map (f : α → β) (t : ProbeTree S w α) (m : Mem S w) :
    (f <$> t).probes m = t.probes m := by
  rw [← bind_pure_comp, probes_bind]
  simp

@[simp, scoped grind =]
theorem probedCells_pure (a : α) (m : Mem S w) :
    (pure a : ProbeTree S w α).probedCells m = ∅ :=
  rfl

@[simp, scoped grind =]
theorem probedCells_read (i : Fin S) (m : Mem S w) :
    (read i : ProbeTree S w _).probedCells m = {i} :=
  rfl

@[simp, scoped grind =]
theorem probedCells_write (i : Fin S) (v : BitVec w) (m : Mem S w) :
    (write i v).probedCells m = {i} :=
  rfl

@[simp, scoped grind =]
theorem probedCells_bind (t : ProbeTree S w α) (k : α → ProbeTree S w β) (m : Mem S w) :
    (t >>= k).probedCells m =
      t.probedCells m ∪ (k (t.run m).1).probedCells (t.run m).2 := by
  induction t generalizing m with
  | pure a => simp
  | liftBind q cont ih =>
    cases q with
    | read i =>
      change insert i (probedCells ((cont (m i)) >>= k) m) =
        insert i (probedCells (cont (m i)) m) ∪ _
      rw [ih (m i) m, Finset.insert_union]; rfl
    | write i v =>
      change insert i (probedCells ((cont PUnit.unit) >>= k) (Function.update m i v)) =
        insert i (probedCells (cont PUnit.unit) (Function.update m i v)) ∪ _
      rw [ih PUnit.unit (Function.update m i v), Finset.insert_union]; rfl

@[simp, scoped grind =]
theorem probedCells_map (f : α → β) (t : ProbeTree S w α) (m : Mem S w) :
    (f <$> t).probedCells m = t.probedCells m := by
  rw [← bind_pure_comp, probedCells_bind]
  simp

@[simp, scoped grind =]
theorem depth_pure (a : α) : (pure a : ProbeTree S w α).depth = 0 :=
  rfl

@[simp, scoped grind =]
theorem depth_read (i : Fin S) : (read i : ProbeTree S w _).depth = 1 := by
  change (Finset.univ : Finset (BitVec w)).sup (fun _ => 0) + 1 = 1
  have h : (Finset.univ : Finset (BitVec w)).sup (fun _ => 0) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => le_rfl)
  rw [h]

@[simp, scoped grind =]
theorem depth_write (i : Fin S) (v : BitVec w) : (write i v).depth = 1 :=
  rfl

@[simp, scoped grind =]
theorem depth_map (f : α → β) (t : ProbeTree S w α) : (f <$> t).depth = t.depth := by
  induction t with
  | pure a => rfl
  | liftBind q cont ih =>
    cases q with
    | read i =>
      change Finset.univ.sup (fun v => depth (f <$> cont v)) + 1 =
        Finset.univ.sup (fun v => depth (cont v)) + 1
      simp only [ih]
    | write i v =>
      change depth (f <$> cont PUnit.unit) + 1 = depth (cont PUnit.unit) + 1
      rw [ih PUnit.unit]

end ProbeTree

/-! ### Deterministic cell-probe schemes -/

/-- Time-invariant deterministic cell-probe scheme with `cells` cells of `w`-bit words.
Persistent state between operations consists solely of `Mem cells w`. -/
structure Scheme (Op : Type u) (Result : Op → Type) (cells w : ℕ) where
  /-- Initial cell memory (0 probes; persistent state lives in `cells` words). -/
  init : Mem cells w
  /-- Adaptive read/write cell-probe decision tree executed for each operation `o : Op`. -/
  step : (o : Op) → ProbeTree cells w (Result o)

/-- **Time-aware relaxation** of a deterministic cell-probe scheme: `step` receives the global
operation index `t : ℕ` (a free clock outside cell memory) in addition to `o : Op`. Fixing
per-operation private coins via the averaging (coin-fixing) argument, the easy direction of Yao's
principle [Yao1977], produces an `IndexedScheme`, so deterministic lower bounds paired with it must
hold against step-indexed schemes. -/
structure IndexedScheme (Op : Type u) (Result : Op → Type) (cells w : ℕ) where
  /-- Initial cell memory (0 probes). -/
  init : Mem cells w
  /-- Adaptive read/write cell-probe decision tree executed at step `t` on operation `o`. -/
  step : ℕ → (o : Op) → ProbeTree cells w (Result o)

/-- Embed any time-invariant `Scheme` as a step-indexed `IndexedScheme`. -/
@[expose] def Scheme.toIndexed {Op : Type u} {Result : Op → Type} {cells w : ℕ}
    (P : Scheme Op Result cells w) : IndexedScheme Op Result cells w where
  init := P.init
  step _ := P.step

@[simp, scoped grind =]
theorem Scheme.toIndexed_step {Op : Type u} {Result : Op → Type} {cells w : ℕ}
    (P : Scheme Op Result cells w) (t : ℕ) (o : Op) :
    P.toIndexed.step t o = P.step o :=
  rfl

end Cslib.CellProbe
