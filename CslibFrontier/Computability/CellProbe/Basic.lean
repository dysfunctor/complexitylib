/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.CellProbe.Defs
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Structural Bounds, Locality, Counting Bounds, and Padding for `ProbeTree`

This module proves the core structural properties of deterministic adaptive cell-probe decision
trees (`Cslib.CellProbe.ProbeTree` from `CslibFrontier.Computability.CellProbe.Defs`), remaining
free of `PMF` and probability distributions:

* **Depth and probed-cell bounds:** `depth_bind_le`, `card_probedCells_le_probes`,
  `probes_le_depth`, and `card_probedCells_le_depth`.
* **Frame and locality / replay:** `nextMem_eq_of_notMem_probedCells` and
  `run_eq_of_eq_on_probedCells`.
* **Information-theoretic branching lower bounds:** `card_le_pow_depth`,
  `card_le_pow_depth_of_injective`, and `clog_le_depth_of_injective` (`⌈log_{2^w} K⌉ ≤ t.depth`).
* **Cell padding:** `run_padCells`, `probes_padCells`, and `depth_padCells`.

For multi-step `IndexedScheme` and `Scheme` execution and interval locality, see
`CslibFrontier.Computability.CellProbe.Scheme`.

## Main results

* `Cslib.CellProbe.ProbeTree.card_probedCells_le_probes`,
  `Cslib.CellProbe.ProbeTree.probes_le_depth`: cardinality of distinct probed cells is bounded by
  pathwise probes, which is bounded by structural tree depth.
* `Cslib.CellProbe.ProbeTree.nextMem_eq_of_notMem_probedCells`,
  `Cslib.CellProbe.ProbeTree.run_eq_of_eq_on_probedCells`: frame and locality/replay — unprobed
  cells retain their initial values, and memories agreeing on `t.probedCells m₁` produce identical
  outputs, probe counts, probed-cell sets, and post-memory values on `t.probedCells m₁`.
* `Cslib.CellProbe.ProbeTree.card_le_pow_depth`,
  `Cslib.CellProbe.ProbeTree.clog_le_depth_of_injective`: standard `2 ^ w`-ary branching lower bound
  `K ≤ (2 ^ w) ^ t.depth` (`⌈log_{2^w} K⌉ ≤ t.depth`) for any tree distinguishing `K` memory states.
* `Cslib.CellProbe.ProbeTree.run_padCells`, `Cslib.CellProbe.ProbeTree.probes_padCells`,
  `Cslib.CellProbe.ProbeTree.depth_padCells`: cell padding preserves evaluation, probe counts, and
  structural depth.

## References

* [A. C.-C. Yao, *Should Tables Be Sorted?*][Yao1981]
* [P. B. Miltersen, *Cell Probe Complexity — a Survey*][Miltersen1999]
-/

public section

namespace Cslib.CellProbe.ProbeTree

variable {S S' w : ℕ} {α β : Type}

/-! ### Depth and probed-cell bounds -/

/-- Structural depth of `t >>= k` is bounded by `t.depth + d` whenever every continuation has depth
at most `d`. -/
theorem depth_bind_le (t : ProbeTree S w α) (k : α → ProbeTree S w β) {d : ℕ}
    (hk : ∀ a, (k a).depth ≤ d) :
    (t >>= k).depth ≤ t.depth + d := by
  induction t with
  | pure a => simpa using hk a
  | liftBind q cont ih =>
    cases q with
    | read i =>
      change Finset.univ.sup (fun v => depth (cont v >>= k)) + 1 ≤
        (Finset.univ.sup (fun v => depth (cont v)) + 1) + d
      have hsup : Finset.univ.sup (fun v => depth (cont v >>= k)) ≤
          Finset.univ.sup (fun v => depth (cont v)) + d := by
        refine Finset.sup_le fun v _ => (ih v).trans ?_
        exact Nat.add_le_add_right
          (Finset.le_sup (f := fun u => depth (cont u)) (Finset.mem_univ v)) d
      omega
    | write i v =>
      change depth (cont PUnit.unit >>= k) + 1 ≤ (depth (cont PUnit.unit) + 1) + d
      have h := ih PUnit.unit
      omega

/-- The number of distinct probed cells along a path is at most the number of probes. -/
theorem card_probedCells_le_probes (t : ProbeTree S w α) (m : Mem S w) :
    (t.probedCells m).card ≤ t.probes m := by
  induction t generalizing m with
  | pure a => simp
  | liftBind q cont ih =>
    cases q with
    | read i =>
      change (insert i (probedCells (cont (m i)) m)).card ≤ 1 + probes (cont (m i)) m
      have hcard := Finset.card_insert_le i (probedCells (cont (m i)) m)
      have hsub := ih (m i) m
      omega
    | write i v =>
      change (insert i (probedCells (cont PUnit.unit) (Function.update m i v))).card ≤
        1 + probes (cont PUnit.unit) (Function.update m i v)
      have hcard :=
        Finset.card_insert_le i (probedCells (cont PUnit.unit) (Function.update m i v))
      have hsub := ih PUnit.unit (Function.update m i v)
      omega

scoped grind_pattern card_probedCells_le_probes => (t.probedCells m).card

/-- Pathwise probe count from any memory is bounded by structural `depth`. -/
theorem probes_le_depth (t : ProbeTree S w α) (m : Mem S w) :
    t.probes m ≤ t.depth := by
  induction t generalizing m with
  | pure a => simp
  | liftBind q cont ih =>
    cases q with
    | read i =>
      change 1 + probes (cont (m i)) m ≤ Finset.univ.sup (fun v => depth (cont v)) + 1
      have hsub : probes (cont (m i)) m ≤ Finset.univ.sup (fun v => depth (cont v)) :=
        (ih (m i) m).trans (Finset.le_sup (f := fun v => depth (cont v)) (Finset.mem_univ (m i)))
      omega
    | write i v =>
      change 1 + probes (cont PUnit.unit) (Function.update m i v) ≤ depth (cont PUnit.unit) + 1
      have hsub := ih PUnit.unit (Function.update m i v)
      omega

scoped grind_pattern probes_le_depth => t.probes m

/-- The number of distinct probed cells along a path is bounded by structural `depth`. -/
theorem card_probedCells_le_depth (t : ProbeTree S w α) (m : Mem S w) :
    (t.probedCells m).card ≤ t.depth :=
  (t.card_probedCells_le_probes m).trans (t.probes_le_depth m)

scoped grind_pattern card_probedCells_le_depth => (t.probedCells m).card

/-! ### Frame and locality / replay -/

/-- Any cell outside `t.probedCells m` retains its initial value in `(t.run m).2`. -/
theorem nextMem_eq_of_notMem_probedCells (t : ProbeTree S w α) (m : Mem S w) {i : Fin S}
    (hi : i ∉ t.probedCells m) :
    (t.run m).2 i = m i := by
  induction t generalizing m with
  | pure a => rfl
  | liftBind q cont ih =>
    cases q with
    | read j =>
      change i ∉ insert j (probedCells (cont (m j)) m) at hi
      rw [Finset.mem_insert, not_or] at hi
      exact ih (m j) m hi.2
    | write j v =>
      change i ∉ insert j (probedCells (cont PUnit.unit) (Function.update m j v)) at hi
      rw [Finset.mem_insert, not_or] at hi
      change (run (cont PUnit.unit) (Function.update m j v)).2 i = m i
      rw [ih PUnit.unit (Function.update m j v) hi.2, Function.update_of_ne hi.1]

/-- **Locality and replay for deterministic `ProbeTree`s:** if `m₂` agrees with `m₁` on
`t.probedCells m₁`, then executing `t` from `m₂` produces the exact same return value, probe count,
probed-cell set, and post-memory contents on `t.probedCells m₁` (for cells outside
`t.probedCells m₁`, see `nextMem_eq_of_notMem_probedCells`). -/
theorem run_eq_of_eq_on_probedCells (t : ProbeTree S w α) {m₁ m₂ : Mem S w}
    (h : ∀ i ∈ t.probedCells m₁, m₂ i = m₁ i) :
    (t.run m₂).1 = (t.run m₁).1 ∧
      t.probes m₂ = t.probes m₁ ∧
      t.probedCells m₂ = t.probedCells m₁ ∧
      (∀ i ∈ t.probedCells m₁, (t.run m₂).2 i = (t.run m₁).2 i) := by
  induction t generalizing m₁ m₂ with
  | pure a =>
    simp
  | liftBind q cont ih =>
    cases q with
    | read j =>
      change ∀ i ∈ insert j (probedCells (cont (m₁ j)) m₁), m₂ i = m₁ i at h
      have hj : m₂ j = m₁ j := h j (Finset.mem_insert_self j _)
      have hsub : ∀ i ∈ probedCells (cont (m₁ j)) m₁, m₂ i = m₁ i :=
        fun i hi => h i (Finset.mem_insert_of_mem hi)
      obtain ⟨hout, hpr, hcells, hmem_in⟩ := ih (m₁ j) hsub
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (run (cont (m₂ j)) m₂).1 = (run (cont (m₁ j)) m₁).1
        rw [hj, hout]
      · change 1 + probes (cont (m₂ j)) m₂ = 1 + probes (cont (m₁ j)) m₁
        rw [hj, hpr]
      · change insert j (probedCells (cont (m₂ j)) m₂) =
          insert j (probedCells (cont (m₁ j)) m₁)
        rw [hj, hcells]
      · intro i hi
        change (run (cont (m₂ j)) m₂).2 i = (run (cont (m₁ j)) m₁).2 i
        rw [hj]
        by_cases hisub : i ∈ probedCells (cont (m₁ j)) m₁
        · exact hmem_in i hisub
        · have hij := (Finset.mem_insert.mp hi).resolve_right hisub
          subst hij
          have hisub₂ : i ∉ probedCells (cont (m₁ i)) m₂ := by rwa [hcells]
          rw [nextMem_eq_of_notMem_probedCells (cont (m₁ i)) m₂ hisub₂,
            nextMem_eq_of_notMem_probedCells (cont (m₁ i)) m₁ hisub, hj]
    | write j v =>
      change ∀ i ∈ insert j (probedCells (cont PUnit.unit) (Function.update m₁ j v)),
        m₂ i = m₁ i at h
      set m₁' := Function.update m₁ j v
      set m₂' := Function.update m₂ j v
      have hsub : ∀ i ∈ probedCells (cont PUnit.unit) m₁', m₂' i = m₁' i := by
        intro i hi
        by_cases hij : i = j
        · subst hij; simp [m₁', m₂']
        · simp only [m₁', m₂', Function.update_of_ne hij]
          exact h i (Finset.mem_insert_of_mem hi)
      obtain ⟨hout, hpr, hcells, hmem_in⟩ := ih PUnit.unit hsub
      refine ⟨hout, ?_, ?_, ?_⟩
      · change 1 + probes (cont PUnit.unit) m₂' = 1 + probes (cont PUnit.unit) m₁'
        rw [hpr]
      · change insert j (probedCells (cont PUnit.unit) m₂') =
          insert j (probedCells (cont PUnit.unit) m₁')
        rw [hcells]
      · intro i hi
        change (run (cont PUnit.unit) m₂').2 i = (run (cont PUnit.unit) m₁').2 i
        by_cases hisub : i ∈ probedCells (cont PUnit.unit) m₁'
        · exact hmem_in i hisub
        · have hij := (Finset.mem_insert.mp hi).resolve_right hisub
          subst hij
          have hisub₂ : i ∉ probedCells (cont PUnit.unit) m₂' := by rwa [hcells]
          rw [nextMem_eq_of_notMem_probedCells (cont PUnit.unit) m₂' hisub₂,
            nextMem_eq_of_notMem_probedCells (cont PUnit.unit) m₁' hisub]
          simp [m₁', m₂']

/-! ### Information-theoretic counting lower bound -/

/-- **Standard `2 ^ w`-ary branching bound:** if `t : ProbeTree S w α` produces distinct return
values across `(enc x)` for all `x ∈ I`, then `I.card ≤ (2 ^ w) ^ t.depth`. -/
theorem card_le_pow_depth {ι : Type*} (t : ProbeTree S w α) (I : Finset ι) (enc : ι → Mem S w)
    (hinj : Set.InjOn (fun x => (t.run (enc x)).1) ↑I) :
    I.card ≤ (2 ^ w) ^ t.depth := by
  classical
  induction t generalizing I enc with
  | pure a =>
    simpa only [depth, Nat.pow_zero] using Finset.card_le_one.mpr fun x hx y hy => hinj hx hy rfl
  | liftBind q cont ih =>
    cases q with
    | read j =>
      change I.card ≤ (2 ^ w) ^ (Finset.univ.sup (fun v => depth (cont v)) + 1)
      set d := Finset.univ.sup fun v => depth (cont v)
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x => enc x j) (t := Finset.univ)
        (fun x _ => Finset.mem_univ _)]
      calc
        (∑ v : BitVec w, (I.filter fun x => enc x j = v).card)
          ≤ ∑ _v : BitVec w, (2 ^ w) ^ d := by
            refine Finset.sum_le_sum fun v _ => ?_
            have hinj_v : Set.InjOn (fun x => (run (cont v) (enc x)).1)
                ↑(I.filter fun x => enc x j = v) := by
              intro x hx y hy heq
              rw [Finset.mem_coe, Finset.mem_filter] at hx hy
              refine hinj hx.1 hy.1 ?_
              change (run (cont (enc x j)) (enc x)).1 = (run (cont (enc y j)) (enc y)).1
              rwa [hx.2, hy.2]
            exact (ih v _ enc hinj_v).trans
              (Nat.pow_le_pow_right (Nat.two_pow_pos w)
                (Finset.le_sup (f := fun u => depth (cont u)) (Finset.mem_univ v)))
        _ = (2 ^ w) * (2 ^ w) ^ d := by simp [Finset.sum_const]
        _ = (2 ^ w) ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    | write j v =>
      change I.card ≤ (2 ^ w) ^ (depth (cont PUnit.unit) + 1)
      have hinj' : Set.InjOn (fun x => (run (cont PUnit.unit) (Function.update (enc x) j v)).1)
          ↑I := hinj
      exact (ih PUnit.unit I (fun x => Function.update (enc x) j v) hinj').trans
        (Nat.pow_le_pow_right (Nat.two_pow_pos w) (Nat.le_succ _))

/-- Standard `2 ^ w`-ary branching bound: if `t : ProbeTree S w α` distinguishes every input of a
finite type `ι` via `enc : ι → Mem S w`, then `Fintype.card ι ≤ (2 ^ w) ^ t.depth`. -/
theorem card_le_pow_depth_of_injective {ι : Type*} [Fintype ι] (t : ProbeTree S w α)
    (enc : ι → Mem S w) (hinj : Function.Injective (fun x => (t.run (enc x)).1)) :
    Fintype.card ι ≤ (2 ^ w) ^ t.depth := by
  simpa only [Finset.card_univ] using
    t.card_le_pow_depth Finset.univ enc (hinj.injOn)

/-- Information-theoretic worst-case cell-probe lower bound `⌈log_{2^w} |ι|⌉ ≤ t.depth` whenever
`t` distinguishes all inputs of `ι` (for `w = 0`, `Nat.clog 1 _ = 0`). -/
theorem clog_le_depth_of_injective {ι : Type*} [Fintype ι] (t : ProbeTree S w α)
    (enc : ι → Mem S w) (hinj : Function.Injective (fun x => (t.run (enc x)).1)) :
    Nat.clog (2 ^ w) (Fintype.card ι) ≤ t.depth := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · exact (Nat.clog_le_iff_le_pow (Nat.one_lt_two_pow hw.ne')).mpr
      (t.card_le_pow_depth_of_injective enc hinj)

/-! ### Cell padding on `ProbeTree` -/

@[simp, scoped grind =]
theorem run_padCells (h : S ≤ S') (t : ProbeTree S w α) (m : Mem S w) :
    (t.padCells h).run (padMem m) = ((t.run m).1, padMem (t.run m).2) := by
  induction t generalizing m with
  | pure a => rfl
  | liftBind q cont ih =>
    cases q with
    | read i =>
      change run (padCells h (cont (padMem m (Fin.castLE h i)))) (padMem m) = _
      rw [padMem_castLE]
      exact ih (m i) m
    | write i v =>
      change run (padCells h (cont PUnit.unit))
        (Function.update (padMem m) (Fin.castLE h i) v) = _
      rw [padMem_update]
      exact ih PUnit.unit (Function.update m i v)

@[simp, scoped grind =]
theorem probes_padCells (h : S ≤ S') (t : ProbeTree S w α) (m : Mem S w) :
    (t.padCells h).probes (padMem m) = t.probes m := by
  induction t generalizing m with
  | pure a => rfl
  | liftBind q cont ih =>
    cases q with
    | read i =>
      change 1 + probes (padCells h (cont (padMem m (Fin.castLE h i)))) (padMem m) = _
      rw [padMem_castLE, ih (m i) m]
      rfl
    | write i v =>
      change 1 + probes (padCells h (cont PUnit.unit))
        (Function.update (padMem m) (Fin.castLE h i) v) = _
      rw [padMem_update, ih PUnit.unit (Function.update m i v)]
      rfl

@[simp, scoped grind =]
theorem depth_padCells (h : S ≤ S') (t : ProbeTree S w α) :
    (t.padCells h).depth = t.depth := by
  induction t with
  | pure a => rfl
  | liftBind q cont ih =>
    cases q with
    | read i =>
      change Finset.univ.sup (fun v => depth (padCells h (cont v))) + 1 = _
      simp only [ih]
      rfl
    | write i v =>
      change depth (padCells h (cont PUnit.unit)) + 1 = _
      rw [ih PUnit.unit]
      rfl

end Cslib.CellProbe.ProbeTree
