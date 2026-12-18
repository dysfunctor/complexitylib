/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Computability.Circuit.Monotone.DepthHierarchy
public import CslibFrontier.Computability.Languages.Slice
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Relation

import Cslib.Computability.Circuit.Basic
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Computability.Circuit.Balanced
import CslibFrontier.Computability.Circuit.Iteration
import CslibFrontier.Computability.Circuit.Monotone.Clique.Essential
import CslibFrontier.Computability.Circuit.Monotone.Formula
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.Circuit.Unfolding
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotone Switching Networks and Potechin's `mNL ⊄ mL` Separation

This module formalizes undirected and directed monotone switching networks (`mL` / `mSL` and
`mNL`), linear-size monotone formula simulation (`mNC¹ ⊆ mL`), the explicit `O(N)`-vertex
(`O(N ^ 2)`-edge) directed monotone switching network upper bound for directed `s-t` connectivity
(`dirStConnectivity`), a recursive truncated Fourier cut-vector framework inspired by Potechin,
unconditional `N ^ Ω(log k)` (for distance-`k`) and `N ^ Ω(log N)` undirected monotone switching
network lower bounds for directed `s-t` connectivity, and the unconditional separation
`MonotoneL ⊂ MonotoneNL` (`mL ⊊ mNL`) [Potechin2010], [Potechin2017], [ChanPotechin2014].

## Model comparison

This module defines `MonotoneSwitchingNetwork` separately from `Cslib.BranchingPrograms.NBP`
because `NBP` models layered acyclic directed branching programs measured by labeled contact count
(`wires.countP (·.label.isSome)`), whereas `MonotoneSwitchingNetwork` models general (possibly
cyclic) multigraphs over `Fin size` with positive variable contacts and always-active (`none`)
rectifier edges, measured by vertex count `|V'| = size`. This matches [Potechin2017]
(arXiv:0911.0664v7, Definition 1.3 and Definition 1.6, preprint pp. 39:3--39:4) and directly
yields `mNC¹ ⊆ mL ⊆ mNL ⊆ mP/poly` via bounded-step reachability (`reachIn`) and iterated
monotone Boolean matrix squaring.

## Main definitions

* `Cslib.Circuits.Monotone.reachIn`: bounded-step reachability along a relation.
* `Cslib.Circuits.Monotone.MonotoneSwitchingEdge`,
  `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork`: undirected and directed monotone switching
  networks over `n` Boolean inputs, with computable `evalUndir`, `evalDir`, `UndirComputes`,
  `DirComputes`, and `toDir`.
* `Cslib.Circuits.Monotone.MonotoneL`, `Cslib.Circuits.Monotone.MonotoneNL`: non-uniform
  polynomial-vertex undirected and directed monotone switching network classes (`mL` and `mNL`).
* `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.ofFormula`: series-parallel simulation of
  monotone formulas.
* `Cslib.Circuits.Monotone.dirAdj`, `Cslib.Circuits.Monotone.dirStConnectivity`,
  `Cslib.Circuits.Monotone.dirDistStConnectivity`,
  `Cslib.Circuits.Monotone.dirStConnSwitchingNetwork`,
  `Cslib.Circuits.Monotone.dirStConnBitsLang`: directed adjacency-matrix `s-t` connectivity,
  bounded-distance directed connectivity, `O(n)` directed switching network upper bound, and the
  slice language separating `mL` from `mNL`.

## Main results

* `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.evalUndir_eq_true`,
  `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.evalDir_eq_true`,
  `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.monotone_evalUndir`,
  `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.monotone_evalDir`.
* `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.evalUndir_ofFormula`,
  `Cslib.Circuits.Monotone.MonotoneSwitchingNetwork.size_ofFormula_le_leafSize`,
  `Cslib.Circuits.Monotone.MonotoneNC_one_subset_MonotoneL`,
  `Cslib.Circuits.Monotone.MonotoneL_subset_MonotoneNL`,
  `Cslib.Circuits.Monotone.MonotoneNL_subset_MonotonePPoly`: structural inclusions `mNC¹ ⊆ mL ⊆
  mNL ⊆ mP/poly`.
* `Cslib.Circuits.Monotone.computes_dirStConnSwitchingNetwork`,
  `Cslib.Circuits.Monotone.dirStConnBitsLang_mem_MonotoneNL`: directed switching network upper
  bound (`dirStConnBitsLang ∈ mNL`).
* `Cslib.Circuits.Monotone.pow_le_size_undir_dirDistStConnectivity`,
  `Cslib.Circuits.Monotone.rpow_log_le_size_undir_dirDistStConnectivity`,
  `Cslib.Circuits.Monotone.rpow_log_le_size_undir_dirStConnectivity`: Potechin's
  `N ^ Ω(log k)` and `N ^ Ω(log N)` undirected monotone switching network lower bounds for
  directed `s-t` connectivity.
* `Cslib.Circuits.Monotone.dirStConnBitsLang_notMem_MonotoneL`,
  `Cslib.Circuits.Monotone.MonotoneL_ssubset_MonotoneNL`: unconditional separation
  `MonotoneL ⊂ MonotoneNL` (`mL ⊊ mNL`).

## References

* [A. Potechin, *Bounds on Monotone Switching Networks for Directed Connectivity*, FOCS
  2010][Potechin2010]
* [A. Potechin, *Bounds on Monotone Switching Networks for Directed Connectivity*, J. ACM 64(4),
  2017][Potechin2017]
* [S. M. Chan and A. Potechin, *Tight Bounds for Monotone Switching Networks via Fourier Analysis*,
  Theory of Computing 10(15), 2014][ChanPotechin2014]
* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*, SIDMA 1990][KarchmerWigderson1990]
-/

public section

namespace Cslib.Circuits.Monotone

open Cslib Cslib.BitString Cslib.Circuits Finset
open scoped BigOperators

/-! ### Bounded-step reachability -/

/-- Bounded-step reachability along a relation `R`: `reachIn R k u v` holds iff `u` reaches `v`
in at most `k` steps along `R` (allowing staying put at each step). -/
@[expose] def reachIn {V : Type*} (R : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w : V, reachIn R k u w ∧ (w = v ∨ R w v)

instance instDecidableReachIn {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] : ∀ (k : ℕ) (u v : V), Decidable (reachIn R k u v)
  | 0, u, v => inferInstanceAs (Decidable (u = v))
  | k + 1, _, _ =>
    letI : DecidableRel (reachIn R k) := instDecidableReachIn R k
    Fintype.decidableExistsFintype

private theorem reachIn_mono {V : Type*} {R : V → V → Prop} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {u v : V} (h : reachIn R k₁ u v) : reachIn R k₂ u v := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ⟨v, ih, Or.inl rfl⟩

private theorem reachIn_monotone_rel {V : Type*} {R₁ R₂ : V → V → Prop}
    (hR : ∀ u v, R₁ u v → R₂ u v) {k : ℕ} {u v : V} (h : reachIn R₁ k u v) :
    reachIn R₂ k u v := by
  induction k generalizing v with
  | zero => exact h
  | succ k ih =>
    rcases h with ⟨w, hw, rfl | hstep⟩
    · exact ⟨w, ih hw, Or.inl rfl⟩
    · exact ⟨w, ih hw, Or.inr (hR w v hstep)⟩

private theorem reachIn_imp_reflTransGen {V : Type*} {R : V → V → Prop} {k : ℕ} {u v : V}
    (h : reachIn R k u v) : Relation.ReflTransGen R u v := by
  induction k generalizing v with
  | zero => exact h ▸ Relation.ReflTransGen.refl
  | succ k ih =>
    rcases h with ⟨w, hw, rfl | hstep⟩
    · exact ih hw
    · exact (ih hw).tail hstep

private theorem reachIn_add {V : Type*} {R : V → V → Prop} {a b : ℕ} {u v : V} :
    reachIn R (a + b) u v ↔ ∃ w, reachIn R a u w ∧ reachIn R b w v := by
  induction b generalizing v with
  | zero => simp [reachIn]
  | succ b ih =>
    constructor
    · rintro ⟨z, hz, hzv⟩
      obtain ⟨w, huw, hwz⟩ := ih.1 hz
      exact ⟨w, huw, z, hwz, hzv⟩
    · rintro ⟨w, huw, z, hwz, hzv⟩
      exact ⟨z, ih.2 ⟨w, huw, hwz⟩, hzv⟩

private theorem exists_injective_reachIn_of_reflTransGen {V : Type*} {R : V → V → Prop}
    {u v : V} (h : Relation.ReflTransGen R u v) :
    ∃ (M : ℕ) (fp : Fin (M + 1) → V), Function.Injective fp ∧
      fp 0 = u ∧ fp (Fin.last M) = v ∧
      (∀ q : Fin M, R (fp q.castSucc) (fp q.succ)) ∧ reachIn R M u v := by
  classical
  let HasPath (M : ℕ) : Prop :=
    ∃ fp : Fin (M + 1) → V, fp 0 = u ∧ fp (Fin.last M) = v ∧
      ∀ q : Fin M, R (fp q.castSucc) (fp q.succ)
  have hex : ∃ M, HasPath M := by
    induction h with
    | refl => exact ⟨0, fun _ => u, rfl, rfl, fun q => q.elim0⟩
    | @tail b c _ hbc ih =>
      obtain ⟨M, fp, h0, hl, hstep⟩ := ih
      let fp' : Fin (M + 2) → V := fun t => if ht : t.val ≤ M then fp ⟨t.val, by omega⟩ else c
      refine ⟨M + 1, fp', by simp [fp', h0], by simp [fp'], fun q => ?_⟩
      dsimp only [fp']
      by_cases hq : q.val < M
      · simp only [Fin.val_castSucc, Fin.val_succ, show q.val ≤ M by omega,
          show q.val + 1 ≤ M by omega, ↓reduceDIte]
        exact hstep ⟨q.val, hq⟩
      · have hqm : q.val = M := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, show q.val ≤ M by omega,
          show ¬ q.val + 1 ≤ M by omega, ↓reduceDIte]
        have hlast : (⟨q.val, by omega⟩ : Fin (M + 1)) = Fin.last M := Fin.ext (by simp [hqm])
        rw [hlast, hl]
        exact hbc
  let M := Nat.find hex
  obtain ⟨fp, h0, hl, hstep⟩ := Nat.find_spec hex
  have hinj : Function.Injective fp := by
    intro i j hij
    by_contra hne
    have hlt_or : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (fun hval => hne (Fin.ext hval))
    have hshort : ∀ (a b : Fin (M + 1)), a.val < b.val → fp a = fp b → False := by
      intro a b hab hfp_ab
      have hb_le : b.val ≤ M := Nat.lt_succ_iff.1 b.isLt
      let M' := M - (b.val - a.val)
      have hM'_lt : M' < M := by omega
      let fp' : Fin (M' + 1) → V := fun t =>
        if ht : t.val ≤ a.val then fp ⟨t.val, by omega⟩
        else fp ⟨t.val + (b.val - a.val), by omega⟩
      have hhas : HasPath M' := by
        refine ⟨fp', ?_, ?_, fun q => ?_⟩
        · dsimp only [fp']
          simp [h0]
        · dsimp only [fp']
          simp only [Fin.val_last]
          split_ifs with ht
          · have ha_eq : (⟨M', by omega⟩ : Fin (M + 1)) = a := Fin.ext (by dsimp only; omega)
            have hb_eq : b = Fin.last M := Fin.ext (by simp only [Fin.val_last]; omega)
            rw [ha_eq, hfp_ab, hb_eq, hl]
          · have hlast_eq : (⟨M' + (b.val - a.val), by omega⟩ : Fin (M + 1)) = Fin.last M :=
              Fin.ext (by simp only [Fin.val_last]; omega)
            rw [hlast_eq, hl]
        · dsimp only [fp']
          by_cases h1 : q.val + 1 ≤ a.val
          · have hq : q.val ≤ a.val := by omega
            simp only [Fin.val_castSucc, Fin.val_succ, hq, h1, ↓reduceDIte]
            exact hstep ⟨q.val, by omega⟩
          · by_cases h2 : q.val ≤ a.val
            · have hqa : (⟨q.val, by omega⟩ : Fin (M + 1)) = a := Fin.ext (by dsimp only; omega)
              have hqb : (⟨q.val + 1 + (b.val - a.val), by omega⟩ : Fin (M + 1)) =
                  (⟨b.val, by omega⟩ : Fin M).succ := Fin.ext (by simp; omega)
              simp only [Fin.val_castSucc, Fin.val_succ, h2, h1, ↓reduceDIte]
              rw [hqa, hfp_ab, hqb]
              exact hstep ⟨b.val, by omega⟩
            · simp only [Fin.val_castSucc, Fin.val_succ, h2, h1, ↓reduceDIte]
              have hc : (⟨q.val + (b.val - a.val), by omega⟩ : Fin (M + 1)) =
                  (⟨q.val + (b.val - a.val), by omega⟩ : Fin M).castSucc := rfl
              have hs : (⟨q.val + 1 + (b.val - a.val), by omega⟩ : Fin (M + 1)) =
                  (⟨q.val + (b.val - a.val), by omega⟩ : Fin M).succ := Fin.ext (by simp; omega)
              rw [hc, hs]
              exact hstep ⟨q.val + (b.val - a.val), by omega⟩
      exact Nat.find_min hex hM'_lt hhas
    rcases hlt_or with hlt | hgt
    · exact hshort i j hlt hij
    · exact hshort j i hgt hij.symm
  have hreach : ∀ t (ht : t ≤ M), reachIn R t u (fp ⟨t, by omega⟩) := by
    intro t
    induction t with
    | zero =>
      intro _
      change u = fp 0
      exact h0.symm
    | succ t ih =>
      intro ht
      exact ⟨fp ⟨t, by omega⟩, ih (by omega), Or.inr (hstep ⟨t, by omega⟩)⟩
  have hrm : reachIn R M u v := by
    have h1 := hreach M le_rfl
    have hlast_eq : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) = Fin.last M := rfl
    rwa [hlast_eq, hl] at h1
  exact ⟨M, fp, hinj, h0, hl, hstep, hrm⟩

private theorem reachIn_iff_reflTransGen {V : Type*} [Fintype V] {R : V → V → Prop} {u v : V} :
    Relation.ReflTransGen R u v ↔ ∃ k ≤ Fintype.card V, reachIn R k u v := by
  constructor
  · intro h
    obtain ⟨M, fp, hinj, -, -, -, hrm⟩ := exists_injective_reachIn_of_reflTransGen h
    have hcard := Fintype.card_le_of_injective fp hinj
    rw [Fintype.card_fin] at hcard
    exact ⟨M, by omega, hrm⟩
  · rintro ⟨_, -, h⟩
    exact reachIn_imp_reflTransGen h

/-! ### Part 1: Undirected and directed monotone switching networks -/

/-- A contact or rectifier edge in a monotone switching network on `size` vertices and `n`
Boolean inputs: `none` is an always-active rectifier, and `some i` queries input `x i = true`. -/
structure MonotoneSwitchingEdge (size n : ℕ) where
  /-- Source endpoint. -/
  src : Fin size
  /-- Destination endpoint. -/
  dst : Fin size
  /-- `none` for a constant `true` rectifier, `some i` for a positive contact on input `i`. -/
  label : Option (Fin n)
  deriving DecidableEq

/-- Whether `e` is switched on by input `x`. -/
@[expose] def MonotoneSwitchingEdge.active {size n : ℕ}
    (e : MonotoneSwitchingEdge size n) (x : BitString n) : Bool :=
  e.label.all (fun i => x i)

/-- Edge activation is monotone in the Boolean input vector. -/
theorem MonotoneSwitchingEdge.active_mono {size n : ℕ} (e : MonotoneSwitchingEdge size n)
    {x y : BitString n} (hxy : x ≤ y) : e.active x ≤ e.active y := by
  cases h : e.label with
  | none => simp [active, h]
  | some i =>
    simp only [active, h, Option.all_some]
    exact hxy i

/-- Lifting an edge into the left or right component of a disjoint sum of vertices. -/
@[expose] def MonotoneSwitchingEdge.mapFin {s₁ s₂ n : ℕ} (f : Fin s₁ → Fin s₂)
    (e : MonotoneSwitchingEdge s₁ n) : MonotoneSwitchingEdge s₂ n :=
  ⟨f e.src, f e.dst, e.label⟩

/-- Relabeling endpoints with `mapFin` preserves edge activation. -/
@[simp] theorem MonotoneSwitchingEdge.active_mapFin {s₁ s₂ n : ℕ} (f : Fin s₁ → Fin s₂)
    (e : MonotoneSwitchingEdge s₁ n) (x : BitString n) :
    (e.mapFin f).active x = e.active x := rfl

/-- A monotone switching network over `n` Boolean variables, with `size` vertices
(`Fin size`), distinguished `start` and `target` vertices, and labeled contact/rectifier
`edges`. Its vertex count `size` matches the undirected multigraph vertex-count size measure of
[Potechin2017] (arXiv:0911.0664v7, Definition 1.3 and Definition 1.6, preprint pp. 39:3--39:4),
extended with always-active (`none`) rectifier edges. -/
structure MonotoneSwitchingNetwork (n : ℕ) where
  /-- Number of vertices `|V'|`. -/
  size : ℕ
  /-- Distinguished start vertex `s'`. -/
  start : Fin size
  /-- Distinguished target vertex `t'`. -/
  target : Fin size
  /-- Labeled edges (`none` = free rectifier, `some i` = positive contact `x i`). -/
  edges : List (MonotoneSwitchingEdge size n)

namespace MonotoneSwitchingNetwork

variable {n : ℕ}

/-- Undirected adjacency on `N` under input `x`. -/
@[expose] def undirAdj (N : MonotoneSwitchingNetwork n) (x : BitString n)
    (u v : Fin N.size) : Prop :=
  ∃ e ∈ N.edges, ((e.src = u ∧ e.dst = v) ∨ (e.src = v ∧ e.dst = u)) ∧ e.active x = true

/-- Directed adjacency on `N` under input `x`. -/
@[expose] def dirAdj (N : MonotoneSwitchingNetwork n) (x : BitString n)
    (u v : Fin N.size) : Prop :=
  ∃ e ∈ N.edges, e.src = u ∧ e.dst = v ∧ e.active x = true

instance (N : MonotoneSwitchingNetwork n) (x : BitString n) : DecidableRel (N.undirAdj x) :=
  fun _ _ => List.decidableBEx _ _

instance (N : MonotoneSwitchingNetwork n) (x : BitString n) : DecidableRel (N.dirAdj x) :=
  fun _ _ => List.decidableBEx _ _

/-- Undirected switching-network adjacency is symmetric. -/
theorem undirAdj_symm (N : MonotoneSwitchingNetwork n) (x : BitString n) {u v : Fin N.size}
    (h : N.undirAdj x u v) : N.undirAdj x v u := by
  rcases h with ⟨e, he, huv | huv, ha⟩
  · exact ⟨e, he, Or.inr huv, ha⟩
  · exact ⟨e, he, Or.inl huv, ha⟩

/-- Directed adjacency implies undirected adjacency on the same network and input. -/
theorem dirAdj_imp_undirAdj (N : MonotoneSwitchingNetwork n) (x : BitString n) {u v : Fin N.size}
    (h : N.dirAdj x u v) : N.undirAdj x u v :=
  let ⟨e, he, hs, hd, ha⟩ := h
  ⟨e, he, Or.inl ⟨hs, hd⟩, ha⟩

/-- Computable undirected evaluation: `true` iff `N.start` reaches `N.target` in `N.undirAdj x`. -/
@[expose] def evalUndir (N : MonotoneSwitchingNetwork n) (x : BitString n) : Bool :=
  decide (reachIn (N.undirAdj x) N.size N.start N.target)

/-- Computable directed evaluation: `true` iff `N.start` reaches `N.target` in `N.dirAdj x`. -/
@[expose] def evalDir (N : MonotoneSwitchingNetwork n) (x : BitString n) : Bool :=
  decide (reachIn (N.dirAdj x) N.size N.start N.target)

/-- `evalUndir` evaluates to `true` iff `N.target` is reachable from `N.start` in `N.undirAdj x`. -/
theorem evalUndir_eq_true (N : MonotoneSwitchingNetwork n) (x : BitString n) :
    N.evalUndir x = true ↔ Relation.ReflTransGen (N.undirAdj x) N.start N.target := by
  rw [evalUndir, decide_eq_true_iff, reachIn_iff_reflTransGen]
  exact ⟨fun h => ⟨N.size, (Fintype.card_fin N.size).symm.le, h⟩,
    fun ⟨_, hk, h⟩ => reachIn_mono (hk.trans_eq (Fintype.card_fin N.size)) h⟩

/-- `evalDir` evaluates to `true` iff `N.target` is reachable from `N.start` in `N.dirAdj x`. -/
theorem evalDir_eq_true (N : MonotoneSwitchingNetwork n) (x : BitString n) :
    N.evalDir x = true ↔ Relation.ReflTransGen (N.dirAdj x) N.start N.target := by
  rw [evalDir, decide_eq_true_iff, reachIn_iff_reflTransGen]
  exact ⟨fun h => ⟨N.size, (Fintype.card_fin N.size).symm.le, h⟩,
    fun ⟨_, hk, h⟩ => reachIn_mono (hk.trans_eq (Fintype.card_fin N.size)) h⟩

/-- Undirected switching-network evaluation is monotone in the Boolean input vector. -/
theorem monotone_evalUndir (N : MonotoneSwitchingNetwork n) : Monotone N.evalUndir := by
  intro x y hxy
  rw [Bool.le_iff_imp, evalUndir_eq_true, evalUndir_eq_true]
  intro hpath
  exact Relation.ReflTransGen.mono (fun u v h => by
    rcases h with ⟨e, he, huv, ha⟩
    exact ⟨e, he, huv, Bool.eq_true_of_true_le (ha ▸ e.active_mono hxy)⟩) _ _ hpath

/-- Directed switching-network evaluation is monotone in the Boolean input vector. -/
theorem monotone_evalDir (N : MonotoneSwitchingNetwork n) : Monotone N.evalDir := by
  intro x y hxy
  rw [Bool.le_iff_imp, evalDir_eq_true, evalDir_eq_true]
  intro hpath
  exact Relation.ReflTransGen.mono (fun u v h => by
    rcases h with ⟨e, he, hs, hd, ha⟩
    exact ⟨e, he, hs, hd, Bool.eq_true_of_true_le (ha ▸ e.active_mono hxy)⟩) _ _ hpath

/-- `N` computes `f` as an undirected monotone switching network. -/
@[expose] def UndirComputes (N : MonotoneSwitchingNetwork n) (f : BooleanFunction n) : Prop :=
  ∀ x, N.evalUndir x = f x

/-- `N` computes `f` as a directed monotone switching network. -/
@[expose] def DirComputes (N : MonotoneSwitchingNetwork n) (f : BooleanFunction n) : Prop :=
  ∀ x, N.evalDir x = f x

/-- Doubling every edge in both directions turns an undirected network into an equivalent directed
network of the exact same vertex count `size`. -/
@[expose] def toDir (N : MonotoneSwitchingNetwork n) : MonotoneSwitchingNetwork n where
  size := N.size
  start := N.start
  target := N.target
  edges := N.edges.flatMap fun e => [e, ⟨e.dst, e.src, e.label⟩]

/-- Directed adjacency in `N.toDir` coincides with undirected adjacency in `N`. -/
theorem toDir_dirAdj_iff (N : MonotoneSwitchingNetwork n) (x : BitString n) (u v : Fin N.size) :
    N.toDir.dirAdj x u v ↔ N.undirAdj x u v := by
  dsimp only [dirAdj, undirAdj, toDir]
  constructor
  · rintro ⟨e, he, rfl, rfl, ha⟩
    rw [List.mem_flatMap] at he
    rcases he with ⟨e₀, he₀, hemem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hemem
    rcases hemem with rfl | rfl
    · exact ⟨e, he₀, Or.inl ⟨rfl, rfl⟩, ha⟩
    · exact ⟨e₀, he₀, Or.inr ⟨rfl, rfl⟩, ha⟩
  · rintro ⟨e₀, he₀, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ha⟩
    · refine ⟨e₀, ?_, rfl, rfl, ha⟩
      rw [List.mem_flatMap]
      exact ⟨e₀, he₀, by simp⟩
    · refine ⟨⟨e₀.dst, e₀.src, e₀.label⟩, ?_, rfl, rfl, ha⟩
      rw [List.mem_flatMap]
      exact ⟨e₀, he₀, by simp⟩

/-- Directed evaluation of `N.toDir` equals undirected evaluation of `N`. -/
@[simp] theorem evalDir_toDir (N : MonotoneSwitchingNetwork n) (x : BitString n) :
    N.toDir.evalDir x = N.evalUndir x := by
  rw [Bool.eq_iff_iff, evalDir_eq_true, evalUndir_eq_true]
  exact ⟨fun h => Relation.ReflTransGen.mono (fun u v hh => (toDir_dirAdj_iff N x u v).1 hh) _ _ h,
    fun h => Relation.ReflTransGen.mono (fun u v hh => (toDir_dirAdj_iff N x u v).2 hh) _ _ h⟩

end MonotoneSwitchingNetwork

/-! ### Non-uniform monotone switching-network classes `mL` and `mNL` -/

/-- **Non-uniform `mL` (`mSL`)**: languages over `Bool` decided at each input length `n` by
undirected monotone switching networks of polynomially bounded vertex count. -/
@[expose] def MonotoneL : Set (Language Bool) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ N : MonotoneSwitchingNetwork n, N.UndirComputes (L.slice n) ∧ N.size ≤ s n}

/-- **Non-uniform `mNL`**: languages over `Bool` decided at each input length `n` by directed
monotone switching networks of polynomially bounded vertex count. -/
@[expose] def MonotoneNL : Set (Language Bool) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ N : MonotoneSwitchingNetwork n, N.DirComputes (L.slice n) ∧ N.size ≤ s n}

/-- Every `MonotoneL` language lies in `MonotoneNL` (`mL ⊆ mNL`). -/
theorem MonotoneL_subset_MonotoneNL : MonotoneL ⊆ MonotoneNL := by
  rintro L ⟨s, hs, hN⟩
  refine ⟨s, hs, fun n => ?_⟩
  obtain ⟨N, hNc, hNs⟩ := hN n
  exact ⟨N.toDir, fun x => (N.evalDir_toDir x).trans (hNc x), hNs⟩

/-! ### Part 2: Linear formula simulation (`mNC¹ ⊆ mL`) and `mNL ⊆ mP/poly` -/

namespace MonotoneSwitchingNetwork

/-- Two-vertex constant switching network (`true` = free rectifier edge, `false` = no edges). -/
@[expose] def const (n : ℕ) (b : Bool) : MonotoneSwitchingNetwork n where
  size := 2
  start := 0
  target := 1
  edges := if b then [⟨0, 1, none⟩] else []

/-- Undirected evaluation of the constant network `const n b` returns `b`. -/
theorem evalUndir_const (n : ℕ) (b : Bool) (x : BitString n) :
    (const n b).evalUndir x = b := by
  rw [Bool.eq_iff_iff, evalUndir_eq_true]
  cases b
  · constructor
    · intro h
      have h01 : (const n false).start ≠ (const n false).target := by
        simp [const]
      rcases h.cases_head with h01' | ⟨w, hw, _⟩
      · exact absurd h01' h01
      · rcases hw with ⟨e, he, _⟩
        simp only [const] at he
        cases he
    · intro h; cases h
  · constructor
    · intro _; rfl
    · intro _
      refine Relation.ReflTransGen.single
        ⟨⟨(const n true).start, (const n true).target, none⟩, ?_, Or.inl ⟨rfl, rfl⟩, rfl⟩
      dsimp only [const]
      exact List.mem_singleton.2 rfl

/-- Two-vertex single-variable contact switching network for input `i`. -/
@[expose] def input (n : ℕ) (i : Fin n) : MonotoneSwitchingNetwork n where
  size := 2
  start := 0
  target := 1
  edges := [⟨0, 1, some i⟩]

/-- Undirected evaluation of the single-variable contact network `input n i` returns `x i`. -/
@[simp] theorem evalUndir_input (n : ℕ) (i : Fin n) (x : BitString n) :
    (input n i).evalUndir x = x i := by
  rw [Bool.eq_iff_iff, evalUndir_eq_true]
  constructor
  · intro h
    have h01 : (input n i).start ≠ (input n i).target := by simp [input]
    rcases h.cases_head with h01' | ⟨w, hw, _⟩
    · exact absurd h01' h01
    · rcases hw with ⟨e, he, _, ha⟩
      change e ∈ [⟨(input n i).start, (input n i).target, some i⟩] at he
      rw [List.mem_singleton] at he
      subst he
      simpa [MonotoneSwitchingEdge.active] using ha
  · intro hx
    refine Relation.ReflTransGen.single
      ⟨⟨(input n i).start, (input n i).target, some i⟩, ?_, Or.inl ⟨rfl, rfl⟩, ?_⟩
    · dsimp only [input]
      exact List.mem_singleton.2 rfl
    · simpa [MonotoneSwitchingEdge.active] using hx

/-- Series composition of `N₀` and `N₁` on disjoint vertex blocks (`N₀.size + N₁.size`), joining
`N₀.target` to `N₁.start` by a free rectifier edge. -/
@[expose] def series {n : ℕ} (N₀ N₁ : MonotoneSwitchingNetwork n) :
    MonotoneSwitchingNetwork n where
  size := N₀.size + N₁.size
  start := Fin.castAdd N₁.size N₀.start
  target := Fin.natAdd N₀.size N₁.target
  edges :=
    N₀.edges.map (MonotoneSwitchingEdge.mapFin (Fin.castAdd N₁.size)) ++
    N₁.edges.map (MonotoneSwitchingEdge.mapFin (Fin.natAdd N₀.size)) ++
    [⟨Fin.castAdd N₁.size N₀.target, Fin.natAdd N₀.size N₁.start, none⟩]

private theorem undirAdj_of_mapFin_mem {n : ℕ} {N M : MonotoneSwitchingNetwork n}
    (f : Fin N.size → Fin M.size) (hf : ∀ e ∈ N.edges, e.mapFin f ∈ M.edges)
    (x : BitString n) {u v : Fin N.size} (h : N.undirAdj x u v) :
    M.undirAdj x (f u) (f v) := by
  rcases h with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ha⟩
  · exact ⟨e.mapFin f, hf e he, Or.inl ⟨rfl, rfl⟩, ha⟩
  · exact ⟨e.mapFin f, hf e he, Or.inr ⟨rfl, rfl⟩, ha⟩

private theorem reach_of_mapFin_mem {n : ℕ} {N M : MonotoneSwitchingNetwork n}
    (f : Fin N.size → Fin M.size) (hf : ∀ e ∈ N.edges, e.mapFin f ∈ M.edges)
    (x : BitString n) {u v : Fin N.size} (h : Relation.ReflTransGen (N.undirAdj x) u v) :
    Relation.ReflTransGen (M.undirAdj x) (f u) (f v) := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (undirAdj_of_mapFin_mem f hf x hbc)

private theorem reflTransGen_preserved {α : Type*} {r : α → α → Prop} {P : α → Prop}
    (hinv : ∀ a b, P a → r a b → P b) {a b : α} (hab : Relation.ReflTransGen r a b) :
    P a → P b := by
  induction hab with
  | refl => exact id
  | tail _ hbc ih => exact fun ha => hinv _ _ (ih ha) hbc

private theorem reflTransGen_preserved_back {α : Type*} {r : α → α → Prop} {P : α → Prop}
    (hinv : ∀ a b, r a b → P b → P a) {a b : α} (hab : Relation.ReflTransGen r a b) :
    P b → P a := by
  induction hab with
  | refl => exact id
  | tail _ hbc ih => exact fun hb => ih (hinv _ _ hbc hb)

private theorem mem_series_edges {n : ℕ} {N₀ N₁ : MonotoneSwitchingNetwork n}
    {e : MonotoneSwitchingEdge (N₀.size + N₁.size) n} (he : e ∈ (series N₀ N₁).edges) :
    (∃ e₀ ∈ N₀.edges, e₀.mapFin (Fin.castAdd N₁.size) = e) ∨
    (∃ e₁ ∈ N₁.edges, e₁.mapFin (Fin.natAdd N₀.size) = e) ∨
    e = ⟨Fin.castAdd N₁.size N₀.target, Fin.natAdd N₀.size N₁.start, none⟩ := by
  have he' : e ∈ N₀.edges.map (MonotoneSwitchingEdge.mapFin (Fin.castAdd N₁.size)) ++
      N₁.edges.map (MonotoneSwitchingEdge.mapFin (Fin.natAdd N₀.size)) ++
      [⟨Fin.castAdd N₁.size N₀.target, Fin.natAdd N₀.size N₁.start, none⟩] := he
  simpa [or_assoc] using he'

/-- Undirected evaluation of the series composition computes the conjunction of its components. -/
@[simp] theorem evalUndir_series {n : ℕ} (N₀ N₁ : MonotoneSwitchingNetwork n) (x : BitString n) :
    (series N₀ N₁).evalUndir x = (N₀.evalUndir x && N₁.evalUndir x) := by
  rw [Bool.eq_iff_iff, evalUndir_eq_true, Bool.and_eq_true, evalUndir_eq_true, evalUndir_eq_true]
  constructor
  · intro h
    constructor
    · by_contra hno
      let P : Fin (N₀.size + N₁.size) → Prop := fun w =>
        ∃ u : Fin N₀.size,
          w = Fin.castAdd N₁.size u ∧ Relation.ReflTransGen (N₀.undirAdj x) N₀.start u
      have hinv : ∀ a b, P a → (series N₀ N₁).undirAdj x a b → P b := by
        intro a b ⟨u, hua, hu⟩ ⟨e, he, huv, ha⟩
        rcases mem_series_edges he with ⟨e₀, he₀, rfl⟩ | ⟨e₁, _, rfl⟩ | rfl
        · rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · obtain rfl : e₀.src = u := Fin.castAdd_injective N₀.size N₁.size (h1.trans hua)
            exact ⟨e₀.dst, h2.symm, hu.tail ⟨e₀, he₀, Or.inl ⟨rfl, rfl⟩, ha⟩⟩
          · obtain rfl : e₀.dst = u := Fin.castAdd_injective N₀.size N₁.size (h2.trans hua)
            exact ⟨e₀.src, h1.symm, hu.tail ⟨e₀, he₀, Or.inr ⟨rfl, rfl⟩, ha⟩⟩
        · rcases huv with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd (h1.trans hua).symm (Fin.castAdd_ne_natAdd u e₁.src)
          · exact absurd (h2.trans hua).symm (Fin.castAdd_ne_natAdd u e₁.dst)
        · rcases huv with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd (Fin.castAdd_injective N₀.size N₁.size (h1.trans hua) ▸ hu) hno
          · exact absurd (h2.trans hua).symm (Fin.castAdd_ne_natAdd u N₁.start)
      rcases reflTransGen_preserved hinv h ⟨N₀.start, rfl, .refl⟩ with ⟨u, heq, _⟩
      exact absurd heq.symm (Fin.castAdd_ne_natAdd u N₁.target)
    · by_contra hno
      let P : Fin (N₀.size + N₁.size) → Prop := fun w =>
        ∃ v : Fin N₁.size,
          w = Fin.natAdd N₀.size v ∧ Relation.ReflTransGen (N₁.undirAdj x) v N₁.target
      have hinv : ∀ a b, (series N₀ N₁).undirAdj x a b → P b → P a := by
        intro a b ⟨e, he, huv, ha⟩ ⟨v, hvb, hv⟩
        rcases mem_series_edges he with ⟨e₀, _, rfl⟩ | ⟨e₁, he₁, rfl⟩ | rfl
        · rcases huv with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact absurd (h2.trans hvb) (Fin.castAdd_ne_natAdd e₀.dst v)
          · exact absurd (h1.trans hvb) (Fin.castAdd_ne_natAdd e₀.src v)
        · rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · obtain rfl : e₁.dst = v := Fin.natAdd_injective N₁.size N₀.size (h2.trans hvb)
            exact ⟨e₁.src, h1.symm, .head ⟨e₁, he₁, Or.inl ⟨rfl, rfl⟩, ha⟩ hv⟩
          · obtain rfl : e₁.src = v := Fin.natAdd_injective N₁.size N₀.size (h1.trans hvb)
            exact ⟨e₁.dst, h2.symm, .head ⟨e₁, he₁, Or.inr ⟨rfl, rfl⟩, ha⟩ hv⟩
        · rcases huv with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact absurd (Fin.natAdd_injective N₁.size N₀.size (h2.trans hvb) ▸ hv) hno
          · exact absurd (h1.trans hvb) (Fin.castAdd_ne_natAdd N₀.target v)
      rcases reflTransGen_preserved_back hinv h ⟨N₁.target, rfl, .refl⟩ with ⟨v, heq, _⟩
      exact absurd heq (Fin.castAdd_ne_natAdd N₀.start v)
  · rintro ⟨h0, h1⟩
    have hL := reach_of_mapFin_mem (M := series N₀ N₁) (Fin.castAdd N₁.size)
      (fun e he => List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨e, he, rfl⟩)))
      x h0
    have hR := reach_of_mapFin_mem (M := series N₀ N₁) (Fin.natAdd N₀.size)
      (fun e he => List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩)))
      x h1
    refine hL.trans (Relation.ReflTransGen.trans (Relation.ReflTransGen.single
      ⟨⟨Fin.castAdd N₁.size N₀.target, Fin.natAdd N₀.size N₁.start, none⟩, ?_,
        Or.inl ⟨rfl, rfl⟩, rfl⟩) hR)
    exact List.mem_append_right _ (List.mem_singleton.2 rfl)

/-- Parallel composition of `N₀` and `N₁` on disjoint vertex blocks (`N₀.size + N₁.size`), joining
`N₀.start` to `N₁.start` and `N₀.target` to `N₁.target` by free rectifier edges. -/
@[expose] def parallel {n : ℕ} (N₀ N₁ : MonotoneSwitchingNetwork n) :
    MonotoneSwitchingNetwork n where
  size := N₀.size + N₁.size
  start := Fin.castAdd N₁.size N₀.start
  target := Fin.castAdd N₁.size N₀.target
  edges :=
    N₀.edges.map (MonotoneSwitchingEdge.mapFin (Fin.castAdd N₁.size)) ++
    N₁.edges.map (MonotoneSwitchingEdge.mapFin (Fin.natAdd N₀.size)) ++
    [⟨Fin.castAdd N₁.size N₀.start, Fin.natAdd N₀.size N₁.start, none⟩,
     ⟨Fin.castAdd N₁.size N₀.target, Fin.natAdd N₀.size N₁.target, none⟩]

private theorem mem_parallel_edges {n : ℕ} {N₀ N₁ : MonotoneSwitchingNetwork n}
    {e : MonotoneSwitchingEdge (N₀.size + N₁.size) n} (he : e ∈ (parallel N₀ N₁).edges) :
    (∃ e₀ ∈ N₀.edges, e₀.mapFin (Fin.castAdd N₁.size) = e) ∨
    (∃ e₁ ∈ N₁.edges, e₁.mapFin (Fin.natAdd N₀.size) = e) ∨
    e = ⟨Fin.castAdd N₁.size N₀.start, Fin.natAdd N₀.size N₁.start, none⟩ ∨
    e = ⟨Fin.castAdd N₁.size N₀.target, Fin.natAdd N₀.size N₁.target, none⟩ := by
  have he' : e ∈ N₀.edges.map (MonotoneSwitchingEdge.mapFin (Fin.castAdd N₁.size)) ++
      N₁.edges.map (MonotoneSwitchingEdge.mapFin (Fin.natAdd N₀.size)) ++
      [⟨Fin.castAdd N₁.size N₀.start, Fin.natAdd N₀.size N₁.start, none⟩,
       ⟨Fin.castAdd N₁.size N₀.target, Fin.natAdd N₀.size N₁.target, none⟩] := he
  simpa [or_assoc] using he'

/-- Undirected evaluation of the parallel composition computes the disjunction of its components. -/
@[simp] theorem evalUndir_parallel {n : ℕ} (N₀ N₁ : MonotoneSwitchingNetwork n) (x : BitString n) :
    (parallel N₀ N₁).evalUndir x = (N₀.evalUndir x || N₁.evalUndir x) := by
  rw [Bool.eq_iff_iff, evalUndir_eq_true, Bool.or_eq_true, evalUndir_eq_true, evalUndir_eq_true]
  constructor
  · intro h
    by_contra hno
    push Not at hno
    let P : Fin (N₀.size + N₁.size) → Prop := fun w =>
      (∃ u, w = Fin.castAdd N₁.size u ∧ Relation.ReflTransGen (N₀.undirAdj x) N₀.start u) ∨
      (∃ v, w = Fin.natAdd N₀.size v ∧ Relation.ReflTransGen (N₁.undirAdj x) N₁.start v)
    have hstep {M K : MonotoneSwitchingNetwork n} (f : Fin M.size → Fin (N₀.size + N₁.size))
        (g : Fin K.size → Fin (N₀.size + N₁.size)) (hf : Function.Injective f)
        (hdisj : ∀ u v, f u ≠ g v) {e : MonotoneSwitchingEdge M.size n} (he : e ∈ M.edges)
        (hact : e.active x = true) {p q : Fin M.size}
        (hpq : (e.src = p ∧ e.dst = q) ∨ (e.src = q ∧ e.dst = p))
        {a b : Fin (N₀.size + N₁.size)} (h1 : f p = a) (h2 : f q = b)
        (ha : (∃ u, a = f u ∧ Relation.ReflTransGen (M.undirAdj x) M.start u) ∨
          (∃ v, a = g v ∧ Relation.ReflTransGen (K.undirAdj x) K.start v)) :
        ∃ u, b = f u ∧ Relation.ReflTransGen (M.undirAdj x) M.start u := by
      rcases ha with ⟨u, huw, hu⟩ | ⟨v, hvw, _⟩
      · obtain rfl : p = u := hf (h1.trans huw)
        exact ⟨q, h2.symm, hu.tail ⟨e, he, hpq, hact⟩⟩
      · exact absurd (h1.trans hvw) (hdisj p v)
    have hinv : ∀ a b, P a → (parallel N₀ N₁).undirAdj x a b → P b := by
      intro a b ha ⟨e, he, huv, hact⟩
      rcases mem_parallel_edges he with ⟨e₀, he₀, rfl⟩ | ⟨e₁, he₁, rfl⟩ | rfl | rfl
      · rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hstep (Fin.castAdd N₁.size) (Fin.natAdd N₀.size)
            (Fin.castAdd_injective N₀.size N₁.size) Fin.castAdd_ne_natAdd he₀ hact
            (Or.inl ⟨rfl, rfl⟩) h1 h2 ha)
        · exact Or.inl (hstep (Fin.castAdd N₁.size) (Fin.natAdd N₀.size)
            (Fin.castAdd_injective N₀.size N₁.size) Fin.castAdd_ne_natAdd he₀ hact
            (Or.inr ⟨rfl, rfl⟩) h2 h1 ha)
      · rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (hstep (Fin.natAdd N₀.size) (Fin.castAdd N₁.size)
            (Fin.natAdd_injective N₁.size N₀.size) (fun u v => (Fin.castAdd_ne_natAdd v u).symm)
            he₁ hact (Or.inl ⟨rfl, rfl⟩) h1 h2 ha.symm)
        · exact Or.inr (hstep (Fin.natAdd N₀.size) (Fin.castAdd N₁.size)
            (Fin.natAdd_injective N₁.size N₀.size) (fun u v => (Fin.castAdd_ne_natAdd v u).symm)
            he₁ hact (Or.inr ⟨rfl, rfl⟩) h2 h1 ha.symm)
      · rcases huv with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2 ▸ Or.inr ⟨N₁.start, rfl, .refl⟩
        · exact h1 ▸ Or.inl ⟨N₀.start, rfl, .refl⟩
      · rcases huv with ⟨h1, _⟩ | ⟨_, h2⟩
        · rcases ha with ⟨u, huw, hu⟩ | ⟨v, hvw, _⟩
          · exact absurd (Fin.castAdd_injective N₀.size N₁.size (h1.trans huw) ▸ hu) hno.1
          · exact absurd (h1.trans hvw) (Fin.castAdd_ne_natAdd N₀.target v)
        · rcases ha with ⟨u, huw, _⟩ | ⟨v, hvw, hv⟩
          · exact absurd (h2.trans huw).symm (Fin.castAdd_ne_natAdd u N₁.target)
          · exact absurd (Fin.natAdd_injective N₁.size N₀.size (h2.trans hvw) ▸ hv) hno.2
    rcases reflTransGen_preserved hinv h (Or.inl ⟨N₀.start, rfl, .refl⟩) with
      ⟨u, heq, hu⟩ | ⟨v, heq, _⟩
    · exact absurd (Fin.castAdd_injective N₀.size N₁.size heq ▸ hu) hno.1
    · exact absurd heq (Fin.castAdd_ne_natAdd N₀.target v)
  · rintro (h0 | h1)
    · exact reach_of_mapFin_mem (M := parallel N₀ N₁) (Fin.castAdd N₁.size)
        (fun e he => List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨e, he, rfl⟩)))
        x h0
    · have hbridge1 : (parallel N₀ N₁).undirAdj x (Fin.castAdd N₁.size N₀.start)
          (Fin.natAdd N₀.size N₁.start) :=
        ⟨⟨Fin.castAdd N₁.size N₀.start, Fin.natAdd N₀.size N₁.start, none⟩,
          List.mem_append_right _ (List.mem_cons.2 (Or.inl rfl)), Or.inl ⟨rfl, rfl⟩, rfl⟩
      have hbridge2 : (parallel N₀ N₁).undirAdj x (Fin.natAdd N₀.size N₁.target)
          (Fin.castAdd N₁.size N₀.target) :=
        ⟨⟨Fin.castAdd N₁.size N₀.target, Fin.natAdd N₀.size N₁.target, none⟩,
          List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)),
          Or.inr ⟨rfl, rfl⟩, rfl⟩
      have hmid := reach_of_mapFin_mem (M := parallel N₀ N₁) (Fin.natAdd N₀.size)
        (fun e he => List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩)))
        x h1
      exact (Relation.ReflTransGen.single hbridge1).trans
        (hmid.trans (Relation.ReflTransGen.single hbridge2))

/-- Auxiliary constant-eliminating combination for monotone formula translation. -/
@[expose] def combineAux {n : ℕ} (zero : Bool)
    (comb : MonotoneSwitchingNetwork n → MonotoneSwitchingNetwork n → MonotoneSwitchingNetwork n)
    (l r : Bool ⊕ MonotoneSwitchingNetwork n) : Bool ⊕ MonotoneSwitchingNetwork n :=
  match l, r with
  | .inl b, r => if b == zero then .inl zero else r
  | l, .inl b => if b == zero then .inl zero else l
  | .inr N₀, .inr N₁ => .inr (comb N₀ N₁)

private theorem combineAux_inl_spec {n : ℕ} (zero b : Bool) (op : Bool → Bool → Bool)
    (hzl : ∀ c, op zero c = zero) (hol : ∀ c, op (!zero) c = c)
    {r : Bool ⊕ MonotoneSwitchingNetwork n} {f₀ f₁ : BitString n → Bool} {k₀ k₁ : ℕ}
    (hl : ∀ x, b = f₀ x)
    (hr : (∀ x, (match r with | .inl c => c | .inr N => N.evalUndir x) = f₁ x) ∧
      (match r with | .inl _ => 0 | .inr N => N.size) ≤ 2 * k₁) :
    (∀ x, (match (if b == zero then .inl zero else r) with
        | .inl c => c | .inr N => N.evalUndir x) = op (f₀ x) (f₁ x)) ∧
    (match (if b == zero then .inl zero else r) with | .inl _ => 0 | .inr N => N.size) ≤
      2 * (k₀ + k₁) := by
  cases h0 : b == zero with
  | true =>
    have hb0 : b = zero := beq_iff_eq.1 h0
    subst hb0
    simp only [↓reduceIte]
    refine ⟨fun x => ?_, Nat.zero_le _⟩
    rw [← hl x, hzl]
  | false =>
    have hb0 : b = !zero := by cases b <;> cases zero <;> simp_all
    subst hb0
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun x => ?_, hr.2.trans (by omega)⟩
    rw [hr.1 x, ← hl x, hol]

private theorem combineAux_spec {n : ℕ} (zero : Bool) (op : Bool → Bool → Bool)
    (comb : MonotoneSwitchingNetwork n → MonotoneSwitchingNetwork n → MonotoneSwitchingNetwork n)
    (hzl : ∀ b, op zero b = zero) (hzr : ∀ b, op b zero = zero)
    (hol : ∀ b, op (!zero) b = b) (hor : ∀ b, op b (!zero) = b)
    (heval : ∀ N₀ N₁ x, (comb N₀ N₁).evalUndir x = op (N₀.evalUndir x) (N₁.evalUndir x))
    (hsize : ∀ N₀ N₁, (comb N₀ N₁).size = N₀.size + N₁.size)
    {l r : Bool ⊕ MonotoneSwitchingNetwork n} {f₀ f₁ : BitString n → Bool} {k₀ k₁ : ℕ}
    (hl : (∀ x, (match l with | .inl b => b | .inr N => N.evalUndir x) = f₀ x) ∧
      (match l with | .inl _ => 0 | .inr N => N.size) ≤ 2 * k₀)
    (hr : (∀ x, (match r with | .inl b => b | .inr N => N.evalUndir x) = f₁ x) ∧
      (match r with | .inl _ => 0 | .inr N => N.size) ≤ 2 * k₁) :
    (∀ x, (match combineAux zero comb l r with | .inl b => b | .inr N => N.evalUndir x) =
      op (f₀ x) (f₁ x)) ∧
    (match combineAux zero comb l r with | .inl _ => 0 | .inr N => N.size) ≤ 2 * (k₀ + k₁) := by
  cases l with
  | inl b₀ =>
    exact combineAux_inl_spec zero b₀ op hzl hol hl.1 hr
  | inr N₀ =>
    cases r with
    | inl b₁ =>
      simpa only [combineAux, add_comm k₁ k₀] using
        combineAux_inl_spec zero b₁ (fun x y => op y x) hzr hor (r := .inr N₀) (k₀ := k₁) hr.1 hl
    | inr N₁ =>
      refine ⟨fun x => ?_, ?_⟩
      · simp only [combineAux, heval, hl.1 x, hr.1 x]
      · simp only [combineAux, hsize]
        exact (Nat.add_le_add hl.2 hr.2).trans (by omega)

/-- Constant-eliminating translation of a monotone formula into a Boolean constant or an
undirected monotone switching network with at most `2 * leafSize` vertices. -/
@[expose] def ofFormulaAux {n : ℕ} :
    Formula Monotone.signature n → Bool ⊕ MonotoneSwitchingNetwork n
  | .input i => .inr (input n i)
  | .gate (.const b) _ => .inl b
  | .gate .and args => combineAux false series (ofFormulaAux (args 0)) (ofFormulaAux (args 1))
  | .gate .or args => combineAux true parallel (ofFormulaAux (args 0)) (ofFormulaAux (args 1))

private theorem ofFormulaAux_spec {n : ℕ} (F : Formula Monotone.signature n) :
    (∀ x, (match ofFormulaAux F with | .inl b => b | .inr N => N.evalUndir x) =
      F.eval Monotone.interpretation x) ∧
    (match ofFormulaAux F with | .inl _ => 0 | .inr N => N.size) ≤ 2 * F.leafSize := by
  induction F with
  | input i =>
    exact ⟨fun x => by simp [ofFormulaAux], by simp [ofFormulaAux, input, Formula.leafSize]⟩
  | gate op args ih =>
    cases op with
    | const b =>
      exact ⟨fun x => by simp [ofFormulaAux], by simp [ofFormulaAux]⟩
    | and =>
      simpa [ofFormulaAux, Formula.leafSize, Fin.sum_univ_two] using
        combineAux_spec false (· && ·) series (fun _ => rfl) Bool.and_false (fun _ => rfl)
          Bool.and_true evalUndir_series (fun _ _ => rfl) (ih 0) (ih 1)
    | or =>
      simpa [ofFormulaAux, Formula.leafSize, Fin.sum_univ_two] using
        combineAux_spec true (· || ·) parallel (fun _ => rfl) Bool.or_true (fun _ => rfl)
          Bool.or_false evalUndir_parallel (fun _ _ => rfl) (ih 0) (ih 1)

/-- Undirected monotone switching network simulating a monotone formula `F` with vertex count
at most `2 * F.leafSize + 2`. -/
@[expose] def ofFormula {n : ℕ} (F : Formula Monotone.signature n) :
    MonotoneSwitchingNetwork n :=
  match ofFormulaAux F with
  | .inl b => const n b
  | .inr N => N

/-- Undirected evaluation of `ofFormula F` equals the Boolean evaluation of `F`. -/
theorem evalUndir_ofFormula {n : ℕ} (F : Formula Monotone.signature n) (x : BitString n) :
    (ofFormula F).evalUndir x = F.eval Monotone.interpretation x := by
  have h := (ofFormulaAux_spec F).1 x
  dsimp only [ofFormula]
  cases hf : ofFormulaAux F with
  | inl b => simpa [hf, evalUndir_const] using h
  | inr N => simpa [hf] using h

/-- `ofFormula F` uses at most `2 * F.leafSize + 2` vertices. -/
theorem size_ofFormula_le_leafSize {n : ℕ} (F : Formula Monotone.signature n) :
    (ofFormula F).size ≤ 2 * F.leafSize + 2 := by
  have h := (ofFormulaAux_spec F).2
  rw [ofFormula]
  cases hf : ofFormulaAux F with
  | inl b => simp [const]
  | inr N => simp only [hf] at h; dsimp only at h ⊢; omega

end MonotoneSwitchingNetwork

/-- Every language in non-uniform `mNC¹` (`MonotoneNC 1`) lies in `MonotoneL` (`mL`). -/
theorem MonotoneNC_one_subset_MonotoneL : MonotoneNC 1 ⊆ MonotoneL := by
  intro L hL
  obtain ⟨c, _, _, hC⟩ := Boolean.PolylogDepth.mem_iff.1 hL
  have hpoly : PolynomiallyBounded (fun n => 2 * (2 ^ c * (n + 1) ^ c) + 2) := by fun_prop
  refine ⟨_, hpoly, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, -⟩ := hC n
  let F := C.toFormula 0
  let N := MonotoneSwitchingNetwork.ofFormula F
  refine ⟨N, fun x => ?_, ?_⟩
  · rw [MonotoneSwitchingNetwork.evalUndir_ofFormula]
    exact (hCc.toFormula 0 x)
  · have hfan : C.FanInAtMost 2 := program_fanInAtMost_two C.program
    have hFsize : F.size < 2 ^ C.depth := Circuit.size_toFormula_lt C 0 hfan le_rfl
    have hFleaf : F.leafSize ≤ (2 - 1) * F.size + 1 :=
      Formula.leafSize_le (fun op => by cases op <;> simp) F
    have hleaf_pow : F.leafSize ≤ 2 ^ C.depth := by omega
    have hdep_le : C.depth ≤ c * (Nat.log 2 n + 1) := by simpa using hCd
    have hpow_le : 2 ^ C.depth ≤ 2 ^ c * (n + 1) ^ c := by
      have h1 : 2 ^ C.depth ≤ 2 ^ (c * (Nat.log 2 n + 1)) := Nat.pow_le_pow_right (by omega) hdep_le
      have h2 : 2 ^ Nat.log 2 n ≤ n + 1 := by
        cases n with
        | zero => decide
        | succ k => exact (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)).trans (Nat.le_succ _)
      calc 2 ^ C.depth ≤ 2 ^ (c * (Nat.log 2 n + 1)) := h1
        _ = (2 ^ (Nat.log 2 n + 1)) ^ c := by rw [mul_comm, pow_mul]
        _ = (2 * 2 ^ Nat.log 2 n) ^ c := by rw [pow_succ']
        _ ≤ (2 * (n + 1)) ^ c := Nat.pow_le_pow_left (by omega) c
        _ = 2 ^ c * (n + 1) ^ c := mul_pow 2 (n + 1) c
    have hNsize : N.size ≤ 2 * F.leafSize + 2 :=
      MonotoneSwitchingNetwork.size_ofFormula_le_leafSize F
    calc N.size ≤ 2 * F.leafSize + 2 := hNsize
      _ ≤ 2 * 2 ^ C.depth + 2 := by omega
      _ ≤ 2 * (2 ^ c * (n + 1) ^ c) + 2 := by omega

private def monConst (n : ℕ) (b : Bool) : Circuit Monotone.signature n 1 :=
  Circuit.oneGate (Monotone.Op.const b) Fin.elim0

private def monOrGate : Circuit Monotone.signature 2 1 :=
  Circuit.oneGate Monotone.Op.or id

private theorem eval_balanced_monOrGate {m : ℕ} (L : List (Circuit Monotone.signature m 1))
    (x : BitString m) :
    (Circuit.balanced monOrGate (monConst m false) L).eval Monotone.interpretation x 0 = true ↔
      ∃ C ∈ L, C.eval Monotone.interpretation x 0 = true := by
  have hbal := Circuit.eval_balanced Monotone.interpretation monOrGate (monConst m false) L x
  have h0 := congrFun hbal 0
  have hhom := List.balancedFold_hom (fun f : Fin 1 → Bool => f 0)
    (op := fun a c => monOrGate.eval Monotone.interpretation (Fin.append a c))
    (op' := Bool.or)
    (e := (monConst m false).eval Monotone.interpretation x)
    (f := fun C : Circuit Monotone.signature m 1 => C.eval Monotone.interpretation x)
    (fun a c => by
      simp only [monOrGate, Circuit.eval_oneGate, Monotone.interpretation_or, id_eq]
      change (Fin.append a c (Fin.castAdd 1 0) || Fin.append a c (Fin.natAdd 1 0)) = (a 0 || c 0)
      rw [Fin.append_left, Fin.append_right])
    L
  have hind : ∀ L' : List (Circuit Monotone.signature m 1),
      L'.balancedFold Bool.or ((monConst m false).eval Monotone.interpretation x 0)
        ((fun f : Fin 1 → Bool => f 0) ∘ fun C => C.eval Monotone.interpretation x) =
      decide (∃ C ∈ L', C.eval Monotone.interpretation x 0 = true) := fun L' =>
    List.balancedFold_induction
      (op := Bool.or)
      (e := (monConst m false).eval Monotone.interpretation x 0)
      (f := (fun f : Fin 1 → Bool => f 0) ∘ fun C => C.eval Monotone.interpretation x)
      (p := fun l b => b = decide (∃ C ∈ l, C.eval Monotone.interpretation x 0 = true))
      rfl
      (fun C => by rw [Bool.eq_iff_iff]; simp)
      (fun l₁ l₂ b₁ b₂ _ _ h₁ h₂ => by
        rw [h₁, h₂, Bool.eq_iff_iff]
        simp [Bool.or_eq_true, or_and_right, exists_or])
      L'
  rw [h0, hhom, hind L, decide_eq_true_eq]

private def boolMatSquare (n : ℕ) : Circuit Monotone.signature (n * n) (n * n) :=
  Circuit.pi fun e =>
    let u := (finProdFinEquiv.symm e).1
    let v := (finProdFinEquiv.symm e).2
    Circuit.balanced monOrGate (monConst (n * n) false)
      ((List.finRange n).map fun w =>
        Circuit.oneGate (σ := Monotone.signature) Monotone.Op.and
          ![finProdFinEquiv (u, w), finProdFinEquiv (w, v)])

private theorem eval_boolMatSquare {n : ℕ} (x : BitString (n * n)) (u v : Fin n) :
    (boolMatSquare n).eval Monotone.interpretation x (finProdFinEquiv (u, v)) = true ↔
      ∃ w : Fin n, x (finProdFinEquiv (u, w)) = true ∧ x (finProdFinEquiv (w, v)) = true := by
  simp only [boolMatSquare, Circuit.eval_pi, Equiv.symm_apply_apply]
  rw [eval_balanced_monOrGate]
  constructor
  · rintro ⟨C, hC, hCtrue⟩
    rcases List.mem_map.1 hC with ⟨w, _, rfl⟩
    simp only [Circuit.eval_oneGate, Monotone.interpretation_and, Bool.and_eq_true] at hCtrue
    exact ⟨w, hCtrue⟩
  · rintro ⟨w, huw, hwv⟩
    refine ⟨Circuit.oneGate (σ := Monotone.signature) Monotone.Op.and
        ![finProdFinEquiv (u, w), finProdFinEquiv (w, v)],
      List.mem_map.2 ⟨w, List.mem_finRange w, rfl⟩, ?_⟩
    simp [Circuit.eval_oneGate, Monotone.interpretation_and, huw, hwv]

private theorem eval_iterate_boolMatSquare {n : ℕ} (R : Fin n → Fin n → Prop)
    {init : BitString (n * n)} (t : ℕ)
    (hinit : ∀ u v, init (finProdFinEquiv (u, v)) = true ↔ u = v ∨ R u v)
    (u v : Fin n) :
    ((boolMatSquare n).iterate t).eval Monotone.interpretation init (finProdFinEquiv (u, v)) =
        true ↔
      reachIn R (2 ^ t) u v := by
  induction t generalizing u v with
  | zero =>
    rw [Circuit.eval_iterate, Function.iterate_zero_apply, pow_zero, hinit u v]
    simp [reachIn]
  | succ t ih =>
    rw [Circuit.iterate, Circuit.eval_comp, eval_boolMatSquare]
    simp_rw [ih, pow_succ', two_mul, reachIn_add]

private theorem size_boolMatSquare_le (n : ℕ) :
    (boolMatSquare n).size ≤ n * n * (2 * n + 1) := by
  rw [boolMatSquare, Circuit.size_pi]
  calc ∑ e : Fin (n * n), _
      ≤ ∑ _ : Fin (n * n), (2 * n + 1) := by
        refine Finset.sum_le_sum fun e _ => ?_
        dsimp only
        let u := (finProdFinEquiv.symm e).1
        let v := (finProdFinEquiv.symm e).2
        let L := (List.finRange n).map fun w : Fin n =>
          Circuit.oneGate (σ := Monotone.signature) Monotone.Op.and
            ![finProdFinEquiv (u, w), finProdFinEquiv (w, v)]
        have hbal := Circuit.size_balanced_le monOrGate (monConst (n * n) false) L
        have hsum : (L.map Circuit.size).sum = n := by
          have h1 : L.map Circuit.size = List.replicate n 1 := by
            rw [List.eq_replicate_iff]
            refine ⟨by simp [L], fun a ha => ?_⟩
            rcases List.mem_map.1 ha with ⟨C, hC, rfl⟩
            rcases List.mem_map.1 hC with ⟨w, -, rfl⟩
            rfl
          rw [h1, List.sum_replicate, smul_eq_mul, mul_one]
        have hlen : L.length = n := by simp [L]
        have hor : monOrGate.size = 1 := rfl
        have hcon : (monConst (n * n) false).size = 1 := rfl
        change (Circuit.balanced monOrGate (monConst (n * n) false) L).size ≤ 2 * n + 1
        rw [hsum, hlen, hor, hcon] at hbal
        omega
    _ = n * n * (2 * n + 1) := by simp

private def initNetworkAdjCircuit {n : ℕ} (N : MonotoneSwitchingNetwork n) :
    Circuit Monotone.signature n (N.size * N.size) :=
  Circuit.pi fun e =>
    let u := (finProdFinEquiv.symm e).1
    let v := (finProdFinEquiv.symm e).2
    if u = v ∨ (⟨u, v, none⟩ : MonotoneSwitchingEdge N.size n) ∈ N.edges then
      monConst n true
    else
      Circuit.balanced monOrGate (monConst n false)
        (((List.finRange n).filter fun i =>
          decide ((⟨u, v, some i⟩ : MonotoneSwitchingEdge N.size n) ∈ N.edges)).map
          fun i => Circuit.wiring Monotone.signature fun _ => i)

private theorem eval_initNetworkAdjCircuit {n : ℕ} (N : MonotoneSwitchingNetwork n)
    (x : BitString n) (u v : Fin N.size) :
    (initNetworkAdjCircuit N).eval Monotone.interpretation x (finProdFinEquiv (u, v)) = true ↔
      (u = v ∨ N.dirAdj x u v) := by
  simp only [initNetworkAdjCircuit, Circuit.eval_pi, Equiv.symm_apply_apply]
  split_ifs with hconst
  · simp only [monConst, Circuit.eval_oneGate, Monotone.interpretation_const, true_iff]
    rcases hconst with rfl | hnone
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨u, v, none⟩, hnone, rfl, rfl, rfl⟩
  · have hnotnone : (⟨u, v, none⟩ : MonotoneSwitchingEdge N.size n) ∉ N.edges :=
      fun h => hconst (Or.inr h)
    have hneq : u ≠ v := fun h => hconst (Or.inl h)
    let L := ((List.finRange n).filter fun i =>
      decide ((⟨u, v, some i⟩ : MonotoneSwitchingEdge N.size n) ∈ N.edges)).map
      fun i : Fin n => (Circuit.wiring Monotone.signature fun _ : Fin 1 => i)
    change (Circuit.balanced monOrGate (monConst n false) L).eval
      Monotone.interpretation x 0 = true ↔ u = v ∨ N.dirAdj x u v
    rw [eval_balanced_monOrGate]
    constructor
    · rintro ⟨C, hC, hCtrue⟩
      rcases List.mem_map.1 hC with ⟨i, hi, rfl⟩
      rw [List.mem_filter] at hi
      have hemem : (⟨u, v, some i⟩ : MonotoneSwitchingEdge N.size n) ∈ N.edges := by
        simpa using hi.2
      have hxi : x i = true := by simpa using hCtrue
      exact Or.inr ⟨⟨u, v, some i⟩, hemem, rfl, rfl, by simpa [MonotoneSwitchingEdge.active]⟩
    · rintro (huv | ⟨⟨src, dst, lab⟩, hemem, rfl, rfl, ha⟩)
      · exact absurd huv hneq
      · cases lab with
        | none => exact absurd hemem hnotnone
        | some i =>
          refine ⟨Circuit.wiring Monotone.signature fun _ => i, List.mem_map.2 ⟨i, ?_, rfl⟩, ?_⟩
          · rw [List.mem_filter]
            exact ⟨List.mem_finRange i, decide_eq_true hemem⟩
          · simpa [MonotoneSwitchingEdge.active] using ha

private theorem size_initNetworkAdjCircuit_le {n : ℕ} (N : MonotoneSwitchingNetwork n) :
    (initNetworkAdjCircuit N).size ≤ N.size * N.size * (n + 1) := by
  rw [initNetworkAdjCircuit, Circuit.size_pi]
  calc ∑ e : Fin (N.size * N.size), _
      ≤ ∑ _ : Fin (N.size * N.size), (n + 1) := by
        refine Finset.sum_le_sum fun e _ => ?_
        dsimp only
        split_ifs
        · simp only [monConst, Circuit.size_oneGate]; omega
        · let L := ((List.finRange n).filter fun i =>
            decide ((⟨(finProdFinEquiv.symm e).1, (finProdFinEquiv.symm e).2, some i⟩ :
              MonotoneSwitchingEdge N.size n) ∈ N.edges)).map
            fun i : Fin n => (Circuit.wiring Monotone.signature fun _ : Fin 1 => i)
          have hbal := Circuit.size_balanced_le monOrGate (monConst n false) L
          have hsum : (L.map Circuit.size).sum = 0 := by
            have h0 : L.map Circuit.size =
                List.replicate L.length 0 := by
              rw [List.eq_replicate_iff]
              refine ⟨List.length_map _, fun a ha => ?_⟩
              rcases List.mem_map.1 ha with ⟨C, hC, rfl⟩
              rcases List.mem_map.1 hC with ⟨i, -, rfl⟩
              rfl
            rw [h0, List.sum_replicate, smul_eq_mul, mul_zero]
          have hlen : L.length ≤ n := by
            dsimp only [L]
            rw [List.length_map]
            exact (List.length_filter_le _ _).trans (by simp)
          have hor : monOrGate.size = 1 := rfl
          have hcon : (monConst n false).size = 1 := rfl
          change (Circuit.balanced monOrGate (monConst n false) L).size ≤ n + 1
          rw [hsum, hor, hcon] at hbal
          omega
    _ = N.size * N.size * (n + 1) := by simp

private def networkToCircuit {n : ℕ} (N : MonotoneSwitchingNetwork n) :
    Circuit Monotone.signature n 1 :=
  (Circuit.wiring Monotone.signature fun _ => finProdFinEquiv (N.start, N.target)).comp
    (((boolMatSquare N.size).iterate (Nat.clog 2 N.size)).comp (initNetworkAdjCircuit N))

private theorem computes_networkToCircuit {n : ℕ} (N : MonotoneSwitchingNetwork n) :
    (networkToCircuit N).Computes Monotone.interpretation (single N.evalDir) := by
  intro x
  funext j
  fin_cases j
  simp only [networkToCircuit, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply, single]
  rw [Bool.eq_iff_iff, MonotoneSwitchingNetwork.evalDir_eq_true]
  rw [eval_iterate_boolMatSquare (N.dirAdj x) _ (eval_initNetworkAdjCircuit N x)]
  refine ⟨reachIn_imp_reflTransGen, fun h => ?_⟩
  obtain ⟨k, hk, hreach⟩ := reachIn_iff_reflTransGen.1 h
  exact reachIn_mono ((hk.trans_eq (Fintype.card_fin N.size)).trans
    (Nat.le_pow_clog (by decide) N.size)) hreach

/-- Every `MonotoneNL` language lies in `MonotonePPoly` (`mNL ⊆ mP/poly`). -/
theorem MonotoneNL_subset_MonotonePPoly : MonotoneNL ⊆ MonotonePPoly := by
  rintro L ⟨s, hs, hN⟩
  have hpoly : PolynomiallyBounded
      (fun n => s n * s n * (n + 1) + s n * (s n * s n * (2 * s n + 1))) := by fun_prop
  refine ⟨_, hpoly, fun n => ?_⟩
  obtain ⟨N, hNc, hNs⟩ := hN n
  refine ⟨networkToCircuit N, fun x => (computes_networkToCircuit N x).trans ?_, ?_⟩
  · funext j; fin_cases j; simp [single, hNc x]
  · simp only [networkToCircuit, Circuit.size_comp, Circuit.size_iterate]
    have hw : (Circuit.wiring Monotone.signature fun _ : Fin 1 =>
        finProdFinEquiv (N.start, N.target)).size = 0 := rfl
    have hinit := size_initNetworkAdjCircuit_le N
    have hsq := size_boolMatSquare_le N.size
    have hclog : Nat.clog 2 N.size ≤ N.size :=
      (Nat.clog_le_iff_le_pow (by decide)).2 Nat.lt_two_pow_self.le
    have hiter : Nat.clog 2 N.size * (boolMatSquare N.size).size ≤
        N.size * (N.size * N.size * (2 * N.size + 1)) :=
      Nat.mul_le_mul hclog hsq
    have hmono1 : N.size * N.size * (n + 1) ≤ s n * s n * (n + 1) := by gcongr
    have hmono2 : N.size * (N.size * N.size * (2 * N.size + 1)) ≤
        s n * (s n * s n * (2 * s n + 1)) := by gcongr
    omega

/-! ### Part 3: Bounded-distance directed connectivity and `mNL` upper bound -/

/-- Directed adjacency encoded by an `n × n` adjacency-matrix bitstring `x : BitString (n * n)`. -/
@[expose] def dirAdj {n : ℕ} (x : BitString (n * n)) (u v : Fin n) : Prop :=
  x (finProdFinEquiv (u, v)) = true

/-- Directed `s-t` connectivity on `n` vertices (`0` to `n - 1`) over `n × n` adjacency-matrix
inputs (`false` when `n = 0`). -/
@[expose] def dirStConnectivity (n : ℕ) : BooleanFunction (n * n) :=
  fun x => if hn : 0 < n then
    letI : DecidableRel (dirAdj x) :=
      fun u v => inferInstanceAs (Decidable (x (finProdFinEquiv (u, v)) = true))
    decide (reachIn (dirAdj x) n ⟨0, hn⟩ ⟨n - 1, by omega⟩)
  else false

/-- `dirStConnectivity n x = true` iff vertex `0` reaches vertex `n - 1` in `dirAdj x`. -/
theorem dirStConnectivity_eq_true {n : ℕ} (hn : 0 < n) (x : BitString (n * n)) :
    dirStConnectivity n x = true ↔
      Relation.ReflTransGen (dirAdj x) ⟨0, hn⟩ ⟨n - 1, by omega⟩ := by
  simp only [dirStConnectivity, hn, ↓reduceDIte, decide_eq_true_eq, reachIn_iff_reflTransGen]
  exact ⟨fun h => ⟨n, (Fintype.card_fin n).symm.le, h⟩,
    fun ⟨_, hk, h⟩ => reachIn_mono (hk.trans_eq (Fintype.card_fin n)) h⟩

@[simp] private theorem dirStConnectivity_zero (x : BitString (0 * 0)) :
    dirStConnectivity 0 x = false := rfl

/-- **`k`-step directed `s-t` connectivity**: `true` iff vertex `0` reaches vertex `n - 1` along
`dirAdj x` in at most `k` steps (`false` when `n = 0`). -/
@[expose] def dirDistStConnectivity (n k : ℕ) : BooleanFunction (n * n) :=
  fun x => if hn : 0 < n then
    letI : DecidableRel (dirAdj x) :=
      fun u v => inferInstanceAs (Decidable (x (finProdFinEquiv (u, v)) = true))
    decide (reachIn (dirAdj x) k ⟨0, hn⟩ ⟨n - 1, by omega⟩)
  else false

/-- For `0 < n`, `dirDistStConnectivity n k x = true` iff vertex `0` reaches `n - 1` in at most `k`
directed steps. -/
theorem dirDistStConnectivity_eq_true {n k : ℕ} (hn : 0 < n) (x : BitString (n * n)) :
    dirDistStConnectivity n k x = true ↔ reachIn (dirAdj x) k ⟨0, hn⟩ ⟨n - 1, by omega⟩ := by
  simp [dirDistStConnectivity, hn]

/-- Bounded-distance directed `s-t` connectivity is monotone in the adjacency-matrix bits. -/
theorem monotone_dirDistStConnectivity (n k : ℕ) : Monotone (dirDistStConnectivity n k) := by
  intro x y hxy
  by_cases hn : 0 < n
  · rw [Bool.le_iff_imp, dirDistStConnectivity_eq_true hn, dirDistStConnectivity_eq_true hn]
    exact reachIn_monotone_rel fun u v huv =>
      Bool.eq_true_of_true_le (huv ▸ hxy (finProdFinEquiv (u, v)))
  · simp [dirDistStConnectivity, hn]

/-- `k`-step directed `s-t` connectivity implies unrestricted directed `s-t` connectivity. -/
theorem dirDistStConnectivity_imp_dirStConnectivity {n k : ℕ} {x : BitString (n * n)}
    (h : dirDistStConnectivity n k x = true) : dirStConnectivity n x = true := by
  by_cases hn : 0 < n
  · rw [dirStConnectivity_eq_true hn]
    exact reachIn_imp_reflTransGen ((dirDistStConnectivity_eq_true hn x).1 h)
  · simp [dirDistStConnectivity, hn] at h

/-- On `N` vertices, `N`-step directed `s-t` connectivity coincides with unrestricted directed `s-t`
connectivity. -/
theorem dirDistStConnectivity_self (N : ℕ) :
    dirDistStConnectivity N N = dirStConnectivity N := by
  funext x
  rw [Bool.eq_iff_iff]
  by_cases hn : 0 < N
  · rw [dirDistStConnectivity_eq_true hn, dirStConnectivity_eq_true hn,
      reachIn_iff_reflTransGen]
    exact ⟨fun h => ⟨N, (Fintype.card_fin N).symm.le, h⟩,
      fun ⟨_, hk, h⟩ => reachIn_mono (hk.trans_eq (Fintype.card_fin N)) h⟩
  · have hn0 : N = 0 := by omega
    subst hn0
    simp [dirDistStConnectivity]

/-- **Explicit `O(n)`-vertex directed monotone switching network for `dirStConnectivity n`**:
the complete `n`-vertex directed graph with contact `(u, v)` on each arc `(u, v)`. -/
@[expose] def dirStConnSwitchingNetwork (n : ℕ) : MonotoneSwitchingNetwork (n * n) :=
  if hn : 0 < n then
    { size := n
      start := ⟨0, hn⟩
      target := ⟨n - 1, by omega⟩
      edges := (List.finRange n).flatMap fun u =>
        (List.finRange n).map fun v => ⟨u, v, some (finProdFinEquiv (u, v))⟩ }
  else
    MonotoneSwitchingNetwork.const (n * n) false

/-- `dirStConnSwitchingNetwork n` has at most `n + 2` vertices. -/
theorem size_dirStConnSwitchingNetwork_le (n : ℕ) :
    (dirStConnSwitchingNetwork n).size ≤ n + 2 := by
  unfold dirStConnSwitchingNetwork
  split_ifs
  · dsimp only; omega
  · simp [MonotoneSwitchingNetwork.const]

/-- `dirStConnSwitchingNetwork n` computes `dirStConnectivity n` as a directed switching network. -/
theorem computes_dirStConnSwitchingNetwork (n : ℕ) :
    (dirStConnSwitchingNetwork n).DirComputes (dirStConnectivity n) := by
  intro x
  rw [Bool.eq_iff_iff]
  by_cases hn : 0 < n
  · let N : MonotoneSwitchingNetwork (n * n) :=
      { size := n
        start := ⟨0, hn⟩
        target := ⟨n - 1, by omega⟩
        edges := (List.finRange n).flatMap fun u =>
          (List.finRange n).map fun v => ⟨u, v, some (finProdFinEquiv (u, v))⟩ }
    have hN : dirStConnSwitchingNetwork n = N := by
      simp [dirStConnSwitchingNetwork, N, hn]
    rw [hN, MonotoneSwitchingNetwork.evalDir_eq_true, dirStConnectivity_eq_true hn]
    have hadj : ∀ u v : Fin n, N.dirAdj x u v ↔ dirAdj x u v := by
      intro u v
      dsimp only [MonotoneSwitchingNetwork.dirAdj, N]
      constructor
      · rintro ⟨e, he, rfl, rfl, ha⟩
        rw [List.mem_flatMap] at he
        rcases he with ⟨a, _, he⟩
        rw [List.mem_map] at he
        rcases he with ⟨b, _, rfl⟩
        simpa [MonotoneSwitchingEdge.active, dirAdj] using ha
      · intro h
        refine ⟨⟨u, v, some (finProdFinEquiv (u, v))⟩, ?_, rfl, rfl, ?_⟩
        · rw [List.mem_flatMap]
          exact ⟨u, List.mem_finRange u, List.mem_map.2 ⟨v, List.mem_finRange v, rfl⟩⟩
        · simpa [MonotoneSwitchingEdge.active, dirAdj] using h
    exact ⟨fun h => Relation.ReflTransGen.mono (fun u v hh => (hadj u v).1 hh) _ _ h,
      fun h => Relation.ReflTransGen.mono (fun u v hh => (hadj u v).2 hh) _ _ h⟩
  · have hn0 : n = 0 := by omega
    subst hn0
    simp only [dirStConnSwitchingNetwork, lt_self_iff_false, ↓reduceDIte,
      dirStConnectivity_zero, Bool.false_eq_true, iff_false,
      MonotoneSwitchingNetwork.evalDir_eq_true]
    intro h
    have h01 : (MonotoneSwitchingNetwork.const (0 * 0) false).start ≠
        (MonotoneSwitchingNetwork.const (0 * 0) false).target := by
      simp [MonotoneSwitchingNetwork.const]
    rcases h.cases_head with h01' | ⟨w, ⟨e, he, _⟩, _⟩
    · exact absurd h01' h01
    · simp only [MonotoneSwitchingNetwork.const] at he
      cases he

private theorem dirStConnectivity_congr {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : BitString (m₁ * m₁)) :
    dirStConnectivity m₂ (x ∘ Fin.cast (by subst h; rfl)) = dirStConnectivity m₁ x := by
  subst h; rfl

/-- Bit-level directed `s-t` connectivity language: on square input lengths `len = m * m` (`m > 0`),
decides `dirStConnectivity m`; returns `false` on all other input lengths. -/
@[expose] noncomputable def dirStConnBitsLang : Language Bool :=
  Language.ofSlices fun len =>
    if h : 0 < Nat.sqrt len ∧ Nat.sqrt len * Nat.sqrt len = len then
      fun x => dirStConnectivity (Nat.sqrt len) (x ∘ Fin.cast h.2)
    else
      fun _ => false

/-- On every square input length `m * m`, including zero, the slice is `dirStConnectivity m`. -/
theorem slice_dirStConnBitsLang_sq {m : ℕ} :
    dirStConnBitsLang.slice (m * m) = dirStConnectivity m := by
  by_cases hm : 0 < m
  · rw [dirStConnBitsLang, Language.slice_ofSlices]
    have hs : Nat.sqrt (m * m) = m := Nat.sqrt_eq m
    have hcond : 0 < Nat.sqrt (m * m) ∧ Nat.sqrt (m * m) * Nat.sqrt (m * m) = m * m := by
      rw [hs]; exact ⟨hm, rfl⟩
    simp only [hcond]
    funext x
    exact dirStConnectivity_congr hs.symm x
  · have hm0 : m = 0 := by omega
    subst m
    rw [dirStConnBitsLang, Language.slice_ofSlices]
    funext x
    simp [dirStConnectivity_zero]

/-- **`dirStConnBitsLang ∈ MonotoneNL`**: directed `s-t` connectivity has polynomial-size (`O(n)`)
directed monotone switching networks. -/
theorem dirStConnBitsLang_mem_MonotoneNL : dirStConnBitsLang ∈ MonotoneNL := by
  refine ⟨fun len => len + 2, by fun_prop, fun len => ?_⟩
  by_cases h : 0 < Nat.sqrt len ∧ Nat.sqrt len * Nat.sqrt len = len
  · set m := Nat.sqrt len
    let N₀ := dirStConnSwitchingNetwork m
    let N₁ : MonotoneSwitchingNetwork len :=
      { size := N₀.size
        start := N₀.start
        target := N₀.target
        edges := N₀.edges.map fun e => ⟨e.src, e.dst, e.label.map (Fin.cast h.2)⟩ }
    refine ⟨N₁, fun x => ?_, ?_⟩
    · have hslice : dirStConnBitsLang.slice len x = dirStConnectivity m (x ∘ Fin.cast h.2) := by
        rw [dirStConnBitsLang, Language.slice_ofSlices]
        split_ifs with hc
        · rfl
        · exact absurd h hc
      rw [hslice, ← computes_dirStConnSwitchingNetwork m (x ∘ Fin.cast h.2)]
      rw [Bool.eq_iff_iff, MonotoneSwitchingNetwork.evalDir_eq_true,
        MonotoneSwitchingNetwork.evalDir_eq_true]
      have hadj : ∀ u v, N₁.dirAdj x u v ↔ N₀.dirAdj (x ∘ Fin.cast h.2) u v := by
        intro u v
        dsimp only [MonotoneSwitchingNetwork.dirAdj, N₁]
        constructor
        · rintro ⟨e, he, rfl, rfl, ha⟩
          rw [List.mem_map] at he
          rcases he with ⟨e₀, he₀, rfl⟩
          refine ⟨e₀, he₀, rfl, rfl, ?_⟩
          cases hlab : e₀.label with
          | none => simp [MonotoneSwitchingEdge.active, hlab]
          | some _ => simpa [MonotoneSwitchingEdge.active, hlab] using ha
        · rintro ⟨e₀, he₀, rfl, rfl, ha⟩
          refine ⟨⟨e₀.src, e₀.dst, e₀.label.map (Fin.cast h.2)⟩,
            List.mem_map.2 ⟨e₀, he₀, rfl⟩, rfl, rfl, ?_⟩
          cases hlab : e₀.label with
          | none => simp [MonotoneSwitchingEdge.active]
          | some _ => simpa [MonotoneSwitchingEdge.active, hlab] using ha
      exact ⟨fun hh => Relation.ReflTransGen.mono (fun u v h => (hadj u v).1 h) _ _ hh,
        fun hh => Relation.ReflTransGen.mono (fun u v h => (hadj u v).2 h) _ _ hh⟩
    · have hs : N₀.size ≤ m + 2 := size_dirStConnSwitchingNetwork_le m
      have hml : m ≤ len := Nat.sqrt_le_self len
      change N₀.size ≤ len + 2
      omega
  · refine ⟨MonotoneSwitchingNetwork.const len false, fun x => ?_, ?_⟩
    · have hslice : dirStConnBitsLang.slice len x = false := by
        dsimp only [dirStConnBitsLang]
        rw [Language.slice_ofSlices]
        exact congrFun (dite_eq_right_of_eq_false (eq_false h)) x
      rw [hslice, Bool.eq_false_iff, ne_eq, MonotoneSwitchingNetwork.evalDir_eq_true]
      intro hh
      have h01 : (MonotoneSwitchingNetwork.const len false).start ≠
          (MonotoneSwitchingNetwork.const len false).target := by
        simp [MonotoneSwitchingNetwork.const]
      rcases hh.cases_head with h01' | ⟨w, ⟨e, he, _⟩, _⟩
      · exact absurd h01' h01
      · simp only [MonotoneSwitchingNetwork.const] at he
        cases he
    · simp [MonotoneSwitchingNetwork.const]

/-! ### Part 4: Original recursive truncated dual witness inspired by [Potechin2017] -/

private def nDual (r : ℕ) : ℕ := 2 ^ (r + 2) - 2

private theorem nDual_succ (r : ℕ) : nDual (r + 1) = 2 * nDual r + 2 := by
  simp only [nDual]
  have h1 : 4 ≤ 2 ^ (r + 2) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ (r + 1 + 2) = 2 * 2 ^ (r + 2) := by rw [pow_succ']
  omega

private theorem two_le_nDual (r : ℕ) : 2 ≤ nDual r := by
  simp only [nDual]
  have h1 : 4 ≤ 2 ^ (r + 2) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private def dualSL (m : ℕ) (S : Finset ℕ) : Finset ℕ := S.filter (· < m)

private def dualSR (m : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (S.filter (m + 2 ≤ ·)).image (· - (m + 2))

/-- Original explicit recursive Fourier coefficient table for a degree-`(r + 2)` truncated dual
witness on `nDual r = 2 ^ (r + 2) - 2` internal cut variables (not taken verbatim from
[Potechin2017] or [ChanPotechin2014]). At `r = 0` (`nDual 0 = 2`), the coefficients
`(1, 1, -1, 3)` match the sign-adjusted two-vertex base coefficients of [Potechin2017]
(arXiv:0911.0664v7, Example 3.36, preprint p. 39:24); for `r + 1`, the midpoint recursion over
`SL`, `SR`, and `m, m + 1` maintains cutoff degree `#S ≤ r + 2` and the edge-invariance
orthogonality analogous to [Potechin2017] (Lemma 5.7 and Definition 5.8, preprint pp.
39:29--39:30). -/
private def dualCoeff : ℕ → Finset ℕ → ℤ
  | 0, S =>
    if S = ∅ then 1
    else if S = {0} then 1
    else if S = {1} then -1
    else if S = {0, 1} then 3
    else 0
  | r + 1, S =>
    let m := nDual r
    if S ⊆ range (2 * m + 2) ∧ #S ≤ r + 3 then
      let SL := dualSL m S
      let SR := dualSR m S
      let s1 : ℤ := if m ∈ S then -1 else 1
      let s2 : ℤ := if m + 1 ∈ S then -1 else 1
      dualCoeff r SR - s1 * dualCoeff r SL * dualCoeff r SR +
        s1 * s2 * (-1 : ℤ) ^ #SR * dualCoeff r SL
    else 0

private theorem dualCoeff_empty (r : ℕ) : dualCoeff r ∅ = 1 := by
  induction r with
  | zero => simp [dualCoeff]
  | succ r ih =>
    simp only [dualCoeff, empty_subset, card_empty, Nat.zero_le, and_self, ↓reduceIte,
      dualSL, dualSR, filter_empty, image_empty, notMem_empty, pow_zero, mul_one, ih]
    ring

private theorem dualCoeff_card_le (r : ℕ) {S : Finset ℕ} (h : dualCoeff r S ≠ 0) :
    #S ≤ r + 2 := by
  cases r with
  | zero =>
    simp only [dualCoeff] at h
    split_ifs at h with h1 h2 h3 h4
    · subst h1; simp
    · subst h2; simp
    · subst h3; simp
    · subst h4; decide
    · exact absurd rfl h
  | succ r =>
    by_cases hcond : S ⊆ range (2 * nDual r + 2) ∧ #S ≤ r + 3
    · exact hcond.2
    · simp only [dualCoeff, hcond, ↓reduceIte] at h
      exact absurd rfl h

private theorem dualSplit_card {m : ℕ} {S : Finset ℕ} (hS : S ⊆ range (2 * m + 2)) :
    #S = #(dualSL m S) + #(dualSR m S) +
      (if m ∈ S then 1 else 0) + (if m + 1 ∈ S then 1 else 0) := by
  have hinj : Set.InjOn (· - (m + 2)) (S.filter (m + 2 ≤ ·) : Set ℕ) := by
    intro a ha b hb hab
    simp only [mem_coe, mem_filter] at ha hb
    dsimp only at hab
    omega
  rw [dualSL, dualSR, card_image_of_injOn hinj]
  have hpart : S = S.filter (· < m) ∪ S.filter (m + 2 ≤ ·) ∪
      (if m ∈ S then {m} else ∅) ∪ (if m + 1 ∈ S then {m + 1} else ∅) := by
    ext x
    simp only [mem_union, mem_filter]
    constructor
    · intro hx
      have hxr : x < 2 * m + 2 := mem_range.1 (hS hx)
      rcases lt_trichotomy x m with h1 | rfl | h2
      · exact Or.inl (Or.inl (Or.inl ⟨hx, h1⟩))
      · exact Or.inl (Or.inr (by simp [hx]))
      · by_cases hx1 : x = m + 1
        · subst hx1; exact Or.inr (by simp [hx])
        · exact Or.inl (Or.inl (Or.inr ⟨hx, by omega⟩))
    · rintro (((⟨hx, _⟩ | ⟨hx, _⟩) | hx) | hx)
      · exact hx
      · exact hx
      · by_cases hm : m ∈ S <;> simp_all
      · by_cases hm1 : m + 1 ∈ S <;> simp_all
  have h1 : Disjoint (S.filter (· < m)) (S.filter (m + 2 ≤ ·)) :=
    disjoint_filter.2 fun x _ h1 h2 => by omega
  have h2 : Disjoint (S.filter (· < m) ∪ S.filter (m + 2 ≤ ·)) (if m ∈ S then {m} else ∅) := by
    refine disjoint_left.2 fun x hx hxm => ?_
    simp only [mem_union, mem_filter] at hx
    by_cases hm : m ∈ S
    · simp only [hm, ↓reduceIte, mem_singleton] at hxm; subst hxm; omega
    · simp only [hm, ↓reduceIte] at hxm; exact notMem_empty x hxm
  have h3 : Disjoint (S.filter (· < m) ∪ S.filter (m + 2 ≤ ·) ∪ if m ∈ S then {m} else ∅)
      (if m + 1 ∈ S then {m + 1} else ∅) := by
    refine disjoint_left.2 fun x hx hxm1 => ?_
    simp only [mem_union, mem_filter] at hx
    by_cases hm1 : m + 1 ∈ S
    · simp only [hm1, ↓reduceIte, mem_singleton] at hxm1
      subst hxm1
      rcases hx with (⟨_, _⟩ | ⟨_, _⟩) | hx'
      · omega
      · omega
      · by_cases hm : m ∈ S
        · simp only [hm, ↓reduceIte, mem_singleton] at hx'; omega
        · simp only [hm, ↓reduceIte] at hx'; exact notMem_empty _ hx'
    · simp only [hm1, ↓reduceIte] at hxm1; exact notMem_empty _ hxm1
  conv_lhs => rw [hpart]
  rw [card_union_of_disjoint h3, card_union_of_disjoint h2, card_union_of_disjoint h1]
  have hc1 : #(if m ∈ S then {m} else ∅) = if m ∈ S then 1 else 0 := by split_ifs <;> simp
  have hc2 : #(if m + 1 ∈ S then {m + 1} else ∅) = if m + 1 ∈ S then 1 else 0 := by
    split_ifs <;> simp
  rw [hc1, hc2]

private theorem dualSL_subset {m : ℕ} (S : Finset ℕ) : dualSL m S ⊆ range m := by
  intro x hx
  exact mem_range.2 (mem_filter.1 hx).2

private theorem dualSR_subset {m : ℕ} {S : Finset ℕ} (hS : S ⊆ range (2 * m + 2)) :
    dualSR m S ⊆ range m := by
  intro x hx
  rcases mem_image.1 hx with ⟨y, hy, rfl⟩
  have hy1 := (mem_filter.1 hy).1
  have hy2 := (mem_filter.1 hy).2
  have hyr := mem_range.1 (hS hy1)
  exact mem_range.2 (by omega)

private theorem dualSL_insert_lt {m v : ℕ} (hv : v < m) (U : Finset ℕ) :
    dualSL m (insert v U) = insert v (dualSL m U) := by
  ext x; simp only [dualSL, mem_filter, mem_insert]; constructor <;> rintro _ <;> aesop

private theorem dualSL_insert_ge {m v : ℕ} (hv : m ≤ v) (U : Finset ℕ) :
    dualSL m (insert v U) = dualSL m U := by
  ext x; simp only [dualSL, mem_filter, mem_insert]; constructor
  · rintro ⟨rfl | hx, hxm⟩ <;> [omega; exact ⟨hx, hxm⟩]
  · rintro ⟨hx, hxm⟩; exact ⟨Or.inr hx, hxm⟩

private theorem dualSR_insert_ge {m v : ℕ} (hv : m + 2 ≤ v) (U : Finset ℕ) :
    dualSR m (insert v U) = insert (v - (m + 2)) (dualSR m U) := by
  ext x; simp only [dualSR, mem_image, mem_filter, mem_insert]
  constructor
  · rintro ⟨y, ⟨rfl | hy, hym⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, ⟨hy, hym⟩, rfl⟩
  · rintro (rfl | ⟨y, ⟨hy, hym⟩, rfl⟩)
    · exact ⟨v, ⟨Or.inl rfl, hv⟩, rfl⟩
    · exact ⟨y, ⟨Or.inr hy, hym⟩, rfl⟩

private theorem dualSR_insert_lt {m v : ℕ} (hv : v < m + 2) (U : Finset ℕ) :
    dualSR m (insert v U) = dualSR m U := by
  ext x; simp only [dualSR, mem_image, mem_filter, mem_insert]
  constructor
  · rintro ⟨y, ⟨rfl | hy, hym⟩, rfl⟩ <;> [omega; exact ⟨y, ⟨hy, hym⟩, rfl⟩]
  · rintro ⟨y, ⟨hy, hym⟩, rfl⟩; exact ⟨y, ⟨Or.inr hy, hym⟩, rfl⟩

private theorem mem_insert_ne {v k : ℕ} {U : Finset ℕ} (h : k ≠ v) :
    (k ∈ insert v U) ↔ (k ∈ U) := by
  simp [h]

private theorem dualCoeff_succ_apply (r : ℕ) {S : Finset ℕ}
    (hsub : S ⊆ range (nDual (r + 1))) (hcard : #S ≤ r + 3) :
    dualCoeff (r + 1) S =
      dualCoeff r (dualSR (nDual r) S) -
      (if nDual r ∈ S then (-1 : ℤ) else 1) *
        dualCoeff r (dualSL (nDual r) S) *
        dualCoeff r (dualSR (nDual r) S) +
      (if nDual r ∈ S then (-1 : ℤ) else 1) * (if nDual r + 1 ∈ S then (-1 : ℤ) else 1) *
        (-1 : ℤ) ^ #(dualSR (nDual r) S) *
        dualCoeff r (dualSL (nDual r) S) := by
  rw [nDual_succ] at hsub
  simp only [dualCoeff, ite_eq_left_iff]
  intro hno
  exact absurd ⟨hsub, hcard⟩ hno

private theorem notMem_dualSR_of_notMem {m j : ℕ} {U : Finset ℕ} (h : m + 2 + j ∉ U) :
    j ∉ dualSR m U := by
  intro hj
  rcases mem_image.1 hj with ⟨y, hy, hyq⟩
  have hy2 := (mem_filter.1 hy).2
  have : y = m + 2 + j := by omega
  exact h (this ▸ (mem_filter.1 hy).1)

private theorem dualSplit_empty_of_ge {m r : ℕ} {U : Finset ℕ}
    (hU : U ⊆ range (2 * m + 2)) (hcard : #U ≤ r + 1) :
    (#(dualSL m U) ≥ r + 1 → dualSR m U = ∅ ∧ m ∉ U ∧ m + 1 ∉ U) ∧
    (#(dualSR m U) ≥ r + 1 → dualSL m U = ∅ ∧ m ∉ U ∧ m + 1 ∉ U) := by
  have hsplit := dualSplit_card hU
  have hnot (h : #(dualSL m U) + #(dualSR m U) ≥ r + 1) : m ∉ U ∧ m + 1 ∉ U := by
    refine ⟨fun hm => ?_, fun hm1 => ?_⟩
    · simp only [hm, ↓reduceIte] at hsplit
      omega
    · simp only [hm1, ↓reduceIte] at hsplit
      omega
  exact ⟨fun hge => ⟨card_eq_zero.1 (by omega), hnot (by omega)⟩,
    fun hge => ⟨card_eq_zero.1 (by omega), hnot (by omega)⟩⟩

private theorem dualCoeff_succ_mid_unfold (r i : ℕ) {U : Finset ℕ}
    (hi2 : i < nDual (r + 1)) (hU : U ⊆ range (nDual (r + 1))) (hcard : #U ≤ r + 1) :
    dualCoeff (r + 1) U + dualCoeff (r + 1) (insert (i - 1) U) -
      dualCoeff (r + 1) (insert i U) - dualCoeff (r + 1) (insert (i - 1) (insert i U)) =
    let f (S : Finset ℕ) : ℤ :=
      dualCoeff r (dualSR (nDual r) S) -
      (if nDual r ∈ S then (-1 : ℤ) else 1) *
        dualCoeff r (dualSL (nDual r) S) * dualCoeff r (dualSR (nDual r) S) +
      (if nDual r ∈ S then (-1 : ℤ) else 1) * (if nDual r + 1 ∈ S then (-1 : ℤ) else 1) *
        (-1 : ℤ) ^ #(dualSR (nDual r) S) * dualCoeff r (dualSL (nDual r) S)
    f U + f (insert (i - 1) U) - f (insert i U) - f (insert (i - 1) (insert i U)) := by
  have hn_eq : nDual (r + 1) = 2 * nDual r + 2 := nDual_succ r
  have hU' : U ⊆ range (2 * nDual r + 2) := hn_eq ▸ hU
  have hi2' : i < 2 * nDual r + 2 := hn_eq ▸ hi2
  have hSub1 : insert (i - 1) U ⊆ range (2 * nDual r + 2) :=
    insert_subset (mem_range.2 (by omega)) hU'
  have hSub2 : insert i U ⊆ range (2 * nDual r + 2) :=
    insert_subset (mem_range.2 (by omega)) hU'
  have hSub12 : insert (i - 1) (insert i U) ⊆ range (2 * nDual r + 2) :=
    insert_subset (mem_range.2 (by omega)) hSub2
  have hC1 : #(insert (i - 1) U) ≤ r + 3 := (card_insert_le _ _).trans (by omega)
  have hC2 : #(insert i U) ≤ r + 3 := (card_insert_le _ _).trans (by omega)
  have hC12 : #(insert (i - 1) (insert i U)) ≤ r + 3 :=
    (card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ hcard)))
  rw [dualCoeff_succ_apply r hU (by omega), dualCoeff_succ_apply r (hn_eq ▸ hSub1) hC1,
    dualCoeff_succ_apply r (hn_eq ▸ hSub2) hC2, dualCoeff_succ_apply r (hn_eq ▸ hSub12) hC12]

private theorem dualCoeff_left_factor_zero {r : ℕ} {U : Finset ℕ} {a b : ℤ}
    (hU : U ⊆ range (2 * nDual r + 2)) (hcard : #U ≤ r + 1)
    (hlt : #(dualSL (nDual r) U) < r + 1 → a = 0)
    (hge_eq : dualSR (nDual r) U = ∅ → nDual r ∉ U → nDual r + 1 ∉ U → b = 0)
    (hlin : b = (-(if nDual r ∈ U then (-1 : ℤ) else 1) * dualCoeff r (dualSR (nDual r) U) +
      (if nDual r ∈ U then (-1 : ℤ) else 1) * (if nDual r + 1 ∈ U then (-1 : ℤ) else 1) *
        (-1 : ℤ) ^ #(dualSR (nDual r) U)) * a) : b = 0 := by
  rcases Nat.lt_or_ge #(dualSL (nDual r) U) (r + 1) with h | h
  · rw [hlin, hlt h, mul_zero]
  · obtain ⟨hSR0, hmU, hm1U⟩ := (dualSplit_empty_of_ge hU hcard).1 h
    exact hge_eq hSR0 hmU hm1U

private theorem dualCoeff_orthog_left_step (r : ℕ)
    (ihL : ∀ U ⊆ range (nDual r), 0 ∉ U → #U ≤ r →
      dualCoeff r U - dualCoeff r (insert 0 U) = 0)
    {U : Finset ℕ} (hU : U ⊆ range (nDual (r + 1))) (h0U : 0 ∉ U) (hcard : #U ≤ r + 1) :
    dualCoeff (r + 1) U - dualCoeff (r + 1) (insert 0 U) = 0 := by
  have hm2 : 2 ≤ nDual r := two_le_nDual r
  have hn_eq : nDual (r + 1) = 2 * nDual r + 2 := nDual_succ r
  have hU' : U ⊆ range (2 * nDual r + 2) := hn_eq ▸ hU
  have h0sub : insert 0 U ⊆ range (2 * nDual r + 2) :=
    insert_subset (mem_range.2 (by omega)) hU'
  have h0card : #(insert 0 U) ≤ r + 3 := (card_insert_le _ _).trans (by omega)
  rw [dualCoeff_succ_apply r hU (by omega), dualCoeff_succ_apply r (hn_eq ▸ h0sub) h0card]
  have h0L : 0 ∉ dualSL (nDual r) U := fun h => h0U (mem_filter.1 h).1
  rw [dualSL_insert_lt (by omega), dualSR_insert_lt (by omega)]
  simp only [mem_insert_ne (by omega : nDual r ≠ 0), mem_insert_ne (by omega : nDual r + 1 ≠ 0)]
  exact dualCoeff_left_factor_zero hU' hcard
    (fun hlt => ihL (dualSL (nDual r) U) (dualSL_subset U) h0L (by omega))
    (fun hSR0 hmU hm1U => by simp [hSR0, hmU, hm1U, dualCoeff_empty]) (by ring)

private theorem dualCoeff_orthog_right_step (r : ℕ)
    (ihR : ∀ U ⊆ range (nDual r), nDual r - 1 ∉ U → #U ≤ r →
      dualCoeff r U + dualCoeff r (insert (nDual r - 1) U) = 0)
    {U : Finset ℕ} (hU : U ⊆ range (nDual (r + 1))) (hrU : nDual (r + 1) - 1 ∉ U)
    (hcard : #U ≤ r + 1) :
    dualCoeff (r + 1) U + dualCoeff (r + 1) (insert (nDual (r + 1) - 1) U) = 0 := by
  have hm2 : 2 ≤ nDual r := two_le_nDual r
  have hn_eq : nDual (r + 1) = 2 * nDual r + 2 := nDual_succ r
  rw [hn_eq] at hU hrU ⊢
  have hlast : 2 * nDual r + 2 - 1 = nDual r + 2 + (nDual r - 1) := by omega
  rw [hlast] at hrU ⊢
  have hlastsub : insert (nDual r + 2 + (nDual r - 1)) U ⊆ range (2 * nDual r + 2) :=
    insert_subset (mem_range.2 (by omega)) hU
  have hlcard : #(insert (nDual r + 2 + (nDual r - 1)) U) ≤ r + 3 :=
    (card_insert_le _ _).trans (by omega)
  rw [dualCoeff_succ_apply r (hn_eq ▸ hU) (by omega),
    dualCoeff_succ_apply r (hn_eq ▸ hlastsub) hlcard]
  have hm1_eq : nDual r + 2 + (nDual r - 1) - (nDual r + 2) = nDual r - 1 := by omega
  rw [dualSL_insert_ge (by omega), dualSR_insert_ge (by omega), hm1_eq]
  simp only [mem_insert_ne (by omega : nDual r ≠ nDual r + 2 + (nDual r - 1)),
    mem_insert_ne (by omega : nDual r + 1 ≠ nDual r + 2 + (nDual r - 1))]
  have hrSR : nDual r - 1 ∉ dualSR (nDual r) U := notMem_dualSR_of_notMem hrU
  rw [card_insert_of_notMem hrSR, pow_succ', neg_one_mul]
  rcases Nat.lt_or_ge #(dualSR (nDual r) U) (r + 1) with hlt | hge
  · have hih := ihR (dualSR (nDual r) U) (dualSR_subset hU) hrSR (by omega)
    set s1 : ℤ := if nDual r ∈ U then -1 else 1
    linear_combination (1 - s1 * dualCoeff r (dualSL (nDual r) U)) * hih
  · obtain ⟨hSL0, hmU, -⟩ := (dualSplit_empty_of_ge hU hcard).2 hge
    simp [hSL0, hmU, dualCoeff_empty]

private theorem dualCoeff_orthog_mid_step_ge (r : ℕ)
    (ihL : ∀ U ⊆ range (nDual r), 0 ∉ U → #U ≤ r →
      dualCoeff r U - dualCoeff r (insert 0 U) = 0)
    (ihM : ∀ i, 1 ≤ i → i < nDual r → ∀ U ⊆ range (nDual r), i - 1 ∉ U → i ∉ U → #U ≤ r →
      dualCoeff r U + dualCoeff r (insert (i - 1) U) -
        dualCoeff r (insert i U) - dualCoeff r (insert (i - 1) (insert i U)) = 0)
    {i : ℕ} (hi_ge : nDual r + 2 ≤ i) (hi2 : i < nDual (r + 1)) {U : Finset ℕ}
    (hU : U ⊆ range (nDual (r + 1))) (hi1U : i - 1 ∉ U) (hiU : i ∉ U) (hcard : #U ≤ r + 1) :
    dualCoeff (r + 1) U + dualCoeff (r + 1) (insert (i - 1) U) -
      dualCoeff (r + 1) (insert i U) - dualCoeff (r + 1) (insert (i - 1) (insert i U)) = 0 := by
  have hm2 : 2 ≤ nDual r := two_le_nDual r
  have hn_eq : nDual (r + 1) = 2 * nDual r + 2 := nDual_succ r
  have hU' : U ⊆ range (2 * nDual r + 2) := hn_eq ▸ hU
  have hi2' : i < 2 * nDual r + 2 := hn_eq ▸ hi2
  rw [dualCoeff_succ_mid_unfold r i hi2 hU hcard]
  dsimp only
  by_cases him2 : i = nDual r + 2
  · subst him2
    have hm1U : nDual r + 1 ∉ U := by simpa using hi1U
    rw [show nDual r + 2 - 1 = nDual r + 1 by omega,
      dualSL_insert_ge (by omega), dualSL_insert_ge (by omega),
      dualSL_insert_ge (by omega), dualSL_insert_ge (by omega),
      dualSR_insert_lt (by omega), dualSR_insert_ge le_rfl,
      dualSR_insert_lt (by omega), dualSR_insert_ge le_rfl,
      show nDual r + 2 - (nDual r + 2) = 0 by omega]
    simp only [mem_insert_ne (by omega : nDual r ≠ nDual r + 1),
      mem_insert_ne (by omega : nDual r ≠ nDual r + 2),
      mem_insert_ne (by omega : nDual r + 1 ≠ nDual r + 2), mem_insert_self, ↓reduceIte]
    have h0SR : 0 ∉ dualSR (nDual r) U := notMem_dualSR_of_notMem (by simpa using hiU)
    rw [card_insert_of_notMem h0SR, pow_succ', neg_one_mul]
    rcases Nat.lt_or_ge #(dualSR (nDual r) U) (r + 1) with hlt | hge
    · have hih := ihL (dualSR (nDual r) U) (dualSR_subset hU') h0SR (by omega)
      simp only [hm1U, ↓reduceIte]
      set s1 : ℤ := if nDual r ∈ U then -1 else 1
      linear_combination (2 * (1 - s1 * dualCoeff r (dualSL (nDual r) U))) * hih
    · obtain ⟨hSL0, hmU, -⟩ := (dualSplit_empty_of_ge hU' hcard).2 hge
      simp [hSL0, hmU, hm1U, dualCoeff_empty]
  · have j_ge : 1 ≤ i - (nDual r + 2) := by omega
    have j_lt : i - (nDual r + 2) < nDual r := by omega
    have j1_eq : i - 1 - (nDual r + 2) = i - (nDual r + 2) - 1 := by omega
    rw [dualSL_insert_ge (by omega), dualSL_insert_ge (by omega),
      dualSL_insert_ge (by omega), dualSL_insert_ge (by omega),
      dualSR_insert_ge (by omega), dualSR_insert_ge (by omega),
      dualSR_insert_ge (by omega), dualSR_insert_ge (by omega), j1_eq]
    simp only [mem_insert_ne (by omega : nDual r ≠ i - 1),
      mem_insert_ne (by omega : nDual r + 1 ≠ i - 1),
      mem_insert_ne (by omega : nDual r ≠ i), mem_insert_ne (by omega : nDual r + 1 ≠ i)]
    set j := i - (nDual r + 2)
    have hj1SR : j - 1 ∉ dualSR (nDual r) U :=
      notMem_dualSR_of_notMem (by rwa [show nDual r + 2 + (j - 1) = i - 1 by omega])
    have hjSR : j ∉ dualSR (nDual r) U :=
      notMem_dualSR_of_notMem (by rwa [show nDual r + 2 + j = i by omega])
    have hj12 : j - 1 ∉ insert j (dualSR (nDual r) U) := by
      simp only [mem_insert, hj1SR, or_false]
      omega
    rw [card_insert_of_notMem hj12, card_insert_of_notMem hj1SR,
      card_insert_of_notMem hjSR, pow_succ', pow_succ']
    rcases Nat.lt_or_ge #(dualSR (nDual r) U) (r + 1) with hlt | hge
    · have hih := ihM j j_ge j_lt (dualSR (nDual r) U) (dualSR_subset hU') hj1SR hjSR (by omega)
      set s1 : ℤ := if nDual r ∈ U then -1 else 1
      linear_combination (1 - s1 * dualCoeff r (dualSL (nDual r) U)) * hih
    · obtain ⟨hSL0, hmU, hm1U⟩ := (dualSplit_empty_of_ge hU' hcard).2 hge
      simp [hSL0, hmU, hm1U, dualCoeff_empty]
      ring

private theorem dualCoeff_orthog_mid_step (r : ℕ)
    (ihL : ∀ U ⊆ range (nDual r), 0 ∉ U → #U ≤ r →
      dualCoeff r U - dualCoeff r (insert 0 U) = 0)
    (ihR : ∀ U ⊆ range (nDual r), nDual r - 1 ∉ U → #U ≤ r →
      dualCoeff r U + dualCoeff r (insert (nDual r - 1) U) = 0)
    (ihM : ∀ i, 1 ≤ i → i < nDual r → ∀ U ⊆ range (nDual r), i - 1 ∉ U → i ∉ U → #U ≤ r →
      dualCoeff r U + dualCoeff r (insert (i - 1) U) -
        dualCoeff r (insert i U) - dualCoeff r (insert (i - 1) (insert i U)) = 0)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < nDual (r + 1)) {U : Finset ℕ}
    (hU : U ⊆ range (nDual (r + 1))) (hi1U : i - 1 ∉ U) (hiU : i ∉ U) (hcard : #U ≤ r + 1) :
    dualCoeff (r + 1) U + dualCoeff (r + 1) (insert (i - 1) U) -
      dualCoeff (r + 1) (insert i U) - dualCoeff (r + 1) (insert (i - 1) (insert i U)) = 0 := by
  by_cases hi_ge : nDual r + 2 ≤ i
  · exact dualCoeff_orthog_mid_step_ge r ihL ihM hi_ge hi2 hU hi1U hiU hcard
  have hm2 : 2 ≤ nDual r := two_le_nDual r
  have hU' : U ⊆ range (2 * nDual r + 2) := nDual_succ r ▸ hU
  rw [dualCoeff_succ_mid_unfold r i hi2 hU hcard]
  dsimp only
  rcases lt_trichotomy i (nDual r) with him | heqm | him
  · rw [dualSL_insert_lt (by omega), dualSL_insert_lt him,
      dualSL_insert_lt (by omega), dualSL_insert_lt him,
      dualSR_insert_lt (by omega), dualSR_insert_lt (by omega),
      dualSR_insert_lt (by omega), dualSR_insert_lt (by omega)]
    simp only [mem_insert_ne (by omega : nDual r ≠ i - 1),
      mem_insert_ne (by omega : nDual r + 1 ≠ i - 1),
      mem_insert_ne (by omega : nDual r ≠ i), mem_insert_ne (by omega : nDual r + 1 ≠ i)]
    have hi1SL : i - 1 ∉ dualSL (nDual r) U := fun h => hi1U (mem_filter.1 h).1
    have hiSL : i ∉ dualSL (nDual r) U := fun h => hiU (mem_filter.1 h).1
    exact dualCoeff_left_factor_zero hU' hcard
      (fun hlt => ihM i hi1 him (dualSL (nDual r) U) (dualSL_subset U) hi1SL hiSL (by omega))
      (fun hSR0 hmU hm1U => by simp [hSR0, hmU, hm1U, dualCoeff_empty]) (by ring)
  · subst heqm
    rw [dualSL_insert_lt (by omega), dualSL_insert_ge le_rfl,
      dualSL_insert_lt (by omega), dualSL_insert_ge le_rfl,
      dualSR_insert_lt (by omega), dualSR_insert_lt (by omega),
      dualSR_insert_lt (by omega), dualSR_insert_lt (by omega)]
    simp only [mem_insert_ne (by omega : nDual r ≠ nDual r - 1),
      mem_insert_ne (by omega : nDual r + 1 ≠ nDual r - 1),
      mem_insert_ne (by omega : nDual r + 1 ≠ nDual r), mem_insert_self, hiU, ↓reduceIte]
    have hm1SL : nDual r - 1 ∉ dualSL (nDual r) U := fun h => hi1U (mem_filter.1 h).1
    rcases Nat.lt_or_ge #(dualSL (nDual r) U) (r + 1) with hlt | hge
    · have hih := ihR (dualSL (nDual r) U) (dualSL_subset U) hm1SL (by omega)
      set s2 : ℤ := if nDual r + 1 ∈ U then -1 else 1
      linear_combination (-2 * dualCoeff r (dualSR (nDual r) U) +
        2 * s2 * (-1 : ℤ) ^ #(dualSR (nDual r) U)) * hih
    · obtain ⟨hSR0, -, hm1U⟩ := (dualSplit_empty_of_ge hU' hcard).1 hge
      simp [hSR0, hm1U, dualCoeff_empty]
  · have him1 : i = nDual r + 1 := by omega
    subst him1
    have hmU : nDual r ∉ U := by simpa using hi1U
    rw [show nDual r + 1 - 1 = nDual r by omega,
      dualSL_insert_ge le_rfl, dualSL_insert_ge (by omega),
      dualSL_insert_ge le_rfl, dualSL_insert_ge (by omega),
      dualSR_insert_lt (by omega), dualSR_insert_lt (by omega),
      dualSR_insert_lt (by omega), dualSR_insert_lt (by omega)]
    simp only [mem_insert_ne (by omega : nDual r ≠ nDual r + 1),
      mem_insert_ne (by omega : nDual r + 1 ≠ nDual r), mem_insert_self, hiU, hmU, ↓reduceIte]
    ring

private theorem dualCoeff_orthog (r : ℕ) :
    (∀ U ⊆ range (nDual r), 0 ∉ U → #U ≤ r →
      dualCoeff r U - dualCoeff r (insert 0 U) = 0) ∧
    (∀ U ⊆ range (nDual r), nDual r - 1 ∉ U → #U ≤ r →
      dualCoeff r U + dualCoeff r (insert (nDual r - 1) U) = 0) ∧
    (∀ i, 1 ≤ i → i < nDual r → ∀ U ⊆ range (nDual r), i - 1 ∉ U → i ∉ U → #U ≤ r →
      dualCoeff r U + dualCoeff r (insert (i - 1) U) -
        dualCoeff r (insert i U) - dualCoeff r (insert (i - 1) (insert i U)) = 0) := by
  induction r with
  | zero =>
    have hn0 : nDual 0 = 2 := by simp [nDual]
    rw [hn0]
    refine ⟨?_, ?_, ?_⟩
    · intro U _ _ hcard
      obtain rfl : U = ∅ := card_eq_zero.1 (by omega)
      simp [dualCoeff]
    · intro U _ _ hcard
      obtain rfl : U = ∅ := card_eq_zero.1 (by omega)
      simp [dualCoeff]
    · intro i hi1 hi2 U _ _ _ hcard
      obtain rfl : U = ∅ := card_eq_zero.1 (by omega)
      obtain rfl : i = 1 := by omega
      have h01_0 : ({0, 1} : Finset ℕ) ≠ {0} := by decide
      have h01_1 : ({0, 1} : Finset ℕ) ≠ {1} := by decide
      have h01_e : ({0, 1} : Finset ℕ) ≠ ∅ := by decide
      simp [dualCoeff, h01_0, h01_1, h01_e]
  | succ r ih =>
    rcases ih with ⟨ihL, ihR, ihM⟩
    exact ⟨fun _ hU h0U hcard => dualCoeff_orthog_left_step r ihL hU h0U hcard,
      fun _ hU hrU hcard => dualCoeff_orthog_right_step r ihR hU hrU hcard,
      fun _ hi1 hi2 _ hU hi1U hiU hcard =>
        dualCoeff_orthog_mid_step r ihL ihR ihM hi1 hi2 hU hi1U hiU hcard⟩

private theorem one_add_natAbs_dualCoeff_le (r : ℕ) (S : Finset ℕ) :
    1 + (dualCoeff r S).natAbs ≤ 2 ^ (#S ^ 2 + 1) := by
  induction r generalizing S with
  | zero =>
    simp only [dualCoeff]
    split_ifs with h1 h2 h3 h4
    · subst h1
      decide
    · subst h2
      decide
    · subst h3
      decide
    · subst h4
      norm_num
    · exact Nat.one_le_pow _ 2 (by decide)
  | succ r ih =>
    by_cases hcond : S ⊆ range (2 * nDual r + 2) ∧ #S ≤ r + 3
    · rw [dualCoeff_succ_apply r (nDual_succ r ▸ hcond.1) hcond.2]
      have hsplit := dualSplit_card hcond.1
      set s1 : ℤ := if nDual r ∈ S then -1 else 1
      set s2 : ℤ := if nDual r + 1 ∈ S then -1 else 1
      have hs_abs (k : ℕ) : (if k ∈ S then (-1 : ℤ) else 1).natAbs = 1 := by
        split_ifs <;> decide
      by_cases hL0 : dualSL (nDual r) S = ∅ ∧ nDual r ∉ S
      · have hval : dualCoeff r (dualSR (nDual r) S) -
            s1 * dualCoeff r (dualSL (nDual r) S) * dualCoeff r (dualSR (nDual r) S) +
            s1 * s2 * (-1 : ℤ) ^ #(dualSR (nDual r) S) * dualCoeff r (dualSL (nDual r) S) =
            s2 * (-1 : ℤ) ^ #(dualSR (nDual r) S) := by
          simp [hL0.1, hL0.2, s1, dualCoeff_empty]
        rw [hval, Int.natAbs_mul, Int.natAbs_pow, hs_abs (nDual r + 1)]
        simp only [Int.reduceAbs, one_pow, mul_one]
        exact (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ 1 ≤ 2 ^ (#S ^ 2 + 1))
      · by_cases hR0 : dualSR (nDual r) S = ∅ ∧ nDual r ∉ S ∧ nDual r + 1 ∉ S
        · have hval : dualCoeff r (dualSR (nDual r) S) -
              s1 * dualCoeff r (dualSL (nDual r) S) * dualCoeff r (dualSR (nDual r) S) +
              s1 * s2 * (-1 : ℤ) ^ #(dualSR (nDual r) S) *
                dualCoeff r (dualSL (nDual r) S) = 1 := by
            simp [hR0.1, hR0.2.1, hR0.2.2, s1, s2, dualCoeff_empty]
          rw [hval]
          exact (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ 1 ≤ 2 ^ (#S ^ 2 + 1))
        · set a := dualCoeff r (dualSL (nDual r) S)
          set b := dualCoeff r (dualSR (nDual r) S)
          have hp : ((-1 : ℤ) ^ #(dualSR (nDual r) S)).natAbs = 1 := by simp [Int.natAbs_pow]
          have htri : (b - s1 * a * b + s1 * s2 * (-1 : ℤ) ^ #(dualSR (nDual r) S) * a).natAbs ≤
              b.natAbs + a.natAbs * b.natAbs + a.natAbs := by
            calc (b - s1 * a * b + s1 * s2 * (-1 : ℤ) ^ #(dualSR (nDual r) S) * a).natAbs
                ≤ (b - s1 * a * b).natAbs +
                    (s1 * s2 * (-1 : ℤ) ^ #(dualSR (nDual r) S) * a).natAbs :=
                  Int.natAbs_add_le _ _
              _ ≤ (b.natAbs + (s1 * a * b).natAbs) +
                    (s1 * s2 * (-1 : ℤ) ^ #(dualSR (nDual r) S) * a).natAbs := by
                  gcongr
                  exact Int.natAbs_sub_le _ _
              _ = b.natAbs + a.natAbs * b.natAbs + a.natAbs := by
                  simp only [Int.natAbs_mul, s1, s2, hs_abs (nDual r), hs_abs (nDual r + 1), hp,
                    one_mul]
          have hmul : 1 + (b - s1 * a * b +
                s1 * s2 * (-1 : ℤ) ^ #(dualSR (nDual r) S) * a).natAbs ≤
              (1 + a.natAbs) * (1 + b.natAbs) := by nlinarith
          have hexp : #(dualSL (nDual r) S) ^ 2 + 1 + (#(dualSR (nDual r) S) ^ 2 + 1) ≤
              #S ^ 2 + 1 := by
            by_cases hm : nDual r ∈ S ∨ nDual r + 1 ∈ S
            · have hm' : 1 ≤ (if nDual r ∈ S then 1 else 0) +
                  (if nDual r + 1 ∈ S then 1 else 0) := by
                rcases hm with h | h <;> simp [h]
              nlinarith
            · push Not at hm
              simp only [hm.1, hm.2, ↓reduceIte, add_zero] at hsplit
              have hSLpos : 1 ≤ #(dualSL (nDual r) S) :=
                card_pos.2 (ne_empty_iff_nonempty.1 fun h => hL0 ⟨h, hm.1⟩)
              have hSRpos : 1 ≤ #(dualSR (nDual r) S) :=
                card_pos.2 (ne_empty_iff_nonempty.1 fun h => hR0 ⟨h, hm.1, hm.2⟩)
              nlinarith
          calc 1 + (b - s1 * a * b + s1 * s2 * (-1 : ℤ) ^ #(dualSR (nDual r) S) * a).natAbs
              ≤ (1 + a.natAbs) * (1 + b.natAbs) := hmul
            _ ≤ 2 ^ (#(dualSL (nDual r) S) ^ 2 + 1) * 2 ^ (#(dualSR (nDual r) S) ^ 2 + 1) :=
                Nat.mul_le_mul (ih _) (ih _)
            _ = 2 ^ (#(dualSL (nDual r) S) ^ 2 + 1 + (#(dualSR (nDual r) S) ^ 2 + 1)) :=
                (pow_add 2 _ _).symm
            _ ≤ 2 ^ (#S ^ 2 + 1) := Nat.pow_le_pow_right (by decide) hexp
    · simp only [dualCoeff, hcond, ↓reduceIte, Int.natAbs_zero, add_zero]
      exact Nat.one_le_pow _ 2 (by decide)

/-- Original recursive degree-`(r + 2)` truncated dual witness on `nDual r = 2 ^ (r + 2) - 2`
internal cut variables built from `dualCoeff`, inspired by [Potechin2017] (arXiv:0911.0664v7,
Lemma 5.7 and Definition 5.8, preprint pp. 39:29--39:30). -/
private noncomputable def dualWitness (r : ℕ) (x : BitString (nDual r)) : ℝ :=
  ∑ S : Finset (Fin (nDual r)), (dualCoeff r (S.map Fin.valEmbedding) : ℝ) * chi ℝ S x

private theorem fourierCoeff_dualWitness (r : ℕ) (U : Finset (Fin (nDual r))) :
    fourierCoeff (dualWitness r) U = (dualCoeff r (U.map Fin.valEmbedding) : ℝ) :=
  fourierCoeff_sum_mul_chi _ U

private theorem expect_dualWitness_eq_one (r : ℕ) :
    𝔼 x : BitString (nDual r), dualWitness r x = 1 := by
  rw [← fourierCoeff_empty, fourierCoeff_dualWitness, map_empty, dualCoeff_empty]
  norm_num

private noncomputable def dualEdgeInd (r : ℕ) (i : Fin (nDual r + 1))
    (x : BitString (nDual r)) : ℝ :=
  if h0 : i.val = 0 then
    if x ⟨0, by have := two_le_nDual r; omega⟩ then 1 else 0
  else if hlast : i.val = nDual r then
    if x ⟨nDual r - 1, Nat.sub_lt (by have := two_le_nDual r; omega) one_pos⟩ = false then 1 else 0
  else
    if x ⟨i.val - 1, by omega⟩ = false ∧ x ⟨i.val, by omega⟩ = true then 1 else 0

private theorem dualEdgeInd_zero {r : ℕ} {i : Fin (nDual r + 1)} (hi : i.val = 0)
    (x : BitString (nDual r)) :
    dualEdgeInd r i x = if x ⟨0, by have := two_le_nDual r; omega⟩ then 1 else 0 := by
  simp [dualEdgeInd, hi]

private theorem dualEdgeInd_last {r : ℕ} {i : Fin (nDual r + 1)}
    (hil : i.val = nDual r) (x : BitString (nDual r)) :
    dualEdgeInd r i x =
      if x ⟨nDual r - 1, Nat.sub_lt (by have := two_le_nDual r; omega) one_pos⟩ = false then
        1 else 0 := by
  have hn0 : nDual r ≠ 0 := by have := two_le_nDual r; omega
  simp [dualEdgeInd, hil, hn0]

private theorem dualEdgeInd_mid {r : ℕ} {i : Fin (nDual r + 1)} (hi0 : i.val ≠ 0)
    (hil : i.val ≠ nDual r) (x : BitString (nDual r)) :
    dualEdgeInd r i x =
      if x ⟨i.val - 1, by omega⟩ = false ∧ x ⟨i.val, by omega⟩ = true then 1 else 0 := by
  simp [dualEdgeInd, hi0, hil]

private theorem chi_eq_ite_mul_erase {n : ℕ} (v : Fin n) (W : Finset (Fin n)) (x : BitString n) :
    chi ℝ W x = (if v ∈ W then chi ℝ {v} x else 1) * chi ℝ (W.erase v) x := by
  by_cases hv : v ∈ W
  · simp only [hv, ↓reduceIte]
    conv_lhs => rw [← insert_erase hv, ← singleton_union]
    exact chi_union (disjoint_singleton_left.2 (notMem_erase v W)) x
  · simp only [hv, ↓reduceIte, one_mul, erase_eq_of_notMem hv]

private theorem map_valEmbedding_subset_range {m : ℕ} (U : Finset (Fin m)) :
    U.map Fin.valEmbedding ⊆ range m := fun _ hy => by
  rcases mem_map.1 hy with ⟨z, _, rfl⟩
  exact mem_range.2 z.isLt

private theorem notMem_map_valEmbedding {m : ℕ} {a : Fin m} {U : Finset (Fin m)} (ha : a ∉ U) :
    (a : ℕ) ∉ U.map Fin.valEmbedding := fun h => by
  rcases mem_map.1 h with ⟨z, hz, hza⟩
  exact ha ((show z = a from Fin.ext (by simpa using hza)) ▸ hz)

private theorem expect_one_add_mul_chi_dualWitness (r : ℕ) (s : ℝ)
    (a : Fin (nDual r)) {U' : Finset (Fin (nDual r))} (haU' : a ∉ U') :
    𝔼 x : BitString (nDual r), (1 + s * chi ℝ {a} x) / 2 * chi ℝ U' x * dualWitness r x =
      (dualCoeff r (U'.map Fin.valEmbedding) +
        s * dualCoeff r (insert (a : ℕ) (U'.map Fin.valEmbedding))) / 2 := by
  have hsub : ∀ x : BitString (nDual r),
      (1 + s * chi ℝ {a} x) / 2 * chi ℝ U' x * dualWitness r x =
      (dualWitness r x * chi ℝ U' x + s * (dualWitness r x * chi ℝ (insert a U') x)) / 2 := by
    intro x
    rw [show insert a U' = {a} ∪ U' from rfl,
      chi_union (disjoint_singleton_left.2 haU'), chi_singleton]
    ring
  simp_rw [hsub, ← expect_div, expect_add_distrib, ← mul_expect]
  change (fourierCoeff (dualWitness r) U' + s * fourierCoeff (dualWitness r) (insert a U')) / 2 = _
  rw [fourierCoeff_dualWitness, fourierCoeff_dualWitness, map_insert, Fin.valEmbedding_apply]

private theorem expect_dualEdgeInd_mid_eq_zero (r : ℕ) (i : Fin (nDual r + 1))
    (hi0 : i.val ≠ 0) (hilast : i.val ≠ nDual r) {U : Finset (Fin (nDual r))} (hU : #U ≤ r) :
    𝔼 x : BitString (nDual r), dualEdgeInd r i x * dualWitness r x * chi ℝ U x = 0 := by
  have hi1 : 1 ≤ i.val := by omega
  have hi2 : i.val < nDual r := by
    have := i.isLt
    omega
  let a : Fin (nDual r) := ⟨i.val - 1, by omega⟩
  let b : Fin (nDual r) := ⟨i.val, hi2⟩
  have hab : a ≠ b := fun h => by
    have hv := congrArg Fin.val h
    simp only [a, b] at hv
    omega
  let U' : Finset (Fin (nDual r)) := (U.erase a).erase b
  have haU' : a ∉ U' := fun h => notMem_erase a U (mem_of_mem_erase h)
  have hbU' : b ∉ U' := notMem_erase b _
  have hU'card : #U' ≤ r := card_erase_le.trans (card_erase_le.trans hU)
  let sgn : ℝ := if b ∈ U then -1 else 1
  have hrewrite : ∀ x : BitString (nDual r),
      dualEdgeInd r i x * dualWitness r x * chi ℝ U x =
        sgn * ((1 + chi ℝ {a} x) * (1 - chi ℝ {b} x) / 4 *
          chi ℝ U' x * dualWitness r x) := by
    intro x
    rw [dualEdgeInd_mid hi0 hilast]
    have hchiU : chi ℝ U x =
        (if a ∈ U then chi ℝ {a} x else 1) *
        (if b ∈ U then chi ℝ {b} x else 1) * chi ℝ U' x := by
      rw [chi_eq_ite_mul_erase a U x, chi_eq_ite_mul_erase b (U.erase a) x]
      simp only [mem_erase, ne_eq, hab.symm, not_false_eq_true, true_and]
      ring
    rw [hchiU]
    cases hxa : x a <;> cases hxb : x b <;> by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
      simp [a, b, sgn, chi_singleton, hxa, hxb, ha, hb] <;> ring
  simp_rw [hrewrite, ← mul_expect, mul_eq_zero]
  right
  have hexp : 𝔼 x : BitString (nDual r),
      (1 + chi ℝ {a} x) * (1 - chi ℝ {b} x) / 4 * chi ℝ U' x * dualWitness r x =
      (fourierCoeff (dualWitness r) U' +
        fourierCoeff (dualWitness r) (insert a U') -
        fourierCoeff (dualWitness r) (insert b U') -
        fourierCoeff (dualWitness r) (insert a (insert b U'))) / 4 := by
    have hadd : ∀ x : BitString (nDual r),
        (1 + chi ℝ {a} x) * (1 - chi ℝ {b} x) / 4 * chi ℝ U' x * dualWitness r x =
        (dualWitness r x * chi ℝ U' x +
          dualWitness r x * chi ℝ (insert a U') x -
          dualWitness r x * chi ℝ (insert b U') x -
          dualWitness r x * chi ℝ (insert a (insert b U')) x) / 4 := by
      intro x
      have h1 : chi ℝ (insert a U') x = chi ℝ {a} x * chi ℝ U' x := by
        rw [show insert a U' = {a} ∪ U' from rfl]
        exact chi_union (disjoint_singleton_left.2 haU') x
      have h2 : chi ℝ (insert b U') x = chi ℝ {b} x * chi ℝ U' x := by
        rw [show insert b U' = {b} ∪ U' from rfl]
        exact chi_union (disjoint_singleton_left.2 hbU') x
      have h12 : chi ℝ (insert a (insert b U')) x =
          chi ℝ {a} x * (chi ℝ {b} x * chi ℝ U' x) := by
        rw [show insert a (insert b U') = {a} ∪ insert b U' from rfl,
          chi_union (disjoint_singleton_left.2 (by simp [haU', hab])), h2]
      rw [h1, h2, h12, chi_singleton, chi_singleton]
      ring
    simp_rw [hadd, ← expect_div, expect_sub_distrib, expect_add_distrib]
    rfl
  rw [hexp, fourierCoeff_dualWitness, fourierCoeff_dualWitness,
    fourierCoeff_dualWitness, fourierCoeff_dualWitness,
    map_insert, map_insert, map_insert, map_insert, Fin.valEmbedding_apply]
  have hmid := (dualCoeff_orthog r).2.2 i.val hi1 hi2 (U'.map Fin.valEmbedding)
    (map_valEmbedding_subset_range U') (notMem_map_valEmbedding haU')
    (notMem_map_valEmbedding hbU') (by rw [card_map]; exact hU'card)
  have hmid_real : ((dualCoeff r (U'.map Fin.valEmbedding) +
      dualCoeff r (insert (i.val - 1) (U'.map Fin.valEmbedding)) -
      dualCoeff r (insert i.val (U'.map Fin.valEmbedding)) -
      dualCoeff r (insert (i.val - 1) (insert i.val (U'.map Fin.valEmbedding))) : ℤ) : ℝ) = 0 := by
    exact_mod_cast hmid
  push_cast at hmid_real
  dsimp only [a, b]
  rw [hmid_real, zero_div]

private theorem expect_dualEdgeInd_mul_dualWitness_mul_chi_eq_zero (r : ℕ)
    (i : Fin (nDual r + 1)) {U : Finset (Fin (nDual r))} (hU : #U ≤ r) :
    𝔼 x : BitString (nDual r), dualEdgeInd r i x * dualWitness r x * chi ℝ U x = 0 := by
  by_cases hi0 : i.val = 0
  · let a : Fin (nDual r) := ⟨0, by have := two_le_nDual r; omega⟩
    let U' : Finset (Fin (nDual r)) := U.erase a
    have haU' : a ∉ U' := notMem_erase a U
    have hrewrite : ∀ x : BitString (nDual r),
        dualEdgeInd r i x * dualWitness r x * chi ℝ U x =
          (if a ∈ U then (-1 : ℝ) else 1) *
            ((1 + (-1 : ℝ) * chi ℝ {a} x) / 2 * chi ℝ U' x * dualWitness r x) := by
      intro x
      rw [dualEdgeInd_zero hi0, chi_eq_ite_mul_erase a U x]
      cases hxa : x a <;> by_cases ha : a ∈ U <;> simp [U', a, chi_singleton, hxa, ha] <;> ring
    simp_rw [hrewrite, ← mul_expect, mul_eq_zero]
    right
    rw [expect_one_add_mul_chi_dualWitness r (-1) a haU']
    have hdiff := (dualCoeff_orthog r).1 (U'.map Fin.valEmbedding)
      (map_valEmbedding_subset_range U') (notMem_map_valEmbedding haU')
      (by rw [card_map]; exact card_erase_le.trans hU)
    have hcast : (dualCoeff r (U'.map Fin.valEmbedding) : ℝ) -
        (dualCoeff r (insert 0 (U'.map Fin.valEmbedding)) : ℝ) = 0 := by
      exact_mod_cast hdiff
    change ((dualCoeff r (U'.map Fin.valEmbedding) : ℝ) +
      (-1 : ℝ) * (dualCoeff r (insert 0 (U'.map Fin.valEmbedding)) : ℝ)) / 2 = 0
    rw [neg_one_mul, ← sub_eq_add_neg, hcast, zero_div]
  · by_cases hilast : i.val = nDual r
    · let b : Fin (nDual r) := ⟨nDual r - 1, Nat.sub_lt (by have := two_le_nDual r; omega) one_pos⟩
      let U' : Finset (Fin (nDual r)) := U.erase b
      have hbU' : b ∉ U' := notMem_erase b U
      have hrewrite : ∀ x : BitString (nDual r),
          dualEdgeInd r i x * dualWitness r x * chi ℝ U x =
            ((1 + (1 : ℝ) * chi ℝ {b} x) / 2 * chi ℝ U' x * dualWitness r x) := by
        intro x
        rw [dualEdgeInd_last hilast, chi_eq_ite_mul_erase b U x]
        cases hxb : x b <;> by_cases hb : b ∈ U <;> simp [U', b, chi_singleton, hxb, hb] <;> ring
      simp_rw [hrewrite, expect_one_add_mul_chi_dualWitness r 1 b hbU']
      have hsum := (dualCoeff_orthog r).2.1 (U'.map Fin.valEmbedding)
        (map_valEmbedding_subset_range U') (notMem_map_valEmbedding hbU')
        (by rw [card_map]; exact card_erase_le.trans hU)
      have hcast : (dualCoeff r (U'.map Fin.valEmbedding) : ℝ) +
          (dualCoeff r (insert (nDual r - 1) (U'.map Fin.valEmbedding)) : ℝ) = 0 := by
        exact_mod_cast hsum
      change ((dualCoeff r (U'.map Fin.valEmbedding) : ℝ) +
        (1 : ℝ) * (dualCoeff r (insert (nDual r - 1) (U'.map Fin.valEmbedding)) : ℝ)) / 2 = 0
      rw [one_mul, hcast, zero_div]
    · exact expect_dualEdgeInd_mid_eq_zero r i hi0 hilast hU

private theorem expect_dualWitness_sq_le (r : ℕ) :
    𝔼 x : BitString (nDual r), dualWitness r x ^ 2 ≤ (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 2) := by
  rw [expect_sq_eq_sum_fourierCoeff_sq]
  simp_rw [fourierCoeff_dualWitness]
  have hzero : ∀ S : Finset (Fin (nDual r)),
      ¬ (#S ≤ r + 2) → (dualCoeff r (S.map Fin.valEmbedding) : ℝ) ^ 2 = 0 := by
    intro S hnot
    by_contra hne
    have hcoeff : dualCoeff r (S.map Fin.valEmbedding) ≠ 0 := by
      intro h; apply hne; simp [h]
    have hc := dualCoeff_card_le r hcoeff
    rw [card_map] at hc
    exact hnot hc
  rw [← sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin (nDual r)))) (·.card ≤ r + 2)]
  have hrest : ∑ S ∈ univ.filter (fun S : Finset (Fin (nDual r)) => ¬ #S ≤ r + 2),
      (dualCoeff r (S.map Fin.valEmbedding) : ℝ) ^ 2 = 0 :=
    sum_eq_zero fun S hS => hzero S (mem_filter.1 hS).2
  rw [hrest, add_zero]
  have hterm : ∀ S ∈ univ.filter (fun S : Finset (Fin (nDual r)) => #S ≤ r + 2),
      (dualCoeff r (S.map Fin.valEmbedding) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * (r + 2) ^ 2 + 2) := by
    intro S hS
    have hSc : #S ≤ r + 2 := (mem_filter.1 hS).2
    have hnat := one_add_natAbs_dualCoeff_le r (S.map Fin.valEmbedding)
    rw [card_map] at hnat
    have hexp : #S ^ 2 + 1 ≤ (r + 2) ^ 2 + 1 := by gcongr
    have hnat2 : (dualCoeff r (S.map Fin.valEmbedding)).natAbs ≤ 2 ^ ((r + 2) ^ 2 + 1) :=
      hnat.trans' (Nat.le_add_left _ 1) |>.trans (Nat.pow_le_pow_right (by decide) hexp)
    have hreal : |(dualCoeff r (S.map Fin.valEmbedding) : ℝ)| ≤
        (2 : ℝ) ^ ((r + 2) ^ 2 + 1) := by
      calc |(dualCoeff r (S.map Fin.valEmbedding) : ℝ)|
          = ((dualCoeff r (S.map Fin.valEmbedding)).natAbs : ℝ) :=
            (Int.cast_abs.symm.trans (congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs _))).trans
              (Int.cast_natCast _)
        _ ≤ ((2 ^ ((r + 2) ^ 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hnat2
        _ = (2 : ℝ) ^ ((r + 2) ^ 2 + 1) := by norm_cast
    calc (dualCoeff r (S.map Fin.valEmbedding) : ℝ) ^ 2
        = |(dualCoeff r (S.map Fin.valEmbedding) : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ ((2 : ℝ) ^ ((r + 2) ^ 2 + 1)) ^ 2 := by gcongr
      _ = (2 : ℝ) ^ (2 * (r + 2) ^ 2 + 2) := by rw [← pow_mul]; ring_nf
  have hcount : nDual r + 1 ≤ 2 ^ (r + 2) := by
    have := two_le_nDual r
    have hpow : 4 ≤ 2 ^ (r + 2) :=
      Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [nDual]; omega
  calc ∑ S ∈ univ.filter (fun S : Finset (Fin (nDual r)) => #S ≤ r + 2),
          (dualCoeff r (S.map Fin.valEmbedding) : ℝ) ^ 2
      ≤ ∑ _ ∈ univ.filter (fun S : Finset (Fin (nDual r)) => #S ≤ r + 2),
          (2 : ℝ) ^ (2 * (r + 2) ^ 2 + 2) := sum_le_sum hterm
    _ = (#(univ.filter (fun S : Finset (Fin (nDual r)) => #S ≤ r + 2)) : ℝ) *
          (2 : ℝ) ^ (2 * (r + 2) ^ 2 + 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((nDual r + 1 : ℕ) : ℝ) ^ (r + 2) * (2 : ℝ) ^ (2 * (r + 2) ^ 2 + 2) := by
        gcongr
        have hcard : #(univ.filter (fun S : Finset (Fin (nDual r)) => #S ≤ r + 2)) ≤
            (nDual r + 1) ^ (r + 2) := by
          simpa [Fintype.card_fin] using
            BitString.card_filter_card_le_le_pow (ι := Fin (nDual r)) (r + 2)
        exact_mod_cast hcard
    _ ≤ ((2 ^ (r + 2) : ℕ) : ℝ) ^ (r + 2) * (2 : ℝ) ^ (2 * (r + 2) ^ 2 + 2) := by
        gcongr
    _ = (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 2) := by
        push_cast
        rw [← pow_mul, ← pow_add]
        ring_nf

/-! ### Part 5: Potechin's `N^{Ω(log k)}` / `N^{Ω(log N)}` lower bound and `mL ⊊ mNL` -/

private def layerVertexFin {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (j : Fin (nDual r)) (u : Fin m) : Fin N :=
  ⟨1 + j.val * m + u.val, by
    have h1 : (j.val + 1) * m ≤ nDual r * m := Nat.mul_le_mul_right m j.isLt
    have h2 : j.val * m + m = (j.val + 1) * m := by ring
    omega⟩

private def pathNode {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (P : Fin (nDual r) → Fin m) (t : Fin (nDual r + 2)) : Fin N :=
  if h0 : t.val = 0 then ⟨0, by omega⟩
  else if hlast : t.val ≤ nDual r then
    layerVertexFin hN ⟨t.val - 1, by omega⟩ (P ⟨t.val - 1, by omega⟩)
  else ⟨N - 1, by omega⟩

private theorem pathNode_zero {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (P : Fin (nDual r) → Fin m) : pathNode hN P 0 = ⟨0, by omega⟩ := by
  simp [pathNode]

private theorem pathNode_last {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (P : Fin (nDual r) → Fin m) :
    pathNode hN P (Fin.last (nDual r + 1)) = ⟨N - 1, Nat.sub_lt (by omega) one_pos⟩ := by
  simp [pathNode]

private theorem pathNode_mid {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (P : Fin (nDual r) → Fin m) (j : Fin (nDual r)) :
    pathNode hN P ⟨j.val + 1, by omega⟩ = layerVertexFin hN j (P j) := by
  have h2 : j.val + 1 ≤ nDual r := j.isLt
  simp [pathNode, h2]

private def pathBit {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (P : Fin (nDual r) → Fin m) : BitString (N * N) :=
  fun e =>
    let u := (finProdFinEquiv.symm e).1
    let v := (finProdFinEquiv.symm e).2
    decide (∃ i : Fin (nDual r + 1), u = pathNode hN P i.castSucc ∧ v = pathNode hN P i.succ)

private theorem dirAdj_pathBit_iff {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (P : Fin (nDual r) → Fin m) (u v : Fin N) :
    dirAdj (pathBit hN P) u v ↔
      ∃ i : Fin (nDual r + 1), u = pathNode hN P i.castSucc ∧ v = pathNode hN P i.succ := by
  simp [dirAdj, pathBit]

private theorem dirDistStConnectivity_pathBit {r m N k : ℕ} (hN : 2 + nDual r * m ≤ N)
    (hk : nDual r + 1 ≤ k) (P : Fin (nDual r) → Fin m) :
    dirDistStConnectivity N k (pathBit hN P) = true := by
  have hn : 0 < N := by omega
  rw [dirDistStConnectivity_eq_true hn]
  have hpref : ∀ t (ht : t ≤ nDual r + 1),
      reachIn (dirAdj (pathBit hN P)) t ⟨0, hn⟩ (pathNode hN P ⟨t, by omega⟩) := by
    intro t
    induction t with
    | zero =>
      intro _
      change ⟨0, hn⟩ = pathNode hN P 0
      rw [pathNode_zero]
    | succ t ih =>
      intro ht
      refine ⟨pathNode hN P ⟨t, by omega⟩, ih (by omega), Or.inr ?_⟩
      exact (dirAdj_pathBit_iff hN P _ _).2 ⟨⟨t, by omega⟩, rfl, rfl⟩
  have hfull := hpref (nDual r + 1) le_rfl
  have hlast_eq : (⟨nDual r + 1, by omega⟩ : Fin (nDual r + 2)) = Fin.last (nDual r + 1) := rfl
  rw [hlast_eq, pathNode_last] at hfull
  exact reachIn_mono hk hfull

private def cutColor {r m N : ℕ} (_hN : 2 + nDual r * m ≤ N)
    (C : (Fin (nDual r) × Fin m) → Bool) (v : Fin N) : Bool :=
  if v.val = 0 then false
  else if hlt : v.val - 1 < nDual r * m then
    have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 => by simp [hm0] at hlt
    C (⟨(v.val - 1) / m, (Nat.div_lt_iff_lt_mul hm).2 hlt⟩, ⟨(v.val - 1) % m, Nat.mod_lt _ hm⟩)
  else true

private theorem cutColor_zero {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (C : (Fin (nDual r) × Fin m) → Bool) :
    cutColor hN C ⟨0, by omega⟩ = false := by
  simp [cutColor]

private theorem cutColor_last {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (C : (Fin (nDual r) × Fin m) → Bool) :
    cutColor hN C ⟨N - 1, Nat.sub_lt (by omega) one_pos⟩ = true := by
  have h1 : N - 1 ≠ 0 := by omega
  have h2 : ¬ N - 1 - 1 < nDual r * m := by omega
  simp [cutColor, h1, h2]

private theorem cutColor_layerVertexFin {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (C : (Fin (nDual r) × Fin m) → Bool) (j : Fin (nDual r)) (u : Fin m) :
    cutColor hN C (layerVertexFin hN j u) = C (j, u) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 => by have := u.isLt; omega
  have h1 : (layerVertexFin hN j u).val ≠ 0 := by simp [layerVertexFin]
  have hsub : (layerVertexFin hN j u).val - 1 = j.val * m + u.val := by
    simp [layerVertexFin]
    omega
  have h2 : (layerVertexFin hN j u).val - 1 < nDual r * m := by
    rw [hsub]
    have hmul : (j.val + 1) * m ≤ nDual r * m := Nat.mul_le_mul_right m j.isLt
    have hadd : j.val * m + m = (j.val + 1) * m := by ring
    omega
  have hdiv : ((layerVertexFin hN j u).val - 1) / m = j.val := by
    rw [hsub, mul_comm j.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt u.isLt, add_zero]
  have hmod : ((layerVertexFin hN j u).val - 1) % m = u.val := by
    rw [hsub, mul_comm j.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
  dsimp only [cutColor]
  split_ifs with h0
  · exact absurd h0 h1
  · congr 1
    ext <;> simp [hdiv, hmod]

private def cutBit {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (C : (Fin (nDual r) × Fin m) → Bool) : BitString (N * N) :=
  fun e =>
    let u := (finProdFinEquiv.symm e).1
    let v := (finProdFinEquiv.symm e).2
    decide (cutColor hN C u = true ∨ cutColor hN C v = false)

private theorem dirStConnectivity_cutBit {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (C : (Fin (nDual r) × Fin m) → Bool) : dirStConnectivity N (cutBit hN C) = false := by
  have hn : 0 < N := by omega
  rw [Bool.eq_false_iff, ne_eq, dirStConnectivity_eq_true hn]
  intro hreach
  have hinv : ∀ {a b : Fin N}, Relation.ReflTransGen (dirAdj (cutBit hN C)) a b →
      cutColor hN C a = false → cutColor hN C b = false := by
    intro a b hab
    induction hab with
    | refl => exact id
    | @tail b c _ hbc ih =>
      intro ha
      have hc := ih ha
      have hadj : cutColor hN C b = true ∨ cutColor hN C c = false := by
        simpa [dirAdj, cutBit] using hbc
      rcases hadj with htrue | hfalse
      · rw [hc] at htrue; cases htrue
      · exact hfalse
  have hfin := hinv hreach (cutColor_zero hN C)
  rw [cutColor_last] at hfin
  cases hfin

private theorem dirDistStConnectivity_cutBit {r m N k : ℕ} (hN : 2 + nDual r * m ≤ N)
    (C : (Fin (nDual r) × Fin m) → Bool) :
    dirDistStConnectivity N k (cutBit hN C) = false := by
  rw [Bool.eq_false_iff, ne_eq]
  intro h
  have := dirDistStConnectivity_imp_dirStConnectivity h
  rw [dirStConnectivity_cutBit] at this
  cases this

private def cutJ (r m : ℕ) (P : Fin (nDual r) → Fin m) : Finset (Fin (nDual r) × Fin m) :=
  univ.image fun j => (j, P j)

private def liftSet {r m : ℕ} (P : Fin (nDual r) → Fin m) (U : Finset (Fin (nDual r))) :
    Finset (Fin (nDual r) × Fin m) :=
  U.image fun j => (j, P j)

private def evalOnP {r m : ℕ} (P : Fin (nDual r) → Fin m)
    (C : (Fin (nDual r) × Fin m) → Bool) : BitString (nDual r) :=
  fun j => C (j, P j)

private theorem pair_inj_on_P {r m : ℕ} (P : Fin (nDual r) → Fin m) :
    Function.Injective (fun j : Fin (nDual r) => (j, P j)) := fun _ _ h => (Prod.mk.inj h).1

private theorem liftSet_inj {r m : ℕ} (P : Fin (nDual r) → Fin m) {U V : Finset (Fin (nDual r))}
    (h : liftSet P U = liftSet P V) : U = V := by
  ext j
  have hmem : (j, P j) ∈ liftSet P U ↔ (j, P j) ∈ liftSet P V := h ▸ Iff.rfl
  simpa [liftSet, (pair_inj_on_P P).eq_iff] using hmem

private theorem chi_liftSet {r m : ℕ} (P : Fin (nDual r) → Fin m) (U : Finset (Fin (nDual r)))
    (C : (Fin (nDual r) × Fin m) → Bool) :
    chi ℝ (liftSet P U) C = chi ℝ U (evalOnP P C) := by
  simp only [liftSet, chi, evalOnP]
  exact prod_image fun _ _ _ _ h => (pair_inj_on_P P) h

private theorem evalOnP_piecewise {r m : ℕ} (P : Fin (nDual r) → Fin m)
    (C z : (Fin (nDual r) × Fin m) → Bool) :
    evalOnP P ((cutJ r m P).piecewise C z) = evalOnP P C := by
  funext j
  have hj : (j, P j) ∈ cutJ r m P := mem_image_of_mem _ (mem_univ j)
  simp [evalOnP, Finset.piecewise, hj]

private theorem card_image_fst_of_subset_cutJ {r m : ℕ} {P : Fin (nDual r) → Fin m}
    {S : Finset (Fin (nDual r) × Fin m)} (hS : S ⊆ cutJ r m P) :
    #(S.image Prod.fst) = #S := by
  refine card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
  have h1 := hS hp₁
  have h2 := hS hp₂
  simp only [cutJ, mem_image, mem_univ, true_and] at h1 h2
  rcases h1 with ⟨j₁, rfl⟩
  rcases h2 with ⟨j₂, rfl⟩
  dsimp only at heq
  rw [heq]

private theorem exists_liftSet_of_subset {r m : ℕ} {P : Fin (nDual r) → Fin m}
    {S : Finset (Fin (nDual r) × Fin m)} (hS : S ⊆ cutJ r m P) :
    ∃ U : Finset (Fin (nDual r)), S = liftSet P U ∧ #U = #S := by
  refine ⟨S.image Prod.fst, ?_, card_image_fst_of_subset_cutJ hS⟩
  ext ⟨j, u⟩
  simp only [liftSet, mem_image, Prod.exists, exists_and_right, exists_eq_right, Prod.mk.injEq]
  constructor
  · intro h
    have hj := hS h
    simp only [cutJ, mem_image, mem_univ, true_and, Prod.mk.injEq] at hj
    rcases hj with ⟨j', rfl, hju⟩
    exact ⟨j', ⟨u, h⟩, rfl, hju⟩
  · rintro ⟨j', ⟨u', hu'⟩, rfl, rfl⟩
    have hj := hS hu'
    simp only [cutJ, mem_image, mem_univ, true_and, Prod.mk.injEq] at hj
    rcases hj with ⟨k, hkj, hku⟩
    subst hkj
    subst hku
    exact hu'

private theorem expect_evalOnP_mul {r m : ℕ} (hm : 1 ≤ m) (P : Fin (nDual r) → Fin m)
    (φ ψ : BitString (nDual r) → ℝ) :
    𝔼 C : (Fin (nDual r) × Fin m) → Bool, φ (evalOnP P C) * ψ (evalOnP P C) =
      𝔼 x : BitString (nDual r), φ x * ψ x := by
  have hm0 : 0 < m := Nat.succ_le_iff.mp hm
  have : Nonempty (Fin (nDual r) × Fin m) := ⟨⟨⟨0, by have := two_le_nDual r; omega⟩, ⟨0, hm0⟩⟩⟩
  have hexpand (f : BitString (nDual r) → ℝ) (C : (Fin (nDual r) × Fin m) → Bool) :
      f (evalOnP P C) = ∑ U, fourierCoeff f U * chi ℝ (liftSet P U) C := by
    rw [← sum_fourierCoeff_mul_chi f (evalOnP P C)]
    exact sum_congr rfl fun U _ => by rw [chi_liftSet]
  simp_rw [hexpand φ, hexpand ψ, sum_mul_sum, expect_sum_comm]
  rw [expect_mul_eq_sum_fourierCoeff_mul]
  refine sum_congr rfl fun U _ => ?_
  have hterm : ∀ V : Finset (Fin (nDual r)),
      𝔼 C, fourierCoeff φ U * chi ℝ (liftSet P U) C *
          (fourierCoeff ψ V * chi ℝ (liftSet P V) C) =
        if V = U then fourierCoeff φ U * fourierCoeff ψ U else 0 := fun V => by
    have hrw : ∀ C, fourierCoeff φ U * chi ℝ (liftSet P U) C *
          (fourierCoeff ψ V * chi ℝ (liftSet P V) C) =
        (fourierCoeff φ U * fourierCoeff ψ V) *
          (chi ℝ (liftSet P U) C * chi ℝ (liftSet P V) C) := fun C => by ring
    simp_rw [hrw, ← mul_expect, expect_chi_mul_chi]
    by_cases hVU : V = U
    · subst hVU; simp
    · have hne : liftSet P U ≠ liftSet P V := fun heq => hVU (liftSet_inj P heq).symm
      simp [hne, hVU]
  simp_rw [hterm]
  simp

private noncomputable def hLowPart {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℕ)
    (f : (ι → Bool) → ℝ) (J : Finset ι) (C : ι → Bool) : ℝ :=
  ∑ S with S ⊆ J ∧ #S ≤ r, fourierCoeff f S * chi ℝ S C

private noncomputable def hHighPart {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℕ)
    (f : (ι → Bool) → ℝ) (J : Finset ι) (C : ι → Bool) : ℝ :=
  ∑ S with S ⊆ J ∧ r < #S, fourierCoeff f S * chi ℝ S C

private theorem expect_piecewise_eq_hLow_add_hHigh {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ) (f : (ι → Bool) → ℝ) (J : Finset ι) (C : ι → Bool) :
    𝔼 z, f (J.piecewise C z) = hLowPart r f J C + hHighPart r f J C := by
  rw [expect_piecewise_eq_sum, hLowPart, hHighPart]
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases hJ : S ⊆ J <;> by_cases hdeg : #S ≤ r <;> simp [hJ, hdeg, not_le.1]

private theorem expect_hLowPart_mul_dualEdgeInd_mul_dualWitness {r m : ℕ} (hm : 1 ≤ m)
    (f : ((Fin (nDual r) × Fin m) → Bool) → ℝ) (P : Fin (nDual r) → Fin m)
    (i : Fin (nDual r + 1)) :
    𝔼 C : (Fin (nDual r) × Fin m) → Bool,
        hLowPart r f (cutJ r m P) C *
          (dualEdgeInd r i (evalOnP P C) * dualWitness r (evalOnP P C)) = 0 := by
  simp only [hLowPart, sum_mul, expect_sum_comm]
  refine sum_eq_zero fun S hS => ?_
  rw [mem_filter] at hS
  obtain ⟨U, rfl, hcardU⟩ := exists_liftSet_of_subset hS.2.1
  have hU : #U ≤ r := hcardU ▸ hS.2.2
  have hrw : ∀ C, fourierCoeff f (liftSet P U) * chi ℝ (liftSet P U) C *
        (dualEdgeInd r i (evalOnP P C) * dualWitness r (evalOnP P C)) =
      fourierCoeff f (liftSet P U) *
        (1 * (dualEdgeInd r i (evalOnP P C) * dualWitness r (evalOnP P C) *
          chi ℝ U (evalOnP P C))) := fun C => by
    rw [chi_liftSet]; ring
  simp_rw [hrw]
  rw [← mul_expect, expect_evalOnP_mul hm P (fun _ => 1)
    (fun x => dualEdgeInd r i x * dualWitness r x * chi ℝ U x)]
  simp only [one_mul]
  rw [expect_dualEdgeInd_mul_dualWitness_mul_chi_eq_zero r i hU, mul_zero]

private theorem expect_hHighPart_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℕ)
    (f : (ι → Bool) → ℝ) (J : Finset ι) :
    𝔼 C, hHighPart r f J C ^ 2 = ∑ S with S ⊆ J ∧ r < #S, fourierCoeff f S ^ 2 := by
  have hrw : hHighPart r f J =
      fun C => ∑ S, (if S ⊆ J ∧ r < #S then fourierCoeff f S else 0) * chi ℝ S C := by
    funext C
    simp [hHighPart, sum_filter]
  rw [hrw, expect_sq_eq_sum_fourierCoeff_sq, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_sum_mul_chi]
  split_ifs <;> simp

private theorem card_goodP_le {r m : ℕ} (hm : 1 ≤ m)
    {T : Finset (Fin (nDual r) × Fin m)} (hT : r < #T) :
    #(univ.filter fun P : Fin (nDual r) → Fin m => T ⊆ cutJ r m P) ≤ m ^ (nDual r - (r + 1)) := by
  let goodP : Finset (Fin (nDual r) → Fin m) := univ.filter fun P => T ⊆ cutJ r m P
  change #goodP ≤ m ^ (nDual r - (r + 1))
  by_cases hne : goodP.Nonempty
  · obtain ⟨P₀, hP₀⟩ := hne
    have hcard_fst : #(T.image Prod.fst) = #T :=
      card_image_fst_of_subset_cutJ (mem_filter.1 hP₀).2
    let rem := {j : Fin (nDual r) // j ∉ T.image Prod.fst}
    have hinj : Set.InjOn (fun P (j : rem) => P j.val)
        (goodP : Set (Fin (nDual r) → Fin m)) := by
      intro P₁ hP₁ P₂ hP₂ heq
      funext j
      by_cases hj : j ∈ T.image Prod.fst
      · rcases mem_image.1 hj with ⟨⟨j', u'⟩, hmem, rfl⟩
        have h1 : (j', u') ∈ cutJ r m P₁ := (mem_filter.1 hP₁).2 hmem
        have h2 : (j', u') ∈ cutJ r m P₂ := (mem_filter.1 hP₂).2 hmem
        simp only [cutJ, mem_image, mem_univ, true_and, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨_, rfl, hu1⟩
        rcases h2 with ⟨_, rfl, hu2⟩
        exact hu1.trans hu2.symm
      · exact congrFun heq ⟨j, hj⟩
    have hle_card : #goodP ≤ Fintype.card (rem → Fin m) :=
      card_le_card_of_injOn _ (fun _ _ => mem_univ _) hinj
    have hcard_rem : Fintype.card rem = nDual r - #T := by
      dsimp only [rem]
      rw [Fintype.card_subtype, ← hcard_fst]
      have hsub : T.image Prod.fst ⊆ (univ : Finset (Fin (nDual r))) := subset_univ _
      have hcompl : (univ : Finset (Fin (nDual r))).filter (· ∉ T.image Prod.fst) =
          univ \ T.image Prod.fst := by
        ext j
        simp
      rw [hcompl, card_sdiff_of_subset hsub, card_univ, Fintype.card_fin]
    calc #goodP ≤ Fintype.card (rem → Fin m) := hle_card
      _ = m ^ Fintype.card rem := by simp
      _ = m ^ (nDual r - #T) := by rw [hcard_rem]
      _ ≤ m ^ (nDual r - (r + 1)) := Nat.pow_le_pow_right hm (by omega)
  · rw [not_nonempty_iff_eq_empty.1 hne, card_empty]
    exact Nat.zero_le _

private theorem exists_good_P {r m S : ℕ} (hm : 1 ≤ m)
    (h : Fin S → ((Fin (nDual r) × Fin m) → Bool) → ℝ)
    (hb : ∀ a C, |h a C| ≤ 1) :
    ∃ P : Fin (nDual r) → Fin m,
      ∑ a : Fin S, ∑ T with T ⊆ cutJ r m P ∧ r < #T, fourierCoeff (h a) T ^ 2 ≤
        (S : ℝ) / (m : ℝ) ^ (r + 1) := by
  let goodP (T : Finset (Fin (nDual r) × Fin m)) : Finset (Fin (nDual r) → Fin m) :=
    univ.filter fun P => T ⊆ cutJ r m P
  have hr_le : r + 1 ≤ nDual r := by
    have hpow : ∀ k : ℕ, k + 3 ≤ 2 ^ (k + 2) := fun k => by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [Nat.succ_add, pow_succ']
        omega
    have hk := hpow r
    simp only [nDual]
    omega
  have hsum_P : ∑ P : Fin (nDual r) → Fin m,
      ∑ a : Fin S, ∑ T with T ⊆ cutJ r m P ∧ r < #T, fourierCoeff (h a) T ^ 2 ≤
      (S : ℝ) * (m : ℝ) ^ (nDual r - (r + 1)) := by
    calc ∑ P : Fin (nDual r) → Fin m,
          ∑ a : Fin S, ∑ T with T ⊆ cutJ r m P ∧ r < #T, fourierCoeff (h a) T ^ 2
        = ∑ a : Fin S, ∑ P : Fin (nDual r) → Fin m,
            ∑ T with r < #T, if T ⊆ cutJ r m P then fourierCoeff (h a) T ^ 2 else 0 := by
          rw [sum_comm]
          refine sum_congr rfl fun a _ => sum_congr rfl fun P _ => ?_
          rw [sum_filter, sum_filter]
          refine sum_congr rfl fun T _ => by split_ifs <;> simp_all
      _ = ∑ a : Fin S, ∑ T with r < #T,
            (#(goodP T) : ℝ) * fourierCoeff (h a) T ^ 2 := by
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun T _ => ?_
          simp only [goodP, ← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ∑ a : Fin S, ∑ T with r < #T,
            ((m ^ (nDual r - (r + 1)) : ℕ) : ℝ) * fourierCoeff (h a) T ^ 2 := by
          refine sum_le_sum fun a _ => sum_le_sum fun T hT => ?_
          gcongr
          exact_mod_cast card_goodP_le hm (mem_filter.1 hT).2
      _ = ((m ^ (nDual r - (r + 1)) : ℕ) : ℝ) *
            ∑ a : Fin S, ∑ T with r < #T, fourierCoeff (h a) T ^ 2 := by
          simp_rw [← mul_sum]
      _ ≤ ((m ^ (nDual r - (r + 1)) : ℕ) : ℝ) * (S : ℝ) := by
          gcongr
          calc ∑ a : Fin S, ∑ T with r < #T, fourierCoeff (h a) T ^ 2
              ≤ ∑ _a : Fin S, (1 : ℝ) :=
                sum_le_sum fun a _ => sum_fourierCoeff_sq_le_one_of_abs_le_one (hb a) _
            _ = (S : ℝ) := by simp
      _ = (S : ℝ) * (m : ℝ) ^ (nDual r - (r + 1)) := by
          push_cast
          ring
  by_contra hnot
  push Not at hnot
  have : Nonempty (Fin (nDual r) → Fin m) := ⟨fun _ => ⟨0, hm⟩⟩
  have hlt : ∑ P : Fin (nDual r) → Fin m, ((S : ℝ) / (m : ℝ) ^ (r + 1)) <
      ∑ P : Fin (nDual r) → Fin m,
        ∑ a : Fin S, ∑ T with T ⊆ cutJ r m P ∧ r < #T, fourierCoeff (h a) T ^ 2 :=
    sum_lt_sum_of_nonempty univ_nonempty fun P _ => hnot P
  have hcardP : ∑ _ : Fin (nDual r) → Fin m, ((S : ℝ) / (m : ℝ) ^ (r + 1)) =
      (S : ℝ) * (m : ℝ) ^ (nDual r - (r + 1)) := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hsplit : nDual r = (nDual r - (r + 1)) + (r + 1) := (Nat.sub_add_cancel hr_le).symm
    push_cast
    conv_lhs => rw [hsplit, pow_add]
    field_simp
  linarith

private theorem sum_telescoping_path {S : ℕ} (u : Fin S → ℝ) :
    ∀ (M : ℕ) (f : Fin (M + 1) → Fin S),
      ∑ q : Fin M, (u (f q.castSucc) - u (f q.succ)) = u (f 0) - u (f (Fin.last M))
  | 0, f => by simp
  | M + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have hih := sum_telescoping_path u M (fun j => f j.castSucc)
    have h0 : f 0 = f (0 : Fin (M + 1)).castSucc := rfl
    have h2 : (Fin.last M : Fin (M + 1)).succ = Fin.last (M + 1) := rfl
    simp only [Fin.succ_castSucc]
    rw [hih, ← h0, h2]
    ring

private theorem reachIn_eq_of_undirAdj {n : ℕ} (N' : MonotoneSwitchingNetwork n)
    (x : BitString n) {a b : Fin N'.size} (hab : N'.undirAdj x a b) :
    reachIn (N'.undirAdj x) N'.size N'.start a ↔
      reachIn (N'.undirAdj x) N'.size N'.start b := by
  constructor
  · intro ha
    have hr := (reachIn_imp_reflTransGen ha).tail hab
    obtain ⟨k, hk, hrb⟩ := reachIn_iff_reflTransGen.1 hr
    exact reachIn_mono (hk.trans_eq (Fintype.card_fin N'.size)) hrb
  · intro hb
    have hr := (reachIn_imp_reflTransGen hb).tail (N'.undirAdj_symm x hab)
    obtain ⟨k, hk, hra⟩ := reachIn_iff_reflTransGen.1 hr
    exact reachIn_mono (hk.trans_eq (Fintype.card_fin N'.size)) hra

private theorem dualEdgeInd_evalOnP_eq_one_of_cutColor {r m N : ℕ}
    {hN : 2 + nDual r * m ≤ N} (P : Fin (nDual r) → Fin m)
    (C' : (Fin (nDual r) × Fin m) → Bool) (i : Fin (nDual r + 1))
    (hu : cutColor hN C' (pathNode hN P i.castSucc) = false)
    (hv : cutColor hN C' (pathNode hN P i.succ) = true) :
    dualEdgeInd r i (evalOnP P C') = 1 := by
  by_cases hi0 : i.val = 0
  · rw [dualEdgeInd_zero hi0]
    have his : i.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hi0])
    have hnod : pathNode hN P ⟨1, by omega⟩ =
        layerVertexFin hN ⟨0, by have := two_le_nDual r; omega⟩
          (P ⟨0, by have := two_le_nDual r; omega⟩) :=
      pathNode_mid hN P ⟨0, by have := two_le_nDual r; omega⟩
    rw [his, hnod, cutColor_layerVertexFin] at hv
    simp [evalOnP, hv]
  · by_cases hilast : i.val = nDual r
    · rw [dualEdgeInd_last hilast]
      have hic : i.castSucc = ⟨(nDual r - 1) + 1, by omega⟩ :=
        Fin.ext (by
          have := two_le_nDual r
          simp only [Fin.val_castSucc, hilast]
          omega)
      rw [hic, pathNode_mid hN P ⟨nDual r - 1, by have := two_le_nDual r; omega⟩,
        cutColor_layerVertexFin] at hu
      simp [evalOnP, hu]
    · rw [dualEdgeInd_mid hi0 hilast]
      have hi2 : i.val < nDual r := by
        have := i.isLt
        omega
      have hic : i.castSucc = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by
        simp only [Fin.val_castSucc]
        omega)
      have his : i.succ = ⟨i.val + 1, by omega⟩ := Fin.ext rfl
      rw [hic, pathNode_mid hN P ⟨i.val - 1, by omega⟩, cutColor_layerVertexFin] at hu
      rw [his, pathNode_mid hN P ⟨i.val, hi2⟩, cutColor_layerVertexFin] at hv
      simp [evalOnP, hu, hv]

private theorem telescoping_edge_factor {r m N : ℕ} {hN : 2 + nDual r * m ≤ N}
    (P : Fin (nDual r) → Fin m) (N' : MonotoneSwitchingNetwork (N * N))
    {u v : Fin N'.size} (hadjP : N'.undirAdj (pathBit hN P) u v) :
    let hReach (a : Fin N'.size) (C : (Fin (nDual r) × Fin m) → Bool) : ℝ :=
      if reachIn (N'.undirAdj (cutBit hN C)) N'.size N'.start a then 1 else 0
    let g (a : Fin N'.size) (C : (Fin (nDual r) × Fin m) → Bool) : ℝ :=
      𝔼 z, hReach a ((cutJ r m P).piecewise C z)
    (𝔼 C, (g u C - g v C) * dualWitness r (evalOnP P C)) = 0 ∨
      ∃ i : Fin (nDual r + 1),
        ∀ C, g u C - g v C = (g u C - g v C) * dualEdgeInd r i (evalOnP P C) := by
  classical
  dsimp only
  rcases hadjP with ⟨e, he, huv, ha⟩
  cases hlab : e.label with
  | none =>
    left
    have heq_reach (C : (Fin (nDual r) × Fin m) → Bool) :
        (if reachIn (N'.undirAdj (cutBit hN C)) N'.size N'.start u then (1 : ℝ) else 0) =
        if reachIn (N'.undirAdj (cutBit hN C)) N'.size N'.start v then 1 else 0 := by
      have hadj : N'.undirAdj (cutBit hN C) u v :=
        ⟨e, he, huv, by simp [MonotoneSwitchingEdge.active, hlab]⟩
      simp only [reachIn_eq_of_undirAdj N' (cutBit hN C) hadj]
    have heq_g (C : (Fin (nDual r) × Fin m) → Bool) :
        (𝔼 z, if reachIn (N'.undirAdj (cutBit hN ((cutJ r m P).piecewise C z))) N'.size
            N'.start u then (1 : ℝ) else 0) -
          (𝔼 z, if reachIn (N'.undirAdj (cutBit hN ((cutJ r m P).piecewise C z))) N'.size
            N'.start v then (1 : ℝ) else 0) = 0 := by
      simp [heq_reach]
    simp [heq_g]
  | some idx =>
    have hidx : pathBit hN P idx = true := by
      simpa [MonotoneSwitchingEdge.active, hlab] using ha
    have hpair : ∃ i : Fin (nDual r + 1),
        (finProdFinEquiv.symm idx).1 = pathNode hN P i.castSucc ∧
        (finProdFinEquiv.symm idx).2 = pathNode hN P i.succ := by
      simpa [pathBit] using hidx
    obtain ⟨i, h1, h2⟩ := hpair
    right
    refine ⟨i, fun C => ?_⟩
    let hReach (a : Fin N'.size) (C' : (Fin (nDual r) × Fin m) → Bool) : ℝ :=
      if reachIn (N'.undirAdj (cutBit hN C')) N'.size N'.start a then 1 else 0
    have hpt (C' : (Fin (nDual r) × Fin m) → Bool) :
        hReach u C' - hReach v C' =
          (hReach u C' - hReach v C') * dualEdgeInd r i (evalOnP P C') := by
      by_cases hact : cutBit hN C' idx = true
      · have hadj : N'.undirAdj (cutBit hN C') u v :=
          ⟨e, he, huv, by simpa [MonotoneSwitchingEdge.active, hlab] using hact⟩
        have heq : hReach u C' = hReach v C' := by
          simp only [hReach, reachIn_eq_of_undirAdj N' (cutBit hN C') hadj]
        simp [heq]
      · have hfalse : cutBit hN C' idx = false := Bool.eq_false_iff.2 hact
        have hcut_endpoints :
            cutColor hN C' (pathNode hN P i.castSucc) = false ∧
            cutColor hN C' (pathNode hN P i.succ) = true := by
          simp only [cutBit, h1, h2, decide_eq_false_iff_not, not_or, Bool.not_eq_true,
            Bool.not_eq_false] at hfalse
          exact hfalse
        rw [dualEdgeInd_evalOnP_eq_one_of_cutColor P C' i hcut_endpoints.1 hcut_endpoints.2,
          mul_one]
    have hg_eq : (𝔼 z, hReach u ((cutJ r m P).piecewise C z)) -
        (𝔼 z, hReach v ((cutJ r m P).piecewise C z)) =
        𝔼 z, (hReach u ((cutJ r m P).piecewise C z) -
          hReach v ((cutJ r m P).piecewise C z)) := by
      simp only [expect_sub_distrib]
    have hpt_pw (z : (Fin (nDual r) × Fin m) → Bool) :
        hReach u ((cutJ r m P).piecewise C z) - hReach v ((cutJ r m P).piecewise C z) =
        (hReach u ((cutJ r m P).piecewise C z) - hReach v ((cutJ r m P).piecewise C z)) *
          dualEdgeInd r i (evalOnP P C) := by
      simpa [evalOnP_piecewise] using hpt ((cutJ r m P).piecewise C z)
    calc (𝔼 z, hReach u ((cutJ r m P).piecewise C z)) -
          (𝔼 z, hReach v ((cutJ r m P).piecewise C z))
        = 𝔼 z, (hReach u ((cutJ r m P).piecewise C z) -
            hReach v ((cutJ r m P).piecewise C z)) := hg_eq
      _ = 𝔼 z, dualEdgeInd r i (evalOnP P C) *
            (hReach u ((cutJ r m P).piecewise C z) -
              hReach v ((cutJ r m P).piecewise C z)) :=
          expect_congr rfl fun z _ => (hpt_pw z).trans (mul_comm _ _)
      _ = dualEdgeInd r i (evalOnP P C) *
            𝔼 z, (hReach u ((cutJ r m P).piecewise C z) -
              hReach v ((cutJ r m P).piecewise C z)) := (mul_expect _ _ _).symm
      _ = ((𝔼 z, hReach u ((cutJ r m P).piecewise C z)) -
            (𝔼 z, hReach v ((cutJ r m P).piecewise C z))) *
            dualEdgeInd r i (evalOnP P C) := by
          rw [← hg_eq, mul_comm]

private theorem expect_telescoping_step_sq_le {r m : ℕ} (hm : 1 ≤ m)
    (P : Fin (nDual r) → Fin m) (f₁ f₂ : ((Fin (nDual r) × Fin m) → Bool) → ℝ)
    (i : Fin (nDual r + 1))
    (hstep : ∀ C, (𝔼 z, f₁ ((cutJ r m P).piecewise C z)) -
        (𝔼 z, f₂ ((cutJ r m P).piecewise C z)) =
      ((𝔼 z, f₁ ((cutJ r m P).piecewise C z)) -
        (𝔼 z, f₂ ((cutJ r m P).piecewise C z))) * dualEdgeInd r i (evalOnP P C)) :
    (𝔼 C, ((𝔼 z, f₁ ((cutJ r m P).piecewise C z)) -
        (𝔼 z, f₂ ((cutJ r m P).piecewise C z))) * dualWitness r (evalOnP P C)) ^ 2 ≤
      (2 * 𝔼 C, hHighPart r f₁ (cutJ r m P) C ^ 2 +
       2 * 𝔼 C, hHighPart r f₂ (cutJ r m P) C ^ 2) *
        (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 2) := by
  have hT_high : 𝔼 C, ((𝔼 z, f₁ ((cutJ r m P).piecewise C z)) -
        (𝔼 z, f₂ ((cutJ r m P).piecewise C z))) * dualWitness r (evalOnP P C) =
      𝔼 C, (hHighPart r f₁ (cutJ r m P) C - hHighPart r f₂ (cutJ r m P) C) *
        (dualEdgeInd r i (evalOnP P C) * dualWitness r (evalOnP P C)) := by
    have hstep' (C : (Fin (nDual r) × Fin m) → Bool) :
        ((𝔼 z, f₁ ((cutJ r m P).piecewise C z)) -
          (𝔼 z, f₂ ((cutJ r m P).piecewise C z))) * dualWitness r (evalOnP P C) =
        ((hLowPart r f₁ (cutJ r m P) C - hLowPart r f₂ (cutJ r m P) C) +
         (hHighPart r f₁ (cutJ r m P) C - hHighPart r f₂ (cutJ r m P) C)) *
          (dualEdgeInd r i (evalOnP P C) * dualWitness r (evalOnP P C)) := by
      conv_lhs => rw [hstep C]
      rw [expect_piecewise_eq_hLow_add_hHigh r f₁, expect_piecewise_eq_hLow_add_hHigh r f₂]
      ring
    simp_rw [hstep', add_mul, sub_mul, expect_add_distrib, expect_sub_distrib,
      expect_hLowPart_mul_dualEdgeInd_mul_dualWitness hm]
    ring
  rw [hT_high]
  have hcs := Finset.expect_mul_sq_le_sq_mul_sq univ
    (fun C => hHighPart r f₁ (cutJ r m P) C - hHighPart r f₂ (cutJ r m P) C)
    (fun C => dualEdgeInd r i (evalOnP P C) * dualWitness r (evalOnP P C))
  have hA : 𝔼 C, (hHighPart r f₁ (cutJ r m P) C - hHighPart r f₂ (cutJ r m P) C) ^ 2 ≤
      2 * 𝔼 C, hHighPart r f₁ (cutJ r m P) C ^ 2 +
      2 * 𝔼 C, hHighPart r f₂ (cutJ r m P) C ^ 2 := by
    have hpt (C : (Fin (nDual r) × Fin m) → Bool) :
        (hHighPart r f₁ (cutJ r m P) C - hHighPart r f₂ (cutJ r m P) C) ^ 2 ≤
        2 * hHighPart r f₁ (cutJ r m P) C ^ 2 + 2 * hHighPart r f₂ (cutJ r m P) C ^ 2 := by
      nlinarith [sq_nonneg (hHighPart r f₁ (cutJ r m P) C + hHighPart r f₂ (cutJ r m P) C)]
    calc 𝔼 C, (hHighPart r f₁ (cutJ r m P) C - hHighPart r f₂ (cutJ r m P) C) ^ 2
        ≤ 𝔼 C, (2 * hHighPart r f₁ (cutJ r m P) C ^ 2 +
            2 * hHighPart r f₂ (cutJ r m P) C ^ 2) := by
          simp only [expect_eq_sum_div_card]
          exact div_le_div_of_nonneg_right (sum_le_sum fun C _ => hpt C) (Nat.cast_nonneg _)
      _ = 2 * 𝔼 C, hHighPart r f₁ (cutJ r m P) C ^ 2 +
            2 * 𝔼 C, hHighPart r f₂ (cutJ r m P) C ^ 2 := by
          simp only [expect_add_distrib, ← mul_expect]
  have hB : 𝔼 C, (dualEdgeInd r i (evalOnP P C) * dualWitness r (evalOnP P C)) ^ 2 ≤
      (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 2) := by
    have hpt (C : (Fin (nDual r) × Fin m) → Bool) :
        (dualEdgeInd r i (evalOnP P C) * dualWitness r (evalOnP P C)) ^ 2 ≤
        dualWitness r (evalOnP P C) ^ 2 := by
      have hind : dualEdgeInd r i (evalOnP P C) ^ 2 ≤ 1 := by
        dsimp only [dualEdgeInd]
        split_ifs <;> norm_num
      calc (dualEdgeInd r i (evalOnP P C) * dualWitness r (evalOnP P C)) ^ 2
          = dualEdgeInd r i (evalOnP P C) ^ 2 * dualWitness r (evalOnP P C) ^ 2 := by ring
        _ ≤ 1 * dualWitness r (evalOnP P C) ^ 2 :=
            mul_le_mul_of_nonneg_right hind (sq_nonneg _)
        _ = dualWitness r (evalOnP P C) ^ 2 := one_mul _
    calc 𝔼 C, (dualEdgeInd r i (evalOnP P C) * dualWitness r (evalOnP P C)) ^ 2
        ≤ 𝔼 C, dualWitness r (evalOnP P C) ^ 2 := by
          simp only [expect_eq_sum_div_card]
          exact div_le_div_of_nonneg_right (sum_le_sum fun C _ => hpt C) (Nat.cast_nonneg _)
      _ = 𝔼 x, dualWitness r x ^ 2 := by
          simp_rw [sq]
          exact expect_evalOnP_mul hm P (dualWitness r) (dualWitness r)
      _ ≤ (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 2) := expect_dualWitness_sq_le r
  exact hcs.trans (mul_le_mul hA hB (expect_nonneg fun _ _ => sq_nonneg _) (by positivity))

private theorem pow_le_sq_size_mul_two_pow_of_undir {r m N : ℕ} (hm : 1 ≤ m)
    (hN : 2 + nDual r * m ≤ N) {f : BooleanFunction (N * N)}
    (hpath : ∀ P : Fin (nDual r) → Fin m, f (pathBit hN P) = true)
    (hcut : ∀ C : (Fin (nDual r) × Fin m) → Bool, f (cutBit hN C) = false)
    (N' : MonotoneSwitchingNetwork (N * N)) (hN' : N'.UndirComputes f) :
    m ^ (r + 1) ≤ N'.size ^ 2 * 2 ^ (3 * (r + 2) ^ 2 + 4) := by
  classical
  let hReach : Fin N'.size → ((Fin (nDual r) × Fin m) → Bool) → ℝ := fun a C =>
    if reachIn (N'.undirAdj (cutBit hN C)) N'.size N'.start a then 1 else 0
  have hb : ∀ a C, |hReach a C| ≤ 1 := fun a C => by
    dsimp only [hReach]
    split_ifs <;> norm_num
  obtain ⟨P, hP⟩ := exists_good_P hm hReach hb
  have hevalP : N'.evalUndir (pathBit hN P) = true := (hN' (pathBit hN P)).trans (hpath P)
  rw [MonotoneSwitchingNetwork.evalUndir_eq_true] at hevalP
  obtain ⟨M, fp, hfp_inj, hfp0, hfpl, hfp_step, -⟩ :=
    exists_injective_reachIn_of_reflTransGen hevalP
  let g : Fin N'.size → ((Fin (nDual r) × Fin m) → Bool) → ℝ := fun a C =>
    𝔼 z, hReach a ((cutJ r m P).piecewise C z)
  have hstart_one : ∀ C, g N'.start C = 1 := fun C => by
    have hr : ∀ C', reachIn (N'.undirAdj (cutBit hN C')) N'.size N'.start N'.start := fun C' =>
      reachIn_mono (Nat.zero_le _) rfl
    simp [g, hReach, hr]
  have htarget_zero : ∀ C, g N'.target C = 0 := fun C => by
    have hnot : ∀ C', ¬ reachIn (N'.undirAdj (cutBit hN C')) N'.size N'.start N'.target :=
      fun C' hr => by
        have ht : N'.evalUndir (cutBit hN C') = true :=
          (N'.evalUndir_eq_true (cutBit hN C')).2 (reachIn_imp_reflTransGen hr)
        rw [hN', hcut C'] at ht
        cases ht
    simp [g, hReach, hnot]
  let T : Fin M → ℝ := fun q =>
    𝔼 C : (Fin (nDual r) × Fin m) → Bool,
      (g (fp q.castSucc) C - g (fp q.succ) C) * dualWitness r (evalOnP P C)
  have hsum_T : ∑ q : Fin M, T q = 1 := by
    simp only [T]
    rw [← expect_sum_comm]
    have htel : ∀ C, ∑ q : Fin M, (g (fp q.castSucc) C - g (fp q.succ) C) *
          dualWitness r (evalOnP P C) =
        (g N'.start C - g N'.target C) * dualWitness r (evalOnP P C) := fun C => by
      rw [← sum_mul, sum_telescoping_path (fun a => g a C) M fp, hfp0, hfpl]
    simp_rw [htel, hstart_one, htarget_zero, sub_zero]
    rw [expect_evalOnP_mul hm P (fun _ => 1) (dualWitness r)]
    simp only [one_mul]
    exact expect_dualWitness_eq_one r
  let F_high : Fin N'.size → ℝ := fun a => 𝔼 C, hHighPart r (hReach a) (cutJ r m P) C ^ 2
  have hT_sq (q : Fin M) : T q ^ 2 ≤
      (2 * F_high (fp q.castSucc) + 2 * F_high (fp q.succ)) *
        (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 2) := by
    rcases telescoping_edge_factor P N' (hfp_step q) with h0 | ⟨i, hstep⟩
    · rw [show T q = 0 from h0, zero_pow two_ne_zero]
      exact mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (expect_nonneg fun _ _ => sq_nonneg _))
        (mul_nonneg (by norm_num) (expect_nonneg fun _ _ => sq_nonneg _))) (by positivity)
    · exact expect_telescoping_step_sq_le hm P _ _ i hstep
  have hsum_high_inj {ι' : Fin M → Fin N'.size} (hinj : Function.Injective ι') :
      ∑ q : Fin M, F_high (ι' q) ≤ ∑ a : Fin N'.size, F_high a :=
    calc ∑ q : Fin M, F_high (ι' q)
        = ∑ a ∈ univ.image ι', F_high a := (sum_image fun _ _ _ _ h => hinj h).symm
      _ ≤ ∑ a : Fin N'.size, F_high a :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
            expect_nonneg fun _ _ => sq_nonneg _
  have hhigh_P : ∑ a : Fin N'.size, F_high a ≤ (N'.size : ℝ) / (m : ℝ) ^ (r + 1) := by
    simp only [F_high, expect_hHighPart_sq]
    exact hP
  have hM_le : M ≤ N'.size := by
    have := Fintype.card_le_of_injective fp hfp_inj
    simp only [Fintype.card_fin] at this
    omega
  have hone : (1 : ℝ) ≤ (N'.size : ℝ) ^ 2 * (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 4) /
      (m : ℝ) ^ (r + 1) := by
    have hsq_sum := sq_sum_le_card_mul_sum_sq (s := univ) (f := T)
    rw [hsum_T, one_pow, card_univ, Fintype.card_fin] at hsq_sum
    have hsum_bound : ∑ q : Fin M, T q ^ 2 ≤
        4 * ((N'.size : ℝ) / (m : ℝ) ^ (r + 1)) * (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 2) := by
      calc ∑ q : Fin M, T q ^ 2
          ≤ ∑ q : Fin M, (2 * F_high (fp q.castSucc) + 2 * F_high (fp q.succ)) *
              (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 2) := sum_le_sum fun q _ => hT_sq q
        _ = (2 * ∑ q : Fin M, F_high (fp q.castSucc) +
             2 * ∑ q : Fin M, F_high (fp q.succ)) *
              (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 2) := by
            rw [← sum_mul, sum_add_distrib, ← mul_sum, ← mul_sum]
        _ ≤ (4 * ((N'.size : ℝ) / (m : ℝ) ^ (r + 1))) * (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 2) := by
            gcongr
            have hcast : ∑ q : Fin M, F_high (fp q.castSucc) ≤ ∑ a : Fin N'.size, F_high a :=
              hsum_high_inj (hfp_inj.comp (Fin.castSucc_injective M))
            have hsucc : ∑ q : Fin M, F_high (fp q.succ) ≤ ∑ a : Fin N'.size, F_high a :=
              hsum_high_inj (hfp_inj.comp (Fin.succ_injective M))
            linarith [hcast, hsucc, hhigh_P]
    calc (1 : ℝ) ≤ (M : ℝ) * ∑ q : Fin M, T q ^ 2 := hsq_sum
      _ ≤ (N'.size : ℝ) * (4 * ((N'.size : ℝ) / (m : ℝ) ^ (r + 1)) *
            (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 2)) := by
          gcongr
      _ = (N'.size : ℝ) ^ 2 * (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 4) / (m : ℝ) ^ (r + 1) := by
          rw [show (3 * (r + 2) ^ 2 + 4 : ℕ) = (3 * (r + 2) ^ 2 + 2) + 2 from rfl, pow_add]
          ring
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ (r + 1) := by positivity
  have hreal : (m : ℝ) ^ (r + 1) ≤ (N'.size : ℝ) ^ 2 * (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 4) :=
    (le_div_iff₀ hm_pos).1 hone |>.trans_eq' (one_mul _)
  exact_mod_cast hreal

/-- **Finite-parameter undirected switching network lower bound for bounded-distance directed
connectivity** [Potechin2017] (`arXiv:0911.0664v7`, Section 5, Lemma 5.7, Corollary 5.10, and
Theorem 5.1 / Corollary 3.34, preprint pp. 39:28--39:31; finite distance-`k` form corresponding to
Theorem 1.13(1), preprint p. 39:6).

Source mapping: [Potechin2017] (Definition 1.9 and Definition 1.10, preprint p. 39:6) bounds the
smallest sound undirected monotone switching network accepting `P_{n,l}` (`n = |V(G) \ {s, t}|`
internal vertices, path length `l ≥ 2`), measured by vertex count `|V(G')|`. Here `N` is the
total vertex count (with `s = 0` and `t = N - 1`), `dirDistStConnectivity N k` is the total
`≤ k`-step reachability function on all `N * N` inputs (`l = k`), `N'` may also use always-active
`none` rectifier edges, and the explicit recursive dual witness gives
`m ^ (r + 1) ≤ N'.size ^ 2 * 2 ^ (3 * (r + 2) ^ 2 + 4)` for `nDual r = 2 ^ (r + 2) - 2` layers
of size `m` (`hN : 2 + nDual r * m ≤ N`) and `k ≥ nDual r + 1`. -/
theorem pow_le_size_undir_dirDistStConnectivity {r m N k : ℕ}
    (hN : 2 + (2 ^ (r + 2) - 2) * m ≤ N) (hk : 2 ^ (r + 2) - 1 ≤ k)
    {N' : MonotoneSwitchingNetwork (N * N)}
    (hN' : N'.UndirComputes (dirDistStConnectivity N k)) :
    m ^ (r + 1) ≤ N'.size ^ 2 * 2 ^ (3 * (r + 2) ^ 2 + 4) := by
  by_cases hzero : m = 0
  · rw [hzero, zero_pow (Nat.succ_ne_zero r)]
    exact Nat.zero_le _
  have hm : 1 ≤ m := by omega
  have hN'd : 2 + nDual r * m ≤ N := hN
  have hkd : nDual r + 1 ≤ k := by
    have := two_le_nDual r
    simp only [nDual] at this ⊢
    omega
  exact pow_le_sq_size_mul_two_pow_of_undir hm hN'd
    (fun P => dirDistStConnectivity_pathBit hN'd hkd P)
    (fun C => dirDistStConnectivity_cutBit hN'd C) N' hN'

private theorem min_lt_two_pow_of_min_log (k N : ℕ) :
    min k N < 2 ^ (15 * (min (Nat.log 2 (k + 1)) (Nat.log 2 N / 15) + 1)) := by
  set d := min (Nat.log 2 (k + 1)) (Nat.log 2 N / 15)
  rcases min_choice (Nat.log 2 (k + 1)) (Nat.log 2 N / 15) with hd_k | hd_N
  · have hk_lt : k + 1 < 2 ^ (d + 1) := by
      rw [show d = Nat.log 2 (k + 1) from hd_k]
      exact Nat.lt_pow_succ_log_self (by decide) (k + 1)
    have hpow_le : 2 ^ (d + 1) ≤ 2 ^ (15 * (d + 1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_le_of_lt (min_le_left k N) (by omega)
  · have hN_lt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
    have hlog_le : Nat.log 2 N + 1 ≤ 15 * (d + 1) := by
      have := Nat.lt_div_mul_add (by decide : 0 < 15) (a := Nat.log 2 N)
      rw [← show d = Nat.log 2 N / 15 from hd_N] at this
      omega
    exact lt_of_le_of_lt (min_le_right k N)
      (lt_of_lt_of_le hN_lt (Nat.pow_le_pow_right (by decide) hlog_le))

private theorem exists_pow_le_quart_size_of_lt_seven {N k : ℕ} (hN45 : 2 ^ 45 ≤ N)
    (hk : 3 ≤ k) (hk7 : k < 7) {N' : MonotoneSwitchingNetwork (N * N)}
    (hN' : N'.UndirComputes (dirDistStConnectivity N k)) :
    ∃ e : ℕ, 1 ≤ e ∧ N ^ e ≤ N'.size ^ 4 ∧
      (1 / (120 * Real.log 2)) * Real.log ((min k N : ℕ) : ℝ) ≤ (e : ℝ) / 4 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNpos : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos 45) hN45
  have hmin_pos : 1 ≤ min k N := le_min (by omega) hNpos
  let m := (N - 2) / 2
  have hN2 : 2 + (2 ^ (0 + 2) - 2) * m ≤ N := by
    have := Nat.mul_div_le (N - 2) 2
    omega
  have hk3 : 2 ^ (0 + 2) - 1 ≤ k := by omega
  have hlb := pow_le_size_undir_dirDistStConnectivity hN2 hk3 hN'
  have hN_le_m : N ≤ 4 * m := by
    have := Nat.lt_div_mul_add (by decide : 0 < 2) (a := N - 2)
    dsimp only [m] at *
    omega
  have hN_sq_le : N ≤ N'.size ^ 2 * 2 ^ 18 :=
    calc N ≤ 4 * m := hN_le_m
      _ ≤ 4 * (N'.size ^ 2 * 2 ^ (3 * (0 + 2) ^ 2 + 4)) :=
          Nat.mul_le_mul_left 4 (by simpa using hlb)
      _ = N'.size ^ 2 * 2 ^ 18 := by ring
  have hN_quart : N ^ 2 ≤ N'.size ^ 4 * N :=
    calc N ^ 2 ≤ (N'.size ^ 2 * 2 ^ 18) ^ 2 := Nat.pow_le_pow_left hN_sq_le 2
      _ = N'.size ^ 4 * 2 ^ 36 := by ring
      _ ≤ N'.size ^ 4 * N := Nat.mul_le_mul_left _ (by
          have : 2 ^ 36 ≤ 2 ^ 45 := Nat.pow_le_pow_right (by decide) (by omega)
          omega)
  have hNS4 : N ^ 1 ≤ N'.size ^ 4 := by
    rw [pow_one]
    exact Nat.le_of_mul_le_mul_right (by simpa [sq] using hN_quart) hNpos
  have hmin_le : ((min k N : ℕ) : ℝ) ≤ (2 : ℝ) ^ 3 := by
    have : min k N ≤ 8 := by omega
    exact_mod_cast this.trans (by decide : 8 ≤ 2 ^ 3)
  have hlog_le : Real.log ((min k N : ℕ) : ℝ) ≤ 3 * Real.log 2 :=
    calc Real.log ((min k N : ℕ) : ℝ)
        ≤ Real.log ((2 : ℝ) ^ 3) := Real.log_le_log (by positivity) hmin_le
      _ = 3 * Real.log 2 := by
          rw [Real.log_pow]
          ring
  have hexp : (1 / (120 * Real.log 2)) * Real.log ((min k N : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) / 4 :=
    calc (1 / (120 * Real.log 2)) * Real.log ((min k N : ℕ) : ℝ)
        ≤ (1 / (120 * Real.log 2)) * (3 * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 3 / 120 := by field_simp
      _ ≤ ((1 : ℕ) : ℝ) / 4 := by norm_num
  exact ⟨1, le_rfl, hNS4, hexp⟩

private theorem le_pow_succ_mul_div_sub_two {d N : ℕ} (hd8 : 8 ≤ 2 ^ d)
    (hm1 : 1 ≤ (N - 2) / (2 ^ d - 2)) :
    N ≤ 2 ^ (d + 1) * ((N - 2) / (2 ^ d - 2)) := by
  let m := (N - 2) / (2 ^ d - 2)
  have hlt := Nat.lt_div_mul_add (by omega : 0 < 2 ^ d - 2) (a := N - 2)
  have hmul1 : N ≤ m * (2 ^ d - 2) + (2 ^ d - 2) + 2 := by
    dsimp only [m]
    omega
  have hmul2 : m * (2 ^ d - 2) + (2 ^ d - 2) + 2 ≤ (m + 1) * 2 ^ d := by
    have hfac : m * (2 ^ d - 2) + (2 ^ d - 2) = (m + 1) * (2 ^ d - 2) := by ring
    rw [hfac]
    have hlin : (m + 1) * (2 ^ d - 2) + 2 * (m + 1) = (m + 1) * 2 ^ d := by
      have hle2 : 2 ≤ 2 ^ d := by omega
      zify [hle2]
      ring
    omega
  calc N ≤ (m + 1) * 2 ^ d := hmul1.trans hmul2
    _ ≤ (2 * m) * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ (d + 1) * m := by
        rw [pow_succ']
        ring

private theorem exists_pow_le_quart_size_of_ge_seven {N k : ℕ} (hN45 : 2 ^ 45 ≤ N)
    (hk7 : 7 ≤ k) {N' : MonotoneSwitchingNetwork (N * N)}
    (hN' : N'.UndirComputes (dirDistStConnectivity N k)) :
    ∃ e : ℕ, 1 ≤ e ∧ N ^ e ≤ N'.size ^ 4 ∧
      (1 / (120 * Real.log 2)) * Real.log ((min k N : ℕ) : ℝ) ≤ (e : ℝ) / 4 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNpos : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos 45) hN45
  have hmin_pos : 1 ≤ min k N := le_min (by omega) hNpos
  let d := min (Nat.log 2 (k + 1)) (Nat.log 2 N / 15)
  have hlog_k : 3 ≤ Nat.log 2 (k + 1) :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).2 (by omega)
  have hlog_N45 : 45 ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by decide) hNpos.ne').2 hN45
  have hd3 : 3 ≤ d := le_min hlog_k (by omega)
  let r := d - 2
  have hrd : r + 2 = d := by omega
  have h15d : 15 * d ≤ Nat.log 2 N := by
    have : d ≤ Nat.log 2 N / 15 := min_le_right _ _
    omega
  have hpow15d : 2 ^ (15 * d) ≤ N :=
    (Nat.pow_le_pow_right (by decide) h15d).trans (Nat.pow_log_le_self 2 hNpos.ne')
  have hd8 : 8 ≤ 2 ^ d :=
    (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hd3)
  have hpow_d_le : 2 ^ (d + 30) ≤ N :=
    (Nat.pow_le_pow_right (by decide) (by omega)).trans hpow15d
  let m := (N - 2) / (2 ^ d - 2)
  have hm1 : 1 ≤ m := by
    refine Nat.div_pos ?_ (by omega)
    have h2d : 2 ^ d ≤ 2 ^ (d + 30) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hN2 : 2 + (2 ^ (r + 2) - 2) * m ≤ N := by
    rw [hrd]
    have := Nat.mul_div_le (N - 2) (2 ^ d - 2)
    dsimp only [m]
    omega
  have hk_bound : 2 ^ (r + 2) - 1 ≤ k := by
    rw [hrd]
    have hpowk : 2 ^ d ≤ k + 1 :=
      (Nat.pow_le_pow_right (by decide) (min_le_left _ _)).trans
        (Nat.pow_log_le_self 2 (by omega))
    omega
  have hlb := pow_le_size_undir_dirDistStConnectivity hN2 hk_bound hN'
  rw [hrd] at hlb
  have hN_le_m : N ≤ 2 ^ (d + 1) * m := le_pow_succ_mul_div_sub_two hd8 hm1
  have hN_pow : N ^ (r + 1) ≤ N'.size ^ 2 * 2 ^ ((d + 1) * (r + 1) + 3 * d ^ 2 + 4) :=
    calc N ^ (r + 1)
        ≤ (2 ^ (d + 1) * m) ^ (r + 1) := Nat.pow_le_pow_left hN_le_m (r + 1)
      _ = 2 ^ ((d + 1) * (r + 1)) * m ^ (r + 1) := by rw [mul_pow, ← pow_mul]
      _ ≤ 2 ^ ((d + 1) * (r + 1)) * (N'.size ^ 2 * 2 ^ (3 * d ^ 2 + 4)) :=
          Nat.mul_le_mul_left _ hlb
      _ = N'.size ^ 2 * 2 ^ ((d + 1) * (r + 1) + 3 * d ^ 2 + 4) := by
          rw [mul_left_comm, ← pow_add, ← add_assoc]
  have hexp_bound : 2 * ((d + 1) * (r + 1) + 3 * d ^ 2 + 4) ≤ 15 * d * (r + 1) := by
    have hr_eq : r + 1 = d - 1 := by omega
    zify [show 1 ≤ d by omega, hr_eq]
    nlinarith [show (3 : ℤ) ≤ d by exact_mod_cast hd3]
  have hN_quart : N ^ (2 * (r + 1)) ≤ N'.size ^ 4 * N ^ (r + 1) :=
    calc N ^ (2 * (r + 1))
        = (N ^ (r + 1)) ^ 2 := by rw [mul_comm, pow_mul]
      _ ≤ (N'.size ^ 2 * 2 ^ ((d + 1) * (r + 1) + 3 * d ^ 2 + 4)) ^ 2 :=
          Nat.pow_le_pow_left hN_pow 2
      _ = N'.size ^ 4 * 2 ^ (2 * ((d + 1) * (r + 1) + 3 * d ^ 2 + 4)) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
          ring
      _ ≤ N'.size ^ 4 * 2 ^ (15 * d * (r + 1)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp_bound)
      _ = N'.size ^ 4 * (2 ^ (15 * d)) ^ (r + 1) := by rw [pow_mul]
      _ ≤ N'.size ^ 4 * N ^ (r + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow15d (r + 1))
  have hNS4 : N ^ (r + 1) ≤ N'.size ^ 4 := by
    have hmul : N ^ (r + 1) * N ^ (r + 1) ≤ N'.size ^ 4 * N ^ (r + 1) := by
      simpa [two_mul, pow_add] using hN_quart
    exact Nat.le_of_mul_le_mul_right hmul (pow_pos hNpos _)
  have hmin_pow30 : ((min k N : ℕ) : ℝ) ≤ (2 : ℝ) ^ (30 * (r + 1)) := by
    have hle : min k N ≤ 2 ^ (30 * (r + 1)) :=
      (min_lt_two_pow_of_min_log k N).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact_mod_cast hle
  have hlog_le : Real.log ((min k N : ℕ) : ℝ) ≤ (30 * ((r + 1 : ℕ) : ℝ)) * Real.log 2 :=
    calc Real.log ((min k N : ℕ) : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (30 * (r + 1))) := Real.log_le_log (by positivity) hmin_pow30
      _ = ((30 * (r + 1) : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ = (30 * ((r + 1 : ℕ) : ℝ)) * Real.log 2 := by
          push_cast
          ring
  have hexp : (1 / (120 * Real.log 2)) * Real.log ((min k N : ℕ) : ℝ) ≤
      ((r + 1 : ℕ) : ℝ) / 4 :=
    calc (1 / (120 * Real.log 2)) * Real.log ((min k N : ℕ) : ℝ)
        ≤ (1 / (120 * Real.log 2)) * ((30 * ((r + 1 : ℕ) : ℝ)) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = ((r + 1 : ℕ) : ℝ) / 4 := by
          field_simp
          ring
  exact ⟨r + 1, by omega, hNS4, hexp⟩

/-- **Unconditional `N ^ Ω(log k)` undirected monotone switching network size lower bound for
distance-`k` directed `s-t` connectivity** [Potechin2010], [Potechin2017] (`arXiv:0911.0664v7`,
Section 1, Theorem 1.13(1), preprint p. 39:6; Section 5, Theorem 5.1, preprint p. 39:28).

Source mapping: [Potechin2017] Theorem 1.13(1) proves
`(1/2) * (n / (64 * (l - 1) ^ 2)) ^ (⌈lg l⌉ / 2) ≤ m(P_{n,l}) ≤ m(P_{n,≤l})` for `n ≥ 1`, `l ≥ 2`.
Here `N` includes `s = 0` and `t = N - 1`, `dirDistStConnectivity N k` replaces the promise
`P_{n,l}` by the total `≤ k`-step reachability function on `N * N` inputs (`k ≥ 3`), `N'` is any
undirected `MonotoneSwitchingNetwork (N * N)` (allowing `none` rectifier edges) with vertex count
`N'.size = |V(G')|`, and for `N ≥ N₀ = 2 ^ 45` the explicit constant `c = 1 / (120 * Real.log 2)`
gives `(N : ℝ) ^ (c * Real.log ((min k N : ℕ) : ℝ)) ≤ (N'.size : ℝ)`. -/
theorem rpow_log_le_size_undir_dirDistStConnectivity :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N k : ℕ, N₀ ≤ N → 3 ≤ k →
      ∀ N' : MonotoneSwitchingNetwork (N * N),
        N'.UndirComputes (dirDistStConnectivity N k) →
        (N : ℝ) ^ (c * Real.log ((min k N : ℕ) : ℝ)) ≤ (N'.size : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / (120 * Real.log 2), by positivity, 2 ^ 45, fun N k hN hk N' hN' => ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos 45) hN
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
  obtain ⟨e, -, hNe_le, hexp⟩ :=
    if hk7 : k < 7 then exists_pow_le_quart_size_of_lt_seven hN hk hk7 hN'
    else exists_pow_le_quart_size_of_ge_seven hN (by omega) hN'
  have hreal_e : ((N : ℝ) ^ e) ^ ((1 : ℝ) / 4) ≤ ((N'.size : ℝ) ^ 4) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hNe_le) (by norm_num)
  have hrhs : ((N'.size : ℝ) ^ 4) ^ ((1 : ℝ) / 4) = (N'.size : ℝ) := by
    rw [← Real.rpow_natCast (N'.size : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hlhs : ((N : ℝ) ^ e) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((e : ℝ) / 4) := by
    rw [← Real.rpow_natCast (N : ℝ) e, ← Real.rpow_mul (Nat.cast_nonneg _), div_eq_mul_inv]
    ring_nf
  calc (N : ℝ) ^ ((1 / (120 * Real.log 2)) * Real.log ((min k N : ℕ) : ℝ))
      ≤ (N : ℝ) ^ ((e : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le h1N hexp
    _ = ((N : ℝ) ^ e) ^ ((1 : ℝ) / 4) := hlhs.symm
    _ ≤ ((N'.size : ℝ) ^ 4) ^ ((1 : ℝ) / 4) := hreal_e
    _ = (N'.size : ℝ) := hrhs

/-- **Unconditional `N ^ Ω(log N)` undirected monotone switching network size lower bound for
directed `s-t` connectivity** [Potechin2010], [Potechin2017] (`arXiv:0911.0664v7`, Section 1,
Corollary 1.12 and Theorem 1.13(2), preprint p. 39:6; Section 5, Theorem 5.1, preprint p. 39:28).

Source mapping: [Potechin2017] Theorem 1.13(2) establishes
`(1/2) * n ^ (lg n / 16 - 3/4) ≤ m(P_n)` for undirected monotone switching networks solving
directed connectivity on `n = |V(G) \ {s, t}|` vertices. Here `dirStConnectivity N`
(`= dirDistStConnectivity N N`) is the total directed `s-t` connectivity predicate from `0` to
`N - 1` on `N * N` inputs, `N'` is any undirected `MonotoneSwitchingNetwork (N * N)` (allowing
`none` rectifier edges) with vertex-count size `N'.size`, and for `N ≥ 2 ^ 45` with
`c = 1 / (120 * Real.log 2) > 0` we obtain `(N : ℝ) ^ (c * Real.log (N : ℝ)) ≤ (N'.size : ℝ)`. -/
theorem rpow_log_le_size_undir_dirStConnectivity :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ N' : MonotoneSwitchingNetwork (N * N),
        N'.UndirComputes (dirStConnectivity N) →
        (N : ℝ) ^ (c * Real.log (N : ℝ)) ≤ (N'.size : ℝ) := by
  obtain ⟨c, hc, N₀, hN₀⟩ := rpow_log_le_size_undir_dirDistStConnectivity
  refine ⟨c, hc, max N₀ 3, fun N hN N' hN' => ?_⟩
  have hN'_dist : N'.UndirComputes (dirDistStConnectivity N N) := by
    rw [dirDistStConnectivity_self]
    exact hN'
  have h := hN₀ N N (le_trans (le_max_left _ _) hN) (le_trans (le_max_right _ _) hN) N' hN'_dist
  simpa [min_self] using h

/-- **`dirStConnBitsLang ∉ MonotoneL`**: no family of polynomially sized undirected monotone
switching networks decides directed `s-t` connectivity [Potechin2010], [Potechin2017]
(`arXiv:0911.0664v7`, Section 1, Remark 1.1 and Theorem 1.13(2), preprint pp. 39:2--39:3, 39:6).

Source mapping: specializes `rpow_log_le_size_undir_dirStConnectivity` to square slice lengths
`len = N * N` (`N ≥ 1`) of `dirStConnBitsLang`, ruling out membership in non-uniform `MonotoneL`
(polynomial vertex-count undirected monotone switching network families, matching the switching-
network definition of non-uniform monotone-`L` in [Potechin2017] Remark 1.1). -/
theorem dirStConnBitsLang_notMem_MonotoneL : dirStConnBitsLang ∉ MonotoneL := by
  rintro ⟨s, hs, hN⟩
  obtain ⟨A, B, hAB⟩ := polynomiallyBounded_iff_le.1 hs
  obtain ⟨c, hc, N₀, hN₀⟩ := rpow_log_le_size_undir_dirStConnectivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℕ := Nat.ceil ((2 * B + 1 : ℝ) / (c * Real.log 2))
  let N : ℕ := max N₀ (max (2 ^ K) (A * 2 ^ B + 2))
  have hN_ge0 : N₀ ≤ N := le_max_left _ _
  have hN_geK : 2 ^ K ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN_geA : A * 2 ^ B + 2 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hN1 : 1 ≤ N := by omega
  obtain ⟨N', hN'c, hN's⟩ := hN (N * N)
  have hcomp : N'.UndirComputes (dirStConnectivity N) := fun x => by
    have h1 := hN'c x
    rwa [slice_dirStConnBitsLang_sq] at h1
  have hlb := hN₀ N hN_ge0 N' hcomp
  have hub_nat : N'.size ≤ A * 2 ^ B * N ^ (2 * B) := by
    have h1 : s (N * N) ≤ A * (N * N + 1) ^ B := hAB (N * N)
    have h2 : N * N + 1 ≤ 2 * N ^ 2 := by
      have : 1 ≤ N * N := Nat.mul_pos hN1 hN1
      nlinarith
    have h3 : (N * N + 1) ^ B ≤ (2 * N ^ 2) ^ B := Nat.pow_le_pow_left h2 B
    calc N'.size ≤ s (N * N) := hN's
      _ ≤ A * (N * N + 1) ^ B := h1
      _ ≤ A * (2 * N ^ 2) ^ B := Nat.mul_le_mul_left A h3
      _ = A * 2 ^ B * N ^ (2 * B) := by rw [mul_pow, ← pow_mul, mul_assoc]
  have hub_real : (N'.size : ℝ) < (N : ℝ) ^ (2 * B + 1 : ℕ) := by
    have hlt_nat : A * 2 ^ B * N ^ (2 * B) < N ^ (2 * B + 1) := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right (by omega : A * 2 ^ B < N) (pow_pos hN1 (2 * B))
    exact_mod_cast lt_of_le_of_lt hub_nat hlt_nat
  have hexp_ge : ((2 * B + 1 : ℕ) : ℝ) ≤ c * Real.log (N : ℝ) := by
    have hK_real : ((2 * B + 1 : ℕ) : ℝ) / (c * Real.log 2) ≤ (K : ℝ) := by
      simpa [K] using Nat.le_ceil (((2 * B + 1 : ℕ) : ℝ) / (c * Real.log 2))
    have hlogN : (K : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have h1 : Real.log ((2 : ℝ) ^ K) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hN_geK)
      rwa [Real.log_pow] at h1
    calc ((2 * B + 1 : ℕ) : ℝ) = c * (((2 * B + 1 : ℕ) : ℝ) / (c * Real.log 2) * Real.log 2) := by
          field_simp
      _ ≤ c * ((K : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_real hlog2_pos.le) hc.le
      _ ≤ c * Real.log (N : ℝ) := mul_le_mul_of_nonneg_left hlogN hc.le
  have hpow_cmp : (N : ℝ) ^ (2 * B + 1 : ℕ) ≤ (N : ℝ) ^ (c * Real.log (N : ℝ)) := by
    rw [← Real.rpow_natCast (N : ℝ) (2 * B + 1)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hexp_ge
  linarith

/-- **Unconditional separation `mL ⊊ mNL`** [Potechin2010], [Potechin2017] (`arXiv:0911.0664v7`,
Section 1, Remark 1.1 and Theorem 1.13(2), preprint pp. 39:2--39:3, 39:6): undirected polynomial-
size monotone switching networks are strictly weaker than directed polynomial-size monotone
switching networks (`MonotoneL ⊂ MonotoneNL`).

Source mapping: pairs the vertex-preserving edge-doubling inclusion `MonotoneL_subset_MonotoneNL`
(`toDir`) with the witnessing slice language `dirStConnBitsLang` (`dirStConnBitsLang_mem_MonotoneNL`
via `dirStConnSwitchingNetwork` of size `≤ N + 2`, versus `dirStConnBitsLang_notMem_MonotoneL`).
As noted in [Potechin2017] Remark 1.1, this separates the non-uniform polynomial switching-network
definitions of `mL` and `mNL`. -/
theorem MonotoneL_ssubset_MonotoneNL : MonotoneL ⊂ MonotoneNL :=
  Set.ssubset_iff_subset_ne.2 ⟨MonotoneL_subset_MonotoneNL, fun heq =>
    dirStConnBitsLang_notMem_MonotoneL (heq ▸ dirStConnBitsLang_mem_MonotoneNL)⟩

end Cslib.Circuits.Monotone

