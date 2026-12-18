/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.SpongeSim

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Tactic.SuppCases

/-!
# Sponge Indifferentiability: Structural Invariants and Good-Execution Consistency

This module defines the structural capacity-tree and partial-bijection invariant `SpongeGoodInv`,
the pending cached-block counter `spongePending`, and pointwise consistency `spongeConsistent` for
`SpongeCoupledState`, and proves that every good final state of `spongeCoupledRun` satisfies
`SpongeGoodInv` and is consistent with every forward-agreeing primitive evaluation
(`spongeCoupledRun_good_inv_and_done`).

It is imported privately by
`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.Sponge` alongside `SpongeSim`.

## Scope

* **Citation status (unregistered helper module):** `[BertoniDaemenPeetersVanAssche2008]` is
  cited as background from bibliographic metadata in `references.bib` only; the primary PDF was not
  inspected locally, so no internal section, theorem, or page locators or `CslibFrontierResults/`
  registrations are claimed here.

## Main definitions

* `Cslib.Crypto.SpongeGoodInv`, `Cslib.Crypto.spongePending`, `Cslib.Crypto.spongeConsistent`:
  structural invariants and consistency.

## Main results

* `Cslib.Crypto.spongeGoodInv_init`, `Cslib.Crypto.spongeCoupled_run_mono`,
  `Cslib.Crypto.spongeFwdStep_preserves_goodInv`, `Cslib.Crypto.spongeCoupledRun_good_inv_and_done`:
  invariant preservation, monotonicity, and final consistency on good coupled runs.

## References

* [G. Bertoni, J. Daemen, M. Peeters, and G. Van Assche, *On the Indifferentiability of the Sponge
  Construction*][BertoniDaemenPeetersVanAssche2008].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Crypto.Sponge Cslib.RandomPermutation
open scoped ENNReal

private theorem spongeWalk_eq_some_absorb {R C : Type} [AddGroup R]
    [DecidableEq R] [DecidableEq C] {f : R × C → R × C} {T : List ((R × C) × (R × C))}
    (hf : ∀ p ∈ T, f p.1 = p.2) {st v : R × C} {bs : List R} (hw : spongeWalk T st bs = some v) :
    bs.foldl (absorbStep f) st = v := by
  induction bs generalizing st with
  | nil =>
    simp only [spongeWalk, Option.some.injEq] at hw
    exact hw
  | cons b bs ih =>
    simp only [spongeWalk, Option.bind_eq_some_iff] at hw
    obtain ⟨st', hl, hrest⟩ := hw
    simp only [List.foldl_cons, absorbStep, hf _ (List.mem_of_lookup_eq_some hl)]
    exact ih hrest

/-- Structural invariant maintained on good sponge executions (`bad = false`). Tracks both domain
and range uniqueness so that `table` is always a partial bijection. -/
structure SpongeGoodInv {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ}
    (pad : M → List R) (st : SpongeCoupledState M R C k) : Prop where
  /-- Recorded table has no duplicate inputs. -/
  table_nodup_dom : st.table.Pairwise (fun a b => a.1 ≠ b.1)
  /-- Recorded table has no duplicate outputs (partial bijection). -/
  table_nodup_rng : st.table.Pairwise (fun a b => a.2 ≠ b.2)
  /-- Per-block `F`-cache has no duplicate `(m, j)` keys. -/
  cacheF_nodup : st.cacheF.Pairwise (fun a b => a.1 ≠ b.1)
  /-- Initial capacity `0` maps to `(0, [])`. -/
  capTree_zero : st.capTree 0 = some (0, [])
  /-- Every capacity in `capTree` is `0` or a table output capacity. -/
  capTree_dom : ∀ c, (st.capTree c).isSome →
    c = 0 ∨ ∃ p ∈ st.table, let (_, (_, outC)) := p; outC = c
  /-- Every `capTree` entry walks from `(0, 0)` in `table`. -/
  capTree_walk : ∀ c r blks, st.capTree c = some (r, blks) →
    spongeWalk st.table (0, 0) blks = some (r, c)
  /-- Every table transition from a `capTree` node extends `capTree`. -/
  capTree_step : ∀ c r blks b y, st.capTree c = some (r, blks) →
    st.table.lookup (r + b, c) = some y → st.capTree y.2 = some (y.1, blks ++ [b])
  /-- Every completed `(m, j)` sponge position matches `cacheF`. -/
  completed_eq_cache : ∀ m (j : Fin (k + 1)) v,
    spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0) = some v →
    st.cacheF.lookup (m, j) = some v.1
  /-- Every cached `(m, j)` not yet completed in `table` has `m ∈ hQueries`. -/
  pending_in_hQueries : ∀ m (j : Fin (k + 1)), (st.cacheF.lookup (m, j)).isSome →
    (spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0)).isNone → m ∈ st.hQueries
  /-- Every message in `hQueries` has all `k + 1` output blocks cached in `cacheF`. -/
  hQueries_in_cache : ∀ m ∈ st.hQueries, ∀ j : Fin (k + 1), (st.cacheF.lookup (m, j)).isSome

/-- Number of cached `(m, j)` blocks whose sponge path is not yet completed in `table`. -/
@[expose] def spongePending {M R C : Type} [AddGroup R] [Zero C] [DecidableEq R] [DecidableEq C]
    {k : ℕ} (pad : M → List R) (st : SpongeCoupledState M R C k) : ℕ :=
  (st.cacheF.filter fun ((m, j), _) =>
    (spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0)).isNone).length

/-- Pointwise consistency of coupled state `st` with a deterministic primitive `eval`. -/
@[expose] def spongeConsistent {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} (pad : M → List R)
    (eval : PermQuery (R × C) → R × C) (st : SpongeCoupledState M R C k) : Prop :=
  st.bad = false ∧
  SpongeGoodInv pad st ∧
  (∀ p ∈ st.table, eval (.forward p.1) = p.2) ∧
  (∀ p ∈ st.cacheF, let ((m, j), r) := p; spongeEval (fun x => eval (.forward x)) pad k m j = r)

theorem spongeGoodInv_init {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} (pad : M → List R) (hpad : IsSpongePadding pad) :
    SpongeGoodInv pad (spongeCoupledInit (M := M) (R := R) (C := C) (k := k)) where
  table_nodup_dom := List.Pairwise.nil
  table_nodup_rng := List.Pairwise.nil
  cacheF_nodup := List.Pairwise.nil
  capTree_zero := by simp [spongeCoupledInit]
  capTree_dom c hc := by
    simp only [spongeCoupledInit] at hc
    by_cases h : c = 0
    · exact Or.inl h
    · simp [h] at hc
  capTree_walk c r blks hc := by
    simp only [spongeCoupledInit] at hc
    split_ifs at hc with h
    · cases hc
      subst h
      rfl
  capTree_step _ _ _ _ _ _ hl := by simp [spongeCoupledInit] at hl
  completed_eq_cache m j v hw := by
    cases h : pad m with
    | nil => exact absurd h (hpad.ne_nil m)
    | cons b bs => simp [spongeCoupledInit, h, spongeWalk] at hw
  pending_in_hQueries _ _ hc _ := by simp [spongeCoupledInit] at hc
  hQueries_in_cache _ hm := by simp [spongeCoupledInit] at hm

private theorem spongeGoodInv_walk_capTree {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {blks : List R} {v : R × C} (hw : spongeWalk st.table (0, 0) blks = some v) :
    st.capTree v.2 = some (v.1, blks) := by
  induction blks using List.reverseRecOn generalizing v with
  | nil =>
    simp only [spongeWalk, Option.some.injEq] at hw
    subst hw
    exact hinv.capTree_zero
  | append_singleton a b ih =>
    rw [spongeWalk_concat, Option.bind_eq_some_iff] at hw
    obtain ⟨u, hu, hl⟩ := hw
    exact hinv.capTree_step u.2 u.1 a b v (ih hu) hl

private theorem spongeFresh_capTree_none {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {c : C} (hfresh : ¬spongeTouchedCap st.table c) : st.capTree c = none := by
  cases h : st.capTree c with
  | none => rfl
  | some _ =>
    rcases hinv.capTree_dom c (by simp [h]) with rfl | ⟨q, hq, hqeq⟩
    · exact absurd rfl fun h => hfresh (Or.inl h)
    · exact absurd (by simpa using hqeq : q.2.2 = c) fun h => hfresh (Or.inr ⟨q, hq, Or.inr h⟩)

theorem spongeWalk_cons_fwd {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hfresh : ¬spongeTouchedCap st.table y.2)
    {blks : List R} {v : R × C} (hw : spongeWalk ((x, y) :: st.table) (0, 0) blks = some v) :
    spongeWalk st.table (0, 0) blks = some v ∨
      (∃ prevR pref, st.capTree x.2 = some (prevR, pref) ∧
        blks = pref ++ [-prevR + x.1] ∧ v = y) := by
  have hy_dom : ∀ q ∈ st.table, q.1.2 ≠ y.2 := fun q hq h => hfresh (Or.inr ⟨q, hq, Or.inl h⟩)
  have hy_tree := spongeFresh_capTree_none hinv hfresh
  induction blks using List.reverseRecOn generalizing v with
  | nil => exact Or.inl hw
  | append_singleton a b ih =>
    rw [spongeWalk_concat, Option.bind_eq_some_iff] at hw
    obtain ⟨u, hu, hl⟩ := hw
    rcases ih hu with huold | ⟨prevR, pref, htx, rfl, huy⟩
    · by_cases heq : (u.1 + b, u.2) = x
      · obtain ⟨hr, hc⟩ := Prod.mk.inj heq
        have hb : b = -u.1 + x.1 := by rw [← hr, neg_add_cancel_left]
        simp only [heq, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl
        exact Or.inr ⟨u.1, a, hc ▸ spongeGoodInv_walk_capTree hinv huold, by rw [hb], hl.symm⟩
      · have hbeq : ((u.1 + b, u.2) == x) = false := beq_eq_false_iff_ne.mpr heq
        simp only [List.lookup_cons, hbeq] at hl
        refine Or.inl ?_
        rw [spongeWalk_concat, huold]
        exact hl
    · rw [huy] at hl
      by_cases heq : (y.1 + b, y.2) = x
      · exfalso
        have hc : x.2 = y.2 := (Prod.mk.inj heq).2.symm
        rw [hc, hy_tree] at htx
        cases htx
      · have hbeq : ((y.1 + b, y.2) == x) = false := beq_eq_false_iff_ne.mpr heq
        simp only [List.lookup_cons, hbeq] at hl
        exact absurd rfl (hy_dom _ (List.mem_of_lookup_eq_some hl))

theorem spongeWalk_cons_inv {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hfresh : ¬spongeTouchedCap st.table x.2) (blks : List R) :
    spongeWalk ((x, y) :: st.table) (0, 0) blks = spongeWalk st.table (0, 0) blks := by
  induction blks using List.reverseRecOn with
  | nil => rfl
  | append_singleton a b ih =>
    rw [spongeWalk_concat, spongeWalk_concat, ih]
    cases hw : spongeWalk st.table (0, 0) a with
    | none => rfl
    | some u =>
      have hne : (u.1 + b, u.2) ≠ x := fun heq => by
        have hc : u.2 = x.2 := (Prod.mk.inj heq).2
        have hct := spongeGoodInv_walk_capTree hinv hw
        rcases hinv.capTree_dom u.2 (by simp [hct]) with h0 | ⟨q, hq, hqc⟩
        · exact hfresh (Or.inl (hc.symm.trans h0))
        · exact hfresh (Or.inr ⟨q, hq, Or.inr ((by simpa using hqc : q.2.2 = u.2).trans hc)⟩)
      simp only [Option.bind_some, List.lookup_cons, beq_eq_false_iff_ne.mpr hne]

private theorem spongeGoodInv_fwd_tree_walk {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hx : st.table.lookup x = none) (hfresh : ¬spongeTouchedCap st.table y.2)
    (capTree' : C → Option (R × List R))
    (hcap_eq : capTree' = match st.capTree x.2 with
      | some (prevR, pref) => spongeUpdateCapTree st.capTree y (pref ++ [-prevR + x.1])
      | none => st.capTree) :
    capTree' 0 = some (0, []) ∧
      (∀ c, (capTree' c).isSome → c = 0 ∨ ∃ p ∈ (x, y) :: st.table, p.2.2 = c) ∧
      (∀ c r blks, capTree' c = some (r, blks) →
        spongeWalk ((x, y) :: st.table) (0, 0) blks = some (r, c)) := by
  have hy_zero : y.2 ≠ 0 := fun h => hfresh (Or.inl h)
  have hy_tree := spongeFresh_capTree_none hinv hfresh
  subst hcap_eq
  refine ⟨?_, ?_, ?_⟩
  · cases st.capTree x.2 with
    | none => exact hinv.capTree_zero
    | some _ => simp [spongeUpdateCapTree, hy_tree, Function.update_of_ne hy_zero.symm,
        hinv.capTree_zero]
  · intro c hc
    cases hct : st.capTree x.2 with
    | none =>
      simp only [hct] at hc
      exact (hinv.capTree_dom c hc).imp id fun ⟨q, hq, h⟩ => ⟨q, List.mem_cons_of_mem _ hq, h⟩
    | some _ =>
      simp only [hct, spongeUpdateCapTree, hy_tree] at hc
      by_cases hcy : c = y.2
      · exact Or.inr ⟨(x, y), List.mem_cons_self, hcy.symm⟩
      · rw [Function.update_of_ne hcy] at hc
        exact (hinv.capTree_dom c hc).imp id fun ⟨q, hq, h⟩ => ⟨q, List.mem_cons_of_mem _ hq, h⟩
  · intro c r blks htr
    cases hct : st.capTree x.2 with
    | none =>
      simp only [hct] at htr
      exact spongeWalk_cons_preserve hx (hinv.capTree_walk _ _ _ htr)
    | some pair =>
      rcases pair with ⟨prevR, pref⟩
      simp only [hct, spongeUpdateCapTree, hy_tree] at htr
      by_cases hcy : c = y.2
      · subst hcy
        simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at htr
        obtain ⟨rfl, rfl⟩ := htr
        rw [spongeWalk_concat, spongeWalk_cons_preserve hx (hinv.capTree_walk x.2 prevR pref hct)]
        simp [add_neg_cancel_left]
      · rw [Function.update_of_ne hcy] at htr
        exact spongeWalk_cons_preserve hx (hinv.capTree_walk c r blks htr)

private theorem spongeGoodInv_fwd_tree_step {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hfresh : ¬spongeTouchedCap st.table y.2) (capTree' : C → Option (R × List R))
    (hcap_eq : capTree' = match st.capTree x.2 with
      | some (prevR, pref) => spongeUpdateCapTree st.capTree y (pref ++ [-prevR + x.1])
      | none => st.capTree) :
    ∀ c r blks b w, capTree' c = some (r, blks) →
      ((x, y) :: st.table).lookup (r + b, c) = some w →
      capTree' w.2 = some (w.1, blks ++ [b]) := by
  have hy_dom : ∀ q ∈ st.table, q.1.2 ≠ y.2 := fun q hq h => hfresh (Or.inr ⟨q, hq, Or.inl h⟩)
  have hy_rng : ∀ q ∈ st.table, q.2.2 ≠ y.2 := fun q hq h => hfresh (Or.inr ⟨q, hq, Or.inr h⟩)
  have hy_tree := spongeFresh_capTree_none hinv hfresh
  subst hcap_eq
  intro c r blks b w htr hl
  have hcy : c ≠ y.2 := fun hcy => by
    rw [hcy] at htr hl
    by_cases heq : (r + b, y.2) = x
    · have hxc : x.2 = y.2 := (Prod.mk.inj heq).2.symm
      rw [hxc, hy_tree] at htr
      simp [hy_tree] at htr
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr heq] at hl
      exact hy_dom _ (List.mem_of_lookup_eq_some hl) rfl
  have htr0 : st.capTree c = some (r, blks) := by
    cases hct : st.capTree x.2 with
    | none => simpa [hct] using htr
    | some _ => simpa [hct, spongeUpdateCapTree, hy_tree, Function.update_of_ne hcy] using htr
  by_cases heq : (r + b, c) = x
  · obtain ⟨hr, hc⟩ := Prod.mk.inj heq
    have hb : b = -r + x.1 := by rw [← hr, neg_add_cancel_left]
    simp only [heq, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl
    subst hl
    rw [← hc, htr0]
    simp [spongeUpdateCapTree, hy_tree, hb]
  · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr heq] at hl
    have hw0 := hinv.capTree_step c r blks b w htr0 hl
    have hwy : w.2 ≠ y.2 := hy_rng _ (List.mem_of_lookup_eq_some hl)
    cases st.capTree x.2 with
    | none => exact hw0
    | some _ => simp [spongeUpdateCapTree, hy_tree, Function.update_of_ne hwy, hw0]

private theorem spongeGoodInv_cons_fwd {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hx : st.table.lookup x = none) (hfresh : ¬spongeTouchedCap st.table y.2)
    (cf' : List ((M × Fin (k + 1)) × R)) (capTree' : C → Option (R × List R)) (b' : Bool)
    (hcap_eq : capTree' = match st.capTree x.2 with
      | some (prevR, pref) => spongeUpdateCapTree st.capTree y (pref ++ [-prevR + x.1])
      | none => st.capTree)
    (hcf_nodup : cf'.Pairwise (fun a b => a.1 ≠ b.1))
    (hcf_old : ∀ mj v, st.cacheF.lookup mj = some v → cf'.lookup mj = some v)
    (hcf_match : ∀ prevR pref m (j : Fin (k + 1)), st.capTree x.2 = some (prevR, pref) →
      spongeDecodePos k padInv (pref ++ [-prevR + x.1]) = some (m, j) →
      cf'.lookup (m, j) = some y.1)
    (hcf_new : ∀ m (j : Fin (k + 1)), (cf'.lookup (m, j)).isSome →
      (st.cacheF.lookup (m, j)).isSome ∨
        ∃ prevR pref, st.capTree x.2 = some (prevR, pref) ∧
          pad m ++ List.replicate j.val 0 = pref ++ [-prevR + x.1]) :
    SpongeGoodInv pad
      { st with cacheF := cf', table := (x, y) :: st.table, capTree := capTree', bad := b' } := by
  obtain ⟨ht0, htd, htw⟩ := spongeGoodInv_fwd_tree_walk hinv hx hfresh capTree' hcap_eq
  have hts := spongeGoodInv_fwd_tree_step hinv hfresh capTree' hcap_eq
  refine {
    table_nodup_dom := List.pairwise_cons.mpr
      ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hx q hq), hinv.table_nodup_dom⟩
    table_nodup_rng := List.pairwise_cons.mpr
      ⟨fun q hq heq => hfresh (Or.inr ⟨q, hq, Or.inr (congrArg Prod.snd heq).symm⟩),
        hinv.table_nodup_rng⟩
    cacheF_nodup := hcf_nodup, capTree_zero := ht0, capTree_dom := htd
    capTree_walk := htw, capTree_step := hts
    completed_eq_cache := fun m j v hw => by
      rcases spongeWalk_cons_fwd hinv hfresh hw with hold | ⟨prevR, pref, htx, hblks, rfl⟩
      · exact hcf_old (m, j) v.1 (hinv.completed_eq_cache m j v hold)
      · exact hcf_match prevR pref m j htx
          ((spongeDecodePos_eq_some_iff hpad hpadInv k _ m j).mpr hblks.symm)
    pending_in_hQueries := fun m j hlu hnone => by
      rcases hcf_new m j hlu with hold_cf | ⟨prevR, pref, htx, hblks⟩
      · have hold_none : (spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0)).isNone := by
          cases hw : spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0) with
          | none => rfl
          | some v => simp [spongeWalk_cons_preserve hx hw] at hnone
        exact hinv.pending_in_hQueries m j hold_cf hold_none
      · exfalso
        have hdone : spongeWalk ((x, y) :: st.table) (0, 0) (pad m ++ List.replicate j.val 0) =
            some y := by
          rw [hblks, spongeWalk_concat,
            spongeWalk_cons_preserve hx (hinv.capTree_walk x.2 prevR pref htx)]
          simp [add_neg_cancel_left]
        simp [hdone] at hnone
    hQueries_in_cache := fun m hm j => by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hinv.hQueries_in_cache m hm j)
      simp [hcf_old (m, j) v hv]
  }

private theorem spongeGoodInv_cons_inv {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hy : invLookup st.table y = none) (hfresh : ¬spongeTouchedCap st.table x.2)
    (b' : Bool) :
    SpongeGoodInv pad { st with table := (x, y) :: st.table, bad := b' } := by
  have hx : st.table.lookup x = none :=
    List.lookup_eq_none_of_forall_ne fun q hq heq =>
      hfresh (Or.inr ⟨q, hq, Or.inl (congrArg Prod.snd heq.symm).symm⟩)
  have hwalk := spongeWalk_cons_inv hinv (y := y) hfresh
  refine {
    table_nodup_dom := List.pairwise_cons.mpr
      ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hx q hq), hinv.table_nodup_dom⟩
    table_nodup_rng := List.pairwise_cons.mpr
      ⟨fun q hq => (invLookup_eq_none_iff.mp hy q hq).symm, hinv.table_nodup_rng⟩
    cacheF_nodup := hinv.cacheF_nodup, capTree_zero := hinv.capTree_zero
    capTree_dom := fun c hc => (hinv.capTree_dom c hc).imp id fun ⟨q, hq, h⟩ =>
      ⟨q, List.mem_cons_of_mem _ hq, h⟩
    capTree_walk := fun c r blks htr => by
      rw [hwalk]
      exact hinv.capTree_walk c r blks htr
    capTree_step := fun c r blks b w htr hl => by
      have hne : (r + b, c) ≠ x := fun heq => by
        have hc : c = x.2 := (Prod.mk.inj heq).2
        rcases hinv.capTree_dom c (Option.isSome_iff_exists.mpr ⟨_, htr⟩) with h0 | ⟨q, hq, hqc⟩
        · exact hfresh (Or.inl (hc.symm.trans h0))
        · exact hfresh (Or.inr ⟨q, hq, Or.inr ((by simpa using hqc : q.2.2 = c).trans hc)⟩)
      simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hne] at hl
      exact hinv.capTree_step c r blks b w htr hl
    completed_eq_cache := fun m j v hw => hinv.completed_eq_cache m j v (by rwa [hwalk] at hw)
    pending_in_hQueries := fun m j hc hn => hinv.pending_in_hQueries m j hc (by rwa [hwalk] at hn)
    hQueries_in_cache := hinv.hQueries_in_cache
  }

private theorem spongeInsertMissing_nodup {M R : Type} [DecidableEq M] {k : ℕ}
    (m : M) (d : Fin (k + 1) → R) {c : List ((M × Fin (k + 1)) × R)}
    (hnd : c.Pairwise (fun a b => a.1 ≠ b.1)) :
    (spongeInsertMissing m d c).Pairwise (fun a b => a.1 ≠ b.1) := by
  let step := fun (acc : List ((M × Fin (k + 1)) × R)) (j : Fin (k + 1)) =>
    match acc.lookup (m, j) with | some _ => acc | none => ((m, j), d j) :: acc
  have hfold : ∀ (js : List (Fin (k + 1))) (acc : List ((M × Fin (k + 1)) × R)),
      acc.Pairwise (fun a b => a.1 ≠ b.1) →
        (js.foldl step acc).Pairwise (fun a b => a.1 ≠ b.1) := by
    intro js
    induction js with
    | nil =>
      intro _ h
      exact h
    | cons j₀ js ih =>
      intro acc hacc
      rw [List.foldl_cons]
      apply ih
      dsimp only [step]
      cases hlu : acc.lookup (m, j₀) with
      | some _ => exact hacc
      | none =>
        exact List.pairwise_cons.mpr
          ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hlu q hq), hacc⟩
  exact hfold (List.finRange (k + 1)) c hnd

private theorem spongePhase1_preserves_goodInv_H {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} {padInv : List R → Option M} (m : M)
    (st : SpongeCoupledState M R C k) (hinv : SpongeGoodInv pad st)
    (d : Fin (k + 1) → R) (st' : SpongeCoupledState M R C k)
    (hmem : (d, st') ∈ (spongePhase1Handler k padInv (.inr (.inl m)) st).support) :
    SpongeGoodInv pad st' := by
  simp only [spongePhase1Handler, PMF.mem_support_map_iff] at hmem
  obtain ⟨d', hd', hpair⟩ := hmem
  cases hpair
  have hagree : ∀ j r, st.cacheF.lookup (m, j) = some r → d j = r := fun j r hl => by
    have h := (Probability.PMF.mem_support_pi_iff _ _).mp hd' j
    simp only [hl, PMF.mem_support_pure_iff] at h
    exact h
  obtain ⟨hall, hother, _, _⟩ := spongeInsertMissing_lookup m d st.cacheF hagree
  exact {
    table_nodup_dom := hinv.table_nodup_dom, table_nodup_rng := hinv.table_nodup_rng
    cacheF_nodup := spongeInsertMissing_nodup m d hinv.cacheF_nodup
    capTree_zero := hinv.capTree_zero, capTree_dom := hinv.capTree_dom
    capTree_walk := hinv.capTree_walk, capTree_step := hinv.capTree_step
    completed_eq_cache := fun m' j v hw => by
      dsimp only [spongeStepH] at hw ⊢
      have hold := hinv.completed_eq_cache m' j v hw
      by_cases hmm : m' = m
      · rw [hmm, hall j, hagree j v.1 (hmm ▸ hold)]
      · rw [hother m' j hmm]
        exact hold
    pending_in_hQueries := fun m' j hlu hn => by
      dsimp only [spongeStepH] at hlu hn ⊢
      by_cases hmm : m' = m
      · exact hmm ▸ List.mem_cons_self
      · rw [hother m' j hmm] at hlu
        exact List.mem_cons_of_mem _ (hinv.pending_in_hQueries m' j hlu hn)
    hQueries_in_cache := fun m' hm' j => by
      dsimp only [spongeStepH] at hm' ⊢
      rcases List.mem_cons.mp hm' with rfl | hr
      · simp [hall j]
      · by_cases hmm : m' = m
        · simp [hmm, hall j]
        · rw [hother m' j hmm]
          exact hinv.hQueries_in_cache m' hr j
  }

private theorem spongeFwdStep_preserves_goodInv_decode {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (x : R × C) (st : SpongeCoupledState M R C k) (hs : st.bad = false)
    (hinv : SpongeGoodInv pad st) (prevR : R) (pref : List R) (m : M) (j : Fin (k + 1))
    (hl : st.table.lookup x = none) (hct : st.capTree x.2 = some (prevR, pref))
    (hdec : spongeDecodePos k padInv (pref ++ [-prevR + x.1]) = some (m, j))
    (y : R × C) (st' : SpongeCoupledState M R C k)
    (hmem : (y, st') ∈ (spongeCoupledFwdStep k padInv x st).support) (hs' : st'.bad = false) :
    SpongeGoodInv pad st' := by
  unfold spongeCoupledFwdStep at hmem
  simp only [hl, hct, hdec] at hmem
  cases hc : st.cacheF.lookup (m, j) <;> simp only [hc] at hmem
  · supp_cases hmem
    rename_i yr yc
    have hfr : ¬spongeTouchedCap st.table yc := by
      rw [← spongeTouchedCapBool_eq_true_iff]
      simp only [spongeStepFwdDecodeMiss, hs, Bool.false_or] at hs'
      rw [hs']
      exact Bool.false_ne_true
    refine spongeGoodInv_cons_fwd hpad hpadInv hinv hl hfr (((m, j), yr) :: st.cacheF) _ _
      (by simp [hct])
      (List.pairwise_cons.mpr
        ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hc q hq), hinv.cacheF_nodup⟩)
      (fun mj' v hlu => by
        have hne : mj' ≠ (m, j) := fun heq => by
          rw [heq, hc] at hlu
          cases hlu
        rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hne]
        exact hlu)
      (fun pR pr m' j' h1 h2 => by
        rw [hct] at h1
        cases h1
        rw [hdec] at h2
        cases h2
        simp)
      (fun m' j' hlu => by
        by_cases hmj : (m', j') = (m, j)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmj
          exact Or.inr ⟨prevR, pref, hct,
            ((spongeDecodePos_eq_some_iff hpad hpadInv k _ m' j').mp hdec).symm⟩
        · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hmj] at hlu
          exact Or.inl hlu)
  · rename_i yr
    supp_cases hmem
    rename_i yc
    have hfr : ¬spongeTouchedCap st.table yc := by
      rw [← spongeTouchedCapBool_eq_true_iff]
      simp only [spongeStepFwdOnTree, hs, Bool.false_or] at hs'
      rw [hs']
      exact Bool.false_ne_true
    exact spongeGoodInv_cons_fwd hpad hpadInv hinv hl hfr st.cacheF _ _
      (by simp [hct]) hinv.cacheF_nodup (fun _ _ h => h)
      (fun pR pr m' j' h1 h2 => by
        rw [hct] at h1
        cases h1
        rw [hdec] at h2
        cases h2
        exact hc)
      (fun _ _ h => Or.inl h)

theorem spongeFwdStep_preserves_goodInv {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (x : R × C) (st : SpongeCoupledState M R C k) (hs : st.bad = false)
    (hinv : SpongeGoodInv pad st) (y : R × C) (st' : SpongeCoupledState M R C k)
    (hmem : (y, st') ∈ (spongeCoupledFwdStep k padInv x st).support) (hs' : st'.bad = false) :
    SpongeGoodInv pad st' := by
  cases hl : st.table.lookup x with
  | some _ =>
    unfold spongeCoupledFwdStep at hmem
    simp only [hl] at hmem
    supp_cases hmem
    exact hinv
  | none =>
    cases hct : st.capTree x.2 with
    | none =>
      unfold spongeCoupledFwdStep at hmem
      simp only [hl, hct] at hmem
      supp_cases hmem
      rename_i yr yc
      have hfr : ¬spongeTouchedCap st.table yc := by
        rw [← spongeTouchedCapBool_eq_true_iff]
        simp only [spongeStepFwdOffTree, hs, Bool.false_or] at hs'
        rw [hs']
        exact Bool.false_ne_true
      exact spongeGoodInv_cons_fwd hpad hpadInv hinv hl hfr st.cacheF st.capTree _
        (by simp [hct]) hinv.cacheF_nodup (fun _ _ h => h)
        (fun _ _ _ _ h => by
          rw [hct] at h
          simp at h)
        (fun _ _ h => Or.inl h)
    | some pair =>
      rcases pair with ⟨prevR, pref⟩
      cases hdec : spongeDecodePos k padInv (pref ++ [-prevR + x.1]) with
      | some mj =>
        exact spongeFwdStep_preserves_goodInv_decode hpad hpadInv x st hs hinv prevR pref mj.1 mj.2
          hl hct hdec y st' hmem hs'
      | none =>
        unfold spongeCoupledFwdStep at hmem
        simp only [hl, hct, hdec] at hmem
        supp_cases hmem
        rename_i yr yc
        have hfr : ¬spongeTouchedCap st.table yc := by
          rw [← spongeTouchedCapBool_eq_true_iff]
          simp only [spongeStepFwdOnTree, hs, Bool.false_or] at hs'
          rw [hs']
          exact Bool.false_ne_true
        exact spongeGoodInv_cons_fwd hpad hpadInv hinv hl hfr st.cacheF _ _
          (by simp [hct]) hinv.cacheF_nodup (fun _ _ h => h)
          (fun pR pr m j h1 h2 => by
            rw [hct] at h1
            cases h1
            rw [hdec] at h2
            cases h2)
          (fun _ _ h => Or.inl h)

private theorem spongePhase1_step_mono {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (q : ℕ ⊕ (M ⊕ PermQuery (R × C)))
    (st : SpongeCoupledState M R C k)
    (a : probOracleSpec (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) q)
    (st' : SpongeCoupledState M R C k)
    (hp : (a, st') ∈ (spongePhase1Handler k padInv q st).support) :
    (st.bad = true → st'.bad = true) ∧
      (∀ e ∈ st.table, e ∈ st'.table) ∧ (∀ e ∈ st.cacheF, e ∈ st'.cacheF) := by
  rcases q with n | (m | (x | y))
  · simp only [spongePhase1Handler, StateT.lift] at hp
    supp_cases hp
    exact ⟨id, fun _ h => h, fun _ h => h⟩
  · simp only [spongePhase1Handler] at hp
    supp_cases hp
    rename_i d hd
    have hagree : ∀ j r, st.cacheF.lookup (m, j) = some r → d j = r := fun j r hl => by
      have h := (Probability.PMF.mem_support_pi_iff _ _).mp hd j
      simp only [hl, PMF.mem_support_pure_iff] at h
      exact h
    exact ⟨id, fun _ h => h, (spongeInsertMissing_lookup m d st.cacheF hagree).2.2.1⟩
  · have hg := spongeFwdStep_grow k padInv x st (a, st') hp
    exact ⟨hg.2.1, hg.2.2.1, hg.2.2.2.2.1⟩
  · unfold spongePhase1Handler at hp
    cases hi : invLookup st.table y <;> simp only [hi] at hp
    · supp_cases hp
      rename_i xr xc
      exact ⟨fun h => by simp [spongeStepInv, h], fun _ h => List.mem_cons_of_mem _ h,
        fun _ h => h⟩
    · supp_cases hp
      exact ⟨id, fun _ h => h, fun _ h => h⟩

theorem spongeCoupled_run_mono {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    (s0 st' : SpongeCoupledState M R C k) (b : Bool)
    (hmem : (b, st') ∈ (spongeCoupledFrom pad k padInv D s0).support) :
    (s0.bad = true → st'.bad = true) ∧
      (∀ e ∈ s0.table, e ∈ st'.table) ∧ (∀ e ∈ s0.cacheF, e ∈ st'.cacheF) := by
  unfold spongeCoupledFrom at hmem
  supp_cases hmem
  rename_i p1 h1 p2 h2
  rcases p1 with ⟨out, st₁⟩
  rcases p2 with ⟨_, st₂⟩
  have hmon2 := spongePhase2All_mono pad k padInv st₁.hQueries st₁ ((), st₂) h2
  have hmon1 := run_interpret_invariant (spongePhase1Handler k padInv)
    (fun s => (s0.bad = true → s.bad = true) ∧ (∀ e ∈ s0.table, e ∈ s.table) ∧
      (∀ e ∈ s0.cacheF, e ∈ s.cacheF))
    (fun q s ⟨hb, ht, hcf⟩ a s' hp => by
      obtain ⟨hb', ht', hcf'⟩ := spongePhase1_step_mono k padInv q s a s' hp
      exact ⟨fun h => hb' (hb h), fun e he => ht' e (ht e he), fun e he => hcf' e (hcf e he)⟩)
    D s0 ⟨id, fun _ h => h, fun _ h => h⟩ out st₁ h1
  exact ⟨fun h => hmon2.1 (hmon1.1 h), fun e he => hmon2.2.1 e (hmon1.2.1 e he),
    fun e he => hmon2.2.2.1 e (hmon1.2.2 e he)⟩

theorem spongePhase1_preserves_goodInv {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (q : ℕ ⊕ (M ⊕ PermQuery (R × C))) (st : SpongeCoupledState M R C k) (hs : st.bad = false)
    (hinv : SpongeGoodInv pad st)
    (a : probOracleSpec (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) q)
    (st' : SpongeCoupledState M R C k)
    (hmem : (a, st') ∈ (spongePhase1Handler k padInv q st).support) (hs' : st'.bad = false) :
    SpongeGoodInv pad st' := by
  rcases q with n | (m | (x | y))
  · simp only [spongePhase1Handler, StateT.lift] at hmem
    supp_cases hmem
    exact hinv
  · exact spongePhase1_preserves_goodInv_H m st hinv a st' hmem
  · exact spongeFwdStep_preserves_goodInv hpad hpadInv x st hs hinv a st' hmem hs'
  · unfold spongePhase1Handler at hmem
    cases hi : invLookup st.table y <;> simp only [hi] at hmem
    · supp_cases hmem
      rename_i xr xc
      have hfr : ¬spongeTouchedCap st.table xc := by
        rw [← spongeTouchedCapBool_eq_true_iff]
        simp only [spongeStepInv, hs, Bool.false_or] at hs'
        rw [hs']
        exact Bool.false_ne_true
      exact spongeGoodInv_cons_inv hinv hi hfr _
    · supp_cases hmem
      exact hinv

theorem spongePhase2Blocks_preserves_goodInv {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    {pref suf : List R} {cur : R × C} {st : SpongeCoupledState M R C k}
    (hs : st.bad = false) (hinv : SpongeGoodInv pad st)
    (hpref : spongeWalk st.table (0, 0) pref = some cur)
    {x : (R × C) × SpongeCoupledState M R C k}
    (hx : x ∈ ((spongePhase2Blocks k padInv cur suf).run st).support) (hxbad : x.2.bad = false) :
    SpongeGoodInv pad x.2 ∧
      ∀ p, p <+: pref ++ suf → (spongeWalk x.2.table (0, 0) p).isSome := by
  induction suf generalizing pref cur st with
  | nil =>
    simp only [spongePhase2Blocks, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hx
    subst hx
    simp only [List.append_nil]
    refine ⟨hinv, fun p hp => ?_⟩
    obtain ⟨t, ht⟩ := hp
    rw [← ht, spongeWalk_append] at hpref
    cases hw : spongeWalk st.table (0, 0) p <;> simp [hw] at hpref ⊢
  | cons b bs ih =>
    simp only [spongePhase2Blocks, StateT.run_bind, PMF.monad_bind_eq_bind,
      PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy1, hy2⟩ := hx
    have hmon := spongePhase2Blocks_grow k padInv y.1 bs y.2 x hy2
    have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb => by
      rw [hmon.2.1 hb] at hxbad
      exact Bool.noConfusion hxbad
    have hyinv := spongeFwdStep_preserves_goodInv hpad hpadInv (cur.1 + b, cur.2) st hs hinv
      y.1 y.2 hy1 hybad
    have hgrow := spongeFwdStep_grow k padInv (cur.1 + b, cur.2) st y hy1
    have hywalk : spongeWalk y.2.table (0, 0) (pref ++ [b]) = some y.1 := by
      rw [spongeWalk_concat, spongeWalk_mono_of_sub hgrow.2.2.1 hyinv.table_nodup_dom hpref]
      exact (List.lookup_eq_some_iff_mem
        (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hyinv.table_nodup_dom))).mpr
        hgrow.2.2.2.1
    obtain ⟨hxinv, hxpre⟩ := ih hybad hyinv hywalk hy2
    exact ⟨hxinv, fun p hp => hxpre p (by simpa [List.append_assoc] using hp)⟩

private theorem spongePhase2All_preserves_goodInv {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (ms : List M) (st : SpongeCoupledState M R C k) (hs : st.bad = false)
    (hinv : SpongeGoodInv pad st) {x : Unit × SpongeCoupledState M R C k}
    (hx : x ∈ ((spongePhase2All pad k padInv ms).run st).support) (hxbad : x.2.bad = false) :
    SpongeGoodInv pad x.2 ∧
      ∀ m ∈ ms, ∀ j : Fin (k + 1),
        (spongeWalk x.2.table (0, 0) (pad m ++ List.replicate j.val 0)).isSome := by
  induction ms generalizing st with
  | nil =>
    simp only [spongePhase2All, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hx
    subst hx
    exact ⟨hinv, fun _ hm => absurd hm List.not_mem_nil⟩
  | cons m ms ih =>
    simp only [spongePhase2All, StateT.run_bind, PMF.monad_bind_eq_bind,
      PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy1, hy2⟩ := hx
    have hmon := spongePhase2All_mono pad k padInv ms y.2 x hy2
    have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb => by
      rw [hmon.1 hb] at hxbad
      exact Bool.noConfusion hxbad
    obtain ⟨hyinv, hypre⟩ := spongePhase2Blocks_preserves_goodInv hpad hpadInv
      (pref := []) (suf := pad m ++ List.replicate k 0) hs hinv rfl hy1 hybad
    obtain ⟨hxinv, hxms⟩ := ih y.2 hybad hyinv hy2
    refine ⟨hxinv, fun m' hm' j => ?_⟩
    rcases List.mem_cons.mp hm' with rfl | hrest
    · have hpre : pad m' ++ List.replicate j.val 0 <+: [] ++ (pad m' ++ List.replicate k 0) := by
        use List.replicate (k - j.val) 0
        rw [List.nil_append, List.append_assoc, ← List.replicate_add]
        have hj : j.val + (k - j.val) = k := by omega
        rw [hj]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hypre _ hpre)
      simp [spongeWalk_mono_of_sub hmon.2.1 hxinv.table_nodup_dom hv]
    · exact hxms m' hrest j

/-- Every good final state of `spongeCoupledRun` satisfies `SpongeGoodInv` (so its table is a
partial bijection) and is consistent with every `eval` agreeing with its recorded table on forward
queries. -/
theorem spongeCoupledRun_good_inv_and_done {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    {b : Bool} {st : SpongeCoupledState M R C k}
    (hmem : (b, st) ∈ (spongeCoupledRun pad k padInv D).support) (hbad : st.bad = false) :
    SpongeGoodInv pad st ∧
      ∀ eval : PermQuery (R × C) → R × C,
        (∀ p ∈ st.table, eval (.forward p.1) = p.2) → spongeConsistent pad eval st := by
  unfold spongeCoupledRun spongeCoupledFrom at hmem
  supp_cases hmem
  rename_i p1 h1 p2 h2
  rcases p1 with ⟨out, st₁⟩
  rcases p2 with ⟨_, st₂⟩
  have hmon2 := spongePhase2All_mono pad k padInv st₁.hQueries st₁ ((), st₂) h2
  have hb1 : st₁.bad = false := Bool.eq_false_iff.mpr fun hb => by
    rw [hmon2.1 hb] at hbad
    exact Bool.noConfusion hbad
  have hinv1 : SpongeGoodInv pad st₁ :=
    (run_interpret_invariant (spongePhase1Handler k padInv)
      (fun s => s.bad = false → SpongeGoodInv pad s)
      (fun q s hs a s' hp hs' => by
        have hsb : s.bad = false := Bool.eq_false_iff.mpr fun hb => by
          rw [(spongePhase1_step_mono k padInv q s a s' hp).1 hb] at hs'
          exact Bool.noConfusion hs'
        exact spongePhase1_preserves_goodInv hpad hpadInv q s hsb (hs hsb) a s' hp hs')
      D spongeCoupledInit (fun _ => spongeGoodInv_init pad hpad) out st₁ h1) hb1
  obtain ⟨hinv2, hdone⟩ := spongePhase2All_preserves_goodInv hpad hpadInv st₁.hQueries st₁
    hb1 hinv1 h2 hbad
  dsimp only at hbad hinv2 hdone
  refine ⟨hinv2, fun eval heval => ⟨hbad, hinv2, heval, fun ⟨⟨m, j⟩, r⟩ hp => ?_⟩⟩
  have hlu := (List.lookup_eq_some_iff_mem
    (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hinv2.cacheF_nodup))).mpr hp
  dsimp only
  cases hw : spongeWalk st₂.table (0, 0) (pad m ++ List.replicate j.val 0) with
  | some v =>
    have hv := hinv2.completed_eq_cache m j v hw
    have hv1 : v.1 = r := Option.some.inj (hv.symm.trans hlu)
    have h0 : (0 : R × C) = (0, 0) := rfl
    rw [spongeEval_eq_absorb_fst, absorb, h0, spongeWalk_eq_some_absorb heval hw, hv1]
  | none =>
    have hmem_q := hinv2.pending_in_hQueries m j (by simp [hlu]) (by simp [hw])
    have hdone_m := hdone m (hmon2.2.2.2 ▸ hmem_q) j
    simp [hw] at hdone_m

end Cslib.Crypto
