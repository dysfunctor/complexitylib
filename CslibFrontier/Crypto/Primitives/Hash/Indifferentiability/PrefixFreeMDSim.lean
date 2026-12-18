/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMDBasic

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.UntilBad.Quadratic
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Ring

/-!
# Prefix-Free Merkle–Damgård: Two-Phase Coupling, Bad-Event Bound, and Invariants

This module defines the two-phase coupled execution (`mdIndiffCoupledRun`) for prefix-free
Merkle–Damgård indifferentiability, proves that its marginal recovers the ideal game
`(indiffLazyUniformRO, simPrefixFreeMD)` (`mdIndiffCoupledRun_map_fst`), proves the explicit
`Q² / |H|` bad-event upper bound (`mdIndiffCoupledRun_bad_le`), and establishes the structural
tree and cache invariants (`MDIndiffGoodInv`) preserved on good executions
(`mdIndiffCoupledRun_good_inv_and_done`).

It is imported privately by
`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMD` so internal coupling state
and invariants are not re-exported.

## Scope

* **Citation status (unregistered helper module):** `[CoronDodisMalinaudPuniya2005]` is cited as
  background from Crossref/OpenAlex bibliographic metadata only; the primary PDF was not inspected
  locally, so internal theorem, section, and page locators or `CslibFrontierResults/` entries are
  omitted (tracking issue `#5293`).

## Main definitions

* `Cslib.Crypto.MDIndiffCoupledState`, `Cslib.Crypto.mdIndiffPhase1Handler`,
  `Cslib.Crypto.mdIndiffPhase2All`, `Cslib.Crypto.mdIndiffCoupledRun`: two-phase coupled execution.
* `Cslib.Crypto.MDIndiffGoodInv`, `Cslib.Crypto.mdIndiffPending`,
  `Cslib.Crypto.mdIndiffConsistent`: structural invariants and consistency.

## Main results

* `Cslib.Crypto.mdIndiffCoupledRun_map_fst`: coupled marginal equals
  `indiffIdealGame (indiffLazyUniformRO M H) (simPrefixFreeMD iv pfInv) D`.
* `Cslib.Crypto.mdIndiffCoupledRun_bad_le`: explicit `Q² / |H|` bad-event upper bound.
* `Cslib.Crypto.mdIndiffCoupledRun_good_inv_and_done`: good final states satisfy `MDIndiffGoodInv`
  and `mdIndiffConsistent iv pf f st` for every compression function `f` agreeing with `st.table`.

## References

* [J.-S. Coron, Y. Dodis, C. Malinaud, and P. Puniya, *Merkle-Damgård Revisited: How to Construct
  a Hash Function*][CoronDodisMalinaudPuniya2005].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Crypto.PRF
open scoped ENNReal

/-! ### Internal partial table walks, touched values, and coupled state -/

/-- Follow a sequence of compression calls along recorded table `T` from chaining value `h`. -/
@[expose] def mdIndiffWalk {H B : Type} [DecidableEq H] [DecidableEq B]
    (T : List ((H × B) × H)) : H → List B → Option H
  | h, [] => some h
  | h, b :: bs => (T.lookup (h, b)).bind fun h' => mdIndiffWalk T h' bs

private theorem mdIndiffWalk_append {H B : Type} [DecidableEq H] [DecidableEq B]
    (T : List ((H × B) × H)) (h : H) (a b : List B) :
    mdIndiffWalk T h (a ++ b) = (mdIndiffWalk T h a).bind fun h' => mdIndiffWalk T h' b := by
  induction a generalizing h with
  | nil => simp [mdIndiffWalk]
  | cons x xs ih =>
    simp only [List.cons_append, mdIndiffWalk]
    cases T.lookup (h, x) <;> simp [ih]

private theorem mdIndiffWalk_concat {H B : Type} [DecidableEq H] [DecidableEq B]
    (T : List ((H × B) × H)) (h : H) (a : List B) (b : B) :
    mdIndiffWalk T h (a ++ [b]) = (mdIndiffWalk T h a).bind fun h' => T.lookup (h', b) := by
  rw [mdIndiffWalk_append]
  cases mdIndiffWalk T h a <;> simp [mdIndiffWalk]

/-- Chaining values already touched by `iv` or any domain/range entry of `T`. -/
@[expose] def mdIndiffTouched {H B : Type} (iv : H) (T : List ((H × B) × H)) (y : H) : Prop :=
  y = iv ∨ ∃ p ∈ T, let ((src, _), out) := p; src = y ∨ out = y

/-- Decidable boolean test for `mdIndiffTouched`. -/
@[expose] def mdIndiffTouchedBool {H B : Type} [DecidableEq H]
    (iv : H) (T : List ((H × B) × H)) (y : H) : Bool :=
  decide (y = iv) || T.any fun ((src, _), out) => decide (src = y ∨ out = y)

theorem mdIndiffTouchedBool_eq_true_iff {H B : Type} [DecidableEq H]
    (iv : H) (T : List ((H × B) × H)) (y : H) :
    mdIndiffTouchedBool iv T y = true ↔ mdIndiffTouched iv T y := by
  simp [mdIndiffTouchedBool, mdIndiffTouched]

private theorem mdIndiffCard_filter_touched_le {H B : Type} [Fintype H] [DecidableEq H]
    (iv : H) (T : List ((H × B) × H)) :
    (Finset.univ.filter fun y : H => mdIndiffTouchedBool iv T y = true).card ≤
      2 * T.length + 1 := by
  have hsub : (Finset.univ.filter fun y : H => mdIndiffTouchedBool iv T y = true) ⊆
      ({iv} ∪ (T.map fun p => p.1.1).toFinset) ∪ (T.map Prod.snd).toFinset := by
    intro y hy
    rw [Finset.mem_filter, mdIndiffTouchedBool_eq_true_iff] at hy
    rcases hy.2 with rfl | ⟨p, hp, hxy⟩
    · simp
    · rcases (by simpa using hxy : p.1.1 = y ∨ p.2 = y) with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (List.mem_toFinset.mpr (List.mem_map_of_mem hp)))
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hp))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ({iv} ∪ (T.map fun p => p.1.1).toFinset) (T.map Prod.snd).toFinset
  have h3 := Finset.card_union_le {iv} (T.map fun p => p.1.1).toFinset
  have h4 : (T.map fun p => p.1.1).toFinset.card ≤ T.length :=
    (List.toFinset_card_le _).trans (by simp)
  have h5 : (T.map Prod.snd).toFinset.card ≤ T.length :=
    (List.toFinset_card_le _).trans (by simp)
  simp only [Finset.card_singleton] at h3
  omega

/-- Two-phase coupled state for prefix-free Merkle–Damgård indifferentiability. -/
structure MDIndiffCoupledState (M H B : Type) where
  /-- Lazy cache for the ideal random oracle `F`. -/
  cacheF : List (M × H)
  /-- Messages queried by `D` to `H`, completed in Phase 2. -/
  hQueries : List M
  /-- Recorded compression input-output pairs `((h, b), h')`. -/
  table : List ((H × B) × H)
  /-- Partial tree map assigning block paths to reachable non-leaf chaining values. -/
  tree : H → Option (List B)
  /-- Collision bad-event flag. -/
  bad : Bool

/-- Initial coupled state with `iv` mapped to `[]`. -/
@[expose] def mdIndiffCoupledInit {M H B : Type} [DecidableEq H] (iv : H) :
    MDIndiffCoupledState M H B :=
  ⟨[], [], [], fun h => if h = iv then some [] else none, false⟩

/-- Update `tree` upon recording a fresh transition from `p` to `y`. -/
@[expose] def mdIndiffUpdateTree {H B : Type} [DecidableEq H]
    (tree : H → Option (List B)) (p : H × B) (y : H) : H → Option (List B) :=
  match tree p.1 with
  | some pref =>
    match tree y with
    | some _ => tree
    | none => Function.update tree y (some (pref ++ [p.2]))
  | none => tree

/-- Coupled state update after an uncached `H(m)` query returning `z`. -/
@[expose] def mdIndiffStepHMiss {M H B : Type} (st : MDIndiffCoupledState M H B) (m : M) (z : H) :
    MDIndiffCoupledState M H B :=
  { st with cacheF := (m, z) :: st.cacheF, hQueries := m :: st.hQueries }

/-- Coupled state update on a fresh leaf compression call `p` decoding to uncached `m`. -/
@[expose] def mdIndiffStepLeafMiss {M H B : Type} (st : MDIndiffCoupledState M H B)
    (p : H × B) (m : M) (y : H) : MDIndiffCoupledState M H B :=
  { st with cacheF := (m, y) :: st.cacheF, table := (p, y) :: st.table }

/-- Coupled state update on a fresh non-leaf compression call `p` returning `y`. -/
@[expose] def mdIndiffStepNonLeaf {M H B : Type} [DecidableEq H] (iv : H)
    (st : MDIndiffCoupledState M H B) (p : H × B) (y : H) : MDIndiffCoupledState M H B :=
  { st with
    table := (p, y) :: st.table
    tree := mdIndiffUpdateTree st.tree p y
    bad := st.bad || mdIndiffTouchedBool iv st.table y }

/-! ### Coupled execution and ideal marginal -/

/-- Phase 1 coupled handler for prefix-free Merkle–Damgård indifferentiability. -/
@[expose] noncomputable def mdIndiffPhase1Handler {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pfInv : List B → Option M) :
    (q : ℕ ⊕ (M ⊕ (H × B))) →
      StateT (MDIndiffCoupledState M H B) PMF (probOracleSpec (IndiffSpec M H (H × B) H) q)
  | .inl n => StateT.lift (ProbComp.unifOracle n)
  | .inr (.inl m) => fun st =>
      match st.cacheF.lookup m with
      | some z => PMF.pure (z, { st with hQueries := m :: st.hQueries })
      | none => (PMF.uniformOfFintype H).map fun z => (z, mdIndiffStepHMiss st m z)
  | .inr (.inr p) => fun st =>
      match st.table.lookup p with
      | some y => PMF.pure (y, st)
      | none =>
        match st.tree p.1 with
        | some pref =>
          match pfInv (pref ++ [p.2]) with
          | some m =>
            match st.cacheF.lookup m with
            | some y => PMF.pure (y, { st with table := (p, y) :: st.table })
            | none => (PMF.uniformOfFintype H).map fun y => (y, mdIndiffStepLeafMiss st p m y)
          | none => (PMF.uniformOfFintype H).map fun y => (y, mdIndiffStepNonLeaf iv st p y)
        | none => (PMF.uniformOfFintype H).map fun y => (y, mdIndiffStepNonLeaf iv st p y)

/-- Phase 2 completion of a block list starting from chaining value `h`. -/
@[expose] noncomputable def mdIndiffPhase2Blocks {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pfInv : List B → Option M) :
    H → List B → StateT (MDIndiffCoupledState M H B) PMF H
  | h, [] => pure h
  | h, b :: bs => do
    let h' ← mdIndiffPhase1Handler iv pfInv (.inr (.inr (h, b)))
    mdIndiffPhase2Blocks iv pfInv h' bs

private theorem mdIndiffPhase2Blocks_eq_foldlM {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pfInv : List B → Option M) (h : H) (bs : List B) :
    mdIndiffPhase2Blocks iv pfInv h bs =
      bs.foldlM (fun acc b => mdIndiffPhase1Handler iv pfInv (.inr (.inr (acc, b)))) h := by
  induction bs generalizing h with
  | nil => rfl
  | cons b bs ih =>
    simp only [mdIndiffPhase2Blocks, List.foldlM_cons]
    congr 1
    funext h'
    exact ih h'

/-- Phase 2 completion of all recorded `H`-queries `ms`. -/
@[expose] noncomputable def mdIndiffPhase2All {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pf : M → List B) (pfInv : List B → Option M) :
    List M → StateT (MDIndiffCoupledState M H B) PMF Unit
  | [] => pure ()
  | m :: ms => do
    let _ ← mdIndiffPhase2Blocks iv pfInv iv (pf m)
    mdIndiffPhase2All iv pf pfInv ms

private theorem mdIndiffPhase2All_eq_foldlM {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pf : M → List B) (pfInv : List B → Option M) (ms : List M)
    (st : MDIndiffCoupledState M H B) :
    (mdIndiffPhase2All iv pf pfInv ms).run st =
      (ms.foldlM (fun _ m =>
        (fun _ : H => ()) <$> mdIndiffPhase2Blocks iv pfInv iv (pf m)) ()).run st := by
  induction ms generalizing st with
  | nil => rfl
  | cons m ms ih =>
    simp only [mdIndiffPhase2All, List.foldlM_cons, StateT.run_bind, StateT.run_map,
      PMF.monad_map_eq_map, PMF.monad_bind_eq_bind, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun y => ?_)
    exact ih y.2

/-- Two-phase coupled execution starting from state `st`. -/
@[expose] noncomputable def mdIndiffCoupledFrom {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pf : M → List B) (pfInv : List B → Option M)
    (D : IndiffDistinguisher M H (H × B) H) (st : MDIndiffCoupledState M H B) :
    PMF (Bool × MDIndiffCoupledState M H B) :=
  ((interpret (mdIndiffPhase1Handler iv pfInv) D).run st).bind fun (out, st₁) =>
    ((mdIndiffPhase2All iv pf pfInv st₁.hQueries).run st₁).map fun (_, st₂) => (out, st₂)

/-- Full two-phase coupled execution from `mdIndiffCoupledInit iv`. -/
@[expose] noncomputable def mdIndiffCoupledRun {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pf : M → List B) (pfInv : List B → Option M)
    (D : IndiffDistinguisher M H (H × B) H) : PMF (Bool × MDIndiffCoupledState M H B) :=
  mdIndiffCoupledFrom iv pf pfInv D (mdIndiffCoupledInit iv)

private theorem mdIndiffPhase1_map_state_P {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pfInv : List B → Option M) (p : H × B) (st : MDIndiffCoupledState M H B) :
    (mdIndiffPhase1Handler iv pfInv (.inr (.inr p)) st).map
        (fun x => (x.1, (RandomOracle.ofList x.2.cacheF,
          MDIndiffSimState.mk x.2.table x.2.tree))) =
      ((interpret (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (RandomOracle.answer (fun _ => PMF.uniformOfFintype H)))
        ((simPrefixFreeMD iv pfInv).sim p ⟨st.table, st.tree⟩)).run
          (RandomOracle.ofList st.cacheF)).map fun ((r, s'), f') => (r, (f', s')) := by
  unfold mdIndiffPhase1Handler simPrefixFreeMD
  dsimp only
  cases ht : st.table.lookup p with
  | some y => simp [PMF.pure_map]
  | none =>
    dsimp only
    cases htr : st.tree p.1 with
    | none =>
      dsimp only
      rw [run_interpret_bind, ProbOracleComp.run_interpret_sample, ProbComp.eval_uniform]
      simp only [mdIndiffStepNonLeaf, mdIndiffUpdateTree, htr, run_interpret_pure,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map, Function.comp_def,
        PMF.bind_bind, PMF.pure_bind]
    | some pref =>
      dsimp only
      cases hinv : pfInv (pref ++ [p.2]) with
      | none =>
        dsimp only
        rw [run_interpret_bind, ProbOracleComp.run_interpret_sample, ProbComp.eval_uniform]
        simp only [mdIndiffStepNonLeaf, mdIndiffUpdateTree, htr, run_interpret_pure,
          PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map, Function.comp_def,
          PMF.bind_bind, PMF.pure_bind]
        rfl
      | some m =>
        dsimp only
        rw [run_interpret_bind, ProbOracleComp.query, run_interpret_query]
        simp only [run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
        dsimp only [sumHandler]
        cases hc : st.cacheF.lookup m with
        | some y =>
          dsimp only
          have hc' : RandomOracle.ofList st.cacheF m = some y := hc
          rw [RandomOracle.answer_of_some _ _ _ y hc', PMF.pure_bind, PMF.pure_map, PMF.pure_map]
        | none =>
          dsimp only
          have hc' : RandomOracle.ofList st.cacheF m = none := hc
          rw [RandomOracle.answer_of_none _ _ _ hc', PMF.bind_map, PMF.map_bind, PMF.map_comp]
          simp only [Function.comp_def, mdIndiffStepLeafMiss, PMF.map, PMF.pure_bind]
          congr 1
          funext y
          exact congrArg PMF.pure
            (Prod.ext rfl (Prod.ext (RandomOracle.ofList_cons st.cacheF m y) rfl))

private theorem mdIndiffPhase1_map_state {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pfInv : List B → Option M) (D : IndiffDistinguisher M H (H × B) H) :
    ((interpret (mdIndiffPhase1Handler iv pfInv) D).run (mdIndiffCoupledInit iv)).map
        (fun (a, st) => (a, (RandomOracle.ofList st.cacheF,
          MDIndiffSimState.mk st.table st.tree))) =
      (interpret (indiffIdealHandler (indiffLazyUniformRO M H) (simPrefixFreeMD iv pfInv)) D).run
        (fun _ => none, (simPrefixFreeMD iv pfInv).init) := by
  refine run_interpret_map_state (mdIndiffPhase1Handler iv pfInv)
    (indiffIdealHandler (indiffLazyUniformRO M H) (simPrefixFreeMD iv pfInv))
    (fun st => (RandomOracle.ofList st.cacheF, MDIndiffSimState.mk st.table st.tree))
    (fun q st => ?_) D (mdIndiffCoupledInit iv)
  rcases q with n | (m | p)
  · simp [mdIndiffPhase1Handler, indiffIdealHandler, StateT.lift, PMF.map]
  · unfold mdIndiffPhase1Handler indiffIdealHandler
    dsimp only [sumHandler, indiffLazyUniformRO]
    cases hc : st.cacheF.lookup m with
    | some z =>
      dsimp only
      have hc' : RandomOracle.ofList st.cacheF m = some z := hc
      rw [RandomOracle.answer_of_some _ _ _ z hc', PMF.pure_map, PMF.pure_map]
    | none =>
      dsimp only
      have hc' : RandomOracle.ofList st.cacheF m = none := hc
      rw [RandomOracle.answer_of_none _ _ _ hc', PMF.map_comp, PMF.map_comp]
      congr 1
      funext z
      exact Prod.ext rfl (Prod.ext (RandomOracle.ofList_cons st.cacheF m z) rfl)
  · exact mdIndiffPhase1_map_state_P iv pfInv p st

theorem mdIndiffCoupledRun_map_fst {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pf : M → List B) (pfInv : List B → Option M)
    (D : IndiffDistinguisher M H (H × B) H) :
    (mdIndiffCoupledRun iv pf pfInv D).map Prod.fst =
      indiffIdealGame (indiffLazyUniformRO M H) (simPrefixFreeMD iv pfInv) D := by
  unfold mdIndiffCoupledRun mdIndiffCoupledFrom indiffIdealGame
  dsimp only [indiffLazyUniformRO]
  rw [PMF.pure_bind, PMF.map_bind]
  have hconst : (fun x : Bool × MDIndiffCoupledState M H B =>
      (((mdIndiffPhase2All iv pf pfInv x.2.hQueries).run x.2).map fun (_, st') => (x.1, st')).map
        Prod.fst) = fun x => PMF.pure x.1 := by
    funext x
    rw [PMF.map_comp]
    exact PMF.map_const _ _
  rw [hconst]
  have h := congrArg (PMF.map Prod.fst) (mdIndiffPhase1_map_state iv pfInv D)
  rw [PMF.map_comp] at h
  exact h

/-! ### Quadratic bad-event bound for Phase 1 + Phase 2 -/

private theorem mdIndiffUniform_bad_map_le {M H B : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    (iv : H) (T : List ((H × B) × H)) (f : H → MDIndiffCoupledState M H B)
    (hf : ∀ y, (f y).bad = mdIndiffTouchedBool iv T y) :
    ((PMF.uniformOfFintype H).map fun y => (y, f y)).toOuterMeasure {x | x.2.bad = true} ≤
      (2 * T.length + 1 : ℕ) * (Fintype.card H : ℝ≥0∞)⁻¹ := by
  rw [PMF.toOuterMeasure_map_apply]
  have hpre : (fun y => (y, f y)) ⁻¹' {x : H × MDIndiffCoupledState M H B | x.2.bad = true} =
      {y | mdIndiffTouchedBool iv T y = true} := by
    ext y
    simp [hf y]
  rw [hpre, Probability.PMF.toOuterMeasure_uniformOfFintype]
  gcongr
  have hfilt : (Finset.univ.filter fun x : H => x ∈ {y | mdIndiffTouchedBool iv T y = true}) =
      Finset.univ.filter fun y : H => mdIndiffTouchedBool iv T y = true := by
    ext y
    simp
  rw [hfilt]
  exact Nat.cast_le.mpr (mdIndiffCard_filter_touched_le iv T)

private theorem mdIndiffPhase1_P_bad {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pfInv : List B → Option M) (p : H × B)
    (st : MDIndiffCoupledState M H B) (hs : st.bad = false) :
    (mdIndiffPhase1Handler iv pfInv (.inr (.inr p)) st).toOuterMeasure {x | x.2.bad = true} ≤
      (2 * st.table.length + 1 : ℕ) * (Fintype.card H : ℝ≥0∞)⁻¹ := by
  unfold mdIndiffPhase1Handler
  dsimp only
  cases h1 : st.table.lookup p with
  | some y =>
    dsimp only
    simp [hs, PMF.toOuterMeasure_pure_apply]
  | none =>
    dsimp only
    cases h2 : st.tree p.1 with
    | none =>
      dsimp only
      exact mdIndiffUniform_bad_map_le iv st.table _ fun y => by simp [mdIndiffStepNonLeaf, hs]
    | some pref =>
      dsimp only
      cases h3 : pfInv (pref ++ [p.2]) with
      | none =>
        dsimp only
        exact mdIndiffUniform_bad_map_le iv st.table _ fun y => by simp [mdIndiffStepNonLeaf, hs]
      | some m =>
        dsimp only
        cases h4 : st.cacheF.lookup m with
        | some y =>
          dsimp only
          simp [hs, PMF.toOuterMeasure_pure_apply]
        | none =>
          dsimp only
          rw [PMF.toOuterMeasure_map_apply]
          have hpre : (fun y : H => (y, mdIndiffStepLeafMiss st p m y)) ⁻¹'
              {x : H × MDIndiffCoupledState M H B | x.2.bad = true} = ∅ := by
            ext y
            simp [mdIndiffStepLeafMiss, hs]
          rw [hpre]
          simp

private theorem mdIndiffPhase1_P_grow {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pfInv : List B → Option M) (p : H × B)
    (st : MDIndiffCoupledState M H B) {x : H × MDIndiffCoupledState M H B}
    (hx : x ∈ (mdIndiffPhase1Handler iv pfInv (.inr (.inr p)) st).support) :
    x.2.table.length ≤ st.table.length + 1 ∧ x.2.hQueries = st.hQueries := by
  unfold mdIndiffPhase1Handler at hx
  cases h1 : st.table.lookup p with
  | some y =>
    simp only [h1] at hx
    supp_cases hx
    simp
  | none =>
    simp only [h1] at hx
    cases h2 : st.tree p.1 with
    | none =>
      simp only [h2] at hx
      supp_cases hx with ⟨_, rfl⟩
      simp [mdIndiffStepNonLeaf]
    | some pref =>
      simp only [h2] at hx
      cases h3 : pfInv (pref ++ [p.2]) with
      | none =>
        simp only [h3] at hx
        supp_cases hx with ⟨_, rfl⟩
        simp [mdIndiffStepNonLeaf]
      | some m =>
        simp only [h3] at hx
        cases h4 : st.cacheF.lookup m with
        | some y =>
          simp only [h4] at hx
          supp_cases hx
          simp
        | none =>
          simp only [h4] at hx
          supp_cases hx with ⟨_, rfl⟩
          simp [mdIndiffStepLeafMiss]

private theorem mdIndiffPhase1_step_mono {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pfInv : List B → Option M) (q : ℕ ⊕ (M ⊕ (H × B)))
    (st : MDIndiffCoupledState M H B) (a : probOracleSpec (IndiffSpec M H (H × B) H) q)
    (st' : MDIndiffCoupledState M H B)
    (hp : (a, st') ∈ (mdIndiffPhase1Handler iv pfInv q st).support) :
    (st.bad = true → st'.bad = true) ∧
      (∀ e ∈ st.table, e ∈ st'.table) ∧ (∀ e ∈ st.cacheF, e ∈ st'.cacheF) := by
  rcases q with n | (m | p)
  · supp_cases hp [mdIndiffPhase1Handler, StateT.lift]
    exact ⟨id, fun _ h => h, fun _ h => h⟩
  · unfold mdIndiffPhase1Handler at hp
    cases hc : st.cacheF.lookup m with
    | some z =>
      simp only [hc] at hp
      supp_cases hp
      exact ⟨id, fun _ h => h, fun _ h => h⟩
    | none =>
      simp only [hc] at hp
      supp_cases hp
      exact ⟨id, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
  · unfold mdIndiffPhase1Handler at hp
    cases hl : st.table.lookup p with
    | some y =>
      simp only [hl] at hp
      supp_cases hp
      exact ⟨id, fun _ h => h, fun _ h => h⟩
    | none =>
      simp only [hl] at hp
      cases ht : st.tree p.1 with
      | none =>
        simp only [ht] at hp
        supp_cases hp
        exact ⟨fun h => by simp [mdIndiffStepNonLeaf, h], fun _ h => List.mem_cons_of_mem _ h,
          fun _ h => h⟩
      | some pref =>
        simp only [ht] at hp
        cases hi : pfInv (pref ++ [p.2]) with
        | none =>
          simp only [hi] at hp
          supp_cases hp
          exact ⟨fun h => by simp [mdIndiffStepNonLeaf, h], fun _ h => List.mem_cons_of_mem _ h,
            fun _ h => h⟩
        | some m =>
          simp only [hi] at hp
          cases hc : st.cacheF.lookup m with
          | some y =>
            simp only [hc] at hp
            supp_cases hp
            exact ⟨id, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
          | none =>
            simp only [hc] at hp
            supp_cases hp
            exact ⟨id, fun _ h => List.mem_cons_of_mem _ h, fun _ h => List.mem_cons_of_mem _ h⟩

theorem mdIndiffPhase1_P_mem_table {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pfInv : List B → Option M) (p : H × B)
    (st : MDIndiffCoupledState M H B) {x : H × MDIndiffCoupledState M H B}
    (hx : x ∈ (mdIndiffPhase1Handler iv pfInv (.inr (.inr p)) st).support) :
    (p, x.1) ∈ x.2.table := by
  unfold mdIndiffPhase1Handler at hx
  cases h1 : st.table.lookup p with
  | some y =>
    simp only [h1] at hx
    supp_cases hx
    exact List.mem_of_lookup_eq_some h1
  | none =>
    simp only [h1] at hx
    cases h2 : st.tree p.1 with
    | none =>
      simp only [h2] at hx
      supp_cases hx with ⟨_, rfl⟩
      exact List.mem_cons_self
    | some pref =>
      simp only [h2] at hx
      cases h3 : pfInv (pref ++ [p.2]) with
      | none =>
        simp only [h3] at hx
        supp_cases hx with ⟨_, rfl⟩
        exact List.mem_cons_self
      | some m =>
        simp only [h3] at hx
        cases h4 : st.cacheF.lookup m with
        | some y =>
          simp only [h4] at hx
          supp_cases hx
          exact List.mem_cons_self
        | none =>
          simp only [h4] at hx
          supp_cases hx with ⟨_, rfl⟩
          exact List.mem_cons_self

theorem mdIndiffPhase2Blocks_grow {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pfInv : List B → Option M) (h : H) (bs : List B)
    (st : MDIndiffCoupledState M H B) (x : H × MDIndiffCoupledState M H B)
    (hx : x ∈ ((mdIndiffPhase2Blocks iv pfInv h bs).run st).support) :
    x.2.table.length ≤ st.table.length + bs.length ∧
      (st.bad = true → x.2.bad = true) ∧
      (∀ e ∈ st.table, e ∈ x.2.table) ∧
      (∀ e ∈ st.cacheF, e ∈ x.2.cacheF) ∧ x.2.hQueries = st.hQueries := by
  induction bs generalizing h st with
  | nil =>
    supp_cases hx [mdIndiffPhase2Blocks, StateT.run_pure]
    exact ⟨by simp, id, fun _ h => h, fun _ h => h, rfl⟩
  | cons b bs ih =>
    supp_cases hx [mdIndiffPhase2Blocks, StateT.run_bind] with ⟨y, hy, hrest⟩
    obtain ⟨hl1, hq1⟩ := mdIndiffPhase1_P_grow iv pfInv (h, b) st hy
    obtain ⟨hb1, ht1, hc1⟩ := mdIndiffPhase1_step_mono iv pfInv (.inr (.inr (h, b))) st y.1 y.2 hy
    obtain ⟨hl2, hb2, ht2, hc2, hq2⟩ := ih y.1 y.2 hrest
    refine ⟨?_, fun hb => hb2 (hb1 hb),
      fun e he => ht2 e (ht1 e he), fun e he => hc2 e (hc1 e he), hq2.trans hq1⟩
    simp only [List.length_cons]
    omega

theorem mdIndiffPhase2All_mono {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pf : M → List B) (pfInv : List B → Option M)
    (ms : List M) (st : MDIndiffCoupledState M H B) (x : Unit × MDIndiffCoupledState M H B)
    (hx : x ∈ ((mdIndiffPhase2All iv pf pfInv ms).run st).support) :
    (st.bad = true → x.2.bad = true) ∧
      (∀ e ∈ st.table, e ∈ x.2.table) ∧
      (∀ e ∈ st.cacheF, e ∈ x.2.cacheF) ∧ x.2.hQueries = st.hQueries := by
  induction ms generalizing st with
  | nil =>
    supp_cases hx [mdIndiffPhase2All, StateT.run_pure]
    exact ⟨id, fun _ h => h, fun _ h => h, rfl⟩
  | cons m ms ih =>
    supp_cases hx [mdIndiffPhase2All, StateT.run_bind] with ⟨y, hy1, hy2⟩
    obtain ⟨_, hb1, ht1, hc1, hq1⟩ := mdIndiffPhase2Blocks_grow iv pfInv iv (pf m) st y hy1
    obtain ⟨hb2, ht2, hc2, hq2⟩ := ih y.2 hy2
    exact ⟨fun h => hb2 (hb1 h), fun e he => ht2 e (ht1 e he),
      fun e he => hc2 e (hc1 e he), hq2.trans hq1⟩

private theorem mdIndiffPhase1_H_bad_zero {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pfInv : List B → Option M) (m : M)
    (st : MDIndiffCoupledState M H B) (hs : st.bad = false) :
    (mdIndiffPhase1Handler iv pfInv (.inr (.inl m)) st).toOuterMeasure {x | x.2.bad = true} = 0 ∧
      ∀ y ∈ (mdIndiffPhase1Handler iv pfInv (.inr (.inl m)) st).support,
        y.2.table = st.table ∧ y.2.hQueries = m :: st.hQueries := by
  refine ⟨?_, ?_⟩
  · unfold mdIndiffPhase1Handler
    dsimp only
    cases st.cacheF.lookup m with
    | some z =>
      dsimp only
      simp [hs, PMF.toOuterMeasure_pure_apply]
    | none =>
      dsimp only
      rw [PMF.toOuterMeasure_map_apply]
      have hpre : (fun z : H => (z, mdIndiffStepHMiss st m z)) ⁻¹'
          {x : H × MDIndiffCoupledState M H B | x.2.bad = true} = ∅ := by
        ext z
        simp [mdIndiffStepHMiss, hs]
      rw [hpre]
      simp
  · intro y hy
    unfold mdIndiffPhase1Handler at hy
    cases hc : st.cacheF.lookup m with
    | some z =>
      simp only [hc] at hy
      supp_cases hy
      exact ⟨rfl, rfl⟩
    | none =>
      simp only [hc] at hy
      supp_cases hy with ⟨_, rfl⟩
      exact ⟨rfl, rfl⟩

private theorem mdIndiffCoupled_bad_le_aux {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pf : M → List B) (pfInv : List B → Option M)
    {D : IndiffDistinguisher M H (H × B) H} {Q : ℕ}
    (hQ : D.CostBounded (mdIndiffCost pf) Q)
    (st : MDIndiffCoupledState M H B) (hs : st.bad = false) :
    (mdIndiffCoupledFrom iv pf pfInv D st).toOuterMeasure {x | x.2.bad = true} ≤
      ((Q + (st.hQueries.map fun m => (pf m).length).sum) *
        (2 * st.table.length + Q + (st.hQueries.map fun m => (pf m).length).sum) : ℕ) *
        (Fintype.card H : ℝ≥0∞)⁻¹ := by
  induction hQ generalizing st with
  | pure a Q =>
    simp only [mdIndiffCoupledFrom, run_interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_bind,
      PMF.toOuterMeasure_map_apply, mdIndiffPhase2All_eq_foldlM]
    have hall := foldlM_toOuterMeasure_bad_quad_le
      (step := fun (_ : Unit) m => (fun _ : H => ()) <$> mdIndiffPhase2Blocks iv pfInv iv (pf m))
      (bad := fun s => s.bad = true) (fun m => (pf m).length) (fun s => s.table.length)
      (Fintype.card H : ℝ≥0∞)⁻¹
      (fun _ m s hsb => by
        change (((fun _ : H => ()) <$> mdIndiffPhase2Blocks iv pfInv iv (pf m)).run
          s).toOuterMeasure {x | x.2.bad = true} ≤ _
        rw [StateT.run_map, PMF.monad_map_eq_map, PMF.toOuterMeasure_map_apply,
          mdIndiffPhase2Blocks_eq_foldlM]
        change ((List.foldlM (fun acc b =>
            mdIndiffPhase1Handler iv pfInv (Sum.inr (Sum.inr (acc, b)))) iv (pf m)).run
              s).toOuterMeasure {x | x.2.bad = true} ≤ _
        have hblks := foldlM_toOuterMeasure_bad_quad_le
          (step := fun acc b => mdIndiffPhase1Handler iv pfInv (.inr (.inr (acc, b))))
          (bad := fun s => s.bad = true) (fun _ => 1) (fun s => s.table.length)
          (Fintype.card H : ℝ≥0∞)⁻¹
          (fun acc b t htb => by
            simpa only [one_mul] using
              mdIndiffPhase1_P_bad iv pfInv (acc, b) t (Bool.eq_false_iff.mpr htb))
          (fun acc b t _ x hx _ => (mdIndiffPhase1_P_grow iv pfInv (acc, b) t hx).1)
          (pf m) iv s hsb
        simpa only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] using hblks)
      (fun _ m s hsb x hx _ => by
        change x ∈ (((fun _ : H => ()) <$> mdIndiffPhase2Blocks iv pfInv iv (pf m)).run s).support
          at hx
        rw [StateT.run_map, PMF.monad_map_eq_map] at hx
        supp_cases hx with ⟨y, hy, rfl⟩
        exact (mdIndiffPhase2Blocks_grow iv pfInv iv (pf m) s y hy).1)
      st.hQueries () st (by simp [hs])
    refine hall.trans ?_
    gcongr
    · exact Nat.le_add_left _ _
    · omega
  | liftBind q cont a _ ih =>
    simp only [mdIndiffCoupledFrom, run_interpret_bind, run_interpret_query,
      PMF.monad_bind_eq_bind, PMF.bind_bind]
    set L : ℕ := (st.hQueries.map fun m => (pf m).length).sum
    rcases q with n | (m | p)
    · simp only [mdIndiffPhase1Handler, StateT.lift, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      calc
        _ ≤ (ProbComp.unifOracle n).toOuterMeasure ∅ +
              ((a + L) * (2 * st.table.length + a + L) : ℕ) * (Fintype.card H : ℝ≥0∞)⁻¹ :=
            Probability.PMF.toOuterMeasure_bind_le_add _ _ ∅ _ _ fun i _ _ => ih i st hs
        _ = _ := by simp
    · simp only [Sum.elim_inr, mdIndiffCost]
      obtain ⟨hbad0, hsupp⟩ := mdIndiffPhase1_H_bad_zero iv pfInv m st hs
      calc
        _ ≤ (mdIndiffPhase1Handler iv pfInv (.inr (.inl m)) st).toOuterMeasure
              {x | x.2.bad = true} +
              ((a + (pf m).length + L) * (2 * st.table.length + (a + (pf m).length) + L) : ℕ) *
                (Fintype.card H : ℝ≥0∞)⁻¹ :=
            Probability.PMF.toOuterMeasure_bind_le_add _ _ _ _ _ fun y hmem hy => by
              obtain ⟨ht, hq⟩ := hsupp y hmem
              refine (ih y.1 y.2 (Bool.eq_false_iff.mpr hy)).trans (le_of_eq ?_)
              rw [ht, hq, List.map_cons, List.sum_cons]
              congr 1
              exact_mod_cast (show (a + ((pf m).length + L)) *
                (2 * st.table.length + a + ((pf m).length + L)) =
                (a + (pf m).length + L) * (2 * st.table.length + (a + (pf m).length) + L) by ring)
        _ = _ := by rw [hbad0, zero_add]
    · simp only [Sum.elim_inr, mdIndiffCost]
      have hbad := mdIndiffPhase1_P_bad iv pfInv p st hs
      set M' : ℕ := (a + L) * (2 * (st.table.length + 1) + a + L)
      have halg : (2 * st.table.length + 1) + M' =
          (a + 1 + L) * (2 * st.table.length + (a + 1) + L) := by
        dsimp [M']
        ring
      calc
        _ ≤ (mdIndiffPhase1Handler iv pfInv (.inr (.inr p)) st).toOuterMeasure
              {x | x.2.bad = true} + (M' : ℝ≥0∞) * (Fintype.card H : ℝ≥0∞)⁻¹ :=
            Probability.PMF.toOuterMeasure_bind_le_add _ _ _ _ _ fun y hmem hy => by
              obtain ⟨ht, hq⟩ := mdIndiffPhase1_P_grow iv pfInv p st hmem
              refine (ih y.1 y.2 (Bool.eq_false_iff.mpr hy)).trans ?_
              rw [hq]
              simp only [M']
              gcongr
        _ ≤ (2 * st.table.length + 1 : ℕ) * (Fintype.card H : ℝ≥0∞)⁻¹ +
              (M' : ℝ≥0∞) * (Fintype.card H : ℝ≥0∞)⁻¹ := add_le_add hbad le_rfl
        _ = ((a + 1 + L) * (2 * st.table.length + (a + 1) + L) : ℕ) *
              (Fintype.card H : ℝ≥0∞)⁻¹ := by rw [← add_mul, ← Nat.cast_add, halg]

theorem mdIndiffCoupledRun_bad_le {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pf : M → List B) (pfInv : List B → Option M)
    {D : IndiffDistinguisher M H (H × B) H} {Q : ℕ}
    (hQ : D.CostBounded (mdIndiffCost pf) Q) :
    (mdIndiffCoupledRun iv pf pfInv D).toOuterMeasure {x | x.2.bad = true} ≤
      ((Q ^ 2 : ℕ) : ℝ≥0∞) * (Fintype.card H : ℝ≥0∞)⁻¹ := by
  have h := mdIndiffCoupled_bad_le_aux iv pf pfInv hQ (mdIndiffCoupledInit iv) rfl
  simpa [mdIndiffCoupledRun, mdIndiffCoupledInit, sq] using h

/-! ### Structural invariants for prefix-free Merkle–Damgård -/

/-- Structural invariant maintained on good executions (`bad = false`). -/
structure MDIndiffGoodInv {M H B : Type} [DecidableEq M] [DecidableEq H] [DecidableEq B]
    (iv : H) (pf : M → List B) (st : MDIndiffCoupledState M H B) : Prop where
  /-- Recorded compression table has no duplicate inputs. -/
  table_nodup : st.table.Pairwise (fun a b => a.1 ≠ b.1)
  /-- Lazy `F`-cache has no duplicate message keys. -/
  cacheF_nodup : st.cacheF.Pairwise (fun a b => a.1 ≠ b.1)
  /-- Initial chaining value `iv` maps to `[]`. -/
  tree_iv : st.tree iv = some []
  /-- Every chaining value in `tree` is `iv` or a table output. -/
  tree_dom : ∀ v, (st.tree v).isSome → v = iv ∨ ∃ p ∈ st.table, p.2 = v
  /-- Every `tree` entry walks from `iv` in `table`. -/
  tree_walk : ∀ v blks, st.tree v = some blks → mdIndiffWalk st.table iv blks = some v
  /-- No `tree` path has a complete encoded message as a prefix. -/
  tree_no_leaf : ∀ v blks, st.tree v = some blks → ∀ m, ¬(pf m <+: blks)
  /-- Every table transition from a `tree` node either completes a message or extends `tree`. -/
  tree_step : ∀ v blks b y, st.tree v = some blks → st.table.lookup (v, b) = some y →
    (∃ m, pf m = blks ++ [b]) ∨ st.tree y = some (blks ++ [b])
  /-- Every completed message walk matches `cacheF`. -/
  completed_eq_cache : ∀ m v, mdIndiffWalk st.table iv (pf m) = some v → st.cacheF.lookup m = some v
  /-- Every cached message not yet completed in `table` lies in `hQueries`. -/
  pending_in_hQueries : ∀ m, (st.cacheF.lookup m).isSome →
    (mdIndiffWalk st.table iv (pf m)).isNone → m ∈ st.hQueries
  /-- Every message in `hQueries` is cached in `cacheF`. -/
  hQueries_in_cache : ∀ m ∈ st.hQueries, (st.cacheF.lookup m).isSome

/-- Number of cached messages whose Merkle–Damgård walk is not yet completed in `table`. -/
@[expose] def mdIndiffPending {M H B : Type} [DecidableEq H] [DecidableEq B]
    (iv : H) (pf : M → List B) (st : MDIndiffCoupledState M H B) : ℕ :=
  (st.cacheF.filter fun p => (mdIndiffWalk st.table iv (pf p.1)).isNone).length

/-- Pointwise consistency of coupled state `st` with a deterministic compression function `f`. -/
@[expose] def mdIndiffConsistent {M H B : Type} [DecidableEq M] [DecidableEq H] [DecidableEq B]
    (iv : H) (pf : M → List B) (f : H × B → H) (st : MDIndiffCoupledState M H B) : Prop :=
  st.bad = false ∧
  MDIndiffGoodInv iv pf st ∧
  (∀ p ∈ st.table, f p.1 = p.2) ∧
  (∀ p ∈ st.cacheF, mdEval f iv (pf p.1) = p.2)

theorem mdIndiffGoodInv_init {M H B : Type} [DecidableEq M] [DecidableEq H] [DecidableEq B]
    (iv : H) (pf : M → List B) (hpf : IsPrefixFreeEncoding pf) :
    MDIndiffGoodInv iv pf (mdIndiffCoupledInit iv) where
  table_nodup := List.Pairwise.nil
  cacheF_nodup := List.Pairwise.nil
  tree_iv := by simp [mdIndiffCoupledInit]
  tree_dom v hv := by
    simp only [mdIndiffCoupledInit] at hv
    by_cases h : v = iv
    · exact Or.inl h
    · simp [h] at hv
  tree_walk v blks hv := by
    simp only [mdIndiffCoupledInit] at hv
    split_ifs at hv with h
    · cases hv
      subst h
      rfl
  tree_no_leaf v blks hv m hpre := by
    simp only [mdIndiffCoupledInit] at hv
    split_ifs at hv with h
    · cases hv
      exact hpf.ne_nil m (List.prefix_nil.mp hpre)
  tree_step _ _ _ _ _ hl := by simp [mdIndiffCoupledInit] at hl
  completed_eq_cache m v hw := by
    cases h : pf m with
    | nil => exact absurd h (hpf.ne_nil m)
    | cons b bs => simp [mdIndiffCoupledInit, h, mdIndiffWalk] at hw
  pending_in_hQueries _ hc _ := by simp [mdIndiffCoupledInit] at hc
  hQueries_in_cache _ hm := by simp [mdIndiffCoupledInit] at hm

theorem mdIndiffWalk_mono_of_sub {H B : Type} [DecidableEq H] [DecidableEq B]
    {T₁ T₂ : List ((H × B) × H)} (hsub : ∀ e ∈ T₁, e ∈ T₂)
    (hnd : T₂.Pairwise (fun a b => a.1 ≠ b.1))
    {h v : H} {bs : List B} (hw : mdIndiffWalk T₁ h bs = some v) :
    mdIndiffWalk T₂ h bs = some v := by
  induction bs generalizing h with
  | nil => exact hw
  | cons b bs ih =>
    simp only [mdIndiffWalk, Option.bind_eq_some_iff] at hw ⊢
    obtain ⟨h', hl, hrest⟩ := hw
    have hlu := (List.lookup_eq_some_iff_mem
      (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hnd))).mpr
      (hsub _ (List.mem_of_lookup_eq_some hl))
    exact ⟨h', hlu, ih hrest⟩

theorem mdIndiffWalk_eq_some_mdEval {H B : Type} [DecidableEq H] [DecidableEq B]
    {f : H × B → H} {T : List ((H × B) × H)} (hf : ∀ p ∈ T, f p.1 = p.2)
    {h v : H} {bs : List B} (hw : mdIndiffWalk T h bs = some v) : mdEval f h bs = v := by
  induction bs generalizing h with
  | nil =>
    simp only [mdIndiffWalk, Option.some.injEq] at hw
    exact hw
  | cons b bs ih =>
    simp only [mdIndiffWalk, Option.bind_eq_some_iff] at hw
    obtain ⟨h', hl, hrest⟩ := hw
    rw [mdEval_cons, hf _ (List.mem_of_lookup_eq_some hl)]
    exact ih hrest

private theorem mdIndiffWalk_cons_preserve {H B : Type} [DecidableEq H] [DecidableEq B]
    {T : List ((H × B) × H)} {p : H × B} {y : H}
    (hp : T.lookup p = none) {h v : H} {bs : List B} (hw : mdIndiffWalk T h bs = some v) :
    mdIndiffWalk ((p, y) :: T) h bs = some v := by
  induction bs generalizing h with
  | nil => exact hw
  | cons b bs ih =>
    simp only [mdIndiffWalk, Option.bind_eq_some_iff] at hw ⊢
    obtain ⟨h', hl, hrest⟩ := hw
    have hne : (h, b) ≠ p := fun heq => by
      subst heq
      simp [hp] at hl
    have hlu : ((p, y) :: T).lookup (h, b) = some h' := by
      rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hne]
      exact hl
    exact ⟨h', hlu, ih hrest⟩

private theorem mdIndiffGoodInv_walk_tree {M H B : Type} [DecidableEq M] [DecidableEq H]
    [DecidableEq B] {iv : H} {pf : M → List B} {st : MDIndiffCoupledState M H B}
    (hinv : MDIndiffGoodInv iv pf st) {blks : List B} {v : H}
    (hpre : ∀ m, ¬(pf m <+: blks)) (hw : mdIndiffWalk st.table iv blks = some v) :
    st.tree v = some blks := by
  induction blks using List.reverseRecOn generalizing v with
  | nil =>
    simp only [mdIndiffWalk, Option.some.injEq] at hw
    subst hw
    exact hinv.tree_iv
  | append_singleton a b ih =>
    rw [mdIndiffWalk_concat, Option.bind_eq_some_iff] at hw
    obtain ⟨u, hu, hl⟩ := hw
    have ha : ∀ m, ¬(pf m <+: a) := fun m hm => hpre m (hm.trans (List.prefix_append a [b]))
    rcases hinv.tree_step u a b v (ih ha hu) hl with ⟨m, hm⟩ | htv
    · exact absurd (hm ▸ List.prefix_refl _) (hpre m)
    · exact htv

private theorem mdIndiffPrefixFree_init_no_leaf {M B : Type} {pf : M → List B}
    (hpf : IsPrefixFreeEncoding pf) {m : M} {a : List B} {b : B} (hab : pf m = a ++ [b]) :
    ∀ m', ¬(pf m' <+: a) := fun m' hm' => by
  have hlen := hm'.length_le
  have heq := (IsPrefixFreeEncoding.iff_forall_prefix.mp hpf).2 m' m
    (hm'.trans (hab ▸ List.prefix_append a [b]))
  subst heq
  have : (pf m').length = a.length + 1 := by simp [hab]
  omega

private theorem mdIndiffFresh_tree_none {M H B : Type} [DecidableEq M] [DecidableEq H]
    [DecidableEq B] {iv : H} {pf : M → List B} {st : MDIndiffCoupledState M H B}
    (hinv : MDIndiffGoodInv iv pf st) {y : H} (hfresh : ¬mdIndiffTouched iv st.table y) :
    st.tree y = none := by
  cases h : st.tree y with
  | none => rfl
  | some _ =>
    rcases hinv.tree_dom y (by simp [h]) with rfl | ⟨q, hq, rfl⟩
    · exact absurd rfl fun h => hfresh (Or.inl h)
    · exact absurd rfl fun h => hfresh (Or.inr ⟨q, hq, Or.inr h⟩)

private theorem mdIndiffWalk_cons_nonleaf_prefix {M H B : Type}
    [DecidableEq M] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} {st : MDIndiffCoupledState M H B} (hinv : MDIndiffGoodInv iv pf st)
    {p : H × B} {y : H} (hfresh : ¬mdIndiffTouched iv st.table y)
    {blks : List B} (hpre : ∀ m, ¬(pf m <+: blks))
    {v : H} (hw : mdIndiffWalk ((p, y) :: st.table) iv blks = some v) :
    mdIndiffWalk st.table iv blks = some v ∨
      (∃ pref, st.tree p.1 = some pref ∧ blks = pref ++ [p.2] ∧ v = y) := by
  have hy_dom : ∀ q ∈ st.table, q.1.1 ≠ y := fun q hq h => hfresh (Or.inr ⟨q, hq, Or.inl h⟩)
  have hy_tree := mdIndiffFresh_tree_none hinv hfresh
  induction blks using List.reverseRecOn generalizing v with
  | nil => exact Or.inl hw
  | append_singleton a b ih =>
    rw [mdIndiffWalk_concat, Option.bind_eq_some_iff] at hw
    obtain ⟨u, hu, hl⟩ := hw
    have ha : ∀ m, ¬(pf m <+: a) := fun m hm => hpre m (hm.trans (List.prefix_append a [b]))
    rcases ih ha hu with huold | ⟨pref, htp, rfl, huy⟩
    · by_cases heq : (u, b) = p
      · obtain ⟨rfl, rfl⟩ : u = p.1 ∧ b = p.2 := Prod.mk.inj heq
        simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl
        exact Or.inr ⟨a, mdIndiffGoodInv_walk_tree hinv ha huold, rfl, hl.symm⟩
      · have hbeq : ((u, b) == p) = false := beq_eq_false_iff_ne.mpr heq
        simp only [List.lookup_cons, hbeq] at hl
        exact Or.inl (by
          rw [mdIndiffWalk_concat, huold]
          exact hl)
    · rw [huy] at hl
      by_cases heq : (y, b) = p
      · exfalso
        have h1 : p.1 = y := (Prod.mk.inj heq).1.symm
        rw [h1, hy_tree] at htp
        cases htp
      · have hbeq : ((y, b) == p) = false := beq_eq_false_iff_ne.mpr heq
        simp only [List.lookup_cons, hbeq] at hl
        exact absurd rfl (hy_dom _ (List.mem_of_lookup_eq_some hl))

theorem mdIndiffWalk_cons_nonleaf_eq {M H B : Type}
    [DecidableEq M] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    {st : MDIndiffCoupledState M H B} (hinv : MDIndiffGoodInv iv pf st)
    {p : H × B} {y : H} (hp : st.table.lookup p = none)
    (hnonleaf : ∀ pref, st.tree p.1 = some pref → pfInv (pref ++ [p.2]) = none)
    (hfresh : ¬mdIndiffTouched iv st.table y) (m : M) :
    mdIndiffWalk ((p, y) :: st.table) iv (pf m) = mdIndiffWalk st.table iv (pf m) := by
  have hy_dom : ∀ q ∈ st.table, q.1.1 ≠ y := fun q hq h => hfresh (Or.inr ⟨q, hq, Or.inl h⟩)
  have hy_tree := mdIndiffFresh_tree_none hinv hfresh
  obtain ⟨a, b, hab⟩ : ∃ a b, pf m = a ++ [b] := by
    rcases List.eq_nil_or_concat (pf m) with hnil | ⟨a, b, hab⟩
    · exact absurd hnil (hpf.ne_nil m)
    · exact ⟨a, b, by simpa using hab⟩
  have ha := mdIndiffPrefixFree_init_no_leaf hpf hab
  rw [hab, mdIndiffWalk_concat, mdIndiffWalk_concat]
  cases hw : mdIndiffWalk ((p, y) :: st.table) iv a with
  | none =>
    cases hw' : mdIndiffWalk st.table iv a with
    | none => rfl
    | some u =>
      rw [mdIndiffWalk_cons_preserve hp hw'] at hw
      simp at hw
  | some u =>
    rcases mdIndiffWalk_cons_nonleaf_prefix hinv hfresh ha hw with huold | ⟨pref, htp, rfl, hyu⟩
    · rw [huold]
      by_cases heq : (u, b) = p
      · obtain ⟨rfl, rfl⟩ : u = p.1 ∧ b = p.2 := Prod.mk.inj heq
        have hnone := hnonleaf a (mdIndiffGoodInv_walk_tree hinv ha huold)
        have hsome := (hpfInv (a ++ [p.2]) m).mpr hab
        rw [hnone] at hsome
        simp at hsome
      · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr heq]
    · rw [hyu]
      have hnone1 : ((p, y) :: st.table).lookup (y, b) = none := by
        have hne : (y, b) ≠ p := fun heq => by
          have h1 : p.1 = y := (Prod.mk.inj heq).1.symm
          rw [h1, hy_tree] at htp
          cases htp
        rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hne]
        exact List.lookup_eq_none_of_forall_ne fun q hq h => hy_dom q hq (congrArg Prod.fst h)
      have hnone2 : mdIndiffWalk st.table iv (pref ++ [p.2]) = none := by
        rw [mdIndiffWalk_concat, hinv.tree_walk p.1 pref htp]
        exact hp
      simp [hnone1, hnone2]

private theorem mdIndiffGoodInv_cons_nonleaf_tree_step {M H B : Type}
    [DecidableEq M] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} {st : MDIndiffCoupledState M H B} (hinv : MDIndiffGoodInv iv pf st)
    {p : H × B} {y : H} (hfresh : ¬mdIndiffTouched iv st.table y) (hy_tree : st.tree y = none)
    (v : H) (blks : List B) (b : B) (w : H)
    (htv : mdIndiffUpdateTree st.tree p y v = some blks)
    (hl : ((p, y) :: st.table).lookup (v, b) = some w) :
    (∃ m, pf m = blks ++ [b]) ∨ mdIndiffUpdateTree st.tree p y w = some (blks ++ [b]) := by
  have hy_dom : ∀ q ∈ st.table, q.1.1 ≠ y := fun q hq h => hfresh (Or.inr ⟨q, hq, Or.inl h⟩)
  have hy_rng : ∀ q ∈ st.table, q.2 ≠ y := fun q hq h => hfresh (Or.inr ⟨q, hq, Or.inr h⟩)
  have hne_y : v ≠ y := by
    intro hvy
    rw [hvy] at htv hl
    by_cases heq : (y, b) = p
    · have : p.1 = y := (Prod.mk.inj heq).1.symm
      unfold mdIndiffUpdateTree at htv
      rw [this, hy_tree] at htv
      simp only [hy_tree] at htv
      cases htv
    · have hbeq : ((y, b) == p) = false := beq_eq_false_iff_ne.mpr heq
      simp only [List.lookup_cons, hbeq] at hl
      exact hy_dom _ (List.mem_of_lookup_eq_some hl) rfl
  have htv0 : st.tree v = some blks := by
    unfold mdIndiffUpdateTree at htv
    cases htp : st.tree p.1 with
    | none => simpa [htp] using htv
    | some pref => simpa [htp, hy_tree, Function.update_of_ne hne_y] using htv
  by_cases heq : (v, b) = p
  · obtain ⟨rfl, rfl⟩ : v = p.1 ∧ b = p.2 := Prod.mk.inj heq
    simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl
    subst hl
    exact Or.inr (by simp [mdIndiffUpdateTree, htv0, hy_tree])
  · have hbeq : ((v, b) == p) = false := beq_eq_false_iff_ne.mpr heq
    simp only [List.lookup_cons, hbeq] at hl
    refine (hinv.tree_step v blks b w htv0 hl).imp id fun htw => ?_
    have hwne : w ≠ y := hy_rng _ (List.mem_of_lookup_eq_some hl)
    unfold mdIndiffUpdateTree
    cases st.tree p.1 with
    | none => exact htw
    | some pref => simp [hy_tree, Function.update_of_ne hwne, htw]

private theorem mdIndiffGoodInv_cons_nonleaf_tree_walk {M H B : Type}
    [DecidableEq M] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} {pfInv : List B → Option M}
    (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    {st : MDIndiffCoupledState M H B} (hinv : MDIndiffGoodInv iv pf st)
    {p : H × B} {y : H} (hp : st.table.lookup p = none) (hy_tree : st.tree y = none)
    (hnonleaf : ∀ pref, st.tree p.1 = some pref → pfInv (pref ++ [p.2]) = none) :
    (∀ v blks, mdIndiffUpdateTree st.tree p y v = some blks →
        mdIndiffWalk ((p, y) :: st.table) iv blks = some v) ∧
      (∀ v blks, mdIndiffUpdateTree st.tree p y v = some blks → ∀ m, ¬(pf m <+: blks)) := by
  refine ⟨fun v blks htv => ?_, fun v blks htv m hpre => ?_⟩
  · unfold mdIndiffUpdateTree at htv
    cases htp : st.tree p.1 with
    | none =>
      simp only [htp] at htv
      exact mdIndiffWalk_cons_preserve hp (hinv.tree_walk v blks htv)
    | some pref =>
      simp only [htp, hy_tree] at htv
      by_cases hvy : v = y
      · subst hvy
        simp only [Function.update_self, Option.some.injEq] at htv
        subst htv
        rw [mdIndiffWalk_concat, mdIndiffWalk_cons_preserve hp (hinv.tree_walk p.1 pref htp)]
        simp
      · rw [Function.update_of_ne hvy] at htv
        exact mdIndiffWalk_cons_preserve hp (hinv.tree_walk v blks htv)
  · unfold mdIndiffUpdateTree at htv
    cases htp : st.tree p.1 with
    | none =>
      simp only [htp] at htv
      exact hinv.tree_no_leaf v blks htv m hpre
    | some pref =>
      simp only [htp, hy_tree] at htv
      by_cases hvy : v = y
      · subst hvy
        simp only [Function.update_self, Option.some.injEq] at htv
        subst htv
        rcases List.prefix_concat_iff.mp hpre with heq | hpre'
        · have h1 := (hpfInv (pref ++ [p.2]) m).mpr heq
          rw [hnonleaf pref htp] at h1
          simp at h1
        · exact hinv.tree_no_leaf p.1 pref htp m hpre'
      · rw [Function.update_of_ne hvy] at htv
        exact hinv.tree_no_leaf v blks htv m hpre

theorem mdIndiffGoodInv_cons_nonleaf {M H B : Type}
    [DecidableEq M] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    {st : MDIndiffCoupledState M H B} (hinv : MDIndiffGoodInv iv pf st)
    {p : H × B} {y : H} (hp : st.table.lookup p = none)
    (hnonleaf : ∀ pref, st.tree p.1 = some pref → pfInv (pref ++ [p.2]) = none)
    (hfresh : ¬mdIndiffTouched iv st.table y) (b' : Bool) :
    MDIndiffGoodInv iv pf
      { st with
        table := (p, y) :: st.table
        tree := mdIndiffUpdateTree st.tree p y
        bad := b' } := by
  have hy_iv : y ≠ iv := fun h => hfresh (Or.inl h)
  have hy_tree := mdIndiffFresh_tree_none hinv hfresh
  have hpf_eq := mdIndiffWalk_cons_nonleaf_eq hpf hpfInv hinv hp hnonleaf hfresh
  have htw := mdIndiffGoodInv_cons_nonleaf_tree_walk hpfInv hinv hp hy_tree hnonleaf
  refine {
    table_nodup := List.pairwise_cons.mpr
      ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hp q hq), hinv.table_nodup⟩
    cacheF_nodup := hinv.cacheF_nodup
    tree_iv := by
      unfold mdIndiffUpdateTree
      cases st.tree p.1 <;> simp [hy_tree, Function.update_of_ne hy_iv.symm, hinv.tree_iv]
    tree_dom := fun v hv => by
      unfold mdIndiffUpdateTree at hv
      cases htp : st.tree p.1 with
      | none =>
        simp only [htp] at hv
        exact (hinv.tree_dom v hv).imp id fun ⟨q, hq, h⟩ => ⟨q, List.mem_cons_of_mem _ hq, h⟩
      | some pref =>
        simp only [htp, hy_tree] at hv
        by_cases hvy : v = y
        · exact Or.inr ⟨(p, y), List.mem_cons_self, hvy.symm⟩
        · rw [Function.update_of_ne hvy] at hv
          exact (hinv.tree_dom v hv).imp id fun ⟨q, hq, h⟩ => ⟨q, List.mem_cons_of_mem _ hq, h⟩
    tree_walk := htw.1, tree_no_leaf := htw.2
    tree_step := mdIndiffGoodInv_cons_nonleaf_tree_step hinv hfresh hy_tree
    completed_eq_cache := fun m v hw => hinv.completed_eq_cache m v (by rwa [hpf_eq] at hw)
    pending_in_hQueries := fun m hc hnone =>
      hinv.pending_in_hQueries m hc (by rwa [hpf_eq] at hnone)
    hQueries_in_cache := hinv.hQueries_in_cache
  }

private theorem mdIndiffWalk_cons_leaf_other {M H B : Type}
    [DecidableEq M] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {st : MDIndiffCoupledState M H B} (hinv : MDIndiffGoodInv iv pf st)
    {p : H × B} {pref : List B} {m : M} {y : H}
    (htp : st.tree p.1 = some pref) (hpfm : pf m = pref ++ [p.2]) :
    ∀ m', m' ≠ m →
      mdIndiffWalk ((p, y) :: st.table) iv (pf m') = mdIndiffWalk st.table iv (pf m') := by
  have hwalk_prefix_eq : ∀ blks, (∀ m₀, ¬(pf m₀ <+: blks)) →
      mdIndiffWalk ((p, y) :: st.table) iv blks = mdIndiffWalk st.table iv blks := by
    intro blks
    induction blks using List.reverseRecOn with
    | nil =>
      intro _
      rfl
    | append_singleton a b ih =>
      intro hpre
      have ha : ∀ m₀, ¬(pf m₀ <+: a) := fun m₀ hm₀ => hpre m₀ (hm₀.trans (List.prefix_append a [b]))
      rw [mdIndiffWalk_concat, mdIndiffWalk_concat, ih ha]
      cases hw : mdIndiffWalk st.table iv a with
      | none => rfl
      | some u =>
        by_cases heq : (u, b) = p
        · obtain ⟨rfl, rfl⟩ : u = p.1 ∧ b = p.2 := Prod.mk.inj heq
          have hpref : a = pref :=
            Option.some.inj ((mdIndiffGoodInv_walk_tree hinv ha hw).symm.trans htp)
          exact absurd (by rw [hpfm, ← hpref]) (hpre m)
        · simp only [Option.bind_some, List.lookup_cons, beq_eq_false_iff_ne.mpr heq]
  intro m' hne
  obtain ⟨a, b, hab⟩ : ∃ a b, pf m' = a ++ [b] := by
    rcases List.eq_nil_or_concat (pf m') with hnil | ⟨a, b, hab⟩
    · exact absurd hnil (hpf.ne_nil m')
    · exact ⟨a, b, by simpa using hab⟩
  have ha := mdIndiffPrefixFree_init_no_leaf hpf hab
  rw [hab, mdIndiffWalk_concat, mdIndiffWalk_concat, hwalk_prefix_eq a ha]
  cases hw : mdIndiffWalk st.table iv a with
  | none => rfl
  | some u =>
    by_cases heq : (u, b) = p
    · obtain ⟨rfl, rfl⟩ : u = p.1 ∧ b = p.2 := Prod.mk.inj heq
      have hpref : a = pref :=
        Option.some.inj ((mdIndiffGoodInv_walk_tree hinv ha hw).symm.trans htp)
      exact absurd (hpf.injective (hab.trans (by rw [hpref, hpfm]))) hne
    · simp only [Option.bind_some, List.lookup_cons, beq_eq_false_iff_ne.mpr heq]

theorem mdIndiffGoodInv_cons_leaf {M H B : Type}
    [DecidableEq M] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {st : MDIndiffCoupledState M H B} (hinv : MDIndiffGoodInv iv pf st)
    {p : H × B} {pref : List B} {m : M} {y : H} {cf' : List (M × H)}
    (hp : st.table.lookup p = none) (htp : st.tree p.1 = some pref)
    (hpfm : pf m = pref ++ [p.2])
    (hcf_nodup : cf'.Pairwise (fun a b => a.1 ≠ b.1))
    (hcf_m : cf'.lookup m = some y)
    (hcf_other : ∀ m', m' ≠ m → cf'.lookup m' = st.cacheF.lookup m') :
    let st' : MDIndiffCoupledState M H B := { st with cacheF := cf', table := (p, y) :: st.table }
    MDIndiffGoodInv iv pf st' ∧
      mdIndiffWalk st'.table iv (pf m) = some y ∧
      mdIndiffWalk st.table iv (pf m) = none ∧
      ∀ m', m' ≠ m → mdIndiffWalk st'.table iv (pf m') = mdIndiffWalk st.table iv (pf m') := by
  have hwalk_m_old : mdIndiffWalk st.table iv (pf m) = none := by
    rw [hpfm, mdIndiffWalk_concat, hinv.tree_walk p.1 pref htp]
    exact hp
  have hwalk_m_new : mdIndiffWalk ((p, y) :: st.table) iv (pf m) = some y := by
    rw [hpfm, mdIndiffWalk_concat, mdIndiffWalk_cons_preserve hp (hinv.tree_walk p.1 pref htp)]
    simp
  have hwalk_other := mdIndiffWalk_cons_leaf_other hpf hinv (y := y) htp hpfm
  refine ⟨?_, hwalk_m_new, hwalk_m_old, hwalk_other⟩
  refine {
    table_nodup := List.pairwise_cons.mpr
      ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hp q hq), hinv.table_nodup⟩
    cacheF_nodup := hcf_nodup, tree_iv := hinv.tree_iv
    tree_dom := fun v hv => (hinv.tree_dom v hv).imp id fun ⟨q, hq, h⟩ =>
      ⟨q, List.mem_cons_of_mem _ hq, h⟩
    tree_walk := fun v blks htv => mdIndiffWalk_cons_preserve hp (hinv.tree_walk v blks htv)
    tree_no_leaf := hinv.tree_no_leaf
    tree_step := fun v blks b w htv hl => by
      by_cases heq : (v, b) = p
      · obtain ⟨rfl, rfl⟩ : v = p.1 ∧ b = p.2 := Prod.mk.inj heq
        exact Or.inl ⟨m, hpfm.trans (by rw [Option.some.inj (htv.symm.trans htp)])⟩
      · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr heq] at hl
        exact hinv.tree_step v blks b w htv hl
    completed_eq_cache := fun m' v hw => by
      by_cases hmm : m' = m
      · subst hmm
        rw [hwalk_m_new] at hw
        cases hw
        exact hcf_m
      · rw [hcf_other m' hmm]
        exact hinv.completed_eq_cache m' v (by rwa [hwalk_other m' hmm] at hw)
    pending_in_hQueries := fun m' hc hnone => by
      by_cases hmm : m' = m
      · subst hmm
        simp [hwalk_m_new] at hnone
      · rw [hcf_other m' hmm] at hc
        rw [hwalk_other m' hmm] at hnone
        exact hinv.pending_in_hQueries m' hc hnone
    hQueries_in_cache := fun m' hm' => by
      by_cases hmm : m' = m
      · subst hmm
        simp [hcf_m]
      · rw [hcf_other m' hmm]
        exact hinv.hQueries_in_cache m' hm'
  }

theorem mdIndiffPending_leaf_hit {M H B : Type} [DecidableEq M] [DecidableEq H]
    [DecidableEq B] {iv : H} {pf : M → List B} {st st' : MDIndiffCoupledState M H B}
    {m : M} {y : H}
    (hcf : st'.cacheF = st.cacheF) (hnodup : st.cacheF.Pairwise (fun a b => a.1 ≠ b.1))
    (hmem : (st.cacheF.lookup m).isSome)
    (hnew : mdIndiffWalk st'.table iv (pf m) = some y)
    (hold : mdIndiffWalk st.table iv (pf m) = none)
    (hother : ∀ m', m' ≠ m →
      mdIndiffWalk st'.table iv (pf m') = mdIndiffWalk st.table iv (pf m')) :
    mdIndiffPending iv pf st = mdIndiffPending iv pf st' + 1 := by
  unfold mdIndiffPending
  rw [hcf]
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hmem
  have hm_in : (m, z) ∈ st.cacheF := List.mem_of_lookup_eq_some hz
  clear hcf hmem hz
  generalize st.cacheF = cf at hm_in hnodup ⊢
  induction cf with
  | nil => simp at hm_in
  | cons e rest ih =>
    rcases List.pairwise_cons.mp hnodup with ⟨hfresh, hrest⟩
    rcases List.mem_cons.mp hm_in with rfl | hm_rest
    · have hfilt : rest.filter (fun p => (mdIndiffWalk st'.table iv (pf p.1)).isNone) =
          rest.filter (fun p => (mdIndiffWalk st.table iv (pf p.1)).isNone) :=
        List.filter_congr fun q hq => by rw [hother q.1 (Ne.symm (hfresh q hq))]
      simp [hnew, hold, hfilt]
    · have hne : e.1 ≠ m := hfresh (m, z) hm_rest
      simp only [List.filter_cons, hother e.1 hne]
      cases (mdIndiffWalk st.table iv (pf e.1)).isNone <;> simp [ih hm_rest hrest]

theorem mdIndiffCoupled_run_mono {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pf : M → List B) (pfInv : List B → Option M)
    (D : IndiffDistinguisher M H (H × B) H) (s0 st' : MDIndiffCoupledState M H B) (b : Bool)
    (hmem : (b, st') ∈ (mdIndiffCoupledFrom iv pf pfInv D s0).support) :
    (s0.bad = true → st'.bad = true) ∧
      (∀ e ∈ s0.table, e ∈ st'.table) ∧ (∀ e ∈ s0.cacheF, e ∈ st'.cacheF) := by
  supp_cases hmem [mdIndiffCoupledFrom] with ⟨⟨out, st₁⟩, h1, ⟨_, st₂⟩, h2, rfl, rfl⟩
  have hmon2 := mdIndiffPhase2All_mono iv pf pfInv st₁.hQueries st₁ ((), st₂) h2
  have hmon1 := run_interpret_invariant (mdIndiffPhase1Handler iv pfInv)
    (fun s => (s0.bad = true → s.bad = true) ∧ (∀ e ∈ s0.table, e ∈ s.table) ∧
      (∀ e ∈ s0.cacheF, e ∈ s.cacheF))
    (fun q s ⟨hb, ht, hcf⟩ a s' hp => by
      obtain ⟨hb', ht', hcf'⟩ := mdIndiffPhase1_step_mono iv pfInv q s a s' hp
      exact ⟨fun h => hb' (hb h), fun e he => ht' e (ht e he), fun e he => hcf' e (hcf e he)⟩)
    D s0 ⟨id, fun _ h => h, fun _ h => h⟩ out st₁ h1
  exact ⟨fun h => hmon2.1 (hmon1.1 h), fun e he => hmon2.2.1 e (hmon1.2.1 e he),
    fun e he => hmon2.2.2.1 e (hmon1.2.2 e he)⟩

private theorem mdIndiffPhase1_preserves_goodInv_H {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} {pfInv : List B → Option M} (m : M)
    (st : MDIndiffCoupledState M H B) (hinv : MDIndiffGoodInv iv pf st)
    (a : H) (st' : MDIndiffCoupledState M H B)
    (hmem : (a, st') ∈ (mdIndiffPhase1Handler iv pfInv (.inr (.inl m)) st).support) :
    MDIndiffGoodInv iv pf st' := by
  unfold mdIndiffPhase1Handler at hmem
  cases hc : st.cacheF.lookup m with
  | some z =>
    simp only [hc] at hmem
    supp_cases hmem
    exact { hinv with
      pending_in_hQueries := fun m' hlu hn =>
        List.mem_cons_of_mem _ (hinv.pending_in_hQueries m' hlu hn)
      hQueries_in_cache := fun m' hm' => by
        rcases List.mem_cons.mp hm' with rfl | hr
        · simp [hc]
        · exact hinv.hQueries_in_cache m' hr }
  | none =>
    simp only [hc] at hmem
    supp_cases hmem
    have hnone : mdIndiffWalk st.table iv (pf m) = none := by
      cases hw : mdIndiffWalk st.table iv (pf m) with
      | none => rfl
      | some v =>
        have := hinv.completed_eq_cache m v hw
        simp [hc] at this
    exact {
      table_nodup := hinv.table_nodup
      cacheF_nodup := List.pairwise_cons.mpr
        ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hc q hq), hinv.cacheF_nodup⟩
      tree_iv := hinv.tree_iv, tree_dom := hinv.tree_dom, tree_walk := hinv.tree_walk
      tree_no_leaf := hinv.tree_no_leaf, tree_step := hinv.tree_step
      completed_eq_cache := fun m' v hw => by
        dsimp only [mdIndiffStepHMiss] at hw ⊢
        have hne : m' ≠ m := fun heq => by
          subst heq
          rw [hnone] at hw
          cases hw
        rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hne]
        exact hinv.completed_eq_cache m' v hw
      pending_in_hQueries := fun m' hlu hn => by
        dsimp only [mdIndiffStepHMiss] at hlu hn ⊢
        by_cases hmm : m' = m
        · subst hmm
          exact List.mem_cons_self
        · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hmm] at hlu
          exact List.mem_cons_of_mem _ (hinv.pending_in_hQueries m' hlu hn)
      hQueries_in_cache := fun m' hm' => by
        dsimp only [mdIndiffStepHMiss] at hm' ⊢
        rcases List.mem_cons.mp hm' with rfl | hr
        · simp
        · by_cases hmm : m' = m
          · subst hmm
            simp
          · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hmm]
            exact hinv.hQueries_in_cache m' hr
    }

theorem mdIndiffPhase1_preserves_goodInv {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (q : ℕ ⊕ (M ⊕ (H × B))) (st : MDIndiffCoupledState M H B)
    (hinv : MDIndiffGoodInv iv pf st) (a : probOracleSpec (IndiffSpec M H (H × B) H) q)
    (st' : MDIndiffCoupledState M H B)
    (hmem : (a, st') ∈ (mdIndiffPhase1Handler iv pfInv q st).support)
    (hs' : st'.bad = false) : MDIndiffGoodInv iv pf st' := by
  rcases q with n | (m | p)
  · supp_cases hmem [mdIndiffPhase1Handler, StateT.lift]
    exact hinv
  · exact mdIndiffPhase1_preserves_goodInv_H m st hinv a st' hmem
  · unfold mdIndiffPhase1Handler at hmem
    cases hl : st.table.lookup p with
    | some y =>
      simp only [hl] at hmem
      supp_cases hmem
      exact hinv
    | none =>
      simp only [hl] at hmem
      cases ht : st.tree p.1 with
      | none =>
        simp only [ht] at hmem
        supp_cases hmem
        have hfr : ¬mdIndiffTouched iv st.table a := by
          rw [← mdIndiffTouchedBool_eq_true_iff]
          simp only [mdIndiffStepNonLeaf, Bool.or_eq_false_iff] at hs'
          simp [hs'.2]
        exact mdIndiffGoodInv_cons_nonleaf hpf hpfInv hinv hl
          (fun _ h => by
            rw [ht] at h
            simp at h)
          hfr (st.bad || mdIndiffTouchedBool iv st.table a)
      | some pref =>
        simp only [ht] at hmem
        cases hi : pfInv (pref ++ [p.2]) with
        | none =>
          simp only [hi] at hmem
          supp_cases hmem
          have hfr : ¬mdIndiffTouched iv st.table a := by
            rw [← mdIndiffTouchedBool_eq_true_iff]
            simp only [mdIndiffStepNonLeaf, Bool.or_eq_false_iff] at hs'
            simp [hs'.2]
          exact mdIndiffGoodInv_cons_nonleaf hpf hpfInv hinv hl
            (fun _ h => by
              rw [ht] at h
              cases h
              exact hi)
            hfr (st.bad || mdIndiffTouchedBool iv st.table a)
        | some m =>
          simp only [hi] at hmem
          cases hc : st.cacheF.lookup m with
          | some y =>
            simp only [hc] at hmem
            supp_cases hmem
            exact (mdIndiffGoodInv_cons_leaf hpf hinv hl ht ((hpfInv _ _).mp hi)
              hinv.cacheF_nodup hc (fun _ _ => rfl)).1
          | none =>
            simp only [hc] at hmem
            supp_cases hmem
            exact (mdIndiffGoodInv_cons_leaf hpf hinv hl ht ((hpfInv _ _).mp hi)
              (List.pairwise_cons.mpr
                ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hc q hq), hinv.cacheF_nodup⟩)
              (by simp) (fun m' hne => by
                rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hne])).1

theorem mdIndiffPhase2Step_preserves_goodInv {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    {m : M} {pref suf : List B} {b : B} (hcat : pf m = pref ++ b :: suf)
    {h : H} {st : MDIndiffCoupledState M H B}
    (hinv : MDIndiffGoodInv iv pf st) (hmc : (st.cacheF.lookup m).isSome)
    (hpref : mdIndiffWalk st.table iv pref = some h)
    {y : H × MDIndiffCoupledState M H B}
    (hy1 : y ∈ (mdIndiffPhase1Handler iv pfInv (.inr (.inr (h, b))) st).support)
    (hybad : y.2.bad = false) :
    MDIndiffGoodInv iv pf y.2 ∧ mdIndiffWalk y.2.table iv (pref ++ [b]) = some y.1 ∧
      y.2.cacheF = st.cacheF := by
  have hno : ∀ m', ¬(pf m' <+: pref) := fun m' hm' => by
    have heq := (IsPrefixFreeEncoding.iff_forall_prefix.mp hpf).2 m' m
      (hm'.trans (hcat ▸ List.prefix_append pref (b :: suf)))
    subst heq
    have hlen := hm'.length_le
    have : (pf m').length = pref.length + (suf.length + 1) := by simp [hcat]
    omega
  have htr_h : st.tree h = some pref := mdIndiffGoodInv_walk_tree hinv hno hpref
  have hyinv : MDIndiffGoodInv iv pf y.2 :=
    mdIndiffPhase1_preserves_goodInv hpf hpfInv (.inr (.inr (h, b))) st hinv y.1 y.2 hy1 hybad
  have hwalk : mdIndiffWalk y.2.table iv (pref ++ [b]) = some y.1 := by
    have hsub := (mdIndiffPhase1_step_mono iv pfInv (.inr (.inr (h, b))) st y.1 y.2 hy1).2.1
    rw [mdIndiffWalk_concat, mdIndiffWalk_mono_of_sub hsub hyinv.table_nodup hpref]
    have hmem := mdIndiffPhase1_P_mem_table iv pfInv (h, b) st hy1
    exact (List.lookup_eq_some_iff_mem
      (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hyinv.table_nodup))).mpr hmem
  have hycf : y.2.cacheF = st.cacheF := by
    unfold mdIndiffPhase1Handler at hy1
    cases hl : st.table.lookup (h, b) with
    | some v =>
      simp only [hl] at hy1
      supp_cases hy1
      rfl
    | none =>
      simp only [hl, htr_h] at hy1
      cases hi : pfInv (pref ++ [b]) with
      | none =>
        simp only [hi] at hy1
        supp_cases hy1 with ⟨_, rfl⟩
        rfl
      | some m' =>
        have hpfm' : pf m' <+: pf m := by
          rw [(hpfInv _ _).mp hi, hcat]
          exact ⟨suf, by simp⟩
        have hm'_eq : m' = m := (IsPrefixFreeEncoding.iff_forall_prefix.mp hpf).2 m' m hpfm'
        subst hm'_eq
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hmc
        simp only [hi, hz] at hy1
        supp_cases hy1
        rfl
  exact ⟨hyinv, hwalk, hycf⟩

theorem mdIndiffPhase2Blocks_preserves_goodInv {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    {m : M} {pref suf : List B} (hcat : pf m = pref ++ suf)
    {h : H} {st : MDIndiffCoupledState M H B}
    (hinv : MDIndiffGoodInv iv pf st) (hmc : (st.cacheF.lookup m).isSome)
    (hpref : mdIndiffWalk st.table iv pref = some h)
    {x : H × MDIndiffCoupledState M H B}
    (hx : x ∈ ((mdIndiffPhase2Blocks iv pfInv h suf).run st).support) (hxbad : x.2.bad = false) :
    MDIndiffGoodInv iv pf x.2 ∧ (mdIndiffWalk x.2.table iv (pf m)).isSome ∧
      x.2.cacheF = st.cacheF := by
  induction suf generalizing pref h st with
  | nil =>
    supp_cases hx [mdIndiffPhase2Blocks, StateT.run_pure]
    simp only [List.append_nil] at hcat
    exact ⟨hinv, by simp [hcat, hpref], rfl⟩
  | cons b bs ih =>
    supp_cases hx [mdIndiffPhase2Blocks, StateT.run_bind] with ⟨y, hy1, hy2⟩
    have hmon := mdIndiffPhase2Blocks_grow iv pfInv y.1 bs y.2 x hy2
    have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb => by
      rw [hmon.2.1 hb] at hxbad
      exact Bool.noConfusion hxbad
    obtain ⟨hyinv, hywalk, hycf⟩ :=
      mdIndiffPhase2Step_preserves_goodInv hpf hpfInv hcat hinv hmc hpref hy1 hybad
    obtain ⟨hxinv, hxsome, hxcf⟩ := ih (by simpa [List.append_assoc] using hcat)
      hyinv (hycf ▸ hmc) hywalk hy2
    exact ⟨hxinv, hxsome, hxcf.trans hycf⟩

private theorem mdIndiffPhase2All_preserves_goodInv {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (ms : List M) (st : MDIndiffCoupledState M H B)
    (hinv : MDIndiffGoodInv iv pf st) (hmc : ∀ m ∈ ms, (st.cacheF.lookup m).isSome)
    {x : Unit × MDIndiffCoupledState M H B}
    (hx : x ∈ ((mdIndiffPhase2All iv pf pfInv ms).run st).support) (hxbad : x.2.bad = false) :
    MDIndiffGoodInv iv pf x.2 ∧ ∀ m ∈ ms, (mdIndiffWalk x.2.table iv (pf m)).isSome := by
  induction ms generalizing st with
  | nil =>
    supp_cases hx [mdIndiffPhase2All, StateT.run_pure]
    exact ⟨hinv, fun _ hm => absurd hm List.not_mem_nil⟩
  | cons m ms ih =>
    supp_cases hx [mdIndiffPhase2All, StateT.run_bind] with ⟨y, hy1, hy2⟩
    have hmon := mdIndiffPhase2All_mono iv pf pfInv ms y.2 x hy2
    have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb => by
      rw [hmon.1 hb] at hxbad
      exact Bool.noConfusion hxbad
    obtain ⟨hyinv, hym, hycf⟩ := mdIndiffPhase2Blocks_preserves_goodInv hpf hpfInv
      (pref := []) (suf := pf m) rfl hinv (hmc m List.mem_cons_self) rfl hy1 hybad
    obtain ⟨hxinv, hxms⟩ := ih y.2 hyinv
      (fun m' hm' => hycf ▸ hmc m' (List.mem_cons_of_mem _ hm')) hy2
    refine ⟨hxinv, fun m' hm' => ?_⟩
    rcases List.mem_cons.mp hm' with rfl | hrest
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hym
      simp [mdIndiffWalk_mono_of_sub hmon.2.1 hxinv.table_nodup hv]
    · exact hxms m' hrest

theorem mdIndiffCoupledRun_good_inv_and_done {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (D : IndiffDistinguisher M H (H × B) H) {b : Bool} {st : MDIndiffCoupledState M H B}
    (hmem : (b, st) ∈ (mdIndiffCoupledRun iv pf pfInv D).support) (hbad : st.bad = false) :
    MDIndiffGoodInv iv pf st ∧
      ∀ f : H × B → H, (∀ p ∈ st.table, f p.1 = p.2) → mdIndiffConsistent iv pf f st := by
  supp_cases hmem [mdIndiffCoupledRun, mdIndiffCoupledFrom] with
    ⟨⟨out, st₁⟩, h1, ⟨_, st₂⟩, h2, rfl, rfl⟩
  have hmon2 := mdIndiffPhase2All_mono iv pf pfInv st₁.hQueries st₁ ((), st₂) h2
  have hb1 : st₁.bad = false := Bool.eq_false_iff.mpr fun hb => by
    rw [hmon2.1 hb] at hbad
    exact Bool.noConfusion hbad
  have hinv1 : MDIndiffGoodInv iv pf st₁ :=
    (run_interpret_invariant (mdIndiffPhase1Handler iv pfInv)
      (fun s => s.bad = false → MDIndiffGoodInv iv pf s)
      (fun q s hs a s' hp hs' => by
        have hsb : s.bad = false := Bool.eq_false_iff.mpr fun hb => by
          rw [(mdIndiffPhase1_step_mono iv pfInv q s a s' hp).1 hb] at hs'
          exact Bool.noConfusion hs'
        exact mdIndiffPhase1_preserves_goodInv hpf hpfInv q s (hs hsb) a s' hp hs')
      D (mdIndiffCoupledInit iv) (fun _ => mdIndiffGoodInv_init iv pf hpf) out st₁ h1) hb1
  obtain ⟨hinv2, hdone⟩ := mdIndiffPhase2All_preserves_goodInv hpf hpfInv st₁.hQueries st₁
    hinv1 hinv1.hQueries_in_cache h2 hbad
  refine ⟨hinv2, fun f hf => ⟨hbad, hinv2, hf, fun p hp => ?_⟩⟩
  have hlu := (List.lookup_eq_some_iff_mem
    (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hinv2.cacheF_nodup))).mpr hp
  cases hw : mdIndiffWalk st₂.table iv (pf p.1) with
  | some v =>
    have hv := hinv2.completed_eq_cache p.1 v hw
    rw [hlu] at hv
    cases hv
    exact mdIndiffWalk_eq_some_mdEval hf hw
  | none =>
    have hmem_q := hinv2.pending_in_hQueries p.1 (by simp [hlu]) (by simp [hw])
    have hdone_m := hdone p.1 (hmon2.2.2.2 ▸ hmem_q)
    simp [hw] at hdone_m

end Cslib.Crypto
