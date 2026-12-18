/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.SpongeBasic

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.UntilBad.Quadratic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Ring

/-!
# Sponge Indifferentiability: Two-Phase Coupling and Bad-Event Bound

This module defines the two-phase coupled execution (`spongeCoupledRun`) for the sponge
construction over a bidirectional primitive (`PermQuery (R × C)`), proves that its marginal
recovers the ideal game `(indiffLazyUniformRO, simSpongeRP)` (`spongeCoupledRun_map_fst`), and
proves the exact `Q² / |C|` bad-event bound (`spongeCoupledRun_bad_le`).

It is imported privately by
`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.Sponge` and
`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.SpongeInv` so internal coupling state
is not re-exported.

## Scope

* **Citation status (unregistered helper module):** `[BertoniDaemenPeetersVanAssche2008]` is
  cited as background from bibliographic metadata in `references.bib` only; the primary PDF was not
  inspected locally, so no internal section, theorem, or page locators or `CslibFrontierResults/`
  registrations are claimed here.

## Main definitions

* `Cslib.Crypto.spongeWalk`, `Cslib.Crypto.spongeTouchedCap`:
  partial sponge walks and touched capacities.
* `Cslib.Crypto.SpongeCoupledState`, `Cslib.Crypto.spongePhase1Handler`,
  `Cslib.Crypto.spongePhase2All`, `Cslib.Crypto.spongeCoupledRun`: unified two-phase coupled
  execution.

## Main results

* `Cslib.Crypto.spongeCoupledRun_map_fst`: coupled marginal equals
  `indiffIdealGame ... (simSpongeRP ...)`.
* `Cslib.Crypto.spongeCoupledRun_bad_le`: exact `Q² / |C|` bad-event probability bound.

## References

* [G. Bertoni, J. Daemen, M. Peeters, and G. Van Assche, *On the Indifferentiability of the Sponge
  Construction*][BertoniDaemenPeetersVanAssche2008].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Crypto.Sponge Cslib.RandomPermutation
open scoped ENNReal

/-! ### Per-block lazy random-oracle cache completion -/

/-- Insert any missing coordinates `(m, j)` of `d` into per-block cache `c`. -/
@[expose] def spongeInsertMissing {M R : Type} [DecidableEq M] {k : ℕ}
    (m : M) (d : Fin (k + 1) → R) (c : List ((M × Fin (k + 1)) × R)) :
    List ((M × Fin (k + 1)) × R) :=
  (List.finRange (k + 1)).foldl
    (fun acc j => match acc.lookup (m, j) with | some _ => acc | none => ((m, j), d j) :: acc) c

/-- Sample a full `(k + 1)`-block digest for `m` consistent with all coordinates already cached in
`c`, drawing every uncached coordinate independently and uniformly from `R`. -/
@[expose] noncomputable def spongeFillMsg {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M) : PMF (Fin (k + 1) → R) :=
  Probability.PMF.pi fun j : Fin (k + 1) =>
    match c.lookup (m, j) with
    | some r => PMF.pure r
    | none => PMF.uniformOfFintype R

private noncomputable def spongeCompleteOn {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) :
    List M → PMF (RandomOracle.Cache (fun _ : M => Fin (k + 1) → R))
  | [] => PMF.pure fun _ => none
  | m :: ms =>
    if m ∈ ms then spongeCompleteOn c ms
    else (spongeCompleteOn c ms).bind fun cache =>
      (spongeFillMsg c m).map fun d => Function.update cache m (some d)

private noncomputable def spongeCompleteCache {M R : Type} [DecidableEq M]
    [Fintype R] [Nonempty R] {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) :
    PMF (RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)) :=
  spongeCompleteOn c (c.map (Prod.fst ∘ Prod.fst))

private theorem spongeFillMsg_congr {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R] {k : ℕ}
    {c₁ c₂ : List ((M × Fin (k + 1)) × R)} {m : M}
    (h : ∀ j, c₁.lookup (m, j) = c₂.lookup (m, j)) :
    spongeFillMsg c₁ m = spongeFillMsg c₂ m := by
  unfold spongeFillMsg
  congr 1
  funext j
  rw [h j]

private theorem spongeFillMsg_eq_uniform {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    {k : ℕ} {c : List ((M × Fin (k + 1)) × R)} {m : M} (h : ∀ j, c.lookup (m, j) = none) :
    spongeFillMsg c m = PMF.uniformOfFintype (Fin (k + 1) → R) := by
  have heq : (fun j : Fin (k + 1) => match c.lookup (m, j) with
      | some r => PMF.pure r | none => PMF.uniformOfFintype R) =
      fun _ => PMF.uniformOfFintype R := funext fun j => by simp [h j]
  unfold spongeFillMsg
  rw [heq]
  exact Probability.PMF.pi_uniformOfFintype

private theorem spongeFillMsg_eq_pure {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    {k : ℕ} {c : List ((M × Fin (k + 1)) × R)} {m : M} {d : Fin (k + 1) → R}
    (h : ∀ j, c.lookup (m, j) = some (d j)) :
    spongeFillMsg c m = PMF.pure d := by
  classical
  ext d'
  simp only [spongeFillMsg, Probability.PMF.pi_apply, h, PMF.pure_apply]
  by_cases heq : d' = d
  · subst heq
    simp
  · simp only [heq, ↓reduceIte]
    obtain ⟨j, hj⟩ : ∃ j, d' j ≠ d j := by simpa only [funext_iff, not_forall] using heq
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private theorem spongeCompleteOn_congr {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    {k : ℕ} {c₁ c₂ : List ((M × Fin (k + 1)) × R)} {ms : List M}
    (h : ∀ m ∈ ms, ∀ j, c₁.lookup (m, j) = c₂.lookup (m, j)) :
    spongeCompleteOn c₁ ms = spongeCompleteOn c₂ ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold spongeCompleteOn
    split_ifs
    · exact ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    · rw [ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm'),
        spongeFillMsg_congr (h m List.mem_cons_self)]

private theorem spongeCompleteOn_support_none {M R : Type} [DecidableEq M] [Fintype R]
    [Nonempty R] {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (ms : List M)
    {cache : RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)}
    (hcache : cache ∈ (spongeCompleteOn c ms).support) {m : M} (hm : m ∉ ms) :
    cache m = none := by
  induction ms generalizing cache with
  | nil =>
    simp only [spongeCompleteOn, PMF.mem_support_pure_iff] at hcache
    subst hcache
    rfl
  | cons a ms ih =>
    have hma : m ≠ a := fun heq => hm (heq ▸ List.mem_cons_self)
    have hmms : m ∉ ms := fun h => hm (List.mem_cons_of_mem _ h)
    unfold spongeCompleteOn at hcache
    split_ifs at hcache
    · exact ih hcache hmms
    · supp_cases hcache
      rw [Function.update_of_ne hma]
      exact ih ‹_› hmms

private theorem spongeCompleteOn_cons_mem_pull {M R : Type} [DecidableEq M] [Fintype R]
    [Nonempty R] {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M) (ms : List M) (hm : m ∈ ms) :
    spongeCompleteOn c ms =
      (spongeCompleteOn c (ms.filter (· ≠ m))).bind fun cache =>
        (spongeFillMsg c m).map fun d => Function.update cache m (some d) := by
  induction ms with
  | nil => simp at hm
  | cons a ms ih =>
    by_cases ham : a = m
    · subst ham
      have hfilt_cons : (a :: ms).filter (fun x => decide (x ≠ a)) =
          ms.filter (fun x => decide (x ≠ a)) := by simp
      rw [hfilt_cons]
      conv_lhs => unfold spongeCompleteOn
      by_cases hmem : a ∈ ms
      · simp only [hmem, ↓reduceIte]
        exact ih hmem
      · have hfilt : ms.filter (fun x => decide (x ≠ a)) = ms :=
          List.filter_eq_self.mpr fun x hx =>
            decide_eq_true fun heq => hmem (heq ▸ hx)
        rw [hfilt]
        simp [hmem]
    · have hmms : m ∈ ms := (List.mem_cons.mp hm).resolve_left (Ne.symm ham)
      have hfilt_cons : (a :: ms).filter (fun x => decide (x ≠ m)) =
          a :: ms.filter (fun x => decide (x ≠ m)) := by simp [ham]
      rw [hfilt_cons]
      have ha_mem : a ∈ ms.filter (fun x => decide (x ≠ m)) ↔ a ∈ ms := by simp [ham]
      by_cases hams : a ∈ ms
      · conv_lhs => unfold spongeCompleteOn
        conv_rhs =>
          arg 1
          unfold spongeCompleteOn
        simp only [hams, ha_mem.mpr hams, ↓reduceIte]
        exact ih hmms
      · have hanot : a ∉ ms.filter (fun x => decide (x ≠ m)) := mt ha_mem.mp hams
        conv_lhs => unfold spongeCompleteOn
        conv_rhs =>
          arg 1
          unfold spongeCompleteOn
        simp only [hams, hanot, ↓reduceIte, ih hmms, pmf_norm, Function.comp_def]
        pmf_swap with cache da dm
        exact congrArg PMF.pure (Function.update_comm ham _ _ cache).symm

private theorem spongeFillMsg_bind_cons {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M) (j : Fin (k + 1))
    (hc : c.lookup (m, j) = none) :
    (PMF.uniformOfFintype R).bind (fun r =>
        (spongeFillMsg (((m, j), r) :: c) m).map fun d => (r, d)) =
      (spongeFillMsg c m).map fun d => (d j, d) := by
  have hfill (r : R) : spongeFillMsg (((m, j), r) :: c) m =
      Probability.PMF.pi (Function.update
        (fun i : Fin (k + 1) => match c.lookup (m, i) with
          | some v => PMF.pure v | none => PMF.uniformOfFintype R) j (PMF.pure r)) := by
    unfold spongeFillMsg
    congr 1
    funext i
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : (m, i) ≠ (m, j) := fun h => hij (Prod.mk.inj h).2
      simp [Function.update_of_ne hij, List.lookup_cons, beq_eq_false_iff_ne.mpr hne]
  simp_rw [hfill]
  have hp := Probability.PMF.pi_bind_update_pair
    (fun i : Fin (k + 1) => match c.lookup (m, i) with
      | some v => PMF.pure v | none => PMF.uniformOfFintype R) j
  simpa [spongeFillMsg, hc] using hp

private theorem spongeCompleteCache_step_P_miss_pull {M R : Type} [DecidableEq M] [Fintype R]
    [Nonempty R] {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M) (j : Fin (k + 1)) (r : R) :
    spongeCompleteCache (((m, j), r) :: c) =
      (spongeCompleteOn c ((c.map (·.1.1)).filter (· ≠ m))).bind fun cache =>
        (spongeFillMsg (((m, j), r) :: c) m).map fun d => Function.update cache m (some d) := by
  unfold spongeCompleteCache
  dsimp only [Function.comp_def]
  rw [List.map_cons, spongeCompleteOn_cons_mem_pull _ m _ List.mem_cons_self]
  have hfm : (m :: c.map (·.1.1)).filter (fun x => decide (x ≠ m)) =
      (c.map (·.1.1)).filter (fun x => decide (x ≠ m)) := by simp
  rw [hfm]
  congr 1
  refine spongeCompleteOn_congr fun m' hm' i => ?_
  have hne : (m', i) ≠ (m, j) := fun h =>
    (by simpa using (List.mem_filter.mp hm').2 : m' ≠ m) (Prod.mk.inj h).1
  simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne]

private theorem spongeLookup_none_of_notMem_map {M R : Type} [DecidableEq M] {k : ℕ}
    (c : List ((M × Fin (k + 1)) × R)) (m : M) (hm : m ∉ c.map (·.1.1)) (i : Fin (k + 1)) :
    c.lookup (m, i) = none := by
  cases hl : c.lookup (m, i) with
  | none => rfl
  | some v =>
    obtain ⟨l1, l2, heq, _⟩ := List.lookup_eq_some_iff.mp hl
    exact absurd (List.mem_map.mpr ⟨((m, i), v),
      heq ▸ List.mem_append_right _ List.mem_cons_self, rfl⟩) hm

private theorem spongeCompleteCache_step_P_miss {M R : Type} [DecidableEq M] [Fintype R]
    [Nonempty R] {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M) (j : Fin (k + 1))
    (hc : c.lookup (m, j) = none) :
    (PMF.uniformOfFintype R).bind (fun r =>
        (spongeCompleteCache (((m, j), r) :: c)).map fun cache => (r, cache)) =
      (spongeCompleteCache c).bind fun cache =>
        (RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)) m cache).map
          fun (d, cache') => (d j, cache') := by
  have hpi := spongeFillMsg_bind_cons c m j hc
  simp_rw [spongeCompleteCache_step_P_miss_pull c m j, PMF.map_bind]
  rw [PMF.bind_comm]
  by_cases hm : m ∈ c.map (·.1.1)
  · conv_rhs =>
      unfold spongeCompleteCache
      dsimp only [Function.comp_def]
      rw [spongeCompleteOn_cons_mem_pull c m _ hm]
    rw [PMF.bind_bind]
    congr 1
    funext cache
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
    have hupd : (fun d : Fin (k + 1) → R =>
        (RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)) m
          (Function.update cache m (some d))).map fun (d', c') => (d' j, c')) =
        fun d => PMF.pure (d j, Function.update cache m (some d)) := funext fun d => by
      rw [RandomOracle.answer_of_some _ _ m d (Function.update_self m (some d) cache), PMF.pure_map]
    rw [hupd]
    simpa [PMF.map_bind, PMF.map_comp, PMF.map, Function.comp_def] using
      congrArg (PMF.map fun p : R × (Fin (k + 1) → R) =>
        (p.1, Function.update cache m (some p.2))) hpi
  · have hfilt : (c.map (·.1.1)).filter (· ≠ m) = c.map (·.1.1) :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true fun heq => hm (heq ▸ hx)
    rw [hfilt]
    unfold spongeCompleteCache
    dsimp only [Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun cache hcache => ?_
    rw [RandomOracle.answer_of_none _ _ m (spongeCompleteOn_support_none c _ hcache hm),
      PMF.map_comp]
    have hstep := congrArg (PMF.map fun p : R × (Fin (k + 1) → R) =>
        (p.1, Function.update cache m (some p.2))) hpi
    rw [spongeFillMsg_eq_uniform (spongeLookup_none_of_notMem_map c m hm)] at hstep
    simpa [PMF.map_bind, PMF.map_comp, Function.comp_def] using hstep

private theorem spongeCompleteCache_step_P_hit {M R : Type} [DecidableEq M] [Fintype R]
    [Nonempty R] {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M) (j : Fin (k + 1)) (r : R)
    (hc : c.lookup (m, j) = some r) :
    (spongeCompleteCache c).map (fun cache => (r, cache)) =
      (spongeCompleteCache c).bind fun cache =>
        (RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)) m cache).map
          fun (d, cache') => (d j, cache') := by
  obtain ⟨l1, l2, heq, _⟩ := List.lookup_eq_some_iff.mp hc
  have hm : m ∈ c.map (·.1.1) :=
    List.mem_map.mpr ⟨((m, j), r), heq ▸ List.mem_append_right _ List.mem_cons_self, rfl⟩
  unfold spongeCompleteCache
  dsimp only [Function.comp_def]
  rw [spongeCompleteOn_cons_mem_pull c m _ hm, PMF.map_bind, PMF.bind_bind]
  congr 1
  funext cache
  rw [PMF.bind_map, PMF.map_comp]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_
  have hdj : d j = r := by
    have h := (Probability.PMF.mem_support_pi_iff _ _).mp hd j
    simp only [hc, PMF.mem_support_pure_iff] at h
    exact h
  dsimp only [Function.comp_def]
  have hupd : (Function.update cache m (some d) :
      RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)) m = some d :=
    Function.update_self m (some d) cache
  rw [RandomOracle.answer_of_some _ _ m d hupd, PMF.pure_map]
  simp [hdj]

private theorem spongeInsertMissing_step_props {M R : Type} [DecidableEq M] {k : ℕ}
    (m : M) (d : Fin (k + 1) → R) (acc : List ((M × Fin (k + 1)) × R)) (j₀ : Fin (k + 1))
    (hacc : ∀ j r, acc.lookup (m, j) = some r → d j = r) :
    let nxt := match acc.lookup (m, j₀) with | some _ => acc | none => ((m, j₀), d j₀) :: acc
    (∀ j r, nxt.lookup (m, j) = some r → d j = r) ∧
      nxt.lookup (m, j₀) = some (d j₀) ∧
      (∀ j r, acc.lookup (m, j) = some r → nxt.lookup (m, j) = some r) ∧
      (∀ m' j, m' ≠ m → nxt.lookup (m', j) = acc.lookup (m', j)) ∧
      (∀ e ∈ acc, e ∈ nxt) := by
  intro nxt
  dsimp only [nxt]
  cases hlu : acc.lookup (m, j₀) with
  | some v => exact ⟨hacc, hacc j₀ v hlu ▸ hlu, fun _ _ h => h, fun _ _ _ => rfl, fun _ h => h⟩
  | none =>
    refine ⟨fun j r hl => ?_, by simp, fun j r hl => ?_, fun m' j hne => ?_,
      fun _ he => List.mem_cons_of_mem _ he⟩
    · by_cases hjj : j = j₀
      · subst hjj
        simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl
        exact hl
      · have hne : (m, j) ≠ (m, j₀) := fun h => hjj (Prod.mk.inj h).2
        simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hne] at hl
        exact hacc j r hl
    · have hne : (m, j) ≠ (m, j₀) := fun h => by
        rw [h, hlu] at hl
        cases hl
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne, hl]
    · have hne' : (m', j) ≠ (m, j₀) := fun h => hne (Prod.mk.inj h).1
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne']

theorem spongeInsertMissing_lookup {M R : Type} [DecidableEq M] {k : ℕ}
    (m : M) (d : Fin (k + 1) → R) (c : List ((M × Fin (k + 1)) × R))
    (hagree : ∀ j r, c.lookup (m, j) = some r → d j = r) :
    (∀ j, (spongeInsertMissing m d c).lookup (m, j) = some (d j)) ∧
      (∀ m' j, m' ≠ m → (spongeInsertMissing m d c).lookup (m', j) = c.lookup (m', j)) ∧
      (∀ e ∈ c, e ∈ spongeInsertMissing m d c) ∧
      m ∈ (spongeInsertMissing m d c).map (Prod.fst ∘ Prod.fst) := by
  let step := fun (acc : List ((M × Fin (k + 1)) × R)) (j : Fin (k + 1)) =>
    match acc.lookup (m, j) with | some _ => acc | none => ((m, j), d j) :: acc
  have hfold : ∀ (js : List (Fin (k + 1))) (acc : List ((M × Fin (k + 1)) × R)),
      (∀ j r, acc.lookup (m, j) = some r → d j = r) →
      (∀ j ∈ js, (js.foldl step acc).lookup (m, j) = some (d j)) ∧
      (∀ j r, acc.lookup (m, j) = some r → (js.foldl step acc).lookup (m, j) = some r) ∧
      (∀ m' j, m' ≠ m → (js.foldl step acc).lookup (m', j) = acc.lookup (m', j)) ∧
      (∀ e ∈ acc, e ∈ js.foldl step acc) := by
    intro js
    induction js with
    | nil =>
      intro acc _
      exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ h => h, fun _ _ _ => rfl, fun _ h => h⟩
    | cons j₀ js ih =>
      intro acc hacc
      obtain ⟨ha, hj₀, ho, hot, hsub⟩ := spongeInsertMissing_step_props m d acc j₀ hacc
      obtain ⟨h1, h2, h3, h4⟩ := ih (step acc j₀) ha
      refine ⟨fun j hj => ?_, fun j r hl => h2 j r (ho j r hl),
        fun m' j hne => (h3 m' j hne).trans (hot m' j hne), fun e he => h4 e (hsub e he)⟩
      rcases List.mem_cons.mp hj with hj0 | hrest
      · exact hj0 ▸ h2 j₀ (d j₀) hj₀
      · exact h1 j hrest
  obtain ⟨h1, _, h3, h4⟩ := hfold (List.finRange (k + 1)) c hagree
  have hall : ∀ j, (spongeInsertMissing m d c).lookup (m, j) = some (d j) :=
    fun j => h1 j (List.mem_finRange j)
  refine ⟨hall, h3, h4, ?_⟩
  obtain ⟨l1, l2, heq, _⟩ := List.lookup_eq_some_iff.mp (hall ⟨0, Nat.zero_lt_succ k⟩)
  exact List.mem_map.mpr ⟨((m, ⟨0, Nat.zero_lt_succ k⟩), d ⟨0, Nat.zero_lt_succ k⟩),
    heq ▸ List.mem_append_right _ List.mem_cons_self, rfl⟩

private theorem spongeInsertMissing_filter_ne {M R : Type} [DecidableEq M] {k : ℕ}
    (c : List ((M × Fin (k + 1)) × R)) (m : M) (d : Fin (k + 1) → R) :
    ((spongeInsertMissing m d c).map (·.1.1)).filter (· ≠ m) =
      (c.map (·.1.1)).filter (· ≠ m) := by
  have hfold_map : ∀ (js : List (Fin (k + 1))) (acc : List ((M × Fin (k + 1)) × R)),
      ((js.foldl (fun a j => match a.lookup (m, j) with
          | some _ => a | none => ((m, j), d j) :: a) acc).map (·.1.1)).filter (· ≠ m) =
        (acc.map (·.1.1)).filter (· ≠ m) := by
    intro js
    induction js with
    | nil =>
      intro _
      rfl
    | cons j₀ js ih =>
      intro acc
      rw [List.foldl_cons, ih]
      cases acc.lookup (m, j₀) <;> simp
  exact hfold_map (List.finRange (k + 1)) c

private theorem spongeCompleteCache_insertMissing_eq {M R : Type} [DecidableEq M] [Fintype R]
    [Nonempty R] {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M)
    {d : Fin (k + 1) → R} (hd : d ∈ (spongeFillMsg c m).support) :
    spongeCompleteCache (spongeInsertMissing m d c) =
      (spongeCompleteOn c ((c.map (·.1.1)).filter (· ≠ m))).map
        fun cache => Function.update cache m (some d) := by
  have hagree : ∀ j r, c.lookup (m, j) = some r → d j = r := fun j r hl => by
    have h := (Probability.PMF.mem_support_pi_iff _ _).mp hd j
    simp only [hl, PMF.mem_support_pure_iff] at h
    exact h
  obtain ⟨hall, hother, _, hmem⟩ := spongeInsertMissing_lookup m d c hagree
  dsimp only [Function.comp_def] at hmem
  unfold spongeCompleteCache
  dsimp only [Function.comp_def]
  rw [spongeCompleteOn_cons_mem_pull _ m _ hmem, spongeFillMsg_eq_pure hall,
    spongeInsertMissing_filter_ne]
  rw [spongeCompleteOn_congr (c₂ := c) fun m' hm' j =>
    hother m' j (by simpa using (List.mem_filter.mp hm').2)]
  simp [PMF.map, PMF.pure_bind, Function.comp_def]

private theorem spongeCompleteCache_step_H {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M) :
    (spongeFillMsg c m).bind (fun d =>
        (spongeCompleteCache (spongeInsertMissing m d c)).map fun cache => (d, cache)) =
      (spongeCompleteCache c).bind fun cache =>
        RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)) m cache := by
  rw [Probability.PMF.bind_congr_on_support _ _ _ fun d hd => by
    rw [spongeCompleteCache_insertMissing_eq c m hd, PMF.map_comp]]
  simp only [PMF.map, Function.comp_def]
  rw [PMF.bind_comm]
  by_cases hm : m ∈ c.map (·.1.1)
  · conv_rhs =>
      unfold spongeCompleteCache
      dsimp only [Function.comp_def]
      rw [spongeCompleteOn_cons_mem_pull c m _ hm]
    rw [PMF.bind_bind]
    congr 1
    funext cache
    simp only [PMF.bind_map, Function.comp_def]
    congr 1
    funext d
    have hupd : (Function.update cache m (some d) :
        RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)) m = some d :=
      Function.update_self m (some d) cache
    rw [RandomOracle.answer_of_some _ _ m d hupd]
  · have hfilt : (c.map (·.1.1)).filter (· ≠ m) = c.map (·.1.1) :=
      List.filter_eq_self.mpr fun x hx =>
        decide_eq_true fun heq => hm (heq ▸ hx)
    rw [hfilt]
    unfold spongeCompleteCache
    dsimp only [Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun cache hcache => ?_
    rw [RandomOracle.answer_of_none _ _ m (spongeCompleteOn_support_none c _ hcache hm),
      spongeFillMsg_eq_uniform (spongeLookup_none_of_notMem_map c m hm)]
    rfl

/-! ### Association-list helpers, partial sponge walks, and touched capacities -/

/-- Follow a sequence of absorbed blocks along recorded primitive table `T` from state `st`. -/
@[expose] def spongeWalk {R C : Type} [AddGroup R] [DecidableEq R] [DecidableEq C]
    (T : List ((R × C) × (R × C))) : R × C → List R → Option (R × C)
  | st, [] => some st
  | st, b :: bs => (T.lookup (st.1 + b, st.2)).bind fun st' => spongeWalk T st' bs

theorem spongeWalk_append {R C : Type} [AddGroup R] [DecidableEq R] [DecidableEq C]
    (T : List ((R × C) × (R × C))) (st : R × C) (a b : List R) :
    spongeWalk T st (a ++ b) = (spongeWalk T st a).bind fun st' => spongeWalk T st' b := by
  induction a generalizing st with
  | nil => simp [spongeWalk]
  | cons x xs ih =>
    simp only [List.cons_append, spongeWalk]
    cases T.lookup (st.1 + x, st.2) <;> simp [ih]

theorem spongeWalk_concat {R C : Type} [AddGroup R] [DecidableEq R] [DecidableEq C]
    (T : List ((R × C) × (R × C))) (st : R × C) (a : List R) (b : R) :
    spongeWalk T st (a ++ [b]) =
      (spongeWalk T st a).bind fun st' => T.lookup (st'.1 + b, st'.2) := by
  rw [spongeWalk_append]
  cases spongeWalk T st a <;> simp [spongeWalk]

theorem spongeWalk_mono_of_sub {R C : Type} [AddGroup R] [DecidableEq R] [DecidableEq C]
    {T₁ T₂ : List ((R × C) × (R × C))} (hsub : ∀ e ∈ T₁, e ∈ T₂)
    (hnd : T₂.Pairwise (fun a b => a.1 ≠ b.1))
    {st v : R × C} {bs : List R} (hw : spongeWalk T₁ st bs = some v) :
    spongeWalk T₂ st bs = some v := by
  induction bs generalizing st with
  | nil => exact hw
  | cons b bs ih =>
    simp only [spongeWalk, Option.bind_eq_some_iff] at hw ⊢
    obtain ⟨st', hl, hrest⟩ := hw
    exact ⟨st', (List.lookup_eq_some_iff_mem
      (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hnd))).mpr
      (hsub _ (List.mem_of_lookup_eq_some hl)), ih hrest⟩

theorem spongeWalk_cons_preserve {R C : Type} [AddGroup R] [DecidableEq R] [DecidableEq C]
    {T : List ((R × C) × (R × C))} {x y : R × C} (hx : T.lookup x = none)
    {st v : R × C} {bs : List R} (hw : spongeWalk T st bs = some v) :
    spongeWalk ((x, y) :: T) st bs = some v := by
  induction bs generalizing st with
  | nil => exact hw
  | cons b bs ih =>
    simp only [spongeWalk, Option.bind_eq_some_iff] at hw ⊢
    obtain ⟨st', hl, hrest⟩ := hw
    have hne : (st.1 + b, st.2) ≠ x := fun heq => by
      subst heq
      simp [hx] at hl
    refine ⟨st', ?_, ih hrest⟩
    rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hne]
    exact hl

/-- Capacities already touched by `0` or by any domain/range entry of `T`. -/
@[expose] def spongeTouchedCap {R C : Type} [Zero C]
    (T : List ((R × C) × (R × C))) (c : C) : Prop :=
  c = 0 ∨ ∃ p ∈ T, let ((_, c₁), (_, c₂)) := p; c₁ = c ∨ c₂ = c

/-- Decidable boolean test for `spongeTouchedCap`. -/
@[expose] def spongeTouchedCapBool {R C : Type} [Zero C] [DecidableEq C]
    (T : List ((R × C) × (R × C))) (c : C) : Bool :=
  decide (c = 0) || T.any fun ((_, c₁), (_, c₂)) => decide (c₁ = c ∨ c₂ = c)

theorem spongeTouchedCapBool_eq_true_iff {R C : Type} [Zero C] [DecidableEq C]
    (T : List ((R × C) × (R × C))) (c : C) :
    spongeTouchedCapBool T c = true ↔ spongeTouchedCap T c := by
  simp [spongeTouchedCapBool, spongeTouchedCap]

private theorem spongeCard_filter_touchedCap_le {R C : Type} [Zero C] [Fintype C] [DecidableEq C]
    (T : List ((R × C) × (R × C))) :
    (Finset.univ.filter fun c : C => spongeTouchedCapBool T c = true).card ≤ 2 * T.length + 1 := by
  have hsub : (Finset.univ.filter fun c : C => spongeTouchedCapBool T c = true) ⊆
      ({(0 : C)} ∪ (T.map fun p => p.1.2).toFinset) ∪ (T.map fun p => p.2.2).toFinset := by
    intro c hc
    rw [Finset.mem_filter, spongeTouchedCapBool_eq_true_iff] at hc
    rcases hc.2 with rfl | ⟨p, hp, hcc⟩
    · simp
    · rcases (by simpa using hcc : p.1.2 = c ∨ p.2.2 = c) with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (List.mem_toFinset.mpr (List.mem_map_of_mem hp)))
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hp))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    ({(0 : C)} ∪ (T.map fun p => p.1.2).toFinset) (T.map fun p => p.2.2).toFinset
  have h3 := Finset.card_union_le {(0 : C)} (T.map fun p => p.1.2).toFinset
  have h4 : (T.map fun p => p.1.2).toFinset.card ≤ T.length :=
    (List.toFinset_card_le _).trans (by simp)
  have h5 : (T.map fun p => p.2.2).toFinset.card ≤ T.length :=
    (List.toFinset_card_le _).trans (by simp)
  simp only [Finset.card_singleton] at h3
  omega

/-! ### Coupled state and unified two-phase execution -/

/-- Two-phase coupled state for Sponge indifferentiability. -/
structure SpongeCoupledState (M R C : Type) (k : ℕ) where
  /-- Per-block lazy cache for the ideal random oracle `F`. -/
  cacheF : List ((M × Fin (k + 1)) × R)
  /-- Messages queried by `D` to `H`, completed in Phase 2. -/
  hQueries : List M
  /-- Recorded primitive input-output pairs `(x, y)`. -/
  table : List ((R × C) × (R × C))
  /-- Capacity tree mapping reachable capacity `c` to `(rate, absorbedBlocks)`. -/
  capTree : C → Option (R × List R)
  /-- Capacity-collision bad-event flag. -/
  bad : Bool

/-- Initial sponge coupled state with capacity `0` mapped to `(0, [])`. -/
@[expose] def spongeCoupledInit {M R C : Type} [Zero R] [Zero C] [DecidableEq C] {k : ℕ} :
    SpongeCoupledState M R C k :=
  ⟨[], [], [], fun c => if c = 0 then some (0, []) else none, false⟩

/-- Coupled state update after an `H(m)` query returning `d`. -/
@[expose] def spongeStepH {M R C : Type} [DecidableEq M] {k : ℕ}
    (st : SpongeCoupledState M R C k) (m : M) (d : Fin (k + 1) → R) : SpongeCoupledState M R C k :=
  { st with cacheF := spongeInsertMissing m d st.cacheF, hQueries := m :: st.hQueries }

/-- Coupled state update on a fresh `.forward x` decoding to uncached `(m, j)`. -/
@[expose] def spongeStepFwdDecodeMiss {M R C : Type} [Zero C] [DecidableEq C] {k : ℕ}
    (st : SpongeCoupledState M R C k) (x : R × C) (blks : List R) (m : M) (j : Fin (k + 1))
    (y : R × C) : SpongeCoupledState M R C k :=
  { st with
    cacheF := ((m, j), y.1) :: st.cacheF
    table := (x, y) :: st.table
    capTree := spongeUpdateCapTree st.capTree y blks
    bad := st.bad || spongeTouchedCapBool st.table y.2 }

/-- Coupled state update on a fresh `.forward x` from a node in `capTree` without adding to
`cacheF`. -/
@[expose] def spongeStepFwdOnTree {M R C : Type} [Zero C] [DecidableEq C] {k : ℕ}
    (st : SpongeCoupledState M R C k) (x : R × C) (blks : List R) (y : R × C) :
    SpongeCoupledState M R C k :=
  { st with
    table := (x, y) :: st.table
    capTree := spongeUpdateCapTree st.capTree y blks
    bad := st.bad || spongeTouchedCapBool st.table y.2 }

/-- Coupled state update on a fresh `.forward x` outside `capTree`. -/
@[expose] def spongeStepFwdOffTree {M R C : Type} [Zero C] [DecidableEq C] {k : ℕ}
    (st : SpongeCoupledState M R C k) (x y : R × C) : SpongeCoupledState M R C k :=
  { st with table := (x, y) :: st.table, bad := st.bad || spongeTouchedCapBool st.table y.2 }

/-- Coupled state update on a fresh `.inverse y` returning `x`. -/
@[expose] def spongeStepInv {M R C : Type} [Zero C] [DecidableEq C] {k : ℕ}
    (st : SpongeCoupledState M R C k) (x y : R × C) : SpongeCoupledState M R C k :=
  { st with table := (x, y) :: st.table, bad := st.bad || spongeTouchedCapBool st.table x.2 }

/-- Single forward primitive transition in the coupled execution (shared by Phase 1 and Phase 2). -/
@[expose] noncomputable def spongeCoupledFwdStep {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (x : R × C) :
    StateT (SpongeCoupledState M R C k) PMF (R × C) := fun st =>
  match st.table.lookup x with
  | some y => PMF.pure (y, st)
  | none =>
    match st.capTree x.2 with
    | some (prevR, pref) =>
      let blks := pref ++ [-prevR + x.1]
      match spongeDecodePos k padInv blks with
      | some (m, j) =>
        match st.cacheF.lookup (m, j) with
        | some yr =>
          (PMF.uniformOfFintype C).map fun yc => ((yr, yc), spongeStepFwdOnTree st x blks (yr, yc))
        | none =>
          (PMF.uniformOfFintype R).bind fun yr =>
            (PMF.uniformOfFintype C).map fun yc =>
              ((yr, yc), spongeStepFwdDecodeMiss st x blks m j (yr, yc))
      | none =>
        (PMF.uniformOfFintype R).bind fun yr =>
          (PMF.uniformOfFintype C).map fun yc =>
            ((yr, yc), spongeStepFwdOnTree st x blks (yr, yc))
    | none =>
      (PMF.uniformOfFintype R).bind fun yr =>
        (PMF.uniformOfFintype C).map fun yc =>
          ((yr, yc), spongeStepFwdOffTree st x (yr, yc))

/-- Phase 1 coupled handler for bidirectional Sponge queries. -/
@[expose] noncomputable def spongePhase1Handler {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) :
    (q : ℕ ⊕ (M ⊕ PermQuery (R × C))) →
      StateT (SpongeCoupledState M R C k) PMF
        (probOracleSpec (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) q)
  | .inl n => StateT.lift (ProbComp.unifOracle n)
  | .inr (.inl m) => fun st => (spongeFillMsg st.cacheF m).map fun d => (d, spongeStepH st m d)
  | .inr (.inr (.forward x)) => spongeCoupledFwdStep k padInv x
  | .inr (.inr (.inverse y)) => fun st =>
      match invLookup st.table y with
      | some x => PMF.pure (x, st)
      | none =>
        (PMF.uniformOfFintype R).bind fun xr =>
          (PMF.uniformOfFintype C).map fun xc => ((xr, xc), spongeStepInv st (xr, xc) y)

/-- Phase 2 completion of a block sequence starting from sponge state `cur`. -/
@[expose] noncomputable def spongePhase2Blocks {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) :
    R × C → List R → StateT (SpongeCoupledState M R C k) PMF (R × C)
  | cur, [] => pure cur
  | cur, b :: bs => do
    let cur' ← spongeCoupledFwdStep k padInv (cur.1 + b, cur.2)
    spongePhase2Blocks k padInv cur' bs

/-- Phase 2 completion of all recorded `H`-queries `ms`, completing `pad m ++ List.replicate k 0`
(total `(pad m).length + k` steps per message `m`). -/
@[expose] noncomputable def spongePhase2All {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M) :
    List M → StateT (SpongeCoupledState M R C k) PMF Unit
  | [] => pure ()
  | m :: ms => do
    let _ ← spongePhase2Blocks k padInv (0, 0) (pad m ++ List.replicate k 0)
    spongePhase2All pad k padInv ms

/-- Two-phase sponge coupled execution starting from state `st`. -/
@[expose] noncomputable def spongeCoupledFrom {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    (st : SpongeCoupledState M R C k) : PMF (Bool × SpongeCoupledState M R C k) :=
  ((interpret (spongePhase1Handler k padInv) D).run st).bind fun (out, st₁) =>
    ((spongePhase2All pad k padInv st₁.hQueries).run st₁).map fun (_, st₂) => (out, st₂)

/-- Full two-phase sponge coupled execution from `spongeCoupledInit`. -/
@[expose] noncomputable def spongeCoupledRun {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) :
    PMF (Bool × SpongeCoupledState M R C k) :=
  spongeCoupledFrom pad k padInv D spongeCoupledInit

/-! ### Ideal marginal equivalence via `spongeCompleteCache` -/

private def spongeToROState {M R : Type} {k : ℕ} [DecidableEq M] [Fintype R] [Nonempty R]
    (f : RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)) :
    (indiffLazyUniformRO M (Fin (k + 1) → R)).State :=
  f

private def spongeToSimState {M R C : Type} {k : ℕ}
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (padInv : List R → Option M) (s : SpongeIndiffSimState R C) :
    (simSpongeRP (M := M) (R := R) (C := C) k padInv).State :=
  s

private noncomputable def spongeRelate {M R C : Type} [DecidableEq M] [AddGroup R]
    [Fintype R] [Nonempty R] [DecidableEq R] [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} (padInv : List R → Option M) (st : SpongeCoupledState M R C k) :
    PMF ((indiffLazyUniformRO M (Fin (k + 1) → R)).State ×
      (simSpongeRP (M := M) (R := R) (C := C) k padInv).State) :=
  (spongeCompleteCache st.cacheF).map fun f =>
    (spongeToROState (M := M) (R := R) (k := k) f,
      spongeToSimState padInv (SpongeIndiffSimState.mk st.table st.capTree))

private theorem spongeRelate_bind {M R C : Type} [DecidableEq M] [AddGroup R] [Fintype R]
    [Nonempty R] [DecidableEq R] [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} (padInv : List R → Option M)
    (q : ℕ ⊕ (M ⊕ PermQuery (R × C))) (st : SpongeCoupledState M R C k) :
    (spongeRelate padInv st).bind
        (indiffIdealHandler (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv) q) =
      (spongeCompleteCache st.cacheF).bind fun f =>
        indiffIdealHandler (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv) q
          (spongeToROState (M := M) (R := R) (k := k) f,
            spongeToSimState padInv ⟨st.table, st.capTree⟩) :=
  PMF.bind_map _ _ _

private theorem spongeInterpret_sampleRC {M R C S T : Type} [Fintype R] [Nonempty R]
    [Fintype C] [Nonempty C] {k : ℕ}
    (ans : (q : M) → StateT S PMF (Fin (k + 1) → R)) (f : S)
    (g : R → C → (R × C) × SpongeIndiffSimState R C)
    (wrap : S × SpongeIndiffSimState R C → T) :
    ((interpret (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) ans)
      (do let a ← ProbOracleComp.sample (ProbComp.uniform R)
          let b ← ProbOracleComp.sample (ProbComp.uniform C)
          pure (g a b))).run f).map (fun ((r, s'), f') => (r, wrap (f', s'))) =
      (PMF.uniformOfFintype R).bind fun a => (PMF.uniformOfFintype C).map fun b =>
        ((g a b).1, wrap (f, (g a b).2)) := by
  rw [run_interpret_bind, ProbOracleComp.run_interpret_sample, ProbComp.eval_uniform]
  simp only [PMF.monad_bind_eq_bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
  congr 1
  funext a
  rw [run_interpret_bind, ProbOracleComp.run_interpret_sample, ProbComp.eval_uniform]
  simp only [run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private theorem spongeRelate_bind_sampleRC {M R C : Type} [DecidableEq M] [AddGroup R]
    [Fintype R] [Nonempty R] [DecidableEq R] [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} (padInv : List R → Option M)
    (cacheF : List ((M × Fin (k + 1)) × R)) (hq : List M)
    (tbl : R → C → List ((R × C) × (R × C)))
    (ct : R → C → C → Option (R × List R)) (bad : R → C → Bool) :
    (((PMF.uniformOfFintype R).bind fun a => (PMF.uniformOfFintype C).map fun b =>
        ((a, b), (⟨cacheF, hq, tbl a b, ct a b, bad a b⟩ : SpongeCoupledState M R C k))).bind
        fun (p, s') => (spongeRelate padInv s').map (p, ·)) =
      (spongeCompleteCache cacheF).bind fun f =>
        (PMF.uniformOfFintype R).bind fun a => (PMF.uniformOfFintype C).map fun b =>
          ((a, b), (spongeToROState (M := M) (R := R) (k := k) f,
            spongeToSimState padInv (SpongeIndiffSimState.mk (tbl a b) (ct a b)))) := by
  simp only [spongeRelate, pmf_norm, Function.comp_def]
  pmf_swap

private theorem spongePhase1_sim_sampleRC {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} (padInv : List R → Option M) (p : PermQuery (R × C))
    (st : SpongeCoupledState M R C k) (lhs : PMF ((R × C) × SpongeCoupledState M R C k))
    (tbl : R → C → List ((R × C) × (R × C))) (ct : R → C → C → Option (R × List R))
    (bad : R → C → Bool)
    (hlhs : lhs = (PMF.uniformOfFintype R).bind fun a => (PMF.uniformOfFintype C).map fun b =>
      ((a, b), (⟨st.cacheF, st.hQueries, tbl a b, ct a b, bad a b⟩ : SpongeCoupledState M R C k)))
    (hrhs : ∀ f : RandomOracle.Cache (fun _ : M => Fin (k + 1) → R),
      indiffIdealHandler (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv)
          (.inr (.inr p))
          (spongeToROState (M := M) (R := R) (k := k) f,
            spongeToSimState padInv ⟨st.table, st.capTree⟩) =
        ((interpret (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
            (RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R))))
          (do let a ← ProbOracleComp.sample (ProbComp.uniform R)
              let b ← ProbOracleComp.sample (ProbComp.uniform C)
              pure ((a, b), SpongeIndiffSimState.mk (tbl a b) (ct a b)))).run f).map
          fun (q', f') => (q'.1,
            (spongeToROState (M := M) (R := R) (k := k) f', spongeToSimState padInv q'.2))) :
    lhs.bind (fun (a, s') => (spongeRelate padInv s').map (a, ·)) =
      (spongeRelate padInv st).bind
        (indiffIdealHandler (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv)
          (.inr (.inr p))) := by
  rw [spongeRelate_bind, hlhs]
  have hsim (f) := (hrhs f).trans (spongeInterpret_sampleRC
    (RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R))) f
    (fun a b => ((a, b), SpongeIndiffSimState.mk (tbl a b) (ct a b)))
    (fun (p : RandomOracle.Cache (fun _ : M => Fin (k + 1) → R) × SpongeIndiffSimState R C) =>
      (spongeToROState (M := M) (R := R) (k := k) p.1, spongeToSimState padInv p.2)))
  simp_rw [hsim]
  exact spongeRelate_bind_sampleRC padInv st.cacheF st.hQueries tbl ct bad

private theorem spongePhase1_sim_fwd_decode {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (x : R × C) (st : SpongeCoupledState M R C k)
    (prevR : R) (pref : List R) (m : M) (j : Fin (k + 1))
    (hl : st.table.lookup x = none) (hct : st.capTree x.2 = some (prevR, pref))
    (hdec : spongeDecodePos k padInv (pref ++ [-prevR + x.1]) = some (m, j)) :
    (spongeCoupledFwdStep k padInv x st).bind (fun (a, s') => (spongeRelate padInv s').map (a, ·)) =
      (spongeRelate padInv st).bind
        (indiffIdealHandler (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv)
          (.inr (.inr (.forward x)))) := by
  let blks := pref ++ [-prevR + x.1]
  have hrhs (f : RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)) :
      indiffIdealHandler (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv)
          (.inr (.inr (.forward x)))
          (spongeToROState (M := M) (R := R) (k := k) f,
            spongeToSimState padInv ⟨st.table, st.capTree⟩) =
        (RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)) m f).bind
          fun x_1 => (PMF.uniformOfFintype C).map fun yc =>
            ((x_1.1 j, yc), (spongeToROState (M := M) (R := R) (k := k) x_1.2,
              spongeToSimState padInv
                (SpongeIndiffSimState.mk ((x, (x_1.1 j, yc)) :: st.table)
                  (spongeUpdateCapTree st.capTree (x_1.1 j, yc) blks)))) := by
    unfold indiffIdealHandler
    dsimp only [sumHandler, simSpongeRP, spongeToSimState]
    unfold simSpongeForward
    simp only [hl, hct, hdec]
    rw [run_interpret_bind, ProbOracleComp.query, run_interpret_query]
    rw [PMF.monad_bind_eq_bind, PMF.map_bind]
    congr 1
    funext ⟨d, f'⟩
    rw [run_interpret_bind, ProbOracleComp.run_interpret_sample, ProbComp.eval_uniform]
    simp only [run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.map, pmf_norm, Function.comp_def, blks]
    rfl
  rw [spongeRelate_bind]
  simp_rw [hrhs]
  have hrhs_pull :
      ((spongeCompleteCache st.cacheF).bind fun f =>
          (RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)) m f).bind
            fun x_1 => (PMF.uniformOfFintype C).map fun yc =>
              ((x_1.1 j, yc), (spongeToROState (M := M) (R := R) (k := k) x_1.2,
                spongeToSimState (k := k) padInv
                  (SpongeIndiffSimState.mk ((x, (x_1.1 j, yc)) :: st.table)
                    (spongeUpdateCapTree st.capTree (x_1.1 j, yc) blks))))) =
        ((spongeCompleteCache st.cacheF).bind fun f =>
          (RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)) m f).map
            fun x_1 => (x_1.1 j, x_1.2)).bind fun p =>
          (PMF.uniformOfFintype C).map fun yc =>
            ((p.1, yc), (spongeToROState (M := M) (R := R) (k := k) p.2,
              spongeToSimState (k := k) padInv
                (SpongeIndiffSimState.mk ((x, (p.1, yc)) :: st.table)
                  (spongeUpdateCapTree st.capTree (p.1, yc) blks)))) := by
    simp only [PMF.map, pmf_norm, Function.comp_def]
  rw [hrhs_pull]
  unfold spongeCoupledFwdStep spongeRelate
  simp only [hl, hct, hdec]
  cases hc : st.cacheF.lookup (m, j) with
  | some yr =>
    dsimp only
    rw [← spongeCompleteCache_step_P_hit st.cacheF m j yr hc]
    simp only [PMF.map, pmf_norm, Function.comp_def, spongeStepFwdOnTree, blks]
    pmf_swap
  | none =>
    dsimp only
    rw [← spongeCompleteCache_step_P_miss st.cacheF m j hc]
    simp only [PMF.map, pmf_norm, Function.comp_def, spongeStepFwdDecodeMiss, blks]
    pmf_swap

private theorem spongePhase1_sim_fwd {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (x : R × C) (st : SpongeCoupledState M R C k) :
    (spongeCoupledFwdStep k padInv x st).bind (fun (a, s') => (spongeRelate padInv s').map (a, ·)) =
      (spongeRelate padInv st).bind
        (indiffIdealHandler (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv)
          (.inr (.inr (.forward x)))) := by
  cases hl : st.table.lookup x with
  | some y =>
    unfold spongeCoupledFwdStep
    simp only [hl, PMF.pure_bind]
    rw [spongeRelate_bind]
    have hrhs (f : RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)) :
        indiffIdealHandler (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv)
            (.inr (.inr (.forward x)))
            (spongeToROState (M := M) (R := R) (k := k) f,
              spongeToSimState padInv ⟨st.table, st.capTree⟩) =
          PMF.pure (y, (spongeToROState (M := M) (R := R) (k := k) f,
            spongeToSimState padInv ⟨st.table, st.capTree⟩)) := by
      unfold indiffIdealHandler
      dsimp only [sumHandler, simSpongeRP, spongeToSimState]
      unfold simSpongeForward
      simp only [hl]
      rw [run_interpret_pure]
      simp only [PMF.monad_pure_eq_pure, PMF.pure_map]
    simp_rw [hrhs]
    rw [spongeRelate, PMF.map_comp, PMF.map]
    rfl
  | none =>
    cases hct : st.capTree x.2 with
    | none =>
      exact spongePhase1_sim_sampleRC padInv (.forward x) st
        (spongeCoupledFwdStep k padInv x st)
        (fun yr yc => (x, (yr, yc)) :: st.table) (fun _ _ => st.capTree)
        (fun _ yc => st.bad || spongeTouchedCapBool st.table yc)
        (by
          unfold spongeCoupledFwdStep
          simp only [hl, hct, spongeStepFwdOffTree])
        fun _ => by
          unfold indiffIdealHandler
          dsimp only [sumHandler, indiffLazyUniformRO, simSpongeRP, spongeToROState,
            spongeToSimState]
          unfold simSpongeForward
          simp only [hl, hct]
          rfl
    | some pair =>
      rcases pair with ⟨prevR, pref⟩
      cases hdec : spongeDecodePos k padInv (pref ++ [-prevR + x.1]) with
      | some mj =>
        exact spongePhase1_sim_fwd_decode k padInv x st prevR pref mj.1 mj.2 hl hct hdec
      | none =>
        exact spongePhase1_sim_sampleRC padInv (.forward x) st
          (spongeCoupledFwdStep k padInv x st)
          (fun yr yc => (x, (yr, yc)) :: st.table)
          (fun yr yc => spongeUpdateCapTree st.capTree (yr, yc) (pref ++ [-prevR + x.1]))
          (fun _ yc => st.bad || spongeTouchedCapBool st.table yc)
          (by
            unfold spongeCoupledFwdStep
            simp only [hl, hct, hdec, spongeStepFwdOnTree])
          fun _ => by
            unfold indiffIdealHandler
            dsimp only [sumHandler, indiffLazyUniformRO, simSpongeRP, spongeToROState,
              spongeToSimState]
            unfold simSpongeForward
            simp only [hl, hct, hdec]
            rfl

private theorem spongePhase1_sim_inv {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (y : R × C) (st : SpongeCoupledState M R C k) :
    (spongePhase1Handler k padInv (.inr (.inr (.inverse y))) st).bind
        (fun (a, s') => (spongeRelate padInv s').map (a, ·)) =
      (spongeRelate padInv st).bind
        (indiffIdealHandler (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv)
          (.inr (.inr (.inverse y)))) := by
  cases hi : invLookup st.table y with
  | some x =>
    unfold spongePhase1Handler
    simp only [hi, PMF.pure_bind]
    rw [spongeRelate_bind]
    have hrhs (f : RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)) :
        indiffIdealHandler (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv)
            (.inr (.inr (.inverse y)))
            (spongeToROState (M := M) (R := R) (k := k) f,
              spongeToSimState padInv ⟨st.table, st.capTree⟩) =
          PMF.pure (x, (spongeToROState (M := M) (R := R) (k := k) f,
            spongeToSimState padInv ⟨st.table, st.capTree⟩)) := by
      unfold indiffIdealHandler
      dsimp only [sumHandler, simSpongeRP, spongeToSimState]
      simp only [hi]
      rw [run_interpret_pure]
      simp only [PMF.monad_pure_eq_pure, PMF.pure_map]
    simp_rw [hrhs]
    rw [spongeRelate, PMF.map_comp, PMF.map]
    rfl
  | none =>
    exact spongePhase1_sim_sampleRC padInv (.inverse y) st
      (spongePhase1Handler k padInv (.inr (.inr (.inverse y))) st)
      (fun xr xc => ((xr, xc), y) :: st.table) (fun _ _ => st.capTree)
      (fun _ xc => st.bad || spongeTouchedCapBool st.table xc)
      (by
        unfold spongePhase1Handler
        simp only [hi, spongeStepInv])
      fun _ => by
        unfold indiffIdealHandler
        dsimp only [sumHandler, indiffLazyUniformRO, simSpongeRP, spongeToROState,
          spongeToSimState]
        simp only [hi]
        rfl

/-- Marginalizing `spongeCoupledRun` recovers the ideal game with `simSpongeRP`. -/
theorem spongeCoupledRun_map_fst {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) :
    (spongeCoupledRun pad k padInv D).map Prod.fst =
      indiffIdealGame (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv) D := by
  unfold spongeCoupledRun spongeCoupledFrom indiffIdealGame
  have hconst : (fun x : Bool × SpongeCoupledState M R C k =>
      (((spongePhase2All pad k padInv x.2.hQueries).run x.2).map fun (_, st') => (x.1, st')).map
        Prod.fst) = fun x => PMF.pure x.1 := by
    funext x
    rw [PMF.map_comp]
    exact PMF.map_const _ _
  have hsim := run_interpret_simulation_fst (spongePhase1Handler k padInv)
    (indiffIdealHandler (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv))
    (spongeRelate padInv) (fun q st => ?_) D spongeCoupledInit
  · have hinit : spongeRelate (M := M) (R := R) (C := C) (k := k) padInv spongeCoupledInit =
        PMF.pure (spongeToROState (M := M) (R := R) (k := k) (fun _ => none),
          (simSpongeRP (M := M) (R := R) (C := C) k padInv).init) := by
      simp [spongeRelate, spongeCoupledInit, simSpongeRP, spongeCompleteCache, spongeCompleteOn,
        spongeToROState, spongeToSimState, PMF.pure_map]
    rw [hinit, PMF.pure_bind] at hsim
    dsimp only [indiffLazyUniformRO, simSpongeRP, spongeToROState] at hsim ⊢
    rw [PMF.pure_bind, PMF.map_bind, hconst]
    exact hsim
  · rcases q with n | (m | (x | y))
    · unfold spongePhase1Handler
      rw [spongeRelate_bind]
      have hrhs (f : RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)) :
          indiffIdealHandler (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv)
              (.inl n)
              (spongeToROState (M := M) (R := R) (k := k) f,
                spongeToSimState padInv ⟨st.table, st.capTree⟩) =
            (ProbComp.unifOracle n).map fun r =>
              (r, (spongeToROState (M := M) (R := R) (k := k) f,
                spongeToSimState padInv ⟨st.table, st.capTree⟩)) := by
        unfold indiffIdealHandler
        dsimp only [sumHandler, StateT.lift, indiffLazyUniformRO, simSpongeRP, spongeToROState,
          spongeToSimState, PMF.monad_map_eq_map, PMF.map, PMF.monad_bind_eq_bind,
          PMF.monad_pure_eq_pure, Function.comp_def]
      simp_rw [hrhs]
      simp only [spongeRelate, StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map,
        PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      rw [PMF.bind_comm]
    · unfold spongePhase1Handler
      dsimp only [spongeStepH]
      rw [spongeRelate_bind]
      have hrhs (f : RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)) :
          indiffIdealHandler (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv)
              (.inr (.inl m))
              (spongeToROState (M := M) (R := R) (k := k) f,
                spongeToSimState padInv ⟨st.table, st.capTree⟩) =
            (RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)) m f).map
              fun (d, f') =>
                (d, (spongeToROState (M := M) (R := R) (k := k) f',
                  spongeToSimState padInv ⟨st.table, st.capTree⟩)) := by
        unfold indiffIdealHandler
        dsimp only [sumHandler, indiffLazyUniformRO, simSpongeRP, spongeToROState, spongeToSimState]
      simp_rw [hrhs]
      have h := congrArg (PMF.map fun (d, f) =>
          (d, (spongeToROState (M := M) (R := R) (k := k) f,
            spongeToSimState (k := k) padInv (SpongeIndiffSimState.mk st.table st.capTree))))
        (spongeCompleteCache_step_H st.cacheF m)
      simp only [spongeRelate, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def] at h ⊢
      exact h
    · exact spongePhase1_sim_fwd k padInv x st
    · exact spongePhase1_sim_inv k padInv y st

/-! ### Exact `Q² / |C|` bad-event bound for Phase 1 + Phase 2 -/

private theorem spongeUniformC_bad_map_le {M R C : Type} [Zero C] [Fintype C] [Nonempty C]
    [DecidableEq C] {k : ℕ} (T : List ((R × C) × (R × C))) (yr : R)
    (F : C → SpongeCoupledState M R C k)
    (hF : ∀ yc, (F yc).bad = spongeTouchedCapBool T yc) :
    ((PMF.uniformOfFintype C).map fun yc => ((yr, yc), F yc)).toOuterMeasure {x | x.2.bad = true} ≤
      (2 * T.length + 1 : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  rw [PMF.toOuterMeasure_map_apply]
  have hpre : (fun yc => ((yr, yc), F yc)) ⁻¹'
      {x : (R × C) × SpongeCoupledState M R C k | x.2.bad = true} =
      {yc | spongeTouchedCapBool T yc = true} := by
    ext yc
    simp [hF yc]
  rw [hpre, Probability.PMF.toOuterMeasure_uniformOfFintype]
  gcongr
  have hfilt : (Finset.univ.filter fun x : C => x ∈ {yc | spongeTouchedCapBool T yc = true}) =
      Finset.univ.filter fun yc : C => spongeTouchedCapBool T yc = true := by
    ext yc
    simp
  rw [hfilt]
  exact Nat.cast_le.mpr (spongeCard_filter_touchedCap_le T)

private theorem spongeUniformRC_bad_bind_le {M R C : Type} [Fintype R] [Nonempty R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C] {k : ℕ} (T : List ((R × C) × (R × C)))
    (F : R × C → SpongeCoupledState M R C k)
    (hF : ∀ y, (F y).bad = spongeTouchedCapBool T y.2) :
    ((PMF.uniformOfFintype R).bind fun yr =>
        (PMF.uniformOfFintype C).map fun yc => ((yr, yc), F (yr, yc))).toOuterMeasure
          {x | x.2.bad = true} ≤
      (2 * T.length + 1 : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  have h := Probability.PMF.toOuterMeasure_bind_le_add (PMF.uniformOfFintype R)
    (fun yr => (PMF.uniformOfFintype C).map fun yc => ((yr, yc), F (yr, yc)))
    ∅ {x | x.2.bad = true} ((2 * T.length + 1 : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹)
    fun yr _ _ => spongeUniformC_bad_map_le T yr (fun yc => F (yr, yc)) fun yc => hF (yr, yc)
  simpa using h

private theorem spongeFwdStep_bad_le {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (x : R × C)
    (st : SpongeCoupledState M R C k) (hs : st.bad = false) :
    (spongeCoupledFwdStep k padInv x st).toOuterMeasure {z | z.2.bad = true} ≤
      (2 * st.table.length + 1 : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  unfold spongeCoupledFwdStep
  cases h1 : st.table.lookup x with
  | some y =>
    dsimp only
    simp [hs, PMF.toOuterMeasure_pure_apply]
  | none =>
    dsimp only
    cases h2 : st.capTree x.2 with
    | none =>
      dsimp only
      exact spongeUniformRC_bad_bind_le st.table _ fun y => by simp [spongeStepFwdOffTree, hs]
    | some pair =>
      rcases pair with ⟨prevR, pref⟩
      dsimp only
      cases h3 : spongeDecodePos k padInv (pref ++ [-prevR + x.1]) with
      | none =>
        dsimp only
        exact spongeUniformRC_bad_bind_le st.table _ fun y => by simp [spongeStepFwdOnTree, hs]
      | some mj =>
        dsimp only
        cases h4 : st.cacheF.lookup mj with
        | some yr =>
          dsimp only
          exact spongeUniformC_bad_map_le st.table yr _ fun yc => by simp [spongeStepFwdOnTree, hs]
        | none =>
          dsimp only
          exact spongeUniformRC_bad_bind_le st.table _ fun y => by
            simp [spongeStepFwdDecodeMiss, hs]

theorem spongeFwdStep_grow {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (x : R × C)
    (st : SpongeCoupledState M R C k) (z : (R × C) × SpongeCoupledState M R C k)
    (hz : z ∈ (spongeCoupledFwdStep k padInv x st).support) :
    z.2.table.length ≤ st.table.length + 1 ∧
      (st.bad = true → z.2.bad = true) ∧
      (∀ e ∈ st.table, e ∈ z.2.table) ∧
      (x, z.1) ∈ z.2.table ∧
      (∀ e ∈ st.cacheF, e ∈ z.2.cacheF) ∧ z.2.hQueries = st.hQueries := by
  unfold spongeCoupledFwdStep at hz
  cases h1 : st.table.lookup x <;> simp only [h1] at hz
  · cases h2 : st.capTree x.2 <;> simp only [h2] at hz
    · supp_cases hz
      exact ⟨by simp [spongeStepFwdOffTree], fun h => by simp [spongeStepFwdOffTree, h],
        fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self, fun _ h => h, rfl⟩
    · rename_i pair
      rcases pair with ⟨prevR, pref⟩
      dsimp only at hz
      cases h3 : spongeDecodePos k padInv (pref ++ [-prevR + x.1]) <;> simp only [h3] at hz
      · supp_cases hz
        exact ⟨by simp [spongeStepFwdOnTree], fun h => by simp [spongeStepFwdOnTree, h],
          fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self, fun _ h => h, rfl⟩
      · rename_i mj
        rcases mj with ⟨m, j⟩
        dsimp only at hz
        cases h4 : st.cacheF.lookup (m, j) <;> simp only [h4] at hz
        · supp_cases hz
          exact ⟨by simp [spongeStepFwdDecodeMiss], fun h => by simp [spongeStepFwdDecodeMiss, h],
            fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self,
            fun _ h => List.mem_cons_of_mem _ h, rfl⟩
        · supp_cases hz
          exact ⟨by simp [spongeStepFwdOnTree], fun h => by simp [spongeStepFwdOnTree, h],
            fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self, fun _ h => h, rfl⟩
  · supp_cases hz
    exact ⟨by simp, id, fun _ h => h, List.mem_of_lookup_eq_some h1, fun _ h => h, rfl⟩

private theorem spongePhase2Blocks_eq_foldlM {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (cur : R × C) (bs : List R) :
    spongePhase2Blocks k padInv cur bs =
      bs.foldlM (fun acc b => spongeCoupledFwdStep k padInv (acc.1 + b, acc.2)) cur := by
  induction bs generalizing cur with
  | nil => rfl
  | cons b bs ih =>
    simp only [spongePhase2Blocks, List.foldlM_cons]
    refine congrArg (Bind.bind _) (funext fun cur' => ih cur')

private theorem spongePhase2Blocks_bad_le {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (cur : R × C) (bs : List R)
    (st : SpongeCoupledState M R C k) (hs : st.bad = false) :
    ((spongePhase2Blocks k padInv cur bs).run st).toOuterMeasure {z | z.2.bad = true} ≤
      (bs.length * (2 * st.table.length + bs.length) : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  rw [spongePhase2Blocks_eq_foldlM]
  simpa using Cslib.OracleComp.foldlM_toOuterMeasure_bad_quad_le
    (fun acc b => spongeCoupledFwdStep k padInv (acc.1 + b, acc.2))
    (fun s => s.bad = true) (fun _ => 1) (fun s => s.table.length) (Fintype.card C : ℝ≥0∞)⁻¹
    (fun acc b s hs' => by
      simpa only [Nat.one_mul] using spongeFwdStep_bad_le k padInv (acc.1 + b, acc.2) s
        (Bool.eq_false_iff.mpr hs'))
    (fun acc b s _ x hx _ => (spongeFwdStep_grow k padInv (acc.1 + b, acc.2) s x hx).1)
    bs cur st (by simp [hs])

theorem spongePhase2Blocks_grow {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (cur : R × C) (bs : List R)
    (st : SpongeCoupledState M R C k) (x : (R × C) × SpongeCoupledState M R C k)
    (hx : x ∈ ((spongePhase2Blocks k padInv cur bs).run st).support) :
    x.2.table.length ≤ st.table.length + bs.length ∧
      (st.bad = true → x.2.bad = true) ∧
      (∀ e ∈ st.table, e ∈ x.2.table) ∧
      (∀ e ∈ st.cacheF, e ∈ x.2.cacheF) ∧ x.2.hQueries = st.hQueries := by
  induction bs generalizing cur st with
  | nil =>
    simp only [spongePhase2Blocks, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hx
    subst hx
    exact ⟨by simp, id, fun _ h => h, fun _ h => h, rfl⟩
  | cons b bs ih =>
    simp only [spongePhase2Blocks, StateT.run_bind, PMF.monad_bind_eq_bind,
      PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hrest⟩ := hx
    obtain ⟨hl1, hb1, ht1, _, hc1, hq1⟩ := spongeFwdStep_grow k padInv (cur.1 + b, cur.2) st y hy
    obtain ⟨hl2, hb2, ht2, hc2, hq2⟩ := ih y.1 y.2 hrest
    refine ⟨?_, fun h => hb2 (hb1 h), fun e he => ht2 e (ht1 e he),
      fun e he => hc2 e (hc1 e he), hq2.trans hq1⟩
    simp only [List.length_cons]
    omega

private theorem spongePhase2All_eq_foldlM {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M) (ms : List M)
    (st : SpongeCoupledState M R C k) :
    (spongePhase2All pad k padInv ms).run st =
      (ms.foldlM (fun _ m =>
        (fun _ : R × C => ()) <$>
          spongePhase2Blocks k padInv ((0 : R), (0 : C)) (pad m ++ List.replicate k 0))
        ()).run st := by
  induction ms generalizing st with
  | nil => rfl
  | cons m ms ih =>
    simp only [spongePhase2All, List.foldlM_cons, StateT.run_bind, StateT.run_map,
      PMF.monad_map_eq_map, PMF.monad_bind_eq_bind, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun p => ?_)
    exact ih p.2

private theorem spongePhase2All_bad_le {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    (ms : List M) (st : SpongeCoupledState M R C k) (hs : st.bad = false) :
    ((spongePhase2All pad k padInv ms).run st).toOuterMeasure {z | z.2.bad = true} ≤
      ((ms.map fun m => (pad m).length + k).sum *
        (2 * st.table.length + (ms.map fun m => (pad m).length + k).sum) : ℕ) *
        (Fintype.card C : ℝ≥0∞)⁻¹ := by
  rw [spongePhase2All_eq_foldlM]
  exact Cslib.OracleComp.foldlM_toOuterMeasure_bad_quad_le
    (step := fun (_ : Unit) m =>
      (fun _ : R × C => ()) <$>
        spongePhase2Blocks k padInv ((0 : R), (0 : C)) (pad m ++ List.replicate k 0))
    (bad := fun s => s.bad = true) (fun m => (pad m).length + k) (fun s => s.table.length)
    (Fintype.card C : ℝ≥0∞)⁻¹
    (fun _ m s hs' => by
      change (((fun _ : R × C => ()) <$>
        spongePhase2Blocks k padInv ((0 : R), (0 : C)) (pad m ++ List.replicate k 0)).run
          s).toOuterMeasure {z | z.2.bad = true} ≤ _
      rw [StateT.run_map, PMF.monad_map_eq_map, PMF.toOuterMeasure_map_apply]
      have hpre : (fun p : (R × C) × SpongeCoupledState M R C k => ((), p.2)) ⁻¹'
          {z | z.2.bad = true} = {z | z.2.bad = true} := rfl
      rw [hpre]
      have hb := spongePhase2Blocks_bad_le k padInv ((0 : R), (0 : C))
        (pad m ++ List.replicate k 0) s (Bool.eq_false_iff.mpr hs')
      rw [List.length_append, List.length_replicate] at hb
      exact hb)
    (fun _ m s _ x hx _ => by
      change x ∈ (((fun _ : R × C => ()) <$>
        spongePhase2Blocks k padInv ((0 : R), (0 : C)) (pad m ++ List.replicate k 0)).run
          s).support at hx
      rw [StateT.run_map, PMF.monad_map_eq_map] at hx
      supp_cases hx with ⟨y, hy, rfl⟩
      simpa only [List.length_append, List.length_replicate] using
        (spongePhase2Blocks_grow k padInv ((0 : R), (0 : C)) _ s y hy).1)
    ms () st (by simp [hs])

theorem spongePhase2All_mono {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    (ms : List M) (st : SpongeCoupledState M R C k) (x : Unit × SpongeCoupledState M R C k)
    (hx : x ∈ ((spongePhase2All pad k padInv ms).run st).support) :
    (st.bad = true → x.2.bad = true) ∧
      (∀ e ∈ st.table, e ∈ x.2.table) ∧
      (∀ e ∈ st.cacheF, e ∈ x.2.cacheF) ∧ x.2.hQueries = st.hQueries := by
  induction ms generalizing st with
  | nil =>
    simp only [spongePhase2All, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hx
    subst hx
    exact ⟨id, fun _ h => h, fun _ h => h, rfl⟩
  | cons m ms ih =>
    simp only [spongePhase2All, StateT.run_bind, PMF.monad_bind_eq_bind,
      PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy1, hy2⟩ := hx
    obtain ⟨_, hb1, ht1, hc1, hq1⟩ := spongePhase2Blocks_grow k padInv (0, 0) _ st y hy1
    obtain ⟨hb2, ht2, hc2, hq2⟩ := ih y.2 hy2
    exact ⟨fun h => hb2 (hb1 h), fun e he => ht2 e (ht1 e he),
      fun e he => hc2 e (hc1 e he), hq2.trans hq1⟩

private theorem spongePhase1_P_bad_and_grow {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (p : PermQuery (R × C))
    (st : SpongeCoupledState M R C k) (hs : st.bad = false) :
    (spongePhase1Handler k padInv (.inr (.inr p)) st).toOuterMeasure {z | z.2.bad = true} ≤
        (2 * st.table.length + 1 : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹ ∧
      ∀ z ∈ (spongePhase1Handler k padInv (.inr (.inr p)) st).support,
        z.2.table.length ≤ st.table.length + 1 ∧ z.2.hQueries = st.hQueries := by
  cases p with
  | forward x =>
    exact ⟨spongeFwdStep_bad_le k padInv x st hs, fun z hz =>
      ⟨(spongeFwdStep_grow k padInv x st z hz).1,
        (spongeFwdStep_grow k padInv x st z hz).2.2.2.2.2⟩⟩
  | inverse y =>
    refine ⟨?_, ?_⟩
    · unfold spongePhase1Handler
      cases hi : invLookup st.table y with
      | some x =>
        simp only [hi]
        simp [hs, PMF.toOuterMeasure_pure_apply]
      | none =>
        simp only [hi]
        exact spongeUniformRC_bad_bind_le st.table (fun x => spongeStepInv st x y)
          fun x => by simp [spongeStepInv, hs]
    · intro z hz
      unfold spongePhase1Handler at hz
      cases hi : invLookup st.table y <;> simp only [hi] at hz
      · supp_cases hz
        simp [spongeStepInv]
      · supp_cases hz
        simp

private theorem spongeCoupled_bad_le_aux {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    {D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)} {Q : ℕ}
    (hQ : D.CostBounded (spongeRPCost pad k) Q)
    (st : SpongeCoupledState M R C k) (hs : st.bad = false) :
    (spongeCoupledFrom pad k padInv D st).toOuterMeasure {z | z.2.bad = true} ≤
      ((Q + (st.hQueries.map fun m => (pad m).length + k).sum) *
        (2 * st.table.length + Q + (st.hQueries.map fun m => (pad m).length + k).sum) : ℕ) *
        (Fintype.card C : ℝ≥0∞)⁻¹ := by
  induction hQ generalizing st with
  | pure a Q =>
    simp only [spongeCoupledFrom, run_interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_bind,
      PMF.toOuterMeasure_map_apply]
    exact (spongePhase2All_bad_le pad k padInv st.hQueries st hs).trans
      (by
        gcongr <;> omega)
  | liftBind q cont a _ ih =>
    let D1 : ProbOracleComp
        (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) Bool := query q >>= cont
    have hstep : spongeCoupledFrom pad k padInv D1 st =
        (spongePhase1Handler k padInv q st).bind fun y =>
          spongeCoupledFrom pad k padInv (cont y.1) y.2 := by
      simp only [D1, spongeCoupledFrom, run_interpret_bind, run_interpret_query,
        PMF.monad_bind_eq_bind, PMF.bind_bind]
    change (spongeCoupledFrom pad k padInv D1 st).toOuterMeasure {z | z.2.bad = true} ≤ _
    rw [hstep]
    set L : ℕ := (st.hQueries.map fun m => (pad m).length + k).sum
    rcases q with n | (m | p)
    · simp only [Sum.elim_inl, spongePhase1Handler, StateT.lift, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, Nat.add_zero]
      refine (Probability.PMF.toOuterMeasure_bind_le_add (ProbComp.unifOracle n) _ ∅ _ _
        fun i _ _ => ih i st hs).trans_eq (by simp [L])
    · simp only [Sum.elim_inr, spongeRPCost]
      have hbad0 : (spongePhase1Handler k padInv (.inr (.inl m)) st).toOuterMeasure
          {z | z.2.bad = true} = 0 := by
        unfold spongePhase1Handler
        rw [PMF.toOuterMeasure_map_apply]
        have hpre : (fun d : Fin (k + 1) → R => (d, spongeStepH st m d)) ⁻¹'
            {z : (Fin (k + 1) → R) × SpongeCoupledState M R C k | z.2.bad = true} = ∅ := by
          ext d
          simp [spongeStepH, hs]
        rw [hpre]
        simp
      refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ {z | z.2.bad = true} _ _
        fun y hmem hy => ?_).trans_eq (by rw [hbad0, zero_add])
      simp only [spongePhase1Handler, PMF.mem_support_map_iff] at hmem
      obtain ⟨d, _, rfl⟩ := hmem
      refine (ih d _ (Bool.eq_false_iff.mpr hy)).trans (le_of_eq ?_)
      simp only [spongeStepH, List.map_cons, List.sum_cons]
      congr 1
      exact_mod_cast (show (a + ((pad m).length + k + L)) *
        (2 * st.table.length + a + ((pad m).length + k + L)) =
        (a + ((pad m).length + k) + L) *
          (2 * st.table.length + (a + ((pad m).length + k)) + L) by ring)
    · simp only [Sum.elim_inr, spongeRPCost]
      obtain ⟨hbad, hgrow⟩ := spongePhase1_P_bad_and_grow k padInv p st hs
      set M' : ℕ := (a + L) * (2 * (st.table.length + 1) + a + L)
      have halg : (2 * st.table.length + 1) + M' =
          (a + 1 + L) * (2 * st.table.length + (a + 1) + L) := by
        dsimp [M']
        ring
      refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ {z | z.2.bad = true} _
        ((M' : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹) fun y hmem hy => ?_).trans
          ((add_le_add hbad le_rfl).trans (by rw [← add_mul, ← Nat.cast_add, halg]))
      obtain ⟨ht, hq⟩ := hgrow y hmem
      refine (ih y.1 y.2 (Bool.eq_false_iff.mpr hy)).trans ?_
      rw [hq]
      simp only [M']
      gcongr

/-- Exact quadratic bad-event bound `Q² / |C|` for the two-phase sponge coupling. -/
theorem spongeCoupledRun_bad_le {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    {D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)} {Q : ℕ}
    (hQ : D.CostBounded (spongeRPCost pad k) Q) :
    (spongeCoupledRun pad k padInv D).toOuterMeasure {z | z.2.bad = true} ≤
      ((Q ^ 2 : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  have h := spongeCoupled_bad_le_aux pad k padInv hQ spongeCoupledInit rfl
  simpa [spongeCoupledRun, spongeCoupledInit, sq] using h

end Cslib.Crypto
