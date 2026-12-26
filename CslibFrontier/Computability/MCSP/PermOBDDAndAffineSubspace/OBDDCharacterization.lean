/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.Basic
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.FinsetCard

/-!
# Myhill–Nerode and Subset-DP Characterizations of Unknown-Order OBDD Width and Node Count

Establishes the exact combinatorial characterizations backing the Word-RAM subset-DP algorithms for
`PermOBDDWidthMCSP` and `PermOBDDReducedNodeMCSP` (after Friedman–Supowit 1990 and
Sieling–Wegener 1993):

1. Fixed-order Myhill–Nerode theorem (`exists_readOnceProgram_iff_forall_card_subfunctions_le`):
   a Boolean function `f` has a width-`w` read-once branching program in variable order `π` iff
   every prefix `prefixSet π k` induces at most `w` distinct subfunctions on the remaining bits.
2. Exact subset-DP recurrence `widthDP` and equivalence
   `mem_permOBDDWidthMCSP_iff_widthDP_le`.
3. Exact subset-DP recurrence `nodeDP` via `levelNodes`, permutation identity
   `reducedOBDDNodes_comp_perm`, equivalence `mem_permOBDDReducedNodeMCSP_iff_nodeDP_le`, and
   upper bounds `card_subfunctions_compl_le`, `widthDP_le_two_pow`, and `nodeDP_le_two_pow_sub_one`.

## Main definitions

* `Cslib.MCSP.prefixSet`: the first `k` variables queried by a permutation `π`.
* `Cslib.MCSP.widthDP`: subset-DP recurrence for minimum layered OBDD width.
* `Cslib.MCSP.levelNodes`: non-redundant Bryant decision nodes at variable `v` after fixing `S'`.
* `Cslib.MCSP.nodeDP`: subset-DP recurrence for minimum Bryant reduced OBDD decision-node count.

## Main results

* `Cslib.MCSP.exists_readOnceProgram_iff_forall_card_subfunctions_le`
* `Cslib.MCSP.mem_permOBDDWidthMCSP_iff_widthDP_le`
* `Cslib.MCSP.mem_permOBDDReducedNodeMCSP_iff_nodeDP_le`

## Implementation notes

This module is purely combinatorial and imports no Word-RAM machinery. Prefix orderings of an
arbitrary subset `S : Finset (Fin n)` are parameterized by equivalences `σ : Fin S.card ≃ S`,
with private snoc/init helpers (`equiv_snoc_erase`, `equiv_init_erase`) driving induction on
`S.card` for both `widthDP_le_iff` and `nodeDP_le_iff`.
-/

public section

namespace Cslib.MCSP

open Cslib.Circuits.Boolean Cslib.BranchingPrograms Cslib.BitString

section PrefixSets

variable {n : ℕ} (π : Equiv.Perm (Fin n))

/-- The first `k` coordinates read by variable ordering `π : Equiv.Perm (Fin n)`. -/
@[expose] def prefixSet (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin n => j.val < k).image π

theorem mem_prefixSet_iff (k : ℕ) (v : Fin n) :
    v ∈ prefixSet π k ↔ (π.symm v).val < k := by
  simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj, h⟩ => by rwa [← h, Equiv.symm_apply_apply],
    fun h => ⟨π.symm v, h, Equiv.apply_symm_apply π v⟩⟩

theorem prefixSet_zero : prefixSet π 0 = ∅ :=
  Finset.ext fun v => by simp [mem_prefixSet_iff]

theorem prefixSet_n : prefixSet π n = Finset.univ :=
  Finset.ext fun v => by simp [mem_prefixSet_iff]

theorem prefixSet_succ {k : ℕ} (hk : k < n) :
    prefixSet π (k + 1) = insert (π ⟨k, hk⟩) (prefixSet π k) :=
  Finset.ext fun v => by
    simp only [mem_prefixSet_iff, Finset.mem_insert]
    exact ⟨fun hv => if h : (π.symm v).val = k
        then Or.inl (((Equiv.eq_symm_apply π).mp (Fin.ext h).symm).symm)
        else Or.inr (by omega),
      fun h => h.elim (fun he => he ▸ by simp) (by omega)⟩

theorem notMem_prefixSet {k : ℕ} (hk : k < n) :
    π ⟨k, hk⟩ ∉ prefixSet π k := by
  simp [mem_prefixSet_iff]

end PrefixSets

/-! ### Fixed-order Myhill–Nerode characterization -/

section ReadOncePrefix

variable {L : ℕ} {S X : Type*} (P : ReadOnceProgram L S X)

private def roPrefixState : ℕ → (Fin L → X) → S
  | 0, _ => P.start
  | m + 1, x =>
    if hm : m < L then P.step ⟨m, hm⟩ (roPrefixState m x) (x ⟨m, hm⟩) else roPrefixState m x

private theorem roPrefixState_succ (m : ℕ) (x : Fin L → X) :
    roPrefixState P (m + 1) x =
      if hm : m < L then P.step ⟨m, hm⟩ (roPrefixState P m x) (x ⟨m, hm⟩)
      else roPrefixState P m x :=
  rfl

private theorem roPrefixState_agrees_of_lt (m : ℕ) {x y : Fin L → X}
    (h : ∀ i : Fin L, i.val < m → x i = y i) :
    roPrefixState P m x = roPrefixState P m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [roPrefixState_succ]
    split_ifs with hm
    · rw [ih fun i hi => h i (Nat.lt_succ_of_lt hi), h ⟨m, hm⟩ (Nat.lt_succ_self m)]
    · exact ih fun i hi => h i (Nat.lt_succ_of_lt hi)

private theorem roPrefixState_length (x : Fin L → X) :
    roPrefixState P L x = P.finalState x := by
  suffices h : ∀ m (hm : m ≤ L),
      roPrefixState P m x = Fin.foldl m (fun s i => P.step ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ s
        (x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)) P.start from h L le_rfl
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [roPrefixState_succ, dite_eq_left (Nat.lt_of_succ_le hm), Fin.foldl_succ_last,
      ih (Nat.le_of_succ_le hm)]
    rfl

end ReadOncePrefix

private theorem eval_eq_of_prefixState_eq {n : ℕ} {S : Type*} (P : ReadOnceProgram n S Bool)
    (k : ℕ) {x y : BitString n}
    (hpref : roPrefixState P k x = roPrefixState P k y)
    (hsuf : ∀ j : Fin n, k ≤ j.val → x j = y j) :
    P.eval x = P.eval y := by
  have hst : ∀ m, k ≤ m → roPrefixState P m x = roPrefixState P m y := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => exact hpref
    | succ m hkm ih =>
      rw [roPrefixState_succ, roPrefixState_succ, ih]
      split_ifs with hmn
      · rw [hsuf ⟨m, hmn⟩ hkm]
      · rfl
  by_cases hkn : k ≤ n
  · rw [ReadOnceProgram.eval, ReadOnceProgram.eval, ← roPrefixState_length, ← roPrefixState_length,
      hst n hkn]
  · have hge (z : BitString n) (m : ℕ) (hm : n ≤ m) : roPrefixState P m z = P.finalState z := by
      induction m, hm using Nat.le_induction with
      | base => exact roPrefixState_length P z
      | succ m hnm ih => rw [roPrefixState_succ, dite_eq_right (by omega), ih]
    rw [ReadOnceProgram.eval, ReadOnceProgram.eval, ← hge x k (by omega), ← hge y k (by omega),
      hpref]

private theorem card_subfunctions_le_of_readOnceProgram {n w : ℕ}
    (f : BooleanFunction n) (π : Equiv.Perm (Fin n))
    (P : ReadOnceProgram n (Fin w) Bool) (hP : ∀ a : BitString n, P.eval (a ∘ π) = f a)
    (k : Fin (n + 1)) :
    (subfunctions f (prefixSet π k.val)ᶜ).card ≤ w := by
  classical
  let Y := (prefixSet π k.val)ᶜ
  let pick (g : BooleanFunction n) : BitString n :=
    if h : g ∈ subfunctions f Y then Classical.choose (mem_subfunctions.mp h) else fun _ => false
  have hpick (g : BooleanFunction n) (hg : g ∈ subfunctions f Y) :
      (fun x => f (Y.piecewise x (pick g))) = g := by
    simpa only [pick, hg, ↓reduceDIte] using Classical.choose_spec (mem_subfunctions.mp hg)
  have hpref_pw (x z : BitString n) :
      roPrefixState P k.val ((Y.piecewise x z) ∘ π) = roPrefixState P k.val (z ∘ π) :=
    roPrefixState_agrees_of_lt P k.val fun j hj => by
      simp [Function.comp_apply, Finset.piecewise, Y, mem_prefixSet_iff, hj]
  calc (subfunctions f Y).card
      ≤ (Finset.univ : Finset (Fin w)).card :=
        Finset.card_le_card_of_injOn (fun g => roPrefixState P k.val (pick g ∘ π))
          (fun _ _ => Finset.mem_univ _) fun g₁ hg₁ g₂ hg₂ hst => by
            rw [← hpick g₁ hg₁, ← hpick g₂ hg₂]
            refine funext fun x => ?_
            rw [← hP, ← hP]
            refine eval_eq_of_prefixState_eq P k.val ?_ fun j hj => by
              simp [Function.comp_apply, Finset.piecewise, Y, mem_prefixSet_iff, Nat.not_lt.mpr hj]
            rw [hpref_pw, hpref_pw]
            exact hst
    _ = w := by simp

private theorem piecewise_update_prefixSet_succ {n : ℕ} (π : Equiv.Perm (Fin n))
    {k : ℕ} (hk : k < n) (x z : BitString n) (b : Bool) :
    (prefixSet π k)ᶜ.piecewise (Function.update x (π ⟨k, hk⟩) b) z =
      (prefixSet π (k + 1))ᶜ.piecewise x (Function.update z (π ⟨k, hk⟩) b) :=
  funext fun v => by
    by_cases hv : v = π ⟨k, hk⟩
    · subst hv
      have hmem : π ⟨k, hk⟩ ∈ prefixSet π (k + 1) := by
        rw [prefixSet_succ π hk]
        exact Finset.mem_insert_self _ _
      simp [Finset.piecewise, hmem, notMem_prefixSet π hk]
    · have hiff : v ∈ (prefixSet π (k + 1))ᶜ ↔ v ∈ (prefixSet π k)ᶜ := by
        simp [prefixSet_succ π hk, hv]
      simp only [Finset.piecewise, hiff, Function.update_of_ne hv]

private theorem exists_readOnceProgram_of_forall_card_subfunctions_le {n w : ℕ}
    (f : BooleanFunction n) (π : Equiv.Perm (Fin n))
    (hcard : ∀ k : Fin (n + 1), (subfunctions f (prefixSet π k.val)ᶜ).card ≤ w) :
    ∃ P : ReadOnceProgram n (Fin w) Bool, ∀ a : BitString n, P.eval (a ∘ π) = f a := by
  classical
  have h0_pos : 0 < (subfunctions f (prefixSet π 0)ᶜ).card :=
    Finset.card_pos.mpr ⟨f, mem_subfunctions.mpr ⟨fun _ => false,
      funext fun _ => congrArg f (funext fun _ => by simp [Finset.piecewise, prefixSet_zero])⟩⟩
  let w0 : Fin w := ⟨0, lt_of_lt_of_le h0_pos (hcard ⟨0, Nat.succ_pos n⟩)⟩
  let emb (k : Fin (n + 1)) := Classical.choice <|
    Function.Embedding.nonempty_of_card_le (α := {g // g ∈ subfunctions f (prefixSet π k.val)ᶜ})
      (β := Fin w) (by simpa only [Fintype.card_coe, Fintype.card_fin] using hcard k)
  let subAt (k : Fin (n + 1)) (a : BitString n) :
      {g // g ∈ subfunctions f (prefixSet π k.val)ᶜ} :=
    ⟨fun x => f ((prefixSet π k.val)ᶜ.piecewise x a), mem_subfunctions.mpr ⟨a, rfl⟩⟩
  have hstep_mem (i : Fin n) (g : {g // g ∈ subfunctions f (prefixSet π i.val)ᶜ}) (b : Bool) :
      (fun x => g.val (Function.update x (π i) b)) ∈
        subfunctions f (prefixSet π (i.val + 1))ᶜ := by
    obtain ⟨z, hz⟩ := mem_subfunctions.mp g.property
    exact mem_subfunctions.mpr ⟨Function.update z (π i) b, funext fun x =>
      (congrArg f (piecewise_update_prefixSet_succ π i.isLt x z b)).symm.trans (congrFun hz _)⟩
  let P : ReadOnceProgram n (Fin w) Bool :=
    { start := emb ⟨0, Nat.succ_pos n⟩ (subAt ⟨0, Nat.succ_pos n⟩ (fun _ => false))
      step := fun i s b =>
        Function.extend (emb i.castSucc)
          (fun g => emb i.succ ⟨fun x => g.val (Function.update x (π i) b), hstep_mem i g b⟩)
          (fun _ => w0) s
      accept := Function.extend (emb (Fin.last n)) (fun g => g.val (fun _ => false))
        (fun _ => false) }
  refine ⟨P, fun a => ?_⟩
  have hpref : ∀ (k : ℕ) (hk : k ≤ n),
      roPrefixState P k (a ∘ π) =
        emb ⟨k, Nat.lt_succ_of_le hk⟩ (subAt ⟨k, Nat.lt_succ_of_le hk⟩ a) := fun k hk => by
    induction k with
    | zero =>
      exact congrArg (emb ⟨0, Nat.succ_pos n⟩) (Subtype.ext (funext fun x =>
        congrArg f (funext fun j => by simp [Finset.piecewise, prefixSet_zero])))
    | succ m ih =>
      have hm : m < n := by omega
      rw [roPrefixState_succ, dite_eq_left hm, ih (by omega)]
      dsimp only [P, Function.comp_apply]
      refine (Function.Injective.extend_apply (emb (⟨m, hm⟩ : Fin n).castSucc).injective
        _ _ _).trans ?_
      refine congrArg (emb ⟨m + 1, Nat.lt_succ_of_le hk⟩) (Subtype.ext (funext fun x => ?_))
      simp only [subAt]
      rw [piecewise_update_prefixSet_succ π hm, Function.update_eq_self]
  rw [ReadOnceProgram.eval, ← roPrefixState_length, hpref n le_rfl]
  dsimp only [P]
  refine (Function.Injective.extend_apply (emb (Fin.last n)).injective _ _ _).trans ?_
  dsimp only [subAt]
  exact congrArg f (funext fun j => by simp [Finset.piecewise, prefixSet_n])

/-- **Myhill–Nerode characterization of fixed-order `ReadOnceProgram` width**: a Boolean function
`f` on `n` bits is computed by a width-`w` read-once program in variable order `π` if and only if
every prefix `prefixSet π k` induces at most `w` distinct subfunctions on the remaining variables.
-/
theorem exists_readOnceProgram_iff_forall_card_subfunctions_le {n w : ℕ}
    (f : BooleanFunction n) (π : Equiv.Perm (Fin n)) :
    (∃ P : ReadOnceProgram n (Fin w) Bool, ∀ a : BitString n, P.eval (a ∘ π) = f a) ↔
      ∀ k : Fin (n + 1), (subfunctions f (prefixSet π k.val)ᶜ).card ≤ w :=
  ⟨fun ⟨P, hP⟩ => card_subfunctions_le_of_readOnceProgram f π P hP,
    exists_readOnceProgram_of_forall_card_subfunctions_le f π⟩

/-! ### Subset-DP recurrence for unknown-order OBDD width -/

/-- Exact subset-DP recurrence for minimum layered OBDD width across all orderings of `S`. -/
@[expose] def widthDP {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) : ℕ :=
  if h : S.Nonempty then
    max (subfunctions f Sᶜ).card
      (S.attach.inf' (Finset.attach_nonempty_iff.mpr h) fun i =>
        have : (S.erase i.val).card < S.card := Finset.card_erase_lt_of_mem i.property
        widthDP f (S.erase i.val))
  else
    (subfunctions f Sᶜ).card
termination_by S.card

theorem widthDP_empty {n : ℕ} (f : BooleanFunction n) :
    widthDP f ∅ = (subfunctions f Finset.univ).card := by
  rw [widthDP]
  simp

theorem widthDP_eq_of_nonempty {n : ℕ} (f : BooleanFunction n) {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    widthDP f S = max (subfunctions f Sᶜ).card (S.inf' hS fun i => widthDP f (S.erase i)) := by
  rw [widthDP, dite_eq_left hS]
  congr 1
  exact le_antisymm
    (Finset.le_inf' hS _ fun i hi =>
      Finset.inf'_le (f := fun j : {x // x ∈ S} => widthDP f (S.erase j.val))
        (Finset.mem_attach S ⟨i, hi⟩))
    (Finset.le_inf' (Finset.attach_nonempty_iff.mpr hS) _ fun j _ =>
      Finset.inf'_le (f := fun i => widthDP f (S.erase i)) j.property)

/-- Equivalence between `Fin n` and the subtype of `Finset.univ : Finset (Fin n)`. -/
private def equivFinsetUniv (n : ℕ) : Fin n ≃ (Finset.univ : Finset (Fin n)) where
  toFun x := ⟨x, Finset.mem_univ x⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl

private theorem equiv_snoc_erase {n m : ℕ} {S : Finset (Fin n)} (hm : S.card = m + 1)
    {v : Fin n} (hvS : v ∈ S) (σ' : Fin m ≃ S.erase v) :
    ∃ σ : Fin (m + 1) ≃ S,
      (σ (Fin.last m)).val = v ∧
      (∀ k : Fin m, (σ k.castSucc).val = (σ' k).val) ∧
      (∀ k ≤ m,
        ((Finset.univ.filter fun j : Fin (m + 1) => j.val < k).image fun j => (σ j).val) =
          (Finset.univ.filter fun j : Fin m => j.val < k).image fun j => (σ' j).val) ∧
      ((Finset.univ.filter fun j : Fin (m + 1) => j.val < m).image fun j => (σ j).val) =
        S.erase v ∧
      ((Finset.univ.filter fun j : Fin (m + 1) => j.val < m + 1).image fun j => (σ j).val) = S := by
  classical
  let toFun : Fin (m + 1) → S := fun j =>
    if h : j.val < m then ⟨(σ' ⟨j.val, h⟩).val, Finset.mem_of_mem_erase (σ' ⟨j.val, h⟩).property⟩
    else ⟨v, hvS⟩
  have hinj : Function.Injective toFun := fun j₁ j₂ h => by
    dsimp only [toFun] at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (Fin.mk.inj (σ'.injective (Subtype.ext (Subtype.mk.inj h))))
    · exact absurd (congrArg Subtype.val h) (Finset.mem_erase.mp (σ' ⟨j₁.val, h1⟩).property).1
    · exact absurd (congrArg Subtype.val h).symm (Finset.mem_erase.mp (σ' ⟨j₂.val, h2⟩).property).1
    · exact Fin.ext (by omega)
  let σ : Fin (m + 1) ≃ S := Equiv.ofBijective toFun
    ((Fintype.bijective_iff_injective_and_card toFun).mpr
      ⟨hinj, by rw [Fintype.card_fin, Fintype.card_coe, hm]⟩)
  refine ⟨σ, by simp [σ, toFun], fun k => by simp [σ, toFun, k.isLt],
    fun k hk => Finset.ext fun u => ?_, Finset.ext fun u => ?_, Finset.ext fun u => ?_⟩
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, h⟩ => ⟨⟨j.val, by omega⟩, hj,
        by simpa [σ, toFun, show j.val < m by omega] using h⟩,
      fun ⟨j, hj, h⟩ => ⟨⟨j.val, by omega⟩, hj,
        by simpa [σ, toFun, show j.val < m by omega] using h⟩⟩
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, h⟩ => h ▸ by
        simpa only [σ, Equiv.ofBijective_apply, toFun, hj, ↓reduceDIte] using
          (σ' ⟨j.val, hj⟩).property,
      fun hu => ⟨⟨(σ'.symm ⟨u, hu⟩).val, by omega⟩, (σ'.symm ⟨u, hu⟩).isLt,
        by simp [σ, toFun, (σ'.symm ⟨u, hu⟩).isLt]⟩⟩
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, _, h⟩ => h ▸ (σ j).property,
      fun hu => ⟨σ.symm ⟨u, hu⟩, (σ.symm _).isLt, by simp⟩⟩

private theorem equiv_init_erase {n m : ℕ} {S : Finset (Fin n)} (hm : S.card = m + 1)
    (σ : Fin (m + 1) ≃ S) :
    ∃ (_ : (σ (Fin.last m)).val ∈ S) (σ' : Fin m ≃ S.erase (σ (Fin.last m)).val),
      (∀ k : Fin m, (σ' k).val = (σ k.castSucc).val) ∧
      (∀ k ≤ m,
        ((Finset.univ.filter fun j : Fin m => j.val < k).image fun j => (σ' j).val) =
          (Finset.univ.filter fun j : Fin (m + 1) => j.val < k).image fun j => (σ j).val) ∧
      ((Finset.univ.filter fun j : Fin (m + 1) => j.val < m).image fun j => (σ j).val) =
        S.erase (σ (Fin.last m)).val ∧
      ((Finset.univ.filter fun j : Fin (m + 1) => j.val < m + 1).image fun j => (σ j).val) = S := by
  classical
  set v : Fin n := (σ (Fin.last m)).val
  have hvS : v ∈ S := (σ (Fin.last m)).property
  let toFun' : Fin m → S.erase v := fun j =>
    ⟨(σ j.castSucc).val, Finset.mem_erase.mpr ⟨fun heq => by
      have hval := σ.injective (Subtype.ext heq)
      fin_index, (σ j.castSucc).property⟩⟩
  have hinj' : Function.Injective toFun' := fun j₁ j₂ h => by
    have hval := σ.injective (Subtype.ext (Subtype.mk.inj h))
    fin_index
  let σ' : Fin m ≃ S.erase v := Equiv.ofBijective toFun'
    ((Fintype.bijective_iff_injective_and_card toFun').mpr
      ⟨hinj', by
        rw [Fintype.card_fin, Fintype.card_coe]
        finset_card⟩)
  refine ⟨hvS, σ', fun _ => rfl, fun k hk => Finset.ext fun u => ?_,
    Finset.ext fun u => ?_, Finset.ext fun u => ?_⟩
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, h⟩ => ⟨j.castSucc, hj, h⟩, fun ⟨j, hj, h⟩ => ⟨⟨j.val, by omega⟩, hj, h⟩⟩
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨j, hj, h⟩ => h ▸ Finset.mem_erase.mpr ⟨fun heq => by
        have hval := σ.injective (Subtype.ext heq)
        fin_index, (σ j).property⟩, fun hu => ?_⟩
    obtain ⟨hne, huS⟩ := Finset.mem_erase.mp hu
    let j := σ.symm ⟨u, huS⟩
    have hjne : j ≠ Fin.last m := fun h => hne (by
      simpa [j, v] using congrArg (fun a => (σ a).val) h)
    exact ⟨j, by fin_index, by simp [j]⟩
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, _, h⟩ => h ▸ (σ j).property,
      fun hu => ⟨σ.symm ⟨u, hu⟩, (σ.symm _).isLt, by simp⟩⟩

private def permToUnivEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃
      (Fin (Finset.univ : Finset (Fin n)).card ≃ (Finset.univ : Finset (Fin n))) :=
  Equiv.equivCongr (finCongr (by simp)).symm (equivFinsetUniv n)

private theorem prefixSet_eq_filter_image (n k : ℕ) (π : Equiv.Perm (Fin n)) :
    ((Finset.univ.filter fun j : Fin (Finset.univ : Finset (Fin n)).card =>
      j.val < k).image fun j => (permToUnivEquiv n π j).val) = prefixSet π k :=
  Finset.ext fun v => by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_prefixSet_iff]
    refine ⟨fun ⟨j, hj, h⟩ => ?_, fun hv => ⟨(finCongr (by simp)).symm (π.symm v), hv, ?_⟩⟩
    · rw [← h]
      change (π.symm (π (finCongr (by simp) j))).val < k
      rwa [Equiv.symm_apply_apply]
    · change π (finCongr (by simp) ((finCongr (by simp)).symm (π.symm v))) = v
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem widthDP_le_iff {n w : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) :
    widthDP f S ≤ w ↔
      ∃ σ : Fin S.card ≃ S,
        ∀ k : Fin (S.card + 1),
          (subfunctions f ((Finset.univ.filter fun j : Fin S.card => j.val < k.val).image
            fun j => (σ j).val)ᶜ).card ≤ w := by
  classical
  generalize hm : S.card = m
  induction m generalizing S with
  | zero =>
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp hm
    rw [widthDP_empty]
    exact ⟨fun h => ⟨Equiv.equivOfIsEmpty _ _, fun k => by simpa using h⟩,
      fun ⟨_, h⟩ => by simpa using h ⟨0, Nat.succ_pos 0⟩⟩
  | succ m ih =>
    rw [widthDP_eq_of_nonempty f (Finset.card_pos.mp (by omega)), max_le_iff, Finset.inf'_le_iff]
    constructor
    · rintro ⟨hScard, v, hvS, hprev⟩
      obtain ⟨σ', hσ'⟩ := (ih (S.erase v) (by finset_card)).mp hprev
      obtain ⟨σ, _, _, himg_le, _, himg_all⟩ := equiv_snoc_erase hm hvS σ'
      refine ⟨σ, fun k => ?_⟩
      by_cases hk : k.val ≤ m
      · simpa only [himg_le k.val hk] using hσ' ⟨k.val, by omega⟩
      · simpa only [show k.val = m + 1 by omega, himg_all] using hScard
    · rintro ⟨σ, hσ⟩
      obtain ⟨hvS, σ', _, himg_le, _, himg_all⟩ := equiv_init_erase hm σ
      refine ⟨by simpa only [himg_all] using hσ ⟨m + 1, Nat.lt_succ_self _⟩, _, hvS,
        (ih _ (by finset_card)).mpr ⟨σ', fun k => by
          simpa only [himg_le k.val (by omega)] using hσ ⟨k.val, by omega⟩⟩⟩

theorem mem_permOBDDWidthMCSP_iff_widthDP_le (x : MCSP.Instance) :
    x ∈ PermOBDDWidthMCSP ↔ widthDP x.function Finset.univ ≤ x.threshold := by
  rw [PermOBDDWidthMCSP, Set.mem_ofPred_eq, widthDP_le_iff]
  constructor
  · rintro ⟨π, P, hP⟩
    exact ⟨permToUnivEquiv x.arity π, fun k => by
      rw [prefixSet_eq_filter_image x.arity k.val π]
      exact (exists_readOnceProgram_iff_forall_card_subfunctions_le x.function π).mp ⟨P, hP⟩
        ⟨k.val, by simpa using k.isLt⟩⟩
  · rintro ⟨σ, hσ⟩
    let π := (permToUnivEquiv x.arity).symm σ
    exact ⟨π, (exists_readOnceProgram_iff_forall_card_subfunctions_le x.function π).mpr fun k => by
      rw [← prefixSet_eq_filter_image x.arity k.val π, Equiv.apply_symm_apply]
      exact hσ ⟨k.val, by simp [k.isLt]⟩⟩

/-! ### Subset-DP recurrence for Bryant reduced OBDD decision nodes -/

/-- Number of non-redundant Bryant OBDD decision nodes at variable `v` given fixed prefix `S'`. -/
@[expose] def levelNodes {n : ℕ} (f : BooleanFunction n) (S' : Finset (Fin n)) (v : Fin n) : ℕ :=
  ((subfunctions f S'ᶜ).filter fun h =>
    ∃ x : BitString n, h (Function.update x v false) ≠ h (Function.update x v true)).card

/-- Exact subset-DP recurrence for minimum reduced OBDD decision-node count across all orderings
of `S`. -/
@[expose] def nodeDP {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) : ℕ :=
  if h : S.Nonempty then
    S.attach.inf' (Finset.attach_nonempty_iff.mpr h) fun v =>
      have : (S.erase v.val).card < S.card := Finset.card_erase_lt_of_mem v.property
      nodeDP f (S.erase v.val) + levelNodes f (S.erase v.val) v.val
  else 0
termination_by S.card

theorem nodeDP_empty {n : ℕ} (f : BooleanFunction n) : nodeDP f ∅ = 0 := by
  simp [nodeDP]

theorem nodeDP_eq_of_nonempty {n : ℕ} (f : BooleanFunction n) {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    nodeDP f S = S.inf' hS fun v => nodeDP f (S.erase v) + levelNodes f (S.erase v) v := by
  rw [nodeDP, dite_eq_left hS]
  exact le_antisymm
    (Finset.le_inf' hS _ fun v hv =>
      Finset.inf'_le (f := fun u : {x // x ∈ S} =>
          nodeDP f (S.erase u.val) + levelNodes f (S.erase u.val) u.val)
        (Finset.mem_attach S ⟨v, hv⟩))
    (Finset.le_inf' (Finset.attach_nonempty_iff.mpr hS) _ fun u _ =>
      Finset.inf'_le (f := fun v => nodeDP f (S.erase v) + levelNodes f (S.erase v) v) u.property)

theorem reducedOBDDNodes_comp_perm {n : ℕ} (f : BooleanFunction n)
    (π : Equiv.Perm (Fin n)) :
    reducedOBDDNodes (fun a => f (a ∘ π.symm)) =
      ∑ i : Fin n, levelNodes f (prefixSet π i.val) (π i) := by
  unfold reducedOBDDNodes levelNodes
  refine Finset.sum_congr rfl fun i _ => ?_
  let Y₁ : Finset (Fin n) := Finset.univ.filter fun j : Fin n => i.val ≤ j.val
  let Y₂ : Finset (Fin n) := (prefixSet π i.val)ᶜ
  have hY (v : Fin n) : v ∈ Y₂ ↔ π.symm v ∈ Y₁ := by
    simp only [Y₁, Y₂, Finset.mem_compl, mem_prefixSet_iff, Finset.mem_filter, Finset.mem_univ,
      true_and, not_lt]
  have hpw (a z : BitString n) :
      Y₂.piecewise a (z ∘ π.symm) = Y₁.piecewise (a ∘ π) z ∘ π.symm :=
    funext fun v => by
      simp only [Function.comp_apply, Finset.piecewise, hY v, Equiv.apply_symm_apply]
  have hupd (x : BitString n) (b : Bool) :
      Function.update (x ∘ π.symm) (π i) b ∘ π = Function.update x i b :=
    funext fun j => by
      by_cases hj : j = i
      · simp [hj]
      · simp [hj, show π j ≠ π i from fun h => hj (π.injective h)]
  refine Finset.card_bij (fun h _ a => h (a ∘ π)) (fun h hh => ?_)
    (fun h₁ _ h₂ _ heq => funext fun a => by
      simpa [Function.comp_assoc] using congrFun heq (a ∘ π.symm))
    fun h hh => ?_
  · obtain ⟨hh_sub, x, hx⟩ := Finset.mem_filter.mp hh
    obtain ⟨z, rfl⟩ := mem_subfunctions.mp hh_sub
    exact Finset.mem_filter.mpr
      ⟨mem_subfunctions.mpr ⟨z ∘ π.symm, funext fun a => congrArg f (hpw a z)⟩,
        x ∘ π.symm, by simpa only [hupd] using hx⟩
  · obtain ⟨hh_sub, x, hx⟩ := Finset.mem_filter.mp hh
    obtain ⟨z, rfl⟩ := mem_subfunctions.mp hh_sub
    refine ⟨fun a => f (Y₂.piecewise (a ∘ π.symm) z), Finset.mem_filter.mpr ⟨?_, x ∘ π, ?_⟩,
      funext fun a => by simp [Y₂, Function.comp_assoc]⟩
    · refine mem_subfunctions.mpr ⟨z ∘ π, funext fun a => congrArg f ?_⟩
      simpa only [Function.comp_assoc, Equiv.symm_comp_self, Equiv.self_comp_symm,
        Function.comp_id] using (hpw (a ∘ π.symm) (z ∘ π)).symm
    · have hupd' (b : Bool) : Function.update (x ∘ π) i b ∘ π.symm = Function.update x (π i) b := by
        simpa only [Function.comp_assoc, Equiv.symm_comp_self, Equiv.self_comp_symm,
          Function.comp_id] using congrArg (· ∘ π.symm) (hupd (x ∘ π) b).symm
      simpa only [hupd'] using hx

theorem nodeDP_le_iff {n s : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) :
    nodeDP f S ≤ s ↔
      ∃ σ : Fin S.card ≃ S,
        ∑ k : Fin S.card,
          levelNodes f
            ((Finset.univ.filter fun j : Fin S.card => j.val < k.val).image fun j => (σ j).val)
            (σ k).val ≤ s := by
  classical
  generalize hm : S.card = m
  induction m generalizing S s with
  | zero =>
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp hm
    rw [nodeDP_empty]
    exact ⟨fun _ => ⟨Equiv.equivOfIsEmpty _ _, by simp⟩, fun _ => Nat.zero_le _⟩
  | succ m ih =>
    rw [nodeDP_eq_of_nonempty f (Finset.card_pos.mp (by omega)), Finset.inf'_le_iff]
    have hsum_cast {σ : Fin (m + 1) ≃ S} {v : Fin n} {σ' : Fin m ≃ S.erase v}
        (hcast : ∀ k : Fin m, (σ k.castSucc).val = (σ' k).val)
        (himg_le : ∀ k ≤ m,
          ((Finset.univ.filter fun j : Fin (m + 1) => j.val < k).image fun j => (σ j).val) =
            (Finset.univ.filter fun j : Fin m => j.val < k).image fun j => (σ' j).val) :
        (∑ k : Fin m, levelNodes f
          ((Finset.univ.filter fun j : Fin (m + 1) => j.val < k.castSucc.val).image
            fun j => (σ j).val) (σ k.castSucc).val) =
          ∑ k : Fin m, levelNodes f
            ((Finset.univ.filter fun j : Fin m => j.val < k.val).image fun j => (σ' j).val)
            (σ' k).val :=
      Finset.sum_congr rfl fun k _ => by rw [hcast k, Fin.val_castSucc, himg_le k.val k.isLt.le]
    constructor
    · rintro ⟨v, hvS, hle⟩
      obtain ⟨σ', hσ'⟩ := (ih (S.erase v) (s := nodeDP f (S.erase v)) (by finset_card)).mp le_rfl
      obtain ⟨σ, hlast, hcast, himg_le, himg_m, _⟩ := equiv_snoc_erase hm hvS σ'
      refine ⟨σ, ?_⟩
      rw [Fin.sum_univ_castSucc, hsum_cast hcast himg_le, hlast, Fin.val_last, himg_m]
      omega
    · rintro ⟨σ, hσ⟩
      obtain ⟨hvS, σ', hcast, himg_le, himg_m, _⟩ := equiv_init_erase hm σ
      rw [Fin.sum_univ_castSucc, Fin.val_last, himg_m,
        hsum_cast (fun k => (hcast k).symm) (fun k hk => (himg_le k hk).symm)] at hσ
      have hdp := (ih (S.erase (σ (Fin.last m)).val) (by finset_card)).mpr ⟨σ', le_rfl⟩
      exact ⟨_, hvS, by omega⟩

theorem mem_permOBDDReducedNodeMCSP_iff_nodeDP_le (x : MCSP.Instance) :
    x ∈ PermOBDDReducedNodeMCSP ↔ nodeDP x.function Finset.univ ≤ x.threshold := by
  rw [PermOBDDReducedNodeMCSP, Set.mem_ofPred_eq, nodeDP_le_iff]
  let eCard : Fin (Finset.univ : Finset (Fin x.arity)).card ≃ Fin x.arity := finCongr (by simp)
  have hsum_eq (π : Equiv.Perm (Fin x.arity)) :
      ∑ k : Fin (Finset.univ : Finset (Fin x.arity)).card,
        levelNodes x.function
          ((Finset.univ.filter fun j : Fin (Finset.univ : Finset (Fin x.arity)).card =>
            j.val < k.val).image fun j => (permToUnivEquiv x.arity π j).val)
          (permToUnivEquiv x.arity π k).val =
        ∑ i : Fin x.arity, levelNodes x.function (prefixSet π i.val) (π i) :=
    Equiv.sum_comp eCard (fun i => levelNodes x.function (prefixSet π i.val) (π i)) ▸
      Finset.sum_congr rfl fun k _ => by
        rw [prefixSet_eq_filter_image x.arity k.val π]
        rfl
  exact ⟨fun ⟨π, hπ⟩ =>
      ⟨permToUnivEquiv x.arity π, by rwa [hsum_eq π, ← reducedOBDDNodes_comp_perm]⟩,
    fun ⟨σ, hσ⟩ => ⟨(permToUnivEquiv x.arity).symm σ, by
      rwa [reducedOBDDNodes_comp_perm, ← hsum_eq, Equiv.apply_symm_apply]⟩⟩

/-! ### Cardinality and DP upper bounds -/

section Bounds

variable {n : ℕ} (f : BooleanFunction n)

theorem card_subfunctions_compl_le (S : Finset (Fin n)) :
    (subfunctions f Sᶜ).card ≤ 2 ^ S.card := by
  classical
  let proj : (S → Bool) → BooleanFunction n := fun z x =>
    f (Sᶜ.piecewise x (fun i => if h : i ∈ S then z ⟨i, h⟩ else false))
  have hsub : subfunctions f Sᶜ ⊆ Finset.univ.image proj := fun g hg => by
    obtain ⟨z, rfl⟩ := mem_subfunctions.mp hg
    exact Finset.mem_image.mpr ⟨fun i => z i.val, Finset.mem_univ _, funext fun x =>
      congrArg f (funext fun i => by by_cases hi : i ∈ S <;> simp [Finset.piecewise, hi])⟩
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq (by simp)

theorem widthDP_le_two_pow (T : Finset (Fin n)) :
    widthDP f T ≤ 2 ^ n := by
  generalize hk : T.card = k
  induction k generalizing T with
  | zero =>
    obtain rfl : T = ∅ := Finset.card_eq_zero.mp hk
    rw [widthDP_empty]
    have hsub : subfunctions f Finset.univ ⊆ {f} := fun g hg => by
      obtain ⟨_, rfl⟩ := mem_subfunctions.mp hg
      simp only [Finset.mem_singleton]
      exact funext fun _ => by simp
    exact ((Finset.card_le_card hsub).trans (by simp)).trans Nat.one_le_two_pow
  | succ k ih =>
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    rw [widthDP_eq_of_nonempty f hne, max_le_iff]
    obtain ⟨v, hv⟩ := hne
    exact ⟨(card_subfunctions_compl_le f T).trans (Nat.pow_le_pow_right Nat.two_pos
        ((Finset.card_le_univ T).trans_eq (Fintype.card_fin n))),
      (Finset.inf'_le (f := fun i => widthDP f (T.erase i)) hv).trans
        (ih (T.erase v) (by finset_card))⟩

theorem nodeDP_le_two_pow_sub_one (S : Finset (Fin n)) :
    nodeDP f S ≤ 2 ^ S.card - 1 := by
  generalize hm : S.card = m
  induction m generalizing S with
  | zero => simp [Finset.card_eq_zero.mp hm, nodeDP_empty]
  | succ m ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [nodeDP_eq_of_nonempty f hne]
    obtain ⟨v, hvS⟩ := hne
    refine (Finset.inf'_le
      (f := fun v => nodeDP f (S.erase v) + levelNodes f (S.erase v) v) hvS).trans ?_
    have hcard_erase : (S.erase v).card = m := by finset_card
    have hih := ih (S.erase v) hcard_erase
    have hlev : levelNodes f (S.erase v) v ≤ 2 ^ m :=
      ((Finset.card_filter_le _ _).trans (card_subfunctions_compl_le f (S.erase v))).trans_eq
        (by rw [hcard_erase])
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ]
    omega

end Bounds

end Cslib.MCSP
