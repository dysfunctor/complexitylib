/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.SymmetricAbsorption
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Helly-2 and Subdirect Structure of Absorption-Free Symmetric Algebras

This module proves Helly-number-2 and diagonal fixed-point lemmas for ternary term absorption,
together with subdirect-product decomposition theorems for finite `(2, 3)`-absorption-free
idempotent algebras with symmetric operations of every positive arity (`SymAlg`, corresponding to
polymorphism clones of constraint-satisfaction templates decided by the basic linear-programming
relaxation [Kun et al., Theorem 1.2, items 5 and 6][KunODonnellTamakiYoshidaZhou2012]).

Combining the linked subdirect absorption theorem `subdirect_linked_eq_univ`
([Barto and Kozik, Section 2.1, Theorem 2.3 and Section 2.2, Theorem 2.11][BartoKozik2012]), left
center ternary absorption `left_center_ternary_absorbing_of_no_binabs`, and quasigroup collapse
`subsingleton_of_quasigroup`, we establish that finite products of simple `IsAbsFree23` symmetric
algebras have no skew congruences, that their nonempty subdirect subalgebras
([Burris and Sankappanavar, Chapter II, Section 8][BurrisSankappanavar1981]) admit an
independent-coordinate projection basis and are determined by their binary coordinate projections,
and that the joint quotient map of any finite nonempty `IsAbsFree23` algebra onto all its
maximal-congruence quotients is surjective.

## Main results

* `Cslib.Logic.Polymorphism.helly2_ternary_absorbing`,
  `Cslib.Logic.Polymorphism.helly2_ternary_absorbing_finset`: Helly number 2 for finite families of
  subsets absorbed in `Q` by a common ternary term.
* `Cslib.Logic.Polymorphism.diag_inter_nonempty_of_abs3`: diagonal fixed-point intersection for a
  ternary-absorbing binary relation and a nonempty ternary-absorbing subalgebra.
* `Cslib.Logic.Polymorphism.subdirect_to_simple_eq_univ_or_hom`,
  `Cslib.Logic.Polymorphism.subdirect_simple_simple_eq_univ_or_equiv`: dichotomy for subdirect
  relations into simple `IsAbsFree23` algebras (either `Set.univ` or the graph of a surjective,
  respectively bijective, homomorphism).
* `Cslib.Logic.Polymorphism.cong_prod_simple_eq_proj`,
  `Cslib.Logic.Polymorphism.cong_pi_simple_eq_proj`: absence of skew congruences on binary and
  finite products of simple `IsAbsFree23` algebras.
* `Cslib.Logic.Polymorphism.subdirect_alg_pi_simple_decomp`: decomposition of subdirect relations
  `R ⊆ α × ∏ i, β i` from an `IsAbsFree23` algebra into a finite product of simple `IsAbsFree23`
  algebras.
* `Cslib.Logic.Polymorphism.exists_subdirect_pi_simple_basis`,
  `Cslib.Logic.Polymorphism.subdirect_pi_simple_mem_iff`: independent-coordinate basis and
  2-projection membership characterization for nonempty subdirect subalgebras of finite products of
  simple `IsAbsFree23` algebras.
* `Cslib.Logic.Polymorphism.chinese_remainder_surj`: Chinese-remainder surjectivity onto the
  product of all maximal-congruence quotients of a finite nonempty `IsAbsFree23` algebra.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
* [G. Kun, R. O'Donnell, S. Tamaki, Y. Yoshida, and Y. Zhou, *Linear programming, width-1 CSPs,
  and robust satisfaction*][KunODonnellTamakiYoshidaZhou2012]
-/

public section

namespace Cslib.Logic.Polymorphism

universe u v w

/-! ### Helly number 2 and fixed-point intersection for ternary absorption -/

/-- **Helly number 2 for ternary term absorption:** any nonempty finite family `F : Fin n → Set α`
of subsets absorbed in `Q` by a common ternary term `t` whose pairwise intersections are nonempty
has nonempty total intersection. -/
theorem helly2_ternary_absorbing {α : Type u} {A : SymAlg α} {t : SymTerm 3} {Q : Set α}
    {n : ℕ} (hn : 0 < n) (F : Fin n → Set α)
    (habs : ∀ i, IsAbsorbingInBy A t (F i) Q)
    (hpair : ∀ i j : Fin n, (F i ∩ F j).Nonempty) :
    (⋂ i : Fin n, F i).Nonempty := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | _ | m'
    · obtain ⟨a, ha, _⟩ := hpair 0 0
      exact ⟨a, Set.mem_iInter.2 fun i => (Fin.ext (by omega) : i = 0) ▸ ha⟩
    · obtain ⟨a, ha0, ha1⟩ := hpair 0 1
      exact ⟨a, Set.mem_iInter.2 fun i => by fin_cases i <;> assumption⟩
    · let emb : Fin 3 → Fin (m' + 3) := fun k => ⟨k.val, by omega⟩
      have hsub : ∀ k : Fin 3, ∃ a, ∀ i : Fin (m' + 3), i ≠ emb k → a ∈ F i := by
        intro k
        obtain ⟨a, ha⟩ := ih (Nat.succ_pos _) (fun j => F ((emb k).succAbove j))
          (fun j => habs _) (fun j₁ j₂ => hpair _ _)
        refine ⟨a, fun i hi => ?_⟩
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        exact Set.mem_iInter.1 ha j
      choose a ha using hsub
      have haQ : ∀ k : Fin 3, a k ∈ Q := fun k =>
        let i : Fin (m' + 3) := ⟨(k.val + 1) % 3, by omega⟩
        (habs i).2.2.1 (ha k i fun h => by
          have := congrArg Fin.val h; dsimp [i, emb] at this; omega)
      refine ⟨t.eval A a, Set.mem_iInter.2 fun i => ?_⟩
      by_cases h0 : i = emb 0
      · exact (habs i).2.2.2 a 0 haQ fun l hl => ha l i fun hi => hl (Fin.ext (by
          have := congrArg Fin.val (h0.symm.trans hi); simpa [emb] using this.symm))
      · by_cases h1 : i = emb 1
        · exact (habs i).2.2.2 a 1 haQ fun l hl => ha l i fun hi => hl (Fin.ext (by
            have := congrArg Fin.val (h1.symm.trans hi); simpa [emb] using this.symm))
        · exact (habs i).2.2.2 a 2 haQ fun l hl => ha l i fun hi => by
            fin_cases l
            · exact h0 hi
            · exact h1 hi
            · exact hl rfl

/-- `Finset`-indexed form of `helly2_ternary_absorbing`: a nonempty finite family of subsets
absorbed in `Q` by a common ternary term `t` with nonempty pairwise intersections has nonempty
intersection. -/
theorem helly2_ternary_absorbing_finset {α ι : Type*} {A : SymAlg α} {t : SymTerm 3} {Q : Set α}
    (s : Finset ι) (hs : s.Nonempty) (F : ι → Set α)
    (habs : ∀ i ∈ s, IsAbsorbingInBy A t (F i) Q)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, (F i ∩ F j).Nonempty) :
    (⋂ i ∈ s, F i).Nonempty := by
  classical
  let e : Fin s.card ≃ {i // i ∈ s} :=
    (Fin.castOrderIso (Fintype.card_coe s).symm).toEquiv.trans (Fintype.equivFin {i // i ∈ s}).symm
  obtain ⟨a, ha⟩ := helly2_ternary_absorbing (Finset.card_pos.2 hs) (fun k => F (e k).val)
    (fun k => habs (e k).val (e k).property)
    (fun k₁ k₂ => hpair (e k₁).val (e k₁).property (e k₂).val (e k₂).property)
  exact ⟨a, Set.mem_iInter₂.2 fun i hi => by simpa using Set.mem_iInter.1 ha (e.symm ⟨i, hi⟩)⟩

private theorem isAbsorbingInBy_relPow {α : Type u} {A : SymAlg α} {k : ℕ} {t : SymTerm k}
    {P Q : Set (α × α)} (hPQ : IsAbsorbingInBy (A.prod A) t P Q) :
    ∀ n : ℕ, IsAbsorbingInBy (A.prod A) t (relPow P n) (relPow Q n)
  | 0 =>
    ⟨isSubalg_relPow hPQ.1 0, isSubalg_relPow hPQ.2.1 0, Set.Subset.rfl, fun x _ hxQ _ => by
      rw [SymTerm.eval_prod]
      change t.eval A (Prod.fst ∘ x) = t.eval A (Prod.snd ∘ x)
      congr 1; funext i; exact hxQ i⟩
  | n + 1 => by
    have ih := isAbsorbingInBy_relPow hPQ n
    refine ⟨isSubalg_relPow hPQ.1 (n + 1), isSubalg_relPow hPQ.2.1 (n + 1),
      fun ⟨_, _⟩ ⟨b, hab, hbc⟩ => ⟨b, ih.2.2.1 hab, hPQ.2.2.1 hbc⟩, fun x j hxQ hxP => ?_⟩
    classical
    have hex : ∀ i : Fin k, ∃ b : α,
        ((x i).1, b) ∈ relPow Q n ∧ (b, (x i).2) ∈ Q ∧
        (i ≠ j → ((x i).1, b) ∈ relPow P n ∧ (b, (x i).2) ∈ P) := fun i =>
      if hi : i = j then let ⟨b, h1, h2⟩ := hxQ i; ⟨b, h1, h2, fun h => (h hi).elim⟩
      else let ⟨b, h1, h2⟩ := hxP i hi; ⟨b, ih.2.2.1 h1, hPQ.2.2.1 h2, fun _ => ⟨h1, h2⟩⟩
    choose b hbQ1 hbQ2 hbP using hex
    rw [SymTerm.eval_prod]
    exact ⟨t.eval A b,
      by simpa [SymTerm.eval_prod, Function.comp_def] using
        ih.2.2.2 (fun i => ((x i).1, b i)) j hbQ1 (fun i hi => (hbP i hi).1),
      by simpa [SymTerm.eval_prod, Function.comp_def] using
        hPQ.2.2.2 (fun i => (b i, (x i).2)) j hbQ2 (fun i hi => (hbP i hi).2)⟩

private theorem isAbsorbingBy_dom_of_refl {α : Type u} {A : SymAlg α} {k : ℕ} {t : SymTerm k}
    {R S : Set (α × α)} (hRS : IsAbsorbingInBy (A.prod A) t R S) (hS : ∀ a, (a, a) ∈ S) :
    IsAbsorbingBy A t {y | ∃ c, (y, c) ∈ R} := by
  classical
  refine ⟨fun {r} hr x hx => ?_, isSubalg_univ A, Set.subset_univ _, fun x l _ hx => ?_⟩
  · choose c hc using hx
    exact ⟨A.op r hr c,
      by simpa [SymAlg.prod_op, Function.comp_def] using
        IsSubalg.op_mem hRS.1 hr (fun i => (x i, c i)) hc⟩
  · have hex : ∀ i : Fin k, ∃ c : α, (x i, c) ∈ S ∧ (i ≠ l → (x i, c) ∈ R) := fun i =>
      if hi : i = l then ⟨x i, hS (x i), fun h => (h hi).elim⟩
      else let ⟨c, hc⟩ := hx i hi; ⟨c, hRS.2.2.1 hc, fun _ => hc⟩
    choose c hcS hcR using hex
    refine ⟨t.eval A c, ?_⟩
    have h := hRS.2.2.2 (fun i => (x i, c i)) l hcS hcR
    simpa [SymTerm.eval_prod, Function.comp_def] using h

private theorem isAbsorbingInBy_inv {α : Type u} {A : SymAlg α} {k : ℕ} {t : SymTerm k}
    {R S : Set (α × α)} (hRS : IsAbsorbingInBy (A.prod A) t R S) :
    IsAbsorbingInBy (A.prod A) t (SetRel.inv R) (SetRel.inv S) :=
  ⟨isSubalg_inv hRS.1, isSubalg_inv hRS.2.1, fun _ h => hRS.2.2.1 h, fun x l hxS hxR => by
    simpa [SetRel.mem_inv, SymTerm.eval_prod, Function.comp_def] using
      hRS.2.2.2 (fun i => ((x i).2, (x i).1)) l hxS hxR⟩

private theorem exists_chain_of_mem_relPow {α : Type u} {P : Set (α × α)} :
    ∀ (n : ℕ) {a b : α}, (a, b) ∈ relPow P n →
      ∃ f : Fin (n + 1) → α, f ⟨0, Nat.succ_pos n⟩ = a ∧ f ⟨n, Nat.lt_succ_self n⟩ = b ∧
        ∀ i : Fin n, (f i.castSucc, f i.succ) ∈ P
  | 0, a, _, hab => by
    obtain rfl : a = _ := hab
    exact ⟨fun _ => a, rfl, rfl, fun i => Fin.elim0 i⟩
  | n + 1, a, c, ⟨b, hab, hbc⟩ => by
    obtain ⟨f, hf0, hfn, hfP⟩ := exists_chain_of_mem_relPow n hab
    refine ⟨fun i => if hi : i.val ≤ n then f ⟨i.val, by omega⟩ else c,
      by simp only [Nat.zero_le, ↓reduceDIte]; exact hf0, by simp, fun i => ?_⟩
    by_cases hi : i.val < n
    · have h1 : i.castSucc.val ≤ n := by dsimp; omega
      have h2 : i.succ.val ≤ n := by dsimp; omega
      simp only [h1, h2, ↓reduceDIte]; exact hfP ⟨i.val, hi⟩
    · have h1 : i.castSucc.val ≤ n := by dsimp; omega
      have h2 : ¬ i.succ.val ≤ n := by dsimp; omega
      simp only [h1, h2, ↓reduceDIte]
      have hfi : f ⟨i.castSucc.val, by omega⟩ = f ⟨n, by omega⟩ :=
        congrArg f (Fin.ext (by dsimp; omega))
      rwa [hfi, hfn]

private theorem splice_chains {α : Type u} {P : Set (α × α)} {k m : ℕ} (hm : m < k)
    {f₁ : Fin (m + 1) → α} {f₂ : Fin (k - m + 1) → α} {y : α}
    (hf₁end : f₁ ⟨m, Nat.lt_succ_self m⟩ = y) (hf₂0 : f₂ ⟨0, Nat.succ_pos _⟩ = y)
    (hf₁P : ∀ i : Fin m, (f₁ i.castSucc, f₁ i.succ) ∈ P)
    (hf₂P : ∀ i : Fin (k - m), (f₂ i.castSucc, f₂ i.succ) ∈ P) :
    ∃ f : Fin (k + 1) → α, (∀ i : Fin k, (f i.castSucc, f i.succ) ∈ P) ∧
      f ⟨m, Nat.lt_succ_of_lt hm⟩ = y := by
  let f : Fin (k + 1) → α := fun i =>
    if hi : i.val ≤ m then f₁ ⟨i.val, by omega⟩ else f₂ ⟨i.val - m, by omega⟩
  refine ⟨f, fun i => ?_, by simp [f, hf₁end]⟩
  by_cases hi : i.val < m
  · have h1 : i.castSucc.val ≤ m := by dsimp; omega
    have h2 : i.succ.val ≤ m := by dsimp; omega
    simp only [f, h1, h2, ↓reduceDIte]; exact hf₁P ⟨i.val, hi⟩
  · by_cases hiEq : i.val = m
    · have h1 : i.castSucc.val ≤ m := by dsimp; omega
      have h2 : ¬ i.succ.val ≤ m := by dsimp; omega
      simp only [f, h1, h2, ↓reduceDIte]
      have hleft : f₁ ⟨i.castSucc.val, by omega⟩ = f₁ ⟨m, Nat.lt_succ_self m⟩ :=
        congrArg f₁ (Fin.ext hiEq)
      have hright : (⟨i.succ.val - m, by omega⟩ : Fin (k - m + 1)) =
          (⟨0, by omega⟩ : Fin (k - m)).succ := Fin.ext (by dsimp; omega)
      rw [hleft, hf₁end, ← hf₂0, hright]
      exact hf₂P ⟨0, by omega⟩
    · have h1 : ¬ i.castSucc.val ≤ m := by dsimp; omega
      have h2 : ¬ i.succ.val ≤ m := by dsimp; omega
      simp only [f, h1, h2, ↓reduceDIte]
      have hr1 : (⟨i.castSucc.val - m, by omega⟩ : Fin (k - m + 1)) =
          (⟨i.val - m, by omega⟩ : Fin (k - m)).castSucc := Fin.ext rfl
      have hr2 : (⟨i.succ.val - m, by omega⟩ : Fin (k - m + 1)) =
          (⟨i.val - m, by omega⟩ : Fin (k - m)).succ := Fin.ext (by dsimp; omega)
      rw [hr1, hr2]
      exact hf₂P ⟨i.val - m, by omega⟩

private theorem exists_chain_mem_at {α : Type u} {A : SymAlg α} {t : SymTerm 3}
    {P Q : Set (α × α)} {B : Set α} {k : ℕ} (hk : 0 < k)
    (hPQ : IsAbsorbingInBy (A.prod A) t P Q) (hQrefl : ∀ a, (a, a) ∈ Q)
    (hB : IsAbsorbingBy A t B) (hBne : B.Nonempty)
    (hPpow : ∀ n, 0 < n → (relPow P n).Nonempty)
    (hP1 : ∀ n, 0 < n → ∃ a ∈ B, ∃ b, (a, b) ∈ relPow P n)
    (hP2 : ∀ n, 0 < n → ∃ a, ∃ b ∈ B, (a, b) ∈ relPow P n)
    (j : Fin (k + 1)) :
    ∃ f : Fin (k + 1) → α, (∀ i : Fin k, (f i.castSucc, f i.succ) ∈ P) ∧ f j ∈ B := by
  by_cases hj0 : j.val = 0
  · obtain ⟨a, haB, b, hab⟩ := hP1 k hk
    obtain ⟨f, hf0, _, hfP⟩ := exists_chain_of_mem_relPow k hab
    exact ⟨f, hfP, (show j = ⟨0, Nat.succ_pos k⟩ from Fin.ext hj0) ▸ hf0.symm ▸ haB⟩
  · by_cases hjk : j.val = k
    · obtain ⟨a, b, hbB, hab⟩ := hP2 k hk
      obtain ⟨f, _, hfk, hfP⟩ := exists_chain_of_mem_relPow k hab
      exact ⟨f, hfP, (show j = ⟨k, Nat.lt_succ_self k⟩ from Fin.ext hjk) ▸ hfk.symm ▸ hbB⟩
    · have hQpow : ∀ n a, (a, a) ∈ relPow Q n :=
        fun n _ => relPow_mono_of_refl hQrefl (Nat.zero_le n) rfl
      let S₁ : Set α := {y | ∃ a, (y, a) ∈ SetRel.inv (relPow P j.val)}
      let S₂ : Set α := {y | ∃ c, (y, c) ∈ relPow P (k - j.val)}
      have hS₁ : IsAbsorbingBy A t S₁ := isAbsorbingBy_dom_of_refl
        (isAbsorbingInBy_inv (isAbsorbingInBy_relPow hPQ j.val)) (hQpow j.val)
      have hS₂ : IsAbsorbingBy A t S₂ := isAbsorbingBy_dom_of_refl
        (isAbsorbingInBy_relPow hPQ (k - j.val)) (hQpow (k - j.val))
      have h12 : (S₁ ∩ S₂).Nonempty := by
        obtain ⟨⟨a, c⟩, hac⟩ := hPpow k hk
        rw [show k = j.val + (k - j.val) by omega, ← relPow_add] at hac
        obtain ⟨y, hay, hyc⟩ := hac
        exact ⟨y, ⟨a, hay⟩, ⟨c, hyc⟩⟩
      have h1B : (S₁ ∩ B).Nonempty :=
        let ⟨a, y, hyB, hay⟩ := hP2 j.val (by omega); ⟨y, ⟨a, hay⟩, hyB⟩
      have h2B : (S₂ ∩ B).Nonempty :=
        let ⟨y, hyB, c, hyc⟩ := hP1 (k - j.val) (by omega); ⟨y, ⟨c, hyc⟩, hyB⟩
      obtain ⟨y, hy⟩ := helly2_ternary_absorbing (by decide : 0 < 3) ![S₁, S₂, B]
        (fun i => by fin_cases i <;> assumption)
        (fun i₁ i₂ => by
          fin_cases i₁ <;> fin_cases i₂
          · exact ⟨h1B.some, h1B.some_mem.1, h1B.some_mem.1⟩
          · exact h12
          · exact h1B
          · exact Set.inter_comm S₁ S₂ ▸ h12
          · exact ⟨h2B.some, h2B.some_mem.1, h2B.some_mem.1⟩
          · exact h2B
          · exact Set.inter_comm S₁ B ▸ h1B
          · exact Set.inter_comm S₂ B ▸ h2B
          · exact ⟨hBne.some, hBne.some_mem, hBne.some_mem⟩)
      obtain ⟨a, hay⟩ := Set.mem_iInter.1 hy 0
      obtain ⟨c, hyc⟩ := Set.mem_iInter.1 hy 1
      obtain ⟨f₁, _, hf₁end, hf₁P⟩ := exists_chain_of_mem_relPow j.val hay
      obtain ⟨f₂, hf₂0, _, hf₂P⟩ := exists_chain_of_mem_relPow (k - j.val) hyc
      obtain ⟨f, hfP, hfj⟩ := splice_chains (by omega : j.val < k) hf₁end hf₂0 hf₁P hf₂P
      exact ⟨f, hfP, hfj.symm ▸ Set.mem_iInter.1 hy 2⟩

private def finRotatePerm {m : ℕ} (hm : 0 < m) : Equiv.Perm (Fin m) where
  toFun t := ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩
  invFun t := ⟨(t.val + m - 1) % m, Nat.mod_lt _ hm⟩
  left_inv t := Fin.ext <| by
    dsimp
    by_cases h1 : t.val + 1 < m
    · rw [Nat.mod_eq_of_lt h1, show t.val + 1 + m - 1 = t.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
    · rw [show t.val + 1 = m by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  right_inv t := Fin.ext <| by
    dsimp
    by_cases h0 : t.val = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
        show m - 1 + 1 = m by omega, Nat.mod_self]
    · rw [show t.val + m - 1 = (t.val - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : t.val - 1 < m), show t.val - 1 + 1 = t.val by omega,
        Nat.mod_eq_of_lt t.isLt]

private theorem exists_fixed_of_chain_repeat {α : Type u} {A : SymAlg α} {P : Set (α × α)}
    {B : Set α} {k : ℕ} (hP : IsSubalg (A.prod A) P) (hB : IsSubalg A B)
    {f : Fin (k + 1) → α} (hfP : ∀ r : Fin k, (f r.castSucc, f r.succ) ∈ P)
    (hfB : ∀ r : Fin (k + 1), f r ∈ B) {i j : Fin (k + 1)} (hlt : i.val < j.val) (hEq : f i = f j) :
    ∃ a ∈ B, (a, a) ∈ P := by
  let m : ℕ := j.val - i.val
  have hm : 0 < m := Nat.sub_pos_of_lt hlt
  let cyc : Fin m → α := fun t => f ⟨i.val + t.val, by omega⟩
  let σ := finRotatePerm hm
  have hedge : ∀ r : Fin m, (cyc r, cyc (σ r)) ∈ P := fun r => by
    have hstep := hfP ⟨i.val + r.val, by omega⟩
    by_cases h1 : r.val + 1 < m
    · have hs : (σ r).val = r.val + 1 := Nat.mod_eq_of_lt h1
      have hidx : (⟨i.val + (σ r).val, by omega⟩ : Fin (k + 1)) =
          (⟨i.val + r.val, by omega⟩ : Fin k).succ := Fin.ext (by dsimp [hs]; omega)
      change (f ⟨i.val + r.val, by omega⟩, f ⟨i.val + (σ r).val, by omega⟩) ∈ P
      rwa [hidx]
    · have hs : (σ r).val = 0 := by simp [σ, finRotatePerm, show r.val + 1 = m by omega]
      have hsucc : (⟨i.val + r.val, by omega⟩ : Fin k).succ = j := Fin.ext (by dsimp; omega)
      have hcyc0 : cyc (σ r) = f i := by simp only [cyc, hs, Nat.add_zero]
      rw [hcyc0, hEq, ← hsucc]
      exact hstep
  refine ⟨A.op m hm cyc, hB.op_mem hm cyc fun _ => hfB _, ?_⟩
  have hprod := hP.op_mem hm (fun r => (cyc r, cyc (σ r))) hedge
  rw [SymAlg.prod_op] at hprod
  change (A.op m hm cyc, A.op m hm (cyc ∘ σ)) ∈ P at hprod
  rwa [A.op_perm] at hprod

/-- **Diagonal fixed-point lemma for ternary absorption:** on a finite `SymAlg`, if `P` is absorbed
in a reflexive subalgebra `Q` by a ternary term `t`, `B` is a nonempty subalgebra absorbed in `A` by
the same term `t`, every positive relational power `relPow P n` is nonempty, and `B` meets both
projections of every positive power `relPow P n`, then `P` contains a diagonal pair `(a, a)` with
`a ∈ B`. -/
theorem diag_inter_nonempty_of_abs3 {α : Type u} [Finite α] {A : SymAlg α} {t : SymTerm 3}
    {P Q : Set (α × α)} {B : Set α}
    (hPQ : IsAbsorbingInBy (A.prod A) t P Q) (hQrefl : ∀ a : α, (a, a) ∈ Q)
    (hB : IsAbsorbingBy A t B) (hBne : B.Nonempty)
    (hPpow : ∀ n : ℕ, 0 < n → (relPow P n).Nonempty)
    (hP1 : ∀ n : ℕ, 0 < n → ∃ a ∈ B, ∃ b : α, (a, b) ∈ relPow P n)
    (hP2 : ∀ n : ℕ, 0 < n → ∃ a : α, ∃ b ∈ B, (a, b) ∈ relPow P n) :
    ∃ a ∈ B, (a, a) ∈ P := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let k : ℕ := Fintype.card α
  have hk : 0 < k := Fintype.card_pos_iff.2 ⟨hBne.some⟩
  let W_Q : Set (Fin (k + 1) → α) := {f | ∀ i : Fin k, (f i.castSucc, f i.succ) ∈ Q}
  let W_P : Set (Fin (k + 1) → α) := {f | ∀ i : Fin k, (f i.castSucc, f i.succ) ∈ P}
  have hWQ : IsSubalg (SymAlg.pi fun _ : Fin (k + 1) => A) W_Q := fun hr x hx i => by
    simpa [SymAlg.pi_op, SymAlg.prod_op, Function.comp_def] using
      IsSubalg.op_mem hPQ.2.1 hr (fun l => (x l i.castSucc, x l i.succ)) (fun l => hx l i)
  have hWP : IsAbsorbingInBy (SymAlg.pi fun _ : Fin (k + 1) => A) t W_P W_Q :=
    ⟨fun hr x hx i => by
        simpa [SymAlg.pi_op, SymAlg.prod_op, Function.comp_def] using
          IsSubalg.op_mem hPQ.1 hr (fun l => (x l i.castSucc, x l i.succ)) (fun l => hx l i),
      hWQ, fun _ hf i => hPQ.2.2.1 (hf i), fun x j hxQ hxP i => by
        simpa [SymTerm.eval_prod, SymTerm.eval_pi, Function.comp_def] using
          hPQ.2.2.2 (fun l => (x l i.castSucc, x l i.succ)) j
            (fun l => hxQ l i) (fun l hl => hxP l hl i)⟩
  let F : Fin (k + 1) → Set (Fin (k + 1) → α) := fun j => {f ∈ W_P | f j ∈ B}
  have hFabs : ∀ j, IsAbsorbingInBy (SymAlg.pi fun _ : Fin (k + 1) => A) t (F j) W_Q := fun j =>
    ⟨fun hr x hx => ⟨IsSubalg.op_mem hWP.1 hr x fun i => (hx i).1,
        by rw [SymAlg.pi_op]; exact IsSubalg.op_mem hB.1 hr (fun i => x i j) fun i => (hx i).2⟩,
      hWQ, fun _ hf => hWP.2.2.1 hf.1, fun x l hxQ hxF =>
        ⟨hWP.2.2.2 x l hxQ fun i hi => (hxF i hi).1, by
          rw [SymTerm.eval_pi]
          exact hB.2.2.2 (fun i => x i j) l (fun _ => trivial) fun i hi => (hxF i hi).2⟩⟩
  have hFpair : ∀ j₁ j₂ : Fin (k + 1), (F j₁ ∩ F j₂).Nonempty := fun j₁ j₂ => by
    obtain ⟨u, huP, huB⟩ := exists_chain_mem_at hk hPQ hQrefl hB hBne hPpow hP1 hP2 j₁
    obtain ⟨v, hvP, hvB⟩ := exists_chain_mem_at hk hPQ hQrefl hB hBne hPpow hP1 hP2 j₂
    obtain ⟨b₀, hb₀⟩ := hBne
    let w : Fin (k + 1) → α := fun _ => b₀
    have hmemP : t.eval (SymAlg.pi fun _ : Fin (k + 1) => A) ![u, v, w] ∈ W_P :=
      hWP.2.2.2 ![u, v, w] 2
        (fun l => match l with | 0 => hWP.2.2.1 huP | 1 => hWP.2.2.1 hvP | 2 => fun _ => hQrefl b₀)
        (fun l hl => match l with | 0 => huP | 1 => hvP | 2 => (hl rfl).elim)
    refine ⟨_, ⟨hmemP, ?_⟩, ⟨hmemP, ?_⟩⟩
    · rw [SymTerm.eval_pi]
      exact hB.2.2.2 (fun l => ![u, v, w] l j₁) 1 (fun _ => trivial)
        fun l hl => match l with | 0 => huB | 1 => (hl rfl).elim | 2 => hb₀
    · rw [SymTerm.eval_pi]
      exact hB.2.2.2 (fun l => ![u, v, w] l j₂) 0 (fun _ => trivial)
        fun l hl => match l with | 0 => (hl rfl).elim | 1 => hvB | 2 => hb₀
  obtain ⟨f, hf⟩ := helly2_ternary_absorbing (Nat.succ_pos k) F hFabs hFpair
  have hfP : ∀ i : Fin k, (f i.castSucc, f i.succ) ∈ P := (Set.mem_iInter.1 hf 0).1
  have hfB : ∀ i : Fin (k + 1), f i ∈ B := fun i => (Set.mem_iInter.1 hf i).2
  obtain ⟨i, j, hij, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [k])
  exact (Fin.val_ne_of_ne hij).lt_or_gt.elim
    (fun hlt => exists_fixed_of_chain_repeat hPQ.1 hB.1 hfP hfB hlt hEq)
    (fun hgt => exists_fixed_of_chain_repeat hPQ.1 hB.1 hfP hfB hgt hEq.symm)

/-! ### Subdirect relations into simple `IsAbsFree23` algebras -/

/-- **Subdirect dichotomy into a simple absorption-free algebra:** a subdirect subalgebra
`R ⊆ α × β` from a finite `IsAbsFree23` algebra `A` to a finite simple `IsAbsFree23` algebra `B` is
either `Set.univ` or the graph of a surjective homomorphism `SymHom A B` (via
`subdirect_linked_eq_univ`,
[Barto and Kozik, Section 2.1, Theorem 2.3 and Section 2.2, Theorem 2.11][BartoKozik2012]). -/
theorem subdirect_to_simple_eq_univ_or_hom {α : Type u} {β : Type v} [Finite α] [Finite β]
    {A : SymAlg α} {B : SymAlg β} (hA : IsAbsFree23 A) (hB : IsAbsFree23 B)
    (hBsimp : SymCong.IsSimple B) {R : Set (α × β)}
    (hR : IsSubalg (A.prod B) R) (hSub : IsSubdirect R) :
    R = Set.univ ∨ ∃ f : SymHom A B, Function.Surjective f.toFun ∧
      ∀ a b, (a, b) ∈ R ↔ f.toFun a = b := by
  classical
  let η := linkedCongR hR hSub
  rcases hBsimp.2 η with hbot | htop
  · right
    have hfun : ∀ a b₁ b₂, (a, b₁) ∈ R → (a, b₂) ∈ R → b₁ = b₂ := fun a b₁ b₂ h₁ h₂ => by
      have hη : η.r b₁ b₂ :=
        (linkedCongL_iff_linkedCongR hR hSub h₁ h₂).1 ((linkedCongL hR hSub).refl a)
      rwa [hbot, SymCong.bot_r] at hη
    let fFun : α → β := fun a => (hSub.1 a).choose
    have hfR : ∀ a, (a, fFun a) ∈ R := fun a => (hSub.1 a).choose_spec
    let f : SymHom A B :=
      { toFun := fFun
        map_op := fun {r} hr x => by
          have hmem := hR.op_mem hr (fun i => (x i, fFun (x i))) fun i => hfR (x i)
          rw [SymAlg.prod_op] at hmem
          exact hfun (A.op r hr x) (fFun (A.op r hr x)) (B.op r hr (fFun ∘ x)) (hfR _) hmem }
    exact ⟨f, fun b => let ⟨a, hab⟩ := hSub.2 b; ⟨a, hfun a (fFun a) b (hfR a) hab⟩,
      fun a b => ⟨hfun a (fFun a) b (hfR a), fun h => h ▸ hfR a⟩⟩
  · left
    have hLtop : linkedCongL hR hSub = SymCong.top A := by
      ext a₁ a₂
      rw [SymCong.top_r]
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      obtain ⟨b₁, hb₁⟩ := hSub.1 a₁
      obtain ⟨b₂, hb₂⟩ := hSub.1 a₂
      have hη : η.r b₁ b₂ := by rw [htop, SymCong.top_r]; trivial
      exact (linkedCongL_iff_linkedCongR hR hSub hb₁ hb₂).2 hη
    exact subdirect_linked_eq_univ hA hB hR hSub ((linkedCongL_top_iff_isLinked hR hSub).1 hLtop)

/-- **Subdirect dichotomy between two simple absorption-free algebras:** a subdirect subalgebra
`R ⊆ α × β` of two finite simple `IsAbsFree23` algebras is either `Set.univ` or the graph of a
bijective homomorphism `SymHom A B`. -/
theorem subdirect_simple_simple_eq_univ_or_equiv {α : Type u} {β : Type v} [Finite α] [Finite β]
    {A : SymAlg α} {B : SymAlg β} (hA : IsAbsFree23 A) (hAsimp : SymCong.IsSimple A)
    (hB : IsAbsFree23 B) (hBsimp : SymCong.IsSimple B) {R : Set (α × β)}
    (hR : IsSubalg (A.prod B) R) (hSub : IsSubdirect R) :
    R = Set.univ ∨ ∃ f : SymHom A B, Function.Bijective f.toFun ∧
      ∀ a b, (a, b) ∈ R ↔ f.toFun a = b := by
  rcases subdirect_to_simple_eq_univ_or_hom hA hB hBsimp hR hSub with hU | ⟨f, hsurj, hgraph⟩
  · exact Or.inl hU
  · refine Or.inr ⟨f, ⟨?_, hsurj⟩, hgraph⟩
    rcases hAsimp.2 (SymCong.ker f) with hbot | htop
    · intro a₁ a₂ hEq
      have hker : (SymCong.ker f).r a₁ a₂ := (SymCong.ker_r f a₁ a₂).2 hEq
      rwa [hbot, SymCong.bot_r] at hker
    · exfalso
      obtain ⟨b₁, b₂, hne⟩ := hBsimp.1
      obtain ⟨a₁, rfl⟩ := hsurj b₁
      obtain ⟨a₂, rfl⟩ := hsurj b₂
      exact hne ((SymCong.ker_r f a₁ a₂).1 (by rw [htop, SymCong.top_r]; trivial))

/-! ### Absence of skew congruences on finite products of simple `IsAbsFree23` algebras -/

private def prodSwapHom {α : Type u} {β : Type v} (A : SymAlg α) (B : SymAlg β) :
    SymHom (B.prod A) (A.prod B) where
  toFun p := (p.2, p.1)
  map_op _ _ := rfl

private def sliceLeftCong {α : Type u} {β : Type v} {A : SymAlg α} {B : SymAlg β}
    (θ : SymCong (A.prod B)) (b : β) : SymCong A where
  r a₁ a₂ := θ.r (a₁, b) (a₂, b)
  refl a := θ.refl (a, b)
  symm h := θ.symm h
  trans h₁ h₂ := θ.trans h₁ h₂
  op_rel {_} hr x y h := by
    have h' := θ.op_rel hr (fun i => (x i, b)) (fun i => (y i, b)) h
    rw [SymAlg.prod_op, SymAlg.prod_op] at h'
    change θ.r (A.op _ hr x, B.op _ hr fun _ => b) (A.op _ hr y, B.op _ hr fun _ => b) at h'
    rwa [B.op_idem] at h'

private theorem cong_prod_simple_left_dichotomy {α : Type u} {β : Type v} [Finite α] [Finite β]
    {A : SymAlg α} {B : SymAlg β}
    (hA : IsAbsFree23 A) (hAsimp : SymCong.IsSimple A)
    (hB : IsAbsFree23 B) (hBsimp : SymCong.IsSimple B) (θ : SymCong (A.prod B)) :
    θ = SymCong.top (A.prod B) ∨ (∀ p q, θ.r p q ↔ p.2 = q.2) ∨
      (∀ b a₁ a₂, θ.r (a₁, b) (a₂, b) → a₁ = a₂) := by
  obtain ⟨a₀, _, _⟩ := hAsimp.1
  let U : Set β := {b | ∀ a₁ a₂ : α, θ.r (a₁, b) (a₂, b)}
  by_cases hU : U = Set.univ
  · have hAll : ∀ a₁ a₂ b, θ.r (a₁, b) (a₂, b) := fun a₁ a₂ b =>
      (show b ∈ U by rw [hU]; trivial) a₁ a₂
    let sliceR := sliceLeftCong (SymCong.comap (prodSwapHom A B) θ) a₀
    rcases hBsimp.2 sliceR with hbot | htop
    · refine Or.inr (Or.inl fun p q => ⟨fun hpq => ?_, fun hEq => ?_⟩)
      · have h0 : sliceR.r p.2 q.2 :=
          θ.trans (hAll a₀ p.1 p.2) (θ.trans hpq (hAll q.1 a₀ q.2))
        rwa [hbot, SymCong.bot_r] at h0
      · exact (Prod.ext rfl hEq.symm : q = (q.1, p.2)) ▸ hAll p.1 q.1 p.2
    · refine Or.inl ?_; ext p q; refine ⟨fun _ => trivial, fun _ => ?_⟩
      have h0 : sliceR.r p.2 q.2 := by rw [htop, SymCong.top_r]; trivial
      exact θ.trans (hAll p.1 a₀ p.2) (θ.trans h0 (hAll a₀ q.1 q.2))
  · refine Or.inr (Or.inr fun b a₁ a₂ h => ?_)
    rcases hAsimp.2 (sliceLeftCong θ b) with hbot | htop
    · rwa [← SymCong.bot_r (A := A), ← hbot]
    · exfalso
      have hUne : U.Nonempty :=
        ⟨b, fun x y => show (sliceLeftCong θ b).r x y by rw [htop, SymCong.top_r]; trivial⟩
      let L : Set (β × (α × α)) := {p | θ.r (p.2.1, p.1) (p.2.2, p.1)}
      have hLsub : IsSubalg (B.prod (A.prod A)) L := fun hr x hx =>
        θ.op_rel hr (fun i => ((x i).2.1, (x i).1)) (fun i => ((x i).2.2, (x i).1)) hx
      have hcenter : {b' : β | ∀ p : α × α, (b', p) ∈ L} = U := Set.ext fun _ => by simp [L, U]
      have habs : IsAbsorbing B 3 U := hcenter ▸ left_center_ternary_absorbing_of_no_binabs
        (hA.prod hA).isBinAbsFree hLsub (fun b' => ⟨(a₀, a₀), θ.refl (a₀, b')⟩)
      exact hB 3 (Or.inr rfl) U hUne hU habs

private theorem isSubalg_quotGraph {α : Type u} {β : Type v} {A : SymAlg α} {B : SymAlg β}
    {C : Type w} {D : SymAlg C} (f : SymHom (A.prod B) D) :
    IsSubalg (B.prod D) {p | ∃ a : α, f.toFun (a, p.1) = p.2} := fun {r} hr x hx => by
  choose a ha using hx
  refine ⟨A.op r hr a, ?_⟩
  have hmap := f.map_op hr fun i => (a i, (x i).1)
  rw [SymAlg.prod_op] at hmap
  change f.toFun (A.op r hr a, B.op r hr (Prod.fst ∘ x)) =
    D.op r hr (fun i => f.toFun (a i, (x i).1)) at hmap
  dsimp only [SymAlg.prod_op]; rw [hmap]; exact congrArg (D.op r hr) (funext ha)

private theorem cong_prod_eq_bot_or_surj {α : Type u} {β : Type v} [Finite β]
    {A : SymAlg α} {B : SymAlg β}
    (hB : IsAbsFree23 B) (hBsimp : SymCong.IsSimple B) (a₀ : α)
    {C : Type*} [Finite C] {D : SymAlg C} (hD : IsAbsFree23 D)
    (f : SymHom (A.prod B) D) (hf : Function.Surjective f.toFun)
    (hcanc : ∀ b a₁ a₂, f.toFun (a₁, b) = f.toFun (a₂, b) → a₁ = a₂) :
    Function.Injective f.toFun ∨ ∀ b : β, Function.Bijective fun a => f.toFun (a, b) := by
  let M : Set (β × C) := {p | ∃ a : α, f.toFun (a, p.1) = p.2}
  have hMsub : IsSubalg (B.prod D) M := isSubalg_quotGraph f
  have hMdir : IsSubdirect M :=
    ⟨fun b => ⟨f.toFun (a₀, b), a₀, rfl⟩, fun c => let ⟨⟨a, b⟩, h⟩ := hf c; ⟨b, a, h⟩⟩
  rcases hBsimp.2 (linkedCongL hMsub hMdir) with hbot | htop
  · refine Or.inl fun p q hpq => ?_
    have hrel : (linkedCongL hMsub hMdir).r p.2 q.2 := (linkedCongL_r hMsub hMdir p.2 q.2).2
      ⟨1, p.2, rfl, f.toFun p, ⟨p.1, rfl⟩, ⟨q.1, hpq.symm⟩⟩
    rw [hbot, SymCong.bot_r] at hrel
    have hpq' : f.toFun (p.1, p.2) = f.toFun (q.1, p.2) := by
      change f.toFun p = f.toFun (q.1, p.2); rwa [hrel]
    exact Prod.ext (hcanc p.2 p.1 q.1 hpq') hrel
  · have hU : M = Set.univ := subdirect_linked_eq_univ hB hD hMsub hMdir
      ((linkedCongL_top_iff_isLinked hMsub hMdir).1 htop)
    exact Or.inr fun b => ⟨hcanc b, fun c => show (b, c) ∈ M by rw [hU]; trivial⟩

/-- **Absence of skew congruences on binary products of simple `IsAbsFree23` algebras:** every
congruence on `A.prod B` (for finite simple `IsAbsFree23` algebras `A` and `B`) is `bot`, `top`,
left-coordinate equality, or right-coordinate equality. -/
theorem cong_prod_simple_eq_proj {α : Type u} {β : Type v} [Finite α] [Finite β]
    {A : SymAlg α} {B : SymAlg β}
    (hA : IsAbsFree23 A) (hAsimp : SymCong.IsSimple A)
    (hB : IsAbsFree23 B) (hBsimp : SymCong.IsSimple B)
    (θ : SymCong (A.prod B)) :
    θ = SymCong.bot (A.prod B) ∨ θ = SymCong.top (A.prod B) ∨
      (∀ p q, θ.r p q ↔ p.1 = q.1) ∨ (∀ p q, θ.r p q ↔ p.2 = q.2) := by
  rcases cong_prod_simple_left_dichotomy hA hAsimp hB hBsimp θ with htop | hproj2 | hcancL
  · exact Or.inr (Or.inl htop)
  · exact Or.inr (Or.inr (Or.inr hproj2))
  · let θs := SymCong.comap (prodSwapHom A B) θ
    rcases cong_prod_simple_left_dichotomy hB hBsimp hA hAsimp θs with htop | hproj1 | hcancR
    · refine Or.inr (Or.inl ?_); ext p q
      have h : θs.r (p.2, p.1) (q.2, q.1) := by rw [htop, SymCong.top_r]; trivial
      exact ⟨fun _ => trivial, fun _ => h⟩
    · exact Or.inr (Or.inr (Or.inl fun p q => hproj1 (p.2, p.1) (q.2, q.1)))
    · obtain ⟨a₀, _, _⟩ := hAsimp.1
      obtain ⟨b₀, _, _⟩ := hBsimp.1
      have : Finite (Quotient θ.toSetoid) := Finite.of_surjective θ.mkHom.toFun θ.mkHom_surjective
      have hC : IsAbsFree23 θ.quotAlg := (hA.prod hB).of_surj θ.mkHom θ.mkHom_surjective
      rcases cong_prod_eq_bot_or_surj hB hBsimp a₀ hC θ.mkHom θ.mkHom_surjective
          (fun b a₁ a₂ h => hcancL b a₁ a₂ (θ.mkHom_eq_iff.1 h)) with hinj | hright
      · exact Or.inl (by ext p q; exact
          ⟨fun h => hinj (θ.mkHom_eq_iff.2 h), fun h => h ▸ θ.refl p⟩)
      · let fSwap := SymHom.comp θ.mkHom (prodSwapHom A B)
        have hfSwap : Function.Surjective fSwap.toFun :=
          θ.mkHom_surjective.comp fun ⟨a, b⟩ => ⟨(b, a), rfl⟩
        rcases cong_prod_eq_bot_or_surj hA hAsimp b₀ hC fSwap hfSwap
            (fun a b₁ b₂ h => hcancR a b₁ b₂ (θ.mkHom_eq_iff.1 h)) with hinj | hleft
        · refine Or.inl ?_; ext p q; refine ⟨fun h => ?_, fun h => h ▸ θ.refl p⟩
          have h' : (p.2, p.1) = (q.2, q.1) := hinj (θ.mkHom_eq_iff.2 h)
          exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
        · have : Nonempty α := ⟨a₀⟩
          have : Nonempty β := ⟨b₀⟩
          have hsub : Subsingleton (Quotient θ.toSetoid) :=
            subsingleton_of_quasigroup θ.mkHom hleft hright
          exact Or.inr (Or.inl (by ext _ _; exact
            ⟨fun _ => trivial, fun _ => θ.mkHom_eq_iff.1 (@Subsingleton.elim _ hsub _ _)⟩))

private theorem insertNth_pi_op {n : ℕ} {β : Fin (n + 1) → Type v} {F : ∀ i, SymAlg (β i)}
    (i₀ : Fin (n + 1)) {r : ℕ} (hr : 0 < r) (a : Fin r → β i₀)
    (q : Fin r → ∀ j : Fin n, β (i₀.succAbove j)) :
    i₀.insertNth ((F i₀).op r hr a)
        ((SymAlg.pi fun j => F (i₀.succAbove j)).op r hr q) =
      (SymAlg.pi F).op r hr fun l => i₀.insertNth (a l) (q l) :=
  funext <| i₀.succAboveCases (by simp [Fin.insertNth_apply_same, SymAlg.pi_op])
    fun j => by simp [Fin.insertNth_apply_succAbove, SymAlg.pi_op]

private theorem fin_cons_pi_op {m : ℕ} {β : Fin (m + 2) → Type v} {F : ∀ i, SymAlg (β i)}
    {r : ℕ} (hr : 0 < r) (a : Fin r → β 0) (q : Fin r → ∀ j : Fin (m + 1), β j.succ) :
    Fin.cons ((F 0).op r hr a) ((SymAlg.pi fun j : Fin (m + 1) => F j.succ).op r hr q) =
      (SymAlg.pi F).op r hr fun l => Fin.cons (a l) (q l) :=
  funext <| Fin.cases (by simp [SymAlg.pi_op]) fun _ => by simp [SymAlg.pi_op]

private theorem cong_pi_simple_ignore_of_fiber {n : ℕ} {β : Fin (n + 1) → Type v}
    [∀ i, Finite (β i)] {F : ∀ i, SymAlg (β i)}
    (hF : ∀ i, IsAbsFree23 (F i)) (hFsimp : ∀ i, SymCong.IsSimple (F i))
    (θ : SymCong (SymAlg.pi F)) (i₀ : Fin (n + 1)) {u₀ v₀ : ∀ i, β i}
    (hagree : ∀ i ≠ i₀, u₀ i = v₀ i) (hne : u₀ i₀ ≠ v₀ i₀) (hθuv : θ.r u₀ v₀) :
    ∀ (a₁ a₂ : β i₀) (q : ∀ j : Fin n, β (i₀.succAbove j)),
      θ.r (i₀.insertNth a₁ q) (i₀.insertNth a₂ q) := by
  let Q := SymAlg.pi fun j : Fin n => F (i₀.succAbove j)
  let slice (q : ∀ j : Fin n, β (i₀.succAbove j)) : SymCong (F i₀) :=
    { r := fun a₁ a₂ => θ.r (i₀.insertNth a₁ q) (i₀.insertNth a₂ q)
      refl := fun _ => θ.refl _
      symm := fun h => θ.symm h
      trans := fun h₁ h₂ => θ.trans h₁ h₂
      op_rel := fun {_} hr x y h => by
        have h' := θ.op_rel hr (fun l => i₀.insertNth (x l) q) (fun l => i₀.insertNth (y l) q) h
        rwa [← insertNth_pi_op i₀ hr x fun _ => q, ← insertNth_pi_op i₀ hr y fun _ => q,
          Q.op_idem] at h' }
  let U : Set (∀ j : Fin n, β (i₀.succAbove j)) :=
    {q | ∀ a₁ a₂ : β i₀, θ.r (i₀.insertNth a₁ q) (i₀.insertNth a₂ q)}
  have hUne : U.Nonempty := by
    let q₀ := i₀.removeNth u₀
    have hv₀ : i₀.insertNth (v₀ i₀) q₀ = v₀ := by
      have hrem : i₀.removeNth v₀ = q₀ :=
        funext fun j => (hagree (i₀.succAbove j) (i₀.succAbove_ne j)).symm
      rw [← hrem, i₀.insertNth_self_removeNth]
    have hneBot : slice q₀ ≠ SymCong.bot (F i₀) := fun hbot => hne <| by
      have hr : (slice q₀).r (u₀ i₀) (v₀ i₀) := by
        change θ.r (i₀.insertNth (u₀ i₀) q₀) (i₀.insertNth (v₀ i₀) q₀)
        rwa [i₀.insertNth_self_removeNth, hv₀]
      rwa [hbot, SymCong.bot_r] at hr
    have htop := ((hFsimp i₀).2 (slice q₀)).resolve_left hneBot
    exact ⟨q₀, fun a₁ a₂ => show (slice q₀).r a₁ a₂ by rw [htop, SymCong.top_r]; trivial⟩
  have hUuniv : U = Set.univ := by
    by_contra hUneU
    let L : Set ((∀ j : Fin n, β (i₀.succAbove j)) × (β i₀ × β i₀)) :=
      {p | θ.r (i₀.insertNth p.2.1 p.1) (i₀.insertNth p.2.2 p.1)}
    have hLsub : IsSubalg (Q.prod ((F i₀).prod (F i₀))) L := fun hr x hx => by
      rw [SymAlg.prod_op]
      change θ.r (i₀.insertNth ((F i₀).op _ hr fun l => (x l).2.1) (Q.op _ hr (Prod.fst ∘ x)))
        (i₀.insertNth ((F i₀).op _ hr fun l => (x l).2.2) (Q.op _ hr (Prod.fst ∘ x)))
      rw [insertNth_pi_op, insertNth_pi_op]
      exact θ.op_rel hr (fun l => i₀.insertNth (x l).2.1 (x l).1)
        (fun l => i₀.insertNth (x l).2.2 (x l).1) hx
    have hcenter : {q | ∀ p : β i₀ × β i₀, (q, p) ∈ L} = U := Set.ext fun _ => by simp [L, U]
    have habs : IsAbsorbing Q 3 U := hcenter ▸ left_center_ternary_absorbing_of_no_binabs
      ((hF i₀).prod (hF i₀)).isBinAbsFree hLsub (fun _ => ⟨(u₀ i₀, u₀ i₀), θ.refl _⟩)
    exact IsAbsFree23.pi (fun j => hF (i₀.succAbove j)) 3 (Or.inr rfl) U hUne hUneU habs
  exact fun a₁ a₂ q => (show q ∈ U by rw [hUuniv]; trivial) a₁ a₂

private theorem cong_pi_simple_restrict_pair {m : ℕ} {β : Fin (m + 2) → Type v}
    [∀ i, Finite (β i)] {F : ∀ i, SymAlg (β i)}
    (hF : ∀ i, IsAbsFree23 (F i)) (pick : ∀ i, β i) (θ : SymCong (SymAlg.pi F))
    (hMsub : IsSubalg ((SymAlg.pi fun j : Fin (m + 1) => F j.succ).prod θ.quotAlg)
      {p | ∃ a : β 0, θ.mkHom.toFun (Fin.cons a p.1) = p.2})
    (hMdir : IsSubdirect {p : (∀ j : Fin (m + 1), β j.succ) × Quotient θ.toSetoid |
      ∃ a : β 0, θ.mkHom.toFun (Fin.cons a p.1) = p.2}) {K : Set (Fin (m + 1))}
    (hK : ∀ u v, (linkedCongL hMsub hMdir).r u v ↔ ∀ j ∈ K, u j = v j)
    {j₀ : Fin (m + 1)} (hj₀ : j₀ ∉ K) (b₁ b₂ : β j₀.succ) :
    let q₀ : ∀ j : Fin (m + 1), β j.succ := fun j => pick j.succ
    ∃ a₂ : β 0, θ.r (Fin.cons a₂ (Function.update q₀ j₀ b₂))
      (Fin.cons (pick 0) (Function.update q₀ j₀ b₁)) := by
  classical
  intro q₀
  let FQ : ∀ j : Fin (m + 1), SymAlg (β j.succ) := fun j => F j.succ
  let Q := SymAlg.pi FQ
  let M : Set ((∀ j : Fin (m + 1), β j.succ) × Quotient θ.toSetoid) :=
    {p | ∃ a : β 0, θ.mkHom.toFun (Fin.cons a p.1) = p.2}
  let γ := linkedCongL hMsub hMdir
  have hQ₀sub : IsSubalg Q {q | γ.r q q₀} := fun hr x hx =>
    Q.op_idem hr q₀ ▸ γ.op_rel hr x (fun _ => q₀) hx
  have hC₀sub : IsSubalg θ.quotAlg {c | ∃ q, γ.r q q₀ ∧ (q, c) ∈ M} := fun hr x hx => by
    choose q hq hMx using hx
    refine ⟨Q.op _ hr q, IsSubalg.op_mem hQ₀sub hr q hq, ?_⟩
    exact IsSubalg.op_mem hMsub hr (fun l => (q l, x l)) hMx
  let φQ : SymHom (SymAlg.pi fun j : {j // j ∉ K} => FQ j.val) hQ₀sub.subtypeAlg :=
    { toFun := fun y => ⟨fun j => if h : j ∈ K then q₀ j else y ⟨j, h⟩,
        (hK _ _).2 fun j hj => by simp [hj]⟩
      map_op := fun {_} hr _ => Subtype.ext <| funext fun j => by
        rw [IsSubalg.subtypeAlg_op_val, SymAlg.pi_op]
        by_cases hj : j ∈ K <;> simp [hj, (FQ j).op_idem, SymAlg.pi_op] }
  have hQ₀_abs : IsAbsFree23 hQ₀sub.subtypeAlg :=
    (IsAbsFree23.pi fun j : {j // j ∉ K} => hF j.val.succ).of_surj φQ fun ⟨q, hq⟩ =>
      ⟨fun j => q j.val, Subtype.ext <| funext fun j => by
        by_cases hj : j ∈ K
        · simpa [φQ, hj] using ((hK q q₀).1 hq j hj).symm
        · simp [φQ, hj]⟩
  have : Finite (Quotient θ.toSetoid) := Finite.of_surjective θ.mkHom.toFun θ.mkHom_surjective
  let φC : SymHom ((F 0).prod hQ₀sub.subtypeAlg) hC₀sub.subtypeAlg :=
    { toFun := fun p => ⟨θ.mkHom.toFun (Fin.cons p.1 p.2.val), p.2.val, p.2.property, ⟨p.1, rfl⟩⟩
      map_op := fun {_} hr x => Subtype.ext <| by
        rw [SymAlg.prod_op]
        change θ.mkHom.toFun (Fin.cons ((F 0).op _ hr (Prod.fst ∘ x))
          (hQ₀sub.subtypeAlg.op _ hr (Prod.snd ∘ x)).val) = (hC₀sub.subtypeAlg.op _ hr _).val
        rw [IsSubalg.subtypeAlg_op_val, IsSubalg.subtypeAlg_op_val,
          show (Subtype.val ∘ Prod.snd ∘ x) = fun l => (x l).2.val from rfl,
          fin_cons_pi_op (F := F) hr (Prod.fst ∘ x) fun l => (x l).2.val]
        exact θ.mkHom.map_op hr fun l => Fin.cons (x l).1 (x l).2.val }
  have hC₀_abs : IsAbsFree23 hC₀sub.subtypeAlg := ((hF 0).prod hQ₀_abs).of_surj φC
    fun ⟨_, q, hq, hMq⟩ => let ⟨a, ha⟩ := hMq; ⟨(a, ⟨q, hq⟩), Subtype.ext ha⟩
  let M₀ : Set ({q // γ.r q q₀} × {c // ∃ q, γ.r q q₀ ∧ (q, c) ∈ M}) := {p | (p.1.val, p.2.val) ∈ M}
  have hM₀sub : IsSubalg (hQ₀sub.subtypeAlg.prod hC₀sub.subtypeAlg) M₀ := fun hr x hx => by
    rw [SymAlg.prod_op]
    change ((hQ₀sub.subtypeAlg.op _ hr (Prod.fst ∘ x)).val,
      (hC₀sub.subtypeAlg.op _ hr (Prod.snd ∘ x)).val) ∈ M
    rw [IsSubalg.subtypeAlg_op_val, IsSubalg.subtypeAlg_op_val]
    exact IsSubalg.op_mem hMsub hr (fun l => ((x l).1.val, (x l).2.val)) hx
  have hM₀dir : IsSubdirect M₀ :=
    ⟨fun q => ⟨⟨θ.mkHom.toFun (Fin.cons (pick 0) q.val), q.val, q.property, ⟨pick 0, rfl⟩⟩,
        ⟨pick 0, rfl⟩⟩,
      fun c => let ⟨q, hq, hMq⟩ := c.property; ⟨⟨q, hq⟩, hMq⟩⟩
  have hstay : ∀ k (a b : {q // γ.r q q₀}),
      (a.val, b.val) ∈ relPow (SetRel.comp M (SetRel.inv M)) k →
        (a, b) ∈ relPow (SetRel.comp M₀ (SetRel.inv M₀)) k := fun k => by
    induction k with
    | zero => exact fun _ _ hab => Subtype.ext hab
    | succ k ih =>
      rintro a _ ⟨mid, hmid, c, hc1, hc2⟩
      have hm : γ.r mid q₀ :=
        γ.trans (γ.symm ((linkedCongL_r hMsub hMdir _ _).2 ⟨k, hmid⟩)) a.property
      exact ⟨⟨mid, hm⟩, ih a ⟨mid, hm⟩ hmid, ⟨c, mid, hm, hc1⟩, hc1, hc2⟩
  have hM₀link : IsLinked M₀ := (linkedCongL_top_iff_isLinked hM₀sub hM₀dir).1 <|
    by ext q₁ q₂; exact ⟨fun _ => trivial, fun _ =>
      let ⟨d, hd⟩ :=
        (linkedCongL_r hMsub hMdir _ _).1 (γ.trans q₁.property (γ.symm q₂.property))
      (linkedCongL_r hM₀sub hM₀dir _ _).2 ⟨d, hstay d q₁ q₂ hd⟩⟩
  have hM₀U := subdirect_linked_eq_univ hQ₀_abs hC₀_abs hM₀sub hM₀dir hM₀link
  have hupd : ∀ b, γ.r (Function.update q₀ j₀ b) q₀ := fun b =>
    (hK _ _).2 fun j hj => by simp [show j ≠ j₀ from fun h => hj₀ (h ▸ hj)]
  have hmem : (⟨Function.update q₀ j₀ b₂, hupd b₂⟩,
      ⟨θ.mkHom.toFun (Fin.cons (pick 0) (Function.update q₀ j₀ b₁)),
        _, hupd b₁, ⟨pick 0, rfl⟩⟩) ∈ M₀ := by rw [hM₀U]; trivial
  obtain ⟨a₂, ha₂⟩ := hmem
  exact ⟨a₂, θ.mkHom_eq_iff.1 ha₂⟩

private theorem cong_pi_simple_two_coord_false {m : ℕ} {β : Fin (m + 2) → Type v}
    [∀ i, Finite (β i)] {F : ∀ i, SymAlg (β i)}
    (hF : ∀ i, IsAbsFree23 (F i)) (hFsimp : ∀ i, SymCong.IsSimple (F i))
    (pick : ∀ i, β i) (θ : SymCong (SymAlg.pi F))
    (hcanc : ∀ (i₀ : Fin (m + 2)) (u v : ∀ i, β i), (∀ i ≠ i₀, u i = v i) → θ.r u v → u i₀ = v i₀)
    (j₀ : Fin (m + 1)) {a₂ : β 0} {b₁ b₂ : β j₀.succ} (hbne : b₁ ≠ b₂)
    (hpair : θ.r (Fin.cons a₂ (Function.update (fun j : Fin (m + 1) => pick j.succ) j₀ b₂))
      (Fin.cons (pick 0)
        (Function.update (fun j : Fin (m + 1) => pick j.succ) j₀ b₁))) : False := by
  classical
  let q₀ : ∀ j : Fin (m + 1), β j.succ := fun j => pick j.succ
  let ψ : SymHom ((F 0).prod (F j₀.succ)) (SymAlg.pi F) :=
    { toFun := fun p => Fin.cons p.1 (Function.update q₀ j₀ p.2)
      map_op := fun {_} hr x => funext <| Fin.cases (by simp [SymAlg.prod_op, SymAlg.pi_op]; rfl)
        fun j => by
          rw [SymAlg.prod_op, SymAlg.pi_op]
          by_cases hj : j = j₀
          · subst hj; simp [Function.comp_def]
          · simp only [Fin.cons_succ, Function.update_of_ne hj, Function.comp_apply]
            exact ((F j.succ).op_idem hr (q₀ j)).symm }
  let θ₂ : SymCong ((F 0).prod (F j₀.succ)) := SymCong.comap ψ θ
  have hno_j₀ : ¬ θ₂.r (pick 0, b₁) (pick 0, b₂) := fun h => hbne <| by
    have heq := hcanc j₀.succ (ψ.toFun (pick 0, b₁)) (ψ.toFun (pick 0, b₂))
      (Fin.cases (fun _ => rfl) fun j hi => by
        simp [ψ, show j ≠ j₀ from fun h' => hi (congrArg Fin.succ h')]) h
    simpa [ψ] using heq
  obtain ⟨a₁', a₂', hane⟩ := (hFsimp 0).1
  have hno_0 : ¬ θ₂.r (a₁', b₁) (a₂', b₁) := fun h => hane <| by
    have heq := hcanc 0 (ψ.toFun (a₁', b₁)) (ψ.toFun (a₂', b₁))
      (fun i hi => by obtain ⟨_, rfl⟩ := Fin.exists_succ_eq.2 hi; rfl) h
    simpa [ψ] using heq
  rcases cong_prod_simple_eq_proj (hF 0) (hFsimp 0) (hF j₀.succ) (hFsimp j₀.succ) θ₂ with
    hbot | htop | hproj1 | hproj2
  · have h : θ₂.r (a₂, b₂) (pick 0, b₁) := hpair
    rw [hbot, SymCong.bot_r] at h
    exact hbne (congrArg Prod.snd h).symm
  · exact hno_j₀ (by rw [htop, SymCong.top_r]; trivial)
  · exact hno_j₀ ((hproj1 _ _).2 rfl)
  · exact hno_0 ((hproj2 _ _).2 rfl)

private theorem cong_pi_simple_fin_eq_proj : ∀ (m : ℕ) {β : Fin m → Type v}
    [∀ i, Finite (β i)] {F : ∀ i, SymAlg (β i)},
    (∀ i, IsAbsFree23 (F i)) → (∀ i, SymCong.IsSimple (F i)) →
    ∀ θ : SymCong (SymAlg.pi F),
      ∃ K : Set (Fin m), ∀ u v : ∀ i, β i, θ.r u v ↔ ∀ i ∈ K, u i = v i
  | 0, _, _, _, _, _, θ => ⟨∅, fun u v => by
      obtain rfl : u = v := funext fun i => Fin.elim0 i
      exact ⟨fun _ _ h => h.elim, fun _ => θ.refl _⟩⟩
  | n + 1, β, _, F, hF, hFsimp, θ => by
    classical
    let pick : ∀ i : Fin (n + 1), β i := fun i => (hFsimp i).1.exists_pair_ne.choose
    by_cases hign : ∃ (i₀ : Fin (n + 1)) (u v : ∀ i, β i),
        (∀ i ≠ i₀, u i = v i) ∧ u i₀ ≠ v i₀ ∧ θ.r u v
    · obtain ⟨i₀, u₀, v₀, hagree, hne, hθuv⟩ := hign
      have hAll := cong_pi_simple_ignore_of_fiber hF hFsimp θ i₀ hagree hne hθuv
      let insHom : SymHom (SymAlg.pi fun j : Fin n => F (i₀.succAbove j)) (SymAlg.pi F) :=
        { toFun := fun q => i₀.insertNth (pick i₀) q
          map_op := fun {_} hr x =>
            by have h := insertNth_pi_op (F := F) i₀ hr (fun _ => pick i₀) x
               rwa [(F i₀).op_idem] at h }
      obtain ⟨K', hK'⟩ := cong_pi_simple_fin_eq_proj n (fun j => hF (i₀.succAbove j))
        (fun j => hFsimp (i₀.succAbove j)) (SymCong.comap insHom θ)
      refine ⟨i₀.succAbove '' K', fun u v => ?_⟩
      have halign : ∀ w : ∀ i, β i, θ.r w (insHom.toFun (i₀.removeNth w)) := fun w => by
        conv_lhs => rw [← i₀.insertNth_self_removeNth w]
        exact hAll (w i₀) (pick i₀) (i₀.removeNth w)
      have hiff : θ.r u v ↔ (SymCong.comap insHom θ).r (i₀.removeNth u) (i₀.removeNth v) :=
        ⟨fun h => θ.trans (θ.symm (halign u)) (θ.trans h (halign v)),
          fun h => θ.trans (halign u) (θ.trans h (θ.symm (halign v)))⟩
      rw [hiff, hK', Set.forall_mem_image]; rfl
    · have hcanc : ∀ (i₀ : Fin (n + 1)) (u v : ∀ i, β i),
          (∀ i ≠ i₀, u i = v i) → θ.r u v → u i₀ = v i₀ := fun i₀ u v ha huv =>
        by_contra fun hne => hign ⟨i₀, u, v, ha, hne, huv⟩
      cases n with
      | zero =>
        exact ⟨Set.univ, fun u v => ⟨fun huv i _ =>
          hcanc i u v (fun j hj => (hj (Fin.ext (by omega))).elim) huv,
          fun h => (funext fun i => h i trivial : u = v) ▸ θ.refl u⟩⟩
      | succ m =>
        let Q := SymAlg.pi fun j : Fin (m + 1) => F j.succ
        let M : Set ((∀ j : Fin (m + 1), β j.succ) × Quotient θ.toSetoid) :=
          {p | ∃ a : β 0, θ.mkHom.toFun (Fin.cons a p.1) = p.2}
        have hMsub : IsSubalg (Q.prod θ.quotAlg) M := fun {r} hr x hx => by
          choose a ha using hx
          refine ⟨(F 0).op r hr a, ?_⟩
          dsimp only [SymAlg.prod_op]
          rw [fin_cons_pi_op hr a (Prod.fst ∘ x), θ.mkHom.map_op hr]
          exact congrArg (θ.quotAlg.op r hr) (funext ha)
        have hMdir : IsSubdirect M :=
          ⟨fun q => ⟨θ.mkHom.toFun (Fin.cons (pick 0) q), pick 0, rfl⟩,
            fun c => let ⟨u, hu⟩ := θ.mkHom_surjective c
              ⟨Fin.tail u, u 0, (Fin.cons_self_tail u).symm ▸ hu⟩⟩
        obtain ⟨K, hK⟩ := cong_pi_simple_fin_eq_proj (m + 1) (fun j => hF j.succ)
          (fun j => hFsimp j.succ) (linkedCongL hMsub hMdir)
        by_cases hKU : K = Set.univ
        · refine ⟨Set.univ, fun u v => ⟨fun huv i _ => ?_,
            fun h => (funext fun i => h i trivial : u = v) ▸ θ.refl u⟩⟩
          have hq := θ.mkHom_eq_iff.2 huv
          have hγ : (linkedCongL hMsub hMdir).r (Fin.tail u) (Fin.tail v) :=
            (linkedCongL_r hMsub hMdir _ _).2 ⟨1, Fin.tail u, rfl, θ.mkHom.toFun u,
              ⟨u 0, by rw [Fin.cons_self_tail]⟩,
              ⟨v 0, by dsimp; rw [Fin.cons_self_tail]; exact hq.symm⟩⟩
          have htail : ∀ j : Fin (m + 1), u j.succ = v j.succ :=
            fun j => (hK _ _).1 hγ j (by rw [hKU]; trivial)
          exact Fin.cases (hcanc 0 u v (fun j hj => by
            obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj; exact htail k) huv) htail i
        · obtain ⟨j₀, hj₀⟩ := Set.nonempty_compl.2 hKU
          obtain ⟨b₁, b₂, hbne⟩ := (hFsimp j₀.succ).1
          obtain ⟨a₂, hpair⟩ :=
            cong_pi_simple_restrict_pair hF pick θ hMsub hMdir hK hj₀ b₁ b₂
          exact (cong_pi_simple_two_coord_false hF hFsimp pick θ hcanc j₀ hbne hpair).elim

/-- **Absence of skew congruences on finite products of simple `IsAbsFree23` algebras:** every
congruence `θ` on `SymAlg.pi F` (for a finite family of finite simple `IsAbsFree23` algebras `F`) is
coordinate-wise equality on some subset `K : Set ι`. -/
theorem cong_pi_simple_eq_proj {ι : Type u} [Finite ι] {β : ι → Type v}
    [∀ i, Finite (β i)] {F : ∀ i, SymAlg (β i)}
    (hF : ∀ i, IsAbsFree23 (F i)) (hFsimp : ∀ i, SymCong.IsSimple (F i))
    (θ : SymCong (SymAlg.pi F)) :
    ∃ K : Set ι, ∀ u v : ∀ i, β i, θ.r u v ↔ ∀ i ∈ K, u i = v i := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let φ : SymHom (SymAlg.pi fun k => F (e k)) (SymAlg.pi F) :=
    { toFun := Equiv.piCongrLeft β e
      map_op := fun {_} hr x => funext fun i => by
        obtain ⟨k, rfl⟩ := e.surjective i
        simp only [Equiv.piCongrLeft_apply_apply, SymAlg.pi_op]
        exact congrArg ((F (e k)).op _ hr)
          (funext fun j => (Equiv.piCongrLeft_apply_apply β e (x j) k).symm) }
  obtain ⟨K', hK'⟩ := cong_pi_simple_fin_eq_proj (Fintype.card ι) (fun k => hF (e k))
    (fun k => hFsimp (e k)) (SymCong.comap φ θ)
  refine ⟨e '' K', fun u v => ?_⟩
  have hinv : ∀ w : ∀ i, β i, φ.toFun (fun k => w (e k)) = w := fun w => funext fun i => by
    obtain ⟨k, rfl⟩ := e.surjective i
    exact Equiv.piCongrLeft_apply_apply β e (fun k' => w (e k')) k
  have hiff : θ.r u v ↔ (SymCong.comap φ θ).r (fun k => u (e k)) (fun k => v (e k)) := by
    rw [SymCong.comap_r, hinv u, hinv v]
  rw [hiff, hK', Set.forall_mem_image]

/-! ### Subdirect decomposition and 2-projection characterization -/

private theorem subdirect_pi_compl_eq_univ {α : Type u} {ι : Type v} {β : ι → Type w}
    [Finite α] [Finite ι] [∀ i, Finite (β i)] {A : SymAlg α} {F : ∀ i, SymAlg (β i)}
    (hA : IsAbsFree23 A) (hF : ∀ i, IsAbsFree23 (F i)) (z₀ : ∀ i, β i)
    {R : Set (α × ∀ i, β i)} (hR : IsSubalg (A.prod (SymAlg.pi F)) R) (hSub : IsSubdirect R)
    {K : Set ι} (hK : ∀ u v, (linkedCongR hR hSub).r u v ↔ ∀ i ∈ K, u i = v i) :
    ∀ (a : α) (y : ∀ j : {i : ι // i ∉ K}, β j.val),
      ∃ z : ∀ i, β i, (a, z) ∈ R ∧ ∀ j : {i : ι // i ∉ K}, z j.val = y j := by
  classical
  let proj : (∀ i, β i) → ∀ j : {i : ι // i ∉ K}, β j.val := fun z j => z j.val
  let R' : Set (α × ∀ j : {i : ι // i ∉ K}, β j.val) := {p | ∃ z, (p.1, z) ∈ R ∧ proj z = p.2}
  have hR'sub : IsSubalg (A.prod (SymAlg.pi fun j : {i : ι // i ∉ K} => F j.val)) R' :=
    fun hr x hx => by
      choose z hz hproj using hx
      refine ⟨(SymAlg.pi F).op _ hr z,
        by simpa [SymAlg.prod_op, Function.comp_def] using
          hR.op_mem hr (fun l => ((x l).1, z l)) hz,
        funext fun j => by
          simp only [proj, SymAlg.prod_op, SymAlg.pi_op]
          exact congrArg ((F j.val).op _ hr) (funext fun l => congrFun (hproj l) j)⟩
  have hlift : ∀ y : ∀ j : {i : ι // i ∉ K}, β j.val,
      proj (fun i => if h : i ∈ K then z₀ i else y ⟨i, h⟩) = y :=
    fun y => funext fun j => by simp [proj, j.property]
  have hR'dir : IsSubdirect R' :=
    ⟨fun a => let ⟨z, hz⟩ := hSub.1 a; ⟨proj z, z, hz, rfl⟩,
      fun y => let ⟨a, ha⟩ := hSub.2 (fun i => if h : i ∈ K then z₀ i else y ⟨i, h⟩)
        ⟨a, _, ha, hlift y⟩⟩
  have hprojPow : ∀ k (w₁ w₂ : ∀ i, β i),
      (w₁, w₂) ∈ relPow (SetRel.comp (SetRel.inv R) R) k →
        (proj w₁, proj w₂) ∈ relPow (SetRel.comp (SetRel.inv R') R') k := fun k => by
    induction k with
    | zero => exact fun _ _ h => congrArg proj h
    | succ k ih =>
      exact fun w₁ w₂ ⟨mid, hmid, a, ha1, ha2⟩ =>
        ⟨proj mid, ih w₁ mid hmid, a, ⟨mid, ha1, rfl⟩, ⟨w₂, ha2, rfl⟩⟩
  have hRtop : ∀ y₁ y₂, (linkedCongR hR'sub hR'dir).r y₁ y₂ := fun y₁ y₂ => by
    let z₁ : ∀ i, β i := fun i => if h : i ∈ K then z₀ i else y₁ ⟨i, h⟩
    let z₂ : ∀ i, β i := fun i => if h : i ∈ K then z₀ i else y₂ ⟨i, h⟩
    obtain ⟨d, hd⟩ :=
      (linkedCongR_r hR hSub z₁ z₂).1 ((hK z₁ z₂).2 fun i hi => by simp [z₁, z₂, hi])
    exact (linkedCongR_r hR'sub hR'dir y₁ y₂).2
      ⟨d, hlift y₁ ▸ hlift y₂ ▸ hprojPow d z₁ z₂ hd⟩
  have hlink : IsLinked R' := (linkedCongL_top_iff_isLinked hR'sub hR'dir).1 <|
    by ext a₁ a₂; exact ⟨fun _ => trivial, fun _ =>
      let ⟨y₁, hy₁⟩ := hR'dir.1 a₁; let ⟨y₂, hy₂⟩ := hR'dir.1 a₂
      (linkedCongL_iff_linkedCongR hR'sub hR'dir hy₁ hy₂).2 (hRtop y₁ y₂)⟩
  have hU := subdirect_linked_eq_univ hA (IsAbsFree23.pi fun j => hF j.val) hR'sub hR'dir hlink
  intro a y
  obtain ⟨z, hz, hp⟩ : (a, y) ∈ R' := by rw [hU]; trivial
  exact ⟨z, hz, congrFun hp⟩

/-- **Decomposition of subdirect relations into finite products of simple `IsAbsFree23` algebras:**
if `A` is `IsAbsFree23`, each `F i` is simple `IsAbsFree23`, and `R ⊆ α × ∏ i, β i` is a subdirect
subalgebra, then there exist a subset `K : Set ι` and surjective homomorphisms `ψ i : A → F i` for
`i ∈ K` such that `(a, z) ∈ R ↔ ∀ i (hi : i ∈ K), z i = ψ i a`. -/
theorem subdirect_alg_pi_simple_decomp {α : Type u} {ι : Type v} {β : ι → Type w}
    [Finite α] [Finite ι] [∀ i, Finite (β i)]
    {A : SymAlg α} {F : ∀ i, SymAlg (β i)}
    (hA : IsAbsFree23 A) (hF : ∀ i, IsAbsFree23 (F i)) (hFsimp : ∀ i, SymCong.IsSimple (F i))
    {R : Set (α × ∀ i, β i)} (hR : IsSubalg (A.prod (SymAlg.pi F)) R) (hSub : IsSubdirect R) :
    ∃ (K : Set ι) (ψ : ∀ i, i ∈ K → SymHom A (F i)),
      (∀ i (hi : i ∈ K), Function.Surjective (ψ i hi).toFun) ∧
      ∀ (a : α) (z : ∀ i, β i), (a, z) ∈ R ↔ ∀ i (hi : i ∈ K), z i = (ψ i hi).toFun a := by
  classical
  let z₀ : ∀ i, β i := fun i => (hFsimp i).1.exists_pair_ne.choose
  obtain ⟨K, hK⟩ := cong_pi_simple_eq_proj hF hFsimp (linkedCongR hR hSub)
  have hfun : ∀ i ∈ K, ∀ a z₁ z₂, (a, z₁) ∈ R → (a, z₂) ∈ R → z₁ i = z₂ i :=
    fun i hi a z₁ z₂ h₁ h₂ => (hK z₁ z₂).1
      ((linkedCongL_iff_linkedCongR hR hSub h₁ h₂).1 ((linkedCongL hR hSub).refl a)) i hi
  let pickZ : α → ∀ i, β i := fun a => (hSub.1 a).choose
  have hpickR : ∀ a, (a, pickZ a) ∈ R := fun a => (hSub.1 a).choose_spec
  let ψ : ∀ i, i ∈ K → SymHom A (F i) := fun i hi =>
    { toFun := fun a => pickZ a i
      map_op := fun {r} hr x => by
        have hmem := hR.op_mem hr (fun l => (x l, pickZ (x l))) fun l => hpickR (x l)
        rw [SymAlg.prod_op] at hmem
        exact SymAlg.pi_op F hr (pickZ ∘ x) i ▸
          hfun i hi (A.op r hr x) (pickZ (A.op r hr x)) _ (hpickR _) hmem }
  have hψ_surj : ∀ i (hi : i ∈ K), Function.Surjective (ψ i hi).toFun := fun i hi b => by
    obtain ⟨a, ha⟩ := hSub.2 (Function.update z₀ i b)
    exact ⟨a, by simpa [ψ] using hfun i hi a (pickZ a) _ (hpickR a) ha⟩
  have huniv := subdirect_pi_compl_eq_univ hA hF z₀ hR hSub hK
  refine ⟨K, ψ, hψ_surj, fun a z =>
    ⟨fun haz i hi => hfun i hi a z (pickZ a) haz (hpickR a), fun hmatch => ?_⟩⟩
  obtain ⟨z', hz'R, hz'c⟩ := huniv a fun j => z j.val
  have hzEq : z' = z := funext fun i =>
    if hi : i ∈ K then (hfun i hi a z' (pickZ a) hz'R (hpickR a)).trans (hmatch i hi).symm
    else hz'c ⟨i, hi⟩
  exact hzEq ▸ hz'R

private def coordProj2 {ι : Type u} {β : ι → Type v} (Z : Set (∀ i, β i)) (i j : ι) :
    Set (β i × β j) :=
  {p | ∃ w ∈ Z, w i = p.1 ∧ w j = p.2}

private theorem isSubalg_coordProj2 {ι : Type u} {β : ι → Type v} {F : ∀ i, SymAlg (β i)}
    {Z : Set (∀ i, β i)} (hZ : IsSubalg (SymAlg.pi F) Z) (i j : ι) :
    IsSubalg ((F i).prod (F j)) (coordProj2 Z i j) := fun {r} hr x hx => by
  choose w hw hwi hwj using hx
  exact ⟨(SymAlg.pi F).op r hr w, hZ.op_mem hr w hw,
    by simp only [SymAlg.prod_op, SymAlg.pi_op]; exact congrArg ((F i).op r hr) (funext hwi),
    by simp only [SymAlg.prod_op, SymAlg.pi_op]; exact congrArg ((F j).op r hr) (funext hwj)⟩

private theorem isSubdirect_coordProj2 {ι : Type u} {β : ι → Type v} {Z : Set (∀ i, β i)}
    (hSub : ∀ i b, ∃ z ∈ Z, z i = b) (i j : ι) : IsSubdirect (coordProj2 Z i j) :=
  ⟨fun b => let ⟨w, hw, hwi⟩ := hSub i b; ⟨w j, w, hw, hwi, rfl⟩,
    fun b => let ⟨w, hw, hwj⟩ := hSub j b; ⟨w i, w, hw, rfl, hwj⟩⟩

private theorem indep_finset_proj_surj {ι : Type u} {β : ι → Type v}
    [∀ i, Finite (β i)] {F : ∀ i, SymAlg (β i)}
    (hF : ∀ i, IsAbsFree23 (F i)) (hFsimp : ∀ i, SymCong.IsSimple (F i))
    {Z : Set (∀ i, β i)} (hZ : IsSubalg (SymAlg.pi F) Z) (hZne : Z.Nonempty)
    (hSub : ∀ i b, ∃ z ∈ Z, z i = b) (T : Finset ι)
    (hind : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → coordProj2 Z i j = Set.univ)
    (y : ∀ i : ↥T, β i.val) : ∃ w ∈ Z, ∀ i : ↥T, w i.val = y i := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨hZne.some, hZne.some_mem, fun i => (Finset.notMem_empty i.val i.property).elim⟩
  | @insert a T' haT' ih =>
    have hind' : ∀ i ∈ T', ∀ j ∈ T', i ≠ j → coordProj2 Z i j = Set.univ := fun i hi j hj =>
      hind i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    let R : Set (β a × ∀ i : ↥T', β i.val) := {p | ∃ w ∈ Z, w a = p.1 ∧ ∀ i : ↥T', w i.val = p.2 i}
    have hRsub : IsSubalg ((F a).prod (SymAlg.pi fun i : ↥T' => F i.val)) R := fun {r} hr x hx => by
      choose w hw hwa hwT using hx
      exact ⟨(SymAlg.pi F).op r hr w, hZ.op_mem hr w hw,
        by simp only [SymAlg.prod_op, SymAlg.pi_op]; exact congrArg ((F a).op r hr) (funext hwa),
        fun i => by
          simp only [SymAlg.prod_op, SymAlg.pi_op]
          exact congrArg ((F i.val).op r hr) (funext fun l => hwT l i)⟩
    have hRdir : IsSubdirect R :=
      ⟨fun b => let ⟨w, hw, hwa⟩ := hSub a b; ⟨fun i => w i.val, w, hw, hwa, fun _ => rfl⟩,
        fun y' => let ⟨w, hw, hwy⟩ := ih hind' y'; ⟨w a, w, hw, rfl, hwy⟩⟩
    obtain ⟨K, ψ, _, hRiff⟩ := subdirect_alg_pi_simple_decomp (hF a)
      (fun i : ↥T' => hF i.val) (fun i : ↥T' => hFsimp i.val) hRsub hRdir
    have hKno : ∀ j : ↥T', j ∉ K := fun j hjK => by
      have hU := hind a (Finset.mem_insert_self a T') j.val (Finset.mem_insert_of_mem j.property)
        fun h => haT' (h ▸ j.property)
      obtain ⟨b₀, _, _⟩ := (hFsimp a).1
      obtain ⟨c₁, c₂, hcne⟩ := (hFsimp j.val).1
      obtain ⟨w₁, hw₁, hw₁a, hw₁j⟩ : (b₀, c₁) ∈ coordProj2 Z a j.val := by rw [hU]; trivial
      obtain ⟨w₂, hw₂, hw₂a, hw₂j⟩ : (b₀, c₂) ∈ coordProj2 Z a j.val := by rw [hU]; trivial
      have hc1 := hw₁j.symm.trans ((hRiff b₀ _).1 ⟨w₁, hw₁, hw₁a, fun _ => rfl⟩ j hjK)
      have hc2 := hw₂j.symm.trans ((hRiff b₀ _).1 ⟨w₂, hw₂, hw₂a, fun _ => rfl⟩ j hjK)
      exact hcne (hc1.trans hc2.symm)
    obtain ⟨w, hw, hwa, hwT'⟩ := (hRiff (y ⟨a, Finset.mem_insert_self a T'⟩)
      fun i : ↥T' => y ⟨i.val, Finset.mem_insert_of_mem i.property⟩).2 fun j hj => (hKno j hj).elim
    refine ⟨w, hw, fun ⟨iv, hiv⟩ => ?_⟩
    by_cases h : iv = a
    · subst h; exact hwa
    · exact hwT' ⟨iv, (Finset.mem_insert.1 hiv).resolve_left h⟩

/-- **Independent-coordinate projection basis for subdirect products of simple `IsAbsFree23`
algebras:** every nonempty subdirect subalgebra `Z ⊆ ∏ i, β i` ([Burris and Sankappanavar,
Chapter II, Section 8][BurrisSankappanavar1981]) of a finite family of finite simple `IsAbsFree23`
algebras admits a coordinate subset `S : Finset ι` such that restriction `Z → ∏ i : S, β i` is
bijective and every coordinate `i : ι` has a non-universal binary projection with some `j ∈ S`. -/
theorem exists_subdirect_pi_simple_basis {ι : Type u} [Finite ι] {β : ι → Type v}
    [∀ i, Finite (β i)] {F : ∀ i, SymAlg (β i)}
    (hF : ∀ i, IsAbsFree23 (F i)) (hFsimp : ∀ i, SymCong.IsSimple (F i))
    {Z : Set (∀ i, β i)} (hZ : IsSubalg (SymAlg.pi F) Z) (hZne : Z.Nonempty)
    (hSub : ∀ (i : ι) (b : β i), ∃ z ∈ Z, z i = b) :
    ∃ S : Finset ι,
      Function.Bijective (fun (w : Z) (i : ↥S) => w.val i.val) ∧
      ∀ i : ι, ∃ j ∈ S, {p : β i × β j | ∃ w ∈ Z, w i = p.1 ∧ w j = p.2} ≠ Set.univ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let Indep : Finset (Finset ι) :=
    Finset.univ.filter fun T => ∀ i ∈ T, ∀ j ∈ T, i ≠ j → coordProj2 Z i j = Set.univ
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image Indep Finset.card ⟨∅, by simp [Indep]⟩
  have hSind := (Finset.mem_filter.1 hSmem).2
  have hScov : ∀ i : ι, ∃ j ∈ S, coordProj2 Z i j ≠ Set.univ := fun i => by
    by_cases hiS : i ∈ S
    · refine ⟨i, hiS, fun hU => ?_⟩
      obtain ⟨b₁, b₂, hne⟩ := (hFsimp i).1
      obtain ⟨_, _, h1, h2⟩ : (b₁, b₂) ∈ coordProj2 Z i i := by rw [hU]; trivial
      exact hne (h1.symm.trans h2)
    · by_contra hno
      push Not at hno
      have hIns : insert i S ∈ Indep :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx y hy hxy => by
        rcases Finset.mem_insert.1 hx with rfl | hxS <;>
          rcases Finset.mem_insert.1 hy with rfl | hyS
        · exact (hxy rfl).elim
        · exact hno y hyS
        · refine Set.eq_univ_of_forall fun ⟨bx, bi⟩ => ?_
          obtain ⟨w, hw, h1, h2⟩ : (bi, bx) ∈ coordProj2 Z y x := by rw [hno x hxS]; trivial
          exact ⟨w, hw, h2, h1⟩
        · exact hSind x hxS y hyS hxy⟩
      have hcard := hSmax (insert i S) hIns
      rw [Finset.card_insert_of_notMem hiS] at hcard; omega
  refine ⟨S, ⟨fun w₁ w₂ hEq => Subtype.ext <| funext fun i => ?_, fun y => ?_⟩, hScov⟩
  · obtain ⟨j, hjS, hneU⟩ := hScov i
    obtain ⟨f, hfBij, hgraph⟩ := (subdirect_simple_simple_eq_univ_or_equiv (hF i) (hFsimp i)
      (hF j) (hFsimp j) (isSubalg_coordProj2 hZ i j) (isSubdirect_coordProj2 hSub i j)).resolve_left
      hneU
    have h1 := (hgraph _ _).1 ⟨w₁.val, w₁.property, rfl, rfl⟩
    have h2 := (hgraph _ _).1 ⟨w₂.val, w₂.property, rfl, rfl⟩
    exact hfBij.1 (h1.trans ((congrFun hEq ⟨j, hjS⟩).trans h2.symm))
  · obtain ⟨w, hw, hwy⟩ := indep_finset_proj_surj hF hFsimp hZ hZne hSub S hSind y
    exact ⟨⟨w, hw⟩, funext hwy⟩

/-- **2-projection characterization of subdirect products of simple `IsAbsFree23` algebras:** a
tuple `z` belongs to a nonempty subdirect subalgebra `Z ⊆ ∏ i, β i` of a finite family of finite
simple `IsAbsFree23` algebras if and only if every pair of its coordinates matches some element of
`Z`. -/
theorem subdirect_pi_simple_mem_iff {ι : Type u} [Finite ι] {β : ι → Type v}
    [∀ i, Finite (β i)] {F : ∀ i, SymAlg (β i)}
    (hF : ∀ i, IsAbsFree23 (F i)) (hFsimp : ∀ i, SymCong.IsSimple (F i))
    {Z : Set (∀ i, β i)} (hZ : IsSubalg (SymAlg.pi F) Z) (hZne : Z.Nonempty)
    (hSub : ∀ (i : ι) (b : β i), ∃ z ∈ Z, z i = b) (z : ∀ i, β i) :
    z ∈ Z ↔ ∀ i j : ι, ∃ w ∈ Z, w i = z i ∧ w j = z j := by
  refine ⟨fun hz _ _ => ⟨z, hz, rfl, rfl⟩, fun hpair => ?_⟩
  obtain ⟨S, hBij, hScov⟩ := exists_subdirect_pi_simple_basis hF hFsimp hZ hZne hSub
  obtain ⟨⟨w, hw⟩, hwEq⟩ := hBij.2 fun i : ↥S => z i.val
  suffices z = w from this.symm ▸ hw
  funext i
  obtain ⟨j, hjS, hneU⟩ := hScov i
  obtain ⟨f, hfBij, hgraph⟩ := (subdirect_simple_simple_eq_univ_or_equiv (hF i) (hFsimp i)
    (hF j) (hFsimp j) (isSubalg_coordProj2 hZ i j) (isSubdirect_coordProj2 hSub i j)).resolve_left
    hneU
  exact hfBij.1 (((hgraph _ _).1 (hpair i j)).trans
    ((congrFun hwEq ⟨j, hjS⟩).symm.trans ((hgraph _ _).1 ⟨w, hw, rfl, rfl⟩).symm))

/-! ### Chinese-remainder surjectivity for maximal congruences -/

/-- **Chinese-remainder surjectivity onto maximal-congruence quotients:** for every finite nonempty
`IsAbsFree23` algebra `A`, the joint quotient map `a ↦ (θ.mkHom a)_θ` onto the product of all
maximal-congruence quotients of `A` is surjective. -/
theorem chinese_remainder_surj {α : Type u} [Finite α] [Nonempty α]
    {A : SymAlg α} (hA : IsAbsFree23 A) :
    Function.Surjective
      (fun (a : α) (θ : {θ : SymCong A // SymCong.IsMaxCong θ}) => θ.val.mkHom.toFun a) := by
  classical
  let M := {θ : SymCong A // SymCong.IsMaxCong θ}
  have : Finite M := Finite.of_injective
    (f := fun θ : M => ({p : α × α | θ.val.r p.1 p.2} : Set (α × α)))
    fun _ _ hEq => Subtype.ext <| by ext x y; exact Set.ext_iff.1 hEq (x, y)
  have : Fintype M := Fintype.ofFinite M
  have hfin : ∀ (s : Finset M) (y : ∀ θ : ↥s, Quotient θ.val.val.toSetoid),
      ∃ a : α, ∀ θ : ↥s, θ.val.val.mkHom.toFun a = y θ := fun s => by
    induction s using Finset.induction with
    | empty => exact fun _ =>
        ⟨Classical.arbitrary α, fun θ => (Finset.notMem_empty θ.val θ.property).elim⟩
    | @insert θ₀ s' hθ₀s' ih =>
      intro y
      let F' : ∀ θ : ↥s', SymAlg (Quotient θ.val.val.toSetoid) := fun θ => θ.val.val.quotAlg
      let R : Set (Quotient θ₀.val.toSetoid × ∀ θ : ↥s', Quotient θ.val.val.toSetoid) :=
        {p | ∃ a : α, θ₀.val.mkHom.toFun a = p.1 ∧ ∀ θ : ↥s', θ.val.val.mkHom.toFun a = p.2 θ}
      have hRsub : IsSubalg (θ₀.val.quotAlg.prod (SymAlg.pi F')) R := fun {r} hr x hx => by
        choose a ha0 ha' using hx
        refine ⟨A.op r hr a, ?_, fun θ => ?_⟩
        · simp only [SymAlg.prod_op, θ₀.val.mkHom.map_op hr a]
          exact congrArg (θ₀.val.quotAlg.op r hr) (funext ha0)
        · simp only [SymAlg.prod_op, SymAlg.pi_op, θ.val.val.mkHom.map_op hr a]
          exact congrArg (θ.val.val.quotAlg.op r hr) (funext fun l => ha' l θ)
      have hRdir : IsSubdirect R :=
        ⟨fun q => let ⟨a, ha⟩ := θ₀.val.mkHom_surjective q
            ⟨fun θ => θ.val.val.mkHom.toFun a, a, ha, fun _ => rfl⟩,
          fun y' => let ⟨a, ha⟩ := ih y'; ⟨θ₀.val.mkHom.toFun a, a, rfl, ha⟩⟩
      obtain ⟨K, ψ, _, hRiff⟩ := subdirect_alg_pi_simple_decomp
        (hA.of_surj θ₀.val.mkHom θ₀.val.mkHom_surjective)
        (fun θ => hA.of_surj θ.val.val.mkHom θ.val.val.mkHom_surjective)
        (fun θ => (SymCong.isSimple_quotAlg_iff_isMaxCong θ.val.val).2 θ.val.property) hRsub hRdir
      have hKno : ∀ θ₁ : ↥s', θ₁ ∉ K := fun θ₁ hθ₁K => by
        have hle : ∀ x z : α, θ₀.val.r x z → θ₁.val.val.r x z := fun x z hxz => by
          have hx1 := (hRiff _ _).1 ⟨x, rfl, fun _ => rfl⟩ θ₁ hθ₁K
          have hz1 := (hRiff _ _).1 ⟨z, rfl, fun _ => rfl⟩ θ₁ hθ₁K
          exact θ₁.val.val.mkHom_eq_iff.1
            (hx1.trans ((congrArg (ψ θ₁ hθ₁K).toFun (θ₀.val.mkHom_eq_iff.2 hxz)).trans hz1.symm))
        exact (θ₀.property.2 θ₁.val.val hle).elim
          (fun hEq => hθ₀s' (Subtype.ext hEq ▸ θ₁.property)) θ₁.val.property.1
      obtain ⟨a, ha0, ha'⟩ := (hRiff (y ⟨θ₀, Finset.mem_insert_self θ₀ s'⟩)
        fun θ : ↥s' => y ⟨θ.val, Finset.mem_insert_of_mem θ.property⟩).2
        fun θ hθ => (hKno θ hθ).elim
      refine ⟨a, fun ⟨θv, hθv⟩ => ?_⟩
      by_cases h : θv = θ₀
      · subst h; exact ha0
      · exact ha' ⟨θv, (Finset.mem_insert.1 hθv).resolve_left h⟩
  intro y
  obtain ⟨a, ha⟩ := hfin Finset.univ fun θ => y θ.val
  exact ⟨a, funext fun θ => ha ⟨θ, Finset.mem_univ θ⟩⟩

end Cslib.Logic.Polymorphism
