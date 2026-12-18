/-
Copyright (c) 2026 Phillipp Schoppmann, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.Hierarchical
public import CslibFrontier.Foundations.Data.Polynomial.BirkhoffInterpolation
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Real-Field Pólya Characterization for Birkhoff Hierarchical Secret Sharing

This module is a real-field intermediate step toward Tassa's finite-field Birkhoff hierarchical
threshold secret-sharing scheme (TCC 2004 / *Journal of Cryptology*, 2007; #10772). It bridges the
real Birkhoff homogeneous-uniqueness step (`Polynomial.Birkhoff.eq_zero_of_polya_no_supported_odd`)
to the algebraic and `MonotoneSpanProgram` core in
`CslibFrontier/Crypto/Protocols/SecretSharing/Hierarchical.lean`.

## Scope

This module proves the general combinatorial Pólya subset/violation lemmas, the field-agnostic
minimal-violation kernel-polynomial rejection step, real Birkhoff matrix nonsingularity, and the
exact `MonotoneSpanProgram` acceptance characterization over `ℝ`. Because Tassa's scheme operates
over a finite prime field `GF(p)`, the results here are intermediate steps (not a registered cited
headline); finite-field prime-threshold determinant bounds and `AccessScheme` / `PMF` privacy
bridges are in
`CslibFrontier.Crypto.Protocols.SecretSharing.Hierarchical.PrimeField`,
and sharing/reconstruction efficiency certificates in
`CslibFrontier.Crypto.Protocols.SecretSharing.Hierarchical.Efficiency`.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.polyaAccessStructure`: monotone
  `AccessStructure Party` of coalitions satisfying `PolyaSatisfied k level`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.singleRowIncidence`: the `m × k` binary
  incidence matrix with a single `true` entry per row at column `level i`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.polyaCondition_singleRowIncidence_iff`:
  equivalence between `Polynomial.Birkhoff.PolyaCondition` on `singleRowIncidence` and
  `PolyaSatisfied`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.noSupportedOdd_singleRowIncidence`:
  monotone levels produce no supported odd sequences.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.polyaSatisfied_comp_equiv`: transfer of
  `PolyaSatisfied k` along an equivalence `α ≃ T`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.det_birkhoffMatrix_ne_zero_real`:
  single-row (`singleRowIncidence`) real Birkhoff matrix nonsingularity under Pólya + no supported
  odd sequences (a step toward #10772, not multi-condition Atkinson–Sharma).
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.det_birkhoffMatrix_ne_zero_real_monotone`:
  real Birkhoff matrix nonsingularity for injective points with monotone levels.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.exists_card_subset_polyaSatisfied`:
  every `PolyaSatisfied k level` coalition contains a size-`k` subset satisfying
  `PolyaSatisfied k level`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.exists_minimal_polya_violation`:
  every Pólya-violating coalition has a minimal violating threshold `r < k` whose prefix
  `S.filter (level · ≤ r)` has exact cardinality `r` and satisfies `PolyaSatisfied r`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.polyaSatisfied_cons_zero`:
  prepending a level-`0` node to a `PolyaSatisfied r` tuple satisfies `PolyaSatisfied (r + 1)`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.not_accepts_birkhoffMSP_of_isUnit_cons_zero`:
  over any field `F`, invertibility of the `(r + 1) × (r + 1)` Birkhoff matrix obtained by
  prepending `(0, 0)` to `S.filter (level · ≤ r)` certifies
  `¬ (birkhoffMSP tailDim pt level).Accepts S`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.accepts_birkhoffMSP_real_of_polya`:
  real-field Pólya sufficiency for `birkhoffMSP` (no positivity required; step toward #10772).
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.accepts_birkhoffMSP_real_iff_polya`:
  real-field `PolyaSatisfied` acceptance characterization for `birkhoffMSP` over positive monotone
  points (step toward #10772).
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffMSP_accessStructure_real_eq_polya`:
  `birkhoffMSP` over positive monotone real points recognizes `polyaAccessStructure` (step toward
  #10772).

## References

Plain-prose references (no primary-source section or theorem locators verified directly; not
registered as a cited headline):

* K. Atkinson and A. Sharma, *A partial characterization of poised Hermite–Birkhoff interpolation
  problems*, 1969.
* T. Tassa, *Hierarchical Threshold Secret Sharing*, TCC 2004 / *Journal of Cryptology*, 2007.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Hierarchical

open Cslib.Circuits Polynomial Polynomial.Birkhoff
open scoped Matrix

/-! ### Pólya access structure and single-row incidence matrices -/

/-- The monotone access structure of coalitions satisfying the Pólya condition
`PolyaSatisfied k level`. -/
@[expose] def polyaAccessStructure {Party : Type*} (k : ℕ) (level : Party → ℕ) :
    AccessStructure Party where
  authorized := PolyaSatisfied k level
  mono _ _ hst h r hr := (h r hr).trans (Finset.card_le_card (Finset.filter_subset_filter _ hst))

@[simp]
theorem polyaAccessStructure_authorized_iff {Party : Type*} (k : ℕ) (level : Party → ℕ)
    (S : Finset Party) :
    (polyaAccessStructure k level).authorized S ↔ PolyaSatisfied k level S :=
  Iff.rfl

/-- The `m × k` binary Birkhoff incidence matrix assigning each row `i` a single `true` entry at
column `level i` (if `level i < k`). -/
@[expose] def singleRowIncidence {m : ℕ} (k : ℕ) (level : Fin m → ℕ) : Fin m → Fin k → Bool :=
  fun i j => decide (j.val = level i)

/-- `PolyaCondition` for `singleRowIncidence k level` is equivalent to `PolyaSatisfied k level` on
`Finset.univ`. -/
theorem polyaCondition_singleRowIncidence_iff {m k : ℕ} (level : Fin m → ℕ) :
    PolyaCondition (singleRowIncidence k level) ↔ PolyaSatisfied k level Finset.univ := by
  refine forall₂_congr fun r hr => ?_
  suffices hcard :
      ((Finset.univ : Finset (Fin m × Fin k)).filter
        fun p => p.2.val ≤ r ∧ singleRowIncidence k level p.1 p.2 = true).card =
      (Finset.univ.filter fun i : Fin m => level i ≤ r).card by
    rw [hcard]
  refine Finset.card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p1 hp1 p2 hp2 heq => ?_)
    (fun i hi => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, singleRowIncidence,
      decide_eq_true_eq] at hp ⊢
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, singleRowIncidence,
      decide_eq_true_eq] at hp1 hp2
    exact Prod.ext heq (Fin.ext (hp1.2.trans (heq ▸ hp2.2).symm))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨(i, ⟨level i, by omega⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, singleRowIncidence,
      decide_eq_true_eq]
    exact ⟨hi, trivial⟩

/-- When `level : Fin m → ℕ` is monotone non-decreasing, `singleRowIncidence k level` has no
supported sequences at all, and in particular satisfies `NoSupportedOddSequences`. -/
theorem noSupportedOdd_singleRowIncidence {m k : ℕ} {level : Fin m → ℕ}
    (hmono : Monotone level) :
    NoSupportedOddSequences (singleRowIncidence k level) := by
  intro i j₁ j₂ hmax hsupp
  obtain ⟨hjle, htrue, _, _⟩ := hmax
  have hE1 : singleRowIncidence k level i j₁ = true := htrue j₁ le_rfl hjle
  simp only [singleRowIncidence, decide_eq_true_eq] at hE1
  obtain ⟨_, ⟨i₂, r₂, hi₂, hr₂, hE₂⟩⟩ := hsupp
  simp only [singleRowIncidence, decide_eq_true_eq] at hE₂
  have hle : level i ≤ level i₂ := hmono hi₂.le
  simp only [Fin.lt_def] at hr₂
  omega

/-- Transfer of `PolyaSatisfied` along an equivalence `e : α ≃ T` enumerating a coalition
`T : Finset Party`. -/
theorem polyaSatisfied_comp_equiv {Party α : Type*} [Fintype α] {k : ℕ} {level : Party → ℕ}
    {T : Finset Party} (e : α ≃ T) (hT : PolyaSatisfied k level T) :
    PolyaSatisfied k (fun j => level (e j).val) Finset.univ := fun s hs => by
  refine (hT s hs).trans_eq (Finset.card_bij (fun j _ => (e j).val)
    (fun j hj => Finset.mem_filter.mpr ⟨(e j).property, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h => e.injective (Subtype.ext h))
    (fun i hi => ⟨e.symm ⟨i, (Finset.mem_filter.mp hi).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hi).2⟩,
      by simp⟩)).symm

/-! ### Real Birkhoff matrix nonsingularity -/

/-- Single-row (`singleRowIncidence`) real Birkhoff matrix nonsingularity (a step toward #10772
via `Polynomial.Birkhoff.eq_zero_of_polya_no_supported_odd`, not the general multi-condition
Atkinson–Sharma theorem): if `pt : Fin k → ℝ` is strictly increasing,
`PolyaSatisfied k level Finset.univ` holds, and `singleRowIncidence k level` has no supported odd
sequences, then `(birkhoffMatrix k pt level).det` is nonzero. -/
theorem det_birkhoffMatrix_ne_zero_real {k : ℕ}
    {pt : Fin k → ℝ} (hpt : StrictMono pt) {level : Fin k → ℕ}
    (hpolya : PolyaSatisfied k level Finset.univ)
    (hno_odd : NoSupportedOddSequences (singleRowIncidence k level)) :
    (birkhoffMatrix k pt level).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let f : ℝ[X] := ((Polynomial.degreeLTEquiv ℝ k).symm c).val
  have hfdeg : f.degree < k :=
    Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv ℝ k).symm c).property
  have hfcoeff : (fun j : Fin k => f.coeff j.val) = c :=
    (Polynomial.degreeLTEquiv ℝ k).apply_symm_apply c
  have hf0 : f ≠ 0 := fun h0 => hc0 <| by
    rw [← hfcoeff]
    ext j
    simp [h0]
  have hzero : ∀ (i : Fin k) (j : Fin k), singleRowIncidence k level i j = true →
      (Polynomial.derivative^[j.val] f).eval (pt i) = 0 := by
    intro i j hE
    simp only [singleRowIncidence, decide_eq_true_eq] at hE
    have hi := congrFun ((birkhoffMatrix_mulVec_coeff pt level hfdeg).symm.trans
      (by rw [hfcoeff, hmul])) i
    simpa only [birkhoffShare, hE, Pi.zero_apply] using hi
  exact hf0 (eq_zero_of_polya_no_supported_odd hpt
    ((polyaCondition_singleRowIncidence_iff level).mpr hpolya) hno_odd hfdeg hzero)

/-- Unordered monotone-level nonsingularity over `ℝ`: if `pt : Fin k → ℝ` is injective, levels are
non-decreasing in `pt` (`pt i < pt j → level i ≤ level j`), and `PolyaSatisfied k level Finset.univ`
holds, then `(birkhoffMatrix k pt level).det ≠ 0`. -/
theorem det_birkhoffMatrix_ne_zero_real_monotone {k : ℕ}
    {pt : Fin k → ℝ} (hinj : Function.Injective pt) {level : Fin k → ℕ}
    (hmono : ∀ i j, pt i < pt j → level i ≤ level j)
    (hpolya : PolyaSatisfied k level Finset.univ) :
    (birkhoffMatrix k pt level).det ≠ 0 := by
  let σ : Equiv.Perm (Fin k) := Tuple.sort pt
  have hptσ : StrictMono (pt ∘ σ) :=
    (Tuple.monotone_sort pt).strictMono_of_injective (hinj.comp σ.injective)
  have hlvlσ : Monotone (level ∘ σ) := fun a b hab => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact hmono _ _ (hptσ hlt)
  let eσ : Fin k ≃ (Finset.univ : Finset (Fin k)) :=
    ⟨fun i => ⟨σ i, Finset.mem_univ _⟩, fun x => σ.symm x.val,
      fun i => σ.symm_apply_apply i, fun x => Subtype.ext (σ.apply_symm_apply x.val)⟩
  have hpolyaσ : PolyaSatisfied k (level ∘ σ) Finset.univ :=
    polyaSatisfied_comp_equiv eσ hpolya
  have hdetσ : (birkhoffMatrix k (pt ∘ σ) (level ∘ σ)).det ≠ 0 :=
    det_birkhoffMatrix_ne_zero_real hptσ hpolyaσ (noSupportedOdd_singleRowIncidence hlvlσ)
  have hsub : birkhoffMatrix k (pt ∘ σ) (level ∘ σ) =
      (birkhoffMatrix k pt level).submatrix σ id := rfl
  rw [hsub, Matrix.det_permute] at hdetσ
  exact right_ne_zero_of_mul hdetσ

/-! ### Combinatorial Pólya subset/violation lemmas and field-agnostic rejection -/

/-- Any coalition `S` satisfying `PolyaSatisfied k level S` contains a sub-coalition `T ⊆ S` of
cardinality exactly `k` that still satisfies `PolyaSatisfied k level T`. -/
theorem exists_card_subset_polyaSatisfied {Party : Type*} {k : ℕ} {level : Party → ℕ}
    {S : Finset Party} (hpolya : PolyaSatisfied k level S) :
    ∃ T ⊆ S, T.card = k ∧ PolyaSatisfied k level T := by
  classical
  cases k with
  | zero => exact ⟨∅, Finset.empty_subset S, rfl, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
  | succ k' =>
    have hkS : k' + 1 ≤ S.card :=
      (hpolya k' (Nat.lt_succ_self k')).trans (Finset.card_le_card (Finset.filter_subset _ S))
    suffices haux : ∀ n : ℕ, ∀ S : Finset Party,
        S.card = k' + 1 + n → PolyaSatisfied (k' + 1) level S →
        ∃ T ⊆ S, T.card = k' + 1 ∧ PolyaSatisfied (k' + 1) level T from
      haux (S.card - (k' + 1)) S (by omega) hpolya
    intro n
    induction n with
    | zero =>
      intro S hcard hp
      exact ⟨S, Finset.Subset.rfl, by omega, hp⟩
    | succ n ih =>
      intro S hcard hp
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, haS, hmax⟩ := S.exists_max_image level hne
      let S' := S.erase a
      have hcard' : S'.card = k' + 1 + n := by
        rw [Finset.card_erase_of_mem haS]
        omega
      have hp' : PolyaSatisfied (k' + 1) level S' := fun r hr => by
        by_cases har : level a ≤ r
        · have hall : S'.filter (fun i => level i ≤ r) = S' :=
            Finset.filter_true_of_mem fun i hi =>
              (hmax i (Finset.mem_of_mem_erase hi)).trans har
          rw [hall, hcard']
          omega
        · have heq : S'.filter (fun i => level i ≤ r) = S.filter (fun i => level i ≤ r) := by
            ext i
            simp only [S', Finset.mem_filter, Finset.mem_erase]
            refine ⟨fun ⟨⟨_, hiS⟩, hir⟩ => ⟨hiS, hir⟩, fun ⟨hiS, hir⟩ => ⟨⟨?_, hiS⟩, hir⟩⟩
            rintro rfl
            exact har hir
          rw [heq]
          exact hp r hr
      obtain ⟨T, hTS', hTcard, hTp⟩ := ih S' hcard' hp'
      exact ⟨T, hTS'.trans (Finset.erase_subset a S), hTcard, hTp⟩

/-- Any coalition `S` failing `PolyaSatisfied k level S` has a minimal violating threshold `r < k`
whose prefix `Sr := S.filter (level · ≤ r)` has exact cardinality `r` and satisfies
`PolyaSatisfied r level Sr`. -/
theorem exists_minimal_polya_violation {Party : Type*} {k : ℕ} {level : Party → ℕ}
    {S : Finset Party} (hnp : ¬ PolyaSatisfied k level S) :
    ∃ r < k, (S.filter fun i => level i ≤ r).card = r ∧
      PolyaSatisfied r level (S.filter fun i => level i ≤ r) := by
  classical
  have hex : ∃ r : ℕ, r < k ∧ (S.filter fun i => level i ≤ r).card < r + 1 := by
    rw [PolyaSatisfied] at hnp
    push Not at hnp
    exact hnp
  set r := Nat.find hex
  have hr_spec : r < k ∧ (S.filter fun i => level i ≤ r).card < r + 1 := Nat.find_spec hex
  have hr_min : ∀ s < r, s + 1 ≤ (S.filter fun i => level i ≤ s).card := fun s hs => by
    by_contra hlt
    push Not at hlt
    exact Nat.find_min hex hs ⟨hs.trans hr_spec.1, hlt⟩
  refine ⟨r, hr_spec.1, ?_, fun s hs => ?_⟩
  · rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · have hlt := hr_spec.2
      omega
    · have hge := hr_min (r - 1) (by omega)
      have hsub : (S.filter fun i => level i ≤ r - 1) ⊆ (S.filter fun i => level i ≤ r) := by
        intro i hi
        simp only [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, by omega⟩
      have hle := Finset.card_le_card hsub
      have hlt := hr_spec.2
      omega
  · have heq : ((S.filter fun i => level i ≤ r).filter fun i => level i ≤ s) =
        S.filter fun i => level i ≤ s := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hiS, _⟩, his⟩ => ⟨hiS, his⟩, fun ⟨hiS, his⟩ => ⟨⟨hiS, by omega⟩, his⟩⟩
    rw [heq]
    exact hr_min s hs

/-- Prepending a level-`0` node to a `PolyaSatisfied r` tuple `lvl : Fin r → ℕ` yields a tuple
satisfying `PolyaSatisfied (r + 1)`. -/
theorem polyaSatisfied_cons_zero {r : ℕ} {lvl : Fin r → ℕ}
    (hpolya : PolyaSatisfied r lvl Finset.univ) :
    PolyaSatisfied (r + 1) (Fin.cons 0 lvl) Finset.univ := fun s hs => by
  let lvl' : Fin (r + 1) → ℕ := Fin.cons 0 lvl
  change s + 1 ≤ (Finset.univ.filter fun a : Fin (r + 1) => lvl' a ≤ s).card
  by_cases hsr : s < r
  · refine (hpolya s hsr).trans (Finset.card_le_card_of_injOn Fin.succ (fun j hj => ?_)
      (fun _ _ _ _ h => Fin.succ_injective _ h))
    simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, lvl',
      Fin.cons_succ] using hj
  · have hall : (Finset.univ.filter fun a : Fin (r + 1) => lvl' a ≤ s) = Finset.univ := by
      refine Finset.filter_true_of_mem fun a _ => ?_
      refine Fin.cases (Nat.zero_le s) (fun j => ?_) a
      have hjr : j.val < r := j.isLt
      have hfull : (Finset.univ.filter fun i : Fin r => lvl i ≤ r - 1) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
          have hge := hpolya (r - 1) (by omega)
          simp only [Finset.card_univ, Fintype.card_fin]
          omega)
      have hjmem : j ∈ Finset.univ.filter fun i : Fin r => lvl i ≤ r - 1 :=
        hfull.symm ▸ Finset.mem_univ j
      simpa only [lvl', Fin.cons_succ] using (Finset.mem_filter.mp hjmem).2.trans (by omega)
    rw [hall, Finset.card_univ, Fintype.card_fin]
    omega

/-- Field-agnostic minimal-violation rejection for `birkhoffMSP`: over any field `F`, if `r <
tailDim + 1` and prepending the secret node `(0, 0)` to an enumeration `e : Fin r ≃ Sr` of
`Sr := S.filter (level · ≤ r)` yields an invertible `(r + 1) × (r + 1)` Birkhoff matrix, then `S`
is not accepted by `birkhoffMSP tailDim pt level`. -/
theorem not_accepts_birkhoffMSP_of_isUnit_cons_zero {F Party : Type*} [Field F] {tailDim r : ℕ}
    {pt : Party → F} {level : Party → ℕ} {S : Finset Party} (hr : r < tailDim + 1)
    (e : Fin r ≃ {i // i ∈ S.filter fun i => level i ≤ r})
    (hunit : IsUnit (birkhoffMatrix (r + 1) (Fin.cons 0 fun j => pt (e j).val)
      (Fin.cons 0 fun j => level (e j).val)).det) :
    ¬ (birkhoffMSP tailDim pt level).Accepts S := by
  classical
  let pt' : Fin (r + 1) → F := Fin.cons 0 fun j => pt (e j).val
  let lvl' : Fin (r + 1) → ℕ := Fin.cons 0 fun j => level (e j).val
  let c : Fin (r + 1) → F := (birkhoffMatrix (r + 1) pt' lvl')⁻¹ *ᵥ Pi.single 0 (1 : F)
  let h : F[X] := ((Polynomial.degreeLTEquiv F (r + 1)).symm c).val
  have hhdeg_r : h.degree < (r + 1 : ℕ) :=
    Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv F (r + 1)).symm c).property
  have hhcoeff : (fun j : Fin (r + 1) => h.coeff j.val) = c :=
    (Polynomial.degreeLTEquiv F (r + 1)).apply_symm_apply c
  have hmul : (fun a : Fin (r + 1) => birkhoffShare h (pt' a) (lvl' a)) = Pi.single 0 (1 : F) := by
    rw [← birkhoffMatrix_mulVec_coeff pt' lvl' hhdeg_r, hhcoeff]
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (birkhoffMatrix (r + 1) pt' lvl') hunit,
      Matrix.one_mulVec]
  refine not_accepts_birkhoffMSP_of_kernel_poly
    (hhdeg_r.trans_le (WithBot.coe_le_coe.mpr hr)) ?_ ?_
  · simpa only [birkhoffShare, pt', lvl', Fin.cons_zero, Function.iterate_zero, id_eq,
      Pi.single_eq_same] using congrFun hmul 0
  · intro i hiS
    by_cases hiSr : i ∈ S.filter fun i => level i ≤ r
    · have hrow := congrFun hmul (e.symm ⟨i, hiSr⟩).succ
      simpa only [pt', lvl', Fin.cons_succ, Equiv.apply_symm_apply,
        Pi.single_eq_of_ne (Fin.succ_ne_zero _)] using hrow
    · have hgt : r < level i := by
        by_contra hle
        exact hiSr (Finset.mem_filter.mpr ⟨hiS, not_lt.mp hle⟩)
      have hnat : h.natDegree < level i := by
        by_cases h0 : h = 0
        · rw [h0, natDegree_zero]
          omega
        · have := (natDegree_lt_iff_degree_lt h0).mpr hhdeg_r
          omega
      rw [birkhoffShare, iterate_derivative_eq_zero hnat, eval_zero]

/-! ### `MonotoneSpanProgram` characterization over `ℝ` -/

/-- Pólya sufficiency for `birkhoffMSP` over `ℝ`: any coalition `S` satisfying
`PolyaSatisfied (tailDim + 1) level S` on injective monotone-level real evaluation points is
accepted by `birkhoffMSP tailDim pt level` (no positivity assumption is needed for acceptance). -/
theorem accepts_birkhoffMSP_real_of_polya {Party : Type*} {tailDim : ℕ}
    {pt : Party → ℝ} {level : Party → ℕ} {S : Finset Party}
    (hinj : Set.InjOn pt S)
    (hmono : ∀ i ∈ S, ∀ j ∈ S, pt i < pt j → level i ≤ level j)
    (hpolya : PolyaSatisfied (tailDim + 1) level S) :
    (birkhoffMSP tailDim pt level).Accepts S := by
  classical
  obtain ⟨T, hTS, hTcard, hTpolya⟩ := exists_card_subset_polyaSatisfied hpolya
  let e : Fin (tailDim + 1) ≃ T := (Fintype.equivFinOfCardEq (by simpa using hTcard)).symm
  let idx : Fin (tailDim + 1) ↪ Party := e.toEmbedding.trans (Function.Embedding.subtype _)
  have himg : Finset.univ.image idx = T := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, idx, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ (e a).property, fun hp => ⟨e.symm ⟨p, hp⟩, by simp⟩⟩
  have hdet : (birkhoffMatrix (tailDim + 1) (pt ∘ idx) (level ∘ idx)).det ≠ 0 :=
    det_birkhoffMatrix_ne_zero_real_monotone
      (fun a b hab => idx.injective (hinj (hTS (e a).property) (hTS (e b).property) hab))
      (fun a b hab => hmono _ (hTS (e a).property) _ (hTS (e b).property) hab)
      (polyaSatisfied_comp_equiv e hTpolya)
  exact (birkhoffMSP tailDim pt level).accepts_mono (himg ▸ hTS)
    (accepts_birkhoffMSP_of_isUnit_det idx (isUnit_iff_ne_zero.mpr hdet))

/-- Exact rejection of Pólya-violating coalitions over positive monotone real evaluation points. -/
private theorem not_accepts_birkhoffMSP_real_of_not_polya {Party : Type*} {tailDim : ℕ}
    {pt : Party → ℝ} {level : Party → ℕ} {S : Finset Party}
    (hinj : Set.InjOn pt S) (hpos : ∀ i ∈ S, 0 < pt i)
    (hmono : ∀ i ∈ S, ∀ j ∈ S, pt i < pt j → level i ≤ level j)
    (hnp : ¬ PolyaSatisfied (tailDim + 1) level S) :
    ¬ (birkhoffMSP tailDim pt level).Accepts S := by
  classical
  obtain ⟨r, hr, hSr_card, hSr_polya⟩ := exists_minimal_polya_violation hnp
  let Sr := S.filter fun i => level i ≤ r
  let e : Fin r ≃ Sr := (Fintype.equivFinOfCardEq (by simpa [Sr] using hSr_card)).symm
  let pt' : Fin (r + 1) → ℝ := Fin.cons 0 fun j => pt (e j).val
  let lvl' : Fin (r + 1) → ℕ := Fin.cons 0 fun j => level (e j).val
  have hpt'_inj : Function.Injective pt' := by
    intro a b
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
    · rfl
    · exact absurd hab (ne_of_lt (hpos _ (Finset.mem_filter.mp (e b').property).1))
    · exact absurd hab.symm (ne_of_lt (hpos _ (Finset.mem_filter.mp (e a').property).1))
    · simp only [pt', Fin.cons_succ] at hab
      exact congrArg Fin.succ (e.injective (Subtype.ext (hinj
        (Finset.mem_filter.mp (e a').property).1 (Finset.mem_filter.mp (e b').property).1 hab)))
  have hpt'_mono : ∀ a b : Fin (r + 1), pt' a < pt' b → lvl' a ≤ lvl' b := by
    intro a b
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
    · exact le_rfl
    · exact Nat.zero_le _
    · simp only [pt', Fin.cons_succ, Fin.cons_zero] at hab
      exact absurd hab (not_lt_of_gt (hpos _ (Finset.mem_filter.mp (e a').property).1))
    · simp only [pt', lvl', Fin.cons_succ] at hab ⊢
      exact hmono _ (Finset.mem_filter.mp (e a').property).1
        _ (Finset.mem_filter.mp (e b').property).1 hab
  have hpolya' : PolyaSatisfied (r + 1) lvl' Finset.univ :=
    polyaSatisfied_cons_zero (polyaSatisfied_comp_equiv e hSr_polya)
  exact not_accepts_birkhoffMSP_of_isUnit_cons_zero hr e
    (isUnit_iff_ne_zero.mpr (det_birkhoffMatrix_ne_zero_real_monotone hpt'_inj hpt'_mono hpolya'))

/-- Real-field intermediate step toward #10772 (not Tassa's finite-field theorem): over positive
monotone real evaluation points, a coalition `S` is accepted by `birkhoffMSP tailDim pt level` iff
it satisfies `PolyaSatisfied (tailDim + 1) level S`. -/
theorem accepts_birkhoffMSP_real_iff_polya {Party : Type*} {tailDim : ℕ}
    {pt : Party → ℝ} {level : Party → ℕ} {S : Finset Party}
    (hinj : Set.InjOn pt S) (hpos : ∀ i ∈ S, 0 < pt i)
    (hmono : ∀ i ∈ S, ∀ j ∈ S, pt i < pt j → level i ≤ level j) :
    (birkhoffMSP tailDim pt level).Accepts S ↔ PolyaSatisfied (tailDim + 1) level S :=
  ⟨fun hacc => by_contra fun hnp =>
      not_accepts_birkhoffMSP_real_of_not_polya hinj hpos hmono hnp hacc,
    accepts_birkhoffMSP_real_of_polya hinj hmono⟩

/-- Real-field intermediate step toward #10772 (not Tassa's finite-field theorem): over injective
positive real evaluation points with monotone levels, `birkhoffMSP` recognizes
`polyaAccessStructure (tailDim + 1) level`. -/
theorem birkhoffMSP_accessStructure_real_eq_polya {Party : Type*} {tailDim : ℕ}
    {pt : Party → ℝ} {level : Party → ℕ}
    (hinj : Function.Injective pt) (hpos : ∀ i, 0 < pt i)
    (hmono : ∀ i j, pt i < pt j → level i ≤ level j) :
    (birkhoffMSP tailDim pt level).accessStructure = polyaAccessStructure (tailDim + 1) level := by
  ext S
  exact accepts_birkhoffMSP_real_iff_polya hinj.injOn (fun i _ => hpos i)
    (fun i _ j _ h => hmono i j h)

/-! ### Concrete hierarchical witnesses and hypothesis counterexamples -/

private theorem succReal_strictMono (n : ℕ) : StrictMono (fun i : Fin n => (i.val + 1 : ℝ)) :=
  fun _ _ hij => by
    dsimp only
    exact_mod_cast Nat.add_lt_add_right hij 1

/-- Two-level `(1, 3)` conjunctive hierarchical threshold over `ℝ`: five parties at positive points
`1, 2, 3, 4, 5` with levels `![0, 0, 1, 1, 1]` and threshold `3` (requiring `≥ 1` level-`0` party
and `≥ 3` parties in total). Coalitions `{0, 1, 2}` and `{0, 2, 3}` are accepted and reconstruct
any secret via `linearReconstruct`; `{2, 3, 4}` (no level-`0` party) and `{0, 1}` (size `2`) are
rejected. -/
private example (r : Fin 2 → ℝ) (secret : ℝ) :
    let pt : Fin 5 → ℝ := fun i => (i.val + 1 : ℝ)
    let lvl : Fin 5 → ℕ := ![0, 0, 1, 1, 1]
    let P := birkhoffMSP 2 pt lvl
    P.accessStructure = polyaAccessStructure 3 lvl ∧
    P.Accepts ({0, 1, 2} : Finset (Fin 5)) ∧
    P.Accepts ({0, 2, 3} : Finset (Fin 5)) ∧
    ¬ P.Accepts ({2, 3, 4} : Finset (Fin 5)) ∧
    ¬ P.Accepts ({0, 1} : Finset (Fin 5)) ∧
    linearReconstruct P ({0, 2, 3} : Finset (Fin 5)) (fun i => linearShare P r secret i.val) =
      secret := by
  intro pt lvl P
  have hst := succReal_strictMono 5
  have hmono : ∀ i j : Fin 5, pt i < pt j → lvl i ≤ lvl j := fun i j hij => by
    have hlt : i < j := hst.lt_iff_lt.mp hij
    fin_cases i <;> fin_cases j <;> simp [lvl] at hlt ⊢
  have hiff : ∀ S : Finset (Fin 5), P.Accepts S ↔ PolyaSatisfied 3 lvl S := fun _ =>
    accepts_birkhoffMSP_real_iff_polya hst.injective.injOn (fun i _ => by positivity)
      (fun i _ j _ h => hmono i j h)
  have hacc2 : P.Accepts ({0, 2, 3} : Finset (Fin 5)) := (hiff _).mpr (by decide)
  exact ⟨birkhoffMSP_accessStructure_real_eq_polya hst.injective (fun i => by positivity) hmono,
    (hiff _).mpr (by decide), hacc2, (hiff _).not.mpr (by decide), (hiff _).not.mpr (by decide),
    linearReconstruct_linearShare P r secret hacc2⟩

/-- Three-level conjunctive hierarchical threshold over `ℝ`: seven parties at positive points
`1, …, 7` with levels `![0, 0, 1, 2, 2, 2, 2]` and threshold `4`. Coalition `{0, 2, 3, 4}` (one
level-0, one level-1, two level-2) is accepted, whereas `{0, 3, 4, 5}` (one level-0, zero level-1,
three level-2; violates Pólya at `r = 1`) is rejected. -/
private example :
    let pt : Fin 7 → ℝ := fun i => (i.val + 1 : ℝ)
    let lvl : Fin 7 → ℕ := ![0, 0, 1, 2, 2, 2, 2]
    let P := birkhoffMSP 3 pt lvl
    P.Accepts ({0, 2, 3, 4} : Finset (Fin 7)) ∧
    ¬ P.Accepts ({0, 3, 4, 5} : Finset (Fin 7)) := by
  intro pt lvl P
  have hst := succReal_strictMono 7
  have hmono : ∀ i j : Fin 7, pt i < pt j → lvl i ≤ lvl j := fun i j hij => by
    have hlt : i < j := hst.lt_iff_lt.mp hij
    fin_cases i <;> fin_cases j <;> simp [lvl] at hlt ⊢
  have hiff : ∀ S : Finset (Fin 7), P.Accepts S ↔ PolyaSatisfied 4 lvl S := fun _ =>
    accepts_birkhoffMSP_real_iff_polya hst.injective.injOn (fun i _ => by positivity)
      (fun i _ j _ h => hmono i j h)
  exact ⟨(hiff _).mpr (by decide), (hiff _).not.mpr (by decide)⟩

/-- Necessity of positivity (`0 < pt i`) for the `→` direction of
`accepts_birkhoffMSP_real_iff_polya`: if party `0` sits at `pt 0 = 0` with `level 0 = 0`, then
`{0}` is accepted for threshold `2` even though `¬ PolyaSatisfied 2`. -/
private example :
    let pt : Fin 2 → ℝ := ![0, 1]
    let lvl : Fin 2 → ℕ := ![0, 0]
    (birkhoffMSP 1 pt lvl).Accepts ({0} : Finset (Fin 2)) ∧
      ¬ PolyaSatisfied 2 lvl ({0} : Finset (Fin 2)) := by
  intro pt lvl
  refine ⟨?_, by decide⟩
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
  refine ⟨fun _ _ => 1, funext fun j => ?_⟩
  rw [Finset.sum_apply, MonotoneSpanProgram.target, Pi.single_apply]
  change (∑ p : ({0} : Finset (Fin 2)),
    ∑ _ : Fin 1, (1 : ℝ) * birkhoffEntry (pt p.val) (lvl p.val) j.val) =
      if j = 0 then 1 else 0
  simp only [Fin.sum_univ_one, Fin.ext_iff, Fin.val_zero]
  rw [Finset.sum_coe_sort ({0} : Finset (Fin 2))
    fun p => (1 : ℝ) * birkhoffEntry (pt p) (lvl p) j.val, Finset.sum_singleton]
  rcases j with ⟨j, hj⟩
  dsimp only [birkhoffMSP] at hj
  interval_cases j <;> simp [birkhoffEntry, pt, lvl]

/-- Necessity of monotone levels (`hmono`) for the `→` direction of
`accepts_birkhoffMSP_real_iff_polya`: for positive points `pt = ![1, 2]` and decreasing levels
`lvl = ![1, 0]` at threshold `3`, coalition `{0, 1}` recovers `f(0) = f(2) - 2 f'(1)` even though
`¬ PolyaSatisfied 3 lvl {0, 1}`. -/
private example :
    let pt : Fin 2 → ℝ := ![1, 2]
    let lvl : Fin 2 → ℕ := ![1, 0]
    (birkhoffMSP 2 pt lvl).Accepts ({0, 1} : Finset (Fin 2)) ∧
      ¬ PolyaSatisfied 3 lvl ({0, 1} : Finset (Fin 2)) := by
  intro pt lvl
  refine ⟨?_, by decide⟩
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
  refine ⟨fun p _ => if p.val = (0 : Fin 2) then (-2 : ℝ) else 1, funext fun j => ?_⟩
  rw [Finset.sum_apply, MonotoneSpanProgram.target, Pi.single_apply]
  change (∑ p : ({0, 1} : Finset (Fin 2)),
    ∑ _ : Fin 1, (if p.val = (0 : Fin 2) then (-2 : ℝ) else 1) *
      birkhoffEntry (pt p.val) (lvl p.val) j.val) =
      if j = 0 then 1 else 0
  simp only [Fin.sum_univ_one, Fin.ext_iff, Fin.val_zero]
  rw [Finset.sum_coe_sort ({0, 1} : Finset (Fin 2))
    fun p => (if p.val = 0 then (-2 : ℝ) else 1) * birkhoffEntry (pt p) (lvl p) j.val,
    Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
  rcases j with ⟨j, hj⟩
  dsimp only [birkhoffMSP] at hj
  interval_cases j
  · simp [birkhoffEntry, pt, lvl]
  · simp [birkhoffEntry, pt, lvl]
  · simp [birkhoffEntry, pt, lvl]
    norm_num

end Cslib.Crypto.Protocols.SecretSharing.Hierarchical
