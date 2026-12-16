/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.CommonLabel
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.SpectralDiagonal

/-!
# Submodularity of the spectral diagonal rate

Apply the common-label copying inequality of [OpenAI2026EuclideanSpectrum] to a diagonal of
size `q`. The interpolation overhead is a constant factor in its size, so it contributes
only a bounded additive term to the price. The resulting incremental inequality telescopes on
intersecting finite sets.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Copying a common label
  ][OpenAI2026EuclideanSpectrum]
-/

public section

namespace Cslib.PartyTensor.SpectralSpace

open Finset

variable {K I Y : Type} [Field K] [Fintype I] [DecidableEq I] [Nonempty I] [PseudoMetricSpace Y]
  [DecidableEq Y] (S : SpectralSpace K Y)

private def agree (A : Finset I) {q : ℕ} (x : I → Fin q) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, x i = x j

private noncomputable def diagonal (A : Finset I) (q : ℕ) : PartyTensor K I := by
  classical
  exact { Index := fun _ => Fin q, entry := fun x => if agree A x then 1 else 0 }

omit [Nonempty I] in
private theorem delta_diagonal (z : I → Y) (A : Finset I) (hA : A.Nonempty) {q : ℕ} (hq : 0 < q) :
    S.toPricedSpace.price z (diagonal (K := K) A q) = S.delta (A.image z) * Real.log q := by
  classical
  have : Nonempty A := hA.to_subtype
  let ι : A → I := Subtype.val
  let p := push ι (unit K A q)
  have hrel : AntisymmRel (· ≤ ·) (diagonal A q) p := by
    constructor
    · apply le_of_entry_eq (s := diagonal A q) (t := p) (fun _ y _ => y)
      intro x
      simp only [diagonal, p]
      congr 1
      exact propext ⟨fun h i j => h _ i.property _ j.property,
        fun h i hi j hj => h ⟨i, hi⟩ ⟨j, hj⟩⟩
    · let g (i : I) (y : p.Index i) : Fin q := if hi : i ∈ A then y ⟨⟨i, hi⟩, rfl⟩ else ⟨0, hq⟩
      have hg (i : A) (y : p.Index (ι i)) : g (ι i) y = y ⟨i, rfl⟩ := by
        exact dite_eq_left (show ι i ∈ A from i.property)
      apply le_of_entry_eq (s := p) (t := diagonal A q) g
      intro x
      simp only [diagonal, p, push, unit]
      congr 1
      apply propext
      constructor
      · intro h i hi j hj
        exact (hg ⟨i, hi⟩ _).trans ((h ⟨i, hi⟩ ⟨j, hj⟩).trans (hg ⟨j, hj⟩ _).symm)
      · intro h i j
        exact (hg i _).symm.trans ((h _ i.property _ j.property).trans (hg j _))
  rw [S.toPricedSpace.price_congr z hrel]
  have hs := S.price_push z ι (unit K A q) (fun _ => ⟨0, hq⟩) (by simp [unit_entry])
  change S.toPricedSpace.price z p = _ at hs
  rw [hs, S.delta_mul_log_unit _ q hq]
  rw [← image_image, univ_eq_attach, attach_image_val]

omit [Fintype I] [DecidableEq I] [Nonempty I] in
private theorem agree_iff {A : Finset I} {i : I} (hi : i ∈ A) {q : ℕ} (x : I → Fin q) :
    agree A x ↔ ∀ k ∈ A, x k = x i :=
  ⟨fun h k hk => h k hk i hi, fun h j hj k hk => (h j hj).trans (h k hk).symm⟩

omit [Fintype I] [Nonempty I] in
private theorem price_increment_scaled [Finite I] [Infinite K] (z : I → Y) (R A : Finset I)
    (hRA : R ⊆ A)
    (i₀ : I) (hi₀ : i₀ ∈ R) (j : I) {q : ℕ} (hq : 0 < q) :
    (S.delta ((insert j A).image z) + S.delta (R.image z) - S.delta (A.image z)) * Real.log q ≤
      S.delta ((insert j R).image z) *
        Real.log (2 * ((R.erase i₀).card + 1) * (q - 1) + 1 : ℕ) := by
  classical
  let := Fintype.ofFinite I
  let J := ↥(R.erase i₀)
  let π : J ⊕ Bool → I := Sum.elim Subtype.val (fun b => if b then j else i₀)
  let t : PartyTensor K I :=
    { Index := fun _ => Fin q × Fin q
      entry := fun x => if agree A (fun i => (x i).1) then 1 else 0 }
  let keep (x : I → Fin q × Fin q) := (x j).1 = (x i₀).1 ∧ ∀ k ∈ R, (x k).2 = (x i₀).2
  let zero := (⟨0,hq⟩ : Fin q)
  let x₀ := fun _ : I => (zero, zero)
  have ht : t.entry x₀ ≠ 0 := by simp [t, x₀, agree]
  have hk : keep x₀ := ⟨rfl, fun _ _ => rfl⟩
  have hprice := S.toPricedSpace.price_copyCommonLabel_le z t π
    (fun _ x => x.1) (fun _ x => x.2) Prod.fst Prod.snd Prod.fst ?_ keep ?_ ⟨x₀,ht,hk⟩
  case refine_1 =>
    intro x hx l
    have ha : agree A (fun i => (x i).1) := by simpa [t] using hx
    exact ha _ (hRA (mem_of_mem_erase l.property)) _ (hRA hi₀)
  case refine_2 =>
    intro x
    refine and_congr Iff.rfl ⟨fun hall l => hall _ (mem_of_mem_erase l.property), ?_⟩
    intro hall l hl
    by_cases he : l = i₀
    · rw [he]
    · exact hall ⟨l, mem_erase.mpr ⟨he, hl⟩⟩
  let D := diagonal (K := K) (insert j A) q * diagonal (K := K) R q
  have hout : D ≤ t.withEntry (fun x => if keep x then t.entry x else 0) := by
    apply le_of_entry_eq (s := D) (t := t.withEntry fun x => if keep x then t.entry x else 0)
      (fun _ x => x)
    intro x
    change I → Fin q × Fin q at x
    change (if agree (insert j A) (fun i => (x i).1) then (1 : K) else 0) *
      (if agree R (fun i => (x i).2) then 1 else 0) =
      if keep x then (if agree A (fun i => (x i).1) then 1 else 0) else 0
    simp only [agree_iff (mem_insert_of_mem (b := j) (hRA hi₀)), agree_iff hi₀,
      agree_iff (hRA hi₀), forall_mem_insert, keep, mul_ite, mul_one, mul_zero]
    by_cases h : (x j).1 = (x i₀).1 <;> simp [h]
  have hin : t ≤ diagonal A q :=
    le_of_entry_eq (s := t) (t := diagonal A q) (fun _ x => x.1) (fun _ => rfl)
  have hn (B : Finset I) : (diagonal (K := K) B q).entry (fun _ => zero) ≠ 0 := by
    simp [diagonal, agree]
  have hDn : D.entry x₀ ≠ 0 := mul_ne_zero (hn _) (hn _)
  let N := 2 * (Fintype.card J + 1) * (q - 1) + 1
  have hN : 0 < N := Nat.zero_lt_succ _
  have hunit : (unit K (J ⊕ Bool) N).entry (fun _ => ⟨0,hN⟩) ≠ 0 := by simp [unit_entry]
  have hpush := S.price_push z π (unit K (J ⊕ Bool) N) _ hunit
  change S.toPricedSpace.price z (push π (unit K (J ⊕ Bool) N)) = _ at hpush
  rw [S.delta_mul_log_unit _ _ hN] at hpush
  have him : univ.image π = insert j R := by
    ext i
    by_cases he : i = i₀
    · simp [π, J, Sum.exists, Bool.exists_bool, he, hi₀]
    · simp [π, J, Sum.exists, Bool.exists_bool, he, Ne.symm he, or_comm, eq_comm]
  rw [← image_image, him] at hpush
  have hne := push_entry_ne_zero π hunit
  have hp := (S.toPricedSpace.price_le_of_le z hout hDn).trans hprice
  change S.toPricedSpace.price z (diagonal _ q * diagonal _ q) ≤
    S.toPricedSpace.price z (t * push π (unit K (J ⊕ Bool) N)) at hp
  rw [S.toPricedSpace.price_mul z (hn _) (hn _), S.toPricedSpace.price_mul z ht hne, hpush,
    S.delta_diagonal z _ (insert_nonempty ..) hq, S.delta_diagonal z R ⟨_,hi₀⟩ hq] at hp
  have ht' := (S.toPricedSpace.price_le_of_le z hin ht).trans_eq
    (S.delta_diagonal z A ⟨_, hRA hi₀⟩ hq)
  simp only [N, J, Fintype.card_coe] at hp
  linarith

/-- A fixed multiplicative overhead in the diagonal size contributes only a bounded additive
price. Comparing all positive sizes therefore compares the logarithmic rates. -/
theorem le_of_mul_log_le_mul_log_mul {a b : ℝ} {C : ℕ} (hC : 0 < C)
    (h : ∀ q : ℕ, 0 < q → a * Real.log q ≤ b * Real.log (C * q : ℕ)) : a ≤ b := by
  by_contra! bad
  obtain ⟨q, hq⟩ := exists_nat_gt (Real.exp (b * Real.log C / (a - b)))
  have hpos := (Real.exp_pos _).trans hq
  have bound := h q (by exact_mod_cast hpos)
  rw [Nat.cast_mul, Real.log_mul (by positivity) hpos.ne'] at bound
  have large := (div_lt_iff₀ (sub_pos.mpr bad)).mp ((Real.lt_log_iff_exp_lt hpos).mpr hq)
  linarith

omit [Fintype I] [Nonempty I] in
/-- The incremental diagonal rate of adding one site decreases as the original nonempty
family of sites grows. -/
theorem delta_image_insert_le [Infinite K] [Finite I] (z : I → Y) (R A : Finset I)
    (hR : R.Nonempty) (hRA : R ⊆ A) (j : I) :
    S.delta ((insert j A).image z) - S.delta (A.image z) ≤
      S.delta ((insert j R).image z) - S.delta (R.image z) := by
  obtain ⟨i, hi⟩ := hR
  suffices S.delta ((insert j A).image z) + S.delta (R.image z) - S.delta (A.image z) ≤
      S.delta ((insert j R).image z) by linarith
  let C := 2 * ((R.erase i).card + 1)
  apply le_of_mul_log_le_mul_log_mul (Nat.succ_pos C)
  intro q hq
  refine (S.price_increment_scaled z R A hRA i hi j hq).trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (S.delta_nonneg _))
  apply Nat.cast_le.mpr
  rw [Nat.succ_mul C]
  exact Nat.add_le_add (Nat.mul_le_mul_left C (Nat.sub_le q 1)) hq

/-- A diagonal supported at a single site has zero price. -/
theorem delta_singleton (x : Y) : S.delta {x} = 0 := by
  simpa using S.delta_pair x x

/-- Adding a site costs at most its incremental diagonal price on any nonempty subset. -/
theorem delta_insert_le [Infinite K] {R A : Finset Y} (hR : R.Nonempty) (hRA : R ⊆ A) (j : Y) :
    S.delta (insert j A) - S.delta A ≤ S.delta (insert j R) - S.delta R := by
  classical
  let U := insert j A
  let e : U → Y := Subtype.val
  have him (B : Finset Y) (hB : B ⊆ U) : (B.subtype (· ∈ U)).image e = B := by
    simpa only [map_eq_image] using! subtype_map_of_mem (p := (· ∈ U)) (s := B) (fun _ => @hB _)
  have hAU : A ⊆ U := subset_insert ..
  have hRU := hRA.trans hAU
  have hr : (R.subtype (· ∈ U)).Nonempty := image_nonempty.mp ((him R hRU).symm ▸ hR)
  have hh := S.delta_image_insert_le e _ _ hr (subtype_mono hRA) ⟨j, mem_insert_self ..⟩
  simpa only [image_insert, him A hAU, him R hRU] using hh

/-- Adding a whole finite set has diminishing cost, just as adding one site does. -/
theorem delta_union_le [Infinite K] {R A : Finset Y} (hR : R.Nonempty) (hRA : R ⊆ A)
    (F : Finset Y) :
    S.delta (A ∪ F) - S.delta A ≤ S.delta (R ∪ F) - S.delta R := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert j F _ ih =>
    have hinc := S.delta_insert_le (hR.mono (subset_union_left (s₂ := F)))
      (union_subset_union hRA Subset.rfl) j
    rw [union_insert, union_insert]
    linarith only [hinc, ih]

/-- **Submodularity of the diagonal price on intersecting sets**
[OpenAI2026EuclideanSpectrum, Copying a common label]. -/
theorem delta_submod [Infinite K] {A B : Finset Y} (h : (A ∩ B).Nonempty) :
    S.delta (A ∪ B) + S.delta (A ∩ B) ≤ S.delta A + S.delta B := by
  have hinc := S.delta_union_le h inter_subset_left B
  rw [union_eq_right.mpr inter_subset_right] at hinc
  linarith only [hinc]

/-- On an infinite field the Euclidean patch formula supplies the remaining diagonal-rate
condition for a spectral space. -/
theorem diagonalAxioms_of_patch [Infinite K]
    (hpatch : ∀ (k : ℕ) (C : Set (EuclideanSpace ℝ (Fin k))), Convex ℝ C →
      ∀ e : EuclideanSpace ℝ (Fin k) → Y,
        (∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y) →
        ∀ V : Finset (EuclideanSpace ℝ (Fin k)), V.Nonempty → ↑V ⊆ C →
          S.delta (V.image e) = Cslib.DiagonalRate.meanWidth V) :
    Cslib.DiagonalRate.Axioms S.delta :=
  ⟨fun _ _ _ hAB => S.delta_mono hAB, fun _ _ hAB => S.delta_submod hAB, hpatch⟩

end Cslib.PartyTensor.SpectralSpace
