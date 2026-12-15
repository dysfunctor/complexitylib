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
size `2^m`. The interpolation overhead is a constant factor in its size, so after dividing the
price by `m` it disappears. The resulting incremental inequality telescopes on intersecting
finite sets.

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
  congr 2
  ext y
  simp [ι]

private theorem mul_indicator (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] :
    (if a ∧ b then (1 : K) else 0) * (if c then 1 else 0) =
      if b ∧ c then (if a then 1 else 0) else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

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
    have ha : agree A (fun i => (x i).1) := by
      by_contra h
      exact hx (ite_eq_right h)
    exact ha _ (hRA (mem_of_mem_erase l.property)) _ (hRA hi₀)
  case refine_2 =>
    intro x
    constructor
    · rintro ⟨h, hall⟩
      refine ⟨h, fun (l : J) => ?_⟩
      exact hall l.val (mem_of_mem_erase l.property)
    · rintro ⟨h, h'⟩
      refine ⟨h, fun l hl => ?_⟩
      by_cases he : l = i₀
      · rw [he]
      · exact h' ⟨l, mem_erase.mpr ⟨he, hl⟩⟩
  let D := diagonal (K := K) (insert j A) q * diagonal (K := K) R q
  have hout : D ≤ t.withEntry (fun x => if keep x then t.entry x else 0) := by
    apply le_of_entry_eq (s := D) (t := t.withEntry fun x => if keep x then t.entry x else 0)
      (fun _ x => x)
    intro x
    change (if agree (insert j A) (fun i => (x i).1) then (1 : K) else 0) *
      (if agree R (fun i => (x i).2) then 1 else 0) =
      if keep x then (if agree A (fun i => (x i).1) then 1 else 0) else 0
    have hins : agree (insert j A) (fun i => (x i).1) ↔
        agree A (fun i => (x i).1) ∧ (x j).1 = (x i₀).1 := by
      refine ⟨fun h => ⟨fun a ha b hb => h _ (mem_insert_of_mem ha) _ (mem_insert_of_mem hb),
        h _ (mem_insert_self ..) _ (mem_insert_of_mem (hRA hi₀))⟩, ?_⟩
      intro ⟨ha, hj⟩ a h1 b h2
      have he (l : I) (hl : l ∈ insert j A) : (x l).1 = (x i₀).1 := by
        rcases mem_insert.mp hl with rfl | hl
        · exact hj
        · exact ha _ hl _ (hRA hi₀)
      exact (he a h1).trans (he b h2).symm
    have hres : agree R (fun i => (x i).2) ↔ ∀ k ∈ R, (x k).2 = (x i₀).2 :=
      ⟨fun h k hk => h _ hk _ hi₀, fun h i hi k hk => (h _ hi).trans (h _ hk).symm⟩
    simp only [hins, hres, keep]
    convert! mul_indicator (K := K) (agree A (fun i => (x i).1)) ((x j).1 = (x i₀).1)
      (∀ k ∈ R, (x k).2 = (x i₀).2) using 2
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
  have him : univ.image (z ∘ π) = (insert j R).image z := by
    ext y
    simp only [mem_image, mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨l, rfl⟩
      rcases l with l | b
      · exact ⟨_, mem_insert_of_mem (mem_of_mem_erase l.property), rfl⟩
      · cases b
        · exact ⟨_, mem_insert_of_mem hi₀, rfl⟩
        · exact ⟨_, mem_insert_self .., rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases mem_insert.mp hi with rfl | hi
      · exact ⟨.inr true, rfl⟩
      by_cases he : i = i₀
      · exact ⟨.inr false, by rw [he]; rfl⟩
      · exact ⟨.inl ⟨i, mem_erase.mpr ⟨he,hi⟩⟩, rfl⟩
  rw [him] at hpush
  have hne := push_entry_ne_zero π hunit
  have hp := (S.toPricedSpace.price_le_of_le z hout hDn).trans hprice
  change S.toPricedSpace.price z (diagonal _ q * diagonal _ q) ≤
    S.toPricedSpace.price z (t * push π (unit K (J ⊕ Bool) N)) at hp
  rw [S.toPricedSpace.price_mul z (hn _) (hn _), S.toPricedSpace.price_mul z ht hne, hpush,
    S.delta_diagonal z _ (insert_nonempty ..) hq, S.delta_diagonal z R ⟨_,hi₀⟩ hq] at hp
  have ht' := (S.toPricedSpace.price_le_of_le z hin ht).trans_eq
    (S.delta_diagonal z A ⟨_, hRA hi₀⟩ hq)
  have hc : Fintype.card J = (R.erase i₀).card := Fintype.card_coe _
  dsimp [N] at hp
  rw [hc] at hp
  linarith

omit [Fintype I] [Nonempty I] in
/-- The incremental diagonal rate of adding one site decreases as the original nonempty
family of sites grows. -/
theorem delta_image_insert_le [Infinite K] [Finite I] (z : I → Y) (R A : Finset I)
    (hR : R.Nonempty) (hRA : R ⊆ A) (j : I) :
    S.delta ((insert j A).image z) - S.delta (A.image z) ≤
      S.delta ((insert j R).image z) - S.delta (R.image z) := by
  obtain ⟨i, hi⟩ := hR
  let r := S.delta ((insert j R).image z)
  let a := S.delta ((insert j A).image z) + S.delta (R.image z) - S.delta (A.image z)
  let C := 2 * ((R.erase i).card + 1) + 1
  have hC : 0 < C := Nat.zero_lt_succ _
  have hr : 0 ≤ r := S.delta_nonneg _
  have hb (n : ℕ) : (n : ℝ) * ((a - r) * Real.log 2) ≤ r * Real.log C := by
    let q := 2 ^ n
    have hq : 0 < q := pow_pos (by decide) _
    have h := S.price_increment_scaled z R A hRA i hi j hq
    have hn : 2 * ((R.erase i).card + 1) * (q - 1) + 1 ≤ C * q := by
      dsimp [C]
      nlinarith [Nat.mul_le_mul_left (2 * ((R.erase i).card + 1)) (Nat.sub_le q 1)]
    have hlog := Real.log_le_log
      (by exact_mod_cast (Nat.zero_lt_succ (2 * ((R.erase i).card + 1) * (q - 1))))
      (by exact_mod_cast hn : (2 * ((R.erase i).card + 1) * (q - 1) + 1 : ℕ) ≤ (C * q : ℝ))
    have hq' : Real.log (q : ℝ) = n * Real.log 2 := by simp [q, Real.log_pow]
    rw [Real.log_mul (by exact_mod_cast hC.ne') (by exact_mod_cast hq.ne')] at hlog
    have hh : a * Real.log q ≤ r * (Real.log C + Real.log q) :=
      h.trans (mul_le_mul_of_nonneg_left hlog hr)
    rw [hq'] at hh
    linarith
  suffices a ≤ r by dsimp [a, r] at this; linarith
  by_contra! h
  have hx := mul_pos (sub_pos.mpr h) (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  obtain ⟨n, hn⟩ := exists_nat_gt (r * Real.log C / ((a - r) * Real.log 2))
  exact (not_lt_of_ge (hb n)) ((div_lt_iff₀ hx).mp hn)

/-- Adding a site costs at most its incremental diagonal price on any nonempty subset. -/
theorem delta_insert_le [Infinite K] {R A : Finset Y} (hR : R.Nonempty) (hRA : R ⊆ A) (j : Y) :
    S.delta (insert j A) - S.delta A ≤ S.delta (insert j R) - S.delta R := by
  classical
  let U := insert j A
  let e : U → Y := Subtype.val
  let pre (B : Finset Y) := (univ : Finset U).filter fun i => e i ∈ B
  have him (B : Finset Y) (hB : B ⊆ U) : (pre B).image e = B := by
    ext b
    simp only [pre, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨i, hi, he⟩ => he ▸ hi, fun hb => ⟨⟨b, hB hb⟩, hb, rfl⟩⟩
  have hAU : A ⊆ U := subset_insert ..
  have hRU := hRA.trans hAU
  obtain ⟨p, hp⟩ := hR
  let j' : U := ⟨j, mem_insert_self ..⟩
  have : Nonempty U := ⟨j'⟩
  have hr : (pre R).Nonempty := ⟨⟨p, hRU hp⟩, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
  have hh := S.delta_image_insert_le e (pre R) (pre A) hr
    (fun i hi => mem_filter.mpr ⟨mem_univ _, hRA (mem_filter.mp hi).2⟩) j'
  simpa only [image_insert, him A hAU, him R hRU] using hh

/-- **Submodularity of the diagonal price on intersecting sets**
[OpenAI2026EuclideanSpectrum, Copying a common label]. -/
theorem delta_submod [Infinite K] {A B : Finset Y} (h : (A ∩ B).Nonempty) :
    S.delta (A ∪ B) + S.delta (A ∩ B) ≤ S.delta A + S.delta B := by
  let R := A ∩ B
  have hRA : R ⊆ A := inter_subset_left
  have hRB : R ⊆ B := inter_subset_right
  have hb (F : Finset Y) :
      S.delta (A ∪ F) - S.delta A ≤ S.delta (R ∪ F) - S.delta R := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert j F _ ih =>
      have hinc := S.delta_insert_le (h.mono (subset_union_left (s₂ := F)))
        (show R ∪ F ⊆ A ∪ F from union_subset_union hRA (Subset.rfl)) j
      rw [union_insert, union_insert]
      linarith
  have := hb B
  rw [union_eq_right.mpr hRB] at this
  change S.delta (A ∪ B) + S.delta R ≤ _
  linarith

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
