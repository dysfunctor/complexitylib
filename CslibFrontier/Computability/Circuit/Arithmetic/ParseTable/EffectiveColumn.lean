/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.AdviceColumn
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.GraphAdviceResources
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Effective finite-field advice from signed coefficient closure

Sections 17–19 of [OpenAI2026HamiltonianPermanent] use the same field for slice
coefficients, compressed graph cuts and nonsingular displacement. A finite extension
of the selected prime field just above the largest of their three thresholds suffices.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open MvPolynomial Turing.MultiTapeTM.Universal.Signed

/-- Joint field-size threshold for displacement, section relations and compressed cuts. -/
@[expose] def graphAdviceFieldBudget (m s n : ℕ) : ℕ :=
  let h := Fintype.card (Param m s n)
  max (graphDisplacementFieldBudget m s n)
    (max (((2 * n) ^ h) ^ 2 + 1) ((2 * n) ^ h * ((n + 1) ^ m + h)))

/-- Polynomial bit bound for the common field threshold, in the number of parameters,
variables and degree. -/
@[expose] def graphAdviceGridBits (m s n : ℕ) : ℕ :=
  let h := Fintype.card (Param m s n)
  let u := graphRationalDegreeBudget m s n * (h + 2) + 2 * n + m + h + 8
  u * (2 * h + m + 5)

/-- The explicit grid used by the signed column has polynomial binary width. -/
theorem clog_graphAdviceFieldBudget_le (m s n : ℕ) :
    Nat.clog 2 (max (graphAdviceFieldBudget m s n) 1) ≤ graphAdviceGridBits m s n := by
  let h := Fintype.card (Param m s n)
  let R := graphRationalDegreeBudget m s n
  let u := R * (h + 2) + 2 * n + m + h + 8
  let B := 2 ^ u
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hB : 2 ≤ B := (Nat.pow_le_pow_right (by decide : 0 < 2) hu : 2 ^ 1 ≤ 2 ^ u)
  have hsmall {x : ℕ} (hx : x ≤ u) : x ≤ B := hx.trans (Nat.lt_two_pow_self (n := u)).le
  have hs (a : ℕ) : B ^ a + 1 ≤ B ^ (a + 1) := by
    have hpos : 0 < B ^ a := pow_pos (by omega) _
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left (B ^ a) hB]
  have hmono {a b : ℕ} (hab : a ≤ b) : B ^ a ≤ B ^ b :=
    Nat.pow_le_pow_right (by omega) hab
  apply (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
  change max (max ((h + 2) * (R * (h + 2) + 1) ^ (h + 1) + 1)
    (max (((2 * n) ^ h) ^ 2 + 1) ((2 * n) ^ h * ((n + 1) ^ m + h)))) 1 ≤
      2 ^ (u * (2 * h + m + 5))
  rw [pow_mul]
  have hR : R * (h + 2) + 1 ≤ B := hsmall (by dsimp [u]; omega)
  have hh : h + 2 ≤ B := hsmall (by dsimp [u]; omega)
  have hn : 2 * n ≤ B := hsmall (by dsimp [u]; omega)
  have hn' : n + 1 ≤ B := hsmall (by dsimp [u]; omega)
  refine max_le (max_le ?_ (max_le ?_ ?_)) (Nat.one_le_pow _ _ (by omega : 0 < B))
  · have h₁ := (Nat.pow_le_pow_left hR (h + 1))
    have h₂ := Nat.mul_le_mul hh h₁
    rw [← pow_succ'] at h₂
    exact ((Nat.add_le_add_right h₂ 1).trans (hs _)).trans (hmono (by omega))
  · rw [← pow_mul]
    exact ((Nat.add_le_add_right (Nat.pow_le_pow_left hn _) 1).trans (hs _)).trans
      (hmono (by omega))
  · have hm : (n + 1) ^ m ≤ B ^ (m + 1) := (Nat.pow_le_pow_left hn' _).trans (hmono (by omega))
    have hh' : h ≤ B ^ (m + 1) :=
      (show h ≤ B from by omega).trans (by simpa using hmono (show 1 ≤ m + 1 by omega))
    have hsum : (n + 1) ^ m + h ≤ B ^ (m + 1 + 1) := by
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left (B ^ (m + 1)) hB]
    have hprod := Nat.mul_le_mul (Nat.pow_le_pow_left hn h) hsum
    rw [← pow_add] at hprod
    exact hprod.trans (hmono (by omega))

noncomputable section

/-- Enumerate the finite set of output coordinates of a fixed degree. -/
local instance degreeIndexFintype (m n : ℕ) : Fintype (DegreeIndex m n) :=
  @Fintype.ofFinite _ (Finsupp.finite_of_degree_eq (σ := Fin m) n).to_subtype

/-- The cleared polynomials represented by all rows of a compressed graph. -/
abbrev GraphEvaluatorAdvice.equations {m s n : ℕ} {F : Type} [Field F]
    (a : GraphEvaluatorAdvice (Param m s n) F) (i : Param m s n) :=
  (a.rows i).equation a.chart i (a.displacement i)

/-- Take the first extension of the prime field larger than the grid threshold. -/
abbrev graphAdviceField (p m s n : ℕ) [Fact p.Prime] :=
  GaloisField p (Nat.log p (max (graphAdviceFieldBudget m s n) 1) + 1)

/-- The grid gives enough evaluation points and overshoots the threshold by at most
a factor of the chosen prime. -/
theorem graphAdviceField_card (p m s n : ℕ) [Fact p.Prime] :
    let D := graphAdviceFieldBudget m s n
    D < Nat.card (graphAdviceField p m s n) ∧
      Nat.card (graphAdviceField p m s n) ≤ p * max D 1 := by
  intro D
  rw [graphAdviceField, GaloisField.card _ _ (Nat.succ_ne_zero _)]
  refine ⟨(le_max_left D 1).trans_lt (Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt _), ?_⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))

/-- The field's bit width and basis dimension both fit in the grid budget. -/
theorem graphAdviceField_width {p P : ℕ} [Fact p.Prime] (m s n : ℕ) (hp : p ≤ 2 ^ P) :
    let F := graphAdviceField p m s n
    let K := P + graphAdviceGridBits m s n
    Nat.clog 2 (Nat.card F) ≤ K ∧ Module.finrank (ZMod p) F ≤ K := by
  intro F K
  have hc : Nat.card F ≤ 2 ^ K := by
    unfold K
    rw [pow_add]
    exact (graphAdviceField_card p m s n).2.trans (Nat.mul_le_mul hp
      ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mp (clog_graphAdviceFieldBudget_le m s n)))
  refine ⟨(Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hc, ?_⟩
  apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card (α := ZMod p),
    ZMod.card] at hc
  exact (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _).trans hc

/-- Compressed graph advice on the chosen grid yielding a disagreeing signed column. -/
def HasEffectiveGraphColumn.{v} (Q : Type*) [Fintype Q]
    {n s h : ℕ} (eParam : Param (n * 2) s n ≃ Fin h) (p : ℕ) [Fact p.Prime] : Prop :=
  let F := graphAdviceField p (n * 2) s n
  ∃ a : GraphEvaluatorAdvice (Param (n * 2) s n) F,
    HasSignedBinaryColumn.{0, v} Q (Module.finBasis (ZMod p) F) eParam
      (Equiv.refl _) a.equations (2 * n)

/-- The actual binary advice for the chosen column fits the graph-row and arithmetic-table
budgets, and the sum of cleared equation degrees is at most twice n per parameter. -/
theorem HasEffectiveGraphColumn.exists_encoded_advice.{v} {Q : Type*} [Fintype Q]
    {n s h p P : ℕ} [Fact p.Prime] {eParam : Param (n * 2) s n ≃ Fin h}
    (hc : HasEffectiveGraphColumn.{v} Q eParam p) (hp : p ≤ 2 ^ P) (hn : 1 ≤ n) :
    let m := n * 2
    let F := graphAdviceField p m s n
    let B := Module.finBasis (ZMod p) F
    let K := P + graphAdviceGridBits m s n
    let w := 5 * K
    let row := (h + 3) * (2 * w + 1)
    ∃ a : GraphEvaluatorAdvice (Param m s n) F,
      let g := a.equations
      HasSignedBinaryColumn.{0, v} Q B eParam (Equiv.refl _) g (2 * n) ∧
      (∑ i, (g i).totalDegree) ≤ h * (2 * n) ∧
      (encGraphEvaluatorAdvice (encBasisField B) a).length ≤
        2 * (Nat.clog 2 h + 1) + 1 + (2 * (h * (2 * row + 1)) + 1) + h * (2 * w + 1) ∧
      (basisArithmeticAdvice B).length ≤
        2 * (P + 1) + 1 + (K * K + 1) * (2 * (K * (2 * P + 1)) + 1) := by
  intro m F B K w row
  have he : Fintype.card (Param m s n) = h := (Fintype.card_congr eParam).trans (Fintype.card_fin h)
  obtain ⟨hK, hb⟩ := graphAdviceField_width m s n hp
  have hfield : ∀ t : F, (encBasisField B t).length ≤ w :=
    fun t => (length_encBasisField_le_card_width B t).trans (Nat.mul_le_mul_left 5 hK)
  obtain ⟨a, hcol⟩ := hc
  change GraphEvaluatorAdvice (Param m s n) F at a
  refine ⟨a, hcol, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ _ : Param m s n, 2 * n := Finset.sum_le_sum fun i _ =>
        (a.rows i).totalDegree_equation_le hn a.chart i (a.displacement i)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, he, nsmul_eq_mul, Nat.cast_id]
  · have ha := length_encGraphEvaluatorAdvice_le (encBasisField B) a hfield
    simpa only [he] using ha
  · have hbase : Nat.clog 2 p ≤ P := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hp
    apply (length_basisArithmeticAdvice_le B).trans
    gcongr

/-- Signed closure over any field of positive characteristic gives the bounded advice
column at that same prime, also when the original field omits the graph point. -/
theorem effective_binary_column_of_signed_coefficient_closure_charP
    {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {Q : Type*} [Fintype Q] {n s h : ℕ} (hn : 1 ≤ n)
    (eParam : Param (n * 2) s n ≃ Fin h)
    (hclosure : (fun v : DegreeIndex (n * 2) n =>
      (((rename (wordVariable n) (polynomial n)).coeff v.val : ℤ) : K)) ∈
      zeroLocus K (vanishingIdeal K (coefficientImage K (n * 2) s n))) :
    HasEffectiveGraphColumn Q eParam p := by
  classical
  let m := n * 2
  let D := graphAdviceFieldBudget m s n
  let c (v : DegreeIndex m n) := (rename (wordVariable n) (polynomial n)).coeff v.val
  let F := graphAdviceField p m s n
  let L := AlgebraicClosure K
  let : Algebra (ZMod p) L := ZMod.algebra _ _
  let ι : F →ₐ[ZMod p] L := IsAlgClosed.lift
  have hgt : D < Nat.card F := (graphAdviceField_card p m s n).1
  obtain ⟨j, P, _, hP⟩ := exists_graph_point_of_coefficientClosure m s n c
    (coefficientClosure_baseChange (K := L) m s n c hclosure)
  have he : Fintype.card (Param m s n) = h := (Fintype.card_congr eParam).trans (Fintype.card_fin h)
  have hg := (le_max_right _ _).trans_lt hgt
  obtain ⟨r, v, hcol⟩ := exists_binary_column_of_marked_graph_cut_budget (Q := Q)
    ι.toRingHom (Module.finBasis (ZMod p) F) eParam (Equiv.refl _) hn j P hP
    ((le_max_left _ _).trans_lt hgt) (he ▸ (le_max_left _ _).trans_lt hg)
    (he ▸ (le_max_right _ _).trans_lt hg)
  exact ⟨⟨j, r, v⟩, hcol⟩

/-- Signed closure in characteristic zero produces compressed graph advice and a signed
column over a finite field of size at most the chosen prime times the grid budget.
The extension degree is fixed by the budget and the selected prime. -/
theorem exists_effective_binary_column_of_signed_coefficient_closure
    {L₀ Q : Type*} [Field L₀] [CharZero L₀] [Fintype Q]
    {n s h : ℕ} (E : ℕ) (hE : 0 < E) (hn : 1 ≤ n)
    (eParam : Param (n * 2) s n ≃ Fin h)
    (hclosure : (fun v : DegreeIndex (n * 2) n =>
      (((rename (wordVariable n) (polynomial n)).coeff v.val : ℤ) : L₀)) ∈
      zeroLocus L₀ (vanishingIdeal L₀ (coefficientImage L₀ (n * 2) s n))) :
    let m := n * 2
    let h₀ := Fintype.card (Param m s n)
    let d := 2 * n - 1
    let B₀ := max 1 (max m (n * (s + 1) ^ 2))
    ∃ (p : ℕ) (hp : p.Prime),
      letI : Fact p.Prime := ⟨hp⟩
      p ≤ 2 ^ (2 * (Nat.clog 2 E + B₀ * d + (d + 1) * (h₀ + 1) * (h₀ + 1) * 3 + 8)) ∧
      ¬p ∣ E ∧ HasEffectiveGraphColumn Q eParam p := by
  classical
  intro m h₀ d B₀
  let c (v : DegreeIndex m n) := (rename (wordVariable n) (polynomial n)).coeff v.val
  obtain ⟨p, hp, hpb, hpE, hcl⟩ :=
    exists_prime_preserving_coefficient_closure m s n E hn hE c hclosure
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, ?_, hpE, ?_⟩
  · simpa only [h₀, card_param] using hpb
  exact effective_binary_column_of_signed_coefficient_closure_charP hn eParam
    (hcl (AlgebraicClosure (ZMod p)))

end

end Cslib.Circuits.Arithmetic.ParseTable
