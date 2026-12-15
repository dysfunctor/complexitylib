/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.GraphJacobian
public import CslibFrontier.Computability.Circuit.Arithmetic.Synthesis

/-!
# Shared arithmetic evaluation of the parse table

The scalar parse-table evaluator appends one layer per degree. Each layer uses
the already computed entries of smaller degree, so the arithmetic gate count is
polynomial. This is the evaluation-circuit step of Section 17 of
[OpenAI2026HamiltonianPermanent].
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open MvPolynomial Finset Synthesis

variable {K : Type*} [CommRing K] {m s n N : ℕ}

private noncomputable def tableValue (param : Param m s n → Fin N) (y : Fin m → K)
    (d : ℕ) (g : Fin (s + 1)) (x : Fin N → K) : K :=
  eval₂Hom (spec (x ∘ param)) y (table m s n d g)

private theorem tableValue_one (param : Param m s n → Fin N) (y : Fin m → K)
    (g : Fin (s + 1)) (x : Fin N → K) :
    tableValue param y 1 g x = ∑ i, x (param (.inl (g, i))) * y i := by
  simp [tableValue, table_one, spec]

private theorem tableValue_add_two (param : Param m s n → Fin N) (y : Fin m → K)
    (d : ℕ) (g : Fin (s + 1)) (x : Fin N → K) :
    tableValue param y (d + 2) g x = ∑ p : Fin (d + 1) × Fin (s + 1) × Fin (s + 1),
      x (param (.inr (g, deg n (d + 2), deg n (p.1 + 1), p.2.1, p.2.2))) *
        tableValue param y (p.1 + 1) p.2.1 x * tableValue param y (d + 1 - p.1) p.2.2 x := by
  simp [tableValue, table_add_two, spec, Fintype.sum_prod_type]

private def tablePrefix (param : Param m s n → Fin N) (y : Fin m → K) (d : ℕ) :
    Set ((Fin N → K) → K) :=
  {f | ∃ e ≤ d, ∃ g, f = tableValue param y e g}

private theorem prefix_mem (param : Param m s n → Fin N) (y : Fin m → K)
    {e d : ℕ} (he : e ≤ d) (g : Fin (s + 1)) :
    tableValue param y e g ∈ tablePrefix param y d := ⟨e, he, g, rfl⟩

private theorem synthesizeTableDegree (param : Param m s n → Fin N) (y : Fin m → K)
    {S : Set ((Fin N → K) → K)} (hx : inputs N ⊆ S) (hz : (fun _ => 0) ∈ S)
    (hy : ∀ i, (fun _ => y i) ∈ S) (d : ℕ) (hd : d + 1 ≤ n)
    (hprev : tablePrefix param y d ⊆ S) (g : Fin (s + 1)) :
    Synthesis (arithInterpretation K) S {tableValue param y (d + 1) g}
      (2 * m + 3 * n * (s + 1) ^ 2) := by
  have hinput (i : Param m s n) : (fun x => x (param i)) ∈ S := hx ⟨param i, rfl⟩
  cases d with
  | zero =>
    have h := Synthesis.arith_sum (constant := (id : K → K)) univ
      (fun i x => x (param (.inl (g, i))) * y i) (fun _ : Fin m => 1) hz
      (fun i _ => Synthesis.arith_mul (hinput (.inl (g, i))) (hy i))
    have ht : tableValue param y 1 g = fun x => ∑ i, x (param (.inl (g, i))) * y i :=
      funext (tableValue_one param y g)
    rw [Nat.zero_add, ht]
    refine h.mono Set.Subset.rfl Set.Subset.rfl ?_
    simp only [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
    rw [mul_comm m 2]
    exact Nat.le_add_right _ _
  | succ d =>
    let J := Fin (d + 1) × Fin (s + 1) × Fin (s + 1)
    let term (q : J) (x : Fin N → K) :=
      x (param (.inr (g, deg n (d + 2), deg n (q.1 + 1), q.2.1, q.2.2))) *
        tableValue param y (q.1 + 1) q.2.1 x * tableValue param y (d + 1 - q.1) q.2.2 x
    have hterm (q : J) : Synthesis (arithInterpretation K) S {term q} 2 := by
      have hq := q.1.isLt
      have hleft := hprev (prefix_mem param y (e := q.1 + 1) (by omega) q.2.1)
      have hright := hprev (prefix_mem param y (e := d + 1 - q.1) (by omega) q.2.2)
      exact (Synthesis.arith_mul (constant := (id : K → K)) (hinput _) hleft).trans
        (Synthesis.arith_mul (Set.mem_union_right _ rfl) (Set.mem_union_left _ hright))
    have h := Synthesis.arith_sum (constant := (id : K → K)) univ term
      (fun _ => 2) hz (fun q _ => hterm q)
    rw [show tableValue param y (d + 1 + 1) g = fun x => ∑ q, term q x from
      funext (tableValue_add_two param y d g)]
    refine h.mono Set.Subset.rfl Set.Subset.rfl ?_
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Nat.nsmul_eq_mul, J]
    calc
      _ = 3 * (d + 1) * (s + 1) ^ 2 := by ring
      _ ≤ 3 * n * (s + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ ≤ _ := Nat.le_add_left _ _

private theorem synthesizeTablePrefix (param : Param m s n → Fin N) (y : Fin m → K)
    {S : Set ((Fin N → K) → K)} (hx : inputs N ⊆ S) (hz : (fun _ => 0) ∈ S)
    (hy : ∀ i, (fun _ => y i) ∈ S) (d : ℕ) (hd : d ≤ n) :
    Synthesis (arithInterpretation K) S (tablePrefix param y d)
      (d * ((s + 1) * (2 * m + 3 * n * (s + 1) ^ 2))) := by
  induction d with
  | zero =>
    rw [Nat.zero_mul]
    apply Synthesis.of_subset
    rintro _ ⟨e, he, g, rfl⟩
    obtain rfl : e = 0 := Nat.eq_zero_of_le_zero he
    have ht : tableValue param y 0 g = fun _ => 0 := by
      funext x
      rw [tableValue, table, map_zero]
    rw [ht]
    exact hz
  | succ d ih =>
    have hstep := Synthesis.family (I := arithInterpretation K)
      (tableValue param y (d + 1)) (fun _ => 2 * m + 3 * n * (s + 1) ^ 2)
      (fun g => synthesizeTableDegree param y
        (hx.trans Set.subset_union_left) (Set.mem_union_left _ hz)
        (fun i => Set.mem_union_left _ (hy i)) d hd Set.subset_union_right g)
    have h := (ih (Nat.le_of_succ_le hd)).comp hstep
    refine h.mono Set.Subset.rfl ?_ ?_
    · rintro _ ⟨e, he, g, rfl⟩
      by_cases hle : e ≤ d
      · exact Set.mem_union_left _ (prefix_mem param y hle g)
      · obtain rfl : e = d + 1 := by omega
        exact Set.mem_union_right _ ⟨g, rfl⟩
    · simp only [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
      rw [Nat.succ_mul d]

/-- Scalar evaluation of the degree-`n` parse-table output uses one circuit of
polynomial size. The specialization values are field constants. Lower degrees
are shared across all later rows. -/
theorem exists_scalar_table_evaluation_circuit (param : Param m s n → Fin N) (y : Fin m → K) :
    ∃ c : Circuit (arithSignature K) N 1,
      c.Computes (arithInterpretation K)
        (single (fun x => eval₂Hom (spec (x ∘ param)) y (table m s n n (Fin.last s)))) ∧
      c.size ≤ 1 + m + n * ((s + 1) * (2 * m + 3 * n * (s + 1) ^ 2)) := by
  let Z : Set ((Fin N → K) → K) := {fun _ => 0}
  let Y := Set.range (fun i : Fin m => (fun _ : Fin N → K => y i))
  have h0 : Synthesis (arithInterpretation K) (inputs N) Z 1 :=
    Synthesis.arith_const (constant := id) 0
  have hy : Synthesis (arithInterpretation K) (inputs N) Y m := by
    simpa only [Y, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_one] using
      Synthesis.family (I := arithInterpretation K) (fun i (_ : Fin N → K) => y i) (fun _ => 1)
        (fun i => Synthesis.arith_const (constant := id) (y i))
  have hz' : (fun _ : Fin N → K => 0) ∈ inputs N ∪ (Z ∪ Y) :=
    Set.mem_union_right _ (Set.mem_union_left _ rfl)
  have hy' (i : Fin m) : (fun _ : Fin N → K => y i) ∈ inputs N ∪ (Z ∪ Y) :=
    Set.mem_union_right _ (Set.mem_union_right _ (show _ ∈ Y from ⟨i, rfl⟩))
  have h := (h0.union hy).trans (synthesizeTablePrefix param y
    Set.subset_union_left hz' hy' n le_rfl)
  exact (h.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr (prefix_mem param y le_rfl _))
    le_rfl).exists_circuit

private theorem addSynth {S : Set ((Fin N → K) → K)} {f g : (Fin N → K) → K} {a b : ℕ}
    (hf : Synthesis (arithInterpretation K) S {f} a)
    (hg : Synthesis (arithInterpretation K) S {g} b) :
    Synthesis (arithInterpretation K) S {fun x => f x + g x} (a + b + 1) :=
  hf.combine hg (Synthesis.arith_add (constant := id) (by simp) (by simp))

private theorem mulSynth {S : Set ((Fin N → K) → K)} {f g : (Fin N → K) → K} {a b : ℕ}
    (hf : Synthesis (arithInterpretation K) S {f} a)
    (hg : Synthesis (arithInterpretation K) S {g} b) :
    Synthesis (arithInterpretation K) S {fun x => f x * g x} (a + b + 1) :=
  hf.combine hg (Synthesis.arith_mul (constant := id) (by simp) (by simp))

section CutEvaluator

variable {F : Type*} [Field F] [Fintype (DegreeIndex m n)]

private theorem synthesizeGraphCutSuffix (e : Option (Param m s n) → Fin N)
    (r : GraphCutAdvice (Param m s n) F) (j : Option (Param m s n)) (i : Param m s n) (v : F)
    {S : Set ((Fin N → F) → F)} (hx : inputs N ⊆ S) (hzero : (fun _ => 0) ∈ S)
    (hone : (fun _ => 1) ∈ S)
    (hT : tableValue (e ∘ some) (fun l => r.base ^ ((n + 1) ^ (l : ℕ))) n (Fin.last s) ∈ S) :
    Synthesis (arithInterpretation F) S
      {fun x => eval (x ∘ e) (r.equation j i v)} (3 * Fintype.card (Param m s n) + 12) := by
  let δ (x : Fin N → F) := j.elim 1 (x ∘ e ∘ some)
  let U (l : Param m s n) (x : Fin N → F) := if j = some l then 1 else x (e (some l))
  let Z (x : Fin N → F) := x (e none)
  have hδ : δ ∈ S := by
    cases j with
    | none => exact hone
    | some a => exact hx ⟨e (some a), rfl⟩
  have hU (l : Param m s n) : U l ∈ S := by
    by_cases h : j = some l
    · simpa [U, h] using hone
    · simpa [U, h] using hx ⟨e (some l), rfl⟩
  have hZ : Z ∈ S := hx ⟨e none, rfl⟩
  have hlinear : Synthesis (arithInterpretation F) S
      {fun x => ∑ l : Param m s n, r.linear l * U l x}
      (Fintype.card (Param m s n) * 3) := by
    change Synthesis (arithInterpretationWith F id) S {fun x => ∑ l, r.linear l * U l x}
      (Fintype.card (Param m s n) * (2 + 1))
    simpa only [sum_const, card_univ, Nat.nsmul_eq_mul] using
      Synthesis.arith_sum (constant := id) univ (fun l x => r.linear l * U l x)
        (fun _ => 2) hzero (fun l _ =>
          mulSynth (Synthesis.arith_const (constant := id) (r.linear l)) (Synthesis.of_mem (hU l)))
  have hmain := mulSynth (Synthesis.of_mem hδ)
    (addSynth (Synthesis.of_mem hT) (Synthesis.arith_const (constant := id) (-r.offset)))
  have haffine := addSynth
    (mulSynth (Synthesis.arith_const (constant := id) r.constant) (Synthesis.of_mem hδ)) hlinear
  have htail := mulSynth (Synthesis.of_mem hZ)
    (addSynth (Synthesis.of_mem (hU i))
      (mulSynth (Synthesis.arith_const (constant := id) (-v)) (Synthesis.of_mem hδ)))
  have hs := addSynth (addSynth hmain haffine) htail
  refine hs.mono Set.Subset.rfl ?_ (by omega)
  apply Set.singleton_subset_iff.mpr
  rw [Set.mem_singleton_iff]
  funext x
  have he : x ∘ e = fun o : Option (Param m s n) =>
      o.elim (Z x) (x ∘ e ∘ some) := by
    funext o
    cases o <;> rfl
  rw [he, GraphCutAdvice.eval_equation]
  simp [δ, U, tableValue, sub_eq_add_neg]

/-- A cleared graph cut row has a division-free arithmetic circuit of the
displayed size. It uses the specialized table values as constants and shares
all lower-degree table entries within the row. -/
theorem GraphCutAdvice.exists_evaluation_circuit (e : Option (Param m s n) → Fin N)
    (r : GraphCutAdvice (Param m s n) F) (j : Option (Param m s n)) (i : Param m s n) (v : F) :
    ∃ c : Circuit (arithSignature F) N 1,
      c.Computes (arithInterpretation F) (single (fun x => eval (x ∘ e) (r.equation j i v))) ∧
      c.size ≤ 2 + m + n * ((s + 1) * (2 * m + 3 * n * (s + 1) ^ 2)) +
        (3 * Fintype.card (Param m s n) + 12) := by
  let Z : Set ((Fin N → F) → F) := {fun _ => 0}
  let U : Set ((Fin N → F) → F) := {fun _ => 1}
  let y (l : Fin m) := r.base ^ ((n + 1) ^ (l : ℕ))
  let Y := Set.range (fun l : Fin m => (fun _ : Fin N → F => y l))
  let S := inputs N ∪ ((Z ∪ U) ∪ Y)
  have hz : Synthesis (arithInterpretation F) (inputs N) Z 1 :=
    Synthesis.arith_const (constant := id) 0
  have hu : Synthesis (arithInterpretation F) (inputs N) U 1 :=
    Synthesis.arith_const (constant := id) 1
  have hy : Synthesis (arithInterpretation F) (inputs N) Y m := by
    simpa only [Y, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_one] using
      Synthesis.family (I := arithInterpretation F) (fun l (_ : Fin N → F) => y l) (fun _ => 1)
        (fun l => Synthesis.arith_const (constant := id) (y l))
  have hx : inputs N ⊆ S := Set.subset_union_left
  have hz' : (fun _ : Fin N → F => 0) ∈ S :=
    Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_left _ rfl))
  have hu' : (fun _ : Fin N → F => 1) ∈ S :=
    Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_right _ rfl))
  have hy' (l : Fin m) : (fun _ : Fin N → F => y l) ∈ S :=
    Set.mem_union_right _ (Set.mem_union_right _ (show _ ∈ Y from ⟨l, rfl⟩))
  have htable := synthesizeTablePrefix (e ∘ some) y hx hz' hy' n le_rfl
  have hh := ((hz.union hu).union hy).comp htable
  have ht : tableValue (e ∘ some) y n (Fin.last s) ∈ tablePrefix (e ∘ some) y n :=
    prefix_mem _ _ le_rfl _
  have hs := synthesizeGraphCutSuffix e r j i v (S := S ∪ tablePrefix (e ∘ some) y n)
    (hx.trans Set.subset_union_left) (Set.mem_union_left _ hz') (Set.mem_union_left _ hu')
    (Set.mem_union_right _ ht)
  apply Synthesis.exists_circuit
  apply hh.trans
  simpa only [S, Set.union_assoc] using hs

end CutEvaluator

end Cslib.Circuits.Arithmetic.ParseTable
