/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Characters
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Invariant
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Polynomial calculus on local flow substitutions

Multiply the substituted proof line by the pin indicator, then take phase-weighted
Fourier class sums. Their kernel is stable under every permitted multiplication.
The proof uses `PC.IsProof.mem_of_degree_le` and descends from a cyclotomic extension.

## Main results

* `over_field` excludes bounded-degree refutations when the alphabet size
  is invertible in the coefficient field.
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset MvPolynomial

/-- A sum which cancels inside each class still vanishes if the weights change
by a common factor on the contributing part of each class. -/
private theorem sum_vanishes {I J K : Type*} [Fintype I] [Finite J] [DecidableEq J] [Field K]
    (cls : I → J) (f w u : I → K) (hw : ∀ i, w i ≠ 0)
    (hzero : ∀ j, ∑ i with cls i = j, f i * w i = 0)
    (hratio : ∀ i j, f i ≠ 0 → f j ≠ 0 → cls i = cls j → u i * w j = w i * u j) :
    ∑ i, f i * u i = 0 := by
  let := Fintype.ofFinite J
  rw [← sum_fiberwise univ cls]
  refine sum_eq_zero fun j _ => ?_
  by_cases e : ∃ t, cls t = j ∧ f t ≠ 0
  · obtain ⟨t, ht, hft⟩ := e
    apply mul_right_cancel₀ (hw t)
    calc
      _ = (∑ i with cls i = j, f i * w i) * u t := by
        rw [sum_mul, sum_mul]
        refine sum_congr rfl fun i hi => ?_
        by_cases h : f i = 0
        · simp [h]
        rw [mul_assoc, hratio i t h hft ((mem_filter.mp hi).2.trans ht.symm), mul_assoc]
      _ = _ := by rw [hzero, zero_mul, zero_mul]
  · refine sum_eq_zero fun i hi => ?_
    have hf : f i = 0 := by
      by_contra h
      exact e ⟨i, (mem_filter.mp hi).2, h⟩
    rw [hf, zero_mul]

/-- Fourier form of the invariant step. The class and phase hypotheses need
only hold for the exponents present in the current line. -/
private theorem shift_vanishes {I J K : Type*} [Fintype I] [Finite J] [DecidableEq J] [Field K]
    (cls : I → J) (w f : I → K) (shift : I → I) (hw : ∀ i, w i ≠ 0)
    (hzero : ∀ j, ∑ i with cls i = j, f i * w i = 0)
    (hshift : ∀ i j, f i ≠ 0 → f j ≠ 0 → cls i = cls j →
      cls (shift i) = cls (shift j) ∧ w (shift i) * w j = w i * w (shift j))
    (j : J) : ∑ i with cls (shift i) = j, f i * w (shift i) = 0 := by
  simp only [sum_filter, ← mul_ite_zero]
  refine sum_vanishes cls f w (fun i => if cls (shift i) = j then w (shift i) else 0)
    hw hzero ?_
  intro a b ha hb he
  obtain ⟨h₁, h₂⟩ := hshift a b ha hb he
  rw [h₁]
  split
  · exact h₂
  · rw [mul_zero, zero_mul]

/-- A proof that a projection kernel excludes all PC refutations at the cap.
The only obligations are input vanishing, multiplication closure and normalization. -/
private theorem pc_safe {V K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {F : List (MvPolynomial V K)} {D : ℕ} (R : MvPolynomial V K →ₗ[K] W)
    (hone : R 1 ≠ 0)
    (hF : ∀ p ∈ F, p.totalDegree ≤ D → R p = 0)
    (hmul : ∀ v p, R p = 0 → (X v * p).totalDegree ≤ D → R (X v * p) = 0) :
    ¬ PC.RefutableInDegree F D := by
  rintro ⟨ls, hls, h1, hd⟩
  exact hone (hls.mem_of_degree_le hd (LinearMap.ker R) hF hmul 1 h1)

/-- PC nonrefutation from a local character expansion and a phase-consistent shift
rule. Here `coeff p` expands the product of the conditioning indicator with the
substitution of `p`. The output coordinates of `R` are the class sums. -/
private theorem pc_safe_of_character_expansion {V I J K : Type*}
    [Fintype I] [Finite J] [DecidableEq J] [Field K]
    {F : List (MvPolynomial V K)} {D : ℕ}
    (R : MvPolynomial V K →ₗ[K] (J → K)) (coeff : MvPolynomial V K → I → K)
    (cls : I → J) (w : I → K) (hw : ∀ i, w i ≠ 0)
    (spectrum : V → Finset I) (amp : V → I → K) (shift : I → I → I)
    (hone : R 1 ≠ 0)
    (hF : ∀ p ∈ F, p.totalDegree ≤ D → R p = 0)
    (hR : ∀ p j, R p j = ∑ i with cls i = j, coeff p i * w i)
    (hprod : ∀ v p j, R (X v * p) j =
      ∑ a ∈ spectrum v, amp v a * ∑ i with cls (shift a i) = j, coeff p i * w (shift a i))
    (hshift : ∀ v p, (X v * p).totalDegree ≤ D → ∀ a ∈ spectrum v,
      ∀ i t, coeff p i ≠ 0 → coeff p t ≠ 0 → cls i = cls t →
      cls (shift a i) = cls (shift a t) ∧ w (shift a i) * w t = w i * w (shift a t)) :
    ¬ PC.RefutableInDegree F D := by
  refine pc_safe R hone hF ?_
  intro v p hp hd
  funext j
  rw [hprod, Pi.zero_apply]
  refine sum_eq_zero fun a ha => ?_
  have hz (y) : ∑ i with cls i = y, coeff p i * w i = 0 := by
    rw [← hR, hp, Pi.zero_apply]
  rw [shift_vanishes cls w (coeff p) (shift a) hw hz (hshift v p hd a ha) j, mul_zero]

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset MvPolynomial

variable {L : Board} {D : ℕ} {S : Finset (V L)} {R K ι : Type*} [CommRing R] [Field K]

open scoped Classical in
private noncomputable def pin (S : Finset (V L)) (z x : Flow L R) : K :=
  if OnPins S (x - z) then 1 else 0

private noncomputable def substAt (S : Finset (V L)) (z : Flow L R) (u : ι → Flow L R → K) :
    MvPolynomial ι K →ₗ[K] (Flow L R → K) where
  toFun p x := pin S z x * eval (fun v => u v x) p
  map_add' p q := by ext; simp [mul_add]
  map_smul' k p := by ext; simp [smul_eq_C_mul, mul_left_comm]

open scoped Classical in
private theorem subst_local {T : Finset (V L)} {z : Flow L R} (u : ι → Flow L R → K)
    {p : MvPolynomial ι K} (h : Depends T (fun x => eval (fun v => u v x) p)) :
    Depends (S ∪ T) (substAt S z u p) := by
  intro x y he
  have eq : OnPins S (x - z) ↔ OnPins S (y - z) := by
    rw [onPins_iff, onPins_iff]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    apply forall_congr'
    intro hij
    rw [he i j (hij.imp (mem_union_left T) (mem_union_left T))]
  have ev := h x y fun i j hij => he i j (hij.imp (mem_union_right S) (mem_union_right S))
  simp [substAt, pin, eq, ev]

variable [Fintype R] (χ : AddChar R K)

private theorem local_coeff (hi : Function.Injective χ) (z : Flow L R) (u : ι → Flow L R → K)
    (owner : ι → V L) (hu : ∀ v, Depends {owner v} (u v))
    (p : MvPolynomial ι K) (a : Flow L R) (ha : transform χ (substAt S z u p) a ≠ 0) :
    Local S p.totalDegree a := by
  have he := congrArg (fun q => transform χ (substAt S z u q) a) p.as_sum
  simp only [map_sum] at he
  rw [he] at ha
  rw [Finset.sum_apply] at ha
  obtain ⟨m, hm, hn⟩ := exists_ne_zero_of_sum_ne_zero ha
  refine ⟨m.support.image owner, card_image_le.trans (le_trans ?_ (le_totalDegree hm)), ?_⟩
  · have hb : ∑ i ∈ m.support, 1 ≤ ∑ i ∈ m.support, m i :=
      sum_le_sum fun i h => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)
    simpa [Finsupp.sum] using hb
  · refine supported χ hi (subst_local u ?_) _ hn
    intro x y h
    dsimp only
    rw [eval_monomial, eval_monomial]
    congr 1
    unfold Finsupp.prod
    refine prod_congr rfl fun v hv => ?_
    have ho := mem_image_of_mem owner hv
    have ev := hu v x y (fun i j hij =>
      h i j (hij.imp (fun e => by rw [mem_singleton.mp e]; exact ho)
        (fun e => by rw [mem_singleton.mp e]; exact ho)))
    simp only [ev]

private theorem shift_local (hi : Function.Injective χ) (z : Flow L R) (u : ι → Flow L R → K)
    (owner : ι → V L) (hu : ∀ v, Depends {owner v} (u v))
    (v : ι) (p : MvPolynomial ι K) (hd : (X v * p).totalDegree ≤ D)
    {a d : Flow L R} (ha : transform χ (substAt S z u p) a ≠ 0)
    (hd' : transform χ (u v) d ≠ 0) : Local S D a ∧ Local S D (d + a) := by
  have hp : p ≠ 0 := by rintro rfl; simp at ha
  rw [totalDegree_mul_of_isDomain (X_ne_zero _) hp, totalDegree_X] at hd
  obtain ⟨T, ht, h⟩ := local_coeff χ hi z u owner hu p a ha
  refine ⟨⟨T, by omega, h⟩, insert (owner v) T, ?_, ?_⟩
  · have := card_insert_le (owner v) T
    omega
  · intro x y hx hy e
    simp only [mem_union, mem_insert, not_or] at hx hy
    have hz := supported χ hi (hu v) d hd' x y (by simp [hx.2.1]) (by simp [hy.2.1]) e
    have ha' := h x y (by simp [hx.1, hx.2.2]) (by simp [hy.1, hy.2.2]) e
    simp [hz, ha']

open scoped Classical in
/-- Each input equation may use its own corrected charge. No Fourier or kernel assumptions
are required from the encoding. The character is on the additive alphabet. -/
private theorem pc_lower_bound (hi : Function.Injective χ) (hn : (Fintype.card R : K) ≠ 0)
    (h : Room S D) {b : V L → R} {z : Flow L R} (hz : Near S b z)
    (u : ι → Flow L R → K) (owner : ι → V L) (hu : ∀ v, Depends {owner v} (u v))
    (F : List (MvPolynomial ι K))
    (laws : ∀ p ∈ F, p.totalDegree ≤ D → ∃ T : Finset (V L), #T ≤ D ∧
      Depends T (fun x => eval (fun v => u v x) p) ∧
      ∃ g ∈ L.core (S ∪ T), ∀ x, Valid x → div x = defect b g → OnPins S (x - z) →
        eval (fun v => u v x) p = 0) :
    ¬ PC.RefutableInDegree F D := by
  obtain ⟨w, nw, pw, sw⟩ := phase_rule h (phase χ b)
    (fun p => char_nonzero χ _) (by
      intro p q
      simp [phase, add_mul, sum_add_distrib, AddChar.map_add_eq_mul])
  let C := (transform χ).comp (substAt S z u)
  let P : MvPolynomial ι K →ₗ[K] (Set (Flow L R) → K) :=
    { toFun := fun p j => ∑ i with fiber i = j, C p i * w i
      map_add' := by
        intro p q
        funext j
        simp [add_mul, sum_add_distrib]
      map_smul' := by
        intro t p
        funext j
        simp [mul_sum, mul_assoc] }
  refine pc_safe_of_character_expansion P C fiber w nw
    (fun v => univ.filter fun a => transform χ (u v) a ≠ 0) (fun v => transform χ (u v))
    (· + ·) ?_ ?_ (fun _ _ => rfl) ?_ ?_
  · intro hp
    obtain ⟨hv, g, hg, hd⟩ := hz
    have hc : Depends (∅ : Finset (V L)) (fun x => eval (fun v => u v x) 1) := by
      intro x y _
      simp
    have hm := mass χ hi h (T := ∅) (by simp) (g := g) (by simpa using hg)
      hv hd w pw (C 1) (supported χ hi (subst_local u hc))
    have he : (∑ i with fiber i = fiber 0, C 1 i * w i) = 0 :=
      congrFun hp (fiber 0)
    rw [he, zero_mul] at hm
    have eq (y : cycles L R) : value χ (C 1) (z + y.val) =
        if OnPins S y.val then 1 else 0 := by
      unfold C
      rw [LinearMap.comp_apply, inversion χ hi hn]
      simp [substAt, pin]
    simp_rw [eq] at hm
    exact (mul_ne_zero (nw 0) (pin_count (S := S) hn)) hm
  · intro p hp hd
    obtain ⟨T, ht, he, g, hg, law⟩ := laws p hp hd
    obtain ⟨x, hx, dx⟩ := route (S := ∅) (b := b) (by simpa using L.pos)
      (by simp [L.full]) (g := g) (by simp [L.full])
    have vx : Valid x := fun i j e => hx i j (fun a => e a.2.2)
    funext j
    refine cancel χ hi hn h ht hg vx dx w pw (C p) (supported χ hi (subst_local u he)) ?_ j
    intro y
    change value χ (transform χ (substAt S z u p)) (x + y.val) = 0
    rw [inversion χ hi hn]
    have vy : Valid (x + y.val) := fun i j e => by simp [vx i j e, y.property.1 i j e]
    have dy : div (x + y.val) = defect b g := by rw [div_add, dx, y.property.2, add_zero]
    by_cases e : OnPins S (x + y.val - z)
    · simp [substAt, law _ vy dy e]
    · simp [substAt, pin, e]
  · intro v p j
    have he : substAt S z u (X v * p) = fun x => u v x * substAt S z u p x := by
      funext x
      simp [substAt, mul_left_comm]
    change (∑ i with fiber i = j, transform χ (substAt S z u (X v * p)) i * w i) = _
    rw [he]
    exact weighted_product χ hi hn (u v) (substAt S z u p) w j
  · intro v p hd d hd' i t fi ft e
    have a := shift_local χ hi z u owner hu v p hd fi (mem_filter.mp hd').2
    have c := shift_local χ hi z u owner hu v p hd ft (mem_filter.mp hd').2
    exact sw i t d a.1 c.1 a.2 c.2 e

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset MvPolynomial

variable {L : Board} {D : ℕ} {S : Finset (V L)} {K E ι : Type*} [Field K] [Field E]

private theorem extend_pc (e : K →+* E) {F : List (MvPolynomial ι K)}
    (h : PC.RefutableInDegree F D) :
    PC.RefutableInDegree (F.map (MvPolynomial.map e)) D := by
  obtain ⟨ls, hl, h₁, hd⟩ := h
  have he {t} (ht : PC.IsProof F t) :
      PC.IsProof (F.map (MvPolynomial.map e)) (t.map (MvPolynomial.map e)) := by
    induction ht with
    | nil => exact .nil
    | mem _ hp ih => exact ih.mem (List.mem_map_of_mem hp)
    | linear a b _ hp hq ih =>
      simp only [List.map_cons, map_add, map_mul, map_C]
      exact ih.linear (e a) (e b) (List.mem_map_of_mem hp) (List.mem_map_of_mem hq)
    | mulVar v _ hp ih =>
      simp only [List.map_cons, map_mul, map_X]
      exact ih.mulVar v (List.mem_map_of_mem hp)
  refine ⟨_, he hl, List.mem_map.mpr ⟨1, h₁, map_one _⟩, PC.degree_le_iff.mpr ?_⟩
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (totalDegree_map_le _ _).trans (PC.degree_le_iff.mp hd q hq)

/-- The encoding interface involves only original, local evaluations. -/
@[expose] public def Laws {r : ℕ} (S : Finset (V L)) (D : ℕ) (b : V L → ZMod r)
    (z : Flow L (ZMod r))
    (u : ι → Flow L (ZMod r) → K) (F : List (MvPolynomial ι K)) :=
  ∀ p ∈ F, ∃ T : Finset (V L), #T ≤ D ∧
    Depends T (fun x => eval (fun v => u v x) p) ∧
    ∃ g ∈ L.core (S ∪ T), ∀ x, Valid x → div x = defect b g → OnPins S (x - z) →
      eval (fun v => u v x) p = 0

public theorem over_field {r : ℕ} [NeZero r] (hr : (r : K) ≠ 0)
    (h : Room S D) {b : V L → ZMod r} {z : Flow L (ZMod r)} (hz : Near S b z)
    (u : ι → Flow L (ZMod r) → K) (owner : ι → V L) (hu : ∀ v, Depends {owner v} (u v))
    (F : List (MvPolynomial ι K)) (laws : Laws S D b z u F) :
    ¬ PC.RefutableInDegree F D := by
  let ψ : AddChar.PrimitiveAddChar (ZMod r) K := AddChar.primitiveZModChar ⟨r, NeZero.pos r⟩ K hr
  let e := algebraMap K (CyclotomicField ψ.n.val K)
  have he : Function.Injective ψ.char := by
    intro x y heq
    apply sub_eq_zero.mp
    apply (ψ.prim.zmod_char_eq_one_iff r _).mp
    rw [AddChar.map_sub_eq_div, heq, div_self (char_nonzero _ _)]
  have hn : (Fintype.card (ZMod r) : CyclotomicField ψ.n.val K) ≠ 0 := by
    rw [ZMod.card, ← map_natCast e, ← map_zero e]
    exact fun heq => hr (e.injective heq)
  intro ref
  refine pc_lower_bound ψ.char he hn h hz (fun v x => e (u v x)) owner
    (fun v x y eq => congrArg e (hu v x y eq)) _ ?_ (extend_pc e ref)
  intro p hp _
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨T, ht, hd, g, hg, law⟩ := laws q hq
  have ev (x) : eval (fun v => e (u v x)) (MvPolynomial.map e q) =
      e (eval (fun v => u v x) q) := by
    rw [map_eval]
    rfl
  refine ⟨T, ht, ?_, g, hg, ?_⟩
  · intro x y hy
    dsimp only
    rw [ev, ev]
    exact congrArg e (hd x y hy)
  · intro x vx dx pinx
    rw [ev, law x vx dx pinx, map_zero]

end Cslib.Logic.PL.CoupledFlow
