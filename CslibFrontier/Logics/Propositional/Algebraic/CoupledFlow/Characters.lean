/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Flow
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.GroupTheory.Coset.Card
import CslibFrontier.Tactic.FinsetCard

/-!
# Local Fourier analysis of corrected flows

A frequency is local when a bounded number of stars covers its support. Equivalent
frequencies differ by a gradient. Normalize the potential on the intact region.
Triple overlap makes the phase independent of the path between representatives.

## Main results

* `coordinates` supplies compatible choices for all local frequencies.
* `cancel` proves vector cancellation from vanishing on a corrected affine space.
* `mass` computes the constant coordinate by averaging over circulations.
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset

/-- Three zero-normalization regions have a common vertex. -/
private theorem giant_inter {V : Type*} [Fintype V] [DecidableEq V] (A B C : Finset V)
    (a : 2 * Fintype.card V < 3 * #A)
    (b : 2 * Fintype.card V < 3 * #B)
    (c : 2 * Fintype.card V < 3 * #C) : (A ∩ B ∩ C).Nonempty := by
  finset_card

/-- Local vanishing via character orthogonality. For the application,
`eval i x` is a character at a corrected flow and `dual t x` is the
inverse character times its phase weight divided by the number of flows. -/
private theorem local_vanishing {I J Ω K : Type*} [Fintype I] [Fintype Ω] [DecidableEq J] [Field K]
    (cls : I → J) (w f : I → K) (eval dual : I → Ω → K)
    (orth : ∀ i t, f i ≠ 0 → f t ≠ 0 →
      ∑ x, dual t x * eval i x = if cls i = cls t then w i else 0)
    (vanish : ∀ x, ∑ i, f i * eval i x = 0) (j : J) :
    ∑ i with cls i = j, f i * w i = 0 := by
  by_cases e : ∃ t, cls t = j ∧ f t ≠ 0
  · obtain ⟨t, rfl, ht⟩ := e
    rw [sum_filter]
    calc
      _ = ∑ i, f i * ∑ x, dual t x * eval i x := by
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : f i = 0
        · simp [hi]
        rw [orth i t hi ht, mul_ite_zero]
      _ = ∑ x, dual t x * ∑ i, f i * eval i x := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ = 0 := by simp [vanish]
  · refine sum_eq_zero fun i hi => ?_
    have hf : f i = 0 := by
      by_contra h
      exact e ⟨i, (mem_filter.mp hi).2, h⟩
    rw [hf, zero_mul]

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {L : Board} {D : ℕ} {S : Finset (V L)} {A : Type*} [AddCommGroup A]

/-- An exponent is supported on the pinned stars and at most D extra stars. -/
@[expose] public def Local (S : Finset (V L)) (D : ℕ) (a : Flow L A) : Prop :=
  ∃ T : Finset (V L), #T ≤ D ∧
    ∀ x y, x ∉ S ∪ T → y ∉ S ∪ T → L.edge x y → a x y = 0

/-- The difference of two frequencies is the gradient of a potential along actual arcs. -/
@[expose] public def Grad (a b : Flow L A) (p : V L → A) : Prop :=
  ∀ x y, L.edge x y → b x y - a x y = p x - p y

/-- The potential vanishes on more than two thirds of the board. -/
@[expose] public def Normal (p : V L → A) : Prop :=
  ∃ Z : Finset (V L), 2 * Fintype.card (V L) < 3 * #Z ∧ ∀ x ∈ Z, p x = 0

variable {a b c : Flow L A} {p q r : V L → A}

private theorem Grad.trans (hp : Grad a b p) (hq : Grad b c q) : Grad a c (p + q) := by
  intro i j e
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, ← hp i j e, ← hq i j e,
    add_comm, sub_add_sub_cancel]

private theorem Grad.symm (hp : Grad a b p) : Grad b a (-p) := by
  intro i j e
  rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, ← neg_sub, hp i j e, neg_sub]

private theorem Grad.ext (hp : Grad a b p) (hq : Grad a b q) {i : V L}
    (hi : p i = q i) : p = q := by
  have he (x y : V L) (_ : x ∈ L.core ∅) (_ : y ∈ L.core ∅) (e : L.edge x y) :
      (p - q) x = (p - q) y := by
    apply sub_eq_zero.mp
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, ← hp x y e, ← hq x y e, sub_self]
  funext j
  have h := constant (S := ∅) (by simpa using L.pos)
    (p - q) he (x := j) (y := i) (by simp [L.full]) (by simp [L.full])
  exact sub_eq_zero.mp (by simpa [hi] using h)

public theorem normalized (h : Room S D) (ha : Local S D a) (hb : Local S D b)
    (hp : Grad a b p) : ∃ q, Grad a b q ∧ Normal q := by
  obtain ⟨U, hu, au⟩ := ha
  obtain ⟨W, hw, bw⟩ := hb
  let T := S ∪ U ∪ W
  have ht : #T ≤ #S + 2 * D := by
    unfold T
    finset_card
  have hz : 2 * Fintype.card (V L) < 3 * #(L.core T) := by simpa using L.big T (ht.trans_lt h)
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < #(L.core T) by omega)
  have he (x y) (hx : x ∈ L.core T) (hy : y ∈ L.core T) (e : L.edge x y) : p x = p y := by
    have hx' := L.away _ _ hx
    have hy' := L.away _ _ hy
    simp only [T, mem_union, not_or] at hx' hy'
    apply sub_eq_zero.mp
    rw [← hp x y e, au x y (by simp [hx'.1.1, hx'.1.2]) (by simp [hy'.1.1, hy'.1.2]) e,
      bw x y (by simp [hx'.1.1, hx'.2]) (by simp [hy'.1.1, hy'.2]) e, sub_self]
  exact ⟨fun x => p x - p i, fun x y e => by rw [sub_sub_sub_cancel_right, hp x y e],
    L.core T, hz, fun x hx => sub_eq_zero.mpr (constant (ht.trans_lt h) p he hx hi)⟩

private theorem cocycle (hp : Grad a b p) (hq : Grad b c q) (hr : Grad a c r)
    (np : Normal p) (nq : Normal q) (nr : Normal r) : p + q = r := by
  obtain ⟨P, sp, zp⟩ := np
  obtain ⟨Q, sq, zq⟩ := nq
  obtain ⟨R, sr, zr⟩ := nr
  obtain ⟨i, hi⟩ := giant_inter P Q R sp sq sr
  simp only [mem_inter] at hi
  exact (hp.trans hq).ext hr (i := i) (by simp [zp i hi.1.1, zq i hi.1.2, zr i hi.2])

/-- Frequencies that differ from a given frequency by a gradient. -/
@[expose] public def fiber (a : Flow L A) : Set (Flow L A) := { b | ∃ p, Grad a b p }

public theorem fiber_iff : fiber a = fiber b ↔ ∃ p, Grad a b p := by
  constructor
  · intro h
    change b ∈ fiber a
    rw [h]
    exact ⟨0, fun x y _ => by simp⟩
  · rintro ⟨p, hp⟩
    ext d
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨_, hp.symm.trans ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨_, hp.trans ht⟩

private theorem shift_class (h : fiber a = fiber b) (d : Flow L A)
    : fiber (d + a) = fiber (d + b) := by
  obtain ⟨p, hp⟩ := fiber_iff.mp h
  exact fiber_iff.mpr ⟨p, fun i j e => by simp [hp i j e]⟩

/-- A common coordinate system for all the local exponents. -/
public theorem coordinates (h : Room S D) :
    ∃ u : Flow L A → V L → A, ∀ a b, Local S D a → Local S D b →
      ∀ p, Grad a b p → Normal p → u a + p = u b := by
  classical
  let pick (C : Set (Flow L A)) : Flow L A :=
    if e : ∃ t, Local S D t ∧ fiber t = C then e.choose else 0
  have data (a : Flow L A) (ha : Local S D a) :
      ∃ p, Grad (pick (fiber a)) a p ∧ Normal p := by
    have e : ∃ t, Local S D t ∧ fiber t = fiber a := ⟨a, ha, rfl⟩
    dsimp [pick]
    rw [dite_eq_left e]
    obtain ⟨p, hp⟩ := fiber_iff.mp e.choose_spec.2
    exact normalized h e.choose_spec.1 ha hp
  let u (a : Flow L A) := if ha : Local S D a then (data a ha).choose else 0
  refine ⟨u, ?_⟩
  intro a b ha hb p hp np
  have h₁ := (data a ha).choose_spec
  have h₂ := (data b hb).choose_spec
  have h₃ : Grad (pick (fiber a)) b (data b hb).choose := by
    conv => arg 1; rw [fiber_iff.mpr ⟨p, hp⟩]
    exact h₂.1
  unfold u
  rw [dite_eq_left ha, dite_eq_left hb]
  exact cocycle h₁.1 hp h₃ h₁.2 np h₂.2

/-- The phase identity required by `CoupledFlow.shift_vanishes`. -/
public theorem phase_rule {K : Type*} [Field K] (h : Room S D)
    (χ : (V L → A) → K) (hn : ∀ p, χ p ≠ 0) (hm : ∀ p q, χ (p + q) = χ p * χ q) :
    ∃ w : Flow L A → K, (∀ a, w a ≠ 0) ∧
      (∀ a b, Local S D a → Local S D b → ∀ p, Grad a b p → Normal p → w b = w a * χ p) ∧
      ∀ a b d, Local S D a → Local S D b → Local S D (d + a) → Local S D (d + b) →
        fiber a = fiber b → fiber (d + a) = fiber (d + b) ∧
          w (d + a) * w b = w a * w (d + b) := by
  obtain ⟨u, hu⟩ := coordinates (A := A) h
  have hw (a b) (ha : Local S D a) (hb : Local S D b) (p)
      (hp : Grad a b p) (np : Normal p) : χ (u b) = χ (u a) * χ p := by
    rw [← hu a b ha hb p hp np, hm]
  refine ⟨fun a => χ (u a), fun _ => hn _, hw, ?_⟩
  intro a b d ha hb ha' hb' he
  obtain ⟨p, hp⟩ := fiber_iff.mp he
  obtain ⟨q, hq, nq⟩ := normalized h ha hb hp
  have hd : Grad (d + a) (d + b) q := fun i j e => by simp [hq i j e]
  refine ⟨shift_class he d, ?_⟩
  dsimp only
  rw [hw _ _ ha hb q hq nq, hw _ _ ha' hb' q hd nq, mul_left_comm]

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {L : Board} {R : Type*} [CommRing R]

/-- Sum of entrywise products of two label matrices. -/
public def pair (a x : Flow L R) := ∑ i, ∑ j, a i j * x i j

public theorem pair_add (a x y : Flow L R) : pair a (x + y) = pair a x + pair a y := by
  simp [pair, mul_add, sum_add_distrib]

private theorem pair_sub (a x y : Flow L R) : pair a (x - y) = pair a x - pair a y := by
  simp [pair, mul_sub, sum_sub_distrib]

public theorem pair_diff (a b x : Flow L R) : pair (a - b) x = pair a x - pair b x := by
  simp [pair, sub_mul, sum_sub_distrib]

private theorem div_sub (x y : Flow L R) : div (x - y) = div x - div y := by
  funext i
  simp only [div, Pi.sub_apply, sub_sub_sub_comm, sum_sub_distrib]

private theorem Valid.sub {x y : Flow L R} (hx : Valid x) (hy : Valid y) : Valid (x - y) :=
  fun i j h => by simp [hx i j h, hy i j h]

private theorem partial_summation {a b x : Flow L R} {p : V L → R} (h : Grad a b p)
    (hx : Valid x) : pair (b - a) x = ∑ i, p i * div x i := by
  calc
    _ = ∑ i, ∑ j, (p i - p j) * x i j := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases e : L.edge i j
      · simp [h i j e]
      · simp [hx i j e]
    _ = _ := by
      simp only [sub_mul, div, mul_sum, mul_sub, sum_sub_distrib]
      rw [sum_comm (f := fun i j => p j * x i j)]

/-- A fixed unit path for each vertex eliminates the need for a spanning-tree API. -/
private theorem paths (g : V L) (i : V L) :
    ∃ x : Flow L R, Valid x ∧ div x = pt i 1 - pt g 1 := by
  obtain ⟨x, hx, he⟩ := transfer (S := ∅) (by simpa using L.pos)
    (i := i) (j := g) (by simp [L.full]) (by simp [L.full]) (1 : R)
  exact ⟨x, fun a b h => hx a b (fun e => h e.2.2), he⟩

private theorem annihilator (g : V L) (a b : Flow L R) :
    fiber a = fiber b ↔ ∀ x, Valid x → div x = 0 → pair (b - a) x = 0 := by
  constructor
  · intro h x hx hd
    obtain ⟨p, hp⟩ := fiber_iff.mp h
    simp [partial_summation hp hx, hd]
  · intro h
    choose f hf df using (paths (R := R) g)
    refine fiber_iff.mpr ⟨fun i => pair (b - a) (f i), ?_⟩
    intro i j e
    let x : Flow L R := Pi.single i (pt j 1)
    have hx : Valid x := by
      intro u v hn
      by_cases hi : u = i
      · subst u
        have hj : v ≠ j := by rintro rfl; exact hn e
        simp [x, pt, hj]
      · simp [x, hi]
    have dx : div x = pt i 1 - pt j 1 := by
      funext v
      simp [x, div, sum_sub_distrib, pt, Pi.single_apply, ite_apply, sum_ite_irrel]
    have hz := h (x - (f i - f j)) (hx.sub ((hf i).sub (hf j)))
      (by rw [div_sub, div_sub, df, df, dx, sub_sub_sub_cancel_right, sub_self])
    rw [pair_sub, pair_sub, sub_eq_zero] at hz
    have ep : pair (b - a) x = b i j - a i j := by
      simp [x, pair, pt, Pi.single_apply, ite_apply, mul_ite]
    exact ep.symm.trans hz

/-- The additive subgroup of valid circulations. -/
@[expose] public def cycles (L : Board) (R : Type*) [CommRing R] : AddSubgroup (Flow L R) where
  carrier := {x | Valid x ∧ div x = 0}
  zero_mem' := ⟨fun _ _ _ => rfl, by ext i; simp [div]⟩
  add_mem' := by
    rintro a b ⟨ha, da⟩ ⟨hb, db⟩
    exact ⟨fun i j h => by simp [ha i j h, hb i j h], by rw [div_add, da, db, add_zero]⟩
  neg_mem' := by
    rintro a ⟨ha, da⟩
    exact ⟨fun i j h => by simp [ha i j h], by
      rw [← zero_sub, div_sub, da, sub_zero]; ext i; simp [div]⟩

variable {K : Type*} [Field K]

public theorem subgroup_size [Fintype R] (h : (Fintype.card R : K) ≠ 0)
    (H : AddSubgroup (Flow L R)) [Fintype H] : (Fintype.card H : K) ≠ 0 := by
  have hd := H.card_addSubgroup_dvd_card
  simp only [Nat.card_eq_fintype_card, Flow, Fintype.card_fun] at hd
  obtain ⟨t, ht⟩ := hd
  intro hn
  have he := congrArg (Nat.cast : ℕ → K) ht
  simp only [Nat.cast_pow, Nat.cast_mul, hn, zero_mul] at he
  exact pow_ne_zero _ (pow_ne_zero _ h) he

public theorem char_nonzero (χ : AddChar R K) (z : R) : χ z ≠ 0 := by
  intro hz
  have h := χ.map_add_eq_mul z (-z)
  simp [hz] at h

public theorem orthogonal [Fintype (cycles L R)] (χ : AddChar R K) (hi : Function.Injective χ)
    (g : V L) (a b : Flow L R) [Decidable (fiber a = fiber b)] :
    ∑ y : cycles L R, χ (pair (b - a) y.val) =
      if fiber a = fiber b then (Fintype.card (cycles L R) : K) else 0 := by
  classical
  let ψ : AddChar (cycles L R) K := ⟨fun y => χ (pair (b - a) y.val),
    by simp [pair], fun x y => by simp [pair_add, AddChar.map_add_eq_mul]⟩
  have h : ψ = 0 ↔ fiber a = fiber b := by
    rw [annihilator g]
    constructor
    · intro he x hx hd
      apply hi
      have hh := DFunLike.congr_fun he (⟨x, hx, hd⟩ : cycles L R)
      exact hh.trans χ.map_zero_eq_one.symm
    · intro he
      ext y
      exact (congrArg χ (he y.val y.property.1 y.property.2)).trans χ.map_zero_eq_one
  change ∑ y, ψ y = _
  rw [ψ.sum_eq_ite]
  simp only [h]

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {L : Board} {D : ℕ} {S T : Finset (V L)} {R K : Type*} [CommRing R] [Field K]

/-- Every arc carrying a nonzero frequency is incident to the given vertex set. -/
@[expose] public def Covers (T : Finset (V L)) (a : Flow L R) :=
  ∀ x y, x ∉ T → y ∉ T → L.edge x y → a x y = 0

/-- Evaluate an additive character on the potential paired with the demands. -/
@[expose] public def phase (χ : AddChar R K) (b p : V L → R) := χ (∑ i, p i * b i)

/-- The normalized pair potential vanishes at the chosen defect. -/
public theorem at_defect (h : Room S D) (ht : #T ≤ D) {g : V L} (hg : g ∈ L.core (S ∪ T))
    {a c : Flow L R} (ha : Covers (S ∪ T) a) (hc : Covers (S ∪ T) c)
    {p : V L → R} (hp : Grad a c p) (np : Normal p) : p g = 0 := by
  obtain ⟨Z, hz, zp⟩ := np
  have hb : #(S ∪ T) ≤ #S + 2 * D := (card_union_le S T).trans (by omega)
  have hu : 2 * Fintype.card (V L) < 3 * #(L.core (S ∪ T)) := by
    simpa using L.big (S ∪ T) (hb.trans_lt h)
  obtain ⟨i, hi⟩ := giant_inter _ _ _ hu hu hz
  simp only [mem_inter] at hi
  refine Eq.trans (constant (hb.trans_lt h) p ?_ hg hi.1.1) (zp i hi.2)
  intro x y hx hy e
  apply sub_eq_zero.mp
  rw [← hp x y e, ha x y (L.away _ _ hx) (L.away _ _ hy) e,
    hc x y (L.away _ _ hx) (L.away _ _ hy) e, sub_self]

public theorem corrected {p b : V L → R} {g : V L} (hp : p g = 0)
    {a c x : Flow L R} (he : Grad a c p) (hx : Valid x) (hd : div x = defect b g) :
    pair (c - a) x = ∑ i, p i * b i := by
  rw [partial_summation he hx, hd]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : i = g
  · subst i; simp [hp]
  · simp [defect, pt, e]

variable [Fintype R]

open scoped Classical in
public theorem cancel (χ : AddChar R K) (hi : Function.Injective χ) (hn : (Fintype.card R : K) ≠ 0)
    (h : Room S D) (ht : #T ≤ D) {g : V L} (hg : g ∈ L.core (S ∪ T))
    {b : V L → R} {x : Flow L R} (hx : Valid x) (hd : div x = defect b g)
    (w : Flow L R → K)
    (hw : ∀ a c, Local S D a → Local S D c → ∀ p, Grad a c p → Normal p →
      w c = w a * phase χ b p)
    (f : Flow L R → K) (hf : ∀ i, f i ≠ 0 → Covers (S ∪ T) i)
    (hz : ∀ y : cycles L R, ∑ i, f i * χ (pair i (x + y.val)) = 0)
    (j : Set (Flow L R)) :
    ∑ i with fiber i = j, f i * w i = 0 := by
  let n : K := Fintype.card (cycles L R)
  have nz : n ≠ 0 := subgroup_size hn _
  let dual (a : Flow L R) (y : cycles L R) := w a / n / χ (pair a (x + y.val))
  refine local_vanishing fiber w f (fun i (y : cycles L R) => χ (pair i (x + y.val)))
    dual ?_ hz j
  intro i t fi ft
  have eq (y : cycles L R) :
      dual t y * χ (pair i (x + y.val)) =
        (w t / n * χ (pair (i - t) x)) * χ (pair (i - t) y.val) := by
    rw [mul_assoc, ← AddChar.map_add_eq_mul, ← pair_add, pair_diff, AddChar.map_sub_eq_div]
    unfold dual
    rw [div_mul_eq_mul_div, mul_div_assoc]
  simp_rw [eq]
  rw [← mul_sum, orthogonal χ hi g t i]
  by_cases e : fiber t = fiber i
  · have li : Local S D i := ⟨T, ht, hf i fi⟩
    have lt : Local S D t := ⟨T, ht, hf t ft⟩
    obtain ⟨p, hp⟩ := fiber_iff.mp e
    obtain ⟨q, hq, nq⟩ := normalized h lt li hp
    have z := at_defect h ht hg (hf t ft) (hf i fi) hq nq
    rw [ite_eq_left e, ite_eq_left e.symm, corrected z hq hx hd, hw t i lt li q hq nq]
    unfold phase
    rw [mul_right_comm, div_mul_cancel₀ _ nz]
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e), mul_zero]

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {L : Board} {D : ℕ} {S T : Finset (V L)} {R K : Type*} [CommRing R] [Fintype R] [Field K]

/-- All entries touching a pinned vertex vanish. -/
@[expose] public def OnPins (S : Finset (V L)) (y : Flow L R) : Prop :=
  ∀ i j, i ∈ S ∨ j ∈ S → y i j = 0

/-- Circulations that leave all pinned stars unchanged. -/
@[expose] public def pinnedCycles (S : Finset (V L)) (R : Type*) [CommRing R]
    : AddSubgroup (Flow L R) :=
  cycles L R ⊓
    { carrier := {x | OnPins S x}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun {a b} (ha : OnPins S a) (hb : OnPins S b) i j h =>
        by simp [ha i j h, hb i j h]
      neg_mem' := fun {a} (ha : OnPins S a) i j h => by simp [ha i j h] }

/-- View a circulation fixing the pins as an element of the corresponding subgroup. -/
public def pinEquiv (S : Finset (V L)) (R : Type*) [CommRing R]
    : {y : cycles L R // OnPins S y.val} ≃ pinnedCycles S R :=
    { toFun := fun y => ⟨y.val.val, y.val.property, y.property⟩
      invFun := fun y => ⟨⟨y.val, y.property.1⟩, y.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

open scoped Classical in
public theorem pin_count (hn : (Fintype.card R : K) ≠ 0) :
    (∑ y : cycles L R, if OnPins S y.val then (1 : K) else 0) ≠ 0 := by
  rw [sum_boole, ← Fintype.card_subtype, Fintype.card_congr (pinEquiv S R)]
  exact subgroup_size hn _

/-- Evaluate a finite character expansion. -/
@[expose] public def value (χ : AddChar R K) (f : Flow L R → K) (x : Flow L R) :=
  ∑ i, f i * χ (pair i x)

open scoped Classical in
public theorem mass (χ : AddChar R K) (hi : Function.Injective χ)
    (h : Room S D) (ht : #T ≤ D) {g : V L} (hg : g ∈ L.core (S ∪ T))
    {b : V L → R} {x : Flow L R} (hx : Valid x) (hd : div x = defect b g)
    (w : Flow L R → K)
    (hw : ∀ a c, Local S D a → Local S D c → ∀ p, Grad a c p → Normal p →
      w c = w a * phase χ b p)
    (f : Flow L R → K) (hf : ∀ i, f i ≠ 0 → Covers (S ∪ T) i) :
    w 0 * ∑ y : cycles L R, value χ f (x + y.val) =
      (∑ i with fiber i = fiber 0, f i * w i) * (Fintype.card (cycles L R) : K) := by
  unfold value
  rw [sum_comm, mul_sum, sum_filter, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases fi : f i = 0
  · simp [fi]
  simp_rw [pair_add, AddChar.map_add_eq_mul, ← mul_assoc, ← mul_sum]
  have ho := orthogonal χ hi g 0 i
  rw [sub_zero] at ho
  rw [ho]
  by_cases e : fiber (0 : Flow L R) = fiber i
  · have z : Covers (S ∪ T) (0 : Flow L R) := fun _ _ _ _ _ => rfl
    have li : Local S D i := ⟨T, ht, hf i fi⟩
    have lt : Local S D (0 : Flow L R) := ⟨T, ht, z⟩
    obtain ⟨p, hp⟩ := fiber_iff.mp e
    obtain ⟨q, hq, nq⟩ := normalized h lt li hp
    have eq := corrected (at_defect h ht hg z (hf i fi) hq nq) hq hx hd
    rw [sub_zero] at eq
    rw [ite_eq_left e, ite_eq_left e.symm, eq, hw _ _ lt li q hq nq]
    unfold phase
    ac_rfl
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e), mul_zero, mul_zero, zero_mul]

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {L : Board} {R K : Type*} [CommRing R] [Field K]

/-- The function sees only entries incident to the specified vertices. -/
@[expose] public def Depends (S : Finset (V L)) (f : Flow L R → K) :=
  ∀ x y, (∀ i j, i ∈ S ∨ j ∈ S → x i j = y i j) → f x = f y

private def unitAt (i j : V L) : Flow L R := Pi.single i (pt j 1)

private theorem read (i j : V L) (x : Flow L R) : pair (unitAt i j) x = x i j := by
  simp [pair, unitAt, pt, Pi.single_apply, ite_apply, ite_mul]

private theorem pair_comm (x y : Flow L R) : pair x y = pair y x := by simp [pair, mul_comm]

variable [Fintype R] (χ : AddChar R K)

/-- Normalized Fourier coefficients for a matrix alphabet and an additive character. -/
public noncomputable def transform : (Flow L R → K) →ₗ[K] (Flow L R → K) where
  toFun f a := (∑ x, f x * χ (-pair a x)) / (Fintype.card (Flow L R) : K)
  map_add' f g := by ext; simp [add_mul, sum_add_distrib, add_div]
  map_smul' k f := by ext; simp [mul_assoc, ← mul_sum, mul_div_assoc]

open scoped Classical in
private theorem full_orth (hi : Function.Injective χ) (x y : Flow L R) :
    ∑ a, χ (pair a (x - y)) = if x = y then (Fintype.card (Flow L R) : K) else 0 := by
  let ψ : AddChar (Flow L R) K := ⟨fun a => χ (pair a (x - y)),
    by simp [pair], fun a b => by
      rw [pair_comm, pair_add, AddChar.map_add_eq_mul, pair_comm _ a, pair_comm _ b]⟩
  have he : ψ = 0 ↔ x = y := by
    constructor
    · intro h
      funext i j
      have hh := DFunLike.congr_fun h (unitAt i j)
      have hz := hi (show χ (pair (unitAt i j) (x - y)) = χ 0 from
        hh.trans χ.map_zero_eq_one.symm)
      rw [read] at hz
      exact sub_eq_zero.mp hz
    · rintro rfl
      ext a
      change χ (pair a (x - x)) = 1
      simp [pair]
  change ∑ a, ψ a = _
  rw [ψ.sum_eq_ite]
  simp only [he]

public theorem inversion (hi : Function.Injective χ) (hn : (Fintype.card R : K) ≠ 0)
    (f : Flow L R → K) (x : Flow L R) : value χ (transform χ f) x = f x := by
  have nz : (Fintype.card (Flow L R) : K) ≠ 0 := by
    simp only [Flow, Fintype.card_fun, Nat.cast_pow]
    exact pow_ne_zero _ (pow_ne_zero _ hn)
  unfold value
  simp only [transform, LinearMap.coe_mk, AddHom.coe_mk, div_mul_eq_mul_div,
    sum_mul, mul_assoc]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv, div_eq_iff nz, sum_comm]
  have eq (a y : Flow L R) : χ (-pair a y) * χ (pair a x) = χ (pair a (x - y)) := by
    rw [← AddChar.map_add_eq_mul, add_comm, pair_sub, sub_eq_add_neg]
  simp_rw [eq, ← mul_sum, full_orth χ hi]
  simp [mul_ite]

public theorem supported (hi : Function.Injective χ) {S : Finset (V L)} {f : Flow L R → K}
    (hf : Depends S f) (a : Flow L R) (ha : transform χ f a ≠ 0) : Covers S a := by
  intro i j h₁ h₂ _
  let u : Flow L R := unitAt i j
  have eq (x) : f (u + x) = f x := by
    apply hf
    intro v w h
    rcases h with hv | hw
    · have hne : v ≠ i := by rintro rfl; contradiction
      simp [u, unitAt, hne]
    · have hne : w ≠ j := by rintro rfl; contradiction
      simp [u, unitAt, pt, Pi.single_apply, ite_apply, hne]
  have hz : χ (-a i j) * transform χ f a = 1 * transform χ f a := by
    let F (x : Flow L R) := f x * χ (-pair a x)
    have hs : ∑ x, F (u + x) = ∑ x, F x := Equiv.sum_comp (Equiv.addLeft u) F
    change χ (-a i j) * ((∑ x, F x) / _) = 1 * ((∑ x, F x) / _)
    rw [one_mul, ← mul_div_assoc, mul_sum]
    congr 1
    refine Eq.trans ?_ hs
    refine sum_congr rfl fun x _ => ?_
    unfold F
    rw [eq, pair_add, pair_comm a u, read, neg_add, AddChar.map_add_eq_mul, mul_left_comm]
  exact neg_eq_zero.mp (hi ((mul_right_cancel₀ ha hz).trans χ.map_zero_eq_one.symm))

private theorem convolution (hi : Function.Injective χ) (hn : (Fintype.card R : K) ≠ 0)
    (u f : Flow L R → K) (i : Flow L R) :
    transform χ (fun x => u x * f x) i =
      ∑ a, transform χ u a * transform χ f (i - a) := by
  have inv (x : Flow L R) := (inversion χ hi hn u x).symm
  unfold value at inv
  change (∑ x, u x * f x * χ (-pair i x)) / _ = _
  conv => lhs; arg 1; arg 2; ext x; rw [inv x]
  simp only [sum_mul]
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  change _ = transform χ u a * ((∑ x, f x * χ (-pair (i - a) x)) / _)
  rw [← mul_div_assoc, mul_sum, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [pair_diff, neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ac_rfl

open scoped Classical in
public theorem weighted_product (hi : Function.Injective χ) (hn : (Fintype.card R : K) ≠ 0)
    (u f w : Flow L R → K) (j : Set (Flow L R)) :
    ∑ i with fiber i = j, transform χ (fun x => u x * f x) i * w i =
    ∑ a ∈ univ.filter (fun a => transform χ u a ≠ 0), transform χ u a *
      ∑ i with fiber (a + i) = j, transform χ f i * w (a + i) := by
  simp only [convolution χ hi hn, sum_mul]
  rw [sum_comm, sum_filter (fun a => transform χ u a ≠ 0)]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : transform χ u a = 0
  · simp [ha]
  rw [ite_eq_left ha, mul_sum, sum_filter, sum_filter]
  symm
  refine Fintype.sum_equiv (Equiv.addLeft a) _ _ ?_
  intro i
  change _ = if fiber (a + i) = j then _ else _
  simp [mul_assoc]

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {L : Board} {D : ℕ} {S : Finset (V L)} {R K ι : Type*} [CommRing R] [Field K]

public theorem onPins_iff (S : Finset (V L)) (z x : Flow L R) :
    OnPins S (x - z) ↔ ∀ i j, i ∈ S ∨ j ∈ S → x i j = z i j := by
  simp [OnPins, sub_eq_zero]

end Cslib.Logic.PL.CoupledFlow
