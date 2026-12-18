/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Characters
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Tests
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Positive joint counts and affine identities

A separate defect is allowed for each pair of events. Character orthogonality
represents all entries by a common Gram matrix. Within each equation the
counts can be evaluated at the same defect.

## Main results

* `counts_positive` proves positivity of the pair counts.
* `linear_lift` transfers a local affine identity to conditioned counts.
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset

/-- Class-wise phase ratios give positive semidefinite Gram blocks. Put the
phase-weighted Fourier coefficients in `a`. -/
private theorem phase_gram {I J : Type*} [Fintype I] [Finite J] [DecidableEq J]
    (cls : I → J) (a : I → ℂ) :
    0 ≤ (∑ i, ∑ t with cls t = cls i, (starRingEnd ℂ) (a i) * a t).re := by
  let := Fintype.ofFinite J
  let s (j : J) := ∑ i with cls i = j, a i
  have he : (∑ i, ∑ t with cls t = cls i, (starRingEnd ℂ) (a i) * a t) =
      ∑ j, (s j) * (starRingEnd ℂ) (s j) := by
    rw [← sum_fiberwise univ cls]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    unfold s
    rw [map_sum, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2, mul_sum]
  rw [he]
  simp only [Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]
  exact sum_nonneg fun j _ => Complex.normSq_nonneg _

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {L : Board} {D r : ℕ} [NeZero r] {S : Finset (V L)}

local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod r) ℂ)
local notation "F" => Flow L (ZMod r)
local notation "cstar" => (starRingEnd ℂ)

private theorem conjugate (a : ZMod r) : cstar (χ a) = χ (-a) := by
  exact AddChar.starComp_apply (by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos r) a

private theorem unit_weights (h : Room S D) (b : V L → ZMod r) :
    ∃ w : F → ℂ, (∀ a, cstar (w a) * w a = 1) ∧
      ∀ a c, Local S D a → Local S D c → ∀ p, Grad a c p → Normal p →
        w c = w a * phase χ b p := by
  obtain ⟨u, hu⟩ := coordinates (A := ZMod r) h
  refine ⟨fun i => phase χ b (u i), ?_, ?_⟩
  · intro a
    unfold phase
    rw [conjugate, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  · intro a c ha hc p hp np
    dsimp only
    rw [← hu a c ha hc p hp np]
    simp [phase, add_mul, sum_add_distrib, AddChar.map_add_eq_mul]

open scoped Classical in
private theorem cross_average (h : Room S D) {T : Finset (V L)} (ht : #T ≤ D)
    {g : V L} (hg : g ∈ L.core (S ∪ T)) {b : V L → ZMod r}
    {x : F} (hx : Valid x) (hd : div x = defect b g)
    (w : F → ℂ) (nw : ∀ a, cstar (w a) * w a = 1)
    (hw : ∀ a c, Local S D a → Local S D c → ∀ p, Grad a c p → Normal p →
      w c = w a * phase χ b p)
    {a c : F} (ha : Covers (S ∪ T) a) (hc : Covers (S ∪ T) c) :
    ∑ y : cycles L (ZMod r), cstar (χ (pair a (x + y.val))) * χ (pair c (x + y.val)) =
    if fiber c = fiber a then
      cstar (w a) * w c * (Fintype.card (cycles L (ZMod r)) : ℂ) else 0 := by
  have eq (z : F) : cstar (χ (pair a z)) * χ (pair c z) = χ (pair (c - a) z) := by
    rw [conjugate, ← AddChar.map_add_eq_mul, add_comm, pair_diff, sub_eq_add_neg]
  simp_rw [eq, pair_add (c - a), AddChar.map_add_eq_mul]
  rw [← mul_sum, orthogonal χ ZMod.injective_stdAddChar g a c]
  by_cases e : fiber a = fiber c
  · obtain ⟨p, hp⟩ := fiber_iff.mp e
    have la : Local S D a := ⟨T, ht, ha⟩
    have lc : Local S D c := ⟨T, ht, hc⟩
    obtain ⟨q, hq, nq⟩ := normalized h la lc hp
    have z := at_defect h ht hg ha hc hq nq
    rw [ite_eq_left e, ite_eq_left e.symm, corrected z hq hx hd, hw a c la lc q hq nq,
      ← mul_assoc, nw a, one_mul]
    rfl
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e), mul_zero]

private noncomputable def amp (w f : F → ℂ) (a : F) := transform χ f a * w a

open scoped Classical in
private theorem gram_entry (h : Room S D) {T : Finset (V L)} (ht : #T ≤ D)
    {g : V L} (hg : g ∈ L.core (S ∪ T)) {b : V L → ZMod r}
    {x : F} (hx : Valid x) (hd : div x = defect b g)
    (w : F → ℂ) (nw : ∀ a, cstar (w a) * w a = 1)
    (hw : ∀ a c, Local S D a → Local S D c → ∀ p, Grad a c p → Normal p →
      w c = w a * phase χ b p)
    (f u : F → ℂ) (hf : Depends (S ∪ T) f) (hu : Depends (S ∪ T) u) :
    ∑ y : cycles L (ZMod r), cstar (f (x + y.val)) * u (x + y.val) =
    (∑ a, ∑ c with fiber c = fiber a, cstar (amp w f a) * amp w u c) *
      (Fintype.card (cycles L (ZMod r)) : ℂ) := by
  have inv (v : F → ℂ) (z : F) := (inversion χ ZMod.injective_stdAddChar
    (by rw [ZMod.card]; exact_mod_cast NeZero.ne r) v z).symm
  unfold value at inv
  conv =>
    lhs
    arg 2
    ext y
    rw [inv f, inv u]
  simp only [map_sum, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun c _ => ?_
  by_cases ha : transform χ f a = 0
  · simp [ha, amp]
  by_cases hc : transform χ u c = 0
  · simp [hc, amp]
  have eq := cross_average h ht hg hx hd w nw hw
    (supported χ ZMod.injective_stdAddChar hf a ha)
    (supported χ ZMod.injective_stdAddChar hu c hc)
  let d := cstar (transform χ f a) * transform χ u c
  calc
    _ = d * ∑ y : cycles L (ZMod r),
        cstar (χ (pair a (x + y.val))) * χ (pair c (x + y.val)) := by
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      unfold d
      rw [map_mul]
      ac_rfl
    _ = _ := by
      rw [eq]
      split
      · unfold amp d
        rw [map_mul]
        ac_rfl
      · simp

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {I A B : Type*} [Fintype I] [Fintype A] [Finite B] [DecidableEq B]

local notation "cstar" => (starRingEnd ℂ)

private theorem positive_blocks (cls : A → B) (v : I → A → ℂ) (M : I → I → ℤ) (n : ℕ)
    (he : ∀ i j, (M i j : ℂ) =
      (∑ a, ∑ b with cls b = cls a, cstar (v i a) * v j b) * (n : ℂ)) : Positive M := by
  intro t
  let w (a : A) := ∑ i, (t i : ℂ) * v i a
  let U (a b : A) (i j : I) := (t i : ℂ) * t j * (cstar (v i a) * v j b)
  have rearrange : (∑ a, ∑ b with cls b = cls a, cstar (w a) * w b) =
      ∑ i, ∑ j, (t i : ℂ) * t j * ∑ a, ∑ b with cls b = cls a, cstar (v i a) * v j b := by
    have entry (a b) : cstar (w a) * w b = ∑ i, ∑ j, U a b i j := by
      unfold w
      rw [map_sum, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      unfold U
      rw [map_mul, Complex.conj_ofReal]
      ac_rfl
    simp_rw [entry]
    calc
      _ = ∑ a, ∑ i, ∑ b with cls b = cls a, ∑ j, U a b i j :=
        sum_congr rfl fun _ _ => sum_comm
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        simp_rw [show ∀ a, (∑ b with cls b = cls a, ∑ j, U a b i j) =
          ∑ j, ∑ b with cls b = cls a, U a b i j from fun _ => sum_comm]
        rw [sum_comm]
        simp only [U, mul_sum]
  have hp := phase_gram cls w
  rw [rearrange] at hp
  have hc : ((∑ i, ∑ j, t i * t j * (M i j : ℝ) : ℝ) : ℂ) =
      (∑ i, ∑ j, (t i : ℂ) * t j * ∑ a, ∑ b with cls b = cls a, cstar (v i a) * v j b) *
        (n : ℂ) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, he,
      sum_mul, mul_assoc]
  have hr := congrArg Complex.re hc
  rw [Complex.ofReal_re, Complex.mul_re] at hr
  rw [hr]
  simpa using mul_nonneg hp (Nat.cast_nonneg (α := ℝ) n)

variable {L : Board} {D r : ℕ} [NeZero r] {S : Finset (V L)}
local notation "F" => Flow L (ZMod r)

open scoped Classical in
/-- Joint event counts on the affine circulation spaces chosen separately for each pair. -/
@[expose] public noncomputable def Counts (f : I → F → Prop) (x : I → I → F) (i j : I) : ℤ :=
  (#{y : cycles L (ZMod r) | f i (x i j + y.val) ∧ f j (x i j + y.val)} : ℕ)

open scoped Classical in
/-- Complex zero-one indicator of a flow event. -/
@[expose] public noncomputable def indicator (f : F → Prop) (x : F) : ℂ := if f x then 1 else 0

open scoped Classical in
/-- Count solutions separately for each pair of events. No global distribution
or common choice of defect is assumed. The counts form a PSD matrix. -/
public theorem counts_positive (h : Room S D) {b : V L → ZMod r}
    (f : I → F → Prop) (x : I → I → F)
    (locality : ∀ i j, ∃ T : Finset (V L), #T ≤ D ∧
      Depends (S ∪ T) (indicator (f i)) ∧ Depends (S ∪ T) (indicator (f j)) ∧
      Near (S ∪ T) b (x i j)) : Positive (Counts f x) := by
  obtain ⟨w, nw, hw⟩ := unit_weights h b
  refine positive_blocks fiber (fun i => amp w (indicator (f i))) _
    (Fintype.card (cycles L (ZMod r))) ?_
  intro i j
  obtain ⟨T, ht, di, dj, hx, g, hg, hd⟩ := locality i j
  rw [← gram_entry h ht hg hx hd w nw hw _ _ di dj]
  unfold Counts
  rw [Int.cast_natCast, ← sum_boole]
  refine sum_congr rfl fun y _ => ?_
  by_cases a : f i (x i j + y.val)
  · simp [indicator, a]
  · simp [indicator, a]

omit [Fintype I] [NeZero r] in
public theorem corrected_pairs (h : Room S D) {b : V L → ZMod r} {z : F} (hz : Near S b z)
    (T : I → Finset (V L)) (ht : ∀ i, 2 * #(T i) ≤ D) :
    ∃ x : I → I → F, ∀ i j, Fixed S z (x i j) ∧ Near (S ∪ (T i ∪ T j)) b (x i j) := by
  have aux (i j : I) : ∃ x : F, Fixed S z x ∧ Near (S ∪ (T i ∪ T j)) b x := by
    have le : #(T i ∪ T j) ≤ 2 * D :=
      (card_union_le _ _).trans (by have := ht i; have := ht j; omega)
    obtain ⟨g, hg⟩ := intact_nonempty (h.union le)
    obtain ⟨x, vx, fx, dx⟩ := repair ((Nat.le_add_right _ _).trans_lt h)
      hz (c := b) (fun _ _ => rfl) (L.mono _ _ subset_union_left hg)
    exact ⟨x, fx, vx, g, hg, dx⟩
  choose x hx using aux
  exact ⟨x, hx⟩

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {L : Board} {D r : ℕ} [NeZero r] {S : Finset (V L)} {I : Type*}

local notation "F" => Flow L (ZMod r)

/-- An event intersected with agreement on the pinned stars. -/
@[expose] public def Event (S : Finset (V L)) (z : F) (e : F → Prop) (x : F) :=
  OnPins S (x - z) ∧ e x

open scoped Classical in
omit [NeZero r] in
public theorem event_local {z : F} {e : F → Prop} {T U : Finset (V L)}
    (he : Depends T (indicator e)) (h : T ⊆ U) :
    Depends (S ∪ U) (indicator (Event S z e)) := by
  intro x y heq
  have eq : OnPins S (x - z) ↔ OnPins S (y - z) := by
    rw [onPins_iff, onPins_iff]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    apply forall_congr'
    intro hij
    rw [heq i j (hij.imp (mem_union_left U) (mem_union_left U))]
  have ev := he x y (fun i j hij =>
    heq i j (hij.imp (fun hi => mem_union_right S (h hi)) (fun hj => mem_union_right S (h hj))))
  by_cases a : OnPins S (y - z)
  · simpa [indicator, Event, eq, a] using ev
  · simp [indicator, Event, eq, a]

omit [NeZero r] in
public theorem same_pins {z x : F} (h : Fixed S z x) : OnPins S (x - z) := by
  rw [onPins_iff]
  intro i j e
  apply h i j
  exact e.imp (fun hi hc => L.away _ _ hc hi) (fun hj hc => L.away _ _ hc hj)

open scoped Classical in
public theorem denominator (S : Finset (V L)) (r : ℕ) [NeZero r] :
    ∃ c : ℕ, 0 < c ∧ c * Fintype.card (pinnedCycles S (ZMod r)) =
      r ^ (Fintype.card (V L) * Fintype.card (V L)) := by
  have hd := (pinnedCycles S (ZMod r)).card_addSubgroup_dvd_card
  simp only [Nat.card_eq_fintype_card, Flow, Fintype.card_fun, ZMod.card, ← pow_mul] at hd
  obtain ⟨c, hc⟩ := hd
  refine ⟨c, ?_, by rw [hc, mul_comm]⟩
  have hp := pow_pos (NeZero.pos r) (Fintype.card (V L) * Fintype.card (V L))
  rw [hc] at hp
  exact Nat.pos_of_mul_pos_left hp

open scoped Classical in
private theorem count_pins {x z : F} (h : Fixed S z x) :
    (#{y : cycles L (ZMod r) | OnPins S (x + y.val - z)} : ℕ) =
      Fintype.card (pinnedCycles S (ZMod r)) := by
  rw [← Fintype.card_congr (pinEquiv S (ZMod r)), Fintype.card_subtype]
  congr 1
  apply filter_congr
  intro y _
  rw [onPins_iff]
  have hx := (onPins_iff S z x).mp (same_pins h)
  exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun hij => by
    simp [hx i j hij]

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {L : Board} {D r : ℕ} [NeZero r] {S : Finset (V L)} {I W : Type*} [AddCommGroup W]
local notation "F" => Flow L (ZMod r)

open scoped Classical in
/-- Number of circulation translates for which an event holds. -/
@[expose] public noncomputable def hits (f : F → Prop) (x : F) : ℤ :=
  (#{y : cycles L (ZMod r) | f (x + y.val)} : ℕ)

open scoped Classical in
/-- Counts do not depend on which admissible corrected flow was used. -/
private theorem invariant_count (h : Room S D) {b : V L → ZMod r} (f : F → Prop)
    {T U : Finset (V L)} (ht : #T ≤ D) (hu : #U ≤ D)
    (df : Depends (S ∪ T) (indicator f)) (dg : Depends (S ∪ U) (indicator f))
    {x y : F} (hx : Near (S ∪ T) b x) (hy : Near (S ∪ U) b y) :
    hits f x = hits f y := by
  obtain ⟨w, nw, hw⟩ := unit_weights h b
  let χ : AddChar (ZMod r) ℂ := ZMod.stdAddChar
  have eq (a : F) (A : Finset (V L)) (da : Depends (S ∪ A) (indicator f)) (ha : #A ≤ D)
      (hx' : Near (S ∪ A) b a) :
      w 0 * (hits f a : ℂ) = (∑ i with fiber i = fiber 0,
        transform χ (indicator f) i * w i) * (Fintype.card (cycles L (ZMod r)) : ℂ) := by
    obtain ⟨va, g, hg, de⟩ := hx'
    have nz : (Fintype.card (ZMod r) : ℂ) ≠ 0 := by
      rw [ZMod.card]; exact_mod_cast NeZero.ne r
    have e := mass χ ZMod.injective_stdAddChar h ha hg va de w hw _
      (supported χ ZMod.injective_stdAddChar da)
    simp_rw [inversion χ ZMod.injective_stdAddChar nz] at e
    simpa [hits, indicator] using e
  have wn : w 0 ≠ 0 := right_ne_zero_of_mul ((nw 0).symm ▸ one_ne_zero)
  exact_mod_cast mul_left_cancel₀ wn ((eq x T df ht hx).trans (eq y U dg hu hy).symm)

open scoped Classical in
omit [NeZero r] in
/-- An affine equation supported on a small set of stars and valid at each local completion. -/
@[expose] public def LocalLaw (S : Finset (V L)) (D : ℕ) (b : V L → ZMod r) (z : F)
    (T : I → Finset (V L)) (e : I → F → Prop) (A : (I → ℤ) →+ W) (d : W) :=
  ∃ U : Finset (V L), #U ≤ D ∧
    (∀ m n, (∀ i, T i ⊆ U → m i = n i) → A m = A n) ∧
    ∀ x, Near (S ∪ U) b x → OnPins S (x - z) → A (fun i => if e i x then 1 else 0) = d

open scoped Classical in
public theorem linear_lift (h : Room S D) {b : V L → ZMod r} {z : F} (hz : Near S b z)
    (T : I → Finset (V L)) (ht : ∀ i, #(T i) ≤ D)
    (e : I → F → Prop) (he : ∀ i, Depends (T i) (indicator (e i)))
    (x : I → F) (hx : ∀ i, Near (S ∪ T i) b (x i))
    (A : (I → ℤ) →+ W) (d : W) (law : LocalLaw S D b z T e A d) :
    A (fun i => hits (Event S z (e i)) (x i)) =
      (Fintype.card (pinnedCycles S (ZMod r))) • d := by
  obtain ⟨U, hu, dep, ok⟩ := law
  obtain ⟨g, hg⟩ := intact_nonempty (h.union (U := U) (by omega))
  obtain ⟨a, va, fa, da⟩ := repair ((Nat.le_add_right _ _).trans_lt h)
    hz (c := b) (fun _ _ => rfl) (L.mono _ _ subset_union_left hg)
  let Y := univ.filter fun y : cycles L (ZMod r) => OnPins S (a + y.val - z)
  let v (y : cycles L (ZMod r)) (i : I) : ℤ := if e i (a + y.val) then 1 else 0
  have eq : A (fun i => hits (Event S z (e i)) (x i)) = A (∑ y ∈ Y, v y) := by
    apply dep
    intro i hi
    rw [invariant_count h _ (ht i) hu (event_local (he i) (by intro i h; exact h))
      (event_local (he i) hi) (hx i) ⟨va, g, hg, da⟩, Finset.sum_apply]
    simp only [hits, sum_boole, filter_filter, Nat.cast_inj, Y, v]
    apply congrArg Finset.card
    ext y
    rw [mem_filter, mem_filter]
    rfl
  rw [eq, map_sum, ← count_pins fa, ← sum_const]
  refine sum_congr rfl fun y hy => ok _ ?_ (mem_filter.mp hy).2
  exact ⟨fun i j h' => by simp [va i j h', y.property.1 i j h'], g, hg,
    by rw [div_add, da, y.property.2, add_zero]⟩

end Cslib.Logic.PL.CoupledFlow
