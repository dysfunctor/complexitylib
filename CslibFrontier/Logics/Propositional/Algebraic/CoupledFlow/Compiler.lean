/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Signals
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Binary
import Mathlib.Tactic.Linarith

/-!
# Compiling the two modular totals

Attach a vertex to each bit predicate. Local addition preserves a linear lift
of each flow equation. Two extra rows per digit identify readings of an edge
at its two endpoints. Summing the equations then cancels all edge terms.
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {U Ω : Type}

/-- A Boolean observation at one vertex. -/
public abbrev Atom (U Ω : Type) := U × (Ω → Prop)

variable (M : View U Ω)

open scoped Classical in
/-- Interpret a column at the view of its owner. -/
@[expose] public noncomputable def observe (w : Ω) (b : Atom U Ω) : Bool :=
  decide (b.2 (M.see b.1 w))

/-- The row has one selected column when its owners are good. Repeated
occurrences get separate ports during regularization. -/
@[expose] public def Legal (t : Fin 3 → Atom U Ω) :=
  ∀ w, (∀ i, M.good (t i).1 w) →
    (observe M w (t 0)).toNat + (observe M w (t 1)).toNat + (observe M w (t 2)).toNat = 1

/-- Resource bound for a family of legal ternary equations entailing a
property of real column values once false indicators are zero. -/
public abbrev Enforce := Forces (Legal M) (fun a => ∀ v, a (v, fun _ => False) = 0)

variable {M} {n : ℕ}

open scoped Classical in
private theorem batch {ι : Type} (s : Finset ι) (cost : ι → ℕ)
    (P : ι → (Atom U Ω → ℝ) → Prop)
    (h : ∀ i ∈ s, Enforce M (cost i) (P i)) :
    Enforce M (∑ i ∈ s, cost i) (fun a => ∀ i ∈ s, P i a) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    refine ((h i (by simp)).pair (ih fun j hj => h j (mem_insert_of_mem hj))).imp le_rfl ?_
    intro a _ ha
    simpa only [forall_mem_insert] using ha

private def views (M : View U Ω) (v : U) : Set Ω := {u | ∃ w, M.good v w ∧ M.see v w = u}

open scoped Classical in
private theorem liftAt (v : U) {P : Binary.Val Ω → Prop} (h : Binary.Force (views M v) n P) :
    Enforce M n (fun a => P (fun p => a (v, p))) := by
  obtain ⟨F, hf, hl, he⟩ := h
  let tag (t : Fin 3 → Ω → Prop) (j : Fin 3) : Atom U Ω := (v, t j)
  refine ⟨F.image tag, card_image_le.trans hf, ?_, ?_⟩
  · intro t ht w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
    exact hl u hu _ ⟨w, hw 0, rfl⟩
  · intro a z ha
    exact he _ (z v) fun t ht => ha _ (mem_image_of_mem tag ht)

open scoped Classical in
private theorem copyBit (v u : U) (x y : Ω → Prop)
    (same : ∀ w, x (M.see v w) ↔ y (M.see u w)) :
    Enforce M 2 (fun a => a (v, x) = a (u, y)) := by
  let c : Atom U Ω := (v, fun w => ¬ x w)
  let z : Atom U Ω := (v, fun _ => False)
  let t (i : Atom U Ω) : Fin 3 → Atom U Ω := fun j => if j = 0 then i else if j = 1 then c else z
  refine ⟨{t (v, x), t (u, y)}, (card_insert_le _ _).trans (by simp), ?_, ?_⟩
  · intro b hb w _
    rcases mem_insert.mp hb with rfl | h
    · by_cases e : x (M.see v w) <;> simp [observe, t, c, z, e]
    · rw [mem_singleton.mp h]
      by_cases e : y (M.see u w) <;> simp [observe, t, c, z, same w, e]
  · intro a _ ha
    have e := ha (t (v, x)) (by simp)
    have f := ha (t (u, y)) (by simp)
    exact add_right_cancel (add_right_cancel (e.trans f.symm))

private theorem copyWord (n : ℕ) (v u : U) (x y : Ω → ℕ)
    (same : ∀ w, x (M.see v w) = y (M.see u w)) :
    Enforce M (2 * n) (fun a =>
      Binary.read n x (fun p => a (v, p)) = Binary.read n y (fun p => a (u, p))) := by
  induction n generalizing x y with
  | zero => exact ⟨∅, by simp [Binary.read]⟩
  | succ n ih =>
    have b := copyBit (M := M) v u (fun w => x w % 2 = 1) (fun w => y w % 2 = 1)
      (fun w => by rw [same w])
    have h := ih (fun w => x w / 2) (fun w => y w / 2) (fun w => by rw [same w])
    refine (b.pair h).imp (by omega) ?_
    rintro a _ ⟨e, f⟩
    rw [Binary.read, Binary.read, e, f]

variable [Fintype U] {r : ℕ}

private noncomputable def digitValue (n : ℕ) (u : U) (x : Ω → ZMod r)
    (a : Atom U Ω → ℝ) : ℝ :=
  Binary.read n (fun w => (x w).val) fun p => a (u, p)

open scoped Classical in
private theorem matchEdges (n : ℕ) (E : U → U → Prop) (x : Ω → U → U → ZMod r)
    (he : ∀ i j w, x (M.see i w) i j = x (M.see j w) i j) :
    Enforce M ((∑ i, #{j | E i j}) * (2 * n)) (fun a =>
      ∀ i j, E i j → digitValue n i (fun w => x w i j) a =
        digitValue n j (fun w => x w i j) a) := by
  let P (i j : U) (a : Atom U Ω → ℝ) := digitValue n i (fun w => x w i j) a =
    digitValue n j (fun w => x w i j) a
  let out (i : U) := univ.filter (E i)
  have h (i : U) : Enforce M (#(out i) * (2 * n)) (fun a => ∀ j ∈ out i, P i j a) := by
    have t := batch (M := M) (out i) (fun _ => 2 * n) (P i) (fun j _ =>
      copyWord n i j (fun w => (x w i j).val) (fun w => (x w i j).val)
        (fun w => by rw [he i j w]))
    simpa using t
  refine (batch univ (fun i => #(out i) * (2 * n))
    (fun i a => ∀ j ∈ out i, P i j a) (fun i _ => h i)).imp (by rw [sum_mul]) ?_
  exact fun a _ ha i j hij => ha i (mem_univ _) j (mem_filter.mpr ⟨mem_univ _, hij⟩)

open scoped Classical in
private theorem sumLinear {I : Type} (f : U → (I → ℝ) → ℝ)
    (h : ∀ v, LinearZ (f v)) : LinearZ (fun x => ∑ v, f v x) := by
  suffices ∀ s : Finset U, LinearZ (fun x => ∑ v ∈ s, f v x) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (LinearZ.zero (I := I))
  | @insert v s hv ih => simpa only [sum_insert hv] using (h v).add ih

open scoped Classical in
private theorem localTotals (n : ℕ) (hr : 2 * r < 2 ^ n) (hr1 : 1 < r)
    (E : U → U → Prop) (x : Ω → U → U → ZMod r) (s : U → Ω → Prop) (o : U)
    (h : ∀ i w, w ∈ views M i →
      (∑ j with E i j, x w i j) = (∑ j with E j i, x w j i) +
        (if s i w then 1 else 0) + ((if i = o then 1 else 0 : ℕ) : ZMod r)) :
    ∃ f : (Atom U Ω → ℝ) → ℝ, LinearZ f ∧
      Enforce M ((2 * (∑ i, #{j | E i j}) + Fintype.card U * 10) * (128 * (n + 1)))
        (fun a => (∑ i, ∑ j with E i j, digitValue n i (fun w => x w i j) a) -
          (∑ i, ∑ j with E j i, digitValue n i (fun w => x w j i) a) -
          (∑ i, a (i, s i)) - 1 = (r : ℝ) * f a) := by
  let out i := univ.filter (E i)
  let inc i := univ.filter (fun j => E j i)
  let cost i := (#(out i) + #(inc i) + 10) * (128 * (n + 1))
  choose f hf ht using fun i => Binary.read_balance (views M i) hr1 n hr (out i) (inc i)
    (fun j w => x w i j) (fun j w => x w j i) (s i) (if i = o then 1 else 0)
    (by split <;> decide) (h i)
  let g (i : U) (a : Atom U Ω → ℝ) := f i (fun p => a (i, p))
  have hg (i : U) : LinearZ (g i) := (hf i).pull (fun p => some (i, p))
  refine ⟨_, sumLinear g hg, ?_⟩
  have bal : (∑ i, #(inc i)) = ∑ i, #(out i) := by
    simp only [inc, out, card_filter]
    rw [sum_comm]
  have budget : (∑ i, cost i) = (2 * (∑ i, #{j | E i j}) + Fintype.card U * 10) *
      (128 * (n + 1)) := by
    simp only [cost, ← sum_mul, sum_add_distrib, bal, sum_const, card_univ, smul_eq_mul,
      two_mul, out]
  rw [← budget]
  refine (batch (M := M) univ cost _ (fun i _ => liftAt i (ht i))).imp le_rfl ?_
  intro a _ ha
  have he := sum_congr (s₁ := univ) rfl ha
  simpa only [out, inc, sum_sub_distrib, ← mul_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    sum_ite_eq', mem_univ, ite_true, digitValue, g] using he

open scoped Classical in
/-- Both sides of a directed edge are read at their respective endpoints.
Imposing consistency and adding up the local equations leaves a single
integer linear form times the modulus. -/
private theorem total (n : ℕ) (hr : 2 * r < 2 ^ n) (hr1 : 1 < r)
    (E : U → U → Prop) (x : Ω → U → U → ZMod r) (s : U → Ω → Prop) (o : U)
    (he : ∀ i j w, x (M.see i w) i j = x (M.see j w) i j)
    (h : ∀ i w, w ∈ views M i →
      (∑ j with E i j, x w i j) = (∑ j with E j i, x w j i) +
        (if s i w then 1 else 0) + ((if i = o then 1 else 0 : ℕ) : ZMod r)) :
    ∃ f : (Atom U Ω → ℝ) → ℝ, LinearZ f ∧
      Enforce M (((2 * (∑ i, #{j | E i j}) + Fintype.card U * 10) * (128 * (n + 1))) +
        (∑ i, #{j | E i j}) * (2 * n))
        (fun a => (∑ i, a (i, s i)) + 1 = (r : ℝ) * f a) := by
  obtain ⟨f, hf, ht⟩ := localTotals n hr hr1 E x s o h
  refine ⟨_, hf.neg, (ht.pair (matchEdges n E x he)).imp le_rfl ?_⟩
  rintro a _ ⟨ha, hm⟩
  have cancel : (∑ i, ∑ j with E i j, digitValue n i (fun w => x w i j) a) =
      (∑ i, ∑ j with E j i, digitValue n i (fun w => x w j i) a) := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    split
    · exact hm i j (by assumption)
    · rfl
  rw [cancel, sub_self] at ha
  linarith

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {L : Board} {k q r : ℕ} (p : Switch k ≃ V L) (o : V L)

private def switchOn (v : V L) (w : State L k q) := p.symm v ∈ w.s

private theorem localCharge (s : Setting k) (t : ℕ) (ht : -(t : ZMod r) = 1) (v : V L) :
    charge p o r t s v = (if p.symm v ∈ s then 1 else 0) +
      ((if v = o then 1 else 0 : ℕ) : ZMod r) := by
  unfold charge
  rw [sum_eq_single (p.symm v)]
  · by_cases hv : v = o <;> simp [pt, hv, sub_eq_add_neg, ht]
  · intro j _ hj
    have ne : v ≠ p j := fun h => hj (p.eq_symm_apply.mpr h.symm)
    simp [pt, ne]
  · simp

open scoped Classical in
private theorem filteredDiv (v : V L) {x : Flow L (ZMod r)} (hx : Valid x) :
    div x v = (∑ j with L.edge v j, x v j) - ∑ j with L.edge j v, x j v := by
  rw [div, sum_sub_distrib]
  congr 1
  · exact (sum_subset (filter_subset _ _) fun j _ hj =>
      hx v j (by simpa using hj)).symm
  · exact (sum_subset (filter_subset _ _) fun j _ hj =>
      hx j v (by simpa using hj)).symm

open scoped Classical in
/-- A common word length n suffices for both modular layers. -/
public theorem force_layer {d n : ℕ} (size : L.size = 96 * d)
    (edges : (∑ i : V L, #{j | L.edge i j}) ≤ 10000 * d)
    (hr : 2 * r < 2 ^ n) (hr1 : 1 < r) (t : ℕ) (ht : -(t : ZMod r) = 1)
    (x : State L k q → Flow L (ZMod r))
    (seen : ∀ i w, x ((view p o q).see i w) = mask i (x w))
    (valid : ∀ i w, (view p o q).good i w →
      Valid (x w) ∧ div (x w) i = charge p o r t w.s i) :
    ∃ f : (Atom (V L) (State L k q) → ℝ) → ℝ, LinearZ f ∧
      Enforce (view p o q) (3000000 * d * (n + 1))
        (fun a => (∑ i, a (i, fun w => p.symm i ∈ w.s)) + 1 = (r : ℝ) * f a) := by
  have he (i j : V L) (w : State L k q) :
      x ((view p o q).see i w) i j = x ((view p o q).see j w) i j := by
    simp [seen, mask]
  have h (i : V L) (w : State L k q) (hw : w ∈ views (view p o q) i) :
      (∑ j with L.edge i j, x w i j) = (∑ j with L.edge j i, x w j i) +
        (if switchOn p i w then 1 else 0) + ((if i = o then 1 else 0 : ℕ) : ZMod r) := by
    obtain ⟨z, hz, rfl⟩ := hw
    obtain ⟨hv, hd⟩ := valid i z hz
    rw [filteredDiv i hv, localCharge p o _ t ht, sub_eq_iff_eq_add] at hd
    rw [seen]
    simpa [mask, switchOn, view, add_comm, add_left_comm, add_assoc] using hd
  obtain ⟨f, hf, H⟩ := total n hr hr1 L.edge x (switchOn p) o he (by simpa using h)
  refine ⟨f, hf, H.imp ?_ fun _ _ ha => ha⟩
  rw [show Fintype.card (V L) = 96 * d by simp [V, size]]
  calc
    _ ≤ (2 * (10000 * d) + 96 * d * 10) * (128 * (n + 1)) + (10000 * d) * (2 * n) := by gcongr
    _ ≤ _ := by nlinarith

end Cslib.Logic.PL.CoupledFlow
