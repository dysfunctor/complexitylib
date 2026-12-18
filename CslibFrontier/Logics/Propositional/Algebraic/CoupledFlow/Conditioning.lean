/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Tests
import Mathlib.Tactic.Ring

/-!
# Joint support under an extra probe

Condition a width-2d moment matrix by multiplying each width-d event
by the probe indicator. Every supported conditioned event then has a
signed witness from the original support. The same invariant excludes
all rejections by the original rules.

## Main definitions

* `DoubleSolves` imposes all affine laws under two pins.
* `JointAt` requires a common support at a specified probe.
* `SurvivesConditioning` allows rejections for failure of `JointAt`.

## Main results

* `survives_conditioning` transfers a stable supported set to the
  additional joint-support test at half the width.
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {I J : Type} [Fintype I] {d : ℕ}

/-- The affine moment laws with both patterns pinned, including outside
the inspected scope. Each pattern individually has width at most d. -/
@[expose] public def DoubleSolves (H : I → Finset J) (F : Set (Pattern I d))
    (a i : Pattern I d) (z : Pair I d → ℤ) :=
  ∀ (lhs : (Pair I d → ℤ) →+ ℤ) (rhs : ℤ) (U : Finset I), #U ≤ 2 * d →
    (∀ m n, (∀ j, scope j ⊆ U → m j = n j) → lhs m = lhs n) →
    (∀ x, Allowed H F a U x → matchesOn i x → lhs (table x) = rhs) → lhs z = rhs

/-- At the probe a, one positive matrix must support a signed solution
for each supported pattern i under the combined pins a and i. -/
@[expose] public def JointAt (H : I → Finset J) (F : Set (Pattern I d)) (a : Pattern I d) :=
  ∃ n G, Gram H F a n G ∧ ∀ i, 0 < G (i, i) →
    ∃ z, DoubleSolves H F a i z ∧ ∀ j, z (j, j) ≠ 0 → 0 < G (i, j)

/-- No finite history refutes the empty pattern, even when failure of
joint support is also allowed to reject any probe. -/
@[expose] public def SurvivesConditioning (H : I → Finset J) (d : ℕ) :=
  ∀ log : ℕ → Set (Pattern I d), log 0 = ∅ →
    (∀ t a, a ∈ log (t + 1) → a ∈ log t ∨
      Reject H (log t) a ∨ ¬ JointAt H (log t) a) →
    ∀ t, ¬ Reject H (log t) (empty I d) ∧ JointAt H (log t) (empty I d)

variable {H : I → Finset J} {F : Set (Pattern I d)} {a i : Pattern I d}

/-- Forgetting the extra test recovers the original exclusion history. -/
public theorem SurvivesConditioning.survives (h : SurvivesConditioning H d) : Survives H d :=
  fun log h₀ step t => (h log h₀ (fun n i hi => (step n i hi).imp_right Or.inl) t).1

private theorem DoubleSolves.forget {z : Pair I d → ℤ} {b : Pattern I d}
    (h : DoubleSolves H F a i z) (le : ∀ x, both (a, i) x → matchesOn b x) :
    Solves H F b 1 z := by
  intro l
  obtain ⟨U, hu, dep, ok⟩ := l.valid
  rw [one_smul]
  exact h _ _ U hu dep fun x hx hi => ok x ⟨le x ⟨hx.1, hi⟩, hx.2⟩

namespace Probe

variable {n : ℕ} {bad : Set (Pattern I (2 * d))} {g : Pair I (2 * d) → ℤ}

private def widen (a : Pattern I d) : Pattern I (2 * d) :=
  ⟨a.vars, a.small.trans (by omega), a.bits⟩

open scoped Classical in
private noncomputable def merge (a i : Pattern I d) : Pattern I (2 * d) :=
  ⟨a.vars ∪ i.vars, scope_le (a, i), fun j => if j ∈ a.vars then a.bits j else i.bits j⟩

private def Compatible (a i : Pattern I d) :=
  ∀ j ∈ a.vars, j ∈ i.vars → a.bits j = i.bits j

omit [Fintype I] in
private theorem merge_spec {x : I → Bool} :
    Compatible a i ∧ matchesOn (merge a i) x ↔ matchesOn a x ∧ matchesOn i x := by
  classical
  constructor
  · rintro ⟨h, hx⟩
    constructor
    · intro j hj
      simpa [merge, hj] using hx j (mem_union_left i.vars hj)
    · intro j hj
      have hh := hx j (mem_union_right a.vars hj)
      by_cases ha : j ∈ a.vars
      · simpa [merge, ha, h j ha hj] using hh
      · simpa [merge, ha] using hh
  · rintro ⟨ha, hi⟩
    refine ⟨fun j hj hk => (ha j hj).symm.trans (hi j hk), ?_⟩
    intro j hj
    change x j = if j ∈ a.vars then a.bits j else i.bits j
    split
    · exact ha j (by assumption)
    · exact hi j (by simp only [merge, mem_union] at hj; tauto)

open scoped Classical in
/-- Compress a large event matrix by intersecting both of its arguments with a.
Conflicts give zero rows and columns. Distinct indices may merge. -/
private noncomputable def mask (a : Pattern I d) :
    (Pair I (2 * d) → ℤ) →+ (Pair I d → ℤ) where
  toFun g u := if Compatible a u.1 ∧ Compatible a u.2 then
    g (merge a u.1, merge a u.2) else 0
  map_zero' := by ext; simp
  map_add' _ _ := by ext u; by_cases h : Compatible a u.1 ∧ Compatible a u.2 <;> simp [h]

open scoped Classical in
omit [Fintype I] in
private theorem mask_table (a : Pattern I d) (x : I → Bool) :
    mask a (table x) = if matchesOn a x then table x else 0 := by
  classical
  ext u
  change (if Compatible a u.1 ∧ Compatible a u.2 then
    table x (merge a u.1, merge a u.2) else 0) = _
  rw [ite_apply]
  have h₁ := merge_spec (a := a) (i := u.1) (x := x)
  have h₂ := merge_spec (a := a) (i := u.2) (x := x)
  simp only [table, Pi.zero_apply]
  rw [← ite_and, ← ite_and]
  congr 1
  apply propext
  simp only [both]
  tauto

open scoped Classical in
omit [Fintype I] in
private theorem mask_local {U : Finset I} {m n : Pair I (2 * d) → ℤ}
    (h : ∀ j, scope j ⊆ a.vars ∪ U → m j = n j)
    (j : Pair I d) (hj : scope j ⊆ U) : mask a m j = mask a n j := by
  have hu : scope (merge a j.1, merge a j.2) ⊆ a.vars ∪ U := by
    simp only [scope, merge] at hj ⊢
    exact union_subset (union_subset_union Subset.rfl (subset_union_left.trans hj))
      (union_subset_union Subset.rfl (subset_union_right.trans hj))
  simp [mask, h _ hu]

/-- Push the coefficients through the merging map, summing over each fiber. -/
private theorem mask_positive (a : Pattern I d) (hg : Positive (fun i j => g (i, j))) :
    Positive (fun i j => mask a g (i, j)) := by
  classical
  intro c
  let v (i : Pattern I d) := if Compatible a i then c i else 0
  let C (k : Pattern I (2 * d)) := ∑ i, if merge a i = k then v i else 0
  have move (f : Pattern I (2 * d) → ℝ) :
      ∑ k, C k * f k = ∑ i, v i * f (merge a i) := by
    simp only [C, sum_mul]
    rw [sum_comm]
    simp [ite_mul]
  have h := hg C
  have eq (k : Pattern I (2 * d)) : ∑ l, C k * C l * (g (k, l) : ℝ) =
      C k * ∑ j, v j * (g (k, merge a j) : ℝ) := by
    rw [← move (fun l => (g (k, l) : ℝ)), mul_sum]
    simp only [mul_assoc]
  simp_rw [eq] at h
  rw [move (fun k => ∑ j, v j * (g (k, merge a j) : ℝ))] at h
  refine h.trans (le_of_eq ?_)
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hi : Compatible a i <;> by_cases hj : Compatible a j <;>
    simp [v, mask, hi, hj, mul_assoc]

private theorem allowed_down {U : Finset I} {x : I → Bool} {p : Pattern I (2 * d)}
    (hf : ∀ c ∈ F, widen c ∈ bad)
    (hx : Allowed H bad p U x) (ha : matchesOn a x) {T : Finset I} (ht : T ⊆ U) :
    Allowed H F a T x :=
  ⟨ha, fun l h e => hx.2.1 l h (e.trans ht),
    fun c hc h => hx.2.2 _ (hf c hc) (h.trans ht)⟩

open scoped Classical in
omit [Fintype I] in
private theorem union_bound (a : Pattern I d) {U : Finset I} (hu : #U ≤ 2 * d) :
    #(a.vars ∪ U) ≤ 2 * (2 * d) := by
  have := (card_union_le a.vars U).trans (Nat.add_le_add a.small hu)
  omega

/-- Homogenize the law by replacing its right side by the same multiple of
the probe indicator. It then vanishes even outside the conditioned event. -/
private theorem mask_solves (hg : Solves H bad (empty I (2 * d)) n g)
    (hf : ∀ c ∈ F, widen c ∈ bad) (a : Pattern I d) :
    ∀ l : Law H F a, l.lhs (mask a g) = g (widen a, widen a) * l.rhs := by
  classical
  intro l
  obtain ⟨U, hu, dep, ok⟩ := l.valid
  let f : (Pair I (2 * d) → ℤ) →+ ℤ :=
    { toFun z := l.lhs (mask a z) - z (widen a, widen a) * l.rhs
      map_zero' := by simp
      map_add' _ _ := by simp [add_mul]; ring }
  have eq := hg ⟨f, 0, a.vars ∪ U, union_bound a hu, fun u v h => by
    change l.lhs (mask a u) - u _ * _ = l.lhs (mask a v) - v _ * _
    rw [dep _ _ (mask_local h), h (widen a, widen a) (by simp [scope, widen])],
    fun x hx => by
      change l.lhs (mask a (table x)) - table x (widen a, widen a) * l.rhs = 0
      rw [mask_table]
      have he : both (widen a, widen a) x ↔ matchesOn a x := and_self_iff
      by_cases ha : matchesOn a x
      · rw [ite_eq_left ha, ok x (allowed_down hf hx ha subset_union_right)]
        simp [table, he, ha]
      · simp [table, he, ha]⟩
  exact sub_eq_zero.mp (eq.trans (smul_zero _))

private theorem mask_double {z : Pair I (2 * d) → ℤ}
    (hi : Compatible a i) (hz : Solves H bad (merge a i) 1 z)
    (hf : ∀ c ∈ F, widen c ∈ bad) : DoubleSolves H F a i (mask a z) := by
  classical
  intro l b U hu dep ok
  have eq := hz ⟨l.comp (mask a), b, a.vars ∪ U, union_bound a hu,
    fun _ _ h => dep _ _ (mask_local h), fun x hx => by
      obtain ⟨ha, hi'⟩ := merge_spec.mp ⟨hi, hx.1⟩
      change l (mask a (table x)) = b
      rw [mask_table, ite_eq_left ha]
      exact ok x (allowed_down hf hx ha subset_union_right) hi'⟩
  exact eq.trans (one_smul _ _)

private theorem mask_gram (hg : Gram H bad (empty I (2 * d)) n g)
    (hf : ∀ c ∈ F, widen c ∈ bad) (ha : 0 < g (widen a, widen a)) :
    Gram H F a (g (widen a, widen a)).toNat (mask a g) := by
  refine ⟨by omega, mask_positive a hg.2.1, fun j => ?_, fun l => ?_⟩
  · simp only [mask, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    split
    · exact hg.2.2.1 _
    · exact le_rfl
  · rw [mask_solves hg.2.2.2 hf a, nsmul_eq_mul, Int.toNat_of_nonneg ha.le]

private theorem at_probe
    (supp : ∀ i, 0 < g (i, i) ↔ i ∉ bad)
    (witness : ∀ i, i ∉ bad → ∃ z, Solves H bad i 1 z ∧
      ∀ j, z (j, j) ≠ 0 → 0 < g (i, j))
    (hf : ∀ c ∈ F, widen c ∈ bad) (a i : Pattern I d) (hi : 0 < mask a g (i, i)) :
    ∃ z, DoubleSolves H F a i z ∧ ∀ j, z (j, j) ≠ 0 → 0 < mask a g (i, j) := by
  classical
  by_cases hc : Compatible a i
  · have hm : 0 < g (merge a i, merge a i) := by simpa [mask, hc] using hi
    obtain ⟨z, hz, hs⟩ := witness _ ((supp _).mp hm)
    refine ⟨_, mask_double hc hz hf, ?_⟩
    intro j hj
    by_cases hj' : Compatible a j
    · have hne : z (merge a j, merge a j) ≠ 0 := by simpa [mask, hj'] using hj
      simpa [mask, hc, hj'] using hs _ hne
    · simp [mask, hj'] at hj
  · simp [mask, hc] at hi

private theorem passed (pass : ¬ Reject H bad (widen a))
    (hf : ∀ c ∈ F, widen c ∈ bad) (cert : JointAt H F a) :
    ¬ Reject H F a := by
  rintro (⟨K, ps, inputs, refute⟩ | hp | hz)
  · apply pass
    refine .pc K ps ?_ (refute.mono (by intro i hi; exact hi) (by omega))
    intro p hp
    obtain ⟨U, hu, dep, ok⟩ := inputs p hp
    exact ⟨U, by omega, dep, fun x hx => ok x (allowed_down hf hx hx.1 Subset.rfl)⟩
  · obtain ⟨m, M, hM, _⟩ := cert
    exact hp ⟨m, M, hM⟩
  · obtain ⟨m, M, hM, hs⟩ := cert
    have he : M (empty I d, empty I d) = (m : ℤ) := by
      simpa using hM.2.2.2.spec (empty I d, empty I d) 1
        (fun x _ => by simp [table, both, matchesOn, empty])
    obtain ⟨z, hz', _⟩ := hs (empty I d) (by rw [he]; exact_mod_cast hM.1)
    exact hz ⟨z, hz'.forget fun _ h => h.1⟩

end Probe

open Probe

/-- Stable exclusion sharing with a common support at width 2d suffices for
exclusion sharing with a fresh joint-support test at every width-d probe. -/
public theorem survives_conditioning {bad : Set (Pattern I (2 * d))} {n : ℕ}
    {g : Pair I (2 * d) → ℤ} (hg : Gram H bad (empty I (2 * d)) n g)
    (witness : ∀ i, i ∉ bad → ∃ z, Solves H bad i 1 z ∧
      ∀ j, z (j, j) ≠ 0 → 0 < g (i, j))
    (pass : ∀ a, a ∉ bad → ¬ Reject H bad a) :
    SurvivesConditioning H d ∧ Joint H d := by
  have supp (i) : 0 < g (i, i) ↔ i ∉ bad := by
    refine ⟨fun h hi => h.ne' (hg.2.2.2.zero hi), fun hi => ?_⟩
    obtain ⟨z, hz, hs⟩ := witness i hi
    exact hs i (by simp [hz.normalize])
  have he : widen (empty I d) ∉ bad := by
    apply (supp _).mp
    change 0 < g (empty I _, empty I _)
    rw [hg.2.2.2.normalize]
    exact_mod_cast hg.1
  constructor
  · have step (E : Set (Pattern I d)) (hE : ∀ c ∈ E, widen c ∈ bad)
        (b : Pattern I d) (hb : widen b ∉ bad) : ¬ Reject H E b ∧ JointAt H E b := by
      have cert : JointAt H E b :=
        ⟨_, _, mask_gram hg hE ((supp _).mpr hb), at_probe supp witness hE b⟩
      exact ⟨passed (pass _ hb) hE cert, cert⟩
    intro log h₀ learn t
    have hist (k) : ∀ c ∈ log k, widen c ∈ bad := by
      induction k with
      | zero => simp [h₀]
      | succ k ih =>
        intro c hc
        by_contra hn
        obtain ⟨h₁, h₂⟩ := step _ ih c hn
        rcases learn k c hc with h | h | h
        · exact hn (ih c h)
        · exact h₁ h
        · exact h h₂
    exact step _ (hist t) _ he
  · let E := {c : Pattern I d | widen c ∈ bad}
    have hE : ∀ c ∈ E, widen c ∈ bad := fun _ h => h
    have pos (i : Pattern I d) :
        0 < mask (empty I d) g (i, i) ↔ i ∉ E := by
      classical
      have hc : Compatible (empty I d) i := by simp [Compatible, empty]
      have hm : merge (empty I d) i = widen i := by
        cases i
        simp [merge, widen, empty]
      simpa [E, mask, hc, hm] using supp (widen i)
    refine ⟨E, _, _, mask_gram hg hE ((supp _).mpr he), pos, ?_⟩
    intro i hi
    obtain ⟨z, hz, hs⟩ := at_probe supp witness hE _ _ ((pos i).mpr hi)
    exact ⟨z, hz.forget (fun _ h => h.2), hs⟩

end Cslib.Logic.PL.CoupledFlow
