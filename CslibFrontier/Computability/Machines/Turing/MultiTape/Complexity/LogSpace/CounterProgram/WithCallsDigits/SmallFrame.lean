/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms
import CslibFrontier.Foundations.Data.List.Range

/-!
# Counts and searches in a small frame

The rules of the saturated count (`Triple.countSat`) and of the bounded search
(`Triple.search`) take a loop invariant. The digit procedures run both loops with the global
registers fixed, a frame of `C` local registers below `2 ^ s`, and a test that changes only some
scratch registers. For that case the invariant is always the same: the global registers, the
small frame, and the local registers outside the scratch registers and the two loop registers.
The rules here fix it, so a test only has to keep the other registers and answer its predicate.

## Main results

* `Turing.CounterProgram.WithCalls.Triple.countSat_small`: the saturated count in a small frame.
* `Turing.CounterProgram.WithCalls.Triple.search_small`: the bounded search in a small frame.
-/

public section

namespace Turing.CounterProgram.WithCalls

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

namespace Triple

variable {n C s z t m : ℕ} {body : Stmt} {T : ℕ → Bool} {X : ℕ → Prop} {g rr : List ℕ}

/-- **The saturated count in a small frame.** With the global registers fixed at `g`, a frame of
`C` registers below `2 ^ s` and a test that changes only the scratch registers `X` and leaves in
`t` a positive value exactly if `T k`, the count ends with `min S (#{k < m ∣ T k})` in `c` and
changes only `c`, `z` and the scratch registers. The stored count stays below `2 ^ s`, since it is
at most the number of iterations. -/
theorem countSat_small {c S : ℕ} {b sat : Expr} (hF : ∀ r, Small C s r → Fits W G (g, r))
    (hrr : Small C s rr) (hc : c < C) (hz : z < C) (hcz : c ≠ z) (hXc : ¬ X c) (hXz : ¬ X z)
    (hm : m < 2 ^ s)
    (hb : ∀ r, Small C s r → (∀ j, ¬ X j → j ≠ c → j ≠ z → r.getD j 0 = rr.getD j 0) →
      b.eval r = m ∧ sat.eval r = S)
    (hs : ∀ k < m, ∀ r, Small C s r → (∀ j, ¬ X j → j ≠ c → j ≠ z → r.getD j 0 = rr.getD j 0) →
      r.getD z 0 = k → P.Triple w W G n (· = (g, r)) body fun y => y.1 = g ∧ Small C s y.2 ∧
        (∀ j, ¬ X j → y.2.getD j 0 = r.getD j 0) ∧ (0 < y.2.getD t 0 ↔ T k)) :
    P.Triple w W G n (· = (g, rr)) (.countSat c z t b sat body) fun y => y.1 = g ∧
      Small C s y.2 ∧ (∀ j, ¬ X j → j ≠ c → j ≠ z → y.2.getD j 0 = rr.getD j 0) ∧
      y.2.getD c 0 = min S ((List.range m).countP T) := by
  refine (countSat (m := m) (S := S) (T := T) (I := fun _ x => x.1 = g ∧ Small C s x.2 ∧
    ∀ j, ¬ X j → j ≠ c → j ≠ z → x.2.getD j 0 = rr.getD j 0) hcz (fun g' r' h => ?_)
    (fun _ ⟨g', r'⟩ ⟨h₁, h₂, h₃⟩ => ⟨(hb _ h₂ h₃).1, ?_⟩) fun k hk => ?_).conseq
    (fun _ h => h) fun _ ⟨⟨h₁, h₂, h₃⟩, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have q := hrr.write hc (Nat.two_pow_pos s)
    exact ⟨hF _ hrr, hF _ q, rfl, q.write hz (Nat.two_pow_pos s),
      fun j _ h₁ h₂ => by rw [getD_write_ne h₂, getD_write_ne h₁]⟩
  · simp only at h₁
    exact h₁ ▸ hF _ h₂
  · rintro ⟨g', r'⟩ ⟨⟨hg', hsm, hag⟩, hz', hc'⟩
    simp only at hg' hsm hag hz' hc'
    subst hg'
    obtain ⟨⟨g₁, r₁⟩, hrun, hg₁, hs₁, hag₁, ht₁⟩ := hs k hk r' hsm hag hz' _ rfl
    simp only at hg₁ hs₁ hag₁ ht₁
    subst hg₁
    have hA : ∀ j, ¬ X j → j ≠ c → j ≠ z → r₁.getD j 0 = rr.getD j 0 :=
      fun j h h' h'' => (hag₁ j h).trans (hag j h h' h'')
    have hs₂ := hs₁.write (v := min S ((List.range (k + 1)).countP T)) hc
      ((min_le_right _ _).trans_lt (List.countP_le_length.trans_lt
        (by rw [List.length_range]; omega)))
    refine ⟨_, hrun, by rw [hag₁ z hXz, hz'], by rw [hag₁ c hXc, hc'], (hb _ hs₁ hA).2, ht₁,
      hF _ hs₂, rfl, hs₂.write hz (by omega), fun j h₁ h₂ h₃ => ?_⟩
    rw [getD_write_ne h₃, getD_write_ne h₂, hA j h₁ h₂ h₃]

/-- **The bounded search in a small frame.** With the global registers fixed at `g`, a frame of
`C` registers below `2 ^ s` and a test that changes only the scratch registers `X` and leaves in
`t` a positive value exactly if `T k`, the search ends with the first `k < m` with `T k`, or `m`,
in `a` and changes only `a`, `z` and the scratch registers. -/
theorem search_small {a : ℕ} {b : Expr} (hF : ∀ r, Small C s r → Fits W G (g, r))
    (hrr : Small C s rr) (ha : a < C) (hz : z < C) (haz : a ≠ z) (hXa : ¬ X a) (hXz : ¬ X z)
    (hm : m < 2 ^ s)
    (hb : ∀ r, Small C s r → (∀ j, ¬ X j → j ≠ a → j ≠ z → r.getD j 0 = rr.getD j 0) →
      b.eval r = m)
    (hs : ∀ k < m, ∀ r, Small C s r → (∀ j, ¬ X j → j ≠ a → j ≠ z → r.getD j 0 = rr.getD j 0) →
      r.getD z 0 = k → P.Triple w W G n (· = (g, r)) body fun y => y.1 = g ∧ Small C s y.2 ∧
        (∀ j, ¬ X j → y.2.getD j 0 = r.getD j 0) ∧ (0 < y.2.getD t 0 ↔ T k)) :
    P.Triple w W G n (· = (g, rr)) (.search a z t b body) fun y => y.1 = g ∧
      Small C s y.2 ∧ (∀ j, ¬ X j → j ≠ a → j ≠ z → y.2.getD j 0 = rr.getD j 0) ∧
      y.2.getD a 0 = ((List.range m).find? T).getD m := by
  refine (search (m := m) (T := T) (I := fun _ x => x.1 = g ∧ Small C s x.2 ∧
    ∀ j, ¬ X j → j ≠ a → j ≠ z → x.2.getD j 0 = rr.getD j 0) haz (fun g' r' h => ?_)
    (fun _ ⟨g', r'⟩ ⟨h₁, h₂, h₃⟩ => ⟨hb _ h₂ h₃, ?_⟩) fun k hk => ?_).conseq
    (fun _ h => h) fun _ ⟨⟨h₁, h₂, h₃⟩, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have q := hrr.write ha hm
    exact ⟨hb _ hrr fun _ _ _ _ => rfl, hF _ hrr, hF _ q, rfl, q.write hz (Nat.two_pow_pos s),
      fun j _ h₁ h₂ => by rw [getD_write_ne h₂, getD_write_ne h₁]⟩
  · simp only at h₁
    exact h₁ ▸ hF _ h₂
  · rintro ⟨g', r'⟩ ⟨⟨hg', hsm, hag⟩, hz', ha'⟩
    simp only at hg' hsm hag hz' ha'
    subst hg'
    obtain ⟨⟨g₁, r₁⟩, hrun, hg₁, hs₁, hag₁, ht₁⟩ := hs k hk r' hsm hag hz' _ rfl
    simp only at hg₁ hs₁ hag₁ ht₁
    subst hg₁
    have hs₂ := hs₁.write ha (lt_of_le_of_lt
      (Cslib.ForMathlib.List.find?_range_getD_le_of_le T (m := k + 1) (by omega)) hm)
    refine ⟨_, hrun, by rw [hag₁ z hXz, hz'], by rw [hag₁ a hXa, ha'], ht₁, hF _ hs₂, rfl,
      hs₂.write hz (by omega), fun j h₁ h₂ h₃ => ?_⟩
    rw [getD_write_ne h₃, getD_write_ne h₂, hag₁ j h₁, hag j h₁ h₂ h₃]

end Triple

end Turing.CounterProgram.WithCalls
