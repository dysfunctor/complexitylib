/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import CslibFrontier.Probability.PMF.BindFailure
import Mathlib.Tactic.Ring

/-!
# Quadratic bad-event union bounds

When each `List.foldlM` step of cost `c = cost a` from a good state `s` turns bad with probability
at most `c * (2 * size s + c) * δ` and increases `size` by at most `c` on good transitions, summing
over a list `xs` yields a bad-state probability bound of at most `S * (2 * size s + S) * δ` where
`S = (xs.map cost).sum` (`foldlM_toOuterMeasure_bad_quad_le`), corresponding to `∑ (2t + 1) = Q²`
from `size s = 0`.

## Main results

* `Cslib.OracleComp.foldlM_toOuterMeasure_bad_quad_le`: quadratic bad-event accumulation over a
  monadic list fold `List.foldlM`.
-/

public section

namespace Cslib.OracleComp

open scoped ENNReal

/-- **Sequential quadratic bad-event accumulation** over `List.foldlM`: if each step `step acc a`
from a good state `s` (`¬bad s`) turns bad with probability at most `cost a * (2 * size s + cost a)
* δ` and raises `size` by at most `cost a` on good supported transitions, then executing `xs` via
`xs.foldlM step acc` reaches a bad state with probability at most
`((xs.map cost).sum * (2 * size s + (xs.map cost).sum)) * δ`. -/
theorem foldlM_toOuterMeasure_bad_quad_le {α β σ : Type}
    (step : β → α → StateT σ PMF β) (bad : σ → Prop)
    (cost : α → ℕ) (size : σ → ℕ) (δ : ℝ≥0∞)
    (hstep : ∀ acc a s, ¬bad s →
      (step acc a s).toOuterMeasure {x | bad x.2} ≤ (cost a * (2 * size s + cost a) : ℕ) * δ)
    (hgrow : ∀ acc a s, ¬bad s → ∀ x ∈ (step acc a s).support, ¬bad x.2 →
      size x.2 ≤ size s + cost a)
    (xs : List α) (acc : β) (s : σ) (hs : ¬bad s) :
    ((xs.foldlM step acc).run s).toOuterMeasure {x | bad x.2} ≤
      ((xs.map cost).sum * (2 * size s + (xs.map cost).sum) : ℕ) * δ := by
  induction xs generalizing acc s with
  | nil =>
    simp only [List.foldlM_nil, StateT.run_pure, Probability.PMF.monad_pure_eq_pure,
      PMF.toOuterMeasure_pure_apply, ite_eq_right (show (acc, s) ∉ {x : β × σ | bad x.2} from hs)]
    exact zero_le
  | cons a xs ih =>
    simp only [List.foldlM_cons, StateT.run_bind, Probability.PMF.monad_bind_eq_bind,
      List.map_cons, List.sum_cons]
    set S : ℕ := (xs.map cost).sum
    set M : ℕ := S * (2 * (size s + cost a) + S)
    have halg : cost a * (2 * size s + cost a) + M =
        (cost a + S) * (2 * size s + (cost a + S)) := by
      dsimp only [M]
      ring
    calc
      ((step acc a s).bind fun y => (xs.foldlM step y.1).run y.2).toOuterMeasure {x | bad x.2}
          ≤ (step acc a s).toOuterMeasure {x | bad x.2} + (M : ℝ≥0∞) * δ :=
            Probability.PMF.toOuterMeasure_bind_le_add _ _ _ _ _ fun y hmem hy =>
              (ih y.1 y.2 hy).trans (by
                simp only [M]
                gcongr
                exact hgrow acc a s hs y hmem hy)
      _ ≤ (cost a * (2 * size s + cost a) : ℕ) * δ + (M : ℝ≥0∞) * δ :=
            add_le_add (hstep acc a s hs) le_rfl
      _ = ((cost a + S) * (2 * size s + (cost a + S)) : ℕ) * δ := by
            rw [← add_mul, ← Nat.cast_add, halg]

end Cslib.OracleComp
