/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.CellProbe.StaticLocalPRG

/-!
# Tests for static cell-probe local-map duality and space lower bounds

Exercises `ProbeTree.adaptiveCellCap`, `NonAdaptiveStaticScheme.toStaticScheme`,
`exists_nonAdaptive_solves_iff_exists_wordLocal_covers`, `polyEvalModP_isKSurjective`,
`siegel_cell_sampling_pow_lb`, and `polyEvalModP_twoProbe_quadratic_break_lb` on concrete
instances.
-/

@[expose] public section

namespace CslibFrontierTests.Computability.CellProbe.StaticLocalPRG

open Cslib Cslib.CellProbe

theorem adaptiveCellCap_concrete :
    ProbeTree.adaptiveCellCap 2 3 = 21 := by
  decide

theorem polyEvalModP_concrete_eval :
    polyEvalModP 5 2 3 (fun i => if i = 0 then 1 else 2) 0 = true ∧
      polyEvalModP 5 2 3 (fun i => if i = 0 then 1 else 2) 1 = false := by
  decide

theorem polyEvalModP_five_isTwoSurjective :
    IsKSurjective (polyEvalModP 5 2 3) 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact polyEvalModP_isKSurjective (p := 5) (K := 2) (N := 3) (by decide)

/-- Trivial 1-bit static scheme storing a `BitString 3` directly in `3` cells of width `1`. -/
def directBitScheme : NonAdaptiveStaticScheme (BitString 3) (Fin 3) Bool 3 1 1 where
  encode d := boolToMem d
  cells q _ := q
  decode _ vals := vals 0 == 1#1

theorem directBitScheme_solves :
    directBitScheme.Solves id ∧ directBitScheme.toStaticScheme.DepthBounded 1 ∧
      directBitScheme.toStaticScheme.IsNonAdaptive 1 := by
  refine ⟨fun d q => ?_, directBitScheme.toStaticScheme_depthBounded,
    directBitScheme.toStaticScheme_isNonAdaptive⟩
  change memToBool (boolToMem d) q = d q
  rw [memToBool_boolToMem]

theorem directBitScheme_wordLocal_covers :
    ∃ G : Mem 3 1 → BitString 3, IsWordLocal G 1 ∧ Set.range id ⊆ Set.range G :=
  (exists_nonAdaptive_solves_iff_exists_wordLocal_covers (D := BitString 3) (Q := Fin 3)
    (A := Bool) (S := 3) (w := 1) (t := 1) (Or.inl (by decide)) id).mp
    ⟨directBitScheme, directBitScheme_solves.1⟩

/-- Non-trivial `t = 2, w = 1` quadratic-break witness with `K = 30 < 34 ≤ S` and `K < N = 100`
(`p = 101` prime, `4 * (log₂ 100 + 1) + 2 = 30 ≤ 30`), where `100 ≤ 3 * S` strictly beats the
`K`-surjectivity bound `S ≥ 30`. -/
theorem polyEvalModP_twoProbe_concrete_lb {S : ℕ}
    (P : NonAdaptiveStaticScheme (Fin 30 → ZMod 101) (Fin 100) Bool S 1 2)
    (hsol : P.Solves (polyEvalModP 101 30 100)) :
    100 ≤ 3 * S := by
  have : Fact (Nat.Prime 101) := ⟨by decide⟩
  exact polyEvalModP_twoProbe_quadratic_break_lb (by decide) P hsol (by decide)

/-- Non-trivial Siegel cell-sampling witness with `N = 100, K = 10, p = 101, r = 9`:
`100 * 8 ^ 2 < 10 * S ^ 2` forces `S ≥ 26`, which strictly beats both `r = 9` (the `hS` hypothesis)
and `K = 10` (`K`-surjectivity). -/
theorem polyEvalModP_siegel_concrete_lb {S : ℕ}
    (P : NonAdaptiveStaticScheme (Fin 10 → ZMod 101) (Fin 100) Bool S 1 2)
    (hsol : P.Solves (polyEvalModP 101 10 100)) (hS : 9 ≤ S) :
    100 * 8 ^ 2 < 10 * S ^ 2 := by
  have : Fact (Nat.Prime 101) := ⟨by decide⟩
  exact siegel_cell_sampling_pow_lb
    (polyEvalModP_isKSurjective (p := 101) (K := 10) (N := 100) (by decide))
    P hsol (r := 9) (by decide) hS (by decide)

end CslibFrontierTests.Computability.CellProbe.StaticLocalPRG
