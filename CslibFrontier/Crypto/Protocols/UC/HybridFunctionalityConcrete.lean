/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.HybridFunctionality

/-!
# Concrete Security Bounds for `UC.HybridFunctionality`

This module is original library infrastructure (no cited result) equipping
`UC.HybridFunctionality.close` (`CslibFrontier/Crypto/Protocols/UC/HybridFunctionality.lean`) with
`Game.IndistinguishableWithin` transfers and `UC.EmulatesWithin` / `UC.Emulates` resource-swap
bridges.

## Model and scope

* **Statistical, call-bounded port model.** As in `UC.HybridFunctionality` and `UC.Emulation`, all
  participants have unbounded local computation; computational polynomial-time execution is open in
  #11047. Both `Machine.IsBounded` / `PolyBounded` and `OracleComp.IsQueryBounded` count
  **external queries and private random samples** on every execution path. In particular,
  `sspResourceGame` indexes distinguishers by total call count `OracleComp.IsQueryBounded` so that
  it composes directly with `Machine.isQueryBounded_link`.
* **Fixed-corruption resource-swap transfer:** `hybridClose_indistinguishableWithin_of_ssp` lifts
  `HybridFunctionality.advantage_close` and `Machine.isQueryBounded_link` at a fixed corruption set
  `C`, requiring `(F.toMachine κ C).IsBounded (pF.eval κ)` only at that `C`.
* **Empty-resource independence:** `hybridClose_empty_indistinguishableWithin` shows that closing
  any `F : HybridFunctionality n In Out BackQ BackR OracleSpec.empty` (including `F.toHybrid` for
  an `IdealFunctionality`) with two arbitrary closed `OracleSpec.empty` resources yields
  distinguishing advantage `0` against arbitrary `{Resource}` and `{Within}`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hybridCloseGame`: concrete distinguishing experiment for closing a
  hybrid functionality `F` with private resource `R`.
* `Cslib.Crypto.Protocols.UC.sspResourceGame`: concrete SSP distinguishing experiment running a
  call-bounded program `D κ` against a closed resource machine `R κ`.

## Main results

* `Cslib.Crypto.Protocols.UC.hybridClose_indistinguishableWithin_of_ssp`: concrete
  `Game.IndistinguishableWithin` transfer for `F.close` at fixed corruption set `C`.
* `Cslib.Crypto.Protocols.UC.hybridClose_emulatesWithin_of_ssp`: concrete `UC.EmulatesWithin` lift
  with self-simulation overhead `Polynomial.X`.
* `Cslib.Crypto.Protocols.UC.hybridClose_emulates_of_ssp`: asymptotic `UC.Emulates` bridge whenever
  the SSP error surface `εR` is negligible at every polynomial call schedule.
* `Cslib.Crypto.Protocols.UC.hybridClose_empty_indistinguishableWithin`: `0`-advantage invariance
  for closing any `OracleSpec.empty` hybrid functionality with arbitrary `OracleSpec.empty`
  resources.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

section HybridConcrete

variable {n : ℕ} {In Out BackQ BackR AdvQ AdvR : Type} {ιG : Type} {G : ιG → Type}

/-- Concrete distinguishing experiment for closing a hybrid functionality `F` with private
resource `R`, indexed by the environment `Z` and security parameter `κ`. -/
@[expose] noncomputable def hybridCloseGame (F : HybridFunctionality n In Out BackQ BackR G)
    (R : ℕ → Finset (Fin n) → Machine OracleSpec.empty G)
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  (exec (F.close R) A C Z κ z).eval

/-- Concrete SSP distinguishing experiment running a call-bounded program `D κ` against closed
resource machine `R κ`. -/
@[expose] noncomputable def sspResourceGame (R : ℕ → Machine OracleSpec.empty G)
    (D : ℕ → ProbOracleComp G Bool) (κ : ℕ) : Game :=
  ((R κ).run (D κ)).eval

/-- **Concrete `HybridFunctionality.close` transfer (`Game.IndistinguishableWithin`):**
original library infrastructure (no cited result) in the statistical, call-bounded port model
(where `Machine.IsBounded`, `PolyBounded`, and `OracleComp.IsQueryBounded` count both external
queries and private random samples; local computation is unbounded, #6043).

If `R₁ (·) C` and `R₂ (·) C` are `εR`-indistinguishable in `sspResourceGame` against
`OracleComp.IsQueryBounded` programs, `(F.toMachine κ C).IsBounded (pF.eval κ)` at the fixed `C`,
and `A.PolyBounded pA`, then `F.close R₁` and `F.close R₂` are concretely indistinguishable against
`Z.PolyBounded pZ` environments with call-budget translation
`pF.eval κ + (absorbPoly pZ pA).eval κ * (pF.eval κ + 1)`. -/
theorem hybridClose_indistinguishableWithin_of_ssp
    (F : HybridFunctionality n In Out BackQ BackR G)
    (R₁ R₂ : ℕ → Finset (Fin n) → Machine OracleSpec.empty G)
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    {pF pA : Polynomial ℕ} {εR : ℕ → ℕ → ℝ≥0}
    (hF : ∀ κ, (F.toMachine κ C).IsBounded (pF.eval κ))
    (hA : A.PolyBounded pA)
    (hR : Game.IndistinguishableWithin
      (sspResourceGame fun κ => R₁ κ C) (sspResourceGame fun κ => R₂ κ C)
      (fun κ q (D : ℕ → ProbOracleComp G Bool) => OracleComp.IsQueryBounded (D κ) q) εR) :
    Game.IndistinguishableWithin (hybridCloseGame F R₁ A C z) (hybridCloseGame F R₂ A C z)
      (fun _ (pZ : Polynomial ℕ) (Z : Environment n In Out AdvQ AdvR) => Z.PolyBounded pZ)
      (fun κ pZ => εR κ (pF.eval κ + (absorbPoly pZ pA).eval κ * (pF.eval κ + 1))) := by
  intro κ pZ Z hZ
  have hqb : OracleComp.IsQueryBounded
      ((routeCorrupt C (F.toMachine κ C)).link (absorbAdversary C A Z κ z))
      (pF.eval κ + (absorbPoly pZ pA).eval κ * (pF.eval κ + 1)) :=
    Machine.isQueryBounded_link (isBounded_routeCorrupt C (hF κ))
      (absorbAdversary_polyBounded C hA hZ κ z)
  rw [hybridCloseGame, hybridCloseGame, ← UC.advantage]
  rw [HybridFunctionality.advantage_close F R₁ R₂ A C Z κ z, SSP.advantage]
  exact hR κ (pF.eval κ + (absorbPoly pZ pA).eval κ * (pF.eval κ + 1))
    (fun κ' => (routeCorrupt C (F.toMachine κ' C)).link (absorbAdversary C A Z κ' z)) hqb

/-- **Concrete `UC.EmulatesWithin` lift for `HybridFunctionality.close`:** original library
infrastructure (no cited result) in the statistical, call-bounded port model (`#6043`). If
`R₁ κ C` and `R₂ κ C` are uniformly `εR`-indistinguishable in `sspResourceGame` across all `C` and
`(F.toMachine κ C).IsBounded (pF.eval κ)`, then `F.close R₁` emulates `F.close R₂` with
self-simulation overhead `Polynomial.X`. -/
theorem hybridClose_emulatesWithin_of_ssp
    (F : HybridFunctionality n In Out BackQ BackR G)
    (R₁ R₂ : ℕ → Finset (Fin n) → Machine OracleSpec.empty G)
    {pF : Polynomial ℕ} {εR : ℕ → ℕ → ℝ≥0}
    (hF : ∀ κ C, (F.toMachine κ C).IsBounded (pF.eval κ))
    (hR : ∀ C, Game.IndistinguishableWithin
      (sspResourceGame fun κ => R₁ κ C) (sspResourceGame fun κ => R₂ κ C)
      (fun κ q (D : ℕ → ProbOracleComp G Bool) => OracleComp.IsQueryBounded (D κ) q) εR) :
    EmulatesWithin (F.close R₁) (F.close R₂) Polynomial.X
      (fun pA pZ κ => εR κ (pF.eval κ + (absorbPoly pZ pA).eval κ * (pF.eval κ + 1))) := by
  intro AdvQ AdvR A pA hA
  refine ⟨A, pA, hA, SimPolyBound.refl pA, fun C Z pZ hZ κ z => ?_⟩
  exact hybridClose_indistinguishableWithin_of_ssp F R₁ R₂ A C z (fun κ => hF κ C) hA (hR C)
    κ pZ Z hZ

/-- **Asymptotic UC emulation bridge for `HybridFunctionality.close`:** original library
infrastructure (no cited result) in the statistical, call-bounded port model (`#6043`). If `εR` is
negligible along every polynomial call schedule `p : Polynomial ℕ`, then `F.close R₁`
asymptotically UC-emulates `F.close R₂`. -/
theorem hybridClose_emulates_of_ssp
    (F : HybridFunctionality n In Out BackQ BackR G)
    (R₁ R₂ : ℕ → Finset (Fin n) → Machine OracleSpec.empty G)
    {pF : Polynomial ℕ} {εR : ℕ → ℕ → ℝ≥0}
    (hF : ∀ κ C, (F.toMachine κ C).IsBounded (pF.eval κ))
    (hR : ∀ C, Game.IndistinguishableWithin
      (sspResourceGame fun κ => R₁ κ C) (sspResourceGame fun κ => R₂ κ C)
      (fun κ q (D : ℕ → ProbOracleComp G Bool) => OracleComp.IsQueryBounded (D κ) q) εR)
    (hneg : ∀ p : Polynomial ℕ, Negligible (fun κ => εR κ (p.eval κ))) :
    Emulates (F.close R₁) (F.close R₂) :=
  (hybridClose_emulatesWithin_of_ssp F R₁ R₂ hF hR).emulates fun pA pZ => by
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] using
      hneg (pF + absorbPoly pZ pA * (pF + 1))

/-! ### Empty-resource independence -/

/-- **Concrete empty-resource independence (`Game.IndistinguishableWithin`):** any
`HybridFunctionality n In Out BackQ BackR OracleSpec.empty` (for instance `F.toHybrid` of an
`IdealFunctionality`) makes no queries to `OracleSpec.empty`, so closing it with any two
`OracleSpec.empty` resources gives distinguishing advantage `0` against environments satisfying an
arbitrary resource predicate `Within`. -/
theorem hybridClose_empty_indistinguishableWithin
    (F : HybridFunctionality n In Out BackQ BackR OracleSpec.empty)
    (R₁ R₂ : ℕ → Finset (Fin n) → Machine OracleSpec.empty OracleSpec.empty)
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool) {Resource : Type*}
    (Within : ℕ → Resource → Environment n In Out AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (hybridCloseGame F R₁ A C z) (hybridCloseGame F R₂ A C z)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  have heval (R : Machine OracleSpec.empty OracleSpec.empty) :
      (R.run ((routeCorrupt C (F.toMachine κ C)).link (absorbAdversary C A Z κ z))).eval =
        (Machine.closeProgram
          ((routeCorrupt C (F.toMachine κ C)).link (absorbAdversary C A Z κ z))).eval := by
    refine (SSP.eval_run_eq_of_represent R (Machine.id OracleSpec.empty) (fun _ => .unit)
      (by simp only [Machine.id, ProbComp.eval_pure]; exact PMF.map_const _ _)
      (fun q => q.elim) _).trans ?_
    simp [Machine.run, Machine.link_id]
  rw [hybridCloseGame, hybridCloseGame, ← UC.advantage,
    HybridFunctionality.advantage_close F R₁ R₂ A C Z κ z, SSP.advantage, Experiment.advantage,
    heval, heval]
  simp

end HybridConcrete

end Cslib.Crypto.Protocols.UC
