/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Basis
public import CslibFrontier.Computability.WordRAM.MapOp

/-!
# Exact additive sub-basis for register reduction

Defines `Cslib.WordRAM.RegisterReduce.exactAdditive`, the sub-basis of `Basis.exact` containing
addition and non-underflowing subtraction, together with `Basis.Simulates` witnesses into the four
standard word-RAM bases, arity bounds `B.Arity f ≤ 2` for each, and the shared branch-operand
projection `Cslib.WordRAM.RegisterReduce.condRegs`. These definitions are shared by flat and
address-space register reducers and stay independent of `FourRussians.Expand`.

## Main definitions

* `Cslib.WordRAM.RegisterReduce.exactAdditive`: sub-basis of `Basis.exact` restricted to `add` and
  `sub`.
* `Cslib.WordRAM.RegisterReduce.exactAdditiveSimExact`,
  `Cslib.WordRAM.RegisterReduce.exactAdditiveSimStandard`,
  `Cslib.WordRAM.RegisterReduce.exactAdditiveSimAdditive`,
  `Cslib.WordRAM.RegisterReduce.exactAdditiveSimArithmetic`: simulations of `exactAdditive` by the
  four standard bases.
* `Cslib.WordRAM.RegisterReduce.condRegs`: left and right source registers of a `Cond r`.

## Main results

* `Cslib.WordRAM.RegisterReduce.arity_le_two_additive`,
  `Cslib.WordRAM.RegisterReduce.arity_le_two_arithmetic`,
  `Cslib.WordRAM.RegisterReduce.arity_le_two_standard`,
  `Cslib.WordRAM.RegisterReduce.arity_le_two_exact`: every operation of the four standard bases has
  arity at most `2`.
* `Cslib.WordRAM.RegisterReduce.not_readsWidth_exactAdditive`: no operation mapped from
  `exactAdditive` along a `Basis.Simulates` witness reads the CPU register width `w`.
-/

public section

namespace Cslib.WordRAM.RegisterReduce

/-- Exact addition and non-underflowing subtraction sub-basis shared by `Basis.additive`,
`Basis.arithmetic`, `Basis.standard`, and `Basis.exact`. -/
abbrev exactAdditive : Basis :=
  Basis.exact.restrict (· ∈ [StandardOp.bin .add, .bin .sub])

/-- `exactAdditive` is simulated by `Basis.exact`. -/
def exactAdditiveSimExact : exactAdditive.Simulates .exact :=
  .ofHom (Basis.restrictHom _ _)

/-- `exactAdditive` is simulated by `Basis.standard`. -/
def exactAdditiveSimStandard : exactAdditive.Simulates .standard :=
  Basis.Simulates.exactStandard.comp exactAdditiveSimExact

/-- `exactAdditive` is simulated by `Basis.additive`. -/
def exactAdditiveSimAdditive : exactAdditive.Simulates .additive where
  toHom :=
    { toFun := fun f => ⟨f.val, f.property⟩
      arity_eq := fun _ => rfl }
  eval_some w f args {v} h := by
    rcases f with ⟨f, hf⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact h
    · dsimp only [exactAdditive, Basis.additive, Basis.restrict, Basis.exact, Basis.standard,
        StandardOp.evalExact, StandardOp.eval, BinOp.evalExact, BinOp.eval] at h ⊢
      split_ifs at h
      exact h
  readsWidth_of_map _ h := h

/-- `exactAdditive` is simulated by `Basis.arithmetic`. -/
def exactAdditiveSimArithmetic : exactAdditive.Simulates .arithmetic :=
  (Basis.Simulates.ofHom Basis.additiveHomArithmetic).comp exactAdditiveSimAdditive

/-- No operation mapped from `exactAdditive` along a basis simulation reads the CPU register width
`w`. -/
theorem not_readsWidth_exactAdditive {B : Basis} (φ : exactAdditive.Simulates B)
    (sym : exactAdditive.Op) : ¬B.ReadsWidth (φ.map sym) := fun h => by
  have hr := φ.readsWidth_of_map sym h
  rcases sym with ⟨f, hf⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> cases hr

/-- Every additive-basis operation has arity at most `2`. -/
theorem arity_le_two_additive (f : Basis.additive.Op) : Basis.additive.Arity f ≤ 2 := by
  rcases f with ⟨f, _⟩
  cases f <;> simp [Basis.additive, Basis.restrict, Basis.standard, StandardOp.arity]

/-- Every arithmetic-basis operation has arity at most `2`. -/
theorem arity_le_two_arithmetic (f : Basis.arithmetic.Op) : Basis.arithmetic.Arity f ≤ 2 := by
  rcases f with ⟨f, _⟩
  cases f <;> simp [Basis.arithmetic, Basis.restrict, Basis.standard, StandardOp.arity]

/-- Every standard-basis operation has arity at most `2`. -/
theorem arity_le_two_standard (f : Basis.standard.Op) : Basis.standard.Arity f ≤ 2 := by
  cases f <;> simp [StandardOp.arity]

/-- Every exact-basis operation has arity at most `2`. -/
theorem arity_le_two_exact (f : Basis.exact.Op) : Basis.exact.Arity f ≤ 2 := by
  cases f <;> simp [StandardOp.arity]

/-- Extract the two source registers compared by a condition. -/
@[expose] def condRegs {r : ℕ} : Cond r → Fin r × Fin r
  | .eq i j | .lt i j => (i, j)

end Cslib.WordRAM.RegisterReduce

end
