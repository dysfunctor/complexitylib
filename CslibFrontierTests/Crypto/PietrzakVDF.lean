/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

public import CslibFrontier.Crypto.Protocols.PietrzakVDF
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Units
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.PietrzakVDF.Concrete
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Pietrzak Recursive Halving VDF: Algebraic Completeness and Fork Extraction

Executable `decide` checks (zero `native_decide`) and per-round fork extraction tests for
`CslibFrontier.Crypto.Protocols.PietrzakVDF`:

1. **Concrete evaluation, iterative squaring, and completeness (`(ZMod 23)ˣ`, `(ZMod 15)ˣ`):**
   `iterSquare` matches `eval` and `verify` accepts `prove k x r` for `k = 0, 1, 2`
   (`T = 1, 2, 4` squarings).
2. **Concrete low-order forgery and extraction (`u = -1` of order `2` in `(ZMod 23)ˣ`):**
   for `y = (-1) * eval g23 4` (`≠ eval g23 4`), dishonest midpoint `μ = (-1) * eval g23 2` fools
   odd challenges (`r₀ = 1, 3` with `r₁ = 5`) across `k = 2` rounds, and `halving_lowOrder_of_fork`
   and `exists_lowOrder_of_fork` extract `u ≠ 1` with `u ^ 2 = 1`.
3. **Negative honest-midpoint boundary:**
   `verify 1 ⟨g23, h23⟩ ![r] ![eval g23 1]` fails at `r = 1, 2, 3` when `y ≠ eval g23 2`.
-/

namespace CslibFrontierTests.Crypto.PietrzakVDF

open Cslib.Crypto.Protocols.PietrzakVDF

public section

/-- Generator `2 : (ZMod 23)ˣ` (`2 * 12 ≡ 1 mod 23`, generating the order-`11` subgroup). -/
@[expose] def g23 : (ZMod 23)ˣ := ⟨2, 12, by decide, by decide⟩

/-- Element `3 : (ZMod 23)ˣ` (`3 * 8 ≡ 1 mod 23`) used as a wrong output witness. -/
@[expose] def h23 : (ZMod 23)ˣ := ⟨3, 8, by decide, by decide⟩

/-- Element `2 : (ZMod 15)ˣ` (`2 * 8 ≡ 1 mod 15`, order `4`). -/
@[expose] def g15 : (ZMod 15)ˣ := ⟨2, 8, by decide, by decide⟩

/-- Negative-identity element `-1 : (ZMod 23)ˣ` of order `2`. -/
@[expose] def negOne23 : (ZMod 23)ˣ := -1

/-- Concrete `iterSquare` matches `eval`, and computable `verify` accepts `prove` for
`k = 0, 1, 2` in both `(ZMod 23)ˣ` and `(ZMod 15)ˣ`. -/
example :
    iterSquare g23 1 = eval g23 1 ∧
      iterSquare g23 2 = eval g23 2 ∧
      iterSquare g23 4 = eval g23 4 ∧
      verify 0 ⟨g23, eval g23 (2 ^ 0)⟩ Fin.elim0 (prove 0 g23 Fin.elim0) ∧
      verify 1 ⟨g23, eval g23 (2 ^ 1)⟩ ![3] (prove 1 g23 ![3]) ∧
      verify 2 ⟨g23, eval g23 (2 ^ 2)⟩ ![3, 5] (prove 2 g23 ![3, 5]) ∧
      verify 0 ⟨g15, eval g15 (2 ^ 0)⟩ Fin.elim0 (prove 0 g15 Fin.elim0) ∧
      verify 1 ⟨g15, eval g15 (2 ^ 1)⟩ ![3] (prove 1 g15 ![3]) ∧
      verify 2 ⟨g15, eval g15 (2 ^ 2)⟩ ![3, 5] (prove 2 g15 ![3, 5]) := by
  decide

/-- False 2-round claim in `(ZMod 23)ˣ` with output flipped by `-1 : (ZMod 23)ˣ`. -/
@[expose] def forgedInst23 : VdfInstance (ZMod 23)ˣ :=
  ⟨g23, negOne23 * eval g23 (2 ^ 2)⟩

/-- Dishonest round-0 midpoint `-eval g23 2` paired with an honest continuation after folding at
challenge `r₀ = 1`. -/
@[expose] def forgedProof23 : Fin 2 → (ZMod 23)ˣ :=
  Fin.cases (negOne23 * eval g23 2)
    (prove 1 (g23 ^ 1 * (negOne23 * eval g23 2)) ![5])

/-- Concrete low-order forgery in `(ZMod 23)ˣ`: `forgedInst23.y ≠ eval g23 4`, yet `verify`
accepts `forgedProof23` at `![1, 5]`, and the dishonest midpoint `-eval g23 2` passes the folded
claim at both `r₀ = 1` and `r₀ = 3` because `u = -1` satisfies `u ≠ 1` and `u ^ 2 = 1`. -/
example :
    forgedInst23.y ≠ eval forgedInst23.x (2 ^ 2) ∧
      verify 2 forgedInst23 ![1, 5] forgedProof23 ∧
      (foldInstance forgedInst23 (forgedProof23 0) 1).y =
        eval (foldInstance forgedInst23 (forgedProof23 0) 1).x (2 ^ 1) ∧
      (foldInstance forgedInst23 (forgedProof23 0) 3).y =
        eval (foldInstance forgedInst23 (forgedProof23 0) 3).x (2 ^ 1) ∧
      negOne23 ≠ 1 ∧
      negOne23 ^ (3 - 1) = 1 := by
  decide

/-- Single-step fork extraction and multi-round `exists_lowOrder_of_fork` instantiation on
`(forgedInst23, forgedProof23)`: extracts `j = 0`, `u = -1 ≠ 1`, and `u ^ 2 = 1`. -/
theorem concrete23_forged_lowOrder_extraction :
    let u := forgedProof23 0 * (eval forgedInst23.x 2)⁻¹
    u = negOne23 ∧
      u ≠ 1 ∧
      u ^ (3 - 1) = 1 ∧
      ∃ j : Fin 2,
        let instJ := stepInstance 2 forgedInst23 ![1, 5] forgedProof23 j.castSucc
        let uj := forgedProof23 j * (eval instJ.x (2 ^ (2 - 1 - j.val)))⁻¹
        uj ≠ 1 ∧ uj ^ Int.natAbs ((3 : ℤ) - (![1, 5] : Fin 2 → ℕ) j) = 1 := by
  have hver : verify 2 forgedInst23 ![1, 5] forgedProof23 := by decide
  have hne : forgedInst23.y ≠ eval forgedInst23.x (2 ^ 2) := by decide
  have hsound := halving_lowOrder_of_fork forgedInst23 2 (by decide) (by decide : 1 < 3)
    (by decide : (foldInstance forgedInst23 (forgedProof23 0) 1).y =
      eval (foldInstance forgedInst23 (forgedProof23 0) 1).x 2)
    (by decide : (foldInstance forgedInst23 (forgedProof23 0) 3).y =
      eval (foldInstance forgedInst23 (forgedProof23 0) 3).x 2)
  have hu_eq : forgedProof23 0 * (eval forgedInst23.x 2)⁻¹ = negOne23 := by decide
  obtain ⟨j, huj_ne, huj_fork⟩ := exists_lowOrder_of_fork 2 forgedInst23 ![1, 5] forgedProof23
    hver hne
  refine ⟨hu_eq, hsound.right.left, hsound.right.right, j, huj_ne, ?_⟩
  by_cases hj0 : j = 0
  · subst hj0
    exact huj_fork 3 (by decide) (by decide)
  · have hj1 : j = 1 := by
      have hval : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
      exact Fin.ext (by have := j.isLt; omega)
    subst hj1
    exact False.elim (huj_ne (by decide))

/-- Negative boundary witness: when `y ≠ eval g23 2` and the midpoint is honest (`eval g23 1`),
challenges `1, 2, 3` all fail `verify`. -/
theorem honest_mid_blocks_forged_output :
    ¬ verify 1 ⟨g23, h23⟩ ![1] ![eval g23 1] ∧
      ¬ verify 1 ⟨g23, h23⟩ ![2] ![eval g23 1] ∧
      ¬ verify 1 ⟨g23, h23⟩ ![3] ![eval g23 1] := by
  decide

end

section ConcreteVdfTests

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.PietrzakVDF NNReal

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem noSmallOrder_multiplicative_zmod (p : ℕ) [Fact (Nat.Prime p)] :
    NoSmallOrder (Multiplicative (ZMod p)) p := by
  intro u e he0 hep hpow
  have hmul : (e : ZMod p) * Multiplicative.toAdd u = 0 := by
    have h := congrArg Multiplicative.toAdd hpow
    simpa [nsmul_eq_mul] using h
  have hne : (e : ZMod p) ≠ 0 := by
    intro hz
    have hdvd : p ∣ e := (ZMod.natCast_eq_zero_iff e p).mp hz
    exact absurd (Nat.le_of_dvd he0 hdvd) (not_le_of_gt hep)
  exact Multiplicative.toAdd.injective ((mul_eq_zero.mp hmul).resolve_left hne)

/-- Concrete prime-order Pietrzak VDF soundness on `Multiplicative (ZMod 11)` over `k = 2` rounds
and `M = 11`: every prover wins `vdfSoundnessGame` with probability at most `2 / 11`. -/
private theorem vdf_multiplicative_zmod11_concrete
    (prover : VdfProver (fun _ => Multiplicative (ZMod 11)) (fun _ => 2)) (n : ℕ) :
    Game.succProbability (vdfSoundnessGame (fun _ => Multiplicative (ZMod 11))
        (fun _ => 2) (fun _ => 11) prover n) ≤ (2 : ℝ≥0) / 11 := by
  simpa using succProbability_vdfSoundnessGame_le_of_noSmallOrder
    (fun _ => Multiplicative (ZMod 11)) (fun _ => 2) (fun _ => 11)
    prover n (noSmallOrder_multiplicative_zmod 11)

/-- Genuine order-`2` non-vacuity refutations in `(ZMod 7)ˣ` for exponentially growing even
challenge space `M n = 2 ^ (n + 1)`: `-1` has exact order `2`, giving probability `≥ 1 / 2` for
`vdfOrderTwoProver` and refuting `Indistinguishable` even though `1 / M n` is negligible. -/
private theorem vdf_orderTwo_zmod7_nonVacuity (n : ℕ) :
    (1 : ℝ≥0) / 2 ≤ Game.succProbability (vdfSoundnessGame (fun _ => (ZMod 7)ˣ)
        (fun _ => 1) (fun m => 2 ^ (m + 1))
        (vdfOrderTwoProver (fun _ => (ZMod 7)ˣ) (fun _ => -1)) n) ∧
      (¬ Game.Indistinguishable
          (vdfSoundnessGame (fun _ => (ZMod 7)ˣ) (fun _ => 1) (fun m => 2 ^ (m + 1)))
          (fun _ _ => PMF.pure false) (fun _ => True)) := by
  have hEven : ∀ m, Even (2 ^ (m + 1)) := fun m => ⟨2 ^ m, by rw [pow_succ, mul_two]⟩
  exact ⟨succProbability_vdfOrderTwoProver_ge (fun _ => (ZMod 7)ˣ) (fun m => 2 ^ (m + 1))
      (fun _ => -1) n (hEven n) (by decide) (by decide),
    not_vdfProtocol_indistinguishable_orderTwo (fun _ => (ZMod 7)ˣ) (fun m => 2 ^ (m + 1)) hEven
      (fun _ => -1) (fun _ => by decide) (fun _ => by decide)⟩

/-- Unconditional asymptotic `32`-round Pietrzak VDF soundness from `NoSmallOrder (G n) (2 ^ n)`. -/
private theorem vdf_asymptotic_recovery (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (hNo : ∀ n, NoSmallOrder (G n) (2 ^ n)) :
    Game.Indistinguishable (vdfSoundnessGame G (fun _ => 32) (fun n => 2 ^ n))
      (fun _ _ => PMF.pure false) (fun _ => True) := by
  refine vdfProtocol_indistinguishable_of_noLowOrder G (fun _ => 32) (fun n => 2 ^ n) hNo ?_
  have hgeom : Negligible (fun n => (1 / 2 : ℝ≥0) ^ n) := negligible_geometric (by norm_num)
  have h32 : Negligible (fun n => (32 : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ n)) := by
    simpa only [mul_comm, Nat.cast_ofNat] using
      hgeom.polynomiallyBounded_mul (p := fun _ => 32)
        ⟨1, Filter.eventually_atTop.mpr ⟨32, fun n hn => by simpa using hn⟩⟩
  refine negligible_of_le h32 fun n => ?_
  refine le_of_eq ?_
  rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, ← one_div, ← one_div_pow]
  norm_num

end ConcreteVdfTests

end CslibFrontierTests.Crypto.PietrzakVDF
