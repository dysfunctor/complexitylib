/-
Copyright (c) 2026 Nissan Hajaj, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.ParityComposition
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalAndreev
public import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
import CslibFrontier.Computability.Circuit.Boolean.Formula.KRW
import CslibFrontier.Computability.Circuit.Boolean.KhrapchenkoDepth
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heterogeneous Parity-Tower Flattening and Explicit Andreev Depth / KW Lower Bounds

This module generalizes `BooleanFunction.iterBlockCompose_parity_eq` in
`CslibFrontier.Computability.Circuit.Boolean.Formula.KRW` (iterated homogeneous `parity m` equals
`parity (m ^ k)`) to arbitrary outer functions `f : BooleanFunction m` composed with heterogeneous
parity towers `parityTower f [k₁, …, k_t] := (((f ⋄ parity k₁) ⋄ parity k₂) ⋄ … ⋄ parity k_t)`,
bridges parity towers to Karchmer–Wigderson communication complexity, and derives sharp explicit
`3 * log₂ N - 4 * log₂ (log N) - O(1)` De Morgan formula-depth and Karchmer–Wigderson
communication lower bounds for Andreev's function `andreev b (2 ^ b / b)`.

Because `parityTower f ks = f ⋄ parity ks.prod` pointwise (`parityTower_eq_blockCompose_parity`),
every multi-round bound for a parity tower is directly the single-round bound at `parity ks.prod`
from `CslibFrontier.Computability.Circuit.Boolean.Formula.ParityComposition`; no multi-round KRW
hardness beyond associativity of `parity` is claimed.

1. **Heterogeneous parity towers and associative flattening (`parityTower`,
   `parityTower_eq_blockCompose_parity`, `parityTower_append`, `surjective_parity_of_pos`,
   `surjective_parityTower`, `formulaDepth_parityTower_le`):**
   Index associativity of `finProdFinEquiv` (`t + p * (j + k * i) = (t + p * j) + (k * p) * i`)
   yields `parityTower f ks = f ⋄ parity ks.prod`, giving `@[simp]` size/depth invariance
   (`formulaSize_parityTower_eq`, `formulaDepth_parityTower_eq`) and the exact Karchmer–Wigderson
   identity (`ecomplexity_parityTower_eq`).
2. **Shannon-hard Håstad depth and KW communication corollary on parity towers
   (`exists_hard_function_hastad_depth_parityTower`):**
   Transfers `exists_hard_function_hastad_depth_blockCompose_parity` to arbitrary two-power parity
   towers together with the Karchmer–Wigderson `Protocol.ecomplexity DiffersAt` lower bound while
   retaining both Shannon-hardness conjuncts on `f`.
3. **Explicit Andreev `3 * log₂ N - 4 * log₂ (log N) - O(1)` formula-depth and KW communication
   lower bound (`andreev_div_formulaDepth_and_ecomplexity_lower`):**
   Combines Tal's `Ω(N ^ 3 / log ^ 4 N)` leaf-size bound
   (`formulaSize_andreev_div_ge_pow_three_div_log_pow_four`) with
   `formulaSize_le_two_pow_formulaDepth` and `formulaDepth_eq_ecomplexity` to give an
   unconditional explicit `3 * log₂ N - 4 * log₂ (log N) - C` lower bound on both `formulaDepth`
   and `Protocol.ecomplexity DiffersAt` for `andreev b (2 ^ b / b)`.

**Scope note.** The parity-tower flattening relies on the associativity of linear parity under
block composition. The full Karchmer–Raz–Wigderson conjecture (`KRWConjecture`,
`WeakKRWConjecture`) for arbitrary non-linear inner functions remains open and tracked under
issue #40.

## Main definitions

* `Cslib.Circuits.Boolean.parityTower`: folded `t`-round heterogeneous parity tower
  `f ⋄ parity k₁ ⋄ … ⋄ parity k_t` on `m * ks.prod` input bits.

## Main results

* `Cslib.Circuits.Boolean.parityTower_eq_blockCompose_parity`,
  `Cslib.Circuits.Boolean.parityTower_append`,
  `Cslib.Circuits.Boolean.surjective_parity_of_pos`,
  `Cslib.Circuits.Boolean.surjective_parityTower`,
  `Cslib.Circuits.Boolean.formulaDepth_parityTower_le`:
  exact associative flattening (generalizing `BooleanFunction.iterBlockCompose_parity_eq`), append
  law, surjectivity preservation, and unconditional depth upper bound.
* `Cslib.Circuits.Boolean.exists_hard_function_hastad_depth_parityTower`:
  Shannon-hard slope-`1` Håstad formula-depth and Karchmer–Wigderson communication complexity
  corollary on parity towers.
* `Cslib.Circuits.Boolean.andreev_div_formulaDepth_and_ecomplexity_lower`:
  unconditional explicit `3 * log₂ N - 4 * log₂ (log N) - O(1)` De Morgan formula-depth and
  Karchmer–Wigderson communication complexity lower bound for Andreev's function
  `andreev b (2 ^ b / b)`.

## References

* [A. E. Andreev, *On a Method for Obtaining More Than Quadratic Effective Lower Bounds for the
  Complexity of π-Schemes*][Andreev1987]
* [J. Håstad, *The Shrinkage Exponent of de Morgan Formulas is 2*, SIAM J. Comput. 27(1):48–64,
  1998]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapters 3 & 6][Jukna2012]
* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*][KarchmerWigderson1990]
* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [A. Tal, *Shrinkage of de Morgan Formulae by Spectral Techniques*][Tal2017]
-/

public section

namespace Cslib.Circuits.Boolean

open BitString Finset Function Cslib.Communication
open scoped Cslib.Circuits

/-! ### Section 1: Folded Parity Towers and Exact Associative Flattening -/

/-- Folded `t`-round heterogeneous parity tower `f ⋄ parity k₁ ⋄ … ⋄ parity k_t` on `m * ks.prod`
input bits. At `ks = []` this is `f` transported across `m = m * 1`; at `k :: ks` it composes
`f ⋄ parity k` with the remaining stages `ks` and transports across `(m * k) * ks.prod =
m * (k * ks.prod)`. -/
@[expose] def parityTower {m : ℕ} (f : BooleanFunction m) :
    (ks : List ℕ) → BooleanFunction (m * ks.prod)
  | [] => cast (congrArg BooleanFunction (Nat.mul_one m).symm) f
  | k :: ks =>
    cast (congrArg BooleanFunction (Nat.mul_assoc m k ks.prod))
      (parityTower (f ⋄ parity k) ks)

private theorem cast_booleanFunction_apply {a b : ℕ} (h : a = b) (g : BooleanFunction a)
    (x : BitString b) :
    cast (congrArg BooleanFunction h) g x = g (x ∘ finCongr h) := by
  subst h
  rfl

/-- Exact associativity of block composition with `parity`: composing `(f ⋄ parity k)` with
`parity p` and casting `(m * k) * p = m * (k * p)` equals `f ⋄ parity (k * p)` pointwise. -/
private theorem blockCompose_parity_assoc {m k p : ℕ} (f : BooleanFunction m) :
    cast (congrArg BooleanFunction (Nat.mul_assoc m k p)) ((f ⋄ parity k) ⋄ parity p) =
      f ⋄ parity (k * p) := by
  funext x
  rw [cast_booleanFunction_apply (Nat.mul_assoc m k p), BooleanFunction.blockCompose_apply,
    BooleanFunction.blockCompose_apply, BooleanFunction.blockCompose_apply]
  congr 1 with i : 1
  simp only [parity, parityOn_eq_sum, BitString.block_apply, Function.comp_apply]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv
    (fun q : Fin k × Fin p =>
      x (finCongr (Nat.mul_assoc m k p)
        (finProdFinEquiv (finProdFinEquiv (i, q.1), q.2))))
    (fun r : Fin (k * p) => x (finProdFinEquiv (i, r))) fun q => ?_
  congr 1
  apply Fin.ext
  simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
  ring

/-- **Exact flattening of heterogeneous parity towers:** for every outer `f : BooleanFunction m`
and arbitrary stage widths `ks : List ℕ`, `parityTower f ks` is pointwise identical to the
single-stage composition `f ⋄ parity ks.prod` (generalizing
`BooleanFunction.iterBlockCompose_parity_eq`). -/
theorem parityTower_eq_blockCompose_parity {m : ℕ} (f : BooleanFunction m) (ks : List ℕ) :
    parityTower f ks = f ⋄ parity ks.prod := by
  induction ks generalizing m with
  | nil =>
    funext x
    let x' : BitString (m * 1) := x
    change cast (congrArg BooleanFunction (Nat.mul_one m).symm) f x' = (f ⋄ parity 1) x'
    rw [cast_booleanFunction_apply (Nat.mul_one m).symm, BooleanFunction.blockCompose_apply]
    congr 1 with i : 1
    simp only [parity, parityOn_eq_sum, Fin.sum_univ_one, BitString.block_apply,
      Function.comp_apply]
    congr 1
    apply Fin.ext
    simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, Fin.val_zero,
      Nat.one_mul, Nat.zero_add]
  | cons k ks ih =>
    rw [parityTower, ih (f ⋄ parity k)]
    exact blockCompose_parity_assoc f

/-- **Append law for `parityTower`:** concatenating stage lists `ks₁ ++ ks₂` agrees with feeding
`parityTower f ks₁` into `parityTower · ks₂` up to the arithmetic cast
`(m * ks₁.prod) * ks₂.prod = m * (ks₁ ++ ks₂).prod`. -/
theorem parityTower_append {m : ℕ} (f : BooleanFunction m) (ks₁ ks₂ : List ℕ) :
    parityTower f (ks₁ ++ ks₂) =
      cast (congrArg BooleanFunction (by rw [List.prod_append, Nat.mul_assoc]))
        (parityTower (parityTower f ks₁) ks₂) := by
  rw [parityTower_eq_blockCompose_parity, parityTower_eq_blockCompose_parity,
    parityTower_eq_blockCompose_parity]
  have hassoc := blockCompose_parity_assoc (k := ks₁.prod) (p := ks₂.prod) f
  generalize_proofs hp
  revert hp
  rw [List.prod_append]
  intro hp
  exact hassoc.symm

/-- `parity k` is surjective (non-constant) whenever `1 ≤ k`. -/
theorem surjective_parity_of_pos {k : ℕ} (hk : 1 ≤ k) : Surjective (parity k) := by
  intro b
  cases b
  · refine ⟨fun _ => false, ?_⟩
    rw [parity, parityOn_eq_sum]
    exact sum_const_zero
  · refine ⟨fun i => decide (i = ⟨0, hk⟩), ?_⟩
    rw [parity, parityOn_eq_sum, Finset.sum_eq_single ⟨0, hk⟩]
    · simp only [decide_true]
    · intro j _ hj
      simp only [hj, decide_false]
      rfl
    · intro h
      exact absurd (mem_univ _) h

/-- `parityTower` preserves surjectivity (non-constancy) whenever every stage has width `≥ 1`. -/
theorem surjective_parityTower {m : ℕ} {f : BooleanFunction m} (hf : Surjective f)
    (ks : List ℕ) (hks : ∀ k ∈ ks, 1 ≤ k) :
    Surjective (parityTower f ks) := by
  rw [parityTower_eq_blockCompose_parity]
  exact BooleanFunction.surjective_blockCompose hf (surjective_parity_of_pos (List.prod_pos hks))

/-- Exact leaf-size invariance of `parityTower` under flattening. -/
@[simp] theorem formulaSize_parityTower_eq {m : ℕ} (f : BooleanFunction m) (ks : List ℕ) :
    formulaSize (parityTower f ks) = formulaSize (f ⋄ parity ks.prod) :=
  congrArg formulaSize (parityTower_eq_blockCompose_parity f ks)

/-- Exact formula-depth invariance of `parityTower` under flattening. -/
@[simp] theorem formulaDepth_parityTower_eq {m : ℕ} (f : BooleanFunction m) (ks : List ℕ) :
    formulaDepth (parityTower f ks) = formulaDepth (f ⋄ parity ks.prod) :=
  congrArg formulaDepth (parityTower_eq_blockCompose_parity f ks)

/-- Unconditional De Morgan formula depth upper bound for a parity tower:
`formulaDepth (parityTower f ks) ≤ formulaDepth f + ∑ k ∈ ks, formulaDepth (parity k)`. -/
theorem formulaDepth_parityTower_le {m : ℕ} (f : BooleanFunction m) (ks : List ℕ) :
    formulaDepth (parityTower f ks) ≤
      formulaDepth f + (ks.map fun k => formulaDepth (parity k)).sum := by
  have hcast : ∀ {a b : ℕ} (h : a = b) (g : BooleanFunction a),
      formulaDepth (cast (congrArg BooleanFunction h) g) = formulaDepth g := by
    intro a b h g; subst h; rfl
  induction ks generalizing m with
  | nil =>
    rw [parityTower, List.map_nil, List.sum_nil, add_zero]
    exact (hcast (Nat.mul_one m).symm f).le
  | cons k ks ih =>
    rw [List.map_cons, List.sum_cons]
    change formulaDepth
      (cast (congrArg BooleanFunction (Nat.mul_assoc m k ks.prod))
        (parityTower (f ⋄ parity k) ks)) ≤ _
    rw [hcast (Nat.mul_assoc m k ks.prod) (parityTower (f ⋄ parity k) ks)]
    have h1 := ih (f ⋄ parity k)
    have h2 := formulaDepth_blockCompose_le f (parity k)
    omega

/-- **Exact Karchmer–Wigderson identity for `parityTower`:** whenever `1 ≤ m` and every stage width
in `ks` is at least `1`, the formula depth of `parityTower f ks` equals the deterministic
communication complexity `Protocol.ecomplexity` of its Karchmer–Wigderson game `DiffersAt`. -/
theorem ecomplexity_parityTower_eq {m : ℕ} (hm : 1 ≤ m) (f : BooleanFunction m)
    (ks : List ℕ) (hks : ∀ k ∈ ks, 1 ≤ k) :
    (formulaDepth (parityTower f ks) : ℕ∞) =
      Protocol.ecomplexity DiffersAt
        {x | parityTower f ks x = true}
        {y | parityTower f ks y = false} := by
  have : NeZero (m * ks.prod) := ⟨Nat.ne_of_gt (Nat.mul_pos hm (List.prod_pos hks))⟩
  exact formulaDepth_eq_ecomplexity (parityTower f ks)

private theorem prod_map_two_pow (ss : List ℕ) : (ss.map (2 ^ ·)).prod = 2 ^ ss.sum := by
  induction ss with
  | nil => simp only [List.map_nil, List.prod_nil, List.sum_nil, pow_zero]
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]

private theorem sum_formulaDepth_parity_two_pow_real (ss : List ℕ) :
    (ss.map fun s => (formulaDepth (parity (2 ^ s)) : ℝ)).sum =
      (formulaDepth (parity (2 ^ ss.sum)) : ℝ) := by
  induction ss with
  | nil =>
    simp only [List.map_nil, List.sum_nil, formulaDepth_parity_two_pow, mul_zero, Nat.cast_zero]
  | cons s ss ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.sum_cons, formulaDepth_parity_two_pow, Nat.mul_add, Nat.cast_add]

/-! ### Section 2: Shannon-Hard Parity-Tower Depth & KW Communication Corollary -/

/-- **Shannon-hard slope-`1` Håstad formula-depth and Karchmer–Wigderson communication corollary
on parity towers:** for every `δ > 0`, there exist `C > 0` and `M₀ : ℕ` such that for every
`m ≥ M₀`, there exists a Shannon-hard outer function `f : BooleanFunction m`
(`2 ^ m < 3 * m * L(f)` and `m ≤ D(f) + ⌈log₂ (3 * m)⌉`) obeying slope-`1` additivity for both
`formulaDepth` and `Protocol.ecomplexity DiffersAt` across arbitrary two-power schedules
`ss : List ℕ` with `2 * Real.log (2 * m) ≤ 2 ^ ss.sum` (via `parityTower_eq_blockCompose_parity`
and `exists_hard_function_hastad_depth_blockCompose_parity`). -/
theorem exists_hard_function_hastad_depth_parityTower {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ (C : ℝ) (M₀ : ℕ), 0 < C ∧ ∀ m ≥ M₀, ∃ f : BooleanFunction m,
      2 ^ m < 3 * m * formulaSize f ∧
      m ≤ formulaDepth f + Nat.clog 2 (3 * m) ∧
      ∀ ss : List ℕ,
        2 * Real.log (2 * (m : ℝ)) ≤ (2 : ℝ) ^ ss.sum →
        (formulaDepth f : ℝ) +
          (1 - δ / 2) * (ss.map fun s => (formulaDepth (parity (2 ^ s)) : ℝ)).sum ≤
          (formulaDepth (parityTower f (ss.map (2 ^ ·))) : ℝ) +
            2 * Real.logb 2 (m : ℝ) +
            ((2 : ℝ) - δ) * Real.logb 2 (Real.log (2 * (m : ℝ))) + C ∧
        (formulaDepth f : ℝ) +
          (1 - δ / 2) * (ss.map fun s => (formulaDepth (parity (2 ^ s)) : ℝ)).sum ≤
          ((Protocol.ecomplexity DiffersAt
              {x | parityTower f (ss.map (2 ^ ·)) x = true}
              {y | parityTower f (ss.map (2 ^ ·)) y = false}).toNat : ℝ) +
            2 * Real.logb 2 (m : ℝ) +
            ((2 : ℝ) - δ) * Real.logb 2 (Real.log (2 * (m : ℝ))) + C := by
  obtain ⟨C, M₀, hC, hhard⟩ := exists_hard_function_hastad_depth_blockCompose_parity hδ0
  refine ⟨C, max M₀ 1, hC, fun m hm => ?_⟩
  obtain ⟨f, hf_sz, hf_dp, hf_comp⟩ := hhard m ((le_max_left M₀ 1).trans hm)
  refine ⟨f, hf_sz, hf_dp, fun ss hss => ?_⟩
  have hdepth :
      (formulaDepth f : ℝ) +
        (1 - δ / 2) * (ss.map fun s => (formulaDepth (parity (2 ^ s)) : ℝ)).sum ≤
        (formulaDepth (parityTower f (ss.map (2 ^ ·))) : ℝ) +
          2 * Real.logb 2 (m : ℝ) +
          ((2 : ℝ) - δ) * Real.logb 2 (Real.log (2 * (m : ℝ))) + C := by
    rw [formulaDepth_parityTower_eq, prod_map_two_pow, sum_formulaDepth_parity_two_pow_real]
    exact hf_comp ss.sum hss
  have hks : ∀ k ∈ ss.map (2 ^ ·), 1 ≤ k := by
    intro k hk
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hk
    exact Nat.one_le_two_pow
  have htoNat :
      (Protocol.ecomplexity DiffersAt
          {x | parityTower f (ss.map (2 ^ ·)) x = true}
          {y | parityTower f (ss.map (2 ^ ·)) y = false}).toNat =
        formulaDepth (parityTower f (ss.map (2 ^ ·))) := by
    rw [← ecomplexity_parityTower_eq ((le_max_right M₀ 1).trans hm) f (ss.map (2 ^ ·)) hks,
      ENat.toNat_natCast]
  exact ⟨hdepth, htoNat.symm ▸ hdepth⟩

/-! ### Section 3: Explicit Andreev `3 * log₂ N - 4 * log₂ (log N) - O(1)` Depth & KW Lower Bound -/

/-- **Unconditional explicit `3 * log₂ N - 4 * log₂ (log N) - O(1)` De Morgan formula-depth and
Karchmer–Wigderson communication lower bound for Andreev's function** [Andreev][Andreev1987]
[Tal][Tal2017] [Karchmer and Wigderson][KarchmerWigderson1990]: there exist `C > 0` and `B : ℕ`
such that for every `b ≥ B`, at total input length `N = 2 ^ b + b * (2 ^ b / b)`, the explicit
function `andreev b (2 ^ b / b)` satisfies both
`3 * log₂ N - 4 * log₂ (log N) - C ≤ formulaDepth (andreev b (2 ^ b / b))` and
`3 * log₂ N - 4 * log₂ (log N) - C ≤ (Protocol.ecomplexity DiffersAt ...).toNat`. -/
theorem andreev_div_formulaDepth_and_ecomplexity_lower :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ b ≥ B,
      let N : ℕ := 2 ^ b + b * (2 ^ b / b)
      3 * Real.logb 2 (N : ℝ) - 4 * Real.logb 2 (Real.log (N : ℝ)) - C ≤
        (formulaDepth (andreev b (2 ^ b / b)) : ℝ) ∧
      3 * Real.logb 2 (N : ℝ) - 4 * Real.logb 2 (Real.log (N : ℝ)) - C ≤
        ((Protocol.ecomplexity DiffersAt
            {x | andreev b (2 ^ b / b) x = true}
            {y | andreev b (2 ^ b / b) y = false}).toNat : ℝ) := by
  obtain ⟨c, hc_pos, B₀, hB₀⟩ := formulaSize_andreev_div_ge_pow_three_div_log_pow_four
  refine ⟨max (-Real.logb 2 c) 1, max B₀ 2, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun b hb => ?_⟩
  intro N
  have hbB₀ : B₀ ≤ b := (le_max_left B₀ 2).trans hb
  have hb2 : 2 ≤ b := (le_max_right B₀ 2).trans hb
  have hN_ge4 : 4 ≤ N := by
    have h4 : 4 ≤ 2 ^ b := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb2
    dsimp only [N]
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hsz_lb : c * (N : ℝ) ^ 3 / Real.log (N : ℝ) ^ 4 ≤
      (formulaSize (andreev b (2 ^ b / b)) : ℝ) := hB₀ b hbB₀
  have hD_pow : (formulaSize (andreev b (2 ^ b / b)) : ℝ) ≤
      (2 : ℝ) ^ (formulaDepth (andreev b (2 ^ b / b)) : ℕ) := by
    exact_mod_cast formulaSize_le_two_pow_formulaDepth (andreev b (2 ^ b / b))
  have hlhs_pos : 0 < c * (N : ℝ) ^ 3 / Real.log (N : ℝ) ^ 4 := by positivity
  have hlog_le := Real.logb_le_logb_of_le one_lt_two hlhs_pos (hsz_lb.trans hD_pow)
  have hlog_lhs :
      Real.logb 2 (c * (N : ℝ) ^ 3 / Real.log (N : ℝ) ^ 4) =
        Real.logb 2 c + 3 * Real.logb 2 (N : ℝ) - 4 * Real.logb 2 (Real.log (N : ℝ)) := by
    rw [Real.logb_div (by positivity) (by positivity),
      Real.logb_mul hc_pos.ne' (by positivity),
      Real.logb_pow, Real.logb_pow]
    push_cast
    ring
  have hlog_rhs :
      Real.logb 2 ((2 : ℝ) ^ (formulaDepth (andreev b (2 ^ b / b)) : ℕ)) =
        (formulaDepth (andreev b (2 ^ b / b)) : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  rw [hlog_lhs, hlog_rhs] at hlog_le
  have hC_ge : -Real.logb 2 c ≤ max (-Real.logb 2 c) 1 := le_max_left _ _
  have hdepth :
      3 * Real.logb 2 (N : ℝ) - 4 * Real.logb 2 (Real.log (N : ℝ)) - max (-Real.logb 2 c) 1 ≤
        (formulaDepth (andreev b (2 ^ b / b)) : ℝ) := by
    linarith
  have : NeZero (2 ^ b + b * (2 ^ b / b)) := ⟨by omega⟩
  have htoNat :
      (Protocol.ecomplexity DiffersAt
          {x | andreev b (2 ^ b / b) x = true}
          {y | andreev b (2 ^ b / b) y = false}).toNat =
        formulaDepth (andreev b (2 ^ b / b)) := by
    rw [← formulaDepth_eq_ecomplexity (andreev b (2 ^ b / b)), ENat.toNat_natCast]
  exact ⟨hdepth, htoNat.symm ▸ hdepth⟩

end Cslib.Circuits.Boolean
