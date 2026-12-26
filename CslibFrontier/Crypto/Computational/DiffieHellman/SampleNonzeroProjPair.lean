/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Probability.Uniform.Translate
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Conditioned nonzero projected-pair exponent sampling

Sampling a canonical exponent pair `(s, t) ∈ {0, ..., F.order d - 1}²` conditioned on a base
exponent `a : ℕ` so that `(s + a * t) % F.order d ∈ {1, ..., F.order d - 1}`. In a prime-order
group of order `q ≥ 2` with generator `g` and secondary base `u = a • g`, this guarantees that
the projected group element `s • g + t • u = (s + a * t) • g` is strictly non-identity and that
`(s, t) ≠ (0, 0)`, while keeping the pair within statistical distance `q⁻¹ + 2 / 2 ^ n` of
exact uniform on `ZMod q × ZMod q`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.sampleNonzeroProjPair`: strict-PPT sampler drawing
  `δ ← sampleNonzeroExp`, `t ← sampleExp`, and returning `((δ + (q - a * t % q)) % q, t)`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_sampleNonzeroProjPair`: uniform strict-PPT
  certificate.
* `Cslib.Crypto.PrimeOrderGroupFamily.mem_support_sampleNonzeroProjPair`: canonical ranges
  `< F.order d`, nonvanishing projected sum `s + a * t ≠ 0` in `ZMod (F.order d)`, and
  non-degeneracy `s ≠ 0 ∨ t ≠ 0`.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_sampleNonzeroProjPair_le`: replacing
  `sampleNonzeroProjPair n d a` by two independent uniform draws on `ZMod (F.order d)` changes
  `Game.advantage` by at most `(F.order d)⁻¹ + 2 / 2 ^ n`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped NNReal

variable (F : PrimeOrderGroupFamily)

/-- Sample a canonical exponent pair `(s, t) ∈ {0, ..., F.order d - 1}²` with
`(s + a * t) % F.order d ∈ {1, ..., F.order d - 1}` so that the projected public-key element
`s • g + t • (a • g)` is strictly non-identity for every prime order `q ≥ 2`, while remaining
within statistical distance `q⁻¹ + 2 / 2 ^ n` of uniform on `ZMod q × ZMod q`. -/
@[expose] noncomputable def sampleNonzeroProjPair (n : ℕ) (d : F.Desc) (a : ℕ) :
    ProbComp (ℕ × ℕ) := do
  let δ ← F.sampleNonzeroExp n d
  let t ← F.sampleExp n d
  let q := F.order d
  return ((δ + (q - a * t % q)) % q, t)

/-- `sampleNonzeroProjPair` is uniformly strict PPT whenever `n`, `d`, and `a` are computable in
polynomial time. -/
@[program_certificate] theorem isPPTOn_sampleNonzeroProjPair {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc} {a : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (ha : ComputableInPolyTime a encIn encNat) :
    IsPPTOn encIn (encProd encNat encNat)
      (fun x => F.sampleNonzeroProjPair (n x) (d x) (a x)) := by
  realize_ppt [sampleNonzeroProjPair]

private theorem natCast_nonzeroProjFirst (d : F.Desc) (a δ t : ℕ) :
    (((δ + (F.order d - a * t % F.order d)) % F.order d : ℕ) : ZMod (F.order d)) =
      (δ : ZMod (F.order d)) - (a : ZMod (F.order d)) * (t : ZMod (F.order d)) := by
  have hle : a * t % F.order d ≤ F.order d := (Nat.mod_lt _ (F.prime_order d).pos).le
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self, zero_sub,
    ZMod.natCast_mod, Nat.cast_mul, sub_eq_add_neg]

/-- Every pair `(s, t)` in the support of `sampleNonzeroProjPair n d a` consists of canonical
residues `< F.order d`, satisfies `(s : ZMod q) + a * t ≠ 0`, and is not `(0, 0)`. -/
theorem mem_support_sampleNonzeroProjPair {n a : ℕ} {d : F.Desc} {p : ℕ × ℕ}
    (hp : p ∈ (ProbComp.eval (F.sampleNonzeroProjPair n d a)).support) :
    p.1 < F.order d ∧ p.2 < F.order d ∧
      (p.1 : ZMod (F.order d)) + (a : ZMod (F.order d)) * (p.2 : ZMod (F.order d)) ≠ 0 ∧
      (p.1 ≠ 0 ∨ p.2 ≠ 0) := by
  supp_cases hp [sampleNonzeroProjPair] with ⟨δ, hδ, t, ht, rfl⟩
  have hδ0 : (δ : ZMod (F.order d)) ≠ 0 := F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hδ
  have hproj : (((δ + (F.order d - a * t % F.order d)) % F.order d : ℕ) : ZMod (F.order d)) +
      (a : ZMod (F.order d)) * (t : ZMod (F.order d)) ≠ 0 := by
    rw [F.natCast_nonzeroProjFirst, sub_add_cancel]
    exact hδ0
  refine ⟨Nat.mod_lt _ (F.prime_order d).pos, F.lt_order_of_mem_support_sampleExp ht, hproj, ?_⟩
  by_cases hs : (δ + (F.order d - a * t % F.order d)) % F.order d = 0
  · refine .inr fun ht0 => hproj ?_
    have ht0' : t = 0 := ht0
    rw [hs, ht0']
    simp only [Nat.cast_zero, mul_zero, add_zero]
  · exact .inl hs

/-- Replacing `sampleNonzeroProjPair n d a` by two independent uniform draws on `ZMod (F.order d)`
changes `Game.advantage` by at most `(F.order d)⁻¹ + 2 / 2 ^ n`. -/
theorem advantage_bind_sampleNonzeroProjPair_le (n : ℕ) (d : F.Desc) (a : ℕ)
    (k : ZMod (F.order d) → ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleNonzeroProjPair n d a)).bind fun p =>
        k (p.1 : ZMod (F.order d)) (p.2 : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun σ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ => k σ τ) ≤
      (F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n := by
  rw [← PMF.uniformOfFintype_bind_bind_sub_right _ (fun τ => (a : ZMod (F.order d)) * τ)]
  simp only [sampleNonzeroProjPair, pmf_norm, F.natCast_nonzeroProjFirst]
  let midCont (δ : ZMod (F.order d)) : Game :=
    (ProbComp.eval (F.sampleExp n d)).bind fun t =>
      k (δ - (a : ZMod (F.order d)) * (t : ZMod (F.order d))) (t : ZMod (F.order d))
  game_trans using [F.advantage_bind_sampleNonzeroExp_le n d midCont, by
    dsimp only [midCont]
    peel_binds δ
    exact F.advantage_bind_sampleExp_le n d fun τ => k (δ - (a : ZMod (F.order d)) * τ) τ]

end Cslib.Crypto.PrimeOrderGroupFamily
