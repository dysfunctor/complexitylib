/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiscreteLog.Encodings
public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PolyTime.Init

/-!
# Approximately uniform nonzero exponent sampling

Sampling an exponent uniformly from the nonzero residues `{1, ..., F.order d - 1}` via
`ProbComp.sampleModNat` (as an offset `sampleExp` modulo `q - 1`), within statistical distance
`1 / 2 ^ n` of uniform units `(ZMod (F.order d))ˣ`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.sampleNonzeroExp`: strict-PPT sampler for an almost uniform
  nonzero exponent in `{1, ..., F.order d - 1}`.
* `Cslib.Crypto.PrimeOrderGroupFamily.sampleNonzeroExpUnit`: `sampleNonzeroExp` lifted into the
  unit group `(ZMod (F.order d))ˣ`.
* `Cslib.Crypto.PrimeOrderGroupFamily.familySampleNonzeroExp`: fair-coin approximate nonzero
  exponent sampler in `ZMod (F.order d)` obtained by casting `sampleNonzeroExp n d`.
* `Cslib.Crypto.PrimeOrderGroupFamily.nonzeroSigKeyGen`: strict-PPT nonzero-exponent encoded key
  generator `(sk • g, (sk % q).bits)` excluding identity public keys.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_sampleNonzeroExp`: uniform strict-PPT certificate.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_familySampleNonzeroExp` and
  `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_familySampleNonzeroExp`: uniform strict-PPT
  realization and `1 / 2 ^ n` statistical closeness to uniform units for `familySampleNonzeroExp`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_nonzeroSigKeyGen`,
  `Cslib.Crypto.PrimeOrderGroupFamily.eval_nonzeroSigKeyGen`,
  `Cslib.Crypto.PrimeOrderGroupFamily.mem_support_eval_nonzeroSigKeyGen`, and
  `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_nonzeroSigKeyGen_uniform`: uniform strict-PPT
  certificate, output law, support characterization (excluding identity keys), and
  `(F.order d)⁻¹ + 1 / 2 ^ n` statistical closeness to ideal uniform key generation for
  `nonzeroSigKeyGen`.
* `Cslib.Crypto.PrimeOrderGroupFamily.mem_support_sampleNonzeroExp`,
  `Cslib.Crypto.PrimeOrderGroupFamily.mem_support_sampleNonzeroExp_iff`, and
  `Cslib.Crypto.PrimeOrderGroupFamily.natCast_ne_zero_of_mem_sampleNonzeroExp`: support
  characterization `{1, ..., F.order d - 1}` and nonvanishing in `ZMod (F.order d)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_sampleNonzeroExp_units`: `1 / 2 ^ n` statistical
  closeness to uniform units `(ZMod (F.order d))ˣ`.
* `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_sampleNonzeroExp_uniform`:
  `(F.order d)⁻¹ + 1 / 2 ^ n` statistical closeness to uniform `ZMod (F.order d)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_sampleNonzeroExpUnit`: `1 / 2 ^ n` statistical
  closeness of `sampleNonzeroExpUnit` to `PMF.uniformOfFintype (ZMod (F.order d))ˣ`.
* `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_replicate_sampleNonzeroExp`: `m / 2 ^ n` statistical
  closeness of `m` replicated `sampleNonzeroExp` draws to `List.ofFn (fun i => (v i).val + 1)` for
  uniform `v : Fin m → ZMod (F.order d - 1)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_replicateFin_sampleNonzeroExp`:
  `r * ((F.order d)⁻¹ + 1 / 2 ^ n)` statistical closeness of `r` replicated `sampleNonzeroExp`
  draws cast into `ZMod (F.order d)` to uniform `Fin r → ZMod (F.order d)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_uniform_units_le`: replacing a uniform draw
  from `(ZMod (F.order d))ˣ` with a uniform draw from `ZMod (F.order d)` changes `Game.advantage` by
  at most `(F.order d)⁻¹`.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_sampleNonzeroExp_units_le`: replacing
  `sampleNonzeroExp` with a uniform draw from `(ZMod (F.order d))ˣ` changes `Game.advantage` by at
  most `1 / 2 ^ n`.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_sampleNonzeroExp_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_sampleNonzeroExp_pair_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_sampleNonzeroExp_pair_units_le`: replacing one
  or two `sampleNonzeroExp` draws (optionally paired with a uniform unit draw) with uniform draws
  from `ZMod (F.order d)` changes `Game.advantage` by at most `(F.order d)⁻¹ + 1 / 2 ^ n`,
  `2 * (F.order d)⁻¹ + 2 / 2 ^ n`, and `3 * (F.order d)⁻¹ + 2 / 2 ^ n`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped NNReal Cslib.Probability.PMF

variable (F : PrimeOrderGroupFamily)

/-- Strict-PPT sampler drawing an almost uniform nonzero exponent in `{1, ..., F.order d - 1}`. -/
@[expose] noncomputable def sampleNonzeroExp (n : ℕ) (d : F.Desc) : ProbComp ℕ :=
  (· + 1) <$> ProbComp.sampleModNat (n + (encNat (F.order d)).length) (F.order d - 1)

/-- `sampleNonzeroExp` is uniformly strict PPT whenever `n` and `d` are computable in polynomial
time. -/
@[program_certificate] theorem isPPTOn_sampleNonzeroExp {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc) :
    IsPPTOn encIn encNat (fun a => F.sampleNonzeroExp (n a) (d a)) := by
  have hord := F.computableInPolyTime_order.comp hd
  have hwidth := hn.unary_add' ((ComputableInPolyTime.encoding_length encNat).comp hord)
  have hmod := ComputableInPolyTime.binary_sub' hord
    (ComputableInPolyTime.const (encIn := encIn) (encOut := encNat) 1)
  have hadd : ComputableInPolyTime (fun r : ℕ => r + 1) encNat encNat :=
    ComputableInPolyTime.binary_add' (by fun_prop)
      (ComputableInPolyTime.const (encIn := encNat) (encOut := encNat) 1)
  exact (isPPTOn_sampleModNat hwidth hmod).map hadd

/-- Every output of `sampleNonzeroExp` lies strictly in `{1, ..., F.order d - 1}`. -/
theorem mem_support_sampleNonzeroExp (n : ℕ) (d : F.Desc)
    {r : ℕ} (hr : r ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support) :
    1 ≤ r ∧ r < F.order d := by
  have hq : 2 ≤ F.order d := (F.prime_order d).two_le
  simp only [sampleNonzeroExp, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
  rcases hr with ⟨t, ht, rfl⟩
  simp only [ProbComp.sampleModNat, ProbComp.eval_map, PMF.mem_support_map_iff] at ht
  rcases ht with ⟨raw, _, rfl⟩
  have hlt : raw % (F.order d - 1) < F.order d - 1 := Nat.mod_lt raw (by omega)
  omega

/-- The support of `F.sampleNonzeroExp n d` is exact `{1, ..., F.order d - 1}`. -/
theorem mem_support_sampleNonzeroExp_iff (n : ℕ) (d : F.Desc) {r : ℕ} :
    r ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support ↔ 1 ≤ r ∧ r < F.order d := by
  refine ⟨F.mem_support_sampleNonzeroExp n d, fun ⟨h1, hlt⟩ => ?_⟩
  have hord : F.order d < 2 ^ (encNat (F.order d)).length := by
    simpa only [encNat_apply, ← Nat.size_eq_bits_len] using Nat.lt_size_self (F.order d)
  simp only [sampleNonzeroExp, ProbComp.sampleModNat, ProbComp.eval_map, PMF.mem_support_map_iff]
  refine ⟨r - 1, ⟨r - 1, (ProbComp.mem_support_sampleBinaryNat_iff _ (r - 1)).mpr ?_,
    Nat.mod_eq_of_lt (by omega)⟩, by omega⟩
  exact ((Nat.sub_lt (by omega) zero_lt_one).trans (hlt.trans hord)).trans_le
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))

/-- Every output of `sampleNonzeroExp` casts to a nonzero element of `ZMod (F.order d)`. -/
theorem natCast_ne_zero_of_mem_sampleNonzeroExp (n : ℕ) (d : F.Desc)
    {r : ℕ} (hr : r ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support) :
    (r : ZMod (F.order d)) ≠ 0 := by
  obtain ⟨h1, hlt⟩ := F.mem_support_sampleNonzeroExp n d hr
  intro h0
  have hdvd : F.order d ∣ r := (ZMod.natCast_eq_zero_iff r (F.order d)).mp h0
  exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

/-- `sampleNonzeroExp` is within statistical distance `1 / 2 ^ n` of uniform units
`(ZMod (F.order d))ˣ`. -/
theorem closeTo_sampleNonzeroExp_units (n : ℕ) (d : F.Desc) :
    CloseTo ((ProbComp.eval (F.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map Units.val) (1 / 2 ^ n : ℝ≥0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hq : 2 ≤ F.order d := (F.prime_order d).two_le
  have : NeZero (F.order d - 1) := ⟨by omega⟩
  have hmap :
      ((ProbComp.eval (F.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))) =
        (ProbComp.eval (sampleUnitZMod (F.order d)
          (n + (encNat (F.order d)).length))).map Units.val := by
    rw [sampleNonzeroExp, sampleUnitZMod, ProbComp.eval_map, ProbComp.eval_map, PMF.map_comp,
      PMF.map_comp, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    simp only [ProbComp.sampleModNat, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
    rcases hr with ⟨raw, _, rfl⟩
    have hlt : raw % (F.order d - 1) < F.order d - 1 := Nat.mod_lt raw (by omega)
    simp only [Function.comp_apply, val_zmodPredEquivUnits, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hbound :
      (((F.order d - 1 : ℕ) : ℝ≥0) / 2 ^ (n + (encNat (F.order d)).length)) ≤ 1 / 2 ^ n := by
    rw [Nat.add_comm n, pow_add, ← div_div]
    have hord_le : ((F.order d - 1 : ℕ) : ℝ≥0) ≤ 2 ^ (encNat (F.order d)).length := by
      have h1 : F.order d - 1 ≤ F.order d := Nat.sub_le _ _
      have h2 : F.order d ≤ 2 ^ (encNat (F.order d)).length := by
        simpa only [encNat_apply, ← Nat.size_eq_bits_len] using (Nat.lt_size_self (F.order d)).le
      exact_mod_cast h1.trans h2
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr hord_le) (by positivity)
  rw [hmap]
  exact (((closeTo_uniform_sampleUnitZMod (F.order d)
    (n + (encNat (F.order d)).length)).symm).map Units.val).mono (ENNReal.coe_le_coe.mpr hbound)

/-- `F.sampleNonzeroExp n d` cast into `ZMod (F.order d)` lies within statistical distance
`(F.order d)⁻¹ + 1 / 2 ^ n` of uniform `ZMod (F.order d)`. -/
theorem closeTo_sampleNonzeroExp_uniform (n : ℕ) (d : F.Desc) :
    CloseTo (PMF.uniformOfFintype (ZMod (F.order d)))
      ((ProbComp.eval (F.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (F.order d)))
      ((F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n : ℝ≥0) := by
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hq0 : (F.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
  refine ((closeTo_uniformOfFintype_zmod_units (F.order d)).trans
    (F.closeTo_sampleNonzeroExp_units n d).symm).mono ?_
  rw [ENNReal.coe_add, ENNReal.coe_inv hq0, ENNReal.coe_natCast]

/-- Replacing `sampleNonzeroExp n d` (cast to `ZMod (F.order d)`) by a uniform unit in
`(ZMod (F.order d))ˣ` changes `Game.advantage` by at most `1 / 2 ^ n`. -/
theorem advantage_bind_sampleNonzeroExp_units_le (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun r => k (r : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u => k (u : ZMod (F.order d))) ≤
      1 / 2 ^ n := by
  simpa only [PMF.bind_map, Function.comp_def] using
    Game.advantage_bind_le_of_closeTo (F.closeTo_sampleNonzeroExp_units n d) k

/-- Replacing a uniform unit draw from `(ZMod (F.order d))ˣ` (cast to `ZMod (F.order d)`) by a
uniform residue draw from `ZMod (F.order d)` changes `Game.advantage` by at most
`(F.order d : ℝ≥0)⁻¹`. -/
theorem advantage_bind_uniform_units_le (d : F.Desc)
    (k : ZMod (F.order d) → Game) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u => k (u : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind k) ≤
      (F.order d : ℝ≥0)⁻¹ := by
  have hq : (F.order d).Prime := F.prime_order d
  have hsub : F.order d - (F.order d).totient = 1 := by
    rw [Nat.totient_prime hq]
    have := hq.two_le
    omega
  rw [Game.advantage_comm]
  simpa only [hsub, Nat.cast_one, one_div] using Game.advantage_bind_units_le (F.order d) k

/-- Replacing `sampleNonzeroExp n d` (cast to `ZMod (F.order d)`) by a uniform residue in
`ZMod (F.order d)` changes `Game.advantage` by at most `(F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n`. -/
theorem advantage_bind_sampleNonzeroExp_le (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun r => k (r : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind k) ≤
      (F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n := by
  rw [add_comm]
  exact (Game.advantage_triangle _
    ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u => k (u : ZMod (F.order d))) _).trans
    (add_le_add (F.advantage_bind_sampleNonzeroExp_units_le n d k)
      (F.advantage_bind_uniform_units_le d k))

/-- Replacing two independent `sampleNonzeroExp n d` draws (cast to `ZMod (F.order d)`) by two
independent uniform draws on `ZMod (F.order d)` changes `Game.advantage` by at most
`2 * (F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n`. -/
theorem advantage_bind_sampleNonzeroExp_pair_le (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d) → ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b =>
          k (a : ZMod (F.order d)) (b : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β => k α β) ≤
      2 * (F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n := by
  refine (Game.advantage_triangle _
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b =>
        k α (b : ZMod (F.order d))) _).trans ?_
  have h1 := F.advantage_bind_sampleNonzeroExp_le n d fun α =>
    (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b => k α (b : ZMod (F.order d))
  have h2 := Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _
    fun α => F.advantage_bind_sampleNonzeroExp_le n d (k α)
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- Replacing two independent `sampleNonzeroExp n d` draws and a uniform unit draw on
`(ZMod (F.order d))ˣ` (all cast to `ZMod (F.order d)`) by three independent uniform draws on
`ZMod (F.order d)` changes `Game.advantage` by at most `3 * (F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n`. -/
theorem advantage_bind_sampleNonzeroExp_pair_units_le (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d) → ZMod (F.order d) → ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b =>
          (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u =>
            k (a : ZMod (F.order d)) (b : ZMod (F.order d)) (u : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ => k α β γ) ≤
      3 * (F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n := by
  refine (Game.advantage_triangle _
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u =>
          k α β (u : ZMod (F.order d))) _).trans ?_
  have h1 := F.advantage_bind_sampleNonzeroExp_pair_le n d fun α β =>
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u => k α β (u : ZMod (F.order d))
  have h2 : Game.advantage
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
          (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u =>
            k α β (u : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ => k α β γ) ≤
      (F.order d : ℝ≥0)⁻¹ := by
    peel_binds α β
    exact F.advantage_bind_uniform_units_le d (k α β)
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- `sampleNonzeroExp n d` lifted directly into `(ZMod (F.order d))ˣ` (mapping `0` to `1` off the
support). -/
@[expose] noncomputable def sampleNonzeroExpUnit (n : ℕ) (d : F.Desc) :
    ProbComp (ZMod (F.order d))ˣ :=
  letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  (fun r : ℕ =>
    if h : (r : ZMod (F.order d)) = 0 then (1 : (ZMod (F.order d))ˣ)
    else Units.mk0 (r : ZMod (F.order d)) h) <$> F.sampleNonzeroExp n d

/-- `sampleNonzeroExpUnit n d` is within statistical distance `1 / 2 ^ n` of uniform units
`PMF.uniformOfFintype (ZMod (F.order d))ˣ`. -/
theorem closeTo_sampleNonzeroExpUnit (n : ℕ) (d : F.Desc) :
    CloseTo (PMF.uniformOfFintype (ZMod (F.order d))ˣ)
      (ProbComp.eval (F.sampleNonzeroExpUnit n d)) (1 / 2 ^ n : ℝ≥0) := by
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let toUnit : ZMod (F.order d) → (ZMod (F.order d))ˣ :=
    fun z => if h : z = 0 then 1 else Units.mk0 z h
  have hL : PMF.uniformOfFintype (ZMod (F.order d))ˣ =
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map Units.val).map toUnit := by
    rw [PMF.map_comp, show toUnit ∘ Units.val = id from funext fun u => by
      simp [toUnit, u.ne_zero], PMF.map_id]
  have hR : ProbComp.eval (F.sampleNonzeroExpUnit n d) =
      ((ProbComp.eval (F.sampleNonzeroExp n d)).map
        (Nat.cast : ℕ → ZMod (F.order d))).map toUnit := by
    simp only [sampleNonzeroExpUnit, ProbComp.eval_map, PMF.map_comp]
    rfl
  rw [hL, hR]
  exact ((F.closeTo_sampleNonzeroExp_units n d).symm).map toUnit

/-- Uniform fair-coin approximate nonzero exponent sampler in `ZMod (F.order d)` obtained by
casting `F.sampleNonzeroExp n d` modulo `F.order d`. Always draws from `{1, ..., F.order d - 1}`
and lies within statistical distance `1 / 2 ^ n` of uniform units `(ZMod (F.order d))ˣ`. -/
@[expose] noncomputable def familySampleNonzeroExp (n : ℕ) (d : F.Desc) :
    ProbComp (ZMod (F.order d)) :=
  (Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleNonzeroExp n d

/-- `familySampleNonzeroExp` is uniform strict PPT whenever `n` (in unary) and `d` are computable
in polynomial time. -/
theorem isPPTOn_familySampleNonzeroExp {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc) :
    IsPPTOn encIn encBits
      (fun a => F.encScalar (d a) <$> F.familySampleNonzeroExp (n a) (d a)) := by
  have hraw : IsPPTOn encIn encBits
      (fun a => encNat <$> F.sampleNonzeroExp (n a) (d a)) :=
    isPPTOn_iff_encoded.mp (F.isPPTOn_sampleNonzeroExp hn hd)
  refine hraw.congr fun a => ?_
  simp only [familySampleNonzeroExp, ProbComp.eval_map, PMF.map_comp]
  refine PMF.map_congr_on_support _ _ _ fun x hx => ?_
  have hlt : x < F.order (d a) := (F.mem_support_sampleNonzeroExp (n a) (d a) hx).2
  change encNat x = encNat (x : ZMod (F.order (d a))).val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- `F.familySampleNonzeroExp n d` lies within statistical distance `1 / 2 ^ n` of uniform units
`(ZMod (F.order d))ˣ` cast into `ZMod (F.order d)`. -/
theorem closeTo_familySampleNonzeroExp (n : ℕ) (d : F.Desc) :
    CloseTo ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map Units.val)
      (ProbComp.eval (F.familySampleNonzeroExp n d)) (1 / 2 ^ n : ℝ≥0) := by
  simpa only [familySampleNonzeroExp, ProbComp.eval_map] using
    (F.closeTo_sampleNonzeroExp_units n d).symm

/-- Replicating `PrimeOrderGroupFamily.sampleNonzeroExp n d` `m` times lies within statistical
distance `m / 2 ^ n` of mapping uniform `v : Fin m → ZMod (F.order d - 1)` to
`List.ofFn (fun i => (v i).val + 1)`. -/
theorem closeTo_replicate_sampleNonzeroExp (n : ℕ) (d : F.Desc) (m : ℕ) :
    have : NeZero (F.order d - 1) := ⟨Nat.sub_ne_zero_of_lt (F.prime_order d).one_lt⟩
    CloseTo ((PMF.uniformOfFintype (Fin m → ZMod (F.order d - 1))).map
      fun v => List.ofFn fun i => (v i).val + 1)
      (ProbComp.eval (OracleComp.replicate m (F.sampleNonzeroExp n d)))
      ((m : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hq : 2 ≤ F.order d := (F.prime_order d).two_le
  have : NeZero (F.order d - 1) := ⟨by omega⟩
  have h1 : CloseTo ((PMF.uniformOfFintype (ZMod (F.order d - 1))).map fun a => a.val + 1)
      (ProbComp.eval (F.sampleNonzeroExp n d)) (1 / 2 ^ n : ℝ≥0) := by
    have hL : ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map Units.val).map ZMod.val =
        (PMF.uniformOfFintype (ZMod (F.order d - 1))).map fun a => a.val + 1 := by
      rw [← PMF.uniformOfFintype_map_equiv (zmodPredEquivUnits (F.order d)),
        PMF.map_comp, PMF.map_comp]
      congr 1 with a
      simp only [Function.comp_apply, val_zmodPredEquivUnits,
        ZMod.val_natCast_of_lt (show a.val + 1 < F.order d by have := a.val_lt; omega)]
    have hR : ((ProbComp.eval (F.sampleNonzeroExp n d)).map
        (Nat.cast : ℕ → ZMod (F.order d))).map ZMod.val =
        ProbComp.eval (F.sampleNonzeroExp n d) := by
      rw [PMF.map_comp]
      conv_rhs => rw [← PMF.map_id (ProbComp.eval (F.sampleNonzeroExp n d))]
      refine PMF.map_congr_on_support _ _ _ fun r hr => ?_
      simp only [Function.comp_apply, id_eq,
        ZMod.val_natCast_of_lt (F.mem_support_sampleNonzeroExp n d hr).2]
    rw [← hL, ← hR]
    exact (F.closeTo_sampleNonzeroExp_units n d).symm.map ZMod.val
  have hiid := (h1.iid m).map List.ofFn
  rw [PMF.iid_map, PMF.iid_uniformOfFintype, PMF.map_comp, ← ProbComp.eval_replicate_iid] at hiid
  refine hiid.mono (le_of_eq ?_)
  rw [← ENNReal.coe_natCast m, ← ENNReal.coe_mul, mul_one_div]

/-- Sampling `r` independent nonzero exponents via
`OracleComp.replicateFin r (F.sampleNonzeroExp n d)` and casting modulo `F.order d` lies within
statistical distance `r * ((F.order d)⁻¹ + 1 / 2 ^ n)` of uniform on
`Fin r → ZMod (F.order d)`. -/
theorem closeTo_replicateFin_sampleNonzeroExp (n : ℕ) (d : F.Desc) (r : ℕ) :
    CloseTo (PMF.uniformOfFintype (Fin r → ZMod (F.order d)))
      ((ProbComp.eval (OracleComp.replicateFin r (F.sampleNonzeroExp n d))).map
        fun v i => (v i : ZMod (F.order d)))
      ((r : ℝ≥0) * ((F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n) : ℝ≥0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  rw [← ProbComp.eval_pi_uniform (α := fun _ : Fin r => ZMod (F.order d)),
    OracleComp.replicateFin_eq_pi, ← ProbComp.eval_pi_map, ProbComp.eval_pi_eq_piFin,
    ProbComp.eval_pi_eq_piFin]
  simpa only [ProbComp.eval_uniform, ProbComp.eval_map, ENNReal.coe_mul, ENNReal.coe_natCast]
    using CloseTo.piFin fun _ : Fin r => F.closeTo_sampleNonzeroExp_uniform n d

/-- Strict-PPT nonzero-exponent encoded key generator at security parameter `n` and group
description `d`: samples a nonzero exponent `sk ← F.sampleNonzeroExp n d` in
`{1, ..., F.order d - 1}` and returns
`(F.smul (d, sk, F.encode d (F.generator d)), (sk % F.order d).bits)`. Every key pair in its
support has a canonical nonzero secret scalar `α ≠ 0` and canonical non-identity public key
`pk ≠ F.encode d 0`. -/
@[expose] noncomputable def nonzeroSigKeyGen (n : ℕ) (d : F.Desc) :
    ProbComp (List Bool × List Bool) := do
  let sk ← F.sampleNonzeroExp n d
  return (F.smul (d, sk, F.encode d (F.generator d)), (sk % F.order d).bits)

/-- `nonzeroSigKeyGen` is uniform strict PPT in the unary security parameter `n` and group
description `d`. -/
@[program_certificate] theorem isPPTOn_nonzeroSigKeyGen :
    IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits)
      (fun x => F.nonzeroSigKeyGen x.1 x.2) := by
  have hsamp : IsPPTOn (encProd encUnary F.encDesc) encNat
      (fun x => F.sampleNonzeroExp x.1 x.2) :=
    F.isPPTOn_sampleNonzeroExp (by fun_prop) (by fun_prop)
  have hd : ComputableInPolyTime (fun p : (ℕ × F.Desc) × ℕ => p.1.2)
      (encProd (encProd encUnary F.encDesc) encNat) F.encDesc := by fun_prop
  have hsk : ComputableInPolyTime (fun p : (ℕ × F.Desc) × ℕ => p.2)
      (encProd (encProd encUnary F.encDesc) encNat) encNat := by fun_prop
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × ℕ =>
        (F.smul (p.1.2, p.2, F.encode p.1.2 (F.generator p.1.2)), p.2.bits))
      (encProd (encProd encUnary F.encDesc) encNat) (encProd encBits encBits) :=
    (F.computableInPolyTime_smul.comp
      (hd.prod (hsk.prod (F.computableInPolyTime_generator.comp hd)))).prod
      (hsk.encoding_comp.of_enc_eq fun _ => rfl)
  refine (hsamp.bind_with (second := fun x sk =>
      pure (F.smul (x.2, sk, F.encode x.2 (F.generator x.2)), sk.bits))
      hpost.isPPTOn).congr fun x => ?_
  simp only [nonzeroSigKeyGen, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun sk hsk => ?_
  rw [Nat.mod_eq_of_lt (F.mem_support_sampleNonzeroExp x.1 x.2 hsk).2]

/-- Output distribution of `nonzeroSigKeyGen`: casting `F.sampleNonzeroExp n d` into
`ZMod (F.order d)` determines the encoded public key `α • F.generator d` and canonical secret
scalar `F.encScalar d α`. -/
theorem eval_nonzeroSigKeyGen (n : ℕ) (d : F.Desc) :
    ProbComp.eval (F.nonzeroSigKeyGen n d) =
      ((ProbComp.eval (F.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map
        fun α : ZMod (F.order d) => (F.encode d (α • F.generator d), F.encScalar d α) := by
  simp only [nonzeroSigKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind,
    PMF.pure_bind, Function.comp_def, F.smul_encode, encScalar, Function.Embedding.coeFn_mk,
    encNat_apply, ZMod.val_natCast]

/-- Every key pair in the support of `F.nonzeroSigKeyGen n d` is a canonical encoding of a nonzero
secret scalar `α ≠ 0`, so `(F.encode d 0, [])` never lies in its support. -/
theorem mem_support_eval_nonzeroSigKeyGen (n : ℕ) (d : F.Desc)
    {pk sk : List Bool} (hmem : (pk, sk) ∈ (ProbComp.eval (F.nonzeroSigKeyGen n d)).support) :
    ∃ α : ZMod (F.order d), α ≠ 0 ∧
      pk = F.encode d (α • F.generator d) ∧ sk = F.encScalar d α := by
  rw [eval_nonzeroSigKeyGen, PMF.mem_support_map_iff] at hmem
  obtain ⟨α, hα, heq⟩ := hmem
  rw [PMF.mem_support_map_iff] at hα
  obtain ⟨r, hr, rfl⟩ := hα
  obtain ⟨hpk, hsk⟩ := Prod.mk.inj heq
  exact ⟨_, F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hr, hpk.symm, hsk.symm⟩

/-- `F.nonzeroSigKeyGen n d` is within statistical distance `(F.order d)⁻¹ + 1 / 2 ^ n` of the
ideal uniform encoded key distribution `(F.encode d (α • F.generator d), F.encScalar d α)` for
uniform `α : ZMod (F.order d)`. -/
theorem closeTo_nonzeroSigKeyGen_uniform (n : ℕ) (d : F.Desc) :
    CloseTo (ProbComp.eval (F.nonzeroSigKeyGen n d))
      ((PMF.uniformOfFintype (ZMod (F.order d))).map
        fun α => (F.encode d (α • F.generator d), F.encScalar d α))
      ((F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n : ℝ≥0) := by
  rw [eval_nonzeroSigKeyGen]
  exact ((F.closeTo_sampleNonzeroExp_uniform n d).symm).map _

end Cslib.Crypto.PrimeOrderGroupFamily
