/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.RankOne
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Probability.PMF.EventBind

/-!
# Shared Tail-Peel Helpers for RLWE Decoding-Error Games

Provides scheme-neutral outer-measure union-bound peel lemmas shared by RLWE probabilistic
decoding-error games (`CslibFrontier/Crypto/Computational/RLWE/BFV/PolyEvalBSGSNoise.lean` and
`CslibFrontier/Crypto/Computational/RLWE/BFV/CompareNoise.lean`; background: [Brakerski2012],
[FanVercauteren2012]):

* `Cslib.Crypto.RLWE.not_deg_of_ne`: any distinct pair in `Negacyclic (ZMod t) d` rules out
  the subsingleton plaintext-ring cases `d = 0 ∨ t = 1`.
* `Cslib.Crypto.RLWE.toOuterMeasure_encBind_le`: peel a uniform mask and bounded error law before
  a continuation.
* `Cslib.Crypto.RLWE.toOuterMeasure_encMap_le`: peel a uniform mask and bounded error law before
  a deterministic predicate.
* `Cslib.Crypto.RLWE.toOuterMeasure_rlkCond_bind_le`: conditionally peel a secret and quadratic
  relinearization key sampled from `RLWE.kskLaw`, or fall through to an empty key.

## Scope

* Proof-plumbing lemmas for RLWE decoding-error games over `Negacyclic (ZMod q) d` with
  `[NeZero q]`; no scheme definitions, parameter assumptions, or cryptographic security claims are
  made here.

No `CslibFrontierResults/` entry is claimed.

## Main results

* `Cslib.Crypto.RLWE.toOuterMeasure_encMap_le`: peel a uniform mask and bounded error law before
  a deterministic predicate.
* `Cslib.Crypto.RLWE.toOuterMeasure_rlkCond_bind_le`: conditionally peel a secret and quadratic
  relinearization key sampled from `RLWE.kskLaw`, or fall through to an empty key.

## References

Background references only.

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], Advances in Cryptology -- CRYPTO 2012, Lecture Notes in Computer Science,
  vol. 7417, pp. 868--886, Springer, 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-- Any distinct pair in `Negacyclic (ZMod t) d` rules out `d = 0 ∨ t = 1`. -/
theorem not_deg_of_ne {d t : ℕ} {x y : Negacyclic (ZMod t) d} (hne : x ≠ y) :
    ¬ (d = 0 ∨ t = 1) := by
  rintro (rfl | rfl)
  · exact hne (Negacyclic.ext (funext fun i => Fin.elim0 i))
  · exact hne (Negacyclic.ext (funext fun _ => Subsingleton.elim _ _))

/-- Peel a uniform mask and an error-law draw with `ℓ_∞` tail bound `δ` before a continuation `cont`
whose failure probability is at most `err` on all bounded errors. -/
theorem toOuterMeasure_encBind_le {β : Type*} {d q B : ℕ} [NeZero q]
    (errLaw : PMF (Negacyclic ℤ d)) (ev : Set β) {δ err : ℝ≥0}
    (herr : errLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B : ℤ)} ≤ δ)
    (cont : Negacyclic (ZMod q) d → Negacyclic ℤ d → PMF β)
    (hcont : ∀ a e, (∀ i, |e.coeffs i| ≤ (B : ℤ)) → (cont a e).toOuterMeasure ev ≤ err) :
    ((PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
      errLaw.bind fun e => cont a e).toOuterMeasure ev ≤ (δ + err : ℝ≥0) :=
  PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    ThresholdFHE.toOuterMeasure_bind_tail_le errLaw (cont a) _ ev herr (hcont a)

/-- Peel a uniform mask and an error-law draw with `ℓ_∞` tail bound `δ` before a deterministic
function `pred` avoiding `ev` on all bounded errors. -/
theorem toOuterMeasure_encMap_le {β : Type*} {d q B : ℕ} [NeZero q]
    (errLaw : PMF (Negacyclic ℤ d)) (ev : Set β) {δ : ℝ≥0}
    (herr : errLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B : ℤ)} ≤ δ)
    (pred : Negacyclic (ZMod q) d → Negacyclic ℤ d → β)
    (hgood : ∀ a e, (∀ i, |e.coeffs i| ≤ (B : ℤ)) → pred a e ∉ ev) :
    ((PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
      errLaw.map fun e => pred a e).toOuterMeasure ev ≤ δ := by
  have h := toOuterMeasure_encBind_le errLaw ev herr (fun a e => PMF.pure (pred a e)) (err := 0)
    fun a e he => by
      simp only [PMF.toOuterMeasure_pure_apply, ite_eq_right (hgood a e he), zero_le]
  have heq : (fun a => errLaw.map fun e => pred a e) =
      fun a => errLaw.bind fun e => PMF.pure (pred a e) :=
    funext fun a => (PMF.bind_pure_comp (pred a) errLaw).symm
  rw [heq]
  simpa only [add_zero] using h

/-- Conditionally peel a secret and quadratic relinearization key sampled from `RLWE.kskLaw` when
`needRlk` holds (guarding `hksk` by `ℓ ≠ 0 →` since `ℓ = 0` samples no key coordinates), or bind
the secret alone against the zero key `⟨fun _ => ⟨0, 0⟩⟩` otherwise. -/
theorem toOuterMeasure_rlkCond_bind_le {β : Type*} {d q ℓ b B_s B_ksk : ℕ} [NeZero q]
    (needRlk : Prop) [Decidable needRlk]
    (secretLaw rlkErrLaw : PMF (Negacyclic ℤ d)) (ev : Set β) (δ_s δ_ksk err : ℝ≥0)
    (hs : needRlk → secretLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hksk : needRlk → ℓ ≠ 0 →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (cont : Negacyclic ℤ d → KeySwitchKey d q ℓ → PMF β)
    (hcont : ∀ s rlk,
      (needRlk → ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) →
      (needRlk → ∃ e_rlk : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_rlk ∧
        ∀ j i, |(e_rlk j).coeffs i| ≤ (B_ksk : ℤ)) →
      (cont s rlk).toOuterMeasure ev ≤ err) :
    (if needRlk then
      secretLaw.bind fun s =>
        (kskLaw ℓ b (rlkErrLaw.map (castPoly (q := q)))
          (castPoly s) (castPoly s ^ 2)).bind fun rlk => cont s rlk
    else
      secretLaw.bind fun s => cont s ⟨fun _ => ⟨0, 0⟩⟩).toOuterMeasure ev ≤
      ((if needRlk then δ_s + (ℓ : ℝ≥0) * δ_ksk else 0) + err : ℝ≥0) := by
  by_cases hr : needRlk
  · simp only [hr, ↓reduceIte]
    rw [add_assoc]
    by_cases hℓ : ℓ = 0
    · subst hℓ
      simp only [Nat.cast_zero, zero_mul, zero_add]
      exact ThresholdFHE.toOuterMeasure_bind_tail_le secretLaw _ _ ev (hs hr) fun s hs' =>
        PMF.toOuterMeasure_bind_le _ _ _ fun rlk =>
          hcont s rlk (fun _ => hs') fun _ =>
            ⟨Fin.elim0, by simp [IsKSK], fun j => Fin.elim0 j⟩
    · exact ThresholdFHE.toOuterMeasure_bind_tail_le secretLaw _ _ ev (hs hr) fun s hs' =>
        toOuterMeasure_kskLaw_bind_le rlkErrLaw (castPoly s) (castPoly s ^ 2) (hksk hr hℓ) ev _
          (errRest := err) fun rlk hrlk' => hcont s rlk (fun _ => hs') (fun _ => hrlk')
  · simp only [hr, ↓reduceIte, zero_add]
    exact PMF.toOuterMeasure_bind_le secretLaw _ _ fun s =>
      hcont s ⟨fun _ => ⟨0, 0⟩⟩ (fun h => absurd h hr) (fun h => absurd h hr)

end Cslib.Crypto.RLWE
