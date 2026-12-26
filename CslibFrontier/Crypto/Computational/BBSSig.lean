/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Init
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearMap
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.FieldTheory.Finite.Basic

/-!
# BBS multi-message bilinear signatures (algebraic and exact-`PMF` core)

Algebraic and exact-`PMF` core of the BBS multi-message signature scheme (after Tessaro and Zhu,
EUROCRYPT 2023, and IETF CFRG `draft-irtf-cfrg-bbs-signatures`) over additive `ZMod q`-modules
`G₁`, `G₂`, `GT` equipped with a `ZMod q`-bilinear pairing `pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT`.

Unlike BBS+ (`Cslib.Crypto.BBSPlusSig`), which carries an extra blinding generator `h₀` and scalar
`s` in each signature `(A, e, s)`, a BBS signature on `m : Fin r → ZMod q` is a pair `(A, e)` with
no `s` component:

`msgCommit params m = params.g₁ + ∑ i : Fin r, m i • params.h i`,
`A = (x + e)⁻¹ • msgCommit params m`.

This module provides:

1. Core signing, verification, and boundary characterizations: `Params`, `Sig`, `msgCommit`,
   `publicKey`, `Verify` (requiring `pk ≠ 0` per IETF CFRG BBS `KeyValidate`), `signVal`, `sign`
   (rejecting `x = 0` as well as `x + e = 0`), completeness (`verify_signVal`,
   `verify_of_sign_eq_some`), left-nondegenerate characterizations (`verify_iff_smul_eq_msgCommit`,
   `verify_iff_eq_signVal`), nonzero-`A` consequence (`sig_A_ne_zero_of_verify`), forbidden-nonce
   impossibility (`not_verify_of_add_eq_zero`), and the degenerate zero-`A` verification boundary
   (`verify_zero_iff`).
2. Same-nonce collision and strong-freshness algebra: `smul_sub_eq_of_verify_e_eq` and
   `msg_ne_of_verify_e_eq_of_ne`.
3. Exact `PMF` signing, statistical distance, and `Signature.Scheme` packaging: `signProb`
   (sampling a uniform nonzero denominator `t ←$ (ZMod q)ˣ` and setting `e = t - x`), exact
   `(q - 1)⁻¹` mass (`eval_signProb_apply_signVal`), support characterization
   (`mem_support_signProb_iff`), subset nonce-hitting bound (`toOuterMeasure_signProb_e_mem_le`),
   `q⁻¹` statistical closeness to uniform `e : ZMod q` (`closeTo_signProb_uniform`), nonzero secret
   key generation `keyGenProb` (`x ←$ (ZMod q)ˣ`, `eval_keyGenProb`,
   `mem_support_keyGenProb_iff`), and `Signature.Scheme.Correct` under `params.g₂ ≠ 0` (`scheme`,
   `scheme_correct`).
4. Randomized presentations and message-independent unlinkability: three-element presentations
   `RandomizedSig` (`⟨Abar, Bbar, DComm⟩`), `randomizeSig`, `RandomizedVerify` (requiring
   `pk ≠ 0`, `rsig.Abar ≠ 0`, and `rsig.DComm ≠ 0`), `disclosedCommit`, `PresentationRelation`
   (two `ZMod q`-linear equations in `(r₁, e, r₃, mHid)`), completeness
   (`randomizedVerify_randomizeSig`, `presentationRelation_randomizeSig`), exact signature recovery
   (`verify_recoverSig_of_randomized`), zero-scalar boundary characterizations
   (`add_eq_zero_of_presentationRelation_r₁_zero`,
   `msgCommit_eq_zero_of_presentationRelation_r₃_zero`), the zero-side-condition extraction
   trichotomy (`verify_recoverSig_or_break_of_randomized`), and exact `PMF` message-independent
   unlinkability under uniform nonzero blinding (`map_randomizeSig_eq`,
   `map_randomizeSig_eq_map_randomizeSig`).

## Scope

* This module formalizes the fixed-group algebraic and exact-`PMF` core of BBS signatures; it does
  not formalize computational `sEUF-CMA` security reductions (e.g. from `q`-SDH) or interactive
  selective-disclosure zero-knowledge proof-of-knowledge protocols.
* `Verify` checks `pk ≠ 0` (per IETF CFRG BBS `KeyValidate`) and the pairing equation
  `pair sig.A (pk + sig.e • g₂) = pair (msgCommit params m) g₂` without an extra `sig.A ≠ 0`
  conjunct so `scheme_correct` holds for all `m : Fin r → ZMod q` whenever `params.g₂ ≠ 0`.
  `sig_A_ne_zero_of_verify` shows `sig.A ≠ 0` is implied whenever
  `pair (msgCommit params m) g₂ ≠ 0`, while `verify_zero_iff` characterizes the complementary
  degenerate `pk ≠ 0` and `pair (msgCommit params m) g₂ = 0` boundary (including
  `msgCommit params m = 0`, excluded in IETF BBS by checking `A ≠ 1_{G₁}`).
* `RandomizedSig` and `PresentationRelation` use the three-element presentation
  `(Abar, Bbar, DComm)` with two `ZMod q`-linear equations in `(r₁, e, r₃, mHid)` (no nonzero
  scalar guard in the linear relation itself, matching `SigmaProtocol.linear`):
  `verify_recoverSig_of_randomized` recovers a valid nonzero signature whenever `r₁ ≠ 0` and
  `r₃ ≠ 0`, while `add_eq_zero_of_presentationRelation_r₁_zero` shows `r₁ = 0` forces `x + e = 0`
  (secret-key recovery under left non-degeneracy) and
  `msgCommit_eq_zero_of_presentationRelation_r₃_zero` shows `r₃ = 0` forces
  `msgCommit params mFull = 0` (a generator relation), packaged together in
  `verify_recoverSig_or_break_of_randomized`.
* Tessaro–Zhu (EUROCRYPT 2023) and the IETF CFRG BBS draft are cited in plain prose; no local copy
  was inspected, so no internal section, algorithm, or theorem locators are claimed.

## Main definitions

* `Cslib.Crypto.BBSSig.Params`, `Cslib.Crypto.BBSSig.Sig`: public parameters `(g₁, h, g₂, pair)`
  and BBS signatures `⟨A, e⟩`.
* `Cslib.Crypto.BBSSig.msgCommit`, `Cslib.Crypto.BBSSig.publicKey`, `Cslib.Crypto.BBSSig.Verify`,
  `Cslib.Crypto.BBSSig.signVal`, `Cslib.Crypto.BBSSig.sign`: message commitment without `s`,
  public key, pairing verification, and deterministic/partial signing.
* `Cslib.Crypto.BBSSig.signProb`, `Cslib.Crypto.BBSSig.keyGenProb`, `Cslib.Crypto.BBSSig.scheme`:
  probabilistic signing, key generation, and `Signature.Scheme` packaging.
* `Cslib.Crypto.BBSSig.RandomizedSig`, `Cslib.Crypto.BBSSig.randomizeSig`,
  `Cslib.Crypto.BBSSig.RandomizedVerify`, `Cslib.Crypto.BBSSig.disclosedCommit`,
  `Cslib.Crypto.BBSSig.PresentationRelation`: three-element randomized presentation
  `(Abar, Bbar, DComm)` and the selective-disclosure linear relation.

## Main results

* `Cslib.Crypto.BBSSig.verify_signVal`, `Cslib.Crypto.BBSSig.verify_of_sign_eq_some`:
  deterministic signing completeness.
* `Cslib.Crypto.BBSSig.verify_iff_smul_eq_msgCommit`,
  `Cslib.Crypto.BBSSig.verify_iff_eq_signVal`, `Cslib.Crypto.BBSSig.sig_A_ne_zero_of_verify`:
  left-nondegenerate verification characterizations, `A`-uniqueness, and nonzero `A`.
* `Cslib.Crypto.BBSSig.not_verify_of_add_eq_zero`,
  `Cslib.Crypto.BBSSig.verify_zero_iff`: forbidden-nonce and degenerate zero-`A` boundaries.
* `Cslib.Crypto.BBSSig.smul_sub_eq_of_verify_e_eq`,
  `Cslib.Crypto.BBSSig.msg_ne_of_verify_e_eq_of_ne`: same-nonce collision and strong-freshness
  lemmas.
* `Cslib.Crypto.BBSSig.mem_support_signProb_iff`,
  `Cslib.Crypto.BBSSig.eval_signProb_apply_signVal`,
  `Cslib.Crypto.BBSSig.verify_of_mem_support_signProb`,
  `Cslib.Crypto.BBSSig.toOuterMeasure_signProb_e_mem_le`,
  `Cslib.Crypto.BBSSig.closeTo_signProb_uniform`,
  `Cslib.Crypto.BBSSig.eval_keyGenProb`,
  `Cslib.Crypto.BBSSig.mem_support_keyGenProb_iff`,
  `Cslib.Crypto.BBSSig.scheme_correct`: exact uniformity, nonce-hitting bound, statistical
  closeness to uniform `ZMod q`, nonzero key-generation law and support, and `Signature.Scheme`
  correctness.
* `Cslib.Crypto.BBSSig.pair_randomizeSig`, `Cslib.Crypto.BBSSig.randomizedVerify_randomizeSig`,
  `Cslib.Crypto.BBSSig.presentationRelation_randomizeSig`,
  `Cslib.Crypto.BBSSig.verify_recoverSig_of_randomized`,
  `Cslib.Crypto.BBSSig.add_eq_zero_of_presentationRelation_r₁_zero`,
  `Cslib.Crypto.BBSSig.msgCommit_eq_zero_of_presentationRelation_r₃_zero`,
  `Cslib.Crypto.BBSSig.verify_recoverSig_or_break_of_randomized`,
  `Cslib.Crypto.BBSSig.map_randomizeSig_eq`,
  `Cslib.Crypto.BBSSig.map_randomizeSig_eq_map_randomizeSig`: randomized presentation completeness,
  signature recovery and degenerate-scalar boundary soundness, and message-independent
  unlinkability.

## References

* Stefano Tessaro and Chenzhi Zhu, *Revisiting BBS Signatures*, Advances in Cryptology —
  EUROCRYPT 2023.
* IETF CFRG, *The BBS Signature Scheme* (`draft-irtf-cfrg-bbs-signatures`).
-/

public section

namespace Cslib.Crypto.BBSSig

open Cslib.Probability
open scoped ENNReal

/-- Public parameters for BBS signatures on `r`-message vectors over `ZMod q`-modules
`G₁`, `G₂`, `GT`, with no blinding generator `h₀`. -/
structure Params (G₁ G₂ GT : Type*) (q r : ℕ)
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] where
  /-- Base generator `g₁` in `G₁`. -/
  g₁ : G₁
  /-- Message-slot generators `h 0, …, h (r - 1)` in `G₁`. -/
  h : Fin r → G₁
  /-- Base generator `g₂` in `G₂`. -/
  g₂ : G₂
  /-- Bilinear pairing `G₁ × G₂ → GT`. -/
  pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT

/-- A BBS signature pair `(A, e)` (no blinding scalar `s`). -/
@[ext] structure Sig (G₁ : Type*) (q : ℕ) where
  /-- Group element `A = (x + e)⁻¹ • msgCommit params m`. -/
  A : G₁
  /-- Nonce `e` avoiding `-x`. -/
  e : ZMod q

/-- Handwritten decidable equality on `Sig` so `decide` reduces cleanly across `module`
boundaries. -/
instance instDecidableEqSig {G₁ : Type*} {q : ℕ}
    [DecidableEq G₁] [DecidableEq (ZMod q)] : DecidableEq (Sig G₁ q) :=
  fun sig₁ sig₂ =>
    if hA : sig₁.A = sig₂.A then
      if he : sig₁.e = sig₂.e then
        isTrue (Sig.ext hA he)
      else
        isFalse fun hEq => he (congrArg Sig.e hEq)
    else
      isFalse fun hEq => hA (congrArg Sig.A hEq)

/-- Randomized BBS presentation triple
`(Abar, Bbar, DComm) = ((r₁ * r₂) • A, r₁ • DComm - e • Abar, r₂ • msgCommit params m)`. -/
@[ext] structure RandomizedSig (G₁ : Type*) where
  /-- Re-randomized signature element `Abar = (r₁ * r₂) • A`. -/
  Abar : G₁
  /-- Companion verification element `Bbar = r₁ • DComm - e • Abar`. -/
  Bbar : G₁
  /-- Blinded message commitment `DComm = r₂ • msgCommit params m`. -/
  DComm : G₁

/-- Handwritten decidable equality on `RandomizedSig` for cross-`module` `decide` checks. -/
instance instDecidableEqRandomizedSig {G₁ : Type*} [DecidableEq G₁] :
    DecidableEq (RandomizedSig G₁) :=
  fun r₁ r₂ =>
    if hA : r₁.Abar = r₂.Abar then
      if hB : r₁.Bbar = r₂.Bbar then
        if hD : r₁.DComm = r₂.DComm then
          isTrue (RandomizedSig.ext hA hB hD)
        else
          isFalse fun hEq => hD (congrArg RandomizedSig.DComm hEq)
      else
        isFalse fun hEq => hB (congrArg RandomizedSig.Bbar hEq)
    else
      isFalse fun hEq => hA (congrArg RandomizedSig.Abar hEq)

section Core

variable {G₁ G₂ GT : Type*} {q r : ℕ}
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- Message commitment for `m : Fin r → ZMod q` without a blinding scalar:
`params.g₁ + ∑ i : Fin r, m i • params.h i`. -/
@[expose] def msgCommit (params : Params G₁ G₂ GT q r) (m : Fin r → ZMod q) : G₁ :=
  params.g₁ + ∑ i : Fin r, m i • params.h i

/-- Public key `x • params.g₂` corresponding to secret scalar `x : ZMod q`. -/
@[expose] def publicKey (params : Params G₁ G₂ GT q r) (x : ZMod q) : G₂ :=
  x • params.g₂

/-- Pairing verification predicate for BBS signatures: non-identity public key `pk ≠ 0` (per IETF
CFRG BBS `KeyValidate`) and
`pair sig.A (pk + sig.e • g₂) = pair (msgCommit params m) g₂`. -/
@[expose] def Verify (params : Params G₁ G₂ GT q r) (pk : G₂) (m : Fin r → ZMod q)
    (sig : Sig G₁ q) : Prop :=
  pk ≠ 0 ∧
    params.pair sig.A (pk + sig.e • params.g₂) = params.pair (msgCommit params m) params.g₂

/-- Decidable `Verify` instance exposed for `decide` tests. -/
instance instDecidableVerify [DecidableEq G₂] [DecidableEq GT] (params : Params G₁ G₂ GT q r)
    (pk : G₂) (m : Fin r → ZMod q) (sig : Sig G₁ q) :
    Decidable (Verify params pk m sig) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Deterministic BBS signature value `⟨(x + e)⁻¹ • msgCommit params m, e⟩`. -/
@[expose] def signVal (params : Params G₁ G₂ GT q r) (x : ZMod q) (m : Fin r → ZMod q)
    (e : ZMod q) : Sig G₁ q :=
  ⟨(x + e)⁻¹ • msgCommit params m, e⟩

/-- Partial BBS signing returning `none` when `x = 0` or `x + e = 0`. -/
@[expose] def sign (params : Params G₁ G₂ GT q r) (x : ZMod q) (m : Fin r → ZMod q)
    (e : ZMod q) : Option (Sig G₁ q) :=
  if x = 0 ∨ x + e = 0 then none else some (signVal params x m e)

/-- Under left non-degeneracy of `pair (·) g₂`, verification under `publicKey params x` is
equivalent to `publicKey params x ≠ 0` and `(x + sig.e) • sig.A = msgCommit params m`. -/
theorem verify_iff_smul_eq_msgCommit (params : Params G₁ G₂ GT q r)
    (hnd : ∀ a : G₁, params.pair a params.g₂ = 0 → a = 0)
    (x : ZMod q) (m : Fin r → ZMod q) (sig : Sig G₁ q) :
    Verify params (publicKey params x) m sig ↔
      publicKey params x ≠ 0 ∧ (x + sig.e) • sig.A = msgCommit params m := by
  rw [Verify, publicKey, ← add_smul, map_smul (params.pair _), ← LinearMap.smul_apply, ← map_smul,
    ← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
  exact and_congr_right fun _ =>
    ⟨fun h => sub_eq_zero.mp (hnd _ h),
      fun h => by simp only [h, sub_self, map_zero, LinearMap.zero_apply]⟩

/-- Nonzero-`A` consequence: whenever `pair (msgCommit params m) g₂ ≠ 0`, every verifying
signature has `sig.A ≠ 0` regardless of `pk`. -/
theorem sig_A_ne_zero_of_verify (params : Params G₁ G₂ GT q r) (pk : G₂)
    (m : Fin r → ZMod q) (sig : Sig G₁ q)
    (hne : params.pair (msgCommit params m) params.g₂ ≠ 0)
    (hver : Verify params pk m sig) :
    sig.A ≠ 0 :=
  fun hA => hne (by simpa only [hA, map_zero, LinearMap.zero_apply] using hver.2.symm)

/-- Forbidden-nonce boundary: whenever `x + sig.e = 0` and `pair (msgCommit params m) g₂ ≠ 0`,
no `sig.A : G₁` satisfies `Verify`. -/
theorem not_verify_of_add_eq_zero (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) (sig : Sig G₁ q) (hxe : x + sig.e = 0)
    (hne : params.pair (msgCommit params m) params.g₂ ≠ 0) :
    ¬ Verify params (publicKey params x) m sig :=
  fun hver => hne (by
    simpa only [publicKey, ← add_smul, hxe, zero_smul, map_zero] using hver.2.symm)

/-- Degenerate zero-`A` verification boundary: `⟨0, e⟩` satisfies `Verify` if and only if
`pk ≠ 0` and `params.pair (msgCommit params m) params.g₂ = 0` (for example, when
`msgCommit params m = 0` or the pairing degenerates), for every public key `pk` and nonce `e`. -/
theorem verify_zero_iff (params : Params G₁ G₂ GT q r) (pk : G₂)
    (m : Fin r → ZMod q) (e : ZMod q) :
    Verify params pk m ⟨0, e⟩ ↔
      pk ≠ 0 ∧ params.pair (msgCommit params m) params.g₂ = 0 := by
  rw [Verify, map_zero, LinearMap.zero_apply, eq_comm]

/-- Same-nonce collision equation: under left non-degeneracy, two valid signatures with equal
nonce `e` satisfy `(x + e) • (sig₁.A - sig₂.A) = ∑ i, (m₁ i - m₂ i) • h i`. -/
theorem smul_sub_eq_of_verify_e_eq (params : Params G₁ G₂ GT q r)
    (hnd : ∀ a : G₁, params.pair a params.g₂ = 0 → a = 0)
    (x : ZMod q) {m₁ m₂ : Fin r → ZMod q} {sig₁ sig₂ : Sig G₁ q}
    (h₁ : Verify params (publicKey params x) m₁ sig₁)
    (h₂ : Verify params (publicKey params x) m₂ sig₂)
    (he : sig₁.e = sig₂.e) :
    (x + sig₁.e) • (sig₁.A - sig₂.A) = ∑ i : Fin r, (m₁ i - m₂ i) • params.h i := by
  rw [smul_sub, ((verify_iff_smul_eq_msgCommit params hnd x m₁ sig₁).mp h₁).2, he,
    ((verify_iff_smul_eq_msgCommit params hnd x m₂ sig₂).mp h₂).2, msgCommit, msgCommit,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp only [sub_smul]

/-! ### Randomized presentations -/

/-- Randomize a BBS signature `(A, e)` on `m` by scalars `r₁`, `r₂` into
`⟨(r₁ * r₂) • A, r₁ • (r₂ • msgCommit params m) - e • ((r₁ * r₂) • A), r₂ • msgCommit params m⟩`.
-/
@[expose] def randomizeSig (params : Params G₁ G₂ GT q r) (m : Fin r → ZMod q)
    (sig : Sig G₁ q) (r₁ r₂ : ZMod q) : RandomizedSig G₁ :=
  ⟨(r₁ * r₂) • sig.A,
    r₁ • (r₂ • msgCommit params m) - sig.e • ((r₁ * r₂) • sig.A),
    r₂ • msgCommit params m⟩

/-- Verification predicate for a randomized presentation: non-identity public key `pk ≠ 0` (per
IETF CFRG BBS `KeyValidate`), non-identity presentation points `rsig.Abar ≠ 0` and
`rsig.DComm ≠ 0`, and `pair rsig.Abar pk = pair rsig.Bbar g₂`. -/
@[expose] def RandomizedVerify (params : Params G₁ G₂ GT q r) (pk : G₂)
    (rsig : RandomizedSig G₁) : Prop :=
  pk ≠ 0 ∧ rsig.Abar ≠ 0 ∧ rsig.DComm ≠ 0 ∧
    params.pair rsig.Abar pk = params.pair rsig.Bbar params.g₂

/-- Decidable `RandomizedVerify` instance exposed for `decide` tests. -/
instance instDecidableRandomizedVerify [DecidableEq G₁] [DecidableEq G₂] [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) (pk : G₂) (rsig : RandomizedSig G₁) :
    Decidable (RandomizedVerify params pk rsig) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Public commitment to the disclosed subset `D : Finset (Fin r)` of messages:
`params.g₁ + ∑ i ∈ D, m i • params.h i`. -/
@[expose] def disclosedCommit (params : Params G₁ G₂ GT q r) (D : Finset (Fin r))
    (m : Fin r → ZMod q) : G₁ :=
  params.g₁ + ∑ i ∈ D, m i • params.h i

private theorem msgCommit_splice (params : Params G₁ G₂ GT q r) (D : Finset (Fin r))
    (m mHid : Fin r → ZMod q) :
    msgCommit params (fun i => if i ∈ D then m i else mHid i) =
      disclosedCommit params D m + ∑ i ∈ Dᶜ, mHid i • params.h i := by
  rw [msgCommit,
    ← Finset.sum_add_sum_compl D (fun i => (if i ∈ D then m i else mHid i) • params.h i),
    Finset.sum_congr (s₁ := D) rfl (g := fun i => m i • params.h i)
      fun i hi => by simp only [hi, ↓reduceIte],
    Finset.sum_congr (s₁ := Dᶜ) rfl (g := fun i => mHid i • params.h i)
      fun i hi => by simp only [Finset.mem_compl.mp hi, ↓reduceIte],
    ← add_assoc, disclosedCommit]

/-- Selective-disclosure linear relation for a three-element randomized presentation
`rsig = ⟨Abar, Bbar, DComm⟩` and disclosed subset `D`:
`rsig.Bbar = r₁ • rsig.DComm - e • rsig.Abar` and
`disclosedCommit params D m = r₃ • rsig.DComm - ∑ i ∈ Dᶜ, mHid i • h i`.
Both equations are `ZMod q`-linear in the secret witness `(r₁, e, r₃, mHid)` (plugging directly
into `SigmaProtocol.linear`): `r₁ ≠ 0` and `r₃ ≠ 0` recover a valid nonzero signature
(`verify_recoverSig_of_randomized`), while `r₁ = 0` forces `x + e = 0`
(`add_eq_zero_of_presentationRelation_r₁_zero`) and `r₃ = 0` forces `msgCommit params mFull = 0`
(`msgCommit_eq_zero_of_presentationRelation_r₃_zero`). -/
@[expose] def PresentationRelation (params : Params G₁ G₂ GT q r) (D : Finset (Fin r))
    (m : Fin r → ZMod q) (rsig : RandomizedSig G₁)
    (r₁ e r₃ : ZMod q) (mHid : Fin r → ZMod q) : Prop :=
  rsig.Bbar = r₁ • rsig.DComm - e • rsig.Abar ∧
    disclosedCommit params D m =
      r₃ • rsig.DComm - ∑ i ∈ Dᶜ, mHid i • params.h i

/-- Decidable `PresentationRelation` instance exposed for `decide` tests. -/
instance instDecidablePresentationRelation [DecidableEq G₁] (params : Params G₁ G₂ GT q r)
    (D : Finset (Fin r)) (m : Fin r → ZMod q) (rsig : RandomizedSig G₁)
    (r₁ e r₃ : ZMod q) (mHid : Fin r → ZMod q) :
    Decidable (PresentationRelation params D m rsig r₁ e r₃ mHid) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Zero-`r₃` boundary for `PresentationRelation`: any witness with `r₃ = 0` forces the spliced
message commitment `msgCommit params mFull` to vanish (a nontrivial discrete-log relation among
`params.g₁` and `params.h`), ruling out signatureless `r₃ = 0` presentations whenever
`msgCommit params mFull ≠ 0`. -/
theorem msgCommit_eq_zero_of_presentationRelation_r₃_zero (params : Params G₁ G₂ GT q r)
    (D : Finset (Fin r)) (m : Fin r → ZMod q) (rsig : RandomizedSig G₁)
    {r₁ e : ZMod q} {mHid : Fin r → ZMod q}
    (hrel : PresentationRelation params D m rsig r₁ e 0 mHid) :
    msgCommit params (fun i => if i ∈ D then m i else mHid i) = 0 := by
  rw [msgCommit_splice, hrel.2, zero_smul, sub_add_cancel]

/-- Pairing identity for any randomized presentation of a valid signature `sig`:
`pair Abar pk = pair Bbar g₂`. -/
theorem pair_randomizeSig (params : Params G₁ G₂ GT q r) (pk : G₂) (m : Fin r → ZMod q)
    (sig : Sig G₁ q) (hver : Verify params pk m sig) (r₁ r₂ : ZMod q) :
    params.pair (randomizeSig params m sig r₁ r₂).Abar pk =
      params.pair (randomizeSig params m sig r₁ r₂).Bbar params.g₂ := by
  have h := congrArg ((r₁ * r₂) • ·) hver.2
  simp only [randomizeSig, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_add, mul_smul] at h ⊢
  rw [smul_comm sig.e r₁, smul_comm sig.e r₂]
  exact eq_sub_of_add_eq h

end Core

section Prime

variable {G₁ G₂ GT : Type*} {q r : ℕ} [Fact q.Prime]
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- Completeness of `signVal`: whenever `params.g₂ ≠ 0`, `x ≠ 0`, and `x + e ≠ 0`,
`signVal params x m e` verifies under `publicKey params x`. -/
theorem verify_signVal (params : Params G₁ G₂ GT q r) (hg₂ : params.g₂ ≠ 0) (x : ZMod q)
    (m : Fin r → ZMod q) (e : ZMod q) (hx : x ≠ 0) (hxe : x + e ≠ 0) :
    Verify params (publicKey params x) m (signVal params x m e) := by
  refine ⟨smul_ne_zero hx hg₂, ?_⟩
  simp only [publicKey, signVal, ← add_smul, map_smul, LinearMap.smul_apply, ← mul_smul,
    mul_inv_cancel₀ hxe, one_smul]

/-- Completeness of partial `sign`: when `params.g₂ ≠ 0`, every `some sig` output satisfies
`Verify`. -/
theorem verify_of_sign_eq_some (params : Params G₁ G₂ GT q r) (hg₂ : params.g₂ ≠ 0) (x : ZMod q)
    (m : Fin r → ZMod q) (e : ZMod q) (sig : Sig G₁ q) (hsig : sign params x m e = some sig) :
    Verify params (publicKey params x) m sig := by
  simp only [sign, Option.ite_none_left_eq_some, not_or, Option.some.injEq] at hsig
  obtain ⟨⟨hx, hxe⟩, rfl⟩ := hsig
  exact verify_signVal params hg₂ x m e hx hxe

/-- Exact characterization of valid signatures with `x + sig.e ≠ 0` under left non-degeneracy. -/
theorem verify_iff_eq_signVal (params : Params G₁ G₂ GT q r)
    (hnd : ∀ a : G₁, params.pair a params.g₂ = 0 → a = 0)
    (x : ZMod q) (m : Fin r → ZMod q) (sig : Sig G₁ q) (hxe : x + sig.e ≠ 0) :
    Verify params (publicKey params x) m sig ↔
      publicKey params x ≠ 0 ∧ sig = signVal params x m sig.e := by
  refine ⟨fun hver => ⟨hver.1, Sig.ext ?_ rfl⟩, fun ⟨hpk, h⟩ =>
    h ▸ verify_signVal params (right_ne_zero_of_smul hpk) x m sig.e
      (left_ne_zero_of_smul hpk) hxe⟩
  simpa only [signVal, ← mul_smul, inv_mul_cancel₀ hxe, one_smul] using
    congrArg ((x + sig.e)⁻¹ • ·) ((verify_iff_smul_eq_msgCommit params hnd x m sig).mp hver).2

/-- Strong-freshness message separation: under left non-degeneracy, two distinct valid
message-signature pairs sharing a nonce `e` with `x + e ≠ 0` must sign distinct messages
(`m₁ ≠ m₂`). -/
theorem msg_ne_of_verify_e_eq_of_ne (params : Params G₁ G₂ GT q r)
    (hnd : ∀ a : G₁, params.pair a params.g₂ = 0 → a = 0)
    (x : ZMod q) {m₁ m₂ : Fin r → ZMod q} {sig₁ sig₂ : Sig G₁ q}
    (h₁ : Verify params (publicKey params x) m₁ sig₁)
    (h₂ : Verify params (publicKey params x) m₂ sig₂)
    (he : sig₁.e = sig₂.e) (hxe : x + sig₁.e ≠ 0) (hne : (m₁, sig₁) ≠ (m₂, sig₂)) :
    m₁ ≠ m₂ := by
  rintro rfl
  exact hne (Prod.ext rfl (((verify_iff_eq_signVal params hnd x m₁ sig₁ hxe).mp h₁).2.trans
    (he ▸ ((verify_iff_eq_signVal params hnd x m₁ sig₂ (he ▸ hxe)).mp h₂).2.symm)))

/-- Completeness of `RandomizedVerify` for a nonzero valid signature on a message with
`msgCommit params m ≠ 0`, blinded by `r₁ ≠ 0` and `r₂ ≠ 0`. -/
theorem randomizedVerify_randomizeSig (params : Params G₁ G₂ GT q r) (pk : G₂)
    (m : Fin r → ZMod q) (sig : Sig G₁ q) (hver : Verify params pk m sig)
    (hA : sig.A ≠ 0) (hB : msgCommit params m ≠ 0) {r₁ r₂ : ZMod q}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) :
    RandomizedVerify params pk (randomizeSig params m sig r₁ r₂) :=
  ⟨hver.1, smul_ne_zero (mul_ne_zero hr₁ hr₂) hA, smul_ne_zero hr₂ hB,
    pair_randomizeSig params pk m sig hver r₁ r₂⟩

/-- Completeness of `PresentationRelation`: for any `r₁`, `r₂ ≠ 0`, and disclosed subset `D`, the
randomized presentation of `sig` satisfies both linear equations with witness
`(r₁, sig.e, r₂⁻¹, m)`. -/
theorem presentationRelation_randomizeSig (params : Params G₁ G₂ GT q r)
    (D : Finset (Fin r)) (m : Fin r → ZMod q) (sig : Sig G₁ q)
    (r₁ : ZMod q) {r₂ : ZMod q} (hr₂ : r₂ ≠ 0) :
    PresentationRelation params D m (randomizeSig params m sig r₁ r₂)
      r₁ sig.e r₂⁻¹ m := by
  refine ⟨rfl, ?_⟩
  simp only [disclosedCommit, randomizeSig, ← mul_smul, inv_mul_cancel₀ hr₂, one_smul, msgCommit,
    ← Finset.sum_add_sum_compl D (fun i => m i • params.h i), ← add_assoc, add_sub_cancel_right]

/-- Soundness / signature recovery for randomized presentations: any passing `RandomizedVerify`
triple `rsig` together with a witness `(r₁, e, r₃, mHid)` (`r₁ ≠ 0`, `r₃ ≠ 0`) satisfying
`PresentationRelation` deterministically recovers a nonzero valid BBS signature
`⟨(r₃ * r₁⁻¹) • rsig.Abar, e⟩` on a message vector agreeing with `m` on all disclosed indices
`D`. -/
theorem verify_recoverSig_of_randomized (params : Params G₁ G₂ GT q r) (pk : G₂)
    (D : Finset (Fin r)) (m : Fin r → ZMod q) (rsig : RandomizedSig G₁)
    {r₁ e r₃ : ZMod q} {mHid : Fin r → ZMod q}
    (hver : RandomizedVerify params pk rsig) (hr₁ : r₁ ≠ 0) (hr₃ : r₃ ≠ 0)
    (hrel : PresentationRelation params D m rsig r₁ e r₃ mHid) :
    let mFull : Fin r → ZMod q := fun i => if i ∈ D then m i else mHid i
    let sigRec : Sig G₁ q := ⟨(r₃ * r₁⁻¹) • rsig.Abar, e⟩
    sigRec.A ≠ 0 ∧ Verify params pk mFull sigRec ∧ ∀ i ∈ D, mFull i = m i := by
  intro mFull sigRec
  obtain ⟨hpk, hAbar, _, hpair⟩ := hver
  have hBbar : rsig.Bbar + e • rsig.Abar = r₁ • rsig.DComm := (eq_add_of_sub_eq hrel.1.symm).symm
  have hcommit : msgCommit params mFull = (r₃ * r₁⁻¹) • (rsig.Bbar + e • rsig.Abar) := by
    rw [msgCommit_splice, hrel.2, sub_add_cancel, hBbar, ← mul_smul,
      mul_assoc, inv_mul_cancel₀ hr₁, mul_one]
  refine ⟨smul_ne_zero (mul_ne_zero hr₃ (inv_ne_zero hr₁)) hAbar, ⟨hpk, ?_⟩,
    fun i hi => by simp only [mFull, hi, ↓reduceIte]⟩
  simp only [hcommit, sigRec, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hpair,
    smul_add, smul_comm e (r₃ * r₁⁻¹)]

/-- Zero-`r₁` boundary for `PresentationRelation`: under left non-degeneracy, any passing
`RandomizedVerify` triple under `publicKey params x` and witness with `r₁ = 0` forces `x + e = 0`
(recovering the signing secret key `x = -e`). -/
theorem add_eq_zero_of_presentationRelation_r₁_zero (params : Params G₁ G₂ GT q r)
    (hnd : ∀ a : G₁, params.pair a params.g₂ = 0 → a = 0)
    (x : ZMod q) (D : Finset (Fin r)) (m : Fin r → ZMod q) (rsig : RandomizedSig G₁)
    {e r₃ : ZMod q} {mHid : Fin r → ZMod q}
    (hver : RandomizedVerify params (publicKey params x) rsig)
    (hrel : PresentationRelation params D m rsig 0 e r₃ mHid) :
    x + e = 0 := by
  obtain ⟨_, hAbar, _, hpair⟩ := hver
  have hBbar : rsig.Bbar = -(e • rsig.Abar) := by
    simpa only [zero_smul, zero_sub] using hrel.1
  have hzero : params.pair ((x + e) • rsig.Abar) params.g₂ = 0 := by
    rw [add_smul, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      ← map_smul (params.pair rsig.Abar), ← publicKey, hpair, hBbar,
      ← LinearMap.add_apply, ← map_add, neg_add_cancel, map_zero, LinearMap.zero_apply]
  exact (smul_eq_zero.mp (hnd _ hzero)).resolve_right hAbar

/-- Extraction soundness trichotomy for `PresentationRelation` without nonzero scalar side
conditions: under left non-degeneracy, any passing `RandomizedVerify` triple and witness
`(r₁, e, r₃, mHid)` (such as one extracted from `SigmaProtocol.linear`) either deterministically
recovers the valid nonzero BBS signature `⟨(r₃ * r₁⁻¹) • rsig.Abar, e⟩` on `mFull` agreeing with
`m` on `D`, recovers the secret key (`x + e = 0`), or exhibits a zero message commitment
(`msgCommit params mFull = 0`). -/
theorem verify_recoverSig_or_break_of_randomized (params : Params G₁ G₂ GT q r)
    (hnd : ∀ a : G₁, params.pair a params.g₂ = 0 → a = 0)
    (x : ZMod q) (D : Finset (Fin r)) (m : Fin r → ZMod q) (rsig : RandomizedSig G₁)
    {r₁ e r₃ : ZMod q} {mHid : Fin r → ZMod q}
    (hver : RandomizedVerify params (publicKey params x) rsig)
    (hrel : PresentationRelation params D m rsig r₁ e r₃ mHid) :
    let mFull : Fin r → ZMod q := fun i => if i ∈ D then m i else mHid i
    let sigRec : Sig G₁ q := ⟨(r₃ * r₁⁻¹) • rsig.Abar, e⟩
    (sigRec.A ≠ 0 ∧ Verify params (publicKey params x) mFull sigRec ∧ ∀ i ∈ D, mFull i = m i) ∨
      x + e = 0 ∨ msgCommit params mFull = 0 := by
  intro mFull sigRec
  by_cases hr₁ : r₁ = 0
  · exact Or.inr (Or.inl (add_eq_zero_of_presentationRelation_r₁_zero params hnd x D m rsig
      hver (hr₁ ▸ hrel)))
  · by_cases hr₃ : r₃ = 0
    · exact Or.inr (Or.inr (msgCommit_eq_zero_of_presentationRelation_r₃_zero params D m rsig
        (hr₃ ▸ hrel)))
    · exact Or.inl (verify_recoverSig_of_randomized params (publicKey params x) D m rsig
        hver hr₁ hr₃ hrel)

/-- Exact `PMF` law of a uniformly blinded three-element presentation: when `G₁` is generated by
`params.g₁`, the pairing is left-nondegenerate, and `sig` is a valid signature on a message with
`msgCommit params m ≠ 0` under `publicKey params x`, randomizing `sig` by uniform
`(r₁, r₂) ←$ (ZMod q)ˣ × (ZMod q)ˣ` produces the canonical law
`(u₁, u₂) ↦ ⟨u₁ • g₁, x • (u₁ • g₁), u₂ • g₁⟩`, independent of both `m` and `sig`. -/
theorem map_randomizeSig_eq (params : Params G₁ G₂ GT q r)
    (hnd : ∀ a : G₁, params.pair a params.g₂ = 0 → a = 0)
    (hgen : ∀ a : G₁, ∃ u : ZMod q, a = u • params.g₁)
    (x : ZMod q) (m : Fin r → ZMod q) {sig : Sig G₁ q}
    (hver : Verify params (publicKey params x) m sig)
    (hB : msgCommit params m ≠ 0) :
    (PMF.uniformOfFintype ((ZMod q)ˣ × (ZMod q)ˣ)).map
        (fun p : (ZMod q)ˣ × (ZMod q)ˣ =>
          randomizeSig params m sig (p.1 : ZMod q) (p.2 : ZMod q)) =
      (PMF.uniformOfFintype ((ZMod q)ˣ × (ZMod q)ˣ)).map
        (fun u : (ZMod q)ˣ × (ZMod q)ˣ =>
          RandomizedSig.mk ((u.1 : ZMod q) • params.g₁)
            (x • ((u.1 : ZMod q) • params.g₁)) ((u.2 : ZMod q) • params.g₁)) := by
  have hA : sig.A ≠ 0 := sig_A_ne_zero_of_verify params _ m sig (fun h0 => hB (hnd _ h0)) hver
  obtain ⟨uA, huA⟩ := hgen sig.A
  have huAne : uA ≠ 0 := fun h0 => hA (by rw [huA, h0, zero_smul])
  obtain ⟨uB, huB⟩ := hgen (msgCommit params m)
  have huBne : uB ≠ 0 := fun h0 => hB (by rw [huB, h0, zero_smul])
  let e : (ZMod q)ˣ × (ZMod q)ˣ ≃ (ZMod q)ˣ × (ZMod q)ˣ :=
    { toFun := fun p => (p.1 * p.2 * Units.mk0 uA huAne, p.2 * Units.mk0 uB huBne)
      invFun := fun u =>
        (u.1 * (Units.mk0 uA huAne)⁻¹ * (u.2 * (Units.mk0 uB huBne)⁻¹)⁻¹,
          u.2 * (Units.mk0 uB huBne)⁻¹)
      left_inv := fun ⟨r₁, r₂⟩ => Prod.ext (by simp only [mul_inv_cancel_right])
        (mul_inv_cancel_right r₂ _)
      right_inv := fun ⟨v₁, v₂⟩ => Prod.ext (by simp only [inv_mul_cancel_right])
        (inv_mul_cancel_right v₂ _) }
  relabel_uniform e with p
  have hA' : ((p.1 : ZMod q) * (p.2 : ZMod q)) • sig.A =
      ((p.1 * p.2 * Units.mk0 uA huAne : (ZMod q)ˣ) : ZMod q) • params.g₁ := by
    rw [huA, Units.val_mul, Units.val_mul, Units.val_mk0, ← mul_smul]
  have hD' : (p.2 : ZMod q) • msgCommit params m =
      ((p.2 * Units.mk0 uB huBne : (ZMod q)ˣ) : ZMod q) • params.g₁ := by
    rw [huB, Units.val_mul, Units.val_mk0, ← mul_smul]
  refine RandomizedSig.ext hA' ?_ hD'
  dsimp only [randomizeSig, e, Equiv.coe_fn_mk]
  rw [← hA', ← ((verify_iff_smul_eq_msgCommit params hnd x m sig).mp hver).2,
    ← mul_smul, add_smul, smul_add, smul_comm sig.e, add_sub_cancel_right, smul_comm]

/-- Message-independent presentation unlinkability: any two valid signatures `sig₁`, `sig₂` on
messages with nonzero commitments under `publicKey params x` (even on different message vectors
`m₁`, `m₂`) induce identical three-element presentation distributions after uniform nonzero
blinding. -/
theorem map_randomizeSig_eq_map_randomizeSig (params : Params G₁ G₂ GT q r)
    (hnd : ∀ a : G₁, params.pair a params.g₂ = 0 → a = 0)
    (hgen : ∀ a : G₁, ∃ u : ZMod q, a = u • params.g₁)
    (x : ZMod q) {m₁ m₂ : Fin r → ZMod q} {sig₁ sig₂ : Sig G₁ q}
    (h₁ : Verify params (publicKey params x) m₁ sig₁) (hB₁ : msgCommit params m₁ ≠ 0)
    (h₂ : Verify params (publicKey params x) m₂ sig₂) (hB₂ : msgCommit params m₂ ≠ 0) :
    (PMF.uniformOfFintype ((ZMod q)ˣ × (ZMod q)ˣ)).map
        (fun p : (ZMod q)ˣ × (ZMod q)ˣ =>
          randomizeSig params m₁ sig₁ (p.1 : ZMod q) (p.2 : ZMod q)) =
      (PMF.uniformOfFintype ((ZMod q)ˣ × (ZMod q)ˣ)).map
        (fun p : (ZMod q)ˣ × (ZMod q)ˣ =>
          randomizeSig params m₂ sig₂ (p.1 : ZMod q) (p.2 : ZMod q)) := by
  rw [map_randomizeSig_eq params hnd hgen x m₁ h₁ hB₁,
    map_randomizeSig_eq params hnd hgen x m₂ h₂ hB₂]

end Prime

section Scheme

variable {G₁ G₂ GT : Type} {q r : ℕ} [Fact q.Prime]
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- Probabilistic BBS signing sampling a uniform nonzero denominator `t ←$ (ZMod q)ˣ` and setting
`e = t - x` (equivalently uniform `e : ZMod q` with `x + e ≠ 0`). -/
@[expose] noncomputable def signProb (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) : ProbComp (Sig G₁ q) := do
  let t ← ProbComp.uniform (ZMod q)ˣ
  return signVal params x m ((t : ZMod q) - x)

private theorem eval_signProb_eq_map (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) :
    ProbComp.eval (signProb params x m) =
      ((PMF.uniformOfFintype (ZMod q)ˣ).map fun t : (ZMod q)ˣ => (t : ZMod q) - x).map
        (signVal params x m) := by
  simp only [signProb, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.map_comp, Function.comp_def]
  exact PMF.bind_pure_comp _ _

/-- Support characterization for `signProb`: `sig` lies in the support iff `x + sig.e ≠ 0` and
`sig = signVal params x m sig.e`. -/
theorem mem_support_signProb_iff (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) (sig : Sig G₁ q) :
    sig ∈ (ProbComp.eval (signProb params x m)).support ↔
      x + sig.e ≠ 0 ∧ sig = signVal params x m sig.e := by
  simp only [signProb, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_uniformOfFintype, true_and,
    PMF.mem_support_pure_iff]
  exact ⟨fun ⟨t, ht⟩ => ht ▸ ⟨by simpa only [signVal, add_sub_cancel] using t.ne_zero, rfl⟩,
    fun ⟨hxe, hs⟩ =>
      ⟨Units.mk0 (x + sig.e) hxe, by simpa only [Units.val_mk0, add_sub_cancel_left] using hs⟩⟩

/-- Every valid signature `signVal params x m e` with `x + e ≠ 0` has exact probability
`(q - 1 : ℝ≥0∞)⁻¹` under `signProb`. -/
theorem eval_signProb_apply_signVal (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) (e : ZMod q) (hxe : x + e ≠ 0) :
    ProbComp.eval (signProb params x m) (signVal params x m e) =
      ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [eval_signProb_eq_map, PMF.map_comp,
    Probability.PMF.map_apply_eq_of_unique _ (a₀ := Units.mk0 (x + e) hxe)
      (by simp [signVal]) fun t _ h =>
        Units.ext (by
          simpa only [Function.comp_apply, signVal, Units.val_mk0, add_sub_cancel] using
            congrArg (x + Sig.e ·) h)]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_units, ZMod.card]

/-- Every signature in the support of `signProb` under `params.g₂ ≠ 0` and `x ≠ 0` passes
`Verify`. -/
theorem verify_of_mem_support_signProb (params : Params G₁ G₂ GT q r) (hg₂ : params.g₂ ≠ 0)
    (x : ZMod q) (hx : x ≠ 0) (m : Fin r → ZMod q) {sig : Sig G₁ q}
    (hsig : sig ∈ (ProbComp.eval (signProb params x m)).support) :
    Verify params (publicKey params x) m sig :=
  let ⟨hxe, hEq⟩ := (mem_support_signProb_iff params x m sig).mp hsig
  hEq ▸ verify_signVal params hg₂ x m sig.e hx hxe

/-- Valid-nonce hitting bound: the probability that `signProb` draws a nonce in
`B : Finset (ZMod q)` is at most `|B| / (q - 1)`. -/
theorem toOuterMeasure_signProb_e_mem_le (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) (B : Finset (ZMod q)) :
    (ProbComp.eval (signProb params x m)).toOuterMeasure {sig | sig.e ∈ B} ≤
      (B.card : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [eval_signProb_eq_map, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  change (PMF.uniformOfFintype (ZMod q)ˣ).toOuterMeasure {t | (t : ZMod q) - x ∈ B} ≤ _
  rw [PMF.toOuterMeasure_uniformOfFintype, Fintype.card_units, ZMod.card]
  gcongr
  exact Finset.card_le_card_of_injOn (fun t : (ZMod q)ˣ => (t : ZMod q) - x)
    (fun _ ht => (Finset.mem_filter.mp ht).2) fun _ _ _ _ h => Units.ext (sub_left_inj.mp h)

/-- `signProb` is within statistical distance `q⁻¹` of signing with a uniform nonce `e : ZMod q`. -/
theorem closeTo_signProb_uniform (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) :
    Probability.CloseTo (ProbComp.eval (signProb params x m))
      ((PMF.uniformOfFintype (ZMod q)).map (signVal params x m))
      ((q : ℝ≥0∞)⁻¹) := by
  rw [eval_signProb_eq_map]
  refine ((Probability.CloseTo.of_le_off_event ({-x} : Set (ZMod q)) fun e he => ?_).symm.mono
    (by rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card])).map _
  rw [Probability.PMF.map_apply_eq_of_unique _
      (a₀ := Units.mk0 (x + e) fun h0 => he (add_eq_zero_iff_eq_neg'.mp h0)) (by simp)
      fun t _ h => Units.ext (by simp [← h]),
    PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_units, ZMod.card]
  exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (Nat.sub_le q 1))

/-- Fixed-group BBS key generation drawing a uniform nonzero secret scalar `x ←$ (ZMod q)ˣ` and
returning `(publicKey params x, x)`. -/
@[expose] noncomputable def keyGenProb (params : Params G₁ G₂ GT q r) :
    ProbComp (G₂ × ZMod q) := do
  let x ← ProbComp.uniform (ZMod q)ˣ
  return (publicKey params (x : ZMod q), (x : ZMod q))

/-- Exact `PMF` law of `keyGenProb`: uniform over `(publicKey params x, x)` for nonzero secret
scalars `x : (ZMod q)ˣ`. -/
theorem eval_keyGenProb (params : Params G₁ G₂ GT q r) :
    ProbComp.eval (keyGenProb params) =
      (PMF.uniformOfFintype (ZMod q)ˣ).map
        (fun u : (ZMod q)ˣ => (publicKey params (u : ZMod q), (u : ZMod q))) := by
  simp only [keyGenProb, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  exact PMF.bind_pure_comp _ _

/-- Support characterization for `keyGenProb`: `(pk, x)` lies in the support iff `x ≠ 0` and
`pk = publicKey params x`. -/
theorem mem_support_keyGenProb_iff (params : Params G₁ G₂ GT q r) (pk : G₂) (x : ZMod q) :
    (pk, x) ∈ (ProbComp.eval (keyGenProb params)).support ↔
      x ≠ 0 ∧ pk = publicKey params x := by
  simp only [eval_keyGenProb, PMF.mem_support_map_iff, PMF.mem_support_uniformOfFintype, true_and,
    Prod.mk.injEq]
  exact ⟨fun ⟨u, hpk, hx⟩ => ⟨hx ▸ u.ne_zero, (hx ▸ hpk).symm⟩,
    fun ⟨hx, hpk⟩ => ⟨Units.mk0 x hx, by simpa only [Units.val_mk0] using hpk.symm,
      Units.val_mk0 hx⟩⟩

/-- Fixed-group BBS signature scheme packaged as a `Signature.Scheme`. -/
@[expose] noncomputable def scheme [DecidableEq G₂] [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) :
    Signature.Scheme G₂ (ZMod q) (Fin r → ZMod q) (Sig G₁ q) where
  keyGen := keyGenProb params
  sign := signProb params
  verify := fun pk m sig => decide (Verify params pk m sig)

/-- Correctness of the fixed-group BBS `Signature.Scheme` under a non-identity `G₂` generator
`params.g₂ ≠ 0`. -/
theorem scheme_correct [DecidableEq G₂] [DecidableEq GT] (params : Params G₁ G₂ GT q r)
    (hg₂ : params.g₂ ≠ 0) :
    (scheme params).Correct := by
  rintro ⟨pk, x⟩ hkeys m sig hsig
  obtain ⟨hx, rfl⟩ := (mem_support_keyGenProb_iff params pk x).mp hkeys
  exact decide_eq_true (verify_of_mem_support_signProb params hg₂ x hx m hsig)

end Scheme

end Cslib.Crypto.BBSSig
