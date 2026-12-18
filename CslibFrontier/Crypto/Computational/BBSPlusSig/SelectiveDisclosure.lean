/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BBSPlusSig
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
import CslibFrontier.Probability.Uniform.ZModSMul
import CslibFrontier.Tactic.SuppCases

/-!
# BBS+ selective disclosure and zero-knowledge proof of signature possession

Algebraic and exact-`PMF` interactive Sigma protocol for selective disclosure and proof of
possession of a BBS+ signature (`Cslib.Crypto.BBSPlusSig`, after Boneh–Boyen–Shacham, CRYPTO 2004,
and Au–Susilo–Mu, SCN 2006) over fixed additive `ZMod q`-modules `G₁`, `G₂`, `GT` with a
`ZMod q`-bilinear pairing.

## Overview

Given public parameters `params : BBSPlusSig.Params G₁ G₂ GT q r`, an issuer public key `pk : G₂`,
and a subset `D : Finset (Fin r)` of disclosed attribute indices with disclosed values
`disclosed : ↥D → ZMod q`, a prover holding a valid BBS+ signature `sig = ⟨A, e, s⟩` on a full
message vector `m : Fin r → ZMod q` agreeing with `disclosed` on `D` proves possession of
`(sig, m)` without revealing `(A, e, s)` or the hidden attributes `m i` (`i ∉ D`):

1. **Additive signature blinding**: sample `r₂ ← ZMod q` uniformly, set `blindedA = A + r₂ • h₀`
   and `s' = s + r₂ * e`. Because `BBSPlusSig.Verify` carries an unconstrained blinding scalar
   `s • h₀`, shifting `s` to `s'` absorbs the cross term `r₂ * e` directly into a single linear
   pairing equation in `GT`:
   ```
   (-e) • pair blindedA g₂ + r₂ • pair h₀ pk + s' • pair h₀ g₂ +
     ∑ i ∈ Dᶜ, m i • pair (h i) g₂
     = pair blindedA pk - pair (g₀ + ∑ i ∈ D, disclosed i • h i) g₂.
   ```
2. **Sigma-protocol wrapper**: packaging `blindedA` together with the first-move commitment `t : GT`
   of `SigmaProtocol.linear` yields a `SigmaProtocol` (`sigmaProtocol`) for the exact
   selective-disclosure relation `Rel params D` on statement `(pk, disclosed)` and witness
   `(sig, m)`.
3. **Core properties**:
   * **Exact algebraic equivalence** (`linearMap_eq_target_iff`): a response vector satisfies the
     `GT` linear equation if and only if the reconstructed signature
     `⟨blindedA - r₂ • h₀, e, s' - r₂ * e⟩` satisfies `BBSPlusSig.Verify` on `assembleMsg`.
   * **Completeness** (`sigmaProtocol_complete`): every honest transcript accepts (for any
     `[NeZero q]`).
   * **Special soundness** (`sigmaProtocol_specialSoundness`): for prime `q`, `extract` recovers an
     exact `(sig, m)` satisfying `Rel params D` from any two accepting conversations sharing
     `(blindedA, t)` with distinct challenges, without non-degeneracy or `blindedA ≠ 0` side
     conditions.
   * **Full-presentation special HVZK and unlinkability** (`sigmaProtocol_specialHVZK`): when `q` is
     prime, `Fintype.card G₁ = q`, and `params.h₀ ≠ 0`, the witness-free simulator `simulate`
     (sampling `blindedA ← G₁` uniformly and invoking `SigmaProtocol.linearSimulate`) reproduces the
     exact honest transcript law at every challenge without using the issuer's secret key. Via
     `SigmaProtocol.SpecialHVZK.transcript_eq_of_rel` and
     `SigmaProtocol.SpecialHVZK.conversation_eq`, any two valid `(sig, m)` pairs sharing
     `(pk, disclosed)` induce identical presentation distributions.
   * **Commitment unpredictability** (`sigmaProtocol_unpredictableCommitments`): for prime `q` and
     `params.h₀ ≠ 0`, every commitment `(blindedA, t)` has probability at most `q⁻¹`, directly
     meeting the precondition of `SigmaProtocol.FiatShamirNIZK`.
   * **Blinded-issuance bridge** (`rel_unblind_blindSignVal`): unblinding a committed-issuance
     signature (`BBSPlusSig.blindSignVal` / `BBSPlusSig.unblind`) satisfies `Rel params D` for every
     disclosed subset `D`.

## Scope

* Boneh–Boyen–Shacham (CRYPTO 2004) and Au–Susilo–Mu (SCN 2006) are cited in plain prose without
  proceedings page or theorem locators, matching `Cslib.Crypto.BBSPlusSig`.
* Au–Susilo–Mu (SCN 2006) blind `A` using auxiliary commitment generators and prove the quadratic
  product relation `δ = r₂ * e` explicitly; this module formalizes the single-base `h₀`-additive
  blinding variant over the existing `BBSPlusSig.Params` structure, where `s' = s + r₂ * e` absorbs
  `r₂ * e` without extra generators.
* This module covers the algebraic and exact-`PMF` interactive Sigma protocol over fixed additive
  `ZMod q`-modules. Word-level encodings, uniform strict-PPT / polynomial-time efficiency
  certificates (`EfficientSpecialSoundness`, `EfficientSpecialHVZK`, rewinding `ProofOfKnowledge`
  over `DecodablePairingGroupFamily`), and computational `q`-SDH unforgeability are outside the
  scope of this module.

## Main definitions

* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.Statement`,
  `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.Witness`,
  `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.Commitment`,
  `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.Response`: statement, witness, commitment, and
  response structures for BBS+ selective disclosure.
* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.assembleMsg`,
  `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.Rel`: full-message reconstruction and exact
  selective-disclosure relation.
* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.disclosedCommit`,
  `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.linearMap`,
  `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.target`,
  `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.witnessToResponse`: `GT` linear-relation interface.
* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.sigmaProtocol`,
  `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.extract`,
  `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.simulate`: Sigma protocol, special-soundness
  extractor, and witness-free special-HVZK simulator.

## Main results

* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.linearMap_eq_target_iff`: exact equivalence between
  the `GT` linear equation and `BBSPlusSig.Verify` on the reconstructed signature and message.
* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.sigmaProtocol_complete`: completeness for arbitrary
  `[NeZero q]`.
* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.sigmaProtocol_specialSoundness`: exact special
  soundness for prime `q`.
* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.sigmaProtocol_specialHVZK`: full-presentation
  special HVZK (and hence exact presentation unlinkability) for prime `q`, `|G₁| = q`, and
  `params.h₀ ≠ 0`.
* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.sigmaProtocol_unpredictableCommitments`:
  `q⁻¹`-unpredictable commitments for prime `q` and `params.h₀ ≠ 0`.
* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.rel_unblind_blindSignVal`: end-to-end blinded
  issuance to selective disclosure compatibility.
-/

public section

namespace Cslib.Crypto.BBSPlusSig.SelectiveDisclosure

open Cslib.Crypto.BBSPlusSig Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### Data structures and message assembly -/

/-- Public statement for BBS+ selective disclosure on disclosed attribute subset `D`: issuer public
key `pk` and the disclosed attribute values on `D`. -/
@[ext] structure Statement (G₂ : Type) (q : ℕ) {r : ℕ} (D : Finset (Fin r)) where
  /-- Issuer public key `pk`. -/
  pk : G₂
  /-- Disclosed attribute values for indices in `D`. -/
  disclosed : ↥D → ZMod q

/-- Computable decidable equality on `Statement`. -/
instance instDecidableEqStatement {G₂ : Type} {q r : ℕ} {D : Finset (Fin r)}
    [DecidableEq G₂] : DecidableEq (Statement G₂ q D) :=
  fun s₁ s₂ =>
    if hp : s₁.pk = s₂.pk then
      if hd : s₁.disclosed = s₂.disclosed then
        isTrue (Statement.ext hp hd)
      else isFalse fun h => hd (congrArg Statement.disclosed h)
    else isFalse fun h => hp (congrArg Statement.pk h)

/-- Prover witness for BBS+ selective disclosure: a BBS+ signature and the full message vector. -/
@[ext] structure Witness (G₁ : Type) (q r : ℕ) where
  /-- BBS+ signature `(A, e, s)`. -/
  sig : Sig G₁ q
  /-- Full `r`-attribute message vector. -/
  messages : Fin r → ZMod q

/-- Computable decidable equality on `Witness`. -/
instance instDecidableEqWitness {G₁ : Type} {q r : ℕ}
    [DecidableEq G₁] : DecidableEq (Witness G₁ q r) :=
  fun w₁ w₂ =>
    if hs : w₁.sig = w₂.sig then
      if hm : w₁.messages = w₂.messages then
        isTrue (Witness.ext hs hm)
      else isFalse fun h => hm (congrArg Witness.messages h)
    else isFalse fun h => hs (congrArg Witness.sig h)

/-- First-move commitment `(blindedA, comm)` of the selective-disclosure Sigma protocol. -/
@[ext] structure Commitment (G₁ GT : Type) where
  /-- Additively blinded signature element `A' = A + r₂ • h₀`. -/
  blindedA : G₁
  /-- First-move `GT` linear-relation commitment `t = linearMap blindedA ρ`. -/
  comm : GT

/-- Computable decidable equality on `Commitment`. -/
instance instDecidableEqCommitment {G₁ GT : Type}
    [DecidableEq G₁] [DecidableEq GT] : DecidableEq (Commitment G₁ GT) :=
  fun c₁ c₂ =>
    if ha : c₁.blindedA = c₂.blindedA then
      if hc : c₁.comm = c₂.comm then
        isTrue (Commitment.ext ha hc)
      else isFalse fun h => hc (congrArg Commitment.comm h)
    else isFalse fun h => ha (congrArg Commitment.blindedA h)

/-- Witness/response scalar vector `(e, r₂, s', hidden)` in `ZMod q` for the `GT` linear relation,
carrying the signature nonce `e`, blinding scalar `r₂`, shifted scalar `s' = s + r₂ * e`, and
hidden attributes on `Dᶜ`. -/
@[ext] structure Response (q : ℕ) {r : ℕ} (D : Finset (Fin r)) where
  /-- Nonce scalar `e`. -/
  e : ZMod q
  /-- Additive blinding scalar `r₂`. -/
  r₂ : ZMod q
  /-- Shifted blinding scalar `s' = s + r₂ * e`. -/
  s' : ZMod q
  /-- Hidden message attributes on indices `i ∈ Dᶜ`. -/
  hidden : ↥Dᶜ → ZMod q

namespace Response

variable {q r : ℕ} {D : Finset (Fin r)}

/-- Computable decidable equality on `Response`. -/
instance instDecidableEq : DecidableEq (Response q D) :=
  fun u v =>
    if he : u.e = v.e then
      if hr : u.r₂ = v.r₂ then
        if hs : u.s' = v.s' then
          if hh : u.hidden = v.hidden then
            isTrue (Response.ext he hr hs hh)
          else isFalse fun h => hh (congrArg Response.hidden h)
        else isFalse fun h => hs (congrArg Response.s' h)
      else isFalse fun h => hr (congrArg Response.r₂ h)
    else isFalse fun h => he (congrArg Response.e h)

instance instZero : Zero (Response q D) :=
  ⟨⟨0, 0, 0, 0⟩⟩

instance instAdd : Add (Response q D) :=
  ⟨fun u v => ⟨u.e + v.e, u.r₂ + v.r₂, u.s' + v.s', u.hidden + v.hidden⟩⟩

instance instNeg : Neg (Response q D) :=
  ⟨fun u => ⟨-u.e, -u.r₂, -u.s', -u.hidden⟩⟩

instance instSub : Sub (Response q D) :=
  ⟨fun u v => ⟨u.e - v.e, u.r₂ - v.r₂, u.s' - v.s', u.hidden - v.hidden⟩⟩

instance instSMul : SMul (ZMod q) (Response q D) :=
  ⟨fun a u => ⟨a * u.e, a * u.r₂, a * u.s', a • u.hidden⟩⟩

@[simp] theorem zero_e : (0 : Response q D).e = 0 := rfl
@[simp] theorem zero_r₂ : (0 : Response q D).r₂ = 0 := rfl
@[simp] theorem zero_s' : (0 : Response q D).s' = 0 := rfl
@[simp] theorem zero_hidden : (0 : Response q D).hidden = 0 := rfl

@[simp] theorem add_e (u v : Response q D) : (u + v).e = u.e + v.e := rfl
@[simp] theorem add_r₂ (u v : Response q D) : (u + v).r₂ = u.r₂ + v.r₂ := rfl
@[simp] theorem add_s' (u v : Response q D) : (u + v).s' = u.s' + v.s' := rfl
@[simp] theorem add_hidden (u v : Response q D) : (u + v).hidden = u.hidden + v.hidden := rfl

@[simp] theorem neg_e (u : Response q D) : (-u).e = -u.e := rfl
@[simp] theorem neg_r₂ (u : Response q D) : (-u).r₂ = -u.r₂ := rfl
@[simp] theorem neg_s' (u : Response q D) : (-u).s' = -u.s' := rfl
@[simp] theorem neg_hidden (u : Response q D) : (-u).hidden = -u.hidden := rfl

@[simp] theorem sub_e (u v : Response q D) : (u - v).e = u.e - v.e := rfl
@[simp] theorem sub_r₂ (u v : Response q D) : (u - v).r₂ = u.r₂ - v.r₂ := rfl
@[simp] theorem sub_s' (u v : Response q D) : (u - v).s' = u.s' - v.s' := rfl
@[simp] theorem sub_hidden (u v : Response q D) : (u - v).hidden = u.hidden - v.hidden := rfl

@[simp] theorem smul_e (a : ZMod q) (u : Response q D) : (a • u).e = a * u.e := rfl
@[simp] theorem smul_r₂ (a : ZMod q) (u : Response q D) : (a • u).r₂ = a * u.r₂ := rfl
@[simp] theorem smul_s' (a : ZMod q) (u : Response q D) : (a • u).s' = a * u.s' := rfl
@[simp] theorem smul_hidden (a : ZMod q) (u : Response q D) :
    (a • u).hidden = a • u.hidden := rfl

instance instAddCommGroup : AddCommGroup (Response q D) where
  add_assoc u v w := by
    ext <;> simp [add_assoc]
  zero_add u := by
    ext <;> simp
  add_zero u := by
    ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by
    ext <;> simp
  sub_eq_add_neg u v := by
    ext <;> simp [sub_eq_add_neg]
  add_comm u v := by
    ext <;> simp [add_comm]

instance instModule : Module (ZMod q) (Response q D) where
  one_smul u := by
    ext <;> simp
  mul_smul a b u := by
    ext <;> simp [mul_assoc]
  smul_zero a := by
    ext <;> simp
  smul_add a u v := by
    ext <;> simp [mul_add]
  add_smul a b u := by
    ext <;> simp [add_mul]
  zero_smul u := by
    ext <;> simp

/-- Equivalence between `Response q D` and its underlying scalar tuple, used to derive `Fintype`. -/
@[expose] def equivTuple (q : ℕ) {r : ℕ} (D : Finset (Fin r)) :
    Response q D ≃ ZMod q × ZMod q × ZMod q × (↥Dᶜ → ZMod q) where
  toFun u := (u.e, u.r₂, u.s', u.hidden)
  invFun t :=
    let (e, r₂, s', hidden) := t
    ⟨e, r₂, s', hidden⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

instance instFintype [NeZero q] : Fintype (Response q D) :=
  Fintype.ofEquiv _ (equivTuple q D).symm

@[expose] instance instNonempty : Nonempty (Response q D) :=
  ⟨0⟩

end Response

/-- Reconstruct a full `r`-attribute message vector from disclosed attributes on `D` and hidden
attributes on `Dᶜ`. -/
@[expose] def assembleMsg {q r : ℕ} (D : Finset (Fin r))
    (disclosed : ↥D → ZMod q) (hidden : ↥Dᶜ → ZMod q) (i : Fin r) : ZMod q :=
  if h : i ∈ D then disclosed ⟨i, h⟩ else hidden ⟨i, Finset.mem_compl.mpr h⟩

@[simp] theorem assembleMsg_of_mem {q r : ℕ} {D : Finset (Fin r)}
    {disclosed : ↥D → ZMod q} {hidden : ↥Dᶜ → ZMod q} {i : Fin r} (hi : i ∈ D) :
    assembleMsg D disclosed hidden i = disclosed ⟨i, hi⟩ := by
  simp [assembleMsg, hi]

@[simp] theorem assembleMsg_of_not_mem {q r : ℕ} {D : Finset (Fin r)}
    {disclosed : ↥D → ZMod q} {hidden : ↥Dᶜ → ZMod q} {i : Fin r} (hi : i ∉ D) :
    assembleMsg D disclosed hidden i = hidden ⟨i, Finset.mem_compl.mpr hi⟩ := by
  simp [assembleMsg, hi]

private theorem assembleMsg_eq_of_disclosed {q r : ℕ} (D : Finset (Fin r))
    (disclosed : ↥D → ZMod q) (m : Fin r → ZMod q) (hm : ∀ i : ↥D, m i.val = disclosed i) :
    assembleMsg D disclosed (fun i : ↥Dᶜ => m i.val) = m := by
  funext i
  by_cases hi : i ∈ D
  · rw [assembleMsg_of_mem hi, hm ⟨i, hi⟩]
  · rw [assembleMsg_of_not_mem hi]

/-! ### Selective-disclosure relation and `GT` linear equation -/

section Algebraic

variable {G₁ G₂ GT : Type} {q r : ℕ}
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- Exact BBS+ selective-disclosure relation: `w.sig` verifies on `w.messages` under `stmt.pk`,
and `w.messages` agrees with `stmt.disclosed` on every disclosed index `i ∈ D`. -/
@[expose] def Rel (params : Params G₁ G₂ GT q r) (D : Finset (Fin r))
    (w : Witness G₁ q r) (stmt : Statement G₂ q D) : Prop :=
  Verify params stmt.pk w.messages w.sig ∧ ∀ i : ↥D, w.messages i.val = stmt.disclosed i

/-- Decidable `Rel` instance exposed for `decide` witnesses. -/
instance instDecidableRel [DecidableEq GT] (params : Params G₁ G₂ GT q r)
    (D : Finset (Fin r)) (w : Witness G₁ q r) (stmt : Statement G₂ q D) :
    Decidable (Rel params D w stmt) :=
  inferInstanceAs (Decidable
    (Verify params stmt.pk w.messages w.sig ∧ ∀ i : ↥D, w.messages i.val = stmt.disclosed i))

/-- Public contribution of `g₀` and the disclosed attributes `i ∈ D` to `msgCommit`. -/
@[expose] def disclosedCommit (params : Params G₁ G₂ GT q r) (D : Finset (Fin r))
    (disclosed : ↥D → ZMod q) : G₁ :=
  params.g₀ + ∑ i : ↥D, disclosed i • params.h i.val

/-- The `ZMod q`-linear map `Response q D →ₗ[ZMod q] GT` defining the selective-disclosure
verification equation for a fixed blinded signature element `blindedA`. -/
@[expose] def linearMap (params : Params G₁ G₂ GT q r) (pk : G₂) (D : Finset (Fin r))
    (blindedA : G₁) : Response q D →ₗ[ZMod q] GT where
  toFun u :=
    (-u.e) • params.pair blindedA params.g₂ +
      u.r₂ • params.pair params.h₀ pk +
      u.s' • params.pair params.h₀ params.g₂ +
      ∑ i : ↥Dᶜ, u.hidden i • params.pair (params.h i.val) params.g₂
  map_add' u v := by
    simp only [Response.add_e, Response.add_r₂, Response.add_s', Response.add_hidden,
      Pi.add_apply, neg_add, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' a u := by
    simp only [Response.smul_e, Response.smul_r₂, Response.smul_s', Response.smul_hidden,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, Finset.smul_sum, mul_neg,
      ← mul_smul]

/-- Target element in `GT` for the selective-disclosure linear equation at `blindedA`:
`pair blindedA stmt.pk - pair (disclosedCommit params D stmt.disclosed) g₂`. -/
@[expose] def target (params : Params G₁ G₂ GT q r) (D : Finset (Fin r))
    (stmt : Statement G₂ q D) (blindedA : G₁) : GT :=
  params.pair blindedA stmt.pk - params.pair (disclosedCommit params D stmt.disclosed) params.g₂

/-- Map a selective-disclosure witness `w = ⟨sig, m⟩` and blinding scalar `r₂` to the corresponding
`Response q D` preimage `(sig.e, r₂, sig.s + r₂ * sig.e, m|_Dᶜ)`. -/
@[expose] def witnessToResponse {G₁ : Type} {q r : ℕ} (D : Finset (Fin r))
    (w : Witness G₁ q r) (r₂ : ZMod q) : Response q D :=
  ⟨w.sig.e, r₂, w.sig.s + r₂ * w.sig.e, fun i : ↥Dᶜ => w.messages i.val⟩

private theorem sum_assembleMsg (params : Params G₁ G₂ GT q r) (D : Finset (Fin r))
    (disclosed : ↥D → ZMod q) (hidden : ↥Dᶜ → ZMod q) :
    ∑ i : Fin r, assembleMsg D disclosed hidden i • params.h i =
      (∑ i : ↥D, disclosed i • params.h i.val) + (∑ i : ↥Dᶜ, hidden i • params.h i.val) := by
  rw [← Finset.sum_add_sum_compl D (fun i => assembleMsg D disclosed hidden i • params.h i)]
  congr 1
  · rw [← Finset.sum_attach D]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [assembleMsg_of_mem i.property]
  · rw [← Finset.sum_attach Dᶜ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [assembleMsg_of_not_mem (Finset.mem_compl.mp i.property)]

/-- Exact algebraic equivalence between the `GT` linear equation at `blindedA` and BBS+ signature
verification for the unblinded signature `⟨blindedA - u.r₂ • h₀, u.e, u.s' - u.r₂ * u.e⟩` on
`assembleMsg D stmt.disclosed u.hidden`. -/
theorem linearMap_eq_target_iff (params : Params G₁ G₂ GT q r) (D : Finset (Fin r))
    (stmt : Statement G₂ q D) (blindedA : G₁) (u : Response q D) :
    linearMap params stmt.pk D blindedA u = target params D stmt blindedA ↔
      Verify params stmt.pk (assembleMsg D stmt.disclosed u.hidden)
        ⟨blindedA - u.r₂ • params.h₀, u.e, u.s' - u.r₂ * u.e⟩ := by
  have hLHS :
      params.pair (blindedA - u.r₂ • params.h₀) (stmt.pk + u.e • params.g₂) =
        params.pair blindedA stmt.pk + u.e • params.pair blindedA params.g₂ -
          u.r₂ • params.pair params.h₀ stmt.pk -
          (u.r₂ * u.e) • params.pair params.h₀ params.g₂ := by
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_sub, mul_smul]
    rw [smul_comm u.r₂ u.e]
    abel
  have hRHS :
      params.pair (msgCommit params (u.s' - u.r₂ * u.e)
          (assembleMsg D stmt.disclosed u.hidden)) params.g₂ =
        params.pair (disclosedCommit params D stmt.disclosed) params.g₂ +
          u.s' • params.pair params.h₀ params.g₂ -
          (u.r₂ * u.e) • params.pair params.h₀ params.g₂ +
          ∑ i : ↥Dᶜ, u.hidden i • params.pair (params.h i.val) params.g₂ := by
    rw [msgCommit, sum_assembleMsg, disclosedCommit]
    simp only [sub_smul, map_add, map_sub, map_smul, map_sum, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply]
    abel
  rw [Verify, hLHS, hRHS, linearMap, target]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, neg_smul]
  rw [← sub_eq_zero (a := _ + _ + _ + _), ← sub_eq_zero (a := _ - _ - _)]
  have hneg :
      -(params.pair blindedA stmt.pk + u.e • params.pair blindedA params.g₂ -
          u.r₂ • params.pair params.h₀ stmt.pk -
          (u.r₂ * u.e) • params.pair params.h₀ params.g₂ -
        (params.pair (disclosedCommit params D stmt.disclosed) params.g₂ +
          u.s' • params.pair params.h₀ params.g₂ -
          (u.r₂ * u.e) • params.pair params.h₀ params.g₂ +
          ∑ i : ↥Dᶜ, u.hidden i • params.pair (params.h i.val) params.g₂)) =
      -(u.e • params.pair blindedA params.g₂) +
        u.r₂ • params.pair params.h₀ stmt.pk +
        u.s' • params.pair params.h₀ params.g₂ +
        ∑ i : ↥Dᶜ, u.hidden i • params.pair (params.h i.val) params.g₂ -
      (params.pair blindedA stmt.pk -
        params.pair (disclosedCommit params D stmt.disclosed) params.g₂) := by
    abel
  rw [← hneg, neg_eq_zero]

private theorem linearMap_witnessToResponse (params : Params G₁ G₂ GT q r) (D : Finset (Fin r))
    {w : Witness G₁ q r} {stmt : Statement G₂ q D} (hrel : Rel params D w stmt) (r₂ : ZMod q) :
    linearMap params stmt.pk D (w.sig.A + r₂ • params.h₀) (witnessToResponse D w r₂) =
      target params D stmt (w.sig.A + r₂ • params.h₀) := by
  rw [linearMap_eq_target_iff]
  simp only [witnessToResponse, add_sub_cancel_right]
  rw [assembleMsg_eq_of_disclosed D stmt.disclosed w.messages hrel.2]
  exact hrel.1

end Algebraic

/-! ### Sigma protocol, completeness, special soundness, special HVZK, and unpredictability -/

section Protocol

variable {G₁ G₂ GT C : Type} {q r : ℕ}
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- Interactive Sigma protocol for BBS+ selective disclosure and proof of signature possession on
disclosed subset `D`, packaging additive blinding `blindedA = sig.A + r₂ • h₀` with the `GT`
linear commitment `t`. -/
@[expose] noncomputable def sigmaProtocol [NeZero q] [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q) :
    SigmaProtocol (Witness G₁ q r) (Statement G₂ q D) (Commitment G₁ GT) C (Response q D) where
  State := ZMod q × Response q D
  commit w stmt :=
    (PMF.uniformOfFintype (ZMod q × Response q D)).map fun ⟨r₂, ρ⟩ =>
      let blindedA := w.sig.A + r₂ • params.h₀
      (⟨blindedA, linearMap params stmt.pk D blindedA ρ⟩, (r₂, ρ))
  respond w _ st c :=
    let ⟨r₂, ρ⟩ := st
    ρ + ι c • witnessToResponse D w r₂
  verify stmt comm c z :=
    decide (linearMap params stmt.pk D comm.blindedA z =
      comm.comm + ι c • target params D stmt comm.blindedA)

/-- Special-soundness extractor for `sigmaProtocol`, delegating to `SigmaProtocol.linearExtract`
and unblinding `⟨comm.blindedA - u.r₂ • h₀, u.e, u.s' - u.r₂ * u.e⟩`. -/
@[expose] def extract (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (stmt : Statement G₂ q D) (comm : Commitment G₁ GT)
    (c : C) (z : Response q D) (c' : C) (z' : Response q D) : Witness G₁ q r :=
  let u := SigmaProtocol.linearExtract ι comm.blindedA comm.comm c z c' z'
  ⟨⟨comm.blindedA - u.r₂ • params.h₀, u.e, u.s' - u.r₂ * u.e⟩,
   assembleMsg D stmt.disclosed u.hidden⟩

/-- Witness-free special-HVZK simulator for `sigmaProtocol`: samples `blindedA ← G₁` uniformly and
delegates the `GT` transcript to `SigmaProtocol.linearSimulate` without using the issuer's secret
key. -/
@[expose] noncomputable def simulate [NeZero q] [Fintype G₁]
    (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (stmt : Statement G₂ q D) (c : C) : PMF (Commitment G₁ GT × Response q D) :=
  (PMF.uniformOfFintype G₁).bind fun blindedA =>
    (SigmaProtocol.linearSimulate
      (linearMap params stmt.pk D) (target params D stmt) ι blindedA c).map fun ⟨t, z⟩ =>
      (⟨blindedA, t⟩, z)

/-- Acceptance condition of `sigmaProtocol`: `linearMap` agrees with `comm.comm + ι c • target`. -/
@[simp] theorem sigmaProtocol_accepts_iff [NeZero q] [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    {stmt : Statement G₂ q D} {comm : Commitment G₁ GT} {c : C} {z : Response q D} :
    (sigmaProtocol params D ι).Accepts stmt comm c z ↔
      linearMap params stmt.pk D comm.blindedA z =
        comm.comm + ι c • target params D stmt comm.blindedA := by
  simp only [Accepts, sigmaProtocol, decide_eq_true_eq]

/-- Completeness of `sigmaProtocol` for `Rel params D` (holds for every `[NeZero q]`). -/
theorem sigmaProtocol_complete [NeZero q] [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q) :
    (sigmaProtocol params D ι).Complete (Rel params D) := by
  intro w stmt hrel c tz htz
  supp_cases htz [SigmaProtocol.transcript, sigmaProtocol, PMF.map_comp, Function.comp_def]
    with ⟨⟨r₂, ρ⟩, rfl⟩
  rw [sigmaProtocol_accepts_iff, map_add, map_smul,
    linearMap_witnessToResponse params D hrel r₂]

/-- Special soundness of `sigmaProtocol` for `Rel params D`: for prime `q`, `extract` recovers an
exact valid BBS+ signature and full message vector matching `stmt.disclosed` on `D` from any two
accepting conversations sharing `(blindedA, comm)` with distinct challenges. -/
theorem sigmaProtocol_specialSoundness [Fact q.Prime] [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q) :
    (sigmaProtocol params D ι).SpecialSoundness (Rel params D) (extract params D ι) := by
  intro stmt comm c z c' z' hc hz hz'
  have hlin :
      linearMap params stmt.pk D comm.blindedA
          (SigmaProtocol.linearExtract ι comm.blindedA comm.comm c z c' z') =
        target params D stmt comm.blindedA :=
    SigmaProtocol.linear_specialSoundness
      (linearMap params stmt.pk D) (target params D stmt) ι
      comm.blindedA comm.comm c z c' z' hc
      ((linear_accepts_iff _ _ _).mpr ((sigmaProtocol_accepts_iff params D ι).mp hz))
      ((linear_accepts_iff _ _ _).mpr ((sigmaProtocol_accepts_iff params D ι).mp hz'))
  refine ⟨(linearMap_eq_target_iff params D stmt comm.blindedA _).mp hlin, fun i => ?_⟩
  exact assembleMsg_of_mem i.property

/-- Full-presentation special honest-verifier zero knowledge of `sigmaProtocol` for `Rel params D`:
when `q` is prime, `Fintype.card G₁ = q`, and `params.h₀ ≠ 0`, `simulate` reproduces the exact
honest transcript distribution at every challenge without using the issuer's secret key. By
`SigmaProtocol.SpecialHVZK.transcript_eq_of_rel`, any two valid `(sig, m)` pairs sharing
`(pk, disclosed)` induce identical presentations (exact unlinkability). -/
theorem sigmaProtocol_specialHVZK [Fact q.Prime] [Fintype G₁] [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (hcard : Fintype.card G₁ = q) (hh₀ : params.h₀ ≠ 0) :
    (sigmaProtocol params D ι).SpecialHVZK (Rel params D) (simulate params D ι) where
  accepts stmt c tz htz := by
    supp_cases htz [simulate] with ⟨blindedA, linTz, hlinTz, rfl⟩
    have hacc :=
      (SigmaProtocol.linear_specialHVZK
        (linearMap params stmt.pk D) (target params D stmt) ι).accepts
        blindedA c linTz hlinTz
    exact (sigmaProtocol_accepts_iff params D ι).mpr ((linear_accepts_iff _ _ _).mp hacc)
  transcript_eq w stmt hrel c := by
    have htrans :
        (sigmaProtocol params D ι).transcript w stmt c =
          (PMF.uniformOfFintype (ZMod q)).bind fun r₂ =>
            ((SigmaProtocol.linear
              (linearMap params stmt.pk D) (target params D stmt) ι).transcript
                (witnessToResponse D w r₂) (w.sig.A + r₂ • params.h₀) c).map fun ⟨t, z⟩ =>
              (⟨w.sig.A + r₂ • params.h₀, t⟩, z) := by
      simp only [linear_transcript]
      simp only [SigmaProtocol.transcript, sigmaProtocol,
        ← Probability.PMF.uniformOfFintype_prod, PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hsim :
        (sigmaProtocol params D ι).transcript w stmt c =
          ((PMF.uniformOfFintype (ZMod q)).map fun r₂ => w.sig.A + r₂ • params.h₀).bind
            fun blindedA =>
              (SigmaProtocol.linearSimulate
                (linearMap params stmt.pk D) (target params D stmt) ι blindedA c).map fun ⟨t, z⟩ =>
                (⟨blindedA, t⟩, z) := by
      rw [htrans, PMF.bind_map]
      congr 1
      funext r₂
      dsimp only [Function.comp_apply]
      rw [(SigmaProtocol.linear_specialHVZK
        (linearMap params stmt.pk D) (target params D stmt) ι).transcript_eq
        (witnessToResponse D w r₂) (w.sig.A + r₂ • params.h₀)
        (linearMap_witnessToResponse params D hrel r₂) c]
    rw [hsim, PMF.uniformOfFintype_map_add_smul_of_card_eq hcard hh₀ w.sig.A]
    rfl

/-- `q⁻¹`-unpredictable commitments for `sigmaProtocol` (requiring only prime `q` and
`params.h₀ ≠ 0`, with no finiteness assumption on `G₁` or `GT`), directly feeding into
`SigmaProtocol.FiatShamirNIZK`. -/
theorem sigmaProtocol_unpredictableCommitments [Fact q.Prime] [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (hh₀ : params.h₀ ≠ 0) :
    (sigmaProtocol params D ι).UnpredictableCommitments (Rel params D) (q : ℝ≥0)⁻¹ := by
  classical
  intro w stmt _ comm
  have hq : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hinj : Function.Injective (fun r₂ : ZMod q => w.sig.A + r₂ • params.h₀) :=
    (add_right_injective w.sig.A).comp (smul_left_injective (ZMod q) hh₀)
  have hmarg :
      (((sigmaProtocol params D ι).commit w stmt).map Prod.fst).map Commitment.blindedA =
        (PMF.uniformOfFintype (ZMod q)).map (fun r₂ => w.sig.A + r₂ • params.h₀) := by
    rw [← Probability.PMF.uniformOfFintype_prod_map_fst (α := ZMod q) (β := Response q D)]
    simp only [sigmaProtocol, PMF.map_comp, Function.comp_def]
  rw [ENNReal.coe_inv hq, ENNReal.coe_natCast]
  calc (((sigmaProtocol params D ι).commit w stmt).map Prod.fst) comm
      ≤ ((((sigmaProtocol params D ι).commit w stmt).map Prod.fst).map Commitment.blindedA)
          comm.blindedA := Probability.PMF.le_map_apply _ Commitment.blindedA comm
    _ = ((PMF.uniformOfFintype (ZMod q)).map (fun r₂ => w.sig.A + r₂ • params.h₀))
          comm.blindedA := congrFun (congrArg DFunLike.coe hmarg) comm.blindedA
    _ ≤ (q : ℝ≥0∞)⁻¹ := by
        rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
          Probability.PMF.toOuterMeasure_uniformOfFintype, ZMod.card]
        calc ((Finset.univ.filter (· ∈ (fun r₂ : ZMod q => w.sig.A + r₂ • params.h₀) ⁻¹'
                {comm.blindedA})).card : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹
            ≤ 1 * (q : ℝ≥0∞)⁻¹ := by
              gcongr
              exact_mod_cast Finset.card_le_one.mpr fun a ha b hb =>
                hinj (by simp_all)
          _ = (q : ℝ≥0∞)⁻¹ := one_mul _

/-- End-to-end blinded issuance to selective disclosure compatibility: unblinding a BBS+ signature
issued on a Pedersen commitment `s'' • h₀ + ∑ i, m i • h i` produces a valid selective-disclosure
witness for every disclosed attribute subset `D`. -/
theorem rel_unblind_blindSignVal [Fact q.Prime]
    (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (x : ZMod q) (m : Fin r → ZMod q)
    (e s' s'' : ZMod q) (hxe : x + e ≠ 0) :
    Rel params D
      ⟨unblind s'' (blindSignVal params x (s'' • params.h₀ + ∑ i : Fin r, m i • params.h i) e s'),
       m⟩
      ⟨x • params.g₂, fun i => m i.val⟩ := by
  refine ⟨?_, fun _ => rfl⟩
  rw [unblind_blindSignVal]
  exact verify_signVal params x m e (s' + s'') hxe

end Protocol

end Cslib.Crypto.BBSPlusSig.SelectiveDisclosure
