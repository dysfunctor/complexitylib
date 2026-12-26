/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.KeyExchange
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# HMQV Validated Raw Diffie-Hellman Key Derivation: Algebraic Core and Passive Key Exchange

This module formalizes the algebraic core, static-unit marginal law, non-identity validation, and
passive eavesdropping security under `DDH` for the **validated raw Diffie-Hellman element** `σ`
derived in the two-message HMQV key-exchange protocol of Krawczyk (CRYPTO 2005) over an additive
`ZMod q`-module `G` with base point `g : G`:

* Each party holds static keys `(a, A = a • g)` and `(b, B = b • g)` and exchanges ephemeral
  public keys `X = x • g` and `Y = y • g`.
* Given explicit identity-tagged challenge scalars `H : G → Id → ZMod q` (`d = H X idB`,
  `e = H Y idA`), the parties form effective exponents `effExp g H idB a x = x + d * a` and
  `effExp g H idA b y = y + e * b`. `initiatorKey` and `responderKey` validate that all four
  public/ephemeral keys `(A, X, B, Y)`, both challenge scalars `(d, e)`, and the derived raw
  element `σ = effExp g H idB a x • (Y + e • B)` are nonzero (`validatedKey`), returning `some σ`
  on valid sessions and `none` on any identity key, zero challenge, or `σ = 0` abort.
* **Exact algebraic agreement (`initiatorKey_eq_responderKey`)**: over arbitrary `ZMod q`, honest
  initiator and responder derivations agree unconditionally on `Option G`, returning
  `some (sharedKey g H idA idB a x b y)` whenever all four public keys, both challenges, and
  `sharedKey` are nonzero, and `none` otherwise.
* **Static-unit injectivity and marginal law (`initiatorKey_static_unit_injective`,
  `map_initiatorKey_static_units_apply`)**: when `[Fact q.Prime]`, `x • g ≠ 0`, `B ≠ 0`, `Y ≠ 0`,
  `H (x • g) idB ≠ 0`, `H Y idA ≠ 0`, and `Y + H Y idA • B ≠ 0`, `initiatorKey` is injective over
  nonzero static secrets `a : (ZMod q)ˣ`; when `Fintype.card G = q`, uniform `a : (ZMod q)ˣ`
  assigns probability `0` to `some 0` and to the unauthenticated `a = 0` point
  `some (x • (Y + H Y idA • B))`, and uniform probability `(q - 1)⁻¹` to `none` and every other
  `some K`.
* **Passive `KeyExchange` consumer (`hmqvKeyExchangeProb`, `hmqvKeyExchangeProb_eavSecure`)**:
  over a `PrimeOrderGroupFamily`, sampling nonzero static and ephemeral exponents via
  `PrimeOrderGroupFamily.sampleNonzeroExp` yields a `KeyExchange` protocol with non-identity
  transcript shares and `aliceKey ≠ some 0` across all honest support
  (`hmqvExecutionProb_support_valid`), exact odd-prime acceptance characterization
  (`hmqvExecutionProb_nonvacuous_iff`), `KeyExchange.Correct` (`hmqvKeyExchangeProb_correct`), and
  `KeyExchange.EavSecureForTarget` relative to the uniform non-identity ideal key `hmqvIdealKey`
  under `DDH` when `H` satisfies `IsPolyTimeChallenge` and is nonvanishing on non-identity
  elements of supported setup groups.

## Scope

* `(x + d * a) • (Y + e • B)` is HMQV's **raw Diffie-Hellman element `σ`** wrapped in `Option G`
  with non-identity and `σ ≠ 0` abort checks, not Krawczyk's derived session key `K = KDF(σ)`.
* `map_initiatorKey_static_units_apply` characterizes the marginal law over nonzero static units
  `a : (ZMod q)ˣ` when `(A, X)` are omitted from the view; it does not establish forward secrecy,
  KCI resilience, or ephemeral-leakage security. Ephemeral uniformity fails in general when
  `H (x • g) idB` varies arbitrarily with `x`.
* Krawczyk (CRYPTO 2005) is mentioned only as background context and was not consulted at source;
  no primary-source theorem, section, figure, or page locators are claimed. MQV, active multi-
  session AKE security (`Cslib.Crypto.AKE.Protocol.StaticallySecure`), Gap-CDH reductions, random-
  oracle modeling of `H`, key derivation `K = KDF(σ)`, and subgroup/cofactor checks are out of
  scope.

## Main definitions

* `Cslib.Crypto.Protocols.HMQV.effExp`: effective exponent `eph + H (eph • g) peerId * static`.
* `Cslib.Crypto.Protocols.HMQV.sharedKey`: symmetric raw algebraic element
  `(effExp g H idB a x * effExp g H idA b y) • g`.
* `Cslib.Crypto.Protocols.HMQV.validatedKey`, `Cslib.Crypto.Protocols.HMQV.initiatorKey`,
  `Cslib.Crypto.Protocols.HMQV.responderKey`: non-identity/nonzero-challenge/nonzero-`σ` guard and
  validated initiator/responder key derivations returning `Option G`.
* `Cslib.Crypto.Protocols.HMQV.hmqvDDHShift`: DDH reduction shift relating `sharedKey` to
  `(x * y) • g`.
* `Cslib.Crypto.Protocols.HMQV.HMQVTranscript`,
  `Cslib.Crypto.Protocols.HMQV.encHMQVTranscript`: transcript `(d, A, B, X, Y)` and encoding.
* `Cslib.Crypto.Protocols.HMQV.HMQVKey`, `Cslib.Crypto.Protocols.HMQV.encHMQVKey`: optional raw key
  type `Option (F.Carrier d)` and silent option encoding
  (`none ↦ []`, `some k ↦ true :: F.encode d k`).
* `Cslib.Crypto.Protocols.HMQV.HMQVChallengeInput`,
  `Cslib.Crypto.Protocols.HMQV.encHMQVChallengeInput`,
  `Cslib.Crypto.Protocols.HMQV.IsPolyTimeChallenge`: challenge input record, encoding, and
  polynomial-time challenge predicate.
* `Cslib.Crypto.Protocols.HMQV.hmqvIdealKey`, `Cslib.Crypto.Protocols.HMQV.hmqvExecutionProb`,
  `Cslib.Crypto.Protocols.HMQV.hmqvKeyExchangeProb`, `Cslib.Crypto.Protocols.HMQV.hmqvEavToDDH`:
  uniform non-identity ideal key law, nonzero-exponent fair-coin execution, passive `KeyExchange`
  protocol, and validated DDH distinguisher reduction.

## Main results

* `Cslib.Crypto.Protocols.HMQV.initiatorKey_eq_some_iff`,
  `Cslib.Crypto.Protocols.HMQV.initiatorKey_smul`,
  `Cslib.Crypto.Protocols.HMQV.responderKey_smul`,
  `Cslib.Crypto.Protocols.HMQV.initiatorKey_eq_responderKey`: acceptance characterization and exact
  validated key agreement over arbitrary `q : ℕ`.
* `Cslib.Crypto.Protocols.HMQV.sharedKey_eq_add_ddhShift`: decomposition into `(x * y) • g` plus
  `hmqvDDHShift`.
* `Cslib.Crypto.Protocols.HMQV.reflection_eq_sq`: validated reflection formula when
  `H (x • g) idA = H (x • g) idB`.
* `Cslib.Crypto.Protocols.HMQV.initiatorKey_static_unit_injective`,
  `Cslib.Crypto.Protocols.HMQV.map_initiatorKey_static_units_apply`: injectivity and exact marginal
  `PMF` law over uniform nonzero static units `a : (ZMod q)ˣ`.
* `Cslib.Crypto.Protocols.HMQV.hmqvKeyExchangeProb_correct`,
  `Cslib.Crypto.Protocols.HMQV.hmqvExecutionProb_support_valid`,
  `Cslib.Crypto.Protocols.HMQV.hmqvExecutionProb_nonvacuous_iff`: `KeyExchange.Correct`, honest
  non-identity transcript and nonzero-key support guarantees, and exact odd-prime acceptance
  characterization.
* `Cslib.Crypto.Protocols.HMQV.isPPT_hmqvEavToDDH`: uniform strict PPT certificate for
  `hmqvEavToDDH`.
* `Cslib.Crypto.Protocols.HMQV.advantage_eavGame_hmqvKeyExchangeProb_le`,
  `Cslib.Crypto.Protocols.HMQV.hmqvKeyExchangeProb_eavSecure`: passive `DDH`-to-`EavSecureForTarget`
  advantage bound and security theorem.
-/

public section

namespace Cslib.Crypto.Protocols.HMQV

open Cslib.Probability

section Definitions

variable {q : ℕ} {G Id : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Effective HMQV exponent `eph + H (eph • g) peerId * static`. -/
@[expose] def effExp (g : G) (H : G → Id → ZMod q) (peerId : Id) (static eph : ZMod q) :
    ZMod q :=
  eph + H (eph • g) peerId * static

/-- Symmetric raw Diffie-Hellman element
`(effExp g H idB a x * effExp g H idA b y) • g`. -/
@[expose] def sharedKey (g : G) (H : G → Id → ZMod q) (idA idB : Id) (a x b y : ZMod q) : G :=
  (effExp g H idB a x * effExp g H idA b y) • g

/-- Non-identity, nonzero-challenge, and nonzero-`σ` guard for HMQV raw key derivation: returns
`some σ` when all four public/ephemeral keys `(A, X, B, Y)`, both challenge scalars
`(H X idB, H Y idA)`, and `σ` are nonzero, and `none` otherwise. -/
@[expose] def validatedKey [DecidableEq G] (H : G → Id → ZMod q) (idA idB : Id)
    (A X B Y σ : G) : Option G :=
  if A = 0 ∨ X = 0 ∨ B = 0 ∨ Y = 0 ∨ H X idB = 0 ∨ H Y idA = 0 ∨ σ = 0 then
    none
  else
    some σ

/-- Validated initiator raw Diffie-Hellman element: computes
`σ = effExp g H idB a x • (Y + H Y idA • B)` and aborts with `none` whenever any of
`(a • g, x • g, B, Y)`, `(H (x • g) idB, H Y idA)`, or `σ` is zero. -/
@[expose] def initiatorKey [DecidableEq G] (g : G) (H : G → Id → ZMod q) (idA idB : Id)
    (a x : ZMod q) (B Y : G) : Option G :=
  validatedKey H idA idB (a • g) (x • g) B Y (effExp g H idB a x • (Y + H Y idA • B))

/-- Validated responder raw Diffie-Hellman element, matching `initiatorKey` with swapped roles. -/
@[expose] def responderKey [DecidableEq G] (g : G) (H : G → Id → ZMod q) (idA idB : Id)
    (b y : ZMod q) (A X : G) : Option G :=
  initiatorKey g H idB idA b y A X

/-- Additive shift relating `sharedKey` to `(x * y) • g` in the DDH reduction. -/
@[expose] def hmqvDDHShift (g : G) (H : G → Id → ZMod q) (idA idB : Id) (a b : ZMod q)
    (U V : G) : G :=
  (H V idA * b) • U + (H U idB * a) • V + ((H U idB * a) * (H V idA * b)) • g

end Definitions

section Algebra

variable {q : ℕ} {G Id : Type*} [AddCommGroup G] [Module (ZMod q) G]

omit [Module (ZMod q) G] in
/-- `validatedKey` returns `some τ` if and only if all four public/ephemeral keys, both challenge
scalars, and `σ` are nonzero and `σ = τ`. -/
theorem validatedKey_eq_some_iff [DecidableEq G] (H : G → Id → ZMod q) (idA idB : Id)
    (A X B Y σ τ : G) :
    validatedKey H idA idB A X B Y σ = some τ ↔
      A ≠ 0 ∧ X ≠ 0 ∧ B ≠ 0 ∧ Y ≠ 0 ∧ H X idB ≠ 0 ∧ H Y idA ≠ 0 ∧ σ ≠ 0 ∧ σ = τ := by
  unfold validatedKey
  split_ifs with h
  · constructor
    · rintro ⟨⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, -⟩
      rcases h with h | h | h | h | h | h | h
      · exact (h1 h).elim
      · exact (h2 h).elim
      · exact (h3 h).elim
      · exact (h4 h).elim
      · exact (h5 h).elim
      · exact (h6 h).elim
      · exact (h7 h).elim
  · push Not at h
    simp only [Option.some.injEq]
    exact ⟨fun hστ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2, hστ⟩, fun h' => h'.2.2.2.2.2.2.2⟩

omit [Module (ZMod q) G] in
/-- Swapping `(idA, A, X)` with `(idB, B, Y)` leaves `validatedKey` invariant. -/
theorem validatedKey_swap [DecidableEq G] (H : G → Id → ZMod q) (idA idB : Id)
    (A X B Y σ : G) :
    validatedKey H idA idB A X B Y σ = validatedKey H idB idA B Y A X σ := by
  unfold validatedKey
  refine if_congr ?_ rfl rfl
  tauto

/-- `initiatorKey` returns `some σ` if and only if own keys `(a • g, x • g)`, peer keys `(B, Y)`,
both challenge scalars `(H (x • g) idB, H Y idA)`, and `σ` are nonzero and
`effExp g H idB a x • (Y + H Y idA • B) = σ`. -/
theorem initiatorKey_eq_some_iff [DecidableEq G] (g : G) (H : G → Id → ZMod q) (idA idB : Id)
    (a x : ZMod q) (B Y σ : G) :
    initiatorKey g H idA idB a x B Y = some σ ↔
      a • g ≠ 0 ∧ x • g ≠ 0 ∧ B ≠ 0 ∧ Y ≠ 0 ∧
        H (x • g) idB ≠ 0 ∧ H Y idA ≠ 0 ∧ σ ≠ 0 ∧
        effExp g H idB a x • (Y + H Y idA • B) = σ := by
  rw [initiatorKey, validatedKey_eq_some_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun ⟨h0, heq⟩ => ⟨heq ▸ h0, heq⟩, fun ⟨h0, heq⟩ => ⟨heq.symm ▸ h0, heq⟩⟩

/-- Under public keys `B = b • g` and `Y = y • g`, `initiatorKey` validates `sharedKey`. -/
theorem initiatorKey_smul [DecidableEq G] (g : G) (H : G → Id → ZMod q) (idA idB : Id)
    (a x b y : ZMod q) :
    initiatorKey g H idA idB a x (b • g) (y • g) =
      validatedKey H idA idB (a • g) (x • g) (b • g) (y • g)
        (sharedKey g H idA idB a x b y) := by
  simp only [initiatorKey, sharedKey, effExp, smul_smul, ← add_smul]

/-- Under public keys `A = a • g` and `X = x • g`, `responderKey` validates `sharedKey`. -/
theorem responderKey_smul [DecidableEq G] (g : G) (H : G → Id → ZMod q) (idA idB : Id)
    (a x b y : ZMod q) :
    responderKey g H idA idB b y (a • g) (x • g) =
      validatedKey H idA idB (a • g) (x • g) (b • g) (y • g)
        (sharedKey g H idA idB a x b y) := by
  rw [responderKey, initiatorKey_smul, ← validatedKey_swap]
  congr 1
  simp only [sharedKey]
  rw [mul_comm]

/-- Exact validated HMQV key agreement over any modulus `q : ℕ`. -/
theorem initiatorKey_eq_responderKey [DecidableEq G] (g : G) (H : G → Id → ZMod q) (idA idB : Id)
    (a x b y : ZMod q) :
    initiatorKey g H idA idB a x (b • g) (y • g) =
      responderKey g H idA idB b y (a • g) (x • g) :=
  (initiatorKey_smul g H idA idB a x b y).trans
    (responderKey_smul g H idA idB a x b y).symm

/-- Decomposition of `sharedKey` into the plain Diffie-Hellman element `(x * y) • g` plus
`hmqvDDHShift`. -/
theorem sharedKey_eq_add_ddhShift (g : G) (H : G → Id → ZMod q) (idA idB : Id)
    (a x b y : ZMod q) :
    sharedKey g H idA idB a x b y =
      (x * y) • g + hmqvDDHShift g H idA idB a b (x • g) (y • g) := by
  simp only [sharedKey, effExp, hmqvDDHShift, smul_smul, ← add_smul]
  congr 1
  ring

/-- **Validated reflection identity**: when `H` assigns the same challenge to `idA` and `idB` at
`x • g`, reflecting `(B, Y) = (a • g, x • g)` back at Alice returns
`some (((effExp g H idB a x) ^ 2) • g)` when `a • g`, `x • g`, `H (x • g) idB`, and that square
element are nonzero, and `none` otherwise. -/
theorem reflection_eq_sq [DecidableEq G] (g : G) (H : G → Id → ZMod q) (idA idB : Id)
    (a x : ZMod q) (hBlind : H (x • g) idA = H (x • g) idB) :
    initiatorKey g H idA idB a x (a • g) (x • g) =
      if a • g = 0 ∨ x • g = 0 ∨ H (x • g) idB = 0 ∨ ((effExp g H idB a x) ^ 2) • g = 0 then
        none
      else
        some (((effExp g H idB a x) ^ 2) • g) := by
  rw [initiatorKey_smul]
  simp only [validatedKey, sharedKey, effExp, hBlind, sq]
  refine if_congr ?_ rfl rfl
  tauto

end Algebra

section Uniformity

variable {q : ℕ} [Fact q.Prime] {G Id : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- **Static-unit injectivity**: for fixed `x : ZMod q` and peer share `(B, Y)` with `x • g ≠ 0`,
`B ≠ 0`, `Y ≠ 0`, `H (x • g) idB ≠ 0`, `H Y idA ≠ 0`, and `Y + H Y idA • B ≠ 0`, `initiatorKey` is
injective over nonzero static secrets `a : (ZMod q)ˣ`. -/
theorem initiatorKey_static_unit_injective [DecidableEq G] (g : G) (H : G → Id → ZMod q)
    (idA idB : Id) (x : ZMod q) (B Y : G) (hxg : x • g ≠ 0) (hB : B ≠ 0) (hY : Y ≠ 0)
    (hd : H (x • g) idB ≠ 0) (he : H Y idA ≠ 0) (hpeer : Y + H Y idA • B ≠ 0) :
    Function.Injective (fun a : (ZMod q)ˣ => initiatorKey g H idA idB (a : ZMod q) x B Y) := by
  have hg : g ≠ 0 := fun h0 => hxg (by rw [h0, smul_zero])
  have heval : ∀ a : (ZMod q)ˣ, initiatorKey g H idA idB (a : ZMod q) x B Y =
      if effExp g H idB (a : ZMod q) x = 0 then none
      else some (effExp g H idB (a : ZMod q) x • (Y + H Y idA • B)) := fun a => by
    have hag : (a : ZMod q) • g ≠ 0 := smul_ne_zero a.ne_zero hg
    have hσ0 : effExp g H idB (a : ZMod q) x • (Y + H Y idA • B) = 0 ↔
        effExp g H idB (a : ZMod q) x = 0 :=
      ⟨fun h => (smul_eq_zero.mp h).resolve_right hpeer, fun h => by rw [h, zero_smul]⟩
    simp only [initiatorKey, validatedKey, hag, hxg, hB, hY, hd, he, false_or, hσ0]
  intro a₁ a₂ h
  dsimp only at h
  rw [heval a₁, heval a₂] at h
  have heff : effExp g H idB (a₁ : ZMod q) x = effExp g H idB (a₂ : ZMod q) x := by
    split_ifs at h with h₁ h₂
    · exact h₁.trans h₂.symm
    · exact smul_left_injective (ZMod q) hpeer (Option.some.inj h)
  exact Units.ext (mul_left_cancel₀ hd (add_left_cancel (by simpa only [effExp] using heff)))

/-- **Exact static-unit marginal law**: when `Fintype.card G = q`, `x • g ≠ 0`, `B ≠ 0`, `Y ≠ 0`,
`H (x • g) idB ≠ 0`, `H Y idA ≠ 0`, and `Y + H Y idA • B ≠ 0`, sampling `a` uniformly over
`(ZMod q)ˣ` assigns probability `0` to `some 0` and to the `a = 0` point
`some (x • (Y + H Y idA • B))`, and uniform probability `(q - 1)⁻¹` to `none` and every other
`some K` (omitting `A = a • g` and `X = x • g` from the view). -/
theorem map_initiatorKey_static_units_apply [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = q) (g : G) (H : G → Id → ZMod q) (idA idB : Id) (x : ZMod q)
    (B Y : G) (hxg : x • g ≠ 0) (hB : B ≠ 0) (hY : Y ≠ 0)
    (hd : H (x • g) idB ≠ 0) (he : H Y idA ≠ 0) (hpeer : Y + H Y idA • B ≠ 0)
    (o : Option G) :
    ((PMF.uniformOfFintype (ZMod q)ˣ).map
      fun a : (ZMod q)ˣ => initiatorKey g H idA idB (a : ZMod q) x B Y) o =
      if o = some 0 ∨ o = some (x • (Y + H Y idA • B)) then 0
      else ((q - 1 : ℕ) : ENNReal)⁻¹ := by
  have hg : g ≠ 0 := fun h0 => hxg (by rw [h0, smul_zero])
  have hx : x ≠ 0 := fun h0 => hxg (by rw [h0, zero_smul])
  have hucard : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  rw [PMF.map_apply]
  simp only [PMF.uniformOfFintype_apply, hucard]
  split_ifs with hbad
  · refine tsum_eq_zero_iff.mpr fun a => ite_eq_right_iff.mpr fun ho => ?_
    rcases hbad with rfl | rfl
    · exact (((initiatorKey_eq_some_iff g H idA idB _ x B Y 0).mp ho.symm).2.2.2.2.2.2.1 rfl).elim
    · have hσ := ((initiatorKey_eq_some_iff g H idA idB _ x B Y _).mp ho.symm).2.2.2.2.2.2.2
      have heff : x + H (x • g) idB * (a : ZMod q) = x + 0 :=
        smul_left_injective (ZMod q) hpeer (by simpa only [effExp, add_zero] using hσ)
      exact (mul_ne_zero hd a.ne_zero (add_left_cancel heff)).elim
  · push Not at hbad
    have hsurj : Function.Surjective (fun s : ZMod q => s • (Y + H Y idA • B)) :=
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨smul_left_injective (ZMod q) hpeer, by rw [ZMod.card, hcard]⟩).2
    have hex : ∃ a₀ : (ZMod q)ˣ, initiatorKey g H idA idB (a₀ : ZMod q) x B Y = o := by
      cases o with
      | none =>
        let a₀ : (ZMod q)ˣ := Units.mk0 (-(H (x • g) idB)⁻¹ * x)
          (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hd)) hx)
        refine ⟨a₀, ?_⟩
        have h0 : effExp g H idB (a₀ : ZMod q) x = 0 := by
          dsimp only [effExp, a₀]
          rw [Units.val_mk0, ← mul_assoc, mul_neg, mul_inv_cancel₀ hd, neg_one_mul, add_neg_cancel]
        simp only [initiatorKey, validatedKey, h0, zero_smul, or_true, ↓reduceIte]
      | some K =>
        have hK0 : K ≠ 0 := fun h => hbad.1 (congrArg some h)
        obtain ⟨s, rfl⟩ := hsurj K
        have hsx : s - x ≠ 0 := sub_ne_zero.mpr fun h => hbad.2 (congrArg (fun t => some (t • _)) h)
        let a₀ : (ZMod q)ˣ := Units.mk0 ((H (x • g) idB)⁻¹ * (s - x))
          (mul_ne_zero (inv_ne_zero hd) hsx)
        refine ⟨a₀, (initiatorKey_eq_some_iff g H idA idB _ x B Y _).mpr
          ⟨smul_ne_zero a₀.ne_zero hg, hxg, hB, hY, hd, he, hK0, ?_⟩⟩
        have hs : effExp g H idB (a₀ : ZMod q) x = s := by
          dsimp only [effExp, a₀]
          rw [Units.val_mk0, mul_inv_cancel_left₀ hd, add_sub_cancel]
        rw [hs]
    obtain ⟨a₀, ha₀⟩ := hex
    have hinj := initiatorKey_static_unit_injective g H idA idB x B Y hxg hB hY hd he hpeer
    rw [tsum_eq_single a₀ fun a ha => ite_eq_right_iff.mpr fun ho =>
      (ha (hinj (ho.symm.trans ha₀.symm))).elim]
    simp only [ha₀, ↓reduceIte]

end Uniformity

section PassiveKeyExchange

open Cslib.Crypto
open Cslib.Crypto.KeyExchange (Eavesdropper View realView idealView)
open scoped Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.KeyExchange
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Public transcript of a two-message HMQV execution over a `PrimeOrderGroupFamily`. -/
structure HMQVTranscript (F : PrimeOrderGroupFamily) where
  /-- Public group parameters. -/
  groupParameters : F.Desc
  /-- Alice's static public key `a • g`. -/
  aliceStatic : F.Carrier groupParameters
  /-- Bob's static public key `b • g`. -/
  bobStatic : F.Carrier groupParameters
  /-- Alice's ephemeral public key `x • g`. -/
  aliceEphemeral : F.Carrier groupParameters
  /-- Bob's ephemeral public key `y • g`. -/
  bobEphemeral : F.Carrier groupParameters

/-- The encoding of an HMQV transcript: the group parameters `d` (`F.encDesc`) followed by the
four group-element words `F.encode d A`, `F.encode d B`, `F.encode d X`, and `F.encode d Y` for
`aliceStatic`, `bobStatic`, `aliceEphemeral`, and `bobEphemeral`, each framed except the last
(`encHMQVTranscript_apply`). -/
enc_structure encHMQVTranscript (F : PrimeOrderGroupFamily) : HMQVTranscript F where
  groupParameters : F.encDesc,
  aliceStatic : (F.encode groupParameters) using (F.encode_injective groupParameters),
  bobStatic : (F.encode groupParameters) using (F.encode_injective groupParameters),
  aliceEphemeral : (F.encode groupParameters) using (F.encode_injective groupParameters),
  bobEphemeral : (F.encode groupParameters) using (F.encode_injective groupParameters)

/-- Optional validated HMQV raw Diffie-Hellman group element type (`none` on validation abort). -/
abbrev HMQVKey (F : PrimeOrderGroupFamily) (transcript : HMQVTranscript F) : Type :=
  Option (F.Carrier transcript.groupParameters)

/-- Encoding of `HMQVKey F transcript` via `encSilentOption` over `F.encode`
(`none ↦ []`, `some k ↦ true :: F.encode transcript.groupParameters k`). -/
@[expose] def encHMQVKey (F : PrimeOrderGroupFamily) (transcript : HMQVTranscript F) :
    HMQVKey F transcript ↪ List Bool :=
  encSilentOption ⟨F.encode transcript.groupParameters, F.encode_injective _⟩

@[simp] theorem encHMQVKey_apply (F : PrimeOrderGroupFamily) (transcript : HMQVTranscript F)
    (key : HMQVKey F transcript) :
    encHMQVKey F transcript key =
      encSilentOption ⟨F.encode transcript.groupParameters, F.encode_injective _⟩ key := rfl

/-- Polynomial-time encoding rule for a computed `HMQVKey`. -/
@[fun_prop] theorem computableInPolyTime_encHMQVKey {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {t : α → HMQVTranscript F} {key : (a : α) → HMQVKey F (t a)}
    (h : ComputableInPolyTime
      (fun a => (key a).elim [] fun k => true :: F.encode (t a).groupParameters k) enc encBits) :
    ComputableInPolyTime (fun a => encHMQVKey F (t a) (key a)) enc encBits :=
  h

/-- Input record for evaluating an HMQV challenge function over `PrimeOrderGroupFamily`. -/
structure HMQVChallengeInput (F : PrimeOrderGroupFamily) where
  /-- Public group parameters. -/
  groupParameters : F.Desc
  /-- Ephemeral group element fed to the challenge map. -/
  point : F.Carrier groupParameters

/-- The encoding of an HMQV challenge input: the group parameters `d` framed via `F.encDesc`
followed by the unframed group-element word `F.encode d point` (`encHMQVChallengeInput_apply`). -/
enc_structure encHMQVChallengeInput (F : PrimeOrderGroupFamily) : HMQVChallengeInput F where
  groupParameters : F.encDesc,
  point : (F.encode groupParameters) using (F.encode_injective groupParameters)

/-- Polynomial-time computability of a per-group scalar challenge map `c`: given an
`HMQVChallengeInput F` encoded via `encHMQVChallengeInput F`, the scalar `(c d P).val` is
computable in binary via `encNat`. -/
abbrev IsPolyTimeChallenge (F : PrimeOrderGroupFamily)
    (c : (d : F.Desc) → F.Carrier d → ZMod (F.order d)) : Prop :=
  ComputableInPolyTime (fun x : HMQVChallengeInput F => (c x.groupParameters x.point).val)
    (encHMQVChallengeInput F) encNat

/-- Validated DDH reduction from a passive eavesdropper on `HMQVTranscript`: samples nonzero static
exponents `(a, b)` via `F.sampleNonzeroExp` and applies `validatedKey` to the shifted candidate
element `W + hmqvDDHShift`. -/
@[expose] noncomputable def hmqvEavToDDH (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id)
    (adversary : Eavesdropper (HMQVTranscript F) (HMQVKey F)) : F.DDHDistinguisher :=
  fun n d U V W => do
    let a ← F.sampleNonzeroExp n d
    let b ← F.sampleNonzeroExp n d
    let az : ZMod (F.order d) := a
    let bz : ZMod (F.order d) := b
    let g := F.generator d
    let A := az • g
    let B := bz • g
    let sigma := W + hmqvDDHShift g (H d) idA idB az bz U V
    adversary n ⟨⟨d, A, B, U, V⟩, validatedKey (H d) idA idB A U B V sigma⟩

/-- Private flat input bundle `(ddh, alpha, beta)` for `computableInPolyTime_hmqvDDHShift`. -/
private structure HMQVShiftIn (F : PrimeOrderGroupFamily) where
  /-- Public DDH challenge tuple `(d, U, V, W)` (`F.encDDHInput`). -/
  ddh : F.DDHInput
  /-- Initiator static exponent `a` (binary `encNat`). -/
  alpha : ℕ
  /-- Responder static exponent `b` (binary `encNat`). -/
  beta : ℕ

/-- Purely private flat right-nested encoding of `HMQVShiftIn F`: framed `F.encDDHInput` `ddh`,
framed binary `alpha`, then binary `beta`. -/
private enc_structure encHMQVShiftIn (F : PrimeOrderGroupFamily) : HMQVShiftIn F where
  ddh : F.encDDHInput,
  alpha : encNat,
  beta : encNat

private theorem computableInPolyTime_hmqvDDHShift (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id)
    (hHB : IsPolyTimeChallenge F (fun d P => H d P idB))
    (hHA : IsPolyTimeChallenge F (fun d P => H d P idA)) :
    ComputableInPolyTime
      (fun p : HMQVShiftIn F =>
        F.encode p.ddh.groupParameters
          (p.ddh.candidateShared +
            hmqvDDHShift (F.generator p.ddh.groupParameters) (H p.ddh.groupParameters)
              idA idB p.alpha p.beta p.ddh.leftPublic p.ddh.rightPublic))
      (encHMQVShiftIn F) encBits := by
  have _ := hHB.comp (by realize_ppt :
    ComputableInPolyTime (fun p : HMQVShiftIn F =>
      (⟨p.ddh.groupParameters, p.ddh.leftPublic⟩ : HMQVChallengeInput F))
      (encHMQVShiftIn F) (encHMQVChallengeInput F))
  have _ := hHA.comp (by realize_ppt :
    ComputableInPolyTime (fun p : HMQVShiftIn F =>
      (⟨p.ddh.groupParameters, p.ddh.rightPublic⟩ : HMQVChallengeInput F))
      (encHMQVShiftIn F) (encHMQVChallengeInput F))
  refine (by realize_ppt : ComputableInPolyTime
      (fun p : HMQVShiftIn F =>
        F.encode p.ddh.groupParameters
          (p.ddh.candidateShared +
            ((((H p.ddh.groupParameters p.ddh.rightPublic idA).val * p.beta : ℕ) :
                ZMod (F.order p.ddh.groupParameters)) • p.ddh.leftPublic +
              (((H p.ddh.groupParameters p.ddh.leftPublic idB).val * p.alpha : ℕ) :
                ZMod (F.order p.ddh.groupParameters)) • p.ddh.rightPublic +
              ((((H p.ddh.groupParameters p.ddh.leftPublic idB).val * p.alpha) *
                ((H p.ddh.groupParameters p.ddh.rightPublic idA).val * p.beta) : ℕ) :
                ZMod (F.order p.ddh.groupParameters)) •
                F.generator p.ddh.groupParameters)))
      (encHMQVShiftIn F) encBits).of_enc_eq fun p => ?_
  simp only [hmqvDDHShift, Nat.cast_mul, ZMod.natCast_zmod_val]

private theorem computableInPolyTime_validatedKeyWord {α : Type} {enc : α ↪ List Bool}
    {z wA wU wB wV wS : α → List Bool} {cB cA : α → ℕ}
    (hz : ComputableInPolyTime z enc encBits)
    (hA : ComputableInPolyTime wA enc encBits)
    (hU : ComputableInPolyTime wU enc encBits)
    (hB : ComputableInPolyTime wB enc encBits)
    (hV : ComputableInPolyTime wV enc encBits)
    (hcB : ComputableInPolyTime cB enc encNat)
    (hcA : ComputableInPolyTime cA enc encNat)
    (hS : ComputableInPolyTime wS enc encBits) :
    ComputableInPolyTime
      (fun p =>
        if (decide (wA p = z p) || decide (wU p = z p) || decide (wB p = z p) ||
            decide (wV p = z p) || decide (cB p = 0) || decide (cA p = 0) ||
            decide (wS p = z p)) then
          ([] : List Bool)
        else
          [true] ++ wS p)
      enc encBits := by
  realize_ppt

private theorem computableInPolyTime_hmqvValidatedKey (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id)
    (hHB : IsPolyTimeChallenge F (fun d P => H d P idB))
    (hHA : IsPolyTimeChallenge F (fun d P => H d P idA)) :
    ComputableInPolyTime
      (fun p : HMQVShiftIn F =>
        encHMQVKey F
          ⟨p.ddh.groupParameters,
            (p.alpha : ZMod (F.order p.ddh.groupParameters)) • F.generator p.ddh.groupParameters,
            (p.beta : ZMod (F.order p.ddh.groupParameters)) • F.generator p.ddh.groupParameters,
            p.ddh.leftPublic, p.ddh.rightPublic⟩
          (validatedKey (H p.ddh.groupParameters) idA idB
            ((p.alpha : ZMod (F.order p.ddh.groupParameters)) • F.generator p.ddh.groupParameters)
            p.ddh.leftPublic
            ((p.beta : ZMod (F.order p.ddh.groupParameters)) • F.generator p.ddh.groupParameters)
            p.ddh.rightPublic
            (p.ddh.candidateShared +
              hmqvDDHShift (F.generator p.ddh.groupParameters) (H p.ddh.groupParameters)
                idA idB p.alpha p.beta p.ddh.leftPublic p.ddh.rightPublic)))
      (encHMQVShiftIn F) encBits := by
  refine (computableInPolyTime_validatedKeyWord
    (z := fun p : HMQVShiftIn F => F.encode p.ddh.groupParameters 0)
    (wA := fun p => F.encode p.ddh.groupParameters
      ((p.alpha : ZMod (F.order p.ddh.groupParameters)) • F.generator p.ddh.groupParameters))
    (wU := fun p => F.encode p.ddh.groupParameters p.ddh.leftPublic)
    (wB := fun p => F.encode p.ddh.groupParameters
      ((p.beta : ZMod (F.order p.ddh.groupParameters)) • F.generator p.ddh.groupParameters))
    (wV := fun p => F.encode p.ddh.groupParameters p.ddh.rightPublic)
    (cB := fun p => (H p.ddh.groupParameters p.ddh.leftPublic idB).val)
    (cA := fun p => (H p.ddh.groupParameters p.ddh.rightPublic idA).val)
    (wS := fun p => F.encode p.ddh.groupParameters
      (p.ddh.candidateShared +
        hmqvDDHShift (F.generator p.ddh.groupParameters) (H p.ddh.groupParameters)
          idA idB p.alpha p.beta p.ddh.leftPublic p.ddh.rightPublic))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (hHB.comp (by realize_ppt : ComputableInPolyTime
      (fun p : HMQVShiftIn F => (⟨p.ddh.groupParameters, p.ddh.leftPublic⟩ : HMQVChallengeInput F))
      (encHMQVShiftIn F) (encHMQVChallengeInput F)))
    (hHA.comp (by realize_ppt : ComputableInPolyTime
      (fun p : HMQVShiftIn F => (⟨p.ddh.groupParameters, p.ddh.rightPublic⟩ : HMQVChallengeInput F))
      (encHMQVShiftIn F) (encHMQVChallengeInput F)))
    (computableInPolyTime_hmqvDDHShift F H idA idB hHB hHA)).of_enc_eq fun p => ?_
  simp only [encBits_apply, encHMQVKey_apply, validatedKey, Bool.or_eq_true, decide_eq_true_eq,
    (F.encode_injective _).eq_iff, ZMod.val_eq_zero, List.singleton_append]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ (by tauto)).elim
  · exact (h₁ (by tauto)).elim
  · rfl

/-- `hmqvEavToDDH` is uniform strict PPT when `H` and `adversary` are efficient. -/
theorem isPPT_hmqvEavToDDH (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id)
    (hHB : IsPolyTimeChallenge F (fun d P => H d P idB))
    (hHA : IsPolyTimeChallenge F (fun d P => H d P idA))
    {adversary : Eavesdropper (HMQVTranscript F) (HMQVKey F)}
    (hA : adversary.IsPPT (encHMQVTranscript F) (encHMQVKey F)) :
    (hmqvEavToDDH F H idA idB adversary).IsPPT := by
  unfold Eavesdropper.IsPPT at hA
  have _ := (computableInPolyTime_hmqvValidatedKey F H idA idB hHB hHA).comp'
    (g := fun c : (F.DDHInput × ℕ) × ℕ => (⟨c.1.1, c.1.2, c.2⟩ : HMQVShiftIn F)) (by realize_ppt)
  realize_ppt [PrimeOrderGroupFamily.DDHDistinguisher.IsPPT,
    CyclicGroupFamily.DDHDistinguisherFor.IsPPTWith, hmqvEavToDDH]

/-- Ideal key distribution for passive HMQV: `some (u • g)` for a uniformly random nonzero unit
`u : (ZMod (F.order d))ˣ` (uniform over non-identity group elements in `F.Carrier d`). -/
@[expose] noncomputable def hmqvIdealKey (F : PrimeOrderGroupFamily)
    (transcript : HMQVTranscript F) : PMF (HMQVKey F transcript) :=
  (PMF.uniformOfFintype (ZMod (F.order transcript.groupParameters))ˣ).map
    fun u => some ((u : ZMod (F.order transcript.groupParameters)) •
      F.generator transcript.groupParameters)

/-- Fair-coin execution of two-message HMQV in group `d` at security parameter `n`, sampling
nonzero static and ephemeral secrets via `F.sampleNonzeroExp` and deriving validated `Option` keys
via `initiatorKey` and `responderKey`. -/
@[expose] noncomputable def hmqvExecutionProb (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id) (n : ℕ)
    (d : F.Desc) : ProbComp (KeyExchange.Outcome (HMQVTranscript F) (HMQVKey F)) := do
  let a ← F.sampleNonzeroExp n d
  let b ← F.sampleNonzeroExp n d
  let x ← F.sampleNonzeroExp n d
  let y ← F.sampleNonzeroExp n d
  let az : ZMod (F.order d) := a
  let bz : ZMod (F.order d) := b
  let xz : ZMod (F.order d) := x
  let yz : ZMod (F.order d) := y
  let g := F.generator d
  let A := az • g
  let B := bz • g
  let X := xz • g
  let Y := yz • g
  return {
    transcript := ⟨d, A, B, X, Y⟩
    aliceKey := initiatorKey g (H d) idA idB az xz B Y
    bobKey := responderKey g (H d) idA idB bz yz A X }

/-- Fair-coin passive HMQV key-exchange protocol over `PrimeOrderGroupFamily`. -/
@[expose] noncomputable def hmqvKeyExchangeProb (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id)
    (setup : ℕ → PMF F.Desc) : KeyExchange (HMQVTranscript F) (HMQVKey F) where
  execute n := (setup n).bind fun d => ProbComp.eval (hmqvExecutionProb F H idA idB n d)

/-- Honest initiator and responder derive the identical validated `Option` key in
`hmqvKeyExchangeProb`. -/
theorem hmqvKeyExchangeProb_correct (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id)
    (setup : ℕ → PMF F.Desc) :
    (hmqvKeyExchangeProb F H idA idB setup).Correct := by
  intro n outcome h
  supp_cases h [hmqvKeyExchangeProb, hmqvExecutionProb] with ⟨d, -, a, -, b, -, x, -, y, -, rfl⟩
  exact initiatorKey_eq_responderKey (F.generator d) (H d) idA idB a x b y

/-- Every honest execution outcome in the support of `hmqvExecutionProb` has strictly non-identity
static and ephemeral transcript shares, equal initiator and responder outputs, and never outputs
`some 0`. -/
theorem hmqvExecutionProb_support_valid (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id)
    (n : ℕ) (d : F.Desc) {outcome : KeyExchange.Outcome (HMQVTranscript F) (HMQVKey F)}
    (h : outcome ∈ (ProbComp.eval (hmqvExecutionProb F H idA idB n d)).support) :
    outcome.transcript.aliceStatic ≠ 0 ∧
      outcome.transcript.bobStatic ≠ 0 ∧
      outcome.transcript.aliceEphemeral ≠ 0 ∧
      outcome.transcript.bobEphemeral ≠ 0 ∧
      outcome.aliceKey = outcome.bobKey ∧
      outcome.aliceKey ≠ some 0 := by
  supp_cases h [hmqvExecutionProb] with ⟨a, ha, b, hb, x, hx, y, hy, rfl⟩
  have hg := F.generator_ne_zero d
  refine ⟨smul_ne_zero (F.natCast_ne_zero_of_mem_sampleNonzeroExp n d ha) hg,
    smul_ne_zero (F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hb) hg,
    smul_ne_zero (F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hx) hg,
    smul_ne_zero (F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hy) hg,
    initiatorKey_eq_responderKey (F.generator d) (H d) idA idB a x b y, fun h0 => ?_⟩
  exact ((initiatorKey_eq_some_iff (F.generator d) (H d) idA idB _ _ _ _ 0).mp h0).2.2.2.2.2.2.1
    rfl

/-- Exact acceptance non-vacuity characterization for `hmqvExecutionProb`: an honest execution
accepts with `some σ` (`σ ≠ 0`) in its support if and only if `3 ≤ F.order d` (ruling out `q = 2`,
where `1 + 1 * 1 = 0` in `ZMod 2` forces `effExp = 0`) and `H d` takes at least one nonzero value
on non-identity points for both `idB` and `idA`. -/
theorem hmqvExecutionProb_nonvacuous_iff (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id)
    (n : ℕ) (d : F.Desc) :
    (∃ outcome ∈ (ProbComp.eval (hmqvExecutionProb F H idA idB n d)).support,
      ∃ σ : F.Carrier outcome.transcript.groupParameters,
        outcome.aliceKey = some σ ∧ outcome.bobKey = some σ) ↔
      3 ≤ F.order d ∧
        (∃ P : F.Carrier d, P ≠ 0 ∧ H d P idB ≠ 0) ∧
        (∃ P : F.Carrier d, P ≠ 0 ∧ H d P idA ≠ 0) := by
  let g := F.generator d
  have hq2 : 2 ≤ F.order d := (F.prime_order d).two_le
  have hg : g ≠ 0 := F.generator_ne_zero d
  constructor
  · rintro ⟨out, hout, σ, hA, -⟩
    supp_cases hout [hmqvExecutionProb] with ⟨a, ha, b, -, x, hx, y, -, rfl⟩
    obtain ⟨_, hXg, _, hYg, hd, he, hσ0, hσeq⟩ :=
      (initiatorKey_eq_some_iff g (H d) idA idB _ _ _ _ σ).mp hA
    refine ⟨?_, ⟨_, hXg, hd⟩, ⟨_, hYg, he⟩⟩
    by_contra hlt3
    have ha1 := F.mem_support_sampleNonzeroExp n d ha
    have hx1 := F.mem_support_sampleNonzeroExp n d hx
    obtain ⟨rfl, rfl⟩ : a = 1 ∧ x = 1 := ⟨by omega, by omega⟩
    have hv1 : (H d ((1 : ZMod (F.order d)) • g) idB).val = 1 := by
      have := (H d ((1 : ZMod (F.order d)) • g) idB).val_lt
      have := mt (ZMod.val_eq_zero _).mp (by simpa only [Nat.cast_one] using hd)
      omega
    have heff0 : effExp g (H d) idB (1 : ℕ) (1 : ℕ) = 0 := by
      rw [effExp, Nat.cast_one, mul_one, ← ZMod.natCast_zmod_val (H d _ idB), hv1,
        show (1 : ZMod (F.order d)) + (1 : ℕ) = (2 : ℕ) by norm_num,
        show (2 : ℕ) = F.order d by omega, ZMod.natCast_self]
    exact hσ0 (by simpa only [heff0, zero_smul] using hσeq.symm)
  · rintro ⟨hq3, hBex, hAex⟩
    have hpair : ∀ (idX : Id), (∃ P : F.Carrier d, P ≠ 0 ∧ H d P idX ≠ 0) →
        ∃ s ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support,
          ∃ e ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support,
            effExp g (H d) idX s e ≠ 0 ∧ H d ((e : ZMod (F.order d)) • g) idX ≠ 0 := by
      rintro idX ⟨P, hP0, hP⟩
      obtain ⟨ez, rfl⟩ := F.smul_generator_surjective d P
      dsimp only at hP0 hP
      have he : ez.val ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support :=
        (F.mem_support_sampleNonzeroExp_iff n d).mpr ⟨Nat.pos_of_ne_zero fun h0 =>
          hP0 (by rw [(ZMod.val_eq_zero ez).mp h0, zero_smul]), ez.val_lt⟩
      have hPe : H d ((ez.val : ZMod (F.order d)) • g) idX ≠ 0 := by rwa [ZMod.natCast_zmod_val]
      by_cases h1 : effExp g (H d) idX (1 : ℕ) ez.val ≠ 0
      · exact ⟨1, (F.mem_support_sampleNonzeroExp_iff n d).mpr ⟨le_rfl, by omega⟩, ez.val, he, h1,
          hPe⟩
      · push Not at h1
        refine ⟨2, (F.mem_support_sampleNonzeroExp_iff n d).mpr ⟨by omega, by omega⟩, ez.val, he,
          fun h2 => ?_, hPe⟩
        have h12 := congrArg ZMod.val (mul_left_cancel₀ hPe (add_left_cancel (h1.trans h2.symm)))
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h12
        omega
    obtain ⟨a, ha, x, hx, heffA, hPB⟩ := hpair idB hBex
    obtain ⟨b, hb, y, hy, heffB, hPA⟩ := hpair idA hAex
    let σ := sharedKey g (H d) idA idB a x b y
    have hnz {r : ℕ} (hr : r ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support) :
        (r : ZMod (F.order d)) • g ≠ 0 :=
      smul_ne_zero (F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hr) hg
    have hσ : initiatorKey g (H d) idA idB a x ((b : ZMod (F.order d)) • g)
        ((y : ZMod (F.order d)) • g) = some σ :=
      (initiatorKey_smul g (H d) idA idB a x b y).trans
        ((validatedKey_eq_some_iff (H d) idA idB _ _ _ _ σ σ).mpr
          ⟨hnz ha, hnz hx, hnz hb, hnz hy, hPB, hPA, smul_ne_zero (mul_ne_zero heffA heffB) hg,
            rfl⟩)
    refine ⟨⟨⟨d, (a : ZMod (F.order d)) • g, (b : ZMod (F.order d)) • g,
        (x : ZMod (F.order d)) • g, (y : ZMod (F.order d)) • g⟩, some σ, some σ⟩, ?_, σ, rfl, rfl⟩
    simp only [hmqvExecutionProb, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff]
    exact ⟨a, ha, b, hb, x, hx, y, hy, by rw [← initiatorKey_eq_responderKey, hσ]⟩

private noncomputable def hmqvHybridReal (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id)
    (setup : ℕ → PMF F.Desc) (adversary : Eavesdropper (HMQVTranscript F) (HMQVKey F)) (n : ℕ) :
    Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
            let g := F.generator d
            let az : ZMod (F.order d) := a
            let bz : ZMod (F.order d) := b
            ProbComp.eval (adversary n
              ⟨⟨d, az • g, bz • g, x • g, y • g⟩,
                initiatorKey g (H d) idA idB az x (bz • g) (y • g)⟩)

private noncomputable def hmqvHybridIdeal (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id)
    (setup : ℕ → PMF F.Desc) (adversary : Eavesdropper (HMQVTranscript F) (HMQVKey F)) (n : ℕ) :
    Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun z =>
              let g := F.generator d
              let A := (a : ZMod (F.order d)) • g
              let B := (b : ZMod (F.order d)) • g
              ProbComp.eval (adversary n
                ⟨⟨d, A, B, x • g, y • g⟩,
                  validatedKey (H d) idA idB A (x • g) B (y • g) (z • g)⟩)

/-- Passive eavesdropping advantage against `hmqvKeyExchangeProb` is bounded by DDH advantage
via `hmqvEavToDDH` plus `5` times the expected inverse group order (zero-exclusion loss across the
ephemeral shares and ideal key) plus `4 / 2 ^ n` fair-coin sampling loss. -/
theorem advantage_eavGame_hmqvKeyExchangeProb_le (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id)
    (setup : ℕ → PMF F.Desc) (adversary : Eavesdropper (HMQVTranscript F) (HMQVKey F)) (n : ℕ)
    (hHB : ∀ d ∈ (setup n).support, ∀ P : F.Carrier d, P ≠ 0 → H d P idB ≠ 0)
    (hHA : ∀ d ∈ (setup n).support, ∀ P : F.Carrier d, P ≠ 0 → H d P idA ≠ 0) :
    Game.advantage
      ((hmqvKeyExchangeProb F H idA idB setup).realGame adversary n)
      ((hmqvKeyExchangeProb F H idA idB setup).idealGame (fun _ => hmqvIdealKey F) adversary n) ≤
      Game.advantage
        (F.ddhRealGame setup (hmqvEavToDDH F H idA idB adversary) n)
        (F.ddhRandomGame setup (hmqvEavToDDH F H idA idB adversary) n) +
      5 * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
      4 / 2 ^ n := by
  have hreal : Game.advantage ((hmqvKeyExchangeProb F H idA idB setup).realGame adversary n)
      (hmqvHybridReal F H idA idB setup adversary n) ≤
      2 / 2 ^ n + 2 * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    simp only [KeyExchange.realGame, Game.withSetup, KeyExchange.realView, hmqvKeyExchangeProb,
      hmqvExecutionProb, hmqvHybridReal, pmf_norm]
    refine F.advantage_bind_le_add_mul_expected_inv_order (setup n) (2 / 2 ^ n) 2 _ _ fun d _ => ?_
    let g := F.generator d
    peel_binds a b
    exact (F.advantage_bind_sampleNonzeroExp_pair_le n d fun x y =>
      ProbComp.eval (adversary n ⟨⟨d, (a : ZMod (F.order d)) • g, (b : ZMod (F.order d)) • g,
        x • g, y • g⟩, initiatorKey g (H d) idA idB a x ((b : ZMod (F.order d)) • g)
          (y • g)⟩)).trans_eq (add_comm _ _)
  have hideal : Game.advantage
      ((hmqvKeyExchangeProb F H idA idB setup).idealGame (fun _ => hmqvIdealKey F) adversary n)
      (hmqvHybridIdeal F H idA idB setup adversary n) ≤
      2 / 2 ^ n + 3 * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    simp only [KeyExchange.idealGame, Game.withSetup, KeyExchange.idealView, hmqvKeyExchangeProb,
      hmqvExecutionProb, hmqvIdealKey, hmqvHybridIdeal, pmf_norm]
    refine F.advantage_bind_le_add_mul_expected_inv_order (setup n) (2 / 2 ^ n) 3 _ _ fun d hd =>
      Game.advantage_bind_le_of_support _ _ _ fun a ha =>
        Game.advantage_bind_le_of_support _ _ _ fun b hb => ?_
    let g := F.generator d
    have hnz {r : ℕ} (hr : r ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support) :
        (r : ZMod (F.order d)) • g ≠ 0 :=
      smul_ne_zero (F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hr) (F.generator_ne_zero d)
    refine (le_of_eq (congrArg (Game.advantage · _) ?_)).trans
      ((F.advantage_bind_sampleNonzeroExp_pair_units_le n d fun x y z =>
        ProbComp.eval (adversary n ⟨⟨d, (a : ZMod (F.order d)) • g, (b : ZMod (F.order d)) • g,
          x • g, y • g⟩, validatedKey (H d) idA idB ((a : ZMod (F.order d)) • g) (x • g)
            ((b : ZMod (F.order d)) • g) (y • g) (z • g)⟩)).trans_eq (add_comm _ _))
    refine PMF.bind_congr_on_support _ _ _ fun x hx =>
      PMF.bind_congr_on_support _ _ _ fun y hy => ?_
    congr 1 with u : 1
    rw [(validatedKey_eq_some_iff (H d) idA idB ((a : ZMod (F.order d)) • g)
      ((x : ZMod (F.order d)) • g) ((b : ZMod (F.order d)) • g) ((y : ZMod (F.order d)) • g)
      ((u : ZMod (F.order d)) • g) ((u : ZMod (F.order d)) • g)).mpr
      ⟨hnz ha, hnz hx, hnz hb, hnz hy, hHB d hd _ (hnz hx), hHA d hd _ (hnz hy),
        smul_ne_zero u.ne_zero (F.generator_ne_zero d), rfl⟩]
  have hmidReal : hmqvHybridReal F H idA idB setup adversary n =
      F.ddhRealGame setup (hmqvEavToDDH F H idA idB adversary) n := by
    simp only [hmqvHybridReal, PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup,
      eval_ddhRealExperiment, hmqvEavToDDH, pmf_norm]
    peel_binds d
    pmf_swap with x y a b
    rw [initiatorKey_smul, sharedKey_eq_add_ddhShift]
  have hmidRand : hmqvHybridIdeal F H idA idB setup adversary n =
      F.ddhRandomGame setup (hmqvEavToDDH F H idA idB adversary) n := by
    simp only [hmqvHybridIdeal, PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup,
      eval_ddhRandomExperiment, hmqvEavToDDH, pmf_norm]
    peel_binds d a b x y
    let g := F.generator d
    exact (F.uniform_smul_generator_add d
      (hmqvDDHShift g (H d) idA idB a b (x • g) (y • g)) fun w =>
      ProbComp.eval (adversary n ⟨⟨d, (a : ZMod (F.order d)) • g, (b : ZMod (F.order d)) • g,
        x • g, y • g⟩, validatedKey (H d) idA idB ((a : ZMod (F.order d)) • g) (x • g)
          ((b : ZMod (F.order d)) • g) (y • g) w⟩)).symm
  game_trans using [hreal, hmidReal, le_rfl, hmidRand, hideal]

/-- Under DDH and efficient challenge maps `H` that are nonvanishing on non-identity elements of
supported setup groups, `hmqvKeyExchangeProb` is passively secure against uniform strict PPT
eavesdroppers relative to the uniform non-identity ideal key `hmqvIdealKey`. -/
theorem hmqvKeyExchangeProb_eavSecure (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id)
    (setup : ℕ → PMF F.Desc) (hDDH : F.DDH setup)
    (hHB : IsPolyTimeChallenge F (fun d P => H d P idB))
    (hHA : IsPolyTimeChallenge F (fun d P => H d P idA))
    (hHBNe : ∀ n, ∀ d ∈ (setup n).support, ∀ P : F.Carrier d, P ≠ 0 → H d P idB ≠ 0)
    (hHANe : ∀ n, ∀ d ∈ (setup n).support, ∀ P : F.Carrier d, P ≠ 0 → H d P idA ≠ 0) :
    (hmqvKeyExchangeProb F H idA idB setup).EavSecureForTarget (encHMQVTranscript F) (encHMQVKey F)
      fun _ => hmqvIdealKey F := by
  intro adversary hA
  have hddh := hDDH _ (isPPT_hmqvEavToDDH F H idA idB hHB hHA hA)
  have hord := hDDH.negligible_expected_inv_order
  negligible using fun n =>
    advantage_eavGame_hmqvKeyExchangeProb_le F H idA idB setup adversary n (hHBNe n) (hHANe n)

end PassiveKeyExchange

end Cslib.Crypto.Protocols.HMQV
