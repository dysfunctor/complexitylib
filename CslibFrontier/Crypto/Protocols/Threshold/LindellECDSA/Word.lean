/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
public import CslibFrontier.Crypto.Computational.Paillier
public import CslibFrontier.Crypto.Game.StatisticalIndistinguishability
public import CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.Paillier.Statistical
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Lindell '17 Two-Party ECDSA: Word-Level Signing and Semi-Honest Corrupt-Party-1 Simulation

Word-level two-party signing execution, exact pointwise correctness, and semi-honest
Corrupt-Party-1 statistical simulation bridging `Paillier.encrypt`'s dyadic unit sampler,
extending `CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA` toward Yehuda Lindell's
two-party ECDSA protocol ([Lindell2017ECDSA]; [Lindell2021ECDSA]; tracked in #13744).

## Main components

1. **Validated word-level signing and exact correctness**:
   `Option`-returning `lindellWordMtilde`, `lindellWordVtilde`, `lindellWordScaleAddC3`,
   `lindellWordParty2Msg`, `lindellWordParty1Finish`, and `ecdsaWordSign` enforce canonical
   `encNat` / `encProd encNat encNat` framing and Paillier unit-group membership via
   `Paillier.validCiphertext`, `Paillier.addCiphertexts`, and `Paillier.decrypt`, canonical
   nonzero unit shares and nonces in `[1, q - 1]`, nonzero `r ∈ [1, q - 1]`, `0 < B_ρ`, `0 < ṽ`,
   and nonzero signature coordinate `s ≠ 0`. Under `B_ρ * q + q ^ 2 ≤ N`, `lindellWordParty2Msg`
   and `lindellWordParty1Finish` satisfy exact pointwise ECDSA `s`-coordinate recovery and abort
   alignment on the full encryption support
   (`lindellWordParty1Finish_mem_support_lindellWordParty2Msg`), alongside the polynomial-time
   single-party signing baseline `ecdsaWordSign` (`computableInPolyTime_ecdsaWordSign`). Separate
   `IsPPTOn` / `ComputableInPolyTime` certificates for `lindellWordParty2Msg`,
   `lindellWordParty1Finish`, and `lindellWordParty1RealView` are not proved in this file.
2. **Word-level semi-honest Corrupt-Party-1 statistical simulation**:
   Over an explicit public group description `d : F.Desc` and a polynomial-time parameter schedule
   `LindellWordSchedule F`, the ideal world is factored into a secret-hiding ideal ECDSA
   functionality `ecdsaWordIdeal` (sampling `(x, k)` via `PrimeOrderGroupFamily.sampleNonzeroExp`
   and outputting only public `(pkWord, sig)`) and a standalone secret-free uniform strict PPT
   simulator `lindellWordSemiHonestParty1Sim` (`isPPTOn_lindellWordSemiHonestParty1Sim`, on
   `LindellParty1SimInput F`) that reconstructs `nonceWord` on valid `sig = some (r, s)` via
   word-level ECDSA nonce-point recovery `ecdsaWordRecoverNoncePoint` (`F.add` and `F.smul`).
   Bridging `Paillier.encrypt` via `Paillier.closeTo_encrypt_paillierEncrypt` transfers
   `lindell_party1_c3_stat_sim_le` to `CloseTo` bounds `q / B_ρ + 12 / 2 ^ n` on `c₃`
   (`closeTo_lindellWordParty2Msg_simC3`) and
   `q / B_ρ + 16 / 2 ^ n + (cfg.rxZeroCard d + 1) / (q - 1)` on the full Corrupt-Party-1 word view
   against `ecdsaWordIdeal >>= lindellWordSemiHonestParty1Sim`
   (`closeTo_lindellWordParty1RealView_simView`), yielding `StatisticallyIndistinguishable`
   ensembles (`lindell_party1_word_stat_indistinguishable`) over any group setup
   `setup : ℕ → PMF F.Desc` whenever `q / B_ρ`, `1 / q`, and `cfg.rxZeroCard d / q` are bounded by
   negligible functions on `(setup n).support`.

## Scope and remaining gaps (tracked in #13744)

This module is a **single-session word-level signing and semi-honest Corrupt-Party-1 step**, not
full malicious Lindell '17 security (no `CslibFrontierResults/` registration is claimed here):

* **Semi-honest Corrupt Party 1**: `lindellWordParty1RealEnsemble`, `lindellWordParty1SimEnsemble`,
  and `closeTo_lindellWordParty1RealView_simView` assume Party 1's Paillier key pair
  `(pk, sk) ← Paillier.keyGen gen n` and key ciphertext `cKey ← Paillier.encrypt n pk (x₁ % q)`
  are honestly generated (supported in `Paillier.encrypt`), matching
  `CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA`.
* **Abort divergence (`r = 0 ∨ s = 0`)**: when `ecdsaWordIdeal` returns `sig = none` (because
  `r = 0` or `s = 0`), `lindellWordSemiHonestParty1Sim` has no access to `(x, k)` and outputs a
  deterministic abort view (`nonceWord = F.encode d 0`, `sigR = 0`, `sigS = none`, `c3 = none`).
  The resulting statistical divergence is bounded explicitly by
  `(cfg.rxZeroCard d + 1) / (q - 1)` in `closeTo_lindellWordParty1RealView_simView` and controlled
  asymptotically by negligible bounds on `1 / q` and `cfg.rxZeroCard d / q` in
  `lindell_party1_word_stat_indistinguishable`.
* Group parameters `d : F.Desc` are drawn from an arbitrary setup `setup : ℕ → PMF F.Desc` (with no
  deterministic poly-time prime-generation requirement, matching
  `PrimeOrderGroupFamily.DiscreteLog`) and passed as an explicit public input to algorithms and
  simulators; `rxWord`, blinding bound `B_ρ`, message scalar `m'`, and fixed corrupt shares are
  specified as polynomial-time functions of `(n, d)` by `LindellWordSchedule F`.
* Semi-honest Corrupt-Party-2 `c_key` ciphertext hybridization and Paillier IND-CPA / `DCR`
  reductions, interactive multi-round commitments/coin-tossing, Schnorr PoK rewinding extraction,
  and Paillier range/well-formedness ZK proofs blocking `lindellMaliciousC3` are tracked in
  #13744. Bibliographic metadata for [Lindell2017ECDSA] and [Lindell2021ECDSA] is Crossref-checked
  only, so internal theorem/section locators are omitted.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.lindellWordMtilde`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordVtilde`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordScaleAddC3`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty2Msg`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty1Finish`,
  `Cslib.Crypto.Protocols.Threshold.ecdsaWordSign`,
  `Cslib.Crypto.Protocols.Threshold.ecdsaWordRecoverNoncePoint`: validated `Option`-returning
  word-level 2P ECDSA signing primitives and word-level nonce-point recovery.
* `Cslib.Crypto.Protocols.Threshold.LindellWordSchedule`,
  `Cslib.Crypto.Protocols.Threshold.LindellWordSchedule.rxZeroCard`: polynomial-time parameter
  schedule over a `PrimeOrderGroupFamily` and its zero-`r` nonce fiber count.
* `Cslib.Crypto.Protocols.Threshold.LindellParty1WordView`,
  `Cslib.Crypto.Protocols.Threshold.encLindellParty1WordView`,
  `Cslib.Crypto.Protocols.Threshold.LindellParty1SimInput`,
  `Cslib.Crypto.Protocols.Threshold.encLindellParty1SimInput`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty1SimC3`,
  `Cslib.Crypto.Protocols.Threshold.ecdsaWordIdeal`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordSemiHonestParty1Sim`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty1RealView`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty1SimView`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty1RealEnsemble`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty1SimEnsemble`: secret-hiding ideal ECDSA
  functionality, standalone secret-free semi-honest Corrupt-Party-1 simulator, real and factored
  ideal views, and word ensembles.

## Main results

* `Cslib.Crypto.Protocols.Threshold.computableInPolyTime_ecdsaWordSign`,
  `Cslib.Crypto.Protocols.Threshold.ecdsaWordSign_eq`,
  `Cslib.Crypto.Protocols.Threshold.computableInPolyTime_ecdsaWordRecoverNoncePoint`,
  `Cslib.Crypto.Protocols.Threshold.ecdsaWordRecoverNoncePoint_eq`: polynomial-time certificates
  and field-level equivalences for single-party `ecdsaWordSign` and `ecdsaWordRecoverNoncePoint`.
* `Cslib.Crypto.Protocols.Threshold.lindellWordParty1Finish_mem_support_lindellWordParty2Msg`:
  exact pointwise word-level signing correctness on the full `Paillier.encrypt` support.
* `Cslib.Crypto.Protocols.Threshold.isPPTOn_lindellWordSemiHonestParty1Sim`: uniform strict PPT
  certificate for the standalone secret-free semi-honest Corrupt-Party-1 simulator
  `lindellWordSemiHonestParty1Sim`.
* `Cslib.Crypto.Protocols.Threshold.closeTo_lindellWordParty2Msg_simC3`,
  `Cslib.Crypto.Protocols.Threshold.closeTo_lindellWordParty1RealView_simView`,
  `Cslib.Crypto.Protocols.Threshold.lindell_party1_word_stat_indistinguishable`: word-level
  semi-honest Corrupt-Party-1 statistical closeness bridges and `StatisticallyIndistinguishable`
  ensembles against `ecdsaWordIdeal >>= lindellWordSemiHonestParty1Sim` (yielding computational
  indistinguishability via `StatisticallyIndistinguishable.computationallyIndistinguishable`).

## References

* [Y. Lindell, *Fast Secure Two-Party ECDSA Signing* (CRYPTO 2017)][Lindell2017ECDSA];
  journal version [*Journal of Cryptology* 34(4) (2021)][Lindell2021ECDSA].
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Chapter 15.
-/

public section

namespace Cslib.Crypto.Protocols.Threshold

open Cslib Cslib.Crypto Cslib.Crypto.Paillier Cslib.Probability Cslib.Probability.PMF
open Turing.MultiTapeTM BalancedModulus
open scoped Cslib.Probability.PMF ENNReal NNReal

/-! ### 1. Word-Level Lindell '17 Signing Primitives and Exact Correctness -/

section WordSigning

/-- Word-level lifted message term `m̃ = k₂⁻¹ * m' mod q`, returning `none` when `k₂` is outside
`[1, q - 1]` or not coprime to `q`. -/
@[expose] def lindellWordMtilde (q k₂ m' : ℕ) : Option ℕ :=
  if 0 < k₂ ∧ k₂ < q ∧ k₂.Coprime q then
    some (PrimeOrderGroupFamily.invModNat q k₂ * (m' % q) % q)
  else
    none

/-- Word-level lifted key-share multiplier `ṽ = k₂⁻¹ * r * x₂ mod q`, returning `none` when `k₂`
or `x₂` is outside `[1, q - 1]` or not coprime to `q`, `r` is outside `[1, q - 1]`, or the
resulting multiplier is `0`. -/
@[expose] def lindellWordVtilde (q k₂ x₂ r : ℕ) : Option ℕ :=
  if 0 < k₂ ∧ k₂ < q ∧ k₂.Coprime q ∧ 0 < x₂ ∧ x₂ < q ∧ x₂.Coprime q ∧ 0 < r ∧ r < q then
    let v := PrimeOrderGroupFamily.invModNat q k₂ * r % q * x₂ % q
    if v ≠ 0 then some v else none
  else
    none

/-- Word-level homomorphic scaling and addition `ctShift * cKey ^ ṽ mod N ^ 2`: validates
canonical `encNat` framing on `pk`, canonical Paillier unit ciphertexts `cKey` and `ctShift` via
`Paillier.validCiphertext` (which enforces `1 < N`), and `0 < vTilde`, then combines via
`Paillier.addCiphertexts` (returning `none` on invalid inputs). -/
@[expose] def lindellWordScaleAddC3 (pk cKey ctShift : List Bool) (vTilde : ℕ) :
    Option (List Bool) :=
  let N := ofBits pk
  if (encNat N == pk) && Paillier.validCiphertext N cKey &&
      Paillier.validCiphertext N ctShift && decide (0 < vTilde) then
    some (Paillier.addCiphertexts pk ctShift (encNat (powMod (N ^ 2) (ofBits cKey) vTilde)))
  else
    none

/-- Word-level computation of Party 2's Paillier-encrypted signing message `c₃`: validates
canonical `pk` and unit ciphertext `cKey` (`Paillier.validCiphertext`, enforcing `1 < N`),
`0 < B_ρ`, and canonical nonzero `(x₂, k₂, r)` via `lindellWordMtilde` and `lindellWordVtilde`
(returning `pure none` on any invalid input), then samples blinding
`ρ ← sampleModNat (n + |B_ρ|) B_ρ`, encrypts `ρ * q + m̃` with `Paillier.encrypt`, and combines
homomorphically via `lindellWordScaleAddC3`. -/
@[expose] noncomputable def lindellWordParty2Msg (n : ℕ) (pk : List Bool) (q B_ρ : ℕ)
    (cKey : List Bool) (x₂ k₂ r m' : ℕ) : ProbComp (Option (List Bool)) :=
  let N := ofBits pk
  match lindellWordMtilde q k₂ m', lindellWordVtilde q k₂ x₂ r with
  | some mTilde, some vTilde =>
    if (encNat N == pk) && Paillier.validCiphertext N cKey && decide (0 < B_ρ) then do
      let ρ ← ProbComp.sampleModNat (n + (encNat B_ρ).length) B_ρ
      let ctShift ← Paillier.encrypt n pk (ρ * q + mTilde)
      return lindellWordScaleAddC3 pk cKey ctShift vTilde
    else
      return none
  | _, _ => return none

/-- Word-level Party 1 signing finalization: validates canonical unit nonce share
`k₁ ∈ [1, q - 1]` coprime to `q`, decrypts `c₃` with `Paillier.decrypt` (enforcing canonical `sk`
and unit `c₃` framing with `1 < N` and `N.Coprime t`), reduces modulo `q`, multiplies by
`k₁⁻¹ mod q`, and returns `some s` iff `s ≠ 0` (`none` otherwise). -/
@[expose] def lindellWordParty1Finish (sk : List Bool) (q k₁ : ℕ) (c₃ : List Bool) : Option ℕ :=
  if 0 < k₁ ∧ k₁ < q ∧ k₁.Coprime q then
    (Paillier.decrypt sk c₃).bind fun mWord =>
      let s := PrimeOrderGroupFamily.invModNat q k₁ * (ofBits mWord % q) % q
      if s ≠ 0 then some s else none
  else
    none

/-- Word-level ECDSA signature `some (r, k⁻¹ * (m' + r * x) mod q)`: validates canonical unit key
`x ∈ [1, q - 1]` (`x.Coprime q`), canonical unit nonce `k ∈ [1, q - 1]` (`k.Coprime q`), canonical
nonzero `r ∈ [1, q - 1]`, and nonzero signature coordinate `s ≠ 0`, returning `none` otherwise. -/
@[expose] def ecdsaWordSign (q x k r m' : ℕ) : Option (ℕ × ℕ) :=
  if 0 < x ∧ x < q ∧ x.Coprime q ∧ 0 < k ∧ k < q ∧ k.Coprime q ∧ 0 < r ∧ r < q then
    let s := PrimeOrderGroupFamily.invModNat q k * ((m' + r * x) % q) % q
    if s ≠ 0 then some (r, s) else none
  else
    none

attribute [local fun_prop] ComputableInPolyTime.binary_gcd'

/-- `ecdsaWordSign` is computable in polynomial time over any `PrimeOrderGroupFamily`. -/
@[fun_prop]
theorem computableInPolyTime_ecdsaWordSign {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {x k r m' : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hx : ComputableInPolyTime x enc encNat)
    (hk : ComputableInPolyTime k enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hm : ComputableInPolyTime m' enc encNat) :
    ComputableInPolyTime (fun a => ecdsaWordSign (F.order (d a)) (x a) (k a) (r a) (m' a))
      enc (encOption (encProd encNat encNat)) := by
  have _ := F.computableInPolyTime_order_comp hd
  have _ := PrimeOrderGroupFamily.computableInPolyTime_invModNat F hd hk
  realize_ppt [ecdsaWordSign, Nat.Coprime]

/-- Word-level ECDSA nonce-point reconstruction `(s⁻¹ * m') • g + (s⁻¹ * r) • Q` from public key
word `pkWord`, message scalar `m'`, and signature coordinates `(r, s)` using `F.add` and `F.smul`.
Recovers `F.encode d (ecdsaRecoverNoncePoint (F.generator d) Q m' (r, s))` whenever `s ≠ 0`
(`ecdsaWordRecoverNoncePoint_eq`). -/
@[expose] def ecdsaWordRecoverNoncePoint (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pkWord : List Bool) (m' r s : ℕ) : List Bool :=
  let q := F.order d
  let sInv := PrimeOrderGroupFamily.invModNat q s
  let u₁ := sInv * (m' % q) % q
  let u₂ := sInv * (r % q) % q
  F.add (d, F.smul (d, u₁, F.encode d (F.generator d)), F.smul (d, u₂, pkWord))

/-- `ecdsaWordRecoverNoncePoint` is uniformly computable in polynomial time over any
`PrimeOrderGroupFamily`. -/
@[fun_prop]
theorem computableInPolyTime_ecdsaWordRecoverNoncePoint {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {pkWord : α → List Bool} {m' r s : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hpk : ComputableInPolyTime pkWord enc encBits)
    (hm : ComputableInPolyTime m' enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hs : ComputableInPolyTime s enc encNat) :
    ComputableInPolyTime
      (fun a => ecdsaWordRecoverNoncePoint F (d a) (pkWord a) (m' a) (r a) (s a))
      enc encBits := by
  have hq := F.computableInPolyTime_order_comp hd
  have hsInv := PrimeOrderGroupFamily.computableInPolyTime_invModNat F hd hs
  have hu₁ : ComputableInPolyTime (fun a =>
      PrimeOrderGroupFamily.invModNat (F.order (d a)) (s a) * (m' a % F.order (d a)) %
        F.order (d a)) enc encNat :=
    (hsInv.binary_mul' (hm.binary_mod' hq)).binary_mod' hq
  have hu₂ : ComputableInPolyTime (fun a =>
      PrimeOrderGroupFamily.invModNat (F.order (d a)) (s a) * (r a % F.order (d a)) %
        F.order (d a)) enc encNat :=
    (hsInv.binary_mul' (hr.binary_mod' hq)).binary_mod' hq
  exact F.computableInPolyTime_add_comp hd
    (F.computableInPolyTime_smul_comp hd hu₁ (F.computableInPolyTime_encode_generator hd))
    (F.computableInPolyTime_smul_comp hd hu₂ hpk)

/-- On an encoded public key `F.encode d Q` and canonical `ZMod (F.order d)` scalars with `s ≠ 0`,
`ecdsaWordRecoverNoncePoint` computes the encoded algebraic nonce point
`ecdsaRecoverNoncePoint (F.generator d) Q m' (r, s)`. -/
theorem ecdsaWordRecoverNoncePoint_eq (F : PrimeOrderGroupFamily) (d : F.Desc)
    (Q : F.Carrier d) (m' r s : ZMod (F.order d)) (hs : s ≠ 0) :
    ecdsaWordRecoverNoncePoint F d (F.encode d Q) m'.val r.val s.val =
      F.encode d (ecdsaRecoverNoncePoint (F.generator d) Q m' (r, s)) := by
  have hs' : ((s.val : ℕ) : ZMod (F.order d)) ≠ 0 := by rwa [ZMod.natCast_zmod_val]
  simp only [ecdsaWordRecoverNoncePoint, ecdsaRecoverNoncePoint, F.smul_encode, F.add_encode,
    ZMod.natCast_mod, Nat.cast_mul, PrimeOrderGroupFamily.invModNat_cast hs',
    ZMod.natCast_zmod_val]

/-- Casting `invModNat q u.val` into `ZMod q` equals `u⁻¹` for any unit `u : (ZMod q)ˣ`. -/
private theorem invModNat_unit_cast {q : ℕ} [Fact q.Prime] (u : (ZMod q)ˣ) :
    ((PrimeOrderGroupFamily.invModNat q (u : ZMod q).val : ℕ) : ZMod q) = (u : ZMod q)⁻¹ := by
  rw [PrimeOrderGroupFamily.invModNat_unit_val Fact.out, ZMod.natCast_zmod_val,
    Units.val_inv_eq_inv_val]

private theorem unit_val_bounds {q : ℕ} [Fact q.Prime] (u : (ZMod q)ˣ) :
    0 < (u : ZMod q).val ∧ (u : ZMod q).val < q ∧ (u : ZMod q).val.Coprime q :=
  ⟨ZMod.val_pos.mpr (Units.ne_zero u), ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩

private theorem lindellWordMtilde_eq {q : ℕ} [Fact q.Prime] (k₂ : (ZMod q)ˣ) (m' : ZMod q) :
    lindellWordMtilde q (k₂ : ZMod q).val m'.val = some (lindellMtilde k₂ m') := by
  rw [lindellWordMtilde, ite_eq_left (unit_val_bounds k₂)]
  congr 1
  rw [← ZMod.val_natCast]
  simp only [lindellMtilde, Nat.cast_mul, ZMod.natCast_mod, invModNat_unit_cast,
    ZMod.natCast_zmod_val]

private theorem lindellVtilde_pos {q : ℕ} [Fact q.Prime] (k₂ x₂ : (ZMod q)ˣ) {r : ZMod q}
    (hr : r ≠ 0) : 0 < lindellVtilde k₂ x₂ r :=
  ZMod.val_pos.mpr
    (mul_ne_zero (mul_ne_zero (inv_ne_zero (Units.ne_zero k₂)) hr) (Units.ne_zero x₂))

private theorem lindellWordVtilde_eq {q : ℕ} [Fact q.Prime] (k₂ x₂ : (ZMod q)ˣ) {r : ZMod q}
    (hr : r ≠ 0) :
    lindellWordVtilde q (k₂ : ZMod q).val (x₂ : ZMod q).val r.val =
      some (lindellVtilde k₂ x₂ r) := by
  obtain ⟨hk0, hklt, hkcop⟩ := unit_val_bounds k₂
  obtain ⟨hx0, hxlt, hxcop⟩ := unit_val_bounds x₂
  have hval : PrimeOrderGroupFamily.invModNat q (k₂ : ZMod q).val * r.val % q *
      (x₂ : ZMod q).val % q = lindellVtilde k₂ x₂ r := by
    rw [← ZMod.val_natCast]
    simp only [lindellVtilde, Nat.cast_mul, ZMod.natCast_mod, invModNat_unit_cast,
      ZMod.natCast_zmod_val]
  rw [lindellWordVtilde,
    ite_eq_left ⟨hk0, hklt, hkcop, hx0, hxlt, hxcop, ZMod.val_pos.mpr hr, ZMod.val_lt r⟩,
    hval, ite_eq_left (lindellVtilde_pos k₂ x₂ hr).ne']

/-- `ecdsaWordSign` on canonical `ZMod q` representatives matches field-level ECDSA signing
whenever both signature coordinates are nonzero, and returns `none` when `r = 0` or `s = 0`. -/
theorem ecdsaWordSign_eq {q : ℕ} [Fact q.Prime] (x k : (ZMod q)ˣ) (r m' : ZMod q) :
    let s : ZMod q := (k : ZMod q)⁻¹ * (m' + r * (x : ZMod q))
    ecdsaWordSign q (x : ZMod q).val (k : ZMod q).val r.val m'.val =
      if r ≠ 0 ∧ s ≠ 0 then some (r.val, s.val) else none := by
  intro s
  obtain ⟨hx0, hxlt, hxcop⟩ := unit_val_bounds x
  obtain ⟨hk0, hklt, hkcop⟩ := unit_val_bounds k
  by_cases hr : r = 0
  · subst hr
    simp [ecdsaWordSign]
  · have hsval : PrimeOrderGroupFamily.invModNat q (k : ZMod q).val *
        ((m'.val + r.val * (x : ZMod q).val) % q) % q = s.val := by
      rw [← ZMod.val_natCast]
      simp only [s, Nat.cast_mul, Nat.cast_add, ZMod.natCast_mod, invModNat_unit_cast,
        ZMod.natCast_zmod_val]
    rw [ecdsaWordSign,
      ite_eq_left ⟨hx0, hxlt, hxcop, hk0, hklt, hkcop, ZMod.val_pos.mpr hr, ZMod.val_lt r⟩,
      hsval]
    by_cases hs : s = 0
    · simp [hs]
    · simp [hr, hs, (ZMod.val_pos.mpr hs).ne']

private theorem lindellWordScaleAddC3_eq_encNat_val {N cKey cShift vTilde : ℕ}
    (hN : 1 < N) (hcKey_lt : cKey < N ^ 2) (hcKey_cop : cKey.Coprime N)
    (hcShift_lt : cShift < N ^ 2) (hcShift_cop : cShift.Coprime N) (hv : 0 < vTilde) :
    lindellWordScaleAddC3 (encNat N) (encNat cKey) (encNat cShift) vTilde =
      some (encNat (((cShift : ZMod (N ^ 2)) * (cKey : ZMod (N ^ 2)) ^ vTilde).val)) := by
  have hN0 : N ≠ 0 := by omega
  have hpow_lt : powMod (N ^ 2) cKey vTilde < N ^ 2 := by
    rw [powMod_of_ne_zero (pow_ne_zero 2 hN0)]
    exact Nat.mod_lt _ (pow_pos (Nat.pos_of_ne_zero hN0) 2)
  have hpow_cop : (powMod (N ^ 2) cKey vTilde).Coprime N :=
    (coprime_powMod (hcKey_cop.pow_right 2) vTilde).coprime_dvd_right (dvd_pow_self N two_ne_zero)
  simp only [lindellWordScaleAddC3, ofBits_encNat, beq_self_eq_true,
    Paillier.validCiphertext_encNat hN hcKey_lt hcKey_cop,
    Paillier.validCiphertext_encNat hN hcShift_lt hcShift_cop, hv, decide_true, Bool.and_self,
    ↓reduceIte, Paillier.addCiphertexts_encNat hcShift_lt hcShift_cop hpow_lt hpow_cop]
  congr 2
  rw [← ZMod.val_natCast]
  simp only [ZMod.natCast_mod, Nat.cast_mul, powMod_of_ne_zero (pow_ne_zero 2 hN0),
    Nat.cast_pow]

private theorem lindellWordParty2Msg_eval_zero_r (n : ℕ) (pk : List Bool) (q B_ρ : ℕ)
    (cKey : List Bool) (x₂ k₂ m' : ℕ) :
    ProbComp.eval (lindellWordParty2Msg n pk q B_ρ cKey x₂ k₂ 0 m') = PMF.pure none := by
  unfold lindellWordParty2Msg lindellWordVtilde
  cases lindellWordMtilde q k₂ m' <;> simp

/-- Exact word-level signing correctness: under `B_ρ * q + q ^ 2 ≤ d_p.modulus`, for every
`cKey` in the support of `Paillier.encrypt` of `x₁` and every `c₃Opt` in the support of
`lindellWordParty2Msg`:
1. `c₃Opt.isSome = decide (r ≠ 0)` (Party 2 produces a ciphertext iff `r ≠ 0`);
2. `c₃Opt.bind (lindellWordParty1Finish sk q k₁)` recovers `some s.val` when `r ≠ 0 ∧ s ≠ 0` and
   `none` otherwise, where `s = (k₁ * k₂)⁻¹ * (m' + r * (x₁ * x₂))`. -/
theorem lindellWordParty1Finish_mem_support_lindellWordParty2Msg {q : ℕ} [Fact q.Prime]
    (d_p : Desc) (n B_ρ : ℕ) [NeZero B_ρ] (hguard : B_ρ * q + q ^ 2 ≤ d_p.modulus)
    (x₁ k₁ x₂ k₂ : (ZMod q)ˣ) (r m' : ZMod q) {cKey : List Bool}
    {c₃Opt : Option (List Bool)}
    (hcKey : cKey ∈ (ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus)
      (x₁ : ZMod q).val)).support)
    (hc₃ : c₃Opt ∈ (ProbComp.eval (lindellWordParty2Msg n (encNat d_p.modulus) q B_ρ cKey
      (x₂ : ZMod q).val (k₂ : ZMod q).val r.val m'.val)).support) :
    let s : ZMod q :=
      ((k₁ * k₂ : (ZMod q)ˣ) : ZMod q)⁻¹ * (m' + r * ((x₁ * x₂ : (ZMod q)ˣ) : ZMod q))
    c₃Opt.isSome = decide (r ≠ 0) ∧
    c₃Opt.bind (lindellWordParty1Finish (encProd encNat encNat (d_p.modulus, d_p.totient)) q
      (k₁ : ZMod q).val) =
      if r ≠ 0 ∧ s ≠ 0 then some s.val else none := by
  intro s
  by_cases hr : r = 0
  · subst hr
    rw [ZMod.val_zero, lindellWordParty2Msg_eval_zero_r, PMF.mem_support_pure_iff] at hc₃
    simp [hc₃]
  · obtain ⟨r_key, hr_key, rfl⟩ := Paillier.exists_of_mem_support_encrypt hcKey
    have hN0 : d_p.modulus ≠ 0 := NeZero.ne _
    have hB : 0 < B_ρ := NeZero.pos B_ρ
    simp only [lindellWordParty2Msg, lindellWordMtilde_eq, lindellWordVtilde_eq k₂ x₂ hr,
      ofBits_encNat, beq_self_eq_true,
      Paillier.validCiphertext_encNat d_p.one_lt_modulus (Paillier.ciphertext_lt hN0 _ _)
        (Paillier.coprime_ciphertext hr_key),
      hB, decide_true, Bool.and_self, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_sampleModNat] at hc₃
    supp_cases hc₃ with ⟨_, ⟨xρ, rfl⟩, ctShift, hctShift, rfl⟩
    obtain ⟨r₃, hr₃, rfl⟩ := Paillier.exists_of_mem_support_encrypt hctShift
    rw [lindellWordScaleAddC3_eq_encNat_val d_p.one_lt_modulus
      (Paillier.ciphertext_lt hN0 _ _) (Paillier.coprime_ciphertext hr_key)
      (Paillier.ciphertext_lt hN0 _ _) (Paillier.coprime_ciphertext hr₃)
      (lindellVtilde_pos k₂ x₂ hr)]
    simp only [hr, ne_eq, not_false_eq_true, decide_true, true_and, Option.isSome_some,
      Option.bind_some, lindellWordParty1Finish, ite_eq_left (unit_val_bounds k₁),
      Paillier.decrypt_encNat, d_p.totient_eq]
    rw [Paillier.decryptNat_eq d_p.one_lt_modulus d_p.coprime_totient (ZMod.val_lt _)
      (hr₃.mul_left (hr_key.pow_left (lindellVtilde k₂ x₂ r)))
      (m := xρ.val % B_ρ * q + lindellMtilde k₂ m' +
        lindellVtilde k₂ x₂ r * (x₁ : ZMod q).val) (by
        simp only [ZMod.natCast_zmod_val, Paillier.natCast_ciphertext hN0,
          Nat.cast_mul, Nat.cast_pow]
        rw [mul_pow (M := ZMod (d_p.modulus ^ 2)), mul_pow (M := ZMod (d_p.modulus ^ 2)),
          ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (x₁ : ZMod q).val, mul_comm d_p.modulus,
          pow_add]
        ring),
      Option.map_some, Option.bind_some, ofBits_encNat,
      Nat.mod_eq_of_lt (lindell_mta_no_wraparound (mTilde := lindellMtilde k₂ m')
        (vTilde := lindellVtilde k₂ x₂ r) ⟨xρ.val % B_ρ, Nat.mod_lt _ hB⟩
        (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) hguard)]
    have hs_eq : PrimeOrderGroupFamily.invModNat q (k₁ : ZMod q).val *
        ((xρ.val % B_ρ * q + lindellMtilde k₂ m' +
          lindellVtilde k₂ x₂ r * (x₁ : ZMod q).val) % q) % q = s.val := by
      rw [← ZMod.val_natCast]
      simp only [s, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, invModNat_unit_cast,
        ZMod.natCast_self, mul_zero, zero_add, lindellMtilde, lindellVtilde,
        ZMod.natCast_zmod_val, Units.val_mul, mul_inv]
      congr 1
      ring
    rw [hs_eq]
    by_cases hs : s = 0
    · simp [hs]
    · simp [hs, (ZMod.val_pos.mpr hs).ne']

end WordSigning

/-! ### 2. Parameter Schedule and Word-Level Corrupt-Party-1 Statistical Simulation -/

section WordScheduleAndParty1

/-- Deterministic polynomial-time parameter schedule for word-level Lindell '17 sessions over a
`PrimeOrderGroupFamily`, parameterized by security parameter `n` and public group parameters
`d : F.Desc` (matching `PrimeOrderGroupFamily.DiscreteLog`, without requiring deterministic
polynomial-time prime generation). The blinding bound `blindingBound n d` is encoded in binary
(`encNat`) so exponentially large blinding ranges (such as `q * 2 ^ n`) remain polynomial-time
computable. -/
structure LindellWordSchedule (F : PrimeOrderGroupFamily) where
  /-- Polynomial-time word projection representing the ECDSA `x`-coordinate map `rx` on encoded
  group elements (read modulo `F.order d`). -/
  rxWord : F.Desc → List Bool → ℕ
  /-- Blinding bound `B_ρ` at security parameter `n` and group `d` (positive, binary-encoded). -/
  blindingBound : ℕ → F.Desc → ℕ
  /-- Hashed message scalar `m'` at security parameter `n` and group `d`. -/
  msg : ℕ → F.Desc → ℕ
  /-- Corrupt party's fixed secret key share (nonzero modulo `F.order d`). -/
  corruptKeyShare : ℕ → F.Desc → ℕ
  /-- Corrupt party's fixed ephemeral nonce share (nonzero modulo `F.order d`). -/
  corruptNonceShare : ℕ → F.Desc → ℕ
  /-- Blinding bound is positive at every security parameter and group description. -/
  blindingBound_pos : ∀ n d, 0 < blindingBound n d
  /-- Corrupt key share is nonzero modulo the prime group order. -/
  corruptKeyShare_ne_zero : ∀ n d, ((corruptKeyShare n d : ℕ) : ZMod (F.order d)) ≠ 0
  /-- Corrupt nonce share is nonzero modulo the prime group order. -/
  corruptNonceShare_ne_zero : ∀ n d, ((corruptNonceShare n d : ℕ) : ZMod (F.order d)) ≠ 0
  /-- `rxWord` is computable in polynomial time. -/
  computableInPolyTime_rxWord :
    ComputableInPolyTime (fun p : F.Desc × List Bool => rxWord p.1 p.2)
      (encProd F.encDesc encBits) encNat
  /-- Blinding bound is computable in polynomial time from unary `n` and `d` (binary output). -/
  computableInPolyTime_blindingBound :
    ComputableInPolyTime (fun p : ℕ × F.Desc => blindingBound p.1 p.2)
      (encProd encUnary F.encDesc) encNat
  /-- Message hash is computable in polynomial time from unary `n` and `d`. -/
  computableInPolyTime_msg :
    ComputableInPolyTime (fun p : ℕ × F.Desc => msg p.1 p.2)
      (encProd encUnary F.encDesc) encNat
  /-- Corrupt key share is computable in polynomial time from unary `n` and `d`. -/
  computableInPolyTime_corruptKeyShare :
    ComputableInPolyTime (fun p : ℕ × F.Desc => corruptKeyShare p.1 p.2)
      (encProd encUnary F.encDesc) encNat
  /-- Corrupt nonce share is computable in polynomial time from unary `n` and `d`. -/
  computableInPolyTime_corruptNonceShare :
    ComputableInPolyTime (fun p : ℕ × F.Desc => corruptNonceShare p.1 p.2)
      (encProd encUnary F.encDesc) encNat

instance {F : PrimeOrderGroupFamily} (cfg : LindellWordSchedule F) (n : ℕ) (d : F.Desc) :
    NeZero (cfg.blindingBound n d) := ⟨(cfg.blindingBound_pos n d).ne'⟩

/-- Composition rule: `cfg.blindingBound` on computed `(n, d)` is computable in polynomial time. -/
@[fun_prop] theorem LindellWordSchedule.computableInPolyTime_blindingBound_comp
    {F : PrimeOrderGroupFamily} (cfg : LindellWordSchedule F) {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc) :
    ComputableInPolyTime (fun a => cfg.blindingBound (n a) (d a)) enc encNat :=
  cfg.computableInPolyTime_blindingBound.comp (hn.prod hd)

/-- Composition rule: `cfg.msg` on computed `(n, d)` is computable in polynomial time. -/
@[fun_prop] theorem LindellWordSchedule.computableInPolyTime_msg_comp
    {F : PrimeOrderGroupFamily} (cfg : LindellWordSchedule F) {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc) :
    ComputableInPolyTime (fun a => cfg.msg (n a) (d a)) enc encNat :=
  cfg.computableInPolyTime_msg.comp (hn.prod hd)

/-- Composition rule: `cfg.corruptKeyShare` on computed `(n, d)` is computable in polynomial time.
-/
@[fun_prop] theorem LindellWordSchedule.computableInPolyTime_corruptKeyShare_comp
    {F : PrimeOrderGroupFamily} (cfg : LindellWordSchedule F) {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc) :
    ComputableInPolyTime (fun a => cfg.corruptKeyShare (n a) (d a)) enc encNat :=
  cfg.computableInPolyTime_corruptKeyShare.comp (hn.prod hd)

/-- Composition rule: `cfg.corruptNonceShare` on computed `(n, d)` is computable in polynomial
time. -/
@[fun_prop] theorem LindellWordSchedule.computableInPolyTime_corruptNonceShare_comp
    {F : PrimeOrderGroupFamily} (cfg : LindellWordSchedule F) {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc) :
    ComputableInPolyTime (fun a => cfg.corruptNonceShare (n a) (d a)) enc encNat :=
  cfg.computableInPolyTime_corruptNonceShare.comp (hn.prod hd)

/-- The `rx` projection induced by `cfg.rxWord` on group elements of `F.Carrier d`. -/
@[expose] def LindellWordSchedule.rx {F : PrimeOrderGroupFamily} (cfg : LindellWordSchedule F)
    (d : F.Desc) (P : F.Carrier d) : ZMod (F.order d) :=
  (cfg.rxWord d (F.encode d P) : ZMod (F.order d))

/-- Number of nonzero session nonces `k ∈ (ZMod (F.order d))ˣ` whose ECDSA `x`-coordinate
projection vanishes (`cfg.rx d (k • g) = 0`). -/
@[expose] noncomputable def LindellWordSchedule.rxZeroCard {F : PrimeOrderGroupFamily}
    (cfg : LindellWordSchedule F) (d : F.Desc) : ℕ :=
  (Finset.univ.filter fun k : (ZMod (F.order d))ˣ =>
    cfg.rx d ((k : ZMod (F.order d)) • F.generator d) = 0).card

/-- Corrupt key share of `cfg` at `(n, d)` as a unit in `(ZMod (F.order d))ˣ`. -/
@[expose] def LindellWordSchedule.corruptKeyUnit {F : PrimeOrderGroupFamily}
    (cfg : LindellWordSchedule F) (n : ℕ) (d : F.Desc) : (ZMod (F.order d))ˣ :=
  Units.mk0 (cfg.corruptKeyShare n d : ZMod (F.order d)) (cfg.corruptKeyShare_ne_zero n d)

/-- Corrupt nonce share of `cfg` at `(n, d)` as a unit in `(ZMod (F.order d))ˣ`. -/
@[expose] def LindellWordSchedule.corruptNonceUnit {F : PrimeOrderGroupFamily}
    (cfg : LindellWordSchedule F) (n : ℕ) (d : F.Desc) : (ZMod (F.order d))ˣ :=
  Units.mk0 (cfg.corruptNonceShare n d : ZMod (F.order d)) (cfg.corruptNonceShare_ne_zero n d)

/-- Canonical `ZMod q` representative of `cfg.corruptKeyShare n d % q`. -/
private theorem LindellWordSchedule.corruptKeyShare_mod_eq {F : PrimeOrderGroupFamily}
    (cfg : LindellWordSchedule F) (n : ℕ) (d : F.Desc) :
    cfg.corruptKeyShare n d % F.order d = (cfg.corruptKeyUnit n d : ZMod (F.order d)).val := by
  simp only [LindellWordSchedule.corruptKeyUnit, Units.val_mk0, ZMod.val_natCast]

/-- Canonical `ZMod q` representative of `cfg.corruptNonceShare n d % q`. -/
private theorem LindellWordSchedule.corruptNonceShare_mod_eq {F : PrimeOrderGroupFamily}
    (cfg : LindellWordSchedule F) (n : ℕ) (d : F.Desc) :
    cfg.corruptNonceShare n d % F.order d = (cfg.corruptNonceUnit n d : ZMod (F.order d)).val := by
  simp only [LindellWordSchedule.corruptNonceUnit, Units.val_mk0, ZMod.val_natCast]

/-- Canonical `ZMod q` representative of `cfg.rxWord d (F.encode d P) % F.order d`. -/
private theorem LindellWordSchedule.rxWord_mod_eq {F : PrimeOrderGroupFamily}
    (cfg : LindellWordSchedule F) (d : F.Desc) (P : F.Carrier d) :
    cfg.rxWord d (F.encode d P) % F.order d = (cfg.rx d P).val := by
  simp only [LindellWordSchedule.rx, ZMod.val_natCast]

/-- Word-level Corrupt-Party-1 view including Party 1's Paillier key pair `(paillierPk, paillierSk)`
and `cKey`, public ECDSA points, resulting signature `(sigR, sigS)` (`none` on `r = 0` or `s = 0`
abort), and Party 2's optional ciphertext `c3` (`none` on invalid or degenerate inputs). -/
@[ext] structure LindellParty1WordView where
  /-- Encoded Paillier public key `encNat N`. -/
  paillierPk : List Bool
  /-- Encoded Paillier secret key `encProd encNat encNat (N, φ(N))`. -/
  paillierSk : List Bool
  /-- Party 1's key ciphertext `c_key`. -/
  cKey : List Bool
  /-- Encoded joint public key `Q`. -/
  pk : List Bool
  /-- Encoded Party 2 key share `Q₂`. -/
  pk2 : List Bool
  /-- Encoded joint nonce point `R`. -/
  noncePoint : List Bool
  /-- Encoded Party 2 nonce share `R₂`. -/
  noncePoint2 : List Bool
  /-- Signature `r`-coordinate modulo `q`. -/
  sigR : ℕ
  /-- Validated nonzero signature `s`-coordinate modulo `q` (`none` on abort). -/
  sigS : Option ℕ
  /-- Party 2's Paillier ciphertext `c₃` (`none` on abort). -/
  c3 : Option (List Bool)

/-- Canonical framed bit-string encoding of `LindellParty1WordView`. -/
enc_structure encLindellParty1WordView : LindellParty1WordView where
  paillierPk : encBits,
  paillierSk : encBits,
  cKey : encBits,
  pk : encBits,
  pk2 : encBits,
  noncePoint : encBits,
  noncePoint2 : encBits,
  sigR : encNat,
  sigS : (encOption encNat),
  c3 : (encOption encBits)

/-- Word-level PPT simulated ciphertext `c₃` for Corrupt Party 1: validates canonical Paillier
public key `pk = encNat N` (`1 < N`), `0 < B_ρ`, and canonical unit `k₁ ∈ [1, q - 1]` coprime to
`q`, then draws `ρ` via `sampleModNat`, encrypts `ρ * q + (k₁ * s) mod q` with `Paillier.encrypt`,
and wraps the result in `some` (returning `pure none` on malformed parameters). -/
@[expose] noncomputable def lindellWordParty1SimC3 (n : ℕ) (pk : List Bool) (q B_ρ k₁ s : ℕ) :
    ProbComp (Option (List Bool)) :=
  let N := ofBits pk
  if (encNat N == pk) && decide (1 < N ∧ 0 < B_ρ ∧ 0 < k₁ ∧ k₁ < q ∧ k₁.Coprime q) then do
    let ρ ← ProbComp.sampleModNat (n + (encNat B_ρ).length) B_ρ
    let ct ← Paillier.encrypt n pk (ρ * q + k₁ * s % q)
    return some ct
  else
    return none

@[local fun_prop]
private theorem isPPTOn_lindellWordParty1SimC3 {α : Type} {enc : α ↪ List Bool}
    {n q B_ρ k₁ s : α → ℕ} {pk : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hpk : ComputableInPolyTime pk enc encBits)
    (hq : ComputableInPolyTime q enc encNat) (hB : ComputableInPolyTime B_ρ enc encNat)
    (hk₁ : ComputableInPolyTime k₁ enc encNat) (hs : ComputableInPolyTime s enc encNat) :
    IsPPTOn enc (encOption encBits)
      (fun a => lindellWordParty1SimC3 (n a) (pk a) (q a) (B_ρ a) (k₁ a) (s a)) := by
  have _ := @isPPTOn_sampleModNat
  have _ := Paillier.isPPTOn_encrypt
  have _ : ComputableInPolyTime (fun a => (encNat (ofBits (pk a)) : List Bool)) enc encBits :=
    (by realize_ppt : ComputableInPolyTime (fun a => ofBits (pk a)) enc encNat).encoding_comp
  realize_ppt [lindellWordParty1SimC3, Nat.Coprime]

/-- Word-level Corrupt-Party-1 real session view given public group parameters `d`, Party 1's key
pair `(pk, sk)`, and `cKey`: honest Party 2 samples `(x₂, k₂)` via `F.sampleNonzeroExp`, computes
`c₃` via `lindellWordParty2Msg`, and Party 1 decrypts and finishes `s` via
`lindellWordParty1Finish`. -/
@[expose] noncomputable def lindellWordParty1RealView (F : PrimeOrderGroupFamily)
    (cfg : LindellWordSchedule F) (n : ℕ) (d : F.Desc) (pk sk cKey : List Bool) :
    ProbComp LindellParty1WordView := do
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let x₁ := cfg.corruptKeyShare n d % q
  let k₁ := cfg.corruptNonceShare n d % q
  let m' := cfg.msg n d % q
  let x₂ ← F.sampleNonzeroExp n d
  let k₂ ← F.sampleNonzeroExp n d
  let pkWord := F.smul (d, x₁ * x₂ % q, gWord)
  let pk2Word := F.smul (d, x₂, gWord)
  let nonceWord := F.smul (d, k₁ * k₂ % q, gWord)
  let nonce2Word := F.smul (d, k₂, gWord)
  let r := cfg.rxWord d nonceWord % q
  let c₃ ← lindellWordParty2Msg n pk q (cfg.blindingBound n d) cKey x₂ k₂ r m'
  let s := c₃.bind (lindellWordParty1Finish sk q k₁)
  return ⟨pk, sk, cKey, pkWord, pk2Word, nonceWord, nonce2Word, r, s, c₃⟩

/-- Secret-hiding word-level ideal ECDSA signing functionality: given public group parameters `d`,
samples a secret signing key `x` and ephemeral nonce `k` via `F.sampleNonzeroExp`, computes the
public key word `Q = x • g` and optional validated signature `ecdsaWordSign q x k r m'`, and
outputs only the public pair `(pkWord, sig)` (`none` on `r = 0 ∨ s = 0` abort), hiding `x`, `k`,
and the nonce point from the simulator. -/
@[expose] noncomputable def ecdsaWordIdeal (F : PrimeOrderGroupFamily)
    (cfg : LindellWordSchedule F) (n : ℕ) (d : F.Desc) :
    ProbComp (List Bool × Option (ℕ × ℕ)) := do
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let x ← F.sampleNonzeroExp n d
  let k ← F.sampleNonzeroExp n d
  let pkWord := F.smul (d, x, gWord)
  let nonceWord := F.smul (d, k, gWord)
  let r := cfg.rxWord d nonceWord % q
  return (pkWord, ecdsaWordSign q x k r (cfg.msg n d % q))

/-- Public and corrupt-party input bundle for the standalone semi-honest Corrupt-Party-1
simulator `lindellWordSemiHonestParty1Sim`: security parameter `secParam`, public group parameters
`desc`, Party 1's Paillier key pair `(paillierPk, paillierSk)` and key ciphertext `cKey`, and the
ideal ECDSA functionality's public output `(pk, sig)`. -/
@[ext] structure LindellParty1SimInput (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter `n`. -/
  secParam : ℕ
  /-- Public prime-order group parameters `d`. -/
  desc : F.Desc
  /-- Encoded Paillier public key `encNat N`. -/
  paillierPk : List Bool
  /-- Encoded Paillier secret key `encProd encNat encNat (N, φ(N))`. -/
  paillierSk : List Bool
  /-- Party 1's key ciphertext `c_key`. -/
  cKey : List Bool
  /-- Encoded joint ECDSA public key `Q`. -/
  pk : List Bool
  /-- Optional ideal ECDSA signature `(r, s)` (`none` on abort). -/
  sig : Option (ℕ × ℕ)

/-- Canonical framed bit-string encoding of `LindellParty1SimInput F`: unary `secParam`,
`F.encDesc` for `desc`, framed `encBits` for `paillierPk`, `paillierSk`, `cKey`, and `pk`, and
`encOption (encProd encNat encNat)` for `sig`. -/
enc_structure encLindellParty1SimInput (F : PrimeOrderGroupFamily) : LindellParty1SimInput F where
  secParam : encUnary,
  desc : F.encDesc,
  paillierPk : encBits,
  paillierSk : encBits,
  cKey : encBits,
  pk : encBits,
  sig : (encOption (encProd encNat encNat))

/-- Standalone secret-free PPT semi-honest Corrupt-Party-1 simulator: given only Corrupt Party 1's
inputs `(n, d, pk, sk, cKey)` and the public ideal ECDSA output `(pkWord, sig)` (with no access to
secret key `x` or session nonce `k`), sets `Q₂ = x₁⁻¹ • Q`; on valid `sig = some (r, s)`
(`0 < r < q ∧ 0 < s < q`) recovers the nonce point `R` via `ecdsaWordRecoverNoncePoint` (`F.add`
and `F.smul`), sets `R₂ = k₁⁻¹ • R`, and samples `c₃` via `lindellWordParty1SimC3`; otherwise
outputs a deterministic abort view (`noncePoint = noncePoint2 = F.encode d 0`, `sigR = 0`,
`sigS = none`, `c3 = none`). -/
@[expose] noncomputable def lindellWordSemiHonestParty1Sim (F : PrimeOrderGroupFamily)
    (cfg : LindellWordSchedule F) (n : ℕ) (d : F.Desc) (pk sk cKey pkWord : List Bool)
    (sig : Option (ℕ × ℕ)) : ProbComp LindellParty1WordView := do
  let q := F.order d
  let x₁ := cfg.corruptKeyShare n d % q
  let k₁ := cfg.corruptNonceShare n d % q
  let m' := cfg.msg n d % q
  let pk2Word := F.smul (d, PrimeOrderGroupFamily.invModNat q x₁, pkWord)
  match sig with
  | some (r, s) =>
    if 0 < r ∧ r < q ∧ 0 < s ∧ s < q then
      let nonceWord := ecdsaWordRecoverNoncePoint F d pkWord m' r s
      let nonce2Word := F.smul (d, PrimeOrderGroupFamily.invModNat q k₁, nonceWord)
      let c₃ ← lindellWordParty1SimC3 n pk q (cfg.blindingBound n d) k₁ s
      return ⟨pk, sk, cKey, pkWord, pk2Word, nonceWord, nonce2Word, r, some s, c₃⟩
    else
      let zeroWord := F.smul (d, 0, F.encode d (F.generator d))
      return ⟨pk, sk, cKey, pkWord, pk2Word, zeroWord, zeroWord, 0, none, none⟩
  | none =>
    let zeroWord := F.smul (d, 0, F.encode d (F.generator d))
    return ⟨pk, sk, cKey, pkWord, pk2Word, zeroWord, zeroWord, 0, none, none⟩

/-- Factored semi-honest Corrupt-Party-1 ideal-world view: runs the secret-hiding ideal ECDSA
functionality `ecdsaWordIdeal` on public `d` to obtain `(pkWord, sig)` and invokes the standalone
secret-free simulator `lindellWordSemiHonestParty1Sim`. -/
@[expose] noncomputable def lindellWordParty1SimView (F : PrimeOrderGroupFamily)
    (cfg : LindellWordSchedule F) (n : ℕ) (d : F.Desc) (pk sk cKey : List Bool) :
    ProbComp LindellParty1WordView := do
  let (pkWord, sig) ← ecdsaWordIdeal F cfg n d
  lindellWordSemiHonestParty1Sim F cfg n d pk sk cKey pkWord sig

/-- Word-level semi-honest Corrupt-Party-1 real view ensemble encoded as `(d, v)` bit words,
drawing public group parameters `d ← setup n`, an honest Paillier key pair
`(pk, sk) ← Paillier.keyGen gen n`, and honest ciphertext
`cKey ← Paillier.encrypt n pk (x₁ % q)`. -/
@[expose] noncomputable def lindellWordParty1RealEnsemble (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (gen : ℕ → ProbComp Desc) (cfg : LindellWordSchedule F) (n : ℕ) :
    PMF (List Bool) :=
  (setup n).bind fun d =>
    ProbComp.eval do
      let (pk, sk) ← Paillier.keyGen gen n
      let cKey ← Paillier.encrypt n pk (cfg.corruptKeyShare n d % F.order d)
      let v ← lindellWordParty1RealView F cfg n d pk sk cKey
      return encProd F.encDesc encLindellParty1WordView (d, v)

/-- Word-level semi-honest Corrupt-Party-1 simulated view ensemble encoded as `(d, v)` bit words,
drawing public group parameters `d ← setup n`, an honest Paillier key pair
`(pk, sk) ← Paillier.keyGen gen n`, and honest ciphertext
`cKey ← Paillier.encrypt n pk (x₁ % q)`, and running the factored ideal world
`ecdsaWordIdeal >>= lindellWordSemiHonestParty1Sim` (via `lindellWordParty1SimView`). -/
@[expose] noncomputable def lindellWordParty1SimEnsemble (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (gen : ℕ → ProbComp Desc) (cfg : LindellWordSchedule F) (n : ℕ) :
    PMF (List Bool) :=
  (setup n).bind fun d =>
    ProbComp.eval do
      let (pk, sk) ← Paillier.keyGen gen n
      let cKey ← Paillier.encrypt n pk (cfg.corruptKeyShare n d % F.order d)
      let v ← lindellWordParty1SimView F cfg n d pk sk cKey
      return encProd F.encDesc encLindellParty1WordView (d, v)

/-- `lindellWordSemiHonestParty1Sim` is uniform strict PPT in `LindellParty1SimInput F`,
reconstructing the view solely from public `(d, pkWord, sig)` and Corrupt Party 1's inputs without
access to the secret key `x` or session nonce `k`. -/
theorem isPPTOn_lindellWordSemiHonestParty1Sim (F : PrimeOrderGroupFamily)
    (cfg : LindellWordSchedule F) :
    IsPPTOn (encLindellParty1SimInput F) encLindellParty1WordView
      (fun inp : LindellParty1SimInput F =>
        lindellWordSemiHonestParty1Sim F cfg inp.secParam inp.desc inp.paillierPk inp.paillierSk
          inp.cKey inp.pk inp.sig) := by
  let isValid (inp : LindellParty1SimInput F) : Prop :=
    inp.sig.elim false (fun _ => true) = true ∧ 0 < (inp.sig.getD (0, 0)).1 ∧
      (inp.sig.getD (0, 0)).1 < F.order inp.desc ∧
      0 < (inp.sig.getD (0, 0)).2 ∧ (inp.sig.getD (0, 0)).2 < F.order inp.desc
  have hsig : ComputableInPolyTime (fun inp : LindellParty1SimInput F => inp.sig)
      (encLindellParty1SimInput F) (encOption (encProd encNat encNat)) := by realize_ppt
  have hpair := hsig.optionGetDWithInput (.const (0, 0))
  have _ := hsig.optionElimWithInput (encC := encBool) (.const false) (body := fun _ _ => true)
    (.const true)
  have hvalid : ComputableInPolyTime (fun inp : LindellParty1SimInput F => decide (isValid inp))
      (encLindellParty1SimInput F) encBool := by
    dsimp only [isValid]
    realize_ppt
  have hc3 : IsPPTOn (encLindellParty1SimInput F) (encOption encBits)
      (fun inp : LindellParty1SimInput F =>
        if isValid inp then lindellWordParty1SimC3 inp.secParam inp.paillierPk (F.order inp.desc)
          (cfg.blindingBound inp.secParam inp.desc)
          (cfg.corruptNonceShare inp.secParam inp.desc % F.order inp.desc)
          (inp.sig.getD (0, 0)).2 else pure none) :=
    IsPPTOn.ite hvalid (isPPTOn_lindellWordParty1SimC3 (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) hpair.snd')
      (ComputableInPolyTime.const none).isPPTOn
  have _ := hpair.comp (.fst (encLindellParty1SimInput F) (encOption encBits))
  have hasm : ComputableInPolyTime (fun q : LindellParty1SimInput F × Option (List Bool) =>
      let inp := q.1
      let d := inp.desc
      let qOrd := F.order d
      let rs := inp.sig.getD (0, 0)
      let pk2 := F.smul (d, PrimeOrderGroupFamily.invModNat qOrd
        (cfg.corruptKeyShare inp.secParam d % qOrd), inp.pk)
      let z := F.smul (d, 0, F.encode d (F.generator d))
      if isValid inp then
        let nonce := ecdsaWordRecoverNoncePoint F d inp.pk (cfg.msg inp.secParam d % qOrd) rs.1 rs.2
        LindellParty1WordView.mk inp.paillierPk inp.paillierSk inp.cKey inp.pk pk2 nonce
          (F.smul (d, PrimeOrderGroupFamily.invModNat qOrd
            (cfg.corruptNonceShare inp.secParam d % qOrd), nonce)) rs.1 (some rs.2) q.2
      else
        LindellParty1WordView.mk inp.paillierPk inp.paillierSk inp.cKey inp.pk pk2 z z 0 none none)
      (encProd (encLindellParty1SimInput F) (encOption encBits)) encLindellParty1WordView :=
    ComputableInPolyTime.ite_decide (hvalid.comp (.fst _ _))
      (encLindellParty1WordView_mk_polyTime (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (by realize_ppt) (by realize_ppt))
      (encLindellParty1WordView_mk_polyTime (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (.const 0)
        (.const none) (.const none))
  exact (hc3.keep_input.map hasm).congr fun ⟨n, d, pk, sk, cKey, pkWord, sig⟩ => by
    rcases sig with _ | ⟨r, s⟩
    · simp only [lindellWordSemiHonestParty1Sim, isValid, Option.elim_none, Bool.false_eq_true,
        false_and, ↓reduceIte, pmf_norm]
    · simp only [lindellWordSemiHonestParty1Sim, isValid, Option.elim_some, Option.getD_some,
        true_and]
      split_ifs with h
      · simp only [pmf_norm, ← PMF.bind_pure_comp, Function.comp_def, Option.elim_some,
          Option.getD_some, true_and, h, ↓reduceIte]
      · simp only [pmf_norm, Option.elim_some, Option.getD_some, true_and, h, ↓reduceIte]

/-- Blinding with `sampleModNat (n + |B_ρ|) B_ρ` followed by `Paillier.encrypt` is within
`6 / 2 ^ n` (`1 / 2 ^ n` from `sampleModNat` plus `5 / 2 ^ n` from `Paillier.encrypt`) of
uniform `Fin B_ρ` blinding followed by encoded `paillierEncrypt`. -/
private theorem closeTo_sampleModNat_paillierEncrypt (d_p : Desc) (n q B_ρ m : ℕ) [NeZero B_ρ]
    (hsize : n ≤ d_p.p.size ∧ n ≤ d_p.q.size) :
    CloseTo
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat B_ρ).length) B_ρ)).bind fun ρ =>
        ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus) (ρ * q + m)))
      (((PMF.uniformOfFintype (Fin B_ρ)).map Fin.val).bind fun ρ =>
        (ProbComp.eval (paillierEncrypt d_p.modulus ((ρ * q + m : ℕ) : ZMod d_p.modulus))).map
          fun c : (ZMod (d_p.modulus ^ 2))ˣ => encNat (c : ZMod (d_p.modulus ^ 2)).val)
      (6 / 2 ^ n) := by
  refine (((Game.closeTo_iff_forall_advantage_bind_le (ε := (1 : ℝ≥0) / 2 ^ n)).2 fun test => by
      simpa only [PMF.bind_map, Function.comp_def, PMF.uniformOfFintype_fin_bind] using
        Game.advantage_sampleModNat_zmod_le B_ρ n test).bind fun ρ _ =>
    Paillier.closeTo_encrypt_paillierEncrypt d_p n (ρ * q + m) hsize).mono (le_of_eq ?_)
  simp only [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
    ENNReal.coe_ofNat, ← ENNReal.add_div]
  norm_num

/-- Statistical closeness bridge for Party 2's word-level ciphertext `lindellWordParty2Msg` vs
`lindellWordParty1SimC3` (tracked in #13744): for any nonzero `r ≠ 0`, bridging both sides to the
algebraic Paillier ciphertext laws via `Paillier.closeTo_encrypt_paillierEncrypt` and applying
`lindell_party1_c3_stat_sim_le` yields error at most `q / B_ρ + 12 / 2 ^ n` (and at `B_ρ = 0`,
both sides deterministically abort to `PMF.pure none`). -/
theorem closeTo_lindellWordParty2Msg_simC3 {q : ℕ} [Fact q.Prime] (d_p : Desc) (n B_ρ : ℕ)
    (hsize : n ≤ d_p.p.size ∧ n ≤ d_p.q.size)
    (x₁ k₁ x₂ k₂ : (ZMod q)ˣ) (r m' : ZMod q) (hr : r ≠ 0) {cKey : List Bool}
    (hcKey : cKey ∈ (ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus)
      (x₁ : ZMod q).val)).support) :
    let s : ZMod q :=
      ((k₁ * k₂ : (ZMod q)ˣ) : ZMod q)⁻¹ * (m' + r * ((x₁ * x₂ : (ZMod q)ˣ) : ZMod q))
    CloseTo
      (ProbComp.eval (lindellWordParty2Msg n (encNat d_p.modulus) q B_ρ cKey
        (x₂ : ZMod q).val (k₂ : ZMod q).val r.val m'.val))
      (ProbComp.eval (lindellWordParty1SimC3 n (encNat d_p.modulus) q B_ρ
        (k₁ : ZMod q).val s.val))
      ((q : ℝ≥0∞) / B_ρ + 12 / 2 ^ n) := by
  intro s
  rcases eq_or_ne B_ρ 0 with rfl | hB0
  · rw [lindellWordParty2Msg, lindellWordMtilde_eq, lindellWordVtilde_eq k₂ x₂ hr,
      lindellWordParty1SimC3]
    simp only [lt_self_iff_false, and_false, false_and, decide_false, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
    exact (CloseTo.refl _).mono zero_le
  let _ : NeZero B_ρ := ⟨hB0⟩
  obtain ⟨r_key, hr_key, rfl⟩ := Paillier.exists_of_mem_support_encrypt hcKey
  let cKey_unit : (ZMod (d_p.modulus ^ 2))ˣ :=
    oneAddPowHom d_p.modulus (.ofAdd ((x₁ : ZMod q).val : ZMod d_p.modulus)) *
      powSelfHom d_p.modulus (ZMod.unitOfCoprime r_key hr_key)
  have hreal := (closeTo_sampleModNat_paillierEncrypt d_p n q B_ρ (lindellMtilde k₂ m') hsize).map
    (lindellWordScaleAddC3 (encNat d_p.modulus)
      (encNat (Paillier.ciphertext d_p.modulus (x₁ : ZMod q).val r_key)) · (lindellVtilde k₂ x₂ r))
  have hmid := (closeTo_of_dist_le (ε := (q : ℝ≥0) / B_ρ) (by
    simpa only [NNReal.coe_div, NNReal.coe_natCast] using
      lindell_party1_c3_stat_sim_le d_p.modulus B_ρ (x₁ := x₁) (c_key := cKey_unit)
        (mem_support_paillierEncrypt.2 ⟨ZMod.unitOfCoprime r_key hr_key, rfl⟩)
        x₂ k₁ k₂ r m')).map fun c : (ZMod (d_p.modulus ^ 2))ˣ =>
    some (encNat (c : ZMod (d_p.modulus ^ 2)).val)
  have hsim := ((closeTo_sampleModNat_paillierEncrypt d_p n q B_ρ ((k₁ : ZMod q) * s).val
    hsize).map Option.some).symm
  have hks : (k₁ : ZMod q).val * s.val % q = ((k₁ : ZMod q) * s).val := by
    rw [← ZMod.val_natCast (n := q), Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  simp only [lindellWordParty1SimC3, lindellWordParty2Msg, lindellWordMtilde_eq,
    lindellWordVtilde_eq k₂ x₂ hr, ofBits_encNat, beq_self_eq_true,
    decide_eq_true (And.intro d_p.one_lt_modulus (And.intro (NeZero.pos B_ρ) (unit_val_bounds k₁))),
    Paillier.validCiphertext_encNat d_p.one_lt_modulus (Paillier.ciphertext_lt (NeZero.ne _) _ _)
      (Paillier.coprime_ciphertext hr_key),
    decide_eq_true (NeZero.pos B_ρ), Bool.and_self, ↓reduceIte, hks, pmf_norm]
  simp only [lindellParty1SimC3, lindellParty1SimSPrime, ← PMF.bind_pure_comp, Function.comp_def,
    pmf_norm] at hreal hmid hsim
  refine ((hreal.trans (δ := (((q : ℝ≥0) / B_ρ : ℝ≥0) : ℝ≥0∞)) ?_).trans hsim).mono (le_of_eq ?_)
  · convert hmid using 1
    simp only [lindellParty1RealC3, paillierEncrypt, ProbComp.eval_uniform, lindellParty2Msg,
      ← PMF.bind_pure_comp, Function.comp_def, pmf_norm]
    refine congrArg _ (funext fun ρ => congrArg _ (funext fun r₃ => congrArg PMF.pure ?_))
    let cShift_unit : (ZMod (d_p.modulus ^ 2))ˣ :=
      oneAddPowHom d_p.modulus (.ofAdd (((ρ : ℕ) * q + lindellMtilde k₂ m' : ℕ) :
        ZMod d_p.modulus)) * powSelfHom d_p.modulus r₃
    rw [lindellWordScaleAddC3_eq_encNat_val d_p.one_lt_modulus
      (Paillier.ciphertext_lt (NeZero.ne _) _ _) (Paillier.coprime_ciphertext hr_key)
      (ZMod.val_lt (cShift_unit : ZMod (d_p.modulus ^ 2)))
      ((ZMod.val_coe_unit_coprime cShift_unit).coprime_dvd_right (dvd_pow_self _ two_ne_zero))
      (lindellVtilde_pos k₂ x₂ hr)]
    congr 3
    simp only [ZMod.natCast_zmod_val, Paillier.natCast_ciphertext (NeZero.ne _),
      lindellEvalC3, cKey_unit, cShift_unit, oneAddPowHom_apply, toAdd_ofAdd, ZMod.val_natCast,
      ← oneAddUnit_pow_mod, powSelfHom_apply, Units.val_mul, Units.val_pow_eq_pow_val,
      coe_oneAddUnit, coe_liftUnit, ZMod.coe_unitOfCoprime, ← ZMod.natCast_pow_self_mod]
    ring
  · simp only [ENNReal.coe_div (Nat.cast_ne_zero.mpr hB0), ENNReal.coe_natCast]
    rw [add_comm ((6 : ℝ≥0∞) / 2 ^ n), add_assoc, ← ENNReal.add_div]
    norm_num

/-- Word-level Corrupt-Party-1 real view continuation parameterized by natural scalars `(x₂, k₂)`.
-/
private noncomputable def party1RealRaw (F : PrimeOrderGroupFamily) (cfg : LindellWordSchedule F)
    (n : ℕ) (d : F.Desc) (pk sk cKey : List Bool) (x₂v k₂v : ℕ) : PMF LindellParty1WordView :=
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let nonceWord := F.smul (d, cfg.corruptNonceShare n d % q * k₂v % q, gWord)
  let r := cfg.rxWord d nonceWord % q
  ProbComp.eval do
    let c₃ ← lindellWordParty2Msg n pk q (cfg.blindingBound n d) cKey x₂v k₂v r (cfg.msg n d % q)
    return ⟨pk, sk, cKey, F.smul (d, cfg.corruptKeyShare n d % q * x₂v % q, gWord),
      F.smul (d, x₂v, gWord), nonceWord, F.smul (d, k₂v, gWord), r,
      c₃.bind (lindellWordParty1Finish sk q (cfg.corruptNonceShare n d % q)), c₃⟩

/-- Word-level Corrupt-Party-1 simulated view continuation parameterized by ideal-functionality
scalars `(x, k)` passed only through `ecdsaWordIdeal` and `lindellWordSemiHonestParty1Sim`. -/
private noncomputable def party1SimRaw (F : PrimeOrderGroupFamily) (cfg : LindellWordSchedule F)
    (n : ℕ) (d : F.Desc) (pk sk cKey : List Bool) (xv kv : ℕ) : PMF LindellParty1WordView :=
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let pkWord := F.smul (d, xv, gWord)
  let nonceWord := F.smul (d, kv, gWord)
  let r := cfg.rxWord d nonceWord % q
  ProbComp.eval (lindellWordSemiHonestParty1Sim F cfg n d pk sk cKey pkWord
    (ecdsaWordSign q xv kv r (cfg.msg n d % q)))

/-- Word-level Corrupt-Party-1 real view body at exact uniform `(x₂, k₂)`. -/
private noncomputable def party1RealBody (F : PrimeOrderGroupFamily) (cfg : LindellWordSchedule F)
    (n : ℕ) (d : F.Desc) (pk sk cKey : List Bool) (x₂ k₂ : (ZMod (F.order d))ˣ) :
    PMF LindellParty1WordView :=
  let x₁ := cfg.corruptKeyUnit n d
  let k₁ := cfg.corruptNonceUnit n d
  let m' : ZMod (F.order d) := (cfg.msg n d : ZMod (F.order d))
  let Q := lindellJointPublicKey (F.generator d) x₁ x₂
  let Q₂ := ecdsaPublicKey (F.generator d) x₂
  let R := ((k₁ * k₂ : (ZMod (F.order d))ˣ) : ZMod (F.order d)) • F.generator d
  let R₂ := (k₂ : ZMod (F.order d)) • F.generator d
  let r := cfg.rx d R
  let s := (ecdsaSign (F.generator d) (cfg.rx d) (x₁ * x₂) (k₁ * k₂) m').2
  let sOpt : Option ℕ := if r ≠ 0 ∧ s ≠ 0 then some s.val else none
  (ProbComp.eval (lindellWordParty2Msg n pk (F.order d) (cfg.blindingBound n d) cKey
    (x₂ : ZMod (F.order d)).val (k₂ : ZMod (F.order d)).val r.val m'.val)).map fun c₃ =>
    ⟨pk, sk, cKey, F.encode d Q, F.encode d Q₂, F.encode d R, F.encode d R₂, r.val, sOpt, c₃⟩

/-- Word-level Corrupt-Party-1 simulated view body at exact uniform `(x, k)`: reconstructs `R`
from `(pkWord, sig)` on `r ≠ 0 ∧ s ≠ 0`, and emits the deterministic abort view otherwise. -/
private noncomputable def party1SimBody (F : PrimeOrderGroupFamily) (cfg : LindellWordSchedule F)
    (n : ℕ) (d : F.Desc) (pk sk cKey : List Bool) (x k : (ZMod (F.order d))ˣ) :
    PMF LindellParty1WordView :=
  let x₁ := cfg.corruptKeyUnit n d
  let k₁ := cfg.corruptNonceUnit n d
  let m' : ZMod (F.order d) := (cfg.msg n d : ZMod (F.order d))
  let Q := ecdsaPublicKey (F.generator d) x
  let Q₂ := (x₁ : ZMod (F.order d))⁻¹ • Q
  let R := (k : ZMod (F.order d)) • F.generator d
  let R₂ := (k₁ : ZMod (F.order d))⁻¹ • R
  let r := cfg.rx d R
  let s := (ecdsaSign (F.generator d) (cfg.rx d) x k m').2
  if r ≠ 0 ∧ s ≠ 0 then
    (ProbComp.eval (lindellWordParty1SimC3 n pk (F.order d) (cfg.blindingBound n d)
      (k₁ : ZMod (F.order d)).val s.val)).map fun c₃ =>
      ⟨pk, sk, cKey, F.encode d Q, F.encode d Q₂, F.encode d R, F.encode d R₂,
        r.val, some s.val, c₃⟩
  else
    PMF.pure ⟨pk, sk, cKey, F.encode d Q, F.encode d Q₂, F.encode d 0, F.encode d 0, 0, none, none⟩

/-- Replacing two sequential `F.sampleNonzeroExp` draws by exact uniform `(ZMod q)ˣ` draws incurs
`CloseTo` error at most `2 / 2 ^ n`. -/
private theorem closeTo_two_unit_draws {α : Type} (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (k : ℕ → ℕ → PMF α) (k' : (ZMod (F.order d))ˣ → (ZMod (F.order d))ˣ → PMF α)
    (hk : ∀ a b : (ZMod (F.order d))ˣ,
      k (a : ZMod (F.order d)).val (b : ZMod (F.order d)).val = k' a b) :
    CloseTo
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b => k a b)
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun b => k' a b)
      (2 / 2 ^ n) := by
  have hu := (F.closeTo_sampleNonzeroExp_units n d).map ZMod.val
  rw [PMF.map_comp, (PMF.map_congr_on_support _ (ZMod.val ∘ Nat.cast) id fun r hr =>
    ZMod.val_natCast_of_lt (F.mem_support_sampleNonzeroExp n d hr).2).trans (PMF.map_id _),
    PMF.map_comp] at hu
  have h := hu.bind fun a _ => hu.bind_left (k a)
  simp only [PMF.bind_map, Function.comp_def, hk] at h
  refine h.mono (le_of_eq ?_)
  simp only [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
    ENNReal.coe_ofNat, ← ENNReal.add_div]
  norm_num

private theorem party1RealRaw_eq_body (F : PrimeOrderGroupFamily) (cfg : LindellWordSchedule F)
    (n : ℕ) (d : F.Desc) (d_p : Desc)
    (hguard : cfg.blindingBound n d * F.order d + (F.order d) ^ 2 ≤ d_p.modulus)
    {cKey : List Bool}
    (hcKey : cKey ∈ (ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus)
      (cfg.corruptKeyUnit n d : ZMod (F.order d)).val)).support)
    (x₂ k₂ : (ZMod (F.order d))ˣ) :
    party1RealRaw F cfg n d (encNat d_p.modulus)
        (encProd encNat encNat (d_p.modulus, d_p.totient)) cKey
        (x₂ : ZMod (F.order d)).val (k₂ : ZMod (F.order d)).val =
      party1RealBody F cfg n d (encNat d_p.modulus)
        (encProd encNat encNat (d_p.modulus, d_p.totient)) cKey x₂ k₂ := by
  simp only [party1RealRaw, party1RealBody, cfg.corruptKeyShare_mod_eq,
    cfg.corruptNonceShare_mod_eq, ← ZMod.val_natCast, F.smul_encode, Nat.cast_mul,
    ZMod.natCast_zmod_val, Units.val_mul, cfg.rxWord_mod_eq, lindellJointPublicKey,
    ecdsaPublicKey, ecdsaSign, ← PMF.bind_pure_comp, Function.comp_def, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun c₃ hc₃ => ?_
  have hfin := (lindellWordParty1Finish_mem_support_lindellWordParty2Msg d_p n
    (cfg.blindingBound n d) hguard (cfg.corruptKeyUnit n d) (cfg.corruptNonceUnit n d)
    x₂ k₂ _ ((cfg.msg n d : ℕ) : ZMod (F.order d)) hcKey hc₃).2
  simp only [Units.val_mul] at hfin
  rw [hfin]
  congr 2

private theorem party1SimRaw_eq_body (F : PrimeOrderGroupFamily) (cfg : LindellWordSchedule F)
    (n : ℕ) (d : F.Desc) (pk sk cKey : List Bool) (x k : (ZMod (F.order d))ˣ) :
    party1SimRaw F cfg n d pk sk cKey
        (x : ZMod (F.order d)).val (k : ZMod (F.order d)).val =
      party1SimBody F cfg n d pk sk cKey x k := by
  simp only [party1SimRaw, party1SimBody, lindellWordSemiHonestParty1Sim, ecdsaPublicKey,
    cfg.corruptKeyShare_mod_eq, cfg.corruptNonceShare_mod_eq, ← ZMod.val_natCast (n := F.order d)
    (cfg.msg n d), F.smul_encode, ZMod.natCast_zmod_val, invModNat_unit_cast, cfg.rxWord_mod_eq,
    ecdsaWordSign_eq, Nat.cast_zero, zero_smul]
  by_cases h : cfg.rx d (k.val • F.generator d) ≠ 0 ∧
      (ecdsaSign (F.generator d) (cfg.rx d) x k (cfg.msg n d : ZMod _)).2 ≠ 0
  · rw [ite_eq_left (by exact h), ite_eq_left h]
    have hrec := ecdsaRecoverNoncePoint_ecdsaSign (F.generator d) _ x k _ h.2
    dsimp only [ecdsaSign, ecdsaPublicKey] at h hrec ⊢
    rw [ite_eq_left ⟨ZMod.val_pos.mpr h.1, ZMod.val_lt _, ZMod.val_pos.mpr h.2, ZMod.val_lt _⟩]
    simp only [ecdsaWordRecoverNoncePoint_eq _ _ _ _ _ _ h.2, hrec, F.smul_encode,
      invModNat_unit_cast, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def]
  · rw [ite_eq_right (by exact h), ite_eq_right h, ProbComp.eval_pure]

/-- For any fixed nonce `k` with `r ≠ 0`, at most one secret key `x ∈ (ZMod q)ˣ` makes
`s = k⁻¹ * (m' + r * x)` vanish. -/
private theorem card_badS_le_one {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G]
    [Module (ZMod q) G] (g : G) (rx : G → ZMod q) (k : (ZMod q)ˣ) (m' : ZMod q)
    (hr : rx ((k : ZMod q) • g) ≠ 0) :
    (Finset.univ.filter fun x : (ZMod q)ˣ => (ecdsaSign g rx x k m').2 = 0).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ => ?_
  have hx₁' : (k : ZMod q)⁻¹ * (m' + rx ((k : ZMod q) • g) * (x₁ : ZMod q)) = 0 :=
    (Finset.mem_filter.mp hx₁).2
  have hx₂' : (k : ZMod q)⁻¹ * (m' + rx ((k : ZMod q) • g) * (x₂ : ZMod q)) = 0 :=
    (Finset.mem_filter.mp hx₂).2
  have h1 := (mul_eq_zero.mp hx₁').resolve_left (inv_ne_zero (Units.ne_zero k))
  have h2 := (mul_eq_zero.mp hx₂').resolve_left (inv_ne_zero (Units.ne_zero k))
  exact Units.ext (mul_left_cancel₀ hr (add_left_cancel (h1.trans h2.symm)))

/-- On non-aborting `(x, k)` (`r ≠ 0 ∧ s ≠ 0`), reindexed `party1RealBody` is within
`q / B_ρ + 12 / 2 ^ n` of `party1SimBody`. -/
private theorem closeTo_party1RealBody_simBody_of_good (F : PrimeOrderGroupFamily)
    (cfg : LindellWordSchedule F) (n : ℕ) (d : F.Desc) (d_p : Desc)
    (hsize : n ≤ d_p.p.size ∧ n ≤ d_p.q.size) {cKey : List Bool}
    (hcKey : cKey ∈ (ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus)
      (cfg.corruptKeyUnit n d : ZMod (F.order d)).val)).support)
    {x k : (ZMod (F.order d))ˣ}
    (hr : cfg.rx d ((k : ZMod (F.order d)) • F.generator d) ≠ 0)
    (hs : (ecdsaSign (F.generator d) (cfg.rx d) x k (cfg.msg n d : ZMod (F.order d))).2 ≠ 0) :
    CloseTo
      (party1RealBody F cfg n d (encNat d_p.modulus)
        (encProd encNat encNat (d_p.modulus, d_p.totient)) cKey
        ((cfg.corruptKeyUnit n d)⁻¹ * x) ((cfg.corruptNonceUnit n d)⁻¹ * k))
      (party1SimBody F cfg n d (encNat d_p.modulus)
        (encProd encNat encNat (d_p.modulus, d_p.totient)) cKey x k)
      ((F.order d : ℝ≥0∞) / cfg.blindingBound n d + 12 / 2 ^ n) := by
  simp only [party1RealBody, party1SimBody, lindellJointPublicKey, ecdsaPublicKey,
    mul_inv_cancel_left, smul_smul, ← Units.val_inv_eq_inv_val, ← Units.val_mul]
  rw [ite_eq_left ⟨hr, hs⟩, ite_eq_left ⟨hr, hs⟩]
  have hc3 := closeTo_lindellWordParty2Msg_simC3 d_p n (cfg.blindingBound n d) hsize
    (cfg.corruptKeyUnit n d) (cfg.corruptNonceUnit n d) ((cfg.corruptKeyUnit n d)⁻¹ * x)
    ((cfg.corruptNonceUnit n d)⁻¹ * k) _ ((cfg.msg n d : ℕ) : ZMod (F.order d)) hr hcKey
  simp only [mul_inv_cancel_left] at hc3
  exact hc3.map _

/-- Word-level semi-honest Corrupt-Party-1 session statistical simulation step (tracked in #13744):
for any public group parameters `d`, balanced modulus `d_p` with `n`-bit primes satisfying
`B_ρ * q + q ^ 2 ≤ d_p.modulus`, and honest `cKey` in the support of `Paillier.encrypt`, the real
Corrupt-Party-1 word view is within `q / B_ρ + 16 / 2 ^ n + (cfg.rxZeroCard d + 1) / (q - 1)` of
the factored ideal world `lindellWordParty1SimView`
(`ecdsaWordIdeal >>= lindellWordSemiHonestParty1Sim`). -/
theorem closeTo_lindellWordParty1RealView_simView (F : PrimeOrderGroupFamily)
    (cfg : LindellWordSchedule F) (n : ℕ) (d : F.Desc) (d_p : Desc)
    (hsize : n ≤ d_p.p.size ∧ n ≤ d_p.q.size)
    (hguard : cfg.blindingBound n d * F.order d + (F.order d) ^ 2 ≤ d_p.modulus)
    {cKey : List Bool}
    (hcKey : cKey ∈ (ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus)
      (cfg.corruptKeyShare n d % F.order d))).support) :
    CloseTo
      (ProbComp.eval (lindellWordParty1RealView F cfg n d (encNat d_p.modulus)
        (encProd encNat encNat (d_p.modulus, d_p.totient)) cKey))
      (ProbComp.eval (lindellWordParty1SimView F cfg n d (encNat d_p.modulus)
        (encProd encNat encNat (d_p.modulus, d_p.totient)) cKey))
      ((F.order d : ℝ≥0∞) / cfg.blindingBound n d + 16 / 2 ^ n +
        ((cfg.rxZeroCard d + 1 : ℕ) : ℝ≥0∞) / ((F.order d - 1 : ℕ) : ℝ≥0∞)) := by
  let q := F.order d
  let U := (ZMod q)ˣ
  let pk := encNat d_p.modulus
  let sk := encProd encNat encNat (d_p.modulus, d_p.totient)
  let ε : ℝ≥0∞ := (q : ℝ≥0∞) / cfg.blindingBound n d + 12 / 2 ^ n
  let abort : ℝ≥0∞ := ((cfg.rxZeroCard d + 1 : ℕ) : ℝ≥0∞) / ((q - 1 : ℕ) : ℝ≥0∞)
  rw [cfg.corruptKeyShare_mod_eq n d] at hcKey
  rw [show ProbComp.eval (lindellWordParty1RealView F cfg n d pk sk cKey) =
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b =>
          party1RealRaw F cfg n d pk sk cKey a b
      by simp only [lindellWordParty1RealView, party1RealRaw, pmf_norm],
    show ProbComp.eval (lindellWordParty1SimView F cfg n d pk sk cKey) =
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b =>
          party1SimRaw F cfg n d pk sk cKey a b
      by simp only [lindellWordParty1SimView, ecdsaWordIdeal, party1SimRaw, pmf_norm]]
  have hreal_hop := closeTo_two_unit_draws F n d (party1RealRaw F cfg n d pk sk cKey)
    (party1RealBody F cfg n d pk sk cKey) (party1RealRaw_eq_body F cfg n d d_p hguard hcKey)
  have hsim_hop := (closeTo_two_unit_draws F n d (party1SimRaw F cfg n d pk sk cKey)
    (party1SimBody F cfg n d pk sk cKey) (party1SimRaw_eq_body F cfg n d pk sk cKey)).symm
  refine ((hreal_hop.trans (δ := ε + abort) ?_).trans hsim_hop).mono (le_of_eq ?_)
  · have hcard : (Fintype.card U : ℝ≥0∞) = ((q - 1 : ℕ) : ℝ≥0∞) := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime (F.prime_order d)]
    conv =>
      arg 1
      rw [← PMF.uniformOfFintype_bind_equiv (Equiv.mulLeft (cfg.corruptKeyUnit n d)⁻¹)]
      enter [2, x]
      rw [← PMF.uniformOfFintype_bind_equiv (Equiv.mulLeft (cfg.corruptNonceUnit n d)⁻¹)]
    rw [PMF.bind_comm (PMF.uniformOfFintype U),
      PMF.bind_comm (f := party1SimBody F cfg n d pk sk cKey)]
    let badK : Set U := {k : U | cfg.rx d ((k : ZMod q) • F.generator d) = 0}
    refine (CloseTo.bind_of_bad (PMF.uniformOfFintype U) badK
        (δ := 1 / ((q - 1 : ℕ) : ℝ≥0∞) + ε) fun k _ hk => ?_).mono ?_
    · let badX : Set U := {x : U | (ecdsaSign (F.generator d) (cfg.rx d) x k
        (cfg.msg n d : ZMod q)).2 = 0}
      refine (CloseTo.bind_of_bad (PMF.uniformOfFintype U) badX (δ := ε) fun x _ hx =>
        closeTo_party1RealBody_simBody_of_good F cfg n d d_p hsize hcKey hk hx).mono ?_
      rw [PMF.toOuterMeasure_uniformOfFintype, hcard, ← div_eq_mul_inv]
      gcongr
      exact_mod_cast card_badS_le_one (F.generator d) (cfg.rx d) k _ hk
    · rw [PMF.toOuterMeasure_uniformOfFintype, hcard, ← div_eq_mul_inv, ← add_assoc,
        ← ENNReal.add_div, add_comm ε]
      simp only [badK, Set.mem_ofPred_eq, abort, LindellWordSchedule.rxZeroCard, Nat.cast_add,
        Nat.cast_one]
      convert le_rfl
  · calc (2 : ℝ≥0∞) / 2 ^ n + (ε + abort) + 2 / 2 ^ n
        = (q : ℝ≥0∞) / cfg.blindingBound n d + (2 / 2 ^ n + 12 / 2 ^ n + 2 / 2 ^ n) + abort := by
          dsimp only [ε]
          ac_rfl
      _ = (q : ℝ≥0∞) / cfg.blindingBound n d + 16 / 2 ^ n + abort := by
          rw [← ENNReal.add_div, ← ENNReal.add_div]
          norm_num

/-- Word-level semi-honest Corrupt-Party-1 asymptotic simulation step (tracked in #13744): over
any group setup `setup : ℕ → PMF F.Desc` (with no polynomial-time sampling requirement), under
`n`-bit balanced moduli satisfying `B_ρ * q + q ^ 2 ≤ N` and negligible upper bounds on `q / B_ρ`,
`1 / q`, and `cfg.rxZeroCard d / q` across `(setup n).support`, with honest Party 1 Paillier key
generation (`Paillier.keyGen`) and honest key encryption (`Paillier.encrypt`), the word-level
Corrupt-Party-1 real and factored ideal-world ensembles
(`ecdsaWordIdeal >>= lindellWordSemiHonestParty1Sim`) are `StatisticallyIndistinguishable` (hence
computationally indistinguishable via
`StatisticallyIndistinguishable.computationallyIndistinguishable`). -/
theorem lindell_party1_word_stat_indistinguishable (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (gen : ℕ → ProbComp Desc) (cfg : LindellWordSchedule F)
    (hsize : ∀ n, ∀ d_p ∈ (ProbComp.eval (gen n)).support,
      n ≤ d_p.p.size ∧ n ≤ d_p.q.size)
    (hguard : ∀ n, ∀ d ∈ (setup n).support, ∀ d_p ∈ (ProbComp.eval (gen n)).support,
      cfg.blindingBound n d * F.order d + (F.order d) ^ 2 ≤ d_p.modulus)
    {ε_stat ε_ord ε_rx : ℕ → ℝ≥0}
    (hstat_neg : Negligible ε_stat)
    (hstat : ∀ n, ∀ d ∈ (setup n).support,
      (F.order d : ℝ≥0) / cfg.blindingBound n d ≤ ε_stat n)
    (hord_neg : Negligible ε_ord)
    (hord : ∀ n, ∀ d ∈ (setup n).support, 1 / (F.order d : ℝ≥0) ≤ ε_ord n)
    (hrx_neg : Negligible ε_rx)
    (hrx : ∀ n, ∀ d ∈ (setup n).support,
      (cfg.rxZeroCard d : ℝ≥0) / F.order d ≤ ε_rx n) :
    StatisticallyIndistinguishable
      (lindellWordParty1RealEnsemble F setup gen cfg)
      (lindellWordParty1SimEnsemble F setup gen cfg) := by
  have hdyad : Negligible fun n => (16 : ℝ≥0) / 2 ^ n := by negligible
  have hneg : Negligible fun n =>
      ε_stat n + 16 / 2 ^ n + (2 * ε_rx n + 2 * ε_ord n) :=
    (hstat_neg.add hdyad).add ((hrx_neg.const_mul 2).add (hord_neg.const_mul 2))
  refine ⟨_, hneg, fun n => ?_⟩
  simp only [lindellWordParty1RealEnsemble, lindellWordParty1SimEnsemble, Paillier.keyGen, pmf_norm]
  peel_binds d d_p cKey
  have hq2 : 2 ≤ F.order d := (F.prime_order d).two_le
  have hq0 : (F.order d : ℝ≥0) ≠ 0 := by positivity
  have hqm1 : ((F.order d - 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have habort :
      (((cfg.rxZeroCard d + 1 : ℕ) : ℝ≥0∞) / ((F.order d - 1 : ℕ) : ℝ≥0∞)) ≤
        ((2 * ε_rx n + 2 * ε_ord n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_natCast (cfg.rxZeroCard d + 1), ← ENNReal.coe_natCast (F.order d - 1),
      ← ENNReal.coe_div hqm1, ENNReal.coe_le_coe]
    have hstep : ((cfg.rxZeroCard d + 1 : ℕ) : ℝ≥0) / ((F.order d - 1 : ℕ) : ℝ≥0) ≤
        2 * ((cfg.rxZeroCard d : ℝ≥0) / F.order d) + 2 * (1 / (F.order d : ℝ≥0)) := by
      rw [← mul_add, ← add_div, div_le_iff₀ (pos_iff_ne_zero.mpr hqm1), mul_div_assoc',
        div_mul_eq_mul_div, le_div_iff₀ (pos_iff_ne_zero.mpr hq0)]
      have hq_le : F.order d ≤ 2 * (F.order d - 1) := by omega
      have hnat : (cfg.rxZeroCard d + 1) * F.order d ≤
          2 * (cfg.rxZeroCard d + 1) * (F.order d - 1) :=
        (Nat.mul_le_mul_left _ hq_le).trans_eq (by ring)
      exact_mod_cast hnat
    exact hstep.trans (add_le_add (mul_le_mul_of_nonneg_left (hrx n d d_mem) zero_le)
      (mul_le_mul_of_nonneg_left (hord n d d_mem) zero_le))
  refine ((closeTo_lindellWordParty1RealView_simView F cfg n d d_p (hsize n d_p d_p_mem)
      (hguard n d d_mem d_p d_p_mem) cKey_mem).map
    fun v => encProd F.encDesc encLindellParty1WordView (d, v)).mono ?_
  have hstat' : (F.order d : ℝ≥0∞) / cfg.blindingBound n d ≤ (ε_stat n : ℝ≥0∞) := by
    rw [← ENNReal.coe_natCast (F.order d), ← ENNReal.coe_natCast (cfg.blindingBound n d),
      ← ENNReal.coe_div (Nat.cast_ne_zero.mpr (NeZero.ne _)), ENNReal.coe_le_coe]
    exact hstat n d d_mem
  simp only [ENNReal.coe_add, ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow,
    ENNReal.coe_ofNat]
  exact add_le_add (add_le_add hstat' le_rfl) habort

end WordScheduleAndParty1

end Cslib.Crypto.Protocols.Threshold
