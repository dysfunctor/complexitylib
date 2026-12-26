/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Crypto.Computational.CocksIBE.Sampling
public import CslibFrontier.Crypto.Computational.Encryption.Bitwise
public import CslibFrontier.Foundations.Data.Nat.ChineseRemainder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ChineseRemainder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Jacobi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.Encryption.PublicKeyReplacement
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Foundations.Data.Option
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Probabilistic Single-Identity Cocks Public-Key Encryption: Decryption Error and IND-CPA Security

Formalizes the probabilistic single-identity public-key encryption scheme, deterministic Blum-root
key extraction, negligible CRT-boundary decryption-error bounds, and uniform strict-PPT
single-identity `Encryption.INDCPA` / multi-bit `Encryption.WordINDCPA` security reductions to
`QuadraticResiduosityHard` for Clifford Cocks' quadratic-residuosity encryption scheme
(*An Identity Based Encryption Scheme Based on Quadratic Residues*, IMA International Conference
on Cryptography and Coding, 2001), as intermediate single-identity steps toward full Cocks IBE
tracked in `#5293`:

* **Keys and Blum-root extraction (`encSecretKey`, `publicKey`, `secretKey`, `extractKeyNat`,
  `extractKey`, `sampleNontrivialUnit`, `keyGen`)**: `extractKey` validates canonical
  `encProd encNat encNat` master-key framing, Blum prime congruences `p % 4 = 3` and `q % 4 = 3`
  with `p ≠ q`, canonical residue range `0 < a < p * q`, coprimality `Nat.gcd a (p * q) = 1`, and
  `jacobiSym (a : ℤ) (p * q) = 1`, extracting `some (secretKey (p * q) usePos r)` for any identity
  residue `a ∈ jacobiPosSet d.p d.q` and returning `none` on malformed or non-unit inputs in
  deterministic polynomial time (`computableInPolyTime_extractKey`, `extractKeyNat_correct`,
  `extractKeyNat_eq_none_iff`, `extractKey_eq_none_iff`). For
  the single-identity public-key game (`Encryption.INDCPA`), `keyGen gen` draws `d ← gen n`, a
  fair sign bit `usePos`, and a CRT unit `r ← sampleNontrivialUnit n d.p d.q` excluding all four
  square roots of `1` (`r ^ 2 ≡ 1 [MOD N]`, in particular `r = 1` and `r = N - 1`, without
  `unitOrOne` clamping), publishing `pk = ⟨N, ±r^2 mod N⟩` and keeping `sk = ⟨N, (usePos, r)⟩`
  (`isPPTOn_keyGen`, `closeTo_sampleNontrivialUnit`, `exists_keyGen_support`).
* **Encryption and decryption (`isValidPublicKey`, `isValidSecretKey`, `encryptBitNat`,
  `encryptPairNat`, `encrypt`, `decrypt`, `encryptWord`, `decryptWord`)**: `encrypt n pk m`
  validates canonical public-key framing and unit residue range via `isValidPublicKey pk`, samples
  two independent optional masks `t₁, t₂ ← sampleJacobiSign m n N`, and encodes
  `(t₁ + a * t₁⁻¹ mod N, t₂ - a * t₂⁻¹ mod N)` when both trials succeed, failing closed to `[]` on
  invalid public keys or sampling exhaustion (eliminating the wrong-sign `1` fallback ciphertext
  `encryptPairNat N a 1 1` from honest `m = true` support). `decrypt` returns `Option Bool`,
  validating canonical secret-key framing and unit root (`isValidSecretKey sk`), canonical
  `encProd encNat encNat` ciphertext framing, canonical residue bounds `c₁ < N` and `c₂ < N` on both
  branches, and coprimality `Nat.gcd ((c + 2 * r) % N) N = 1` on the selected branch
  (`decrypt_eq_none_iff`, rejecting non-unit zero or prime-factor evaluations with `none` instead of
  silently returning `false`). `decryptWord` returns `Option (List Bool)`, validating
  `isValidSecretKey sk` and canonical `encList encBits` framing before propagating per-bit
  `Option` rejection via `List.mapM` (`decryptWord_encList`). Both
  1-bit encryption and bitwise multi-bit encryption (`encryptWord`) are certified uniform strict PPT
  (`isPPTOn_encrypt`, `isPPTOn_encryptWord`), while `decrypt` and `decryptWord` are computable in
  deterministic polynomial time under `encSilentOption` (`computableInPolyTime_decrypt`,
  `computableInPolyTime_decryptWord`).
* **CRT-boundary decryption-error analysis (`card_nonunit_one_add_mul_inv_le`,
  `toOuterMeasure_decrypt_encrypt_ne_le`, `toOuterMeasure_decrypt_encrypt_keyGen_ne_le`,
  `toOuterMeasure_decrypt_extractKey_encrypt_ne_le`,
  `toOuterMeasure_decryptWord_encryptWord_keyGen_ne_le`)**: outside the `1 / 2 ^ n`
  rejection-sampling tail (`closeTo_encrypt_idealEncrypt`) and the at most `(d.p - 1) + (d.q - 1)`
  units violating `IsUnit (1 + r * t⁻¹)` (fraction `≤ 8 / 2 ^ n` in `jacobiSignSet d.p d.q m`),
  decryption succeeds deterministically by `CocksIBE.jacobiSym_encryptBit_add`, bounding per-bit
  decryption failure by `9 / 2 ^ n` and word decryption failure by `bits.length * (9 / 2 ^ n)`.
* **Single-identity public-key QR reduction (`qrDistinguisher`, `isPPTOn_qrDistinguisher`,
  `advantage_game_le_qr`, `indcpa_cocksPKE`, `wordINDCPA_cocksPKE`)**: given a QR challenge
  `(N, y)`, `qrDistinguisher` flips a random branch `usePos`, sets
  `pk = ⟨N, if usePos then y else -y⟩`, places the adversary's challenge bit `m_bit` in the
  `y`-branch and a dummy `false` in the `(-y)`-branch, and returns `guess ^^ bit`. For
  `y ∈ QR_N`, `-y ∈ QNR_N^{+1}` hides the dummy branch identically
  (`idealEncryptBit_eq_of_mem_positiveNonresidues`), matching the ideal single-identity game; for
  `y ∈ QNR_N^{+1}`, the `y`-branch hides `m_bit` identically. This yields the concrete bound
  `Encryption.advantage ≤ 2 * QR_adv + 15 / 2 ^ n` and asymptotic `Encryption.INDCPA` and
  `Encryption.WordINDCPA` from `QuadraticResiduosityHard` alone.

## Scope

* Single-identity public-key chosen-plaintext security only (`Encryption.INDCPA` and
  `Encryption.WordINDCPA`): `keyGen` directly samples one public key `(N, ±r^2)` without an
  identity space, identity hashing (random oracle), or a private-key extraction oracle. Full
  adaptive or selective multi-identity IBE security (`Encryption.WordIBE`,
  `Encryption.IBESemanticOn`, `Encryption.IBESelectiveOn`) for Cocks IBE remains open in `#5293`.
* Textbook dual-branch Cocks encryption is strictly CPA-secure, not IND-CCA secure: because the
  unused QNR branch hides its plaintext bit identically
  (`idealEncryptBit_eq_of_mem_positiveNonresidues`), a cross-branch hybrid `(c₁T, c₂F)` spliced from
  valid `true` and `false` ciphertexts lies in the honest encryption support of `usePos` itself and
  decrypts to `some usePos`. Exposing a decryption oracle requires an authenticated or
  Fujisaki-Okamoto CCA transform binding both branches to a shared seed.

## Main definitions

* `Cslib.Crypto.CocksIBE.encSecretKey`, `Cslib.Crypto.CocksIBE.publicKey`,
  `Cslib.Crypto.CocksIBE.secretKey`: encodings for single-identity public keys `⟨N, a⟩` and
  secret keys `⟨N, (usePos, r)⟩`.
* `Cslib.Crypto.CocksIBE.extractKeyNat`, `Cslib.Crypto.CocksIBE.extractKey`: validated
  `Option`-returning deterministic polynomial-time Blum-root key extraction for
  `a ∈ jacobiPosSet d.p d.q`.
* `Cslib.Crypto.CocksIBE.sampleNontrivialUnit`, `Cslib.Crypto.CocksIBE.keyGen`: nontrivial CRT
  unit sampler (excluding square roots of `1`) and single-identity public-key Cocks key generator.
* `Cslib.Crypto.CocksIBE.isValidPublicKey`, `Cslib.Crypto.CocksIBE.isValidSecretKey`,
  `Cslib.Crypto.CocksIBE.encryptBitNat`, `Cslib.Crypto.CocksIBE.encryptPairNat`,
  `Cslib.Crypto.CocksIBE.encrypt`, `Cslib.Crypto.CocksIBE.decrypt`,
  `Cslib.Crypto.CocksIBE.encryptWord`, `Cslib.Crypto.CocksIBE.decryptWord`: canonical public- and
  secret-key validators and 1-bit / bitwise multi-bit Cocks encryption and `Option`-validated
  decryption algorithms.
* `Cslib.Crypto.CocksIBE.qrDistinguisher`: uniform strict-PPT QR reduction distinguisher.

## Main results

* `Cslib.Crypto.CocksIBE.computableInPolyTime_extractKey`,
  `Cslib.Crypto.CocksIBE.extractKeyNat_correct`: polynomial-time Blum-root key extraction and
  correctness on `jacobiPosSet d.p d.q`.
* `Cslib.Crypto.CocksIBE.isPPTOn_keyGen`, `Cslib.Crypto.CocksIBE.isPPTOn_encrypt`,
  `Cslib.Crypto.CocksIBE.computableInPolyTime_decrypt`,
  `Cslib.Crypto.CocksIBE.isPPTOn_encryptWord`,
  `Cslib.Crypto.CocksIBE.computableInPolyTime_decryptWord`,
  `Cslib.Crypto.CocksIBE.isPPTOn_qrDistinguisher`: polynomial-time and uniform strict-PPT
  certificates.
* `Cslib.Crypto.CocksIBE.closeTo_sampleNontrivialUnit`,
  `Cslib.Crypto.CocksIBE.exists_keyGen_support`: `5 / 2 ^ n` statistical-closeness bound for
  `sampleNontrivialUnit` and support decomposition of `keyGen` exposing `rUnit ^ 2 ≠ 1`.
* `Cslib.Crypto.CocksIBE.encryptBitNat_eq_encryptBit_val`,
  `Cslib.Crypto.CocksIBE.closeTo_encrypt_idealEncrypt`,
  `Cslib.Crypto.CocksIBE.card_nonunit_one_add_mul_inv_le`,
  `Cslib.Crypto.CocksIBE.toOuterMeasure_decrypt_encrypt_ne_le`,
  `Cslib.Crypto.CocksIBE.toOuterMeasure_decrypt_encrypt_keyGen_ne_le`,
  `Cslib.Crypto.CocksIBE.toOuterMeasure_decrypt_extractKey_encrypt_ne_le`,
  `Cslib.Crypto.CocksIBE.toOuterMeasure_decryptWord_encryptWord_keyGen_ne_le`: ideal encryption
  closeness, CRT non-unit count, and `9 / 2 ^ n` per-bit / word decryption-error bounds.
* `Cslib.Crypto.CocksIBE.advantage_game_le_qr`, `Cslib.Crypto.CocksIBE.indcpa_cocksPKE`,
  `Cslib.Crypto.CocksIBE.wordINDCPA_cocksPKE`: quantitative single-identity QR reduction bound
  and asymptotic single-identity public-key `INDCPA` and `WordINDCPA` security steps toward
  `#5293`.

## References

* Clifford Cocks, *An Identity Based Encryption Scheme Based on Quadratic Residues*,
  IMA International Conference on Cryptography and Coding, 2001.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Section 15.4
  (Quadratic residuosity assumption).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 11.2
  (Attack Game 11.1 and Definition 11.2 for semantic security, pp. 436-437) and Section 11.3.2
  (Attack Game 11.2, Definition 11.4, and Theorem 11.1 for CPA security, p. 439).
-/

public section

namespace Cslib.Crypto.CocksIBE

open Cslib.ForMathlib.ZMod Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF Encryption

private instance (d : ModulusDesc) : NeZero (d.p * d.q) :=
  ⟨Nat.mul_ne_zero d.prime_p.ne_zero d.prime_q.ne_zero⟩

private instance (d : ModulusDesc) : Fact (1 < d.p * d.q) :=
  ⟨d.one_lt_mul⟩

private theorem val_neg_unit (d : ModulusDesc) (u : (ZMod (d.p * d.q))ˣ) :
    (-u.val).val = (d.p * d.q - u.val.val % (d.p * d.q)) % (d.p * d.q) := by
  have : NeZero (u.val : ZMod (d.p * d.q)) := ⟨u.ne_zero⟩
  have hpos : 0 < u.val.val := Nat.pos_of_ne_zero fun h => u.ne_zero ((ZMod.val_eq_zero _).mp h)
  rw [ZMod.val_neg_of_ne_zero, Nat.mod_eq_of_lt u.val.val_lt,
    Nat.mod_eq_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne _)) hpos)]

attribute [local fun_prop] computableInPolyTime_powMod computableInPolyTime_isQuadResidueNat
  computableInPolyTime_modulusDesc_p computableInPolyTime_modulusDesc_q
  isPPTOn_sampleModNat isPPTOn_sampleJacobiSign

/-! ### Key encodings, Blum-root extraction, and single-identity public-key generation -/

/-- Encoding of a Cocks receiver secret key `(N, (usePos, r))`: modulus `N`, branch-sign bit
`usePos`, and modular square root `r` of `if usePos then a else -a`. -/
abbrev encSecretKey : ℕ × Bool × ℕ ↪ List Bool :=
  encProd encNat (encProd encBool encNat)

/-- Encoded single-identity Cocks public key `⟨N, a⟩`. -/
@[expose] def publicKey (N a : ℕ) : List Bool :=
  encProd encNat encNat (N, a)

/-- Encoded Cocks receiver secret key `⟨N, (usePos, r)⟩`. -/
@[expose] def secretKey (N : ℕ) (usePos : Bool) (r : ℕ) : List Bool :=
  encSecretKey (N, usePos, r)

/-- Arithmetic Blum-root key extraction for distinct Blum-congruent factors `(p, q)`
(`p % 4 = 3`, `q % 4 = 3`, `p ≠ q`) and canonical `+1`-Jacobi unit residue `a`
(`0 < a < p * q`, `Nat.gcd a (p * q) = 1`, `jacobiSym (a : ℤ) (p * q) = 1`): returns
`some (true, blumSqrt(a))` when `isQuadResidueNat p q a = true`,
`some (false, blumSqrt(-a mod (p * q)))` when `isQuadResidueNat p q a = false`, and `none`
when `(p, q, a)` fails any domain guard. -/
@[expose] def extractKeyNat (p q a : ℕ) : Option (Bool × ℕ) :=
  let N := p * q
  if decide (p % 4 = 3) && decide (q % 4 = 3) && decide (p ≠ q) &&
      decide (0 < a) && decide (a < N) && decide (Nat.gcd a N = 1) &&
      decide (jacobiSym (a : ℤ) N = 1) then
    let e := ((p - 1) * (q - 1) + 4) / 8
    some (if isQuadResidueNat p q a then (true, powMod N a e)
      else (false, powMod N (N - a % N) e))
  else
    none

/-- Word-level Blum-root key extraction mapping `(msk, a)` with canonical framing
`msk = encProd encNat encNat (p, q)` and valid `+1`-Jacobi unit `a` to
`some (secretKey (p * q) res.1 res.2)`, returning `none` on malformed `msk` or invalid
`(p, q, a)`. -/
@[expose] def extractKey (msk : List Bool) (a : ℕ) : Option (List Bool) :=
  let p := ofBits (undelimit msk)
  let q := ofBits (dropDelimited msk)
  if msk == encProd encNat encNat (p, q) then
    (extractKeyNat p q a).map fun res => secretKey (p * q) res.1 res.2
  else
    none

private theorem computableInPolyTime_extractKeyNat {α : Type} {input : α ↪ List Bool}
    {p q a : α → ℕ}
    (hp : ComputableInPolyTime p input encNat)
    (hq : ComputableInPolyTime q input encNat)
    (ha : ComputableInPolyTime a input encNat) :
    ComputableInPolyTime (fun x => extractKeyNat (p x) (q x) (a x)) input
      (encSilentOption (encProd encBool encNat)) := by
  have _ := @ComputableInPolyTime.binary_gcd'
  have hN : ComputableInPolyTime (fun x => p x * q x) input encNat := by realize_ppt
  have _ : ComputableInPolyTime (fun x => jacobiSym (a x : ℤ) (p x * q x)) input encIntBin :=
    ComputableInPolyTime.binary_jacobiSym' ha hN
  exact ComputableInPolyTime.ite (by realize_ppt)
    ((ComputableInPolyTime.optionSome (encProd encBool encNat)).comp (by realize_ppt))
    (.const none)

attribute [local fun_prop] computableInPolyTime_extractKeyNat

/-- `extractKey` is computable in polynomial time on `(msk, a)` under `encSilentOption encBits`. -/
theorem computableInPolyTime_extractKey :
    ComputableInPolyTime (fun x : List Bool × ℕ => extractKey x.1 x.2)
      (encProd encBits encNat) (encSilentOption encBits) := by
  refine ComputableInPolyTime.ite (by realize_ppt)
    (ComputableInPolyTime.optionMapWithInput (by realize_ppt)
      (by realize_ppt [secretKey, encSecretKey]))
    (.const none)

/-- Exact rejection characterization for arithmetic Blum-root extraction `extractKeyNat`. -/
theorem extractKeyNat_eq_none_iff {p q a : ℕ} :
    extractKeyNat p q a = none ↔
      ¬ (p % 4 = 3 ∧ q % 4 = 3 ∧ p ≠ q ∧ 0 < a ∧ a < p * q ∧
        Nat.Coprime a (p * q) ∧ jacobiSym (a : ℤ) (p * q) = 1) := by
  rw [extractKeyNat, ite_eq_right_iff, Nat.coprime_iff_gcd_eq_one]
  simp only [reduceCtorEq, imp_false, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- Exact rejection characterization for word-level Blum-root extraction `extractKey`. -/
theorem extractKey_eq_none_iff {msk : List Bool} {a : ℕ} :
    extractKey msk a = none ↔
      msk ≠ encProd encNat encNat (ofBits (undelimit msk), ofBits (dropDelimited msk)) ∨
        extractKeyNat (ofBits (undelimit msk)) (ofBits (dropDelimited msk)) a = none := by
  dsimp only [extractKey]
  split_ifs with h
  · rw [beq_iff_eq] at h
    rw [Option.map_eq_none_iff]
    exact ⟨Or.inr, fun | .inl hne => (hne h).elim | .inr hn => hn⟩
  · rw [beq_iff_eq] at h
    exact iff_of_true rfl (Or.inl h)

/-- For a Blum modulus `d` and any `a ∈ jacobiPosSet d.p d.q`, `extractKeyNat d.p d.q a.val.val`
returns `some (usePos, r)` matching `usePos = isQuadResidueNat d.p d.q a.val.val` and the principal
square root `rUnit` of `if usePos then a else -a`. -/
theorem extractKeyNat_correct (d : ModulusDesc) (hblum : IsBlumModulus d.p d.q)
    {a : (ZMod (d.p * d.q))ˣ} (ha : a ∈ jacobiPosSet d.p d.q) :
    let usePos := isQuadResidueNat d.p d.q a.val.val
    let rUnit : (ZMod (d.p * d.q))ˣ :=
      if usePos then blumSqrt d.p d.q a else blumSqrt d.p d.q (-a)
    extractKeyNat d.p d.q a.val.val = some (usePos, rUnit.val.val) ∧
      rUnit ^ 2 = if usePos then a else -a := by
  have hN0 : d.p * d.q ≠ 0 := NeZero.ne (d.p * d.q)
  have hposN : 0 < d.p * d.q := Nat.pos_of_ne_zero hN0
  have ha_pos : 0 < a.val.val := Nat.pos_of_ne_zero fun h => a.ne_zero ((ZMod.val_eq_zero _).mp h)
  have hjac : jacobiSym (a.val.val : ℤ) (d.p * d.q) = 1 :=
    jacobiSymbol_eq_jacobiSym d.p d.q a ▸ (Finset.mem_filter.mp ha).2
  have hguard :
      (decide (d.p % 4 = 3) && decide (d.q % 4 = 3) && decide (d.p ≠ d.q) &&
        decide (0 < a.val.val) && decide (a.val.val < d.p * d.q) &&
        decide (Nat.gcd a.val.val (d.p * d.q) = 1) &&
        decide (jacobiSym (a.val.val : ℤ) (d.p * d.q) = 1)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨hblum.1.2, hblum.2.1.2⟩, d.ne_pq⟩, ha_pos⟩, a.val.val_lt⟩,
      ZMod.val_coe_unit_coprime a⟩, hjac⟩
  have heq_qr := isQuadResidueNat_unit_eq d a
  have hpow (u : (ZMod (d.p * d.q))ˣ) :
      powMod (d.p * d.q) u.val.val (((d.p - 1) * (d.q - 1) + 4) / 8) =
        (blumSqrt d.p d.q u).val.val := by
    rw [powMod_of_ne_zero hN0, blumSqrt,
      ← ZMod.val_natCast_of_lt (a := u.val.val ^ _ % _) (Nat.mod_lt _ hposN)]
    congr 1
    rw [ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]
  dsimp only
  by_cases hqr : a ∈ quadResidueSet d.p d.q
  · have htest : isQuadResidueNat d.p d.q a.val.val = true :=
      heq_qr.trans (decide_eq_true (Finset.mem_filter.mp hqr).2)
    have hbs := blumSqrt_sq d.p d.q hblum hqr
    simp only [extractKeyNat, hguard, htest, ↓reduceIte, hpow a, hbs.1, and_self]
  · have hnsq : ¬ IsSquare a := fun h => hqr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have htest : isQuadResidueNat d.p d.q a.val.val = false := heq_qr.trans (decide_eq_false hnsq)
    have ha_nr : a ∈ positiveNonresidues d.p d.q :=
      (Finset.mem_union.mp ((jacobiPosSet_eq_disjoint_union d.p d.q).1 ▸ ha)).resolve_left hqr
    have hbs := blumSqrt_sq d.p d.q hblum
      (neg_mem_quadResidueSet_of_mem_positiveNonresidues d.p d.q hblum ha_nr)
    have hval_neg : d.p * d.q - a.val.val % (d.p * d.q) = (-a).val.val := by
      have : NeZero (a.val : ZMod (d.p * d.q)) := ⟨a.ne_zero⟩
      rw [Units.val_neg, ZMod.val_neg_of_ne_zero, Nat.mod_eq_of_lt a.val.val_lt]
    simp only [extractKeyNat, hguard, htest, Bool.false_eq_true, ↓reduceIte, hval_neg, hpow (-a),
      hbs.1, and_self]

/-- Sample a unit modulo `p * q` via CRT without clamping non-units to `1` and excluding all four
square roots of `1` (`r ^ 2 ≡ 1 [MOD p * q]`, in particular `r = 1` and `r = p * q - 1`): draw
`r_p ∈ {1, …, p - 1}` and `r_q ∈ {1, …, q - 1}` via `ProbComp.sampleModNat`, and if both land in
`{1, p - 1}` and `{1, q - 1}` redraw one factor from `{2, …, p - 2}` (when `5 ≤ p`) or
`{2, …, q - 2}` (otherwise) before combining via `Cslib.crtCombine`. -/
@[expose] noncomputable def sampleNontrivialUnit (n p q : ℕ) : ProbComp ℕ := do
  let xp ← ProbComp.sampleModNat (n + 2 + (encNat p).length) (p - 1)
  let xq ← ProbComp.sampleModNat (n + 2 + (encNat q).length) (q - 1)
  let rp := xp + 1
  let rq := xq + 1
  if (rp == 1 || rp == p - 1) && (rq == 1 || rq == q - 1) then
    if 5 ≤ p then
      let yp ← ProbComp.sampleModNat (n + 2 + (encNat p).length) (p - 3)
      return crtCombine p q (yp + 2) rq (BinaryGcd.modInv p q)
    else
      let yq ← ProbComp.sampleModNat (n + 2 + (encNat q).length) (q - 3)
      return crtCombine p q rp (yq + 2) (BinaryGcd.modInv p q)
  else
    return crtCombine p q rp rq (BinaryGcd.modInv p q)

private theorem isPPTOn_sampleNontrivialUnit {α : Type} {input : α ↪ List Bool}
    {n p q : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hp : ComputableInPolyTime p input encNat)
    (hq : ComputableInPolyTime q input encNat) :
    IsPPTOn input encNat (fun x => sampleNontrivialUnit (n x) (p x) (q x)) := by
  have _ := @ComputableInPolyTime.crtCombine'
  have hxp : IsPPTOn input encNat
      (fun x => ProbComp.sampleModNat (n x + 2 + (encNat (p x)).length) (p x - 1)) := by
    realize_ppt
  refine hxp.bind_with ?_
  have hxq : IsPPTOn (encProd input encNat) encNat
      (fun x => ProbComp.sampleModNat (n x.1 + 2 + (encNat (q x.1)).length) (q x.1 - 1)) := by
    realize_ppt
  refine hxq.bind_with ?_
  let E := encProd (encProd input encNat) encNat
  have hcond : ComputableInPolyTime (fun z : (α × ℕ) × ℕ =>
      decide (((z.1.2 + 1 == 1 || z.1.2 + 1 == p z.1.1 - 1) &&
        (z.2 + 1 == 1 || z.2 + 1 == q z.1.1 - 1)) = true)) E encBool := by
    simp only [Bool.decide_eq_true]
    realize_ppt
  have hp5 : ComputableInPolyTime (fun z : (α × ℕ) × ℕ => decide (5 ≤ p z.1.1)) E encBool := by
    realize_ppt
  refine IsPPTOn.ite hcond ?_ (by realize_ppt)
  refine IsPPTOn.ite hp5 ?_ ?_
  · realize_ppt
  · realize_ppt

attribute [local fun_prop] isPPTOn_sampleNontrivialUnit

/-- Single-identity public-key Cocks key generation: draw `d ← gen n`, a fair branch bit `usePos`,
and a nontrivial CRT unit `r ← sampleNontrivialUnit n d.p d.q` (excluding `r ^ 2 ≡ 1 [MOD N]`, in
particular `r = 1` and `r = N - 1`), set `a := if usePos then r ^ 2 % N else (N - r ^ 2 % N) % N`,
and return `(publicKey N a, secretKey N usePos r)`. -/
@[expose] noncomputable def keyGen (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let d ← gen n
  let usePos ← ProbComp.uniform Bool
  let N := d.p * d.q
  let r ← sampleNontrivialUnit n d.p d.q
  let sq := r * r % N
  let a := if usePos then sq else (N - sq) % N
  return (publicKey N a, secretKey N usePos r)

/-- `keyGen gen` is uniformly strict PPT whenever the modulus sampler `gen` is. -/
theorem isPPTOn_keyGen {gen : ℕ → ProbComp ModulusDesc}
    (hgen : IsPPTOn encUnary encModulusDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen gen) := by
  realize_ppt [keyGen, publicKey, secretKey, encSecretKey]

private noncomputable def idealPublicKeyLaw (setup : ℕ → PMF ModulusDesc) (n : ℕ) :
    PMF (List Bool) := do
  let d ← setup n
  let a ← PMF.uniformOfFintype (jacobiPosSet d.p d.q)
  pure (publicKey (d.p * d.q) a.val.val.val)

/-- Rewrites the natural-number signed square `(if usePos then u^2 mod N else N - u^2 mod N)`
into the `ZMod (d.p * d.q)` unit representation `if usePos then u ^ 2 else -(u ^ 2)`. -/
private theorem signedSq_nat_eq (d : ModulusDesc) (usePos : Bool) (u : (ZMod (d.p * d.q))ˣ) :
    (let N := d.p * d.q
     let sq := u.val.val * u.val.val % N
     if usePos then sq else (N - sq) % N) =
      (if usePos then u ^ 2 else -(u ^ 2) : (ZMod (d.p * d.q))ˣ).val.val := by
  dsimp only
  have hsq : u.val.val * u.val.val % (d.p * d.q) = (u ^ 2).val.val := by
    rw [pow_two, Units.val_mul, ZMod.val_mul]
  rw [hsq]
  cases usePos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Units.val_neg, val_neg_unit d (u ^ 2), Nat.mod_eq_of_lt (u ^ 2).val.val_lt]
  · rfl

private theorem exists_nontrivial_unit_of_mem_support_sampleNontrivialUnit (d : ModulusDesc)
    (n r : ℕ) (hr : r ∈ (ProbComp.eval (sampleNontrivialUnit n d.p d.q)).support) :
    ∃ rUnit : (ZMod (d.p * d.q))ˣ, rUnit ^ 2 ≠ 1 ∧ rUnit.val.val = r := by
  have hp2 := d.two_lt_p
  have hq2 := d.two_lt_q
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  have : NeZero d.q := ⟨d.prime_q.ne_zero⟩
  have hcop : d.p.Coprime d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
  have mkUnit {rp rq : ℕ} (hrp : 0 < rp ∧ rp < d.p) (hrq : 0 < rq ∧ rq < d.q)
      (hnt : ¬ ((rp = 1 ∨ rp = d.p - 1) ∧ (rq = 1 ∨ rq = d.q - 1))) :
      ∃ rUnit : (ZMod (d.p * d.q))ˣ, rUnit ^ 2 ≠ 1 ∧
        rUnit.val.val = crtCombine d.p d.q rp rq (BinaryGcd.modInv d.p d.q) := by
    have mk {p x : ℕ} [Fact p.Prime] (hx : 0 < x ∧ x < p) : ∃ u : (ZMod p)ˣ, u.val.val = x := by
      have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      have hcx : x.Coprime p :=
        ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hd =>
          absurd (Nat.le_of_dvd hx.1 hd) (by omega)).symm
      exact ⟨ZMod.unitOfCoprime x hcx, by rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hx.2]⟩
    obtain ⟨up, hvp⟩ := mk hrp
    obtain ⟨uq, hvq⟩ := mk hrq
    refine ⟨(unitsChineseRemainder hcop).symm (up, uq), fun hsq => hnt ?_, ?_⟩
    · have hp := congrArg (unitsChineseRemainder hcop) hsq
      rw [map_pow, map_one, (unitsChineseRemainder hcop).apply_symm_apply] at hp
      exact ⟨hvp ▸ (unit_sq_eq_one_iff_val up).mp (congrArg Prod.fst hp),
        hvq ▸ (unit_sq_eq_one_iff_val uq).mp (congrArg Prod.snd hp)⟩
    · rw [← crtCombine_modInv_units_val hcop up uq, hvp, hvq]
  supp_cases hr [sampleNontrivialUnit] with ⟨xp, hxp, xq, hxq, hbody⟩
  have := ProbComp.lt_of_mem_support_sampleModNat (by omega) hxp
  have := ProbComp.lt_of_mem_support_sampleModNat (by omega) hxq
  split_ifs at hbody with hbad hp5
  · supp_cases hbody with ⟨yp, hyp, rfl⟩
    have := ProbComp.lt_of_mem_support_sampleModNat (by omega) hyp
    exact mkUnit (by omega) (by omega) (by omega)
  · supp_cases hbody with ⟨yq, hyq, rfl⟩
    have := Nat.odd_iff.mp (d.prime_p.odd_of_ne_two (by omega))
    have := Nat.odd_iff.mp (d.prime_q.odd_of_ne_two (by omega))
    have := d.ne_pq
    have := ProbComp.lt_of_mem_support_sampleModNat (by omega) hyq
    exact mkUnit (by omega) (by omega) (by omega)
  · supp_cases hbody with rfl
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbad
    exact mkUnit (by omega) (by omega) (by omega)

private theorem closeTo_sampleUnitZMod_two_pow {p : ℕ} [Fact p.Prime] (n : ℕ) :
    CloseTo (ProbComp.eval (sampleUnitZMod p (n + 2 + (encNat p).length)))
      (PMF.uniformOfFintype (ZMod p)ˣ) ((1 / 2 ^ (n + 2) : ℝ≥0) : ℝ≥0∞) := by
  refine (closeTo_uniform_sampleUnitZMod p (n + 2 + (encNat p).length)).symm.mono ?_
  have hlt : p - 1 ≤ 2 ^ (encNat p).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.sub_le p 1).trans (Nat.lt_size_self p).le
  rw [ENNReal.coe_le_coe, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    pow_add 2 (n + 2)]
  exact_mod_cast (Nat.mul_le_mul_right (2 ^ (n + 2)) hlt).trans_eq (Nat.mul_comm _ _)

private noncomputable def sampleNontrivialUnitStep (d : ModulusDesc) (n : ℕ)
    (pq : (ZMod d.p)ˣ × (ZMod d.q)ˣ) : PMF ℕ :=
  let rp := pq.1.val.val
  let rq := pq.2.val.val
  if (rp == 1 || rp == d.p - 1) && (rq == 1 || rq == d.q - 1) then
    if 5 ≤ d.p then
      (ProbComp.eval (ProbComp.sampleModNat (n + 2 + (encNat d.p).length) (d.p - 3))).map
        fun yp => crtCombine d.p d.q (yp + 2) rq (BinaryGcd.modInv d.p d.q)
    else
      (ProbComp.eval (ProbComp.sampleModNat (n + 2 + (encNat d.q).length) (d.q - 3))).map
        fun yq => crtCombine d.p d.q rp (yq + 2) (BinaryGcd.modInv d.p d.q)
  else
    PMF.pure (crtCombine d.p d.q rp rq (BinaryGcd.modInv d.p d.q))

private theorem eval_sampleNontrivialUnit_eq_bind (d : ModulusDesc) (n : ℕ) :
    ProbComp.eval (sampleNontrivialUnit n d.p d.q) =
      (ProbComp.eval (sampleUnitZMod d.p (n + 2 + (encNat d.p).length))).bind fun up =>
        (ProbComp.eval (sampleUnitZMod d.q (n + 2 + (encNat d.q).length))).bind fun uq =>
          sampleNontrivialUnitStep d n (up, uq) := by
  have : NeZero (d.p - 1) := ⟨by have := d.two_lt_p; omega⟩
  have : NeZero (d.q - 1) := ⟨by have := d.two_lt_q; omega⟩
  have hval {p x : ℕ} [Fact p.Prime] [NeZero (p - 1)] (hx : x < p - 1) :
      ((zmodPredEquivUnits p (x : ZMod (p - 1)) : (ZMod p)ˣ) : ZMod p).val = x + 1 := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    rw [val_zmodPredEquivUnits, ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt (by omega)]
  simp only [sampleNontrivialUnit, sampleUnitZMod, ProbComp.eval_bind, ProbComp.eval_map,
    PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun xp hxp =>
    PMF.bind_congr_on_support _ _ _ fun xq hxq => ?_
  simp only [sampleNontrivialUnitStep, Function.comp_apply,
    hval (ProbComp.lt_of_mem_support_sampleModNat (by have := d.two_lt_p; omega) hxp),
    hval (ProbComp.lt_of_mem_support_sampleModNat (by have := d.two_lt_q; omega) hxq)]
  split_ifs <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def]

private theorem bad_trivialRoots_toOuterMeasure_le (d : ModulusDesc) (n : ℕ) (hn : 3 ≤ n)
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) :
    (PMF.uniformOfFintype ((ZMod d.p)ˣ × (ZMod d.q)ˣ)).toOuterMeasure
      (↑(({1, -1} : Finset (ZMod d.p)ˣ) ×ˢ ({1, -1} : Finset (ZMod d.q)ˣ))) ≤
      ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  classical
  have hpos : 0 < (d.p - 1) * (d.q - 1) :=
    Nat.mul_pos (by have := d.two_lt_p; omega) (by have := d.two_lt_q; omega)
  have hmul : 2 * 2 ^ n ≤ (d.p - 1) * (d.q - 1) :=
    (by rw [← pow_add, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega) :
      2 * 2 ^ n ≤ 2 ^ (n - 1) * 2 ^ (n - 1)).trans (Nat.mul_le_mul
      (two_pow_pred_le_prime_sub_one d.prime_p d.two_lt_p hsize.1)
      (two_pow_pred_le_prime_sub_one d.prime_q d.two_lt_q hsize.2))
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype, ← div_eq_mul_inv, Fintype.card_prod,
    ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, Nat.totient_prime d.prime_p,
    Nat.totient_prime d.prime_q, ← ENNReal.coe_natCast, ← ENNReal.coe_natCast,
    ← ENNReal.coe_div (Nat.cast_ne_zero.mpr hpos.ne'), ENNReal.coe_le_coe,
    div_le_div_iff₀ (Nat.cast_pos.mpr hpos) (by positivity)]
  simp only [Finset.mem_coe, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_product]
  have hcard : ({1, -1} : Finset (ZMod d.p)ˣ).card * ({1, -1} : Finset (ZMod d.q)ˣ).card ≤ 4 :=
    Nat.mul_le_mul Finset.card_le_two Finset.card_le_two
  exact_mod_cast (Nat.mul_le_mul_right (2 ^ n) hcard).trans (by nlinarith)

/-- `sampleNontrivialUnit n d.p d.q` lies within `5 / 2 ^ n` statistical distance (`CloseTo`) of
the uniform unit distribution on `(ZMod (d.p * d.q))ˣ` whenever `d.p` and `d.q` each have at least
`n` bits. -/
theorem closeTo_sampleNontrivialUnit (d : ModulusDesc) (n : ℕ)
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) :
    CloseTo (ProbComp.eval (sampleNontrivialUnit n d.p d.q))
      ((PMF.uniformOfFintype (ZMod (d.p * d.q))ˣ).map fun u => u.val.val)
      ((5 : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  by_cases hn : n ≤ 2
  · intro E
    refine (Probability.PMF.toOuterMeasure_le_one _ _).trans (le_add_left ?_)
    rw [← ENNReal.coe_one, ENNReal.coe_le_coe, one_le_div (by positivity)]
    exact (pow_le_pow_right₀ (by norm_num) hn).trans (by norm_num)
  · have hcop : d.p.Coprime d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
    have hstep1 : CloseTo (ProbComp.eval (sampleNontrivialUnit n d.p d.q))
        ((PMF.uniformOfFintype ((ZMod d.p)ˣ × (ZMod d.q)ˣ)).bind
          (sampleNontrivialUnitStep d n)) ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
      have hhalf : ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) =
          ((1 / 2 ^ (n + 2) : ℝ≥0) : ℝ≥0∞) + ((1 / 2 ^ (n + 2) : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_inj.mpr (NNReal.eq (by push_cast; ring))
      rw [eval_sampleNontrivialUnit_eq_bind d n, ← Probability.PMF.uniformOfFintype_prod,
        PMF.bind_bind, hhalf]
      refine CloseTo.bind (closeTo_sampleUnitZMod_two_pow n) fun up _ => ?_
      simpa only [PMF.bind_map, Function.comp_def] using
        (closeTo_sampleUnitZMod_two_pow n).bind_left fun uq =>
          sampleNontrivialUnitStep d n (up, uq)
    have hstep2 : CloseTo
        ((PMF.uniformOfFintype ((ZMod d.p)ˣ × (ZMod d.q)ˣ)).bind
          (sampleNontrivialUnitStep d n))
        ((PMF.uniformOfFintype (ZMod (d.p * d.q))ˣ).map fun u => u.val.val)
        ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
      rw [← Probability.PMF.uniformOfFintype_map_equiv (unitsChineseRemainder hcop).symm.toEquiv,
        PMF.map_comp, PMF.map]
      refine (CloseTo.bind_of_bad _
          (↑(({1, -1} : Finset (ZMod d.p)ˣ) ×ˢ ({1, -1} : Finset (ZMod d.q)ˣ)))
          (δ := 0) fun ⟨up, uq⟩ _ hnb => ?_).mono (by
            rw [add_zero]; exact bad_trivialRoots_toOuterMeasure_le d n (by omega) hsize)
      have hcond : ((up.val.val == 1 || up.val.val == d.p - 1) &&
            (uq.val.val == 1 || uq.val.val == d.q - 1)) = false :=
        Bool.eq_false_iff.mpr fun h => hnb <| by
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, ← unit_sq_eq_one_iff_val,
            ← Units.val_eq_one, Units.val_pow_eq_pow_val, sq_eq_one_iff] at h
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨h.1.imp Units.ext Units.ext, h.2.imp Units.ext Units.ext⟩
      have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
      have : NeZero d.q := ⟨d.prime_q.ne_zero⟩
      simp only [sampleNontrivialUnitStep, hcond, Bool.false_eq_true, ↓reduceIte,
        crtCombine_modInv_units_val hcop, Function.comp_apply]
      exact CloseTo.refl _
    refine (hstep1.trans hstep2).mono ?_
    rw [← ENNReal.coe_add, ENNReal.coe_le_coe, pow_succ', ← div_div, ← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

private theorem closeTo_keyGen_idealPublicKeyLaw {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size) :
    CloseTo ((ProbComp.eval (keyGen gen n)).map Prod.fst)
      (idealPublicKeyLaw (fun k => ProbComp.eval (gen k)) n)
      ((5 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  simp only [keyGen, idealPublicKeyLaw, pmf_norm, ProbComp.eval_uniform, PMF.map,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, Function.comp_def]
  refine CloseTo.bind_right (ProbComp.eval (gen n)) fun d hd => ?_
  let post (usePos : Bool) (r : ℕ) : List Bool :=
    let sq := r * r % (d.p * d.q)
    publicKey (d.p * d.q) (if usePos then sq else (d.p * d.q - sq) % (d.p * d.q))
  have hright :
      ((PMF.uniformOfFintype (jacobiPosSet d.p d.q)).bind fun a =>
        PMF.pure (publicKey (d.p * d.q) a.val.val.val)) =
      (PMF.uniformOfFintype Bool).bind fun usePos =>
        ((PMF.uniformOfFintype (ZMod (d.p * d.q))ˣ).map fun u => u.val.val).map (post usePos) := by
    rw [show ((PMF.uniformOfFintype (jacobiPosSet d.p d.q)).bind fun a =>
        PMF.pure (publicKey (d.p * d.q) a.val.val.val)) =
        ((PMF.uniformOfFintype (jacobiPosSet d.p d.q)).map Subtype.val).bind fun a =>
          PMF.pure (publicKey (d.p * d.q) a.val.val) by rw [PMF.bind_map]; rfl,
      ← uniform_bool_signedSq_eq_jacobiPosSet d (hblum d hd), PMF.bind_bind]
    congr 1; funext usePos
    rw [PMF.bind_map, PMF.map_comp, PMF.map]
    congr 1; funext u
    simp only [Function.comp_def, post, signedSq_nat_eq]
  rw [hright]
  refine CloseTo.bind_right (PMF.uniformOfFintype Bool) fun usePos _ => ?_
  simpa only [pmf_norm, PMF.map, Function.comp_def, post] using
    (closeTo_sampleNontrivialUnit d n (hsize d hd)).map (post usePos)

/-! ### Encryption, decryption, and bitwise lifting -/

/-- Arithmetic single-branch Cocks encryption `(t + a * t⁻¹) mod N` using `BinaryGcd.modInv`. -/
@[expose] def encryptBitNat (N a t : ℕ) : ℕ :=
  (t + a * BinaryGcd.modInv t N) % N

/-- Arithmetic dual-branch Cocks ciphertext pair `(encryptBitNat N a t₁,
encryptBitNat N ((N - a % N) % N) t₂)`. -/
@[expose] def encryptPairNat (N a t₁ t₂ : ℕ) : ℕ × ℕ :=
  (encryptBitNat N a t₁, encryptBitNat N ((N - a % N) % N) t₂)

/-- Decidable canonical validation of a single-identity Cocks public key `pk = publicKey N a`:
checks canonical `encProd encNat encNat` framing, odd modulus `1 < N`, residue range
`0 < a < N`, and coprimality `Nat.gcd a N = 1`. -/
@[expose] def isValidPublicKey (pk : List Bool) : Bool :=
  let N := ofBits (undelimit pk)
  let a := ofBits (dropDelimited pk)
  (pk == publicKey N a) && decide (1 < N) && decide (N % 2 = 1) &&
    decide (0 < a) && decide (a < N) && decide (Nat.gcd a N = 1)

private theorem isValidPublicKey_publicKey_unit (d : ModulusDesc) (a : (ZMod (d.p * d.q))ˣ) :
    isValidPublicKey (publicKey (d.p * d.q) a.val.val) = true := by
  have hpos : 0 < a.val.val := Nat.pos_of_ne_zero fun h => a.ne_zero ((ZMod.val_eq_zero _).mp h)
  have hp_odd := Nat.odd_iff.mp (d.prime_p.odd_of_ne_two (by have := d.two_lt_p; omega))
  have hq_odd := Nat.odd_iff.mp (d.prime_q.odd_of_ne_two (by have := d.two_lt_q; omega))
  simp only [isValidPublicKey, publicKey, undelimit_encProd, dropDelimited_encProd, ofBits_encNat,
    beq_self_eq_true, Bool.and_eq_true, decide_eq_true_eq, true_and]
  exact ⟨⟨⟨⟨d.one_lt_mul, by rw [Nat.mul_mod, hp_odd, hq_odd]⟩, hpos⟩, a.val.val_lt⟩,
    ZMod.val_coe_unit_coprime a⟩

private theorem computableInPolyTime_isValidPublicKey :
    ComputableInPolyTime isValidPublicKey encBits encBool := by
  have _ := @ComputableInPolyTime.binary_gcd'
  realize_ppt [isValidPublicKey, publicKey]

attribute [local fun_prop] computableInPolyTime_isValidPublicKey

/-- Probabilistic Cocks 1-bit encryption under `pk = publicKey N a`: validate canonical public-key
framing and unit-residue range via `isValidPublicKey pk`, sample two independent optional masks
`t₁, t₂ ← sampleJacobiSign m n N`, and return `encProd encNat encNat (encryptPairNat N a t₁ t₂)`
when both trials succeed, failing closed to `[]` on invalid keys or trial exhaustion. -/
@[expose] noncomputable def encrypt (n : ℕ) (pk : List Bool) (m : Bool) : ProbComp (List Bool) :=
  if isValidPublicKey pk then do
    let N := ofBits (undelimit pk)
    let a := ofBits (dropDelimited pk)
    let t₁ ← sampleJacobiSign m n N
    let t₂ ← sampleJacobiSign m n N
    if t₁.isSome && t₂.isSome then
      return encProd encNat encNat (encryptPairNat N a (t₁.getD 0) (t₂.getD 0))
    else
      return []
  else
    pure []

/-- Decidable canonical validation of a Cocks receiver secret key `sk = secretKey N usePos r`:
checks canonical `encSecretKey` framing, odd modulus `1 < N`, unit root range `0 < r < N`, and
coprimality `Nat.gcd r N = 1`. -/
@[expose] def isValidSecretKey (sk : List Bool) : Bool :=
  let N := ofBits (undelimit sk)
  let rest := dropDelimited sk
  let usePos := (undelimit rest == [true])
  let r := ofBits (dropDelimited rest)
  (sk == secretKey N usePos r) && decide (1 < N) && decide (N % 2 = 1) &&
    decide (0 < r) && decide (r < N) && decide (Nat.gcd r N = 1)

private theorem isValidSecretKey_secretKey_unit (d : ModulusDesc) (usePos : Bool)
    (r : (ZMod (d.p * d.q))ˣ) :
    isValidSecretKey (secretKey (d.p * d.q) usePos r.val.val) = true := by
  have hpos : 0 < r.val.val := Nat.pos_of_ne_zero fun h => r.ne_zero ((ZMod.val_eq_zero _).mp h)
  have hp_odd := Nat.odd_iff.mp (d.prime_p.odd_of_ne_two (by have := d.two_lt_p; omega))
  have hq_odd := Nat.odd_iff.mp (d.prime_q.odd_of_ne_two (by have := d.two_lt_q; omega))
  have hbool : (encBool usePos == [true]) = usePos := by cases usePos <;> rfl
  simp only [isValidSecretKey, secretKey, encSecretKey, undelimit_encProd, dropDelimited_encProd,
    ofBits_encNat, hbool, beq_self_eq_true, Bool.and_eq_true, decide_eq_true_eq, true_and]
  exact ⟨⟨⟨⟨d.one_lt_mul, by rw [Nat.mul_mod, hp_odd, hq_odd]⟩, hpos⟩, r.val.val_lt⟩,
    ZMod.val_coe_unit_coprime r⟩

private theorem computableInPolyTime_isValidSecretKey :
    ComputableInPolyTime isValidSecretKey encBits encBool := by
  have _ := @ComputableInPolyTime.binary_gcd'
  realize_ppt [isValidSecretKey, secretKey, encSecretKey]

attribute [local fun_prop] computableInPolyTime_isValidSecretKey

/-- Deterministic validated Cocks 1-bit decryption under `sk = secretKey N usePos r`: validates
canonical secret-key framing and unit root (`isValidSecretKey sk`), canonical
`ct = encProd encNat encNat (c₁, c₂)` framing, canonical residue bounds `c₁ < N` and `c₂ < N` on
both branches, and coprimality `Nat.gcd ((c + 2 * r) % N) N = 1` on the selected branch
`c = if usePos then c₁ else c₂`, returning `some (decide (jacobiSym ((c + 2 * r) % N : ℤ) N = -1))`
on valid unit evaluations and `none` otherwise. Textbook dual-branch Cocks decryption is CPA-only;
exposing a chosen-ciphertext decryption oracle requires an authenticated CCA transform binding both
branches. -/
@[expose] def decrypt (sk ct : List Bool) : Option Bool :=
  let N := ofBits (undelimit sk)
  let rest := dropDelimited sk
  let usePos := (undelimit rest == [true])
  let r := ofBits (dropDelimited rest)
  let c₁ := ofBits (undelimit ct)
  let c₂ := ofBits (dropDelimited ct)
  let c := if usePos then c₁ else c₂
  let s := (c + 2 * r) % N
  if isValidSecretKey sk && (ct == encProd encNat encNat (c₁, c₂)) &&
      decide (c₁ < N) && decide (c₂ < N) && decide (Nat.gcd s N = 1) then
    some (decide (jacobiSym (s : ℤ) N = -1))
  else
    none

/-- Exact rejection characterization for validated 1-bit Cocks decryption `decrypt`. -/
theorem decrypt_eq_none_iff {sk ct : List Bool} :
    decrypt sk ct = none ↔
      ¬ (isValidSecretKey sk = true ∧
        ct = encProd encNat encNat (ofBits (undelimit ct), ofBits (dropDelimited ct)) ∧
        ofBits (undelimit ct) < ofBits (undelimit sk) ∧
        ofBits (dropDelimited ct) < ofBits (undelimit sk) ∧
        Nat.Coprime
          (((if undelimit (dropDelimited sk) == [true] then ofBits (undelimit ct)
              else ofBits (dropDelimited ct)) +
            2 * ofBits (dropDelimited (dropDelimited sk))) % ofBits (undelimit sk))
          (ofBits (undelimit sk))) := by
  dsimp only [decrypt]
  rw [ite_eq_right_iff, Nat.coprime_iff_gcd_eq_one]
  simp only [reduceCtorEq, imp_false, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

/-- Bitwise multi-bit Cocks encryption (`Encryption.bitwiseEncrypt encrypt`). -/
@[expose] noncomputable def encryptWord (n : ℕ) (pk bits : List Bool) : ProbComp (List Bool) :=
  Encryption.bitwiseEncrypt encrypt n pk bits

/-- Bitwise multi-bit validated Cocks decryption: checks secret-key validity
(`isValidSecretKey sk`) and canonical `encList encBits` framing on the bit-ciphertext list
`frames ct`, then runs `List.mapM (decrypt sk)`, returning `none` on an invalid secret key,
framing mismatch, or any rejected bit ciphertext. -/
@[expose] def decryptWord (sk ct : List Bool) : Option (List Bool) :=
  let cts := frames ct
  if isValidSecretKey sk && (ct == encList encBits cts) then
    cts.mapM (decrypt sk)
  else
    none

/-- On a valid secret key and canonically framed list of bit ciphertexts, `decryptWord sk` runs
`List.mapM (decrypt sk)`. -/
@[simp] theorem decryptWord_encList {sk : List Bool} (hsk : isValidSecretKey sk = true)
    (cts : List (List Bool)) :
    decryptWord sk (encList encBits cts) = cts.mapM (decrypt sk) := by
  have hframes : frames (encList encBits cts) = cts := by
    rw [frames_encList]
    exact List.map_id cts
  simp only [decryptWord, hsk, hframes, beq_self_eq_true, Bool.and_self, ↓reduceIte]

/-- `encryptBitNat` is computable in polynomial time. -/
theorem computableInPolyTime_encryptBitNat {α : Type} {input : α ↪ List Bool}
    {N a t : α → ℕ}
    (hN : ComputableInPolyTime N input encNat)
    (ha : ComputableInPolyTime a input encNat)
    (ht : ComputableInPolyTime t input encNat) :
    ComputableInPolyTime (fun x => encryptBitNat (N x) (a x) (t x)) input encNat := by
  realize_ppt [encryptBitNat]

attribute [local fun_prop] computableInPolyTime_encryptBitNat

/-- `encrypt` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPTOn_encrypt :
    IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, m⟩ => encrypt n pk m) := by
  have _ := @ComputableInPolyTime.optionIsSome
  have _ := @ComputableInPolyTime.optionGetD
  have hcond : ComputableInPolyTime
      (fun x : ℕ × List Bool × Bool => decide (isValidPublicKey x.2.1 = true))
      (encKeyedInput encBool) encBool := by
    simp only [Bool.decide_eq_true]
    realize_ppt
  refine IsPPTOn.ite hcond ?_ (by realize_ppt)
  realize_ppt [encryptPairNat]

/-- `decrypt` is computable in polynomial time under `encSilentOption encBool`. -/
theorem computableInPolyTime_decrypt :
    ComputableInPolyTime (fun x : List Bool × List Bool => decrypt x.1 x.2)
      (encProd encBits encBits) (encSilentOption encBool) := by
  have _ := @ComputableInPolyTime.binary_gcd'
  refine ComputableInPolyTime.ite (by realize_ppt)
    ((ComputableInPolyTime.optionSome encBool).comp (by realize_ppt))
    (.const none)

/-- `encryptWord` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPTOn_encryptWord :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨n, pk, bits⟩ => encryptWord n pk bits) :=
  Encryption.isPPTOn_bitwiseEncrypt isPPTOn_encrypt

/-- `decryptWord` is computable in polynomial time under `encSilentOption encBits`. -/
theorem computableInPolyTime_decryptWord :
    ComputableInPolyTime (fun x : List Bool × List Bool => decryptWord x.1 x.2)
      (encProd encBits encBits) (encSilentOption encBits) := by
  have hdec := computableInPolyTime_decrypt
  have hvsk : ComputableInPolyTime (fun x : List Bool × List Bool => isValidSecretKey x.1)
      (encProd encBits encBits) encBool :=
    computableInPolyTime_isValidSecretKey.comp (ComputableInPolyTime.fst encBits encBits)
  have hcts : ComputableInPolyTime (fun x : List Bool × List Bool => frames x.2)
      (encProd encBits encBits) (encList encBits) :=
    computableInPolyTime_frames.comp (ComputableInPolyTime.snd encBits encBits)
  have hframe : ComputableInPolyTime
      (fun x : List Bool × List Bool => x.2 == encList encBits (frames x.2))
      (encProd encBits encBits) encBool :=
    (ComputableInPolyTime.snd encBits encBits).beq hcts.encoding_comp
  have hvalid : ComputableInPolyTime
      (fun x : List Bool × List Bool =>
        isValidSecretKey x.1 && (x.2 == encList encBits (frames x.2)))
      (encProd encBits encBits) encBool :=
    ComputableInPolyTime.bool_and.comp (hvsk.prod hframe)
  have hall : ComputableInPolyTime
      (fun x : List Bool × List Bool => (frames x.2).all fun c => (decrypt x.1 c).isSome)
      (encProd encBits encBits) encBool :=
    ComputableInPolyTime.allWithInput hcts (by realize_ppt)
  have hmap : ComputableInPolyTime
      (fun x : List Bool × List Bool =>
        Encryption.bitwiseDecrypt (fun sk c => (decrypt sk c).getD false) x.1 x.2)
      (encProd encBits encBits) encBits :=
    Encryption.computableInPolyTime_bitwiseDecrypt (by realize_ppt)
  refine ((ComputableInPolyTime.bool_and.comp (hvalid.prod hall)).ite
      ((ComputableInPolyTime.optionSome encBits).comp hmap) (.const none)).of_enc_eq
    fun ⟨sk, ct⟩ => ?_
  dsimp only [decryptWord, Encryption.bitwiseDecrypt, Function.comp_apply]
  rw [Cslib.ForMathlib.Option.list_mapM_eq_if_all_isSome false]
  congr 1
  rcases Bool.eq_false_or_eq_true (isValidSecretKey sk && (ct == encList encBits (frames ct)))
      with h₁ | h₁ <;>
    rcases Bool.eq_false_or_eq_true ((frames ct).all fun c => (decrypt sk c).isSome)
      with h₂ | h₂ <;>
    simp only [h₁, h₂, Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]

/-! ### Ideal encryption closeness and CRT-boundary decryption-error analysis -/

/-- When `t : (ZMod (d.p * d.q))ˣ`, `encryptBitNat` computes `(encryptBit a t.val).val`. -/
theorem encryptBitNat_eq_encryptBit_val (d : ModulusDesc) (a : ZMod (d.p * d.q))
    (t : (ZMod (d.p * d.q))ˣ) :
    encryptBitNat (d.p * d.q) a.val t.val.val = (encryptBit a t).val := by
  have hpos : 0 < d.p * d.q := Nat.pos_of_ne_zero (NeZero.ne (d.p * d.q))
  have hinv : (BinaryGcd.modInv t.val.val (d.p * d.q) : ZMod (d.p * d.q)) =
      (t⁻¹ : (ZMod (d.p * d.q))ˣ) := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val hpos (ZMod.val_coe_unit_coprime t),
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.inv_eq_of_mul_eq_one (d.p * d.q) t.val ↑t⁻¹ (Units.mul_inv t)]
  rw [encryptBitNat, ← ZMod.val_natCast_of_lt (a := (t.val.val + _) % _) (Nat.mod_lt _ hpos)]
  congr 1
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, hinv,
    encryptBit]

private theorem closeTo_encryptBitNat_idealEncryptBit (d : ModulusDesc) (m : Bool) (n : ℕ)
    (x : ZMod (d.p * d.q)) :
    CloseTo
      ((ProbComp.eval (sampleJacobiSign m n (d.p * d.q))).map
        fun o => o.map fun t => encryptBitNat (d.p * d.q) x.val t)
      ((idealEncryptBit d x m).map fun c => some c.val)
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  have hright :
      ((idealEncryptBit d x m).map fun c => some c.val) =
      ((PMF.uniformOfFintype (jacobiSignSet d.p d.q m)).map fun u => some u.val.val.val).map
        fun o => o.map fun t => encryptBitNat (d.p * d.q) x.val t := by
    simp only [idealEncryptBit, PMF.map_comp]
    congr 1; funext u
    simp only [Function.comp_def, Option.map_some, encryptBitNat_eq_encryptBit_val]
  rw [hright]
  exact (closeTo_sampleJacobiSign d m n).map _

private def encryptPairOpt (c₁ c₂ : Option ℕ) : Option (ℕ × ℕ) :=
  if c₁.isSome && c₂.isSome then some (c₁.getD 0, c₂.getD 0) else none

private theorem ite_isSome_eq_elim_encryptPairOpt {α : Type*} (f g : ℕ → ℕ) (k : ℕ × ℕ → α)
    (z : α) (t₁ t₂ : Option ℕ) :
    (if t₁.isSome && t₂.isSome then k (f (t₁.getD 0), g (t₂.getD 0)) else z) =
      (encryptPairOpt (t₁.map f) (t₂.map g)).elim z k := by
  cases t₁ <;> cases t₂ <;> rfl

private theorem ite_isSome_pair_map_fst (usePos : Bool) (f : ℕ → ℕ) (c₂ : ℕ) (t₁ : Option ℕ)
    (b : Bool) :
    (if t₁.isSome && b then
        encProd encNat encNat (if usePos then (f (t₁.getD 0), c₂) else (c₂, f (t₁.getD 0)))
      else []) =
      (if (t₁.map f).isSome && b then
        encProd encNat encNat
          (if usePos then ((t₁.map f).getD 0, c₂) else (c₂, (t₁.map f).getD 0))
      else []) := by
  cases t₁ <;> rfl

private theorem closeTo_sampleJacobiSign_pair (d : ModulusDesc)
    (m₁ m₂ : Bool) (n : ℕ) (x₁ x₂ : ZMod (d.p * d.q)) :
    CloseTo
      ((ProbComp.eval (sampleJacobiSign m₁ n (d.p * d.q))).bind fun t₁ =>
        (ProbComp.eval (sampleJacobiSign m₂ n (d.p * d.q))).map fun t₂ =>
          encryptPairOpt (t₁.map (encryptBitNat (d.p * d.q) x₁.val))
            (t₂.map (encryptBitNat (d.p * d.q) x₂.val)))
      ((idealEncryptBit d x₁ m₁).bind fun c₁ =>
        (idealEncryptBit d x₂ m₂).map fun c₂ => some (c₁.val, c₂.val))
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hsum : ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) + ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) =
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_inj.mpr (NNReal.eq (by push_cast; ring))
  rw [← hsum]
  simpa only [pmf_norm, PMF.map, Function.comp_def, encryptPairOpt, Option.isSome_some,
    Bool.and_self, ↓reduceIte, Option.getD_some] using
    CloseTo.bind (closeTo_encryptBitNat_idealEncryptBit d m₁ n x₁) fun c₁ _ =>
      (closeTo_encryptBitNat_idealEncryptBit d m₂ n x₂).map (encryptPairOpt c₁)

/-- Replacing probabilistic `encrypt n (publicKey N a.val.val) m` by the ideal law
`idealEncryptPair d a.val m` changes distributions by at most `1 / 2 ^ n` in `CloseTo`. -/
theorem closeTo_encrypt_idealEncrypt (d : ModulusDesc) (a : (ZMod (d.p * d.q))ˣ)
    (m : Bool) (n : ℕ) :
    CloseTo (ProbComp.eval (encrypt n (publicKey (d.p * d.q) a.val.val) m))
      ((idealEncryptPair d a.val m).map fun p => encProd encNat encNat (p.1.val, p.2.val))
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  let finish : Option (ℕ × ℕ) → List Bool := fun o => o.elim [] (encProd encNat encNat)
  have hmap := (closeTo_sampleJacobiSign_pair d m m n a.val (-a.val)).map finish
  rw [encrypt, isValidPublicKey_publicKey_unit]
  simpa only [↓reduceIte, encryptPairNat, publicKey, undelimit_encProd, dropDelimited_encProd,
    ofBits_encNat, ← val_neg_unit d a, idealEncryptPair, finish, pmf_norm, PMF.map,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, Function.comp_def, Option.elim_some,
    apply_ite ProbComp.eval, ProbComp.eval_pure, ← apply_ite PMF.pure,
    ite_isSome_eq_elim_encryptPairOpt (encryptBitNat (d.p * d.q) a.val.val)
      (encryptBitNat (d.p * d.q) (-a.val).val) (encProd encNat encNat) []] using hmap

private theorem decrypt_branch_of_unit (d : ModulusDesc) (usePos : Bool)
    {a : (ZMod (d.p * d.q))ˣ} {r : ZMod (d.p * d.q)}
    (hr : r ^ 2 = if usePos then (a : ZMod (d.p * d.q)) else -a) (m : Bool)
    {t : (ZMod (d.p * d.q))ˣ} (ht : t ∈ jacobiSignSet d.p d.q m)
    (hunit : IsUnit (1 + r * (t⁻¹ : (ZMod (d.p * d.q))ˣ)))
    {other : ℕ} (hother : other < d.p * d.q) :
    decrypt (secretKey (d.p * d.q) usePos r.val)
      (encProd encNat encNat (if usePos then ((encryptBit (a : ZMod (d.p * d.q)) t).val, other)
        else (other, (encryptBit (-(a : ZMod (d.p * d.q))) t).val))) = some m := by
  have hpos : 0 < d.p * d.q := Nat.pos_of_ne_zero (NeZero.ne (d.p * d.q))
  have hr_unit : IsUnit r := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp <| by
    rw [hr]
    cases usePos
    · exact a.isUnit.neg
    · exact a.isUnit
  have hvsk : isValidSecretKey (secretKey (d.p * d.q) usePos r.val) = true := by
    simpa only [IsUnit.unit_spec] using isValidSecretKey_secretKey_unit d usePos hr_unit.unit
  have hbool : (encBool usePos == [true]) = usePos := by cases usePos <;> rfl
  let target : ZMod (d.p * d.q) := if usePos then (a : ZMod (d.p * d.q)) else -a
  have hval_eq : (((encryptBit target t).val + 2 * r.val) % (d.p * d.q)) =
      (encryptBit target t + 2 * r).val := by
    rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ hpos)]
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      ZMod.natCast_zmod_val]
  have hcop : (encryptBit target t + 2 * r).val.gcd (d.p * d.q) = 1 := by
    rw [← Nat.coprime_iff_gcd_eq_one, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val,
      encryptBit_add_two_mul hr]
    exact t.isUnit.mul (hunit.pow 2)
  have hjac : decide (jacobiSym ((encryptBit target t + 2 * r).val : ℤ) (d.p * d.q) = -1) = m := by
    rw [jacobiSym_encryptBit_add hr hunit, (mem_jacobiSignSet_iff d.p d.q m t).mp ht]
    cases m <;> decide
  simp only [decrypt, hvsk, Bool.true_and]
  cases usePos <;>
    simp only [secretKey, encSecretKey, Bool.false_eq_true, ↓reduceIte, undelimit_encProd,
      dropDelimited_encProd, ofBits_encNat, hbool, beq_self_eq_true,
      decide_eq_true (ZMod.val_lt _), decide_eq_true hother, Bool.and_self] <;>
    simp only [target, Bool.false_eq_true, ↓reduceIte] at hval_eq hcop hjac <;>
    simp only [hval_eq, hcop, hjac, decide_true, Bool.and_self, ↓reduceIte]

private theorem unit_eq_neg_of_not_isUnit_one_add_mul_inv {p : ℕ} (hp : p.Prime)
    (a : ZMod p) (u : (ZMod p)ˣ) (h : ¬ IsUnit (1 + a * (u⁻¹ : (ZMod p)ˣ))) :
    (u : ZMod p) = -a := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isUnit_iff_ne_zero, not_not] at h
  have hmul := congrArg (· * (u : ZMod p)) h
  rw [add_mul, one_mul, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one,
    zero_mul, add_eq_zero_iff_eq_neg'] at hmul
  exact neg_eq_iff_eq_neg.mp hmul.symm

/-- If `1 + r * t⁻¹` fails to be a unit modulo `d.p * d.q`, then one Chinese remainder
component of `t` matches `-r` modulo `d.p` or `d.q`. -/
theorem crt_not_isUnit_one_add_mul_inv (d : ModulusDesc) (r : ZMod (d.p * d.q))
    (t : (ZMod (d.p * d.q))ˣ) (hnu : ¬ IsUnit (1 + r * (t⁻¹ : (ZMod (d.p * d.q))ˣ))) :
    let hcop := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
    ((unitsChineseRemainder hcop t).1 : ZMod d.p) =
        -(ZMod.chineseRemainder hcop r).1 ∨
      ((unitsChineseRemainder hcop t).2 : ZMod d.q) =
        -(ZMod.chineseRemainder hcop r).2 := by
  intro hcop
  let hc := ZMod.chineseRemainder hcop
  let e := unitsChineseRemainder hcop
  have hnu' : ¬ IsUnit (hc (1 + r * (t⁻¹ : (ZMod (d.p * d.q))ˣ))) := fun h => hnu <| by
    have h' : IsUnit (hc.symm (hc (1 + r * (t⁻¹ : (ZMod (d.p * d.q))ˣ)))) :=
      h.map hc.symm.toRingHom
    rwa [hc.symm_apply_apply] at h'
  rw [map_add, map_one, map_mul, Prod.isUnit_iff, not_and_or] at hnu'
  rcases hnu' with hnp | hnq
  · left
    rw [Prod.fst_add, Prod.fst_one, Prod.fst_mul,
      (coe_unitsChineseRemainder_fst hcop t⁻¹).symm,
      show (e t⁻¹).1 = (e t).1⁻¹ from congrArg Prod.fst (map_inv e t)] at hnp
    exact unit_eq_neg_of_not_isUnit_one_add_mul_inv d.prime_p (hc r).1 (e t).1 hnp
  · right
    rw [Prod.snd_add, Prod.snd_one, Prod.snd_mul,
      (coe_unitsChineseRemainder_snd hcop t⁻¹).symm,
      show (e t⁻¹).2 = (e t).2⁻¹ from congrArg Prod.snd (map_inv e t)] at hnq
    exact unit_eq_neg_of_not_isUnit_one_add_mul_inv d.prime_q (hc r).2 (e t).2 hnq

/-- At most `(d.p - 1) + (d.q - 1)` units `t : (ZMod (d.p * d.q))ˣ` violate the Cocks decryption
unit guard `IsUnit (1 + r * t⁻¹)`. -/
theorem card_nonunit_one_add_mul_inv_le (d : ModulusDesc) (r : ZMod (d.p * d.q)) :
    (Finset.univ.filter fun t : (ZMod (d.p * d.q))ˣ =>
      ¬ IsUnit (1 + r * (t⁻¹ : (ZMod (d.p * d.q))ˣ))).card ≤ (d.p - 1) + (d.q - 1) := by
  classical
  have hcop : d.p.Coprime d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
  let hc := ZMod.chineseRemainder hcop
  let e := unitsChineseRemainder hcop
  let badP : Finset ((ZMod d.p)ˣ × (ZMod d.q)ˣ) :=
    Finset.univ.filter fun uv => ((uv.1 : ZMod d.p) = -(hc r).1)
  let badQ : Finset ((ZMod d.p)ˣ × (ZMod d.q)ˣ) :=
    Finset.univ.filter fun uv => ((uv.2 : ZMod d.q) = -(hc r).2)
  have hsub :
      Finset.image e (Finset.univ.filter fun t : (ZMod (d.p * d.q))ˣ =>
        ¬ IsUnit (1 + r * (t⁻¹ : (ZMod (d.p * d.q))ˣ))) ⊆ badP ∪ badQ := by
    intro uv huv
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp huv
    simpa only [Finset.mem_union, badP, badQ, Finset.mem_filter, Finset.mem_univ, true_and] using
      crt_not_isUnit_one_add_mul_inv d r t (Finset.mem_filter.mp ht).2
  have hbadP : badP.card ≤ d.q - 1 := by
    have hinj : Set.InjOn (Prod.snd : (ZMod d.p)ˣ × (ZMod d.q)ˣ → (ZMod d.q)ˣ) badP :=
      fun _ hx _ hy heq => Prod.ext
        (Units.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)) heq
    have hcP := Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _) hinj
    rwa [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime d.prime_q] at hcP
  have hbadQ : badQ.card ≤ d.p - 1 := by
    have hinj : Set.InjOn (Prod.fst : (ZMod d.p)ˣ × (ZMod d.q)ˣ → (ZMod d.p)ˣ) badQ :=
      fun _ hx _ hy heq => Prod.ext heq
        (Units.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
    have hcQ := Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) hinj
    rwa [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime d.prime_p] at hcQ
  have he_inj : Function.Injective e := e.injective
  finset_card [hsub, hbadP, hbadQ, he_inj]

private theorem bad_jacobi_fraction_le (d : ModulusDesc) (n : ℕ) (m : Bool)
    (hn : 3 ≤ n) (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) :
    (((d.p - 1) + (d.q - 1) : ℕ) : ℝ≥0∞) / ((jacobiSignSet d.p d.q m).card : ℝ≥0∞) ≤
      ((8 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hp1 := two_pow_pred_le_prime_sub_one d.prime_p d.two_lt_p hsize.1
  have hq1 := two_pow_pred_le_prime_sub_one d.prime_q d.two_lt_q hsize.2
  have hnat : ((d.p - 1) + (d.q - 1)) * 2 ^ n ≤ 8 * (jacobiSignSet d.p d.q m).card := by
    have hcard := two_mul_card_jacobiSignSet d m
    have hsplit : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have h1 := Nat.mul_le_mul_left (d.p - 1) hq1
    have h2 := (Nat.mul_le_mul_left (d.q - 1) hp1).trans_eq (Nat.mul_comm _ _)
    nlinarith
  obtain ⟨⟨u, hu⟩⟩ := (inferInstance : Nonempty (jacobiSignSet d.p d.q m))
  rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_ofNat, ENNReal.coe_pow,
    ENNReal.coe_ofNat,
    ENNReal.div_le_iff (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨u, hu⟩).ne')
      (ENNReal.natCast_ne_top _), div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
  exact_mod_cast hnat

/-- Bound decryption failure of `idealEncryptPair d a m` under `secretKey (d.p * d.q) usePos
r.val` whenever `r ^ 2 = if usePos then a else -a` by the uniform bad-mask measure where
`¬ IsUnit (1 + r * t⁻¹)`. -/
theorem toOuterMeasure_decrypt_idealEncryptPair_ne_le_of_bad_le (d : ModulusDesc)
    (usePos : Bool) {a : (ZMod (d.p * d.q))ˣ} {r : ZMod (d.p * d.q)}
    (hr : r ^ 2 = if usePos then (a : ZMod (d.p * d.q)) else -a)
    (m : Bool) {B : ℝ≥0∞}
    (hbad : (PMF.uniformOfFintype (jacobiSignSet d.p d.q m)).toOuterMeasure
      {t | ¬ IsUnit (1 + r * (t.val⁻¹ : (ZMod (d.p * d.q))ˣ))} ≤ B) :
    ((idealEncryptPair d (a : ZMod (d.p * d.q)) m).map fun p =>
      encProd encNat encNat (p.1.val, p.2.val)).toOuterMeasure
        {ct | decrypt (secretKey (d.p * d.q) usePos r.val) ct ≠ some m} ≤ B := by
  classical
  let bad : Set (jacobiSignSet d.p d.q m) :=
    {t | ¬ IsUnit (1 + r * (t.val⁻¹ : (ZMod (d.p * d.q))ˣ))}
  have hrew : ((idealEncryptPair d (a : ZMod (d.p * d.q)) m).map fun p =>
      encProd encNat encNat (p.1.val, p.2.val)) =
      (PMF.uniformOfFintype (jacobiSignSet d.p d.q m)).bind fun t =>
        (PMF.uniformOfFintype (jacobiSignSet d.p d.q m)).map fun s =>
          encProd encNat encNat (if usePos then ((encryptBit (a : ZMod (d.p * d.q)) t.val).val,
            (encryptBit (-(a : ZMod (d.p * d.q))) s.val).val)
            else ((encryptBit (a : ZMod (d.p * d.q)) s.val).val,
            (encryptBit (-(a : ZMod (d.p * d.q))) t.val).val)) := by
    simp only [idealEncryptPair, idealEncryptBit, pmf_norm]
    cases usePos
    · pmf_swap
    · rfl
  rw [hrew]
  refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ bad _ 0 fun t _ ht => ?_).trans
    ((add_zero _).trans_le hbad)
  rw [nonpos_iff_eq_zero]
  refine Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun ct hct hmem => ?_
  rw [PMF.mem_support_map_iff] at hct
  obtain ⟨s, _, rfl⟩ := hct
  cases usePos <;>
    exact hmem (decrypt_branch_of_unit d _ hr m t.property (not_not.mp ht) (ZMod.val_lt _))

private theorem toOuterMeasure_decrypt_idealEncryptPair_ne_le (d : ModulusDesc) (usePos : Bool)
    {a : (ZMod (d.p * d.q))ˣ} {r : ZMod (d.p * d.q)}
    (hr : r ^ 2 = if usePos then (a : ZMod (d.p * d.q)) else -a) (m : Bool) (n : ℕ)
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) :
    ((idealEncryptPair d (a : ZMod (d.p * d.q)) m).map fun p =>
      encProd encNat encNat (p.1.val, p.2.val)).toOuterMeasure
        {ct | decrypt (secretKey (d.p * d.q) usePos r.val) ct ≠ some m} ≤
      ((8 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  classical
  by_cases hn : n ≤ 2
  · refine (Probability.PMF.toOuterMeasure_le_one _ _).trans ?_
    rw [← ENNReal.coe_one, ENNReal.coe_le_coe, one_le_div (by positivity)]
    exact (pow_le_pow_right₀ (by norm_num) hn).trans (by norm_num)
  · refine toOuterMeasure_decrypt_idealEncryptPair_ne_le_of_bad_le d usePos hr m ?_
    refine le_trans ?_ (bad_jacobi_fraction_le d n m (by omega) hsize)
    rw [Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_coe, div_eq_mul_inv]
    gcongr
    exact (Finset.card_le_card_of_injOn Subtype.val
      (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
      Subtype.val_injective.injOn).trans (card_nonunit_one_add_mul_inv_le d r)

/-- Probabilistic Cocks 1-bit encryption fails decryption with probability at most `9 / 2 ^ n`
when `n ≤ d.p.size ∧ n ≤ d.q.size` and `r ^ 2 = if usePos then a else -a`. -/
theorem toOuterMeasure_decrypt_encrypt_ne_le (d : ModulusDesc) (usePos : Bool)
    {a : (ZMod (d.p * d.q))ˣ} {r : ZMod (d.p * d.q)}
    (hr : r ^ 2 = if usePos then (a : ZMod (d.p * d.q)) else -a) (m : Bool) (n : ℕ)
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) :
    (ProbComp.eval (encrypt n (publicKey (d.p * d.q) a.val.val) m)).toOuterMeasure
        {ct | decrypt (secretKey (d.p * d.q) usePos r.val) ct ≠ some m} ≤
      ((9 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hclose := closeTo_encrypt_idealEncrypt d a m n
    {ct | decrypt (secretKey (d.p * d.q) usePos r.val) ct ≠ some m}
  have hideal := toOuterMeasure_decrypt_idealEncryptPair_ne_le d usePos hr m n hsize
  have hadd : ((8 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((9 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add]; congr 1; ring
  exact hclose.trans ((add_le_add hideal le_rfl).trans_eq hadd)

/-- Decompose any key pair in `(ProbComp.eval (keyGen gen n)).support` into a modulus descriptor
`d` in the support of `gen n`, a sign bit `usePos`, and units `rUnit, aUnit` satisfying
`rUnit ^ 2 ≠ 1`, `aUnit = if usePos then rUnit ^ 2 else -(rUnit ^ 2)`, and
`(rUnit : ZMod (d.p * d.q)) ^ 2 = if usePos then (aUnit : ZMod (d.p * d.q)) else -aUnit`. -/
theorem exists_keyGen_support {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) :
    ∃ d ∈ (ProbComp.eval (gen n)).support, ∃ (usePos : Bool) (rUnit aUnit : (ZMod (d.p * d.q))ˣ),
      rUnit ^ 2 ≠ 1 ∧
      aUnit = (if usePos then rUnit ^ 2 else -(rUnit ^ 2)) ∧
      ((rUnit : ZMod (d.p * d.q)) ^ 2 =
        if usePos then (aUnit : ZMod (d.p * d.q)) else -aUnit) ∧
      keys = (publicKey (d.p * d.q) aUnit.val.val, secretKey (d.p * d.q) usePos rUnit.val.val) := by
  supp_cases hkeys [keyGen] with ⟨d, hd, usePos, r, hr, rfl⟩
  obtain ⟨rUnit, hnt, hrVal⟩ := exists_nontrivial_unit_of_mem_support_sampleNontrivialUnit d n r hr
  let aUnit : (ZMod (d.p * d.q))ˣ := if usePos then rUnit ^ 2 else -(rUnit ^ 2)
  have haVal : aUnit.val.val =
      (if usePos then r * r % (d.p * d.q)
        else (d.p * d.q - r * r % (d.p * d.q)) % (d.p * d.q)) := by
    rw [← hrVal]; exact (signedSq_nat_eq d usePos rUnit).symm
  have hrSq : (rUnit : ZMod (d.p * d.q)) ^ 2 =
      if usePos then (aUnit : ZMod (d.p * d.q)) else -aUnit := by
    cases usePos <;> simp [aUnit]
  refine ⟨d, hd, usePos, rUnit, aUnit, hnt, rfl, hrSq, ?_⟩
  rw [← haVal, ← hrVal]

/-- Over any key pair `(pk, sk)` in the support of `keyGen gen n` arising from moduli whose prime
factors each have at least `n` bits (`n ≤ d.p.size ∧ n ≤ d.q.size`, so `N = d.p * d.q` has at least
`2 * n - 1` bits for `n ≥ 1`), `encrypt n pk m` fails decryption under `sk` with probability at
most `9 / 2 ^ n`. -/
theorem toOuterMeasure_decrypt_encrypt_keyGen_ne_le {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support)
    (m : Bool) :
    (ProbComp.eval (encrypt n keys.1 m)).toOuterMeasure {ct | decrypt keys.2 ct ≠ some m} ≤
      ((9 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨d, hd, usePos, rUnit, aUnit, -, -, hrSq, rfl⟩ := exists_keyGen_support hkeys
  dsimp only
  exact toOuterMeasure_decrypt_encrypt_ne_le d usePos (r := rUnit.val) hrSq m n (hsize d hd)

/-- Extracted-key decryption error bound: for any Blum modulus `d` whose prime factors each have at
least `n` bits (`n ≤ d.p.size ∧ n ≤ d.q.size`, so `N = d.p * d.q` has at least `2 * n - 1` bits for
`n ≥ 1`) and any residue `a ∈ jacobiPosSet d.p d.q`, encrypting under
`publicKey (d.p * d.q) a.val.val` and decrypting with the key extracted by
`extractKey (encProd encNat encNat (d.p, d.q)) a.val.val` fails with probability at most
`9 / 2 ^ n`. -/
theorem toOuterMeasure_decrypt_extractKey_encrypt_ne_le (d : ModulusDesc)
    (hblum : IsBlumModulus d.p d.q) (n : ℕ) (hsize : n ≤ d.p.size ∧ n ≤ d.q.size)
    {a : (ZMod (d.p * d.q))ˣ} (ha : a ∈ jacobiPosSet d.p d.q) (m : Bool) :
    (ProbComp.eval (encrypt n (publicKey (d.p * d.q) a.val.val) m)).toOuterMeasure
        {ct | ((extractKey (encProd encNat encNat (d.p, d.q)) a.val.val).bind
          fun sk => decrypt sk ct) ≠ some m} ≤
      ((9 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨hrVal, hrSq⟩ := extractKeyNat_correct d hblum ha
  have hex : extractKey (encProd encNat encNat (d.p, d.q)) a.val.val =
      some (secretKey (d.p * d.q) (isQuadResidueNat d.p d.q a.val.val)
        (if isQuadResidueNat d.p d.q a.val.val then blumSqrt d.p d.q a
          else blumSqrt d.p d.q (-a)).val.val) := by
    simp only [extractKey, undelimit_encProd, dropDelimited_encProd, ofBits_encNat,
      beq_self_eq_true, ↓reduceIte, hrVal, Option.map_some]
  have hrSq' :
      ((if isQuadResidueNat d.p d.q a.val.val then blumSqrt d.p d.q a
          else blumSqrt d.p d.q (-a) : (ZMod (d.p * d.q))ˣ) : ZMod (d.p * d.q)) ^ 2 =
        if isQuadResidueNat d.p d.q a.val.val then (a : ZMod (d.p * d.q)) else -a := by
    have hval := congrArg Units.val hrSq
    cases h : isQuadResidueNat d.p d.q a.val.val <;>
      simp only [h, ↓reduceIte, Bool.false_eq_true, Units.val_pow_eq_pow_val,
        Units.val_neg] at hval ⊢ <;>
      exact hval
  simp only [hex, Option.bind_some]
  exact toOuterMeasure_decrypt_encrypt_ne_le d _ hrSq' m n hsize

private theorem toOuterMeasure_decryptWord_ne_some_le {n : ℕ} {pk sk : List Bool} {ε : ℝ≥0∞}
    (herr : ∀ b : Bool,
      (ProbComp.eval (encrypt n pk b)).toOuterMeasure {ct | decrypt sk ct ≠ some b} ≤ ε) :
    ∀ bits : List Bool,
      (ProbComp.eval (bits.mapM (encrypt n pk))).toOuterMeasure
          {cts | cts.mapM (decrypt sk) ≠ some bits} ≤ (bits.length : ℝ≥0∞) * ε
  | [] => by
    simp only [List.mapM_nil, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply,
      Set.mem_ofPred_eq, Option.pure_def, ne_eq, not_true_eq_false, ↓reduceIte, zero_le]
  | b :: bs => by
    have hstep : ∀ c₀ : List Bool, decrypt sk c₀ = some b →
        (ProbComp.eval (bs.mapM (encrypt n pk))).toOuterMeasure
          ((c₀ :: ·) ⁻¹' {cts : List (List Bool) | cts.mapM (decrypt sk) ≠ some (b :: bs)}) ≤
        (bs.length : ℝ≥0∞) * ε := fun c₀ hc₀ => by
      have hiff : ∀ cs : List (List Bool),
          ((c₀ :: cs).mapM (decrypt sk) ≠ some (b :: bs)) ↔ (cs.mapM (decrypt sk) ≠ some bs) := by
        intro cs; rw [List.mapM_cons, hc₀]; cases cs.mapM (decrypt sk) <;> simp [Option.pure_def]
      simpa only [Set.preimage_ofPred_eq, hiff] using toOuterMeasure_decryptWord_ne_some_le herr bs
    have hbind := Probability.PMF.toOuterMeasure_bind_le_add
      (ProbComp.eval (encrypt n pk b))
      (fun c₀ => (ProbComp.eval (bs.mapM (encrypt n pk))).map (c₀ :: ·))
      {c₀ | decrypt sk c₀ ≠ some b}
      {cts : List (List Bool) | cts.mapM (decrypt sk) ≠ some (b :: bs)}
      ((bs.length : ℝ≥0∞) * ε)
      fun c₀ _ hc₀ => (PMF.toOuterMeasure_map_apply _ _ _).trans_le (hstep c₀ (not_not.mp hc₀))
    simp only [List.mapM_cons, pmf_norm, PMF.map, Function.comp_def] at hbind ⊢
    refine hbind.trans ((add_le_add (herr b) le_rfl).trans_eq ?_)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- Multi-bit decryption error bound for `keyGen gen`: over any key pair `(pk, sk)` in the
support of `keyGen gen n` arising from moduli whose prime factors each have at least `n` bits
(`n ≤ d.p.size ∧ n ≤ d.q.size`, so `N = d.p * d.q` has at least `2 * n - 1` bits for `n ≥ 1`),
encrypting `bits` with `encryptWord` and decrypting with `decryptWord` fails with probability at
most `bits.length * (9 / 2 ^ n)`. -/
theorem toOuterMeasure_decryptWord_encryptWord_keyGen_ne_le {gen : ℕ → ProbComp ModulusDesc}
    {n : ℕ} (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support)
    (bits : List Bool) :
    (ProbComp.eval (encryptWord n keys.1 bits)).toOuterMeasure
        {ct | decryptWord keys.2 ct ≠ some bits} ≤
      (bits.length : ℝ≥0∞) * ((9 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨d, _, usePos, rUnit, _, -, -, -, hkeysEq⟩ := exists_keyGen_support hkeys
  have hsk : isValidSecretKey keys.2 = true := by
    rw [hkeysEq]
    exact isValidSecretKey_secretKey_unit d usePos rUnit
  simp only [encryptWord, Encryption.bitwiseEncrypt, ProbComp.eval_map,
    PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq, decryptWord_encList hsk]
  exact toOuterMeasure_decryptWord_ne_some_le
    (toOuterMeasure_decrypt_encrypt_keyGen_ne_le hsize hkeys) bits

/-! ### Quadratic residuosity reduction, concrete bound, and single-identity PKE security -/

private noncomputable def qrChallenge (adversary : Encryption.Adversary)
    (n N y : ℕ) (usePos m : Bool) (state : List Bool) : ProbComp Bool := do
  let negY := (N - y % N) % N
  let t₁ ← sampleJacobiSign m n N
  let t₂ ← sampleJacobiSign false n N
  let ct :=
    if t₁.isSome && t₂.isSome then
      let cY := encryptBitNat N y (t₁.getD 0)
      let cNegY := encryptBitNat N negY (t₂.getD 0)
      encProd encNat encNat (if usePos then (cY, cNegY) else (cNegY, cY))
    else
      []
  adversary.guess n state ct

/-- **Single-bit QR reduction distinguisher** for single-identity public-key Cocks encryption:
given a QR challenge `(N, y)` with `y ∈ J_N^{+1}`, sample a fair branch bit `usePos`, publish
`pk = publicKey N (if usePos then y else (-y mod N))`, run `adversary.choose n pk`, draw a uniform
bit `bit`, encrypt `msg_bit` in the `y`-branch and `false` in the `(-y)`-branch using
`sampleJacobiSign` (failing closed to `[]` if either sampler returns `none`), and return
`guess ^^ bit`. Its behavioral interface is given by `isPPTOn_qrDistinguisher` and
`advantage_game_le_qr`. -/
noncomputable def qrDistinguisher (adversary : Encryption.Adversary)
    (n : ℕ) (input : ℕ × ℕ) : ProbComp Bool := do
  let usePos ← ProbComp.uniform Bool
  let N := input.1
  let y := input.2
  let negY := (N - y % N) % N
  let a := if usePos then y else negY
  let choice ← adversary.choose n (publicKey N a)
  let bit ← ProbComp.uniform Bool
  let m := if bit then choice.msg₁ else choice.msg₀
  let guess ← qrChallenge adversary n N y usePos m choice.state
  return guess ^^ bit

/-- `qrDistinguisher adversary` is uniformly strict PPT whenever `adversary` is. -/
@[program_certificate]
theorem isPPTOn_qrDistinguisher {adversary : Encryption.Adversary} (hA : adversary.IsPPT) :
    IsPPTOn encQRInput encBool (fun input => qrDistinguisher adversary input.1 input.2) := by
  have _ := @ComputableInPolyTime.optionIsSome
  have _ := @ComputableInPolyTime.optionGetD
  realize_ppt [qrDistinguisher, qrChallenge, publicKey]

/-- Unfolded `ProbComp.eval` form of `qrDistinguisher` exposing the `usePos` coin flip and the
two-stage reduction body without exposing the internal helper `qrChallenge`. -/
theorem eval_qrDistinguisher (adversary : Encryption.Adversary) (n N y : ℕ) :
    ProbComp.eval (qrDistinguisher adversary n (N, y)) =
      ProbComp.eval do
        let usePos ← ProbComp.uniform Bool
        let negY := (N - y % N) % N
        let a := if usePos then y else negY
        let choice ← adversary.choose n (publicKey N a)
        let bit ← ProbComp.uniform Bool
        let m := if bit then choice.msg₁ else choice.msg₀
        let t₁ ← sampleJacobiSign m n N
        let t₂ ← sampleJacobiSign false n N
        let ct :=
          if t₁.isSome && t₂.isSome then
            let cY := encryptBitNat N y (t₁.getD 0)
            let cNegY := encryptBitNat N negY (t₂.getD 0)
            encProd encNat encNat (if usePos then (cY, cNegY) else (cNegY, cY))
          else
            []
        let guess ← adversary.guess n choice.state ct
        return guess ^^ bit := by
  simp only [qrDistinguisher, qrChallenge, ProbComp.eval_bind, bind_assoc]

private noncomputable def qrMixBody (adversary : Encryption.Adversary) (n : ℕ)
    (d : ModulusDesc) (y : (ZMod (d.p * d.q))ˣ) (bit : Bool) : Game := do
  let usePos ← PMF.uniformOfFintype Bool
  let N := d.p * d.q
  let negY := (N - y.val.val % N) % N
  let a := if usePos then y.val.val else negY
  let choice ← ProbComp.eval (adversary.choose n (publicKey N a))
  let m := if bit then choice.msg₁ else choice.msg₀
  ProbComp.eval (qrChallenge adversary n N y.val.val usePos m choice.state)

private noncomputable def qrMix (setup : ℕ → PMF ModulusDesc)
    (adversary : Encryption.Adversary) (isReal bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  if isReal then
    let y ← PMF.uniformOfFintype (quadResidueSet d.p d.q)
    qrMixBody adversary n d y.val bit
  else
    let y ← PMF.uniformOfFintype (positiveNonresidues d.p d.q)
    qrMixBody adversary n d y.val bit

private theorem eval_qrGame_eq (setup : ℕ → PMF ModulusDesc)
    (adversary : Encryption.Adversary) (isReal : Bool) (n : ℕ) :
    (if isReal then qrRealGame else qrIdealGame) setup (qrDistinguisher adversary) n =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        (qrMix setup adversary isReal bit n).map (· ^^ bit) := by
  cases isReal <;>
    · simp only [qrRealGame, qrIdealGame, qrDistinguisher, qrMix, qrMixBody,
        Bool.false_eq_true, ↓reduceIte, pmf_norm, ProbComp.eval_uniform, PMF.monad_bind_eq_bind]
      pmf_swap

private theorem advantage_qrMix_false_le (setup : ℕ → PMF ModulusDesc)
    (adversary : Encryption.Adversary) (n : ℕ) :
    Game.advantage (qrMix setup adversary false false n)
      (qrMix setup adversary false true n) ≤ (1 / 2 ^ n : ℝ≥0) := by
  simp only [qrMix, Bool.false_eq_true, ↓reduceIte, qrMixBody, qrChallenge, pmf_norm,
    PMF.monad_bind_eq_bind]
  peel_binds d y usePos choice
  let N := d.p * d.q
  let cont (cY : Option ℕ) : Game :=
    (ProbComp.eval (sampleJacobiSign false n N)).bind fun t₂ =>
      ProbComp.eval (adversary.guess n choice.state (if cY.isSome && t₂.isSome then
        encProd encNat encNat
          (if usePos then (cY.getD 0, encryptBitNat N ((N - y.val.val.val % N) % N) (t₂.getD 0))
           else (encryptBitNat N ((N - y.val.val.val % N) % N) (t₂.getD 0), cY.getD 0))
        else []))
  have hstep (b : Bool) :
      Game.advantage
        ((ProbComp.eval (sampleJacobiSign b n N)).bind fun t₁ =>
          cont (t₁.map (encryptBitNat N y.val.val.val)))
        (((idealEncryptBit d y.val.val false).map fun c => some c.val).bind cont) ≤
        (1 / 2 ^ (n + 1) : ℝ≥0) := by
    rw [idealEncryptBit_eq_of_mem_positiveNonresidues d y.property false b]
    simpa only [PMF.bind_map, Function.comp_def, N] using
      Game.advantage_bind_le_of_closeTo
        (closeTo_encryptBitNat_idealEncryptBit d b n y.val.val) cont
  simp only [ite_isSome_pair_map_fst usePos (encryptBitNat (d.p * d.q) y.val.val.val)]
  have hsum : (1 / 2 ^ (n + 1) : ℝ≥0) + (1 / 2 ^ (n + 1) : ℝ≥0) = (1 / 2 ^ n : ℝ≥0) := by
    rw [pow_succ]; ring
  rw [← hsum]
  game_trans using [hstep choice.msg₀, hstep choice.msg₁]

private theorem advantage_qrChallenge_qr_le (adversary : Encryption.Adversary)
    (n : ℕ) (d : ModulusDesc) (hblum : IsBlumModulus d.p d.q)
    (usePos : Bool) {y : (ZMod (d.p * d.q))ˣ} (hy : y ∈ quadResidueSet d.p d.q)
    (m : Bool) (st : List Bool) :
    Game.advantage
      (ProbComp.eval (qrChallenge adversary n (d.p * d.q) y.val.val usePos m st))
      ((ProbComp.eval (encrypt n (publicKey (d.p * d.q)
        (if usePos then y else -y : (ZMod (d.p * d.q))ˣ).val.val) m)).bind fun ct =>
        ProbComp.eval (adversary.guess n st ct)) ≤ (2 / 2 ^ n : ℝ≥0) := by
  let k (ct : List Bool) : Game := ProbComp.eval (adversary.guess n st ct)
  let mkCT (o : Option (ℕ × ℕ)) : List Bool :=
    o.elim [] fun p => encProd encNat encNat (if usePos then p else (p.2, p.1))
  let idealLhs : Game :=
    ((idealEncryptBit d y.val m).bind fun cY =>
      (idealEncryptBit d (-y.val) false).map fun cNegY => some (cY.val, cNegY.val)).bind (k ∘ mkCT)
  have hstep1 : Game.advantage
      (ProbComp.eval (qrChallenge adversary n (d.p * d.q) y.val.val usePos m st)) idealLhs ≤
      (1 / 2 ^ n : ℝ≥0) := by
    simpa only [qrChallenge, idealLhs, pmf_norm, ← val_neg_unit d y, k, mkCT, Function.comp_def,
      ite_isSome_eq_elim_encryptPairOpt (encryptBitNat (d.p * d.q) y.val.val)
        (encryptBitNat (d.p * d.q) (-y.val).val)
        (fun p => encProd encNat encNat (if usePos then p else (p.2, p.1))) []] using
      Game.advantage_bind_le_of_closeTo
        (closeTo_sampleJacobiSign_pair d m false n y.val (-y.val)) (k ∘ mkCT)
  have heq_ideal : idealLhs =
      ((idealEncryptPair d (if usePos then y else -y : (ZMod (d.p * d.q))ˣ).val m).map fun p =>
        encProd encNat encNat (p.1.val, p.2.val)).bind k := by
    dsimp only [idealLhs, idealEncryptPair, mkCT]
    rw [show idealEncryptBit d (-y.val) false = idealEncryptBit d (-y.val) m by
      simpa only [Units.val_neg] using idealEncryptBit_eq_of_mem_positiveNonresidues d
        (neg_mem_positiveNonresidues_of_mem_quadResidueSet d.p d.q hblum hy) false m]
    simp only [pmf_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, Function.comp_def,
      Option.elim_some]
    cases usePos
    · simp only [Bool.false_eq_true, ↓reduceIte, Units.val_neg, neg_neg]
      pmf_swap
    · simp only [↓reduceIte]
  have hstep2 : Game.advantage idealLhs
      ((ProbComp.eval (encrypt n (publicKey (d.p * d.q)
        (if usePos then y else -y : (ZMod (d.p * d.q))ˣ).val.val) m)).bind k) ≤
      (1 / 2 ^ n : ℝ≥0) := by
    rw [heq_ideal, Game.advantage_comm]
    exact Game.advantage_bind_le_of_closeTo
      (closeTo_encrypt_idealEncrypt d (if usePos then y else -y) m n) k
  game_trans using [hstep1, hstep2]

private theorem advantage_qrMix_true_idealPublicKey_le {setup : ℕ → PMF ModulusDesc} {n : ℕ}
    (hblum : ∀ d ∈ (setup n).support, IsBlumModulus d.p d.q)
    (adversary : Encryption.Adversary) (bit : Bool) :
    Game.advantage (qrMix setup adversary true bit n)
      (Encryption.publicKeyGame (idealPublicKeyLaw setup n) encrypt adversary bit n) ≤
      (2 / 2 ^ n : ℝ≥0) := by
  simp only [qrMix, ↓reduceIte, qrMixBody, Encryption.publicKeyGame, Encryption.publicKeyGameOn,
    idealPublicKeyLaw, pmf_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ↓reduceIte]
  peel_binds d
  have hrew_gen (body : (ZMod (d.p * d.q))ˣ → Game) :
      ((PMF.uniformOfFintype (jacobiPosSet d.p d.q)).bind fun a => body a.val) =
      (PMF.uniformOfFintype Bool).bind fun usePos =>
        (PMF.uniformOfFintype (quadResidueSet d.p d.q)).bind fun y =>
          body (if usePos then y.val else -y.val) := by
    rw [show ((PMF.uniformOfFintype (jacobiPosSet d.p d.q)).bind fun a => body a.val) =
        ((PMF.uniformOfFintype (jacobiPosSet d.p d.q)).map Subtype.val).bind body by
          rw [PMF.bind_map]; rfl,
      ← uniform_bool_quadResidueSet_eq_jacobiPosSet d (hblum d d_mem)]
    simp only [pmf_norm]
  rw [hrew_gen fun a =>
    (ProbComp.eval (adversary.choose n (publicKey (d.p * d.q) a.val.val))).bind fun choice =>
      (ProbComp.eval (encrypt n (publicKey (d.p * d.q) a.val.val)
        (if bit then choice.msg₁ else choice.msg₀))).bind fun ct =>
        ProbComp.eval (adversary.guess n choice.state ct)]
  peel_binds y usePos
  have hsgn : (if usePos then y.val.val.val else (d.p * d.q - y.val.val.val % (d.p * d.q)) %
      (d.p * d.q)) = (if usePos then y.val else -y.val : (ZMod (d.p * d.q))ˣ).val.val := by
    cases usePos
    · simp only [Bool.false_eq_true, ↓reduceIte, Units.val_neg]; exact (val_neg_unit d y.val).symm
    · rfl
  rw [hsgn]
  peel_binds choice
  exact advantage_qrChallenge_qr_le adversary n d (hblum d d_mem) usePos y.property
    (if bit then choice.msg₁ else choice.msg₀) choice.state

/-- **Quantitative single-identity public-key IND-CPA advantage bound** for probabilistic Cocks
encryption (`keyGen gen`, `encrypt`) reducing to quadratic residuosity
(`QuadraticResiduosityHard`): whenever `gen n` produces Blum moduli whose prime factors each have
at least `n` bits (`n ≤ d.p.size ∧ n ≤ d.q.size`, so `N = d.p * d.q` has at least `2 * n - 1` bits
for `n ≥ 1`), every adversary `adversary` satisfies
`Encryption.advantage ≤ 2 * QR_adv + 15 / 2 ^ n`, where `QR_adv` is the advantage of
`qrDistinguisher adversary`. -/
theorem advantage_game_le_qr {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : Encryption.Adversary) :
    Encryption.advantage (Encryption.game (keyGen gen) encrypt adversary) n ≤
      2 * Game.advantage
        (qrRealGame (fun k => ProbComp.eval (gen k)) (qrDistinguisher adversary) n)
        (qrIdealGame (fun k => ProbComp.eval (gen k)) (qrDistinguisher adversary) n) +
      15 / 2 ^ n := by
  let setup (k : ℕ) : PMF ModulusDesc := ProbComp.eval (gen k)
  let idealPK (bit : Bool) : Game :=
    Encryption.publicKeyGame (idealPublicKeyLaw setup n) encrypt adversary bit n
  have hhop₁ (bit : Bool) :
      Game.advantage
        (ProbComp.eval (Encryption.game (keyGen gen) encrypt adversary bit n)) (idealPK bit) ≤
        5 / 2 ^ n := by
    rw [Encryption.eval_game_eq_publicKeyGame]
    exact Game.advantage_bind_le_of_closeTo (closeTo_keyGen_idealPublicKeyLaw hblum hsize) _
  have hhop₂ (bit : Bool) :
      Game.advantage (idealPK bit) (qrMix setup adversary true bit n) ≤ 2 / 2 ^ n := by
    rw [Game.advantage_comm]
    exact advantage_qrMix_true_idealPublicKey_le hblum adversary bit
  have hmid :
      Game.advantage (qrMix setup adversary true false n) (qrMix setup adversary true true n) ≤
        2 * Game.advantage
          (qrRealGame setup (qrDistinguisher adversary) n)
          (qrIdealGame setup (qrDistinguisher adversary) n) + 1 / 2 ^ n := by
    have hxor := Game.advantage_le_two_mul_uniform_bool_xor
      (fun bit => qrMix setup adversary true bit n)
      (fun bit => qrMix setup adversary false bit n)
    have hreal := eval_qrGame_eq setup adversary true n
    have hideal := eval_qrGame_eq setup adversary false n
    simp only [↓reduceIte, Bool.false_eq_true] at hreal hideal
    rw [← hreal, ← hideal] at hxor
    exact hxor.trans (add_le_add le_rfl (advantage_qrMix_false_le setup adversary n))
  dsimp only [Encryption.advantage]
  game_trans using [hhop₁ false, hhop₂ false, hmid, hhop₂ true, hhop₁ true]

/-- Intermediate single-identity public-key IND-CPA security step toward `#5293` (after Clifford
Cocks, *An Identity Based Encryption Scheme Based on Quadratic Residues*, IMA 2001, not yet in
`references.bib`; this proves single-identity public-key security under `Encryption.INDCPA`, not
full adaptive or selective multi-identity IBE security under `Encryption.IBESemanticOn` /
`Encryption.IBESelectiveOn` with identity hashing or key-extraction queries, which remains open in
`#5293`). Parameterized by a modulus generator `gen : ℕ → ProbComp ModulusDesc` returning Blum
moduli whose prime factors each have at least `n` bits (`n ≤ d.p.size ∧ n ≤ d.q.size`, so
`N = d.p * d.q` has at least `2 * n - 1` bits for `n ≥ 1`), `(keyGen gen, encrypt)` satisfies
`Encryption.INDCPA` from `QuadraticResiduosityHard` alone. -/
theorem indcpa_cocksPKE {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    Encryption.INDCPA (keyGen gen) encrypt := by
  intro adversary hA
  have _ := hQR (qrDistinguisher adversary) (isPPTOn_qrDistinguisher hA)
  negligible using fun n => advantage_game_le_qr (hblum n) (hsize n) adversary

private theorem length_publicKey_le {p q a B : ℕ} (hp : p.size ≤ B) (hq : q.size ≤ B)
    (ha : a < p * q) :
    (publicKey (p * q) a).length ≤ 6 * B + 1 := by
  have hmul : p * q < 2 ^ (2 * B) := by
    rw [two_mul, pow_add]
    exact Nat.mul_lt_mul'' (Nat.size_le.mp hp) (Nat.size_le.mp hq)
  have hsizeN : (p * q).bits.length ≤ 2 * B := Nat.size_eq_bits_len _ ▸ Nat.size_le.mpr hmul
  have hsizeA : a.bits.length ≤ 2 * B :=
    Nat.size_eq_bits_len _ ▸ Nat.size_le.mpr (lt_of_lt_of_le ha hmul.le)
  enc_len [publicKey, encNat_apply]

/-- Intermediate single-identity public-key multi-bit `WordINDCPA` security step toward `#5293`
(after Clifford Cocks, *An Identity Based Encryption Scheme Based on Quadratic Residues*, IMA 2001;
single-identity public-key encryption via `Encryption.WordINDCPA`, not full multi-identity IBE
security under `Encryption.IBESemanticOn` / `Encryption.IBESelectiveOn`, which remains open in
`#5293`). Whenever `sizeBound` is polynomially bounded (`PolynomiallyBounded sizeBound`) and
`gen n` draws Blum moduli whose prime factors each have bit length between `n` and `sizeBound n`
(`n ≤ d.p.size ∧ n ≤ d.q.size` and `d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n`, so
`N = d.p * d.q` has at least `2 * n - 1` bits for `n ≥ 1`), `(keyGen gen, encryptWord)` satisfies
`Encryption.WordINDCPA` from `QuadraticResiduosityHard`. -/
theorem wordINDCPA_cocksPKE {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    Encryption.WordINDCPA (keyGen gen) encryptWord := by
  have hpkBound : PolynomiallyBounded (fun n => 6 * sizeBound n + 1) := by fun_prop
  refine (indcpa_cocksPKE hblum hsize hQR).wordINDCPA_bitwiseEncrypt_of_publicKey_length_le
    hpkBound (fun n keys hkeys => ?_) isPPTOn_encrypt
  obtain ⟨d, hd, _, _, aUnit, -, -, -, rfl⟩ := exists_keyGen_support hkeys
  exact length_publicKey_le (hupper n d hd).1 (hupper n d hd).2 aUnit.val.val_lt

/-! ### Inline positive and negative boundary witnesses (`N = 21 = 3 * 7`) -/

/-- Positive witness at `N = 21`: `extractKey` extracts canonical Blum secret keys for `a = 4`
(`QR_21`) and `a = 5` (`QNR_21^{+1}`), and `decrypt` / `decryptWord` recover `some true`,
`some false`, `some []`, and `some [true, false]` on valid dual-branch and empty ciphertexts. -/
private example :
    let msk := encProd encNat encNat (3, 7)
    let sk16 := secretKey 21 true 16
    let ctT := encProd encNat encNat (2, 18)
    let ctF := encProd encNat encNat (5, 18)
    extractKey msk 4 = some sk16 ∧
    extractKey msk 5 = some (secretKey 21 false 4) ∧
    decrypt sk16 ctT = some true ∧
    decrypt sk16 ctF = some false ∧
    decryptWord sk16 [] = some [] ∧
    decryptWord sk16 (encList encBits [ctT, ctF]) = some [true, false] := by
  decide +kernel

/-- Negative boundary witness at `N = 21`: `extractKey` rejects non-units (`0`, `3`, `21`),
`-1`-Jacobi residue `2`, non-Blum factors `(5, 13)`, and malformed `msk`, while `decrypt` and
`decryptWord` reject zero/prime-factor non-units, out-of-range active or unused branches, and
malformed or invalid secret keys (including on the empty ciphertext `[]`) or malformed ciphertext
framing with `none`. -/
private example :
    let msk := encProd encNat encNat (3, 7)
    let sk16 := secretKey 21 true 16
    let sk2 := secretKey 21 true 2
    extractKey msk 0 = none ∧
    extractKey msk 3 = none ∧
    extractKey msk 2 = none ∧
    extractKey msk 21 = none ∧
    extractKey (encProd encNat encNat (5, 13)) 4 = none ∧
    extractKey [] 4 = none ∧
    decrypt sk2 (encProd encNat encNat (17, 1)) = none ∧
    decrypt sk2 (encProd encNat encNat (20, 20)) = none ∧
    decrypt sk16 (encProd encNat encNat (2 + 21, 18)) = none ∧
    decrypt sk16 (encProd encNat encNat (2, 18 + 21)) = none ∧
    decrypt sk16 [true, false, true, true] = none ∧
    decrypt [] (encProd encNat encNat (2, 18)) = none ∧
    decrypt (secretKey 21 false 0) (encProd encNat encNat (2, 18)) = none ∧
    decryptWord sk16 [true] = none ∧
    decryptWord [] [] = none ∧
    decryptWord (secretKey 21 false 0) [] = none ∧
    decryptWord (secretKey 21 true 3) [] = none := by
  decide +kernel

end Cslib.Crypto.CocksIBE
