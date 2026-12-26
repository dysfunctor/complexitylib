/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Encryption.Bitwise
public import CslibFrontier.Crypto.Computational.Paillier
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.Paillier.Security
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paillier-Based Single-Server Computational Private Information Retrieval (cPIR)

Concrete one-round 2D block-matrix single-server computational Private Information Retrieval (cPIR)
instantiating the matrix paradigm of [KushilevitzOstrovsky1997] with the additively homomorphic
Paillier cryptosystem (`Cslib.Crypto.Paillier`, [KatzLindell2020], Construction 15.11;
[BonehShoup2023], Exercise 11.13, pp. 461–462). Replacing bit-level XOR homomorphism with additive
homomorphism modulo `N` so that each answer ciphertext carries a `B`-bit block (`2 ^ B ≤ N`) gives
a single-recursion-level (2D matrix) block cPIR protocol with full framed worst-case wire length
`(4 * K + 1) + (r + c) * (8 * K + 1)` when generated primes have at most `K` bits — strictly less
than `s * s * B` total database bits (and hence strictly below every single-server one-round or
interactive IT-PIR scheme) whenever `20 * K + 3 < s * B`.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.paillierEncryptBit`,
  `Cslib.Crypto.Protocols.PIR.Computational.paillierEncryptWord`: single-bit and bitwise multi-bit
  Paillier encryption wrappers.
* `Cslib.Crypto.Protocols.PIR.Computational.paillierInnerProdNat`,
  `Cslib.Crypto.Protocols.PIR.Computational.natDot`: homomorphic inner product modulo `N ^ 2` and
  natural-number dot product.
* `Cslib.Crypto.Protocols.PIR.Computational.validPaillierQuery`,
  `Cslib.Crypto.Protocols.PIR.Computational.validPaillierAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.paillierBlockReconstruct?`: canonical framing, modulus,
  dimension, and unit-ciphertext validation predicates and fallible `Option`-returning block
  reconstruction.
* `Cslib.Crypto.Protocols.PIR.Computational.paillierBlockMatrixCPIR`: 2D `r × c` matrix
  single-server cPIR over `B`-bit blocks `Fin (2 ^ B)`.
* `Cslib.Crypto.Protocols.PIR.Computational.paillierBitMatrixCPIR`: 2D `r × c` single-bit matrix
  cPIR obtained from `paillierBlockMatrixCPIR` (`B = 1`) via `SingleServerCPIR.comap`.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.isPPTOn_paillierEncryptBit`,
  `Cslib.Crypto.Protocols.PIR.Computational.indcpa_paillierBit`,
  `Cslib.Crypto.Protocols.PIR.Computational.wordINDCPA_paillierBit`: `DCR` implies single-bit
  `INDCPA` and bitwise multi-bit `WordINDCPA` for Paillier encryption.
* `Cslib.Crypto.Protocols.PIR.Computational.coprime_paillierInnerProdNat`,
  `Cslib.Crypto.Protocols.PIR.Computational.natCast_paillierInnerProdNat`,
  `Cslib.Crypto.Protocols.PIR.Computational.decryptNat_paillierInnerProdNat_oneHot`: homomorphic
  inner-product coprimality and invariant in `ZMod (N ^ 2)` and exact decryption on one-hot
  encrypted queries.
* `Cslib.Crypto.Protocols.PIR.Computational.answer_paillierBlockMatrixCPIR_eq_nil_iff`,
  `Cslib.Crypto.Protocols.PIR.Computational.paillierBlockReconstruct?_eq_none_iff`,
  `Cslib.Crypto.Protocols.PIR.Computational.paillierBlockReconstruct?_answer_eq_some`: exact
  fail-closed rejection and end-to-end fallible correctness characterizations.
* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_paillierBlockMatrixCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_paillierBitMatrixCPIR`: perfect correctness.
* `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_paillierBlockMatrixCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_paillierBitMatrixCPIR`: adaptive
  chosen-index computational privacy under `DCR` (implying `IsCompPrivate` via `.isCompPrivate`).
* `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_paillierBlockMatrixCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_paillierBitMatrixCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.paillierBlockComm_lt_dbBits`:
  explicit full framed wire-length bounds and strict sublinearity against `s * s * B`.

## Scope and modeling boundaries

* Fixed matrix dimensions `(r, c)` and block width `B` are treated here; growing families with
  uniform honest-party efficiency certificates (`IsEfficient`) live in
  `CslibFrontier.Crypto.Protocols.PIR.Computational.PaillierFamily`.
* `answer` validates `validPaillierQuery c q` and fails closed to `[]` (disjoint from every valid
  answer whenever `0 < r`). `paillierBlockReconstruct?` validates `validPaillierAnswer r sk ans`
  and `v < 2 ^ B`, returning `none` on malformed keys/answers or out-of-range plaintexts
  `2 ^ B ≤ v < N`. Because the shared `SingleServerCPIR` interface requires total
  `reconstruct : ... → β`, `paillierBlockMatrixCPIR.reconstruct` maps `none` to `⟨0, _⟩` (and
  `paillierBitMatrixCPIR.reconstruct` maps `none` to `false`); callers requiring explicit
  distinction between rejection and a genuine zero block should call `paillierBlockReconstruct?`.

## References

This module is an **original** Lean formalization of single-level Paillier block-matrix cPIR atop
`Cslib.Crypto.Paillier` and `PIR.Computational.Basic` (not a registered formalization of a cited
theorem from Chang 2004 or Lipmaa 2005).

* [J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Construction 15.11 (Paillier encryption, via `Cslib.Crypto.Paillier`).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Exercise 11.13 (pp. 461–462, additive homomorphism of Paillier encryption).
* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373.
* Historical context: P. Paillier (EUROCRYPT 1999, LNCS 1592, pp. 223–238); Y.-C. Chang (ACISP
  2004, LNCS 3108, pp. 50–61); H. Lipmaa (ISC 2005, LNCS 3650, pp. 314–328).
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Crypto.BalancedModulus Cslib.Probability Turing.MultiTapeTM
open scoped Cslib.Probability.PMF Encryption

/-! ### Part A: Bitwise Paillier `WordINDCPA` from `DCR` -/

/-- Single-bit Paillier encryption: encrypt `b : Bool` as `1` or `0` in `ℤ_N`. -/
@[expose] noncomputable def paillierEncryptBit (n : ℕ) (pk : List Bool) (b : Bool) :
    ProbComp (List Bool) :=
  Paillier.encrypt n pk (if b then 1 else 0)

/-- Bitwise multi-bit Paillier encryption obtained by applying `Encryption.bitwiseEncrypt` to
`paillierEncryptBit`. -/
@[expose] noncomputable def paillierEncryptWord (n : ℕ) (pk : List Bool) (bits : List Bool) :
    ProbComp (List Bool) :=
  Encryption.bitwiseEncrypt paillierEncryptBit n pk bits

/-- `paillierEncryptBit` is uniformly strict PPT. -/
theorem isPPTOn_paillierEncryptBit :
    IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => paillierEncryptBit n pk b) := by
  have h := Paillier.isPPTOn_encrypt
  unfold encKeyedInput at h ⊢
  realize_ppt [paillierEncryptBit]

/-- Sends a single-bit message selection to the natural-number selection `false ↦ 0`, `true ↦ 1`,
keeping the saved state. -/
@[expose] def bitToNatChoice (c : Encryption.ChoiceOut Bool) : Encryption.ChoiceOut ℕ :=
  { msg₀ := if c.msg₀ then 1 else 0, msg₁ := if c.msg₁ then 1 else 0, state := c.state }

/-- `bitToNatChoice` is computable in polynomial time. -/
theorem computableInPolyTime_bitToNatChoice :
    ComputableInPolyTime bitToNatChoice (Encryption.encChoiceOut encBool)
      (Encryption.encChoiceOut encNat) := by
  realize_ppt [bitToNatChoice]

/-- Adapts a single-bit IND-CPA adversary to a natural-number adversary sending `false ↦ 0` and
`true ↦ 1`. -/
@[expose] def bitToNatAdversary (A : Encryption.Adversary) : Encryption.AdversaryOf ℕ where
  choose n pk := bitToNatChoice <$> A.choose n pk
  guess n st ct := A.guess n st ct

private theorem isPPT_bitToNatAdversary {A : Encryption.Adversary} (hA : A.IsPPT) :
    (bitToNatAdversary A).IsPPT encNat where
  choose := by
    have hc := hA.choose
    have _ := computableInPolyTime_bitToNatChoice
    realize_ppt [bitToNatAdversary]
  guess := hA.guess

/-- Playing the single-bit IND-CPA game for `paillierEncryptBit` against `A` has the same output
distribution as playing `Encryption.gameOn valid` for `Paillier.encrypt` against
`bitToNatAdversary A` at the security parameter `n`, whenever `valid n` accepts the message pairs
in `{0, 1}` that `bitToNatAdversary` submits under a public key `pk` with `1 < ofBits pk`. -/
theorem eval_game_bitToNatAdversary (gen : ℕ → ProbComp BalancedModulus.Desc)
    (valid : ℕ → List Bool → ℕ → ℕ → Bool) (n : ℕ)
    (hvalid : ∀ (pk : List Bool) (m₀ m₁ : ℕ), 1 < ofBits pk → m₀ ≤ 1 → m₁ ≤ 1 →
      valid n pk m₀ m₁ = true)
    (A : Encryption.Adversary) (bit : Bool) :
    ProbComp.eval (Encryption.game (Paillier.keyGen gen) paillierEncryptBit A bit n) =
      ProbComp.eval
        (Encryption.gameOn valid (Paillier.keyGen gen) Paillier.encrypt
          (bitToNatAdversary A) bit n) := by
  rw [Encryption.eval_game, Encryption.eval_gameOn]
  refine PMF.bind_congr_on_support _ _ _ fun pk hpk => ?_
  rw [PMF.mem_support_map_iff] at hpk
  obtain ⟨keys, hkeys, rfl⟩ := hpk
  obtain ⟨d, rfl⟩ := Paillier.exists_of_mem_support_keyGen hkeys
  simp only [bitToNatAdversary, ProbComp.eval_map, PMF.monad_bind_eq_bind, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨b₀, b₁⟩, st⟩ _ => ?_
  have hv : valid n (encNat d.modulus)
      (if b₀ then 1 else 0) (if b₁ then 1 else 0) = true :=
    hvalid _ _ _ ((ofBits_encNat _).symm ▸ d.one_lt_modulus) (by split_ifs <;> omega)
      (by split_ifs <;> omega)
  simp only [Function.comp_apply, bitToNatChoice, hv, ↓reduceIte, paillierEncryptBit]
  cases bit <;> rfl

/-- Single-bit Paillier encryption (`Paillier.keyGen gen`, `paillierEncryptBit`) is `INDCPA`-secure
under `DCR` whenever generated primes have at least `n` bits. -/
theorem indcpa_paillierBit {gen : ℕ → ProbComp BalancedModulus.Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    Encryption.INDCPA (Paillier.keyGen gen) paillierEncryptBit := by
  have hind := Paillier.DCR.indcpaOn_paillier hsize hDCR
  intro A hA
  have hred := hind (bitToNatAdversary A) (isPPT_bitToNatAdversary hA)
  have hgame (n : ℕ) := eval_game_bitToNatAdversary gen Paillier.validMessages n
    fun _ _ _ hpk h₀ h₁ => by
      simp only [Paillier.validMessages, decide_eq_true_eq]
      omega
  simpa only [← hgame] using hred

private theorem modulus_lt_two_pow {d : BalancedModulus.Desc} {K : ℕ}
    (hp : d.p.size ≤ K) : d.modulus < 2 ^ (2 * K) := by
  have hp_lt : d.p < 2 ^ K := (Nat.lt_size_self d.p).trans_le (Nat.pow_le_pow_right (by omega) hp)
  have hq_lt : d.q < 2 ^ K :=
    (Nat.lt_size_self d.q).trans_le (Nat.pow_le_pow_right (by omega) (d.property.size_eq ▸ hp))
  calc d.modulus = d.p * d.q := rfl
    _ < 2 ^ K * 2 ^ K := Nat.mul_lt_mul'' hp_lt hq_lt
    _ = 2 ^ (2 * K) := by rw [← pow_add, two_mul]

/-- Public-key bit-length bound for `Paillier.keyGen`: when every prime drawn by `gen n` has
bit-length at most `K`, every public key in the support of `Paillier.keyGen gen n` has length at
most `2 * K`. -/
theorem length_paillierPublicKey_le {gen : ℕ → ProbComp BalancedModulus.Desc} {n K : ℕ}
    (hupper : ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ K)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (Paillier.keyGen gen n)).support) :
    keys.1.length ≤ 2 * K := by
  supp_cases hkeys [Paillier.keyGen] with ⟨d, hd, rfl⟩
  exact length_encNat_le_of_lt_two_pow (modulus_lt_two_pow (hupper d hd))

/-- Bitwise multi-bit Paillier encryption (`Paillier.keyGen gen`, `paillierEncryptWord`) is
`WordINDCPA`-secure under `DCR` whenever generated primes have bit-length between `n` and a
polynomially bounded function `sizeBound n`. -/
theorem wordINDCPA_paillierBit {gen : ℕ → ProbComp BalancedModulus.Desc}
    {sizeBound : ℕ → ℕ} (hbound : Cslib.PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ sizeBound n)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    Encryption.WordINDCPA (Paillier.keyGen gen) paillierEncryptWord :=
  Encryption.INDCPA.wordINDCPA_bitwiseEncrypt_of_publicKey_length_le
    ((Cslib.PolynomiallyBounded.const 2).mul hbound)
    (fun n _ hkeys => length_paillierPublicKey_le (hupper n) hkeys)
    isPPTOn_paillierEncryptBit (indcpa_paillierBit hsize hDCR)

/-! ### Part B: Homomorphic Inner Product over `ℤ_N` -/

/-- Natural-number inner product of two lists `vals` and `es`. -/
@[expose] def natDot : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | v :: vals, e :: es => v * e + natDot vals es

/-- Homomorphic inner product of plaintext coefficients `vals` against Paillier ciphertexts `cts`
modulo `N ^ 2`: computes `∏ j, cts[j] ^ vals[j] mod N ^ 2`. -/
@[expose] def paillierInnerProdNat (N : ℕ) : List ℕ → List ℕ → ℕ
  | [], _ => 1 % N ^ 2
  | _, [] => 1 % N ^ 2
  | v :: vals, c :: cts => powMod (N ^ 2) c v * paillierInnerProdNat N vals cts % N ^ 2

/-- Every `paillierInnerProdNat N vals cts` lies strictly below `N ^ 2` when `N ≠ 0`. -/
theorem paillierInnerProdNat_lt {N : ℕ} (hN : N ≠ 0) (vals cts : List ℕ) :
    paillierInnerProdNat N vals cts < N ^ 2 := by
  have hpos : 0 < N ^ 2 := Nat.pow_pos (Nat.pos_of_ne_zero hN)
  cases vals with
  | nil => exact Nat.mod_lt _ hpos
  | cons _ _ => cases cts <;> exact Nat.mod_lt _ hpos

/-- Every `paillierInnerProdNat N vals cts` is coprime to `N` whenever every input ciphertext in
`cts` is coprime to `N`. -/
theorem coprime_paillierInnerProdNat {N : ℕ} (vals cts : List ℕ)
    (hcts : ∀ c ∈ cts, c.Coprime N) :
    (paillierInnerProdNat N vals cts).Coprime N := by
  rcases eq_or_ne N 0 with rfl | hN
  · clear hcts
    rw [Nat.coprime_zero_right]
    induction vals generalizing cts with
    | nil => rfl
    | cons v vs ih => cases cts <;> simp [paillierInnerProdNat, powMod, ih]
  have hmod : ∀ a : ℕ, a.Coprime N → (a % N ^ 2).Coprime N := fun a ha => by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec,
      Nat.mod_mod_of_dvd a (dvd_pow_self N two_ne_zero), ← Nat.gcd_rec, Nat.gcd_comm]
    exact ha
  induction vals generalizing cts with
  | nil => exact hmod 1 (Nat.coprime_one_left N)
  | cons v vs ih =>
    cases cts with
    | nil => exact hmod 1 (Nat.coprime_one_left N)
    | cons c cs =>
      have hc : c.Coprime N := hcts c (List.mem_cons_self ..)
      have hrest : (paillierInnerProdNat N vs cs).Coprime N :=
        ih cs fun x hx => hcts x (List.mem_cons_of_mem c hx)
      have hpow : (powMod (N ^ 2) c v).Coprime N := by
        rw [powMod_of_ne_zero (pow_ne_zero 2 hN)]
        exact hmod (c ^ v) (hc.pow_left v)
      exact hmod _ (hpow.mul_left hrest)

/-- Algebraic homomorphic inner-product invariant: if each ciphertext `cts[j]` satisfies
`cts[j] ≡ (1 + N) ^ es[j] * r_j ^ N (mod N ^ 2)` for some unit `r_j` coprime to `N`, then
`paillierInnerProdNat N vals cts` encrypts `natDot vals es` with combined randomness coprime to `N`.
-/
theorem natCast_paillierInnerProdNat {N : ℕ} (hN : N ≠ 0)
    (vals cts es : List ℕ) (hvc : vals.length = cts.length) (hce : cts.length = es.length)
    (hcts : ∀ (j : ℕ) (hj : j < cts.length),
      ∃ r : ℕ, r.Coprime N ∧
        (cts[j] : ZMod (N ^ 2)) =
          (1 + (N : ZMod (N ^ 2))) ^ (es[j]'(hce ▸ hj)) * (r : ZMod (N ^ 2)) ^ N) :
    ∃ rF : ℕ, rF.Coprime N ∧
      (paillierInnerProdNat N vals cts : ZMod (N ^ 2)) =
        (1 + (N : ZMod (N ^ 2))) ^ natDot vals es * (rF : ZMod (N ^ 2)) ^ N := by
  induction vals generalizing cts es with
  | nil =>
    cases cts with
    | nil =>
      cases es with
      | nil =>
        refine ⟨1, Nat.coprime_one_left N, ?_⟩
        simp [paillierInnerProdNat, natDot, ZMod.natCast_mod]
      | cons _ _ => simp at hce
    | cons _ _ => simp at hvc
  | cons v vs ih =>
    cases cts with
    | nil => simp at hvc
    | cons c cs =>
      cases es with
      | nil => simp at hce
      | cons e es' =>
        simp only [List.length_cons, Nat.succ.injEq] at hvc hce
        obtain ⟨r₀, hr₀, hc₀⟩ := hcts 0 (by simp)
        simp only [List.getElem_cons_zero] at hc₀
        obtain ⟨rT, hrT, hcT⟩ := ih cs es' hvc hce fun j hj => by
          obtain ⟨r, hr, h⟩ := hcts (j + 1) (by simpa using hj)
          exact ⟨r, hr, h⟩
        refine ⟨r₀ ^ v * rT, (hr₀.pow_left v).mul_left hrT, ?_⟩
        simp only [paillierInnerProdNat, natDot, powMod_of_ne_zero (pow_ne_zero 2 hN),
          ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]
        rw [hc₀, hcT]
        rw [pow_add, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
          mul_comm e v, mul_comm N v]
        ring

private theorem natDot_eq_zero_of_all_zero (vals es : List ℕ) (hlen : vals.length = es.length)
    (hzero : ∀ (j : ℕ) (hj : j < es.length), es[j] = 0) :
    natDot vals es = 0 := by
  induction vals generalizing es with
  | nil => rfl
  | cons v vs ih =>
    cases es with
    | nil => simp at hlen
    | cons e es' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have he : e = 0 := hzero 0 (by simp)
      have hrest := ih es' hlen fun j hj => hzero (j + 1) (by simpa using hj)
      simp [natDot, he, hrest]

private theorem natDot_indicator (vals es : List ℕ) (hlen : vals.length = es.length)
    (idx : ℕ) (hidx : idx < vals.length) (hself : es[idx]'(hlen ▸ hidx) = 1)
    (hne : ∀ (j : ℕ) (hj : j < es.length), j ≠ idx → es[j] = 0) :
    natDot vals es = vals[idx] := by
  induction vals generalizing es idx with
  | nil => simp at hidx
  | cons v vs ih =>
    cases es with
    | nil => simp at hlen
    | cons e es' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero] at hself ⊢
        have hzero := natDot_eq_zero_of_all_zero vs es' hlen fun j hj =>
          hne (j + 1) (by simpa using hj) (by omega)
        simp [natDot, hself, hzero]
      | succ k =>
        have he0 : e = 0 := hne 0 (by simp) (by omega)
        have htail := ih es' hlen k (Nat.lt_of_succ_lt_succ hidx) hself
          fun j hj hjk => hne (j + 1) (by simpa using hj) (by omega)
        simp [natDot, he0, htail]

/-- Exact one-hot inner-product decryption: for a balanced modulus `d`, if `cts` encrypts the
one-hot indicator vector of column `jStar : Fin c` and `vals[jStar] < d.modulus`, then Paillier
decryption of `paillierInnerProdNat d.modulus vals cts` recovers `vals[jStar]` exactly. -/
theorem decryptNat_paillierInnerProdNat_oneHot (d : BalancedModulus.Desc) {c : ℕ} (jStar : Fin c)
    (vals cts : List ℕ) (hvals : vals.length = c) (hcts : cts.length = c)
    (hv : vals[jStar.val]'(hvals.symm ▸ jStar.isLt) < d.modulus)
    (henc : ∀ (j : ℕ) (hj : j < c),
      ∃ r : ℕ, r.Coprime d.modulus ∧
        (cts[j]'(hcts.symm ▸ hj) : ZMod (d.modulus ^ 2)) =
          (1 + (d.modulus : ZMod (d.modulus ^ 2))) ^ (if j = jStar.val then 1 else 0) *
            (r : ZMod (d.modulus ^ 2)) ^ d.modulus) :
    Paillier.decryptNat d.modulus d.modulus.totient (paillierInnerProdNat d.modulus vals cts) =
      some (vals[jStar.val]'(hvals.symm ▸ jStar.isLt)) := by
  let es : List ℕ := (oneHotBits c jStar).map fun b => if b then 1 else 0
  have hes_len : es.length = c := by simp [es]
  have hN : d.modulus ≠ 0 := by have := d.one_lt_modulus; omega
  obtain ⟨rF, hrF, hcast⟩ :=
    natCast_paillierInnerProdNat hN vals cts es (hvals.trans hcts.symm) (hcts.trans hes_len.symm)
      fun j hj => by
        obtain ⟨r, hr, hcr⟩ := henc j (hcts ▸ hj)
        refine ⟨r, hr, ?_⟩
        have hesj : es[j]'(by simp [es, hcts ▸ hj]) = if j = jStar.val then 1 else 0 := by
          simp [es, getElem_oneHotBits]
        simpa [hesj] using hcr
  have hdec := Paillier.decryptNat_eq d.one_lt_modulus d.coprime_totient
    (paillierInnerProdNat_lt hN vals cts) hrF hcast
  have hdot : natDot vals es = vals[jStar.val]'(hvals.symm ▸ jStar.isLt) :=
    natDot_indicator vals es (hvals.trans hes_len.symm) jStar.val (hvals.symm ▸ jStar.isLt)
      (by simp [es, getElem_oneHotBits])
      fun j _ hne => by simp [es, getElem_oneHotBits, hne]
  rw [hdec, hdot, Nat.mod_eq_of_lt hv]

/-! ### Part C: Block-Entry and Bit-Entry Paillier 2D Matrix Single-Server cPIR -/

private theorem map_encBits (xs : List (List Bool)) : xs.map encBits = xs := by
  induction xs <;> simp [*]

/-- Canonical query validation for `paillierBlockMatrixCPIR` with `c` columns: checks canonical
`encProd encBits encBits` framing of `(pk, ctList)`, canonical public key `pk = encNat N` with
`1 < N`, canonical `encList encBits` framing of `c` column ciphertexts, and
`Paillier.validCiphertext N` on every column ciphertext. -/
@[expose] def validPaillierQuery (c : ℕ) (q : List Bool) : Bool :=
  let pk := undelimit q
  let ctList := dropDelimited q
  let N := ofBits pk
  let ctWords := frames ctList
  (encProd encBits encBits (pk, ctList) == q) &&
    (encNat N == pk) &&
    decide (1 < N) &&
    (encList encBits ctWords == ctList) &&
    (ctWords.length == c) &&
    ctWords.all (Paillier.validCiphertext N)

/-- Exact characterization of `validPaillierQuery`. -/
theorem validPaillierQuery_eq_true_iff {c : ℕ} {q : List Bool} :
    validPaillierQuery c q = true ↔
      let pk := undelimit q
      let ctList := dropDelimited q
      let N := ofBits pk
      let ctWords := frames ctList
      encProd encBits encBits (pk, ctList) = q ∧
        encNat N = pk ∧
        1 < N ∧
        encList encBits ctWords = ctList ∧
        ctWords.length = c ∧
        ∀ w ∈ ctWords, Paillier.validCiphertext N w = true := by
  simp only [validPaillierQuery, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, and_assoc]

/-- Evaluation of `validPaillierQuery` on a canonically framed `(encNat N, encList encBits ctWords)`
query with `1 < N`, length `c`, and valid unit ciphertexts. -/
theorem validPaillierQuery_encProd {c N : ℕ} {ctWords : List (List Bool)}
    (hN : 1 < N) (hlen : ctWords.length = c)
    (hcts : ∀ w ∈ ctWords, Paillier.validCiphertext N w = true) :
    validPaillierQuery c (encProd encBits encBits (encNat N, encList encBits ctWords)) = true := by
  rw [validPaillierQuery_eq_true_iff]
  simp only [undelimit_encProd_encBits, dropDelimited_encProd_encBits, ofBits_encNat,
    frames_encList, map_encBits, hN, hlen, true_and]
  exact hcts

/-- Canonical secret-key and answer validation for `paillierBlockMatrixCPIR` with `r` rows: checks
canonical `encProd encNat encNat` secret-key framing with `1 < N` and `N.Coprime t`, canonical
`encList encBits` framing of `ans` into exactly `r` rows, and `Paillier.validCiphertext N` on every
row ciphertext. -/
@[expose] def validPaillierAnswer (r : ℕ) (sk ans : List Bool) : Bool :=
  let N := ofBits (undelimit sk)
  let t := ofBits (dropDelimited sk)
  let rows := frames ans
  (encProd encNat encNat (N, t) == sk) &&
    decide (1 < N ∧ N.Coprime t) &&
    (encList encBits rows == ans) &&
    (rows.length == r) &&
    rows.all (Paillier.validCiphertext N)

/-- Exact characterization of `validPaillierAnswer`. -/
theorem validPaillierAnswer_eq_true_iff {r : ℕ} {sk ans : List Bool} :
    validPaillierAnswer r sk ans = true ↔
      let N := ofBits (undelimit sk)
      let t := ofBits (dropDelimited sk)
      let rows := frames ans
      encProd encNat encNat (N, t) = sk ∧
        1 < N ∧
        N.Coprime t ∧
        encList encBits rows = ans ∧
        rows.length = r ∧
        ∀ w ∈ rows, Paillier.validCiphertext N w = true := by
  simp only [validPaillierAnswer, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, and_assoc]

/-- Evaluation of `validPaillierAnswer` on a canonical secret key `(N, t)` and canonically framed
`r`-row answer of valid unit ciphertexts. -/
theorem validPaillierAnswer_encProd {r N t : ℕ} {rows : List (List Bool)}
    (hN : 1 < N) (hcop : N.Coprime t) (hlen : rows.length = r)
    (hrows : ∀ w ∈ rows, Paillier.validCiphertext N w = true) :
    validPaillierAnswer r (encProd encNat encNat (N, t)) (encList encBits rows) = true := by
  rw [validPaillierAnswer_eq_true_iff]
  simp only [undelimit_encProd, dropDelimited_encProd, ofBits_encNat, frames_encList,
    map_encBits, hN, hlen, true_and]
  exact ⟨hcop, hrows⟩

/-- Validated fallible client reconstruction for `paillierBlockMatrixCPIR`: checks
`validPaillierAnswer r sk ans`, decrypts row `row` under `sk`, and returns `some ⟨v, hv⟩` iff the
decrypted plaintext satisfies `v < 2 ^ B` (returning `none` on malformed keys/answers or
out-of-range plaintexts `2 ^ B ≤ v < N`). -/
@[expose] def paillierBlockReconstruct? (r B : ℕ) (row : Fin r) (sk ans : List Bool) :
    Option (Fin (2 ^ B)) :=
  if validPaillierAnswer r sk ans then
    match Paillier.decrypt sk ((frames ans).getD row.val []) with
    | none => none
    | some pt =>
      let v := ofBits pt
      if hv : v < 2 ^ B then some ⟨v, hv⟩ else none
  else
    none

/-- Exact rejection characterization for `paillierBlockReconstruct?`: returns `none` iff either
`validPaillierAnswer r sk ans = false` or the decrypted row plaintext lies outside `[0, 2 ^ B)`. -/
theorem paillierBlockReconstruct?_eq_none_iff {r B : ℕ} (row : Fin r) (sk ans : List Bool) :
    paillierBlockReconstruct? r B row sk ans = none ↔
      validPaillierAnswer r sk ans = false ∨
        ∃ pt, Paillier.decrypt sk ((frames ans).getD row.val []) = some pt ∧ 2 ^ B ≤ ofBits pt := by
  dsimp only [paillierBlockReconstruct?]
  cases hv : validPaillierAnswer r sk ans with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_eq_false, false_or]
    obtain ⟨hsk, hN, hcop, -, hlen, hrows⟩ := validPaillierAnswer_eq_true_iff.mp hv
    have hlt : row.val < (frames ans).length := hlen.symm ▸ row.isLt
    have hget : (frames ans).getD row.val [] = (frames ans)[row.val]'hlt := by
      simp [List.getD, hlt]
    have hct := Paillier.validCiphertext_eq_true_iff.mp
      (hrows _ (hget ▸ List.getElem_mem hlt))
    have hne : Paillier.decrypt sk ((frames ans).getD row.val []) ≠ none := by
      rw [ne_eq, Paillier.decrypt_eq_none_iff, not_not]
      exact ⟨hsk, hct.1, hN, hcop, hct.2.2.1, hct.2.2.2⟩
    cases hdec : Paillier.decrypt sk ((frames ans).getD row.val []) with
    | none => exact absurd hdec hne
    | some pt =>
      simp only [Option.some.injEq, exists_eq_left']
      split_ifs with hltB
      · simp only [false_iff, not_le]
        exact hltB
      · simp only [true_iff]
        omega

/-- Paillier 2D block-matrix single-server cPIR: retrieves a `B`-bit block `x (i*, j*)` from an
`r × c` database of `B`-bit values (`Fin (2 ^ B)`). The client encrypts the `c`-bit column
selector `oneHotBits c j*` bit-by-bit under Paillier; the server validates `validPaillierQuery c q`
(failing closed to `[]`) and evaluates the `r` homomorphic row inner products modulo `N ^ 2`; the
client reconstructs row `i*` via `paillierBlockReconstruct?` (mapping `none` to `⟨0, _⟩` for the
total `SingleServerCPIR` interface). -/
@[expose] noncomputable def paillierBlockMatrixCPIR
    (gen : ℕ → ProbComp BalancedModulus.Desc) (r c B : ℕ) :
    SingleServerCPIR (Fin r × Fin c) (Fin (2 ^ B)) where
  query n idx := do
    let (pk, sk) ← Paillier.keyGen gen n
    let ct ← paillierEncryptWord n pk (oneHotBits c idx.2)
    return (sk, encProd encBits encBits (pk, ct))
  answer _ x q :=
    if validPaillierQuery c q then
      let N := ofBits (undelimit q)
      let cts := (frames (dropDelimited q)).map ofBits
      encList encBits (List.ofFn fun a : Fin r =>
        encNat (paillierInnerProdNat N (List.ofFn fun j : Fin c => (x (a, j)).val) cts))
    else
      []
  reconstruct _ idx sk ans :=
    (paillierBlockReconstruct? r B idx.1 sk ans).getD ⟨0, Nat.two_pow_pos B⟩

/-- Exact rejection characterization for `(paillierBlockMatrixCPIR gen r c B).answer` when
`0 < r`: returns `[]` iff `validPaillierQuery c q = false`. -/
theorem answer_paillierBlockMatrixCPIR_eq_nil_iff
    (gen : ℕ → ProbComp BalancedModulus.Desc) {r c B : ℕ} (hr : 0 < r)
    (n : ℕ) (x : Fin r × Fin c → Fin (2 ^ B)) (q : List Bool) :
    (paillierBlockMatrixCPIR gen r c B).answer n x q = [] ↔ validPaillierQuery c q = false := by
  dsimp only [paillierBlockMatrixCPIR]
  cases hq : validPaillierQuery c q with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_eq_false, iff_false]
    intro hnil
    have hlen := congrArg List.length hnil
    cases r with
    | zero => omega
    | succ r' =>
      simp only [List.ofFn_succ, encList_cons, List.length_append, Encoding.length_delimit,
        List.length_nil] at hlen
      omega

/-- Paillier 2D bit-matrix single-server cPIR: specialization of `paillierBlockMatrixCPIR` to
single-bit database entries `Bool` on an `r × c` matrix via `SingleServerCPIR.comap`. -/
@[expose] noncomputable def paillierBitMatrixCPIR
    (gen : ℕ → ProbComp BalancedModulus.Desc) (r c : ℕ) :
    SingleServerCPIR (Fin r × Fin c) Bool :=
  (paillierBlockMatrixCPIR gen r c 1).comap id
    (fun x a => if x a then (1 : Fin (2 ^ 1)) else 0) (fun v => decide (v.val = 1))

private theorem exists_of_mem_support_paillierEncryptWord {n : ℕ} {d : BalancedModulus.Desc}
    {bits ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (paillierEncryptWord n (encNat d.modulus) bits)).support) :
    ∃ (ctWords : List (List Bool)) (hlen : ctWords.length = bits.length),
      ct = encList encBits ctWords ∧
      ∀ (j : ℕ) (hj : j < bits.length),
        ∃ r : ℕ, r.Coprime d.modulus ∧
          ctWords[j]'(hlen.symm ▸ hj) =
            encNat (Paillier.ciphertext d.modulus (if bits[j] then 1 else 0) r) := by
  supp_cases hct [paillierEncryptWord, Encryption.bitwiseEncrypt] with ⟨ctWords, hmap, rfl⟩
  rw [ProbComp.mem_support_mapM_iff] at hmap
  have hlen : ctWords.length = bits.length := hmap.length_eq.symm
  refine ⟨ctWords, hlen, rfl, fun j hj => ?_⟩
  exact Paillier.exists_of_mem_support_encrypt ((List.forall₂_iff_get.mp hmap).2 j hj
    (hlen.symm ▸ hj))

/-- Validated end-to-end correctness of `paillierBlockReconstruct?` on every honest execution of
`paillierBlockMatrixCPIR` at security parameter `n` whenever `2 ^ B ≤ d.modulus` for every modulus
`d` generated at `n`. -/
theorem paillierBlockReconstruct?_answer_eq_some {gen : ℕ → ProbComp BalancedModulus.Desc}
    {r c B n : ℕ} (hB : ∀ d ∈ (ProbComp.eval (gen n)).support, 2 ^ B ≤ d.modulus)
    {x : Fin r × Fin c → Fin (2 ^ B)} {idx : Fin r × Fin c} {sk q : List Bool}
    (hsupp : (sk, q) ∈ (ProbComp.eval ((paillierBlockMatrixCPIR gen r c B).query n idx)).support) :
    paillierBlockReconstruct? r B idx.1 sk
      ((paillierBlockMatrixCPIR gen r c B).answer n x q) = some (x idx) := by
  rcases idx with ⟨i, jStar⟩
  supp_cases hsupp [paillierBlockMatrixCPIR] with ⟨keys, hkeys, ct, hct, hpair⟩
  supp_cases hkeys [Paillier.keyGen] with ⟨d, hd, rfl⟩
  rcases hpair with ⟨rfl, rfl⟩
  dsimp only at hct ⊢
  obtain ⟨ctWords, hlen, rfl, hword⟩ := exists_of_mem_support_paillierEncryptWord hct
  have hlen_c : ctWords.length = c := by simpa using hlen
  have hN : d.modulus ≠ 0 := by have := d.one_lt_modulus; omega
  have hvalidCt : ∀ w ∈ ctWords, Paillier.validCiphertext d.modulus w = true := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    obtain ⟨rho, hrho, hctj⟩ := hword j (by simp [hlen_c ▸ hj])
    rw [hctj]
    exact Paillier.validCiphertext_encNat d.one_lt_modulus (Paillier.ciphertext_lt hN _ _)
      (Paillier.coprime_ciphertext hrho)
  have hvalidQ : validPaillierQuery c
      (encProd encBits encBits (encNat d.modulus, encList encBits ctWords)) = true :=
    validPaillierQuery_encProd d.one_lt_modulus hlen_c hvalidCt
  have hcts_cop : ∀ u ∈ ctWords.map ofBits, u.Coprime d.modulus := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    exact (Paillier.validCiphertext_eq_true_iff.mp (hvalidCt w hw)).2.2.2
  let rows := List.ofFn fun a : Fin r =>
    encNat (paillierInnerProdNat d.modulus (List.ofFn fun j : Fin c => (x (a, j)).val)
      (ctWords.map ofBits))
  have hvalidA : validPaillierAnswer r
      (encProd encNat encNat (d.modulus, d.modulus.totient)) (encList encBits rows) = true :=
    validPaillierAnswer_encProd d.one_lt_modulus d.coprime_totient
      (by simp [rows]) fun w hw => by
        obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hw
        exact Paillier.validCiphertext_encNat d.one_lt_modulus (paillierInnerProdNat_lt hN _ _)
          (coprime_paillierInnerProdNat _ _ hcts_cop)
  have hcts_len : (ctWords.map ofBits).length = c := by simp [hlen_c]
  let rowVals : List ℕ := List.ofFn fun j : Fin c => (x (i, j)).val
  have hrow_len : rowVals.length = c := by simp [rowVals]
  have hgetRow : rowVals[jStar.val]'(hrow_len.symm ▸ jStar.isLt) = (x (i, jStar)).val := by
    simp [rowVals]
  have hdec := decryptNat_paillierInnerProdNat_oneHot d jStar rowVals (ctWords.map ofBits)
    hrow_len hcts_len (hgetRow ▸ lt_of_lt_of_le (x (i, jStar)).isLt (hB d hd)) fun j hj => by
      obtain ⟨rho, hrho, hctj⟩ := hword j (by simp [hj])
      refine ⟨rho, hrho, ?_⟩
      have hcast_ct : (ctWords.map ofBits)[j]'(hcts_len.symm ▸ hj) =
          Paillier.ciphertext d.modulus (if j = jStar.val then 1 else 0) rho := by
        simp only [List.getElem_map, hctj, getElem_oneHotBits, ofBits_encNat, decide_eq_true_eq]
      exact hcast_ct ▸ Paillier.natCast_ciphertext hN _ rho
  rw [hgetRow] at hdec
  have hgetD : rows.getD i.val [] =
      encNat (paillierInnerProdNat d.modulus rowVals (ctWords.map ofBits)) := by
    simp [rows, List.getD, i.isLt, rowVals]
  dsimp only [rows] at hvalidA hgetD
  simp only [paillierBlockMatrixCPIR, hvalidQ, ↓reduceIte, undelimit_encProd_encBits,
    dropDelimited_encProd_encBits, ofBits_encNat, frames_encList, map_encBits,
    paillierBlockReconstruct?, d.totient_eq, hvalidA, hgetD, Paillier.decrypt_encNat, hdec,
    Option.map_some, (x (i, jStar)).isLt, ↓reduceDIte, Fin.eta]

/-- Perfect correctness of `paillierBlockMatrixCPIR`: whenever every modulus generated by `gen`
satisfies `2 ^ B ≤ d.modulus`, every `B`-bit block query is recovered with probability `1`. -/
theorem isCorrect_paillierBlockMatrixCPIR {gen : ℕ → ProbComp BalancedModulus.Desc}
    {r c B : ℕ} (hB : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, 2 ^ B ≤ d.modulus) :
    (paillierBlockMatrixCPIR gen r c B).IsCorrect := by
  refine SingleServerCPIR.isCorrect_iff_forall_mem_support.mpr fun n x idx out hout => ?_
  rw [SingleServerCPIR.run_eq] at hout
  supp_cases hout with ⟨⟨sk, q⟩, hsupp, rfl⟩
  change (paillierBlockReconstruct? r B idx.1 sk
      ((paillierBlockMatrixCPIR gen r c B).answer n x q)).getD ⟨0, Nat.two_pow_pos B⟩ = x idx
  rw [paillierBlockReconstruct?_answer_eq_some (hB n) hsupp, Option.getD_some]

/-- Perfect correctness of `paillierBitMatrixCPIR`: unconditional for every balanced-modulus
generator `gen`, because `2 ^ 1 ≤ d.modulus` holds automatically from `1 < d.modulus`. -/
theorem isCorrect_paillierBitMatrixCPIR (gen : ℕ → ProbComp BalancedModulus.Desc) (r c : ℕ) :
    (paillierBitMatrixCPIR gen r c).IsCorrect :=
  (isCorrect_paillierBlockMatrixCPIR fun _ d _ => d.one_lt_modulus).comap fun x a => by
    cases h : x a <;> simp [h]

/-- The server query of `paillierBlockMatrixCPIR` is `pkCiphertextQuery` on `oneHotBits c idx.2`. -/
theorem eval_serverQuery_paillierBlockMatrixCPIR
    (gen : ℕ → ProbComp BalancedModulus.Desc) (r c B n : ℕ) (idx : Fin r × Fin c) :
    ProbComp.eval ((paillierBlockMatrixCPIR gen r c B).serverQuery n idx) =
      ProbComp.eval (pkCiphertextQuery (Paillier.keyGen gen) paillierEncryptWord n
        (oneHotBits c idx.2)) := by
  rw [SingleServerCPIR.serverQuery_eq, pkCiphertextQuery_eq]
  simp [paillierBlockMatrixCPIR, ProbComp.eval_map, ProbComp.eval_bind]

/-- Adaptive chosen-index computational privacy of `paillierBlockMatrixCPIR` under `DCR` (implying
`IsCompPrivate` via `.isCompPrivate`). -/
theorem isChosenIndexPrivate_paillierBlockMatrixCPIR {gen : ℕ → ProbComp BalancedModulus.Desc}
    {sizeBound : ℕ → ℕ} (r c B : ℕ) (hbound : Cslib.PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ sizeBound n)
    (hDCR : DCR fun n => ProbComp.eval (gen n))
    (encIdx : (Fin r × Fin c) ↪ List Bool) :
    (paillierBlockMatrixCPIR gen r c B).IsChosenIndexPrivate encIdx :=
  wordINDCPA_chosenIndexPrivate_of_finite encIdx
    (wordINDCPA_paillierBit hbound hsize hupper hDCR)
    (fun _ _ => by simp)
    (eval_serverQuery_paillierBlockMatrixCPIR gen r c B)

/-- Adaptive chosen-index computational privacy of `paillierBitMatrixCPIR` under `DCR`. -/
theorem isChosenIndexPrivate_paillierBitMatrixCPIR {gen : ℕ → ProbComp BalancedModulus.Desc}
    {sizeBound : ℕ → ℕ} (r c : ℕ) (hbound : Cslib.PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ sizeBound n)
    (hDCR : DCR fun n => ProbComp.eval (gen n))
    (encIdx : (Fin r × Fin c) ↪ List Bool) :
    (paillierBitMatrixCPIR gen r c).IsChosenIndexPrivate encIdx :=
  (isChosenIndexPrivate_paillierBlockMatrixCPIR r c 1 hbound hsize hupper hDCR encIdx).comap
    (ComputableInPolyTime.id' (encIn := encIdx)) _ _

/-! #### Explicit Wire-Length Communication Bounds and Block-cPIR Sublinearity -/

private theorem length_encNat_lt_sq_le {d : BalancedModulus.Desc} {K y : ℕ}
    (hp : d.p.size ≤ K) (hy : y < d.modulus ^ 2) :
    (encNat y).length ≤ 4 * K := by
  have hN := modulus_lt_two_pow hp
  have hsq : d.modulus ^ 2 < 2 ^ (4 * K) := by
    calc d.modulus ^ 2 = d.modulus * d.modulus := sq d.modulus
      _ < 2 ^ (2 * K) * 2 ^ (2 * K) := Nat.mul_lt_mul'' hN hN
      _ = 2 ^ (4 * K) := by rw [← pow_add]; congr 1; omega
  exact length_encNat_le_of_lt_two_pow (hy.trans hsq)

private theorem length_paillierCiphertext_query_le {n c K : ℕ} {d : BalancedModulus.Desc}
    {jStar : Fin c} {ct : List Bool} (hp : d.p.size ≤ K)
    (hct : ct ∈ (ProbComp.eval (paillierEncryptWord n (encNat d.modulus)
      (oneHotBits c jStar))).support) :
    (encProd encBits encBits (encNat d.modulus, ct)).length ≤
      (4 * K + 1) + c * (8 * K + 1) := by
  obtain ⟨ctWords, hlen, rfl, hword⟩ := exists_of_mem_support_paillierEncryptWord hct
  have hlen_c : ctWords.length = c := by simpa using hlen
  have hpos : 0 < d.modulus ^ 2 := Nat.pow_pos (by have := d.one_lt_modulus; omega)
  have hpk : (encNat d.modulus).length ≤ 2 * K :=
    length_encNat_le_of_lt_two_pow (modulus_lt_two_pow hp)
  have hws : ∀ w ∈ ctWords, (encBits w).length ≤ 4 * K := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    obtain ⟨_, _, hctj⟩ := hword j (by simp [hlen_c ▸ hj])
    rw [hctj, encBits_apply]
    exact length_encNat_lt_sq_le hp (Nat.mod_lt _ hpos)
  have hct_len : (encList encBits ctWords).length ≤ c * (8 * K + 1) := by
    have h1 := length_encList_le_mul encBits hlen_c.le hws
    rwa [show 2 * (4 * K) + 1 = 8 * K + 1 by ring] at h1
  enc_len

/-- Worst-case wire-length communication bound for `paillierBlockMatrixCPIR`: when every generated
prime has bit-length at most `K n`, total query-plus-answer wire length is at most
`(4 * K n + 1) + (r + c) * (8 * K n + 1)`. -/
theorem hasCommBound_paillierBlockMatrixCPIR {gen : ℕ → ProbComp BalancedModulus.Desc}
    {K : ℕ → ℕ} (r c B : ℕ)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ K n) :
    (paillierBlockMatrixCPIR gen r c B).HasCommBound
      (fun n => (4 * K n + 1) + (r + c) * (8 * K n + 1)) := by
  intro n x idx sk q hsupp
  supp_cases hsupp [paillierBlockMatrixCPIR] with ⟨keys, hkeys, ct, hct, hpair⟩
  supp_cases hkeys [Paillier.keyGen] with ⟨d, hd, rfl⟩
  rcases hpair with ⟨rfl, rfl⟩
  dsimp only
  have hp := hupper n d hd
  have hN : d.modulus ≠ 0 := by have := d.one_lt_modulus; omega
  have hq_len := length_paillierCiphertext_query_le hp hct
  have hans_ws :
      ∀ w ∈ (List.ofFn fun a : Fin r =>
          encNat (paillierInnerProdNat d.modulus
            (List.ofFn fun j : Fin c => (x (a, j)).val)
            ((frames ct).map ofBits))),
        (encBits w).length ≤ 4 * K n := by
    intro w hw
    rw [List.mem_ofFn] at hw
    obtain ⟨a, rfl⟩ := hw
    exact length_encNat_lt_sq_le hp (paillierInnerProdNat_lt hN _ _)
  have hans_len :
      ((paillierBlockMatrixCPIR gen r c B).answer n x
        (encProd encBits encBits (encNat d.modulus, ct))).length ≤ r * (8 * K n + 1) := by
    dsimp only [paillierBlockMatrixCPIR]
    split_ifs
    · simp only [undelimit_encProd_encBits, dropDelimited_encProd_encBits, ofBits_encNat]
      have h1 := length_encList_le_mul encBits (by simp : (List.ofFn _).length ≤ r) hans_ws
      rwa [show 2 * (4 * K n) + 1 = 8 * K n + 1 by ring] at h1
    · simp
  have hcomb : (r + c) * (8 * K n + 1) = r * (8 * K n + 1) + c * (8 * K n + 1) := by ring
  omega

/-- Worst-case wire-length communication bound for `paillierBitMatrixCPIR`. -/
theorem hasCommBound_paillierBitMatrixCPIR {gen : ℕ → ProbComp BalancedModulus.Desc}
    {K : ℕ → ℕ} (r c : ℕ)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ K n) :
    (paillierBitMatrixCPIR gen r c).HasCommBound
      (fun n => (4 * K n + 1) + (r + c) * (8 * K n + 1)) :=
  (hasCommBound_paillierBlockMatrixCPIR r c 1 hupper).comap

/-- Strict sublinearity of Paillier block-cPIR communication against total database bit size:
on a square `s × s` matrix of `B`-bit blocks, the worst-case wire bound
`(4 * K + 1) + (s + s) * (8 * K + 1)` is strictly less than `s * s * B` whenever
`20 * K + 3 < s * B`. -/
theorem paillierBlockComm_lt_dbBits {s B K : ℕ} (h : 20 * K + 3 < s * B) :
    (4 * K + 1) + (s + s) * (8 * K + 1) < s * s * B := by
  have hs : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0, zero_mul] at h
    omega
  have h1 : 4 * K + 1 ≤ s * (4 * K + 1) := Nat.le_mul_of_pos_left _ hs
  nlinarith [Nat.mul_lt_mul_of_pos_left h hs]

end Cslib.Crypto.Protocols.PIR.Computational
