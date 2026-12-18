/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.Derandomizer
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.QPMA
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.TableGeneratorListPolyTime
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
import CslibFrontier.Tactic.PolyTime

/-!
# The quasi-polynomial derandomizing language

The derandomization step of the easy-witness lemma for `NQuasiP` [Murray and Williams,
2018][MurrayWilliams2018], Lemma 4.1, in the form of
[Impagliazzo, Kabanets and Wigderson, 2002][ImpagliazzoKabanetsWigderson2002]. Let `V` be a
verifier of a language in `NQuasiP` with witnesses of length `ℓ x`
(`Cslib.Complexity.EasyWitness.QuasiPolyVerifier`), and `M` a Merlin–Arthur protocol with advice
(`QPMA`). On the words `delimit x ++ (delimit a ++ z)` with `|x| + 2 ≤ |z|`, the language of the
derandomizer `Cslib.Complexity.EasyWitness.QuasiPoly.derandomizer` asks for

* a proof `π` of length `M.proofLen |z|`, and
* a truth table `T` of `2 ^ b` bits, `b = ⌈log₂ (ℓ x)⌉`, whose first `ℓ x` bits are a witness for
  `x` that `V` accepts,

such that a strict majority of the seeds `σ` of the Nisan–Wigderson generator of `T` (for tests of
at most `2 ^ g |z|` gates on `M.coinLen |z|` bits) give an accepted run of Arthur on
`(z, a, π, G_T σ)`. The seeds are enumerated on `Λ |z|` bits, and the generator ignores the bits
after its own seed length.

The language is in `NQuasiP`: the certificates have `2 ^ O((log |w|) ^ B')` bits, since the proof
has at most `2 ^ (log₂ |z| + 1) ^ k` bits and the table has `2 ^ ⌈log₂ (ℓ x)⌉` bits with
`|x| ≤ |w|`; the verifier runs `V` on the table and enumerates the `2 ^ Λ |z|` seeds of the
generator, with `Λ` polylogarithmic (`Cslib.Complexity.exists_computableInO_seedDecider`), and
`Cslib.Complexity.EasyWitness.QuasiPolyVerifier.language_mem_NQuasiP` applies.

## Main definitions

* `Cslib.Complexity.EasyWitness.QuasiPoly.derandomizer`: the derandomizer.
* `Cslib.Complexity.EasyWitness.QuasiPoly.Derandomizer.word`: the words of its language.

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPoly.Derandomizer.language_mem_NQuasiP`: the language of the
  derandomizer is in `NQuasiP`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time
  vs. probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
-/

open Turing Turing.MultiTapeTM Cslib.Crypto.PRG.NisanWigderson Cslib.Complexity

public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly

namespace Derandomizer

/-- The word `delimit x ++ (delimit a ++ z)` of an instance `z`, with advice `a` and an instance
`x` of the verifier. -/
@[expose] def word (x a z : List Bool) : List Bool := delimit x ++ (delimit a ++ z)

/-- The advice in a word. -/
@[expose] def adviceOf (w : List Bool) : List Bool := undelimit (dropDelimited w)

/-- The instance in a word. -/
@[expose] def instOf (w : List Bool) : List Bool := dropDelimited (dropDelimited w)

/-- The instance of the verifier in a word. -/
@[simp]
theorem undelimit_word (x a z : List Bool) : undelimit (word x a z) = x := by
  simp [word]

/-- The advice in a word. -/
@[simp]
theorem adviceOf_word (x a z : List Bool) : adviceOf (word x a z) = a := by
  simp [word, adviceOf]

/-- The instance in a word. -/
@[simp]
theorem instOf_word (x a z : List Bool) : instOf (word x a z) = z := by
  simp [word, instOf]

end Derandomizer

open Derandomizer

/-- **The quasi-polynomial derandomizer.** Its domain is the words
`w = delimit x ++ (delimit a ++ z)` with `|x| + 2 ≤ |z|`. There the tables have
`2 ^ ⌈log₂ (ℓ x)⌉` bits, `ℓ = V.witnessLen`, and their first `ℓ x` bits must be accepted by `V` as
a witness for `x`; Merlin sends a proof of `M.proofLen |z|` bits, and Arthur runs `M.arthur` on
`z`, the advice `a`, the proof and `M.coinLen |z|` coins. The generator fools tests of `2 ^ g |z|`
gates, and `Λ |z|` seed bits are enumerated. -/
@[expose] def derandomizer (M : QPMA) (V : QuasiPolyVerifier) (g Λ : ℕ → ℕ) :
    TableDerandomizer where
  domain w := decide ((undelimit w).length + 2 ≤ (instOf w).length)
  tableBits w := Nat.clog 2 (V.witnessLen (undelimit w))
  check w T := V.verify (undelimit w, T.take (V.witnessLen (undelimit w)))
  proofLen w := M.proofLen (instOf w).length
  test w π r := M.arthur ⟨instOf w, adviceOf w, π, r⟩
  testSize w := 2 ^ g (instOf w).length
  coinLen w := M.coinLen (instOf w).length
  seedBits w := Λ (instOf w).length

namespace Derandomizer

variable (M : QPMA) (V : QuasiPolyVerifier) (g Λ : ℕ → ℕ)

/-! ### Polynomial time -/

/-- The instance in a word is computable in polynomial time. -/
private theorem computableInPolyTime_instOf : ComputableInPolyTime instOf encBits encBits :=
  ComputableInPolyTime.dropDelimited.comp ComputableInPolyTime.dropDelimited

/-- The advice in a word is computable in polynomial time. -/
private theorem computableInPolyTime_adviceOf : ComputableInPolyTime adviceOf encBits encBits :=
  ComputableInPolyTime.undelimit.comp ComputableInPolyTime.dropDelimited

/-- The length of the instance in a word is computable in unary in polynomial time. -/
private theorem computableInPolyTime_length_instOf :
    ComputableInPolyTime (fun w : List Bool => (instOf w).length) encBits encUnary :=
  ComputableInPolyTime.length_bits.comp computableInPolyTime_instOf

/-- The domain of the derandomizer is computable in polynomial time. -/
private theorem computableInPolyTime_domain :
    ComputableInPolyTime (derandomizer M V g Λ).domain encBits encBool := by
  have hx : ComputableInPolyTime (fun w : List Bool => (undelimit w).length) encBits encUnary :=
    ComputableInPolyTime.length_bits.comp ComputableInPolyTime.undelimit
  have hz := computableInPolyTime_length_instOf
  change ComputableInPolyTime (fun w => decide ((undelimit w).length + 2 ≤ (instOf w).length))
    encBits encBool
  fun_prop

/-- The proof length is computable in polynomial time, in binary. -/
private theorem computableInPolyTime_proofLen :
    ComputableInPolyTime (derandomizer M V g Λ).proofLen encBits encNat :=
  M.proofLen_polyTime.comp computableInPolyTime_length_instOf

/-- The number of bits of the tables is computable in unary in polynomial time. -/
private theorem computableInPolyTime_tableBits :
    ComputableInPolyTime (derandomizer M V g Λ).tableBits encBits encUnary :=
  ComputableInPolyTime.binary_clog_two.comp
    (V.witnessLen_polyTime.comp ComputableInPolyTime.undelimit)

/-- Arthur's test is polynomial-time in the word, the proof and the coins. -/
private theorem computableInPolyTime_test :
    ComputableInPolyTime (fun a : List Bool × List Bool × List Bool =>
      (derandomizer M V g Λ).test a.1 a.2.1 a.2.2) (encProd encBits (encProd encBits encBits))
      encBool := by
  refine M.arthur_polyTime.comp (encInp_mk_polyTime ?_ ?_ ?_ ?_)
  · exact computableInPolyTime_instOf.comp (by polytime)
  · exact computableInPolyTime_adviceOf.comp (by polytime)
  · polytime
  · polytime

/-- The generator, on the instance padded by a unary number `N`: polynomial-time in the instance,
the certificate, the padding and the seed. It reads the test size and the number of coins through
their minimum with `N`, which is the identity when `N` is large. -/
private theorem computableInPolyTime_generator (hg : ComputableInPolyTime g encUnary encUnary) :
    ComputableInPolyTime
      (fun r : ((List Bool × List Bool) × ℕ) × List Bool =>
        tableGeneratorList (min r.1.2 (2 ^ g (instOf r.1.1.1).length))
          (min r.1.2 (M.coinLen (instOf r.1.1.1).length))
          ((derandomizer M V g Λ).table r.1.1.1 r.1.1.2) r.2)
      (encProd (encProd encWordCert encUnary) encBits) encBits := by
  have hw : ComputableInPolyTime (fun r : ((List Bool × List Bool) × ℕ) × List Bool => r.1.1)
      (encProd (encProd encWordCert encUnary) encBits) encWordCert := by polytime
  have hN : ComputableInPolyTime (fun r : ((List Bool × List Bool) × ℕ) × List Bool => r.1.2)
      (encProd (encProd encWordCert encUnary) encBits) encUnary := by polytime
  have hz : ComputableInPolyTime
      (fun r : ((List Bool × List Bool) × ℕ) × List Bool => (instOf r.1.1.1).length)
      (encProd (encProd encWordCert encUnary) encBits) encUnary :=
    computableInPolyTime_length_instOf.comp (by polytime)
  have htable := ((derandomizer M V g Λ).computableInPolyTime_table
    (computableInPolyTime_proofLen M V g Λ)).comp hw
  refine computableInPolyTime_tableGeneratorList
    (ComputableInPolyTime.binary_min_unary' hN
      (ComputableInPolyTime.binary_two_pow.comp (hg.comp hz)))
    (ComputableInPolyTime.binary_min_unary' hN (M.coinLen_polyTime.comp hz))
    htable ?_
  polytime

/-- The number of seed bits is computable in unary in polynomial time. -/
private theorem computableInPolyTime_seedBits (hΛ : ComputableInPolyTime Λ encUnary encUnary) :
    ComputableInPolyTime (derandomizer M V g Λ).seedBits encBits encUnary :=
  hΛ.comp computableInPolyTime_length_instOf

/-! ### Certificate length and running time -/

/-- On a word in the domain, `log₂ |w| + 1 ≥ 2`. -/
private theorem two_le_of_domain {w : List Bool} (h : (derandomizer M V g Λ).domain w = true) :
    2 ≤ Nat.log 2 w.length + 1 := by
  have h1 : (undelimit w).length + 2 ≤ (instOf w).length := of_decide_eq_true h
  have hz : (instOf w).length ≤ w.length :=
    (length_dropDelimited_le _).trans (length_dropDelimited_le _)
  have : 1 ≤ Nat.log 2 w.length := Nat.le_log_of_pow_le (by norm_num) (by omega)
  omega

/-- A word outside the domain has certificate length zero. -/
private theorem certLength_of_not {w : List Bool} (h : ¬ (derandomizer M V g Λ).domain w = true) :
    (derandomizer M V g Λ).certLength w = 0 := by
  simp [TableDerandomizer.certLength, h]

/-- **The certificates are quasi-polynomially long.** -/
private theorem exists_certLength_le :
    ∃ B' : ℕ, 1 ≤ B' ∧ ∀ w : List Bool,
      (derandomizer M V g Λ).certLength w + 1 ≤ 2 ^ (Nat.log 2 w.length + 1) ^ B' := by
  obtain ⟨B, hB⟩ := V.witnessLen_lt
  refine ⟨max (max M.k B + 1) 1 + 1, by omega, fun w => ?_⟩
  by_cases hok : (derandomizer M V g Λ).domain w = true
  · have hu := two_le_of_domain M V g Λ hok
    set u := Nat.log 2 w.length + 1 with hu_def
    have hlog : ∀ y : List Bool, y.length ≤ w.length → Nat.log 2 y.length + 1 ≤ u :=
      fun y hy => Nat.add_le_add_right (Nat.log_mono_right hy) 1
    have hproof : QuasiPolyBound u (M.proofLen (instOf w).length) M.k := by
      have h1 := M.len_le (instOf w).length
      have h2 : (Nat.log 2 (instOf w).length + 1) ^ M.k ≤ u ^ M.k :=
        Nat.pow_le_pow_left
          (hlog _ ((length_dropDelimited_le _).trans (length_dropDelimited_le _))) _
      exact (le_trans (Nat.le_add_right _ _) h1).trans (Nat.pow_le_pow_right (by norm_num) h2)
    have htab : QuasiPolyBound u (2 ^ Nat.clog 2 (V.witnessLen (undelimit w))) B := by
      have h1 : V.witnessLen (undelimit w) ≤ 2 ^ u ^ B := by
        have h2 := hB (undelimit w)
        have h3 : (Nat.log 2 (undelimit w).length + 1) ^ B ≤ u ^ B :=
          Nat.pow_le_pow_left (hlog _ (length_undelimit_le w)) _
        have h4 := Nat.pow_le_pow_right (by norm_num : 0 < 2) h3
        omega
      exact Nat.pow_le_pow_right (by norm_num) (Nat.clog_le_of_le_pow h1)
    have := (hproof.add hu htab).add hu (QuasiPolyBound.const hu 1)
    simp only [TableDerandomizer.certLength, hok, ↓reduceIte]
    exact this
  · rw [certLength_of_not M V g Λ hok]
    exact Nat.one_le_two_pow

/-- A certificate of the right length makes the encoded pair quasi-polynomially long. -/
private theorem quasiPolyBound_length_encWordCert {u B : ℕ} (hu : 2 ≤ u) (hB : 1 ≤ B)
    {w c : List Bool}
    (hw : w.length + 1 ≤ 2 ^ u) (hc : c.length + 1 ≤ 2 ^ u ^ B) :
    QuasiPolyBound u ((encWordCert (w, c)).length + 1) (B + 2) := by
  rw [length_encWordCert]
  have h1 : 2 ^ u ≤ 2 ^ u ^ B := Nat.pow_le_pow_right (by norm_num)
    (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ u) hB)
  have h2 : 1 ≤ 2 ^ u ^ B := Nat.one_le_two_pow
  have h3 : u ^ B + 3 ≤ u ^ (B + 2) := by
    have : 1 ≤ u ^ B := Nat.one_le_pow _ _ (by omega)
    have h4 : 4 ≤ u ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [Nat.mul_le_mul_left (u ^ B) h4]
  have h4 : 2 ^ (u ^ B + 3) = 8 * 2 ^ u ^ B := by rw [pow_add]; ring
  calc 2 * w.length + 1 + c.length + 1 ≤ 2 ^ (u ^ B + 3) := by omega
    _ ≤ 2 ^ u ^ (B + 2) := Nat.pow_le_pow_right (by norm_num) h3

/-- On a word in the domain, the check of the table and the enumeration of the seeds take
quasi-polynomial time. -/
private theorem exists_quasiPolyBound_run {TG : List Bool × List Bool → ℕ}
    {CG dG Cs Ds cΛ eΛ : ℕ} (B : ℕ) (hTGle : ∀ a, TG a ≤ CG * ((encWordCert a).length + 1) ^ dG)
    (hΛle : ∀ n, Λ n ≤ cΛ * (Nat.log 2 n + 1) ^ eΛ) :
    ∃ E : ℕ, ∀ w c : List Bool, 2 ≤ Nat.log 2 w.length + 1 →
      (derandomizer M V g Λ).domain w = true →
      c.length = (derandomizer M V g Λ).certLength w →
      QuasiPolyBound (Nat.log 2 w.length + 1) ((encWordCert (w, c)).length + 1) (B + 2) →
      QuasiPolyBound (Nat.log 2 w.length + 1)
        (TG (w, c) + V.time (undelimit w, ((derandomizer M V g Λ).table w c).take
            (V.witnessLen (undelimit w))) +
          Cs * 2 ^ (Ds * Λ (instOf w).length) * ((encWordCert (w, c)).length + 1) ^ Ds) E := by
  obtain ⟨CV, kV, hTV⟩ := V.time_le
  refine ⟨CG + (B + 2 + dG) + (kV + CV) + Cs + (eΛ + Ds * cΛ) + (B + 2 + Ds) + 10,
    fun w c hu2 hok hc hX => ?_⟩
  set A := derandomizer M V g Λ
  set u := Nat.log 2 w.length + 1 with hu_def
  have hlog : ∀ y : List Bool, y.length ≤ w.length → Nat.log 2 y.length + 1 ≤ u :=
    fun y hy => Nat.add_le_add_right (Nat.log_mono_right hy) 1
  -- the run of `V` on the witness in the table
  have hy : ((A.table w c).take (V.witnessLen (undelimit w))).length =
      V.witnessLen (undelimit w) := List.length_take_of_le (by
        rw [A.length_table hok hc]; exact Nat.le_pow_clog (by norm_num) _)
  have tV : QuasiPolyBound u
      (V.time (undelimit w, (A.table w c).take (V.witnessLen (undelimit w)))) (kV + CV) := by
    refine QuasiPolyBound.of_le_mul hu2 ((hTV _ _ hy).trans (Nat.mul_le_mul_left _ ?_))
    exact Nat.pow_le_pow_right (by norm_num)
      (Nat.pow_le_pow_left (hlog _ (length_undelimit_le w)) _)
  have tG : QuasiPolyBound u (TG (w, c)) (max CG (B + 2 + dG) + 1) :=
    (hTGle (w, c)).trans ((QuasiPolyBound.const hu2 CG).mul hu2 (hX.pow hu2 dG))
  have hz : Ds * Λ (instOf w).length ≤ Ds * cΛ * u ^ eΛ := mul_assoc Ds cΛ _ ▸
    Nat.mul_le_mul_left _ ((hΛle _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (hlog _ ((length_dropDelimited_le _).trans (length_dropDelimited_le _))) _)))
  have t2a : QuasiPolyBound u (2 ^ (Ds * Λ (instOf w).length)) (eΛ + Ds * cΛ) :=
    Nat.pow_le_pow_right (by norm_num) (hz.trans (Nat.mul_pow_le_pow_of_add_le hu2 (by omega)))
  have t2 := ((QuasiPolyBound.const hu2 Cs).mul hu2 t2a).mul hu2 (hX.pow hu2 Ds)
  exact QuasiPolyBound.mono hu2 ((tG.add hu2 tV).add hu2 t2) (by omega)

/-- **The verifier runs in quasi-polynomial time on certificates of the right length**, when `g`
and `Λ` are computable in unary in polynomial time, `Λ` dominates `g` and the logarithm of the
number of coins, and `Λ` is polylogarithmic. -/
private theorem exists_time_le (hg : ComputableInPolyTime g encUnary encUnary)
    (hΛ : ComputableInPolyTime Λ encUnary encUnary) (hΛS : ∀ n, g n ≤ Λ n)
    (hΛm : ∀ n, M.coinLen n ≤ 2 ^ Λ n) {cΛ eΛ : ℕ}
    (hΛle : ∀ n, Λ n ≤ cΛ * (Nat.log 2 n + 1) ^ eΛ) :
    ∃ (T' S' : List Bool × List Bool → ℕ),
      ComputableInOWithOutput
        (fun a : List Bool × List Bool => (derandomizer M V g Λ).accepts a.1 a.2)
        encWordCert encBool T' S' ∧
      ∃ C k : ℕ, ∀ w c : List Bool, c.length = (derandomizer M V g Λ).certLength w →
        T' (w, c) ≤ C * 2 ^ (Nat.log 2 w.length + 1) ^ k := by
  set A := derandomizer M V g Λ
  have hp := computableInPolyTime_proofLen M V g Λ
  obtain ⟨TG, SG, CG, dG, hcheck, hTGle⟩ := A.exists_computableInO_check (ℓ := V.witnessLen)
    (fun _ _ => rfl) hp V.witnessLen_polyTime V.verify_computableInO
  obtain ⟨T', S', C, d, Cs, Ds, hO, hT'⟩ := A.exists_computableInO_accepts
    (computableInPolyTime_domain M V g Λ) hcheck
    (A.computableInPolyTime_arthurOnCert hp (computableInPolyTime_test M V g Λ))
    (fun b σ => tableGeneratorList (min b.2 (2 ^ g (instOf b.1.1).length))
      (min b.2 (M.coinLen (instOf b.1.1).length)) (A.table b.1.1 b.1.2) σ)
    (computableInPolyTime_generator M V g Λ hg)
    (fun a σ _ => by
      simp only [A, TableDerandomizer.generator, derandomizer]
      rw [Nat.min_eq_right (Nat.pow_le_pow_right (by norm_num) (hΛS _)),
        Nat.min_eq_right (hΛm _)])
    (computableInPolyTime_seedBits M V g Λ hΛ)
  obtain ⟨B, hB1, hB⟩ := exists_certLength_le M V g Λ
  obtain ⟨E, hrun⟩ := exists_quasiPolyBound_run M V g Λ (Cs := Cs) (Ds := Ds) B hTGle hΛle
  refine ⟨T', S', hO, C * 4 ^ d + 1, C + (B + 2 + d) + E + 20, fun w c hc => ?_⟩
  set u := Nat.log 2 w.length + 1 with hu_def
  have h := hT' w c
  by_cases hok : A.domain w = true
  · have hu2 := two_le_of_domain M V g Λ hok
    have hX := quasiPolyBound_length_encWordCert hu2 hB1
      (Nat.lt_pow_succ_log_self (by norm_num) _) (by rw [hc]; exact hB w)
    simp only [hok, ↓reduceIte] at h
    have hbound : T' (w, c) ≤ 2 ^ u ^ (C + (B + 2 + d) + E + 20) :=
      h.trans (QuasiPolyBound.mono hu2 (((QuasiPolyBound.const hu2 C).mul hu2
        (hX.pow hu2 d)).add hu2 (hrun w c hu2 hok hc hX)) (by omega))
    exact hbound.trans (Nat.le_mul_of_pos_left _ (by omega))
  · -- outside the domain the certificate is empty, and the time is polynomial in `|w|`
    simp only [hok, Bool.false_eq_true, ↓reduceIte, add_zero] at h
    rw [length_encWordCert, hc, certLength_of_not M V g Λ hok,
      show 2 * w.length + 1 + 0 + 1 = 2 * (w.length + 1) by ring, mul_pow, ← mul_assoc] at h
    calc T' (w, c) ≤ C * 2 ^ d * (w.length + 1) ^ d := h
      _ ≤ C * 2 ^ d * (2 ^ d * 2 ^ u ^ (d + 1)) :=
          Nat.mul_le_mul_left _ (pow_succ_le_mul_two_pow_log d _)
      _ = C * 4 ^ d * 2 ^ u ^ (d + 1) := by rw [show (4 : ℕ) = 2 * 2 by rfl, mul_pow]; ring
      _ ≤ (C * 4 ^ d + 1) * 2 ^ u ^ (C + (B + 2 + d) + E + 20) :=
          Nat.mul_le_mul (Nat.le_succ _)
            (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega)))

/-- **The quasi-polynomial derandomizing language is in `NQuasiP`.** Here `g` and `Λ` are
computable in unary in polynomial time, `Λ` dominates `g` and the logarithm of the number of coins
(so the generator, padded by `2 ^ Λ`, sees the whole test size and number of coins), and `Λ` is
bounded by a polynomial in `log₂ n`. -/
theorem language_mem_NQuasiP (hg : ComputableInPolyTime g encUnary encUnary)
    (hΛ : ComputableInPolyTime Λ encUnary encUnary) (hΛS : ∀ n, g n ≤ Λ n)
    (hΛm : ∀ n, M.coinLen n ≤ 2 ^ Λ n) {cΛ eΛ : ℕ}
    (hΛle : ∀ n, Λ n ≤ cΛ * (Nat.log 2 n + 1) ^ eΛ) :
    (derandomizer M V g Λ).language ∈ NQuasiP encBits := by
  obtain ⟨T', S', hO, C, k, hT'⟩ := exists_time_le M V g Λ hg hΛ hΛS hΛm hΛle
  obtain ⟨B, -, hB⟩ := exists_certLength_le M V g Λ
  let W : QuasiPolyVerifier :=
    { witnessLen := (derandomizer M V g Λ).certLength
      verify := fun a => (derandomizer M V g Λ).accepts a.1 a.2
      time := T'
      space := S'
      witnessLen_polyTime := (derandomizer M V g Λ).computableInPolyTime_certLength
        (computableInPolyTime_domain M V g Λ) (computableInPolyTime_proofLen M V g Λ)
        (computableInPolyTime_tableBits M V g Λ)
      verify_computableInO := hO
      witnessLen_lt := ⟨B, hB⟩
      time_le := ⟨C, k, hT'⟩ }
  have h : (derandomizer M V g Λ).language = W.language :=
    Set.ext fun w => (W.mem_language_iff w).symm
  rw [h]
  exact W.language_mem_NQuasiP

end Derandomizer

end Cslib.Complexity.EasyWitness.QuasiPoly
