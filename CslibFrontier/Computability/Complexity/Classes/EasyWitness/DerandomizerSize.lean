/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.Derandomizer
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEVerifier
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.SeedBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.TableGeneratorListPolyTime
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.SuccPow
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.PolyTime

/-!
# The exponential-time derandomizing language is in `NE`

Let `V` be a verifier of a language in `NE` (`Cslib.Complexity.EasyWitness.NEVerifier`) and `U` a
polynomial-time Merlin–Arthur verifier with proofs of length `q` and coin strings of length `p`,
whose tests have at most `S` gates. On the words `w = delimit x ++ z` with `|z| = (|x| + 1) ^ 2`,
the derandomizer `Cslib.Complexity.EasyWitness.derandomizer V q p S U` guesses a truth table of
`2 ^ ⌈log₂ (ℓ x)⌉` bits, `ℓ = V.witnessLen`, whose first `ℓ x` bits `V` accepts as a witness for
`x`, and runs `U` on `z` against all seeds of the generator of the table.

The certificates of its language have `2 ^ O(|w|)` bits, and its verifier runs in time `2 ^ O(|w|)`
on them: the check of the table runs `V` in time `2 ^ O(|x|)`, and the seeds of the generator have
length linear in `|z|` (`Cslib.Complexity.EasyWitness.exists_tableSeedLength_le`), since the table
has `O(|x|)` input bits, so they are enumerated within time `2 ^ O(|z|)`. With
`Cslib.Complexity.EasyWitness.NEVerifier.language_mem_NE` this puts the language in `NE`.

## Main definitions

* `Cslib.Complexity.EasyWitness.isPadded`: the words `delimit x ++ z` with `|z| = (|x| + 1) ^ D`.
* `Cslib.Complexity.EasyWitness.derandomizer`: the exponential-time derandomizer.

## Main results

* `Cslib.Complexity.EasyWitness.Derandomizer.language_mem_NE`.
-/

open Turing Turing.MultiTapeTM Cslib.Crypto.PRG.NisanWigderson

public section

namespace Cslib.Complexity.EasyWitness

/-- Whether `w` is `delimit x ++ z` with `|z| = (|x| + 1) ^ D`: the padded words. -/
@[expose] def isPadded (D : ℕ) (w : List Bool) : Bool :=
  decide ((dropDelimited w).length = ((undelimit w).length + 1) ^ D)

/-- The padding test is computable in polynomial time. -/
theorem computableInPolyTime_isPadded (D : ℕ) :
    ComputableInPolyTime (isPadded D) encBits encBool := by polytime [isPadded]

/-- **The exponential-time derandomizer.** Let `V` be a verifier of a language in `NE`, with
witnesses of length `ℓ = V.witnessLen`, and `U` a Merlin–Arthur verifier with proofs of length `q`
and random strings of length `p`, whose tests have at most `S` gates. On the words
`w = delimit x ++ z` with `|z| = (|x| + 1) ^ 2`, the tables have `2 ^ ⌈log₂ (ℓ x)⌉` bits and their
first `ℓ x` bits must be accepted by `V` as a witness for `x`; Merlin sends a proof `y` of `q (|z|)`
bits, and Arthur accepts `U (z, y ++ ρ)` on the random string `ρ` of `p (|z|)` bits. All the seeds
of the generator of the table, for tests of `S (|z|)` gates, are enumerated. -/
@[expose] def derandomizer (V : NEVerifier) (q p S : Polynomial ℕ)
    (U : List Bool × List Bool → Bool) : TableDerandomizer where
  domain := isPadded 2
  tableBits w := Nat.clog 2 (V.witnessLen (undelimit w))
  check w T := V.verify (undelimit w, T.take (V.witnessLen (undelimit w)))
  proofLen w := q.eval (dropDelimited w).length
  test w y ρ := U (dropDelimited w, y ++ ρ)
  testSize w := S.eval (dropDelimited w).length
  coinLen w := p.eval (dropDelimited w).length
  seedBits w := tableSeedLength (Nat.clog 2 (V.witnessLen (undelimit w)))
    (S.eval (dropDelimited w).length) (p.eval (dropDelimited w).length)

namespace Derandomizer

variable (V : NEVerifier) (q p S : Polynomial ℕ) (U : List Bool × List Bool → Bool)

/-! ### Polynomial time -/

/-- The number of input bits of the tables is computable in unary in polynomial time. -/
private theorem computableInPolyTime_tableBits :
    ComputableInPolyTime (derandomizer V q p S U).tableBits encBits encUnary :=
  ComputableInPolyTime.binary_clog_two.comp
    (V.witnessLen_polyTime.comp ComputableInPolyTime.undelimit)

/-- The proof length is computable in polynomial time, in binary. -/
private theorem computableInPolyTime_proofLen :
    ComputableInPolyTime (derandomizer V q p S U).proofLen encBits encNat :=
  ComputableInPolyTime.unary_to_binary.comp (by polytime [derandomizer])

/-- Arthur's test is polynomial-time when the Merlin–Arthur verifier is. -/
private theorem computableInPolyTime_test (hU : ComputableInPolyTime U encWordCert encBool) :
    ComputableInPolyTime (fun a : List Bool × List Bool × List Bool =>
      (derandomizer V q p S U).test a.1 a.2.1 a.2.2) (encProd encBits (encProd encBits encBits))
      encBool := by polytime [derandomizer]

/-- The generator, on the instance padded by a unary number: polynomial-time in the instance, the
certificate, the padding and the seed. -/
private theorem computableInPolyTime_generator :
    ComputableInPolyTime
      (fun r : ((List Bool × List Bool) × ℕ) × List Bool =>
        (derandomizer V q p S U).generator r.1.1.1 r.1.1.2 r.2)
      (encProd (encProd encWordCert encUnary) encBits) encBits :=
  computableInPolyTime_tableGeneratorList
    (by polytime [derandomizer]) (by polytime [derandomizer])
    (by polytime [derandomizer, TableDerandomizer.table]) (by polytime)

/-- The number of seed bits is computable in unary in polynomial time. -/
private theorem computableInPolyTime_seedBits :
    ComputableInPolyTime (derandomizer V q p S U).seedBits encBits encUnary :=
  computableInPolyTime_tableSeedLength (computableInPolyTime_tableBits V q p S U)
    (by polytime) (by polytime)

/-! ### Bounds -/

/-- The tables have `O(|x|)` input bits. -/
private theorem exists_tableBits_le :
    ∃ B : ℕ, ∀ x : List Bool, Nat.clog 2 (V.witnessLen x) ≤ B * (x.length + 1) := by
  obtain ⟨B, hB⟩ := V.witnessLen_lt
  exact ⟨B, fun x => Nat.clog_le_of_le_pow (by have := hB x; omega)⟩

/-- A power of a quantity below `2 ^ (M m)` is below `2 ^ (E m)` once `e M ≤ E`. -/
private theorem pow_le_two_pow_of_le {X M m e E : ℕ} (hX : X ≤ 2 ^ (M * m)) (hE : e * M ≤ E) :
    X ^ e ≤ 2 ^ (E * m) :=
  calc X ^ e ≤ (2 ^ (M * m)) ^ e := Nat.pow_le_pow_left hX e
    _ = 2 ^ (e * M * m) := by rw [← Nat.pow_mul]; congr 1; ring
    _ ≤ 2 ^ (E * m) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hE)

/-- **The certificates are exponentially long.** -/
private theorem exists_certLength_le :
    ∃ B, ∀ w, (derandomizer V q p S U).certLength w + 1 ≤ 2 ^ (B * (w.length + 1)) := by
  obtain ⟨Cq, dq, hq⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval q)
  obtain ⟨A, hA⟩ := exists_tableBits_le V
  refine ⟨Cq + dq + A + 2, fun w => ?_⟩
  by_cases hok : isPadded 2 w = true
  · simp only [TableDerandomizer.certLength, derandomizer, hok, ↓reduceIte]
    have hlen := length_undelimit_add_dropDelimited_le w
    have hzn : (dropDelimited w).length ≤ w.length := by omega
    have htb : Nat.clog 2 (V.witnessLen (undelimit w)) ≤ A * (w.length + 1) :=
      (hA _).trans (Nat.mul_le_mul_left _ (by omega))
    have hq' : q.eval (dropDelimited w).length ≤ Cq * 2 ^ (dq * w.length) :=
      (hq _).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) dq).trans
        (Nat.succ_pow_le_two_pow_mul _ _)))
    set n := w.length
    set E := 2 ^ ((Cq + dq + A) * (n + 1)) with hE
    have hE' : ∀ e, e ≤ (Cq + dq + A) * (n + 1) → 2 ^ e ≤ E := fun e he =>
      Nat.pow_le_pow_right (by norm_num) he
    have e1 : Cq * 2 ^ (dq * n) ≤ E :=
      calc Cq * 2 ^ (dq * n) ≤ 2 ^ Cq * 2 ^ (dq * n) :=
            Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
        _ = 2 ^ (Cq + dq * n) := (pow_add _ _ _).symm
        _ ≤ E := hE' _ (by nlinarith)
    have e2 : 2 ^ Nat.clog 2 (V.witnessLen (undelimit w)) ≤ E := hE' _ (htb.trans (by nlinarith))
    have e3 : 1 ≤ E := Nat.one_le_two_pow
    have e4 : E * 4 ≤ 2 ^ ((Cq + dq + A + 2) * (n + 1)) :=
      calc E * 4 = 2 ^ ((Cq + dq + A) * (n + 1) + 2) := by rw [hE, pow_add]; norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    linarith
  · simp only [TableDerandomizer.certLength, derandomizer, hok, Bool.false_eq_true, ↓reduceIte]
    exact Nat.one_le_two_pow

/-- A certificate of right length makes the encoded pair `2 ^ O(|w|)` long. -/
private theorem length_encWordCert_le {M : ℕ} (w c : List Bool)
    (hc : c.length + 1 ≤ 2 ^ (M * (w.length + 1))) :
    (encWordCert (w, c)).length + 1 ≤ 2 ^ ((M + 1 + 1) * (w.length + 1)) := by
  have h : 2 * (w.length + 1) ≤ 2 ^ (1 * (w.length + 1)) := by
    rw [one_mul, pow_succ]
    have := @Nat.lt_two_pow_self w.length
    omega
  rw [length_encWordCert]
  exact le_trans (by omega) (Nat.add_le_two_pow_add_add_one_mul (Nat.succ_pos _) hc h)

/-- **The seed length is linear in the length of the word**, on the words that pass the length
test: the tables have `O(|x|)` input bits, whose square is `O(|z|)`. -/
private theorem exists_seedBits_le :
    ∃ k : ℕ, ∀ w : List Bool, isPadded 2 w = true →
      (derandomizer V q p S U).seedBits w ≤ k * (w.length + 1) := by
  obtain ⟨AS, dS, hS⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval S)
  obtain ⟨Ap, dp, hp⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval p)
  obtain ⟨B, hB⟩ := exists_tableBits_le V
  obtain ⟨A, hA⟩ : ∃ A, A = B ^ 2 + B + AS + dS + Ap + dp + 1 := ⟨_, rfl⟩
  obtain ⟨k0, hk0⟩ := exists_tableSeedLength_le A
  refine ⟨k0, fun w hok => ?_⟩
  have hz : (dropDelimited w).length = ((undelimit w).length + 1) ^ 2 := of_decide_eq_true hok
  have hlen := length_undelimit_add_dropDelimited_le w
  set N := (dropDelimited w).length with hN
  set b := Nat.clog 2 (V.witnessLen (undelimit w))
  have hb : b ≤ B * ((undelimit w).length + 1) := hB _
  have hmono : ∀ e, e ≤ A → (N + 1) ^ e ≤ (N + 1) ^ A :=
    fun e he => Nat.pow_le_pow_right (by omega) he
  have hb2 : b ^ 2 ≤ A * (N + 1) :=
    calc b ^ 2 ≤ (B * ((undelimit w).length + 1)) ^ 2 := Nat.pow_le_pow_left hb 2
      _ = B ^ 2 * N := by rw [mul_pow, hz]
      _ ≤ A * (N + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ N)
  have hseed := hk0 b (S.eval N) (p.eval N) N hb2
    ((hS N).trans (Nat.mul_le_mul (by omega) (hmono dS (by omega))))
    ((hp N).trans (Nat.mul_le_mul (by omega) (hmono dp (by omega))))
  refine hseed.trans (Nat.mul_le_mul_left _ ?_)
  omega

/-- The seed term of the running time: `2 ^ (D s) X ^ D ≤ 2 ^ (E m)` when `s ≤ k m`,
`X ≤ 2 ^ (M m)` and `D k + D M ≤ E`. -/
private theorem two_pow_mul_pow_le {X M m s k D E : ℕ} (hs : s ≤ k * m) (hX : X ≤ 2 ^ (M * m))
    (hE : D * k + D * M ≤ E) : 2 ^ (D * s) * X ^ D ≤ 2 ^ (E * m) :=
  (Nat.mul_le_two_pow_add_mul (a := D * k) (b := D * M) (k := m)
    (Nat.pow_le_pow_right (by norm_num) (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hs))
    (pow_le_two_pow_of_le hX le_rfl)).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hE))

/-- **The verifier runs in time `2 ^ O(|w|)` on certificates of the right length.** -/
private theorem exists_time_le (hU : ComputableInPolyTime U encWordCert encBool) :
    ∃ (T S' : List Bool × List Bool → ℕ),
      ComputableInOWithOutput
        (fun a : List Bool × List Bool => (derandomizer V q p S U).accepts a.1 a.2)
        encWordCert encBool T S' ∧
      ∃ C k : ℕ, ∀ w c : List Bool, c.length = (derandomizer V q p S U).certLength w →
        T (w, c) ≤ C * 2 ^ (k * w.length) := by
  set A := derandomizer V q p S U
  have hp' : ComputableInPolyTime A.proofLen encBits encNat := computableInPolyTime_proofLen ..
  obtain ⟨TG, SG, Cc, dc, hcheck, hTcle⟩ := A.exists_computableInO_check (ℓ := V.witnessLen)
    (fun _ _ => rfl) hp' V.witnessLen_polyTime V.verify_computableInO
  obtain ⟨T, S', C, d, Cs, Ds, hO, hT⟩ := A.exists_computableInO_accepts
    (computableInPolyTime_isPadded 2) hcheck
    (A.computableInPolyTime_arthurOnCert hp' (computableInPolyTime_test V q p S U hU))
    (fun b σ => A.generator b.1.1 b.1.2 σ) (computableInPolyTime_generator V q p S U)
    (fun _ _ _ => rfl) (computableInPolyTime_seedBits V q p S U)
  obtain ⟨B, hB⟩ := exists_certLength_le V q p S U
  obtain ⟨k0, hk0⟩ := exists_seedBits_le V q p S U
  obtain ⟨CV, kV, hTV⟩ := V.time_le
  set E := max d dc * (B + 2) + Ds * k0 + Ds * (B + 2) + kV with hE
  refine ⟨T, S', hO, (C + Cc + CV + Cs) * 2 ^ E, E, fun w c hc => ?_⟩
  set n := w.length
  have hX : (encWordCert (w, c)).length + 1 ≤ 2 ^ ((B + 2) * (n + 1)) :=
    length_encWordCert_le w c (by rw [hc]; exact hB w)
  have hT' := hT w c
  have hTc' := hTcle (w, c)
  generalize (encWordCert (w, c)).length + 1 = X at hX hT' hTc'
  set P := 2 ^ (E * (n + 1))
  have hXP : ∀ e, e ≤ max d dc → X ^ e ≤ P := fun e he =>
    pow_le_two_pow_of_le hX ((Nat.mul_le_mul_right _ he).trans (by omega))
  have f1 := Nat.mul_le_mul_left C (hXP d (le_max_left _ _))
  change T (w, c) ≤ _ + if isPadded 2 w = true then _ else 0 at hT'
  have hmain : T (w, c) ≤ (C + Cc + CV + Cs) * P := by
    by_cases hok : isPadded 2 w = true
    · simp only [hok, ↓reduceIte] at hT'
      have hy : ((A.table w c).take (V.witnessLen (undelimit w))).length =
          V.witnessLen (undelimit w) := by
        rw [List.length_take, A.length_table hok hc]
        exact Nat.min_eq_left (Nat.le_pow_clog (by norm_num) _)
      have f2 := hTc'.trans (Nat.mul_le_mul_left Cc (hXP dc (le_max_right _ _)))
      have f3 : V.time (undelimit w, (A.table w c).take (V.witnessLen (undelimit w))) ≤
          CV * P :=
        (hTV _ _ hy).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul (by omega) ((length_undelimit_le w).trans (Nat.le_succ _)))))
      have f4 : Cs * 2 ^ (Ds * A.seedBits w) * X ^ Ds ≤ Cs * P :=
        (mul_assoc _ _ _).le.trans (Nat.mul_le_mul_left _
          (two_pow_mul_pow_le (hk0 w hok) hX (by omega)))
      calc T (w, c) ≤ C * X ^ d + (TG (w, c) +
            V.time (undelimit w, (A.table w c).take (V.witnessLen (undelimit w))) +
            Cs * 2 ^ (Ds * A.seedBits w) * X ^ Ds) := hT'
        _ ≤ C * P + (Cc * P + CV * P + Cs * P) := by omega
        _ = _ := by ring
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hT'
      calc T (w, c) ≤ C * X ^ d + 0 := hT'
        _ ≤ (C + Cc + CV + Cs) * P := by rw [add_mul, add_mul, add_mul]; omega
  rw [mul_assoc, ← pow_add, add_comm E, ← mul_add_one]
  exact hmain

/-- **The exponential-time derandomizing language is in `NE`.** -/
theorem language_mem_NE (hU : ComputableInPolyTime U encWordCert encBool) :
    (derandomizer V q p S U).language ∈ NE encBits := by
  obtain ⟨T, S', hO, C, k, hT⟩ := exists_time_le V q p S U hU
  obtain ⟨B, hB⟩ := exists_certLength_le V q p S U
  let W : NEVerifier :=
    { witnessLen := (derandomizer V q p S U).certLength
      verify := fun a => (derandomizer V q p S U).accepts a.1 a.2
      time := T
      space := S'
      witnessLen_polyTime := (derandomizer V q p S U).computableInPolyTime_certLength
        (computableInPolyTime_isPadded 2) (computableInPolyTime_proofLen ..)
        (computableInPolyTime_tableBits ..)
      verify_computableInO := hO
      witnessLen_lt := ⟨B, hB⟩
      time_le := ⟨C, k, hT⟩ }
  have h : (derandomizer V q p S U).language = W.language :=
    Set.ext fun w => (W.mem_language_iff w).symm
  rw [h]
  exact W.language_mem_NE

end Derandomizer

end Cslib.Complexity.EasyWitness
