/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.KeyGen
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Regularity
public import CslibFrontier.Crypto.Protocols.PKE.TagCHK.Word
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Computability.PolyTime.GaloisRingUnits
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Crypto.Protocols.PKE.MicciancioPeikertCCA.Regularity
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.List.GetD

/-!
# Word-level Micciancio–Peikert trapdoor encryption and certified Decision-LWE reduction

This module instantiates the Gaussian-free Micciancio–Peikert tag-based public-key bit encryption
scheme of `CslibFrontier.Crypto.Protocols.PKE.MicciancioPeikertCCA` on canonical binary bit-words
(`WordTagPKE`), certifies all honest scheme algorithms (`isEfficient_wordTagPKE`) and the explicit
word-level Decision-LWE reduction (`isPPT_wordReduction`) as uniform strict PPT / polynomial-time
Turing machines, discharges both the leftover-hash and dyadic interval-smudging error terms, and
proves asymptotic selective-tag weak CCA security (`selTagCCA_of_decisionLWE`) under standard
`DecisionLWE` (and full `Encryption.INDCCA2` via `TagPKE.word_indcca2`, `indcca2_of_decisionLWE`).

## Design

* **Canonical binary word layout:** At dimensions `(n, mbar, w)` with `cols = 1 + mbar + n * w`,
  a public key `⟨A, uvec⟩` is serialized via `Cslib.Matrix.toBinary` as an `n × cols` matrix modulo
  `2 ^ w` (column `0` holds `uvec`, columns `1..mbar` hold `Abar`, and columns
  `1 + mbar..mbar + n * w` hold `A₁`). A ciphertext body `⟨vec, payload⟩` is serialized as a
  `1 × cols` row vector (entry `0` holds `payload`, followed by `vec`), a `{0, 1}` trapdoor `R` is
  a flat row-major bit string of length `mbar * (n * w)`, and a valid tag is a non-all-zero bit
  string of exact length `n` (`isValidTagWord`).
* **Polynomial-time FRD matrices and inverses via Galois rings:** For an irreducible monic
  polynomial `f = polyOfBits fBits` over `𝔽₂`, lifting the lower coefficients as `2 ^ w - 1`
  identifies the companion matrix of `frdMatrix w f` with left multiplication by the generator of
  `GaloisRingArith.Ring w (flLift w fBits)`. Reusing `GaloisRingArith.mul`, `GaloisRingArith.add`,
  `GaloisRingArith.neg`, and Newton-lifted `GaloisRingArith.inv` (`GaloisRingUnits`) computes both
  `frdMatrix w f u` and `(H₀ + frdMatrix w f u)⁻¹` in uniform polynomial time.
* **Exact dyadic smudging and binary trapdoors:** Sampling `R` via `sampleBinaryTrapdoor`
  directly discharges leftover-hash regularity via `closeTo_lhlReal_of_binaryTrapdoor` (`lhlBound`);
  sampling `e₁` from `sampleDyadicBox` on `[-2 ^ b1, 2 ^ b1 - 1]` gives exact fair-coin strict PPT
  realizability and smudging error `n * w * mbar * η / 2 ^ (b1 + 1)`; sampling `e_bar` and `e₀`
  from `sampleCenteredBinomial η` matches `DecisionLWE` with `mbar + 1` samples and noise law
  `LWE.noiseLaw w η`.

## Main definitions

* `Cslib.Crypto.Protocols.MP12.polyOfBits`, `Cslib.Crypto.Protocols.MP12.isValidTagWord`:
  monic `𝔽₂[X]` polynomial from bit-coefficients and canonical nonzero tag predicate.
* `Cslib.Crypto.Protocols.MP12.wordKeyGen`, `Cslib.Crypto.Protocols.MP12.wordEncrypt`,
  `Cslib.Crypto.Protocols.MP12.wordDecrypt`, `Cslib.Crypto.Protocols.MP12.wordTagPKE`:
  word-level MP12 tag-based bit encryption family.
* `Cslib.Crypto.Protocols.MP12.wordReduction`: uniform strict-PPT word-level `DecisionLWE`
  distinguisher built from any `WordSelTagAdversary`.

## Main results

* `Cslib.Crypto.Protocols.MP12.wordTagPKE_correct_valid`,
  `Cslib.Crypto.Protocols.MP12.word_cca2_correct_valid`: exact decryption correctness on valid tags
  for `wordTagPKE` and its CHK-transformed IND-CCA2 scheme.
* `Cslib.Crypto.Protocols.MP12.isEfficient_wordTagPKE`: uniform strict PPT / polynomial-time
  efficiency of `wordTagPKE`.
* `Cslib.Crypto.Protocols.MP12.isPPT_wordReduction`: uniform strict PPT certificate for
  `wordReduction` from `WordSelTagAdversary.IsPPT`.
* `Cslib.Crypto.Protocols.MP12.word_selTagAdvantage_le`: concrete word-level selective-tag weak CCA
  advantage bound via leftover hashing, dyadic interval smudging, and `wordReduction`.
* `Cslib.Crypto.Protocols.MP12.selTagCCA_of_decisionLWE`: intermediate step proving asymptotic
  `WordTagPKE.SelTagCCA` security under standard `DecisionLWE` for the Dual-Regev, Gaussian-free,
  single-bit variant (toward [MicciancioPeikert2012], Section 6.3, Theorem 6.3; tracked under
  `#5293`, `#13172`).
* `Cslib.Crypto.Protocols.MP12.indcca2_of_decisionLWE`: intermediate step proving asymptotic
  `Encryption.INDCCA2` security of the CHK-transformed word-level Dual-Regev, Gaussian-free,
  single-bit MP12 variant via `TagPKE.word_indcca2` (tracked under `#5293`, `#13172`).

## References

* [D. Micciancio, C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012], Sections 5, 6.1, and 6.3 (Lemma 6.2 on p. 35 and Theorem 6.3
  on p. 36, proof pp. 36–37 in IACR ePrint 2011/501).
* [E. Kiltz, *Chosen-Ciphertext Security from Tag-Based Encryption*][Kiltz2006], TCC 2006, LNCS
  3876, pp. 581–600; Section 3.2 (pp. 586–588) and Section 4.1, Theorem 1 (p. 591).
-/

public section

namespace Cslib.Crypto.Protocols.MP12

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.LWE.Trapdoor Cslib.Probability
  Cslib.BitString Polynomial Turing.MultiTapeTM Filter
open Cslib.Encoding (undelimit dropDelimited)
open scoped BigOperators NNReal ENNReal _root_.Matrix

/-! ### Bit-encoded polynomials, valid tags, and typed parameter family -/

/-- Monic polynomial over `ZMod 2` of degree `bits.length` with lower coefficients given by
`bits`: `X ^ bits.length + ∑ i < bits.length, bits[i] * X ^ i`. -/
@[expose] noncomputable def polyOfBits (bits : List Bool) : (ZMod 2)[X] :=
  X ^ bits.length +
    ∑ i ∈ Finset.range bits.length, C (if bits.getD i false then (1 : ZMod 2) else 0) * X ^ i

/-- A tag word is valid at dimension `n` iff it has exact length `n` and at least one `true` bit
(representing a nonzero vector in `Fin n → ZMod 2`). -/
@[expose] def isValidTagWord (n : ℕ) (tagWord : List Bool) : Bool :=
  tagWord.length == n && tagWord.any id

private def flLift (w : ℕ) (bits : List Bool) : List ℕ :=
  bits.map fun b => if b then 2 ^ w - 1 else 0

@[simp] private theorem length_flLift (w : ℕ) (bits : List Bool) :
    (flLift w bits).length = bits.length := by
  simp [flLift]

private theorem getD_flLift (w : ℕ) (bits : List Bool) (i : ℕ) :
    (flLift w bits).getD i 0 = if bits.getD i false then 2 ^ w - 1 else 0 := by
  by_cases hi : i < bits.length
  · simp [flLift, hi]
  · have hi' : ¬ i < (flLift w bits).length := by simpa [length_flLift] using hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
      List.getElem?_eq_none (Nat.le_of_not_lt hi')]

private theorem map_monicOf_flLift_mod2 {w : ℕ} (hw : 1 ≤ w) (bits : List Bool) :
    (GaloisRingArith.monicOf (flLift w bits)).map (Int.castRingHom (ZMod 2)) =
      polyOfBits bits := by
  rw [GaloisRingArith.map_monicOf, polyOfBits, length_flLift]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [getD_flLift]
  cases bits.getD i false
  · simp
  · have h2 : ((2 ^ w - 1 : ℕ) : ZMod 2) = 1 := by
      have hpos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      have h0 : ((2 ^ w : ℕ) : ZMod 2) = 0 := by
        have hdvd : 2 ∣ 2 ^ w := dvd_pow_self 2 (by omega)
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      have hadd : ((2 ^ w - 1 : ℕ) : ZMod 2) + ((1 : ℕ) : ZMod 2) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hpos, h0]
      have hneg := eq_neg_of_add_eq_zero_left hadd
      simpa using hneg
    simp [h2]

private theorem polyOfBits_natDegree (bits : List Bool) :
    (polyOfBits bits).natDegree = bits.length := by
  rw [← map_monicOf_flLift_mod2 (w := 1) le_rfl bits,
    (GaloisRingArith.monic_monicOf _).natDegree_map, GaloisRingArith.natDegree_monicOf,
    length_flLift]

private theorem polyOfBits_coeff_lt (bits : List Bool) {i : ℕ} (hi : i < bits.length) :
    (polyOfBits bits).coeff i = if bits.getD i false then 1 else 0 := by
  simp only [polyOfBits, coeff_add, coeff_X_pow, ite_eq_right (Nat.ne_of_lt hi), zero_add,
    finsetSum_coeff, coeff_C_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range, hi, ↓reduceIte]

private theorem one_le_of_margin {b1 mbar η w : ℕ} (h : 4 * (2 ^ b1 + mbar * η) < 2 ^ w) :
    1 ≤ w := by
  by_contra hw
  have hw0 : w = 0 := by omega
  have hpow : 1 ≤ 2 ^ b1 := Nat.one_le_two_pow
  rw [hw0] at h
  omega

private noncomputable def wordParams (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) : MP12Params (n κ) (mbar κ) (w κ) where
  f := polyOfBits (fCoeffs κ)
  Be := η κ
  B1 := 2 ^ b1 κ
  trapS := sampleBinaryTrapdoor (mbar κ) (n κ) (w κ)
  ebarS := OracleComp.replicateFin (mbar κ) (ProbComp.sampleCenteredBinomial (η κ))
  e0S := ProbComp.sampleCenteredBinomial (η κ)
  e1S := sampleDyadicBox (Fin (n κ) × Fin (w κ)) (b1 κ)

private theorem wordParams_valid {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool} {κ : ℕ}
    (hdeg : (fCoeffs κ).length = n κ)
    (hirr : Irreducible (polyOfBits (fCoeffs κ)))
    (hmargin : 4 * (2 ^ b1 κ + mbar κ * η κ) < 2 ^ w κ)
    (hmargin_e : 4 * η κ < 2 ^ w κ) :
    (wordParams n mbar w η b1 fCoeffs κ).Valid 1 where
  hw := one_le_of_margin hmargin
  irreducible := hirr
  natDegree := (polyOfBits_natDegree (fCoeffs κ)).trans hdeg
  trap_le _ hR := natAbs_le_one_of_mem_support_sampleBinaryTrapdoor hR
  ebar_le e he j := by
    simp only [wordParams, ProbComp.mem_support_replicateFin_iff,
      ProbComp.mem_support_sampleCenteredBinomial_iff] at he
    exact he j
  e0_le e he :=
    (ProbComp.mem_support_sampleCenteredBinomial_iff (η κ) e).mp he
  e1_le e he p :=
    natAbs_le_of_mem_support_sampleDyadicBox he p
  margin := by
    simpa only [wordParams, mul_one] using hmargin
  margin_e := hmargin_e

/-! ### Canonical binary serialization and total decoding -/

private def pkCols (n mbar w : ℕ) : ℕ :=
  1 + mbar + n * w

private def decodeTag (n : ℕ) (tagWord : List Bool) : Fin n → ZMod 2 :=
  fun i => if tagWord.getD i.val false then 1 else 0

private theorem decodeTag_ne_zero_of_isValidTagWord {n : ℕ} {tagWord : List Bool}
    (h : isValidTagWord n tagWord = true) : decodeTag n tagWord ≠ 0 := by
  simp only [isValidTagWord, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, id_eq] at h
  obtain ⟨hlen, b, hb, rfl⟩ := h
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hb
  intro h0
  have hval := congrFun h0 ⟨i, hlen ▸ hi⟩
  simp only [decodeTag, Pi.zero_apply, List.getD_eq_getElem _ _ hi, hget, ↓reduceIte] at hval
  exact one_ne_zero hval

private theorem decodeTag_inj_of_isValidTagWord {n : ℕ} {t₁ t₂ : List Bool}
    (h₁ : isValidTagWord n t₁ = true) (h₂ : isValidTagWord n t₂ = true)
    (heq : decodeTag n t₁ = decodeTag n t₂) : t₁ = t₂ := by
  simp only [isValidTagWord, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
  refine List.ext_getElem (h₁.1.trans h₂.1.symm) fun i hi₁ hi₂ => ?_
  have hval := congrFun heq ⟨i, h₁.1 ▸ hi₁⟩
  simp only [decodeTag, List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at hval
  cases ht₁ : t₁[i] <;> cases ht₂ : t₂[i] <;> simp [ht₁, ht₂] at hval ⊢

private theorem finProd_lt {n w : ℕ} (r : Fin n) (c : Fin w) : r.val * w + c.val < n * w :=
  calc r.val * w + c.val < r.val * w + w := Nat.add_lt_add_left c.isLt _
    _ = (r.val + 1) * w := by ring
    _ ≤ n * w := Nat.mul_le_mul_right w r.isLt

private theorem finProd_div {n w : ℕ} (r : Fin n) (c : Fin w) :
    (r.val * w + c.val) / w = r.val := by
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt c.isLt), Nat.div_eq_of_lt c.isLt, add_zero]

private theorem finProd_mod {n w : ℕ} (r : Fin n) (c : Fin w) :
    (r.val * w + c.val) % w = c.val := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]

private def packRow {n mbar w : ℕ} (head : ZMod (2 ^ w))
    (vec : Fin mbar ⊕ (Fin n × Fin w) → ZMod (2 ^ w)) : Fin (pkCols n mbar w) → ZMod (2 ^ w) :=
  fun k =>
    if hk0 : k.val = 0 then head
    else if hk1 : k.val - 1 < mbar then vec (Sum.inl ⟨k.val - 1, hk1⟩)
    else
      if hw : 0 < w then
        vec (Sum.inr (⟨(k.val - 1 - mbar) / w, (Nat.div_lt_iff_lt_mul hw).mpr (by
          have hk := k.isLt
          dsimp only [pkCols] at hk
          omega)⟩, ⟨(k.val - 1 - mbar) % w, Nat.mod_lt _ hw⟩))
      else 0

private def unpackRowVec {n mbar w : ℕ} (row : Fin (pkCols n mbar w) → ZMod (2 ^ w)) :
    Fin mbar ⊕ (Fin n × Fin w) → ZMod (2 ^ w)
  | Sum.inl j => row ⟨1 + j.val, by dsimp [pkCols]; omega⟩
  | Sum.inr p => row ⟨1 + mbar + p.1.val * w + p.2.val, by
      have := finProd_lt p.1 p.2
      dsimp [pkCols]
      omega⟩

private theorem unpackRowVec_packRow {n mbar w : ℕ} (head : ZMod (2 ^ w))
    (vec : Fin mbar ⊕ (Fin n × Fin w) → ZMod (2 ^ w)) :
    unpackRowVec (packRow head vec) = vec := by
  funext k
  rcases k with j | ⟨r, c⟩
  · simp [unpackRowVec, packRow]
  · simp only [unpackRowVec, packRow, show ¬ (1 + mbar + r.val * w + c.val = 0) by omega,
      show ¬ (1 + mbar + r.val * w + c.val - 1 < mbar) by omega, Nat.zero_lt_of_lt c.isLt,
      ↓reduceDIte, show 1 + mbar + r.val * w + c.val - 1 - mbar = r.val * w + c.val by omega,
      finProd_div, finProd_mod]

private def pkToMatrix {n mbar w : ℕ} (pk : PublicKey n mbar w) :
    _root_.Matrix (Fin n) (Fin (pkCols n mbar w)) (ZMod (2 ^ w)) :=
  fun i => packRow (pk.uvec i) (pk.A i)

private def serializePublicKey {n mbar w : ℕ} (pk : PublicKey n mbar w) : List Bool :=
  Cslib.Matrix.toBinary (pkToMatrix pk)

private def decodePublicKey (n mbar w : ℕ) (word : List Bool) : PublicKey n mbar w :=
  let M := Cslib.Matrix.ofBinary n (pkCols n mbar w) w word
  { A := fun i => unpackRowVec (M i)
    uvec := fun i => M i ⟨0, by dsimp [pkCols]; omega⟩ }

private theorem decodePublicKey_serializePublicKey {n mbar w : ℕ} (pk : PublicKey n mbar w) :
    decodePublicKey n mbar w (serializePublicKey pk) = pk := by
  rcases pk with ⟨A, uvec⟩
  dsimp only [decodePublicKey, serializePublicKey]
  rw [Cslib.Matrix.ofBinary_toBinary]
  congr 1
  exact funext fun i => unpackRowVec_packRow (uvec i) (A i)

private def ctToRow {n mbar w : ℕ} (ct : CtBody n mbar w) :
    _root_.Matrix (Fin 1) (Fin (pkCols n mbar w)) (ZMod (2 ^ w)) :=
  fun _ => packRow ct.payload ct.vec

private def serializeCtBody {n mbar w : ℕ} (ct : CtBody n mbar w) : List Bool :=
  Cslib.Matrix.toBinary (ctToRow ct)

private def decodeCtBody (n mbar w : ℕ) (word : List Bool) : CtBody n mbar w :=
  let row := Cslib.Matrix.ofBinary 1 (pkCols n mbar w) w word 0
  { vec := unpackRowVec row
    payload := row ⟨0, by dsimp [pkCols]; omega⟩ }

private theorem decodeCtBody_serializeCtBody {n mbar w : ℕ} (ct : CtBody n mbar w) :
    decodeCtBody n mbar w (serializeCtBody ct) = ct := by
  rcases ct with ⟨vec, payload⟩
  dsimp only [decodeCtBody, serializeCtBody]
  rw [Cslib.Matrix.ofBinary_toBinary]
  exact CtBody.ext (unpackRowVec_packRow payload vec) (by simp [ctToRow, packRow])

private theorem length_serializeCtBody {n mbar w : ℕ} (ct : CtBody n mbar w) :
    (serializeCtBody ct).length = pkCols n mbar w * w := by
  dsimp only [serializeCtBody]
  rw [Cslib.Matrix.length_toBinary, Nat.one_mul]

private def decodeTrapdoor (mbar n w : ℕ) (rWord : List Bool) :
    _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ :=
  fun j p => ((rWord.getD (j.val * (n * w) + p.1.val * w + p.2.val) false).toNat : ℤ)

private theorem trapdoorIdx_lt {mbar n w : ℕ} (j : Fin mbar) (r : Fin n) (c : Fin w) :
    j.val * (n * w) + r.val * w + c.val < mbar * (n * w) := by
  have hrem := finProd_lt r c
  calc j.val * (n * w) + r.val * w + c.val < j.val * (n * w) + n * w := by omega
    _ = (j.val + 1) * (n * w) := by ring
    _ ≤ mbar * (n * w) := Nat.mul_le_mul_right (n * w) j.isLt

private def trapdoorBoolToFun {mbar n w : ℕ}
    (M : _root_.Matrix (Fin mbar) (Fin n × Fin w) Bool) (idx : Fin (mbar * (n * w))) : Bool :=
  if hw : 0 < w then
    if hn : 0 < n then
      let j : Fin mbar := ⟨idx.val / (n * w),
        (Nat.div_lt_iff_lt_mul (Nat.mul_pos hn hw)).mpr idx.isLt⟩
      let rem := idx.val % (n * w)
      let r : Fin n := ⟨rem / w,
        (Nat.div_lt_iff_lt_mul hw).mpr (Nat.mod_lt _ (Nat.mul_pos hn hw))⟩
      let c : Fin w := ⟨rem % w, Nat.mod_lt _ hw⟩
      M j (r, c)
    else false
  else false

private def trapdoorBoolInvFun {mbar n w : ℕ} (f : Fin (mbar * (n * w)) → Bool) :
    _root_.Matrix (Fin mbar) (Fin n × Fin w) Bool :=
  fun j p => f ⟨j.val * (n * w) + p.1.val * w + p.2.val, trapdoorIdx_lt j p.1 p.2⟩

private theorem trapdoorBoolToFun_idx {mbar n w : ℕ}
    (M : _root_.Matrix (Fin mbar) (Fin n × Fin w) Bool) (j : Fin mbar) (r : Fin n) (c : Fin w) :
    trapdoorBoolToFun M ⟨j.val * (n * w) + r.val * w + c.val, trapdoorIdx_lt j r c⟩ =
      M j (r, c) := by
  have hw : 0 < w := Nat.zero_lt_of_lt c.isLt
  have hn : 0 < n := Nat.zero_lt_of_lt r.isLt
  simp only [trapdoorBoolToFun, hw, hn, ↓reduceDIte, Nat.add_assoc,
    finProd_div j ⟨r.val * w + c.val, finProd_lt r c⟩,
    finProd_mod j ⟨r.val * w + c.val, finProd_lt r c⟩, finProd_div r c, finProd_mod r c]

private theorem trapdoorBool_right_inv {mbar n w : ℕ} (f : Fin (mbar * (n * w)) → Bool) :
    trapdoorBoolToFun (trapdoorBoolInvFun f) = f := by
  funext idx
  have hnw : 0 < n * w := by
    by_contra h
    have h0 : n * w = 0 := by omega
    exact Nat.not_lt_zero idx.val (by simpa [h0] using idx.isLt)
  have hn : 0 < n := Nat.pos_of_mul_pos_right hnw
  have hw : 0 < w := Nat.pos_of_mul_pos_left hnw
  simp only [trapdoorBoolToFun, trapdoorBoolInvFun, hw, hn, ↓reduceDIte]
  congr 1
  apply Fin.ext
  dsimp only
  rw [Nat.add_assoc, Nat.div_add_mod' (idx.val % (n * w)) w, Nat.div_add_mod' idx.val (n * w)]

private def serializeTrapdoorBool {mbar n w : ℕ}
    (M : _root_.Matrix (Fin mbar) (Fin n × Fin w) Bool) : List Bool :=
  List.ofFn (trapdoorBoolToFun M)

private theorem decodeTrapdoor_serializeTrapdoorBool {mbar n w : ℕ}
    (M : _root_.Matrix (Fin mbar) (Fin n × Fin w) Bool) :
    decodeTrapdoor mbar n w (serializeTrapdoorBool M) = M.map fun b => (b.toNat : ℤ) := by
  ext j ⟨r, c⟩
  let idx : Fin (mbar * (n * w)) := ⟨j.val * (n * w) + r.val * w + c.val, trapdoorIdx_lt j r c⟩
  change (((serializeTrapdoorBool M).getD idx.val false).toNat : ℤ) = _
  rw [serializeTrapdoorBool, List.getD_ofFn]
  exact congrArg (fun b : Bool => (b.toNat : ℤ)) (trapdoorBoolToFun_idx M j r c)

private def trapdoorBoolEquiv (mbar n w : ℕ) :
    _root_.Matrix (Fin mbar) (Fin n × Fin w) Bool ≃ (Fin (mbar * (n * w)) → Bool) where
  toFun := trapdoorBoolToFun
  invFun := trapdoorBoolInvFun
  left_inv M := funext fun j => funext fun ⟨r, c⟩ => trapdoorBoolToFun_idx M j r c
  right_inv := trapdoorBool_right_inv

private theorem eval_sampleList_trapdoor (mbar n w : ℕ) :
    ProbComp.eval (BitString.sampleList (mbar * (n * w))) =
      (PMF.uniformOfFintype (_root_.Matrix (Fin mbar) (Fin n × Fin w) Bool)).map
        serializeTrapdoorBool := by
  rw [BitString.eval_sampleList, BitString.uniformList]
  relabel_uniform ← (trapdoorBoolEquiv mbar n w)

/-! ### Galois-ring computation of `frdMatrix` and its inverse -/

private def tagBitsToNat (n : ℕ) (tagWord : List Bool) : List ℕ :=
  (List.range n).map fun i => if tagWord.getD i false then 1 else 0

private def basisVec (n j : ℕ) : List ℕ :=
  (List.range n).map fun i => if i == j then 1 else 0

private def frdCols (w : ℕ) (fl c : List ℕ) : List (List ℕ) :=
  (List.range fl.length).map fun j => GaloisRingArith.mul w fl c (basisVec fl.length j)

private def frdEntry (cols : List (List ℕ)) (i j : ℕ) : ℕ :=
  (cols.getD j []).getD i 0

private def frdMatrixOfCols (w n : ℕ) (cols : List (List ℕ)) :
    _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w)) :=
  fun i j => (frdEntry cols i.val j.val : ZMod (2 ^ w))

private theorem val_basisVec (w : ℕ) (fl : List ℕ) {j : ℕ} (hj : j < fl.length) :
    GaloisRingArith.val w fl (basisVec fl.length j) = AdjoinRoot.root _ ^ j := by
  simp only [GaloisRingArith.val, GaloisRingArith.modVal, basisVec]
  rw [Finset.sum_eq_single j]
  · rw [List.getD_eq_getElem _ _ (by simp [hj])]
    simp
  · intro i hi hij
    have hilt : i < fl.length := Finset.mem_range.mp hi
    rw [List.getD_eq_getElem _ _ (by simp [hilt])]
    simp [hij]
  · intro h
    exact (h (Finset.mem_range.mpr hj)).elim

private theorem nontrivial_zmod_two_pow {w : ℕ} (hw : 1 ≤ w) : Nontrivial (ZMod (2 ^ w)) :=
  ZMod.nontrivial_iff.mpr (by
    have : 2 ≤ 2 ^ w := Nat.le_self_pow (by omega) 2
    omega)

private noncomputable def galoisLeftMulAlgHom (w : ℕ) (fl : List ℕ) (hw : 1 ≤ w) :
    GaloisRingArith.Ring w fl →ₐ[ZMod (2 ^ w)]
      _root_.Matrix (Fin fl.length) (Fin fl.length) (ZMod (2 ^ w)) :=
  haveI : Nontrivial (ZMod (2 ^ w)) := nontrivial_zmod_two_pow hw
  let hF : ((GaloisRingArith.monicOf fl).map (Int.castRingHom (ZMod (2 ^ w)))).Monic :=
    (GaloisRingArith.monic_monicOf fl).map _
  let hdim : (AdjoinRoot.powerBasis' hF).dim = fl.length := by
    rw [AdjoinRoot.powerBasis'_dim, (GaloisRingArith.monic_monicOf fl).natDegree_map,
      GaloisRingArith.natDegree_monicOf]
  (Matrix.reindexAlgEquiv (ZMod (2 ^ w)) (ZMod (2 ^ w)) (finCongr hdim)).toAlgHom.comp
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hF).basis)

private theorem frdMatrixOfCols_eq_galoisLeftMul {w : ℕ} (hw : 1 ≤ w) (fl c : List ℕ) :
    frdMatrixOfCols w fl.length (frdCols w fl c) =
      galoisLeftMulAlgHom w fl hw (GaloisRingArith.val w fl c) := by
  have : Nontrivial (ZMod (2 ^ w)) := nontrivial_zmod_two_pow hw
  let hF : ((GaloisRingArith.monicOf fl).map (Int.castRingHom (ZMod (2 ^ w)))).Monic :=
    (GaloisRingArith.monic_monicOf fl).map _
  let hdim : (AdjoinRoot.powerBasis' hF).dim = fl.length := by
    rw [AdjoinRoot.powerBasis'_dim, (GaloisRingArith.monic_monicOf fl).natDegree_map,
      GaloisRingArith.natDegree_monicOf]
  ext i j
  dsimp only [frdMatrixOfCols, frdEntry, frdCols, galoisLeftMulAlgHom]
  have hcol : ((List.range fl.length).map fun j =>
      GaloisRingArith.mul w fl c (basisVec fl.length j)).getD j.val [] =
      GaloisRingArith.mul w fl c (basisVec fl.length j.val) := by
    rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range]
  rw [hcol]
  have hcoeff := GaloisRingArith.coeff_modByMonicHom_modVal (n := 2 ^ w) (fl := fl)
    (GaloisRingArith.mul w fl c (basisVec fl.length j.val)) i.val
  simp only [i.isLt, ↓reduceIte] at hcoeff
  rw [← hcoeff]
  change (AdjoinRoot.modByMonicHom hF (GaloisRingArith.val w fl
    (GaloisRingArith.mul w fl c (basisVec fl.length j.val)))).coeff i.val = _
  rw [GaloisRingArith.val_mul, val_basisVec w fl j.isLt]
  let i' : Fin (AdjoinRoot.powerBasis' hF).dim := finCongr hdim.symm i
  let j' : Fin (AdjoinRoot.powerBasis' hF).dim := finCongr hdim.symm j
  have hlm := Algebra.leftMulMatrix_eq_repr_mul (AdjoinRoot.powerBasis' hF).basis
    (GaloisRingArith.val w fl c) i' j'
  have hbj : (AdjoinRoot.powerBasis' hF).basis j' = AdjoinRoot.root _ ^ j.val := by
    rw [(AdjoinRoot.powerBasis' hF).basis_eq_pow, AdjoinRoot.powerBasis'_gen]
    rfl
  change _ = Matrix.reindex (finCongr hdim) (finCongr hdim)
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hF).basis (GaloisRingArith.val w fl c)) i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (by rw [← hbj]; rfl : _ = ((AdjoinRoot.powerBasis' hF).basis.repr
    (GaloisRingArith.val w fl c * (AdjoinRoot.powerBasis' hF).basis j')) i').trans hlm.symm

private theorem neg_flLift_cast {w : ℕ} (bits : List Bool) {k : ℕ}
    (hk : k < bits.length) :
    -(((flLift w bits).getD k 0 : ℕ) : ZMod (2 ^ w)) =
      (((polyOfBits bits).coeff k).val : ZMod (2 ^ w)) := by
  rw [polyOfBits_coeff_lt bits hk, getD_flLift]
  cases bits.getD k false
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, neg_zero, ZMod.val_zero]
  · have hpos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have hsub : ((2 ^ w - 1 : ℕ) : ZMod (2 ^ w)) = -1 := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_one (R := ZMod (2 ^ w)), ← Nat.cast_add, Nat.sub_add_cancel hpos,
        ZMod.natCast_self]
    simp only [↓reduceIte, hsub, neg_neg, ZMod.val_one, Nat.cast_one]

private theorem galoisLeftMul_root_flLift {w : ℕ} (hw : 1 ≤ w) (bits : List Bool) :
    galoisLeftMulAlgHom w (flLift w bits) hw (AdjoinRoot.root _) =
      _root_.Matrix.of fun r c : Fin (flLift w bits).length =>
        if c.val + 1 = (flLift w bits).length then
          (((polyOfBits bits).coeff r.val).val : ZMod (2 ^ w))
        else if r.val = c.val + 1 then 1 else 0 := by
  have : Nontrivial (ZMod (2 ^ w)) := nontrivial_zmod_two_pow hw
  set fl := flLift w bits
  let hF : ((GaloisRingArith.monicOf fl).map (Int.castRingHom (ZMod (2 ^ w)))).Monic :=
    (GaloisRingArith.monic_monicOf fl).map _
  have hdim : (AdjoinRoot.powerBasis' hF).dim = fl.length := by
    rw [AdjoinRoot.powerBasis'_dim, (GaloisRingArith.monic_monicOf fl).natDegree_map,
      GaloisRingArith.natDegree_monicOf]
  ext r c
  change _root_.Matrix.reindex (finCongr hdim) (finCongr hdim)
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hF).basis (AdjoinRoot.root _)) r c = _
  rw [leftMulMatrix_adjoinRoot_root hF, _root_.Matrix.reindex_apply, _root_.Matrix.submatrix_apply,
    _root_.Matrix.of_apply, _root_.Matrix.of_apply]
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast, hdim]
  split_ifs with hlast
  · rw [GaloisRingArith.map_monicOf, coeff_add, coeff_X_pow,
      ite_eq_right (Nat.ne_of_lt r.isLt), zero_add, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_range, r.isLt, ↓reduceIte]
    exact neg_flLift_cast bits (by simpa only [fl, length_flLift] using r.isLt)
  · rfl
  · rfl

private theorem frdMatrixOfCols_tagBits {w n : ℕ} (hw : 1 ≤ w) {bits : List Bool}
    (hdeg : bits.length = n) (tagWord : List Bool) :
    frdMatrixOfCols w n (frdCols w (flLift w bits) (tagBitsToNat n tagWord)) =
      frdMatrix w (polyOfBits bits) (decodeTag n tagWord) := by
  subst hdeg
  have hlen : (flLift w bits).length = bits.length := length_flLift w bits
  rw [← hlen, frdMatrixOfCols_eq_galoisLeftMul hw, GaloisRingArith.val, GaloisRingArith.modVal,
    map_sum, frdMatrix_eq_sum_pow ((polyOfBits_natDegree bits).trans hlen.symm),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_natCast, galoisLeftMul_root_flLift hw bits]
  have htag : ((tagBitsToNat (flLift w bits).length tagWord).getD i.val 0 : ZMod (2 ^ w)) =
      ((decodeTag (flLift w bits).length tagWord i).val : ZMod (2 ^ w)) := by
    rw [tagBitsToNat, List.getD_eq_getElem _ _ (by simpa only [List.length_map, List.length_range]
      using i.isLt), List.getElem_map, List.getElem_range, decodeTag]
    cases tagWord.getD i.val false
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, ZMod.val_zero]
    · simp only [↓reduceIte, Nat.cast_one, ZMod.val_one]
  have hnat : (((tagBitsToNat (flLift w bits).length tagWord).getD i.val 0 : ℕ) :
        _root_.Matrix (Fin (flLift w bits).length) (Fin (flLift w bits).length) (ZMod (2 ^ w))) =
      (((tagBitsToNat (flLift w bits).length tagWord).getD i.val 0 : ZMod (2 ^ w)) •
        (1 : _root_.Matrix (Fin (flLift w bits).length) (Fin (flLift w bits).length)
          (ZMod (2 ^ w)))) := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
  rw [hnat, smul_mul_assoc, one_mul, htag]

private theorem frdMatrixOfCols_inv {w n : ℕ} (hw : 1 ≤ w) {bits : List Bool}
    (hdeg : bits.length = n) (hirr : Irreducible (polyOfBits bits)) (cH : List ℕ)
    (hunit : IsUnit (frdMatrixOfCols w n (frdCols w (flLift w bits) cH))) :
    frdMatrixOfCols w n (frdCols w (flLift w bits) (GaloisRingArith.inv w (flLift w bits) cH)) =
      (frdMatrixOfCols w n (frdCols w (flLift w bits) cH))⁻¹ := by
  subst hdeg
  have hlen : (flLift w bits).length = bits.length := length_flLift w bits
  rw [← hlen, frdMatrixOfCols_eq_galoisLeftMul hw] at hunit ⊢
  rw [frdMatrixOfCols_eq_galoisLeftMul hw]
  have : NeZero w := ⟨by omega⟩
  have hirr' : Irreducible ((GaloisRingArith.monicOf (flLift w bits)).map
      (Int.castRingHom (ZMod 2))) := by rwa [map_monicOf_flLift_mod2 hw bits]
  have hxunit : IsUnit (GaloisRingArith.val w (flLift w bits) cH) := by
    rw [GaloisRing.isUnit_iff (GaloisRingArith.monic_monicOf _) hirr']
    intro hres0
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
      (GaloisRing.ker_residue (p := 2) (n := w) (GaloisRingArith.monic_monicOf _) ▸
        RingHom.mem_ker.mpr hres0)
    have hpow : (galoisLeftMulAlgHom w (flLift w bits) hw
        (GaloisRingArith.val w (flLift w bits) cH)) ^ w = 0 := by
      rw [← map_pow, hq, mul_pow, map_mul, map_pow, map_natCast, ← Nat.cast_pow,
        ← map_natCast (algebraMap (ZMod (2 ^ w)) _), ZMod.natCast_self, map_zero, zero_mul]
    have : Nontrivial (ZMod (2 ^ w)) := nontrivial_zmod_two_pow hw
    have : Nonempty (Fin (flLift w bits).length) := ⟨⟨0, by
      rw [hlen, ← polyOfBits_natDegree bits]
      exact natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hirr)⟩⟩
    exact not_isUnit_zero (hpow ▸ hunit.pow w)
  exact (Matrix.inv_eq_right_inv (by
    rw [← map_mul, GaloisRingArith.val_mul_inv_of_isUnit hirr' hxunit, map_one])).symm

private theorem frdMatrixOfCols_add {w n : ℕ} (hw : 1 ≤ w) {fl : List ℕ} (hlen : fl.length = n)
    (c d : List ℕ) :
    frdMatrixOfCols w n (frdCols w fl (GaloisRingArith.add w fl c d)) =
      frdMatrixOfCols w n (frdCols w fl c) + frdMatrixOfCols w n (frdCols w fl d) := by
  subst hlen
  simp only [frdMatrixOfCols_eq_galoisLeftMul hw, GaloisRingArith.val_add, map_add]

private theorem frdMatrixOfCols_neg {w n : ℕ} (hw : 1 ≤ w) {fl : List ℕ} (hlen : fl.length = n)
    (c : List ℕ) :
    frdMatrixOfCols w n (frdCols w fl (GaloisRingArith.neg w fl c)) =
      -frdMatrixOfCols w n (frdCols w fl c) := by
  subst hlen
  simp only [frdMatrixOfCols_eq_galoisLeftMul hw, GaloisRingArith.val_neg, map_neg]

private theorem frdMatrixOfCols_zero {w n : ℕ} (hw : 1 ≤ w) {fl : List ℕ} (hlen : fl.length = n) :
    frdMatrixOfCols w n (frdCols w fl (GaloisRingArith.zero fl)) = 0 := by
  subst hlen
  simp only [frdMatrixOfCols_eq_galoisLeftMul hw, GaloisRingArith.val_zero, map_zero]

private theorem frdMatrixOfCols_nil (w n : ℕ) :
    frdMatrixOfCols w n [] = 0 := by
  ext i j
  simp [frdMatrixOfCols, frdEntry]

/-! ### Modular word helpers and gadget inversion -/

private def modSub (w a b : ℕ) : ℕ :=
  (a % 2 ^ w + (2 ^ w - b % 2 ^ w)) % 2 ^ w

private theorem modSub_lt (w a b : ℕ) : modSub w a b < 2 ^ w :=
  Nat.mod_lt _ (Nat.two_pow_pos w)

private theorem natCast_modSub (w a b : ℕ) :
    (modSub w a b : ZMod (2 ^ w)) = (a : ZMod (2 ^ w)) - (b : ZMod (2 ^ w)) := by
  have hle : b % 2 ^ w ≤ 2 ^ w := (Nat.mod_lt b (Nat.two_pow_pos w)).le
  simp only [modSub, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self]
  ring

private theorem modSub_eq_val (w a b : ℕ) :
    modSub w a b = ((a : ZMod (2 ^ w)) - (b : ZMod (2 ^ w))).val := by
  rw [← natCast_modSub, ZMod.val_natCast, Nat.mod_eq_of_lt (modSub_lt w a b)]

private def signedMod (w : ℕ) (z : ℤ) : ℕ :=
  (z % (2 ^ w : ℤ)).toNat

private theorem natCast_signedMod (w : ℕ) (z : ℤ) :
    (signedMod w z : ZMod (2 ^ w)) = (z : ZMod (2 ^ w)) := by
  have h : signedMod w z = (z : ZMod (2 ^ w)).val := by
    unfold signedMod
    have hval := congrArg Int.toNat (ZMod.val_intCast (n := 2 ^ w) z)
    simpa only [Int.toNat_natCast, Nat.cast_pow, Nat.cast_ofNat] using hval.symm
  rw [h, ZMod.natCast_zmod_val]

private def isShortResidue (w B v : ℕ) : Bool :=
  decide (v ≤ B ∨ 2 ^ w - v ≤ B)

private theorem isShortResidue_iff (w B : ℕ) (x : ZMod (2 ^ w)) :
    isShortResidue w B x.val = true ↔ x.valMinAbs.natAbs ≤ B := by
  simp only [isShortResidue, decide_eq_true_eq]
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have : Subsingleton (ZMod (2 ^ 0)) := inferInstanceAs (Subsingleton (ZMod 1))
    have hx0 : x = 0 := Subsingleton.elim _ _
    subst hx0
    simp
  · have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    have hlt : x.val < 2 ^ w := ZMod.val_lt x
    have hhalf : 2 * (2 ^ w / 2) = 2 ^ w := by
      have : 2 ∣ 2 ^ w := dvd_pow_self 2 (by omega)
      exact Nat.mul_div_cancel' this
    rw [ZMod.valMinAbs_def_pos]
    split_ifs with hle
    · rw [Int.natAbs_natCast]
      omega
    · have hna : ((x.val : ℤ) - (2 ^ w : ℕ)).natAbs = 2 ^ w - x.val := by omega
      rw [hna]
      omega

private def invertScalarStep (w : ℕ) (bBlock : List ℕ) (acc l : ℕ) : ℕ :=
  let idx := w - 1 - l
  let res := modSub w (bBlock.getD idx 0) (2 ^ idx * acc)
  acc + (LWE.decodeResidue w res).toNat * 2 ^ l

private def invertScalarWord (w : ℕ) (bBlock : List ℕ) : ℕ :=
  (List.range w).foldl (invertScalarStep w bBlock) 0

private theorem foldl_invertScalarStep_eq (w : ℕ) (bBlock : List ℕ) :
    ∀ l ≤ w,
      (List.range l).foldl (invertScalarStep w bBlock) 0 =
        invertScalarAux w (fun j : Fin w => (bBlock.getD j.val 0 : ZMod (2 ^ w))) l := by
  intro l
  induction l with
  | zero =>
    intro _
    rfl
  | succ l ih =>
    intro hl
    have hlt : l < w := Nat.lt_of_succ_le hl
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih hlt.le]
    simp only [invertScalarStep, invertScalarAux, hlt, ↓reduceDIte]
    have hres : modSub w (bBlock.getD (w - 1 - l) 0)
        (2 ^ (w - 1 - l) * invertScalarAux w
          (fun j : Fin w => (bBlock.getD j.val 0 : ZMod (2 ^ w))) l) =
        ((bBlock.getD (w - 1 - l) 0 : ZMod (2 ^ w)) -
          2 ^ (w - 1 - l) *
            (invertScalarAux w (fun j : Fin w => (bBlock.getD j.val 0 : ZMod (2 ^ w))) l :
              ZMod (2 ^ w))).val := by
      rw [modSub_eq_val]
      push_cast
      rfl
    rw [hres]
    rfl

private theorem foldl_invertScalarStep_lt (w : ℕ) (bBlock : List ℕ) (l : ℕ) :
    (List.range l).foldl (invertScalarStep w bBlock) 0 < 2 ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, invertScalarStep]
    have hbit : (LWE.decodeResidue w (modSub w (bBlock.getD (w - 1 - l) 0)
        (2 ^ (w - 1 - l) * (List.range l).foldl (invertScalarStep w bBlock) 0))).toNat ≤ 1 :=
      Bool.toNat_le _
    rw [pow_succ, mul_two]
    nlinarith

private theorem invertScalarWord_eq (w : ℕ) (bBlock : List ℕ) :
    (invertScalarWord w bBlock : ZMod (2 ^ w)) =
      invertScalar w (fun j : Fin w => (bBlock.getD j.val 0 : ZMod (2 ^ w))) := by
  rw [invertScalarWord, foldl_invertScalarStep_eq w bBlock w le_rfl, invertScalar]

/-! ### Shared word-level public-key builder, key generation, encryption, and decryption -/

private theorem natCast_sum_trapdoorMask {mbar n w : ℕ} (rWord : List Bool)
    (r : Fin n) (c : Fin w) (val : ℕ → ℕ) (g : Fin mbar → ZMod (2 ^ w))
    (hg : ∀ j : Fin mbar, (val j.val : ZMod (2 ^ w)) = g j) :
    ((((List.range mbar).map fun j =>
        if rWord.getD (j * (n * w) + (r.val * w + c.val)) false then val j else 0).sum : ℕ) :
        ZMod (2 ^ w)) =
      ∑ j : Fin mbar, g j * ((decodeTrapdoor mbar n w rWord).map Int.cast) j (r, c) := by
  simp only [List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [_root_.Matrix.map_apply, decodeTrapdoor, Nat.add_assoc]
  cases rWord.getD (j.val * (n * w) + (r.val * w + c.val)) false <;> simp [hg j]

private theorem flatMap_lowBits_eq_toBinary_row {cols w : ℕ} (f : ℕ → ℕ)
    (row : Fin cols → ZMod (2 ^ w))
    (hf : ∀ k : Fin cols, (f k.val : ZMod (2 ^ w)) = row k) :
    ((List.range cols).flatMap fun k => lowBits w (f k)) =
      Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => row) := by
  conv_rhs => rw [Cslib.Matrix.toBinary_eq]
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.flatMap_def, List.map_range_eq_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun k => ?_))
  rw [lowBits_eq_ofFn_val, hf k]
  rfl

private theorem flatMap_lowBits_eq_toBinary {rows cols w : ℕ} (f : ℕ → ℕ → ℕ)
    (M : _root_.Matrix (Fin rows) (Fin cols) (ZMod (2 ^ w)))
    (hf : ∀ i : Fin rows, ∀ k : Fin cols, (f i.val k.val : ZMod (2 ^ w)) = M i k) :
    ((List.range rows).flatMap fun i => (List.range cols).flatMap fun k => lowBits w (f i k)) =
      Cslib.Matrix.toBinary M := by
  conv_rhs => rw [Cslib.Matrix.toBinary_eq]
  simp only [List.flatMap_def, List.map_range_eq_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i =>
    congrArg List.flatten (congrArg List.ofFn (funext fun k => ?_))))
  rw [lowBits_eq_ofFn_val, hf i k]

private def pkEntryWord (n mbar w : ℕ) (h0Cols : List (List ℕ))
    (uvecWord aBarWord rWord : List Bool) (i k : ℕ) : ℕ :=
  if k = 0 then Cslib.Matrix.binaryEntry n w uvecWord 0 i
  else if k - 1 < mbar then Cslib.Matrix.binaryEntry mbar w aBarWord i (k - 1)
  else
    let off := k - 1 - mbar
    let r := off / w
    let c := off % w
    let hTerm := 2 ^ c * frdEntry h0Cols i r
    let arSum := ((List.range mbar).map fun j =>
      if rWord.getD (j * (n * w) + (r * w + c)) false then
        Cslib.Matrix.binaryEntry mbar w aBarWord i j
      else 0).sum
    modSub w hTerm arSum

private def pkBuildWord (n mbar w : ℕ) (h0Cols : List (List ℕ))
    (uvecWord aBarWord rWord : List Bool) : List Bool :=
  (List.range n).flatMap fun i =>
    (List.range (pkCols n mbar w)).flatMap fun k =>
      lowBits w (pkEntryWord n mbar w h0Cols uvecWord aBarWord rWord i k)

private theorem pkEntryWord_eq {n mbar w : ℕ} (h0Cols : List (List ℕ))
    (uvec : Fin n → ZMod (2 ^ w))
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))) (rWord : List Bool)
    (i : Fin n) (k : Fin (pkCols n mbar w)) :
    (pkEntryWord n mbar w h0Cols (Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => uvec))
        (Cslib.Matrix.toBinary Abar) rWord i.val k.val : ZMod (2 ^ w)) =
      pkToMatrix ⟨taggedMatrix w Abar (decodeTrapdoor mbar n w rWord)
        (frdMatrixOfCols w n h0Cols), uvec⟩ i k := by
  unfold pkEntryWord pkToMatrix packRow
  split_ifs with hk0 hk1 hw
  · simpa only [Fin.val_zero, _root_.Matrix.of_apply] using
      Cslib.Matrix.binaryEntry_toBinary (_root_.Matrix.of fun _ : Fin 1 => uvec) 0 i
  · exact Cslib.Matrix.binaryEntry_toBinary Abar i ⟨k.val - 1, hk1⟩
  · have hoff_lt : k.val - 1 - mbar < n * w := by
      have hk := k.isLt
      dsimp only [pkCols] at hk
      omega
    let r : Fin n := ⟨(k.val - 1 - mbar) / w, (Nat.div_lt_iff_lt_mul hw).mpr hoff_lt⟩
    let c : Fin w := ⟨(k.val - 1 - mbar) % w, Nat.mod_lt _ hw⟩
    rw [natCast_modSub]
    simp only [taggedMatrix, _root_.Matrix.fromCols_apply_inr, taggedRightBlock,
      _root_.Matrix.sub_apply, _root_.Matrix.mul_apply, gadgetMatrix_apply, mul_ite, mul_zero,
      Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    · rw [mul_comm, frdMatrixOfCols]
    · exact natCast_sum_trapdoorMask rWord r c _ (Abar i) (Cslib.Matrix.binaryEntry_toBinary Abar i)
  · have hw0 : w = 0 := by omega
    subst hw0
    have : Subsingleton (ZMod (2 ^ 0)) := inferInstanceAs (Subsingleton (ZMod 1))
    exact Subsingleton.elim _ _

private theorem pkBuildWord_eq {n mbar w : ℕ} (h0Cols : List (List ℕ))
    (uvec : Fin n → ZMod (2 ^ w))
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))) (rWord : List Bool) :
    pkBuildWord n mbar w h0Cols (Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => uvec))
        (Cslib.Matrix.toBinary Abar) rWord =
      serializePublicKey ⟨taggedMatrix w Abar (decodeTrapdoor mbar n w rWord)
        (frdMatrixOfCols w n h0Cols), uvec⟩ :=
  flatMap_lowBits_eq_toBinary _ _ (pkEntryWord_eq h0Cols uvec Abar rWord)

/-- Word-level MP12 key generation: samples uniform `Abar`, uniform binary trapdoor `R`, and
uniform `uvec`, and outputs `(serializePublicKey ⟨[Abar | -Abar R], uvec⟩, rWord)`. -/
noncomputable def wordKeyGen (n mbar w : ℕ → ℕ) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let aBarWord ← BitString.sampleList (n κ * mbar κ * w κ)
  let rWord ← BitString.sampleList (mbar κ * (n κ * w κ))
  let uvecWord ← BitString.sampleList (n κ * w κ)
  return (pkBuildWord (n κ) (mbar κ) (w κ) [] uvecWord aBarWord rWord, rWord)

private theorem eval_sampleList_matrix (rows cols w : ℕ) :
    ProbComp.eval (BitString.sampleList (rows * cols * w)) =
      (PMF.uniformOfFintype (_root_.Matrix (Fin rows) (Fin cols) (ZMod (2 ^ w)))).map
        Cslib.Matrix.toBinary := by
  rw [BitString.eval_sampleList, LWE.map_toBinary_matrix_uniform]

private theorem eval_sampleList_vec (n w : ℕ) :
    ProbComp.eval (BitString.sampleList (n * w)) =
      (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map
        (fun v => Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => v)) := by
  have h := eval_sampleList_matrix 1 n w
  rw [Nat.one_mul] at h
  rw [h]
  relabel_uniform ← ((Equiv.funUnique (Fin 1) (Fin n → ZMod (2 ^ w))).symm.trans _root_.Matrix.of)

/-- Encryption coins for word-level MP12 encryption. -/
private structure EncCoins where
  sWord : List Bool
  ebar : List ℤ
  e1Raw : List ℕ
  e0 : ℤ

private enc_structure encEncCoins : EncCoins where
  sWord : encBits,
  ebar : (encList encIntBin),
  e1Raw : (encList encNat),
  e0 : encIntBin

attribute [fun_prop] encEncCoins_sWord_polyTime encEncCoins_ebar_polyTime
  encEncCoins_e1Raw_polyTime encEncCoins_e0_polyTime encEncCoins_mk_polyTime

private noncomputable def sampleEncCoins (n mbar w η b1 : ℕ) : ProbComp EncCoins := do
  let sWord ← BitString.sampleList (n * w)
  let ebar ← OracleComp.replicate mbar (ProbComp.sampleCenteredBinomial η)
  let e1Raw ← OracleComp.replicate (n * w) (ProbComp.sampleBinaryNat (b1 + 1))
  let e0 ← ProbComp.sampleCenteredBinomial η
  return ⟨sWord, ebar, e1Raw, e0⟩

private def encryptEntryWord (n mbar w b1 : ℕ) (huCols : List (List ℕ))
    (pkWord : List Bool) (μ : Bool) (coins : EncCoins) (k : ℕ) : ℕ :=
  if k = 0 then
    let sU := ((List.range n).map fun i =>
      Cslib.Matrix.binaryEntry n w coins.sWord 0 i *
        Cslib.Matrix.binaryEntry (pkCols n mbar w) w pkWord i 0).sum
    signedMod w ((sU : ℤ) + coins.e0 + (μ.toNat : ℤ) * ((2 ^ (w - 1) : ℕ) : ℤ))
  else if k - 1 < mbar then
    let j := k - 1
    let sA := ((List.range n).map fun i =>
      Cslib.Matrix.binaryEntry n w coins.sWord 0 i *
        Cslib.Matrix.binaryEntry (pkCols n mbar w) w pkWord i (1 + j)).sum
    signedMod w ((sA : ℤ) + coins.ebar.getD j 0)
  else
    let off := k - 1 - mbar
    let r := off / w
    let c := off % w
    let sA1 := ((List.range n).map fun i =>
      Cslib.Matrix.binaryEntry n w coins.sWord 0 i *
        Cslib.Matrix.binaryEntry (pkCols n mbar w) w pkWord i k).sum
    let sHu := ((List.range n).map fun i =>
      Cslib.Matrix.binaryEntry n w coins.sWord 0 i * frdEntry huCols i r).sum
    modSub w (sA1 + 2 ^ c * sHu + coins.e1Raw.getD off 0) (2 ^ b1)

private def encryptWithCoinsWord (n mbar w b1 : ℕ) (fBits pkWord tagWord : List Bool)
    (μ : Bool) (coins : EncCoins) : List Bool :=
  let fl := flLift w fBits
  let huCols := frdCols w fl (tagBitsToNat n tagWord)
  (List.range (pkCols n mbar w)).flatMap fun k =>
    lowBits w (encryptEntryWord n mbar w b1 huCols pkWord μ coins k)

/-- Word-level MP12 encryption: encrypts `μ` under `pkWord` and valid tag `tagWord`, returning the
empty word `[]` (independent of `μ`) on malformed or zero tags. -/
noncomputable def wordEncrypt (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) (pkWord tagWord : List Bool) (μ : Bool) : ProbComp (List Bool) :=
  if isValidTagWord (n κ) tagWord then
    encryptWithCoinsWord (n κ) (mbar κ) (w κ) (b1 κ) (fCoeffs κ) pkWord tagWord μ <$>
      sampleEncCoins (n κ) (mbar κ) (w κ) (η κ) (b1 κ)
  else pure []

/-- Malformed or zero tags cause `wordEncrypt` to output the empty word independently of `μ`. -/
theorem wordEncrypt_of_isValidTagWord_eq_false (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) (pkWord tagWord : List Bool) (μ : Bool)
    (htag : isValidTagWord (n κ) tagWord = false) :
    wordEncrypt n mbar w η b1 fCoeffs κ pkWord tagWord μ = pure [] := by
  simp [wordEncrypt, htag]

private def decodeDyadicBox (n w b1 : ℕ) (raw : List ℕ) : Fin n × Fin w → ℤ :=
  fun p => ((raw.getD (p.1.val * w + p.2.val) 0 : ℕ) : ℤ) - (2 ^ b1 : ℕ)

private theorem finProdFinEquiv_val (n w : ℕ) (p : Fin n × Fin w) :
    (finProdFinEquiv p).val = p.1.val * w + p.2.val := by
  dsimp [finProdFinEquiv]
  ring

private theorem eval_decodeDyadicBox (n w b1 : ℕ) :
    (ProbComp.eval (OracleComp.replicate (n * w) (ProbComp.sampleBinaryNat (b1 + 1)))).map
        (decodeDyadicBox n w b1) =
      ProbComp.eval (sampleDyadicBox (Fin n × Fin w) b1) := by
  rw [ProbComp.eval_replicate_of_uniform (n * w) _ Fin.val (ProbComp.eval_sampleBinaryNat (b1 + 1)),
    sampleDyadicBox, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp]
  relabel_uniform (Equiv.arrowCongr (finProdFinEquiv (m := n) (n := w)).symm
    (ZMod.finEquiv (2 ^ (b1 + 1))).toEquiv) with v
  funext ⟨r, c⟩
  simp only [Function.comp_apply, decodeDyadicBox, Equiv.arrowCongr_apply, Equiv.symm_symm,
    RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ← finProdFinEquiv_val n w (r, c), List.getD_ofFn,
    ZMod.val_finEquiv]

private theorem binaryEntry_toBinary_vec {n w : ℕ} (s : Fin n → ZMod (2 ^ w)) (i : Fin n) :
    (Cslib.Matrix.binaryEntry n w
        (Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => s)) 0 i.val :
      ZMod (2 ^ w)) = s i := by
  simpa only [Fin.val_zero, _root_.Matrix.of_apply] using
    Cslib.Matrix.binaryEntry_toBinary (_root_.Matrix.of fun _ : Fin 1 => s) 0 i

private theorem rightBlock_div_lt {n mbar w : ℕ} (hw : 0 < w) {k : Fin (pkCols n mbar w)}
    (hk0 : ¬k.val = 0) (hk1 : ¬k.val - 1 < mbar) : (k.val - 1 - mbar) / w < n := by
  have hk := k.isLt
  dsimp only [pkCols] at hk
  exact (Nat.div_lt_iff_lt_mul hw).mpr (by omega)

private theorem vecMul_tagMatrix_inr {n mbar w : ℕ} (f : (ZMod 2)[X]) (pk : PublicKey n mbar w)
    (u : Fin n → ZMod 2) (s : Fin n → ZMod (2 ^ w)) (r : Fin n) (c : Fin w) :
    (s ᵥ* tagMatrix f pk u) (Sum.inr (r, c)) =
      (s ᵥ* pk.A.toCols₂) (r, c) + (2 : ZMod (2 ^ w)) ^ c.val * (s ᵥ* frdMatrix w f u) r := by
  rw [tagMatrix, _root_.Matrix.vecMul_fromCols, Sum.elim_inr, _root_.Matrix.vecMul_add,
    Pi.add_apply, ← _root_.Matrix.vecMul_vecMul, vecMul_gadgetMatrix]
  simp only [Homomorphic.GSW.powersOfTwo]

private theorem encryptEntryWord_eq {n mbar w b1 : ℕ} (hw : 1 ≤ w) {fBits : List Bool}
    (hdeg : fBits.length = n) (pkWord tagWord : List Bool) (μ : Bool)
    (s : Fin n → ZMod (2 ^ w)) (ebar : Fin mbar → ℤ) (e1Raw : List ℕ) (e0 : ℤ)
    (k : Fin (pkCols n mbar w)) :
    (encryptEntryWord n mbar w b1 (frdCols w (flLift w fBits) (tagBitsToNat n tagWord))
        pkWord μ ⟨Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => s),
          List.ofFn ebar, e1Raw, e0⟩ k.val : ZMod (2 ^ w)) =
      ctToRow (encryptCore (polyOfBits fBits) (decodePublicKey n mbar w pkWord)
        (decodeTag n tagWord) μ s ebar (decodeDyadicBox n w b1 e1Raw) e0) 0 k := by
  have hfrd := frdMatrixOfCols_tagBits hw hdeg tagWord
  unfold encryptEntryWord ctToRow packRow encryptCore
  split_ifs with hk0 hk1 hw'
  · have hbit : (((μ.toNat : ℤ) * ((2 ^ (w - 1) : ℕ) : ℤ) : ℤ) : ZMod (2 ^ w)) =
        LWE.encodeBit w μ := by
      cases μ <;> simp [LWE.encodeBit]
    rw [natCast_signedMod, Int.cast_add, Int.cast_add, Int.cast_natCast, hbit]
    simp only [List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum, Nat.cast_mul,
      binaryEntry_toBinary_vec, dotProduct, decodePublicKey, Cslib.Matrix.ofBinary_apply]
  · rw [natCast_signedMod, Int.cast_add, Int.cast_natCast]
    simp only [List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum, Nat.cast_mul,
      binaryEntry_toBinary_vec, trapdoorLWE, Pi.add_apply, _root_.Matrix.vecMul, dotProduct,
      tagMatrix, _root_.Matrix.fromCols_apply_inl, _root_.Matrix.toCols₁, _root_.Matrix.of_apply,
      decodePublicKey, unpackRowVec, Cslib.Matrix.ofBinary_apply, Function.comp_apply, Sum.elim_inl]
    rw [List.getD_ofFn ebar ⟨k.val - 1, hk1⟩ 0]
  · let r : Fin n := ⟨(k.val - 1 - mbar) / w, rightBlock_div_lt hw' hk0 hk1⟩
    let c : Fin w := ⟨(k.val - 1 - mbar) % w, Nat.mod_lt _ hw'⟩
    have hoff_eq : r.val * w + c.val = k.val - 1 - mbar := Nat.div_add_mod' _ w
    have hk_eq : 1 + mbar + r.val * w + c.val = k.val := by omega
    dsimp only
    rw [natCast_modSub, trapdoorLWE, Pi.add_apply, Function.comp_apply, Sum.elim_inr,
      vecMul_tagMatrix_inr]
    have hfrd_pt (i : Fin n) :
        (frdEntry (frdCols w (flLift w fBits) (tagBitsToNat n tagWord)) i.val r.val :
          ZMod (2 ^ w)) = frdMatrix w (polyOfBits fBits) (decodeTag n tagWord) i r := by
      rw [← hfrd]
      rfl
    have hr_val : (k.val - 1 - mbar) / w = r.val := rfl
    have hc_val : (k.val - 1 - mbar) % w = c.val := rfl
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, List.map_range_eq_ofFn,
      List.sum_ofFn, binaryEntry_toBinary_vec, _root_.Matrix.vecMul, dotProduct,
      _root_.Matrix.toCols₂, _root_.Matrix.of_apply, decodePublicKey, unpackRowVec,
      Cslib.Matrix.ofBinary_apply, decodeDyadicBox, hr_val, hc_val, hoff_eq, hk_eq, hfrd_pt,
      Fin.eta]
    ring
  · omega

private theorem encryptWithCoinsWord_eq {n mbar w b1 : ℕ} (hw : 1 ≤ w) {fBits : List Bool}
    (hdeg : fBits.length = n) (pkWord tagWord : List Bool) (μ : Bool)
    (s : Fin n → ZMod (2 ^ w)) (ebar : Fin mbar → ℤ) (e1Raw : List ℕ) (e0 : ℤ) :
    encryptWithCoinsWord n mbar w b1 fBits pkWord tagWord μ
        ⟨Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => s),
          List.ofFn ebar, e1Raw, e0⟩ =
      serializeCtBody (encryptCore (polyOfBits fBits) (decodePublicKey n mbar w pkWord)
        (decodeTag n tagWord) μ s ebar (decodeDyadicBox n w b1 e1Raw) e0) :=
  flatMap_lowBits_eq_toBinary_row _ _ (encryptEntryWord_eq hw hdeg pkWord tagWord μ s ebar e1Raw e0)

private theorem eval_wordEncrypt_valid {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool} {κ : ℕ}
    (hw : 1 ≤ w κ) (hdeg : (fCoeffs κ).length = n κ) (pkWord : List Bool) {tagWord : List Bool}
    (htag : isValidTagWord (n κ) tagWord = true) (μ : Bool) :
    ProbComp.eval (wordEncrypt n mbar w η b1 fCoeffs κ pkWord tagWord μ) =
      (ProbComp.eval (mp12Encrypt (wordParams n mbar w η b1 fCoeffs κ)
        (decodePublicKey (n κ) (mbar κ) (w κ) pkWord) (decodeTag (n κ) tagWord) μ)).map
          serializeCtBody := by
  have hebar := ProbComp.eval_replicateFin_map
    (PMF.map_id (ProbComp.eval (ProbComp.sampleCenteredBinomial (η κ)))).symm (mbar κ)
  simp only [wordEncrypt, htag, ↓reduceIte, sampleEncCoins, mp12Encrypt, wordParams,
    ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    eval_sampleList_vec, hebar, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def, id_eq]
  peel_binds s ebar
  rw [← eval_decodeDyadicBox (n κ) (w κ) (b1 κ), PMF.bind_map]
  dsimp only [Function.comp_def]
  peel_binds e1Raw e0
  rw [encryptWithCoinsWord_eq hw hdeg]

private def bhatBlock (n mbar w : ℕ) (rWord ctWord : List Bool) (r : ℕ) : List ℕ :=
  (List.range w).map fun c =>
    (((List.range mbar).map fun j =>
      if rWord.getD (j * (n * w) + (r * w + c)) false then
        Cslib.Matrix.binaryEntry (pkCols n mbar w) w ctWord 0 (1 + j)
      else 0).sum +
      Cslib.Matrix.binaryEntry (pkCols n mbar w) w ctWord 0 (1 + mbar + r * w + c)) % 2 ^ w

private def recoverSecretWord (n mbar w : ℕ) (hInvCols : List (List ℕ))
    (rWord ctWord : List Bool) : List ℕ :=
  let sHat := (List.range n).map fun r => invertScalarWord w (bhatBlock n mbar w rWord ctWord r)
  (List.range n).map fun j =>
    ((List.range n).map fun i => sHat.getD i 0 * frdEntry hInvCols i j).sum % 2 ^ w

private def decryptCheckLeft (n mbar w Be : ℕ) (sAbar : List ℕ) (ctWord : List Bool) : Bool :=
  (List.range mbar).all fun j =>
    isShortResidue w Be
      (modSub w (Cslib.Matrix.binaryEntry (pkCols n mbar w) w ctWord 0 (1 + j)) (sAbar.getD j 0))

private def decryptCheckRight (n mbar w B1 : ℕ) (s sAbar sH sHu : List ℕ)
    (rWord pkWord ctWord : List Bool) : Bool :=
  (List.range (n * w)).all fun off =>
    let r := off / w
    let c := off % w
    let sTagged := modSub w (2 ^ c * sH.getD r 0)
      ((List.range mbar).map fun j =>
        if rWord.getD (j * (n * w) + off) false then sAbar.getD j 0 else 0).sum
    let sTagMat := (((List.range n).map fun i =>
      s.getD i 0 * Cslib.Matrix.binaryEntry (pkCols n mbar w) w pkWord i (1 + mbar + off)).sum +
      2 ^ c * sHu.getD r 0) % 2 ^ w
    (sTagMat == sTagged) &&
      isShortResidue w B1
        (modSub w (Cslib.Matrix.binaryEntry (pkCols n mbar w) w ctWord 0 (1 + mbar + off)) sTagged)

private def decryptPayload (n mbar w : ℕ) (s : List ℕ) (pkWord ctWord : List Bool) : Bool :=
  let sUvec := ((List.range n).map fun i =>
    s.getD i 0 * Cslib.Matrix.binaryEntry (pkCols n mbar w) w pkWord i 0).sum
  LWE.decodeResidue w (modSub w (Cslib.Matrix.binaryEntry (pkCols n mbar w) w ctWord 0 0) sUvec)

private def wordDecryptWithCore (n mbar w Be B1 : ℕ) (fl h0Coeffs : List ℕ)
    (rWord pkWord tagWord ctWord : List Bool) : Option Bool :=
  if !isValidTagWord n tagWord || ctWord.length != pkCols n mbar w * w then none
  else
    let cU := tagBitsToNat n tagWord
    let cH := GaloisRingArith.add w fl h0Coeffs cU
    let cHinv := GaloisRingArith.inv w fl cH
    let huCols := frdCols w fl cU
    let hCols := frdCols w fl cH
    let hInvCols := frdCols w fl cHinv
    let s := recoverSecretWord n mbar w hInvCols rWord ctWord
    let sAbar := (List.range mbar).map fun j =>
      ((List.range n).map fun i =>
        s.getD i 0 * Cslib.Matrix.binaryEntry (pkCols n mbar w) w pkWord i (1 + j)).sum % 2 ^ w
    let sH := (List.range n).map fun r =>
      ((List.range n).map fun i => s.getD i 0 * frdEntry hCols i r).sum % 2 ^ w
    let sHu := (List.range n).map fun r =>
      ((List.range n).map fun i => s.getD i 0 * frdEntry huCols i r).sum % 2 ^ w
    if decryptCheckLeft n mbar w Be sAbar ctWord &&
        decryptCheckRight n mbar w B1 s sAbar sH sHu rWord pkWord ctWord then
      some (decryptPayload n mbar w s pkWord ctWord)
    else none

/-- Word-level MP12 decryption with the real trapdoor (`H₀ = 0`). -/
def wordDecrypt (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) (rWord pkWord tagWord ctWord : List Bool) : Option Bool :=
  let fl := flLift (w κ) (fCoeffs κ)
  wordDecryptWithCore (n κ) (mbar κ) (w κ) (η κ) (2 ^ b1 κ) fl (GaloisRingArith.zero fl)
    rWord pkWord tagWord ctWord

/-- Malformed or zero tags are rejected by `wordDecrypt`. -/
theorem wordDecrypt_of_isValidTagWord_eq_false (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) (rWord pkWord tagWord ctWord : List Bool)
    (htag : isValidTagWord (n κ) tagWord = false) :
    wordDecrypt n mbar w η b1 fCoeffs κ rWord pkWord tagWord ctWord = none := by
  simp [wordDecrypt, wordDecryptWithCore, htag]

/-- Ciphertext words whose length differs from `(1 + mbar κ + n κ * w κ) * w κ` are rejected by
`wordDecrypt`. -/
theorem wordDecrypt_of_length_ne (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) (rWord pkWord tagWord ctWord : List Bool)
    (hct : ctWord.length ≠ (1 + mbar κ + n κ * w κ) * w κ) :
    wordDecrypt n mbar w η b1 fCoeffs κ rWord pkWord tagWord ctWord = none := by
  simp [wordDecrypt, wordDecryptWithCore, pkCols, hct]

/-- The word-level MP12 tag-based public-key bit encryption family (`WordTagPKE`). -/
@[expose] noncomputable def wordTagPKE (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool) :
    WordTagPKE where
  keyGen := wordKeyGen n mbar w
  encrypt := wordEncrypt n mbar w η b1 fCoeffs
  decrypt := wordDecrypt n mbar w η b1 fCoeffs

private theorem recoverSecretWord_eq {n mbar w : ℕ} (hInvCols : List (List ℕ))
    (rWord ctWord : List Bool) (j : Fin n) :
    ((recoverSecretWord n mbar w hInvCols rWord ctWord).getD j.val 0 : ZMod (2 ^ w)) =
      invertLWESecret w (frdMatrixOfCols w n hInvCols) (decodeTrapdoor mbar n w rWord)
        (decodeCtBody n mbar w ctWord).vec j := by
  rw [invertLWESecret, _root_.Matrix.vecMul, dotProduct]
  simp only [recoverSecretWord]
  rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range]
  simp only [ZMod.natCast_mod, List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum, Nat.cast_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn, invertScalarWord_eq]
  refine congrArg (· * _) (congrArg (invertScalar w) (funext fun c => ?_))
  rw [bhatBlock, List.getD_eq_getElem _ _ (by simp [c.isLt]), List.getElem_map, List.getElem_range,
    trapdoorTransform_map_intCast, _root_.Matrix.vecMul_fromRows, _root_.Matrix.vecMul_one]
  simp only [ZMod.natCast_mod, Nat.cast_add, Pi.add_apply, _root_.Matrix.vecMul, dotProduct,
    decodeCtBody, Function.comp_apply, unpackRowVec, Cslib.Matrix.ofBinary_apply, Fin.val_zero]
  exact congrArg (· + _) (natCast_sum_trapdoorMask rWord i c
    (fun idx => Cslib.Matrix.binaryEntry (pkCols n mbar w) w ctWord 0 (1 + idx)) _ fun _ => rfl)

private theorem decryptCheckLeft_eq_true_iff {n mbar w Be : ℕ}
    (s : Fin n → ZMod (2 ^ w)) (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w)))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (sAbar : List ℕ) (ctWord : List Bool)
    (hsAbar : ∀ j : Fin mbar, (sAbar.getD j.val 0 : ZMod (2 ^ w)) = (s ᵥ* Abar) j) :
    decryptCheckLeft n mbar w Be sAbar ctWord = true ↔
      ∀ j : Fin mbar,
        (((decodeCtBody n mbar w ctWord).vec (Sum.inl j) -
          (s ᵥ* taggedMatrix w Abar R H) (Sum.inl j)).valMinAbs).natAbs ≤ Be := by
  have hpt (j : Fin mbar) :
      isShortResidue w Be
          (modSub w (Cslib.Matrix.binaryEntry (pkCols n mbar w) w ctWord 0 (1 + j.val))
            (sAbar.getD j.val 0)) = true ↔
        (((decodeCtBody n mbar w ctWord).vec (Sum.inl j) -
          (s ᵥ* taggedMatrix w Abar R H) (Sum.inl j)).valMinAbs).natAbs ≤ Be := by
    rw [← isShortResidue_iff, modSub_eq_val, hsAbar j]
    simp [decodeCtBody, unpackRowVec, Cslib.Matrix.ofBinary_apply, taggedMatrix,
      _root_.Matrix.vecMul_fromCols]
  simp only [decryptCheckLeft, List.all_eq_true, List.mem_range]
  exact ⟨fun h j => (hpt j).mp (h j.val j.isLt), fun h j hj => (hpt ⟨j, hj⟩).mpr (h ⟨j, hj⟩)⟩

private theorem forall_mem_range_mul {n w : ℕ} {P : ℕ → Prop} :
    (∀ x ∈ List.range (n * w), P x) ↔ ∀ p : Fin n × Fin w, P (p.1.val * w + p.2.val) := by
  refine ⟨fun h p => h _ (List.mem_range.mpr
      (finProdFinEquiv_val n w p ▸ (finProdFinEquiv p).isLt)),
    fun h x hx => ?_⟩
  have hval : (finProdFinEquiv.symm ⟨x, List.mem_range.mp hx⟩).1.val * w +
      (finProdFinEquiv.symm ⟨x, List.mem_range.mp hx⟩).2.val = x := by
    rw [← finProdFinEquiv_val, Equiv.apply_symm_apply]
  exact hval ▸ h (finProdFinEquiv.symm ⟨x, List.mem_range.mp hx⟩)

private theorem decryptCheckRight_eq_true_iff {n mbar w B1 : ℕ}
    (f : (ZMod 2)[X]) (u : Fin n → ZMod 2)
    (sList sAbar sH sHu : List ℕ) (rWord pkWord ctWord : List Bool)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w)))
    (hsAbar : ∀ j : Fin mbar,
      (sAbar.getD j.val 0 : ZMod (2 ^ w)) =
        ((fun i : Fin n => (sList.getD i.val 0 : ZMod (2 ^ w))) ᵥ*
          (decodePublicKey n mbar w pkWord).A.toCols₁) j)
    (hsH : ∀ r : Fin n,
      (sH.getD r.val 0 : ZMod (2 ^ w)) =
        ((fun i : Fin n => (sList.getD i.val 0 : ZMod (2 ^ w))) ᵥ* H) r)
    (hsHu : ∀ r : Fin n,
      (sHu.getD r.val 0 : ZMod (2 ^ w)) =
        ((fun i : Fin n => (sList.getD i.val 0 : ZMod (2 ^ w))) ᵥ* frdMatrix w f u) r) :
    decryptCheckRight n mbar w B1 sList sAbar sH sHu rWord pkWord ctWord = true ↔
      (∀ p : Fin n × Fin w,
        ((fun i : Fin n => (sList.getD i.val 0 : ZMod (2 ^ w))) ᵥ*
            tagMatrix f (decodePublicKey n mbar w pkWord) u) (Sum.inr p) =
          ((fun i : Fin n => (sList.getD i.val 0 : ZMod (2 ^ w))) ᵥ*
            taggedMatrix w (decodePublicKey n mbar w pkWord).A.toCols₁
              (decodeTrapdoor mbar n w rWord) H) (Sum.inr p)) ∧
      (∀ p : Fin n × Fin w,
        (((decodeCtBody n mbar w ctWord).vec (Sum.inr p) -
          ((fun i : Fin n => (sList.getD i.val 0 : ZMod (2 ^ w))) ᵥ*
            taggedMatrix w (decodePublicKey n mbar w pkWord).A.toCols₁
              (decodeTrapdoor mbar n w rWord) H) (Sum.inr p)).valMinAbs).natAbs ≤ B1) := by
  set s : Fin n → ZMod (2 ^ w) := fun i => (sList.getD i.val 0 : ZMod (2 ^ w))
  set pk := decodePublicKey n mbar w pkWord
  set R := decodeTrapdoor mbar n w rWord
  rw [decryptCheckRight, List.all_eq_true, ← forall_and, forall_mem_range_mul]
  refine forall_congr' fun ⟨r, c⟩ => ?_
  have h1 : modSub w (2 ^ c.val * sH.getD r.val 0)
        ((List.range mbar).map fun j =>
          if rWord.getD (j * (n * w) + (r.val * w + c.val)) false then sAbar.getD j 0 else 0).sum =
      ((s ᵥ* taggedMatrix w pk.A.toCols₁ R H) (Sum.inr (r, c))).val := by
    rw [modSub_eq_val]
    congr 1
    rw [taggedMatrix, _root_.Matrix.vecMul_fromCols, Sum.elim_inr, taggedRightBlock,
      _root_.Matrix.vecMul_sub, Pi.sub_apply, ← _root_.Matrix.vecMul_vecMul,
      ← _root_.Matrix.vecMul_vecMul, vecMul_gadgetMatrix]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hsH r, Homomorphic.GSW.powersOfTwo,
      _root_.Matrix.vecMul, dotProduct]
    exact congrArg₂ (· - ·) rfl (natCast_sum_trapdoorMask rWord r c (fun j => sAbar.getD j 0) _
      hsAbar)
  have h2 : (((List.range n).map fun i =>
        sList.getD i 0 * Cslib.Matrix.binaryEntry (pkCols n mbar w) w pkWord i
          (1 + mbar + (r.val * w + c.val))).sum + 2 ^ c.val * sHu.getD r.val 0) % 2 ^ w =
      ((s ᵥ* tagMatrix f pk u) (Sum.inr (r, c))).val := by
    rw [← Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos w)), ← ZMod.val_natCast (n := 2 ^ w),
      vecMul_tagMatrix_inr]
    congr 1
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum, hsHu r, _root_.Matrix.vecMul,
      dotProduct, _root_.Matrix.toCols₂, _root_.Matrix.of_apply, pk, decodePublicKey,
      unpackRowVec, Cslib.Matrix.ofBinary_apply, Nat.add_assoc, s]
  simp only [finProd_div, finProd_mod, Bool.and_eq_true, beq_iff_eq, h1, h2,
    (ZMod.val_injective (2 ^ w)).eq_iff, ← isShortResidue_iff, modSub_eq_val, ZMod.natCast_zmod_val]
  simp only [decodeCtBody, unpackRowVec, Cslib.Matrix.ofBinary_apply, Fin.val_zero, Nat.add_assoc]

private theorem getD_map_range_dot {n m w : ℕ} (sList : List ℕ) (g : ℕ → ℕ → ℕ) (k : Fin m) :
    ((((List.range m).map fun k => ((List.range n).map fun i =>
        sList.getD i 0 * g i k).sum % 2 ^ w).getD k.val 0 : ℕ) : ZMod (2 ^ w)) =
      ∑ i : Fin n, (sList.getD i.val 0 : ZMod (2 ^ w)) * (g i.val k.val : ZMod (2 ^ w)) := by
  rw [List.getD_eq_getElem _ _ (by simp [k.isLt])]
  simp [List.map_range_eq_ofFn, List.sum_ofFn]

private theorem wordDecryptWithCore_eq {n mbar w : ℕ} (P : MP12Params n mbar w)
    (hw : 1 ≤ w) {fBits : List Bool} (hdeg : fBits.length = n)
    (hf : P.f = polyOfBits fBits) (hirr : Irreducible (polyOfBits fBits))
    (h0Coeffs : List ℕ) (rWord pkWord tagWord ctWord : List Bool)
    (htag : isValidTagWord n tagWord = true) (hct : ctWord.length = pkCols n mbar w * w)
    (hunit : IsUnit (frdMatrixOfCols w n (frdCols w (flLift w fBits) h0Coeffs) +
      frdMatrix w (polyOfBits fBits) (decodeTag n tagWord))) :
    wordDecryptWithCore n mbar w P.Be P.B1 (flLift w fBits) h0Coeffs rWord pkWord tagWord ctWord =
      mp12DecryptWith P (frdMatrixOfCols w n (frdCols w (flLift w fBits) h0Coeffs))
        (decodeTrapdoor mbar n w rWord) (decodePublicKey n mbar w pkWord)
        (decodeTag n tagWord) (decodeCtBody n mbar w ctWord) := by
  unfold wordDecryptWithCore mp12DecryptWith
  dsimp only
  rw [hf]
  simp only [htag, hct, Bool.not_true, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, decodeTag_ne_zero_of_isValidTagWord htag]
  set fl := flLift w fBits
  set cU := tagBitsToNat n tagWord
  set cH := GaloisRingArith.add w fl h0Coeffs cU
  set pk := decodePublicKey n mbar w pkWord
  set R := decodeTrapdoor mbar n w rWord
  set ct := decodeCtBody n mbar w ctWord
  set H := frdMatrixOfCols w n (frdCols w fl h0Coeffs) +
    frdMatrix w (polyOfBits fBits) (decodeTag n tagWord)
  have hH : frdMatrixOfCols w n (frdCols w fl cH) = H :=
    (frdMatrixOfCols_add hw ((length_flLift w fBits).trans hdeg) h0Coeffs cU).trans
      (congrArg (_ + ·) (frdMatrixOfCols_tagBits hw hdeg tagWord))
  have hHinv : frdMatrixOfCols w n (frdCols w fl (GaloisRingArith.inv w fl cH)) = H⁻¹ :=
    hH ▸ frdMatrixOfCols_inv hw hdeg hirr cH (hH ▸ hunit)
  set sList := recoverSecretWord n mbar w (frdCols w fl (GaloisRingArith.inv w fl cH)) rWord ctWord
  have hs : (fun i : Fin n => (sList.getD i.val 0 : ZMod (2 ^ w))) =
      invertLWESecret w H⁻¹ R ct.vec :=
    funext fun j => hHinv ▸ recoverSecretWord_eq _ rWord ctWord j
  set sAbar := (List.range mbar).map fun j => ((List.range n).map fun i =>
    sList.getD i 0 * Cslib.Matrix.binaryEntry (pkCols n mbar w) w pkWord i (1 + j)).sum % 2 ^ w
  have hsAbar (j : Fin mbar) : (sAbar.getD j.val 0 : ZMod (2 ^ w)) =
      ((fun i : Fin n => (sList.getD i.val 0 : ZMod (2 ^ w))) ᵥ* pk.A.toCols₁) j :=
    (getD_map_range_dot sList _ j).trans (by
      simp [_root_.Matrix.vecMul, dotProduct, _root_.Matrix.toCols₁, pk, decodePublicKey,
        unpackRowVec, Cslib.Matrix.ofBinary_apply])
  set inv := invertLWE w pk.A.toCols₁ R H H⁻¹ ct.vec
  set ok := decryptCheckLeft n mbar w P.Be sAbar ctWord &&
    decryptCheckRight n mbar w P.B1 sList sAbar
      ((List.range n).map fun r => ((List.range n).map fun i =>
        sList.getD i 0 * frdEntry (frdCols w fl cH) i r).sum % 2 ^ w)
      ((List.range n).map fun r => ((List.range n).map fun i =>
        sList.getD i 0 * frdEntry (frdCols w fl cU) i r).sum % 2 ^ w) rWord pkWord ctWord
  have hcond : ok = true ↔
      ct.vec = trapdoorLWE w (tagMatrix (polyOfBits fBits) pk (decodeTag n tagWord)) inv.1 inv.2 ∧
        IsShortErr P.Be P.B1 inv.2 := by
    rw [show ok = _ from rfl, Bool.and_eq_true,
      decryptCheckLeft_eq_true_iff _ _ H R _ ctWord hsAbar,
      decryptCheckRight_eq_true_iff (polyOfBits fBits) (decodeTag n tagWord) sList sAbar _ _
        rWord pkWord ctWord H hsAbar (fun r => hH ▸ getD_map_range_dot sList _ r)
        (fun r => (frdMatrixOfCols_tagBits hw hdeg tagWord) ▸ getD_map_range_dot sList _ r)]
    simp only [inv, hs, invertLWE, trapdoorLWE, IsShortErr, funext_iff, Pi.add_apply,
      Function.comp_apply, ZMod.coe_valMinAbs, Sum.forall, pk, R, ct]
    refine ⟨fun ⟨hL, hR_eq, hR_short⟩ => ⟨⟨fun j => by
        simp [tagMatrix, taggedMatrix, _root_.Matrix.vecMul_fromCols],
      fun p => by
        rw [hR_eq p]
        ring⟩, hL, hR_short⟩,
      fun ⟨⟨_, hR⟩, hL, hR_short⟩ =>
        ⟨hL, fun p => eq_of_sub_eq_zero (by linear_combination -(hR p)), hR_short⟩⟩
  by_cases hc : ok = true
  · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc), decryptPayload, LWE.decode]
    dsimp only [inv, invertLWE]
    rw [← hs]
    simp only [modSub_eq_val, List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum, Nat.cast_mul,
      ct, decodeCtBody, pk, decodePublicKey, Cslib.Matrix.ofBinary_apply, Fin.val_zero, dotProduct]
  · rw [ite_eq_right hc, ite_eq_right (mt hcond.mpr hc)]

/-- Decryption correctness of the word-level Dual-Regev, Gaussian-free, single-bit MP12 variant
`wordTagPKE` on valid tags (step toward [MicciancioPeikert2012], Section 6.3, Lemma 6.2, p. 35 in
IACR ePrint 2011/501): at any valid security parameter, every honestly encrypted bit under any valid
tag decrypts to itself with probability `1`. -/
theorem wordTagPKE_correct_valid {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool} {κ : ℕ}
    (hdeg : (fCoeffs κ).length = n κ)
    (hirr : Irreducible (polyOfBits (fCoeffs κ)))
    (hmargin : 4 * (2 ^ b1 κ + mbar κ * η κ) < 2 ^ w κ)
    (hmargin_e : 4 * η κ < 2 ^ w κ)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (wordKeyGen n mbar w κ)).support)
    {tagWord : List Bool} (htag : isValidTagWord (n κ) tagWord = true) (μ : Bool)
    {ctWord : List Bool}
    (hct : ctWord ∈
      (ProbComp.eval (wordEncrypt n mbar w η b1 fCoeffs κ keys.1 tagWord μ)).support) :
    wordDecrypt n mbar w η b1 fCoeffs κ keys.2 keys.1 tagWord ctWord = some μ := by
  have hw : 1 ≤ w κ := one_le_of_margin hmargin
  have hV := wordParams_valid hdeg hirr hmargin hmargin_e
  rw [wordKeyGen] at hkeys
  supp_cases hkeys with ⟨aBarWord, haBar, rWord, hrWord, uvecWord, huvec, rfl⟩
  rw [eval_sampleList_matrix, PMF.mem_support_map_iff] at haBar
  rw [eval_sampleList_trapdoor, PMF.mem_support_map_iff] at hrWord
  rw [eval_sampleList_vec, PMF.mem_support_map_iff] at huvec
  obtain ⟨Abar, -, rfl⟩ := haBar
  obtain ⟨M, -, rfl⟩ := hrWord
  obtain ⟨uvec, -, rfl⟩ := huvec
  rw [pkBuildWord_eq, frdMatrixOfCols_nil] at hct ⊢
  rw [eval_wordEncrypt_valid hw hdeg _ htag μ, decodePublicKey_serializePublicKey,
    PMF.mem_support_map_iff] at hct
  obtain ⟨ct, hct_supp, rfl⟩ := hct
  have hR_mem : decodeTrapdoor (mbar κ) (n κ) (w κ) (serializeTrapdoorBool M) ∈
      (ProbComp.eval (wordParams n mbar w η b1 fCoeffs κ).trapS).support := by
    rw [decodeTrapdoor_serializeTrapdoorBool, wordParams, sampleBinaryTrapdoor, ProbComp.eval_map,
      ProbComp.eval_uniform, PMF.mem_support_map_iff]
    exact ⟨M, PMF.mem_support_uniformOfFintype _, rfl⟩
  have hunit : IsUnit (frdMatrixOfCols (w κ) (n κ)
        (frdCols (w κ) (flLift (w κ) (fCoeffs κ))
          (GaloisRingArith.zero (flLift (w κ) (fCoeffs κ)))) +
      frdMatrix (w κ) (polyOfBits (fCoeffs κ)) (decodeTag (n κ) tagWord)) := by
    rw [frdMatrixOfCols_zero hw ((length_flLift _ _).trans hdeg), zero_add]
    exact frdMatrix_isUnit hirr ((polyOfBits_natDegree _).trans hdeg)
      (decodeTag_ne_zero_of_isValidTagWord htag)
  rw [wordDecrypt]
  dsimp only
  have hdec := wordDecryptWithCore_eq (wordParams n mbar w η b1 fCoeffs κ) hw hdeg rfl hirr
    (GaloisRingArith.zero (flLift (w κ) (fCoeffs κ))) (serializeTrapdoorBool M)
    (serializePublicKey ⟨taggedMatrix (w κ) Abar
      (decodeTrapdoor (mbar κ) (n κ) (w κ) (serializeTrapdoorBool M)) 0, uvec⟩)
    tagWord (serializeCtBody ct) htag (length_serializeCtBody ct) hunit
  rw [frdMatrixOfCols_zero hw ((length_flLift _ _).trans hdeg),
    decodePublicKey_serializePublicKey, decodeCtBody_serializeCtBody] at hdec
  refine hdec.trans ?_
  have hcorr := mp12_correct (wordParams n mbar w η b1 fCoeffs κ) hV Abar hR_mem uvec
    (decodeTag_ne_zero_of_isValidTagWord htag) μ
  have hmem : mp12DecryptWith (wordParams n mbar w η b1 fCoeffs κ) 0
      (decodeTrapdoor (mbar κ) (n κ) (w κ) (serializeTrapdoorBool M))
      ⟨taggedMatrix (w κ) Abar (decodeTrapdoor (mbar κ) (n κ) (w κ) (serializeTrapdoorBool M)) 0,
        uvec⟩ (decodeTag (n κ) tagWord) ct ∈ (PMF.pure (some μ)).support := by
    rw [← hcorr, ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨ct, hct_supp, rfl⟩
  exact (PMF.mem_support_pure_iff _ _).mp hmem

/-- Decryption correctness of the CHK-transformed word-level Dual-Regev, Gaussian-free, single-bit
MP12 variant: at any valid security parameter, when `encodeVK κ` maps every verification key in the
support of `OTS.keyGen κ` to a valid `n κ`-bit tag word, `TagPKE.wordDecrypt` recovers every
honestly encrypted bit with probability `1`. -/
theorem word_cca2_correct_valid {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool}
    {OTS : WordSignatureScheme} {encodeVK : ℕ → List Bool → List Bool} {κ : ℕ}
    (hdeg : (fCoeffs κ).length = n κ)
    (hirr : Irreducible (polyOfBits (fCoeffs κ)))
    (hmargin : 4 * (2 ^ b1 κ + mbar κ * η κ) < 2 ^ w κ)
    (hmargin_e : 4 * η κ < 2 ^ w κ)
    (hvk : ∀ keys ∈ (ProbComp.eval (OTS.keyGen κ)).support,
      isValidTagWord (n κ) (encodeVK κ keys.1) = true)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval
      (TagPKE.wordKeyGen (wordTagPKE n mbar w η b1 fCoeffs) κ)).support)
    (μ : Bool) {cWord : List Bool}
    (hc : cWord ∈ (ProbComp.eval
      (TagPKE.wordEncrypt (wordTagPKE n mbar w η b1 fCoeffs) OTS encodeVK κ keys.1 μ)).support) :
    TagPKE.wordDecrypt (wordTagPKE n mbar w η b1 fCoeffs) OTS encodeVK κ keys.2 cWord =
      some μ := by
  simp only [TagPKE.wordKeyGen, TagPKE.wordEncrypt, wordTagPKE] at hkeys hc
  supp_cases hkeys with ⟨k, hk, rfl⟩
  supp_cases hc with ⟨kOts, hkOts, ct, hct, σ, hσ, rfl⟩
  simp only [TagPKE.wordDecrypt, wordTagPKE, Cslib.Encoding.undelimit_delimit_append,
    Cslib.Encoding.dropDelimited_delimit_append, beq_self_eq_true, Bool.true_and,
    OTS.verify_sign κ kOts.1 kOts.2 hkOts ct σ hσ, ↓reduceIte]
  exact wordTagPKE_correct_valid hdeg hirr hmargin hmargin_e hk (hvk kOts hkOts) μ hct

/-! ### Uniform strict-PPT / polynomial-time certificates for honest algorithms -/

section HonestPolyTime

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
private theorem computableInPolyTime_isValidTagWord {n : α → ℕ} {tagWord : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (htag : ComputableInPolyTime tagWord encIn encBits) :
    ComputableInPolyTime (fun a => isValidTagWord (n a) (tagWord a)) encIn encBool := by
  have hlen : ComputableInPolyTime (fun a => (tagWord a).length) encIn encUnary :=
    ComputableInPolyTime.length_bits.comp htag
  have hany : ComputableInPolyTime (fun a => (tagWord a).any id) encIn encBool := by
    have heq : (fun a => (tagWord a).any id) = fun a => decide (true ∈ tagWord a) :=
      funext fun a => Bool.eq_iff_iff.mpr (by simp [List.any_eq_true])
    rw [heq]
    fun_prop
  unfold isValidTagWord
  realize_ppt

@[fun_prop]
private theorem computableInPolyTime_flLift {w : α → ℕ} {bits : α → List Bool}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hbits : ComputableInPolyTime bits encIn encBits) :
    ComputableInPolyTime (fun a => flLift (w a) (bits a)) encIn (encList encNat) := by
  realize_ppt [flLift]

@[fun_prop]
private theorem computableInPolyTime_tagBitsToNat {n : α → ℕ} {tagWord : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (htag : ComputableInPolyTime tagWord encIn encBits) :
    ComputableInPolyTime (fun a => tagBitsToNat (n a) (tagWord a)) encIn (encList encNat) := by
  realize_ppt [tagBitsToNat]

@[fun_prop]
private theorem computableInPolyTime_basisVec {n j : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a => basisVec (n a) (j a)) encIn (encList encNat) := by
  realize_ppt [basisVec]

@[fun_prop]
private theorem computableInPolyTime_frdCols {w : α → ℕ} {fl c : α → List ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn (encList encNat)) :
    ComputableInPolyTime (fun a => frdCols (w a) (fl a) (c a))
      encIn (encList (encList encNat)) := by
  realize_ppt [frdCols]

@[fun_prop]
private theorem computableInPolyTime_frdEntry {cols : α → List (List ℕ)} {i j : α → ℕ}
    (hcols : ComputableInPolyTime cols encIn (encList (encList encNat)))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a => frdEntry (cols a) (i a) (j a)) encIn encNat := by
  realize_ppt [frdEntry]

@[fun_prop]
private theorem computableInPolyTime_modSub {w a b : α → ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => modSub (w x) (a x) (b x)) encIn encNat := by
  realize_ppt [modSub]

@[fun_prop]
private theorem computableInPolyTime_signedMod {w : α → ℕ} {z : α → ℤ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hz : ComputableInPolyTime z encIn encIntBin) :
    ComputableInPolyTime (fun x => signedMod (w x) (z x)) encIn encNat := by
  have _ := ComputableInPolyTime.intBin_natCast
  unfold signedMod
  simp only [show ∀ k : ℕ, (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) from fun k => by norm_cast]
  realize_ppt

@[fun_prop]
private theorem computableInPolyTime_isShortResidue {w B v : α → ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hB : ComputableInPolyTime B encIn encNat)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => isShortResidue (w x) (B x) (v x)) encIn encBool := by
  realize_ppt [isShortResidue]

@[fun_prop]
private theorem computableInPolyTime_invertScalarWord {w : α → ℕ} {bBlock : α → List ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hb : ComputableInPolyTime bBlock encIn (encList encNat)) :
    ComputableInPolyTime (fun x => invertScalarWord (w x) (bBlock x)) encIn encNat := by
  have hstep : ComputableInPolyTime
      (fun (((w, bBlock), acc), l) => invertScalarStep w bBlock acc l)
      (encProd (encProd (encProd encUnary (encList encNat)) encNat) encUnary) encNat := by
    realize_ppt [invertScalarStep]
  exact ComputableInPolyTime.foldlWith (encA := encUnary) (encB := encNat)
    (encL := encList encUnary) (encP := encProd encUnary (encList encNat))
    (par := fun x => (w x, bBlock x)) (list := fun x => List.range (w x)) (init := fun _ => 0)
    (step := fun par acc l => invertScalarStep par.1 par.2 acc l)
    (hw.prod hb) (ComputableInPolyTime.range.comp hw) (ComputableInPolyTime.const 0) hstep
    (B := w) hw.polyBounded fun x i hi => by
      have hiw : i ≤ w x := by simpa using hi
      have htake : (List.range (w x)).take i = List.range i := by
        rw [List.take_range, Nat.min_eq_left hiw]
      rw [htake, encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le.mpr (foldl_invertScalarStep_lt (w x) (bBlock x) i)).trans hiw

@[fun_prop]
private theorem computableInPolyTime_pkBuildWord {n mbar w : α → ℕ}
    {h0Cols : α → List (List ℕ)} {uvecWord aBarWord rWord : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hmbar : ComputableInPolyTime mbar encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hh0 : ComputableInPolyTime h0Cols encIn (encList (encList encNat)))
    (huvec : ComputableInPolyTime uvecWord encIn encBits)
    (haBar : ComputableInPolyTime aBarWord encIn encBits)
    (hr : ComputableInPolyTime rWord encIn encBits) :
    ComputableInPolyTime
      (fun a => pkBuildWord (n a) (mbar a) (w a) (h0Cols a) (uvecWord a) (aBarWord a) (rWord a))
      encIn encBits := by
  realize_ppt [pkBuildWord, pkEntryWord, pkCols]

@[fun_prop]
private theorem computableInPolyTime_wordDecryptWithCore {n mbar w Be B1 : α → ℕ}
    {fl h0Coeffs : α → List ℕ} {rWord pkWord tagWord ctWord : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hmbar : ComputableInPolyTime mbar encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hBe : ComputableInPolyTime Be encIn encNat)
    (hB1 : ComputableInPolyTime B1 encIn encNat)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hh0 : ComputableInPolyTime h0Coeffs encIn (encList encNat))
    (hr : ComputableInPolyTime rWord encIn encBits)
    (hpk : ComputableInPolyTime pkWord encIn encBits)
    (htag : ComputableInPolyTime tagWord encIn encBits)
    (hct : ComputableInPolyTime ctWord encIn encBits) :
    ComputableInPolyTime
      (fun a => wordDecryptWithCore (n a) (mbar a) (w a) (Be a) (B1 a) (fl a) (h0Coeffs a)
        (rWord a) (pkWord a) (tagWord a) (ctWord a))
      encIn (encSilentOption encBool) := by
  have hbhat : ComputableInPolyTime
      (fun p : α × ℕ => bhatBlock (n p.1) (mbar p.1) (w p.1) (rWord p.1) (ctWord p.1) p.2)
      (encProd encIn encUnary) (encList encNat) := by
    realize_ppt [bhatBlock, pkCols]
  have hlenCt : ComputableInPolyTime (fun a => (ctWord a).length) encIn encUnary :=
    ComputableInPolyTime.length_bits.comp hct
  realize_ppt [wordDecryptWithCore, recoverSecretWord, decryptCheckLeft, decryptCheckRight,
    decryptPayload, pkCols]

end HonestPolyTime

/-- **Uniform strict PPT / polynomial-time efficiency of `wordTagPKE`**: key generation and
encryption are uniform strict PPT and decryption is deterministic polynomial-time for efficient
parameter schedules. -/
theorem isEfficient_wordTagPKE {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hmbar : ComputableInPolyTime mbar encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hb1 : ComputableInPolyTime b1 encUnary encUnary)
    (hf : ComputableInPolyTime fCoeffs encUnary encBits) :
    (wordTagPKE n mbar w η b1 fCoeffs).IsEfficient where
  keyGen := by
    have := isPPTOn_sampleList
    realize_ppt [wordTagPKE, wordKeyGen]
  encrypt := by
    have := isPPTOn_sampleList
    have := isPPTOn_sampleCenteredBinomial
    have := ComputableInPolyTime.intBin_natCast
    have hcoins : IsPPTOn TagPKE.encTagEncryptInput encEncCoins
        (fun p => sampleEncCoins (n p.1) (mbar p.1) (w p.1) (η p.1) (b1 p.1)) := by
      realize_ppt [sampleEncCoins]
    have hcore : ComputableInPolyTime
        (fun ((κ, pk, tag, μ), coins) =>
          encryptWithCoinsWord (n κ) (mbar κ) (w κ) (b1 κ) (fCoeffs κ) pk tag μ coins)
        (encProd TagPKE.encTagEncryptInput encEncCoins) encBits := by
      realize_ppt [encryptWithCoinsWord, encryptEntryWord, pkCols]
    realize_ppt [wordTagPKE, wordEncrypt]
  decrypt :=
    computableInPolyTime_wordDecryptWithCore
      (hn.comp (by fun_prop)) (hmbar.comp (by fun_prop)) (hw.comp (by fun_prop))
      (ComputableInPolyTime.unary_to_binary.comp (hη.comp (by fun_prop)))
      (ComputableInPolyTime.binary_two_pow.comp (hb1.comp (by fun_prop)))
      (by fun_prop) (by realize_ppt [GaloisRingArith.zero])
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-! ### Certified word-level Decision-LWE reduction (`wordReduction`) -/

private def lweExtractUvec (n w : ℕ) (lweWord : List Bool) : List Bool :=
  (List.range n).flatMap fun i => lowBits w (Cslib.Matrix.binaryEntry (n + 1) w lweWord 0 (i + 1))

private def lweExtractAbar (n mbar w : ℕ) (lweWord : List Bool) : List Bool :=
  (List.range n).flatMap fun i =>
    (List.range mbar).flatMap fun j =>
      lowBits w (Cslib.Matrix.binaryEntry (n + 1) w lweWord (j + 1) (i + 1))

private theorem lweExtractUvec_toBinary {n mbar w : ℕ}
    (M : _root_.Matrix (Fin (mbar + 1)) (Fin n) (ZMod (2 ^ w)))
    (b : Fin (mbar + 1) → ZMod (2 ^ w)) :
    lweExtractUvec n w (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) =
      Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => M 0) :=
  flatMap_lowBits_eq_toBinary_row _ _ fun i => by
    simpa only [Fin.val_zero] using LWE.binaryEntry_toBinary_augmentedMatrix_succ M b 0 i

private theorem lweExtractAbar_toBinary {n mbar w : ℕ}
    (M : _root_.Matrix (Fin (mbar + 1)) (Fin n) (ZMod (2 ^ w)))
    (b : Fin (mbar + 1) → ZMod (2 ^ w)) :
    lweExtractAbar n mbar w (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) =
      Cslib.Matrix.toBinary (_root_.Matrix.of fun i j => M j.succ i) :=
  flatMap_lowBits_eq_toBinary _ _ fun i j => by
    simpa only [Fin.val_succ, _root_.Matrix.of_apply] using
      LWE.binaryEntry_toBinary_augmentedMatrix_succ M b j.succ i

private def smudgedCtEntryWord (n mbar w b1 : ℕ) (lweWord rWord : List Bool)
    (μ : Bool) (e1Raw : List ℕ) (k : ℕ) : ℕ :=
  if k = 0 then
    (Cslib.Matrix.binaryEntry (n + 1) w lweWord 0 0 + μ.toNat * 2 ^ (w - 1)) % 2 ^ w
  else if k - 1 < mbar then
    Cslib.Matrix.binaryEntry (n + 1) w lweWord k 0
  else
    let off := k - 1 - mbar
    let bR := ((List.range mbar).map fun j =>
      if rWord.getD (j * (n * w) + off) false then
        Cslib.Matrix.binaryEntry (n + 1) w lweWord (j + 1) 0
      else 0).sum
    modSub w (e1Raw.getD off 0) (bR + 2 ^ b1)

private def smudgedCtWord (n mbar w b1 : ℕ) (lweWord rWord : List Bool)
    (μ : Bool) (e1Raw : List ℕ) : List Bool :=
  (List.range (pkCols n mbar w)).flatMap fun k =>
    lowBits w (smudgedCtEntryWord n mbar w b1 lweWord rWord μ e1Raw k)

private theorem smudgedCtWord_toBinary {n mbar w b1 : ℕ}
    (M : _root_.Matrix (Fin (mbar + 1)) (Fin n) (ZMod (2 ^ w)))
    (b : Fin (mbar + 1) → ZMod (2 ^ w)) (rWord : List Bool) (μ : Bool) (e1Raw : List ℕ) :
    smudgedCtWord n mbar w b1 (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) rWord μ e1Raw =
      serializeCtBody
        ⟨Sum.elim (fun j => b j.succ)
            (-((fun j => b j.succ) ᵥ* (decodeTrapdoor mbar n w rWord).map Int.cast) +
              (Int.cast ∘ decodeDyadicBox n w b1 e1Raw : _ → ZMod (2 ^ w))),
          b 0 + LWE.encodeBit w μ⟩ := by
  unfold smudgedCtWord serializeCtBody ctToRow
  refine flatMap_lowBits_eq_toBinary_row _ (packRow _ _) fun k => ?_
  unfold smudgedCtEntryWord packRow
  split_ifs with hk0 hk1 hw
  · simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      LWE.encodeBit]
    have h0 := LWE.binaryEntry_toBinary_augmentedMatrix_zero M b 0
    simp only [Fin.val_zero] at h0
    rw [h0]
  · have h := LWE.binaryEntry_toBinary_augmentedMatrix_zero M b ⟨k.val, by omega⟩
    have hsucc : (⟨k.val - 1, hk1⟩ : Fin mbar).succ = ⟨k.val, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    simpa only [Sum.elim_inl, hsucc] using h
  · let r : Fin n := ⟨(k.val - 1 - mbar) / w, rightBlock_div_lt hw hk0 hk1⟩
    let c : Fin w := ⟨(k.val - 1 - mbar) % w, Nat.mod_lt _ hw⟩
    have hoff_eq : r.val * w + c.val = k.val - 1 - mbar := Nat.div_add_mod' _ w
    rw [natCast_modSub]
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Int.cast_pow, Int.cast_ofNat,
      Sum.elim_inr, Pi.add_apply, Pi.neg_apply, _root_.Matrix.vecMul, dotProduct,
      Function.comp_apply, decodeDyadicBox, Int.cast_sub, Int.cast_natCast, ← hoff_eq,
      finProd_div, finProd_mod, Fin.eta]
    rw [natCast_sum_trapdoorMask rWord r c _ (fun j => b j.succ) fun j => by
      simpa only [Fin.val_succ] using LWE.binaryEntry_toBinary_augmentedMatrix_zero M b j.succ]
    ring
  · have hw0 : w = 0 := by omega
    subst hw0
    have : Subsingleton (ZMod (2 ^ 0)) := inferInstanceAs (Subsingleton (ZMod 1))
    exact Subsingleton.elim _ _

private def puncturedOracle (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) (tagWord rWord pkWord : List Bool) (req : Unit × List Bool) :
    StateT Unit ProbComp (List Bool) := fun s =>
  let qTag := undelimit req.2
  let qCt := dropDelimited req.2
  let fl := flLift (w κ) (fCoeffs κ)
  let h0 := GaloisRingArith.neg (w κ) fl (tagBitsToNat (n κ) tagWord)
  pure (if qTag == tagWord then []
    else encSilentOption encBool
      (wordDecryptWithCore (n κ) (mbar κ) (w κ) (η κ) (2 ^ b1 κ) fl h0 rWord pkWord qTag qCt), s)

/-- Caller context for running `A.phase1` inside `wordReduction`. -/
private structure RedPhase1Ctx where
  secParam : ℕ
  tagWord : List Bool
  rWord : List Bool
  pkWord : List Bool
  st0 : List Bool

private enc_structure encRedPhase1Ctx : RedPhase1Ctx where
  secParam : encUnary,
  tagWord : encBits,
  rWord : encBits,
  pkWord : encBits,
  st0 : encBits

attribute [fun_prop] encRedPhase1Ctx_secParam_polyTime encRedPhase1Ctx_tagWord_polyTime
  encRedPhase1Ctx_rWord_polyTime encRedPhase1Ctx_pkWord_polyTime encRedPhase1Ctx_st0_polyTime
  encRedPhase1Ctx_mk_polyTime

/-- Caller context for running `A.phase2` inside `wordReduction`. -/
private structure RedPhase2Ctx where
  secParam : ℕ
  tagWord : List Bool
  rWord : List Bool
  pkWord : List Bool
  st1 : List Bool
  ctWord : List Bool

private enc_structure encRedPhase2Ctx : RedPhase2Ctx where
  secParam : encUnary,
  tagWord : encBits,
  rWord : encBits,
  pkWord : encBits,
  st1 : encBits,
  ctWord : encBits

attribute [fun_prop] encRedPhase2Ctx_secParam_polyTime encRedPhase2Ctx_tagWord_polyTime
  encRedPhase2Ctx_rWord_polyTime encRedPhase2Ctx_pkWord_polyTime encRedPhase2Ctx_st1_polyTime
  encRedPhase2Ctx_ctWord_polyTime encRedPhase2Ctx_mk_polyTime

private def redPhase1 (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (A : WordSelTagAdversary) (ctx : RedPhase1Ctx) : ProbComp (List Bool × Unit) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (puncturedOracle n mbar w η b1 fCoeffs ctx.secParam ctx.tagWord ctx.rWord ctx.pkWord))
    (A.phase1 ctx.secParam ctx.st0 ctx.pkWord)).run ()

private def redPhase2 (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (A : WordSelTagAdversary) (ctx : RedPhase2Ctx) : ProbComp (Bool × Unit) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (puncturedOracle n mbar w η b1 fCoeffs ctx.secParam ctx.tagWord ctx.rWord ctx.pkWord))
    (A.phase2 ctx.secParam ctx.st1 ctx.ctWord)).run ()

/-- Explicit uniform strict-PPT word-level Decision-LWE distinguisher built from any
`WordSelTagAdversary`: commits to `tagWord`, builds the punctured public key `[Abar | -H_{tag} G -
Abar R]` from the `(mbar + 1)`-sample LWE word, answers non-challenge decryption queries via the
Galois-ring trapdoor inverter, embeds the LWE target vector into the smudged challenge ciphertext,
and tests whether the adversary guesses the hidden bit. -/
noncomputable def wordReduction (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (A : WordSelTagAdversary) : Distinguisher := fun κ lweWord => do
  let commitOut ← A.commit κ
  if isValidTagWord (n κ) commitOut.1 then
    let rWord ← BitString.sampleList (mbar κ * (n κ * w κ))
    let fl := flLift (w κ) (fCoeffs κ)
    let negH := frdCols (w κ) fl (GaloisRingArith.neg (w κ) fl (tagBitsToNat (n κ) commitOut.1))
    let pkWord := pkBuildWord (n κ) (mbar κ) (w κ) negH
      (lweExtractUvec (n κ) (w κ) lweWord) (lweExtractAbar (n κ) (mbar κ) (w κ) lweWord) rWord
    let st1 ← redPhase1 n mbar w η b1 fCoeffs A ⟨κ, commitOut.1, rWord, pkWord, commitOut.2⟩
    let μ ← ProbComp.uniform Bool
    let e1Raw ← OracleComp.replicate (n κ * w κ) (ProbComp.sampleBinaryNat (b1 κ + 1))
    let ctWord := smudgedCtWord (n κ) (mbar κ) (w κ) (b1 κ) lweWord rWord μ e1Raw
    let μ' ← redPhase2 n mbar w η b1 fCoeffs A ⟨κ, commitOut.1, rWord, pkWord, st1.1, ctWord⟩
    return (μ'.1 == μ)
  else
    ProbComp.uniform Bool

private theorem isPPTOn_puncturedOracle {α : Type} {encIn : α ↪ List Bool}
    {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hmbar : ComputableInPolyTime mbar encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hb1 : ComputableInPolyTime b1 encUnary encUnary)
    (hf : ComputableInPolyTime fCoeffs encUnary encBits)
    {secParam : α → ℕ} {tagWord rWord pkWord : α → List Bool}
    (hsec : ComputableInPolyTime secParam encIn encUnary)
    (htag : ComputableInPolyTime tagWord encIn encBits)
    (hr : ComputableInPolyTime rWord encIn encBits)
    (hpk : ComputableInPolyTime pkWord encIn encBits) :
    IsPPTOn (encHandlerCall encIn (encFinEnum Unit) encUnit) (encProd encBits encUnit)
      (fun p => puncturedOracle n mbar w η b1 fCoeffs (secParam p.1) (tagWord p.1) (rWord p.1)
        (pkWord p.1) p.2.1 p.2.2) := by
  have hBe : ComputableInPolyTime (fun p : α × (Unit × List Bool) × Unit => η (secParam p.1))
      (encHandlerCall encIn (encFinEnum Unit) encUnit) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (hη.comp (hsec.comp (by fun_prop)))
  have hB1 : ComputableInPolyTime (fun p : α × (Unit × List Bool) × Unit => 2 ^ b1 (secParam p.1))
      (encHandlerCall encIn (encFinEnum Unit) encUnit) encNat :=
    ComputableInPolyTime.binary_two_pow.comp (hb1.comp (hsec.comp (by fun_prop)))
  have := ComputableInPolyTime.undelimit
  have := ComputableInPolyTime.dropDelimited
  realize_ppt [puncturedOracle]

private theorem isPPTOn_redPhase1 {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hmbar : ComputableInPolyTime mbar encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hb1 : ComputableInPolyTime b1 encUnary encUnary)
    (hf : ComputableInPolyTime fCoeffs encUnary encBits)
    {A : WordSelTagAdversary} (hA : A.IsPPT) :
    IsPPTOn encRedPhase1Ctx (encProd encBits encUnit) (redPhase1 n mbar w η b1 fCoeffs A) :=
  hA.phase1.run_interpret_preprocess_of_finite (input := encRedPhase1Ctx)
    (operationEncoding := encFinEnum Unit) (stateEncoding := encUnit)
    (prepare := fun ctx => (ctx.secParam, ctx.st0, ctx.pkWord))
    (initial := fun _ => ()) (by realize_ppt)
    (isPPTOn_puncturedOracle hn hmbar hw hη hb1 hf (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop))
    (ComputableInPolyTime.const ())

private theorem isPPTOn_redPhase2 {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hmbar : ComputableInPolyTime mbar encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hb1 : ComputableInPolyTime b1 encUnary encUnary)
    (hf : ComputableInPolyTime fCoeffs encUnary encBits)
    {A : WordSelTagAdversary} (hA : A.IsPPT) :
    IsPPTOn encRedPhase2Ctx (encProd encBool encUnit) (redPhase2 n mbar w η b1 fCoeffs A) :=
  hA.phase2.run_interpret_preprocess_of_finite (input := encRedPhase2Ctx)
    (operationEncoding := encFinEnum Unit) (stateEncoding := encUnit)
    (prepare := fun ctx => (ctx.secParam, ctx.st1, ctx.ctWord))
    (initial := fun _ => ()) (by realize_ppt)
    (isPPTOn_puncturedOracle hn hmbar hw hη hb1 hf (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop))
    (ComputableInPolyTime.const ())

/-- **Uniform strict-PPT efficiency witness for `wordReduction`**: for efficient parameter schedules
and any uniform strict oracle-PPT `WordSelTagAdversary`, `wordReduction` is a uniform strict-PPT
word-level Decision-LWE distinguisher. -/
theorem isPPT_wordReduction {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hmbar : ComputableInPolyTime mbar encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hb1 : ComputableInPolyTime b1 encUnary encUnary)
    (hf : ComputableInPolyTime fCoeffs encUnary encBits)
    {A : WordSelTagAdversary} (hA : A.IsPPT) :
    IsPPT encBool (wordReduction n mbar w η b1 fCoeffs A) := by
  have := hA.commit
  have := isPPTOn_sampleList
  have := isPPTOn_redPhase1 hn hmbar hw hη hb1 hf hA
  have := isPPTOn_redPhase2 hn hmbar hw hη hb1 hf hA
  realize_ppt [wordReduction, lweExtractUvec, lweExtractAbar, smudgedCtWord, smudgedCtEntryWord,
    pkCols]

/-! ### Exact bridge to typed `mp12Scheme` and `mp12Reduction` -/

private def defaultNonzeroTag {n : ℕ} {bits : List Bool} (hdeg : bits.length = n)
    (hirr : Irreducible (polyOfBits bits)) : {u : Fin n → ZMod 2 // u ≠ 0} :=
  have hn : 0 < n := by
    rw [← hdeg, ← polyOfBits_natDegree bits]
    exact natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hirr)
  ⟨fun i => if i.val = 0 then 1 else 0, fun h => by
    have h0 := congrFun h ⟨0, hn⟩
    simp at h0⟩

private noncomputable def liftFunctionOracleComp {n mbar w : ℕ} {α : Type}
    (prog : FunctionOracleComp Unit α) :
    ProbOracleComp (fun _ : {u : Fin n → ZMod 2 // u ≠ 0} × CtBody n mbar w => Option Bool) α :=
  ProbOracleComp.simulate
    (fun req : Unit × List Bool =>
      let qTag := undelimit req.2
      let qCt := dropDelimited req.2
      if h : isValidTagWord n qTag = true ∧ qCt.length = pkCols n mbar w * w then
        encSilentOption encBool <$>
          ProbOracleComp.query
            (⟨decodeTag n qTag, decodeTag_ne_zero_of_isValidTagWord h.1⟩,
              decodeCtBody n mbar w qCt)
      else pure [])
    prog

private noncomputable def typedSelTagAdv (n mbar w : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (A : WordSelTagAdversary) (κ : ℕ) (hdeg : (fCoeffs κ).length = n κ)
    (hirr : Irreducible (polyOfBits (fCoeffs κ))) :
    TagPKE.SelTagAdversary (PublicKey (n κ) (mbar κ) (w κ))
      {u : Fin (n κ) → ZMod 2 // u ≠ 0} (CtBody (n κ) (mbar κ) (w κ)) where
  St := Option (List Bool × List Bool)
  commit := do
    let out ← A.commit κ
    if h : isValidTagWord (n κ) out.1 = true then
      return (⟨decodeTag (n κ) out.1, decodeTag_ne_zero_of_isValidTagWord h⟩, some out)
    else
      return (defaultNonzeroTag hdeg hirr, none)
  phase1 st0 pk :=
    match st0 with
    | none => pure none
    | some pair =>
      (fun st1 => some (pair.1, st1)) <$>
        liftFunctionOracleComp (n := n κ) (mbar := mbar κ) (w := w κ)
          (A.phase1 κ pair.2 (serializePublicKey pk))
  phase2 st1 ct :=
    match st1 with
    | none => ProbOracleComp.sample (ProbComp.uniform Bool)
    | some pair =>
      liftFunctionOracleComp (n := n κ) (mbar := mbar κ) (w := w κ)
        (A.phase2 κ pair.2 (serializeCtBody ct))

private theorem run_liftFunctionOracleComp {n mbar w : ℕ} {α : Type}
    (prog : FunctionOracleComp Unit α)
    (O : {u : Fin n → ZMod 2 // u ≠ 0} × CtBody n mbar w → Option Bool)
    (f : Unit × List Bool → List Bool)
    (hf : ∀ req : Unit × List Bool,
      let qTag := undelimit req.2
      let qCt := dropDelimited req.2
      f req = if h : isValidTagWord n qTag = true ∧ qCt.length = pkCols n mbar w * w then
        encSilentOption encBool
          (O (⟨decodeTag n qTag, decodeTag_ne_zero_of_isValidTagWord h.1⟩,
            decodeCtBody n mbar w qCt))
      else []) :
    (liftFunctionOracleComp (n := n) (mbar := mbar) (w := w) prog).run (fun q => pure (O q)) =
      Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req (s : Unit) => pure (f req, s))) prog).run () := by
  have hlift : (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (fun req (s : Unit) => pure (f req, s))) prog).run () =
      (·, ()) <$> prog.run (fun req => pure (f req)) :=
    ProbOracleComp.runState_lift prog (fun req => pure (f req)) ()
  rw [hlift]
  simp only [Functor.map_map, id_map', liftFunctionOracleComp, ProbOracleComp.run_simulate]
  congr 1
  funext req
  rw [hf req]
  split_ifs with h
  · simp [ProbOracleComp.run_map, ProbOracleComp.run_query]
  · rfl

private theorem functionOracle_matches {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool} {κ : ℕ}
    (hw : 1 ≤ w κ) (hdeg : (fCoeffs κ).length = n κ)
    (hirr : Irreducible (polyOfBits (fCoeffs κ)))
    {tagWord : List Bool} (htag : isValidTagWord (n κ) tagWord = true)
    (h0Coeffs : List ℕ) (H0 : _root_.Matrix (Fin (n κ)) (Fin (n κ)) (ZMod (2 ^ w κ)))
    (hH0 : frdMatrixOfCols (w κ) (n κ) (frdCols (w κ) (flLift (w κ) (fCoeffs κ)) h0Coeffs) = H0)
    (hunit_ne : ∀ u : Fin (n κ) → ZMod 2, u ≠ 0 → u ≠ decodeTag (n κ) tagWord →
      IsUnit (H0 + frdMatrix (w κ) (polyOfBits (fCoeffs κ)) u))
    (rWord : List Bool) (pk : PublicKey (n κ) (mbar κ) (w κ)) (req : Unit × List Bool) :
    let qTag := undelimit req.2
    let qCt := dropDelimited req.2
    (if qTag == tagWord then []
      else encSilentOption encBool
        (wordDecryptWithCore (n κ) (mbar κ) (w κ) (η κ) (2 ^ b1 κ)
          (flLift (w κ) (fCoeffs κ)) h0Coeffs rWord (serializePublicKey pk) qTag qCt)) =
    if h : isValidTagWord (n κ) qTag = true ∧ qCt.length = pkCols (n κ) (mbar κ) (w κ) * w κ then
      encSilentOption encBool
        (if (⟨decodeTag (n κ) qTag, decodeTag_ne_zero_of_isValidTagWord h.1⟩ :
              {u : Fin (n κ) → ZMod 2 // u ≠ 0}) =
            ⟨decodeTag (n κ) tagWord, decodeTag_ne_zero_of_isValidTagWord htag⟩ then none
          else mp12DecryptWith (wordParams n mbar w η b1 fCoeffs κ) H0
            (decodeTrapdoor (mbar κ) (n κ) (w κ) rWord) pk (decodeTag (n κ) qTag)
            (decodeCtBody (n κ) (mbar κ) (w κ) qCt))
    else [] := by
  intro qTag qCt
  by_cases hvalid : isValidTagWord (n κ) qTag = true ∧
      qCt.length = pkCols (n κ) (mbar κ) (w κ) * w κ
  · rw [dite_eq_left hvalid]
    by_cases hsame : qTag = tagWord
    · subst hsame
      simp
    · have hneq : decodeTag (n κ) qTag ≠ decodeTag (n κ) tagWord := fun heq =>
        hsame (decodeTag_inj_of_isValidTagWord hvalid.1 htag heq)
      have hsub_ne : (⟨decodeTag (n κ) qTag, decodeTag_ne_zero_of_isValidTagWord hvalid.1⟩ :
            {u : Fin (n κ) → ZMod 2 // u ≠ 0}) ≠
          ⟨decodeTag (n κ) tagWord, decodeTag_ne_zero_of_isValidTagWord htag⟩ :=
        fun h => hneq (congrArg Subtype.val h)
      have hunit : IsUnit (frdMatrixOfCols (w κ) (n κ)
            (frdCols (w κ) (flLift (w κ) (fCoeffs κ)) h0Coeffs) +
          frdMatrix (w κ) (polyOfBits (fCoeffs κ)) (decodeTag (n κ) qTag)) := by
        rw [hH0]
        exact hunit_ne _ (decodeTag_ne_zero_of_isValidTagWord hvalid.1) hneq
      simp only [beq_eq_false_iff_ne.mpr hsame, Bool.false_eq_true, ↓reduceIte, hsub_ne]
      have hdec := wordDecryptWithCore_eq (wordParams n mbar w η b1 fCoeffs κ) hw hdeg rfl hirr
        h0Coeffs rWord (serializePublicKey pk) qTag qCt hvalid.1 hvalid.2 hunit
      rw [hH0, decodePublicKey_serializePublicKey] at hdec
      exact congrArg (encSilentOption encBool) hdec
  · rw [dite_eq_right hvalid]
    by_cases hsame : qTag == tagWord
    · simp [hsame]
    · simp only [hsame, Bool.false_eq_true, ↓reduceIte, wordDecryptWithCore]
      have hbad : (!isValidTagWord (n κ) qTag ||
          qCt.length != pkCols (n κ) (mbar κ) (w κ) * w κ) = true := by
        cases h1 : isValidTagWord (n κ) qTag <;>
          cases h2 : (qCt.length == pkCols (n κ) (mbar κ) (w κ) * w κ)
        all_goals simp_all
      simp [hbad]

private theorem eval_liftFunctionOracleComp_word {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool}
    {κ : ℕ} {α : Type} (hw : 1 ≤ w κ) (hdeg : (fCoeffs κ).length = n κ)
    (hirr : Irreducible (polyOfBits (fCoeffs κ)))
    {tagWord : List Bool} (htag : isValidTagWord (n κ) tagWord = true)
    (h0Coeffs : List ℕ) (H0 : _root_.Matrix (Fin (n κ)) (Fin (n κ)) (ZMod (2 ^ w κ)))
    (hH0 : frdMatrixOfCols (w κ) (n κ) (frdCols (w κ) (flLift (w κ) (fCoeffs κ)) h0Coeffs) = H0)
    (hunit_ne : ∀ u : Fin (n κ) → ZMod 2, u ≠ 0 → u ≠ decodeTag (n κ) tagWord →
      IsUnit (H0 + frdMatrix (w κ) (polyOfBits (fCoeffs κ)) u))
    (Rbool : _root_.Matrix (Fin (mbar κ)) (Fin (n κ) × Fin (w κ)) Bool)
    (pk : PublicKey (n κ) (mbar κ) (w κ)) (prog : FunctionOracleComp Unit α) :
    ProbComp.eval ((liftFunctionOracleComp (n := n κ) (mbar := mbar κ) (w := w κ) prog).run
        fun q => pure (if q.1 = ⟨decodeTag (n κ) tagWord, decodeTag_ne_zero_of_isValidTagWord htag⟩
          then none else mp12DecryptWith (wordParams n mbar w η b1 fCoeffs κ) H0
            (Rbool.map fun b => (b.toNat : ℤ)) pk q.1.val q.2)) =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req (s : Unit) => pure (if undelimit req.2 == tagWord then []
            else encSilentOption encBool
              (wordDecryptWithCore (n κ) (mbar κ) (w κ) (η κ) (2 ^ b1 κ)
                (flLift (w κ) (fCoeffs κ)) h0Coeffs (serializeTrapdoorBool Rbool)
                (serializePublicKey pk) (undelimit req.2) (dropDelimited req.2)), s)))
        prog).run ())).map Prod.fst := by
  have hor := functionOracle_matches (n := n) (mbar := mbar) (w := w) (η := η) (b1 := b1)
    (fCoeffs := fCoeffs) hw hdeg hirr htag h0Coeffs H0 hH0 hunit_ne
    (serializeTrapdoorBool Rbool) pk
  have hrun := congrArg ProbComp.eval (run_liftFunctionOracleComp (n := n κ) (mbar := mbar κ)
    (w := w κ) prog
    (fun q => if q.1 = ⟨decodeTag (n κ) tagWord, decodeTag_ne_zero_of_isValidTagWord htag⟩
      then none else mp12DecryptWith (wordParams n mbar w η b1 fCoeffs κ) H0
        (decodeTrapdoor (mbar κ) (n κ) (w κ) (serializeTrapdoorBool Rbool)) pk q.1.val q.2)
    (fun req => if undelimit req.2 == tagWord then [] else encSilentOption encBool
      (wordDecryptWithCore (n κ) (mbar κ) (w κ) (η κ) (2 ^ b1 κ)
        (flLift (w κ) (fCoeffs κ)) h0Coeffs (serializeTrapdoorBool Rbool)
        (serializePublicKey pk) (undelimit req.2) (dropDelimited req.2)))
    hor)
  rwa [ProbComp.eval_map, decodeTrapdoor_serializeTrapdoorBool] at hrun

private theorem eval_trapS_wordParams (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool) (κ : ℕ) :
    ProbComp.eval (wordParams n mbar w η b1 fCoeffs κ).trapS =
      (PMF.uniformOfFintype (_root_.Matrix (Fin (mbar κ)) (Fin (n κ) × Fin (w κ)) Bool)).map
        fun M => M.map fun b => (b.toNat : ℤ) := by
  simp [wordParams, sampleBinaryTrapdoor]

private theorem uniform_bool_bind_beq {α : Type*} (p : PMF α) (f : α → Bool) :
    ((PMF.uniformOfFintype Bool).bind fun μ => p.bind fun a => PMF.pure (f a == μ)) =
      PMF.uniformOfFintype Bool := by
  simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
    Game.uniform_bool_bind_map_beq_const (p.map f)

private theorem uniform_bool_bind_beq_self :
    ((PMF.uniformOfFintype Bool).bind fun μ =>
      (PMF.uniformOfFintype Bool).bind fun a => PMF.pure (a == μ)) =
      PMF.uniformOfFintype Bool :=
  uniform_bool_bind_beq (PMF.uniformOfFintype Bool) id

private theorem puncturedOracle_eq (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) (tagWord rWord pkWord : List Bool) :
    puncturedOracle n mbar w η b1 fCoeffs κ tagWord rWord pkWord = fun req (s : Unit) =>
      pure (if undelimit req.2 == tagWord then [] else encSilentOption encBool
        (wordDecryptWithCore (n κ) (mbar κ) (w κ) (η κ) (2 ^ b1 κ) (flLift (w κ) (fCoeffs κ))
          (GaloisRingArith.neg (w κ) (flLift (w κ) (fCoeffs κ)) (tagBitsToNat (n κ) tagWord))
          rWord pkWord (undelimit req.2) (dropDelimited req.2)), s) := rfl

private theorem eval_wordReduction_toBinary (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (A : WordSelTagAdversary) (κ : ℕ) (hw : 1 ≤ w κ) (hdeg : (fCoeffs κ).length = n κ)
    (hirr : Irreducible (polyOfBits (fCoeffs κ)))
    (M : _root_.Matrix (Fin (mbar κ + 1)) (Fin (n κ)) (ZMod (2 ^ w κ)))
    (b : Fin (mbar κ + 1) → ZMod (2 ^ w κ)) :
    ProbComp.eval (wordReduction n mbar w η b1 fCoeffs A κ
        (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b))) =
      ProbComp.eval (mp12Reduction (wordParams n mbar w η b1 fCoeffs κ)
        (typedSelTagAdv n mbar w fCoeffs A κ hdeg hirr) M b) := by
  simp only [wordReduction, mp12Reduction, typedSelTagAdv, pmf_norm]
  peel_binds commitOut
  by_cases htag : isValidTagWord (n κ) commitOut.1 = true
  · simp only [htag, ↓reduceIte, ↓reduceDIte, eval_sampleList_trapdoor, eval_trapS_wordParams,
      pmf_norm, Function.comp_def]
    peel_binds Rbool
    have hneg : frdMatrixOfCols (w κ) (n κ)
        (frdCols (w κ) (flLift (w κ) (fCoeffs κ))
          (GaloisRingArith.neg (w κ) (flLift (w κ) (fCoeffs κ))
            (tagBitsToNat (n κ) commitOut.1))) =
        -frdMatrix (w κ) (polyOfBits (fCoeffs κ)) (decodeTag (n κ) commitOut.1) := by
      rw [frdMatrixOfCols_neg hw ((length_flLift _ _).trans hdeg), frdMatrixOfCols_tagBits hw hdeg]
    have hunit_ne : ∀ u : Fin (n κ) → ZMod 2, u ≠ 0 → u ≠ decodeTag (n κ) commitOut.1 →
        IsUnit (-frdMatrix (w κ) (polyOfBits (fCoeffs κ)) (decodeTag (n κ) commitOut.1) +
          frdMatrix (w κ) (polyOfBits (fCoeffs κ)) u) := fun u _ hneq => by
      rw [neg_add_eq_sub]
      exact frdMatrix_sub_isUnit hirr ((polyOfBits_natDegree _).trans hdeg) hneq
    rw [lweExtractUvec_toBinary, lweExtractAbar_toBinary, pkBuildWord_eq, hneg,
      decodeTrapdoor_serializeTrapdoorBool]
    simp only [show (wordParams n mbar w η b1 fCoeffs κ).f = polyOfBits (fCoeffs κ) from rfl]
    set pk : PublicKey (n κ) (mbar κ) (w κ) :=
      ⟨taggedMatrix (w κ) (_root_.Matrix.of fun i j => M j.succ i)
        (Rbool.map fun b => (b.toNat : ℤ))
        (-frdMatrix (w κ) (polyOfBits (fCoeffs κ)) (decodeTag (n κ) commitOut.1)), M 0⟩
    rw [ProbOracleComp.run_map, ProbComp.eval_map, PMF.bind_map,
      eval_liftFunctionOracleComp_word (n := n) (mbar := mbar) (w := w) (η := η) (b1 := b1)
        (fCoeffs := fCoeffs) hw hdeg hirr htag _ _ hneg hunit_ne Rbool pk _,
      PMF.bind_map]
    dsimp only [redPhase1, Function.comp_def]
    rw [puncturedOracle_eq]
    peel_binds st1 μ
    rw [show (wordParams n mbar w η b1 fCoeffs κ).e1S =
        sampleDyadicBox (Fin (n κ) × Fin (w κ)) (b1 κ) from rfl,
      ← eval_decodeDyadicBox (n κ) (w κ) (b1 κ), PMF.bind_map]
    dsimp only [Function.comp_def]
    peel_binds e1Raw
    rw [smudgedCtWord_toBinary, decodeTrapdoor_serializeTrapdoorBool]
    set ct : CtBody (n κ) (mbar κ) (w κ) :=
      ⟨Sum.elim (fun j => b j.succ)
          (-((fun j => b j.succ) ᵥ* (Rbool.map fun b => (b.toNat : ℤ)).map Int.cast) +
            (Int.cast ∘ decodeDyadicBox (n κ) (w κ) (b1 κ) e1Raw : _ → ZMod (2 ^ w κ))),
        b 0 + LWE.encodeBit (w κ) μ⟩
    change _ = ((liftFunctionOracleComp (n := n κ) (mbar := mbar κ) (w := w κ)
        (A.phase2 κ st1.1 (serializeCtBody ct))).run _).eval.bind _
    rw [eval_liftFunctionOracleComp_word (n := n) (mbar := mbar) (w := w) (η := η) (b1 := b1)
        (fCoeffs := fCoeffs) hw hdeg hirr htag _ _ hneg hunit_ne Rbool pk _,
      PMF.bind_map]
    dsimp only [redPhase2, Function.comp_def]
    rw [puncturedOracle_eq]
  · simp only [htag, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, ProbOracleComp.run_pure,
      ProbOracleComp.run_sample, pmf_norm, ProbComp.eval_uniform, PMF.bind_const,
      uniform_bool_bind_beq_self]

private theorem eval_wordSelTagGame_eq (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (A : WordSelTagAdversary) (κ : ℕ) (hw : 1 ≤ w κ) (hdeg : (fCoeffs κ).length = n κ)
    (hirr : Irreducible (polyOfBits (fCoeffs κ))) :
    ProbComp.eval ((wordTagPKE n mbar w η b1 fCoeffs).selTagGame A κ) =
      ProbComp.eval ((mp12Scheme (wordParams n mbar w η b1 fCoeffs κ)).selTagGame
        (typedSelTagAdv n mbar w fCoeffs A κ hdeg hirr)) := by
  simp only [WordTagPKE.selTagGame, TagPKE.selTagGame, wordTagPKE, mp12Scheme, typedSelTagAdv,
    wordKeyGen, mp12KeyGen, ProbComp.eval_bind, eval_sampleList_matrix, eval_sampleList_trapdoor]
  simp only [eval_sampleList_vec, pmf_norm, ProbComp.eval_uniform, Function.comp_def]
  peel_binds commitOut
  by_cases htag : isValidTagWord (n κ) commitOut.1 = true
  · simp only [htag, ↓reduceDIte, eval_trapS_wordParams, pmf_norm, Function.comp_def]
    peel_binds Abar Rbool uvec
    have hlen : (flLift (w κ) (fCoeffs κ)).length = n κ := (length_flLift _ _).trans hdeg
    have hunit_ne : ∀ u : Fin (n κ) → ZMod 2, u ≠ 0 → u ≠ decodeTag (n κ) commitOut.1 →
        IsUnit (0 + frdMatrix (w κ) (polyOfBits (fCoeffs κ)) u) := fun u hu0 _ => by
      rw [zero_add]
      exact frdMatrix_isUnit hirr ((polyOfBits_natDegree _).trans hdeg) hu0
    rw [pkBuildWord_eq, frdMatrixOfCols_nil, decodeTrapdoor_serializeTrapdoorBool]
    set pk : PublicKey (n κ) (mbar κ) (w κ) :=
      ⟨taggedMatrix (w κ) Abar (Rbool.map fun b => (b.toNat : ℤ)) 0, uvec⟩
    have hso : (wordTagPKE n mbar w η b1 fCoeffs).selTagOracle κ (serializeTrapdoorBool Rbool)
        (serializePublicKey pk) commitOut.1 = fun req (s : Unit) =>
        pure (if undelimit req.2 == commitOut.1 then [] else encSilentOption encBool
          (wordDecryptWithCore (n κ) (mbar κ) (w κ) (η κ) (2 ^ b1 κ) (flLift (w κ) (fCoeffs κ))
            (GaloisRingArith.zero (flLift (w κ) (fCoeffs κ))) (serializeTrapdoorBool Rbool)
            (serializePublicKey pk) (undelimit req.2) (dropDelimited req.2)), s) := rfl
    have hp1 := eval_liftFunctionOracleComp_word (n := n) (mbar := mbar) (w := w)
      (η := η) (b1 := b1)
      (fCoeffs := fCoeffs) hw hdeg hirr htag (GaloisRingArith.zero (flLift (w κ) (fCoeffs κ))) 0
      (frdMatrixOfCols_zero hw hlen) hunit_ne Rbool pk
      (A.phase1 κ commitOut.2 (serializePublicKey pk))
    rw [ProbOracleComp.run_map, ProbComp.eval_map, PMF.bind_map]
    dsimp only [TagPKE.restrictedDec, mp12Decrypt, Function.comp_def]
    rw [hp1, PMF.bind_map, ← wordTagPKE, hso]
    dsimp only [Function.comp_def]
    peel_binds st1 μ
    rw [eval_wordEncrypt_valid hw hdeg (serializePublicKey pk) htag μ,
      decodePublicKey_serializePublicKey, PMF.bind_map]
    dsimp only [Function.comp_def]
    peel_binds ct
    have hp2 := eval_liftFunctionOracleComp_word (n := n) (mbar := mbar) (w := w)
      (η := η) (b1 := b1)
      (fCoeffs := fCoeffs) hw hdeg hirr htag (GaloisRingArith.zero (flLift (w κ) (fCoeffs κ))) 0
      (frdMatrixOfCols_zero hw hlen) hunit_ne Rbool pk
      (A.phase2 κ st1.1 (serializeCtBody ct))
    rw [hp2, PMF.bind_map]
    rfl
  · simp only [htag, ↓reduceDIte, wordEncrypt, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.run_pure, ProbOracleComp.run_sample, pmf_norm, ProbComp.eval_uniform,
      uniform_bool_bind_beq _ Prod.fst, uniform_bool_bind_beq_self, PMF.bind_const]

/-! ### Leftover-hash regularity, concrete bound, and asymptotic security -/

private theorem eval_mp12ErrS_wordParams (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) :
    ProbComp.eval (mp12ErrS (wordParams n mbar w η b1 fCoeffs κ)) =
      PMF.pi fun _ : Fin (mbar κ + 1) => LWE.noiseLaw (w κ) (η κ) := by
  rw [PMF.pi_fin_succ (mbar κ) (LWE.noiseLaw (w κ) (η κ)),
    ← LWE.eval_errorVector_mod (mbar κ) (w κ) (η κ)]
  simp only [mp12ErrS, wordParams, LWE.noiseLaw, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_map, Function.comp_def]
  pmf_swap

/-- Concrete per-parameter selective-tag weak CCA advantage bound for `wordTagPKE` in terms of
leftover-hash regularity (`lhlBound`), dyadic smudging, and the Decision-LWE distinguishing
advantage of `wordReduction`. -/
theorem word_selTagAdvantage_le (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (A : WordSelTagAdversary) (κ : ℕ)
    (hdeg : (fCoeffs κ).length = n κ)
    (hirr : Irreducible (polyOfBits (fCoeffs κ)))
    (hmargin : 4 * (2 ^ b1 κ + mbar κ * η κ) < 2 ^ w κ) :
    Game.guessingAdvantage (ProbComp.eval ((wordTagPKE n mbar w η b1 fCoeffs).selTagGame A κ)) ≤
      2 * lhlBound (n κ) (mbar κ) (w κ) +
        (((n κ * w κ * (mbar κ * η κ) : ℕ) : ℝ≥0) / (2 ^ (b1 κ + 1) : ℕ)) +
        Game.advantage
          (distinguishingGame
            (LWE.realEnsemble n (fun k => mbar k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) κ)
            (wordReduction n mbar w η b1 fCoeffs A κ))
          (distinguishingGame (LWE.uniformEnsemble n (fun k => mbar k + 1) w κ)
            (wordReduction n mbar w η b1 fCoeffs A κ)) := by
  have hw : 1 ≤ w κ := one_le_of_margin hmargin
  rcases Nat.eq_zero_or_pos (mbar κ) with hmbar0 | hmbar_pos
  · have hn_pos : 1 ≤ n κ := by
      rw [← hdeg, ← polyOfBits_natDegree (fCoeffs κ)]
      exact natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hirr)
    have hlhl1 : (1 : ℝ≥0) ≤ 2 * lhlBound (n κ) (mbar κ) (w κ) := by
      rw [hmbar0, lhlBound, pow_zero, div_one, mul_div_cancel₀ _ two_ne_zero]
      simpa only [one_mul, NNReal.sqrt_one] using mul_le_mul'
        (by exact_mod_cast Nat.mul_pos hn_pos hw : (1 : ℝ≥0) ≤ ((n κ * w κ : ℕ) : ℝ≥0))
        (NNReal.sqrt_le_sqrt.mpr (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2)))
    exact ((Game.advantage_le_one _ _).trans hlhl1).trans (le_add_of_le_left le_self_add)
  have hmargin_e : 4 * η κ < 2 ^ w κ :=
    calc 4 * η κ ≤ 4 * (mbar κ * η κ) :=
          Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ hmbar_pos)
      _ ≤ 4 * (2 ^ b1 κ + mbar κ * η κ) := Nat.mul_le_mul_left 4 (Nat.le_add_left _ _)
      _ < 2 ^ w κ := hmargin
  have hV := wordParams_valid hdeg hirr hmargin hmargin_e
  let smudge : ℝ≥0 := ((n κ * w κ * (mbar κ * η κ) : ℕ) : ℝ≥0) / (2 ^ (b1 κ + 1) : ℕ)
  have hsmudge : ∀ t : Fin (n κ) × Fin (w κ) → ℤ,
      (∀ p, (t p).natAbs ≤ mbar κ * 1 * (wordParams n mbar w η b1 fCoeffs κ).Be) →
      CloseTo ((ProbComp.eval (wordParams n mbar w η b1 fCoeffs κ).e1S).map (· + t))
        (ProbComp.eval (wordParams n mbar w η b1 fCoeffs κ).e1S) (smudge : ℝ≥0∞) := fun t ht => by
    simpa only [wordParams, smudge, Fintype.card_prod, Fintype.card_fin, mul_one] using
      dyadicSmudging_closeTo (ι := Fin (n κ) × Fin (w κ)) (b1 κ) t (T := mbar κ * η κ)
        (by simpa [wordParams] using ht)
  have hbound := mp12_selTagAdvantage_le (wordParams n mbar w η b1 fCoeffs κ) hV
    (typedSelTagAdv n mbar w fCoeffs A κ hdeg hirr)
    (closeTo_lhlReal_of_binaryTrapdoor (wordParams n mbar w η b1 fCoeffs κ) rfl) hsmudge
  simpa only [TagPKE.selTagAdvantage, LWE.advantage, LWE.distinguishingGame_realEnsemble,
    LWE.distinguishingGame_uniformEnsemble, ← eval_mp12ErrS_wordParams n mbar w η b1 fCoeffs κ,
    LWE.realGame, LWE.eval_realExperiment, LWE.randomGame, LWE.eval_randomExperiment,
    LWE.Distinguisher.ofWords, ← eval_wordSelTagGame_eq n mbar w η b1 fCoeffs A κ hw hdeg hirr,
    eval_wordReduction_toBinary n mbar w η b1 fCoeffs A κ hw hdeg hirr] using hbound

/-- Intermediate step toward a selective-tag weak CCA ([Kiltz2006], Section 3.2) variant of
[MicciancioPeikert2012], Section 6.3, Theorem 6.3 (p. 36, proof pp. 36–37 in IACR ePrint 2011/501),
formalizing the Dual-Regev, Gaussian-free, single-bit `uvec` variant with uniform `{0, 1}`
trapdoors, centered-binomial LWE noise, and dyadic-box interval smudging in place of coset encoding
and Gaussians (tracked under `#5293`, `#13172`).

For efficient parameter schedules eventually satisfying FRD degree/irreducibility, the inversion
margin, leftover-hash surplus `w κ * n κ + 2 * κ ≤ mbar κ`, and smudging width `κ ≤ b1 κ`, standard
`DecisionLWE` with `mbar + 1` samples and noise law `LWE.noiseLaw w η` implies
`(wordTagPKE n mbar w η b1 fCoeffs).SelTagCCA`. -/
theorem selTagCCA_of_decisionLWE {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hmbar : ComputableInPolyTime mbar encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hb1 : ComputableInPolyTime b1 encUnary encUnary)
    (hf : ComputableInPolyTime fCoeffs encUnary encBits)
    (hdeg : ∀ᶠ κ in atTop, (fCoeffs κ).length = n κ)
    (hirr : ∀ᶠ κ in atTop, Irreducible (polyOfBits (fCoeffs κ)))
    (hmargin : ∀ᶠ κ in atTop, 4 * (2 ^ b1 κ + mbar κ * η κ) < 2 ^ w κ)
    (hLHL : ∀ᶠ κ in atTop, w κ * n κ + 2 * κ ≤ mbar κ)
    (hSmudge : ∀ᶠ κ in atTop, κ ≤ b1 κ)
    (hLWE : DecisionLWE n (fun κ => mbar κ + 1) w (fun κ => LWE.noiseLaw (w κ) (η κ))) :
    (wordTagPKE n mbar w η b1 fCoeffs).SelTagCCA := by
  intro A hA
  have hsource := hLWE.encoded (wordReduction n mbar w η b1 fCoeffs A)
    (isPPT_wordReduction hn hmbar hw hη hb1 hf hA)
  have hnw : PolynomiallyBounded (fun κ => n κ * w κ) :=
    hn.polynomiallyBounded.mul hw.polynomiallyBounded
  have hlhlNeg : Negligible (fun κ => lhlBound (n κ) (mbar κ) (w κ)) :=
    negligible_lhlBound hnw hLHL
  have hnum : PolynomiallyBounded (fun κ => n κ * w κ * (mbar κ * η κ)) :=
    hnw.mul (hmbar.polynomiallyBounded.mul hη.polynomiallyBounded)
  have hsmudgeNeg := hnum.negligible_div_two_pow
  have hle : ∀ᶠ κ in atTop,
      Game.guessingAdvantage (ProbComp.eval ((wordTagPKE n mbar w η b1 fCoeffs).selTagGame A κ)) ≤
        2 * lhlBound (n κ) (mbar κ) (w κ) +
          (((n κ * w κ * (mbar κ * η κ) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) +
          Game.advantage
            (distinguishingGame
              (LWE.realEnsemble n (fun k => mbar k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) κ)
              (wordReduction n mbar w η b1 fCoeffs A κ))
            (distinguishingGame (LWE.uniformEnsemble n (fun k => mbar k + 1) w κ)
              (wordReduction n mbar w η b1 fCoeffs A κ)) := by
    filter_upwards [hdeg, hirr, hmargin, hSmudge] with κ hd hi hm hs
    refine (word_selTagAdvantage_le n mbar w η b1 fCoeffs A κ hd hi hm).trans ?_
    have hpow : (2 : ℝ≥0) ^ κ ≤ (2 ^ (b1 κ + 1) : ℕ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : κ ≤ b1 κ + 1)
    gcongr
  negligible eventually hle

/-- Intermediate step toward IND-CCA2 security of the CHK-transformed word-level Dual-Regev,
Gaussian-free, single-bit MP12 variant (composing `selTagCCA_of_decisionLWE` with
`TagPKE.word_indcca2`; after [MicciancioPeikert2012], Section 6.3, p. 34 and Theorem 6.3, p. 36;
[CanettiHaleviKatz2004], Section 3, Theorem 1; [Kiltz2006], Section 4.1, Theorem 1; tracked under
`#5293`, `#13172`).

Under standard `DecisionLWE` and any strongly unforgeable one-time word signature scheme
(`WordSignatureScheme.OneTimeSUFCMA`) with a polynomial-time injective verification-key-to-tag
encoding `encodeVK`, the CHK-transformed scheme is `Encryption.INDCCA2`-secure. -/
theorem indcca2_of_decisionLWE {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool}
    {OTS : WordSignatureScheme} {encodeVK : ℕ → List Bool → List Bool}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hmbar : ComputableInPolyTime mbar encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hb1 : ComputableInPolyTime b1 encUnary encUnary)
    (hf : ComputableInPolyTime fCoeffs encUnary encBits)
    (hdeg : ∀ᶠ κ in atTop, (fCoeffs κ).length = n κ)
    (hirr : ∀ᶠ κ in atTop, Irreducible (polyOfBits (fCoeffs κ)))
    (hmargin : ∀ᶠ κ in atTop, 4 * (2 ^ b1 κ + mbar κ * η κ) < 2 ^ w κ)
    (hLHL : ∀ᶠ κ in atTop, w κ * n κ + 2 * κ ≤ mbar κ)
    (hSmudge : ∀ᶠ κ in atTop, κ ≤ b1 κ)
    (hLWE : DecisionLWE n (fun κ => mbar κ + 1) w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hOTS : OTS.OneTimeSUFCMA)
    (hencodeVK_poly : ComputableInPolyTime (fun p : ℕ × List Bool => encodeVK p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hencodeVK_inj : ∀ κ, Function.Injective (encodeVK κ)) :
    Encryption.INDCCA2
      (TagPKE.wordKeyGen (wordTagPKE n mbar w η b1 fCoeffs))
      (TagPKE.wordEncrypt (wordTagPKE n mbar w η b1 fCoeffs) OTS encodeVK)
      (TagPKE.wordDecrypt (wordTagPKE n mbar w η b1 fCoeffs) OTS encodeVK) :=
  TagPKE.word_indcca2
    (isEfficient_wordTagPKE hn hmbar hw hη hb1 hf)
    (selTagCCA_of_decisionLWE hn hmbar hw hη hb1 hf hdeg hirr hmargin hLHL hSmudge hLWE)
    hOTS hencodeVK_poly hencodeVK_inj

end Cslib.Crypto.Protocols.MP12
