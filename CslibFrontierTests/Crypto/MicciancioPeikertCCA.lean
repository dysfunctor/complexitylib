/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Regularity.Concrete
import CslibFrontier.Crypto.Protocols.PKE.MicciancioPeikertCCA.Regularity
import CslibFrontier.Crypto.Protocols.PKE.MicciancioPeikertCCA.Word
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.FinCases

/-!
# Checked witnesses for Micciancio–Peikert trapdoor CCA encryption

1. **LHL-compatible concrete parameter regime (`exampleParams_valid`)**: instantiates
   `MP12Params.Valid` at `n = 2`, `f = X ^ 2 + X + 1`, `w = 12`, `mbar = 25 > n * w = 24`,
   `B_R = 1`, `B_e = 1`, `B₁ = 500`, and checks that `smudging_closeTo` gives bound
   `600 / 1001 < 1`.
2. **CHK-transformed MP12 correctness and signature-tamper rejection**: builds an injective
   verification-key map `encodeBoolTag : Bool → {u : Fin 2 → ZMod 2 // u ≠ 0}` and a correct
   `Signature.Scheme`, verifies `(mp12Scheme exampleParams).cca2Decrypt` recovers every honestly
   encrypted bit via `mp12_cca2_correct`, and checks that tampering with the signature causes
   `cca2Decrypt` to reject (`none`).
3. **Malformed-ciphertext rejection boundary**: on a zero trapdoor/public key under nonzero tag
   `![1, 0]`, a valid zero ciphertext decrypts to `some false`, whereas a ciphertext whose
   `e_bar` component violates `IsShortErr` (`200 > B_e = 1`) is rejected by `mp12Decrypt` (`none`).
4. **Discharged LHL-free concrete regime (`lhlParamsBinary_valid`, `lhlParamsCBD_valid`)**: at
   `n = 2`, `w = 14`, `mbar = 42`, `B_R = 1`, `B_e = 1`, `B₁ = 2000`, checks
   `2 * lhlBound 2 42 14 + 1176 / 4001 = 7 / 32 + 1176 / 4001 < 1` together with discharged
   `CloseTo (lhlReal _) uniform (lhlBound 2 42 14)` and `smudging_closeTo`.
5. **Word-level MP12 non-vacuity and boundary witnesses (`MicciancioPeikertCCA.Word`)**:
   instantiates `selTagCCA_of_decisionLWE`, `indcca2_of_decisionLWE`, `word_cca2_correct_valid`,
   `isEfficient_wordTagPKE`, and `isPPT_wordReduction` on a concrete non-vacuous parameter schedule
   (`n = 2`, `f = X ^ 2 + X + 1`, `η = 1`, `b1 = κ + 4`, `w = κ + 12`, `mbar = 4 * κ + 25`), a
   non-constant, input-reading, oracle-querying strict-PPT `WordSelTagAdversary`, and an injective
   poly-time `encodeWordVK` mapping 1-bit `vk`s into valid 2-bit tags; checks word-level and CHK
   decryption correctness, challenge-tag oracle query rejection, zero/wrong-length tag rejection,
   and valid-tag wrong-length ciphertext rejection (`wordDecrypt_of_length_ne`).
6. **Concrete trapdoor regularity bounds, recovery, and lower-bound witnesses
   (`LWE.Trapdoor.Regularity.Concrete`)**: checks `trapdoorPublicWord` length/uniformity at
   `(n, mbar, w) = (2, 42, 14)` alongside `lhlBound 2 42 14 = 7 / 64 < 1`, finite-control and
   asymptotic `ComputationallyIndistinguishable` recovery on `n = 2, w = κ + 12, mbar = 4 * κ + 25`,
   and concrete parameter/noise refutations (`1 - 1 / 16 = 15 / 16`, `1 - 1 / 4 = 3 / 4`,
   `1 - 2 / 4 = 1 / 2`, `1 - 3 / 8 = 5 / 8`, and `1 - 3 / 4 = 1 / 4`).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.MP12
  Cslib.Crypto.LWE.Trapdoor Cslib.Probability Polynomial Turing.MultiTapeTM
open scoped NNReal

private theorem natDegree_X_sq_add_X_add_one : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow 2
  · rw [natDegree_X_pow]
    exact (natDegree_add_le X 1).trans_lt (by simp)

private theorem irreducible_X_sq_add_X_add_one : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [natDegree_X_sq_add_X_add_one]
    decide
  · intro x
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide

private noncomputable def exampleParams : MP12Params 2 25 12 where
  f := X ^ 2 + X + 1
  Be := 1
  B1 := 500
  trapS := sampleTrapdoorMatrix 25 2 12 1
  ebarS := sampleBox (Fin 25) 1
  e0S := (fun e => e ()) <$> sampleBox Unit 1

private theorem exampleParams_valid : exampleParams.Valid 1 where
  hw := by norm_num
  irreducible := irreducible_X_sq_add_X_add_one
  natDegree := natDegree_X_sq_add_X_add_one
  trap_le R hR := (mem_support_sampleTrapdoorMatrix_iff 25 2 12 1 R).mp hR
  ebar_le _ he := natAbs_le_of_mem_support_sampleBox (ι := Fin 25) (B := 1) he
  e0_le e he := by
    simp only [exampleParams, ProbComp.eval_map, PMF.support_map, Set.mem_image] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact natAbs_le_of_mem_support_sampleBox (ι := Unit) (B := 1) hx ()
  e1_le _ he := natAbs_le_of_mem_support_sampleBox (ι := Fin 2 × Fin 12) (B := 500) he
  margin := by
    dsimp only [exampleParams]
    norm_num
  margin_e := by
    dsimp only [exampleParams]
    norm_num

/-- Concrete LHL-compatible regime check: `n = 2`, `w = 12`, `mbar = 25 > n * w = 24`,
`B_R = 1`, `B_e = 1`, `B₁ = 500` satisfies `MP12Params.Valid 1` and gives `smudging_closeTo` bound
`600 / 1001 < 1`. -/
example :
    exampleParams.Valid 1 ∧
    2 * 12 < 25 ∧
    (∀ t : Fin 2 × Fin 12 → ℤ, (∀ p, (t p).natAbs ≤ 25) →
      CloseTo ((ProbComp.eval exampleParams.e1S).map (· + t)) (ProbComp.eval exampleParams.e1S)
        ((((Fintype.card (Fin 2 × Fin 12) * 25 : ℕ) : ℝ≥0) / (2 * 500 + 1) : ℝ≥0))) ∧
    ((((Fintype.card (Fin 2 × Fin 12) * 25 : ℕ) : ℝ≥0) / (2 * 500 + 1) : ℝ≥0) : ℝ) = 600 / 1001 ∧
    ((((Fintype.card (Fin 2 × Fin 12) * 25 : ℕ) : ℝ≥0) / (2 * 500 + 1) : ℝ≥0) : ℝ) < 1 := by
  refine ⟨exampleParams_valid, by norm_num, fun t ht => smudging_closeTo 500 t ht, ?_, ?_⟩ <;>
  · simp only [Fintype.card_prod, Fintype.card_fin, NNReal.coe_div, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_ofNat]
    norm_num

private def encodeBoolTag (b : Bool) : {u : Fin 2 → ZMod 2 // u ≠ 0} :=
  if b then ⟨![0, 1], by decide⟩ else ⟨![1, 0], by decide⟩

private theorem encodeBoolTag_injective : Function.Injective encodeBoolTag := by
  intro a b hab
  cases a <;> cases b <;> simp [encodeBoolTag] at hab ⊢

private abbrev tagMatchOTS : Signature.Scheme Bool Bool (CtBody 2 25 12) Bool where
  keyGen := pure (true, true)
  sign sk ct := pure (sk ^^ (ct.payload == 0))
  verify vk ct σ := σ == (vk ^^ (ct.payload == 0))

private theorem tagMatchOTS_correct : tagMatchOTS.Correct := by
  intro keys hkeys ct σ hσ
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hσ
  subst hkeys hσ
  cases h : (ct.payload == 0) <;> simp [h]

/-- CHK-transformed MP12 decryption correctness via `mp12_cca2_correct` (with an injective
verification-key map into nonzero tags) and signature-tamper rejection (`none`). -/
example :
    Function.Injective encodeBoolTag ∧
    (∀ keys ∈ (ProbComp.eval (mp12Scheme exampleParams).keyGen).support, ∀ μ,
      ∀ c ∈ (ProbComp.eval ((mp12Scheme exampleParams).cca2Encrypt
          (OTS := tagMatchOTS) encodeBoolTag keys.1 μ)).support,
      (mp12Scheme exampleParams).cca2Decrypt (OTS := tagMatchOTS) encodeBoolTag keys.2 keys.1 c =
        some μ) ∧
    (mp12Scheme exampleParams).cca2Decrypt (OTS := tagMatchOTS) encodeBoolTag 0
      ⟨taggedMatrix 12 0 0 0, 0⟩ ⟨true, ⟨0, 0⟩, true⟩ = none :=
  ⟨encodeBoolTag_injective,
    fun _ hkeys μ _ hc => mp12_cca2_correct exampleParams exampleParams_valid encodeBoolTag
      tagMatchOTS_correct hkeys μ hc,
    by simp [TagPKE.cca2Decrypt]⟩

/-- Malformed-ciphertext boundary: on zero keys under nonzero tag `![1, 0]`, the valid zero
ciphertext decrypts to `some false`, whereas a ciphertext whose `e_bar` component equals `200`
(violating `IsShortErr` since `200 > B_e = 1`) is rejected with `none`. -/
example :
    let pk : PublicKey 2 25 12 := ⟨taggedMatrix 12 0 0 0, 0⟩
    let tag : Fin 2 → ZMod 2 := ![1, 0]
    mp12Decrypt exampleParams 0 pk tag ⟨0, 0⟩ = some false ∧
    mp12Decrypt exampleParams 0 pk tag ⟨Sum.elim (fun _ => 200) (fun _ => 0), 0⟩ = none := by
  have hu : (![1, 0] : Fin 2 → ZMod 2) ≠ 0 := by decide
  have hH : frdMatrix 12 exampleParams.f ![1, 0] *
      (frdMatrix 12 exampleParams.f ![1, 0])⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (frdMatrix_isUnit exampleParams_valid.irreducible exampleParams_valid.natDegree hu))
  have hcols : (taggedMatrix 12 (0 : Matrix (Fin 2) (Fin 25) (ZMod (2 ^ 12)))
      (0 : Matrix (Fin 25) (Fin 2 × Fin 12) ℤ) 0).toCols₁ = 0 := Matrix.toCols₁_fromCols _ _
  have htag : tagMatrix exampleParams.f
      (⟨taggedMatrix 12 0 0 0, 0⟩ : PublicKey 2 25 12) ![1, 0] =
      taggedMatrix 12 0 0 (frdMatrix 12 exampleParams.f ![1, 0]) := by
    simp only [tagMatrix, taggedMatrix, taggedRightBlock, Matrix.toCols₁_fromCols,
      Matrix.toCols₂_fromCols, Matrix.zero_mul, sub_zero, zero_add]
  refine ⟨?_, ?_⟩
  · have hvec0 : (0 : Fin 25 ⊕ (Fin 2 × Fin 12) → ZMod (2 ^ 12)) =
        trapdoorLWE 12 (taggedMatrix 12 0 0 (frdMatrix 12 exampleParams.f ![1, 0])) 0 0 := by
      ext k
      rcases k with j | p <;> simp [trapdoorLWE]
    have hinv0 : invertLWE 12 0 (0 : Matrix (Fin 25) (Fin 2 × Fin 12) ℤ)
        (frdMatrix 12 exampleParams.f ![1, 0])
        (frdMatrix 12 exampleParams.f ![1, 0])⁻¹ 0 = (0, 0) := by
      rw [hvec0]
      exact invertLWE_trapdoorLWE 12 0 0 hH 0 0
        (fun p => by simp [projectedError]) (fun k => by simp)
    have hshort0 : IsShortErr exampleParams.Be exampleParams.B1
        (0 : Fin 25 ⊕ (Fin 2 × Fin 12) → ℤ) :=
      ⟨fun _ => by simp, fun _ => by simp⟩
    unfold mp12Decrypt mp12DecryptWith
    simp only [hu, ite_false, zero_add, hcols, htag, hinv0, hshort0, ← hvec0, and_self, ite_true,
      zero_dotProduct, sub_zero]
    rfl
  · let ebad : Fin 25 ⊕ (Fin 2 × Fin 12) → ℤ := Sum.elim (fun _ => 200) (fun _ => 0)
    have hvec : (Sum.elim (fun _ => 200) (fun _ => 0) : Fin 25 ⊕ (Fin 2 × Fin 12) → ZMod (2 ^ 12)) =
        trapdoorLWE 12 (taggedMatrix 12 0 0 (frdMatrix 12 exampleParams.f ![1, 0])) 0 ebad := by
      ext k
      rcases k with j | p <;> simp [trapdoorLWE, ebad]
    have hinv : invertLWE 12 0 (0 : Matrix (Fin 25) (Fin 2 × Fin 12) ℤ)
        (frdMatrix 12 exampleParams.f ![1, 0])
        (frdMatrix 12 exampleParams.f ![1, 0])⁻¹
        (Sum.elim (fun _ => 200) (fun _ => 0)) = (0, ebad) := by
      rw [hvec]
      refine invertLWE_trapdoorLWE 12 0 0 hH 0 ebad (fun p => ?_) (fun k => ?_)
      · simp [projectedError, ebad]
      · rcases k with j | p <;> simp [ebad]
    have hnot : ¬ IsShortErr exampleParams.Be exampleParams.B1 ebad := by
      intro hshort
      have h0 := hshort.1 0
      simp [exampleParams, ebad] at h0
    unfold mp12Decrypt mp12DecryptWith
    simp only [hu, ite_false, zero_add, hcols, hinv, hnot, and_false]

private noncomputable def lhlParams
    (trapS : ProbComp (Matrix (Fin 42) (Fin 2 × Fin 14) ℤ)) : MP12Params 2 42 14 where
  f := X ^ 2 + X + 1
  Be := 1
  B1 := 2000
  trapS := trapS
  ebarS := sampleBox (Fin 42) 1
  e0S := (fun e => e ()) <$> sampleBox Unit 1

private theorem lhlParams_valid {trapS : ProbComp (Matrix (Fin 42) (Fin 2 × Fin 14) ℤ)}
    (htrap : ∀ R ∈ (ProbComp.eval trapS).support, ∀ j p, (R j p).natAbs ≤ 1) :
    (lhlParams trapS).Valid 1 where
  hw := by norm_num
  irreducible := irreducible_X_sq_add_X_add_one
  natDegree := natDegree_X_sq_add_X_add_one
  trap_le := htrap
  ebar_le _ he := natAbs_le_of_mem_support_sampleBox (ι := Fin 42) (B := 1) he
  e0_le e he := by
    simp only [lhlParams, ProbComp.eval_map, PMF.support_map, Set.mem_image] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact natAbs_le_of_mem_support_sampleBox (ι := Unit) (B := 1) hx ()
  e1_le _ he := natAbs_le_of_mem_support_sampleBox (ι := Fin 2 × Fin 14) (B := 2000) he
  margin := by
    dsimp only [lhlParams]
    norm_num
  margin_e := by
    dsimp only [lhlParams]
    norm_num

private theorem lhlBound_2_42_14 : (lhlBound 2 42 14 : ℝ) = 7 / 64 := by
  simp only [lhlBound, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat,
    Real.coe_sqrt, NNReal.coe_pow]
  have hsq : Real.sqrt ((2 : ℝ) ^ (14 * 2) / (2 : ℝ) ^ 42) = 1 / 128 := by
    rw [show (2 : ℝ) ^ (14 * 2) / (2 : ℝ) ^ 42 = (1 / 128 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsq]
  norm_num

/-- Concrete LHL-discharged regime check: at `n = 2`, `w = 14`, `mbar = 42`, `B_R = 1`, `B_e = 1`,
`B₁ = 2000`, both binary and centered-binomial (`η = 1`) trapdoor samplers satisfy `Valid 1`,
`CloseTo (lhlReal _) uniform (lhlBound 2 42 14)`, and the total non-LWE statistical error is
`2 * lhlBound + 1176 / 4001 = 7 / 32 + 1176 / 4001 < 1`. -/
example :
    (lhlParams (sampleBinaryTrapdoor 42 2 14)).Valid 1 ∧
    (lhlParams (sampleTrapdoorMatrix 42 2 14 1)).Valid 1 ∧
    CloseTo (lhlReal (lhlParams (sampleBinaryTrapdoor 42 2 14))) (PMF.uniformOfFintype _)
      (lhlBound 2 42 14) ∧
    CloseTo (lhlReal (lhlParams (sampleTrapdoorMatrix 42 2 14 1))) (PMF.uniformOfFintype _)
      (lhlBound 2 42 14) ∧
    (2 * (lhlBound 2 42 14 : ℝ) +
      ((((Fintype.card (Fin 2 × Fin 14) * 42 : ℕ) : ℝ≥0) / (2 * 2000 + 1) : ℝ≥0) : ℝ)) =
      7 / 32 + 1176 / 4001 ∧
    (2 * (lhlBound 2 42 14 : ℝ) +
      ((((Fintype.card (Fin 2 × Fin 14) * 42 : ℕ) : ℝ≥0) / (2 * 2000 + 1) : ℝ≥0) : ℝ)) < 1 := by
  have hsm : ((((Fintype.card (Fin 2 × Fin 14) * 42 : ℕ) : ℝ≥0) / (2 * 2000 + 1) : ℝ≥0) : ℝ) =
      1176 / 4001 := by
    simp only [Fintype.card_prod, Fintype.card_fin, NNReal.coe_div, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_ofNat]
    norm_num
  refine ⟨lhlParams_valid fun _ hR => natAbs_le_one_of_mem_support_sampleBinaryTrapdoor hR,
    lhlParams_valid fun R hR => (mem_support_sampleTrapdoorMatrix_iff 42 2 14 1 R).mp hR,
    closeTo_lhlReal_of_binaryTrapdoor _ rfl,
    closeTo_lhlReal_of_sampleTrapdoorMatrix _ le_rfl rfl, ?_, ?_⟩ <;>
  · rw [lhlBound_2_42_14, hsm]
    norm_num

/-! ### Word-level MP12 non-vacuity and boundary witnesses -/

private theorem polyOfBits_true_true :
    polyOfBits [true, true] = (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  simp [polyOfBits, Finset.sum_range_succ]
  ring

private theorem concreteMargin (κ : ℕ) :
    4 * (2 ^ (κ + 4) + (4 * κ + 25) * 1) < 2 ^ (κ + 12) := by
  have hlt : κ < 2 ^ κ := Nat.lt_two_pow_self
  have hpos : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
  have h1 : 2 ^ (κ + 4) = 16 * 2 ^ κ := by
    rw [pow_add]
    ring
  have h2 : 2 ^ (κ + 12) = 4096 * 2 ^ κ := by
    rw [pow_add]
    ring
  omega

private def probeSelTagAdv : WordSelTagAdversary where
  commit _ := pure ([true, false], [false, true])
  phase1 _ st pk := do
    let r1 ← List.take 1 <$> ProbOracleComp.query ((), Cslib.Encoding.delimit [true, false] ++ pk)
    let r2 ← List.take 1 <$> ProbOracleComp.query ((), Cslib.Encoding.delimit st ++ pk)
    return (r1 ++ r2 ++ pk.take 1)
  phase2 _ st ct := do
    let r ← List.take 1 <$> ProbOracleComp.query ((), Cslib.Encoding.delimit [false, true] ++ ct)
    return (((st.headD false) != (r.headD false)) != (ct.headD false))

private theorem isPPT_probeSelTagAdv : probeSelTagAdv.IsPPT where
  commit := by realize_ppt [probeSelTagAdv]
  phase1 := by
    have := Turing.MultiTapeTM.ComputableInPolyTime.delimit
    realize_ppt [probeSelTagAdv]
  phase2 := by
    have := Turing.MultiTapeTM.ComputableInPolyTime.delimit
    realize_ppt [probeSelTagAdv]

private def encodeWordVK (_ : ℕ) (vk : List Bool) : List Bool :=
  if vk.length == 1 then true :: vk else false :: false :: false :: vk

private theorem encodeWordVK_injective (κ : ℕ) : Function.Injective (encodeWordVK κ) := by
  intro a b hab
  unfold encodeWordVK at hab
  split_ifs at hab with ha hb hb
  · exact List.cons.inj hab |>.2
  · cases hab
  · cases hab
  · exact List.cons.inj (List.cons.inj (List.cons.inj hab).2).2 |>.2

private theorem isValidTagWord_encodeWordVK {κ : ℕ} {vk : List Bool} (h : vk.length = 1) :
    isValidTagWord 2 (encodeWordVK κ vk) = true := by
  simp [encodeWordVK, h, isValidTagWord]

private noncomputable def concreteBitOTS : WordSignatureScheme where
  keyGen _ := (fun b => ([b], [b])) <$> ProbComp.uniform Bool
  sign sk msg := pure (sk ++ msg.take 1)
  verify vk msg sig := sig == vk ++ msg.take 1
  keyGen_ppt := by realize_ppt
  sign_ppt := by realize_ppt
  verify_polyTime := by realize_ppt
  verify_sign := by
    intro _ vk sk hkeys msg sig hsig
    simp only [ProbComp.eval_map, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hkeys hsig
    obtain ⟨b, -, hpair⟩ := hkeys
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    subst hsig
    simp

/-- Non-vacuity witness for `selTagCCA_of_decisionLWE`, `indcca2_of_decisionLWE`,
`word_cca2_correct_valid`, `isEfficient_wordTagPKE`, and `isPPT_wordReduction` on a concrete
parameter schedule (`n = 2`, `f = X ^ 2 + X + 1`, `η = 1`, `b1 = κ + 4`, `w = κ + 12`,
`mbar = 4 * κ + 25`), the non-constant oracle-querying adversary `probeSelTagAdv`, and the
injective polynomial-time `encodeWordVK` mapping 1-bit `vk`s into valid 2-bit tags. -/
example :
    (wordTagPKE (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
      (fun κ => κ + 4) (fun _ => [true, true])).IsEfficient ∧
    IsPPT encBool (wordReduction (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12)
      (fun _ => 1) (fun κ => κ + 4) (fun _ => [true, true]) probeSelTagAdv) ∧
    (DecisionLWE (fun _ => 2) (fun κ => (4 * κ + 25) + 1) (fun κ => κ + 12)
        (fun κ => LWE.noiseLaw (κ + 12) 1) →
      (wordTagPKE (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
        (fun κ => κ + 4) (fun _ => [true, true])).SelTagCCA) ∧
    (∀ κ, ∀ keys ∈ (ProbComp.eval (concreteBitOTS.keyGen κ)).support, keys.1.length = 1) ∧
    (∀ OTS : WordSignatureScheme,
      (∀ κ, ∀ keys ∈ (ProbComp.eval (OTS.keyGen κ)).support, keys.1.length = 1) →
      (∀ κ, ∀ keys ∈ (ProbComp.eval
          (TagPKE.wordKeyGen (wordTagPKE (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12)
            (fun _ => 1) (fun κ => κ + 4) (fun _ => [true, true])) κ)).support,
        ∀ μ : Bool, ∀ cWord ∈ (ProbComp.eval
          (TagPKE.wordEncrypt (wordTagPKE (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12)
            (fun _ => 1) (fun κ => κ + 4) (fun _ => [true, true]))
            OTS encodeWordVK κ keys.1 μ)).support,
        TagPKE.wordDecrypt (wordTagPKE (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12)
          (fun _ => 1) (fun κ => κ + 4) (fun _ => [true, true])) OTS encodeWordVK κ keys.2 cWord =
          some μ) ∧
      (DecisionLWE (fun _ => 2) (fun κ => (4 * κ + 25) + 1) (fun κ => κ + 12)
          (fun κ => LWE.noiseLaw (κ + 12) 1) →
        OTS.OneTimeSUFCMA →
        Encryption.INDCCA2
          (TagPKE.wordKeyGen (wordTagPKE (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12)
            (fun _ => 1) (fun κ => κ + 4) (fun _ => [true, true])))
          (TagPKE.wordEncrypt (wordTagPKE (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12)
            (fun _ => 1) (fun κ => κ + 4) (fun _ => [true, true])) OTS encodeWordVK)
          (TagPKE.wordDecrypt (wordTagPKE (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12)
            (fun _ => 1) (fun κ => κ + 4) (fun _ => [true, true])) OTS encodeWordVK))) := by
  have hn : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary :=
    by realize_ppt
  have hmbar : Turing.MultiTapeTM.ComputableInPolyTime (fun κ => 4 * κ + 25) encUnary encUnary :=
    by realize_ppt
  have hw : Turing.MultiTapeTM.ComputableInPolyTime (fun κ => κ + 12) encUnary encUnary :=
    by realize_ppt
  have hη : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary :=
    by realize_ppt
  have hb1 : Turing.MultiTapeTM.ComputableInPolyTime (fun κ => κ + 4) encUnary encUnary :=
    by realize_ppt
  have hf : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => [true, true])
      encUnary encBits := by realize_ppt
  have hencVK : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => encodeWordVK p.1 p.2) (encProd encUnary encBits) encBits := by
    realize_ppt [encodeWordVK]
  have hdeg : ∀ᶠ (_ : ℕ) in Filter.atTop, ([true, true] : List Bool).length = 2 :=
    Filter.Eventually.of_forall fun _ => rfl
  have hirr : ∀ᶠ (_ : ℕ) in Filter.atTop, Irreducible (polyOfBits [true, true]) :=
    Filter.Eventually.of_forall fun _ => polyOfBits_true_true ▸ irreducible_X_sq_add_X_add_one
  have hmargin : ∀ᶠ κ : ℕ in Filter.atTop, 4 * (2 ^ (κ + 4) + (4 * κ + 25) * 1) < 2 ^ (κ + 12) :=
    Filter.Eventually.of_forall concreteMargin
  have hLHL : ∀ᶠ κ : ℕ in Filter.atTop, (κ + 12) * 2 + 2 * κ ≤ 4 * κ + 25 :=
    Filter.Eventually.of_forall fun κ => by omega
  have hSmudge : ∀ᶠ κ : ℕ in Filter.atTop, κ ≤ κ + 4 :=
    Filter.Eventually.of_forall fun κ => by omega
  refine ⟨isEfficient_wordTagPKE hn hmbar hw hη hb1 hf,
    isPPT_wordReduction hn hmbar hw hη hb1 hf isPPT_probeSelTagAdv,
    fun hLWE => selTagCCA_of_decisionLWE hn hmbar hw hη hb1 hf hdeg hirr hmargin hLHL hSmudge hLWE,
    fun _ keys hkeys => by
      simp only [concreteBitOTS, ProbComp.eval_map, ProbComp.eval_uniform,
        PMF.mem_support_map_iff] at hkeys
      obtain ⟨b, -, rfl⟩ := hkeys
      rfl,
    fun OTS hvkLen => ⟨fun κ _ hkeys μ _ hc => word_cca2_correct_valid rfl
        (polyOfBits_true_true ▸ irreducible_X_sq_add_X_add_one) (concreteMargin κ)
        (by
          have hpos : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
          have h2 : 2 ^ (κ + 12) = 4096 * 2 ^ κ := by
            rw [pow_add]
            ring
          omega)
        (fun k hk => isValidTagWord_encodeWordVK (hvkLen κ k hk)) hkeys μ hc,
      fun hLWE hOTS => indcca2_of_decisionLWE hn hmbar hw hη hb1 hf hdeg hirr hmargin hLHL hSmudge
        hLWE hOTS hencVK encodeWordVK_injective⟩⟩

/-- Word-level boundary witnesses: exact decryption correctness on valid tag `[true, false]` at
`κ = 0`, challenge-tag query rejection in `WordTagPKE.selTagOracle`, rejection of zero
(`[false, false]`) and wrong-length (`[true]`) tags in `wordEncrypt` and `wordDecrypt`, and
valid-tag wrong-length ciphertext rejection in `wordDecrypt` (`wordDecrypt_of_length_ne`). -/
example :
    (∀ keys ∈ (ProbComp.eval (wordKeyGen (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12)
        0)).support, ∀ μ : Bool,
      ∀ ctWord ∈ (ProbComp.eval (wordEncrypt (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12)
          (fun _ => 1) (fun κ => κ + 4) (fun _ => [true, true]) 0 keys.1 [true, false] μ)).support,
        wordDecrypt (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
          (fun κ => κ + 4) (fun _ => [true, true]) 0 keys.2 keys.1 [true, false] ctWord =
          some μ) ∧
    (wordTagPKE (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
        (fun κ => κ + 4) (fun _ => [true, true])).selTagOracle 0 [] [] [true, false]
        ((), Cslib.Encoding.delimit [true, false] ++ [true, true]) () = pure ([], ()) ∧
    wordEncrypt (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
      (fun κ => κ + 4) (fun _ => [true, true]) 0 [] [false, false] true = pure [] ∧
    wordDecrypt (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
      (fun κ => κ + 4) (fun _ => [true, true]) 0 [] [] [false, false] [] = none ∧
    wordDecrypt (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
      (fun κ => κ + 4) (fun _ => [true, true]) 0 [] [] [true] [] = none ∧
    wordDecrypt (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
      (fun κ => κ + 4) (fun _ => [true, true]) 0 [] [] [true, false] [] = none :=
  ⟨fun _ hkeys μ _ hct => wordTagPKE_correct_valid rfl
      (polyOfBits_true_true ▸ irreducible_X_sq_add_X_add_one) (concreteMargin 0) (by norm_num)
      hkeys (by decide) μ hct,
    by simp [WordTagPKE.selTagOracle],
    wordEncrypt_of_isValidTagWord_eq_false _ _ _ _ _ _ 0 [] [false, false] true (by decide),
    wordDecrypt_of_isValidTagWord_eq_false _ _ _ _ _ _ 0 [] [] [false, false] [] (by decide),
    wordDecrypt_of_isValidTagWord_eq_false _ _ _ _ _ _ 0 [] [] [true] [] (by decide),
    wordDecrypt_of_length_ne _ _ _ _ _ _ 0 [] [] [true, false] [] (by decide)⟩

/-- Concrete trapdoor regularity packaging checks: `lhlBound 2 42 14 = 7 / 64 < 1`,
`trapdoorPublicWord` length/uniformity, unbounded/finite-control `Game.IndistinguishableWithin`
bounds, and asymptotic uniform strict-PPT `ComputationallyIndistinguishable` recovery. -/
example (A : Matrix (Fin 2) (Fin 42 ⊕ (Fin 2 × Fin 14)) (ZMod (2 ^ 14))) :
    (lhlBound 2 42 14 = 7 / 64 ∧ (lhlBound 2 42 14 : ℝ≥0) < 1) ∧
    (trapdoorPublicWord A).length = 1960 ∧
    (PMF.uniformOfFintype
        (Matrix (Fin 2) (Fin 42 ⊕ (Fin 2 × Fin 14)) (ZMod (2 ^ 14)))).map
        trapdoorPublicWord = BitString.uniformList 1960 ∧
    Game.IndistinguishableWithin
      (fun (D : ∀ κ, (Matrix (Fin 2) (Fin (4 * κ + 25)) (ZMod (2 ^ (κ + 12))) ×
            Matrix (Fin 2) (Fin 2 × Fin (κ + 12)) (ZMod (2 ^ (κ + 12)))) → Game) κ =>
        (mulTrapdoorLaw 2 (4 * κ + 25) (κ + 12)
          (sampleBinaryTrapdoor (4 * κ + 25) 2 (κ + 12))).bind (D κ))
      (fun D κ => (PMF.uniformOfFintype _).bind (D κ))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun κ _ => lhlBound 2 (4 * κ + 25) (κ + 12)) ∧
    Game.IndistinguishableWithin
      (fun (D : ∀ κ, (Matrix (Fin 2) (Fin (4 * κ + 25)) (ZMod (2 ^ (κ + 12))) ×
            Matrix (Fin 2) (Fin 2 × Fin (κ + 12)) (ZMod (2 ^ (κ + 12)))) → Game) κ =>
        (mulTrapdoorLaw 2 (4 * κ + 25) (κ + 12)
          (sampleTrapdoorMatrix (4 * κ + 25) 2 (κ + 12) 1)).bind (D κ))
      (fun D κ => (PMF.uniformOfFintype _).bind (D κ))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun κ _ => lhlBound 2 (4 * κ + 25) (κ + 12)) ∧
    Game.IndistinguishableWithin
      (fun (D : ∀ κ, Matrix (Fin 2) (Fin (4 * κ + 25) ⊕ (Fin 2 × Fin (κ + 12)))
            (ZMod (2 ^ (κ + 12))) → Game) κ =>
        ((ProbComp.eval (genTrap 2 (4 * κ + 25) (κ + 12) 1 1)).map Prod.fst).bind (D κ))
      (fun D κ => (ProbComp.eval (genTrapIdeal 2 (4 * κ + 25) (κ + 12) 1)).bind (D κ))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun κ _ => lhlBound 2 (4 * κ + 25) (κ + 12)) ∧
    Game.IndistinguishableWithin
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame
          (mulTrapdoorWordLaw 2 (4 * κ + 25) (κ + 12)
            (sampleBinaryTrapdoor (4 * κ + 25) 2 (κ + 12))) (D κ))
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame (BitString.uniformList (2 * ((4 * κ + 25) + 2 * (κ + 12)) * (κ + 12)))
          (D κ))
      WithinDistinguisherControl (fun κ _ => lhlBound 2 (4 * κ + 25) (κ + 12)) ∧
    Game.IndistinguishableWithin
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame
          (mulTrapdoorWordLaw 2 (4 * κ + 25) (κ + 12)
            (sampleTrapdoorMatrix (4 * κ + 25) 2 (κ + 12) 1)) (D κ))
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame (BitString.uniformList (2 * ((4 * κ + 25) + 2 * (κ + 12)) * (κ + 12)))
          (D κ))
      WithinDistinguisherControl (fun κ _ => lhlBound 2 (4 * κ + 25) (κ + 12)) ∧
    Game.IndistinguishableWithin
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame (genTrapPublicWordLaw 2 (4 * κ + 25) (κ + 12) 1 1) (D κ))
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame (BitString.uniformList (2 * ((4 * κ + 25) + 2 * (κ + 12)) * (κ + 12)))
          (D κ))
      WithinDistinguisherControl (fun κ _ => lhlBound 2 (4 * κ + 25) (κ + 12)) ∧
    ComputationallyIndistinguishable
      (fun κ =>
        mulTrapdoorWordLaw 2 (4 * κ + 25) (κ + 12)
          (sampleBinaryTrapdoor (4 * κ + 25) 2 (κ + 12)))
      (fun κ => BitString.uniformList (2 * ((4 * κ + 25) + 2 * (κ + 12)) * (κ + 12))) ∧
    ComputationallyIndistinguishable
      (fun κ =>
        mulTrapdoorWordLaw 2 (4 * κ + 25) (κ + 12)
          (sampleTrapdoorMatrix (4 * κ + 25) 2 (κ + 12) 1))
      (fun κ => BitString.uniformList (2 * ((4 * κ + 25) + 2 * (κ + 12)) * (κ + 12))) ∧
    ComputationallyIndistinguishable
      (fun κ => genTrapPublicWordLaw 2 (4 * κ + 25) (κ + 12) 1 1)
      (fun κ => BitString.uniformList (2 * ((4 * κ + 25) + 2 * (κ + 12)) * (κ + 12))) := by
  have hcount : PolynomiallyBounded (fun κ => 2 * (κ + 12)) :=
    ⟨2, Filter.eventually_atTop.mpr ⟨24, fun κ hκ => by nlinarith⟩⟩
  have hmargin : ∀ᶠ κ in Filter.atTop, (κ + 12) * 2 + 2 * κ ≤ 4 * κ + 25 :=
    Filter.Eventually.of_forall fun κ => by omega
  have hη : ∀ᶠ (_ : ℕ) in Filter.atTop, 1 ≤ 1 := Filter.Eventually.of_forall fun _ => le_rfl
  refine ⟨⟨NNReal.coe_injective (by simpa using lhlBound_2_42_14),
      NNReal.coe_lt_coe.mp (by rw [lhlBound_2_42_14]; norm_num)⟩,
    by rw [length_trapdoorPublicWord A],
    by simpa using map_trapdoorPublicWord_uniform 2 42 14,
    indistinguishableWithin_mulBinaryTrapdoor (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12),
    indistinguishableWithin_mulSampleTrapdoorMatrix (fun _ => 2) (fun κ => 4 * κ + 25)
      (fun κ => κ + 12) (fun _ => 1) (fun _ => le_rfl),
    indistinguishableWithin_genTrap (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12)
      (fun _ => 1) (fun _ => 1) (fun _ => le_rfl),
    indistinguishableWithin_mulBinaryTrapdoorWord_control (fun _ => 2) (fun κ => 4 * κ + 25)
      (fun κ => κ + 12),
    indistinguishableWithin_mulSampleTrapdoorWord_control (fun _ => 2) (fun κ => 4 * κ + 25)
      (fun κ => κ + 12) (fun _ => 1) (fun _ => le_rfl),
    indistinguishableWithin_genTrapWord_control (fun _ => 2) (fun κ => 4 * κ + 25)
      (fun κ => κ + 12) (fun _ => 1) (fun _ => 1) (fun _ => le_rfl),
    computationallyIndistinguishable_mulBinaryTrapdoorWord hcount hmargin,
    computationallyIndistinguishable_mulSampleTrapdoorWord hcount hmargin hη,
    computationallyIndistinguishable_genTrapWord (fun _ => 1) hcount hmargin hη⟩

/-- Concrete lower-bound and boundary refutation witnesses for trapdoor regularity: zero-noise
right-block collapse (`15 / 16` and `3 / 4` even under `w * n + 2 * κ ≤ mbar`), parameterized
column-range deficiency (`1 / 2` and `5 / 8`), and uniform strict-PPT `(n, mbar) = (1, 1)`
refutations (`1 / 2` binary, `1 / 4` and `5 / 8` centered binomial). -/
example :
    ((15 / 16 : ℝ≥0) ≤
        Game.advantage
          (((ProbComp.eval (genTrap 1 1 2 0 1)).map Prod.fst).bind (genTrapRightBlockDist 1 1 2 1))
          ((ProbComp.eval (genTrapIdeal 1 1 2 1)).bind (genTrapRightBlockDist 1 1 2 1))) ∧
    ¬ Game.IndistinguishableWithin
        (fun (D : ∀ _ : ℕ, Matrix (Fin 1) (Fin 1 ⊕ (Fin 1 × Fin 2)) (ZMod (2 ^ 2)) → Game) k =>
          ((ProbComp.eval (genTrap 1 1 2 0 1)).map Prod.fst).bind (D k))
        (fun D k => (ProbComp.eval (genTrapIdeal 1 1 2 1)).bind (D k))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 7 / 8) ∧
    IsPPT encBool (genTrapTagOneWordDist (fun _ => 2)) ∧
    ((3 / 4 : ℝ≥0) ≤
        Game.advantage
          (distinguishingGame (genTrapPublicWordLaw 1 4 2 0 1)
            (genTrapTagOneWordDist (fun _ => 2) 0))
          (distinguishingGame (BitString.uniformList (1 * (4 + 1 * 2) * 2))
            (genTrapTagOneWordDist (fun _ => 2) 0))) ∧
    (∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ ε : ℕ → ControlTime.ControlProfile → ℝ≥0, ε 0 B ≤ 1 / 2 →
        ¬ Game.IndistinguishableWithin
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (genTrapPublicWordLaw 1 (2 * k + 4) 2 0 1) (D k))
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (BitString.uniformList (1 * ((2 * k + 4) + 1 * 2) * 2)) (D k))
            WithinDistinguisherControl ε) ∧
    ¬ ComputationallyIndistinguishable
        (fun κ => genTrapPublicWordLaw 1 (2 * κ + 4) 2 0 1)
        (fun κ => BitString.uniformList (1 * ((2 * κ + 4) + 1 * 2) * 2)) ∧
    ((1 / 2 : ℝ≥0) ≤
        Game.advantage
          ((mulTrapdoorLaw 1 1 2 (sampleBinaryTrapdoor 1 1 2)).bind
            (binaryTrapdoorRangeDist 1 1 2 Nat.one_pos (by decide)))
          ((PMF.uniformOfFintype _).bind
            (binaryTrapdoorRangeDist 1 1 2 Nat.one_pos (by decide)))) ∧
    ¬ Game.IndistinguishableWithin
        (fun (D : ∀ _ : ℕ, (Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)) ×
              Matrix (Fin 1) (Fin 1 × Fin 2) (ZMod (2 ^ 2))) → Game) k =>
          (mulTrapdoorLaw 1 1 2 (sampleBinaryTrapdoor 1 1 2)).bind (D k))
        (fun D k => (PMF.uniformOfFintype _).bind (D k))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 1 / 4) ∧
    ((5 / 8 : ℝ≥0) ≤
        Game.advantage
          (((ProbComp.eval (genTrap 1 1 3 1 1)).map Prod.fst).bind
            (genTrapRangeDist 1 1 3 1 Nat.one_pos (by decide) 1))
          ((ProbComp.eval (genTrapIdeal 1 1 3 1)).bind
            (genTrapRangeDist 1 1 3 1 Nat.one_pos (by decide) 1))) ∧
    ¬ Game.IndistinguishableWithin
        (fun (D : ∀ _ : ℕ, Matrix (Fin 1) (Fin 1 ⊕ (Fin 1 × Fin 3)) (ZMod (2 ^ 3)) → Game) k =>
          ((ProbComp.eval (genTrap 1 1 3 1 1)).map Prod.fst).bind (D k))
        (fun D k => (ProbComp.eval (genTrapIdeal 1 1 3 1)).bind (D k))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 1 / 2) ∧
    IsPPT encBool binaryTrapdoorFixedRangeDist ∧
    ((1 / 2 : ℝ≥0) ≤
        Game.advantage
          (distinguishingGame (mulTrapdoorWordLaw 1 1 2 (sampleBinaryTrapdoor 1 1 2))
            (binaryTrapdoorFixedRangeDist 0))
          (distinguishingGame (BitString.uniformList (1 * (1 + 1 * 2) * 2))
            (binaryTrapdoorFixedRangeDist 0))) ∧
    (∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ ε : ℕ → ControlTime.ControlProfile → ℝ≥0, ε 0 B ≤ 1 / 4 →
        ¬ Game.IndistinguishableWithin
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (mulTrapdoorWordLaw 1 1 2 (sampleBinaryTrapdoor 1 1 2)) (D k))
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (BitString.uniformList (1 * (1 + 1 * 2) * 2)) (D k))
            WithinDistinguisherControl ε) ∧
    ¬ ComputationallyIndistinguishable
        (fun _ => mulTrapdoorWordLaw 1 1 2 (sampleBinaryTrapdoor 1 1 2))
        (fun _ => BitString.uniformList (1 * (1 + 1 * 2) * 2)) ∧
    IsPPT encBool genTrapFixedRangeDist ∧
    ((1 / 4 : ℝ≥0) ≤
        Game.advantage
          (distinguishingGame (genTrapPublicWordLaw 1 1 2 1 1)
            (genTrapFixedRangeDist 0))
          (distinguishingGame (BitString.uniformList (1 * (1 + 1 * 2) * 2))
            (genTrapFixedRangeDist 0))) ∧
    ((5 / 8 : ℝ≥0) ≤
        Game.advantage
          (distinguishingGame (genTrapPublicWordLaw 1 1 3 1 1)
            (genTrapFixedRangeDist 0))
          (distinguishingGame (BitString.uniformList (1 * (1 + 1 * 3) * 3))
            (genTrapFixedRangeDist 0))) ∧
    (∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ ε : ℕ → ControlTime.ControlProfile → ℝ≥0, ε 0 B ≤ 1 / 8 →
        ¬ Game.IndistinguishableWithin
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (genTrapPublicWordLaw 1 1 2 1 1) (D k))
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (BitString.uniformList (1 * (1 + 1 * 2) * 2)) (D k))
            WithinDistinguisherControl ε) ∧
    ¬ ComputationallyIndistinguishable
        (fun _ => genTrapPublicWordLaw 1 1 2 1 1)
        (fun _ => BitString.uniformList (1 * (1 + 1 * 2) * 2)) := by
  have h2 : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := by realize_ppt
  obtain ⟨B0, hB0poly, hB0⟩ := exists_controlProfile_not_genTrap_controlWithin_of_zero h2
  obtain ⟨B1, hB1poly, hB1⟩ := exists_controlProfile_not_binaryTrapdoor_controlWithin_oneCol
  obtain ⟨B2, hB2poly, hB2⟩ := exists_controlProfile_not_genTrap_controlWithin_oneCol
  have hsub {a b c : ℝ≥0} (hb : (b : ℝ) ≤ a) (heq : (a : ℝ) - b = c) : c = a - b :=
    Eq.symm (NNReal.coe_injective (by
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp hb)]
      exact heq))
  have hlt {a b c : ℝ≥0} (hb : (b : ℝ) ≤ a) (hclt : (c : ℝ) < a - b) : c < a - b :=
    NNReal.coe_lt_coe.mp (by
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp hb)]
      exact hclt)
  refine ⟨?_, ?_, isPPT_genTrapTagOneWordDist h2, ?_,
    ⟨B0, hB0poly, fun ε hε =>
      hB0 0 (le_refl 1) (Or.inl rfl) (lt_of_le_of_lt hε (hlt (by norm_num) (by norm_num)))⟩,
    not_computationallyIndistinguishable_genTrapWord_of_zero
      (Filter.Eventually.of_forall fun _ => ⟨le_rfl, by decide, Or.inl rfl⟩).frequently,
    ?_, ?_, ?_, ?_,
    isPPT_binaryTrapdoorFixedRangeDist, ?_,
    ⟨B1, hB1poly, fun ε hε => hB1 0 (lt_of_le_of_lt hε (hlt (by norm_num) (by norm_num)))⟩,
    not_computationallyIndistinguishable_binaryTrapdoorWord_oneCol
      (Filter.Eventually.of_forall fun _ => le_rfl).frequently,
    isPPT_genTrapFixedRangeDist, ?_, ?_,
    ⟨B2, hB2poly, fun ε hε => hB2 0 (lt_of_le_of_lt hε (hlt (by norm_num) (by norm_num)))⟩,
    not_computationallyIndistinguishable_genTrapWord_oneCol
      (Filter.Eventually.of_forall fun _ => le_rfl).frequently⟩
  · have h := one_sub_le_advantage_genTrapRightBlockDist (n := 1) (mbar := 1) (w := 2) (η := 0)
      (Or.inl rfl) 1
    exact le_trans (le_of_eq (hsub (by norm_num) (by norm_num))) h
  · exact not_genTrap_indistinguishableWithin_of_zero (n := fun _ => 1) (mbar := fun _ => 1)
      (w := fun _ => 2) (η := fun _ => 0) (H := fun _ => 1) 0 (Or.inl rfl)
      (hlt (by norm_num) (by norm_num))
  · have h := one_sub_le_advantage_genTrapTagOneWordDist (n := fun _ => 1)
      (mbar := fun κ => 2 * κ + 4) (w := fun _ => 2) (η := fun _ => 0) 0 (le_refl 1)
      (Or.inl rfl)
    exact le_trans (le_of_eq (hsub (by norm_num) (by norm_num))) h
  · have h := one_sub_le_advantage_binaryTrapdoorRangeDist 1 1 2 Nat.one_pos (by decide)
    exact le_trans (le_of_eq (hsub (by norm_num) (by norm_num))) h
  · exact not_mulBinaryTrapdoor_indistinguishableWithin_range (n := fun _ => 1)
      (mbar := fun _ => 1) (w := fun _ => 2) 0 (hlt (by norm_num) (by norm_num))
  · have h := one_sub_le_advantage_genTrapRangeDist 1 1 3 1 Nat.one_pos (by decide) 1
    exact le_trans (le_of_eq (hsub (by norm_num) (by norm_num))) h
  · exact not_genTrap_indistinguishableWithin_range (n := fun _ => 1) (mbar := fun _ => 1)
      (w := fun _ => 3) (η := fun _ => 1) (H := fun _ => 1) 0 (hlt (by norm_num) (by norm_num))
  · have h := one_sub_le_advantage_binaryTrapdoorFixedRangeDist (w := fun _ => 2) 0
    exact le_trans (le_of_eq (hsub (by norm_num) (by norm_num))) h
  · have h := one_sub_le_advantage_genTrapFixedRangeDist (w := fun _ => 2) 0
    exact le_trans (le_of_eq (hsub (by norm_num) (by norm_num))) h
  · have h := one_sub_le_advantage_genTrapFixedRangeDist (w := fun _ => 3) 0
    exact le_trans (le_of_eq (hsub (by norm_num) (by norm_num))) h
