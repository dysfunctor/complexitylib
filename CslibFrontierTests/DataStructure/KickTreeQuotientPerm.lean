/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.KickTree.QuotientPerm
import CslibFrontier.Probability.PMF.Event

/-!
# Tests for universal key-quotienting bijection (`KickTree.QuotientPerm`)

Verifies:
* concrete forward/inverse round-trip bijectivity (`quotientPermDecode ∘ quotientPermEncode` and
  `quotientPermEncode ∘ quotientPermDecode`, plus bit-level `caseBEquiv` evaluation) in both
  **Case A** (`m + caseAGap c n ≤ a`) and **Case B** (`a < m + caseAGap c n`, including tight
  `a = m` with `0`-bit quotients and odd intra-shard suffix width `suffixBits a m`), together with
  intra-shard suffix injectivity (`injOn_yR_of_caseBShard_eq`);
* universal full-quotient bit-width bound `mul_fullQuotBits_le_clog_choose` across `n = 0`,
  `U < n`, `U = n`, `U = 2 * n`, and super-exponential `U = 2 ^ (2 ^ n)`;
* non-vacuity of `prob_fullQuotientPerm_forall_mem_le`,
  `prob_fullQuotientPerm_forall_mem_perKey_le`, and `prob_concreteCaseB_shardLoad_outside_le`
  across both tight small universes (`U = n`, `U = 2 * n`) and super-exponential universes
  (`U = 2 ^ (2 ^ n)`).
-/

public section

namespace CslibFrontierTests.DataStructure.KickTreeQuotientPerm

open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.KickTree
open Cslib.Probability Finset

/-! ## 1. Concrete round-trip bijectivity in Case A and Case B -/

/-- Sample round bundle in **Case A** (`c = 0, n = 2, m = 1, a = 5`, where
`m + caseAGap 0 2 = 1 + 3 = 4 ≤ 5 = a`). -/
def sampleCaseARounds : QuotientPermRounds 5 1 0 2 where
  caseA :=
    { g₀ := fun x => ⟨(11 * x.val + 5) % 16, Nat.mod_lt _ (by decide)⟩
      g₁ := fun q => ⟨(q.val + 1) % 2, Nat.mod_lt _ (by decide)⟩ }
  caseB :=
    { fShard := fun _ => 0
      nrBlocks := fun _ => ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩ }

example : 1 + caseAGap 0 2 ≤ 5 := by decide

/-- Case A forward-then-inverse and inverse-then-forward bijectivity on all `32` keys, plus a
concrete check that `quotientPermEncode` scrambles keys nontrivially. -/
theorem caseA_roundtrip_and_nontrivial :
    (∀ u : Fin 32,
      quotientPermDecode (by decide : 1 ≤ 5) sampleCaseARounds
        (quotientPermEncode (by decide : 1 ≤ 5) sampleCaseARounds u) = u) ∧
    (∀ p : Fin 2 × Fin 16,
      quotientPermEncode (by decide : 1 ≤ 5) sampleCaseARounds
        (quotientPermDecode (by decide : 1 ≤ 5) sampleCaseARounds p) = p) ∧
    quotientPermEncode (by decide : 1 ≤ 5) sampleCaseARounds ⟨13, by decide⟩ ≠
      (⟨1, by decide⟩, ⟨6, by decide⟩) := by
  decide

/-- Concrete 2-block **Case B** round functions at tight `a = m = 2` (`0`-bit quotients, odd
`suffixBits 2 2 = 1`). -/
def sampleCaseBTight2 : CaseBRounds 2 2 2 where
  fShard := fun y => ⟨(y.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
  nrBlocks := fun r =>
    { f₀ := fun _ => ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩
      f₁ := fun _ => 0
      f₂ := fun _ => ⟨(r.val + 1) % 2, Nat.mod_lt _ (by decide)⟩ }

example : 2 < 2 + caseAGap 0 4 ∧ suffixBits 2 2 % 2 = 1 := by decide

/-- Concrete bit-level evaluation and round-trip bijectivity of `caseBEquiv` at tight `a = m = 2`
across all `4` keys and `Fin 4 × Fin 1` pairs. -/
theorem caseB_tight_roundtrip :
    (∀ u : Fin 4,
      (caseBEquiv (by decide : 2 ≤ 2) sampleCaseBTight2).symm
        (caseBEquiv (by decide : 2 ≤ 2) sampleCaseBTight2 u) = u) ∧
    (∀ p : Fin 4 × Fin 1,
      caseBEquiv (by decide : 2 ≤ 2) sampleCaseBTight2
        ((caseBEquiv (by decide : 2 ≤ 2) sampleCaseBTight2).symm p) = p) ∧
    (caseBEquiv (by decide : 2 ≤ 2) sampleCaseBTight2 ⟨0, by decide⟩).1 ≠ ⟨0, by decide⟩ := by
  simp only [caseBEquiv, Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.prodCongr_symm,
    Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.coe_refl, nrComposedEquiv_succ,
    nrComposedEquiv_zero]
  decide

/-- Concrete 2-block **Case B** round functions with odd `suffixBits 4 3 = 3` (`m = 3, a = 4`). -/
def sampleCaseBOdd2 : CaseBRounds 4 3 2 where
  fShard := fun y => ⟨(y.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
  nrBlocks := fun r =>
    { f₀ := fun zL => ⟨(zL.val + r.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
      f₁ := fun zR => ⟨(zR.val + r.val) % 2, Nat.mod_lt _ (by decide)⟩
      f₂ := fun wL => ⟨(3 * wL.val + 2) % 4, Nat.mod_lt _ (by decide)⟩ }

example : 4 < 3 + caseAGap 0 8 ∧ suffixBits 4 3 = 3 := by decide

/-- Odd-suffix (`a' = 3`) Case B bit-level round-trip across all `16` keys, nontrivial key
scrambling, `quotientPermDecode` / `quotientPermEncode` round-trip, and intra-shard suffix
injectivity. -/
theorem caseB_oddSuffix_roundtrip (rFull : QuotientPermRounds 4 3 0 8) :
    (caseBEquiv (by decide : 3 ≤ 4) sampleCaseBOdd2).symm
      (caseBEquiv (by decide : 3 ≤ 4) sampleCaseBOdd2 ⟨11, by decide⟩) = ⟨11, by decide⟩ ∧
    caseBEquiv (by decide : 3 ≤ 4) sampleCaseBOdd2
      ((caseBEquiv (by decide : 3 ≤ 4) sampleCaseBOdd2).symm (⟨5, by decide⟩, ⟨1, by decide⟩)) =
        (⟨5, by decide⟩, ⟨1, by decide⟩) ∧
    caseBEquiv (by decide : 3 ≤ 4) sampleCaseBOdd2 ⟨11, by decide⟩ ≠
      (⟨3, by decide⟩, ⟨1, by decide⟩) ∧
    (∀ u : Fin 16,
      quotientPermDecode (by decide : 3 ≤ 4) rFull
        (quotientPermEncode (by decide : 3 ≤ 4) rFull u) = u) ∧
    Set.InjOn (keySuffix (by decide : 3 ≤ 4))
      {u : Fin 16 | caseBShard (by decide : 3 ≤ 4) sampleCaseBOdd2 u = 0} := by
  refine ⟨?_, ?_, ?_,
    fun u => quotientPermDecode_quotientPermEncode (by decide : 3 ≤ 4) rFull u,
    injOn_yR_of_caseBShard_eq (by decide : 3 ≤ 4) sampleCaseBOdd2 0⟩
  · simp only [caseBEquiv, Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.prodCongr_symm,
      Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.coe_refl, nrComposedEquiv_succ,
      nrComposedEquiv_zero]
    decide
  · simp only [caseBEquiv, Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.prodCongr_symm,
      Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.coe_refl, nrComposedEquiv_succ,
      nrComposedEquiv_zero]
    decide
  · simp only [caseBEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      nrComposedEquiv_succ, nrComposedEquiv_zero]
    decide

/-! ## 2. Full-quotient bit-width bound across boundary regimes -/

/-- Concrete evaluation of `fullQuotBits` and `mul_fullQuotBits_le_clog_choose` at `n = 0`,
`U < n`, `U = n = 8` (`fullQuotBits 8 8 = 0`), and `U = 8, n = 4` (`fullQuotBits 8 4 = 1`). -/
example :
    fullQuotBits 100 0 = 7 ∧
    fullQuotBits 5 8 = 0 ∧
    0 * fullQuotBits 100 0 ≤ Nat.clog 2 ((100 : ℕ).choose 0) + 2 * 0 ∧
    fullQuotBits 8 8 = 0 ∧
    fullQuotBits 8 4 = 1 ∧
    8 * fullQuotBits 8 8 ≤ Nat.clog 2 ((8 : ℕ).choose 8) + 2 * 8 ∧
    8 * fullQuotBits 5 8 ≤ Nat.clog 2 ((5 : ℕ).choose 8) + 2 * 8 ∧
    4 * fullQuotBits 8 4 ≤ Nat.clog 2 ((8 : ℕ).choose 4) + 2 * 4 := by
  decide

/-- Symbolic check at super-exponential `U = 2 ^ (2 ^ n)` for both `mul_fullQuotBits_le_clog_choose`
and `mul_fullQuotBits_add_valBits_le_optBits`. -/
theorem fullQuotBits_superexponential_bound (n V : ℕ) :
    n * fullQuotBits (2 ^ (2 ^ n)) n ≤ Nat.clog 2 ((2 ^ (2 ^ n)).choose n) + 2 * n ∧
    n * (fullQuotBits (2 ^ (2 ^ n)) n + FeistelQuotient.valBits V) ≤
      Dynamic.optBits (2 ^ (2 ^ n)) V n + 2 * n :=
  ⟨mul_fullQuotBits_le_clog_choose _ _, mul_fullQuotBits_add_valBits_le_optBits _ _ _⟩

/-! ## 3. Non-vacuity across `U = n`, `U = 2n`, and `U = 2 ^ (2 ^ n)` -/

private def zeroQuotientPermSeed (a m b_aux c n : ℕ) : QuotientPermSeed a m b_aux c n where
  top := 0
  α₀ := 0
  botA₀ := 0
  α₁ := 0
  botA₁₂ := 0
  botShard := 0
  botNR := ⟨fun _ => ⟨0, 0, 0⟩⟩
  botAuxB := 0

private theorem not_caseA_self {n : ℕ} (h4n : 4 ≤ n) :
    ¬ (bucketIndexBits n + caseAGap 0 n ≤ FeistelQuotient.keyBits n) := by
  have hkey_le : FeistelQuotient.keyBits n ≤ bucketIndexBits n + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le
  have hclog2 : 2 ≤ Nat.clog 2 (max n 2) :=
    (by decide : 2 = Nat.clog 2 4).trans_le (Nat.clog_mono_right 2 (by omega))
  unfold caseAGap
  omega

private theorem fullBucket_zeroSeed_val {n : ℕ} (h4n : 4 ≤ n) (u : Fin n)
    (hu : u.val < 2 ^ bucketIndexBits n) :
    (fullBucket (le_rfl : n ≤ n)
      (zeroQuotientPermSeed (FeistelQuotient.keyBits n) (bucketIndexBits n) 2 0 n) u).val =
      u.val := by
  set a := FeistelQuotient.keyBits n
  set m := bucketIndexBits n
  set θ₀ := zeroQuotientPermSeed a m 2 0 n
  have hnr : nrComposedEquiv (suffixBits a m) (nrRounds 0) (concreteRounds θ₀).caseB.nrBlocks =
      Equiv.refl _ :=
    nrComposedEquiv_zero_blocks _ _ _ (fun _ _ => simpleTabEval_zero _)
      (fun _ _ => simpleTabEval_zero _) (fun _ _ => simpleTabEval_zero _)
  have hfsh : (concreteRounds θ₀).caseB.fShard = 0 := funext fun _ => simpleTabEval_zero _
  have hxor : ∀ {k : ℕ} (x : Fin (2 ^ k)), x ^^^ 0 = x := fun x => by simp
  dsimp only [fullBucket, concreteBucket, quotientPermEquiv]
  simp only [not_caseA_self h4n, ↓reduceIte]
  dsimp only [caseBEquiv, shardLocalMergeEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.coe_refl, id_eq, Equiv.prodAssoc_symm_apply,
    FeistelPerm.feistelPairEquiv_apply, FeistelPerm.feistelPair, FeistelPerm.feistelHead]
  rw [hnr, hfsh]
  simp only [Pi.zero_apply, hxor]
  change u.val % 2 ^ shardBits m +
      2 ^ shardBits m * ((u.val / 2 ^ shardBits m) % 2 ^ localBucketBits m) = u.val
  have hloc_div : u.val / 2 ^ shardBits m < 2 ^ localBucketBits m := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      Nat.sub_add_cancel (shardBits_le_bucketBits _)]
    exact hu
  rw [Nat.mod_eq_of_lt hloc_div, Nat.mod_add_div]

private theorem fullAux_zeroSeed_eq_zero {n : ℕ} (h4n : 4 ≤ n) (u : Fin n) :
    fullAux (le_rfl : n ≤ n)
      (zeroQuotientPermSeed (FeistelQuotient.keyBits n) (bucketIndexBits n) 2 0 n) u = 0 := by
  dsimp only [fullAux, concreteAux]
  simp only [not_caseA_self h4n, ↓reduceIte, zeroQuotientPermSeed, doubleTabHash,
    simpleTabEval_zero]

/-- Tight `U = n` (`0`-bit quotients, Case B) non-vacuity of `prob_fullQuotientPerm_forall_mem_le`
and `fullDecode` round-trip key recovery, using a 2-bucket target set `{0, 2 ^ shardBits m}`
inside shard `0` with an explicit positive-measure witness (`0 < p_hit`) and `< 1` upper bound. -/
theorem fullQuotientPerm_tight_universe_nonvacuous :
    let n := quotientPermThreshold 0
    let m := bucketIndexBits n
    let hpow_lt_m : 2 ^ shardBits m < 2 ^ m :=
      Nat.pow_lt_pow_right Nat.one_lt_two
        (Nat.div_lt_self
          (Nat.log_pos Nat.one_lt_two
            (le_trans (by decide : 2 ≤ 4) (four_le_quotientPermThreshold 0)))
          Nat.one_lt_two)
    let hpow_lt_n : 2 ^ shardBits m < n :=
      hpow_lt_m.trans_le
        (Nat.pow_log_le_self 2
          (lt_of_lt_of_le (by decide : 0 < 4) (four_le_quotientPermThreshold 0)).ne')
    let u₀ : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 4) (four_le_quotientPermThreshold 0)⟩
    let u₁ : Fin n := ⟨2 ^ shardBits m, hpow_lt_n⟩
    let b₀ : Fin (2 ^ m) := 0
    let b₁ : Fin (2 ^ m) := ⟨2 ^ shardBits m, hpow_lt_m⟩
    let T : Finset (Fin n) := {u₀, u₁}
    let B : Finset (Fin (2 ^ m)) := {b₀, b₁}
    ∃ hnU : n ≤ n,
      (∀ (θ : QuotientPermSeed (FeistelQuotient.keyBits n) m 2 0 n) (u : Fin n),
        fullDecode hnU θ (fullBucket hnU θ u, fullQuot hnU θ u) = embedKey u) ∧
      let p_hit := ((PMF.uniformOfFintype
          (QuotientPermSeed (FeistelQuotient.keyBits n) m 2 0 n)).toOuterMeasure
        {θ | ∀ u ∈ T,
          fullBucket hnU θ u ∈ B ∧
          fullAux hnU θ u ∈ ({0} : Finset (Fin (2 ^ 2)))}).toReal
      let rhs := (((2 : ℝ) / (2 ^ m : ℝ)) * ((1 : ℝ) / (2 ^ 2 : ℝ))) ^ 2 + 1 / (n : ℝ)
      0 < p_hit ∧ p_hit ≤ rhs ∧ rhs < 1 := by
  intro n m hpow_lt_m hpow_lt_n u₀ u₁ b₀ b₁ T B
  have h4n : 4 ≤ n := four_le_quotientPermThreshold 0
  refine ⟨le_rfl, fun θ u => fullDecode_fullBucket_fullQuot le_rfl θ u, ?_, ?_, ?_⟩
  · refine (PMF.toOuterMeasure_toReal_pos_iff _ _).mpr
      ⟨zeroQuotientPermSeed (FeistelQuotient.keyBits n) m 2 0 n, ?_,
        PMF.mem_support_uniformOfFintype _⟩
    intro u hu
    refine ⟨?_, mem_singleton.mpr (fullAux_zeroSeed_eq_zero h4n u)⟩
    rcases mem_insert.mp hu with rfl | hu₁
    · rw [show fullBucket (le_rfl : n ≤ n)
        (zeroQuotientPermSeed (FeistelQuotient.keyBits n) m 2 0 n) u₀ = b₀ from
        Fin.ext (fullBucket_zeroSeed_val h4n u₀ (Nat.two_pow_pos m))]
      exact mem_insert_self _ _
    · rw [mem_singleton.mp hu₁, show fullBucket (le_rfl : n ≤ n)
        (zeroQuotientPermSeed (FeistelQuotient.keyBits n) m 2 0 n) u₁ = b₁ from
        Fin.ext (fullBucket_zeroSeed_val h4n u₁ hpow_lt_m)]
      exact mem_insert_of_mem (mem_singleton_self _)
  · have h2κ : 2 ≤ quotientPermInd 0 n := (quotientPermInd_le_self_of_threshold le_rfl).2.1
    have hT_card : #T = 2 :=
      card_pair fun h => (Nat.two_pow_pos (shardBits m)).ne' (congrArg Fin.val h).symm
    have hB_card : #B = 2 :=
      card_pair fun h => (Nat.two_pow_pos (shardBits m)).ne' (congrArg Fin.val h).symm
    have hB_shard : ∀ b ∈ B, bucketShard m b = 0 := by
      intro b hb
      rcases mem_insert.mp hb with rfl | hb₁
      · exact Fin.ext (by
          simp [b₀, bucketShard, FeistelPerm.bitDomainEquiv, FeistelQuotient.keyLow])
      · rw [mem_singleton.mp hb₁]
        exact Fin.ext (by
          simp [b₁, bucketShard, FeistelPerm.bitDomainEquiv, FeistelQuotient.keyLow])
    have hbound := prob_fullQuotientPerm_forall_mem_le (U := n) (b_aux := 2) (c := 0) (n := n)
      le_rfl le_rfl (S := T) (T := T) (by omega) Subset.rfl (by omega)
      0 B hB_shard ({0} : Finset (Fin (2 ^ 2)))
    simpa only [hT_card, hB_card, card_singleton, Nat.cast_ofNat, Nat.cast_one, zero_add,
      pow_one] using hbound
  · have h4m_nat : 4 ≤ 2 ^ m :=
      (by decide : 4 ≤ 2 ^ 2).trans
        (Nat.pow_le_pow_right two_pos (Nat.le_log_of_pow_le Nat.one_lt_two h4n))
    have h4m : (4 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast h4m_nat
    have h4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4n
    have hterm : ((2 : ℝ) / (2 ^ m : ℝ)) * ((1 : ℝ) / (2 ^ 2 : ℝ)) ≤ 1 / 8 := by
      have hdiv : (2 : ℝ) / (2 ^ m : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hsq : (((2 : ℝ) / (2 ^ m : ℝ)) * ((1 : ℝ) / (2 ^ 2 : ℝ))) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hterm 2
    have hinv : 1 / (n : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4r
    linarith

/-- Per-key multiplicative bound `prob_fullQuotientPerm_forall_mem_perKey_le` across both
`U = 2 * n` (Case B) and super-exponential `U = 2 ^ (2 ^ n)` (Case A, strictly violating
`log U ≤ poly(log n)`). -/
theorem fullQuotientPerm_perKey_small_and_huge_nonvacuous :
    let n := quotientPermThreshold 0
    ∀ U : ℕ, (U = 2 * n ∨ U = 2 ^ (2 ^ n)) →
      ∃ hnU : n ≤ U,
        ∀ (B : Fin U → Finset (Fin (2 ^ bucketIndexBits n))),
          (∀ u : Fin U, ∀ b ∈ B u, bucketShard (bucketIndexBits n) b = 0) →
          ∀ (A : Fin U → Finset (Fin (2 ^ 3))) (T : Finset (Fin U)),
            #T ≤ quotientPermInd 0 n →
            let Seed := QuotientPermSeed (FeistelQuotient.keyBits U) (bucketIndexBits n) 3 0 n
            ((PMF.uniformOfFintype Seed).toOuterMeasure
              {θ | ∀ u ∈ T, fullBucket hnU θ u ∈ B u ∧ fullAux hnU θ u ∈ A u}).toReal ≤
              2 * (∏ u ∈ T, (((#(B u) : ℝ) / (2 ^ bucketIndexBits n : ℝ)) *
                ((#(A u) : ℝ) / (2 ^ 3 : ℝ)))) + 1 / (n : ℝ) := by
  intro n U hU
  have hnU : n ≤ U := by
    rcases hU with rfl | rfl
    · omega
    · exact Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le
  refine ⟨hnU, fun B hB A T hT => ?_⟩
  obtain ⟨_, _, hκ_n, _⟩ := quotientPermInd_le_self_of_threshold (c := 0) (n := n) le_rfl
  have hbound := prob_fullQuotientPerm_forall_mem_perKey_le (b_aux := 3) (c := 0)
    hnU le_rfl (S := T) (T := T) (hT.trans hκ_n) Subset.rfl hT 0 B (fun u _ => hB u) A
  simpa only [zero_add, pow_one] using hbound

/-- Non-vacuity of `prob_concreteCaseB_shardLoad_outside_le` at `n = quotientPermThreshold 0`,
`a = 7, m = 2` (`2` shards, 64-key half-domain `S = {u : Fin 128 | (bitDomainEquiv _ u).1 = 0}`,
mean load `32`), `k_mom = 3`, and `a_dev = 24`, proving both positive failure probability
`0 < p_bad` (witnessed by the all-zero seed sending all `64` keys in `S` to shard `0`) and a
nontrivial failure bound `≤ 65 / 128 < 1`. -/
theorem shardLoad_concentration_nonvacuous :
    let n := quotientPermThreshold 0
    let S : Finset (Fin 128) :=
      univ.filter fun u => (FeistelPerm.bitDomainEquiv (by decide : shardBits 2 ≤ 7) u).1 = 0
    let p_bad := ((PMF.uniformOfFintype (QuotientPermSeed 7 2 1 0 n)).toOuterMeasure
      {θ | ∃ σ : Fin 2,
        (24 : ℝ) ≤ |(#(S.filter
            fun u => bucketShard 2 (concreteBucket (by decide : 2 ≤ 7) θ u) = σ) : ℝ) -
          32|}).toReal
    let rhs := 1 / (8 * (n : ℝ) ^ 2) + 4 * ((3 : ℝ) * 3 * 32 / 24 ^ 2) ^ 3
    0 < p_bad ∧ p_bad ≤ rhs ∧ rhs ≤ 65 / 128 := by
  intro n S p_bad rhs
  have h4n : 4 ≤ n := four_le_quotientPermThreshold 0
  have hclog2 : 2 ≤ Nat.clog 2 (max n 2) :=
    (by decide : 2 = Nat.clog 2 4).trans_le (Nat.clog_mono_right 2 (by omega))
  have hcaseB : 7 < 2 + caseAGap 0 n := by
    unfold caseAGap
    omega
  have hS_card : #S = 64 :=
    (Finset.card_bij (t := (univ : Finset (Fin 64)))
      (fun u _ => (FeistelPerm.bitDomainEquiv (by decide : shardBits 2 ≤ 7) u).2)
      (fun _ _ => mem_univ _)
      (fun u₁ hu₁ u₂ hu₂ h => (FeistelPerm.bitDomainEquiv (by decide : shardBits 2 ≤ 7)).injective
        (Prod.ext ((mem_filter.mp hu₁).2.trans (mem_filter.mp hu₂).2.symm) h))
      (fun y _ => ⟨(FeistelPerm.bitDomainEquiv (by decide : shardBits 2 ≤ 7)).symm (0, y),
        mem_filter.mpr ⟨mem_univ _, by simp⟩, by simp⟩)).trans (by simp)
  have hp_pos : 0 < p_bad := by
    let θ₀ := zeroQuotientPermSeed 7 2 1 0 n
    refine (PMF.toOuterMeasure_toReal_pos_iff _ _).mpr
      ⟨θ₀, ⟨0, ?_⟩, PMF.mem_support_uniformOfFintype _⟩
    have hfilt : S.filter
        (fun u => bucketShard 2 (concreteBucket (by decide : 2 ≤ 7) θ₀ u) = 0) = S :=
      filter_true_of_mem fun u hu => by
        have hsh : bucketShard 2 (concreteBucket (by decide : 2 ≤ 7) θ₀ u) =
            caseBShard (by decide : 2 ≤ 7) (concreteRounds θ₀).caseB u := by
          simp [concreteBucket, quotientPermEquiv, not_le.mpr hcaseB, caseBShard]
        rw [hsh, caseBShard_eq_feistelHead]
        dsimp only [FeistelPerm.feistelHead, concreteRounds, θ₀, zeroQuotientPermSeed,
          doubleTabHash]
        rw [(mem_filter.mp hu).2, simpleTabEval_zero]
        simp
    rw [hfilt, hS_card]
    norm_num
  have hp_le : p_bad ≤ rhs := by
    have hcb := quotientPermCharBits_eq n
    have hind := quotientPermInd_eq 0 n
    have h := prob_concreteCaseB_shardLoad_outside_le (b_aux := 1) (c := 0) (k_mom := 3)
      (a := 7) (m := 2) (n := n) (by decide) hcaseB le_rfl (by omega) (by decide) (by omega)
      S (a_dev := 24) (by norm_num [hS_card, shardBits]) (by norm_num)
    have hmean : (#S : ℝ) / (2 ^ shardBits 2 : ℝ) = 32 := by norm_num [hS_card, shardBits]
    have hset :
        {θ : QuotientPermSeed 7 2 1 0 n | ∃ σ : Fin 2,
          (24 : ℝ) ≤ |(#(S.filter
              fun u => bucketShard 2 (concreteBucket (by decide : 2 ≤ 7) θ u) = σ) : ℝ) - 32|} =
        {θ | ∃ σ : Fin (2 ^ shardBits 2),
          (24 : ℝ) ≤ |(#(S.filter
              fun u => bucketShard 2 (concreteBucket (by decide : 2 ≤ 7) θ u) = σ) : ℝ) -
            (#S : ℝ) / (2 ^ shardBits 2 : ℝ)|} :=
      Set.ext fun θ => exists_congr fun σ => by rw [hmean]
    dsimp only [p_bad]
    rw [hset]
    simpa only [rhs, hmean, zero_add, Nat.cast_ofNat,
      show (2 : ℝ) ^ 2 = 4 by norm_num] using h
  refine ⟨hp_pos, hp_le, ?_⟩
  have h4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4n
  have hinv : 1 / (8 * (n : ℝ) ^ 2) ≤ 1 / 128 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have htail : (4 : ℝ) * ((3 : ℝ) * 3 * 32 / 24 ^ 2) ^ 3 = 1 / 2 := by norm_num
  dsimp only [rhs]
  linarith

end CslibFrontierTests.DataStructure.KickTreeQuotientPerm
