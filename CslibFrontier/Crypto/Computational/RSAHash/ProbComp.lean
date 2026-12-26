/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import CslibFrontier.Languages.Probabilistic.Retry
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Probabilistic.Retry
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Retry
import CslibFrontier.Foundations.Analysis.ENNRealGeomSum
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Fair-coin base sampling for the RSA hash

`rsaHashSampleBase n pk` samples a nontrivial RSA hash base `y` from fair coins in strict
polynomial time: it runs up to `n + 1` independent trials of drawing `pk.N.size + (n + 1)` fair
bits reduced modulo `pk.N` (`ProbComp.sampleModNat`), returning the first residue strictly above `1`
and coprime to `pk.N`, and falling back to `if pk.N ≤ 1 then 1 else pk.N - 1` if all `n + 1` trials
fail. Excluding the trivial base `y = 1` (and running `n + 1 ≥ 1` trials even at `n = 0`, with
nontrivial unit fallback `pk.N - 1` whenever `2 < pk.N`) is a library-hardening guard beyond
textbook uniform sampling on `(ZMod N)ˣ` ([BonehShoup2023], §10.6.2, p. 415): at `y = 1`,
`y ^ b ≡ 1 [MOD N]` for every `b`, which would let a constant 0-work adversary outputting
`((1, 0), (1, 1))` find a valid collision. Note that the fallback `pk.N - 1` (congruent to `-1`
modulo `pk.N`) specifically excludes `y = 1` rather than all order-2 bases (`-1` remains an
order-2 unit when retries exhaust, and is the sole unit besides `1` on tiny moduli such as `N = 6`).
Whenever `2 < pk.N` (in particular for every `RSADesc`, where `N = p * q ≥ 6`), every supported
output satisfies `1 < y < pk.N` and `Nat.Coprime y pk.N`.

For every RSA modulus `N = p * q` of distinct primes `p` and `q`, Euler's totient satisfies
`φ(N) ≥ 2` and `N ≤ 3 * φ(N) ≤ 6 * (φ(N) - 1)` (attained at `p = 2, q = 3`, where `N = 6` and
`φ(6) - 1 = 1`). Replacing the `n + 1` modular draws by exact uniform draws in `ZMod N` costs at
most `(n + 1) * N / 2 ^ (N.size + (n + 1)) ≤ (n + 1) / 2 ^ (n + 1)` in total variation distance
(`closeTo_replicate_sampleModIndex`), and `n + 1` independent uniform trials miss the nontrivial
units `{y : (ZMod N)ˣ // y ≠ 1}` with probability at most `(5 / 6) ^ (n + 1)`
(`OracleComp.evalWith_retry_some`, `CloseTo.of_one_sub_mul_le`), yielding total variation distance
at most `(5 / 6) ^ (n + 1) + (n + 1) / 2 ^ (n + 1)` between `rsaHashSampleBase n desc.publicKey`
and a uniform nontrivial unit in `{y : (ZMod desc.modulus)ˣ // y ≠ 1}`
(`closeTo_rsaHashSampleBase`).

Key setup (`rsaHashSetupProb`) and the Theorem 10.7 collision-resistance transfer under fair-coin
sampling live in `CslibFrontier/Crypto/Computational/RSAHash.lean`.

## Main definitions

* `Cslib.Crypto.rsaHashSampleBase`: hardened strict-PPT fair-coin base sampler returning a
  nontrivial unit residue (`1 < y < pk.N` coprime to `pk.N` whenever `2 < pk.N`).

## Main results

* `Cslib.Crypto.coprime_of_mem_support_rsaHashSampleBase`,
  `Cslib.Crypto.lt_of_mem_support_rsaHashSampleBase`,
  `Cslib.Crypto.one_lt_of_mem_support_rsaHashSampleBase`,
  `Cslib.Crypto.mem_support_rsaHashSampleBase_of_coprime`: support and nontrivial unit-residue
  guarantees.
* `Cslib.Crypto.isPPTOn_rsaHashSampleBase`: uniform strict-PPT certificate for fair-coin base
  sampling.
* `Cslib.Crypto.closeTo_rsaHashSampleBase`:
  `(5 / 6) ^ (n + 1) + (n + 1) / 2 ^ (n + 1)` total-variation distance bound against exact uniform
  nontrivial-unit sampling modulo `desc.modulus`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §10.6.2, Theorem 10.7, pp. 415–417.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Hardened strict-PPT fair-coin sampler for the RSA hash base `y` modulo `pk.N`: run `n + 1`
independent trials drawing `pk.N.size + (n + 1)` fair bits reduced modulo `pk.N`, returning the
first nontrivial unit residue (`1 < r` and `Nat.Coprime r pk.N`), or falling back to
`if pk.N ≤ 1 then 1 else pk.N - 1` (`pk.N - 1 > 1` coprime to `pk.N` whenever `2 < pk.N`) if all
`n + 1` trials fail. The fallback `pk.N - 1` specifically excludes `y = 1` (while `-1` modulo
`pk.N` remains an order-2 unit when retries exhaust on tiny moduli such as `N = 6`). Excluding
`y = 1` and running `n + 1 ≥ 1` trials is a library-hardening guard beyond [BonehShoup2023],
§10.6.2, p. 415. -/
@[expose] noncomputable def rsaHashSampleBase (n : ℕ) (pk : RSAPublicKey) : ProbComp ℕ := do
  let found ← OracleComp.retry (fun p : ℕ × Bool => p.2 = true)
    ((fun r => (r, decide (1 < r) && decide (Nat.Coprime r pk.N))) <$>
      ProbComp.sampleModNat (pk.N.size + (n + 1)) pk.N) (n + 1)
  return match found with
    | some p => p.1
    | none => if pk.N ≤ 1 then 1 else pk.N - 1

/-! ### Support guarantees and strict-PPT certificate -/

/-- Every supported output of `rsaHashSampleBase n pk` is coprime to `pk.N`. -/
theorem coprime_of_mem_support_rsaHashSampleBase {n : ℕ} {pk : RSAPublicKey} {y : ℕ}
    (hy : y ∈ (ProbComp.eval (rsaHashSampleBase n pk)).support) :
    Nat.Coprime y pk.N := by
  unfold rsaHashSampleBase at hy
  supp_cases hy with ⟨found, hfound, rfl⟩
  cases found with
  | none =>
    dsimp only
    split_ifs with hle
    · exact Nat.coprime_one_left pk.N
    · have hadd : (pk.N - 1) + 1 = pk.N := by omega
      rw [← hadd]
      simp
  | some p =>
    rw [ProbComp.support_eval] at hfound
    obtain ⟨hgood, hmem⟩ := OracleComp.mem_supportWith_retry hfound
    supp_cases hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgood
    exact hgood.2

/-- Whenever `1 < pk.N`, every supported output of `rsaHashSampleBase n pk` lies below `pk.N`. -/
theorem lt_of_mem_support_rsaHashSampleBase {n : ℕ} {pk : RSAPublicKey} {y : ℕ}
    (hN : 1 < pk.N) (hy : y ∈ (ProbComp.eval (rsaHashSampleBase n pk)).support) :
    y < pk.N := by
  unfold rsaHashSampleBase at hy
  supp_cases hy with ⟨found, hfound, rfl⟩
  cases found with
  | none =>
    dsimp only
    split_ifs <;> omega
  | some p =>
    rw [ProbComp.support_eval] at hfound
    obtain ⟨_, hmem⟩ := OracleComp.mem_supportWith_retry hfound
    supp_cases hmem with ⟨r, hr, ⟨rfl, _⟩⟩
    exact ProbComp.lt_of_mem_support_sampleModNat (Nat.zero_lt_of_lt hN)
      (by rwa [ProbComp.support_eval])

/-- Whenever `2 < pk.N`, every supported output of `rsaHashSampleBase n pk` is strictly greater
than `1` (excluding the trivial base `y = 1` at every `n`, including `n = 0`). -/
theorem one_lt_of_mem_support_rsaHashSampleBase {n : ℕ} {pk : RSAPublicKey} {y : ℕ}
    (hN : 2 < pk.N) (hy : y ∈ (ProbComp.eval (rsaHashSampleBase n pk)).support) :
    1 < y := by
  unfold rsaHashSampleBase at hy
  supp_cases hy with ⟨found, hfound, rfl⟩
  cases found with
  | none =>
    dsimp only
    split_ifs <;> omega
  | some p =>
    rw [ProbComp.support_eval] at hfound
    obtain ⟨hgood, hmem⟩ := OracleComp.mem_supportWith_retry hfound
    supp_cases hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgood
    exact hgood.1

instance (desc : RSADesc) : Nonempty {y : (ZMod desc.modulus)ˣ // y ≠ 1} := by
  classical
  refine Fintype.card_pos_iff.mp ?_
  rw [Fintype.card_subtype_compl, ZMod.card_units_eq_totient, Fintype.card_subtype_eq,
    RSADesc.modulus, Nat.totient_mul ((Nat.coprime_primes desc.hp desc.hq).mpr desc.hpq),
    Nat.totient_prime desc.hp, Nat.totient_prime desc.hq]
  exact Nat.sub_pos_of_lt desc.totient_gt_one

/-- Every nontrivial unit residue `1 < y < pk.N` coprime to `pk.N` lies in the support of
`rsaHashSampleBase n pk` at every security parameter `n`. -/
theorem mem_support_rsaHashSampleBase_of_coprime {n : ℕ} {pk : RSAPublicKey} {y : ℕ}
    (h1 : 1 < y) (hy : y < pk.N) (hcop : Nat.Coprime y pk.N) :
    y ∈ (ProbComp.eval (rsaHashSampleBase n pk)).support := by
  simp only [rsaHashSampleBase, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff]
  refine ⟨some (y, true), ?_, rfl⟩
  rw [OracleComp.retry_succ, ProbComp.eval_bind, PMF.mem_support_bind_iff]
  refine ⟨(y, true), ?_, by simp⟩
  rw [ProbComp.eval_map, PMF.mem_support_map_iff]
  refine ⟨y, ?_, by simp [decide_eq_true h1, decide_eq_true hcop]⟩
  rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff]
  have hy2 : y < 2 ^ (pk.N.size + (n + 1)) :=
    (hy.trans (Nat.lt_size_self pk.N)).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two
      (Nat.le_add_right _ _))
  exact ⟨⟨y, hy2⟩, Probability.PMF.mem_support_uniformOfFintype _, Nat.mod_eq_of_lt hy⟩

/-- `rsaHashSampleBase` is uniformly strict PPT in `(1ⁿ, pk)` with binary natural output. -/
theorem isPPTOn_rsaHashSampleBase :
    IsPPTOn (encProd encUnary encRSAPublicKey) encNat
      (fun p : ℕ × RSAPublicKey => rsaHashSampleBase p.1 p.2) := by
  have _ : ComputableInPolyTime Nat.size encNat encUnary := ComputableInPolyTime.binary_size
  have hfuel : ComputableInPolyTime (fun p : ℕ × RSAPublicKey => p.1 + 1)
      (encProd encUnary encRSAPublicKey) encUnary := by
    realize_ppt
  have hwidth : ComputableInPolyTime (fun p : ℕ × RSAPublicKey => p.2.N.size + (p.1 + 1))
      (encProd encUnary encRSAPublicKey) encUnary := by
    realize_ppt
  have hsample : IsPPTOn (encProd encUnary encRSAPublicKey) encNat
      (fun p : ℕ × RSAPublicKey => ProbComp.sampleModNat (p.2.N.size + (p.1 + 1)) p.2.N) :=
    isPPTOn_sampleModNat hwidth (by realize_ppt)
  have _ := @ComputableInPolyTime.binary_gcd'
  have hattempt : IsPPTOn (encProd encUnary encRSAPublicKey) (encProd encNat encBool)
      (fun p : ℕ × RSAPublicKey =>
        (fun r => (r, decide (1 < r) && decide (Nat.Coprime r p.2.N))) <$>
          ProbComp.sampleModNat (p.2.N.size + (p.1 + 1)) p.2.N) :=
    hsample.map_with (by realize_ppt [Nat.Coprime])
  have hretry := hattempt.retry (good := Prod.snd) (fuel := fun p => p.1 + 1) (by realize_ppt)
    hfuel
  refine (hretry.map_with (f := fun (p : ℕ × RSAPublicKey) (found : Option (ℕ × Bool)) =>
      match found with | some q => q.1 | none => if p.2.N ≤ 1 then 1 else p.2.N - 1)
      (by realize_ppt)).congr fun p => ?_
  simp only [rsaHashSampleBase, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map, Function.comp_def]

/-! ### Statistical closeness to ideal uniform unit sampling -/

/-- For any `RSADesc`, the non-nontrivial-unit fraction `1 - (φ(N) - 1) / N` is at most `5 / 6`
(attained at `p = 2, q = 3`, where `N = 6` and `φ(6) - 1 = 1`). -/
private theorem one_sub_totient_sub_one_mul_inv_le (desc : RSADesc) :
    1 - ((desc.modulus.totient - 1 : ℕ) : ℝ≥0∞) * (desc.modulus : ℝ≥0∞)⁻¹ ≤ 5 / 6 := by
  have h6 : (desc.modulus : ℝ≥0∞) ≤ 6 * ((desc.modulus.totient - 1 : ℕ) : ℝ≥0∞) := by
    rw [RSADesc.modulus, Nat.totient_mul ((Nat.coprime_primes desc.hp desc.hq).mpr desc.hpq),
      Nat.totient_prime desc.hp, Nat.totient_prime desc.hq]
    exact_mod_cast (show desc.p * desc.q ≤ 6 * ((desc.p - 1) * (desc.q - 1) - 1) by
      have ⟨h2, hp2, hq2⟩ := (⟨desc.totient_gt_one, desc.hp.two_le, desc.hq.two_le⟩ :
        2 ≤ (desc.p - 1) * (desc.q - 1) ∧ 2 ≤ desc.p ∧ 2 ≤ desc.q)
      zify [desc.hp.one_le, desc.hq.one_le, desc.totient_gt_one.le] at h2 hp2 hq2 ⊢
      nlinarith)
  rw [tsub_le_iff_right, show (1 : ℝ≥0∞) = 5 / 6 + (6 : ℝ≥0∞)⁻¹ *
      ((desc.modulus : ℝ≥0∞) * (desc.modulus : ℝ≥0∞)⁻¹) by
    rw [ENNReal.mul_inv_cancel (NeZero.ne _) (by finiteness), mul_one, ← one_div, ← ENNReal.add_div,
      show (5 : ℝ≥0∞) + 1 = 6 by norm_num, ENNReal.div_self (by norm_num) (by finiteness)]]
  exact add_le_add le_rfl ((mul_le_mul_right (mul_le_mul_left h6 _) _).trans_eq (by
    rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by finiteness), one_mul]))

/-- When `1 < N`, a residue `x : ZMod N` coprime to `N` satisfies `1 < x.val` iff `x ≠ 1`. -/
private theorem one_lt_val_iff_ne_one {N : ℕ} [Fact (1 < N)] {x : ZMod N}
    (hc : x.val.Coprime N) : 1 < x.val ↔ x ≠ 1 := by
  have h0 : x.val ≠ 0 := fun h => (Fact.out : 1 < N).ne' ((Nat.coprime_zero_left N).mp (h ▸ hc))
  rw [← (ZMod.val_injective N).ne_iff, ZMod.val_one]
  omega

/-- Under one ideal uniform draw in `ZMod N` (`1 < N`), the nontrivial-unit check
`1 < r ∧ Nat.Coprime r N` passes with mass `(φ(N) - 1) / N`. -/
private theorem eval_idealAttempt_good (N : ℕ) [Fact (1 < N)] :
    (ProbComp.eval ((fun r => (r, decide (1 < r) && decide (Nat.Coprime r N))) <$>
        (ZMod.val <$> ProbComp.uniform (ZMod N)))).toOuterMeasure {p : ℕ × Bool | p.2 = true} =
      ((N.totient - 1 : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
  classical
  have hset : (Finset.univ.filter fun x : ZMod N => 1 < x.val ∧ x.val.Coprime N) =
      (Finset.univ.filter fun x : ZMod N => x.val.Coprime N).erase 1 :=
    Finset.ext fun _ => by simpa [Finset.mem_erase] using and_congr_left one_lt_val_iff_ne_one
  rw [ProbComp.eval_map, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype]
  simp only [Function.comp_apply, Set.mem_preimage, Set.mem_ofPred_eq, Bool.and_eq_true,
    decide_eq_true_eq, hset, ZMod.card]
  rw [Finset.card_erase_of_mem (by simp [ZMod.val_one]), ← Fintype.card_coe,
    ← Fintype.card_congr (ZMod.unitsEquivCoprime.trans (Equiv.subtypeEquivRight fun _ => by simp)),
    ZMod.card_units_eq_totient]

/-- Running `OracleComp.retry` for `k` attempts and taking `fallback` on failure has the same law
as drawing `k` independent samples via `OracleComp.replicate` and taking the first passing entry. -/
private theorem eval_retry_eq_replicate_firstSuccess (attempt : ProbComp ℕ) (good : ℕ → Bool)
    (fallback k : ℕ) :
    ProbComp.eval (do
      let found ← OracleComp.retry (fun p : ℕ × Bool => p.2 = true)
        ((fun r => (r, good r)) <$> attempt) k
      return match found with | some p => p.1 | none => fallback) =
    (ProbComp.eval (OracleComp.replicate k attempt)).map
      (fun xs => firstSuccess fallback (xs.map fun r => if good r then some r else none)) := by
  induction k with
  | zero => simp [OracleComp.retry_zero, OracleComp.replicate, firstSuccess_nil, pmf_norm]
  | succ k ih =>
    simp only [OracleComp.retry_succ, OracleComp.replicate_succ, pmf_norm]
    congr 1 with r : 1
    by_cases hg : good r
    · simp [hg, PMF.map, PMF.bind_const, pmf_norm]
    · simpa only [hg, Bool.false_eq_true, ↓reduceIte, List.map_cons, firstSuccess_cons,
        Option.getD_none, ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure] using ih

/-- **Total-variation distance bound for hardened fair-coin base sampling:** on every valid
`RSADesc`, `rsaHashSampleBase n desc.publicKey` is within
`(5 / 6) ^ (n + 1) + (n + 1) / 2 ^ (n + 1)` of the exact uniform nontrivial-unit residue law
`{y : (ZMod desc.modulus)ˣ // y ≠ 1}` modulo `desc.modulus`. -/
theorem closeTo_rsaHashSampleBase (desc : RSADesc) (n : ℕ) :
    CloseTo (ProbComp.eval (rsaHashSampleBase n desc.publicKey))
      ((PMF.uniformOfFintype {y : (ZMod desc.modulus)ˣ // y ≠ 1}).map
        fun y => (y.val : ZMod desc.modulus).val)
      ((5 / 6 : ℝ≥0) ^ (n + 1) + ((n + 1 : ℕ) : ℝ≥0) / 2 ^ (n + 1) : ℝ≥0) := by
  classical
  let N := desc.modulus
  have : Fact (1 < N) := ⟨desc.modulus_gt_one⟩
  let good (r : ℕ) := decide (1 < r) && decide (Nat.Coprime r N)
  let sel (xs : List ℕ) :=
    firstSuccess (if N ≤ 1 then 1 else N - 1) (xs.map fun r => if good r then some r else none)
  let mid := ((PMF.uniformOfFintype (Fin (n + 1) → ZMod N)).map
    fun v => List.ofFn fun j => (v j).val).map sel
  have hmod : CloseTo mid (ProbComp.eval (rsaHashSampleBase n desc.publicKey))
      (((n + 1 : ℕ) : ℝ≥0∞) / 2 ^ (n + 1)) := by
    rw [rsaHashSampleBase, eval_retry_eq_replicate_firstSuccess]
    refine ((ProbComp.sampleModIndex_eq_sampleModNat (N.size + (n + 1)) desc.modulus_pos ▸
      ProbComp.closeTo_replicate_sampleModIndex (n + 1) (N.size + (n + 1)) N).map sel).mono ?_
    rw [pow_add, mul_comm (2 ^ N.size), ← ENNReal.mul_div_mul_right ((n + 1 : ℕ) : ℝ≥0∞)
      (2 ^ (n + 1)) (show (2 : ℝ≥0∞) ^ N.size ≠ 0 by positivity) (by finiteness)]
    exact ENNReal.div_le_div_right (mul_le_mul_right (by exact_mod_cast N.lt_size_self.le) _) _
  let att := (fun r => (r, good r)) <$> (ZMod.val <$> ProbComp.uniform (ZMod N))
  have hq_le : (ProbComp.eval att).toOuterMeasure {p : ℕ × Bool | ¬ p.2 = true} ≤ 5 / 6 :=
    (PMF.toOuterMeasure_compl _ {p : ℕ × Bool | p.2 = true}).trans_le
      ((eval_idealAttempt_good N).symm ▸ one_sub_totient_sub_one_mul_inv_le desc)
  have hcard : Fintype.card {y : (ZMod N)ˣ // y ≠ 1} = N.totient - 1 := by
    simp [Fintype.card_subtype_compl, ZMod.card_units_eq_totient]
  have hideal : CloseTo mid
      ((PMF.uniformOfFintype {y : (ZMod N)ˣ // y ≠ 1}).map fun y => (y.val : ZMod N).val)
      ((5 / 6 : ℝ≥0∞) ^ (n + 1)) := by
    dsimp only [mid]
    rw [← ProbComp.eval_replicate_of_uniform (n + 1) (ZMod.val <$> ProbComp.uniform (ZMod N))
        ZMod.val (by rw [ProbComp.eval_map, ProbComp.eval_uniform]),
      ← eval_retry_eq_replicate_firstSuccess]
    refine CloseTo.of_one_sub_mul_le fun y => ?_
    by_cases hy : ∃ u : {y : (ZMod N)ˣ // y ≠ 1}, (u.val : ZMod N).val = y
    · obtain ⟨u, rfl⟩ := hy
      have hc := ZMod.val_coe_unit_coprime u.val
      refine (mul_le_mul_left (tsub_le_tsub_left (pow_le_pow_left hq_le (n + 1)) 1) _).trans ?_
      rw [PMF.map_apply_of_injective _
          (fun _ _ h => Subtype.ext (Units.ext (ZMod.val_injective N h))) u,
        PMF.uniformOfFintype_apply, hcard, ← ForMathlib.ENNReal.one_sub_mul_geom_sum
          (hq_le.trans (ENNReal.div_le_of_le_mul (by norm_num))) (n + 1),
        (PMF.toOuterMeasure_compl _ _).symm.trans
          ((congrArg _ (Set.ext fun _ => by simp)).trans (eval_idealAttempt_good N)),
        mul_right_comm, mul_right_comm _ (N : ℝ≥0∞)⁻¹, ENNReal.mul_inv_cancel
          (Nat.cast_ne_zero.mpr (hcard ▸ Fintype.card_pos).ne') (ENNReal.natCast_ne_top _),
        one_mul, ProbComp.eval_bind]
      refine (le_of_eq ?_).trans (PMF.le_map_apply _ _ (some ((u.val : ZMod N).val, true)))
      rw [ProbComp.eval_eq_evalWith (OracleComp.retry _ _ _), OracleComp.evalWith_retry_some,
        ite_eq_left rfl, ← ProbComp.eval_eq_evalWith, ProbComp.eval_map, ProbComp.eval_map,
        ProbComp.eval_uniform, PMF.map_comp, show ((u.val : ZMod N).val, true) =
          ((fun r => (r, good r)) ∘ ZMod.val) (u.val : ZMod N) by
            simp [good, decide_eq_true ((one_lt_val_iff_ne_one hc).mpr fun h =>
              u.property (Units.ext h)), decide_eq_true hc],
        PMF.map_apply_of_injective _ (fun _ _ h => ZMod.val_injective N (congrArg Prod.fst h)),
        PMF.uniformOfFintype_apply, ZMod.card]
    · simp [PMF.map_apply_eq_zero_of_forall_ne _ (b := y) fun u _ h => hy ⟨u, h⟩]
  refine (hmod.symm.trans hideal).mono (le_of_eq ?_)
  rw [add_comm, ENNReal.coe_add, ENNReal.coe_div (by positivity), ENNReal.coe_natCast,
    ENNReal.coe_pow, ENNReal.coe_pow, ENNReal.coe_div (by norm_num), ENNReal.coe_ofNat,
    ENNReal.coe_ofNat, ENNReal.coe_ofNat]

end Cslib.Crypto
