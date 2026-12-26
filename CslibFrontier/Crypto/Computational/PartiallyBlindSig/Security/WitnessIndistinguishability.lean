/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PartiallyBlindSig.Scheme
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Adaptive interactive signer witness indistinguishability for Abe–Okamoto signatures

This module establishes adaptive interactive signer witness indistinguishability for the
Abe–Okamoto CRYPTO 2000 partially blind Schnorr-OR signature construction over a
`PrimeOrderGroupFamily`: against any randomized adaptive distinguisher `(D₁, D₂)` that chooses
its challenge after seeing the signer's commitment, Mode `false` (using the secret key witness
`sk • g = pk`) and Mode `true` (using the tag witness `α • g = z`) produce identical distributions
in the ideal scalar model (`0` advantage) and remain within distinguishing advantage
`2 / F.order d + 6 / 2 ^ n` when signer coins are sampled by `F.pbsSampleSignerCoins n d`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.pbsWitnessIndistIdealGame`: adaptive interactive signer
  witness-indistinguishability game in the ideal scalar model.
* `Cslib.Crypto.PrimeOrderGroupFamily.pbsWitnessIndistWordGame`: word-level adaptive interactive
  signer witness-indistinguishability game using `F.pbsSampleSignerCoins n d`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.pbsWitnessIndistIdealGame_eq`: exact (`0` advantage)
  equality between Mode `false` and Mode `true` in the ideal scalar model.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_pbsWitnessIndistWordGame_le`: concrete word-level
  distinguishing advantage bound `≤ 2 / F.order d + 6 / 2 ^ n`.

## Implementation notes

Both signer modes are factored into the same normal form: sample `(a, b) ∈ ZMod q × ZMod q`
uniformly, feed `(a • g, b • g)` to `D₁` to obtain `(e, st)`, then sample the tag-branch
challenge `dv` uniformly and complete the response using `(sk, α)`. Mode `false` reaches this
form by a single bijection `(u, s, dv) ↦ ((u, s + dv * α), dv)` (`signerMode0Ideal_factor`);
Mode `true` uses `(u₁, c₁, dv₁) ↦ ((u₁ + c₁ * sk, dv₁), c₁)` followed by the uniform involutive
relabeling `c₁ ↦ e - c₁` (`signerMode1Ideal_factor`). The word-level bound then follows by two
applications of `F.closeTo_pbsSampleSignerCoins n d`.

## References

* Masayuki Abe and Tatsuaki Okamoto, *Provably Secure Partially Blind Signatures*, CRYPTO 2000.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 19.6.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.PartiallyBlindSig
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

private theorem nat_add_sub_mod_eq_zmod_sub_val {q : ℕ} [NeZero q] (a b : ℕ) :
    (a + (q - b % q)) % q = ((a : ZMod q) - b).val := by
  rw [← ZMod.val_natCast (n := q)]
  congr 1
  simp [ZMod.natCast_sub_mod_eq_neg, sub_eq_add_neg]

private def signerMode0Word (d : F.Desc) (sk z : List Bool) (sc : PbsSignerCoinsWord) :
    PbsCommitPairWord × (List Bool → PbsSignerRespWord) :=
  (F.pbsSignerCommitWord d z sc, fun e => F.pbsSignerRespondWord d sk e sc)

private def signerMode1Word (d : F.Desc) (pk α : List Bool) (sc : PbsSignerCoinsWord) :
    PbsCommitPairWord × (List Bool → PbsSignerRespWord) :=
  let g := F.encode d (F.generator d)
  let q := F.order d
  let a := F.add (d, F.smul (d, ofBits sc.u, g), F.smul (d, ofBits sc.s, pk))
  let b := F.smul (d, ofBits sc.d, g)
  (⟨a, b⟩, fun e =>
    let dval := (ofBits e + (q - ofBits sc.s % q)) % q
    let s := (ofBits sc.d + (q - (dval * ofBits α) % q)) % q
    ⟨(ofBits sc.u % q).bits, (ofBits sc.s % q).bits, s.bits, dval.bits⟩)

private def signerModeWord (d : F.Desc) (pk z : F.Carrier d)
    (sk α : ZMod (F.order d)) (mode : Bool) (sc : PbsSignerCoinsWord) :
    PbsCommitPairWord × (List Bool → PbsSignerRespWord) :=
  if mode then
    signerMode1Word F d (F.encode d pk) (F.encScalar d α) sc
  else
    signerMode0Word F d (F.encScalar d sk) (F.encode d z) sc

/-! ### Ideal signer witness indistinguishability -/

private noncomputable def signerMode0IdealPair (d : F.Desc) (sk : ZMod (F.order d))
    (z : F.Carrier d) :
    ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) →
      CommitPair (F.Carrier d) × (ZMod (F.order d) → SignerResp (F.order d))
  | (u, s, dv) =>
    let sc : SignerCoins (F.order d) := ⟨u, s, dv⟩
    (signerCommit (F.generator d) z sc, fun e => signerRespond sk sc e)

private noncomputable def signerMode1IdealPair (d : F.Desc) (pk : F.Carrier d)
    (α : ZMod (F.order d)) :
    ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) →
      CommitPair (F.Carrier d) × (ZMod (F.order d) → SignerResp (F.order d))
  | (u, s, dv) =>
    (⟨u • F.generator d + s • pk, dv • F.generator d⟩,
      fun e => ⟨u, s, dv - (e - s) * α, e - s⟩)

/-- Interactive signer witness-indistinguishability game in the ideal scalar model: Mode `false`
uses `sk` (`sk • g = pk`) and Mode `true` uses `α` (`α • g = z`), against an arbitrary adaptive
randomized distinguisher `(D₁, D₂)` choosing `e` after seeing `cm`. -/
noncomputable def pbsWitnessIndistIdealGame (d : F.Desc) (pk z : F.Carrier d)
    (sk α : ZMod (F.order d)) {St : Type}
    (D₁ : CommitPair (F.Carrier d) → PMF (ZMod (F.order d) × St))
    (D₂ : St → SignerResp (F.order d) → PMF Bool) (mode : Bool) : Game := do
  let p ← PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))
  let pair := if mode then signerMode1IdealPair F d pk α p else signerMode0IdealPair F d sk z p
  let query ← D₁ pair.1
  D₂ query.2 (pair.2 query.1)

private theorem signerMode0Ideal_factor (d : F.Desc) {pk z : F.Carrier d}
    {sk α : ZMod (F.order d)} (hα : α • F.generator d = z)
    {St : Type} (D₁ : CommitPair (F.Carrier d) → PMF (ZMod (F.order d) × St))
    (D₂ : St → SignerResp (F.order d) → PMF Bool) :
    F.pbsWitnessIndistIdealGame d pk z sk α D₁ D₂ false =
      (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind fun ab =>
        (D₁ ⟨ab.1 • F.generator d, ab.2 • F.generator d⟩).bind fun q =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun dv =>
            D₂ q.2 ⟨ab.1 - (q.1 - dv) * sk, q.1 - dv, ab.2 - dv * α, dv⟩ := by
  let e : (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) ≃
      ((ZMod (F.order d) × ZMod (F.order d)) × ZMod (F.order d)) :=
    { toFun := fun ⟨u, s, dv⟩ => ((u, s + dv * α), dv)
      invFun := fun ⟨⟨u, b⟩, dv⟩ => (u, b - dv * α, dv)
      left_inv := fun ⟨u, s, dv⟩ => by simp
      right_inv := fun ⟨⟨u, b⟩, dv⟩ => by simp }
  simp only [pbsWitnessIndistIdealGame, Bool.false_eq_true, ite_false]
  conv_rhs =>
    enter [2, ab]
    rw [PMF.bind_comm]
  relabel_uniform e.symm with p
  simp only [signerMode0IdealPair, signerCommit, signerRespond, e, Equiv.coe_fn_symm_mk]
  congr 2
  ext
  · simp
  · simp only [← hα]
    module

private theorem signerMode1Ideal_factor (d : F.Desc) {pk z : F.Carrier d}
    {sk α : ZMod (F.order d)} (hsk : sk • F.generator d = pk)
    {St : Type} (D₁ : CommitPair (F.Carrier d) → PMF (ZMod (F.order d) × St))
    (D₂ : St → SignerResp (F.order d) → PMF Bool) :
    F.pbsWitnessIndistIdealGame d pk z sk α D₁ D₂ true =
      (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind fun ab =>
        (D₁ ⟨ab.1 • F.generator d, ab.2 • F.generator d⟩).bind fun q =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun dv =>
            D₂ q.2 ⟨ab.1 - (q.1 - dv) * sk, q.1 - dv, ab.2 - dv * α, dv⟩ := by
  let e : (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) ≃
      ((ZMod (F.order d) × ZMod (F.order d)) × ZMod (F.order d)) :=
    { toFun := fun ⟨u₁, c₁, dv₁⟩ => ((u₁ + c₁ * sk, dv₁), c₁)
      invFun := fun ⟨⟨a, b⟩, c₁⟩ => (a - c₁ * sk, c₁, b)
      left_inv := fun ⟨u₁, c₁, dv₁⟩ => by simp
      right_inv := fun ⟨⟨a, b⟩, c₁⟩ => by simp }
  simp only [pbsWitnessIndistIdealGame, ite_true]
  trans (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind fun ab =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c₁ =>
        (D₁ ⟨ab.1 • F.generator d, ab.2 • F.generator d⟩).bind fun q =>
          D₂ q.2 ⟨ab.1 - c₁ * sk, c₁, ab.2 - (q.1 - c₁) * α, q.1 - c₁⟩
  · relabel_uniform e.symm with p
    simp only [signerMode1IdealPair, e, Equiv.coe_fn_symm_mk]
    congr 2
    ext
    · simp only [← hsk]
      module
    · simp
  · refine congrArg _ (funext fun ab => ?_)
    pmf_swap with q
    relabel_uniform (fun c₁ => q.1 - c₁) with c₁
    simp only [sub_sub_cancel]

/-- **Ideal adaptive interactive signer witness indistinguishability**: Mode `0` (`sk • g = pk`)
and Mode `1` (`α • g = z`) give the exact same `Game` for every adaptive `(D₁, D₂)`. -/
theorem pbsWitnessIndistIdealGame_eq (d : F.Desc) {pk z : F.Carrier d}
    {sk α : ZMod (F.order d)} (hsk : sk • F.generator d = pk) (hα : α • F.generator d = z)
    {St : Type} (D₁ : CommitPair (F.Carrier d) → PMF (ZMod (F.order d) × St))
    (D₂ : St → SignerResp (F.order d) → PMF Bool) :
    F.pbsWitnessIndistIdealGame d pk z sk α D₁ D₂ false =
      F.pbsWitnessIndistIdealGame d pk z sk α D₁ D₂ true :=
  (signerMode0Ideal_factor F d hα D₁ D₂).trans (signerMode1Ideal_factor F d hsk D₁ D₂).symm

private theorem signerMode0Word_resp_eq (d : F.Desc) (sk : ZMod (F.order d)) (z : F.Carrier d)
    (u s dv : ZMod (F.order d)) (e : List Bool) :
    F.toPbsSignerRespWord d ((signerMode0IdealPair F d sk z (u, s, dv)).2 (ofBits e)) =
      (signerMode0Word F d (F.encScalar d sk) (F.encode d z)
        (F.toPbsSignerCoinsWord d ⟨u, s, dv⟩)).2 e := by
  unfold toPbsSignerRespWord signerMode0IdealPair signerRespond signerMode0Word
    pbsSignerRespondWord
  simp only [toPbsSignerCoinsWord, encScalar, encNat_apply, Function.Embedding.coeFn_mk]
  simp only [ofBits_bits, PbsSignerRespWord.mk.injEq]
  refine ⟨congrArg Nat.bits ?_, congrArg Nat.bits ?_,
    congrArg Nat.bits (Nat.mod_eq_of_lt (ZMod.val_lt s)).symm,
    congrArg Nat.bits (Nat.mod_eq_of_lt (ZMod.val_lt dv)).symm⟩
  · rw [nat_add_sub_mod_eq_zmod_sub_val]
    congr 1
    simp [ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg, sub_eq_add_neg]
  · rw [nat_add_sub_mod_eq_zmod_sub_val]
    congr 1
    simp

private theorem signerMode1Word_commit_eq (d : F.Desc) (pk : F.Carrier d) (α : ZMod (F.order d))
    (u s dv : ZMod (F.order d)) :
    F.toPbsCommitPairWord d (signerMode1IdealPair F d pk α (u, s, dv)).1 =
      (signerMode1Word F d (F.encode d pk) (F.encScalar d α)
        (F.toPbsSignerCoinsWord d ⟨u, s, dv⟩)).1 := by
  simp [signerMode1IdealPair, signerMode1Word, toPbsCommitPairWord, toPbsSignerCoinsWord,
    F.smul_encode, F.add_encode, encScalar, encNat_apply, ofBits_bits]

private theorem signerMode1Word_resp_eq (d : F.Desc) (pk : F.Carrier d) (α : ZMod (F.order d))
    (u s dv : ZMod (F.order d)) (e : List Bool) :
    F.toPbsSignerRespWord d ((signerMode1IdealPair F d pk α (u, s, dv)).2 (ofBits e)) =
      (signerMode1Word F d (F.encode d pk) (F.encScalar d α)
        (F.toPbsSignerCoinsWord d ⟨u, s, dv⟩)).2 e := by
  simp only [toPbsSignerRespWord, signerMode1IdealPair, signerMode1Word, toPbsSignerCoinsWord,
    encScalar, encNat_apply]
  simp only [Function.Embedding.coeFn_mk, ofBits_bits, PbsSignerRespWord.mk.injEq]
  refine ⟨congrArg Nat.bits (Nat.mod_eq_of_lt (ZMod.val_lt u)).symm,
    congrArg Nat.bits (Nat.mod_eq_of_lt (ZMod.val_lt s)).symm,
    congrArg Nat.bits ?_, congrArg Nat.bits ?_⟩
  · rw [nat_add_sub_mod_eq_zmod_sub_val]
    congr 1
    simp [ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg, sub_eq_add_neg]
  · rw [nat_add_sub_mod_eq_zmod_sub_val]
    congr 1
    simp

private theorem pbsWitnessIndistIdealGame_eq_bind_word (d : F.Desc) (pk z : F.Carrier d)
    (sk α : ZMod (F.order d)) {St : Type}
    (D₁ : PbsCommitPairWord → PMF (List Bool × St))
    (D₂ : St → PbsSignerRespWord → PMF Bool) (mode : Bool) :
    F.pbsWitnessIndistIdealGame d pk z sk α
        (fun cm => (D₁ (F.toPbsCommitPairWord d cm)).map fun q => (ofBits q.1, q.2))
        (fun st resp => D₂ st (F.toPbsSignerRespWord d resp)) mode =
      ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).map
        fun (u, s, dv) => F.toPbsSignerCoinsWord d ⟨u, s, dv⟩).bind fun scW =>
        (D₁ (signerModeWord F d pk z sk α mode scW).1).bind fun q =>
          D₂ q.2 ((signerModeWord F d pk z sk α mode scW).2 q.1) := by
  simp only [pbsWitnessIndistIdealGame, PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun ⟨u, s, dv⟩ => ?_)
  cases mode
  · simp only [signerModeWord, Bool.false_eq_true, ite_false]
    have hcm : F.toPbsCommitPairWord d (signerMode0IdealPair F d sk z (u, s, dv)).1 =
        (signerMode0Word F d (F.encScalar d sk) (F.encode d z)
          (F.toPbsSignerCoinsWord d ⟨u, s, dv⟩)).1 := by
      simp [signerMode0IdealPair, signerMode0Word, F.pbsSignerCommitWord_encode]
    rw [hcm]
    refine congrArg _ (funext fun q => ?_)
    rw [signerMode0Word_resp_eq]
  · simp only [signerModeWord, ite_true, signerMode1Word_commit_eq]
    refine congrArg _ (funext fun q => ?_)
    rw [signerMode1Word_resp_eq]

/-! ### Word-level signer witness indistinguishability -/

/-- Word-level interactive signer witness-indistinguishability game using
`F.pbsSampleSignerCoins n d`. -/
noncomputable def pbsWitnessIndistWordGame (n : ℕ) (d : F.Desc) (pk z : F.Carrier d)
    (sk α : ZMod (F.order d)) {St : Type} (D₁ : PbsCommitPairWord → PMF (List Bool × St))
    (D₂ : St → PbsSignerRespWord → PMF Bool) (mode : Bool) : Game := do
  let sc ← ProbComp.eval (F.pbsSampleSignerCoins n d)
  let pair := signerModeWord F d pk z sk α mode sc
  let query ← D₁ pair.1
  D₂ query.2 (pair.2 query.1)

private theorem pbsWitnessIndistWordGame_closeTo_ideal (n : ℕ) (d : F.Desc) (pk z : F.Carrier d)
    (sk α : ZMod (F.order d)) {St : Type}
    (D₁ : PbsCommitPairWord → PMF (List Bool × St))
    (D₂ : St → PbsSignerRespWord → PMF Bool) (mode : Bool) :
    CloseTo (F.pbsWitnessIndistWordGame n d pk z sk α D₁ D₂ mode)
      (F.pbsWitnessIndistIdealGame d pk z sk α
        (fun cm => (D₁ (F.toPbsCommitPairWord d cm)).map fun q => (ofBits q.1, q.2))
        (fun st resp => D₂ st (F.toPbsSignerRespWord d resp)) mode)
      ((F.order d : ℝ≥0)⁻¹ + 3 / 2 ^ n : ℝ≥0) := by
  rw [pbsWitnessIndistWordGame, pbsWitnessIndistIdealGame_eq_bind_word]
  exact (F.closeTo_pbsSampleSignerCoins n d).symm.bind_left _

/-- **Interactive signer witness indistinguishability**: Mode `0` (`sk • g = pk`) vs Mode `1`
(`α • g = z`) has distinguishing advantage at most `2 / F.order d + 6 / 2 ^ n` with
`pbsSampleSignerCoins`. -/
theorem advantage_pbsWitnessIndistWordGame_le (n : ℕ) (d : F.Desc) {pk z : F.Carrier d}
    {sk α : ZMod (F.order d)} (hsk : sk • F.generator d = pk) (hα : α • F.generator d = z)
    {St : Type} (D₁ : PbsCommitPairWord → PMF (List Bool × St))
    (D₂ : St → PbsSignerRespWord → PMF Bool) :
    Game.advantage (F.pbsWitnessIndistWordGame n d pk z sk α D₁ D₂ false)
        (F.pbsWitnessIndistWordGame n d pk z sk α D₁ D₂ true) ≤
      (2 / (F.order d : ℝ≥0) + 6 / 2 ^ n : ℝ≥0) := by
  have hf := F.pbsWitnessIndistWordGame_closeTo_ideal n d pk z sk α D₁ D₂ false
  have ht := F.pbsWitnessIndistWordGame_closeTo_ideal n d pk z sk α D₁ D₂ true
  rw [F.pbsWitnessIndistIdealGame_eq d hsk hα] at hf
  have hsum : (((F.order d : ℝ≥0)⁻¹ + 3 / 2 ^ n : ℝ≥0) : ℝ≥0∞) +
      (((F.order d : ℝ≥0)⁻¹ + 3 / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((2 / (F.order d : ℝ≥0) + 6 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add]
    congr 1
    ring
  exact Game.closeTo_iff_advantage_le.mp (hsum ▸ hf.trans ht.symm)

end Cslib.Crypto.PrimeOrderGroupFamily
