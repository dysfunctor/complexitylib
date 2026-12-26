/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Leveled
public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD
public import CslibFrontier.Crypto.Computational.RLWE.RankOne
public import CslibFrontier.Init

import CslibFrontier.Foundations.Data.List.Forall2
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zero-Slack IND-CPA^D Equivalence for Budget-Gated Leveled BFV

Instantiates the stateful `IND-CPA^D` framework of
`CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD` ([LiMicciancio2021]) for leveled,
evaluation-key-bearing BFV ([Brakerski2012], [FanVercauteren2012]) over `Negacyclic (ZMod q) d`,
reusing `BFV.CircuitOp`, `BFV.plainInterpretation`, `BFV.ctInterpretation`,
`BFV.noiseInterpretation`, and `BFV.gate_phase_and_noise_le` from
`CslibFrontier.Crypto.Computational.RLWE.BFV.Leveled`, contrasting exact budget-gated BFV (zero
statistical slack, no noise flooding) with approximate noise-flooded CKKS in
`CslibFrontier.Crypto.Computational.RLWE.CKKS.LeveledINDCPAD`, and proving that removing the budget
gate breaks `IND-CPA^D` with exact advantage `1`:

1. **Budget-gated leveled BFV scheme** (`LeveledEvalKeys`, `LeveledLawBounds`, `bfvBudgetOk`,
   `bfvEffectiveBudget`, `bfvEffMsg`, `bfvRawBudget`, `bfvStepBudget`, `bfvLeveledKeyGen`,
   `bfvLeveledEvalPlain`, `bfvLeveledEvalCt`, `bfvLeveledScheme`, `bfvLeveledIdealDecComp`):
   tracks an `ℓ_∞` noise budget `B : ℕ` alongside each plaintext and ciphertext
   (`M = Option (ℕ × Negacyclic (ZMod t) d)`, `Ct = Option (ℕ × Ciphertext d q)`), reusing
   `BFV.LeveledParams`, `BFV.CircuitOp`, `BFV.plainInterpretation`, `BFV.ctInterpretation`,
   `BFV.noiseInterpretation`, `BFV.encrypt`, `BFV.decrypt`, `RLWE.kskLaw`, and
   `RLWE.materializeCiphertext`. Every budget is normalized by `max · freshBd` and rejected with
   `none` whenever `2 * (t * B' + (q % t) * (t - 1)) ≥ q` or the operation arity mismatches.
2. **Exact-decryption invariant and zero-slack `IND-CPA^D = IND-CPA` equivalence**
   (`ValidEvalKeys`, `ValidTag`, `ValidPair`, `ValidState`, `validPair_enc`, `validPair_eval`,
   `bfvLeveled_dec_eq_some`, `bfvLeveled_indCPADSmudgingContract`,
   `indCPADRealGame_bfvLeveled_eq_indCPAGame`, `indCPADAdvantage_bfvLeveled_eq_indCPAAdvantage`,
   `indCPADGuessGame_bfvLeveled_eq_indCPAGuessGame`): establishes `INDCPADSmudgingContract` with
   `δ = 0` and applies `indCPADRealGame_eq_indCPADSimGame_of_zero` to obtain exact distribution
   equality between the real `IND-CPA^D` game and the passive `IND-CPA` game of
   `toPassiveAdversary` for every adversary `A` (with no bound on the number of decryption queries).
3. **Sharpness: exact `Adv = 1` unguarded BFV attack** (`bfvUnguardedScheme`,
   `bfvAddWrapAttackAdv`, `decQueryBounded_bfvAddWrapAttackAdv`,
   `indCPADAdvantage_bfvUnguarded_eq_one`): removes the budget gate while keeping the exact same
   `bfvLeveledKeyGen`, uniform-mask `BFV.encrypt`, `BFV.plainInterpretation`, and
   `BFV.ctInterpretation`, and exhibits a `1`-decryption-query adversary
   (`Enc(0, 1)`, `Eval(.arith .add, [0, 0])`, `Dec(1)`, where entry `1` has `msg0 = msg1 = 0`)
   achieving exact `indCPADAdvantage = 1` whenever the addition wrap-around error at `t = 2` flips
   the decoded bit (even when every fresh encryption decrypts without error).

## Scope

* `indCPADRealGame_bfvLeveled_eq_indCPAGame` and `indCPADAdvantage_bfvLeveled_eq_indCPAAdvantage`
  are exact game-law equivalences to passive `IND-CPA`, not standalone computational security
  theorems. Turning them into a computational bound requires:
  1. Restricting `Enc(m₀, m₁)` queries to matching effective budgets
     (`(bfvEffMsg t q freshBd m₀).map Prod.fst = (bfvEffMsg t q freshBd m₁).map Prod.fst`, e.g.,
     both `some (freshBd, ·)`). Because `ApproxHEScheme` fixes one message type
     `M = Option (ℕ × Negacyclic (ZMod t) d)` and `enc` exposes the effective budget tag (or
     `none`), an unrestricted adversary querying `Enc(none, some (freshBd, 0))` distinguishes both
     games with `0` decryption queries (the equality still holds as `1 = 1`).
  2. An `IsOraclePPT` witness for `toPassiveAdversary` (since `INDCPADAdversary` is an unbounded
     `ProbOracleComp` adversary).
  3. Computational RLWE and circular/KDM security assumptions for `bfvLeveledKeyGen` (`rlk`,
     `autk`) and fresh encryptions to bound `indCPAAdvantage`.
* `bfvBudgetOk t q freshBd = true` is not forced as a hypothesis on the equivalence theorems: if
  `freshBd` exceeds the decryption guard, every `enc` and `eval` returns `none`, and if `t = 1`,
  `Negacyclic (ZMod 1) d` is a subsingleton, so both games agree identically for arbitrary (even
  unbounded) secret and error laws. Accordingly, `validPair_enc` and
  `bfvLeveled_indCPADSmudgingContract` guard `herr` by `bfvBudgetOk t q freshBd = true →`, and the
  three equivalence theorems guard `LeveledLawBounds` by `t ≠ 1 → bfvBudgetOk t q freshBd = true →`.
  Witness 1 certifies a non-degenerate parameter set with `bfvBudgetOk 2 4096 1 = true`, and
  Witness 3 exercises `bfvBudgetOk = false` for arbitrary unbounded laws.
* `[NeZero t]` is required because `t = 0` makes `bfvBudgetOk 0 q B` trivially true while
  `BFV.decrypt 0` cannot recover `m`; `[NeZero q]` is required by `kskLaw` and uniform mask
  sampling. No positivity premise is required on `d` or `m`.
* Both `bfvLeveledScheme` and `bfvUnguardedScheme` use symmetric-key encryption (`PK` holds only
  evaluation keys `rlk` and `autk`). `bfvUnguardedScheme` returns `0` on invalid-arity `Eval`
  calls. `bfvAddWrapAttackAdv` uses full uniform masks and arbitrary `secretLaw` / `rlkErrLaw` /
  `autErrLaw`, exploiting the `q % 2 = 1` wrap-around term `2 * delta q 2 ≡ -1 (mod q)` in
  `Enc(0, 1)` followed by `Eval(.arith .add, [0, 0])`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.LeveledEvalKeys`, `Cslib.Crypto.RLWE.BFV.LeveledLawBounds`: public
  evaluation keys (`rlk`, `autk`) and bundled support-bound record for the secret, fresh-error,
  relinearization-key-error, and automorphism-key-error laws.
* `Cslib.Crypto.RLWE.BFV.bfvBudgetOk`, `Cslib.Crypto.RLWE.BFV.bfvEffectiveBudget`,
  `Cslib.Crypto.RLWE.BFV.bfvEffMsg`, `Cslib.Crypto.RLWE.BFV.bfvRawBudget`,
  `Cslib.Crypto.RLWE.BFV.bfvStepBudget`: computable decryption-guard predicate, budget
  normalization, and per-operation budget transition built on `BFV.noiseInterpretation` with
  `Array`-backed arity checking.
* `Cslib.Crypto.RLWE.BFV.bfvLeveledKeyGen`, `Cslib.Crypto.RLWE.BFV.bfvLeveledEvalPlain`,
  `Cslib.Crypto.RLWE.BFV.bfvLeveledEvalCt`, `Cslib.Crypto.RLWE.BFV.bfvLeveledScheme`,
  `Cslib.Crypto.RLWE.BFV.bfvLeveledIdealDecComp`: key generation, budget-gated
  plaintext/ciphertext evaluation (built on `BFV.plainInterpretation` and `BFV.ctInterpretation`),
  `ApproxHEScheme`, and deterministic plaintext-only decryption simulator.
* `Cslib.Crypto.RLWE.BFV.ValidEvalKeys`, `Cslib.Crypto.RLWE.BFV.ValidTag`,
  `Cslib.Crypto.RLWE.BFV.ValidPair`, `Cslib.Crypto.RLWE.BFV.ValidState`: evaluation-key, tag-only,
  ciphertext-message pair, and `IND-CPA^D` state invariants.
* `Cslib.Crypto.RLWE.BFV.bfvUnguardedScheme`, `Cslib.Crypto.RLWE.BFV.bfvAddWrapAttackAdv`:
  unguarded BFV scheme (without the budget gate) and concrete `1`-decryption-query attack
  adversary.

## Main results

* `Cslib.Crypto.RLWE.BFV.validPair_enc`, `Cslib.Crypto.RLWE.BFV.validPair_eval`,
  `Cslib.Crypto.RLWE.BFV.bfvLeveled_dec_eq_some`: preservation of `ValidPair` across fresh
  encryption and homomorphic evaluation, and exact decryption correctness.
* `Cslib.Crypto.RLWE.BFV.bfvLeveled_indCPADSmudgingContract`: zero-slack (`δ = 0`)
  `INDCPADSmudgingContract` for `bfvLeveledScheme`.
* `Cslib.Crypto.RLWE.BFV.indCPADRealGame_bfvLeveled_eq_indCPAGame`,
  `Cslib.Crypto.RLWE.BFV.indCPADAdvantage_bfvLeveled_eq_indCPAAdvantage`,
  `Cslib.Crypto.RLWE.BFV.indCPADGuessGame_bfvLeveled_eq_indCPAGuessGame`: exact zero-slack
  equivalence between real `IND-CPA^D` and passive `IND-CPA` for arbitrary adversaries.
* `Cslib.Crypto.RLWE.BFV.decQueryBounded_bfvAddWrapAttackAdv`,
  `Cslib.Crypto.RLWE.BFV.indCPADAdvantage_bfvUnguarded_eq_one`: `1`-decryption-query bound and
  exact `indCPADAdvantage = 1` attack on `bfvUnguardedScheme`.

## References

Background references only.

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], Advances in Cryptology -- CRYPTO 2012, Lecture Notes in Computer
  Science, vol. 7417, pp. 868–886, Springer, 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], Advances in Cryptology -- EUROCRYPT 2021, Lecture Notes in Computer
  Science, Springer, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Probability ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Keys, Support Bounds, List-Arity Adapter, and Budget Gating -/

/-- Public evaluation keys for leveled BFV: relinearization key (`s ^ 2 → s`) and `m` Galois
automorphism keys (`τ_{k_j}(s) → s`). -/
structure LeveledEvalKeys (d q ksLen m : ℕ) where
  /-- Relinearization key switching `s ^ 2` to `s`. -/
  rlk : KeySwitchKey d q ksLen
  /-- Automorphism keys switching `τ_{k_j}(s)` to `s`. -/
  autk : Fin m → KeySwitchKey d q ksLen

/-- Bundled `ℓ_∞` support bounds on the secret, fresh-encryption, relinearization-key, and
automorphism-key error laws. -/
structure LeveledLawBounds {d q m : ℕ} (P : LeveledParams q) (freshBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d)) : Prop where
  /-- Every sampled secret has coefficients bounded by `P.secretBd`. -/
  secret_le : ∀ s ∈ secretLaw.support, ∀ i : Fin d, |s.coeffs i| ≤ (P.secretBd : ℤ)
  /-- Every sampled fresh encryption error has coefficients bounded by `freshBd`. -/
  err_le : ∀ e ∈ errLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (freshBd : ℤ)
  /-- Every sampled relinearization-key error has coefficients bounded by `P.kskBd`. -/
  rlk_le : ∀ e ∈ rlkErrLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ)
  /-- Every sampled automorphism-key error has coefficients bounded by `P.kskBd`. -/
  aut_le : ∀ j, ∀ e ∈ (autErrLaw j).support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ)

/-- Exact BFV decryption-guard predicate `2 * (t * B + (q % t) * (t - 1)) < q`. -/
@[expose] def bfvBudgetOk (t q B : ℕ) : Bool :=
  decide (2 * (t * B + (q % t) * (t - 1)) < q)

private theorem bfvBudgetOk_of_le {t q B₁ B₂ : ℕ} (h : B₁ ≤ B₂)
    (hok : bfvBudgetOk t q B₂ = true) : bfvBudgetOk t q B₁ = true := by
  simp only [bfvBudgetOk, decide_eq_true_eq] at hok ⊢
  have := Nat.mul_le_mul_left t h
  omega

/-- Normalize a requested budget `B` to `max B freshBd` and check `bfvBudgetOk t q`. -/
@[expose] def bfvEffectiveBudget (t q freshBd B : ℕ) : Option ℕ :=
  let B' := max B freshBd
  if bfvBudgetOk t q B' then some B' else none

/-- Normalize an optional budget-tagged plaintext via `bfvEffectiveBudget`. -/
@[expose] def bfvEffMsg {d : ℕ} (t q freshBd : ℕ)
    (x : Option (ℕ × Negacyclic (ZMod t) d)) : Option (ℕ × Negacyclic (ZMod t) d) :=
  x.bind fun p => (bfvEffectiveBudget t q freshBd p.1).map (·, p.2)

/-- Raw per-operation `ℓ_∞` noise budget derived from `BFV.noiseInterpretation` with `Array`-backed
arity checking, floored at `freshBd` for multiplication and constant gates. -/
@[expose] def bfvRawBudget {d t q m : ℕ} (P : LeveledParams q) (freshBd : ℕ)
    (op : CircuitOp d t m) (bs : List ℕ) : Option ℕ :=
  let arr := bs.toArray
  if h : arr.size = (circuitSignature d t m).Arity op then
    let raw := noiseInterpretation P op fun i => arr[i.val]'(h.symm ▸ i.isLt)
    some <| (match op with
      | .arith .mul | .arith (.const _) => (max · freshBd)
      | .arith .add | .automorph _ => id) raw
  else none

/-- Budget-gated per-operation noise transition returning `none` on arity mismatch or decryption
guard overflow. -/
@[expose] def bfvStepBudget {d t q m : ℕ} (P : LeveledParams q) (freshBd : ℕ)
    (op : CircuitOp d t m) (bs : List ℕ) : Option ℕ :=
  (bfvRawBudget P freshBd op bs).bind fun B' => if bfvBudgetOk t q B' then some B' else none

private theorem bfvEffectiveBudget_eq_self {t q freshBd B : ℕ}
    (hf : freshBd ≤ B) (hok : bfvBudgetOk t q B = true) :
    bfvEffectiveBudget t q freshBd B = some B := by
  simp [bfvEffectiveBudget, Nat.max_eq_left hf, hok]

private theorem bfvStepBudget_eq_some_iff {d t q m : ℕ} (P : LeveledParams q) (freshBd : ℕ)
    {op : CircuitOp d t m} {bs : List ℕ} {B' : ℕ} :
    bfvStepBudget P freshBd op bs = some B' ↔
      ∃ h : bs.length = (circuitSignature d t m).Arity op,
        B' = (match op with
          | .arith .mul | .arith (.const _) => (max · freshBd)
          | .arith .add | .automorph _ => id)
            (noiseInterpretation P op fun i => bs[i.val]'(lt_of_lt_of_eq i.isLt h.symm)) ∧
        bfvBudgetOk t q B' = true := by
  unfold bfvStepBudget bfvRawBudget
  simp only [List.size_toArray, List.getElem_toArray, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨r, hr, hif⟩
    split_ifs at hr with h
    · cases hr
      split_ifs at hif with hok
      cases hif
      exact ⟨h, rfl, hok⟩
  · rintro ⟨h, hB', hok⟩
    exact ⟨B', by rw [hB', dite_eq_left h], by simp [hok]⟩

private theorem freshBd_le_of_bfvStep {d t q m : ℕ} (P : LeveledParams q) (freshBd : ℕ)
    {op : CircuitOp d t m} {B : Fin ((circuitSignature d t m).Arity op) → ℕ}
    (hB : ∀ i, freshBd ≤ B i) :
    freshBd ≤ (match op with
      | .arith .mul | .arith (.const _) => (max · freshBd)
      | .arith .add | .automorph _ => id) (noiseInterpretation P op B) := by
  rcases op with (_ | _ | _) | _
  · exact (hB 0).trans (by
      dsimp only [noiseInterpretation, id]
      omega)
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact (hB 0).trans (by
      dsimp only [noiseInterpretation, id]
      omega)

/-! ### 2. Budget-Gated Leveled BFV Scheme and Ideal Simulator -/

/-- Key generation for leveled BFV: samples `s ← secretLaw` and, conditional on `s`, samples the
relinearization key `rlk` (`s ^ 2 → s`) and automorphism keys `autk j` (`τ_{k_j}(s) → s`)
independently via `RLWE.kskLaw` and `Probability.PMF.pi`. -/
@[expose] noncomputable def bfvLeveledKeyGen {d q m : ℕ} [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d)) :
    PMF (KeyPair (LeveledEvalKeys d q P.ksLen m) (Negacyclic ℤ d)) :=
  secretLaw.bind fun s =>
    let sq : Negacyclic (ZMod q) d := castPoly s
    (kskLaw P.ksLen P.b (rlkErrLaw.map (castPoly (q := q))) sq (sq ^ 2)).bind fun rlk =>
      (Probability.PMF.pi fun j : Fin m =>
        kskLaw P.ksLen P.b ((autErrLaw j).map (castPoly (q := q))) sq
          (galoisAutomorph (auts j).val (auts j).property.1 sq)).map fun autk =>
        ⟨⟨rlk, autk⟩, s⟩

/-- Budget-gated plaintext semantics for `bfvLeveledScheme`, delegating gate evaluation to
`BFV.plainInterpretation` and noise transitions to `bfvStepBudget`. -/
@[expose] def bfvLeveledEvalPlain {d t q m : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (op : CircuitOp d t m) (xs : List (Option (ℕ × Negacyclic (ZMod t) d))) :
    Option (ℕ × Negacyclic (ZMod t) d) :=
  (xs.mapM (bfvEffMsg t q freshBd)).bind fun ys =>
    let arr := ys.toArray
    if h : arr.size = (circuitSignature d t m).Arity op then
      (bfvStepBudget P freshBd op (ys.map Prod.fst)).map fun B' =>
        (B', plainInterpretation auts op fun i => (arr[i.val]'(h.symm ▸ i.isLt)).2)
    else none

/-- Budget-gated ciphertext evaluation for `bfvLeveledScheme`, delegating gate evaluation to
`BFV.ctInterpretation` and wrapping every output with `RLWE.materializeCiphertext`. -/
@[expose] def bfvLeveledEvalCt {d t q m : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (pk : LeveledEvalKeys d q P.ksLen m)
    (op : CircuitOp d t m) (cs : List (Option (ℕ × Ciphertext d q))) :
    Option (ℕ × Ciphertext d q) :=
  (cs.mapM id).bind fun ds =>
    let arr := ds.toArray
    if h : arr.size = (circuitSignature d t m).Arity op then
      (bfvStepBudget P freshBd op (ds.map Prod.fst)).map fun B' =>
        (B', materializeCiphertext
          (ctInterpretation P auts pk.rlk pk.autk op fun i => (arr[i.val]'(h.symm ▸ i.isLt)).2))
    else none

/-- Budget-gated leveled BFV `ApproxHEScheme` with deterministic exact decryption (`BFV.decrypt`)
and symmetric-key uniform-mask encryption (`PK` holds only `rlk` and `autk`). -/
@[expose] noncomputable def bfvLeveledScheme {d t q m : ℕ} [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Option (ℕ × Negacyclic (ZMod t) d)) (Option (ℕ × Ciphertext d q))
      (LeveledEvalKeys d q P.ksLen m) (Negacyclic ℤ d)
      (CircuitOp d t m) (Option (Negacyclic (ZMod t) d)) where
  keyGen := bfvLeveledKeyGen P auts secretLaw rlkErrLaw autErrLaw
  enc _ s x :=
    match x with
    | none => PMF.pure none
    | some (B, msg) =>
        match bfvEffectiveBudget t q freshBd B with
        | none => PMF.pure none
        | some B' =>
            (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
              errLaw.map fun e => some (B', encrypt t (castPoly s) a e msg)
  evalPlain := bfvLeveledEvalPlain P auts freshBd
  evalCt := bfvLeveledEvalCt P auts freshBd
  dec s ct :=
    match ct with
    | none => PMF.pure none
    | some (_, c) => PMF.pure (some (decrypt t (castPoly s) c))

/-- Deterministic plaintext-only `ProbComp` decryption simulator for `bfvLeveledScheme`. -/
@[expose] def bfvLeveledIdealDecComp {d t q ksLen m : ℕ} (freshBd : ℕ)
    (_pk : LeveledEvalKeys d q ksLen m)
    (x : Option (ℕ × Negacyclic (ZMod t) d)) : ProbComp (Option (Negacyclic (ZMod t) d)) :=
  pure ((bfvEffMsg t q freshBd x).map Prod.snd)

/-! ### 3. Invariants and Exact Decryption Correctness -/

/-- Well-formedness of leveled BFV evaluation keys `(pk, s)`, reusing `LeveledParams.ValidKeys`. -/
@[expose] def ValidEvalKeys {d q m : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (pk : LeveledEvalKeys d q P.ksLen m) (s : Negacyclic ℤ d) : Prop :=
  ∃ e_rlk e_aut, P.ValidKeys auts s pk.rlk e_rlk pk.autk e_aut

/-- Tag-only invariant matching normalized plaintext and ciphertext budget tags. -/
@[expose] def ValidTag {d t q : ℕ} (freshBd : ℕ)
    (x : Option (ℕ × Negacyclic (ZMod t) d)) (ct : Option (ℕ × Ciphertext d q)) : Prop :=
  match bfvEffMsg t q freshBd x, ct with
  | none, none => True
  | some (B, _), some (Bc, _) => Bc = B ∧ freshBd ≤ B ∧ bfvBudgetOk t q B = true
  | _, _ => False

/-- Tracked phase invariant extending `ValidTag` with an `ℓ_∞`-bounded `PhaseRel` witness. -/
@[expose] def ValidPair {d t q : ℕ} (freshBd : ℕ) (s : Negacyclic ℤ d)
    (x : Option (ℕ × Negacyclic (ZMod t) d)) (ct : Option (ℕ × Ciphertext d q)) : Prop :=
  ValidTag freshBd x ct ∧
    match bfvEffMsg t q freshBd x, ct with
    | some (B, msg), some (_, c) =>
        ∃ v : Negacyclic ℤ d, PhaseRel t (castPoly s) c (plainLift msg) v ∧
          ∀ i : Fin d, |v.coeffs i| ≤ (B : ℤ)
    | _, _ => True

/-- `IND-CPA^D` state invariant: `ValidEvalKeys` holds for `(pk, sk)` and `ValidPair` holds for
every entry's challenge-world plaintext `if b then e.msg1 else e.msg0` and ciphertext `e.ct`. -/
@[expose] def ValidState {d t q m : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (pk : LeveledEvalKeys d q P.ksLen m) (s : Negacyclic ℤ d) (b : Bool)
    (st : INDCPADState (Option (ℕ × Negacyclic (ZMod t) d)) (Option (ℕ × Ciphertext d q))) : Prop :=
  ValidEvalKeys P auts pk s ∧
    ∀ e ∈ st.entries, ValidPair freshBd s (if b then e.msg1 else e.msg0) e.ct

private theorem validEvalKeys_of_keyGen {d q m : ℕ} [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    {secretLaw rlkErrLaw : PMF (Negacyclic ℤ d)} {autErrLaw : Fin m → PMF (Negacyclic ℤ d)}
    (hs : ∀ s ∈ secretLaw.support, ∀ i : Fin d, |s.coeffs i| ≤ (P.secretBd : ℤ))
    (hrlk : ∀ e ∈ rlkErrLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ))
    (haut : ∀ j, ∀ e ∈ (autErrLaw j).support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ))
    {kp : KeyPair (LeveledEvalKeys d q P.ksLen m) (Negacyclic ℤ d)}
    (hkp : kp ∈ (bfvLeveledKeyGen P auts secretLaw rlkErrLaw autErrLaw).support) :
    ValidEvalKeys P auts kp.pk kp.sk := by
  unfold bfvLeveledKeyGen at hkp
  supp_cases hkp with ⟨s, hs_m, rlk, hrlk_m, autk, haut_m, rfl⟩
  obtain ⟨e_rlk, hr_ksk, hr_mem⟩ := exists_isKSK_of_mem_support_kskLaw hrlk_m
  have haut_all : ∀ j, ∃ e : Fin P.ksLen → Negacyclic ℤ d,
      IsKSK P.b (castPoly s) (galoisAutomorph (auts j).val (auts j).property.1 (castPoly s))
        (autk j) e ∧ ∀ r i, |(e r).coeffs i| ≤ (P.kskBd : ℤ) := fun j => by
    obtain ⟨e, he, hm⟩ :=
      exists_isKSK_of_mem_support_kskLaw ((Probability.PMF.mem_support_pi_iff _ autk).mp haut_m j)
    exact ⟨e, he, fun r i => haut j (e r) (hm r) i⟩
  choose e_aut ha_ksk ha_bd using haut_all
  exact ⟨e_rlk, e_aut, ⟨hs s hs_m, hr_ksk, fun r i => hrlk (e_rlk r) (hr_mem r) i, ha_ksk, ha_bd⟩⟩

private theorem validTag_enc {d t q m : ℕ} [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    {secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d)}
    {autErrLaw : Fin m → PMF (Negacyclic ℤ d)}
    (pk : LeveledEvalKeys d q P.ksLen m) (s : Negacyclic ℤ d)
    (x : Option (ℕ × Negacyclic (ZMod t) d)) {ct : Option (ℕ × Ciphertext d q)}
    (hct : ct ∈ ((bfvLeveledScheme P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw).enc
      pk s x).support) : ValidTag freshBd x ct := by
  dsimp only [bfvLeveledScheme] at hct
  rcases x with _ | ⟨B, _⟩
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hct
    exact hct ▸ trivial
  · dsimp only at hct
    cases heff : bfvEffectiveBudget t q freshBd B with
    | none =>
      simp only [heff, PMF.support_pure, Set.mem_singleton_iff] at hct
      exact hct ▸ by simp [ValidTag, bfvEffMsg, heff]
    | some B' =>
      simp only [heff] at hct
      supp_cases hct with ⟨_, _, _, rfl⟩
      have heff' := heff
      simp only [bfvEffectiveBudget] at heff'
      split_ifs at heff' with hok
      cases heff'
      simp [ValidTag, bfvEffMsg, heff, hok]

/-- Fresh encryption preserves `ValidPair` whenever the error law is `freshBd`-bounded under
`bfvBudgetOk t q freshBd = true`. -/
theorem validPair_enc {d t q m : ℕ} [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    {secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d)}
    {autErrLaw : Fin m → PMF (Negacyclic ℤ d)}
    (herr : bfvBudgetOk t q freshBd = true →
      ∀ e ∈ errLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (freshBd : ℤ))
    (pk : LeveledEvalKeys d q P.ksLen m) (s : Negacyclic ℤ d)
    (x : Option (ℕ × Negacyclic (ZMod t) d)) {ct : Option (ℕ × Ciphertext d q)}
    (hct : ct ∈ ((bfvLeveledScheme P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw).enc
      pk s x).support) : ValidPair freshBd s x ct := by
  refine ⟨validTag_enc P auts freshBd pk s x hct, ?_⟩
  dsimp only [bfvLeveledScheme] at hct
  rcases x with _ | ⟨B, msg⟩
  · trivial
  · dsimp only at hct
    cases heff : bfvEffectiveBudget t q freshBd B with
    | none => simp [bfvEffMsg, heff]
    | some B' =>
      simp only [heff] at hct
      supp_cases hct with ⟨a, e, he, rfl⟩
      have heff' := heff
      simp only [bfvEffectiveBudget] at heff'
      split_ifs at heff' with hok
      cases heff'
      simp only [bfvEffMsg, Option.bind_some, heff, Option.map_some]
      exact ⟨e, phase_encrypt t _ a e msg, fun i =>
        (herr (bfvBudgetOk_of_le (le_max_right _ _) hok) e he i).trans
          (by exact_mod_cast le_max_right B freshBd)⟩

private theorem mapM_tag_align {d t q : ℕ} (freshBd : ℕ)
    {xs : List (Option (ℕ × Negacyclic (ZMod t) d))} {cs : List (Option (ℕ × Ciphertext d q))}
    (hpair : List.Forall₂ (ValidTag freshBd) xs cs) :
    (xs.mapM (bfvEffMsg t q freshBd) = none ∧ cs.mapM id = none) ∨
    ∃ ys ds, xs.mapM (bfvEffMsg t q freshBd) = some ys ∧ cs.mapM id = some ds ∧
      List.Forall₂ (fun x y => bfvEffMsg t q freshBd x = some y) xs ys ∧
      List.Forall₂ (fun c p => c = some p) cs ds ∧
      List.Forall₂ (fun y p => p.1 = y.1 ∧ freshBd ≤ y.1) ys ds := by
  induction hpair with
  | nil => exact Or.inr ⟨[], [], rfl, rfl, .nil, .nil, .nil⟩
  | @cons x c xs cs ht _ ih =>
    cases hx : bfvEffMsg t q freshBd x <;> cases hc : c
    · exact Or.inl ⟨by simp [List.mapM_cons, hx], by simp [List.mapM_cons]⟩
    · simp [ValidTag, hx, hc] at ht
    · simp [ValidTag, hx, hc] at ht
    · rename_i y p
      simp only [ValidTag, hx, hc] at ht
      rcases ih with ⟨hxs, hcs⟩ | ⟨ys, ds, hys, hds, hfx, hfc, hrel⟩
      · exact Or.inl ⟨by simp [List.mapM_cons, hx, hxs], by simp [List.mapM_cons, hcs]⟩
      · exact Or.inr ⟨y :: ys, p :: ds, by simp [List.mapM_cons, hx, hys],
          by simp [List.mapM_cons, hds], .cons hx hfx, .cons rfl hfc,
          .cons ⟨ht.1, ht.2.1⟩ hrel⟩

private theorem eval_step_eq {d t q m : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (pk : LeveledEvalKeys d q P.ksLen m) (op : CircuitOp d t m)
    {xs : List (Option (ℕ × Negacyclic (ZMod t) d))} {cs : List (Option (ℕ × Ciphertext d q))}
    (hpair : List.Forall₂ (ValidTag freshBd) xs cs) :
    (bfvLeveledEvalPlain P auts freshBd op xs = none ∧
      bfvLeveledEvalCt P auts freshBd pk op cs = none) ∨
    ∃ (ys : List (ℕ × Negacyclic (ZMod t) d)) (ds : List (ℕ × Ciphertext d q))
      (hy : ys.length = (circuitSignature d t m).Arity op)
      (hd : ds.length = (circuitSignature d t m).Arity op) (B' : ℕ),
      List.Forall₂ (fun x y => bfvEffMsg t q freshBd x = some y) xs ys ∧
      List.Forall₂ (fun c p => c = some p) cs ds ∧
      (∀ i : Fin ((circuitSignature d t m).Arity op),
        (ds[i.val]'(hd.symm ▸ i.isLt)).1 = (ys[i.val]'(hy.symm ▸ i.isLt)).1 ∧
        freshBd ≤ (ys[i.val]'(hy.symm ▸ i.isLt)).1) ∧
      bfvStepBudget P freshBd op (ys.map Prod.fst) = some B' ∧
      bfvLeveledEvalPlain P auts freshBd op xs =
        some (B', plainInterpretation auts op fun i => (ys[i.val]'(hy.symm ▸ i.isLt)).2) ∧
      bfvLeveledEvalCt P auts freshBd pk op cs =
        some (B', materializeCiphertext
          (ctInterpretation P auts pk.rlk pk.autk op
            fun i => (ds[i.val]'(hd.symm ▸ i.isLt)).2)) := by
  rcases mapM_tag_align freshBd hpair with ⟨hxs, hcs⟩ | ⟨ys, ds, hys, hds, hfx, hfc, hrel⟩
  · exact Or.inl ⟨by simp [bfvLeveledEvalPlain, hxs], by simp [bfvLeveledEvalCt, hcs]⟩
  · have hlen : ys.length = ds.length := hrel.length_eq
    have hmap : ds.map Prod.fst = ys.map Prod.fst := List.ext_getElem
      (by simp [hlen]) fun k h1 h2 => by
        simp only [List.getElem_map]
        exact ((List.forall₂_iff_get.mp hrel).2 k (by simpa using h2) (by simpa using h1)).1
    by_cases hy : ys.length = (circuitSignature d t m).Arity op
    · have hd : ds.length = (circuitSignature d t m).Arity op := hlen.symm.trans hy
      cases hst : bfvStepBudget P freshBd op (ys.map Prod.fst) with
      | none =>
        exact Or.inl ⟨by simp [bfvLeveledEvalPlain, hys, hy, hst],
          by simp [bfvLeveledEvalCt, hds, hd, hmap, hst]⟩
      | some B' =>
        refine Or.inr ⟨ys, ds, hy, hd, B', hfx, hfc, fun i => ?_, hst,
          by simp [bfvLeveledEvalPlain, hys, hy, hst, List.getElem_toArray],
          by simp [bfvLeveledEvalCt, hds, hd, hmap, hst, List.getElem_toArray]⟩
        exact (List.forall₂_iff_get.mp hrel).2 i.val (hy.symm ▸ i.isLt) (hd.symm ▸ i.isLt)
    · have hd : ds.length ≠ (circuitSignature d t m).Arity op := fun h => hy (hlen.trans h)
      exact Or.inl ⟨by simp [bfvLeveledEvalPlain, hys, hy], by simp [bfvLeveledEvalCt, hds, hd]⟩

private theorem validTag_eval {d t q m : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (pk : LeveledEvalKeys d q P.ksLen m) (op : CircuitOp d t m)
    {xs : List (Option (ℕ × Negacyclic (ZMod t) d))} {cs : List (Option (ℕ × Ciphertext d q))}
    (hpair : List.Forall₂ (ValidTag freshBd) xs cs) :
    ValidTag freshBd (bfvLeveledEvalPlain P auts freshBd op xs)
      (bfvLeveledEvalCt P auts freshBd pk op cs) := by
  rcases eval_step_eq P auts freshBd pk op hpair with
    ⟨hp, hc⟩ | ⟨ys, ds, hy, hd, B', _, _, ht, hst, hp, hc⟩
  · simp [ValidTag, bfvEffMsg, hp, hc]
  · obtain ⟨hl, rfl, hok⟩ := (bfvStepBudget_eq_some_iff P freshBd).mp hst
    let B : Fin ((circuitSignature d t m).Arity op) → ℕ :=
      fun i => (ys.map Prod.fst)[i.val]'(lt_of_lt_of_eq i.isLt hl.symm)
    have hf := freshBd_le_of_bfvStep P freshBd (B := B) fun i => by
      simpa only [B, List.getElem_map] using (ht i).2
    simp only [ValidTag, hp, hc, bfvEffMsg, Option.bind_some]
    rw [bfvEffectiveBudget_eq_self hf hok]
    exact ⟨rfl, hf, hok⟩

/-- Every supported homomorphic operation preserves `ValidPair` under `ValidEvalKeys`, delegating
the single-gate phase and noise proof directly to `BFV.gate_phase_and_noise_le`. -/
theorem validPair_eval {d t q m : ℕ} [NeZero t] [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    {pk : LeveledEvalKeys d q P.ksLen m} {s : Negacyclic ℤ d}
    (hk : ValidEvalKeys P auts pk s) (op : CircuitOp d t m)
    {xs : List (Option (ℕ × Negacyclic (ZMod t) d))} {cs : List (Option (ℕ × Ciphertext d q))}
    (hpair : List.Forall₂ (ValidPair freshBd s) xs cs) :
    ValidPair freshBd s (bfvLeveledEvalPlain P auts freshBd op xs)
      (bfvLeveledEvalCt P auts freshBd pk op cs) := by
  have htag_in : List.Forall₂ (ValidTag freshBd) xs cs := hpair.imp fun _ _ h => h.1
  refine ⟨validTag_eval P auts freshBd pk op htag_in, ?_⟩
  rcases eval_step_eq P auts freshBd pk op htag_in with
    ⟨hp, hc⟩ | ⟨ys, ds, hy, hd, B', hfx, hfc, ht, hst, hp, hc⟩
  · simp [bfvEffMsg, hp, hc]
  · obtain ⟨e_rlk, e_aut, hkeys⟩ := hk
    obtain ⟨hl, rfl, hok⟩ := (bfvStepBudget_eq_some_iff P freshBd).mp hst
    let B : Fin ((circuitSignature d t m).Arity op) → ℕ :=
      fun i => (ys.map Prod.fst)[i.val]'(lt_of_lt_of_eq i.isLt hl.symm)
    have hf := freshBd_le_of_bfvStep P freshBd (B := B) fun i => by
      simpa only [B, List.getElem_map] using (ht i).2
    have harg : ∀ i : Fin ((circuitSignature d t m).Arity op),
        ∃ v : Negacyclic ℤ d,
          PhaseRel t (castPoly s) (ds[i.val]'(hd.symm ▸ i.isLt)).2
            (plainLift (ys[i.val]'(hy.symm ▸ i.isLt)).2) v ∧
          ∀ r : Fin d, |v.coeffs r| ≤ (B i : ℤ) := fun i => by
      have hlx : xs.length = ys.length := hfx.length_eq
      have hlc : cs.length = ds.length := hfc.length_eq
      have hpi := (List.forall₂_iff_get.mp hpair).2 i.val (by omega) (by omega)
      have hxi := (List.forall₂_iff_get.mp hfx).2 i.val (by omega) (by omega)
      have hci := (List.forall₂_iff_get.mp hfc).2 i.val (by omega) (by omega)
      simp only [List.get_eq_getElem] at hpi hxi hci
      have hv := hpi.2
      rw [hxi, hci] at hv
      simpa only [B, List.getElem_map] using hv
    obtain ⟨v, hph, hv⟩ := gate_phase_and_noise_le P auts hkeys op
      (fun i => (ds[i.val]'(hd.symm ▸ i.isLt)).2)
      (fun i => (ys[i.val]'(hy.symm ▸ i.isLt)).2) B harg
    have hle : noiseInterpretation P op B ≤ (match op with
        | .arith .mul | .arith (.const _) => (max · freshBd)
        | .arith .add | .automorph _ => id) (noiseInterpretation P op B) := by
      rcases op with (_ | _ | _) | _ <;> simp
    simp only [hp, hc, bfvEffMsg, Option.bind_some, materializeCiphertext_eq]
    rw [bfvEffectiveBudget_eq_self hf hok]
    exact ⟨v, hph, fun r => (hv r).trans (by exact_mod_cast hle)⟩

/-- Exact decryption correctness for `bfvLeveledScheme`: whenever `ValidPair` holds and the
effective plaintext is `some (B, msg)`, decryption returns `PMF.pure (some msg)`. -/
theorem bfvLeveled_dec_eq_some {d t q m B : ℕ} [NeZero t] [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    {s : Negacyclic ℤ d} {x : Option (ℕ × Negacyclic (ZMod t) d)}
    {ct : Option (ℕ × Ciphertext d q)} {msg : Negacyclic (ZMod t) d}
    (hp : ValidPair freshBd s x ct) (heff : bfvEffMsg t q freshBd x = some (B, msg)) :
    (bfvLeveledScheme P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw).dec s ct =
      PMF.pure (some msg) := by
  have htag := hp.1
  have hv := hp.2
  simp only [ValidTag, heff] at htag
  cases ct with
  | none => exact htag.elim
  | some p =>
    rcases htag with ⟨rfl, _, hok⟩
    simp only [heff] at hv
    obtain ⟨v, hph, hvb⟩ := hv
    simp only [bfvLeveledScheme, bfvBudgetOk, decide_eq_true_eq] at hok ⊢
    rw [decrypt_correct_of_nat_bound (castPoly s) p.2 msg v hph hvb hok]

/-! ### 4. Zero-Slack IND-CPA^D = IND-CPA Equivalence -/

/-- Zero-slack (`δ = 0`) `INDCPADSmudgingContract` for `bfvLeveledScheme`. -/
theorem bfvLeveled_indCPADSmudgingContract {d t q m : ℕ} [NeZero t] [NeZero q]
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hs : ∀ s ∈ secretLaw.support, ∀ i : Fin d, |s.coeffs i| ≤ (P.secretBd : ℤ))
    (herr : bfvBudgetOk t q freshBd = true →
      ∀ e ∈ errLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (freshBd : ℤ))
    (hrlk : ∀ e ∈ rlkErrLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ))
    (haut : ∀ j, ∀ e ∈ (autErrLaw j).support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ)) :
    INDCPADSmudgingContract
      (bfvLeveledScheme (t := t) P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw)
      (fun pk x => (bfvLeveledIdealDecComp freshBd pk x).eval) (ValidState P auts freshBd) 0 where
  init _ _ hkp := ⟨validEvalKeys_of_keyGen P auts hs hrlk haut hkp, fun _ h => by simp at h⟩
  enc b kp _ st m₀ m₁ ct hst hct := by
    refine ⟨hst.1, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hst.2 e he
    · exact validPair_enc P auts freshBd herr kp.pk kp.sk _ hct
  eval b kp _ st op idxs es hst hmap := by
    refine ⟨hst.1, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hst.2 e he
    · have hfor : List.Forall₂ (ValidPair freshBd kp.sk)
          (es.map fun e' => if b then e'.msg1 else e'.msg0) (es.map INDCPADEntry.ct) :=
        List.forall₂_iff_get.mpr ⟨by simp, fun i hi₁ _ => by
          have hi : i < es.length := by simpa using hi₁
          obtain ⟨_, _, hgi⟩ :=
            (List.mapM_eq_some_iff_forall₂.mp hmap).flip.exists_mem_of_mem (List.getElem_mem hi)
          simpa using hst.2 es[i] (List.mem_of_getElem? hgi)⟩
      have hres := validPair_eval P auts freshBd hst.1 op hfor
      cases b <;> simpa [bfvLeveledScheme] using hres
  dec b kp _ st idx e hst hget heq := by
    have hp := hst.2 e (List.mem_of_getElem? hget)
    rw [heq, ite_self] at hp
    cases heff : bfvEffMsg t q freshBd e.msg1 with
    | none =>
      have htag := hp.1
      simp only [ValidTag, heff] at htag
      cases hct : e.ct with
      | none => simp [bfvLeveledScheme, bfvLeveledIdealDecComp, heff, heq, CloseTo.refl]
      | some _ => simp [hct] at htag
    | some p =>
      rw [bfvLeveled_dec_eq_some P auts freshBd _ _ _ _ hp heff]
      simp [bfvLeveledIdealDecComp, heff, heq, CloseTo.refl]

private theorem bfvLeveled_tagContract {d t q m : ℕ} [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hdeg : t = 1 ∨ bfvBudgetOk t q freshBd = false) :
    INDCPADSmudgingContract
      (bfvLeveledScheme (t := t) P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw)
      (fun pk x => (bfvLeveledIdealDecComp freshBd pk x).eval)
      (fun _ _ b st => ∀ e ∈ st.entries, ValidTag freshBd (if b then e.msg1 else e.msg0) e.ct)
      0 where
  init _ _ _ _ h := by simp at h
  enc b kp _ _ m₀ m₁ ct hst hct e he := by
    rcases List.mem_append.mp he with he | he
    · exact hst e he
    · rw [List.mem_singleton.mp he]
      exact validTag_enc P auts freshBd kp.pk kp.sk _ hct
  eval b kp _ _ op _ es hst hmap e he := by
    rcases List.mem_append.mp he with he | he
    · exact hst e he
    · rw [List.mem_singleton.mp he]
      have hfor : List.Forall₂ (ValidTag freshBd)
          (es.map fun e' => if b then e'.msg1 else e'.msg0) (es.map INDCPADEntry.ct) :=
        List.forall₂_iff_get.mpr ⟨by simp, fun i hi₁ _ => by
          have hi : i < es.length := by simpa using hi₁
          obtain ⟨_, _, hgi⟩ := (List.mapM_eq_some_iff_forall₂.mp hmap).flip.exists_mem_of_mem
            (List.getElem_mem hi)
          simpa using hst es[i] (List.mem_of_getElem? hgi)⟩
      have hres := validTag_eval P auts freshBd kp.pk op hfor
      cases b <;> simpa only [bfvLeveledScheme, ↓reduceIte, Bool.false_eq_true, List.map_map,
        Function.comp_def] using hres
  dec _ kp _ _ _ e hst hget heq := by
    have hp := hst e (List.mem_of_getElem? hget)
    rw [heq, ite_self] at hp
    rcases heff : bfvEffMsg t q freshBd e.msg1 with _ | ⟨_, msg⟩
    · cases hct : e.ct with
      | none => simp [bfvLeveledScheme, bfvLeveledIdealDecComp, heff, heq, CloseTo.refl]
      | some _ => simp [ValidTag, heff, hct] at hp
    · rcases hct : e.ct with _ | ⟨_, c⟩
      · simp [ValidTag, heff, hct] at hp
      · simp only [ValidTag, heff, hct] at hp
        rcases hdeg with rfl | hbad
        · have hsub : decrypt 1 (castPoly kp.sk) c = msg :=
            Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
          simp [bfvLeveledScheme, bfvLeveledIdealDecComp, heff, heq, hsub, CloseTo.refl]
        · exact absurd (bfvBudgetOk_of_le hp.2.1 hp.2.2) (by simp [hbad])

/-- Exact zero-slack `IND-CPA^D` = `IND-CPA` game equivalence: for every (even unbounded)
adversary `A` and challenge bit `b`, the real `IND-CPA^D` game of `bfvLeveledScheme` equals the
passive `IND-CPA` game of `toPassiveAdversary` identically. -/
theorem indCPADRealGame_bfvLeveled_eq_indCPAGame {d t q m : ℕ} [NeZero t] [NeZero q]
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hb : t ≠ 1 → bfvBudgetOk t q freshBd = true →
      LeveledLawBounds P freshBd secretLaw errLaw rlkErrLaw autErrLaw)
    (b : Bool)
    (A : INDCPADAdversary (Option (ℕ × Negacyclic (ZMod t) d)) (Option (ℕ × Ciphertext d q))
      (LeveledEvalKeys d q P.ksLen m) (CircuitOp d t m) (Option (Negacyclic (ZMod t) d))) :
    let S := bfvLeveledScheme (t := t) P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw
    indCPADRealGame S b A =
      indCPAGame S b (toPassiveAdversary S.evalPlain (bfvLeveledIdealDecComp freshBd) A) := by
  intro S
  refine (?_ : indCPADRealGame S b A =
      indCPADSimGame S (fun pk x => (bfvLeveledIdealDecComp freshBd pk x).eval) b A).trans
    (indCPADSimGame_eq_indCPAGame_toPassiveAdversary S (bfvLeveledIdealDecComp freshBd) b A)
  by_cases ht1 : t = 1
  · exact indCPADRealGame_eq_indCPADSimGame_of_zero S _ _ b
      (bfvLeveled_tagContract P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw (.inl ht1)) A
  · cases hok : bfvBudgetOk t q freshBd with
    | false =>
      exact indCPADRealGame_eq_indCPADSimGame_of_zero S _ _ b
        (bfvLeveled_tagContract P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw (.inr hok)) A
    | true =>
      have hbd := hb ht1 hok
      exact indCPADRealGame_eq_indCPADSimGame_of_zero S _ _ b
        (bfvLeveled_indCPADSmudgingContract P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw
          hbd.secret_le (fun _ => hbd.err_le) hbd.rlk_le hbd.aut_le) A

/-- Exact two-world distinguishing advantage equality between `IND-CPA^D` and passive `IND-CPA`
for `bfvLeveledScheme`. -/
theorem indCPADAdvantage_bfvLeveled_eq_indCPAAdvantage {d t q m : ℕ} [NeZero t] [NeZero q]
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hb : t ≠ 1 → bfvBudgetOk t q freshBd = true →
      LeveledLawBounds P freshBd secretLaw errLaw rlkErrLaw autErrLaw)
    (A : INDCPADAdversary (Option (ℕ × Negacyclic (ZMod t) d)) (Option (ℕ × Ciphertext d q))
      (LeveledEvalKeys d q P.ksLen m) (CircuitOp d t m) (Option (Negacyclic (ZMod t) d))) :
    let S := bfvLeveledScheme (t := t) P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw
    indCPADAdvantage S A =
      indCPAAdvantage S (toPassiveAdversary S.evalPlain (bfvLeveledIdealDecComp freshBd) A) := by
  intro S
  unfold indCPADAdvantage indCPAAdvantage
  congr 1 <;>
    exact indCPADRealGame_bfvLeveled_eq_indCPAGame P auts freshBd secretLaw errLaw rlkErrLaw
      autErrLaw hb _ A

/-- Exact single-world random-bit guessing-game equality between `IND-CPA^D` and passive `IND-CPA`
for `bfvLeveledScheme`. -/
theorem indCPADGuessGame_bfvLeveled_eq_indCPAGuessGame {d t q m : ℕ} [NeZero t] [NeZero q]
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hb : t ≠ 1 → bfvBudgetOk t q freshBd = true →
      LeveledLawBounds P freshBd secretLaw errLaw rlkErrLaw autErrLaw)
    (A : INDCPADAdversary (Option (ℕ × Negacyclic (ZMod t) d)) (Option (ℕ × Ciphertext d q))
      (LeveledEvalKeys d q P.ksLen m) (CircuitOp d t m) (Option (Negacyclic (ZMod t) d))) :
    let S := bfvLeveledScheme (t := t) P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw
    indCPADGuessGame S A =
      indCPAGuessGame S (toPassiveAdversary S.evalPlain (bfvLeveledIdealDecComp freshBd) A) := by
  intro S
  unfold indCPADGuessGame indCPAGuessGame
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  rw [indCPADRealGame_bfvLeveled_eq_indCPAGame P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw
    hb]

/-! ### 5. Sharpness: Exact `Adv = 1` Unguarded BFV Attack -/

/-- Unguarded leveled BFV `ApproxHEScheme`: identical key generation, uniform-mask encryption,
homomorphic evaluation (via `BFV.plainInterpretation` and `BFV.ctInterpretation`), and exact
decryption to `bfvLeveledScheme`, without the noise-budget gate (returning `0` on invalid-arity
`Eval` calls). -/
@[expose] noncomputable def bfvUnguardedScheme {d t q m : ℕ} [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Negacyclic (ZMod t) d) (Ciphertext d q)
      (LeveledEvalKeys d q P.ksLen m) (Negacyclic ℤ d)
      (CircuitOp d t m) (Negacyclic (ZMod t) d) where
  keyGen := bfvLeveledKeyGen P auts secretLaw rlkErrLaw autErrLaw
  enc _ s msg :=
    (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
      errLaw.map fun e => encrypt t (castPoly s) a e msg
  evalPlain op xs :=
    let arr := xs.toArray
    if h : arr.size = (circuitSignature d t m).Arity op then
      plainInterpretation auts op fun i => arr[i.val]'(h.symm ▸ i.isLt)
    else 0
  evalCt pk op cs :=
    let arr := cs.toArray
    if h : arr.size = (circuitSignature d t m).Arity op then
      materializeCiphertext (ctInterpretation P auts pk.rlk pk.autk op
        fun i => arr[i.val]'(h.symm ▸ i.isLt))
    else ⟨0, 0⟩
  dec s ct := PMF.pure (decrypt t (castPoly s) ct)

/-- Concrete `1`-decryption-query `IND-CPA^D` attack adversary for `t = 2`: queries `Enc(0, 1)`,
adds entry `0` to itself (so `msg0 = 0 + 0 = 0 = 1 + 1 = msg1`), queries `Dec(1)`, and outputs
whether coefficient `0` of the decrypted polynomial is nonzero. -/
@[expose] def bfvAddWrapAttackAdv {d q ksLen m : ℕ} (hd : 0 < d) :
    INDCPADAdversary (Negacyclic (ZMod 2) d) (Ciphertext d q)
      (LeveledEvalKeys d q ksLen m) (CircuitOp d 2 m) (Negacyclic (ZMod 2) d) :=
  fun _ => do
    let _ ← ProbOracleComp.query (INDCPADQuery.enc (0 : Negacyclic (ZMod 2) d) 1)
    let _ ← ProbOracleComp.query (INDCPADQuery.eval (.arith .add : CircuitOp d 2 m) [0, 0])
    let y ← ProbOracleComp.query (INDCPADQuery.dec 1)
    return match y with
      | some msg => decide (msg.coeffs ⟨0, hd⟩ ≠ 0)
      | none => false

/-- `bfvAddWrapAttackAdv` makes at most `1` decryption query. -/
theorem decQueryBounded_bfvAddWrapAttackAdv {d q ksLen m : ℕ} (hd : 0 < d) :
    DecQueryBounded (bfvAddWrapAttackAdv (q := q) (ksLen := ksLen) (m := m) hd) 1 := by
  intro _
  unfold bfvAddWrapAttackAdv
  change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) decQueryCost) _ (0 + (0 + (1 + 0)))
  refine OracleComp.IsCostBounded.bind ?_ fun _ =>
    OracleComp.IsCostBounded.bind ?_ fun _ =>
    OracleComp.IsCostBounded.bind ?_ fun _ =>
    OracleComp.IsCostBounded.pure _ 0
  · exact ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.enc _ _)
  · exact ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.eval _ _)
  · exact ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec _)

private theorem indCPADRealGame_bfvUnguarded_attack {d q m : ℕ} [NeZero q] (hd : 0 < d)
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (he : ∀ e ∈ errLaw.support,
      ZMod.modulusSwitch 2 ((2 * e.coeffs ⟨0, hd⟩ : ℤ) : ZMod q) = 0 ∧
      ZMod.modulusSwitch 2 ((2 * (delta q 2 : ℤ) + 2 * e.coeffs ⟨0, hd⟩ : ℤ) : ZMod q) = 1)
    (b : Bool) :
    indCPADRealGame
      (bfvUnguardedScheme (t := 2) P auts secretLaw errLaw rlkErrLaw autErrLaw) b
      (bfvAddWrapAttackAdv hd) = PMF.pure b := by
  have hone : (1 : Negacyclic (ZMod 2) d) + 1 = 0 := by
    ext i
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_one, Negacyclic.coeffs_zero, Pi.add_apply,
      Pi.zero_apply]
    split_ifs <;> decide
  have hdec (s : Negacyclic ℤ d) (a : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d)
      (hm : e ∈ errLaw.support) :
      decide ((decrypt 2 (castPoly s) (materializeCiphertext
        (encrypt 2 (castPoly s) a e (if b then 1 else 0) +
          encrypt 2 (castPoly s) a e (if b then 1 else 0)))).coeffs ⟨0, hd⟩ ≠ 0) = b := by
    rw [materializeCiphertext_eq, decrypt, Negacyclic.coeffs_ofCoeffs, Ciphertext.phase_add,
      phase_encrypt, ← map_add]
    let mb : Negacyclic (ZMod 2) d := if b then 1 else 0
    have hp0 : plainLift (0 : Negacyclic (ZMod 2) d) = 0 := by
      ext i
      rfl
    have hp1 : plainLift (1 : Negacyclic (ZMod 2) d) = 1 := by
      ext i
      simp only [plainLift, Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_one]
      split_ifs <;> rfl
    have hcoeff : ((castPoly (q := q) (((delta q 2 : ℤ) • plainLift mb + e) +
        ((delta q 2 : ℤ) • plainLift mb + e))).coeffs ⟨0, hd⟩) =
        if b then ((2 * (delta q 2 : ℤ) + 2 * e.coeffs ⟨0, hd⟩ : ℤ) : ZMod q)
        else ((2 * e.coeffs ⟨0, hd⟩ : ℤ) : ZMod q) := by
      cases b <;>
        simp only [mb, ↓reduceIte, Bool.false_eq_true, hp0, hp1, smul_zero, zero_add, castPoly,
          Negacyclic.coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_add,
          Negacyclic.coeffs_smul, Negacyclic.coeffs_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mul_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] <;>
        ring
    rw [hcoeff]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, (he e hm).1, (he e hm).2,
      not_true_eq_false, decide_false, one_ne_zero, not_false_eq_true, decide_true]
  unfold indCPADRealGame bfvAddWrapAttackAdv
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    indCPADOracle, bfvUnguardedScheme, plainInterpretation, ctInterpretation,
    Cslib.Circuits.arithInterpretation, Cslib.Circuits.arithInterpretationWith,
    List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, List.map_cons, List.map_nil, List.size_toArray, List.length_cons,
    List.length_nil, List.getElem_toArray, Fin.val_zero, Fin.val_one, add_zero, hone,
    ↓reduceIte, ↓reduceDIte, List.nil_append, List.cons_append, List.getElem?_cons_zero,
    List.getElem?_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ, PMF.map,
    PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun kp _ => ?_).trans (PMF.bind_const _ _)
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_).trans (PMF.bind_const _ _)
  exact (Probability.PMF.bind_congr_on_support _ _ _ fun e hm =>
    congrArg PMF.pure (hdec kp.sk a e hm)).trans (PMF.bind_const _ _)

/-- Sharpness: removing the budget gate breaks `IND-CPA^D` with exact advantage `1` in a
single legal decryption query (`Enc(0, 1)`, `Eval(.arith .add, [0, 0])`, `Dec(1)`), under full
uniform masks and arbitrary `secretLaw`, `rlkErrLaw`, and `autErrLaw`. -/
theorem indCPADAdvantage_bfvUnguarded_eq_one {d q m : ℕ} [NeZero q] (hd : 0 < d)
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (he : ∀ e ∈ errLaw.support,
      ZMod.modulusSwitch 2 ((2 * e.coeffs ⟨0, hd⟩ : ℤ) : ZMod q) = 0 ∧
      ZMod.modulusSwitch 2 ((2 * (delta q 2 : ℤ) + 2 * e.coeffs ⟨0, hd⟩ : ℤ) : ZMod q) = 1) :
    indCPADAdvantage (bfvUnguardedScheme (t := 2) P auts secretLaw errLaw rlkErrLaw autErrLaw)
      (bfvAddWrapAttackAdv hd) = 1 := by
  rw [indCPADAdvantage,
    indCPADRealGame_bfvUnguarded_attack hd P auts secretLaw errLaw rlkErrLaw autErrLaw he false,
    indCPADRealGame_bfvUnguarded_attack hd P auts secretLaw errLaw rlkErrLaw autErrLaw he true]
  simp [Game.advantage, Game.succProbability]

/-! ### 6. Concrete Non-Degenerate Witnesses -/

private def witAuts : Fin 1 → {k : ℕ // Odd k ∧ k.Coprime 2} :=
  fun _ => ⟨3, by decide, by decide⟩

-- Witness 1 (Budget-gated leveled BFV): `d = 2`, `t = 2`, `q = 4096`, `b = 4`, `ksLen = 3`,
-- `secretBd = kskBd = freshBd = 1`, nonzero secret `s = ![1, -1]` (`s ^ 2 ≠ s`), large nonzero
-- masks `a₁ = ![67, 89]`, `a₂ = ![101, 131]` so `tensorMul c₂ ≠ 0` (exercising `rlk`), nonzero
-- fresh/RLK/automorphism errors, proving exact decryption of `τ_3(m₁ * m₂ + 1) ≠ 0` at final
-- budget `204` (`2 * 2 * 204 = 816 < 4096`) and `indCPADAdvantage = indCPAAdvantage`.
private example :
    let P : LeveledParams 4096 := ⟨4, 3, 1, 1, by decide⟩
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let e₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
    let e₂ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, -1]
    let er : Fin 3 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![-1, 1]
    let ar : Fin 3 → Negacyclic (ZMod 4096) 2 := fun j => Negacyclic.ofCoeffs ![(j.val + 5 : ℕ), 7]
    let aa : Fin 3 → Negacyclic (ZMod 4096) 2 := fun j => Negacyclic.ofCoeffs ![11, (j.val + 3 : ℕ)]
    let rlk := kskEncrypt 4 (castPoly s) (castPoly s ^ 2) ar er
    let autk : Fin 1 → KeySwitchKey 2 4096 3 :=
      fun _ => kskEncrypt 4 (castPoly s) (galoisAutomorph 3 (by decide) (castPoly s)) aa er
    let pk : LeveledEvalKeys 2 4096 3 1 := ⟨rlk, autk⟩
    let m₁ : Negacyclic (ZMod 2) 2 := Negacyclic.ofCoeffs ![1, 1]
    let m₂ : Negacyclic (ZMod 2) 2 := Negacyclic.ofCoeffs ![0, 1]
    let c₁ := encrypt 2 (castPoly (q := 4096) s) (Negacyclic.ofCoeffs ![67, 89]) e₁ m₁
    let c₂ := encrypt 2 (castPoly (q := 4096) s) (Negacyclic.ofCoeffs ![101, 131]) e₂ m₂
    let S := bfvLeveledScheme (t := 2) P witAuts 1 (PMF.pure s) (PMF.pure e₁)
      (PMF.pure (er 0)) (fun _ => PMF.pure (er 0))
    let mOut := galoisAutomorph 3 (by decide) (m₁ * m₂ + 1)
    let xMul := bfvLeveledEvalPlain P witAuts 1 (.arith .mul) [some (1, m₁), some (1, m₂)]
    let xAdd := bfvLeveledEvalPlain P witAuts 1 (.arith .add)
      [xMul, bfvLeveledEvalPlain P witAuts 1 (.arith (.const 1)) []]
    let xAut := bfvLeveledEvalPlain P witAuts 1 (.automorph 0) [xAdd]
    let cMul := bfvLeveledEvalCt (t := 2) P witAuts 1 pk (.arith .mul) [some (1, c₁), some (1, c₂)]
    let cAdd := bfvLeveledEvalCt (t := 2) P witAuts 1 pk (.arith .add)
      [cMul, bfvLeveledEvalCt (t := 2) P witAuts 1 pk (.arith (.const 1)) []]
    let cAut := bfvLeveledEvalCt (t := 2) P witAuts 1 pk (.automorph 0) [cAdd]
    bfvBudgetOk 2 4096 1 = true ∧ s ^ 2 ≠ s ∧ (tensorMul 2 c₁ c₂).c2 ≠ 0 ∧ mOut ≠ 0 ∧
      xAut = some (204, mOut) ∧ S.dec s cAut = PMF.pure (some mOut) ∧
      ∀ A, indCPADAdvantage S A =
        indCPAAdvantage S (toPassiveAdversary S.evalPlain (bfvLeveledIdealDecComp 1) A) := by
  intro P s e₁ e₂ er ar aa rlk autk pk m₁ m₂ c₁ c₂ S mOut xMul xAdd xAut cMul cAdd cAut
  have hs : ∀ i, |s.coeffs i| ≤ (1 : ℤ) := fun i => by fin_cases i <;> decide
  have he₁ : ∀ i, |e₁.coeffs i| ≤ (1 : ℤ) := fun i => by fin_cases i <;> decide
  have he₂ : ∀ i, |e₂.coeffs i| ≤ (1 : ℤ) := fun i => by fin_cases i <;> decide
  have her : ∀ r i, |(er r).coeffs i| ≤ (1 : ℤ) := fun _ i => by fin_cases i <;> decide
  have hk : ValidEvalKeys P witAuts pk s :=
    ⟨er, fun _ => er, ⟨hs, isKSK_kskEncrypt 4 _ _ ar er, her,
      fun _ => isKSK_kskEncrypt 4 _ _ aa er, fun _ => her⟩⟩
  have hp₁ : ValidPair (q := 4096) 1 s (some (1, m₁)) (some (1, c₁)) :=
    ⟨⟨rfl, le_rfl, by decide⟩, e₁, phase_encrypt 2 _ _ e₁ m₁, he₁⟩
  have hp₂ : ValidPair (q := 4096) 1 s (some (1, m₂)) (some (1, c₂)) :=
    ⟨⟨rfl, le_rfl, by decide⟩, e₂, phase_encrypt 2 _ _ e₂ m₂, he₂⟩
  have hpMul := validPair_eval P witAuts 1 hk (.arith .mul)
    (List.Forall₂.cons hp₁ (List.Forall₂.cons hp₂ List.Forall₂.nil))
  have hpOne := validPair_eval (t := 2) P witAuts 1 hk (.arith (.const 1)) List.Forall₂.nil
  have hpAdd := validPair_eval P witAuts 1 hk (.arith .add)
    (List.Forall₂.cons hpMul (List.Forall₂.cons hpOne List.Forall₂.nil))
  have hpAut := validPair_eval P witAuts 1 hk (.automorph 0)
    (List.Forall₂.cons hpAdd List.Forall₂.nil)
  have hfl : ⌊tensorNoiseBound 2 2 4096 1 1 1⌋₊ = 23 := by
    rw [Nat.floor_eq_iff (by norm_num [tensorNoiseBound, scaledProdNoiseBound])]
    norm_num [tensorNoiseBound, scaledProdNoiseBound]
  have hxAut : xAut = some (204, mOut) := by
    simp only [xAut, xAdd, xMul, bfvLeveledEvalPlain, plainInterpretation,
      Cslib.Circuits.arithInterpretation, bfvEffMsg, bfvEffectiveBudget, bfvStepBudget,
      bfvRawBudget, noiseInterpretation, mulNoise, List.mapM_cons, List.mapM_nil, List.size_toArray,
      List.length_nil, List.map_nil, List.getElem_toArray, Option.bind_some, Option.pure_def, P,
      bfvBudgetOk]
    simp [hfl, witAuts, mOut]
  have hc2 : (tensorMul 2 c₁ c₂).c2 ≠ 0 := by
    have hp0 : (centerLiftPoly c₁.mask * centerLiftPoly c₂.mask).coeffs 0 = -4892 := by decide
    have hr : round ((2 : ℚ) / 4096 * ((-4892 : ℤ) : ℚ)) = -2 := by
      rw [round_eq, Int.floor_eq_iff]
      norm_num
    intro h
    have h0 := congrArg (fun p : Negacyclic (ZMod 4096) 2 => p.coeffs 0) h
    simp only [tensorMul, tensorMulInt, QuadCiphertext.map, castPoly, Negacyclic.coeffs_mapPoly,
      Int.coe_castRingHom, coeffs_roundScalePoly, hp0, Nat.cast_ofNat, hr, Negacyclic.coeffs_zero,
      Pi.zero_apply] at h0
    exact absurd h0 (by decide)
  have hsupp : ∀ {α : Type} {x y : α}, y ∈ (PMF.pure x).support → y = x := fun h => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at h
    exact h
  have hdecAut := bfvLeveled_dec_eq_some P witAuts 1 (PMF.pure s) (PMF.pure e₁) (PMF.pure (er 0))
    (fun _ => PMF.pure (er 0)) hpAut (by
      change bfvEffMsg 2 4096 1 xAut = some (204, mOut)
      simp [hxAut, bfvEffMsg, bfvEffectiveBudget, bfvBudgetOk])
  exact ⟨by decide, by decide, hc2, by decide, hxAut, hdecAut,
    fun A => indCPADAdvantage_bfvLeveled_eq_indCPAAdvantage P witAuts 1 _ _ _ _
      (fun _ _ => ⟨fun _ h => hsupp h ▸ hs, fun _ h => hsupp h ▸ he₁,
        fun _ h => hsupp h ▸ her 0, fun _ _ h => hsupp h ▸ her 0⟩) A⟩

-- Witness 2 (Exact `Adv = 1` unguarded BFV attack): `d = 2`, `t = 2`, `q = 17` (`q % 2 = 1`),
-- `b = 5`, `ksLen = 1`, uniform nonzero-containing `±1` secret/key-error laws, `errLaw` supported
-- on `![-2, 1]` (every fresh encryption decrypts cleanly since `2 * (2 * 2 + 1) = 10 < 17`, while
-- `add 0 0` exceeds `bfvBudgetOk`), and `bfvAddWrapAttackAdv` achieves `indCPADAdvantage = 1` in
-- `1` decryption query.
private example :
    let P : LeveledParams 17 := ⟨5, 1, 1, 1, by decide⟩
    let sLaw := (Probability.PMF.pi fun _ : Fin 2 => Probability.PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => if ω i then (1 : ℤ) else -1
    let e₀ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![-2, 1]
    let eLaw := PMF.pure e₀
    let U := bfvUnguardedScheme (t := 2) P witAuts sLaw eLaw sLaw (fun _ => sLaw)
    (∀ s a m, decrypt 2 (castPoly (q := 17) s) (encrypt 2 (castPoly s) a e₀ m) = m) ∧
      bfvBudgetOk 2 17 5 = false ∧
      DecQueryBounded (bfvAddWrapAttackAdv (d := 2) (q := 17) (ksLen := 1) (m := 1)
        (by decide)) 1 ∧
      indCPADAdvantage U (bfvAddWrapAttackAdv (by decide)) = 1 := by
  intro P sLaw e₀ eLaw U
  refine ⟨fun s a m => decrypt_encrypt (B_v := 2) (castPoly s) a e₀ m
      (fun i => by fin_cases i <;> decide) (by decide),
    by decide, decQueryBounded_bfvAddWrapAttackAdv (by decide),
    indCPADAdvantage_bfvUnguarded_eq_one (by decide) P witAuts sLaw eLaw sLaw (fun _ => sLaw)
      fun e he => by
        simp only [eLaw, PMF.support_pure, Set.mem_singleton_iff] at he
        subst he
        exact ⟨ZMod.val_injective 2 (by
            rw [← ZMod.modulusSwitchResidue_eq_val (by decide) (by decide)]
            decide),
          ZMod.val_injective 2 (by
            rw [← ZMod.modulusSwitchResidue_eq_val (by decide) (by decide)]
            decide)⟩⟩

-- Witness 3 (Out-of-budget guard boundary): when `bfvBudgetOk t q freshBd = false` (here `t = 2`,
-- `q = 5`, `freshBd = 2`, so `2 * (2 * 2 + 1) = 10 ≥ 5`), exact advantage equality holds for all
-- (even unbounded) secret and error laws.
private example :
    let P : LeveledParams 5 := ⟨3, 1, 1, 1, by decide⟩
    let auts : Fin 1 → {k : ℕ // Odd k ∧ k.Coprime 1} := fun _ => ⟨1, by decide, by decide⟩
    bfvBudgetOk 2 5 2 = false ∧
      ∀ (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ 1))
        (autErrLaw : Fin 1 → PMF (Negacyclic ℤ 1)) A,
        let S := bfvLeveledScheme (t := 2) P auts 2 secretLaw errLaw rlkErrLaw autErrLaw
        indCPADAdvantage S A =
          indCPAAdvantage S (toPassiveAdversary S.evalPlain (bfvLeveledIdealDecComp 2) A) :=
  ⟨by decide, fun _ _ _ _ A => indCPADAdvantage_bfvLeveled_eq_indCPAAdvantage _ _ _ _ _ _ _
    (fun _ h => absurd h (by decide)) A⟩

end Cslib.Crypto.RLWE.BFV
