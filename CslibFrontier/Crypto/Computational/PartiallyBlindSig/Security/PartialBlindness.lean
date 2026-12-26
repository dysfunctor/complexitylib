/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PartiallyBlindSig.Scheme
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.Negligible

/-!
# Adaptive interactive two-session partial blindness for Abe–Okamoto signatures

This module establishes adaptive interactive two-session partial blindness for the Abe–Okamoto
CRYPTO 2000 partially blind Schnorr-OR signature construction over a
`DecodablePrimeOrderGroupFamily` against arbitrarily interleaved (concurrent or sequential)
malicious signers, together with a sharp boundary refutation showing that the shared-tag condition
`z₀ = z₁` is necessary:

1. **Exact ideal concurrent partial blindness (`pbsTwoSessionWordIdealView_false_eq_true`)**: for
   any shared canonical tag `z`, any messages `(m₀, m₁)`, any hash function `H`, and **any**
   stateful adaptive malicious word signer `PbsWordBlindSigner` scheduling both three-move sessions
   in arbitrary interleaving (without requiring `ViewValid` from the signer or any efficiency bound
   on the signer or distinguisher), swapping `(m₀, m₁)` induces identical `PbsWordBlindnessView`
   distributions in the ideal blinding model (`0` advantage).
2. **Concrete and asymptotic word-level partial blindness (`closeTo_pbsTwoSessionWordView`,
   `advantage_pbsTwoSessionWordGame_le`, `negligible_pbsTwoSessionWordGame`)**: with
   `F.pbsSampleBlindingCoins n d`, the real view stays within statistical distance `8 / 2 ^ n` of
   the ideal view, giving distinguishing advantage at most `16 / 2 ^ n` and negligible advantage
   asymptotically.
3. **Shared-tag necessity (`not_partialBlindness_diffTag`)**: whenever `z₀ ≠ 0`, `z₁ ≠ 0`, and
   `z₀ ≠ z₁`, there exist `(pk, m₀, m₁, H, signer, D)` achieving exact distinguishing advantage `1`
   at every security parameter `n`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.PbsWordBlindSigner`: stateful adaptive malicious signer
  engaging in two arbitrarily interleaved (concurrent or sequential) blind-signing sessions.
* `Cslib.Crypto.PrimeOrderGroupFamily.PbsWordBlindnessView`: full distinguisher view (both blinded
  challenges, final signer state, and canonical-order output signatures on valid transcripts).
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.pbsTwoSessionWordIdealView`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.pbsTwoSessionDiffTagWordView`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.pbsTwoSessionWordView`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.pbsTwoSessionWordGame`: ideal, general-tag,
  shared-tag, and distinguisher concurrent partial blindness experiments.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.pbsTwoSessionWordIdealView_false_eq_true`: exact (`0`
  advantage) ideal concurrent two-session partial blindness.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.closeTo_pbsTwoSessionWordView`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_pbsTwoSessionWordGame_le`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.negligible_pbsTwoSessionWordGame`:
  statistical-distance, concrete advantage (`≤ 16 / 2 ^ n`), and asymptotic negligibility bounds
  against arbitrary concurrent signers.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.not_partialBlindness_diffTag`: exact advantage-`1`
  boundary refutation when the two sessions use distinct nonzero tags `z₀ ≠ z₁`.

## Implementation notes

The proof of `pbsTwoSessionWordIdealView_false_eq_true` never relies on the signer following the
protocol or running the two sessions sequentially. Given any opening session selector `first`,
session commitments, and responses `(r₀, r₁)` (which may depend jointly on both blinded challenges
`(e₀, e₁)`), we exchange the `tsum` over the signer's adaptive transitions with the finite sum over
blinding coins `(bc₀, bc₁)` (`tsum_wordView_reorder`) and evaluate the inner blinding-coin mass
directly by factoring the double sum via `Finset.sum_mul_sum` (`sessionPairMass_symm`):

* When either transcript fails `wordViewValid`, the bijection `blindChallengeEquiv` (fixing
  `(t₁, t₂)` and shifting `(t₃, t₄)` along the `b`-branch) shows each blinded challenge is
  individually uniform in `ZMod q` (`sum_wordBlindChallenge_eq`), so the output mass
  `(q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹` on `sigs = none` is independent of `(m₀, m₁)`.
* When both transcripts pass `wordViewValid`, `pbsShiftBlindingCoins` maps raw blinding coins onto
  `matchBlinding` with preimage count `0` (when `recon.a = 0`), `2` (when `recon.a = g`), or `1`
  (otherwise) for any candidate canonical valid signature `SessionAcceptsSig`
  (`sum_wordBlindChallenge_unblind_eq`), depending solely on `(pk, z, msg, H, sig)` so the joint
  mass factors symmetrically in `(m₀, m₁)` (`sessionPairMass_symm`).

## References

* Masayuki Abe and Tatsuaki Okamoto, *Provably Secure Partially Blind Signatures*, CRYPTO 2000.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 19.6.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.PartiallyBlindSig
open scoped ENNReal NNReal

/-- An arbitrary stateful randomized cheating signer engaging in two arbitrarily interleaved
(concurrent or sequential) three-move blind-signing sessions: `init` chooses which session to open
first (`false` opens session `0` first, `true` opens session `1` first) together with that
session's commitment and initial state; `mid` reads the first session's blinded challenge and
outputs the second session's commitment and intermediate state; and `finish` reads the second
session's blinded challenge and outputs canonical-order responses `(resp₀, resp₁)` together with
the final signer state. -/
structure PbsWordBlindSigner (G St₀ St₁ St₂ : Type) where
  /-- Opening session selector (`false` opens session `0` first, `true` opens session `1` first),
  first-opened session commitment, and initial state. -/
  init : PMF (Bool × CommitPair G × St₀)
  /-- Second-opened session commitment and intermediate state after seeing the first challenge. -/
  mid : St₀ → List Bool → PMF (CommitPair G × St₁)
  /-- Canonical-order responses `(resp₀, resp₁)` and final adversary state after seeing both
  blinded challenges. -/
  finish : St₁ → List Bool → PMF (PbsSignerRespWord × PbsSignerRespWord × St₂)

/-- Complete distinguisher view in the two-session partial blindness experiment: both blinded
challenges sent to the signer, the signer's final state, and canonical-order `(m₀, m₁)` output
signatures when both sessions satisfy `pbsViewValidWord` (or `none` on cheat/abort). -/
structure PbsWordBlindnessView (St₂ : Type) where
  /-- Blinded challenge sent in session `0`. -/
  chal₀ : List Bool
  /-- Blinded challenge sent in session `1`. -/
  chal₁ : List Bool
  /-- Final internal state of the malicious signer. -/
  st : St₂
  /-- Unblinded signatures `(sig_m₀, sig_m₁)` if both sessions pass `pbsViewValidWord`. -/
  sigs : Option (PbsSignatureWord × PbsSignatureWord)

end Cslib.Crypto.PrimeOrderGroupFamily

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.PartiallyBlindSig PrimeOrderGroupFamily
open scoped ENNReal NNReal

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Ideal and word-level two-session blindness games -/

private noncomputable def wordBlindChallenge (d : F.Desc) (pk z : F.Carrier d)
    (msg : List Bool) (H : List Bool → List Bool) (cm : CommitPair (F.Carrier d))
    (bcRaw : BlindingCoins (F.order d)) : ZMod (F.order d) :=
  blindChallenge (fun a b z' m => ofBits (H (encPbsHashInput (F.toPbsCommitPairWord d ⟨a, b⟩,
    F.encode d z', m)))) (F.generator d) pk z msg cm (F.pbsShiftBlindingCoins d pk cm bcRaw)

private noncomputable def wordBlindChallengeWord (d : F.Desc) (pk z : F.Carrier d)
    (msg : List Bool) (H : List Bool → List Bool) (cm : CommitPair (F.Carrier d))
    (bcRaw : BlindingCoins (F.order d)) : List Bool :=
  (wordBlindChallenge F d pk z msg H cm bcRaw).val.bits

private noncomputable def wordUnblind (d : F.Desc) (pk : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (resp : PbsSignerRespWord)
    (bcRaw : BlindingCoins (F.order d)) : PbsSignatureWord :=
  F.toPbsSignatureWord d
    (unblind (F.decodePbsSignerResp d resp) (F.pbsShiftBlindingCoins d pk cm bcRaw))

private def wordViewValid (d : F.Desc) (pk z : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (e : List Bool) (resp : PbsSignerRespWord) : Bool :=
  F.pbsViewValidWord d (F.encode d pk) (F.encode d z) (F.toPbsCommitPairWord d cm) e resp

private noncomputable def wordViewSigs (d : F.Desc) (pk z : F.Carrier d)
    (cm₀ cm₁ : CommitPair (F.Carrier d)) (c₀ c₁ : List Bool)
    (r₀ r₁ : PbsSignerRespWord) (bc₀ bc₁ : BlindingCoins (F.order d))
    (swap : Bool) : Option (PbsSignatureWord × PbsSignatureWord) :=
  if wordViewValid F d pk z cm₀ c₀ r₀ && wordViewValid F d pk z cm₁ c₁ r₁ then
    some (cond swap (wordUnblind F d pk cm₁ r₁ bc₁, wordUnblind F d pk cm₀ r₀ bc₀)
      (wordUnblind F d pk cm₀ r₀ bc₀, wordUnblind F d pk cm₁ r₁ bc₁))
  else
    none

/-- Ideal two-session adaptive concurrent partial blindness view using exact uniform blinding
coins on `ZMod (F.order d)` shifted by `pbsShiftBlindingCoins` to guarantee non-identity
`a`-commitments. -/
@[expose] noncomputable def pbsTwoSessionWordIdealView (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂) (b : Bool) :
    PMF (PbsWordBlindnessView St₂) := do
  let msg₀ := if b then m₁ else m₀
  let msg₁ := if b then m₀ else m₁
  let h : F.Carrier d → F.Carrier d → F.Carrier d → List Bool → ZMod (F.order d) :=
    fun a b' z' m => ofBits (H (encPbsHashInput (F.toPbsCommitPairWord d ⟨a, b'⟩,
      F.encode d z', m)))
  let ⟨first, cmFirst, st₀⟩ ← signer.init
  let msgFirst := if first then msg₁ else msg₀
  let msgSecond := if first then msg₀ else msg₁
  let bcFirstRaw ← PMF.uniformOfFintype (BlindingCoins (F.order d))
  let bcFirst := F.pbsShiftBlindingCoins d pk cmFirst bcFirstRaw
  let eFirst := (blindChallenge h (F.generator d) pk z msgFirst cmFirst bcFirst).val.bits
  let ⟨cmSecond, st₁⟩ ← signer.mid st₀ eFirst
  let bcSecondRaw ← PMF.uniformOfFintype (BlindingCoins (F.order d))
  let bcSecond := F.pbsShiftBlindingCoins d pk cmSecond bcSecondRaw
  let eSecond := (blindChallenge h (F.generator d) pk z msgSecond cmSecond bcSecond).val.bits
  let ⟨resp₀, resp₁, st₂⟩ ← signer.finish st₁ eSecond
  let (cm₀, cm₁) := if first then (cmSecond, cmFirst) else (cmFirst, cmSecond)
  let (bc₀, bc₁) := if first then (bcSecond, bcFirst) else (bcFirst, bcSecond)
  let (e₀, e₁) := if first then (eSecond, eFirst) else (eFirst, eSecond)
  let ok := F.pbsViewValidWord d (F.encode d pk) (F.encode d z)
      (F.toPbsCommitPairWord d cm₀) e₀ resp₀ &&
    F.pbsViewValidWord d (F.encode d pk) (F.encode d z)
      (F.toPbsCommitPairWord d cm₁) e₁ resp₁
  let s₀ := F.toPbsSignatureWord d (unblind (F.decodePbsSignerResp d resp₀) bc₀)
  let s₁ := F.toPbsSignatureWord d (unblind (F.decodePbsSignerResp d resp₁) bc₁)
  return ⟨e₀, e₁, st₂, if ok then some (if b then (s₁, s₀) else (s₀, s₁)) else none⟩

/-- Real word-level two-session adaptive concurrent partial blindness view with explicit session
tags `(z₀, z₁)`, matching the `pbsShiftBlindingCoinsWord` blinding step of `pbsSignSessionHonest`
and used to show both shared-tag blindness (`z₀ = z₁`) and the distinct-tag refutation. -/
@[expose] noncomputable def pbsTwoSessionDiffTagWordView (n : ℕ) (d : F.Desc)
    (pk z₀ z₁ : F.Carrier d) (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂) (b : Bool) :
    PMF (PbsWordBlindnessView St₂) := do
  let msg₀ := if b then m₁ else m₀
  let msg₁ := if b then m₀ else m₁
  let ⟨first, cmFirst, st₀⟩ ← signer.init
  let zFirst := if first then z₁ else z₀
  let zSecond := if first then z₀ else z₁
  let msgFirst := if first then msg₁ else msg₀
  let msgSecond := if first then msg₀ else msg₁
  let bcFirstRaw ← ProbComp.eval (F.pbsSampleBlindingCoins n d)
  let bcFirst := F.pbsShiftBlindingCoinsWord d (F.encode d pk)
    (F.toPbsCommitPairWord d cmFirst) bcFirstRaw
  let cm'First := F.pbsBlindCommitWord d (F.encode d pk) (F.encode d zFirst)
    (F.toPbsCommitPairWord d cmFirst) bcFirst
  let eFirst := F.pbsBlindChallengeWord d
    (H (encPbsHashInput (cm'First, F.encode d zFirst, msgFirst))) bcFirst
  let ⟨cmSecond, st₁⟩ ← signer.mid st₀ eFirst
  let bcSecondRaw ← ProbComp.eval (F.pbsSampleBlindingCoins n d)
  let bcSecond := F.pbsShiftBlindingCoinsWord d (F.encode d pk)
    (F.toPbsCommitPairWord d cmSecond) bcSecondRaw
  let cm'Second := F.pbsBlindCommitWord d (F.encode d pk) (F.encode d zSecond)
    (F.toPbsCommitPairWord d cmSecond) bcSecond
  let eSecond := F.pbsBlindChallengeWord d
    (H (encPbsHashInput (cm'Second, F.encode d zSecond, msgSecond))) bcSecond
  let ⟨resp₀, resp₁, st₂⟩ ← signer.finish st₁ eSecond
  let (cm₀, cm₁) := if first then (cmSecond, cmFirst) else (cmFirst, cmSecond)
  let (bc₀, bc₁) := if first then (bcSecond, bcFirst) else (bcFirst, bcSecond)
  let (e₀, e₁) := if first then (eSecond, eFirst) else (eFirst, eSecond)
  let ok := F.pbsViewValidWord d (F.encode d pk) (F.encode d z₀)
      (F.toPbsCommitPairWord d cm₀) e₀ resp₀ &&
    F.pbsViewValidWord d (F.encode d pk) (F.encode d z₁)
      (F.toPbsCommitPairWord d cm₁) e₁ resp₁
  let s₀ := F.pbsUnblindWord d resp₀ bc₀
  let s₁ := F.pbsUnblindWord d resp₁ bc₁
  return ⟨e₀, e₁, st₂, if ok then some (if b then (s₁, s₀) else (s₀, s₁)) else none⟩

/-- Real word-level two-session adaptive partial blindness view on a shared tag `z`. -/
@[expose] noncomputable def pbsTwoSessionWordView (n : ℕ) (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂) (b : Bool) :
    PMF (PbsWordBlindnessView St₂) :=
  F.pbsTwoSessionDiffTagWordView n d pk z z m₀ m₁ H signer b

/-- Boolean partial-blindness distinguishing experiment for a distinguisher `D`. -/
@[expose] noncomputable def pbsTwoSessionWordGame (n : ℕ) (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂)
    (D : PbsWordBlindnessView St₂ → Game) (b : Bool) : Game :=
  (F.pbsTwoSessionWordView n d pk z m₀ m₁ H signer b).bind D

/-! ### Exact blinding-coin mass factorization -/

section MassAnalysis

variable (d : F.Desc) (pk z : F.Carrier d)

/-- Bijection showing that for fixed `(pk, z, msg, H, cm)`, the blinded challenge after
`pbsShiftBlindingCoins` is uniformly distributed over `ZMod (F.order d)` when raw blinding coins
are uniform: `pbsShiftBlindingCoins` depends only on `(t₁, t₂)`, so `(t₃, t₄)` still randomizes
the `b`-commitment and challenge bijectively. -/
private noncomputable def blindChallengeEquiv (msg : List Bool) (H : List Bool → List Bool)
    (cm : CommitPair (F.Carrier d)) :
    BlindingCoins (F.order d) ≃
      (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) :=
  let α := Classical.choose (F.smul_generator_surjective d z)
  have hα : α • F.generator d = z := Classical.choose_spec (F.smul_generator_surjective d z)
  let h : CommitPair (F.Carrier d) → ZMod (F.order d) := fun cm' =>
    ofBits (H (encPbsHashInput (F.toPbsCommitPairWord d cm', F.encode d z, msg)))
  let aShift : ZMod (F.order d) → ZMod (F.order d) → F.Carrier d := fun t₁ t₂ =>
    cm.a + ((F.pbsShiftBlindingCoins d pk cm ⟨t₁, t₂, 0, 0⟩).t₁ • F.generator d + t₂ • pk)
  have hshift (t₁ t₂ t₃ t₄ : ZMod (F.order d)) :
      blindCommit (F.generator d) pk z cm (F.pbsShiftBlindingCoins d pk cm ⟨t₁, t₂, t₃, t₄⟩) =
        ⟨aShift t₁ t₂, cm.b + (t₃ + α * t₄) • F.generator d⟩ := by
    have ht : F.pbsShiftBlindingCoins d pk cm ⟨t₁, t₂, t₃, t₄⟩ =
        ⟨(F.pbsShiftBlindingCoins d pk cm ⟨t₁, t₂, 0, 0⟩).t₁, t₂, t₃, t₄⟩ := by
      dsimp only [pbsShiftBlindingCoins]
      split_ifs <;> rfl
    rw [ht]
    ext
    · simp only [blindCommit, aShift, add_assoc]
    · simp only [blindCommit, ← hα]
      module
  { toFun := fun bc =>
      (bc.t₁, bc.t₂, bc.t₃ + α * bc.t₄, wordBlindChallenge F d pk z msg H cm bc)
    invFun := fun ⟨t₁, t₂, v, e⟩ =>
      let t₄ := h ⟨aShift t₁ t₂, cm.b + v • F.generator d⟩ - t₂ - e
      ⟨t₁, t₂, v - α * t₄, t₄⟩
    left_inv := fun ⟨t₁, t₂, t₃, t₄⟩ => by
      have hh : wordBlindChallenge F d pk z msg H cm ⟨t₁, t₂, t₃, t₄⟩ =
          h (blindCommit (F.generator d) pk z cm
            (F.pbsShiftBlindingCoins d pk cm ⟨t₁, t₂, t₃, t₄⟩)) - t₂ - t₄ := by
        dsimp only [wordBlindChallenge, blindChallenge, pbsShiftBlindingCoins]
        split_ifs <;> rfl
      have ht₄ : h ⟨aShift t₁ t₂, cm.b + (t₃ + α * t₄) • F.generator d⟩ - t₂ -
          wordBlindChallenge F d pk z msg H cm ⟨t₁, t₂, t₃, t₄⟩ = t₄ := by
        rw [hh, hshift]
        ring
      ext <;> simp [ht₄]
    right_inv := fun ⟨t₁, t₂, v, e⟩ => by
      let t₄ := h ⟨aShift t₁ t₂, cm.b + v • F.generator d⟩ - t₂ - e
      have hv : v - α * t₄ + α * t₄ = v := sub_add_cancel _ _
      have he : wordBlindChallenge F d pk z msg H cm ⟨t₁, t₂, v - α * t₄, t₄⟩ = e := by
        have hh : wordBlindChallenge F d pk z msg H cm ⟨t₁, t₂, v - α * t₄, t₄⟩ =
            h (blindCommit (F.generator d) pk z cm
              (F.pbsShiftBlindingCoins d pk cm ⟨t₁, t₂, v - α * t₄, t₄⟩)) - t₂ - t₄ := by
          dsimp only [wordBlindChallenge, blindChallenge, pbsShiftBlindingCoins]
          split_ifs <;> rfl
        rw [hh, hshift, hv]
        dsimp only [t₄]
        ring
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext hv he)) }

private theorem sum_wordBlindChallenge_eq (msg : List Bool) (H : List Bool → List Bool)
    (cm : CommitPair (F.Carrier d)) (e : ZMod (F.order d)) :
    ∑ bc : BlindingCoins (F.order d),
      (if wordBlindChallenge F d pk z msg H cm bc = e then
        (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc else 0) =
      (F.order d : ℝ≥0∞)⁻¹ := by
  rw [Fintype.sum_equiv (blindChallengeEquiv F d pk z msg H cm) _
    (fun p => if p.2.2.2 = e then (Fintype.card (BlindingCoins (F.order d)) : ℝ≥0∞)⁻¹ else 0)
    (fun bc => by
      by_cases h : wordBlindChallenge F d pk z msg H cm bc = e <;>
        simp [h, PMF.uniformOfFintype_apply, blindChallengeEquiv])]
  simp only [Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, card_blindingCoins, Nat.cast_pow]
  have hq : (F.order d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
  have hqtop : (F.order d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [pow_succ, ENNReal.mul_inv (Or.inl (pow_ne_zero 3 hq)) (Or.inl (ENNReal.pow_ne_top hqtop)),
    show (F.order d : ℝ≥0∞) * (F.order d * (F.order d *
        (((F.order d : ℝ≥0∞) ^ 3)⁻¹ * (F.order d : ℝ≥0∞)⁻¹))) =
      ((F.order d : ℝ≥0∞) ^ 3 * ((F.order d : ℝ≥0∞) ^ 3)⁻¹) * (F.order d : ℝ≥0∞)⁻¹ by ring,
    ENNReal.mul_inv_cancel (pow_ne_zero 3 hq) (ENNReal.pow_ne_top hqtop), one_mul]

/-- A word signature `sig` is accepted by a session on `(pk, z, msg, H)` when it is canonically
encoded, has non-identity reconstructed `a`-commitment, and its decoded scalars satisfy
`PartiallyBlindSig.verify`. -/
private structure SessionAcceptsSig (msg : List Bool) (H : List Bool → List Bool)
    (sig : PbsSignatureWord) : Prop where
  canonical : F.toPbsSignatureWord d (F.decodePbsSignature d sig) = sig
  nonIdentityA : (reconCommit (F.generator d) pk z (F.decodePbsSignature d sig)).a ≠ 0
  valid : verify (fun a b z' m => ofBits (H (encPbsHashInput
    (F.toPbsCommitPairWord d ⟨a, b⟩, F.encode d z', m)))) (F.generator d) pk z msg
    (F.decodePbsSignature d sig)

/-- Exact blinding-coin probability mass for `sig` on `(pk, z, msg, H)`: `0` outside
`SessionAcceptsSig`, `2 / q ^ 4` when `recon.a = g` (hit by both unshifted `bc*` and shifted
`t₁* - 1`), and `1 / q ^ 4` otherwise, independent of `(cm, e, resp)`. -/
private noncomputable def sessionSigMass (msg : List Bool) (H : List Bool → List Bool)
    (sig : PbsSignatureWord) : ℝ≥0∞ :=
  haveI : DecidableEq (F.Carrier d) := Classical.decEq _
  @ite ℝ≥0∞ (SessionAcceptsSig F d pk z msg H sig) (Classical.propDecidable _)
    ((if (reconCommit (F.generator d) pk z (F.decodePbsSignature d sig)).a = F.generator d
      then 2 else 1) * ((F.order d : ℝ≥0∞) ^ 4)⁻¹)
    0

private theorem pbsShiftBlindingCoins_eq_matchBlinding_iff
    {cm : CommitPair (F.Carrier d)} {e : ZMod (F.order d)} {resp : PbsSignerRespWord}
    (hvv : ViewValid (F.generator d) pk z cm e (F.decodePbsSignerResp d resp))
    {sig : PbsSignatureWord}
    (hA0 : (reconCommit (F.generator d) pk z (F.decodePbsSignature d sig)).a ≠ 0)
    (bcRaw : BlindingCoins (F.order d)) :
    let bcStar := matchBlinding (F.decodePbsSignerResp d resp) (F.decodePbsSignature d sig)
    F.pbsShiftBlindingCoins d pk cm bcRaw = bcStar ↔
      bcRaw = bcStar ∨
        ((reconCommit (F.generator d) pk z (F.decodePbsSignature d sig)).a = F.generator d ∧
          bcRaw = ⟨bcStar.t₁ - 1, bcStar.t₂, bcStar.t₃, bcStar.t₄⟩) := by
  classical
  set bcStar := matchBlinding (F.decodePbsSignerResp d resp) (F.decodePbsSignature d sig)
  set A := (reconCommit (F.generator d) pk z (F.decodePbsSignature d sig)).a
  have hA : cm.a + (bcStar.t₁ • F.generator d + bcStar.t₂ • pk) = A := by
    simp only [A, reconCommit, bcStar, matchBlinding, hvv.commitA_eq]
    module
  have hpred : cm.a + ((bcStar.t₁ - 1) • F.generator d + bcStar.t₂ • pk) = A - F.generator d := by
    rw [← hA, sub_smul, one_smul]
    abel
  dsimp only [pbsShiftBlindingCoins]
  split_ifs with h0
  · refine ⟨fun hEq => ?_, fun h => h.elim (fun h => absurd (hA.symm.trans (h ▸ h0)) hA0)
      fun ⟨_, h⟩ => by subst h; ext <;> simp⟩
    rcases bcRaw with ⟨t₁, t₂, t₃, t₄⟩
    obtain ⟨ht₁, rfl, rfl, rfl⟩ := BlindingCoins.mk.inj hEq
    rcases eq_sub_of_add_eq ht₁ with rfl
    exact Or.inr ⟨sub_eq_zero.mp (hpred.symm.trans h0), rfl⟩
  · exact ⟨Or.inl, fun h => h.elim id fun ⟨hAg, h⟩ =>
      absurd (h ▸ hpred.trans (sub_eq_zero.mpr hAg)) h0⟩

private theorem sum_wordBlindChallenge_unblind_eq (msg : List Bool) (H : List Bool → List Bool)
    (cm : CommitPair (F.Carrier d)) (e : ZMod (F.order d)) (resp : PbsSignerRespWord)
    (hv : wordViewValid F d pk z cm e.val.bits resp = true) (sig : PbsSignatureWord) :
    ∑ bc : BlindingCoins (F.order d),
      (if wordBlindChallenge F d pk z msg H cm bc = e ∧ wordUnblind F d pk cm resp bc = sig then
        (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc else 0) =
      sessionSigMass F d pk z msg H sig := by
  classical
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hvv : ViewValid (F.generator d) pk z cm e (F.decodePbsSignerResp d resp) := by
    simpa only [ofBits_bits, ZMod.natCast_zmod_val] using
      ((F.pbsViewValidWord_eq_true_iff d pk z cm e.val.bits resp).mp hv).2.2.2.2
  by_cases hsig : SessionAcceptsSig F d pk z msg H sig
  · set bcStar := matchBlinding (F.decodePbsSignerResp d resp) (F.decodePbsSignature d sig)
    have hcond (bcRaw : BlindingCoins (F.order d)) :
        (wordBlindChallenge F d pk z msg H cm bcRaw = e ∧
          wordUnblind F d pk cm resp bcRaw = sig) ↔
          bcRaw = bcStar ∨
            ((reconCommit (F.generator d) pk z (F.decodePbsSignature d sig)).a = F.generator d ∧
              bcRaw = ⟨bcStar.t₁ - 1, bcStar.t₂, bcStar.t₃, bcStar.t₄⟩) :=
      ⟨fun ⟨_, h2⟩ => (pbsShiftBlindingCoins_eq_matchBlinding_iff F d pk z hvv
        hsig.nonIdentityA bcRaw).mp (eq_matchBlinding_of_unblind
          (by simpa [wordUnblind] using congrArg (F.decodePbsSignature d) h2)),
       fun h => by
        have hsh := (pbsShiftBlindingCoins_eq_matchBlinding_iff F d pk z hvv
          hsig.nonIdentityA bcRaw).mpr h
        have hch := blindChallenge_matchBlinding hvv hsig.valid
        exact ⟨by simpa only [wordBlindChallenge, hsh, bcStar] using hch,
          by simp [wordUnblind, hsh, unblind_matchBlinding, hsig.canonical]⟩⟩
    have hne : bcStar ≠ ⟨bcStar.t₁ - 1, bcStar.t₂, bcStar.t₃, bcStar.t₄⟩ := fun h =>
      one_ne_zero (sub_eq_self.mp (congrArg BlindingCoins.t₁ h).symm)
    by_cases hAg : (reconCommit (F.generator d) pk z (F.decodePbsSignature d sig)).a = F.generator d
    · have hsplit (bcRaw : BlindingCoins (F.order d)) :
          (if wordBlindChallenge F d pk z msg H cm bcRaw = e ∧
              wordUnblind F d pk cm resp bcRaw = sig then
            (PMF.uniformOfFintype (BlindingCoins (F.order d))) bcRaw else 0) =
          (if bcRaw = bcStar then ((F.order d : ℝ≥0∞) ^ 4)⁻¹ else 0) +
            (if bcRaw = ⟨bcStar.t₁ - 1, bcStar.t₂, bcStar.t₃, bcStar.t₄⟩ then
              ((F.order d : ℝ≥0∞) ^ 4)⁻¹ else 0) := by
        simp only [hcond, hAg, true_and, PMF.uniformOfFintype_apply, card_blindingCoins,
          Nat.cast_pow]
        by_cases h1 : bcRaw = bcStar <;>
          by_cases h2 : bcRaw = ⟨bcStar.t₁ - 1, bcStar.t₂, bcStar.t₃, bcStar.t₄⟩ <;>
          simp_all
      simp_rw [hsplit]
      simp [sessionSigMass, hsig, hAg, Finset.sum_add_distrib, two_mul]
    · simp [sessionSigMass, hsig, hAg, hcond, PMF.uniformOfFintype_apply, card_blindingCoins]
  · simp only [sessionSigMass, hsig, ↓reduceIte]
    refine Finset.sum_eq_zero fun bc _ =>
      ite_eq_right_iff.mpr fun ⟨he, hsig'⟩ => False.elim (hsig ?_)
    subst hsig'
    have hvv' := he ▸ hvv
    have hrec : reconCommit (F.generator d) pk z
        (unblind (F.decodePbsSignerResp d resp) (F.pbsShiftBlindingCoins d pk cm bc)) =
        blindCommit (F.generator d) pk z cm (F.pbsShiftBlindingCoins d pk cm bc) := by
      ext <;> simp only [reconCommit, unblind, blindCommit, hvv'.commitA_eq, hvv'.commitB_eq,
        add_smul] <;> abel
    refine ⟨by simp [wordUnblind], ?_, ?_⟩
    · rw [wordUnblind, decodePbsSignature_toWord, hrec]
      exact F.blindCommit_a_pbsShiftBlindingCoins_ne_zero d pk z cm bc
    · rw [wordUnblind, decodePbsSignature_toWord, PartiallyBlindSig.verify, hrec]
      have hch := hvv'.chal_eq
      simp only [unblind, wordBlindChallenge, blindChallenge] at hch ⊢
      linear_combination hch

private theorem wordBlindChallengeWord_eq_iff (msg : List Bool) (H : List Bool → List Bool)
    (cm : CommitPair (F.Carrier d)) (bc : BlindingCoins (F.order d)) (c : List Bool) :
    wordBlindChallengeWord F d pk z msg H cm bc = c ↔
      (ofBits c : ZMod (F.order d)).val.bits = c ∧
        wordBlindChallenge F d pk z msg H cm bc = ofBits c :=
  ⟨fun hw => by
    have he : wordBlindChallenge F d pk z msg H cm bc = ofBits c := by
      simpa [wordBlindChallengeWord, ofBits_bits, ZMod.natCast_zmod_val] using
        congrArg (fun l => (ofBits l : ZMod (F.order d))) hw
    exact ⟨he ▸ hw, he⟩,
   fun ⟨hc, he⟩ => by simp only [wordBlindChallengeWord, he, hc]⟩

private theorem sessionPairMass_symm (m₀ m₁ : List Bool) (H : List Bool → List Bool)
    (cm₀ cm₁ : CommitPair (F.Carrier d)) (c₀ c₁ : List Bool)
    (r₀ r₁ : PbsSignerRespWord) (sigs : Option (PbsSignatureWord × PbsSignatureWord)) :
    (∑' bc₀ : BlindingCoins (F.order d), ∑' bc₁ : BlindingCoins (F.order d),
      (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
        ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
          (if wordBlindChallengeWord F d pk z m₀ H cm₀ bc₀ = c₀ ∧
              wordBlindChallengeWord F d pk z m₁ H cm₁ bc₁ = c₁ ∧
              wordViewSigs F d pk z cm₀ cm₁ c₀ c₁ r₀ r₁ bc₀ bc₁ false = sigs
           then (1 : ℝ≥0∞) else 0))) =
    (∑' bc₀ : BlindingCoins (F.order d), ∑' bc₁ : BlindingCoins (F.order d),
      (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
        ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
          (if wordBlindChallengeWord F d pk z m₁ H cm₀ bc₀ = c₀ ∧
              wordBlindChallengeWord F d pk z m₀ H cm₁ bc₁ = c₁ ∧
              wordViewSigs F d pk z cm₀ cm₁ c₀ c₁ r₀ r₁ bc₀ bc₁ true = sigs
           then (1 : ℝ≥0∞) else 0))) := by
  have hfactor (P₀ P₁ : BlindingCoins (F.order d) → Prop) [DecidablePred P₀] [DecidablePred P₁] :
      (∑' bc₀, ∑' bc₁, (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
        ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
          (if P₀ bc₀ ∧ P₁ bc₁ then (1 : ℝ≥0∞) else 0))) =
        (∑ bc₀, if P₀ bc₀ then (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ else 0) *
          (∑ bc₁,
            if P₁ bc₁ then (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ else 0) := by
    simp only [tsum_fintype, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun bc₀ _ => Finset.sum_congr rfl fun bc₁ _ => ?_
    by_cases h0 : P₀ bc₀ <;> by_cases h1 : P₁ bc₁ <;> simp [h0, h1]
  by_cases hc₀ : (ofBits c₀ : ZMod (F.order d)).val.bits = c₀
  · by_cases hc₁ : (ofBits c₁ : ZMod (F.order d)).val.bits = c₁
    · simp only [wordBlindChallengeWord_eq_iff, hc₀, hc₁, true_and]
      by_cases hok : wordViewValid F d pk z cm₀ c₀ r₀ = true ∧
          wordViewValid F d pk z cm₁ c₁ r₁ = true
      · cases sigs with
        | none => simp [wordViewSigs, hok.1, hok.2]
        | some ss =>
          rcases ss with ⟨s₀, s₁⟩
          simp only [wordViewSigs, hok.1, hok.2, Bool.and_self, ↓reduceIte, Bool.cond_false,
            Bool.cond_true, Option.some.injEq, Prod.mk.injEq]
          have hrearr (a b c d : Prop) : (a ∧ b ∧ c ∧ d) ↔ (a ∧ c) ∧ (b ∧ d) := by tauto
          simp_rw [and_comm (a := wordUnblind F d pk cm₁ r₁ _ = s₀), hrearr]
          rw [hfactor, hfactor,
            sum_wordBlindChallenge_unblind_eq F d pk z m₀ H cm₀
              (ofBits c₀) r₀ (hc₀.symm ▸ hok.1) s₀,
            sum_wordBlindChallenge_unblind_eq F d pk z m₁ H cm₁
              (ofBits c₁) r₁ (hc₁.symm ▸ hok.2) s₁,
            sum_wordBlindChallenge_unblind_eq F d pk z m₁ H cm₀
              (ofBits c₀) r₀ (hc₀.symm ▸ hok.1) s₁,
            sum_wordBlindChallenge_unblind_eq F d pk z m₀ H cm₁
              (ofBits c₁) r₁ (hc₁.symm ▸ hok.2) s₀,
            mul_comm]
      · have hnot :
            (wordViewValid F d pk z cm₀ c₀ r₀ && wordViewValid F d pk z cm₁ c₁ r₁) = false :=
          Bool.eq_false_iff.mpr fun h => hok (Bool.and_eq_true_iff.mp h)
        cases sigs with
        | none =>
          simp only [wordViewSigs, hnot, Bool.false_eq_true, ↓reduceIte, and_true]
          rw [hfactor, hfactor, sum_wordBlindChallenge_eq, sum_wordBlindChallenge_eq,
            sum_wordBlindChallenge_eq, sum_wordBlindChallenge_eq]
        | some _ => simp [wordViewSigs, hnot]
    · simp only [wordBlindChallengeWord_eq_iff, hc₁, false_and, and_false, ↓reduceIte, mul_zero,
        tsum_zero]
  · simp only [wordBlindChallengeWord_eq_iff, hc₀, false_and, ↓reduceIte, mul_zero, tsum_zero]

private theorem reorder_view_term {P : Prop} [Decidable P] {St₂ : Type}
    (u₀ u₁ : ℝ≥0∞) (fMid fFin : List Bool → ℝ≥0∞)
    (eF cF eS cS e₀ c₀ e₁ c₁ : List Bool) (st₂' st₂ : St₂)
    (vs sigs : Option (PbsSignatureWord × PbsSignatureWord))
    (hF : (eF = cF ∧ eS = cS) ↔ (e₀ = c₀ ∧ e₁ = c₁))
    (hP : P ↔ e₀ = c₀ ∧ e₁ = c₁ ∧ st₂' = st₂ ∧ vs = sigs) :
    u₀ * (fMid eF * (u₁ * (fFin eS * (if P then (1 : ℝ≥0∞) else 0)))) =
      fMid cF * (fFin cS * (@ite ℝ≥0∞ (st₂' = st₂) (Classical.propDecidable _) 1 0) *
        (u₀ * (u₁ * (if e₀ = c₀ ∧ e₁ = c₁ ∧ vs = sigs then (1 : ℝ≥0∞) else 0)))) := by
  classical
  by_cases h0 : e₀ = c₀
  · by_cases h1 : e₁ = c₁
    · obtain ⟨heF, heS⟩ := hF.mpr ⟨h0, h1⟩
      by_cases hs : st₂' = st₂
      · by_cases hsig : vs = sigs
        · simp only [hP, h0, h1, heF, heS, hs, hsig, and_self, ↓reduceIte, mul_one]
          ac_rfl
        · simp only [hP, hsig, and_false, ↓reduceIte, mul_zero]
      · simp only [hP, hs, false_and, and_false, ↓reduceIte, mul_zero, zero_mul]
    · simp only [hP, h1, false_and, and_false, ↓reduceIte, mul_zero]
  · simp only [hP, h0, false_and, ↓reduceIte, mul_zero]

private theorem tsum_wordView_reorder (m₀ m₁ : List Bool) (H : List Bool → List Bool)
    {St₀ St₁ St₂ : Type} (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂)
    (b : Bool) (v : PbsWordBlindnessView St₂) :
    F.pbsTwoSessionWordIdealView d pk z m₀ m₁ H signer b v =
      let ma := if b then m₁ else m₀
      let mb := if b then m₀ else m₁
      ∑' p : Bool × CommitPair (F.Carrier d) × St₀,
        let (first, cmFirst, st₀) := p
        signer.init p *
          ∑' x : CommitPair (F.Carrier d) × St₁,
            let (cmSecond, st₁) := x
            let cm₀ := if first then cmSecond else cmFirst
            let cm₁ := if first then cmFirst else cmSecond
            signer.mid st₀ (if first then v.chal₁ else v.chal₀) x *
              ∑' y : PbsSignerRespWord × PbsSignerRespWord × St₂,
                let (r₀, r₁, st₂') := y
                signer.finish st₁ (if first then v.chal₀ else v.chal₁) y *
                  (@ite ℝ≥0∞ (st₂' = v.st) (Classical.propDecidable _) 1 0) *
                  ∑' bc₀ : BlindingCoins (F.order d), ∑' bc₁ : BlindingCoins (F.order d),
                    (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
                      ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
                        (if wordBlindChallengeWord F d pk z ma H cm₀ bc₀ = v.chal₀ ∧
                            wordBlindChallengeWord F d pk z mb H cm₁ bc₁ = v.chal₁ ∧
                            wordViewSigs F d pk z cm₀ cm₁ v.chal₀ v.chal₁ r₀ r₁ bc₀ bc₁ b = v.sigs
                         then (1 : ℝ≥0∞) else 0)) := by
  classical
  obtain ⟨c₀, c₁, st₂, sigs⟩ := v
  unfold pbsTwoSessionWordIdealView
  simp only [pmf_norm, PMF.bind_apply, PMF.pure_apply]
  refine tsum_congr fun ⟨first, cmFirst, st₀⟩ => congrArg _ ?_
  have hsw (cm₀ cm₁ : CommitPair (F.Carrier d)) (r₀ r₁ : PbsSignerRespWord)
      (bc₀ bc₁ : BlindingCoins (F.order d)) :
      (if F.pbsViewValidWord d (F.encode d pk) (F.encode d z)
            (F.toPbsCommitPairWord d cm₀) c₀ r₀ &&
          F.pbsViewValidWord d (F.encode d pk) (F.encode d z)
            (F.toPbsCommitPairWord d cm₁) c₁ r₁ then
        some (if b then (wordUnblind F d pk cm₁ r₁ bc₁, wordUnblind F d pk cm₀ r₀ bc₀)
          else (wordUnblind F d pk cm₀ r₀ bc₀, wordUnblind F d pk cm₁ r₁ bc₁)) else none) =
        wordViewSigs F d pk z cm₀ cm₁ c₀ c₁ r₀ r₁ bc₀ bc₁ b := by
    cases b <;> rfl
  have hP {cm₀ cm₁ e₀ e₁ r₀ r₁ bc₀ bc₁ st₂'} :
      (⟨c₀, c₁, st₂, sigs⟩ : PbsWordBlindnessView St₂) =
        ⟨e₀, e₁, st₂',
          if F.pbsViewValidWord d (F.encode d pk) (F.encode d z)
                (F.toPbsCommitPairWord d cm₀) e₀ r₀ &&
              F.pbsViewValidWord d (F.encode d pk) (F.encode d z)
                (F.toPbsCommitPairWord d cm₁) e₁ r₁ then
            some (if b then (wordUnblind F d pk cm₁ r₁ bc₁, wordUnblind F d pk cm₀ r₀ bc₀)
              else (wordUnblind F d pk cm₀ r₀ bc₀, wordUnblind F d pk cm₁ r₁ bc₁)) else none⟩ ↔
        e₀ = c₀ ∧ e₁ = c₁ ∧ st₂' = st₂ ∧
          wordViewSigs F d pk z cm₀ cm₁ c₀ c₁ r₀ r₁ bc₀ bc₁ b = sigs := by
    simp only [PbsWordBlindnessView.mk.injEq, eq_comm (a := sigs), eq_comm (a := st₂),
      eq_comm (a := c₀), eq_comm (a := c₁)]
    exact and_congr_right fun h0 => and_congr_right fun h1 => by rw [h0, h1, hsw]
  cases first
  · simp only [Bool.false_eq_true, ↓reduceIte, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun ⟨cm₁, st₁⟩ => ?_
    rw [tsum_congr fun _ => tsum_comm, tsum_comm]
    refine tsum_congr fun ⟨r₀, r₁, st₂'⟩ => tsum_congr fun _ => tsum_congr fun _ =>
      reorder_view_term _ _ (fun e => signer.mid st₀ e (cm₁, st₁))
        (fun e => signer.finish st₁ e (r₀, r₁, st₂')) _ c₀ _ c₁ _ c₀ _ c₁ st₂' st₂ _ sigs
        Iff.rfl hP
  · simp only [↓reduceIte, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun ⟨cm₀, st₁⟩ => ?_
    rw [tsum_congr fun _ => tsum_comm, tsum_comm]
    refine tsum_congr fun ⟨r₀, r₁, st₂'⟩ => ?_
    rw [tsum_comm]
    refine tsum_congr fun _ => tsum_congr fun _ =>
      (reorder_view_term _ _ (fun e => signer.mid st₀ e (cm₀, st₁))
        (fun e => signer.finish st₁ e (r₀, r₁, st₂')) _ c₁ _ c₀ _ c₀ _ c₁ st₂' st₂ _ sigs
        and_comm hP).trans (congrArg _ (congrArg _ (mul_left_comm _ _ _)))

end MassAnalysis

/-- **Exact ideal concurrent two-session adaptive partial blindness**: against any arbitrary
stateful malicious word signer scheduling both sessions in arbitrary interleaving (no `ViewValid`
hypothesis), `pbsTwoSessionWordIdealView` has identical distribution whether `b = false` or
`b = true`. -/
theorem pbsTwoSessionWordIdealView_false_eq_true (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool)
    {St₀ St₁ St₂ : Type} (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂) :
    F.pbsTwoSessionWordIdealView d pk z m₀ m₁ H signer false =
      F.pbsTwoSessionWordIdealView d pk z m₀ m₁ H signer true := by
  ext v
  rw [tsum_wordView_reorder, tsum_wordView_reorder]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact tsum_congr fun ⟨first, cmFirst, st₀⟩ => congrArg _ (tsum_congr fun ⟨cmSecond, st₁⟩ =>
    congrArg _ (tsum_congr fun ⟨r₀, r₁, st₂⟩ =>
      congrArg _ (sessionPairMass_symm F d pk z m₀ m₁ H
        (if first then cmSecond else cmFirst) (if first then cmFirst else cmSecond)
        v.chal₀ v.chal₁ r₀ r₁ v.sigs)))

/-! ### Word-level and asymptotic partial blindness -/

/-- `pbsTwoSessionWordView` stays within statistical distance `8 / 2 ^ n` of
`pbsTwoSessionWordIdealView`. -/
theorem closeTo_pbsTwoSessionWordView (n : ℕ) (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂) (b : Bool) :
    CloseTo (F.pbsTwoSessionWordView n d pk z m₀ m₁ H signer b)
      (F.pbsTwoSessionWordIdealView d pk z m₀ m₁ H signer b) (8 / 2 ^ n : ℝ≥0) := by
  have hrew (bcW : PbsBlindingCoinsWord) (msg : List Bool) (cm : CommitPair (F.Carrier d)) :
      F.pbsBlindChallengeWord d (H (encPbsHashInput (F.pbsBlindCommitWord d (F.encode d pk)
        (F.encode d z) (F.toPbsCommitPairWord d cm) bcW, F.encode d z, msg))) bcW =
        (blindChallenge (fun a b' z' m => ofBits (H (encPbsHashInput
          (F.toPbsCommitPairWord d ⟨a, b'⟩, F.encode d z', m))))
          (F.generator d) pk z msg cm (F.decodePbsBlindingCoins d bcW)).val.bits := by
    rw [F.pbsBlindCommitWord_encode]
    simpa only [pbsBlindChallengeWord, ofBits_bits, ZMod.val_natCast, Nat.mod_mod,
      blindChallenge, decodePbsBlindingCoins] using
      congrArg (fun x : ZMod (F.order d) => x.val.bits)
        (F.pbsBlindChallengeWord_cast d (H (encPbsHashInput
          (F.toPbsCommitPairWord d (blindCommit (F.generator d) pk z cm
            (F.decodePbsBlindingCoins d bcW)), F.encode d z, msg))) bcW)
  have heq {α : Type} (f : BlindingCoins (F.order d) → PMF α) :
      (PMF.uniformOfFintype (BlindingCoins (F.order d))).bind f =
        (F.pbsIdealBlindingCoins d).bind fun bcW => f (F.decodePbsBlindingCoins d bcW) := by
    simp [pbsIdealBlindingCoins, PMF.bind_map, Function.comp_def]
  unfold pbsTwoSessionWordView pbsTwoSessionDiffTagWordView pbsTwoSessionWordIdealView
  refine CloseTo.bind_right _ fun ⟨first, cmFirst, st₀⟩ _ => ?_
  have hc := (F.closeTo_pbsSampleBlindingCoins n d).symm
  rw [show ((8 / 2 ^ n : ℝ≥0) : ℝ≥0∞) = (4 / 2 ^ n : ℝ≥0) + (4 / 2 ^ n : ℝ≥0) from by
    exact_mod_cast (by ring : (8 / 2 ^ n : ℝ≥0) = 4 / 2 ^ n + 4 / 2 ^ n)]
  cases first <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm, hrew, F.pbsUnblindWord_eq,
        F.decodePbsBlindingCoins_pbsShiftBlindingCoinsWord]
      rw [heq]
      refine hc.bind fun _ _ => CloseTo.bind_right _ fun _ _ => ?_
      rw [heq]
      exact hc.bind_left _

/-- **Interactive concurrent two-session partial blindness**: against any arbitrary stateful
adaptive cheating signer scheduling both sessions in arbitrary interleaving on shared canonical `z`,
swapping `(m₀, m₁)` induces advantage at most `16 / 2 ^ n` for every distinguisher `D`. -/
theorem advantage_pbsTwoSessionWordGame_le (n : ℕ) (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂)
    (D : PbsWordBlindnessView St₂ → Game) :
    Game.advantage (F.pbsTwoSessionWordGame n d pk z m₀ m₁ H signer D false)
        (F.pbsTwoSessionWordGame n d pk z m₀ m₁ H signer D true) ≤
      (16 / 2 ^ n : ℝ≥0) := by
  have hf := F.closeTo_pbsTwoSessionWordView n d pk z m₀ m₁ H signer false
  rw [F.pbsTwoSessionWordIdealView_false_eq_true d pk z m₀ m₁ H signer] at hf
  have hsum : ((8 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ((8 / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((16 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (by ring : (8 / 2 ^ n : ℝ≥0) + 8 / 2 ^ n = 16 / 2 ^ n)
  exact Game.advantage_bind_le_of_closeTo
    (hsum ▸ hf.trans (F.closeTo_pbsTwoSessionWordView n d pk z m₀ m₁ H signer true).symm) D

/-- **Asymptotic interactive concurrent two-session partial blindness**: for every sequence of
canonical keys, shared tags, messages, hash functions, arbitrarily interleaved adaptive signers, and
distinguishers, the two-session partial blindness advantage is negligible. -/
theorem negligible_pbsTwoSessionWordGame (d : ℕ → F.Desc)
    (pk z : (n : ℕ) → F.Carrier (d n)) (m₀ m₁ : ℕ → List Bool)
    (H : ℕ → List Bool → List Bool) {St₀ St₁ St₂ : ℕ → Type}
    (signer : (n : ℕ) → PbsWordBlindSigner (F.Carrier (d n)) (St₀ n) (St₁ n) (St₂ n))
    (D : (n : ℕ) → PbsWordBlindnessView (St₂ n) → Game) :
    Negligible fun n =>
      Game.advantage
        (F.pbsTwoSessionWordGame n (d n) (pk n) (z n) (m₀ n) (m₁ n) (H n) (signer n) (D n) false)
        (F.pbsTwoSessionWordGame n (d n) (pk n) (z n) (m₀ n) (m₁ n) (H n) (signer n) (D n)
          true) := by
  negligible using (fun n => mod_cast F.advantage_pbsTwoSessionWordGame_le n (d n) (pk n) (z n)
    (m₀ n) (m₁ n) (H n) (signer n) (D n) : ∀ n, (_ : ℝ) ≤ 16 / 2 ^ n)

/-! ### Shared-tag boundary refutation -/

/-- Hash separating info tag `z₀` from all distinct tags via `[true]` vs. `[]`. -/
@[expose] def pbsDiffTagHash (d : F.Desc) (z₀ : F.Carrier d) (w : List Bool) : List Bool :=
  let p := (Decoder.bits.pair Decoder.bits).decode w
  if p.2 == delimit (F.encode d z₀) then [true] else []

/-- Honest unit-key (`sk = 1`, `u = 1`) signer used in the distinct-tag linking refutation. -/
@[expose] noncomputable def pbsDiffTagSigner (d : F.Desc) :
    PbsWordBlindSigner (F.Carrier d) Unit (List Bool) Unit where
  init := PMF.pure (false, ⟨F.generator d, 0⟩, ())
  mid _ e₀ := PMF.pure (⟨F.generator d, 0⟩, e₀)
  finish e₀ e₁ :=
    PMF.pure (F.pbsSignerRespondWord d [true] e₀ ⟨[true], [], []⟩,
      F.pbsSignerRespondWord d [true] e₁ ⟨[true], [], []⟩, ())

/-- Distinguisher checking whether the first unblinded signature passes `pbsVerifyWord` under
`pk = F.encode d (F.generator d)` and digest `[true]`. -/
@[expose] noncomputable def pbsDiffTagDistinguisher (d : F.Desc)
    (view : PbsWordBlindnessView Unit) : Game :=
  PMF.pure (match view.sigs with
    | some (s₀, _) => F.pbsVerifyWord d (F.encode d (F.generator d)) s₀ [true]
    | none => false)

/-- Explicit advantage-`1` distinct-tag linking witness for `pbsTwoSessionDiffTagWordView`
whenever `z₀ ≠ 0`, `z₁ ≠ 0`, and `z₀ ≠ z₁`. -/
theorem advantage_pbsDiffTag_eq_one (n : ℕ) (d : F.Desc) {z₀ z₁ : F.Carrier d}
    (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0) (hz : z₀ ≠ z₁) :
    Game.advantage
      ((F.pbsTwoSessionDiffTagWordView n d (F.generator d) z₀ z₁ [] [] (F.pbsDiffTagHash d z₀)
        (F.pbsDiffTagSigner d) false).bind (F.pbsDiffTagDistinguisher d))
      ((F.pbsTwoSessionDiffTagWordView n d (F.generator d) z₀ z₁ [] [] (F.pbsDiffTagHash d z₀)
        (F.pbsDiffTagSigner d) true).bind (F.pbsDiffTagDistinguisher d)) = 1 := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have h1 : ofBits [true] = 1 := rfl
  have h0 : ofBits [] = 0 := rfl
  have hsk1 : (ofBits [true] : ZMod (F.order d)) • F.generator d = F.generator d := by
    simp [h1]
  have hscEq (zv : F.Carrier d) :
      signerCommit (F.generator d) zv (F.decodePbsSignerCoins d ⟨[true], [], []⟩) =
        ⟨F.generator d, 0⟩ := by
    simp [signerCommit, decodePbsSignerCoins, h1, h0]
  have hvalid {zv : F.Carrier d} (hzv : zv ≠ 0) (e : List Bool) :
      F.pbsViewValidWord d (F.encode d (F.generator d)) (F.encode d zv)
        (F.toPbsCommitPairWord d ⟨F.generator d, 0⟩) e
        (F.pbsSignerRespondWord d [true] e ⟨[true], [], []⟩) = true := by
    rw [← hscEq zv, ← F.pbsSignerCommitWord_encode]
    exact F.pbsViewValidWord_honest d [true] (F.generator d) zv (F.generator_ne_zero d) hzv hsk1
      ⟨[true], [], []⟩ (by simp [h1]) e
  have hH (cmW : PbsCommitPairWord) (zv : F.Carrier d) :
      F.pbsDiffTagHash d z₀ (encPbsHashInput (cmW, F.encode d zv, [])) =
        if zv = z₀ then [true] else [] := by
    have hdec : ((Decoder.bits.pair Decoder.bits).decode
        (encPbsHashInput (cmW, F.encode d zv, []))).2 = delimit (F.encode d zv) := by
      simpa only [encPbsHashInput, encProd_apply, encBits_apply, List.append_nil] using
        congrArg Prod.snd (Decoder.decode_enc (Decoder.bits.pair Decoder.bits)
          (encPbsCommitPairWord cmW, delimit (F.encode d zv)))
    simp only [pbsDiffTagHash, hdec]
    simp [(F.encode_injective d).eq_iff]
  have hver (eps : List Bool) (bcRaw : PbsBlindingCoinsWord) :
      let bcW := F.pbsShiftBlindingCoinsWord d (F.encode d (F.generator d))
        (F.toPbsCommitPairWord d ⟨F.generator d, 0⟩) bcRaw
      F.pbsVerifyWord d (F.encode d (F.generator d))
        (F.pbsUnblindWord d
          (F.pbsSignerRespondWord d [true] (F.pbsBlindChallengeWord d eps bcW) ⟨[true], [], []⟩)
          bcW) [true] =
        decide ((ofBits eps : ZMod (F.order d)) = 1) := by
    intro bcW
    have ha : (blindCommit (F.generator d) (F.generator d) z₀
        (signerCommit (F.generator d) z₀ (F.decodePbsSignerCoins d ⟨[true], [], []⟩))
        (F.decodePbsBlindingCoins d bcW)).a ≠ 0 := by
      simpa only [hscEq z₀, bcW, F.decodePbsBlindingCoins_pbsShiftBlindingCoinsWord] using
        F.blindCommit_a_pbsShiftBlindingCoins_ne_zero d (F.generator d) z₀ ⟨F.generator d, 0⟩ _
    obtain ⟨haNe, hcan, hch⟩ := (F.pbsVerifyWord_eq_true_iff d _ _ eps).mp
      (F.pbsVerifyWord_unblind_honest d [true] (F.generator d) z₀ hsk1 ⟨[true], [], []⟩ bcW eps
        ha).2
    rw [Bool.eq_iff_iff, decide_eq_true_eq, F.pbsVerifyWord_eq_true_iff]
    have h1' : (ofBits [true] : ZMod (F.order d)) = 1 := by simp [h1]
    exact ⟨fun ⟨_, _, h⟩ => hch.symm.trans (h.trans h1'),
      fun h => ⟨haNe, hcan, hch.trans (h.trans h1'.symm)⟩⟩
  have hgame (b : Bool) :
      (F.pbsTwoSessionDiffTagWordView n d (F.generator d) z₀ z₁ [] [] (F.pbsDiffTagHash d z₀)
        (F.pbsDiffTagSigner d) b).bind (F.pbsDiffTagDistinguisher d) = PMF.pure (!b) := by
    cases b <;>
      simp only [pbsTwoSessionDiffTagWordView, pbsDiffTagSigner, pbsDiffTagDistinguisher, pmf_norm,
        Bool.false_eq_true, ↓reduceIte, hH, hz.symm, hvalid hz₀, hvalid hz₁, Bool.and_self,
        hver, h1, h0, Nat.cast_one, Nat.cast_zero, decide_true,
        decide_eq_false (zero_ne_one : (0 : ZMod (F.order d)) ≠ 1),
        PMF.bind_const, Bool.not_false, Bool.not_true]
  simp [hgame, Game.advantage, Game.succProbability]

/-- **Necessity of the shared tag `z₀ = z₁` for partial blindness**: if session `0` uses nonzero
tag `z₀ ≠ 0` and session `1` uses a distinct nonzero tag `z₁ ≠ 0` (`z₀ ≠ z₁`), there exist
`(pk, m₀, m₁, H, signer, D)` achieving exact distinguishing advantage `1` at every security
parameter `n`. -/
theorem not_partialBlindness_diffTag (d : F.Desc) {z₀ z₁ : F.Carrier d}
    (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0) (hz : z₀ ≠ z₁) :
    ∃ (pk : F.Carrier d) (m₀ m₁ : List Bool) (H : List Bool → List Bool)
      (signer : PbsWordBlindSigner (F.Carrier d) Unit (List Bool) Unit)
      (D : PbsWordBlindnessView Unit → Game), ∀ n : ℕ,
      Game.advantage
        ((F.pbsTwoSessionDiffTagWordView n d pk z₀ z₁ m₀ m₁ H signer false).bind D)
        ((F.pbsTwoSessionDiffTagWordView n d pk z₀ z₁ m₀ m₁ H signer true).bind D) = 1 :=
  ⟨F.generator d, [], [], F.pbsDiffTagHash d z₀, F.pbsDiffTagSigner d, F.pbsDiffTagDistinguisher d,
    fun n => F.advantage_pbsDiffTag_eq_one n d hz₀ hz₁ hz⟩

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
