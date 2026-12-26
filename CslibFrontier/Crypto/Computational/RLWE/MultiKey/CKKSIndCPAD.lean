/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.CKKS
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Noise
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Simulation
public import CslibFrontier.Init

import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Noise-Flooded IND-CPA^D Simulation Bound for Leveled Multi-Key CKKS

Bridges leveled `n`-party Multi-Key CKKS homomorphic evaluation
(`CslibFrontier/Crypto/Computational/RLWE/MultiKey/CKKS.lean`) with multi-query proper-coalition
combined-decryption smudging simulation
(`CslibFrontier/Crypto/Computational/RLWE/MultiKey/Simulation.lean`) inside the `IND-CPA^D`
approximate-HE framework (`CslibFrontier/Crypto/Computational/RLWE/CKKSAndTFHE/INDCPAD.lean`).
Background: multi-key and threshold FHE decryption with noise smudging
[AsharovJainLopezAltTromerVaikuntanathanWichs2012,
BonehGennaroGoldfederJainKimRasmussenSahai2018], multi-key FHE relinearization
[ChenChillottiSong2019], leveled approximate CKKS arithmetic [CheonKimKimSong2017], and
`IND-CPA^D` security for approximate HE [LiMicciancio2021].

1. **Parameters, keys, operations, and budget-tracked messages** (`MKCKKSFloodParams`,
   `MKCKKSPublicKey`, `MKCKKSOp`, `MKAdmissibleMsg`, `MKLeveledCt`,
   `mkFreshMeta`, `mkAdmissibleMeta`, `mkRawStepMeta`, `mkStepMeta`, `mkEvalPlain`, `mkEvalCt`):
   reuses `Cslib.Crypto.RLWE.CKKSAndTFHE.TrackedMeta` and supports same-level `add`, `neg`, and
   fused level-dropping `mulRescale` (`ℓ + 1 → ℓ`) using per-level CRS vectors and `MKRelinKey`s,
   gating admissibility against `P.maxErrBd` and the combined smudging no-wrap condition
   `2 * (msgBd + errBd + n * P.smudgeBd) < P.moduli level`.
2. **Leveled multi-key scheme, simulator, and invariants** (`mkCKKSLeveledScheme`,
   `mkCKKSLeveledIdealDec`, `ValidMKKeys`, `ValidMKPair`): exposes the corrupt coalition
   `C`'s secret keys and auxiliary randomness alongside per-level CRS vectors and `MKRelinKey`s
   in `PK`, evaluates `MKCiphertext` operations with `mkCKKSMulRescale`, and decrypts via
   `mkMultiCombineReal` at `Q = 1` (exposing `C`'s semi-honest smudging coins in `Out`).
3. **Phase bounds, paired correctness, and statistical-simulation bound**
   (`mkRescale_roundScalePoly_phase_error_le`, `mkCKKSMulRescale_roundScalePoly_phase_error_le`,
   `validMKPair_eval`, `mkCKKSLeveledScheme_dec_error_le`, `closeTo_mkCKKSLeveledDec_ideal`,
   `indCPADAdvantage_mkCKKSLeveledScheme_le`):
   for any proper corrupt coalition `C ≠ Finset.univ` and any `q_D`-decryption-query adversary `A`,
   reuses `mkMultiCombine_closeTo_of_ne_univ_lift` to bound `indCPADAdvantage` by
   `indCPADSimAdvantage + 2 * q_D * ((2 ^ m * P.maxErrBd) / (2 * P.smudgeBd + 1))` (with per-query
   flooding distance independent of `n`), paired with coefficientwise (`≤ errBd + n * smudgeBd`)
   and `CKKS.decode` (`≤ 2 ^ m * (errBd + n * smudgeBd) / Δ`) approximate-correctness bounds.

## Scope

* This module proves a concrete statistical-simulation step
  `Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ`, not an end-to-end computational `IND-CPA^D` theorem:
  1. `enc` exposes `x.info` and the `Option` tag in the clear, so turning the inequality into a
     computational bound requires restricting `Enc(m₀, m₁)` queries to equal public metadata
     (both `none`, or both `some` with `x₀.info = x₁.info`), which `INDCPADAdversary` does not
     enforce itself.
  2. `INDCPADAdversary` is unbounded; a computational bound requires an `IsOraclePPT` witness for
     `toPassiveAdversary` plus RLWE / circular-security assumptions on the CRS, `MKRelinKey`s, and
     fresh ciphertexts (under the honest parties' keys outside `C`) to bound `indCPADSimAdvantage`.
* `enc` encrypts under the full party secret vector `s` directly (joint symmetric-key model,
  analogous to `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/CKKS.lean` and
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/LeveledINDCPAD.lean`) rather than via per-party
  public keys; `dec` models combined-output decryption paired with `C`'s semi-honest smudging
  coins (rather than individual honest partial shares, which depend on honest keys `s i`,
  `i ∉ C`). Active/malicious corruptions and `C = Finset.univ` are outside scope (full corruption
  breaks flooding with advantage `1`, as shown in
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Simulation.lean`).
* Because `mkAdmissibleMeta` checks one global `P.maxErrBd` and `dec` adds one global `P.smudgeBd`
  across all levels, concrete parameters satisfying `2 * q_D * (2 ^ m * P.maxErrBd) < 2 * smudgeBd
  + 1` typically lie in the flooding-dominated regime `smudgeBd > freshMsgBd` (as in Witness 1).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.MKCKKSFloodParams`, `Cslib.Crypto.RLWE.MultiKey.MKCKKSPublicKey`,
  `Cslib.Crypto.RLWE.MultiKey.MKCKKSOp`, `Cslib.Crypto.RLWE.MultiKey.MKAdmissibleMsg`,
  `Cslib.Crypto.RLWE.MultiKey.MKLeveledCt`: parameters, public/corrupt key material, operations,
  messages, and ciphertexts (using `Cslib.Crypto.RLWE.CKKSAndTFHE.TrackedMeta`).
* `Cslib.Crypto.RLWE.MultiKey.mkFreshMeta`, `Cslib.Crypto.RLWE.MultiKey.mkAdmissibleMeta`,
  `Cslib.Crypto.RLWE.MultiKey.mkRawStepMeta`, `Cslib.Crypto.RLWE.MultiKey.mkStepMeta`,
  `Cslib.Crypto.RLWE.MultiKey.mkEvalPlain`, `Cslib.Crypto.RLWE.MultiKey.mkEvalCt`: computable
  metadata gating and leveled evaluation.
* `Cslib.Crypto.RLWE.MultiKey.mkCKKSLeveledScheme`,
  `Cslib.Crypto.RLWE.MultiKey.mkCKKSLeveledIdealDec`,
  `Cslib.Crypto.RLWE.MultiKey.ValidMKKeys`, `Cslib.Crypto.RLWE.MultiKey.ValidMKPair`:
  exposed `n`-party leveled multi-key CKKS `ApproxHEScheme` (sampling per-level relinearization
  keys via `Cslib.Crypto.RLWE.MultiKey.mkRelinKeysLaw`), ideal simulator, and invariants.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.mkRescale_roundScalePoly_phase_error_le`: standalone
  coefficientwise phase-error bound for `mkRescale` against `roundScalePoly`.
* `Cslib.Crypto.RLWE.MultiKey.mkCKKSMulRescale_roundScalePoly_phase_error_le`: coefficientwise
  phase-error bound for `mkCKKSMulRescale` against `roundScalePoly`.
* `Cslib.Crypto.RLWE.MultiKey.validMKPair_eval`: preservation of `ValidMKPair` under `add`, `neg`,
  and `mulRescale`.
* `Cslib.Crypto.RLWE.MultiKey.mkCKKSLeveledScheme_dec_error_le`: paired coefficientwise and
  `CKKS.decode` approximate-correctness bounds for `mkCKKSLeveledScheme`.
* `Cslib.Crypto.RLWE.MultiKey.closeTo_mkCKKSLeveledDec_ideal`: per-query `CloseTo` distance
  between `mkCKKSLeveledScheme.dec` and `mkCKKSLeveledIdealDec` for proper coalitions.
* `Cslib.Crypto.RLWE.MultiKey.indCPADAdvantage_mkCKKSLeveledScheme_le`: concrete `n`-independent
  multi-party `IND-CPA^D` statistical-simulation bound for any proper coalition `C ≠ Finset.univ`.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483--501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565--596, Springer, 2018.
* [H. Chen, I. Chillotti, and Y. Song, *Multi-Key Homomorphic Encryption from
  TFHE*][ChenChillottiSong2019], ASIACRYPT 2019, Part II, LNCS 11922, pp. 446--472, Springer, 2019.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409--437, Springer, 2017.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021, LNCS, Springer, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Crypto.RLWE.ThresholdFHE Cslib.Probability Cslib.Probability.PMF
open scoped NNReal

/-! ### 1. Parameters, Keys, Operations, and Budget Tracking -/

/-- Parameters for a leveled `n`-party noise-flooded Multi-Key CKKS scheme over
`Negacyclic ℤ (2 ^ m)` with `L + 1` modulus levels `0, …, L`. -/
structure MKCKKSFloodParams (n m L : ℕ) where
  /-- Ciphertext modulus at each level `ℓ ∈ Fin (L + 1)`. -/
  moduli : Fin (L + 1) → ℕ
  /-- Positivity of every level modulus. -/
  moduli_pos : ∀ ℓ : Fin (L + 1), 0 < moduli ℓ
  /-- Base exponent `b` of the `2 ^ b` key-switching gadget. -/
  b : ℕ
  /-- Number of gadget digits used at every level. -/
  ksLen : ℕ
  /-- Gadget completeness `moduli ℓ ≤ 2 ^ (ksLen * b)` at every level. -/
  q_le_gadget : ∀ ℓ : Fin (L + 1), moduli ℓ ≤ 2 ^ (ksLen * b)
  /-- Coefficientwise `ℓ_∞` bound on each party's integer secret key `s i`. -/
  secretBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on each party's relinearization randomness `r i`. -/
  auxBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on fresh encryption error polynomials. -/
  freshErrBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on relinearization-key error polynomials. -/
  kskBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on canonical fresh plaintext polynomials. -/
  freshMsgBd : ℕ
  /-- Maximum admissible tracked ciphertext error bound before evaluation rejects with `none`. -/
  maxErrBd : ℕ
  /-- Per-party uniform box smudging radius applied during combined decryption. -/
  smudgeBd : ℕ

/-- Public key view of the leveled multi-key scheme for corrupt coalition `C`: exposes `C`'s
secret keys and auxiliary randomness alongside per-level CRS vectors and `MKRelinKey`s. -/
structure MKCKKSPublicKey (n d L ksLen : ℕ) (moduli : Fin (L + 1) → ℕ) (C : Finset (Fin n)) where
  /-- Secret keys of the corrupt coalition `C`. -/
  corruptKeys : (i : C) → Negacyclic ℤ d
  /-- Relinearization auxiliary randomness of the corrupt coalition `C`. -/
  corruptAux : (i : C) → Negacyclic ℤ d
  /-- First shared CRS vector per level. -/
  crsA : ∀ ℓ : Fin (L + 1), Fin ksLen → Negacyclic (ZMod (moduli ℓ)) d
  /-- Second shared CRS vector per level. -/
  crsA' : ∀ ℓ : Fin (L + 1), Fin ksLen → Negacyclic (ZMod (moduli ℓ)) d
  /-- Per-party non-interactive relinearization keys per level. -/
  rks : ∀ ℓ : Fin (L + 1), Fin n → MKRelinKey d (moduli ℓ) ksLen

/-- Homomorphic operations supported by `mkCKKSLeveledScheme`. -/
inductive MKCKKSOp : Type
  /-- Homomorphic addition of two multi-key ciphertexts at the same level. -/
  | add
  /-- Homomorphic negation of a multi-key ciphertext at the same level. -/
  | neg
  /-- Combined multiplication, non-interactive relinearization, and rescaling (`ℓ + 1 → ℓ`). -/
  | mulRescale

/-- Canonical top-level metadata for a fresh encryption. -/
@[expose] def mkFreshMeta {n m L : ℕ} (P : MKCKKSFloodParams n m L) : TrackedMeta L :=
  ⟨Fin.last L, P.freshMsgBd, P.freshErrBd⟩

/-- Admissibility check enforcing `P.freshErrBd ≤ errBd ≤ P.maxErrBd` and combined `n`-party
smudging no-wrap `2 * (msgBd + errBd + n * P.smudgeBd) < P.moduli level`. -/
@[expose] def mkAdmissibleMeta {n m L : ℕ} (P : MKCKKSFloodParams n m L)
    (info : TrackedMeta L) : Bool :=
  decide (P.freshErrBd ≤ info.errBd ∧ info.errBd ≤ P.maxErrBd ∧
    2 * (info.msgBd + info.errBd + n * P.smudgeBd) < P.moduli info.level)

/-- Plaintext polynomial certified to match its admissible level and `ℓ_∞` budget metadata. -/
structure MKAdmissibleMsg {n m L : ℕ} (P : MKCKKSFloodParams n m L) where
  /-- Public level and `ℓ_∞` message/error metadata. -/
  info : TrackedMeta L
  /-- Underlying integer negacyclic plaintext polynomial. -/
  poly : Negacyclic ℤ (2 ^ m)
  /-- Coefficientwise `ℓ_∞` bound matching `info.msgBd`. -/
  bound : ∀ i : Fin (2 ^ m), |poly.coeffs i| ≤ (info.msgBd : ℤ)
  /-- Error-budget and smudging no-wrap admissibility guard. -/
  admissible : mkAdmissibleMeta P info = true

instance {n m L : ℕ} {P : MKCKKSFloodParams n m L} : DecidableEq (MKAdmissibleMsg P) :=
  fun a b => decidable_of_iff (a.info = b.info ∧ a.poly = b.poly)
    ⟨fun ⟨hi, hp⟩ => by
        cases a
        cases b
        cases hi
        cases hp
        rfl,
     fun h => ⟨congrArg MKAdmissibleMsg.info h, congrArg MKAdmissibleMsg.poly h⟩⟩

/-- Leveled `n`-party multi-key ciphertext tagged with its public level and budget metadata. -/
structure MKLeveledCt (n d L : ℕ) (moduli : Fin (L + 1) → ℕ) where
  /-- Public level and `ℓ_∞` message/error metadata. -/
  info : TrackedMeta L
  /-- Multi-key ciphertext over `Negacyclic (ZMod (moduli info.level)) d`. -/
  ct : MKCiphertext n d (moduli info.level)

/-- Metadata transition before admissibility gating. -/
@[expose] def mkRawStepMeta {n m L : ℕ} (P : MKCKKSFloodParams n m L)
    (op : MKCKKSOp) (inputs : List (TrackedMeta L)) : Option (TrackedMeta L) :=
  let d := 2 ^ m
  match op, inputs with
  | .add, [u₁, u₂] =>
      if u₁.level = u₂.level then
        some ⟨u₁.level, u₁.msgBd + u₂.msgBd, u₁.errBd + u₂.errBd⟩
      else none
  | .neg, [u] => some u
  | .mulRescale, [u₁, u₂] =>
      if h : u₁.level = u₂.level ∧ 0 < u₁.level.val then
        let ℓ : Fin (L + 1) := ⟨u₁.level.val - 1, by omega⟩
        let q := P.moduli u₁.level
        let q' := P.moduli ℓ
        let eMul := d * (u₁.msgBd * u₂.errBd + u₂.msgBd * u₁.errBd + u₁.errBd * u₂.errBd) +
          mkRelinNoiseBound n d P.b P.ksLen P.secretBd P.auxBd P.kskBd P.kskBd P.kskBd
        some ⟨ℓ,
          (2 * q' * (d * u₁.msgBd * u₂.msgBd) + q) / (2 * q),
          max P.freshErrBd ((2 * q' * eMul + q * (2 + n * d * P.secretBd)) / (2 * q))⟩
      else none
  | _, _ => none

/-- Admissibility-gated metadata transition for `MKCKKSOp`. -/
@[expose] def mkStepMeta {n m L : ℕ} (P : MKCKKSFloodParams n m L)
    (op : MKCKKSOp) (inputs : List (TrackedMeta L)) : Option (TrackedMeta L) :=
  (mkRawStepMeta P op inputs).filter (mkAdmissibleMeta P)

/-- Semantic characterization of `mkStepMeta P op us = some info`. -/
@[simp] theorem mkStepMeta_some_iff {n m L : ℕ} {P : MKCKKSFloodParams n m L}
    {op : MKCKKSOp} {us : List (TrackedMeta L)} {info : TrackedMeta L} :
    mkStepMeta P op us = some info ↔
      mkRawStepMeta P op us = some info ∧ mkAdmissibleMeta P info = true :=
  Option.filter_eq_some_iff

/-- Plaintext semantics of `MKCKKSOp` on `Option`-wrapped admissible messages. -/
@[expose] def mkEvalPlain {n m L : ℕ} (P : MKCKKSFloodParams n m L)
    (op : MKCKKSOp) (inputs : List (Option (MKAdmissibleMsg P))) : Option (MKAdmissibleMsg P) :=
  match op, inputs with
  | .add, [some x₁, some x₂] =>
      match h : mkStepMeta P .add [x₁.info, x₂.info] with
      | some info =>
          have ⟨hr, hadm⟩ := mkStepMeta_some_iff.mp h
          some ⟨info, x₁.poly + x₂.poly, (fun i => by
            dsimp only [mkRawStepMeta] at hr
            split at hr
            · cases hr
              rw [Nat.cast_add, Negacyclic.coeffs_add, Pi.add_apply]
              exact (abs_add_le _ _).trans (add_le_add (x₁.bound i) (x₂.bound i))
            · cases hr), hadm⟩
      | none => none
  | .neg, [some x] =>
      match h : mkStepMeta P .neg [x.info] with
      | some info =>
          have ⟨hr, hadm⟩ := mkStepMeta_some_iff.mp h
          some ⟨info, -x.poly, (fun i => by
            dsimp only [mkRawStepMeta] at hr
            cases hr
            simpa only [Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg] using x.bound i), hadm⟩
      | none => none
  | .mulRescale, [some x₁, some x₂] =>
      match h : mkStepMeta P .mulRescale [x₁.info, x₂.info] with
      | some info =>
          have ⟨hr, hadm⟩ := mkStepMeta_some_iff.mp h
          some ⟨info, roundScalePoly (P.moduli info.level) (P.moduli x₁.info.level)
              (x₁.poly * x₂.poly), (fun i => by
            dsimp only [mkRawStepMeta] at hr
            split at hr
            · cases hr
              exact abs_roundScalePoly_le (P.moduli_pos x₁.info.level) i
                (Negacyclic.abs_mul_coeffs_le x₁.bound x₂.bound i)
            · cases hr), hadm⟩
      | none => none
  | _, _ => none

/-- Homomorphic ciphertext evaluation under `pk`, applying the exact same `mkStepMeta` gate as
`mkEvalPlain`. -/
@[expose] def mkEvalCt {n m L : ℕ} {C : Finset (Fin n)} (P : MKCKKSFloodParams n m L)
    (pk : MKCKKSPublicKey n (2 ^ m) L P.ksLen P.moduli C)
    (op : MKCKKSOp) (inputs : List (Option (MKLeveledCt n (2 ^ m) L P.moduli))) :
    Option (MKLeveledCt n (2 ^ m) L P.moduli) :=
  match op, inputs with
  | .add, [some c₁, some c₂] =>
      match mkStepMeta P .add [c₁.info, c₂.info] with
      | some info =>
          if h₁ : c₁.info.level = info.level then
            if h₂ : c₂.info.level = info.level then
              some ⟨info, (h₁ ▸ c₁.ct).add (h₂ ▸ c₂.ct)⟩
            else none
          else none
      | none => none
  | .neg, [some c] =>
      match mkStepMeta P .neg [c.info] with
      | some info =>
          if h : c.info.level = info.level then
            some ⟨info, MKCiphertext.mulConst (-1) (h ▸ c.ct)⟩
          else none
      | none => none
  | .mulRescale, [some c₁, some c₂] =>
      match mkStepMeta P .mulRescale [c₁.info, c₂.info] with
      | some info =>
          if h₂ : c₂.info.level = c₁.info.level then
            some ⟨info, mkCKKSMulRescale (P.moduli c₁.info.level) (P.moduli info.level)
              P.b (pk.crsA' c₁.info.level) (pk.rks c₁.info.level) c₁.ct (h₂ ▸ c₂.ct)⟩
          else none
      | none => none
  | _, _ => none

/-! ### 2. Scheme Definition, Ideal Simulator, and Invariants -/

/-- Leveled `n`-party noise-flooded Multi-Key CKKS `INDCPAD.ApproxHEScheme` over
`Option (MKAdmissibleMsg P)`. `PK` exposes the corrupt coalition `C`'s secret keys and auxiliary
randomness plus per-level CRS vectors and `MKRelinKey`s; `Out` pairs `centerLiftPoly`-lifted
combined decryption outputs with `C`'s semi-honest smudging coins. -/
@[expose] noncomputable def mkCKKSLeveledScheme {n m L : ℕ} (P : MKCKKSFloodParams n m L)
    (C : Finset (Fin n)) (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ (2 ^ m))) :
    ApproxHEScheme (Option (MKAdmissibleMsg P)) (Option (MKLeveledCt n (2 ^ m) L P.moduli))
      (MKCKKSPublicKey n (2 ^ m) L P.ksLen P.moduli C) (Fin n → Negacyclic ℤ (2 ^ m))
      MKCKKSOp (Option (Negacyclic ℤ (2 ^ m) × ((i : C) → Negacyclic ℤ (2 ^ m)))) where
  keyGen :=
    letI : ∀ ℓ : Fin (L + 1), NeZero (P.moduli ℓ) := fun ℓ => ⟨(P.moduli_pos ℓ).ne'⟩
    let errMat := PMF.iid (PMF.iid errorIntLaw P.ksLen) n
    (PMF.piFin fun _ : Fin n => secretLaw).bind fun s =>
      (PMF.piFin fun _ : Fin n => auxLaw).bind fun r =>
        (PMF.piFin fun ℓ : Fin (L + 1) =>
          PMF.uniformOfFintype (Fin P.ksLen → Negacyclic (ZMod (P.moduli ℓ)) (2 ^ m))).bind
          fun crsA =>
            (PMF.piFin fun ℓ : Fin (L + 1) =>
              PMF.uniformOfFintype (Fin P.ksLen → Negacyclic (ZMod (P.moduli ℓ)) (2 ^ m))).bind
              fun crsA' =>
                (PMF.piFin fun ℓ : Fin (L + 1) =>
                  mkRelinKeysLaw 1 P.b (crsA ℓ) (crsA' ℓ) s r errMat errMat errMat).map fun rks =>
                  ⟨⟨fun i : C => s i.val, fun i : C => r i.val, crsA, crsA', rks⟩, s⟩
  enc _ s msg :=
    match msg with
    | none => PMF.pure none
    | some x =>
        let _ : NeZero (P.moduli x.info.level) := ⟨(P.moduli_pos x.info.level).ne'⟩
        (PMF.uniformOfFintype
          (Fin n → Negacyclic (ZMod (P.moduli x.info.level)) (2 ^ m))).bind fun a =>
          errorIntLaw.map fun e =>
            some ⟨x.info, ⟨a, ∑ i : Fin n, a i * castPoly (s i) + castPoly (x.poly + e)⟩⟩
  evalPlain := mkEvalPlain P
  evalCt := mkEvalCt P
  dec s ct :=
    match ct with
    | none => PMF.pure none
    | some lct =>
        (mkMultiCombineReal 1 P.smudgeBd (fun _ : Fin 1 => lct.ct)
          (fun i => castPoly (s i)) C).map fun view =>
            some (centerLiftPoly (view 0).1, (view 0).2)

/-- Plaintext-only ideal decryption simulator for `mkCKKSLeveledScheme`, reusing
`mkMultiCombineSimLift` at `Q = 1`. -/
@[expose] noncomputable def mkCKKSLeveledIdealDec {n m L : ℕ} (P : MKCKKSFloodParams n m L)
    (C : Finset (Fin n)) (_pk : MKCKKSPublicKey n (2 ^ m) L P.ksLen P.moduli C)
    (msg : Option (MKAdmissibleMsg P)) :
    PMF (Option (Negacyclic ℤ (2 ^ m) × ((i : C) → Negacyclic ℤ (2 ^ m)))) :=
  match msg with
  | none => PMF.pure none
  | some x =>
      (mkMultiCombineSimLift (n := n) (Q := 1) 1 P.smudgeBd (fun _ => x.poly) C).map
        fun view => some (view 0)

/-- Well-formedness and `ℓ_∞` error-bound invariant for secret vector `s` and public key `pk`. -/
@[expose] def ValidMKKeys {n m L : ℕ} {C : Finset (Fin n)} (P : MKCKKSFloodParams n m L)
    (pk : MKCKKSPublicKey n (2 ^ m) L P.ksLen P.moduli C)
    (s : Fin n → Negacyclic ℤ (2 ^ m)) : Prop :=
  (∀ i p, |(s i).coeffs p| ≤ (P.secretBd : ℤ)) ∧
  ∃ r : Fin n → Negacyclic ℤ (2 ^ m),
    (∀ i p, |(r i).coeffs p| ≤ (P.auxBd : ℤ)) ∧
    ∀ ℓ i, ∃ eb ed ef : Fin P.ksLen → Negacyclic ℤ (2 ^ m),
      IsMKRelinKey 1 P.b (pk.crsA ℓ) (pk.crsA' ℓ) (castPoly (s i)) (castPoly (r i))
        (pk.rks ℓ i) eb ed ef ∧
      (∀ k p, |(eb k).coeffs p| ≤ (P.kskBd : ℤ)) ∧
      (∀ k p, |(ed k).coeffs p| ≤ (P.kskBd : ℤ)) ∧
      (∀ k p, |(ef k).coeffs p| ≤ (P.kskBd : ℤ))

/-- Phase-error tracking invariant pairing an optional admissible message with an optional leveled
multi-key ciphertext under secret vector `s`. -/
@[expose] def ValidMKPair {n m L : ℕ} (P : MKCKKSFloodParams n m L)
    (s : Fin n → Negacyclic ℤ (2 ^ m))
    (msg : Option (MKAdmissibleMsg P)) (ct : Option (MKLeveledCt n (2 ^ m) L P.moduli)) : Prop :=
  match msg, ct with
  | none, none => True
  | some x, some lct =>
      lct.info = x.info ∧
      ∃ e : Negacyclic ℤ (2 ^ m),
        lct.ct.phase (fun i => castPoly (s i)) = castPoly (x.poly + e) ∧
        ∀ p : Fin (2 ^ m), |e.coeffs p| ≤ (x.info.errBd : ℤ)
  | some _, none => False
  | none, some _ => False

private theorem validMKKeys_of_mem_support {n m L : ℕ} {C : Finset (Fin n)}
    (P : MKCKKSFloodParams n m L)
    {secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ (2 ^ m))}
    (hs : ∀ s ∈ secretLaw.support, ∀ p, |s.coeffs p| ≤ (P.secretBd : ℤ))
    (hr : ∀ r ∈ auxLaw.support, ∀ p, |r.coeffs p| ≤ (P.auxBd : ℤ))
    (hksk : ∀ e ∈ errorIntLaw.support, ∀ p, |e.coeffs p| ≤ (P.kskBd : ℤ))
    {kp : KeyPair (MKCKKSPublicKey n (2 ^ m) L P.ksLen P.moduli C) (Fin n → Negacyclic ℤ (2 ^ m))}
    (hkp : kp ∈ (mkCKKSLeveledScheme P C secretLaw auxLaw errorIntLaw).keyGen.support) :
    ValidMKKeys P kp.pk kp.sk := by
  dsimp only [mkCKKSLeveledScheme] at hkp
  supp_cases hkp with ⟨s, hs_mem, r, hr_mem, crsA, _, crsA', _, rks, hrks_mem, rfl⟩
  rw [PMF.mem_support_piFin_iff] at hs_mem hr_mem
  refine ⟨fun i => hs (s i) (hs_mem i), r, fun i => hr (r i) (hr_mem i), fun ℓ i => ?_⟩
  have hℓ : rks ℓ ∈ (mkRelinKeysLaw 1 P.b (crsA ℓ) (crsA' ℓ) s r
      (PMF.iid (PMF.iid errorIntLaw P.ksLen) n) (PMF.iid (PMF.iid errorIntLaw P.ksLen) n)
      (PMF.iid (PMF.iid errorIntLaw P.ksLen) n)).support := by
    have hm := (PMF.mem_support_map_iff (fun v => v ℓ) _ (rks ℓ)).mpr ⟨rks, hrks_mem, rfl⟩
    rwa [PMF.piFin_map_eval] at hm
  dsimp only [mkRelinKeysLaw] at hℓ
  supp_cases hℓ with ⟨eb, heb, ed, hed, ef, hef, hrk⟩
  have hbd {M : Fin n → Fin P.ksLen → Negacyclic ℤ (2 ^ m)}
      (hM : M ∈ (PMF.iid (PMF.iid errorIntLaw P.ksLen) n).support) (k : Fin P.ksLen) :
      ∀ p, |(M i k).coeffs p| ≤ (P.kskBd : ℤ) :=
    hksk _ ((PMF.mem_support_iid_iff _ _).mp ((PMF.mem_support_iid_iff _ _).mp hM i) k)
  refine ⟨eb i, ed i, ef i, ?_, hbd heb, hbd hed, hbd hef⟩
  dsimp only
  rw [hrk]
  exact isMKRelinKey_of_kskEncrypt 1 P.b (crsA ℓ) (crsA' ℓ) (castPoly (s i)) (castPoly (r i))
    (eb i) (ed i) (ef i)

/-! ### 3. Coefficientwise Phase Bounds, Correctness, and IND-CPA^D Simulation -/

/-- Standalone coefficientwise phase-error bound for `mkRescale` relative to
`roundScalePoly q' q p`: for `0 < q`, bounded secrets `s`, and bounded phase error `e`, the
rescaled multi-key ciphertext has integer phase `roundScalePoly q' q p + e'` with
`|e'_l| ≤ (2 * q' * E + q * (2 + n * d * B_s)) / (2 * q)`. -/
theorem mkRescale_roundScalePoly_phase_error_le {n d q q' B_s E : ℕ} [NeZero q]
    (s : Fin n → Negacyclic ℤ d) (ct : MKCiphertext n d q) (p e : Negacyclic ℤ d)
    (hs : ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ))
    (hph : ct.phase (fun i => castPoly (s i)) = castPoly (p + e))
    (he : ∀ l, |e.coeffs l| ≤ (E : ℤ)) :
    ∃ e' : Negacyclic ℤ d,
      (mkRescale q q' ct).phase (fun i => castPoly (q := q') (s i)) =
        castPoly (q := q') (roundScalePoly q' q p + e') ∧
      ∀ l : Fin d, |e'.coeffs l| ≤ (((2 * q' * E + q * (2 + n * d * B_s)) / (2 * q) : ℕ) : ℤ) :=
  by
  by_cases hd : d = 0
  · subst hd
    exact ⟨0, Negacyclic.ext (funext fun l => l.elim0), fun l => l.elim0⟩
  have hq_pos : 0 < q := NeZero.pos q
  obtain ⟨v', e_rs, hv'_ph, hv'_eq, he_rs, _⟩ :=
    mkRescale_phase_and_error_le (q' := q') hd s ct (p + e) hph
  refine ⟨v' - roundScalePoly q' q p, by rwa [add_sub_cancel], fun l =>
    abs_int_le_ediv_of_real_bound hq_pos ?_⟩
  have hveq := congrArg (fun x : Negacyclic ℝ d => x.coeffs l) hv'_eq
  simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, coeffs_mapPoly, Int.coe_castRingHom, Int.cast_add, mul_add] at hveq
  have hsum_s : ∑ i : Fin n, ∑ j : Fin d, |((s i).coeffs j : ℝ)| ≤ (n : ℝ) * d * B_s :=
    (Finset.sum_le_sum fun i _ => by
      simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_le_card_nsmul Finset.univ (fun j => |((s i).coeffs j : ℝ)|) B_s
          fun j _ => by exact_mod_cast hs i j).trans_eq (by simp [mul_assoc])
  have hcalc : 1 / 2 + ((q' : ℝ) / q) * E + (1 + (n : ℝ) * d * B_s) / 2 =
      ((2 * q' * E + q * (2 + n * d * B_s) : ℕ) : ℝ) / (2 * (q : ℝ)) := by
    push_cast
    field_simp
    ring
  rw [Negacyclic.coeffs_sub, Pi.sub_apply, Int.cast_sub, abs_le]
  constructor <;> linarith [abs_le.mp (abs_roundScalePoly_sub_le hq_pos q' p l),
    abs_le.mp (abs_scale_real_le (q := q) (q' := q') (he l)), abs_le.mp (he_rs l)]

/-- Coefficientwise phase-error bound for `mkCKKSMulRescale` relative to
`roundScalePoly q' q (p₁ * p₂)`. -/
theorem mkCKKSMulRescale_roundScalePoly_phase_error_le
    {n d q q' b ksLen B_s B_r B_ksk M₁ M₂ E₁ E₂ : ℕ} [NeZero q]
    (a a' : Fin ksLen → Negacyclic (ZMod q) d)
    (hq : q ≤ 2 ^ (ksLen * b)) (s r : Fin n → Negacyclic ℤ d)
    (rks : Fin n → MKRelinKey d q ksLen) (eb ed ef : Fin n → Fin ksLen → Negacyclic ℤ d)
    (hrk : ∀ i, IsMKRelinKey 1 b a a' (castPoly (s i)) (castPoly (r i)) (rks i)
      (eb i) (ed i) (ef i))
    (hs : ∀ i p, |(s i).coeffs p| ≤ (B_s : ℤ)) (hr : ∀ i p, |(r i).coeffs p| ≤ (B_r : ℤ))
    (heb : ∀ i k p, |(eb i k).coeffs p| ≤ (B_ksk : ℤ))
    (hed : ∀ i k p, |(ed i k).coeffs p| ≤ (B_ksk : ℤ))
    (hef : ∀ i k p, |(ef i k).coeffs p| ≤ (B_ksk : ℤ))
    (ct₁ ct₂ : MKCiphertext n d q) (p₁ p₂ e₁ e₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase (fun i => castPoly (s i)) = castPoly (p₁ + e₁))
    (hph₂ : ct₂.phase (fun i => castPoly (s i)) = castPoly (p₂ + e₂))
    (hm₁ : ∀ p, |p₁.coeffs p| ≤ (M₁ : ℤ)) (hm₂ : ∀ p, |p₂.coeffs p| ≤ (M₂ : ℤ))
    (he₁ : ∀ p, |e₁.coeffs p| ≤ (E₁ : ℤ)) (he₂ : ∀ p, |e₂.coeffs p| ≤ (E₂ : ℤ)) :
    let eMul := d * (M₁ * E₂ + M₂ * E₁ + E₁ * E₂) +
      mkRelinNoiseBound n d b ksLen B_s B_r B_ksk B_ksk B_ksk
    ∃ e' : Negacyclic ℤ d,
      (mkCKKSMulRescale q q' b a' rks ct₁ ct₂).phase (fun i => castPoly (q := q') (s i)) =
        castPoly (q := q') (roundScalePoly q' q (p₁ * p₂) + e') ∧
      ∀ p : Fin d, |e'.coeffs p| ≤ (((2 * q' * eMul + q * (2 + n * d * B_s)) / (2 * q) : ℕ) : ℤ) :=
  by
  intro eMul
  obtain ⟨e_ks, hks_ph, hks_bd⟩ := mkRelin_phase_and_noise_le hq a a' s r rks eb ed ef hrk
    hs hr heb hed hef (tensorMul ct₁ ct₂)
  let e_tot := p₁ * e₂ + p₂ * e₁ + e₁ * e₂ + e_ks
  have hmul_ph : (mkRelin b a' rks (tensorMul ct₁ ct₂)).phase (fun i => castPoly (s i)) =
      castPoly (p₁ * p₂ + e_tot) := by
    rw [hks_ph, phase_tensorMul, hph₁, hph₂, Nat.cast_one, one_smul, ← map_mul, ← map_add]
    exact congrArg castPoly (by
      dsimp only [e_tot]
      ring)
  have htot_bd (p : Fin d) : |e_tot.coeffs p| ≤ (eMul : ℤ) := by
    simp only [e_tot, eMul, Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add, Nat.cast_mul, abs_le]
    have h1 := abs_le.mp (Negacyclic.abs_mul_coeffs_le hm₁ he₂ p)
    have h2 := abs_le.mp (Negacyclic.abs_mul_coeffs_le hm₂ he₁ p)
    have h3 := abs_le.mp (Negacyclic.abs_mul_coeffs_le he₁ he₂ p)
    have h4 := abs_le.mp (hks_bd p)
    simp only [Nat.cast_mul] at h1 h2 h3
    constructor <;> linarith
  exact mkRescale_roundScalePoly_phase_error_le s (mkRelin b a' rks (tensorMul ct₁ ct₂))
    (p₁ * p₂) e_tot hs hmul_ph htot_bd

private theorem cast_mkCt_phase {n d L : ℕ} {moduli : Fin (L + 1) → ℕ}
    {ℓ₁ ℓ₂ : Fin (L + 1)} (h : ℓ₁ = ℓ₂) (s : Fin n → Negacyclic ℤ d)
    (ct : MKCiphertext n d (moduli ℓ₁)) (v : Negacyclic ℤ d)
    (hph : ct.phase (fun i => castPoly (s i)) = castPoly v) :
    (h ▸ ct).phase (fun i => castPoly (s i)) = castPoly v := by
  subst h
  exact hph

/-- Preservation of `ValidMKPair` across all operations in `MKCKKSOp`. -/
theorem validMKPair_eval {n m L : ℕ} {C : Finset (Fin n)} (P : MKCKKSFloodParams n m L)
    {pk : MKCKKSPublicKey n (2 ^ m) L P.ksLen P.moduli C} {s : Fin n → Negacyclic ℤ (2 ^ m)}
    (hpk : ValidMKKeys P pk s) (op : MKCKKSOp)
    (ms : List (Option (MKAdmissibleMsg P)))
    (cts : List (Option (MKLeveledCt n (2 ^ m) L P.moduli)))
    (h : List.Forall₂ (ValidMKPair P s) ms cts) :
    ValidMKPair P s (mkEvalPlain P op ms) (mkEvalCt P pk op cts) := by
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
  · cases op <;> trivial
  · rename_i a b
    cases a <;> cases b <;> try first | exact h1.elim | (cases op <;> trivial)
    rename_i x c
    cases op <;> dsimp only [mkEvalPlain, mkEvalCt] <;> try trivial
    split
    next info hs =>
      cases Option.some.inj (mkStepMeta_some_iff.mp hs).1
      rcases x with ⟨xi, xp, xb, xa⟩
      rcases c with ⟨ci, cct⟩
      obtain ⟨hl, e, hph, he⟩ := h1
      dsimp only at hl
      subst hl
      simp only [hs, ↓reduceDIte, ValidMKPair, true_and]
      refine ⟨-e, ?_, fun p => by
        simpa only [Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg] using he p⟩
      rw [MKCiphertext.phase_mulConst, hph, neg_one_mul, ← map_neg, neg_add]
    next hs => simp only [h1.1, hs, ValidMKPair]
  · rename_i a₁ b₁ a₂ b₂
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      try first | exact h1.elim | exact h2.elim | (cases op <;> trivial)
    rename_i x₁ x₂ c₁ c₂
    rcases x₁ with ⟨xi₁, xp₁, xb₁, xa₁⟩
    rcases x₂ with ⟨xi₂, xp₂, xb₂, xa₂⟩
    rcases c₁ with ⟨ci₁, cct₁⟩
    rcases c₂ with ⟨ci₂, cct₂⟩
    obtain ⟨hl₁, e₁, hp₁, he₁⟩ := h1
    obtain ⟨hl₂, e₂, hp₂, he₂⟩ := h2
    dsimp only at hl₁ hl₂
    subst hl₁
    subst hl₂
    cases op <;> dsimp only [mkEvalPlain, mkEvalCt] <;> first | trivial | split
    · next info hs =>
        obtain ⟨hl, hinfo⟩ := Option.ite_none_right_eq_some.mp (mkStepMeta_some_iff.mp hs).1
        cases hinfo
        have hlv₂ : ci₂.level = ci₁.level := hl.symm
        simp only [hs, hlv₂, ↓reduceDIte, ValidMKPair, true_and]
        exact ⟨e₁ + e₂,
          by rw [MKCiphertext.phase_add, hp₁, cast_mkCt_phase hlv₂ s cct₂ _ hp₂, ← map_add,
            add_add_add_comm],
          fun p => (abs_add_le _ _).trans (by exact_mod_cast add_le_add (he₁ p) (he₂ p))⟩
    · next hs => simp only [hs, ValidMKPair]
    · next info hs =>
        obtain ⟨⟨hl, _⟩, hinfo⟩ := Option.dite_none_right_eq_some.mp (mkStepMeta_some_iff.mp hs).1
        cases hinfo
        have hlv₂ : ci₂.level = ci₁.level := hl.symm
        simp only [hs, hlv₂, ↓reduceDIte, ValidMKPair, true_and]
        let _ : NeZero (P.moduli ci₁.level) := ⟨(P.moduli_pos ci₁.level).ne'⟩
        obtain ⟨hs_bd, r, hr_bd, hrks⟩ := hpk
        choose eb ed ef hrel heb hed hef using hrks ci₁.level
        obtain ⟨e', hph', hbd'⟩ := mkCKKSMulRescale_roundScalePoly_phase_error_le
          (pk.crsA ci₁.level) (pk.crsA' ci₁.level) (P.q_le_gadget _) s r
          (pk.rks ci₁.level) eb ed ef hrel hs_bd hr_bd heb hed hef
          cct₁ (hlv₂ ▸ cct₂) xp₁ xp₂ e₁ e₂ hp₁ (cast_mkCt_phase hlv₂ s cct₂ _ hp₂)
          xb₁ xb₂ he₁ he₂
        exact ⟨e', hph', fun p => (hbd' p).trans (Int.ofNat_le.mpr (le_max_right _ _))⟩
    · next hs => simp only [hs, ValidMKPair]
  · cases op <;> simp only [mkEvalPlain, mkEvalCt, ValidMKPair]

/-- Paired approximate correctness of `mkCKKSLeveledScheme`: every supported decryption output
`(yp, coins)` on a valid message/ciphertext pair satisfies coefficientwise error
`≤ x.info.errBd + n * P.smudgeBd` and `CKKS.decode` error
`≤ 2 ^ m * (x.info.errBd + n * P.smudgeBd) / Δ`. -/
theorem mkCKKSLeveledScheme_dec_error_le {n m L : ℕ} (P : MKCKKSFloodParams n m L)
    (C : Finset (Fin n)) (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (s : Fin n → Negacyclic ℤ (2 ^ m)) (x : MKAdmissibleMsg P)
    (lct : MKLeveledCt n (2 ^ m) L P.moduli) (hlv : lct.info.level = x.info.level)
    (e : Negacyclic ℤ (2 ^ m))
    (hph : lct.ct.phase (fun i => castPoly (s i)) = castPoly (x.poly + e))
    (he : ∀ p : Fin (2 ^ m), |e.coeffs p| ≤ (x.info.errBd : ℤ))
    {y : Option (Negacyclic ℤ (2 ^ m) × ((i : C) → Negacyclic ℤ (2 ^ m)))}
    (hy : y ∈ ((mkCKKSLeveledScheme P C secretLaw auxLaw errorIntLaw).dec s (some lct)).support) :
    ∃ (yp : Negacyclic ℤ (2 ^ m)) (coins : (i : C) → Negacyclic ℤ (2 ^ m)),
      y = some (yp, coins) ∧
      (∀ p : Fin (2 ^ m), |(yp - x.poly).coeffs p| ≤ (x.info.errBd : ℤ) + (n : ℤ) * P.smudgeBd) ∧
      (∀ {Δ : ℝ}, 0 < Δ → ∀ j : Fin (2 ^ m / 2),
        ‖CKKS.decode (pow_ne_zero m two_ne_zero) Δ yp j -
          CKKS.decode (pow_ne_zero m two_ne_zero) Δ x.poly j‖ ≤
          ((2 ^ m : ℕ) : ℝ) * ((x.info.errBd : ℝ) + (n : ℝ) * P.smudgeBd) / Δ) := by
  dsimp only [mkCKKSLeveledScheme, mkMultiCombineReal] at hy
  rw [PMF.mem_support_map_iff] at hy
  obtain ⟨view, hview, rfl⟩ := hy
  rw [PMF.piFin, PMF.mem_support_bind_iff] at hview
  obtain ⟨v0, hv0, hrest⟩ := hview
  rw [PMF.mem_support_map_iff] at hrest
  obtain ⟨_, _, hview_eq⟩ := hrest
  have hv0_eq : view 0 = v0 := by
    rw [← hview_eq]
    rfl
  rw [PMF.mem_support_map_iff] at hv0
  obtain ⟨e_sm, hsm, hv0_def⟩ := hv0
  have hsm_i (i : Fin n) (p : Fin (2 ^ m)) : |(e_sm i).coeffs p| ≤ (P.smudgeBd : ℤ) :=
    (mem_support_polyUniformPMF _ _ _).mp ((mem_support_piFintype_iff _ _).mp hsm i) p
  have hsum_bd (p : Fin (2 ^ m)) : |(∑ i : Fin n, e_sm i).coeffs p| ≤ (n : ℤ) * P.smudgeBd := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Negacyclic.abs_sum_coeffs_le Finset.univ e_sm p fun i _ => hsm_i i p
  have hnw (p : Fin (2 ^ m)) :
      |((x.poly + e - ∑ i : Fin n, e_sm i).coeffs p : ℝ)| < (P.moduli lct.info.level : ℝ) / 2 := by
    have hadm := (of_decide_eq_true x.admissible).2.2
    rw [hlv, Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Pi.sub_apply, Pi.add_apply,
      Int.cast_sub, Int.cast_add]
    cast_linarith [x.bound p, he p, hsum_bd p, hadm,
      abs_sub ((x.poly.coeffs p : ℝ) + (e.coeffs p : ℝ)) ((∑ i : Fin n, e_sm i).coeffs p : ℝ),
      abs_add_le (x.poly.coeffs p : ℝ) (e.coeffs p : ℝ)]
  have hcl : centerLiftPoly (view 0).1 = x.poly + e - ∑ i : Fin n, e_sm i := by
    rw [hv0_eq, ← hv0_def, mkCombine_eq, hph, Nat.cast_one, one_smul, ← map_sub]
    exact CKKS.centerLiftPoly_castPoly_eq_of_real hnw
  have hcoeff (p : Fin (2 ^ m)) :
      |(centerLiftPoly (view 0).1 - x.poly).coeffs p| ≤
        (x.info.errBd : ℤ) + (n : ℤ) * P.smudgeBd := by
    rw [hcl, show x.poly + e - ∑ i : Fin n, e_sm i - x.poly = e - ∑ i : Fin n, e_sm i by ring,
      Negacyclic.coeffs_sub, Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add (he p) (hsum_bd p))
  refine ⟨centerLiftPoly (view 0).1, (view 0).2, rfl, hcoeff, fun hΔ j => ?_⟩
  rw [CKKS.decode_apply, CKKS.decode_apply, ← CKKS.embedInt_apply, ← CKKS.embedInt_apply,
    ← mul_sub, ← Pi.sub_apply, ← map_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hΔ, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right
    (CKKS.norm_embedInt_le _ _ (fun p => by exact_mod_cast hcoeff p) j) hΔ.le

/-- Per-query statistical-simulation bound for `mkCKKSLeveledScheme.dec` against
`mkCKKSLeveledIdealDec`: for any proper corrupt coalition `C ≠ Finset.univ` and any valid
message/ciphertext pair, real and ideal decryption distributions are `CloseTo` within
`(2 ^ m * x.info.errBd) / (2 * P.smudgeBd + 1)`, independent of `n`. -/
theorem closeTo_mkCKKSLeveledDec_ideal {n m L : ℕ} (P : MKCKKSFloodParams n m L)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (pk : MKCKKSPublicKey n (2 ^ m) L P.ksLen P.moduli C)
    (s : Fin n → Negacyclic ℤ (2 ^ m)) (x : MKAdmissibleMsg P)
    (lct : MKLeveledCt n (2 ^ m) L P.moduli) (hlv : lct.info.level = x.info.level)
    (e : Negacyclic ℤ (2 ^ m))
    (hph : lct.ct.phase (fun i => castPoly (s i)) = castPoly (x.poly + e))
    (he : ∀ p : Fin (2 ^ m), |e.coeffs p| ≤ (x.info.errBd : ℤ)) :
    CloseTo ((mkCKKSLeveledScheme P C secretLaw auxLaw errorIntLaw).dec s (some lct))
      (mkCKKSLeveledIdealDec P C pk (some x))
      ((((2 ^ m * x.info.errBd : ℕ) : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0) : ℝ≥0)) := by
  have hclose := (mkMultiCombine_closeTo_of_ne_univ_lift (n := n) (Q := 1)
    (B_sm := P.smudgeBd) 1 (fun _ => lct.ct) (fun i => castPoly (s i))
    (fun _ => x.poly) (fun _ => e) (fun _ => x.info.msgBd) (fun _ => x.info.errBd)
    (fun _ => by simpa only [Nat.cast_one, one_smul, map_add] using hph)
    (fun _ => x.bound) (fun _ => he)
    (fun _ => by
      have := (of_decide_eq_true x.admissible).2.2
      rw [one_mul, hlv]
      omega)
    C hC).map fun view => some (view 0)
  simpa only [mkCKKSLeveledScheme, mkCKKSLeveledIdealDec, _root_.PMF.map_comp,
    Function.comp_def, Fin.sum_univ_one] using hclose

/-- Concrete multi-party `IND-CPA^D` statistical-simulation bound for leveled Multi-Key CKKS:
for any proper corrupt coalition `C ≠ Finset.univ` and any `q_D`-decryption-query adversary `A`,
`indCPADAdvantage` is bounded by `indCPADSimAdvantage` plus
`2 * q_D * ((2 ^ m * P.maxErrBd) / (2 * P.smudgeBd + 1))` (with per-query flooding distance
independent of `n`). This is a statistical-simulation step, not an end-to-end computational
`IND-CPA^D` theorem; see `## Scope`. -/
theorem indCPADAdvantage_mkCKKSLeveledScheme_le {n m L : ℕ} (P : MKCKKSFloodParams n m L)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (hs : ∀ s ∈ secretLaw.support, ∀ p, |s.coeffs p| ≤ (P.secretBd : ℤ))
    (hr : ∀ r ∈ auxLaw.support, ∀ p, |r.coeffs p| ≤ (P.auxBd : ℤ))
    (hfresh : ∀ e ∈ errorIntLaw.support, ∀ p, |e.coeffs p| ≤ (P.freshErrBd : ℤ))
    (hksk : ∀ e ∈ errorIntLaw.support, ∀ p, |e.coeffs p| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary (Option (MKAdmissibleMsg P)) (Option (MKLeveledCt n (2 ^ m) L P.moduli))
      (MKCKKSPublicKey n (2 ^ m) L P.ksLen P.moduli C) MKCKKSOp
      (Option (Negacyclic ℤ (2 ^ m) × ((i : C) → Negacyclic ℤ (2 ^ m)))))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (mkCKKSLeveledScheme P C secretLaw auxLaw errorIntLaw) A ≤
      indCPADSimAdvantage (mkCKKSLeveledScheme P C secretLaw auxLaw errorIntLaw)
        (mkCKKSLeveledIdealDec P C) A +
      2 * (q_D : ℝ≥0) * (((2 ^ m : ℝ≥0) * P.maxErrBd) / (2 * P.smudgeBd + 1 : ℝ≥0)) := by
  let δ : ℝ≥0 := ((2 ^ m : ℝ≥0) * P.maxErrBd) / (2 * P.smudgeBd + 1 : ℝ≥0)
  exact indCPADAdvantage_le_sim_add_two_mul
    (mkCKKSLeveledScheme P C secretLaw auxLaw errorIntLaw) (mkCKKSLeveledIdealDec P C)
    (fun pk s b st => ValidMKKeys P pk s ∧
      ∀ entry ∈ st.entries, ValidMKPair P s (if b then entry.msg1 else entry.msg0) entry.ct) δ
    ⟨fun _ kp hkp => ⟨validMKKeys_of_mem_support P hs hr hksk hkp, fun _ hm => by simp at hm⟩,
     fun b kp _ st m₀ m₁ ct hst hct => ⟨hst.1, fun entry hmem =>
       (List.mem_append.mp hmem).elim (hst.2 entry) fun h => by
         rw [List.mem_singleton.mp h]
         match hm : (if b then m₁ else m₀) with
         | none =>
           rw [hm] at hct
           exact (PMF.mem_support_pure_iff _ _).mp hct ▸ trivial
         | some x =>
           rw [hm] at hct
           dsimp only [mkCKKSLeveledScheme] at hct
           supp_cases hct with ⟨a, e, he, rfl⟩
           exact ⟨rfl, e, by simp [MKCiphertext.phase], fun p =>
             (hfresh e he p).trans (Int.ofNat_le.mpr (of_decide_eq_true x.admissible).1)⟩⟩,
     fun b kp _ st op idxs es hst hmap => ⟨hst.1, fun entry hmem =>
       (List.mem_append.mp hmem).elim (hst.2 entry) fun h => by
         rw [List.mem_singleton.mp h]
         dsimp only [mkCKKSLeveledScheme]
         rw [show (if b then mkEvalPlain P op (es.map INDCPADEntry.msg1)
             else mkEvalPlain P op (es.map INDCPADEntry.msg0)) =
             mkEvalPlain P op (es.map fun e => if b then e.msg1 else e.msg0) by cases b <;> rfl]
         exact validMKPair_eval P hst.1 op _ _ (List.forall₂_map_left_iff.mpr
           (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun e he =>
             hst.2 e (mem_of_mapM_getElem? hmap e he))))⟩,
     fun b kp _ st idx entry hst hidx heq => by
       have hvp := hst.2 entry (List.mem_of_getElem? hidx)
       rw [show (if b then entry.msg1 else entry.msg0) = entry.msg0 by cases b <;> simp [heq]]
         at hvp
       match hm : entry.msg0, hc : entry.ct with
       | none, none => exact (CloseTo.refl _).mono zero_le
       | some _, none | none, some _ => exact (hm ▸ hc ▸ hvp).elim
       | some x, some lct =>
         obtain ⟨hlv, e, hph, he⟩ := hm ▸ hc ▸ hvp
         exact (closeTo_mkCKKSLeveledDec_ideal P C hC secretLaw auxLaw errorIntLaw kp.pk kp.sk x
           lct (congrArg TrackedMeta.level hlv) e hph he).mono <| ENNReal.coe_le_coe.mpr <| by
           simpa only [δ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
             div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ≥0).mpr
               (Nat.mul_le_mul_left (2 ^ m) (of_decide_eq_true x.admissible).2.1)) zero_le⟩ A hq

/-! ### 4. Concrete Non-Vacuous and Boundary Witnesses -/

private def witParams : MKCKKSFloodParams 2 1 1 where
  moduli := ![262144, 16777216]
  moduli_pos := fun ℓ => by fin_cases ℓ <;> decide
  b := 8
  ksLen := 3
  q_le_gadget := fun ℓ => by fin_cases ℓ <;> decide
  secretBd := 1
  auxBd := 1
  freshErrBd := 1
  kskBd := 1
  freshMsgBd := 16
  maxErrBd := 1024
  smudgeBd := 16384

private def witMsg0 : MKAdmissibleMsg witParams :=
  ⟨mkFreshMeta witParams, Negacyclic.ofCoeffs ![16, 3],
    fun i => by fin_cases i <;> decide, by decide⟩

private def witMsg1 : MKAdmissibleMsg witParams :=
  ⟨mkFreshMeta witParams, Negacyclic.ofCoeffs ![8, 5],
    fun i => by fin_cases i <;> decide, by decide⟩

-- Witness 1: `n = 2, m = 1, L = 1, C = {0}` with distinct nonconstant equal-metadata messages,
-- leveled chain `mulRescale` (`1 → 0`) then `add` whose left/right evaluated plaintexts agree and
-- are `some`, and a 2-decryption-query adversary inspecting a decrypted coefficient
-- (`2 * q_D * δ < 1 / 4 < 1`).
private example :
    let C : Finset (Fin 2) := {0}
    let law := polyUniformPMF 2 1
    let A : INDCPADAdversary (Option (MKAdmissibleMsg witParams))
        (Option (MKLeveledCt 2 2 1 witParams.moduli))
        (MKCKKSPublicKey 2 2 1 witParams.ksLen witParams.moduli C) MKCKKSOp
        (Option (Negacyclic ℤ 2 × ((i : C) → Negacyclic ℤ 2))) :=
      fun _ => do
        let _ ← ProbOracleComp.query (INDCPADQuery.enc (some witMsg0) (some witMsg1))
        let _ ← ProbOracleComp.query (INDCPADQuery.enc (some witMsg1) (some witMsg0))
        let _ ← ProbOracleComp.query (INDCPADQuery.eval MKCKKSOp.mulRescale [0, 1])
        let _ ← ProbOracleComp.query (INDCPADQuery.eval MKCKKSOp.add [2, 2])
        let _ ← ProbOracleComp.query (INDCPADQuery.dec 2)
        let d ← ProbOracleComp.query (INDCPADQuery.dec 3)
        return match d with | some (some (yp, _)) => decide (0 < yp.coeffs 0) | _ => false
    let u0 := mkFreshMeta witParams
    let u1 := mkStepMeta witParams .mulRescale [u0, u0]
    let u2 := u1.bind fun u => mkStepMeta witParams .add [u, u]
    witMsg0 ≠ witMsg1 ∧ witMsg0.info = witMsg1.info ∧
    witMsg0.poly.coeffs 1 ≠ 0 ∧ witMsg1.poly.coeffs 1 ≠ 0 ∧
    u1 = some ⟨0, 8, 482⟩ ∧ u2 = some ⟨0, 16, 964⟩ ∧
    (∃ xm xa,
      mkEvalPlain witParams .mulRescale [some witMsg0, some witMsg1] = some xm ∧
      mkEvalPlain witParams .mulRescale [some witMsg1, some witMsg0] = some xm ∧
      mkEvalPlain witParams .add [some xm, some xm] = some xa) ∧
    2 * (2 : ℝ≥0) * (((2 ^ 1 : ℝ≥0) * witParams.maxErrBd) /
      (2 * witParams.smudgeBd + 1 : ℝ≥0)) < 1 / 4 ∧
    indCPADAdvantage (mkCKKSLeveledScheme witParams C law law law) A ≤
      indCPADSimAdvantage (mkCKKSLeveledScheme witParams C law law law)
        (mkCKKSLeveledIdealDec witParams C) A +
      2 * (2 : ℝ≥0) * (((2 ^ 1 : ℝ≥0) * witParams.maxErrBd) /
        (2 * witParams.smudgeBd + 1 : ℝ≥0)) := by
  intro C law A u0 u1 u2
  have hC : C ≠ Finset.univ := by decide
  have hne : witMsg0 ≠ witMsg1 := fun h => by
    have := congrArg (fun x => x.poly.coeffs 0) h
    simp [witMsg0, witMsg1] at this
  have hagree : ∃ xm xa,
      mkEvalPlain witParams .mulRescale [some witMsg0, some witMsg1] = some xm ∧
      mkEvalPlain witParams .mulRescale [some witMsg1, some witMsg0] = some xm ∧
      mkEvalPlain witParams .add [some xm, some xm] = some xa := by
    have hs1 : mkStepMeta witParams .mulRescale [witMsg0.info, witMsg1.info] =
        some ⟨0, 8, 482⟩ := by decide
    obtain ⟨xm, hxm_eq, hxm_info⟩ : ∃ xm,
        mkEvalPlain witParams .mulRescale [some witMsg0, some witMsg1] = some xm ∧
        xm.info = ⟨0, 8, 482⟩ := by
      dsimp only [mkEvalPlain]
      split
      · next _ h => exact ⟨_, rfl, Option.some.inj (h.symm.trans hs1)⟩
      · next h => cases h.symm.trans hs1
    have h10 : mkEvalPlain witParams .mulRescale [some witMsg1, some witMsg0] = some xm := by
      rw [← hxm_eq]
      dsimp only [mkEvalPlain]
      simp only [witMsg0, witMsg1, mkFreshMeta, mul_comm]
    have hs2 : mkStepMeta witParams .add [xm.info, xm.info] = some ⟨0, 16, 964⟩ := by
      rw [hxm_info]
      decide
    obtain ⟨xa, hxa⟩ : ∃ xa, mkEvalPlain witParams .add [some xm, some xm] = some xa := by
      dsimp only [mkEvalPlain]
      split
      · exact ⟨_, rfl⟩
      · next h => cases h.symm.trans hs2
    exact ⟨xm, xa, hxm_eq, h10, hxa⟩
  have hlaw : ∀ p ∈ law.support, ∀ i : Fin 2, |p.coeffs i| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have hq : DecQueryBounded A 2 := fun _ => by
    let sp := indCPADSpec (Option (MKAdmissibleMsg witParams))
      (Option (MKLeveledCt 2 2 1 witParams.moduli)) MKCKKSOp
      (Option (Negacyclic ℤ 2 × ((i : C) → Negacyclic ℤ 2)))
    simpa only [decQueryCost_enc, decQueryCost_eval, decQueryCost_dec] using
      (ProbOracleComp.isCostBounded_query (spec := sp) decQueryCost
        (INDCPADQuery.enc (some witMsg0) (some witMsg1))).bind fun _ =>
        (ProbOracleComp.isCostBounded_query (spec := sp) decQueryCost
          (INDCPADQuery.enc (some witMsg1) (some witMsg0))).bind fun _ =>
          (ProbOracleComp.isCostBounded_query (spec := sp) decQueryCost
            (INDCPADQuery.eval MKCKKSOp.mulRescale [0, 1])).bind fun _ =>
            (ProbOracleComp.isCostBounded_query (spec := sp) decQueryCost
              (INDCPADQuery.eval MKCKKSOp.add [2, 2])).bind fun _ =>
              (ProbOracleComp.isCostBounded_query (spec := sp) decQueryCost
                (INDCPADQuery.dec 2)).bind fun _ =>
                (ProbOracleComp.isCostBounded_query (spec := sp) decQueryCost
                  (INDCPADQuery.dec 3)).bind fun d =>
                  OracleComp.IsCostBounded.pure _ 0
  exact ⟨hne, rfl, by decide, by decide, by decide, by decide, hagree, by norm_num [witParams],
    by simpa only [Nat.cast_ofNat] using
      indCPADAdvantage_mkCKKSLeveledScheme_le witParams C hC law law law hlaw hlaw hlaw hlaw A hq⟩

-- Witness 2 (paired `mkCKKSLeveledScheme_dec_error_le` after `mulRescale` + rejection checks):
-- nonzero distinct secrets, nonzero masks, nonzero fresh and relin errors, verifying both
-- coefficientwise and `CKKS.decode` error bounds for every supported output, plus level-`0`
-- `mulRescale` rejection and mismatched-level `add` rejection.
private example :
    let C : Finset (Fin 2) := {0}
    let law := polyUniformPMF 2 1
    let s : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, -1], Negacyclic.ofCoeffs ![0, 1]]
    let a : Fin 2 → Negacyclic (ZMod (witParams.moduli (Fin.last 1))) 2 :=
      ![Negacyclic.ofCoeffs ![3, 1], Negacyclic.ofCoeffs ![5, 2]]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
    let crsA : ∀ ℓ : Fin 2, Fin 3 → Negacyclic (ZMod (witParams.moduli ℓ)) 2 :=
      fun _ _ => Negacyclic.ofCoeffs ![2, 1]
    let rks : ∀ ℓ : Fin 2, Fin 2 → MKRelinKey 2 (witParams.moduli ℓ) 3 := fun ℓ i =>
      { bVec := fun k =>
          ((kskEncrypt 8 (castPoly (s i)) 0 (crsA ℓ) fun _ => ((1 : ℕ) : ℤ) • e).entries k).body
        dVec := fun k =>
          ((kskEncrypt 8 (castPoly (s i)) (castPoly (s i)) (crsA ℓ)
            fun _ => ((1 : ℕ) : ℤ) • e).entries k).body
        fVec := fun k =>
          ((kskEncrypt 8 (castPoly (s i)) (castPoly (s i)) (crsA ℓ)
            fun _ => ((1 : ℕ) : ℤ) • e).entries k).body }
    let pk : MKCKKSPublicKey 2 2 1 3 witParams.moduli C :=
      ⟨fun i => s i.val, fun i => s i.val, crsA, crsA, rks⟩
    let ct0 : MKLeveledCt 2 2 1 witParams.moduli :=
      ⟨mkFreshMeta witParams,
        ⟨a, ∑ i : Fin 2, a i * castPoly (s i) + castPoly (witMsg0.poly + e)⟩⟩
    let uLow : TrackedMeta 1 := ⟨0, 4, 1⟩
    s 0 ≠ s 1 ∧
    mkStepMeta witParams .mulRescale [uLow, uLow] = none ∧
    mkStepMeta witParams .add [uLow, mkFreshMeta witParams] = none ∧
    ∃ x1 ct1,
      mkEvalPlain witParams .mulRescale [some witMsg0, some witMsg0] = some x1 ∧
      mkEvalCt witParams pk .mulRescale [some ct0, some ct0] = some ct1 ∧
      ∀ y ∈ ((mkCKKSLeveledScheme witParams C law law law).dec s (some ct1)).support,
        ∃ yp coins, y = some (yp, coins) ∧
          (∀ p : Fin 2, |(yp - x1.poly).coeffs p| ≤ (x1.info.errBd : ℤ) + 2 * 16384) ∧
          (∀ {Δ : ℝ}, 0 < Δ → ∀ j : Fin (2 ^ 1 / 2),
            ‖CKKS.decode (pow_ne_zero 1 two_ne_zero) Δ yp j -
              CKKS.decode (pow_ne_zero 1 two_ne_zero) Δ x1.poly j‖ ≤
              ((2 ^ 1 : ℕ) : ℝ) * ((x1.info.errBd : ℝ) + (2 : ℝ) * 16384) / Δ) := by
  intro C law s a e crsA rks pk ct0 uLow
  have he : ∀ p : Fin 2, |e.coeffs p| ≤ (1 : ℤ) := fun p => by fin_cases p <;> decide
  have hpk : ValidMKKeys witParams pk s :=
    ⟨fun i p => by fin_cases i <;> fin_cases p <;> decide,
     s, fun i p => by fin_cases i <;> fin_cases p <;> decide,
     fun ℓ i => ⟨fun _ => e, fun _ => e, fun _ => e,
       isMKRelinKey_of_kskEncrypt 1 8 (crsA ℓ) (crsA ℓ) (castPoly (s i)) (castPoly (s i)) _ _ _,
       fun _ => he, fun _ => he, fun _ => he⟩⟩
  have hv0 : ValidMKPair witParams s (some witMsg0) (some ct0) :=
    ⟨rfl, e, by
      dsimp only [ct0, MKCiphertext.phase]
      exact add_sub_cancel_left _ _, he⟩
  have hv1 := validMKPair_eval witParams hpk .mulRescale [some witMsg0, some witMsg0]
    [some ct0, some ct0] (List.Forall₂.cons hv0 (List.Forall₂.cons hv0 List.Forall₂.nil))
  have hstep : mkStepMeta witParams .mulRescale [witMsg0.info, witMsg0.info] =
      some ⟨0, 8, 482⟩ := by decide
  refine ⟨by decide, by decide, by decide, ?_⟩
  cases hp : mkEvalPlain witParams .mulRescale [some witMsg0, some witMsg0] with
  | none =>
    dsimp only [mkEvalPlain] at hp
    split at hp
    · cases hp
    · next hs =>
        rw [hstep] at hs
        cases hs
  | some x1 =>
    cases hc : mkEvalCt witParams pk .mulRescale [some ct0, some ct0] with
    | none =>
        rw [hp, hc] at hv1
        exact hv1.elim
    | some ct1 =>
      rw [hp, hc] at hv1
      obtain ⟨hlv, e1, hph1, he1⟩ := hv1
      exact ⟨x1, ct1, rfl, rfl, fun y hy_mem =>
        mkCKKSLeveledScheme_dec_error_le witParams C law law law s x1 ct1
          (congrArg TrackedMeta.level hlv) e1 hph1 he1 hy_mem⟩

-- Witness 3 (`C = ∅`, `q_D = 0` boundary): empty corrupt coalition (all parties honest) with a
-- zero-decryption-query adversary collapses the statistical-simulation slack to `0`.
private example :
    let C : Finset (Fin 2) := ∅
    let law := polyUniformPMF 2 1
    let A : INDCPADAdversary (Option (MKAdmissibleMsg witParams))
        (Option (MKLeveledCt 2 2 1 witParams.moduli))
        (MKCKKSPublicKey 2 2 1 witParams.ksLen witParams.moduli C) MKCKKSOp
        (Option (Negacyclic ℤ 2 × ((i : C) → Negacyclic ℤ 2))) :=
      fun _ => pure true
    indCPADAdvantage (mkCKKSLeveledScheme witParams C law law law) A ≤
      indCPADSimAdvantage (mkCKKSLeveledScheme witParams C law law law)
        (mkCKKSLeveledIdealDec witParams C) A + 0 := by
  intro C law A
  have hC : C ≠ Finset.univ := by decide
  have hlaw : ∀ p ∈ law.support, ∀ i : Fin 2, |p.coeffs i| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have hq : DecQueryBounded A 0 := fun _ => by
    exact OracleComp.IsCostBounded.pure true 0
  simpa only [Nat.cast_zero, mul_zero, zero_mul] using
    indCPADAdvantage_mkCKKSLeveledScheme_le witParams C hC law law law hlaw hlaw hlaw hlaw A hq

end Cslib.Crypto.RLWE.MultiKey
