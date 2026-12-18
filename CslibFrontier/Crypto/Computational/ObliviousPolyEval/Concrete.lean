/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Computational.ObliviousPolyEval.Security
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Probability.LinearCombination
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security, finite-control reduction bounds, and sharpness for Naor–Pinkas OPE

Establishes explicit concrete security surfaces, a `< 1` parameter-regime criterion, finite-control
reduction overhead lifts (`WithinOPEExpControl` to `WithinDDHControl`), asymptotic recovery, and
certified concrete sharpness separations across all protocol layers of
`CslibFrontier.Crypto.Computational.ObliviousPolyEval.Security` (Naor–Pinkas, STOC 1999 / SICOMP
2006; [BonehShoup2023]):

1. **Unconditional statistical concrete bounds:**
   `opeOTHybridSenderPrivacy_indistinguishableWithin` (semi-honest OT-hybrid sender privacy),
   `opeLocalReceiverPrivacy_indistinguishableWithin` (`≤ k`-row local receiver privacy requiring
   `k n < (pts n d).length` and distinct nonzero points on `(setup n).support`), and
   `opeExpReceiverKeysPrivacy_indistinguishableWithin` (OT choice-bit privacy) certify explicit
   `(2 * dR) / 2 ^ n`, `(4 * k) / 2 ^ n`, and `(2 * m) / 2 ^ n` concrete
   `Game.IndistinguishableWithin` bounds against unbounded distinguishers.
2. **Plain-model finite-control reduction overhead & semi-honest `OPEExpSenderPrivacy`:**
   `WithinOPEExpControl` assigns separate finite-control `Encryption.StageControlProfile`
   resources `(choose, guess)` to two-stage `OPEExpSenderAdversary` attackers.
   `exists_withinControlProfile_opeExpToDDHDistinguisher` proves that `opeExpToDDHDistinguisher`
   preserves finite control inside `PrimeOrderGroupFamily.WithinDDHControl` with additive
   tape/state constants and polynomial step schedule `Encryption.twoStageWrapperSteps`
   independent of the adversary and `n`. `opeExpSender_indistinguishableWithin_of_control` and
   `opeExpSender_indistinguishableWithin_of_control_of_order_ge` yield explicit concrete security
   bounds (with constants hoisted outside `setup`, `qMin`, and `εDDH`) and
   `opeExpOrderConcreteError_lt_one_of_bounds`, and `ddh_opeExpSenderPrivacy_of_controlWithin`
   recovers asymptotic `OPEExpSenderPrivacy` from single-stage `WithinDDHControl`.
3. **Certified concrete sharpness & necessity separations:**
   * `advantage_opeOTHybridLowDeg_eq_one` and
     `not_opeOTHybridSenderPrivacy_indistinguishableWithin_of_maskDeg_zero` refute semi-honest
     OT-hybrid sender privacy with exact advantage `1` at `dR = 0 < dP * k = 1 * 1`.
   * `advantage_opeChaffTable_full_ge` and
     `not_opeLocalReceiverPrivacy_indistinguishableWithin_of_card_succ` upgrade
     `opeChaffTable_full_ne_of_ne` to a quantitative `k + 1`-row Lagrange distinguishing bound
     `1 - (2 ^ (k + 1) - 1) / q - (k + 1) / 2 ^ n`.
   * `advantage_opeExpSenderGame_zeroBranch_ge` and
     `not_opeExpSender_indistinguishableWithin_const` certify a concrete fixed-group
     `WithinOPEExpControl` attacker achieving advantage at least `(q - 1) / q ^ 2 - 3 / 2 ^ n`.

These theorems are original standalone concrete-security, finite-control reduction, and sharpness
formalizations in this library's `PrimeOrderGroupFamily` / `Game.IndistinguishableWithin`
framework following Naor–Pinkas (STOC 1999; SICOMP 2006); no proceedings page or theorem locators
are claimed.

## Main definitions

* `Cslib.Crypto.ObliviousPolyEval.opeOTHybridConcreteError`,
  `Cslib.Crypto.ObliviousPolyEval.opeLocalReceiverConcreteError`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpReceiverKeysConcreteError`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpConcreteError`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpOrderConcreteError`: explicit concrete error bounds.
* `Cslib.Crypto.ObliviousPolyEval.WithinOPEExpControl`: two-stage finite-control admissibility
  predicate for plain-model `OPEExpSenderAdversary` attackers.
* `Cslib.Crypto.ObliviousPolyEval.opeOTHybridLowDegDistinguisher`,
  `Cslib.Crypto.ObliviousPolyEval.opeFullChaffLagrangeDistinguisher`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpZeroBranchChoice`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpEmptyOTPair`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpZeroBranchDistinguisher`: explicit separation
  distinguishers and concrete fixed-group witness.

## Main results

* `Cslib.Crypto.ObliviousPolyEval.opeOTHybridSenderPrivacy_indistinguishableWithin`,
  `Cslib.Crypto.ObliviousPolyEval.opeLocalReceiverPrivacy_indistinguishableWithin`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpReceiverKeysPrivacy_indistinguishableWithin`: concrete
  unconditional `Game.IndistinguishableWithin` bounds.
* `Cslib.Crypto.ObliviousPolyEval.exists_withinControlProfile_opeExpToDDHDistinguisher`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpSender_indistinguishableWithin_of_control`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpSender_indistinguishableWithin_of_control_of_order_ge`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpOrderConcreteError_lt_one_of_bounds`,
  `Cslib.Crypto.ObliviousPolyEval.ddh_opeExpSenderPrivacy_of_controlWithin`: finite-control DDH
  reduction transfer, `< 1` regime criterion, and asymptotic recovery.
* `Cslib.Crypto.ObliviousPolyEval.advantage_opeOTHybridLowDeg_eq_one`,
  `ObliviousPolyEval.not_opeOTHybridSenderPrivacy_indistinguishableWithin_of_maskDeg_zero`,
  `Cslib.Crypto.ObliviousPolyEval.advantage_opeChaffTable_full_ge`,
  `Cslib.Crypto.ObliviousPolyEval.not_opeLocalReceiverPrivacy_indistinguishableWithin_of_card_succ`,
  `Cslib.Crypto.ObliviousPolyEval.advantage_opeExpSenderGame_zeroBranch_ge`,
  `Cslib.Crypto.ObliviousPolyEval.not_opeExpSender_indistinguishableWithin_const_at`,
  `Cslib.Crypto.ObliviousPolyEval.not_opeExpSender_indistinguishableWithin_const`: quantitative
  sharpness bounds and refutations.

## References

* M. Naor, B. Pinkas, *Oblivious Polynomial Evaluation*, STOC 1999 / *SIAM J. Comput.* 2006.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023].
-/

namespace Cslib.Crypto.ObliviousPolyEval

open Cslib Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

attribute [local fun_prop]
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_secParam_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_groupParameters_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_leftPublic_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_rightPublic_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_candidateShared_polyTime
  Cslib.Crypto.ObliviousPolyEval.encOPEExpSenderGuessIn_mk_polyTime

public section

/-! ### Section 1: Concrete unconditional statistical security bounds -/

/-- Explicit concrete OT-hybrid sender-privacy statistical error `(2 * dR : ℝ≥0) / 2 ^ n`. -/
@[expose] noncomputable def opeOTHybridConcreteError (dR n : ℕ) : ℝ≥0 :=
  ((2 * dR : ℕ) : ℝ≥0) / 2 ^ n

/-- **Concrete unconditional semi-honest OT-hybrid sender privacy:** an original standalone concrete
bound in this library's framework following Naor–Pinkas (STOC 1999; SICOMP 2006), without
claiming a cited theorem locator. Against arbitrary (unbounded) distinguishers `D`, the semi-honest
OT-hybrid receiver view `opeOTHybridReceiverView` (honest chaff pairs and OT selections from the
chosen coins) and `opeSimEvalView` are concretely indistinguishable within error
`opeOTHybridConcreteError (dR n) n = (2 * dR n : ℝ≥0) / 2 ^ n` whenever the degree and input
length bounds hold on `(setup n).support`. -/
theorem opeOTHybridSenderPrivacy_indistinguishableWithin (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (dP k dR : ℕ → ℕ) (hdeg : ∀ n, dP n * k n ≤ dR n)
    (pCoeffs sTail pts chaff : ℕ → F.Desc → List ℕ) (α : ℕ → F.Desc → ℕ)
    (bits : ℕ → F.Desc → List Bool)
    (hP : ∀ n, ∀ d ∈ (setup n).support, (pCoeffs n d).length ≤ dP n + 1)
    (hS : ∀ n, ∀ d ∈ (setup n).support, (sTail n d).length ≤ k n)
    (hchaff : ∀ n, ∀ d ∈ (setup n).support, (pts n d).length ≤ (chaff n d).length)
    (hbits : ∀ n, ∀ d ∈ (setup n).support, (pts n d).length ≤ (bits n d).length) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → (d : F.Desc) → List ℕ → Game) n =>
        (setup n).bind fun d =>
          (ProbComp.eval (opeOTHybridReceiverView F n d (dR n) (pCoeffs n d) (α n d)
            (sTail n d) (pts n d) (chaff n d) (bits n d))).bind (D n d))
      (fun (D : ℕ → (d : F.Desc) → List ℕ → Game) n =>
        (setup n).bind fun d =>
          (ProbComp.eval (opeSimEvalView F n d (dR n) (pts n d)
            (opePolyEvalNat (F.order d) (pCoeffs n d) (α n d)))).bind (D n d))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun n _ => opeOTHybridConcreteError (dR n) n) := by
  intro n _ D _
  exact Game.advantage_bind_le_of_support (setup n) _ _ fun d hd =>
    Game.advantage_bind_le_of_closeTo
      (closeTo_opeOTHybridReceiverView_sim F n d (hP n d hd) (hS n d hd) (hdeg n)
        (hchaff n d hd) (hbits n d hd)) (D n d)

/-- Explicit concrete local `≤ k`-row receiver-privacy error `(4 * k : ℝ≥0) / 2 ^ n`. -/
@[expose] noncomputable def opeLocalReceiverConcreteError (k n : ℕ) : ℝ≥0 :=
  ((4 * k : ℕ) : ℝ≥0) / 2 ^ n

/-- **Concrete unconditional local `≤ k`-row receiver privacy:** an original standalone concrete
bound in this library's framework following Naor–Pinkas (STOC 1999; SICOMP 2006), without
claiming a cited theorem locator. Against arbitrary (unbounded) distinguishers `D` inspecting at
most `k n` coordinates (`(I n d).card ≤ k n`), provided `k n < (pts n d).length` and `pts n d`
consists of distinct nonzero elements modulo `F.order d` for every `d ∈ (setup n).support`, secrets
`α₀` and `α₁` are concretely indistinguishable within `opeLocalReceiverConcreteError (k n) n`. -/
theorem opeLocalReceiverPrivacy_indistinguishableWithin (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (pts : ℕ → F.Desc → List ℕ) (α₀ α₁ : ℕ → F.Desc → ℕ)
    (hklt : ∀ n, ∀ d ∈ (setup n).support, k n < (pts n d).length)
    (hpts : ∀ n, ∀ d ∈ (setup n).support,
      ((pts n d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hnonzero : ∀ n, ∀ d ∈ (setup n).support, ∀ x ∈ pts n d, (x : ZMod (F.order d)) ≠ 0)
    (I : ∀ n d, Finset (Fin (pts n d).length))
    (hI : ∀ n, ∀ d ∈ (setup n).support, (I n d).card ≤ k n) :
    Game.IndistinguishableWithin
      (fun (D : ∀ n d, (I n d → ZMod (F.order d) × ZMod (F.order d)) → Game) n =>
        (setup n).bind fun d =>
          ((ProbComp.eval (opeReceiverPrepare F n d (k n) (α₀ n d) (pts n d))).map
            fun res (i : I n d) =>
              let p := res.2.getD i.val.val (0, 0)
              ((p.1 : ZMod (F.order d)), (p.2 : ZMod (F.order d)))).bind (D n d))
      (fun (D : ∀ n d, (I n d → ZMod (F.order d) × ZMod (F.order d)) → Game) n =>
        (setup n).bind fun d =>
          ((ProbComp.eval (opeReceiverPrepare F n d (k n) (α₁ n d) (pts n d))).map
            fun res (i : I n d) =>
              let p := res.2.getD i.val.val (0, 0)
              ((p.1 : ZMod (F.order d)), (p.2 : ZMod (F.order d)))).bind (D n d))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun n _ => opeLocalReceiverConcreteError (k n) n) := by
  intro n _ D _
  refine Game.advantage_bind_le_of_support (setup n) _ _ fun d hd => ?_
  have hc0 := closeTo_opeChaffTable_restrict_uniform F n d (hklt n d hd) (hpts n d hd)
    (hnonzero n d hd) (I n d) (hI n d hd) (α := α₀ n d)
  have hc1 := closeTo_opeChaffTable_restrict_uniform F n d (hklt n d hd) (hpts n d hd)
    (hnonzero n d hd) (I n d) (hI n d hd) (α := α₁ n d)
  have htri := Game.coe_advantage_bind_le_of_closeTo (hc0.trans hc1.symm) (D n d)
  rw [← ENNReal.coe_add] at htri
  refine (ENNReal.coe_le_coe.mp htri).trans ?_
  rw [← add_div, ← Nat.cast_add]
  unfold opeLocalReceiverConcreteError
  dsimp only
  gcongr
  have hi := hI n d hd
  exact (Nat.add_le_add (Nat.add_le_add_left hi (k n)) (Nat.add_le_add_left hi (k n))).trans
    (by omega)

/-- Explicit concrete OT choice-bit privacy error `(2 * m : ℝ≥0) / 2 ^ n` for
`opeExpReceiverKeys`. -/
@[expose] noncomputable def opeExpReceiverKeysConcreteError (m n : ℕ) : ℝ≥0 :=
  ((2 * m : ℕ) : ℝ≥0) / 2 ^ n

private theorem closeTo_opeExpReceiverKeys_len (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (u : F.Carrier d) (bits : List Bool) {ℓ : ℕ} (hb : bits.length = ℓ) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate ℓ (F.sampleExp n d))).map
        (opeExpReceiverKeys F d (F.encode d u) bits))
      ((PMF.uniformOfFintype (Fin ℓ → ZMod (F.order d))).map fun r =>
        List.ofFn fun i : Fin ℓ => F.encode d (r i • F.generator d))
      (((ℓ : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  subst hb
  exact closeTo_opeExpReceiverKeys_uniform F n d u bits

/-- **Concrete unconditional OT choice-bit privacy for plain-model OPE:** an original standalone
concrete bound in this library's framework following Naor–Pinkas (STOC 1999; SICOMP 2006), without
claiming a cited theorem locator. Against arbitrary (unbounded) distinguishers `D`, the receiver's
Round-2 key vectors `(u, pk₀)` for any two bit vectors `bits₀, bits₁` of length `m n` on
`(setup n).support` are concretely indistinguishable within error
`opeExpReceiverKeysConcreteError (m n) n = (2 * m n : ℝ≥0) / 2 ^ n`. -/
theorem opeExpReceiverKeysPrivacy_indistinguishableWithin (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (m : ℕ → ℕ) (bits₀ bits₁ : ℕ → F.Desc → List Bool)
    (hb0 : ∀ n, ∀ d ∈ (setup n).support, (bits₀ n d).length = m n)
    (hb1 : ∀ n, ∀ d ∈ (setup n).support, (bits₁ n d).length = m n) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → (d : F.Desc) → List Bool × List (List Bool) → Game) n =>
        (setup n).bind fun d =>
          (ProbComp.eval (F.sampleExp n d)).bind fun a =>
            let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
            (ProbComp.eval (OracleComp.replicate (m n) (F.sampleExp n d))).bind fun coins =>
              D n d (uWord, opeExpReceiverKeys F d uWord (bits₀ n d) coins))
      (fun (D : ℕ → (d : F.Desc) → List Bool × List (List Bool) → Game) n =>
        (setup n).bind fun d =>
          (ProbComp.eval (F.sampleExp n d)).bind fun a =>
            let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
            (ProbComp.eval (OracleComp.replicate (m n) (F.sampleExp n d))).bind fun coins =>
              D n d (uWord, opeExpReceiverKeys F d uWord (bits₁ n d) coins))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun n _ => opeExpReceiverKeysConcreteError (m n) n) := by
  intro n _ D _
  let mid : Game :=
    (setup n).bind fun d =>
      (ProbComp.eval (F.sampleExp n d)).bind fun a =>
        let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
        (PMF.uniformOfFintype (Fin (m n) → ZMod (F.order d))).bind fun r =>
          D n d (uWord, List.ofFn fun i : Fin (m n) => F.encode d (r i • F.generator d))
  have hhop (bits : F.Desc → List Bool) (hb : ∀ d ∈ (setup n).support, (bits d).length = m n) :
      Game.advantage
        ((setup n).bind fun d =>
          (ProbComp.eval (F.sampleExp n d)).bind fun a =>
            let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
            (ProbComp.eval (OracleComp.replicate (m n) (F.sampleExp n d))).bind fun coins =>
              D n d (uWord, opeExpReceiverKeys F d uWord (bits d) coins))
        mid ≤ ((m n : ℝ≥0) / 2 ^ n) := by
    refine Game.advantage_bind_le_of_support (setup n) _ _ fun d hd => ?_
    peel_binds
    let u := (a : ZMod (F.order d)) • F.generator d
    have hc := Game.advantage_bind_le_of_closeTo
      (closeTo_opeExpReceiverKeys_len F n d u (bits d) (hb d hd))
      (fun pk0s => D n d (F.encode d u, pk0s))
    simpa [PMF.bind_map, Function.comp_def, u] using hc
  game_trans mid using [hhop (bits₀ n) (hb0 n), hhop (bits₁ n) (hb1 n)]
  refine le_of_eq ?_
  rw [← add_div]
  unfold opeExpReceiverKeysConcreteError
  congr 1
  push_cast
  ring

/-! ### Section 2: Plain-model finite-control reduction bounds and asymptotic recovery -/

/-- Concrete two-stage finite-control admissibility predicate for `OPEExpSenderAdversary`:
separately constrains tape count, control-state cardinality, and halting step profile
on `choose` and `guess` via `Encryption.StageControlProfile`. -/
@[expose] def WithinOPEExpControl {F : PrimeOrderGroupFamily} (n : ℕ)
    (B : Encryption.StageControlProfile) (A : OPEExpSenderAdversary F) : Prop :=
  WithinControlProfile (encProd encUnary F.encDesc) encOPEExpSenderChoice n B.choose
      (fun p => A.choose p.1 p.2) ∧
    WithinControlProfile (encOPEExpSenderGuessIn F) encBool n B.guess
      (fun x => A.guess x.secParam x.desc x.state x.senderKey x.ctPairs)

/-- Extract polynomially bounded `Encryption.StageControlProfile` realizations for both stages of
any uniform strict-PPT `OPEExpSenderAdversary`. -/
theorem OPEExpSenderAdversary.IsPPT.exists_withinOPEExpControl {F : PrimeOrderGroupFamily}
    {A : OPEExpSenderAdversary F} (hA : A.IsPPT) :
    ∃ B : Encryption.StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧ ∀ n, WithinOPEExpControl n B A := by
  rw [OPEExpSenderAdversary.isPPT_iff] at hA
  obtain ⟨bChoose, hcChoose, hwChoose⟩ := exists_withinControlProfile_of_isPPTOn hA.1
  obtain ⟨bGuess, hcGuess, hwGuess⟩ := exists_withinControlProfile_of_isPPTOn hA.2
  exact ⟨⟨bChoose, bGuess⟩, hcChoose, hcGuess, fun n => ⟨hwChoose n, hwGuess n⟩⟩

/-- Concrete plain-model `OPEExpSenderPrivacy` advantage bound parameterized by DDH error `εDDH`,
expected inverse group order `invOrderExp`, row count `m`, mask degree `dR`, and security
parameter `n`. -/
@[expose] noncomputable def opeExpConcreteError (εDDH invOrderExp : ℝ≥0) (m dR n : ℕ) : ℝ≥0 :=
  εDDH + invOrderExp + ((2 + 7 * m + 2 * dR : ℕ) : ℝ≥0) / 2 ^ n

/-- Order-bounded concrete plain-model `OPEExpSenderPrivacy` advantage bound using minimum group
order `qMin` in place of an expected-inverse-order `tsum`. -/
@[expose] noncomputable def opeExpOrderConcreteError (εDDH : ℝ≥0) (qMin m dR n : ℕ) : ℝ≥0 :=
  εDDH + (qMin : ℝ≥0)⁻¹ + ((2 + 7 * m + 2 * dR : ℕ) : ℝ≥0) / 2 ^ n

/-- Sufficient parameter-regime condition ensuring `opeExpOrderConcreteError εDDH qMin m dR n < 1`:
`4 ≤ qMin`, `εDDH ≤ 1 / 2`, and `4 * (2 + 7 * m + 2 * dR) < 2 ^ n`. -/
theorem opeExpOrderConcreteError_lt_one_of_bounds {εDDH : ℝ≥0} {qMin m dR n : ℕ}
    (hq : 4 ≤ qMin) (hε : εDDH ≤ 1 / 2) (hpow : 4 * (2 + 7 * m + 2 * dR) < 2 ^ n) :
    opeExpOrderConcreteError εDDH qMin m dR n < 1 := by
  have hinv : (qMin : ℝ≥0)⁻¹ ≤ 1 / 4 := by
    rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
    exact_mod_cast hq
  have hsamp : ((2 + 7 * m + 2 * dR : ℕ) : ℝ≥0) / 2 ^ n < 1 / 4 := by
    rw [div_lt_div_iff₀ (pow_pos (by norm_num) n) (by norm_num)]
    simpa [mul_one, mul_comm] using (by exact_mod_cast hpow :
      (4 : ℝ≥0) * ((2 + 7 * m + 2 * dR : ℕ) : ℝ≥0) < (2 : ℝ≥0) ^ n)
  unfold opeExpOrderConcreteError
  calc
    εDDH + (qMin : ℝ≥0)⁻¹ + ((2 + 7 * m + 2 * dR : ℕ) : ℝ≥0) / 2 ^ n
      < 1 / 2 + 1 / 4 + 1 / 4 := add_lt_add_of_le_of_lt (add_le_add hε hinv) hsamp
    _ = 1 := by norm_num

/-- Adversary-independent pre-sampled values drawn in the intermediate stage of the finite-control
`opeExpToDDHDistinguisher` decomposition. -/
private structure OPEExpPreData where
  /-- Word-encoded DDH rerandomization pairs `(vᵢ, wᵢ)`. -/
  ddhWords : List (List Bool × List Bool)
  /-- Sender masking polynomial tail coefficients `rTail`. -/
  rTail : List ℕ
  /-- Chosen-branch ElGamal encryption exponents `tChosen`. -/
  tChosen : List ℕ

/-- Canonical encoding for `OPEExpPreData`. -/
private enc_structure encOPEExpPreData : OPEExpPreData where
  ddhWords : (encList (encProd encBits encBits)),
  rTail : (encList encNat),
  tChosen : (encList encNat)

private noncomputable def opeExpSampPre (F : PrimeOrderGroupFamily) (dR m : ℕ → ℕ)
    (x : F.DDHInput) : ProbComp OPEExpPreData := do
  let ddhPairs ← OracleComp.replicate (m x.secParam)
    (F.ddhFixedURerandomizeComp x.secParam x.groupParameters
      x.leftPublic x.rightPublic x.candidateShared)
  let rTail ← OracleComp.replicate (dR x.secParam) (F.sampleExp x.secParam x.groupParameters)
  let tChosen ← OracleComp.replicate (m x.secParam) (F.sampleExp x.secParam x.groupParameters)
  let ddhWords := ddhPairs.map fun p =>
    (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)
  return ⟨ddhWords, rTail, tChosen⟩

private theorem eval_opeExpToDDHDistinguisher_eq (F : PrimeOrderGroupFamily)
    (dP k dR m : ℕ → ℕ) (A : OPEExpSenderAdversary F) (x : F.DDHInput) :
    ProbComp.eval (opeExpToDDHDistinguisher F dP k dR m A x.secParam x.groupParameters
      x.leftPublic x.rightPublic x.candidateShared) =
      ProbComp.eval (do
        let ch ← A.choose x.secParam x.groupParameters
        let pre ← opeExpSampPre F dR m x
        let ctPairs := opeExpEmbedDDHPairs F x.groupParameters ch pre.rTail pre.tChosen
          pre.ddhWords
        let bit ← A.guess x.secParam x.groupParameters ch.state
          (F.encode x.groupParameters x.leftPublic) ctPairs
        return OPEExpValid (dP x.secParam) (k x.secParam) (m x.secParam) ch && bit) := by
  unfold opeExpToDDHDistinguisher opeExpToSingleSecretMultiDDH
    PrimeOrderGroupFamily.singleSecretMultiDDHToDDHDistinguisher opeExpSampPre
  simp only [ProbComp.eval_bind]
  pmf_swap with ch
  peel_binds
  by_cases hv : OPEExpValid (dP x.secParam) (k x.secParam) (m x.secParam) ch
  · simp only [hv, Bool.true_and, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.bind_pure]
  · simp only [hv, Bool.false_eq_true, Bool.false_and, ↓reduceIte, ProbComp.eval_pure,
      PMF.bind_const]

/-- **Finite-control reduction overhead for `opeExpToDDHDistinguisher`:** there exist fixed
machine-dimension and polynomial-step constants `(kGlue, sGlue, c, d)` (depending only on `F` and
parameter schedules `dP, k, dR, m`, never on `n` or the adversary `A`) lifting every two-stage
`WithinOPEExpControl` adversary `A` to `PrimeOrderGroupFamily.WithinDDHControl` on
`opeExpToDDHDistinguisher` with profile
`Encryption.twoStageWrapperControlProfile kGlue sGlue c d B`.
-/
theorem exists_withinControlProfile_opeExpToDDHDistinguisher (F : PrimeOrderGroupFamily)
    {dP k dR m : ℕ → ℕ}
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (n : ℕ) (B : Encryption.StageControlProfile)
      (A : OPEExpSenderAdversary F),
      WithinOPEExpControl n B A →
      PrimeOrderGroupFamily.WithinDDHControl F n
        (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B)
        (opeExpToDDHDistinguisher F dP k dR m A) := by
  have hpair : IsPPTOn F.encDDHInput (encProd encBits encBits) fun x =>
      (fun p => (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)) <$>
        F.ddhFixedURerandomizeComp x.secParam x.groupParameters
          x.leftPublic x.rightPublic x.candidateShared :=
    F.isPPTOn_encode_ddhFixedURerandomizeComp
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hprog : IsPPTOn F.encDDHInput encOPEExpPreData (fun x => do
      let ddhWords ← OracleComp.replicate (m x.secParam)
        ((fun p => (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)) <$>
          F.ddhFixedURerandomizeComp x.secParam x.groupParameters
            x.leftPublic x.rightPublic x.candidateShared)
      let rTail ← OracleComp.replicate (dR x.secParam) (F.sampleExp x.secParam x.groupParameters)
      let tChosen ← OracleComp.replicate (m x.secParam) (F.sampleExp x.secParam x.groupParameters)
      return ⟨ddhWords, rTail, tChosen⟩) := by
    realize_ppt
  have hsamp : IsPPTOn F.encDDHInput encOPEExpPreData (opeExpSampPre F dR m) :=
    hprog.congr fun x => by simp [opeExpSampPre, OracleComp.replicate_map, bind_map_left]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := Encryption.exists_twoStage_controlTime
    (encX := F.encDDHInput) (encΓ := encOPEExpPreData) (encOut := encBool)
    (encI₁ := encProd encUnary F.encDesc) (encC₁ := encOPEExpSenderChoice)
    (encI₂ := encOPEExpSenderGuessIn F) (encC₂ := encBool)
    (prep₁ := fun x : F.DDHInput => (x.secParam, x.groupParameters)) (by realize_ppt)
    (hsamp.preprocess (input := encProd F.encDDHInput encOPEExpSenderChoice)
      (prepare := Prod.fst) (by fun_prop))
    (prep₂ := fun w : (F.DDHInput × OPEExpSenderChoice) × OPEExpPreData =>
      ({ secParam := w.1.1.secParam,
         desc := w.1.1.groupParameters,
         state := w.1.2.state,
         senderKey := F.encode w.1.1.groupParameters w.1.1.leftPublic,
         ctPairs := opeExpEmbedDDHPairs F w.1.1.groupParameters w.1.2 w.2.rTail
           w.2.tChosen w.2.ddhWords } : OPEExpSenderGuessIn F))
    (by realize_ppt)
    (post := fun w : ((F.DDHInput × OPEExpSenderChoice) × OPEExpPreData) × Bool =>
      OPEExpValid (dP w.1.1.1.secParam) (k w.1.1.1.secParam) (m w.1.1.1.secParam) w.1.1.2 && w.2)
    (by realize_ppt)
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A ⟨hchoose, hguess⟩ => ?_⟩
  exact (hwrap n B (fun p => A.choose p.1 p.2)
    (fun x => A.guess x.secParam x.desc x.state x.senderKey x.ctPairs)
    hchoose hguess).congr fun x => (eval_opeExpToDDHDistinguisher_eq F dP k dR m A x).symm

/-- **Concrete plain-model exponent-domain semi-honest OPE sender privacy (general setup):**
an original standalone formalization in this library's `PrimeOrderGroupFamily` /
`WithinOPEExpControl` framework following Naor–Pinkas (STOC 1999; SICOMP 2006), without claiming
a cited theorem locator. There exist constants `(kGlue, sGlue, c, d)` (independent of `setup`,
`εDDH`, `n`, and the adversary) such that under single-stage finite-control DDH security
`PrimeOrderGroupFamily.WithinDDHControl`, every `WithinOPEExpControl` semi-honest receiver
adversary has advantage at most
`opeExpConcreteError (εDDH n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B))
(∑' desc, setup n desc * (F.order desc : ℝ≥0∞)⁻¹).toNNReal (m n) (dR n) n` (summing the DDH
error, expected inverse group order, and `(2 + 7 * m n + 2 * dR n) / 2 ^ n` sampling loss). -/
theorem opeExpSender_indistinguishableWithin_of_control (F : PrimeOrderGroupFamily)
    (dP k dR m : ℕ → ℕ)
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hdeg : ∀ n, dP n * k n ≤ dR n) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {setup : ℕ → PMF F.Desc} {εDDH : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
          (PrimeOrderGroupFamily.WithinDDHControl F) εDDH →
        Game.IndistinguishableWithin
          (opeExpSenderRealGame F setup dP k dR m)
          (opeExpSenderIdealGame F setup dP k dR m)
          WithinOPEExpControl
          (fun n B => opeExpConcreteError
            (εDDH n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B))
            (∑' desc, setup n desc * (F.order desc : ℝ≥0∞)⁻¹).toNNReal (m n) (dR n) n) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinControlProfile_opeExpToDDHDistinguisher F hdP hk hdR hm
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun {setup εDDH} hDDH n B A hA => ?_⟩
  have h1 := advantage_opeExpSenderPrivacy_le F setup dP k dR m A n (hdeg n)
  have h2 := hDDH n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B)
    (opeExpToDDHDistinguisher F dP k dR m A) (hmap n B A hA)
  exact h1.trans (add_le_add (add_le_add h2 le_rfl) le_rfl)

/-- **Concrete plain-model exponent-domain semi-honest OPE sender privacy (order-bounded setup):**
an original standalone formalization in this library's framework following Naor–Pinkas (STOC 1999;
SICOMP 2006), without claiming a cited theorem locator. Replaces the expected-inverse-order `tsum`
in `opeExpConcreteError` by `(qMin n)⁻¹` (`opeExpOrderConcreteError`) when all descriptors in
`(setup n).support` have order at least `qMin n` (`0 < qMin n`), with reduction constants
`(kGlue, sGlue, c, d)` hoisted outside `setup`, `qMin`, and `εDDH`. -/
theorem opeExpSender_indistinguishableWithin_of_control_of_order_ge (F : PrimeOrderGroupFamily)
    (dP k dR m : ℕ → ℕ)
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hdeg : ∀ n, dP n * k n ≤ dR n) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {setup : ℕ → PMF F.Desc} (qMin : ℕ → ℕ)
        (_hq : ∀ n, 0 < qMin n) (_hge : ∀ n, ∀ desc ∈ (setup n).support, qMin n ≤ F.order desc)
        {εDDH : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
          (PrimeOrderGroupFamily.WithinDDHControl F) εDDH →
        Game.IndistinguishableWithin
          (opeExpSenderRealGame F setup dP k dR m)
          (opeExpSenderIdealGame F setup dP k dR m)
          WithinOPEExpControl
          (fun n B => opeExpOrderConcreteError
            (εDDH n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B))
            (qMin n) (m n) (dR n) n) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hconc⟩ :=
    opeExpSender_indistinguishableWithin_of_control F dP k dR m hdP hk hdR hm hdeg
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun {setup} qMin hq hge {εDDH} hDDH =>
    (hconc hDDH).mono fun n B => ?_⟩
  unfold opeExpConcreteError opeExpOrderConcreteError
  have hord : (∑' desc, setup n desc * (F.order desc : ℝ≥0∞)⁻¹).toNNReal ≤ (qMin n : ℝ≥0)⁻¹ := by
    have _ := hq n
    have htsum : ∑' desc, setup n desc * (F.order desc : ℝ≥0∞)⁻¹ ≤ (qMin n : ℝ≥0∞)⁻¹ := by
      refine Cslib.Probability.PMF.tsum_mul_le_of_support (setup n) fun desc hmem => ?_
      gcongr
      exact_mod_cast hge n desc hmem
    ennreal_to_nnreal using htsum
  exact add_le_add (add_le_add le_rfl hord) le_rfl

/-- **Concrete-to-asymptotic recovery for plain-model semi-honest OPE sender privacy:** an original
standalone formalization in this library's framework following Naor–Pinkas (STOC 1999; SICOMP
2006), without claiming a cited theorem locator. Single-stage finite-control `DDH` security
(`PrimeOrderGroupFamily.WithinDDHControl F`) that is negligible for every polynomially bounded
single-stage `ControlProfile` implies full asymptotic semi-honest `OPEExpSenderPrivacy`
(`DDH.opeExpSenderPrivacy`). -/
theorem ddh_opeExpSenderPrivacy_of_controlWithin {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {dP k dR m : ℕ → ℕ} {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (PrimeOrderGroupFamily.WithinDDHControl F) εDDH)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => εDDH n b)
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hdeg : ∀ n, dP n * k n ≤ dR n) :
    OPEExpSenderPrivacy F setup dP k dR m :=
  DDH.opeExpSenderPrivacy (PrimeOrderGroupFamily.ddh_of_controlWithin hDDH hneg)
    hdP hk hdR hm hdeg

/-! ### Section 3: Certified concrete sharpness and necessity separations -/

/-- OT-hybrid distinguisher testing whether the first two evaluation coordinates agree:
`vals.getD 0 0 = vals.getD 1 0`. -/
@[expose] noncomputable def opeOTHybridLowDegDistinguisher : List ℕ → Game :=
  fun vals => PMF.pure (decide (vals.getD 0 0 = vals.getD 1 0))

/-- **Certified concrete sharpness of the OT-hybrid degree requirement `dP * k ≤ dR`:** an
original standalone concrete bound in this library's framework at `dP = 1, k = 1, dR = 0`
(`pCoeffs = [0, 1]`, `sTail = [1]`, `pts = [1, 2]`), separating the semi-honest OT-hybrid real
and simulated receiver views with exact distinguishing advantage `1` for every
`PrimeOrderGroupFamily`, every descriptor `d`, every secret `α`, and every `n`. -/
theorem advantage_opeOTHybridLowDeg_eq_one (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (α : ℕ) :
    Game.advantage
      ((ProbComp.eval (opeOTHybridReceiverView F n d 0 [0, 1] α [1] [1, 2] [0, 0]
        [false, false])).bind opeOTHybridLowDegDistinguisher)
      ((ProbComp.eval (opeSimEvalView F n d 0 [1, 2]
        (opePolyEvalNat (F.order d) [0, 1] α))).bind opeOTHybridLowDegDistinguisher) = 1 := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  have hreal_false : ProbComp.eval (opeOTHybridReceiverView F n d 0 [0, 1] α [1] [1, 2] [0, 0]
        [false, false]) =
      PMF.pure [opePolyEvalNat q (α :: [1]) 1, opePolyEvalNat q (α :: [1]) 2] := by
    simp [opeOTHybridReceiverView, opeSenderRespond, opeBuildChaffPairs, opeSenderEvalPairs,
      opeSelectOT, opeEvalPointNat, opePolyEvalNat, q]
  have hsim_eq :
      ProbComp.eval (opeSimEvalView F n d 0 [1, 2] (opePolyEvalNat q [0, 1] α)) =
        PMF.pure [opePolyEvalNat q [opePolyEvalNat q [0, 1] α] 1,
          opePolyEvalNat q [opePolyEvalNat q [0, 1] α] 2] := by
    simp [opeSimEvalView, q]
  have hne : opePolyEvalNat q (α :: [1]) 1 ≠ opePolyEvalNat q (α :: [1]) 2 := by
    intro heq
    have hcast := congrArg (Nat.cast : ℕ → ZMod q) heq
    simp only [opePolyEvalNat_cast_eq, opePolyOfList, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, Nat.cast_one, Nat.cast_ofNat, mul_one, mul_zero,
      add_zero] at hcast
    have h10 : (1 : ZMod q) = 0 := by linear_combination -hcast
    exact one_ne_zero h10
  have heq_sim : opePolyEvalNat q [opePolyEvalNat q [0, 1] α] 1 =
      opePolyEvalNat q [opePolyEvalNat q [0, 1] α] 2 := by
    simp [opePolyEvalNat]
  rw [hreal_false, hsim_eq]
  simp [opeOTHybridLowDegDistinguisher, Game.advantage, Game.succProbability, hne, heq_sim]

/-- Refutes concrete semi-honest OT-hybrid `IndistinguishableWithin` at `dR = 0 < dP * k = 1 * 1`
for every error bound `< 1`. -/
theorem not_opeOTHybridSenderPrivacy_indistinguishableWithin_of_maskDeg_zero
    (F : PrimeOrderGroupFamily) (d : F.Desc) (α : ℕ) {ε : ℝ≥0} (hε : ε < 1) :
    ¬ Game.IndistinguishableWithin
      (fun (D : List ℕ → Game) m =>
        (ProbComp.eval (opeOTHybridReceiverView F m d 0 [0, 1] α [1] [1, 2] [0, 0]
          [false, false])).bind D)
      (fun (D : List ℕ → Game) m =>
        (ProbComp.eval (opeSimEvalView F m d 0 [1, 2]
          (opePolyEvalNat (F.order d) [0, 1] α))).bind D)
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => ε) :=
  Game.IndistinguishableWithin.not_of_lt 0 () opeOTHybridLowDegDistinguisher trivial
    (by simpa [advantage_opeOTHybridLowDeg_eq_one] using hε)

/-- Full `(k + 1)`-row chaff-table distinguisher: checks whether any of the `2 ^ (k + 1)` branch
selections on the first `k + 1` rows of `pts` interpolates at `0` modulo `q` to `α₀ % q`. -/
@[expose] noncomputable def opeFullChaffLagrangeDistinguisher (q k α₀ : ℕ) (pts : List ℕ) :
    List (ℕ × ℕ) → Game :=
  fun tbl => PMF.pure <| decide <| ∃ mask : Fin (k + 1) → Bool,
    opeInterpolateZeroNat q (pts.take (k + 1))
      (List.ofFn fun i : Fin (k + 1) =>
        let p := tbl.getD i.val (0, 0)
        if mask i then p.2 else p.1) = α₀ % q

private theorem opeInterpolateZeroNat_ofFn_cast {q : ℕ} (pts : List ℕ) {n : ℕ}
    (hlen : pts.length = n) (f : Fin n → ℕ) :
    ((opeInterpolateZeroNat q pts (List.ofFn f) : ℕ) : ZMod q) =
      ∑ i : Fin n,
        (PrimeOrderGroupFamily.lagrangeWeightNat q pts (pts[i.val]'(by omega)) 0 : ZMod q) *
          (f i : ZMod q) := by
  subst hlen
  rw [opeInterpolateZeroNat, foldl_opeInterpolate_cast, Nat.cast_zero, zero_add, ← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun i hi₁ _ => by simp

private noncomputable def opePrefixEquiv {k : ℕ} {pts : List ℕ} (hcard : k + 1 ≤ pts.length) :
    Fin (k + 1) ≃ ↥(Finset.univ.image (Fin.castLE hcard) : Finset (Fin pts.length)) :=
  Equiv.ofBijective
    (fun i => ⟨Fin.castLE hcard i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun _ _ h => Fin.castLE_injective hcard (Subtype.ext_iff.mp h), fun ⟨_, hy⟩ =>
      let ⟨i, _, hi⟩ := Finset.mem_image.mp hy
      ⟨i, Subtype.ext hi⟩⟩

private theorem opePrefixEquiv_val {k : ℕ} {pts : List ℕ} (hcard : k + 1 ≤ pts.length)
    (i : Fin (k + 1)) : (opePrefixEquiv hcard i).val.val = i.val := rfl

private noncomputable def opeLagrangeZModPred {q k : ℕ} (α₀ : ℕ) (pts : List ℕ)
    (hcard : k + 1 ≤ pts.length)
    (tbl : ↥(Finset.univ.image (Fin.castLE hcard) : Finset (Fin pts.length)) → ZMod q × ZMod q) :
    Bool :=
  decide (∃ mask : Fin (k + 1) → Bool,
    ∑ i : Fin (k + 1),
      (PrimeOrderGroupFamily.lagrangeWeightNat q (pts.take (k + 1))
        ((pts.take (k + 1))[i.val]'(by rw [List.length_take_of_le hcard]; exact i.isLt)) 0 :
          ZMod q) *
        (let p := tbl (opePrefixEquiv hcard i); if mask i then p.2 else p.1) = (α₀ : ZMod q))

private theorem opeFullChaffLagrangeDistinguisher_eq_zmod {q k α₀ : ℕ} [Fact q.Prime]
    {pts : List ℕ} (hcard : k + 1 ≤ pts.length) (tbl : List (ℕ × ℕ)) :
    opeFullChaffLagrangeDistinguisher q k α₀ pts tbl =
      PMF.pure (opeLagrangeZModPred α₀ pts hcard fun i =>
        let p := tbl.getD i.val.val (0, 0)
        ((p.1 : ZMod q), (p.2 : ZMod q))) := by
  simp only [opeFullChaffLagrangeDistinguisher, opeLagrangeZModPred]
  refine congrArg PMF.pure (Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    refine exists_congr fun mask => ?_
    rw [← Nat.mod_eq_of_lt (opeInterpolateZeroNat_lt (Fact.out : q.Prime).pos _ _),
      ← Nat.mod_eq_of_lt (Nat.mod_lt α₀ (Fact.out : q.Prime).pos),
      ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_mod,
      opeInterpolateZeroNat_ofFn_cast (pts.take (k + 1)) (List.length_take_of_le hcard)]
    refine iff_of_eq (congrArg (· = (α₀ : ZMod q)) (Finset.sum_congr rfl fun i _ => ?_))
    rw [opePrefixEquiv_val hcard i]
    cases mask i <;> simp))

private theorem bind_opeFullChaffLagrangeDistinguisher_eq_zmod
    (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {k α α₀ : ℕ} {pts : List ℕ}
    (hcard : k + 1 ≤ pts.length) :
    (((ProbComp.eval (opeReceiverPrepare F n d k α pts)).map Prod.snd).bind
        (opeFullChaffLagrangeDistinguisher (F.order d) k α₀ pts)) =
      ((ProbComp.eval (opeReceiverPrepare F n d k α pts)).map fun res
          (i : ↥(Finset.univ.image (Fin.castLE hcard) : Finset (Fin pts.length))) =>
        let p := res.2.getD i.val.val (0, 0)
        ((p.1 : ZMod (F.order d)), (p.2 : ZMod (F.order d)))).bind
        (fun tbl => PMF.pure (opeLagrangeZModPred α₀ pts hcard tbl)) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  simp only [PMF.bind_map]
  exact PMF.bind_congr_on_support _ _ _ fun _ _ =>
    opeFullChaffLagrangeDistinguisher_eq_zmod (q := F.order d) hcard _

private theorem opeLagrange_sum_poly_eq {q k α : ℕ} [Fact q.Prime] {pts : List ℕ}
    (hcard : k + 1 ≤ pts.length)
    (hpts : ((pts.take (k + 1)).map (Nat.cast : ℕ → ZMod q)).Nodup)
    (sTail : List ℕ) (hsLen : sTail.length = k) :
    ∑ i : Fin (k + 1),
      (PrimeOrderGroupFamily.lagrangeWeightNat q (pts.take (k + 1))
        ((pts.take (k + 1))[i.val]'(by rw [List.length_take_of_le hcard]; exact i.isLt)) 0 :
          ZMod q) *
        (opePolyOfList q (α :: sTail)).eval (pts[i.val]'(by omega) : ZMod q) = (α : ZMod q) := by
  let pts' := pts.take (k + 1)
  have hpts'_len : pts'.length = k + 1 := List.length_take_of_le hcard
  have h0 := PrimeOrderGroupFamily.eval_eq_sum_lagrangeWeightNat_mul_eval hpts
    (f := opePolyOfList q (α :: sTail)) (Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr ((natDegree_opePolyOfList_le q _).trans_lt (by
        simp [hsLen]; omega)))) 0
  have hsum_eq : (pts'.map fun j => (PrimeOrderGroupFamily.lagrangeWeightNat q pts' j 0 : ZMod q) *
      (opePolyOfList q (α :: sTail)).eval (j : ZMod q)).sum = ∑ i : Fin (k + 1),
      (PrimeOrderGroupFamily.lagrangeWeightNat q pts' (pts'[i.val]'(by omega)) 0 : ZMod q) *
        (opePolyOfList q (α :: sTail)).eval (pts[i.val]'(by omega) : ZMod q) := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ext_getElem (by simp [hpts'_len]) fun _ _ _ => by
      simp [pts', -List.ofFn_succ])
  rw [← hsum_eq, ← h0]
  simp [opePolyOfList]

private def opeChaffCombine {q n : ℕ} {I : Finset (Fin n)}
    (v u : I → ZMod q) (bits : List Bool) (i : I) : ZMod q × ZMod q :=
  if bits.getD i.val.val false then (u i, v i) else (v i, u i)

private noncomputable def opeLagrangePolyTest {q k : ℕ} (α₀ α : ℕ) (pts : List ℕ)
    (hcard : k + 1 ≤ pts.length) (sTail : List ℕ)
    (u : ↥(Finset.univ.image (Fin.castLE hcard) : Finset (Fin pts.length)) → ZMod q)
    (bits : List Bool) : Bool :=
  opeLagrangeZModPred α₀ pts hcard (opeChaffCombine
    (fun i => (opePolyOfList q (α :: sTail)).eval (pts[i.val] : ZMod q)) u bits)

private theorem opeLagrangePolyTest_self {q k α : ℕ} [Fact q.Prime] {pts : List ℕ}
    (hcard : k + 1 ≤ pts.length)
    (hpts : ((pts.take (k + 1)).map (Nat.cast : ℕ → ZMod q)).Nodup)
    (sTail : List ℕ) (hsLen : sTail.length = k)
    (u : ↥(Finset.univ.image (Fin.castLE hcard) : Finset (Fin pts.length)) → ZMod q)
    (bits : List Bool) : opeLagrangePolyTest (q := q) α α pts hcard sTail u bits = true := by
  refine decide_eq_true ⟨fun i => bits.getD i.val false, (Finset.sum_congr rfl fun x _ => ?_).trans
    (opeLagrange_sum_poly_eq (α := α) hcard hpts sTail hsLen)⟩
  simp only [opeChaffCombine, Fin.getElem_fin, opePrefixEquiv_val hcard x,
    List.getD_eq_getElem?_getD]
  by_cases hb : bits[x.val]?.getD false = true <;> simp [hb]

private theorem succProbability_opeLagrangeZMod_uniform_le {q k α₀ α₁ : ℕ} [Fact q.Prime]
    {pts : List ℕ} (hcard : k + 1 ≤ pts.length)
    (hpts : ((pts.take (k + 1)).map (Nat.cast : ℕ → ZMod q)).Nodup) (hne : (α₀ : ZMod q) ≠ α₁)
    (sTail : List ℕ) (hsLen : sTail.length = k) (bits : List Bool) :
    let I : Finset (Fin pts.length) := Finset.univ.image (Fin.castLE hcard)
    Game.succProbability ((PMF.uniformOfFintype (I → ZMod q)).map fun u =>
      opeLagrangePolyTest α₀ α₁ pts hcard sTail u bits) ≤ ((2 ^ (k + 1) - 1 : ℕ) : ℝ≥0) / q := by
  intro I
  let eIdx := opePrefixEquiv hcard
  let mask₀ : Fin (k + 1) → Bool := fun i => bits.getD i.val false
  let lam : Fin (k + 1) → ZMod q := fun i =>
    (PrimeOrderGroupFamily.lagrangeWeightNat q (pts.take (k + 1))
      ((pts.take (k + 1))[i.val]'((List.length_take_of_le hcard).symm ▸ i.isLt)) 0 : ZMod q)
  let v (i : Fin (k + 1)) := (opePolyOfList q (α₁ :: sTail)).eval (pts[i.val]'(by omega) : ZMod q)
  let pred (u : I → ZMod q) (mask : Fin (k + 1) → Bool) : Bool :=
    decide (∑ i : Fin (k + 1), lam i * (if mask i = mask₀ i then v i else u (eIdx i)) = α₀)
  have hpred_eq (u : I → ZMod q) : opeLagrangePolyTest α₀ α₁ pts hcard sTail u bits =
      decide (∃ mask, pred u mask = true) := Bool.eq_iff_iff.mpr <| by
    simp only [opeLagrangePolyTest, opeLagrangeZModPred, opeChaffCombine, pred, decide_eq_true_eq]
    refine exists_congr fun mask => iff_of_eq <| congrArg (· = (α₀ : ZMod q)) <|
      Finset.sum_congr rfl fun i _ => congrArg (lam i * ·) <| by
        simp only [mask₀, v, Fin.getElem_fin, opePrefixEquiv_val hcard i,
          List.getD_eq_getElem?_getD]
        cases bits[i.val]?.getD false <;> cases mask i <;> simp [eIdx]
  let μ := PMF.uniformOfFintype (I → ZMod q)
  have hsum := Cslib.Probability.PMF.sum_exists_eq_true_bind_le (β := ↥(Finset.univ.erase mask₀))
    μ (fun u mask => pred u mask.val) (fun u => decide (∃ mask, pred u mask = true)) fun u hu =>
      let ⟨mask, hm⟩ := decide_eq_true_iff.mp hu
      ⟨⟨mask, Finset.mem_erase.mpr ⟨fun heq => hne.symm (by
        simpa only [pred, heq, ↓reduceIte, opeLagrange_sum_poly_eq hcard hpts sTail hsLen,
          lam, v, decide_eq_true_eq] using hm), Finset.mem_univ _⟩⟩, hm⟩
  have hterm (mask : ↥(Finset.univ.erase mask₀)) :
      (μ.bind fun u => PMF.pure (pred u mask.val)) true ≤ (q : ℝ≥0∞)⁻¹ := by
    let dCoeff : I → ZMod q := fun i =>
      if mask.val (eIdx.symm i) = mask₀ (eIdx.symm i) then 0 else lam (eIdx.symm i)
    by_cases hnz : ∃ j : I, dCoeff j ≠ 0
    · obtain ⟨j, hj⟩ := hnz
      let tgt : ZMod q := (α₀ : ZMod q) -
        ∑ i : Fin (k + 1), if mask.val i = mask₀ i then lam i * v i else 0
      have hlin (u : I → ZMod q) : pred u mask.val = decide (∑ i : I, u i * dCoeff i = tgt) :=
        decide_eq_decide.mpr <| by
          simp only [tgt, eq_sub_iff_add_eq]
          rw [← Fintype.sum_equiv eIdx (fun i => if mask.val i = mask₀ i then 0 else
              lam i * u (eIdx i)) _ (fun i => by simp [dCoeff, mul_comm]), ← Finset.sum_add_distrib]
          exact iff_of_eq <| congrArg (· = (α₀ : ZMod q)) <| Finset.sum_congr rfl fun i _ => by
            by_cases hmi : mask.val i = mask₀ i <;> simp [hmi]
      change (μ.bind (PMF.pure ∘ fun u => pred u mask.val)) true ≤ _
      rw [PMF.bind_pure_comp, show (fun u => pred u mask.val) =
          (fun z => decide (z = tgt)) ∘ (fun u => ∑ i : I, u i * dCoeff i) from funext hlin,
        ← PMF.map_comp, uniformOfFintype_map_linearComb hj, PMF.map_decide_eq_apply_true,
        PMF.uniformOfFintype_apply, ZMod.card]
    · have hfalse (u : I → ZMod q) : pred u mask.val = false := decide_eq_false fun heq =>
        hne (heq.symm.trans <| (Finset.sum_congr rfl fun i _ => by
          by_cases hmi : mask.val i = mask₀ i
          · simp [hmi, lam, v]
          · have h0 := not_exists.mp hnz (eIdx i)
            simp only [dCoeff, Equiv.symm_apply_apply, hmi, ↓reduceIte, ne_eq, not_not, lam,
              List.getElem_take] at h0
            simp [hmi, lam, h0]).trans (opeLagrange_sum_poly_eq hcard hpts sTail hsLen))
      simp [hfalse]
  have hsum' := hsum.trans (Finset.sum_le_sum fun mask _ => hterm mask)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ _), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, ← div_eq_mul_inv] at hsum'
  rw [congrArg (fun f => PMF.map f (PMF.uniformOfFintype (I → ZMod q))) (funext hpred_eq)]
  ennreal_to_nnreal [Game.succProbability, PMF.map, Function.comp_def] using hsum'

/-- **Quantitative `k + 1`-row chaff-table separation (an original standalone sharpening of
`opeChaffTable_full_ne_of_ne`):** for any `pts` whose first `k + 1` coordinates are distinct
modulo `q = F.order d` and distinct secrets `(α₀ : ZMod q) ≠ α₁`,
`opeFullChaffLagrangeDistinguisher` achieves distinguishing advantage at least
`1 - (2 ^ (k + 1) - 1) / q - (k + 1) / 2 ^ n`. -/
theorem advantage_opeChaffTable_full_ge (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {k α₀ α₁ : ℕ} {pts : List ℕ}
    (hcard : k + 1 ≤ pts.length)
    (hpts : ((pts.take (k + 1)).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hne : (α₀ : ZMod (F.order d)) ≠ (α₁ : ZMod (F.order d))) :
    (1 : ℝ≥0) - ((2 ^ (k + 1) - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) -
        ((k + 1 : ℕ) : ℝ≥0) / 2 ^ n ≤
      Game.advantage
        (((ProbComp.eval (opeReceiverPrepare F n d k α₀ pts)).map Prod.snd).bind
          (opeFullChaffLagrangeDistinguisher (F.order d) k α₀ pts))
        (((ProbComp.eval (opeReceiverPrepare F n d k α₁ pts)).map Prod.snd).bind
          (opeFullChaffLagrangeDistinguisher (F.order d) k α₀ pts)) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let I : Finset (Fin pts.length) := Finset.univ.image (Fin.castLE hcard)
  let g (α : ℕ) : Game := ((ProbComp.eval (opeReceiverPrepare F n d k α pts)).map Prod.snd).bind
    (opeFullChaffLagrangeDistinguisher q k α₀ pts)
  have hdecomp (α : ℕ) : g α = (ProbComp.eval (OracleComp.replicate k (F.sampleExp n d))).bind
      fun sTail => (ProbComp.eval (OracleComp.replicate pts.length (F.sampleExp n d))).bind
        fun chaff => (ProbComp.eval (BitString.sampleList pts.length)).bind fun bits =>
          PMF.pure (opeLagrangePolyTest α₀ α pts hcard sTail
            (fun i => (chaff.getD i.val.val 0 : ZMod q)) bits) := by
    rw [show g α = _ from bind_opeFullChaffLagrangeDistinguisher_eq_zmod F n d hcard,
      opeChaffTable_restrict_eq_bind F n d I]
    simp only [pmf_norm, Function.comp_def]
    rfl
  have h0 : Game.succProbability (g α₀) = 1 := by
    rw [hdecomp α₀, PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun s hs => by
      simp [opeLagrangePolyTest_self hcard hpts s ((ProbComp.mem_support_replicate_iff _ _ _
        ).mp hs).1, PMF.bind_const], PMF.bind_const]
    simp [Game.succProbability]
  have h1 : Game.succProbability (g α₁) ≤
      ((2 ^ (k + 1) - 1 : ℕ) : ℝ≥0) / q + ((k + 1 : ℕ) : ℝ≥0) / 2 ^ n := by
    let f (sTail : List ℕ) (u : I → ZMod q) : Game := (ProbComp.eval (BitString.sampleList
      pts.length)).bind fun bits => PMF.pure (opeLagrangePolyTest α₀ α₁ pts hcard sTail u bits)
    have hadv₁ : Game.advantage (g α₁) ((ProbComp.eval (OracleComp.replicate k
        (F.sampleExp n d))).bind fun sTail => (PMF.uniformOfFintype (I → ZMod q)).bind
          (f sTail)) ≤ ((k + 1 : ℕ) : ℝ≥0) / 2 ^ n := by
      rw [hdecomp α₁]
      peel_binds
      simpa [PMF.bind_map, Function.comp_def, I, Finset.card_image_of_injective _
        (Fin.castLE_injective hcard), Finset.card_fin, f] using
        Game.advantage_bind_le_of_closeTo (closeTo_project_replicate_sampleExp F n d I) (f sTail)
    refine (Game.succProbability_le_add_of_advantage_le hadv₁).trans (add_le_add
      (Game.succProbability_bind_le_of_support _ _ fun sTail hsTail => ?_) le_rfl)
    rw [PMF.bind_comm]
    refine Game.succProbability_bind_le_of_support _ _ fun bits _ => ?_
    simpa only [← PMF.bind_pure_comp, Function.comp_def] using
      succProbability_opeLagrangeZMod_uniform_le hcard hpts hne sTail
        ((ProbComp.mem_support_replicate_iff _ _ _).mp hsTail).1 bits
  refine tsub_le_iff_right.mpr <| tsub_le_iff_right.mpr ?_
  exact (h0.symm.trans_le ((Game.succProbability_le_add_of_advantage_le le_rfl).trans
    (add_le_add h1 le_rfl))).trans_eq (by ring)

/-- Refutes concrete local receiver `IndistinguishableWithin` when the inspected index set `I`
equals the first `k + 1` coordinates (`pts.length ≥ k + 1`, violating `I.card ≤ k`), the first
`k + 1` coordinates of `pts` are distinct modulo `F.order d`, and
`ε < 1 - (2 ^ (k + 1) - 1) / q - (k + 1) / 2 ^ n`. -/
theorem not_opeLocalReceiverPrivacy_indistinguishableWithin_of_card_succ
    (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {k α₀ α₁ : ℕ} {pts : List ℕ}
    (hcard : k + 1 ≤ pts.length)
    (hpts : ((pts.take (k + 1)).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hne : (α₀ : ZMod (F.order d)) ≠ (α₁ : ZMod (F.order d)))
    {ε : ℝ≥0}
    (hε : ε < (1 : ℝ≥0) - ((2 ^ (k + 1) - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) -
      ((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) :
    let I : Finset (Fin pts.length) := Finset.univ.image (Fin.castLE hcard)
    ¬ Game.IndistinguishableWithin
      (fun (D : (I → ZMod (F.order d) × ZMod (F.order d)) → Game) m =>
        ((ProbComp.eval (opeReceiverPrepare F m d k α₀ pts)).map fun res (i : I) =>
          let p := res.2.getD i.val.val (0, 0)
          ((p.1 : ZMod (F.order d)), (p.2 : ZMod (F.order d)))).bind D)
      (fun (D : (I → ZMod (F.order d) × ZMod (F.order d)) → Game) m =>
        ((ProbComp.eval (opeReceiverPrepare F m d k α₁ pts)).map fun res (i : I) =>
          let p := res.2.getD i.val.val (0, 0)
          ((p.1 : ZMod (F.order d)), (p.2 : ZMod (F.order d)))).bind D)
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => ε) := by
  dsimp only
  let D : (↥(Finset.univ.image (Fin.castLE hcard) : Finset (Fin pts.length)) →
      ZMod (F.order d) × ZMod (F.order d)) → Game :=
    fun tbl => PMF.pure (opeLagrangeZModPred α₀ pts hcard tbl)
  refine Game.IndistinguishableWithin.not_of_lt n () D trivial ?_
  rw [← bind_opeFullChaffLagrangeDistinguisher_eq_zmod F n d (α := α₀) hcard,
    ← bind_opeFullChaffLagrangeDistinguisher_eq_zmod F n d (α := α₁) hcard]
  exact hε.trans_le (advantage_opeChaffTable_full_ge F n d hcard hpts hne)

/-- Fixed valid input choice for plain-model fixed-group separation (`dP = 1, k = 0, dR = 0,
m = 1`): `P(y) = y`, `α = 0`, `pts = [1]`, `chaff = [1]`, `bits = [false]`, `recvCoins = [0]`. -/
@[expose] def opeExpZeroBranchChoice : OPEExpSenderChoice :=
  { pCoeffs := [0, 1]
    secret := 0
    sTail := []
    pts := [1]
    chaff := [1]
    bits := [false]
    recvCoins := [0]
    state := [] }

/-- Empty ciphertext-pair fallback used by `List.headD` in `opeExpZeroBranchDistinguisher`. -/
@[expose] def opeExpEmptyOTPair : OPEExpOTPair :=
  ⟨⟨[], []⟩, ⟨[], []⟩⟩

/-- Concrete uniform finite-control adversary for fixed-group non-vacuity: outputs
`opeExpZeroBranchChoice` and checks `uWord = F.encode d 0` and `(ctPairs.headD ...).branch1.body =
F.encode d (F.generator d)`. -/
@[expose] noncomputable def opeExpZeroBranchDistinguisher (F : PrimeOrderGroupFamily) :
    OPEExpSenderAdversary F :=
  { choose := fun _ _ => pure opeExpZeroBranchChoice
    guess := fun _ d _ uWord ctPairs =>
      pure (decide (uWord = F.encode d 0) &&
        decide ((ctPairs.headD opeExpEmptyOTPair).branch1.body = F.encode d (F.generator d))) }

/-- `opeExpZeroBranchDistinguisher` is uniform strict PPT. -/
theorem isPPT_opeExpZeroBranchDistinguisher (F : PrimeOrderGroupFamily) :
    (opeExpZeroBranchDistinguisher F).IsPPT := by
  rw [OPEExpSenderAdversary.isPPT_iff]
  constructor
  · realize_ppt [opeExpZeroBranchDistinguisher]
  · have hhead : ComputableInPolyTime
        (fun x : OPEExpSenderGuessIn F => x.ctPairs.headD opeExpEmptyOTPair)
        (encOPEExpSenderGuessIn F) encOPEExpOTPair :=
      ComputableInPolyTime.listHeadDWithInput (by realize_ppt) (.const opeExpEmptyOTPair)
    realize_ppt [opeExpZeroBranchDistinguisher]

/-- Certified `Encryption.StageControlProfile` realization of `opeExpZeroBranchDistinguisher`. -/
theorem exists_withinOPEExpControl_opeExpZeroBranchDistinguisher (F : PrimeOrderGroupFamily) :
    ∃ B : Encryption.StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      ∀ n, WithinOPEExpControl n B (opeExpZeroBranchDistinguisher F) :=
  (isPPT_opeExpZeroBranchDistinguisher F).exists_withinOPEExpControl

private theorem eval_opeExpSenderRealGame_zeroBranch (F : PrimeOrderGroupFamily) (d : F.Desc)
    (n : ℕ) :
    opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) (opeExpZeroBranchDistinguisher F) n =
      (ProbComp.eval (F.sampleExp n d)).bind fun a : ℕ =>
        PMF.pure (decide ((a : ZMod (F.order d)) = 0)) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  unfold opeExpSenderRealGame opeExpZeroBranchDistinguisher opeExpSenderReply
    opeExpSenderReplyWithCoins opeExpReceiverKeys opeBuildChaffPairs opeSenderEvalPairs
    opeEvalPointNat opePolyEvalNat opeExpEncryptBranch
  simp only [PMF.monad_bind_eq_bind, PMF.pure_bind, ProbComp.eval_pure, ProbComp.eval_bind,
    ↓reduceIte, opeExpZeroBranchChoice, List.length_cons, List.length_nil, Nat.zero_add,
    OracleComp.replicate_zero, OracleComp.replicate_succ, ProbComp.eval_map, PMF.pure_map,
    PMF.bind_bind, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
    List.foldl_cons, List.foldl_nil, Nat.zero_mod, Nat.one_mul, Nat.mul_one,
    Nat.mod_eq_of_lt (F.prime_order d).one_lt, Bool.false_eq_true, List.headD_cons, F.smul_encode,
    F.add_encode, F.wordSub_encode, Nat.cast_zero, zero_smul, sub_zero, Nat.cast_one, one_smul]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  simp only [(F.encode_injective d).eq_iff, smul_eq_zero, F.generator_ne_zero d, or_false]
  by_cases ha : (a : ZMod (F.order d)) = 0 <;> simp [ha, PMF.bind_const]

private theorem eval_opeExpSenderIdealGame_zeroBranch (F : PrimeOrderGroupFamily) (d : F.Desc)
    (n : ℕ) :
    opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) (opeExpZeroBranchDistinguisher F) n =
      (ProbComp.eval (F.sampleExp n d)).bind fun a : ℕ =>
        (ProbComp.eval (F.sampleExp n d)).bind fun zU : ℕ =>
          PMF.pure
            (decide ((a : ZMod (F.order d)) = 0) && decide ((zU : ZMod (F.order d)) = 1)) := by
  unfold opeExpSenderIdealGame opeExpZeroBranchDistinguisher opeExpSimCiphertexts
    opeExpSimCiphertextsWithCoins
  simp only [PMF.monad_bind_eq_bind, PMF.pure_bind, ProbComp.eval_pure, ProbComp.eval_bind,
    ↓reduceIte, opeExpZeroBranchChoice, List.length_cons, List.length_nil, Nat.zero_add,
    OracleComp.replicate_zero, OracleComp.replicate_succ, ProbComp.eval_map, PMF.pure_map,
    PMF.bind_bind, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
    Bool.false_eq_true, List.headD_cons, F.smul_encode, (F.encode_injective d).eq_iff,
    smul_eq_zero, F.generator_ne_zero d, or_false, PMF.bind_const]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun zU => ?_))
  have h1 : ((zU : ZMod (F.order d)) • F.generator d = F.generator d) ↔
      (zU : ZMod (F.order d)) = 1 := by
    simpa only [one_smul] using (F.smul_generator_injective d).eq_iff (a := (zU : ZMod (F.order d)))
      (b := 1)
  simp only [h1]

/-- **Quantitative concrete fixed-group separation for plain-model semi-honest OPE
(`WithinOPEExpControl`):** an original standalone concrete bound in this library's framework.
Against the constant-group setup `fun _ => PMF.pure d`, `opeExpZeroBranchDistinguisher F` achieves
distinguishing advantage at least `(F.order d - 1) / (F.order d) ^ 2 - 3 / 2 ^ n` at every
security parameter `n`. -/
theorem advantage_opeExpSenderGame_zeroBranch_ge (F : PrimeOrderGroupFamily) (d : F.Desc)
    (n : ℕ) :
    ((F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 - (3 : ℝ≥0) / 2 ^ n ≤
      Game.advantage
        (opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
          (fun _ => 1) (opeExpZeroBranchDistinguisher F) n)
        (opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
          (fun _ => 1) (opeExpZeroBranchDistinguisher F) n) := by
  let q := F.order d
  have : NeZero q := ⟨(F.prime_order d).ne_zero⟩
  set GReal := opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (fun _ => 1) (opeExpZeroBranchDistinguisher F) n
  set GIdeal := opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0)
    (fun _ => 0) (fun _ => 1) (opeExpZeroBranchDistinguisher F) n
  let uReal : Game := (PMF.uniformOfFintype (ZMod q)).map fun a => decide (a = 0)
  let uIdeal : Game := (PMF.uniformOfFintype (ZMod q)).bind fun a =>
    (PMF.uniformOfFintype (ZMod q)).map fun zU => decide (a = 0) && decide (zU = 1)
  have hr : Game.advantage uReal GReal ≤ (1 : ℝ≥0) / 2 ^ n := by
    rw [show GReal = _ from eval_opeExpSenderRealGame_zeroBranch F d n, Game.advantage_comm]
    exact F.advantage_bind_sampleExp_le n d fun a => PMF.pure (decide (a = 0))
  have hi : Game.advantage GIdeal uIdeal ≤ (2 : ℝ≥0) / 2 ^ n := by
    rw [show GIdeal = _ from eval_opeExpSenderIdealGame_zeroBranch F d n]
    exact F.advantage_bind_sampleExp_pair_le n d fun a zU =>
      PMF.pure (decide (a = 0) && decide (zU = 1))
  have htri : Game.advantage uReal uIdeal ≤
      (1 : ℝ≥0) / 2 ^ n + Game.advantage GReal GIdeal + (2 : ℝ≥0) / 2 ^ n := by
    game_trans GReal, GIdeal using [hr, le_rfl, hi]
  rw [Game.advantage_uniformOfFintype_single_vs_pair_eq, ZMod.card] at htri
  refine tsub_le_iff_right.mpr (htri.trans_eq ?_)
  rw [add_right_comm, ← add_div, add_comm]
  norm_num

/-- Concrete single-parameter refutation of fixed-group `IndistinguishableWithin` for
plain-model semi-honest OPE whenever `ε n B < (F.order d - 1) / (F.order d) ^ 2 - 3 / 2 ^ n` at a
certified profile `B` of `opeExpZeroBranchDistinguisher`. -/
theorem not_opeExpSender_indistinguishableWithin_const_at (F : PrimeOrderGroupFamily) (d : F.Desc)
    {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hneg : ∃ B : Encryption.StageControlProfile, ∃ n,
      WithinOPEExpControl n B (opeExpZeroBranchDistinguisher F) ∧
        ε n B < ((F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 - (3 : ℝ≥0) / 2 ^ n) :
    ¬ Game.IndistinguishableWithin
      (opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1))
      (opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1))
      WithinOPEExpControl ε := by
  obtain ⟨B, n, hw, hlt⟩ := hneg
  exact Game.IndistinguishableWithin.not_of_lt n B (opeExpZeroBranchDistinguisher F) hw
    (hlt.trans_le (advantage_opeExpSenderGame_zeroBranch_ge F d n))

/-- Concrete asymptotic refutation: no error surface `ε` that is negligible for polynomially
bounded `Encryption.StageControlProfile`s can witness `IndistinguishableWithin` on a fixed group
`PMF.pure d` (showing that the computational `DDH` hardness assumption is load-bearing). -/
theorem not_opeExpSender_indistinguishableWithin_const (F : PrimeOrderGroupFamily) (d : F.Desc)
    {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hneg : ∀ B : Encryption.StageControlProfile, PolynomiallyBounded B.choose.profile →
      PolynomiallyBounded B.guess.profile → Negligible fun n => ε n B) :
    ¬ Game.IndistinguishableWithin
      (opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1))
      (opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1))
      WithinOPEExpControl ε := by
  obtain ⟨B, hBc, hBg, hw⟩ := exists_withinOPEExpControl_opeExpZeroBranchDistinguisher F
  intro hind
  have hε := hneg B hBc hBg
  have hconst : Negligible fun _ : ℕ =>
      ((F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 := by
    have hle : ∀ n, ((F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 ≤
        ε n B + (3 : ℝ≥0) / 2 ^ n := fun n =>
      tsub_le_iff_right.mp ((advantage_opeExpSenderGame_zeroBranch_ge F d n).trans
        (hind n B (opeExpZeroBranchDistinguisher F) (hw n)))
    negligible using hle
  refine not_negligible_const (div_ne_zero ?_ ?_) hconst
  · exact_mod_cast Nat.sub_ne_zero_of_lt (F.prime_order d).one_lt
  · exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)

end

end Cslib.Crypto.ObliviousPolyEval
