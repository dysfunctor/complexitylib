/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.ObliviousPolyEval.Security
public import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Computational.ObliviousPolyEval.Concrete
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for word-level Naor–Pinkas OPE and computational security

Concrete execution and boundary checks over the order-11 Schnorr subgroup modulo `23`
(`schnorrGroups`, `d23`) plus a generic fixed-group non-vacuity witness showing that
`PrimeOrderGroupFamily.DDH` is load-bearing in `DDH.opeExpSenderPrivacy`:

1. **Scalar OPE end-to-end execution:** `opeBuildChaffPairs`, `opeSenderEvalPairs`, `opeSelectOT`,
   and `opeInterpolateZeroNat` recover `P(4) = 5 (mod 11)` for `P(y) = 3 + 2 y + y²`, `dP = 2`,
   `k = 1`, `dR = 2`, `pts = [1, 2, 3]`, while flipping a choice bit changes the OT-selected view.
2. **Exponent-domain OPE end-to-end execution (`decide` + `opeExp_complete`):**
   `opeExpReceiverKeys`, `opeExpSenderReplyWithCoins`, and `opeExpDecryptSelected` recover the
   exact encoded group elements `Q(xᵢ, S(xᵢ)) • g` on `d23` (while flipping a choice bit fails),
   and `opeExpReceiverReconstruct` recovers `5 • g = P(4) • g`.
3. **Full-table non-hiding witness:** instantiating `opeChaffTable_full_ne_of_ne` on `d23` with
   `k = 1`, `pts = [1, 2]`, and `n = 4` separates secrets `0` and `1`.
4. **Fixed-group non-vacuity (`not_opeExpSenderPrivacy_const`):** for every
   `PrimeOrderGroupFamily F` and every fixed `d : F.Desc`, the uniform strict-PPT adversary
   `opeExpZeroBranchDistinguisher` distinguishes `opeExpSenderRealGame` (probability `1 / q` up
   to `1 / 2ⁿ`) from `opeExpSenderIdealGame` (probability `1 / q²` up to `2 / 2ⁿ`), refuting
   `OPEExpSenderPrivacy F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)`
   `(fun _ => 1)`.
-/

public section

namespace CslibFrontierTests.Crypto.ObliviousPolyEvalSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.ObliviousPolyEval
  Cslib.Crypto.PrimeOrderGroupFamily Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete Schnorr group (`p = 23`, `q = 11`, `g = 2`) execution and boundary tests -/

/-- Order-11 Schnorr subgroup modulo `23` with generator `2`. -/
@[expose] def d23 : schnorrGroups.Desc where
  modulus := 23
  order := 11
  generatorResidue := 2
  prime_modulus := by norm_num
  prime_order := by norm_num
  one_lt_generator := by norm_num
  generator_lt := by norm_num
  generator_pow := by norm_num

/-- Concrete scalar OPE round-trip and wrong-bit boundary on `d23` (`q = 11`):
`P(y) = 3 + 2 y + y²`, `α = 4`, `sTail = [5]`, `rTail = [6, 7]`, `pts = [1, 2, 3]`,
`chaff = [8, 9, 10]`, `bits = [false, true, false]` yields `P(4) = 27 ≡ 5 (mod 11)` via
`opeInterpolateZeroNat`, while flipping the first OT bit alters `opeSelectOT`. -/
theorem scalar_ope_d23_complete_and_boundary :
    let q := schnorrGroups.order d23
    let pCoeffs := [3, 2, 1]
    let pts := [1, 2, 3]
    let bits := [false, true, false]
    let pairs := opeBuildChaffPairs q 4 [5] pts [8, 9, 10] bits
    let evalPairs := opeSenderEvalPairs q pCoeffs [6, 7] pts pairs
    opeInterpolateZeroNat q pts (opeSelectOT bits evalPairs) = 5 ∧
      opePolyEvalNat q pCoeffs 4 = 5 ∧
      opeSelectOT [true, true, false] evalPairs ≠ opeSelectOT bits evalPairs := by
  have hpts : (([1, 2, 3] : List ℕ).map (Nat.cast : ℕ → ZMod (schnorrGroups.order d23))).Nodup := by
    decide
  have : Fact (schnorrGroups.order d23).Prime := ⟨schnorrGroups.prime_order d23⟩
  have hcomp := ope_complete (q := schnorrGroups.order d23) (dP := 2) (k := 1) (dR := 2) (α := 4)
    (pCoeffs := [3, 2, 1]) (sTail := [5]) (rTail := [6, 7]) (pts := [1, 2, 3])
    (chaff := [8, 9, 10]) (bits := [false, true, false])
    (by decide) (by decide) (by decide) (by decide) hpts (by decide) (by decide) (by decide)
  have hev : opePolyEvalNat (schnorrGroups.order d23) [3, 2, 1] 4 = 5 := by decide
  have hflip :
      let q := schnorrGroups.order d23
      let pairs := opeBuildChaffPairs q 4 [5] [1, 2, 3] [8, 9, 10] [false, true, false]
      let evalPairs := opeSenderEvalPairs q [3, 2, 1] [6, 7] [1, 2, 3] pairs
      opeSelectOT [true, true, false] evalPairs ≠ opeSelectOT [false, true, false] evalPairs := by
    decide
  exact ⟨hcomp.trans hev, hev, hflip⟩

/-- Concrete exponent-domain OPE word-level decryption (`decide`) and reconstruction
(`opeExp_complete`) on `d23`, plus wrong-bit boundary rejection. -/
theorem exp_ope_d23_complete_and_boundary :
    let q := schnorrGroups.order d23
    let pCoeffs := [3, 2, 1]
    let pts := [1, 2, 3]
    let bits := [false, true, false]
    let recvCoins := [2, 3, 4]
    let gW := schnorrGroups.encode d23 (schnorrGroups.generator d23)
    let uWord := schnorrGroups.smul (d23, 7, gW)
    let pairs := opeBuildChaffPairs q 4 [5] pts [8, 9, 10] bits
    let evalPairs := opeSenderEvalPairs q pCoeffs [6, 7] pts pairs
    let pk0s := opeExpReceiverKeys schnorrGroups d23 uWord bits recvCoins
    let ctPairs := opeExpSenderReplyWithCoins schnorrGroups d23 pCoeffs [6, 7] pts pairs uWord
      pk0s [(5, 6), (7, 8), (9, 10)]
    let expectedWords := (opeSelectOT bits evalPairs).map fun y => schnorrGroups.smul (d23, y, gW)
    opeExpDecryptSelected schnorrGroups d23 bits recvCoins ctPairs = expectedWords ∧
      opeExpDecryptSelected schnorrGroups d23 [true, true, false] recvCoins ctPairs ≠
        expectedWords ∧
      opeExpReceiverReconstruct schnorrGroups d23 pts
        ((opeSelectOT bits evalPairs).map fun (y : ℕ) =>
          (y : ZMod q) • schnorrGroups.generator d23) =
        (5 : ZMod q) • schnorrGroups.generator d23 := by
  have hdec :
      let q := schnorrGroups.order d23
      let gW := schnorrGroups.encode d23 (schnorrGroups.generator d23)
      let uWord := schnorrGroups.smul (d23, 7, gW)
      let pairs := opeBuildChaffPairs q 4 [5] [1, 2, 3] [8, 9, 10] [false, true, false]
      let evalPairs := opeSenderEvalPairs q [3, 2, 1] [6, 7] [1, 2, 3] pairs
      let pk0s := opeExpReceiverKeys schnorrGroups d23 uWord [false, true, false] [2, 3, 4]
      let ctPairs := opeExpSenderReplyWithCoins schnorrGroups d23 [3, 2, 1] [6, 7] [1, 2, 3] pairs
        uWord pk0s [(5, 6), (7, 8), (9, 10)]
      let expectedWords := (opeSelectOT [false, true, false] evalPairs).map fun y =>
        schnorrGroups.smul (d23, y, gW)
      opeExpDecryptSelected schnorrGroups d23 [false, true, false] [2, 3, 4] ctPairs =
          expectedWords ∧
        opeExpDecryptSelected schnorrGroups d23 [true, true, false] [2, 3, 4] ctPairs ≠
          expectedWords := by
    decide
  have hrec := (opeExp_complete schnorrGroups d23 (dP := 2) (k := 1) (dR := 2) (α := 4)
    (pCoeffs := [3, 2, 1]) (sTail := [5]) (rTail := [6, 7]) (pts := [1, 2, 3])
    (chaff := [8, 9, 10]) (bits := [false, true, false]) (recvCoins := [2, 3, 4])
    (randPairs := [(5, 6), (7, 8), (9, 10)])
    ((7 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).2
  have hsel : opeSelectOT [false, true, false]
      (opeSenderEvalPairs (schnorrGroups.order d23) [3, 2, 1] [6, 7] [1, 2, 3]
        (opeBuildChaffPairs (schnorrGroups.order d23) 4 [5] [1, 2, 3] [8, 9, 10]
          [false, true, false])) =
      [1, 2, 3].map fun x =>
        opeEvalPointNat (schnorrGroups.order d23) [3, 2, 1] [6, 7] x
          (opePolyEvalNat (schnorrGroups.order d23) (4 :: [5]) x) :=
    opeSelectOT_senderEvalPairs_chaffPairs _ _ _ _ _ _ _ _ le_rfl le_rfl
  have hev : opePolyEvalNat (schnorrGroups.order d23) [3, 2, 1] 4 = 5 := by decide
  have hevZ : (opePolyOfList (schnorrGroups.order d23) [3, 2, 1]).eval
      (4 : ZMod (schnorrGroups.order d23)) = (5 : ZMod (schnorrGroups.order d23)) := by
    have h4 := opePolyEvalNat_cast_eq (schnorrGroups.order d23) [3, 2, 1] 4
    rw [hev] at h4
    simpa only [Nat.cast_ofNat] using h4.symm
  refine ⟨hdec.1, hdec.2, ?_⟩
  rw [hsel, List.map_map]
  simpa only [Function.comp_def, Nat.cast_ofNat, hevZ] using hrec

/-- Concrete instantiation of the full chaff-table non-hiding boundary on `d23`: with `k = 1`,
`pts = [1, 2]` (`k + 1 = 2`), and `n = 4`, secrets `0` and `1` induce distinct
full chaff-table laws. -/
theorem opeChaffTable_d23_full_ne :
    (ProbComp.eval (opeReceiverPrepare schnorrGroups 4 d23 1 0 [1, 2])).map Prod.snd ≠
      (ProbComp.eval (opeReceiverPrepare schnorrGroups 4 d23 1 1 [1, 2])).map Prod.snd :=
  opeChaffTable_full_ne_of_ne schnorrGroups 4 d23
    (hpts := by decide) (hcard := by decide) (hne := by decide)

/-! ### Generic fixed-group non-vacuity (`not_opeExpSenderPrivacy_const`) -/

/-- **Fixed-group non-vacuity of `OPEExpSenderPrivacy`:** for every `PrimeOrderGroupFamily F` and
every fixed descriptor `d : F.Desc`, `OPEExpSenderPrivacy` fails on `fun _ => PMF.pure d`, showing
that the `PrimeOrderGroupFamily.DDH` premise of `DDH.opeExpSenderPrivacy` is load-bearing. -/
theorem not_opeExpSenderPrivacy_const (F : PrimeOrderGroupFamily) (d : F.Desc) :
    ¬ OPEExpSenderPrivacy F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) := by
  intro hsec
  have hneg := hsec (opeExpZeroBranchDistinguisher F) (isPPT_opeExpZeroBranchDistinguisher F)
  have hconst : Negligible fun _ : ℕ =>
      ((F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 := by
    negligible using fun n => tsub_le_iff_right.mp (advantage_opeExpSenderGame_zeroBranch_ge F d n)
  exact not_negligible_const (div_ne_zero
    (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (F.prime_order d).one_lt))
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero))) hconst

/-! ### Concrete security, finite-control reduction, and sharpness checks (`Concrete.lean`) -/

example : opeOTHybridConcreteError 2 3 < 1 := by norm_num [opeOTHybridConcreteError]
example : opeLocalReceiverConcreteError 1 3 < 1 := by
  norm_num [opeLocalReceiverConcreteError]
example : opeExpReceiverKeysConcreteError 3 3 < 1 := by
  norm_num [opeExpReceiverKeysConcreteError]
example : opeExpOrderConcreteError (1 / 2) 11 1 2 7 < 1 :=
  opeExpOrderConcreteError_lt_one_of_bounds (by norm_num) le_rfl (by norm_num)

example :
    Game.IndistinguishableWithin
      (fun (D : ∀ _ d,
          (({0} : Finset (Fin ([1, 2] : List ℕ).length)) →
            ZMod (schnorrGroups.order d) × ZMod (schnorrGroups.order d)) → Game) n =>
        (PMF.pure d23).bind fun d =>
          ((ProbComp.eval (opeReceiverPrepare schnorrGroups n d 1 0 [1, 2])).map
            fun res (i : ({0} : Finset (Fin ([1, 2] : List ℕ).length))) =>
              let p := res.2.getD i.val.val (0, 0)
              ((p.1 : ZMod (schnorrGroups.order d)), (p.2 : ZMod (schnorrGroups.order d)))).bind
            (D n d))
      (fun (D : ∀ _ d,
          (({0} : Finset (Fin ([1, 2] : List ℕ).length)) →
            ZMod (schnorrGroups.order d) × ZMod (schnorrGroups.order d)) → Game) n =>
        (PMF.pure d23).bind fun d =>
          ((ProbComp.eval (opeReceiverPrepare schnorrGroups n d 1 1 [1, 2])).map
            fun res (i : ({0} : Finset (Fin ([1, 2] : List ℕ).length))) =>
              let p := res.2.getD i.val.val (0, 0)
              ((p.1 : ZMod (schnorrGroups.order d)), (p.2 : ZMod (schnorrGroups.order d)))).bind
            (D n d))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun n _ => opeLocalReceiverConcreteError 1 n) :=
  opeLocalReceiverPrivacy_indistinguishableWithin schnorrGroups (fun _ => PMF.pure d23)
    (fun _ => 1) (fun _ _ => [1, 2]) (fun _ _ => 0) (fun _ _ => 1)
    (fun _ _ _ => by decide)
    (fun _ d hd => by rw [PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; decide)
    (fun _ d hd => by rw [PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; decide)
    (fun _ _ => {0}) (fun _ _ _ => by decide)

example :
    (1 : ℝ≥0) - ((2 ^ (1 + 1) - 1 : ℕ) : ℝ≥0) / (schnorrGroups.order d23 : ℝ≥0) -
        ((1 + 1 : ℕ) : ℝ≥0) / 2 ^ 4 ≤
      Game.advantage
        (((ProbComp.eval (opeReceiverPrepare schnorrGroups 4 d23 1 0 [1, 2])).map Prod.snd).bind
          (opeFullChaffLagrangeDistinguisher (schnorrGroups.order d23) 1 0 [1, 2]))
        (((ProbComp.eval (opeReceiverPrepare schnorrGroups 4 d23 1 1 [1, 2])).map Prod.snd).bind
          (opeFullChaffLagrangeDistinguisher (schnorrGroups.order d23) 1 0 [1, 2])) ∧
      let I : Finset (Fin ([1, 2] : List ℕ).length) :=
        Finset.univ.image (Fin.castLE (by decide : 1 + 1 ≤ ([1, 2] : List ℕ).length))
      ¬ Game.IndistinguishableWithin
        (fun (D : (I → ZMod (schnorrGroups.order d23) × ZMod (schnorrGroups.order d23)) →
            Game) m =>
          ((ProbComp.eval (opeReceiverPrepare schnorrGroups m d23 1 0 [1, 2])).map
            fun res (i : I) =>
              let p := res.2.getD i.val.val (0, 0)
              ((p.1 : ZMod (schnorrGroups.order d23)), (p.2 : ZMod (schnorrGroups.order d23)))).bind
            D)
        (fun (D : (I → ZMod (schnorrGroups.order d23) × ZMod (schnorrGroups.order d23)) →
            Game) m =>
          ((ProbComp.eval (opeReceiverPrepare schnorrGroups m d23 1 1 [1, 2])).map
            fun res (i : I) =>
              let p := res.2.getD i.val.val (0, 0)
              ((p.1 : ZMod (schnorrGroups.order d23)), (p.2 : ZMod (schnorrGroups.order d23)))).bind
            D)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hnodup :
      ((([1, 2] : List ℕ).take (1 + 1)).map
        (Nat.cast : ℕ → ZMod (schnorrGroups.order d23))).Nodup := by
    decide
  have hne : (0 : ZMod (schnorrGroups.order d23)) ≠ (1 : ZMod (schnorrGroups.order d23)) := by
    decide
  refine ⟨advantage_opeChaffTable_full_ge schnorrGroups 4 d23 (by decide) hnodup hne, ?_⟩
  refine not_opeLocalReceiverPrivacy_indistinguishableWithin_of_card_succ schnorrGroups 4 d23
    (by decide) hnodup hne ?_
  rw [lt_tsub_iff_right, lt_tsub_iff_right]
  dsimp only [d23, schnorrGroups]
  norm_num

example :
    ((schnorrGroups.order d23 - 1 : ℕ) : ℝ≥0) / (schnorrGroups.order d23 : ℝ≥0) ^ 2 -
        (3 : ℝ≥0) / 2 ^ 6 ≤
      Game.advantage
        (opeExpSenderRealGame schnorrGroups (fun _ => PMF.pure d23) (fun _ => 1) (fun _ => 0)
          (fun _ => 0) (fun _ => 1) (opeExpZeroBranchDistinguisher schnorrGroups) 6)
        (opeExpSenderIdealGame schnorrGroups (fun _ => PMF.pure d23) (fun _ => 1) (fun _ => 0)
          (fun _ => 0) (fun _ => 1) (opeExpZeroBranchDistinguisher schnorrGroups) 6) ∧
      ¬ Game.IndistinguishableWithin
        (opeExpSenderRealGame schnorrGroups (fun _ => PMF.pure d23) (fun _ => 1) (fun _ => 0)
          (fun _ => 0) (fun _ => 1))
        (opeExpSenderIdealGame schnorrGroups (fun _ => PMF.pure d23) (fun _ => 1) (fun _ => 0)
          (fun _ => 0) (fun _ => 1))
        WithinOPEExpControl (fun _ _ => (1 / 1000 : ℝ≥0)) := by
  refine ⟨advantage_opeExpSenderGame_zeroBranch_ge schnorrGroups d23 6, ?_⟩
  obtain ⟨B, _, _, hw⟩ := exists_withinOPEExpControl_opeExpZeroBranchDistinguisher schnorrGroups
  refine not_opeExpSender_indistinguishableWithin_const_at schnorrGroups d23
    ⟨B, 6, hw 6, ?_⟩
  rw [lt_tsub_iff_right, show schnorrGroups.order d23 = 11 from rfl,
    show (11 - 1 : ℕ) = 10 from rfl]
  norm_num

end CslibFrontierTests.Crypto.ObliviousPolyEvalSecurity
