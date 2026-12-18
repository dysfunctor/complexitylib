/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.LWE.Module.Native

import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.PolyTime

/-!
# Finite-control concrete Decision Module-LWE bridges and even-modulus refutations

Provides the shared finite-control admissibility predicate `WithinModuleLWEControl` over
`ModuleLWE.encInput`, asymptotic recovery of `DecisionModuleLWEWith` and `DecisionModuleLWE`
(`decisionModuleLWEWith_of_controlWithin`, `decisionModuleLWE_of_controlWithin`), and the
input-reading rank-1 parity-at-`1` break (`parityAtOneModuleLWEDistinguisher`,
`exists_withinModuleLWEControl_parityAtOne`, `moduleLWE_advantage_parityAtOne_eq_quarter`, and
`not_decisionModuleLWEWith_of_evenMod_zeroNoise`) for even moduli `2 ∣ q` with zero noise.

## Scope

* All concrete admissibility predicates here use fixed finite-control profiles (`ControlProfile` /
  `WithinControlProfile`, `#5285`) rather than unbounded-control halting-time predicates.
* `parityAtOneModuleLWEDistinguisher` is a computable uniform strict-PPT distinguisher
  evaluating `a(1) ≡ 0 ∧ b(1) ≡ 0 (mod 2)` on encoded rank-1 `(A, b)` pairs; it achieves exact
  advantage `1 / 4` against rank-1 `ModuleLWE` for any `1 ≤ d`, even `2 ∣ q`, arbitrary secret
  distribution, and zero noise.

## Main definitions

* `Cslib.Crypto.WithinModuleLWEControl`: finite-control admissibility predicate for
  `ModuleLWE.Distinguisher m d n q` over `ModuleLWE.encInput`.
* `Cslib.Crypto.ModuleLWE.evalMod2`: evaluation of `Negacyclic (ZMod q) d` at `X = 1` mod `2`
  when `2 ∣ q`.
* `Cslib.Crypto.ModuleLWE.parityAtOneWord`, `Cslib.Crypto.ModuleLWE.parityAtOneDistinguisher`,
  `Cslib.Crypto.parityAtOneModuleLWEDistinguisher`: strict-PPT even-modulus parity-at-`1`
  distinguishers.

## Main results

* `Cslib.Crypto.decisionModuleLWEWith_of_controlWithin`,
  `Cslib.Crypto.decisionModuleLWE_of_controlWithin`: asymptotic `DecisionModuleLWEWith` /
  `DecisionModuleLWE` recovery from finite-control `WithinModuleLWEControl` bounds.
* `Cslib.Crypto.ModuleLWE.evalMod2_add`, `Cslib.Crypto.ModuleLWE.evalMod2_one`,
  `Cslib.Crypto.ModuleLWE.evalMod2_mul`, `Cslib.Crypto.ModuleLWE.uniform_evalMod2_zero_prob`:
  ring-homomorphism properties and uniform parity distribution of `evalMod2`.
* `Cslib.Crypto.ModuleLWE.computableInPolyTime_parityAtOneWord`,
  `Cslib.Crypto.ModuleLWE.exists_withinControlProfile_parityAtOne`,
  `Cslib.Crypto.exists_withinModuleLWEControl_parityAtOne`: polynomial-time and finite-control
  certificates for the parity-at-`1` attackers.
* `Cslib.Crypto.moduleLWE_advantage_parityAtOne_eq_quarter`,
  `Cslib.Crypto.not_decisionModuleLWEWith_of_evenMod_zeroNoise`: exact `1 / 4` advantage and
  asymptotic refutation of rank-1 `DecisionModuleLWEWith` at even modulus and zero noise.

## References

* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010]
* [A. Langlois and D. Stehlé, *Worst-case to average-case reductions for module lattices*,
  Section 4][LangloisStehle2015]
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal _root_.Matrix

/-- Finite-control admissibility predicate for `ModuleLWE.Distinguisher m d n q` over
`ModuleLWE.encInput`. -/
abbrev WithinModuleLWEControl (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (_κ : ℕ) (B : ControlProfile)
    (D : ModuleLWE.Distinguisher m d n q) : Prop :=
  WithinControlProfile (ModuleLWE.encInput m d n q) encBool _κ B fun x =>
    D x.secParam x.matrix x.target

/-- Recover asymptotic `DecisionModuleLWEWith` from finite-control `WithinModuleLWEControl` bounds
that are negligible along every polynomially bounded step profile (`#4088`, `#5285`). -/
theorem decisionModuleLWEWith_of_controlWithin (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ)))
    (error : (κ : ℕ) → PMF (Fin (m κ) → Fin (n κ) → ZMod (q κ)))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl m d n q) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    DecisionModuleLWEWith m d n q secret error := by
  intro D hD
  rcases exists_withinControlProfile_of_isPPTOn hD with ⟨B, hpoly, hB⟩
  exact negligible_of_le (hneg B hpoly) fun κ => hconc κ B D (hB κ)

/-- Recover uniform-secret `DecisionModuleLWE` from finite-control `WithinModuleLWEControl` bounds
that are negligible along every polynomially bounded step profile (`#4088`, `#5285`). -/
theorem decisionModuleLWE_of_controlWithin (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (noise : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ)))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame
        (PMF.uniformOfFintype (Fin (d κ) → Fin (n κ) → ZMod (q κ)))
        (PMF.pi fun _ => noise κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl m d n q) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    DecisionModuleLWE m d n q noise :=
  decisionModuleLWEWith_of_controlWithin m d n q _ _ hconc hneg

namespace ModuleLWE

/-! ### Even-modulus parity-at-`1` evaluation and distinguishers -/

/-- Evaluates a `Negacyclic (ZMod q) d` polynomial at `X = 1` modulo `2` when `2 ∣ q`. -/
@[expose] def evalMod2 (q d : ℕ) (h2 : 2 ∣ q) (p : Negacyclic (ZMod q) d) : ZMod 2 :=
  ∑ i : Fin d, ZMod.castHom h2 (ZMod 2) (p.coeffs i)

/-- `evalMod2` respects polynomial addition. -/
theorem evalMod2_add (q d : ℕ) (h2 : 2 ∣ q) (a b : Negacyclic (ZMod q) d) :
    evalMod2 q d h2 (a + b) = evalMod2 q d h2 a + evalMod2 q d h2 b := by
  simp only [evalMod2, Negacyclic.coeffs_add, Pi.add_apply, map_add, Finset.sum_add_distrib]

/-- `evalMod2` maps `1` to `1` when `1 ≤ d`. -/
theorem evalMod2_one (q d : ℕ) (hd : 1 ≤ d) (h2 : 2 ∣ q) :
    evalMod2 q d h2 1 = 1 := by
  unfold evalMod2
  rw [Finset.sum_eq_single ⟨0, hd⟩]
  · simp only [Negacyclic.coeffs_one, ↓reduceIte, map_one]
  · intro i _ hi
    have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    simp [Negacyclic.coeffs_one, hi0]
  · simp

private lemma rotMatrix_col_sum_cast (q d : ℕ) (h2 : 2 ∣ q)
    (a : Negacyclic (ZMod q) d) (j : Fin d) :
    (∑ i : Fin d, ZMod.castHom h2 (ZMod 2) (Cslib.rotMatrix a.coeffs i j)) =
      evalMod2 q d h2 a := by
  have : NeZero d := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)⟩
  have hsum : (∑ i : Fin d, ZMod.castHom h2 (ZMod 2) (Cslib.rotMatrix a.coeffs i j)) =
      ∑ i : Fin d, ZMod.castHom h2 (ZMod 2) (a.coeffs (i - j)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : (i - j : Fin d) =
        ⟨if j.val ≤ i.val then i.val - j.val else d + i.val - j.val,
          by split_ifs <;> omega⟩ := by
      ext
      rw [Fin.val_sub]
      dsimp only
      split_ifs with h
      · rw [show d - j.val + i.val = (i.val - j.val) + d by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [Cslib.rotMatrix, Matrix.of_apply, hsub]
    split_ifs
    · rfl
    · rw [map_neg]
      exact (by decide : ∀ x : ZMod 2, -x = x) _
  rw [hsum]
  exact (Equiv.subRight j).sum_comp (fun x => ZMod.castHom h2 (ZMod 2) (a.coeffs x))

/-- `evalMod2` respects negacyclic polynomial multiplication. -/
theorem evalMod2_mul (q d : ℕ) (h2 : 2 ∣ q) (a b : Negacyclic (ZMod q) d) :
    evalMod2 q d h2 (a * b) = evalMod2 q d h2 a * evalMod2 q d h2 b := by
  unfold evalMod2
  simp only [Negacyclic.coeffs_mul, Cslib.negacyclicMul, Matrix.mulVec, dotProduct,
    map_sum, map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, rotMatrix_col_sum_cast, ← Finset.mul_sum]
  rfl

private lemma uniform_evalMod2_card_eq (d q : ℕ) [NeZero q] (hd : 1 ≤ d) (h2 : 2 ∣ q) :
    2 * (Finset.univ.filter fun a : Negacyclic (ZMod q) d =>
      evalMod2 q d h2 a = 0).card = Fintype.card (Negacyclic (ZMod q) d) := by
  have hadd : ∀ a : Negacyclic (ZMod q) d,
      evalMod2 q d h2 (a + 1) = evalMod2 q d h2 a + 1 := fun a => by
    rw [evalMod2_add, evalMod2_one q d hd h2]
  let e : Negacyclic (ZMod q) d ≃ Negacyclic (ZMod q) d := Equiv.addRight 1
  have heq : (Finset.univ.filter fun a : Negacyclic (ZMod q) d => evalMod2 q d h2 a = 0).card =
      (Finset.univ.filter fun a : Negacyclic (ZMod q) d => evalMod2 q d h2 a = 1).card := by
    refine Finset.card_bij (fun a _ => e a) (fun a ha => ?_) (fun _ _ _ _ h => e.injective h)
      fun b hb => ⟨e.symm b, ?_, by simp⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      change evalMod2 q d h2 (a + 1) = 1
      rw [hadd, ha, zero_add]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      change evalMod2 q d h2 (b + -1) = 0
      have hb0 := hadd (b + -1)
      simp only [neg_add_cancel_right] at hb0
      rcases ZMod.eq_zero_or_one (evalMod2 q d h2 (b + -1)) with hz | ho
      · exact hz
      · rw [ho, hb] at hb0
        exact absurd hb0 (by decide)
  have hpart : (Finset.univ.filter fun a : Negacyclic (ZMod q) d =>
        evalMod2 q d h2 a = 0).card +
      (Finset.univ.filter fun a : Negacyclic (ZMod q) d => evalMod2 q d h2 a = 1).card =
      Fintype.card (Negacyclic (ZMod q) d) := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => ZMod.eq_zero_or_one _⟩
    · rw [Finset.disjoint_filter]
      intro a _ h0 h1
      rw [h0] at h1
      exact absurd h1 (by decide)
  omega

/-- Under a uniform polynomial draw, `evalMod2 q d h2 a = 0` holds with probability `1 / 2`. -/
theorem uniform_evalMod2_zero_prob (d q : ℕ) [NeZero q] (hd : 1 ≤ d) (h2 : 2 ∣ q) :
    ((PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        PMF.pure (decide (evalMod2 q d h2 a = 0))) true = (1 / 2 : ENNReal) := by
  have hhalf := uniform_evalMod2_card_eq d q hd h2
  rw [PMF.bind_apply]
  have hsum : (∑ a : Negacyclic (ZMod q) d,
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)) a *
        PMF.pure (decide (evalMod2 q d h2 a = 0)) true) =
      ((Finset.univ.filter fun a : Negacyclic (ZMod q) d =>
        evalMod2 q d h2 a = 0).card : ENNReal) *
        (Fintype.card (Negacyclic (ZMod q) d) : ENNReal)⁻¹ := by
    simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : evalMod2 q d h2 a = 0 <;> simp [ha, eq_comm]
  rw [tsum_eq_sum (s := Finset.univ) (fun _ h => absurd (Finset.mem_univ _) h), hsum,
    ← hhalf, Nat.cast_mul, Nat.cast_ofNat]
  have hcard_ne : (Finset.univ.filter fun a : Negacyclic (ZMod q) d =>
      evalMod2 q d h2 a = 0).card ≠ 0 := by
    intro h0
    have htot := Fintype.card_pos (α := Negacyclic (ZMod q) d)
    omega
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl ENNReal.ofNat_ne_top),
    mul_left_comm,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hcard_ne) (ENNReal.natCast_ne_top _),
    mul_one, one_div]

/-- Folded bit-parity of a residue list `xs : List ℕ`. -/
@[expose] def natListParity (xs : List ℕ) : Bool :=
  xs.foldl (fun acc x => xor acc ((Nat.bits x).headD false)) false

/-- Parity-at-`1` word recognizer for encoded rank-1 `ModuleLWE` samples `(A, b)`:
evaluates `!(sum of A's col-0 bits) && !(sum of b's bits)`, testing
`a(1) ≡ 0 ∧ b(1) ≡ 0 (mod 2)`. -/
@[expose] def parityAtOneWord (w : List Bool) : Bool :=
  let (aBits, bResidues) := sampleDecoder.decode w
  let rows := Decoder.nat.list.list.decode aBits
  !(natListParity (rows.map fun r => r.headD 0)) && !(natListParity bResidues)

/-- Input-reading word-level distinguisher running `parityAtOneWord`. -/
@[expose] def parityAtOneDistinguisher : Cslib.Crypto.Distinguisher :=
  fun _ w => pure (parityAtOneWord w)

private lemma bits_headD_zmod2 (n : ℕ) :
    (((Nat.bits n).headD false).toNat : ZMod 2) = (n : ZMod 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hne : n.div2 = 0 → n.bodd = true := by
      intro hd
      have h2 := Nat.bodd_add_div2 n
      rw [hd, mul_zero, add_zero] at h2
      cases hb : n.bodd <;> simp_all
    have hbits : Nat.bits n = n.bodd :: Nat.bits n.div2 := by
      conv_lhs => rw [← Nat.bit_bodd_div2 n, Nat.bits_append_bit n.div2 n.bodd hne]
    rw [hbits, List.headD_cons, ← ZMod.natCast_mod n 2, Nat.mod_two_of_bodd]

private lemma bool_xor_eq_add_zmod2 (acc : Bool) (n : ℕ) :
    ((xor acc ((Nat.bits n).headD false)).toNat : ZMod 2) =
      (acc.toNat : ZMod 2) + (n : ZMod 2) := by
  rw [← bits_headD_zmod2 n]
  cases acc <;> cases (Nat.bits n).headD false <;> decide

private lemma foldl_parity_eq_sum_zmod2 (xs : List ℕ) (init : Bool) :
    ((xs.foldl (fun acc x => xor acc ((Nat.bits x).headD false)) init).toNat : ZMod 2) =
      (init.toNat : ZMod 2) + (xs.map (Nat.cast : ℕ → ZMod 2)).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, bool_xor_eq_add_zmod2, List.map_cons, List.sum_cons, add_assoc]

/-- Folded bit-parity of the `.val` residue list of `v : Fin d → ZMod q` equals
`(evalMod2 q d h2 (Negacyclic.ofCoeffs v)).val`. -/
theorem foldl_parity_ofFn_zmod (d q : ℕ) [NeZero q] (h2 : 2 ∣ q)
    (v : Fin d → ZMod q) :
    (natListParity (List.ofFn fun i : Fin d => (v i).val)).toNat =
      (evalMod2 q d h2 (Negacyclic.ofCoeffs v)).val := by
  have hmod : ((natListParity (List.ofFn fun i : Fin d => (v i).val)).toNat : ZMod 2) =
      evalMod2 q d h2 (Negacyclic.ofCoeffs v) := by
    rw [natListParity, foldl_parity_eq_sum_zmod2, List.map_ofFn, List.sum_ofFn]
    simp only [Bool.toNat_false, Nat.cast_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((v i).val : ZMod 2) = ZMod.castHom h2 (ZMod 2) (Negacyclic.ofCoeffs v |>.coeffs i)
    rw [← map_natCast (ZMod.castHom h2 (ZMod 2)) (v i).val, ZMod.natCast_zmod_val]
  cases hfl : natListParity (List.ofFn fun i : Fin d => (v i).val) <;>
    · rw [hfl] at hmod; rw [← hmod]; decide

/-- Negated bit-parity of `List.ofFn (fun i => (v i).val)` equals
`decide (evalMod2 q d h2 (ofCoeffs v) = 0)`. -/
theorem not_natListParity_ofFn_eq_decide_evalMod2 (d q : ℕ) [NeZero q] (h2 : 2 ∣ q)
    (v : Fin d → ZMod q) :
    (!natListParity (List.ofFn fun i : Fin d => (v i).val)) =
      decide (evalMod2 q d h2 (Negacyclic.ofCoeffs v) = 0) := by
  have hfl := foldl_parity_ofFn_zmod d q h2 v
  cases hb : natListParity (List.ofFn fun i : Fin d => (v i).val) <;> rw [hb] at hfl
  · simp only [Bool.not_false, Bool.toNat_false] at hfl ⊢
    exact (decide_eq_true ((ZMod.val_eq_zero _).mp hfl.symm)).symm
  · simp only [Bool.not_true, Bool.toNat_true] at hfl ⊢
    have hne : evalMod2 q d h2 (Negacyclic.ofCoeffs v) ≠ 0 := by
      intro h0
      rw [h0, ZMod.val_zero] at hfl
      exact Nat.one_ne_zero hfl
    exact (decide_eq_false hne).symm

private lemma headD_ofFn_nat {m : ℕ} (hm : 0 < m) (f : Fin m → ℕ) :
    (List.ofFn f).headD 0 = f ⟨0, hm⟩ := by
  cases m with
  | zero => omega
  | succ k => simp [List.ofFn_succ]

private lemma encodeMatrix_col0 (d q : ℕ) (hd : 1 ≤ d)
    (A : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q)) :
    (Decoder.nat.list.list.decode (ModuleSIS.encodeMatrix A)).map (fun r => r.headD 0) =
      List.ofFn fun i : Fin d => (A 0 0 i).val := by
  have hrows : Decoder.nat.list.list.decode (ModuleSIS.encodeMatrix A) =
      List.ofFn fun i : Fin (1 * d) => List.ofFn fun j : Fin (1 * d) =>
        (expandModuleMatrix A i j).val := Decoder.nat.list.list.decode_enc _
  rw [hrows, List.map_ofFn]
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  have hi_d : i < d := by simpa using hi2
  simp only [List.getElem_ofFn, Function.comp_apply, headD_ofFn_nat (by omega : 0 < 1 * d)]
  have hexp := expandModuleMatrix_apply A 0 ⟨i, hi_d⟩ 0 ⟨0, hd⟩
  have hf1 : finProdFinEquiv (0, ⟨i, hi_d⟩) = (⟨i, by simpa using hi1⟩ : Fin (1 * d)) := by
    ext; simp [finProdFinEquiv]
  have hf2 : finProdFinEquiv (0, (⟨0, hd⟩ : Fin d)) = (⟨0, by omega⟩ : Fin (1 * d)) := by
    ext; simp [finProdFinEquiv]
  rw [← hf1, ← hf2, hexp]
  simp [Cslib.rotMatrix]

/-- Flattening a rank-1 polynomial vector gives its coefficient residue list in order. -/
theorem flattenPolyVec_list (d q : ℕ) (b : Fin 1 → Fin d → ZMod q) :
    (List.ofFn fun c : Fin (1 * d) => (flattenPolyVec b c).val) =
      List.ofFn fun i : Fin d => (b 0 i).val := by
  refine List.ext_getElem (by simp) fun i _ hi2 => ?_
  have hi_d : i < d := by simpa using hi2
  simp only [List.getElem_ofFn, flattenPolyVec]
  congr 1
  simp [Fin.divNat, Fin.modNat, Nat.div_eq_of_lt hi_d, Nat.mod_eq_of_lt hi_d]

/-- Characterization of `parityAtOneWord` on encoded rank-1 `ModuleLWE` samples `(A, b)`. -/
theorem parityAtOneWord_encodeSample (d q : ℕ) [NeZero q] (hd : 1 ≤ d) (h2 : 2 ∣ q)
    (A : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q)) (b : Fin 1 → Fin d → ZMod q) :
    parityAtOneWord (encodeSample (A, b)) =
      (decide (evalMod2 q d h2 (Negacyclic.ofCoeffs (A 0 0)) = 0) &&
        decide (evalMod2 q d h2 (Negacyclic.ofCoeffs (b 0)) = 0)) := by
  have hb := not_natListParity_ofFn_eq_decide_evalMod2 d q h2 (b 0)
  rw [← flattenPolyVec_list d q b] at hb
  have ha' := not_natListParity_ofFn_eq_decide_evalMod2 d q h2 (A 0 0)
  rw [← encodeMatrix_col0 d q hd A] at ha'
  have hdec : sampleDecoder.decode (encodeSample (A, b)) =
      (ModuleSIS.encodeMatrix A, List.ofFn fun c => (flattenPolyVec b c).val) :=
    sampleDecoder.decode_enc _
  unfold parityAtOneWord
  rw [hdec]
  exact congrArg₂ (· && ·) ha' hb

/-- Polynomial-time computability of `natListParity`. -/
@[fun_prop]
theorem computableInPolyTime_natListParity :
    ComputableInPolyTime natListParity (encList encNat) encBool := by
  let step : Unit → Bool → ℕ → Bool := fun _ acc x => xor acc ((Nat.bits x).headD false)
  have hstep : ComputableInPolyTime (fun p : (Unit × Bool) × ℕ => step p.1.1 p.1.2 p.2)
      (encProd (encProd encUnit encBool) encNat) encBool := by
    have hbit : ComputableInPolyTime (fun n : ℕ => (Nat.bits n).headD false) encNat encBool :=
      (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
        (ComputableInPolyTime.of_eq fun _ => rfl)
    dsimp only [step]; polytime
  exact ComputableInPolyTime.foldlWith (encIn := encList encNat) (encA := encNat)
    (encB := encBool) (encL := encList encNat) (encP := encUnit)
    (ComputableInPolyTime.const ()) ComputableInPolyTime.id' (ComputableInPolyTime.const false)
    hstep (B := fun _ => 1) (by growth_poly) fun _ _ _ => by simp

/-- Polynomial-time computability of `parityAtOneWord`. -/
theorem computableInPolyTime_parityAtOneWord :
    ComputableInPolyTime parityAtOneWord encBits encBool := by
  have hdec : ComputableInPolyTime (fun w => sampleDecoder.decode w)
      encBits (encProd encBits (encList encNat)) := sampleDecoder.computableInPolyTime
  have hrows : ComputableInPolyTime
      (fun w => Decoder.nat.list.list.decode (sampleDecoder.decode w).1)
      encBits (encList (encList encNat)) :=
    Decoder.nat.list.list.computableInPolyTime.comp
      ((ComputableInPolyTime.fst encBits (encList encNat)).comp hdec)
  have hheads : ComputableInPolyTime
      (fun w => (Decoder.nat.list.list.decode (sampleDecoder.decode w).1).map fun r => r.headD 0)
      encBits (encList encNat) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.headD (encA := encNat) 0)).comp hrows
  have hA := computableInPolyTime_natListParity.comp hheads
  have hB := computableInPolyTime_natListParity.comp
    ((ComputableInPolyTime.snd encBits (encList encNat)).comp hdec)
  have hcomb : ComputableInPolyTime (fun p : Bool × Bool => !p.1 && !p.2)
      (encProd encBool encBool) encBool := by
    polytime
  exact hcomb.comp (hA.prod hB)

/-- Independent uniform pair `(a, b)` over `Negacyclic (ZMod q) d` satisfies `evalMod2 a = 0`
and `evalMod2 b = 0` simultaneously with probability `1 / 4` when `1 ≤ d` and `2 ∣ q`. -/
theorem uniform_evalMod2_pair_prob (d q : ℕ) [NeZero q] (hd : 1 ≤ d) (h2 : 2 ∣ q) :
    ((PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun b =>
        PMF.pure (decide (evalMod2 q d h2 a = 0) && decide (evalMod2 q d h2 b = 0))) true =
      (1 / 4 : ENNReal) := by
  rw [PMF.bind_apply]
  have hstep (a : Negacyclic (ZMod q) d) :
      ((PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun b =>
          PMF.pure (decide (evalMod2 q d h2 a = 0) &&
            decide (evalMod2 q d h2 b = 0))) true =
        PMF.pure (decide (evalMod2 q d h2 a = 0)) true * (1 / 2 : ENNReal) := by
    by_cases ha : evalMod2 q d h2 a = 0
    · simp only [ha, decide_true, Bool.true_and, PMF.pure_apply, ↓reduceIte, one_mul]
      exact uniform_evalMod2_zero_prob d q hd h2
    · simp [ha]
  simp_rw [hstep, ← mul_assoc, ENNReal.tsum_mul_right, ← PMF.bind_apply,
    uniform_evalMod2_zero_prob d q hd h2, one_div]
  rw [← ENNReal.mul_inv (Or.inr ENNReal.ofNat_ne_top) (Or.inl ENNReal.ofNat_ne_top)]
  norm_num

/-- Explicit `WithinDistinguisherControl` witness for `parityAtOneDistinguisher`. -/
theorem exists_withinControlProfile_parityAtOne :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ κ, WithinDistinguisherControl κ B parityAtOneDistinguisher := by
  have hcomp : ComputableInPolyTime (fun x : ℕ × List Bool => parityAtOneWord x.2)
      (encProd encUnary encBits) encBool :=
    computableInPolyTime_parityAtOneWord.comp (ComputableInPolyTime.snd encUnary encBits)
  exact exists_withinControlProfile_of_isPPTOn hcomp.isPPTOn

end ModuleLWE

/-- Input-reading rank-1 `ModuleLWE` distinguisher running `ModuleLWE.parityAtOneWord`. -/
@[expose] def parityAtOneModuleLWEDistinguisher (d q : ℕ → ℕ) :
    ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) d q :=
  ModuleLWE.Distinguisher.ofWords ModuleLWE.parityAtOneDistinguisher

/-- `parityAtOneModuleLWEDistinguisher` is uniform strict PPT (`ModuleLWE.Distinguisher.IsPPT`)
and admits a uniform `WithinModuleLWEControl` profile across all security parameters. -/
theorem exists_withinModuleLWEControl_parityAtOne (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)] :
    (parityAtOneModuleLWEDistinguisher d q).IsPPT ∧
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ κ, WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q κ B
        (parityAtOneModuleLWEDistinguisher d q) := by
  have hsnd : ComputableInPolyTime (fun p : ℕ × List Bool => p.2)
      (encProd encUnary encBits) encBits := by polytime
  have hraw : ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) d q =>
        ModuleLWE.encodeSample (x.matrix, x.target))
      (ModuleLWE.encInput (fun _ => 1) (fun _ => 1) d q) encBits :=
    hsnd.comp (ComputableInPolyTime.of_eq (f := ModuleLWE.Input.words) fun _ => rfl)
  have hppt : (parityAtOneModuleLWEDistinguisher d q).IsPPT :=
    (ModuleLWE.computableInPolyTime_parityAtOneWord.comp hraw).isPPTOn
  exact ⟨hppt, exists_withinControlProfile_of_isPPTOn hppt⟩

private lemma uniform_map_ofCoeffs_mat {d q : ℕ} [NeZero q] :
    (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))).map
        (fun A => Negacyclic.ofCoeffs (A 0 0)) =
      PMF.uniformOfFintype (Negacyclic (ZMod q) d) :=
  PMF.uniformOfFintype_map_equiv
    ((Matrix.of.symm.trans ((Equiv.funUnique (Fin 1) _).trans (Equiv.funUnique (Fin 1) _))).trans
      Negacyclic.coeffsEquiv.symm)

private lemma uniform_map_ofCoeffs_vec {d q : ℕ} [NeZero q] :
    (PMF.uniformOfFintype (Fin 1 → Fin d → ZMod q)).map
        (fun b => Negacyclic.ofCoeffs (b 0)) =
      PMF.uniformOfFintype (Negacyclic (ZMod q) d) :=
  PMF.uniformOfFintype_map_equiv ((Equiv.funUnique (Fin 1) _).trans Negacyclic.coeffsEquiv.symm)

private lemma bind_uniform_mat {d q : ℕ} [NeZero q] {α : Type}
    (f : Negacyclic (ZMod q) d → PMF α) :
    (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))).bind
      (fun A => f (Negacyclic.ofCoeffs (A 0 0))) =
    (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind f := by
  rw [← uniform_map_ofCoeffs_mat, PMF.bind_map]
  rfl

private lemma bind_uniform_vec {d q : ℕ} [NeZero q] {α : Type}
    (f : Negacyclic (ZMod q) d → PMF α) :
    (PMF.uniformOfFintype (Fin 1 → Fin d → ZMod q)).bind
      (fun b => f (Negacyclic.ofCoeffs (b 0))) =
    (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind f := by
  rw [← uniform_map_ofCoeffs_vec, PMF.bind_map]
  rfl

private lemma moduleLWE_realGame_parityAtOne_prob (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (κ : ℕ) (hd : 1 ≤ d κ) (h2 : 2 ∣ q κ) :
    ModuleLWE.realGame (secret κ) (PMF.pure 0)
      (parityAtOneModuleLWEDistinguisher d q κ) true = (1 / 2 : ENNReal) := by
  simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, parityAtOneModuleLWEDistinguisher,
    ModuleLWE.Distinguisher.ofWords, ModuleLWE.parityAtOneDistinguisher, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.pure_bind]
  have hword (A : Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)))
      (s : Fin 1 → Fin (d κ) → ZMod (q κ)) :
      ModuleLWE.parityAtOneWord (ModuleLWE.encodeSample (A, ModuleLWE.sample A s 0)) =
        decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 (Negacyclic.ofCoeffs (A 0 0)) = 0) := by
    rw [ModuleLWE.parityAtOneWord_encodeSample (d κ) (q κ) hd h2]
    have hs : Negacyclic.ofCoeffs (ModuleLWE.sample A s 0 0) =
        Negacyclic.ofCoeffs (A 0 0) * Negacyclic.ofCoeffs (s 0) := by
      simpa [Matrix.mulVec, dotProduct, show Negacyclic.ofCoeffs (0 : Fin (d κ) → ZMod (q κ)) = 0
        from rfl] using congrFun (ModuleLWE.ofCoeffs_comp_sample A s 0) 0
    rw [hs, ModuleLWE.evalMod2_mul]
    by_cases ha : ModuleLWE.evalMod2 (q κ) (d κ) h2 (Negacyclic.ofCoeffs (A 0 0)) = 0 <;>
      simp [ha]
  simp_rw [hword, bind_uniform_mat
    (fun a => PMF.pure (decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 a = 0)))]
  rw [PMF.bind_apply]
  simp_rw [ModuleLWE.uniform_evalMod2_zero_prob (d κ) (q κ) hd h2, ENNReal.tsum_mul_right,
    PMF.tsum_coe, one_mul]

private lemma moduleLWE_randomGame_parityAtOne_prob (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) (hd : 1 ≤ d κ) (h2 : 2 ∣ q κ) :
    ModuleLWE.randomGame (parityAtOneModuleLWEDistinguisher d q κ) true = (1 / 4 : ENNReal) := by
  simp only [ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment,
    parityAtOneModuleLWEDistinguisher, ModuleLWE.Distinguisher.ofWords,
    ModuleLWE.parityAtOneDistinguisher, ProbComp.eval_pure,
    ModuleLWE.parityAtOneWord_encodeSample (d κ) (q κ) hd h2]
  have hinner (A : Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ))) :
      ((PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))).bind fun b =>
        PMF.pure (decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 (Negacyclic.ofCoeffs (A 0 0)) = 0) &&
          decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 (Negacyclic.ofCoeffs (b 0)) = 0))) =
      (PMF.uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ))).bind fun b' =>
        PMF.pure (decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 (Negacyclic.ofCoeffs (A 0 0)) = 0) &&
          decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 b' = 0)) :=
    bind_uniform_vec (fun b' =>
      PMF.pure (decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 (Negacyclic.ofCoeffs (A 0 0)) = 0) &&
        decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 b' = 0)))
  simp_rw [hinner]
  rw [bind_uniform_mat (fun a' => (PMF.uniformOfFintype _).bind fun b' =>
    PMF.pure (decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 a' = 0) &&
      decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 b' = 0)))]
  exact ModuleLWE.uniform_evalMod2_pair_prob (d κ) (q κ) hd h2

/-- Exact `1 / 4` advantage of `parityAtOneModuleLWEDistinguisher` against rank-1 `ModuleLWE`
with even modulus `2 ∣ q κ`, `1 ≤ d κ`, arbitrary secret law, and zero noise. -/
theorem moduleLWE_advantage_parityAtOne_eq_quarter (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (κ : ℕ) (hd : 1 ≤ d κ) (h2 : 2 ∣ q κ) :
    ModuleLWE.advantage (secret κ) (PMF.pure 0)
      (parityAtOneModuleLWEDistinguisher d q κ) = 1 / 4 := by
  have hreal := moduleLWE_realGame_parityAtOne_prob d q secret κ hd h2
  have hrand := moduleLWE_randomGame_parityAtOne_prob d q κ hd h2
  have hrealn : (ModuleLWE.realGame (secret κ) (PMF.pure 0)
      (parityAtOneModuleLWEDistinguisher d q κ) true).toNNReal = 1 / 2 := by
    rw [hreal, show (1 / 2 : ENNReal) = ((1 / 2 : ℝ≥0) : ENNReal) by norm_num, ENNReal.toNNReal_coe]
  have hrandn : (ModuleLWE.randomGame (parityAtOneModuleLWEDistinguisher d q κ) true).toNNReal =
      1 / 4 := by
    rw [hrand, show (1 / 4 : ENNReal) = ((1 / 4 : ℝ≥0) : ENNReal) by norm_num, ENNReal.toNNReal_coe]
  rw [ModuleLWE.advantage, Game.advantage, Game.succProbability, Game.succProbability, hrealn,
    hrandn, NNReal.nnDist_eq]
  have hle : (1 / 4 : ℝ≥0) ≤ 1 / 2 := NNReal.coe_le_coe.mp (by norm_num)
  rw [tsub_eq_zero_of_le hle, max_eq_left (by simp)]
  apply NNReal.coe_injective
  simp only [NNReal.coe_sub hle]
  norm_num

/-- Refutes asymptotic `DecisionModuleLWEWith` when `2 ∣ q κ`, `1 ≤ d κ`, and noise is zero. -/
theorem not_decisionModuleLWEWith_of_evenMod_zeroNoise (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hd : ∀ κ, 1 ≤ d κ) (h2 : ∀ κ, 2 ∣ q κ)
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) :
    ¬ DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret (fun _ => PMF.pure 0) := by
  intro hlwe
  have hppt := (exists_withinModuleLWEControl_parityAtOne d q).1
  have hneg := hlwe (parityAtOneModuleLWEDistinguisher d q) hppt
  refine not_negligible_const (c := (1 / 4 : ℝ≥0)) (by norm_num) ?_
  have hconst : (fun _ : ℕ => (1 / 4 : ℝ≥0)) = fun κ =>
      ModuleLWE.advantage (secret κ) (PMF.pure 0) (parityAtOneModuleLWEDistinguisher d q κ) :=
    funext fun κ => (moduleLWE_advantage_parityAtOne_eq_quarter d q secret κ (hd κ) (h2 κ)).symm
  rw [hconst]
  exact hneg

end Cslib.Crypto
