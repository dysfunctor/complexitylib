/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Time.WordRAM
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.NormNum

/-!
# Linear-space Word-RAM bases for the Hopcroft–Paul–Valiant simulation

Defines word-width-checked basis operations (`interpChecked`) and the `LinearSpaceBasis` predicate
asserting that every checked operation of a `Cslib.WordRAM.Basis` is computable on a multi-tape
Turing machine within workspace linear in the word width `w` and the encoded argument list, and
certifies all four canonical Word-RAM bases (`standard`, `exact`, `arithmetic`, `additive`).

## Main definitions

* `Cslib.WordRAM.HPV.interpChecked`: word-width-checked basis operation evaluation.
* `Cslib.WordRAM.HPV.LinearSpaceBasis`: bases whose checked single-instruction operations run in
  linear `Turing.MultiTapeTM.ComputableInSpaceWithOutput` workspace.

## Main results

* `Cslib.WordRAM.HPV.LinearSpaceBasis.of_hom`: pullback along basis homomorphisms.
* `Cslib.WordRAM.HPV.linearSpaceBasis_standard`, `Cslib.WordRAM.HPV.linearSpaceBasis_exact`,
  `Cslib.WordRAM.HPV.linearSpaceBasis_arithmetic`, `Cslib.WordRAM.HPV.linearSpaceBasis_additive`:
  all four canonical word-RAM bases satisfy `LinearSpaceBasis`.
-/

@[expose] public section

namespace Cslib.WordRAM.HPV

open Cslib.WordRAM Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-- Word-width-checked basis operation: returns `some v` iff `B.interp w f args = some v` and
`v < 2 ^ w` (`none` on undefined operation or word overflow). -/
def interpChecked (B : Basis) (w : ℕ) (f : B.Op) (args : List ℕ) : Option ℕ :=
  match B.interp w f (fun i => args.getD i.val 0) with
  | some v => if v < 2 ^ w then some v else none
  | none => none

/-- A word-RAM basis whose checked single-instruction operations are each computable on a
multi-tape Turing machine within workspace `O(w + |encList encNat args|)`. -/
def LinearSpaceBasis (B : Basis) : Prop :=
  ∀ f : B.Op,
    ComputableInSpaceWithOutput (fun q : ℕ × List ℕ => interpChecked B q.1 f q.2)
      (encProd encNat (encList encNat)) (encOption encNat)
      (fun q => q.1 + (encList encNat q.2).length)

/-- `LinearSpaceBasis` pulls back along any basis homomorphism `φ : B.Hom B'`. -/
theorem LinearSpaceBasis.of_hom {B B' : Basis} (φ : B.Hom B') (hB' : LinearSpaceBasis B') :
    LinearSpaceBasis B := by
  intro f
  refine (hB' (φ.map f)).of_enc_eq fun q => congrArg (encOption encNat) ?_
  unfold interpChecked
  have h := φ.interp_map q.1 f (fun i => q.2.getD i.val 0)
  simp only [Fin.val_cast] at h
  rw [h]

private def bitOpStep (op : Bool → Bool → Bool) (s : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let a := s.1.1; let b := s.1.2; let pw := s.2.1; let acc := s.2.2
  ((a / 2, b / 2), (2 * pw, if op (decide (a % 2 = 1)) (decide (b % 2 = 1)) then acc + pw else acc))

private theorem bitOpStep_iterate (op : Bool → Bool → Bool) (x y : ℕ) :
    ∀ k, (bitOpStep op)^[k] ((x, y), (1, 0)) =
      ((x / 2 ^ k, y / 2 ^ k), (2 ^ k, ((bitOpStep op)^[k] ((x, y), (1, 0))).2.2)) ∧
      ((bitOpStep op)^[k] ((x, y), (1, 0))).2.2 < 2 ^ k ∧
      ∀ i, (((bitOpStep op)^[k] ((x, y), (1, 0))).2.2).testBit i =
        (decide (i < k) && op (x.testBit i) (y.testBit i)) := by
  intro k; induction k with
  | zero =>
    refine ⟨by simp, by norm_num, fun i => by simp⟩
  | succ k ih =>
    obtain ⟨heq, hlt, htb⟩ := ih
    set acc := ((bitOpStep op)^[k] ((x, y), (1, 0))).2.2
    have hstep : (bitOpStep op)^[k + 1] ((x, y), (1, 0)) =
        ((x / 2 ^ (k + 1), y / 2 ^ (k + 1)),
          (2 ^ (k + 1),
            if op (decide ((x / 2 ^ k) % 2 = 1)) (decide ((y / 2 ^ k) % 2 = 1))
            then acc + 2 ^ k else acc)) := by
      rw [Function.iterate_succ_apply', heq]
      simp only [bitOpStep, Nat.div_div_eq_div_mul, ← pow_succ, pow_succ']
    have hx : decide ((x / 2 ^ k) % 2 = 1) = x.testBit k := by
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
    have hy : decide ((y / 2 ^ k) % 2 = 1) = y.testBit k := by
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep]
    · rw [hstep]; dsimp only; split_ifs <;> rw [pow_succ'] <;> omega
    · intro i; rw [hstep]; dsimp only; rw [hx, hy]
      rcases lt_trichotomy i k with hik | rfl | hki
      · have hhi : (2 ^ k).testBit i = false := by
          rw [Nat.testBit_two_pow]; exact decide_eq_false (Nat.ne_of_gt hik)
        split_ifs with hop
        · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hik, htb i]
          simp [hik, Nat.lt_succ_of_lt hik]
        · rw [htb i]; simp [hik, Nat.lt_succ_of_lt hik]
      · split_ifs with hop
        · rw [Nat.add_comm, Nat.testBit_two_pow_add_eq,
            Nat.testBit_lt_two_pow hlt]; simp [hop]
        · rw [Nat.testBit_lt_two_pow hlt]; simp [hop]
      · split_ifs with hop
        · have hlt2 : 2 ^ k + acc < 2 ^ (k + 1) := by rw [pow_succ']; omega
          rw [Nat.add_comm, Nat.testBit_lt_two_pow (hlt2.trans_le
            (Nat.pow_le_pow_right Nat.two_pos (by omega)))]
          simp [show ¬ i < k + 1 by omega]
        · rw [Nat.testBit_lt_two_pow (hlt.trans_le
            (Nat.pow_le_pow_right Nat.two_pos (by omega)))]
          simp [show ¬ i < k + 1 by omega]

private def bitOpEval (op : Bool → Bool → Bool) (x y : ℕ) : ℕ :=
  ((bitOpStep op)^[x.size + y.size] ((x, y), (1, 0))).2.2

private theorem bitOpEval_eq (op : Bool → Bool → Bool) (h00 : op false false = false)
    (x y : ℕ) (f : ℕ → ℕ → ℕ) (hf : ∀ i, (f x y).testBit i = op (x.testBit i) (y.testBit i)) :
    bitOpEval op x y = f x y := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [bitOpEval, (bitOpStep_iterate op x y (x.size + y.size)).2.2 i, hf i]
  by_cases hi : i < x.size + y.size
  · simp [hi]
  · simp only [hi, decide_false, Bool.false_and]
    have hx : x.testBit i = false := Nat.testBit_lt_two_pow
      ((Nat.lt_size_self x).trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))
    have hy : y.testBit i = false := Nat.testBit_lt_two_pow
      ((Nat.lt_size_self y).trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))
    rw [hx, hy, h00]

private theorem bitOpStep_inSpace (op : Bool → Bool → Bool) :
    ComputableInSpaceWithOutput (bitOpStep op)
      (encProd (encProd encNat encNat) (encProd encNat encNat))
      (encProd (encProd encNat encNat) (encProd encNat encNat))
      (fun s => (encProd (encProd encNat encNat) (encProd encNat encNat) s).length) := by
  have hop : ComputableInSpaceWithOutput (fun s : (ℕ × ℕ) × (ℕ × ℕ) =>
      op (decide (s.1.1 % 2 = 1)) (decide (s.1.2 % 2 = 1)))
      (encProd (encProd encNat encNat) (encProd encNat encNat)) encBool
      (fun s => (encProd (encProd encNat encNat) (encProd encNat encNat) s).length) :=
    budget_finite (encC := encBool) (fun p : Bool × Bool => op p.1 p.2)
      (by space : ComputableInSpaceWithOutput
        (fun s : (ℕ × ℕ) × (ℕ × ℕ) => (decide (s.1.1 % 2 = 1), decide (s.1.2 % 2 = 1)))
        (encProd (encProd encNat encNat) (encProd encNat encNat)) (encProd encBool encBool)
        (fun s => (encProd (encProd encNat encNat) (encProd encNat encNat) s).length))
  space [bitOpStep]

private theorem bitOpEval_inSpace (op : Bool → Bool → Bool) :
    ComputableInSpaceWithOutput (fun p : ℕ × ℕ => bitOpEval op p.1 p.2)
      (encProd encNat encNat) encNat
      (fun p => (encProd encNat encNat p).length) := by
  let encS := encProd (encProd encNat encNat) (encProd encNat encNat)
  have _ := natSize
  have hst : ∀ p : ℕ × ℕ, ∀ k ≤ p.1.size + p.2.size,
      (encS ((bitOpStep op)^[k] ((p.1, p.2), (1, 0)))).length ≤
        8 * (encProd encNat encNat p).length + 32 := by
    intro p k hk
    obtain ⟨heq, hlt, _⟩ := bitOpStep_iterate op p.1 p.2 k
    rw [heq]
    set acc := ((bitOpStep op)^[k] ((p.1, p.2), (1, 0))).2.2
    have hd1 : (p.1 / 2 ^ k).size ≤ p.1.size := Nat.size_le_size (Nat.div_le_self _ _)
    have hd2 : (p.2 / 2 ^ k).size ≤ p.2.size := Nat.size_le_size (Nat.div_le_self _ _)
    have hpw : (2 ^ k).size ≤ k + 1 := Nat.size_le.mpr (by rw [pow_succ']; omega)
    have hacc : acc.size ≤ k := Nat.size_le.mpr hlt
    dsimp only [encS]
    simp only [length_encProd, length_encNat_eq_size] at *
    omega
  exact snd' (snd' (budget_iterate (by space) (by space) (bitOpStep_inSpace op) hst
    (.of_le_linear 8 32 fun _ => le_rfl)))

private theorem encBasisArg_dominates :
    (fun q : ℕ × List ℕ => (encProd encNat (encList encNat) q).length) ≼
      fun q => q.1 + (encList encNat q.2).length :=
  .of_le_linear 2 4 fun q => by
    rw [length_encProd, length_encNat_eq_size]
    have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := q.1)); omega

@[local fun_prop]
private theorem checkFits_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {w v : α → ℕ} (hw : ComputableInSpaceWithOutput w encIn encNat Bs)
    (hv : ComputableInSpaceWithOutput v encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => if v x < 2 ^ w x then some (v x) else none)
      encIn (encOption encNat) Bs := by
  have _ := natSize
  refine (show ComputableInSpaceWithOutput (fun x => if (v x).size ≤ w x then some (v x) else none)
      encIn (encOption encNat) Bs by space).of_enc_eq fun x => ?_
  simp only [Nat.size_le]

private theorem binOpChecked_inSpace (op : BinOp) :
    ComputableInSpaceWithOutput
      (fun q : ℕ × List ℕ =>
        let v := op.eval (q.2.getD 0 0) (q.2.getD 1 0)
        if v < 2 ^ q.1 then some v else none)
      (encProd encNat (encList encNat)) (encOption encNat)
      (fun q => q.1 + (encList encNat q.2).length) := by
  have hdom := encBasisArg_dominates
  have hp : ComputableInSpaceWithOutput (fun q : ℕ × List ℕ => (q.2.getD 0 0, q.2.getD 1 0))
      (encProd encNat (encList encNat)) (encProd encNat encNat)
      (fun q => q.1 + (encList encNat q.2).length) := by space
  cases op with
  | add | sub | mul | div | mod => space [BinOp.eval]
  | and =>
    refine (checkFits_inSpace (w := Prod.fst) (by space)
      (budget_comp_linear (bitOpEval_inSpace and) hp)).of_enc_eq fun q => by
      simp [BinOp.eval, bitOpEval_eq and rfl _ _ (· &&& ·) (Nat.testBit_and _ _)]
  | or =>
    refine (checkFits_inSpace (w := Prod.fst) (by space)
      (budget_comp_linear (bitOpEval_inSpace or) hp)).of_enc_eq fun q => by
      simp [BinOp.eval, bitOpEval_eq or rfl _ _ (· ||| ·) (Nat.testBit_or _ _)]
  | xor =>
    refine (checkFits_inSpace (w := Prod.fst) (by space)
      (budget_comp_linear (bitOpEval_inSpace xor) hp)).of_enc_eq fun q => by
      simp [BinOp.eval, bitOpEval_eq xor rfl _ _ (· ^^^ ·) (Nat.testBit_xor _ _)]
  | shiftLeft =>
    let Bs := fun q : ℕ × List ℕ => q.1 + (encList encNat q.2).length
    have hpow : ComputableInSpaceWithOutput
        (fun q : ℕ × List ℕ => 2 ^ (if q.2.getD 1 0 < q.1 then q.2.getD 1 0 else 0))
        (encProd encNat (encList encNat)) encNat Bs :=
      budget_twoPow (by space) (.of_le fun q => by dsimp only [Bs]; split_ifs <;> omega)
    refine (show ComputableInSpaceWithOutput (fun q : ℕ × List ℕ =>
        if q.2.getD 0 0 = 0 then some 0
        else if q.2.getD 1 0 < q.1 then
          let v := q.2.getD 0 0 * 2 ^ (if q.2.getD 1 0 < q.1 then q.2.getD 1 0 else 0)
          if v < 2 ^ q.1 then some v else none
        else none) (encProd encNat (encList encNat)) (encOption encNat) Bs by space).of_enc_eq
      fun q => congrArg (encOption encNat) ?_
    have hsl : BinOp.shiftLeft.eval (q.2.getD 0 0) (q.2.getD 1 0) =
        q.2.getD 0 0 * 2 ^ q.2.getD 1 0 := Nat.shiftLeft_eq _ _
    by_cases hx0 : q.2.getD 0 0 = 0
    · have h0 : BinOp.shiftLeft.eval (q.2.getD 0 0) (q.2.getD 1 0) = 0 := by
        rw [hsl, hx0, Nat.zero_mul]
      split_ifs; simp_all
    · by_cases hyw : q.2.getD 1 0 < q.1
      · split_ifs; simp_all
      · have hge : 2 ^ q.1 ≤ q.2.getD 0 0 * 2 ^ q.2.getD 1 0 :=
          (Nat.pow_le_pow_right Nat.two_pos (by omega)).trans
            (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hx0))
        split_ifs; simp_all
  | shiftRight =>
    have _ := natShiftRight
    space [BinOp.eval]

/-- The standard word-RAM basis satisfies `LinearSpaceBasis`. -/
theorem linearSpaceBasis_standard : LinearSpaceBasis .standard := by
  intro f; cases f with
  | bin op =>
    exact (binOpChecked_inSpace op).of_enc_eq fun q => rfl
  | width =>
    refine (budget_optionSome (fst' (budget_id encBasisArg_dominates))).of_enc_eq fun q => by
      simp [interpChecked, StandardOp.eval, Nat.lt_two_pow_self]

/-- The exact word-RAM basis satisfies `LinearSpaceBasis`. -/
theorem linearSpaceBasis_exact : LinearSpaceBasis .exact := by
  intro f
  have hid := budget_id encBasisArg_dominates
  have hx := budget_getD (snd' hid) (budget_const 0)
  have hy := budget_getD (snd' hid) (budget_const 1)
  cases f with
  | width =>
    refine (budget_optionSome (fst' hid)).of_enc_eq fun q => by
      simp [interpChecked, StandardOp.evalExact, Nat.lt_two_pow_self]
  | bin op =>
    cases op with
    | sub =>
      exact (budget_ite (budget_natLe hy hx) (binOpChecked_inSpace .sub)
        (budget_const (encB := encOption encNat) none)).of_enc_eq
        fun q => congrArg (encOption encNat) (by
          dsimp only [interpChecked, StandardOp.evalExact, BinOp.evalExact, BinOp.eval,
            Fin.val_zero, Fin.val_one]
          by_cases h : q.2.getD 1 0 ≤ q.2.getD 0 0
          · rw [ite_eq_left h, decide_eq_true h]; rfl
          · rw [ite_eq_right h, decide_eq_false h]; rfl)
    | div =>
      exact (budget_ite (budget_natIsZero hy) (budget_const (encB := encOption encNat) none)
        (binOpChecked_inSpace .div)).of_enc_eq
        fun q => congrArg (encOption encNat) (by
          dsimp only [interpChecked, StandardOp.evalExact, BinOp.evalExact, BinOp.eval,
            Fin.val_zero, Fin.val_one]
          by_cases h : q.2.getD 1 0 = 0
          · rw [ite_eq_left h, decide_eq_true h]; rfl
          · rw [ite_eq_right h, decide_eq_false h]; rfl)
    | mod =>
      exact (budget_ite (budget_natIsZero hy) (budget_const (encB := encOption encNat) none)
        (binOpChecked_inSpace .mod)).of_enc_eq
        fun q => congrArg (encOption encNat) (by
          dsimp only [interpChecked, StandardOp.evalExact, BinOp.evalExact, BinOp.eval,
            Fin.val_zero, Fin.val_one]
          by_cases h : q.2.getD 1 0 = 0
          · rw [ite_eq_left h, decide_eq_true h]; rfl
          · rw [ite_eq_right h, decide_eq_false h]; rfl)
    | add => exact (binOpChecked_inSpace .add).of_enc_eq fun _ => rfl
    | mul => exact (binOpChecked_inSpace .mul).of_enc_eq fun _ => rfl
    | and => exact (binOpChecked_inSpace .and).of_enc_eq fun _ => rfl
    | or => exact (binOpChecked_inSpace .or).of_enc_eq fun _ => rfl
    | xor => exact (binOpChecked_inSpace .xor).of_enc_eq fun _ => rfl
    | shiftLeft => exact (binOpChecked_inSpace .shiftLeft).of_enc_eq fun _ => rfl
    | shiftRight => exact (binOpChecked_inSpace .shiftRight).of_enc_eq fun _ => rfl

/-- The arithmetic word-RAM basis satisfies `LinearSpaceBasis`. -/
theorem linearSpaceBasis_arithmetic : LinearSpaceBasis .arithmetic :=
  linearSpaceBasis_standard.of_hom Basis.arithmeticHomStandard

/-- The additive word-RAM basis satisfies `LinearSpaceBasis`. -/
theorem linearSpaceBasis_additive : LinearSpaceBasis .additive :=
  linearSpaceBasis_standard.of_hom Basis.additiveHomStandard

end Cslib.WordRAM.HPV
