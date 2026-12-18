/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.Reader.Cert.Residue
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# The weights of table entries within linear work space

The weight `Cslib.TreeEval.Reader.weight p ℓ k x y`, the product of `x j` or `1 - x j` over the low
bits of `k` and the same over its high bits for `y`, is computable within work space
linear in the lengths of its encoded arguments and in `ℓ`. Its products are taken over a counter
rather than a list of indices, and they stay short: below `p`, or, for `p = 0`, no longer than the
registers together.

## Main results

* `Cslib.TreeEval.Reader.weight_inSpace`: the weight.
-/

@[expose] public section

namespace Cslib.TreeEval

namespace Reader

open Turing MultiTapeTM ComputableInSpaceWithOutput

/-! ### Half of a weight, over a counter -/

/-- Fixed scalar parameters `(modulus, key, offset)` for one half of a weight. -/
private structure HalfParams where
  /-- Modulus `p` (binary). -/
  modulus : ℕ
  /-- Bitmask index `k` (binary). -/
  key : ℕ
  /-- Starting bit offset `o` (binary). -/
  offset : ℕ

/-- Encoding of `HalfParams` matching `encNat3`. -/
private enc_structure encHalfParams : HalfParams where
  modulus : encNat, key : encNat, offset : encNat

/-- Fixed context `(params, reg)` carried through `halfStep`. -/
private structure HalfCtx where
  /-- Scalar parameters `(modulus, key, offset)`. -/
  params : HalfParams
  /-- Register values `x`. -/
  reg : List ℕ

/-- Encoding of `HalfCtx` matching `encProd encNat3 (encList encNat)`. -/
private enc_structure encHalfCtx : HalfCtx where
  params : encHalfParams, reg : (encList encNat)

/-- Running counter and product `(idx, prod)` of `halfStep`. -/
private structure HalfAcc where
  /-- Current index counter `j` (binary). -/
  idx : ℕ
  /-- Current product accumulator `a` (binary). -/
  prod : ℕ

/-- Encoding of `HalfAcc` matching `encProd encNat encNat`. -/
private enc_structure encHalfAcc : HalfAcc where
  idx : encNat, prod : encNat

/-- State `(ctx, acc)` of `halfStep`. -/
private structure HalfState where
  /-- Fixed context `((p, k, o), x)`. -/
  ctx : HalfCtx
  /-- Running counter and product `(j, a)`. -/
  acc : HalfAcc

private instance : Inhabited HalfState := ⟨⟨⟨⟨0, 0, 0⟩, []⟩, ⟨0, 0⟩⟩⟩

/-- Encoding of `HalfState` matching `encProd (encProd encNat3 (encList encNat))` paired with
`encProd encNat encNat`. -/
private enc_structure encHalf : HalfState where
  ctx : encHalfCtx, acc : encHalfAcc

/-- Input `(ctx, len)` of half of a weight. -/
private structure HalfInput where
  /-- Fixed context `((p, k, o), x)`. -/
  ctx : HalfCtx
  /-- Number of bits `n` to multiply over (binary). -/
  len : ℕ

/-- Encoding of `HalfInput` matching `encProd (encProd encNat3 (encList encNat)) encNat`. -/
private enc_structure encHalfIn : HalfInput where
  ctx : encHalfCtx, len : encNat

/-- A factor of half of a weight, on context `((p, k, o), x)` and counter/product `(j, a)`. -/
private def halfStep (s : HalfState) : HalfState :=
  ⟨s.ctx, ⟨s.acc.idx + 1, mulMod s.ctx.params.modulus s.acc.prod
    (chi s.ctx.params.modulus (s.ctx.params.key.testBit (s.ctx.params.offset + s.acc.idx))
      (s.ctx.reg.getD s.acc.idx 0))⟩⟩

private theorem iterate_halfStep (p k o : ℕ) (x : List ℕ) (a : ℕ) (n : ℕ) :
    halfStep^[n] ⟨⟨⟨p, k, o⟩, x⟩, ⟨0, a⟩⟩ = ⟨⟨⟨p, k, o⟩, x⟩, ⟨n, (List.range n).foldl
      (fun a j => mulMod p a (chi p (k.testBit (o + j)) (x.getD j 0))) a⟩⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, List.range_succ, List.foldl_append]
    rfl

private theorem length_chi_le (p : ℕ) (b : Bool) (x : ℕ) :
    (encNat (chi p b x)).length ≤ (encNat p).length + (encNat x).length + 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · cases b <;> simp [chi, addMod, negMod]
  · have := length_encNat_mono
      (show chi p b x ≤ p by cases b <;> exact (Nat.mod_lt _ hp).le)
    omega

private theorem sum_length_getD_le (x : List ℕ) (j : ℕ) :
    ∑ i ∈ Finset.range j, (encNat (x.getD i 0)).length ≤ (encList encNat x).length := by
  induction x generalizing j with
  | nil => simp
  | cons a x ih =>
    rcases j with _ | j
    · simp
    · have := ih j
      simp only [Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero,
        length_encList, List.map_cons, List.sum_cons] at this ⊢
      omega

/-- For `p = 0`, the products of half of a weight are no longer than their factors together. -/
private theorem length_halfStep_zero_le (k o : ℕ) (x : List ℕ) (j : ℕ) :
    (encNat (halfStep^[j] ⟨⟨⟨0, k, o⟩, x⟩, ⟨0, 1 % 0⟩⟩).acc.prod).length ≤
      ∑ i ∈ Finset.range j, ((encNat (x.getD i 0)).length + 1) + 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Finset.sum_range_succ]
    have h₁ := length_encNat_mul_le (halfStep^[j] ⟨⟨⟨0, k, o⟩, x⟩, ⟨0, 1 % 0⟩⟩).acc.prod
      (chi 0 (k.testBit (o + j)) (x.getD j 0))
    have h₂ := length_chi_le 0 (k.testBit (o + j)) (x.getD j 0)
    rw [iterate_halfStep] at ih h₁ ⊢
    simp only [halfStep, mulMod, Nat.mod_zero] at ih h₁ ⊢
    have h₀ : (encNat 0).length = 0 := rfl
    omega

/-- **The products of half of a weight** are no longer than the prime, the register and the
counter together. -/
private theorem length_halfStep_le (p k o : ℕ) (x : List ℕ) (j : ℕ) :
    (encNat (halfStep^[j] ⟨⟨⟨p, k, o⟩, x⟩, ⟨0, 1 % p⟩⟩).acc.prod).length ≤
      (encNat p).length + (encList encNat x).length + j + 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have h₁ := length_halfStep_zero_le k o x j
    have h₂ := sum_length_getD_le x j
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h₁
    omega
  · rcases j with _ | j
    · have := length_encNat_mono (Nat.mod_le 1 p)
      simp only [Function.iterate_zero, id_eq]
      have h₁ : (encNat 1).length = 1 := rfl
      omega
    · have := length_encNat_mono
        (show (halfStep^[j + 1] ⟨⟨⟨p, k, o⟩, x⟩, ⟨0, 1 % p⟩⟩).acc.prod ≤ p by
          rw [Function.iterate_succ_apply', iterate_halfStep]
          simp only [halfStep, mulMod]
          exact (Nat.mod_lt _ hp).le)
      omega

private theorem halfStep_inSpace :
    ComputableInSpaceWithOutput halfStep encHalf encHalf fun s => (encHalf s).length + 1 := by
  have : (fun s => (encHalf s).length) ≼ fun s => (encHalf s).length + 1 :=
    .of_le fun _ => by omega
  space [halfStep, mulMod, chi, addMod, negMod]

/-- **Half of a weight**, from `(((p, k, o), x), n)`. -/
private theorem half_inSpace :
    ComputableInSpaceWithOutput
      (fun h : HalfInput => (halfStep^[h.len] ⟨h.ctx, ⟨0, 1 % h.ctx.params.modulus⟩⟩).acc.prod)
      encHalfIn encNat fun h => 256 * ((encHalfIn h).length + h.len + 1) := by
  have : (fun h => (encHalfIn h).length) ≼ fun h => 64 * ((encHalfIn h).length + h.len + 1) :=
    .of_le fun _ => by omega
  have hinit : ComputableInSpaceWithOutput
      (fun h : HalfInput => (⟨h.ctx, ⟨0, 1 % h.ctx.params.modulus⟩⟩ : HalfState))
      encHalfIn encHalf fun h => 64 * ((encHalfIn h).length + h.len + 1) := by space
  have hlen (h : HalfInput) (j : ℕ) (hj : j ≤ h.len) :
      (encHalf (halfStep^[j] ⟨h.ctx, ⟨0, 1 % h.ctx.params.modulus⟩⟩)).length ≤
        4 * ((encHalfIn h).length + h.len + 1) := by
    obtain ⟨⟨⟨p, k, o⟩, x⟩, n⟩ := h
    dsimp only at hj
    have h₁ := length_halfStep_le p k o x j
    have h₂ : (encNat j).length ≤ n := (length_encNat_le_self j).trans hj
    rw [iterate_halfStep] at h₁ ⊢
    enc_len [encHalf_apply, encHalfCtx_apply, encHalfParams_apply, encHalfAcc_apply,
      encHalfIn_apply] at h₁ h₂ ⊢
  have h := iterate (n := fun h : HalfInput => h.len) (by space) hinit
    halfStep_inSpace (Q := fun h => 4 * ((encHalfIn h).length + h.len + 1) + 1)
    (B := fun h => 4 * ((encHalfIn h).length + h.len + 1))
    (fun h j hj => by have := hlen h j hj; omega) (fun h j hj => hlen h j hj)
  refine (encHalfAcc_prod_budget (encHalf_acc_budget h)).mono_le fun h => ?_
  enc_len [encHalfIn_apply, encHalfCtx_apply, encHalfParams_apply] at *

/-- Scalar parameters `(modulus, bitLen, key)` of `weight`. -/
private structure WeightParams where
  /-- Modulus `p` (binary). -/
  modulus : ℕ
  /-- Bit-width `ℓ` (binary). -/
  bitLen : ℕ
  /-- Bitmask index `k` (binary). -/
  key : ℕ

/-- Encoding of `WeightParams` matching `encNat3`. -/
private enc_structure encWeightParams : WeightParams where
  modulus : encNat, bitLen : encNat, key : encNat

/-- Register pair `(lo, hi)` of `weight`. -/
private structure WeightRegs where
  /-- Low-bit register `x`. -/
  lo : List ℕ
  /-- High-bit register `y`. -/
  hi : List ℕ

/-- Encoding of `WeightRegs` matching `encProd (encList encNat) (encList encNat)`. -/
private enc_structure encWeightRegs : WeightRegs where
  lo : (encList encNat), hi : (encList encNat)

/-- Internal input `(params, regs)` of `weight`. -/
private structure WeightInput where
  /-- Scalar parameters `(p, ℓ, k)`. -/
  params : WeightParams
  /-- Register pair `(x, y)`. -/
  regs : WeightRegs

/-- Encoding of `WeightInput` matching `encWeightIn`. -/
private enc_structure encWeightInput : WeightInput where
  params : encWeightParams, regs : encWeightRegs

/-- The encoding of the arguments of a weight. -/
abbrev encWeightIn : (ℕ × ℕ × ℕ) × List ℕ × List ℕ ↪ List Bool :=
  encProd encNat3 (encProd (encList encNat) (encList encNat))

private theorem weight_inSpace_struct :
    ComputableInSpaceWithOutput (fun w : WeightInput =>
        weight w.params.modulus w.params.bitLen w.params.key w.regs.lo w.regs.hi)
      encWeightInput encNat fun w => 64 * ((encWeightInput w).length + w.params.bitLen + 1) := by
  have : (fun w => (encWeightInput w).length) ≼ fun w => 64 *
      ((encWeightInput w).length + w.params.bitLen + 1) :=
    .of_le fun _ => by omega
  have hℓle : (fun w : WeightInput => w.params.bitLen) ≼
      fun w => 64 * ((encWeightInput w).length + w.params.bitLen + 1) := .of_le fun _ => by omega
  have hlo₀ : ComputableInSpaceWithOutput
      (fun w : WeightInput =>
        (⟨⟨⟨w.params.modulus, w.params.key, 0⟩, w.regs.lo⟩, w.params.bitLen⟩ : HalfInput))
      encWeightInput encHalfIn fun w => 64 * ((encWeightInput w).length + w.params.bitLen + 1) := by
    space
  have hhi₀ : ComputableInSpaceWithOutput
      (fun w : WeightInput =>
        (⟨⟨⟨w.params.modulus, w.params.key, w.params.bitLen⟩, w.regs.hi⟩, w.params.bitLen⟩ :
          HalfInput))
      encWeightInput encHalfIn fun w => 64 * ((encWeightInput w).length + w.params.bitLen + 1) := by
    space
  have := budget_comp half_inSpace hlo₀
    (.const_mul 256 (((length_le hlo₀).add hℓle).add (.const 1 _)))
  have := budget_comp half_inSpace hhi₀
    (.const_mul 256 (((length_le hhi₀).add hℓle).add (.const 1 _)))
  exact (by space [mulMod] : ComputableInSpaceWithOutput (fun w : WeightInput =>
      mulMod w.params.modulus
        (halfStep^[w.params.bitLen] ⟨⟨⟨w.params.modulus, w.params.key, 0⟩, w.regs.lo⟩,
          ⟨0, 1 % w.params.modulus⟩⟩).acc.prod
        (halfStep^[w.params.bitLen]
          ⟨⟨⟨w.params.modulus, w.params.key, w.params.bitLen⟩, w.regs.hi⟩,
            ⟨0, 1 % w.params.modulus⟩⟩).acc.prod)
      encWeightInput encNat _).of_enc_eq fun w => by simp only [weight, iterate_halfStep, zero_add]

/-- **The weight**, `weight p ℓ k x y` from `((p, ℓ, k), x, y)`. -/
theorem weight_inSpace :
    ComputableInSpaceWithOutput (fun w : (ℕ × ℕ × ℕ) × List ℕ × List ℕ =>
        weight w.1.1 w.1.2.1 w.1.2.2 w.2.1 w.2.2)
      encWeightIn encNat fun w => 64 * ((encWeightIn w).length + w.1.2.1 + 1) := by
  let e : (ℕ × ℕ × ℕ) × List ℕ × List ℕ → WeightInput :=
    fun w => ⟨⟨w.1.1, w.1.2.1, w.1.2.2⟩, ⟨w.2.1, w.2.2⟩⟩
  have henc (w : (ℕ × ℕ × ℕ) × List ℕ × List ℕ) : encWeightIn w = encWeightInput (e w) := by
    simp only [e, encWeightIn, encNat3, encWeightInput_apply, encWeightInputFields, encProd_apply,
      encWeightParams_apply, encWeightParamsFields, encWeightRegs_apply, encWeightRegsFields]
  have h :=
    ComputableInSpaceWithOutput.of_encIn_eq (encIn' := encWeightIn) e weight_inSpace_struct henc
  exact h.mono_le fun w => by rw [← henc w]

end Reader

end Cslib.TreeEval
