/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Parity
public import CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense
public import CslibFrontier.MachineLearning.UniformLearning.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FunProp

/-!
# Learning linear functions from uniform examples

Distinct parity functions agree on half of the cube. With `n + 4` independent examples
the chance that the target is not uniquely determined is at most `1/16`.

The learner asks the dense XOR-SAT decider, for each bit, whether a consistent mask
can have that bit set. When the solution is unique the answers are exactly its bits.
The machine outputs a circuit description with one instruction per input, to skip it
or append an XOR gadget. This solves [O'Donnell, Exercise 3.43][ODonnell2014] without
the optional matrix multiplication exponent refinement.

## Main results

* `uniform_dotProduct_eq_dotProduct` and `uniform_exists_ne_forall_dotProduct_eq_le`
  give the agreement and uniqueness probabilities.
* `computableInPolyTime_parityMask` and `length_sampleSystem` certify polynomial time
  on a native multi-tape machine when given the batch of labeled examples.
* `learns_parity_of_add_four_le` gives exact learning using the decoded circuit.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §3.6, p. 90.
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset PACLearning Cslib.Probability Turing.MultiTapeTM
open Complexity.XORSAT
open scoped Complexity.XORSAT.Dense

variable {n m : ℕ}

/-- Compute a parity mask from the rows of a labeled sample. The bit at column `i`
is set exactly when the examples are consistent with a mask having that bit set. -/
def parityMask (q : Dense.Input) : List Bool :=
  (List.range q.width).map fun i =>
    Dense.decide ⟨q.width, ⟨(List.range q.width).map fun j => decide (j = i), true⟩ :: q.rows⟩

/-- The recovery algorithm takes polynomial time in the unary width and framed rows. -/
theorem computableInPolyTime_parityMask :
    ComputableInPolyTime parityMask Dense.encInput encBits := by
  unfold parityMask
  have := Dense.computableInPolyTime_decide
  fun_prop

/-- Distinct parities agree on exactly half of the cube. -/
theorem uniform_dotProduct_eq_dotProduct {a b : BitString n} (hab : a ≠ b) :
    ((PMF.uniformOfFintype (BitString n)).toOuterMeasure
      {x | x ⬝ᵥ a = x ⬝ᵥ b}).toReal = 1 / 2 := by
  rcases n with _ | n
  · exact absurd (Subsingleton.elim _ _) hab
  have he : {x : BitString (n+1) | x ⬝ᵥ a = x ⬝ᵥ b} = {x | x ⬝ᵥ (a - b) = false} := by
    ext x
    simp only [Set.mem_ofPred_eq, dotProduct_sub]
    exact sub_eq_zero.symm
  rw [he, PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq, card_dotProduct_eq_false (sub_ne_zero.mpr hab),
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.add_sub_cancel,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  field_simp

private theorem uniform_agree_all {a b : BitString n} (hab : a ≠ b) :
    (PMF.uniformOfFintype (Fin m → BitString n)).toOuterMeasure
      {x | ∀ j, x j ⬝ᵥ a = x j ⬝ᵥ b} = ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
  rw [← PMF.iid_uniformOfFintype]
  change (PMF.iid _ m).toOuterMeasure {x | ∀ j, x j ∈ {y : BitString n | y ⬝ᵥ a = y ⬝ᵥ b}} = _
  rw [PMF.toOuterMeasure_iid_forall, ← uniform_dotProduct_eq_dotProduct hab,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _)]

/-- **Uniqueness from random examples** [O'Donnell, Exercise 3.43(b)][ODonnell2014].
For a fixed mask, the chance that another mask agrees on all `m` examples is at most
`2^n / 2^m`, exponentially small already for `m = 2n`. -/
theorem uniform_exists_ne_forall_dotProduct_eq_le (a : BitString n) (m : ℕ) :
    (PMF.uniformOfFintype (Fin m → BitString n)).toOuterMeasure
      {x | ∃ b ≠ a, ∀ j, x j ⬝ᵥ a = x j ⬝ᵥ b} ≤ ENNReal.ofReal (2 ^ n / 2 ^ m) := by
  let T := univ.erase a
  have he : {x : Fin m → BitString n | ∃ b ≠ a, ∀ j, x j ⬝ᵥ a = x j ⬝ᵥ b} =
      ⋃ b ∈ T, {x | ∀ j, x j ⬝ᵥ a = x j ⬝ᵥ b} := by
    ext x
    simp [T]
  rw [he]
  refine (MeasureTheory.measure_biUnion_finset_le T _).trans ?_
  rw [sum_congr rfl (fun b hb => uniform_agree_all (m := m) (a := a) (b := b)
    (mem_erase.mp hb).1.symm), sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), one_div, inv_pow, ← div_eq_mul_inv]
  apply ENNReal.ofReal_le_ofReal
  have hT : #T ≤ 2 ^ n := by
    simpa [Fintype.card_fun] using card_le_univ T
  exact div_le_div_of_nonneg_right (by exact_mod_cast hT) (by positivity)

/-- The standard dense system for a batch of binary examples. -/
@[expose] def sampleSystem (S : LabeledSample (BitString n) Bool m) : Dense.Input :=
  ⟨n, List.ofFn fun j => ⟨List.ofFn (S j).1, (S j).2⟩⟩

/-- Unary width and framed rows give a quadratic input length at `m = n + 4`. -/
theorem length_sampleSystem (S : LabeledSample (BitString n) Bool m) :
    (Dense.encInput (sampleSystem S)).length = 2 * n + 1 + m * (2 * (2 * n + 2) + 1) := by
  rw [sampleSystem, Dense.encInput_apply, Encoding.length_encProd]
  simp only [encUnary_apply, List.length_replicate, Dense.encSystem]
  rw [length_encList_of_forall Dense.encRow _ (k := 2 * n + 2), List.length_ofFn]
  intro e he
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
  rw [Dense.encRow_apply, Encoding.length_encProd]
  simp [encBool_apply, encBits_apply, Nat.add_assoc]

private theorem listDot_column (i : Fin n) (b : BitString n) :
    listDot ((List.range n).map fun j => decide (j = i.val)) (List.ofFn b) = b i := by
  have he : ((List.range n).map fun j => decide (j = i.val)) =
      List.ofFn (Pi.single i (1 : Bool)) := by
    refine List.ext_getElem (by simp) fun j hj hk => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Pi.single_apply,
      Fin.ext_iff, Bool.one_eq_true, Bool.zero_eq_false]
    simp
  rw [he, listDot_ofFn, single_dotProduct, one_mul]

/-- If the batch uniquely specifies the parity, the polynomial-time algorithm returns
its mask. Each extra equation fixes just one bit of a candidate solution. -/
theorem parityMask_sampleSystem (a : BitString n) (x : Fin m → BitString n)
    (h : ∀ b : BitString n, (∀ j, x j ⬝ᵥ a = x j ⬝ᵥ b) → b = a) :
    parityMask (sampleSystem (examples (fun y => y ⬝ᵥ a) x)) = List.ofFn a := by
  refine List.ext_getElem (by simp [parityMask, sampleSystem]) fun i hi hi' => ?_
  have hi₀ : i < n := by simpa using hi'
  let k : Fin n := ⟨i, hi₀⟩
  simp only [parityMask, sampleSystem, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, examples_apply]
  rw [Bool.eq_iff_iff, Dense.decide_eq_true_iff]
  simp only [Dense.Width, Dense.Satisfiable, Dense.Holds, List.forall_mem_cons,
    List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, List.length_map,
    List.length_range, List.length_ofFn, implies_true,
    and_self, true_and]
  constructor
  · rintro ⟨l, hl, hc, hr⟩
    obtain ⟨b, rfl⟩ : ∃ b : BitString n, l = List.ofFn b := by
      subst n
      exact ⟨l.get, (List.ofFn_get l).symm⟩
    have hb := h b fun j => by simpa only [listDot_ofFn] using (hr j).symm
    subst b
    exact (listDot_column k a).symm.trans hc
  · intro ha
    exact ⟨List.ofFn a, List.length_ofFn, (listDot_column k a).trans ha, fun j => listDot_ofFn _ _⟩

open Circuits

-- A bit is an instruction at its column: skip the input or XOR it into the accumulator.
private def decodePrefix (w : BitString n) : (k : ℕ) → k ≤ n → Circuit Boolean.signature n 1
  | 0, _ =>
    ⟨Program.empty.gate ⟨.const false, Fin.elim0⟩, fun _ => .gate (Fin.last 0)⟩
  | k + 1, hk =>
    let c := decodePrefix w k (by omega)
    if w ⟨k, hk⟩ then
      ⟨c.program.appendXor (c.outputs 0) (.input ⟨k, hk⟩), fun _ => .gate (Fin.last _)⟩
    else c

private theorem eval_decodePrefix (w x : BitString n) (k : ℕ) (hk : k ≤ n) :
    (decodePrefix w k hk).eval Boolean.interpretation x 0 =
      ∑ i : Fin n with i.val < k, x i * w i := by
  induction k with
  | zero =>
    simp only [decodePrefix, Circuit.eval, Function.comp_apply, Program.trace_gateWire,
      Program.gateFunction_apply, Program.eval_gate_last]
    simp [Line.eval, Boolean.interpretation, Bool.zero_eq_false]
  | succ k ih =>
    have he : ({i : Fin n | i.val < k + 1} : Finset _) =
        insert (⟨k, hk⟩ : Fin n) ({i : Fin n | i.val < k} : Finset _) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    rw [he, sum_insert (by simp), add_comm (_ * _ : Bool), ← ih (by omega), decodePrefix]
    split
    · next h =>
        rw [h, ← Bool.one_eq_true, mul_one, Bool.add_eq_xor]
        exact Program.trace_appendXor _ _ _ x
    · next h => rw [Bool.eq_false_iff.mpr h, ← Bool.zero_eq_false, mul_zero, add_zero]

/-- A parity circuit described by one bit per input wire. Start with zero and for each
set bit append the four-gate exclusive-or gadget to incorporate that input. -/
def parityCircuit (n : ℕ) (code : List Bool) : Circuit Boolean.signature n 1 :=
  decodePrefix (fun i => code.getD i.val false) n le_rfl

/-- Decoding an `n`-wire mask produces one constant and at most `n` XOR gadgets. -/
theorem size_parityCircuit_le (n : ℕ) (code : List Bool) :
    (parityCircuit n code).size ≤ 4 * n + 1 := by
  suffices ∀ (k : ℕ) (hk : k ≤ n) (w : BitString n), (decodePrefix w k hk).size ≤ 4 * k + 1 from
    this n le_rfl _
  intro k hk w
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have h := ih (by omega)
    rw [decodePrefix]
    split
    · change (decodePrefix w k _).size + 4 ≤ _
      omega
    · change (decodePrefix w k _).size ≤ _
      omega

/-- A code word of the right length computes the corresponding parity. -/
theorem eval_parityCircuit (a x : BitString n) :
    (parityCircuit n (List.ofFn a)).eval Boolean.interpretation x 0 = x ⬝ᵥ a := by
  rw [parityCircuit, eval_decodePrefix, dotProduct]
  simp [List.getD_eq_getElem?_getD]

/-- **Exact learning of parities** [O'Donnell, Exercise 3.43(c)][ODonnell2014].
The native polynomial-time machine outputs code for a De Morgan circuit, on the
standard dense representation of `m` examples. For `m ≥ n + 4` it computes the
entire target exactly except with probability at most `1/10`. -/
theorem learns_parity_of_add_four_le (hm : n + 4 ≤ m) :
    Learns (fun S => fun y =>
      (parityCircuit n (parityMask (sampleSystem (m := m) S))).eval Boolean.interpretation y 0)
      (Set.range fun a : BitString n => fun x => x ⬝ᵥ a) 0 (1 / 10) := by
  rw [learns_iff]
  rintro _ ⟨a, rfl⟩
  have hp : (2 : ℝ) ^ n / 2 ^ m ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm)
    rw [pow_add]
    gcongr
    norm_num
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num)
    (le_trans ?_ ((uniform_exists_ne_forall_dotProduct_eq_le a m).trans
      (ENNReal.ofReal_le_ofReal hp)))
  apply MeasureTheory.OuterMeasure.mono
  intro x hx
  by_contra h
  have ha : ∀ b : BitString n, (∀ j, x j ⬝ᵥ a = x j ⬝ᵥ b) → b = a :=
    fun b hb => Classical.byContradiction fun hba => h ⟨b, hba, hb⟩
  simp only [Set.mem_ofPred_eq, parityMask_sampleSystem a x ha, eval_parityCircuit,
    uniformError_self, lt_self_iff_false] at hx

end Cslib.MachineLearning.UniformLearning
