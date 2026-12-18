/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.IntThreshold
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Muroga
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unrestricted-fan-in and real-weight threshold circuits in `NC`

In `Cslib.Circuits.Boolean.DepthClasses`, `TC i` counts gates rather than wires: a majority gate
may read the same wire arbitrarily many times. While `TCSubsetNC` handles unrestricted-fan-in
majority circuits (`TC_subset_NC_succ`, `TC0_subset_NC_one`), this module generalizes directly to
arbitrary real-weight linear threshold circuits (`WeightedThreshold.interpretation`, with no
restriction on real weight magnitudes or gate arities):

1. **Logarithmic-depth real-weight `LTF` compilation (`WeightedThreshold.Op.deMorganCircuit`)**:
   given a `k`-ary real-weight `LTF`, Muroga's theorem
   (`WeightedThreshold.exists_intLtfEval_eq_ltfEval`, [Muroga1971], Section 9.3.2) yields an
   equivalent strict integer threshold gate `IntThreshold.Op` with weights and bias bounded by
   `(k + 1).factorial` (so word width at most `(k + 2) ^ 2`). Compiling via
   `IntThreshold.Op.deMorganCircuit` yields a fan-in-2 De Morgan circuit of size
   `≤ 70 * (k + 1) * ((k + 2) ^ 2 + 2) ^ 2` and depth
   `≤ 9 + 2 * ⌈log₂ ((k + 2) ^ 2 + 2)⌉ + 12 * ⌈log₂ (k + 1)⌉`, independent of the real weights and
   threshold.
2. **Depth-preserving real-weight wire deduplication (`WeightedThreshold.dedup`)**: aggregates
   repeated argument wires of each gate onto `(List.ofFn line.wires).dedup` via `lineWeight`,
   preserving semantics, gate count, and depth (`depth ≤ C.depth`) while bounding every gate's
   arity by `n + C.size`.
3. **Unconditional non-uniform hierarchy inclusions**:
   `WeightedThreshold.exists_deMorgan_simulation`, `WeightedThreshold.polylogDepth_subset_NC_succ`,
   `WeightedThreshold.constDepth_subset_NC_one`, `Threshold.exists_deMorgan_simulation`, and
   `Threshold.polylogDepth_subset_NC_succ` (used by
   `CslibFrontier.Computability.Circuit.Boolean.NCCollapse` for the `NCPoly` union equalities).

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 6.7][AroraBarak09]
* [A. K. Chandra, L. Stockmeyer, U. Vishkin, *Constant depth reducibility*]
  [ChandraStockmeyerVishkin1984]
* [R. E. Ladner, M. J. Fischer, *Parallel prefix computation*][LadnerFischer1980]
* [S. Muroga, *Threshold Logic and Its Applications*, Section 9.3.2][Muroga1971]
* [H. Vollmer, *Introduction to Circuit Complexity*, Chapter 4][Vollmer1999]
-/

public section

namespace Cslib.Circuits.Boolean

open BitString Finset

namespace WeightedThreshold

/-! ### Logarithmic-depth De Morgan compilation of real-weight `LTF` gates -/

private noncomputable def Op.toIntOp (op : Op) : IntThreshold.Op :=
  let h := exists_intLtfEval_eq_ltfEval op.weight op.threshold
  ⟨op.arity, h.choose, h.choose_spec.choose⟩

private theorem Op.toIntOp_spec (op : Op) :
    (∀ x : BitString op.arity, IntThreshold.interpretation op.toIntOp x = interpretation op x) ∧
    (∀ i : Fin op.arity, |op.toIntOp.weight i| ≤ (op.arity + 1).factorial) ∧
    |op.toIntOp.bias| ≤ (op.arity + 1).factorial := by
  have hspec := (exists_intLtfEval_eq_ltfEval op.weight op.threshold).choose_spec.choose_spec
  refine ⟨fun x => hspec.2.1 x, fun i => ?_, ?_⟩
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast hspec.2.2.2.1 i
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast hspec.2.2.2.2.1

private theorem size_mul_factorial_succ_le_sq (k : ℕ) :
    Nat.size ((2 * k + 2) * ((k + 1).factorial + 1)) ≤ (k + 2) ^ 2 := by
  rw [Nat.size_le]
  have hfact : (k + 1).factorial ≤ (k + 1) ^ (k + 1) := Nat.factorial_le_pow _
  have hpow : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have h1 : (k + 1) ^ (k + 1) ≤ 2 ^ ((k + 1) * (k + 1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hpow.le _
  have h2 : (k + 1).factorial + 1 ≤ 2 ^ (1 + (k + 1) * (k + 1)) := by
    have : 0 < 2 ^ ((k + 1) * (k + 1)) := by positivity
    rw [pow_add, pow_one]
    omega
  have h4 : 2 * k + 2 ≤ 2 ^ (k + 1) := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    rw [pow_succ]
    omega
  calc (2 * k + 2) * ((k + 1).factorial + 1)
      ≤ 2 ^ (k + 1) * 2 ^ (1 + (k + 1) * (k + 1)) := Nat.mul_le_mul h4 h2
    _ = 2 ^ (k + 1 + (1 + (k + 1) * (k + 1))) := by rw [← pow_add]
    _ < 2 ^ ((k + 2) ^ 2) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

private theorem Op.width_toIntOp_le (op : Op) : op.toIntOp.width ≤ (op.arity + 2) ^ 2 := by
  obtain ⟨_, hw, hb⟩ := op.toIntOp_spec
  exact (op.toIntOp.width_le hw hb).trans (size_mul_factorial_succ_le_sq op.arity)

/-- A fan-in-2 De Morgan circuit simulating an arbitrary real-weight `LTF` operation via Muroga's
integer weight bound (`exists_intLtfEval_eq_ltfEval`) and `IntThreshold.Op.deMorganCircuit`. -/
noncomputable def Op.deMorganCircuit (op : Op) : Circuit Boolean.signature op.arity 1 :=
  op.toIntOp.deMorganCircuit

/-- `op.deMorganCircuit` computes `WeightedThreshold.interpretation op`. -/
theorem Op.computes_deMorganCircuit (op : Op) :
    op.deMorganCircuit.Computes Boolean.interpretation (single (interpretation op)) := by
  intro x
  funext j
  rw [Subsingleton.elim j 0, single_apply]
  exact (op.toIntOp.eval_deMorganCircuit x).trans (op.toIntOp_spec.1 x)

/-- Polynomial size bound for `op.deMorganCircuit`, independent of the real weights and
threshold. -/
theorem Op.size_deMorganCircuit_le (op : Op) :
    op.deMorganCircuit.size ≤ 70 * (op.arity + 1) * ((op.arity + 2) ^ 2 + 2) ^ 2 := by
  have hw := op.width_toIntOp_le
  have ha : op.toIntOp.arity = op.arity := rfl
  exact op.toIntOp.size_deMorganCircuit_le.trans (by rw [ha]; gcongr)

/-- Logarithmic depth bound for `op.deMorganCircuit`, independent of the real weights and
threshold. -/
theorem Op.depth_deMorganCircuit_le (op : Op) :
    op.deMorganCircuit.depth ≤
      9 + 2 * Nat.clog 2 ((op.arity + 2) ^ 2 + 2) + 12 * Nat.clog 2 (op.arity + 1) := by
  have hw := Nat.clog_mono_right 2 (Nat.add_le_add_right op.width_toIntOp_le 2)
  have ha : op.toIntOp.arity = op.arity := rfl
  exact op.toIntOp.depth_deMorganCircuit_le.trans (by rw [ha]; omega)

/-! ### Depth-preserving wire deduplication for real-weight threshold circuits -/

variable {n g m : ℕ}

/-- Deduplicate the argument wires of a real-weight threshold gate, aggregating repeated wires'
real coefficients via `lineWeight`. Only wires already read by `line` appear, so circuit depth
cannot increase. -/
noncomputable def dedupLine (line : Line signature n g) : Line signature n g :=
  let L := (List.ofFn line.wires).dedup
  ⟨⟨L.length, fun i => lineWeight line (L.get i), line.op.threshold⟩, L.get⟩

/-- `dedupLine` preserves gate evaluation for arbitrary real weights and multiplicities. -/
theorem eval_dedupLine (line : Line signature n g) (x : Fin n → Bool) (gates : Fin g → Bool) :
    (dedupLine line).eval interpretation x gates = line.eval interpretation x gates := by
  classical
  set L := (List.ofFn line.wires).dedup
  change decide (line.op.threshold ≤
      ∑ i : Fin L.length, lineWeight line (L.get i) * (Wire.elim x gates (L.get i)).toNat) =
    decide (line.op.threshold ≤
      ∑ a : Fin line.op.arity, line.op.weight a * (Wire.elim x gates (line.wires a)).toNat)
  congr 2
  have hinj : Function.Injective L.get := List.nodup_iff_injective_get.mp (List.nodup_dedup _)
  have hsum_range :
      (∑ i : Fin L.length, lineWeight line (L.get i) * (Wire.elim x gates (L.get i)).toNat) =
        ∑ wire : Wire n g, lineWeight line wire * (Wire.elim x gates wire).toNat := by
    rw [← Finset.sum_image (f := fun wire => lineWeight line wire *
          ((Wire.elim x gates wire).toNat : ℝ)) (g := L.get) (fun _ _ _ _ h => hinj h)]
    refine Finset.sum_subset (subset_univ _) fun wire _ hnot => ?_
    have hzero : lineWeight line wire = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      exfalso
      have hmem : wire ∈ L := by
        rw [← (mem_filter.mp ha).2]
        exact List.mem_dedup.mpr (List.mem_ofFn.mpr ⟨a, rfl⟩)
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
      exact hnot (mem_image.mpr ⟨i, mem_univ i, hi⟩)
    rw [hzero, zero_mul]
  exact hsum_range.trans
    (sum_mul_comp_eq_sum_fiberwise line.op.weight line.wires
      (fun wire => ((Wire.elim x gates wire).toNat : ℝ))).symm

/-- `dedupLine` does not increase gate depth. -/
theorem depth_dedupLine_le (line : Line signature n g) (depths : Wire n g → ℕ) :
    (dedupLine line).depth depths ≤ line.depth depths := by
  have hle (a : Fin line.op.arity) : depths (line.wires a) ≤ line.depth depths - 1 :=
    Nat.le_sub_one_of_lt (line.wireDepth_lt_depth depths a)
  refine ((Line.depth_le_add_one_iff _ depths (d := line.depth depths - 1)).2 ?_).trans
    (Nat.sub_add_cancel (line.depth_pos depths)).le
  intro i
  have hmem : (List.ofFn line.wires).dedup.get i ∈ List.ofFn line.wires :=
    List.mem_dedup.mp (List.get_mem _ _)
  obtain ⟨a, ha⟩ := List.mem_ofFn.mp hmem
  simpa only [dedupLine, ← ha] using hle a

/-- Every deduplicated line reads at most all `n + g` distinct wires. -/
theorem arity_dedupLine_le (line : Line signature n g) :
    (dedupLine line).op.arity ≤ n + g :=
  (List.nodup_dedup _).length_le_card.trans_eq Wire.card

/-- Real-weight threshold circuit with repeated wires aggregated per gate. Preserves semantics
(`eval_dedup`), gate count (`size_dedup`), and depth (`depth_dedup_le`), while bounding every
gate's fan-in by `n + C.size` (`fanInAtMost_dedup`). -/
noncomputable def dedup (C : Circuit signature n m) : Circuit signature n m :=
  C.mapLines dedupLine

@[simp] theorem size_dedup (C : Circuit signature n m) : (dedup C).size = C.size :=
  Circuit.size_mapLines C

@[simp] theorem eval_dedup (C : Circuit signature n m) :
    (dedup C).eval interpretation = C.eval interpretation :=
  Circuit.eval_mapLines eval_dedupLine C

theorem depth_dedup_le (C : Circuit signature n m) : (dedup C).depth ≤ C.depth :=
  Circuit.depth_mapLines_le depth_dedupLine_le C

theorem fanInAtMost_dedup (C : Circuit signature n m) : (dedup C).FanInAtMost (n + C.size) :=
  Program.fanInAtMost_iff.2
    (Program.arity_lines_mapLines_le (B := id) monotone_id arity_dedupLine_le C.program)

/-- **Unrestricted-fan-in De Morgan simulation of real-weight threshold circuits**: any real-weight
threshold circuit of `n` inputs, `s` gates, depth `d`, and arbitrary fan-in and real weights has an
equivalent fan-in-2 De Morgan circuit of size at most
`s * (70 * (n + s + 1) * ((n + s + 2) ^ 2 + 2) ^ 2)` and depth at most
`(9 + 2 * ⌈log₂ ((n + s + 2) ^ 2 + 2)⌉ + 12 * ⌈log₂ (n + s + 1)⌉) * d`. -/
theorem exists_deMorgan_simulation (C : Circuit signature n m) :
    ∃ D : Circuit Boolean.signature n m,
      D.eval Boolean.interpretation = C.eval interpretation ∧
      D.size ≤ C.size * (70 * (n + C.size + 1) * ((n + C.size + 2) ^ 2 + 2) ^ 2) ∧
      D.depth ≤ (9 + 2 * Nat.clog 2 ((n + C.size + 2) ^ 2 + 2) +
        12 * Nat.clog 2 (n + C.size + 1)) * C.depth := by
  refine ⟨(dedup C).simulate Op.deMorganCircuit, ?_, ?_, ?_⟩
  · rw [Circuit.eval_simulate _ _ Op.computes_deMorganCircuit, eval_dedup]
  · rw [Circuit.size_simulate, Program.cost_eq_sum]
    refine (sum_le_sum (g := fun _ => 70 * (n + C.size + 1) * ((n + C.size + 2) ^ 2 + 2) ^ 2)
      fun k _ => ?_).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, size_dedup])
    have hk := Program.fanInAtMost_iff.1 (fanInAtMost_dedup C) k
    exact (Op.size_deMorganCircuit_le _).trans (by gcongr)
  · refine (Circuit.depth_simulate_le _ _).trans
      (((dedup C).depthWith_le_mul_depth fun k => ?_).trans
        (Nat.mul_le_mul_left _ (depth_dedup_le C)))
    have hk : ((dedup C).program.lines k).op.arity ≤ n + C.size :=
      Program.fanInAtMost_iff.1 (fanInAtMost_dedup C) k
    have h1 := Nat.clog_mono_right 2
      (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right hk 2) 2) 2)
    have h2 := Nat.clog_mono_right 2 (Nat.add_le_add_right hk 1)
    exact (Op.depth_deMorganCircuit_le _).trans (by omega)

/-- **Arbitrary real-weight threshold circuits of depth `O((log n) ^ i)` lie in `NCⁱ⁺¹`**
(zero fan-in or weight restriction). -/
theorem polylogDepth_subset_NC_succ (i : ℕ) : PolylogDepth interpretation i ⊆ NC (i + 1) := by
  intro L hL
  obtain ⟨c, s, hs, hC⟩ := PolylogDepth.mem_iff.1 hL
  have hK : PolynomiallyBounded fun n => (n + s n + 2) ^ 2 + 2 + (n + s n + 1) := by fun_prop
  obtain ⟨e, he⟩ := PolynomiallyBounded.exists_clog_le_mul_log hK
  refine PolylogDepth.mem_iff.2
    ⟨c * (14 * e + 9), fun n => s n * (70 * (n + s n + 1) * ((n + s n + 2) ^ 2 + 2) ^ 2),
    by fun_prop, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  obtain ⟨D, hDe, hDs, hDd⟩ := exists_deMorgan_simulation C
  refine ⟨D, fun x => (congrFun hDe x).trans (hCc x), ?_, ?_⟩
  · have h1 : Nat.clog 2 ((n + C.size + 2) ^ 2 + 2) ≤ e * (Nat.log 2 n + 1) :=
      (Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) 2) 2)).trans
        ((Nat.clog_mono_right 2 (Nat.le_add_right _ _)).trans (he n))
    have h2 : Nat.clog 2 (n + C.size + 1) ≤ e * (Nat.log 2 n + 1) :=
      (Nat.clog_mono_right 2 (show n + C.size + 1 ≤ (n + s n + 2) ^ 2 + 2 + (n + s n + 1) by
        omega)).trans (he n)
    calc D.depth ≤ (9 + 2 * Nat.clog 2 ((n + C.size + 2) ^ 2 + 2) +
          12 * Nat.clog 2 (n + C.size + 1)) * C.depth := hDd
      _ ≤ ((14 * e + 9) * (Nat.log 2 n + 1)) * (c * (Nat.log 2 n + 1) ^ i) := by
          refine Nat.mul_le_mul ?_ hCd
          nlinarith
      _ = c * (14 * e + 9) * (Nat.log 2 n + 1) ^ (i + 1) := by ring
  · refine hDs.trans ?_
    beta_reduce
    gcongr

/-- **Constant-depth polynomial-size arbitrary real-weight threshold circuits lie in `NC¹`.** -/
theorem constDepth_subset_NC_one : ConstDepth interpretation ⊆ NC 1 :=
  (polylogDepth_zero interpretation).symm.subset.trans (polylogDepth_subset_NC_succ 0)

end WeightedThreshold

/-! ### Unrestricted-fan-in `Threshold` simulation and hierarchy inclusion -/

/-- Unrestricted-fan-in De Morgan simulation of unweighted threshold circuits (arbitrary repeated
wires). -/
theorem Threshold.exists_deMorgan_simulation {n m : ℕ} (C : Circuit Threshold.signature n m) :
    ∃ D : Circuit Boolean.signature n m,
      D.eval Boolean.interpretation = C.eval Threshold.interpretation ∧
      D.size ≤ C.size * (70 * (n + C.size + 1) * ((n + C.size + 2) ^ 2 + 2) ^ 2) ∧
      D.depth ≤ (9 + 2 * Nat.clog 2 ((n + C.size + 2) ^ 2 + 2) +
        12 * Nat.clog 2 (n + C.size + 1)) * C.depth := by
  obtain ⟨D, hDe, hDs, hDd⟩ := WeightedThreshold.exists_deMorgan_simulation
    (C.mapOp WeightedThreshold.ofThreshold)
  exact ⟨D, hDe.trans (funext fun x => Circuit.eval_mapOp C x),
    by simpa only [Circuit.size_mapOp] using hDs,
    by simpa only [Circuit.size_mapOp, Circuit.depth_mapOp] using hDd⟩

/-- Unweighted threshold circuits of polynomial gate count (arbitrary fan-in) and depth
`O((log n) ^ i)` lie in `NCⁱ⁺¹` [Vollmer, Theorem 4.22][Vollmer1999]. -/
theorem Threshold.polylogDepth_subset_NC_succ (i : ℕ) :
    PolylogDepth Threshold.interpretation i ⊆ NC (i + 1) :=
  (PolylogDepth.mono (J := WeightedThreshold.interpretation) WeightedThreshold.ofThreshold).trans
    (WeightedThreshold.polylogDepth_subset_NC_succ i)

end Cslib.Circuits.Boolean
