/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Ellipsoid.Khachiyan.FixedPoint
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Length
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Foundations.Data.List.OfFnZip

/-!
# Khachiyan's algorithm in fixed point runs in polynomial time

`Cslib.Algorithms.Ellipsoid.Khachiyan.intSearch` runs the ellipsoid method on integer multiples of
`2⁻ᵖ`. This file stores its states as lists of integers and shows that the stored run is computed
by a multitape Turing machine in time polynomial in the length of its encoded input: `p` and the
number of steps `N` in unary, the radius `R` and the scale `E` in binary, the dimension in unary,
and the rows of the system.

The run stops at a center that solves the system, and it also stops at a zero cut. The second
stop changes no answer: a cut is zero only at a zero row that every center violates. With it, every
reachable state is a state of `intIterate` reached through nonzero cuts, so `abs_intIterate_le`
bounds its entries by `R² 2ᴺ 2ᵖ + N (1 + R 2ᴺ 2ᵖ)`. That bound has polynomially many bits, which
gives the polynomial bound on the loop.

The rows are linear inequalities (`Cslib.Complexity.LinearInequality`) with coefficient lists of
any length: entry `j` of row `i` of the matrix is the `j`-th coefficient, or `0` past the end of
the list (`LPFeasibility.matrix`). The stored run takes no step when its parameters fail the
hypotheses of `toRat_intIterate` (`runOk`).

The stopped run (`frozenStep`), its run on lists (`stepL`) and the bound on its entries are
private steps of the proof.

## Main definitions

* `RunInput`, with `encRunInput`: the input of a stored run.
* `runOk`: whether its parameters satisfy the hypotheses of `toRat_intIterate`.
* `runL`: the stored run on an encoded input.

## Main results

* `runL_eq`: when `runOk` holds, the stored run gives the answer of `intSearch`.
* `runL_of_runOk_eq_false`: otherwise it answers `false`.
* `runL_poly`: the stored run runs in polynomial time.

## References

* [B. Korte, J. Vygen, *Combinatorial Optimization*][KorteVygen2008], Section 4.4, p. 82;
  Section 4.5, Theorem 4.18 and the remark after its proof (pp. 87–88); and Exercise 9 of
  Chapter 4 (p. 96)
-/

public section

namespace Cslib.Algorithms.Ellipsoid.Khachiyan

open Matrix

variable {m k : ℕ}

/-! ### The run frozen at its end -/

/-- One step of the run that stops at a center that solves the system, or at a zero cut: the flag
says whether a solving center was found. -/
private def frozenStep (p : ℕ) (A : Matrix (Fin m) (Fin k) ℤ) (β : Fin m → ℤ) (E : ℕ)
    (st : Bool × IntState (Fin k)) : Bool × IntState (Fin k) :=
  match intViolated p A β E st.2.center with
  | none => (true, st.2)
  | some i => if st.1 || decide (A i = 0) then st else (false, intStep p st.2 (A i))

variable {p : ℕ} {A : Matrix (Fin m) (Fin k) ℤ} {β : Fin m → ℤ} {E R : ℕ}

/-- A violated zero row makes every center violate the system. -/
private theorem intViolated_ne_none_of_zero_row {X : Fin k → ℤ} {i : Fin m}
    (hi : intViolated p A β E X = some i) (h0 : A i = 0) (Y : Fin k → ℤ) :
    intViolated p A β E Y ≠ none := by
  have hlt : β i * 2 ^ p < E * ∑ j, A i j * X j := by
    simpa [intViolated] using List.find?_some hi
  simp only [intViolated, ne_eq, List.find?_eq_none, List.mem_finRange, decide_eq_true_eq,
    not_lt, true_implies, not_forall, not_le]
  exact ⟨i, by simpa [h0] using hlt⟩

/-- At a violated row the cut is that row. -/
private theorem intCut_of_some {X : Fin k → ℤ} {i : Fin m} (hi : intViolated p A β E X = some i) :
    intCut p A β E X = A i := by
  simp [intCut, hi]

/-- **The frozen run.** After `l` steps it is the run, or stopped at a solving center, or frozen at
a zero cut. -/
private theorem frozenStep_iterate (l : ℕ) :
    (∀ j < l, intViolated p A β E (intIterate p A β E R j).center ≠ none ∧
        intCut p A β E (intIterate p A β E R j).center ≠ 0) ∧
      (frozenStep p A β E)^[l] (false, intIterate p A β E R 0) = (false, intIterate p A β E R l) ∨
    ∃ j < l, (∀ i < j, intViolated p A β E (intIterate p A β E R i).center ≠ none ∧
        intCut p A β E (intIterate p A β E R i).center ≠ 0) ∧
      ((intViolated p A β E (intIterate p A β E R j).center = none ∧
          (frozenStep p A β E)^[l] (false, intIterate p A β E R 0) =
            (true, intIterate p A β E R j)) ∨
        (intViolated p A β E (intIterate p A β E R j).center ≠ none ∧
          intCut p A β E (intIterate p A β E R j).center = 0 ∧
          (frozenStep p A β E)^[l] (false, intIterate p A β E R 0) =
            (false, intIterate p A β E R j))) := by
  induction l with
  | zero => exact Or.inl ⟨fun j hj => absurd hj (Nat.not_lt_zero j), rfl⟩
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨hprev, hst⟩ | ⟨j, hj, hprev, (⟨hnone, hst⟩ | ⟨hsome, hzero, hst⟩)⟩
    · rw [hst]
      cases hv : intViolated p A β E (intIterate p A β E R l).center with
      | none =>
        refine Or.inr ⟨l, by omega, hprev, Or.inl ⟨hv, ?_⟩⟩
        simp [frozenStep, hv]
      | some i =>
        by_cases h0 : A i = 0
        · refine Or.inr ⟨l, by omega, hprev, Or.inr ⟨by simp [hv], by
            rw [intCut_of_some hv, h0], ?_⟩⟩
          simp [frozenStep, hv, h0]
        · refine Or.inl ⟨fun j hj => ?_, ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hprev j hj
            · exact ⟨by simp [hv], (intCut_of_some hv).trans_ne h0⟩
          · simp [frozenStep, hv, h0, intIterate, intCut_of_some hv]
    · refine Or.inr ⟨j, by omega, hprev, Or.inl ⟨hnone, ?_⟩⟩
      rw [hst]
      simp [frozenStep, hnone]
    · refine Or.inr ⟨j, by omega, hprev, Or.inr ⟨hsome, hzero, ?_⟩⟩
      rw [hst]
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hsome
      have h0 : A i = 0 := (intCut_of_some hi).symm.trans hzero
      simp [frozenStep, hi, h0]

/-- **The frozen run answers the search.** -/
private theorem frozenStep_iterate_fst (N : ℕ) :
    ((frozenStep p A β E)^[N] (false, intIterate p A β E R 0)).1 = intSearch p N A β E R := by
  rw [Bool.eq_iff_iff, intSearch_eq_true_iff]
  rcases frozenStep_iterate (p := p) (A := A) (β := β) (E := E) (R := R) N with
    ⟨hprev, hst⟩ | ⟨j, hj, hprev, (⟨hnone, hst⟩ | ⟨hsome, hzero, hst⟩)⟩
  · rw [hst]
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    exact fun l hl => (hprev l hl).1
  · rw [hst]
    exact ⟨fun _ => ⟨j, hj, hnone⟩, fun _ => rfl⟩
  · rw [hst]
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hsome
    have h0 : A i = 0 := (intCut_of_some hi).symm.trans hzero
    exact fun l _ => intViolated_ne_none_of_zero_row hi h0 _

/-- Nonzero fixed-point cuts are nonzero rational cuts. -/
private theorem cut_ne_zero_of_intCut (hE : 0 < E) (hn : 2 ≤ Fintype.card (Fin k)) {N : ℕ}
    (hδR : 108 * (Fintype.card (Fin k) : ℝ) ^ 3 * (2 ^ p)⁻¹ * 4 ^ N ≤ (R : ℝ) ^ 2)
    {l : ℕ} (hl : l ≤ N) (h : ∀ j < l, intCut p A β E (intIterate p A β E R j).center ≠ 0) :
    ∀ j < l, cut A (fun i => (β i : ℚ) / E)
      (iterate p A (fun i => (β i : ℚ) / E) R j).center ≠ 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj h0
    have hcorr := toRat_intIterate (p := p) (A := A) (β := β) hE hn hδR j (by omega)
      fun i hi => ih i hi (by omega)
    have hcut := intCut_eq_of_toRat (A := A) (β := β) hE hcorr
    rw [h0] at hcut
    refine h j hj (funext fun i => ?_)
    have := congrFun hcut i
    simp only [Pi.zero_apply] at this ⊢
    exact_mod_cast this

/-- **The frozen run stays bounded.** Every state of the first `N` steps has entries at most
`M = R² 2ᴺ 2ᵖ + N (1 + R 2ᴺ 2ᵖ)`. -/
private theorem abs_frozenStep_iterate_le (hE : 0 < E) (hn : 2 ≤ Fintype.card (Fin k)) {N : ℕ}
    (hδR : 108 * (Fintype.card (Fin k) : ℝ) ^ 3 * (2 ^ p)⁻¹ * 4 ^ N ≤ (R : ℝ) ^ 2)
    {i : ℕ} (hi : i ≤ N) :
    (∀ a b, |((frozenStep p A β E)^[i] (false, intIterate p A β E R 0)).2.shape a b| ≤
        R ^ 2 * 2 ^ N * 2 ^ p + N * (1 + R * 2 ^ N * 2 ^ p)) ∧
      ∀ a, |((frozenStep p A β E)^[i] (false, intIterate p A β E R 0)).2.center a| ≤
        R ^ 2 * 2 ^ N * 2 ^ p + N * (1 + R * 2 ^ N * 2 ^ p) := by
  obtain ⟨l, hl, hst, hcut⟩ : ∃ l ≤ i, ((frozenStep p A β E)^[i]
      (false, intIterate p A β E R 0)).2 = intIterate p A β E R l ∧
        ∀ j < l, intCut p A β E (intIterate p A β E R j).center ≠ 0 := by
    rcases frozenStep_iterate (p := p) (A := A) (β := β) (E := E) (R := R) i with
      ⟨hprev, hst⟩ | ⟨j, hj, hprev, (⟨-, hst⟩ | ⟨-, -, hst⟩)⟩
    · exact ⟨i, le_rfl, by rw [hst], fun j hj => (hprev j hj).2⟩
    · exact ⟨j, hj.le, by rw [hst], fun i hi => (hprev i hi).2⟩
    · exact ⟨j, hj.le, by rw [hst], fun i hi => (hprev i hi).2⟩
  have hlN : l ≤ N := by omega
  obtain ⟨hS, hX⟩ := abs_intIterate_le hE hn hδR hlN
    (cut_ne_zero_of_intCut hE hn hδR hlN hcut)
  have h2l : (2 : ℤ) ^ l ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hlN
  have hR0 : (0 : ℤ) ≤ R := by positivity
  have h2p : (0 : ℤ) ≤ 2 ^ p := by positivity
  have hl0 : (l : ℤ) ≤ N := by exact_mod_cast hlN
  have hA : (R : ℤ) ^ 2 * 2 ^ l * 2 ^ p ≤ R ^ 2 * 2 ^ N * 2 ^ p := by gcongr
  have hB : (l : ℤ) * (1 + R * 2 ^ l * 2 ^ p) ≤ N * (1 + R * 2 ^ N * 2 ^ p) := by
    gcongr
  have hpos1 : (0 : ℤ) ≤ R ^ 2 * 2 ^ N * 2 ^ p := by positivity
  have hpos2 : (0 : ℤ) ≤ N * (1 + R * 2 ^ N * 2 ^ p) := by positivity
  rw [hst]
  refine ⟨fun a b => (hS a b).trans ?_, fun a => (hX a).trans ?_⟩
  · linarith
  · linarith

end Cslib.Algorithms.Ellipsoid.Khachiyan

/-! ### The run on stored lists -/

namespace Cslib.Algorithms.Ellipsoid.Khachiyan

open Matrix Mathlib.Tactic.Matrix Turing.MultiTapeTM Cslib.Complexity
open Cslib.ForMathlib.Mathlib.Tactic.Matrix

/-- The parameters of a stored run. -/
private structure RunParams where
  /-- The scale `2ᵖ` of the grid. -/
  twoP : ℤ
  /-- The dimension `d`. -/
  dim : ℕ
  /-- The factor `E` of the left-hand sides. -/
  scale : ℤ
  /-- The rows `⟨a, β⟩` of the system `E (a ⬝ᵥ x) ≤ β`. -/
  rows : List LinearInequality

/-- A stored state of the run. -/
private structure RunState where
  /-- Whether a center that solves the system was found. -/
  found : Bool
  /-- The rows of `2ᵖ` times the shape. -/
  shape : List (List ℤ)
  /-- `2ᵖ` times the center. -/
  center : List ℤ

/-- The new rows of the shape. -/
private def shapeRows (nn σ : ℤ) (S : List (List ℤ)) (v : List ℤ) : List (List ℤ) :=
  (S.zip v).map fun rv => (rv.1.zip v).map fun sv => newEntry nn σ rv.2 sv.2 sv.1

/-- The new center. -/
private def centerL (twoP nn σ : ℤ) (X v : List ℤ) : List ℤ :=
  (X.zip v).map fun xv => newCenter twoP nn σ xv.1 xv.2

/-- The step with cut normal `a` on stored lists, as in `intStep`. -/
private def cutL (twoP nn : ℤ) (d : ℕ) (S : List (List ℤ)) (X a : List ℤ) : RunState :=
  let v := S.map fun row => ListMatrix.dotProduct d row a
  let σ := ListMatrix.dotProduct d a v
  ⟨false, shapeRows nn σ S v, centerL twoP nn σ X v⟩

/-- The first stored row that the center `X` violates, as in `intViolated`. -/
private def violatedL (twoP E : ℤ) (d : ℕ) (rows : List LinearInequality) (X : List ℤ) :
    Option LinearInequality :=
  rows.find? fun r => decide (r.bound * twoP < E * ListMatrix.dotProduct d r.coeffs X)

/-- One step of the frozen run on stored lists, as in `frozenStep`. -/
private def stepL (par : RunParams) (st : RunState) : RunState :=
  (violatedL par.twoP par.scale par.dim par.rows st.center).elim ⟨true, st.shape, st.center⟩
    fun r => if st.found || ListMatrix.dotProduct par.dim r.coeffs r.coeffs == 0 then st
      else cutL par.twoP par.dim par.dim st.shape st.center r.coeffs

variable {d : ℕ}

/-- The stored form of a state of the frozen run. -/
private def toSt (st : Bool × IntState (Fin d)) : RunState :=
  ⟨st.1, List.ofFn fun i => List.ofFn (st.2.shape i), List.ofFn st.2.center⟩

private theorem ofFn_matrix (rows : List LinearInequality) (i : Fin rows.length) :
    List.ofFn (LPFeasibility.matrix rows d i) =
      List.ofFn fun j : Fin d => rows[i].coeffs.getD j 0 := rfl

/-- The stored search for a violated row is `intViolated`. -/
private theorem violatedL_ofFn (p E : ℕ) (rows : List LinearInequality) (X : Fin d → ℤ) :
    violatedL (2 ^ p) E d rows (List.ofFn X) =
      (intViolated p (LPFeasibility.matrix rows d) (LPFeasibility.rhs rows) E X).map
        fun i => rows[i] := by
  conv_lhs => rw [← List.map_getElem_finRange rows]
  simp only [violatedL, intViolated, List.find?_map, Function.comp_def]
  congr 2
  funext i
  rw [← ListMatrix.dotProduct_ofFn_getD_left, ListMatrix.dotProduct_ofFn]
  rfl

/-- The stored step with a cut is `intStep`. -/
private theorem cutL_ofFn (p : ℕ) (s : IntState (Fin d)) (a : Fin d → ℤ) :
    cutL (2 ^ p) d d (List.ofFn fun i => List.ofFn (s.shape i)) (List.ofFn s.center)
      (List.ofFn a) = toSt (false, intStep p s a) := by
  have hv : ((List.ofFn fun i => List.ofFn (s.shape i)).map
      fun row => ListMatrix.dotProduct d row (List.ofFn a)) = List.ofFn (s.shape *ᵥ a) := by
    simp only [List.map_ofFn, Function.comp_def, ListMatrix.dotProduct_ofFn]
    rfl
  simp only [cutL, hv, ListMatrix.dotProduct_ofFn, toSt, intStep, shapeRows, centerL,
    Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def, newEntry, newCenter,
    Fintype.card_fin]
  rfl

/-- The stored step with a stored row as cut is `intStep` with the row of `LPFeasibility.matrix`. -/
private theorem cutL_row (p : ℕ) (s : IntState (Fin d)) (rows : List LinearInequality)
    (i : Fin rows.length) :
    cutL (2 ^ p) d d (List.ofFn fun i => List.ofFn (s.shape i)) (List.ofFn s.center)
        rows[i].coeffs =
      toSt (false, intStep p s (LPFeasibility.matrix rows d i)) := by
  rw [← cutL_ofFn, ofFn_matrix]
  simp only [cutL, ListMatrix.dotProduct_ofFn_getD_left, ListMatrix.dotProduct_ofFn_getD_right]

private theorem dotProduct_self_eq_zero (rows : List LinearInequality) (i : Fin rows.length) :
    (ListMatrix.dotProduct d rows[i].coeffs rows[i].coeffs == 0) =
      decide (LPFeasibility.matrix rows d i = 0) := by
  rw [← ListMatrix.dotProduct_ofFn_getD_left, ← ListMatrix.dotProduct_ofFn_getD_right,
    ← ofFn_matrix, ListMatrix.dotProduct_ofFn, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact _root_.dotProduct_self_eq_zero

/-- **The stored step is the frozen step.** -/
private theorem stepL_toSt (p E : ℕ) (rows : List LinearInequality) (st : Bool × IntState (Fin d)) :
    stepL ⟨2 ^ p, d, E, rows⟩ (toSt st) =
      toSt (frozenStep p (LPFeasibility.matrix rows d) (LPFeasibility.rhs rows) E st) := by
  simp only [stepL, toSt]
  rw [violatedL_ofFn]
  cases hv : intViolated p (LPFeasibility.matrix rows d) (LPFeasibility.rhs rows) E st.2.center with
  | none => simp [frozenStep, hv]
  | some i =>
    simp only [Option.map_some, Option.elim_some, dotProduct_self_eq_zero, frozenStep, hv]
    split_ifs with h
    · rfl
    · rw [cutL_row]
      rfl

/-- The stored run is the frozen run. -/
private theorem stepL_iterate_toSt (p E : ℕ) (rows : List LinearInequality)
    (st : Bool × IntState (Fin d)) (l : ℕ) :
    (stepL ⟨2 ^ p, d, E, rows⟩)^[l] (toSt st) =
      toSt ((frozenStep p (LPFeasibility.matrix rows d) (LPFeasibility.rhs rows) E)^[l] st) :=
  (Function.Semiconj.iterate_right (f := toSt) (fun st => (stepL_toSt p E rows st).symm) l st).symm

/-! ### Sizes of the stored states -/

/-- The encoding of the parameters of a stored run. -/
private enc_structure encRunParams : RunParams where
  twoP : encIntBin, dim : encUnary, scale : encIntBin,
  rows : (encList encLinearInequality)

/-- The encoding of a stored state. -/
private enc_structure encRunState : RunState where
  found : encBool, shape : (encList (encList encIntBin)), center : (encList encIntBin)

/-- The bound on the encoded length of a stored state in dimension `d` with entries below `2ˢ`. -/
private def stBound (d s : ℕ) : ℕ :=
  4 + 2 * (d * (2 * (d * (2 * s + 3)) + 1)) + d * (2 * s + 3)

/-- The encoded length of a stored state with entries below `2ˢ`. -/
private theorem length_encRunState_toSt_le {b : Bool} {s : IntState (Fin d)} {k : ℕ}
    (hS : ∀ i j, |s.shape i j| < 2 ^ k) (hX : ∀ i, |s.center i| < 2 ^ k) :
    (encRunState (toSt (b, s))).length ≤ stBound d k := by
  have hrow (i : Fin d) : (encList encIntBin (List.ofFn (s.shape i))).length ≤
      d * (2 * (k + 1) + 1) := by
    have h := length_encList_le encIntBin (List.ofFn (s.shape i)) (b := k + 1) fun z hz => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hz
      exact length_encIntBin_le_of_abs_lt (hS i j)
    rwa [List.length_ofFn] at h
  have hrows := length_encList_le (encList encIntBin) (List.ofFn fun i => List.ofFn (s.shape i))
    (b := d * (2 * (k + 1) + 1)) fun r hr => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hr
      exact hrow i
  have hX' := length_encList_le encIntBin (List.ofFn s.center) (b := k + 1) fun z hz => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
    exact length_encIntBin_le_of_abs_lt (hX i)
  rw [List.length_ofFn] at hrows hX'
  have hb : (encBool b).length = 1 := by simp
  rw [encRunState_apply]
  simp only [toSt, encRunStateFields, stBound]
  rw [length_encProd, length_encProd, hb]
  nlinarith

/-- The bound of `abs_frozenStep_iterate_le` has at most `2 size(R) + 2N + p + 3` bits. -/
private theorem runBound_lt (R N p : ℕ) :
    (R : ℤ) ^ 2 * 2 ^ N * 2 ^ p + N * (1 + R * 2 ^ N * 2 ^ p) <
      2 ^ (2 * R.size + 2 * N + p + 3) := by
  set Q := 2 ^ N * 2 ^ p with hQ
  have hQs : Q.size = N + p + 1 := by rw [hQ, ← pow_add, Nat.size_pow]
  have h1 := Nat.size_mul_le (R * R) Q
  have h2 := Nat.size_mul_le R R
  have h3 := Nat.size_mul_le N (1 + R * Q)
  have h4 := Nat.size_add_le_max 1 (R * Q)
  have h5 := Nat.size_mul_le R Q
  have h6 := Nat.size_le_self N
  have h7 := Nat.size_add_le_max (R * R * Q) (N * (1 + R * Q))
  have hlt : R * R * Q + N * (1 + R * Q) < 2 ^ (2 * R.size + 2 * N + p + 3) :=
    Nat.size_le.1 (by simp only [Nat.size_one] at h4; omega)
  have he : (R : ℤ) ^ 2 * 2 ^ N * 2 ^ p + N * (1 + R * 2 ^ N * 2 ^ p) =
      ((R * R * Q + N * (1 + R * Q) : ℕ) : ℤ) := by
    rw [hQ]
    push_cast
    ring
  rw [he]
  exact_mod_cast hlt

/-! ### The run as a function of its parameters -/

/-- The input of a stored run. -/
structure RunInput where
  /-- The precision `p`, in unary. -/
  precision : ℕ
  /-- The number of steps `N`, in unary. -/
  stepCount : ℕ
  /-- The radius `R` of the first ball, in binary. -/
  radius : ℕ
  /-- The factor `E` of the left-hand sides, in binary. -/
  scale : ℕ
  /-- The dimension `d`, in unary. -/
  dim : ℕ
  /-- The rows `⟨a, β⟩` of the system `E (a ⬝ᵥ x) ≤ β`. -/
  rows : List LinearInequality

/-- The encoding of the input of a stored run: `p`, `N` and `d` in unary, `R` and `E` in binary,
and the rows by `encLinearInequality`. -/
enc_structure encRunInput : RunInput where
  precision : encUnary, stepCount : encUnary, radius : encNat, scale : encNat, dim : encUnary,
  rows : (encList encLinearInequality)

/-- Whether the parameters satisfy the hypotheses of `toRat_intIterate`: `2 ≤ d`, `0 < E` and
`108 d³ 4ᴺ ≤ R² 2ᵖ`. -/
@[expose] def runOk (x : RunInput) : Bool :=
  2 ≤ x.dim && 0 < x.scale &&
    decide (108 * x.dim ^ 3 * 4 ^ x.stepCount ≤ x.radius ^ 2 * 2 ^ x.precision)

/-- The parameters of the stored run. -/
private def runPar (x : RunInput) : RunParams := ⟨2 ^ x.precision, x.dim, x.scale, x.rows⟩

/-- The number of steps: `N` when the parameters satisfy `runOk`, and `0` otherwise. -/
private def runCount (x : RunInput) : ℕ := if runOk x then x.stepCount else 0

/-- The first stored state: `R² 2ᵖ` times the identity and the center `0`. -/
private def runInit (x : RunInput) : RunState :=
  ⟨false, (List.range x.dim).map (fun i => (List.range x.dim).map fun j =>
      if i = j then ((x.radius ^ 2 * 2 ^ x.precision : ℕ) : ℤ) else 0),
    List.replicate x.dim 0⟩

/-- **The stored run.** When the parameters satisfy `runOk`, whether one of the first `N` centers
solves the stored system; otherwise `false`, without looking at any center. -/
def runL (x : RunInput) : Bool := ((stepL (runPar x))^[runCount x] (runInit x)).found

/-- The first stored state is the first state of `intIterate`. -/
private theorem runInit_eq (x : RunInput) :
    runInit x = toSt (d := x.dim)
      (false, intIterate x.precision (LPFeasibility.matrix x.rows x.dim) (LPFeasibility.rhs x.rows)
        x.scale x.radius 0) := by
  simp only [runInit, toSt, intIterate]
  rw [RunState.mk.injEq]
  refine ⟨rfl, ?_, ?_⟩
  · apply List.ext_getElem (by simp)
    intro i h₁ h₂
    apply List.ext_getElem (by simp)
    intro j h₃ h₄
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs <;> simp_all [Fin.ext_iff]
  · apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp

private theorem hyps_of_runOk {x : RunInput} (h : runOk x = true) :
    0 < x.scale ∧ 2 ≤ Fintype.card (Fin x.dim) ∧
      108 * (Fintype.card (Fin x.dim) : ℝ) ^ 3 * (2 ^ x.precision)⁻¹ * 4 ^ x.stepCount ≤
        (x.radius : ℝ) ^ 2 := by
  simp only [runOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd, hE⟩, hδ⟩ := h
  refine ⟨hE, by simpa using hd, ?_⟩
  have hδ' : (108 * x.dim ^ 3 * 4 ^ x.stepCount : ℝ) ≤ x.radius ^ 2 * 2 ^ x.precision := by
    exact_mod_cast hδ
  rw [Fintype.card_fin, mul_right_comm, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  exact hδ'

/-- When the parameters fail `runOk`, the stored run takes no step and answers `false`. -/
theorem runL_of_runOk_eq_false {x : RunInput} (h : runOk x = false) : runL x = false := by
  simp [runL, runCount, h, runInit]

/-- **The stored run answers the search** when the parameters satisfy `runOk`. -/
theorem runL_eq {x : RunInput} (h : runOk x = true) :
    runL x = intSearch x.precision x.stepCount (LPFeasibility.matrix x.rows x.dim)
      (LPFeasibility.rhs x.rows) x.scale x.radius := by
  rw [runL, runCount, ite_eq_left h, runInit_eq, runPar, stepL_iterate_toSt, toSt,
    frozenStep_iterate_fst]

/-- Every stored state of the run has encoded length at most this bound. -/
private def runBound (x : RunInput) : ℕ :=
  stBound x.dim (2 * x.radius.size + 2 * x.stepCount + x.precision + 3) +
    (encRunState (runInit x)).length

/-- Every state of the stored run has encoded length at most `runBound`. -/
private theorem length_runState_le (x : RunInput) {i : ℕ} (hi : i ≤ runCount x) :
    (encRunState ((stepL (runPar x))^[i] (runInit x))).length ≤ runBound x := by
  by_cases h : runOk x = true
  · obtain ⟨hE, hn, hδR⟩ := hyps_of_runOk h
    rw [runCount, ite_eq_left h] at hi
    rw [runInit_eq, runPar, stepL_iterate_toSt]
    obtain ⟨hS, hX⟩ := abs_frozenStep_iterate_le hE hn hδR
      (A := LPFeasibility.matrix x.rows x.dim) (β := LPFeasibility.rhs x.rows) hi
    have hM := runBound_lt x.radius x.stepCount x.precision
    have hpair : ((frozenStep x.precision (LPFeasibility.matrix x.rows x.dim)
        (LPFeasibility.rhs x.rows) x.scale)^[i]
        (false, intIterate x.precision (LPFeasibility.matrix x.rows x.dim)
          (LPFeasibility.rhs x.rows) x.scale x.radius 0)) =
        (_, _) := rfl
    rw [hpair]
    exact (length_encRunState_toSt_le (fun a b => (hS a b).trans_lt hM)
      fun a => (hX a).trans_lt hM).trans (Nat.le_add_right _ _)
  · rw [runCount, ite_eq_right h] at hi
    rw [Nat.le_zero.1 hi, Function.iterate_zero, id]
    exact Nat.le_add_left _ _

/-! ### Polynomial time -/

open Cslib

private theorem violatedL_poly : ComputableInPolyTime
    (fun p : (ℤ × ℤ) × ℕ × List LinearInequality × List ℤ =>
      violatedL p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
    (encProd (encProd encIntBin encIntBin) (encProd encUnary
      (encProd (encList encLinearInequality) (encList encIntBin))))
    (encOption encLinearInequality) := by
  polytime [violatedL]

@[local fun_prop]
private theorem violatedL_poly' {α : Type} {encIn : α ↪ List Bool} {twoP E : α → ℤ}
    {d : α → ℕ} {rows : α → List LinearInequality} {X : α → List ℤ}
    (h₁ : ComputableInPolyTime twoP encIn encIntBin) (h₂ : ComputableInPolyTime E encIn encIntBin)
    (h₃ : ComputableInPolyTime d encIn encUnary)
    (h₄ : ComputableInPolyTime rows encIn (encList encLinearInequality))
    (h₅ : ComputableInPolyTime X encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => violatedL (twoP x) (E x) (d x) (rows x) (X x)) encIn
      (encOption encLinearInequality) :=
  violatedL_poly.comp (g := fun x => ((twoP x, E x), d x, rows x, X x)) (by fun_prop)

@[local fun_prop] private theorem shapeRows_poly {α : Type} {encIn : α ↪ List Bool} {nn σ : α → ℤ}
    {S : α → List (List ℤ)} {v : α → List ℤ}
    (hnn : ComputableInPolyTime nn encIn encIntBin) (hσ : ComputableInPolyTime σ encIn encIntBin)
    (hS : ComputableInPolyTime S encIn (encList (encList encIntBin)))
    (hv : ComputableInPolyTime v encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => shapeRows (nn x) (σ x) (S x) (v x)) encIn
      (encList (encList encIntBin)) := by
  unfold shapeRows
  refine ComputableInPolyTime.mapWithInput (encA := encProd (encList encIntBin) encIntBin)
    (by polytime) ?_
  refine ComputableInPolyTime.mapWithInput (encA := encProd encIntBin encIntBin) (by polytime) ?_
  polytime [newEntry]

@[local fun_prop]
private theorem centerL_poly {α : Type} {encIn : α ↪ List Bool} {twoP nn σ : α → ℤ}
    {X v : α → List ℤ}
    (htwoP : ComputableInPolyTime twoP encIn encIntBin)
    (hnn : ComputableInPolyTime nn encIn encIntBin) (hσ : ComputableInPolyTime σ encIn encIntBin)
    (hX : ComputableInPolyTime X encIn (encList encIntBin))
    (hv : ComputableInPolyTime v encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => centerL (twoP x) (nn x) (σ x) (X x) (v x)) encIn
      (encList encIntBin) := by
  unfold centerL
  refine ComputableInPolyTime.mapWithInput (encA := encProd encIntBin encIntBin) (by polytime) ?_
  polytime [newCenter]

private theorem cutL_poly : ComputableInPolyTime
    (fun p : (ℤ × ℤ) × ℕ × List (List ℤ) × List ℤ × List ℤ =>
      cutL p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (encProd (encProd encIntBin encIntBin) (encProd encUnary
      (encProd (encList (encList encIntBin)) (encProd (encList encIntBin) (encList encIntBin)))))
    encRunState := by
  polytime [cutL]

@[local fun_prop] private theorem cutL_poly' {α : Type} {encIn : α ↪ List Bool} {twoP nn : α → ℤ}
    {d : α → ℕ} {S : α → List (List ℤ)} {X a : α → List ℤ}
    (h₁ : ComputableInPolyTime twoP encIn encIntBin) (h₂ : ComputableInPolyTime nn encIn encIntBin)
    (h₃ : ComputableInPolyTime d encIn encUnary)
    (h₄ : ComputableInPolyTime S encIn (encList (encList encIntBin)))
    (h₅ : ComputableInPolyTime X encIn (encList encIntBin))
    (h₆ : ComputableInPolyTime a encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => cutL (twoP x) (nn x) (d x) (S x) (X x) (a x)) encIn
      encRunState :=
  cutL_poly.comp (g := fun x => ((twoP x, nn x), d x, S x, X x, a x)) (by fun_prop)

/-- The stored step runs in polynomial time. -/
private theorem stepL_poly : ComputableInPolyTime (fun p : RunParams × RunState => stepL p.1 p.2)
    (encProd encRunParams encRunState) encRunState := by
  polytime [stepL]

private theorem runInit_poly : ComputableInPolyTime runInit encRunInput encRunState := by
  have hshape : ComputableInPolyTime (fun x : RunInput => (List.range x.dim).map fun i =>
      (List.range x.dim).map fun j => if i = j then ((x.radius ^ 2 * 2 ^ x.precision : ℕ) : ℤ)
        else 0) encRunInput (encList (encList encIntBin)) := by
    refine ComputableInPolyTime.mapWithInput (encA := encUnary) (by polytime) ?_
    refine ComputableInPolyTime.mapWithInput (encA := encUnary) (by polytime) ?_
    polytime
  unfold runInit
  polytime

private theorem stBound_le (d k : ℕ) : stBound d k ≤ 21 * (d + 1) ^ 2 * (k + 1) := by
  unfold stBound
  nlinarith [Nat.zero_le d, Nat.zero_le k, Nat.zero_le (d * k)]

private theorem runBound_poly : PolyBounded (fun x => (encRunInput x).length) runBound := by
  have hp := (show ComputableInPolyTime (fun x : RunInput => x.precision) encRunInput encUnary by
    polytime).polyBounded_length
  have hN := (show ComputableInPolyTime (fun x : RunInput => x.stepCount) encRunInput encUnary by
    polytime).polyBounded_length
  have hR := (show ComputableInPolyTime (fun x : RunInput => x.radius) encRunInput encNat by
    polytime).polyBounded_length
  have hd := (show ComputableInPolyTime (fun x : RunInput => x.dim) encRunInput encUnary by
    polytime).polyBounded_length
  have hb := ((PolyBounded.const 21).mul ((hd.add (.const 1)).pow 2)).mul
    (((((PolyBounded.const 2).mul hR).add ((PolyBounded.const 2).mul hN)).add hp).add (.const 4))
  refine (hb.add runInit_poly.polyBounded_length).mono fun x => ?_
  have hsize : x.radius.size ≤ (encNat x.radius).length := (length_encNat_eq_size _).ge
  simp only [encUnary_apply, List.length_replicate, runBound] at *
  refine Nat.add_le_add_right ((stBound_le _ _).trans ?_) _
  exact Nat.mul_le_mul_left _ (by omega)

/-- **The stored run runs in polynomial time.** -/
theorem runL_poly : ComputableInPolyTime runL encRunInput encBool := by
  have hrun := ComputableInPolyTime.iterateWith (encIn := encRunInput) (encState := encRunState)
    (encPar := encRunParams) (par := runPar) (count := runCount) (init := runInit) (step := stepL)
    (by polytime [runPar]) (by polytime [runCount, runOk]) runInit_poly stepL_poly runBound_poly
    fun x _ hi => length_runState_le x hi
  exact encRunState_found_polyTime hrun

end Cslib.Algorithms.Ellipsoid.Khachiyan
