/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import CslibFrontier.Computability.Complexity.Problems.RationalLinearProgramming
public import CslibFrontier.Algorithms.Ellipsoid.Khachiyan.FixedPoint
import CslibFrontier.Computability.PolyTime.LinearAlgebra.Khachiyan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Fold

/-!
# Linear-programming feasibility is in `P`

Khachiyan's algorithm decides `LPFeasibility`, whether a system of linear inequalities with
integer data has a rational solution, and a multitape Turing machine runs it in time polynomial in
the length of the encoded system (Khachiyan; Korte and Vygen, Theorem 4.18). With the existing
reduction that clears denominators, the same holds for systems with rational data, whether the
solution is sought over the rationals or the reals.

A system `C` of `m` inequalities is read as the matrix `matrix C n` with `n = width C` columns,
the length of its longest coefficient list, and its entries are at most `B = entryMax C` in
absolute value. The machine computes the parameters of `isFeasibleFixed` from `m`, `n` and `B`:
the precision `p` and the number of steps `N` in unary, which are polynomial in the input length,
and the radius `R` and the scale `1 / ε` in binary. It then runs the stored fixed-point run
`runL`, which is polynomial in those parameters (`runL_poly`).

## Main definitions

* `Cslib.Complexity.LPFeasibility.khachiyan`: Khachiyan's algorithm on an encoded system.

## Main results

* `Cslib.Complexity.LPFeasibility.khachiyan_iff`: it decides `LPFeasibility`.
* `Cslib.Complexity.LPFeasibility.khachiyan_poly`: it runs in polynomial time.
* `Cslib.Complexity.LPFeasibility.mem_P`: `LPFeasibility ∈ P`, for integer data.
* `Cslib.Complexity.rationalLPFeasibility_mem_P`, `Cslib.Complexity.realLPFeasibility_mem_P`:
  the same for rational data.

## Differences from the source

The source shows that linear programming, an optimization problem with rational data, is solvable
in polynomial time; here the problem is feasibility, of an integer system (`LPFeasibility`) or
of a rational one (`RationalLPFeasibility`). The differences of `isFeasibleFixed` from the
source's algorithm are listed in `Cslib.Algorithms.Ellipsoid.Khachiyan.FixedPoint`: the
parameters come from `m`, `n` and `B` rather than from the encoding length, and the rounding is
to the grid `2⁻ᵖ`. The
running time is shown to be polynomial; its exponent, the subject of Exercise 9 of Chapter 4, is not
computed.

## References

* [B. Korte, J. Vygen, *Combinatorial Optimization*][KorteVygen2008], Section 4.5, Theorem 4.18 and
  the remark after its proof (pp. 87–88)
-/

public section

namespace Cslib.Complexity.LPFeasibility

open Cslib.Algorithms.Ellipsoid.Khachiyan Matrix

/-- The number of variables of `C`: the length of its longest coefficient list. -/
@[expose] def width (C : List LinearInequality) : ℕ := (C.map fun c => c.coeffs.length).foldr max 0

/-- The largest absolute value of a coefficient or right-hand side of `C`. -/
private def entryMax (C : List LinearInequality) : ℕ :=
  (C.map fun c => max ((c.coeffs.map Int.natAbs).foldr max 0) c.bound.natAbs).foldr max 0

/-- The input of the stored run of `isFeasibleFixed (matrix C (width C)) (rhs C)`. -/
private def runInput (C : List LinearInequality) : RunInput :=
  let m := C.length
  let d := width C + 2
  let B := entryMax C
  ⟨precision m d B, steps m d B, radius m d B, epsInv m d B, d,
    C.map fun c => { c with bound := c.bound * epsInv m d B + 1 }⟩

/-- The entry bound is the largest absolute value of a coefficient or right-hand side. -/
private example : entryMax [⟨[1, -7], 3⟩, ⟨[4], -5⟩] = 7 := by decide

/-- The system `x ≤ 0, -x ≤ -1` has two rows of width `1`, padded to dimension `3`. -/
private example : (runInput [⟨[1], 0⟩, ⟨[-1], -1⟩]).dim = 3 := by decide

/-- **Khachiyan's algorithm on an encoded system.** -/
def khachiyan (C : List LinearInequality) : Bool := runL (runInput C)

/-- Every coefficient list of `C` has length at most `width C`. -/
theorem length_le_width {C : List LinearInequality} {c : LinearInequality} (hc : c ∈ C) :
    c.coeffs.length ≤ width C :=
  List.le_max_of_le' 0 (List.mem_map_of_mem hc) le_rfl

private theorem natAbs_le_entryMax {C : List LinearInequality} (i : Fin C.length) (j : ℕ) :
    (C[i].coeffs.getD j 0).natAbs ≤ entryMax C ∧ C[i].bound.natAbs ≤ entryMax C := by
  have hc : max ((C[i].coeffs.map Int.natAbs).foldr max 0) C[i].bound.natAbs ≤ entryMax C :=
    List.le_max_of_le' 0 (List.mem_map_of_mem (List.getElem_mem _)) le_rfl
  refine ⟨?_, (le_max_right _ _).trans hc⟩
  rw [List.getD_eq_getElem?_getD]
  rcases h : C[i].coeffs[j]? with _ | a
  · simp
  · refine le_trans ?_ ((le_max_left _ _).trans hc)
    exact List.le_max_of_le' 0 (List.mem_map_of_mem (List.mem_of_getElem? h)) le_rfl

private theorem le_entryBound {C : List LinearInequality} (i : Fin C.length) :
    max ((C[i].coeffs.map Int.natAbs).foldr max 0) C[i].bound.natAbs ≤
      entryBound (matrix C (width C)) (rhs C) := by
  refine le_trans (max_le_max (List.max_le_of_forall_le _ _ fun y hy => ?_) le_rfl)
    (Finset.le_sup (f := fun i => max (Finset.univ.sup fun j => (matrix C (width C) i j).natAbs)
      (rhs C i).natAbs) (Finset.mem_univ i))
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have hjw : j < width C := hj.trans_le (length_le_width (List.getElem_mem _))
  refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun j => (matrix C (width C) i j).natAbs)
    (Finset.mem_univ ⟨j, hjw⟩))
  simp only [matrix, of_apply, List.getD_eq_getElem?_getD, Fin.getElem_fin]
  rw [List.getElem?_eq_getElem (l := C[(i : ℕ)].coeffs) (by simpa using hj), Option.getD_some]

/-- `entryMax C` is the entry bound of the matrix and right-hand side of `C`. -/
private theorem entryMax_eq (C : List LinearInequality) :
    entryMax C = entryBound (matrix C (width C)) (rhs C) := by
  refine le_antisymm (List.max_le_of_forall_le _ _ fun x hx => ?_) (Finset.sup_le fun i _ => ?_)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact le_entryBound ⟨i, hi⟩
  · exact max_le (Finset.sup_le fun j _ => (natAbs_le_entryMax i j).1) (natAbs_le_entryMax i 0).2

private theorem intSearch_cast {m m' k : ℕ} (h : m = m') (p N : ℕ)
    (A : Matrix (Fin m) (Fin k) ℤ) (β : Fin m → ℤ) (E R : ℕ) :
    intSearch p N A β E R =
      intSearch p N (A.submatrix (Fin.cast h.symm) id) (β ∘ Fin.cast h.symm) E R := by
  subst h
  rfl

private theorem matrix_runInput (C : List LinearInequality) (k : ℤ)
    (h : (C.map fun c => { c with bound := c.bound * k + 1 }).length = C.length) :
    (LPFeasibility.matrix (C.map fun c => { c with bound := c.bound * k + 1 })
      (width C + 2)).submatrix (Fin.cast h.symm) id = pad (matrix C (width C)) := by
  ext i j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp [pad, matrix]
  · have hl := length_le_width (List.getElem_mem (l := C) i.isLt)
    simp only [matrix, pad, submatrix_apply, of_apply, Fin.append_right, Pi.zero_apply, id_eq,
      Fin.val_cast, List.getElem_map, Fin.val_natAdd]
    exact List.getD_eq_default _ _ (by omega)

private theorem rhs_runInput (C : List LinearInequality) (k : ℤ)
    (h : (C.map fun c => { c with bound := c.bound * k + 1 }).length = C.length) :
    LPFeasibility.rhs (C.map fun c => { c with bound := c.bound * k + 1 }) ∘ Fin.cast h.symm =
      fun i => rhs C i * k + 1 := by
  funext i
  simp [rhs]

private theorem runOk_runInput (C : List LinearInequality) : runOk (runInput C) = true := by
  have h := mul_inv_two_pow_precision_le_radius_sq C.length (width C + 2) (entryMax C)
  rw [mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h
  have h' : 108 * (width C + 2) ^ 3 * 4 ^ steps C.length (width C + 2) (entryMax C) ≤
      radius C.length (width C + 2) (entryMax C) ^ 2 *
        2 ^ precision C.length (width C + 2) (entryMax C) := by
    exact_mod_cast h
  simp [runOk, runInput, h', epsInv]

/-- `khachiyan` runs `isFeasibleFixed` on the matrix of `C`. -/
theorem khachiyan_eq (C : List LinearInequality) :
    khachiyan C = isFeasibleFixed (matrix C (width C)) (rhs C) := by
  rw [khachiyan, runL_eq (runOk_runInput C), isFeasibleFixed, ← entryMax_eq]
  simp only [runInput]
  rw [intSearch_cast (List.length_map _), matrix_runInput _ _ (List.length_map _),
    rhs_runInput _ _ (List.length_map _)]

/-- **Khachiyan's algorithm decides `LPFeasibility`.** -/
theorem khachiyan_iff (C : List LinearInequality) : khachiyan C = true ↔ C ∈ LPFeasibility := by
  rw [khachiyan_eq, isFeasibleFixed_iff, mem_iff_exists_mulVec_le fun c hc => length_le_width hc]

/-! ### Polynomial time -/

open Turing.MultiTapeTM Cslib

variable {α : Type} {encIn : α ↪ List Bool} {m n B : α → ℕ}

@[local fun_prop] private theorem certBound_poly (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary) (hB : ComputableInPolyTime B encIn encNat) :
    ComputableInPolyTime (fun x => certBound (m x) (n x) (B x)) encIn encNat := by
  have h : ComputableInPolyTime (fun x => ((n x + 1) * (B x + 1) ^ 2 + 1) ^ m x) encIn encNat :=
    ComputableInPolyTime.binary_pow' (by polytime) hm
  unfold certBound
  polytime

@[local fun_prop] private theorem solBound_poly (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary) (hB : ComputableInPolyTime B encIn encNat) :
    ComputableInPolyTime (fun x => solBound (m x) (n x) (B x)) encIn encNat := by
  have h : ComputableInPolyTime (fun x => (m x * (B x + 1) ^ 2 + 1) ^ (2 * n x + m x)) encIn
      encNat :=
    ComputableInPolyTime.binary_pow' (by polytime) (by polytime)
  unfold solBound
  polytime

@[local fun_prop] private theorem steps_poly (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary) (hB : ComputableInPolyTime B encIn encNat) :
    ComputableInPolyTime (fun x => steps (m x) (n x) (B x)) encIn encUnary := by
  have hr : ComputableInPolyTime (fun x => ratio (m x) (n x) (B x)) encIn encNat := by
    unfold ratio radius epsInv
    polytime
  unfold steps
  polytime

@[local fun_prop] private theorem precision_poly (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary) (hB : ComputableInPolyTime B encIn encNat) :
    ComputableInPolyTime (fun x => precision (m x) (n x) (B x)) encIn encUnary := by
  unfold precision
  polytime

@[local fun_prop] private theorem epsInv_poly (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary) (hB : ComputableInPolyTime B encIn encNat) :
    ComputableInPolyTime (fun x => epsInv (m x) (n x) (B x)) encIn encNat := by
  unfold epsInv
  polytime

@[local fun_prop] private theorem radius_poly (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary) (hB : ComputableInPolyTime B encIn encNat) :
    ComputableInPolyTime (fun x => radius (m x) (n x) (B x)) encIn encNat := by
  unfold radius
  polytime

private theorem width_poly : ComputableInPolyTime width encSystem encUnary := by
  have h := (ComputableInPolyTime.unary_foldl_max 0).comp
    (show ComputableInPolyTime (fun C : List LinearInequality => C.map fun c => c.coeffs.length)
      encSystem (encList encUnary) by polytime)
  refine h.of_enc_eq fun C => ?_
  rw [Function.comp_apply, width, List.foldl_eq_foldr]

private theorem entryMax_poly : ComputableInPolyTime entryMax encSystem encNat := by
  have hrow : ComputableInPolyTime (fun c : LinearInequality =>
      max ((c.coeffs.map Int.natAbs).foldl max 0) c.bound.natAbs) encLinearInequality encNat :=
    ComputableInPolyTime.binary_max' (ComputableInPolyTime.binary_foldl_max 0 (by polytime))
      (by polytime)
  have h := ComputableInPolyTime.binary_foldl_max 0
    (show ComputableInPolyTime (fun C : List LinearInequality => C.map fun c =>
      max ((c.coeffs.map Int.natAbs).foldl max 0) c.bound.natAbs) encSystem (encList encNat) by
        polytime)
  refine h.of_enc_eq fun C => ?_
  simp only [entryMax, List.foldl_eq_foldr]

@[local fun_prop] private theorem width_poly' {α : Type} {encIn : α ↪ List Bool}
    {C : α → List LinearInequality} (hC : ComputableInPolyTime C encIn encSystem) :
    ComputableInPolyTime (fun x => width (C x)) encIn encUnary :=
  width_poly.comp hC

@[local fun_prop] private theorem entryMax_poly' {α : Type} {encIn : α ↪ List Bool}
    {C : α → List LinearInequality} (hC : ComputableInPolyTime C encIn encSystem) :
    ComputableInPolyTime (fun x => entryMax (C x)) encIn encNat :=
  entryMax_poly.comp hC

private theorem runInput_poly : ComputableInPolyTime runInput encSystem encRunInput := by
  have hrows : ComputableInPolyTime (fun C : List LinearInequality =>
      C.map fun c => (c.coeffs, c.bound * (epsInv C.length (width C + 2) (entryMax C) : ℤ) + 1))
      encSystem (encList (encProd (encList encIntBin) encIntBin)) := by
    refine ComputableInPolyTime.mapWithInput (encA := encLinearInequality) (by polytime) ?_
    polytime
  unfold runInput
  polytime

/-- `khachiyan` runs in polynomial time. -/
theorem khachiyan_poly : ComputableInPolyTime khachiyan encSystem encBool :=
  runL_poly.comp runInput_poly

/-- **Linear-programming feasibility is in `P`** for integer data and rational solutions
(Khachiyan; Korte and Vygen, proof of Theorem 4.18). -/
theorem mem_P : LPFeasibility ∈ P encSystem :=
  ⟨khachiyan, khachiyan_poly, fun C => (khachiyan_iff C).symm⟩

end Cslib.Complexity.LPFeasibility

namespace Cslib.Complexity

/-- **Linear-programming feasibility of a rational system is in `P`** (Khachiyan; Korte and
Vygen, proof of Theorem 4.18): clear denominators and run Khachiyan's algorithm. -/
theorem rationalLPFeasibility_mem_P : RationalLPFeasibility ∈ P encRationalSystem :=
  polyTimeReducible_rationalLP_lpFeasibility.mem_P LPFeasibility.mem_P

/-- Real feasibility of a rational system of linear inequalities is in `P`. -/
theorem realLPFeasibility_mem_P : RealLPFeasibility ∈ P encRationalSystem :=
  realLPFeasibility_eq_rationalLPFeasibility ▸ rationalLPFeasibility_mem_P

end Cslib.Complexity
