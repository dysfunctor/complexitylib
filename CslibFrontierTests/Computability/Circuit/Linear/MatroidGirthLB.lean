/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.CutRank
import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.PlotkinCentroid
import Mathlib.Tactic.NormNum

/-!
# Tests for Systematic Matroid Invariants, Cut-Rank, and Plotkin–Centroid Branch-Width

Concrete witnesses for `extendedHamming84` girth, empty-dimension `⊤` girth/cogirth boundaries,
single-gate `XORCircuit 2` depth, `Depth2Circuit`/`Depth3Circuit` bypass bounds,
`binaryEntropy (1 / 2) = 1`, zero vs. nonzero cut-rank separations on `Fin 2 × Fin 2` matrices,
and the Plotkin–Centroid branch-width lower bound.
-/

namespace CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB

open Cslib.Circuits.Linear.MatroidGirthLB

/-! ### Definitions, girth, and small circuits -/

example : matroidGirth extendedHamming84 ≤ 4 := by
  let x : Fin 4 → ZMod 2 := ![1, 0, 0, 0]
  have hx : x ≠ 0 := fun h => by
    have h0 := congr_fun h 0
    simp only [x, Matrix.cons_val_zero, Pi.zero_apply, one_ne_zero] at h0
  have hle := matroidGirth_le extendedHamming84 hx
  have hwx : hammingWeight x = 1 := by
    rw [hammingWeight_eq_hammingNorm]
    decide
  have hwm : hammingWeight (extendedHamming84.mulVec x) = 3 := by
    rw [hammingWeight_eq_hammingNorm]
    decide
  rw [hwx, hwm] at hle
  exact hle

example (M : Matrix (Fin 3) (Fin 0) (ZMod 2)) :
    matroidGirth M = ⊤ ∧ matroidCogirth M = 1 := by
  refine ⟨by simp, le_antisymm (matroidGirth_le_add_one (by omega) M.transpose) ?_⟩
  rw [matroidCogirth, le_matroidGirth_iff]
  intro c hc
  have hw : 0 < hammingWeight c := by
    rw [hammingWeight_eq_hammingNorm]
    exact hammingNorm_pos_iff.mpr hc
  exact Nat.cast_le.mpr (by omega)

example (M : Matrix (Fin 0) (Fin 3) (ZMod 2)) :
    matroidCogirth M = ⊤ ∧ matroidGirth M = 1 := by
  refine ⟨by simp [matroidCogirth], le_antisymm (matroidGirth_le_add_one (by omega) M) ?_⟩
  rw [le_matroidGirth_iff]
  intro x hx
  have hw : 0 < hammingWeight x := by
    rw [hammingWeight_eq_hammingNorm]
    exact hammingNorm_pos_iff.mpr hx
  exact Nat.cast_le.mpr (by omega)

example (M : Matrix (Fin 0) (Fin 0) (ZMod 2)) :
    matroidGirth M = ⊤ ∧ matroidCogirth M = ⊤ := by
  simp [matroidCogirth]

example : ∃ C : XORCircuit 2,
    C.Computes (Matrix.of fun (_ : Fin 1) => ![1, 1]) ∧ C.depth = 1 := by
  let C : XORCircuit 2 := ⟨1, fun _ => ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Nat.zero_lt_one⟩⟩
  have hv0 : ∀ j : Fin 2, C.wireVec 0 j = if j.val = 0 then 1 else 0 := fun j => by
    rw [XORCircuit.wireVec.eq_def]; simp [C]
  have hv1 : ∀ j : Fin 2, C.wireVec 1 j = if j.val = 1 then 1 else 0 := fun j => by
    rw [XORCircuit.wireVec.eq_def]; simp [C]
  have hd0 : C.wireDepth 0 = 0 := by rw [XORCircuit.wireDepth.eq_def]; simp [C]
  have hd1 : C.wireDepth 1 = 0 := by rw [XORCircuit.wireDepth.eq_def]; simp [C]
  have hd2 : C.wireDepth 2 = 1 := by
    rw [XORCircuit.wireDepth.eq_def, dite_eq_right (fun h => by simp [C] at h)]
    change 1 + max (C.wireDepth 0) (C.wireDepth 1) = 1
    rw [hd0, hd1]; norm_num
  refine ⟨C, fun i => Or.inr ⟨2, ?_⟩, ?_⟩
  · fin_cases i; ext j
    rw [XORCircuit.wireVec.eq_def, dite_eq_right (fun h => by simp [C] at h)]
    change C.wireVec 0 j + C.wireVec 1 j = (![1, 1] : Fin 2 → ZMod 2) j
    rw [hv0, hv1]; fin_cases j <;> decide
  · apply le_antisymm
    · refine Finset.sup_le fun w _ => ?_
      fin_cases w
      · exact le_trans hd0.le (by omega)
      · exact le_trans hd1.le (by omega)
      · exact hd2.le
    · exact le_trans hd2.symm.le (Finset.le_sup (f := C.wireDepth) (Finset.mem_univ (2 : Fin 3)))

example :
    depth2WireComplexity extendedHamming84 ≤ matrixNNZ extendedHamming84 ∧
      depth3WireComplexity extendedHamming84 ≤ matrixNNZ extendedHamming84 ∧
      binaryEntropy (1 / 2) = 1 := by
  let C2 : Depth2Circuit (ZMod 2) 4 4 := ⟨0, 0, 0, extendedHamming84⟩
  let C3 : Depth3Circuit (ZMod 2) 4 4 := ⟨0, 0, 0, 0, 0, 0, 0, extendedHamming84⟩
  have h0 {a b : ℕ} : matrixNNZ (0 : Matrix (Fin a) (Fin b) (ZMod 2)) = 0 := by simp [matrixNNZ]
  have h2 : depth2WireComplexity extendedHamming84 ≤ C2.wireCount :=
    depth2WireComplexity_le C2 (by simp only [Depth2Circuit.matrix, Matrix.zero_mul, zero_add, C2])
  have h3 : depth3WireComplexity extendedHamming84 ≤ C3.wireCount :=
    depth3WireComplexity_le C3 (by simp only [Depth3Circuit.matrix, Matrix.mul_zero, zero_add, C3])
  simp only [Depth2Circuit.wireCount, Depth3Circuit.wireCount, C2, C3, h0, zero_add] at h2 h3
  refine ⟨h2, h3, ?_⟩
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  simp only [binaryEntropy]
  split_ifs with h
  · have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    field_simp [hlog]; ring
  · exfalso; apply h; norm_num

/-! ### Cut-rank identities (zero vs. nonzero connectivity) -/

example :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
    let A : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 0, Sum.inr 0}
    matroidConnectivity M A = 0 ∧ matroidConnectivity M Aᶜ = 0 ∧
      Module.finrank (ZMod 2) ↥(primalCode M ⊓ supportedOn A) +
        Module.finrank (ZMod 2) ↥(dualCode M ⊓ supportedOn A) = 2 := by
  intro M A
  have hident := matroid_cut_rank_identities M A
  dsimp only at hident
  have hcard : ({Sum.inl 0, Sum.inr 0} : Finset (Fin 2 ⊕ Fin 2)).card = 2 := by decide
  have hm1 :
      M.submatrix
        (fun i : {i // i ∈ (Finset.univ.filter (fun i : Fin 2 => Sum.inl i ∈ A))ᶜ} => i.val)
        (fun j : {j // j ∈ Finset.univ.filter (fun j : Fin 2 => Sum.inr j ∈ A)} => j.val) = 0 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    fin_cases i
    · exact absurd hi (by decide)
    · fin_cases j
      · simp [M]
      · exact absurd hj (by decide)
  have hm2 :
      M.submatrix
        (fun i : {i // i ∈ Finset.univ.filter (fun i : Fin 2 => Sum.inl i ∈ A)} => i.val)
        (fun j : {j // j ∈ (Finset.univ.filter (fun j : Fin 2 => Sum.inr j ∈ A))ᶜ} => j.val) =
        0 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    fin_cases i
    · fin_cases j
      · exact absurd hj (by decide)
      · simp [M]
    · exact absurd hi (by decide)
  rw [hm1, hm2, Matrix.rank_zero, Matrix.rank_zero, zero_add] at hident
  dsimp only [A] at hident ⊢
  rw [hcard] at hident
  omega

example :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := ![![1, 1], ![1, 0]]
    let A : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 0, Sum.inr 0}
    matroidColRank M A = 2 ∧ matroidConnectivity M A = 2 := by
  intro M A
  have hcol := matroidColRank_eq M A
  have hident := matroid_cut_rank_identities M A
  dsimp only at hcol hident
  have hY1 : (Finset.univ.filter (fun i : Fin 2 => Sum.inl i ∈ A)).card = 1 := by decide
  let S1 := (Finset.univ.filter (fun i : Fin 2 => Sum.inl i ∈ A))ᶜ
  let T1 := Finset.univ.filter (fun j : Fin 2 => Sum.inr j ∈ A)
  let S2 := Finset.univ.filter (fun i : Fin 2 => Sum.inl i ∈ A)
  let T2 := (Finset.univ.filter (fun j : Fin 2 => Sum.inr j ∈ A))ᶜ
  let e1 : {i // i ∈ S1} ≃ Fin 1 :=
    { toFun := fun _ => 0, invFun := fun _ => ⟨1, by decide⟩,
      left_inv := fun ⟨i, hi⟩ => by fin_cases i <;> first | rfl | exact absurd hi (by decide),
      right_inv := fun k => (Fin.eq_zero k).symm }
  let e2 : {j // j ∈ T1} ≃ Fin 1 :=
    { toFun := fun _ => 0, invFun := fun _ => ⟨0, by decide⟩,
      left_inv := fun ⟨j, hj⟩ => by fin_cases j <;> first | rfl | exact absurd hj (by decide),
      right_inv := fun k => (Fin.eq_zero k).symm }
  let e3 : {i // i ∈ S2} ≃ Fin 1 :=
    { toFun := fun _ => 0, invFun := fun _ => ⟨0, by decide⟩,
      left_inv := fun ⟨i, hi⟩ => by fin_cases i <;> first | rfl | exact absurd hi (by decide),
      right_inv := fun k => (Fin.eq_zero k).symm }
  let e4 : {j // j ∈ T2} ≃ Fin 1 :=
    { toFun := fun _ => 0, invFun := fun _ => ⟨1, by decide⟩,
      left_inv := fun ⟨j, hj⟩ => by fin_cases j <;> first | rfl | exact absurd hj (by decide),
      right_inv := fun k => (Fin.eq_zero k).symm }
  have hm1 : (M.submatrix (fun i : {i // i ∈ S1} => i.val)
      (fun j : {j // j ∈ T1} => j.val)).rank = 1 := by
    rw [← Matrix.rank_reindex e1 e2]
    have hre : Matrix.reindex e1 e2
        (M.submatrix (fun i : {i // i ∈ S1} => i.val) (fun j : {j // j ∈ T1} => j.val)) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      decide
    rw [hre, Matrix.rank_one, Fintype.card_fin]
  have hm2 : (M.submatrix (fun i : {i // i ∈ S2} => i.val)
      (fun j : {j // j ∈ T2} => j.val)).rank = 1 := by
    rw [← Matrix.rank_reindex e3 e4]
    have hre : Matrix.reindex e3 e4
        (M.submatrix (fun i : {i // i ∈ S2} => i.val) (fun j : {j // j ∈ T2} => j.val)) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      decide
    rw [hre, Matrix.rank_one, Fintype.card_fin]
  dsimp only [S1, T1, S2, T2] at hm1 hm2
  omega

/-! ### Plotkin–Centroid branch-width witness -/

example : 3 ≤ matroidBranchWidth extendedHamming84 := by
  have hwt : ∀ x : Fin 4 → ZMod 2,
      x ≠ 0 → 4 ≤ hammingNorm x + hammingNorm (extendedHamming84.mulVec x) := by
    decide
  have hg : (4 : ℕ∞) ≤ matroidGirth extendedHamming84 := by
    rw [le_matroidGirth_iff]
    intro x hx
    rw [hammingWeight_eq_hammingNorm, hammingWeight_eq_hammingNorm]
    exact Nat.cast_le.mpr (hwt x hx)
  have hsym : extendedHamming84.transpose = extendedHamming84 := by
    ext i j
    simp only [Matrix.transpose_apply, extendedHamming84, Matrix.of_apply, eq_comm]
  have hgs : (4 : ℕ∞) ≤ matroidCogirth extendedHamming84 := by
    simpa only [matroidCogirth, hsym] using hg
  have hmin4 : (4 : ℕ∞) ≤ min (matroidGirth extendedHamming84) (matroidCogirth extendedHamming84) :=
    le_min hg hgs
  have hbound := plotkin_centroid_branchwidth_bound (m := 4) (n := 4) (by omega) extendedHamming84
    (le_trans (by norm_num) hmin4)
  dsimp only at hbound
  have hfin : min (matroidGirth extendedHamming84) (matroidCogirth extendedHamming84) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (min_le_left _ _)
  have h4 :
      4 ≤ (min (matroidGirth extendedHamming84) (matroidCogirth extendedHamming84)).toNat := by
    rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hfin]
    exact hmin4
  omega

end CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB
