/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.ImpulseCertificate
public import CslibFrontier.Foundations.Analysis.ODE.TransferFunction

/-!
# Series R–L and R–L–C branches driven by their terminal voltage

A one-port branch between a driven node and ground, with input the node voltage `u` and output
the branch current taken from the ground side, `y = -i` (the sign of the current of a voltage
source `V` that drives the node, read in the direction of its element law). As rational models
(`Cslib.LinearAlgebra.RatLTI`):

* `Cslib.Electrical.seriesRL R L`: a resistor `R` in series with an inductor `L`, with state the
  inductor current, `L i' = u - R i`;
* `Cslib.Electrical.seriesRLC R L C`: a resistor, an inductor and a capacitor in series (for
  example a decoupling capacitor with its ESR and ESL), with states the capacitor voltage `v`
  and the inductor current `i`, `C v' = i` and `L i' = u - R i - v`.

These are the blocks of the realizations that `Cslib.Electrical.Text` computes for parallel
branches at a driven node (the test module `CslibFrontierTests.AM62PxPDN` checks this for a
power-delivery network). Their transfer functions are minus the branch admittances,
`-1 / (R + L s)` and `-C s / (L C s² + R C s + 1)`, which is
`-1 / (R + L s + 1 / (C s))` for `s ≠ 0` (`seriesRL_transferFunction`,
`seriesRLC_transferFunction`), away from the branch poles (`L s + R ≠ 0` and
`L C s² + R C s + 1 ≠ 0`).

**Identical branches in parallel.** `k` equal R–L–C branches in parallel have the admittance of
one branch with `R / k`, `L / k` and `k C`, since `(L / k) (k C) = L C` and `(R / k) (k C) = R C`
(`nsmul_seriesRLC_transferFunction`). This is the lumping step of a decoupling network with
repeated capacitors.

## Main results

* `Cslib.Electrical.isUnit_sub_seriesRL_A_iff`, `Cslib.Electrical.isUnit_sub_seriesRLC_A_iff`.
* `Cslib.Electrical.seriesRL_transferFunction`, `Cslib.Electrical.seriesRLC_transferFunction`.
* `Cslib.Electrical.nsmul_seriesRLC_transferFunction`.
-/

public section

open Matrix Cslib.LinearAlgebra

namespace Cslib.Electrical

/-- The **series R–L branch** driven by its terminal voltage: state the inductor current `i`,
`L i' = u - R i`, output `-i`. -/
@[expose] def seriesRL (R L : ℚ) : RatLTI 1 1 1 where
  A := [[-R / L]]
  B := [[1 / L]]
  C := [[-1]]
  D := []

/-- The **series R–L–C branch** driven by its terminal voltage: states the capacitor voltage `v`
and the inductor current `i`, `C v' = i` and `L i' = u - R i - v`, output `-i`. -/
@[expose] def seriesRLC (R L C : ℚ) : RatLTI 2 1 1 where
  A := [[0, 1 / C], [-1 / L, -R / L]]
  B := [[0], [1 / L]]
  C := [[0, -1]]
  D := []

/-- The resolvent `s I - A` of `seriesRL R L` is invertible iff `L s + R ≠ 0` (for `L ≠ 0`). -/
theorem isUnit_sub_seriesRL_A_iff (R L : ℚ) (hL : L ≠ 0) (s : ℂ) :
    IsUnit (s • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
        (seriesRL R L).toSystem.A.map (algebraMap ℝ ℂ)) ↔
      (L : ℂ) * s + R ≠ 0 := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hdet : (s • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
      (seriesRL R L).toSystem.A.map (algebraMap ℝ ℂ)).det = s - -(R : ℂ) / L := by
    simp [RatLTI.toSystem, seriesRL]
  have hfrac : s - -(R : ℂ) / L = ((L : ℂ) * s + R) / L := by
    field_simp
    ring
  rw [hdet, hfrac, div_ne_zero_iff]
  simp [hL']

/-- The resolvent `s I - A` of `seriesRLC R L C` is invertible iff `L C s² + R C s + 1 ≠ 0`
(for `L ≠ 0` and `C ≠ 0`). -/
theorem isUnit_sub_seriesRLC_A_iff (R L C : ℚ) (hL : L ≠ 0) (hC : C ≠ 0) (s : ℂ) :
    IsUnit (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (seriesRLC R L C).toSystem.A.map (algebraMap ℝ ℂ)) ↔
      (L : ℂ) * C * s ^ 2 + R * C * s + 1 ≠ 0 := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  have hC' : (C : ℂ) ≠ 0 := by exact_mod_cast hC
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hdet : (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (seriesRLC R L C).toSystem.A.map (algebraMap ℝ ℂ)).det =
      s * (s - -(R : ℂ) / L) - (C : ℂ)⁻¹ * (-1 / L) := by
    simp [Matrix.det_fin_two, RatLTI.toSystem, seriesRLC]
  have hfrac : s * (s - -(R : ℂ) / L) - (C : ℂ)⁻¹ * (-1 / L) =
      ((L : ℂ) * C * s ^ 2 + R * C * s + 1) / (L * C) := by
    field_simp
    ring
  rw [hdet, hfrac, div_ne_zero_iff]
  simp [hL', hC']

/-- **The series R–L branch has admittance `1 / (R + L s)`**: its transfer function is
`-1 / (L s + R)` wherever `L s + R ≠ 0` (off the branch pole). -/
theorem seriesRL_transferFunction (R L : ℚ) (hL : L ≠ 0) {s : ℂ} (h : (L : ℂ) * s + R ≠ 0) :
    (seriesRL R L).toSystem.transferFunction s 0 0 = -1 / (L * s + R) := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  rw [show (seriesRL R L).toSystem.transferFunction s 0 0 = -((s - -(R : ℂ) / L)⁻¹ * (L : ℂ)⁻¹) by
    simp [LTISystem.transferFunction, RatLTI.toSystem, seriesRL, Matrix.mul_apply]]
  have hfrac : s - -(R : ℂ) / L = ((L : ℂ) * s + R) / L := by
    field_simp
    ring
  rw [hfrac, eq_div_iff h]
  field_simp

/-- **The series R–L–C branch has admittance `C s / (L C s² + R C s + 1)`**, that is
`1 / (R + L s + 1 / (C s))` for `s ≠ 0`: its transfer function is minus that wherever
`L C s² + R C s + 1 ≠ 0` (off the branch poles). -/
theorem seriesRLC_transferFunction (R L C : ℚ) (hL : L ≠ 0) (hC : C ≠ 0) {s : ℂ}
    (h : (L : ℂ) * C * s ^ 2 + R * C * s + 1 ≠ 0) :
    (seriesRLC R L C).toSystem.transferFunction s 0 0 =
      -(C * s) / (L * C * s ^ 2 + R * C * s + 1) := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  have hC' : (C : ℂ) ≠ 0 := by exact_mod_cast hC
  rw [show (seriesRLC R L C).toSystem.transferFunction s 0 0 =
      -((s * (s - -(R : ℂ) / L) - (C : ℂ)⁻¹ * (-1 / L))⁻¹ * s * (L : ℂ)⁻¹) by
    simp [LTISystem.transferFunction, RatLTI.toSystem, seriesRLC, Matrix.inv_def,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.adjugate_fin_two]]
  have hfrac : s * (s - -(R : ℂ) / L) - (C : ℂ)⁻¹ * (-1 / L) =
      ((L : ℂ) * C * s ^ 2 + R * C * s + 1) / (L * C) := by
    field_simp
    ring
  rw [hfrac, inv_div, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff h, neg_mul,
    div_mul_cancel₀ _ h]
  field_simp

/-- **`k` identical R–L–C branches in parallel are one branch with `R / k`, `L / k` and `k C`**:
`k • H(R, L, C) = H(R / k, L / k, k C)` for the transfer functions, wherever
`L C s² + R C s + 1 ≠ 0` (off the branch poles). -/
theorem nsmul_seriesRLC_transferFunction {k : ℕ} (hk : k ≠ 0) (R L C : ℚ) (hL : L ≠ 0)
    (hC : C ≠ 0) {s : ℂ} (h : (L : ℂ) * C * s ^ 2 + R * C * s + 1 ≠ 0) :
    k • (seriesRLC R L C).toSystem.transferFunction s =
      (seriesRLC (R / k) (L / k) (k * C)).toSystem.transferFunction s := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  have hk'' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hLC : (L : ℂ) / k * (k * C) = L * C := by field_simp
  have hRC : (R : ℂ) / k * (k * C) = R * C := by field_simp
  have h' : (((L / k : ℚ) : ℂ) * ((k * C : ℚ) : ℂ) * s ^ 2 +
      ((R / k : ℚ) : ℂ) * ((k * C : ℚ) : ℂ) * s + 1) ≠ 0 := by
    push_cast
    rwa [hLC, hRC]
  ext i j
  rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, Matrix.smul_apply,
    seriesRLC_transferFunction R L C hL hC h,
    seriesRLC_transferFunction _ _ _ (div_ne_zero hL hk') (mul_ne_zero hk' hC) h', nsmul_eq_mul]
  push_cast
  rw [hLC, hRC]
  ring

end Cslib.Electrical
