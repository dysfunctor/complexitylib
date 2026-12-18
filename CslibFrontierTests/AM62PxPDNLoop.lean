/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

-- `AM62PxPDN` has no public section: this reads its private text, certificate and model
-- (`pdnText`, `pdnParsed`, `pdnCert`, `pdnLTI`, `pdnGroups`, `pdn_realization`, `pdn_groupCheck`,
-- `pdnLTI_isExponentiallyStable`, `impedance`, `band₁`–`band₃`, `mem_band₁`–`mem_band₃`).
import all CslibFrontierTests.AM62PxPDN
import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.IntervalSign
import CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate

/-! # The AM62Px PDN target for every loop inductance up to `1.5 nH`

Part of the pilot #9376, after `CslibFrontierTests.AM62PxPDN`: the `VDD_CORE` power-delivery
network of TI's AM62Px with the baseline decoupling of SPRAC76H Table 7-9 (p. 37), whose notes 2
and 8 bound the loop inductance of each decoupling capacitor, excluding its own ESL, by `1.5 nH`.
`CslibFrontierTests.AM62PxPDN` certifies the banded target `|Z| ≤ 12 / 20 / 40 mΩ` with the loop
inductance at that maximum. Here it is certified for **every real loop inductance in
`[0, 1.5 nH]`**, a fixed but unknown parameter of the board:

* `loopImpedance_le`: one loop inductance `ℓ g` per group of parts of one value (the `0.1`, `1`,
  `2.2` and `10 µF` parts), the four ranging independently over `[0, 1.5 nH]`.

The other branch values are those of `CslibFrontierTests.AM62PxPDN` (assumptions stated there).
Within a group all parts have the same loop inductance here. A part-by-part range (24 independent
parameters) is not stated; the per-group certificate would give it, since a bound `h` on the
projection of `m` equal parts at every `l ∈ [0, 1.5 nH]` is a bound `h / m` per part, but that
extension is not formalized.

## The model

The network is the parallel connection, at the load, of the VRM and static path (a series R–L,
`5 mΩ` and `2.3 nH`) and, per group, `m` series R–L–C parts with ESR `R`, inductance `L + ℓ`
(intrinsic ESL `L` plus loop inductance `ℓ`) and capacitance `C`. Its admittance at `s = 2π f i`
is (`admittance`)

  `Y = 1 / (L_VRM s + R_VRM) + Σ_g m_g C_g s / ((L_g + ℓ_g) C_g s² + R_g C_g s + 1)`,

and the impedance is `Z = 1 / Y` (`loopImpedance`). These are the branch admittances of the
library models `Cslib.Electrical.seriesRL` and `Cslib.Electrical.seriesRLC`
(`Cslib.Electrical.seriesRLC_transferFunction`). At `ℓ = 1.5 nH` the model is the port impedance
of the checked realization of the netlist text `pdnText` (`loopImpedance_nominal`, through the
parallel sum of `CslibFrontierTests.AM62PxPDN`), so the theorems below extend the certified
nominal point to the whole range.

## The certificate (`rangeCheck`)

The admittance is a sum of branches, and each loop inductance enters one branch only. A
projection keeps that separation: for a rational `c = c_r + c_i i` with `|c| ≤ 1`,
`|Y| ≥ c_r Re Y + c_i Im Y`, and the right side is the sum of the same projection of each branch.
A certificate splits the band into pieces `[ω₁, ω₂]` (`Piece`) and gives, per piece, the
direction `c` and a lower bound `h_b` of the projection of each branch `b` over the piece and
over every loop inductance of its group in `[0, 1.5 nH]`, with `Σ_b h_b ≥ 1 / γ`. Then
`|Y| ≥ 1 / γ`, so `|Z| ≤ γ`, on the piece, for every assignment of the four loop inductances.

Clearing the denominator `|z|²` of a branch, its bound is a polynomial `f (ω, ℓ) ≥ 0` of degree
`4` in `ω` and `2` in `ℓ` (`vrmPoly`, `grpPoly`). In `ℓ` it is checked through its three Bernstein
coefficients on `[0, ℓ_max]` (`grpPoly` at the ends and `grpMid`), each a polynomial in `ω`
checked nonnegative on the piece by a Sturm count (`Cslib.RealRoot.nonnegOn`). The soundness
theorem is `norm_inv_admittance_le`; the certificates `band1Pieces`, `band2Pieces`,
`band3Pieces` (`13`, `7` and `1` pieces) were computed by an untrusted script, which picks each
direction and bound from a sampled scan.

**Why this route.** The band checks of `CslibFrontierTests.AM62PxPDN` (`RatLTI.gainGe`) take a
rational model, so they certify one value of `ℓ` at a time, and sampling `ℓ` proves nothing
between the samples. Clearing all denominators at once instead gives one polynomial in `ω²` and
the four loop inductances, with `3⁴ = 81` coefficient polynomials of degree `9` to check; the
projection keeps the parameters apart, one branch and one parameter at a time.

## What is certified

The bounds are the targets themselves, `12`, `20` and `40 mΩ`, on the widened bands `band₁`,
`band₂`, `band₃` of `CslibFrontierTests.AM62PxPDN`. An untrusted floating-point scan of the same
model puts the worst case over the box at about `11.5 mΩ` (first band, all `ℓ_g = 0`), `16.5 mΩ`
(second band, `ℓ_0 = 0` and the other groups at `1.5 nH`) and `26.2 mΩ` (third band, all at
`1.5 nH`).

## Kernel cost (`decide +kernel`, one thread)

The range checks take about `11 s` (`loop_band1`, `13` pieces), `6 s` (`loop_band2`, `7` pieces)
and `0.7 s` (`loop_band3`, one piece); the file takes about `25 s` in all.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.AM62PxPDNLoop

open Polynomial Real Cslib.LinearAlgebra Cslib.RealRoot Cslib.Electrical Cslib.Electrical.Text
open CslibFrontierTests.AM62PxPDN

/-! ### Parallel R–L–C groups with ranged loop inductances -/

/-- A **group of `m` identical series R–L–C parts** at the port, each with resistance `R`,
intrinsic inductance `L` and capacitance `C`; the loop inductance of the parts, added to `L`, is
the parameter number `v`. -/
structure LoopGroup where
  /-- The number of parts. -/
  m : ℕ
  /-- The resistance (ESR) of a part. -/
  R : ℚ
  /-- The intrinsic inductance (ESL) of a part. -/
  L : ℚ
  /-- The capacitance of a part. -/
  C : ℚ
  /-- The index of the loop inductance of the group. -/
  v : ℕ

/-- The **admittance** at `s` of a series R–L branch (`RV`, `LV`) in parallel with groups of
series R–L–C parts whose inductance is `L + ℓ v`:
`1 / (LV s + RV) + Σ_g m C s / ((L + ℓ v) C s² + R C s + 1)`. -/
noncomputable def admittance (RV LV : ℚ) (gs : List LoopGroup) (ℓ : ℕ → ℝ) (s : ℂ) : ℂ :=
  1 / (LV * s + RV) + (gs.map fun g =>
    (g.m : ℂ) * (g.C * s / ((g.L + ℓ g.v) * g.C * s ^ 2 + g.R * g.C * s + 1))).sum


/-! ### Projections -/

/-- The projection `c_r Re z + c_i Im z` of `z` on the direction `c = c_r + c_i i`. -/
private noncomputable def proj (cr ci : ℚ) (z : ℂ) : ℝ := cr * z.re + ci * z.im

private theorem proj_add (cr ci : ℚ) (z w : ℂ) :
    proj cr ci (z + w) = proj cr ci z + proj cr ci w := by
  simp only [proj, Complex.add_re, Complex.add_im]
  ring

/-- A projection on a direction of length at most `1` is at most the modulus. -/
private theorem proj_le_norm {cr ci : ℚ} (hc : cr * cr + ci * ci ≤ 1) (z : ℂ) :
    proj cr ci z ≤ ‖z‖ := by
  have hc' : (cr : ℝ) * cr + ci * ci ≤ 1 := by exact_mod_cast hc
  have h1 : proj cr ci z ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, proj]
    have := mul_le_mul_of_nonneg_right hc' (add_nonneg (mul_self_nonneg z.re)
      (mul_self_nonneg z.im))
    nlinarith [sq_nonneg ((cr : ℝ) * z.im - ci * z.re)]
  nlinarith [norm_nonneg z]

/-- The projection of `1 / (a + b i)`. -/
private theorem proj_inv (cr ci : ℚ) (a b : ℝ) (hn : 0 < a ^ 2 + b ^ 2) :
    proj cr ci (1 / ((a : ℂ) + (b : ℂ) * Complex.I)) = (cr * a - ci * b) / (a ^ 2 + b ^ 2) := by
  simp only [proj, Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, mul_zero, zero_mul, mul_one,
    sub_zero, add_zero, zero_add, one_mul]
  have h1 : a * a + b * b ≠ 0 := by nlinarith
  have h2 : a ^ 2 + b ^ 2 ≠ 0 := hn.ne'
  field_simp
  ring

/-- The projection of `x i / (a + b i)`. -/
private theorem proj_div (cr ci : ℚ) (x a b : ℝ) (hn : 0 < a ^ 2 + b ^ 2) :
    proj cr ci ((x : ℂ) * Complex.I / ((a : ℂ) + (b : ℂ) * Complex.I)) =
      (cr * x * b + ci * x * a) / (a ^ 2 + b ^ 2) := by
  simp only [proj, Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add]
  have h1 : a * a + b * b ≠ 0 := by nlinarith
  have h2 : a ^ 2 + b ^ 2 ≠ 0 := hn.ne'
  field_simp
  ring

/-! ### The branch bounds -/

/-- The bound `h` on the projection of the R–L branch `1 / (LV s + RV)` at `s = i ω`, with the
denominator `RV² + LV² ω²` cleared: `c_r RV - c_i LV ω - h (RV² + LV² ω²)`, in `ω`. -/
def vrmPoly (RV LV cr ci h : ℚ) : List ℚ := [cr * RV - h * (RV * RV), -(ci * LV), -(h * (LV * LV))]

/-- The bound `h` on the projection of a group's branch `m C s / ((L + l) C s² + R C s + 1)` at
`s = i ω`, with `|z|²` cleared:
`m C (c_r R C ω² + c_i ω (1 - K ω²)) - h ((1 - K ω²)² + (R C ω)²)` with `K = (L + l) C`, in `ω`. -/
def grpPoly (g : LoopGroup) (cr ci h l : ℚ) : List ℚ :=
  [-h, g.m * g.C * ci, g.m * g.C * cr * (g.R * g.C) - h * (g.R * g.C * (g.R * g.C) -
    2 * ((g.L + l) * g.C)), -(g.m * g.C * ci * ((g.L + l) * g.C)),
    -(h * ((g.L + l) * g.C * ((g.L + l) * g.C)))]

/-- The middle Bernstein coefficient of `grpPoly` on `l ∈ [0, lmax]`: its value at `0` plus
`lmax / 2` times its derivative in `l` at `0`. -/
def grpMid (g : LoopGroup) (cr ci h lmax : ℚ) : List ℚ :=
  [-h, g.m * g.C * ci, g.m * g.C * cr * (g.R * g.C) - h * (g.R * g.C * (g.R * g.C) -
    2 * (g.L * g.C)) + lmax / 2 * (2 * h * g.C),
    -(g.m * g.C * ci * (g.L * g.C)) - lmax / 2 * (g.m * g.C * ci * g.C),
    -(h * (g.L * g.C * (g.L * g.C))) - lmax / 2 * (2 * h * (g.L * g.C) * g.C)]

private theorem aeval_list5 (c0 c1 c2 c3 c4 : ℚ) (x : ℝ) :
    aeval x (ofCoeffList [c0, c1, c2, c3, c4]) =
      c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 := by
  simp only [ofCoeffList_cons, ofCoeffList_nil, map_add, map_mul, aeval_C, aeval_X, mul_zero,
    add_zero, eq_ratCast]
  ring

private theorem aeval_list3 (c0 c1 c2 : ℚ) (x : ℝ) :
    aeval x (ofCoeffList [c0, c1, c2]) = c0 + c1 * x + c2 * x ^ 2 := by
  simp only [ofCoeffList_cons, ofCoeffList_nil, map_add, map_mul, aeval_C, aeval_X, mul_zero,
    add_zero, eq_ratCast]
  ring

private theorem nonneg_of_nonnegOn {cs : List ℚ} {lo hi : ℚ} (h : nonnegOn cs lo (some hi) = true)
    {x : ℝ} (h₁ : (lo : ℝ) ≤ x) (h₂ : x ≤ hi) : 0 ≤ aeval x (ofCoeffList cs) := by
  have := eval_nonneg_of_nonnegOn h (x := x) ⟨h₁, fun b hb => by cases hb; exact h₂⟩
  rwa [eval_map_algebraMap] at this

/-- The R–L branch: if `vrmPoly` is nonnegative at `ω`, the projection is at least `h`. -/
private theorem le_proj_vrm {RV LV cr ci h : ℚ} (hRV : 0 < RV) {ω : ℝ}
    (hf : 0 ≤ aeval ω (ofCoeffList (vrmPoly RV LV cr ci h))) :
    (h : ℝ) ≤ proj cr ci (1 / ((LV : ℂ) * ((ω : ℂ) * Complex.I) + RV)) := by
  have hn : (0 : ℝ) < (RV : ℝ) ^ 2 + (LV * ω) ^ 2 := by
    have : (0 : ℝ) < RV := by exact_mod_cast hRV
    positivity
  rw [show (LV : ℂ) * ((ω : ℂ) * Complex.I) + RV = ((RV : ℝ) : ℂ) + ((LV * ω : ℝ) : ℂ) *
    Complex.I by push_cast; ring, proj_inv _ _ _ _ hn, le_div_iff₀ hn]
  rw [vrmPoly, aeval_list3] at hf
  push_cast at hf
  nlinarith

/-- A group's branch: if the three Bernstein coefficients are nonnegative at `ω ≥ 0`, the
projection is at least `h` for every `l ∈ [0, lmax]`. -/
private theorem le_proj_grp {g : LoopGroup} {cr ci h lmax : ℚ} (hR : 0 < g.R) (hC : 0 < g.C)
    (hl : 0 < lmax) {ω : ℝ} (hω : 0 ≤ ω)
    (h0 : 0 ≤ aeval ω (ofCoeffList (grpPoly g cr ci h 0)))
    (h1 : 0 ≤ aeval ω (ofCoeffList (grpMid g cr ci h lmax)))
    (h2 : 0 ≤ aeval ω (ofCoeffList (grpPoly g cr ci h lmax))) {l : ℝ} (hl₀ : 0 ≤ l)
    (hl₁ : l ≤ lmax) :
    (h : ℝ) ≤ proj cr ci ((g.m : ℂ) * (g.C * ((ω : ℂ) * Complex.I) /
      ((g.L + l) * g.C * ((ω : ℂ) * Complex.I) ^ 2 + g.R * g.C * ((ω : ℂ) * Complex.I) + 1))) := by
  set a : ℝ := 1 - (g.L + l) * g.C * ω ^ 2
  set b : ℝ := g.R * g.C * ω
  have hn : 0 < a ^ 2 + b ^ 2 := by
    rcases hω.lt_or_eq with hω | hω
    · have : (0 : ℝ) < g.R * g.C := by exact_mod_cast mul_pos hR hC
      have : 0 < b := mul_pos this hω
      positivity
    · simp [a, b, ← hω]
  rw [show (g.m : ℂ) * (g.C * ((ω : ℂ) * Complex.I) / ((g.L + l) * g.C * ((ω : ℂ) * Complex.I) ^ 2 +
      g.R * g.C * ((ω : ℂ) * Complex.I) + 1)) = ((g.m * g.C * ω : ℝ) : ℂ) * Complex.I /
      ((a : ℂ) + (b : ℂ) * Complex.I) by
    simp only [a, b]
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring, proj_div _ _ _ _ _ hn, le_div_iff₀ hn]
  -- The Bernstein coefficients of the cleared branch inequality on `l ∈ [0, lmax]`.
  set b0 : ℝ := aeval ω (ofCoeffList (grpPoly g cr ci h 0))
  set b1 : ℝ := aeval ω (ofCoeffList (grpMid g cr ci h lmax))
  set b2 : ℝ := aeval ω (ofCoeffList (grpPoly g cr ci h lmax))
  have hlm : (0 : ℝ) < lmax := by exact_mod_cast hl
  have key : (h * (a ^ 2 + b ^ 2) - (cr * (g.m * g.C * ω) * b + ci * (g.m * g.C * ω) * a)) *
      lmax ^ 2 = -((lmax - l) ^ 2 * b0 + 2 * l * (lmax - l) * b1 + l ^ 2 * b2) := by
    simp only [a, b, b0, b1, b2, grpPoly, grpMid, aeval_list5]
    push_cast
    ring
  have hB : 0 ≤ (lmax - l) ^ 2 * b0 + 2 * l * (lmax - l) * b1 + l ^ 2 * b2 := by
    have e : (0 : ℝ) ≤ 2 * l * (lmax - l) := by nlinarith
    exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) h0) (mul_nonneg e h1))
      (mul_nonneg (sq_nonneg _) h2)
  nlinarith [sq_pos_of_pos hlm]

/-! ### Pieces and the range check -/

/-- A **piece** of a certificate: the frequencies `[lo, hi]`, the direction `cr + ci i`, the
bound `hV` for the R–L branch and the bounds `hs` for the groups, in order. -/
structure Piece where
  /-- The lower end of the piece. -/
  lo : ℚ
  /-- The upper end of the piece. -/
  hi : ℚ
  /-- The real part of the direction. -/
  cr : ℚ
  /-- The imaginary part of the direction. -/
  ci : ℚ
  /-- The bound for the R–L branch. -/
  hV : ℚ
  /-- The bounds for the groups. -/
  hs : List ℚ

/-- The **check of a piece**: `|c| ≤ 1`, `hV + Σ hs ≥ 1 / γ`, and the branch polynomials are
nonnegative on the piece. -/
def pieceOK (RV LV lmax γ : ℚ) (gs : List LoopGroup) (P : Piece) : Bool :=
  decide (P.cr * P.cr + P.ci * P.ci ≤ 1) && decide (0 ≤ P.lo) &&
    decide (1 / γ ≤ P.hV + P.hs.sum) && decide (P.hs.length = gs.length) &&
    nonnegOn (vrmPoly RV LV P.cr P.ci P.hV) P.lo (some P.hi) &&
    (gs.zip P.hs).all fun gh =>
      nonnegOn (grpPoly gh.1 P.cr P.ci gh.2 0) P.lo (some P.hi) &&
        nonnegOn (grpMid gh.1 P.cr P.ci gh.2 lmax) P.lo (some P.hi) &&
        nonnegOn (grpPoly gh.1 P.cr P.ci gh.2 lmax) P.lo (some P.hi)

/-- **The range check.** For an R–L branch with `RV > 0`, groups with `R, C > 0`, loop
inductances in `[0, lmax]` and `γ > 0`: the pieces cover `[lo, hi]` and each passes `pieceOK`. -/
def rangeCheck (RV LV lmax γ : ℚ) (gs : List LoopGroup) (lo hi : ℚ) (ps : List Piece) : Bool :=
  decide (0 < RV) && decide (0 < lmax) && decide (0 < γ) &&
    gs.all (fun g => decide (0 < g.R) && decide (0 < g.C)) &&
    piecesCover Piece.lo Piece.hi ps lo hi &&
    ps.all (pieceOK RV LV lmax γ gs)

private theorem le_proj_sum {cr ci lmax : ℚ} {ℓ : ℕ → ℝ} {ω : ℝ} (hω : 0 ≤ ω) :
    ∀ (gs : List LoopGroup) (hs : List ℚ), hs.length = gs.length →
      (∀ g ∈ gs, 0 < g.R ∧ 0 < g.C ∧ 0 ≤ ℓ g.v ∧ ℓ g.v ≤ lmax) → 0 < lmax →
      (∀ gh ∈ gs.zip hs, 0 ≤ aeval ω (ofCoeffList (grpPoly gh.1 cr ci gh.2 0)) ∧
        0 ≤ aeval ω (ofCoeffList (grpMid gh.1 cr ci gh.2 lmax)) ∧
        0 ≤ aeval ω (ofCoeffList (grpPoly gh.1 cr ci gh.2 lmax))) →
      ((hs.sum : ℚ) : ℝ) ≤ proj cr ci ((gs.map fun g => (g.m : ℂ) * (g.C * ((ω : ℂ) * Complex.I) /
        ((g.L + ℓ g.v) * g.C * ((ω : ℂ) * Complex.I) ^ 2 + g.R * g.C * ((ω : ℂ) * Complex.I) +
          1))).sum)
  | [], [], _, _, _, _ => by simp [proj]
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | g :: gs, h :: hs, hlen, hg, hl, hp => by
    simp only [List.length_cons, add_left_inj] at hlen
    obtain ⟨hR, hC, hl₀, hl₁⟩ := hg g List.mem_cons_self
    obtain ⟨h0, h1, h2⟩ := hp (g, h) List.mem_cons_self
    have ih := le_proj_sum hω gs hs hlen (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) hl
      fun gh hgh => hp gh (List.mem_cons_of_mem _ hgh)
    simp only [List.map_cons, List.sum_cons, proj_add, Rat.cast_add]
    exact add_le_add (le_proj_grp hR hC hl hω h0 h1 h2 hl₀ hl₁) ih

/-- **Soundness of the range check.** If `rangeCheck` accepts, then for every assignment `ℓ` of
the loop inductances in `[0, lmax]` and every `ω ∈ [lo, hi]`, the impedance `1 / Y (iω)` of the
network satisfies `‖1 / Y (iω)‖ ≤ γ`. -/
theorem norm_inv_admittance_le {RV LV lmax γ lo hi : ℚ} {gs : List LoopGroup} {ps : List Piece}
    (h : rangeCheck RV LV lmax γ gs lo hi ps = true) {ℓ : ℕ → ℝ}
    (hℓ : ∀ g ∈ gs, 0 ≤ ℓ g.v ∧ ℓ g.v ≤ lmax) {ω : ℝ} (h₁ : (lo : ℝ) ≤ ω) (h₂ : ω ≤ hi) :
    ‖(admittance RV LV gs ℓ ((ω : ℂ) * Complex.I))⁻¹‖ ≤ γ := by
  simp only [rangeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hRV, hl⟩, hγ⟩, hgs⟩, hcov⟩, hps⟩ := h
  obtain ⟨P, hP, hPω⟩ := exists_mem_of_piecesCover hcov h₁ h₂
  have hP' := hps P hP
  unfold pieceOK at hP'
  simp only [Bool.and_eq_true, List.all_eq_true] at hP'
  obtain ⟨⟨⟨⟨⟨hc, hlo⟩, hsum⟩, hlen⟩, hV⟩, hG⟩ := hP'
  replace hc := of_decide_eq_true hc
  replace hlo := of_decide_eq_true hlo
  replace hsum := of_decide_eq_true hsum
  replace hlen := of_decide_eq_true hlen
  have hω : 0 ≤ ω := le_trans (by exact_mod_cast hlo) hPω.1
  have hV' := le_proj_vrm hRV (nonneg_of_nonnegOn hV hPω.1 hPω.2)
  have hG' := le_proj_sum (cr := P.cr) (ci := P.ci) (ℓ := ℓ) hω gs P.hs hlen
    (fun g hg => ⟨(hgs g hg).1, (hgs g hg).2, hℓ g hg⟩) hl
    (fun gh hgh => by
      obtain ⟨⟨e0, e1⟩, e2⟩ := hG gh hgh
      exact ⟨nonneg_of_nonnegOn e0 hPω.1 hPω.2, nonneg_of_nonnegOn e1 hPω.1 hPω.2,
        nonneg_of_nonnegOn e2 hPω.1 hPω.2⟩)
  have hY : (1 / γ : ℝ) ≤ ‖admittance RV LV gs ℓ ((ω : ℂ) * Complex.I)‖ := by
    refine le_trans ?_ (proj_le_norm hc _)
    rw [admittance, proj_add]
    have : ((1 / γ : ℚ) : ℝ) ≤ P.hV + P.hs.sum := by exact_mod_cast hsum
    push_cast at this hG'
    linarith
  have hγ' : (0 : ℝ) < γ := by exact_mod_cast hγ
  rw [norm_inv]
  calc ‖admittance RV LV gs ℓ ((ω : ℂ) * Complex.I)‖⁻¹ ≤ (1 / γ : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) hY
    _ = γ := by rw [one_div, inv_inv]

/-! ### The AM62Px `VDD_CORE` network -/

/-- The four capacitor groups of the Table 7-9 baseline, with the per-part values of
`CslibFrontierTests.AM62PxPDN` and the intrinsic ESL only: `5 × 0.1 µF` (`40 mΩ`, `0.5 nH`,
`0.09 µF`), `16 × 1 µF` (`20 mΩ`, `0.6 nH`, `0.9 µF`), `1 × 2.2 µF` (`15 mΩ`, `0.8 nH`,
`1.98 µF`) and `2 × 10 µF` (`10 mΩ`, `1 nH`, `9 µF`); the loop inductance of group `g` is
parameter `g`. -/
def capGroups : List LoopGroup :=
  [⟨5, 1 / 25, 1 / 2000000000, 9 / 100000000, 0⟩, ⟨16, 1 / 50, 3 / 5000000000, 9 / 10000000, 1⟩,
    ⟨1, 3 / 200, 1 / 1250000000, 99 / 50000000, 2⟩, ⟨2, 1 / 100, 1 / 1000000000, 9 / 1000000, 3⟩]

/-- The **port impedance** at `f` hertz of the AM62Px `VDD_CORE` network with loop inductance
`ℓ g` (in henries) on every part of group `g` of `capGroups`: `1 / Y (2π f i)` for the
`admittance` of the VRM and static path (`5 mΩ`, `2.3 nH`) in parallel with the four groups. -/
noncomputable def loopImpedance (ℓ : ℕ → ℝ) (f : ℝ) : ℂ :=
  (admittance (1 / 200) (23 / 10000000000) capGroups ℓ (((2 * π * f : ℝ) : ℂ) * Complex.I))⁻¹

/-- **At `ℓ = 1.5 nH` the model is the checked netlist**: for every `ℓ` equal to `1.5 nH` on the
four groups, `loopImpedance` is the port impedance of the checked realization of `pdnText`. -/
theorem loopImpedance_nominal {ℓ : ℕ → ℝ} (hℓ : ∀ g < 4, ℓ g = 3 / 2000000000) (f : ℝ) :
    impedance (pdnParsed.netlist.sparseRealization pdnCert.dec pdnCert.real pdnParsed.probes) f =
      loopImpedance ℓ f := by
  have hD0 : pdnLTI.toSystem.D = 0 := by
    simp [RatLTI.toSystem, ofLists_eq_zero_of_allZero (show allZero pdnLTI.D = true by
      decide +kernel)]
  rw [pdn_realization]
  unfold impedance loopImpedance
  change -((pdnLTI.toSystem : LTISystem (Fin 49) (Fin 1) (Fin 1)).transferFunction
    (((2 * π * f : ℝ) : ℂ) * Complex.I) 0 0)⁻¹ = _
  have hunit := isUnit_of_isExponentiallyStable pdnLTI_isExponentiallyStable (2 * π * f)
  have hg (i : Fin pdnGroups.length) (hne : pdnGroups[i].parts ≠ []) :=
    pdnLTI.isUnit_model_of_groupCheck pdn_groupCheck hunit (List.getElem_mem i.isLt) hne
  have hp0 := (isUnit_sub_seriesRLC_A_iff _ _ _ (by norm_num) (by norm_num) _).1
    (hg ⟨0, by decide⟩ (by decide))
  have hp1 := (isUnit_sub_seriesRL_A_iff _ _ (by norm_num) _).1
    (hg ⟨1, by decide⟩ (by decide))
  have hp2 := (isUnit_sub_seriesRLC_A_iff _ _ _ (by norm_num) (by norm_num) _).1
    (hg ⟨2, by decide⟩ (by decide))
  have hp3 := (isUnit_sub_seriesRLC_A_iff _ _ _ (by norm_num) (by norm_num) _).1
    (hg ⟨3, by decide⟩ (by decide))
  have hp4 := (isUnit_sub_seriesRLC_A_iff _ _ _ (by norm_num) (by norm_num) _).1
    (hg ⟨4, by decide⟩ (by decide))
  rw [pdnLTI.transferFunction_eq_sum_groups pdn_groupCheck hunit]
  simp only [pdnGroups, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, Matrix.add_apply, Matrix.smul_apply, hD0,
    Matrix.map_apply, Matrix.zero_apply, map_zero, zero_add]
  rw [seriesRLC_transferFunction _ _ _ (by norm_num) (by norm_num) hp0,
    seriesRLC_transferFunction _ _ _ (by norm_num) (by norm_num) hp2,
    seriesRLC_transferFunction _ _ _ (by norm_num) (by norm_num) hp3,
    seriesRLC_transferFunction _ _ _ (by norm_num) (by norm_num) hp4,
    seriesRL_transferFunction _ _ (by norm_num) hp1]
  simp only [nsmul_eq_mul, admittance, capGroups, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil,
    hℓ 0 (by norm_num), hℓ 1 (by norm_num), hℓ 2 (by norm_num), hℓ 3 (by norm_num)]
  rw [neg_inv]
  congr 1
  push_cast
  ring


/-- `capGroups` has positive values, and its loop inductances are the parameters `0, …, 3`. -/
private theorem capGroups_v {ℓ : ℕ → ℝ} (hℓ : ∀ g < 4, 0 ≤ ℓ g ∧ ℓ g ≤ 3 / 2000000000) :
    ∀ g ∈ capGroups, 0 ≤ ℓ g.v ∧ ℓ g.v ≤ ((3 / 2000000000 : ℚ) : ℝ) := by
  intro g hg
  simp only [capGroups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simpa using hℓ _ (by norm_num)

/-- The certificate for `12 mΩ` on `band₁`. -/
def band1Pieces : List Piece :=
  [⟨0, 392700, 180 / 181, -19 / 181, 112370287 / 607074,
      [-11166748 / 997089, -205891 / 17545, -3510508 / 311943, -11321173 / 969707]⟩,
    ⟨392700, 1865325, 3869 / 4069, -1260 / 4069, 47971783 / 353207,
      [-1186725 / 259541, -5399069 / 457049, -4126105 / 782071, -7203877 / 780077]⟩,
    ⟨1865325, 5203275 / 2, 357 / 365, -76 / 365, 29274846 / 292765,
      [-963037 / 832626, -794527 / 112690, -104594 / 64917, -2167381 / 973671]⟩,
    ⟨5203275 / 2, 11879175 / 4, 1624 / 1625, -57 / 1625, 52174487 / 714375,
      [-23657 / 311508, 44828 / 111243, 20745 / 115811, 4845635 / 484146]⟩,
    ⟨11879175 / 4, 25230975 / 8, 920 / 929, 129 / 929, 40263481 / 792479,
      [37021 / 194001, 7795817 / 948435, 1202227 / 899435, 14685876 / 643441]⟩,
    ⟨25230975 / 8, 51934575 / 16, 357 / 365, 76 / 365, 17564669 / 426509,
      [172498 / 989459, 7878379 / 663144, 1666127 / 948036, 28775657 / 991443]⟩,
    ⟨51934575 / 16, 3337950, 1600 / 1649, 399 / 1649, 4297915 / 120961,
      [56365 / 238861, 7306914 / 526735, 1667454 / 814147, 2776957 / 85930]⟩,
    ⟨3337950, 54879825 / 16, 3869 / 4069, 1260 / 4069, 11787603 / 447790,
      [293557 / 943878, 14219656 / 811737, 1520411 / 600962, 30568809 / 814991]⟩,
    ⟨54879825 / 16, 28176225 / 8, 140 / 149, 51 / 149, 10959115 / 521831,
      [18856 / 62377, 17159419 / 875691, 760079 / 274685, 26533147 / 648921]⟩,
    ⟨28176225 / 8, 14824425 / 4, 2109 / 2309, 940 / 2309, 2844760 / 258321,
      [442679 / 992611, 5087713 / 216973, 2074463 / 622801, 18156393 / 393125]⟩,
    ⟨14824425 / 4, 8148525 / 2, 45 / 53, 28 / 53, -6521833 / 982177,
      [121507 / 237106, 27694686 / 895001, 3923851 / 926931, 18986695 / 337699]⟩,
    ⟨8148525 / 2, 4810575, 2263 / 3145, 2184 / 3145, -23276129 / 800274,
      [-63409 / 821154, 30202038 / 708115, 3478513 / 692251, 68549432 / 956435]⟩,
    ⟨4810575, 6283200, 65 / 97, 72 / 97, -36171274 / 971153,
      [-2388128 / 910519, 14793406 / 287215, 3570194 / 918589, 38431711 / 431386]⟩]

/-- The certificate for `20 mΩ` on `band₂`. -/
def band2Pieces : List Piece :=
  [⟨6283000, 46947877 / 4, 180 / 181, -19 / 181, 7405336 / 797617,
      [-275491 / 195825, -80467 / 488003, 54491 / 475742, 6945521 / 146116]⟩,
    ⟨46947877 / 4, 34381877 / 2, 45 / 53, 28 / 53, -3453530 / 169173,
      [-602710 / 145893, 100787873 / 852711, 14138503 / 922714, -10495305 / 449521]⟩,
    ⟨34381877 / 2, 28098877, 2109 / 2309, 940 / 2309, -14829859 / 746426,
      [-7518183 / 836999, 166186571 / 922111, -8124601 / 548495, -18836605 / 800992]⟩,
    ⟨28098877, 153762877 / 2, 45 / 53, -28 / 53, 930107 / 911533,
      [-2352502 / 187859, 49805353 / 746683, 455457 / 322004, 1598383 / 411044]⟩,
    ⟨153762877 / 2, 405090877 / 4, 105 / 137, -88 / 137, 2376784 / 941605,
      [-14698865 / 987567, 30862659 / 549899, 1917493 / 704093, 3208385 / 638331]⟩,
    ⟨405090877 / 4, 907746877 / 8, 2911 / 3361, -1680 / 3361, 928322 / 549661,
      [3223697 / 680952, 19019275 / 478897, 709353 / 383561, 1846003 / 533654]⟩,
    ⟨907746877 / 8, 125664000, 2911 / 3361, -1680 / 3361, 410567 / 868137,
      [15783960 / 817093, 25334181 / 743116, 526447 / 876447, 1975219 / 960525]⟩]

/-- The certificate for `40 mΩ` on `band₃`. -/
def band3Pieces : List Piece :=
  [⟨125660000, 314160000, 1281 / 2081, -1640 / 2081, 507313 / 992385,
      [1951226 / 305903, 13563437 / 711260, 73123 / 139261, 977470 / 677821]⟩]

/-- The range check for `12 mΩ` on `band₁`. -/
theorem loop_band1 : rangeCheck (1 / 200) (23 / 10000000000) (3 / 2000000000) (12 / 1000) capGroups
    0 6283200 band1Pieces = true := by
  decide +kernel

/-- The range check for `20 mΩ` on `band₂`. -/
theorem loop_band2 : rangeCheck (1 / 200) (23 / 10000000000) (3 / 2000000000) (20 / 1000) capGroups
    6283000 125664000 band2Pieces = true := by
  decide +kernel

/-- The range check for `40 mΩ` on `band₃`. -/
theorem loop_band3 : rangeCheck (1 / 200) (23 / 10000000000) (3 / 2000000000) (40 / 1000) capGroups
    125660000 314160000 band3Pieces = true := by
  decide +kernel

private theorem norm_loopImpedance_le {lo hi γ : ℚ} {ps : List Piece}
    (h : rangeCheck (1 / 200) (23 / 10000000000) (3 / 2000000000) γ capGroups lo hi ps = true)
    {ℓ : ℕ → ℝ} (hℓ : ∀ g < 4, 0 ≤ ℓ g ∧ ℓ g ≤ 3 / 2000000000) {f : ℝ} (hf : 0 ≤ f)
    {B : FreqBand} (hB : B = ⟨lo, some hi⟩) (hm : B.Mem (2 * π * f)) :
    ‖loopImpedance ℓ f‖ ≤ γ := by
  subst hB
  have hω : 0 ≤ 2 * π * f := by positivity
  obtain ⟨h₁, h₂⟩ := hm
  rw [abs_of_nonneg hω] at h₁ h₂
  exact norm_inv_admittance_le h (capGroups_v hℓ) h₁ (h₂ hi rfl)

/-- **The AM62Px baseline meets the banded target of Table 7-9 for every loop inductance in
`[0, 1.5 nH]`, independently per group**: `|Z| ≤ 12 mΩ` up to `1 MHz`, `20 mΩ` on `1–20 MHz` and
`40 mΩ` on `20–50 MHz`, for the loop inductances `ℓ 0, …, ℓ 3` of the `0.1`, `1`, `2.2` and
`10 µF` groups, each any real number in `[0, 1.5 nH]`. -/
theorem loopImpedance_le {ℓ : ℕ → ℝ} (hℓ : ∀ g < 4, 0 ≤ ℓ g ∧ ℓ g ≤ 3 / 2000000000) {f : ℝ}
    (hf : 0 ≤ f) :
    (f ≤ 10 ^ 6 → ‖loopImpedance ℓ f‖ ≤ 12 / 1000) ∧
      (10 ^ 6 ≤ f → f ≤ 2 * 10 ^ 7 → ‖loopImpedance ℓ f‖ ≤ 20 / 1000) ∧
      (2 * 10 ^ 7 ≤ f → f ≤ 5 * 10 ^ 7 → ‖loopImpedance ℓ f‖ ≤ 40 / 1000) := by
  refine ⟨fun h₁ => ?_, fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  · have := norm_loopImpedance_le loop_band1 hℓ hf rfl (mem_band₁ hf h₁)
    push_cast at this
    exact this
  · have := norm_loopImpedance_le loop_band2 hℓ hf rfl (mem_band₂ h₁ h₂)
    push_cast at this
    exact this
  · have := norm_loopImpedance_le loop_band3 hℓ hf rfl (mem_band₃ h₁ h₂)
    push_cast at this
    exact this

end CslibFrontierTests.AM62PxPDNLoop
