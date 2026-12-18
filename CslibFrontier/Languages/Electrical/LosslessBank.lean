/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.SeriesBranchBounds
import CslibFrontier.Tactic.LinarithCast

/-!
# Foster's reactance property for a parallel bank of lossless branches

A **lossless branch** is an inductor `L` or an inductor `L` in series with a capacitor `C`
(`Cslib.Electrical.LosslessBranch`), the lossless idealization (resistance `0`) of the branch
models of `CslibFrontier.Languages.Electrical.SeriesBranchBounds`. Its admittance on the imaginary
axis is `Y (i ω) = i B (ω)`, with the **susceptance** (`LosslessBranch.susceptance`)

  `B (ω) = -1 / (L ω)` (inductor), `B (ω) = C ω / (1 - L C ω²)` (series L–C)

(`LosslessBranch.inv_impedance_mul_I`). A parallel bank of such branches has the sum of the
susceptances (`Cslib.Electrical.bankSusceptance`), and its reactance is `X = -1 / B`.

**Foster's property for the bank.** Between consecutive poles of `B` (the inductor's pole at
`ω = 0` and the series resonances `ω² = 1 / (L C)`), each term, and so `B`, is continuous and
strictly increasing (`strictMonoOn_bankSusceptance`): for `0 < x < y` on one side of the
resonance,

  `B (y) - B (x) = C (y - x) (1 + L C x y) / ((1 - L C x²) (1 - L C y²)) > 0`.

Hence `B` has at most one zero between consecutive poles, and a sign change at two rational points
of such a gap gives exactly one zero, inside the bracket (`exists_antiresonance`): an
**anti-resonance**, a pole of the bank's reactance. The zeros of the reactance are the poles of
`B`. So poles and zeros of the reactance alternate along every gap with a certified bracket.
Above the highest resonance every term is negative and there is no anti-resonance
(`bankSusceptance_neg`).

The gaps are given by squared frequencies, `uLo < ω² < uHi` (`Cslib.Electrical.gapSet`), since
the resonances `ω² = 1 / (L C)` are rational while `ω` is in general not. `bracketOk` checks a
bracket by rational arithmetic, so a client closes it with `decide +kernel`.

This is Foster's reactance theorem for one family of LC one-ports, the parallel connections of
series L–C branches and inductors; the theorem for an arbitrary LC netlist is #9014 milestone 2.

## Main definitions

* `Cslib.Electrical.LosslessBranch`, `LosslessBranch.impedance`, `LosslessBranch.capNonzero`,
  `LosslessBranch.susceptance`,
  `LosslessBranch.susceptanceAt`, `LosslessBranch.gapOk`.
* `Cslib.Electrical.gapSet`, `Cslib.Electrical.bankSusceptance`,
  `Cslib.Electrical.bankSusceptanceAt`, `Cslib.Electrical.bracketOk`.

## Main results

* `Cslib.Electrical.LosslessBranch.inv_impedance_mul_I`: `Y (i ω) = i B (ω)`.
* `Cslib.Electrical.strictMonoOn_bankSusceptance`: Foster's monotonicity between poles.
* `Cslib.Electrical.exists_antiresonance`: a certified bracket holds exactly one anti-resonance
  of its gap.
* `Cslib.Electrical.bankSusceptance_neg`: no anti-resonance above the highest resonance.
-/

public section

open Complex Set

namespace Cslib.Electrical

/-- A **lossless branch** of a parallel bank: an inductor, or an inductor in series with a
capacitor. -/
inductive LosslessBranch
  /-- An inductor `L`. -/
  | inductor (L : ℚ)
  /-- An inductor `L` in series with a capacitor `C`. -/
  | seriesLC (L C : ℚ)
  deriving DecidableEq, Repr

/-- The open gap between consecutive squared poles: `ω > 0` with `uLo < ω² < uHi` (no upper
edge for `uHi = none`). -/
@[expose] def gapSet (uLo : ℚ) (uHi : Option ℚ) : Set ℝ :=
  {ω | 0 < ω ∧ (uLo : ℝ) < ω ^ 2 ∧ ∀ u ∈ uHi, ω ^ 2 < (u : ℝ)}

namespace LosslessBranch

/-- The impedance at `s`: `L s`, or `L s + 1 / (C s)`. -/
@[expose] noncomputable def impedance : LosslessBranch → ℂ → ℂ
  | inductor L, s => seriesRLImpedance 0 L s
  | seriesLC L C, s => seriesRLCImpedance 0 L C s

/-- The **susceptance** `B (ω)`, with `Y (i ω) = i B (ω)`: `-1 / (L ω)` for an inductor and
`C ω / (1 - L C ω²)` for a series L–C branch. -/
@[expose] noncomputable def susceptance : LosslessBranch → ℝ → ℝ
  | inductor L, ω => -1 / (L * ω)
  | seriesLC L C, ω => C * ω / (1 - L * C * ω ^ 2)

/-- The susceptance at a rational frequency, as a rational. -/
@[expose] def susceptanceAt : LosslessBranch → ℚ → ℚ
  | inductor L, ω => -1 / (L * ω)
  | seriesLC L C, ω => C * ω / (1 - L * C * ω ^ 2)

theorem susceptance_ratCast (b : LosslessBranch) (ω : ℚ) :
    b.susceptance ω = b.susceptanceAt ω := by
  cases b <;> simp [susceptance, susceptanceAt]

/-- The admittance of a nonzero purely reactive value `i X` is `i (-1 / X)`. -/
private theorem inv_mk_zero {X : ℝ} (hX : X ≠ 0) : (⟨0, X⟩ : ℂ)⁻¹ = ((-1 / X : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp [Complex.inv_re, Complex.inv_im, Complex.normSq_mk]
  field_simp

/-- The capacitance of a series L–C branch is nonzero (an inductor has none). -/
@[expose] def capNonzero : LosslessBranch → Bool
  | inductor _ => true
  | seriesLC _ C => C != 0

/-- **The admittance is `i B (ω)`**: `1 / Z (i ω) = B (ω) i` at every nonzero real `ω` where the
branch impedance is nonzero (away from its pole), for a branch with nonzero capacitance. -/
theorem inv_impedance_mul_I {b : LosslessBranch} (hb : b.capNonzero = true) {ω : ℝ} (hω : ω ≠ 0)
    (hZ : b.impedance (ω * I) ≠ 0) :
    (b.impedance (ω * I))⁻¹ = b.susceptance ω * I := by
  cases b with
  | inductor L =>
    rw [impedance, seriesRLImpedance_mul_I] at hZ ⊢
    have hLω : (L : ℝ) * ω ≠ 0 := fun h0 => hZ (Complex.ext rfl (by simpa using h0))
    rw [susceptance, inv_mk_zero hLω]
  | seriesLC L C =>
    simp only [capNonzero, bne_iff_ne, ne_eq] at hb
    have hC : (C : ℝ) ≠ 0 := by exact_mod_cast hb
    rw [impedance, seriesRLCImpedance_mul_I _ _ hC hω] at hZ ⊢
    have hX : (L : ℝ) * ω - 1 / (C * ω) ≠ 0 := fun h0 => hZ (Complex.ext rfl (by simpa using h0))
    rw [susceptance, inv_mk_zero hX]
    congr 2
    have hCω : (C : ℝ) * ω ≠ 0 := mul_ne_zero hC hω
    have hden : (1 : ℝ) - L * C * ω ^ 2 ≠ 0 := by
      intro h0
      apply hX
      have hrew : (L : ℝ) * ω - 1 / (C * ω) = -(1 - L * C * ω ^ 2) / (C * ω) := by
        field_simp
        ring
      rw [hrew, h0, neg_zero, zero_div]
    rw [div_eq_div_iff hX hden]
    field_simp [hCω]
    ring

/-- **No pole in the gap**: `L > 0`, and for a series L–C branch `C > 0` with the resonance
`1 / (L C)` at or above `uHi` or at or below `uLo`. -/
@[expose] def gapOk (uLo : ℚ) (uHi : Option ℚ) : LosslessBranch → Bool
  | inductor L => decide (0 < L)
  | seriesLC L C => decide (0 < L) && decide (0 < C) &&
      (uHi.any (fun u => decide (u * (L * C) ≤ 1)) || decide (1 ≤ uLo * (L * C)))

/-- On a gap without its pole, `1 - L C ω²` has a constant sign: it is positive below the
resonance and negative above. -/
private theorem denom_sign {L C : ℚ} {uLo : ℚ} {uHi : Option ℚ}
    (h : (seriesLC L C).gapOk uLo uHi = true) :
    (∀ ω ∈ gapSet uLo uHi, 0 < 1 - (L : ℝ) * C * ω ^ 2) ∨
      (∀ ω ∈ gapSet uLo uHi, 1 - (L : ℝ) * C * ω ^ 2 < 0) := by
  simp only [gapOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Option.any_eq_true]
    at h
  obtain ⟨⟨hL, hC⟩, h⟩ := h
  rcases h with ⟨u, hu, hu1⟩ | h1
  · left
    intro ω ⟨_, _, hω⟩
    cast_nlinarith only [mul_pos hL hC, hu1, hω u hu]
  · right
    intro ω ⟨_, hω, _⟩
    cast_nlinarith only [mul_pos hL hC, h1, hω]

/-- **Foster's monotonicity for one branch**: on a gap without its pole, the susceptance strictly
increases. -/
theorem strictMonoOn_susceptance {b : LosslessBranch} {uLo : ℚ} {uHi : Option ℚ}
    (h : b.gapOk uLo uHi = true) : StrictMonoOn b.susceptance (gapSet uLo uHi) := by
  intro x hx y hy hxy
  cases b with
  | inductor L =>
    simp only [gapOk, decide_eq_true_eq] at h
    have hL : (0 : ℝ) < L := by exact_mod_cast h
    simp only [susceptance, neg_div]
    exact neg_lt_neg (one_div_lt_one_div_of_lt (mul_pos hL hx.1) (by nlinarith))
  | seriesLC L C =>
    have hd := denom_sign h
    simp only [gapOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hL, hC⟩, -⟩ := h
    have hL : (0 : ℝ) < L := by exact_mod_cast hL
    have hC : (0 : ℝ) < C := by exact_mod_cast hC
    have hD : 0 < (1 - (L : ℝ) * C * x ^ 2) * (1 - L * C * y ^ 2) := by
      rcases hd with hd | hd
      · exact mul_pos (hd x hx) (hd y hy)
      · exact mul_pos_of_neg_of_neg (hd x hx) (hd y hy)
    have hx0 : 1 - (L : ℝ) * C * x ^ 2 ≠ 0 := by rintro h0; rw [h0, zero_mul] at hD; exact hD.false
    have hy0 : 1 - (L : ℝ) * C * y ^ 2 ≠ 0 := by rintro h0; rw [h0, mul_zero] at hD; exact hD.false
    have key : (C : ℝ) * y / (1 - L * C * y ^ 2) - C * x / (1 - L * C * x ^ 2) =
        C * (y - x) * (1 + L * C * x * y) / ((1 - L * C * x ^ 2) * (1 - L * C * y ^ 2)) := by
      rw [div_sub_div _ _ hy0 hx0]
      congr 1 <;> ring
    have hpos : 0 < (C : ℝ) * (y - x) * (1 + L * C * x * y) /
        ((1 - L * C * x ^ 2) * (1 - L * C * y ^ 2)) := by
      have := hx.1; have := hy.1
      have : 0 < (L : ℝ) * C * x * y := by positivity
      exact div_pos (mul_pos (mul_pos hC (by linarith)) (by linarith)) hD
    simp only [susceptance]
    linarith

/-- The susceptance is continuous on a gap without its pole. -/
theorem continuousOn_susceptance {b : LosslessBranch} {uLo : ℚ} {uHi : Option ℚ}
    (h : b.gapOk uLo uHi = true) : ContinuousOn b.susceptance (gapSet uLo uHi) := by
  cases b with
  | inductor L =>
    simp only [gapOk, decide_eq_true_eq] at h
    have hL : (0 : ℝ) < L := by exact_mod_cast h
    exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      fun ω hω => (mul_pos hL hω.1).ne'
  | seriesLC L C =>
    have hd := denom_sign h
    refine (continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))) fun ω hω => ?_
    rcases hd with hd | hd
    · exact (hd ω hω).ne'
    · exact (hd ω hω).ne

/-- Above the resonance (`gapOk` with no upper edge), the susceptance is negative. -/
theorem susceptance_neg {b : LosslessBranch} {uLo : ℚ} (h : b.gapOk uLo none = true) :
    ∀ ω ∈ gapSet uLo none, b.susceptance ω < 0 := by
  intro ω hω
  cases b with
  | inductor L =>
    simp only [gapOk, decide_eq_true_eq] at h
    have hL : (0 : ℝ) < L := by exact_mod_cast h
    simp only [susceptance, neg_div]
    exact neg_neg_of_pos (div_pos one_pos (mul_pos hL hω.1))
  | seriesLC L C =>
    simp only [gapOk, Bool.and_eq_true, decide_eq_true_eq, Option.any_none, Bool.false_or] at h
    obtain ⟨⟨hL, hC⟩, h1⟩ := h
    obtain ⟨hω0, hωu, -⟩ := hω
    exact div_neg_of_pos_of_neg (mul_pos (by exact_mod_cast hC) hω0)
      (by cast_nlinarith only [mul_pos hL hC, h1, hωu])

end LosslessBranch

/-- The **susceptance of a parallel bank**: the sum of its branches' susceptances. -/
@[expose] noncomputable def bankSusceptance (bs : List LosslessBranch) (ω : ℝ) : ℝ :=
  (bs.map fun b => b.susceptance ω).sum

/-- The susceptance of a parallel bank at a rational frequency, as a rational. -/
@[expose] def bankSusceptanceAt (bs : List LosslessBranch) (ω : ℚ) : ℚ :=
  (bs.map fun b => b.susceptanceAt ω).sum

theorem bankSusceptance_ratCast (bs : List LosslessBranch) (ω : ℚ) :
    bankSusceptance bs ω = bankSusceptanceAt bs ω := by
  simp [bankSusceptance, bankSusceptanceAt, LosslessBranch.susceptance_ratCast, Function.comp_def]

/-- **Foster's monotonicity for a bank**: on a gap where no branch has a pole, the susceptance of
a nonempty bank strictly increases. -/
theorem strictMonoOn_bankSusceptance {bs : List LosslessBranch} (hne : bs ≠ []) {uLo : ℚ}
    {uHi : Option ℚ} (h : bs.all (·.gapOk uLo uHi) = true) :
    StrictMonoOn (bankSusceptance bs) (gapSet uLo uHi) := by
  intro x hx y hy hxy
  rw [List.all_eq_true] at h
  exact List.sum_lt_sum_of_ne_nil hne _ _ fun b hb =>
    LosslessBranch.strictMonoOn_susceptance (h b hb) hx hy hxy

/-- The susceptance of a bank is continuous on a gap where no branch has a pole. -/
theorem continuousOn_bankSusceptance {bs : List LosslessBranch} {uLo : ℚ} {uHi : Option ℚ}
    (h : bs.all (·.gapOk uLo uHi) = true) :
    ContinuousOn (bankSusceptance bs) (gapSet uLo uHi) := by
  rw [List.all_eq_true] at h
  unfold bankSusceptance
  exact continuousOn_list_sum bs fun b hb => LosslessBranch.continuousOn_susceptance (h b hb)

/-- **No anti-resonance above the highest resonance**: on a gap with no upper edge where no
branch has a pole, the susceptance of a nonempty bank is negative (the bank is inductive). -/
theorem bankSusceptance_neg {bs : List LosslessBranch} (hne : bs ≠ []) {uLo : ℚ}
    (h : bs.all (·.gapOk uLo none) = true) : ∀ ω ∈ gapSet uLo none, bankSusceptance bs ω < 0 := by
  intro ω hω
  rw [List.all_eq_true] at h
  have := List.sum_lt_sum_of_ne_nil hne (fun b => b.susceptance ω) (fun _ => (0 : ℝ))
    fun b hb => LosslessBranch.susceptance_neg (h b hb) ω hω
  simpa [bankSusceptance] using this

/-- **The bracket check**: a nonempty bank with no pole in the gap, rationals `0 < a ≤ b` inside
the gap, and the susceptance negative at `a` and positive at `b`. -/
@[expose] def bracketOk (bs : List LosslessBranch) (uLo : ℚ) (uHi : Option ℚ) (a b : ℚ) : Bool :=
  !bs.isEmpty && bs.all (·.gapOk uLo uHi) && decide (0 < a) && decide (uLo < a * a) &&
    decide (a ≤ b) && uHi.all (fun u => decide (b * b < u)) &&
    decide (bankSusceptanceAt bs a < 0) && decide (0 < bankSusceptanceAt bs b)

/-- **An anti-resonance in a certified bracket.** If `bracketOk` accepts `[a, b]`, the susceptance
of the bank has exactly one zero `ν` in the gap; it lies in `(a, b)`, the susceptance is negative
(the bank inductive) on the gap below `ν` and positive (capacitive) above it. -/
theorem exists_antiresonance {bs : List LosslessBranch} {uLo : ℚ} {uHi : Option ℚ} {a b : ℚ}
    (h : bracketOk bs uLo uHi a b = true) :
    ∃ ν : ℝ, (a : ℝ) < ν ∧ ν < b ∧ ν ∈ gapSet uLo uHi ∧ bankSusceptance bs ν = 0 ∧
      ∀ ω ∈ gapSet uLo uHi, (bankSusceptance bs ω < 0 ↔ ω < ν) ∧
        (0 < bankSusceptance bs ω ↔ ν < ω) := by
  simp only [bracketOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, Option.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hne, hgap⟩, ha0⟩, haLo⟩, hab⟩, hbHi⟩, hfa⟩, hfb⟩ := h
  have hmono := strictMonoOn_bankSusceptance hne hgap
  have hcont := continuousOn_bankSusceptance hgap
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hmem : ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ b → x ∈ gapSet uLo uHi := by
    intro x hax hxb
    refine ⟨by cast_linarith only [ha0, hax], by cast_nlinarith only [ha0, haLo, hax],
      fun u hu => by cast_nlinarith only [ha0, hax, hxb, hbHi u hu]⟩
  have hfa' : bankSusceptance bs a < 0 := by rw [bankSusceptance_ratCast]; exact_mod_cast hfa
  have hfb' : 0 < bankSusceptance bs b := by rw [bankSusceptance_ratCast]; exact_mod_cast hfb
  obtain ⟨ν, ⟨haν, hνb⟩, hν⟩ := intermediate_value_Icc hab'
    (hcont.mono fun x hx => hmem x hx.1 hx.2) ⟨hfa'.le, hfb'.le⟩
  have hνg := hmem ν haν hνb
  have haν' : (a : ℝ) < ν := lt_of_le_of_ne haν fun h => by rw [← h] at hν; linarith
  have hνb' : ν < b := lt_of_le_of_ne hνb fun h => by rw [h] at hν; linarith
  refine ⟨ν, haν', hνb', hνg, hν, fun ω hω =>
    ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · by_contra hc
    have := hmono.le_iff_le hνg hω |>.2 (not_lt.1 hc)
    linarith
  · have := hmono hω hνg h; linarith
  · by_contra hc
    have := hmono.le_iff_le hω hνg |>.2 (not_lt.1 hc)
    linarith
  · have := hmono hνg hω h; linarith

end Cslib.Electrical
