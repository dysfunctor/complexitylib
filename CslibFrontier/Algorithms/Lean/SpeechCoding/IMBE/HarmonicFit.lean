/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.DiscreteTime

/-!
# The harmonic fit of the IMBE vocoder

IMBE is the full-rate speech coder of Project 25 digital radio. Its analysis describes the spectrum
of a frame of speech by harmonics of one fundamental frequency `ω`. Every harmonic has a band of
bins around it, and there the spectrum is compared with a multiple of the transform of the analysis
window, moved to the harmonic. The multiple is the amplitude of the harmonic. The error of the
comparison over a few harmonics, relative to the energy of the spectrum, decides whether they are
voiced.

This file proves that the amplitudes that the standard computes are the best ones, that no others
are as good, and that the voicing measure is between 0 and 1.

The spectrum `S` is any sequence of complex numbers, such as the 256 point transform (29) of the
windowed speech. The window `w` is also arbitrary where possible. Uniqueness needs that every band
has a bin at which the moved transform is not zero. This holds for every window that is nonnegative,
not zero, and supported on the 221 samples of the standard, if the bands are at least one bin wide.
The window of Annex C is such a window, and the fundamental frequencies of the standard, from
`2 π / 123.125` to `2 π / 19.875`, are more than twice as large as needed. Neither is checked in
Lean.

## Main definitions

* `Cslib.IMBE.amplitude`: the amplitude of a harmonic, equation (28) of the standard.
* `Cslib.IMBE.synthetic`: the synthetic spectrum with given amplitudes, equation (25).
* `Cslib.IMBE.voicing`: the voicing measure of consecutive harmonics, equations (35) and (36).

## Main results

* `Cslib.IMBE.fitError_eq`: the squared error of a synthetic spectrum with any amplitudes.
* `Cslib.IMBE.fitError_amplitude_le`: the amplitudes of the standard have the least error.
* `Cslib.IMBE.eq_amplitude_of_window_nonneg`: they are the only ones with the least error.
* `Cslib.IMBE.voicing_mem_Icc`: the voicing measure is between 0 and 1.

## References

* [TIA, *Project 25 Vocoder Description*][TIA102BABA], §§5.1.5 and 5.2, pp. 17–19
* [D. W. Griffin and J. S. Lim, *Multiband Excitation Vocoder*][GriffinLim1988], §III, p. 1226
-/

public section

namespace Cslib.IMBE

open Finset ComplexConjugate Cslib.DiscreteTime

/-! ### The bands of the harmonics -/

/-- The lower edge of the band of harmonic `l`, equation (26), for the fundamental frequency `ω` in
radians per sample. It is also the upper edge of the band before, equation (27). -/
@[expose] noncomputable def bandEdge (ω : ℝ) (l : ℕ) : ℝ :=
  256 / (2 * Real.pi) * (l - 1 / 2) * ω

/-- The bins in the bands of the harmonics from `p` up to but not including `q`, for `0 ≤ ω`. -/
@[expose] noncomputable def bins (ω : ℝ) (p q : ℕ) : Finset ℤ :=
  Ico ⌈bandEdge ω p⌉ ⌈bandEdge ω q⌉

/-- The harmonic whose band contains the bin `m`. -/
@[expose] noncomputable def harmonic (ω : ℝ) (m : ℤ) : ℕ :=
  ⌊m / (256 / (2 * Real.pi) * ω) + 1 / 2⌋₊

/-- For a frequency that is not positive all bands are empty. -/
theorem bins_eq_empty_of_nonpos {ω : ℝ} (hω : ω ≤ 0) {p q : ℕ} (h : p ≤ q) : bins ω p q = ∅ := by
  rw [bins, Ico_eq_empty_iff, not_lt]
  refine Int.ceil_mono ?_
  unfold bandEdge
  have h₁ : 256 / (2 * Real.pi) * ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hω
  have h₂ : (p : ℝ) ≤ q := by exact_mod_cast h
  nlinarith

/-- `harmonic` inverts the bands. -/
theorem harmonic_eq_of_mem_bins {ω : ℝ} {l : ℕ} {m : ℤ} (hm : m ∈ bins ω l (l + 1)) :
    harmonic ω m = l := by
  have hω : 0 < ω := by
    by_contra h
    simp [bins_eq_empty_of_nonpos (not_lt.1 h) l.le_succ] at hm
  have hc : 0 < 256 / (2 * Real.pi) * ω := by positivity
  rw [bins, mem_Ico, Int.ceil_le, Int.lt_ceil, bandEdge, bandEdge] at hm
  have h1 : (l : ℝ) - 1 / 2 ≤ m / (256 / (2 * Real.pi) * ω) := by
    rw [le_div_iff₀ hc]; linarith [hm.1]
  have h2 : m / (256 / (2 * Real.pi) * ω) < (l : ℝ) + 1 / 2 := by
    rw [div_lt_iff₀ hc]; have := hm.2; push_cast at this; linarith
  rw [harmonic, Nat.floor_eq_iff (by linarith [l.cast_nonneg (α := ℝ)])]
  constructor <;> linarith

private theorem monotone_ceil_bandEdge {ω : ℝ} (hω : 0 ≤ ω) : Monotone fun l => ⌈bandEdge ω l⌉ :=
  fun k l h => Int.ceil_mono <| by unfold bandEdge; gcongr

/-- The band of a harmonic is part of the bands of any range with that harmonic. -/
theorem bins_subset (ω : ℝ) {p q l : ℕ} (hl : l ∈ Ico p q) : bins ω l (l + 1) ⊆ bins ω p q := by
  rcases le_total 0 ω with hω | hω
  · exact Ico_subset_Ico (monotone_ceil_bandEdge hω (mem_Ico.1 hl).1)
      (monotone_ceil_bandEdge hω (mem_Ico.1 hl).2)
  · rw [bins_eq_empty_of_nonpos hω l.le_succ]
    exact empty_subset _

/-- The bands of consecutive harmonics cover their bins once. -/
theorem sum_bins {ω : ℝ} (hω : 0 ≤ ω) {M : Type*} [AddCommMonoid M] (p q : ℕ)
    (f : ℤ → M) : ∑ m ∈ bins ω p q, f m = ∑ l ∈ Ico p q, ∑ m ∈ bins ω l (l + 1), f m := by
  rcases le_total q p with hqp | hpq
  · rw [bins, Ico_eq_empty_of_le (monotone_ceil_bandEdge hω hqp), Ico_eq_empty_of_le hqp]
    simp
  induction q, hpq using Nat.le_induction with
  | base => simp [bins]
  | succ q hq ih =>
    rw [sum_Ico_succ_top hq, ← ih, bins, bins, bins,
      ← sum_union (Ico_disjoint_Ico_consecutive _ _ _),
      Ico_union_Ico_eq_Ico (monotone_ceil_bandEdge hω hq) (monotone_ceil_bandEdge hω q.le_succ)]

/-! ### The spectrum of the window -/

/-- The 16384 point transform of the window. For a window that is zero outside its 221 samples, as
in the standard, it is the finite sum (30). -/
@[expose] noncomputable def windowTransform (w : ℤ → ℝ) (k : ℤ) : ℂ :=
  dtft (fun n => w n) (k / 16384)

/-- The transform of the window moved to harmonic `l`, as in equation (25). -/
@[expose] noncomputable def shape (w : ℤ → ℝ) (ω : ℝ) (l : ℕ) (m : ℤ) : ℂ :=
  windowTransform w ⌊64 * m - 16384 / (2 * Real.pi) * l * ω + 1 / 2⌋

/-- The transform of a nonnegative window of 221 samples has no zero near the origin. -/
theorem windowTransform_ne_zero {w : ℤ → ℝ} (h0 : ∀ n, 0 ≤ w n) (hw : w ≠ 0)
    (hs : ∀ n, 110 < |n| → w n = 0) {k : ℤ} (hk : |k| ≤ 37) : windowTransform w k ≠ 0 := by
  have hre : (windowTransform w k).re =
      ∑ n ∈ Icc (-110) 110, w n * Real.cos (2 * Real.pi * (n * (k / 16384))) :=
    re_dtft_eq_sum (fun n hn => hs n (by rw [mem_Icc, ← abs_le] at hn; exact not_le.1 hn)) _
  have hcos (n : ℤ) (hn : n ∈ Icc (-110) 110) :
      0 < Real.cos (2 * Real.pi * (n * (k / 16384))) := by
    have hnk : |(n : ℝ) * k| ≤ 110 * 37 := by
      rw [abs_mul]
      exact mul_le_mul (by exact_mod_cast abs_le.2 (mem_Icc.1 hn)) (by exact_mod_cast hk)
        (abs_nonneg _) (by norm_num)
    obtain ⟨h1, h2⟩ := abs_le.1 hnk
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos]
  obtain ⟨n, hn⟩ := Function.ne_iff.1 hw
  have hn' : n ∈ Icc (-110) 110 := by
    rw [mem_Icc, ← abs_le]; exact not_lt.1 fun h => hn (hs n h)
  intro h
  rw [h, Complex.zero_re] at hre
  exact (sum_pos' (fun i hi => mul_nonneg (h0 i) (hcos i hi).le)
    ⟨n, hn', mul_pos ((h0 n).lt_of_ne' hn) (hcos n hn')⟩).ne hre

/-- Every band has a bin at which the moved transform is not zero, if the bands are at least one bin
wide. -/
theorem sum_norm_shape_sq_pos {w : ℤ → ℝ} (h0 : ∀ n, 0 ≤ w n) (hw : w ≠ 0)
    (hs : ∀ n, 110 < |n| → w n = 0) {ω : ℝ} (hω : 2 * Real.pi / 256 ≤ ω) (l : ℕ) :
    0 < ∑ m ∈ bins ω l (l + 1), ‖shape w ω l m‖ ^ 2 := by
  have hW : 1 ≤ 256 / (2 * Real.pi) * ω := by
    rw [div_le_iff₀ (by norm_num)] at hω
    rw [div_mul_eq_mul_div, one_le_div (by positivity)]
    linarith
  set c : ℝ := 256 / (2 * Real.pi) * ω * l with hc
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_sub_round c)
  refine sum_pos' (fun _ _ => sq_nonneg _) ⟨round c, ?_, ?_⟩
  · rw [bins, mem_Ico, Int.ceil_le, Int.lt_ceil, bandEdge, bandEdge]
    push_cast
    refine ⟨by nlinarith, ?_⟩
    rcases hW.eq_or_lt with h | h
    · rw [hc, ← h, one_mul, round_natCast, Int.cast_natCast]
      nlinarith
    · nlinarith
  · have : |⌊64 * (round c : ℝ) - 16384 / (2 * Real.pi) * l * ω + 1 / 2⌋| ≤ 37 := by
      have e : 16384 / (2 * Real.pi) * l * ω = 64 * c := by rw [hc]; ring
      rw [e, abs_le, Int.le_floor]
      refine ⟨by push_cast; linarith, Int.lt_add_one_iff.1 (Int.floor_lt.2 ?_)⟩
      push_cast; linarith
    have := windowTransform_ne_zero h0 hw hs this
    exact pow_pos (norm_pos_iff.2 this) 2

/-! ### The fit -/

/-- The amplitude of harmonic `l` for the spectrum `S`, equation (28). It is zero if the moved
transform is zero in the whole band. -/
@[expose] noncomputable def amplitude (w : ℤ → ℝ) (ω : ℝ) (S : ℤ → ℂ) (l : ℕ) : ℂ :=
  (∑ m ∈ bins ω l (l + 1), S m * conj (shape w ω l m)) /
    ((∑ m ∈ bins ω l (l + 1), ‖shape w ω l m‖ ^ 2 : ℝ) : ℂ)

/-- The synthetic spectrum with the amplitudes `a`, equation (25). -/
@[expose] noncomputable def synthetic (w : ℤ → ℝ) (ω : ℝ) (a : ℕ → ℂ) (m : ℤ) : ℂ :=
  a (harmonic ω m) * shape w ω (harmonic ω m) m

/-- The squared distance of the synthetic spectrum from `S` in the bands from `p` to `q - 1`. -/
@[expose] noncomputable def fitError (w : ℤ → ℝ) (ω : ℝ) (S : ℤ → ℂ) (p q : ℕ) (a : ℕ → ℂ) : ℝ :=
  ∑ m ∈ bins ω p q, ‖S m - synthetic w ω a m‖ ^ 2

variable {w : ℤ → ℝ} {ω : ℝ} {S : ℤ → ℂ} {p q : ℕ}

/-- The error with any amplitudes, in terms of `amplitude`. -/
theorem fitError_eq (hω : 0 ≤ ω) (p q : ℕ) (a : ℕ → ℂ) :
    fitError w ω S p q a = ∑ m ∈ bins ω p q, ‖S m‖ ^ 2 +
      ∑ l ∈ Ico p q, (‖a l - amplitude w ω S l‖ ^ 2 - ‖amplitude w ω S l‖ ^ 2) *
        ∑ m ∈ bins ω l (l + 1), ‖shape w ω l m‖ ^ 2 := by
  rw [fitError, sum_bins hω, sum_bins hω, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  have hA : ∑ m ∈ bins ω l (l + 1), S m * conj (shape w ω l m) = amplitude w ω S l *
      ((∑ m ∈ bins ω l (l + 1), ‖shape w ω l m‖ ^ 2 : ℝ) : ℂ) := by
    by_cases h : ∑ m ∈ bins ω l (l + 1), ‖shape w ω l m‖ ^ 2 = 0
    · rw [h, Complex.ofReal_zero, mul_zero]
      refine sum_eq_zero fun m hm => ?_
      have := (sum_eq_zero_iff_of_nonneg fun m _ => sq_nonneg ‖shape w ω l m‖).1 h m hm
      simp [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)]
    · exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 h)).symm
  set A := amplitude w ω S l
  have term (m : ℤ) (hm : m ∈ bins ω l (l + 1)) : ‖S m - synthetic w ω a m‖ ^ 2 =
      ‖S m‖ ^ 2 + ‖a l‖ ^ 2 * ‖shape w ω l m‖ ^ 2 -
        2 * (S m * conj (shape w ω l m) * conj (a l)).re := by
    rw [synthetic, harmonic_eq_of_mem_bins hm, ← mul_pow, ← norm_mul]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, map_mul]
    ring_nf
  rw [sum_congr rfl term, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← Complex.re_sum,
    ← sum_mul, hA, mul_right_comm, Complex.re_mul_ofReal]
  have hn : ‖a l - A‖ ^ 2 = ‖a l‖ ^ 2 + ‖A‖ ^ 2 - 2 * (A * conj (a l)).re := by
    rw [norm_sub_rev]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    ring
  rw [hn]
  ring

/-- **The amplitudes of the standard are optimal**: no other amplitudes give a smaller error. -/
theorem fitError_amplitude_le (hω : 0 ≤ ω) (p q : ℕ) (a : ℕ → ℂ) :
    fitError w ω S p q (amplitude w ω S) ≤ fitError w ω S p q a := by
  rw [fitError_eq hω, fitError_eq hω p q a, add_le_add_iff_left]
  refine sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (sub_le_sub_right ?_ _)
    (sum_nonneg fun _ _ => sq_nonneg _)
  rw [sub_self, norm_zero, zero_pow two_ne_zero]
  exact sq_nonneg _

/-- **The amplitude of the standard is the only optimal one** for a harmonic if the moved transform
is nonzero at some bin of its band. -/
theorem eq_amplitude_of_fitError_le {a : ℕ → ℂ}
    (ha : fitError w ω S p q a ≤ fitError w ω S p q (amplitude w ω S)) {l : ℕ}
    (hl : l ∈ Ico p q) (hpos : 0 < ∑ m ∈ bins ω l (l + 1), ‖shape w ω l m‖ ^ 2) :
    a l = amplitude w ω S l := by
  have hω : 0 ≤ ω := by
    by_contra h
    simp [bins_eq_empty_of_nonpos (not_le.1 h).le (Nat.le_succ _)] at hpos
  rw [fitError_eq hω, fitError_eq hω, add_le_add_iff_left, ← sub_nonpos, ← sum_sub_distrib] at ha
  have hn (k) (_ : k ∈ Ico p q) := mul_nonneg (sq_nonneg ‖a k - amplitude w ω S k‖)
    (sum_nonneg fun m (_ : m ∈ bins ω k (k + 1)) => sq_nonneg ‖shape w ω k m‖)
  have h := (sum_eq_zero_iff_of_nonneg hn).1 (le_antisymm (le_of_eq_of_le
    (sum_congr rfl fun k _ => by simp; ring) ha) (sum_nonneg hn)) l hl
  simpa [hpos.ne', sub_eq_zero] using h

/-- **The amplitudes of the standard are the only optimal ones**, for a nonnegative window of 221
samples and bands that are at least one bin wide. -/
theorem eq_amplitude_of_window_nonneg (h0 : ∀ n, 0 ≤ w n) (hw : w ≠ 0)
    (hs : ∀ n, 110 < |n| → w n = 0) (hω : 2 * Real.pi / 256 ≤ ω) {a : ℕ → ℂ}
    (ha : fitError w ω S p q a ≤ fitError w ω S p q (amplitude w ω S)) {l : ℕ}
    (hl : l ∈ Ico p q) : a l = amplitude w ω S l :=
  eq_amplitude_of_fitError_le ha hl (sum_norm_shape_sq_pos h0 hw hs hω l)

/-- The voicing measure of the harmonics from `p` to `q - 1`: equation (35) for `p = 3 k - 2` and
`q = 3 k + 1`, and equation (36) for `p = 3 K - 2` and `q = L + 1`. The denominator of (36) is
printed with the spectrum at `ω`, in a sum over the bins `m`. It is read here as the spectrum at
`m`, as in (35). The measure is zero if the spectrum is zero in these bands. -/
@[expose] noncomputable def voicing (w : ℤ → ℝ) (ω : ℝ) (S : ℤ → ℂ) (p q : ℕ) : ℝ :=
  fitError w ω S p q (amplitude w ω S) / ∑ m ∈ bins ω p q, ‖S m‖ ^ 2

/-- **The voicing measure is between 0 and 1.** -/
theorem voicing_mem_Icc : voicing w ω S p q ∈ Set.Icc 0 1 := by
  have hS : 0 ≤ ∑ m ∈ bins ω p q, ‖S m‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h0 : fitError w ω S p q 0 = ∑ m ∈ bins ω p q, ‖S m‖ ^ 2 := by simp [fitError, synthetic]
  refine ⟨div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hS, div_le_one_of_le₀ ?_ hS⟩
  rcases le_total 0 ω with h | h
  · exact (fitError_amplitude_le h p q 0).trans_eq h0
  · have : amplitude w ω S = 0 := by
      funext l
      simp [amplitude, bins_eq_empty_of_nonpos h (Nat.le_succ _)]
    rw [this, h0]

end Cslib.IMBE
