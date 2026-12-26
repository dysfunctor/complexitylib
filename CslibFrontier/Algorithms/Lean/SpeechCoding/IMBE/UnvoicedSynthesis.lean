/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.HarmonicFit
public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.VoicedSynthesis
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Data.ZMod.ValMinAbs
import CslibFrontier.Foundations.Analysis.Fourier.ZMod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Unvoiced speech synthesis in the IMBE vocoder

IMBE is the full-rate speech coder of Project 25 digital radio. Its decoder makes the unvoiced part
of the speech from noise. It takes the transform of a windowed piece of a noise sequence, scales it
in the band of every unvoiced harmonic to the amplitude of the harmonic, and sets it to zero
elsewhere. The inverse transform is one frame. Two consecutive frames overlap and are added with
weights from the window.

This file proves that the noise has the longest possible period, that a frame is real, and that
overlap and add undoes the window and is a least squares estimate. It also proves that a frame has
exactly the energy that the amplitudes ask for. This needs two conditions: every unvoiced band that
has a bin has one where the transform of the noise is nonzero, and the last band ends below bin 128.
Otherwise the noise is arbitrary.

The noise `u` of a frame is any real sequence, so that the results do not depend on the generator.
The standard moves its noise sequence by 160 samples in every frame. The coefficient `γ` is also
arbitrary. The standard computes it in equation (121) from the synthesis window and the window of
the pitch refinement. The samples are real numbers. The inverse transform is Mathlib's, on the
residues modulo 256, so the formula of a frame has a value for every integer `n`.

## Main definitions

* `Cslib.IMBE.noise`: the noise sequence, equation (117) of the standard.
* `Cslib.IMBE.unvoicedSpectrum`: the scaled spectrum of a frame, equations (119), (120) and (124).
* `Cslib.IMBE.unvoicedFrame`: its inverse transform, equation (125).
* `Cslib.IMBE.overlapAdd`: the unvoiced speech from two consecutive frames, equation (126).

## Main results

* `Cslib.IMBE.noise_eq_iff`: the noise repeats after 53125 samples and not before.
* `Cslib.IMBE.conj_unvoicedFrame`: the samples of a frame are real.
* `Cslib.IMBE.sum_norm_unvoicedFrame_sq`: the energy of a frame, under these two conditions.
* `Cslib.IMBE.overlapAdd_window`: overlap and add undoes the window.
* `Cslib.IMBE.overlapAdd_error_eq`: overlap and add is the least squares estimate.

## References

* [TIA, *Project 25 Vocoder Description*][TIA102BABA], §11.2, pp. 58–59
* [D. W. Griffin and J. S. Lim, *Signal Estimation from Modified Short-Time Fourier
  Transform*][GriffinLim1984], for the least squares estimate
* [T. E. Hull and A. R. Dobell, *Random Number Generators*][HullDobell1962], for the period
-/

public section

namespace Cslib.IMBE

open Finset ComplexConjugate Cslib.DiscreteTime
open scoped ZMod

/-! ### The noise -/

/-- One step of the noise generator, equation (117). -/
@[expose] def noiseStep (u : ℕ) : ℕ := (171 * u + 11213) % 53125

/-- The noise, equation (117). Index zero is the sample `-105` of the standard. -/
@[expose] def noise (n : ℕ) : ℕ := noiseStep^[n] 3147

private theorem noise_modEq (n : ℕ) :
    170 * noise n + 11213 ≡ 171 ^ n * (170 * 3147 + 11213) [MOD 170 * 53125] := by
  induction n with
  | zero => simp [noise, Nat.ModEq]
  | succ n ih =>
    have h : 170 * noise (n + 1) ≡ 170 * (171 * noise n + 11213) [MOD 170 * 53125] := by
      rw [noise, Function.iterate_succ_apply']
      exact (Nat.mod_modEq _ _).mul_left' 170
    calc 170 * noise (n + 1) + 11213
        ≡ 170 * (171 * noise n + 11213) + 11213 [MOD 170 * 53125] := h.add_right _
      _ = 171 * (170 * noise n + 11213) := by ring
      _ ≡ 171 * (171 ^ n * (170 * 3147 + 11213)) [MOD 170 * 53125] := ih.mul_left _
      _ = 171 ^ (n + 1) * (170 * 3147 + 11213) := by ring

private theorem noise_lt (n : ℕ) : noise n < 53125 := by
  cases n with
  | zero => simp [noise]
  | succ n => rw [noise, Function.iterate_succ_apply']; exact Nat.mod_lt _ (by norm_num)

private theorem noise_eq_start_iff (n : ℕ) :
    noise n = 3147 ↔ 171 ^ n * (170 * 3147 + 11213) ≡ 170 * 3147 + 11213 [MOD 170 * 53125] := by
  constructor
  · intro h
    simpa [h] using (noise_modEq n).symm
  · intro h
    have h := ((noise_modEq n).trans h).add_right_cancel'
    have := Nat.ModEq.mul_left_cancel' (by norm_num) h
    exact this.eq_of_lt_of_lt (noise_lt n) (by norm_num)

private theorem minimalPeriod_noiseStep : Function.minimalPeriod noiseStep 3147 = 53125 := by
  have hd : Function.minimalPeriod noiseStep 3147 ∣ 53125 :=
    Function.IsPeriodicPt.minimalPeriod_dvd ((noise_eq_start_iff 53125).2 (by decide +kernel))
  have hn (k : ℕ) (hk : noise k ≠ 3147) : ¬ Function.minimalPeriod noiseStep 3147 ∣ k :=
    fun h => hk ((Function.isPeriodicPt_iff_minimalPeriod_dvd).2 h)
  have h5 := hn 10625 (mt (noise_eq_start_iff _).1 (by decide +kernel))
  have h17 := hn 3125 (mt (noise_eq_start_iff _).1 (by decide +kernel))
  have hm : Function.minimalPeriod noiseStep 3147 ∈ Nat.divisors 53125 :=
    Nat.mem_divisors.2 ⟨hd, by norm_num⟩
  generalize Function.minimalPeriod noiseStep 3147 = p at *
  have : ∀ p ∈ Nat.divisors 53125, ¬ p ∣ 10625 → ¬ p ∣ 3125 → p = 53125 := by decide +kernel
  exact this p hm h5 h17

/-- **The noise has the full period**: it takes 53125 different values and then repeats them. This
is an instance of the criterion of Hull and Dobell for linear congruential generators. -/
theorem noise_eq_iff (m n : ℕ) : noise m = noise n ↔ m ≡ n [MOD 53125] := by
  have hmod (k : ℕ) : noise k = noiseStep^[k % 53125] 3147 := by
    rw [← minimalPeriod_noiseStep, Function.iterate_mod_minimalPeriod_eq, noise]
  have hlt (k : ℕ) : k % 53125 < Function.minimalPeriod noiseStep 3147 := by
    rw [minimalPeriod_noiseStep]; exact Nat.mod_lt _ (by norm_num)
  rw [hmod m, hmod n, Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (hlt m) (hlt n),
    Nat.ModEq]

/-! ### The level of a band -/

/-- The transform `U` of the noise in the band of harmonic `l`, scaled to the amplitude `M` with the
coefficient `γ` of the windows, equation (120). -/
@[expose] noncomputable def scaledNoise (U : ℤ → ℂ) (ω γ M : ℝ) (l : ℕ) (m : ℤ) : ℂ :=
  ↑(γ * M / √((∑ k ∈ bins ω l (l + 1), ‖U k‖ ^ 2) / #(bins ω l (l + 1)))) * U m

/-- **The level of a band is exact.** The mean square of the scaled noise over the bins of a band is
the square of `γ` times the amplitude, for any noise whose transform is nonzero in at least one of
these bins. A band without bins needs no condition. -/
theorem sum_norm_scaledNoise_sq {U : ℤ → ℂ} {ω : ℝ} {l : ℕ}
    (hU : (bins ω l (l + 1)).Nonempty → ∑ k ∈ bins ω l (l + 1), ‖U k‖ ^ 2 ≠ 0) (γ M : ℝ) :
    ∑ m ∈ bins ω l (l + 1), ‖scaledNoise U ω γ M l m‖ ^ 2 =
      #(bins ω l (l + 1)) * (γ * M) ^ 2 := by
  rcases (bins ω l (l + 1)).eq_empty_or_nonempty with hb | hb
  · simp [hb]
  have hc : (#(bins ω l (l + 1)) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 hb)
  have hU := hU hb
  have h0 : 0 ≤ (∑ k ∈ bins ω l (l + 1), ‖U k‖ ^ 2) / (#(bins ω l (l + 1)) : ℝ) :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  simp only [scaledNoise, norm_mul, Complex.norm_real, mul_pow, ← mul_sum, Real.norm_eq_abs, sq_abs,
    div_pow, Real.sq_sqrt h0]
  field_simp

/-! ### One frame -/

/-- The 256 point transform of the windowed noise `u`, equation (118). The window is zero outside
the 209 samples of the sum there. -/
@[expose] noncomputable def noiseTransform (u : ℤ → ℝ) (m : ℤ) : ℂ :=
  dtft (fun n => (u n * synthesisWindow n : ℝ)) (m / 256)

/-- The spectrum of the unvoiced speech, equations (119), (120) and (124): the scaled noise in the
bands of the unvoiced harmonics, and zero elsewhere. -/
@[expose] noncomputable def unvoicedSpectrum (u : ℤ → ℝ) (γ : ℝ) (f : SynthesisFrame) (m : ℤ) : ℂ :=
  let l := harmonic f.fundamental |m|
  if |m| ∈ bins f.fundamental 1 (f.count + 1) ∧ f.voiced l = false then
    scaledNoise (noiseTransform u) f.fundamental γ (f.amplitude l) l m
  else 0

/-- The bin from `-128` to `127` in a residue class. -/
@[expose] def centeredBin (k : ZMod 256) : ℤ := -(-k).valMinAbs

/-- One frame of unvoiced speech before overlap and add, for `-128 ≤ n < 128`: the inverse transform
of the spectrum in the bins from `-128` to `127`, equation (125). -/
@[expose] noncomputable def unvoicedFrame (u : ℤ → ℝ) (γ : ℝ) (f : SynthesisFrame) (n : ℤ) : ℂ :=
  𝓕⁻ (fun k : ZMod 256 => unvoicedSpectrum u γ f (centeredBin k)) n

variable {u : ℤ → ℝ} {γ ω : ℝ} {f : SynthesisFrame}

private theorem coe_bin (k : ZMod 256) : (centeredBin k : ZMod 256) = k := by
  rw [centeredBin, Int.cast_neg, ZMod.coe_valMinAbs, neg_neg]

private theorem sum_Ico_eq_sum_bin (g : ℤ → ℝ) :
    ∑ m ∈ Ico (-128) 128, g m = ∑ k, g (centeredBin k) := by
  refine sum_nbij' (fun m => (m : ZMod 256)) centeredBin (fun _ _ => mem_univ _) (fun k _ => ?_)
    (fun m hm => ?_) (fun k _ => coe_bin k) fun m hm => ?_
  · have := (-k).valMinAbs_mem_Ioc
    simp only [Set.mem_Ioc, Nat.cast_ofNat] at this
    rw [mem_Ico, centeredBin]
    omega
  all_goals
    have : centeredBin m = m := by
      rw [mem_Ico] at hm
      rw [centeredBin, neg_eq_iff_eq_neg, ZMod.valMinAbs_spec, Int.cast_neg, Set.mem_Ioc,
        Nat.cast_ofNat]
      exact ⟨rfl, by omega, by omega⟩
    simp only [this]

private theorem noiseTransform_congr {m k : ℤ} (h : (m : ZMod 256) = k) :
    noiseTransform u m = noiseTransform u k := by
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub m k 256).1 h
  rw [noiseTransform, noiseTransform, ← dtft_add_intCast _ ((m : ℝ) / 256) j]
  congr 1
  have : (k : ℝ) = m + 256 * j := by exact_mod_cast sub_eq_iff_eq_add'.1 hj
  rw [this]
  ring

private theorem conj_unvoicedSpectrum (m : ℤ) :
    conj (unvoicedSpectrum u γ f m) = unvoicedSpectrum u γ f (-m) := by
  simp only [unvoicedSpectrum, abs_neg, scaledNoise]
  split_ifs
  · rw [map_mul, Complex.conj_ofReal]
    simp only [noiseTransform, conj_dtft, Int.cast_neg, neg_div]
  · exact map_zero _

private theorem unvoicedSpectrum_bin_neg (k : ZMod 256) :
    unvoicedSpectrum u γ f (centeredBin (-k)) = conj (unvoicedSpectrum u γ f (centeredBin k)) := by
  have habs : |centeredBin (-k)| = |-centeredBin k| := by
    rw [centeredBin, centeredBin, neg_neg, neg_neg, abs_neg, Int.abs_eq_natAbs, Int.abs_eq_natAbs,
      ZMod.natAbs_valMinAbs_neg]
  have hU : noiseTransform u (centeredBin (-k)) = noiseTransform u (-centeredBin k) :=
    noiseTransform_congr (by rw [Int.cast_neg, coe_bin, coe_bin])
  rw [conj_unvoicedSpectrum]
  simp only [unvoicedSpectrum, scaledNoise, habs, hU]

/-- **The samples of a frame are real.** -/
theorem conj_unvoicedFrame (n : ℤ) : conj (unvoicedFrame u γ f n) = unvoicedFrame u γ f n := by
  rw [unvoicedFrame, ZMod.invDFT_apply]
  simp only [smul_eq_mul, map_mul, map_sum, map_inv₀, Complex.conj_natCast,
    ← AddChar.map_neg_eq_conj, ← unvoicedSpectrum_bin_neg, ← neg_mul]
  exact congrArg _ <| Equiv.sum_comp (Equiv.neg (ZMod 256)) fun k =>
    ZMod.stdAddChar (k * (n : ZMod 256)) * unvoicedSpectrum u γ f (centeredBin k)

private theorem pos_of_mem_bins (hω : 0 < ω) {m : ℤ} {q : ℕ} (hm : m ∈ bins ω 1 q) : 0 < m := by
  refine lt_of_lt_of_le ?_ (mem_Ico.1 hm).1
  rw [Int.ceil_pos, bandEdge]
  norm_num
  positivity

/-- The sum of an even function that is zero outside a set of positive bins and its mirror image. -/
private theorem sum_Ico_eq_two_mul {B : Finset ℤ} {f : ℤ → ℝ} (hB : ∀ m ∈ B, 0 < m ∧ m < 128)
    (hf : ∀ m, f (-m) = f m) (h0 : ∀ m, |m| ∉ B → f m = 0) :
    ∑ m ∈ Ico (-128) 128, f m = 2 * ∑ m ∈ B, f m := by
  rw [two_mul, ← sum_subset (s₁ := B ∪ B.image (- ·)), sum_union,
    sum_image neg_injective.injOn]
  · simp only [hf]
  · rw [disjoint_left]
    intro m h1 h2
    obtain ⟨k, hk, rfl⟩ := mem_image.1 h2
    have := hB _ h1
    have := hB _ hk
    omega
  · intro m h
    rw [mem_union, mem_image] at h
    rw [mem_Ico]
    rcases h with h | ⟨k, hk, rfl⟩
    · have := hB _ h
      omega
    · have := hB _ hk
      omega
  · intro m _ h
    refine h0 m fun h' => h ?_
    rw [mem_union, mem_image]
    rcases abs_choice m with e | e
    · exact .inl (e ▸ h')
    · exact .inr ⟨-m, e ▸ h', neg_neg m⟩

/-- The energy of the spectrum in the band of one harmonic. -/
private theorem sum_norm_unvoicedSpectrum_sq (hω : 0 < f.fundamental) {l : ℕ}
    (hl : l ∈ Icc 1 f.count) (hu : f.voiced l = false → (bins f.fundamental l (l + 1)).Nonempty →
      ∑ k ∈ bins f.fundamental l (l + 1), ‖noiseTransform u k‖ ^ 2 ≠ 0) :
    ∑ m ∈ bins f.fundamental l (l + 1), ‖unvoicedSpectrum u γ f m‖ ^ 2 =
      if f.voiced l = false then
        #(bins f.fundamental l (l + 1)) * (γ * f.amplitude l) ^ 2 else 0 := by
  have hS (m : ℤ) (hm : m ∈ bins f.fundamental l (l + 1)) : unvoicedSpectrum u γ f m =
      if f.voiced l = false then
        scaledNoise (noiseTransform u) f.fundamental γ (f.amplitude l) l m else 0 := by
    have h1 : m ∈ bins f.fundamental 1 (f.count + 1) := bins_subset _ hl hm
    have h2 : |m| = m := abs_of_pos (pos_of_mem_bins hω h1)
    simp only [unvoicedSpectrum, h2, harmonic_eq_of_mem_bins hm, h1, true_and]
  rw [sum_congr rfl fun m hm => by rw [hS m hm]]
  split_ifs with hv
  · exact sum_norm_scaledNoise_sq (hu hv) _ _
  · simp

/-- **The energy of a frame is exact.** It is that of the unvoiced harmonics, each with its squared
amplitude times the number of its bins. It needs two conditions: every unvoiced band that has a bin
has one where the transform of the noise is nonzero, and the last band ends below bin 128. -/
theorem sum_norm_unvoicedFrame_sq (hL : ⌈bandEdge f.fundamental (f.count + 1)⌉ ≤ 128)
    (hu : ∀ l ∈ Icc 1 f.count, f.voiced l = false → (bins f.fundamental l (l + 1)).Nonempty →
      ∑ k ∈ bins f.fundamental l (l + 1), ‖noiseTransform u k‖ ^ 2 ≠ 0) :
    ∑ n ∈ Ico (-128) 128, ‖unvoicedFrame u γ f n‖ ^ 2 =
      (∑ l ∈ Icc 1 f.count with f.voiced l = false,
        #(bins f.fundamental l (l + 1)) * (γ * f.amplitude l) ^ 2) / 128 := by
  have hP := ForMathlib.ZMod.sum_norm_sq_dft
    (𝓕⁻ fun k : ZMod 256 => unvoicedSpectrum u γ f (centeredBin k))
  rw [LinearEquiv.apply_symm_apply, ← sum_Ico_eq_sum_bin fun m => ‖unvoicedSpectrum u γ f m‖ ^ 2]
    at hP
  have hn : ∑ n ∈ Ico (-128) 128, ‖unvoicedFrame u γ f n‖ ^ 2 =
      ∑ k, ‖𝓕⁻ (fun k : ZMod 256 => unvoicedSpectrum u γ f (centeredBin k)) k‖ ^ 2 := by
    rw [sum_Ico_eq_sum_bin fun n => ‖unvoicedFrame u γ f n‖ ^ 2]
    simp only [unvoicedFrame, coe_bin]
  rw [hn]
  rcases le_or_gt f.fundamental 0 with hω | hω
  · have hS (m : ℤ) : unvoicedSpectrum u γ f m = 0 := by
      simp [unvoicedSpectrum, bins_eq_empty_of_nonpos hω (Nat.le_add_left 1 f.count)]
    simp only [hS, norm_zero, zero_pow two_ne_zero, sum_const_zero] at hP
    simp only [hS, bins_eq_empty_of_nonpos hω (Nat.le_succ _)]
    simpa using hP.symm
  have hhalf := sum_Ico_eq_two_mul (B := bins f.fundamental 1 (f.count + 1))
    (f := fun m => ‖unvoicedSpectrum u γ f m‖ ^ 2)
    (fun m hm => ⟨pos_of_mem_bins hω hm, by rw [bins, mem_Ico] at hm; omega⟩)
    (fun m => by rw [← conj_unvoicedSpectrum, RCLike.norm_conj])
    (fun m hm => by simp [unvoicedSpectrum, hm])
  rw [hhalf, sum_bins hω.le, show Ico 1 (f.count + 1) = Icc 1 f.count from rfl,
    sum_congr rfl fun l hl => sum_norm_unvoicedSpectrum_sq hω hl (hu l hl), ← sum_filter] at hP
  push_cast at hP
  linarith

/-- The condition on the noise can hold: the transform of a single impulse is one in every bin. -/
example (m : ℤ) : noiseTransform (Pi.single 0 1) m = 1 := by
  rw [noiseTransform, dtft_eq_sum (s := {0}) fun n hn => by
    simp [Pi.single_eq_of_ne (notMem_singleton.1 hn)]]
  norm_num [synthesisWindow]

/-! ### Overlap and add -/

/-- The unvoiced speech from the previous frame `p` and the current frame `c`, equation (126). The
frames are real by `conj_unvoicedFrame`. -/
@[expose] noncomputable def overlapAdd (p c : ℤ → ℝ) (n : ℤ) : ℝ :=
  (synthesisWindow n * p n + synthesisWindow (n - frameLength) * c (n - frameLength)) /
    (synthesisWindow n ^ 2 + synthesisWindow (n - frameLength) ^ 2)

private theorem synthesisWindow_sq_add_pos {n : ℤ} (h₀ : 0 ≤ n) (h : n ≤ frameLength) :
    0 < synthesisWindow n ^ 2 + synthesisWindow (n - frameLength) ^ 2 := by
  nlinarith [synthesisWindow_add h₀ h,
    sq_nonneg (synthesisWindow n - synthesisWindow (n - frameLength))]

/-- **Overlap and add undoes the window.** If both frames are windowed pieces of one signal `s`, the
result is `s`. -/
theorem overlapAdd_window (s : ℤ → ℝ) {n : ℤ} (h₀ : 0 ≤ n) (h : n ≤ frameLength) :
    overlapAdd (fun k => synthesisWindow k * s k)
      (fun k => synthesisWindow k * s (k + frameLength)) n = s n := by
  rw [overlapAdd, div_eq_iff (synthesisWindow_sq_add_pos h₀ h).ne', sub_add_cancel]
  ring

/-- **Overlap and add is the least squares estimate.** The squared distance of the two frames from
the windowed values of a sample `x` exceeds that of `overlapAdd p c n` by a multiple of the squared
difference. So where a window is not zero, no other value of the sample fits the two frames as well.
The estimate is due to Griffin and Lim, to whom the standard refers. -/
theorem overlapAdd_error_eq (p c : ℤ → ℝ) (x : ℝ) (n : ℤ) :
    (synthesisWindow n * x - p n) ^ 2 +
        (synthesisWindow (n - frameLength) * x - c (n - frameLength)) ^ 2 =
      (synthesisWindow n * overlapAdd p c n - p n) ^ 2 +
        (synthesisWindow (n - frameLength) * overlapAdd p c n - c (n - frameLength)) ^ 2 +
      (synthesisWindow n ^ 2 + synthesisWindow (n - frameLength) ^ 2) *
        (x - overlapAdd p c n) ^ 2 := by
  by_cases h : synthesisWindow n ^ 2 + synthesisWindow (n - frameLength) ^ 2 = 0
  · obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg_left (sq_nonneg _) (sq_nonneg _)).1 h
    simp [pow_eq_zero_iff two_ne_zero |>.1 h₁, pow_eq_zero_iff two_ne_zero |>.1 h₂]
  · have e : overlapAdd p c n * (synthesisWindow n ^ 2 + synthesisWindow (n - frameLength) ^ 2) =
        synthesisWindow n * p n + synthesisWindow (n - frameLength) * c (n - frameLength) :=
      div_mul_cancel₀ _ h
    linear_combination 2 * (x - overlapAdd p c n) * e

end Cslib.IMBE
