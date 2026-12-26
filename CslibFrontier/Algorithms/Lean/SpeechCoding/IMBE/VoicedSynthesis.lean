/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Voiced speech synthesis in the IMBE vocoder

IMBE is the full-rate speech coder of Project 25 digital radio. Its decoder makes the voiced part of
the speech as a sum of cosines, one for every harmonic of the fundamental frequency. A frame has 160
samples, and the parameters of a harmonic change from frame to frame. There are two ways to pass
from the parameters of the previous frame to those of the current one. The first adds two cosines
with constant parameters, one fading out and one fading in. The second is a single cosine whose
amplitude and frequency move along straight lines. It is used for the first seven harmonics if the
fundamental changes by less than a tenth. A small correction of the frequency makes its phase end at
the phase of the current frame.

This file proves that the correction does this, that no smaller one does, and that the voiced signal
of one frame continues into that of the next, in whichever way each harmonic is made.

The parameters and samples are real numbers. The phases of the current frame are given, as the
standard makes them in part from a noise sequence. The unvoiced part of the speech is not included.

## Main definitions

* `Cslib.IMBE.freqShift`: the correction of the frequency, equation (138) of the standard.
* `Cslib.IMBE.turns`: the floor in this equation. It is a `round`, by `turns_eq_round`.
* `Cslib.IMBE.synthesisWindow`: the synthesis window of Annex I, as a formula.
* `Cslib.IMBE.voicedHarmonic`: the signal of one harmonic, equations (130) to (138).
* `Cslib.IMBE.voicedSpeech`: the voiced signal of a frame, equation (127).

## Main results

* `Cslib.IMBE.phaseTrack_freqShift`: the phase ends at that of the current frame, up to whole turns.
* `Cslib.IMBE.abs_freqShift_le_of_phaseTrack_eq`: no smaller correction does this.
* `Cslib.IMBE.freqShift_mul_frameLength`: the correction makes up the change of the phase offset
  (140), up to whole turns.
* `Cslib.IMBE.synthesisWindow_add`: the windows of consecutive frames add up to one.
* `Cslib.IMBE.voicedSpeech_frameLength`: the voiced signal of one frame, continued to its end, is
  the first sample of the next.

## References

* [TIA, *Project 25 Vocoder Description*][TIA102BABA], §11.3, pp. 60–62, and Annex I, pp. 95–96
-/

public section

namespace Cslib.IMBE

open Finset Real

/-! ### The interpolated phase -/

/-- The number of samples in a frame, `N` in the standard. -/
@[expose] def frameLength : ℕ := 160

/-- The parameters of one harmonic in one frame. -/
structure HarmonicParams where
  /-- The spectral amplitude. -/
  amplitude : ℝ
  /-- The phase at the end of the frame, in radians. -/
  phase : ℝ
  /-- The frequency in radians per sample: the fundamental times the number of the harmonic. -/
  freq : ℝ
  /-- Whether the harmonic is voiced. -/
  voiced : Bool

/-- The difference between the phase of the current frame `c` and the phase that the previous frame
`p` reaches at the mean of the two frequencies, equation (137). -/
@[expose] noncomputable def phaseGap (p c : HarmonicParams) : ℝ :=
  c.phase - p.phase - (p.freq + c.freq) * frameLength / 2

/-- The number of whole turns in the difference of the phases, rounded to the nearest: the floor in
equation (138). -/
@[expose] noncomputable def turns (p c : HarmonicParams) : ℤ :=
  ⌊(phaseGap p c + π) / (2 * π)⌋

/-- The correction of the frequency, equation (138). -/
@[expose] noncomputable def freqShift (p c : HarmonicParams) : ℝ :=
  1 / frameLength * (phaseGap p c - 2 * π * turns p c)

/-- The phase at time `t` when the frequency goes from that of `p` to that of `c` along a straight
line and is corrected by `δ`, equation (136). -/
@[expose] noncomputable def phaseTrack (p c : HarmonicParams) (δ t : ℝ) : ℝ :=
  p.phase + (p.freq + δ) * t + (c.freq - p.freq) * t ^ 2 / (2 * frameLength)

/-- The phase starts at that of the previous frame. -/
theorem phaseTrack_zero (p c : HarmonicParams) (δ : ℝ) : phaseTrack p c δ 0 = p.phase := by
  simp [phaseTrack]

private theorem frameLength_pos : (0 : ℝ) < frameLength := by norm_num [frameLength]

/-- The end of the phase, for any correction. -/
theorem phaseTrack_frameLength (p c : HarmonicParams) (δ : ℝ) :
    phaseTrack p c δ frameLength = c.phase - (phaseGap p c - δ * frameLength) := by
  have := frameLength_pos.ne'
  rw [phaseTrack, phaseGap]
  field_simp
  ring

/-- The whole turns are the nearest integer to the difference of the phases in turns. -/
theorem turns_eq_round (p c : HarmonicParams) : turns p c = round (phaseGap p c / (2 * π)) := by
  rw [turns, round_eq, add_div, div_mul_cancel_right₀ pi_ne_zero, one_div]

private theorem freqShift_mul (p c : HarmonicParams) :
    freqShift p c * frameLength = phaseGap p c - turns p c * (2 * π) := by
  rw [freqShift, one_div, mul_right_comm, inv_mul_cancel₀ frameLength_pos.ne', one_mul, mul_comm]

/-- With the correction (138) the phase ends at that of the current frame, up to whole turns. -/
theorem phaseTrack_freqShift (p c : HarmonicParams) :
    phaseTrack p c (freqShift p c) frameLength = c.phase - turns p c * (2 * π) := by
  rw [phaseTrack_frameLength, freqShift_mul, sub_sub_cancel]

private theorem abs_sub_turns (g : ℝ) (k : ℤ) :
    |g - k * (2 * π)| = |g / (2 * π) - k| * (2 * π) := by
  rw [← abs_of_pos two_pi_pos, ← abs_mul, abs_of_pos two_pi_pos, sub_mul,
    div_mul_cancel₀ g two_pi_pos.ne']

/-- The correction moves the phase by at most half a turn over the frame. -/
theorem abs_freqShift_le (p c : HarmonicParams) : |freqShift p c| * frameLength ≤ π := by
  rw [← abs_of_pos frameLength_pos, ← abs_mul, freqShift_mul, abs_sub_turns, turns_eq_round]
  linarith [mul_le_mul_of_nonneg_right (abs_sub_round (phaseGap p c / (2 * π))) two_pi_pos.le]

/-- No smaller correction makes the phase end at that of the current frame, up to whole turns. -/
theorem abs_freqShift_le_of_phaseTrack_eq {p c : HarmonicParams} {δ : ℝ} {k : ℤ}
    (h : phaseTrack p c δ frameLength = c.phase + k * (2 * π)) : |freqShift p c| ≤ |δ| := by
  have hδ : δ * frameLength = phaseGap p c - (-k : ℤ) * (2 * π) := by
    rw [phaseTrack_frameLength] at h
    push_cast
    linarith
  refine le_of_mul_le_mul_right ?_ frameLength_pos
  rw [← abs_of_pos frameLength_pos, ← abs_mul, ← abs_mul, freqShift_mul, hδ, abs_sub_turns,
    abs_sub_turns, turns_eq_round]
  exact mul_le_mul_of_nonneg_right (round_le _ _) two_pi_pos.le

/-- The phases of the standard are a part `ψ`, which advances at the mean frequency by (139), plus
an offset (140). The correction makes up the change of the offset, reduced by whole turns to the
interval from `-π` to `π`. In particular it is zero if the offset does not change. -/
theorem freqShift_mul_frameLength {p c : HarmonicParams} {ψ a b : ℝ} (hp : p.phase = ψ + a)
    (hc : c.phase = ψ + (p.freq + c.freq) * frameLength / 2 + b) :
    freqShift p c * frameLength = toIcoMod two_pi_pos (-π) (b - a) := by
  have e : phaseGap p c = b - a := by rw [phaseGap, hp, hc]; ring
  rw [freqShift_mul, turns, e, toIcoMod, toIcoDiv_eq_floor, sub_neg_eq_add, zsmul_eq_mul]

/-! ### One harmonic -/

/-- The synthesis window of Annex I: one up to 55 samples from the center, then a straight line to
zero at 105 samples. -/
@[expose] noncomputable def synthesisWindow (n : ℤ) : ℝ :=
  max 0 (min 1 ((105 - |(n : ℝ)|) / 50))

/-- The windows of consecutive frames add up to one. -/
theorem synthesisWindow_add {n : ℤ} (h₀ : 0 ≤ n) (h : n ≤ frameLength) :
    synthesisWindow n + synthesisWindow (n - frameLength) = 1 := by
  have h₀' : (0 : ℝ) ≤ n := by exact_mod_cast h₀
  have h' : (n : ℝ) ≤ 160 := by exact_mod_cast h
  simp only [synthesisWindow, frameLength]
  push_cast
  rw [abs_of_nonneg h₀', abs_of_nonpos (by linarith)]
  rcases le_total (n : ℝ) 55 with h₁ | h₁
  · rw [min_eq_left (by linarith), max_eq_right zero_le_one, max_eq_left, add_zero]
    exact (min_le_right _ _).trans (by linarith)
  · rcases le_total (n : ℝ) 105 with h₂ | h₂
    · rw [min_eq_right (by linarith), min_eq_right (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring
    · rw [max_eq_left ((min_le_right _ _).trans (by linarith)), min_eq_left (by linarith),
        max_eq_right zero_le_one, zero_add]

private theorem window_values : synthesisWindow 0 = 1 ∧ synthesisWindow (-frameLength) = 0 ∧
    synthesisWindow frameLength = 0 := by
  norm_num [synthesisWindow, frameLength]

/-- The windowed cosine of one frame, with time `n` counted from the end of the frame. It is zero if
the harmonic is unvoiced. -/
@[expose] noncomputable def windowedCosine (h : HarmonicParams) (n : ℤ) : ℝ :=
  if h.voiced then synthesisWindow n * h.amplitude * cos (h.freq * n + h.phase) else 0

/-- One harmonic of the voiced signal, from the previous frame `p` and the current frame `c`. If it
is voiced in both and `smooth` holds, it is one cosine, (134) to (138). Otherwise it is the sum of
the windowed cosines of the two frames, (130) to (133). -/
@[expose] noncomputable def voicedHarmonic (smooth : Prop) [Decidable smooth]
    (p c : HarmonicParams) (n : ℤ) : ℝ :=
  if p.voiced ∧ c.voiced ∧ smooth then
    (p.amplitude + n / frameLength * (c.amplitude - p.amplitude)) *
      cos (phaseTrack p c (freqShift p c) n)
  else windowedCosine p n + windowedCosine c (n - frameLength)

/-- At the start of the frame only the previous frame counts. -/
theorem voicedHarmonic_zero (smooth : Prop) [Decidable smooth] (p c : HarmonicParams) :
    voicedHarmonic smooth p c 0 = windowedCosine p 0 := by
  unfold voicedHarmonic
  split_ifs with h
  · simp [phaseTrack_zero, windowedCosine, window_values, h.1]
  · simp [windowedCosine, window_values]

/-- At the end of the frame only the current frame counts. -/
theorem voicedHarmonic_frameLength (smooth : Prop) [Decidable smooth] (p c : HarmonicParams) :
    voicedHarmonic smooth p c frameLength = windowedCosine c 0 := by
  unfold voicedHarmonic
  split_ifs with h
  · rw [Int.cast_natCast, phaseTrack_freqShift, cos_sub_int_mul_two_pi,
      div_self frameLength_pos.ne']
    simp [windowedCosine, window_values, h.2.1]
  · simp [windowedCosine, window_values]

/-! ### All harmonics -/

/-- The parameters of a frame that the synthesis uses. -/
structure SynthesisFrame where
  /-- The fundamental frequency in radians per sample. -/
  fundamental : ℝ
  /-- The number of harmonics. -/
  count : ℕ
  /-- The spectral amplitudes. -/
  amplitude : ℕ → ℝ
  /-- The phases at the end of the frame. -/
  phase : ℕ → ℝ
  /-- The voicing decisions. -/
  voiced : ℕ → Bool

/-- The parameters of harmonic `l`. A harmonic that the frame does not have is unvoiced, so its
amplitude, which the standard sets to zero in (128) and (129), is not used. -/
@[expose] noncomputable def SynthesisFrame.harmonic (f : SynthesisFrame) (l : ℕ) :
    HarmonicParams where
  amplitude := f.amplitude l
  phase := f.phase l
  freq := f.fundamental * l
  voiced := f.voiced l && decide (l ≤ f.count)

/-- The voiced signal of the current frame `c` after the previous frame `p`, equation (127). -/
@[expose] noncomputable def voicedSpeech (p c : SynthesisFrame) (n : ℤ) : ℝ :=
  open scoped Classical in
  ∑ l ∈ Icc 1 (max p.count c.count),
    2 * voicedHarmonic (l < 8 ∧ |c.fundamental - p.fundamental| < 0.1 * c.fundamental)
      (p.harmonic l) (c.harmonic l) n

private theorem sum_windowedCosine (f : SynthesisFrame) {L : ℕ} (hL : f.count ≤ L) :
    ∑ l ∈ Icc 1 L, 2 * windowedCosine (f.harmonic l) 0 =
      ∑ l ∈ Icc 1 f.count, 2 * windowedCosine (f.harmonic l) 0 := by
  refine (sum_subset (Icc_subset_Icc_right hL) fun l hl hl' => ?_).symm
  have : ¬ l ≤ f.count := fun h => hl' (mem_Icc.mpr ⟨(mem_Icc.mp hl).1, h⟩)
  simp [windowedCosine, SynthesisFrame.harmonic, this]

/-- **The voiced signal joins between frames.** The formula of one frame, continued to its end, is
the first sample of the next frame. The frames may differ in all parameters, also in the number of
harmonics. -/
theorem voicedSpeech_frameLength (p c d : SynthesisFrame) :
    voicedSpeech p c frameLength = voicedSpeech c d 0 := by
  simp only [voicedSpeech, voicedHarmonic_frameLength, voicedHarmonic_zero]
  rw [sum_windowedCosine c (le_max_right _ _), sum_windowedCosine c (le_max_left _ _)]

end Cslib.IMBE
