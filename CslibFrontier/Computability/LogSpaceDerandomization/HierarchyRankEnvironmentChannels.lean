/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyRankEnvironmentWords

/-!
# Words of moves with wraps, channel by channel

A word of steps with wraps moves every channel of an environment on its own, and it fits a tuple of
identifiers if it fits every channel at its identifier. The part of a channel reads only this
channel, its side and its identifier. For the pair of a source and a terminal, the source is needed
only for the channel of its role, the terminal only for the channel of its role, and the other
channels need no identifier.

## Main definitions

* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.channelWord`: a channel moved by
  a word.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.ChannelFits`: a word fits a
  channel at an identifier.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.PairFits`: a word fits a pair of
  identifiers.

## Main results

* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.wordMove_apply`: a word moves
  every channel on its own.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.wordFits_iff`: a word fits if it
  fits every channel.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.wordFits_pair_iff`: the parts of
  the source, of the terminal and of the other channels.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability RotationMap Matrix Cslib.LogSpaceDerandomization
  Cslib.LogSpaceDerandomization.HierarchyParams

variable {P J : ℕ}

/-- A step with a wrap vector. -/
abbrev WrappedStep (J : ℕ) : Type := Step J × (Fin 4 → ℤ)

/-- Channel `j` of side `L` after a step with a wrap: it is moved if the step is a move of it. -/
@[expose] def channelStep (L : ℕ) (j : Fin J) (A : FrameChannel P 4 1) :
    WrappedStep J → FrameChannel P 4 1
  | (.inl (.inl ⟨i, k⟩, b), z) =>
    if i = j then
      variantMove L (signedMove (affineGenerator 4 k) b).1
        (signedMove (affineGenerator 4 k) b).2 z A
    else A
  | _ => A

/-- Channel `j` of side `L` after a word of steps with wraps. -/
@[expose] def channelWord (L : ℕ) (j : Fin J) (l : List (WrappedStep J)) (A : FrameChannel P 4 1) :
    FrameChannel P 4 1 :=
  l.foldl (channelStep L j) A

/-- The test of channel `j` for a step with a wrap: a move of this channel has to keep the
identifier `y` in the box of side `L`, and a step that moves no channel has no wrap. -/
@[expose] def StepFits (L : ℕ) (j : Fin J) (y : ZMod P) (A : FrameChannel P 4 1) :
    WrappedStep J → Prop
  | (.inl (.inl ⟨i, k⟩, b), z) =>
    i = j → IsValidWrap L (signedMove (affineGenerator 4 k) b).1
      (signedMove (affineGenerator 4 k) b).2 z (A.eval y)
  | (_, z) => z = 0

/-- The test of channel `j` for a word of steps with wraps. -/
@[expose] def ChannelFits (L : ℕ) (j : Fin J) (y : ZMod P) :
    List (WrappedStep J) → FrameChannel P 4 1 → Prop
  | [], _ => True
  | e :: l, A => StepFits L j y A e ∧ ChannelFits L j y l (channelStep L j A e)

/-- The word of the steps `w` with the wraps `z`. -/
@[expose] def wrappedWord {n : ℕ} (w : Fin n → Step J) (z : Fin n → Fin 4 → ℤ) :
    List (WrappedStep J) :=
  List.ofFn fun i ↦ (w i, z i)

private theorem componentStepPerm_fst (L : Fin J → ℕ) (e : Step J) (z : Fin 4 → ℤ)
    (A : ComponentSpace 4 1 fun _ : Fin J ↦ P) (j : Fin J) :
    (componentStepPerm L e z A).1 j = channelStep (L j) j (A.1 j) (e, z) := by
  rcases e with ⟨⟨i, k⟩ | k, b⟩ | d
  · by_cases h : i = j
    · subst h
      simp [componentStepPerm, channelStep]
    · simp [componentStepPerm, channelStep, h, Function.update_of_ne (Ne.symm h)]
  · cases b <;> simp [componentStepPerm, channelStep]
  · rfl

private theorem componentWordPerm_fst (L : Fin J → ℕ) {n : ℕ} (w : Fin n → Step J)
    (z : Fin n → Fin 4 → ℤ) (A : ComponentSpace 4 1 fun _ : Fin J ↦ P) (j : Fin J) :
    (componentWordPerm L w z A).1 j = channelWord (L j) j (wrappedWord w z) (A.1 j) := by
  induction n generalizing A with
  | zero => simp [componentWordPerm, channelWord, wrappedWord]
  | succ n ih =>
    rw [componentWordPerm, Equiv.trans_apply, ih, componentStepPerm_fst]
    simp [channelWord, wrappedWord, List.ofFn_succ]

private theorem isValidComponentStep_iff_forall [Nonempty (Fin J)] (L : Fin J → ℕ)
    (y : Fin J → ZMod P) (e : Step J) (z : Fin 4 → ℤ)
    (A : ComponentSpace 4 1 fun _ : Fin J ↦ P) :
    IsValidComponentStep L y e z A ↔ ∀ j, StepFits (L j) j (y j) (A.1 j) (e, z) := by
  rcases e with ⟨⟨i, k⟩ | k, b⟩ | d
  · simp [IsValidComponentStep, StepFits]
  · simp [IsValidComponentStep, StepFits]
  · simp [IsValidComponentStep, StepFits]

private theorem isValidComponentWord_iff_forall [Nonempty (Fin J)] (L : Fin J → ℕ)
    (y : Fin J → ZMod P) {n : ℕ} (w : Fin n → Step J) (z : Fin n → Fin 4 → ℤ)
    (A : ComponentSpace 4 1 fun _ : Fin J ↦ P) :
    IsValidComponentWord L y w z A ↔
      ∀ j, ChannelFits (L j) j (y j) (wrappedWord w z) (A.1 j) := by
  induction n generalizing A with
  | zero => simp [IsValidComponentWord, ChannelFits, wrappedWord]
  | succ n ih =>
    rw [IsValidComponentWord, isValidComponentStep_iff_forall, ih, ← forall_and]
    simp [ChannelFits, wrappedWord, List.ofFn_succ, componentStepPerm_fst]

/-- **A word moves every channel on its own.** -/
theorem wordMove_apply (L : Fin J → ℕ) {n : ℕ} (w : Fin n → Step J) (z : Fin n → Fin 4 → ℤ)
    (σ : Environment P J) (j : Fin J) :
    wordMove L w z σ j = channelWord (L j) j (wrappedWord w z) (σ j) :=
  componentWordPerm_fst L w z (σ, 0) j

/-- **A word fits if it fits every channel at its identifier.** -/
theorem wordFits_iff [Nonempty (Fin J)] (L : Fin J → ℕ) (y : Fin J → ZMod P) {n : ℕ}
    (w : Fin n → Step J) (z : Fin n → Fin 4 → ℤ) (σ : Environment P J) :
    WordFits L y w z σ ↔ ∀ j, ChannelFits (L j) j (y j) (wrappedWord w z) (σ j) :=
  isValidComponentWord_iff_forall L y w z (σ, 0)

/-- The test of a word for the identifiers `a` of the source `s` and `b` of the terminal `t`: the
channels `s` and `t` at the sides `Ls` and `Lt`, and every other channel at the side `P` and the
identifier zero. -/
@[expose] def PairFits (s t : Fin J) (Ls Lt : ℕ) (a b : ZMod P) (l : List (WrappedStep J))
    (σ : Environment P J) : Prop :=
  ChannelFits Ls s a l (σ s) ∧ ChannelFits Lt t b l (σ t) ∧
    ∀ j, j ≠ s → j ≠ t → ChannelFits P j 0 l (σ j)

/-- **The tests of a pair of identifiers.** The identifier `a` of the source is read only with the
channel `s`, the identifier `b` of the terminal only with the channel `t`, and the other channels
are tested at the side `P` and the identifier zero. -/
theorem wordFits_pair_iff [Fact P.Prime] {s t : Fin J} (hst : s ≠ t) (Ls Lt : ℕ) (a b : ZMod P)
    {n : ℕ} (w : Fin n → Step J) (z : Fin n → Fin 4 → ℤ) (σ : Environment P J) :
    WordFits (pairSide (P := P) s t Ls Lt) (pairId s t a b) w z σ ↔
      PairFits s t Ls Lt a b (wrappedWord w z) σ := by
  have : Nonempty (Fin J) := ⟨s⟩
  rw [wordFits_iff, PairFits]
  refine ⟨fun h ↦ ⟨?_, ?_, fun j hs ht ↦ ?_⟩, fun ⟨hs, ht, h⟩ j ↦ ?_⟩
  · simpa [pairSide, pairId] using h s
  · simpa [pairSide, pairId, hst.symm] using h t
  · simpa [pairSide, pairId, hs, ht] using h j
  · by_cases hjs : j = s
    · subst hjs
      simpa [pairSide, pairId] using hs
    · by_cases hjt : j = t
      · subst hjt
        simpa [pairSide, pairId, hjs] using ht
      · simpa [pairSide, pairId, hjs, hjt] using h j hjs hjt

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
