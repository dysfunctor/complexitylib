/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OneWorkTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Tactic.Degree
import CslibFrontier.Tactic.EncLen

/-!
# Linear-time frame stripping, frame-length capping, and 1-work-tape codecs

Shared linear-time streaming primitives used by the linear-time nondeterministic transcript
verifier:

1. A 2-state frame-stripping transducer (`stripFrames_inO`) that removes framing overhead from
   streams of constant-width tape operations.
2. A 6-state 1-work-tape machine (`checkMaxFrameLen_inO`) checking in linear time `O(cap + |raw|)`
   that every delimited frame in a bitstring has length at most `cap`, insulating downstream
   streaming passes from dishonest frame lengths.
3. Fixed 2-bit codecs (`encOptBool`, `encOptOptBool`, `encSign2`) and shared 1-work-tape segment
   helpers (`inputAt_of_drop`, `seg_readExp_mismatch`) used by both the work-tape and input-tape
   replay checkers.

## Main definitions

* `Cslib.Complexity.LinearNTIME.checkMaxFrameLen`: linear-time predicate verifying that every
  delimited frame in a bitstring has length at most `cap`.
* `Cslib.Complexity.LinearNTIME.encOptBool`, `Cslib.Complexity.LinearNTIME.encOptOptBool`,
  `Cslib.Complexity.LinearNTIME.encSign2`: fixed 2-bit encodings of tape symbols, writes, and head
  moves.

## Main results

* `Cslib.Complexity.LinearNTIME.stripFrames_inO`: strips framing from `encList encA xs` in linear
  time and space.
* `Cslib.Complexity.LinearNTIME.checkMaxFrameLen_encList_iff`: characterizes `checkMaxFrameLen`
  on `encList enc l` as a uniform element-length bound.
* `Cslib.Complexity.LinearNTIME.checkMaxFrameLen_inO`: linear-time `ComputableInOWithOutput`
  certificate
  for `checkMaxFrameLen`.

## Implementation notes

`checkFrameTM` copies the unary cap onto work-tape cells `0 .. cap - 1` (`capTape cap`) so the
work-tape head acts as a bounded unary counter during the single left-to-right scan over `raw`.
Whenever a frame-end delimiter `false` arrives, the head rewinds across at most the bits consumed
in that frame, giving a total amortized step count of `4 * cap + 2 * |raw| + 6` and space
`cap + 2`.
-/

public section

namespace Cslib.Complexity.LinearNTIME

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.OneWorkTape
open _root_.Turing.MultiTapeTM.Encodings

/-! ### Frame-stripping transducer and fixed-width flat list encoding -/

/-- 2-state transducer converting `encList encA xs` into `xs.flatMap encA` in linear time. -/
private def stripFramesT : Transducer Bool Bool where
  q₀ := false
  step q b := if q then (false, [b]) else (b, [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private lemma stripFramesT_run_frame_append (w rest : List Bool) :
    stripFramesT.run false (delimit w ++ rest) = w ++ stripFramesT.run false rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [delimit, List.cons_append, stripFramesT]
    exact congrArg (b :: ·) ih

private lemma stripFramesT_run_encList {α : Type} (encA : α ↪ List Bool) (xs : List α) :
    stripFramesT.run false (encList encA xs) = xs.flatMap (fun a => encA a) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [encList_cons, List.flatMap_cons]
    rw [stripFramesT_run_frame_append, ih]

/-- Strip delimiters from `encList encA xs`, producing `xs.flatMap encA` in linear time and
space. -/
lemma stripFrames_inO {α : Type} (encA : α ↪ List Bool) :
    ComputableInOWithOutput (fun xs : List α => xs.flatMap (fun a => encA a)) (encList encA) encBits
      (fun xs => (encList encA xs).length) (fun xs => (encList encA xs).length) :=
  (ComputableInDegree.of_transducer stripFramesT fun xs =>
    (stripFramesT_run_encList encA xs).symm).inO_one

/-! ### Shared 1-work-tape input-position helpers -/

/-- Normal form for `inputAt` at a valid 1-based position `1 ≤ p ≤ w.length + 1`. -/
private lemma inputAt_pos {w : List Bool} {p : ℕ} (hp : 1 ≤ p) (hle : p ≤ w.length + 1) :
    inputAt w (min p (w.length + 1)) = w[p - 1]? := by
  rw [Nat.min_eq_left hle, inputAt, ite_eq_right (by omega)]

/-- Advancing the input head by `1` moves `min pos (n + 1)` to `min (pos + 1) (n + 1)`. -/
lemma min_moveInputPosNat_one {n pos : ℕ} :
    min (moveInputPosNat n (min pos (n + 1)) 1) (n + 1) = min (pos + 1) (n + 1) := by
  simp only [moveInputPosNat, SignType.coe_one]
  omega

/-- Reading the next bit from `w.drop (pos - 1) = b :: rest` yields `some b` and advances the
remaining suffix to `rest`. -/
lemma inputAt_of_drop {w rest : List Bool} {pos : ℕ} {b : Bool}
    (hpos : 1 ≤ pos) (hdrop : w.drop (pos - 1) = b :: rest) :
    inputAt w (min pos (w.length + 1)) = some b ∧ w.drop pos = rest := by
  have hlt : pos - 1 < w.length := by
    by_contra h
    rw [List.drop_eq_nil_of_le (by omega)] at hdrop
    simp at hdrop
  refine ⟨?_, ?_⟩
  · rw [inputAt_pos hpos (by omega)]
    have hget : w[pos - 1]? = (w.drop (pos - 1))[0]? := by simp [List.getElem?_drop]
    rw [hget, hdrop]
    rfl
  · have htail : w.drop pos = (w.drop (pos - 1)).tail := by
      rw [List.tail_drop, Nat.sub_add_cancel hpos]
    rw [htail, hdrop]
    rfl

/-- Reaching an empty suffix `w.drop (pos - 1) = []` means the input head reads `none`. -/
lemma inputAt_of_drop_nil {w : List Bool} {pos : ℕ} (hdrop : w.drop (pos - 1) = []) :
    inputAt w (min pos (w.length + 1)) = none := by
  by_cases hpos : pos = 0
  · subst hpos
    simp [inputAt]
  · have hge : w.length ≤ pos - 1 := List.drop_eq_nil_iff.mp hdrop
    rw [Nat.min_eq_right (by omega), inputAt, ite_eq_right (by omega),
      Nat.add_sub_cancel, List.getElem?_eq_none le_rfl]

/-! ### Linear-time frame-length cap checker (6-state 1-work-tape TM) -/

private def checkMaxFrameLenAux (cap : ℕ) : Bool → ℕ → List Bool → Bool
  | _, _, [] => true
  | false, cur, true :: rest =>
    if cur < cap then checkMaxFrameLenAux cap true (cur + 1) rest else false
  | false, _, false :: rest => checkMaxFrameLenAux cap false 0 rest
  | true, cur, _ :: rest => checkMaxFrameLenAux cap false cur rest

/-- Pure predicate checking that every delimited frame in `raw` contains at most `cap` payload
bits. -/
def checkMaxFrameLen (cap : ℕ) (raw : List Bool) : Bool :=
  checkMaxFrameLenAux cap false 0 raw

private theorem checkMaxFrameLenAux_frame_append (cap : ℕ) (w rest : List Bool) :
    checkMaxFrameLenAux cap false 0 (delimit w ++ rest) =
      (decide (w.length ≤ cap) && checkMaxFrameLenAux cap false 0 rest) := by
  suffices h : ∀ (cur : ℕ) (u : List Bool), cur ≤ cap →
      checkMaxFrameLenAux cap false cur (delimit u ++ rest) =
        (decide (cur + u.length ≤ cap) && checkMaxFrameLenAux cap false 0 rest) by
    simpa only [zero_add] using h 0 w (Nat.zero_le cap)
  intro cur u
  induction u generalizing cur with
  | nil =>
    intro hcur
    simp only [delimit_nil, List.singleton_append, checkMaxFrameLenAux, List.length_nil, add_zero,
      hcur, decide_true, Bool.true_and]
  | cons b u ih =>
    intro hcur
    simp only [delimit_cons, List.cons_append, checkMaxFrameLenAux, List.length_cons]
    by_cases hlt : cur < cap
    · rw [ite_eq_left hlt]
      simpa only [Nat.add_right_comm cur 1 u.length, Nat.add_assoc] using
        ih (cur + 1) (by omega)
    · rw [ite_eq_right hlt]
      have hnot : ¬ cur + (u.length + 1) ≤ cap := by omega
      simp [hnot]

/-- On `encList enc l`, `checkMaxFrameLen cap` holds iff every element's codeword has length
`≤ cap`. -/
theorem checkMaxFrameLen_encList_iff {α : Type} (enc : α ↪ List Bool) (cap : ℕ)
    (l : List α) :
    checkMaxFrameLen cap (encList enc l) = true ↔ ∀ a ∈ l, (enc a).length ≤ cap := by
  induction l with
  | nil => simp [checkMaxFrameLen, checkMaxFrameLenAux]
  | cons a l ih =>
    rw [checkMaxFrameLen, encList_cons, checkMaxFrameLenAux_frame_append, Bool.and_eq_true,
      decide_eq_true_eq]
    change (enc a).length ≤ cap ∧ checkMaxFrameLen cap (encList enc l) = true ↔ _
    rw [ih]
    simp

private inductive CheckFrameState
  | capEven | capOdd | rewindCap | scanEven | scanOdd | rewindFrame
  deriving DecidableEq

private instance : Finite CheckFrameState :=
  Finite.of_injective
    (fun s : CheckFrameState => match s with
      | .capEven => (0 : Fin 6)
      | .capOdd => 1
      | .rewindCap => 2
      | .scanEven => 3
      | .scanOdd => 4
      | .rewindFrame => 5)
    (fun a b h => by cases a <;> cases b <;> first | rfl | (simp at h))

private def checkFrameAction : CheckFrameState → Option Bool → Option Bool →
    Action 1 Bool CheckFrameState
  | .capEven, some true, _ => ⟨1, fun _ => (some (some true), 1), none, some .capOdd⟩
  | .capEven, _, _ => ⟨1, fun _ => (none, -1), none, some .rewindCap⟩
  | .capOdd, _, _ => ⟨1, fun _ => (none, 0), none, some .capEven⟩
  | .rewindCap, _, some _ => ⟨0, fun _ => (none, -1), none, some .rewindCap⟩
  | .rewindCap, _, none => ⟨0, fun _ => (none, 1), none, some .scanEven⟩
  | .scanEven, none, _ => ⟨0, fun _ => (none, 0), some true, none⟩
  | .scanEven, some true, some _ => ⟨1, fun _ => (none, 1), none, some .scanOdd⟩
  | .scanEven, some true, none => ⟨0, fun _ => (none, 0), some false, none⟩
  | .scanEven, some false, _ => ⟨1, fun _ => (none, -1), none, some .rewindFrame⟩
  | .scanOdd, none, _ => ⟨0, fun _ => (none, 0), some true, none⟩
  | .scanOdd, some _, _ => ⟨1, fun _ => (none, 0), none, some .scanEven⟩
  | .rewindFrame, _, some _ => ⟨0, fun _ => (none, -1), none, some .rewindFrame⟩
  | .rewindFrame, _, none => ⟨0, fun _ => (none, 1), none, some .scanEven⟩

private def checkFrameTM : MultiTapeTM 1 Bool CheckFrameState :=
  MultiTapeTM.ofTr .capEven fun s i ws => checkFrameAction s i (ws 0)

private lemma checkFrameTM_tr (s : CheckFrameState) (i y : Option Bool) :
    checkFrameTM.tr s i (fun _ => y) = checkFrameAction s i y := by
  rw [checkFrameTM, MultiTapeTM.tr_ofTr]

private def capTape (cap : ℕ) : ℤ → Option Bool :=
  fun z => if 0 ≤ z ∧ z < cap then some true else none

/-- Input tape layout `delimit (encUnary cap) ++ raw` read by `checkFrameTM`. -/
private abbrev frameWord (cap : ℕ) (raw : List Bool) : List Bool :=
  delimit (encUnary cap) ++ raw

private lemma seg_step (cap : ℕ) {w : List Bool} {s₁ s₂ : Option CheckFrameState} {p₁ p₂ : ℕ}
    {t₁ t₂ : ℤ → Option Bool} {h₁ h₂ : ℤ} {o₁ o₂ : List Bool}
    (hstep : checkFrameTM.step (cfgAt w s₁ p₁ t₁ h₁ o₁) = cfgAt w s₂ p₂ t₂ h₂ o₂)
    (h₁_lo : -1 ≤ h₁) (h₁_hi : h₁ ≤ cap) (h₂_lo : -1 ≤ h₂) (h₂_hi : h₂ ≤ cap) :
    Seg checkFrameTM (cells cap) (cfgAt w s₁ p₁ t₁ h₁ o₁) (cfgAt w s₂ p₂ t₂ h₂ o₂) 1 :=
  Seg.single (cfgAt_mem_cells h₁_lo h₁_hi) hstep (cfgAt_mem_cells h₂_lo h₂_hi)

section FrameCap

variable (cap : ℕ) (raw : List Bool)

private lemma seg_copyCap :
    ∀ m ≤ cap,
      Seg checkFrameTM (cells cap)
        (cfgAt (frameWord cap raw) (some .capEven) (1 + 2 * m) (capTape m) (m : ℤ) [])
        (cfgAt (frameWord cap raw) (some .capEven) (1 + 2 * cap) (capTape cap) (cap : ℤ) [])
        (2 * (cap - m)) := by
  set w := frameWord cap raw
  intro m hm
  induction d : cap - m generalizing m with
  | zero =>
    have hmeq : m = cap := by omega
    subst hmeq
    exact Seg.refl (cfgAt_mem_cells (by omega) (by omega))
  | succ d ih =>
    have hm_lt : m < cap := by omega
    have hw_len : w.length = 2 * cap + 1 + raw.length := by enc_len [w, frameWord]
    -- Read the frame tag and payload bit of the `m`-th unary `1`.
    have hin1 : inputAt w (min (1 + 2 * m) (w.length + 1)) = some true := by
      rw [inputAt_pos (by omega) (by omega), Nat.add_sub_cancel_left]
      exact (getElem?_delimit_append (encUnary cap) raw (i := m)
        (by simp [encUnary_apply, hm_lt])).1
    have hin2 : inputAt w (min (1 + 2 * m + 1) (w.length + 1)) = some true := by
      rw [inputAt_pos (by omega) (by omega), Nat.add_sub_cancel, Nat.add_comm 1 (2 * m)]
      have h2 := (getElem?_delimit_append (encUnary cap) raw (i := m)
        (by simp [encUnary_apply, hm_lt])).2
      simpa [w, frameWord, encUnary_apply] using h2
    have hupd : Function.update (capTape m) (m : ℤ) (some true) = capTape (m + 1) := by
      funext z
      simp only [Function.update_apply, capTape]
      split_ifs <;> first | rfl | omega
    -- Write marker `some true` at cell `m` and advance past the unary bit pair.
    have hstep1 : checkFrameTM.step
        (cfgAt w (some .capEven) (1 + 2 * m) (capTape m) (m : ℤ) []) =
        cfgAt w (some .capOdd) (1 + 2 * m + 1) (capTape (m + 1)) ((m + 1 : ℕ) : ℤ) [] := by
      rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin1]
      simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_one]
      rw [hupd, Nat.min_eq_left (by omega), moveInputPosNat_one (by omega)]
      refine cfgAt_congr rfl ?_
      push_cast
      rfl
    have hstep2 : checkFrameTM.step
        (cfgAt w (some .capOdd) (1 + 2 * m + 1) (capTape (m + 1)) ((m + 1 : ℕ) : ℤ) []) =
        cfgAt w (some .capEven) (1 + 2 * (m + 1)) (capTape (m + 1)) ((m + 1 : ℕ) : ℤ) [] := by
      rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin2]
      simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_zero, add_zero]
      rw [Nat.min_eq_left (by omega), moveInputPosNat_one (by omega)]
      exact cfgAt_congr (by omega) rfl
    have h1 := seg_step cap hstep1 (by omega) (by omega) (by omega) (by omega)
    have h2 := seg_step cap hstep2 (by omega) (by omega) (by omega) (by omega)
    exact ((h1.trans h2).trans (ih (m + 1) (by omega) (by omega))).mono (by omega)

private lemma seg_rewind (st : CheckFrameState)
    (hst : st = .rewindCap ∨ st = .rewindFrame) (p : ℕ) :
    ∀ k ≤ cap,
      Seg checkFrameTM (cells cap)
        (cfgAt (frameWord cap raw) (some st) p (capTape cap) ((k : ℤ) - 1) [])
        (cfgAt (frameWord cap raw) (some .scanEven) p (capTape cap) 0 [])
        (k + 1) := by
  set w := frameWord cap raw
  intro k hk
  induction k with
  | zero =>
    have hcell : capTape cap ((0 : ℤ) - 1) = none := by simp [capTape]
    have hstep : checkFrameTM.step (cfgAt w (some st) p (capTape cap) ((0 : ℤ) - 1) []) =
        cfgAt w (some .scanEven) p (capTape cap) 0 [] := by
      rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hcell]
      rcases hst with rfl | rfl <;>
        · simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_one]
          rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
          exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) (by omega)
    exact seg_step cap hstep (by omega) (by omega) (by omega) (by omega)
  | succ k ih =>
    have hcell : capTape cap (((k + 1 : ℕ) : ℤ) - 1) = some true := by
      simp only [capTape]
      rw [ite_eq_left (by omega)]
    have hstep : checkFrameTM.step
        (cfgAt w (some st) p (capTape cap) (((k + 1 : ℕ) : ℤ) - 1) []) =
        cfgAt w (some st) p (capTape cap) ((k : ℤ) - 1) [] := by
      rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hcell]
      rcases hst with rfl | rfl <;>
        · simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_neg_one]
          rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
          refine cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) ?_
          push_cast
          omega
    exact ((seg_step cap hstep (by omega) (by omega) (by omega) (by omega)).trans
      (ih (by omega))).mono (by omega)

private lemma seg_scan :
    ∀ (rest : List Bool) (inBit : Bool) (cur : ℕ),
      cur ≤ cap →
      raw.drop (raw.length - rest.length) = rest →
      rest.length ≤ raw.length →
      ∃ (p' : ℕ) (h' : ℤ), -1 ≤ h' ∧ h' ≤ cap ∧
        Seg checkFrameTM (cells cap)
          (cfgAt (frameWord cap raw) (some (if inBit then .scanOdd else .scanEven))
            (2 * cap + 2 + (raw.length - rest.length)) (capTape cap) (cur : ℤ) [])
          (cfgAt (frameWord cap raw) none p' (capTape cap) h'
            [checkMaxFrameLenAux cap inBit cur rest])
          (2 * rest.length + cur + 2) := by
  set w := frameWord cap raw
  intro rest
  have hw_len : w.length = 2 * cap + 1 + raw.length := by enc_len [w, frameWord]
  induction rest with
  | nil =>
    -- End of input: emit `true` and halt.
    intro inBit cur hcur _ _
    have hin : inputAt w (min (2 * cap + 2 + (raw.length - 0)) (w.length + 1)) = none := by
      rw [Nat.sub_zero, inputAt_pos (by omega) (by omega)]
      exact List.getElem?_eq_none (by omega)
    refine ⟨2 * cap + 2 + raw.length, cur, by omega, by omega,
      (seg_step cap ?_ (by omega) (by omega) (by omega) (by omega)).mono (by omega)⟩
    simp only [List.length_nil, checkMaxFrameLenAux]
    rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin]
    cases inBit <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, checkFrameAction, List.nil_append,
          Option.toList_some, SignType.coe_zero, add_zero]
        rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
        exact cfgAt_congr (by omega) rfl
  | cons b rest ih =>
    intro inBit cur hcur hdrop hlen
    simp only [List.length_cons] at hdrop hlen ⊢
    set pos := 2 * cap + 2 + (raw.length - (rest.length + 1))
    have hpos_lt : pos ≤ w.length := by omega
    have hpos_next : pos + 1 = 2 * cap + 2 + (raw.length - rest.length) := by omega
    -- Locate the next input bit `b` inside `w`.
    have hin : inputAt w (min pos (w.length + 1)) = some b := by
      rw [inputAt_pos (by omega) (by omega)]
      have hidx : pos - 1 = (delimit (encUnary cap)).length + (raw.length - (rest.length + 1)) := by
        enc_len
      dsimp only [w, frameWord]
      rw [hidx, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      have hget : raw[raw.length - (rest.length + 1)]? =
          (raw.drop (raw.length - (rest.length + 1)))[0]? := by simp [List.getElem?_drop]
      rw [hget, hdrop]
      rfl
    have hdrop_next : raw.drop (raw.length - rest.length) = rest := by
      have hsub : raw.length - rest.length = raw.length - (rest.length + 1) + 1 := by omega
      rw [hsub, ← List.tail_drop, hdrop]
      rfl
    -- Case split on whether we are reading a delimiter tag (`inBit = false`) or payload bit.
    cases inBit
    · cases b
      · -- Delimiter `false`: end of frame, rewind the unary counter to `0`.
        have hstep : checkFrameTM.step (cfgAt w (some .scanEven) pos (capTape cap) (cur : ℤ) []) =
            cfgAt w (some .rewindFrame) (pos + 1) (capTape cap) ((cur : ℤ) - 1) [] := by
          rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin]
          simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_neg_one]
          rw [Nat.min_eq_left (by omega), moveInputPosNat_one hpos_lt]
          exact cfgAt_congr rfl (by omega)
        have hrew := seg_rewind cap raw .rewindFrame (Or.inr rfl) (pos + 1) cur hcur
        obtain ⟨p', h', h1, h2, hrest⟩ := ih false 0 (Nat.zero_le cap) hdrop_next (by omega)
        rw [← hpos_next] at hrest
        exact ⟨p', h', h1, h2, by
          simpa only [Bool.false_eq_true, ↓reduceIte, checkMaxFrameLenAux] using
            ((seg_step cap hstep (by omega) (by omega) (by omega) (by omega)).trans
              (hrew.trans hrest)).mono (by omega)⟩
      · -- Tag `true`: advance counter if `< cap`, otherwise reject immediately.
        by_cases hlt : cur < cap
        · have hcell : capTape cap (cur : ℤ) = some true := by
            simp only [capTape]
            rw [ite_eq_left (by omega)]
          have hstep : checkFrameTM.step
              (cfgAt w (some .scanEven) pos (capTape cap) (cur : ℤ) []) =
              cfgAt w (some .scanOdd) (pos + 1) (capTape cap) ((cur + 1 : ℕ) : ℤ) [] := by
            rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin, hcell]
            simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_one]
            rw [Nat.min_eq_left (by omega), moveInputPosNat_one hpos_lt]
            refine cfgAt_congr rfl ?_
            push_cast
            omega
          obtain ⟨p', h', h1, h2, hrest⟩ := ih true (cur + 1) (by omega) hdrop_next (by omega)
          rw [← hpos_next] at hrest
          exact ⟨p', h', h1, h2, by
            simpa only [Bool.false_eq_true, ↓reduceIte, checkMaxFrameLenAux, hlt] using
              ((seg_step cap hstep (by omega) (by omega) (by omega) (by omega)).trans
                hrest).mono (by omega)⟩
        · have hcell : capTape cap (cur : ℤ) = none := by
            simp only [capTape]
            rw [ite_eq_right (by omega)]
          refine ⟨pos, cur, by omega, by omega, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, checkMaxFrameLenAux, hlt]
          refine (seg_step cap ?_ (by omega) (by omega) (by omega) (by omega)).mono (by omega)
          rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin, hcell]
          simp only [checkFrameAction, List.nil_append, Option.toList_some, SignType.coe_zero,
            add_zero]
          rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
          exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) rfl
    · -- Payload bit (`scanOdd`): consume one bit without changing the counter.
      have hstep : checkFrameTM.step (cfgAt w (some .scanOdd) pos (capTape cap) (cur : ℤ) []) =
          cfgAt w (some .scanEven) (pos + 1) (capTape cap) (cur : ℤ) [] := by
        rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin]
        simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_zero,
          add_zero]
        rw [Nat.min_eq_left (by omega), moveInputPosNat_one hpos_lt]
      obtain ⟨p', h', h1, h2, hrest⟩ := ih false cur hcur hdrop_next (by omega)
      rw [← hpos_next] at hrest
      exact ⟨p', h', h1, h2, by
        simpa only [Bool.false_eq_true, ↓reduceIte, checkMaxFrameLenAux] using
          ((seg_step cap hstep (by omega) (by omega) (by omega) (by omega)).trans hrest).mono
            (by omega)⟩

end FrameCap

/-- `checkMaxFrameLen` is computable in linear time and space `O(cap + |raw|)`. -/
theorem checkMaxFrameLen_inO :
    ComputableInOWithOutput (fun p : ℕ × List Bool => checkMaxFrameLen p.1 p.2)
      (encProd encUnary encBits) encBool
      (fun p => (encProd encUnary encBits p).length)
      (fun p => (encProd encUnary encBits p).length) := by
  have hcomp : ComputableInTimeAndSpace (fun p : ℕ × List Bool => checkMaxFrameLen p.1 p.2)
      (encProd encUnary encBits) encBool
      (fun p => 4 * p.1 + 2 * p.2.length + 6) (fun p => p.1 + 2) := by
    refine ⟨1, CheckFrameState, inferInstance, checkFrameTM, fun ⟨cap, raw⟩ => ?_⟩
    set w := frameWord cap raw
    have hw_len : w.length = 2 * cap + 1 + raw.length := by enc_len [w, frameWord]
    -- Phase 1: align initial configuration and copy `cap` unary marks onto the work tape.
    have hinit : checkFrameTM.initCfg w = cfgAt w (some .capEven) 1 (capTape 0) 0 [] := by
      refine Cfg.ext rfl (Fin.ext (by simp [Cfg.init, cfgAt]))
        (funext fun i => funext fun z => by simp [Cfg.init, cfgAt, capTape])
        (funext fun i => by simp [Cfg.init, cfgAt]) rfl
    have hcopy := seg_copyCap cap raw 0 (Nat.zero_le cap)
    -- Phase 2: consume the terminating `false` of `delimit (encUnary cap)` and rewind to cell `0`.
    have hclose_in : inputAt w (min (1 + 2 * cap) (w.length + 1)) = some false := by
      rw [inputAt_pos (by omega) (by omega), Nat.add_sub_cancel_left]
      simpa only [w, frameWord, encUnary_apply, List.length_replicate] using
        getElem?_delimit_append_length (encUnary cap) raw
    have hclose : checkFrameTM.step
        (cfgAt w (some .capEven) (1 + 2 * cap) (capTape cap) (cap : ℤ) []) =
        cfgAt w (some .rewindCap) (2 * cap + 2) (capTape cap) ((cap : ℤ) - 1) [] := by
      rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hclose_in]
      simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_neg_one]
      rw [Nat.min_eq_left (by omega), moveInputPosNat_one (by omega)]
      exact cfgAt_congr (by omega) (by omega)
    have hrew := seg_rewind cap raw .rewindCap (Or.inl rfl) (2 * cap + 2) cap le_rfl
    -- Phase 3: scan `raw` against the unary cap tape and package time/space bounds.
    obtain ⟨p', h', -, -, hscan⟩ := seg_scan cap raw raw false 0 (Nat.zero_le cap)
      (by simp) le_rfl
    simp only [Nat.sub_self, add_zero, Bool.false_eq_true, ↓reduceIte] at hscan
    have htotal : Seg checkFrameTM (cells cap) (checkFrameTM.initCfg w)
        (cfgAt w none p' (capTape cap) h' [checkMaxFrameLen cap raw])
        (4 * cap + 2 * raw.length + 6) := by
      rw [hinit]
      have h1 : Seg checkFrameTM (cells cap)
          (cfgAt w (some .capEven) 1 (capTape 0) 0 [])
          (cfgAt w (some .capEven) (1 + 2 * cap) (capTape cap) (cap : ℤ) []) (2 * cap) := by
        simpa only [Nat.mul_zero, add_zero, Nat.sub_zero, Nat.cast_zero] using hcopy
      have h2 := seg_step cap hclose (by omega) (by omega) (by omega) (by omega)
      exact ((h1.trans h2).trans (hrew.trans hscan)).mono (by omega)
    obtain ⟨m, hm, hrun, hcells⟩ := htotal
    have hhalt : (checkFrameTM.runFrom (checkFrameTM.initCfg w) m).Halted := by
      rw [hrun]
      rfl
    change checkFrameTM.ComputesInTimeAndSpace w [checkMaxFrameLen cap raw]
      (4 * cap + 2 * raw.length + 6) (cap + 2)
    refine ⟨⟨m, hhalt, ?_⟩, runsInTime_of_halted ?_, runsInSpace_of_halted hhalt ?_⟩
    · rw [hrun]
      rfl
    · rw [runFrom_eq_of_halt _ _ hm hhalt]
      exact hhalt
    · simp only [MultiTapeNTM.RunPath.space, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      refine (spaceUsedByTape_le_card _ hcells).trans_eq ?_
      simp only [cells, Int.card_Icc]
      omega
  exact ComputableInOWithOutput.of_bounds hcomp 8 (fun _ => by enc_len) (fun _ => by enc_len)
    (fun _ => by enc_len)

/-! ### Fixed 2-bit codecs and shared expected-symbol mismatch rejection -/

/-- Fixed 2-bit encoding of `Option Bool`. -/
@[expose] def encOptBool : Option Bool → List Bool
  | none => [false, false]
  | some b => [true, b]

/-- Fixed 2-bit encoding of `Option (Option Bool)` (no-write, write-blank, write-0, write-1). -/
@[expose] def encOptOptBool : Option (Option Bool) → List Bool
  | none => [false, false]
  | some none => [false, true]
  | some (some false) => [true, false]
  | some (some true) => [true, true]

/-- Fixed 2-bit encoding of `SignType`. -/
@[expose] def encSign2 : SignType → List Bool
  | .zero => [false, false]
  | .pos => [true, false]
  | .neg => [true, true]

/-- Decode two bits into a work-tape write action `Option (Option Bool)`. -/
@[expose] def decodeWrt2 (b0 b1 : Bool) : Option (Option Bool) :=
  match b0, b1 with
  | false, false => none
  | false, true => some none
  | true, false => some (some false)
  | true, true => some (some true)

/-- Decode two bits into a head move `SignType`. -/
@[expose] def decodeMov2 (b0 b1 : Bool) : SignType :=
  if !b0 then .zero else if !b1 then .pos else .neg

/-- Injectivity of `encOptBool`. -/
lemma encOptBool_inj : Function.Injective encOptBool := by
  intro a b h
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> simp_all [encOptBool]

/-- Injectivity of `encOptOptBool`. -/
lemma encOptOptBool_inj : Function.Injective encOptOptBool := by
  intro a b h
  rcases a with _ | (_ | (_ | _)) <;> rcases b with _ | (_ | (_ | _)) <;>
    simp_all [encOptOptBool]

/-- Injectivity of `encSign2`. -/
lemma encSign2_inj : Function.Injective encSign2 := by
  intro a b h
  cases a <;> cases b <;> simp_all [encSign2]

/-- Shared two-bit expected-symbol mismatch rejection for `workTapeCheckTM` and `inTapeCheckTM`. -/
lemma seg_readExp_mismatch {Q : Type} {M : MultiTapeTM 1 Bool Q}
    {act : Q → Option Bool → Option Bool → Action 1 Bool Q}
    (htr : ∀ s i y, M.tr s i (fun _ => y) = act s i y)
    {w : List Bool} {S : Finset ℤ} {pos : ℕ} {tape : ℤ → Option Bool} {h : ℤ}
    {s0 s1 : Q} {exp : Option Bool} {e0 e1 : Bool}
    (hmem : h ∈ S) (he_eq : encOptBool exp = [e0, e1])
    (hin0 : inputAt w (min pos (w.length + 1)) = some e0)
    (hin1 : inputAt w (min (pos + 1) (w.length + 1)) = some e1)
    (hact0_none : exp = none →
      act s0 (some false) (tape h) = ⟨0, fun _ => (none, 0), some false, none⟩)
    (hact0_some : act s0 (some true) (tape h) = ⟨1, fun _ => (none, 0), none, some s1⟩)
    (hact1_some : ∀ b, exp = some b →
      act s1 (some b) (tape h) = ⟨0, fun _ => (none, 0), some false, none⟩) :
    ∃ p' : ℕ, Seg M S
      (cfgAt w (some s0) pos tape h [])
      (cfgAt w none p' tape h [false]) 2 := by
  rcases exp with _ | b
  · simp only [encOptBool, List.cons.injEq, and_true] at he_eq
    obtain ⟨rfl, rfl⟩ := he_eq
    have hst0 : M.step (cfgAt w (some s0) pos tape h []) = cfgAt w none pos tape h [false] := by
      rw [step_cfgAt htr, hin0, hact0_none rfl]
      simp only [SignType.coe_zero, add_zero, List.nil_append, Option.toList_some]
      rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
      exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) rfl
    exact ⟨pos, (Seg.single hmem hst0 hmem).mono (by omega)⟩
  · simp only [encOptBool, List.cons.injEq, and_true] at he_eq
    obtain ⟨rfl, rfl⟩ := he_eq
    have hst0 : M.step (cfgAt w (some s0) pos tape h []) =
        cfgAt w (some s1) (pos + 1) tape h [] := by
      rw [step_cfgAt htr, hin0, hact0_some]
      simp only [SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
      exact cfgAt_congr min_moveInputPosNat_one rfl
    have hst1 : M.step (cfgAt w (some s1) (pos + 1) tape h []) =
        cfgAt w none (pos + 1) tape h [false] := by
      rw [step_cfgAt htr, hin1, hact1_some b rfl]
      simp only [SignType.coe_zero, add_zero, List.nil_append, Option.toList_some]
      rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
      exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) rfl
    exact ⟨pos + 1, (Seg.single hmem hst0 hmem).trans (Seg.single hmem hst1 hmem)⟩

end Cslib.Complexity.LinearNTIME
