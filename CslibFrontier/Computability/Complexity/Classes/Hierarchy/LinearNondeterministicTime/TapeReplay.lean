/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LinearNondeterministicTime.FrameCheck
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.WordTape
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.FixedWidth
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Ring

/-!
# Linear-time 1-work-tape replay checkers for work tapes and the input tape

Constructs native 1-work-tape Turing machines (`OneWorkTape.Seg`) that verify a stream of
single-tape operations in linear time with zero `log T` factor:

1. **Work-tape replay (`simWorkTape_inO`):** strips framing from `encList encWorkOp ops` into a
   flat 6-bit stream of `(expectedRead, writeAct, headMove)` records and replays them directly on
   a single work tape in `O(|ops|)` time.
2. **Input-tape replay (`simInTape_inO`):** strips framing from `encList encInOp ops` into a flat
   4-bit stream of `(expectedRead, inputMove)` records, copies the read-only input word `raw` onto
   work-tape cells `1 .. |raw|`, and replays `ops` while tracking the left sentinel with a 1-bit
   control flag in `O(|raw| + |ops|)` time.

## Main definitions

* `Cslib.Complexity.LinearNTIME.applyWorkWrite`: applies an optional write action at a head
  position.
* `Cslib.Complexity.LinearNTIME.WorkOp`, `Cslib.Complexity.LinearNTIME.encWorkOp`,
  `Cslib.Complexity.LinearNTIME.simWorkTape`: work-tape operation record, 6-bit encoding, and
  reference semantics.
* `Cslib.Complexity.LinearNTIME.InOp`, `Cslib.Complexity.LinearNTIME.encInOp`,
  `Cslib.Complexity.LinearNTIME.simInTape`, `Cslib.Complexity.LinearNTIME.nextInPos`: input-tape
  operation record, 4-bit encoding, reference semantics, and one-step head update.

## Main results

* `Cslib.Complexity.LinearNTIME.simWorkTape_inO`: linear-time `ComputableInOWithOutput` certificate
  for
  work-tape replay.
* `Cslib.Complexity.LinearNTIME.simInTape_inO`: linear-time `ComputableInOWithOutput` certificate
  for
  input-tape replay.

## Implementation notes

Each checker converts its delimited list of operations into an unframed fixed-width stream via
`stripFrames_inO` before invoking the native 1-work-tape machine. On the input tape, `raw` is
copied to positive cells `1 .. |raw|` with blank sentinels at `0` and `|raw| + 1`; a 1-bit state
flag `atLeft` distinguishes the left sentinel `0` from the right sentinel `|raw| + 1` so rightward
movement off `0` advances to cell `1` while rightward movement at `|raw| + 1` stays clamped.
-/

public section

namespace Cslib.Complexity.LinearNTIME

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.OneWorkTape
open _root_.Turing.MultiTapeTM.Encodings

/-! ### Fixed-width flat list encoding -/

/-- Fixed-width flat list encoding `xs ↦ xs.flatMap encA`, injective whenever every codeword has
constant positive length `w`. -/
private def encFlatList {α : Type} (encA : α ↪ List Bool) (w : ℕ) (hw : 0 < w)
    (hlen : ∀ a, (encA a).length = w) : List α ↪ List Bool :=
  ⟨fun xs => xs.flatMap fun a => encA a,
    List.flatMap_injective_of_forall_length_eq hw hlen encA.injective⟩

private lemma length_encFlatList {α : Type} (encA : α ↪ List Bool) (w : ℕ) (hw : 0 < w)
    (hlen : ∀ a, (encA a).length = w) (xs : List α) :
    (encFlatList encA w hw hlen xs).length = w * xs.length :=
  (List.length_flatMap_of_forall_length_eq fun a _ => hlen a).trans (Nat.mul_comm _ _)

/-! ### Work-tape operation stream and linear 1-work-tape replay checker -/

/-- Apply an optional write action `wrt` to `tape` at head position `h`. -/
@[expose] def applyWorkWrite (tape : ℤ → Option Bool) (h : ℤ) :
    Option (Option Bool) → (ℤ → Option Bool)
  | none => tape
  | some v => Function.update tape h v

/-- One step's action on a single work tape. -/
structure WorkOp where
  /-- Expected symbol under the work-tape head before writing. -/
  exp : Option Bool
  /-- Optional write action (`none` leaves the cell unchanged; `some v` writes `v`). -/
  wrt : Option (Option Bool)
  /-- Head movement direction (`-1`, `0`, or `+1`). -/
  mov : SignType
  deriving DecidableEq

/-- Fixed 6-bit serialization of a `WorkOp`. -/
@[expose] def encWorkOpFun (op : WorkOp) : List Bool :=
  encOptBool op.exp ++ encOptOptBool op.wrt ++ encSign2 op.mov

private lemma encWorkOpFun_len (op : WorkOp) : (encWorkOpFun op).length = 6 := by
  rcases op with ⟨e, w, m⟩
  rcases e with _ | (_ | _) <;> rcases w with _ | (_ | (_ | _)) <;> cases m <;> rfl

/-- Injectivity of `encWorkOpFun`. -/
lemma encWorkOpFun_inj : Function.Injective encWorkOpFun := by
  rintro ⟨e1, w1, m1⟩ ⟨e2, w2, m2⟩ h
  have h1 : encOptBool e1 = encOptBool e2 := by
    have := congrArg (List.take 2) h
    rcases e1 with _ | (_ | _) <;> rcases e2 with _ | (_ | _) <;>
      simp_all [encWorkOpFun, encOptBool]
  have h2 : encOptOptBool w1 = encOptOptBool w2 := by
    have := congrArg (fun l => (l.drop 2).take 2) h
    rcases e1 with _ | (_ | _) <;> rcases e2 with _ | (_ | _) <;>
      rcases w1 with _ | (_ | (_ | _)) <;> rcases w2 with _ | (_ | (_ | _)) <;>
      simp_all [encWorkOpFun, encOptBool, encOptOptBool]
  have h3 : encSign2 m1 = encSign2 m2 := by
    have := congrArg (List.drop 4) h
    rcases e1 with _ | (_ | _) <;> rcases e2 with _ | (_ | _) <;>
      rcases w1 with _ | (_ | (_ | _)) <;> rcases w2 with _ | (_ | (_ | _)) <;>
      cases m1 <;> cases m2 <;>
      simp_all [encWorkOpFun, encOptBool, encOptOptBool, encSign2]
  rw [encOptBool_inj h1, encOptOptBool_inj h2, encSign2_inj h3]

/-- Fixed 6-bit embedding of `WorkOp` into `List Bool`. -/
@[expose] def encWorkOp : WorkOp ↪ List Bool := ⟨encWorkOpFun, encWorkOpFun_inj⟩

/-- Pure reference semantics for checking a sequence of `WorkOp`s on a single work tape. -/
@[expose] def simWorkTape : List WorkOp → (ℤ → Option Bool) → ℤ → Bool
  | [], _, _ => true
  | op :: rest, tape, h =>
    if tape h = op.exp then
      simWorkTape rest (applyWorkWrite tape h op.wrt) (h + (op.mov : ℤ))
    else false

/-! #### 1-work-tape TM verifying a flat 6-bit `WorkOp` stream in `O(|ops|)` time -/

private inductive WorkState
  | readExp0
  | readExp1 (isSome : Bool)
  | readWrt0
  | readWrt1 (b0 : Bool)
  | readMov0 (wrt : Option (Option Bool))
  | readMov1 (wrt : Option (Option Bool)) (b0 : Bool)
  deriving DecidableEq

private instance : Finite WorkState := by
  let g : WorkState → Unit ⊕ Bool ⊕ Unit ⊕ Bool ⊕ Option (Option Bool) ⊕
      (Option (Option Bool) × Bool) := fun
    | .readExp0 => .inl ()
    | .readExp1 b => .inr (.inl b)
    | .readWrt0 => .inr (.inr (.inl ()))
    | .readWrt1 b => .inr (.inr (.inr (.inl b)))
    | .readMov0 w => .inr (.inr (.inr (.inr (.inl w))))
    | .readMov1 w b => .inr (.inr (.inr (.inr (.inr (w, b)))))
  exact Finite.of_injective g fun a b h => by
    cases a <;> cases b <;> simp_all [g]

private def workAct (st : WorkState) (inp work : Option Bool) : Action 1 Bool WorkState :=
  match st, inp with
  | .readExp0, none => ⟨0, fun _ => (none, 0), some true, none⟩
  | .readExp0, some false =>
    if work = none then ⟨1, fun _ => (none, 0), none, some (.readExp1 false)⟩
    else ⟨0, fun _ => (none, 0), some false, none⟩
  | .readExp0, some true => ⟨1, fun _ => (none, 0), none, some (.readExp1 true)⟩
  | .readExp1 false, some _ => ⟨1, fun _ => (none, 0), none, some .readWrt0⟩
  | .readExp1 true, some e1 =>
    if work = some e1 then ⟨1, fun _ => (none, 0), none, some .readWrt0⟩
    else ⟨0, fun _ => (none, 0), some false, none⟩
  | .readWrt0, some w0 => ⟨1, fun _ => (none, 0), none, some (.readWrt1 w0)⟩
  | .readWrt1 w0, some w1 =>
    ⟨1, fun _ => (none, 0), none, some (.readMov0 (decodeWrt2 w0 w1))⟩
  | .readMov0 wrt, some m0 => ⟨1, fun _ => (none, 0), none, some (.readMov1 wrt m0)⟩
  | .readMov1 wrt m0, some m1 =>
    ⟨1, fun _ => (wrt, decodeMov2 m0 m1), none, some .readExp0⟩
  | _, none => ⟨0, fun _ => (none, 0), some false, none⟩

private def workTapeCheckTM : MultiTapeTM 1 Bool WorkState :=
  MultiTapeTM.ofTr .readExp0 fun st inp w => workAct st inp (w 0)

private lemma workTapeCheckTM_tr (st : WorkState) (inp work : Option Bool) :
    workTapeCheckTM.tr st inp (fun _ => work) = workAct st inp work :=
  tr_ofTr ..

section WorkTapeReplay

variable {w : List Bool} {S : Finset ℤ} {pos : ℕ} {tape : ℤ → Option Bool} {h : ℤ}

private lemma seg_workTapeCheck_readExp_match {exp : Option Bool} {e0 e1 : Bool}
    (hmem : h ∈ S) (he_eq : encOptBool exp = [e0, e1])
    (hin0 : inputAt w (min pos (w.length + 1)) = some e0)
    (hin1 : inputAt w (min (pos + 1) (w.length + 1)) = some e1)
    (hmatch : tape h = exp) :
    Seg workTapeCheckTM S
      (cfgAt w (some .readExp0) pos tape h [])
      (cfgAt w (some .readWrt0) (pos + 2) tape h []) 2 := by
  have hst0 : workTapeCheckTM.step (cfgAt w (some .readExp0) pos tape h []) =
      cfgAt w (some (.readExp1 e0)) (pos + 1) tape h [] := by
    rw [step_cfgAt workTapeCheckTM_tr, hin0]
    cases exp <;> simp only [encOptBool, List.cons.injEq, and_true] at he_eq <;>
      obtain ⟨rfl, rfl⟩ := he_eq <;>
      simp only [workAct, hmatch, ↓reduceIte, SignType.coe_zero, add_zero, List.append_nil,
        Option.toList_none] <;>
      exact cfgAt_congr min_moveInputPosNat_one rfl
  have hst1 : workTapeCheckTM.step
      (cfgAt w (some (.readExp1 e0)) (pos + 1) tape h []) =
      cfgAt w (some .readWrt0) (pos + 2) tape h [] := by
    rw [step_cfgAt workTapeCheckTM_tr, hin1]
    cases exp <;> simp only [encOptBool, List.cons.injEq, and_true] at he_eq <;>
      obtain ⟨rfl, rfl⟩ := he_eq <;>
      simp only [workAct, hmatch, ↓reduceIte, SignType.coe_zero, add_zero, List.append_nil,
        Option.toList_none] <;>
      exact cfgAt_congr min_moveInputPosNat_one rfl
  exact (Seg.single hmem hst0 hmem).trans (Seg.single hmem hst1 hmem)

private lemma seg_workTapeCheck_readExp_mismatch {exp : Option Bool} {e0 e1 : Bool}
    (hmem : h ∈ S) (he_eq : encOptBool exp = [e0, e1])
    (hin0 : inputAt w (min pos (w.length + 1)) = some e0)
    (hin1 : inputAt w (min (pos + 1) (w.length + 1)) = some e1)
    (hmatch : tape h ≠ exp) :
    ∃ p' : ℕ, Seg workTapeCheckTM S
      (cfgAt w (some .readExp0) pos tape h [])
      (cfgAt w none p' tape h [false]) 2 :=
  seg_readExp_mismatch workTapeCheckTM_tr (s1 := .readExp1 true) hmem he_eq hin0 hin1
    (fun h0 => by
      subst h0
      simp [workAct, hmatch])
    rfl
    (fun b hb => by
      subst hb
      simp [workAct, hmatch])

private lemma seg_workTapeCheck_writeMove {wrt : Option (Option Bool)} {mov : SignType}
    {w0 w1 m0 m1 : Bool}
    (hmem_h : h ∈ S) (hmem_h1 : h + (mov : ℤ) ∈ S)
    (hin2 : inputAt w (min (pos + 2) (w.length + 1)) = some w0)
    (hin3 : inputAt w (min (pos + 3) (w.length + 1)) = some w1)
    (hin4 : inputAt w (min (pos + 4) (w.length + 1)) = some m0)
    (hin5 : inputAt w (min (pos + 5) (w.length + 1)) = some m1)
    (hdw : decodeWrt2 w0 w1 = wrt) (hdm : decodeMov2 m0 m1 = mov) :
    Seg workTapeCheckTM S
      (cfgAt w (some .readWrt0) (pos + 2) tape h [])
      (cfgAt w (some .readExp0) (pos + 6) (applyWorkWrite tape h wrt) (h + (mov : ℤ)) []) 4 := by
  have hs2 : workTapeCheckTM.step (cfgAt w (some .readWrt0) (pos + 2) tape h []) =
      cfgAt w (some (.readWrt1 w0)) (pos + 3) tape h [] := by
    rw [step_cfgAt workTapeCheckTM_tr, hin2]
    simp only [workAct, SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
    exact cfgAt_congr min_moveInputPosNat_one rfl
  have hs3 : workTapeCheckTM.step (cfgAt w (some (.readWrt1 w0)) (pos + 3) tape h []) =
      cfgAt w (some (.readMov0 wrt)) (pos + 4) tape h [] := by
    rw [step_cfgAt workTapeCheckTM_tr, hin3]
    simp only [workAct, hdw, SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
    exact cfgAt_congr min_moveInputPosNat_one rfl
  have hs4 : workTapeCheckTM.step (cfgAt w (some (.readMov0 wrt)) (pos + 4) tape h []) =
      cfgAt w (some (.readMov1 wrt m0)) (pos + 5) tape h [] := by
    rw [step_cfgAt workTapeCheckTM_tr, hin4]
    simp only [workAct, SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
    exact cfgAt_congr min_moveInputPosNat_one rfl
  have hs5 : workTapeCheckTM.step (cfgAt w (some (.readMov1 wrt m0)) (pos + 5) tape h []) =
      cfgAt w (some .readExp0) (pos + 6) (applyWorkWrite tape h wrt) (h + (mov : ℤ)) [] := by
    rw [step_cfgAt workTapeCheckTM_tr, hin5]
    simp only [workAct, hdm, List.append_nil, Option.toList_none]
    cases wrt <;> exact cfgAt_congr min_moveInputPosNat_one rfl
  exact (((Seg.single hmem_h hs2 hmem_h).trans (Seg.single hmem_h hs3 hmem_h)).trans
    (Seg.single hmem_h hs4 hmem_h)).trans (Seg.single hmem_h hs5 hmem_h1)

end WorkTapeReplay

private lemma seg_workTapeCheck (w : List Bool) :
    ∀ (ops : List WorkOp) (pos : ℕ) (tape : ℤ → Option Bool) (h : ℤ),
      1 ≤ pos →
      w.drop (pos - 1) = ops.flatMap (fun op => encWorkOp op) →
      ∃ (p' : ℕ) (tape' : ℤ → Option Bool) (h' : ℤ),
        Seg workTapeCheckTM (Finset.Icc (h - ops.length) (h + ops.length))
          (cfgAt w (some .readExp0) pos tape h [])
          (cfgAt w none p' tape' h' [simWorkTape ops tape h])
          (6 * ops.length + 1) := by
  intro ops
  induction ops with
  | nil =>
    intro pos tape h _ hdrop
    have hin := inputAt_of_drop_nil (by simpa using hdrop)
    refine ⟨pos, tape, h, ?_⟩
    have hstep : workTapeCheckTM.step (cfgAt w (some .readExp0) pos tape h []) =
        cfgAt w none pos tape h [true] := by
      rw [step_cfgAt workTapeCheckTM_tr, hin]
      simp only [workAct, SignType.coe_zero, add_zero, List.nil_append, Option.toList_some]
      rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
      exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) rfl
    have hmem : (cfgAt w (some WorkState.readExp0) pos tape h []).workTapePos 0 ∈
        Finset.Icc (h - (0 : ℕ)) (h + (0 : ℕ)) := by simp
    exact Seg.single hmem hstep (by simp)
  | cons op rest ih =>
    intro pos tape h hpos hdrop
    simp only [List.flatMap_cons, List.length_cons] at hdrop ⊢
    rcases op with ⟨exp, wrt, mov⟩
    set S : Finset ℤ := Finset.Icc (h - (rest.length + 1 : ℕ)) (h + (rest.length + 1 : ℕ))
    have hmem_h : h ∈ S := by
      simp only [S, Finset.mem_Icc]
      omega
    -- Unpack the 6 serialized bits for `exp`, `wrt`, and `mov`.
    obtain ⟨e0, e1, he_eq⟩ : ∃ e0 e1, encOptBool exp = [e0, e1] := by
      rcases exp with _ | (_ | _) <;> exact ⟨_, _, rfl⟩
    obtain ⟨w0, w1, hw_eq⟩ : ∃ w0 w1, encOptOptBool wrt = [w0, w1] := by
      rcases wrt with _ | (_ | (_ | _)) <;> exact ⟨_, _, rfl⟩
    obtain ⟨m0, m1, hm_eq⟩ : ∃ m0 m1, encSign2 mov = [m0, m1] := by
      cases mov <;> exact ⟨_, _, rfl⟩
    have hflat : encWorkOp ⟨exp, wrt, mov⟩ ++ rest.flatMap (fun op => encWorkOp op) =
        e0 :: e1 :: w0 :: w1 :: m0 :: m1 :: rest.flatMap (fun op => encWorkOp op) := by
      simp only [encWorkOp, Function.Embedding.coeFn_mk, encWorkOpFun, he_eq, hw_eq, hm_eq]
      rfl
    rw [hflat] at hdrop
    obtain ⟨hin0, hd1⟩ := inputAt_of_drop (pos := pos) hpos hdrop
    obtain ⟨hin1, hd2⟩ := inputAt_of_drop (pos := pos + 1) (by omega) (by simpa using hd1)
    obtain ⟨hin2, hd3⟩ := inputAt_of_drop (pos := pos + 2) (by omega) (by simpa using hd2)
    obtain ⟨hin3, hd4⟩ := inputAt_of_drop (pos := pos + 3) (by omega) (by simpa using hd3)
    obtain ⟨hin4, hd5⟩ := inputAt_of_drop (pos := pos + 4) (by omega) (by simpa using hd4)
    obtain ⟨hin5, hd6⟩ := inputAt_of_drop (pos := pos + 5) (by omega) (by simpa using hd5)
    have hdw : decodeWrt2 w0 w1 = wrt := by
      rcases wrt with _ | (_ | (_ | _)) <;>
        (simp only [encOptOptBool, List.cons.injEq, and_true] at hw_eq
         obtain ⟨rfl, rfl⟩ := hw_eq
         rfl)
    have hdm : decodeMov2 m0 m1 = mov := by
      cases mov <;>
        (simp only [encSign2, List.cons.injEq, and_true] at hm_eq
         obtain ⟨rfl, rfl⟩ := hm_eq
         rfl)
    have hmov_abs : |(mov : ℤ)| ≤ 1 := by cases mov <;> decide
    -- Branch on whether the tape cell matches `exp`.
    by_cases hmatch : tape h = exp
    · have hs01 := seg_workTapeCheck_readExp_match hmem_h he_eq hin0 hin1 hmatch
      let tape1 := applyWorkWrite tape h wrt
      let h1 : ℤ := h + (mov : ℤ)
      have hmem_h1 : h1 ∈ S := by
        simp only [S, Finset.mem_Icc, h1]
        have := abs_le.mp hmov_abs
        omega
      have hs25 := seg_workTapeCheck_writeMove (tape := tape) hmem_h hmem_h1 hin2 hin3
        hin4 hin5 hdw hdm
      have hseg6 : Seg workTapeCheckTM S (cfgAt w (some .readExp0) pos tape h [])
          (cfgAt w (some .readExp0) (pos + 6) tape1 h1 []) 6 :=
        hs01.trans hs25
      obtain ⟨p', tape', h', hrec⟩ := ih (pos + 6) tape1 h1 (by omega) (by simpa using hd6)
      have hsub : Finset.Icc (h1 - rest.length) (h1 + rest.length) ⊆ S := fun z hz => by
        simp only [Finset.mem_Icc, S, h1] at hz ⊢
        have := abs_le.mp hmov_abs
        omega
      have hrec' : Seg workTapeCheckTM S (cfgAt w (some .readExp0) (pos + 6) tape1 h1 [])
          (cfgAt w none p' tape' h' [simWorkTape rest tape1 h1]) (6 * rest.length + 1) := by
        obtain ⟨n, hn, hrun, hsp⟩ := hrec
        exact ⟨n, hn, hrun, fun j hj => hsub (hsp j hj)⟩
      refine ⟨p', tape', h', ?_⟩
      have hsim_step :
          simWorkTape (⟨exp, wrt, mov⟩ :: rest) tape h = simWorkTape rest tape1 h1 := by
        simp only [simWorkTape, hmatch, ↓reduceIte, tape1, h1]
      rw [hsim_step]
      exact (hseg6.trans hrec').mono
        (by omega : 6 + (6 * rest.length + 1) ≤ 6 * (rest.length + 1) + 1)
    · obtain ⟨p', hseg⟩ := seg_workTapeCheck_readExp_mismatch hmem_h he_eq hin0 hin1 hmatch
      refine ⟨p', tape, h, ?_⟩
      simpa only [simWorkTape, hmatch, ↓reduceIte] using hseg.mono (by omega)

/-- Replaying a work-tape `WorkOp` stream from a blank tape is computable in linear time and
space `O(|ops|)`. -/
lemma simWorkTape_inO :
    ComputableInOWithOutput (fun ops : List WorkOp => simWorkTape ops (fun _ => none) 0)
      (encList encWorkOp) encBool
      (fun ops => (encList encWorkOp ops).length) (fun ops => (encList encWorkOp ops).length) := by
  let encFlat : List WorkOp ↪ List Bool := encFlatList encWorkOp 6 (by decide) encWorkOpFun_len
  have hflat_len (ops : List WorkOp) : (encFlat ops).length = 6 * ops.length :=
    length_encFlatList encWorkOp 6 (by decide) encWorkOpFun_len ops
  -- Phase 1: native 1-work-tape execution on the flat 6-bit stream.
  have hrun : ComputableInTimeAndSpace
      (fun ops : List WorkOp => simWorkTape ops (fun _ => none) 0) encFlat encBool
      (fun ops => 6 * ops.length + 1) (fun ops => 2 * ops.length + 1) := by
    refine ⟨1, WorkState, inferInstance, workTapeCheckTM, fun ops => ?_⟩
    obtain ⟨p', tape', h', n, hn, hrun, hsp⟩ :=
      seg_workTapeCheck (encFlat ops) ops 1 (fun _ => none) 0 le_rfl rfl
    have hinit : workTapeCheckTM.initCfg (encFlat ops) =
        cfgAt (encFlat ops) (some .readExp0) 1 (fun _ => none) 0 [] := by
      refine Cfg.ext rfl (Fin.ext ?_) rfl rfl rfl
      simp [MultiTapeNTM.initCfg, Cfg.init, cfgAt]
    have hrun' : workTapeCheckTM.runFrom (workTapeCheckTM.initCfg (encFlat ops)) n =
        cfgAt (encFlat ops) none p' tape' h' [simWorkTape ops (fun _ => none) 0] := by
      rw [hinit]
      exact hrun
    have hhalt : (workTapeCheckTM.runFrom (workTapeCheckTM.initCfg (encFlat ops)) n).Halted := by
      rw [hrun']
      rfl
    change workTapeCheckTM.ComputesInTimeAndSpace (encFlat ops)
      [simWorkTape ops (fun _ => none) 0] (6 * ops.length + 1) (2 * ops.length + 1)
    refine ⟨⟨n, hhalt, ?_⟩, runsInTime_of_halted ?_, runsInSpace_of_halted hhalt ?_⟩
    · rw [hrun']
      rfl
    · rw [runFrom_eq_of_halt _ _ hn hhalt]
      exact hhalt
    · simp only [MultiTapeNTM.RunPath.space, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      refine (spaceUsedByTape_le_card _ (by
        intro j hj
        rw [hinit]
        simpa only [zero_sub, zero_add] using hsp j hj)).trans_eq ?_
      simp only [Int.card_Icc]
      omega
  -- Phase 2: compose with the linear-time frame-stripping transducer.
  have hflat_inO :
    ComputableInOWithOutput (fun ops : List WorkOp => simWorkTape ops (fun _ => none) 0)
      encFlat encBool (fun ops => (encFlat ops).length) (fun ops => (encFlat ops).length) :=
    ComputableInOWithOutput.of_bounds hrun 2
      (fun ops => by
        rw [hflat_len]
        omega)
      (fun ops => by
        rw [hflat_len]
        omega)
      (fun _ => by
        simp only [encBool_apply, List.length_singleton]
        omega)
  have hconv : ComputableInOWithOutput id (encList encWorkOp) encFlat
      (fun ops => (encList encWorkOp ops).length) (fun ops => (encList encWorkOp ops).length) :=
    (stripFrames_inO encWorkOp).of_enc_eq fun _ => rfl
  exact (hflat_inO.comp_linear hconv).mono 2
    (fun _ => by omega) (fun _ => by omega)

/-! ### Input-tape operation stream and linear 1-work-tape replay checker -/

/-- One step's action on the read-only input tape. -/
structure InOp where
  /-- Expected symbol under the input-tape head. -/
  exp : Option Bool
  /-- Head movement direction (`-1`, `0`, or `+1`). -/
  mov : SignType
  deriving DecidableEq

/-- Fixed 4-bit serialization of an `InOp`. -/
@[expose] def encInOpFun (op : InOp) : List Bool :=
  encOptBool op.exp ++ encSign2 op.mov

private lemma encInOpFun_len (op : InOp) : (encInOpFun op).length = 4 := by
  rcases op with ⟨e, m⟩
  rcases e with _ | (_ | _) <;> cases m <;> rfl

/-- Injectivity of `encInOpFun`. -/
lemma encInOpFun_inj : Function.Injective encInOpFun := by
  rintro ⟨e1, m1⟩ ⟨e2, m2⟩ h
  have h1 : encOptBool e1 = encOptBool e2 := by
    have := congrArg (List.take 2) h
    rcases e1 with _ | (_ | _) <;> rcases e2 with _ | (_ | _) <;>
      simp_all [encInOpFun, encOptBool]
  have h2 : encSign2 m1 = encSign2 m2 := by
    have := congrArg (List.drop 2) h
    rcases e1 with _ | (_ | _) <;> rcases e2 with _ | (_ | _) <;>
      cases m1 <;> cases m2 <;> simp_all [encInOpFun, encOptBool, encSign2]
  rw [encOptBool_inj h1, encSign2_inj h2]

/-- Fixed 4-bit embedding of `InOp` into `List Bool`. -/
@[expose] def encInOp : InOp ↪ List Bool := ⟨encInOpFun, encInOpFun_inj⟩

/-- One-step update of the 1-based input-head position on input `raw`. -/
@[expose] def nextInPos (raw : List Bool) (p : ℕ) : SignType → ℕ
  | .zero => p
  | .neg => p - 1
  | .pos => if p = 0 ∨ (if p = 0 then none else raw[p - 1]?).isSome then p + 1 else p

/-- Pure reference semantics for checking `InOp`s on binary input `raw`. -/
@[expose] def simInTape (raw : List Bool) : List InOp → ℕ → Bool
  | [], _ => true
  | op :: rest, p =>
    let sym : Option Bool := if p = 0 then none else raw[p - 1]?
    if sym = op.exp then
      simInTape raw rest (nextInPos raw p op.mov)
    else false

/-- Work-tape cell window `[0, |raw| + 1]` used while copying and replaying `raw`. -/
private abbrev inTapeCells (raw : List Bool) : Finset ℤ :=
  Finset.Icc 0 (raw.length + 1 : ℕ)

private inductive InState
  | init
  | copyTag (nonEmpty : Bool)
  | copyBit
  | rewind
  | readExp0 (atLeft : Bool)
  | readExp1 (atLeft isSome : Bool)
  | readMov0 (atLeft : Bool)
  | readMov1 (atLeft b0 : Bool)
  | checkLeft
  deriving DecidableEq

private instance : Finite InState := by
  let g : InState → Unit ⊕ Bool ⊕ Unit ⊕ Unit ⊕ Bool ⊕ (Bool × Bool) ⊕ Bool ⊕
      (Bool × Bool) ⊕ Unit := fun
    | .init => .inl ()
    | .copyTag b => .inr (.inl b)
    | .copyBit => .inr (.inr (.inl ()))
    | .rewind => .inr (.inr (.inr (.inl ())))
    | .readExp0 a => .inr (.inr (.inr (.inr (.inl a))))
    | .readExp1 a s => .inr (.inr (.inr (.inr (.inr (.inl (a, s))))))
    | .readMov0 a => .inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))
    | .readMov1 a b => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a, b))))))))
    | .checkLeft => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))
  exact Finite.of_injective g fun a b h => by cases a <;> cases b <;> simp_all [g]

private def inAct (st : InState) (inp work : Option Bool) : Action 1 Bool InState :=
  match st, inp with
  | .init, _ => ⟨0, fun _ => (none, 1), none, some (.copyTag false)⟩
  | .copyTag _, some true => ⟨1, fun _ => (none, 0), none, some .copyBit⟩
  | .copyTag false, some false => ⟨1, fun _ => (none, 0), none, some (.readExp0 false)⟩
  | .copyTag true, some false => ⟨1, fun _ => (none, -1), none, some .rewind⟩
  | .copyBit, some b => ⟨1, fun _ => (some (some b), 1), none, some (.copyTag true)⟩
  | .rewind, _ =>
    if work.isSome then ⟨0, fun _ => (none, -1), none, some .rewind⟩
    else ⟨0, fun _ => (none, 1), none, some (.readExp0 false)⟩
  | .readExp0 _, none => ⟨0, fun _ => (none, 0), some true, none⟩
  | .readExp0 a, some false =>
    if work = none then ⟨1, fun _ => (none, 0), none, some (.readExp1 a false)⟩
    else ⟨0, fun _ => (none, 0), some false, none⟩
  | .readExp0 a, some true => ⟨1, fun _ => (none, 0), none, some (.readExp1 a true)⟩
  | .readExp1 a false, some _ => ⟨1, fun _ => (none, 0), none, some (.readMov0 a)⟩
  | .readExp1 a true, some e1 =>
    if work = some e1 then ⟨1, fun _ => (none, 0), none, some (.readMov0 a)⟩
    else ⟨0, fun _ => (none, 0), some false, none⟩
  | .readMov0 a, some m0 => ⟨1, fun _ => (none, 0), none, some (.readMov1 a m0)⟩
  | .readMov1 a m0, some m1 =>
    match decodeMov2 m0 m1 with
    | .zero => ⟨1, fun _ => (none, 0), none, some (.readExp0 a)⟩
    | .pos =>
      if a || work.isSome then ⟨1, fun _ => (none, 1), none, some (.readExp0 false)⟩
      else ⟨1, fun _ => (none, 0), none, some (.readExp0 false)⟩
    | .neg =>
      if a then ⟨1, fun _ => (none, 0), none, some (.readExp0 true)⟩
      else ⟨1, fun _ => (none, -1), none, some .checkLeft⟩
  | .checkLeft, _ => ⟨0, fun _ => (none, 0), none, some (.readExp0 work.isNone)⟩
  | _, none => ⟨0, fun _ => (none, 0), some false, none⟩

private def inTapeCheckTM : MultiTapeTM 1 Bool InState :=
  MultiTapeTM.ofTr .init fun st inp w => inAct st inp (w 0)

private lemma inTapeCheckTM_tr (st : InState) (inp work : Option Bool) :
    inTapeCheckTM.tr st inp (fun _ => work) = inAct st inp work :=
  tr_ofTr ..

private lemma mem_inTapeCells_nat (raw : List Bool) {p : ℕ} (hp : p ≤ raw.length + 1) :
    (p : ℤ) ∈ inTapeCells raw := by
  simp only [inTapeCells, Finset.mem_Icc]
  omega

private lemma seg_inCopy_rewind (pre tail : List Bool) :
    ∀ m ≤ pre.length,
      Seg inTapeCheckTM (inTapeCells pre)
        (cfgAt (delimit pre ++ tail) (some .rewind) (2 * pre.length + 2) (wordTape pre) (m : ℕ) [])
        (cfgAt (delimit pre ++ tail) (some (.readExp0 false)) (2 * pre.length + 2) (wordTape pre) 1
          [])
        (m + 1) := by
  intro m
  induction m with
  | zero =>
    intro _
    have h0 : wordTape pre 0 = none := wordTape_zero pre
    have hst : inTapeCheckTM.step
        (cfgAt (delimit pre ++ tail) (some .rewind) (2 * pre.length + 2) (wordTape pre) 0 []) =
        cfgAt (delimit pre ++ tail) (some (.readExp0 false)) (2 * pre.length + 2) (wordTape pre) 1
          [] := by
      rw [step_cfgAt inTapeCheckTM_tr, h0]
      simp only [inAct, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        SignType.coe_one, zero_add, List.append_nil, Option.toList_none]
      rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
      exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) rfl
    exact Seg.single (mem_inTapeCells_nat pre (p := 0) (Nat.zero_le _)) hst
      (mem_inTapeCells_nat pre (p := 1) (Nat.le_add_left 1 _))
  | succ m' ihm =>
    intro hm'
    have hsome : (wordTape pre (m' + 1 : ℕ)).isSome = true := by
      rw [wordTape_of_pos pre (by omega) hm', Option.isSome_some]
    have hst : inTapeCheckTM.step
        (cfgAt (delimit pre ++ tail) (some .rewind) (2 * pre.length + 2)
          (wordTape pre) (m' + 1 : ℕ) []) =
        cfgAt (delimit pre ++ tail) (some .rewind) (2 * pre.length + 2)
          (wordTape pre) (m' : ℕ) [] := by
      rw [step_cfgAt inTapeCheckTM_tr]
      simp only [inAct, hsome, ↓reduceIte, SignType.coe_neg_one, List.append_nil,
        Option.toList_none]
      rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
      refine cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) ?_
      push_cast
      omega
    exact ((Seg.single (mem_inTapeCells_nat pre (by omega)) hst
      (mem_inTapeCells_nat pre (by omega))).trans (ihm (by omega))).mono (by omega)

private lemma delimit_append_drop_eq (pre suf tail : List Bool) :
    (delimit (pre ++ suf) ++ tail).drop (2 * pre.length) = delimit suf ++ tail := by
  induction pre with
  | nil => rfl
  | cons a as ih =>
    rw [List.cons_append, delimit_cons, List.length_cons, Nat.mul_succ]
    exact ih

private lemma seg_inCopy (raw tail : List Bool) :
    ∀ (pre suf : List Bool), pre ++ suf = raw →
      Seg inTapeCheckTM (inTapeCells raw)
        (cfgAt (delimit raw ++ tail) (some (.copyTag (!pre.isEmpty)))
          (2 * pre.length + 1) (wordTape pre) (pre.length + 1 : ℕ) [])
        (cfgAt (delimit raw ++ tail) (some (.readExp0 false))
          (2 * raw.length + 2) (wordTape raw) 1 [])
        (2 * suf.length + raw.length + 2) := by
  intro pre suf
  induction suf generalizing pre with
  | nil =>
    -- Finished copying `raw`: consume the terminating `false` and rewind to cell `1`.
    intro hcat
    have hpre : pre = raw := by simpa using hcat
    subst hpre
    have hdrop_f : (delimit pre ++ tail).drop (2 * pre.length) = false :: tail := by
      simpa only [List.append_nil, delimit_nil, List.singleton_append] using
        delimit_append_drop_eq pre [] tail
    obtain ⟨hin, _⟩ := inputAt_of_drop (pos := 2 * pre.length + 1) (by omega) hdrop_f
    cases hne : pre.isEmpty with
    | true =>
      have hnil : pre = [] := List.isEmpty_iff.mp hne
      subst hnil
      simp only [List.length_nil, mul_zero, zero_add] at hin
      have hst : inTapeCheckTM.step
          (cfgAt (delimit [] ++ tail) (some (.copyTag false)) 1 (wordTape []) 1 []) =
          cfgAt (delimit [] ++ tail) (some (.readExp0 false)) 2 (wordTape []) 1 [] := by
        rw [step_cfgAt inTapeCheckTM_tr, hin]
        simp only [inAct, SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
        exact cfgAt_congr min_moveInputPosNat_one rfl
      have hmem := mem_inTapeCells_nat [] (p := 1) le_rfl
      exact (Seg.single hmem hst hmem).mono (by omega)
    | false =>
      have hst0 : inTapeCheckTM.step
          (cfgAt (delimit pre ++ tail) (some (.copyTag true)) (2 * pre.length + 1) (wordTape pre)
            (pre.length + 1 : ℕ) []) =
          cfgAt (delimit pre ++ tail) (some .rewind) (2 * pre.length + 2) (wordTape pre)
            (pre.length : ℕ) [] := by
        rw [step_cfgAt inTapeCheckTM_tr, hin]
        simp only [inAct, SignType.coe_neg_one, List.append_nil, Option.toList_none]
        refine cfgAt_congr min_moveInputPosNat_one ?_
        push_cast
        omega
      have hseg := (Seg.single (mem_inTapeCells_nat pre le_rfl) hst0
        (mem_inTapeCells_nat pre (Nat.le_succ _))).trans
        (seg_inCopy_rewind pre tail pre.length le_rfl)
      simpa only [hne, Bool.not_false, List.length_nil] using hseg.mono (by omega)
  | cons b suf ih =>
    -- Copy one framed bit `true :: b` onto work-tape cell `pre.length + 1`.
    intro hcat
    have hdrop : (delimit raw ++ tail).drop (2 * pre.length) =
        true :: b :: (delimit suf ++ tail) := by
      simpa only [hcat, delimit_cons, List.cons_append] using
        delimit_append_drop_eq pre (b :: suf) tail
    obtain ⟨hin0, hd1⟩ := inputAt_of_drop (pos := 2 * pre.length + 1) (by omega) hdrop
    obtain ⟨hin1, _⟩ :=
      inputAt_of_drop (pos := 2 * pre.length + 2) (by omega) (by simpa using hd1)
    have hpre_lt : pre.length + 1 ≤ raw.length := by
      have := congrArg List.length hcat
      simp only [List.length_append, List.length_cons] at this
      omega
    have hst0 : inTapeCheckTM.step
        (cfgAt (delimit raw ++ tail) (some (.copyTag (!pre.isEmpty))) (2 * pre.length + 1)
          (wordTape pre) (pre.length + 1 : ℕ) []) =
        cfgAt (delimit raw ++ tail) (some .copyBit) (2 * pre.length + 2)
          (wordTape pre) (pre.length + 1 : ℕ) [] := by
      rw [step_cfgAt inTapeCheckTM_tr, hin0]
      simp only [inAct, SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
      exact cfgAt_congr min_moveInputPosNat_one rfl
    have hst1 : inTapeCheckTM.step
        (cfgAt (delimit raw ++ tail) (some .copyBit) (2 * pre.length + 2)
          (wordTape pre) (pre.length + 1 : ℕ) []) =
        cfgAt (delimit raw ++ tail) (some (.copyTag true)) (2 * (pre ++ [b]).length + 1)
          (wordTape (pre ++ [b])) ((pre ++ [b]).length + 1 : ℕ) [] := by
      rw [step_cfgAt inTapeCheckTM_tr, hin1]
      simp only [inAct, SignType.coe_one, List.append_nil, Option.toList_none,
        wordTape_update_append_nat]
      refine cfgAt_congr ?_ (by simp)
      rw [min_moveInputPosNat_one]
      simp only [List.length_append, List.length_singleton]
      ring_nf
    have hne' : (!(pre ++ [b]).isEmpty) = true := by simp
    have hrec := ih (pre ++ [b]) (by simpa [List.append_assoc] using hcat)
    rw [hne'] at hrec
    have hmem0 := mem_inTapeCells_nat raw (p := pre.length + 1) (by omega)
    have hmem1 : (((pre ++ [b]).length + 1 : ℕ) : ℤ) ∈ inTapeCells raw :=
      mem_inTapeCells_nat raw (by
        simp only [List.length_append, List.length_singleton]
        omega)
    have hseg := ((Seg.single hmem0 hst0 hmem0).trans (Seg.single hmem0 hst1 hmem1)).trans hrec
    refine hseg.mono ?_
    simp only [List.length_cons]
    omega

section InTapeReplay

variable {raw w : List Bool} {pos p : ℕ}

private lemma seg_inReplay_readExp_match {S : Finset ℤ} {exp : Option Bool} {e0 e1 : Bool}
    (hmem : (p : ℤ) ∈ S) (he_eq : encOptBool exp = [e0, e1])
    (hin0 : inputAt w (min pos (w.length + 1)) = some e0)
    (hin1 : inputAt w (min (pos + 1) (w.length + 1)) = some e1)
    (hmatch : wordTape raw (p : ℤ) = exp) :
    Seg inTapeCheckTM S
      (cfgAt w (some (.readExp0 (decide (p = 0)))) pos (wordTape raw) (p : ℤ) [])
      (cfgAt w (some (.readMov0 (decide (p = 0)))) (pos + 2) (wordTape raw) (p : ℤ) []) 2 := by
  have hst0 : inTapeCheckTM.step
      (cfgAt w (some (.readExp0 (decide (p = 0)))) pos (wordTape raw) (p : ℤ) []) =
      cfgAt w (some (.readExp1 (decide (p = 0)) e0)) (pos + 1) (wordTape raw) (p : ℤ) [] := by
    rw [step_cfgAt inTapeCheckTM_tr, hin0]
    cases exp <;> simp only [encOptBool, List.cons.injEq, and_true] at he_eq <;>
      obtain ⟨rfl, rfl⟩ := he_eq <;>
      simp only [inAct, hmatch, ↓reduceIte, SignType.coe_zero, add_zero, List.append_nil,
        Option.toList_none] <;>
      exact cfgAt_congr min_moveInputPosNat_one rfl
  have hst1 : inTapeCheckTM.step
      (cfgAt w (some (.readExp1 (decide (p = 0)) e0)) (pos + 1) (wordTape raw) (p : ℤ) []) =
      cfgAt w (some (.readMov0 (decide (p = 0)))) (pos + 2) (wordTape raw) (p : ℤ) [] := by
    rw [step_cfgAt inTapeCheckTM_tr, hin1]
    cases exp <;> simp only [encOptBool, List.cons.injEq, and_true] at he_eq <;>
      obtain ⟨rfl, rfl⟩ := he_eq <;>
      simp only [inAct, hmatch, ↓reduceIte, SignType.coe_zero, add_zero, List.append_nil,
        Option.toList_none] <;>
      exact cfgAt_congr min_moveInputPosNat_one rfl
  exact (Seg.single hmem hst0 hmem).trans (Seg.single hmem hst1 hmem)

private lemma seg_inReplay_readExp_mismatch {S : Finset ℤ} {exp : Option Bool} {e0 e1 : Bool}
    (hmem : (p : ℤ) ∈ S) (he_eq : encOptBool exp = [e0, e1])
    (hin0 : inputAt w (min pos (w.length + 1)) = some e0)
    (hin1 : inputAt w (min (pos + 1) (w.length + 1)) = some e1)
    (hmatch : wordTape raw (p : ℤ) ≠ exp) :
    ∃ p' : ℕ, Seg inTapeCheckTM S
      (cfgAt w (some (.readExp0 (decide (p = 0)))) pos (wordTape raw) (p : ℤ) [])
      (cfgAt w none p' (wordTape raw) (p : ℤ) [false]) 2 :=
  seg_readExp_mismatch inTapeCheckTM_tr (s1 := .readExp1 (decide (p = 0)) true)
    hmem he_eq hin0 hin1
    (fun h0 => by
      subst h0
      simp [inAct, hmatch])
    rfl
    (fun b hb => by
      subst hb
      simp [inAct, hmatch])

private lemma seg_inReplay_move_pos {m0 m1 : Bool}
    (hp : p ≤ raw.length + 1) (hin3 : inputAt w (min (pos + 3) (w.length + 1)) = some m1)
    (hdm : decodeMov2 m0 m1 = SignType.pos) :
    nextInPos raw p .pos ≤ raw.length + 1 ∧
    Seg inTapeCheckTM (inTapeCells raw)
      (cfgAt w (some (.readMov1 (decide (p = 0)) m0)) (pos + 3) (wordTape raw) (p : ℤ) [])
      (cfgAt w (some (.readExp0 (decide (nextInPos raw p .pos = 0))))
        (pos + 4) (wordTape raw) (nextInPos raw p .pos : ℤ) []) 2 := by
  set p1 := nextInPos raw p .pos
  have hstep_pos := min_moveInputPosNat_one (n := w.length) (pos := pos + 3)
  have hmem_p := mem_inTapeCells_nat raw hp
  have hp1_le : p1 ≤ raw.length + 1 := by
    dsimp only [p1, nextInPos]
    by_cases h0 : p = 0
    · simp [h0]
    · by_cases hs : (raw[p - 1]?).isSome
      · simp only [h0, hs, ↓reduceIte, or_true]
        rw [Option.isSome_iff_ne_none, ne_eq, List.getElem?_eq_none_iff, not_le] at hs
        omega
      · simp [h0, hs, hp]
  have hmem_p1 := mem_inTapeCells_nat raw hp1_le
  refine ⟨hp1_le, ?_⟩
  have hcond : (decide (p = 0) || (wordTape raw (p : ℤ)).isSome) =
      decide (p = 0 ∨ (if p = 0 then none else raw[p - 1]?).isSome) := by
    rw [wordTape_eq_inputAt, inputAt]
    by_cases h0 : p = 0
    · simp [h0]
    · simp only [h0, decide_false, Bool.false_or, ↓reduceIte, false_or]
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
  by_cases hc : p = 0 ∨ (if p = 0 then none else raw[p - 1]?).isSome
  · have hp1_eq : p1 = p + 1 := by simp [p1, nextInPos, hc]
    have hst : inTapeCheckTM.step
        (cfgAt w (some (.readMov1 (decide (p = 0)) m0)) (pos + 3) (wordTape raw) (p : ℤ) []) =
        cfgAt w (some (.readExp0 false)) (pos + 4) (wordTape raw) (p1 : ℤ) [] := by
      rw [step_cfgAt inTapeCheckTM_tr, hin3]
      simp only [inAct, hdm, hcond, hc, decide_true, ↓reduceIte, SignType.coe_one,
        List.append_nil, Option.toList_none]
      refine cfgAt_congr hstep_pos ?_
      rw [hp1_eq]
      push_cast
      rfl
    have hdec : decide (p1 = 0) = false := by
      rw [hp1_eq]
      simp
    rw [hdec]
    exact (Seg.single hmem_p hst hmem_p1).mono (by omega)
  · have hp1_eq : p1 = p := by simp [p1, nextInPos, hc]
    have hp_ne : p ≠ 0 := fun h => hc (Or.inl h)
    have hst : inTapeCheckTM.step
        (cfgAt w (some (.readMov1 (decide (p = 0)) m0)) (pos + 3) (wordTape raw) (p : ℤ) []) =
        cfgAt w (some (.readExp0 false)) (pos + 4) (wordTape raw) (p1 : ℤ) [] := by
      rw [step_cfgAt inTapeCheckTM_tr, hin3]
      simp only [inAct, hdm, hcond, hc, decide_false, Bool.false_eq_true, ↓reduceIte,
        SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
      exact cfgAt_congr hstep_pos (by rw [hp1_eq])
    have hdec : decide (p1 = 0) = false := by
      rw [hp1_eq]
      simp [hp_ne]
    rw [hdec]
    exact (Seg.single hmem_p hst hmem_p1).mono (by omega)

private lemma seg_inReplay_move {mov : SignType} {m0 m1 : Bool}
    (hp : p ≤ raw.length + 1) (hin3 : inputAt w (min (pos + 3) (w.length + 1)) = some m1)
    (hdm : decodeMov2 m0 m1 = mov) :
    nextInPos raw p mov ≤ raw.length + 1 ∧
    Seg inTapeCheckTM (inTapeCells raw)
      (cfgAt w (some (.readMov1 (decide (p = 0)) m0)) (pos + 3) (wordTape raw) (p : ℤ) [])
      (cfgAt w (some (.readExp0 (decide (nextInPos raw p mov = 0))))
        (pos + 4) (wordTape raw) (nextInPos raw p mov : ℤ) []) 2 := by
  have hstep_pos := min_moveInputPosNat_one (n := w.length) (pos := pos + 3)
  have hmem_p := mem_inTapeCells_nat raw hp
  cases mov with
  | zero =>
    refine ⟨hp, ?_⟩
    have hst : inTapeCheckTM.step
        (cfgAt w (some (.readMov1 (decide (p = 0)) m0)) (pos + 3) (wordTape raw) (p : ℤ) []) =
        cfgAt w (some (.readExp0 (decide (p = 0)))) (pos + 4) (wordTape raw) (p : ℤ) [] := by
      rw [step_cfgAt inTapeCheckTM_tr, hin3]
      simp only [inAct, hdm, SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
      exact cfgAt_congr hstep_pos rfl
    exact (Seg.single hmem_p hst hmem_p).mono (by omega)
  | pos =>
    exact seg_inReplay_move_pos hp hin3 hdm
  | neg =>
    -- Moving left: stay clamped at `0`, or step to `p - 1` and probe whether `p - 1 = 0`.
    set p1 := nextInPos raw p .neg
    have hp1_le : p1 ≤ raw.length + 1 := by
      dsimp only [p1, nextInPos]
      omega
    have hmem_p1 := mem_inTapeCells_nat raw hp1_le
    refine ⟨hp1_le, ?_⟩
    by_cases hp0 : p = 0
    · subst hp0
      have hst : inTapeCheckTM.step
          (cfgAt w (some (.readMov1 (decide (0 = 0)) m0)) (pos + 3) (wordTape raw) 0 []) =
          cfgAt w (some (.readExp0 true)) (pos + 4) (wordTape raw) 0 [] := by
        rw [step_cfgAt inTapeCheckTM_tr, hin3]
        simp only [inAct, hdm, decide_true, ↓reduceIte, SignType.coe_zero, add_zero,
          List.append_nil, Option.toList_none]
        exact cfgAt_congr hstep_pos rfl
      exact (Seg.single hmem_p hst hmem_p).mono (by omega)
    · have hstA : inTapeCheckTM.step
          (cfgAt w (some (.readMov1 (decide (p = 0)) m0)) (pos + 3) (wordTape raw) (p : ℤ) []) =
          cfgAt w (some .checkLeft) (pos + 4) (wordTape raw) (p1 : ℤ) [] := by
        rw [step_cfgAt inTapeCheckTM_tr, hin3]
        simp only [inAct, hdm, hp0, decide_false, Bool.false_eq_true, ↓reduceIte,
          SignType.coe_neg_one, List.append_nil, Option.toList_none]
        refine cfgAt_congr hstep_pos ?_
        dsimp only [p1, nextInPos]
        omega
      have hisNone : (wordTape raw (p1 : ℤ)).isNone = decide (p1 = 0) := by
        by_cases h1 : p1 = 0
        · rw [h1, Nat.cast_zero, wordTape_zero]
          rfl
        · have hp1_eq : p1 = p - 1 := rfl
          have hsome := wordTape_of_pos raw (p := p1) (by omega) (by omega)
          simp [hsome, h1]
      have hstB : inTapeCheckTM.step
          (cfgAt w (some .checkLeft) (pos + 4) (wordTape raw) (p1 : ℤ) []) =
          cfgAt w (some (.readExp0 (decide (p1 = 0)))) (pos + 4) (wordTape raw) (p1 : ℤ) [] := by
        rw [step_cfgAt inTapeCheckTM_tr]
        simp only [inAct, hisNone, SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
        rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
        exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) rfl
      exact (Seg.single hmem_p hstA hmem_p1).trans (Seg.single hmem_p1 hstB hmem_p1)

end InTapeReplay

private lemma seg_inReplay (raw w : List Bool) :
    ∀ (ops : List InOp) (pos p : ℕ),
      1 ≤ pos → p ≤ raw.length + 1 →
      w.drop (pos - 1) = ops.flatMap (fun op => encInOp op) →
      ∃ (p' : ℕ) (h' : ℤ),
        Seg inTapeCheckTM (inTapeCells raw)
          (cfgAt w (some (.readExp0 (decide (p = 0)))) pos (wordTape raw) (p : ℤ) [])
          (cfgAt w none p' (wordTape raw) h' [simInTape raw ops p])
          (5 * ops.length + 1) := by
  intro ops
  induction ops with
  | nil =>
    intro pos p _ hp hdrop
    have hin := inputAt_of_drop_nil (by simpa using hdrop)
    refine ⟨pos, p, ?_⟩
    have hst : inTapeCheckTM.step
        (cfgAt w (some (.readExp0 (decide (p = 0)))) pos (wordTape raw) (p : ℤ) []) =
        cfgAt w none pos (wordTape raw) (p : ℤ) [true] := by
      rw [step_cfgAt inTapeCheckTM_tr, hin]
      simp only [inAct, SignType.coe_zero, add_zero, List.nil_append, Option.toList_some]
      rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
      exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) rfl
    exact Seg.single (mem_inTapeCells_nat raw hp) hst (mem_inTapeCells_nat raw hp)
  | cons op rest ih =>
    intro pos p hpos hp hdrop
    simp only [List.flatMap_cons, List.length_cons] at hdrop ⊢
    rcases op with ⟨exp, mov⟩
    -- Unpack the 4 serialized bits for `exp` and `mov`.
    obtain ⟨e0, e1, he_eq⟩ : ∃ e0 e1, encOptBool exp = [e0, e1] := by
      rcases exp with _ | (_ | _) <;> exact ⟨_, _, rfl⟩
    obtain ⟨m0, m1, hm_eq⟩ : ∃ m0 m1, encSign2 mov = [m0, m1] := by
      cases mov <;> exact ⟨_, _, rfl⟩
    have hflat : encInOp ⟨exp, mov⟩ ++ rest.flatMap (fun op => encInOp op) =
        e0 :: e1 :: m0 :: m1 :: rest.flatMap (fun op => encInOp op) := by
      simp only [encInOp, Function.Embedding.coeFn_mk, encInOpFun, he_eq, hm_eq]
      rfl
    rw [hflat] at hdrop
    obtain ⟨hin0, hd1⟩ := inputAt_of_drop (pos := pos) hpos hdrop
    obtain ⟨hin1, hd2⟩ := inputAt_of_drop (pos := pos + 1) (by omega) (by simpa using hd1)
    obtain ⟨hin2, hd3⟩ := inputAt_of_drop (pos := pos + 2) (by omega) (by simpa using hd2)
    obtain ⟨hin3, hd4⟩ := inputAt_of_drop (pos := pos + 3) (by omega) (by simpa using hd3)
    have hdm : decodeMov2 m0 m1 = mov := by
      cases mov <;>
        (simp only [encSign2, List.cons.injEq, and_true] at hm_eq
         obtain ⟨rfl, rfl⟩ := hm_eq
         rfl)
    have hmem_p := mem_inTapeCells_nat raw hp
    -- Branch on whether the cell matches `exp`.
    by_cases hmatch : (if p = 0 then none else raw[p - 1]?) = exp
    · have hmatch' : wordTape raw (p : ℤ) = exp := (wordTape_eq_inputAt raw p).trans hmatch
      have hs01 := seg_inReplay_readExp_match hmem_p he_eq hin0 hin1 hmatch'
      have hs2 : inTapeCheckTM.step
          (cfgAt w (some (.readMov0 (decide (p = 0)))) (pos + 2) (wordTape raw) (p : ℤ) []) =
          cfgAt w (some (.readMov1 (decide (p = 0)) m0)) (pos + 3) (wordTape raw) (p : ℤ) [] := by
        rw [step_cfgAt inTapeCheckTM_tr, hin2]
        simp only [inAct, SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
        exact cfgAt_congr min_moveInputPosNat_one rfl
      obtain ⟨hp1_le, hs3⟩ := seg_inReplay_move hp hin3 hdm
      obtain ⟨p', h', hrec⟩ :=
        ih (pos + 4) (nextInPos raw p mov) (by omega) hp1_le (by simpa using hd4)
      refine ⟨p', h', ?_⟩
      have htot := (((hs01.trans (Seg.single hmem_p hs2 hmem_p)).trans hs3).trans hrec).mono
        (by omega : 2 + 1 + 2 + (5 * rest.length + 1) ≤ 5 * (rest.length + 1) + 1)
      have hsim_step : simInTape raw (⟨exp, mov⟩ :: rest) p =
          simInTape raw rest (nextInPos raw p mov) := by
        simp only [simInTape, hmatch, ↓reduceIte]
      rw [hsim_step]
      exact htot
    · have hmatch' : wordTape raw (p : ℤ) ≠ exp := by rwa [wordTape_eq_inputAt]
      obtain ⟨p', hseg⟩ := seg_inReplay_readExp_mismatch hmem_p he_eq hin0 hin1 hmatch'
      refine ⟨p', p, ?_⟩
      simpa only [simInTape, hmatch, ↓reduceIte] using hseg.mono (by omega)

/-- Replaying an input-tape `InOp` stream against a raw input word `raw` is computable in linear
time and space `O(|raw| + |ops|)`. -/
lemma simInTape_inO :
    ComputableInOWithOutput (fun p : List Bool × List InOp => simInTape p.1 p.2 1)
      (encProd encBits (encList encInOp)) encBool
      (fun p => (encProd encBits (encList encInOp) p).length)
      (fun p => (encProd encBits (encList encInOp) p).length) := by
  let encFlatIn : List InOp ↪ List Bool := encFlatList encInOp 4 (by decide) encInOpFun_len
  have hflat_len (ops : List InOp) : (encFlatIn ops).length = 4 * ops.length :=
    length_encFlatList encInOp 4 (by decide) encInOpFun_len ops
  -- Phase 1: native 1-work-tape execution on `(raw, flat 4-bit InOp stream)`.
  have hrun : ComputableInTimeAndSpace
      (fun p : List Bool × List InOp => simInTape p.1 p.2 1)
      (encProd encBits encFlatIn) encBool
      (fun p => 3 * p.1.length + 5 * p.2.length + 5)
      (fun p => p.1.length + 2) := by
    refine ⟨1, InState, inferInstance, inTapeCheckTM, fun ⟨raw, ops⟩ => ?_⟩
    set w := encProd encBits encFlatIn (raw, ops)
    have hw_eq : w = delimit raw ++ ops.flatMap (fun op => encInOp op) := rfl
    have hinit : inTapeCheckTM.initCfg w = cfgAt w (some .init) 1 (wordTape []) 0 [] := by
      refine Cfg.ext rfl (Fin.ext ?_) (funext fun _ => funext fun z => ?_) rfl rfl
      · simp [MultiTapeNTM.initCfg, Cfg.init, cfgAt]
      · simp only [MultiTapeNTM.initCfg, Cfg.init, cfgAt, wordTape_nil]
    have hs0 : inTapeCheckTM.step (cfgAt w (some .init) 1 (wordTape []) 0 []) =
        cfgAt w (some (.copyTag false)) 1 (wordTape []) 1 [] := by
      rw [step_cfgAt inTapeCheckTM_tr]
      simp only [inAct, SignType.coe_one, zero_add, List.append_nil, Option.toList_none]
      rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
      exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) rfl
    -- Copy `raw` onto cells `1 .. |raw|`, rewind to cell `1`, then replay `ops`.
    have hcopy := seg_inCopy raw (ops.flatMap (fun op => encInOp op)) [] raw rfl
    simp only [List.isEmpty_nil, Bool.not_true, List.length_nil, mul_zero, zero_add] at hcopy
    have hdrop_ops : w.drop (2 * raw.length + 2 - 1) = ops.flatMap (fun op => encInOp op) := by
      have hdl : 2 * raw.length + 2 - 1 = (delimit raw).length := by enc_len
      rw [hw_eq, hdl, List.drop_append_of_le_length le_rfl,
        List.drop_of_length_le le_rfl, List.nil_append]
    obtain ⟨p', h', hrep⟩ := seg_inReplay raw w ops (2 * raw.length + 2) 1 (by omega)
      (by omega) hdrop_ops
    simp only [Nat.one_ne_zero, decide_false, Nat.cast_one] at hrep
    have hall := ((Seg.single (mem_inTapeCells_nat raw (p := 0) (by omega)) hs0
      (mem_inTapeCells_nat raw (p := 1) (by omega))).trans hcopy).trans hrep
    obtain ⟨n, hn, hrun_eq, hsp⟩ := hall
    have hrun' : inTapeCheckTM.runFrom (inTapeCheckTM.initCfg w) n =
        cfgAt w none p' (wordTape raw) h' [simInTape raw ops 1] := by
      rw [hinit]
      exact hrun_eq
    have hhalt : (inTapeCheckTM.runFrom (inTapeCheckTM.initCfg w) n).Halted := by
      rw [hrun']
      rfl
    change inTapeCheckTM.ComputesInTimeAndSpace w [simInTape raw ops 1]
      (3 * raw.length + 5 * ops.length + 5) (raw.length + 2)
    refine ⟨⟨n, hhalt, ?_⟩, runsInTime_of_halted ?_, runsInSpace_of_halted hhalt ?_⟩
    · rw [hrun']
      rfl
    · rw [runFrom_eq_of_halt _ _ (by omega : n ≤ 3 * raw.length + 5 * ops.length + 5) hhalt]
      exact hhalt
    · simp only [MultiTapeNTM.RunPath.space, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      refine (spaceUsedByTape_le_card (S := inTapeCells raw) _ (fun j hj => ?_)).trans_eq ?_
      · rw [hinit]
        exact hsp j hj
      · simp only [inTapeCells, Int.card_Icc]
        omega
  -- Phase 2: compose with linear-time frame stripping on the second component.
  have hflat_inO : ComputableInOWithOutput (fun p : List Bool × List InOp => simInTape p.1 p.2 1)
      (encProd encBits encFlatIn) encBool
      (fun p => (encProd encBits encFlatIn p).length)
      (fun p => (encProd encBits encFlatIn p).length) :=
    ComputableInOWithOutput.of_bounds hrun 8
      (fun p => by enc_len [hflat_len])
      (fun p => by enc_len [hflat_len])
      (fun _ => by enc_len)
  have hconv :
    ComputableInOWithOutput id (encProd encBits (encList encInOp)) (encProd encBits encFlatIn)
      (fun p => (encProd encBits (encList encInOp) p).length)
      (fun p => (encProd encBits (encList encInOp) p).length) :=
    (((ComputableInOWithOutput.fst encBits (encList encInOp)).prod
      (((stripFrames_inO encInOp).of_enc_eq (encC := encFlatIn) fun _ => rfl).comp_linear
        (ComputableInOWithOutput.snd encBits (encList encInOp)))).mono 4
      (fun _ => by omega) (fun _ => by omega)).of_enc_eq fun _ => rfl
  exact (hflat_inO.comp_linear hconv).mono 2 (fun _ => by omega) (fun _ => by omega)

end Cslib.Complexity.LinearNTIME
