/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Lookup
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.RunsBetween
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.CopyWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OnWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.AppendOutput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendCursor
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.FinCases

/-!
# Native transition lookup for two work tapes

The controller reads a description, an active state, a capped input symbol, and two sampled
work symbols from work registers. It writes the first matching action and the decoded first
work-tape instruction to two separate registers. Both registers distinguish a table miss from
a matching row with a no-op instruction. The native run preserves the physical input cursor
and leaves parked work heads where they are.

## Main results

* `Turing.MultiTapeTM.Universal.LocalLookup.exists_lookup`: a fixed native lookup and work-action
  projection with cubic time and linear visited space in the description length.
-/

public section

namespace Turing.MultiTapeTM.Universal.LocalLookup

open ComputableInOWithOutput

/-- Decode the first work instruction of a lookup result. A hit with an empty work-action list
has the same no-write, stay-put instruction as a hit with an explicit no-op. -/
@[expose] def firstWork (result : Option Act) : Option TapeAct :=
  result.map fun a => a.workTapes.headD (none, 0)

private structure Request where
  desc : Desc
  state : ℕ
  input : Option ℕ
  left : Option ℕ
  right : Option ℕ

private enc_structure eRequest : Request where
  desc : eDesc, state : encUnary, input : eSym, left : eSym, right : (encDelimited eSym)

private def requestKey (r : Request) : Key := key r.state r.input ![r.left, r.right]

private theorem key_linear : ComputableInOWithOutput requestKey eRequest eKey
    (fun r => (eRequest r).length) fun r => (eRequest r).length := by
  have hright := (ComputableInDegree.of_undelimit (f := id) (encIn := encDelimited eSym)
    (encMid := eSym) fun a => by simp).inO_one.comp_linear eRequest_right_inO
  have hlast := cons'.comp_linear (hright.prod (const (encMid := encList eSym) []))
  have hwork := cons'.comp_linear (eRequest_left_inO.prod hlast)
  refine ((eKey_mk_inO eRequest_state_inO eRequest_input_inO hwork).of_enc_eq
    (g := requestKey) fun r => ?_).mono 5 (fun r => ?_) (fun r => ?_)
  · simp [requestKey, key, List.ofFn_succ]
  all_goals omega

private theorem firstWork_linear :
    ComputableInOWithOutput firstWork (encOption eAct) (encOption eTA)
      (fun out => (encOption eAct out).length) fun out => (encOption eAct out).length :=
  optionMap_linear ((ComputableInDegree.listHeadD eTA (none, 0)).comp eAct_workTapes_deg)

private theorem callback_run {k K : ℕ} {State : Type} {tm : MultiTapeTM k Bool State}
    {w y : List Bool} {t s : ℕ} (h : tm.ComputesTidilyInTimeAndSpace w y t s)
    (e : Fin (k + 3) ↪ Fin K) (x : List Bool) (p : ℕ) (ws : Fin K → List Bool)
    (hw : ∀ j, ws (e j) = Function.update (fun _ => []) (Fin.natAdd (k + 1) (0 : Fin 2)) w j) :
    TransformsWordsAt ((tm.onWords true).freezeInput.extendTapes e) x p p ws
      (Function.update ws (e ((Fin.last k).castAdd 2)) y) []
      (t + y.length + 6) (s + 2 * w.length + 2 * y.length + 3 * k + 18 + (K - (k + 3))) := by
  rintro input pos initial out ⟨rfl, hp, rfl⟩
  let c := wordsCfgAt input pos (none : Option Unit) initial out
  have hcall := h.runsBetween_onWords true e c (fun i => congrArg tapeOfList (hw i))
    (fun _ => rfl)
  let dest := e ((Fin.last k).castAdd 2)
  refine ⟨pos, Function.update initial dest y, [], ?_, ⟨rfl, hp, rfl, rfl⟩, hcall.2⟩
  rw [List.append_nil]
  exact hcall.1.trans
    (Cfg.ext rfl rfl (Function.comp_update tapeOfList initial dest y).symm rfl rfl)

private theorem clearPacked_run {k : ℕ} (i : Fin k) (x : List Bool) (p : ℕ)
    (ws : Fin k → List Bool) :
    TransformsWordsAt ((clearWork Bool).extendTapes (tapeEmb i)).freezeInput x p p ws
      (Function.update ws i []) [] (3 * ((ws i).length + 1)) ((ws i).length + 1 + k) :=
  ((transformsTapes_clearWork_tapeEmb i (ws i)).words
    (fun _ => rfl) (fun _ _ _ h => h)).freezeInput x p

private def words (s : ℕ) (r : Request) (result instruction packed : List Bool) :
    Fin (s + 9) → List Bool :=
  Fin.append (fun _ : Fin s => []) ![eDesc r.desc, encUnary r.state, eSym r.input,
    eSym r.left, eSym r.right, result, instruction, packed, []]

private theorem update_result (s : ℕ) (r : Request) (result instruction packed next : List Bool) :
    Function.update (words s r result instruction packed) (Fin.natAdd s 5) next =
      words s r next instruction packed := by
  rw [words, ← Fin.append_update_right, words]
  congr 1
  funext j
  fin_cases j <;> simp

private theorem update_instruction (s : ℕ) (r : Request)
    (result instruction packed next : List Bool) :
    Function.update (words s r result instruction packed) (Fin.natAdd s 6) next =
      words s r result next packed := by
  rw [words, ← Fin.append_update_right, words]
  congr 1
  funext j
  fin_cases j <;> simp

private theorem update_packed (s : ℕ) (r : Request) (result instruction packed next : List Bool) :
    Function.update (words s r result instruction packed) (Fin.natAdd s 7) next =
      words s r result instruction next := by
  rw [words, ← Fin.append_update_right, words]
  congr 1
  funext j
  fin_cases j <;> simp

private def frameTapes (s : ℕ) (i : Fin 5) : Fin 3 ↪ Fin (s + 9) :=
  (threeTapes (Fin.castLE (by decide) i) 8 7
    (fun h => by have := congrArg Fin.val h; simp at this; omega)
    (fun h => by have := congrArg Fin.val h; simp at this; omega)
    (by decide)).trans (Fin.natAddEmb s)

private noncomputable def prepare (s : ℕ) :=
  (appendWorkField true (frameTapes s 0)).seq ((appendWorkField true (frameTapes s 1)).seq
    ((appendWorkField true (frameTapes s 2)).seq ((appendWorkField true (frameTapes s 3)).seq
      (appendWorkField true (frameTapes s 4)))))

private def requestFields (r : Request) : Fin 5 → List Bool :=
  ![eDesc r.desc, encUnary r.state, eSym r.input, eSym r.left, eSym r.right]

private theorem prepareField_run (s : ℕ) (r : Request) (x : List Bool) (p : ℕ)
    (i : Fin 5) (v : List Bool) :
    let w := requestFields r i
    TransformsWordsAt (appendWorkField true (frameTapes s i)) x p p (words s r [] [] v)
      (words s r [] [] (v ++ delimit w)) []
      (4 * w.length + 2 * v.length + (delimit w).length + 15)
      (2 * w.length + 3 * v.length + 2 * (delimit w).length + (s + 9) + 19) := by
  dsimp only
  have h₀ : words s r [] [] v (frameTapes s i 0) = requestFields r i := by
    change Fin.append (fun _ : Fin s => []) _ (Fin.natAdd s
      (Fin.castLE (by decide) i)) = requestFields r i
    rw [Fin.append_right]
    fin_cases i <;> rfl
  have h₁ : frameTapes s i 2 = Fin.natAdd s 7 := rfl
  have h₂ : words s r [] [] v (Fin.natAdd s 7) = v := by
    rw [words, Fin.append_right]
    rfl
  have hb : words s r [] [] v (frameTapes s i 1) = [] := by
    change words s r [] [] v (Fin.natAdd s 8) = []
    rw [words, Fin.append_right]
    rfl
  have h := appendWorkField_run true (frameTapes s i) x p (words s r [] [] v) hb
  simpa only [ite_true, h₀, h₁, h₂, update_packed] using h

private theorem prepare_run (s : ℕ) (r : Request) (x : List Bool) (p : ℕ) :
    TransformsWordsAt (prepare s) x p p (words s r [] [] []) (words s r [] [] (eRequest r)) []
      (100 * ((eRequest r).length + 1)) ((s + 109) * ((eRequest r).length + 1)) := by
  let w := requestFields r
  let p₁ := delimit (w 0)
  let p₂ := p₁ ++ delimit (w 1)
  let p₃ := p₂ ++ delimit (w 2)
  let p₄ := p₃ ++ delimit (w 3)
  have hp : p₄ ++ delimit (w 4) = eRequest r := by
    simp only [p₄, p₃, p₂, p₁, List.append_assoc]
    rfl
  have h₀ := prepareField_run s r x p 0 []
  have h₁ := prepareField_run s r x p 1 p₁
  have h₂ := prepareField_run s r x p 2 p₂
  have h₃ := prepareField_run s r x p 3 p₃
  have h₄ := prepareField_run s r x p 4 p₄
  change TransformsWordsAt _ _ _ _ _ (words s r [] [] (p₄ ++ delimit (w 4))) [] _ _ at h₄
  rw [hp] at h₄
  have h := h₀.seq (h₁.seq (h₂.seq (h₃.seq h₄)))
  refine h.mono ?_ ?_
  all_goals
    have hlen := congrArg List.length hp
    change (p₄ ++ delimit (w 4)).length = (eRequest r).length at hlen
    simp only [p₄, p₃, p₂, p₁, w, List.length_append, List.length_nil, length_delimit] at hlen ⊢
  · omega
  · rw [Nat.add_mul]
    have hs := Nat.mul_le_mul_left s (show 5 ≤ (eRequest r).length + 1 by omega)
    omega

private def callTapes {k s : ℕ} (scratch : Fin k ↪ Fin s)
    (out input : Fin 9) (h₀ : out ≠ input) (h₁ : out ≠ 8) (h₂ : input ≠ 8) :
    Fin (k + 3) ↪ Fin (s + 9) :=
  onWordsTapes scratch (threeTapes out input 8 h₀ h₁ h₂)

private theorem callTapes_words {k s : ℕ} (e : Fin k ↪ Fin s)
    (out src : Fin 9) (h₀ : out ≠ src) (h₁ : out ≠ 8) (h₂ : src ≠ 8)
    (r : Request) (a b v w : List Bool)
    (hout : words s r a b v (Fin.natAdd s out) = [])
    (hin : words s r a b v (Fin.natAdd s src) = w) (j : Fin (k + 3)) :
    words s r a b v (callTapes e out src h₀ h₁ h₂ j) =
      Function.update (fun _ => []) (Fin.natAdd (k + 1) (0 : Fin 2)) w j := by
  induction j using Fin.addCases with
  | left j =>
    have hn : Fin.castAdd 3 j ≠ Fin.natAdd (k + 1) (0 : Fin 2) := by
      intro h
      have hh := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, add_zero] at hh
      exact (not_lt_of_ge (by omega) j.isLt).elim
    simp [callTapes, onWordsTapes_left, words, Function.update_of_ne hn]
  | right j =>
    have he : Fin.natAdd (k + 1) (0 : Fin 2) = Fin.natAdd k (1 : Fin 3) := rfl
    rw [he]
    rw [callTapes, onWordsTapes_right]
    fin_cases j
    · change words s r a b v (Fin.natAdd s out) =
        Function.update (fun _ => []) (Fin.natAdd k (1 : Fin 3)) w (Fin.natAdd k 0)
      rw [hout, Function.update_of_ne (by simp)]
    · change words s r a b v (Fin.natAdd s src) =
        Function.update (fun _ => []) (Fin.natAdd k (1 : Fin 3)) w (Fin.natAdd k 1)
      rw [hin, Function.update_self]
    · change words s r a b v (Fin.natAdd s 8) =
        Function.update (fun _ => []) (Fin.natAdd k (1 : Fin 3)) w (Fin.natAdd k 2)
      rw [Function.update_of_ne (by simp), words, Fin.append_right]
      rfl

private theorem callTapes_out {k s : ℕ} (e : Fin k ↪ Fin s)
    (out src : Fin 9) (h₀ : out ≠ src) (h₁ : out ≠ 8) (h₂ : src ≠ 8) :
    callTapes e out src h₀ h₁ h₂ ((Fin.last k).castAdd 2) = Fin.natAdd s out :=
  onWordsTapes_target e _

private theorem exists_lookupWords :
    ∃ s, ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM (s + 9) Bool State) (C : ℕ),
      ∀ (r : Request) (x : List Bool) (p : ℕ),
        let result := lookupAction (r.desc, requestKey r)
        TransformsWordsAt tm x p p (words s r [] [] [])
          (words s r (encOption eAct result) (encOption eTA (firstWork result)) []) []
          (C * ((eRequest r).length + 1) ^ 3) (C * ((eRequest r).length + 1)) := by
  obtain ⟨c, ⟨k, State, _, lookup, hlookup⟩, hlen⟩ :=
    Internal.NormalForm.inO (lookupAction_inO eRequest_desc_inO key_linear)
  obtain ⟨b, ⟨l, DecState, _, decode, hdecode⟩, hdeclen⟩ := Internal.NormalForm.inO firstWork_linear
  let s := k + l
  let el := callTapes (k := k) (s := s) (Fin.castAddEmb l) 5 7 (by decide) (by decide) (by decide)
  let ed := callTapes (k := l) (s := s) (Fin.natAddEmb k) 6 5 (by decide) (by decide) (by decide)
  let clear := ((clearWork Bool).extendTapes (tapeEmb (Fin.natAdd s (7 : Fin 9)))).freezeInput
  let scan := (lookup.onWords true).freezeInput.extendTapes el
  let project := (decode.onWords true).freezeInput.extendTapes ed
  let tm := (prepare s).seq (scan.seq (project.seq clear))
  let z := (c + 1) * (b + 1)
  -- Each of the five framing phases contributes a finite sum to the control type.
  refine ⟨s, _, by set_option synthInstance.maxSize 1024 in infer_instance,
    tm, 200 + 10 * (z + s + c), fun r x p => ?_⟩
  let result := lookupAction (r.desc, requestKey r)
  let raw := encOption eAct result
  let instruction := encOption eTA (firstWork result)
  let packed := eRequest r
  have hprep := prepare_run s r x p
  have hread := callback_run (hlookup r) el x p (words s r [] [] packed)
    (callTapes_words (Fin.castAddEmb l) 5 7 _ _ _ r [] [] packed packed
      (by rw [words, Fin.append_right]; rfl) (by rw [words, Fin.append_right]; rfl))
  have hproj := callback_run (hdecode result) ed x p (words s r raw [] packed)
    (callTapes_words (Fin.natAddEmb k) 6 5 _ _ _ r raw [] packed raw
      (by rw [words, Fin.append_right]; rfl) (by rw [words, Fin.append_right]; rfl))
  have hEl : el ((Fin.last k).castAdd 2) = Fin.natAdd s 5 := callTapes_out _ _ _ _ _ _
  have hEd : ed ((Fin.last l).castAdd 2) = Fin.natAdd s 6 := callTapes_out _ _ _ _ _ _
  rw [hEl, update_result] at hread
  rw [hEd, update_instruction] at hproj
  have hclean := clearPacked_run (Fin.natAdd s (7 : Fin 9)) x p
    (words s r raw instruction packed)
  rw [update_packed] at hclean
  have hcLen : words s r raw instruction packed (Fin.natAdd s 7) = packed := by
    rw [words, Fin.append_right]
    rfl
  rw [hcLen] at hclean
  have h := hprep.seq (hread.seq (hproj.seq hclean))
  let n := packed.length + 1
  have hn : 1 ≤ n := Nat.succ_pos _
  have ha : raw.length + 1 ≤ (c + 1) * n := by
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add (hlen r) hn
  have hz : b * (raw.length + 1) ≤ z * n := by
    calc
      _ ≤ (b + 1) * ((c + 1) * n) := Nat.mul_le_mul (by omega) ha
      _ = z * n := by simp only [z]; ring
  have hInst : instruction.length ≤ z * n := (hdeclen result).trans hz
  have hRaw : raw.length ≤ z * n := (hlen r).trans (Nat.mul_le_mul_right _ (by
    dsimp only [z]
    exact (Nat.le_succ c).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos b))))
  refine h.mono ?_ ?_
  · change 100 * n + (c * (n ^ 3 + 1) + raw.length + 6 +
      (b * (raw.length + 1) + instruction.length + 6 + 3 * n)) ≤
        (200 + 10 * (z + s + c)) * n ^ 3
    have hcube : n ≤ n ^ 3 := Nat.le_self_pow (by decide) n
    have hzn := Nat.mul_le_mul_left z hcube
    have hct := Nat.le_mul_of_pos_right c (hn.trans hcube)
    rw [Nat.mul_add c, Nat.mul_one,
      show (200 + 10 * (z + s + c)) * n ^ 3 =
        200 * n ^ 3 + 10 * (z * n ^ 3) + 10 * (s * n ^ 3) + 10 * (c * n ^ 3) by ring]
    omega
  · change (s + 109) * n + (c * n + 2 * packed.length + 2 * raw.length + 3 * k + 18 +
      (s + 9 - (k + 3)) + (b * (raw.length + 1) + 2 * raw.length + 2 * instruction.length +
      3 * l + 18 + (s + 9 - (l + 3)) + (n + (s + 9)))) ≤ (200 + 10 * (z + s + c)) * n
    have hk := Nat.sub_le (s + 9) (k + 3)
    have hl := Nat.sub_le (s + 9) (l + 3)
    have hkl : k + l = s := rfl
    have hsn := Nat.le_mul_of_pos_right s hn
    have hpacked : packed.length ≤ n := Nat.le_succ _
    rw [Nat.add_mul s,
      show (200 + 10 * (z + s + c)) * n =
        200 * n + 10 * (z * n) + 10 * (s * n) + 10 * (c * n) by ring]
    omega

private theorem request_length {r : Request} (hq : r.state ≤ descLen r.desc)
    (hi : r.input.getD 0 ≤ descLen r.desc + 1)
    (hl : r.left.getD 0 ≤ descLen r.desc + 1) (hr : r.right.getD 0 ≤ descLen r.desc + 1) :
    (eRequest r).length + 1 ≤ 20 * (descLen r.desc + 1) := by
  have hli := length_eSym_le hi
  have hll := length_eSym_le hl
  have hlr := length_eSym_le hr
  enc_len [eRequest_apply, encDelimited_apply, descLen] at *

/-- A single native controller looks up a fitting key for two simulated work tapes. The selected
tapes comprise blank scratch followed by nine registers: description, active unary state, capped
input symbol, first and second sampled work symbols, result, first work instruction, and two blank
staging registers. The final configuration replaces just the two result words. The input head,
every work head, and all unselected tapes are preserved. The same run has cubic time and linear
visited space in the description length. -/
theorem exists_lookup :
    ∃ scratch, ∀ {K : ℕ} (registers : Fin (scratch + 9) ↪ Fin K),
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State) (C : ℕ),
        ∀ (d : Desc) (q : ℕ) (input left right : Option ℕ) {x : List Bool} (c : Cfg K Bool Unit x),
          q ≤ descLen d → left.getD 0 ≤ descLen d + 1 → right.getD 0 ≤ descLen d + 1 →
          (∀ i, c.workTapes (registers i) =
            tapeOfList (Fin.append (fun _ : Fin scratch => [])
              ![eDesc d, encUnary q, eSym (input.map (min (descLen d + 1))),
                eSym left, eSym right, [], [], [], []] i)) →
          (∀ i, c.workTapePos (registers i) = 0) →
          let result := lookupAction (d, key q input ![left, right])
          let tapes := Function.update
            (Function.update c.workTapes (registers (Fin.natAdd scratch 5))
              (tapeOfList (encOption eAct result))) (registers (Fin.natAdd scratch 6))
            (tapeOfList (encOption eTA (firstWork result)))
          RunsBetween tm c { c with workTapes := tapes }
            (C * (descLen d + 1) ^ 3) (C * (descLen d + 1)) := by
  obtain ⟨s, State, _, tm, C, htm⟩ := exists_lookupWords
  refine ⟨s, fun {K} e => ⟨State, inferInstance, tm.extendTapes e, 8000 * C + K, ?_⟩⟩
  intro d q input left right x c hq hl hr hw hh
  let r : Request := ⟨d, q, input.map (min (descLen d + 1)), left, right⟩
  have hclip : lookupAction (r.desc, requestKey r) = lookupAction (d, key q input ![left, right]) :=
    lookupAction_clip d q input (List.ofFn ![left, right])
  have hi : r.input.getD 0 ≤ descLen d + 1 := by
    cases input with
    | none => exact Nat.zero_le _
    | some i => exact Nat.min_le_left _ _
  let result := lookupAction (d, key q input ![left, right])
  let raw := encOption eAct result
  let instruction := encOption eTA (firstWork result)
  let tapes := Function.update (Function.update c.workTapes (e (Fin.natAdd s 5))
      (tapeOfList raw)) (e (Fin.natAdd s 6)) (tapeOfList instruction)
  have ho (j : Fin (s + 9)) :
      tapes (e j) = tapeOfList (words s r raw instruction [] j) := by
    have hupdate : words s r raw instruction [] =
        Function.update (Function.update (words s r [] [] []) (Fin.natAdd s 5) raw)
          (Fin.natAdd s 6) instruction := by rw [update_result, update_instruction]
    simp only [tapes, hupdate, Function.update_apply, e.injective.eq_iff]
    split_ifs <;> first | rfl | exact hw j
  have hframe (i : Fin K) (hi : i ∉ Set.range e) : tapes i = c.workTapes i := by
    have hne (j : Fin (s + 9)) : i ≠ e j := fun h => hi ⟨j, h.symm⟩
    simp only [tapes, Function.update_of_ne (hne _)]
  have hsmall := htm r x c.inputPos
  dsimp only at hsmall
  rw [hclip] at hsmall
  obtain ⟨pos, hp, h⟩ :=
    hsmall.runsBetween_extendTapes e c rfl (tapes := tapes) hw hh ho hframe
  have hpos : pos = c.inputPos := Fin.ext hp
  subst pos
  rw [List.append_nil] at h
  have hfit := request_length (r := r) hq hi hl hr
  have hpoly := Nat.pow_le_pow_left hfit 3
  refine h.mono ?_ ?_
  · calc
      _ ≤ C * (20 * (descLen d + 1)) ^ 3 := Nat.mul_le_mul_left C hpoly
      _ = (8000 * C) * (descLen d + 1) ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · have h := Nat.mul_le_mul_left C hfit
    have hK : K ≤ K * (descLen d + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hC := Nat.mul_le_mul_right (descLen d + 1) (show 20 * C ≤ 8000 * C by omega)
    exact (Nat.add_le_add (h.trans (by simpa only [← Nat.mul_assoc, Nat.mul_comm C 20] using hC))
      ((Nat.sub_le _ _).trans hK)).trans_eq (Nat.add_mul ..).symm

end Turing.MultiTapeTM.Universal.LocalLookup
