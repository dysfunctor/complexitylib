/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.ProofTreeReplay
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.ReplayQuery
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.GateAnswer
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.WeightGenerator
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.CompilerParametersSpace
import CslibFrontier.Computability.Machines.AuxPDA.StackTransfer
import CslibFrontier.Computability.Machines.AuxPDA.PrefixQuery
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.WorkWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordMoves
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.FinIndex
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size

/-!
# Native proof-tree replay for semi-unbounded circuits

A counting auxiliary pushdown automaton stores pending gates in fixed-width Boolean stack frames.
It inspects each gate using bounded compiled queries, pushes both children of a binary AND in replay
order, and uses one branch per fixed-width OR choice. The stack potential bounds all visits, while
the replay trace identifies each tree of a given weight and is unique at an isolated minimum.

`ReplayVisitLayout` identifies the retained registers and scratch tapes. `ReplayVisitReady`
describes a prepared visit, including the pending stack and reset head positions. For a compiled
circuit family, `exists_compiledReplayRoot` supplies one finite replay machine with a polynomial
all-branches clock and logarithmic workspace. `replayReports` relates its successful traces to
the accumulated tree weight.
-/

public section

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

open _root_.Turing _root_.Turing.CountingAuxPDA
open Cslib.BitString

variable {N k : ℕ} {input : List Bool}

open MultiTapeTM in
/-- A work tape holding a list of length `width` at head `0` supplies a marked interval of width
`width` terminated by a blank cell. -/
private theorem markedInterval_of_tapeOfList {State : Type} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (marks : List Bool) {width : ℕ}
    (hlen : marks.length = width) (hmarks : cfg.tapes.workTapes tape = tapeOfList marks)
    (hhead : cfg.tapes.workTapePos tape = 0) :
    (∀ j < width, (cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ))).isSome) ∧
      cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (width : ℤ)) = none := by
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hmarks, hhead, zero_add, tapeOfList_ofNat, List.getElem?_eq_getElem (hlen.symm ▸ hj)]
    rfl
  · rw [hmarks, hhead, zero_add, tapeOfList_ofNat, List.getElem?_eq_none_iff, hlen]

open MultiTapeTM in
/-- A `RunsBetween` witness for a deterministic multi-tape machine lifts to a bounded, unique
complete occurrence trace in the corresponding `CountingAuxPDA`. -/
private theorem ofDeterministic_runBranch_of_runsBetween {Q : Type}
    (tm : MultiTapeTM k Bool Q) {c d : Cfg k Bool Unit input} {t s : ℕ}
    (h : RunsBetween tm c d t s) (stack : List Bool) :
    let M := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic tm)
    let start : AuxPDA.Cfg k Bool Bool Q input := ⟨c.withState (some tm.q₀), stack⟩
    M.HaltsWithin t start ∧
      ∃! trace, trace.length ≤ t ∧ M.runBranch start trace = some ⟨d.withState none, stack⟩ := by
  have hhalt : (tm.runFrom (c.withState (some tm.q₀)) t).Halted := by
    rw [h.1]
    rfl
  refine ⟨(ofMultiTapeCTM_haltsWithin_iff (MultiTapeCTM.ofDeterministic tm) t _ stack).mpr
      ((MultiTapeCTM.haltsWithin_ofDeterministic_iff tm t _).mpr hhalt), ?_⟩
  have hu := existsUnique_runBranch_ofDeterministic tm
    (⟨c.withState (some tm.q₀), stack⟩ : AuxPDA.Cfg k Bool Bool Q input) t hhalt
  simpa only [h.1] using hu

/-- Compose two deterministic `CountingAuxPDA` runs into a single bounded unique complete trace,
simultaneously lifting a first-phase head-position radius across the bounded second phase. -/
private theorem seq_det_runBranch {First Second : Type}
    (first : CountingAuxPDA k Bool Bool First) (second : CountingAuxPDA k Bool Bool Second)
    (hdet1 : ∀ c : AuxPDA.Cfg k Bool Bool First input, (first.actions c).length ≤ 1)
    (hdet2 : ∀ c : AuxPDA.Cfg k Bool Bool Second input, (second.actions c).length ≤ 1)
    {start mid : AuxPDA.Cfg k Bool Bool First input}
    {out : AuxPDA.Cfg k Bool Bool Second input} {t1 t2 : List ℕ}
    (h1 : first.runBranch start t1 = some mid) (hh1 : mid.Halted)
    (h2 : second.runBranch (Sequential.start second mid) t2 = some out) (hh2 : out.Halted) :
    let M := first.seq second
    let entry := Sequential.left second start
    M.HaltsWithin (t1.length + t2.length) entry ∧
      M.runBranch entry (t1 ++ t2) = some (Sequential.right out) ∧
      (∀ js target, M.runBranch entry js = some target → target.Halted → js = t1 ++ t2) ∧
      ∀ {r : ℕ}, (∀ js m, first.runBranch start js = some m →
          ∀ i, |m.tapes.workTapePos i| ≤ (r : ℤ)) →
        ∀ js target, M.runBranch entry js = some target →
          ∀ i, |target.tapes.workTapePos i| ≤ (r + t2.length : ℕ) := by
  have hfull := Sequential.runBranch_append first second h1 hh1 h2
  have hh : (Sequential.right (First := First) out).Halted := Option.map_eq_none_iff.mpr hh2
  have hdet := seq_actions_length_le_one first second hdet1 hdet2
  have hc := haltsWithin_of_runBranch_of_actions_length_le_one _ hdet hfull hh
  refine ⟨by simpa only [List.length_append] using hc, hfull,
    fun _ _ hr ht => runBranch_unique_of_actions_length_le_one _ hdet hr hfull ht hh,
    fun hpos _ _ hr => Sequential.abs_workTapePos_le_of_short_second first second hdet1 h1 hh1
      hpos (haltsWithin_of_runBranch_of_actions_length_le_one second hdet2 h2 hh2) hr⟩

open MultiTapeTM in
private theorem replayQuery_outputHead {d m : ℕ} {Q : Type}
    (e : Fin (d + 1 + 1) ↪ Fin m) (pre : List Bool) (hne : pre ≠ [])
    (work : Fin (d + 1) → List Bool)
    (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) :
    (embed e (InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
      work [])) tapes heads).workTapePos (e (Fin.last d).castSucc) = 0 := by
  rw [embed_workTapePos_embed, InputPrefix.config_wordsCfg pre hne]
  change Fin.lastCases (motive := fun _ : Fin (d + 1 + 1) => ℤ) 1
    (fun _ => 0) (Fin.last d).castSucc = 0
  exact Fin.lastCases_castSucc _

open MultiTapeTM in
private theorem replayQuery_outputWord {d m : ℕ} {Q : Type}
    (e : Fin (d + 1 + 1) ↪ Fin m) (pre answer : List Bool) (hne : pre ≠ [])
    (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) :
    (embed e (InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
      (Function.update (fun _ => []) (Fin.last d) answer) [])) tapes heads).workTapes
        (e (Fin.last d).castSucc) = tapeOfList answer := by
  rw [embed_workTapes_embed, InputPrefix.config_wordsCfg pre hne]
  change Fin.lastCases (motive := fun _ : Fin (d + 1 + 1) => ℤ → Option Bool)
    (fun z => tapeOfList pre (z - 1))
    (fun j => tapeOfList (Function.update (fun _ => []) (Fin.last d) answer j))
    (Fin.last d).castSucc = _
  rw [Fin.lastCases_castSucc, Function.update_self]

/-- A prepared reversed gate frame is pushed by the native machine in one pass. The original
stack is retained and only the designated work head moves, to the end of the frame. -/
private theorem pushGateFrame_runBranch (tape : Fin k) (cfg : AuxPDA.Cfg k Bool Bool Unit input)
    (g : Fin N) (pending : List (Fin N)) (hstate : cfg.tapes.state = some ())
    (hstack : cfg.stack = pendingGateBits pending)
    (hword : ∀ j ≤ N.size,
      cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ)) =
        (finWord g).reverse[j]?) :
    ∃ out, (pushWorkWord tape).runBranch cfg (List.replicate (N.size + 1) 0) = some out ∧
      out.Halted ∧ out.stack = pendingGateBits (g :: pending) ∧
        out.tapes.workTapes = cfg.tapes.workTapes ∧
        out.tapes.workTapePos = Function.update cfg.tapes.workTapePos tape
          (cfg.tapes.workTapePos tape + (N.size : ℤ)) ∧
        out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output := by
  let frame := finWord g
  have hlen : frame.reverse.length = N.size := by
    rw [List.length_reverse]
    exact length_finWord g
  have h := pushWorkWord_runBranch tape cfg frame.reverse hstate
    (by simpa only [hlen] using hword)
  rw [hlen] at h
  exact ⟨_, h, rfl, by simp [pendingGateBits, hstack, frame], rfl, rfl, rfl, rfl⟩

open MultiTapeTM in
/-- Pop a gate frame into the marked register and rewind its head for inspection. -/
private noncomputable def popGateRegister (tape : Fin k) :
    CountingAuxPDA k Bool Bool (Unit ⊕ RewindWorkState) :=
  (popWorkWord tape).seq (rewindAuxWorkWord tape)

open MultiTapeTM in
/-- Popping and rewinding a gate offers at most one transition per configuration. -/
private theorem popGateRegister_actions_length_le_one (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input) :
    ((popGateRegister tape).actions cfg).length ≤ 1 :=
  seq_actions_length_le_one (popWorkWord tape) (rewindAuxWorkWord tape)
    (popWorkWord_actions_length_le_one tape) (rewindAuxWorkWord_actions_length_le_one tape) cfg

open MultiTapeTM in
/-- The popped gate becomes a complete binary word with its head at cell zero.
The other work tapes, input cursor, and pending gate frames below the popped frame are preserved.
The pop and rewind use a single complete trace, within `2 * N.size + 3` transitions. -/
private theorem popGateRegister_runBranch (tape : Fin k) (cfg : AuxPDA.Cfg k Bool Bool Unit input)
    (g : Fin N) (pending : List (Fin N)) (marks : List Bool)
    (hlen : marks.length = N.size) (hstate : cfg.tapes.state = some ())
    (hstack : cfg.stack = pendingGateBits (g :: pending))
    (hmarks : cfg.tapes.workTapes tape = tapeOfList marks)
    (hhead : cfg.tapes.workTapePos tape = 0) :
    let entry := Sequential.left (rewindAuxWorkWord tape) cfg
    let word := finWord g
    let finish : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input :=
      ⟨{ cfg.tapes.withState none with
        workTapes := Function.update cfg.tapes.workTapes tape (tapeOfList word) },
        pendingGateBits pending⟩
    (popGateRegister tape).HaltsWithin (2 * N.size + 3) entry ∧
      ∃! trace, (popGateRegister tape).runBranch entry trace = some finish := by
  let word := finWord g
  have hw : word.length = N.size := length_finWord g
  let mid : AuxPDA.Cfg k Bool Bool Unit input :=
    ⟨{ cfg.tapes with
      state := none
      workTapes := Function.update cfg.tapes.workTapes tape (tapeOfList word)
      workTapePos := Function.update cfg.tapes.workTapePos tape (word.length : ℤ) },
      pendingGateBits pending⟩
  obtain ⟨hmarks', hblank⟩ := markedInterval_of_tapeOfList tape cfg marks (hlen.trans hw.symm)
    hmarks hhead
  have hpop : (popWorkWord tape).runBranch cfg (List.replicate (word.length + 1) 0) =
      some mid := by
    have hr := popWorkWord_runBranch tape cfg word (pendingGateBits pending) hstate
      (by simpa only [word, pendingGateBits, List.flatMap_cons] using hstack) hmarks' hblank
    simpa only [hmarks, hhead, zero_add,
      CopyBlock.writeBlock_tapeOfList marks word (hlen.trans hw.symm), mid] using hr
  obtain ⟨rewindTrace, ⟨htime, hrewind⟩, _⟩ := rewindAuxWorkWord_runBranch tape mid word
    word.length (Function.update_self _ _ _) (Function.update_self _ _ _) le_rfl
  obtain ⟨hc, hfull, huniq, _⟩ := seq_det_runBranch (popWorkWord tape) (rewindAuxWorkWord tape)
    (popWorkWord_actions_length_le_one tape) (rewindAuxWorkWord_actions_length_le_one tape)
    hpop rfl hrewind rfl
  simp only [mid, Function.update_idem,
    show Function.update cfg.tapes.workTapePos tape 0 = cfg.tapes.workTapePos by
      rw [← hhead, Function.update_eq_self],
    Sequential.right, Cfg.withState] at hfull
  refine ⟨hc.mono (by simp only [List.length_replicate]; omega), _, hfull, fun _ hr =>
    huniq _ _ hr rfl⟩

/-! ## Gate visit controller -/

/-- Work tapes shared by the native gate visit and its query phases.
A caller prepares the popped-frame interval before entering the visit. -/
structure GateVisitTapes (k : ℕ) where
  /-- The marked interval into which the popped gate is read. -/
  frame : Fin k
  /-- The reversed frame of the left or sole AND child. -/
  left : Fin k
  /-- The reversed frame of the right AND child. -/
  right : Fin k
  /-- The marked interval in which an OR child word is guessed. -/
  guess : Fin k
  /-- A flag whose false value tells the surrounding replay loop to reject. -/
  status : Fin k
  /-- The first three gate-kind bits at three work heads, in code order. -/
  tagBits : Fin 3 → Fin k

/-- Read the gate-kind prefix using the tags of `encGateKind`, with payloads omitted.
A missing prefix bit required by the tag selects rejection. -/
private def gateVisitKind (tapes : GateVisitTapes k) (_ : Option Bool) (work : Fin k → Option Bool)
    (_ : Option Bool) : GateKind Unit :=
  match work (tapes.tagBits 0), work (tapes.tagBits 1), work (tapes.tagBits 2) with
  | some false, some b, _ => .leaf b
  | some true, some true, _ => .or
  | some true, some false, some false => .and (.unary ())
  | some true, some false, some true => .and (.binary () ())
  | _, _, _ => .leaf false

/-- The dispatcher's local view agrees with the existing gate encoding. The three cells
supply the first three code bits, with blank cells if the code ends earlier. -/
private theorem gateVisitKind_of_encoding {G : Type} (tapes : GateVisitTapes k)
    (child : G ↪ List Bool) (kind : GateKind G) (work : Fin k → Option Bool)
    (h : ∀ i : Fin 3, work (tapes.tagBits i) = (encGateKind child kind)[i.val]?)
    (inp top : Option Bool) :
    gateVisitKind tapes inp work top = kind.map (fun _ => ()) := by
  rw [gateVisitKind, h 0, h 1, h 2]
  cases kind with
  | leaf b => rfl
  | and inputs => cases inputs <;> rfl
  | or => rfl

private theorem gateVisitKind_congr {State State' : Type} (tapes : GateVisitTapes k)
    {c : AuxPDA.Cfg k Bool Bool State input} {d : AuxPDA.Cfg k Bool Bool State' input}
    (h : ∀ i : Fin 3, d.tapes.workTapeSymbols (tapes.tagBits i) =
      c.tapes.workTapeSymbols (tapes.tagBits i)) :
    gateVisitKind tapes d.tapes.inputSymbol d.tapes.workTapeSymbols d.topSym =
      gateVisitKind tapes c.tapes.inputSymbol c.tapes.workTapeSymbols c.topSym := by
  simp only [gateVisitKind, h 0, h 1, h 2]

open MultiTapeTM in
/-- Read a buffered inspection answer on the controller's selected tag and child tapes. -/
private noncomputable def decodeGateAnswerAux (e : Fin 7 ↪ Fin k) :
    CountingAuxPDA k Bool Bool GateAnswerDecoderState :=
  ofMultiTapeCTM (MultiTapeCTM.ofDeterministic
    ((decodeGateAnswer (Function.Embedding.refl (Fin 7))).extendTapes e))

open MultiTapeTM in
/-- The decoder sets the controller's local view and delivers both child payloads with heads
at their first cells. It preserves unselected tapes, the stack, and the physical input cursor.
Only the seven selected work heads need to start at cell zero. -/
private theorem decodeGateAnswerAux_runBranch (tapes : GateVisitTapes k) (e : Fin 7 ↪ Fin k)
    (htag : ∀ i : Fin 3, tapes.tagBits i = e ((i.castAdd 2).castAdd 2))
    (hleft : tapes.left = e 3) (hright : tapes.right = e 4)
    (kind : GateKind (List Bool)) (pos : Fin (input.length + 2)) (ws : Fin 7 → List Bool)
    (tapeCells : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ) (stack output : List Bool)
    (hsource : ws 5 = encGateKind encBits kind) (hscratch : ws 6 = [])
    (hblank : ∀ i : Fin 5, ws (i.castAdd 2) = []) :
    let idTapes := Function.Embedding.refl (Fin 7)
    let tm := (decodeGateAnswer idTapes).extendTapes e
    let M := decodeGateAnswerAux e
    let start := embed e (wordsCfgAt input pos (some M.q₀) ws output) tapeCells heads
    let done := embed e (wordsCfgAt input pos (none : Option GateAnswerDecoderState)
      (decodedGateAnswerWords idTapes kind ws) output) tapeCells heads
    let time := 30 * (encGateKind encBits kind).length + 80
    (MultiTapeNTM.RunPath.ofDeterministic tm start time).space ≤
      30 * (encGateKind encBits kind).length + 130 + (k - 7) ∧
      M.HaltsWithin time ⟨start, stack⟩ ∧
      (∃! trace, trace.length ≤ time ∧ M.runBranch ⟨start, stack⟩ trace = some ⟨done, stack⟩) ∧
      gateVisitKind tapes done.inputSymbol done.workTapeSymbols stack.head? =
        kind.map (fun _ => ()) ∧
      done.workTapes tapes.left = tapeOfList (gateAnswerWord (.inr true) kind) ∧
      done.workTapes tapes.right = tapeOfList (gateAnswerWord (.inr false) kind) := by
  intro idTapes tm M start done time
  let localTM := decodeGateAnswer idTapes
  let before := wordsCfgAt input pos (some localTM.q₀) ws output
  have hm : M.q₀ = localTM.q₀ := by
    simp [M, localTM, idTapes, decodeGateAnswerAux, ofMultiTapeCTM,
      MultiTapeCTM.ofDeterministic, MultiTapeTM.extendTapes, MultiTapeTM.adapt]
  obtain ⟨p', _, _, hrun, ⟨_, hp', rfl, rfl⟩, hspace⟩ :=
    transformsWordsAt_decodeGateAnswer idTapes kind input pos.val ws hsource hscratch hblank
      input pos ws output ⟨rfl, rfl, rfl⟩
  rw [Fin.ext hp', List.append_nil] at hrun
  have he : tm.runFrom start time = done := by
    dsimp only [tm, start, done]
    rw [hm, runFrom_embed, hrun]
  have hh : (tm.runFrom start time).Halted := he ▸ rfl
  have hdest (j : Fin 5) :
      done.workTapes (e (j.castAdd 2)) = tapeOfList (gateAnswerWord (gateAnswerPartAt j) kind) := by
    rw [embed_workTapes_embed]
    exact congrArg tapeOfList (decodedGateAnswerWords_destination idTapes kind ws j)
  have htrace := existsUnique_runBranch_ofDeterministic tm
    (⟨start, stack⟩ : AuxPDA.Cfg k Bool Bool _ input) time hh
  rw [he] at htrace
  refine ⟨?_,
    (ofMultiTapeCTM_haltsWithin_iff (MultiTapeCTM.ofDeterministic tm) time start stack).mpr
      ((MultiTapeCTM.haltsWithin_ofDeterministic_iff tm time start).mpr hh),
    htrace,
    gateVisitKind_of_encoding tapes encBits kind _ (fun i => by
      rw [htag, embed_workTapeSymbols_embed]
      change tapeOfList (decodedGateAnswerWords idTapes kind ws
        (idTapes ((i.castAdd 2).castAdd 2))) 0 = _
      rw [decodedGateAnswerWords_destination idTapes, tapeOfList_zero,
        show gateAnswerPartAt (i.castAdd 2) = .inl i by fin_cases i <;> rfl, gateAnswerWord]
      cases (encGateKind encBits kind)[i.val]? <;> rfl) _ _,
    hleft ▸ hdest 3, hright ▸ hdest 4⟩
  rw [show start = embed e before tapeCells heads by simp [start, before, hm]]
  exact (space_embed_le localTM e before tapeCells heads time).trans (Nat.add_le_add_right hspace _)

/-- Finish a leaf case, leaving the stack in place and setting the rejection flag if false. -/
private def finishGateLeaf (tapes : GateVisitTapes k) (truth : Bool) :
    CountingAuxPDA k Bool Bool Unit where
  q₀ := ()
  tr _ _ _ _ :=
    [⟨⟨0, fun i => (if truth = false ∧ i = tapes.status then some (some false) else none, 0),
      none, none⟩, .stay⟩]

/-- The leaf transition keeps the pending stack and all head positions. A false leaf
clears the success flag, and a true leaf leaves all tape contents unchanged. -/
private theorem finishGateLeaf_runBranch (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (truth : Bool) (hstate : cfg.tapes.state = some ()) :
    ∃ out, (finishGateLeaf tapes truth).runBranch cfg [0] = some out ∧
      out.Halted ∧ out.stack = cfg.stack ∧
      out.tapes.workTapeSymbols tapes.status =
        (if truth then cfg.tapes.workTapeSymbols tapes.status else some false) ∧
      out.tapes.workTapePos = cfg.tapes.workTapePos ∧
      out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output ∧
      ∀ i, truth = true ∨ i ≠ tapes.status → out.tapes.workTapes i = cfg.tapes.workTapes i := by
  let act : Turing.Action k Bool Unit :=
    ⟨0, fun i => (if truth = false ∧ i = tapes.status then some (some false) else none, 0),
      none, none⟩
  let done : AuxPDA.Cfg k Bool Bool Unit input := ⟨act.apply cfg.tapes, cfg.stack⟩
  refine ⟨done, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [runBranch_cons, step?, actions, hstate, finishGateLeaf, List.getElem?_cons_zero,
      Option.bind_some, AuxPDA.Action.apply?, AuxPDA.StackOp.apply?_stay, Option.map_some,
      runBranch_nil, act, done]
  · cases truth <;> simp [done, act, Turing.Action.apply, Cfg.workTapeSymbols]
  · funext i
    simp [done, act, Turing.Action.apply]
  · exact moveInputPos_zero _
  · simp [done, act, Turing.Action.apply]
  · intro i hi
    have hwrite : ¬ (truth = false ∧ i = tapes.status) := by
      rintro ⟨hf, rfl⟩
      simp [hf] at hi
    funext z
    change (act.apply cfg.tapes).workTapes i z = _
    rw [Turing.Action.apply_workTapes_eq_ite]
    simp [act, hwrite]

/-- Push the prepared child frame only on a true verdict. A blank verdict also rejects. -/
private def orTransfer (tapes : GateVisitTapes k) :
    CountingAuxPDA k Bool Bool (Option (Σ _ : Bool, Unit)) :=
  dispatch (fun valid => if valid then pushWorkWord tapes.left else finishGateLeaf tapes false)
    (fun _ work _ => (work tapes.status).getD false)

/-- A rejected OR child leaves the stack and head positions unchanged and records a false
status. Every other work tape, the physical input cursor and the output are preserved. -/
private theorem orTransfer_rejected {State : Type} (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool State input)
    (h : (cfg.tapes.workTapeSymbols tapes.status).getD false = false) :
    ∃ out, (orTransfer tapes).runBranch (Dispatch.entry (fun _ : Bool => Unit) cfg)
        [0, 0] = some out ∧ out.Halted ∧ out.stack = cfg.stack ∧
        out.tapes.workTapeSymbols tapes.status = some false ∧
        out.tapes.workTapePos = cfg.tapes.workTapePos ∧
        out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output ∧
        ∀ i, i ≠ tapes.status → out.tapes.workTapes i = cfg.tapes.workTapes i := by
  unfold orTransfer
  rw [Dispatch.runBranch_entry]
  simp only [Dispatch.selected, h, ite_true, Bool.false_eq_true, ite_false]
  obtain ⟨out, hr, hh, hs, hf, hheads, hinput, houtput, hwork⟩ :=
    finishGateLeaf_runBranch tapes ⟨cfg.tapes.withState (some ()), cfg.stack⟩ false rfl
  refine ⟨Dispatch.embed (State := fun _ : Bool => Unit) false out, ?_,
    (Dispatch.embed_halted_iff (State := fun _ : Bool => Unit) false out).mpr hh,
    hs, hf, hheads, hinput, houtput, fun i hi => hwork i (Or.inr hi)⟩
  change ((finishGateLeaf tapes false).runBranch
    ⟨cfg.tapes.withState (some ()), cfg.stack⟩ [0]).map
      (Dispatch.embed (State := fun _ : Bool => Unit) false) = _
  rw [hr]
  rfl

/-- A true OR verdict and a prepared child buffer push exactly the corresponding gate
frame above the old pending frames. Only the child head moves. -/
private theorem orTransfer_accepted {State : Type} (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (g : Fin N) (pending : List (Fin N))
    (hdisjoint : tapes.left ≠ tapes.status)
    (h : cfg.tapes.workTapeSymbols tapes.status = some true)
    (hstack : cfg.stack = pendingGateBits pending)
    (hword : ∀ j ≤ N.size,
      cfg.tapes.workTapes tapes.left (cfg.tapes.workTapePos tapes.left + (j : ℤ)) =
        (finWord g).reverse[j]?) :
    ∃ out, (orTransfer tapes).runBranch (Dispatch.entry (fun _ : Bool => Unit) cfg)
        (0 :: List.replicate (N.size + 1) 0) = some out ∧
        out.Halted ∧ out.stack = pendingGateBits (g :: pending) ∧
        out.tapes.workTapeSymbols tapes.status = some true ∧
        out.tapes.workTapePos = Function.update cfg.tapes.workTapePos tapes.left
          (cfg.tapes.workTapePos tapes.left + (N.size : ℤ)) ∧
        out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output ∧
        out.tapes.workTapes = cfg.tapes.workTapes := by
  let start : AuxPDA.Cfg k Bool Bool Unit input :=
    ⟨cfg.tapes.withState (some ()), cfg.stack⟩
  obtain ⟨out, hr, hh, hs, hwork, hheads, hinput, houtput⟩ :=
    pushGateFrame_runBranch tapes.left start g pending rfl hstack hword
  let tagged := Dispatch.embed (State := fun _ : Bool => Unit) true out
  refine ⟨tagged, ?_, ?_, hs, ?_, hheads, hinput, houtput, hwork⟩
  · unfold orTransfer
    rw [Dispatch.runBranch_entry]
    simp only [Dispatch.selected, h, Option.getD_some, ite_true]
    change ((pushWorkWord tapes.left).runBranch start (List.replicate (N.size + 1) 0)).map
      (Dispatch.embed (State := fun _ : Bool => Unit) true) = _
    rw [hr]
    rfl
  · have he : out.tapes.state = none := hh
    change (Dispatch.embed (State := fun _ : Bool => Unit) true out).tapes.state = none
    simp [Dispatch.embed, AuxPDA.Cfg.mapState, he]
  · change out.tapes.workTapes tapes.status (out.tapes.workTapePos tapes.status) = some true
    rw [hwork, hheads, Function.update_of_ne hdisjoint.symm]
    exact h

/-- Read the optional OR answer on the left child tape. Record its verdict and advance past
the presence tag on success, leaving the head at the reversed child frame. -/
private def prepareOrAnswer (tapes : GateVisitTapes k) : CountingAuxPDA k Bool Bool Unit where
  q₀ := ()
  tr _ _ work _ :=
    let valid := work tapes.left == some true
    [⟨⟨0, fun i => (if i = tapes.status then some (some valid) else none,
      if valid && i == tapes.left then 1 else 0), none, none⟩, .stay⟩]

/-- A buffered OR answer becomes the local verdict and child interval expected by
`orTransfer`. The preparation step writes the status cell and advances the child head past a
present tag. It preserves the stack, the other work tapes, the input cursor and the output. -/
private theorem prepareOrAnswer_runBranch (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (answer : Option (List Bool))
    (hstate : cfg.tapes.state = some ()) (hdisjoint : tapes.left ≠ tapes.status)
    (hword : ∀ j : ℕ,
      cfg.tapes.workTapes tapes.left (cfg.tapes.workTapePos tapes.left + (j : ℤ)) =
        (MultiTapeTM.encSilentOption MultiTapeTM.encBits answer)[j]?) :
    ∃ out, (prepareOrAnswer tapes).runBranch cfg [0] = some out ∧
      out.Halted ∧ out.stack = cfg.stack ∧
        out.tapes.workTapeSymbols tapes.status = some answer.isSome ∧
        (∀ word, answer = some word → ∀ j : ℕ,
          out.tapes.workTapes tapes.left (out.tapes.workTapePos tapes.left + (j : ℤ)) =
            word[j]?) ∧
        out.tapes.workTapePos =
          (if answer.isSome then Function.update cfg.tapes.workTapePos tapes.left
            (cfg.tapes.workTapePos tapes.left + 1) else cfg.tapes.workTapePos) ∧
        out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output ∧
        ∀ i, i ≠ tapes.status → out.tapes.workTapes i = cfg.tapes.workTapes i := by
  let valid := (cfg.tapes.workTapeSymbols tapes.left == some true)
  have hv : valid = answer.isSome := by
    have h := hword 0
    cases answer <;> simpa [valid, Cfg.workTapeSymbols, MultiTapeTM.encBits_apply] using
      congrArg (· == some true) h
  let act : Turing.Action k Bool Unit :=
    ⟨0, fun i => (if i = tapes.status then some (some valid) else none,
      if valid && i == tapes.left then 1 else 0), none, none⟩
  let out : AuxPDA.Cfg k Bool Bool Unit input := ⟨act.apply cfg.tapes, cfg.stack⟩
  refine ⟨out, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [runBranch_cons, step?, actions, hstate, prepareOrAnswer, List.getElem?_cons_zero,
      Option.bind_some, AuxPDA.Action.apply?, AuxPDA.StackOp.apply?_stay, Option.map_some,
      runBranch_nil, valid, act, out]
  · simp [out, act, Turing.Action.apply, Cfg.workTapeSymbols, hdisjoint.symm, hv]
  · rintro word rfl j
    have hn : ((j + 1 : ℕ) : ℤ) = 1 + j := by push_cast; omega
    simpa only [out, act, Turing.Action.apply, hdisjoint, ite_false, hv, Option.isSome_some,
      beq_self_eq_true, Bool.and_self, ite_true, hn, SignType.coe_one, Int.add_assoc,
      MultiTapeTM.encSilentOption_some, MultiTapeTM.encBits_apply, List.getElem?_cons_succ] using
      hword (j + 1)
  · funext i
    cases answer <;> by_cases hi : i = tapes.left <;>
      simp [out, act, Turing.Action.apply, hv, hi]
  · exact moveInputPos_zero _
  · simp [out, act, Turing.Action.apply]
  · intro i hi
    funext z
    change (act.apply cfg.tapes).workTapes i z = _
    rw [Turing.Action.apply_workTapes_eq_ite]
    simp [act, hi]

/-- Interpret a buffered optional frame at its first cell, then either push it or reject. -/
private def transferOrAnswer (tapes : GateVisitTapes k) :
    CountingAuxPDA k Bool Bool (Unit ⊕ Option (Σ _ : Bool, Unit)) :=
  (prepareOrAnswer tapes).seq (orTransfer tapes)

private theorem transferOrAnswer_actions_length_le_one (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool (Unit ⊕ Option (Σ _ : Bool, Unit)) input) :
    ((transferOrAnswer tapes).actions cfg).length ≤ 1 := by
  apply seq_actions_length_le_one
  · intro c
    cases hc : c.tapes.state <;> simp [actions, hc, prepareOrAnswer]
  · intro c
    unfold orTransfer
    apply Dispatch.actions_length_le_one
    intro valid d
    cases valid
    · cases hd : d.tapes.state <;> simp [actions, hd, finishGateLeaf]
    · exact pushWorkWord_actions_length_le_one tapes.left d

/-- The tagged result of a query selects a stack transfer. A present child is pushed above the
old stack and its head moves to the closing blank. An absent result leaves the stack and heads
unchanged. The status is the only work tape whose contents may change. -/
private theorem transferOrAnswer_runBranch (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (child : Option (Fin N)) (pending : List (Fin N))
    (hstate : cfg.tapes.state = some ()) (hdisjoint : tapes.left ≠ tapes.status)
    (hstack : cfg.stack = pendingGateBits pending)
    (hword : ∀ j : ℕ,
      cfg.tapes.workTapes tapes.left (cfg.tapes.workTapePos tapes.left + (j : ℤ)) =
        (MultiTapeTM.encSilentOption MultiTapeTM.encBits
          (child.map fun g => (finWord g).reverse))[j]?) :
    ∃ out, (transferOrAnswer tapes).runBranch (Sequential.left (orTransfer tapes) cfg)
        (0 :: if child.isSome then 0 :: List.replicate (N.size + 1) 0 else [0, 0]) = some out ∧
      out.Halted ∧ out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
        out.tapes.workTapePos =
          (if child.isSome then Function.update cfg.tapes.workTapePos tapes.left
            (cfg.tapes.workTapePos tapes.left + (N.size : ℤ) + 1) else cfg.tapes.workTapePos) ∧
        out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output ∧
        ∀ i, i ≠ tapes.status → out.tapes.workTapes i = cfg.tapes.workTapes i := by
  obtain ⟨mid, hmid, hmhalt, hmstack, hflag, hframe, hmheads, hminput, hmoutput, hmwork⟩ :=
    prepareOrAnswer_runBranch tapes cfg _ hstate hdisjoint hword
  cases child with
  | none =>
    have hfalse : (mid.tapes.workTapeSymbols tapes.status).getD false = false := by
      simp [hflag]
    obtain ⟨out, hrun, hh, hstack', hstatus, hheads, hinput, houtput, hwork⟩ :=
      orTransfer_rejected tapes mid hfalse
    have hr := Sequential.runBranch_append (prepareOrAnswer tapes) (orTransfer tapes)
      hmid hmhalt hrun
    exact ⟨Sequential.right out, hr, Option.map_eq_none_iff.mpr hh,
      hstack'.trans (hmstack.trans hstack), hstatus, hheads.trans hmheads,
      hinput.trans hminput, houtput.trans hmoutput, fun i hi => (hwork i hi).trans (hmwork i hi)⟩
  | some g =>
    obtain ⟨out, hrun, hh, hstack', hstatus, hheads, hinput, houtput, hwork⟩ :=
      orTransfer_accepted tapes mid g pending hdisjoint
      (by simpa only [Option.map_some, Option.isSome_some] using hflag)
      (hmstack.trans hstack) (fun j _ => hframe _ rfl j)
    have hr := Sequential.runBranch_append (prepareOrAnswer tapes) (orTransfer tapes)
      hmid hmhalt hrun
    refine ⟨Sequential.right out, hr, Option.map_eq_none_iff.mpr hh, hstack', hstatus, ?_,
      hinput.trans hminput, houtput.trans hmoutput,
      fun i hi => (congrFun hwork i).trans (hmwork i hi)⟩
    change out.tapes.workTapePos = _
    have hp : mid.tapes.workTapePos = Function.update cfg.tapes.workTapePos tapes.left
        (cfg.tapes.workTapePos tapes.left + 1) := hmheads
    rw [hheads, hp, Function.update_self, Function.update_idem]
    simp [add_right_comm]

open MultiTapeTM in
/-- Consume the buffered output of a deterministic OR-child check. The composed machine
has a unique complete trace, and its transfer preserves the non-status tape contents,
physical input cursor and output left by the check. Transferring the answer enlarges the
work-head bound of the check by at most the frame width plus three. -/
private theorem transferOrAnswer_after_runBranch {State : Type}
    (check : CountingAuxPDA k Bool Bool State)
    (hdet : ∀ cfg : AuxPDA.Cfg k Bool Bool State input, (check.actions cfg).length ≤ 1)
    (tapes : GateVisitTapes k) (child : Option (Fin N)) (pending : List (Fin N))
    (hstatus : tapes.left ≠ tapes.status)
    {start done : AuxPDA.Cfg k Bool Bool State input} {indices : List ℕ}
    (hrun : check.runBranch start indices = some done) (hdone : done.Halted)
    (hstack : done.stack = pendingGateBits pending)
    (hword : ∀ j : ℕ,
      done.tapes.workTapes tapes.left (done.tapes.workTapePos tapes.left + (j : ℤ)) =
        (encSilentOption encBits
          (child.map fun g => (finWord g).reverse))[j]?) :
    let machine := check.seq (transferOrAnswer tapes)
    let entry := Sequential.left (transferOrAnswer tapes) start
    let suffix := 0 :: if child.isSome then 0 :: List.replicate (N.size + 1) 0 else [0, 0]
    let trace := indices ++ suffix
    machine.HaltsWithin trace.length entry ∧ (∃ out, machine.runBranch entry trace = some out ∧
      out.Halted ∧ out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
        out.tapes.workTapePos =
          (if child.isSome then Function.update done.tapes.workTapePos tapes.left
            (done.tapes.workTapePos tapes.left + (N.size : ℤ) + 1) else done.tapes.workTapePos) ∧
        out.tapes.inputPos = done.tapes.inputPos ∧ out.tapes.output = done.tapes.output ∧
        (∀ i, i ≠ tapes.status → out.tapes.workTapes i = done.tapes.workTapes i) ∧
        ∀ js target, machine.runBranch entry js = some target → target.Halted → js = trace) ∧
      ∀ {r : ℕ}, (∀ choices out, check.runBranch start choices = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (r : ℤ)) →
        ∀ choices out, machine.runBranch entry choices = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (r + (N.size + 3) : ℕ) := by
  intro machine entry suffix trace
  let next : AuxPDA.Cfg k Bool Bool Unit input := ⟨done.tapes.withState (some ()), done.stack⟩
  obtain ⟨out, hrun', hhalt, hstack', hflag, hheads, hinput, houtput, hwork⟩ :=
    transferOrAnswer_runBranch tapes next child pending rfl hstatus hstack hword
  have htransfer : (transferOrAnswer tapes).runBranch
      (Sequential.start (transferOrAnswer tapes) done) suffix = some out := by
    simpa only [Sequential.left, Sequential.start, next, Cfg.mapState, Cfg.withState,
      transferOrAnswer, seq_q₀, prepareOrAnswer, Option.elim_some] using hrun'
  obtain ⟨hc, hfull, huniq, hrad⟩ := seq_det_runBranch check (transferOrAnswer tapes) hdet
    (transferOrAnswer_actions_length_le_one tapes) hrun hdone htransfer hhalt
  refine ⟨by simpa only [trace, List.length_append] using hc,
    ⟨_, hfull, Option.map_eq_none_iff.mpr hhalt, hstack', hflag, hheads, hinput, houtput, hwork,
      huniq⟩,
    fun hpos js final hr i => (hrad hpos js final hr i).trans (Int.ofNat_le.mpr
      (Nat.add_le_add_left (by cases child <;> simp [suffix]) _))⟩

/-- The internal states of each gate case. The OR case guesses, checks, and then dispatches
to a transfer or a rejecting halt. -/
private abbrev GateCaseState (Check : Type) : GateKind Unit → Type
  | .leaf _ | .and (.unary _) => Unit
  | .and (.binary _ _) => Unit ⊕ Unit
  | .or => Unit ⊕ (Check ⊕ (Unit ⊕ Option (Σ _ : Bool, Unit)))

/-- Handle a gate kind after inspection. The AND cases push their prepared child frames with
the left child on top. The OR case guesses a marked word, checks it, and interprets the buffered
optional child frame. -/
private def gateVisitCase (tapes : GateVisitTapes k) {Check : Type}
    (orCheck : CountingAuxPDA k Bool Bool Check) :
    (kind : GateKind Unit) → CountingAuxPDA k Bool Bool (GateCaseState Check kind)
  | .leaf b => finishGateLeaf tapes b
  | .and (.unary _) => pushWorkWord tapes.left
  | .and (.binary _ _) => (pushWorkWord tapes.right).seq (pushWorkWord tapes.left)
  | .or => (guessWorkWord tapes.guess).seq (orCheck.seq (transferOrAnswer tapes))

open MultiTapeCTM.GuessMachine in
/-- A uniform bound on the completed continuation for each guessed word bounds every
branch of the OR visit. The marked guess contributes one occurrence per bit and one halt. -/
private theorem gateVisitCase_or_haltsWithin {Check : Type} (tapes : GateVisitTapes k)
    (check : CountingAuxPDA k Bool Bool Check)
    (hdet : ∀ cfg : AuxPDA.Cfg k Bool Bool Check input, (check.actions cfg).length ≤ 1)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (width fuel : ℕ)
    (hstate : cfg.tapes.state = some ())
    (hmarks : ∀ j < width, (cfg.tapes.workTapes tapes.guess
      (cfg.tapes.workTapePos tapes.guess + (j : ℤ))).isSome)
    (hblank : cfg.tapes.workTapes tapes.guess (cfg.tapes.workTapePos tapes.guess + (width : ℤ)) =
      none)
    (hvisit : ∀ word : List Bool, word.length = width → ∃ suffix out, suffix.length ≤ fuel ∧
      (gateVisitCase tapes check .or).runBranch
        (Sequential.left (check.seq (transferOrAnswer tapes)) cfg) (trace word ++ suffix) =
          some out ∧ out.Halted) :
    (gateVisitCase tapes check .or).HaltsWithin (width + 1 + fuel)
      (Sequential.left (check.seq (transferOrAnswer tapes)) cfg) := by
  let guesser := guessWorkWord (StackSym := Bool) tapes.guess
  let continuation := check.seq (transferOrAnswer tapes)
  have hfirst := guessWorkWord_haltsWithin tapes.guess cfg width hstate hmarks hblank
  change (guesser.seq continuation).HaltsWithin _ _
  apply Sequential.haltsWithin_left guesser continuation hfirst
  intro before middle hrun hh
  have hmem : before ∈ guesser.branches (width + 1) cfg :=
    (mem_branches_iff _ _ _ _).mpr ⟨hfirst.length_le hrun, middle, hrun, hh⟩
  obtain ⟨word, hlen, rfl⟩ :=
    (guessWorkWord_mem_branches tapes.guess cfg width hstate hmarks hblank before).mp hmem
  obtain ⟨suffix, out, ht, hvisit', ho⟩ := hvisit word hlen
  change (guesser.seq continuation).runBranch
    (Sequential.left continuation cfg) (trace word ++ suffix) = some out at hvisit'
  rw [Sequential.runBranch_suffix guesser continuation hrun hh, Option.map_eq_some_iff] at hvisit'
  obtain ⟨final, hr, rfl⟩ := hvisit'
  have hboth := seq_actions_length_le_one check (transferOrAnswer tapes)
    hdet (transferOrAnswer_actions_length_le_one tapes)
  exact (haltsWithin_of_runBranch_of_actions_length_le_one continuation hboth hr
    (Option.map_eq_none_iff.mp ho)).mono ht

open MultiTapeTM in
/-- Rewind the freshly written child word and pass it with the parent to a packed query. -/
private noncomputable def packedOrCheck {Q : Type} (tm : MultiTapeTM k Bool Q)
    (layout : Fin (k + 1) ↪ Fin N) (e : Fin 4 ↪ Fin N) :=
  (rewindAuxWorkWord (e 3)).seq (packedPrefixQuery tm layout e Bool)

open MultiTapeTM in
/-- Rewinding and running the packed OR query offer at most one transition per configuration. -/
private theorem packedOrCheck_actions_length_le_one {Q : Type} (tm : MultiTapeTM k Bool Q)
    (layout : Fin (k + 1) ↪ Fin N) (e : Fin 4 ↪ Fin N)
    (cfg : AuxPDA.Cfg N Bool Bool _ input) :
    ((packedOrCheck tm layout e).actions cfg).length ≤ 1 :=
  seq_actions_length_le_one (rewindAuxWorkWord (e 3)) (packedPrefixQuery tm layout e Bool)
    (rewindAuxWorkWord_actions_length_le_one (e 3))
    (packedPrefixQuery_actions_length_le_one tm layout e) cfg

open MultiTapeTM MultiTapeCTM.GuessMachine in
/-- A native OR visit with a specified guess uses that word's occurrence trace, then follows
a unique continuation. The continuation rewinds the word and runs the packed check. A present
answer pushes its child over the pending stack and advances the child head over the tag and
frame. An absent answer sets the rejecting flag and leaves all heads where the query left them. -/
private theorem gateVisitCase_or_packed_runBranch {Q : Type} (tm : MultiTapeTM k Bool Q)
    (layout : Fin (k + 1) ↪ Fin N) (e : Fin 4 ↪ Fin N) (tapes : GateVisitTapes N)
    (hguess : tapes.guess = e 3) (hstatus : tapes.left ≠ tapes.status)
    (parent marks guess : List Bool) (hlen : marks.length = guess.length)
    {gateCount : ℕ} (child : Option (Fin gateCount)) (pending : List (Fin gateCount))
    (otherTapes : Fin N → ℤ → Option Bool) (otherHeads : Fin N → ℤ) :
    let origins : Fin 4 → ℤ := ![1, 0, 0, 0]
    let registers (word : List Bool) := FreezeInput.atPos (input := input) 0
      (tapesCfg [] ![[], parent, [], word] origins origins [])
    let entry := embed e (registers marks) otherTapes otherHeads
    let query := packedPrefixQuery tm layout e Bool
    let queryStart : AuxPDA.Cfg N Bool Bool _ input :=
      ⟨(embed e (registers guess) otherTapes otherHeads).withState (some query.q₀),
        pendingGateBits pending⟩
    let check := packedOrCheck tm layout e
    let start : AuxPDA.Cfg N Bool Bool Unit input :=
      ⟨entry.withState (some ()), pendingGateBits pending⟩
    let continuation := check.seq (transferOrAnswer tapes)
    let machine := gateVisitCase tapes check .or
    ∀ {queryTrace result},
      query.runBranch queryStart queryTrace = some result →
      result.Halted → result.stack = pendingGateBits pending →
      (∀ j : ℕ, result.tapes.workTapes tapes.left (result.tapes.workTapePos tapes.left + (j : ℤ)) =
        (encSilentOption encBits
          (child.map fun g => (finWord g).reverse))[j]?) →
      (∃ tail out, machine.runBranch (Sequential.left continuation start) (trace guess ++ tail) =
        some out ∧ out.Halted ∧ out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
        tail.length ≤ guess.length + 2 + queryTrace.length + (gateCount.size + 3) ∧
        out.tapes.workTapePos =
          (if child.isSome then Function.update result.tapes.workTapePos tapes.left
            (result.tapes.workTapePos tapes.left + (gateCount.size : ℤ) + 1)
            else result.tapes.workTapePos) ∧
        out.tapes.inputPos = result.tapes.inputPos ∧ out.tapes.output = result.tapes.output ∧
        (∀ i, i ≠ tapes.status → out.tapes.workTapes i = result.tapes.workTapes i) ∧
        ∀ js target, machine.runBranch (Sequential.left continuation start) (trace guess ++ js) =
          some target → target.Halted → js = tail) ∧
      ∀ {r q : ℕ}, (∀ i, |start.tapes.workTapePos i| ≤ (r : ℤ)) →
        (∀ js out, query.runBranch queryStart js = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
        ∀ js out, machine.runBranch (Sequential.left continuation start) (trace guess ++ js) =
          some out → ∀ i, |out.tapes.workTapePos i| ≤
            (max (r + (2 * guess.length + 3)) q + (gateCount.size + 3) : ℕ) := by
  intro origins registers entry query queryStart check start continuation machine
    queryTrace result hquery hhalt hstack hword
  let ready := embed e (registers guess) otherTapes otherHeads
  let guessed : AuxPDA.Cfg N Bool Bool Unit input :=
    ⟨{ ready with workTapePos := Function.update ready.workTapePos (e 3) (guess.length : ℤ) },
      start.stack⟩
  have hhead : start.tapes.workTapePos (e 3) = 0 := by
    change entry.workTapePos (e 3) = 0
    rw [embed_workTapePos_embed]
    rfl
  have hmarks : start.tapes.workTapes (e 3) = tapeOfList marks := by
    change entry.workTapes (e 3) = tapeOfList marks
    rw [embed_workTapes_embed]
    simp [registers, origins, FreezeInput.atPos, tapesCfg]
  obtain ⟨hm, hb⟩ := markedInterval_of_tapeOfList (e 3) start marks hlen hmarks hhead
  have htapes : Function.update entry.workTapes (e 3) (tapeOfList guess) = ready.workTapes := by
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      fin_cases j <;>
        simp [e.injective.eq_iff, entry, ready, embed_workTapes_embed, registers, origins,
          FreezeInput.atPos, tapesCfg]
    · rw [Function.update_of_ne (fun h => hi ⟨3, h.symm⟩),
        embed_workTapes_of_notMem_range _ _ _ _ hi, embed_workTapes_of_notMem_range _ _ _ _ hi]
  have hg : (guessWorkWord tapes.guess).runBranch start (trace guess) = some guessed := by
    rw [hguess]
    have hr := guessWorkWord_runBranch (e 3) start guess rfl hm hb
    rw [hhead, hmarks, CopyBlock.writeBlock_tapeOfList marks guess hlen] at hr
    change _ = some (⟨{ entry with
      state := none
      workTapes := Function.update entry.workTapes (e 3) (tapeOfList guess)
      workTapePos := Function.update entry.workTapePos (e 3) (0 + (guess.length : ℤ)) },
      start.stack⟩ : AuxPDA.Cfg N Bool Bool Unit input) at hr
    rw [htapes, zero_add] at hr
    exact hr
  let rewind := rewindAuxWorkWord (Symbol := Bool) (StackSym := Bool) (e 3)
  obtain ⟨revTrace, ⟨hrevLen, hrev⟩, _⟩ :=
    rewindAuxWorkWord_runBranch (e 3) guessed guess guess.length
      (by change ready.workTapes (e 3) = _
          rw [embed_workTapes_embed]
          simp [registers, origins, FreezeInput.atPos, tapesCfg])
      (Function.update_self _ _ _) le_rfl
  have hsingle : Function.update guessed.tapes.workTapePos (e 3) 0 = ready.workTapePos := by
    change Function.update (Function.update ready.workTapePos (e 3) (guess.length : ℤ))
      (e 3) 0 = ready.workTapePos
    rw [Function.update_idem, ← show ready.workTapePos (e 3) = 0 from hhead,
      Function.update_eq_self]
  have hre : rewind.runBranch (Sequential.start rewind guessed) revTrace =
      some ⟨ready.withState none, start.stack⟩ := by
    change rewind.runBranch (Sequential.start rewind guessed) revTrace =
      some ⟨{ guessed.tapes.withState none with
        workTapePos := Function.update guessed.tapes.workTapePos (e 3) 0 }, guessed.stack⟩ at hrev
    rw [hsingle] at hrev
    exact hrev
  have hcheck := Sequential.runBranch_append rewind query hre rfl hquery
  obtain ⟨_, ⟨out, hout, ho, hs, hf, hheads, hinput, houtput, hwork, hu⟩, htailSpace⟩ :=
    transferOrAnswer_after_runBranch check (packedOrCheck_actions_length_le_one tm layout e)
      tapes child pending hstatus hcheck (Option.map_eq_none_iff.mpr hhalt) hstack hword
  let transferTrace := 0 :: if child.isSome then 0 :: List.replicate (gateCount.size + 1) 0
    else [0, 0]
  have hstart : Sequential.start continuation guessed =
      Sequential.left (transferOrAnswer tapes)
        (Sequential.left query (Sequential.start rewind guessed)) := by
    simp only [continuation, Sequential.start, Sequential.left, Cfg.mapState, Cfg.withState,
      seq_q₀, Option.elim_some, check, packedOrCheck, rewind]
  have hsplit {js target} (hr : machine.runBranch (Sequential.left continuation start)
      (trace guess ++ js) = some target) :
      ∃ tailOut, (check.seq (transferOrAnswer tapes)).runBranch
        (Sequential.left (transferOrAnswer tapes)
          (Sequential.left query (Sequential.start rewind guessed))) js = some tailOut ∧
        Sequential.right tailOut = target := by
    change ((guessWorkWord tapes.guess).seq continuation).runBranch
      (Sequential.left continuation start) (trace guess ++ js) = some target at hr
    rw [Sequential.runBranch_suffix _ continuation hg rfl, Option.map_eq_some_iff] at hr
    obtain ⟨tailOut, hr, rfl⟩ := hr
    exact ⟨tailOut, hstart ▸ hr, rfl⟩
  have htransferLen : transferTrace.length ≤ gateCount.size + 3 := by
    cases child <;> simp [transferTrace]
  refine ⟨⟨(revTrace ++ queryTrace) ++ transferTrace, _,
      Sequential.runBranch_append (guessWorkWord tapes.guess) continuation hg rfl
        (hstart.symm ▸ hout),
      Option.map_eq_none_iff.mpr ho, hs, hf,
      by simp only [List.length_append]; omega, hheads, hinput, houtput, hwork,
      fun js target hr ht => by
        obtain ⟨tailOut, hr', rfl⟩ := hsplit hr
        exact hu js tailOut hr' (Option.map_eq_none_iff.mp ht)⟩,
    fun hentryPos hqueryPos js target hr i => ?_⟩
  obtain ⟨tailOut, hr', rfl⟩ := hsplit hr
  have hafterGuess := abs_workTapePos_le_of_length_le hg hentryPos (length_trace guess).le
  refine htailSpace (fun choices out' h j => ?_) js tailOut hr' i
  have hb := Sequential.abs_workTapePos_le_of_deterministic_first rewind query
    (rewindAuxWorkWord_actions_length_le_one (e 3)) hre rfl hrevLen hafterGuess
    (fun idx out' hrun => hqueryPos idx out' hrun) h j
  convert hb using 1
  omega

open MultiTapeCTM.GuessMachine in
private theorem orVisitSuccessEquiv {State : Type} {count fuel : ℕ}
    (machine : CountingAuxPDA N Bool Bool State) (entry : AuxPDA.Cfg N Bool Bool State input)
    (status : Fin N) (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (parent : Fin count) (pending : List (Fin count))
    (hclock : machine.HaltsWithin fuel entry)
    (hvisit : ∀ guess : List Bool, guess.length = count.size →
      let child := C.replayOrChild parent guess
      ∃ tail out, machine.runBranch entry (trace guess ++ tail) = some out ∧ out.Halted ∧
        out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols status = some child.isSome ∧
        ∀ js target, machine.runBranch entry (trace guess ++ js) = some target →
          target.Halted → js = tail)
    (hclass : ∀ indices out, machine.runBranch entry indices = some out → out.Halted →
      ∃ guess tail, guess.length = count.size ∧ indices = trace guess ++ tail ∧
        out.tapes.workTapeSymbols status = some (C.replayOrChild parent guess).isSome) :
    let successes := (machine.branches fuel entry).filter fun indices =>
      (machine.runBranch entry indices).any
        (fun out => out.tapes.workTapeSymbols status == some true)
    ∃ branches : {child : Fin count // C.orChild parent child} ≃ ↥successes,
      ∀ child, ∃ tail out, (branches child).val =
        trace (finWord child.val) ++ tail ∧
        machine.runBranch entry (branches child).val = some out ∧
        out.stack = pendingGateBits (child.val :: pending) := by
  classical
  intro successes
  let Child := {child : Fin count // C.orChild parent child}
  have hchild (child : Child) : C.replayOrChild parent (finWord child.val) = some child.val :=
    (C.replayOrChild_eq_some_iff parent child.val _).mpr
      ⟨(decodeFinWord_eq_some_iff _ _).mpr rfl, child.property⟩
  have heach (child : Child) :
      ∃ tail out, machine.runBranch entry (trace (finWord child.val) ++ tail) = some out ∧
        out.Halted ∧ out.stack = pendingGateBits (child.val :: pending) ∧
        out.tapes.workTapeSymbols status = some true ∧
        ∀ js target, machine.runBranch entry (trace (finWord child.val) ++ js) = some target →
          target.Halted → js = tail := by
    simpa only [hchild child, Option.toList_some, List.singleton_append, Option.isSome_some]
      using hvisit (finWord child.val) (length_finWord child.val)
  choose tail out hr hh hs hf hu using heach
  let follow (child : Child) : ↥successes :=
    ⟨trace (finWord child.val) ++ tail child, Finset.mem_filter.mpr
      ⟨(machine.mem_branches_iff _ _ _).mpr
        ⟨hclock.length_le (hr child), out child, hr child, hh child⟩,
        by simp [hr child, hf child]⟩⟩
  have hprefix (child : Child) :
      (follow child).val.take (count.size + 1) = trace (finWord child.val) := by
    have h := (length_trace (finWord child.val)).trans (congrArg (· + 1) (length_finWord child.val))
    change (trace (finWord child.val) ++ tail child).take (count.size + 1) = _
    rw [← h, List.take_append_of_le_length le_rfl, List.take_length]
  refine ⟨Equiv.ofBijective follow ⟨fun a b hab => ?_, fun branch => ?_⟩,
    fun child => ⟨tail child, out child, rfl, hr child, hs child⟩⟩
  · have he := congrArg (C.replayOrChild parent)
      (trace_injective ((hprefix a).symm.trans (hab ▸ hprefix b)))
    rw [hchild a, hchild b] at he
    exact Subtype.ext (Option.some.inj he)
  · obtain ⟨hm, hsuc⟩ := Finset.mem_filter.mp branch.property
    obtain ⟨_, result, hrun, hhalt⟩ := (machine.mem_branches_iff _ _ _).mp hm
    have hstatus : result.tapes.workTapeSymbols status = some true := by simpa [hrun] using hsuc
    obtain ⟨guess, suffix, _, htrace, hflag⟩ := hclass branch.val result hrun hhalt
    cases hchoice : C.replayOrChild parent guess with
    | none => simp [hchoice, hstatus] at hflag
    | some child =>
      obtain ⟨hdecode, hedge⟩ := (C.replayOrChild_eq_some_iff parent child guess).mp hchoice
      let g : Child := ⟨child, hedge⟩
      have hw : guess = finWord g.val := (decodeFinWord_eq_some_iff _ _).mp hdecode
      have ht := hu g suffix result (by rw [← hw, ← htrace]; exact hrun) hhalt
      refine ⟨g, Subtype.ext ?_⟩
      change trace (finWord g.val) ++ tail g = branch.val
      rw [← ht, ← hw, htrace]

open MultiTapeTM MultiTapeCTM.GuessMachine in
/-- Lift a uniform clock for the buffered OR-child query to the full native gate visit.
Every fixed-width word has one complete continuation, with the decoded OR child pushed
on success and the pending stack preserved on failure. The clock adds the costs of
guessing, rewinding, packing, framing and transferring the answer. Every completed
trace starts with the occurrence trace of one fixed-width word. The successful traces
are in bijection with the OR children and each trace pushes its corresponding child.
Every occurrence prefix stays within the query's work-head bound enlarged by the linear
cost of preparation and transfer. The marked guess interval can contain any word of the
required width, including the guess retained from a previous visit. -/
private theorem gateVisitCase_or_of_prefixQuery {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (layout : Fin (k + 1 + 1) ↪ Fin N) (e : Fin 4 ↪ Fin N) (tapes : GateVisitTapes N)
    (hshared : e 0 = layout (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), layout i.castSucc ∉ Set.range e)
    (hguess : tapes.guess = e 3) (hleft : tapes.left = layout (Fin.last k).castSucc)
    (hstatus : tapes.left ≠ tapes.status) {count : ℕ}
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (parent : Fin count) (pending : List (Fin count))
    (marks : List Bool) (hmarks : marks.length = count.size)
    (otherTapes : Fin N → ℤ → Option Bool) (otherHeads : Fin N → ℤ)
    (hblank : ∀ i : Fin (k + 1), otherTapes (layout i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), otherHeads (layout i.castSucc) = 0)
    (queryClock : ℕ)
    (hquery : ∀ guess : List Bool, guess.length = count.size →
      let parentWord := finWord parent
      let pre := delimit (encProd encBits encBits (parentWord, guess))
      let ready := packedPrefixQueryReady (input := input) e parentWord guess otherTapes otherHeads
      let init := InputPrefix.config pre (tm.initCfg (pre ++ input))
      let answer := encSilentOption encBits (C.replayOrFrame parent guess)
      let done := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
        (Function.update (fun _ => []) (Fin.last k) answer) [])
      ∃ indices, indices.length ≤ queryClock ∧
        (prefixQuery tm layout).runBranch
          ⟨embed layout init ready.workTapes ready.workTapePos, pendingGateBits pending⟩
          indices = some ⟨embed layout done ready.workTapes ready.workTapePos,
            pendingGateBits pending⟩) :
    let parentWord := finWord parent
    let queryEntry (guess : List Bool) : AuxPDA.Cfg N Bool Bool _ input :=
      let pre := delimit (encProd encBits encBits (parentWord, guess))
      let ready := packedPrefixQueryReady (input := input) e parentWord guess otherTapes otherHeads
      ⟨embed layout (InputPrefix.config pre (tm.initCfg (pre ++ input)))
        ready.workTapes ready.workTapePos, pendingGateBits pending⟩
    let reply (guess : List Bool) :=
      let pre := delimit (encProd encBits encBits (parentWord, guess))
      let ready := packedPrefixQueryReady (input := input) e parentWord guess otherTapes otherHeads
      let words := Function.update (fun _ => []) (Fin.last k)
        (encSilentOption encBits (C.replayOrFrame parent guess))
      embed layout (InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q) words []))
        ready.workTapes ready.workTapePos
    let data := FreezeInput.atPos (input := input) 0
      (tapesCfg [] ![[], parentWord, [], marks] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
    let start : AuxPDA.Cfg N Bool Bool Unit input :=
      ⟨(embed e data otherTapes otherHeads).withState (some ()), pendingGateBits pending⟩
    let check := packedOrCheck tm layout e
    let machine := gateVisitCase tapes check .or
    let entry := Sequential.left (check.seq (transferOrAnswer tapes)) start
    machine.HaltsWithin (31 * count.size + 47 + queryClock) entry ∧
      (∀ indices out, machine.runBranch entry indices = some out → out.Halted →
        ∃ guess tail, guess.length = count.size ∧ indices = trace guess ++ tail ∧
          let child := C.replayOrChild parent guess
          out.stack = pendingGateBits (child.toList ++ pending) ∧
          out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
          out.tapes.workTapePos =
            (if child.isSome then Function.update (reply guess).workTapePos tapes.left
              (count.size + 1 : ℕ) else (reply guess).workTapePos) ∧
          out.tapes.inputPos = 0 ∧ out.tapes.output = [] ∧
          (∀ i, i ≠ tapes.status → out.tapes.workTapes i = (reply guess).workTapes i)) ∧
      let successes := (machine.branches (31 * count.size + 47 + queryClock) entry).filter
        fun indices => (machine.runBranch entry indices).any
          (fun out => out.tapes.workTapeSymbols tapes.status == some true)
      (∃ branches : {child : Fin count // C.orChild parent child} ≃ ↥successes,
        ∀ child, ∃ tail out, (branches child).val =
          trace (finWord child.val) ++ tail ∧
          machine.runBranch entry (branches child).val = some out ∧
          out.stack = pendingGateBits (child.val :: pending)) ∧
      ∀ {r q : ℕ}, (∀ i, |start.tapes.workTapePos i| ≤ (r : ℤ)) →
        (∀ guess, guess.length = count.size → ∀ js out,
          (prefixQuery tm layout).runBranch (queryEntry guess) js = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
        ∀ js out, machine.runBranch entry js = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (r + (28 * count.size + 41)) q + (count.size + 3) : ℕ) := by
  intro parentWord queryEntry reply data start check machine entry
  let fuel := 30 * count.size + 46 + queryClock
  have hparent : parentWord.length = count.size := length_finWord parent
  have hvisit (guess : List Bool) (hlen : guess.length = count.size) :
      let child := C.replayOrChild parent guess
      ∃ tail out, machine.runBranch entry (trace guess ++ tail) = some out ∧ out.Halted ∧
        out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols tapes.status = some child.isSome ∧ tail.length ≤ fuel ∧
        out.tapes.workTapePos =
          (if child.isSome then Function.update (reply guess).workTapePos tapes.left
            (count.size + 1 : ℕ) else (reply guess).workTapePos) ∧
        out.tapes.inputPos = 0 ∧ out.tapes.output = [] ∧
        (∀ i, i ≠ tapes.status → out.tapes.workTapes i = (reply guess).workTapes i) ∧
        (∀ js target, machine.runBranch entry (trace guess ++ js) = some target →
          target.Halted → js = tail) ∧
        ∀ {r q : ℕ}, (∀ i, |start.tapes.workTapePos i| ≤ (r : ℤ)) →
          (∀ js out, (prefixQuery tm layout).runBranch (queryEntry guess) js = some out →
            ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
          ∀ js out, machine.runBranch entry (trace guess ++ js) = some out → ∀ i,
            |out.tapes.workTapePos i| ≤
              (max (r + (28 * count.size + 41)) q + (count.size + 3) : ℕ) := by
    let child := C.replayOrChild parent guess
    let answer := encSilentOption encBits (C.replayOrFrame parent guess)
    let pre := delimit (encProd encBits encBits (parentWord, guess))
    let ready := packedPrefixQueryReady (input := input) e parentWord guess otherTapes otherHeads
    let answerCfg := wordsCfg (pre ++ input) (none : Option Q)
      (Function.update (fun _ => []) (Fin.last k) answer) []
    let done := embed layout (InputPrefix.config pre answerCfg) ready.workTapes ready.workTapePos
    obtain ⟨indices, hindices, hrun⟩ := hquery guess hlen
    have hhalt : done.Halted := (InputPrefix.config_halted_iff pre answerCfg).mpr rfl
    obtain ⟨hc, ⟨_, ⟨checked, hcheck, hh, htapes, hp, hs, hpos, hout⟩, _⟩, hpackedSpace⟩ :=
      packedPrefixQuery_runBranch (input := input) tm layout e hshared hsep parentWord guess
        otherTapes otherHeads hblank hhead (pendingGateBits pending) hrun hhalt
    have hword (j : ℕ) : checked.tapes.workTapes tapes.left
        (checked.tapes.workTapePos tapes.left + (j : ℤ)) =
        (encSilentOption encBits (child.map fun g => (finWord g).reverse))[j]? := by
      rw [← C.replayOrFrame_eq_map_child, htapes, hp, hleft,
        replayQuery_outputWord (Q := Q) layout pre answer (delimit_ne_nil _) _ _,
        replayQuery_outputHead (Q := Q) layout pre (delimit_ne_nil _) _ _ _, zero_add,
        tapeOfList_ofNat]
    obtain ⟨⟨tail, out, hr, ho, hs', hf, ht, hfheads, hfpos, hfout, hfwork, hu⟩, hspace⟩ :=
      gateVisitCase_or_packed_runBranch tm layout e tapes hguess hstatus parentWord marks guess
        (hmarks.trans hlen.symm) child pending otherTapes otherHeads hcheck hh hs hword
    have hsteps := hc.length_le hcheck
    have hpair : (encProd encBits encBits (parentWord, guess)).length = 3 * count.size + 1 := by
      enc_len [hparent, hlen]
    have hshift : (delimit parentWord).length = 2 * count.size + 1 := by enc_len [hparent]
    have hphysical := InputPrefix.config_wordsCfg (input := input) pre (delimit_ne_nil _)
      (none : Option Q) (Function.update (fun _ => []) (Fin.last k) answer) []
    refine ⟨tail, out, hr, ho, hs', hf, by dsimp only [fuel]; omega,
      by rw [hfheads, hp, hleft,
           replayQuery_outputHead (Q := Q) layout pre (delimit_ne_nil _) _ _ _, zero_add]
         rfl,
      hfpos.trans (hpos.trans (congrArg Cfg.inputPos hphysical)),
      hfout.trans (hout.trans (congrArg Cfg.output hphysical)),
      fun i hi => (hfwork i hi).trans (congrFun htapes i), hu,
      fun hstart hquerySpace js result hexec i => ?_⟩
    have hb := hspace hstart (hpackedSpace hstart hquerySpace) js result hexec i
    rw [hpair, hshift, hlen, hparent] at hb
    exact hb.trans (Int.ofNat_le.mpr (by omega))
  obtain ⟨hmarked, hend⟩ := markedInterval_of_tapeOfList tapes.guess start marks hmarks
    (by
      rw [hguess]
      change (embed e data otherTapes otherHeads).workTapes (e 3) = _
      rw [embed_workTapes_embed]
      simp [data, FreezeInput.atPos, tapesCfg])
    (by
      rw [hguess]
      change (embed e data otherTapes otherHeads).workTapePos (e 3) = 0
      rw [embed_workTapePos_embed]
      rfl)
  have hguessClock := guessWorkWord_haltsWithin tapes.guess start count.size rfl hmarked hend
  have hclock : machine.HaltsWithin (31 * count.size + 47 + queryClock) entry :=
    (gateVisitCase_or_haltsWithin tapes check (packedOrCheck_actions_length_le_one tm layout e)
      start count.size fuel rfl hmarked hend fun word hlen => by
        obtain ⟨tail, out, hr, hh, _, _, htail, _⟩ := hvisit word hlen
        exact ⟨tail, out, htail, hr, hh⟩).mono (by dsimp only [fuel]; omega)
  have hclass {indices out} (hr : machine.runBranch entry indices = some out) (ho : out.Halted) :
      ∃ guess tail, guess.length = count.size ∧ indices = trace guess ++ tail ∧
        let child := C.replayOrChild parent guess
        out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
        out.tapes.workTapePos =
          (if child.isSome then Function.update (reply guess).workTapePos tapes.left
            (count.size + 1 : ℕ) else (reply guess).workTapePos) ∧
        out.tapes.inputPos = 0 ∧ out.tapes.output = [] ∧
        (∀ i, i ≠ tapes.status → out.tapes.workTapes i = (reply guess).workTapes i) := by
    obtain ⟨before, mid, after, _, rfl, hbefore, hmid, _, _, _⟩ :=
      Sequential.exists_runBranch_split (guessWorkWord (StackSym := Bool) tapes.guess)
        (check.seq (transferOrAnswer tapes)) hr ho
    obtain ⟨guess, hlen, rfl⟩ := (guessWorkWord_mem_branches tapes.guess start count.size
      rfl hmarked hend before).mp ((mem_branches_iff _ _ _ _).mpr
        ⟨hguessClock.length_le hbefore, mid, hbefore, hmid⟩)
    obtain ⟨tail, _, hr', _, hs, hf, _, hheads, hpos, hout, hwork, hu, _⟩ := hvisit guess hlen
    obtain rfl := hu after out hr ho
    rw [hr', Option.some.injEq] at hr
    exact ⟨guess, after, hlen, rfl, hr ▸ hs, hr ▸ hf, hr ▸ hheads, hr ▸ hpos, hr ▸ hout, hr ▸ hwork⟩
  refine ⟨hclock, fun _ _ => hclass, ?_, ?_⟩
  · apply orVisitSuccessEquiv machine entry tapes.status C parent pending hclock
      (fun guess hlen => by
        obtain ⟨tail, out, hr, hh, hs, hf, _, _, _, _, _, hu, _⟩ := hvisit guess hlen
        exact ⟨tail, out, hr, hh, hs, hf, hu⟩)
    intro indices out hr hh
    obtain ⟨guess, tail, hlen, htrace, _, hf, _⟩ := hclass hr hh
    exact ⟨guess, tail, hlen, htrace, hf⟩
  · intro r q hstart hquerySpace js result hr
    apply Sequential.runBranch_workTapePos (guessWorkWord (StackSym := Bool) tapes.guess)
      (check.seq (transferOrAnswer tapes)) start
      (P := fun pos => ∀ i, |pos i| ≤
        (max (r + (28 * count.size + 41)) q + (count.size + 3) : ℕ)) _ _ hr
    · intro js mid h i
      exact (abs_workTapePos_le_of_length_le h hstart (hguessClock.length_le h) i).trans
        (Int.ofNat_le.mpr ((by omega : r + (count.size + 1) ≤ r + (28 * count.size + 41)).trans
          ((le_max_left _ _).trans (Nat.le_add_right _ _))))
    · intro before mid hb hh after final hf
      obtain ⟨guess, hlen, rfl⟩ := (guessWorkWord_mem_branches tapes.guess start count.size
        rfl hmarked hend before).mp ((mem_branches_iff _ _ _ _).mpr
          ⟨hguessClock.length_le hb, mid, hb, hh⟩)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpos⟩ := hvisit guess hlen
      exact hpos hstart (hquerySpace guess hlen) after _
        (Sequential.runBranch_append _ _ hb hh hf)

/-- A deterministic inspection and case selection prepend the same trace to each
complete branch of the case. The case receives the full decoded tapes and stack. -/
private theorem inspect_dispatch_branches {Inspect Check : Type} (tapes : GateVisitTapes k)
    (inspect : CountingAuxPDA k Bool Bool Inspect) (orCheck : CountingAuxPDA k Bool Bool Check)
    (hdet : ∀ c : AuxPDA.Cfg k Bool Bool Inspect input, (inspect.actions c).length ≤ 1)
    {cfg done : AuxPDA.Cfg k Bool Bool Inspect input} {preTrace : List ℕ}
    (hrun : inspect.runBranch cfg preTrace = some done) (hh : done.Halted)
    {kind : GateKind Unit}
    (hkind : gateVisitKind tapes done.tapes.inputSymbol done.tapes.workTapeSymbols
      done.topSym = kind) (fuel : ℕ) :
    let cases := gateVisitCase tapes orCheck
    let selection := dispatch cases (gateVisitKind tapes)
    let entry := Sequential.left selection cfg
    let caseStart := Dispatch.start cases kind done
    let machine := inspect.seq selection
    machine.branches (preTrace.length + (fuel + 1)) entry =
      ((cases kind).branches fuel caseStart).image (fun trace => preTrace ++ 0 :: trace) ∧
      ((cases kind).HaltsWithin fuel caseStart →
        machine.HaltsWithin (preTrace.length + (fuel + 1)) entry) := by
  let cases := gateVisitCase tapes orCheck
  let selection := dispatch cases (gateVisitKind tapes)
  have hu (indices : List ℕ) (out : AuxPDA.Cfg k Bool Bool Inspect input)
      (hr : inspect.runBranch cfg indices = some out) (ho : out.Halted) : indices = preTrace :=
    runBranch_unique_of_actions_length_le_one inspect hdet hr hrun ho hh
  have hentry : Sequential.start selection done = Dispatch.entry (GateCaseState Check) done := rfl
  have hk : Dispatch.selected (gateVisitKind tapes) done = kind := hkind
  dsimp only
  constructor
  · change (inspect.seq selection).branches _ _ = _
    rw [Sequential.branches_of_unique_first inspect selection hrun hh hu, hentry,
      Dispatch.branches_entry, hk, Finset.image_image]
    rfl
  · intro hcase
    have hclock := haltsWithin_of_runBranch_of_actions_length_le_one inspect hdet hrun hh
    apply Sequential.haltsWithin_left inspect selection hclock
    intro indices out hr ho
    rw [hu indices out hr ho, hrun, Option.some.injEq] at hr
    rw [← hr, hentry]
    exact Dispatch.haltsWithin_entry cases (gateVisitKind tapes) done fuel (hk.symm ▸ hcase)

/-- Leaves and AND cases have at most one transition occurrence at each configuration. -/
private theorem gateVisitCase_actions_length_le_one {Check : Type} (tapes : GateVisitTapes k)
    (orCheck : CountingAuxPDA k Bool Bool Check) (kind : GateKind Unit)
    (hne : kind ≠ .or) (cfg : AuxPDA.Cfg k Bool Bool (GateCaseState Check kind) input) :
    ((gateVisitCase tapes orCheck kind).actions cfg).length ≤ 1 := by
  cases kind with
  | leaf b => cases hs : cfg.tapes.state <;> simp [actions, hs, gateVisitCase, finishGateLeaf]
  | or => exact (hne rfl).elim
  | and children =>
    cases children with
    | unary _ => exact pushWorkWord_actions_length_le_one tapes.left cfg
    | binary _ _ =>
      exact seq_actions_length_le_one _ _ (pushWorkWord_actions_length_le_one tapes.right)
        (pushWorkWord_actions_length_le_one tapes.left) cfg

/-- For prepared child buffers on distinct tapes, the binary case pushes both gate frames
in depth-first order. It moves just the two child heads to the ends of their words, preserving
the work contents and physical input and output. -/
private theorem gateVisitCase_binary_runBranch (tapes : GateVisitTapes k) {Check : Type}
    (orCheck : CountingAuxPDA k Bool Bool Check) (cfg : AuxPDA.Cfg k Bool Bool Unit input)
    (l r : Fin N) (pending : List (Fin N)) (hstate : cfg.tapes.state = some ())
    (hstack : cfg.stack = pendingGateBits pending) (hdisjoint : tapes.left ≠ tapes.right)
    (hleft : ∀ j ≤ N.size,
      cfg.tapes.workTapes tapes.left (cfg.tapes.workTapePos tapes.left + (j : ℤ)) =
        (finWord l).reverse[j]?)
    (hright : ∀ j ≤ N.size,
      cfg.tapes.workTapes tapes.right (cfg.tapes.workTapePos tapes.right + (j : ℤ)) =
        (finWord r).reverse[j]?) :
    ∃ out, (gateVisitCase tapes orCheck (.and (.binary () ()))).runBranch
      (Sequential.left (pushWorkWord tapes.left) cfg)
      (List.replicate (N.size + 1) 0 ++ List.replicate (N.size + 1) 0) = some out ∧
        out.Halted ∧ out.stack = pendingGateBits (l :: r :: pending) ∧
        out.tapes.workTapes = cfg.tapes.workTapes ∧
        out.tapes.workTapePos = Function.update
          (Function.update cfg.tapes.workTapePos tapes.right
            (cfg.tapes.workTapePos tapes.right + (N.size : ℤ))) tapes.left
          (cfg.tapes.workTapePos tapes.left + (N.size : ℤ)) ∧
        out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output := by
  obtain ⟨middle, hr, hm, hmidStack, hmidWork, hmidPos, hmidInput, hmidOutput⟩ :=
    pushGateFrame_runBranch tapes.right cfg r pending hstate hstack hright
  let next := Sequential.start (pushWorkWord tapes.left) middle
  have hnextLeft : ∀ j ≤ N.size,
      next.tapes.workTapes tapes.left (next.tapes.workTapePos tapes.left + (j : ℤ)) =
        (finWord l).reverse[j]? := by
    intro j hj
    change middle.tapes.workTapes tapes.left (middle.tapes.workTapePos tapes.left + (j : ℤ)) = _
    rw [hmidWork, hmidPos, Function.update_of_ne hdisjoint]
    exact hleft j hj
  obtain ⟨out, hl, ho, hstack', hwork, hpos, hinput, houtput⟩ :=
    pushGateFrame_runBranch tapes.left next l (r :: pending) rfl hmidStack hnextLeft
  refine ⟨Sequential.right out, Sequential.runBranch_append _ _ hr hm hl,
    Option.map_eq_none_iff.mpr ho, hstack', hwork.trans hmidWork, ?_,
    hinput.trans hmidInput, houtput.trans hmidOutput⟩
  change out.tapes.workTapePos = _
  rw [hpos]
  change Function.update middle.tapes.workTapePos tapes.left
    (middle.tapes.workTapePos tapes.left + (N.size : ℤ)) = _
  rw [hmidPos, Function.update_of_ne hdisjoint]

open MultiTapeTM in
/-- Control states for popping and rewinding a gate, inspecting it, and dispatching to its case. -/
private abbrev GateVisitState (Inspect Check : Type) :=
  (Unit ⊕ RewindWorkState) ⊕ (Inspect ⊕ Option (Σ kind : GateKind Unit, GateCaseState Check kind))

/-- Pop and rewind the current gate, inspect its register, and dispatch to its gate case.
Inspection starts with the gate word head at its first cell and prepares the gate-kind
bits and child intervals. The OR
check puts the optional reversed child frame on the left tape with the head at the tag.
The controller records the verdict and pushes a frame on success. -/
private noncomputable def gateVisit (tapes : GateVisitTapes k) {Inspect Check : Type}
    (inspect : CountingAuxPDA k Bool Bool Inspect) (orCheck : CountingAuxPDA k Bool Bool Check) :
    CountingAuxPDA k Bool Bool (GateVisitState Inspect Check) :=
  (popGateRegister tapes.frame).seq
    (inspect.seq (dispatch (gateVisitCase tapes orCheck) (gateVisitKind tapes)))

open MultiTapeTM in
private noncomputable abbrev gateVisitEntry {Inspect Check : Type} (tapes : GateVisitTapes k)
    (inspect : CountingAuxPDA k Bool Bool Inspect) (check : CountingAuxPDA k Bool Bool Check)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) :
    AuxPDA.Cfg k Bool Bool (GateVisitState Inspect Check) input :=
  Sequential.left (inspect.seq (dispatch (gateVisitCase tapes check) (gateVisitKind tapes)))
    (Sequential.left (rewindAuxWorkWord tapes.frame) cfg)

open MultiTapeTM in
/-- Popping the gate frame and performing its inspection prepend fixed traces to every branch
of the selected case. The case clock bounds the complete visit together with those two traces.
Each prefix stays within the inspection and case bound enlarged by the short pop phase. -/
private theorem gateVisit_branches {Inspect Check : Type} (tapes : GateVisitTapes k)
    (inspect : CountingAuxPDA k Bool Bool Inspect) (orCheck : CountingAuxPDA k Bool Bool Check)
    (hdet : ∀ c : AuxPDA.Cfg k Bool Bool Inspect input, (inspect.actions c).length ≤ 1)
    {start popped : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input}
    {inspected : AuxPDA.Cfg k Bool Bool Inspect input} {popTrace queryTrace : List ℕ}
    (hpop : (popGateRegister tapes.frame).runBranch start popTrace = some popped)
    (hpopped : popped.Halted)
    (hquery : inspect.runBranch (Sequential.start inspect popped) queryTrace = some inspected)
    (hinspected : inspected.Halted) {kind : GateKind Unit}
    (hkind : gateVisitKind tapes inspected.tapes.inputSymbol inspected.tapes.workTapeSymbols
      inspected.topSym = kind) (fuel : ℕ) :
    let cases := gateVisitCase tapes orCheck
    let selection := dispatch cases (gateVisitKind tapes)
    let entry := Sequential.left (inspect.seq selection) start
    let target := Dispatch.start cases kind inspected
    let bound := popTrace.length + (queryTrace.length + (fuel + 1))
    (gateVisit tapes inspect orCheck).branches bound entry =
      ((cases kind).branches fuel target).image
        (fun trace => popTrace ++ queryTrace ++ 0 :: trace) ∧
      ((cases kind).HaltsWithin fuel target → (gateVisit tapes inspect orCheck).HaltsWithin
        bound entry) ∧
      ∀ {r q : ℕ}, (∀ i, |start.tapes.workTapePos i| ≤ (r : ℤ)) →
        (∀ choices out, inspect.runBranch (Sequential.start inspect popped) choices = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
        (∀ choices out, (cases kind).runBranch target choices = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
        ∀ choices out, (gateVisit tapes inspect orCheck).runBranch entry choices = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (max (r + popTrace.length) q : ℕ) := by
  intro cases selection entry target bound
  let pop := popGateRegister tapes.frame
  let afterPop := inspect.seq selection
  have hpopDet := popGateRegister_actions_length_le_one (input := input) tapes.frame
  have hu (indices) (out : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input)
      (hr : pop.runBranch start indices = some out) (hh : out.Halted) : indices = popTrace :=
    runBranch_unique_of_actions_length_le_one pop hpopDet hr hpop hh hpopped
  have hentry : Sequential.start afterPop popped =
      Sequential.left selection (Sequential.start inspect popped) := by
    simp only [afterPop, Sequential.start, Sequential.left, seq_q₀, Cfg.withState, Cfg.mapState,
      Option.elim_some]
  obtain ⟨hbranches, hclock⟩ :=
    inspect_dispatch_branches tapes inspect orCheck hdet hquery hinspected hkind fuel
  refine ⟨?_, fun hcase => ?_, fun hstart hinspect hcase choices out hr => ?_⟩
  · change (pop.seq afterPop).branches _ _ = _
    rw [Sequential.branches_of_unique_first pop afterPop hpop hpopped hu, hentry, hbranches,
      Finset.image_image]
    exact congrArg (((cases kind).branches fuel target).image ·)
      (funext fun trace => (List.append_assoc popTrace queryTrace (0 :: trace)).symm)
  · refine Sequential.haltsWithin_left pop afterPop
      (haltsWithin_of_runBranch_of_actions_length_le_one pop hpopDet hpop hpopped)
      fun indices out hr hh => ?_
    rw [hu indices out hr hh, hpop, Option.some.injEq] at hr
    rw [← hr, hentry]
    exact hclock hcase
  · refine Sequential.abs_workTapePos_le_of_deterministic_first pop afterPop hpopDet hpop hpopped
      le_rfl hstart (fun after final hrun => ?_) hr
    rw [hentry] at hrun
    refine Sequential.runBranch_workTapePos inspect selection
      (P := fun pos => ∀ i, |pos i| ≤ _) _ hinspect (fun before mid hb hm indices target ht => ?_)
      hrun
    have he := runBranch_unique_of_actions_length_le_one inspect hdet hb hquery hm hinspected
    rw [he, hquery, Option.some.injEq] at hb
    subst mid
    change selection.runBranch (Dispatch.entry _ inspected) indices = some target at ht
    cases indices with
    | nil => exact Option.some.inj ht ▸ hinspect queryTrace inspected hquery
    | cons j js =>
      rw [Dispatch.runBranch_entry, show Dispatch.selected (gateVisitKind tapes) inspected =
        kind from hkind] at ht
      cases j with
      | succ j => simp at ht
      | zero =>
        simp only [ite_true, Option.map_eq_some_iff] at ht
        obtain ⟨caseOut, hc, rfl⟩ := ht
        exact hcase js caseOut hc

open MultiTapeTM in
/-- Inspect the raw gate register and decode the buffered answer for the native dispatcher. -/
private noncomputable def inspectGateAnswer {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (query : Fin (k + 1 + 1) ↪ Fin N) (framing : Fin 3 ↪ Fin N) (decoder : Fin 7 ↪ Fin N) :=
  ((ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic
    (frameWorkWord.extendTapes framing))).seq (prefixQuery tm query)).seq
      (decodeGateAnswerAux decoder)

open MultiTapeTM in
/-- An inspection query returning an encoded gate kind can hand its buffered output directly
to the decoder. From a prepared raw register, the composed phase has a unique complete trace
and gives the dispatcher the selected tag and both child words at their first cells. -/
private theorem inspectGateAnswer_runBranch {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (query : Fin (k + 1 + 1) ↪ Fin N) (framing : Fin 3 ↪ Fin N) (decoder : Fin 7 ↪ Fin N)
    (tapes : GateVisitTapes N)
    (hshared : framing 0 = query (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range framing)
    (hsource : decoder 5 = query (Fin.last k).castSucc)
    (htag : ∀ i : Fin 3, tapes.tagBits i = decoder ((i.castAdd 2).castAdd 2))
    (hleft : tapes.left = decoder 3) (hright : tapes.right = decoder 4)
    (word : List Bool) (kind : GateKind (List Bool))
    (otherTapes : Fin N → ℤ → Option Bool) (heads : Fin N → ℤ) (stack : List Bool)
    (hblank : ∀ i : Fin (k + 1), otherTapes (query i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (query i.castSucc) = 0) :
    let pre := delimit word
    let packed := embed framing
      ((wordsCfgAt input 0 (some ()) ![pre, word, []] []).shift ![1, 0, 0]) otherTapes heads
    let source := Function.update (fun _ => []) (Fin.last k) (encGateKind encBits kind)
    let initial := InputPrefix.config pre (tm.initCfg (pre ++ input))
    let queryEntry : AuxPDA.Cfg N Bool Bool _ input :=
      ⟨embed query initial packed.workTapes packed.workTapePos, stack⟩
    let answer := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q) source [])
    let buffered := embed query answer packed.workTapes packed.workTapePos
    let raw := (wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0]
    let decoded := embed decoder (wordsCfgAt input 0 (none : Option GateAnswerDecoderState)
      (decodedGateAnswerWords (Function.Embedding.refl (Fin 7)) kind
        (Function.update (fun _ => []) 5 (encGateKind encBits kind))) [])
      buffered.workTapes buffered.workTapePos
    let machine := inspectGateAnswer tm query framing decoder
    let cfg := ⟨(embed framing raw otherTapes heads).withState (some machine.q₀), stack⟩
    ∀ {indices},
      (prefixQuery tm query).runBranch queryEntry indices =
        some ⟨buffered, stack⟩ →
      (∀ i : Fin 7, i ≠ 5 → buffered.workTapes (decoder i) = fun _ => none) →
      (∀ i : Fin 7, buffered.workTapePos (decoder i) = 0) →
      machine.HaltsWithin
        (6 * word.length + 15 + indices.length + (30 * (encGateKind encBits kind).length + 80))
        cfg ∧
        (∃! trace, ∃ out, machine.runBranch cfg trace = some out ∧ out.Halted ∧
          out.stack = stack ∧ out.tapes.inputPos = 0 ∧
          gateVisitKind tapes out.tapes.inputSymbol out.tapes.workTapeSymbols out.topSym =
            kind.map (fun _ => ()) ∧
          out.tapes.workTapePos tapes.left = 0 ∧ out.tapes.workTapePos tapes.right = 0 ∧
          out.tapes.workTapes tapes.left = tapeOfList (gateAnswerWord (.inr true) kind) ∧
          out.tapes.workTapes tapes.right = tapeOfList (gateAnswerWord (.inr false) kind) ∧
          out.tapes.workTapes = decoded.workTapes ∧ out.tapes.workTapePos = decoded.workTapePos ∧
          out.tapes.output = []) ∧
        ∀ {r q : ℕ}, (∀ i, |cfg.tapes.workTapePos i| ≤ (r : ℤ)) →
          (∀ choices out, (prefixQuery tm query).runBranch queryEntry choices = some out →
            ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
          ∀ choices out, machine.runBranch cfg choices = some out → ∀ i,
            |out.tapes.workTapePos i| ≤
              (max (r + (6 * word.length + 15)) q +
                (30 * (encGateKind encBits kind).length + 80) : ℕ) := by
  intro pre packed source initial queryEntry answer buffered raw decoded machine cfg
    indices hquery hspare hheads
  let frameTM := frameWorkWord.extendTapes framing
  let prepare := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic frameTM)
  let inspect := prepare.seq (prefixQuery tm query)
  let decode := decodeGateAnswerAux decoder
  let start := embed framing raw otherTapes heads
  have hhalt : buffered.Halted := (InputPrefix.config_halted_iff pre _).mpr
    (show (wordsCfg (pre ++ input) (none : Option Q) source []).Halted from rfl)
  obtain ⟨hclock, ⟨queryTrace, hrun, _⟩, hquerySpace⟩ :=
    frameWorkWord_prefixQuery_runBranch tm query framing hshared hsep word 0
      otherTapes heads hblank hhead stack hquery hhalt
  let ws : Fin 7 → List Bool := Function.update (fun _ => []) 5 (encGateKind encBits kind)
  have hws (i : Fin 7) (hi : i ≠ 5) : ws i = [] := Function.update_of_ne hi _ _
  have hclear (i : Fin 5) : ws (i.castAdd 2) = [] :=
    hws _ (by simp [Fin.ext_iff]; omega)
  obtain ⟨_, _, ⟨decodeTrace, ⟨hdecodeLen, hdec⟩, _⟩, hkind, hl, hr⟩ :=
    decodeGateAnswerAux_runBranch (input := input) tapes decoder htag hleft hright kind 0 ws
      buffered.workTapes buffered.workTapePos stack []
      (Function.update_self _ _ _) (hws 6 (by decide)) hclear
  have htapes (i : Fin 7) :
      buffered.workTapes (decoder i) = (wordsCfgAt input 0 (some decode.q₀) ws []).workTapes i := by
    by_cases hi : i = 5
    · subst i
      rw [hsource, embed_workTapes_embed, InputPrefix.config_workTapes]
      simp [source, ws, wordsCfg, wordsCfgAt]
    · rw [hspare i hi]
      simp [wordsCfgAt, hws i hi]
  have hdata : embed decoder (wordsCfgAt input 0 (some decode.q₀) ws [])
      buffered.workTapes buffered.workTapePos = buffered.withState (some decode.q₀) := by
    rw [embed_eq_of_forall_embed decoder _ htapes hheads]
    have ha := InputPrefix.config_wordsCfg (input := input) pre
      (delimit_ne_nil word) (none : Option Q) source []
    exact Cfg.ext rfl (congrArg Cfg.inputPos ha).symm rfl rfl (congrArg Cfg.output ha).symm
  change decode.runBranch
    ⟨embed decoder (wordsCfgAt input 0 (some decode.q₀) ws [])
      buffered.workTapes buffered.workTapePos, stack⟩ decodeTrace = some ⟨decoded, stack⟩ at hdec
  rw [hdata] at hdec
  have hmid {State : Type} : (Sequential.right (First := State) (⟨buffered, stack⟩ :
      AuxPDA.Cfg N Bool Bool _ input)).Halted := Option.map_eq_none_iff.mpr hhalt
  have hinspectDet : ∀ c : AuxPDA.Cfg N Bool Bool _ input, (inspect.actions c).length ≤ 1 :=
    seq_actions_length_le_one prepare (prefixQuery tm query)
      (ofDeterministic_actions_length_le_one frameTM)
      (prefixQuery_actions_length_le_one tm query)
  obtain ⟨hbound, hfull, huniq, hrad⟩ := seq_det_runBranch inspect decode hinspectDet
    (ofDeterministic_actions_length_le_one _) hrun hmid hdec rfl
  have hentry : Sequential.left decode (Sequential.left (prefixQuery tm query)
      ⟨start.withState (some prepare.q₀), stack⟩) = cfg := by
    simp only [Sequential.left, Cfg.withState, Cfg.mapState, Option.elim_some, cfg, machine,
      inspectGateAnswer, seq_q₀, prepare, frameTM, start]
  rw [hentry] at hbound hfull huniq
  refine ⟨hbound.mono (Nat.add_le_add (hclock.length_le hrun) hdecodeLen),
    ⟨queryTrace ++ decodeTrace, ⟨_, hfull, rfl, rfl, rfl, hkind, ?_, ?_,
      hl, hr, rfl, rfl, rfl⟩, fun _ ⟨_, hr, hh, _⟩ => huniq _ _ hr hh⟩, ?_⟩
  · change decoded.workTapePos tapes.left = 0
    rw [hleft, embed_workTapePos_embed]
    rfl
  · change decoded.workTapePos tapes.right = 0
    rw [hright, embed_workTapePos_embed]
    rfl
  intro r q hstart hqueryPos trace out hrun' i
  rw [← hentry] at hrun'
  exact (hrad (hquerySpace hstart hqueryPos) trace out hrun' i).trans
    (Int.ofNat_le.mpr (Nat.add_le_add_left hdecodeLen _))

open MultiTapeTM in
/-- Unpack the guess after an OR query, or leave it in place for other gate kinds. -/
private noncomputable def restoreGateGuess (tape : Fin k) (packed : Bool) :
    MultiTapeTM k Bool (if packed then EraseFrameState else Unit) :=
  match packed with
  | true => eraseFrame.freezeInput.extendTapes (tapeEmb tape)
  | false => nop k Bool

open MultiTapeTM in
/-- Restore the work tapes before the next visit. An OR case removes the framed parent
from its guess tape, then all cases clear the selected scratch tapes. -/
private noncomputable def restoreGateScratch (tapes : GateVisitTapes k) (scratch : List (Fin k))
    (packed : Bool) : CountingAuxPDA k Bool Bool
      ((if packed then EraseFrameState else Unit) ⊕ ClearWorkTapesState scratch) :=
  ofMultiTapeCTM (MultiTapeCTM.ofDeterministic
    ((restoreGateGuess tapes.guess packed).seq (clearWorkTapes Bool scratch)))

/-- The data left after restoring a gate's scratch tapes and, when selected, unpacking
its guess. All selected scratch heads return to their original coordinates. -/
private def restoredGateScratch {State : Type} (tapes : GateVisitTapes k)
    (scratch : List (Fin k)) (origins : Fin k → ℤ) (packed : Bool) (guess : List Bool)
    (cfg : Cfg k Bool State input) : Cfg k Bool Unit input :=
  { cfg.withState none with
    workTapes := fun i => if i ∈ scratch then fun _ => none
      else if packed ∧ i = tapes.guess then tapeOfList guess else cfg.workTapes i
    workTapePos := fun i => if i ∈ scratch then origins i
      else if packed ∧ i = tapes.guess then 0 else cfg.workTapePos i }

open MultiTapeTM in
private theorem runsBetween_restoreGateGuess (tape : Fin k) (c : Cfg k Bool Unit input)
    (parent : Option (List Bool)) (guess : List Bool)
    (hpacked : ∀ word, parent = some word →
      c.workTapes tape = (fun z => tapeOfList (delimit word ++ guess) (z + (delimit word).length)) ∧
      c.workTapePos tape = -(delimit word).length) :
    let d : Cfg k Bool Unit input :=
      if parent.isSome then
        { c with workTapes := Function.update c.workTapes tape (tapeOfList guess)
                 workTapePos := Function.update c.workTapePos tape 0 }
      else c
    let cost := parent.elim 1 (fun word => 2 * word.length + 1)
    RunsBetween (restoreGateGuess tape parent.isSome) c d cost (k * (cost + 1)) := by
  cases parent with
  | none => exact RunsBetween.of_runFrom (runFrom_nop_withState c)
  | some word =>
    obtain ⟨hw, hp⟩ := hpacked word rfl
    let o : ℤ := -(delimit word).length
    let start : Cfg 1 Bool Unit [] :=
      tapesCfg [] (fun _ => delimit word ++ guess) (fun _ => o) (fun _ => o) c.output
    let stop : Cfg 1 Bool Unit [] :=
      tapesCfg [] (fun _ => guess) (fun _ => 0) (fun _ => 0) c.output
    have hview : viewCfg (tapeEmb tape) c =
        (FreezeInput.atPos c.inputPos start).withState c.state := by
      refine Cfg.ext rfl rfl (funext fun _ => ?_) (funext fun _ => hp) rfl
      change c.workTapes tape = _
      rw [hw]
      funext z
      change tapeOfList (delimit word ++ guess) (z + (delimit word).length) =
        tapeOfList (delimit word ++ guess) (z - o)
      rw [sub_neg_eq_add]
    have hsmall : RunsBetween eraseFrame.freezeInput (viewCfg (tapeEmb tape) c)
        (FreezeInput.atPos c.inputPos stop) (2 * word.length + 1) (1 * (2 * word.length + 1 + 1)) :=
      RunsBetween.of_runFrom (by
        rw [hview]
        change eraseFrame.freezeInput.runFrom (FreezeInput.atPos c.inputPos
          (start.withState (some eraseFrame.q₀))) _ = _
        rw [FreezeInput.runFrom_atPos]
        exact congrArg (FreezeInput.atPos c.inputPos) (by
          simpa only [start, stop, show o + (delimit word).length = 0 by simp [o]] using
            (runsBetween_eraseFrame word guess o c.output).1))
    apply RunsBetween.of_runFrom
    simp only [Option.isSome_some, Option.elim_some, restoreGateGuess]
    rw [(hsmall.extendTapes (tapeEmb tape) (c := c)).1, embed_tapeEmb]
    refine Cfg.ext rfl rfl ?_ rfl rfl
    exact congrArg (Function.update c.workTapes tape) (funext fun z => by
      simp [stop, FreezeInput.atPos])

open MultiTapeTM in
/-- Replace a packed replay register by the buffered query answer. Tape `copy 0` holds
the packed old register, `copy 1` holds the answer, and `copy 2` is blank scratch. -/
private noncomputable def commitReplayWeight (copy : Fin 3 ↪ Fin k) :=
  (restoreGateGuess (copy 0) true).seq (replaceWorkWord copy true)

open MultiTapeTM in
/-- An answer at cell zero replaces the packed register at cell zero. The source answer,
physical input head and other work tapes are retained. Both time and visited cells are
linear in the lengths of the gate word, old register and answer. -/
private theorem runsBetween_commitReplayWeight (copy : Fin 3 ↪ Fin k) (c : Cfg k Bool Unit input)
    (gate old next : List Bool)
    (hpack : c.workTapes (copy 0) =
      fun z => tapeOfList (delimit gate ++ old) (z + (delimit gate).length))
    (hpackHead : c.workTapePos (copy 0) = -(delimit gate).length)
    (hanswer : c.workTapes (copy 1) = tapeOfList next)
    (hscratch : c.workTapes (copy 2) = tapeOfList [])
    (hanswerHead : c.workTapePos (copy 1) = 0)
    (hscratchHead : c.workTapePos (copy 2) = 0) :
    let cost := (2 * gate.length + 1) + ((0 + 2 + 3 * (old.length + 1) + 1) +
      (3 * next.length + 10))
    RunsBetween (commitReplayWeight copy) c
      { c with
        workTapes := Function.update c.workTapes (copy 0) (tapeOfList next)
        workTapePos := Function.update c.workTapePos (copy 0) 0 }
      cost (k * (cost + 1)) := by
  let tape := copy 0
  let unpacked : Cfg k Bool Unit input := { c with
    workTapes := Function.update c.workTapes tape (tapeOfList old)
    workTapePos := Function.update c.workTapePos tape 0 }
  have hunpack := runsBetween_restoreGateGuess tape c (some gate) old
    (fun _ h => Option.some.inj h ▸ ⟨hpack, hpackHead⟩)
  have ht (i : Fin 3) : unpacked.workTapes (copy i) = tapeOfList (![old, next, []] i) := by
    fin_cases i <;> simp [unpacked, tape, copy.injective.eq_iff, hanswer, hscratch]
  have hp (i : Fin 3) : unpacked.workTapePos (copy i) = 0 := by
    fin_cases i <;> simp [unpacked, tape, copy.injective.eq_iff, hanswerHead, hscratchHead]
  have hfull := hunpack.seq (runsBetween_replaceWorkWord copy true unpacked old next ht hp)
  simp only [unpacked, tape, Function.update_idem] at hfull
  apply RunsBetween.of_runFrom
  exact hfull.1

open MultiTapeTM in
/-- Apply the packed weight query and install its answer on the live accumulator tape. -/
private noncomputable def advanceNativeReplayWeight {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (layout : Fin (k + 1 + 1) ↪ Fin N) (registers : Fin 4 ↪ Fin N) (copy : Fin 3 ↪ Fin N) :=
  (packedPrefixQuery tm layout registers Bool).seq
    (ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (commitReplayWeight copy)))

open MultiTapeTM in
/-- Running a buffered weight query on the live gate and accumulator installs the exact
answer back at the accumulator's original head coordinate. The phases have a unique
complete trace and preserve the popped gate, physical input cursor and pending stack. -/
private theorem advanceNativeReplayWeight_runBranch {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (layout : Fin (k + 1 + 1) ↪ Fin N) (registers : Fin 4 ↪ Fin N) (copy : Fin 3 ↪ Fin N)
    (hshared : registers 0 = layout (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), layout i.castSucc ∉ Set.range registers)
    (hstate : copy 0 = registers 3) (hanswer : copy 1 = layout (Fin.last k).castSucc)
    (hscratch : copy 2 = registers 2)
    (gate old next : List Bool) (tapes : Fin N → ℤ → Option Bool) (heads : Fin N → ℤ)
    (hblank : ∀ i : Fin (k + 1), tapes (layout i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (layout i.castSucc) = 0) (stack : List Bool) :
    let word := encProd encBits encBits (gate, old)
    let pre := delimit word
    let ready := packedPrefixQueryReady (input := input) registers gate old tapes heads
    let initial := InputPrefix.config pre (tm.initCfg (pre ++ input))
    let queryEntry : AuxPDA.Cfg N Bool Bool _ input :=
      ⟨embed layout initial ready.workTapes ready.workTapePos, stack⟩
    let reply := wordsCfg (pre ++ input) (none : Option Q)
      (Function.update (fun _ => []) (Fin.last k) next) []
    let done := embed layout (InputPrefix.config pre reply) ready.workTapes ready.workTapePos
    let origins : Fin 4 → ℤ := ![1, 0, 0, 0]
    let raw := FreezeInput.atPos (input := input) 0
      (tapesCfg [] ![[], gate, [], old] origins origins [])
    let query := packedPrefixQuery tm layout registers Bool
    let store := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic
      (commitReplayWeight copy))
    let entry := Sequential.left store
      ⟨(embed registers raw tapes heads).withState (some query.q₀), stack⟩
    let packSteps := 6 * gate.length + 15 + ((delimit gate).length + 1 +
      ((delimit gate).length + 2))
    let storeSteps := (2 * gate.length + 1) + ((0 + 2 + 3 * (old.length + 1) + 1) +
      (3 * next.length + 10))
    ∀ {indices},
      (prefixQuery tm layout).runBranch queryEntry indices =
        some ⟨done, stack⟩ →
      (advanceNativeReplayWeight tm layout registers copy).HaltsWithin
        (packSteps + (6 * word.length + 15 + indices.length) + storeSteps) entry ∧
      (∃! trace, ∃ final,
        (advanceNativeReplayWeight tm layout registers copy).runBranch entry trace = some final ∧
        final.Halted ∧ final.stack = stack ∧ final.tapes.inputPos = 0 ∧ final.tapes.output = [] ∧
        final.tapes.workTapes = Function.update done.workTapes (copy 0) (tapeOfList next) ∧
        final.tapes.workTapePos = Function.update done.workTapePos (copy 0) 0 ∧
        final.tapes.workTapes (registers 1) = tapeOfList gate ∧
        final.tapes.workTapePos (registers 1) = 0) ∧
      ∀ {r q : ℕ}, (∀ i, |entry.tapes.workTapePos i| ≤ (r : ℤ)) →
        (∀ choices out, (prefixQuery tm layout).runBranch queryEntry choices = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
        ∀ choices out, (advanceNativeReplayWeight tm layout registers copy).runBranch
          entry choices = some out → ∀ i,
          |out.tapes.workTapePos i| ≤ (max (r + packSteps + (6 * word.length + 15)) q +
            storeSteps : ℕ) := by
  intro word pre ready initial queryEntry reply done origins raw query store entry packSteps
    storeSteps indices hquery
  have hhalt : done.Halted := (InputPrefix.config_halted_iff pre reply).mpr rfl
  obtain ⟨hclock, ⟨trace, ⟨buffered, hr, hh, hw, hp, hs, hinput, hout⟩, _⟩, hquerySpace⟩ :=
    packedPrefixQuery_runBranch tm layout registers hshared hsep gate old tapes heads
      hblank hhead stack hquery hhalt
  have houtside {i : Fin 4} (hi : i ≠ 0) : registers i ∉ Set.range layout := by
    rintro ⟨j, hj⟩
    cases j using Fin.lastCases with
    | last => exact hi (registers.injective (hj.symm.trans hshared.symm))
    | cast j => exact hsep j ⟨i, hj.symm⟩
  have h3 := houtside (i := 3) (by decide)
  have h2 := houtside (i := 2) (by decide)
  have h1 := houtside (i := 1) (by decide)
  obtain ⟨hpacked, hpHead, hscratchBlank, hsHead, hgateWord, hgHead⟩ :=
    packedPrefixQueryReady_registers (input := input) registers gate old tapes heads
  let c := buffered.tapes.withState (none : Option Unit)
  have hwords := InputPrefix.config_wordsCfg (input := input) pre (delimit_ne_nil word)
    (none : Option Q) (Function.update (fun _ => []) (Fin.last k) next) []
  have hc : RunsBetween (commitReplayWeight copy) c
      { c with
        workTapes := Function.update c.workTapes (copy 0) (tapeOfList next)
        workTapePos := Function.update c.workTapePos (copy 0) 0 }
      storeSteps (N * (storeSteps + 1)) :=
    runsBetween_commitReplayWeight copy c gate old next
      (by change buffered.tapes.workTapes (copy 0) = _
          rw [hstate, hw, embed_workTapes_of_notMem_range _ _ _ _ h3]
          exact hpacked)
      (by change buffered.tapes.workTapePos (copy 0) = _
          rw [hstate, hp, embed_workTapePos_of_notMem_range _ _ _ _ h3]
          exact hpHead)
      (by change buffered.tapes.workTapes (copy 1) = _
          rw [hanswer, hw, embed_workTapes_embed, InputPrefix.config_workTapes]
          simp [reply, wordsCfg])
      (by change buffered.tapes.workTapes (copy 2) = _
          rw [hscratch, hw, embed_workTapes_of_notMem_range _ _ _ _ h2]
          exact hscratchBlank)
      (by change buffered.tapes.workTapePos (copy 1) = 0
          rw [hanswer, hp, embed_workTapePos_embed, InputPrefix.config_workTapePos]
          rfl)
      (by change buffered.tapes.workTapePos (copy 2) = 0
          rw [hscratch, hp, embed_workTapePos_of_notMem_range _ _ _ _ h2]
          exact hsHead)
  obtain ⟨_, suffix, ⟨hlen, hstore⟩, _⟩ :=
    ofDeterministic_runBranch_of_runsBetween (commitReplayWeight copy) hc buffered.stack
  obtain ⟨hclock', hrun, huniq, hrad⟩ := seq_det_runBranch query store
    (packedPrefixQuery_actions_length_le_one tm layout registers)
    (ofDeterministic_actions_length_le_one _) hr hh hstore rfl
  have hgate : registers 1 ≠ copy 0 := by
    rw [hstate, registers.injective.ne_iff]
    decide
  refine ⟨hclock'.mono (Nat.add_le_add (hclock.length_le hr) hlen),
    ⟨trace ++ suffix, ⟨_, hrun, rfl, hs, hinput.trans (congrArg Cfg.inputPos hwords),
      hout.trans (congrArg Cfg.output hwords), ?_, ?_, ?_, ?_⟩,
      fun _ ⟨_, ho, hhalted, _⟩ => huniq _ _ ho hhalted⟩,
    fun hstart hqueryPos choices out ho i =>
      (hrad (hquerySpace hstart hqueryPos) choices out ho i).trans
        (Int.ofNat_le.mpr (Nat.add_le_add_left hlen _))⟩
  · exact congrArg (Function.update · (copy 0) (tapeOfList next)) hw
  · exact congrArg (Function.update · (copy 0) 0) hp
  · change Function.update buffered.tapes.workTapes (copy 0) (tapeOfList next) (registers 1) = _
    rw [Function.update_of_ne hgate, hw, embed_workTapes_of_notMem_range _ _ _ _ h1]
    exact hgateWord
  · change Function.update buffered.tapes.workTapePos (copy 0) 0 (registers 1) = _
    rw [Function.update_of_ne hgate, hp, embed_workTapePos_of_notMem_range _ _ _ _ h1]
    exact hgHead

open MultiTapeTM in
/-- Reusing a visit's scratch tapes adds one deterministic suffix. It returns each scratch head to
its original coordinate and, after an OR query, restores the original-width guess word at cell
zero. The pending stack, physical input and tapes outside the reset are preserved. -/
private theorem restoreGateScratch_runBranch {State : Type} (tapes : GateVisitTapes k)
    (scratch : List (Fin k)) (hn : scratch.Nodup) (hguess : tapes.guess ∉ scratch)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (parent : Option (List Bool)) (guess : List Bool)
    (words : Fin k → List Bool) (origins : Fin k → ℤ) (offsets : Fin k → ℕ)
    (hpacked : ∀ word, parent = some word →
      cfg.tapes.workTapes tapes.guess =
        (fun z => tapeOfList (delimit word ++ guess) (z + (delimit word).length)) ∧
      cfg.tapes.workTapePos tapes.guess = -(delimit word).length)
    (ht : ∀ i ∈ scratch, cfg.tapes.workTapes i = fun z => tapeOfList (words i) (z - origins i))
    (hh : ∀ i ∈ scratch, cfg.tapes.workTapePos i = (offsets i : ℤ) + origins i)
    (hb : ∀ i ∈ scratch, offsets i ≤ (words i).length) :
    let machine := restoreGateScratch tapes scratch parent.isSome
    let cost := parent.elim 1 (fun word => 2 * word.length + 1) +
      ((scratch.map fun i => offsets i + 2 + 3 * ((words i).length + 1)).sum + 1)
    let data := restoredGateScratch tapes scratch origins parent.isSome guess cfg.tapes
    let finish : AuxPDA.Cfg k Bool Bool _ input := ⟨data.withState none, cfg.stack⟩
    machine.HaltsWithin cost (Sequential.start machine cfg) ∧
      ∃! trace, machine.runBranch (Sequential.start machine cfg) trace = some finish := by
  intro machine cost data finish
  let c := cfg.tapes.withState (none : Option Unit)
  let d : Cfg k Bool Unit input :=
    if parent.isSome then { c with
      workTapes := Function.update c.workTapes tapes.guess (tapeOfList guess)
      workTapePos := Function.update c.workTapePos tapes.guess 0 } else c
  have hd (i : Fin k) (hi : i ≠ tapes.guess) :
      d.workTapes i = cfg.tapes.workTapes i ∧ d.workTapePos i = cfg.tapes.workTapePos i := by
    by_cases hp : parent.isSome <;> simp [d, c, hp, Cfg.withState, Function.update_of_ne hi]
  have hne (i : Fin k) (hi : i ∈ scratch) : i ≠ tapes.guess := fun he => hguess (he ▸ hi)
  have hseq := (runsBetween_restoreGateGuess tapes.guess c parent guess hpacked).seq
    (runsBetween_clearWorkTapes scratch hn d words origins offsets
      (fun i hi => (hd i (hne i hi)).1.trans (ht i hi))
      (fun i hi => (hd i (hne i hi)).2.trans (hh i hi)) hb)
  have he (i : Fin k) :
      d.workTapes i = (if parent.isSome ∧ i = tapes.guess then tapeOfList guess else
        cfg.tapes.workTapes i) ∧
      d.workTapePos i = (if parent.isSome ∧ i = tapes.guess then 0 else
        cfg.tapes.workTapePos i) := by
    by_cases hp : parent.isSome <;> by_cases hi : i = tapes.guess <;>
      simp [d, c, hp, hi, Cfg.withState]
  have hdata : d.inputPos = cfg.tapes.inputPos ∧ d.output = cfg.tapes.output := by
    by_cases hp : parent.isSome <;> simp [d, c, hp, Cfg.withState]
  have hf : ({ d with
      workTapes := fun i => if i ∈ scratch then fun _ => none else d.workTapes i
      workTapePos := fun i => if i ∈ scratch then origins i else d.workTapePos i } :
      Cfg k Bool Unit input).withState
        (none : Option ((if parent.isSome then EraseFrameState else Unit) ⊕
          ClearWorkTapesState scratch)) = data.withState none :=
    Cfg.ext rfl hdata.1
      (funext fun i => by simp only [data, restoredGateScratch, Cfg.withState, (he i).1])
      (funext fun i => by simp only [data, restoredGateScratch, Cfg.withState, (he i).2]) hdata.2
  obtain ⟨hclock, trace, ⟨_, hr⟩, _⟩ :=
    ofDeterministic_runBranch_of_runsBetween _ hseq cfg.stack
  rw [hf] at hr
  exact ⟨hclock, trace, hr, fun other ho =>
    runBranch_unique_of_actions_length_le_one machine (ofDeterministic_actions_length_le_one _)
      ho hr rfl rfl⟩

/-- The mutable tape layout of a replay visit. The gate register, guess register, status,
and weight stay live across visits. The scratch tapes return to their specified origins. -/
structure ReplayVisitLayout (k : ℕ) where
  /-- The tapes read by the gate dispatcher and transfer cases. -/
  gate : GateVisitTapes k
  /-- The live seed and weight register. -/
  weight : Fin k
  /-- The finite list of tapes to clear after each visit. -/
  scratch : List (Fin k)
  /-- The coordinate where each scratch word starts. -/
  origin : Fin k → ℤ
  /-- Each scratch tape is cleared once. -/
  scratch_nodup : scratch.Nodup
  /-- The four retained registers have distinct tapes. -/
  registers_nodup : [gate.frame, gate.guess, gate.status, weight].Nodup
  /-- The scratch sweep cannot overwrite retained registers. -/
  scratch_separate : ∀ i ∈ [gate.frame, gate.guess, gate.status, weight], i ∉ scratch
  /-- Every work tape is either a live register or a scratch tape. -/
  cover : ∀ i, i ∈ [gate.frame, gate.guess, gate.status, weight] ∨ i ∈ scratch

/-- The live part of a successful visit, before or after the scratch reset. -/
structure ReplayLiveRegisters {State : Type} (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (pending : List (Fin N))
    (weight : ReplayWeightState) : Prop where
  /-- The native stack holds the pending gates in visit order. -/
  stack_eq : cfg.stack = pendingGateBits pending
  /-- The visit still records success. -/
  success : cfg.tapes.workTapeSymbols layout.gate.status = some true
  /-- The input head is at the left boundary. -/
  input_pos : cfg.tapes.inputPos = 0
  /-- The visit has emitted no verdict. -/
  output_nil : cfg.tapes.output = []
  /-- The gate register still has a complete marked interval for the next pop. -/
  frame_word : ∃ word, word.length = N.size ∧
    cfg.tapes.workTapes layout.gate.frame = tapeOfList word
  /-- The gate register is at its first cell. -/
  frame_pos : cfg.tapes.workTapePos layout.gate.frame = 0
  /-- The encoded seed and total occupy the weight register from cell zero. -/
  weight_word : cfg.tapes.workTapes layout.weight = tapeOfList (encReplayWeightState weight)
  /-- The weight register is at its first cell. -/
  weight_pos : cfg.tapes.workTapePos layout.weight = 0
  /-- The head over the success flag stays at cell zero. -/
  status_pos : cfg.tapes.workTapePos layout.gate.status = 0

/-- The entry invariant for another visit. The guess register is marked, and the scratch
words are empty with their heads at their layout's origins. -/
structure ReplayVisitReady {State : Type} (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (pending : List (Fin N))
    (weight : ReplayWeightState) : Prop
    extends ReplayLiveRegisters layout cfg pending weight where
  /-- Guessing can overwrite a complete fixed-width marked interval. -/
  guess_word : ∃ word, word.length = N.size ∧
    cfg.tapes.workTapes layout.gate.guess = tapeOfList word
  /-- The guess register is at its first cell. -/
  guess_pos : cfg.tapes.workTapePos layout.gate.guess = 0
  /-- All clearable scratch words are empty. -/
  scratch_blank : ∀ i ∈ layout.scratch, cfg.tapes.workTapes i = fun _ => none
  /-- All scratch heads are back at their initial positions. -/
  scratch_pos : ∀ i ∈ layout.scratch, cfg.tapes.workTapePos i = layout.origin i

private theorem ReplayLiveRegisters.withState {State State' : Type} {layout : ReplayVisitLayout k}
    {cfg : AuxPDA.Cfg k Bool Bool State input} {pending : List (Fin N)} {weight : ReplayWeightState}
    (live : ReplayLiveRegisters layout cfg pending weight) (state : Option State') :
    ReplayLiveRegisters layout ⟨cfg.tapes.withState state, cfg.stack⟩ pending weight :=
  ⟨live.stack_eq, live.success, live.input_pos, live.output_nil, live.frame_word,
    live.frame_pos, live.weight_word, live.weight_pos, live.status_pos⟩

private theorem ReplayLiveRegisters.of_preserve {State State' : Type} {layout : ReplayVisitLayout k}
    {cfg : AuxPDA.Cfg k Bool Bool State input} {out : AuxPDA.Cfg k Bool Bool State' input}
    {pending pending' : List (Fin N)} {weight : ReplayWeightState}
    (live : ReplayLiveRegisters layout cfg pending weight)
    (hstack : out.stack = pendingGateBits pending')
    (hstatus : out.tapes.workTapeSymbols layout.gate.status = some true)
    (hin : out.tapes.inputPos = 0) (hout : out.tapes.output = [])
    (hframe : out.tapes.workTapes layout.gate.frame = cfg.tapes.workTapes layout.gate.frame ∧
      out.tapes.workTapePos layout.gate.frame = cfg.tapes.workTapePos layout.gate.frame)
    (hweight : out.tapes.workTapes layout.weight = cfg.tapes.workTapes layout.weight ∧
      out.tapes.workTapePos layout.weight = cfg.tapes.workTapePos layout.weight)
    (hstatusPos : out.tapes.workTapePos layout.gate.status =
      cfg.tapes.workTapePos layout.gate.status) :
    ReplayLiveRegisters layout out pending' weight :=
  let ⟨word, hw, ht⟩ := live.frame_word
  ⟨hstack, hstatus, hin, hout, ⟨word, hw, hframe.1.trans ht⟩, hframe.2.trans live.frame_pos,
    hweight.1.trans live.weight_word, hweight.2.trans live.weight_pos,
    hstatusPos.trans live.status_pos⟩

private theorem ReplayVisitReady.withState {State State' : Type} {layout : ReplayVisitLayout k}
    {cfg : AuxPDA.Cfg k Bool Bool State input} {pending : List (Fin N)} {weight : ReplayWeightState}
    (ready : ReplayVisitReady layout cfg pending weight) (state : Option State') :
    ReplayVisitReady layout ⟨cfg.tapes.withState state, cfg.stack⟩ pending weight :=
  ⟨ready.toReplayLiveRegisters.withState state,
    ready.guess_word, ready.guess_pos, ready.scratch_blank, ready.scratch_pos⟩

/-- The starting head bound of a ready visit comes from the scratch origins and the
zero coordinates of the four live registers. -/
theorem ReplayVisitReady.abs_workTapePos_le {State : Type} {layout : ReplayVisitLayout k}
    {cfg : AuxPDA.Cfg k Bool Bool State input} {pending : List (Fin N)} {weight : ReplayWeightState}
    (ready : ReplayVisitReady layout cfg pending weight) (radius : ℕ)
    (horigin : ∀ i ∈ layout.scratch, |layout.origin i| ≤ (radius : ℤ)) :
    ∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ) := by
  intro i
  rcases layout.cover i with hi | hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    have hz : cfg.tapes.workTapePos i = 0 := by
      rcases hi with rfl | rfl | rfl | rfl
      · exact ready.frame_pos
      · exact ready.guess_pos
      · exact ready.status_pos
      · exact ready.weight_pos
    rw [hz, abs_zero]
    exact Int.natCast_nonneg _
  · rw [ready.scratch_pos i hi]
    exact horigin i hi

/-- The retained gate tag decides whether the guess on the OR tape must be unpacked. -/
private def replayVisitWasOr (layout : ReplayVisitLayout k) (inp : Option Bool)
    (work : Fin k → Option Bool) (top : Option Bool) : Bool :=
  match gateVisitKind layout.gate inp work top with
  | .or => true
  | _ => false

/-- Select the unpacking sweep for an OR gate and the ordinary sweep for the other cases. -/
private noncomputable def replayVisitReset (layout : ReplayVisitLayout k) :=
  dispatch (restoreGateScratch layout.gate layout.scratch) (replayVisitWasOr layout)

private theorem replayVisitReset_actions_length_le_one (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool _ input) :
    ((replayVisitReset layout).actions cfg).length ≤ 1 := by
  apply Dispatch.actions_length_le_one
  intro packed
  exact ofDeterministic_actions_length_le_one _

open MultiTapeTM in
/-- The selected cleanup sweep halts within the cost of erasing the allocated words and,
after an OR visit, unpacking the guess. This clock also applies when the visit rejected. -/
private theorem replayVisitReset_runBranch {State : Type} (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (parent : Option (List Bool))
    (hmode : Dispatch.selected (replayVisitWasOr layout) cfg = parent.isSome)
    (guess : List Bool) (words : Fin k → List Bool) (offsets : Fin k → ℕ)
    (hpacked : ∀ word, parent = some word →
      cfg.tapes.workTapes layout.gate.guess =
        (fun z => tapeOfList (delimit word ++ guess) (z + (delimit word).length)) ∧
      cfg.tapes.workTapePos layout.gate.guess = -(delimit word).length)
    (ht : ∀ i ∈ layout.scratch, cfg.tapes.workTapes i =
      fun z => tapeOfList (words i) (z - layout.origin i))
    (hh : ∀ i ∈ layout.scratch, cfg.tapes.workTapePos i = (offsets i : ℤ) + layout.origin i)
    (hb : ∀ i ∈ layout.scratch, offsets i ≤ (words i).length) :
    let machine := replayVisitReset layout
    let cost := parent.elim 1 (fun word => 2 * word.length + 1) +
      ((layout.scratch.map fun i => offsets i + 2 + 3 * ((words i).length + 1)).sum + 1)
    let data := restoredGateScratch layout.gate layout.scratch layout.origin parent.isSome
      guess cfg.tapes
    let done := Dispatch.embed
      (State := fun packed => (if packed then EraseFrameState else Unit) ⊕
        ClearWorkTapesState layout.scratch) parent.isSome ⟨data.withState none, cfg.stack⟩
    machine.HaltsWithin (cost + 1) (Sequential.start machine cfg) ∧
      ∃ trace, machine.runBranch (Sequential.start machine cfg) trace = some done := by
  let tapes := layout.gate
  have hg : tapes.guess ∉ layout.scratch :=
    layout.scratch_separate _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨hclock, trace, hrun, _⟩ := restoreGateScratch_runBranch tapes layout.scratch
    layout.scratch_nodup hg cfg parent guess words layout.origin offsets hpacked ht hh hb
  let phase := restoreGateScratch tapes layout.scratch
  let select := replayVisitWasOr layout
  let cost := parent.elim 1 (fun word => 2 * word.length + 1) +
    ((layout.scratch.map fun i => offsets i + 2 + 3 * ((words i).length + 1)).sum + 1)
  have hc : (phase (Dispatch.selected select cfg)).HaltsWithin cost
      (Dispatch.start phase (Dispatch.selected select cfg) cfg) := by
    rw [show Dispatch.selected select cfg = parent.isSome from hmode]
    exact hclock
  refine ⟨Dispatch.haltsWithin_entry phase select cfg cost hc, 0 :: trace, ?_⟩
  change (dispatch phase (replayVisitWasOr layout)).runBranch (Dispatch.entry _ cfg) _ = _
  rw [Dispatch.runBranch_entry, hmode]
  let data := restoredGateScratch tapes layout.scratch layout.origin parent.isSome guess cfg.tapes
  have hs : (phase parent.isSome).runBranch (Dispatch.start phase parent.isSome cfg) trace =
      some ⟨data.withState none, cfg.stack⟩ := hrun
  rw [hs]
  rfl

open MultiTapeTM in
/-- A scratch tape holds one contiguous word at its reset origin. Its head is on the word
or the blank cell immediately after it. -/
private def ReplayScratchWord (tape : ℤ → Option Bool) (head origin : ℤ) (width : ℕ) : Prop :=
  ∃ (word : List Bool) (offset : ℕ), word.length ≤ width ∧ offset ≤ word.length ∧
    tape = (fun z => tapeOfList word (z - origin)) ∧ head = (offset : ℤ) + origin

private theorem ReplayScratchWord.mono {tape : ℤ → Option Bool} {head origin : ℤ} {a b : ℕ}
    (h : ReplayScratchWord tape head origin a) (hle : a ≤ b) :
    ReplayScratchWord tape head origin b := by
  obtain ⟨word, offset, hlen, hpos, ht, hh⟩ := h
  exact ⟨word, offset, hlen.trans hle, hpos, ht, hh⟩

open MultiTapeTM in
private theorem replayScratchWord_atOrigin (word : List Bool) {origin : ℤ} {width : ℕ}
    (hwidth : word.length ≤ width) :
    ReplayScratchWord (fun z => tapeOfList word (z - origin)) origin origin width :=
  ⟨word, 0, hwidth, Nat.zero_le _, rfl, (zero_add _).symm⟩

private theorem replayScratchWord_blank (origin : ℤ) (width : ℕ) :
    ReplayScratchWord (fun _ => none) origin origin width := by
  simpa using replayScratchWord_atOrigin (origin := origin) [] (Nat.zero_le width)

private def ReplayScratchWithin {State : Type} (layout : ReplayVisitLayout k)
    (cfg : Cfg k Bool State input) (width : ℕ) : Prop :=
  ∀ i ∈ layout.scratch, ReplayScratchWord (cfg.workTapes i) (cfg.workTapePos i)
    (layout.origin i) width

open MultiTapeTM in
/-- A cap on each contiguous scratch word yields a uniform cleanup clock. On successful
branches, the same cleanup restores the full entry invariant for the next visit. -/
private theorem replayVisitReset_of_scratchWithin {State : Type} (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (parent : Option (List Bool))
    (hmode : Dispatch.selected (replayVisitWasOr layout) cfg = parent.isSome)
    (guess : List Bool) (hglen : guess.length = N.size)
    (hguess : cfg.tapes.workTapes layout.gate.guess = match parent with
      | none => tapeOfList guess
      | some word => fun z => tapeOfList (delimit word ++ guess) (z + (delimit word).length))
    (hguessPos : cfg.tapes.workTapePos layout.gate.guess = match parent with
      | none => 0
      | some word => -(delimit word).length)
    (width : ℕ) (hscratch : ReplayScratchWithin layout cfg.tapes width) :
    let machine := replayVisitReset layout
    let entry := Sequential.start machine cfg
    let fuel := parent.elim 1 (fun word => 2 * word.length + 1) +
      (layout.scratch.length * (4 * width + 5) + 2)
    machine.HaltsWithin fuel entry ∧
      (∀ trace out, machine.runBranch entry trace = some out → out.Halted →
        out.tapes.workTapeSymbols layout.gate.status =
          cfg.tapes.workTapeSymbols layout.gate.status) ∧
      ∀ (pending : List (Fin N)) (weight : ReplayWeightState),
        ReplayLiveRegisters layout cfg pending weight →
        ∃ trace out, machine.runBranch entry trace = some out ∧
          out.Halted ∧ ReplayVisitReady layout out pending weight := by
  classical
  intro machine entry fuel
  have hw (i : Fin k) :
      ∃ (word : List Bool) (offset : ℕ), i ∈ layout.scratch →
        word.length ≤ width ∧ offset ≤ word.length ∧
        cfg.tapes.workTapes i = (fun z => tapeOfList word (z - layout.origin i)) ∧
        cfg.tapes.workTapePos i = (offset : ℤ) + layout.origin i :=
    if hi : i ∈ layout.scratch then
      let ⟨word, offset, h⟩ := hscratch i hi
      ⟨word, offset, fun _ => h⟩
    else ⟨[], 0, fun hm => (hi hm).elim⟩
  choose words offsets hword using hw
  have hsum :
      (layout.scratch.map fun i => offsets i + 2 + 3 * ((words i).length + 1)).sum ≤
        layout.scratch.length * (4 * width + 5) := by
    rw [← List.length_map (f := fun i => offsets i + 2 + 3 * ((words i).length + 1))]
    refine List.sum_le_length_nsmul _ _ fun _ hy => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hwidth, hoffset, _, _⟩ := hword i hi
    change offsets i + 2 + 3 * ((words i).length + 1) ≤ 4 * width + 5
    omega
  obtain ⟨hclock, cleanupTrace, hcleanup⟩ := replayVisitReset_runBranch layout cfg parent hmode
    guess words offsets
    (fun word he => by
      subst parent
      exact ⟨hguess, hguessPos⟩)
    (fun i hi => (hword i hi).2.2.1) (fun i hi => (hword i hi).2.2.2)
    (fun i hi => (hword i hi).2.1)
  let tapes := layout.gate
  let data := restoredGateScratch tapes layout.scratch layout.origin parent.isSome guess cfg.tapes
  have hg : tapes.guess ∉ layout.scratch := layout.scratch_separate _ (by simp [tapes])
  have hkeep (i : Fin k) (hi : i ∈ [tapes.frame, tapes.guess, tapes.status, layout.weight])
      (hne : i ≠ tapes.guess) :
      data.workTapes i = cfg.tapes.workTapes i ∧ data.workTapePos i = cfg.tapes.workTapePos i := by
    simp [data, restoredGateScratch, Cfg.withState, layout.scratch_separate i hi, hne]
  have hn := layout.registers_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have hstatus := hkeep tapes.status (by simp) (Ne.symm hn.2.1.1)
  have hstSym : data.workTapeSymbols tapes.status = cfg.tapes.workTapeSymbols tapes.status := by
    change data.workTapes tapes.status (data.workTapePos tapes.status) = _
    rw [hstatus.1, hstatus.2]
    rfl
  refine ⟨hclock.mono (by dsimp only [fuel]; omega), fun trace out hr hh => ?_,
    fun pending weight live => ⟨cleanupTrace, _, hcleanup, rfl,
      ⟨live.of_preserve live.stack_eq (hstSym.trans live.success) live.input_pos live.output_nil
        (hkeep tapes.frame (by simp) hn.1.1)
        (hkeep layout.weight (by simp) (Ne.symm hn.2.1.2)) hstatus.2,
       ⟨guess, hglen, by
          change data.workTapes tapes.guess = tapeOfList guess
          cases parent <;>
            simp [data, restoredGateScratch, Cfg.withState, tapes, hg, hguess]⟩,
       by change data.workTapePos tapes.guess = 0
          cases parent <;>
            simp [data, restoredGateScratch, Cfg.withState, tapes, hg, hguessPos],
       fun i hi => by
         change data.workTapes i = _
         simp [data, restoredGateScratch, Cfg.withState, hi],
       fun i hi => by
         change data.workTapePos i = _
         simp [data, restoredGateScratch, Cfg.withState, hi]⟩⟩⟩
  have htrace := runBranch_unique_of_actions_length_le_one machine
    (replayVisitReset_actions_length_le_one layout) hr hcleanup hh rfl
  rw [htrace, hcleanup, Option.some.injEq] at hr
  exact hr ▸ hstSym

open MultiTapeTM in
/-- Start the pending stack with the root by pushing its reversed frame, then rewind the
same register so it can receive the first popped gate. -/
private noncomputable def startReplayStack (tape : Fin k) :
    CountingAuxPDA k Bool Bool (Unit ⊕ RewindWorkState) :=
  (pushWorkWord tape).seq (rewindAuxWorkWord tape)

open MultiTapeTM in
private theorem startReplayStack_actions_length_le_one (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input) :
    ((startReplayStack tape).actions cfg).length ≤ 1 :=
  seq_actions_length_le_one (input := input) (pushWorkWord tape)
    (rewindAuxWorkWord tape) (pushWorkWord_actions_length_le_one tape)
    (rewindAuxWorkWord_actions_length_le_one tape) cfg

open MultiTapeTM in
/-- A ready setup with an empty stack and a reversed root word becomes ready for the first
visit. The start-up has one complete trace and keeps the seed, total, and scratch registers. -/
private theorem startReplayStack_runBranch (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (root : Fin N) (weight : ReplayWeightState)
    (ready : ReplayVisitReady layout cfg ([] : List (Fin N)) weight)
    (hstate : cfg.tapes.state = some ())
    (hframe : cfg.tapes.workTapes layout.gate.frame = tapeOfList (finWord root).reverse) :
    let machine := startReplayStack layout.gate.frame
    let entry := Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg
    let finish : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input :=
      ⟨cfg.tapes.withState none, pendingGateBits [root]⟩
    machine.HaltsWithin (2 * N.size + 3) entry ∧
      (∃! trace, machine.runBranch entry trace = some finish) ∧
      ReplayVisitReady layout finish [root] weight := by
  intro machine entry finish
  let tape := layout.gate.frame
  let word := (finWord root).reverse
  have hread (j : ℕ) (_ : j ≤ N.size) :
      cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ)) = word[j]? := by
    rw [show cfg.tapes.workTapePos tape = 0 from ready.frame_pos, hframe, zero_add,
      tapeOfList_ofNat]
  obtain ⟨mid, hpush, hhalt, hstack, hwork, hheads, hinput, houtput⟩ :=
    pushGateFrame_runBranch tape cfg root [] hstate ready.stack_eq hread
  have hmid : mid.tapes.workTapePos tape = (N.size : ℤ) := by
    rw [hheads, Function.update_self, show cfg.tapes.workTapePos tape = 0 from ready.frame_pos,
      zero_add]
  obtain ⟨after, ⟨ht, hrewind⟩, _⟩ := rewindAuxWorkWord_runBranch tape mid word N.size
    (congrFun hwork tape |>.trans hframe) hmid (by simp [word])
  have hcleanHeads : Function.update mid.tapes.workTapePos tape 0 = cfg.tapes.workTapePos := by
    rw [hheads, Function.update_idem, ← show cfg.tapes.workTapePos tape = 0 from ready.frame_pos,
      Function.update_eq_self]
  obtain ⟨hc, hr, huniq, _⟩ := seq_det_runBranch (pushWorkWord tape) (rewindAuxWorkWord tape)
    (pushWorkWord_actions_length_le_one tape) (rewindAuxWorkWord_actions_length_le_one tape)
    hpush hhalt hrewind rfl
  have hs : machine.runBranch entry (List.replicate (N.size + 1) 0 ++ after) = some finish :=
    hr.trans (congrArg some (AuxPDA.Cfg.ext (Cfg.ext rfl hinput hwork hcleanHeads houtput) hstack))
  refine ⟨hc.mono (by simp only [List.length_replicate]; omega),
    ⟨_, hs, fun _ hu => huniq _ _ hu rfl⟩,
    ⟨⟨rfl, ready.success, ready.input_pos, ready.output_nil, ready.frame_word, ready.frame_pos,
      ready.weight_word, ready.weight_pos, ready.status_pos⟩, ready.guess_word, ready.guess_pos,
      ready.scratch_blank, ready.scratch_pos⟩⟩

/-- One visit of the repeated controller. It pops the current gate, advances its weight
register, inspects the gate and runs its transfer, then cleans the scratch tapes. -/
private noncomputable def nativeReplayVisit {Weight Inspect Check : Type}
    (layout : ReplayVisitLayout k)
    (weight : CountingAuxPDA k Bool Bool Weight) (inspect : CountingAuxPDA k Bool Bool Inspect)
    (check : CountingAuxPDA k Bool Bool Check) :=
  (gateVisit layout.gate (weight.seq inspect) check).seq (replayVisitReset layout)

/-- A bounded reset of the tapes left by each gate branch extends the same branch with a unique
suffix. Including the reset preserves the exact completed-branch multiplicity and adds at
most its clock to the time and head-position bounds. -/
private theorem nativeReplayVisit_branches {Weight Inspect Check : Type}
    (layout : ReplayVisitLayout k)
    (weight : CountingAuxPDA k Bool Bool Weight) (inspect : CountingAuxPDA k Bool Bool Inspect)
    (check : CountingAuxPDA k Bool Bool Check)
    (cfg : AuxPDA.Cfg k Bool Bool (GateVisitState (Weight ⊕ Inspect) Check) input)
    {fuel bound : ℕ} :
    let visit := gateVisit layout.gate (weight.seq inspect) check
    let reset := replayVisitReset layout
    let entry := Sequential.left reset cfg
    visit.HaltsWithin fuel cfg →
    (∀ before mid, visit.runBranch cfg before = some mid → mid.Halted →
      reset.HaltsWithin bound (Sequential.start reset mid)) →
    (nativeReplayVisit layout weight inspect check).HaltsWithin (fuel + bound) entry ∧
      (∃ correspondence : ↥(visit.branches fuel cfg) ≃
          ↥((nativeReplayVisit layout weight inspect check).branches (fuel + bound) entry),
        ∀ before, ∃ mid after final,
          visit.runBranch cfg before.val = some mid ∧ mid.Halted ∧
          reset.runBranch (Sequential.start reset mid) after = some final ∧ final.Halted ∧
          (correspondence before).val = before.val ++ after) ∧
      ∀ {r : ℕ}, (∀ choices out, visit.runBranch cfg choices = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (r : ℤ)) →
        ∀ choices out, (nativeReplayVisit layout weight inspect check).runBranch
          entry choices = some out → ∀ i, |out.tapes.workTapePos i| ≤ (r + bound : ℕ) := by
  intro visit reset entry hvisit hreset
  refine ⟨Sequential.haltsWithin_left visit reset hvisit hreset,
    Sequential.branches_equiv_of_deterministic_second visit reset cfg hvisit
      (replayVisitReset_actions_length_le_one layout) hreset, ?_⟩
  intro r hwork choices out hrun
  apply Sequential.runBranch_workTapePos visit reset cfg
    (P := fun pos => ∀ i, |pos i| ≤ (r + bound : ℕ)) _ _ hrun
  · intro before mid hb i
    exact (hwork before mid hb i).trans (Int.ofNat_le.mpr (Nat.le_add_right _ _))
  · intro before mid hb hh after final hf
    exact abs_workTapePos_le_of_length_le hf (hwork before mid hb)
      ((hreset before mid hb hh).length_le hf)

/-- A case trace first acquires the deterministic dispatcher prefix and then the reset
suffix. The correspondence tracks the resulting trace and its complete configuration. -/
private theorem nativeReplayVisit_case_equiv {Weight Inspect Check Case : Type}
    (layout : ReplayVisitLayout k) (weight : CountingAuxPDA k Bool Bool Weight)
    (inspect : CountingAuxPDA k Bool Bool Inspect) (check : CountingAuxPDA k Bool Bool Check)
    (cfg : AuxPDA.Cfg k Bool Bool (GateVisitState (Weight ⊕ Inspect) Check) input)
    (caseMachine : CountingAuxPDA k Bool Bool Case) (caseStart : AuxPDA.Cfg k Bool Bool Case input)
    (prefixTrace : List ℕ → List ℕ) (hinj : Function.Injective prefixTrace)
    (tagged : AuxPDA.Cfg k Bool Bool Case input →
      AuxPDA.Cfg k Bool Bool (GateVisitState (Weight ⊕ Inspect) Check) input)
    {fuel caseFuel bound radius : ℕ} :
    let visit := gateVisit layout.gate (weight.seq inspect) check
    let reset := replayVisitReset layout
    let body := nativeReplayVisit layout weight inspect check
    let entry := Sequential.left reset cfg
    visit.HaltsWithin fuel cfg →
    (∀ trace out, visit.runBranch cfg trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    visit.branches fuel cfg = (caseMachine.branches caseFuel caseStart).image prefixTrace →
    (∀ trace out, caseMachine.runBranch caseStart trace = some out →
      visit.runBranch cfg (prefixTrace trace) = some (tagged out)) →
    (∀ trace out, caseMachine.runBranch caseStart trace = some out → out.Halted →
      reset.HaltsWithin bound (Sequential.start reset (tagged out))) →
    body.HaltsWithin (fuel + bound) entry ∧
      (∀ trace out, body.runBranch entry trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (radius + bound : ℕ)) ∧
      ∃ traces : ↥(caseMachine.branches caseFuel caseStart) ≃ ↥(body.branches (fuel + bound) entry),
        ∀ before out, caseMachine.runBranch caseStart before.val = some out → out.Halted →
          ∃ after final, reset.runBranch (Sequential.start reset (tagged out)) after = some final ∧
            final.Halted ∧ (traces before).val = prefixTrace before.val ++ after ∧
            body.runBranch entry (traces before).val = some (Sequential.right final) := by
  intro visit reset body entry hc hpos hb happend hreset
  have hresetVisit (trace out) (hr : visit.runBranch cfg trace = some out) (hh : out.Halted) :
      reset.HaltsWithin bound (Sequential.start reset out) := by
    have hm := (visit.mem_branches_iff cfg fuel trace).mpr ⟨hc.length_le hr, out, hr, hh⟩
    rw [hb] at hm
    obtain ⟨suffix, hs, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨_, done, hcase, hd⟩ :=
      (caseMachine.mem_branches_iff caseStart caseFuel suffix).mp hs
    rw [happend suffix done hcase, Option.some.injEq] at hr
    exact hr ▸ hreset suffix done hcase hd
  obtain ⟨hbody, ⟨clean, hclean⟩, hspace⟩ :=
    nativeReplayVisit_branches layout weight inspect check cfg hc hresetVisit
  let encode : ↥(caseMachine.branches caseFuel caseStart) → ↥(visit.branches fuel cfg) :=
    fun b => ⟨prefixTrace b.val, by rw [hb]; exact Finset.mem_image.mpr ⟨_, b.property, rfl⟩⟩
  have encode_bij : Function.Bijective encode := by
    constructor
    · intro a b h
      exact Subtype.ext (hinj (congrArg Subtype.val h))
    · intro b
      have hm := congrArg (fun ts : Finset (List ℕ) => b.val ∈ ts) hb
      obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp (hm.mp b.property)
      exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  let lift := Equiv.ofBijective encode encode_bij
  refine ⟨hbody, hspace hpos, lift.trans clean, ?_⟩
  intro before out hr hh
  obtain ⟨mid, after, final, hm, hmHalted, ha, hf, htrace⟩ := hclean (lift before)
  have hrun := happend before.val out hr
  change visit.runBranch cfg (prefixTrace before.val) = some mid at hm
  rw [hrun, Option.some.injEq] at hm
  subst mid
  refine ⟨after, final, ha, hf, htrace, ?_⟩
  change body.runBranch entry (clean (lift before)).val = _
  rw [htrace]
  exact Sequential.runBranch_append visit reset hrun hmHalted ha

/-! ## Combined compiler-query workspace -/

/-- Four retained registers, eight local scratch registers, and a separate block for each
callback. Each callback's final tape supplies its stored input prefix. -/
private abbrev replayWorkTapes (kw ki ko : ℕ) :=
  12 + (kw + 1 + 1) + (ki + 1 + 1) + (ko + 1 + 1)

private def replayRegister (kw ki ko : ℕ) : Fin 12 ↪ Fin (replayWorkTapes kw ki ko) :=
  Fin.castLEEmb (by unfold replayWorkTapes; omega)

private def replayWeightQuery (kw ki ko : ℕ) :
    Fin (kw + 1 + 1) ↪ Fin (replayWorkTapes kw ki ko) :=
  ((Fin.natAddEmb 12).trans (Fin.castAddEmb (ki + 1 + 1))).trans (Fin.castAddEmb (ko + 1 + 1))

private def replayKindQuery (kw ki ko : ℕ) :
    Fin (ki + 1 + 1) ↪ Fin (replayWorkTapes kw ki ko) :=
  (Fin.natAddEmb (12 + (kw + 1 + 1))).trans (Fin.castAddEmb (ko + 1 + 1))

private def replayOrQuery (kw ki ko : ℕ) :
    Fin (ko + 1 + 1) ↪ Fin (replayWorkTapes kw ki ko) :=
  Fin.natAddEmb (12 + (kw + 1 + 1) + (ki + 1 + 1))

private theorem replayRegister_val {kw ki ko : ℕ} (r : Fin 12) :
    (replayRegister kw ki ko r).val = r.val := rfl

private theorem replayWeightQuery_val {kw ki ko : ℕ} (j : Fin (kw + 1 + 1)) :
    (replayWeightQuery kw ki ko j).val = 12 + j.val := rfl

private theorem replayKindQuery_val {kw ki ko : ℕ} (j : Fin (ki + 1 + 1)) :
    (replayKindQuery kw ki ko j).val = 12 + (kw + 1 + 1) + j.val := rfl

private theorem replayOrQuery_val {kw ki ko : ℕ} (j : Fin (ko + 1 + 1)) :
    (replayOrQuery kw ki ko j).val = 12 + (kw + 1 + 1) + (ki + 1 + 1) + j.val := rfl

private theorem notMem_range_replayWeightQuery {kw ki ko : ℕ}
    {i : Fin (replayWorkTapes kw ki ko)} (h : i.val < 12 ∨ 12 + (kw + 1 + 1) ≤ i.val) :
    i ∉ Set.range (replayWeightQuery kw ki ko) := by
  rintro ⟨j, hj⟩
  have := congrArg Fin.val hj
  rw [replayWeightQuery_val] at this
  omega

private theorem notMem_range_replayKindQuery {kw ki ko : ℕ}
    {i : Fin (replayWorkTapes kw ki ko)}
    (h : i.val < 12 + (kw + 1 + 1) ∨ 12 + (kw + 1 + 1) + (ki + 1 + 1) ≤ i.val) :
    i ∉ Set.range (replayKindQuery kw ki ko) := by
  rintro ⟨j, hj⟩
  have := congrArg Fin.val hj
  rw [replayKindQuery_val] at this
  omega

private def compiledReplayLayout (kw ki ko : ℕ) : ReplayVisitLayout (replayWorkTapes kw ki ko) where
  gate :=
    { frame := replayRegister kw ki ko 0
      guess := replayRegister kw ki ko 1
      status := replayRegister kw ki ko 2
      left := replayOrQuery kw ki ko (Fin.last ko).castSucc
      right := replayRegister kw ki ko 10
      tagBits := fun i => replayRegister kw ki ko ((Fin.natAdd 7 i).castAdd 2) }
  weight := replayRegister kw ki ko 3
  scratch := (List.finRange _).filter fun i => 4 ≤ i.val
  origin := fun i => if i = replayWeightQuery kw ki ko (Fin.last (kw + 1)) ∨
      i = replayKindQuery kw ki ko (Fin.last (ki + 1)) ∨
      i = replayOrQuery kw ki ko (Fin.last (ko + 1)) then 1 else 0
  scratch_nodup := (List.nodup_finRange _).filter _
  registers_nodup := by
    simp [replayRegister, List.nodup_cons, Fin.ext_iff]
  scratch_separate := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl | rfl | rfl) <;> simp [replayRegister]
  cover := by
    intro i
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, replayRegister, Fin.ext_iff, Fin.coe_castLEEmb, Fin.val_castLE]
    omega

private theorem mem_compiledReplayLayout_scratch_iff {kw ki ko : ℕ}
    (i : Fin (replayWorkTapes kw ki ko)) :
    i ∈ (compiledReplayLayout kw ki ko).scratch ↔ 4 ≤ i.val := by
  simp [compiledReplayLayout]

private theorem compiledReplayLayout_origin_eq_zero {kw ki ko : ℕ}
    (i : Fin (replayWorkTapes kw ki ko))
    (hw : i.val ≠ 12 + (kw + 1))
    (hi : i.val ≠ 12 + (kw + 1 + 1) + (ki + 1))
    (ho : i.val ≠ 12 + (kw + 1 + 1) + (ki + 1 + 1) + (ko + 1)) :
    (compiledReplayLayout kw ki ko).origin i = 0 := by
  simp [compiledReplayLayout, replayWeightQuery, replayKindQuery, replayOrQuery, Fin.ext_iff,
    hw, hi, ho]

private theorem compiledReplayLayout_origin_eq_zero_of_lt {kw ki ko : ℕ}
    (i : Fin (replayWorkTapes kw ki ko)) (hi : i.val < 12) :
    (compiledReplayLayout kw ki ko).origin i = 0 :=
  compiledReplayLayout_origin_eq_zero i (by omega) (by omega) (by omega)

private theorem replayTag_ne_status {kw ki ko : ℕ} (i : Fin 3) :
    (compiledReplayLayout kw ki ko).gate.tagBits i ≠
      (compiledReplayLayout kw ki ko).gate.status := by
  fin_index [compiledReplayLayout, replayRegister_val]

private theorem compiledReplayLayout_origin_le (kw ki ko : ℕ)
    (i : Fin (replayWorkTapes kw ki ko)) :
    |(compiledReplayLayout kw ki ko).origin i| ≤ 1 := by
  unfold compiledReplayLayout
  dsimp only
  split <;> decide

private theorem compiledReplayLayout_ready_head_bound {kw ki ko count : ℕ}
    {State : Type} {input : List Bool}
    {c : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool State input}
    {pending : List (Fin count)} {weight : ReplayWeightState}
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) c pending weight) :
    ∀ i, |c.tapes.workTapePos i| ≤ 1 :=
  ready.abs_workTapePos_le 1 fun i _ => compiledReplayLayout_origin_le kw ki ko i

private theorem compiledReplayLayout_query_scratch (kw ki ko : ℕ) :
    let layout := compiledReplayLayout kw ki ko
    (∀ i : Fin (kw + 1), replayWeightQuery kw ki ko i.castSucc ∈ layout.scratch ∧
      layout.origin (replayWeightQuery kw ki ko i.castSucc) = 0) ∧
    (∀ i : Fin (ki + 1), replayKindQuery kw ki ko i.castSucc ∈ layout.scratch ∧
      layout.origin (replayKindQuery kw ki ko i.castSucc) = 0) ∧
    (∀ i : Fin (ko + 1), replayOrQuery kw ki ko i.castSucc ∈ layout.scratch ∧
      layout.origin (replayOrQuery kw ki ko i.castSucc) = 0) := by
  dsimp only
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    simp [compiledReplayLayout, replayWeightQuery, replayKindQuery, replayOrQuery,
      Fin.ext_iff] <;> omega

private def replayWeightInput (kw ki ko : ℕ) : Fin 4 ↪ Fin (replayWorkTapes kw ki ko) where
  toFun := ![replayWeightQuery kw ki ko (Fin.last (kw + 1)), replayRegister kw ki ko 0,
    replayRegister kw ki ko 4, replayRegister kw ki ko 3]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [Fin.ext_iff, replayRegister, replayWeightQuery] at h ⊢ <;> omega

private def replayWeightOutput (kw ki ko : ℕ) : Fin 3 ↪ Fin (replayWorkTapes kw ki ko) where
  toFun := ![replayRegister kw ki ko 3, replayWeightQuery kw ki ko (Fin.last kw).castSucc,
    replayRegister kw ki ko 4]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [Fin.ext_iff, replayRegister, replayWeightQuery] at h ⊢ <;> omega

private def replayKindInput (kw ki ko : ℕ) : Fin 3 ↪ Fin (replayWorkTapes kw ki ko) where
  toFun := ![replayKindQuery kw ki ko (Fin.last (ki + 1)), replayRegister kw ki ko 0,
    replayRegister kw ki ko 5]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [Fin.ext_iff, replayRegister, replayKindQuery] at h ⊢ <;> omega

private def replayKindOutput (kw ki ko : ℕ) : Fin 7 ↪ Fin (replayWorkTapes kw ki ko) where
  toFun := ![replayRegister kw ki ko 7, replayRegister kw ki ko 8, replayRegister kw ki ko 9,
    replayOrQuery kw ki ko (Fin.last ko).castSucc, replayRegister kw ki ko 10,
    replayKindQuery kw ki ko (Fin.last ki).castSucc, replayRegister kw ki ko 11]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [Fin.ext_iff, replayRegister, replayOrQuery, replayKindQuery] at h ⊢ <;> omega

private def replayOrInput (kw ki ko : ℕ) : Fin 4 ↪ Fin (replayWorkTapes kw ki ko) where
  toFun := ![replayOrQuery kw ki ko (Fin.last (ko + 1)), replayRegister kw ki ko 0,
    replayRegister kw ki ko 6, replayRegister kw ki ko 1]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [Fin.ext_iff, replayRegister, replayOrQuery] at h ⊢ <;> omega

private theorem notMem_range_replayWeightInput {kw ki ko : ℕ}
    {i : Fin (replayWorkTapes kw ki ko)}
    (h0 : i.val ≠ 0) (h3 : i.val ≠ 3) (h4 : i.val ≠ 4) (hp : i.val ≠ 12 + (kw + 1)) :
    i ∉ Set.range (replayWeightInput kw ki ko) := by
  rintro ⟨j, hj⟩
  fin_cases j <;> simp [replayWeightInput, replayWeightQuery, replayRegister, Fin.ext_iff] at hj <;>
    omega

private theorem notMem_range_replayKindInput {kw ki ko : ℕ}
    {i : Fin (replayWorkTapes kw ki ko)}
    (h0 : i.val ≠ 0) (h5 : i.val ≠ 5) (hp : i.val ≠ 12 + (kw + 1 + 1) + (ki + 1)) :
    i ∉ Set.range (replayKindInput kw ki ko) := by
  rintro ⟨j, hj⟩
  fin_cases j <;> simp [replayKindInput, replayKindQuery, replayRegister, Fin.ext_iff] at hj <;>
    omega

private theorem notMem_range_replayKindOutput {kw ki ko : ℕ}
    {i : Fin (replayWorkTapes kw ki ko)}
    (hr : i.val < 7 ∨ 12 ≤ i.val)
    (hl : i.val ≠ 12 + (kw + 1 + 1) + (ki + 1 + 1) + ko)
    (hs : i.val ≠ 12 + (kw + 1 + 1) + ki) :
    i ∉ Set.range (replayKindOutput kw ki ko) := by
  rintro ⟨j, hj⟩
  fin_cases j <;>
    simp [replayKindOutput, replayKindQuery, replayOrQuery, replayRegister, Fin.ext_iff] at hj <;>
    omega

private theorem notMem_range_replayOrInput {kw ki ko : ℕ}
    {i : Fin (replayWorkTapes kw ki ko)}
    (h0 : i.val ≠ 0) (h1 : i.val ≠ 1) (h6 : i.val ≠ 6)
    (hp : i.val ≠ 12 + (kw + 1 + 1) + (ki + 1 + 1) + (ko + 1)) :
    i ∉ Set.range (replayOrInput kw ki ko) := by
  rintro ⟨j, hj⟩
  fin_cases j <;> simp [replayOrInput, replayOrQuery, replayRegister, Fin.ext_iff] at hj <;> omega

private theorem replayWeightQuery_separate (kw ki ko : ℕ) (i : Fin (kw + 1)) :
    replayWeightQuery kw ki ko i.castSucc ∉ Set.range (replayWeightInput kw ki ko) :=
  notMem_range_replayWeightInput (by rw [replayWeightQuery_val]; omega)
    (by rw [replayWeightQuery_val]; omega) (by rw [replayWeightQuery_val]; omega)
    (by rw [replayWeightQuery_val]; simp; omega)

private theorem replayKindQuery_separate (kw ki ko : ℕ) (i : Fin (ki + 1)) :
    replayKindQuery kw ki ko i.castSucc ∉ Set.range (replayKindInput kw ki ko) :=
  notMem_range_replayKindInput (by rw [replayKindQuery_val]; omega)
    (by rw [replayKindQuery_val]; omega) (by rw [replayKindQuery_val]; simp; omega)

private theorem replayOrQuery_separate (kw ki ko : ℕ) (i : Fin (ko + 1)) :
    replayOrQuery kw ki ko i.castSucc ∉ Set.range (replayOrInput kw ki ko) :=
  notMem_range_replayOrInput (by rw [replayOrQuery_val]; omega)
    (by rw [replayOrQuery_val]; omega) (by rw [replayOrQuery_val]; omega)
    (by rw [replayOrQuery_val]; simp; omega)

private theorem replayKindOutput_tagBits (kw ki ko : ℕ) (i : Fin 3) :
    (compiledReplayLayout kw ki ko).gate.tagBits i =
      replayKindOutput kw ki ko ((i.castAdd 2).castAdd 2) := by
  fin_cases i <;> rfl

open MultiTapeTM in
private noncomputable abbrev compiledReplayWeightAdvance {kw : ℕ} (ki ko : ℕ) {Q : Type}
    (tm : MultiTapeTM (kw + 1) Bool Q) :=
  advanceNativeReplayWeight tm (replayWeightQuery kw ki ko)
    (replayWeightInput kw ki ko) (replayWeightOutput kw ki ko)

open MultiTapeTM in
private noncomputable abbrev compiledReplayInspection {ki : ℕ} (kw ko : ℕ) {Q : Type}
    (tm : MultiTapeTM (ki + 1) Bool Q) :=
  inspectGateAnswer tm (replayKindQuery kw ki ko)
    (replayKindInput kw ki ko) (replayKindOutput kw ki ko)

open MultiTapeTM in
private noncomputable abbrev compiledReplayOrCheck {ko : ℕ} (kw ki : ℕ) {Q : Type}
    (tm : MultiTapeTM (ko + 1) Bool Q) :=
  packedOrCheck tm (replayOrQuery kw ki ko) (replayOrInput kw ki ko)

open MultiTapeTM in
/-- The three stored-prefix callbacks share the retained registers of one replay visit.
The OR callback's output tape doubles as the left child tape of the inspection phase. -/
private noncomputable def compiledReplayVisit {kw ki ko : ℕ} {Qw Qi Qo : Type}
    (weight : MultiTapeTM (kw + 1) Bool Qw) (kind : MultiTapeTM (ki + 1) Bool Qi)
    (orChild : MultiTapeTM (ko + 1) Bool Qo) :=
  nativeReplayVisit (compiledReplayLayout kw ki ko)
    (compiledReplayWeightAdvance ki ko weight)
    (compiledReplayInspection kw ko kind)
    (compiledReplayOrCheck kw ki orChild)

open MultiTapeTM in
private theorem compiledReplayVisit_finite {kw ki ko : ℕ} {Qw Qi Qo : Type}
    [Finite Qw] [Finite Qi] [Finite Qo]
    (weight : MultiTapeTM (kw + 1) Bool Qw) (kind : MultiTapeTM (ki + 1) Bool Qi)
    (orChild : MultiTapeTM (ko + 1) Bool Qo) :
    (fun {State : Type} (_ : CountingAuxPDA (replayWorkTapes kw ki ko) Bool Bool State) =>
      Finite State) (compiledReplayVisit weight kind orChild) := by
  let : Finite (GateKind Unit) := Finite.of_equiv _ (GateKind.equivSum Unit).symm
  let {Check : Type} [Finite Check] (tag : GateKind Unit) : Finite (GateCaseState Check tag) := by
    cases tag with
    | leaf => infer_instance
    | and inputs => cases inputs <;> infer_instance
    | or => infer_instance
  let (scratch : List (Fin (replayWorkTapes kw ki ko))) (packed : Bool) :
      Finite ((if packed then EraseFrameState else Unit) ⊕ ClearWorkTapesState scratch) := by
    cases packed
    · exact (inferInstance : Finite (Unit ⊕ ClearWorkTapesState scratch))
    · exact (inferInstance : Finite (EraseFrameState ⊕ ClearWorkTapesState scratch))
  simp only [ite_true]
  change Finite ((_ ⊕ (_ ⊕ Option (Σ tag : GateKind Unit, GateCaseState _ tag))) ⊕ _)
  repeat' first
    | exact inferInstance
    | refine @Finite.instSum _ _ ?_ ?_

open MultiTapeTM in
/-- A buffered deterministic callback can run with arbitrary surrounding tapes and stack.
The space bound includes one visited cell for each unselected tape. -/
private def ReplayBufferedQuery {k : ℕ} {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (input request answer : List Bool) (clock space : ℕ) : Prop :=
  ∀ {m : ℕ} (layout : Fin (k + 1 + 1) ↪ Fin m)
    (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) (stack : List Bool),
    let pre := delimit request
    let cfg := embed layout (InputPrefix.config pre (tm.initCfg (pre ++ input))) tapes heads
    let result := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
      (Function.update (fun _ => []) (Fin.last k) answer) [])
    let query := prefixQuery tm layout (StackSym := Bool)
    ∃ fuel ≤ clock, query.HaltsWithin fuel ⟨cfg, stack⟩ ∧
      (MultiTapeNTM.RunPath.ofDeterministic ((InputPrefix.machine tm).extendTapes layout)
        cfg fuel).space ≤ space + (m - (k + 1 + 1)) ∧
      ∃ trace, query.runBranch ⟨cfg, stack⟩ trace = some ⟨embed layout result tapes heads, stack⟩

open MultiTapeTM in
private theorem ReplayBufferedQuery.headBound {d m : ℕ} {Q : Type}
    {tm : MultiTapeTM (d + 1) Bool Q} {req ans : List Bool} {clock space : ℕ}
    (hquery : ReplayBufferedQuery tm input req ans clock space)
    (layout : Fin (d + 1 + 1) ↪ Fin m) (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ)
    (stack : List Bool) {r : ℕ} (hheads : ∀ i, |heads i| ≤ (r : ℤ)) :
    let pre := delimit req
    let cfg := embed layout (InputPrefix.config pre (tm.initCfg (pre ++ input))) tapes heads
    let result := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
      (Function.update (fun _ => []) (Fin.last d) ans) [])
    ∃ trace, trace.length ≤ clock ∧
      (prefixQuery tm layout).runBranch ⟨cfg, stack⟩ trace =
        some ⟨embed layout result tapes heads, stack⟩ ∧
      ∀ choices out, (prefixQuery tm layout).runBranch ⟨cfg, stack⟩ choices = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (max 1 r + (space + (m - (d + 1 + 1))) : ℕ) := by
  obtain ⟨fuel, hfuel, hclock, hspace, trace, hrun⟩ := hquery layout tapes heads stack
  have hinit := prefixQuery_initial_abs_workTapePos_le (input := input) tm (delimit req)
    (delimit_ne_nil req) layout tapes heads hheads
  exact ⟨trace, (hclock.length_le hrun).trans hfuel, hrun, fun _ _ hj i =>
    prefixQuery_abs_workTapePos_le_of_space tm layout hclock hspace hj i (hinit i)⟩

private def replayQueryBudget {R A : Type} (encR : R ↪ List Bool) (encA : A ↪ List Bool)
    (p : R × A) : ℕ :=
  (encR p.1).length + ((encA p.2).length.log2 + 1)

open MultiTapeTM.ComputableInSpaceWithOutput in
private theorem replayQueryBudget_covers {R A : Type}
    (encR : R ↪ List Bool) (encA : A ↪ List Bool) :
    CoversContext encR encA (replayQueryBudget encR encA) :=
  .of_le fun p => Nat.add_le_add_left (Nat.le_succ _) (encR p.1).length

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput in
private theorem exists_replayBufferedQuery_of_inSpace {Register Input Answer : Type}
    {encR : Register ↪ List Bool} {encI : Input ↪ List Bool} {encA : Answer ↪ List Bool}
    {f : Register × Input → Answer} (live : Register × Input → Prop) (s : ℕ)
    (h : ComputableInSpaceWithOutput f (encProd encR encI) encA (replayQueryBudget encR encI))
    (hctx : CoversContext encR encI (replayQueryBudget encR encI))
    (hlive : ∀ p, live p → (encR p.1).length ≤ s * ((encI p.2).length.log2 + 1)) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (k + 1) Bool Q) (C d W : ℕ),
      ∀ p, live p → ReplayBufferedQuery tm (encI p.2) (encR p.1) (encA (f p))
        (C * ((encI p.2).length + 1) ^ d) (W * (Nat.log2 (encI p.2).length + 1)) := by
  have hbudget (p : Register × Input) (hp : live p) :
      replayQueryBudget encR encI p ≤ (s + 1) * ((encI p.2).length.log2 + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (hlive p hp) _
  obtain ⟨k, Q, hQ, tm, C, d, W, hrun⟩ :=
    exists_prefixQuery_of_inSpace live (s + 1) h hctx hbudget
  refine ⟨k, Q, hQ, tm, C, d, W, fun p hp _ layout tapes heads stack => ?_⟩
  obtain ⟨t, ht, h⟩ := hrun p hp
  obtain ⟨hs, hresult⟩ := h layout tapes heads
  obtain ⟨hc, ⟨trace, ⟨_, hr⟩, _⟩⟩ := hresult stack
  exact ⟨2 * t, ht, hc, hs, trace, hr⟩

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput in
/-- Lift an in-space query using compiler parameters on the read-only input directly to a
buffered deterministic query machine with polynomial clock and logarithmic workspace. -/
private theorem exists_replayBufferedQuery_of_budget {R A B : Type}
    (encR : R ↪ List Bool) (encA : A ↪ List Bool) (encB : B ↪ List Bool) (s t : A → ℕ)
    (hs : ComputableInSpaceWithOutput s encA encNat (fun a => (encA a).length.log2 + 1))
    (ht : ComputableInSpaceWithOutput t encA encNat (fun a => (encA a).length.log2 + 1))
    (hradius : s ≼ fun a => (encA a).length.log2 + 1)
    {f : R × A → B} (widthFactor : ℕ)
    (hf : let budget := replayQueryBudget encR encA
      CoversContext encR encA budget →
      ComputableInSpaceWithOutput (fun p => s p.2) (encProd encR encA) encNat budget →
      (fun p : R × A => s p.2) ≼ budget →
      ComputableInSpaceWithOutput (fun p => t p.2) (encProd encR encA) encNat budget →
      ComputableInSpaceWithOutput f (encProd encR encA) encB budget) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (k + 1) Bool Q) (B d W : ℕ),
      ∀ r a, (encR r).length ≤ widthFactor * ((encA a).length.log2 + 1) →
        ReplayBufferedQuery tm (encA a) (encR r) (encB (f (r, a)))
          (B * ((encA a).length + 1) ^ d) (W * ((encA a).length.log2 + 1)) := by
  let budget := replayQueryBudget encR encA
  have hlog : (fun p : R × A => (encA p.2).length.log2 + 1) ≼ budget :=
    .of_le fun _ => Nat.le_add_left _ _
  have hctx : CoversContext encR encA budget := replayQueryBudget_covers encR encA
  obtain ⟨r, hr⟩ := hradius
  obtain ⟨k, Q, hQ, tm, B, d, W, hRun⟩ := exists_replayBufferedQuery_of_inSpace
    (fun p : R × A => (encR p.1).length ≤ widthFactor * ((encA p.2).length.log2 + 1))
    widthFactor (hf hctx (budget_ofInput hs hctx hlog) (.trans ⟨r, fun p => hr p.2⟩ hlog)
      (budget_ofInput ht hctx hlog)) hctx (fun _ hp => hp)
  exact ⟨k, Q, hQ, tm, B, d, W, fun reg a hreq => hRun (reg, a) hreq⟩

/-- Width of the seed and total-weight register for a compiled replay. -/
def replayWeightWordWidth (count potential : ℕ) : ℕ :=
  2 * Cslib.Code.JustesenFamily.codeLength count 0 + 1 + potential.size

open MultiTapeTM in
private theorem length_encReplayWeightState_le {count total potential : ℕ}
    (seed : Fin (Cslib.Code.JustesenFamily.codeLength count 0) → Bool) (h : total ≤ potential) :
    (encReplayWeightState ⟨List.ofFn seed, total⟩).length ≤
      replayWeightWordWidth count potential := by
  change (delimit (List.ofFn seed) ++ encNat total).length ≤ _
  simpa only [List.length_append, length_delimit, List.length_ofFn, encNat_apply,
    ← Nat.size_eq_bits_len, replayWeightWordWidth] using
    Nat.add_le_add_left (Nat.size_le_size h)
      (2 * Cslib.Code.JustesenFamily.codeLength count 0 + 1)

open MultiTapeTM in
private def replayWeightPreparationSteps (gate old : List Bool) : ℕ :=
  6 * gate.length + 15 + ((delimit gate).length + 1 + ((delimit gate).length + 2)) +
    (6 * (encProd encBits encBits (gate, old)).length + 15)

private def replayWeightInstallationSteps (gate old next : List Bool) : ℕ :=
  (2 * gate.length + 1) + ((0 + 2 + 3 * (old.length + 1) + 1) + (3 * next.length + 10))

open MultiTapeTM in
private def replayWeightHeadBound (gate old next : List Bool) (querySpace : ℕ) : ℕ :=
  max (1 + replayWeightPreparationSteps gate old) (max 1 (delimit gate).length + querySpace) +
    replayWeightInstallationSteps gate old next

open MultiTapeTM in
private def replayInspectionHeadBound (gate : List Bool) (kind : GateKind (List Bool))
    (radius querySpace : ℕ) : ℕ :=
  max (radius + (6 * gate.length + 15)) (max 1 radius + querySpace) +
    (30 * (encGateKind encBits kind).length + 80)

open MultiTapeTM in
/-- A normalized query reply stores its prefix at cell one and its answer at cell zero.
Scratch tapes outside the query retain their previous bounds. -/
private theorem replayScratchWithin_queryReply {m d : ℕ} {Q : Type}
    (layout : ReplayVisitLayout m) (query : Fin (d + 1 + 1) ↪ Fin m)
    (hp : layout.origin (query (Fin.last (d + 1))) = 1)
    (hw : ∀ j : Fin (d + 1), layout.origin (query j.castSucc) = 0)
    (pre answer : List Bool) (hne : pre ≠ [])
    (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) (width : ℕ)
    (hpre : pre.length ≤ width) (hanswer : answer.length ≤ width)
    (hbase : ∀ i ∈ layout.scratch, i ∉ Set.range query →
      ReplayScratchWord (tapes i) (heads i) (layout.origin i) width) :
    let words := Function.update (fun _ => []) (Fin.last d) answer
    let reply := embed query (InputPrefix.config pre
      (wordsCfg (pre ++ input) (none : Option Q) words [])) tapes heads
    ReplayScratchWithin layout reply width := by
  intro words reply i hi
  by_cases hq : i ∈ Set.range query
  case neg => simpa [reply, hq] using hbase i hi hq
  obtain ⟨j, rfl⟩ := hq
  simp only [reply, words, embed_workTapes_embed, embed_workTapePos_embed,
    InputPrefix.config_wordsCfg pre hne]
  cases j using Fin.lastCases with
  | last =>
    rw [hp]
    change ReplayScratchWord (Fin.lastCases (fun z => tapeOfList pre (z - 1)) _
      (Fin.last (d + 1))) (Fin.lastCases (motive := fun _ => ℤ) 1 _
        (Fin.last (d + 1))) 1 width
    rw [Fin.lastCases_last, Fin.lastCases_last]
    exact replayScratchWord_atOrigin pre hpre
  | cast j =>
    rw [hw j]
    change ReplayScratchWord (Fin.lastCases (fun z => tapeOfList pre (z - 1))
      (fun i => tapeOfList (Function.update (fun _ => []) (Fin.last d) answer i)) j.castSucc)
      (Fin.lastCases (motive := fun _ => ℤ) 1 (fun _ => 0) j.castSucc) 0 width
    rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    by_cases hj : j = Fin.last d
    · rw [hj, Function.update_self]
      simpa only [sub_zero] using replayScratchWord_atOrigin (origin := 0) answer hanswer
    · rw [Function.update_of_ne hj, tapeOfList_nil]
      exact replayScratchWord_blank 0 width

open MultiTapeTM in
/-- When a configuration already holds the four raw register words and head positions of a packed
query, embedding that 4-tape view agrees with the full configuration up to control state. -/
private theorem embed_packedRaw_eq_withState {S : Type} (e : Fin 4 ↪ Fin k)
    (cfg : Cfg k Bool S input) (first second : List Bool)
    (hin : cfg.inputPos = 0) (hout : cfg.output = [])
    (h0 : cfg.workTapes (e 0) = (fun _ => none) ∧ cfg.workTapePos (e 0) = 1)
    (h1 : cfg.workTapes (e 1) = tapeOfList first ∧ cfg.workTapePos (e 1) = 0)
    (h2 : cfg.workTapes (e 2) = (fun _ => none) ∧ cfg.workTapePos (e 2) = 0)
    (h3 : cfg.workTapes (e 3) = tapeOfList second ∧ cfg.workTapePos (e 3) = 0) :
    embed e (FreezeInput.atPos (input := input) 0
      (tapesCfg [] ![[], first, [], second] ![1, 0, 0, 0] ![1, 0, 0, 0] []))
      cfg.workTapes cfg.workTapePos = cfg.withState (none : Option Unit) := by
  rw [embed_eq_of_forall_embed]
  · exact Cfg.ext rfl hin.symm rfl rfl hout.symm
  · intro j
    fin_cases j <;> simp [FreezeInput.atPos, tapesCfg, h0.1, h1.1, h2.1, h3.1]
  · intro j
    fin_cases j <;> simp [FreezeInput.atPos, tapesCfg, h0.2, h1.2, h2.2, h3.2]

open MultiTapeTM in
/-- A packed prefix query reply keeps every scratch tape of `layout` within width `cap`, provided
the query's prefix and answer fit in `cap` and untouched scratch tapes already fit in `cap`. -/
private theorem replayScratchWithin_packedQueryReply {d m : ℕ} {Q : Type}
    (layout : ReplayVisitLayout m) (query : Fin (d + 1 + 1) ↪ Fin m)
    (registers : Fin 4 ↪ Fin m) (hshared : registers 0 = query (Fin.last (d + 1)))
    (hpreOrigin : layout.origin (query (Fin.last (d + 1))) = 1)
    (hqueryOrigin : ∀ j : Fin (d + 1), layout.origin (query j.castSucc) = 0)
    (hreg1 : registers 1 ∉ layout.scratch) (hreg3 : registers 3 ∉ layout.scratch)
    (hreg2Origin : layout.origin (registers 2) = 0)
    (first second pre answer : List Bool) (hne : pre ≠ [])
    (baseTapes : Fin m → ℤ → Option Bool) (baseHeads : Fin m → ℤ) (cap : ℕ)
    (hpre : pre.length ≤ cap) (hanswer : answer.length ≤ cap)
    (hbase : ∀ i ∈ layout.scratch, i ∉ Set.range registers → i ∉ Set.range query →
      ReplayScratchWord (baseTapes i) (baseHeads i) (layout.origin i) cap) :
    let packed := packedPrefixQueryReady (input := input) registers first second baseTapes baseHeads
    let words := Function.update (fun _ => []) (Fin.last d) answer
    let reply := embed query (InputPrefix.config pre
      (wordsCfg (pre ++ input) (none : Option Q) words [])) packed.workTapes packed.workTapePos
    ReplayScratchWithin layout reply cap := by
  intro packed words reply
  apply replayScratchWithin_queryReply layout query hpreOrigin hqueryOrigin pre answer hne
    packed.workTapes packed.workTapePos cap hpre hanswer
  intro i hi hq
  by_cases hr : i ∈ Set.range registers
  · obtain ⟨j, rfl⟩ := hr
    have hj : j = 2 := by
      fin_cases j
      · exact (hq ⟨Fin.last (d + 1), hshared.symm⟩).elim
      · exact (hreg1 hi).elim
      · rfl
      · exact (hreg3 hi).elim
    subst j
    have hp := packedPrefixQueryReady_registers (input := input) registers first second
      baseTapes baseHeads
    rw [hp.2.2.1, hp.2.2.2.1, hreg2Origin, tapeOfList_nil]
    exact replayScratchWord_blank 0 cap
  · obtain ⟨ht, hp⟩ := packedPrefixQueryReady_preserves (input := input) registers first second
      baseTapes baseHeads hr
    rw [ht, hp]
    exact hbase i hi hr hq

open MultiTapeTM in
/-- The weight callback runs directly after popping a marked gate. It updates the live
accumulator, preserves the other retained registers, and leaves the inspection workspace
untouched. Its bound charges the stored query's visited cells and the short tape sweeps. -/
private theorem compiledReplayVisit_weight_part {kw ki ko count : ℕ} {Q : Type}
    (tm : MultiTapeTM (kw + 1) Bool Q) (g : Fin count) (pending : List (Fin count))
    (old next : ReplayWeightState) (clock space : ℕ)
    (hquery : ReplayBufferedQuery tm input
      (encProd encBits encBits (finWord g, encReplayWeightState old))
      (encReplayWeightState next) clock space)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (hstate : cfg.tapes.state = some ()) :
    let layout := compiledReplayLayout kw ki ko
    let query := replayWeightQuery kw ki ko
    let registers := replayWeightInput kw ki ko
    let weight := advanceNativeReplayWeight tm query registers (replayWeightOutput kw ki ko)
    let pop := popGateRegister layout.gate.frame
    let start := Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg
    let gate := finWord g
    let oldWord := encReplayWeightState old
    let newWord := encReplayWeightState next
    let pack := replayWeightPreparationSteps gate oldWord
    let store := replayWeightInstallationSteps gate oldWord newWord
    let scratchWidth := (delimit (encProd encBits encBits (gate, oldWord))).length + newWord.length
    let popClock := 2 * count.size + 3
    let radius := replayWeightHeadBound gate oldWord newWord
      (space + (replayWorkTapes kw ki ko - (kw + 1 + 1)))
    pop.HaltsWithin popClock start ∧
      ∃ popTrace popped weightTrace after, pop.runBranch start popTrace = some popped ∧
        popped.Halted ∧
        weight.HaltsWithin (pack + clock + store) (Sequential.start weight popped) ∧
        weight.runBranch (Sequential.start weight popped) weightTrace = some after ∧ after.Halted ∧
        (∀ trace out, weight.runBranch (Sequential.start weight popped) trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) ∧
        ReplayLiveRegisters layout after pending next ∧
        ReplayScratchWithin layout after.tapes scratchWidth ∧
        after.tapes.workTapes layout.gate.frame = tapeOfList (finWord g) ∧
        ∀ i, i ∉ Set.range registers → i ∉ Set.range query →
          after.tapes.workTapes i = cfg.tapes.workTapes i ∧
          after.tapes.workTapePos i = cfg.tapes.workTapePos i := by
  intro layout query registers weight pop start gate oldWord newWord pack store scratchWidth
    popClock radius
  let copy := replayWeightOutput kw ki ko
  obtain ⟨marks, hmarks, hframe⟩ := ready.frame_word
  obtain ⟨hpopClock, ⟨popTrace, hpop, _⟩⟩ := popGateRegister_runBranch layout.gate.frame cfg
    g pending marks hmarks hstate ready.stack_eq hframe ready.frame_pos
  let popped : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool (Unit ⊕ RewindWorkState) input :=
    ⟨{ cfg.tapes.withState none with
        workTapes := Function.update cfg.tapes.workTapes layout.gate.frame (tapeOfList gate) },
      pendingGateBits pending⟩
  let tapes := popped.tapes.workTapes
  let heads := popped.tapes.workTapePos
  have hheads : ∀ i, |heads i| ≤ (1 : ℤ) :=
    fun i => compiledReplayLayout_ready_head_bound (c := cfg) ready i
  have hretained (i) (hi : i ≠ layout.gate.frame) : tapes i = cfg.tapes.workTapes i :=
    Function.update_of_ne hi (tapeOfList gate) cfg.tapes.workTapes
  have hbackground (i : Fin (kw + 1)) :
      tapes (query i.castSucc) = (fun _ => none) ∧ heads (query i.castSucc) = 0 := by
    obtain ⟨hm, hz⟩ := (compiledReplayLayout_query_scratch kw ki ko).1 i
    have hne : query i.castSucc ≠ layout.gate.frame :=
      fun he => layout.scratch_separate _ List.mem_cons_self (he ▸ hm)
    exact ⟨(hretained _ hne).trans (ready.scratch_blank _ hm), (ready.scratch_pos _ hm).trans hz⟩
  have hprefixMem : registers 0 ∈ layout.scratch :=
    (mem_compiledReplayLayout_scratch_iff _).mpr (by
      change 4 ≤ (replayWeightQuery kw ki ko (Fin.last (kw + 1))).val
      rw [replayWeightQuery_val]
      omega)
  have hprefixPos : layout.origin (registers 0) = 1 := by
    change layout.origin (replayWeightQuery kw ki ko (Fin.last (kw + 1))) = 1
    simp [layout, compiledReplayLayout]
  have hscratchMem : registers 2 ∈ layout.scratch :=
    (mem_compiledReplayLayout_scratch_iff _).mpr (by simp [registers, replayWeightInput,
      replayRegister])
  have hscratchPos : layout.origin (registers 2) = 0 :=
    compiledReplayLayout_origin_eq_zero_of_lt _ (by simp [registers, replayWeightInput,
      replayRegister])
  have hraw : embed registers (FreezeInput.atPos (input := input) 0
      (tapesCfg [] ![[], gate, [], oldWord] ![1, 0, 0, 0] ![1, 0, 0, 0] [])) tapes heads =
      popped.tapes.withState (none : Option Unit) :=
    embed_packedRaw_eq_withState registers popped.tapes gate oldWord ready.input_pos
      ready.output_nil
      ⟨(hretained _ (registers.injective.ne (by decide : (0 : Fin 4) ≠ 1))).trans
          (ready.scratch_blank _ hprefixMem),
        (ready.scratch_pos _ hprefixMem).trans hprefixPos⟩
      ⟨by change Function.update cfg.tapes.workTapes layout.gate.frame (tapeOfList gate)
            layout.gate.frame = tapeOfList gate
          exact Function.update_self _ _ _, ready.frame_pos⟩
      ⟨(hretained _ (registers.injective.ne (by decide : (2 : Fin 4) ≠ 1))).trans
          (ready.scratch_blank _ hscratchMem),
        (ready.scratch_pos _ hscratchMem).trans hscratchPos⟩
      ⟨(hretained _ (registers.injective.ne (by decide : (3 : Fin 4) ≠ 1))).trans ready.weight_word,
        ready.weight_pos⟩
  let packed := packedPrefixQueryReady (input := input) registers gate oldWord tapes heads
  obtain ⟨queryTrace, hqueryLen, hrun, hqueryHead⟩ := hquery.headBound query packed.workTapes
    packed.workTapePos popped.stack
    (packedPrefixQueryReady_abs_workTapePos_le (input := input) registers gate oldWord tapes heads
      hheads)
  obtain ⟨hwClock, ⟨weightTrace, ⟨after, hw, hh, hstack, hinput, houtput, htapes, hpos, hg, hp⟩, _⟩,
    hwork⟩ := advanceNativeReplayWeight_runBranch (input := input) tm query registers copy
      rfl (replayWeightQuery_separate kw ki ko) rfl rfl rfl gate oldWord newWord tapes heads
      (fun i => (hbackground i).1) (fun i => (hbackground i).2) popped.stack hrun
  have hwStart :
      Sequential.left (ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (commitReplayWeight copy)))
        ⟨(embed registers (FreezeInput.atPos (input := input) 0
          (tapesCfg [] ![[], gate, [], oldWord] ![1, 0, 0, 0] ![1, 0, 0, 0] []))
          tapes heads).withState (some (packedPrefixQuery tm query registers Bool).q₀),
          popped.stack⟩ = Sequential.start weight popped := by
    rw [hraw]
    simp only [weight, advanceNativeReplayWeight, Sequential.left, Sequential.start, seq_q₀,
      Cfg.withState, Cfg.mapState, Option.elim_some]
  rw [hwStart] at hw hwork hwClock
  have hkeep (i) (hr : i ∉ Set.range registers) (hq : i ∉ Set.range query) :
      after.tapes.workTapes i = cfg.tapes.workTapes i ∧
        after.tapes.workTapePos i = cfg.tapes.workTapePos i := by
    have hnc : i ≠ copy 0 := fun he => hr ⟨3, he.symm⟩
    have hnf : i ≠ layout.gate.frame := fun he => hr ⟨1, he.symm⟩
    have hd := packedPrefixQueryReady_preserves (input := input)
      registers gate oldWord tapes heads hr
    exact ⟨by rw [htapes, Function.update_of_ne hnc, embed_workTapes_of_notMem_range _ _ _ _ hq,
                hd.1, hretained _ hnf],
      by rw [hpos, Function.update_of_ne hnc, embed_workTapePos_of_notMem_range _ _ _ _ hq, hd.2]
         rfl⟩
  have hstatus := hkeep layout.gate.status
    (notMem_range_replayWeightInput (by change 2 ≠ 0; decide) (by change 2 ≠ 3; decide)
      (by change 2 ≠ 4; decide) (by change 2 ≠ _; omega))
    (notMem_range_replayWeightQuery (Or.inl (by change 2 < 12; decide)))
  have hreplyScratch := replayScratchWithin_packedQueryReply (input := input) (Q := Q) layout query
    registers rfl hprefixPos (fun j => ((compiledReplayLayout_query_scratch kw ki ko).1 j).2)
    (layout.scratch_separate _ List.mem_cons_self)
    (layout.scratch_separate _ (by change layout.weight ∈ _; simp))
    hscratchPos gate oldWord (delimit (encProd encBits encBits (gate, oldWord))) newWord
    (delimit_ne_nil _) tapes heads scratchWidth (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    (fun i hi hr _ => by
      have hnf : i ≠ layout.gate.frame := fun he => hr ⟨1, he.symm⟩
      rw [hretained i hnf, ready.scratch_blank i hi,
        show heads i = layout.origin i from ready.scratch_pos i hi]
      exact replayScratchWord_blank (layout.origin i) scratchWidth)
  have hscratch : ReplayScratchWithin layout after.tapes scratchWidth := by
    intro i hi
    have hcopy : i ≠ copy 0 := by
      intro he
      have hw : layout.weight ∈ layout.scratch := by
        change copy 0 ∈ layout.scratch
        rw [← he]
        exact hi
      exact layout.scratch_separate layout.weight (by simp) hw
    rw [htapes, hpos, Function.update_of_ne hcopy, Function.update_of_ne hcopy]
    exact hreplyScratch i hi
  refine ⟨hpopClock, popTrace, popped, weightTrace, after, hpop, rfl,
    hwClock.mono (by dsimp only [pack, store, replayWeightPreparationSteps,
      replayWeightInstallationSteps]; omega),
    hw, hh, fun trace out htr i => by
      have hpos' := hwork (r := 1) hheads (fun js out hj j => by
        simpa only [← max_assoc, max_self] using hqueryHead js out hj j) trace out htr i
      simpa only [radius, replayWeightHeadBound, replayWeightPreparationSteps,
        replayWeightInstallationSteps, Nat.add_assoc] using hpos',
    ⟨hstack, ?_, hinput, houtput, ⟨gate, length_finWord g, hg⟩, hp, ?_, ?_,
      hstatus.2.trans ready.status_pos⟩,
    hscratch, hg, hkeep⟩
  · change after.tapes.workTapes layout.gate.status (after.tapes.workTapePos layout.gate.status) = _
    rw [hstatus.1, hstatus.2]
    exact ready.success
  · change after.tapes.workTapes (copy 0) = tapeOfList newWord
    rw [htapes, Function.update_self]
  · change after.tapes.workTapePos (copy 0) = 0
    rw [hpos, Function.update_self]

open MultiTapeTM in
private def replayGateAnswerScratchWidth (kind : GateKind (List Bool)) : ℕ :=
  1 + (encGateKind encBits kind).length + (gateAnswerWord (.inr true) kind).length +
    (gateAnswerWord (.inr false) kind).length

open MultiTapeTM in
private theorem decodedGateAnswerWords_length_le_scratchWidth (kind : GateKind (List Bool))
    (j : Fin 7) :
    let ws : Fin 7 → List Bool :=
      Function.update (fun _ => []) 5 (encGateKind encBits kind)
    (decodedGateAnswerWords (Function.Embedding.refl (Fin 7)) kind ws j).length ≤
      replayGateAnswerScratchWidth kind := by
  intro ws
  let e := Function.Embedding.refl (Fin 7)
  change (decodedGateAnswerWords e kind ws j).length ≤ _
  by_cases hj : j.val < 5
  · let part : Fin 5 := ⟨j.val, hj⟩
    have he : e (part.castAdd 2) = j := Fin.ext rfl
    rw [← he, decodedGateAnswerWords_destination]
    generalize gateAnswerPartAt part = part'
    cases part' with
    | inl i =>
      have htag : (gateAnswerWord (.inl i) kind).length ≤ 1 := by
        simp only [gateAnswerWord]
        cases (encGateKind encBits kind)[i.val]? <;> simp
      dsimp only [replayGateAnswerScratchWidth]
      omega
    | inr left =>
      cases left <;> dsimp only [replayGateAnswerScratchWidth] <;> omega
  · rw [decodedGateAnswerWords_of_outside e kind ws
      (fun i he => hj (show j.val < 5 from (congrArg Fin.val he).symm ▸ i.isLt))]
    simp only [ws, Function.update_apply]
    split_ifs <;> simp only [List.length_nil, replayGateAnswerScratchWidth] <;> omega

open MultiTapeTM in
/-- The preserved inspection tapes suffice to run the compiled kind query immediately
after the weight update. The decoder installs the tag and child words and leaves the live
accumulator and the other retained registers available to the gate transfer. -/
private theorem compiledReplayVisit_inspection_part {kw ki ko count : ℕ} {Q S : Type}
    (tm : MultiTapeTM (ki + 1) Bool Q) (g : Fin count) (pending : List (Fin count))
    (old next : ReplayWeightState) (kind : GateKind (List Bool)) (clock space radius : ℕ)
    (hquery : ReplayBufferedQuery tm input (finWord g) (encGateKind encBits kind) clock space)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (weighted : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input)
    (live : ReplayLiveRegisters (compiledReplayLayout kw ki ko) weighted pending next)
    (hframe : weighted.tapes.workTapes (compiledReplayLayout kw ki ko).gate.frame =
      tapeOfList (finWord g))
    (hkeep : ∀ i, i ∉ Set.range (replayWeightInput kw ki ko) →
      i ∉ Set.range (replayWeightQuery kw ki ko) →
      weighted.tapes.workTapes i = cfg.tapes.workTapes i ∧
      weighted.tapes.workTapePos i = cfg.tapes.workTapePos i)
    (hheads : ∀ i, |weighted.tapes.workTapePos i| ≤ (radius : ℤ))
    (width : ℕ) (hScratch : ReplayScratchWithin (compiledReplayLayout kw ki ko)
      weighted.tapes width) :
    let layout := compiledReplayLayout kw ki ko
    let query := replayKindQuery kw ki ko
    let framing := replayKindInput kw ki ko
    let decoder := replayKindOutput kw ki ko
    let inspect := inspectGateAnswer tm query framing decoder
    let start := Sequential.start inspect weighted
    let prepare := 6 * (finWord g).length + 15
    let decode := 30 * (encGateKind encBits kind).length + 80
    let scratchWidth := width + (delimit (finWord g)).length + replayGateAnswerScratchWidth kind
    let bound := replayInspectionHeadBound (finWord g) kind radius
      (space + (replayWorkTapes kw ki ko - (ki + 1 + 1)))
    inspect.HaltsWithin (prepare + clock + decode) start ∧
      (∀ trace out, inspect.runBranch start trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (bound : ℤ)) ∧
      ∃ trace out, inspect.runBranch start trace = some out ∧ out.Halted ∧
        gateVisitKind layout.gate out.tapes.inputSymbol out.tapes.workTapeSymbols out.topSym =
          kind.map (fun _ => ()) ∧
        out.tapes.workTapePos layout.gate.left = 0 ∧
        out.tapes.workTapePos layout.gate.right = 0 ∧
        out.tapes.workTapes layout.gate.left = tapeOfList (gateAnswerWord (.inr true) kind) ∧
        out.tapes.workTapes layout.gate.right = tapeOfList (gateAnswerWord (.inr false) kind) ∧
        ReplayLiveRegisters layout out pending next ∧
        ReplayScratchWithin layout out.tapes scratchWidth ∧
        out.tapes.workTapes layout.gate.frame = tapeOfList (finWord g) ∧
        ∀ i, i ∉ Set.range framing → i ∉ Set.range query → i ∉ Set.range decoder →
          out.tapes.workTapes i = weighted.tapes.workTapes i ∧
          out.tapes.workTapePos i = weighted.tapes.workTapePos i := by
  intro layout query framing decoder inspect start prepare decode scratchWidth bound
  let word := finWord g
  let tapes := weighted.tapes.workTapes
  let heads := weighted.tapes.workTapePos
  change tapes layout.gate.frame = tapeOfList word at hframe
  have hclean (i : Fin (replayWorkTapes kw ki ko)) (hi : 5 ≤ i.val)
      (hfar : i.val < 12 ∨ 12 + (kw + 1 + 1) ≤ i.val) :
      tapes i = (fun _ => none) ∧ heads i = layout.origin i := by
    have hm : i ∈ layout.scratch := (mem_compiledReplayLayout_scratch_iff i).mpr (by omega)
    obtain ⟨ht, hp⟩ := hkeep i
      (notMem_range_replayWeightInput (by omega) (by omega) (by omega) (by omega))
      (notMem_range_replayWeightQuery hfar)
    exact ⟨ht.trans (ready.scratch_blank i hm), hp.trans (ready.scratch_pos i hm)⟩
  have hqueryClean (i : Fin (ki + 1)) :
      tapes (query i.castSucc) = (fun _ => none) ∧ heads (query i.castSucc) = 0 := by
    have hc := hclean (query i.castSucc) (by simp [query, replayKindQuery]; omega)
      (Or.inr (by simp [query, replayKindQuery]))
    exact ⟨hc.1, hc.2.trans ((compiledReplayLayout_query_scratch kw ki ko).2.1 i).2⟩
  have hpreOrigin : layout.origin (query (Fin.last (ki + 1))) = 1 := by
    simp [layout, compiledReplayLayout, query]
  have hpreClean : tapes (framing 0) = (fun _ => none) ∧ heads (framing 0) = 1 := by
    change tapes (query (Fin.last (ki + 1))) = _ ∧ heads (query (Fin.last (ki + 1))) = _
    have hc := hclean (query (Fin.last (ki + 1))) (by simp [query, replayKindQuery]; omega)
      (Or.inr (by simp [query, replayKindQuery]))
    exact ⟨hc.1, hc.2.trans hpreOrigin⟩
  have hsweepOrigin : layout.origin (framing 2) = 0 :=
    compiledReplayLayout_origin_eq_zero_of_lt _ (by simp [framing, replayKindInput, replayRegister])
  have hsweepClean : tapes (framing 2) = (fun _ => none) ∧ heads (framing 2) = 0 := by
    have hc := hclean (replayRegister kw ki ko 5) (by simp [replayRegister])
      (Or.inl (by simp [replayRegister]))
    exact ⟨hc.1, hc.2.trans hsweepOrigin⟩
  have hgate : tapes (framing 1) = tapeOfList word ∧ heads (framing 1) = 0 :=
    ⟨hframe, live.frame_pos⟩
  let raw := (wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0]
  have hraw : embed framing raw tapes heads = weighted.tapes.withState raw.state := by
    rw [embed_eq_of_forall_embed]
    · exact Cfg.ext rfl live.input_pos.symm rfl rfl live.output_nil.symm
    · intro i
      fin_cases i <;>
        simp [raw, Cfg.shift, wordsCfgAt, hpreClean.1, hgate.1, hsweepClean.1]
    · intro i
      fin_cases i <;>
        simp [raw, Cfg.shift, wordsCfgAt, hpreClean.2, hgate.2, hsweepClean.2]
  let pre := delimit word
  let prepareCfg := (wordsCfgAt input 0 (some ()) ![pre, word, []] []).shift ![1, 0, 0]
  let prepared := embed framing prepareCfg tapes heads
  -- Preparing the gate word changes only the shared query prefix.
  have hpreparedKeep (i) (hq : i ∉ Set.range query) :
      prepared.workTapes i = tapes i ∧ prepared.workTapePos i = heads i := by
    by_cases hfr : i ∈ Set.range framing
    · obtain ⟨j, rfl⟩ := hfr
      fin_cases j
      · exact (hq ⟨Fin.last (ki + 1), rfl⟩).elim
      · simpa [prepared, prepareCfg, Cfg.shift, wordsCfgAt] using
          And.intro hgate.1.symm hgate.2.symm
      · simpa [prepared, prepareCfg, Cfg.shift, wordsCfgAt] using
          And.intro hsweepClean.1.symm hsweepClean.2.symm
    · simp [prepared, hfr]
  have hprepared (i : Fin (replayWorkTapes kw ki ko)) :
      |prepared.workTapePos i| ≤ (max 1 radius : ℕ) := by
    by_cases hi : i ∈ Set.range framing
    · obtain ⟨j, rfl⟩ := hi
      change |(embed framing prepareCfg tapes heads).workTapePos (framing j)| ≤ _
      rw [embed_workTapePos_embed]
      fin_cases j <;> simp [prepareCfg, Cfg.shift, wordsCfgAt]
    · change |(embed framing prepareCfg tapes heads).workTapePos i| ≤ _
      rw [embed_workTapePos_of_notMem_range _ _ _ _ hi]
      exact (hheads i).trans (Int.ofNat_le.mpr (le_max_right _ _))
  obtain ⟨queryTrace, htraceLen, hrun, hqueryHead⟩ := hquery.headBound query
    prepared.workTapes prepared.workTapePos weighted.stack hprepared
  let source := Function.update (fun _ => []) (Fin.last ki) (encGateKind encBits kind)
  let answer := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q) source [])
  let buffered := embed query answer prepared.workTapes prepared.workTapePos
  have hbufferKeep (i) (hq : i ∉ Set.range query) :
      buffered.workTapes i = tapes i ∧ buffered.workTapePos i = heads i := by
    simpa [buffered, hq] using hpreparedKeep i hq
  have hdecoderProps (i : Fin 7) :
      layout.origin (decoder i) = 0 ∧
        5 ≤ (decoder i).val ∧ ((decoder i).val < 12 ∨ 12 + (kw + 1 + 1) ≤ (decoder i).val) ∧
        (i ≠ 5 → decoder i ∉ Set.range query) := by
    have hval : (7 ≤ (decoder i).val ∧ (decoder i).val < 12) ∨
        (decoder i).val = 12 + (kw + 1 + 1) + (ki + 1 + 1) + ko ∨
        (i = 5 ∧ (decoder i).val = 12 + (kw + 1 + 1) + ki) := by
      fin_cases i <;>
        simp [decoder, replayKindOutput, replayRegister, replayKindQuery, replayOrQuery]
    exact ⟨compiledReplayLayout_origin_eq_zero _ (by omega) (by omega) (by omega),
      by omega, by omega, fun hi => notMem_range_replayKindQuery (by
        rcases hval with _ | _ | ⟨rfl, _⟩ <;> omega)⟩
  have hdecoderClean (i : Fin 7) (hi : i ≠ 5) :
      buffered.workTapes (decoder i) = (fun _ => none) ∧ buffered.workTapePos (decoder i) = 0 := by
    obtain ⟨horig, h5, hfar, hqr⟩ := hdecoderProps i
    obtain ⟨ht, hp⟩ := hbufferKeep (decoder i) (hqr hi)
    obtain ⟨hblank, hpos⟩ := hclean (decoder i) h5 hfar
    exact ⟨ht.trans hblank, hp.trans (hpos.trans horig)⟩
  obtain ⟨hclock, ⟨trace, ⟨out, hout, hhalt, hstack, hinput, hkind, hlp, hrp, hl, hr,
    htapes, hpositions, houtput⟩, _⟩, hwork⟩ :=
    inspectGateAnswer_runBranch (input := input) tm query framing decoder layout.gate rfl
      (replayKindQuery_separate kw ki ko) rfl (replayKindOutput_tagBits kw ki ko) rfl rfl word kind
      tapes heads weighted.stack (fun i => (hqueryClean i).1) (fun i => (hqueryClean i).2)
      hrun (fun i hi => (hdecoderClean i hi).1) fun i => by
        by_cases hi : i = 5
        · subst hi
          exact replayQuery_outputHead (Q := Q) query pre (delimit_ne_nil word) _ _ _
        · exact (hdecoderClean i hi).2
  have hstart : (⟨(embed framing raw tapes heads).withState (some inspect.q₀), weighted.stack⟩ :
      AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool _ input) = start := by
    rw [hraw]
    rfl
  rw [hstart] at hclock hout hwork
  have hpreserve (i) (hqr : i ∉ Set.range query) (hdr : i ∉ Set.range decoder) :
      out.tapes.workTapes i = tapes i ∧ out.tapes.workTapePos i = heads i := by
    rw [htapes, hpositions, embed_workTapes_of_notMem_range _ _ _ _ hdr,
      embed_workTapePos_of_notMem_range _ _ _ _ hdr]
    exact hbufferKeep i hqr
  have hpersist (i : Fin (replayWorkTapes kw ki ko)) (h : i.val < 4) :=
    hpreserve i (notMem_range_replayKindQuery (Or.inl (by omega)))
      (notMem_range_replayKindOutput (Or.inl (by omega)) (by omega) (by omega))
  have hframeData := hpersist layout.gate.frame (by change 0 < 4; decide)
  have hstatus := hpersist layout.gate.status (by change 2 < 4; decide)
  have hweight := hpersist layout.weight (by change 3 < 4; decide)
  have hbufferScratch : ReplayScratchWithin layout buffered scratchWidth := by
    refine replayScratchWithin_queryReply (Q := Q) layout query hpreOrigin
      (fun j => ((compiledReplayLayout_query_scratch kw ki ko).2.1 j).2)
      pre (encGateKind encBits kind) (delimit_ne_nil word) prepared.workTapes prepared.workTapePos
      scratchWidth (by dsimp only [scratchWidth, pre, word]; omega)
      (by dsimp only [scratchWidth, replayGateAnswerScratchWidth]; omega) ?_
    intro j hj hq
    obtain ⟨ht, hp⟩ := hpreparedKeep j hq
    rw [ht, hp]
    exact (hScratch j hj).mono (by dsimp only [scratchWidth]; omega)
  have houtScratch : ReplayScratchWithin layout out.tapes scratchWidth := by
    intro i hi
    by_cases hd : i ∈ Set.range decoder
    · obtain ⟨j, rfl⟩ := hd
      rw [htapes, hpositions, embed_workTapes_embed, embed_workTapePos_embed, (hdecoderProps j).1]
      simpa only [wordsCfgAt, sub_zero] using replayScratchWord_atOrigin (origin := 0) _
        ((decodedGateAnswerWords_length_le_scratchWidth kind j).trans
          (by dsimp only [scratchWidth]; omega))
    rw [htapes, hpositions, embed_workTapes_of_notMem_range _ _ _ _ hd,
      embed_workTapePos_of_notMem_range _ _ _ _ hd]
    exact hbufferScratch i hi
  refine ⟨hclock.mono (by dsimp only [prepare, decode, word]; omega),
    hwork hheads fun _ _ h j => by simpa only [← max_assoc, max_self] using hqueryHead _ _ h j,
    trace, out, hout, hhalt, hkind, hlp, hrp, hl, hr,
    ⟨hstack.trans live.stack_eq, ?_, hinput, houtput,
      ⟨word, length_finWord g, hframeData.1.trans hframe⟩, hframeData.2.trans live.frame_pos,
      hweight.1.trans live.weight_word, hweight.2.trans live.weight_pos,
      hstatus.2.trans live.status_pos⟩,
    houtScratch, hframeData.1.trans hframe, fun i _ => hpreserve i⟩
  change out.tapes.workTapes layout.gate.status (out.tapes.workTapePos layout.gate.status) = _
  rw [hstatus.1, hstatus.2]
  exact live.success

private theorem compiledReplayLayout_guess_separate (kw ki ko : ℕ) :
    let guess := (compiledReplayLayout kw ki ko).gate.guess
    guess ∉ Set.range (replayWeightInput kw ki ko) ∧
      guess ∉ Set.range (replayWeightQuery kw ki ko) ∧
      guess ∉ Set.range (replayKindInput kw ki ko) ∧
      guess ∉ Set.range (replayKindQuery kw ki ko) ∧
      guess ∉ Set.range (replayKindOutput kw ki ko) :=
  ⟨notMem_range_replayWeightInput (by change 1 ≠ 0; decide) (by change 1 ≠ 3; decide)
     (by change 1 ≠ 4; decide) (by change 1 ≠ _; omega),
   notMem_range_replayWeightQuery (Or.inl (by change 1 < 12; decide)),
   notMem_range_replayKindInput (by change 1 ≠ 0; decide) (by change 1 ≠ 5; decide)
     (by change 1 ≠ _; omega),
   notMem_range_replayKindQuery (Or.inl (by change 1 < _; omega)),
   notMem_range_replayKindOutput (Or.inl (by change 1 < 7; decide)) (by change 1 ≠ _; omega)
     (by change 1 ≠ _; omega)⟩

open MultiTapeTM in
/-- The compiled prelude reaches the actual case dispatcher. The selector's occurrence
follows the pop, weight, and inspection traces and precedes every case trace. The resulting
case configuration retains the advanced accumulator and the native pending stack. -/
private theorem compiledReplayVisit_dispatch {kw ki ko count : ℕ} {Qw Qi Qo : Type}
    (weightTM : MultiTapeTM (kw + 1) Bool Qw) (kindTM : MultiTapeTM (ki + 1) Bool Qi)
    (orTM : MultiTapeTM (ko + 1) Bool Qo) (g : Fin count) (pending : List (Fin count))
    (old next : ReplayWeightState) (kind : GateKind (List Bool)) (clockW spaceW clockI spaceI : ℕ)
    (hweight : ReplayBufferedQuery weightTM input
      (encProd encBits encBits (finWord g, encReplayWeightState old))
      (encReplayWeightState next) clockW spaceW)
    (hkind : ReplayBufferedQuery kindTM input (finWord g) (encGateKind encBits kind) clockI spaceI)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (hstate : cfg.tapes.state = some ()) :
    let layout := compiledReplayLayout kw ki ko
    let registersW := replayWeightInput kw ki ko
    let queryW := replayWeightQuery kw ki ko
    let weight := advanceNativeReplayWeight weightTM queryW registersW (replayWeightOutput kw ki ko)
    let framingI := replayKindInput kw ki ko
    let queryI := replayKindQuery kw ki ko
    let decoder := replayKindOutput kw ki ko
    let inspect := inspectGateAnswer kindTM queryI framingI decoder
    let prelude := weight.seq inspect
    let check := packedOrCheck orTM (replayOrQuery kw ki ko) (replayOrInput kw ki ko)
    let tag := kind.map (fun _ => ())
    let cases := gateVisitCase layout.gate check
    let selection := dispatch cases (gateVisitKind layout.gate)
    let visit := gateVisit layout.gate prelude check
    let popStart := Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg
    let visitStart := Sequential.left (prelude.seq selection) popStart
    let gate := finWord g
    let oldWord := encReplayWeightState old
    let newWord := encReplayWeightState next
    let clock := replayWeightPreparationSteps gate oldWord + clockW +
      replayWeightInstallationSteps gate oldWord newWord +
      (6 * gate.length + 15 + clockI + (30 * (encGateKind encBits kind).length + 80))
    let radiusW := replayWeightHeadBound gate oldWord newWord
      (spaceW + (replayWorkTapes kw ki ko - (kw + 1 + 1)))
    let radius := replayInspectionHeadBound gate kind radiusW
      (spaceI + (replayWorkTapes kw ki ko - (ki + 1 + 1)))
    let scratchWidth := (delimit (encProd encBits encBits (gate, oldWord))).length +
      newWord.length +
      (delimit gate).length + replayGateAnswerScratchWidth kind
    let config := (fun {State : Type} (_ : CountingAuxPDA _ Bool Bool State) =>
      AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool State input) prelude
    ∃ (popTrace preTrace : List ℕ) (inspected : config),
      let caseStart := Dispatch.start cases tag inspected
      popTrace.length ≤ 2 * count.size + 3 ∧ preTrace.length ≤ clock ∧
      gateVisitKind layout.gate inspected.tapes.inputSymbol inspected.tapes.workTapeSymbols
        inspected.topSym = tag ∧
      ReplayLiveRegisters layout inspected pending next ∧
      ReplayScratchWithin layout inspected.tapes scratchWidth ∧
      inspected.tapes.workTapes layout.gate.frame = tapeOfList gate ∧
      inspected.tapes.workTapePos layout.gate.left = 0 ∧
      inspected.tapes.workTapePos layout.gate.right = 0 ∧
      inspected.tapes.workTapes layout.gate.left = tapeOfList (gateAnswerWord (.inr true) kind) ∧
      inspected.tapes.workTapes layout.gate.right = tapeOfList (gateAnswerWord (.inr false) kind) ∧
      (∀ i, |inspected.tapes.workTapePos i| ≤ (radius : ℤ)) ∧
      (∃ guess : List Bool, guess.length = count.size ∧
        inspected.tapes.workTapes layout.gate.guess = tapeOfList guess ∧
        inspected.tapes.workTapePos layout.gate.guess = 0) ∧
      (∀ i, i ∉ Set.range registersW → i ∉ Set.range queryW → i ∉ Set.range framingI →
        i ∉ Set.range queryI → i ∉ Set.range decoder →
        inspected.tapes.workTapes i = cfg.tapes.workTapes i ∧
        inspected.tapes.workTapePos i = cfg.tapes.workTapePos i) ∧
      (∀ suffix out, (cases tag).runBranch caseStart suffix = some out →
        visit.runBranch visitStart (popTrace ++ preTrace ++ 0 :: suffix) =
          some (Sequential.right (Sequential.right (Dispatch.embed tag out)))) ∧
      ∀ fuel, let fuel' := popTrace.length + (preTrace.length + (fuel + 1))
        visit.branches fuel' visitStart =
          ((cases tag).branches fuel caseStart).image
            (fun suffix => popTrace ++ preTrace ++ 0 :: suffix) ∧
        ((cases tag).HaltsWithin fuel caseStart → visit.HaltsWithin fuel' visitStart) ∧
        ∀ {r : ℕ}, radius ≤ r →
          (∀ trace out, (cases tag).runBranch caseStart trace = some out →
            ∀ i, |out.tapes.workTapePos i| ≤ (r : ℤ)) →
          ∀ trace out, visit.runBranch visitStart trace = some out →
            ∀ i, |out.tapes.workTapePos i| ≤ (max (1 + popTrace.length) r : ℕ) := by
  intro layout registersW queryW weight framingI queryI decoder inspect prelude check tag
    cases selection visit popStart visitStart gate oldWord newWord clock radiusW radius
      scratchWidth config
  obtain ⟨hpopClock, popTrace, popped, weightTrace, weighted, hpop, hpopped, hweightClock, hw,
    hweighted, hweightPos, hlive, hweightScratch, hframe, hweightKeep⟩ :=
    compiledReplayVisit_weight_part weightTM g pending old next clockW spaceW hweight cfg ready
      hstate
  obtain ⟨hinspectClock, hinspectPos, inspectTrace, final, hi, hf, htag, hlp, hrp, hl, hr,
    hfinalLive, hfinalScratch, hfinalFrame, hinspectKeep⟩ :=
    compiledReplayVisit_inspection_part kindTM g pending old next kind clockI spaceI radiusW
      hkind cfg ready weighted hlive hframe hweightKeep (hweightPos weightTrace weighted hw)
      _ hweightScratch
  have hdPrelude : ∀ c : AuxPDA.Cfg _ Bool Bool _ input, (prelude.actions c).length ≤ 1 :=
    seq_actions_length_le_one weight inspect
      (seq_actions_length_le_one _ _ (packedPrefixQuery_actions_length_le_one weightTM queryW _)
        (ofDeterministic_actions_length_le_one (commitReplayWeight (replayWeightOutput kw ki ko))))
      (seq_actions_length_le_one _ _ (seq_actions_length_le_one _ _
        (ofDeterministic_actions_length_le_one (frameWorkWord.extendTapes framingI))
        (prefixQuery_actions_length_le_one kindTM queryI))
        (ofDeterministic_actions_length_le_one _))
  let inspected := (fun {S : Type} (_ : CountingAuxPDA _ Bool Bool S) =>
    Sequential.right (First := S) final) weight
  have hentry : Sequential.left inspect (Sequential.start weight popped) =
      Sequential.start prelude popped := by
    simp only [prelude, Sequential.left, Sequential.start, seq_q₀, Cfg.withState, Cfg.mapState,
      Option.elim_some]
  have hpre : prelude.runBranch (Sequential.start prelude popped) (weightTrace ++ inspectTrace) =
      some inspected := hentry ▸ Sequential.runBranch_append weight inspect hw hweighted hi
  have hinspected : inspected.Halted := Option.map_eq_none_iff.mpr hf
  have hprePos (trace out) (ht : prelude.runBranch (Sequential.start prelude popped) trace =
      some out) (i) : |out.tapes.workTapePos i| ≤ (radius : ℤ) := by
    suffices hall : ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ) from hall i
    have hle : radiusW ≤ radius := by
      dsimp only [radius, replayInspectionHeadBound]
      omega
    rw [← hentry] at ht
    apply Sequential.runBranch_workTapePos weight inspect (Sequential.start weight popped)
      (P := fun pos => ∀ j, |pos j| ≤ (radius : ℤ))
      (fun js mid hj j => (hweightPos js mid hj j).trans (Int.ofNat_le.mpr hle))
      (fun js mid hj hm suffix target ht => by
        have he := runBranch_unique_of_actions_length_le_one weight
          (seq_actions_length_le_one _ _ (packedPrefixQuery_actions_length_le_one weightTM queryW _)
            (ofDeterministic_actions_length_le_one _)) hj hw hm hweighted
        rw [he, hw, Option.some.injEq] at hj
        subst mid
        exact hinspectPos suffix target ht) ht
  have hkeep (i) (hrw : i ∉ Set.range registersW) (hqw : i ∉ Set.range queryW)
      (hfi : i ∉ Set.range framingI) (hqi : i ∉ Set.range queryI) (hdi : i ∉ Set.range decoder) :
      inspected.tapes.workTapes i = cfg.tapes.workTapes i ∧
        inspected.tapes.workTapePos i = cfg.tapes.workTapePos i :=
    ⟨(hinspectKeep i hfi hqi hdi).1.trans (hweightKeep i hrw hqw).1,
     (hinspectKeep i hfi hqi hdi).2.trans (hweightKeep i hrw hqw).2⟩
  refine ⟨popTrace, weightTrace ++ inspectTrace, inspected, hpopClock.length_le hpop,
    by rw [List.length_append]
       exact Nat.add_le_add (hweightClock.length_le hw) (hinspectClock.length_le hi),
    htag, hfinalLive.withState _, hfinalScratch, hfinalFrame, hlp, hrp, hl, hr, hprePos _ _ hpre,
    ?_, hkeep, fun suffix out hcase => ?_, fun fuel => ?_⟩
  · obtain ⟨hrw, hqw, hfi, hqi, hdi⟩ := compiledReplayLayout_guess_separate kw ki ko
    obtain ⟨hw, hp⟩ := hkeep layout.gate.guess hrw hqw hfi hqi hdi
    obtain ⟨guess, hlen, hword⟩ := ready.guess_word
    exact ⟨guess, hlen, hw.trans hword, hp.trans ready.guess_pos⟩
  · have hselect : selection.runBranch (Sequential.start selection inspected) (0 :: suffix) =
        some (Dispatch.embed (State := GateCaseState _) tag out) := by
      change selection.runBranch (Dispatch.entry (GateCaseState _) inspected) (0 :: suffix) = _
      rw [Dispatch.runBranch_entry, show Dispatch.selected (gateVisitKind layout.gate) inspected =
        tag from htag]
      exact congrArg (Option.map (Dispatch.embed tag)) hcase
    have hp : Sequential.start (prelude.seq selection) popped =
        Sequential.left selection (Sequential.start prelude popped) := by
      simp only [Sequential.start, Sequential.left, seq_q₀, Cfg.withState, Cfg.mapState,
        Option.elim_some]
    rw [List.append_assoc]
    exact Sequential.runBranch_append (popGateRegister layout.gate.frame) _ hpop hpopped
      (hp.symm ▸ Sequential.runBranch_append prelude selection hpre hinspected hselect)
  · obtain ⟨hb, hc, hs⟩ := gateVisit_branches layout.gate prelude check hdPrelude hpop hpopped
      hpre hinspected htag fuel
    exact ⟨hb, hc, fun hle hcase =>
      hs (fun i => compiledReplayLayout_ready_head_bound (c := cfg) ready i)
        (fun trace out ht i => (hprePos trace out ht i).trans (Int.ofNat_le.mpr hle)) hcase⟩

open MultiTapeTM in
/-- On the OR tag, decoding leaves the shared child buffer blank. The other OR tapes still
have their entry values, including the marked guess word and the blank, shifted prefix tape. -/
private theorem compiledReplayVisit_or_entry {kw ki ko count : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (inspected : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input)
    (g : Fin count) (pending : List (Fin count)) (old next : ReplayWeightState)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (live : ReplayLiveRegisters (compiledReplayLayout kw ki ko) inspected pending next)
    (hframe : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.frame =
      tapeOfList (finWord g))
    (hleft : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.left = fun _ => none)
    (hleftPos : inspected.tapes.workTapePos (compiledReplayLayout kw ki ko).gate.left = 0)
    (hkeep : ∀ i, i ∉ Set.range (replayWeightInput kw ki ko) →
      i ∉ Set.range (replayWeightQuery kw ki ko) → i ∉ Set.range (replayKindInput kw ki ko) →
      i ∉ Set.range (replayKindQuery kw ki ko) → i ∉ Set.range (replayKindOutput kw ki ko) →
      inspected.tapes.workTapes i = cfg.tapes.workTapes i ∧
      inspected.tapes.workTapePos i = cfg.tapes.workTapePos i) :
    let query := replayOrQuery kw ki ko
    let registers := replayOrInput kw ki ko
    (∀ i : Fin (ko + 1), inspected.tapes.workTapes (query i.castSucc) = fun _ => none) ∧
    (∀ i : Fin (ko + 1), inspected.tapes.workTapePos (query i.castSucc) = 0) ∧
    ∃ marks : List Bool, marks.length = count.size ∧
      let raw := FreezeInput.atPos (input := input) 0
        (tapesCfg [] ![[], finWord g, [], marks] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
      embed registers raw inspected.tapes.workTapes inspected.tapes.workTapePos =
        inspected.tapes.withState (none : Option Unit) := by
  intro query registers
  let layout := compiledReplayLayout kw ki ko
  let start := 12 + (kw + 1 + 1) + (ki + 1 + 1)
  have hkeepOR (i : Fin (replayWorkTapes kw ki ko))
      (hi : i.val = 1 ∨ i.val = 6 ∨ start ≤ i.val) (hLeft : i ≠ layout.gate.left) :
      inspected.tapes.workTapes i = cfg.tapes.workTapes i ∧
        inspected.tapes.workTapePos i = cfg.tapes.workTapePos i :=
    hkeep i (notMem_range_replayWeightInput (by omega) (by omega) (by omega) (by omega))
      (notMem_range_replayWeightQuery (by omega))
      (notMem_range_replayKindInput (by omega) (by omega) (by omega))
      (notMem_range_replayKindQuery (by omega))
      (notMem_range_replayKindOutput (by omega)
        (fun h => hLeft (Fin.ext (by change i.val = start + ko; omega))) (by omega))
  have hclean (i : Fin (ko + 1)) :
      inspected.tapes.workTapes (query i.castSucc) = (fun _ => none) ∧
      inspected.tapes.workTapePos (query i.castSucc) = 0 := by
    by_cases hi : query i.castSucc = layout.gate.left
    · exact hi ▸ ⟨hleft, hleftPos⟩
    obtain ⟨hm, hz⟩ := (compiledReplayLayout_query_scratch kw ki ko).2.2 i
    obtain ⟨ht, hp⟩ := hkeepOR (query i.castSucc)
      (Or.inr (Or.inr (by rw [replayOrQuery_val]; omega))) hi
    exact ⟨ht.trans (ready.scratch_blank _ hm), hp.trans ((ready.scratch_pos _ hm).trans hz)⟩
  have hPrefixClean : inspected.tapes.workTapes (registers 0) = (fun _ => none) ∧
      inspected.tapes.workTapePos (registers 0) = 1 := by
    let i := query (Fin.last (ko + 1))
    have hm : i ∈ layout.scratch :=
      (mem_compiledReplayLayout_scratch_iff i).mpr (by rw [replayOrQuery_val]; omega)
    obtain ⟨ht, hp⟩ := hkeepOR i (Or.inr (Or.inr (by rw [replayOrQuery_val]; omega)))
      (by fin_index [i, layout, query, compiledReplayLayout, replayOrQuery_val])
    exact ⟨ht.trans (ready.scratch_blank _ hm),
      hp.trans ((ready.scratch_pos _ hm).trans (by
        change layout.origin (replayOrQuery kw ki ko (Fin.last (ko + 1))) = 1
        simp [layout, compiledReplayLayout]))⟩
  have hSweepClean : inspected.tapes.workTapes (registers 2) = (fun _ => none) ∧
      inspected.tapes.workTapePos (registers 2) = 0 := by
    let i := replayRegister kw ki ko 6
    have hm : i ∈ layout.scratch :=
      (mem_compiledReplayLayout_scratch_iff i).mpr (by change 4 ≤ 6; decide)
    obtain ⟨ht, hp⟩ := hkeepOR i (Or.inr (Or.inl rfl))
      (by fin_index [i, layout, compiledReplayLayout, replayRegister_val, replayOrQuery_val])
    exact ⟨ht.trans (ready.scratch_blank _ hm),
      hp.trans ((ready.scratch_pos _ hm).trans
        (compiledReplayLayout_origin_eq_zero_of_lt i (by change 6 < 12; decide)))⟩
  obtain ⟨marks, hmarks, hguess⟩ := ready.guess_word
  obtain ⟨ht, hp⟩ := hkeepOR layout.gate.guess (Or.inl rfl)
    (by fin_index [layout, compiledReplayLayout, replayRegister_val, replayOrQuery_val])
  exact ⟨fun i => (hclean i).1, fun i => (hclean i).2, marks, hmarks,
    embed_packedRaw_eq_withState registers inspected.tapes (finWord g) marks
      live.input_pos live.output_nil hPrefixClean ⟨hframe, live.frame_pos⟩
      hSweepClean ⟨ht.trans hguess, hp.trans ready.guess_pos⟩⟩

/-- The OR prefix has length `6 * count.size + 3`, and its child answer has at most
`count.size + 1` bits. The incoming bound covers the other scratch tapes. -/
private def replayOrScratchWidth (count width : ℕ) : ℕ :=
  width + (6 * count.size + 3) + (count.size + 1)

open MultiTapeTM in
/-- Every completed OR branch leaves its scratch tapes within `replayOrScratchWidth` and keeps
the OR tag, allowing the reset sweep to restore readiness on successful branches. -/
private theorem compiledReplayVisit_or_reset {kw ki ko count : ℕ} {Q S T : Type}
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (g : Fin count) (guess : List Bool) (hguess : guess.length = count.size)
    (inspected : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input)
    (out : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool T input)
    (width : ℕ) (pending : List (Fin count)) (next : ReplayWeightState)
    (live : ReplayLiveRegisters (compiledReplayLayout kw ki ko) inspected pending next)
    (hScratch : ReplayScratchWithin (compiledReplayLayout kw ki ko) inspected.tapes width)
    (tagged : gateVisitKind (compiledReplayLayout kw ki ko).gate inspected.tapes.inputSymbol
      inspected.tapes.workTapeSymbols inspected.topSym = .or) :
    let layout := compiledReplayLayout kw ki ko
    let query := replayOrQuery kw ki ko
    let registers := replayOrInput kw ki ko
    let child := C.replayOrChild g guess
    let packed := packedPrefixQueryReady (input := input) registers (finWord g) guess
      inspected.tapes.workTapes inspected.tapes.workTapePos
    let pre := delimit (encProd encBits encBits (finWord g, guess))
    let answer := encSilentOption encBits (C.replayOrFrame g guess)
    let work := Function.update (fun _ => []) (Fin.last ko) answer
    let reply := embed query (InputPrefix.config pre
      (wordsCfg (pre ++ input) (none : Option Q) work [])) packed.workTapes packed.workTapePos
    out.tapes.workTapePos = (if child.isSome then Function.update reply.workTapePos layout.gate.left
        (count.size + 1 : ℕ) else reply.workTapePos) →
    (∀ i, i ≠ layout.gate.status → out.tapes.workTapes i = reply.workTapes i) →
    out.stack = pendingGateBits (child.toList ++ pending) →
    out.tapes.workTapeSymbols layout.gate.status = some child.isSome →
    out.tapes.inputPos = 0 → out.tapes.output = [] →
    let reset := replayVisitReset layout
    let resetClock := 2 * count.size + 1 +
      (layout.scratch.length * (4 * replayOrScratchWidth count width + 5) + 2)
    reset.HaltsWithin resetClock (Sequential.start reset out) ∧
      (∀ trace cleaned, reset.runBranch (Sequential.start reset out) trace = some cleaned →
        cleaned.Halted → cleaned.tapes.workTapeSymbols layout.gate.status = some child.isSome) ∧
      (child.isSome = true → ∃ trace cleaned,
        reset.runBranch (Sequential.start reset out) trace = some cleaned ∧ cleaned.Halted ∧
        ReplayVisitReady layout cleaned (child.toList ++ pending) next) := by
  intro layout query registers child packed pre answer work reply hpositions hwords
    hstack hflag hin hout reset resetClock
  let cap := replayOrScratchWidth count width
  have hposKeep (i) (hi : i ≠ layout.gate.left) :
      out.tapes.workTapePos i = reply.workTapePos i := by
    rw [hpositions]
    split_ifs <;> simp [Function.update_of_ne hi]
  have hleft : layout.gate.left = query (Fin.last ko).castSucc := rfl
  have hpre : pre.length ≤ cap := by
    dsimp only [pre, cap, replayOrScratchWidth]
    enc_len [length_finWord g, hguess]
  have hanswer : answer.length = if child.isSome then count.size + 1 else 0 := by
    cases h : child <;>
      simp [answer, replayOrFrame, show C.replayOrChild g guess = _ from h, hguess]
  have ha : answer.length ≤ cap := by
    rw [hanswer]
    dsimp only [cap, replayOrScratchWidth]
    split <;> omega
  have hpack := packedPrefixQueryReady_registers (input := input)
    registers (finWord g) guess inspected.tapes.workTapes inspected.tapes.workTapePos
  have hreplyScratch : ReplayScratchWithin layout reply cap :=
    replayScratchWithin_packedQueryReply (input := input) (Q := Q) layout query registers rfl
      (by simp [layout, compiledReplayLayout, query])
      (fun j => ((compiledReplayLayout_query_scratch kw ki ko).2.2 j).2)
      (layout.scratch_separate _ List.mem_cons_self)
      (layout.scratch_separate _ (by change layout.gate.guess ∈ _; simp))
      (compiledReplayLayout_origin_eq_zero_of_lt _ (by simp [registers, replayOrInput,
        replayRegister]))
      (finWord g) guess pre answer (delimit_ne_nil _) inspected.tapes.workTapes
      inspected.tapes.workTapePos cap hpre ha
      (fun i hi _ _ => (hScratch i hi).mono (by dsimp only [cap, replayOrScratchWidth]; omega))
  have hscratch : ReplayScratchWithin layout out.tapes cap := by
    intro i hi
    have hst : i ≠ layout.gate.status := fun he => layout.scratch_separate _ (by simp) (he ▸ hi)
    by_cases he : i = layout.gate.left
    · subst i
      have houtPos : out.tapes.workTapePos layout.gate.left = (answer.length : ℤ) := by
        rw [hpositions, hanswer]
        split_ifs
        · exact Function.update_self _ _ _
        · exact replayQuery_outputHead (Q := Q) query pre (delimit_ne_nil _) _ _ _
      rw [hwords _ hst, houtPos, hleft,
        replayQuery_outputWord (Q := Q) query pre answer (delimit_ne_nil _) _ _,
        ((compiledReplayLayout_query_scratch kw ki ko).2.2 (Fin.last ko)).2]
      exact ⟨answer, answer.length, ha, le_rfl, by simp, by simp⟩
    · rw [hwords i hst, hposKeep i he]
      exact hreplyScratch i hi
  have houtPack (i : Fin (replayWorkTapes kw ki ko)) (hi : i.val < 12) :
      (i ≠ layout.gate.status → out.tapes.workTapes i = packed.workTapes i) ∧
        out.tapes.workTapePos i = packed.workTapePos i := by
    have hq : i ∉ Set.range query := by
      rintro ⟨j, hj⟩
      fin_index [query, replayOrQuery_val]
    exact ⟨fun hs => (hwords i hs).trans (embed_workTapes_of_notMem_range _ _ _ _ hq),
      (hposKeep i fun h => hq ⟨_, hleft.symm.trans h.symm⟩).trans
        (embed_workTapePos_of_notMem_range _ _ _ _ hq)⟩
  have hretained (i : Fin (replayWorkTapes kw ki ko))
      (hi : i.val = 2 ∨ i.val = 3 ∨ (7 ≤ i.val ∧ i.val < 10)) :
      (i ≠ layout.gate.status → out.tapes.workTapes i = inspected.tapes.workTapes i) ∧
        out.tapes.workTapePos i = inspected.tapes.workTapePos i := by
    have hp := packedPrefixQueryReady_preserves (input := input) registers (finWord g) guess
      inspected.tapes.workTapes inspected.tapes.workTapePos
      (notMem_range_replayOrInput (i := i) (by omega) (by omega) (by omega) (by omega))
    obtain ⟨ht, hpos⟩ := houtPack i (by omega)
    exact ⟨fun hs => (ht hs).trans hp.1, hpos.trans hp.2⟩
  have hmode : Dispatch.selected (replayVisitWasOr layout) out = true := by
    have htag := (gateVisitKind_congr layout.gate fun i => by
      have hval : (layout.gate.tagBits i).val = 7 + i.val := rfl
      obtain ⟨ht, hp⟩ := hretained (layout.gate.tagBits i) (Or.inr (Or.inr (by omega)))
      change out.tapes.workTapes (layout.gate.tagBits i) (out.tapes.workTapePos _) = _
      rw [ht (replayTag_ne_status i), hp]
      rfl).trans tagged
    change (match gateVisitKind layout.gate out.tapes.inputSymbol out.tapes.workTapeSymbols
        out.topSym with | .or => true | _ => false) = true
    rw [htag]
  have hgP := houtPack layout.gate.guess (by change 1 < 12; decide)
  obtain ⟨hreset, hstatus, hready⟩ := replayVisitReset_of_scratchWithin layout out
    (some (finWord g)) hmode guess hguess
    ((hgP.1 (by fin_index [layout, compiledReplayLayout, replayRegister_val])).trans hpack.1)
    (hgP.2.trans hpack.2.1) cap hscratch
  refine ⟨hreset.mono (by
      change 2 * (finWord g).length + 1 + (layout.scratch.length * (4 * cap + 5) + 2) ≤ _
      rw [length_finWord]),
    fun trace cleaned hr hh => (hstatus trace cleaned hr hh).trans hflag, fun hs => ?_⟩
  apply hready (child.toList ++ pending) next
  have hfP := houtPack layout.gate.frame (by change 0 < 12; decide)
  obtain ⟨hwt, hwp⟩ := hretained layout.weight (Or.inr (Or.inl rfl))
  exact ⟨hstack, hflag.trans (congrArg some hs), hin, hout,
    ⟨finWord g, length_finWord g,
      (hfP.1 (by fin_index [layout, compiledReplayLayout, replayRegister_val])).trans
        hpack.2.2.2.2.1⟩,
    hfP.2.trans hpack.2.2.2.2.2,
    (hwt (by fin_index [layout, compiledReplayLayout, replayRegister_val])).trans live.weight_word,
    hwp.trans live.weight_pos,
    (hretained layout.gate.status (Or.inl rfl)).2.trans live.status_pos⟩

open MultiTapeTM MultiTapeCTM.GuessMachine in
/-- The compiled OR case runs from the configuration built by the dispatcher. Successful
occurrence traces correspond to actual children, while every rejected trace has a checked
guess and leaves the data needed by the scratch reset. -/
private theorem compiledReplayVisit_or_case {kw ki ko count : ℕ} {Q S : Type}
    (tm : MultiTapeTM (ko + 1) Bool Q)
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (g : Fin count) (pending : List (Fin count)) (old next : ReplayWeightState)
    (clock space radius : ℕ)
    (hquery : ∀ guess : List Bool, guess.length = count.size →
      ReplayBufferedQuery tm input (encProd encBits encBits (finWord g, guess))
        (encSilentOption encBits (C.replayOrFrame g guess)) clock space)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (inspected : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (live : ReplayLiveRegisters (compiledReplayLayout kw ki ko) inspected pending next)
    (hframe : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.frame =
      tapeOfList (finWord g))
    (hleft : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.left = fun _ => none)
    (hleftPos : inspected.tapes.workTapePos (compiledReplayLayout kw ki ko).gate.left = 0)
    (hkeep : ∀ i, i ∉ Set.range (replayWeightInput kw ki ko) →
      i ∉ Set.range (replayWeightQuery kw ki ko) → i ∉ Set.range (replayKindInput kw ki ko) →
      i ∉ Set.range (replayKindQuery kw ki ko) → i ∉ Set.range (replayKindOutput kw ki ko) →
      inspected.tapes.workTapes i = cfg.tapes.workTapes i ∧
      inspected.tapes.workTapePos i = cfg.tapes.workTapePos i)
    (hheads : ∀ i, |inspected.tapes.workTapePos i| ≤ (radius : ℤ))
    (width : ℕ) (hScratch : ReplayScratchWithin (compiledReplayLayout kw ki ko)
      inspected.tapes width)
    (tagged : gateVisitKind (compiledReplayLayout kw ki ko).gate inspected.tapes.inputSymbol
      inspected.tapes.workTapeSymbols inspected.topSym = .or) :
    let layout := compiledReplayLayout kw ki ko
    let tapes := layout.gate
    let query := replayOrQuery kw ki ko
    let registers := replayOrInput kw ki ko
    let check := packedOrCheck tm query registers
    let machine := gateVisitCase tapes check .or
    let entry := Dispatch.start (gateVisitCase tapes check) .or inspected
    let fuel := 31 * count.size + 47 + clock
    let queryRadius := max 1 (max radius (delimit (finWord g)).length) +
      (space + (replayWorkTapes kw ki ko - (ko + 1 + 1)))
    let bound := max (radius + (28 * count.size + 41)) queryRadius + (count.size + 3)
    let reset := replayVisitReset layout
    let resetClock := 2 * count.size + 1 +
      (layout.scratch.length * (4 * replayOrScratchWidth count width + 5) + 2)
    machine.HaltsWithin fuel entry ∧
      (∀ indices out, machine.runBranch entry indices = some out → out.Halted →
        ∃ guess,
          let child := C.replayOrChild g guess
          out.stack = pendingGateBits (child.toList ++ pending) ∧
          out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
          reset.HaltsWithin resetClock (Sequential.start reset out) ∧
          (∀ trace cleaned, reset.runBranch (Sequential.start reset out) trace = some cleaned →
            cleaned.Halted → cleaned.tapes.workTapeSymbols tapes.status = some child.isSome) ∧
          (child.isSome = true → ∃ trace cleaned,
            reset.runBranch (Sequential.start reset out) trace = some cleaned ∧ cleaned.Halted ∧
            ReplayVisitReady layout cleaned (child.toList ++ pending) next)) ∧
      (let successes := (machine.branches fuel entry).filter
        fun indices => (machine.runBranch entry indices).any
          (fun out => out.tapes.workTapeSymbols tapes.status == some true)
       ∃ branches : {child : Fin count // C.orChild g child} ≃ ↥successes,
        ∀ child, ∃ suffix out, (branches child).val = trace (finWord child.val) ++ suffix ∧
          machine.runBranch entry (branches child).val = some out ∧
          out.stack = pendingGateBits (child.val :: pending)) ∧
      ∀ trace out, machine.runBranch entry trace = some out → ∀ i,
        |out.tapes.workTapePos i| ≤ (bound : ℤ) := by
  intro layout tapes query registers check machine entry fuel queryRadius bound reset resetClock
  obtain ⟨hblank, hzero, marks, hmarks, hraw⟩ :=
    compiledReplayVisit_or_entry cfg inspected g pending old next ready live hframe hleft hleftPos
      hkeep
  have hstatus : tapes.left ≠ tapes.status := by
    fin_index [tapes, layout, compiledReplayLayout, replayOrQuery_val, replayRegister_val]
  let rest (guess : List Bool) := packedPrefixQueryReady (input := input) registers
    (finWord g) guess inspected.tapes.workTapes inspected.tapes.workTapePos
  have hqInfo (guess : List Bool) (hlen : guess.length = count.size) :=
    ReplayBufferedQuery.headBound (hquery guess hlen) query (rest guess).workTapes
      (rest guess).workTapePos (pendingGateBits pending)
      (packedPrefixQueryReady_abs_workTapePos_le (input := input) registers (finWord g) guess
        inspected.tapes.workTapes inspected.tapes.workTapePos hheads)
  obtain ⟨hc, heffect, hbranches, hwork⟩ :=
    gateVisitCase_or_of_prefixQuery (input := input) tm query registers tapes rfl
      (replayOrQuery_separate kw ki ko) rfl rfl hstatus C g pending marks hmarks
      inspected.tapes.workTapes inspected.tapes.workTapePos hblank hzero clock
      (fun guess hlen => by
        obtain ⟨tr, htr, hrun, _⟩ := hqInfo guess hlen
        exact ⟨tr, htr, hrun⟩)
  let raw := FreezeInput.atPos (input := input) 0
    (tapesCfg [] ![[], finWord g, [], marks] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
  let start : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input :=
    ⟨(embed registers raw inspected.tapes.workTapes inspected.tapes.workTapePos).withState
      (some ()), pendingGateBits pending⟩
  have hentry : Sequential.left (check.seq (transferOrAnswer tapes)) start = entry := by
    dsimp only [start]
    rw [← live.stack_eq, show embed registers raw _ _ = _ from hraw]
    simp only [Sequential.left, entry, Dispatch.start, gateVisitCase, seq_q₀,
      Cfg.mapState, Cfg.withState, Option.elim_some]
  change machine.HaltsWithin fuel (Sequential.left (check.seq (transferOrAnswer tapes)) start) at hc
  rw [hentry] at hc heffect hbranches hwork
  refine ⟨hc, fun indices out hr hh => ?_, hbranches, ?_⟩
  · obtain ⟨guess, _, hlen, _, hstack, hflag, hpos, hinput, houtput, hwords⟩ :=
      heffect indices out hr hh
    exact ⟨guess, hstack, hflag, compiledReplayVisit_or_reset (Q := Q) C g guess hlen
      inspected out width pending next live hScratch tagged hpos hwords hstack hflag hinput houtput⟩
  · have hs : ∀ i, |start.tapes.workTapePos i| ≤ (radius : ℤ) := by
      intro i
      change |(embed registers raw inspected.tapes.workTapes
        inspected.tapes.workTapePos).workTapePos i| ≤ _
      rw [show embed registers raw _ _ = _ from hraw]
      exact hheads i
    exact hwork (r := radius) (q := queryRadius) hs fun guess hlen => by
      obtain ⟨_, _, _, hq⟩ := hqInfo guess hlen
      exact hq

private def replayNonOrHeads {G : Type} (tapes : GateVisitTapes k) (width : ℕ)
    (kind : GateKind G) (heads : Fin k → ℤ) : Fin k → ℤ :=
  match kind with
  | .and (.unary _) => Function.update heads tapes.left (width : ℤ)
  | .and (.binary _ _) =>
    Function.update (Function.update heads tapes.right (width : ℤ)) tapes.left (width : ℤ)
  | _ => heads

open MultiTapeTM in
/-- A leaf or AND case implements the deterministic online stack update. It changes
only the rejection flag and the head coordinates of the child frames it pushes. -/
private theorem gateVisitCase_nonOr_runBranch {Check S : Type} (tapes : GateVisitTapes k)
    (orCheck : CountingAuxPDA k Bool Bool Check)
    (cfg : AuxPDA.Cfg k Bool Bool S input) (kind : GateKind (Fin N)) (pending : List (Fin N))
    (hne : kind ≠ .or) (hstack : cfg.stack = pendingGateBits pending)
    (hflag : cfg.tapes.workTapeSymbols tapes.status = some true)
    (hsep : tapes.left ≠ tapes.right) (hsl : tapes.status ≠ tapes.left)
    (hsr : tapes.status ≠ tapes.right)
    (hlp : cfg.tapes.workTapePos tapes.left = 0) (hrp : cfg.tapes.workTapePos tapes.right = 0)
    (hl : cfg.tapes.workTapes tapes.left =
      tapeOfList (gateAnswerWord (.inr true) (kind.map fun c => (finWord c).reverse)))
    (hr : cfg.tapes.workTapes tapes.right =
      tapeOfList (gateAnswerWord (.inr false) (kind.map fun c => (finWord c).reverse))) :
    let tag := kind.map (fun _ => ())
    let machine := gateVisitCase tapes orCheck tag
    let entry := Dispatch.start (gateVisitCase tapes orCheck) tag cfg
    let result := replayGate kind (fun _ => false) none pending
    ∃ trace out, trace.length ≤ 2 * (N.size + 1) ∧
      machine.runBranch entry trace = some out ∧ out.Halted ∧
      out.stack = pendingGateBits (result.getD pending) ∧
      out.tapes.workTapeSymbols tapes.status = some result.isSome ∧
      out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output ∧
      (∀ i, i ≠ tapes.status → out.tapes.workTapes i = cfg.tapes.workTapes i) ∧
      out.tapes.workTapePos = replayNonOrHeads tapes N.size kind cfg.tapes.workTapePos := by
  let base : AuxPDA.Cfg k Bool Bool Unit input := ⟨cfg.tapes.withState (some ()), cfg.stack⟩
  have hread (tape : Fin k) (child : Fin N) (hp : cfg.tapes.workTapePos tape = 0)
      (hw : cfg.tapes.workTapes tape = tapeOfList (finWord child).reverse) :
      ∀ j ≤ N.size, base.tapes.workTapes tape (base.tapes.workTapePos tape + (j : ℤ)) =
        (finWord child).reverse[j]? := by
    intro j _
    change cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ)) = _
    rw [hp, hw, zero_add, tapeOfList_ofNat]
  cases kind with
  | or => exact (hne rfl).elim
  | leaf b =>
    obtain ⟨out, hrun, hhalt, hs, hf, hp, hin, hout, hw⟩ :=
      finishGateLeaf_runBranch tapes base b rfl
    refine ⟨[0], out, by change 1 ≤ _; omega, hrun, hhalt,
      by cases b <;> simpa [replayGate] using hs.trans hstack, ?_,
      hin, hout, fun i hi => hw i (Or.inr hi), hp⟩
    cases b
    · change out.tapes.workTapeSymbols tapes.status = some false
      simpa using hf
    · change out.tapes.workTapeSymbols tapes.status = some true
      simpa [show base.tapes.workTapeSymbols tapes.status = some true from hflag] using hf
  | and children =>
    cases children with
    | unary child =>
      obtain ⟨out, hrun, hhalt, hs, hw, hp, hin, hout⟩ :=
        pushGateFrame_runBranch tapes.left base child pending rfl hstack
          (hread tapes.left child hlp hl)
      have hpos : out.tapes.workTapePos =
          Function.update cfg.tapes.workTapePos tapes.left (N.size : ℤ) := by
        simpa only [base, Cfg.withState, hlp, zero_add] using hp
      exact ⟨_, out, by simp, hrun, hhalt, hs,
        by change out.tapes.workTapes tapes.status (out.tapes.workTapePos tapes.status) = _
           rw [hw, hpos, Function.update_of_ne hsl]
           exact hflag,
        hin, hout, fun i _ => congrFun hw i, hpos⟩
    | binary left right =>
      obtain ⟨out, hrun, hhalt, hs, hw, hp, hin, hout⟩ :=
        gateVisitCase_binary_runBranch tapes orCheck base left right pending rfl hstack hsep
          (hread tapes.left left hlp hl) (hread tapes.right right hrp hr)
      have hpos : out.tapes.workTapePos =
          Function.update (Function.update cfg.tapes.workTapePos tapes.right (N.size : ℤ))
            tapes.left (N.size : ℤ) := by
        simpa only [base, Cfg.withState, hlp, hrp, zero_add] using hp
      refine ⟨List.replicate (N.size + 1) 0 ++ List.replicate (N.size + 1) 0, out,
        by simp [Nat.two_mul], ?_, hhalt, hs,
        by change out.tapes.workTapes tapes.status (out.tapes.workTapePos tapes.status) = _
           rw [hw, hpos, Function.update_of_ne hsl, Function.update_of_ne hsr]
           exact hflag,
        hin, hout, fun i _ => congrFun hw i, hpos⟩
      have hentry : Dispatch.start (gateVisitCase tapes orCheck) (.and (.binary () ())) cfg =
          Sequential.left (pushWorkWord tapes.left) base := by
        simp only [Dispatch.start, gateVisitCase, seq_q₀, Sequential.left, base, Cfg.withState,
          Cfg.mapState, Option.elim_some]
      exact hentry.symm ▸ hrun

open MultiTapeTM in
/-- Pushing a word leaves the head at its right boundary, where the reset sweep can start. -/
private theorem ReplayScratchWithin.moveHeadToEnd {State : Type}
    {layout : ReplayVisitLayout k} {cfg : Cfg k Bool State input}
    {width : ℕ} (h : ReplayScratchWithin layout cfg width)
    (i : Fin k) (word : List Bool) (hlen : word.length ≤ width)
    (ht : cfg.workTapes i = (fun z => tapeOfList word (z - layout.origin i))) :
    ReplayScratchWithin layout
      { cfg with workTapePos := (Function.update cfg.workTapePos i
          ((word.length : ℤ) + layout.origin i)) } width := by
  intro j hj
  change ReplayScratchWord (cfg.workTapes j) (Function.update cfg.workTapePos i
    ((word.length : ℤ) + layout.origin i) j) (layout.origin j) width
  by_cases he : j = i
  · subst j
    rw [Function.update_self]
    exact ⟨word, word.length, hlen, le_rfl, ht, rfl⟩
  · rw [Function.update_of_ne he]
    exact h j hj

open MultiTapeTM in
private theorem compiledReplayVisit_nonOr_scratch {kw ki ko count : ℕ} {State S : Type}
    (kind : GateKind (Fin count))
    (cfg : Cfg (replayWorkTapes kw ki ko) Bool State input)
    (out : Cfg (replayWorkTapes kw ki ko) Bool S input) (width : ℕ)
    (hscratch : ReplayScratchWithin (compiledReplayLayout kw ki ko) cfg width) :
    let layout := compiledReplayLayout kw ki ko
    let tapes := layout.gate
    let words := kind.map (fun c => (finWord c).reverse)
    cfg.workTapes tapes.left = tapeOfList (gateAnswerWord (.inr true) words) →
    cfg.workTapes tapes.right = tapeOfList (gateAnswerWord (.inr false) words) →
    (∀ i, i ≠ tapes.status → out.workTapes i = cfg.workTapes i) →
    out.workTapePos = replayNonOrHeads tapes count.size kind cfg.workTapePos →
    ReplayScratchWithin layout out (max width count.size) := by
  intro layout tapes words hl hr hwork hpos
  let cap := max width count.size
  have hs : ReplayScratchWithin layout cfg cap :=
    fun i hi => (hscratch i hi).mono (le_max_left _ _)
  have moveChild (base : Cfg (replayWorkTapes kw ki ko) Bool State input)
      (hbase : ReplayScratchWithin layout base cap) (i : Fin (replayWorkTapes kw ki ko))
      (hOrigin : layout.origin i = 0) (c : Fin count)
      (ht : base.workTapes i = tapeOfList (finWord c).reverse) :
      ReplayScratchWithin layout
        { base with workTapePos := Function.update base.workTapePos i (count.size : ℤ) } cap := by
    simpa only [List.length_reverse, length_finWord, hOrigin, add_zero] using
      hbase.moveHeadToEnd i (finWord c).reverse
        (by rw [List.length_reverse, length_finWord]; exact le_max_right _ _)
        (by simpa only [hOrigin, sub_zero] using ht)
  have hlO : layout.origin tapes.left = 0 :=
    ((compiledReplayLayout_query_scratch kw ki ko).2.2 (Fin.last ko)).2
  have hheads : ReplayScratchWithin layout
      { cfg with workTapePos := replayNonOrHeads tapes count.size kind cfg.workTapePos } cap := by
    cases kind with
    | leaf _ | or => exact hs
    | and children =>
      cases children with
      | unary c => exact moveChild cfg hs tapes.left hlO c hl
      | binary l r =>
        simpa only [replayNonOrHeads] using moveChild _
          (moveChild cfg hs tapes.right
            (compiledReplayLayout_origin_eq_zero_of_lt _ (by change 10 < 12; decide)) r hr)
          tapes.left hlO l hl
  intro i hi
  have hst : i ≠ tapes.status := fun h => layout.scratch_separate _ (by simp [tapes]) (h ▸ hi)
  change ReplayScratchWord (out.workTapes i) (out.workTapePos i) (layout.origin i) cap
  rw [hwork i hst, hpos]
  exact hheads i hi

private theorem replayNonOrHeads_apply_of_ne {G : Type} (tapes : GateVisitTapes k) (width : ℕ)
    (kind : GateKind G) (heads : Fin k → ℤ) (i : Fin k)
    (hl : i ≠ tapes.left) (hr : i ≠ tapes.right) :
    replayNonOrHeads tapes width kind heads i = heads i := by
  cases kind with
  | leaf _ => rfl
  | or => rfl
  | and children =>
    cases children with
    | unary _ => exact Function.update_of_ne hl _ _
    | binary _ _ => simp only [replayNonOrHeads, Function.update_of_ne hl,
        Function.update_of_ne hr]

open MultiTapeTM in
/-- The deterministic cases push their children in the online replay order, preserve the
guess word, and clear their scratch with the same reset used after an OR case. -/
private theorem compiledReplayVisit_nonOr_case {kw ki ko count : ℕ} {Check S : Type}
    (check : CountingAuxPDA (replayWorkTapes kw ki ko) Bool Bool Check)
    (kind : GateKind (Fin count)) (hne : kind ≠ .or) (pending : List (Fin count))
    (inspected : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input)
    (next : ReplayWeightState) (live : ReplayLiveRegisters (compiledReplayLayout kw ki ko)
      inspected pending next)
    (tagged : gateVisitKind (compiledReplayLayout kw ki ko).gate inspected.tapes.inputSymbol
      inspected.tapes.workTapeSymbols inspected.topSym = kind.map (fun _ => ()))
    (hlp : inspected.tapes.workTapePos (compiledReplayLayout kw ki ko).gate.left = 0)
    (hrp : inspected.tapes.workTapePos (compiledReplayLayout kw ki ko).gate.right = 0)
    (hl : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.left =
      tapeOfList (gateAnswerWord (.inr true) (kind.map fun c => (finWord c).reverse)))
    (hr : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.right =
      tapeOfList (gateAnswerWord (.inr false) (kind.map fun c => (finWord c).reverse)))
    (guess : List Bool) (hglen : guess.length = count.size)
    (hguess : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.guess =
      tapeOfList guess)
    (hguessPos : inspected.tapes.workTapePos (compiledReplayLayout kw ki ko).gate.guess = 0)
    (width radius : ℕ)
    (hScratch : ReplayScratchWithin (compiledReplayLayout kw ki ko) inspected.tapes width)
    (hheads : ∀ i, |inspected.tapes.workTapePos i| ≤ (radius : ℤ)) :
    let layout := compiledReplayLayout kw ki ko
    let tapes := layout.gate
    let tag := kind.map (fun _ => ())
    let cases := gateVisitCase tapes check
    let machine := cases tag
    let entry := Dispatch.start cases tag inspected
    let result := replayGate kind (fun _ => false) none pending
    let fuel := 2 * (count.size + 1)
    let reset := replayVisitReset layout
    let resetClock := 1 + (layout.scratch.length * (4 * max width count.size + 5) + 2)
    machine.HaltsWithin fuel entry ∧
      (∀ trace out, machine.runBranch entry trace = some out → ∀ i,
        |out.tapes.workTapePos i| ≤ (radius + fuel : ℕ)) ∧
      ∃ trace out, machine.branches fuel entry = {trace} ∧
        machine.runBranch entry trace = some out ∧ out.Halted ∧
        out.stack = pendingGateBits (result.getD pending) ∧
        out.tapes.workTapeSymbols tapes.status = some result.isSome ∧
        reset.HaltsWithin resetClock (Sequential.start reset out) ∧
        (∀ indices cleaned, reset.runBranch (Sequential.start reset out) indices = some cleaned →
          cleaned.Halted → cleaned.tapes.workTapeSymbols tapes.status = some result.isSome) ∧
        ∀ carried, result = some carried →
          ∃ indices cleaned,
            reset.runBranch (Sequential.start reset out) indices = some cleaned ∧ cleaned.Halted ∧
            ReplayVisitReady layout cleaned carried next := by
  intro layout tapes tag cases machine entry result fuel reset resetClock
  have hneChild (i : Fin (replayWorkTapes kw ki ko)) (hi : i.val < 10) :
      i ≠ tapes.left ∧ i ≠ tapes.right :=
    ⟨by fin_index [tapes, layout, compiledReplayLayout, replayOrQuery_val],
     by fin_index [tapes, layout, compiledReplayLayout, replayRegister_val]⟩
  have hsep : tapes.left ≠ tapes.right := by
    fin_index [tapes, layout, compiledReplayLayout, replayOrQuery_val, replayRegister_val]
  obtain ⟨hsL, hsR⟩ := hneChild tapes.status (by change 2 < 10; decide)
  obtain ⟨trace, out, hlen, hrun, hh, hstack, hoflag, hp, hout, hwork, hpos⟩ :=
    gateVisitCase_nonOr_runBranch tapes check inspected kind pending hne live.stack_eq live.success
      hsep hsL hsR hlp hrp hl hr
  have hneTag : tag ≠ .or := by
    cases kind with
    | or => exact (hne rfl).elim
    | leaf _ | and _ => exact fun h => nomatch h
  have hd := gateVisitCase_actions_length_le_one (input := input) tapes check tag hneTag
  have hc := (machine.haltsWithin_of_runBranch_of_actions_length_le_one hd hrun hh).mono hlen
  have hhead (i : Fin (replayWorkTapes kw ki ko)) (hi : i.val < 10) :
      out.tapes.workTapePos i = inspected.tapes.workTapePos i :=
    hpos ▸ replayNonOrHeads_apply_of_ne tapes count.size kind _ i (hneChild i hi).1
      (hneChild i hi).2
  have hmode : Dispatch.selected (replayVisitWasOr layout) out = false := by
    have he : gateVisitKind tapes out.tapes.inputSymbol out.tapes.workTapeSymbols out.topSym =
        tag := (gateVisitKind_congr tapes fun i => by
      change out.tapes.workTapes (tapes.tagBits i) (out.tapes.workTapePos _) = _
      rw [hwork _ (replayTag_ne_status i), hhead _ (by change 7 + i.val < 10; omega)]
      rfl).trans tagged
    change (match gateVisitKind tapes out.tapes.inputSymbol out.tapes.workTapeSymbols
        out.topSym with | .or => true | _ => false) = false
    rw [he]
    cases htag : tag with
    | leaf _ | and _ => rfl
    | or => exact (hneTag htag).elim
  have hguessDone : out.tapes.workTapes tapes.guess = tapeOfList guess :=
    (hwork _ (by fin_index [tapes, layout, compiledReplayLayout, replayRegister_val])).trans hguess
  have hguessDonePos : out.tapes.workTapePos tapes.guess = 0 :=
    (hhead _ (by change 1 < 10; decide)).trans hguessPos
  have houtScratch := compiledReplayVisit_nonOr_scratch kind inspected.tapes out.tapes width
    hScratch hl hr hwork hpos
  obtain ⟨hreset, hstatus, hready⟩ := replayVisitReset_of_scratchWithin layout out none
    hmode guess hglen hguessDone hguessDonePos (max width count.size) houtScratch
  refine ⟨hc, fun js target hrun' i =>
    abs_workTapePos_le_of_length_le hrun' hheads (hc.length_le hrun') i, trace, out,
    machine.branches_eq_singleton_of_actions_length_le_one hd hrun hh hlen,
    hrun, hh, hstack, hoflag, hreset,
    fun indices cleaned ht hh' => (hstatus indices cleaned ht hh').trans hoflag,
    fun carried hcarried => ?_⟩
  apply hready carried next
  exact live.of_preserve
    (by
      change out.stack = pendingGateBits (result.getD pending) at hstack
      rw [hcarried] at hstack
      exact hstack)
    (by
      change out.tapes.workTapeSymbols tapes.status = some result.isSome at hoflag
      rw [hcarried] at hoflag
      exact hoflag)
    (hp.trans live.input_pos) (hout.trans live.output_nil)
    ⟨hwork _ (by fin_index [tapes, layout, compiledReplayLayout, replayRegister_val]),
      hhead _ (by change 0 < 10; decide)⟩
    ⟨hwork _ (by fin_index [tapes, layout, compiledReplayLayout, replayRegister_val]),
      hhead _ (by change 3 < 10; decide)⟩
    (hhead tapes.status (by change 2 < 10; decide))

private structure ReplayVisitBounds where
  scratchWidth : ℕ
  popClock : ℕ
  preludeClock : ℕ
  caseClock : ℕ
  resetClock : ℕ
  inspectionRadius : ℕ
  caseRadius : ℕ

private def ReplayVisitBounds.clock (b : ReplayVisitBounds) : ℕ :=
  b.popClock + (b.preludeClock + (b.caseClock + 1)) + b.resetClock

private def ReplayVisitBounds.radius (b : ReplayVisitBounds) : ℕ :=
  max (1 + b.popClock) b.caseRadius + b.resetClock

open MultiTapeTM in
private def compiledReplayVisitBounds (kw ki ko count : ℕ) (gate oldWord newWord : List Bool)
    (answer : GateKind (List Bool)) (clockW spaceW clockI spaceI clockO spaceO : ℕ) :
    ReplayVisitBounds :=
  let layout := compiledReplayLayout kw ki ko
  let width := (delimit (encProd encBits encBits (gate, oldWord))).length + newWord.length +
    (delimit gate).length + replayGateAnswerScratchWidth answer
  let popClock := 2 * count.size + 3
  let preludeClock := replayWeightPreparationSteps gate oldWord + clockW +
    replayWeightInstallationSteps gate oldWord newWord +
    (6 * gate.length + 15 + clockI + (30 * (encGateKind encBits answer).length + 80))
  let caseClock := 31 * count.size + 47 + clockO
  let resetClock := 2 * count.size + 1 +
    (layout.scratch.length * (4 * replayOrScratchWidth count width + 5) + 2)
  let radiusW := replayWeightHeadBound gate oldWord newWord
    (spaceW + (replayWorkTapes kw ki ko - (kw + 1 + 1)))
  let radiusI := replayInspectionHeadBound gate answer radiusW
    (spaceI + (replayWorkTapes kw ki ko - (ki + 1 + 1)))
  let queryRadius := max 1 (max radiusI (delimit gate).length) +
    (spaceO + (replayWorkTapes kw ki ko - (ko + 1 + 1)))
  let radiusO := max (radiusI + (28 * count.size + 41)) queryRadius + (count.size + 3)
  ⟨width, popClock, preludeClock, caseClock, resetClock, radiusI, radiusO⟩

open MultiTapeTM in
/-- Popping, querying, dispatching, and resetting a deterministic gate gives one complete
native visit. The final flag agrees with the online step, and an accepted step is ready
to replay the new pending stack. -/
private theorem compiledReplayVisit_nonOr_runBranch {kw ki ko count : ℕ} {Qw Qi Qo : Type}
    (weightTM : MultiTapeTM (kw + 1) Bool Qw) (kindTM : MultiTapeTM (ki + 1) Bool Qi)
    (orTM : MultiTapeTM (ko + 1) Bool Qo) (g : Fin count) (pending : List (Fin count))
    (kind : GateKind (Fin count)) (hne : kind ≠ .or)
    (old next : ReplayWeightState) (clockW spaceW clockI spaceI : ℕ)
    (hweight : ReplayBufferedQuery weightTM input
      (encProd encBits encBits (finWord g, encReplayWeightState old))
      (encReplayWeightState next) clockW spaceW)
    (hkind : ReplayBufferedQuery kindTM input (finWord g)
      (encGateKind encBits (kind.map fun child => (finWord child).reverse)) clockI spaceI)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (hstate : cfg.tapes.state = some ()) :
    let layout := compiledReplayLayout kw ki ko
    let body := compiledReplayVisit weightTM kindTM orTM
    let entry := ⟨cfg.tapes.withState (some body.q₀), cfg.stack⟩
    let result := replayGate kind (fun _ => false) none pending
    let gate := finWord g
    let oldWord := encReplayWeightState old
    let newWord := encReplayWeightState next
    let answer := kind.map fun child => (finWord child).reverse
    let bounds := compiledReplayVisitBounds kw ki ko count gate oldWord newWord answer
      clockW spaceW clockI spaceI 0 0
    let width := bounds.scratchWidth
    let popClock := bounds.popClock
    let preludeClock := bounds.preludeClock
    let caseClock := 2 * (count.size + 1)
    let resetClock := 1 + (layout.scratch.length * (4 * max width count.size + 5) + 2)
    let time := popClock + (preludeClock + (caseClock + 1)) + resetClock
    let radiusI := bounds.inspectionRadius
    let radius := max (1 + popClock) (radiusI + caseClock) + resetClock
    body.HaltsWithin time entry ∧
      (∀ trace out, body.runBranch entry trace = some out → ∀ i,
        |out.tapes.workTapePos i| ≤ (radius : ℤ)) ∧
      ∃ trace out, body.branches time entry = {trace} ∧ body.runBranch entry trace = some out ∧
        out.Halted ∧ out.tapes.workTapeSymbols layout.gate.status = some result.isSome ∧
        ∀ carried, result = some carried → ReplayVisitReady layout out carried next := by
  intro layout body entry result gate oldWord newWord answer bounds width popClock preludeClock
    caseClock resetClock time radiusI radius
  obtain ⟨popTrace, preTrace, inspected, hpopLen, hpreLen, htag, hlive, hScratch, _,
    hlp, hrp, hl, hr, hheads, ⟨guess, hguessLen, hguess, hguessPos⟩, _, happend, hcases⟩ :=
    compiledReplayVisit_dispatch weightTM kindTM orTM g pending old next answer clockW spaceW
      clockI spaceI hweight hkind cfg ready hstate
  have htagMap : answer.map (fun _ => ()) = kind.map (fun _ => ()) := by
    cases kind with
    | leaf _ | or => rfl
    | and c => cases c <;> rfl
  rw [htagMap] at htag happend hcases
  let weight := compiledReplayWeightAdvance ki ko weightTM
  let inspect := compiledReplayInspection kw ko kindTM
  let check := compiledReplayOrCheck kw ki orTM
  let reset := replayVisitReset layout
  let visit := gateVisit layout.gate (weight.seq inspect) check
  let visitStart := gateVisitEntry layout.gate (weight.seq inspect) check cfg
  obtain ⟨hcase, hcasePos, suffix, done, hsingle, hrun, hhalt, _, _, hreset,
    hresetFlag, hresetReady⟩ :=
    compiledReplayVisit_nonOr_case check kind hne pending inspected next hlive htag
      hlp hrp hl hr guess hguessLen hguess hguessPos width radiusI hScratch hheads
  obtain ⟨hbranches, hvisit, hvisitPos⟩ := hcases caseClock
  let fuel := popTrace.length + (preTrace.length + (caseClock + 1))
  let before := popTrace ++ preTrace ++ 0 :: suffix
  let mid := Sequential.right
    (First := Unit ⊕ RewindWorkState)
    (Sequential.right (First := (fun {State : Type} (_ : CountingAuxPDA _ Bool Bool State) =>
      State) (weight.seq inspect)) (Dispatch.embed (kind.map (fun _ => ())) done))
  have hmid : mid.Halted :=
    Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mpr hhalt))
  have hrunVisit : visit.runBranch visitStart before = some mid := happend suffix done hrun
  have hvisitClock : visit.HaltsWithin fuel visitStart := hvisit hcase
  have hb : visit.branches fuel visitStart = {before} := by
    change visit.branches (popTrace.length + (preTrace.length + (caseClock + 1))) visitStart = _
    rw [hbranches, hsingle, Finset.image_singleton]
  have hvisitReset (js out) (hx : visit.runBranch visitStart js = some out) (ho : out.Halted) :
      reset.HaltsWithin resetClock (Sequential.start reset out) := by
    have hmem := (visit.mem_branches_iff visitStart fuel js).mpr
      ⟨hvisitClock.length_le hx, out, hx, ho⟩
    rw [hb, Finset.mem_singleton] at hmem
    rw [hmem, hrunVisit, Option.some.injEq] at hx
    exact hx ▸ hreset
  obtain ⟨hclock, ⟨e, he⟩, hspace⟩ := nativeReplayVisit_branches layout weight inspect check
    visitStart hvisitClock hvisitReset
  have hentry : Sequential.left reset visitStart = entry := by
    simp only [visitStart, entry, body, compiledReplayVisit, nativeReplayVisit, gateVisit,
      popGateRegister, Sequential.left, seq_q₀, Cfg.withState, Cfg.mapState, hstate,
      Option.elim_some]
  let base : ↥(visit.branches fuel visitStart) := ⟨before, hb ▸ Finset.mem_singleton_self before⟩
  obtain ⟨m, after, final, hm, _, ha, hf, hconcat⟩ := he base
  rw [show visit.runBranch visitStart before = some m from hm, Option.some.injEq] at hrunVisit
  subst m
  have hrunFull : body.runBranch entry (e base).val = some (Sequential.right final) := by
    rw [← hentry, hconcat]
    exact Sequential.runBranch_append visit reset hm hmid ha
  have hclockBound : fuel + resetClock ≤ time :=
    Nat.add_le_add_right (Nat.add_le_add hpopLen (Nat.add_le_add_right hpreLen _)) _
  have hbranchesFull : body.branches (fuel + resetClock) entry = {(e base).val} := by
    rw [← hentry, Finset.eq_singleton_iff_unique_mem]
    refine ⟨(e base).property, fun js hj => ?_⟩
    have hb' : e.symm ⟨js, hj⟩ = base :=
      Subtype.ext (Finset.mem_singleton.mp (hb ▸ (e.symm ⟨js, hj⟩).property))
    exact congrArg Subtype.val ((e.apply_symm_apply ⟨js, hj⟩).symm.trans (congrArg e hb'))
  rw [hentry] at hclock hspace
  refine ⟨hclock.mono hclockBound, fun trace out hrun i =>
      (hspace (hvisitPos (Nat.le_add_right radiusI caseClock) hcasePos) trace out hrun i).trans
        (Int.ofNat_le.mpr
          (Nat.add_le_add_right (max_le_max (Nat.add_le_add_left hpopLen 1) le_rfl) resetClock)),
    (e base).val, Sequential.right final, (hclock.branches_eq hclockBound).trans hbranchesFull,
    hrunFull, Option.map_eq_none_iff.mpr hf, hresetFlag after final ha hf,
    fun carried hresult => ?_⟩
  obtain ⟨indices, cleaned, hr, hh, hready⟩ := hresetReady carried hresult
  change reset.runBranch (Sequential.start reset mid) indices = some cleaned at hr
  have heq := runBranch_unique_of_actions_length_le_one reset
    (replayVisitReset_actions_length_le_one layout) hr ha hh hf
  rw [heq, ha, Option.some.injEq] at hr
  exact (hr ▸ hready).withState (final.tapes.state.map Sum.inr)

/-- The successful branches of a visit realize exactly the online stack update. For a legal
choice, the resulting pending stack identifies a unique native occurrence trace. -/
private structure ReplayVisitCorrect {State : Type} (layout : ReplayVisitLayout k)
    (body : CountingAuxPDA k Bool Bool State) (entry : AuxPDA.Cfg k Bool Bool State input)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild]
    (g : Fin N) (pending : List (Fin N)) (weight : ReplayWeightState) : Prop where
  sound : ∀ trace out, body.runBranch entry trace = some out → out.Halted →
    out.tapes.workTapeSymbols layout.gate.status = some true →
    ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending =
      some next ∧ ReplayVisitReady layout out next weight
  complete : ∀ choice next,
    replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next →
    ∃! trace, ∃ out, body.runBranch entry trace = some out ∧ out.Halted ∧
      ReplayVisitReady layout out next weight

private theorem replayVisitCorrect_of_traceEquiv {State A : Type} (layout : ReplayVisitLayout k)
    (body : CountingAuxPDA k Bool Bool State) (entry : AuxPDA.Cfg k Bool Bool State input)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild]
    (g : Fin N) (pending : List (Fin N)) (weight : ReplayWeightState)
    {fuel : ℕ} (hclock : body.HaltsWithin fuel entry)
    (target : A → List (Fin N)) (hinj : Function.Injective target)
    (hlegal : ∀ a, ∃ choice, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice
      pending = some (target a))
    (hcover : ∀ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice
      pending = some next → ∃ a, target a = next) :
    let successes := (body.branches fuel entry).filter fun trace =>
      (body.runBranch entry trace).any (fun out =>
        out.tapes.workTapeSymbols layout.gate.status == some true)
    ∀ e : A ≃ ↥successes,
      (∀ a, ∃ out, body.runBranch entry (e a).val = some out ∧ out.Halted ∧
        ReplayVisitReady layout out (target a) weight) →
      ReplayVisitCorrect layout body entry C g pending weight := by
  intro successes e he
  have recover (trace out) (hr : body.runBranch entry trace = some out) (hh : out.Halted)
      (hf : out.tapes.workTapeSymbols layout.gate.status = some true) :
      ∃ a, (e a).val = trace ∧ ReplayVisitReady layout out (target a) weight := by
    have hm : trace ∈ successes := Finset.mem_filter.mpr
      ⟨(body.mem_branches_iff entry fuel trace).mpr ⟨hclock.length_le hr, out, hr, hh⟩,
        by simp [hr, hf]⟩
    have htrace : (e (e.symm ⟨trace, hm⟩)).val = trace :=
      congrArg Subtype.val (e.apply_symm_apply ⟨trace, hm⟩)
    obtain ⟨final, ht, _, hready⟩ := he (e.symm ⟨trace, hm⟩)
    rw [htrace, hr, Option.some.injEq] at ht
    exact ⟨e.symm ⟨trace, hm⟩, htrace, ht ▸ hready⟩
  refine ⟨fun trace out hr hh hf => ?_, fun choice next hstep => ?_⟩
  · obtain ⟨a, _, hrdy⟩ := recover trace out hr hh hf
    obtain ⟨c, hc⟩ := hlegal a
    exact ⟨c, target a, hc, hrdy⟩
  · obtain ⟨a, ha⟩ := hcover choice next hstep
    obtain ⟨out, hr, hh, hrdy⟩ := he a
    refine ⟨(e a).val, ⟨out, hr, hh, ha ▸ hrdy⟩, fun other ⟨out', hr', hh', hrdy'⟩ => ?_⟩
    obtain ⟨b, hb, hready⟩ := recover other out' hr' hh' hrdy'.success
    have hba : b = a :=
      hinj ((pendingGateBits_injective (hready.stack_eq.symm.trans hrdy'.stack_eq)).trans ha.symm)
    simpa only [hba] using hb.symm

private theorem replayGate_nonOr_eq {G : Type} (kind : GateKind G) (hne : kind ≠ .or)
    (allow : G → Bool) (choice : Option G) (pending : List G) :
    replayGate kind allow choice pending =
      if choice.isSome then none else replayGate kind (fun _ => false) none pending := by
  cases kind with
  | or => exact (hne rfl).elim
  | leaf b => cases b <;> cases choice <;> rfl
  | and children => cases children <;> cases choice <;> rfl

private theorem replayVisitCorrect_of_singleTrace {State : Type} (layout : ReplayVisitLayout k)
    (body : CountingAuxPDA k Bool Bool State) (entry : AuxPDA.Cfg k Bool Bool State input)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild]
    (g : Fin N) (pending : List (Fin N)) (weight : ReplayWeightState)
    (hne : C.kind g ≠ .or) {fuel : ℕ} (hclock : body.HaltsWithin fuel entry) :
    let result := replayGate (C.kind g) (fun _ => false) none pending
    (∃ trace out, body.branches fuel entry = {trace} ∧ body.runBranch entry trace = some out ∧
      out.Halted ∧ out.tapes.workTapeSymbols layout.gate.status = some result.isSome ∧
      ∀ carried, result = some carried → ReplayVisitReady layout out carried weight) →
    ReplayVisitCorrect layout body entry C g pending weight := by
  intro result ⟨trace, out, hb, hr, hh, hf, hready⟩
  have onlyTrace (other final) (hr' : body.runBranch entry other = some final)
      (hf' : final.Halted) : other = trace :=
    Finset.mem_singleton.mp (hb ▸ (body.mem_branches_iff entry fuel other).mpr
      ⟨hclock.length_le hr', final, hr', hf'⟩)
  refine ⟨fun other final ht hh' hflag => ?_, fun choice next hstep => ?_⟩
  · obtain rfl := onlyTrace other final ht hh'
    rw [hr, Option.some.injEq] at ht
    subst final
    have hv : result.isSome = true := Option.some.inj (hf.symm.trans hflag)
    cases hsome : result with
    | none => simp [hsome] at hv
    | some next => exact ⟨none, next, (replayGate_nonOr_eq (C.kind g) hne _ _ _).trans hsome,
        hready next hsome⟩
  · rw [replayGate_nonOr_eq (C.kind g) hne] at hstep
    cases choice with
    | some _ => simp at hstep
    | none => exact ⟨trace, ⟨out, hr, hh, hready next hstep⟩,
        fun other ⟨final, ht, hh', _⟩ => onlyTrace other final ht hh'⟩

private def replayFilterEquiv {α β : Type} {s : Finset α} {t : Finset β}
    (e : ↥s ≃ ↥t) (p : α → Bool) (q : β → Bool)
    (h : ∀ x : ↥s, p x.val = q (e x).val) :
    ↥(s.filter fun x => p x) ≃ ↥(t.filter fun y => q y) where
  toFun x := ⟨(e ⟨x.val, (Finset.mem_filter.mp x.property).1⟩).val,
    Finset.mem_filter.mpr ⟨(e _).property, (h _).symm.trans (Finset.mem_filter.mp x.property).2⟩⟩
  invFun y := ⟨(e.symm ⟨y.val, (Finset.mem_filter.mp y.property).1⟩).val,
    Finset.mem_filter.mpr ⟨(e.symm _).property, by
      have hp := h (e.symm ⟨y.val, (Finset.mem_filter.mp y.property).1⟩)
      rw [e.apply_symm_apply] at hp
      exact hp.trans (Finset.mem_filter.mp y.property).2⟩⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)

open MultiTapeTM in
/-- The full compiled OR visit has one successful occurrence trace per actual child.
Its prelude, dispatch, and cleanup retain the choice and restore readiness on that child. -/
private theorem compiledReplayVisit_or_runBranches {kw ki ko count : ℕ} {Qw Qi Qo : Type}
    (weightTM : MultiTapeTM (kw + 1) Bool Qw) (kindTM : MultiTapeTM (ki + 1) Bool Qi)
    (orTM : MultiTapeTM (ko + 1) Bool Qo)
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (g : Fin count) (pending : List (Fin count)) (old next : ReplayWeightState)
    (clockW spaceW clockI spaceI clockO spaceO : ℕ)
    (hweight : ReplayBufferedQuery weightTM input
      (encProd encBits encBits (finWord g, encReplayWeightState old))
      (encReplayWeightState next) clockW spaceW)
    (hkind : ReplayBufferedQuery kindTM input (finWord g)
      (encGateKind encBits .or) clockI spaceI)
    (hor : ∀ guess : List Bool, guess.length = count.size →
      ReplayBufferedQuery orTM input (encProd encBits encBits (finWord g, guess))
        (encSilentOption encBits (C.replayOrFrame g guess)) clockO spaceO)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (hstate : cfg.tapes.state = some ()) :
    let layout := compiledReplayLayout kw ki ko
    let body := compiledReplayVisit weightTM kindTM orTM
    let entry := ⟨cfg.tapes.withState (some body.q₀), cfg.stack⟩
    let gate := finWord g
    let oldWord := encReplayWeightState old
    let newWord := encReplayWeightState next
    let answer : GateKind (List Bool) := .or
    let bounds := compiledReplayVisitBounds kw ki ko count gate oldWord newWord answer
      clockW spaceW clockI spaceI clockO spaceO
    let successes := (body.branches bounds.clock entry).filter fun trace =>
      (body.runBranch entry trace).any (fun out =>
        out.tapes.workTapeSymbols layout.gate.status == some true)
    body.HaltsWithin bounds.clock entry ∧
      (∀ trace out, body.runBranch entry trace = some out → ∀ i,
        |out.tapes.workTapePos i| ≤ (bounds.radius : ℤ)) ∧
      ∃ traces : {child : Fin count // C.orChild g child} ≃ ↥successes,
        ∀ child, ∃ out, body.runBranch entry (traces child).val = some out ∧
          out.Halted ∧ ReplayVisitReady layout out (child.val :: pending) next := by
  intro layout body entry gate oldWord newWord answer bounds successes
  let width := bounds.scratchWidth
  let caseClock := bounds.caseClock
  let resetClock := bounds.resetClock
  let time := bounds.clock
  let radiusI := bounds.inspectionRadius
  let radiusO := bounds.caseRadius
  obtain ⟨popTrace, preTrace, inspected, hpopLen, hpreLen, htag, hlive, hScratch, hframe,
    hlp, _, hl, _, hheads, _, hkeep, happend, hcases⟩ :=
    compiledReplayVisit_dispatch weightTM kindTM orTM g pending old next answer clockW spaceW
      clockI spaceI hweight hkind cfg ready hstate
  let weight := compiledReplayWeightAdvance ki ko weightTM
  let inspect := compiledReplayInspection kw ko kindTM
  let check := compiledReplayOrCheck kw ki orTM
  let reset := replayVisitReset layout
  let visitStart := gateVisitEntry layout.gate (weight.seq inspect) check cfg
  let caseMachine := gateVisitCase layout.gate check .or
  let caseStart := Dispatch.start (gateVisitCase layout.gate check) .or inspected
  obtain ⟨hcase, heffect, ⟨childrenToCase, hchildren⟩, hcasePos⟩ :=
    compiledReplayVisit_or_case orTM C g pending old next clockO spaceO radiusI hor cfg inspected
      ready hlive hframe (by simpa only [answer, gateAnswerWord, tapeOfList_nil] using hl)
      hlp hkeep hheads width hScratch htag
  obtain ⟨hbranches, hvisit, hvisitPos⟩ := hcases caseClock
  let fuel := popTrace.length + (preTrace.length + (caseClock + 1))
  let prefixTrace (suffix : List ℕ) := popTrace ++ preTrace ++ 0 :: suffix
  have hpref : Function.Injective prefixTrace := fun _ _ h =>
    (List.cons.inj (List.append_cancel_left h)).2
  let tagCase (done : (fun {S : Type}
      (_ : CountingAuxPDA (replayWorkTapes kw ki ko) Bool Bool S) =>
      AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input) caseMachine) :=
    Sequential.right (First := Unit ⊕ RewindWorkState)
      (Sequential.right (First := (fun {State : Type} (_ : CountingAuxPDA _ Bool Bool State) =>
        State) (weight.seq inspect)) (Dispatch.embed (State := GateCaseState _) .or done))
  have hradius : radiusI ≤ radiusO := by
    change radiusI ≤ max (radiusI + (28 * count.size + 41)) _ + (count.size + 3)
    omega
  obtain ⟨hclock, hspace, traceEquiv, htrace⟩ := nativeReplayVisit_case_equiv
    layout weight inspect check visitStart caseMachine caseStart prefixTrace hpref tagCase
    (hvisit hcase) (hvisitPos hradius hcasePos) hbranches happend fun js out hx ho =>
      (heffect js out hx ho).choose_spec.2.2.1
  let visitEntry := Sequential.left reset visitStart
  have hentry : visitEntry = entry := by
    simp only [visitEntry, visitStart, entry, body, compiledReplayVisit, nativeReplayVisit,
      gateVisit, popGateRegister, Sequential.left, seq_q₀, Cfg.withState, Cfg.mapState, hstate,
      Option.elim_some]
  have hclockBound : fuel + resetClock ≤ time :=
    Nat.add_le_add_right (Nat.add_le_add hpopLen (Nat.add_le_add_right hpreLen _)) _
  let acceptsCase (js : List ℕ) := (caseMachine.runBranch caseStart js).any
    (fun out => out.tapes.workTapeSymbols layout.gate.status == some true)
  let acceptsVisit (js : List ℕ) := (body.runBranch visitEntry js).any
    (fun out => out.tapes.workTapeSymbols layout.gate.status == some true)
  have hcorrespond (b : ↥(caseMachine.branches caseClock caseStart)) :
      acceptsCase b.val = acceptsVisit (traceEquiv b).val := by
    obtain ⟨_, out, hr, hh⟩ := (caseMachine.mem_branches_iff _ _ _).mp b.property
    obtain ⟨_, _, hflag, _, hresetFlag, _⟩ := heffect b.val out hr hh
    obtain ⟨after, final, hclean, hfinal, _, hf⟩ := htrace b out hr hh
    change body.runBranch visitEntry (traceEquiv b).val = some (Sequential.right final) at hf
    dsimp only [acceptsCase, acceptsVisit]
    rw [hr, hf, Option.any_some, Option.any_some]
    change (out.tapes.workTapeSymbols layout.gate.status == some true) =
      (final.tapes.workTapeSymbols layout.gate.status == some true)
    rw [hflag, hresetFlag after final hclean hfinal]
  have hbrEq : body.branches (fuel + resetClock) visitEntry = body.branches time entry := by
    rw [← hentry]
    exact (hclock.branches_eq hclockBound).symm
  let childrenToVisit : {child : Fin count // C.orChild g child} ≃ ↥successes :=
    (childrenToCase.trans (replayFilterEquiv traceEquiv acceptsCase acceptsVisit hcorrespond)).trans
      (Equiv.subtypeEquivRight fun js => by
        simp only [successes, Finset.mem_filter, acceptsVisit, hentry]
        change js ∈ body.branches (fuel + resetClock) visitEntry ∧ _ ↔ _
        rw [hbrEq])
  refine ⟨hentry ▸ hclock.mono hclockBound,
    fun trace out hr i => by
      rw [← hentry] at hr
      exact (hspace trace out hr i).trans
        (Int.ofNat_le.mpr
          (Nat.add_le_add_right (max_le_max (Nat.add_le_add_left hpopLen 1) le_rfl) resetClock)),
    childrenToVisit, fun child => ?_⟩
  let b := childrenToCase child
  let source : ↥(caseMachine.branches caseClock caseStart) :=
    ⟨b.val, (Finset.mem_filter.mp b.property).1⟩
  obtain ⟨_, out, hr, hh⟩ := (caseMachine.mem_branches_iff _ _ _).mp source.property
  obtain ⟨_, caseOut, _, hc, hs⟩ := hchildren child
  rw [show caseMachine.runBranch caseStart b.val = some out from hr, Option.some.injEq] at hc
  subst caseOut
  obtain ⟨guess, hstack, _, _, _, hready⟩ := heffect b.val out hr hh
  have hchild : C.replayOrChild g guess = some child.val := by
    have he := pendingGateBits_injective (hstack.symm.trans hs)
    cases h : C.replayOrChild g guess with
    | none =>
      simp only [h, Option.toList_none, List.nil_append] at he
      have hv := congrArg List.length he
      simp at hv
    | some c => simpa only [h, Option.toList_some, List.singleton_append,
        List.cons.injEq, and_true, Option.some.injEq] using he
  obtain ⟨after, final, ha, hf, _, hfull⟩ := htrace source out hr hh
  obtain ⟨after', other, ha', hf', hready'⟩ := hready (by simp [hchild])
  change reset.runBranch (Sequential.start reset (tagCase out)) after' = some other at ha'
  have he := runBranch_unique_of_actions_length_le_one reset
    (replayVisitReset_actions_length_le_one layout) ha' ha hf' hf
  rw [he, ha, Option.some.injEq] at ha'
  subst other
  exact ⟨Sequential.right final, hentry ▸ hfull, Option.map_eq_none_iff.mpr hf,
    (by simpa only [hchild, Option.toList_some, List.singleton_append] using hready' :
      ReplayVisitReady layout final (child.val :: pending) next).withState _⟩

private def replayVisitOverhead (kw ki ko count width : ℕ) : ℕ :=
  (350 + (compiledReplayLayout kw ki ko).scratch.length * 75 +
    replayWorkTapes kw ki ko * 3) * (count.size + width + 1)

open MultiTapeTM in
/-- Fixed-width identifiers and a common accumulator word width give one overhead bound
for all visits, independently of the visited gate and of the current total. -/
private theorem compiledReplayVisitBounds_le {kw ki ko count width : ℕ}
    (g : Fin count) (kind : GateKind (Fin count)) (oldWord newWord : List Bool)
    (hold : oldWord.length ≤ width) (hnew : newWord.length ≤ width)
    (clockW spaceW clockI spaceI clockO spaceO : ℕ) :
    let bounds := compiledReplayVisitBounds kw ki ko count (finWord g) oldWord newWord
      (kind.map fun child => (finWord child).reverse) clockW spaceW clockI spaceI clockO spaceO
    let overhead := replayVisitOverhead kw ki ko count width
    bounds.clock ≤ clockW + clockI + clockO + overhead ∧
      bounds.radius ≤ spaceW + spaceI + spaceO + overhead := by
  intro bounds overhead
  let gate := finWord g
  let answer := kind.map fun child => (finWord child).reverse
  let digits := count.size
  let tapes := replayWorkTapes kw ki ko
  let scratch := (compiledReplayLayout kw ki ko).scratch.length
  let span := digits + width + 1
  have he : overhead = 350 * span + scratch * (75 * span) + tapes * (3 * span) := by
    change (350 + scratch * 75 + tapes * 3) * span = _
    simp only [Nat.add_mul, Nat.mul_assoc]
  have hgate : gate.length = digits := length_finWord g
  have hframe : (delimit gate).length = 2 * digits + 1 := by enc_len [hgate]
  have hpair :
      (encProd encBits encBits (gate, oldWord)).length = 2 * digits + 1 + oldWord.length := by
    enc_len [hgate]
  have hanswer : (encGateKind encBits answer).length ≤ 3 * digits + 4 := by
    cases kind with
    | leaf _ | or => change 2 ≤ _; omega
    | and xs =>
      cases xs with
      | unary child =>
        change (finWord child).reverse.length + 1 + 1 + 1 ≤ _
        rw [List.length_reverse, length_finWord]
        omega
      | binary left right =>
        change (encProd encBits encBits ((finWord left).reverse, (finWord right).reverse)).length
          + 1 + 1 + 1 ≤ _
        enc_len [List.length_reverse, length_finWord]
  have hpart (left : Bool) : (gateAnswerWord (.inr left) answer).length ≤ digits := by
    cases kind with
    | leaf _ | or => exact Nat.zero_le _
    | and xs =>
      cases xs <;> cases left <;>
        simp only [answer, GateKind.map, AndInputs.map, gateAnswerWord, Bool.false_eq_true,
          ite_false, ite_true, List.length_reverse, length_finWord, List.length_nil, Nat.zero_le,
          digits, le_refl]
  have hscratch : bounds.scratchWidth ≤ 11 * digits + 3 * width + 9 := by
    change (delimit (encProd encBits encBits (gate, oldWord))).length + newWord.length +
      (delimit gate).length + replayGateAnswerScratchWidth answer ≤ _
    unfold replayGateAnswerScratchWidth
    have := hpart true
    have := hpart false
    enc_len [hpair, hframe]
  have hreset : bounds.resetClock ≤ 2 * digits + 3 + scratch * (75 * span) := by
    have hm := Nat.mul_le_mul_left scratch
      (show 4 * replayOrScratchWidth count bounds.scratchWidth + 5 ≤ 75 * span by
        dsimp only [replayOrScratchWidth, span]
        omega)
    change 2 * digits + 1 + (scratch * (4 * replayOrScratchWidth count bounds.scratchWidth + 5)
      + 2) ≤ _
    omega
  have hprelude : bounds.preludeClock ≤ clockW + clockI + 120 * digits + 12 * width + 273 := by
    dsimp only [bounds, compiledReplayVisitBounds, replayWeightPreparationSteps,
      replayWeightInstallationSteps, gate, answer, digits] at hgate hframe hpair hanswer ⊢
    rw [hgate, hframe, hpair]
    omega
  have hqueryW : tapes - (kw + 1 + 1) ≤ tapes := Nat.sub_le _ _
  have hqueryI : tapes - (ki + 1 + 1) ≤ tapes := Nat.sub_le _ _
  have hqueryO : tapes - (ko + 1 + 1) ≤ tapes := Nat.sub_le _ _
  have hO : bounds.caseRadius ≤ 149 * digits + 12 * width + 320 + spaceW + spaceI +
      spaceO + 3 * tapes := by
    dsimp only [bounds, compiledReplayVisitBounds, replayInspectionHeadBound,
      replayWeightHeadBound, replayWeightPreparationSteps, replayWeightInstallationSteps,
      gate, answer, digits, tapes] at hgate hframe hpair hanswer hqueryW hqueryI hqueryO ⊢
    rw [hgate, hframe, hpair]
    omega
  have htapes : 3 * tapes ≤ tapes * (3 * span) := by
    simpa only [Nat.mul_comm 3 tapes] using
      Nat.mul_le_mul_left tapes (show 3 ≤ 3 * span by dsimp only [span]; omega)
  rw [he]
  constructor
  · dsimp only [ReplayVisitBounds.clock, bounds, compiledReplayVisitBounds, span] at *
    omega
  · dsimp only [ReplayVisitBounds.radius, bounds, compiledReplayVisitBounds, span] at *
    omega

open MultiTapeTM in
/-- A compiled visit realizes the online stack step for the actual gate kind. One clock
and one head bound cover the deterministic and nondeterministic cases. -/
private theorem compiledReplayVisit_correct {kw ki ko count : ℕ} {Qw Qi Qo : Type}
    (weightTM : MultiTapeTM (kw + 1) Bool Qw) (kindTM : MultiTapeTM (ki + 1) Bool Qi)
    (orTM : MultiTapeTM (ko + 1) Bool Qo)
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (g : Fin count) (pending : List (Fin count)) (old next : ReplayWeightState)
    (clockW spaceW clockI spaceI clockO spaceO : ℕ)
    (hweight : ReplayBufferedQuery weightTM input
      (encProd encBits encBits (finWord g, encReplayWeightState old))
      (encReplayWeightState next) clockW spaceW)
    (hkind : ReplayBufferedQuery kindTM input (finWord g)
      (encGateKind encBits ((C.kind g).map fun child => (finWord child).reverse)) clockI spaceI)
    (hor : ∀ guess : List Bool, guess.length = count.size →
      ReplayBufferedQuery orTM input (encProd encBits encBits (finWord g, guess))
        (encSilentOption encBits (C.replayOrFrame g guess)) clockO spaceO)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (hstate : cfg.tapes.state = some ()) :
    let layout := compiledReplayLayout kw ki ko
    let body := compiledReplayVisit weightTM kindTM orTM
    let entry := ⟨cfg.tapes.withState (some body.q₀), cfg.stack⟩
    let gate := finWord g
    let oldWord := encReplayWeightState old
    let newWord := encReplayWeightState next
    let answer := (C.kind g).map fun child => (finWord child).reverse
    let bounds := compiledReplayVisitBounds kw ki ko count gate oldWord newWord answer
      clockW spaceW clockI spaceI clockO spaceO
    body.HaltsWithin bounds.clock entry ∧
      (∀ trace out, body.runBranch entry trace = some out → ∀ i,
        |out.tapes.workTapePos i| ≤ (bounds.radius : ℤ)) ∧
      ReplayVisitCorrect layout body entry C g pending next := by
  intro layout body entry gate oldWord newWord answer bounds
  by_cases hk : C.kind g = .or
  · have hkind' : ReplayBufferedQuery kindTM input (finWord g)
        (encGateKind encBits .or) clockI spaceI := by
      rw [hk] at hkind
      exact hkind
    obtain ⟨hc, hp, e, he⟩ := compiledReplayVisit_or_runBranches weightTM kindTM orTM C g pending
      old next clockW spaceW clockI spaceI clockO spaceO hweight hkind' hor cfg ready hstate
    refine ⟨by simpa only [bounds, answer, hk, GateKind.map] using hc,
      by simpa only [bounds, answer, hk, GateKind.map] using hp,
      replayVisitCorrect_of_traceEquiv layout body entry C g pending next hc
        (fun child => child.val :: pending) (fun _ _ h => Subtype.ext (List.cons.inj h).1)
        (fun child => ⟨some child.val, by simp [hk, replayGate, child.property]⟩)
        (fun choice carried hs => by
          rw [hk] at hs
          cases choice with
          | none => simp [replayGate] at hs
          | some child =>
            by_cases h : C.orChild g child
            · exact ⟨⟨child, h⟩, by simpa [replayGate, h] using hs⟩
            · simp [replayGate, h] at hs)
        e he⟩
  · obtain ⟨hc, hp, hsingle⟩ := compiledReplayVisit_nonOr_runBranch weightTM kindTM orTM g
      pending (C.kind g) hk old next clockW spaceW clockI spaceI hweight hkind cfg ready hstate
    let width := bounds.scratchWidth
    have hreset : 1 + (layout.scratch.length * (4 * max width count.size + 5) + 2) ≤
        bounds.resetClock := by
      have hm := Nat.mul_le_mul_left layout.scratch.length
        (show 4 * max width count.size + 5 ≤ 4 * replayOrScratchWidth count width + 5 by
          dsimp only [replayOrScratchWidth]
          omega)
      change _ ≤ 2 * count.size + 1 +
        (layout.scratch.length * (4 * replayOrScratchWidth count width + 5) + 2)
      omega
    have ht : bounds.popClock + (bounds.preludeClock + (2 * (count.size + 1) + 1)) +
        (1 + (layout.scratch.length * (4 * max width count.size + 5) + 2)) ≤ bounds.clock := by
      have hfuel : 2 * (count.size + 1) ≤ bounds.caseClock := by
        change _ ≤ 31 * count.size + 47 + clockO
        omega
      dsimp only [ReplayVisitBounds.clock]
      omega
    have hr : max (1 + bounds.popClock) (bounds.inspectionRadius + 2 * (count.size + 1)) +
        (1 + (layout.scratch.length * (4 * max width count.size + 5) + 2)) ≤ bounds.radius := by
      have hspace : bounds.inspectionRadius + 2 * (count.size + 1) ≤ bounds.caseRadius := by
        change _ ≤ max (bounds.inspectionRadius + (28 * count.size + 41)) _ + (count.size + 3)
        omega
      dsimp only [ReplayVisitBounds.radius]
      omega
    exact ⟨hc.mono ht, fun trace out h i => (hp trace out h i).trans (Int.ofNat_le.mpr hr),
      replayVisitCorrect_of_singleTrace layout body entry C g pending next hk hc hsingle⟩

/-- Continue depth-first replay while the pending stack is nonempty and the status tape
still records success. Rejection stops the loop even when frames remain on the stack. -/
private def replayLoopGuard (tapes : GateVisitTapes k) (_ : Option Bool)
    (work : Fin k → Option Bool) (top : Option Bool) : Bool :=
  (work tapes.status == some true) && top.isSome

private theorem replayLoopGuard_test_eq_true {State : Type} (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) :
    Loop.test (replayLoopGuard tapes) cfg = true ↔
      cfg.tapes.workTapeSymbols tapes.status = some true ∧ cfg.stack ≠ [] := by
  unfold Loop.test replayLoopGuard
  cases h : cfg.stack <;> simp [AuxPDA.Cfg.topSym, h]

/-- A replay loop with a verified per-visit clock is bounded by the total unfolding bound of its
initial pending stack. A successful visit must implement the online stack update and restore
the ready invariant. A rejecting visit needs no further stack invariant. -/
private theorem replayLoop_haltsWithin {State : Type} (body : CountingAuxPDA k Bool Bool State)
    (tapes : GateVisitTapes k) (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild]
    (ready : AuxPDA.Cfg k Bool Bool State input → List (Fin N) → Prop)
    (hready : ∀ cfg pending, ready cfg pending →
      cfg.stack = pendingGateBits pending ∧ cfg.tapes.workTapeSymbols tapes.status = some true)
    (visitClock : ℕ)
    (hbody : ∀ cfg g pending, ready cfg (g :: pending) →
      body.HaltsWithin visitClock (Loop.enter body cfg))
    (hvisit : ∀ cfg g pending, ready cfg (g :: pending) → ∀ indices out,
      body.runBranch (Loop.enter body cfg) indices = some out → out.Halted →
        out.tapes.workTapeSymbols tapes.status ≠ some true ∨
          ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending =
            some next ∧ ready out next)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (pending : List (Fin N))
    (hcfg : ready cfg pending) :
    (body.repeatWhile (replayLoopGuard tapes)).HaltsWithin
      (C.pendingVisitBound pending * (visitClock + 1) + 1) (Loop.check cfg) := by
  classical
  let recover := Function.invFun (pendingGateBits (N := N))
  let valid (c : AuxPDA.Cfg k Bool Bool State input) :=
    c.tapes.workTapeSymbols tapes.status ≠ some true ∨ ready c (recover c.stack)
  let rank (c : AuxPDA.Cfg k Bool Bool State input) :=
    if c.tapes.workTapeSymbols tapes.status = some true then
      C.pendingVisitBound (recover c.stack) else 0
  have hrecover (c) (stack) (hr : ready c stack) : recover c.stack = stack :=
    (hready c stack hr).1 ▸ Function.leftInverse_invFun pendingGateBits_injective stack
  have hrank (c) (stack) (hr : ready c stack) : rank c = C.pendingVisitBound stack := by
    simp only [rank, (hready c stack hr).2, ite_true, hrecover c stack hr]
  have hnonempty (c) (hv : valid c) (ht : Loop.test (replayLoopGuard tapes) c = true) :
      ∃ g rest, ready c (g :: rest) := by
    obtain ⟨hf, hs⟩ := (replayLoopGuard_test_eq_true tapes c).mp ht
    rcases hv with he | hv
    · exact (he hf).elim
    · cases h : recover c.stack with
      | nil => exact (hs (hready c [] (h ▸ hv)).1).elim
      | cons g rest => exact ⟨g, rest, h ▸ hv⟩
  rw [← hrank cfg pending hcfg]
  refine Loop.haltsWithin_of_rank body (replayLoopGuard tapes) valid rank visitClock
    (fun c hc ht =>
      let ⟨g, rest, hr⟩ := hnonempty c hc ht
      hbody c g rest hr)
    (fun c hc ht indices out hrun hout => ?_) cfg (Or.inr ((hrecover cfg pending hcfg).symm ▸ hcfg))
  obtain ⟨g, rest, hr⟩ := hnonempty c hc ht
  rw [hrank c (g :: rest) hr]
  rcases hvisit c g rest hr indices out hrun hout with stop | ⟨_, next, hstep, hn⟩
  · exact ⟨Or.inl stop,
      by simpa only [rank, stop, ite_false] using C.pendingVisitBound_pos_cons g rest⟩
  · exact ⟨Or.inr ((hrecover out next hn).symm ▸ hn),
      (hrank out next hn).symm ▸ C.pendingVisitBound_lt_of_replayGate hstep⟩

/-- A common symmetric work-head bound for the visits bounds the space of the whole replay.
A rejecting exit can leave pending frames because the flag closes the loop. -/
private theorem replayLoop_space_le {State : Type} (body : CountingAuxPDA k Bool Bool State)
    (tapes : GateVisitTapes k) (ready : AuxPDA.Cfg k Bool Bool State input → List (Fin N) → Prop)
    (radius : ℕ)
    (hready : ∀ cfg pending, ready cfg pending →
      cfg.stack = pendingGateBits pending ∧ cfg.tapes.workTapeSymbols tapes.status = some true)
    (hentry : ∀ cfg pending, ready cfg pending →
      ∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ))
    (hprefix : ∀ cfg g pending, ready cfg (g :: pending) → ∀ indices out,
      body.runBranch (Loop.enter body cfg) indices = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ))
    (hnext : ∀ cfg g pending, ready cfg (g :: pending) → ∀ indices out,
      body.runBranch (Loop.enter body cfg) indices = some out → out.Halted →
        out.tapes.workTapeSymbols tapes.status ≠ some true ∨ ∃ next, ready out next)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (pending : List (Fin N)) (hcfg : ready cfg pending)
    (p : (body.repeatWhile (replayLoopGuard tapes)).toAuxPDA.RunPath input)
    (hhead : p.head = Loop.check cfg) : p.space ≤ k * (2 * radius + 1) := by
  let cells : Fin k → Finset ℤ := fun _ => Finset.Icc (-(radius : ℤ)) (radius : ℤ)
  let valid (c : AuxPDA.Cfg k Bool Bool State input) :=
    (∃ pending, ready c pending) ∨
      (c.tapes.workTapeSymbols tapes.status ≠ some true ∧
        ∀ i, |c.tapes.workTapePos i| ≤ (radius : ℤ))
  have hactive (c) (hv : valid c) (ht : Loop.test (replayLoopGuard tapes) c = true) :
      ∃ g pending, ready c (g :: pending) := by
    obtain ⟨hflag, hstack⟩ := (replayLoopGuard_test_eq_true tapes c).mp ht
    rcases hv with ⟨pending, hr⟩ | ⟨hreject, _⟩
    · cases pending with
      | nil => exact (hstack (hready c [] hr).1).elim
      | cons g rest => exact ⟨g, rest, hr⟩
    · exact (hreject hflag).elim
  have hs := Loop.space_le_of_invariant body (replayLoopGuard tapes) valid cells
    (fun c hv i => Finset.mem_Icc.mpr (abs_le.mp (hv.elim (fun ⟨p, hr⟩ => hentry c p hr i)
      (fun ⟨_, hr⟩ => hr i))))
    (fun c hv ht indices out hr i =>
      let ⟨g, rest, hg⟩ := hactive c hv ht
      Finset.mem_Icc.mpr (abs_le.mp (hprefix c g rest hg indices out hr i)))
    (fun c hv ht indices out hr hh =>
      let ⟨g, rest, hg⟩ := hactive c hv ht
      (hnext c g rest hg indices out hr hh).elim
        (fun hn => Or.inr ⟨hn, hprefix c g rest hg indices out hr⟩) Or.inl)
    cfg (Or.inl ⟨pending, hcfg⟩) p hhead
  have hcard : (Finset.Icc (-(radius : ℤ)) (radius : ℤ)).card = 2 * radius + 1 := by
    rw [Int.card_Icc]
    omega
  simpa [cells, hcard, Nat.mul_comm] using hs

open MultiTapeTM in
/-- Read the little-endian total from the accumulator after skipping its framed seed.
Only the first `width` cells of the allocated word can contribute to the readout. -/
def replayReadTotal {State : Type} (layout : ReplayVisitLayout k) (width : ℕ)
    (cfg : AuxPDA.Cfg k Bool Bool State input) : ℕ :=
  ofBits (dropDelimited ((List.range width).filterMap fun (i : ℕ) =>
    cfg.tapes.workTapes layout.weight (i : ℤ)))

open MultiTapeTM in
private theorem replayReadTotal_of_weightWord {State : Type}
    (layout : ReplayVisitLayout k) (width : ℕ) (cfg : AuxPDA.Cfg k Bool Bool State input)
    (weight : ReplayWeightState)
    (ht : cfg.tapes.workTapes layout.weight = tapeOfList (encReplayWeightState weight))
    (hw : (encReplayWeightState weight).length ≤ width) :
    replayReadTotal layout width cfg = weight.total := by
  let bits := encReplayWeightState weight
  have hword : ((List.range width).filterMap fun (i : ℕ) => tapeOfList bits (i : ℤ)) = bits := by
    have hcell : (fun i : ℕ => tapeOfList bits (i : ℤ)) = fun i => bits[i]? :=
      funext fun i => tapeOfList_ofNat bits i
    rw [hcell, show width = bits.length + (width - bits.length) from (Nat.add_sub_of_le hw).symm,
      List.range_add, List.filterMap_append, List.filterMap_range_getElem?]
    have hblank : (((List.range (width - bits.length)).map (bits.length + ·)).filterMap
        fun i => bits[i]?) = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro i hi
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      exact List.getElem?_eq_none_iff.mpr (Nat.le_add_right _ _)
    rw [hblank, List.append_nil]
  rw [replayReadTotal, ht, hword]
  change ofBits (dropDelimited (delimit weight.seed ++ encNat weight.total)) = weight.total
  rw [dropDelimited_delimit_append, ofBits_encNat]

/-- A completed occurrence trace reports the total at a successful replay exit. -/
@[expose] def replayReports {State : Type} (layout : ReplayVisitLayout k) (width : ℕ)
    (machine : CountingAuxPDA k Bool Bool State) (start : AuxPDA.Cfg k Bool Bool State input)
    (target : ℕ) (indices : List ℕ) : Prop :=
  ∃ out, machine.runBranch start indices = some out ∧ out.Halted ∧
    out.tapes.workTapeSymbols layout.gate.status = some true ∧
    replayReadTotal layout width out = target

section ReplayTrace

variable {State : Type} {body : CountingAuxPDA k Bool Bool State} {tapes : GateVisitTapes k}
  {C : LayeredSemiUnboundedCircuit (Fin N)} [DecidableRel C.orChild] {w : Fin N → ℕ}
  {ready : AuxPDA.Cfg k Bool Bool State input → List (Fin N) → ℕ → Prop}

-- Record the exact splitting of a successful native loop trace into the online visits.
private inductive NativeReplayTrace (body : CountingAuxPDA k Bool Bool State)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild] (w : Fin N → ℕ)
    (ready : AuxPDA.Cfg k Bool Bool State input → List (Fin N) → ℕ → Prop) :
    AuxPDA.Cfg k Bool Bool State input → List (Fin N) → ℕ → List (Option (Fin N)) → List ℕ →
      AuxPDA.Cfg k Bool Bool State input → ℕ → Prop
  | done {cfg weight} (h : ready cfg [] weight) :
      NativeReplayTrace body C w ready cfg [] weight [] [0] cfg weight
  | visit {cfg mid final g pending next weight total choice rest before after}
      (h : ready cfg (g :: pending) weight)
      (hstep : replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next)
      (hrun : body.runBranch (Loop.enter body cfg) before = some mid) (hh : mid.Halted)
      (tail : NativeReplayTrace body C w ready mid next (weight + w g) rest after final total) :
      NativeReplayTrace body C w ready cfg (g :: pending) weight (choice :: rest)
        (0 :: (before ++ after)) final total

private theorem NativeReplayTrace.of_online
    (hvisit : ∀ cfg g pending weight choice next, ready cfg (g :: pending) weight →
      replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next →
        ∃ indices out, body.runBranch (Loop.enter body cfg) indices = some out ∧
          out.Halted ∧ ready out next (weight + w g))
    {cfg pending visits fuel weight total} (hcfg : ready cfg pending weight)
    (htrace : C.replayOnlineFrom w fuel pending visits weight = some total) :
    ∃ indices final, NativeReplayTrace body C w ready cfg pending weight visits indices
      final total := by
  have hdone (budget c choices value) (hc : ready c [] value)
      (ht : C.replayOnlineFrom w budget [] choices value = some total) :
      ∃ indices final, NativeReplayTrace body C w ready c [] value choices indices final total := by
    cases choices with
    | nil =>
      have he : value = total := by cases budget <;> simpa [replayOnlineFrom] using ht
      subst total
      exact ⟨[0], c, .done hc⟩
    | cons choice rest => cases budget <;> simp [replayOnlineFrom] at ht
  induction fuel generalizing cfg pending visits weight with
  | zero =>
    cases pending with
    | nil => exact hdone 0 cfg visits weight hcfg htrace
    | cons g rest => cases visits <;> simp [replayOnlineFrom] at htrace
  | succ fuel ih =>
    cases pending with
    | nil => exact hdone _ cfg visits weight hcfg htrace
    | cons g pending =>
      obtain ⟨choice, rest, next, rfl, hstep, htail⟩ := replayOnlineFrom_cons_some w htrace
      obtain ⟨before, mid, hr, hh, hmid⟩ := hvisit cfg g pending weight choice next hcfg hstep
      obtain ⟨after, final, h⟩ := ih hmid htail
      exact ⟨0 :: (before ++ after), final, .visit hcfg hstep hr hh h⟩

private theorem NativeReplayTrace.runBranch
    (hready : ∀ cfg pending weight, ready cfg pending weight →
      cfg.stack = pendingGateBits pending ∧ cfg.tapes.workTapeSymbols tapes.status = some true)
    {cfg pending weight visits indices final total}
    (h : NativeReplayTrace body C w ready cfg pending weight visits indices final total) :
    (body.repeatWhile (replayLoopGuard tapes)).runBranch (Loop.check cfg) indices =
      some (Loop.finish final) ∧ ready final [] total := by
  induction h with
  | @done cfg weight h =>
    have hs : Loop.test (replayLoopGuard tapes) cfg = false := Bool.eq_false_iff.mpr fun ht =>
      ((replayLoopGuard_test_eq_true tapes cfg).mp ht).2 (hready cfg [] weight h).1
    exact ⟨Loop.runBranch_done body (replayLoopGuard tapes) cfg hs, h⟩
  | @visit cfg mid final g pending next weight total choice rest before after h _ hr hh _ ih =>
    obtain ⟨hs, hf⟩ := hready cfg (g :: pending) weight h
    have hg : Loop.test (replayLoopGuard tapes) cfg = true :=
      (replayLoopGuard_test_eq_true tapes cfg).mpr ⟨hf, by simp [hs]⟩
    exact ⟨(Loop.runBranch_iteration body (replayLoopGuard tapes) hg hr hh after).trans ih.1,
      ih.2⟩

private theorem NativeReplayTrace.of_success
    (hready : ∀ cfg pending weight, ready cfg pending weight →
      cfg.stack = pendingGateBits pending ∧ cfg.tapes.workTapeSymbols tapes.status = some true)
    (hsound : ∀ cfg g pending weight, ready cfg (g :: pending) weight → ∀ indices out,
      body.runBranch (Loop.enter body cfg) indices = some out → out.Halted →
      out.tapes.workTapeSymbols tapes.status = some true →
        ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending =
          some next ∧ ready out next (weight + w g))
    {cfg pending weight indices out} (hcfg : ready cfg pending weight)
    (hr : (body.repeatWhile (replayLoopGuard tapes)).runBranch (Loop.check cfg) indices = some out)
    (hh : out.Halted) (hflag : out.tapes.workTapeSymbols tapes.status = some true) :
    ∃ visits final total, NativeReplayTrace body C w ready cfg pending weight visits indices
      final total ∧ Loop.finish final = out := by
  generalize hn : indices.length = n
  induction n using Nat.strong_induction_on generalizing cfg pending weight indices with
  | ind n ih =>
    cases pending with
    | nil =>
      have hs : Loop.test (replayLoopGuard tapes) cfg = false := Bool.eq_false_iff.mpr fun ht =>
        ((replayLoopGuard_test_eq_true tapes cfg).mp ht).2 (hready cfg [] weight hcfg).1
      obtain ⟨rfl, hf⟩ := (Loop.runBranch_eq_some_iff_of_test_false body (replayLoopGuard tapes)
        cfg out hh indices hs).mp hr
      exact ⟨[], cfg, weight, .done hcfg, hf.symm⟩
    | cons g pending =>
      obtain ⟨hs, hf⟩ := hready cfg (g :: pending) weight hcfg
      have ht : Loop.test (replayLoopGuard tapes) cfg = true :=
        (replayLoopGuard_test_eq_true tapes cfg).mpr ⟨hf, by simp [hs]⟩
      obtain ⟨before, ⟨mid, after, rfl, hfirst, hhalt, hrest⟩, _⟩ :=
        (Loop.runBranch_eq_some_iff_of_test_true body (replayLoopGuard tapes)
          cfg out hh indices ht).mp hr
      have hm : mid.tapes.workTapeSymbols tapes.status = some true := by
        by_contra hbad
        have hf : Loop.test (replayLoopGuard tapes) mid = false := Bool.eq_false_iff.mpr fun ht =>
          hbad ((replayLoopGuard_test_eq_true tapes mid).mp ht).1
        obtain ⟨_, he⟩ := (Loop.runBranch_eq_some_iff_of_test_false body (replayLoopGuard tapes)
          mid out hh after hf).mp hrest
        rw [he] at hflag
        exact hbad hflag
      obtain ⟨choice, next, hstep, hnext⟩ := hsound cfg g pending weight hcfg before mid
        hfirst hhalt hm
      have hlt : after.length < n := by
        simp only [List.length_cons, List.length_append] at hn
        omega
      obtain ⟨visits, final, total, htail, he⟩ := ih after.length hlt hnext hrest rfl
      exact ⟨choice :: visits, final, total, .visit hcfg hstep hfirst hhalt htail, he⟩

private theorem NativeReplayTrace.online {cfg pending weight visits indices final total}
    (h : NativeReplayTrace body C w ready cfg pending weight visits indices final total)
    {fuel : ℕ} (hbound : C.pendingVisitBound pending ≤ fuel) :
    C.replayOnlineFrom w fuel pending visits weight = some total := by
  induction h generalizing fuel with
  | done => cases fuel <;> rfl
  | @visit cfg mid final g pending next weight total choice rest before after _ hstep _ _ _ ih =>
    cases fuel with
    | zero => exact ((C.pendingVisitBound_pos_cons g pending).not_ge hbound).elim
    | succ fuel =>
      simp only [replayOnlineFrom, hstep]
      exact ih (Nat.lt_succ_iff.mp ((C.pendingVisitBound_lt_of_replayGate hstep).trans_le hbound))

private theorem NativeReplayTrace.trace_eq
    (hunique : ∀ cfg g pending weight choice next, ready cfg (g :: pending) weight →
      replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next →
      ∀ before other mid mid',
        body.runBranch (Loop.enter body cfg) before = some mid → mid.Halted →
        ready mid next (weight + w g) →
        body.runBranch (Loop.enter body cfg) other = some mid' → mid'.Halted →
        ready mid' next (weight + w g) → other = before)
    {cfg pending weight visits indices other final final' total total'}
    (h : NativeReplayTrace body C w ready cfg pending weight visits indices final total)
    (h' : NativeReplayTrace body C w ready cfg pending weight visits other final' total') :
    other = indices := by
  have beginReady {cfg pending weight visits indices final total}
      (h : NativeReplayTrace body C w ready cfg pending weight visits indices final total) :
      ready cfg pending weight := by cases h <;> assumption
  induction h generalizing other final' total' with
  | done => cases h'; rfl
  | @visit cfg mid final g pending next weight total choice rest before after hc hs hr hh tail ih =>
    cases h' with
    | @visit _ mid' _ _ _ next' _ _ _ _ before' after' _ hs' hr' hh' tail' =>
      have he := Option.some.inj (hs'.symm.trans hs)
      subst next'
      have ht := hunique cfg g pending weight choice next hc hs before before' mid mid'
        hr hh (beginReady tail) hr' hh' (beginReady tail')
      subst before'
      have hm := Option.some.inj (hr'.symm.trans hr)
      subst mid'
      rw [ih tail']

end ReplayTrace

/-- Lift a successful online proof-tree replay to a native loop trace. The per-visit certificate
accounts for the stack update and addition of the gate weight to the live total. -/
private theorem replayLoop_runBranch_of_online {State : Type}
    (body : CountingAuxPDA k Bool Bool State) (tapes : GateVisitTapes k)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild] (w : Fin N → ℕ)
    (ready : AuxPDA.Cfg k Bool Bool State input → List (Fin N) → ℕ → Prop)
    (hready : ∀ cfg pending weight, ready cfg pending weight →
      cfg.stack = pendingGateBits pending ∧ cfg.tapes.workTapeSymbols tapes.status = some true)
    (hvisit : ∀ cfg g pending weight choice next, ready cfg (g :: pending) weight →
      replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next →
        ∃ indices out, body.runBranch (Loop.enter body cfg) indices = some out ∧
          out.Halted ∧ ready out next (weight + w g))
    {cfg : AuxPDA.Cfg k Bool Bool State input} {pending : List (Fin N)}
    {visits : List (Option (Fin N))} {fuel weight total : ℕ}
    (hcfg : ready cfg pending weight)
    (htrace : C.replayOnlineFrom w fuel pending visits weight = some total) :
    ∃ indices final, (body.repeatWhile (replayLoopGuard tapes)).runBranch
      (Loop.check cfg) indices = some (Loop.finish final) ∧ ready final [] total := by
  obtain ⟨indices, final, h⟩ := NativeReplayTrace.of_online hvisit hcfg htrace
  exact ⟨indices, final, h.runBranch hready⟩

/-- If a weight has just one online transcript, a replay loop with sound and complete
per-visit certificates has just one successful native trace returning that weight.
Each legal visit must have a unique native trace for its stack update, and the terminal
readout must agree with the accumulated weight in the ready invariant. -/
private theorem replayLoop_existsUnique_at_weight {State : Type}
    (body : CountingAuxPDA k Bool Bool State) (tapes : GateVisitTapes k)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild] (w : Fin N → ℕ)
    (ready : AuxPDA.Cfg k Bool Bool State input → List (Fin N) → ℕ → Prop)
    (readTotal : AuxPDA.Cfg k Bool Bool (Option State) input → ℕ)
    (hready : ∀ cfg pending weight, ready cfg pending weight →
      cfg.stack = pendingGateBits pending ∧ cfg.tapes.workTapeSymbols tapes.status = some true)
    (hread : ∀ cfg weight, ready cfg [] weight → readTotal (Loop.finish cfg) = weight)
    (hvisit : ∀ cfg g pending weight choice next, ready cfg (g :: pending) weight →
      replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next →
        ∃ indices out, body.runBranch (Loop.enter body cfg) indices = some out ∧
          out.Halted ∧ ready out next (weight + w g))
    (hsound : ∀ cfg g pending weight, ready cfg (g :: pending) weight → ∀ indices out,
      body.runBranch (Loop.enter body cfg) indices = some out → out.Halted →
      out.tapes.workTapeSymbols tapes.status = some true →
        ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending =
          some next ∧ ready out next (weight + w g))
    (hunique : ∀ cfg g pending weight choice next, ready cfg (g :: pending) weight →
      replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next →
      ∀ before other mid mid',
        body.runBranch (Loop.enter body cfg) before = some mid → mid.Halted →
        ready mid next (weight + w g) →
        body.runBranch (Loop.enter body cfg) other = some mid' → mid'.Halted →
        ready mid' next (weight + w g) → other = before)
    {cfg : AuxPDA.Cfg k Bool Bool State input} {pending : List (Fin N)} {weight target : ℕ}
    (hcfg : ready cfg pending weight)
    (hOnline : ∃! visits, C.replayOnlineFrom w (C.pendingVisitBound pending)
      pending visits weight = some target) :
    ∃! indices, ∃ out, (body.repeatWhile (replayLoopGuard tapes)).runBranch (Loop.check cfg)
        indices = some out ∧ out.Halted ∧ out.tapes.workTapeSymbols tapes.status = some true ∧
        readTotal out = target := by
  obtain ⟨visits, hv, huniqOnline⟩ := hOnline
  obtain ⟨indices, final, htrace⟩ := NativeReplayTrace.of_online hvisit hcfg hv
  obtain ⟨hr, hf⟩ := htrace.runBranch hready
  refine ⟨indices, ⟨Loop.finish final, hr, rfl, (hready final [] target hf).2,
    hread final target hf⟩, ?_⟩
  rintro other ⟨out, hrun, hh, hflag, htotal⟩
  obtain ⟨visits', final', total', htrace', he⟩ :=
    NativeReplayTrace.of_success hready hsound hcfg hrun hh hflag
  have hweight := hread final' total' (htrace'.runBranch hready).2
  rw [he, htotal] at hweight
  have honline := htrace'.online le_rfl
  rw [← hweight] at honline
  have hsame := huniqOnline visits' honline
  subst visits'
  exact htrace.trace_eq hunique htrace'

open MultiTapeTM in
/-- The native loop preserves the replay potential, runs within the common visit bounds,
and realizes the proof-tree weights from a single root. A unique minimum-weight tree
gives a unique successful native trace at its weight. -/
private theorem compiledReplayLoop_correct {kw ki ko count : ℕ} {Qw Qi Qo : Type}
    (weightTM : MultiTapeTM (kw + 1) Bool Qw) (kindTM : MultiTapeTM (ki + 1) Bool Qi)
    (orTM : MultiTapeTM (ko + 1) Bool Qo)
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (seed : List Bool) (w : Fin count → ℕ) (weightBound potential width : ℕ)
    (hweightBound : ∀ g, w g ≤ weightBound)
    (hwidth : ∀ n ≤ potential, (encReplayWeightState ⟨seed, n⟩).length ≤ width)
    (clockW spaceW clockI spaceI clockO spaceO : ℕ)
    (hweight : ∀ g n, n ≤ potential → n + w g ≤ potential →
      ReplayBufferedQuery weightTM input
        (encProd encBits encBits (finWord g, encReplayWeightState ⟨seed, n⟩))
        (encReplayWeightState ⟨seed, n + w g⟩) clockW spaceW)
    (hkind : ∀ g, ReplayBufferedQuery kindTM input (finWord g)
      (encGateKind encBits ((C.kind g).map fun child => (finWord child).reverse)) clockI spaceI)
    (hor : ∀ g (guess : List Bool), guess.length = count.size →
      ReplayBufferedQuery orTM input (encProd encBits encBits (finWord g, guess))
        (encSilentOption encBits (C.replayOrFrame g guess)) clockO spaceO)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (pending : List (Fin count)) (initialWeight : ℕ)
    (hcfg : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg pending ⟨seed, initialWeight⟩)
    (hpotential : initialWeight + C.pendingVisitBound pending * weightBound ≤ potential) :
    let layout := compiledReplayLayout kw ki ko
    let body := compiledReplayVisit weightTM kindTM orTM
    let start := ⟨cfg.tapes.withState (some body.q₀), cfg.stack⟩
    let loop := body.repeatWhile (replayLoopGuard layout.gate)
    let overhead := replayVisitOverhead kw ki ko count width
    let visitClock := clockW + clockI + clockO + overhead
    let radius := spaceW + spaceI + spaceO + overhead + 1
    let clock := C.pendingVisitBound pending * (visitClock + 1) + 1
    let success := replayReports layout width loop (Loop.check start)
    loop.HaltsWithin clock (Loop.check start) ∧
      (∀ p : loop.toAuxPDA.RunPath input, p.head = Loop.check start →
        p.space ≤ replayWorkTapes kw ki ko * (2 * radius + 1)) ∧
      (∀ indices out, loop.runBranch (Loop.check start) indices = some out → out.Halted →
        out.tapes.workTapeSymbols layout.gate.status = some true →
        ReplayVisitReady layout out ([] : List (Fin count))
          ⟨seed, replayReadTotal layout width out⟩ ∧
          replayReadTotal layout width out ≤ potential) ∧
      (∀ root, pending = [root] → initialWeight = 0 → ∀ target,
        (∃ p : ProofTree C root, p.weight w = target) ↔ ∃ indices, success target indices) ∧
      (∀ root, pending = [root] → initialWeight = 0 → ∀ p : ProofTree C root,
        IsMinOn (ProofTree.weight w) Set.univ p →
        (∀ q : ProofTree C root, IsMinOn (ProofTree.weight w) Set.univ q → q = p) →
        ∃! indices, success (p.weight w) indices) := by
  intro layout body start loop overhead visitClock radius clock success
  let online (target : ℕ) (visits : List (Option (Fin count))) :=
    C.replayOnlineFrom w (C.pendingVisitBound pending) pending visits initialWeight = some target
  let ready := (fun {S : Type} (_ : CountingAuxPDA (replayWorkTapes kw ki ko) Bool Bool S) =>
    fun (c : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input) p n =>
      ReplayVisitReady layout c p ⟨seed, n⟩ ∧
        n + C.pendingVisitBound p * weightBound ≤ potential) body
  let stateReady c p := ∃ n, ready c p n
  have hstart : ready start pending initialWeight := ⟨hcfg.withState _, hpotential⟩
  have hradius : 1 ≤ radius := Nat.le_add_left 1 _
  have hready c p n (h : ready c p n) :=
    And.intro h.1.stack_eq h.1.success
  have hread c n (h : ready c [] n) : replayReadTotal layout width (Loop.finish c) = n :=
    replayReadTotal_of_weightWord layout width (Loop.finish c) ⟨seed, n⟩ h.1.weight_word
      (hwidth n (by have := h.2; omega))
  have hvisit c g p n (h : ready c (g :: p) n) :
      body.HaltsWithin visitClock (Loop.enter body c) ∧
      (∀ indices out, body.runBranch (Loop.enter body c) indices = some out → ∀ i,
        |out.tapes.workTapePos i| ≤ (radius : ℤ)) ∧
      ReplayVisitCorrect layout body (Loop.enter body c) C g p ⟨seed, n + w g⟩ := by
    let unit : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input :=
      ⟨c.tapes.withState (some ()), c.stack⟩
    have hunit : ReplayVisitReady layout unit (g :: p) ⟨seed, n⟩ := h.1.withState _
    have hn : n ≤ potential := by have := h.2; omega
    have hw : n + w g ≤ potential := by
      have hpositive := C.pendingVisitBound_pos_cons g p
      have hcost := Nat.mul_le_mul_right weightBound (show 1 ≤ C.pendingVisitBound (g :: p)
        from hpositive)
      rw [Nat.one_mul] at hcost
      have := hweightBound g
      have := h.2
      omega
    obtain ⟨ht, hp, hc⟩ := compiledReplayVisit_correct weightTM kindTM orTM C g p
      ⟨seed, n⟩ ⟨seed, n + w g⟩ clockW spaceW clockI spaceI clockO spaceO
      (hweight g n hn hw) (hkind g) (hor g) unit hunit rfl
    obtain ⟨hclock, hspace⟩ := compiledReplayVisitBounds_le (kw := kw) (ki := ki) (ko := ko)
      g (C.kind g) _ _ (hwidth n hn) (hwidth (n + w g) hw)
      clockW spaceW clockI spaceI clockO spaceO
    exact ⟨ht.mono hclock, fun indices out hr i =>
      (hp indices out hr i).trans (Int.ofNat_le.mpr (hspace.trans (Nat.le_succ _))), hc⟩
  have hsound c g p n (h : ready c (g :: p) n) indices out
      (hr : body.runBranch (Loop.enter body c) indices = some out) (hh : out.Halted)
      (hf : out.tapes.workTapeSymbols layout.gate.status = some true) :
      ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice p =
        some next ∧ ready out next (n + w g) := by
    obtain ⟨choice, next, hs, hv⟩ := (hvisit c g p n h).2.2.sound indices out hr hh hf
    exact ⟨choice, next, hs, hv,
      (C.replayWeightPotential_le_of_replayGate hs n (w g) weightBound (hweightBound g)).trans h.2⟩
  have hcomplete c g p n choice next (h : ready c (g :: p) n)
      (hs : replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice p = some next) :
      ∃! indices, ∃ out, body.runBranch (Loop.enter body c) indices = some out ∧
        out.Halted ∧ ready out next (n + w g) := by
    obtain ⟨indices, ⟨out, hr, hh, hv⟩, hu⟩ := (hvisit c g p n h).2.2.complete choice next hs
    exact ⟨indices, ⟨out, hr, hh, hv,
      (C.replayWeightPotential_le_of_replayGate hs n (w g) weightBound (hweightBound g)).trans h.2⟩,
      fun other ⟨endCfg, hrun, hhalt, hvalid⟩ => hu other ⟨endCfg, hrun, hhalt, hvalid.1⟩⟩
  have hstate c p : stateReady c p →
      c.stack = pendingGateBits p ∧ c.tapes.workTapeSymbols layout.gate.status = some true :=
    fun ⟨n, hn⟩ => hready c p n hn
  have hstateStep c g p (h : stateReady c (g :: p)) indices out
      (hr : body.runBranch (Loop.enter body c) indices = some out) (hh : out.Halted) :
      out.tapes.workTapeSymbols layout.gate.status ≠ some true ∨
        ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice p =
          some next ∧ stateReady out next := by
    by_cases hf : out.tapes.workTapeSymbols layout.gate.status = some true
    · obtain ⟨n, hn⟩ := h
      obtain ⟨choice, next, hs, hv⟩ := hsound c g p n hn indices out hr hh hf
      exact Or.inr ⟨choice, next, hs, n + w g, hv⟩
    · exact Or.inl hf
  refine ⟨replayLoop_haltsWithin body layout.gate C stateReady hstate visitClock
      (fun c g p ⟨n, hn⟩ => (hvisit c g p n hn).1) hstateStep start pending
      ⟨initialWeight, hstart⟩,
    fun path hhead => replayLoop_space_le body layout.gate stateReady radius hstate
      (fun _ _ ⟨_, hn⟩ i =>
        (compiledReplayLayout_ready_head_bound hn.1 i).trans (Int.ofNat_le.mpr hradius))
      (fun c g p ⟨n, hn⟩ indices out hr i => (hvisit c g p n hn).2.1 indices out hr i)
      (fun c g p h indices out hr hh =>
        (hstateStep c g p h indices out hr hh).imp_right fun ⟨_, next, _, hv⟩ => ⟨next, hv⟩)
      start pending ⟨initialWeight, hstart⟩ path hhead,
    fun indices out hr hh hf => by
      obtain ⟨_, final, total, htrace, he⟩ :=
        NativeReplayTrace.of_success hready hsound hstart hr hh hf
      have hfinal := (htrace.runBranch hready).2
      rw [← he, hread final total hfinal]
      exact ⟨hfinal.1.withState _, (Nat.le_add_right _ _).trans hfinal.2⟩,
    fun root hroot hzero target => ?_,
    fun root hroot hzero p hp hu => replayLoop_existsUnique_at_weight body layout.gate C w ready
      (replayReadTotal layout width) hready hread
      (fun c g p n choice next h hs => (hcomplete c g p n choice next h hs).exists) hsound
      (fun c g p n choice next h hs _ _ mid mid' hb hh hm ho hh' hm' =>
        (hcomplete c g p n choice next h hs).unique ⟨mid', ho, hh', hm'⟩ ⟨mid, hb, hh, hm⟩)
      hstart (by simpa only [online, hroot, hzero] using p.existsUnique_online_min w hp hu)⟩
  refine (show (∃ visits, online target visits) ↔ ∃ p : ProofTree C root, p.weight w = target by
    simpa only [online, hroot, hzero] using
      C.exists_replayOnlineFrom_singleton_iff w root target).symm.trans
    ⟨fun ⟨visits, hv⟩ => by
      obtain ⟨indices, final, hr, hf⟩ := replayLoop_runBranch_of_online body layout.gate C w ready
        hready (fun c g p n choice next h hs => (hcomplete c g p n choice next h hs).exists)
        hstart hv
      exact ⟨indices, Loop.finish final, hr, rfl, (hready final [] target hf).2,
        hread final target hf⟩,
     fun ⟨_, out, hr, hh, hf, ht⟩ => by
      obtain ⟨visits, final, total, htrace, he⟩ :=
        NativeReplayTrace.of_success hready hsound hstart hr hh hf
      have htotal := hread final total (htrace.runBranch hready).2
      rw [he, ht] at htotal
      exact ⟨visits, htotal ▸ htrace.online le_rfl⟩⟩

open MultiTapeTM in
/-- Push the root from its prepared word before replay. This deterministic prefix preserves
each successful trace of the loop and adds only the cost of pushing and rewinding the word. -/
private theorem startReplayStack_seq_correct {State : Type}
    (layout : ReplayVisitLayout k) (width : ℕ)
    (loop : CountingAuxPDA k Bool Bool State)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (root : Fin N) (weight : ReplayWeightState)
    (ready : ReplayVisitReady layout cfg ([] : List (Fin N)) weight)
    (hstate : cfg.tapes.state = some ())
    (hframe : cfg.tapes.workTapes layout.gate.frame = tapeOfList (finWord root).reverse)
    (hentry : ∀ i, |cfg.tapes.workTapePos i| ≤ 1)
    (clock space potential : ℕ) :
    let prep := startReplayStack layout.gate.frame
    let first := Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg
    let middle : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input :=
      ⟨cfg.tapes.withState none, pendingGateBits [root]⟩
    let loopEntry := Sequential.start loop middle
    let prepClock := 2 * N.size + 3
    let whole := prep.seq loop
    let start := Sequential.left loop first
    loop.HaltsWithin clock loopEntry →
    (∀ p : loop.toAuxPDA.RunPath input, p.head = loopEntry → p.space ≤ space) →
    (∀ indices out, loop.runBranch loopEntry indices = some out → out.Halted →
        out.tapes.workTapeSymbols layout.gate.status = some true →
        ReplayVisitReady layout out ([] : List (Fin N))
          ⟨weight.seed, replayReadTotal layout width out⟩ ∧
          replayReadTotal layout width out ≤ potential) →
    ∃ before, whole.HaltsWithin (prepClock + clock) start ∧
      (∀ p : whole.toAuxPDA.RunPath input, p.head = start →
        p.space ≤ k * (2 * max (1 + prepClock) (1 + space) + 1)) ∧
      (∀ indices out, whole.runBranch start indices = some out → out.Halted →
        out.tapes.workTapeSymbols layout.gate.status = some true →
        ReplayVisitReady layout out ([] : List (Fin N))
          ⟨weight.seed, replayReadTotal layout width out⟩ ∧
          replayReadTotal layout width out ≤ potential) ∧
      ∀ target indices, replayReports layout width whole start target indices ↔
        ∃ after, indices = before ++ after ∧ replayReports layout width loop loopEntry target after
    := by
  intro prep first middle loopEntry prepClock whole start hclock hspace hready
  obtain ⟨hc, ⟨before, hrun, hu⟩, _⟩ :=
    startReplayStack_runBranch layout cfg root weight ready hstate hframe
  change prep.runBranch first before = some middle at hrun
  change prep.HaltsWithin prepClock first at hc
  have hhalt : middle.Halted := rfl
  have hdet := startReplayStack_actions_length_le_one (input := input) layout.gate.frame
  have hprefix indices out (hr : prep.runBranch first indices = some out) (hh : out.Halted) :
      indices = before ∧ out = middle := by
    have he := runBranch_unique_of_actions_length_le_one prep hdet hr hrun hh hhalt
    exact ⟨he, Option.some.inj ((he ▸ hr).symm.trans hrun)⟩
  have hloopPos indices out (hr : loop.runBranch loopEntry indices = some out) (i : Fin k) :
      |out.tapes.workTapePos i| ≤ ((1 + space : ℕ) : ℤ) := by
    have hmove := loop.abs_workTapePos_sub_le_of_space_le hspace hr i
    have htriangle := abs_add_le (out.tapes.workTapePos i - loopEntry.tapes.workTapePos i)
      (loopEntry.tapes.workTapePos i)
    rw [sub_add_cancel] at htriangle
    have hstart : |loopEntry.tapes.workTapePos i| ≤ 1 := hentry i
    push_cast
    omega
  let radius := max (1 + prepClock) (1 + space)
  have hsplit indices out (hr : whole.runBranch start indices = some out) (hh : out.Halted) :
      ∃ after final, indices = before ++ after ∧ loop.runBranch loopEntry after = some final ∧
        final.Halted ∧ Sequential.right final = out := by
    obtain ⟨b, m, after, final, heq, hb, hm, ha, hf, hout⟩ :=
      Sequential.exists_runBranch_split prep loop hr hh
    obtain ⟨rfl, rfl⟩ := hprefix b m hb hm
    exact ⟨after, final, heq, ha, hf, hout.symm⟩
  refine ⟨before,
    Sequential.haltsWithin_left prep loop hc fun _ _ hr hh => (hprefix _ _ hr hh).2 ▸ hclock,
    fun path hhead => whole.space_le_of_runBranch_headRadius path (fun _ => 0) radius
      fun indices out hr i => by
        rw [hhead] at hr
        simpa only [sub_zero] using Sequential.abs_workTapePos_le_of_deterministic_first prep loop
          hdet hrun hhalt (hc.length_le hrun) hentry hloopPos hr i,
    fun indices out hr hh hf => by
      obtain ⟨after, final, _, hrun, hhalt, rfl⟩ := hsplit indices out hr hh
      have h := hready after final hrun hhalt hf
      exact ⟨h.1.withState _, h.2⟩,
    fun target indices =>
      ⟨fun ⟨out, hr, hh, hflag, htotal⟩ => by
         obtain ⟨after, final, heq, hrun, hhalt, rfl⟩ := hsplit indices out hr hh
         exact ⟨after, heq, final, hrun, hhalt, hflag, htotal⟩,
       fun ⟨after, heq, final, hr, hh, hf, ht⟩ =>
         ⟨Sequential.right final, heq ▸ Sequential.runBranch_append prep loop hrun hhalt hr,
          Option.map_eq_none_iff.mpr hh, hf, ht⟩⟩⟩

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput in
/-- The compiler's logarithmic window and polynomial clock give one finite replay machine
for the family. The machine pushes the prepared root onto an empty stack. Its successful
traces give exactly the proof-tree weights, with one trace at a unique minimum. -/
theorem exists_compiledReplayRoot {A : Type} {encA : A ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (spaceWindow timeFactor timeDegree : ℕ) :
    let n (a : A) := (encA a).length
    let s (n : ℕ) := spaceWindow * (n.log2 + 1)
    let t (n : ℕ) := timeFactor * (n + 1) ^ timeDegree
    let count (n : ℕ) := compiledGateCount mStack mState k n (s n) (t n)
    let C (a : A) := compileAuxPDA M eStack eState (encA a) (s (n a)) (t (n a))
    let depth := depthConstant timeFactor timeDegree
    let visits (n : ℕ) := (2 * (count n + 1)) ^ (2 * depth + 2)
    let weightBound (n : ℕ) := generatedGateWeightBound (count n) (depth * ((count n).log2 + 1))
    let potential (n : ℕ) := visits n * weightBound n
    let width (n : ℕ) := replayWeightWordWidth (count n) (potential n)
    ∃ (tapes : ℕ) (Q : Type) (_ : Finite Q) (layout : ReplayVisitLayout tapes)
      (machine : CountingAuxPDA tapes Bool Bool Q)
      (clock : ℕ → ℕ) (spaceFactor : ℕ),
      Cslib.PolynomiallyBounded clock ∧
      (∀ i, |layout.origin i| ≤ 1) ∧
      ∀ a (root : Fin (count (n a)))
        (seed : Fin (Cslib.Code.JustesenFamily.codeLength (count (n a)) 0) → Bool)
        (cfg : AuxPDA.Cfg tapes Bool Bool Unit (encA a)),
        ReplayVisitReady layout cfg ([] : List (Fin (count (n a)))) ⟨List.ofFn seed, 0⟩ →
        cfg.tapes.state = some () →
        cfg.tapes.workTapes layout.gate.frame = tapeOfList (finWord root).reverse →
        let start : AuxPDA.Cfg tapes Bool Bool Q (encA a) :=
          ⟨cfg.tapes.withState (some machine.q₀), cfg.stack⟩
        let w := (C a).generatedGateWeight seed
        let success := replayReports layout (width (n a)) machine start
        machine.HaltsWithin (clock (n a)) start ∧
          (∀ path : machine.toAuxPDA.RunPath (encA a), path.head = start →
            path.space ≤ spaceFactor * ((n a).log2 + 1)) ∧
          (∀ indices out, machine.runBranch start indices = some out → out.Halted →
            out.tapes.workTapeSymbols layout.gate.status = some true →
            ReplayVisitReady layout out ([] : List (Fin (count (n a))))
              ⟨List.ofFn seed, replayReadTotal layout (width (n a)) out⟩ ∧
              replayReadTotal layout (width (n a)) out ≤ potential (n a)) ∧
          (∀ target, (∃ p : ProofTree (C a) root, p.weight w = target) ↔
            ∃ indices, success target indices) ∧
          (∀ p : ProofTree (C a) root, IsMinOn (ProofTree.weight w) Set.univ p →
            (∀ q : ProofTree (C a) root, IsMinOn (ProofTree.weight w) Set.univ q → q = p) →
            ∃! indices, success (p.weight w) indices) := by
  classical
  intro n s t count C depth visits weightBound potential width
  obtain ⟨hs, ht⟩ := compileAuxPDA_window_clock_inSpace encA spaceWindow timeFactor timeDegree
  have hradius : (fun a => s (n a)) ≼ (fun a => (n a).log2 + 1) :=
    .of_le_linear spaceWindow 0 fun _ => by simp [s]
  let const := Cslib.PolynomiallyBounded.const
  have hcount : Cslib.PolynomiallyBounded count :=
    compileAuxPDA_gateCount_polynomiallyBounded mStack mState k spaceWindow timeFactor timeDegree
  have hbase : Cslib.PolynomiallyBounded (fun n => 2 * (count n + 1)) :=
    (const 2).mul (hcount.add (const 1))
  have hV : Cslib.PolynomiallyBounded visits := hbase.pow _
  have hdepth (a : A) (g : Fin (count (n a))) :
      (C a).andLevel g ≤ depth * ((count (n a)).log2 + 1) :=
    compileAuxPDA_andLevel_le_log_gateCount M eStack eState (encA a) _ _ timeFactor timeDegree
      le_rfl g
  have hvisits (a : A) (g : Fin (count (n a))) : (C a).pendingVisitBound [g] ≤ visits (n a) :=
    (C a).pendingVisitBound_singleton_le_of_andLevel_le g (count (n a)) depth (hdepth a g)
  obtain ⟨D, hD⟩ := generatedGateWeightBound_le_poly depth
  have hPotentialPoly : Cslib.PolynomiallyBounded potential :=
    hV.mul ((hbase.pow D).mono_of_le fun m => hD (count m) _ (by rw [← Nat.log2_eq_log_two]))
  obtain ⟨gateLog, hgateLog⟩ := hcount.exists_clog_le_mul_log
  obtain ⟨potentialLog, hpotentialLog⟩ := hPotentialPoly.exists_clog_le_mul_log
  have sizeBound (f : ℕ → ℕ) (d : ℕ) (hf : ∀ m, Nat.clog 2 (f m) ≤ d * (Nat.log 2 m + 1)) (m : ℕ) :
      (f m).log2 + 1 ≤ (d + 1) * (m.log2 + 1) := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add ((Nat.log_le_clog 2 (f m)).trans (hf m)) (Nat.succ_pos _)
  have bitSizeBound (f : ℕ → ℕ) (d : ℕ) (hf : ∀ m, Nat.clog 2 (f m) ≤ d * (Nat.log 2 m + 1))
      (m : ℕ) : (f m).size ≤ (d + 1) * (m.log2 + 1) := by
    have h := Nat.size_le_log_two_add_one (f m)
    rw [← Nat.log2_eq_log_two] at h
    exact h.trans (sizeBound f d hf m)
  let gateFactor := gateLog + 1
  let wordFactor := 2 * (268435456 * gateFactor) + 1 + (potentialLog + 1)
  have hgate (a : A) : (count (n a)).size ≤ gateFactor * ((n a).log2 + 1) :=
    bitSizeBound count gateLog hgateLog (n a)
  have hwidth (a : A) : width (n a) ≤ wordFactor * ((n a).log2 + 1) := by
    have h1 : Cslib.Code.JustesenFamily.codeLength (count (n a)) 0 ≤
        268435456 * ((count (n a)).log2 + 1) := by
      simpa only [Nat.zero_add, Nat.mul_one, ← Nat.log2_eq_log_two] using
        (Cslib.Code.JustesenFamily.codeLength_bounds (count (n a)) 0).2
    have hseed := h1.trans (Nat.mul_le_mul_left _ (sizeBound count gateLog hgateLog (n a)))
    rw [← Nat.mul_assoc] at hseed
    have htot := bitSizeBound potential potentialLog hpotentialLog (n a)
    have hL : 1 ≤ (n a).log2 + 1 := Nat.succ_pos _
    dsimp only [width, replayWeightWordWidth, wordFactor, gateFactor]
    nlinarith
  obtain ⟨kw, Qw, fQw, weightTM, Bw, dw, Ww, runW⟩ :=
    exists_replayBufferedQuery_of_budget encReplayWeightQuery encA encReplayWeightState
      (fun a => s (n a)) (fun a => t (n a)) hs ht hradius (2 * gateFactor + wordFactor + 1)
      fun hctx hs' hr' ht' => compileAuxPDA_replayWeightAdvance_inSpace M eStack eState
        hctx hs' hr' ht'
  obtain ⟨ki, Qi, fQi, kindTM, Bi, di, Wi, runI⟩ :=
    exists_replayBufferedQuery_of_budget encBits encA (encGateKind encBits)
      (fun a => s (n a)) (fun a => t (n a)) hs ht hradius gateFactor
      fun hctx hs' hr' ht' => compileAuxPDA_replayGateKind_inSpace M eStack eState
        hctx hs' hr' ht'
  obtain ⟨ko, Qo, fQo, orTM, Bo, dO, Wo, runO⟩ :=
    exists_replayBufferedQuery_of_budget (encProd encBits encBits) encA (encSilentOption encBits)
      (fun a => s (n a)) (fun a => t (n a)) hs ht hradius (3 * gateFactor + 1)
      fun hctx hs' hr' ht' => compileAuxPDA_replayOrWords_inSpace M eStack eState
        hctx hs' hr' ht'
  let layout := compiledReplayLayout kw ki ko
  let body := compiledReplayVisit weightTM kindTM orTM
  let loop := body.repeatWhile (replayLoopGuard layout.gate)
  let machine := (startReplayStack layout.gate.frame).seq loop
  let cap := (350 + layout.scratch.length * 75 + replayWorkTapes kw ki ko * 3) *
    (gateFactor + wordFactor + 1)
  let visitClock (m : ℕ) :=
    Bw * (m + 1) ^ dw + Bi * (m + 1) ^ di + Bo * (m + 1) ^ dO + cap * (m.log2 + 1)
  let rootFactor := 2 * gateFactor + 3
  let loopClock (m : ℕ) := visits m * (visitClock m + 1) + 1
  let visitSpace := Ww + Wi + Wo + cap + 1
  let loopSpace := replayWorkTapes kw ki ko * (2 * visitSpace + 1)
  let rootRadius := 1 + max rootFactor loopSpace
  have hVisitClock : Cslib.PolynomiallyBounded visitClock :=
    ((((const Bw).mul ((Cslib.PolynomiallyBounded.id.add (const 1)).pow dw)).add
      ((const Bi).mul ((Cslib.PolynomiallyBounded.id.add (const 1)).pow di))).add
      ((const Bo).mul ((Cslib.PolynomiallyBounded.id.add (const 1)).pow dO))).add
        (Cslib.polynomiallyBounded_mul_log2_add_one cap)
  have : (fun {S : Type} (_ : CountingAuxPDA _ Bool Bool S) => Finite S) body :=
    compiledReplayVisit_finite weightTM kindTM orTM
  have finiteMachine : (fun {S : Type} (_ : CountingAuxPDA _ Bool Bool S) => Finite S) machine := by
    change Finite ((Unit ⊕ RewindWorkState) ⊕ Option _)
    infer_instance
  refine ⟨_, _, finiteMachine, layout, machine,
    fun m => rootFactor * (m.log2 + 1) + loopClock m,
    replayWorkTapes kw ki ko * (2 * rootRadius + 1),
    (Cslib.polynomiallyBounded_mul_log2_add_one rootFactor).add
      ((hV.mul (hVisitClock.add (const 1))).add (const 1)),
    compiledReplayLayout_origin_le kw ki ko, ?_⟩
  intro a root seed cfg hcfg hstate hframe start w success
  let L := (n a).log2 + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hOverhead : replayVisitOverhead kw ki ko (count (n a)) (width (n a)) ≤ cap * L := by
    dsimp only [replayVisitOverhead, cap]
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have hg := hgate a
    have hw := hwidth a
    dsimp only [L] at *
    nlinarith
  have hscale (x y : ℕ) (h : x ≤ y * L) :
      replayWorkTapes kw ki ko * (2 * x + 1) ≤ replayWorkTapes kw ki ko * (2 * y + 1) * L := by
    calc replayWorkTapes kw ki ko * (2 * x + 1)
        ≤ replayWorkTapes kw ki ko * (2 * (y * L) + L) := by gcongr
      _ = replayWorkTapes kw ki ko * (2 * y + 1) * L := by ring
  let weight : ReplayWeightState := ⟨List.ofFn seed, 0⟩
  let loopCfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit (encA a) :=
    ⟨cfg.tapes.withState (some ()), pendingGateBits [root]⟩
  have hLoopEntry : Sequential.start loop
      (⟨cfg.tapes.withState none, pendingGateBits [root]⟩ :
        AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool (Unit ⊕ RewindWorkState) (encA a)) =
      Loop.check ⟨loopCfg.tapes.withState (some body.q₀), loopCfg.stack⟩ := by
    refine AuxPDA.Cfg.ext (Cfg.ext ?_ rfl rfl rfl rfl) rfl
    change some loop.q₀ = some none
    simp only [loop, repeatWhile_q₀]
  obtain ⟨halt, space, readyOut, reports, unique⟩ := compiledReplayLoop_correct weightTM kindTM orTM
    (C a) (List.ofFn seed) w (weightBound (n a)) (potential (n a)) (width (n a))
    (fun g => ((C a).generatedGateWeight_lt_bound seed g (hdepth a g)).le)
    (fun _ h => length_encReplayWeightState_le seed h)
    (Bw * (n a + 1) ^ dw) (Ww * L) (Bi * (n a + 1) ^ di) (Wi * L) (Bo * (n a + 1) ^ dO) (Wo * L)
    (fun g total ht₀ _ m lay tps hds stk => by
      have h1 := hgate a
      have h2 := (length_encReplayWeightState_le seed ht₀).trans (hwidth a)
      simpa only [C, w, L, n, encReplayWeightQuery, encProd_apply, encBits_apply,
        replayWeightAdvance_binaryWord] using
        runW (finWord g, ⟨List.ofFn seed, total⟩) a (by
          simp only [encReplayWeightQuery, length_encProd, encBits_apply, length_finWord,
            Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
          dsimp only [count, n, L] at h1 h2 ⊢
          omega) lay tps hds stk)
    (fun g m lay tps hds stk => by
      simpa only [C, L, n, encBits_apply, replayGateKind_binaryWord] using
        runI (finWord g) a (by simpa only [encBits_apply, length_finWord] using hgate a)
          lay tps hds stk)
    (fun g guess hlen m lay tps hds stk => by
      have h1 := hgate a
      simpa only [C, L, n, replayOrWords_binaryWord] using
        runO (finWord g, guess) a (by
          dsimp only [count, n, L] at h1 hlen ⊢
          enc_len [length_finWord, hlen, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]) lay tps hds stk)
    loopCfg [root] 0
    ((startReplayStack_runBranch layout cfg root weight hcfg hstate hframe).2.2.withState _)
    ((Nat.zero_add _).symm ▸ Nat.mul_le_mul_right (weightBound (n a)) (hvisits a root))
  rw [← hLoopEntry] at halt space readyOut reports unique
  obtain ⟨before, hwholeClock, hwholeSpace, hwholeReady, htrace⟩ := startReplayStack_seq_correct
    layout (width (n a)) loop cfg root weight hcfg hstate hframe
    (compiledReplayLayout_ready_head_bound hcfg) (loopClock (n a)) (loopSpace * L)
    (potential (n a))
    (halt.mono (Nat.add_le_add_right (Nat.mul_le_mul (hvisits a root)
      (Nat.add_le_add_right (Nat.add_le_add_left hOverhead _) 1)) 1))
    (fun path hhead => (space path hhead).trans
      (hscale _ visitSpace (by dsimp only [visitSpace]; nlinarith)))
    readyOut
  have hentry : Sequential.left loop (Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg) =
      start := by
    simp only [start, machine, startReplayStack, Sequential.left, seq_q₀, Turing.Cfg.mapState,
      Cfg.withState, hstate, Option.elim_some]
  rw [hentry] at hwholeClock hwholeSpace hwholeReady htrace
  refine ⟨hwholeClock.mono (Nat.add_le_add_right (by
      have := hgate a
      dsimp only [rootFactor, L]
      nlinarith) _),
    fun path hhead => (hwholeSpace path hhead).trans (hscale _ rootRadius (by
      have hm1 := Nat.mul_le_mul_right L (le_max_left rootFactor loopSpace)
      have hm2 := Nat.mul_le_mul_right L (le_max_right rootFactor loopSpace)
      have := hgate a
      dsimp only [rootRadius, rootFactor, L] at hm1 hm2 ⊢
      exact max_le (by nlinarith) (by nlinarith))),
    hwholeReady,
    fun target => (reports root rfl rfl target).trans
      ⟨fun ⟨indices, hi⟩ => ⟨before ++ indices, (htrace target _).mpr ⟨indices, rfl, hi⟩⟩,
       fun ⟨indices, hi⟩ =>
         let ⟨rest, _, hr⟩ := (htrace target indices).mp hi
         ⟨rest, hr⟩⟩,
    fun p hp hu => by
      obtain ⟨indices, hi, huniq⟩ := unique root rfl rfl p hp hu
      exact ⟨before ++ indices, (htrace (p.weight w) _).mpr ⟨indices, rfl, hi⟩,
        fun other ho => let ⟨rest, he, hr⟩ := (htrace (p.weight w) other).mp ho
          he ▸ congrArg (before ++ ·) (huniq rest hr)⟩⟩

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
