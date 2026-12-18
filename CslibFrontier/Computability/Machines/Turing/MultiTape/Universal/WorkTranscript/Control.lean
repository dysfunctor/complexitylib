/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Lookup
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.AppendOutput
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.InputHead
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
import Mathlib.Tactic.FinCases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.SpaceBudget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.StepMachineCompiler
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OnWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputHead
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Transition lookup for a transcript control pass

The control pass has the current state, a bounded observation from the physical input
cursor, and the guessed work-symbol vector. Its transition request contains only the
description and these local values. In particular it contains neither the input word
nor the work-tape contents accumulated during the run.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open ComputableInOWithOutput

/-- A request contains the framed description followed by the transition key. -/
public abbrev eLookupRequest : Desc × Key ↪ List Bool := encProd eDesc eKey

private theorem lookupRequest_inO :
    ComputableInOWithOutput lookupAction eLookupRequest (encOption eAct)
      (fun r => ((eLookupRequest r).length + 1) ^ 3) (fun r => (eLookupRequest r).length) :=
  lookupAction_inO (ComputableInDegree.fst eDesc eKey).inO_one
    (ComputableInDegree.snd eDesc eKey).inO_one

/-- If the active state and guessed reads fit the description, the packed request length is
bounded by the description alone. The guess count is limited to the declared tape count. -/
public theorem length_lookupRequest_le (d : Desc) (q : ℕ) (inp : Option ℕ)
    (work : List (Option ℕ))
    (hq : q ≤ descLen d) (hi : inp.getD 0 ≤ descLen d + 1)
    (hn : work.length ≤ d.tapes) (hw : ∀ o ∈ work, o.getD 0 ≤ descLen d + 1) :
    (eLookupRequest (d, ⟨q, inp, work⟩)).length + 1 ≤ 8 * (descLen d + 1) ^ 2 := by
  have hni := length_eSym_le hi
  have hn' := hn.trans (tapes_le d)
  have hc := (length_cells_le hw).trans (Nat.mul_le_mul_right _ hn')
  simp only [eLookupRequest, length_encProd, eKey_apply, encUnary_apply,
    List.length_replicate, descLen] at *
  nlinarith

private def bitSymbolWord : Transducer Bool (Option Bool) where
  q₀ := none
  step
    | none, present => (some present, if present then [true] else [])
    | some present, value => (some present, if present && value then [true] else [])
  final _ := []
  length_step_le := by
    rintro (_ | present) value
    · cases value <;> decide
    · cases present <;> cases value <;> decide
  length_final_le _ := by decide

private theorem bitSymbolWord_run (a : Option Bool) :
    bitSymbolWord.run none (peekWord a) = eSym (a.map eBit) := by
  cases a with
  | none => rfl
  | some a => cases a <;> rfl

/-- Read the input bit at the current cursor and prepare its unary optional-symbol code.
Tape one holds a two-cell observation buffer. Tapes zero and two start blank, and tape
zero receives the key field. -/
public noncomputable def sampleLookupBit :=
  (peekInput.extendTapes (tapeEmb (1 : Fin 3))).seq
    (bitSymbolWord.projectWorkWord true (Function.Embedding.refl (Fin 3)))

/-- Preparing the bit field takes constant time, including on both blank input endmarkers.
The input cursor does not move. -/
public theorem sampleLookupBit_run (x : List Bool) (p : Fin (x.length + 2))
    (saved : List Bool) (hs : saved.length = 2) :
    let symbol := Turing.MultiTapeTM.inputSymbolAt x p
    TransformsWordsAt sampleLookupBit x p.val p.val ![[], saved, []]
      ![eSym (symbol.map eBit), peekWord symbol, []] [] 26 30 := by
  intro symbol
  let ws : Fin 1 → List Bool := fun _ => saved
  let peeked : Fin 1 → List Bool := fun _ => peekWord symbol
  let mid : Fin 3 → List Bool := ![[], peekWord symbol, []]
  have hpeek : TransformsWordsAt peekInput x p.val p.val ws peeked [] 2 2 := by
    refine transformsTapesAt_peekInput.wordsAt (fun _ _ => hs.ge) ?_
    intro q q' v e hq ⟨hpos, hword, hout⟩
    have heq : q = p := Fin.ext hq
    subst q
    subst q'
    refine ⟨rfl, funext fun i => ?_, hout⟩
    rw [Fin.fin_one_eq_zero i]
    simpa [symbol, ws, peeked, List.drop_eq_nil_of_le hs.le] using hword
  have hpeek' : TransformsWordsAt (peekInput.extendTapes (tapeEmb (1 : Fin 3))) x
      p.val p.val ![[], saved, []] mid [] 2 4 := by
    refine hpeek.extendTapes (tapeEmb 1) (fun i => ?_) (fun i => ?_) (fun i hi => ?_)
    · fin_cases i
      rfl
    · fin_cases i
      rfl
    · fin_cases i
      · rfl
      · exact (hi ⟨0, rfl⟩).elim
      · rfl
  have hproject := bitSymbolWord.transformsWordsAt_projectWorkWord true
    (Function.Embedding.refl (Fin 3)) x p.val mid rfl rfl
  dsimp only at hproject
  change TransformsWordsAt _ _ _ _ _
    (Function.update mid 0 (bitSymbolWord.run none (peekWord symbol))) []
    (4 * (peekWord symbol).length + (bitSymbolWord.run none (peekWord symbol)).length + 14)
    (2 * (peekWord symbol).length + 2 * (bitSymbolWord.run none (peekWord symbol)).length + 18)
    at hproject
  rw [bitSymbolWord_run] at hproject
  have hmid : Function.update mid 0 (eSym (symbol.map eBit)) =
      ![eSym (symbol.map eBit), peekWord symbol, []] := by
    funext i
    fin_cases i <;> rfl
  rw [hmid] at hproject
  have hsize : (eSym (symbol.map eBit)).length ≤ 2 :=
    length_eSym_le (getD_map_eBit_le symbol)
  have hlen : (peekWord symbol).length = 2 := rfl
  exact (hpeek'.seq hproject).mono (by omega) (by omega)

private def requestTapes (i : Fin 4) : Fin 3 ↪ Fin 6 :=
  threeTapes (Fin.castAdd 2 i) 4 5
    (fun h => by have he := congrArg Fin.val h; have hi := i.isLt; simp at he; omega)
    (fun h => by have he := congrArg Fin.val h; have hi := i.isLt; simp at he; omega)
    (by decide)

private noncomputable abbrev appendRequestFrame (i : Fin 4) :=
  appendWorkField true (requestTapes i)

/-- Construct the lookup word from six work registers. The first four hold the
encoded description, state, input symbol, and read vector. The last two are blank.
The first three fields are framed, and the encoded read vector ends the word. -/
public noncomputable def prepareLookupRequest :=
  (appendRequestFrame 0).seq ((appendRequestFrame 1).seq
    ((appendRequestFrame 2).seq (appendWorkField false (requestTapes 3))))

/-- Separate local fields of a lookup request, a blank marker tape, and the packed prefix. -/
@[expose] public def requestWords (r : Desc × Key) (packed : List Bool) : Fin 6 → List Bool :=
  ![eDesc r.1, encUnary r.2.state, eSym r.2.input, encList eSym r.2.work, [], packed]

private theorem requestWords_update (r : Desc × Key) (v w : List Bool) :
    Function.update (requestWords r v) 5 w = requestWords r w := by
  funext i
  fin_cases i <;> simp [requestWords]

private theorem appendRequestFrame_run (r : Desc × Key) (x v : List Bool) (p : ℕ) (i : Fin 4) :
    let w := requestWords r [] (Fin.castAdd 2 i)
    TransformsWordsAt (appendRequestFrame i) x p p (requestWords r v)
      (requestWords r (v ++ delimit w)) []
      (6 * w.length + 2 * v.length + 16) (6 * w.length + 3 * v.length + 27) := by
  dsimp only
  let w := requestWords r [] (Fin.castAdd 2 i)
  have he : requestWords r v (requestTapes i 0) = w := by
    change requestWords r v (Fin.castAdd 2 i) = _
    fin_cases i <;> rfl
  have h := appendWorkField_run true (requestTapes i) x p (requestWords r v) rfl
  dsimp only at h
  rw [he] at h
  change TransformsWordsAt _ _ _ _ _ (Function.update (requestWords r v) 5 (v ++ delimit w))
    _ (4 * w.length + 2 * v.length + (delimit w).length + 15)
    (2 * w.length + 3 * v.length + 2 * (delimit w).length + 6 + 19) at h
  rw [requestWords_update] at h
  change TransformsWordsAt _ _ _ _ _ _ _ (6 * w.length + 2 * v.length + 16)
    (6 * w.length + 3 * v.length + 27)
  exact h.mono (by enc_len) (by enc_len)

/-- Preparing the request reads only these local fields. The input cursor stays in place
and the packed word is the existing lookup encoding. -/
public theorem prepareLookupRequest_run (r : Desc × Key) (x : List Bool) (p : ℕ) :
    let packed := eLookupRequest r
    TransformsWordsAt prepareLookupRequest x p p (requestWords r []) (requestWords r packed) []
      (100 * (packed.length + 1)) (100 * (packed.length + 1)) := by
  let desc := eDesc r.1
  let state := encUnary r.2.state
  let input := eSym r.2.input
  let work := encList eSym r.2.work
  let v₀ := delimit desc
  let v₁ := v₀ ++ delimit state
  let v₂ := v₁ ++ delimit input
  have hp : v₂ ++ work = eLookupRequest r := by
    simp only [v₂, v₁, v₀, List.append_assoc]
    rfl
  have h₀ := appendRequestFrame_run r x [] p 0
  have h₁ := appendRequestFrame_run r x v₀ p 1
  have h₂ := appendRequestFrame_run r x v₁ p 2
  have h₃ := appendWorkField_run false (requestTapes 3) x p (requestWords r v₂) rfl
  change TransformsWordsAt _ _ _ _ _ (Function.update (requestWords r v₂) 5 (v₂ ++ work)) _
    (4 * work.length + 2 * v₂.length + work.length + 15)
    (2 * work.length + 3 * v₂.length + 2 * work.length + 6 + 19) at h₃
  rw [requestWords_update, hp] at h₃
  have hlen := congrArg List.length hp
  change (v₂ ++ work).length = (eLookupRequest r).length at hlen
  refine (h₀.seq (h₁.seq (h₂.seq h₃))).mono ?_ ?_
  · change (6 * desc.length + 2 * ([] : List Bool).length + 16) +
      ((6 * state.length + 2 * v₀.length + 16) +
        ((6 * input.length + 2 * v₁.length + 16) +
          (4 * work.length + 2 * v₂.length + work.length + 15))) ≤ _
    enc_len [v₂, v₁, v₀, -length_encProd] at hlen ⊢
  · change (6 * desc.length + 3 * ([] : List Bool).length + 27) +
      ((6 * state.length + 3 * v₀.length + 27) +
        ((6 * input.length + 3 * v₁.length + 27) +
          (2 * work.length + 3 * v₂.length + 2 * work.length + 6 + 19))) ≤ _
    enc_len [v₂, v₁, v₀, -length_encProd] at hlen ⊢

/-- A fixed native lookup works on embedded work registers. The input cursor, work-head
positions and unselected tapes stay where they started. Only the response register changes.
When the read vector is bounded by the description, so are the time and space of the lookup,
regardless of the input word's length or the already accumulated transcript. -/
public theorem exists_lookupAction :
    ∃ scratch, ∀ {K : ℕ} (registers : Fin (scratch + 3) ↪ Fin K),
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State) (C : ℕ),
        ∀ (d : Desc) (q : ℕ) (inp : Option ℕ) (work : List (Option ℕ))
          {x : List Bool} (c : Cfg K Bool Unit x),
          q ≤ descLen d → work.length ≤ d.tapes →
          (∀ o ∈ work, o.getD 0 ≤ descLen d + 1) →
          (∀ i, c.workTapes (registers i) = tapeOfList (onWordsRegisters scratch
            (eLookupRequest (d, ⟨q, inp.map (min (descLen d + 1)), work⟩)) i)) →
          (∀ i, c.workTapePos (registers i) = 0) →
          let response := encOption eAct (lookupAction (d, ⟨q, inp, work⟩))
          let size := 8 * (descLen d + 1) ^ 2
          RunsBetween tm c
            { c with
              workTapes := Function.update c.workTapes (registers ((Fin.last scratch).castAdd 2))
                (tapeOfList response) }
            (C * (size ^ 3 + size + 1) + 6) ((3 * C + 2) * size + 3 * scratch + 18 + K) := by
  obtain ⟨b, ⟨k, State, _, tm, htm⟩, hsize⟩ := Internal.NormalForm.inO lookupRequest_inO
  let body := (tm.onWords true).freezeInput
  refine ⟨k, fun {K} e => ⟨_, inferInstance, body.extendTapes e, b, ?_⟩⟩
  intro d q inp work x c hq hn hw hwords hhead
  let clipped := inp.map (min (descLen d + 1))
  let r : Desc × Key := (d, ⟨q, clipped, work⟩)
  let response := encOption eAct (lookupAction (d, ⟨q, inp, work⟩))
  have heq : encOption eAct (lookupAction r) = response := by
    exact congrArg (encOption eAct) (lookupAction_clip d q inp work)
  have hrun := (htm r).runsBetween_onWords true e c hwords hhead
  rw [heq] at hrun
  have hclip : clipped.getD 0 ≤ descLen d + 1 := by
    cases inp with
    | none => exact Nat.zero_le _
    | some a => exact Nat.min_le_left _ _
  have hrequest := length_lookupRequest_le d q clipped work hq hclip hn hw
  change (eLookupRequest r).length + 1 ≤ _ at hrequest
  have hresp : response.length ≤ b * ((eLookupRequest r).length + 1) := by
    rw [← heq]
    exact hsize r
  let size := 8 * (descLen d + 1) ^ 2
  change _ ≤ size at hrequest
  have hp := Nat.pow_le_pow_left hrequest 3
  have hlen : (eLookupRequest r).length ≤ size := (Nat.le_succ _).trans hrequest
  have hlarge := Nat.mul_le_mul_left b hrequest
  have hsmall := hresp.trans hlarge
  refine hrun.mono ?_ ?_
  · have hh := Nat.mul_le_mul_left b (Nat.add_le_add_right hp 1)
    have h := Nat.add_le_add_right (Nat.add_le_add hh hsmall) 6
    convert h using 1
    ring
  · have h := Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add hlarge (Nat.mul_le_mul_left 2 hlen))
        (Nat.mul_le_mul_left 2 hsmall))
      (show 3 * k + 18 + (K - (k + 3)) ≤ 3 * k + 18 + K from Nat.add_le_add_left
        (Nat.sub_le _ _) _)
    change b * ((eLookupRequest r).length + 1) + 2 * (eLookupRequest r).length +
      2 * response.length + 3 * k + 18 + (K - (k + 3)) ≤
        (3 * b + 2) * size + 3 * k + 18 + K
    rw [show (3 * b + 2) * size = b * size + 2 * size + 2 * (b * size) by ring]
    omega

/-- Assemble the encoded local fields, then look up the transition using only their work
registers. Both stages preserve the input cursor, all work-head positions, and external output.
The final report charges time and visited cells only in terms of the description and ambient tape
count. The designated packing tape is shared with the lookup subroutine. -/
public theorem exists_lookupFromFields :
    ∃ scratch, ∀ {K : ℕ} (fields : Fin 6 ↪ Fin K) (registers : Fin (scratch + 3) ↪ Fin K),
      registers (Fin.natAdd (scratch + 1) (0 : Fin 2)) = fields 5 →
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State) (C : ℕ),
        ∀ (d : Desc) (q : ℕ) (inp : Option ℕ) (work : List (Option ℕ))
          {x : List Bool} (c : Cfg K Bool Unit x),
          q ≤ descLen d → inp.getD 0 ≤ descLen d + 1 → work.length ≤ d.tapes →
          (∀ o ∈ work, o.getD 0 ≤ descLen d + 1) →
          (∀ i, c.workTapes (fields i) = tapeOfList (requestWords (d, ⟨q, inp, work⟩) [] i)) →
          (∀ i, c.workTapePos (fields i) = 0) →
          (∀ i, c.workTapes (registers i) = tapeOfList []) →
          (∀ i, c.workTapePos (registers i) = 0) →
          let packed := eLookupRequest (d, ⟨q, inp, work⟩)
          let response := encOption eAct (lookupAction (d, ⟨q, inp, work⟩))
          let size := 8 * (descLen d + 1) ^ 2
          RunsBetween tm c
            { c with
              workTapes := Function.update (Function.update c.workTapes (fields 5)
                (tapeOfList packed)) (registers ((Fin.last scratch).castAdd 2))
                (tapeOfList response) }
            (100 * size + C * (size ^ 3 + size + 1) + 6)
            (100 * size + (3 * C + 2) * size + 3 * scratch + 18 + 2 * K) := by
  obtain ⟨s, hs⟩ := exists_lookupAction
  refine ⟨s, fun {K} fields registers hsrc => ?_⟩
  obtain ⟨State, hState, lookup, C, hlookup⟩ := hs registers
  refine ⟨_, inferInstance, (prepareLookupRequest.extendTapes fields).seq lookup, C, ?_⟩
  intro d q inp work x c hq hi hn hw hfields hheads hblank hregs
  let r : Desc × Key := (d, ⟨q, inp, work⟩)
  let packed := eLookupRequest r
  let mid := { c with workTapes := Function.update c.workTapes (fields 5) (tapeOfList packed) }
  have hp := prepareLookupRequest_run r x c.inputPos.val
  dsimp only at hp
  rw [← requestWords_update r [] packed] at hp
  have hprep := TransformsWordsAt.runsBetween_update fields c hp hfields hheads
  have hclip : inp.map (min (descLen d + 1)) = inp := by
    cases inp with
    | none => rfl
    | some a => exact congrArg some (min_eq_right hi)
  have hwords (i : Fin (s + 3)) :
      mid.workTapes (registers i) = tapeOfList (onWordsRegisters s (eLookupRequest r) i) :=
    onWordsRegisters_update_source registers c.workTapes (fields 5) packed hsrc hblank i
  have hrun := hlookup d q inp work mid hq hn hw (by simpa only [hclip] using hwords) hregs
  have hlen := length_lookupRequest_le d q inp work hq hi hn hw
  change packed.length + 1 ≤ _ at hlen
  have haux := Nat.sub_le K 6
  refine (hprep.seq hrun).mono ?_ ?_
  · change 100 * (packed.length + 1) + _ ≤ _
    omega
  · change 100 * (packed.length + 1) + (K - 6) + _ ≤ _
    omega

/-- Sampled input, packed key and lookup response on their assigned tapes. -/
@[expose] public def lookupResultTapes {K : ℕ} (sample : Fin 3 ↪ Fin K) (packed response : Fin K)
    (tapes : Fin K → ℤ → Option Bool) (symbol : Option Bool) (request : Desc × Key) :
    Fin K → ℤ → Option Bool :=
  let sampled := Function.update (Function.update tapes (sample 0)
    (tapeOfList (eSym request.2.input))) (sample 1) (tapeOfList (peekWord symbol))
  let withKey := Function.update sampled packed (tapeOfList (eLookupRequest request))
  Function.update withKey response (tapeOfList (encOption eAct (lookupAction request)))

/-- Sample the actual input head into the key register, then run lookup with the supplied
state and work reads. The sample and request use the same input-symbol field, and the
input cursor remains in place. -/
public theorem exists_lookupAtCursor :
    ∃ scratch, ∀ {K : ℕ} (sample : Fin 3 ↪ Fin K) (fields : Fin 6 ↪ Fin K)
      (registers : Fin (scratch + 3) ↪ Fin K),
      sample 0 = fields 2 →
      registers (Fin.natAdd (scratch + 1) (0 : Fin 2)) = fields 5 →
      (∀ i ≠ 2, fields i ∉ Set.range sample) →
      (∀ i, registers i ∉ Set.range sample) →
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State) (C : ℕ),
        ∀ (d : Desc) (q : ℕ) (work : List (Option ℕ)) (saved : List Bool)
          {x : List Bool} (c : Cfg K Bool Unit x),
          q ≤ descLen d → work.length ≤ d.tapes →
          (∀ o ∈ work, o.getD 0 ≤ descLen d + 1) → saved.length = 2 →
          let symbol := inputSymbolAt x c.inputPos
          let r : Desc × Key := (d, ⟨q, symbol.map eBit, work⟩)
          (∀ i ≠ 2, c.workTapes (fields i) = tapeOfList (requestWords r [] i)) →
          (∀ i, c.workTapePos (fields i) = 0) →
          (∀ i, c.workTapes (sample i) = tapeOfList (![[], saved, []] i)) →
          (∀ i, c.workTapePos (sample i) = 0) →
          (∀ i, c.workTapes (registers i) = tapeOfList []) →
          (∀ i, c.workTapePos (registers i) = 0) →
          let tapes := lookupResultTapes sample (fields 5)
            (registers ((Fin.last scratch).castAdd 2)) c.workTapes symbol r
          let size := 8 * (descLen d + 1) ^ 2
          RunsBetween tm c { c with workTapes := tapes }
            (100 * size + C * (size ^ 3 + size + 1) + 32)
            (100 * size + (3 * C + 2) * size + 3 * scratch + 48 + 3 * K) := by
  obtain ⟨s, hs⟩ := exists_lookupFromFields
  refine ⟨s, fun {K} sample fields registers hsource hpacked hdisj hscratch => ?_⟩
  obtain ⟨Q, hQ, lookup, C, hlookup⟩ := hs fields registers hpacked
  refine ⟨_, inferInstance, (sampleLookupBit.extendTapes sample).seq lookup, C, ?_⟩
  intro d q work saved x c hq hn hw hsaved symbol r hfields hheads hsample hsampleHeads hblank
    hregs tapes size
  let sampled := Function.update (Function.update c.workTapes (sample 0)
    (tapeOfList (eSym r.2.input))) (sample 1) (tapeOfList (peekWord symbol))
  let mid := { c with workTapes := sampled }
  have hf (i : Fin K) (hi : i ∉ Set.range sample) : mid.workTapes i = c.workTapes i := by
    change sampled i = c.workTapes i
    simp only [sampled, Function.update_of_ne (fun h => hi ⟨1, h.symm⟩),
      Function.update_of_ne (fun h => hi ⟨0, h.symm⟩)]
  have hmid (i : Fin 3) : mid.workTapes (sample i) =
      tapeOfList (![eSym r.2.input, peekWord symbol, []] i) := by
    fin_cases i <;> simp [mid, sampled, hsample, sample.injective.eq_iff]
  obtain ⟨pos, hpos, hr⟩ := (sampleLookupBit_run x c.inputPos saved hsaved).runsBetween_extendTapes
    sample c rfl hsample hsampleHeads hmid hf
  obtain rfl : pos = c.inputPos := Fin.ext hpos
  rw [List.append_nil] at hr
  have hwords (i : Fin 6) : mid.workTapes (fields i) = tapeOfList (requestWords r [] i) := by
    by_cases hi : i = 2
    · subst i
      rw [← hsource]
      exact hmid 0
    · exact (hf (fields i) (hdisj i hi)).trans (hfields i hi)
  have hbound := (getD_map_eBit_le symbol).trans (Nat.le_add_left 1 (descLen d))
  have hl := hlookup d q (symbol.map eBit) work mid hq hbound hn hw hwords hheads
    (fun i => (hf (registers i) (hscratch i)).trans (hblank i)) hregs
  have hspace : K - 3 ≤ K := Nat.sub_le _ _
  refine (hr.seq hl).mono ?_ ?_ <;> dsimp only [size] <;> omega

private theorem responseField_polyTime {α : Type} {enc : α ↪ List Bool} {field : Act → α}
    (fallback : α) (hfield : ComputableInPolyTime field eAct enc) :
    ComputableInPolyTime (fun action : Option Act => action.elim fallback field)
      (encOption eAct) enc := by
  polytime

/-- Read the next-state register from the lookup response. A blank register represents a
terminal state and a present state, including state zero, uses the optional unary code. -/
public theorem responseState_polyTime :
    ComputableInPolyTime (fun action : Option Act => action.elim none Act.state)
      (encOption eAct) eSym :=
  responseField_polyTime none eAct_state_deg.computableInPolyTime

/-- The encoded two-symbol prefix followed by the buffered action. The prefix uses list
framing and the second field keeps the lookup's optional-action code. -/
public abbrev eResponsePrefix : (List ℕ × Option Act) ↪ List Bool :=
  encProd (encList encUnary) (encOption eAct)

/-- Update the first two output symbols from the optional emission in the lookup response.
Two symbols suffice for the simulator's singleton-output test. -/
public theorem responseOutputPrefix_polyTime :
    ComputableInPolyTime (fun r : List ℕ × Option Act =>
      (r.1 ++ (r.2.elim none Act.output).toList).take 2)
      eResponsePrefix (encList encUnary) := by
  have _ := responseField_polyTime none eAct_output_deg.computableInPolyTime
  exact (keepTwo_inO.computableInPolyTime .self .self).comp'
    (g := fun r : List ℕ × Option Act => (r.1, r.2.elim none Act.output)) (by polytime)

/-- Read the input direction from the buffered lookup response and move the physical input
head. In the absence of an action the input head stays parked. The move projection uses
only the response word and leaves the other work registers in place. -/
public theorem exists_moveForResponse :
    ∃ (scratch factor degree : ℕ), ∀ {K : ℕ} (registers : Fin (scratch + 3) ↪ Fin K),
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State),
        ∀ {x : List Bool} (c : Cfg K Bool Unit x) (response : Option Act),
          let word := encOption eAct response
          let direction := response.elim 0 Act.inputTape
          let directionTape := registers ((Fin.last scratch).castAdd 2)
          let cost := factor * (word.length + 1) ^ degree
          (∀ i, c.workTapes (registers i) = tapeOfList (onWordsRegisters scratch word i)) →
          (∀ i, c.workTapePos (registers i) = 0) →
          RunsBetween tm c
            { c with
              inputPos := moveInputPos c.inputPos direction
              workTapes := Function.update c.workTapes directionTape
                (tapeOfList (encSign direction)) }
            (cost + 8) (cost + 2 * word.length + 3 * scratch + 22 + 2 * K) := by
  have hmove := responseField_polyTime 0 eAct_inputTape_deg.computableInPolyTime
  obtain ⟨s, C, D, hexists⟩ := hmove.exists_runsBetween_onWords true
  refine ⟨s, C, D, fun {K} registers => ?_⟩
  obtain ⟨Q, hQ, project, hproject⟩ := hexists registers
  let tape := registers ((Fin.last s).castAdd 2)
  let e := tapeEmb tape
  refine ⟨_, inferInstance, project.seq (MultiTapeTM.moveInput.extendTapes e), ?_⟩
  intro x c response word direction directionTape cost hwords hheads
  let mid := { c with
    workTapes := Function.update c.workTapes directionTape (tapeOfList (encSign direction)) }
  let final := { mid with inputPos := moveInputPos c.inputPos direction }
  have hp := hproject c response hwords hheads
  have hsym : (viewCfg e mid).workTapeSymbols 0 = (encSign direction).head? := by
    change Function.update c.workTapes directionTape (tapeOfList (encSign direction)) directionTape
      (c.workTapePos directionTape) = _
    rw [Function.update_self, hheads _, tapeOfList_zero]
  have hm := runFrom_moveInput (viewCfg e mid)
  rw [hsym, moveOfCell_encSign] at hm
  change MultiTapeTM.moveInput.runFrom
    ((viewCfg e mid).withState (some MultiTapeTM.moveInput.q₀)) 1 =
      (viewCfg e final).withState none at hm
  have hr := (RunsBetween.of_runFrom hm).extendTapes e
  change RunsBetween _ mid (embed e (viewCfg e final) final.workTapes final.workTapePos) _ _ at hr
  rw [embed_viewCfg] at hr
  have hlen : (encSign direction).length ≤ 1 := by cases direction <;> decide
  have hregSpace : K - (s + 3) ≤ K := Nat.sub_le _ _
  have hmoveSpace : K - 1 ≤ K := Nat.sub_le _ _
  refine (hp.seq hr).mono ?_ ?_
  · change cost + (encSign direction).length + 6 + 1 ≤ _
    omega
  · change cost + 2 * word.length + 2 * (encSign direction).length + 3 * s + 18 +
      (K - (s + 3)) + (2 + (K - 1)) ≤ _
    omega

open Cslib in
/-- Project the next state and move the native input cursor using the same buffered response.
The computation leaves the work tapes alone except for the two projection results. -/
public theorem exists_advanceResponse :
    ∃ (stateScratch moveScratch : ℕ),
      ∀ {K : ℕ} (stateRegs : Fin (stateScratch + 3) ↪ Fin K)
        (moveRegs : Fin (moveScratch + 3) ↪ Fin K),
        stateRegs ((Fin.last stateScratch).castAdd 2) ∉ Set.range moveRegs →
        ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State)
          (time space : ℕ → ℕ), PolynomiallyBounded time ∧ PolynomiallyBounded space ∧
          ∀ {x : List Bool} (c : Cfg K Bool Unit x) (response : Option Act) (size : ℕ),
            let word := encOption eAct response
            let next := eSym (response.elim none Act.state)
            let direction := response.elim 0 Act.inputTape
            let stateTape := stateRegs ((Fin.last stateScratch).castAdd 2)
            let moveTape := moveRegs ((Fin.last moveScratch).castAdd 2)
            word.length ≤ size → next.length ≤ size →
            (∀ i, c.workTapes (stateRegs i) =
              tapeOfList (onWordsRegisters stateScratch word i)) →
            (∀ i, c.workTapePos (stateRegs i) = 0) →
            (∀ i, c.workTapes (moveRegs i) =
              tapeOfList (onWordsRegisters moveScratch word i)) →
            (∀ i, c.workTapePos (moveRegs i) = 0) →
            RunsBetween tm c
              { c with
                inputPos := moveInputPos c.inputPos direction
                workTapes := Function.update (Function.update c.workTapes stateTape
                  (tapeOfList next)) moveTape (tapeOfList (encSign direction)) }
              (time size) (space size) := by
  obtain ⟨s, C, D, hexState⟩ := responseState_polyTime.exists_runsBetween_onWords true
  obtain ⟨m, M, N, hexMove⟩ := exists_moveForResponse
  refine ⟨s, m, fun {K} stateRegs moveRegs hframe => ?_⟩
  obtain ⟨Q, hQ, project, hproject⟩ := hexState stateRegs
  obtain ⟨R, hR, move, hmove⟩ := hexMove moveRegs
  let stateCost (n : ℕ) := C * (n + 1) ^ D
  let moveCost (n : ℕ) := M * (n + 1) ^ N
  let time (n : ℕ) := stateCost n + moveCost n + n + 14
  let space (n : ℕ) := stateCost n + moveCost n + 6 * n + 3 * s + 3 * m + 40 + 3 * K
  refine ⟨_, inferInstance, project.seq move, time, space,
    by dsimp only [time, stateCost, moveCost]; fun_prop,
    by dsimp only [space, stateCost, moveCost]; fun_prop, ?_⟩
  intro x c response size word next direction stateTape moveTape hword hnext hstate hstateHead
    hmoves hmoveHead
  let mid := { c with workTapes := Function.update c.workTapes stateTape (tapeOfList next) }
  have hmid (i) : mid.workTapes (moveRegs i) =
      tapeOfList (onWordsRegisters m word i) :=
    (Function.update_of_ne (show moveRegs i ≠ stateTape from fun h => hframe ⟨i, h⟩)
      _ _).trans (hmoves i)
  have hp := hproject c response hstate hstateHead
  have hm := hmove mid response hmid hmoveHead
  have hstateBound : stateCost word.length ≤ stateCost size :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hword) _)
  have hmoveBound : moveCost word.length ≤ moveCost size :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hword) _)
  have hK := Nat.sub_le K (s + 3)
  refine (hp.seq hm).mono ?_ ?_
  · change stateCost word.length + next.length + 6 + (moveCost word.length + 8) ≤ time size
    dsimp only [time]
    omega
  · change stateCost word.length + 2 * word.length + 2 * next.length + 3 * s + 18 +
      (K - (s + 3)) + (moveCost word.length + 2 * word.length + 3 * m + 22 + 2 * K) ≤ space size
    dsimp only [space]
    omega

private def responsePrefixPacking (i : Bool) : Fin 3 ↪ Fin 4 :=
  if i then ⟨![0, 2, 3], by decide⟩ else ⟨![1, 2, 3], by decide⟩

private noncomputable def prepareResponsePrefix :=
  (appendWorkField true (responsePrefixPacking true)).seq
    (appendWorkField false (responsePrefixPacking false))

/-- The prefix and response fields, packing marker and destination of the output request. -/
@[expose] public def responsePrefixWords (prior : List ℕ) (response : Option Act)
    (packed : List Bool) : Fin 4 → List Bool :=
  ![encList encUnary prior, encOption eAct response, [], packed]

private theorem prepareResponsePrefix_run (prior : List ℕ) (response : Option Act)
    (x : List Bool) (p : ℕ) :
    let packed := eResponsePrefix (prior, response)
    TransformsWordsAt prepareResponsePrefix x p p (responsePrefixWords prior response [])
      (Function.update (responsePrefixWords prior response []) 3 packed) []
      (12 * (packed.length + 1) + 32) (8 * (packed.length + 1) + 46) := by
  intro packed
  let old := encList encUnary prior
  let act := encOption eAct response
  let words := responsePrefixWords prior response
  have heq : packed = delimit old ++ act := rfl
  have hu (w : List Bool) : Function.update (words []) 3 w = words w := by
    funext j
    fin_cases j <;> simp [words, responsePrefixWords]
  have h₁ := appendWorkField_run true (responsePrefixPacking true) x p (words []) rfl
  have h₂ := appendWorkField_run false (responsePrefixPacking false) x p (words (delimit old)) rfl
  change TransformsWordsAt _ _ _ _ _ (Function.update (words []) 3 (delimit old)) _
    (4 * old.length + 2 * ([] : List Bool).length + (delimit old).length + 15)
    (2 * old.length + 3 * ([] : List Bool).length + 2 * (delimit old).length + 4 + 19) at h₁
  rw [hu] at h₁
  change TransformsWordsAt _ _ _ _ _ (Function.update (words (delimit old)) 3 (delimit old ++ act))
    _ (4 * act.length + 2 * (delimit old).length + act.length + 15)
    (2 * act.length + 3 * (delimit old).length + 2 * act.length + 4 + 19) at h₂
  have hpacked : Function.update (words (delimit old)) 3 (delimit old ++ act) =
      Function.update (words []) 3 packed := by
    rw [← heq, ← hu (delimit old), Function.update_idem]
  rw [hpacked] at h₂
  refine (h₁.seq h₂).mono ?_ ?_ <;> enc_len [heq]

open Cslib in
/-- Pack the previous output prefix and lookup response into the shared input register.
Append any symbol emitted by the response, retain the first two symbols, and write their encoded
list to the destination register. The input cursor, work heads and all other tapes are preserved.
The time and space bounds are polynomial in a common bound on the packed input and result. -/
public theorem exists_advanceOutputPrefix :
    ∃ scratch, ∀ {K : ℕ} (pack : Fin 4 ↪ Fin K) (registers : Fin (scratch + 3) ↪ Fin K),
      registers (Fin.natAdd (scratch + 1) (0 : Fin 2)) = pack 3 →
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State)
        (time space : ℕ → ℕ), PolynomiallyBounded time ∧ PolynomiallyBounded space ∧
        ∀ {x : List Bool} (c : Cfg K Bool Unit x) (response : Option Act)
          (prior : List ℕ) (size : ℕ),
          let packed := eResponsePrefix (prior, response)
          let result := encList encUnary ((prior ++ (response.elim none Act.output).toList).take 2)
          let destination := registers ((Fin.last scratch).castAdd 2)
          packed.length ≤ size → result.length ≤ size →
          (∀ i, c.workTapes (pack i) = tapeOfList (responsePrefixWords prior response [] i)) →
          (∀ i, c.workTapePos (pack i) = 0) →
          (∀ i, c.workTapes (registers i) = tapeOfList []) →
          (∀ i, c.workTapePos (registers i) = 0) →
          RunsBetween tm c
            { c with workTapes := Function.update (Function.update c.workTapes (pack 3)
                (tapeOfList packed)) destination (tapeOfList result) }
            (time size) (space size) := by
  obtain ⟨s, C, D, hex⟩ := responseOutputPrefix_polyTime.exists_runsBetween_onWords true
  refine ⟨s, fun {K} pack registers hsource => ?_⟩
  obtain ⟨Q, hQ, project, hproject⟩ := hex registers
  let cost (n : ℕ) := C * (n + 1) ^ D
  let time (n : ℕ) := cost n + 13 * n + 50
  let space (n : ℕ) := cost n + 12 * n + 3 * s + 72 + 2 * K
  refine ⟨_, inferInstance, (prepareResponsePrefix.extendTapes pack).seq project, time, space,
    by dsimp only [time, cost]; fun_prop,
    by dsimp only [space, cost]; fun_prop, ?_⟩
  intro x c response prior size packed result destination hpacked hresult hp hh hr hheads
  let mid := { c with workTapes := Function.update c.workTapes (pack 3) (tapeOfList packed) }
  have hpack := TransformsWordsAt.runsBetween_update pack c
    (prepareResponsePrefix_run prior response x c.inputPos.val) hp hh
  have hmid (i) : mid.workTapes (registers i) = tapeOfList (onWordsRegisters s packed i) :=
    onWordsRegisters_update_source registers c.workTapes (pack 3) packed hsource hr i
  have hproj := hproject mid (prior, response) hmid hheads
  have hcost : cost packed.length ≤ cost size :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hpacked) _)
  have := Nat.sub_le K 4
  have := Nat.sub_le K (s + 3)
  refine (hpack.seq hproj).mono ?_ ?_
  · change 12 * (packed.length + 1) + 32 + (cost packed.length + result.length + 6) ≤ time size
    dsimp only [time]
    omega
  · change 8 * (packed.length + 1) + 46 + (K - 4) + (cost packed.length +
      2 * packed.length + 2 * result.length + 3 * s + 18 + (K - (s + 3))) ≤ space size
    dsimp only [space]
    omega

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
