/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.StreamTapeVerdict
import CslibFrontier.Computability.WordRAM.SymbolicExec
import all CslibFrontier.Computability.WordRAM.Trace.StreamTapeVerdict
import all CslibFrontier.Computability.WordRAM.Trace.StreamTapeInput
import all CslibFrontier.Computability.WordRAM.Trace.StreamDispatch
import all CslibFrontier.Computability.WordRAM.Trace.StreamWriter
import all CslibFrontier.Computability.WordRAM.Trace.StreamRecord
import all CslibFrontier.Computability.WordRAM.Trace.StreamWriterBatch
import all CslibFrontier.Computability.WordRAM.Trace.StreamTapeBounds
import all CslibFrontier.Computability.WordRAM.Trace.StreamTape
import all CslibFrontier.Computability.WordRAM.Trace.JobIssuance
import all CslibFrontier.Computability.WordRAM.Trace.StreamReadback

/-!
# The fixed native writer produces every reserved public stream bit

For a prepared typed command tape, the fixed native writer's state agrees with the
closed jobs and the one partial job of the public parser. On acceptance its memory
agrees with the native consecutive record writes, including all zero padding.

* `initialTape_mem_of_decode`: the full physical output memory on a successful decode.
* `writeTapeCode_readback`: one fixed native program accepts and writes every reserved
  readback bit within the initialized linear clock.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.Writer

open DispatchReg

private theorem begin_set_payload (x : Data 12) (v : ℕ) :
    beginData (x.set Reg.payload v) = (beginData x).set Reg.payload v := by
  have haddr : beginAddress (x.set Reg.payload v) = beginAddress x := by
    wram_simp [beginAddress]
  by_cases h : x.regs Reg.limit < x.regs Reg.cursor + x.regs Reg.largest
  · have h' : (x.set Reg.payload v).regs Reg.limit <
        (x.set Reg.payload v).regs Reg.cursor + (x.set Reg.payload v).regs Reg.largest := by
      wram_simp [h]
    ext i : 2
    · fin_cases i <;> wram_simp [beginData, haddr, h, h']
    · wram_simp [beginData, haddr, h, h']
      rfl
  · have h' : ¬ (x.set Reg.payload v).regs Reg.limit <
        (x.set Reg.payload v).regs Reg.cursor + (x.set Reg.payload v).regs Reg.largest := by
      wram_simp [h]
    ext i : 2
    · fin_cases i <;> wram_simp [beginData, haddr, h, h']
    · wram_simp [beginData, haddr, h, h']
      rfl

private theorem digit_set_payload (x : Data 12) (v : ℕ) :
    digitData (x.set Reg.payload v) = (digitData x).set Reg.payload v := by
  ext i : 2
  · fin_cases i <;> wram_simp [digitData]
  · wram_simp [digitData]
    rfl

private theorem writeLength_set_payload (k : ℕ) (x : Data 12) (v : ℕ) :
    writeLength k (x.set Reg.payload v) = (writeLength k x).set Reg.payload v := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [writeLength, digit_set_payload, ih, writeLength]

private theorem close_set_payload (x : Data 12) (v : ℕ) :
    closeData (x.set Reg.payload v) = (closeData x).set Reg.payload v := by
  have hwidth : (x.set Reg.payload v).regs Reg.width = x.regs Reg.width := by wram_simp
  have hprep : closeSetupData (x.set Reg.payload v) = (closeSetupData x).set Reg.payload v := by
    ext i : 2
    · fin_cases i <;> wram_simp [closeSetupData]
    · rfl
  simp only [closeData, hwidth, hprep, writeLength_set_payload]

private def keepCore (x : Data 12) : Data 12 := x.set Reg.payload 0

private theorem beginKeep {x y : Data 12} (h : keepCore x = keepCore y) :
    keepCore (beginData x) = keepCore (beginData y) := by
  simpa only [keepCore, begin_set_payload] using congrArg beginData h

private theorem closeKeep {x y : Data 12} (h : keepCore x = keepCore y) :
    keepCore (closeData x) = keepCore (closeData y) := by
  simpa only [keepCore, close_set_payload] using congrArg closeData h

private theorem setPayload_of_keep {x y : Data 12} (h : keepCore x = keepCore y) (v : ℕ) :
    x.set Reg.payload v = y.set Reg.payload v := by
  simpa only [keepCore, Data.set_set] using congrArg (fun z => z.set Reg.payload v) h

private theorem feedKeep (x : Data 23) :
    keepCore (((readPairData x).comap tapeBank).comap bank) =
      keepCore ((x.comap tapeBank).comap bank) := by
  ext i : 2
  · fin_cases i <;> wram_simp [keepCore, Data.comap_regs, readPairData]
  · rfl

private theorem payload_snoc (bits : List Bool) (b : Bool) (x : Data 12) :
    payloadData (bits ++ [b]) x = appendData ((payloadData bits x).set Reg.payload b.toNat) := by
  induction bits generalizing x with
  | nil => rfl
  | cons c bits ih => exact ih (appendData (x.set Reg.payload c.toNat))

private theorem stream_append (js ks : List (List Bool)) (x : Data 12) :
    streamData (js ++ ks) x = streamData ks (streamData js x) := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih => exact ih (recordData j x)

private def parserCore (init : Data 12) (s : Parser) : Data 12 :=
  let complete := streamData s.doneRev.reverse init
  match s.current with
  | none => complete
  | some bits => payloadData bits.reverse (beginData complete)

private def CoreMatches (init : Data 12) (x : Data 19) : Option Parser → Prop
  | none => True
  | some s => keepCore (x.comap bank) = keepCore (parserCore init s)

private theorem feed_core_matches (init : Data 12) (x : Data 23) (p : Option Parser)
    (h : CoreMatches init (x.comap tapeBank) p) :
    CoreMatches init ((readPairData x).comap tapeBank) p := by
  cases p with
  | none => trivial
  | some s => exact (feedKeep x).trans h

private theorem dispatch_core_matches (init : Data 12) (x : Data 19) (limit : ℕ)
    (state : Option Parser) (c : Option Command) (hm : ParserMatches x state)
    (he : CoreMatches init x state) (hc : x.regs cap = limit)
    (htag : x.regs mode = commandTag c)
    (hbit : ∀ b, c = some (.bit b) → x.regs (bank Reg.payload) = b.toNat) :
    CoreMatches init (dispatchData x) (slotAccept limit state c) := by
  cases state with
  | none => cases c <;> trivial
  | some p =>
    rw [dispatchData_command x c htag hbit]
    cases c with
    | none => exact he
    | some c =>
      obtain ⟨done, cur⟩ := p
      cases c with
      | beginJob =>
        cases cur with
        | none =>
          change x.regs failed = 0 ∧ x.regs active = 0 at hm
          simp only [slotAccept, accept, Option.bind_some, Option.isNone_none, ite_true, hm.2,
            CoreMatches, parserCore, openData_core]
          exact beginKeep he
        | some _ => simp [slotAccept, accept, CoreMatches]
      | bit b =>
        cases cur with
        | none => simp [slotAccept, accept, CoreMatches]
        | some bits =>
          change x.regs failed = 0 ∧ (x.regs active = 1 ∧
            (x.comap bank).regs Reg.len = bits.length) at hm
          have hl : x.regs (bank Reg.len) = bits.length := hm.2.2
          by_cases hb : bits.length < limit
          · simp only [slotAccept, accept, Option.bind_eq_bind, Option.bind_some, hb, ite_true,
              hc, hl, hm.2.1, true_and, CoreMatches, bitData_core, parserCore, List.reverse_cons,
              payload_snoc]
            have heq : (x.comap bank).set Reg.payload b.toNat = x.comap bank := by
              rw [← show (x.comap bank).regs Reg.payload = b.toNat from hbit b rfl]
              exact Data.set_eq_self _ _
            have hp := setPayload_of_keep he b.toNat
            rw [heq] at hp
            exact congrArg (fun y => keepCore (appendData y)) hp
          · simp [slotAccept, accept, CoreMatches, hb]
      | endJob =>
        cases cur with
        | none => simp [slotAccept, accept, CoreMatches]
        | some bits =>
          change x.regs failed = 0 ∧ (x.regs active = 1 ∧ _) at hm
          simp only [slotAccept, accept, Option.bind_some, Option.map_some, hm.2.1, ite_true,
            CoreMatches, endData_core, parserCore, List.reverse_cons, stream_append,
            streamData, recordData]
          exact closeKeep he

private theorem tape_core_prefix (n base input : ℕ) (cmds : List (Option Command))
    (m : ℕ → ℕ) (hn : 4096 ≤ n) (hsep : input + 2 * cmds.length ≤ base)
    (hm : ∀ j < 2 * cmds.length, m (input + j) = (commandTape cmds)[j]?.getD 0)
    (i : ℕ) (hi : i ≤ cmds.length) :
    let x := initialTape n base input cmds.length m
    CoreMatches (initialWriter n base m) ((tapeData i x).comap tapeBank)
      ((cmds.take i).foldl (slotAccept n.sqrt) (some ⟨[], none⟩)) := by
  induction i with
  | zero =>
    change keepCore (((initialTape n base input cmds.length m).comap tapeBank).comap bank) =
      keepCore (initialWriter n base m)
    congr 1
    ext j : 2
    · change (Fin.append (Fin.append (initialWriter n base m).regs _) _)
        (Fin.castAdd 4 (Fin.castAdd 7 j)) = (initialWriter n base m).regs j
      rw [Fin.append_left, Fin.append_left]
    · rfl
  | succ i ih =>
    have hi' : i < cmds.length := by omega
    let x := initialTape n base input cmds.length m
    let d := readPairData (tapeData i x)
    have he := feed_core_matches (initialWriter n base m) (tapeData i x) _ (ih hi'.le)
    have hparse := tape_parser_prefix n base input cmds m hn hsep hm i hi'.le
    have ha := feed_matches (tapeData i x) _ hparse
    have hcap := fed_cap n base input cmds.length i m hn
    obtain ⟨htag, hpay⟩ := initialTape_next n base input cmds m hsep hm i hi'
    have hb : ∀ b, cmds[i] = some (.bit b) →
        (d.comap tapeBank).regs (bank Reg.payload) = b.toNat := by
      intro b he
      change d.regs (tapeBank (bank Reg.payload)) = _
      rw [show d.regs (tapeBank (bank Reg.payload)) = commandPayload cmds[i] from hpay, he]
      rfl
    dsimp only
    rw [tapeData_snoc, tapeStep_handler, List.take_succ_eq_append_getElem hi', List.foldl_append]
    exact dispatch_core_matches _ (d.comap tapeBank) n.sqrt _ cmds[i] ha he hcap htag hb

/-- On any successfully parsed public job tape, the native writer's final memory is the actual
memory produced by the native record handlers for the decoded jobs, including on skipped slots. -/
theorem initialTape_mem_of_decode (n base input : ℕ) (cmds : List (Option Command))
    (m : ℕ → ℕ) (js : List (List Bool)) (hn : 4096 ≤ n)
    (hsep : input + 2 * cmds.length ≤ base)
    (hm : ∀ j < 2 * cmds.length, m (input + j) = (commandTape cmds)[j]?.getD 0)
    (hd : decode n.sqrt (cmds.filterMap id) = some js) :
    (tapeData cmds.length (initialTape n base input cmds.length m)).mem =
      (streamData js (initialWriter n base m)).mem := by
  have h := tape_core_prefix n base input cmds m hn hsep hm cmds.length le_rfl
  dsimp only at h
  rw [List.take_length, fold_slots, Option.bind_some] at h
  cases hp : scan n.sqrt ⟨[], none⟩ (cmds.filterMap id) with
  | none =>
    rw [decode, hp] at hd
    contradiction
  | some s =>
    cases hh : s.current with
    | some bits =>
      rw [decode, hp] at hd
      simp [hh] at hd
    | none =>
      rw [decode, hp] at hd
      have hjs : s.doneRev.reverse = js := by simpa [hh] using hd
      rw [hp] at h
      change keepCore _ = keepCore (parserCore _ s) at h
      have he := congrArg (fun x : Data 12 => x.mem) h
      simpa only [keepCore, Data.set_mem, Data.comap_mem, parserCore, hh, hjs] using he

/-- One fixed initialized native writer accepts an accepted job tape within its charged clock
and leaves each reserved readback bit in its designated physical output cell. -/
theorem writeTapeCode_readback (w n base input : ℕ) (cmds : List (Option Command))
    (m : ℕ → ℕ) (dst : Fin 23) (js : List (List Bool)) (hn : 4096 ≤ n) (hw : w ≠ 0)
    (hsep : input + 2 * cmds.length ≤ base)
    (hfit : Fits w (base + (cmds.length + 2) * (n / 8) + 1))
    (hm : ∀ j < 2 * cmds.length, m (input + j) = (commandTape cmds)[j]?.getD 0)
    (hzero : ∀ a, base ≤ a → m a = 0)
    (hd : decode n.sqrt (cmds.filterMap id) = some js) :
    ∃ y : Data 23, ExecWithin w (writeTapeCode dst) (initialTape n base input cmds.length m) y
      ((6 * headerWidth n + 23) * cmds.length + 6) ∧ y.regs dst = 1 ∧
      ∀ i : Fin (processorCount w n cmds.length * (n / 8)),
        y.mem (base + i.val) = (writer w n cmds.length js i).toNat := by
  let x := initialTape n base input cmds.length m
  let out := tapeData cmds.length x
  have hv : tapeVerdict out = 1 := by
    change tapeVerdict (tapeData cmds.length (initialTape n base input cmds.length m)) = 1
    rw [initialTape_verdict n base input cmds m hn hsep hm, hd]
    rfl
  have he := writeTapeCode_initialized w n base input cmds.length m dst hn hw hsep hfit
  refine ⟨out.set dst (tapeVerdict out), he, by simp [hv], fun i => ?_⟩
  change out.mem (base + i.val) = _
  rw [show out.mem = _ from initialTape_mem_of_decode n base input cmds m js hn hsep hm hd,
    streamData_reserved w n cmds.length base hn js (decode_spec _ _ _ hd).2 m hzero]
  have ht : ¬ base + i.val < base := by omega
  have hb : m (base + i.val) = 0 := hzero _ (by omega)
  simp only [putBits_apply, ht, ite_false, Nat.add_sub_cancel_left, writer, hb]
  cases (reservedStream w n cmds.length js).flatten[i.val]? <;> rfl

end Cslib.WordRAM.RegisterTrace.Jobs.Writer
