/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PublicClock
public import CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.List.OfFnPositions
import Mathlib.Tactic.IntervalCases

/-!
# Physical memory and job outputs of one public clock tick

A memory tick emits a write tag, address and word on the raw memory-record bus. A tick with
no memory access reads zero from the reserved address immediately above the native address
range. The three job bits distinguish no command, job start, each Boolean digit and job end.
Inactive predecessor rows issue neither kind of event.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.EventOutput

open Circuits Circuits.Boolean BinaryChoice Jobs PublicControl RowAdjacency
open PublicWiring PublicBuses OutputBuses PublicClock
open Turing.MultiTapeTM ComputableInPolyTime

/-- Width of one raw probe including its reserved-address bit and write tag. -/
abbrev probeWidth (w : ℕ) := ((w + 1) + w) + 1

/-- A raw probe followed by three job-command bits. -/
abbrev outputWidth (w : ℕ) := probeWidth w + 3

private def encoded (w : ℕ) (tag : Bool) (address value command : ℕ) : List Bool :=
  tag :: ((BitString.lowBits (w + 1) address).reverse ++ (BitString.lowBits w value).reverse) ++
    BitString.lowBits 3 command

/-- Format the active action packet's single memory probe and job command. -/
def format (w : ℕ) (status : ℕ) (packet : Packet) : List Bool :=
  let mode := if status = 0 then packet.mode else 0
  if mode = 6 then encoded w false (packet.b % 2 ^ w) packet.c 0
  else if mode = 8 then encoded w true (packet.a % 2 ^ w) packet.b 0
  else encoded w false (2 ^ w) 0 (if 9 ≤ mode ∧ mode ≤ 12 then mode - 8 else 0)

/-- Decode the predecessor status and the public action packet and emit one fixed-width row. -/
def runTape (p : ℕ × ℕ) (bits : List Bool) : List Bool :=
  format p.1 (ofBits (bits.take p.2)) (unpack p.1 (bits.drop p.2))

/-- The three command bits of a physical event are the little-endian active job
opcode, or all zero for an event without a command. -/
theorem format_drop_probe (w status : ℕ) (packet : Packet) :
    (format w status packet).drop (probeWidth w) =
      BitString.lowBits 3
        (if status = 0 ∧ 9 ≤ packet.mode ∧ packet.mode ≤ 12 then packet.mode - 8 else 0) := by
  have drop (b : Bool) (a v c : ℕ) :
      (encoded w b a v c).drop (probeWidth w) = BitString.lowBits 3 c := by
    let raw := b :: ((BitString.lowBits (w + 1) a).reverse ++ (BitString.lowBits w v).reverse)
    change (raw ++ BitString.lowBits 3 c).drop (probeWidth w) = _
    have h : raw.length = probeWidth w := by
      simp only [raw, List.length_cons, List.length_append, List.length_reverse,
        BitString.length_lowBits, probeWidth]
    rw [← h, List.drop_append_length]
  unfold format
  by_cases hs : status = 0
  · by_cases h6 : packet.mode = 6
    · simp [hs, h6, drop]
    · by_cases h8 : packet.mode = 8
      · simp [hs, h8, drop]
      · simp [hs, h6, h8, drop]
  · simp [hs, drop]

private theorem length_encoded (w : ℕ) (b : Bool) (a v c : ℕ) :
    (encoded w b a v c).length = outputWidth w := by simp [encoded, outputWidth, probeWidth]; omega

private theorem length_runTape (p : ℕ × ℕ) (bits : List Bool) :
    (runTape p bits).length = outputWidth p.1 := by
  simp only [runTape, format, apply_ite List.length, length_encoded, ite_self]

private theorem encoded_uniform {α : Type} {enc : α ↪ List Bool} {w a v c : α → ℕ} {b : α → Bool}
    (hw : ComputableInPolyTime w enc encUnary) (hb : ComputableInPolyTime b enc encBool)
    (ha : ComputableInPolyTime a enc encNat) (hv : ComputableInPolyTime v enc encNat)
    (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun x => encoded (w x) (b x) (a x) (v x) (c x)) enc encBits := by
  unfold encoded
  exact bitsAppend
    (bitsCons hb (bitsAppend (bitsReverse.comp (bitsLow (unary_add' hw (const 1)) ha))
      (bitsReverse.comp (bitsLow hw hv)))) (bitsLow (const 3) hc)

private theorem format_uniform {α : Type} {enc : α ↪ List Bool}
    {w status : α → ℕ} {packet : α → Packet}
    (hw : ComputableInPolyTime w enc encUnary) (hs : ComputableInPolyTime status enc encNat)
    (hm : ComputableInPolyTime (fun x => (packet x).mode) enc encNat)
    (ha : ComputableInPolyTime (fun x => (packet x).a) enc encNat)
    (hb : ComputableInPolyTime (fun x => (packet x).b) enc encNat)
    (hc : ComputableInPolyTime (fun x => (packet x).c) enc encNat) :
    ComputableInPolyTime (fun x => format (w x) (status x) (packet x)) enc encBits := by
  have hmode : ComputableInPolyTime (fun x => if status x = 0 then (packet x).mode else 0)
      enc encNat := ite_decide (by fun_prop) hm (const 0)
  have htop := binary_two_pow.comp hw
  unfold format
  apply ite_decide (by fun_prop)
    (encoded_uniform hw (const false) (binary_mod' hb htop) hc (const 0))
  apply ite_decide (by fun_prop)
    (encoded_uniform hw (const true) (binary_mod' ha htop) hb (const 0))
  apply encoded_uniform hw (const false) htop (const 0)
  exact ite_decide (by fun_prop) (binary_sub' hmode (const 8)) (const 0)

/-- The physical single-tick format is a polynomial-time tape transformation. -/
theorem runTape_uniform :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × List Bool => runTape x.1 x.2)
      (encProd (encProd encUnary encUnary) encBits) encBits := by
  let ep := encProd encUnary encUnary
  have hp := fst ep encBits
  have hw := (fst encUnary encUnary).comp hp
  have hk := (snd encUnary encUnary).comp hp
  have hbits := snd ep encBits
  have hs := bitsToNat.comp (bitsTakeWithInput hbits hk)
  have hpacket := bitsDropWithInput hbits hk
  have hsiz := unary_add' hw (const 1)
  have hargs := bitsDropWithInput hpacket (const 4)
  have htail := bitsDropWithInput hargs hsiz
  let decoded (x : (ℕ × ℕ) × List Bool) := unpack x.1.1 (x.2.drop x.1.2)
  have hm : ComputableInPolyTime (fun x => (decoded x).mode) (encProd ep encBits) encNat := by
    unfold decoded unpack
    exact bitsToNat.comp (bitsTakeWithInput hpacket (const 4))
  have ha : ComputableInPolyTime (fun x => (decoded x).a) (encProd ep encBits) encNat := by
    unfold decoded unpack
    exact bitsToNat.comp (bitsTakeWithInput hargs hsiz)
  have hb : ComputableInPolyTime (fun x => (decoded x).b) (encProd ep encBits) encNat := by
    unfold decoded unpack
    exact bitsToNat.comp (bitsTakeWithInput htail hsiz)
  have hc : ComputableInPolyTime (fun x => (decoded x).c) (encProd ep encBits) encNat := by
    unfold decoded unpack
    exact bitsToNat.comp (bitsDropWithInput htail hsiz)
  exact format_uniform (packet := decoded) hw hs hm ha hb hc

/-- Polynomial-time uniform circuits for the state-gated output of one tick. -/
structure Family where
  /-- The predecessor status bits followed by the instruction packet are sole inputs. -/
  circuitry : (w k : ℕ) → Circuit signature (k + packetWidth w) (outputWidth w)
  /-- Native generation of the full gate code. Both dimensions use unary. -/
  uniform : ComputableInPolyTime (fun p : ℕ × ℕ => (circuitry p.1 p.2).code)
    (encProd encUnary encUnary) encCode
  /-- Every assignment to these two buses follows the fixed output format. -/
  correct : ∀ w k bits, List.ofFn ((circuitry w k).eval interpretation bits) =
    runTape (w,k) (List.ofFn bits)

/-- The single-tick emitter is realized by a uniform Boolean circuit family. -/
theorem exists_family : Nonempty Family := by
  let e := encProd encUnary encUnary
  let n := fun q : ℕ × ℕ => q.2 + packetWidth q.1
  let m := fun q : ℕ × ℕ => outputWidth q.1
  have hn : ComputableInPolyTime n e encUnary := by unfold n packetWidth; fun_prop
  have hm : ComputableInPolyTime m e encUnary := by unfold m; fun_prop
  obtain ⟨cs, _, hcode, _, hout⟩ := Complexity.CircuitValue.exists_uniformCircuitFamily_exact
    hn hm runTape_uniform (fun q u _ => length_runTape q u)
  refine ⟨⟨fun w k => cs (w,k), hcode, ?_⟩⟩
  intro w k bits
  simpa only [Complexity.evalCircuitOutputs_code] using
    hout (w,k) (List.ofFn bits) List.length_ofFn

/-- The physical emitter reads a predecessor status and decoded packet without a host-side
interpretation of the circuit. -/
theorem eval_family (emit : Family) {w k : ℕ} (st : BitString k)
    (packet : BitString (packetWidth w)) :
    List.ofFn ((emit.circuitry w k).eval interpretation (Fin.append st packet)) =
      format w (BitString.equivFin k st).val (unpack w (List.ofFn packet)) := by
  rw [emit.correct, runTape, List.ofFn_fin_append]
  rw [List.take_left' (by simp : (List.ofFn st).length = k),
    List.drop_left' (by simp : (List.ofFn st).length = k), ofBits_ofFn]

private abbrev auxWidth (r w k : ℕ) := rowWidth r k + (rowWidth r k + (w + 1))

private def emitterPins (r w k : ℕ) :
    Fin (k + packetWidth w) → Fin (actionWidth r w + auxWidth r w k) :=
  Fin.addCases
    (fun j => Fin.natAdd (actionWidth r w)
      (Fin.castAdd (rowWidth r k + (w + 1)) (finProdFinEquiv ((0 : Fin (r + 2)), j))))
    (fun j => Fin.castAdd (auxWidth r w k) (Fin.castAdd (r * w + 1) j))

private theorem emitterPins_val (r w k : ℕ) (i : Fin (k + packetWidth w)) :
    (emitterPins r w k i).val = if i.val < k then actionWidth r w + i.val else i.val - k := by
  refine Fin.addCases (fun lo => ?_) (fun hi => ?_) i <;>
    simp [emitterPins, finProdFinEquiv_apply_val, -Fin.natAdd_eq_addNat]

private def emitRow (emit : Family) (r w k : ℕ) :
    Circuit signature (actionWidth r w + auxWidth r w k) (outputWidth w) :=
  (emit.circuitry w k).comp (Circuit.wiring signature (emitterPins r w k))

private theorem emitRow_uniform (emit : Family) {α : Type} {enc : α ↪ List Bool} {r w k : α → ℕ}
    (hr : ComputableInPolyTime r enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => (emitRow emit (r x) (w x) (k x)).code) enc encCode := by
  have ha : ComputableInPolyTime (fun x => actionWidth (r x) (w x)) enc encUnary := by
    unfold actionWidth packetWidth; fun_prop
  have haux : ComputableInPolyTime (fun x => auxWidth (r x) (w x) (k x)) enc encUnary := by
    unfold auxWidth rowWidth; fun_prop
  have ho : ComputableInPolyTime (fun x => k x + packetWidth (w x)) enc encUnary := by
    unfold packetWidth; fun_prop
  unfold emitRow
  apply Circuit.computableInPolyTime_code_comp (unary_to_binary.comp (unary_add' ha haux))
    (emit.uniform.comp (hw.prod hk))
  apply Circuit.computableInPolyTime_code_wiring ho
  let ei := Circuit.encWithFinUnary enc (fun x => k x + packetWidth (w x))
  have hx := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  have hk' := hk.comp hx
  simp only [emitterPins_val]
  exact unary_to_binary.comp (ite_decide (unary_lt' hi hk')
    (unary_add' (ha.comp hx) hi) (unary_sub' hi hk'))

private theorem eval_emitRow (emit : Family) {r w k : ℕ} (out : BitString (actionWidth r w))
    (prior next : Row r k) (slot : Slot w) :
    List.ofFn ((emitRow emit r w k).eval interpretation (comparisonRow out prior next slot)) =
      format w (prior .status).val (tap (candidate prior) out).action := by
  have h : comparisonRow out prior next slot ∘ emitterPins r w k =
      Fin.append ((BitString.equivFin k).symm (prior .status)) (out ∘ Fin.castAdd (r * w + 1)) := by
    funext i
    refine Fin.addCases (fun lo => ?_) (fun hi => ?_) i
    · simp only [Function.comp_apply, emitterPins, Fin.addCases_left, comparisonRow,
        Fin.append_right, Fin.append_left]
      exact congrFun (block_packedRow prior (0 : Fin (r + 2))) lo
    · simp only [Function.comp_apply, emitterPins, Fin.addCases_right, comparisonRow,
        Fin.append_left, Fin.append_right]
  rw [emitRow, Circuit.eval_comp, Circuit.eval_wiring, h, eval_family, Equiv.apply_symm_apply]
  rfl

/-- Append the chronological probe and job outputs after the original state-check outputs.
Both consumers share one action stream and one copy of the auxiliary input wiring. -/
def bindEvents (emit : Family) (sel : SelectFamily) (cmp : RowAdjacency.Family) (r w k t : ℕ)
    (actions : Circuit signature (clockWidth (rowWidth r k) (w + 1) t) (t * actionWidth r w)) :
    Circuit signature (clockWidth (rowWidth r k) (w + 1) t)
      (t * ((r + 2) * 1) + t * outputWidth w) :=
  (((comparisonBank sel cmp r w k).replicate t).append ((emitRow emit r w k).replicate t)).comp
    (join actions (rowAux (rowWidth r k) (w + 1) t))

/-- The complete clock exposes the original state-check outputs followed by all event rows. -/
@[expose] def circuitry (emit : Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w k t : ℕ) (h : w ≤ k) (p : List (Instruction .exact r)) :
    Circuit signature (clockWidth (rowWidth r k) (w + 1) t)
      (t * ((r + 2) * 1) + t * outputWidth w) :=
  bindEvents emit sel cmp r w k t (actionClock addr family alu w k t h p)

/-- Generating the event-output clock requires just the one shared action producer. -/
theorem bindEvents_uniform (emit : Family) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    {α : Type} {enc : α ↪ List Bool} {r w k t : α → ℕ}
    {run : (x : α) → Circuit signature (clockWidth (rowWidth (r x) (k x)) (w x + 1) (t x))
      (t x * actionWidth (r x) (w x))}
    (hr : ComputableInPolyTime r enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hact : ComputableInPolyTime (fun x => (run x).code) enc encCode) :
    ComputableInPolyTime (fun x => (bindEvents emit sel cmp (r x) (w x) (k x) (t x) (run x)).code)
      enc encCode := by
  have hd := unary_mul' (unary_add' hr (const 2)) hk
  have hs := unary_add' hw (const 1)
  have hn := unary_add' (unary_add' hd (unary_mul' ht hd)) (unary_mul' ht hs)
  have ha : ComputableInPolyTime (fun x => actionWidth (r x) (w x)) enc encUnary := by
    unfold actionWidth packetWidth; fun_prop
  have hx := unary_add' hd (unary_add' hd hs)
  have hrow := unary_to_binary.comp (unary_add' ha hx)
  unfold bindEvents
  exact Circuit.computableInPolyTime_code_comp (unary_to_binary.comp hn)
    (Circuit.computableInPolyTime_code_append
      (unary_to_binary.comp (unary_mul' ht (unary_add' ha hx)))
      (Circuit.computableInPolyTime_code_replicate hrow ht
        (comparisonBank_uniform sel cmp hr hw hk))
      (Circuit.computableInPolyTime_code_replicate hrow ht (emitRow_uniform emit hr hw hk)))
    (join_uniform hn ht ha hx hact (rowAux_uniform hd hs ht))

/-- The comparison-output prefix is precisely the original public state check. -/
theorem eval_circuitry_checks (emit : Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r w k t : ℕ} (h : w ≤ k) (p : List (Instruction .exact r))
    (x : BitString (clockWidth (rowWidth r k) (w + 1) t)) :
    (circuitry emit addr sel cmp family alu w k t h p).eval interpretation x ∘ Fin.castAdd _ =
      (PublicClock.circuitry addr sel cmp family alu w k t h p).eval interpretation x := by
  funext j
  simp only [circuitry, bindEvents, PublicClock.circuitry, PublicClock.bindActions,
    Circuit.eval_comp, Circuit.eval_append, Function.comp_apply, Fin.append_left]

/-- Every physical event row comes from the actual shared packet and its guessed predecessor. -/
theorem eval_circuitry_event (emit : Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r w k t : ℕ} (h : w ≤ k) (p : List (Instruction .exact r))
    (start : Row r k) (ys : Fin t → Row r k) (xs : Fin t → Slot w) (j : Fin t) :
    let bits := Fin.append (Fin.append (packedRow start) ((rowBits r k t).symm ys)) (slotBits xs)
    let result := (circuitry emit addr sel cmp family alu w k t h p).eval interpretation bits
    let y := previous start ys j
    List.ofFn (BitString.block (result ∘ Fin.natAdd (t * ((r + 2) * 1))) j) =
      format w (y .status).val
        (actionSignals addr family alu p (previous start ys) xs j).action := by
  intro bits result y
  have hs : result ∘ Fin.natAdd (t * ((r + 2) * 1)) =
      ((emitRow emit r w k).replicate t).eval interpretation
        ((join (actionClock addr family alu w k t h p) (rowAux (rowWidth r k) (w + 1) t)).eval
          interpretation bits) := by
    funext i
    simp only [result, circuitry, bindEvents, Circuit.eval_comp, Circuit.eval_append,
      Function.comp_apply, Fin.append_right]
  have haux : BitString.block ((rowAux (rowWidth r k) (w + 1) t).eval interpretation bits) j =
      Fin.append (packedRow y) (Fin.append (packedRow (ys j))
        (Fin.append ((BitString.equivFin w).symm (xs j).2) (fun _ => (xs j).1))) :=
    block_rowAux start ys xs j
  simp only [hs, Circuit.eval_replicate, block_blockMap, block_join, haux]
  rw [show Fin.append _ _ = comparisonRow
    (BitString.block ((actionClock addr family alu w k t h p).eval interpretation bits) j)
    y (ys j) (xs j) from rfl, eval_emitRow]
  have hsig := actionClock_signals addr family alu h p xs start ys j
  change tap (candidate y)
    (BitString.block ((actionClock addr family alu w k t h p).eval interpretation bits) j) =
      _ at hsig
  rw [hsig]

/-- The event format depends only on the predecessor status and the active semantic packet.
Inactive rows mask the packet, regardless of the value fetched at the reserved ROM address. -/
theorem eval_circuitry_event_state (emit : Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r w k t : ℕ} (h : w ≤ k) (p : List (Instruction .exact r))
    (start : Row r k) (ys : Fin t → Row r k) (xs : Fin t → Slot w) (j : Fin t) :
    let bits := Fin.append (Fin.append (packedRow start) ((rowBits r k t).symm ys)) (slotBits xs)
    let result := (circuitry emit addr sel cmp family alu w k t h p).eval interpretation bits
    let y := previous start ys j
    List.ofFn (BitString.block (result ∘ Fin.natAdd (t * ((r + 2) * 1))) j) =
      format w (y .status).val (clockSignals family alu w p (readRow y) (xs j)).action := by
  have he := eval_circuitry_event emit addr sel cmp family alu h p start ys xs j
  dsimp only at he ⊢
  rw [he]
  by_cases hz : ((previous start ys j) .status).val = 0
  · rw [actionSignals_running addr family alu p (previous start ys) xs j hz]
    simp [readRow, hz, clockSignals, candidate]
  · simp [format, hz]

private def probePins (checks t w : ℕ) :
    Fin (t * probeWidth w) → Fin (checks + t * outputWidth w) :=
  fun i => let j := finProdFinEquiv.symm i
    Fin.natAdd checks (finProdFinEquiv (j.1, Fin.castAdd 3 j.2))

private theorem probePins_val (checks t w : ℕ) (i : Fin (t * probeWidth w)) :
    (probePins checks t w i).val =
      checks + (i.val % probeWidth w + outputWidth w * (i.val / probeWidth w)) := rfl

/-- Retain the physical clock outputs and append the verdict of the shared memory sorter. -/
def checkMemory {n checks t w : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (out : Circuit signature n (checks + t * outputWidth w)) :
    Circuit signature n ((checks + t * outputWidth w) + 1) :=
  ((Circuit.id signature (checks + t * outputWidth w)).append
    ((Probe.adviceTraceCheck (w + 1) w t advice).comp
      (Circuit.wiring signature (probePins checks t w)))).comp out

/-- Generate the memory verdict and all original outputs using just one copy of the
clock and the exact fixed-advice memory compiler. -/
theorem checkMemory_uniform {α : Type} {enc : α ↪ List Bool} {n checks t w : α → ℕ}
    {advice : (x : α) → List (Fin (2 ^ (w x + 1)) × Fin (2 ^ w x))}
    {out : (x : α) → Circuit signature (n x) (checks x + t x * outputWidth (w x))}
    (hn : ComputableInPolyTime n enc encNat) (hp : ComputableInPolyTime checks enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hadvice : ComputableInPolyTime (fun x => (advice x).map fun p => (p.1.val, p.2.val))
      enc (encList (encProd encNat encNat)))
    (hout : ComputableInPolyTime (fun x => (out x).code) enc encCode) :
    ComputableInPolyTime (fun x => (checkMemory (advice x) (out x)).code) enc encCode := by
  have ha := unary_add' hw (const 1)
  have hprobe := unary_add' (unary_add' ha hw) (const 1)
  have hslot := unary_add' hprobe (const 3)
  have hwidth := unary_add' hp (unary_mul' ht hslot)
  have hb := unary_to_binary.comp hwidth
  unfold checkMemory
  apply Circuit.computableInPolyTime_code_comp hn _ hout
  apply Circuit.computableInPolyTime_code_append hb (Circuit.computableInPolyTime_code_id hwidth)
  apply Circuit.computableInPolyTime_code_comp hb
    (Probe.adviceTraceCheck_uniform ha hw ht hadvice)
  apply Circuit.computableInPolyTime_code_wiring (unary_mul' ht hprobe)
  let ei := Circuit.encWithFinUnary enc (fun x => t x * probeWidth (w x))
  have hx := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have i := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  have s := hprobe.comp hx
  simp only [probePins_val]
  exact unary_to_binary.comp (unary_add' (hp.comp hx)
    (unary_add' (unary_mod' i s) (unary_mul' (hslot.comp hx) (unary_div' i s))))

/-- The leading clock outputs are preserved verbatim. -/
theorem eval_checkMemory_outputs {n checks t w : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (out : Circuit signature n (checks + t * outputWidth w)) (x : BitString n) :
    (checkMemory advice out).eval interpretation x ∘ Fin.castSucc = out.eval interpretation x := by
  funext i
  simp only [checkMemory, Circuit.eval_comp, Circuit.eval_append, Function.comp_apply,
    show i.castSucc = Fin.castAdd 1 i from rfl, Fin.append_left]
  rfl

/-- The final output recognizes replay of the raw probe wires from the fixed advice memory. -/
theorem eval_checkMemory_verdict {n checks t w : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (out : Circuit signature n (checks + t * outputWidth w)) (x : BitString n) :
    (checkMemory advice out).eval interpretation x (Fin.last _) = true ↔
      (Probe.replayMemory (List.ofFn fun j =>
        Probe.readProbe (w + 1) w
          (BitString.block (out.eval interpretation x ∘ Fin.natAdd checks) j ∘ Fin.castAdd 3))
        (Probe.adviceMemory advice)).isSome := by
  rw [checkMemory, Circuit.eval_comp, Circuit.eval_append,
    show Fin.last (checks + t * outputWidth w) = Fin.natAdd (checks + t * outputWidth w) 0 from rfl,
    Fin.append_right, Circuit.eval_comp, Circuit.eval_wiring, Probe.eval_adviceTraceCheck]
  have h : (Probe.readProbe (w + 1) w ∘
      BitString.block (out.eval interpretation x ∘ probePins checks t w)) =
      (fun j => Probe.readProbe (w + 1) w
        (BitString.block (out.eval interpretation x ∘ Fin.natAdd checks) j ∘ Fin.castAdd 3)) := by
    funext j
    apply congrArg (Probe.readProbe (w + 1) w)
    funext i
    simp only [BitString.block_apply, Function.comp_apply, probePins, Equiv.symm_apply_apply]
  rw [h]

/-- The probe encoded in the leading wires of a physical event row. -/
@[expose] def readProbe (w : ℕ) (bits : BitString (outputWidth w)) : Probe :=
  Probe.readProbe (w + 1) w (bits ∘ Fin.castAdd 3)

private def command : ℕ → Option Command
  | 1 => some .beginJob
  | 2 => some (.bit false)
  | 3 => some (.bit true)
  | 4 => some .endJob
  | _ => none

/-- Decode the trailing three bits as an optional job command. -/
def readCommand (w : ℕ) (bits : BitString (outputWidth w)) : Option Command :=
  command (BitString.equivFin 3 (bits ∘ Fin.natAdd (probeWidth w))).val

/-- The extra address receives a zero read at every slot without a native memory operation. -/
@[expose] def idleProbe (w : ℕ) : Probe := .read (2 ^ w) 0

private theorem highBits_list {w : ℕ} (v : Fin (2 ^ w)) :
    (BitString.lowBits w v.val).reverse = List.ofFn (BitString.highBits w v) := by
  rw [BitString.lowBits_eq_ofFn_equivFin_symm, Cslib.ForMathlib.List.reverse_ofFn]
  congr 1 with i : 1
  rw [BitString.equivFin_symm_apply, BitString.highBits_apply_testBit v.isLt]

private theorem decode_encoded {w : ℕ} (tag : Bool)
    (addr : Fin (2 ^ (w + 1))) (value : Fin (2 ^ w)) (code : Fin (2 ^ 3))
    (bits : BitString (outputWidth w))
    (he : List.ofFn bits = encoded w tag addr value code) :
    readProbe w bits = (if tag then .write addr value else .read addr value) ∧
      readCommand w bits = command code.val := by
  have hx :
      bits = Fin.append (Probe.probeBits tag addr value) ((BitString.equivFin 3).symm code) := by
    apply List.ofFn_inj.mp
    rw [he, List.ofFn_fin_append]
    unfold encoded Probe.probeBits
    rw [List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, List.ofFn_fin_append,
      ← highBits_list, ← BitString.lowBits_eq_ofFn_equivFin_symm]
  rw [hx]
  have hl : Fin.append (Probe.probeBits tag addr value) ((BitString.equivFin 3).symm code) ∘
      Fin.castAdd 3 = Probe.probeBits tag addr value := by funext i; simp
  have hr : Fin.append (Probe.probeBits tag addr value) ((BitString.equivFin 3).symm code) ∘
      Fin.natAdd (probeWidth w) = (BitString.equivFin 3).symm code := by funext i; simp
  simp only [readProbe, readCommand, hl, hr, Equiv.apply_symm_apply, Probe.readProbe_probeBits,
    and_self]

private theorem decode_idle {w code : ℕ} (hc : code < 8) (bits : BitString (outputWidth w))
    (he : List.ofFn bits = encoded w false (2 ^ w) 0 code) :
    readProbe w bits = idleProbe w ∧ readCommand w bits = command code := by
  have ha : 2 ^ w < 2 ^ (w + 1) := by rw [pow_succ]; have := Nat.two_pow_pos w; omega
  simpa only [Bool.false_eq_true, ite_false, idleProbe] using
    decode_encoded false ⟨2 ^ w, ha⟩ ⟨0, Nat.two_pow_pos _⟩ ⟨code, hc⟩ bits he

/-- Any inactive predecessor emits a reserved read and an empty command slot. -/
theorem decode_inactive {w status : ℕ} (packet : Packet) (hs : status ≠ 0)
    (bits : BitString (outputWidth w)) (hb : List.ofFn bits = format w status packet) :
    readProbe w bits = idleProbe w ∧ readCommand w bits = none := by
  have he : List.ofFn bits = encoded w false (2 ^ w) 0 0 := by
    simpa [format, hs] using hb
  exact decode_idle (by decide) bits he

private theorem decode_read {w a v : ℕ} (ha : Fits w a) (hv : Fits w v)
    (bits : BitString (outputWidth w)) (hb : List.ofFn bits = encoded w false a v 0) :
    readProbe w bits = .read a v ∧ readCommand w bits = none := by
  have ha' : a < 2 ^ (w + 1) := ha.trans (by rw [pow_succ]; have := Nat.two_pow_pos w; omega)
  simpa only [Bool.false_eq_true, ite_false, Fin.val_zero, command] using
    decode_encoded false ⟨a, ha'⟩ ⟨v, hv⟩ 0 bits hb

private theorem decode_write {w a v : ℕ} (ha : Fits w a) (hv : Fits w v)
    (bits : BitString (outputWidth w)) (hb : List.ofFn bits = encoded w true a v 0) :
    readProbe w bits = .write a v ∧ readCommand w bits = none := by
  have ha' : a < 2 ^ (w + 1) := ha.trans (by rw [pow_succ]; have := Nat.two_pow_pos w; omega)
  simpa only [ite_true, Fin.val_zero, command] using
    decode_encoded true ⟨a, ha'⟩ ⟨v, hv⟩ 0 bits hb

/-- Remove the reserved no-operation probe to read the native access from this event row. -/
@[expose] def readAccess (w : ℕ) (bits : BitString (outputWidth w)) : List Probe :=
  let p := readProbe w bits
  if p.address = 2 ^ w then [] else [p]

/-- Removing the reserved read from one output row yields an empty access list. -/
theorem readAccess_idle {w : ℕ} {bits : BitString (outputWidth w)}
    (h : readProbe w bits = idleProbe w) : readAccess w bits = [] := by
  simp [readAccess, h, idleProbe, Probe.address]

private theorem decode_active_read {w a v : ℕ} {bits : BitString (outputWidth w)}
    (h : ∀ p ∈ [Probe.read a v], Fits w p.address ∧ Fits w p.value)
    (hb : List.ofFn bits = encoded w false (a % 2 ^ w) v 0) :
    readAccess w bits = [.read a v] ∧ (readCommand w bits).toList = [] ∧
      (readProbe w bits).address ≠ 2 ^ w := by
  obtain ⟨ha, hv⟩ := h _ (List.mem_singleton_self _)
  change a < 2 ^ w at ha
  change v < 2 ^ w at hv
  rw [Nat.mod_eq_of_lt ha] at hb
  obtain ⟨hr, hc⟩ := decode_read ha hv bits hb
  simp [readAccess, hr, hc, Probe.address, Nat.ne_of_lt ha]

private theorem decode_active_write {w a v : ℕ} {bits : BitString (outputWidth w)}
    (h : ∀ p ∈ [Probe.write a v], Fits w p.address ∧ Fits w p.value)
    (hb : List.ofFn bits = encoded w true (a % 2 ^ w) v 0) :
    readAccess w bits = [.write a v] ∧ (readCommand w bits).toList = [] ∧
      (readProbe w bits).address ≠ 2 ^ w := by
  obtain ⟨ha, hv⟩ := h _ (List.mem_singleton_self _)
  change a < 2 ^ w at ha
  change v < 2 ^ w at hv
  rw [Nat.mod_eq_of_lt ha] at hb
  obtain ⟨hr, hc⟩ := decode_write ha hv bits hb
  simp [readAccess, hr, hc, Probe.address, Nat.ne_of_lt ha]

/-- A running packet with a valid bounded event decodes to its native access and command.
A reserved-address read is possible only when the event has no access. -/
theorem decode_active {r w : ℕ} (packet : Packet) (s : Registers r) (arith : Result r)
    (event : Event r) (hm : packet.mode < 16) (he : packet.event s arith = some event)
    (hf : ∀ p ∈ event.log, Fits w p.address ∧ Fits w p.value)
    (bits : BitString (outputWidth w)) (hb : List.ofFn bits = format w 0 packet) :
    readAccess w bits = event.log ∧ (readCommand w bits).toList = event.commands ∧
      ((readProbe w bits).address = 2 ^ w → readProbe w bits = idleProbe w) := by
  have idle {i : ℕ} (hi : i < 8) (hb' : List.ofFn bits = encoded w false (2 ^ w) 0 i) :
      readAccess w bits = [] ∧ (readCommand w bits).toList = (command i).toList ∧
        ((readProbe w bits).address = 2 ^ w → readProbe w bits = idleProbe w) := by
    obtain ⟨hp, hc⟩ := decode_idle hi bits hb'
    exact ⟨readAccess_idle hp, congrArg Option.toList hc, fun _ => hp⟩
  rcases packet with ⟨mode, a, b, c⟩
  change mode < 16 at hm
  interval_cases mode
  all_goals norm_num [Packet.event] at he
  all_goals first | subst event | obtain ⟨_, rfl⟩ := he
  all_goals
    conv at hb => rhs; norm_num [format]
    first
    | exact idle (by decide) hb
    | obtain ⟨hp, hc, hne⟩ := decode_active_read (bits := bits) hf hb
      exact ⟨hp, hc, fun h => False.elim (hne h)⟩
    | obtain ⟨hp, hc, hne⟩ := decode_active_write (bits := bits) hf hb
      exact ⟨hp, hc, fun h => False.elim (hne h)⟩

end Cslib.WordRAM.RegisterTrace.Compiler.EventOutput
