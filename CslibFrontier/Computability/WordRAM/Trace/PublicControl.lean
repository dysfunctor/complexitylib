/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ExactArithmetic
public import CslibFrontier.Computability.WordRAM.Trace.BinaryJobs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# Public instruction control, probes and issued commands

A fixed-width circuit reads a decoded instruction, the register file and the public
binary-choice and load slots. Its effect identifies the next control action, memory
address and value, or job command. The register-arithmetic action uses the checked
arithmetic circuit. The other actions route words or advance the program counter.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicControl

open Circuits Circuits.Boolean BinaryChoice Jobs Turing.MultiTapeTM ComputableInPolyTime

variable {r : ℕ}

/-- Four-bit action and three word buses. Each action uses the buses indicated by its
decoder; unused buses are zero. -/
structure Packet where
  /-- Action identifier. -/
  mode : ℕ
  /-- First operand. -/
  a : ℕ
  /-- Second operand. -/
  b : ℕ
  /-- Third operand. -/
  c : ℕ
  deriving DecidableEq, Repr

private def dispatch {α : Type} (out : ℕ → ℕ → ℕ → ℕ → α)
    (tag d target left right : ℕ) (bit : Bool) (claim : ℕ) : α :=
  if tag ≠ 14 ∧ claim ≠ 0 then out 0 0 0 0
  else if tag ≠ 20 ∧ bit then out 0 0 0 0
  else if tag = 0 then out 2 0 0 0
  else if tag < 14 then out 1 0 0 0
  else if tag = 14 then out 6 d right claim
  else if tag = 15 then out 8 left right 0
  else if tag = 16 then out 5 d 0 0
  else if tag = 17 then (if left = right then out 5 target 0 0 else out 3 0 0 0)
  else if tag = 18 then (if left < right then out 5 target 0 0 else out 3 0 0 0)
  else if tag = 19 then out 4 left 0 0
  else if tag = 20 then (if right = 1 then out 7 d bit.toNat 0 else out 0 0 0 0)
  else if tag = 21 then out 9 0 0 0
  else if tag = 22 then
    (if left = 0 then out 10 0 0 0 else if left = 1 then out 11 0 0 0 else out 0 0 0 0)
  else if tag = 23 then out 12 0 0 0 else out 2 0 0 0

/-- Resolve the control action using the register words actually selected by operands A and B. -/
def packet (f : Fields) (left right : ℕ) (bit : Bool) (claim : ℕ) : Packet :=
  dispatch Packet.mk f.opcode.val f.a f.c left right bit claim

/-- Decode the action as a native transition and its probe and job command. The arithmetic
result is used only when the fetched opcode selects the checked arithmetic datapath. -/
@[expose] def Packet.event {r : ℕ} (e : Packet) (s : Registers r) (arith : Result r) :
    Option (Event r) :=
  let advance := fun cmds ps => some (Event.mk (.next ⟨s.pc + 1,s.regs⟩) ps cmds)
  let put := fun d v ps => if hd : d < r then some (Event.mk
    (.next ⟨s.pc + 1,Function.update s.regs ⟨d,hd⟩ v⟩) ps []) else none
  match e.mode with
  | 1 => some ⟨arith,[],[]⟩
  | 2 => some ⟨.fault,[],[]⟩
  | 3 => advance [] []
  | 4 => some ⟨.halt e.a,[],[]⟩
  | 5 => some ⟨.next ⟨e.a,s.regs⟩,[],[]⟩
  | 6 => put e.a e.c [.read e.b e.c]
  | 7 => put e.a e.b []
  | 8 => advance [] [.write e.a e.b]
  | 9 => advance [.beginJob] []
  | 10 => advance [.bit false] []
  | 11 => advance [.bit true] []
  | 12 => advance [.endJob] []
  | _ => none

/-- Read the operand register when its number belongs to the register file. -/
def register (s : Registers r) (i : ℕ) : ℕ := if h : i < r then s.regs ⟨i,h⟩ else 0

private theorem register_at (s : Registers r) (i : Fin r) : register s i.val = s.regs i := by
  simp [register, i.isLt]

/-- The decoded control action gives the exact local transition checked on native binary job
paths, including the forced zero slots and rejection of nonbinary requests and nonbit appends. -/
theorem event_packet (w : ℕ) (p : List (Instruction .exact r)) (s : Registers r) (x : Slot w)
    (hs : ∀ i, Fits w (s.regs i)) (arithmetic : Result r)
    (har : ∀ o, ExactArithmetic.Writes o → p[s.pc]? = some (.native (.op o)) →
      arithmetic = tick w (erase p) s x.2.val) :
    let f := fields p[s.pc]?
    (packet f (register s f.a) (register s f.b) x.1 x.2.val).event s
      arithmetic = nativeEvent w p s x := by
  rcases x with ⟨bit,q⟩
  dsimp only
  cases hp : p[s.pc]? with
  | none =>
    cases bit <;> by_cases hq : q.val = 0 <;>
      simp [nativeEvent, emit, loadAddress, localTick_fetch, probes, tick, step,
        Registers.attach, forget, getElem?_erase, hp, packet, fields, dispatch, Packet.event, hq]
  | some ins =>
    have he : (erase p)[s.pc]? = some (ins.erase s.pc) := by rw [getElem?_erase, hp]; rfl
    cases ins with
    | native i =>
      cases i with
      | op o =>
        cases o with
        | const d v | copy d v =>
          have heq : arithmetic = tick w (erase p) s q.val := by
            first | exact har _ (.literal _ _) hp | exact har _ (.copy _ _) hp
          rw [heq]
          cases bit <;> by_cases hq : q.val = 0 <;>
            simp [nativeEvent, emit, loadAddress, localTick_fetch, probes, Op.probes, he, hp,
              Instruction.erase, packet, fields, dispatch, Packet.event, hq]
        | alu op d args =>
          cases op with
          | width =>
            have hw : ExactArithmetic.Writes (.alu .width d args) := by
              convert ExactArithmetic.Writes.width d using 1
              unfold Op.exactWidth
              congr 1
              funext i
              exact Fin.elim0 i
            rw [har _ hw hp]
            cases bit <;> by_cases hq : q.val = 0 <;>
              simp [nativeEvent, emit, loadAddress, localTick_fetch, probes, Op.probes, he, hp,
                Instruction.erase, packet, fields, dispatch, Packet.event, hq]
          | bin op =>
            change Fin 2 → Fin r at args
            have hw : ExactArithmetic.Writes (.alu (.bin op) d args) := by
              convert ExactArithmetic.Writes.binary op d (args 0) (args 1) using 1
              congr 1
              funext i
              have hv : ∀ j : Fin 2, args j = (![args 0,args 1] : Fin 2 → Fin r) j := by
                rw [Fin.forall_fin_two]
                simp
              exact hv i
            rw [har _ hw hp]
            have hpos : 0 < (binaryTag op).val := by cases op <;> decide
            have hlt : (binaryTag op).val < 14 := by cases op <;> decide
            cases bit <;> by_cases hq : q.val = 0 <;>
              simp [nativeEvent, emit, loadAddress, localTick_fetch, probes, Op.probes, he, hp,
                Instruction.erase, packet, fields, dispatch, Packet.event, hq,
                show (binaryTag op).val ≠ 0 by omega, show (binaryTag op).val ≠ 14 by omega,
                show (binaryTag op).val ≠ 20 by omega, hlt]
        | load d a | store d a =>
          cases bit <;> by_cases hq : q.val = 0 <;>
            simp [nativeEvent, emit, loadAddress, localTick_fetch, probes, Op.probes, he, hp,
              Instruction.erase, packet, fields, dispatch, Packet.event, hq, register_at, tick,
              step, Registers.attach, forget, Data.set, Data.write, d.isLt]
      | jump v | halt v =>
        cases bit <;> by_cases hq : q.val = 0 <;>
          simp [nativeEvent, emit, loadAddress, localTick_fetch, probes, he, hp, Instruction.erase,
            packet, fields, dispatch, Packet.event, hq, register_at, tick, step, Registers.attach,
            forget]
      | branch cond v =>
        cases cond with
        | eq a b | lt a b =>
          cases bit <;> by_cases hq : q.val = 0 <;> by_cases hl : s.regs a < s.regs b <;>
            by_cases heq : s.regs a = s.regs b <;>
            simp [nativeEvent, emit, loadAddress, localTick_fetch, probes, he, hp,
              Instruction.erase, packet, fields, dispatch, Packet.event, register_at, tick, step,
              Registers.attach, forget, hq, hl, heq]
      | rand d a =>
        have hfit (h : s.regs a = 1) : Fits w 1 := h ▸ hs a
        cases bit <;> by_cases hq : q.val = 0 <;> by_cases hb : s.regs a = 1 <;>
          simp [nativeEvent, emit, loadAddress, localTick_fetch, probes, he, hp, Instruction.erase,
            packet, fields, dispatch, Packet.event, hq, register_at, hb, hs, hfit, d.isLt]
    | beginJob | endJob =>
      cases bit <;> by_cases hq : q.val = 0 <;>
        simp [nativeEvent, emit, loadAddress, localTick_fetch, probes, he, hp, Instruction.erase,
          packet, fields, dispatch, Packet.event, hq, tick, step, Registers.attach, forget]
    | appendBit i =>
      cases bit <;> by_cases hq : q.val = 0 <;>
        cases hv : s.regs i with
        | zero => simp [nativeEvent, emit, loadAddress, localTick_fetch, probes, he, hp,
            Instruction.erase, packet, fields, dispatch, Packet.event, hq, register_at, hv, tick,
            step, Registers.attach, forget]
        | succ v => cases v <;> simp [nativeEvent, emit, loadAddress, localTick_fetch, probes, he,
            hp, Instruction.erase, packet, fields, dispatch, Packet.event, hq, register_at, hv,
            tick, step, Registers.attach, forget]


/-- Encode the four-bit action and its three word operands. One spare operand bit
represents the choice value even at zero word width. -/
def pack (w mode a b c : ℕ) : List Bool :=
  BitString.lowBits 4 mode ++ (BitString.lowBits (w + 1) a ++
    (BitString.lowBits (w + 1) b ++ BitString.lowBits (w + 1) c))

/-- Decode the physical packet wires. -/
@[expose] def unpack (w : ℕ) (bits : List Bool) : Packet :=
  let args := bits.drop 4
  let hi := args.drop (w + 1)
  ⟨ofBits (bits.take 4), ofBits (args.take (w + 1)), ofBits (hi.take (w + 1)),
   ofBits (hi.drop (w + 1))⟩

/-- Every decoded physical packet has a four-bit action and three word-plus-one-bit operands. -/
theorem unpack_bounds (w : ℕ) (bits : BitString (4 + ((w + 1) + ((w + 1) + (w + 1))))) :
    let e := unpack w (List.ofFn bits)
    e.mode < 16 ∧ Fits (w + 1) e.a ∧ Fits (w + 1) e.b ∧ Fits (w + 1) e.c := by
  have hb (n : ℕ) (xs : List Bool) (h : xs.length ≤ n) : Fits n (ofBits xs) :=
    (ofBits_lt_two_pow xs).trans_le (Nat.pow_le_pow_right (by decide) h)
  dsimp only [unpack]
  refine ⟨hb 4 _ (by simp), hb _ _ (by simp), hb _ _ (by simp), hb _ _ ?_⟩
  simp
  omega

private theorem unpack_pack (w m a b c : ℕ) (hm : m < 16) (ha : Fits (w + 1) a)
    (hb : Fits (w + 1) b) (hc : Fits (w + 1) c) :
    unpack w (pack w m a b c) = ⟨m,a,b,c⟩ := by
  have ht (n v : ℕ) (tail : List Bool) : ((BitString.lowBits n v) ++ tail).take n =
      BitString.lowBits n v := List.take_left' (by simp)
  have hd (n v : ℕ) (tail : List Bool) : ((BitString.lowBits n v) ++ tail).drop n = tail :=
    List.drop_left' (by simp)
  simp only [unpack, pack, ht, hd, ofBits_lowBits (show m < 2 ^ 4 from hm),
    ofBits_lowBits ha, ofBits_lowBits hb, ofBits_lowBits hc]

private theorem unpack_dispatch (w t d c a b q : ℕ) (bit : Bool)
    (hd : Fits w d) (hc : Fits w c) (ha : Fits w a) (hb : Fits w b) (hq : Fits w q) :
    unpack w (dispatch (pack w) t d c a b bit q) = dispatch Packet.mk t d c a b bit q := by
  have up (v : ℕ) (h : Fits w v) : Fits (w + 1) v := h.trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.le_succ w))
  have hz : Fits (w + 1) 0 := Nat.two_pow_pos _
  have hbit : Fits (w + 1) bit.toNat := by
    have h := Nat.two_pow_pos w
    cases bit <;> simp [Fits, pow_succ]; omega
  have eq0 := unpack_pack w 0 0 0 0 (by decide) hz hz hz
  have eq1 := unpack_pack w 2 0 0 0 (by decide) hz hz hz
  have eq2 := unpack_pack w 1 0 0 0 (by decide) hz hz hz
  have eq3 := unpack_pack w 6 d b q (by decide) (up d hd) (up b hb) (up q hq)
  have eq4 := unpack_pack w 8 a b 0 (by decide) (up a ha) (up b hb) hz
  have eq5 := unpack_pack w 5 d 0 0 (by decide) (up d hd) hz hz
  have eq6 := unpack_pack w 5 c 0 0 (by decide) (up c hc) hz hz
  have eq7 := unpack_pack w 3 0 0 0 (by decide) hz hz hz
  have eq8 := unpack_pack w 4 a 0 0 (by decide) (up a ha) hz hz
  have eq9 := unpack_pack w 7 d bit.toNat 0 (by decide) (up d hd) hbit hz
  have eq10 := unpack_pack w 9 0 0 0 (by decide) hz hz hz
  have eq11 := unpack_pack w 10 0 0 0 (by decide) hz hz hz
  have eq12 := unpack_pack w 11 0 0 0 (by decide) hz hz hz
  have eq13 := unpack_pack w 12 0 0 0 (by decide) hz hz hz
  simp only [dispatch, apply_ite (unpack w), eq0, eq1, eq2, eq3, eq4, eq5,
    eq6, eq7, eq8, eq9, eq10, eq11, eq12, eq13]

/-- Wire one decoded instruction row, register file, load word and binary choice. -/
@[expose] def encodeInputs {r w : ℕ} (row : BitString (aluWidth w)) (regs : BitString (r * w))
    (bit : Bool) (claim : BitString w) : BitString (aluWidth w + (r * w + (w + 1))) :=
  Fin.append row (Fin.append regs (Fin.append claim (fun _ => bit)))

/-- Tape evaluation of the fetched address, register-value and slot-dependent packet. -/
def runTape (r w : ℕ) (u : List Bool) : List Bool :=
  let tag := (u.take 32).idxOf true
  let args := u.drop 32
  let d := ofBits (args.take w)
  let rest := args.drop w
  let a := ofBits (rest.take w)
  let hi := rest.drop w
  let c := ofBits (hi.take w)
  let tail := hi.drop w
  let regs := tail.take (r * w)
  let slots := tail.drop (r * w)
  dispatch (pack w) tag d c (ExactArithmetic.readReg r w d regs)
    (ExactArithmetic.readReg r w a regs) (slots.getD w false) (ofBits (slots.take w))

private theorem pack_poly {α : Type} {enc : α ↪ List Bool} {w m a b c : α → ℕ}
    (hw : ComputableInPolyTime w enc encUnary) (hm : ComputableInPolyTime m enc encNat)
    (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun x => pack (w x) (m x) (a x) (b x) (c x)) enc encBits := by
  unfold pack; fun_prop

private theorem dispatch_poly {α : Type} {enc : α ↪ List Bool} {w t d c a b q : α → ℕ}
    {bit : α → Bool} (hw : ComputableInPolyTime w enc encUnary)
    (ht : ComputableInPolyTime t enc encNat) (hd : ComputableInPolyTime d enc encNat)
    (hc : ComputableInPolyTime c enc encNat) (ha : ComputableInPolyTime a enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hbit : ComputableInPolyTime bit enc encBool)
    (hq : ComputableInPolyTime q enc encNat) :
    ComputableInPolyTime (fun x => dispatch (pack (w x)) (t x) (d x) (c x) (a x) (b x)
      (bit x) (q x)) enc encBits := by
  have hn : ComputableInPolyTime (fun x => (bit x).toNat) enc encNat := by
    have he (x : α) : (bit x).toNat = if bit x then 1 else 0 := by cases bit x <;> rfl
    simp only [he]
    exact ite' hbit (const 1) (const 0)
  unfold dispatch
  repeat' apply ite_decide (by fun_prop)
  all_goals apply pack_poly hw <;> fun_prop

/-- Native polynomial-time packet computation on the complete register file and choice slots. -/
theorem runTape_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => runTape p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encBits) encBits := by
  have hp := fst (encProd encUnary encUnary) encBits
  have hr := (fst encUnary encUnary).comp hp
  have hw := (snd encUnary encUnary).comp hp
  have hu := snd (encProd encUnary encUnary) encBits
  have ht := unary_to_binary.comp (idxOfWithInput
    (bitsToList.comp (bitsTakeWithInput hu (const 32))) (const true))
  have hargs := bitsDropWithInput hu (const 32)
  have hd := bitsToNat.comp (bitsTakeWithInput hargs hw)
  have hrest := bitsDropWithInput hargs hw
  have ha := bitsToNat.comp (bitsTakeWithInput hrest hw)
  have hhi := bitsDropWithInput hrest hw
  have hc := bitsToNat.comp (bitsTakeWithInput hhi hw)
  have htail := bitsDropWithInput hhi hw
  have hrw := unary_mul' hr hw
  have hregs := bitsTakeWithInput htail hrw
  have hs := bitsDropWithInput htail hrw
  exact dispatch_poly hw ht hd hc (ExactArithmetic.readReg_poly hr hw hd hregs)
    (ExactArithmetic.readReg_poly hr hw ha hregs) (bitsGetDWithInput hs hw false)
    (bitsToNat.comp (bitsTakeWithInput hs hw))


private theorem readReg_total {r w : ℕ} (pc : ℕ) (regs : BitString (r * w)) (i : ℕ) :
    ExactArithmetic.readReg r w i (List.ofFn regs) = register ⟨pc,regWords regs⟩ i := by
  by_cases hi : i < r
  · simpa [register, hi] using ExactArithmetic.readReg_eq regs (⟨i,hi⟩ : Fin r)
  · have hd : (List.ofFn regs).drop (r * w) = [] := List.drop_eq_nil_of_le (by simp)
    simp [ExactArithmetic.readReg, Nat.min_eq_left (by omega : r ≤ i), hd, register, hi, ofBits]

private theorem run_fields {r w : ℕ} (pc : ℕ) (regs : BitString (r * w)) (f : Fields)
    (bit : Bool) (q : Fin (2 ^ w)) (hd : Fits w f.a) (hi : Fits w f.b) (hc : Fits w f.c) :
    unpack w (runTape r w (List.ofFn (encodeInputs (decoded w f) regs bit
      ((BitString.equivFin w).symm q)))) =
      packet f (register ⟨pc,regWords regs⟩ f.a) (register ⟨pc,regWords regs⟩ f.b) bit q.val := by
  have ht {n : ℕ} (bits : BitString n) (tail : List Bool) :
      (List.ofFn bits ++ tail).take n = List.ofFn bits := List.take_left' (by simp)
  have hdrop {n : ℕ} (bits : BitString n) (tail : List Bool) :
      (List.ofFn bits ++ tail).drop n = tail := List.drop_left' (by simp)
  have hend (bits : BitString w) :
      (List.ofFn bits ++ [bit]).getD w false = bit := by
    simp [List.getD_eq_getElem?_getD]
  have hreg (i : ℕ) : Fits w (register ⟨pc,regWords regs⟩ i) := by
    unfold register
    split
    · exact (BitString.equivFin w _).isLt
    · exact Nat.two_pow_pos w
  have hone : List.ofFn (fun _ : Fin 1 => bit) = [bit] := by simp [List.ofFn_succ]
  simp only [runTape, encodeInputs, decoded_eq, List.ofFn_fin_append, List.append_assoc,
    hone, ht, hdrop, hend,
    ExactArithmetic.oneHotIndex, ofBits_ofFn, word, Equiv.apply_symm_apply, Fin.val_ofNat,
    Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hc, readReg_total pc]
  exact unpack_dispatch _ _ _ _ _ _ _ _ hd hc (hreg _) (hreg _) q.isLt

/-- Uniform circuit for the complete control, memory-probe and job-command packet. -/
structure Family where
  /-- Read an entire decoded row, register file, guessed load and binary choice. -/
  circuitry : (r w : ℕ) → Circuit signature (aluWidth w + (r * w + (w + 1)))
    (4 + ((w + 1) + ((w + 1) + (w + 1))))
  /-- Native polynomial-time generation on unary parameters. -/
  uniform : ComputableInPolyTime (fun q : ℕ × ℕ => (circuitry q.1 q.2).code)
    (encProd encUnary encUnary) encCode
  /-- One gate-count polynomial for all register counts and widths. -/
  bound : Polynomial ℕ
  /-- Gate count against the parameter encoding length. -/
  size_le : ∀ r w, (circuitry r w).size ≤ bound.eval (2 * r + 1 + w)
  /-- Correctness on every physical input bit. -/
  correct : ∀ r w x, List.ofFn ((circuitry r w).eval interpretation x) = runTape r w (List.ofFn x)

/-- Compile the tape evaluator without a program-size factor in each control circuit. -/
theorem exists_family : Nonempty Family := by
  let n := fun q : ℕ × ℕ => aluWidth q.2 + (q.1 * q.2 + (q.2 + 1))
  let m := fun q : ℕ × ℕ => 4 + ((q.2 + 1) + ((q.2 + 1) + (q.2 + 1)))
  have hn : ComputableInPolyTime n (encProd encUnary encUnary) encUnary := by
    unfold n aluWidth; fun_prop
  have hm : ComputableInPolyTime m (encProd encUnary encUnary) encUnary := by
    unfold m; fun_prop
  have hlen (q : ℕ × ℕ) (u : List Bool) : (runTape q.1 q.2 u).length = m q := by
    have he (mode a b c : ℕ) : (pack q.2 mode a b c).length = m q := by simp [m,pack]
    simp only [runTape, dispatch, apply_ite List.length, he, ite_self]
  obtain ⟨cs,P,hcode,hsize,hout⟩ := Complexity.CircuitValue.exists_uniformCircuitFamily_exact
    hn hm runTape_poly (fun q u _ => hlen q u)
  refine ⟨⟨fun r w => cs (r,w), hcode, P, ?_, ?_⟩⟩
  · intro r w
    simpa [length_encProd, encUnary_apply] using hsize (r,w)
  · intro r w x
    simpa only [Complexity.evalCircuitOutputs_code] using
      hout (r,w) (List.ofFn x) (by simp [n, Nat.add_assoc])

/-- The circuit's physical output bits decode to the native tick's actions, probes and job
commands, on every branch and every claimed load. -/
theorem Family.event_row (family : Family) (alu : ExactArithmetic.Family) {r w : ℕ}
    (p : List (Instruction .exact r))
    (pc : ℕ) (regs : BitString (r * w)) (bit : Bool) (q : Fin (2 ^ w)) :
    let f := fields p[pc]?
    let s : Registers r := ⟨pc,regWords regs⟩
    Fits w f.a → Fits w f.b → Fits w f.c →
    let row := encodeInputs (decoded w f) regs bit ((BitString.equivFin w).symm q)
    let out := unpack w (List.ofFn ((family.circuitry r w).eval interpretation row))
    let regsOut := (alu.circuitry r w).eval interpretation (Fin.append (decoded w f) regs)
    out.event s (forget (writeOutcome regsOut pc (fun _ => q.val))) =
      nativeEvent w p s (bit,q) := by
  intro f s hd hi hc
  dsimp only
  rw [family.correct, run_fields pc regs f bit q hd hi hc]
  apply event_packet w p s (bit,q) (fun i => (BitString.equivFin w (BitString.block regs i)).isLt)
  intro o ho hp
  have hpc : p[pc]? = some (.native (.op o)) := hp
  have he : (erase p)[pc]? = some (.op o) := by rw [getElem?_erase,hpc]; rfl
  dsimp only [f] at hd hi hc ⊢
  rw [hpc] at hd hi hc ⊢
  exact congrArg forget (alu.step_row (erase p) pc regs (fun _ => q.val) o ho he hd hi hc).symm

private def aluPins (r w : ℕ) : Fin (aluWidth w + r * w) →
    Fin (aluWidth w + (r * w + (w + 1))) :=
  Fin.addCases (Fin.castAdd _) (fun i => Fin.natAdd _ (Fin.castAdd _ i))

/-- Join the control packet and the checked arithmetic register outputs on the same row. -/
def joint (family : Family) (alu : ExactArithmetic.Family) (r w : ℕ) :
    Circuit signature (aluWidth w + (r * w + (w + 1)))
      ((4 + ((w + 1) + ((w + 1) + (w + 1)))) + (r * w + 1)) :=
  (family.circuitry r w).append ((alu.circuitry r w).comp (Circuit.wiring signature (aluPins r w)))

/-- Joining the action and arithmetic outputs shares the input wires and adds only their gates. -/
theorem size_joint (family : Family) (alu : ExactArithmetic.Family) (r w : ℕ) :
    (joint family alu r w).size = (family.circuitry r w).size + (alu.circuitry r w).size := by
  simp [joint]

/-- Native polynomial-time generation of the actual joined circuit, including the wire
indices that project out the choice and load inputs for the arithmetic datapath. -/
theorem joint_uniform (family : Family) (alu : ExactArithmetic.Family) :
    ComputableInPolyTime (fun q : ℕ × ℕ => (joint family alu q.1 q.2).code)
      (encProd encUnary encUnary) encCode := by
  let n := fun q : ℕ × ℕ => aluWidth q.2 + (q.1 * q.2 + (q.2 + 1))
  let m := fun q : ℕ × ℕ => aluWidth q.2 + q.1 * q.2
  have hn : ComputableInPolyTime n (encProd encUnary encUnary) encUnary := by
    unfold n aluWidth; fun_prop
  have hm : ComputableInPolyTime m (encProd encUnary encUnary) encUnary := by
    unfold m aluWidth; fun_prop
  have hval (r w : ℕ) (i : Fin (aluWidth w + r * w)) : (aluPins r w i).val = i.val := by
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [aluPins]
  unfold joint
  apply Circuit.computableInPolyTime_code_append (unary_to_binary.comp hn) family.uniform
  apply Circuit.computableInPolyTime_code_comp (unary_to_binary.comp hn) alu.uniform
  apply Circuit.computableInPolyTime_code_wiring hm
  simp only [hval]
  exact Circuit.computableInPolyTime_withFinUnary_val_binary
    (id' (encIn := Circuit.encWithFinUnary (encProd encUnary encUnary) m))

/-- Read the control packet and the arithmetic writeback from the joined output buses. -/
@[expose] def outputEvent {r w : ℕ} (s : Registers r) (q : Fin (2 ^ w))
    (out : BitString ((4 + ((w + 1) + ((w + 1) + (w + 1)))) + (r * w + 1))) :
    Option (Event r) :=
  let ctrl := unpack w (List.ofFn (fun i => out (Fin.castAdd _ i)))
  let regs := fun i => out (Fin.natAdd _ i)
  ctrl.event s (forget (writeOutcome regs s.pc (fun _ => q.val)))

/-- All clock slots share one ROM fetch. The only per-tick gate charge is the two
uniformly generated opcode circuits. -/
theorem size_joint_batch (family : Family) (alu : ExactArithmetic.Family) {r : ℕ} (w t : ℕ)
    (p : List (Instruction .exact r)) :
    (batchRows t p (joint family alu r w)).size ≤ (fetch w t p).size +
      t * (family.bound.eval (2 * r + 1 + w) + alu.bound.eval (2 * r + 1 + w)) := by
  rw [size_batchRows]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  simpa [joint, length_encProd, encUnary_apply] using
    Nat.add_le_add (family.size_le r w) (alu.size_le r w)

/-- Physical outputs of the joined circuit implement every native public opcode. -/
theorem event_joint (family : Family) (alu : ExactArithmetic.Family) {r w : ℕ}
    (p : List (Instruction .exact r)) (pc : ℕ) (regs : BitString (r * w))
    (bit : Bool) (q : Fin (2 ^ w)) :
    let f := fields p[pc]?
    Fits w f.a → Fits w f.b → Fits w f.c →
    let row := encodeInputs (decoded w f) regs bit ((BitString.equivFin w).symm q)
    outputEvent ⟨pc,regWords regs⟩ q ((joint family alu r w).eval interpretation row) =
      nativeEvent w p ⟨pc,regWords regs⟩ (bit,q) := by
  intro f ha hb hc
  dsimp only
  let row := encodeInputs (decoded w f) regs bit ((BitString.equivFin w).symm q)
  have hp : row ∘ aluPins r w = Fin.append (decoded w f) regs := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
      simp only [row, aluPins, Function.comp_apply, encodeInputs, Fin.addCases_left,
        Fin.addCases_right, Fin.append_left, Fin.append_right]
  dsimp only [row] at hp
  simpa only [outputEvent, joint, Circuit.eval_append, Circuit.eval_comp, Circuit.eval_wiring,
    Fin.append_left, Fin.append_right, hp] using family.event_row alu p pc regs bit q ha hb hc

/-- Auxiliary input bus for batched execution, in chronological slot order. -/
def slotsBus {r w t : ℕ} (regs : Fin t → BitString (r * w)) (xs : Fin t → Slot w) :
    BitString (t * (r * w + (w + 1))) :=
  BitString.blocksEquiv.symm (fun j => Fin.append (regs j)
    (Fin.append ((BitString.equivFin w).symm (xs j).2) (fun _ => (xs j).1)))

/-- Each chronological auxiliary block is precisely that row's registers, load word and bit. -/
theorem block_slotsBus {r w t : ℕ} (regs : Fin t → BitString (r * w)) (xs : Fin t → Slot w)
    (j : Fin t) : BitString.block (slotsBus regs xs) j = Fin.append (regs j)
      (Fin.append ((BitString.equivFin w).symm (xs j).2) (fun _ => (xs j).1)) :=
  congrFun (BitString.blocksEquiv.apply_symm_apply (fun i => Fin.append (regs i)
    (Fin.append ((BitString.equivFin w).symm (xs i).2) (fun _ : Fin 1 => (xs i).1)))) j

/-- One row of the shared-fetch circuit gives the native event at that slot's PC,
register file and binary/load inputs. -/
theorem event_batch (family : Family) (alu : ExactArithmetic.Family) {r w : ℕ} (t : ℕ)
    (p : List (Instruction .exact r)) (pcs : BitString (t * pcBits p.length))
    (regs : Fin t → BitString (r * w)) (xs : Fin t → Slot w) (j : Fin t) :
    let pc := (BitString.equivFin _ (BitString.block pcs j)).val
    let s : Registers r := ⟨pc,regWords (regs j)⟩
    let f := fields p[pc]?
    Fits w f.a → Fits w f.b → Fits w f.c →
    let c := batchRows t p (joint family alu r w)
    outputEvent s (xs j).2
      (BitString.block (c.eval interpretation (Fin.append pcs (slotsBus regs xs))) j) =
      nativeEvent w p s (xs j) := by
  intro pc s f ha hb hc
  dsimp only
  rw [block_batchRows]
  rw [block_slotsBus]
  exact event_joint family alu p pc (regs j) (xs j).1 (xs j).2 ha hb hc

/-- Pack a complete native register file into the input wires of one tick. -/
def stateBus (w : ℕ) (s : Registers r) : BitString (r * w) :=
  BitString.blocksEquiv.symm (fun i => word w (s.regs i))

/-- Selecting a state-bus block gives the word encoding of its register value. -/
theorem block_stateBus (w : ℕ) (s : Registers r) (i : Fin r) :
    BitString.block (stateBus w s) i = word w (s.regs i) :=
  congrFun (BitString.blocksEquiv.apply_symm_apply (fun j => word w (s.regs j))) i

private theorem stateBus_regs (w : ℕ) (s : Registers r) (hs : ∀ i, Fits w (s.regs i)) :
    regWords (stateBus w s) = s.regs := by
  funext i
  have h := congrFun (BitString.blocksEquiv.apply_symm_apply (fun j => word w (s.regs j))) i
  change BitString.block (stateBus w s) i = _ at h
  simp only [regWords, h, word, Equiv.apply_symm_apply, Fin.val_ofNat, Nat.mod_eq_of_lt (hs i)]

/-- Read one tick's actual control and arithmetic circuit outputs on a native register state. -/
@[expose] def compiledEvent (family : Family) (alu : ExactArithmetic.Family) (w : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r) (x : Slot w) : Option (Event r) :=
  let row := encodeInputs (decoded w (fields p[s.pc]?)) (stateBus w s) x.1
    ((BitString.equivFin w).symm x.2)
  outputEvent s x.2 ((joint family alu r w).eval interpretation row)

/-- Compiled events on any bounded state have exactly the native result, memory record
and private commands. The program's operand fields must fit its chosen bus width. -/
theorem compiledEvent_eq (family : Family) (alu : ExactArithmetic.Family) (w : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r) (x : Slot w)
    (hs : ∀ i, Fits w (s.regs i)) :
    let f := fields p[s.pc]?
    Fits w f.a → Fits w f.b → Fits w f.c →
      compiledEvent family alu w p s x = nativeEvent w p s x := by
  intro _ ha hb hc
  simpa only [compiledEvent, stateBus_regs w s hs] using
    event_joint family alu p s.pc (stateBus w s) x.1 x.2 ha hb hc

/-- The complete sequence of compiled events, with a single common memory sorter. -/
@[expose] def verifyCompiled (family : Family) (alu : ExactArithmetic.Family) (w : ℕ)
    (p : List (Instruction .exact r)) (t : ℕ) (xs : Fin t → Slot w) (s : Registers r)
    (m : ℕ → ℕ) : Option (JobPath r) :=
  sortGenerated w t m (generateWith w (compiledEvent family alu w p) t xs (.next s))

/-- Every slot assignment gives the same accepted job stream and terminal result after
feeding the compiled event trace to the common sorter. -/
theorem verifyCompiled_eq (family : Family) (alu : ExactArithmetic.Family) (w : ℕ)
    (p : List (Instruction .exact r))
    (hp : ∀ pc : ℕ, let f := fields p[pc]?; Fits w f.a ∧ Fits w f.b ∧ Fits w f.c)
    (t : ℕ) (xs : Fin t → Slot w) (s : Registers r) (m : ℕ → ℕ)
    (hs : ∀ i, Fits w (s.regs i)) :
    verifyCompiled family alu w p t xs s m = verifyJobs w p t xs s m := by
  unfold verifyCompiled
  rw [generateWith_eq w p _ (fun st x hb => compiledEvent_eq family alu w p st x hb
    (hp st.pc).1 (hp st.pc).2.1 (hp st.pc).2.2) t xs s hs, sortGenerated_generate]

/-- Compiled public events and the common sorter preserve the native binary path sum
with any weight on the actual commands and terminal state, including private completion counts. -/
theorem sum_verifyCompiled {M : Type*} [AddCommMonoid M] (family : Family)
    (alu : ExactArithmetic.Family) (w : ℕ) (p : List (Instruction .exact r))
    (hp : ∀ pc : ℕ, let f := fields p[pc]?; Fits w f.a ∧ Fits w f.b ∧ Fits w f.c)
    (t : ℕ) (s : Registers r) (m : ℕ → ℕ) (hs : (s.attach m).data.Bounded w) (f : JobPath r → M) :
    ∑ xs : Fin t → Slot w, (verifyCompiled family alu w p t xs s m).elim 0 f =
      ((OracleComp.interpret (spec := unifSpec) answers
        (nativeJobs w p t (.running (s.attach m)))).map (fun o => o.elim 0 f)).sum := by
  simpa only [verifyCompiled_eq family alu w p hp t _ s m hs.1] using sum_verifyJobs w p t s m hs f

end Cslib.WordRAM.RegisterTrace.Compiler.PublicControl
