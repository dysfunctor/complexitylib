/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalFetch
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalFetch
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Selecting a physical chronological register operand

An operand number from the fetched instruction selects its predecessor register
directly in the occupied terminal port, carry field, or fixed starting memory.
The native reader caps the value at the public word width. An out-of-range
register selector has the canonical zero value and triggers no reads.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Operand

open Layers Clock

private abbrev bank : Fin 8 → Fin 18 := Fin.natAdd 10
private abbrev previous : Fin 18 := 0
private abbrev selector : Fin 18 := 1
private abbrev count : Fin 18 := 2
private abbrev width : Fin 18 := 3
private abbrev span : Fin 18 := 4
private abbrev two : Fin 18 := 5
private abbrev ptr : Fin 18 := 6

/-- The selected and truncated operand value. -/
abbrev value : Fin 18 := 7

private abbrev scanEnd : Fin 18 := bank 0
private abbrev scanLength : Fin 18 := bank 1

private def args : Code .exact 18 :=
  ram_exact[ptr ← selector + two; ptr ← ptr * width; ptr ← previous + ptr;
    scanEnd ← ptr + width; scanLength ← width;
    ⟪.op (.const (bank 2) 0)⟫; ⟪.op (.const (bank 3) 1)⟫; ⟪.op (.const (bank 4) 2)⟫;
    ⟪.op (.const (bank 5) 0)⟫; ⟪.op (.const (bank 6) 0)⟫; ⟪.op (.const (bank 7) 1)⟫]

private def loadOperand : Code .exact 18 :=
  .seq args <| .seq (PackedFieldScan.code.rename bank)
    (.op (.exactBin .mod value (bank PackedFieldScan.value) span))

/-- Fetch a selected predecessor register using a single bounded physical field read. -/
def code : Code .exact 18 :=
  .branch (.lt selector count) loadOperand (.op (.const value 0))

/-- The current predecessor pointer, fetched index, and immutable format registers. -/
@[expose] def initial (base i r k w : ℕ) (mem : ℕ → ℕ) : Data 18 :=
  (⟨![base, 0, r, k, 2 ^ w, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem⟩ : Data 18).set 1 i

/-- Only these six arguments are read from the calling bank. -/
@[expose] def Ready (base i r k w : ℕ) (x : Data 18) : Prop :=
  ∀ j : Fin 18, j.val < 6 → x.regs j = (initial base i r k w x.mem).regs j

private theorem fits_block {m base r k : ℕ} (room : Fits m (base + (r + 2) * k))
    (i : ℕ) (hi : i < r + 2) : Fits m (base + i * k + k) :=
  room.of_le (by
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right k hi) _)

private theorem bits_block {base r k w : ℕ} (before : BitString (tickWidth r k w)) (mem : ℕ → ℕ)
    (image : PackedFieldScan.bits mem base ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1))
    (j : Fin (r + 2)) :
    PackedFieldScan.bits mem (base + j.val * k) k =
      BitString.block (before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘
        Fin.castAdd (w + 1)) j := by
  funext z
  simpa only [PackedFieldScan.bits, BitString.block_apply, finProdFinEquiv_apply_val,
    Nat.mul_comm k j.val, Nat.add_comm z.val, Nat.add_assoc] using
      congrFun image (finProdFinEquiv (j, z))

private theorem args_exec {m base i r k w : ℕ} (x : Data 18)
    (H : Ready base i r k w x) (hi : i < r) (indices : Fits m (r + 2))
    (room : Fits m (base + (r + 2) * k)) :
    let ptr := base + (i + 2) * k
    ∃ y, ExecWithin m args x y 11 ∧ y.mem = x.mem ∧
      y.comap bank = PackedFieldScan.initial ptr k x.mem := by
  intro physical
  unfold Ready at H
  have hf : Fits m (i + 2) := indices.of_le (by omega)
  have last : Fits m (base + (i + 2) * k + k) := fits_block room (i + 2) (by omega)
  have hprod := last.of_le (show (i + 2) * k ≤ base + (i + 2) * k + k by omega)
  have hadd := last.of_le (Nat.le_add_right ..)
  have h2 := indices.of_le (by omega : 2 ≤ r + 2)
  have h1 := h2.of_le (by decide : 1 ≤ 2)
  wram_exec [args, H, initial, Matrix.cons_val, previous, selector, width, two, hf, hprod,
    hadd, last, h1, h2, fits_zero m]
  refine ⟨rfl, Data.ext (funext fun j => ?_) rfl⟩
  fin_cases j <;> wram_simp [Data.comap_regs, PackedFieldScan.initial, physical] <;> rfl

/-- The physical word selection resolves every index, including out-of-range register numbers.
All reads are from the predecessor and the entire memory is preserved. -/
theorem exec_from {m base i r k w : ℕ} (x : Data 18) (H : Ready base i r k w x)
    (indices : Fits m (r + 2)) (room : Fits m (base + (r + 2) * k)) (wide : k ≤ m)
    (spanFits : Fits m (2 ^ w)) :
    ∃ y, ExecWithin m code x y (11 * k + 17) ∧ y.mem = x.mem ∧
      y.regs value = if i < r then
        (BitString.equivFin k (PackedFieldScan.bits x.mem (base + (i + 2) * k) k)).val % 2 ^ w
      else 0 := by
  have ri : x.regs selector = i := H selector (by decide)
  have rr : x.regs count = r := H count (by decide)
  by_cases hi : i < r
  · let atOperand := base + (i + 2) * k
    obtain ⟨a, ha, ham, har⟩ := args_exec x H hi indices room
    obtain ⟨b, hb, ⟨hzm, hWord, _, _⟩, hFrame⟩ :=
      ExecWithin.rename_post (Fin.natAdd_injective 8 10)
        (har.symm ▸ PackedFieldScan.exec atOperand k x.mem
          (fits_block room (i + 2) (by omega)) wide)
    have hSpan : b.regs span = 2 ^ w :=
      (hFrame span (by decide)).trans ((ha.regs_eq (by decide)).trans (H span (by decide)))
    have hp := Nat.two_pow_pos w
    let word := (BitString.equivFin k (PackedFieldScan.bits x.mem atOperand k)).val
    have hf' := (Nat.mod_lt word hp).trans spanFits
    let y := b.set value (word % 2 ^ w)
    have hWord' : b.regs (bank PackedFieldScan.value) = word := hWord
    have hy : ExecWithin m (.op (.exactBin .mod value (bank PackedFieldScan.value) span))
        b y 1 := by
      wram_exec [hWord', hSpan, hp, hf']
    refine ⟨y, (ExecWithin.branch_pos (by simpa only [Cond.Holds, ri, rr] using hi)
      (ha.seq (hb.seq hy))).mono (by omega), hzm, ?_⟩
    wram_simp [y, word, atOperand, hi]
  · refine ⟨x.set value 0, (ExecWithin.branch_neg (by simpa only [Cond.Holds, ri, rr] using hi)
      (ExecWithin.const (fits_zero m))).mono (by omega), rfl, ?_⟩
    wram_simp [hi]

private theorem read_eq {base i r k w cap : ℕ} (before : BitString (tickWidth r k w)) (mem : ℕ → ℕ)
    (image : PackedFieldScan.bits mem base ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) :
    let row := rowPart before
    let s : Registers r := ⟨(row .value).val, fun j => (row (.reg j)).val % 2 ^ cap⟩
    (if i < r then
      (BitString.equivFin k (PackedFieldScan.bits mem (base + (i + 2) * k) k)).val % 2 ^ cap
    else 0) = PublicControl.register s i := by
  intro row s
  rw [PublicControl.register]
  by_cases hi : i < r
  · let j : Fin r := ⟨i, hi⟩
    simp only [hi, ↓reduceDIte, ↓reduceIte]
    change (BitString.equivFin k (PackedFieldScan.bits mem (base + (i + 2) * k) k)).val % 2 ^ cap =
      (rowPart before (.reg j)).val % 2 ^ cap
    rw [show PackedFieldScan.bits mem (base + (i + 2) * k) k = _ from by
      simpa only [Fin.val_succ] using bits_block before mem image j.succ.succ]
    rfl
  · simp only [hi, ↓reduceDIte, ↓reduceIte]

/-- Read a predecessor field with an independently chosen value cap. The packed row
layout continues to use the original public slot width. -/
theorem exec_row_with_cap {m base i r k w cap : ℕ} (before : BitString (tickWidth r k w))
    (mem : ℕ → ℕ)
    (indices : Fits m (r + 2)) (room : Fits m (base + (r + 2) * k)) (wide : k ≤ m)
    (spanFits : Fits m (2 ^ cap))
    (image : PackedFieldScan.bits mem base ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) :
    let row := rowPart before
    let s : Registers r := ⟨(row .value).val, fun j => (row (.reg j)).val % 2 ^ cap⟩
    ∃ y, ExecWithin m code (initial base i r k cap mem) y (11 * k + 17) ∧ y.mem = mem ∧
      y.regs value = PublicControl.register s i := by
  intro row s
  obtain ⟨y, hy, hm, hv⟩ := exec_from (initial base i r k cap mem) (fun _ _ => rfl)
    indices room wide spanFits
  exact ⟨y, hy, hm, hv.trans (read_eq (cap := cap) before mem image)⟩

namespace Slot

private abbrev reader : Fin 8 → Fin 11 := Fin.castAdd 3
private abbrev cap : Fin 11 := 8

/-- The decoded claimed read word. -/
abbrev claim : Fin 11 := 9

/-- The decoded binary-choice flag. -/
abbrev bit : Fin 11 := 10

private def splitWord : Code .exact 11 :=
  .seq (.op (.exactBin .mod claim (reader PackedFieldScan.value) cap))
    (.op (.exactBin .div bit (reader PackedFieldScan.value) cap))

/-- Read and split the little-endian claimed load and trailing choice bit. -/
def code : Code .exact 11 := .seq (PackedFieldScan.code.rename reader) splitWord

/-- The only inputs are the actual slot address and public word width. -/
def initial (w atSlot : ℕ) (mem : ℕ → ℕ) : Data 11 :=
  BucketLaunch.pair (PackedFieldScan.initial atSlot (w + 1) mem)
    (⟨![2 ^ w, 0, 0], mem⟩ : Data 3)

/-- Decode the physical slot while preserving the shared memory. -/
theorem exec {m w : ℕ} (atSlot : ℕ) (mem : ℕ → ℕ) (field : BitString (w + 1))
    (room : Fits m (atSlot + (w + 1))) (width : w + 1 ≤ m)
    (image : ∀ j : Fin (w + 1), mem (atSlot + j.val) = (field j).toNat) :
    ∃ y, ExecWithin m code (initial w atSlot mem) y (11 * (w + 1) + 4) ∧
      y.mem = mem ∧ y.regs bit = (field (Fin.last w)).toNat ∧
      y.regs claim = (BitString.equivFin w (field ∘ Fin.castAdd 1)).val := by
  let x := initial w atSlot mem
  let lo := (BitString.equivFin w (field ∘ Fin.castAdd 1)).val
  let hi := (field (Fin.last w)).toNat
  have hr : x.comap reader = PackedFieldScan.initial atSlot (w + 1) mem :=
    Data.ext (funext fun _ => by simp only [x, initial, BucketLaunch.pair, Data.comap_regs,
      Fin.addCases_left]) rfl
  obtain ⟨b, rb, ⟨ham, hReg, _⟩, hFrame⟩ := ExecWithin.rename_post (Fin.castAdd_injective 8 3)
    (hr.symm ▸ PackedFieldScan.exec_encoded atSlot mem field room width image)
  have hCap : b.regs cap = 2 ^ w := hFrame cap (by decide)
  have hpos := Nat.two_pow_pos w
  have hLo : lo < 2 ^ w := (BitString.equivFin w _).isLt
  have hu : (BitString.equivFin (w + 1) field).val = lo + hi * 2 ^ w :=
    BitString.val_equivFin_succ field
  have hMod : (BitString.equivFin (w + 1) field).val % 2 ^ w = lo := by
    rw [hu, Nat.mul_comm hi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hLo]
  have hDiv : (BitString.equivFin (w + 1) field).val / 2 ^ w = hi := by
    rw [hu, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hLo, Nat.zero_add]
  have hf : Fits m lo := hLo.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hf' : Fits m hi :=
    (room.of_le (Nat.le_add_left ..)).of_le ((Bool.toNat_le _).trans (Nat.le_add_left 1 w))
  let y := (b.set claim lo).set bit hi
  have hReg' : b.regs (reader PackedFieldScan.value) =
      (BitString.equivFin (w + 1) field).val := hReg
  have hy : ExecWithin m splitWord b y 2 := by
    wram_exec [splitWord, hReg', hCap, hpos, hMod, hDiv, hf, hf']
  refine ⟨y, (rb.seq hy).mono (by omega), ham, ?_, ?_⟩ <;> wram_simp [y, hi, lo]

/-- The native bit and load word are exactly the local claim in the occupied
terminal row of the current tick. -/
theorem physical_exec {h low r k w base m : ℕ} (v : Position h) (o : Offset low)
    (fixedAt pre ticks : ℕ) (mem : ℕ → ℕ) (out : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let atSlot := L.current o.val + (r + 2) * k
    let slot := slotPart (terminalTick v out o)
    Fits m (atSlot + (w + 1)) → w + 1 ≤ m →
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
      ∃ y, ExecWithin m code (initial w atSlot mem) y (11 * (w + 1) + 4) ∧
        y.mem = mem ∧ y.regs bit = slot.1.toNat ∧ y.regs claim = slot.2.val := by
  intro L P atSlot slot room width ho
  let q : BitString (w + 1) :=
    terminalTick v out o ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.natAdd ((r + 2) * k)
  have read (j : Fin (w + 1)) : mem (atSlot + j.val) = (q j).toNat := by
    let b : Fin L.stride := Fin.castAdd (memoryWidth h low w)
      (Fin.castAdd (EventOutput.outputWidth w) (Fin.natAdd ((r + 2) * k) j))
    have rb := current_read (base := base) v fixedAt pre ticks mem out ho o b
    simpa only [b, L, atSlot, q, terminalTick, Function.comp_apply, Fin.val_castAdd,
      Fin.val_natAdd, Nat.add_assoc] using rb
  exact exec atSlot mem q room width read

end Slot

namespace Fetched

private abbrev fetch : Fin 15 → Fin 33 := Fin.castAdd 18
private abbrev read : Fin 18 → Fin 33 := Fin.natAdd 15

private def argReg (i : Fin 3) : Fin 33 :=
  fetch (Fin.natAdd 8 (![Fetch.first, Fetch.second, Fetch.third] i))

/-- The selected operand field of a fetched instruction. -/
def field (f : Uniform.Record) (i : Fin 3) : ℕ := ![f.first, f.second, f.third] i

private def prepare (i : Fin 3) : Code .exact 33 :=
  .op (.exactBin .mod (read selector) (argReg i) (read span))

/-- Fetch the instruction through the selected backend before reading its operand. -/
def codeWith (lookup : Code .exact 7) (i : Fin 3) : Code .exact 33 :=
  .seq ((Fetch.FromRow.codeWith lookup).rename fetch)
    (.seq (prepare i) (Operand.code.rename read))

/-- The common operand bank includes the selected backend's two arguments. -/
def initialWith (dispatch : Fetch.Backend) (base r k w : ℕ) (mem : ℕ → ℕ) : Data 33 :=
  BucketLaunch.pair (Fetch.FromRow.initialWith dispatch (base + k) k mem)
    (Operand.initial base 0 r k w mem)

/-- The caller supplies a physical predecessor base and its format, with scratch zero. -/
def initial (base r k w : ℕ) (mem : ℕ → ℕ) : Data 33 :=
  BucketLaunch.pair (Fetch.FromRow.initial (base + k) k mem) (Operand.initial base 0 r k w mem)

/-- The decoded operand value. -/
abbrev value : Fin 33 := Fin.natAdd 15 Operand.value

/-- Fetched opcode carried forward to the datapath. -/
abbrev opcode : Fin 33 := Fin.castAdd 18 Fetch.FromRow.opcode

/-- Truncated operand selector carried forward to the datapath. -/
abbrev index : Fin 33 := Fin.natAdd 15 (1 : Fin 18)

/-- Execute a fetched operand read using the selected physical instruction source. -/
theorem exec_readback_with {m base r k w : ℕ} (dispatch : Fetch.Backend)
    (p : List (Jobs.Instruction .exact r)) (i : Fin 3)
    (before : BitString (tickWidth r k w)) (mem : ℕ → ℕ)
    (indices : Fits m (r + 2)) (room : Fits m (base + (r + 2) * k)) (wide : k ≤ m)
    (spanFits : Fits m (2 ^ w)) (sound : dispatch.Sound m p mem)
    (image : PackedFieldScan.bits mem base ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) :
    let row := rowPart before
    let s : Registers r := ⟨(row .value).val, fun j => (row (.reg j)).val % 2 ^ w⟩
    let f := fields p[s.pc]?
    ∃ y, ExecWithin m (codeWith dispatch.program i) (initialWith dispatch base r k w mem) y
        (22 * k + dispatch.ticks + 21) ∧
      y.mem = mem ∧ y.regs value = PublicControl.register s (field f i % 2 ^ w) ∧
        y.regs opcode = f.opcode ∧ y.regs index = field f i % 2 ^ w := by
  intro row s f
  let x := initialWith dispatch base r k w mem
  have hPc : (BitString.equivFin k (PackedFieldScan.bits mem (base + k) k)).val = s.pc := by
    rw [show PackedFieldScan.bits mem (base + k) k = _ from by
      simpa only [Fin.val_succ, Fin.val_zero, Nat.zero_add, Nat.one_mul] using
        bits_block before mem image (0 : Fin (r + 1)).succ]
    rfl
  have hStart : x.comap fetch = Fetch.FromRow.initialWith dispatch (base + k) k mem :=
    Data.ext (funext fun _ => by simp only [x, initialWith, BucketLaunch.pair, Data.comap_regs,
      Fin.addCases_left]) rfl
  have hPcFit : Fits m (base + k + k) := by
    simpa only [Nat.one_mul] using fits_block room 1 (by omega)
  obtain ⟨b, runB, ⟨ham, haout, hatag⟩, hFrameB⟩ :=
    ExecWithin.rename_post (Fin.castAdd_injective 15 18)
      (hStart.symm ▸ Fetch.FromRow.exec_readback_with dispatch p (base + k) mem wide hPcFit sound)
  have hArg : b.regs (argReg i) = field f i := by
    rw [← show Fetch.FromRow.output (b.comap fetch) = f by simpa only [hPc] using haout]
    fin_cases i <;> rfl
  have hRead (j : Fin 18) : b.regs (read j) = (Operand.initial base 0 r k w mem).regs j := by
    rw [hFrameB _ (fun l => Fin.castAdd_ne_natAdd l j)]
    simp only [x, initialWith, BucketLaunch.pair, Fin.addCases_right]
  let j := field f i % 2 ^ w
  let c := b.set (read selector) j
  have pos := Nat.two_pow_pos w
  have hjFit : Fits m j := (Nat.mod_lt _ pos).trans spanFits
  have hSpan : b.regs (read span) = 2 ^ w := hRead span
  have runC : ExecWithin m (prepare i) b c 1 := by
    wram_exec [prepare, hArg, hSpan, pos, hjFit, j]
  have hc : Ready base j r k w (c.comap read) := by
    have hBank : b.comap read = Operand.initial base 0 r k w mem := Data.ext (funext hRead) ham
    have hb : c.comap read = Operand.initial base j r k w mem := by
      rw [show c = b.set (read selector) j from rfl, Data.comap_set (Fin.natAdd_injective 18 15),
        hBank]
      exact Data.ext (by simp only [Operand.initial, Data.set_regs, Function.update_idem]) rfl
    rw [hb]
    exact fun _ _ => rfl
  obtain ⟨y, runY, ⟨hdm, hdv⟩, hFrameY⟩ := ExecWithin.rename_post (Fin.natAdd_injective 18 15)
    (Operand.exec_from (c.comap read) hc indices room wide spanFits)
  have hsel : Operand.code.Preserves selector :=
    ⟨⟨by decide, Code.preserves_rename_of_forall_ne _ bank selector (by decide), by decide⟩,
      by decide⟩
  refine ⟨y, (runB.seq (runC.seq runY)).mono (by omega), hdm.trans ham,
    hdv.trans (ham ▸ read_eq before mem image), ?_, ?_⟩
  · rw [show opcode = fetch Fetch.FromRow.opcode from rfl,
      hFrameY _ (fun l => (Fin.castAdd_ne_natAdd _ l).symm),
      Data.set_regs, Function.update_of_ne (Fin.castAdd_ne_natAdd _ _)]
    change (b.comap fetch).regs Fetch.FromRow.opcode = f.opcode
    simpa only [hPc] using hatag
  · rw [show index = read selector from rfl,
      runY.regs_eq (Code.preserves_rename (Fin.natAdd_injective 18 15) hsel)]
    simp only [c, Data.set_regs, Function.update_self]
    rfl

end Fetched

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Operand
