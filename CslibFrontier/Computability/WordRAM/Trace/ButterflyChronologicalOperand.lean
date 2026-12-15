/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalFetch
import all CslibFrontier.Computability.WordRAM.Trace.PublicControl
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

private theorem args_exec {m base i r k w : ℕ} (x : Data 18)
    (H : Ready base i r k w x) (hi : i < r) (indices : Fits m (r + 2))
    (room : Fits m (base + (r + 2) * k)) :
    let ptr := base + (i + 2) * k
    ∃ y, ExecWithin m args x y 11 ∧ y.mem = x.mem ∧
      y.comap bank = PackedFieldScan.initial ptr k x.mem := by
  intro physical
  unfold Ready at H
  have hf : Fits m (i + 2) := indices.of_le (by omega)
  have last : Fits m (base + (i + 2) * k + k) := room.of_le (by
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega)) _)
  have hprod := last.of_le (show (i + 2) * k ≤ base + (i + 2) * k + k by omega)
  have hadd := last.of_le (Nat.le_add_right (base + (i + 2) * k) k)
  have h2 := indices.of_le (by omega : 2 ≤ r + 2)
  have h1 := h2.of_le (by decide : 1 ≤ 2)
  wram_exec [args, H, initial, Matrix.cons_val, previous, selector, width, two, hf, hprod,
    hadd, last, h1, h2, fits_zero m]
  refine ⟨rfl, Data.ext ?_ rfl⟩
  funext j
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
    have hf : Fits m (atOperand + k) := room.of_le (by
      unfold atOperand
      rw [Nat.add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega)) _)
    obtain ⟨z, hz, hzm, hzv, _, _⟩ := PackedFieldScan.exec atOperand k x.mem hf wide
    have inj : bank.Injective := Fin.natAdd_injective _ _
    let b := z.extend bank a
    have hb : ExecWithin m (PackedFieldScan.code.rename bank) a b (11 * k + 2) :=
      (har.symm ▸ hz).rename inj
    let word := (BitString.equivFin k (PackedFieldScan.bits x.mem atOperand k)).val
    have hWord : b.regs (bank PackedFieldScan.value) = word :=
      (Data.extend_regs_of_eq inj z a _ _ rfl).trans hzv
    have hSpan : b.regs span = 2 ^ w := by
      rw [Data.extend_regs_of_forall_ne (f := bank) z a span (by decide)]
      exact (ha.regs_eq (by decide)).trans (H span (by decide))
    have hp : 0 < 2 ^ w := Nat.two_pow_pos w
    have hf' := (Nat.mod_lt word hp).trans spanFits
    let y := b.set value (word % 2 ^ w)
    have hy :
        ExecWithin m (.op (.exactBin .mod value (bank PackedFieldScan.value) span)) b y 1 := by
      wram_exec [hWord, hSpan, hp, hf']
    have hold : (Cond.lt selector count).Holds x := by simpa only [Cond.Holds, ri, rr] using hi
    have run : ExecWithin m code x y (11 + (11 * k + 2 + 1) + 1) :=
      ExecWithin.branch_pos hold (ha.seq (hb.seq hy))
    refine ⟨y, run.mono (by omega), hzm, ?_⟩
    wram_simp [y, word, atOperand, hi]
  · have hold : ¬ (Cond.lt selector count).Holds x := by simpa only [Cond.Holds, ri, rr] using hi
    let y := x.set value 0
    have run : ExecWithin m code x y 3 :=
      ExecWithin.branch_neg hold (ExecWithin.const (fits_zero m))
    refine ⟨y, run.mono (by omega), rfl, ?_⟩
    wram_simp [y, hi]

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
    let block := (before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1))
    have he : PackedFieldScan.bits mem (base + (i + 2) * k) k =
        BitString.block block j.succ.succ := by
      funext z
      let p := finProdFinEquiv (j.succ.succ, z)
      have hb := congrFun image p
      simpa only [PackedFieldScan.bits, BitString.block_apply, block, p, j,
        finProdFinEquiv_apply_val, Fin.val_succ, Nat.mul_comm k (i + 1 + 1),
        Nat.add_comm z.val, Nat.add_assoc] using hb
    simp only [hi, ↓reduceDIte, ↓reduceIte]
    change (BitString.equivFin k (PackedFieldScan.bits mem (base + (i + 2) * k) k)).val % 2 ^ cap =
      (rowPart before (.reg j)).val % 2 ^ cap
    rw [he]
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

/-- The packed predecessor bank uses the same register selector and truncation
as both public datapaths. The packed read equation is exactly `fields_read`. -/
theorem exec_row {m base i r k w : ℕ} (before : BitString (tickWidth r k w)) (mem : ℕ → ℕ)
    (indices : Fits m (r + 2)) (room : Fits m (base + (r + 2) * k)) (wide : k ≤ m)
    (spanFits : Fits m (2 ^ w))
    (image : PackedFieldScan.bits mem base ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) :
    let row := rowPart before
    let s : Registers r := ⟨(row .value).val, fun j => (row (.reg j)).val % 2 ^ w⟩
    ∃ y, ExecWithin m code (initial base i r k w mem) y (11 * k + 17) ∧ y.mem = mem ∧
      y.regs value = PublicControl.register s i :=
  exec_row_with_cap before mem indices room wide spanFits image

/-- A fetched operand selects exactly the predecessor register on the physical
ports, or in the fixed starting image at the first active offset. -/
theorem physical_exec {h low r k w base m : ℕ} (v : Position h) (o : Offset low)
    (fixedAt pre ticks i : ℕ) (start : RowAdjacency.Row r k) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let before := predecessorTick v pre start out inc o
    let row := rowPart before
    let s : Registers r := ⟨(row .value).val, fun j => (row (.reg j)).val % 2 ^ w⟩
    Fits m (r + 2) → Fits m (L.previous o.val + (r + 2) * k) → k ≤ m → Fits m (2 ^ w) →
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat) →
    ∃ y, ExecWithin m code (initial (L.previous o.val) i r k w mem) y (11 * k + 17) ∧
      y.mem = mem ∧ y.regs value = PublicControl.register s i := by
  intro L P before row s indices room wide spanFits ho hi hf
  obtain ⟨_, hp⟩ := fields_read (base := base) v fixedAt pre ticks start mem out inc ho hi hf o
  exact exec_row before mem indices room wide spanFits hp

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
  let u := (BitString.equivFin (w + 1) field).val
  let lo := (BitString.equivFin w (field ∘ Fin.castAdd 1)).val
  let hi := (field (Fin.last w)).toNat
  have hr : x.comap reader = PackedFieldScan.initial atSlot (w + 1) mem := by
    apply Data.ext
    · funext j
      simp only [x, initial, BucketLaunch.pair, Data.comap_regs, Fin.addCases_left]
    · rfl
  have inj : reader.Injective := Fin.castAdd_injective _ _
  obtain ⟨a, ha, ham, huv, _⟩ := PackedFieldScan.exec_encoded atSlot mem field room width image
  let b := a.extend reader x
  have rb : ExecWithin m (PackedFieldScan.code.rename reader) x b (11 * (w + 1) + 2) :=
    (hr.symm ▸ ha).rename inj
  have hReg : b.regs (reader PackedFieldScan.value) = u :=
    (Data.extend_regs_of_eq inj a x _ _ rfl).trans huv
  have hCap : b.regs cap = 2 ^ w := by
    rw [Data.extend_regs_of_forall_ne (f := reader) a x cap (by decide)]
    rfl
  have hpos := Nat.two_pow_pos w
  have hLo : lo < 2 ^ w := (BitString.equivFin w _).isLt
  have hu : u = lo + hi * 2 ^ w := by
    rw [show u = (BitString.equivFin (w + 1) field).val from rfl,
      BitString.val_equivFin_succ]
    rfl
  have hMod : u % 2 ^ w = lo := by
    rw [hu, Nat.mul_comm hi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hLo]
  have hDiv : u / 2 ^ w = hi := by
    rw [hu, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hLo, Nat.zero_add]
  have hb : hi ≤ 1 := Bool.toNat_le _
  have hf : Fits m lo := hLo.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hf' : Fits m hi := (show Fits m (w + 1) from
    room.of_le (Nat.le_add_left ..)).of_le (by omega)
  let y := (b.set claim lo).set bit hi
  have hy : ExecWithin m splitWord b y 2 := by
    wram_exec [splitWord, hReg, hCap, hpos, hMod, hDiv, hf, hf']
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
def field (f : Fields) (i : Fin 3) : ℕ := ![f.a, f.b, f.c] i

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

/-- Select one of the actual instruction's three operands, then use it to
read its predecessor cell. The program only stores the fixed program code. -/
def code {r : ℕ} (p : List (Jobs.Instruction .exact r)) (i : Fin 3) : Code .exact 33 :=
  .seq ((Fetch.FromRow.code p).rename fetch) (.seq (prepare i) (Operand.code.rename read))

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
        y.regs opcode = f.opcode.val ∧ y.regs index = field f i % 2 ^ w := by
  intro row s f
  let x := initialWith dispatch base r k w mem
  have hPcRead : PackedFieldScan.bits mem (base + k) k =
      BitString.block (before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1))
        ((0 : Fin (r + 1)).succ) := by
    funext j
    let b := finProdFinEquiv ((0 : Fin (r + 1)).succ, j)
    have h := congrFun image b
    simpa only [PackedFieldScan.bits, BitString.block_apply, b, finProdFinEquiv_apply_val,
      Fin.val_succ, Fin.val_zero, Nat.zero_add, Nat.mul_one, Nat.add_comm j.val k,
      Nat.add_assoc] using h
  have hPc : (BitString.equivFin k (PackedFieldScan.bits mem (base + k) k)).val = s.pc := by
    rw [hPcRead]
    rfl
  have hi : fetch.Injective := Fin.castAdd_injective _ _
  have hj : read.Injective := Fin.natAdd_injective _ _
  have sep (j : Fin 15) (l : Fin 18) : fetch j ≠ read l :=
    Fin.castAdd_ne_natAdd j l
  have hStart : x.comap fetch = Fetch.FromRow.initialWith dispatch (base + k) k mem := by
    apply Data.ext
    · funext j
      simp only [x, initialWith, BucketLaunch.pair, Data.comap_regs, Fin.addCases_left]
    · rfl
  have hPcFit := room.of_le (by
    rw [Nat.add_assoc, ← Nat.two_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega : 2 ≤ r + 2)) _
      : base + k + k ≤ base + (r + 2) * k)
  obtain ⟨a, ha, ham, haout, hatag⟩ :=
    Fetch.FromRow.exec_readback_with dispatch p (base + k) mem wide hPcFit sound
  have fields_eq : Fetch.FromRow.output a = f := by simpa only [hPc] using haout
  let b := a.extend fetch x
  have runB : ExecWithin m ((Fetch.FromRow.codeWith dispatch.program).rename fetch) x b
      (11 * k + (dispatch.ticks + 3)) :=
    (hStart.symm ▸ ha).rename hi
  have hArg : b.regs (argReg i) = field f i := by
    rw [← fields_eq]
    fin_cases i <;>
      simp only [argReg, field, Fetch.FromRow.output, Fetch.output, Data.comap_regs] <;>
      exact Data.extend_regs_of_eq hi a x _ _ rfl
  have hRead (j : Fin 18) : b.regs (read j) = (Operand.initial base 0 r k w mem).regs j := by
    rw [Data.extend_regs_of_forall_ne a x _ (fun l => sep l j)]
    simp only [x, initialWith, BucketLaunch.pair, Fin.addCases_right]
  have hSpan : b.regs (read span) = 2 ^ w := hRead span
  let j := field f i % 2 ^ w
  let c := b.set (read selector) j
  have pos := Nat.two_pow_pos w
  have hjFit : Fits m j := (Nat.mod_lt _ pos).trans spanFits
  have runC : ExecWithin m (prepare i) b c 1 := by
    wram_exec [prepare, hArg, hSpan, pos, hjFit, j]
  have hBank : b.comap read = Operand.initial base 0 r k w mem :=
    Data.ext (funext hRead) ham
  have hc : Ready base j r k w (c.comap read) := by
    have hb : c.comap read = Operand.initial base j r k w mem := by
      dsimp only [c]
      rw [Data.comap_set hj, hBank]
      exact Data.ext (by simp only [Operand.initial, Data.set_regs, Function.update_idem]) rfl
    rw [hb]
    exact fun _ _ => rfl
  obtain ⟨d, hd, hdm, hdv⟩ := Operand.exec_from (c.comap read) hc indices room wide spanFits
  let y := d.extend read c
  have runY : ExecWithin m (Operand.code.rename read) c y (11 * k + 17) := hd.rename hj
  have memC : (c.comap read).mem = mem := ham
  have hVal : y.regs value = d.regs Operand.value := Data.extend_regs_of_eq hj d c _ _ rfl
  refine ⟨y, (runB.seq (runC.seq runY)).mono (by omega), hdm.trans memC,
    hVal.trans (hdv.trans ?_), ?_, ?_⟩
  · rw [memC]
    exact read_eq before mem image
  · change y.regs (fetch Fetch.FromRow.opcode) = _
    rw [Data.extend_regs_of_forall_ne d c _ (fun l => (sep Fetch.FromRow.opcode l).symm)]
    have hKept : fetch Fetch.FromRow.opcode ≠ read selector := sep _ _
    simp only [c, Data.set_regs, Function.update_of_ne hKept]
    exact (Data.extend_regs_of_eq hi a x _ _ rfl).trans (by simpa only [hPc] using hatag)
  · have hsel : Operand.code.Preserves selector := by
      change (args.Preserves selector ∧ (PackedFieldScan.code.rename bank).Preserves selector ∧
        (Code.op (.exactBin .mod Operand.value (bank PackedFieldScan.value) span)).Preserves
          selector) ∧ (Code.op (.const Operand.value 0) : Code .exact 18).Preserves selector
      refine ⟨⟨by decide, ?_, by decide⟩, by decide⟩
      exact Code.preserves_rename_of_forall_ne PackedFieldScan.code bank selector (by decide)
    change y.regs (read selector) = j
    rw [Data.extend_regs_of_eq hj d c _ _ rfl, hd.regs_eq hsel]
    simp only [Data.comap_regs, c, Data.set_regs, Function.update_self]

/-- The physically fetched PC and operand selector drive the complete native
read. The two fields may come from any of the three actual predecessor sources. -/
theorem exec_readback {m base r k w : ℕ} (p : List (Jobs.Instruction .exact r)) (i : Fin 3)
    (before : BitString (tickWidth r k w)) (mem : ℕ → ℕ)
    (indices : Fits m (r + 2)) (room : Fits m (base + (r + 2) * k)) (wide : k ≤ m)
    (spanFits : Fits m (2 ^ w)) (hFits : ∀ ins ∈ p, Fetch.FitsFields m (fields (some ins)))
    (image : PackedFieldScan.bits mem base ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) :
    let row := rowPart before
    let s : Registers r := ⟨(row .value).val, fun j => (row (.reg j)).val % 2 ^ w⟩
    let f := fields p[s.pc]?
    ∃ y, ExecWithin m (code p i) (initial base r k w mem) y (22 * k + 3 * p.length + 25) ∧
      y.mem = mem ∧ y.regs value = PublicControl.register s (field f i % 2 ^ w) ∧
        y.regs opcode = f.opcode.val ∧ y.regs index = field f i % 2 ^ w := by
  obtain ⟨y, hr, hm, hv, ht, hi⟩ := exec_readback_with (Fetch.Backend.embedded p) p i before mem
    indices room wide spanFits (Fetch.Backend.embedded_sound p mem hFits) image
  refine ⟨y, hr.mono ?_, hm, hv, ht, hi⟩
  simp only [Fetch.Backend.embedded]
  omega

/-- The selected operand is read from the physical predecessor bank. -/
theorem exec {m base r k w : ℕ} (p : List (Jobs.Instruction .exact r)) (i : Fin 3)
    (before : BitString (tickWidth r k w)) (mem : ℕ → ℕ)
    (indices : Fits m (r + 2)) (room : Fits m (base + (r + 2) * k)) (wide : k ≤ m)
    (spanFits : Fits m (2 ^ w)) (hFits : ∀ ins ∈ p, Fetch.FitsFields m (fields (some ins)))
    (image : PackedFieldScan.bits mem base ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) :
    let row := rowPart before
    let s : Registers r := ⟨(row .value).val, fun j => (row (.reg j)).val % 2 ^ w⟩
    let f := fields p[s.pc]?
    ∃ y, ExecWithin m (code p i) (initial base r k w mem) y (22 * k + 3 * p.length + 25) ∧
      y.mem = mem ∧ y.regs value = PublicControl.register s (field f i % 2 ^ w) := by
  obtain ⟨y, hy, hm, hv, _, _⟩ :=
    exec_readback p i before mem indices room wide spanFits hFits image
  exact ⟨y, hy, hm, hv⟩

/-- The native lookup starts at the actual predecessor's physical row and resolves
one fetched operand all the way to its register value. -/
theorem physical_exec {h low r k w base m : ℕ} (p : List (Jobs.Instruction .exact r))
    (i : Fin 3) (v : Position h) (o : Offset low) (fixedAt pre ticks : ℕ)
    (start : RowAdjacency.Row r k) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let row := rowPart (predecessorTick v pre start out inc o)
    let s : Registers r := ⟨(row .value).val, fun j => (row (.reg j)).val % 2 ^ w⟩
    Fits m (r + 2) → Fits m (L.previous o.val + (r + 2) * k) → k ≤ m → Fits m (2 ^ w) →
    (∀ ins ∈ p, Fetch.FitsFields m (fields (some ins))) →
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat) →
    ∃ y, ExecWithin m (code p i) (initial (L.previous o.val) r k w mem) y
        (22 * k + 3 * p.length + 25) ∧
      y.mem = mem ∧
        y.regs value = PublicControl.register s (field (fields p[s.pc]?) i % 2 ^ w) := by
  intro L P row s indices room wide spanFits hFits ho hi hf
  obtain ⟨_, hp⟩ := fields_read (base := base) v fixedAt pre ticks start mem out inc ho hi hf o
  exact exec p i (predecessorTick v pre start out inc o) mem indices room wide spanFits hFits hp

end Fetched

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Operand
