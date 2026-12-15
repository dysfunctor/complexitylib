/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronological
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Fetching instructions of the fixed public program

The private replay code embeds the instruction list of the fixed public program.
Runtime addresses come from the predecessor state. Large and one-past-end
addresses have the same missing-instruction output. This code has no memory
access, so distributed initialization literals need only reside in their
assigned buckets.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Fetch

private abbrev position : Fin 7 := 0
private abbrev zero : Fin 7 := 1
private abbrev one : Fin 7 := 2

/-- The opcode of the selected instruction. -/
abbrev opcode : Fin 7 := 3

/-- The first operand of the selected instruction. -/
abbrev first : Fin 7 := 4

/-- The second operand of the selected instruction. -/
abbrev second : Fin 7 := 5

/-- The third operand of the selected instruction. -/
abbrev third : Fin 7 := 6

private def emit (f : Fields) : Code .exact 7 :=
  .seq (.op (.const opcode f.opcode.val)) <|
    .seq (.op (.const first f.a)) (.seq (.op (.const second f.b)) (.op (.const third f.c)))

/-- The program is fixed in the private code. The fetch uses a scratch copy of the PC. -/
def code {r : ℕ} : List (Jobs.Instruction .exact r) → Code .exact 7
  | [] => emit (fields (none : Option (Jobs.Instruction .exact r)))
  | i :: p => .branch (.eq position zero) (emit (fields (some i))) <|
      .seq (.op (.exactBin .sub position position one)) (code p)

/-- The argument is the decoded PC of the predecessor word. -/
@[expose] def initial (pc : ℕ) (mem : ℕ → ℕ) : Data 7 :=
  ⟨![pc, 0, 1, 0, 0, 0, 0], mem⟩

/-- Scratch can be arbitrary before fetching. -/
@[expose] def Ready (pc : ℕ) (x : Data 7) : Prop :=
  x.regs 0 = pc ∧ x.regs 1 = 0 ∧ x.regs 2 = 1

/-- The fetched numeric words, with opcode in the five-bit selector. -/
@[expose] def output (x : Data 7) : Fields :=
  ⟨Fin.ofNat 32 (x.regs opcode), x.regs first, x.regs second, x.regs third⟩

/-- The instruction fields fit the private word width. -/
def FitsFields (w : ℕ) (f : Fields) : Prop :=
  Fits w f.opcode.val ∧ Fits w f.a ∧ Fits w f.b ∧ Fits w f.c

private theorem emit_exec {m : ℕ} (f : Fields) (x : Data 7) (fits : FitsFields m f) :
    ∃ y, ExecWithin m (emit f) x y 4 ∧ y.mem = x.mem ∧
      y.regs opcode = f.opcode.val ∧ output y = f := by
  obtain ⟨ho, ha, hb, hc⟩ := fits
  apply WP.exists_execWithin
  wram_exec [emit, ho, ha, hb, hc]
  wram_simp [output]
  cases f with
  | mk t a b c =>
    congr 1
    apply Fin.ext
    exact Nat.mod_eq_of_lt t.isLt

/-- Exact dispatch through the fixed program with a clock independent of the PC.
There is no initialized instruction memory to supply. -/
theorem exec_from {r m : ℕ} (p : List (Jobs.Instruction .exact r)) (pc : ℕ)
    (x : Data 7) (H : Ready pc x) (hPC : Fits m pc)
    (hFits : ∀ i ∈ p, FitsFields m (fields (some i))) :
    ∃ y, ExecWithin m (code p) x y (3 * p.length + 4) ∧ y.mem = x.mem ∧
      y.regs opcode = (fields p[pc]?).opcode.val ∧ output y = fields p[pc]? := by
  induction p generalizing pc x with
  | nil =>
    have hz := fits_zero m
    simpa only [code, List.length_nil, Nat.mul_zero, Nat.zero_add, List.getElem?_nil]
      using emit_exec (fields (none : Option (Jobs.Instruction .exact r))) x ⟨hz, hz, hz, hz⟩
  | cons i p ih =>
    obtain ⟨hpos, hzero, hone⟩ := H
    let cond := Cond.eq position zero
    let tail := Code.op (.exactBin .sub position position one)
    by_cases he : pc = 0
    · have hCond : cond.Holds x := by
        change x.regs position = x.regs zero
        rw [hpos, hzero, he]
      obtain ⟨y, hy, hm, ht, hv⟩ := emit_exec (fields (some i)) x
        (hFits i (List.mem_cons_self ..))
      have hrun : ExecWithin m (code (i :: p)) x y 5 := ExecWithin.branch_pos hCond hy
      refine ⟨y, hrun.mono (by simp only [List.length_cons]; omega), hm, ?_, ?_⟩
      · simpa only [he, List.getElem?_cons_zero] using ht
      · simpa only [he, List.getElem?_cons_zero] using hv
    · have hCond : ¬ cond.Holds x := by simpa only [cond, Cond.Holds, hpos, hzero] using he
      let a := x.set position (pc - 1)
      have hSub : 1 ≤ pc := Nat.pos_of_ne_zero he
      have hFit := hPC.of_le (Nat.sub_le pc 1)
      have runA : ExecWithin m tail x a 1 := by
        apply WP.execWithin
        wram_exec [tail, hpos, hone, hSub, hFit]
        rfl
      have ha : Ready (pc - 1) a := by wram_simp [Ready, a, hzero, hone]
      obtain ⟨y, hy, hm, ht, hv⟩ := ih (pc - 1) a ha hFit
        (fun j hj => hFits j (List.mem_cons_of_mem _ hj))
      have hrun : ExecWithin m (code (i :: p)) x y (1 + (3 * p.length + 4) + 2) :=
        ExecWithin.branch_neg hCond (runA.seq hy)
      have hLookup : (i :: p)[pc]? = p[pc - 1]? := by
        cases pc with
        | zero => contradiction
        | succ pc => rfl
      exact ⟨y, hrun.mono (by simp only [List.length_cons]; omega), hm, hLookup ▸ ht,
        hLookup ▸ hv⟩

/-- Executable fetch and its two persistent input registers. -/
structure Backend where
  /-- Fixed native lookup in the common seven-register bank. -/
  program : Code .exact 7
  /-- Argument in the first scratch register. -/
  argA : ℕ
  /-- Argument in the second scratch register. -/
  argB : ℕ
  /-- Upper bound per lookup. -/
  ticks : ℕ

/-- The common initial register image for either source of instruction fields. -/
@[expose] def Backend.initial (b : Backend) (pc : ℕ) (mem : ℕ → ℕ) : Data 7 :=
  ⟨![pc, b.argA, b.argB, 0, 0, 0, 0], mem⟩

/-- The lookup agrees with the public instruction list and is read-only on the shared tape. -/
@[expose] def Backend.Sound {r : ℕ} (b : Backend) (m : ℕ)
    (p : List (Jobs.Instruction .exact r)) (mem : ℕ → ℕ) : Prop :=
  ∀ (pc : ℕ) (x : Data 7), x.mem = mem → x.regs 0 = pc →
    x.regs 1 = b.argA → x.regs 2 = b.argB → Fits m pc →
    ∃ y, ExecWithin m b.program x y b.ticks ∧ y.mem = mem ∧
      y.regs opcode = (fields p[pc]?).opcode.val ∧ output y = fields p[pc]?

/-- Dispatch from instruction literals embedded in the existing native code. -/
@[expose] def Backend.embedded {r : ℕ} (p : List (Jobs.Instruction .exact r)) : Backend :=
  ⟨Fetch.code p, 0, 1, 3 * p.length + 4⟩

/-- Correctness of lookup in an instruction list embedded in the native code. -/
theorem Backend.embedded_sound {r m : ℕ} (p : List (Jobs.Instruction .exact r))
    (mem : ℕ → ℕ) (fit : ∀ ins ∈ p, FitsFields m (fields (some ins))) :
    (embedded p).Sound m p mem := by
  intro pc x hx hpc ha hb hfit
  obtain ⟨y, hr, hm, ht, hf⟩ := exec_from p pc x ⟨hpc, ha, hb⟩ hfit fit
  exact ⟨y, hr, hm.trans hx, ht, hf⟩

namespace FromRow

open Layers Clock

private abbrev readBank : Fin 8 → Fin 15 := Fin.castAdd 7
private abbrev fetchBank : Fin 7 → Fin 15 := Fin.natAdd 8

private def move : Code .exact 15 :=
  .op (.copy (fetchBank position) (readBank PackedFieldScan.value))

/-- Read the PC and execute the selected seven-register lookup. -/
def codeWith (lookup : Code .exact 7) : Code .exact 15 :=
  .seq (PackedFieldScan.code.rename readBank) (.seq move (lookup.rename fetchBank))

/-- Initial image with the selected lookup's persistent arguments. -/
def initialWith (b : Backend) (atPc k : ℕ) (mem : ℕ → ℕ) : Data 15 :=
  BucketLaunch.pair (PackedFieldScan.initial atPc k mem) (b.initial 0 mem)

/-- Pack the PC's actual little-endian bits and use it to address the fixed instruction code. -/
def code {r : ℕ} (p : List (Jobs.Instruction .exact r)) : Code .exact 15 :=
  .seq (PackedFieldScan.code.rename readBank) (.seq move ((Fetch.code p).rename fetchBank))

/-- The two banks start with just the address and width of the physical PC field. -/
def initial (atPc k : ℕ) (mem : ℕ → ℕ) : Data 15 :=
  BucketLaunch.pair (PackedFieldScan.initial atPc k mem) (Fetch.initial 0 mem)

/-- Read back the result of the native instruction lookup. -/
@[expose] def output (x : Data 15) : Fields := Fetch.output (x.comap (Fin.natAdd 8))

/-- Decoded numeric opcode at the output of the physical lookup. -/
abbrev opcode : Fin 15 := Fin.natAdd 8 Fetch.opcode

/-- Read and fetch with the selected executable lookup, preserving the entire physical memory. -/
theorem exec_readback_with {r m k : ℕ} (b : Backend) (p : List (Jobs.Instruction .exact r))
    (atPc : ℕ) (mem : ℕ → ℕ) (wide : k ≤ m) (room : Fits m (atPc + k)) (sound : b.Sound m p mem) :
    let pc := (BitString.equivFin k (PackedFieldScan.bits mem atPc k)).val
    ∃ y, ExecWithin m (codeWith b.program) (initialWith b atPc k mem) y (11 * k + (b.ticks + 3)) ∧
      y.mem = mem ∧ output y = fields p[pc]? ∧
        y.regs opcode = (fields p[pc]?).opcode.val := by
  intro pc
  let x := initialWith b atPc k mem
  have hread : x.comap readBank = PackedFieldScan.initial atPc k mem := by
    apply Data.ext
    · funext j
      simp only [x, initialWith, BucketLaunch.pair, Data.comap_regs, Fin.addCases_left]
    · rfl
  have hi : readBank.Injective := Fin.castAdd_injective _ _
  have hj : fetchBank.Injective := Fin.natAdd_injective _ _
  have disj (i : Fin 8) (j : Fin 7) : readBank i ≠ fetchBank j := by
    intro h
    have he := congrArg Fin.val h
    change i.val = 8 + j.val at he
    have := i.isLt
    omega
  obtain ⟨a, ha, ham, hap, _, _⟩ := PackedFieldScan.exec atPc k mem room wide
  let u := a.extend readBank x
  have runB : ExecWithin m (PackedFieldScan.code.rename readBank) x u (11 * k + 2) :=
    (hread.symm ▸ ha).rename hi
  have hPC : u.regs (readBank PackedFieldScan.value) = pc :=
    (Data.extend_regs_of_eq hi a x _ _ rfl).trans hap
  let c := u.set (fetchBank position) pc
  have runC : ExecWithin m move u c 1 := by
    apply WP.execWithin
    wram_exec [move, hPC]
    rfl
  have hKept (j : Fin 7) : u.regs (fetchBank j) = (b.initial 0 mem).regs j := by
    rw [Data.extend_regs_of_forall_ne a x _ (fun i => disj i j)]
    simp only [x, initialWith, BucketLaunch.pair, Fin.addCases_right]
  have hCmem : (c.comap fetchBank).mem = mem := ham
  have hCpc : (c.comap fetchBank).regs 0 = pc := by
    change c.regs (fetchBank position) = pc
    exact Data.set_regs_self ..
  have hCa : (c.comap fetchBank).regs 1 = b.argA := by
    change c.regs (fetchBank zero) = b.argA
    have ha := hKept zero
    change u.regs (fetchBank zero) = b.argA at ha
    wram_simp [c, ha]
  have hCb : (c.comap fetchBank).regs 2 = b.argB := by
    change c.regs (fetchBank one) = b.argB
    have hb := hKept one
    change u.regs (fetchBank one) = b.argB at hb
    wram_simp [c, hb]
  have hf : Fits m pc := (BitString.equivFin k (PackedFieldScan.bits mem atPc k)).isLt.trans_le
    (Nat.pow_le_pow_right (by decide) wide)
  obtain ⟨d, hd, hdm, htag, hval⟩ := sound pc (c.comap fetchBank) hCmem hCpc hCa hCb hf
  let y := d.extend fetchBank c
  have runY : ExecWithin m (b.program.rename fetchBank) c y b.ticks := hd.rename hj
  refine ⟨y, (runB.seq (runC.seq runY)).mono (by omega), hdm, ?_, ?_⟩
  · change Fetch.output (y.comap fetchBank) = _
    rw [Data.comap_extend hj d c, hval]
  · exact (Data.extend_regs_of_eq hj d c _ _ rfl).trans htag

/-- Read and fetch in one execution. The physical bit region and all dirty memory are unchanged. -/
theorem exec_readback {r m k : ℕ} (p : List (Jobs.Instruction .exact r)) (atPc : ℕ) (mem : ℕ → ℕ)
    (wide : k ≤ m) (room : Fits m (atPc + k))
    (hFits : ∀ i ∈ p, FitsFields m (fields (some i))) :
    let pc := (BitString.equivFin k (PackedFieldScan.bits mem atPc k)).val
    ∃ y, ExecWithin m (code p) (initial atPc k mem) y (11 * k + 3 * p.length + 7) ∧
      y.mem = mem ∧ output y = fields p[pc]? ∧
        y.regs opcode = (fields p[pc]?).opcode.val := by
  obtain ⟨y, hr, hm, ht, hf⟩ := exec_readback_with (Backend.embedded p) p atPc mem wide room
    (Backend.embedded_sound p mem hFits)
  refine ⟨y, hr.mono ?_, hm, ht, hf⟩
  simp only [Backend.embedded]
  omega

/-- Read and fetch in one execution, with the complete decoded instruction. -/
theorem exec {r m k : ℕ} (p : List (Jobs.Instruction .exact r)) (atPc : ℕ) (mem : ℕ → ℕ)
    (wide : k ≤ m) (room : Fits m (atPc + k))
    (hFits : ∀ i ∈ p, FitsFields m (fields (some i))) :
    let pc := (BitString.equivFin k (PackedFieldScan.bits mem atPc k)).val
    ∃ y, ExecWithin m (code p) (initial atPc k mem) y (11 * k + 3 * p.length + 7) ∧
      y.mem = mem ∧ output y = fields p[pc]? := by
  obtain ⟨y, hy, hm, ho, _⟩ := exec_readback p atPc mem wide room hFits
  exact ⟨y, hy, hm, ho⟩

/-- The lookup uses the actual predecessor PC selected by the chronological
predicate on occupied ports. Only the fixed starting row and local port buffers
supply data to this routine. -/
theorem physical_exec {h low r k w base m : ℕ} (p : List (Jobs.Instruction .exact r))
    (v : Position h) (o : Offset low) (fixedAt pre ticks : ℕ)
    (start : RowAdjacency.Row r k) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let mask := Neighbors.mask (physicalSchedule h low r k w)
    let exit := Butterfly.selected mask v.1 out
    let enter := Butterfly.selected mask ((finRotate _).symm v.1) inc
    let word : Offset low → BitString (tickWidth r k w) := fun j b =>
      exit (.inl (Fin.last ((h + low) * (h + low)), j, Fin.castAdd (memoryWidth h low w) b))
    let carried := (Neighbors.predecessor v.2 enter).map (· ∘ Fin.castAdd (memoryWidth h low w))
    let seed := pack start ((false, 0) : BinaryChoice.Slot w) (fun _ => false)
    let before := if (Batcher.row v.2 o).val = pre then seed
      else (Memory.nearby word carried o).getD seed
    k ≤ m → Fits m (L.previous o.val + k + k) →
    (∀ i ∈ p, FitsFields m (fields (some i))) →
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat) →
    ∃ y, ExecWithin m (code p) (initial (L.previous o.val + k) k mem) y
        (11 * k + 3 * p.length + 7) ∧
      y.mem = mem ∧ output y = fields p[(rowPart before .value).val]? := by
  intro L P mask exit enter word carried seed before wk room hFits ho hi hf
  obtain ⟨_, readPrev⟩ :=
    fields_read (base := base) v fixedAt pre ticks start mem out inc ho hi hf o
  have hBlock : PackedFieldScan.bits mem (L.previous o.val + k) k =
      BitString.block (before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1))
        ((0 : Fin (r + 1)).succ) := by
    funext j
    let b := finProdFinEquiv ((0 : Fin (r + 1)).succ, j)
    have read := congrFun readPrev b
    change PackedFieldScan.bits mem (L.previous o.val + k) k j = _
    simpa only [PackedFieldScan.bits, BitString.block_apply, b, before, L, word, carried, mask,
      exit, enter, seed, finProdFinEquiv_apply_val, Fin.val_succ, Fin.val_zero, Nat.zero_add,
      Nat.mul_one, Nat.add_comm j.val k, Nat.add_assoc] using read
  obtain ⟨y, hy, hm, hv⟩ := exec p (L.previous o.val + k) mem wk room hFits
  refine ⟨y, hy, hm, ?_⟩
  simpa only [hBlock, rowPart] using hv

end FromRow

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Fetch
