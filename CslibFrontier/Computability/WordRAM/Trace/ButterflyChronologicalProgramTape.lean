/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalFetch
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalFetch

/-!
# Runtime instruction fetch from a private program tape

The private verifier dispatches on the four numeric fields of the program
counter record in memory. The same seven-register code handles every program
and returns opcode zero beyond its last instruction.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Fetch.ProgramTape

/-- The first word and instruction count of the immutable program area. -/
structure Layout where
  /-- Start of the opcode of instruction zero. -/
  base : ℕ
  /-- Number of consecutive four-word records. -/
  count : ℕ

/-- The four physical words of the public instruction format. -/
def fieldWords (f : Fields) : Fin 4 → ℕ := ![f.opcode.val, f.a, f.b, f.c]

/-- Serialize each actual opcode record, in program-counter order. -/
def words {r : ℕ} (p : List (Jobs.Instruction .exact r)) : List ℕ :=
  (List.finRange p.length).flatMap fun i =>
    (List.finRange 4).map (fieldWords (fields (some p[i])))

/-- The program image has exactly four words per instruction. -/
theorem words_length {r : ℕ} (p : List (Jobs.Instruction .exact r)) :
    (words p).length = 4 * p.length := by
  simp only [words, List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
    List.sum_replicate_nat, Nat.mul_comm]

/-- The input format preserves fitting instruction fields when stored as numeric words. -/
theorem words_fit {r m : ℕ} (p : List (Jobs.Instruction .exact r))
    (hLength : Fits m (4 * p.length))
    (hFields : ∀ ins ∈ p, FitsFields m (fields (some ins))) : InputFits m (words p) := by
  refine ⟨by rwa [words_length], fun n hn => ?_⟩
  simp only [words, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hn
  obtain ⟨i, j, rfl⟩ := hn
  obtain ⟨ho, ha, hb, hc⟩ := hFields p[i] (List.getElem_mem i.isLt)
  fin_cases j
  · exact ho
  · exact ha
  · exact hb
  · exact hc

/-- Each addressed row is the underlying public instruction record. -/
@[expose] def Image {r : ℕ} (L : Layout) (p : List (Jobs.Instruction .exact r))
    (mem : ℕ → ℕ) : Prop :=
  L.count = p.length ∧ ∀ i : Fin p.length, ∀ j : Fin 4,
    mem (L.base + 4 * i.val + j.val) = fieldWords (fields (some p[i])) j

/-- The standard word-list input has the program image immediately after its prefix. -/
theorem image_init {r s : ℕ} (pre : List ℕ) (p : List (Jobs.Instruction .exact r)) :
    Image ⟨pre.length + 1, p.length⟩ p (Data.init (pre ++ words p) : Data s).mem := by
  refine ⟨rfl, fun i j => ?_⟩
  change (Data.init _ : Data s).mem (pre.length + 1 + 4 * i.val + j.val) = _
  rw [show pre.length + 1 + 4 * i.val + j.val = pre.length + 1 + (i.val * 4 + j.val)
    by omega]
  exact Data.init_mem_flatMap_finRange pre (fun i => fieldWords (fields (some p[i]))) i j

private abbrev pointer : Fin 7 := 0
private abbrev base : Fin 7 := 1
private abbrev limit : Fin 7 := 2

/-- The original three scratch slots contain the requested PC and two tape parameters. -/
@[expose] def initial (L : Layout) (pc : ℕ) (mem : ℕ → ℕ) : Data 7 :=
  ⟨![pc, L.base, L.count, 0, 0, 0, 0], mem⟩

/-- Use the same argument registers as the physical row reader. -/
@[expose] def Ready (L : Layout) (pc : ℕ) (x : Data 7) : Prop :=
  x.regs 0 = pc ∧ x.regs 1 = L.base ∧ x.regs 2 = L.count

private def readFields : Code .exact 7 := ram_exact[
  pointer ← pointer + pointer;
  pointer ← pointer + pointer;
  pointer ← pointer + base;
  base ← #1;
  opcode ← *pointer;
  pointer ← pointer + base;
  first ← *pointer;
  pointer ← pointer + base;
  second ← *pointer;
  pointer ← pointer + base;
  third ← *pointer ]

private def absent : Code .exact 7 := ram_exact[
  opcode ← #0;
  first ← #0;
  second ← #0;
  third ← #0 ]

/-- One serialized lookup program, with no program-dependent instructions. -/
def code : Code .exact 7 := .branch (.lt pointer limit) readFields absent

/-- The fixed lookup costs at most thirteen native ticks and frames the entire memory. -/
theorem exec_from {r m : ℕ} (L : Layout) (p : List (Jobs.Instruction .exact r)) (pc : ℕ)
    (x : Data 7) (ready : Ready L pc x) (img : Image L p x.mem)
    (room : Fits m (L.base + 4 * L.count)) :
    ∃ y, ExecWithin m code x y 13 ∧ y.mem = x.mem ∧
      y.regs opcode = (fields p[pc]?).opcode.val ∧ output y = fields p[pc]? := by
  obtain ⟨hPC, hBase, hCount⟩ := ready
  obtain ⟨hLen, hRows⟩ := img
  let guard := Cond.lt pointer limit
  have hGuard : guard.Holds x ↔ pc < L.count := by
    change x.regs 0 < x.regs 2 ↔ _
    rw [hPC, hCount]
  by_cases active : pc < L.count
  · let i : Fin p.length := ⟨pc, hLen ▸ active⟩
    let f := fields (some p[i])
    let addr := L.base + 4 * pc
    have hLookup : fields p[pc]? = f := by
      rw [List.getElem?_eq_getElem i.isLt]
      rfl
    have hOne : Fits m 1 := room.of_le (by omega)
    have h2pc : Fits m (pc + pc) := room.of_le (by omega)
    have h4pc : Fits m ((pc + pc) + (pc + pc)) := room.of_le (by omega)
    have hAddr : Fits m addr := room.of_le (by dsimp only [addr]; omega)
    have hA1 : Fits m (addr + 1) := room.of_le (by dsimp only [addr]; omega)
    have hA2 : Fits m (addr + 1 + 1) := room.of_le (by dsimp only [addr]; omega)
    have hA3 : Fits m (addr + 1 + 1 + 1) := room.of_le (by dsimp only [addr]; omega)
    have a0 : x.mem addr = f.opcode.val := by
      simpa only [Fin.val_zero, Nat.add_zero, fieldWords, Matrix.cons_val_zero, f, addr, i]
        using hRows i 0
    have a1 : x.mem (addr + 1) = f.a := hRows i 1
    have a2 : x.mem (addr + 1 + 1) = f.b := by
      have ha := hRows i 2
      change x.mem (addr + 2) = f.b at ha
      simpa only [Nat.add_assoc] using ha
    have a3 : x.mem (addr + 1 + 1 + 1) = f.c := by
      have ha := hRows i 3
      change x.mem (addr + 3) = f.c at ha
      simpa only [Nat.add_assoc] using ha
    have hAddress : (pc + pc) + (pc + pc) + L.base = addr := by dsimp only [addr]; omega
    have hActual : Fits m ((pc + pc) + (pc + pc) + L.base) := hAddress.symm ▸ hAddr
    have read : ∃ y, ExecWithin m readFields x y 11 ∧
        y.mem = x.mem ∧ y.regs opcode = f.opcode.val ∧ output y = f := by
      apply WP.exists_execWithin
      wram_exec [readFields, hPC, hBase, hOne, h2pc, h4pc, hActual, hAddress,
        hA1, hA2, hA3, a0, a1, a2, a3]
      wram_simp [output]
      cases f with
      | mk tag a b c =>
        congr 1
        apply Fin.ext
        exact Nat.mod_eq_of_lt tag.isLt
    obtain ⟨y, hy, hm, hTag, hF⟩ := read
    refine ⟨y, (ExecWithin.branch_pos (hGuard.mpr active) hy).mono (by decide), hm, ?_, ?_⟩
    · exact hLookup.symm ▸ hTag
    · exact hF.trans hLookup.symm
  · have hLookup : fields p[pc]? = fields (none : Option (Jobs.Instruction .exact r)) := by
      rw [List.getElem?_eq_none (by omega)]
    have read : ∃ y, ExecWithin m absent x y 4 ∧
        y.mem = x.mem ∧ y.regs opcode = 0 ∧ output y = fields
          (none : Option (Jobs.Instruction .exact r)) := by
      apply WP.exists_execWithin
      wram_exec [absent, fits_zero m]
      wram_simp [output, fields]
      rfl
    obtain ⟨y, hy, hm, ht, hf⟩ := read
    exact ⟨y, (ExecWithin.branch_neg (mt hGuard.mp active) hy).mono (by decide), hm,
      hLookup.symm ▸ ht, hf.trans hLookup.symm⟩

/-- Dispatch using the serialized program's base and its instruction count. -/
@[expose] def backend (L : Layout) : Backend := ⟨code, L.base, L.count, 13⟩

/-- The generic physical row reader may use a checked serialized program. -/
theorem backend_sound {r m : ℕ} (L : Layout) (p : List (Jobs.Instruction .exact r))
    (mem : ℕ → ℕ) (img : Image L p mem) (room : Fits m (L.base + 4 * L.count)) :
    (backend L).Sound m p mem := by
  intro pc x hm hpc ha hb _
  obtain ⟨y, hRun, hMem, hTag, hFields⟩ := exec_from L p pc x ⟨hpc, ha, hb⟩ (hm.symm ▸ img) room
  exact ⟨y, hRun, hMem.trans hm, hTag, hFields⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Fetch.ProgramTape
