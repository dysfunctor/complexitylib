/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobWordEmitter
import all CslibFrontier.Computability.WordRAM.Trace.JobIssuance
public import CslibFrontier.Computability.WordRAM.Trace.JobEmissionRename
public import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Native public issue of a job stored one bit per cell

A fixed loop opens a job, sends the bits stored in consecutive memory cells through actual
append-bit instructions and closes the job. It does not write memory.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.RawArray

open WordEmitter

/-- Register 0 holds the address of the next bit, register 1 holds one and register 2 holds
the address after the last bit. Only registers 0 and 3 are modified. The block ends at its
last label plus one. -/
def code (pc : ℕ) : List (Instruction .exact 4) :=
  [.beginJob, .native (.branch (.lt 0 2) (pc + 3)), .native (.jump (pc + 7)),
   .native (.op (.load 3 0)), .appendBit 3, .native (.op (.exactBin .add 0 0 1)),
   .native (.jump (pc + 1)), .endJob]

/-- The inner loop on a bank of at least four registers. With tags enabled it emits
one extra instruction for every stored bit. -/
def spanCode (extra : ℕ) (tag : Bool) (pc : ℕ) : List (Instruction .exact (extra + 4)) :=
  [.native (.branch (.lt 0 2) (pc + 2)), .native (.jump (pc + 6 + tag.toNat)),
   .native (.op (.load 3 0))] ++ (if tag then [.appendBit 1] else []) ++
  [.appendBit 3, .native (.op (.exactBin .add 0 0 1)), .native (.jump pc)]

/-- Issue a span, optionally tagging each bit, and leave the pointer just past the end. -/
theorem emit_span {extra w pc : ℕ} {p : List (Instruction .exact (extra + 4))}
    (tag : Bool) (atCode : Installed p pc (spanCode extra tag pc))
    (bits : List Bool) (src : ℕ) (x : Data (extra + 4)) (hs : x.regs 0 = src) (ho : x.regs 1 = 1)
    (he : x.regs 2 = src + bits.length) (fit : Fits w (src + bits.length))
    (hmem : ∀ i : Fin bits.length, x.mem (src + i.val) = bits[i.val].toNat) :
    ∃ y, Emission w p ⟨pc, x⟩ ⟨pc + 6 + tag.toNat, y⟩ ((5 + tag.toNat) * bits.length + 2)
        ((WordEmitter.stream tag bits).map Command.bit) ∧
      y.mem = x.mem ∧ y.regs 0 = src + bits.length ∧
      ∀ i, i ≠ 0 → i ≠ 3 → y.regs i = x.regs i := by
  induction bits generalizing x src with
  | nil =>
    have hb := Emission.branch (w := w) x (.lt 0 2)
      (atCode ⟨0, by cases tag <;> simp [spanCode]⟩)
    have halt := Emission.jump (w := w) x (atCode ⟨1, by cases tag <;> simp [spanCode]⟩)
    have run : Emission w p ⟨pc, x⟩ ⟨pc + 1, x⟩ 1 [] := by simpa [hs, he] using hb
    cases tag <;> exact ⟨x, run.seq halt, rfl, by simpa using hs, fun _ _ _ => rfl⟩
  | cons b bs ih =>
    let a := x.set 3 b.toNat
    let c := a.set 0 (src + 1)
    obtain ⟨h03, h13, h23, h20⟩ :
        (0 : Fin (extra + 4)) ≠ 3 ∧ (1 : Fin (extra + 4)) ≠ 3 ∧
        (2 : Fin (extra + 4)) ≠ 3 ∧ (2 : Fin (extra + 4)) ≠ 0 := by
      simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 3 < extra + 4 by omega),
        Nat.mod_eq_of_lt (show 2 < extra + 4 by omega)]
    have here : x.mem src = b.toNat := by simpa using hmem ⟨0, by simp⟩
    have next : Fits w (src + 1) := fit.of_le (by simp)
    have hb := Emission.branch (w := w) x (.lt 0 2)
      (atCode ⟨0, by cases tag <;> simp [spanCode]⟩)
    have ent : Emission w p ⟨pc, x⟩ ⟨pc + 2, x⟩ 1 [] := by simpa [hs, he] using hb
    have load : Emission w p ⟨pc + 2, x⟩ ⟨pc + 3, a⟩ 1 [] := by
      apply Emission.op (atCode ⟨2, by cases tag <;> simp [spanCode]⟩)
      simp [Op.eval, a, hs, here]
    have send : Emission w p ⟨pc + 3, a⟩ ⟨pc + 4 + tag.toNat, a⟩ (1 + tag.toNat)
        ((WordEmitter.stream tag [b]).map Command.bit) := by
      cases tag with
      | false => exact Emission.bit a 3 b (atCode ⟨3, by simp [spanCode]⟩) (by simp [a])
      | true =>
        have one := Emission.bit (w := w) a 1 true (atCode ⟨3, by simp [spanCode]⟩)
          (by simp [a, h13, ho])
        exact one.seq (Emission.bit a 3 b (atCode ⟨4, by simp [spanCode]⟩) (by simp [a]))
    have add : Emission w p ⟨pc + 4 + tag.toNat, a⟩ ⟨pc + 5 + tag.toNat, c⟩ 1 [] := by
      cases tag
      · apply Emission.op (atCode ⟨4, by simp [spanCode]⟩)
        simp [c, a, h03, h13, hs, ho, Data.put_of_fits next]
      · apply Emission.op (atCode ⟨5, by simp [spanCode]⟩)
        simp [c, a, h03, h13, hs, ho, Data.put_of_fits next]
    have jump : Emission w p ⟨pc + 5 + tag.toNat, c⟩ ⟨pc, c⟩ 1 [] := by
      cases tag
      · exact Emission.jump c (atCode ⟨5, by simp [spanCode]⟩)
      · exact Emission.jump c (atCode ⟨6, by simp [spanCode]⟩)
    obtain ⟨y, tail, hm, h0, hr⟩ := ih (src + 1) c (by simp [c]) (by simp [c, a, h13, ho])
      (by simp [c, a, h20, h23, he]; omega) (fit.of_le (by simp; omega)) (fun i => by
        have at_ := hmem ⟨i.val + 1, by simp⟩
        simpa [c, a, Nat.add_assoc, Nat.add_comm 1 i.val] using at_)
    have frame (i : Fin (extra + 4)) (h0 : i ≠ 0) (h3 : i ≠ 3) : c.regs i = x.regs i := by
      simp [c, a, Data.set_regs, Function.update_of_ne h0, Function.update_of_ne h3]
    have run := ent.seq (load.seq (send.seq (add.seq (jump.seq tail))))
    refine ⟨y, ?_, hm, by simpa [Nat.add_assoc, Nat.add_comm 1] using h0,
      fun i h0 h3 => (hr i h0 h3).trans (frame i h0 h3)⟩
    rw [List.length_cons, show (5 + tag.toNat) * (bs.length + 1) + 2 =
      1 + (1 + (1 + tag.toNat + (1 + (1 + ((5 + tag.toNat) * bs.length + 2))))) by ring]
    rw [← List.singleton_append, WordEmitter.stream_append, List.map_append]
    simpa only [List.nil_append] using run

/-- The raw job loop issues exactly the job stored at the source cells and keeps memory. -/
theorem emit_job {w pc : ℕ} {p : List (Instruction .exact 4)}
    (atCode : Installed p pc (code pc)) (bits : List Bool) (src : ℕ) (x : Data 4)
    (hs : x.regs 0 = src) (ho : x.regs 1 = 1) (he : x.regs 2 = src + bits.length)
    (fit : Fits w (src + bits.length))
    (hmem : ∀ i : Fin bits.length, x.mem (src + i.val) = bits[i.val].toNat) :
    ∃ y, Emission w p ⟨pc, x⟩ ⟨pc + 8, y⟩ (5 * bits.length + 4) (encode [bits]) ∧
      y.mem = x.mem ∧ y.regs 0 = src + bits.length ∧
      ∀ i : Fin 4, i ≠ 0 → i ≠ 3 → y.regs i = x.regs i := by
  have inner : Installed p (pc + 1) (spanCode 0 false (pc + 1)) := by
    intro i
    have hi := i.isLt
    change i.val < 6 at hi
    have h := atCode ⟨1 + i.val, by simp [code]; omega⟩
    rw [Nat.add_assoc]
    refine h.trans ?_
    fin_cases i <;> rfl
  obtain ⟨y, run, hm, h0, hr⟩ := emit_span false inner bits src x hs ho he fit hmem
  have open_ : p[pc]? = some .beginJob := by
    simpa [code] using atCode ⟨0, by simp [code]⟩
  have close : p[pc + 7]? = some .endJob := by
    simpa [code] using atCode ⟨7, by simp [code]⟩
  have first : Emission w p ⟨pc, x⟩ ⟨pc + 1, x⟩ 1 [.beginJob] := by
    apply Emission.tick
    · simp only [emit, open_]
    · apply stepRand_jump
      simp only [getElem?_erase, open_, Option.map_some, Instruction.erase]
  have last : Emission w p ⟨pc + 7, y⟩ ⟨pc + 7 + 1, y⟩ 1 [.endJob] := by
    apply Emission.tick
    · simp only [emit, close]
    · apply stepRand_jump
      simp only [getElem?_erase, close, Option.map_some, Instruction.erase]
  refine ⟨y, ?_, hm, h0, hr⟩
  have all := first.seq (run.seq last)
  rw [show 5 * bits.length + 4 = 1 + (5 * bits.length + 2 + 1) by omega]
  simpa [WordEmitter.stream, encode] using all

/-- A contained block is installed at its label. -/
theorem installed_of_contains {r : ℕ} {p block : List (Instruction .exact r)} {pc : ℕ}
    (h : Cslib.Program.Contains p pc block) : Installed p pc block := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  exact installed_append pre block post

/-- The raw job loop in any injected register bank of a larger program. -/
theorem emit_job_at {w pc r : ℕ} (bank : Fin 4 ↪ Fin r) {q : List (Instruction .exact r)}
    (placed : Cslib.Program.Contains q pc ((code pc).map (Instruction.rename bank)))
    (bits : List Bool) (src : ℕ) (x : Data r)
    (hs : x.regs (bank 0) = src) (ho : x.regs (bank 1) = 1)
    (he : x.regs (bank 2) = src + bits.length) (fit : Fits w (src + bits.length))
    (hmem : ∀ i : Fin bits.length, x.mem (src + i.val) = bits[i.val].toNat) :
    ∃ y, Emission w q ⟨pc, x⟩ ⟨pc + 8, y⟩ (5 * bits.length + 4) (encode [bits]) ∧
      y.mem = x.mem ∧ y.regs (bank 0) = src + bits.length ∧
      ∀ i, i ≠ bank 0 → i ≠ bank 3 → y.regs i = x.regs i := by
  let pad : List (Instruction .exact 4) := List.replicate pc (.native (.halt 0))
  have atCode : Installed (pad ++ code pc) pc (code pc) := by
    have h := installed_append pad (code pc) []
    simpa only [pad, List.append_nil, List.length_replicate] using h
  obtain ⟨y, run, hm, h0, hr⟩ :=
    emit_job (w := w) atCode bits src (x.comap bank) hs ho he fit hmem
  have moved := Emission.rename_at 0 run bank.injective placed x rfl
  refine ⟨y.extend bank x, moved, hm, ?_, fun i h0' h3' => ?_⟩
  · rw [Data.extend_regs_of_eq bank.injective y x 0 _ rfl]
    exact h0
  · by_cases hi : ∃ j, bank j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [Data.extend_regs_of_eq bank.injective y x j _ rfl]
      exact hr j (fun h => h0' (h ▸ rfl)) (fun h => h3' (h ▸ rfl))
    · exact Data.extend_regs_of_forall_ne _ _ _ (fun j h => hi ⟨j, h⟩)

/-- The bank of the job loop inside the list loop. -/
def inner : Fin 4 ↪ Fin 6 := Fin.castLEEmb (by decide)

/-- Registers 4 and 5 hold the address of the next table entry and the address after the
last entry. An entry is the address of the first bit of a job followed by the address after
its last bit. Register 1 holds one. The block ends at its last label plus one. -/
def listCode (pc : ℕ) : List (Instruction .exact 6) :=
  [.native (.branch (.lt 4 5) (pc + 2)), .native (.jump (pc + 15)),
   .native (.op (.load 0 4)), .native (.op (.exactBin .add 4 4 1)),
   .native (.op (.load 2 4)), .native (.op (.exactBin .add 4 4 1))] ++
  ((code (pc + 6)).map (Instruction.rename inner) ++ [.native (.jump pc)])

/-- The list loop issues the jobs of a table in order and keeps memory. -/
theorem emit_jobs {w pc : ℕ} {p : List (Instruction .exact 6)}
    (placed : Cslib.Program.Contains p pc (listCode pc)) (jobs : List (List Bool))
    (table : ℕ) (src : ℕ → ℕ) (x : Data 6)
    (ho : x.regs 1 = 1) (ht : x.regs 4 = table) (he : x.regs 5 = table + 2 * jobs.length)
    (fit : Fits w (table + 2 * jobs.length))
    (stored : ∀ i : Fin jobs.length, x.mem (table + 2 * i.val) = src i.val ∧
      x.mem (table + 2 * i.val + 1) = src i.val + jobs[i.val].length ∧
      Fits w (src i.val + jobs[i.val].length) ∧
      ∀ k : Fin jobs[i.val].length, x.mem (src i.val + k.val) = jobs[i.val][k.val].toNat) :
    ∃ y, Emission w p ⟨pc, x⟩ ⟨pc + 15, y⟩
        ((jobs.map fun j => 5 * j.length + 10).sum + 2) (encode jobs) ∧
      y.mem = x.mem ∧ y.regs 1 = 1 ∧ y.regs 5 = x.regs 5 := by
  have atCode := installed_of_contains placed
  have atRaw : Cslib.Program.Contains p (pc + 6)
      ((code (pc + 6)).map (Instruction.rename inner)) := placed.append_right.append_left
  induction jobs generalizing table src x with
  | nil =>
    have hb := Emission.branch (w := w) x (.lt 4 5) (atCode ⟨0, by simp [listCode, code]⟩)
    have halt := Emission.jump (w := w) x (atCode ⟨1, by simp [listCode, code]⟩)
    have run : Emission w p ⟨pc, x⟩ ⟨pc + 1, x⟩ 1 [] := by simpa [ht, he] using hb
    exact ⟨x, run.seq halt, rfl, ho, rfl⟩
  | cons j js ih =>
    obtain ⟨first, last, room, bits⟩ := stored ⟨0, by simp⟩
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at first last room bits
    let a := x.set 0 (src 0)
    let b := a.set 4 (table + 1)
    let c := b.set 2 (src 0 + j.length)
    let d := c.set 4 (table + 2)
    have one : Fits w (table + 1) := fit.of_le (by simp only [List.length_cons]; omega)
    have two : Fits w (table + 2) := fit.of_le (by simp only [List.length_cons]; omega)
    have hb := Emission.branch (w := w) x (.lt 4 5) (atCode ⟨0, by simp [listCode, code]⟩)
    have ent : Emission w p ⟨pc, x⟩ ⟨pc + 2, x⟩ 1 [] := by simpa [ht, he] using hb
    have load₁ : Emission w p ⟨pc + 2, x⟩ ⟨pc + 3, a⟩ 1 [] := by
      apply Emission.op (atCode ⟨2, by simp [listCode, code]⟩)
      simp [Op.eval, a, ht, first]
    have add₁ : Emission w p ⟨pc + 3, a⟩ ⟨pc + 4, b⟩ 1 [] := by
      apply Emission.op (atCode ⟨3, by simp [listCode, code]⟩)
      simp [b, a, ht, ho, Data.put_of_fits one]
    have load₂ : Emission w p ⟨pc + 4, b⟩ ⟨pc + 5, c⟩ 1 [] := by
      apply Emission.op (atCode ⟨4, by simp [listCode, code]⟩)
      simp [Op.eval, c, b, a, last]
    have add₂ : Emission w p ⟨pc + 5, c⟩ ⟨pc + 6, d⟩ 1 [] := by
      apply Emission.op (atCode ⟨5, by simp [listCode, code]⟩)
      simp [d, c, b, a, ho, Data.put_of_fits two]
    obtain ⟨e, raw, hm, -, hr⟩ := emit_job_at (w := w) inner atRaw j (src 0) d
      (by simp [inner, d, c, b, a]) (by simp [inner, d, c, b, a, ho])
      (by simp [inner, d, c, b, a]) room (fun k => by simpa [d, c, b, a] using bits k)
    have back := Emission.jump (w := w) e (atCode ⟨14, by simp [listCode, code]⟩)
    have e1 : e.regs 1 = 1 := by
      rw [hr 1 (by decide) (by decide)]
      simp [d, c, b, a, ho]
    have e4 : e.regs 4 = table + 2 := by
      rw [hr 4 (by decide) (by decide)]
      simp [d]
    have e5 : e.regs 5 = x.regs 5 := by
      rw [hr 5 (by decide) (by decide)]
      simp [d, c, b, a]
    have em : e.mem = x.mem := hm
    obtain ⟨y, tail, ym, y1, y5⟩ := ih (table + 2) (fun i => src (i + 1)) e e1 e4
      (by rw [e5, he]; simp only [List.length_cons]; omega)
      (fit.of_le (by simp only [List.length_cons]; omega)) (fun i => by
        have at_ := stored ⟨i.val + 1, by simp⟩
        simpa [em, Nat.mul_add, Nat.add_assoc, Nat.add_comm 2] using at_)
    refine ⟨y, ?_, ym.trans em, y1, y5.trans e5⟩
    have run := ent.seq (load₁.seq (add₁.seq (load₂.seq (add₂.seq (raw.seq (back.seq tail))))))
    rw [show ((j :: js).map fun j => 5 * j.length + 10).sum + 2 =
      1 + (1 + (1 + (1 + (1 + (5 * j.length + 4 + (1 +
        ((js.map fun j => 5 * j.length + 10).sum + 2))))))) by
      simp only [List.map_cons, List.sum_cons]; omega]
    simpa [encode, Nat.add_assoc] using run

end Cslib.WordRAM.RegisterTrace.Jobs.RawArray
