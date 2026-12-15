/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedRequestOrder
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.SymbolicExec
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedRequestFrames

/-!
# Look up compact prepared request destinations on the native descriptor tape

A visit row carries an ordinal and the raw input interval. The fixed program
gets the destination pointer and padded width from the actual canonical row.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.NativePreparedRequestLookup

open WordRAM SixPartyLayout.NativeMotifInput TerminalRecordGather
open Cslib.RotationMap.NativeRefreshPadding.Tape

private abbrev cursor : Fin 14 := 0
private abbrev limit : Fin 14 := 1
private abbrev visits : Fin 14 := 2
private abbrev output : Fin 14 := 3
private abbrev one : Fin 14 := 4
private abbrev three : Fin 14 := 5
private abbrev four : Fin 14 := 6
private abbrev ptr : Fin 14 := 7
private abbrev record : Fin 14 := 8
private abbrev raw : Fin 14 := 9
private abbrev old : Fin 14 := 10
private abbrev target : Fin 14 := 11
private abbrev padded : Fin 14 := 12
private abbrev writePtr : Fin 14 := 13

private def visit : Code .exact 14 := ram_exact[
  ptr ← cursor * three; ptr ← visits + ptr; record ← *ptr;
  ptr ← ptr + one; raw ← *ptr; ptr ← ptr + one; old ← *ptr;
  ptr ← record * three; target ← *ptr; ptr ← ptr + one; ptr ← ptr + one; padded ← *ptr;
  writePtr ← cursor * four; writePtr ← output + writePtr;
  *writePtr ← raw; writePtr ← writePtr + one;
  *writePtr ← target; writePtr ← writePtr + one;
  *writePtr ← old; writePtr ← writePtr + one; *writePtr ← padded;
  cursor ← cursor + one]

/-- Fixed native compact-frame lookup for the selected order. -/
def code : Code .exact 14 := .loop (.lt cursor limit) visit

/-- Start with the actual visit table and allocated compact request area. -/
@[expose] def initial (base out n : ℕ) (mem : ℕ → ℕ) : Data 14 :=
  ⟨![0, n, base, out, 1, 3, 4, 0, 0, 0, 0, 0, 0, 0], mem⟩

/-- Compute the four runtime request words from the selected three-column visit table. -/
theorem exec {n count w : ℕ} (base out : ℕ) (mem : ℕ → ℕ)
    (ordinal : Fin n → Fin count) (request : Fin n → Request)
    (ordAt : ∀ i, mem (base + 3 * i.val) = (ordinal i).val)
    (rawAt : ∀ i, mem (base + 3 * i.val + 1) = (request i).src)
    (oldAt : ∀ i, mem (base + 3 * i.val + 2) = (request i).old)
    (dstAt : ∀ i, mem (3 * (ordinal i).val) = (request i).dst)
    (paddedAt : ∀ i, mem (3 * (ordinal i).val + 2) = (request i).padded)
    (descriptorBefore : 3 * count ≤ base) (visitBefore : base + 3 * n ≤ out)
    (room : Fits w (out + 4 * n)) :
    ∃ y, ExecWithin w code (initial base out n mem) y (24 * n + 2) ∧
      (∀ (i : Fin n) (j : Fin 4),
        y.mem (out + 4 * i.val + j.val) = NativePreparedRequestFrames.compact (request i) j) ∧
      ∀ a, a < out ∨ out + 4 * n ≤ a → y.mem a = mem a := by
  let x := initial base out n mem
  let C (z : Data 14) := ∀ k : Fin 14, 1 ≤ k.val ∧ k.val ≤ 6 → z.regs k = x.regs k
  refine ExecWithin.loop_writeWords (ticks := 22) visit cursor limit x out mem
    (fun i => NativePreparedRequestFrames.compact (request i)) C (fun _ _ => rfl) rfl rfl
    (fun _ stable => stable limit (by decide)) ?_
  intro z stable frame go
  have arg (k : Fin 14) (hk : 1 ≤ k.val ∧ k.val ≤ 6 := by decide) := stable k hk
  let i : Fin n := ⟨z.regs cursor, go⟩
  let key := (ordinal i).val
  let s := base + 3 * i.val
  let dest := out + 4 * i.val
  let q := request i
  have keyLt : key < count := (ordinal i).isLt
  have iLt := i.isLt
  have atInput : z.regs visits = base := arg visits
  have atOutput : z.regs output = out := arg output
  have atOne : z.regs one = 1 := arg one
  have atThree : z.regs three = 3 := arg three
  have atFour : z.regs four = 4 := arg four
  have atIndex : z.regs cursor = i.val := rfl
  have inOffset : i.val * 3 = 3 * i.val := Nat.mul_comm ..
  have outOffset : i.val * 4 = 4 * i.val := Nat.mul_comm ..
  have keyOffset : key * 3 = 3 * key := Nat.mul_comm ..
  have atKey : z.mem s = key := (frame _ (Or.inl (by dsimp [s]; omega))).trans (ordAt i)
  have atRaw : z.mem (s + 1) = q.src :=
    (frame _ (Or.inl (by dsimp [s]; omega))).trans (rawAt i)
  have atOld : z.mem (s + 2) = q.old :=
    (frame _ (Or.inl (by dsimp [s]; omega))).trans (oldAt i)
  have atDst : z.mem (3 * key) = q.dst :=
    (frame _ (Or.inl (by omega))).trans (dstAt i)
  have atPadded : z.mem (3 * key + 2) = q.padded :=
    (frame _ (Or.inl (by omega))).trans (paddedAt i)
  have fit (k : ℕ) (hk : k ≤ out + 4 * n) : Fits w k := room.of_le hk
  obtain ⟨y, run, row, memAt⟩ : ∃ y, ExecWithin w visit z y 22 ∧
      y.regs cursor = i.val + 1 ∧
      y.mem = writeWords z.mem dest (NativePreparedRequestFrames.compact q) := by
    apply WP.exists_execWithin
    simp only [s, Nat.add_assoc] at atKey atRaw atOld
    wram_exec [visit, atIndex, atInput, atOutput, atOne, atThree, atFour,
      inOffset, outOffset, keyOffset, atKey, atRaw, atOld, atDst, atPadded, fit, Nat.add_assoc]
    exact ⟨rfl, rfl⟩
  refine ⟨y, run, ?_, row, memAt⟩
  intro t ht
  exact (run.regs_eq (Code.preserves_of_preservesAllPred
    (P := fun k => 1 ≤ k.val ∧ k.val ≤ 6) (by decide) t ht)).trans (stable t ht)

end Cslib.Circuits.Frontier.ShrinkPacking.NativePreparedRequestLookup
