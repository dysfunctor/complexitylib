/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryForbiddenRows
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseColors
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeKeyRows
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native incidence rows from the exact directed base arrays

For each dart in base-major order, write its outgoing and incoming neighbors
in the two consecutive words of the incidence table. The incoming neighbor
is the base of the source ordinal read from the inverse array.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeIncidences

open WordRAM

private def signedSlot (d : ℕ) : Fin d ⊕ Fin d ≃ Fin d × Fin 2 where
  toFun
    | .inl i => (i, 0)
    | .inr i => (i, 1)
  invFun a := if a.2 = 0 then .inl a.1 else .inr a.1
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by rintro ⟨i, h⟩; fin_cases h <;> rfl

/-- The neighbor bank interleaves outgoing and incoming directions for each local slot. -/
def slotNumber (d : ℕ) : Fin d ⊕ Fin d ≃ Fin (Fintype.card (Fin d ⊕ Fin d)) :=
  ((signedSlot d).trans finProdFinEquiv).trans (finCongr (by simp [Nat.mul_two]))

/-- The physical width of the combined incidence row. -/
theorem degree_eq (d : ℕ) : Fintype.card (Fin d ⊕ Fin d) = 2 * d := by
  simp [Nat.two_mul]

private theorem outIndex {d : ℕ} (i : Fin d) :
    (slotNumber d (.inl i)).val = 2 * i.val := by
  change 0 + 2 * i.val = _
  rw [Nat.zero_add]

private theorem inIndex {d : ℕ} (i : Fin d) :
    (slotNumber d (.inr i)).val = 2 * i.val + 1 := by
  change 1 + 2 * i.val = _
  rw [Nat.add_comm]

private abbrev cursor : Fin 10 := 0
private abbrev stop : Fin 10 := 1
private abbrev degree : Fin 10 := 2
private abbrev targets : Fin 10 := 3
private abbrev inverse : Fin 10 := 4
private abbrev table : Fin 10 := 5
private abbrev one : Fin 10 := 6
private abbrev ptr : Fin 10 := 7
private abbrev outWord : Fin 10 := 8
private abbrev inWord : Fin 10 := 9

private def visit : Code .exact 10 := ram_exact[
  ptr ← targets + cursor; outWord ← *ptr; ptr ← inverse + cursor; inWord ← *ptr;
  inWord ← inWord / degree; ptr ← cursor + cursor; ptr ← table + ptr; *ptr ← outWord;
  ptr ← ptr + one; *ptr ← inWord; cursor ← cursor + one]

/-- Fixed scan of outgoing and incoming base-neighbor words. -/
def code : Code .exact 10 := .loop (.lt cursor stop) visit

/-- The graph addresses, number of base darts, degree and output frontier. -/
@[expose] def initial (T : Arrays) (n d base : ℕ) (mem : ℕ → ℕ) : Data 10 :=
  ⟨![0, n * d, d, T.targets, T.inverse, base, 1, 0, 0, 0], mem⟩

variable {n j r w : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)} {T : Arrays}

private theorem index {d : ℕ} (v : Fin n) (i : Fin d) :
    (finProdFinEquiv (v, i)).val = v.val * d + i.val := by
  change i.val + d * v.val = _
  ac_rfl

/-- Build the physical neighbor rows without changing any source cells. -/
theorem exec (base : ℕ) (colors : NativeBaseColors.Arrays) (atBase : colors.arcs = base)
    (mem : ℕ → ℕ) (graph : Graph A T mem)
    (targetsEnd : T.targets + n * 2 ^ j ≤ base) (inverseEnd : T.inverse + n * 2 ^ j ≤ base)
    (room : Fits w (base + 2 * (n * 2 ^ j))) :
    ∃ y, ExecWithin w code (initial T n (2 ^ j) base mem) y (13 * (n * 2 ^ j) + 2) ∧
      NativeBaseColors.Holds (incidences A.base) (slotNumber (2 ^ j)).symm colors y.mem ∧
      ∀ l, l < base ∨ base + 2 * (n * 2 ^ j) ≤ l → y.mem l = mem l := by
  let d := 2 ^ j
  let count := n * d
  change T.targets + count ≤ base at targetsEnd
  change T.inverse + count ≤ base at inverseEnd
  change Fits w (base + 2 * count) at room
  let x := initial T n d base mem
  let old := (finProdFinEquiv (m := n) (n := d)).symm
  let target (i : Fin count) := (A.base (old i)).fst.val
  let source (i : Fin count) := (A.base.symm (old i)).fst.val
  let fixed (z : Data 10) := ∀ k : Fin 10, 1 ≤ k.val ∧ k.val ≤ 6 → z.regs k = x.regs k
  have advance (z : Data 10) (i : Fin count) (current : z.regs cursor = i.val)
      (cfg : fixed z) (frame : ∀ a < base, z.mem a = mem a) :
      ∃ y, ExecWithin w visit z y 11 ∧ y.regs cursor = i.val + 1 ∧ fixed y ∧
        y.mem = Function.update (Function.update z.mem (base + 2 * i.val) (target i))
          (base + 2 * i.val + 1) (source i) := by
    have atD : z.regs degree = d := cfg degree (by decide)
    have atT : z.regs targets = T.targets := cfg targets (by decide)
    have atI : z.regs inverse = T.inverse := cfg inverse (by decide)
    have atBase : z.regs table = base := cfg table (by decide)
    have atOne : z.regs one = 1 := cfg one (by decide)
    let p := old i
    let incoming := A.base.symm p
    let word := incoming.fst.val * d + incoming.snd.val
    have iEq : i.val = p.fst.val * d + p.snd.val :=
      (congrArg Fin.val (finProdFinEquiv.apply_symm_apply i).symm).trans (index p.fst p.snd)
    have wordEq : word / d = source i := by
      change (incoming.fst.val * d + incoming.snd.val) / d = incoming.fst.val
      rw [Nat.mul_comm incoming.fst.val, Nat.mul_add_div (Nat.two_pow_pos _),
        Nat.div_eq_of_lt incoming.snd.isLt, Nat.add_zero]
    have indexLt := i.isLt
    have readT : z.mem (T.targets + i.val) = target i := by
      rw [frame (T.targets + i.val) (by omega), iEq]
      exact graph.target p.fst p.snd
    have readI : z.mem (T.inverse + i.val) = word := by
      rw [frame (T.inverse + i.val) (by omega), iEq]
      exact graph.inverse p.fst p.snd
    have fitT : Fits w (T.targets + i.val) := room.of_le (by omega)
    have fitI : Fits w (T.inverse + i.val) := room.of_le (by omega)
    have fitWord : Fits w (word / d) := by
      rw [wordEq]
      apply room.of_le
      change incoming.fst.val ≤ _
      have below := incoming.fst.isLt
      have nLe : n ≤ count := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)
      omega
    have fitDouble : Fits w (i.val + i.val) := room.of_le (by omega)
    have fitOut : Fits w (base + (i.val + i.val)) := room.of_le (by omega)
    have fitIn : Fits w (base + (i.val + i.val) + 1) := room.of_le (by omega)
    have fitNext : Fits w (i.val + 1) := room.of_le (by omega)
    let written := Function.update (Function.update z.mem (base + 2 * i.val) (target i))
      (base + 2 * i.val + 1) (source i)
    obtain ⟨y, run, yIdx, ym⟩ : ∃ y, ExecWithin w visit z y 11 ∧
        y.regs cursor = i.val + 1 ∧ y.mem = written := by
      wram_exec [visit, current, atD, atT, atI, atBase, atOne, readT, readI, fitT, fitI,
        fitWord, wordEq, Nat.ne_of_gt (Nat.two_pow_pos j), fitDouble, fitOut, fitIn, fitNext]
      exact ⟨rfl, by simp only [written, Nat.two_mul]; rfl⟩
    refine ⟨y, run, yIdx, ?_, ym⟩
    intro k hk
    exact (run.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun k => 1 ≤ k.val ∧ k.val ≤ 6) (by decide) k hk)).trans (cfg k hk)
  obtain ⟨y, run, _, data, frame⟩ := PlacementTable.scanPairs (base := base)
    cursor stop visit target source fixed x rfl (fun _ _ => rfl)
    (fun _ cfg => cfg stop (by decide)) advance
  refine ⟨y, run, ?_, frame⟩
  unfold NativeBaseColors.Holds
  intro v h
  obtain ⟨i, rfl⟩ := (slotNumber d).surjective h
  rw [Equiv.symm_apply_apply, atBase]
  cases i with
  | inl i =>
    rw [outIndex, degree_eq, show base + v.val * (2 * d) + 2 * i.val =
      base + 2 * (finProdFinEquiv (v, i)).val by rw [index]; ring]
    have value := (data (finProdFinEquiv (v, i))).1
    simpa only [target, old, Equiv.symm_apply_apply, RotationMap.neighbor, incidences]
      using value
  | inr i =>
    rw [inIndex, degree_eq, show base + v.val * (2 * d) + (2 * i.val + 1) =
      base + 2 * (finProdFinEquiv (v, i)).val + 1 by rw [index]; ring]
    have value := (data (finProdFinEquiv (v, i))).2
    simpa only [source, old, Equiv.symm_apply_apply, RotationMap.neighbor, incidences]
      using value

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeIncidences
