/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PublicClock
public import CslibFrontier.Computability.WordRAM.Trace.NativeProbeVerdict
import all CslibFrontier.Computability.WordRAM.Trace.PublicClock
import all CslibFrontier.Computability.WordRAM.Trace.PublicBuses
import all CslibFrontier.Computability.WordRAM.Trace.NativeProbeVerdict

/-!
# Native wire numbers for the public clock's chronological joins and auxiliary rows
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicClock.NativeAux

open Circuits Circuits.Boolean PublicBuses

private theorem project_wire {n m o : ℕ} (c : Circuit signature n m) (f : Fin o → Fin m)
    (i : Fin o) :
    (((Circuit.wiring signature f).comp c).outputs i).toNat = (c.outputs (f i)).toNat := by
  simp only [Circuit.outputs_comp, Circuit.outputs_wiring, Function.comp_apply,
    Program.appendedWire_input]
  exact Wire.toNat_castAdd _ _

private theorem append_left_wire {n m o : ℕ} (l : Circuit signature n m)
    (r : Circuit signature n o) (i : Fin m) :
    ((l.append r).outputs (Fin.castAdd o i)).toNat = (l.outputs i).toNat := by
  simp [Circuit.append]

private theorem append_right_wire_empty {n m o : ℕ} (l : Circuit signature n m)
    (r : Circuit signature n o) (h : l.size = 0) (i : Fin o) :
    ((l.append r).outputs (Fin.natAdd m i)).toNat = (r.outputs i).toNat := by
  simp only [Circuit.append, Fin.append_right, Function.comp_apply]
  cases hOut : r.outputs i with
  | input j => rfl
  | gate j => simp [Program.appendedWire, Wire.toNat, h]

private theorem join_wire_left {n t a b : ℕ} (l : Circuit signature n (t * a))
    (r : Circuit signature n (t * b)) (j : Fin t) (k : Fin a) :
    ((join l r).outputs (finProdFinEquiv (j, Fin.castAdd b k))).toNat =
      (l.outputs (finProdFinEquiv (j, k))).toNat := by
  unfold join
  rw [project_wire, rowPins, Equiv.symm_apply_apply, Fin.addCases_left, append_left_wire]

private theorem join_wire_right {n t a b : ℕ} (l : Circuit signature n (t * a))
    (r : Circuit signature n (t * b)) (hl : l.size = 0) (j : Fin t) (k : Fin b) :
    ((join l r).outputs (finProdFinEquiv (j, Fin.natAdd a k))).toNat =
      (r.outputs (finProdFinEquiv (j, k))).toNat := by
  unfold join
  rw [project_wire, rowPins, Equiv.symm_apply_apply, Fin.addCases_right,
    append_right_wire_empty _ _ hl]

/-- Each prior/next pair comes from one contiguous block in the guessed state tape. -/
def wire (D S t i : ℕ) : ℕ :=
  let width := D + (D + S)
  let row := i / width
  let column := i % width
  if column < 2 * D then row * D + column
  else (D + t * D) + row * S + (column - 2 * D)

private theorem prior_wire (D S t : ℕ) (i : Fin (t * D)) :
    ((((Circuit.wiring signature (Fin.castAdd (t * S))).comp (shiftRows D S t)).outputs i)).toNat =
      i.val := by
  rw [project_wire]
  unfold shiftRows
  rw [append_left_wire, project_wire]
  rfl

private theorem next_wire (D S t : ℕ) (i : Fin (t * D)) :
    ((((Circuit.wiring signature (Fin.natAdd D)).comp
      (Circuit.wiring signature (Fin.castAdd (t * S)))).outputs i)).toNat = D + i.val := by
  rw [project_wire]
  rfl

/-- The flat address formula gives the actual wire of every auxiliary clock pin. -/
theorem wire_eq (D S t : ℕ) (i : Fin (t * (D + (D + S)))) :
    ((rowAux D S t).outputs i).toNat = wire D S t i.val := by
  obtain ⟨⟨q, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  let width := D + (D + S)
  have hk : k.val < width := k.isLt
  have hw : 0 < width := by omega
  have hDiv : (finProdFinEquiv (q, k)).val / (D + (D + S)) = q.val := by
    simp only [finProdFinEquiv_apply_val]
    rw [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hk, Nat.zero_add]
  have hMod : (finProdFinEquiv (q, k)).val % (D + (D + S)) = k.val := by
    rw [finProdFinEquiv_apply_val, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt k.isLt
  dsimp only [wire]
  rw [hDiv, hMod]
  let prior := (Circuit.wiring signature (Fin.castAdd (t * S))).comp (shiftRows D S t)
  let next : Circuit signature (clockWidth D S t) (t * D) :=
    (Circuit.wiring signature (Fin.natAdd D)).comp (Circuit.wiring signature (Fin.castAdd (t * S)))
  let slots : Circuit signature (clockWidth D S t) (t * S) :=
    Circuit.wiring signature (Fin.natAdd (D + t * D))
  have hPrior : prior.size = 0 := by simp [prior, size_shiftRows]
  have hNext : next.size = 0 := by simp [next]
  change ((join prior (join next slots)).outputs (finProdFinEquiv (q, k))).toNat = _
  refine Fin.addCases (fun j => ?_) (Fin.addCases (fun j => ?_) (fun j => ?_)) k
  · rw [join_wire_left, prior_wire, Fin.val_castAdd, finProdFinEquiv_apply_val]
    have h := j.isLt
    rw [ite_eq_left (by omega), Nat.mul_comm D]
    dsimp only
    omega
  · rw [join_wire_right _ _ hPrior, join_wire_left, next_wire, Fin.val_natAdd, Fin.val_castAdd,
      finProdFinEquiv_apply_val]
    have h := j.isLt
    rw [ite_eq_left (by omega), Nat.mul_comm D]
    dsimp only
    omega
  · rw [join_wire_right _ _ hPrior, join_wire_right _ _ hNext, Fin.val_natAdd, Fin.val_natAdd]
    have h : ¬ D + (D + j.val) < 2 * D := by omega
    rw [ite_eq_right h]
    change D + t * D + (finProdFinEquiv (q, j)).val = _
    rw [finProdFinEquiv_apply_val, Nat.mul_comm S]
    dsimp only
    omega

private abbrev pin : Fin 9 := 0
private abbrev width : Fin 9 := 1
private abbrev rowWidth : Fin 9 := 2
private abbrev slotWidth : Fin 9 := 3
private abbrev threshold : Fin 9 := 4
private abbrev slotBase : Fin 9 := 5
private abbrev row : Fin 9 := 6
private abbrev column : Fin 9 := 7

/-- The result register contains the actual normalized source wire. -/
abbrev output : Fin 9 := 8

private def arith (op : BinOp) (dst a b : Fin 9) : Code .exact 9 := .op (.exactBin op dst a b)

/-- Query one auxiliary wire with two divisions and one affine row update. -/
def code : Code .exact 9 :=
  .seq (arith .div row pin width) <|
  .seq (arith .mod column pin width) <|
  .branch (.lt column threshold)
    (.seq (arith .mul output row rowWidth) (arith .add output output column))
    (.seq (arith .sub column column threshold) <|
      .seq (arith .mul output row slotWidth) <|
      .seq (arith .add output slotBase output) (arith .add output output column))

/-- The query takes only the chronological dimensions and one output ordinal. -/
def initial (D S t i : ℕ) (mem : ℕ → ℕ) : Data 9 :=
  ⟨![i, D + (D + S), D, S, 2 * D, D + t * D, 0, 0, 0], mem⟩

/-- One query takes at most eight instructions and leaves memory unchanged. -/
theorem code_exec (W D S t : ℕ) (i : Fin (t * (D + (D + S)))) (mem : ℕ → ℕ)
    (hFit : Fits W (clockWidth D S t)) :
    ∃ y, ExecWithin W code (initial D S t i.val mem) y 8 ∧
      y.mem = mem ∧ y.regs output = ((rowAux D S t).outputs i).toNat := by
  let x := initial D S t i.val mem
  let B := D + (D + S)
  let r := i.val / B
  let c := i.val % B
  have hi := i.isLt
  change i.val < t * B at hi
  have hB : 0 < B := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hi
  have hR : r < t := (Nat.div_lt_iff_lt_mul hB).mpr hi
  have hC : c < B := Nat.mod_lt _ hB
  have hDMul : (r + 1) * D ≤ t * D := Nat.mul_le_mul_right _ hR
  have hSMul : (r + 1) * S ≤ t * S := Nat.mul_le_mul_right _ hR
  rw [Nat.add_mul, Nat.one_mul] at hDMul hSMul
  have hFields : x.regs pin = i.val ∧ x.regs width = B ∧ x.regs rowWidth = D ∧
      x.regs slotWidth = S ∧ x.regs threshold = 2 * D ∧ x.regs slotBase = D + t * D ∧
      x.mem = mem := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hI, hW, hD, hS, hT, hSlot, hMem⟩ := hFields
  have hd : i.val / B = r := rfl
  have hm : i.val % B = c := rfl
  have hCap : Fits W (D + t * D + t * S) := hFit
  have hTSum : t ≤ t * (D + S) := by
    have hS : 1 ≤ D + S := by dsimp only [B] at hB; omega
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left t hS
  rw [Nat.mul_add] at hTSum
  have hRFit : Fits W r := hCap.of_le (by omega)
  have hRhs : wire D S t i.val =
      if c < 2 * D then r * D + c else D + t * D + r * S + (c - 2 * D) := rfl
  suffices h : WP.Exact W code x fun y steps =>
      steps ≤ 8 ∧ y.mem = mem ∧ y.regs output = wire D S t i.val by
    obtain ⟨y, steps, hy, ht, he, ho⟩ := h
    exact ⟨y, ⟨steps, ht, hy⟩, he, ho.trans (wire_eq D S t i).symm⟩
  wram_exec (disch := first | assumption | omega | (apply hCap.of_le; omega) | fits)
    [code, arith, hI, hW, hD, hS, hT, hSlot, hMem, hd, hm]
  all_goals wram_simp (disch := omega) [hMem, hRhs]
  all_goals
    first | omega | (split_ifs; rfl)

end Cslib.WordRAM.RegisterTrace.Compiler.PublicClock.NativeAux
