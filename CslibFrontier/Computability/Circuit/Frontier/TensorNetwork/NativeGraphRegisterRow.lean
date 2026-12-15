/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePublicFrames
public import CslibFrontier.Computability.WordRAM.RegisterRow
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords
import all CslibFrontier.Computability.WordRAM.RegisterRow
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseColors
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseOffsets
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextShrinkLabels
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Emit the 64 graph registers of a shrinking frame

From the next node and lane counts, the preceding route address and the graph workspace,
one program calculates and writes the exact routing, incidence, coloring, and offset banks.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.GraphRow

open WordRAM Geometry ShrinkVertexStep ForbiddenRows

private def columns : List (Fin 19) :=
  [0, 7, 4, 3, 5, 6, 8, 9, 1, 0, 0, 0, 0, 0] ++
  [0, 7, 3, 6, 9, 10, 1, 0, 0, 0] ++
  [0, 0, 0, 0, 0, 0, 0, 10, 11, 13, 0, 2, 14, 1, 0, 0, 0] ++
  [0, 3, 6, 9, 8, 12, 15, 16, 0, 0, 0, 0, 0, 13, 2, 1, 0, 0, 0, 0, 0, 0, 0]

private abbrev one : Fin 21 := 1
private abbrev nodes : Fin 21 := 2
private abbrev degree : Fin 21 := 3
private abbrev span : Fin 21 := 4
private abbrev graph : Fin 21 := 6
private abbrev darts : Fin 21 := 7
private abbrev shifts : Fin 21 := 8
private abbrev inverse : Fin 21 := 9
private abbrev incoming : Fin 21 := 10
private abbrev colors : Fin 21 := 11
private abbrev offsets : Fin 21 := 12
private abbrev scratch : Fin 21 := 13
private abbrev suffix : Fin 21 := 17
private abbrev fixedBits : Fin 21 := 18

private def setup : Code .exact 21 := ram_exact[
  span ← fixedBits + suffix; span ← one <<< span; darts ← nodes * degree;
  shifts ← graph + darts; inverse ← shifts + darts; incoming ← inverse + darts;
  colors ← incoming + darts; colors ← colors + darts; offsets ← colors + nodes;
  scratch ← offsets + nodes]

def code : Code .exact 21 := .seq setup (RegisterRow.code columns)

@[expose] def initial (n j r rb base dst : ℕ) (mem : ℕ → ℕ) : Data 21 :=
  let d := 2 ^ j
  ⟨![0, 1, n, d, 0, rb, base, 0, 0, 0, 0, 0, 0, 0, d + d, 2 * d + 1 + j, 2 ^ tagBits d,
    r, shrinkBits j 0, dst, 1], mem⟩

/-- The list expected by the actual graph phases, in physical register order. -/
def words (n j r rb base : ℕ) : List ℕ :=
  let bd := n * 2 ^ j
  let G := NativeChildGraph.rawGraph base bd
  let mem := fun _ : ℕ => 0
  List.ofFn (NativeRoutedBase.initial G rb bd (2 ^ shrinkBits j r) (2 ^ j) mem).regs ++
    List.ofFn (NativeNextLabels.initial G n j (G.inverse + bd) mem).regs

theorem words_length (n j r rb base : ℕ) : (words n j r rb base).length = 64 := by
  simp [words]

theorem routeInitial_words {R : ℕ} (x : Data R) (n j r rb base : ℕ) :
    List.ofFn (NativeNextLabels.routeInitial x n j r rb base).regs =
      List.ofFn x.regs ++ words n j r rb base := by
  simp only [NativeNextLabels.routeInitial, NativeOrdered.banks, words,
    List.ofFn_fin_append, List.append_assoc]
  rfl

private def computed (n j r rb base dst : ℕ) (mem : ℕ → ℕ) : Data 21 :=
  let d := 2 ^ j
  let bd := n * d
  let inv := base + bd + bd
  let inc := inv + bd
  let col := inc + 2 * bd
  ⟨![0, 1, n, d, 2 ^ shrinkBits j r, rb, base, bd, base + bd, inv, inc, col, col + n,
    col + n + n, d + d, 2 * d + 1 + j, 2 ^ tagBits d, r, shrinkBits j 0, dst, 1], mem⟩

-- Reduce the fixed register layouts after splitting the incidence, color and offset banks.
private theorem columns_eq (n j r rb base dst : ℕ) (mem : ℕ → ℕ) :
    RegisterRow.words (computed n j r rb base dst mem) columns = words n j r rb base := by
  simp only [words, NativeNextLabels.initial, Fintype.card_sum, Fintype.card_fin,
    List.ofFn_fin_append]
  rfl

-- Compare the complete finite register bank after the ten arithmetic assignments.
theorem exec {w : ℕ} (n j r rb base dst : ℕ) (mem : ℕ → ℕ)
    (addressSpace : Fits w (base + 5 * (n * 2 ^ j) + n + n))
    (lanes : Fits w (2 ^ shrinkBits j r)) (room : Fits w (dst + 64)) :
    ∃ y, ExecWithin w code (initial n j r rb base dst mem) y 139 ∧
      y.mem = ScratchInput.installPrefix mem ((words n j r rb base).getD · 0) dst 64 := by
  let bd := n * 2 ^ j
  let inv := base + bd + bd
  let inc := inv + bd
  let col := inc + 2 * bd
  have size : Fits w (col + n + n) := by
    convert addressSpace using 1
    dsimp [col, inc, inv, bd]
    ring
  have bdFit : Fits w bd := size.of_le (by dsimp [col, inc, inv]; omega)
  have shiftFit : Fits w (base + bd) := size.of_le (by dsimp [col, inc, inv]; omega)
  have invFit : Fits w inv := size.of_le (by dsimp [col, inc]; omega)
  have incFit : Fits w inc := size.of_le (by dsimp [col]; omega)
  have halfFit : Fits w (inc + bd) := size.of_le (by dsimp [col]; omega)
  have colFit : Fits w col := size.of_le (by omega)
  have offFit : Fits w (col + n) := size.of_le (by omega)
  have bits : shrinkBits j 0 + r = shrinkBits j r := by simp [shrinkBits, Nat.add_assoc]
  have expFit := lanes.of_le (Nat.lt_two_pow_self (n := shrinkBits j r)).le
  have powShift : 1 <<< shrinkBits j r = 2 ^ shrinkBits j r := by simp [Nat.shiftLeft_eq]
  have cEq : inc + bd + bd = col := by dsimp [col]; omega
  let x := initial n j r rb base dst mem
  let z := computed n j r rb base dst mem
  have prep : Exec w setup x z 10 := by
    have h1 : x.regs one = 1 := rfl
    have h2 : x.regs nodes = n := rfl
    have h3 : x.regs degree = 2 ^ j := rfl
    have h6 : x.regs graph = base := rfl
    have hr : x.regs suffix = r := rfl
    have hf : x.regs fixedBits = shrinkBits j 0 := rfl
    apply WP.Exact.exec
    wram_exec [setup, h1, h2, h3, h6, hr, hf, bits, expFit, powShift, lanes,
      show n * 2 ^ j = bd from rfl, bdFit, shiftFit,
      show base + bd + bd = inv from rfl, invFit, show inv + bd = inc from rfl, incFit,
      halfFit, cEq, colFit, offFit, size]
    apply Data.ext
    · funext a
      fin_cases a <;> rfl
    · rfl
  obtain ⟨y, write, data, _, _, _⟩ := RegisterRow.exec columns z rfl room
  rw [columns_eq] at data
  exact ⟨y, prep.within.seq write, data⟩

/-- Use zero graph registers at termination and compute the linked graph bank otherwise. -/
def completeCode : Code .exact 21 :=
  .branch (.eq nodes 0) (RegisterRow.code (List.replicate 64 (0 : Fin 19))) code

/-- Complete one actual driver row in place. Its core bank is already stored, and the program
writes the remaining 64 cells while preserving every other address. Passing zero next nodes
selects the final row. -/
theorem complete_exec {K D : Type} [Fintype D] (T : BlockTables K D) (i t : Params)
    (x : FrameLayout) (n nextSuffix start : ℕ) (mem : ℕ → ℕ) {w : ℕ} :
    let j := T.degrees.headD T.port
    let r := laneBits T.port nextSuffix T.degrees.tail
    let rb := (x.work T).arrays.routes.route
    let dst := start + (registers i t T.degrees.tail + 93)
    let actual := if n = 0 then x.lastWords T i t else x.linkWords T i t n nextSuffix
    (InputWords.mk _ (x.words T i t)).At start mem →
    Fits w (dst + 64) →
    (0 < n → Fits w (x.frontier T + 5 * (n * 2 ^ j) + n + n) ∧ Fits w (2 ^ shrinkBits j r)) →
    ∃ y, ExecWithin w completeCode (initial n j r rb (x.frontier T) dst mem) y 141 ∧
      (InputWords.mk (rowSize i t T) actual).At start y.mem ∧
      ∀ a, a < dst ∨ dst + 64 ≤ a → y.mem a = mem a := by
  intro j r rb dst actual core room fits
  let z := initial n j r rb (x.frontier T) dst mem
  let tail := if n = 0 then List.replicate 64 0 else words n j r rb (x.frontier T)
  have len : tail.length = 64 := by simp [tail, apply_ite List.length, words_length]
  have full : List.ofFn actual = List.ofFn (x.words T i t) ++ tail := by
    by_cases last : n = 0
    · simp only [actual, tail, last, ↓reduceIte, FrameLayout.lastWords, List.ofFn_fin_append,
        List.append_assoc]
      rfl
    · simpa only [actual, tail, last, ↓reduceIte, FrameLayout.linkWords, rb, r, j] using
        (routeInitial_words (⟨x.words T i t, fun _ => 0⟩ : Data _) n j r rb (x.frontier T))
  suffices writes : ∃ y, ExecWithin w completeCode z y 141 ∧
      y.mem = ScratchInput.installPrefix mem (tail.getD · 0) dst tail.length by
    obtain ⟨y, run, data⟩ := writes
    refine ⟨y, run, data ▸ InputWords.complete_at _ _ _ _ _ core full, fun a ha => ?_⟩
    rw [data, len]
    exact ScratchInput.installPrefix_outside ha
  have zDst : z.regs (@RegisterRow.dest 19) = dst := rfl
  have zMem : z.mem = mem := rfl
  by_cases last : n = 0
  · have cond : (Cond.eq nodes 0).Holds z := last
    obtain ⟨y, run, data, _, _, _⟩ := RegisterRow.exec
      (List.replicate 64 (0 : Fin 19)) z rfl
      (by simpa only [List.length_replicate, zDst] using room)
    have vals : RegisterRow.words z (List.replicate 64 (0 : Fin 19)) = tail := by
      simp only [RegisterRow.words, List.map_replicate, tail, last, ↓reduceIte]
      rfl
    have bound := ExecWithin.branch_pos (neg := code) cond run
    refine ⟨y, bound.mono (by simp), ?_⟩
    simpa only [vals, List.length_replicate, len, zDst, zMem] using data
  · have cond : ¬(Cond.eq nodes 0).Holds z := last
    obtain ⟨addresses, spanFit⟩ := fits (Nat.pos_of_ne_zero last)
    obtain ⟨y, run, data⟩ := exec n j r rb (x.frontier T) dst mem addresses spanFit room
    refine ⟨y, (ExecWithin.branch_neg cond run).mono (by decide), ?_⟩
    simpa only [tail, last, ↓reduceIte, words_length] using data

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.GraphRow
