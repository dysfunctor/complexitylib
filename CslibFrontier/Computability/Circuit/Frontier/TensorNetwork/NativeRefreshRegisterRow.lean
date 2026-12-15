/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePublicFrames
public import CslibFrontier.Computability.WordRAM.RegisterRow
import all CslibFrontier.Computability.WordRAM.RegisterRow
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTableHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShapeHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedRefreshHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedRefreshPayload
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTables
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShape
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Emit the refresh registers of a shrinking frame

The two old array addresses, raw input address, node count and suffix determine all 93
refresh registers at fixed block tables. The program computes the workspace addresses
and writes each register at the position used by the actual refresh programs.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RefreshRow

open WordRAM RefreshNumbering

private def columns : List (Fin 27) :=
  [18, 0, 1, 19, 0, 1] ++
  (([20, 21, 0, 1] ++
    [0, 16, 7, 8, 20, 3, 5, 1, 0, 0, 0, 0, 0, 0, 0] ++
    [0, 15, 20, 21, 13, 1, 0, 0]) ++
  (([0, 15, 21, 22, 14, 1, 0, 0] ++ [9, 23, 26, 0, 0, 0, 0]) ++
  ([0, 17, 5, 3, 6, 7, 18, 22, 23, 24, 10, 11, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++
    [0, 17, 5, 3, 6, 8, 19, 25, 10, 1, 12, 0, 0, 0, 0, 0, 0])))

private abbrev one : Fin 29 := 1
private abbrev nodes : Fin 29 := 2
private abbrev ports : Fin 29 := 3
private abbrev suffix : Fin 29 := 4
private abbrev span : Fin 29 := 5
private abbrev oldRoute : Fin 29 := 8
private abbrev indexStride : Fin 29 := 11
private abbrev portWords : Fin 29 := 12
private abbrev regions : Fin 29 := 15
private abbrev sourceArcs : Fin 29 := 16
private abbrev resultArcs : Fin 29 := 17
private abbrev widthTable : Fin 29 := 18
private abbrev routeTable : Fin 29 := 19
private abbrev maxima : Fin 29 := 20
private abbrev copies : Fin 29 := 21
private abbrev header : Fin 29 := 22
private abbrev payload : Fin 29 := 23
private abbrev width : Fin 29 := 24
private abbrev route : Fin 29 := 25
private abbrev indices : Fin 29 := 26

private def setup : Code .exact 29 := ram_exact[
  span ← one <<< suffix; regions ← nodes * span; sourceArcs ← regions * ports;
  sourceArcs ← sourceArcs * ports; resultArcs ← regions * portWords;
  widthTable ← oldRoute + sourceArcs; routeTable ← widthTable + portWords;
  maxima ← routeTable + portWords; copies ← maxima + regions; header ← copies + regions;
  payload ← header + regions; payload ← payload + regions; indices ← regions * indexStride;
  width ← payload + indices; route ← width + resultArcs]

def code : Code .exact 29 := .seq setup (RegisterRow.code columns)

@[expose] def initial (a : Arena) (n p r d edges B s external raw dst : ℕ)
    (mem : ℕ → ℕ) : Data 29 :=
  let out := 2 ^ p
  ⟨![0, 1, n, out, r, 0, d, a.widths, a.routes, raw, external, out * edges, out * d, s * B,
    s, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, dst, 1], mem⟩

private def computed (a : Arena) (n p r d edges B s external raw dst : ℕ)
    (mem : ℕ → ℕ) : Data 29 :=
  let out := 2 ^ p
  let w := workspace a n p r d edges raw
  ⟨![0, 1, n, out, r, 2 ^ r, d, a.widths, a.routes, raw, external, out * edges, out * d, s * B,
    s, n * 2 ^ r, n * out * 2 ^ (p + r), n * out * d * 2 ^ r, w.arrays.widths.template,
    w.arrays.routes.template, w.maxima, w.inputs.copies, w.arrays.widths.header,
    w.arrays.widths.payload, w.arrays.widths.width, w.arrays.routes.route,
    n * 2 ^ r * (out * edges), dst, 1], mem⟩

-- The eight constituent banks have fixed lengths totaling 93 registers.
private theorem columns_eq (a : Arena) (n p r d edges B s external raw dst : ℕ) (mem : ℕ → ℕ) :
    let w := workspace a n p r d edges raw
    RegisterRow.words (computed a n p r d edges B s external raw dst mem) columns =
      List.ofFn (NativePortTables.handoffInitial w.arrays w.maxima w.inputs n p r d edges B s
        external (fun _ => 0)).regs := by
  simp only [RegisterRow.words, columns, List.map_append,
    NativePortTables.handoffInitial, NativeShape.handoffInitial,
    NativeIndexedPayload.handoffInitial, NativeOrdered.banks, List.ofFn_fin_append]
  apply congrArg₂ List.append
  · rfl
  apply congrArg₂ List.append
  · rfl
  apply congrArg₂ List.append <;> rfl

/-- Live routing address, arc count and next row destination after the stores. -/
structure Pointers (y : Data 29) (rb arcs dst : ℕ) : Prop where
  route : y.regs 25 = rb
  count : y.regs 17 = arcs
  dest : y.regs 27 = dst

-- Reduce the exact register values of the fixed workspace calculation.
theorem exec (a : Arena) (n p r d edges B s external raw dst : ℕ) (mem : ℕ → ℕ) {w : ℕ}
    (lanes : Fits w (2 ^ r)) (space : Fits w (workspace a n p r d edges raw).arrays.routes.route)
    (room : Fits w (dst + 93)) :
    let off := workspace a n p r d edges raw
    let row := (NativePortTables.handoffInitial off.arrays off.maxima off.inputs n p r d edges B s
      external (fun _ => 0)).regs
    ∃ y, ExecWithin w code (initial a n p r d edges B s external raw dst mem) y 202 ∧
      y.mem = ScratchInput.installPrefix mem ((List.ofFn row).getD · 0) dst 93 ∧
      Pointers y off.arrays.routes.route (n * 2 ^ p * d * 2 ^ r) (dst + 93) := by
  intro off row
  let out := 2 ^ p
  let reg := n * 2 ^ r
  let old := n * out * 2 ^ (p + r)
  let arcs := n * out * d * 2 ^ r
  let count := reg * (out * edges)
  let wt := a.routes + old
  let rt := wt + out * d
  let m := rt + out * d
  let cp := m + reg
  let hdr := cp + reg
  let pay := hdr + 2 * reg
  let widths := pay + count
  change Fits w (widths + arcs) at space
  have widthsFit := space.of_le (Nat.le_add_right widths arcs)
  have payFit := widthsFit.of_le (Nat.le_add_right pay count)
  have cntFit := widthsFit.of_le (Nat.le_add_left count pay)
  have halfPay := payFit.of_le (show hdr + reg ≤ pay by dsimp [pay]; omega)
  have hdrFit := halfPay.of_le (Nat.le_add_right ..)
  have cpFit := hdrFit.of_le (Nat.le_add_right cp reg)
  have mFit := cpFit.of_le (Nat.le_add_right m reg)
  have rtFit := mFit.of_le (Nat.le_add_right rt (out * d))
  have wtFit := rtFit.of_le (Nat.le_add_right wt (out * d))
  have regFit := cpFit.of_le (Nat.le_add_left reg m)
  have oldFit := wtFit.of_le (Nat.le_add_left old a.routes)
  have arcFit := space.of_le (Nat.le_add_left arcs widths)
  have oldEq : reg * out * out = old := by dsimp [reg, out, old]; rw [pow_add]; ring
  have partFit := oldFit.of_le (oldEq ▸ Nat.le_mul_of_pos_right (reg * out) (Nat.two_pow_pos p))
  have arcEq : reg * (out * d) = arcs := by dsimp [reg, arcs]; ring
  have payEq : hdr + reg + reg = pay := by dsimp [pay]; omega
  let x := initial a n p r d edges B s external raw dst mem
  let z := computed a n p r d edges B s external raw dst mem
  have prep : Exec w setup x z 15 := by
    have h1 : x.regs one = 1 := rfl
    have h2 : x.regs nodes = n := rfl
    have h3 : x.regs ports = out := rfl
    have hr : x.regs suffix = r := rfl
    have ho : x.regs oldRoute = a.routes := rfl
    have hi : x.regs indexStride = out * edges := rfl
    have hp : x.regs portWords = out * d := rfl
    have powEq : 1 <<< r = 2 ^ r := by simp [Nat.shiftLeft_eq]
    apply WP.Exact.exec
    wram_exec [setup, h1, h2, h3, hr, ho, hi, hp, powEq, lanes,
      show n * 2 ^ r = reg from rfl, regFit, partFit, oldEq, oldFit, arcEq, arcFit,
      show a.routes + old = wt from rfl, wtFit, show wt + out * d = rt from rfl, rtFit,
      show rt + out * d = m from rfl, mFit, show m + reg = cp from rfl, cpFit,
      show cp + reg = hdr from rfl, hdrFit, halfPay, payEq, payFit,
      show reg * (out * edges) = count from rfl, cntFit, show pay + count = widths from rfl,
      widthsFit, space]
    apply Data.ext
    · dsimp only [Data.set, z, computed, x, initial]
      funext i
      fin_cases i <;> rfl
    · rfl
  obtain ⟨y, write, data, saved, ptr, _⟩ := RegisterRow.exec columns z rfl room
  rw [columns_eq] at data
  exact ⟨y, prep.within.seq write, data, saved 25, saved 17, ptr⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RefreshRow
