/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingLeaf
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingSuffix
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectedSlots
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkTransition
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalTransition
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# The guarded program for a public shrinking schedule

Its register banks, program, clock bound and input register words are determined by the
public degrees and cursor. The choice of weighted history is supplied solely by the tape.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock

abbrev interiorSize (p : Params) := Interior.Size p.k p.left p.right
abbrev terminalSize (p : Params) := Terminal.Size p.k p.left p.right
abbrev interiorFlag (p : Params) : Fin (interiorSize p) :=
  (result p.k).castAdd (Interior.Bank p.left p.right + Interior.Bank p.left p.right)
abbrev terminalFlag (p : Params) : Fin (terminalSize p) :=
  (result p.k).castAdd (Terminal.Bank p.left p.right + Terminal.Bank p.left p.right)

def size (i t : Params) : List ℕ → ℕ
  | [] => terminalSize t
  | _ :: js => interiorSize i + size i t js

def flag (i t : Params) : (js : List ℕ) → Fin (size i t js)
  | [] => terminalFlag t
  | _ :: js => (interiorFlag i).castAdd (size i t js)

abbrev zeroSlot (p : Params) : Fin (Registers p.k) :=
  Fin.natAdd (NativeOrdered.Registers p.k + 23 + 53) (NativeDecidingSlots.bank 0)

/-- The slot bank begins with a zero word used to test the prefix verdict. -/
def zero (i t : Params) : (js : List ℕ) → Fin (size i t js)
  | [] => (zeroSlot t).castAdd (Terminal.Bank t.left t.right + Terminal.Bank t.left t.right)
  | _ :: js => ((zeroSlot i).castAdd
      (Interior.Bank i.left i.right + Interior.Bank i.left i.right)).castAdd (size i t js)

def code {i t : Params} (inside : ℕ → ℕ → Code .exact (interiorSize i))
    (finish : ℕ → ℕ → Code .exact (terminalSize t)) (port : ℕ) :
    (js : List ℕ) → ℕ → Code .exact (size i t js)
  | [], j => finish j (2 ^ port)
  | next :: js, j => NativeCheckedChoice.code (inside j next) (interiorFlag i)
      (code inside finish port js next) (zero i t js) (flag i t js)

def args {K : Type} (S : ShrinkGrid K) (i t : Params) (port suffix shapes : ℕ) :
    (js : List ℕ) → ℕ → ℕ → Cursor → Fin (size i t js) → ℕ
  | [], n, j, c => (Terminal.state t.k t.left t.right S c n j (port + suffix) (2 ^ port)
      shapes (fun _ => 0)).regs
  | next :: js, n, j, c =>
    let tail := laneBits port suffix js
    Fin.append (Interior.state i.k i.left i.right S c n j next tail shapes (fun _ => 0)).regs
      (args S i t port suffix shapes js (n * 2 ^ tagBits (2 ^ j)) next
        (advance S c n j next tail))

theorem args_zero {K : Type} (S : ShrinkGrid K) (i t : Params) (port suffix shapes : ℕ)
    (js : List ℕ) (n j : ℕ) (c : Cursor) :
    args S i t port suffix shapes js n j c (zero i t js) = 0 := by
  cases js with
  | nil =>
    simp only [args, zero, Terminal.state, initial, zeroSlot, NativeOrdered.banks,
      Fin.append_left, Fin.append_right]
    rfl
  | cons next js =>
    simp only [args, zero, Interior.state, initial, zeroSlot, NativeOrdered.banks,
      Fin.append_left, Fin.append_right]
    rfl

-- The register banks depend only on the public parameters.
theorem terminal_state {K : Type} (S : ShrinkGrid K) (p : Params) (c : Cursor)
    (n j r out shapes : ℕ) (mem : ℕ → ℕ) : Terminal.state p.k p.left p.right S c n j r out shapes
      mem = ⟨(Terminal.state p.k p.left p.right S c n j r out shapes (fun _ => 0)).regs, mem⟩ := by
  apply Data.ext
  · dsimp only [Terminal.state, NativeOrdered.banks]
    apply congrArg₂ Fin.append
    · rfl
    · apply congrArg₂ Fin.append <;> rfl
  · rfl

-- The bank projections are the same for the two labeled graph programs.
theorem interior_state {K : Type} (S : ShrinkGrid K) (p : Params) (c : Cursor)
    (n j next tail shapes : ℕ) (mem : ℕ → ℕ) :
    Interior.state p.k p.left p.right S c n j next tail shapes mem =
      ⟨(Interior.state p.k p.left p.right S c n j next tail shapes (fun _ => 0)).regs, mem⟩ := by
  apply Data.ext
  · dsimp only [Interior.state, NativeOrdered.banks]
    apply congrArg₂ Fin.append
    · rfl
    · apply congrArg₂ Fin.append <;> rfl
  · rfl

def ticks (i t : Params) (port suffix : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], n, j => Terminal.cost t.admission t.ranking n j (port + suffix) (2 ^ port) true
  | next :: js, n, j =>
    Interior.cost i.admission i.ranking n j next (laneBits port suffix js) true +
      ticks i t port suffix js (n * 2 ^ tagBits (2 ^ j)) next + 3

theorem terminal_cost_le (C H n j r out : ℕ) (b : Bool) :
    Terminal.cost C H n j r out b ≤ Terminal.cost C H n j r out true := by
  cases b <;> simp [Terminal.cost, time]
  omega

theorem interior_cost_le (C H n j next tail : ℕ) (b : Bool) :
    Interior.cost C H n j next tail b ≤ Interior.cost C H n j next tail true := by
  cases b <;> simp [Interior.cost, time]
  omega

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
