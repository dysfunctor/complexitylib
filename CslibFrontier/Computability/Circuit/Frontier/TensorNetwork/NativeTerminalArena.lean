/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingArena
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingBlock
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRegisterHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingArena
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLayout
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLabeledChild
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextShrinkLabels
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingBlock
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Compute the terminal workspace of an entire shrinking block

For fixed tables the contribution of every interior degree can be collected in advance.
The terminal cursor is affine in the initial base, node count and suffix volume.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.TerminalArena

open WordRAM Geometry ShrinkVertexStep ForbiddenRows

structure Plan where
  degree : ℕ
  nodes : ℕ
  volume : ℕ
  perNode : ℕ
  fixed : ℕ

def Plan.base (p : Plan) (n suffix start : ℕ) :=
  start + n * 2 ^ suffix * p.volume + n * p.perNode + p.fixed

/-- Contributions of one interior level, including the next graph and its coloring scratch. -/
def step (j next port : ℕ) (js : List ℕ) : Plan :=
  let d := 2 ^ next
  let nodes := 2 ^ tagBits (2 ^ j)
  let a := ArenaSetup.scales j d
  ⟨next, nodes, 2 ^ shrinkBits next (laneBits port 0 js) * (a.widths + 2 * a.count),
    nodes * (5 * d + 2), 18 + length d⟩

theorem step_base {K : Type} (S : ShrinkGrid K) (c : Cursor) (n j next port suffix : ℕ)
    (js : List ℕ) :
    (advance S c n j next (laneBits port suffix js)).base =
      (step j next port js).base n suffix c.base := by
  let d := 2 ^ next
  let nodes := n * 2 ^ tagBits (2 ^ j)
  let r := shrinkBits next (laneBits port suffix js)
  let a := arena n j r d c.base
  change NativeNextLabels.frontier nodes next
    ((NativeChildGraph.rawGraph (a.routes + a.count) (nodes * d)).inverse + nodes * d) = _
  have bits : r = shrinkBits next (laneBits port 0 js) + suffix := by
    rw [show r = shrinkBits next (laneBits port suffix js) from rfl, laneBits_eq port suffix js]
    simp only [shrinkBits, Nat.add_assoc]
  dsimp only [NativeNextLabels.frontier, NativeNextLabels.scratchBase, NativeNextLabels.labelBase,
    NativeChildGraph.rawGraph, a]
  rw [← ArenaSetup.layout_eq n j r d c.base]
  simp only [ArenaSetup.layout, Plan.base, step, bits, pow_add, nodes, d]
  ring

def compose (a b : Plan) : Plan :=
  ⟨b.degree, a.nodes * b.nodes, a.volume + a.nodes * b.volume,
    a.perNode + a.nodes * b.perNode, a.fixed + b.fixed⟩

def plan (port : ℕ) : List ℕ → ℕ → Plan
  | [], j => ⟨j, 1, 0, 0, 0⟩
  | next :: js, j => compose (step j next port js) (plan port js next)

/-- Collapse the genuine sequence of cursor advances, including every intermediate graph. -/
theorem finalArena_eq {K : Type} (S : ShrinkGrid K) (port suffix : ℕ) (js : List ℕ)
    (n j : ℕ) (c : Cursor) :
    let p := plan port js j
    finalArena S port suffix js n j c =
      arena (n * p.nodes) p.degree (port + suffix) (2 ^ port) (p.base n suffix c.base) := by
  induction js generalizing n j c with
  | nil => simp [plan, finalArena, Plan.base]
  | cons next js ih =>
    simp only [finalArena, ih, step_base, plan, compose]
    congr 1
    · change n * 2 ^ tagBits (2 ^ j) * _ = n * (2 ^ tagBits (2 ^ j) * _)
      exact Nat.mul_assoc ..
    · simp only [Plan.base, step]
      ring

private abbrev one : Fin 27 := 0
private abbrev nodes : Fin 27 := 1
private abbrev suffixReg : Fin 27 := 2
private abbrev address : Fin 27 := 3
private abbrev nodeFactor : Fin 27 := 20
private abbrev volumeFactor : Fin 27 := 21
private abbrev perNode : Fin 27 := 22
private abbrev fixed : Fin 27 := 23
private abbrev portReg : Fin 27 := 24
private abbrev volumePart : Fin 27 := 25
private abbrev nodePart : Fin 27 := 26

private def prepare : Code .exact 27 := ram_exact[
  volumePart ← one <<< suffixReg; volumePart ← nodes * volumePart;
  volumePart ← volumePart * volumeFactor; address ← address + volumePart;
  nodePart ← nodes * perNode; address ← address + nodePart; address ← address + fixed;
  nodes ← nodes * nodeFactor; suffixReg ← portReg + suffixReg]

def code : Code .exact 27 := .seq prepare (ArenaSetup.code.rename (Fin.castAdd 7))

private def params (p : Plan) (port v n : ℕ) : Fin 7 → ℕ :=
  ![p.nodes, p.volume, p.perNode, p.fixed, port, v, n]

def initial (p : Plan) (n port suffix base : ℕ) (mem : ℕ → ℕ) : Data 27 :=
  NativeOrdered.banks (ArenaSetup.initial n p.degree suffix (2 ^ port) base mem)
    (params p port 0 0)

private theorem nodes_pos (port : ℕ) (js : List ℕ) (j : ℕ) : 0 < (plan port js j).nodes := by
  induction js generalizing j with
  | nil => exact Nat.zero_lt_one
  | cons next js ih => exact Nat.mul_pos (Nat.two_pow_pos _) (ih next)

/-- Compute the terminal workspace from the input node count, suffix and base in 25 ticks,
independently of the number of interior shrinking levels. All plan coefficients are fixed
by the block tables. -/
theorem exec {K : Type} (S : ShrinkGrid K) (port suffix : ℕ) (js : List ℕ) (n j : ℕ)
    (c : Cursor) (mem : ℕ → ℕ) {w : ℕ}
    (span : Fits w (2 ^ (port + suffix)))
    (room : Fits w (finalArena S port suffix js n j c).routes) :
    ∃ y, ExecWithin w code (initial (plan port js j) n port suffix c.base mem) y 25 ∧
      ArenaSetup.read (y.comap (Fin.castAdd 7)) = finalArena S port suffix js n j c ∧
      y.mem = mem := by
  let p := plan port js j
  let finalN := n * p.nodes
  let finalBase := p.base n suffix c.base
  let V := n * 2 ^ suffix
  let endV := finalN * 2 ^ (port + suffix)
  let scale := ArenaSetup.scales p.degree (2 ^ port)
  have right := finalArena_eq S port suffix js n j c
  rw [right] at room
  have bound := room
  rw [← ArenaSetup.layout_eq] at bound
  change Fits w (finalBase + endV * scale.widths + 18 + endV * scale.count) at bound
  have widthPos : 0 < scale.widths := by
    dsimp only [scale, ArenaSetup.scales]
    positivity
  have baseFit : Fits w finalBase := bound.of_le (by omega)
  have vFit : Fits w endV := bound.of_le ((Nat.le_mul_of_pos_right endV widthPos).trans (by omega))
  have nGrow : n ≤ finalN := Nat.le_mul_of_pos_right _ (nodes_pos port js j)
  have lanes := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_add_left suffix port)
  have smallSpan := span.of_le lanes
  have smallVol := vFit.of_le (Nat.mul_le_mul nGrow lanes)
  have finalNFit := vFit.of_le (Nat.le_mul_of_pos_right finalN (Nat.two_pow_pos _))
  have bitsFit := span.of_le (Nat.lt_two_pow_self (n := port + suffix)).le
  let vTerm := V * p.volume
  let nTerm := n * p.perNode
  have eq : finalBase = c.base + vTerm + nTerm + p.fixed := rfl
  have volTerm : Fits w vTerm := baseFit.of_le (by omega)
  have addr₁ : Fits w (c.base + vTerm) := baseFit.of_le (by omega)
  have nodeTerm : Fits w nTerm := baseFit.of_le (by omega)
  have addr₂ : Fits w (c.base + vTerm + nTerm) := baseFit.of_le (by omega)
  let x := initial p n port suffix c.base mem
  let extras := params p port vTerm nTerm
  let args := ArenaSetup.initial finalN p.degree (port + suffix) (2 ^ port) finalBase mem
  have start : Exec w prepare x (NativeOrdered.banks args extras) 9 := by
    have h0 : x.regs one = 1 := rfl
    have hn : x.regs nodes = n := rfl
    have hs : x.regs suffixReg = suffix := rfl
    have hb : x.regs address = c.base := rfl
    have h20 : x.regs nodeFactor = p.nodes := rfl
    have h21 : x.regs volumeFactor = p.volume := rfl
    have h22 : x.regs perNode = p.perNode := rfl
    have h23 : x.regs fixed = p.fixed := rfl
    have h24 : x.regs portReg = port := rfl
    apply WP.Exact.exec
    wram_exec [prepare, h0, hn, hs, hb, h20, h21, h22, h23, h24,
      show 1 <<< suffix = 2 ^ suffix by simp [Nat.shiftLeft_eq], smallSpan,
      show n * 2 ^ suffix = V from rfl, smallVol,
      show V * p.volume = vTerm from rfl, volTerm, addr₁,
      show n * p.perNode = nTerm from rfl, nodeTerm, addr₂, eq.symm, baseFit,
      show n * p.nodes = finalN from rfl, finalNFit, bitsFit]
    apply Data.ext
    · funext q
      fin_cases q <;> rfl
    · rfl
  obtain ⟨y, arenaRun, read, same⟩ :=
    ArenaSetup.exec finalN p.degree (port + suffix) (2 ^ port) finalBase mem span vFit room
  have view : (NativeOrdered.banks y extras).comap (Fin.castAdd 7) = y :=
    Data.ext (funext fun a => Fin.append_left _ _ a) rfl
  exact ⟨_, start.within.seq (NativeOrdered.banks_exec arenaRun extras),
    view ▸ read.trans right.symm, same⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.TerminalArena
