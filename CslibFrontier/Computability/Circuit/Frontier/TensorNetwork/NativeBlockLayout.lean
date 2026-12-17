/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkGuessTape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkTransition
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalTransition
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectedSlots
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePieceAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePlacementOwner
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseColors
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseOffsets

/-!
# Public allocation and clocks along a shrinking block

The degree schedule determines every slot region, width tape and graph address.
Only the contents of the evolving graph and the guessed words vary with the history.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep ForbiddenRows

/-- Physical inputs passed between successive shrinking levels. -/
structure Cursor where
  graph : Tables
  base : ℕ
  widths : ℕ
  guesses : ℕ
  widthBound : ℕ

/-- Start of the departure numbers written by the first child dart pass. -/
def Arena.departureBase (a : Arena) (n j r : ℕ) : ℕ :=
  NativeChildDartTable.dartBase a.rankBase (n * 2 ^ tagBits (2 ^ j) * 2 ^ r) a.count

theorem departure_before_widths (n j r out base : ℕ) :
    let a := arena n j r out base
    a.departureBase n j r + a.count ≤ a.widths := by
  dsimp only [Arena.departureBase, arena, NativeChildDartTable.dartBase,
    NativeChildRankProducer.rankBase]
  omega

/-- The child's labeled graph occupies the arena after both numbered tapes. -/
def advance {K : Type} (S : ShrinkGrid K) (c : Cursor) (n j next tail : ℕ) : Cursor :=
  let nodes := n * 2 ^ tagBits (2 ^ j)
  let d := 2 ^ next
  let a := arena n j (shrinkBits next tail) d c.base
  let graph := NativeChildGraph.rawGraph (a.routes + a.count) (nodes * d)
  let labels := graph.inverse + nodes * d
  ⟨(NativeNextLabels.output graph nodes next labels).toTables,
    NativeNextLabels.frontier nodes next labels, a.widths, c.guesses + a.motifs * 8,
    (c.widthBound + 1) * S.fieldFactor⟩

/-- Machine sizes and uniform constants obtained from one native level builder. -/
structure Params where
  k : ℕ
  left : ℕ
  right : ℕ
  admission : ℕ
  ranking : ℕ

abbrev Interior (p : Params) := NativeShrinkTransition.Prefix p.k +
  (NativeShrinkTransition.Suffix p.left p.right + NativeShrinkTransition.Suffix p.left p.right)
abbrev Terminal (p : Params) := NativeTerminalTransition.Registers p.k p.left p.right

/-- Public register bank before dispatch on the computed shrinking layout. -/
def prefixState {K : Type} (S : ShrinkGrid K) (p : Params) (c : Cursor)
    (n j r out shapes : ℕ) (mem : ℕ → ℕ) : Data (NativeSelectedSlots.Registers p.k) :=
  let a := arena n j r out c.base
  let L : NativePayloadLevel.Tables := ⟨a.desc, c.guesses, shapes, a.desc + a.motifs * 4⟩
  let prep := NativeOrdered.banks (NativePieceTable.initial p.k c.graph n j r c.base c.widths mem)
    (NativeGraphAdmission.regs S a.motifs L)
  let args : Fin 10 → ℕ := ![L.widths, a.motifs, 0, 0, 0, 0, 0, 0, 0, 0]
  NativeSelectedSlots.initial (NativeOrdered.banks (R := NativeOrdered.Registers p.k + 23 + 53)
    (S := 10) prep args) n j r out L.widths
    (L.widths + a.motifs * 8) a.slots

/-- Both layout banks for a level followed by another shrink. -/
def interiorState {K : Type} (S : ShrinkGrid K) (p : Params) (c : Cursor)
    (n j next tail shapes : ℕ) (mem : ℕ → ℕ) : Data (Interior p) :=
  let r := shrinkBits next tail
  let out := 2 ^ next
  let a := arena n j r out c.base
  let branch := fun b => (NativeShrinkTransition.childInitial p.left p.right n j next tail
    a.slots a.desc a.rankBase c.graph b mem).regs
  NativeOrdered.banks (prefixState S p c n j r out shapes mem)
    (Fin.append (branch false) (branch true))

/-- Both layout banks for the last level before a refresh. -/
def terminalState {K : Type} (S : ShrinkGrid K) (p : Params) (c : Cursor)
    (n j r out shapes : ℕ) (mem : ℕ → ℕ) : Data (Terminal p) :=
  let a := arena n j r out c.base
  let branch := fun b => (NativeTerminalTransition.childInitial p.left p.right n j r out
    a.slots a.desc a.rankBase c.graph b mem).regs
  NativeOrdered.banks (prefixState S p c n j r out shapes mem)
    (Fin.append (branch false) (branch true))

-- Reduce the nested register bank projections of the physical graph and placement passes.
theorem interior_with_memory {K : Type} (S : ShrinkGrid K) (p : Params) (c : Cursor)
    (n j next tail shapes : ℕ) (mem : ℕ → ℕ) :
    interiorState S p c n j next tail shapes mem =
      ⟨(interiorState S p c n j next tail shapes (fun _ => 0)).regs, mem⟩ := by
  apply Data.ext
  · dsimp only [interiorState, NativeOrdered.banks]
    apply congrArg₂ Fin.append
    · rfl
    · apply congrArg₂ Fin.append <;> rfl
  · rfl

-- Reduce the nested register bank projections of the physical graph and placement passes.
theorem terminal_with_memory {K : Type} (S : ShrinkGrid K) (p : Params) (c : Cursor)
    (n j r out shapes : ℕ) (mem : ℕ → ℕ) :
    terminalState S p c n j r out shapes mem =
      ⟨(terminalState S p c n j r out shapes (fun _ => 0)).regs, mem⟩ := by
  apply Data.ext
  · dsimp only [terminalState, NativeOrdered.banks]
    apply congrArg₂ Fin.append
    · rfl
    · apply congrArg₂ Fin.append <;> rfl
  · rfl

/-- Exact admission and two-rank budget common to the two kinds of level. -/
def levelTime (p : Params) (n j r out : ℕ) (suffixCost : ℕ) : ℕ :=
  let src := arcCount n j r
  let bundles := bundleCount n j r
  let q := quarter (2 ^ j)
  let m := bundles * (3 * q)
  let nodes := n * 2 ^ tagBits (2 ^ j)
  let v := nodes * 2 ^ r
  let arcs := nodes * out * 2 ^ r
  (p.admission * (src + bundles + 1) + (59 * src + 2) + ((13 * bundleStride j + 24) * src + 5) +
    (bundles * (8 * q + 25 * (3 * q) + 17) + 8) + (225 * m + 7) + 51 * m + 106 * arcs + 65) +
    (p.ranking * (arcs + v + 1) + 2 * ((7 * out + 78) * arcs) + 20 * arcs + suffixCost)

def interiorTime (p : Params) (n j next tail : ℕ) : ℕ :=
  let nodes := n * 2 ^ tagBits (2 ^ j)
  levelTime p n j (shrinkBits next tail) (2 ^ next)
    (15 * (nodes * 2 ^ next) + 18 + NativeNextLabels.time nodes next + 2)

def terminalTime (p : Params) (n j r out : ℕ) : ℕ := levelTime p n j r out (16 + 2)

/-- All arithmetic performed at this level fits in the selected machine word. -/
def Arithmetic {K : Type} (S : ShrinkGrid K) (w n j r out R base : ℕ) : Prop :=
  let q := quarter (2 ^ j)
  let a := arena n j r out base
  let W := (R + 1) * S.fieldFactor
  let D := 4 * R ^ 2
  Fits w (q * R) ∧ Fits w (2 ^ shrinkBits j r) ∧ Fits w (4 * (3 * q)) ∧
    Fits w (NativePairedDarts.wordEnvelope n j r out a.rankBase) ∧
    Fits w W ∧ Fits w D ∧
    Fits w (31 * S.rate.den * (82 * W ^ 2) + 80 * (-S.rate.num).toNat * D) ∧
    Fits w (80 * S.rate.num.toNat * D + 80 * S.rate.den * S.allowance) ∧
    Fits w (a.motifs * (41 * W ^ 2))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
