/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyRootEntry
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGeneratedDecision
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShapeGrid
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionVisit
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockEntry
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseColors
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseOffsets
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyRootEntry

/-!
# Native root graph of the all-tape butterfly decider

The graph initialization depends only on the padded butterfly dimensions and input port width.
It also installs the shrinking grid, including when no weighted child exists.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.DecisionRoot

open WordRAM Geometry ShrinkVertexStep ForbiddenRows PlacementTable NativeBlock
open NativeDecidingGraph.Block

variable {K : Type}

def widthBase (S : ShrinkGrid K) (shapes : ℕ) :=
  shapes + (S.resolution + 1) * (S.resolution + 1)

def cursor (S : ShrinkGrid K) (h j shapes g W : ℕ) :=
  entryCursor h j (rootBase h (2 ^ j) (widthBase S shapes)) (widthBase S shapes) g W

def code (S : ShrinkGrid K) (j : ℕ) := NativeOrdered.followedBy
  (NativeShapeGrid.code (fun z => (S.shape z).bound)) (rootCode j)

def initial (S : ShrinkGrid K) (h j tail shapes W : ℕ) (mem : ℕ → ℕ) :=
  NativeOrdered.banks (NativeShapeGrid.initial shapes mem)
    (rootInitial h j tail W (widthBase S shapes) mem).regs

def time (S : ShrinkGrid K) (h j : ℕ) :=
  3 * ((S.resolution + 1) * (S.resolution + 1)) + 1 + rootTime h j

theorem tables (S : ShrinkGrid K) (h j shapes g W degree bits : ℕ) :
    RootTables (shapes ≤ ·) (cursor S h j shapes g W) shapes h degree bits S.resolution := by
  constructor <;> intros <;>
    (try dsimp only [cursor, widthBase, rootBase, entryCursor, NativeChildGraph.rawGraph,
      NativeNextLabels.output, NativeNextLabels.labelBase, Arrays.toTables]) <;> omega

/-- Initialize the root inputs for the exact decision, with no history or fitted tape as input. -/
theorem exec (S : ShrinkGrid K) (port suffix j : ℕ) (js : List ℕ)
    (hh : 2 ≤ laneBits port suffix (j :: js))
    (N : (paddedButterflyLevel hh (2 ^ j)).Network K) (W shapes g w : ℕ) (mem : ℕ → ℕ)
    (widths : ∀ a, N.width a = paddedButterflyWidth W a)
    (gridFits : ∀ z, Fits w (S.shape z).bound)
    (guesses : g + guessRows port suffix (j :: js) (laneBits port suffix (j :: js)) * 8 ≤ shapes)
    (lanes : Fits w (2 ^ laneBits port suffix (j :: js))) (tags : Fits w (2 ^ tagBits (2 ^ j))) :
    let h := laneBits port suffix (j :: js)
    let tail := laneBits port suffix js
    let c := cursor S h j shapes g W
    Fits w c.base →
    ∃ y, ExecWithin w (code S j) (initial S h j tail shapes W mem) y (time S h j) ∧
      NativeDecidingGraph.Block.Root S c shapes port suffix h y.mem (j :: js)
        (paddedButterflyLevel hh (2 ^ j)) N ∧ ∀ a < shapes, y.mem a = mem a := by
  intro h tail c room
  let wb := widthBase S shapes
  let base := rootBase h (2 ^ j) wb
  let rb := wb + h * 2 ^ j * 2 ^ h
  have before : base ≤ c.base := by
    change base ≤ (base + h * 2 ^ j + h * 2 ^ j + h * 2 ^ j) + 2 * (h * 2 ^ j) +
      h + h + length (2 ^ j)
    omega
  have wbBase : wb ≤ base := by dsimp only [base, rootBase]; omega
  have shapeEnd : shapes + (S.resolution + 1) * (S.resolution + 1) ≤ base := wbBase
  have wbFit := room.of_le (wbBase.trans before)
  let bounds := fun z => (S.shape z).bound
  obtain ⟨a, grid, am⟩ := NativeShapeGrid.exec bounds shapes mem wbFit gridFits
  obtain ⟨b, scan, values, routes, early⟩ := ButterflyRoot.exec hh (Nat.two_pow_pos j) W wb rb
    a.mem (le_refl _) (room.of_le before)
  obtain ⟨F, ⟨source⟩⟩ := NativeDecidingGraph.Block.source_exists (out := 2 ^ js.headD port)
    (r := tail) (paddedButterflyLevel hh (2 ^ j))
  obtain ⟨u, labels, allocated, held, _, saved, _⟩ :=
    NativeNextLabels.afterRoute_exec source scan routes (le_refl _) room lanes tags
  have ready : NativeDecidingGraph.Inputs S c source N shapes u.mem := by
    have rowEnd : wb + arcCount h j tail ≤ base := Nat.le_add_right ..
    refine ⟨allocated, held, rowEnd.trans before, ?_, fun e =>
      (widths e).trans_le (paddedButterflyWidth_le W e), ?_, shapeEnd.trans before, ?_⟩
    · exact fun e => (saved _ ((Nat.add_lt_add_left (arcNumber _ _ _ e).isLt _).trans_le
        rowEnd)).trans ((values e).trans (widths e).symm)
    · change g + (NativeDecidingSlots.count h j tail + guessRows port suffix js
        (h * 2 ^ tagBits (2 ^ j))) * 8 ≤ shapes at guesses
      have low : shapes ≤ c.base := (Nat.le_add_right ..).trans (shapeEnd.trans before)
      change g + NativeDecidingSlots.count h j tail * 8 ≤ c.base
      omega
    · intro dir
      have a₁ := Nat.mul_le_mul_right (S.resolution + 1) (dir .ab).isLt
      rw [Nat.succ_mul] at a₁
      have a₂ := (dir .cd).isLt
      have addr : shapes + ((dir .ab).val * (S.resolution + 1) + (dir .cd).val) < wb := by
        dsimp only [wb, widthBase]
        omega
      exact (saved _ (addr.trans_le wbBase)).trans ((early _ (.inl addr)).trans
        ((congrFun am _).trans (NativeShapeGrid.holds bounds shapes mem dir)))
  have body : ExecWithin w (rootCode j) (rootInitial h j tail W wb a.mem) u (rootTime h j) := by
    have duration : (26 * (h * 2 ^ j * 2 ^ h) + 2 + (15 * (h * 2 ^ j) + 2) +
        NativeNextLabels.time h j) = rootTime h j := by
      unfold rootTime nextGraphTime
      omega
    exact labels.mono duration.le
  obtain ⟨y, run, same⟩ := NativeOrdered.followedBy_exec
    (regs := (rootInitial h j tail W wb mem).regs) grid body
  refine ⟨y, run, ⟨F, source, same.symm ▸ ready⟩, ?_⟩
  intro z hz
  have bound : z < wb := hz.trans_le (Nat.le_add_right ..)
  exact (congrFun same z).trans ((saved z (bound.trans_le wbBase)).trans
    ((early z (.inl bound)).trans ((congrFun am z).trans
      (NativeShapeGrid.outside bounds shapes mem z (.inl hz)))))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.DecisionRoot
