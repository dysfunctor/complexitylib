/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedPortDecision
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockEntry
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseOffsets
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseColors
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextBlockLabels
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Prepare the next decision from the actual refreshed graph

After an admitted block the label and route passes install the next decoder's input graph.
A rejected block skips both passes even when there are more public rows to visit.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock ForbiddenRows

def keep : Code .exact 1 := .op (.copy 0 0)
abbrev labelZero : Fin (1 + 14 + 50) := ((0 : Fin 1).castAdd 14).castAdd 50

def linkCode {k : ℕ} (first : Code .exact k) (flag : Fin k) (j : ℕ) :=
  NativeCheckedWriter.code first flag (NativeNextLabels.afterRoute keep j) labelZero

def labelRegs (n j r routes base : ℕ) :=
  (NativeNextLabels.routeInitial (⟨fun _ : Fin 1 => 0, fun _ => 0⟩ : Data 1)
    n j r routes base).regs

/-- Attach an all-tape graph handoff to the verdict of the preceding block. Only a decoded
index needs a routed child graph. All earlier physical outputs survive either branch. -/
theorem link {K I : Type} (S : ShrinkGrid K) {n j r out k w t : ℕ}
    {A : I → Level n (2 ^ j) (shrinkBits j r)}
    {B : I → Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (source : (i : I) → ShrinkVertexStep (A i) (B i)) (N : (i : I) → (A i).Network K)
    {machine : Code .exact k} (flag : Fin k) {x y : Data k} (run : ExecWithin w machine x y t)
    (choice : Option I) (bit : y.regs flag = choice.isSome.toNat)
    (base widths routes guesses shapes cap : ℕ)
    (numbered : ∀ i, choice = some i → ∀ a, y.mem (routes + (arcNumber _ _ _ a).val) =
      (arcNumber _ _ _ ((A i).route a)).val)
    (values : ∀ i, choice = some i → ∀ a, y.mem (widths + (arcNumber _ _ _ a).val) =
      (N i).width a)
    (bounded : ∀ i, choice = some i → ∀ a, (N i).width a ≤ cap)
    (shape : NativeGridAdmission.Holds S.resolution (fun z => (S.shape z).bound) shapes y.mem)
    (routeEnd : routes + arcCount n j r ≤ base) (widthEnd : widths + arcCount n j r ≤ base)
    (guessEnd : guesses + NativeDecidingSlots.count n j r * 8 ≤ base)
    (shapeEnd : shapes + (S.resolution + 1) * (S.resolution + 1) ≤ base)
    (room : Fits w (entryCursor n j base widths guesses cap).base)
    (lanes : Fits w (2 ^ shrinkBits j r)) (tags : Fits w (2 ^ tagBits (2 ^ j))) :
    let c := entryCursor n j base widths guesses cap
    ∃ z, ExecWithin w (linkCode machine flag j)
        (NativeOrdered.banks x (labelRegs n j r routes base))
        z (t + (if choice.isSome then nextGraphTime n j + 2 else 3)) ∧
      z.regs (flag.castAdd 65) = choice.isSome.toNat ∧ (∀ b < base, z.mem b = y.mem b) ∧
      ∀ i, choice = some i → Inputs S c (source i) (N i) shapes z.mem := by
  intro c
  let regs := labelRegs n j r routes base
  let P (i : I) (m : ℕ → ℕ) := Inputs S c (source i) (N i) shapes m ∧ ∀ b < base, m b = y.mem b
  have low : base ≤ c.base := by
    change base ≤ (base + n * 2 ^ j + n * 2 ^ j + n * 2 ^ j) + 2 * (n * 2 ^ j) +
      n + n + length (2 ^ j)
    omega
  obtain ⟨z, both, verdict, skipped, ready⟩ := NativeCheckedWriter.exec
    (q := NativeNextLabels.afterRoute keep j) (u := 1 + nextGraphTime n j)
    flag labelZero regs run rfl choice bit P (by
      intro i hi
      let idle : Data 1 := ⟨fun _ => 0, y.mem⟩
      have step : ExecWithin w keep idle idle 1 := ExecWithin.copy_self
      obtain ⟨z, labels, allocated, held, _, frame, _⟩ := NativeNextLabels.afterRoute_exec
        (source i) step (numbered i hi) routeEnd room lanes tags
      refine ⟨z, ?_, ⟨allocated, held, widthEnd.trans low, ?_, bounded i hi,
        guessEnd.trans low, shapeEnd.trans low, ?_⟩, frame⟩
      · have start : NativeNextLabels.routeInitial idle n j r routes base = ⟨regs, y.mem⟩ := by
          rfl
        rw [start] at labels
        simpa only [nextGraphTime, Nat.add_assoc] using labels
      · intro a
        exact (frame _ ((Nat.add_lt_add_left (arcNumber _ _ _ a).isLt _).trans_le widthEnd)).trans
          (values i hi a)
      · intro dir
        have h := (dir .ab).isLt
        have h' := (dir .cd).isLt
        have stop := Nat.mul_le_mul_right (S.resolution + 1) h
        rw [Nat.succ_mul] at stop
        exact (frame _ (by omega)).trans (shape dir))
  refine ⟨z, both.mono (by split <;> omega), verdict, ?_, fun i hi => (ready i hi).1⟩
  cases h : choice with
  | none => exact fun b _ => congrFun (skipped h) b
  | some i => exact (ready i h).2

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
