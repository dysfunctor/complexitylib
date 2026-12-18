/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockStep

/-!
# Executing a whole nonempty shrinking block

Each interior program advances the actual graph and the cursor into the same history's
guess tape. The final program writes the terminal network named by that history. Every
level's cut rows and original motif identifiers remain available in the final memory.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep

/-- The register banks needed after the first degree is specified. -/
def registers (i t : Params) : List ℕ → ℕ
  | [] => Terminal t
  | _ :: js => Interior i + registers i t js

/-- Public initial register words. The choice of history appears only in the memory relation. -/
def arguments {K : Type} (S : ShrinkGrid K) (i t : Params) (port suffix shapes : ℕ) :
    (js : List ℕ) → ℕ → ℕ → Cursor → Fin (registers i t js) → ℕ
  | [], n, j, c => (terminalState S t c n j (port + suffix) (2 ^ port) shapes (fun _ => 0)).regs
  | next :: js, n, j, c =>
    let tail := laneBits port suffix js
    Fin.append (interiorState S i c n j next tail shapes (fun _ => 0)).regs
      (arguments S i t port suffix shapes js (n * 2 ^ tagBits (2 ^ j)) next
        (advance S c n j next tail))

/-- Sum of the native clocks over all levels of a nonempty block. -/
def time (i t : Params) (port suffix : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], n, j => terminalTime t n j (port + suffix) (2 ^ port)
  | next :: js, n, j => interiorTime i n j next (laneBits port suffix js) +
    time i t port suffix js (n * 2 ^ tagBits (2 ^ j)) next

/-- Terminal output addresses computed before the machine reads the first guess. -/
def finalArena {K : Type} (S : ShrinkGrid K) (port suffix : ℕ) : List ℕ → ℕ → ℕ → Cursor → Arena
  | [], n, j, c => arena n j (port + suffix) (2 ^ port) c.base
  | next :: js, n, j, c => finalArena S port suffix js (n * 2 ^ tagBits (2 ^ j)) next
      (advance S c n j next (laneBits port suffix js))

/-- Word bounds for the actual successive public allocations and arithmetic instructions. -/
def Room {K : Type} (S : ShrinkGrid K) (w port suffix : ℕ) : List ℕ → ℕ → ℕ → Cursor → Prop
  | [], n, j, c =>
    let a := arena n j (port + suffix) (2 ^ port) c.base
    Arithmetic S w n j (port + suffix) (2 ^ port) c.widthBound c.base ∧ Fits w (a.routes + a.count)
  | next :: js, n, j, c =>
    let tail := laneBits port suffix js
    let d := advance S c n j next tail
    Arithmetic S w n j (shrinkBits next tail) (2 ^ next) c.widthBound c.base ∧
      Fits w d.base ∧ Fits w (2 ^ tagBits (2 ^ next)) ∧
      Room S w port suffix js (n * 2 ^ tagBits (2 ^ j)) next d

/-- Rows of every actual selected term, interpreted on the child that the preceding term built. -/
def Retained {K : Type} [Field K] (S : ShrinkGrid K) {port suffix : ℕ} :
    {js : List ℕ} → {n : ℕ} → {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {Z : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    ShrinkVertexHistory port suffix js A Z → A.Network K → Z.Network K →
    Cursor → (ℕ → ℕ) → Prop
  | [], _, _, _, .nil _, N, M, _, _ => M = N
  | j :: js, n, _, _, .cons step after, N, M, c, mem =>
    let r := laneBits port suffix js
    let out := 2 ^ js.headD port
    let a := arena n j r out c.base
    ∃ term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
        (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))),
      term.order = relativeBundleOrder step.geometry ∧ step.layout = cheaperLayout term.width ∧
      StoredGrid S step N term c mem ∧
      (∀ m e, term.width m e ≤ (c.widthBound + 1) * S.fieldFactor) ∧
      GraphInput c step N mem ∧ Rows step a term.width N mem ∧
      ChildTapes step a (step.outputNumbering.network term.network).width mem ∧
      Retained S after (step.outputNumbering.network term.network) M
        (advance S c n j (js.headD port) (laneBits port suffix js.tail)) mem
termination_by structural history => history

-- Unfold the banked input only at the chosen head of the recursive history.

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
