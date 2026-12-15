/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockStep
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationClock
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextBlockLabels

/-!
# Initialize the next block from a physical numbered network

After a producer has written widths and routes, the two graph passes produce all the graph
inputs of the next block. The typed guess history and the grid table survive in low memory.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep ForbiddenRows

/-- Input cursor built by extracting the base route and labeling its incidences. -/
def entryCursor (n j base widths guesses cap : ℕ) : Cursor :=
  let bd := n * 2 ^ j
  let G := NativeChildGraph.rawGraph base bd
  let labels := G.inverse + bd
  ⟨(NativeNextLabels.output G n j labels).toTables, NativeNextLabels.frontier n j labels,
    widths, guesses, cap⟩

/-- Connect a numbered network producer to the next history admission. Its output includes
the live guess tape and the entire labeled input graph of the next shrinking block. -/
theorem after_routes_ready {K : Type} [Field K] (S : ShrinkGrid K)
    {regs n j port suffix w ticks : ℕ} {js : List ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
    {Z : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}
    (step : ShrinkVertexStep A B) (after : ShrinkVertexHistory port suffix js B Z)
    (N : A.Network K) (M : Z.Network K) {p : Code .exact regs} {x y : Data regs}
    (run : ExecWithin w p x y ticks) (base widths routes guesses shapes cap : ℕ) :
    let r := laneBits port suffix js
    let c := entryCursor n j base widths guesses cap
    (∀ a, y.mem (routes + (arcNumber _ _ _ a).val) = (arcNumber _ _ _ (A.route a)).val) →
    (∀ a, y.mem (widths + (arcNumber _ _ _ a).val) = N.width a) →
    (∀ a, N.width a ≤ cap) →
    MatchesGuessTape S (.cons step after) N M (fun i col => y.mem (guesses + i.val * 8 + col.val)) →
    NativeGridAdmission.Holds S.resolution (fun z => (S.shape z).bound) shapes y.mem →
    routes = widths + arcCount n j r →
    routes + arcCount n j r ≤ base → widths + arcCount n j r ≤ base →
    guesses + guessRows port suffix (j :: js) n * 8 ≤ base →
    shapes + (S.resolution + 1) * (S.resolution + 1) ≤ base →
    Fits w c.base → Fits w (2 ^ shrinkBits j r) → Fits w (2 ^ tagBits (2 ^ j)) →
    ∃ z, ExecWithin w (NativeNextLabels.afterRoute p j)
        (NativeNextLabels.routeInitial x n j r routes base) z (ticks + nextGraphTime n j) ∧
      Ready S c shapes step after N M z.mem ∧ (∀ a < base, z.mem a = y.mem a) ∧
      ∀ i, z.regs (Fin.castAdd 50 (Fin.castAdd 14 i)) = y.regs i := by
  intro r c numbered values bounded history table routeBase er ew eg es room lanes tags
  obtain ⟨z, exec, allocated, holds, _, frame, regsSaved⟩ :=
    NativeNextLabels.afterRoute_exec step run numbered er room lanes tags
  have low : base ≤ c.base := by
    change base ≤ (base + n * 2 ^ j + n * 2 ^ j + n * 2 ^ j) + 2 * (n * 2 ^ j) +
      n + n + length (2 ^ j)
    omega
  have tape (i : Fin (guessRows port suffix (j :: js) n)) (col : Fin 8) :
      z.mem (guesses + i.val * 8 + col.val) = y.mem (guesses + i.val * 8 + col.val) :=
    frame _ (by have hi := i.isLt; have hc := col.isLt; omega)
  refine ⟨z, ?_, ⟨?_, allocated, holds, ew.trans low, ?_, bounded, eg.trans low, es.trans low, ?_,
    ?_⟩, frame, regsSaved⟩
  · simpa only [nextGraphTime, Nat.add_assoc] using exec
  · change MatchesGuessTape S (.cons step after) N M
        (fun i col => z.mem (guesses + i.val * 8 + col.val))
    rw [show (fun i col => z.mem (guesses + i.val * 8 + col.val)) = _ from
      funext fun i => funext fun col => tape i col]
    exact history
  · intro a
    have h := (arcNumber _ _ _ a).isLt
    exact (frame _ ((Nat.add_lt_add_left h widths).trans_le ew)).trans (values a)
  · intro b
    let d := S.resolution + 1
    have h : (b .ab).val * d + (b .cd).val < d * d := calc
      _ < (b .ab).val * d + d := Nat.add_lt_add_left (b .cd).isLt _
      _ = ((b .ab).val + 1) * d := (Nat.succ_mul _ _).symm
      _ ≤ d * d := Nat.mul_le_mul_right d (b .ab).isLt
    exact (frame _ ((Nat.add_lt_add_left h shapes).trans_le es)).trans (table b)
  · have atRoute : c.widths + arcCount n j r = routes := routeBase.symm
    exact ⟨atRoute.symm ▸ er.trans low, fun a => atRoute.symm ▸
      (frame _ ((Nat.add_lt_add_left (arcNumber _ _ _ a).isLt _).trans_le er)).trans
        (numbered a)⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
