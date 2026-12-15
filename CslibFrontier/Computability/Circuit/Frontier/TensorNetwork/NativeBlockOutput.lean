/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingBlock

/-!
# Persistent output of the complete shrinking block

The terminal degree and node count determine the output tape length. Subsequent
computations above these tapes preserve all selected local terms, including the
original cut rows and motif identifiers used during private evaluation.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep

/-- Terminal tape cardinality and disjointness, independent of the selected layouts. -/
theorem final_layout {K : Type} (S : ShrinkGrid K) (port suffix : ℕ) (js : List ℕ)
    (n j : ℕ) (c : Cursor) :
    let a := finalArena S port suffix js n j c
    a.count = beforeRefresh (j :: js) n * 2 ^ port * 2 ^ (port + suffix) ∧
      a.widths + a.count = a.routes ∧ c.base ≤ a.routes := by
  induction js generalizing n j c with
  | nil => exact ⟨rfl, rfl, base_before_routes ..⟩
  | cons next js ih =>
    let tail := laneBits port suffix js
    let d := advance S c n j next tail
    obtain ⟨size, sep, low⟩ := ih (n * 2 ^ tagBits (2 ^ j)) next d
    have limit := tapes_before_advance S c n j next tail
    have orig := base_before_routes n j (shrinkBits next tail) (2 ^ next) c.base
    exact ⟨size, sep, (orig.trans ((Nat.le_add_right ..).trans limit)).trans low⟩

/-- The global surviving-width bound applies to every history represented by its guess tape. -/
theorem width_of_tape {K : Type} [Field K] (S : ShrinkGrid K) {port suffix : ℕ}
    {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {Z : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (history : ShrinkVertexHistory port suffix js A Z) (N : A.Network K) (M : Z.Network K)
    (tape : PayloadTape (guessRows port suffix js n))
    (matchTape : MatchesGuessTape S history N M tape)
    (R : ℕ) (bounded : ∀ e, N.width e ≤ R) :
    ∀ e, M.width e + 1 ≤ (S.fieldFactor + 1) ^ js.length * (R + 1) := by
  induction history generalizing R with
  | nil =>
    cases matchTape
    intro e
    simpa only [List.length_nil, pow_zero, one_mul] using Nat.add_le_add_right (bounded e) 1
  | cons step after ih =>
    obtain ⟨term, _, _, grid, _, tail⟩ := matchTape
    have widths (a) : (step.outputNumbering.network term.network).width a ≤
        (R + 1) * S.fieldFactor := by
      change step.geometry.paddedWidth term.width (step.outputNumbering.edges.symm a) ≤ _
      rw [show term.width = fun m => (grid.choice m).width from funext grid.width_eq]
      exact S.paddedField_le term.order (step.inputNetwork N).width (fun arc => bounded _)
        step.layout grid.direction grid.choice (step.outputNumbering.edges.symm a)
    intro e
    have h := ih _ M _ tail ((R + 1) * S.fieldFactor) widths e
    refine h.trans ?_
    rw [List.length_cons, pow_succ, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_comm S.fieldFactor R]
    omega

/-- The old routes remain valid in any frame through the terminal arena. -/
theorem routes_retained_of_frame {K : Type} (S : ShrinkGrid K) (port suffix : ℕ)
    (js : List ℕ) : ∀ {n j : ℕ} {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
      {Z : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}
      (step : ShrinkVertexStep A B) (after : ShrinkVertexHistory port suffix js B Z)
      (c : Cursor) {mem next : ℕ → ℕ},
      let a := finalArena S port suffix js n j c
      (∀ k < a.routes + a.count, next k = mem k) →
      RoutesRetained S (.cons step after) c mem → RoutesRetained S (.cons step after) c next := by
  induction js with
  | nil =>
    intro n j A B Z step after c mem next a frame retained
    cases after with
    | nil =>
      have low := base_before_routes n j (port + suffix) (2 ^ port) c.base
      exact ⟨retained.1.of_frame (fun k hk => frame k
        (hk.trans_le (low.trans (Nat.le_add_right ..)))), True.intro⟩
  | cons nextDegree js ih =>
    intro n j A B Z step after c mem next a frame retained
    cases after with
    | cons nextStep later =>
      let tail := laneBits port suffix js
      let d := advance S c n j nextDegree tail
      obtain ⟨_, _, low⟩ :=
        final_layout S port suffix js (n * 2 ^ tagBits (2 ^ j)) nextDegree d
      change d.base ≤ a.routes at low
      have head := base_before_routes n j (shrinkBits nextDegree tail) (2 ^ nextDegree) c.base
      have middle := tapes_before_advance S c n j nextDegree tail
      have old : c.base ≤ a.routes + a.count := head.trans ((Nat.le_add_right ..).trans
        (middle.trans (low.trans (Nat.le_add_right ..))))
      exact ⟨retained.1.of_frame (fun k hk => frame k (hk.trans_le old)),
        ih nextStep later d frame retained.2⟩

/-- Transport the complete recursive record image to any memory agreeing through the last route. -/
theorem retained_of_frame {K : Type} [Field K] (S : ShrinkGrid K) (port suffix : ℕ)
    (js : List ℕ) : ∀ {n j : ℕ} {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
      {Z : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}
      (step : ShrinkVertexStep A B) (after : ShrinkVertexHistory port suffix js B Z)
      (N : A.Network K) (M : Z.Network K) (c : Cursor) {old newMem : ℕ → ℕ},
      let a := finalArena S port suffix js n j c
      (∀ k < a.routes + a.count, newMem k = old k) →
      Retained S (.cons step after) N M c old → Retained S (.cons step after) N M c newMem := by
  induction js with
  | nil =>
    intro n j A B Z step after N M c old newMem a frame retained
    cases after with
    | nil =>
      obtain ⟨term, order, layout, selected, widths, graph, rows, childTapes, same⟩ := retained
      have low := base_before_routes n j (port + suffix) (2 ^ port) c.base
      exact ⟨term, order, layout, selected.of_frame (fun k hk => frame k
        (hk.trans_le (low.trans (Nat.le_add_right ..)))), widths,
        graph.of_frame (fun k hk => frame k
        (hk.trans_le (low.trans (Nat.le_add_right ..)))), rows.of_tape_frame frame,
        childTapes.of_frame rfl le_rfl frame, same⟩
  | cons next js ih =>
    intro n j A B Z step after N M c old newMem a frame retained
    cases after with
    | cons nextStep later =>
      let tail := laneBits port suffix js
      let d := advance S c n j next tail
      obtain ⟨_, _, low⟩ := final_layout S port suffix js (n * 2 ^ tagBits (2 ^ j)) next d
      change d.base ≤ a.routes at low
      have mid := tapes_before_advance S c n j next tail
      obtain ⟨term, order, layout, selected, widths, graph, rows, childTapes, hist⟩ := retained
      have head := base_before_routes n j (shrinkBits next (laneBits port suffix js))
        (2 ^ next) c.base
      have tapes := mid.trans (low.trans (Nat.le_add_right a.routes a.count))
      have old := head.trans ((Nat.le_add_right ..).trans tapes)
      have keep (k) (hk : k < _) := frame k (hk.trans_le tapes)
      have prior (k) (hk : k < c.base) := frame k (hk.trans_le old)
      exact ⟨term, order, layout, selected.of_frame prior, widths, graph.of_frame prior,
        rows.of_tape_frame keep, childTapes.of_frame rfl le_rfl keep,
        ih nextStep later _ M d frame hist⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
