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

section Tape

variable {K : Type} [Field K] (S : ShrinkGrid K) {port suffix : ℕ}
  {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {Z : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}

/-- The surviving widths and all payload words grow by the same factor at each step.
The tail is read against the numbered output network of the selected term. -/
private theorem tape_bounds (hist : ShrinkVertexHistory port suffix js A Z)
    (N : A.Network K) (M : Z.Network K) (tape : PayloadTape (guessRows port suffix js n))
    (matched : MatchesGuessTape S hist N M tape)
    (R : ℕ) (bounded : ∀ e, N.width e ≤ R) :
    (∀ e, M.width e + 1 ≤ (S.fieldFactor + 1) ^ js.length * (R + 1)) ∧
      ∀ a c, tape a c ≤ (S.fieldFactor + 1) ^ js.length * (R + 1) := by
  induction hist generalizing R with
  | nil =>
    cases matched
    refine ⟨fun e => ?_, fun a => Fin.elim0 a⟩
    simpa only [List.length_nil, pow_zero, one_mul] using Nat.add_le_add_right (bounded e) 1
  | @cons n j js _ _ _ step after ih =>
    obtain ⟨term, _, _, grid, head, tail⟩ := matched
    let W := (R + 1) * S.fieldFactor
    have grow : W + 1 ≤ (S.fieldFactor + 1) * (R + 1) := by
      rw [Nat.mul_comm (S.fieldFactor + 1), Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_left (Nat.succ_pos R) W
    obtain ⟨surviving, guesses⟩ := ih _ M _ tail W
      (NativeGraphAdmission.selected_output_le step N term grid bounded)
    have later := Nat.mul_le_mul_left ((S.fieldFactor + 1) ^ js.length) grow
    rw [List.length_cons, pow_succ, Nat.mul_assoc]
    refine ⟨fun e => (surviving e).trans later, fun a => ?_⟩
    refine Fin.addCases (fun b c => ?_) (fun b c => (guesses b c).trans later) a
    have eq := head b (NativeAdmission.supplyOrder c)
    rw [Equiv.symm_apply_apply] at eq
    have cap := NativeGraphAdmission.selected_supply_le step N term grid bounded
      (step.motifAt b) (NativeAdmission.supplyOrder c)
    rw [grid.width_eq] at cap
    have one := Nat.pow_pos (Nat.succ_pos S.fieldFactor) (n := js.length)
    have room := ((Nat.le_succ W).trans grow).trans (Nat.le_mul_of_pos_left _ one)
    exact eq.symm.le.trans ((Nat.le_add_left ..).trans (cap.trans room))

/-- The global surviving-width bound applies to every history represented by its guess tape. -/
theorem width_of_tape (history : ShrinkVertexHistory port suffix js A Z)
    (N : A.Network K) (M : Z.Network K) (tape : PayloadTape (guessRows port suffix js n))
    (matchTape : MatchesGuessTape S history N M tape)
    (R : ℕ) (bounded : ∀ e, N.width e ≤ R) :
    ∀ e, M.width e + 1 ≤ (S.fieldFactor + 1) ^ js.length * (R + 1) :=
  (tape_bounds S history N M tape matchTape R bounded).1

/-- Every word of a matching shrinking tape fits the bound propagated along the history. -/
theorem guessWord_le (hist : ShrinkVertexHistory port suffix js A Z)
    (N : A.Network K) (M : Z.Network K) (tape : PayloadTape (guessRows port suffix js n))
    (matched : MatchesGuessTape S hist N M tape)
    (R : ℕ) (bounded : ∀ e, N.width e ≤ R) :
    ∀ a c, tape a c ≤ (S.fieldFactor + 1) ^ js.length * (R + 1) :=
  (tape_bounds S hist N M tape matched R bounded).2

end Tape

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
