/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShapeHandoff
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordLeafProcessor
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedRefreshHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedRefreshPayload
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShapeHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Word-size envelope for the refresh shape and numbered graph handoff

The public arena and dimensions bound all initial registers. The theorem
uses the same initialized memory and layouts as the composed refresh program.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeShape

open WordRAM PlacementTable
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords

/-- Public bound on every initialized word, including the old width bound plus one. -/
@[expose] def wordEnvelope (T : NativeHandoff.Arrays) (n p r restored edges B s W : ℕ) : ℕ :=
  [T.routes.route + n * 2 ^ p * restored * 2 ^ r, 1, 2 ^ p, 2 ^ r, restored,
    2 ^ p * restored, 2 ^ p * edges, s, s * B, W + 1].sum

/-- The envelope entails both arithmetic bounds used by the refresh handoff. -/
theorem wordEnvelope_fits {w n p r restored edges B s W : ℕ} (T : NativeHandoff.Arrays)
    (fit : Fits w (wordEnvelope T n p r restored edges B s W)) :
    Fits w (T.routes.route + n * 2 ^ p * restored * 2 ^ r) ∧ Fits w (W + 1) := by
  unfold wordEnvelope at fit
  constructor <;> apply fit.of_le <;> apply List.single_le_sum (fun _ _ => Nat.zero_le _) <;> simp

/-- The complete shape and graph program starts within one public word envelope. -/
theorem handoffInitial_bounded {w n p r restored edges B s W external maxima : ℕ}
    (T : NativeHandoff.Arrays) (src : NativeIndexedPayload.Sources) (mem : ℕ → ℕ)
    (inputs : HandoffInputs T maxima src n p r restored edges)
    (shape : NativeIndexedPayload.Layout src T.widths n p r edges)
    (layout : NativeHandoff.Layout T n p r restored edges)
    (ext : external < restored)
    (hm : ∀ a, Fits w (mem a)) (fit : Fits w (wordEnvelope T n p r restored edges B s W)) :
    (handoffInitial T maxima src n p r restored edges B s external mem).Bounded w := by
  obtain ⟨arena, _⟩ := wordEnvelope_fits T fit
  let words := [T.routes.route + n * 2 ^ p * restored * 2 ^ r, 1, 2 ^ p, 2 ^ r, restored,
    2 ^ p * restored, 2 ^ p * edges, s, s * B, W + 1]
  change Fits w words.sum at fit
  have fitAt (a : ℕ) (ha : a ∈ words) :=
    fit.of_le (List.single_le_sum (fun _ _ => Nat.zero_le _) a ha)
  have one : Fits w 1 := fitAt _ (by simp [words])
  have ports : Fits w (2 ^ p) := fitAt _ (by simp [words])
  have suffixes : Fits w (2 ^ r) := fitAt _ (by simp [words])
  have degree : Fits w restored := fitAt _ (by simp [words])
  have block : Fits w (2 ^ p * restored) := fitAt _ (by simp [words])
  have span : Fits w (2 ^ p * edges) := fitAt _ (by simp [words])
  have selector : Fits w s := fitAt _ (by simp [words])
  have den : Fits w (s * B) := fitAt _ (by simp [words])
  have extFit := degree.of_le ext.le
  have start {a size limit : ℕ} (h : a + size ≤ limit) (room : Fits w limit) : Fits w a :=
    room.of_le ((Nat.le_add_right ..).trans h)
  have atTarget : Fits w T.routes.route := arena.of_le (Nat.le_add_right ..)
  have atWidth := start layout.widthEnd atTarget
  have atPayload := start layout.widths.payload atWidth
  have atHeader := start shape.headers atPayload
  have atCopies := start shape.copies atHeader
  have maxEnd := atCopies.of_le inputs.maxima
  have atMax : Fits w maxima := maxEnd.of_le (Nat.le_add_right ..)
  have blocks : Fits w (n * 2 ^ r) := maxEnd.of_le (Nat.le_add_left ..)
  have atOldWidth := start inputs.graph.width atMax
  have atOldRoute := start inputs.graph.route atMax
  have atWidthTemplate := start inputs.widthTemplate atMax
  have atRouteTemplate := start inputs.routeTemplate atMax
  have atIndices := start inputs.indices atMax
  have oldCount : Fits w (n * 2 ^ p * 2 ^ (p + r)) :=
    atMax.of_le ((Nat.le_add_left ..).trans inputs.graph.width)
  have indexedCount : Fits w ((n * 2 ^ r) * (2 ^ p * edges)) :=
    atMax.of_le ((Nat.le_add_left ..).trans inputs.indices)
  have newCount : Fits w (n * 2 ^ p * restored * 2 ^ r) := arena.of_le (Nat.le_add_left ..)
  refine ⟨fun i => ?_, hm⟩
  fin_cases i <;> first | assumption | exact fits_zero _

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeShape
