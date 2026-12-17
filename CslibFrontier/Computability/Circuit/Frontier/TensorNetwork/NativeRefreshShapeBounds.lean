/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShapeHandoff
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

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeShape
