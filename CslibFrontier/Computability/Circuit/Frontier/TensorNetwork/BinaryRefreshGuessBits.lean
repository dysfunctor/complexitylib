/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshDecoder
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Exact binary guess charge for a refresh

One region-major block of fixed-width binary fields represents all candidate words. Every
admitted index has a unique bit tape, even when the public bound makes the fields empty.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.SelectionDecoder

/-- The low-order bit comes first within each numbered word. -/
def bitFields {Q : Type} {count : ℕ} (order : Q ≃ Fin count) (b : ℕ) :
    (Q → Fin (2 ^ b)) ≃ BitString (count * b) :=
  ((Equiv.arrowCongr order (BitString.equivFin b).symm).trans (Equiv.curry _ _ _).symm).trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

end Cslib.Circuits.Frontier.ShrinkPacking.SelectionDecoder

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeRefreshDecoder

open RotationMap ShrinkPacking Finset NativeRegionAdmission

variable {X D K I : Type} [Fintype D] [Field K] {n B s degree C R : ℕ} {rate : ℚ}
  {G : RotationMap (Fin n) D} {P : BundlePlan X n}
  {S : (z : RefreshTie (Fin n) → Fin (B + 1)) → RefreshTable G (fun a => s * (z a).val) K}

open SelectionDecoder

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeRefreshDecoder
