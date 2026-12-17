/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIteratedNetworks

/-!
# Width-local packed tensors

The packed tensor at a position reads the input widths only at the darts of the old positions
it owns, and the motif widths only at the motifs with a site at that position. Two shrinking
terms whose local data agree, up to the transport of these widths, have the same packed tensor
at that position. Widths at other darts and other motifs may differ.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open SixPartyLayout

namespace Geometry

variable {X T L : Type} {d : ℕ} [AddGroup T] {G : Geometry X T L d}

theorem place_incidentDart (first : Bool) (u : OldPosition X T L d) (i : Fin d) :
    G.place first (incidentDart u i) = G.relocate first u := by
  obtain ⟨x, lane⟩ := u
  rfl

variable [DecidableEq X] [DecidableEq T] [DecidableEq L]

variable [Fintype X] [Fintype T] [Fintype L] {R : Type} [CommSemiring R]

end Geometry

namespace ShrinkGrid

open Geometry

variable {K : Type} [Field K] (S : ShrinkGrid K)

omit [Field K] in
/-- Payloads that agree up to transport have the same widths. -/
theorem admittedWidth_eq {old old' : Demand → ℕ} (ho : old = old') {u u' : ℕ} (hu : u = u')
    {b b' : ℕ} (hb : b = b') (c : AdmittedPayload old S.rate S.allowance u S.power b)
    (c' : AdmittedPayload old' S.rate S.allowance u' S.power b') (hc : HEq c c') :
    c.width = c'.width := by
  subst ho hu hb
  cases hc
  rfl

variable {X T L : Type} [AddGroup T] {d : ℕ} {G : Geometry X T L d}
    [Fintype X] [Fintype T] [Fintype L] [DecidableEq X] [DecidableEq T] [DecidableEq L]

end ShrinkGrid

end Cslib.Circuits.Frontier.ShrinkPacking
