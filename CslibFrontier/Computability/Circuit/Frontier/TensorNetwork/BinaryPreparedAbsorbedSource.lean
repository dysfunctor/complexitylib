/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedSourceImage
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkLocalEvaluator
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedSourceImage

/-!
# Prepare and share the actual absorbed half-wire

Both incident map supplies read the one selected internal word at its owner.
The physical copy keeps the source field and every other row unchanged.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout NativeMotifInput WordRAM

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  (h : step.PreparedHidden N term v)
  (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
    BitString ((step.outputNumbering.network term.network).width a))

local notation "eval" => step.preparedTerm N term S grid

/-- The selected hidden word is present at the one source address of the absorbed wire. -/
theorem prepare_absorbedField
    (a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v))
    (e : Private step.layout (Prod.snd (Subtype.val a))) :
    (eval).prepare v h bits (step.absorbedKey v a e) = some ⟨_, h.2 a e⟩ := by
  obtain ⟨⟨motif, atSite⟩, owner⟩ := a
  obtain ⟨e, group, atSource⟩ := e
  dsimp only at atSource
  subst atSite
  rfl

variable (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
  (e : Incident m.party)

/-- The actual private argument of an incident absorbed wire at this party. -/
abbrev absorbedArgument (absorbed : firstGroup e.val = step.layout) :
    Private step.layout (Prod.snd (Subtype.val (Sigma.fst m))) :=
  ⟨e.val, absorbed, (internal_at e absorbed).trans (Sigma.snd m).property⟩

/-- The full supply tuple reads the same hidden word, regardless of the incident end. -/
theorem preparedMapSupply_absorbed (absorbed : firstGroup e.val = step.layout) :
    step.preparedMapSupply N term v h bits m e =
      h.2 m.fst (step.absorbedArgument v m e absorbed) := by
  obtain ⟨⟨⟨motif, atSite⟩, owner⟩, ⟨p, here⟩⟩ := m
  change SixPartyLayout.site step.layout p = atSite at here
  subst atSite
  simp only [preparedMapSupply, localMapInput, readFields]
  rw [dite_eq_left absorbed]

/-- The typed incident-supply record and its canonical absorbed record have the same word. -/
theorem sourceWord_absorbedSupply (absorbed : firstGroup e.val = step.layout) :
    (eval).sourceWord v h bits (step.partyKey v m (.inr (.inr (.inl e)))) =
      (eval).sourceWord v h bits
        (step.absorbedKey v m.fst (step.absorbedArgument v m e absorbed)) := by
  unfold PreparedContraction.sourceWord
  change (step.prepareWord N term v S grid h bits
    (step.partyKey v m (.inr (.inr (.inl e))))).getD _ = _
  rw [step.prepareWord_mapSupply N term v S grid h bits m e, Option.getD_some,
    step.prepare_absorbedField N term S grid, Option.getD_some]
  have transport {width width' : Supply → ℕ} (eq : width = width')
      (words : SourceFields width m.party) :
      (⟨width' e.val, cast (congrArg (fun w => SourceFields w m.party) eq) words e⟩ :
        PreparedWord) = ⟨width e.val, words e⟩ := by
    cases eq
    rfl
  exact (transport (grid.width_eq m.motif) (step.preparedMapSupply N term v h bits m)).trans
    (congrArg (fun word => (⟨term.width m.motif e.val, word⟩ : PreparedWord))
      (step.preparedMapSupply_absorbed N term v h bits m e absorbed))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
