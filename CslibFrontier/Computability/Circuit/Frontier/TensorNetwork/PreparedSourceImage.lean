/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedContraction
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalFieldTape

/-!
# Construct the source-word image of one fixed recursive choice

The exact prepared bit words determine the widths, contiguous source slots
and the corresponding gather rows. The actual original-factor assignments
and map keys and values remain available through the same fixed choice.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

open Finset Cslib.WordRAM SixPartyLayout.NativeMotifInput

variable {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
    {place : V → W} {Address : W → Type}
    (eval : PreparedContraction N M place Address) (v : W)
    (h : eval.Hidden v) (bits : (e : F) → BitString (M.width e))

/-- A key with no prepared field contributes zero source bits. -/
def sourceWord (key : Address v) : PreparedWord :=
  (eval.prepare v h bits key).getD ⟨0, Fin.elim0⟩

variable {n : ℕ} (order : Address v ≃ Fin n)

/-- The source image sizes come from the literal words of this choice. -/
def sourceLayout : FieldTape (Address v) n :=
  ⟨order, fun key => (eval.sourceWord v h bits key).1⟩

/-- The selected field value at each terminal address. -/
def sourceWords (key : Address v) : BitString ((eval.sourceLayout v h bits order).width key) :=
  (eval.sourceWord v h bits key).2

/-- A present prepared word supplies a field reference with its exact decoded width. -/
def preparedRef {outside size : ℕ} (key : Address v) (word : BitString size)
    (present : eval.prepare v h bits key = some ⟨size, word⟩) :
    FieldRef outside (eval.sourceLayout v h bits order).extent size :=
  (eval.sourceLayout v h bits order).internalRefOfWidth key (by
    change (eval.sourceWord v h bits key).1 = size
    simp only [sourceWord, present, Option.getD_some])

private theorem castPreparedWord (a b : PreparedWord) (eq : a = b) :
    (congrArg Sigma.fst eq ▸ a.2) = b.2 := by
  subst b
  rfl

/-- A width-typed reference to a present field reads its actual prepared word. -/
theorem read_preparedRef {outside size : ℕ} (exterior : BitString outside)
    (key : Address v) (word : BitString size)
    (present : eval.prepare v h bits key = some ⟨size, word⟩) :
    FieldRef.read exterior ((eval.sourceLayout v h bits order).pack
      (eval.sourceWords v h bits order))
      (eval.preparedRef v h bits order key word present) = word := by
  unfold preparedRef
  rw [FieldTape.read_internalRefOfWidth]
  have same : eval.sourceWord v h bits key = ⟨size, word⟩ := by
    rw [sourceWord, present, Option.getD_some]
  exact castPreparedWord _ _ same

/-- Put the output tape after the descriptor and the whole source tape. -/
def outputBase : ℕ := 3 * n + (eval.sourceLayout v h bits order).extent

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction
