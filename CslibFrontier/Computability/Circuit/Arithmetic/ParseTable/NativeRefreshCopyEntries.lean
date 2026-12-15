/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRefreshScalarKey

/-!
# The selected refresh copy arguments at their original port

Each admitted selector supplies the original grouped map's base entry. A tie
end contributes its padded demand slice. An incident arc contributes its
payload slice at the width of the selected base term.
-/

public section

namespace Cslib.RotationMap.NativeRefreshScalar

open PartyTensor Cslib.Circuits.Frontier.SixPartyLayout Cslib.Circuits.Frontier.PortRefresh

variable {V D K : Type} [Fintype V] [DecidableEq V] [Fintype D]
  {G : RotationMap V D} {base : RefreshTie V → ℕ}
  (S : RefreshTable G base K) (v : V) {u s : ℕ}
  (old : RefreshTie V → ℕ)
  (payload : V × D → ℕ) (seq : Sequences (u := u) S.width payload)
  (demand : WireEnds tieSrc tieDst old v)
  (bits : (e : G.PortArcs v) → BitString (u * s + payload e.val))

/-- The actual entry at an admitted copy, in the native port-specific key type. -/
@[expose] def copyEntry (i : Fin u) : Entry S v where
  term := seq.val i
  demand a j := sliceFields (fun _ : Fin u => base a) (BitString.zeroExtend (demand a j)) i
  supply e := sliceAtWidth (fun j => S.width (seq.val j) e.val) (congrFun seq.property e.val)
    ((SelectorField.equivBits u s (payload e.val)).symm (bits e)).bits i

/-- The native key arguments are exactly the parameter list of the actual grouped map. -/
theorem portParameterLabelsAt_eq (i₀ : D)
    (hRead : G.readPortSelectors i₀ S.width payload v
      (fun e => (SelectorField.equivBits u s (payload e.val)).symm (bits e)) = some seq) :
    S.portParameterLabelsAt i₀ old payload v bits demand =
      some (fun i => (copyEntry S v old payload seq demand bits i).parameter) := by
  unfold RefreshTable.portParameterLabelsAt RefreshTable.portParameterLabels
  dsimp only
  simp only [hRead, Option.map_some, Option.some.injEq]
  funext i
  unfold copyEntry Entry.parameter demandSlice
  simp only [dite_true]

end Cslib.RotationMap.NativeRefreshScalar
