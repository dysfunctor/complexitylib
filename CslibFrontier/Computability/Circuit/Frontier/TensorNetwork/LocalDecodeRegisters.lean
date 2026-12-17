/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeWidths

/-!
# The halo quantities of a decoded summand, from a register program

Fix a weighted family of placement histories whose summands carry fixed-grid certificates, as in
`VertexIteration.agreeAt_of_decoded`. For layout bits `lam` and a terminal position `x`, the
register program `BlockTables.regProg` has one register per halo quantity of the placement
history with layout bits `lam`, in the sorted order of `VertexIteration.quantities`:

* a halo word is read from its positions in the union halo (`BlockTables.wordPos`);
* a width is looked up, keyed by the registers of its dependencies, in the table of its realized
  values over all decoded summands with layout bits `lam` (`Recipe.realized`).

The program depends only on the family, `lam` and `x`. On the guess tape of any decoded summand
with layout bits `lam`, restricted to the union halo, every register holds the value of its
quantity in the selection of that summand (`BlockTables.runRegs_regProg`): the tables answer
every realized key because a width is determined by its dependencies
(`SelectedBlocks.value_congr`), and every dependency is computed before the width.

## Main definitions

* `BlockTables.decodedSelection`: the selection of a summand of the family.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

namespace Recipe

end Recipe

namespace BinaryLane

open NativeOwnerSchedule PlacementTable.NativeBlock

namespace BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D}
  (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {r : ℕ}

namespace VertexIteration

/-- Words have no dependencies. -/
theorem deps_word {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F)
    (q : T.IterationWord r k n) : history.deps v e (.word q) = [] := by
  cases history with
  | nil => rfl
  | cons => rfl

end VertexIteration

open VertexIteration

section Layouts

variable {k n : ℕ} (L : Level n T.degree (T.inputLanes r k))

variable {L}

end Layouts

section Family

variable {k n Wd : ℕ} {L : Level n T.degree (T.inputLanes r k)} {N : L.Network K} {I : Type}
  {F : I → Level (T.outputBases k n) T.degree r} {M : (i : I) → (F i).Network K}
  {paths : (i : I) → VertexIteration T r k L (F i)}
  {dec : SelectionDecoder (T.IterationTape r k n) I}
  (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
  (bound : ∀ i, TapeFits v e r k n Wd (dec.write i))

/-- **The selection of a summand** of a family with fixed-grid certificates. -/
noncomputable def decodedSelection (i : I) : SelectedBlocks v r (paths i) N (M i) (dec.write i) :=
  (SelectedBlocks.of_gridWords (fixed i)).choose

theorem decodedSelection_allFollowGrid (i : I) : (decodedSelection v fixed i).AllFollowGrid :=
  (SelectedBlocks.of_gridWords (fixed i)).choose_spec

end Family

end BlockTables

end BinaryLane

end Cslib.Circuits.Frontier.ShrinkPacking
