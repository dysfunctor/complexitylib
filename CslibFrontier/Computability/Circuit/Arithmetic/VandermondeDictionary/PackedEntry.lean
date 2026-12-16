/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.PackedLabel
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.PackingScales

/-!
# The common packed Boolean tensor

[OpenAI2026HamiltonianPermanent, Theorem 11.2] gives one Boolean tensor that depends only on
the dimension `d` and the width `w`, not on the coefficient field or the placement. Its proof
takes `q = ⌈w / m²⌉` slots, block length `m ^ 3` and grid half-width `500 * m`, where
`m = ⌈log₂ d⌉`. The tensor here has these parameters. Two choices are made in this
formalization rather than taken from the paper: each party has `2 ^ (64 * w)` rows, and the
retention threshold is `4 * w`. Each row is read as a natural-number label in the mixed-radix
format of `indexedPackedEntry`.

## Main definitions

* `commonPackedEntry` is this tensor. Its interface lemma `commonPackedEntry_eq_indexed`
  evaluates it as `indexedPackedEntry` at the first party with the parameters
  `packingSlots w m`, `m ^ 3`, `500 * m` and `4 * w`, where `m = ⌈log₂ d⌉`. The file has no
  other results.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 11][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

open Cslib.PartyTensor.RowLetters

/-- The Boolean tensor of the packing witness at dimension `d` and width `w`: the indexed
packed entry at the first party, with `m = ⌈log₂ d⌉` fixing the slot count `packingSlots w m`,
the block length `m ^ 3`, the grid half-width `500 * m` and the retention threshold `4 * w`.
With no parties (`d = 0`) it is `false`. Callers use it only at large `d`, since the witness
statements are eventual in `d`. -/
def commonPackedEntry {d w : ℕ} (y : Fin d → Fin (2 ^ (64 * w))) : Bool :=
  if h : 0 < d then
    let m := Nat.clog 2 d
    indexedPackedEntry ⟨0, h⟩ (packingSlots w m) (m ^ 3) (500 * m) (4 * w) fun i => (y i).val
  else false

/-- At a positive dimension, `commonPackedEntry` is `indexedPackedEntry` at the first party with
the parameters fixed by the dimension and width. -/
theorem commonPackedEntry_eq_indexed {d w : ℕ} [NeZero d]
    (y : Fin d → Fin (2 ^ (64 * w))) :
    let m := Nat.clog 2 d
    commonPackedEntry y = indexedPackedEntry 0 (packingSlots w m) (m ^ 3) (500 * m) (4 * w)
      (fun i => (y i).val) :=
  dite_eq_left_of_eq_true (eq_true (NeZero.pos d))

end Cslib.Circuits
