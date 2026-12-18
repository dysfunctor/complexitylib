/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.Ary.Packed.AssignmentLabels
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Tactic.Space

/-!
# Native assignment-label extraction

The explicit assignment limit pays the binary word from which each child label is sliced.
The counter, stride, requested label width and child index are also runtime binary data. Taking
and dropping prefixes cannot allocate beyond that paid word, even for malformed large widths.
The raw-bit certificate composes directly with the canonical block-label parser.
-/

public section

namespace Cslib.TreeEval.Ary.Packed.AssignmentLabels

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput
open Turing.MultiTapePTM.BlockComputation.Encoding

/-- Binary assignment limit, counter, stride, requested width and child index, in that order;
the first four fields are framed. -/
enc_structure encArgs : Args where
  limit : encNat, counter : encNat, stride : encNat, width : encNat, child : encNat

/-- Extract a child label in native space linear in its actual encoded arguments. The binary
limit pays the source word; binary widths alone cannot allocate a list of their numeric size. -/
theorem label_inSpace : ComputableInSpaceWithOutput label encArgs (encList encBool)
    (fun a => (encArgs a).length) := by
  have := NativeEncode.word_inSpace
  space [label]

/-- The extracted label is available as raw bits for canonical block-label checking. -/
theorem label_bits_inSpace : ComputableInSpaceWithOutput label encArgs encBits
    (fun a => (encArgs a).length) :=
  (budget_comp_linear (f := label) (g := fun l : List Bool => l)
    listToBits label_inSpace).of_enc_eq fun _ => rfl

end Cslib.TreeEval.Ary.Packed.AssignmentLabels
