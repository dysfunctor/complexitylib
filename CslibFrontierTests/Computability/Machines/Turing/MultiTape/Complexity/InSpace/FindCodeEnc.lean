/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Private encoding symbols read: `FindCodeIn`, `encFindCodeIn`.
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FindCode

/-!
# FindCode InSpace Private Encoding Layout Tests

Checks the `enc_structure` wire layout of the private encoding helper in
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FindCode`:
`FindCodeIn` (`encFindCodeIn`, bit-for-bit identical to
`encProd encC (encProd encNat encNat)`).
-/

namespace CslibFrontierTests.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FindCodeEnc

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

example {C : Type} (encC : C ↪ List Bool) (ctx : C) (start count : ℕ) :
    encFindCodeIn C encC ⟨ctx, start, count⟩ =
      encProd encC (encProd encNat encNat) (ctx, (start, count)) :=
  rfl

end CslibFrontierTests.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FindCodeEnc
