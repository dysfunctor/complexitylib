/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings
-- `encGameFrame`, `encGameStack`, and `encGameReg` (on private structures `GameFrame`,
-- `GameStack`, and `GameReg`) in `InSpace.BitGame` match their former nested `encProd` layouts
-- bit-for-bit.
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitGame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Checker

/-! # Encoding word-preservation tests for `BitGame` and `Counting.Checker` -/

set_option linter.privateModule false

/-! ## Machines/Turing/MultiTape/BitGameEnc.lean -/

section
namespace Turing.MultiTapeTM.ComputableInSpaceWithOutput

example (move : Bool) (ret : Option Bool) :
    encGameFrame ⟨move, ret⟩ = encProd encBool (encSilentOption encBool) (move, ret) := rfl

example (move : Bool) (ret : Option Bool) (moves : List Bool) :
    encGameStack ⟨⟨move, ret⟩, moves⟩ =
      encProd (encProd encBool (encSilentOption encBool)) (encList encBool)
        ((move, ret), moves) := rfl

example (move : Bool) (ret : Option Bool) (moves : List Bool) (u : Unit) :
    encGameReg ⟨⟨⟨move, ret⟩, moves⟩, u⟩ =
      encProd (encProd (encProd encBool (encSilentOption encBool)) (encList encBool)) encUnit
        (((move, ret), moves), u) := rfl

end Turing.MultiTapeTM.ComputableInSpaceWithOutput
end

/-! ## Machines/Turing/MultiTape/CountingCheckerRuntime.lean -/

section
namespace CslibFrontierTests.CountingCheckerRuntime

open Turing.MultiTapeCTM.Checker Turing.MultiTapeTM

-- `encRuntime` agrees bit-for-bit with the former pair encoding.
example {k : ℕ} {State : Type} [Finite State] (r : Runtime k State) :
    encRuntime r =
      encProd encBits (encSilentOption encFiniteConfig) (r.remaining, r.storage) := rfl

end CslibFrontierTests.CountingCheckerRuntime
end
