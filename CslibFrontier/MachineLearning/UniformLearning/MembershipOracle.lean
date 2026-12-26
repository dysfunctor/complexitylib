/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Languages.Probabilistic.Oracle.Run

/-!
# Membership queries on Boolean functions with binary word requests

The same one-bit reply convention is used by learning algorithms and distinguishers.
-/

public section

namespace Cslib.MachineLearning.UniformLearning

variable {n : ℕ}

/-- The membership oracle of `f`: a request word `w` is answered by the one-bit word `[f x]`,
where `x` is `w` truncated or padded with `false` to `n` bits. -/
@[expose] def membershipOracle (f : BooleanFunction n) (request : Unit × List Bool) :
    ProbComp (List Bool) :=
  pure [f (BitString.ofList n request.2)]

end Cslib.MachineLearning.UniformLearning
