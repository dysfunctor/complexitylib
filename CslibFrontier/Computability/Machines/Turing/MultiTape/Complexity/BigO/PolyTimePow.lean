/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds

/-!
# Polynomial-exponent `ComputableInOWithOutput` bounds from `ComputableInPolyTime`

Provides `Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO_pow`, packaging the two-step
reduction from `ComputableInPolyTime` through `exists_degree` and `ComputableInDegree.inO` into a
single uniform exponent `d` with time and space bounds `O((|encIn x| + 1) ^ d)`.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO_pow`: every polynomial-time
  computation admits `ComputableInOWithOutput` bounds `((encIn x).length + 1) ^ d`.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Every polynomial-time computation has charged time and space bounds `O((|encIn x| + 1) ^ d)`
for a single natural exponent `d`. -/
theorem exists_computableInO_pow {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f encIn encOut) :
    ∃ d, ComputableInOWithOutput f encIn encOut
      (fun x => ((encIn x).length + 1) ^ d) (fun x => ((encIn x).length + 1) ^ d) := by
  obtain ⟨d, _, h⟩ := hf.exists_degree
  exact ⟨d, h.inO⟩

end Turing.MultiTapeTM.ComputableInPolyTime
