/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.AmbientConeBound
public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.AllCharacteristics
public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.SingleCycle
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.FieldPriceClass

/-!
# Incidence CNF over an infinite extension field without wire ports

For the library's field-specific wire-price predicate, the absence of ports gives the
Section 9 dictionary bound and hence the arithmetic circuit lower bound for the
incidence-graph CNF of [Anonymous2026MonotoneCNF]. The extension field supplies the
Vandermonde labels, and the circuit itself may be over any subfield.
-/

public section

namespace Cslib.Circuits

open Cslib.PartyTensor

/-- The field's own class of complete CAT(0) price spaces supplies the dictionary bound
when the field has no wire ports. -/
theorem noPortsDictionaryBound_of_not_hasPorts (K : Type) [Field K] [Infinite K]
    (hn : ¬HasPorts K) : NoPortsDictionaryBound K :=
  noPortsDictionaryBound_of_memberPrices (fieldPriceClass K)
    (fieldPriceClass_isometryInvariant K) (fieldPriceClass_closedUnderUltralimits K)
    (fun hp => hn ((hasPorts_iff_fieldPriceClass K).mpr hp)) (fun _ _ hY => hY.2)

namespace IncidenceCNF

end IncidenceCNF
end Cslib.Circuits
