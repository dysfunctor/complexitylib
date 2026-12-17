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

/-- Over a field with an infinite extension without wire ports, a syntactically multilinear
circuit for the incidence-graph CNF on N inputs has at least 2^(N^δ) gates for some δ > 0
and all sufficiently large graph orders. -/
theorem exists_rpow_le_size_of_not_hasPorts (F K : Type) [Field F] [Field K] [Algebra F K]
    [Infinite K] (hn : ¬HasPorts K) :
    ∃ δ > 0, SMLBound F δ :=
  exists_rpow_le_size_of_bounds F K (Or.inr (noPortsDictionaryBound_of_not_hasPorts K hn))

end IncidenceCNF
end Cslib.Circuits
