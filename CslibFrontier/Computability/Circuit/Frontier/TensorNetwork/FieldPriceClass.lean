/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SpectralPorts
public import CslibFrontier.Foundations.Geometry.CAT0.FiniteTables
public import CslibFrontier.Probability.LampChart.LampClass

/-!
# The Hadamard class of tensor wire-price metrics over a field

Field wire-price metrics are closed under pullback, positive rescaling and pointwise
limits. These facts give the geometric closure properties of the class of complete
CAT(0) price spaces. Testing its nonempty members gives exactly the native field
ports condition.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 2 and 6][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.PartyTensor

open Filter CAT0 Probability.LampChart

variable {K : Type} [Field K]

/-- A pointed ultralimit of field wire-price metrics is a field wire-price metric. -/
theorem isPrice_ultralimit {I : Type} (ω : Ultrafilter I) {X : I → Type}
    [∀ i, MetricSpace (X i)] (o : ∀ i, X i) (h : ∀ i, IsPrice K (dist : X i → X i → ℝ)) :
    IsPrice K (dist : Ultralimit ω o → Ultralimit ω o → ℝ) := by
  choose f hf using (Ultralimit.mk_surjective (ω := ω) (o := o))
  apply isPrice_of_tendsto (l := (ω : Filter I))
    (d := fun i x y => dist ((f x).val i) ((f y).val i))
  · intro x y
    simpa only [hf] using Ultralimit.tendsto_dist_mk (f x) (f y)
  · exact Eventually.of_forall fun i => (h i).comp (fun x => (f x).val i)

/-- All complete CAT(0) metric spaces whose distances are tensor wire prices over
the field, with the closure operations of a Hadamard class. -/
@[expose] def fieldPriceClass (K : Type) [Field K] : HadamardClass where
  Mem X _ := CompleteCAT0Space X ∧ IsPrice K (dist : X → X → ℝ)
  cat0 _ _ h := h.1
  rescale X _ c _ h := by
    let := h.1
    refine ⟨inferInstance, ?_⟩
    exact (h.2.smul (Fact.out : 0 < c).le).comp (Rescaled.val (c := c))
  convex X _ S h hs hm := by
    let := h.1
    refine ⟨{ toCompleteSpace := hs.completeSpace_coe
              exists_mid := fun x y => ?_ }, h.2.comp (Subtype.val : S → X)⟩
    obtain ⟨m, hmS, hmp⟩ := hm x x.property y y.property
    exact ⟨⟨m, hmS⟩, fun z => hmp z.val⟩
  ultralimit X _ o h := by
    let (i : ℕ) : CompleteCAT0Space (X i) := (h i).1
    exact ⟨Ultralimit.completeCAT0Space_of_complete,
      isPrice_ultralimit _ o fun i => (h i).2⟩

/-- The field price class is closed under every pointed ultralimit. -/
theorem fieldPriceClass_closedUnderUltralimits (K : Type) [Field K] :
    (fieldPriceClass K).ClosedUnderUltralimits := by
  intro I ω X _ o h
  let (i : I) : CompleteCAT0Space (X i) := (h i).1
  exact ⟨Ultralimit.completeCAT0Space_of_complete, isPrice_ultralimit ω o fun i => (h i).2⟩

/-- Membership in the field price class is invariant under isometric equivalence. -/
theorem fieldPriceClass_isometryInvariant (K : Type) [Field K] :
    (fieldPriceClass K).IsometryInvariant := by
  intro X Y _ _ e h
  obtain ⟨cX, hx⟩ := h
  refine ⟨{ toCompleteSpace := e.completeSpace_iff.mp inferInstance
            exists_mid := fun a b => ?_ }, ?_⟩
  · obtain ⟨m, hm⟩ := CompleteCAT0Space.exists_mid (e.symm a) (e.symm b)
    refine ⟨e m, fun z => ?_⟩
    simpa only [← e.symm.dist_eq z (e m), ← e.symm.dist_eq z a,
      ← e.symm.dist_eq z b, ← e.symm.dist_eq a b, e.symm_apply_apply] using hm (e.symm z)
  · simpa only [e.symm.dist_eq] using hx.comp e.symm

/-- The tensor field and the class of its nonempty Hadamard price spaces have the
same port graphs and constants. -/
theorem hasPorts_iff_fieldPriceClass (K : Type) [Field K] :
    HasPorts K ↔ RotationMap.HasPorts (fun i : Member (fieldPriceClass K) => i.Y) := by
  rw [hasPorts_iff_metricPorts.{0} K]
  constructor <;> rintro ⟨D, dD, nD, b, hb, h⟩ <;> refine ⟨D, dD, nD, b, hb, fun n => ?_⟩
  · obtain ⟨V, fV, nV, G, hv, hG⟩ := h n
    refine ⟨V, fV, nV, G, hv, fun i => ?_⟩
    exact hG { Carrier := i.Y, cat0 := i.mem.1, isPrice := i.mem.2 }
  · obtain ⟨V, fV, nV, G, hv, hG⟩ := h n
    refine ⟨V, fV, nV, G, hv, fun X f => ?_⟩
    let i : Member (fieldPriceClass K) :=
      ⟨X.Carrier, ⟨X.cat0, X.isPrice⟩, ⟨f (Classical.arbitrary V)⟩⟩
    exact hG i f

end Cslib.PartyTensor
