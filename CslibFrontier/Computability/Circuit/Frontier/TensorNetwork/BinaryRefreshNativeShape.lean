/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRefreshScalarKey
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshPortTemplate

/-!
# The fixed native register shape of a selected port template

All chosen refresh terms on the same physical graph use the same incident,
full-width and scalar-coordinate arities. Their native register dimensions
therefore fit a fixed dispatch program, even when the table and radix vary.
-/

@[expose] public section

namespace Cslib.RotationMap.PortTemplate

open Finset PartyTensor NativeRefreshScalar

variable {n : ℕ} {D K : Type} {G : RotationMap (Fin n) D}
  {old : RefreshTie (Fin n) → ℕ} {announced : Fin n × D → ℕ}
  (T : G.PortTemplate old announced K)

/-- The finite cardinality used by the template agrees with the fixed graph's cardinality. -/
theorem card_slots [Fintype D] : (letI := T.finite; Fintype.card D) = Fintype.card D := by
  have same : T.finite = (inferInstance : Fintype D) := Subsingleton.elim _ _
  exact congrArg (@Fintype.card D) same

/-- Number the actual incident arcs of the port in fixed outgoing/incoming order. -/
noncomputable def incidentOrder (v : Fin n) (loopless : ∀ i, G.neighbor v i ≠ v) :
    Fin (letI := T.finite; 2 * Fintype.card D) ≃ G.PortArcs v := by
  letI := T.finite
  let order := (Fintype.equivFin (D ⊕ D)).symm.trans (G.portArcNumbers v loopless)
  have card : 2 * Fintype.card D = Fintype.card (D ⊕ D) := by
    rw [Fintype.card_sum, two_mul]
  exact (finCongr card).trans order

/-- Number the complete public arc-width vector of the restored graph. -/
noncomputable def arcOrder : Fin (letI := T.finite; n * Fintype.card D) ≃ (Fin n × D) := by
  letI := T.finite
  exact (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin D).symm))

/-- The static coordinate order covers both ends of every tie layer and every incident arc. -/
noncomputable def coordinateOrder (v : Fin n) (loopless : ∀ i, G.neighbor v i ≠ v) :
    Fin (letI := T.finite; 4 * n + 2 * Fintype.card D) ≃ Coordinate (G := G) v := by
  letI := T.finite
  let names := (Fin 2 × (Fin n ⊕ Fin n)) ⊕ (D ⊕ D)
  let equiv : names ≃ Coordinate (G := G) v :=
    Equiv.sumCongr (tieEndNumbers v) (G.portArcNumbers v loopless)
  have count : 4 * n + 2 * Fintype.card D = Fintype.card names := by
    simp only [names, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  exact (finCongr count).trans ((Fintype.equivFin names).symm.trans equiv)

/-- The selected base table's radix and record order use the physical port's fixed arity. -/
noncomputable def nativeShape (v : Fin n) (loopless : ∀ i, G.neighbor v i ≠ v) :
    Shape T.table v (letI := T.finite; 4 * n + 2 * Fintype.card D) where
  bits := by
    letI := T.finite
    exact max (univ.sup T.base) (T.table.bound)
  order := T.coordinateOrder v loopless
  tie_fits a := (le_sup (s := univ) (f := T.base) (mem_univ a)).trans (le_max_left ..)
  arc_fits i e := by
    let : Fintype D := T.finite
    have cell : T.table.width i e ≤ univ.sup (T.table.width i) :=
      le_sup (s := univ) (mem_univ e)
    have table : univ.sup (T.table.width i) ≤ T.table.bound :=
      le_sup (s := univ) (f := fun j => univ.sup (T.table.width j)) (mem_univ i)
    exact (cell.trans table).trans (le_max_right ..)

end Cslib.RotationMap.PortTemplate
