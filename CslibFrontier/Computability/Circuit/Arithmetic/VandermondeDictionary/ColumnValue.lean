/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.ColumnSector
public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.Packing
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierTransport

/-!
# Two coordinate descriptions of the matrix exterior value

At each positive copy count and degree, the corresponding nonzero sectors have equal spectral
prices. Taking their suprema identifies the matrix exterior value used in Section 11 with
the placed value of its column spans from Section 8 [OpenAI2026HamiltonianPermanent].
-/

public section

open Finset Cslib.PartyTensor Cslib.SubspaceExpr Cslib.SubspaceExpr.AdditiveSupplierValue

namespace Cslib.Circuits

variable {K X : Type} [Field K] [PseudoMetricSpace X] [DecidableEq X] {n k : ℕ}
  [Nonempty (Fin n)]

/-- For spanning columns the supremum over Boolean words equals the real supplier value
of the column spans. Spanning gives a nonempty family of nonzero sector scores. -/
theorem matrixExteriorValue_eq_supplierValue (S : SpectralSpace K X)
    (C : Matrix (Fin k) (Fin n) K) (hC : ⨆ i, colSub C i = ⊤)
    (y : Fin n → X) (θ : Fin n → ℝ) :
    exteriorValue S.toPricedSpace C y θ =
      (S.supplierValue (colSub C) (fun i => (y i, θ i)) : EReal) := by
  classical
  let A := colSub C
  let F := S.point y
  let r := S.delta (univ.image y)
  rw [S.supplierValue_eq_enumeration (Equiv.refl _)]
  change _ = (supplierExteriorValue A F r θ : EReal)
  have he := supplierSector_equiv_exteriorSector C
  have hprice (w : SupplierSectorIndex A) :
      S.toPricedSpace.price y (exteriorSector C w.copies w.degree) =
        r * Real.log (F w.tensor) := by
    exact S.toPricedSpace.price_congr y (he w.copies w.degree).symm
  apply le_antisymm
  · refine exteriorValue_le fun h hh p x hx => ?_
    let w : SupplierSectorIndex A :=
      ⟨h, hh, p, ((CoveredBy.single (he h p).2).exists_entry_ne_zero hx).choose_spec⟩
    apply EReal.coe_le_coe
    exact (show _ = w.score F r θ from congrArg
      (fun a : ℝ => (a + ∑ i, θ i * (p i : ℝ)) / h) (hprice w)).le.trans
      (w.score_le_value A F θ)
  · by_contra! hlt
    obtain ⟨t, ht, htv⟩ := EReal.exists_between_coe_real hlt
    have := SupplierSectorIndex.nonempty_of_spanning hC
    apply (EReal.coe_lt_coe_iff.mp htv).not_ge
    apply ciSup_le
    intro w
    have hn := ((CoveredBy.single (he w.copies w.degree).1).exists_entry_ne_zero
      w.nonzero.choose_spec).choose_spec
    have hle : ((w.score F r θ : ℝ) : EReal) ≤ exteriorValue S.toPricedSpace C y θ := by
      refine le_trans ?_ (le_exteriorValue S.toPricedSpace C y θ w.copies_pos hn)
      rw [hprice w]
      exact le_rfl
    exact EReal.coe_le_coe_iff.mp (hle.trans ht.le)
end Cslib.Circuits
