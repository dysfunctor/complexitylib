/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.LayerSampler
import CslibFrontier.Probability.KWiseIndependent.Polynomial

/-!
# Layers sampled by the polynomial hash over a field of size `2^L`

Over a finite field `F` with `|F| = 2^L`, the seeds are the coefficient vectors `Fin (2r) → F` of
the `2r`-wise independent polynomial hash family
(`Cslib.Probability.isKWiseIndependentHash_polynomialHash`), so there are `2^(2rL)` seeds. The
coordinates are embedded into `F` along a fixed enumeration, and layer `k` keeps the coordinates
whose hash value has index below `2^(L - k)` (`dyadicSel`). This instantiates
`dens_layerPoly_ne_le` with a concrete short-seed sampler (`dens_polyHashLayerPoly_ne_le`), as in
the proof of [Chen, Tal, Wang, Lemma 5.1][ChenTalWang2026].

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.polyHashLayer`

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.dens_polyHashLayerPoly_ne_le`

## References

* [L. Chen, A. Tal, Y. Wang, *ECCC TR26-039*, Lemma 5.1][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset MvPolynomial Cslib.BitString Cslib.BitString.PartialAssignment Cslib.Probability

variable {F : Type*} [Fintype F] {m : ℕ}

/-- Selector set `k`: the elements of `F` whose index in a fixed enumeration is below
`2^(L - k)`. -/
private noncomputable def dyadicSel (F : Type*) [Fintype F] (L k : ℕ) : Finset F :=
  {y | ((Fintype.equivFin F y : Fin (Fintype.card F)) : ℕ) < 2 ^ (L - k)}

private theorem card_dyadicSel (L : ℕ) (hF : Fintype.card F = 2 ^ L) (k : ℕ) :
    #(dyadicSel F L k) = 2 ^ (L - k) := by
  have h : (dyadicSel F L k).map (Fintype.equivFin F).toEmbedding =
      univ.filter (fun i : Fin (Fintype.card F) => (i : ℕ) < 2 ^ (L - k)) := by
    ext i
    simp only [dyadicSel, mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hi
      exact ⟨(Fintype.equivFin F).symm i, by simpa using hi, by simp⟩
  rw [← card_map (Fintype.equivFin F).toEmbedding, h, Fin.card_filter_val_lt, hF]
  exact min_eq_right (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le L k))

/-- The coordinates `Fin m` embedded into `F` along the fixed enumeration. -/
private noncomputable def enumEmbedding (F : Type*) [Fintype F] (hm : m ≤ Fintype.card F) :
    Fin m ↪ F :=
  (Fin.castLEEmb hm).trans (Fintype.equivFin F).symm.toEmbedding

variable [Field F] [DecidableEq F]

/-- Layer `k` sampled by the coefficient vector `c` of the polynomial hash. -/
noncomputable def polyHashLayer (L r : ℕ) (hm : m ≤ Fintype.card F) (c : Fin (2 * r) → F)
    (k : ℕ) : Finset (Fin m) :=
  sampledLayer (enumEmbedding F hm) (dyadicSel F L) polynomialHash c k

open Classical in
/-- **List approximation with the polynomial-hash sampler, explicit error.** Over a field with
`|F| = 2^L`, `K ≤ L`, with `2^(2rL)` seeds: for `x` in the subcube `ρ` with free coordinates `J`
and `|J| / 2^K ≤ 2w/3`, the fraction of seeds on which some output differs from `1hotSUM(x)` is
at most `(K + 1) · r (r² max(|J|, 1) / (w/3)²)^r`. -/
theorem dens_polyHashLayerPoly_ne_le (L r K : ℕ) (hF : Fintype.card F = 2 ^ L) (hKL : K ≤ L)
    (hr : 1 ≤ r) (hm : m ≤ Fintype.card F) (ρ : PartialAssignment (Fin m)) (x : BitString m)
    (hx : ρ.Agrees x) (w : ℕ) (hw : 0 < w) (hμ : (#ρ.free : ℝ) / 2 ^ K ≤ 2 * w / 3) :
    (dens {c : Fin (2 * r) → F | ∃ s, eval (fun i => bitVal (ZMod 2) (x i))
        (layerPoly (polyHashLayer L r hm c) (subcubeAdvice (polyHashLayer L r hm c) ρ K) w K K s)
          ≠ if weight x = s then 1 else 0} : ℝ) ≤
      (K + 1) * (r * (r ^ 2 * max (#ρ.free : ℝ) 1 / ((w : ℝ) / 3) ^ 2) ^ r) := by
  refine dens_layerPoly_ne_le hr (isKWiseIndependentHash_polynomialHash (2 * r))
    (enumEmbedding F hm) (dyadicSel F L) (fun k hk => ?_) ρ x hx w hw hμ
  rw [card_dyadicSel L hF k, hF]
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
    Nat.sub_add_cancel (hk.trans hKL)]

end Cslib.Circuits.Boolean.ChenTalWang
