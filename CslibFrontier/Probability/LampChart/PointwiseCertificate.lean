/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.PointwiseCertificate
public import CslibFrontier.Probability.LampChart.ProductTheorem
import CslibFrontier.Probability.MarkovChain.LampPlacement

/-!
# The pointwise supplier certificate in an ambient class without ports

The product subclass from [OpenAI2026HamiltonianPermanent, Theorem 6.1] supplies the powers
needed to symmetrize the suppliers. Its lamp placements come from Lemma 7.3 and its tangent
cones from Section 7.4. The resulting centered sites and suppliers in the pointwise certificate
of [Anonymous2026MonotoneCNF, Theorem 17] belong to the original Hadamard class.
-/

public section

open Real Finset Cslib.CAT0 Cslib.Placement

namespace Cslib.Probability.LampChart.LampClass

private theorem digitLampPlacement (M : LampClass) :
    LampPlacement M.Mem (1 / (72 * 10 ^ 13)) (72 * 10 ^ 13) := by
  intro B r d L _ Adj _ c hB hr hd hsymm hcs hconn hc _ hkraft
  have : Nonempty (Member M.toHadamardClass) := M.nonempty
  have : ∀ i : Member M.toHadamardClass, Nonempty i.Y := fun i => i.ne
  have hlog : logb 2 (Fintype.card (Fin (B * r) → Fin d) : ℝ) = B * (r * logb 2 d) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [Real.logb_pow]
    push_cast
    ring
  have hN : 72 * 10 ^ 13 * (r * logb 2 d) ≤
      logb 2 (Fintype.card (Fin (B * r) → Fin d) : ℝ) := by
    rw [hlog]
    apply mul_le_mul_of_nonneg_right (by exact_mod_cast hB)
    have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    exact mul_nonneg (Nat.cast_nonneg _) (logb_nonneg one_lt_two hd1)
  have hne : ∃ u v, Adj u v := by
    let u : (Fin (B * r) → Fin d) × Option L := (fun _ => ⟨0, by omega⟩, none)
    let v : (Fin (B * r) → Fin d) × Option L := (fun _ => ⟨1, by omega⟩, none)
    have huv : u ≠ v := by
      intro he
      have hbr : 0 < B * r := Nat.mul_pos (by omega) hr
      have h := congrArg (fun x => (x.1 ⟨0, hbr⟩).val) he
      exact Nat.zero_ne_one h
    rcases (hconn u v).cases_tail with h | ⟨w, _, hw⟩
    · exact (huv h.symm).elim
    · exact ⟨w, v, hw⟩
  obtain ⟨k, z, hz, hsum⟩ := MarkovChain.Lamp.exists_lampPlacement
    (X := fun i : Member M.toHadamardClass => i.Y) M.noPorts M.scale M.prod
    (fun g : Fin (B * r) → Fin d => (g, (none : Option L)))
    (fun _ _ h => (Prod.mk.inj h).1) Adj c hsymm (fun u v _ => hcs u v) hne hc
    (fun u => by linarith [hkraft u]) hN
  refine ⟨k.Y, inferInstance, z, k.mem, hz, ?_⟩
  rw [hlog] at hsum
  convert hsum using 1
  ring

/-- The product class supplies all geometric inputs of the pointwise certificate. -/
private noncomputable def toLampSources (M : LampClass) : LampSources where
  Mem := M.Mem
  cat0 := M.cat0
  pow := fun Y _ G _ hY => M.pi G (fun _ => Y) fun _ => hY
  c₀ := 1 / (72 * 10 ^ 13)
  c₀_pos := by norm_num
  B₀ := 72 * 10 ^ 13
  lampPlacement := digitLampPlacement M
  tangent := fun _ _ hY o => M.exists_tangentCone hY o

end Cslib.Probability.LampChart.LampClass

namespace Cslib.CAT0.HadamardClass

open Cslib.Probability.LampChart

/-- The pointwise supplier certificate for every isometry-invariant Hadamard class closed under
pointed ultralimits and without ports. The product theorem gives the class in which all
suppliers and sites can be constructed simultaneously. -/
theorem exists_pointwiseCertificate_of_not_hasPorts (M : HadamardClass) (hi : M.IsometryInvariant)
    (hu : M.ClosedUnderUltralimits) (hn : ¬RotationMap.HasPorts fun i : Member M => i.Y) :
    ∃ cstar > 0, ∃ c > 0, ∃ C > 0, ∀ α η Cη : ℝ, 0 < α → 0 < η → α + η < cstar →
      ∀ᶠ d : ℕ in Filter.atTop, ∀ (D : Type) [Fintype D] (S : D → Finset (Fin d)),
        (∃ f, (S f).Nonempty) → (∀ f, ((S f).card : ℝ) ≤ (d : ℝ) ^ α) →
        logb 2 (Fintype.card D) ≤ Cη * (d : ℝ) ^ η →
        ∃ (Cn : Type) (_ : MetricSpace Cn) (K : EuclideanCone Cn) (u : Fin d → Cn) (Z : D → Cn),
          M.Mem Cn ∧ (∀ i, dist K.tip (u i) = 1) ∧ K.Centered u ∧
          (∀ f, dist K.tip (Z f) ^ 2 ≤ C * log (2 * d * Fintype.card D)) ∧
          ∀ f, ∀ i ∈ S f, c * √(log (2 * d)) ≤ pairing K.tip (u i) (Z f) := by
  obtain ⟨L, hL, _, _⟩ := M.exists_product_subclass hi hu hn
  obtain ⟨cstar, hcstar, c, hc, C, hC, cert⟩ :=
    exists_certificate_eventually_of_lampSources L.toLampSources
  refine ⟨cstar, hcstar, c, hc, C, hC, fun α η Cη hα hη hsum => ?_⟩
  filter_upwards [cert α η Cη hα hη hsum] with d hd
  intro D _ S hne hsize hcard
  obtain ⟨Cn, _, K, u, Z, hCn, hrest⟩ := hd D S hne hsize hcard
  exact ⟨Cn, inferInstance, K, u, Z, hL hCn, hrest⟩

end Cslib.CAT0.HadamardClass
