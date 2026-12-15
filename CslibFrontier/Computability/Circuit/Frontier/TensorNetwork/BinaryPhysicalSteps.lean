/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryCompressorTables
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshFamily
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGridNetwork

/-!
# Shrinking and refresh identities over a common coefficient field

Choose the shrinking grid and its strict admission slope before choosing the port
order. At each port order the coefficient field realizes both the physical shrinking
expansion and the full refresh expansion on all plans. Extending the field transports
each grouped port contraction, including its zeros for failed selector checks.
-/

public section

namespace Cslib.RotationMap.RefreshTable

open Cslib.Circuits.Frontier SixPartyLayout PortRefresh PartyTensor Finset

variable {V D K F : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {G : RotationMap V D} {base : RefreshTie V → ℕ} [Field K] [Field F]

/-- The complete grouped contraction is preserved by applying a field homomorphism
to the fixed port entries. All width tests and all summation indices stay literal. -/
theorem map_grouped (S : RefreshTable G base K) (φ : K →+* F) (i₀ : D) (old : RefreshTie V → ℕ)
    (u s : ℕ)
    (x : (v : V) → WireEnds tieSrc tieDst old v) (p : V × D → ℕ) :
    φ (S.grouped i₀ old u s x p) = (S.map φ).grouped i₀ old u s x p := by
  classical
  simp only [grouped, map_sum, map_prod]
  refine sum_congr rfl fun z _ => prod_congr rfl fun v _ => ?_
  unfold portMap map
  dsimp only
  split <;> simp

end Cslib.RotationMap.RefreshTable

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan

open RotationMap PartyTensor Finset

variable {K F D : Type} [Field K] [Field F] [Fintype D] [DecidableEq D] {n : ℕ}

/-- Extending the field preserves the full expansion and the old and new energy
bounds for every refresh plan, with the original admission test and table shapes. -/
theorem RefreshExpands.map {G : RotationMap (Fin n) D} {i₀ : D} {d₀ B s : ℕ}
    {S : (z : RefreshTie (Fin n) → Fin (B + 1)) → RefreshTable G (fun a => s * (z a).val) K}
    {rate : ℚ} {A : ℕ} (h : RefreshExpands G i₀ d₀ B s S rate A) (φ : K →+* F) :
    RefreshExpands G i₀ d₀ B s (fun z => (S z).map φ) rate A := by
  classical
  intro X _ P
  obtain ⟨z, hz, fits, eq, energy⟩ := h X P
  refine ⟨z, hz, fits, ⟨?_, energy⟩⟩
  intro out inc
  have hx := congrArg φ (eq out inc)
  simp only [map_prod, map_sum, RefreshTable.map_grouped, tie, apply_ite φ, map_one, map_zero] at hx
  simp only [tie]
  convert! hx using 1

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan

namespace Cslib.Circuits.Frontier.ShrinkPacking

open RotationMap PartyTensor SixPartyLayout PortRefresh.BundlePlan

/-- Simultaneous realization of the exact physical identities, with one field and
fixed tables for every shrinking geometry and refresh plan at this port order. -/
@[expose] def HasJointSteps {𝕜 : Type} [Field 𝕜] (𝒯 : TableFields 𝕜)
    {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
    (S : ShrinkGrid 𝕜) (G : RotationMap (Fin n) D) (i₀ : D)
    (γ H : ℝ) (d₀ : ℕ) : Prop :=
  ∃ (B s e : ℕ) (port : (z : RefreshTie (Fin n) → Fin (B + 1)) →
      RefreshTable G (fun a => s * (z a).val) (𝒯.carrier e))
    (a : (z : Demand → Fin (S.resolution + 1)) →
      EntryIndex (S.shape z).width (fun p => S.power * (z p).val) → 𝒯.carrier e)
    (rate : ℚ) (A : ℕ), 0 < B ∧ 0 < s ∧ 0 < e ∧ 2 * γ * d₀ / Fintype.card D < rate ∧
      (rate : ℝ) < H ∧ S.Solves a ∧ (S.withScalars a).ExpandsAll ∧
      (∀ z, (port z).count ≤ 2 ^ s ∧ (port z).Represents) ∧
      RefreshExpands G i₀ d₀ B s port rate A

/-- Under the ports hypothesis, the shrinking grid and restored degree are
fixed before the port order. At every order a common coefficient field supports the physical
identities and admitted width tests for both steps. -/
theorem exists_binary_joint_family {𝕜 : Type} [Field 𝕜] (𝒯 : TableFields 𝕜)
    (h : HasPorts 𝕜) :
    ∃ S : ShrinkGrid 𝕜, 0 < S.resolution ∧ 0 < S.power ∧
      (31 / 16 : ℝ) < S.rate ∧ S.rate < 2 ∧ (∀ z, (S.shape z).count ≤ 2 ^ S.power) ∧
      ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (i₀ : D) (d k : ℕ) (γ H : ℝ),
        Fintype.card D = 2 ^ d ∧ 4 ≤ 2 ^ k ∧ 1 + Fintype.card D ≤ 2 ^ k ∧ 0 < γ ∧
        H = 2 * γ * (2 ^ k : ℕ) / Fintype.card D + 1 ∧ ∀ r : ℕ,
          ∃ G : RotationMap (Fin (2 ^ (r + 3))) D, G.toSimpleGraph.Connected ∧
            (∀ j i, G.neighbor j i ≠ j) ∧ HasJointSteps 𝒯 S G i₀ γ H (2 ^ k) := by
  classical
  obtain ⟨S, hB, hs, hr, hr', hsize, hsolve, portable⟩ :=
    ShrinkGrid.exists_portable 𝕜 (H := 2) (by norm_num)
  obtain ⟨D, _, _, i₀, d, k, γ, H, hcard, hk, hfit, hγ, hH, family⟩ :=
    h.exists_binary_refresh_family 𝒯
  refine ⟨S, hB, hs, hr, by exact_mod_cast hr', hsize,
    D, ‹Fintype D›, ‹DecidableEq D›, i₀, d, k, γ, H, hcard, hk, hfit, hγ, hH, fun r => ?_⟩
  obtain ⟨G, conn, loopless, B, s, n, P, rate, A, hB', hs', _, hlo, hhi, base, expand⟩ := family r
  obtain ⟨e, he, φ, a, ha, hp⟩ := exists_binary_compressor_tables 𝒯 S.shape
    (fun z p => S.power * (z p).val) (fun z => ⟨S.scalar z, hsolve z⟩)
    (fun z p => s * (z p).val) P (fun z => (base z).2)
  exact ⟨G, conn, loopless, B, s, e, fun z => (P z).map φ, a, rate, A, hB', hs', he,
    hlo, hhi, ha, portable _ a ha, fun z => ⟨(base z).1, hp z⟩, expand.map φ⟩

end Cslib.Circuits.Frontier.ShrinkPacking
