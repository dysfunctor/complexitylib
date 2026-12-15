/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockRouting
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPhysicalSteps
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.CompressorBlockEnergy
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPhysicalEnergy

/-!
# Degree choices for one binary compressor block

The refresh multiplier and the physical shrinking factor determine the number of
shrinking steps. Each output exponent can then meet the physical energy and slot
requirements of its predecessor. The last exponent selects the actual port graph
and the coefficient field in which every step expands.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open PartyTensor SixPartyLayout Geometry.BundleOrder RotationMap Finset

/-- Total position divisor through the first shrinking steps of a block. -/
def packingProduct (degree : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 =>
    let d := 2 ^ degree i
    packingProduct degree i * (2 ^ (2 * d + 1) * d)

/-- The physical routing tree has exactly the position divisor for the chosen degree schedule. -/
theorem divisor_degree_list (degree : ℕ → ℕ) (s : ℕ) :
    BinaryLane.divisor ((List.range s).map degree) = packingProduct degree s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [List.range_succ, List.map_append, BinaryLane.divisor_append, ih,
      List.map_cons, List.map_nil, BinaryLane.divisor, Nat.mul_one, packingProduct]

/-- The exact position relation at every step multiplies along the whole block. -/
theorem positions_eq_mul_packingProduct (degree P : ℕ → ℕ) (s : ℕ)
    (step : ∀ i < s, let d := 2 ^ degree i
                     P i = P (i + 1) * (2 ^ (2 * d + 1) * d)) :
    P 0 = P s * packingProduct degree s := by
  induction s with
  | zero => simp [packingProduct]
  | succ s ih =>
    calc
      P 0 = P s * packingProduct degree s := ih (fun i hi => step i (by omega))
      _ = P (s + 1) * packingProduct degree (s + 1) := by
        rw [step s (by omega), packingProduct]
        dsimp only
        ac_rfl

/-- Any nonempty block divides positions by a factor strictly greater than two. -/
theorem two_lt_packingProduct (degree : ℕ → ℕ) {s : ℕ} (hs : 0 < s) :
    2 < packingProduct degree s := by
  have pos (i : ℕ) : 0 < packingProduct degree i := by
    induction i with
    | zero => exact Nat.zero_lt_one
    | succ i ih => simp only [packingProduct]; positivity
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  let d := 2 ^ degree i
  have hd : 0 < d := by dsimp [d]; positivity
  have hp : 2 ^ 2 ≤ 2 ^ (2 * d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact (by norm_num : 2 < 2 ^ 2) |>.trans_le (hp.trans
    ((Nat.le_mul_of_pos_right _ hd).trans (Nat.le_mul_of_pos_left _ (pos i))))

/-- Choose a chain starting at the restored degree. At every link the actual padded
graphs satisfy the physical bound and every supply edge gets at least one slot. -/
private theorem choose_degrees (rate : ℚ) (A : ℕ) (ρ : ℝ) (k : ℕ)
    (threshold : ∀ d : ℕ, 0 < d → ∃ t : ℕ, ∀ j ≥ t, ∃ C : ℝ, 0 ≤ C ∧
      PhysicalBound rate A ρ C d j) :
    ∃ degree : ℕ → ℕ, degree 0 = k ∧ ∀ i, 3 ≤ degree (i + 1) ∧
      let d := 2 ^ degree i
      let j := degree (i + 1)
      (∀ e, 0 < slotCount (2 ^ (2 * d + 1) * d) d (2 ^ j) e) ∧
      ∃ C : ℝ, 0 ≤ C ∧ PhysicalBound rate A ρ C d j := by
  classical
  have next (i : ℕ) :
      ∃ j : ℕ, 3 ≤ j ∧
        (∀ e, 0 < slotCount (2 ^ (2 * 2 ^ i + 1) * 2 ^ i) (2 ^ i) (2 ^ j) e) ∧
        ∃ C : ℝ, 0 ≤ C ∧ PhysicalBound rate A ρ C (2 ^ i) j := by
    let d := 2 ^ i
    have hd : 0 < d := by dsimp [d]; positivity
    obtain ⟨a, ha⟩ := threshold d hd
    obtain ⟨b, hb⟩ := exists_output_exponent
      (K := 2 ^ (2 * d + 1) * d) (by positivity) hd (δ := 1 / 2) (by norm_num)
    let j := max 3 (max a b)
    refine ⟨j, le_max_left .., fun e => (hb j ?_ 1 zero_lt_one e).2.1, ha j ?_⟩ <;>
      dsimp [j] <;> omega
  choose f hf using next
  let degree (i : ℕ) : ℕ := Nat.rec k (fun _ x => f x) i
  exact ⟨degree, rfl, fun i => hf (degree i)⟩

/-- The block length, consecutive degrees, and common coefficient field exist under
the ports hypothesis. The shrink and refresh multipliers compose to at most one quarter.
The strictly positive slot counts and the actual physical estimates apply to each step. -/
theorem exists_binary_block_degrees {𝕜 : Type} [Field 𝕜] (𝒯 : TableFields 𝕜)
    (h : HasPorts 𝕜) :
    ∃ (S : ShrinkGrid 𝕜) (D : Type) (_ : Fintype D)
      (_ : DecidableEq D) (i₀ : D) (s : ℕ) (degree : ℕ → ℕ) (γ H ρ C : ℝ),
      0 < S.resolution ∧ 0 < S.power ∧ (∀ z, (S.shape z).count ≤ 2 ^ S.power) ∧
      0 < s ∧ 4 ≤ 2 ^ degree 0 ∧ 1 + Fintype.card D ≤ 2 ^ degree 0 ∧
      0 < γ ∧ 0 < ρ ∧ ρ < 1 ∧ ((2 ^ degree 0 : ℕ) + 2 * H) * ρ ^ s ≤ 1 / 4 ∧
      2 < packingProduct degree s ∧ 0 ≤ C ∧
      (∀ i < s,
        let d := 2 ^ degree i
        let j := degree (i + 1)
        (∀ e, 0 < slotCount (2 ^ (2 * d + 1) * d) d (2 ^ j) e) ∧
          PhysicalBound S.rate S.allowance ρ C d j) ∧
      ∃ G : RotationMap (Fin (2 ^ degree s)) D, G.toSimpleGraph.Connected ∧
        (∀ j i, G.neighbor j i ≠ j) ∧ HasJointSteps 𝒯 S G i₀ γ H (2 ^ degree 0) ∧
        BinaryLane.RoutesDegrees G (2 ^ degree 0) ((List.range s).map degree) := by
  classical
  obtain ⟨S, hB, hp, hlo, hhi, hsize, D, _, _, i₀, t, k, γ, H,
    hcard, hk, hfit, hγ, hH, ports⟩ := exists_binary_joint_family 𝒯 h
  have hpos : 0 < S.rate := by exact_mod_cast (lt_trans (by norm_num : (0 : ℝ) < 31 / 16) hlo)
  obtain ⟨ρ, hρ, hr, threshold⟩ := exists_physical_rate S.rate hpos hhi S.allowance
  have hHpos : 0 < H := by rw [hH]; positivity
  obtain ⟨s, hs, hblock⟩ := Compressor.exists_quarter_block hρ.le hr
    (show 0 < ((2 ^ k : ℕ) : ℝ) + 2 * H by positivity)
  obtain ⟨degree, h₀, chain⟩ := choose_degrees S.rate S.allowance ρ k threshold
  choose cost cost_nonneg bound using fun i => (chain i).2.2
  let C := ∑ i ∈ range s, cost i
  have hC : 0 ≤ C := sum_nonneg (fun i _ => cost_nonneg i)
  refine ⟨S, D, ‹Fintype D›, ‹DecidableEq D›, i₀, s, degree, γ, H, ρ, C, hB, hp, hsize, hs,
    h₀ ▸ hk, h₀ ▸ hfit, hγ, hρ, hr, h₀ ▸ hblock, two_lt_packingProduct degree hs, hC, ?_, ?_⟩
  · intro i hi
    exact ⟨(chain i).2.1, PhysicalBound.mono (bound i) (single_le_sum (fun j _ => cost_nonneg j)
      (mem_range.mpr hi))⟩
  have hlast : 3 ≤ degree s := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    exact (chain i).1
  obtain ⟨r, he⟩ : ∃ r, degree s = r + 3 := ⟨degree s - 3, by omega⟩
  rw [he, h₀]
  obtain ⟨G, conn, nl, joint⟩ := ports r
  exact ⟨G, conn, nl, joint, BinaryLane.routesDegrees G (by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ r + 3)) nl hfit _⟩

end Cslib.Circuits.Frontier.ShrinkPacking
