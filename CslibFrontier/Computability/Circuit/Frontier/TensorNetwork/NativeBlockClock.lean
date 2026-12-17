/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingBlock
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTableHandoff

/-!
# Uniform clock for a shrinking block and its refresh

For a fixed public degree schedule, the native execution time is at most its one-vertex,
zero-suffix clock multiplied by the number of initial vertex and suffix pairs.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep ForbiddenRows PortRefresh RefreshNumbering

private theorem charge_const {m : ℕ} (hm : 0 < m) (k : ℕ) : k ≤ m * k := by
  simpa using Nat.mul_le_mul_right k hm

private theorem shrinkBits_add (j r s : ℕ) : shrinkBits j (r + s) = shrinkBits j r + s := by
  simp only [shrinkBits, Nat.add_assoc]

private theorem level_scale (p : Params) (n j r out u s cost unit : ℕ) (hu : 0 < u)
    (budget : cost ≤ u * 2 ^ s * unit) :
    levelTime p (u * n) j (r + s) out cost ≤ u * 2 ^ s * levelTime p n j r out unit := by
  let m := u * 2 ^ s
  let overhead := levelTime p 0 j r out 0
  have fixed := charge_const (Nat.mul_pos hu (Nat.two_pow_pos s)) overhead
  have eqn : levelTime p (u * n) j (r + s) out cost + m * overhead + m * unit =
      m * levelTime p n j r out unit + overhead + cost := by
    simp only [m, overhead, levelTime, arcCount, bundleCount, shrinkBits_add, pow_add]
    ring
  change cost ≤ m * unit at budget
  change overhead ≤ m * overhead at fixed
  change _ ≤ m * _
  omega

private theorem labels_scale (n j u : ℕ) (hu : 0 < u) :
    NativeNextLabels.time (u * n) j ≤ u * NativeNextLabels.time n j := by
  have eqn : NativeNextLabels.time (u * n) j + u * 6 = u * NativeNextLabels.time n j + 6 := by
    simp only [NativeNextLabels.time]
    ring
  have := charge_const hu 6
  omega

/-- Simultaneously duplicating the starting graph and extending the free lane suffix
scales the full native shrinking clock by at most the product of those two factors. -/
theorem time_scale (i t : Params) (port suffix u : ℕ) (hu : 0 < u) (js : List ℕ) (n j : ℕ) :
    time i t port suffix js (u * n) j ≤ u * 2 ^ suffix * time i t port 0 js n j := by
  let m := u * 2 ^ suffix
  have hm : 0 < m := Nat.mul_pos hu (Nat.two_pow_pos suffix)
  induction js generalizing n j with
  | nil =>
    simp only [time, terminalTime, Nat.add_zero]
    exact level_scale t n j port _ u suffix _ _ hu (charge_const hm _)
  | cons next js ih =>
    simp only [time, Nat.mul_add]
    apply Nat.add_le_add _ (by simpa only [Nat.mul_assoc] using ih (n * 2 ^ tagBits (2 ^ j)) next)
    let nodes := n * 2 ^ tagBits (2 ^ j)
    have scaled := labels_scale nodes next u hu
    have extra : 15 * ((u * nodes) * 2 ^ next) + 18 + NativeNextLabels.time (u * nodes) next + 2 ≤
        u * (15 * (nodes * 2 ^ next) + 18 + NativeNextLabels.time nodes next + 2) := by
      rw [show 15 * ((u * nodes) * 2 ^ next) = u * (15 * (nodes * 2 ^ next)) by ring]
      simp only [Nat.mul_add]
      have a := charge_const hu 18
      have b := charge_const hu 2
      omega
    have um : u ≤ m := by simpa [m] using Nat.mul_le_mul_left u (Nat.two_pow_pos suffix)
    unfold interiorTime
    rw [laneBits_eq port suffix js, shrinkBits_add, Nat.mul_assoc u n]
    exact level_scale i n j _ _ u suffix _ _ hu (extra.trans (Nat.mul_le_mul_right _ um))

/-- Clock of the port template, selected shape and indexed payload passes following shrinking. -/
@[expose] def refreshTime (port restored edges nodes suffix : ℕ) : ℕ :=
  NativePortTables.time port restored + (NativeShape.time nodes port suffix +
    (NativeIndexedPayload.time nodes port suffix edges +
      ((5 * 2 ^ port + 56) * (nodes * 2 ^ port * restored * 2 ^ suffix) + 4)))

private theorem refresh_scale (port restored edges nodes u suffix : ℕ) (hu : 0 < u) :
    refreshTime port restored edges (u * nodes) suffix ≤
      u * 2 ^ suffix * refreshTime port restored edges nodes 0 := by
  let m := u * 2 ^ suffix
  let overhead := NativePortTables.time port restored + 16
  have fixed := charge_const (Nat.mul_pos hu (Nat.two_pow_pos suffix)) overhead
  have eqn : refreshTime port restored edges (u * nodes) suffix + m * overhead =
      m * refreshTime port restored edges nodes 0 + overhead := by
    simp only [refreshTime, NativeShape.time, NativeIndexedPayload.time, overhead, m, pow_add,
      pow_zero, Nat.add_zero]
    ring
  change overhead ≤ m * overhead at fixed
  change _ ≤ m * _
  omega

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
