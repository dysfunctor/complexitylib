/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGuessTape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryWeightedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexHistory

/-!
# Physical words along a typed shrinking history

A public degree schedule determines the number of rows at every depth. Each prefix gives
the actual selected lengths for the current motif order. The remaining rows are interpreted
at the numbered child network produced by that very term.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry SixPartyLayout

/-- Number of eight-word rows needed by all shrinking levels, independent of the guesses. -/
def guessRows (port suffix : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | j :: js, n =>
    ShrinkVertexStep.bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j)) +
    guessRows port suffix js (n * 2 ^ tagBits (2 ^ j))

/-- The entire shrinking tape has at most twice the maximum degree times the initial
number of positions in rows. This bound does not grow with the number of shrinking levels. -/
theorem guessRows_le (port suffix n D : ℕ) (js : List ℕ) (degree : ∀ j ∈ js, 2 ^ j ≤ D) :
    guessRows port suffix js n ≤ 2 * D * (n * 2 ^ laneBits port suffix js) := by
  induction js generalizing n with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    let d := 2 ^ j
    let r := laneBits port suffix js
    let ratio := 2 ^ (2 * d + 1) * d
    let nextN := n * 2 ^ tagBits d
    let Q := nextN * 2 ^ r
    let P := n * 2 ^ laneBits port suffix (j :: js)
    have old : P = Q * ratio := shrink_positions n j r
    have gd : d ≤ D := degree j (.head _)
    have pos : 0 < d := Nat.two_pow_pos j
    have gain : 2 ≤ ratio := calc
      2 ≤ 2 ^ (2 * d + 1) := Nat.le_self_pow (by omega) 2
      _ ≤ ratio := Nat.le_mul_of_pos_right _ pos
    have half : 2 * Q ≤ P := by rw [old, Nat.mul_comm 2 Q]; exact Nat.mul_le_mul_left Q gain
    have bundles : ShrinkVertexStep.bundleCount n j r = Q * d := by
      dsimp [ShrinkVertexStep.bundleCount, Q, nextN, d]; ac_rfl
    have part : 3 * quarter d ≤ ratio := by change 3 * (ratio / 4) ≤ ratio; omega
    have head : ShrinkVertexStep.bundleCount n j r * (3 * quarter d) ≤ D * P := calc
      _ ≤ (Q * d) * ratio := bundles ▸ Nat.mul_le_mul_left _ part
      _ = d * P := by rw [old]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right P gd
    have tail := ih nextN (fun e he => degree e (List.mem_cons_of_mem j he))
    change guessRows port suffix js nextN ≤ 2 * D * Q at tail
    have small : 2 * D * Q ≤ D * P := calc
      _ = D * (2 * Q) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left D half
    change ShrinkVertexStep.bundleCount n j r * (3 * quarter d) + guessRows port suffix js nextN ≤
      2 * D * P
    rw [show 2 * D * P = D * P + D * P by ring]
    exact Nat.add_le_add head (tail.trans small)

/-- Convert a bound for one field to a growth factor for widths plus one. -/
theorem fieldWidth_succ_le {w W f : ℕ} (h : w ≤ (W + 1) * f) :
    w + 1 ≤ (f + 1) * (W + 1) := by
  rw [Nat.mul_comm, Nat.mul_succ]
  exact Nat.add_le_add h (Nat.succ_pos W)

/-- At each level the supplied physical prefix gives the payload of the actual selected
term and hence the numbered network at which the suffix must be read. -/
def MatchesGuessTape {K : Type} [Field K] (S : ShrinkGrid K) {port suffix : ℕ} :
    {js : List ℕ} → {n : ℕ} → {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {B : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    ShrinkVertexHistory port suffix js A B →
    A.Network K → B.Network K → PayloadTape (guessRows port suffix js n) → Prop
  | [], _, _, _, .nil _, N, M, _ => M = N
  | j :: js, n, _, _, .cons step after, N, M, tape =>
    let count := ShrinkVertexStep.bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j))
    let tail := guessRows port suffix js (n * 2 ^ tagBits (2 ^ j))
    ∃ term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ js.headD port)
        (cyclicTag (tagNumbers (tagBits (2 ^ j)))),
      term.order = ShrinkVertexStep.relativeBundleOrder step.geometry ∧
      step.layout = cheaperLayout term.width ∧
      ∃ data : S.SelectedGridTerm (step.inputNetwork N) term,
        (∀ (i : Fin count) e, ((data.choice (step.motifAt i)).val e).val =
          tape (Fin.castAdd tail i) (NativeAdmission.supplyOrder.symm e)) ∧
        MatchesGuessTape S after (step.outputNumbering.network term.network) M
          (tape ∘ Fin.natAdd count)
termination_by structural history => history

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
