/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeScheduleCapacity
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePairedDartGrowth
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeScheduleCapacity
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingArena

/-!
# Word growth for one shrinking kernel

For fixed degrees and grid, each arithmetic check is bounded by an address plus a fixed
constant times the number of suffix positions times the square of the port width plus one.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Capacity

open WordRAM Geometry SixPartyLayout ShrinkVertexStep

variable {K : Type}

/-- One coefficient for each native grid, energy and dart check. -/
def arithmeticRates (S : ShrinkGrid K) (j out : ℕ) : Fin 9 → ℕ :=
  let q := quarter (2 ^ j)
  let f := S.fieldFactor
  ![q, 2 ^ shrinkBits j 0, 4 * (3 * q), pairedDartRate j out, f, 4,
    31 * S.rate.den * (82 * f ^ 2) + 80 * (-S.rate.num).toNat * 4,
    80 * S.rate.num.toNat * 4 + 80 * S.rate.den * S.allowance,
    (ArenaSetup.scales j out).motifs * (41 * f ^ 2)]

private theorem bound_cons {k : ℕ} {a b base M : ℕ} {xs ys : Fin k → ℕ}
    (head : a ≤ base + M * b) (tail : ∀ i, xs i ≤ base + M * ys i) :
    ∀ i, Matrix.vecCons a xs i ≤ base + M * Matrix.vecCons b ys i :=
  Fin.cases head tail

theorem arithmetic_le (S : ShrinkGrid K) (n j r out R base : ℕ) (pos : 0 < n) :
    largest (arithmetic S n j r out R base) ≤
      base + ((n * 2 ^ r) * (R + 1) ^ 2) * largest (arithmeticRates S j out) := by
  let V := n * 2 ^ r
  let M := V * (R + 1) ^ 2
  let q := quarter (2 ^ j)
  let f := S.fieldFactor
  let W := (R + 1) * f
  let D := 4 * R ^ 2
  have vpos : 0 < V := Nat.mul_pos pos (Nat.two_pow_pos _)
  have vM : V ≤ M := Nat.le_mul_of_pos_right _ (by positivity)
  have square : (R + 1) ^ 2 ≤ M := Nat.le_mul_of_pos_left _ vpos
  have linear : R + 1 ≤ M := (Nat.le_mul_of_pos_right (R + 1) (Nat.zero_lt_succ R)).trans
    (by simpa only [sq] using square)
  have w : W ≤ M * f := Nat.mul_le_mul_right _ linear
  have w2 : W ^ 2 ≤ M * f ^ 2 := by
    simpa only [W, mul_pow] using Nat.mul_le_mul_right (f ^ 2) square
  have d : D ≤ M * 4 := by
    rw [Nat.mul_comm M]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ R) 2).trans square)
  have fixed (a : ℕ) : a ≤ M * a := Nat.le_mul_of_pos_left _ (vpos.trans_le vM)
  have point : ∀ i, arithmetic S n j r out R base i ≤ base + M * arithmeticRates S j out i := by
    dsimp only [arithmetic, arithmeticRates]
    refine bound_cons ?_ (bound_cons ?_ (bound_cons ?_ (bound_cons ?_ (bound_cons ?_
      (bound_cons ?_ (bound_cons ?_ (bound_cons ?_ (bound_cons ?_ (fun i => i.elim0)))))))))
    · change q * R ≤ base + M * q
      rw [Nat.mul_comm q]
      exact (Nat.mul_le_mul_right q ((Nat.le_succ R).trans linear)).trans (Nat.le_add_left ..)
    · have eq : shrinkBits j r = shrinkBits j 0 + r := by simp [shrinkBits, Nat.add_assoc]
      change 2 ^ shrinkBits j r ≤ base + M * 2 ^ shrinkBits j 0
      rw [eq, pow_add, Nat.mul_comm M]
      exact (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ pos).trans vM)).trans
        (Nat.le_add_left ..)
    · exact (fixed _).trans (Nat.le_add_left ..)
    · exact (pairedDartEnvelope_le n j r out base pos).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ vM) _)
    · exact w.trans (Nat.le_add_left ..)
    · exact d.trans (Nat.le_add_left ..)
    · change 31 * S.rate.den * (82 * W ^ 2) + 80 * (-S.rate.num).toNat * D ≤ _
      calc
        _ ≤ 31 * S.rate.den * (82 * (M * f ^ 2)) + 80 * (-S.rate.num).toNat * (M * 4) := by gcongr
        _ = M * (31 * S.rate.den * (82 * f ^ 2) + 80 * (-S.rate.num).toNat * 4) := by ring
        _ ≤ _ := Nat.le_add_left ..
    · change 80 * S.rate.num.toNat * D + 80 * S.rate.den * S.allowance ≤ _
      calc
        _ ≤ 80 * S.rate.num.toNat * (M * 4) + 80 * S.rate.den * (M * S.allowance) := by
          exact Nat.add_le_add (Nat.mul_le_mul_left _ d) (Nat.mul_le_mul_left _ (fixed _))
        _ = M * (80 * S.rate.num.toNat * 4 + 80 * S.rate.den * S.allowance) := by ring
        _ ≤ _ := Nat.le_add_left ..
    · change (arena n j r out base).motifs * (41 * W ^ 2) ≤ _
      rw [← ArenaSetup.layout_eq]
      apply le_trans (b := M * ((ArenaSetup.scales j out).motifs * (41 * f ^ 2))) _
        (Nat.le_add_left ..)
      change V * (ArenaSetup.scales j out).motifs * (41 * ((R + 1) * f) ^ 2) ≤
        M * ((ArenaSetup.scales j out).motifs * (41 * f ^ 2))
      dsimp only [M]
      exact le_of_eq (by ring)
  exact Finset.sup_le (fun i _ => (point i).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left M (Finset.le_sup (f := arithmeticRates S j out) (Finset.mem_univ i))) _))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Capacity
