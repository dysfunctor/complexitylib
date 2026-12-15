/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalCoefficientSize
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorIssueClock
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyLiteralIssue

/-!
# Compact literal issue at the paper's bucket scale

A public job receives the values of the dense initialization writes in its bucket.
The bucket index determines the addresses. Summing the measured native issue
budgets costs one fixed overhead per lane and linear work per description bit.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM RegisterTrace RegisterTrace.Compiler Butterfly LiteralSlices Jobs WordEmitter

/-- The bits issued from consecutive public words agree with the word-value fields
of the dense physical initialization, in their original order. -/
theorem literal_payload {w m src base size pad : ℕ} (hm : m ≤ 2 ^ w)
    (v mem : ℕ → ℕ) (hv : ∀ a, Fits w (v a)) (copy : ∀ a < m, mem (src + a) = v a) :
    let advice := literalAdvice m hm v hv
    let first := cut pad m base
    let n := count pad m base size
    payload mem (src + first) w n =
      (List.ofFn fun j : Fin n => List.ofFn (BitString.highBits w
        ((advice[first + j.val]?).map (fun p => p.2.val) |>.getD 0))).flatten := by
  intro advice first n
  unfold payload
  congr 1
  apply congrArg List.ofFn
  funext j
  have hj := j.isLt
  have lim : first + n ≤ m := end_le ..
  have h : first + j.val < m := by omega
  rw [Nat.add_assoc, copy _ h, digits_highBits (hv _)]
  simp [advice, literalAdvice, h]

/-- Grid rounding gives a total native literal-issue budget of at most
(6w+8)R + 17⌊4U/S⌋ at the actual physical lane count. -/
theorem literal_issue_budget {w U low t m R : ℕ} (hs : 2 ^ low ≤ U)
    (hm : m ≤ R) (ht : m + t ≤ 2 * U) :
    let h := laneBits (2 * U) low
    let S := 2 ^ low
    let pad := 2 ^ (h + low) - (m + t)
    (∑ l : Layers.Lane h, ((6*w+8) * count pad m (l.val*S) S + 17)) ≤
      (6*w+8) * R + 17 * (4*U / S) := by
  intro h S pad
  obtain ⟨cover, limit⟩ := capacity_laneBits (2*U) low
  rw [total_ticks w h low t m (ht.trans cover)]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ hm) (Nat.mul_le_mul_left _ _)
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos low)).mpr
  change 2^h * 2^low ≤ 4*U
  rw [← pow_add]
  exact limit.trans (by omega)

/-- Rounding the paper's bucket down to a power of two loses at most a factor two. -/
theorem bucket_rpow_le (n : ℕ) :
    (n : ℝ) ^ (20 : ℝ)⁻¹ ≤ 2 * (2 : ℝ) ^ (n.log2 / 20) := by
  apply (Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num)).mpr
  rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact_mod_cast (calc
    n ≤ 2 ^ (n.log2 + 1) := Nat.lt_log2_self.le
    _ ≤ 2 ^ ((n.log2 / 20 + 1) * 20) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2 * 2 ^ (n.log2 / 20)) ^ 20 := by
      rw [pow_mul, pow_succ 2 (n.log2 / 20), Nat.mul_comm (2 ^ _)])

/-- Calling convention of the mixed issue routine for one original physical bucket. -/
def literalInput (mem : ℕ → ℕ) (src m w base size pad : ℕ) : Data 8 :=
  ⟨![0, 1, src, m, w, base, size, pad], mem⟩

open Real in
/-- On the border machine the same native block issues all physical slices.
The measured times of those executions sum to the linear literal-issue budget,
with arbitrary public source address, surrounding code and return location. -/
theorem border_literal_runs {n R m t low src ret : ℕ} {b : ℝ}
    (hn : 16 ≤ n) (hR : 0 < R) (hb : b ≤ 1) (hm : m ≤ R)
    (pre post : List (Instruction .exact 8)) (mem : ℕ → ℕ) :
    let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
    let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
    let h := laneBits (2*U) low
    let S := 2 ^ low
    let pad := 2 ^ (h + low) - (m + t)
    let x := fun l : Layers.Lane h => literalInput mem src m w (l.val*S) S pad
    let p := pre ++ issueCode pre.length ret ++ post
    S ≤ U → m + t ≤ 2*U → Fits w (src + m) → (∀ j < m, Fits w (mem (src+j))) →
      ∃ (y : Layers.Lane h → Data 8) (ticks : Layers.Lane h → ℕ),
        (∀ l, Emission w p ⟨pre.length, x l⟩ ⟨ret, y l⟩ (ticks l)
          ((payload mem (src + cut pad m (l.val*S)) w (count pad m (l.val*S) S)).map
            Command.bit) ∧ (y l).mem = mem) ∧
        (∑ l, ticks l) ≤ (6*w+8)*R + 17*(4*U / S) := by
  intro w U h S pad x p hs ht hend hmem
  have room := border_port_words hb hn hR low hs
  have run (l : Layers.Lane h) := by
    have right : l.val*S + S ≤ 2 ^ (h + low) := by
      rw [pow_add, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right S l.isLt
    exact issue (ret := ret) pre post (x l) rfl rfl rfl rfl rfl rfl rfl rfl
      (room.of_le (right.trans (Nat.le_add_left ..))) hend hmem
  choose y ticks bound emit frame ptr using run
  refine ⟨y, ticks, fun l => ⟨emit l, frame l⟩, ?_⟩
  exact (Finset.sum_le_sum fun l _ => bound l).trans (literal_issue_budget hs hm ht)

private theorem lane_term_le {n U : ℕ} (hn : 0 < n) :
    ((4 * U / 2 ^ (n.log2 / 20) : ℕ) : ℝ) ≤ 8 * U * (n : ℝ) ^ (-(20 : ℝ)⁻¹) := by
  let S := 2 ^ (n.log2 / 20)
  let q := 4 * U / S
  have hs : (n : ℝ) ^ (20 : ℝ)⁻¹ ≤ 2 * (S : ℝ) := by
    simpa [S] using bucket_rpow_le n
  have hq : (q : ℝ) * S ≤ 4 * U := by exact_mod_cast (Nat.div_mul_le_self (4 * U) S)
  have scale : (0 : ℝ) < (n : ℝ) ^ (20 : ℝ)⁻¹ := by positivity
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
  apply (le_div_iff₀ scale).mpr
  change (q : ℝ) * _ ≤ _
  have := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg q)
  linarith only [this, hq]

open Filter Real in
/-- Every constant multiple of the summed native budgets for issuing a compact description
fits the shorter clock at sufficiently large input size. The bound holds simultaneously
for all descriptions of length at most R and all admissible larger trace lengths. -/
theorem literal_issue_short_clock {b a ρ : ℝ}
    (clock : IssueCostFits b a (20 : ℝ)⁻¹ ρ (fun w => 6 * w + 136)) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
      let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
      let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
      let T := ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊
      let low := n.log2 / 20
      let S := 2 ^ low
      let h := laneBits (2 * U) low
      ∀ m t : ℕ, S ≤ U → m ≤ R → m + t ≤ 2 * U →
        let pad := 2 ^ (h + low) - (m + t)
        C * (∑ l : Layers.Lane h, ((6*w+8) * count pad m (l.val*S) S + 17)) ≤ T := by
  filter_upwards [clock C, eventually_ge_atTop 1] with n fit hn
  intro R w U T low S h m t hs hm ht pad
  apply fit
  let q := 4 * U / S
  have budget := literal_issue_budget (w := w) hs hm ht
  have qb : (q : ℝ) ≤ 8 * U * (n : ℝ) ^ (-(20 : ℝ)⁻¹) := lane_term_le hn
  let extra := (n : ℝ) ^ (-(3 * a / 4))
  let rate := (n : ℝ) ^ (-(20 : ℝ)⁻¹)
  have he : 0 ≤ extra := by dsimp [extra]; positivity
  have hr : 0 ≤ rate := by dsimp [rate]; positivity
  calc
    _ ≤ (((6*w+8) * R + 17*q : ℕ) : ℝ) := by exact_mod_cast budget
    _ ≤ (6*(w : ℝ)+8) * R + 17*(8*U*rate) := by
      push_cast
      change (q : ℝ) ≤ 8 * U * rate at qb
      linarith only [qb]
    _ ≤ ((U : ℝ) * (extra + rate) + R) * ((6*w+136 : ℕ) : ℝ) := by
      push_cast
      rw [add_comm (_ * _) (R : ℝ), add_mul (R : ℝ)]
      apply add_le_add
      · rw [mul_comm]
        gcongr
        norm_num
      · calc
          _ = (U : ℝ) * rate * 136 := by ring
          _ ≤ _ := by gcongr <;> linarith

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
