/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalCoefficientSize
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyRelayScan
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalCoefficient
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalClock

/-!
# The actual physical coefficient relay within its private budget

The four bit buffers and scratch addresses fit the prescribed border word.
At a relay the verified private scan computes the tensor entry of the fixed
larger coefficient network, using a number of native ticks linear in one port.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM RegisterTrace RegisterTrace.Compiler Butterfly LinkerWords

private theorem half_exp (j : ℕ) (hj : 50 ≤ j) : 4096 * (2 * j + 7) ^ 3 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2 j]
    calc
      _ ≤ 4096 * (2 * j + 7) ^ 3 * 2 := by
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hj
        ring_nf
        omega
      _ ≤ _ := Nat.mul_le_mul_right _ ih

private theorem buffers_fit {D w low d : ℕ} (hw : 115 ≤ w) (hl : 2 * low ≤ w)
    (hd : d ≤ w + 1) (bound : D ≤ 256 * 2 ^ low * (w + 6) ^ 3) : Fits w (8 * D + 2 * d) := by
  let A := 2 ^ low * (w + 6) ^ 3
  have extra : 0 < A := by dsimp [A]; positivity
  have dw : d ≤ A := calc
    d ≤ w + 1 := hd
    _ ≤ w + 6 := by omega
    _ ≤ (w + 6) ^ 3 := le_self_pow₀ (by omega) (by decide)
    _ ≤ A := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos low)
  have hD : D ≤ 256 * A := by simpa only [A, Nat.mul_assoc] using bound
  have exp : 4096 * A ≤ 2 ^ w := calc
    _ = 2 ^ low * (4096 * (w + 6) ^ 3) := by dsimp [A]; ring
    _ ≤ 2 ^ low * (4096 * (2 * (w / 2) + 7) ^ 3) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
    _ ≤ 2 ^ low * 2 ^ (w / 2) := Nat.mul_le_mul_left _ (half_exp _ (by omega))
    _ ≤ _ := by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); omega
  change 8 * D + 2 * d < 2 ^ w
  omega

/-- Number of scalar bit offsets on one port is exactly the checked physical port dimension. -/
theorem clock_slot_count (h low r k w : ℕ) :
    Fintype.card (Clock.Port h low r k w) =
      (SlotDirection.cells h low + h) * (Clock.tickWidth r k w +
        ((w + 1 + (h + low)) + Memory.fields (w + 1) w)) := by
  rw [Neighbors.card_slot]
  rfl

open Real in
/-- Eight complete port buffers and the cursor arithmetic fit the actual border hardware width.
Four buffers suffice for the private routing scan. -/
theorem border_relay_words {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    {n R : ℕ} (hn : 2 ^ 115 ≤ n) (hR : 0 < R) (aux : ℕ) :
    let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
    let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
    let low := n.log2 / 20
    let h := laneBits (2 * U) low
    let k := RowAdjacency.busWidth 115 w 0 (U - aux)
    Fits w (8 * Fintype.card (Clock.Port h low 115 k w) + 2 * (h + low)) := by
  intro U w low h k
  obtain ⟨hw, _, _, hl, hd⟩ := border_grid_bounds hb hb' hn hR
  exact buffers_fit hw hl hd (border_physical_dimensions hb hb' hn hR aux).2

private theorem bucket_le_rpow {n : ℕ} (hn : 0 < n) :
    ((2 ^ (n.log2 / 20) : ℕ) : ℝ) ≤ (n : ℝ) ^ (20 : ℝ)⁻¹ := by
  apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)).mpr
  rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact_mod_cast (calc
    (2 ^ (n.log2 / 20)) ^ 20 = 2 ^ (n.log2 / 20 * 20) := (pow_mul ..).symm
    _ ≤ 2 ^ n.log2 := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ n := Nat.log2_self_le hn.ne')

open Real Filter in
/-- Even charging one full word per tick, per buffer cell and per register, a relay
uses at most n^(1/8) for small enough reservation exponent. The threshold works for
every auxiliary clock deduction and every admitted larger-clock exponent. -/
theorem exists_relay_cost_threshold :
    ∃ η : ℝ, 0 < η ∧ ∀ ρ : ℝ, 0 < ρ → ρ < η → ∀ᶠ n : ℕ in atTop,
      let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
      let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
      let low := n.log2 / 20
      ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ aux : ℕ,
        let U := ⌈(R : ℝ) * (n : ℝ) ^ (1+b)⌉₊
        let h := laneBits (2 * U) low
        let k := RowAdjacency.busWidth 115 w 0 (U - aux)
        let D := Fintype.card (Clock.Port h low 115 k w)
        (((55 * D + 2 + 4 * D + 25) * (w+1) : ℕ) : ℝ) ≤ (n : ℝ) ^ (8 : ℝ)⁻¹ := by
  let cost := fun w : ℕ => 16448 * (w+6)^3 * (w+1)
  obtain ⟨η, hη, H⟩ := exists_word_cost_threshold (b := (3/40 : ℝ)) (by norm_num)
    (cost := cost) (by dsimp [cost]; fun_prop)
  refine ⟨η, hη, fun ρ hρ hρη => ?_⟩
  filter_upwards [H ρ hρ hρη, eventually_ge_atTop (2^115)] with n hw hn
  intro R w low b hb hb' aux U h k D
  let S := 2 ^ low
  let A := S * (w+6)^3
  have hd : D ≤ 256 * A := by
    simpa only [A, Nat.mul_assoc] using (border_physical_dimensions hb hb' hn
      (show 0 < R by dsimp [R]; positivity) aux).2
  have hA : 0 < A := by dsimp [A, S]; positivity
  have small : (55 * D + 2 + 4 * D + 25) * (w+1) ≤ S * cost w := calc
    _ ≤ (16448 * A) * (w+1) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by dsimp [cost, A]; ring
  calc
    _ ≤ ((S : ℝ) * (cost w : ℝ)) := by exact_mod_cast small
    _ ≤ (n : ℝ) ^ (20 : ℝ)⁻¹ * (n : ℝ) ^ (3/40 : ℝ) :=
      mul_le_mul (bucket_le_rpow (by omega)) hw (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]; norm_num

open Real in
/-- The actual coefficient tensor at every nonlaunch cursor is the native acceptance bit.
Input ports are supplied as four contiguous bit arrays. The code, tick bound and word size
are uniform over all diagram inputs, arc assignments, and reserved clock deductions. -/
theorem border_relay_exec {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    {n R s p links : ℕ} (hn : 2 ^ 115 ≤ n) (hR : 0 < R) (aux : ℕ) (D : Diagram p n links)
    (ν : Param (n * 2) s n →₀ ℕ) :
    let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
    let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
    let low := n.log2 / 20
    let h := laneBits (2 * U) low
    let t := U - aux
    let k := RowAdjacency.busWidth 115 w 0 t
    let width := Clock.tickWidth 115 k w + ((w + 1 + (h + low)) + Memory.fields (w + 1) w)
    ∀ (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (cap : advice.length + t ≤ 2 ^ (h + low))
      (v : Position h) (_ : v.1.val ≠ 0) (bits : Arc h → Clock.Port h low 115 k w → Bool)
      (base : ℕ) (mem : ℕ → ℕ),
      let L := RelayScan.physical v.1 low width base
      base ≤ 4 * L.slots →
      (∀ b j, mem (L.outBase b + SlotDirection.ordinal j) = (bits (v, b) j).toNat) →
      (∀ b j, mem (L.incBase b + SlotDirection.ordinal j) = (bits (incoming v b) j).toNat) →
      ∃ y, ExecWithin w RelayScan.code (RelayScan.initial L mem) y
          (55 * Fintype.card (Clock.Port h low 115 k w) + 2) ∧ y.mem = mem ∧
        (fixedNetwork D ν t advice cap).tensor v bits = (decide (y.regs 19 = 1)).toNat := by
  intro U w low h t k width advice cap v hv bits base mem L hbase ho hi
  have card : Fintype.card (Clock.Port h low 115 k w) = L.slots := clock_slot_count ..
  have all := border_relay_words hb hb' hn hR aux
  have hf : Fits w (8 * L.slots + 2 * (h + low)) := card ▸ all
  let key := Memory.sortKey (h + low) (w + 1) w
  have hw : 0 < width := by dsimp [width, Clock.tickWidth, EventOutput.outputWidth,
      EventOutput.probeWidth]; omega
  obtain ⟨y, run, frame, ok⟩ := RelayScan.physical_exec (side := Clock.tickWidth 115 k w)
    key v mem hw (fun b => bits (v, b)) (fun b => bits (incoming v b))
    (hf.of_le (by change base + 4 * L.slots + 2 * (h + low) ≤ _; omega)) ho hi
  refine ⟨y, card ▸ run, frame, ?_⟩
  classical
  unfold fixedNetwork Clock.physicalNetwork
  dsimp only
  rw [tensor_of_relay _ _ _ v hv bits]
  split_ifs with yes
  · have e := ok.mpr yes
    simp only [e, decide_true, Bool.toNat_true]
  · have e : y.regs 19 ≠ 1 := fun eqn => yes (ok.mp eqn)
    simp only [e, decide_false, Bool.toNat_false]

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
