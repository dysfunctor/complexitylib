/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalCoefficient
public import CslibFrontier.Computability.WordRAM.Trace.PublicWordBounds
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyPublicPorts
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.ButterflyCoefficient
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyNetwork

/-!
# The physical dimensions of the larger coefficient network

The number of positions, charged per bucket, grows linearly in the full clock
budget. Each of the two physical output arcs has a linear bucket factor times
a fixed cubic polynomial in the word width.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler Butterfly

/-- The actual coefficient layout with bucket size S has at most 4U(w+1)/S positions
and at most 256 S(w+6)³ bit slots on each arc. The same bounds allow literal advice
rows and a shortened clock within the larger public budget. -/
theorem physical_dimensions {w U clock low : ℕ} (hw : 115 ≤ w) (hu : Fits w U)
    (hs : 2 ^ low ≤ U) (ht : clock ≤ U) :
    let h := laneBits (2 * U) low
    let k := RowAdjacency.busWidth 115 w 0 clock
    Fintype.card (Position h) * 2 ^ low ≤ 4 * U * (w + 1) ∧
      Fintype.card (Clock.Port h low 115 k w) ≤ 256 * 2 ^ low * (w + 6) ^ 3 := by
  intro h k
  have hl : low ≤ w := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hs.trans hu.le)
  have hlog : Nat.clog 2 (2 * U) ≤ w + 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by
    rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right 2 hu.le)
  have hd : h + low ≤ w + 1 := by dsimp [h, laneBits]; omega
  have hsize : 2 ^ (h + low) ≤ 4 * U := by
    have := (capacity_laneBits (2 * U) low).2
    dsimp [h]
    omega
  have hk : k ≤ w + 5 := PublicCount.busWidth_le_word 115 w 0 clock hw (fits_zero _) (hu.of_le ht)
  constructor
  · calc
      _ = 2 ^ (h + low) * h := by simp [Position, pow_add]; ring
      _ ≤ 4 * U * (w + 1) := Nat.mul_le_mul hsize (by omega)
  · rw [Neighbors.card_slot]
    let S := 2 ^ low
    have hslots : ((h + low) * (h + low) + 1) * S + h ≤
        ((w + 1) * (w + 1) + 1 + (w + 1)) * S := by
      have hh : h ≤ (w + 1) * S := calc
        h ≤ (w + 1) * 1 := by simp; omega
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.two_pow_pos low)
      rw [Nat.add_mul ((w + 1) * (w + 1) + 1) (w + 1)]
      exact Nat.add_le_add (Nat.mul_le_mul_right S
        (Nat.add_le_add_right (Nat.mul_le_mul hd hd) 1)) hh
    have hbits : Clock.tickWidth 115 k w + (w + 1 + (h + low) + Memory.fields (w + 1) w) ≤
        128 * (w + 6) := by
      unfold Clock.tickWidth EventOutput.outputWidth EventOutput.probeWidth Memory.fields
      omega
    calc
      _ ≤ (((w + 1) * (w + 1) + 1 + (w + 1)) * S) * (128 * (w + 6)) :=
        Nat.mul_le_mul hslots hbits
      _ ≤ (2 * (w + 6) ^ 2 * S) * (128 * (w + 6)) := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_right
        nlinarith
      _ = _ := by dsimp [S]; ring

open Real in
/-- Word and address bounds of the rounded grid shared by the private and public algorithms. -/
theorem border_grid_bounds {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    {n R : ℕ} (hn : 2 ^ 115 ≤ n) (hR : 0 < R) :
    let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
    let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
    let low := n.log2 / 20
    let h := laneBits (2 * U) low
    115 ≤ w ∧ Fits w U ∧ 2 ^ low ≤ U ∧ 2 * low ≤ w ∧ h + low ≤ w + 1 := by
  intro U w low h
  have hn' : 2 ≤ n := by omega
  have hu : Fits w U := NativeVerifier.fits_border_clock hn' hR hb'
  have hnU : n ≤ U := by
    apply Nat.le_of_lt_succ
    exact_mod_cast (calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (1 + b) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith)
      _ ≤ (R : ℝ) * (n : ℝ) ^ (1 + b) :=
        le_mul_of_one_le_left (by positivity) (by exact_mod_cast hR)
      _ ≤ (U : ℝ) := Nat.le_ceil _
      _ < (U : ℝ) + 1 := by linarith)
  have hw : 115 ≤ w := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hn.trans (hnU.trans hu.le))
  have hl := Nat.log2_self_le (by omega : n ≠ 0)
  have logwidth := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hl.trans (hnU.trans hu.le))
  have hs := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self n.log2 20)).trans
    (hl.trans hnU)
  have hlog : Nat.clog 2 (2 * U) ≤ w + 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by
    rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right 2 hu.le)
  refine ⟨hw, hu, hs, ?_, ?_⟩
  · dsimp [low]; omega
  · dsimp [h, laneBits, low]; omega

open Real in
/-- At the border word width and U = ⌈R n^(1+b)⌉ the bounds apply to the paper's
bucket rounding floor(log₂ n / 20), uniformly over all larger clock deductions. -/
theorem border_physical_dimensions {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    {n R : ℕ} (hn : 2 ^ 115 ≤ n) (hR : 0 < R) (aux : ℕ) :
    let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
    let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
    let low := n.log2 / 20
    let h := laneBits (2 * U) low
    let k := RowAdjacency.busWidth 115 w 0 (U - aux)
    Fintype.card (Position h) * 2 ^ low ≤ 4 * U * (w + 1) ∧
      Fintype.card (Clock.Port h low 115 k w) ≤ 256 * 2 ^ low * (w + 6) ^ 3 := by
  intro U w low h k
  obtain ⟨hw, hu, hs, _, _⟩ := border_grid_bounds hb hb' hn hR
  exact physical_dimensions hw hu hs (Nat.sub_le ..)

private theorem twice_square_le_pow {X : ℕ} (hx : 16 ≤ X) : 2 * X ^ 2 ≤ 2 ^ X := by
  induction X, hx using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ 2 i]
    nlinarith [Nat.mul_le_mul_left i hi]

open Real in
/-- All scalar arc IDs, row addresses and intermediate values of the native port
lookup fit at the prescribed border width. -/
theorem border_port_words {b : ℝ} (hb : b ≤ 1) {n R : ℕ} (hn : 16 ≤ n) (hR : 0 < R)
    (low : ℕ) (hs : 2 ^ low ≤ ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊) :
    let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
    let h := laneBits (2 * U) low
    Fits ⌈20 * logb 2 ((n : ℝ) * R)⌉₊ (2 * (h * 2 ^ h) + 2 ^ (h + low)) := by
  intro U h
  let X := n * R
  have hnX : n ≤ X := Nat.le_mul_of_pos_right _ hR
  have hX : 16 ≤ X := hn.trans hnX
  have hU : U ≤ R * n ^ 2 := by
    apply Nat.ceil_le.mpr
    push_cast
    gcongr
    calc
      _ ≤ (n : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith)
      _ = _ := by norm_num
  have square : U ≤ X ^ 2 := calc
    U ≤ R * n ^ 2 := hU
    _ = X * n := by dsimp [X]; ring
    _ ≤ X * X := Nat.mul_le_mul_left _ hnX
    _ = _ := (sq X).symm
  have hc : Nat.clog 2 (2 * U) ≤ X := (Nat.clog_le_iff_le_pow (by decide)).mpr
    ((Nat.mul_le_mul_left 2 square).trans (twice_square_le_pow hX))
  have hh : h ≤ X := by dsimp [h, laneBits]; omega
  have size : 2 ^ (h + low) ≤ 4 * U := by
    have := (capacity_laneBits (2 * U) low).2
    dsimp [h]
    change 2 ^ low ≤ U at hs
    omega
  have L : 2 ^ h ≤ 2 ^ (h + low) := Nat.pow_le_pow_right (by decide) (by omega)
  have hprod := Nat.mul_le_mul hh ((L.trans size).trans (Nat.mul_le_mul_left 4 square))
  have bound : 2 * (h * 2 ^ h) + 2 ^ (h + low) < X ^ 4 := calc
    _ ≤ 2 * (X * (4 * X ^ 2)) + 4 * X ^ 2 := by
      have := size.trans (Nat.mul_le_mul_left 4 square)
      omega
    _ < X ^ 4 := by
      have hh : 8 * X + 4 < X ^ 2 := by nlinarith [Nat.mul_le_mul_left X hX]
      have := Nat.mul_lt_mul_of_pos_right hh (show 0 < X ^ 2 by positivity)
      nlinarith only [this]
  change _ < 2 ^ _
  rw [← Nat.cast_mul]
  exact bound.trans_le (NativeVerifier.fourth_power_le_border_words (by omega))

open Real in
/-- In the actual coefficient network both numbered destinations, both arc IDs, and
the lane's source interval can be generated directly in fifteen native instructions,
with no traversal of the bucket. -/
theorem exec_fixed_ports {b : ℝ} (hb : b ≤ 1) {n R s p links : ℕ}
    (hn : 16 ≤ n) (hR : 0 < R) (D : LinkerWords.Diagram p n links)
    (ν : Param (n * 2) s n →₀ ℕ) (low clock : ℕ) :
    let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
    let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
    let h := laneBits (2 * U) low
    ∀ (_ : 2 ^ low ≤ U) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
      (cap : advice.length + clock ≤ 2 ^ (h + low)) (v : Position h) (x : Data 15),
      x.regs 0 = h → x.regs 1 = low → x.regs 2 = PublicPorts.index v →
      let N := fixedNetwork D ν clock advice cap
      ∃ y, Exec w PublicPorts.code x y 15 ∧ y.mem = x.mem ∧
        y.regs 9 = PublicPorts.index (N.tgt (v, false)) ∧
        y.regs 10 = PublicPorts.index (N.tgt (v, true)) ∧
        y.regs 11 = v.2.val * 2 ^ low ∧ y.regs 12 = 2 ^ low ∧
        y.regs 13 = PublicPorts.arcIndex (v, false) ∧
        y.regs 14 = PublicPorts.arcIndex (v, true) := by
  intro U w h hs advice cap v x h0 h1 h2 N
  have hf := fits_iff.mp (border_port_words hb hn hR low hs)
  exact PublicPorts.exec v x h0 h1 h2 ((Nat.le_add_right _ _).trans hf.le)
    ((fits_iff.mpr hf).lt_of_pow_le (Nat.le_add_left _ _)).le

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
