/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalRoom
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeScheduleCapacity
import CslibFrontier.Foundations.Data.Nat.Log

/-!
# Structural growth in the diagonal schedule

One exponential in the depth bounds the growth of the width, the directory, and the
encoding of a compact head. The constants depend only on the fixed compressor.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule
open Cslib.Circuits.Frontier.SixPartyLayout.NativeShrinkLookupBatch

/-- A single `T`-only base `A_T ≥ 2` dominating every per-step exponential growth factor of the
compressor `T`. -/
@[expose] def localGrowthBase {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) : ℕ :=
  max 2 (max (2 * (T.fieldGrowth + 1))
    (max T.iterationFactor
      (max T.blockRecordFactor
        (max (divisor T.degrees)
          (max (2 ^ T.degrees.length) (T.nextBases 1))))))

theorem two_le_localGrowthBase {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) : 2 ≤ localGrowthBase T :=
  le_max_left ..

/-- Uniform `T`-only multiplier `mult ≥ 4` such that `localGrowthBase T ^ (40 * depth) ≤
T.contractionGrowth ^ (mult * depth)`. -/
@[expose] def localScheduleMult {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) : ℕ :=
  max 4 (40 * Nat.clog 2 (localGrowthBase T))

theorem localGrowthBase_pow_le {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (depth : ℕ) :
    localGrowthBase T ^ (40 * depth) ≤ T.contractionGrowth ^ (localScheduleMult T * depth) := by
  have h2 : 2 ≤ T.contractionGrowth :=
    (show 2 ≤ T.recordGrowth from le_max_left ..).trans (le_max_left ..)
  have h1 : localGrowthBase T ≤ 2 ^ Nat.clog 2 (localGrowthBase T) :=
    Nat.le_pow_clog Nat.one_lt_two _
  have h2' : 2 ^ Nat.clog 2 (localGrowthBase T) ≤
      T.contractionGrowth ^ Nat.clog 2 (localGrowthBase T) :=
    Nat.pow_le_pow_left h2 _
  calc localGrowthBase T ^ (40 * depth)
      ≤ (T.contractionGrowth ^ Nat.clog 2 (localGrowthBase T)) ^ (40 * depth) :=
        Nat.pow_le_pow_left (h1.trans h2') _
    _ = T.contractionGrowth ^ ((40 * Nat.clog 2 (localGrowthBase T)) * depth) := by
        rw [← pow_mul]; congr 1; ring
    _ ≤ T.contractionGrowth ^ (localScheduleMult T * depth) :=
        Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul_right depth (le_max_right 4 _))

-- X bounds both program lengths. Y bounds both the sizes of structural
-- constants and the lengths of lists, so each operation costs at most 64001 Y^4.
private theorem compactHead_combine_le {X Y R O M L : ℕ}
    (hx : 1 ≤ X) (hy : 1 ≤ Y) (hr : R ≤ X) (ho : O ≤ X) (hm : M ≤ Y) (hl : L ≤ Y) :
    2 * (R * (2 * (2 * (L * (2 * M + 1)) + 5 * M + 17) + 1)) + 1 +
        O * (2 * (2000 * (L + 1) ^ 3 * (M + 1)) + 1) ≤ 65000 * X * Y ^ 4 := by
  have hy4 := Nat.one_le_pow 4 Y hy
  have hreg : 2 * (2 * (L * (2 * M + 1)) + 5 * M + 17) + 1 ≤ 57 * Y ^ 4 := by
    calc
      _ ≤ 2 * (2 * (Y * (2 * Y + 1)) + 5 * Y + 17) + 1 := by gcongr
      _ ≤ _ := by linarith only [hy, Nat.le_self_pow (by decide : 2 ≠ 0) Y,
        Nat.pow_le_pow_right hy (by decide : 2 ≤ 4)]
  have hop : 2 * (2000 * (L + 1) ^ 3 * (M + 1)) + 1 ≤ 64001 * Y ^ 4 := by
    calc
      _ ≤ 2 * (2000 * (2 * Y) ^ 3 * (2 * Y)) + 1 := by gcongr <;> omega
      _ ≤ _ := by linarith only [hy4]
  calc
    _ ≤ 2 * (X * (57 * Y ^ 4)) + 1 + X * (64001 * Y ^ 4) := by gcongr
    _ ≤ _ := by linarith only [show 1 ≤ X * Y ^ 4 from Nat.mul_pos hx hy4]

private theorem compileCeiling_combine_le
    {qF deg port pow res sF mD gRes gPow fg A W0 wmax wpow : ℕ}
    (hA1 : 1 ≤ A) (hwmax : wmax ≤ A * (W0 + 1))
    (hwpow : wpow ≤ 2 * (fg + 1) * A * (2 * (W0 + 1))) :
    let K_c := qF + (2 * deg + 2 * 2 ^ port + 2) * ((2 ^ port + 1) + (pow + 1) + res + 2) +
      sF * ((mD + 2) * ((gRes + 1) * (gPow + 1)) + 1)
    let C_ceil := K_c * (2 * (2 * (fg + 1)) + 3)
    max (qF * (wmax + wpow + 1))
      (max ((2 * deg + 2 * 2 ^ port + 2) *
          ((2 ^ port + 1) * wmax + (wmax + 1) * (pow + 1) + wpow + res + 1))
        (sF * ((mD * wmax + wmax + 1) * ((gRes + 1) * (gPow + 1)) + wpow))) ≤
      C_ceil * A ^ 2 * (W0 + 1) := by
  intro K_c C_ceil
  -- Each of the three ceilings is affine in the two varying quantities.
  let X := wmax + wpow + 1
  have hX : X ≤ (2 * (2 * (fg + 1)) + 3) * (A ^ 2 * (W0 + 1)) := by
    refine le_trans ?_ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2 ≠ 0) A)))
    unfold X
    linarith only [hwmax, hwpow, show 1 ≤ A * (W0 + 1) from Nat.mul_pos hA1 (Nat.succ_pos W0)]
  have htotal : K_c * X ≤ C_ceil * A ^ 2 * (W0 + 1) := by
    unfold C_ceil
    rw [Nat.mul_assoc, Nat.mul_assoc K_c]
    exact Nat.mul_le_mul_left _ hX
  have scale {c v a : ℕ} (h : c * a ≤ K_c) (hv : v ≤ a * X) : c * v ≤ K_c * X := by
    refine (Nat.mul_le_mul_left c hv).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right X h
  refine le_trans (max_le ?_ (max_le ?_ ?_)) htotal
  · exact Nat.mul_le_mul_right X (by unfold K_c; omega)
  · apply scale (a := (2 ^ port + 1) + (pow + 1) + res + 2) (by unfold K_c; omega)
    have h1 := Nat.mul_le_mul_left (2 ^ port + 1) (by unfold X; omega : wmax ≤ X)
    have h2 := Nat.mul_le_mul_right (pow + 1) (by unfold X; omega : wmax + 1 ≤ X)
    have h3 := Nat.le_mul_of_pos_right (res + 1) (by unfold X; omega : 0 < X)
    linarith only [h1, h2, h3, show wpow ≤ X by unfold X; omega]
  · apply scale (a := (mD + 2) * ((gRes + 1) * (gPow + 1)) + 1) (by unfold K_c; omega)
    have h1 : mD * wmax + wmax + 1 ≤ (mD + 2) * X := by
      rw [Nat.add_mul]
      have := Nat.mul_le_mul_left mD (by unfold X; omega : wmax ≤ X)
      have hw : wmax + 1 ≤ X := by unfold X; omega
      omega
    linarith only [Nat.mul_le_mul_right ((gRes + 1) * (gPow + 1)) h1,
      show wpow ≤ X by unfold X; omega]

/-- A counter starting at most at `c` and adding at most `c * b ^ k` at step `k`
stays within the same geometric bound when `b ≥ 2`. -/
private theorem geometric_count_le (f : ℕ → ℕ) {c b : ℕ} (hb : 2 ≤ b) (h₀ : f 0 ≤ c)
    (step : ∀ k, f (k + 1) ≤ f k + b ^ k * c) (n : ℕ) : f n ≤ c * b ^ n := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    calc
      f (n + 1) ≤ c * b ^ n + b ^ n * c := (step n).trans (Nat.add_le_add_right ih _)
      _ = c * b ^ n * 2 := by rw [mul_comm (b ^ n) c, mul_two]
      _ ≤ c * b ^ (n + 1) := by
        rw [pow_succ, ← mul_assoc]
        exact Nat.mul_le_mul_left _ hb

/-- Bounds at a given depth and input width. The factor `A` may grow with depth,
while the coefficient `C` is fixed by the compressor. -/
structure LocalStructureBounds {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (depth W0 A C : ℕ) : Prop where
  leaves : iterLeafCountBound T.degrees depth ≤ C * A ^ 2
  ops : iterOpsCountBound T.degrees depth ≤ C * A ^ 2
  maps : blocksMapCountBound T.degrees depth ≤ C * A ^ 2
  halo : unionLengthBound T depth W0 ≤ C * A ^ 3 * (W0.size + depth + 1)
  head : compactHeadSizeBound T depth W0 ≤ C * A ^ 16 * (W0.size + depth + 1) ^ 4
  compile : compileCeiling T depth W0 W0 ≤ C * A ^ 2 * (W0 + 1)
  padded : localPadded T depth W0 ≤ C * A ^ 4 * (W0 + 1)
  copies : localCopyBound T depth W0 ≤ C * A ^ 3 * (W0 + 1)
  field : T.fieldGrowth ^ depth ≤ A
  divisor_le : divisor T.degrees ^ depth ≤ A
  layouts : 2 ^ (depth * T.degrees.length) ≤ A
  outputs : ∀ n, T.outputBases depth n ≤ n * A

/-- Every structural quantity is dominated by a constant depending only on `T` times a
small power of `localGrowthBase T ^ depth` and the indicated width factor. -/
theorem exists_local_structural_bounds {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) :
    ∃ C_T : ℕ, 1 ≤ C_T ∧ ∀ depth W0 : ℕ,
      LocalStructureBounds T depth W0 (localGrowthBase T ^ depth) C_T := by
  set B := localGrowthBase T
  have hB : localGrowthBase T ≤ B := le_rfl
  simp only [localGrowthBase, max_le_iff] at hB
  obtain ⟨h2B, hfgB, hitB, hbrB, hdivB, hlayB, hnbB⟩ := hB
  have hdp : ∀ d : ℕ, d + 1 ≤ B ^ d := fun d =>
    Nat.le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_left h2B d)
  have hStage : ∀ d W0, stageBits T W0 + d * growthBits T ≤
      (growthBits T + 2) * (W0.size + d + 1) := by
    intro d W0
    unfold stageBits
    have hclog : Nat.clog 2 (W0 + 1) ≤ W0.size :=
      Nat.clog_le_of_le_pow (Nat.lt_size_self W0)
    nlinarith
  have hWordMax : ∀ d W0, 2 ^ (stageBits T W0 + d * growthBits T) ≤
      (2 * (T.fieldGrowth + 1)) * B ^ d * (2 * (W0 + 1)) := by
    intro d W0
    unfold stageBits
    have hpow : 2 ^ (growthBits T + Nat.clog 2 (W0 + 1) + d * growthBits T) =
        2 ^ growthBits T * (2 ^ growthBits T) ^ d * 2 ^ Nat.clog 2 (W0 + 1) := by
      rw [← pow_mul, pow_add, pow_add, Nat.mul_comm d, mul_right_comm]
    rw [hpow]
    have hg : 2 ^ growthBits T ≤ 2 * (T.fieldGrowth + 1) :=
      Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero _)
    exact Nat.mul_le_mul (Nat.mul_le_mul hg (Nat.pow_le_pow_left (hg.trans hfgB) d))
      (Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero _))
  let C_leaf := blockLeafCountBound T.degrees + 1
  let C_ops := blockOpsCountBound T.degrees + 2
  let C_map := 1 + shrinksMapCountBound T.degrees
  let C_union := (blockRowFactor T.port T.degrees + 1) * (8 + 2 ^ T.port * Fintype.card D) *
    (growthBits T + 2)
  let C_qty := (8 + 2 ^ T.port * Fintype.card D) * blockRowFactor T.port T.degrees +
    (T.degrees.length + 1)
  let C_reg := 1 + 5 * C_qty + C_leaf * blocksMaxRegCount T + 6 * T.degree + 7
  -- The common head coefficient only has to dominate each contribution.
  set C := max 1 <| max C_reg <| max C_ops <| max C_union <| max (qtyConstBound T) <|
    max (blocksLeafMaxConst T) <| max (growthBits T + 2) <| max (qtyListBound T) <|
    max (blocksLeafMaxL T) (T.degree + T.degree) with hC
  have hcMax := hC.ge
  simp only [max_le_iff] at hcMax
  obtain ⟨hc, hreg, hops, hunion, hqty, hconst, hgrowth, hlist, hmax, hdegree⟩ := hcMax
  let C_head := 65000 * C ^ 5
  let C_ceil := (qtyValFactor T +
      (2 * T.degree + 2 * 2 ^ T.port + 2) *
        ((2 ^ T.port + 1) + (T.power + 1) + T.resolution + 2) +
      shrinksMaxValFactor T.port T.degrees *
        ((maxStageDeg T.port T.degrees + 2) * ((T.grid.resolution + 1) * (T.grid.power + 1)) + 1)) *
    (2 * (2 * (T.fieldGrowth + 1)) + 3)
  let C_pad := C_ops * (1024 * (C_ceil + 1))
  let C_copy := C_map * 2
  set C_T := max 1 <| max C_leaf <| max C_ops <| max C_map <| max C_union <|
    max C_head <| max C_ceil <| max C_pad C_copy with hCT
  have hmaxT := hCT.ge
  simp only [max_le_iff] at hmaxT
  obtain ⟨h1, hLeaf, hOps, hMap, hUnion, hHead, hCeil, hPad, hCopy⟩ := hmaxT
  refine ⟨C_T, h1, fun depth W0 => ?_⟩
  set A := B ^ depth
  have hBpos := Nat.zero_lt_two.trans_le h2B
  have hA1 : 1 ≤ A := Nat.one_le_pow _ _ hBpos
  have hA2 : A ≤ A ^ 2 := Nat.le_self_pow (by decide) _
  have hA3 : A ^ 2 ≤ A ^ 3 := Nat.pow_le_pow_right hA1 (by decide)
  have hfgA : T.fieldGrowth ^ depth ≤ A :=
    Nat.pow_le_pow_left (by omega : T.fieldGrowth ≤ B) depth
  have hdivA : divisor T.degrees ^ depth ≤ A := Nat.pow_le_pow_left hdivB depth
  have hlayA : 2 ^ (depth * T.degrees.length) ≤ A := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hlayB depth
  have hitA : T.iterationFactor ^ depth ≤ A := Nat.pow_le_pow_left hitB depth
  have hbrA : T.blockRecordFactor ^ depth ≤ A := Nat.pow_le_pow_left hbrB depth
  have hnbA : T.nextBases 1 ^ depth ≤ A := Nat.pow_le_pow_left hnbB depth
  have hd1 : depth + 1 ≤ A := hdp depth
  have hd0 : depth ≤ A := (Nat.le_succ depth).trans hd1
  -- Leaves, operations and map copies all add one batch per level.
  have hLeaf' : iterLeafCountBound T.degrees depth ≤ C_leaf * A ^ 2 := by
    refine le_trans (geometric_count_le (iterLeafCountBound T.degrees) h2B ?_ ?_ depth)
      (Nat.mul_le_mul_left C_leaf hA2)
    · simp [iterLeafCountBound, C_leaf]
    intro k
    rw [iterLeafCountBound, add_comm]
    exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.pow_le_pow_left hdivB k) (Nat.le_succ _)) _
  have hOps' : iterOpsCountBound T.degrees depth ≤ C_ops * A ^ 2 := by
    refine le_trans (geometric_count_le (iterOpsCountBound T.degrees) h2B ?_ ?_ depth)
      (Nat.mul_le_mul_left C_ops hA2)
    · simp [iterOpsCountBound, C_ops]
    intro k
    have h := Nat.mul_le_mul_right (blockOpsCountBound T.degrees) (Nat.pow_le_pow_left hdivB k)
    have hpos := Nat.one_le_pow k B hBpos
    rw [iterOpsCountBound]
    dsimp only [C_ops]
    rw [Nat.mul_add]
    omega
  have hMap' : blocksMapCountBound T.degrees depth ≤ C_map * A ^ 2 := by
    refine le_trans (geometric_count_le (blocksMapCountBound T.degrees) h2B ?_ ?_ depth)
      (Nat.mul_le_mul_left C_map hA2)
    · simp [blocksMapCountBound]
    intro k
    rw [blocksMapCountBound]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hdivB k)) _
  have hUnion' : unionLengthBound T depth W0 ≤ C_union * A ^ 3 * (W0.size + depth + 1) := by
    unfold unionLengthBound
    have hst := hStage depth W0
    calc
      _ ≤ A * (A * (blockRowFactor T.port T.degrees + 1) * A *
            (8 + 2 ^ T.port * Fintype.card D) * ((growthBits T + 2) * (W0.size + depth + 1))) := by
          gcongr
          exact Nat.le_succ _
      _ = C_union * A ^ 3 * (W0.size + depth + 1) := by dsimp [C_union]; ring
  have hQtyLen : qtyListLenBound T depth ≤ C_qty * A ^ 2 := by
    unfold qtyListLenBound
    calc
      _ ≤ (8 + 2 ^ T.port * Fintype.card D) * (A * blockRowFactor T.port T.degrees * A) +
          A * (T.degrees.length + 1) * A := by gcongr
      _ = C_qty * A ^ 2 := by dsimp [C_qty]; ring
  have hRegLen : compactHeadRegLenBound T depth + 7 ≤ C_reg * A ^ 2 := by
    have hpos : 1 ≤ A ^ 2 := hA1.trans hA2
    unfold compactHeadRegLenBound
    calc
      _ ≤ A ^ 2 + 5 * (C_qty * A ^ 2) + (C_leaf * A ^ 2) * blocksMaxRegCount T +
          6 * T.degree * A ^ 2 + 7 * A ^ 2 := by
        gcongr ?_ + 5 * ?_ + ?_ * _ + ?_ + ?_ <;> exact Nat.le_mul_of_pos_right _ hpos
      _ = _ := by unfold C_reg; ring
  have hHead' : compactHeadSizeBound T depth W0 ≤ C_head * A ^ 16 * (W0.size + depth + 1) ^ 4 := by
    let S := W0.size + depth + 1
    let X := C * A ^ 2
    let Y := C * (A ^ 3 * S)
    have hs : 1 ≤ S := Nat.succ_pos _
    have ha : A ^ 2 ≤ A ^ 3 * S := hA3.trans (Nat.le_mul_of_pos_right _ hs)
    have hcx : C ≤ X := Nat.le_mul_of_pos_right _ (hA1.trans hA2)
    have hxy : X ≤ Y := Nat.mul_le_mul_left _ ha
    have hcy := hcx.trans hxy
    have hr : compactHeadRegLenBound T depth + 7 ≤ X :=
      hRegLen.trans (Nat.mul_le_mul_right _ hreg)
    have ho : iterOpsCountBound T.degrees depth ≤ X :=
      hOps'.trans (Nat.mul_le_mul_right _ hops)
    have hd : divisor T.degrees ^ depth ≤ Y :=
      (hdivA.trans (hA2.trans ha)).trans (Nat.le_mul_of_pos_left _ hc)
    have hb : T.blockRecordFactor ^ depth * (T.degree + T.degree) ≤ Y := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul hdegree (hbrA.trans (hA2.trans ha))
    have hu : unionLengthBound T depth W0 ≤ Y := by
      rw [Nat.mul_assoc] at hUnion'
      exact hUnion'.trans (Nat.mul_le_mul_right _ hunion)
    have hst : stageBits T W0 + depth * growthBits T ≤ Y :=
      (hStage depth W0).trans (Nat.mul_le_mul hgrowth
        (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hA1)))
    have hM : compactHeadM T depth W0 ≤ Y := by
      simp only [compactHeadM, max_le_iff]
      exact ⟨hr.trans hxy, hu, hqty.trans hcy, hconst.trans hcy, hb, hd⟩
    have hL : compactHeadL T depth W0 ≤ Y := by
      simp only [compactHeadL, max_le_iff]
      exact ⟨hst, hlist.trans hcy, hmax.trans hcy, hb, hd, hc.trans hcy⟩
    refine (compactHead_combine_le (hc.trans hcx) (hc.trans hcy)
      ((Nat.le_add_right _ 7).trans hr) ho hM hL).trans ?_
    have scale (c a z : ℕ) : 65000 * (c * a ^ 2) * (c * (a ^ 3 * z)) ^ 4 =
        65000 * c ^ 5 * a ^ 14 * z ^ 4 := by ring
    exact (scale C A S).le.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hA1 (by decide : 14 ≤ 16))))
  have hCeil' : compileCeiling T depth W0 W0 ≤ C_ceil * A ^ 2 * (W0 + 1) := by
    unfold compileCeiling qtyCeiling refreshLeafCeiling shrinkLeafCeiling
    exact compileCeiling_combine_le hA1 (Nat.mul_le_mul_right _ hfgA) (hWordMax depth W0)
  have hPad' : localPadded T depth W0 ≤ C_pad * A ^ 4 * (W0 + 1) := by
    unfold localPadded
    have h1 : compileCeiling T depth W0 W0 + 1 ≤ (C_ceil + 1) * (A ^ 2 * (W0 + 1)) := by
      rw [Nat.succ_mul, ← Nat.mul_assoc]
      exact Nat.add_le_add hCeil' (Nat.mul_pos (Nat.one_le_pow 2 A hA1) (Nat.succ_pos W0))
    calc _ ≤ (C_ops * A ^ 2) * (1024 * ((C_ceil + 1) * (A ^ 2 * (W0 + 1)))) :=
          Nat.mul_le_mul hOps' (Nat.mul_le_mul_left 1024 h1)
      _ = C_pad * A ^ 4 * (W0 + 1) := by dsimp only [C_pad]; ring
  have hCopy' : localCopyBound T depth W0 ≤ C_copy * A ^ 3 * (W0 + 1) := by
    unfold localCopyBound
    have h1 : T.fieldGrowth ^ depth * (W0 + 1) + 1 ≤ 2 * (A * (W0 + 1)) := by
      rw [two_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hfgA) (Nat.mul_pos hA1 (Nat.succ_pos W0))
    calc _ ≤ (C_map * A ^ 2) * (2 * (A * (W0 + 1))) := Nat.mul_le_mul hMap' h1
      _ = C_copy * A ^ 3 * (W0 + 1) := by dsimp [C_copy]; ring
  refine ⟨hLeaf'.trans ?_, hOps'.trans ?_, hMap'.trans ?_, hUnion'.trans ?_, hHead'.trans ?_,
    hCeil'.trans ?_, hPad'.trans ?_, hCopy'.trans ?_, hfgA, hdivA, hlayA, fun n => by
      rw [T.outputBases_eq_mul_pow]
      exact Nat.mul_le_mul_left n hnbA⟩
  all_goals gcongr

/-- One scaled-width bound controls the initial and final widths and the number of
bits in every directory entry. -/
theorem diagonal_dimension_bounds
    {K D : Type} [Field K] [Fintype D] [DecidableEq D] (T : BlockTables K D)
    {depth W0 m : ℕ} (hwidth : localGrowthBase T ^ depth * (W0 + 1) ≤ m) :
    W0 + 1 ≤ m ∧ Capacity.width T depth W0 ≤ m ∧
      Nat.clog 2 (T.fieldGrowth ^ depth * (W0 + 1) + 1) ≤ m.log2 + 1 := by
  have hfg : T.fieldGrowth + 1 ≤ localGrowthBase T :=
    (by omega : T.fieldGrowth + 1 ≤ 2 * (T.fieldGrowth + 1)).trans
      ((le_max_left ..).trans (le_max_right ..))
  have hcap : Capacity.width T depth W0 ≤ m :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hfg depth)).trans hwidth
  have hpos : 0 < localGrowthBase T := lt_of_lt_of_le (by decide) (two_le_localGrowthBase T)
  refine ⟨(Nat.le_mul_of_pos_left _ (Nat.pow_pos hpos)).trans hwidth, hcap, ?_⟩
  apply (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
  exact Nat.succ_le_of_lt (lt_of_le_of_lt
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) depth)).trans hcap)
    (Nat.lt_log2_self (n := m)))

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end
