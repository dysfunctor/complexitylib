/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalGatherBridges
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyDecisionCost
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalEntryBridge
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalRoom
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalAdmissionBounds

/-! # Arc counts and scalar estimates for the diagonal schedule -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.Circuits.Frontier.ShrinkPacking
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
open RecordWords.NativeLinked
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

/-- Summing any arc weight over all `2 * deg` half-arcs of every vertex counts each arc twice. -/
theorem sum_halfArc_eq_two_mul {outB deg r : ℕ} (L : Level outB deg r)
    (f : BinaryLane.Arc outB deg r → ℕ) :
    (∑ x : NumberedPosition outB r,
      ∑ side : Fin (deg + deg), f (L.halfArc x (finSumFinEquiv.symm side))) =
      2 * ∑ a : BinaryLane.Arc outB deg r, f a := by
  have split (x : NumberedPosition outB r) :=
    (Equiv.sum_comp finSumFinEquiv.symm (fun s => f (L.halfArc x s))).trans
      (Fintype.sum_sum_type _)
  simp_rw [split, Finset.sum_add_distrib]
  have reindex (g : BinaryLane.Arc outB deg r → ℕ) :
      (∑ x : NumberedPosition outB r, ∑ k : Fin deg, g ((x.1, k), x.2)) = ∑ a, g a := by
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [two_mul]
  exact congrArg₂ (· + ·) (reindex f)
    ((reindex (fun a => f (L.route.symm a))).trans (Equiv.sum_comp L.route.symm f))

/-- Under `DirectoryTape.PubOK`, summing the gathered arc widths across all vertices is at most
`2 * Rc`. -/
theorem sum_levelArcEntry_width_le_two_mul_Rc {outB deg r qDir Rc : ℕ}
    (L : Level outB deg r) (dir : DirectoryTape.Rec outB deg r qDir Rc)
    (hPub : DirectoryTape.PubOK dir) :
    let wFn (eIdx : ℕ) : ℕ :=
      if h : eIdx < outB * deg * 2 ^ r then
        DirectoryTape.width dir ((arcNumber outB deg r).symm ⟨eIdx, h⟩)
      else 0
    (∑ x : NumberedPosition outB r,
      ((List.ofFn (levelArcEntry L x.1)).map fun e =>
        wFn (e.1 + (e.2 ^^^ (BitString.equivFin r x.2).val))).sum) ≤ 2 * Rc := by
  intro wFn
  refine le_trans ?_ (Nat.mul_le_mul_left 2 hPub.1)
  rw [DirectoryTape.total, ← sum_halfArc_eq_two_mul L]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_le_sum fun side _ => ?_
  simp only [Function.comp_apply, ← arcNumber_halfArc_eq_xor L x.1 x.2 side,
    wFn, Fin.isLt, dite_true, Fin.eta, Equiv.symm_apply_apply, le_refl]

/-- Under `DirectoryTape.PubOK`, summing `(DirectoryTape.recvList L x dir).length` across all
vertices `x` is at most `2 * (outB * deg * 2 ^ r) * qDir + 2 * Rc`. -/
theorem sum_recvList_length_le {outB deg r qDir Rc : ℕ}
    (L : Level outB deg r) (dir : DirectoryTape.Rec outB deg r qDir Rc)
    (hPub : DirectoryTape.PubOK dir) :
    (∑ x : NumberedPosition outB r, (DirectoryTape.recvList L x dir).length) ≤
      2 * (outB * deg * 2 ^ r) * qDir + 2 * Rc := by
  simp only [DirectoryTape.recvList, List.length_flatten, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, DirectoryTape.block, List.length_append, List.length_ofFn,
    DirectoryTape.length_slice dir hPub]
  rw [sum_halfArc_eq_two_mul L (fun a => qDir + DirectoryTape.width dir a),
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_congr (arcNumber outB deg r), Fintype.card_fin, smul_eq_mul,
    Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hPub.1) _

/-! ### Growth estimates for the border parameters -/

private theorem two_pow_low_ge_rpow {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ (1 / 20 : ℝ) ≤ 4 * ((2 ^ (m.log2 / 20) : ℕ) : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [one_div, Real.rpow_inv_le_iff_of_pos hm0.le (by positivity) (by norm_num),
    show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpow : m ≤ (4 * 2 ^ (m.log2 / 20)) ^ 20 := by
    rw [show 4 = 2 ^ 2 by rfl, ← pow_add, ← pow_mul]
    exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact_mod_cast hpow

private theorem inputPortSize_le_twoLow_cube (h low kBus wc : ℕ)
    (hh : h + low ≤ wc + 1) (hk : kBus ≤ wc + 5) :
    inputPortSize h low 115 kBus wc + 1 ≤ 257 * 2 ^ low * (wc + 6) ^ 3 := by
  have hsq : (h + low) * (h + low) + 1 + h ≤ (wc + 6) ^ 2 := by
    have h1 : (h + low) * (h + low) ≤ (wc + 1) * (wc + 1) := Nat.mul_le_mul hh hh
    have h2 : (wc + 6) ^ 2 = (wc + 1) * (wc + 1) + 10 * wc + 35 := by ring
    omega
  have hcells : Butterfly.SlotDirection.cells h low + h ≤ (wc + 6) ^ 2 * 2 ^ low := by
    unfold Butterfly.SlotDirection.cells
    refine (Nat.add_le_add_left (Nat.le_mul_of_pos_right h (Nat.two_pow_pos low)) _).trans ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hsq
  have hwid : Butterfly.Clock.tickWidth 115 kBus wc + Butterfly.Clock.memoryWidth h low wc ≤
      256 * (wc + 6) := by
    simp only [Butterfly.Clock.tickWidth, Butterfly.Clock.memoryWidth,
      EventOutput.outputWidth, EventOutput.probeWidth, Butterfly.Memory.fields]
    omega
  refine (Nat.add_le_add (Nat.mul_le_mul hcells hwid)
    (show 0 < 2 ^ low * (wc + 6) ^ 3 by positivity)).trans_eq ?_
  ring

private theorem ticksPerPosition_le_linear {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (i t : Params) (per : ℕ) :
    ∃ C : ℕ, ∀ W, DecisionRoot.ticksPerPosition T i t per W ≤ C * (stageBits T W + 1) := by
  let fixed := DecisionRoot.ticksPerPosition T i t per 0
  let slope := 5 + 22 * (guessUnit T + indexUnit T)
  refine ⟨fixed + slope, fun W => ?_⟩
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
  dsimp only [fixed, slope, DecisionRoot.ticksPerPosition]
  ring_nf
  omega

/-- A stage index stores the field growth and a position in the input width. -/
theorem stageBits_le_size_add {K D : Type} [Field K] [Fintype D]
    (T : BlockTables K D) (W : ℕ) :
    stageBits T W ≤ W.size + T.fieldGrowth := by
  unfold stageBits growthBits
  have hW : Nat.clog 2 (W + 1) ≤ W.size := Nat.clog_le_of_le_pow (Nat.lt_size_self W)
  have hG : Nat.clog 2 (T.fieldGrowth + 1) ≤ T.fieldGrowth :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  omega

private theorem outputBases_mul_two_pow_le {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (v : T.Valid) :
    ∀ depth r n, T.outputBases depth n * 2 ^ r ≤ n * 2 ^ T.inputLanes r depth := by
  intro depth
  induction depth with
  | zero => exact fun _ _ => le_rfl
  | succ k ih =>
    intro r n
    exact (ih r (T.nextBases n)).trans
      ((Nat.le_mul_of_pos_right _ (Nat.zero_lt_two.trans v.positions)).trans_eq
        (T.positions_eq n (T.inputLanes r k)).symm)

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end
