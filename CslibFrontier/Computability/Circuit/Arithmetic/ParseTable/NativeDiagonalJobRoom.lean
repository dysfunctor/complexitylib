/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalExpansion
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalFixedVerifier

/-! # Local job size bounds for the diagonal verifier -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.MultiTapeTM.Universal
open Cslib.WordRAM
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.Probe.NativeTraceCheck
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open CompressorClaims
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule
open Cslib.Circuits.Frontier.SixPartyLayout.NativeShrinkLookupBatch
open Turing.MultiTapeTM

/-- The fields charged to a single cursor-zero window in the per-job budget. -/
@[expose] def DiagonalWindowRoom (rV wc low : ℕ) (x : FreeWindowParams) : Prop :=
  x.w ≤ wc ∧ x.wc ≤ wc + 1 ∧
  x.n.size ≤ wc + 1 ∧ x.t.size ≤ wc + 1 ∧ x.pc.size ≤ wc + 1 ∧
  x.adviceLen.size ≤ wc + 1 ∧ x.R.size ≤ wc + 1 ∧ x.sz.size ≤ wc + 1 ∧
  x.first.size ≤ wc + 1 ∧ x.count.size ≤ wc + 1 ∧ x.baseL.size ≤ wc + 1 ∧
  x.baseG.size ≤ wc + 1 ∧
  x.origStartRow.length ≤ rV + 2 ∧ (∀ z ∈ x.origStartRow, z.size ≤ wc + 1) ∧
  x.addrsL.length ≤ 2 * 2 ^ low + 8 ∧ (∀ z ∈ x.addrsL, z.size ≤ wc + 1) ∧
  x.valsL.length ≤ 2 * 2 ^ low + 8 ∧ (∀ z ∈ x.valsL, z.size ≤ wc + 1) ∧
  x.addrsG.length ≤ 2 * 2 ^ low + 4 ∧ (∀ z ∈ x.addrsG, z.size ≤ wc + 1) ∧
  x.valsG.length ≤ 2 * 2 ^ low + 4 ∧ (∀ z ∈ x.valsG, z.size ≤ wc + 1) ∧
  x.querySlice.length ≤ 2 ^ low ∧ (∀ z ∈ x.querySlice, z.size ≤ wc + 1)

private theorem slice_size_bound {α : Type} (l : List α) (f : α → ℕ) (start count w : ℕ)
    (hf : ∀ a, f a < 2 ^ w) :
    ∀ z ∈ ((l.map f).drop start).take count, z.size ≤ w := by
  intro z hz
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop (List.mem_of_mem_take hz))
  exact Nat.size_le.mpr (hf a)

/-- All advice slices, literal indices and query words fit the common window budget. -/
theorem diagonal_window_bounds
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (checker : Desc) (R sz h low clock m_lit : ℕ)
    (ν : Param (n * 2) sz n →₀ ℕ) (ℓ : ℕ)
    (ht : 2 ≤ t) (hfit : WriterFits rV (w + 1) n t)
    (hn : Fits (w + 1) n) (htw : Fits (w + 1) t) (hpc : Fits (w + 1) pc)
    (ha : Fits (w + 1) adviceV.length) (hR : Fits (w + 1) R) (hsz : Fits (w + 1) sz)
    (hm : m_lit ≤ 2 ^ (w + 1)) (hrow : origStartRow.length ≤ rV + 2)
    (hbits : ∀ z ∈ origStartRow, z.bits.length ≤ w + 1)
    (hν : ∀ a, Fits (w + 1) (ν a)) :
    DiagonalWindowRoom rV (w + 1) low
      (freeWindowForLane emit addr sel cmp family alu w n t p pc origStartRow adviceV dst checker
        R (w + 1) sz h low clock m_lit ν ℓ) := by
  let x := freeWindowForLane emit addr sel cmp family alu w n t p pc origStartRow adviceV dst
    checker R (w + 1) sz h low clock m_lit ν ℓ
  have small : ∀ z ≤ 2 ^ (w + 1), z.size ≤ w + 1 + 1 := by
    intro z hz
    apply Nat.size_le.mpr
    rw [pow_succ]
    have : 0 < 2 ^ (w + 1) := by positivity
    omega
  have fits : ∀ z, Fits (w + 1) z → z.size ≤ w + 1 + 1 :=
    fun z hz => small z (Nat.le_of_lt hz)
  have first : x.first ≤ m_lit := min_le_left _ _
  have count : x.count ≤ m_lit := (Nat.sub_le ..).trans (min_le_left _ _)
  have hc : x.count ≤ 2 ^ low := freeWindowForLane_count_le ..
  obtain ⟨_, _, _, _, _, _, _, hL, hG, _, _⟩ :=
    computeRangesSpec_eq_freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow
      adviceV checker R (w + 1) sz h low clock m_lit ν ℓ 0 0 0 0 0 ht hfit
  have bl : x.baseL ≤ adviceV.length := (Nat.le_add_right ..).trans hL
  have bg : x.baseG ≤ adviceV.length := (Nat.le_add_right ..).trans hG
  have l := windowLinkRange_len_le emit addr sel cmp family alu w n t p pc dst ht hfit
    adviceV.length x.first x.count
  have g := windowGateRange_len_le emit addr sel cmp family alu w n t p pc dst checker ht hfit
    adviceV.length R x.first x.count
  have cl : 2 * x.count + 8 ≤ 2 * 2 ^ low + 8 := by omega
  have cg : 2 * x.count + 4 ≤ 2 * 2 ^ low + 4 := by omega
  refine ⟨Nat.le_succ _, Nat.le_succ _, fits _ hn, fits _ htw, fits _ hpc, fits _ ha, fits _ hR,
    fits _ hsz, small _ (first.trans hm), small _ (count.trans hm),
    small _ (bl.trans (Nat.le_of_lt ha)), small _ (bg.trans (Nat.le_of_lt ha)), hrow, ?_,
    (List.length_take_le ..).trans (l.trans cl), ?_, (List.length_take_le ..).trans (l.trans cl),
    ?_, (List.length_take_le ..).trans (g.trans cg), ?_,
    (List.length_take_le ..).trans (g.trans cg), ?_, ?_, ?_⟩
  · intro z hz
    rw [← Nat.size_eq_bits_len]
    exact Nat.le.step (hbits z hz)
  · exact slice_size_bound adviceV (·.1.val) _ _ _ fun a => a.1.isLt
  · exact slice_size_bound adviceV (·.2.val) _ _ _ fun a => a.2.isLt.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  · exact slice_size_bound adviceV (·.1.val) _ _ _ fun a => a.1.isLt
  · exact slice_size_bound adviceV (·.2.val) _ _ _ fun a => a.2.isLt.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  · apply le_trans _ hc
    simp only [freeWindowForLane, List.length_map, List.length_range, x]
    omega
  · intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    dsimp only
    split
    · exact fits _ (hν _)
    · exact small _ (Nat.zero_le _)

/-- Uniform upper bound on the portion of a job shared across a whole orbit. -/
@[expose] def diagonalBaseLength {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (depth Wd root m padded qDir wc hdrBound : ℕ) : ℕ :=
  2 * root + 2 * m.size + 2 * padded.size + 2 * qDir +
    2 * (compactHeadSizeBound T depth Wd * (Wd.size + 1)) +
    2 * (130 * (wc + 1) + 600) + 4 * hdrBound +
    BinaryLane.divisor T.degrees ^ depth * (2 * (2 * (wc + 1) + 1 + (wc + 1)) + 1) + 8

/-- Per-job consequence of the diagonal resource theorem, before choosing an orbit. -/
@[expose] def DiagonalJobBudget {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (depth W0 rV wc low root m padded qDir digits hdrBound c_loc d_loc n :
      ℕ) : Prop :=
  ∀ (base : LocalJobBase) (lane : LocalJobLane) (claims haloWords : List ℕ)
    (recv : List Bool),
  base.root = root → base.capBin = padded →
  (eLocalJobBase base).length ≤ diagonalBaseLength T depth W0 root m padded qDir wc hdrBound →
  lane.shift.length ≤ wc + 1 →
  lane.windowParams.length ≤ BinaryLane.divisor T.degrees ^ depth →
  (∀ ox ∈ lane.windowParams, match ox with
    | none => True
    | some x => DiagonalWindowRoom rV wc low x) →
  claims.length ≤ ScalarIndex.size K →
  (∀ z ∈ claims, z.size ≤ digits) →
  haloWords.length ≤ unionLengthBound T depth W0 →
  (∀ z ∈ haloWords, z.size ≤ 1) →
  recv.length ≤ (T.degree + T.degree) * (qDir + 2 ^ qDir) →
  let j := mkLocalJob base lane claims haloWords recv
  (eLocalJob j).length ≤ n.sqrt ∧
  c_loc * ((eLocalJob j).length + localJobLen j + 1) ^ d_loc ≤ n ^ 20

/-- Resource bounds for the compiler, the private processor and its encoded jobs,
at one choice of the public width and local clock. -/
structure DiagonalJobRoom {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (depth W rV wc m hdrBound c_loc d_loc n : ℕ) : Prop where
  compile : compileCeiling T depth W W ≤ clockRoot m ^ 10
  clock : m ≤ clockRoot m ^ 40
  padded : localPadded T depth W ≤ clockRoot m ^ 10
  low : 2 ^ (m.log2 / 20) ≤ clockRoot m ^ 10
  budget : DiagonalJobBudget T depth W rV wc (m.log2 / 20) (clockRoot m) m
    (localPadded T depth W) (Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1)) m.log2
    hdrBound c_loc d_loc n

private theorem lane_length_bound {m rV wc low divPow : ℕ} (lane : LocalJobLane)
    (hm : (1 : ℝ) ≤ m)
    (h2low : ((2 ^ low : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 20 : ℝ))
    (hWc : ((wc + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 80 : ℝ))
    (hdiv : (divPow : ℝ) ≤ (m : ℝ) ^ (1 / 800 : ℝ))
    (hShift : lane.shift.length ≤ wc + 1) (hWinLen : lane.windowParams.length ≤ divPow)
    (hWin : ∀ ox ∈ lane.windowParams, match ox with
      | none => True
      | some x => DiagonalWindowRoom rV wc low x) :
    ((eLocalJobLane lane).length : ℝ) ≤ (120 * (rV : ℝ) + 4000) * (m : ℝ) ^ (1 / 5 : ℝ) := by
  let W_win : ℕ := 2 * wc + 2 * (wc + 1) + 20 * (wc + 1) + 20 +
    2 * ((rV + 2 + (2 * 2 ^ low + 8) + (2 * 2 ^ low + 8) + (2 * 2 ^ low + 4) +
      (2 * 2 ^ low + 4) + 2 ^ low) * (2 * (wc + 1) + 1))
  have hEachWin : ∀ ox ∈ lane.windowParams, match ox with
      | none => True
      | some x => (eFreeWindowParamsBin x).length ≤ W_win := by
    intro ox hox
    have hx := hWin ox hox
    cases ox with
    | none => trivial
    | some x =>
      rcases hx with ⟨hxw, hxwc, hxn, hxt, hxpc, hxadv, hxR, hxsz, hxf, hxc, hxbL, hxbG,
        hxRowL, hxRow, hxALL, hxAL, hxVLL, hxVL, hxAGL, hxAG, hxVGL, hxVG, hxQL, hxQ⟩
      refine (length_eFreeWindowParamsBin_le x
        ⟨hxn, hxt, hxpc, hxadv, hxR, hxsz, hxf, hxc, hxbL, hxbG⟩
        hxRow hxAL hxVL hxAG hxVG hxQ).trans ?_
      dsimp only [W_win]
      gcongr
  have hLaneLen : (eLocalJobLane lane).length ≤
      2 * (wc + 1) + 1 + divPow * (2 * (W_win + 1) + 1) :=
    (length_eLocalJobLane_le lane (W_win := W_win) hEachWin).trans (by
      have h1 := Nat.mul_le_mul_right (2 * (W_win + 1) + 1) hWinLen
      omega)
  -- A window has O(z) words of O(z) bits each, and a lane has at most z windows.
  let z := (m : ℝ) ^ (1 / 20 : ℝ)
  have hz : 1 ≤ z := Real.one_le_rpow hm (by norm_num)
  have hz2 := le_self_pow₀ hz (by decide : 2 ≠ 0)
  have hz3 := le_self_pow₀ hz (by decide : 3 ≠ 0)
  have hw : (wc : ℝ) + 1 ≤ 2 * z := by
    rw [← Nat.cast_add_one]
    exact hWc.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hm (by norm_num)) (by norm_num))
  have hItems : ((rV + 2 + (2 * 2 ^ low + 8) + (2 * 2 ^ low + 8) + (2 * 2 ^ low + 4) +
      (2 * 2 ^ low + 4) + 2 ^ low : ℕ) : ℝ) ≤ ((rV : ℝ) + 35) * z := by
    have hl : (2 : ℝ) ^ low ≤ z := by exact_mod_cast h2low
    push_cast
    linarith only [hl, hz, le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) rV) hz]
  have hWindow : ((2 * (W_win + 1) + 1 : ℕ) : ℝ) ≤ (20 * (rV : ℝ) + 900) * z ^ 2 := by
    have hProd := mul_le_mul hItems
      (by linarith only [hw, hz] : 2 * ((wc : ℝ) + 1) + 1 ≤ 5 * z)
      (by positivity) (by positivity)
    unfold W_win
    push_cast at hProd ⊢
    linarith only [hProd, hw, hz, hz2]
  have hD : (divPow : ℝ) ≤ z := hdiv.trans (Real.rpow_le_rpow_of_exponent_le hm (by norm_num))
  have hProd := mul_le_mul hD hWindow (by positivity) (by positivity)
  have hLane := (Nat.cast_le (α := ℝ)).mpr hLaneLen
  have hCube : z ^ 3 ≤ (m : ℝ) ^ (1 / 5 : ℝ) := by
    unfold z
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hCube (by positivity))
  push_cast at hLane hProd
  linarith only [hLane, hProd, hw, hz, hz3, show 0 ≤ (rV : ℝ) * z ^ 3 by positivity]

/-- Bound a job by its encoded base, the window and directory dimensions, and the
maximum lengths of its claims and halo. The same bound covers every physical orbit. -/
theorem diagonal_job_budget {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) {depth W0 rV wc low root m padded qDir hdrBound c_loc d_loc n C_T : ℕ}
    (hm1 : (1 : ℝ) ≤ m) (hCT1 : 1 ≤ C_T)
    (h2low : ((2 ^ low : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 20 : ℝ))
    (hWc : ((wc + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 80 : ℝ))
    (hdiv : ((BinaryLane.divisor T.degrees ^ depth : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 800 : ℝ))
    (hUnionR : (unionLengthBound T depth W0 : ℝ) ≤ 3 * (C_T : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ))
    (hPad_root : padded ≤ root ^ 10)
    (hPad : (padded : ℝ) ≤ (C_T : ℝ) * (m : ℝ) ^ (1 / 5 : ℝ))
    (hBaseR : (diagonalBaseLength T depth W0 root m padded qDir wc hdrBound : ℝ) ≤
      (600 * (C_T : ℝ) + 1800) * (m : ℝ) ^ (13 / 400 : ℝ))
    (hLog1 : ((m.log2 + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 80 : ℝ))
    (hqDir_le : qDir ≤ m.log2 + 1)
    (h2qDirR : ((2 ^ qDir : ℕ) : ℝ) ≤ 4 * (m : ℝ) ^ (1 / 8 + 1 / 800 : ℝ))
    (hKM : ((5000 * C_T * (rV + ScalarIndex.size K + T.degree + 200) : ℕ) : ℝ) *
      (m : ℝ) ^ (1 / 5 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ))
    (hSqrt : (m : ℝ) ^ (1 / 4 : ℝ) ≤ (n.sqrt : ℝ))
    (hCloc : (c_loc : ℝ) * ((m : ℝ) ^ (1 / 4 : ℝ)) ^ d_loc ≤ (n : ℝ) ^ (20 : ℕ)) :
    DiagonalJobBudget T depth W0 rV wc low root m padded qDir m.log2 hdrBound c_loc d_loc n := by
  intro base lane claims haloWords recv hbr hbp hBaseLen hShift hWinLen hWin hClaimsLen hClaims
    hHaloLen hHalo hRecv j
  let cardK := ScalarIndex.size K
  let deg := T.degree
  let digits := m.log2
  have hExpMono : ∀ {x y : ℝ}, x ≤ y → (m : ℝ) ^ x ≤ (m : ℝ) ^ y := fun hxy =>
    Real.rpow_le_rpow_of_exponent_le hm1 hxy
  -- Charge all five pieces against the same fifth root of the local clock.
  have grow {a x : ℝ} (ha : 0 ≤ a) (hx : x ≤ 1 / 5) :
      a * (m : ℝ) ^ x ≤ a * (m : ℝ) ^ (1 / 5 : ℝ) :=
    mul_le_mul_of_nonneg_left (hExpMono hx) ha
  have hBase := (Nat.cast_le.mpr hBaseLen).trans (hBaseR.trans (grow (by positivity) (by norm_num)))
  have hLane := lane_length_bound lane hm1 h2low hWc hdiv hShift hWinLen hWin
  have hClaimsR : ((claims.length * (2 * digits + 1) : ℕ) : ℝ) ≤
      2 * (cardK : ℝ) * (m : ℝ) ^ (1 / 5 : ℝ) := by
    have h1 : claims.length * (2 * digits + 1) ≤ cardK * (2 * (m.log2 + 1)) :=
      Nat.mul_le_mul hClaimsLen (by unfold digits; omega)
    calc
      _ ≤ (cardK : ℝ) * (2 * ((m.log2 + 1 : ℕ) : ℝ)) := by exact_mod_cast h1
      _ ≤ (cardK : ℝ) * (2 * (m : ℝ) ^ (1 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hLog1.trans (hExpMono (by norm_num))) (by norm_num)) (by positivity)
      _ = _ := by ring
  have hHaloR : ((haloWords.length * (2 * 1 + 1) : ℕ) : ℝ) ≤
      9 * (C_T : ℝ) * (m : ℝ) ^ (1 / 5 : ℝ) := by
    have h1 := (Nat.cast_le (α := ℝ)).mpr hHaloLen
    rw [Nat.cast_mul]
    norm_num
    linarith only [h1, hUnionR.trans (grow (by positivity) (by norm_num))]
  have hRecvR : (recv.length : ℝ) ≤ 10 * (deg : ℝ) * (m : ℝ) ^ (1 / 5 : ℝ) := by
    have h1 : (recv.length : ℝ) ≤ ((deg + deg : ℕ) : ℝ) *
        ((qDir : ℝ) + ((2 ^ qDir : ℕ) : ℝ)) := by exact_mod_cast hRecv
    have hq' : (qDir : ℝ) ≤ (m : ℝ) ^ (1 / 5 : ℝ) :=
      ((by exact_mod_cast hqDir_le : (qDir : ℝ) ≤ ((m.log2 + 1 : ℕ) : ℝ)).trans hLog1).trans
        (hExpMono (by norm_num))
    have h2q' : ((2 ^ qDir : ℕ) : ℝ) ≤ 4 * (m : ℝ) ^ (1 / 5 : ℝ) :=
      h2qDirR.trans (mul_le_mul_of_nonneg_left (hExpMono (by norm_num)) (by norm_num))
    rw [Nat.cast_add] at h1
    nlinarith only [h1, hq', h2q', show (0 : ℝ) ≤ (deg : ℝ) by positivity]
  have hLen_j : localJobLen j = padded := by
    dsimp only [j, localJobLen, mkLocalJob]
    rw [hbr, hbp]
    exact cappedValue_eq hPad_root
  have hTotalR : (((eLocalJob j).length + localJobLen j + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hLen_j]
    have hJobLen := length_eLocalJob_le base lane claims haloWords recv hClaims hHalo
    have hJL : ((eLocalJob j).length : ℝ) ≤
        4 * ((eLocalJobBase base).length : ℝ) + 2 * ((eLocalJobLane lane).length : ℝ) +
        4 * ((claims.length * (2 * digits + 1) : ℕ) : ℝ) +
        4 * ((haloWords.length * (2 * 1 + 1) : ℕ) : ℝ) +
        2 * (recv.length : ℝ) + 10 := by exact_mod_cast hJobLen
    have hCT1R : (1 : ℝ) ≤ (C_T : ℝ) := by exact_mod_cast hCT1
    have hCoeff : (2400 * (C_T : ℝ) + 7200) + (240 * (rV : ℝ) + 8000) +
        8 * (cardK : ℝ) + 36 * (C_T : ℝ) + 20 * (deg : ℝ) + (C_T : ℝ) + 11 ≤
        ((5000 * C_T * (rV + cardK + deg + 200) : ℕ) : ℝ) := by
      push_cast
      nlinarith only [hCT1R, Nat.cast_nonneg (α := ℝ) rV, Nat.cast_nonneg (α := ℝ) cardK,
        Nat.cast_nonneg (α := ℝ) deg]
    refine le_trans ?_ hKM
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
    have hBudget := mul_le_mul_of_nonneg_right hCoeff
      (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (1 / 5 : ℝ))
    linarith only [hBudget, hJL, hBase, hLane, hClaimsR, hHaloR, hRecvR, hPad,
      Real.one_le_rpow hm1 (by norm_num : (0 : ℝ) ≤ 1 / 5)]
  constructor
  · apply (Nat.cast_le (α := ℝ)).mp
    exact (Nat.cast_le.mpr (by omega : (eLocalJob j).length ≤
      (eLocalJob j).length + localJobLen j + 1)).trans (hTotalR.trans hSqrt)
  · have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hTotalR d_loc
    exact_mod_cast (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg c_loc)).trans hCloc

/-- A vertex receives two directory blocks per port, each with a width word. -/
theorem diagonal_recv_length {outB deg r qDir Rc : ℕ}
    (L : Level outB deg r) (x : NumberedPosition outB r)
    (dir : DirectoryTape.Rec outB deg r qDir Rc) :
    (DirectoryTape.recvList L x dir).length ≤ (deg + deg) * (qDir + 2 ^ qDir) := by
  unfold DirectoryTape.recvList
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  calc
    _ ≤ ∑ _ : Fin (deg + deg), (qDir + 2 ^ qDir) := by
      refine Finset.sum_le_sum fun side _ => ?_
      dsimp only [Function.comp_apply, DirectoryTape.block, DirectoryTape.slice]
      rw [List.length_append, List.length_ofFn, List.length_take]
      exact Nat.add_le_add_left ((Nat.min_le_left ..).trans
        (DirectoryTape.width_lt _ _).le) _
    _ = _ := by simp

section Jobs

variable {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} [IndexedTables T] (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
  {r depth : ℕ} {hhigh : 2 ≤ T.inputLanes r depth}
  {N : (paddedButterflyLevel (h := T.inputLanes r depth) hhigh T.degree).Network K}
  {I : Type} {F : I → Level (T.outputBases depth (T.inputLanes r depth)) T.degree r}
  {M : (i : I) → (F i).Network K}
  {paths : (i : I) → VertexIteration T r depth (paddedButterflyLevel hhigh T.degree) (F i)}
  {dec : SelectionDecoder (T.IterationTape r depth (T.inputLanes r depth)) I}

/-- Even unused layouts obey the seed bounds needed for the static store. -/
theorem diagonal_seed_bounds
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (b : Fin (T.outputBases depth (T.inputLanes r depth))) (l wc : ℕ)
    (hh : T.inputLanes r depth ≤ wc + 1) :
    let seeds := orbitSeedBits canonicalOrders v fixed b l
    seeds.length ≤ BinaryLane.divisor T.degrees ^ depth ∧
      ∀ sd ∈ seeds, sd.1.size ≤ wc + 1 ∧ sd.2.length ≤ wc + 1 := by
  simp only [orbitSeedBits, ownerSeedBits, List.length_map, List.getD_eq_getElem?_getD]
  cases h : (orbitOwnerTable canonicalOrders v fixed b)[l]? with
  | none => simp
  | some row =>
    have hrow := List.mem_of_getElem? h
    refine ⟨length_le_divisor_of_mem_orbitOwnerTable canonicalOrders v fixed hrow, ?_⟩
    intro sd hsd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hsd
    have hlt := cursor_lt_of_mem_orbitOwnerTable canonicalOrders v fixed hrow hp
    exact ⟨Nat.size_le.mpr (hlt.trans_le (hh.trans Nat.lt_two_pow_self.le)),
      List.length_ofFn.le.trans hh⟩

/-- Encoded length bound on `eOwnerConsts (ownerConsts ...)`. -/
private theorem length_eOwnerConsts_le (h low clock kBus wc m_lit : ℕ)
    (startRow : RowAdjacency.Row 115 kBus)
    (hh : h ≤ wc + 1) (hlow : low ≤ wc + 1) (hk : kBus ≤ wc + 5)
    (hclk : clock.size ≤ wc + 1) (hadv : m_lit.size ≤ wc + 1) :
    (eOwnerConsts (ownerConsts h low clock kBus wc m_lit startRow)).length ≤
      130 * (wc + 1) + 600 := by
  simp only [ownerConsts, bucketConsts, eOwnerConsts_apply, eBucketConsts_apply, length_encProd,
    encUnary_apply, List.length_replicate, encNat_apply, encBits_apply, List.length_ofFn,
    Nat.size_eq_bits_len]
  omega

/-- The shared orbit data fit the static table reservation, uniformly over layouts. -/
theorem diagonal_base_bounds
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (checker innerProcessor : Desc) (Wd root m padded qDir low clock kBus wc m_lit hdrBound : ℕ)
    (startRow : RowAdjacency.Row 115 kBus)
    (hW : ∀ a, N.width a ≤ Wd)
    (hh : T.inputLanes r depth ≤ wc + 1) (hlow : low ≤ wc + 1) (hk : kBus ≤ wc + 5)
    (hclk : clock.size ≤ wc + 1) (hadv : m_lit.size ≤ wc + 1)
    (hc : (Cslib.Encoding.delimit (eDesc checker)).length ≤ hdrBound)
    (hp : (Cslib.Encoding.delimit (eDesc innerProcessor)).length ≤ hdrBound)
    (lam : List (List Bool)) (b : Fin (T.outputBases depth (T.inputLanes r depth))) :
    let base := orbitLocalJobBase v e fixed checker innerProcessor Wd root m padded qDir low clock
      kBus wc m_lit startRow lam b
    (eLocalJobBase base).length ≤ diagonalBaseLength T depth Wd root m padded qDir wc hdrBound ∧
      base.seeds.length ≤ BinaryLane.divisor T.degrees ^ depth ∧
      ∀ sd ∈ base.seeds, sd.1.size ≤ wc + 1 ∧ sd.2.length ≤ wc + 1 := by
  intro base
  have hs := diagonal_seed_bounds v fixed b (BitString.lsbValue (layoutBits lam)) wc hh
  refine ⟨?_, hs⟩
  refine (length_eLocalJobBase_le base (B_cur := wc + 1) (B_lane := wc + 1)
    (fun s h => (hs.2 s h).1) (fun s h => (hs.2 s h).2)).trans ?_
  have hHead := length_eCompactHead_orbitCompactHead_le (Wd := Wd) v e fixed hW lam b
  have hConsts := length_eOwnerConsts_le _ _ _ _ _ _ startRow hh hlow hk hclk hadv
  have hSeeds := Nat.mul_le_mul_right (2 * (2 * (wc + 1) + 1 + (wc + 1)) + 1) hs.1
  dsimp only [diagonalBaseLength, base, orbitLocalJobBase]
  omega

/-- Both the issued bit string and the private processor computation fit at every vertex.
Neither bound needs a successful admission or a globally consistent directory. -/
theorem diagonal_job_room
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (R sz : ℕ)
    (ν : Param (n * 2) sz n →₀ ℕ)
    (checker innerProcessor : Desc) (Wd root m padded qDir low clock kBus wc m_lit hdrBound : ℕ)
    (startRow : RowAdjacency.Row 115 kBus)
    (hW : ∀ a, N.width a ≤ Wd)
    (hh : T.inputLanes r depth ≤ wc + 1) (hlow : low ≤ wc + 1) (hk : kBus ≤ wc + 5)
    (hclk : clock.size ≤ wc + 1) (hadv : m_lit.size ≤ wc + 1)
    (hc : (Cslib.Encoding.delimit (eDesc checker)).length ≤ hdrBound)
    (hp : (Cslib.Encoding.delimit (eDesc innerProcessor)).length ≤ hdrBound)
    (hwin : ∀ ℓ, DiagonalWindowRoom rV wc low
      (freeWindowForLane emit addr sel cmp family alu w n t p pc origStartRow adviceV dst checker
        R wc sz (T.inputLanes r depth) low clock m_lit ν ℓ))
    {digits Rc c_loc d_loc : ℕ}
    (hb : DiagonalJobBudget T depth Wd rV wc low root m padded qDir digits hdrBound c_loc d_loc n)
    (lam : List (List Bool))
    (c : BitString (guessBitCharge T r depth (T.inputLanes r depth) Wd))
    (L : Level (T.outputBases depth (T.inputLanes r depth)) T.degree r)
    (dir : DirectoryTape.Rec (T.outputBases depth (T.inputLanes r depth)) T.degree r qDir Rc)
    (x : NumberedPosition (T.outputBases depth (T.inputLanes r depth)) r)
    (claim : Claim (ScalarIndex.size K) digits) :
    let job := orbitLocalJob v e fixed emit addr sel cmp family alu w n t p pc origStartRow adviceV
      dst checker innerProcessor Wd root m padded qDir R wc sz low clock kBus m_lit startRow ν lam
      c x (DirectoryTape.recvList L x dir) claim
    (eLocalJob job).length ≤ n.sqrt ∧
      c_loc * ((eLocalJob job).length + localJobLen job + 1) ^ d_loc ≤ n ^ 20 := by
  intro job
  obtain ⟨hbase, hseeds, _⟩ := diagonal_base_bounds v e fixed checker innerProcessor Wd root m
    padded qDir low clock kBus wc m_lit hdrBound startRow hW hh hlow hk hclk hadv hc hp lam x.1
  unfold job orbitLocalJob
  refine hb _ _ _ _ _ rfl rfl hbase
    ?_ ?_ ?_ (CompressorClaimRow.words_length claim).le ?_ ?_ ?_ (diagonal_recv_length L x dir)
  · simp only [orbitLocalJobLane, List.length_ofFn]
    exact hh
  · simp only [orbitLocalJobLane, List.length_map]
    exact hseeds
  · intro ox hox
    obtain ⟨sd, _, rfl⟩ := List.mem_map.mp hox
    split_ifs
    · exact hwin _
    · trivial
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    rw [CompressorClaimRow.words_get]
    exact Nat.size_le.mpr (Fin.isLt _)
  · simp only [orbitHaloWords, List.length_map, List.length_ofFn]
    exact unionLength_le v e _ _
  · intro z hz
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hz
    cases b <;> decide

end Jobs

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
