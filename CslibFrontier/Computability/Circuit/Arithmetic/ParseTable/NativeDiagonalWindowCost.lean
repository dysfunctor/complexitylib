/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalResources
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalDirectoryGather
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalJobRoom

/-! # Aggregate cost of all the diagonal verifier's window requests -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.MultiTapeTM.Universal
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.Probe.NativeTraceCheck
open Cslib.Circuits.Frontier.ShrinkPacking
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open RecordWords

/-- Charge used by the directory gather, including the cost of copying a window. -/
def diagonalWindowCost (d pref : ℕ) (ow : Option FreeWindowParams) : ℕ :=
  WriteLocalJobLane.seedTicks d pref ow +
    match ow with
    | none => 17
    | some win => 34 * (eFreeWindowParamsBin win).length + 51

/-- Number of bits charged to the same request by the segment issuer. -/
def diagonalWindowBits (ow : Option FreeWindowParams) : ℕ :=
  match ow with
  | none => 2
  | some win => 4 * (eFreeWindowParamsBin win).length + 6

theorem diagonalWindowBits_le (d pref : ℕ) (ow : Option FreeWindowParams) :
    diagonalWindowBits ow ≤ diagonalWindowCost d pref ow := by
  cases ow <;> simp only [diagonalWindowBits, diagonalWindowCost] <;> omega

private theorem charge_numeric {wc rV p d bits ticks L G Q : ℕ}
    (hr : rV ≤ wc) (hd : d ≤ wc + 1)
    (hp : p ≤ 2 * wc + 2 * wc + 12 * (wc + 1) + 18 + (rV + 2) * (4 * (wc + 1) + 2))
    (hb : bits ≤ p + 8 * (wc + 1) + 12 + (8 * (wc + 1) + 4) * (L + G) +
      (2 * (wc + 1) + 1) * Q)
    (ht : ticks ≤ 68 * d + 7 * p + 32 * (wc + 1) + 460 +
        (24 * (wc + 1) + 22) * (L + G) + (8 * (wc + 1) + 9) * Q) :
    ticks + (9 * bits + 6) + 24 + (34 * bits + 51) ≤
      5000 * (wc + 1) ^ 2 * (1 + L + G + Q) := by
  have hm := Nat.mul_le_mul_right (4 * (wc + 1) + 2) (Nat.add_le_add_right hr 2)
  have hp' : p ≤ 48 * (wc + 1) ^ 2 := by
    linarith only [hm, hp, Nat.zero_le wc, Nat.zero_le (wc ^ 2)]
  have h1 : 43 * (8 * (wc + 1) + 4) + (24 * (wc + 1) + 22) ≤
      5000 * (wc + 1) ^ 2 := by linarith only [Nat.zero_le wc, Nat.zero_le (wc ^ 2)]
  have h2 : 43 * (2 * (wc + 1) + 1) + (8 * (wc + 1) + 9) ≤
      5000 * (wc + 1) ^ 2 := by linarith only [Nat.zero_le wc, Nat.zero_le (wc ^ 2)]
  have h3 : 68 * d + 50 * p + 376 * (wc + 1) + 1057 ≤
      5000 * (wc + 1) ^ 2 := by linarith only [hd, hp', Nat.zero_le wc, Nat.zero_le (wc ^ 2)]
  linarith only [Nat.mul_le_mul_right (L + G) h1, Nat.mul_le_mul_right Q h2, h3, hb, ht]

private theorem range_bits {b k a wc : ℕ} (h : b + k ≤ a) (ha : a ≤ 2 ^ wc) :
    ∀ x ∈ List.range' b k, x.bits.length ≤ wc + 1 := by
  intro x hx
  rw [Nat.size_eq_bits_len, Nat.size_le]
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hx
  rw [pow_succ]
  simp only [one_mul]
  omega

/-- Per-window time depends linearly on the two slices and the queries actually read. -/
theorem diagonal_window_cost_le {rV wc low d pref : ℕ} {x : FreeWindowParams}
    (h : DiagonalWindowRoom rV wc low x) (hr : rV ≤ wc) (hd : d ≤ wc + 1)
    (hw : x.wc = wc) (ha : x.adviceLen ≤ 2 ^ wc)
    (hf : (freeWindowConstPrefix x.w x.n x.t x.pc x.origStartRow x.adviceLen
      x.R x.sz x.wc).length = pref)
    (hl : x.baseL + x.addrsL.length ≤ x.adviceLen)
    (hg : x.baseG + x.addrsG.length ≤ x.adviceLen)
    (hvl : x.valsL.length ≤ x.addrsL.length) (hvg : x.valsG.length ≤ x.addrsG.length) :
    diagonalWindowCost d pref (some x) ≤
      5000 * (wc + 1) ^ 2 * (1 + x.addrsL.length + x.addrsG.length + x.querySlice.length) := by
  obtain ⟨hw', _, hn, ht, hpc, hadv, hR, hs, hf₁, hc, hbl, hbg, hrow, hrowb,
    _, hal, _, hval, _, hag, _, hvag, _, hq⟩ := h
  simp only [← Nat.size_eq_bits_len] at hn ht hpc hadv hR hs hf₁ hc hbl hbg hrowb
  simp only [← Nat.size_eq_bits_len] at hal hval hag hvag hq
  have hp := freeWindowConstPrefix_length_le x.w _ _ _ _ _ _ _ x.wc _ hn ht hpc hadv hR hs hrowb
  rw [hf, hw] at hp
  have hb := eFreeWindowParamsBin_length_le x pref (wc + 1) _ _ _ hf hf₁ hc hbl hbg
    le_rfl hvl le_rfl hvg le_rfl hal hval hag hvag hq
  have htime := writeFreeWindow_ticks_le d pref (wc + 1) _ _ _ x hf₁ hc hbl hbg
    le_rfl hvl le_rfl hvg le_rfl (range_bits hl ha) hval (range_bits hg ha) hvag hq
  refine charge_numeric hr hd (hp.trans ?_) hb htime
  gcongr

/-- All gate, link and query reads charged over the partition into literal windows. -/
private theorem sum_window_charges (cfg : WindowCfg) (args gates : List (ℕ × ℕ))
    (hn : 4096 ≤ cfg.nVal) (hp : 1 ≤ cfg.twoLow) (hg : cfg.twoLow + 1 ≤ cfg.gOff)
    (N C : ℕ) (f : ℕ → ℕ)
    (hf : ∀ ℓ,
      let (_, _, _, lenL, _, lenG, _, queryLen) := computeRangesSpec cfg args gates ℓ
      f ℓ ≤ C * (1 + lenL + lenG + queryLen)) :
    (∑ ℓ : Fin N, f ℓ.val) ≤
      C * (7 * N + 2 * ((6 * cfg.nVal + 144) * cfg.adviceLen) + cfg.qSpan) := by
  have hl := sum_computeRanges_lenL_le cfg args gates N
  have hG := sum_computeRanges_lenG_le cfg args gates N hn hp hg
  have hq := sum_computeRanges_qLen_le cfg args gates N
  dsimp only at hf hl hG hq
  refine (Finset.sum_le_sum (s := Finset.univ) (fun ℓ _ => hf ℓ.val)).trans ?_
  rw [← Finset.mul_sum]
  apply Nat.mul_le_mul_left
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  have h := Nat.le_mul_of_pos_left cfg.adviceLen (show 0 < 6 * cfg.nVal + 144 by omega)
  omega

/-- Common upper bound for window work in both the gather and segment phases. -/
def diagonalWindowBudget (wc h n adviceLen qSpan : ℕ) : ℕ :=
  5000 * (wc + 1) ^ 2 * (8 * (h * 2 ^ h) + 2 * ((6 * n + 144) * adviceLen) + qSpan)

private theorem add_unused_windows {wc h n adviceLen qSpan total : ℕ} (hh : 2 ≤ h)
    (ht : total ≤ 5000 * (wc + 1) ^ 2 *
      (7 * 2 ^ h + 2 * ((6 * n + 144) * adviceLen) + qSpan)) :
    total + (h - 1) * 2 ^ h * 29 ≤ diagonalWindowBudget wc h n adviceLen qSpan := by
  have h1 := Nat.mul_le_mul_right (2 ^ h) (Nat.sub_le h 1)
  have h2 : 29 ≤ 5000 * (wc + 1) ^ 2 := by
    have : 0 < (wc + 1) ^ 2 := by positivity
    omega
  have h3 := Nat.mul_le_mul h1 h2
  have h4 := Nat.le_mul_of_pos_left (2 ^ h) (show 0 < h by omega)
  unfold diagonalWindowBudget
  refine (Nat.add_le_add ht h3).trans ?_
  rw [mul_comm (h * 2 ^ h), ← mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Sum over all lanes, including the nonzero cursors with no literal window. -/
theorem diagonal_all_windows_le
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (checker : Desc) (R wc sz h low clock m_lit : ℕ)
    (ν : Param (n * 2) sz n →₀ ℕ)
    (ht : 2 ≤ t) (hfit : WriterFits rV (w + 1) n t)
    (hn : 4096 ≤ n) (hh : 2 ≤ h) (hlow : 2 ^ low + 1 ≤ t)
    (hr : rV ≤ wc) (ha : adviceV.length ≤ 2 ^ wc)
    (hd : Nat.clog 2 (adviceV.length + t) - 1 ≤ wc + 1)
    (hwin : ∀ ℓ, DiagonalWindowRoom rV wc low
      (freeWindowForLane emit addr sel cmp family alu w n t p pc origStartRow adviceV dst checker
        R wc sz h low clock m_lit ν ℓ)) :
    let win (ℓ : ℕ) := freeWindowForLane emit addr sel cmp family alu w n t p pc origStartRow
      adviceV dst checker R wc sz h low clock m_lit ν ℓ
    let pref := (freeWindowConstPrefix w n t pc origStartRow adviceV.length R sz wc).length
    let cost := diagonalWindowCost (Nat.clog 2 (adviceV.length + t) - 1) pref
    (∑ ℓ : Fin (2 ^ h), cost (some (win ℓ.val))) + (h - 1) * 2 ^ h * cost none ≤
      diagonalWindowBudget wc h n adviceV.length (counterSpan (n * 2) sz n) := by
  intro win pref cost
  let cfg := mkWindowCfg emit addr sel cmp family alu w n t p pc dst checker adviceV.length R
    sz h low clock m_lit 0 0 0 0 0
  let args := windowArgTable emit addr sel cmp family alu w n t p pc dst adviceV.length
  let gates := windowGateTable emit addr sel cmp family alu w n t p pc dst adviceV.length
  have hg : cfg.twoLow + 1 ≤ cfg.gOff :=
    hlow.trans (t_le_mkWindowCfg_gOff emit addr sel cmp family alu w n t p pc dst checker
      adviceV.length R sz h low clock m_lit 0 0 0 0 0 hfit)
  refine add_unused_windows hh (sum_window_charges cfg args gates hn (Nat.two_pow_pos _)
    hg _ _ (fun ℓ => cost (some (win ℓ))) ?_)
  intro ℓ
  dsimp only
  obtain ⟨_, _, _, hL, _, hG, hQ, hbl, hbg, _, _⟩ :=
    computeRangesSpec_eq_freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow
      adviceV checker R wc sz h low clock m_lit ν ℓ 0 0 0 0 0 ht hfit
  apply (diagonal_window_cost_le (pref := pref) (hwin ℓ) hr hd rfl ha rfl hbl hbg _ _).trans_eq
  · rw [hL, hG, hQ]
    rfl
  all_goals
    simp only [freeWindowForLane, List.length_take, List.length_drop, List.length_map, le_refl]

/-- The orbit partition charges every original literal window exactly once. -/
theorem diagonal_orbit_windows_le
    {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} [IndexedTables T] (v : T.Valid) {r depth : ℕ}
    {hhigh : 2 ≤ T.inputLanes r depth}
    {N : (paddedButterflyLevel (h := T.inputLanes r depth) hhigh T.degree).Network K}
    {I : Type} {F : I → Level (T.outputBases depth (T.inputLanes r depth)) T.degree r}
    {M : (i : I) → (F i).Network K}
    {paths : (i : I) → VertexIteration T r depth (paddedButterflyLevel hhigh T.degree) (F i)}
    {dec : SelectionDecoder (T.IterationTape r depth (T.inputLanes r depth)) I}
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (hd : T.IterationDecision v r depth (paddedButterflyLevel hhigh T.degree) N I F M paths dec)
    (hN : ∀ s a, N.width (shiftNum (T.iterationLaneEmbed r depth s) a) = N.width a)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (checker : Desc) (R wc sz low clock m_lit : ℕ)
    (ν : Param (n * 2) sz n →₀ ℕ) (j : I)
    (ht : 2 ≤ t) (hfit : WriterFits rV (w + 1) n t)
    (hn : 4096 ≤ n) (hlow : 2 ^ low + 1 ≤ t)
    (hr : rV ≤ wc) (ha : adviceV.length ≤ 2 ^ wc)
    (hd' : Nat.clog 2 (adviceV.length + t) - 1 ≤ wc + 1)
    (hwin : ∀ ℓ, DiagonalWindowRoom rV wc low
      (freeWindowForLane emit addr sel cmp family alu w n t p pc origStartRow adviceV dst checker
        R wc sz (T.inputLanes r depth) low clock m_lit ν ℓ)) :
    let h := T.inputLanes r depth
    let pref := (freeWindowConstPrefix w n t pc origStartRow adviceV.length R sz wc).length
    let cost := diagonalWindowCost (Nat.clog 2 (adviceV.length + t) - 1) pref
    let wps (x : NumberedPosition (T.outputBases depth h) r) :=
      (orbitLocalJobLane v fixed emit addr sel cmp family alu w n t p pc origStartRow adviceV dst
        checker R wc sz low clock m_lit ν (paths j).layouts x).windowParams
    let B := diagonalWindowBudget wc h n adviceV.length (counterSpan (n * 2) sz n)
    (∑ x, ((wps x).map cost).sum) ≤ B ∧
      (∑ x, ((wps x).map diagonalWindowBits).sum) ≤ B := by
  intro h pref cost wps B
  have hc : (∑ x, ((wps x).map cost).sum) ≤ B := by
    apply le_of_eq_of_le (sum_orbitLocalJobLane_windowParams v fixed hd hN emit addr sel cmp
      family alu w n t p pc origStartRow adviceV dst checker R wc sz low clock m_lit ν j cost)
    exact diagonal_all_windows_le emit addr sel cmp family alu w n t p pc origStartRow adviceV
      dst checker R wc sz h low clock m_lit ν ht hfit hn hhigh hlow hr ha hd' hwin
  refine ⟨hc, le_trans (Finset.sum_le_sum fun x _ => ?_) hc⟩
  exact List.sum_le_sum fun a _ => diagonalWindowBits_le _ _ a

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
