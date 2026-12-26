/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.Basic
public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.BigOperators
import CslibFrontier.Tactic.FinsetCard

/-!
# Word-RAM Input Layout, Decider Combinators, and Bitmask Arithmetic

Shared low-level arithmetic, Word-RAM input-layout, and decider-combinator lemmas supporting the
OBDD, affine-subspace, and linear-junta deciders:

* Initial memory readouts for `WordRAM.Data.init (encodeMCSPWords x)`, word-width fit bounds
  (`fits_of_lt_two_pow_add`, `fits_of_le_mul_two_pow_add`, `setup_fits_common`), and memory-frame
  readout helpers (`mem_table_of_frame`, `mem_zero_of_frame`).
* Shared Word-RAM decider hub: protected base-register invariant `MCSPBase`, register-window
  preservation (`regs_eq_range_set`, `regs_eq_range_of_preserves`, `MCSPBase.of_regs_eq`,
  `MCSPBase.st`, `MCSPBase.wr`), `10`-instruction parameter/array-base setup (`mcspSetupCode`,
  `exec_mcspSetupCode`), `3`-instruction threshold-comparison epilogue (`thresholdDecisionCode`,
  `exec_thresholdDecisionCode`), and the early-break bounded counting-loop rule
  (`loop_count_or_break`).
* Bijection between `n`-bit natural-number bitmasks and subsets `Finset (Fin n)` (`maskToFinset`,
  `finsetToMask`), lowest-set-bit clearing (`clear_lowest_bit`), and exact submask enumeration
  (`submaskSet`, `submask_step_spec`).
* Exact `3 ^ n` and `n * 3 ^ n` combinatorial sum identities used to charge the OBDD canonicalizer
  and reduced-node subset-DP loops (`sum_two_pow_sub_card`, `sum_level_submasks_mul_three`).

## Implementation notes

All helper definitions in this module live in `Cslib.MCSP.PermOBDDAndAffineSubspace` and are
imported by the decider and characterization submodules. Bitmask subsets are represented
canonically as `maskToFinset m = univ.filter (m.testBit ·.val)` with inverse
`finsetToMask S = ∑ i ∈ S, 2 ^ i.val`, avoiding repeated `Nat.testBit` case-splitting in Word-RAM
loop invariants.
-/

public section

namespace Cslib.MCSP.PermOBDDAndAffineSubspace

open Cslib.BitString Cslib.WordRAM

/-! ### Word-RAM input layout -/

section InputLayout

variable {r : ℕ}

theorem encodeMCSPWords_length (x : MCSP.Instance) :
    (encodeMCSPWords x).length = 2 ^ x.arity + 2 := by
  simp [encodeMCSPWords]

theorem init_mem_one (x : MCSP.Instance) :
    (Data.init (encodeMCSPWords x) : Data r).mem 1 = x.arity := by
  simp [Data.init, encodeMCSPWords]

theorem init_mem_two (x : MCSP.Instance) :
    (Data.init (encodeMCSPWords x) : Data r).mem 2 = x.threshold := by
  simp [Data.init, encodeMCSPWords]

theorem init_mem_table (x : MCSP.Instance) {j : ℕ} (hj : j < 2 ^ x.arity) :
    (Data.init (encodeMCSPWords x) : Data r).mem (3 + j) = (x.table ⟨j, hj⟩).toNat := by
  simp [Data.init, show 3 + j - 1 = j + 2 by omega, encodeMCSPWords, hj]

theorem init_mem_of_ge (x : MCSP.Instance) {a : ℕ} (ha : 2 ^ x.arity + 3 ≤ a) :
    (Data.init (encodeMCSPWords x) : Data r).mem a = 0 := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  simp only [Data.init, show a ≠ 0 by omega, ↓reduceIte, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (encodeMCSPWords_length x ▸ by omega :
      (encodeMCSPWords x).length ≤ a - 1), Option.getD_none]

/-- Any value strictly below `2 ^ k * 2 ^ m` fits in word width `w ≥ m + k`. -/
theorem fits_of_lt_two_pow_add {m k w v : ℕ} (hw : m + k ≤ w) (hv : v < 2 ^ k * 2 ^ m) :
    Fits w v :=
  fits_iff.mpr <| lt_of_lt_of_le (by rwa [pow_add, mul_comm]) (Nat.pow_le_pow_right Nat.two_pos hw)

/-- Any value bounded by `c * 2 ^ n + d` with `c + d < 2 ^ k` fits in word width `w ≥ n + k`. -/
theorem fits_of_le_mul_two_pow_add {n k w c d v : ℕ} (hw : n + k ≤ w)
    (hcd : c + d < 2 ^ k) (hv : v ≤ c * 2 ^ n + d) : Fits w v :=
  fits_of_lt_two_pow_add hw <| lt_of_le_of_lt
    (hv.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right d Nat.one_le_two_pow) _))
    ((Nat.add_mul c d _).symm ▸ Nat.mul_lt_mul_of_pos_right hcd (Nat.two_pow_pos n))

/-- Read truth-table entry `3 + j` from memory agreeing with `Data.init (encodeMCSPWords x)`
outside a scratch interval `[base, base + k)` starting at or above `2 ^ x.arity + 3`. -/
theorem mem_table_of_frame (x : MCSP.Instance) {mem : ℕ → ℕ} {base k j : ℕ}
    (hbase : 2 ^ x.arity + 3 ≤ base) (hj : j < 2 ^ x.arity)
    (hframe : ∀ a, ¬(base ≤ a ∧ a < base + k) →
      mem a = (Data.init (encodeMCSPWords x) : Data r).mem a) :
    mem (3 + j) = (x.table ⟨j, hj⟩).toNat :=
  (hframe _ (by omega)).trans (init_mem_table x hj)

/-- Read `0` at any address `a ≥ 2 ^ x.arity + 3` outside the written scratch interval
`[base, base + k)` when memory otherwise agrees with `Data.init (encodeMCSPWords x)`. -/
theorem mem_zero_of_frame (x : MCSP.Instance) {mem : ℕ → ℕ} {base k a : ℕ}
    (ha_ge : 2 ^ x.arity + 3 ≤ a) (ha_out : ¬(base ≤ a ∧ a < base + k))
    (hframe : ∀ b, ¬(base ≤ b ∧ b < base + k) →
      mem b = (Data.init (encodeMCSPWords x) : Data r).mem b) :
    mem a = 0 :=
  (hframe a ha_out).trans (init_mem_of_ge x ha_ge)

theorem setup_fits_common {n w : ℕ} (hw : n + 4 ≤ w) :
    Fits w 0 ∧ Fits w 1 ∧ Fits w 2 ∧ Fits w 3 ∧ Fits w 4 ∧
      Fits w (2 ^ n) ∧ Fits w (2 ^ n + 4) ∧ Fits w (2 ^ n + 4 + 2 ^ n) :=
  ⟨fits_of_le_mul_two_pow_add (c := 0) (d := 0) hw (by decide) (by omega),
   fits_of_le_mul_two_pow_add (c := 0) (d := 1) hw (by decide) (by omega),
   fits_of_le_mul_two_pow_add (c := 0) (d := 2) hw (by decide) (by omega),
   fits_of_le_mul_two_pow_add (c := 0) (d := 3) hw (by decide) (by omega),
   fits_of_le_mul_two_pow_add (c := 0) (d := 4) hw (by decide) (by omega),
   fits_of_le_mul_two_pow_add (c := 1) (d := 0) hw (by decide) (by omega),
   fits_of_le_mul_two_pow_add (c := 1) (d := 4) hw (by decide) (by omega),
   fits_of_le_mul_two_pow_add (c := 2) (d := 4) hw (by decide) (by omega)⟩

end InputLayout

/-! ### Shared Word-RAM base-register invariant, setup, decision, and search-loop hub -/

section WordRAMDeciderHub

/-- Writing register `j` outside the protected base window `1..k` preserves registers `1..k`. -/
theorem regs_eq_range_set {r k : ℕ} {d : Data r} {j : Fin r} (hj : j.val = 0 ∨ k < j.val)
    (v : ℕ) : ∀ i : Fin r, 1 ≤ i.val → i.val ≤ k → (d.set j v).regs i = d.regs i :=
  fun i h1 h2 => by wram_simp [show i ≠ j from fun h => absurd (congrArg Fin.val h) (by omega)]

/-- Any structured program preserving registers `1..k` agrees on registers `1..k`. -/
theorem regs_eq_range_of_preserves {B : Basis} {r w T k : ℕ} {c : Code B r} {d y : Data r}
    (he : ExecWithin w c d y T) (hpres : ∀ i : Fin r, 1 ≤ i.val → i.val ≤ k → c.Preserves i) :
    ∀ i : Fin r, 1 ≤ i.val → i.val ≤ k → y.regs i = d.regs i :=
  fun i h1 h2 => he.regs_eq (hpres i h1 h2)

/-- Protected MCSP base-register invariant holding constants (`0, 1, 3`), input parameters
(`arity`, `threshold`, `2 ^ arity`), and two contiguous `2 ^ arity`-word scratch-array base
pointers (`2 ^ arity + 4`, `2 * 2 ^ arity + 4`) in registers `1..8`. -/
structure MCSPBase {r : ℕ} (hr : 8 < r) (x : MCSP.Instance) (d : Data r) : Prop where
  /-- Register `1` holds `0`. -/
  zero : d.regs ⟨1, by omega⟩ = 0
  /-- Register `2` holds `1`. -/
  one : d.regs ⟨2, by omega⟩ = 1
  /-- Register `3` holds `3`. -/
  three : d.regs ⟨3, by omega⟩ = 3
  /-- Register `4` holds `x.arity`. -/
  n : d.regs ⟨4, by omega⟩ = x.arity
  /-- Register `5` holds `x.threshold`. -/
  thr : d.regs ⟨5, by omega⟩ = x.threshold
  /-- Register `6` holds `2 ^ x.arity`. -/
  twoN : d.regs ⟨6, by omega⟩ = 2 ^ x.arity
  /-- Register `7` holds the first scratch-array base `2 ^ x.arity + 4`. -/
  base1 : d.regs ⟨7, by omega⟩ = 2 ^ x.arity + 4
  /-- Register `8` holds the second scratch-array base `2 * 2 ^ x.arity + 4`. -/
  base2 : d.regs ⟨8, by omega⟩ = 2 * 2 ^ x.arity + 4

/-- Transport `MCSPBase` across any state agreeing on base registers `1..8`. -/
theorem MCSPBase.of_regs_eq {r : ℕ} {hr : 8 < r} {x : MCSP.Instance} {d y : Data r}
    (hb : MCSPBase hr x d)
    (h : ∀ i : Fin r, 1 ≤ i.val → i.val ≤ 8 → y.regs i = d.regs i) : MCSPBase hr x y where
  zero := (h ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).trans hb.zero
  one := (h ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)).trans hb.one
  three := (h ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)).trans hb.three
  n := (h ⟨4, by omega⟩ (by dsimp; omega) (by dsimp; omega)).trans hb.n
  thr := (h ⟨5, by omega⟩ (by dsimp; omega) (by dsimp; omega)).trans hb.thr
  twoN := (h ⟨6, by omega⟩ (by dsimp; omega) (by dsimp; omega)).trans hb.twoN
  base1 := (h ⟨7, by omega⟩ (by dsimp; omega) (by dsimp; omega)).trans hb.base1
  base2 := (h ⟨8, by omega⟩ (by dsimp; omega) (by dsimp; omega)).trans hb.base2

/-- Updating any register outside `1..8` preserves `MCSPBase`. -/
theorem MCSPBase.st {r : ℕ} {hr : 8 < r} {x : MCSP.Instance} {d : Data r}
    (hb : MCSPBase hr x d) {j : Fin r} (hj : j.val = 0 ∨ 8 < j.val) (v : ℕ) :
    MCSPBase hr x (d.set j v) :=
  hb.of_regs_eq (regs_eq_range_set hj v)

/-- Memory writes preserve `MCSPBase`. -/
theorem MCSPBase.wr {r : ℕ} {hr : 8 < r} {x : MCSP.Instance} {d : Data r}
    (hb : MCSPBase hr x d) (a v : ℕ) : MCSPBase hr x (d.write a v) :=
  hb.of_regs_eq fun _ _ _ => rfl

/-- Shared `10`-instruction Word-RAM setup loading MCSP constants (`0, 1, 3`), parameters
(`arity`, `threshold`, `2 ^ arity`), and two contiguous `2 ^ arity`-word scratch-array bases
(`2 ^ arity + 4`, `2 * 2 ^ arity + 4`) into registers `1..8`, using scratch register `rTmp`. -/
@[expose] def mcspSetupCode {r : ℕ} (hr : 8 < r) (rTmp : Fin r) : Code .standard r :=
  let rZero : Fin r := ⟨1, by omega⟩
  let rOne : Fin r := ⟨2, by omega⟩
  let rThree : Fin r := ⟨3, by omega⟩
  let rN : Fin r := ⟨4, by omega⟩
  let rThr : Fin r := ⟨5, by omega⟩
  let rTwoN : Fin r := ⟨6, by omega⟩
  let rBase1 : Fin r := ⟨7, by omega⟩
  let rBase2 : Fin r := ⟨8, by omega⟩
  ram[
    rZero ← #0;
    rOne ← #1;
    rThree ← #3;
    rN ← *rOne;
    rTmp ← #2;
    rThr ← *rTmp;
    rTwoN ← rOne <<< rN;
    rTmp ← #4;
    rBase1 ← rTwoN + rTmp;
    rBase2 ← rBase1 + rTwoN ]

/-- Execute `mcspSetupCode` on `Data.init (encodeMCSPWords x)` in `10` instructions at any word
width `w ≥ x.arity + 4`, establishing `MCSPBase` and leaving memory unchanged. -/
theorem exec_mcspSetupCode {r w : ℕ} (hr : 8 < r) {rTmp : Fin r} (htmp : 8 < rTmp.val)
    (x : MCSP.Instance) (hw : x.arity + 4 ≤ w) :
    ∃ y, ExecWithin w (mcspSetupCode hr rTmp) (.init (encodeMCSPWords x)) y 10 ∧
      MCSPBase hr x y ∧ y.mem = (Data.init (encodeMCSPWords x) : Data r).mem := by
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf2n, hfb1, hfb2⟩ := setup_fits_common hw
  wram_exec [mcspSetupCode, init_mem_one x, init_mem_two x, Nat.shiftLeft_eq, one_mul]
  exact ⟨⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp [add_right_comm, two_mul]⟩, rfl⟩

/-- Shared `3`-instruction threshold-comparison epilogue setting `rOut` to `1` if `rVal ≤ rThr`
and `0` otherwise. -/
@[expose] def thresholdDecisionCode {r : ℕ} (rOut rZero rOne rThr rVal : Fin r) :
    Code .standard r := ram[
  if rThr < rVal then [ rOut ← rZero ] else [ rOut ← rOne ] ]

/-- Execute `thresholdDecisionCode` in `3` instructions, outputting `1` iff `val ≤ thr`. -/
theorem exec_thresholdDecisionCode {r w thr val : ℕ} {rOut rZero rOne rThr rVal : Fin r}
    {d : Data r} (h0 : d.regs rZero = 0) (h1 : d.regs rOne = 1)
    (hthr : d.regs rThr = thr) (hval : d.regs rVal = val) :
    ∃ y, ExecWithin w (thresholdDecisionCode rOut rZero rOne rThr rVal) d y 3 ∧
      y.regs rOut ≤ 1 ∧ (y.regs rOut = 1 ↔ val ≤ thr) := by
  wram_exec [thresholdDecisionCode, h0, h1, hthr, hval]
  · exact ⟨by wram_simp, by wram_simp [Nat.not_le.mpr ‹_›]⟩
  · exact ⟨by wram_simp, by wram_simp [Nat.le_of_not_lt ‹_›]⟩

/-- Execute a bounded counting loop `while index < limit do [ body ]` that either completes all
`N - k₀` iterations (charging `Tstep` per body step) or breaks early at some step `k < N`
(charging `Tbreak` for the breaking step, establishing `Break k y` and falsifying the guard). -/
theorem loop_count_or_break {B : Basis} {r w N Tstep Tbreak : ℕ} {index limit : Fin r}
    {body : Code B r} (Inv : ℕ → Data r → Prop) (Break : ℕ → Data r → Prop)
    (hidx : ∀ k d, Inv k d → d.regs index = k)
    (hlim : ∀ k d, Inv k d → d.regs limit = N)
    (hstep : ∀ k d, k < N → Inv k d →
      (∃ y, ExecWithin w body d y Tstep ∧ Inv (k + 1) y) ∨
      (∃ y, ExecWithin w body d y Tbreak ∧ Break k y ∧ ¬Cond.Holds (.lt index limit) y))
    {k₀ : ℕ} {d₀ : Data r} (hk₀ : k₀ ≤ N) (h₀ : Inv k₀ d₀) :
    ∃ y t, ExecWithin w (.loop (.lt index limit) body) d₀ y t ∧
      ((Inv N y ∧ t ≤ (N - k₀) * (Tstep + 2) + 2) ∨
       (∃ k, k₀ ≤ k ∧ k < N ∧ Break k y ∧
         t ≤ (k - k₀) * (Tstep + 2) + (Tbreak + 4))) := by
  obtain ⟨rem, hrem⟩ : ∃ rem, k₀ + rem = N := ⟨N - k₀, by omega⟩
  induction rem generalizing k₀ d₀ with
  | zero =>
    obtain rfl : k₀ = N := by omega
    refine ⟨d₀, 2, ExecWithin.loop_exit ?_, Or.inl ⟨h₀, by simp⟩⟩
    simp only [Cond.holds_lt, hidx _ _ h₀, hlim _ _ h₀]
    omega
  | succ rem ih =>
    have hcond : Cond.Holds (.lt index limit) d₀ := by
      simpa only [Cond.holds_lt, hidx _ _ h₀, hlim _ _ h₀] using (by omega : k₀ < N)
    rcases hstep k₀ d₀ (by omega) h₀ with ⟨y, he, hy⟩ | ⟨y, he, hbr, hexit⟩
    · obtain ⟨z, t, hz, hpost⟩ := ih (by omega) hy (by omega)
      refine ⟨z, Tstep + t + 2, ExecWithin.loop_iter hcond he hz, ?_⟩
      rcases hpost with ⟨hN, ht⟩ | ⟨k, hk1, hk2, hbr, ht⟩
      · refine Or.inl ⟨hN, ?_⟩
        rw [show N - k₀ = (N - (k₀ + 1)) + 1 by omega, Nat.succ_mul]
        omega
      · refine Or.inr ⟨k, by omega, hk2, hbr, ?_⟩
        rw [show k - k₀ = (k - (k₀ + 1)) + 1 by omega, Nat.succ_mul]
        omega
    · exact ⟨y, Tbreak + 4, ExecWithin.loop_once hcond he hexit,
        Or.inr ⟨k₀, le_rfl, by omega, hbr, by simp⟩⟩

end WordRAMDeciderHub

/-! ### Bit-level arithmetic and bitmask–`Finset` correspondence -/

/-- Adding `2 ^ j` to a number whose `j`-th bit is `false` flips only bit `j`. -/
theorem testBit_add_two_pow_of_false {m j : ℕ} (h : m.testBit j = false) (k : ℕ) :
    (m + 2 ^ j).testBit k = if k = j then true else m.testBit k := by
  have heven : (m / 2 ^ j) % 2 = 0 := by
    have hne := of_decide_eq_false (h ▸ Nat.testBit_eq_decide_div_mod_eq (x := m) (i := j)).symm
    omega
  set q := m / 2 ^ j / 2
  have hm_eq : m = 2 ^ j * (2 * q) + m % 2 ^ j := by
    rw [show 2 * q = m / 2 ^ j by omega, Nat.div_add_mod]
  have hm_add : m + 2 ^ j = 2 ^ j * (2 * q + 1) + m % 2 ^ j := by
    rw [mul_add, mul_one, add_right_comm, ← hm_eq]
  have hlt := Nat.mod_lt m (Nat.two_pow_pos j)
  rw [hm_add, Nat.testBit_two_pow_mul_add _ hlt]
  by_cases hkj : k < j
  · simp [hkj, Nat.ne_of_lt hkj, Nat.testBit_mod_two_pow]
  · by_cases heq : k = j
    · subst heq
      simp [Nat.testBit_eq_decide_div_mod_eq]
    · rw [ite_eq_right hkj, ite_eq_right heq, hm_eq, Nat.testBit_two_pow_mul_add _ hlt,
        ite_eq_right hkj]
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - j ≠ 0)
      rw [hd, Nat.testBit_succ, Nat.testBit_succ, show (2 * q + 1) / 2 = q by omega,
        show (2 * q) / 2 = q by omega]

section Bitmask

variable {n : ℕ}

/-- Interpret the lowest `n` bits of a natural number as a subset of `Fin n`. -/
@[expose] def maskToFinset (m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => m.testBit i.val

/-- Encode a subset `S : Finset (Fin n)` as its `n`-bit integer bitmask. -/
@[expose] def finsetToMask (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.val

theorem finsetToMask_lt (S : Finset (Fin n)) :
    finsetToMask S < 2 ^ n := by
  have hle := Finset.sum_le_univ_sum_of_nonneg (s := S) (f := fun i : Fin n => 2 ^ i.val)
    fun _ => Nat.zero_le _
  rw [Nat.sum_fin_two_pow] at hle
  exact lt_of_le_of_lt hle (Nat.sub_lt (Nat.two_pow_pos n) one_pos)

private theorem finsetToMask_eq_val_equivFin (S : Finset (Fin n)) :
    finsetToMask S = (BitString.equivFin n (fun i => decide (i ∈ S)) : ℕ) := by
  rw [BitString.val_equivFin_eq_sum, finsetToMask, ← Finset.univ_inter S, ← Finset.sum_ite_mem]
  exact Finset.sum_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [hi]

theorem testBit_finsetToMask (S : Finset (Fin n)) (i : Fin n) :
    (finsetToMask S).testBit i.val = decide (i ∈ S) := by
  rw [finsetToMask_eq_val_equivFin, BitString.testBit_equivFin]

theorem maskToFinset_finsetToMask (S : Finset (Fin n)) :
    maskToFinset (finsetToMask S) = S :=
  Finset.ext fun i => by simp [maskToFinset, testBit_finsetToMask]

theorem finsetToMask_maskToFinset {m : ℕ} (hm : m < 2 ^ n) :
    finsetToMask (maskToFinset (n := n) m) = m :=
  Nat.eq_of_testBit_eq fun k => by
    by_cases hk : k < n
    · simp [testBit_finsetToMask _ ⟨k, hk⟩, maskToFinset]
    · rw [Nat.testBit_lt_two_pow ((finsetToMask_lt _).trans_le
          (Nat.pow_le_pow_right Nat.two_pos (by omega))),
        Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))]

theorem maskToFinset_zero (n : ℕ) : maskToFinset (n := n) 0 = ∅ :=
  Finset.ext fun i => by simp [maskToFinset, Nat.zero_testBit]

theorem maskToFinset_all (n : ℕ) : maskToFinset (n := n) (2 ^ n - 1) = Finset.univ :=
  Finset.ext fun i => by simp [maskToFinset]

theorem maskToFinset_nonempty_of_pos {S : ℕ} (hS_pos : 1 ≤ S) (hS_lt : S < 2 ^ n) :
    (maskToFinset (n := n) S).Nonempty := by
  by_contra h0
  have hmask := finsetToMask_maskToFinset hS_lt
  rw [Finset.not_nonempty_iff_eq_empty.mp h0, finsetToMask, Finset.sum_empty] at hmask
  omega

theorem maskToFinset_compl {m : ℕ} (hm : m < 2 ^ n) :
    maskToFinset (n := n) (2 ^ n - 1 - m) = (maskToFinset (n := n) m)ᶜ := by
  have hsum : finsetToMask (maskToFinset (n := n) m) +
      finsetToMask (maskToFinset (n := n) m)ᶜ = 2 ^ n - 1 := by
    rw [finsetToMask, finsetToMask, Finset.sum_add_sum_compl, Nat.sum_fin_two_pow]
  rw [finsetToMask_maskToFinset hm] at hsum
  rw [show 2 ^ n - 1 - m = finsetToMask (maskToFinset (n := n) m)ᶜ by omega,
    maskToFinset_finsetToMask]

theorem maskToFinset_sub_two_pow {S : ℕ} {fi : Fin n} (hS : S < 2 ^ n)
    (hfi : fi ∈ maskToFinset (n := n) S) :
    S - 2 ^ fi.val = finsetToMask ((maskToFinset (n := n) S).erase fi) ∧
    maskToFinset (n := n) (S - 2 ^ fi.val) = (maskToFinset (n := n) S).erase fi := by
  have hsum := Finset.add_sum_erase (maskToFinset (n := n) S) (fun v : Fin n => 2 ^ v.val) hfi
  change 2 ^ fi.val + finsetToMask ((maskToFinset (n := n) S).erase fi) =
    finsetToMask (maskToFinset (n := n) S) at hsum
  rw [finsetToMask_maskToFinset hS] at hsum
  have heq : S - 2 ^ fi.val = finsetToMask ((maskToFinset (n := n) S).erase fi) := by omega
  exact ⟨heq, by rw [heq, maskToFinset_finsetToMask]⟩

theorem finsetFilter_lt_succ_of_notMem {i : ℕ} {A : Finset (Fin n)} (hi : i < n)
    (hnot : (⟨i, hi⟩ : Fin n) ∉ A) :
    (A.filter fun v : Fin n => v.val < i + 1) = A.filter fun v : Fin n => v.val < i :=
  Finset.ext fun v => by
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hv, hlt⟩ => ⟨hv, if hvi : v.val = i then
        absurd ((Fin.ext hvi : v = ⟨i, hi⟩) ▸ hv) hnot else by omega⟩,
      fun ⟨hv, hlt⟩ => ⟨hv, by omega⟩⟩

theorem finsetFilter_lt_succ_of_mem {i : ℕ} {A : Finset (Fin n)} (hi : i < n)
    (hmem : (⟨i, hi⟩ : Fin n) ∈ A) :
    (A.filter fun v : Fin n => v.val < i + 1) =
      insert ⟨i, hi⟩ (A.filter fun v : Fin n => v.val < i) :=
  Finset.ext fun v => by
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hv, hlt⟩ => if hvi : v.val = i then Or.inl (Fin.ext hvi) else Or.inr ⟨hv, by omega⟩,
      fun h => h.elim (fun he => he ▸ ⟨hmem, Nat.lt_succ_self i⟩) fun ⟨hv, hlt⟩ => ⟨hv, by omega⟩⟩

theorem inf'_insert_dite {α : Type*} [DecidableEq α] (a : α) (A : Finset α)
    (F : α → ℕ) (B : ℕ) (hB : F a ≤ B) :
    (if h : (insert a A).Nonempty then (insert a A).inf' h F else B) =
      min (F a) (if h : A.Nonempty then A.inf' h F else B) := by
  by_cases hA : A.Nonempty
  · rw [dite_eq_left (Finset.insert_nonempty _ _), dite_eq_left hA, Finset.inf'_insert]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hA, min_eq_left hB]

end Bitmask

/-! ### Lowest-bit clearing and submask enumeration -/

private theorem eq_two_pow_add_mul_of_min_bit {m j : ℕ} (hj : m.testBit j = true)
    (hmod : m % 2 ^ j = 0) : m = 2 ^ (j + 1) * (m / 2 ^ (j + 1)) + 2 ^ j := by
  have hodd : (m / 2 ^ j) % 2 = 1 :=
    of_decide_eq_true (hj ▸ Nat.testBit_eq_decide_div_mod_eq (x := m) (i := j)).symm
  have h1 := Nat.div_add_mod m (2 ^ j)
  have h2 := Nat.div_add_mod (m / 2 ^ j) 2
  rw [hmod, add_zero] at h1
  rw [hodd, Nat.div_div_eq_div_mul, ← pow_succ] at h2
  calc m = 2 ^ j * (m / 2 ^ j) := h1.symm
    _ = 2 ^ j * (2 * (m / 2 ^ (j + 1)) + 1) := by rw [← h2]
    _ = 2 ^ (j + 1) * (m / 2 ^ (j + 1)) + 2 ^ j := by
      rw [pow_succ, mul_add, mul_one, mul_assoc]

private theorem mod_two_pow_eq_zero_of_testBit_false {m j : ℕ}
    (hmin : ∀ k < j, m.testBit k = false) : m % 2 ^ j = 0 :=
  Nat.eq_of_testBit_eq fun t => by
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases ht : t < j <;> simp [ht, hmin]

private theorem testBit_sub_one_of_min {m j : ℕ} (hj : m.testBit j = true)
    (hmin : ∀ k < j, m.testBit k = false) (k : ℕ) :
    (m - 1).testBit k = if k < j then true else if k = j then false else m.testBit k := by
  set q := m / 2 ^ (j + 1)
  have hm_eq : m = 2 ^ (j + 1) * q + 2 ^ j :=
    eq_two_pow_add_mul_of_min_bit hj (mod_two_pow_eq_zero_of_testBit_false hmin)
  have h1le : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hlt0 : 2 ^ j < 2 ^ (j + 1) := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self j)
  rw [show m - 1 = 2 ^ (j + 1) * q + (2 ^ j - 1) by omega,
    Nat.testBit_two_pow_mul_add _ (by omega : 2 ^ j - 1 < 2 ^ (j + 1))]
  by_cases hkj : k < j
  · simp [hkj, show k < j + 1 by omega, Nat.testBit_two_pow_sub_one]
  · by_cases heq : k = j
    · subst heq
      simp [Nat.testBit_lt_two_pow (by omega : 2 ^ k - 1 < 2 ^ k)]
    · rw [ite_eq_right (by omega : ¬k < j + 1), ite_eq_right hkj, ite_eq_right heq, hm_eq,
        Nat.testBit_two_pow_mul_add _ hlt0, ite_eq_right (by omega : ¬k < j + 1)]

private theorem maskToFinset_min'_spec {n m : ℕ} (hm : 0 < m) (hlt : m < 2 ^ n) :
    ∃ jf : Fin n,
      jf ∈ maskToFinset (n := n) m ∧
      m.testBit jf.val = true ∧
      ∀ k < jf.val, m.testBit k = false := by
  let jf := (maskToFinset (n := n) m).min' (maskToFinset_nonempty_of_pos hm hlt)
  have hmem := Finset.min'_mem _ (maskToFinset_nonempty_of_pos hm hlt)
  refine ⟨jf, hmem, (Finset.mem_filter.mp hmem).2, fun k hk => ?_⟩
  by_contra hne
  exact absurd (Finset.min'_le _ (⟨k, hk.trans jf.isLt⟩ : Fin n)
    (by simp [maskToFinset, Bool.eq_true_of_not_eq_false hne])) (Nat.not_le.mpr hk)

theorem clear_lowest_bit {n U : ℕ} (hUpos : 0 < U) (hUlt : U < 2 ^ n) :
    ∃ j : Fin n,
      j ∈ maskToFinset (n := n) U ∧
      (U &&& (U - 1)) = U - 2 ^ j.val ∧
      U - (U &&& (U - 1)) = 2 ^ j.val ∧
      maskToFinset (n := n) (U &&& (U - 1)) = (maskToFinset (n := n) U).erase j := by
  obtain ⟨jf, hmem, hj, hmin⟩ := maskToFinset_min'_spec hUpos hUlt
  obtain ⟨hsub_mask, hmask_sub⟩ := maskToFinset_sub_two_pow hUlt hmem
  have h2j_le : 2 ^ jf.val ≤ U := by
    by_contra hlt
    exact Bool.noConfusion (hj.symm.trans (Nat.testBit_lt_two_pow (by omega)))
  have hand_eq : (U &&& (U - 1)) = U - 2 ^ jf.val := by
    rw [hsub_mask]
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.testBit_and, testBit_sub_one_of_min hj hmin]
    by_cases hkn : k < n
    · rw [testBit_finsetToMask _ ⟨k, hkn⟩]
      by_cases hkj : k < jf.val
      · simp [hkj, hmin k hkj, maskToFinset]
      · by_cases heq : k = jf.val
        · simp [heq]
        · simp [hkj, heq, show (⟨k, hkn⟩ : Fin n) ≠ jf from fun h => heq (congrArg Fin.val h),
            maskToFinset]
    · rw [Nat.testBit_lt_two_pow ((finsetToMask_lt _).trans_le
          (Nat.pow_le_pow_right Nat.two_pos (by omega))),
        Nat.testBit_lt_two_pow (hUlt.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))]
      simp
  exact ⟨jf, hmem, hand_eq, hand_eq.symm ▸ Nat.sub_sub_self h2j_le, hand_eq ▸ hmask_sub⟩

/-- The set of all bitmasks `t` that are submasks of `S` (`t &&& S = t`). -/
@[expose] def submaskSet (S : ℕ) : Finset ℕ :=
  (Finset.range (S + 1)).filter fun t => t &&& S = t

theorem mem_submaskSet_iff {S t : ℕ} :
    t ∈ submaskSet S ↔ t &&& S = t := by
  simp only [submaskSet, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  exact fun h => Nat.lt_succ_of_le (h ▸ Nat.and_le_right)

theorem mem_submaskSet_iff_subset {n S t : ℕ} (hS : S < 2 ^ n) :
    t ∈ submaskSet S ↔ t < 2 ^ n ∧ maskToFinset (n := n) t ⊆ maskToFinset (n := n) S := by
  rw [mem_submaskSet_iff]
  constructor
  · intro h
    refine ⟨lt_of_le_of_lt (h ▸ Nat.and_le_right) hS, fun i hi => ?_⟩
    simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have := congrArg (·.testBit i.val) h
    rwa [Nat.testBit_and, hi, Bool.true_and] at this
  · rintro ⟨ht, hsub⟩
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.testBit_and]
    by_cases hk : k < n
    · cases htk : t.testBit k
      · simp
      · have hSi := hsub (by simp [maskToFinset, htk] : (⟨k, hk⟩ : Fin n) ∈ _)
        simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hSi
        simp [hSi]
    · rw [Nat.testBit_lt_two_pow
          (ht.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega : n ≤ k))),
        Bool.false_and]

theorem card_submaskSet {n S : ℕ} (hS : S < 2 ^ n) :
    (submaskSet S).card = 2 ^ (maskToFinset (n := n) S).card := by
  rw [← Finset.card_powerset]
  refine Finset.card_bij (fun t _ => maskToFinset (n := n) t)
    (fun t ht => Finset.mem_powerset.mpr ((mem_submaskSet_iff_subset hS).mp ht).2)
    (fun t₁ ht₁ t₂ ht₂ h => by
      rw [← finsetToMask_maskToFinset ((mem_submaskSet_iff_subset hS).mp ht₁).1,
        ← finsetToMask_maskToFinset ((mem_submaskSet_iff_subset hS).mp ht₂).1, h])
    fun T hT => ⟨finsetToMask T,
      (mem_submaskSet_iff_subset hS).mpr
        ⟨finsetToMask_lt T, (maskToFinset_finsetToMask T).symm ▸ Finset.mem_powerset.mp hT⟩,
      maskToFinset_finsetToMask T⟩

/-- Exact descending submask step: `(sub - 1) &&& S` is the largest submask of `S` strictly below
a positive submask `sub`. -/
theorem submask_step_spec {S sub : ℕ} (hsub : sub ∈ submaskSet S) (hpos : 0 < sub) :
    ((sub - 1) &&& S) ∈ submaskSet S ∧
    ((sub - 1) &&& S) < sub ∧
    ∀ t ∈ submaskSet S, t < sub → t ≤ ((sub - 1) &&& S) := by
  have hsub_and : sub &&& S = sub := mem_submaskSet_iff.mp hsub
  refine ⟨mem_submaskSet_iff.mpr (by rw [Nat.and_assoc, Nat.and_self]),
    Nat.lt_of_le_of_lt Nat.and_le_left (Nat.sub_lt hpos one_pos), fun t ht htsub => ?_⟩
  have ht_and : t &&& S = t := mem_submaskSet_iff.mp ht
  obtain ⟨jf, _, hj, hmin⟩ := maskToFinset_min'_spec hpos (Nat.lt_two_pow_self (n := sub))
  set j : ℕ := jf.val
  set q := sub / 2 ^ (j + 1)
  have hsub_rep : sub = 2 ^ (j + 1) * q + 2 ^ j :=
    eq_two_pow_add_mul_of_min_bit hj (mod_two_pow_eq_zero_of_testBit_false hmin)
  have hsub2_mul : sub - 2 ^ j = 2 ^ j * (2 * q) := by
    rw [show sub - 2 ^ j = 2 ^ (j + 1) * q by omega, pow_succ]
    ring
  have hnext_val : ((sub - 1) &&& S) = (sub - 2 ^ j) + (S % 2 ^ j) := by
    rw [hsub2_mul]
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.testBit_and, testBit_sub_one_of_min hj hmin,
      Nat.testBit_two_pow_mul_add _ (Nat.mod_lt S (Nat.two_pow_pos j))]
    by_cases hkj : k < j
    · simp [hkj, Nat.testBit_mod_two_pow]
    · by_cases hkeq : k = j
      · subst hkeq
        simp
      · have hSk := congrArg (·.testBit k) hsub_and
        rw [Nat.testBit_and] at hSk
        rw [ite_eq_right hkj, ite_eq_right hkj, ite_eq_right hkeq, hSk, hsub_rep,
          Nat.testBit_two_pow_mul_add _ (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self j)),
          ite_eq_right (by omega : ¬k < j + 1)]
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - j ≠ 0)
        rw [hd, show k - (j + 1) = d by omega, Nat.testBit_succ, show (2 * q) / 2 = q by omega]
  by_cases htlo : t < sub - 2 ^ j
  · omega
  · have htd : t / 2 ^ j = 2 * q := by
      refine Nat.div_eq_of_lt_le ?_ ?_
      · rw [mul_comm, ← hsub2_mul]
        omega
      · have : (2 * q + 1) * 2 ^ j = sub := by
          rw [hsub_rep, pow_succ]
          ring
        omega
    have hrm_and : (t % 2 ^ j) &&& (S % 2 ^ j) = t % 2 ^ j := Nat.eq_of_testBit_eq fun k => by
      rw [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hk : k < j
      · simpa only [hk, decide_true, Bool.true_and, Nat.testBit_and] using
          congrArg (·.testBit k) ht_and
      · simp [hk]
    have hrm_le : t % 2 ^ j ≤ S % 2 ^ j := hrm_and ▸ Nat.and_le_right
    have h2 := Nat.div_add_mod t (2 ^ j)
    rw [htd, ← hsub2_mul] at h2
    omega

theorem submask_filter_step_zero {S : ℕ} (h0 : 0 ∈ submaskSet S) :
    submaskSet S = insert 0 ((submaskSet S).filter (0 < ·)) :=
  Finset.ext fun t => by
    simp only [Finset.mem_insert, Finset.mem_filter]
    exact ⟨fun ht => (Nat.eq_zero_or_pos t).imp id (⟨ht, ·⟩),
      fun h => h.elim (· ▸ h0) And.left⟩

theorem submask_filter_step_pos {S sub : ℕ} (hsub : sub ∈ submaskSet S) (hpos : 0 < sub) :
    (submaskSet S).filter (((sub - 1) &&& S) < ·) =
      insert sub ((submaskSet S).filter (sub < ·)) := by
  obtain ⟨_, hstep_lt, hstep_max⟩ := submask_step_spec hsub hpos
  refine Finset.ext fun t => ?_
  simp only [Finset.mem_filter, Finset.mem_insert]
  refine ⟨fun ⟨ht, hgt⟩ => if htsub : t = sub then Or.inl htsub else Or.inr ⟨ht, ?_⟩,
    fun h => h.elim (fun he => he.symm ▸ ⟨hsub, hstep_lt⟩)
      fun ⟨ht, hgt⟩ => ⟨ht, lt_trans hstep_lt hgt⟩⟩
  by_contra hle
  have := hstep_max t ht (by omega)
  omega

/-! ### `3 ^ n` subcube sum identities and iteration helpers -/

private theorem sum_range_two_pow_maskToFinset {n : ℕ} (g : Finset (Fin n) → ℕ) :
    ∑ U ∈ Finset.range (2 ^ n), g (maskToFinset (n := n) U) = ∑ S : Finset (Fin n), g S :=
  Finset.sum_bij (fun U _ => maskToFinset (n := n) U)
    (fun _ _ => Finset.mem_univ _)
    (fun U₁ h₁ U₂ h₂ h => by
      rw [← finsetToMask_maskToFinset (Finset.mem_range.mp h₁),
        ← finsetToMask_maskToFinset (Finset.mem_range.mp h₂), h])
    (fun S _ => ⟨finsetToMask S, Finset.mem_range.mpr (finsetToMask_lt _),
      maskToFinset_finsetToMask S⟩)
    (fun _ _ => rfl)

private theorem sum_powerset_two_pow_card {α : Type*} (A : Finset α) :
    ∑ T ∈ A.powerset, 2 ^ T.card = 3 ^ A.card := by
  classical
  simpa [Finset.prod_const, show (2 : ℕ) + 1 = 3 by decide] using
    (Finset.prod_add (fun _ : α => (2 : ℕ)) (fun _ => 1) A).symm

theorem sum_two_pow_sub_card (n : ℕ) :
    ∑ U ∈ Finset.range (2 ^ n), 2 ^ (n - (maskToFinset (n := n) U).card) = 3 ^ n := by
  rw [sum_range_two_pow_maskToFinset (fun S => 2 ^ (n - S.card))]
  have hcompl : ∑ S : Finset (Fin n), 2 ^ (n - S.card) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, 2 ^ S.card :=
    Finset.sum_bij (fun S _ => Sᶜ) (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
      (fun _ _ _ _ h => compl_injective h) (fun S _ => ⟨Sᶜ, Finset.mem_univ _, compl_compl S⟩)
      (fun S _ => by rw [Finset.card_compl, Fintype.card_fin])
  rw [hcompl, sum_powerset_two_pow_card, Finset.card_univ, Fintype.card_fin]

theorem sum_level_submasks_mul_three (n : ℕ) :
    3 * ∑ S ∈ Finset.range (2 ^ n),
      ∑ _i ∈ maskToFinset (n := n) S, 2 ^ ((maskToFinset (n := n) S).card - 1) =
    n * 3 ^ n := by
  rw [sum_range_two_pow_maskToFinset (fun S => ∑ _i ∈ S, 2 ^ (S.card - 1))]
  have hswap : ∑ S : Finset (Fin n), ∑ _i ∈ S, 2 ^ (S.card - 1) =
      ∑ i : Fin n, ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (i ∈ ·),
        2 ^ (S.card - 1) := by
    trans ∑ S : Finset (Fin n), ∑ i : Fin n, if i ∈ S then 2 ^ (S.card - 1) else 0
    · exact Finset.sum_congr rfl fun S _ => by simp
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
  rw [hswap]
  cases n with
  | zero => simp
  | succ m =>
    have hinner (i : Fin (m + 1)) :
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin (m + 1)))).filter (i ∈ ·), 2 ^ (S.card - 1) =
          3 ^ m := by
      have hbi : ∑ S ∈ (Finset.univ : Finset (Finset (Fin (m + 1)))).filter (i ∈ ·),
          2 ^ (S.card - 1) = ∑ T ∈ (Finset.univ.erase i).powerset, 2 ^ T.card :=
        Finset.sum_bij (fun S _ => S.erase i)
          (fun S _ => Finset.mem_powerset.mpr (Finset.erase_subset_erase i (Finset.subset_univ S)))
          (fun S₁ h₁ S₂ h₂ h => by
            rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2,
              ← Finset.insert_erase (Finset.mem_filter.mp h₂).2, h])
          (fun T hT => ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_insert_self _ _⟩, Finset.erase_insert fun h =>
              (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl⟩)
          (fun S hS => by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hS).2])
      rw [hbi, sum_powerset_two_pow_card, show (Finset.univ.erase i : Finset (Fin (m + 1))).card = m
        by finset_card]
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [pow_succ]
    ring

theorem iterationSum_add_one (f : ℕ → ℕ) (k a : ℕ) :
    iterationSum (· + 1) f k a = ∑ i ∈ Finset.range k, f (a + i) := by
  induction k generalizing a with
  | zero => simp [iterationSum]
  | succ k ih =>
    rw [iterationSum, ih (a + 1), Finset.sum_range_succ', add_comm, Nat.add_zero]
    exact congrArg (· + f a) (Finset.sum_congr rfl fun i _ =>
      congrArg f (by omega : a + 1 + i = a + (i + 1)))

end Cslib.MCSP.PermOBDDAndAffineSubspace
