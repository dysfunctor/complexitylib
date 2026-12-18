/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
public import CslibFrontier.DataStructure.Dictionary.PerfectHashing.WordRAM.BuildHelpers
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.DataStructure.Dictionary.PerfectHashing.WordRAM.Existence
import CslibFrontier.Foundations.Data.List.Perm
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega

/-!
# Charged Randomized Word-RAM Las Vegas Builder for FKS Perfect Hashing

This file implements a **single fixed** randomized structured Word-RAM program
`buildCode : Code .exact 26` (lifted to `Basis.standard` via `.mapSimulates .exactStandard`) that
constructs a Fredman–Komlós–Szemerédi (FKS) two-level static perfect hash table
([FredmanKomlosSzemeredi1984], [CLRS2009] Section 11.5) using Dietzfelbinger's 1-word
multiply-shift hash family [DietzfelbingerHagerupKatajainenPenttonen1997] in **expected `O(n)`
Word-RAM instructions** and **`O(n)` words of total memory** (`buildSpace n = 41 * n + 9`).

No code is specialized on the key count `n`, universe bit-width `w₀`, base addresses `inBase` or
`outBase`, or machine word width `w`:

1. **Setup (`buildInitCode`):** initializes constants, `workBase = outBase + 28 * n + 6`, masks,
   and canonical `M₀ = topBits w₀ n`, `m₀ = 2 ^ M₀` via `clog2CapCode` in `≤ 32 * n + 46`
   deterministic instructions (avoiding any constant `> 6` so even `w = 4` when `n = 0` never
   overflows).
2. **Phase 1 — Top-level Las Vegas seed search & scattering (`topLevelPhaseCode`):** repeatedly
   samples `topSeed ∈ Fin (2 ^ (w₀ - 1))` (`1` `Code.rand` call) and runs `countAndCheckCode`
   until `∑ b_j² ≤ 4 * n`. By `toOuterMeasure_bad_topSeed_canonical_le` (exit probability `≥ 1/2`)
   and `ExecCodeDist.loop_geometric`, this completes almost surely in expected `O(n)` instructions,
   writes `[w₀, M₀, topSeed]` to `[outBase + 0..2]`, computes prefix sums, and scatters keys into
   contiguous bucket slices.
3. **Phase 2 — Per-bucket Las Vegas secondary construction (`buildBucketsCode`):** iterates
   `j = 0 .. m₀ - 1`, writing `[0, 0, 0]` for empty buckets and otherwise computing
   `M_j = secBits w₀ b_j`, repeatedly sampling `secSeed_j ∈ Fin (2 ^ (w₀ - 1))` via `secTrialCode`
   until `secTryInsertCode` reports zero collisions (exit probability `≥ 1/2` by
   `toOuterMeasure_bad_secSeed_le`), writing `[relOffset_j, M_j, secSeed_j]` to bucket header `j`,
   and advancing `relOff`. Composing inner `ExecCodeDist.loop_geometric` with outer
   `ExecCodeDist.loop_potential` sums expected times across buckets to `O(m₀ + ∑ 2 ^ M_j) = O(n)`.
4. **End-to-end compilation & lookup (`buildCode_execCodeDist`, `buildCode_program_halts`,
   `build_then_lookup`):** `buildCode` halts almost surely without faulting in expected
   `≤ buildExpectedTime n + 1 = 1328 * n + 215` flat Word-RAM instructions (in both `Basis.exact`
   and `Basis.standard`), preserves all memory outside `[outBase, outBase + buildSpace n)`, and on
   every supported output produces a `Table.Valid` FKS table at `[outBase, outBase + wordSize)`
   with `wordSize ≤ 28 * n + 6` on which `lookupCode` answers every `w`-bit membership query in
   `≤ 41` deterministic instructions.

## Main definitions

* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.buildExpectedTime`: explicit linear
  expected instruction bound `1328 * n + 214` for `buildCode`.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.buildCode`: single fixed exact-basis
  randomized Word-RAM FKS table builder.

## Main results

* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.buildCode_execCodeDist`: compositional
  `ExecCodeDist` certificate for `buildCode` (`expectedTime ≤ 1328 * n + 214`) producing a valid
  `Table w₀` with `T.StoredAt keys outBase y.mem` and frame preservation on every supported output.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.buildCode_program_halts`,
  `buildCode_toStandard_program_halts`: compiled flat randomized Word-RAM expected time
  (`≤ 1328 * n + 215`), fault-freedom, and almost-sure halting over `Basis.exact` and
  `Basis.standard`.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.build_then_lookup`: every supported
  output of `buildCode` satisfies `Rep` and supports `≤ 41`-instruction deterministic membership
  queries via `lookupCode` (both `Basis.exact` and `Basis.standard`).

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 3rd ed.,
  Section 11.5][CLRS2009]
* [M. Dietzfelbinger, T. Hagerup, J. Katajainen and M. Penttonen, *A Reliable Randomized Algorithm
  for the Closest-Pair Problem*, Lemma 2.4][DietzfelbingerHagerupKatajainenPenttonen1997]
* [M. L. Fredman, J. Komlós and E. Szemerédi, *Storing a Sparse Table with O(1) Worst Case Access
  Time*][FredmanKomlosSzemeredi1984]
-/

public section

namespace Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM

open Finset Cslib.WordRAM Cslib.Probability
open Reg BuildReg
open scoped Cslib.WordRAM ENNReal

/-- Explicit linear expected instruction bound `1328 * n + 214` for `buildCode`. -/
@[expose, wram_arith] def buildExpectedTime (n : ℕ) : ℕ :=
  1328 * n + 214

/-! ### Shared bucket, register-frame, probability, and table-assembly helpers -/

/-- Keys of `keys` routed to top-level bucket `j` under canonical `topBits w₀ keys.length`. -/
private abbrev topBucketList {w₀ : ℕ} (keys : List (Fin (2 ^ w₀)))
    (topSeed : Fin (2 ^ (w₀ - 1))) (j : ℕ) : List (Fin (2 ^ w₀)) :=
  keys.filter fun x => decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed x = j)

/-- Starting offset of bucket `j`'s slice in the scattered key array. -/
private abbrev topBucketStart {w₀ : ℕ} (keys : List (Fin (2 ^ w₀)))
    (topSeed : Fin (2 ^ (w₀ - 1))) (j : ℕ) : ℕ :=
  ∑ t ∈ Finset.range j, (topBucketList keys topSeed t).length

/-- Top-level FKS sum-of-squares condition `∑ b_j² ≤ 4 n` for canonical `topBits`. -/
private abbrev GoodTopSeed {w₀ : ℕ} (keys : List (Fin (2 ^ w₀)))
    (topSeed : Fin (2 ^ (w₀ - 1))) : Prop :=
  ∑ j : Fin (2 ^ topBits w₀ keys.length),
    (keys.toFinset.filter fun x =>
      multiplyShift w₀ (topBits w₀ keys.length) topSeed x = j.val).card ^ 2 ≤ 4 * keys.length

/-- Secondary-table slot invariant for bucket `L` inserted at `[outBase + relOff, +2 ^ M)`. -/
private abbrev SecSlotsAt {w₀ : ℕ} (M : ℕ) (seed : Fin (2 ^ (w₀ - 1)))
    (L : List (Fin (2 ^ w₀))) (outBase relOff : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ s < 2 ^ M,
    (mem (outBase + relOff + s) = 0 ↔ ∀ x ∈ L, multiplyShift w₀ M seed x ≠ s) ∧
    (∀ x ∈ L, multiplyShift w₀ M seed x = s → mem (outBase + relOff + s) = x.val + 1)

/-- Phase-1 workspace contents (`counts`, `starts`, `scattered`) at `outBase + spaceBound n`. -/
private structure Phase1Mem {w₀ : ℕ} (keys : List (Fin (2 ^ w₀)))
    (topSeed : Fin (2 ^ (w₀ - 1))) (outBase : ℕ) (mem : ℕ → ℕ) : Prop where
  hcnt : ∀ j < 2 ^ topBits w₀ keys.length,
    mem (outBase + spaceBound keys.length + j) = (topBucketList keys topSeed j).length
  hst : ∀ j < 2 ^ topBits w₀ keys.length,
    mem (outBase + spaceBound keys.length + 2 ^ topBits w₀ keys.length + j) =
      topBucketStart keys topSeed j
  hscat : ∀ j < 2 ^ topBits w₀ keys.length,
    ∀ k (hk : k < (topBucketList keys topSeed j).length),
      mem (outBase + spaceBound keys.length + 3 * 2 ^ topBits w₀ keys.length +
        topBucketStart keys topSeed j + k) = ((topBucketList keys topSeed j)[k]'hk).val

/-- Fixed base registers initialized by `buildInitCode` and preserved throughout Phases 1 and 2. -/
private structure BaseRegs (w₀ n inBase outBase : ℕ) (u : Data rBuild) : Prop where
  hin : u.regs bIn = inBase
  hn : u.regs bN = n
  hw0 : u.regs bW0 = w₀
  hbase : u.regs bBase = outBase
  h0 : u.regs bZero = 0
  h1 : u.regs bOne = 1
  h2 : u.regs bTwo = 2
  h3 : u.regs bThree = 3
  hwork : u.regs bWork = outBase + spaceBound n
  hmask : u.regs bMask = 2 ^ w₀ - 1
  hseedMax : u.regs bSeedMax = 2 ^ (w₀ - 1) - 1
  htopBits : u.regs bTopBits = topBits w₀ n
  hm0 : u.regs bM0 = 2 ^ topBits w₀ n

/-- Registers preserved across every secondary Las Vegas trial (`secTrialCode`). -/
private structure SecRegs (w₀ outBase relOff sliceBase len : ℕ) (u : Data rBuild) : Prop where
  hbase : u.regs bBase = outBase
  hrel : u.regs bRelOff = relOff
  hstart : u.regs bStart = sliceBase
  htarg : u.regs bTarget = len
  hwidth : u.regs bWidth = 2 ^ secBits w₀ len
  h0 : u.regs bZero = 0
  h1 : u.regs bOne = 1
  h2 : u.regs bTwo = 2
  hmask : u.regs bMask = 2 ^ w₀ - 1
  hshift : u.regs bShift = w₀ - secBits w₀ len
  hsm : u.regs bSeedMax = 2 ^ (w₀ - 1) - 1

private theorem sum_filter_lt_succ {m : ℕ} (f : Fin m → ℕ) (j : Fin m) :
    (∑ k : Fin m with k.val < j.val + 1, f k) =
      (∑ k : Fin m with k.val < j.val, f k) + f j := by
  let s := Finset.univ.filter fun k : Fin m => k.val < j.val
  have hfilt : (Finset.univ.filter fun k : Fin m => k.val < j.val + 1) = insert j s := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, s]; omega
  rw [hfilt, Finset.sum_insert (by simp [s]), add_comm]

private theorem relOffset_eq_headerSize_add_sum_lt {w₀ : ℕ} (T : Table w₀)
    (keys : List (Fin (2 ^ w₀))) (j : Fin (2 ^ T.topBits)) :
    T.relOffset keys j =
      headerSize T.topBits + ∑ k : Fin (2 ^ T.topBits) with k.val < j.val, T.width keys k := by
  unfold Table.relOffset; congr 1
  refine Finset.sum_congr (by
    ext k; simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def])
    fun _ _ => rfl

private theorem sum_filter_length_range {α : Type*} (L : List α) {m : ℕ} (f : α → ℕ)
    (hf : ∀ x ∈ L, f x < m) :
    ∑ j ∈ Finset.range m, (L.filter (fun x => decide (f x = j))).length = L.length := by
  have hlen := (List.flatMap_filter_key_perm (keys := List.range m) (xs := L) f
    List.nodup_range fun x hx => List.mem_range.mpr (hf x hx)).length_eq
  rwa [List.length_flatMap, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at hlen

private theorem sum_filter_prefix_add_le {w₀ : ℕ}
    (keys : List (Fin (2 ^ w₀))) (seed : Fin (2 ^ (w₀ - 1)))
    {j : ℕ} (hj : j < 2 ^ topBits w₀ keys.length) :
    topBucketStart keys seed j + (topBucketList keys seed j).length ≤ keys.length := by
  have hsum_all := sum_filter_length_range keys (multiplyShift w₀ (topBits w₀ keys.length) seed)
    fun x _ => multiplyShift_lt (topBits_le w₀ _) seed x
  rw [← hsum_all, ← Finset.sum_range_succ]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hj)

private theorem half_le_toOuterMeasure_map_of_bad_le_half {w₀ : ℕ}
    {bad : Set (Fin (2 ^ (w₀ - 1)))}
    (hbad : (PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1)))).toOuterMeasure bad ≤ 2⁻¹)
    {α : Type*} {f : Fin (2 ^ (w₀ - 1) - 1 + 1) → α} {E : Set α}
    (hgood : ∀ k, finCongr (Nat.sub_add_cancel (Nat.one_le_two_pow (n := w₀ - 1))) k ∉ bad →
      f k ∈ E) :
    (2⁻¹ : ℝ≥0∞) ≤
      ((ProbComp.unifFin (2 ^ (w₀ - 1) - 1)).eval.map f).toOuterMeasure E := by
  classical
  let e : Fin (2 ^ (w₀ - 1) - 1 + 1) ≃ Fin (2 ^ (w₀ - 1)) :=
    finCongr (Nat.sub_add_cancel Nat.one_le_two_pow)
  let μ₀ : PMF (Fin (2 ^ (w₀ - 1))) := PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1)))
  have hhalf : (2⁻¹ : ℝ≥0∞) ≤ μ₀.toOuterMeasure badᶜ := by
    have h := Cslib.Probability.PMF.one_sub_le_toOuterMeasure_compl μ₀ bad hbad
    rwa [ENNReal.sub_eq_of_eq_add (by simp) ENNReal.inv_two_add_inv_two.symm] at h
  have hpush : μ₀.toOuterMeasure badᶜ ≤
      ((PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1) - 1 + 1))).map f).toOuterMeasure E := by
    have hμ : μ₀ = (PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1) - 1 + 1))).map e :=
      (PMF.uniformOfFintype_map_equiv e).symm
    rw [hμ, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    exact MeasureTheory.OuterMeasure.mono _ fun k hk => hgood k hk
  rw [ProbComp.eval_unifFin]
  exact hhalf.trans hpush

private theorem div_inv_two_eq_two_mul (x : ℝ≥0∞) : x / (2⁻¹ : ℝ≥0∞) = 2 * x := by
  rw [div_eq_mul_inv, inv_inv, mul_comm]

/-- Compose uniform `bSeed ← rand bSeedMax` with a deterministic continuation `code` taking
at most `T` steps for every sampled seed. -/
private theorem execCodeDist_rand_seed_seq {w w₀ T : ℕ} (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (code : Code .exact rBuild) {z : Data rBuild} (hsm : z.regs bSeedMax = 2 ^ (w₀ - 1) - 1)
    (f : Fin (2 ^ (w₀ - 1) - 1 + 1) → Data rBuild)
    (hf : ∀ k, ExecWithin w code (z.set bSeed k.val) (f k) T) :
    ExecCodeDist w (.seq (ram_exact[bSeed ← rand bSeedMax]) code) z
      ((ProbComp.unifFin (2 ^ (w₀ - 1) - 1)).eval.map f) ((T + 1 : ℕ) : ℝ≥0∞) := by
  classical
  have hfit_sm : Fits w (2 ^ (w₀ - 1) - 1) := by fits
  have hrand_gen : ∀ m, z.regs bSeedMax = m → Fits w m →
      ExecCodeDist w (ram_exact[bSeed ← rand bSeedMax] : Code .exact rBuild) z
        ((ProbComp.unifFin m).eval.map fun k => z.set bSeed k.val) 1 := by
    rintro _ rfl hfm; exact ExecCodeDist.rand (B := .exact) (dst := bSeed) hfm
  have hrand := hrand_gen (2 ^ (w₀ - 1) - 1) hsm hfit_sm
  have hseq := ExecCodeDist.seq_const hrand
    (μ₂ := fun u => if h : ∃ k : Fin (2 ^ (w₀ - 1) - 1 + 1), u = z.set bSeed k.val then
      PMF.pure (f h.choose) else PMF.pure u)
    (T₂ := fun _ => (T : ℝ≥0∞)) (B₂ := (T : ℝ≥0∞))
    (fun u hu => by
      supp_cases hu with ⟨k, rfl⟩
      have hex : ∃ k' : Fin (2 ^ (w₀ - 1) - 1 + 1), z.set bSeed k.val = z.set bSeed k'.val :=
        ⟨k, rfl⟩
      have hk_eq : hex.choose = k := Fin.ext <| by
        simpa using (congrArg (fun d => d.regs bSeed) hex.choose_spec).symm
      simpa only [hex, ↓reduceDIte, hk_eq] using ExecCodeDist.of_execWithin (hf k))
    (fun _ _ => le_rfl)
  have hμ_eq : ((ProbComp.unifFin (2 ^ (w₀ - 1) - 1)).eval.map fun k => z.set bSeed k.val).bind
      (fun u => if h : ∃ k : Fin (2 ^ (w₀ - 1) - 1 + 1), u = z.set bSeed k.val then
        PMF.pure (f h.choose) else PMF.pure u) =
      (ProbComp.unifFin (2 ^ (w₀ - 1) - 1)).eval.map f := by
    rw [PMF.bind_map, PMF.map]
    refine congrArg _ (funext fun k => ?_)
    have hex : ∃ k' : Fin (2 ^ (w₀ - 1) - 1 + 1), z.set bSeed k.val = z.set bSeed k'.val :=
      ⟨k, rfl⟩
    have hk_eq : hex.choose = k := Fin.ext <| by
      simpa using (congrArg (fun d => d.regs bSeed) hex.choose_spec).symm
    simp only [hex, ↓reduceDIte, hk_eq, Function.comp_def]
  exact hseq.congr_dist hμ_eq (by push_cast; rw [add_comm])

private theorem card_le_two_pow_secBits {w₀ : ℕ} {B : Finset (Fin (2 ^ w₀))} (hne : B.card ≠ 0) :
    B.card ≤ 2 ^ secBits w₀ B.card := by
  unfold secBits
  rcases le_total w₀ (Nat.clog 2 (2 * B.card * (B.card - 1))) with hle | hle
  · rw [min_eq_left hle]
    exact (Finset.card_le_univ B).trans_eq (by simp)
  · rw [min_eq_right hle]
    rcases le_or_gt B.card 1 with h1 | h2
    · have : B.card = 1 := by omega
      rw [this]; exact Nat.one_le_two_pow
    · have hclog := Nat.le_pow_clog Nat.one_lt_two (2 * B.card * (B.card - 1))
      have hb1 : 1 ≤ B.card - 1 := by omega
      exact (Nat.le_mul_of_pos_right _ (by omega : 0 < 2 * (B.card - 1))).trans
        (by rw [show B.card * (2 * (B.card - 1)) = 2 * B.card * (B.card - 1) by ring]; exact hclog)

private theorem exists_bucket_slot_of_lt_wordSize {w₀ : ℕ} (T : Table w₀)
    (keys : List (Fin (2 ^ w₀))) {off : ℕ}
    (hlo : headerSize T.topBits ≤ off) (hhi : off < T.wordSize keys) :
    ∃ j : Fin (2 ^ T.topBits), ∃ s < T.width keys j, off = T.relOffset keys j + s := by
  have haux : ∀ m ≤ 2 ^ T.topBits,
      off < headerSize T.topBits + ∑ k : Fin (2 ^ T.topBits) with k.val < m, T.width keys k →
      ∃ j : Fin (2 ^ T.topBits), ∃ s < T.width keys j, off = T.relOffset keys j + s := by
    intro m; induction m with
    | zero => intro _ hlt; simp at hlt; omega
    | succ m ih =>
      intro hm hlt
      let jm : Fin (2 ^ T.topBits) := ⟨m, by omega⟩
      have hsplit : (∑ k : Fin (2 ^ T.topBits) with k.val < m + 1, T.width keys k) =
          (∑ k : Fin (2 ^ T.topBits) with k.val < m, T.width keys k) + T.width keys jm :=
        sum_filter_lt_succ (T.width keys) jm
      rw [hsplit, ← add_assoc] at hlt
      by_cases hprev : off < headerSize T.topBits +
          ∑ k : Fin (2 ^ T.topBits) with k.val < m, T.width keys k
      · exact ih (by omega) hprev
      · have hrel : T.relOffset keys jm =
            headerSize T.topBits + ∑ k : Fin (2 ^ T.topBits) with k.val < m, T.width keys k :=
          relOffset_eq_headerSize_add_sum_lt T keys jm
        exact ⟨jm, off - T.relOffset keys jm, by rw [hrel]; omega, by rw [hrel]; omega⟩
  refine haux (2 ^ T.topBits) le_rfl ?_
  have huniv : (Finset.univ.filter fun k : Fin (2 ^ T.topBits) => k.val < 2 ^ T.topBits) =
      Finset.univ := by ext k; simp
  simpa only [Table.wordSize, huniv] using hhi

private theorem relSlot_ne_of_topHash_ne {w₀ : ℕ} (T : Table w₀) {keys : List (Fin (2 ^ w₀))}
    {x : Fin (2 ^ w₀)} (hx : x ∈ keys) {j : Fin (2 ^ T.topBits)} {s : ℕ}
    (hs : s < T.width keys j) (hne : T.topHash x ≠ j) :
    T.relSlot keys x ≠ T.relOffset keys j + s := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := T.relSlot_lt_relOffset_add_width hx
    have := T.relOffset_add_width_le (keys := keys) hlt; omega
  · have := T.relOffset_add_width_le (keys := keys) hgt
    have : T.relOffset keys (T.topHash x) ≤ T.relSlot keys x := Nat.le_add_right _ _
    omega

private theorem slot_eq_wordAt_of_secTryInsert {w₀ : ℕ} (T : Table w₀)
    {keys : List (Fin (2 ^ w₀))} (j : Fin (2 ^ T.topBits)) {s : ℕ} (hs : s < T.width keys j)
    {val : ℕ}
    (h0 : val = 0 ↔
      ∀ x ∈ keys.filter (fun z => decide (multiplyShift w₀ T.topBits T.topSeed z = j.val)),
        multiplyShift w₀ (T.secBits j) (T.secSeed j) x ≠ s)
    (h1 : ∀ x ∈ keys.filter (fun z => decide (multiplyShift w₀ T.topBits T.topSeed z = j.val)),
      multiplyShift w₀ (T.secBits j) (T.secSeed j) x = s → val = x.val + 1) :
    val = T.wordAt keys (T.relOffset keys j + s) := by
  have hoff : headerSize T.topBits ≤ T.relOffset keys j + s :=
    (T.headerSize_le_relOffset keys j).trans (Nat.le_add_right _ _)
  rw [T.wordAt_of_headerSize_le hoff]
  have hmatch : ∀ x ∈ keys,
      (T.relSlot keys x = T.relOffset keys j + s) ↔
        (T.topHash x = j ∧ multiplyShift w₀ (T.secBits j) (T.secSeed j) x = s) := fun x hx => by
    constructor
    · intro heq
      have htop : T.topHash x = j := by
        by_contra hne; exact relSlot_ne_of_topHash_ne T hx hs hne heq
      refine ⟨htop, ?_⟩
      simp only [Table.relSlot, Table.secHash, htop] at heq
      omega
    · rintro ⟨htop, hsec⟩
      simp only [Table.relSlot, Table.secHash, htop, hsec]
  cases hf : keys.find? (fun x => decide (T.relSlot keys x = T.relOffset keys j + s)) with
  | some x =>
    have hxmem := List.mem_of_find?_eq_some hf
    obtain ⟨htop, hsec⟩ := (hmatch x hxmem).mp (by simpa using List.find?_some hf)
    exact h1 x (List.mem_filter.mpr ⟨hxmem, by simpa [Table.topHash] using congrArg Fin.val htop⟩)
      hsec
  | none =>
    refine h0.mpr fun x hxfilt => ?_
    obtain ⟨hxmem, hxtop⟩ := List.mem_filter.mp hxfilt
    have htop : T.topHash x = j := Fin.ext (by simpa [Table.topHash] using hxtop)
    have hne : T.relSlot keys x ≠ T.relOffset keys j + s := by
      simpa using List.find?_eq_none.mp hf x hxmem
    exact fun hsec => hne ((hmatch x hxmem).mpr ⟨htop, hsec⟩)

private theorem storedAt_of_parts {w₀ outBase : ℕ} (T : Table w₀) (keys : List (Fin (2 ^ w₀)))
    {mem : ℕ → ℕ}
    (h0 : mem outBase = w₀) (h1 : mem (outBase + 1) = T.topBits)
    (h2 : mem (outBase + 2) = T.topSeed.val)
    (hhdr : ∀ j : Fin (2 ^ T.topBits),
      mem (outBase + 3 + 3 * j.val) = T.wordAt keys (3 + 3 * j.val) ∧
      mem (outBase + 3 + 3 * j.val + 1) = T.wordAt keys (3 + 3 * j.val + 1) ∧
      mem (outBase + 3 + 3 * j.val + 2) = T.wordAt keys (3 + 3 * j.val + 2))
    (hblk : ∀ j : Fin (2 ^ T.topBits), ∀ s < T.width keys j,
      mem (outBase + T.relOffset keys j + s) = T.wordAt keys (T.relOffset keys j + s)) :
    T.StoredAt keys outBase mem := by
  intro off hoff
  by_cases ho0 : off = 0
  · subst ho0; simpa using h0
  by_cases ho1 : off = 1
  · subst ho1; simpa using h1
  by_cases ho2 : off = 2
  · subst ho2; simpa using h2
  by_cases hoh : off < headerSize T.topBits
  · let j : Fin (2 ^ T.topBits) := ⟨(off - 3) / 3, by wram_omega⟩
    have hmod : (off - 3) % 3 = 0 ∨ (off - 3) % 3 = 1 ∨ (off - 3) % 3 = 2 := by omega
    rcases hmod with hr | hr | hr
    · have hoff_eq : off = 3 + 3 * j.val := by dsimp only [j]; omega
      rw [hoff_eq, ← add_assoc]; exact (hhdr j).1
    · have hoff_eq : off = 3 + 3 * j.val + 1 := by dsimp only [j]; omega
      rw [hoff_eq, show outBase + (3 + 3 * j.val + 1) = outBase + 3 + 3 * j.val + 1 by omega]
      exact (hhdr j).2.1
    · have hoff_eq : off = 3 + 3 * j.val + 2 := by dsimp only [j]; omega
      rw [hoff_eq, show outBase + (3 + 3 * j.val + 2) = outBase + 3 + 3 * j.val + 2 by omega]
      exact (hhdr j).2.2
  · obtain ⟨j, s, hs, rfl⟩ := exists_bucket_slot_of_lt_wordSize T keys (not_lt.mp hoh) hoff
    rw [← add_assoc]; exact hblk j s hs

/-! ### Stage 0: Deterministic setup (`buildInitCode`) -/

/-- Deterministic setup: initializes constants `0, 1, 2, 3`, `bWork = outBase + spaceBound n`
(computing `28 * n` by additions so no constant `> 6` is needed), `bMask = 2 ^ w₀ - 1`,
`bSeedMax = 2 ^ (w₀ - 1) - 1`, computes `M₀ = topBits w₀ n` and `m₀ = 2 ^ M₀` via `clog2CapCode`,
and writes `[w₀, M₀]` into `[outBase, outBase + 1]`. Runs in `≤ 32 * n + 46` instructions. -/
private def buildInitCode : Code .exact rBuild :=
  .seq (ram_exact[
    bZero ← #0; bOne ← #1; bTwo ← #2; bThree ← #3;
    bTmp ← bN + bN; bWork ← bTmp + bN; bWork ← bWork + bWork; bWork ← bWork + bN;
    bWork ← bWork + bWork; bWork ← bWork + bWork; bTmp ← #6; bWork ← bWork + bTmp;
    bWork ← bBase + bWork;
    bMask ← bOne <<< bW0; bMask ← bMask - bOne;
    bTmp ← bW0 - bOne; bSeedMax ← bOne <<< bTmp; bSeedMax ← bSeedMax - bOne;
    bTmp ← bN + bN])
    (.seq clog2CapCode
      (ram_exact[
        bTopBits ← bSecBits; bM0 ← bWidth; bShift ← bW0 - bTopBits;
        *bBase ← bW0; bAddr ← bBase + bOne; *bAddr ← bTopBits]))

private theorem buildInitCode_execWithin {w w₀ n inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) (hfit_out : Fits w (outBase + buildSpace n))
    {x : Data rBuild}
    (hin : x.regs bIn = inBase) (hn : x.regs bN = n)
    (hw0 : x.regs bW0 = w₀) (hbase : x.regs bBase = outBase) :
    ∃ y, ExecWithin w buildInitCode x y (32 * n + 46) ∧
      BaseRegs w₀ n inBase outBase y ∧
      y.regs bShift = w₀ - topBits w₀ n ∧
      y.mem outBase = w₀ ∧ y.mem (outBase + 1) = topBits w₀ n ∧
      (∀ a, a ≠ outBase → a ≠ outBase + 1 → y.mem a = x.mem a) := by
  have hfit_bs : Fits w (outBase + (41 * n + 9)) := hfit_out
  have hfit_6 : Fits w 6 := by wram_omega
  have hM_le : min w₀ (Nat.clog 2 (2 * n)) ≤ 4 * n + 1 :=
    Nat.lt_two_pow_self.le.trans (two_pow_topBits_le w₀ n)
  have htop_le : topBits w₀ n ≤ w₀ := topBits_le w₀ n
  refine WP.exists_execWithin ?_
  wram_exec [buildInitCode, hin, hn, hw0, hbase, Nat.shiftLeft_eq, one_mul,
    show 2 * n + n + (2 * n + n) + n + (2 * n + n + (2 * n + n) + n) +
      (2 * n + n + (2 * n + n) + n + (2 * n + n + (2 * n + n) + n)) + 6 =
      spaceBound n by wram_omega,
    show n + n = 2 * n by omega]
  wram_call (clog2CapCode_execWithin (target := 2 * n))
    with u ⟨h2m, h2w, h2mem, h2reg⟩
  wram_exec * [h2m, h2w, show min w₀ (Nat.clog 2 (2 * n)) = topBits w₀ n from rfl]
  refine ⟨by omega, by regs_frame, by regs_frame,
    by wram_simp [show outBase ≠ outBase + 1 by omega], by wram_simp,
    fun a ha0 ha1 => by wram_simp [ha0, ha1, h2mem]⟩

/-! ### Stage 1: Top-level Las Vegas seed search & key scattering (`topLevelPhaseCode`) -/

/-- Single randomized Phase-1 trial: samples a uniform odd multiplier seed `b < 2 ^ (w₀ - 1)`
and runs `countAndCheckCode` to tally buckets and test `∑ b_j² ≤ 4 * n`. -/
private def topTrialCode : Code .exact rBuild :=
  .seq (ram_exact[bSeed ← rand bSeedMax]) countAndCheckCode

/-- Phase 1: repeatedly samples `topSeed` until `∑ b_j² ≤ 4 * n`, writes `topSeed` into
`outBase + 2`, computes bucket prefix sums, and scatters keys into contiguous bucket slices. -/
private def topLevelPhaseCode : Code .exact rBuild :=
  .seq (ram_exact[bOk ← #0])
    (.seq (ram_exact[while bOk = bZero do [ ⟪topTrialCode⟫ ]])
      (.seq (ram_exact[bAddr ← bBase + bTwo; *bAddr ← bSeed])
        (.seq prefixSumsCode scatterKeysCode)))

/-- Shared invariant for Phase-1 states (base registers + `bShift` fixed, memory outside `counts`
preserved). -/
private structure TopInv {w₀ : ℕ} (keys : List (Fin (2 ^ w₀))) (inBase outBase : ℕ)
    (mem₀ : ℕ → ℕ) (u : Data rBuild) : Prop where
  base : BaseRegs w₀ keys.length inBase outBase u
  hshift : u.regs bShift = w₀ - topBits w₀ keys.length
  hframe : ∀ a, a < outBase + spaceBound keys.length ∨
    outBase + spaceBound keys.length + 2 ^ topBits w₀ keys.length ≤ a → u.mem a = mem₀ a

private theorem topTrialCode_execCodeDist {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    (hdisj : inBase + keys.length ≤ outBase ∨ outBase + buildSpace keys.length ≤ inBase)
    {mem₀ : ℕ → ℕ} (hkeys : ∀ i (hi : i < keys.length), mem₀ (inBase + i) = keys[i].val)
    {z : Data rBuild} (hz : TopInv keys inBase outBase mem₀ z) :
    let M₀ := topBits w₀ keys.length
    ∃ μ, ExecCodeDist w topTrialCode z μ (82 * keys.length + 32 : ℕ) ∧
      (∀ y ∈ μ.support, TopInv keys inBase outBase mem₀ y ∧
        (y.regs bOk = 0 ∨ y.regs bOk = 1) ∧
        ∃ seed : Fin (2 ^ (w₀ - 1)), y.regs bSeed = seed.val ∧
          (∀ j < 2 ^ M₀,
            y.mem (outBase + spaceBound keys.length + j) = (topBucketList keys seed j).length) ∧
          (y.regs bOk = 1 ↔ GoodTopSeed keys seed)) ∧
      (2⁻¹ : ℝ≥0∞) ≤ μ.toOuterMeasure {y | ¬(Cond.eq bOk bZero).Holds y} := by
  classical
  intro M₀
  let e : Fin (2 ^ (w₀ - 1) - 1 + 1) ≃ Fin (2 ^ (w₀ - 1)) :=
    finCongr (Nat.sub_add_cancel Nat.one_le_two_pow)
  have hm0_le : 2 ^ topBits w₀ keys.length ≤ 4 * keys.length + 1 :=
    two_pow_topBits_le w₀ keys.length
  have hdet : ∀ k : Fin (2 ^ (w₀ - 1) - 1 + 1),
      ∃ y, ExecWithin w countAndCheckCode (z.set bSeed k.val) y (82 * keys.length + 31) ∧
        TopInv keys inBase outBase mem₀ y ∧
        (y.regs bOk = 0 ∨ y.regs bOk = 1) ∧ y.regs bSeed = (e k).val ∧
        (∀ j < 2 ^ M₀,
          y.mem (outBase + spaceBound keys.length + j) = (topBucketList keys (e k) j).length) ∧
        (y.regs bOk = 1 ↔ GoodTopSeed keys (e k)) := fun k => by
    obtain ⟨y, hy, hreg, hcnt, hfr, hok, hbit⟩ := countAndCheckCode_execWithin
      (M₀ := topBits w₀ keys.length) (inBase := inBase)
      (workBase := outBase + spaceBound keys.length)
      (d := z.set bSeed k.val) hw₀ (topBits_le w₀ _) hw (e k) hnd hfit_in
      (by wram_omega) (by wram_omega) (by wram_omega)
      (fun i hi => (hz.hframe _ (by wram_omega)).trans (hkeys i hi))
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
      (by regs_frame) (by wram_simp [e]; rfl)
    rw [← Fin.sum_univ_eq_sum_range] at hok
    exact ⟨y, hy.mono (by omega),
      ⟨by regs_frame, by regs_frame, fun a ha => (hfr a ha).trans (hz.hframe a ha)⟩,
      hbit, by regs_frame, hcnt, hok⟩
  choose f hf_exec hf_inv hf_bit hf_seed hf_cnt hf_ok using hdet
  refine ⟨(ProbComp.unifFin (2 ^ (w₀ - 1) - 1)).eval.map f,
    execCodeDist_rand_seed_seq hw₀ hw countAndCheckCode hz.base.hseedMax f hf_exec,
    fun y hy => by
      supp_cases hy with ⟨k, rfl⟩
      exact ⟨hf_inv k, hf_bit k, e k, hf_seed k, hf_cnt k, hf_ok k⟩, ?_⟩
  have hbad := toOuterMeasure_bad_topSeed_canonical_le (S := keys.toFinset) hw₀
    (List.toFinset_card_le keys)
  rw [List.toFinset_card_of_nodup hnd] at hbad
  exact half_le_toOuterMeasure_map_of_bad_le_half hbad fun k hnotbad => by
    have h1 := (hf_ok k).mpr (by simpa [Set.mem_ofPred_eq, not_lt, e] using hnotbad)
    simp [Cond.Holds, (hf_inv k).base.h0, h1]

/-- Deterministic post-loop stage of Phase 1: write `topSeed`, compute prefix sums, and scatter
`keys` into contiguous bucket slices (`≤ 60 * n + 23` instructions). -/
private theorem topLevelPhase_post {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) {keys : List (Fin (2 ^ w₀))}
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    (hdisj : inBase + keys.length ≤ outBase ∨ outBase + buildSpace keys.length ≤ inBase)
    {mem₀ : ℕ → ℕ} (hkeys : ∀ i (hi : i < keys.length), mem₀ (inBase + i) = keys[i].val)
    {u : Data rBuild} (huI : TopInv keys inBase outBase mem₀ u)
    {seed : Fin (2 ^ (w₀ - 1))} (hsd : u.regs bSeed = seed.val)
    (hcnt : ∀ j < 2 ^ topBits w₀ keys.length,
      u.mem (outBase + spaceBound keys.length + j) = (topBucketList keys seed j).length) :
    let m₀ := 2 ^ topBits w₀ keys.length
    let wb := outBase + spaceBound keys.length
    ∃ y, ExecWithin w
        (.seq (ram_exact[bAddr ← bBase + bTwo; *bAddr ← bSeed])
          (.seq prefixSumsCode scatterKeysCode)) u y (60 * keys.length + 23) ∧
      BaseRegs w₀ keys.length inBase outBase y ∧
      y.mem (outBase + 2) = seed.val ∧
      Phase1Mem keys seed outBase y.mem ∧
      (∀ a, a ≠ outBase + 2 → (a < wb ∨ wb + 3 * m₀ + keys.length ≤ a) → y.mem a = mem₀ a) := by
  intro m₀ wb
  have hm0_le : 2 ^ topBits w₀ keys.length ≤ 4 * keys.length + 1 :=
    two_pow_topBits_le w₀ keys.length
  have hsum_eq : ∑ j ∈ Finset.range m₀, (topBucketList keys seed j).length = keys.length :=
    sum_filter_length_range keys (multiplyShift w₀ (topBits w₀ keys.length) seed) fun k _ =>
      multiplyShift_lt (topBits_le w₀ _) seed k
  have hfit2 : Fits w (outBase + 2) := by wram_omega
  have hfit_wb3 : Fits w (wb + 3 * m₀) := by wram_omega
  have hfit_n : Fits w keys.length := by wram_omega
  have hfit_wb3n : Fits w (wb + 3 * m₀ + keys.length) := by wram_omega
  have hdisj_sc : inBase + keys.length ≤ wb + 2 * m₀ ∨ wb + 3 * m₀ + keys.length ≤ inBase := by
    wram_omega
  refine WP.exists_execWithin ?_
  wram_exec * [hsd]
  wram_call (prefixSumsCode_execWithin (m₀ := m₀) (workBase := wb) (n := keys.length)
    hfit_wb3 hfit_n (fun j => (topBucketList keys seed j).length) hsum_eq.le)
    with u₂ ⟨hu2reg, hu2st, hu2cu, hu2fr⟩
  · wram_call (scatterKeysCode_execWithin (M₀ := topBits w₀ keys.length) (inBase := inBase)
      (workBase := wb) hw₀ (topBits_le w₀ _) hw seed keys hfit_in hfit_wb3n hdisj_sc)
      with y ⟨hyreg, hysc, hyfr⟩
    · refine ⟨by dsimp only [m₀]; omega, by regs_frame,
        by rw [hyfr _ (by wram_omega), hu2fr _ (by wram_omega)]; wram_simp,
        ⟨fun j hj => by
            rw [hyfr _ (by wram_omega), hu2fr _ (by wram_omega)]
            wram_simp [show outBase + spaceBound keys.length + j ≠ outBase + 2 by wram_omega,
              hcnt j hj],
          fun j hj => by rw [hyfr _ (by wram_omega)]; exact hu2st j hj, hysc⟩,
        fun a ha2 ha => by
          rw [hyfr a (by wram_omega), hu2fr a (by wram_omega)]
          wram_simp [ha2, huI.hframe a (by wram_omega)]⟩
    · intro i hi
      rw [hu2fr _ (by wram_omega)]
      wram_simp [show inBase + i ≠ outBase + 2 by wram_omega]
      exact (huI.hframe (inBase + i) (by wram_omega)).trans (hkeys i hi)
  · intro j hj
    wram_simp [show wb + j ≠ outBase + 2 by wram_omega]
    exact hcnt j hj

/-- Phase-1 `ExecCodeDist` certificate (`≤ 224 * n + 94` expected instructions). -/
private theorem topLevelPhaseCode_execCodeDist {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    (hdisj : inBase + keys.length ≤ outBase ∨ outBase + buildSpace keys.length ≤ inBase)
    {mem₀ : ℕ → ℕ} (hkeys : ∀ i (hi : i < keys.length), mem₀ (inBase + i) = keys[i].val)
    {x : Data rBuild} (hx : TopInv keys inBase outBase mem₀ x) :
    let m₀ := 2 ^ topBits w₀ keys.length
    let wb := outBase + spaceBound keys.length
    ∃ μ, ExecCodeDist w topLevelPhaseCode x μ (224 * keys.length + 94 : ℕ) ∧
      ∀ y ∈ μ.support,
        BaseRegs w₀ keys.length inBase outBase y ∧
        ∃ seed : Fin (2 ^ (w₀ - 1)),
          y.mem (outBase + 2) = seed.val ∧
          GoodTopSeed keys seed ∧
          Phase1Mem keys seed outBase y.mem ∧
          (∀ a, a ≠ outBase + 2 → (a < wb ∨ wb + 3 * m₀ + keys.length ≤ a) → y.mem a = mem₀ a) := by
  classical
  intro m₀ wb
  let I : Data rBuild → Prop := TopInv keys inBase outBase mem₀
  let Q : Data rBuild → Prop := fun y => I y ∧ ∃ seed : Fin (2 ^ (w₀ - 1)),
    y.regs bSeed = seed.val ∧
    (∀ j < m₀, y.mem (wb + j) = (topBucketList keys seed j).length) ∧ GoodTopSeed keys seed
  choose! μ_body h_dist h_supp h_half using fun z (hz : I z) =>
    topTrialCode_execCodeDist hw₀ hw hnd hfit_in hfit_out hdisj hkeys hz
  have hinit : ExecCodeDist w (ram_exact[bOk ← #0] : Code .exact rBuild) x
      (PMF.pure (x.set bOk 0)) 1 :=
    (ExecCodeDist.of_exec (Exec.const (fits_zero w))).mono (by simp)
  have hx0_inv : I (x.set bOk 0) :=
    ⟨by regs_frame, by regs_frame, hx.hframe⟩
  have hinv_step : ∀ z, I z → (Cond.eq bOk bZero).Holds z →
      ∀ y ∈ (μ_body z).support, PMF.LoopStateInv (Cond.eq bOk bZero).Holds I Q y :=
    fun z hz _ y hy => by
    obtain ⟨hyI, hybit, seed, hsd, hcnt, hok⟩ := h_supp z hz y hy
    rcases hybit with h0' | h1'
    · exact Or.inl ⟨by simp [Cond.Holds, hyI.base.h0, h0'], hyI⟩
    · exact Or.inr ⟨by simp [Cond.Holds, hyI.base.h0, h1'], hyI, seed, hsd, hcnt, hok.mp h1'⟩
  have hloop := ExecCodeDist.loop_geometric I Q (p_exit := 2⁻¹) (by norm_num) (by norm_num)
    (μ_body := μ_body) (T_body := fun _ => ((82 * keys.length + 32 : ℕ) : ℝ≥0∞))
    (B_body := ((82 * keys.length + 32 : ℕ) : ℝ≥0∞))
    (fun z hz _ => h_dist z hz) (fun _ _ _ => le_rfl) hinv_step (fun z hz _ => h_half z hz)
    (Or.inl ⟨by wram_simp [Cond.Holds, hx.base.h0], hx0_inv⟩)
  let μ_exit := PMF.loopExit (Cond.eq bOk bZero).Holds μ_body (x.set bOk 0)
  have hq : ∀ u ∈ μ_exit.support, Q u := fun u hu =>
    (PMF.mem_support_loopExit (by norm_num) hinv_step (fun z hz _ => h_half z hz)
      (Or.inl ⟨by wram_simp [Cond.Holds, hx.base.h0], hx0_inv⟩) hu).1.2
  choose! seed hsd hcnt hsq using fun u (hu : u ∈ μ_exit.support) => (hq u hu).2
  choose! g hg_exec hg_base hg_2 hg_p1 hg_fr using fun u (hu : u ∈ μ_exit.support) =>
    topLevelPhase_post hw₀ hw hfit_in hfit_out hdisj hkeys (hq u hu).1 (hsd u hu) (hcnt u hu)
  have hrest := ExecCodeDist.seq_const hloop
    (μ₂ := fun u => PMF.pure (g u)) (T₂ := fun _ => ((60 * keys.length + 23 : ℕ) : ℝ≥0∞))
    (B₂ := ((60 * keys.length + 23 : ℕ) : ℝ≥0∞))
    (fun u hu => ExecCodeDist.of_execWithin (hg_exec u hu)) (fun _ _ => le_rfl)
  refine ⟨μ_exit.bind (fun u => PMF.pure (g u)),
    (hinit.seq_pure hrest).mono (by rw [div_inv_two_eq_two_mul]; push_cast; ring_nf; exact le_rfl),
    fun y hy => by
      supp_cases hy with ⟨u, hu, rfl⟩
      exact ⟨hg_base u hu, seed u, hg_2 u hu, hsq u hu, hg_p1 u hu, hg_fr u hu⟩⟩

/-! ### Stage 2: Per-bucket secondary Las Vegas construction (`buildBucketsCode`) -/

/-- Single randomized secondary trial for bucket `j`: samples `bSeed < 2 ^ (w₀ - 1)` and runs
`secTryInsertCode`. -/
private def secTrialCode : Code .exact rBuild :=
  .seq (ram_exact[bSeed ← rand bSeedMax]) secTryInsertCode

/-- Process one bucket `j`: writes `[0, 0, 0]` if empty, otherwise computes `M_j = secBits w₀ b_j`
and `w_j = 2 ^ M_j`, retries `secTrialCode` until collision-free, writes `[relOff, M_j, secSeed_j]`
to bucket header `j`, and advances `bRelOff += w_j`. -/
private def buildOneBucketCode : Code .exact rBuild :=
  .seq (ram_exact[bAddr ← bWork + bJ; bTarget ← *bAddr])
    (.branch (.eq bTarget bZero)
      (ram_exact[
        bTmp ← bJ + bJ; bTmp ← bTmp + bJ; bAddr ← bBase + bThree; bAddr ← bAddr + bTmp;
        *bAddr ← bZero; bAddr ← bAddr + bOne; *bAddr ← bZero;
        bAddr ← bAddr + bOne; *bAddr ← bZero])
      (.seq
        (.seq (ram_exact[
          bAddr ← bWork + bM0; bAddr ← bAddr + bJ; bStart ← *bAddr;
          bAddr ← bWork + bM0; bAddr ← bAddr + bM0; bAddr ← bAddr + bM0;
          bStart ← bAddr + bStart;
          bTmp ← bTarget - bOne; bTmp ← bTarget * bTmp; bTmp ← bTmp + bTmp])
          (.seq clog2CapCode (ram_exact[bShift ← bW0 - bSecBits; bOk ← #0])))
        (.seq (ram_exact[while bOk = bZero do [ ⟪secTrialCode⟫ ]])
          (ram_exact[
            bTmp ← bJ + bJ; bTmp ← bTmp + bJ; bAddr ← bBase + bThree;
            bAddr ← bAddr + bTmp;
            *bAddr ← bRelOff; bAddr ← bAddr + bOne; *bAddr ← bSecBits;
            bAddr ← bAddr + bOne; *bAddr ← bSeed; bRelOff ← bRelOff + bWidth]))))

/-- Phase 2: iterate `j = 0 .. m₀ - 1`, constructing every bucket header and secondary slot block.
-/
private def buildBucketsCode : Code .exact rBuild :=
  .seq (ram_exact[
    bRelOff ← bM0 + bM0; bRelOff ← bRelOff + bM0; bRelOff ← bRelOff + bThree; bJ ← #0])
    (.loop (.lt bJ bM0) (.seq buildOneBucketCode (ram_exact[bJ ← bJ + bOne])))

private theorem secTrialCode_execCodeDist {w w₀ outBase relOff sliceBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) {L : List (Fin (2 ^ w₀))} (hnd : L.Nodup) (hne : L.length ≠ 0)
    (hfit_blk : Fits w (outBase + relOff + 2 ^ secBits w₀ L.length))
    (hfit_slice : Fits w (sliceBase + L.length))
    (hdisj : sliceBase + L.length ≤ outBase + relOff ∨
      outBase + relOff + 2 ^ secBits w₀ L.length ≤ sliceBase)
    {mem₀ : ℕ → ℕ} (hslice : ∀ k (hk : k < L.length), mem₀ (sliceBase + k) = L[k].val)
    {z : Data rBuild} (hsec : SecRegs w₀ outBase relOff sliceBase L.length z)
    (hfr0 : ∀ a, a < outBase + relOff ∨ outBase + relOff + 2 ^ secBits w₀ L.length ≤ a →
      z.mem a = mem₀ a) :
    let M := secBits w₀ L.length
    ∃ μ, ExecCodeDist w secTrialCode z μ (21 * 2 ^ M + 10 : ℕ) ∧
      (∀ y ∈ μ.support,
        (∀ r, r ≠ bKey → r ≠ bTmp → r ≠ bI → r ≠ bAddr → r ≠ bOk → r ≠ bSeed →
          y.regs r = z.regs r) ∧
        (y.regs bOk = 0 ∨ y.regs bOk = 1) ∧
        (∀ a, a < outBase + relOff ∨ outBase + relOff + 2 ^ M ≤ a → y.mem a = mem₀ a) ∧
        ∃ seed : Fin (2 ^ (w₀ - 1)), y.regs bSeed = seed.val ∧
          (y.regs bOk = 1 →
            Set.InjOn (multiplyShift w₀ M seed) (L.toFinset : Set (Fin (2 ^ w₀))) ∧
            SecSlotsAt M seed L outBase relOff y.mem)) ∧
      (2⁻¹ : ℝ≥0∞) ≤ μ.toOuterMeasure {y | ¬(Cond.eq bOk bZero).Holds y} := by
  classical
  intro M
  let e : Fin (2 ^ (w₀ - 1) - 1 + 1) ≃ Fin (2 ^ (w₀ - 1)) :=
    finCongr (Nat.sub_add_cancel Nat.one_le_two_pow)
  have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnd
  have hL_le : L.length ≤ 2 ^ M := by
    simpa only [hcard] using card_le_two_pow_secBits (B := L.toFinset) (by omega)
  have hdet : ∀ k : Fin (2 ^ (w₀ - 1) - 1 + 1),
      ∃ y, ExecWithin w secTryInsertCode (z.set bSeed k.val) y (21 * 2 ^ M + 9) ∧
        (∀ r, r ≠ bKey → r ≠ bTmp → r ≠ bI → r ≠ bAddr → r ≠ bOk → r ≠ bSeed →
          y.regs r = z.regs r) ∧
        (y.regs bOk = 0 ∨ y.regs bOk = 1) ∧ y.regs bSeed = (e k).val ∧
        (y.regs bOk = 1 ↔ Set.InjOn (multiplyShift w₀ M (e k)) (L.toFinset : Set (Fin (2 ^ w₀)))) ∧
        (y.regs bOk = 1 → SecSlotsAt M (e k) L outBase relOff y.mem) ∧
        (∀ a, a < outBase + relOff ∨ outBase + relOff + 2 ^ M ≤ a → y.mem a = mem₀ a) := fun k => by
    obtain ⟨y, hy, hreg, hok, hbit, hsl, hfr⟩ := secTryInsertCode_execWithin
      (d := z.set bSeed k.val) hw₀ (secBits_le w₀ _) hw (e k) hnd hfit_blk hfit_slice hdisj
      (fun i hi => (hfr0 _ (by omega)).trans (hslice i hi))
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
      (by wram_simp [e]; rfl)
    refine ⟨y, hy.mono (by dsimp only [M] at hL_le ⊢; omega),
      fun r h1' h2' h3' h4' h5' h6' => (hreg r h1' h2' h3' h4' h5').trans
        (by simp [Data.set_regs, h6']),
      hbit, by regs_frame, hok, hsl, fun a ha => (hfr a ha).trans (hfr0 a ha)⟩
  choose f hf_exec hf_reg hf_bit hf_seed hf_ok hf_sl hf_fr using hdet
  refine ⟨(ProbComp.unifFin (2 ^ (w₀ - 1) - 1)).eval.map f,
    execCodeDist_rand_seed_seq hw₀ hw secTryInsertCode hsec.hsm f hf_exec,
    fun y hy => by
      supp_cases hy with ⟨k, rfl⟩
      exact ⟨hf_reg k, hf_bit k, hf_fr k, e k, hf_seed k,
        fun h1' => ⟨(hf_ok k).mp h1', hf_sl k h1'⟩⟩, ?_⟩
  have hbad := toOuterMeasure_bad_secSeed_le hw₀ L.toFinset
  rw [hcard] at hbad
  exact half_le_toOuterMeasure_map_of_bad_le_half hbad fun k hnotbad => by
    have hinj : Set.InjOn (multiplyShift w₀ M (e k)) (L.toFinset : Set (Fin (2 ^ w₀))) := by
      simpa [Set.mem_ofPred_eq, e] using hnotbad
    have h0' : (f k).regs bZero = 0 := by have := hf_reg k; regs_frame
    simp [Cond.Holds, h0', (hf_ok k).mpr hinj]

/-- Canonical table constructed from `topSeed` and a per-bucket seed assignment `secSeeds`. -/
private abbrev canonicalTable {w₀ : ℕ} (keys : List (Fin (2 ^ w₀)))
    (topSeed : Fin (2 ^ (w₀ - 1)))
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1))) : Table w₀ where
  topBits := topBits w₀ keys.length
  topBits_le := topBits_le w₀ keys.length
  topSeed := topSeed
  secBits k := secBits w₀ (topBucketList keys topSeed k.val).length
  secBits_le _ := secBits_le w₀ _
  secSeed := secSeeds

private theorem canonicalTable_bucket_card {w₀ : ℕ} {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (topSeed : Fin (2 ^ (w₀ - 1)))
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1)))
    (k : Fin (2 ^ topBits w₀ keys.length)) :
    ((canonicalTable keys topSeed secSeeds).bucket keys k).card =
      (topBucketList keys topSeed k.val).length := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1; ext x; simp [canonicalTable, Table.mem_bucket, Table.topHash, Fin.ext_iff]

private theorem canonicalTable_width_eq_of_ne {w₀ : ℕ} {keys : List (Fin (2 ^ w₀))}
    (hnd : keys.Nodup) (topSeed : Fin (2 ^ (w₀ - 1)))
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1)))
    (j : Fin (2 ^ topBits w₀ keys.length))
    (hne : (topBucketList keys topSeed j.val).length ≠ 0) :
    (canonicalTable keys topSeed secSeeds).width keys j =
      2 ^ secBits w₀ (topBucketList keys topSeed j.val).length := by
  unfold Table.width; rw [canonicalTable_bucket_card hnd, ite_eq_right hne]

private theorem canonicalTable_sum_width_le {w₀ : ℕ} {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    {topSeed : Fin (2 ^ (w₀ - 1))} (hsq : GoodTopSeed keys topSeed)
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1))) :
    ∑ k : Fin (2 ^ topBits w₀ keys.length), (canonicalTable keys topSeed secSeeds).width keys k ≤
      16 * keys.length := by
  have hle1 : ∑ k : Fin (2 ^ topBits w₀ keys.length),
      (canonicalTable keys topSeed secSeeds).width keys k ≤
      4 * ∑ k : Fin (2 ^ topBits w₀ keys.length),
        ((canonicalTable keys topSeed secSeeds).bucket keys k).card ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hc := canonicalTable_bucket_card hnd topSeed secSeeds k
    unfold Table.width; split_ifs with hk0
    · exact Nat.zero_le _
    · rw [hc] at hk0 ⊢; exact two_pow_secBits_le hk0
  have hsq_eq : ∑ k : Fin (2 ^ topBits w₀ keys.length),
      ((canonicalTable keys topSeed secSeeds).bucket keys k).card ^ 2 ≤ 4 * keys.length := by
    refine le_trans (le_of_eq ?_) hsq
    refine Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) (congrArg Finset.card ?_)
    ext x; rw [Table.mem_bucket]; simp [canonicalTable, Table.topHash, Fin.ext_iff]
  omega

/-- Per-bucket completed header and secondary slot predicate for `T` at `outBase`. -/
private abbrev BucketDone {w₀ : ℕ} (T : Table w₀) (keys : List (Fin (2 ^ w₀)))
    (outBase : ℕ) (mem : ℕ → ℕ) (k : Fin (2 ^ T.topBits)) : Prop :=
  Set.InjOn (T.secHash k) (T.bucket keys k) ∧
  mem (outBase + 3 + 3 * k.val) = T.wordAt keys (3 + 3 * k.val) ∧
  mem (outBase + 3 + 3 * k.val + 1) = T.wordAt keys (3 + 3 * k.val + 1) ∧
  mem (outBase + 3 + 3 * k.val + 2) = T.wordAt keys (3 + 3 * k.val + 2) ∧
  ∀ s < T.width keys k,
    mem (outBase + T.relOffset keys k + s) = T.wordAt keys (T.relOffset keys k + s)

/-- Phase-2 outer loop invariant at bucket index `j ≤ 2 ^ topBits w₀ n`. -/
private structure BucketInv {w₀ : ℕ} (keys : List (Fin (2 ^ w₀)))
    (topSeed : Fin (2 ^ (w₀ - 1))) (inBase outBase : ℕ) (mem₁ : ℕ → ℕ)
    (u : Data rBuild) : Prop where
  base : BaseRegs w₀ keys.length inBase outBase u
  hj_le : u.regs bJ ≤ 2 ^ topBits w₀ keys.length
  hglob : u.mem outBase = w₀ ∧ u.mem (outBase + 1) = topBits w₀ keys.length ∧
    u.mem (outBase + 2) = topSeed.val
  hframe : ∀ a, a < outBase ∨ outBase + spaceBound keys.length ≤ a → u.mem a = mem₁ a
  htable : ∃ secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1)),
    let M₀ := topBits w₀ keys.length
    let T := canonicalTable keys topSeed secSeeds
    u.regs bRelOff = headerSize M₀ +
      ∑ k : Fin (2 ^ M₀) with k.val < u.regs bJ, T.width keys k ∧
    (∀ k : Fin (2 ^ M₀), k.val < u.regs bJ → BucketDone T keys outBase u.mem k)

private theorem BucketInv.relOffset_add_width_le {w₀ inBase outBase : ℕ}
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) {topSeed : Fin (2 ^ (w₀ - 1))}
    (hsq : GoodTopSeed keys topSeed)
    {mem₁ : ℕ → ℕ} {u : Data rBuild} (hu : BucketInv keys topSeed inBase outBase mem₁ u)
    (hlt : u.regs bJ < 2 ^ topBits w₀ keys.length)
    (hne : (topBucketList keys topSeed (u.regs bJ)).length ≠ 0) :
    u.regs bRelOff + 2 ^ secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length ≤
      spaceBound keys.length := by
  let jFin : Fin (2 ^ topBits w₀ keys.length) := ⟨u.regs bJ, hlt⟩
  obtain ⟨secSeeds, hrel, _⟩ := hu.htable
  let T₀ := canonicalTable keys topSeed secSeeds
  have hrel_eq : u.regs bRelOff = T₀.relOffset keys jFin :=
    hrel.trans (relOffset_eq_headerSize_add_sum_lt T₀ keys jFin).symm
  have hwj_eq := canonicalTable_width_eq_of_ne hnd topSeed secSeeds jFin hne
  have hws_le : T₀.wordSize keys ≤ spaceBound keys.length := by
    have hsw : ∑ k : Fin (2 ^ T₀.topBits), T₀.width keys k ≤ 16 * keys.length :=
      canonicalTable_sum_width_le hnd hsq secSeeds
    have htop : 2 ^ T₀.topBits ≤ 4 * keys.length + 1 := two_pow_topBits_le w₀ keys.length
    unfold Table.wordSize; wram_omega
  rw [hrel_eq, ← hwj_eq]; exact (T₀.relOffset_add_width_le_wordSize keys jFin).trans hws_le

private theorem BucketInv.to_table {w₀ inBase outBase : ℕ}
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) {topSeed : Fin (2 ^ (w₀ - 1))}
    (hsq : GoodTopSeed keys topSeed)
    {mem₁ : ℕ → ℕ} {y : Data rBuild} (hy : BucketInv keys topSeed inBase outBase mem₁ y)
    (hyj : y.regs bJ = 2 ^ topBits w₀ keys.length) :
    ∃ T : Table w₀, T.Valid keys ∧ T.topBits = topBits w₀ keys.length ∧
      T.wordSize keys ≤ spaceBound keys.length ∧ T.StoredAt keys outBase y.mem := by
  obtain ⟨secSeeds, _, hprev⟩ := hy.htable
  let T := canonicalTable keys topSeed secSeeds
  have hvalid : T.Valid keys :=
    { topBuckets_le := two_pow_topBits_le w₀ keys.length
      sum_sq_le := by
        refine le_trans (le_of_eq ?_) hsq
        refine Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) (congrArg Finset.card ?_)
        ext z; rw [Table.mem_bucket]; simp [T, canonicalTable, Table.topHash, Fin.ext_iff]
      secWidth_le := fun k hk => by
        have hc := canonicalTable_bucket_card hnd topSeed secSeeds k
        dsimp only [T] at hk ⊢; rw [hc] at hk ⊢; exact two_pow_secBits_le hk
      secondaryInjective := fun k => (hprev k (by rw [hyj]; exact k.isLt)).1 }
  exact ⟨T, hvalid, rfl, T.wordSize_le_of_valid hvalid,
    storedAt_of_parts T keys hy.hglob.1 hy.hglob.2.1 hy.hglob.2.2
      (fun k => let h := hprev k (by rw [hyj]; exact k.isLt); ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩)
      (fun k s hs => (hprev k (by rw [hyj]; exact k.isLt)).2.2.2.2 s hs)⟩

private theorem buildOneBucket_empty_step {w w₀ inBase outBase : ℕ}
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) {topSeed : Fin (2 ^ (w₀ - 1))}
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    {mem₁ : ℕ → ℕ}
    (hcnt : ∀ j < 2 ^ topBits w₀ keys.length,
      mem₁ (outBase + spaceBound keys.length + j) = (topBucketList keys topSeed j).length)
    {u : Data rBuild} (hu : BucketInv keys topSeed inBase outBase mem₁ u)
    (hlt : u.regs bJ < 2 ^ topBits w₀ keys.length)
    (hempty : (topBucketList keys topSeed (u.regs bJ)).length = 0) :
    ∃ v, ExecWithin w (.seq buildOneBucketCode (ram_exact[bJ ← bJ + bOne])) u v 13 ∧
      v.regs bJ = u.regs bJ + 1 ∧ BucketInv keys topSeed inBase outBase mem₁ v := by
  let jFin : Fin (2 ^ topBits w₀ keys.length) := ⟨u.regs bJ, hlt⟩
  have hm0_le := two_pow_topBits_le w₀ keys.length
  have hmem_cnt : u.mem (outBase + spaceBound keys.length + u.regs bJ) = 0 := by
    rw [hu.hframe _ (by omega), hcnt _ hlt, hempty]
  have hfit_cnt : Fits w (outBase + spaceBound keys.length + u.regs bJ) := by wram_omega
  have hhdr_fit : Fits w (outBase + 3 + 3 * u.regs bJ + 2) := by wram_omega
  have hstep : ∃ v, ExecWithin w (.seq buildOneBucketCode (ram_exact[bJ ← bJ + bOne])) u v 13 ∧
      v.regs bJ = u.regs bJ + 1 ∧ v.regs bRelOff = u.regs bRelOff ∧
      BaseRegs w₀ keys.length inBase outBase v ∧
      v.mem = Function.update (Function.update (Function.update u.mem
        (outBase + 3 + 3 * u.regs bJ) 0) (outBase + 3 + 3 * u.regs bJ + 1) 0)
        (outBase + 3 + 3 * u.regs bJ + 2) 0 := by
    refine WP.exists_execWithin ?_
    wram_exec * [buildOneBucketCode, hmem_cnt,
      show u.regs bJ + u.regs bJ + u.regs bJ = 3 * u.regs bJ by omega,
      show outBase + 3 + 3 * u.regs bJ + 1 + 1 = outBase + 3 + 3 * u.regs bJ + 2 by omega]
    exact ⟨by wram_simp, by wram_simp, by regs_frame, rfl⟩
  obtain ⟨v, hv, hvj, hvrel, hvbase, hvm⟩ := hstep
  obtain ⟨secSeeds, hrel, hprev⟩ := hu.htable
  have hcard0 : ((canonicalTable keys topSeed secSeeds).bucket keys jFin).card = 0 := by
    rw [canonicalTable_bucket_card hnd]; exact hempty
  have hw0_j : (canonicalTable keys topSeed secSeeds).width keys jFin = 0 := by
    simp [Table.width, hcard0]
  have hup_out : ∀ a, a < outBase + 3 + 3 * u.regs bJ ∨ outBase + 3 + 3 * u.regs bJ + 2 < a →
      v.mem a = u.mem a := fun a ha => by update_simp [hvm]
  have hhdr_lt : 3 + 3 * u.regs bJ + 2 < headerSize (topBits w₀ keys.length) := by wram_omega
  have hsp : outBase + 3 + 3 * u.regs bJ + 2 < outBase + spaceBound keys.length := by wram_omega
  refine ⟨v, hv, hvj, ⟨hvbase, by omega,
    ⟨(hup_out _ (by omega)).trans hu.hglob.1, (hup_out _ (by omega)).trans hu.hglob.2.1,
      (hup_out _ (by omega)).trans hu.hglob.2.2⟩,
    fun a ha => (hup_out a (by omega)).trans (hu.hframe a ha),
    ⟨secSeeds, by rw [hvrel, hvj, sum_filter_lt_succ _ jFin, hw0_j, add_zero]; exact hrel,
      fun k hk => by
        rw [hvj] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hklt | hkeq
        · obtain ⟨hinj, hp0, hp1, hp2, hps⟩ := hprev k hklt
          have hrel_k : headerSize (topBits w₀ keys.length) ≤
              (canonicalTable keys topSeed secSeeds).relOffset keys k :=
            (canonicalTable keys topSeed secSeeds).headerSize_le_relOffset keys k
          exact ⟨hinj, (hup_out _ (by omega)).trans hp0, (hup_out _ (by omega)).trans hp1,
            (hup_out _ (by omega)).trans hp2, fun s hs => (hup_out _ (by omega)).trans (hps s hs)⟩
        · obtain rfl : k = jFin := Fin.ext hkeq
          refine ⟨fun x hx => absurd (Finset.card_pos.mpr ⟨x, hx⟩) (by omega), ?_, ?_, ?_,
            fun s hs => by rw [hw0_j] at hs; omega⟩ <;>
            simp only [Table.wordAt_bucket_relOffset, Table.wordAt_bucket_secBits,
              Table.wordAt_bucket_secSeed, ite_eq_left hcard0] <;>
            update_simp [hvm]⟩⟩⟩

private theorem wordAt_slot_congr_update_secSeed {w₀ : ℕ} (keys : List (Fin (2 ^ w₀)))
    (topSeed : Fin (2 ^ (w₀ - 1)))
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1)))
    (jFin : Fin (2 ^ topBits w₀ keys.length)) (sd : Fin (2 ^ (w₀ - 1)))
    {k : Fin (2 ^ topBits w₀ keys.length)} (hkne : k ≠ jFin) {s : ℕ}
    (hs : s < (canonicalTable keys topSeed secSeeds).width keys k) :
    (canonicalTable keys topSeed (Function.update secSeeds jFin sd)).wordAt keys
        ((canonicalTable keys topSeed secSeeds).relOffset keys k + s) =
      (canonicalTable keys topSeed secSeeds).wordAt keys
        ((canonicalTable keys topSeed secSeeds).relOffset keys k + s) := by
  let T₀ := canonicalTable keys topSeed secSeeds
  let T₁ := canonicalTable keys topSeed (Function.update secSeeds jFin sd)
  have hrel_k : headerSize T₀.topBits ≤ T₀.relOffset keys k := T₀.headerSize_le_relOffset keys k
  have hoff0 : headerSize T₀.topBits ≤ T₀.relOffset keys k + s :=
    hrel_k.trans (Nat.le_add_right _ _)
  have hoff1 : headerSize T₁.topBits ≤ T₀.relOffset keys k + s := hoff0
  change T₁.wordAt keys (T₀.relOffset keys k + s) = T₀.wordAt keys (T₀.relOffset keys k + s)
  rw [T₁.wordAt_of_headerSize_le hoff1, T₀.wordAt_of_headerSize_le hoff0]
  congr 1; refine List.find?_congr rfl fun x hx => ?_
  by_cases hxk : T₀.topHash x = k
  · have hsec_eq : Function.update secSeeds jFin sd k = secSeeds k :=
      Function.update_of_ne hkne sd secSeeds
    have hslot : T₁.relSlot keys x = T₀.relSlot keys x := by
      have hxk1 : T₁.topHash x = k := hxk
      simp only [Table.relSlot, hxk, hxk1, Table.secHash]
      exact congrArg₂ (· + ·) rfl (by dsimp only [T₁, T₀, canonicalTable]; rw [hsec_eq])
    simp only [hslot]
  · have hne0 := relSlot_ne_of_topHash_ne T₀ hx hs hxk
    have hne1 : T₁.relSlot keys x ≠ T₀.relOffset keys k + s :=
      relSlot_ne_of_topHash_ne T₁ hx (show s < T₁.width keys k from hs)
        (show T₁.topHash x ≠ k from hxk)
    simp [hne0, hne1]

private theorem bucket_prev_preserved_of_update {w₀ outBase : ℕ}
    (keys : List (Fin (2 ^ w₀))) (topSeed : Fin (2 ^ (w₀ - 1)))
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1)))
    (jFin : Fin (2 ^ topBits w₀ keys.length)) (sd : Fin (2 ^ (w₀ - 1)))
    {mem_u mem_v : ℕ → ℕ}
    (hpres : ∀ a, a < outBase + (canonicalTable keys topSeed secSeeds).relOffset keys jFin →
      (a < outBase + 3 + 3 * jFin.val ∨ outBase + 3 + 3 * jFin.val + 2 < a) →
      mem_v a = mem_u a)
    {k : Fin (2 ^ topBits w₀ keys.length)} (hklt : k.val < jFin.val)
    (hp : BucketDone (canonicalTable keys topSeed secSeeds) keys outBase mem_u k) :
    BucketDone (canonicalTable keys topSeed (Function.update secSeeds jFin sd)) keys outBase
      mem_v k := by
  let T₀ := canonicalTable keys topSeed secSeeds
  let T₁ := canonicalTable keys topSeed (Function.update secSeeds jFin sd)
  have hkne : k ≠ jFin := fun h => by subst h; omega
  have hsec_eq : Function.update secSeeds jFin sd k = secSeeds k :=
    Function.update_of_ne hkne sd secSeeds
  obtain ⟨hp_inj, hp0, hp1, hp2, hps⟩ := hp
  have hblk_lt : T₀.relOffset keys k + T₀.width keys k ≤ T₀.relOffset keys jFin :=
    T₀.relOffset_add_width_le (keys := keys) (Fin.lt_def.mpr hklt)
  have hrel_j : headerSize (topBits w₀ keys.length) ≤ T₀.relOffset keys jFin :=
    T₀.headerSize_le_relOffset keys jFin
  have hrel_k : headerSize (topBits w₀ keys.length) ≤ T₀.relOffset keys k :=
    T₀.headerSize_le_relOffset keys k
  have hhdr_k : 3 + 3 * k.val + 2 < headerSize (topBits w₀ keys.length) := by
    have := k.isLt; wram_omega
  have hhdr_j : 3 + 3 * jFin.val + 2 < headerSize (topBits w₀ keys.length) := by
    have := jFin.isLt; wram_omega
  exact ⟨fun x hx y hy hxy => hp_inj hx hy (Fin.ext (by
      have hval := congrArg Fin.val hxy
      dsimp only [Table.secHash, T₁, T₀, canonicalTable] at hval ⊢; rwa [hsec_eq] at hval)),
    by rw [hpres _ (by change _ < outBase + T₀.relOffset keys jFin; omega) (by omega), hp0]
       exact (T₀.wordAt_bucket_relOffset (keys := keys) k).trans
         (T₁.wordAt_bucket_relOffset (keys := keys) k).symm,
    by rw [hpres _ (by change _ < outBase + T₀.relOffset keys jFin; omega) (by omega), hp1]
       exact (T₀.wordAt_bucket_secBits (keys := keys) k).trans
         (T₁.wordAt_bucket_secBits (keys := keys) k).symm,
    by rw [hpres _ (by change _ < outBase + T₀.relOffset keys jFin; omega) (by omega), hp2,
         T₀.wordAt_bucket_secSeed (keys := keys) k, T₁.wordAt_bucket_secSeed (keys := keys) k]
       dsimp only [T₁, T₀, canonicalTable]; rw [hsec_eq]; rfl,
    fun s hs => by
      have hs0 : s < T₀.width keys k := hs
      rw [show T₁.relOffset keys k = T₀.relOffset keys k from rfl,
        hpres _ (by change _ < outBase + T₀.relOffset keys jFin; omega) (by omega), hps s hs0,
        wordAt_slot_congr_update_secSeed keys topSeed secSeeds jFin sd hkne hs0]⟩

private theorem bucket_curr_established_of_update {w₀ outBase : ℕ}
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) (topSeed : Fin (2 ^ (w₀ - 1)))
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1)))
    (jFin : Fin (2 ^ topBits w₀ keys.length)) (sd : Fin (2 ^ (w₀ - 1)))
    (hne : (topBucketList keys topSeed jFin.val).length ≠ 0)
    {mem_z mem_v : ℕ → ℕ}
    (hvm : mem_v = Function.update (Function.update (Function.update mem_z
      (outBase + 3 + 3 * jFin.val) ((canonicalTable keys topSeed secSeeds).relOffset keys jFin))
      (outBase + 3 + 3 * jFin.val + 1) (secBits w₀ (topBucketList keys topSeed jFin.val).length))
      (outBase + 3 + 3 * jFin.val + 2) sd.val)
    (hinj : Set.InjOn
      (multiplyShift w₀ (secBits w₀ (topBucketList keys topSeed jFin.val).length) sd)
      ((topBucketList keys topSeed jFin.val).toFinset : Set (Fin (2 ^ w₀))))
    (hsl : SecSlotsAt (secBits w₀ (topBucketList keys topSeed jFin.val).length) sd
      (topBucketList keys topSeed jFin.val) outBase
      ((canonicalTable keys topSeed secSeeds).relOffset keys jFin) mem_z) :
    BucketDone (canonicalTable keys topSeed (Function.update secSeeds jFin sd)) keys outBase
      mem_v jFin := by
  let T₀ := canonicalTable keys topSeed secSeeds
  let T₁ := canonicalTable keys topSeed (Function.update secSeeds jFin sd)
  have hcard_ne : (T₁.bucket keys jFin).card ≠ 0 := by
    dsimp only [T₁]; rw [canonicalTable_bucket_card hnd]; exact hne
  have hsec_sd : Function.update secSeeds jFin sd jFin = sd :=
    Function.update_self jFin sd secSeeds
  have hrel_j : headerSize (topBits w₀ keys.length) ≤ T₀.relOffset keys jFin :=
    T₀.headerSize_le_relOffset keys jFin
  have hhdr_lt : 3 + 3 * jFin.val + 2 < headerSize (topBits w₀ keys.length) := by
    have := jFin.isLt; wram_omega
  have hbuck_eq : (T₁.bucket keys jFin : Set (Fin (2 ^ w₀))) =
      ((topBucketList keys topSeed jFin.val).toFinset : Set (Fin (2 ^ w₀))) := by
    ext x; simp [T₁, canonicalTable, Table.mem_bucket, Table.topHash, Fin.ext_iff]
  exact ⟨fun x hx y hy hxy => hinj (hbuck_eq ▸ hx) (hbuck_eq ▸ hy) (by
      have hval := congrArg Fin.val hxy
      dsimp only [Table.secHash, T₁, canonicalTable] at hval; rwa [hsec_sd] at hval),
    by
      rw [T₁.wordAt_bucket_relOffset (keys := keys) jFin, ite_eq_right hcard_ne]
      update_simp [hvm],
    by
      rw [T₁.wordAt_bucket_secBits (keys := keys) jFin, ite_eq_right hcard_ne]
      update_simp [hvm],
    by rw [hvm, Function.update_self, T₁.wordAt_bucket_secSeed (keys := keys) jFin,
        ite_eq_right hcard_ne]; exact congrArg Fin.val hsec_sd.symm,
    fun s hs => by
      have hs' : s < 2 ^ secBits w₀ (topBucketList keys topSeed jFin.val).length := by
        rwa [canonicalTable_width_eq_of_ne hnd topSeed _ jFin hne] at hs
      have hrel1 : T₁.relOffset keys jFin = T₀.relOffset keys jFin := rfl
      update_simp [hvm]
      exact slot_eq_wordAt_of_secTryInsert T₁ jFin hs
        (by simpa [T₁, canonicalTable, hsec_sd, hrel1] using (hsl s hs').1)
        (by simpa [T₁, canonicalTable, hsec_sd, hrel1] using (hsl s hs').2)⟩

private theorem bucketInv_update_nonempty {w₀ inBase outBase : ℕ}
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) {topSeed : Fin (2 ^ (w₀ - 1))}
    {mem₁ : ℕ → ℕ} {u z v : Data rBuild}
    (hu : BucketInv keys topSeed inBase outBase mem₁ u)
    (hlt : u.regs bJ < 2 ^ topBits w₀ keys.length)
    (hne : (topBucketList keys topSeed (u.regs bJ)).length ≠ 0)
    (hrel_bound : u.regs bRelOff + 2 ^ secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length ≤
      spaceBound keys.length)
    (hvbase : BaseRegs w₀ keys.length inBase outBase v)
    (hvj : v.regs bJ = u.regs bJ + 1)
    (hvrel : v.regs bRelOff =
      u.regs bRelOff + 2 ^ secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length)
    (hzf : ∀ a, a < outBase + u.regs bRelOff ∨ outBase + u.regs bRelOff +
      2 ^ secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length ≤ a → z.mem a = u.mem a)
    {sd : Fin (2 ^ (w₀ - 1))}
    (hvm : v.mem = Function.update (Function.update (Function.update z.mem
      (outBase + 3 + 3 * u.regs bJ) (u.regs bRelOff))
      (outBase + 3 + 3 * u.regs bJ + 1)
        (secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length))
      (outBase + 3 + 3 * u.regs bJ + 2) sd.val)
    (hinj : Set.InjOn
      (multiplyShift w₀ (secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length) sd)
      ((topBucketList keys topSeed (u.regs bJ)).toFinset : Set (Fin (2 ^ w₀))))
    (hsl : SecSlotsAt (secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length) sd
      (topBucketList keys topSeed (u.regs bJ)) outBase (u.regs bRelOff) z.mem) :
    BucketInv keys topSeed inBase outBase mem₁ v := by
  let jFin : Fin (2 ^ topBits w₀ keys.length) := ⟨u.regs bJ, hlt⟩
  have hm0_le := two_pow_topBits_le w₀ keys.length
  obtain ⟨secSeeds, hrel, hprev⟩ := hu.htable
  let T₀ := canonicalTable keys topSeed secSeeds
  have hrel_eq : u.regs bRelOff = T₀.relOffset keys jFin :=
    hrel.trans (relOffset_eq_headerSize_add_sum_lt T₀ keys jFin).symm
  have hhdr_lt_rel : outBase + 3 + 3 * u.regs bJ + 2 < outBase + u.regs bRelOff := by
    have h1' : headerSize (topBits w₀ keys.length) ≤ u.regs bRelOff :=
      hrel_eq ▸ T₀.headerSize_le_relOffset keys jFin
    wram_omega
  have hup_out : ∀ a, a < outBase + 3 + 3 * u.regs bJ ∨ outBase + 3 + 3 * u.regs bJ + 2 < a →
      v.mem a = z.mem a := fun a ha => by update_simp [hvm]
  have hsp : outBase + 3 + 3 * u.regs bJ + 2 < outBase + spaceBound keys.length := by wram_omega
  exact ⟨hvbase, by omega,
    ⟨(hup_out _ (by omega)).trans ((hzf _ (by omega)).trans hu.hglob.1),
     (hup_out _ (by omega)).trans ((hzf _ (by omega)).trans hu.hglob.2.1),
     (hup_out _ (by omega)).trans ((hzf _ (by omega)).trans hu.hglob.2.2)⟩,
    fun a ha => (hup_out a (by omega)).trans ((hzf a (by omega)).trans (hu.hframe a ha)),
    ⟨Function.update secSeeds jFin sd, by
        rw [hvrel, hvj, sum_filter_lt_succ _ jFin, hrel, add_assoc,
          canonicalTable_width_eq_of_ne hnd topSeed _ jFin hne]; rfl,
      fun k hk => by
        rw [hvj] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hklt | hkeq
        · exact bucket_prev_preserved_of_update keys topSeed secSeeds jFin sd
            (fun a ha1 ha2 => (hup_out a ha2).trans (hzf a (Or.inl (hrel_eq ▸ ha1))))
            hklt (hprev k hklt)
        · obtain rfl : k = jFin := Fin.ext hkeq
          exact bucket_curr_established_of_update hnd topSeed secSeeds jFin sd hne (mem_z := z.mem)
            (by simpa [jFin, T₀, ← hrel_eq] using hvm) hinj
            (by simpa [jFin, T₀, ← hrel_eq] using hsl)⟩⟩

/-- Inner randomized loop for one nonempty bucket: retries `secTrialCode` until collision-free
in expected `≤ 42 * 2 ^ M + 26` instructions. -/
private theorem secBucketLoop_execCodeDist {w w₀ outBase relOff sliceBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) {L : List (Fin (2 ^ w₀))} (hnd : L.Nodup) (hne : L.length ≠ 0)
    (hfit_blk : Fits w (outBase + relOff + 2 ^ secBits w₀ L.length))
    (hfit_slice : Fits w (sliceBase + L.length))
    (hdisj : sliceBase + L.length ≤ outBase + relOff ∨
      outBase + relOff + 2 ^ secBits w₀ L.length ≤ sliceBase)
    {mem₀ : ℕ → ℕ} (hslice : ∀ k (hk : k < L.length), mem₀ (sliceBase + k) = L[k].val)
    {u₃ : Data rBuild} (hsec : SecRegs w₀ outBase relOff sliceBase L.length u₃)
    (hok0 : u₃.regs bOk = 0)
    (hfr0 : ∀ a, a < outBase + relOff ∨ outBase + relOff + 2 ^ secBits w₀ L.length ≤ a →
      u₃.mem a = mem₀ a) :
    let M := secBits w₀ L.length
    ∃ μ, ExecCodeDist w (ram_exact[while bOk = bZero do [ ⟪secTrialCode⟫ ]]) u₃ μ
        (42 * 2 ^ M + 26 : ℕ) ∧
      ∀ z ∈ μ.support,
        (∀ r, r ≠ bKey → r ≠ bTmp → r ≠ bI → r ≠ bAddr → r ≠ bOk → r ≠ bSeed →
          z.regs r = u₃.regs r) ∧
        (∀ a, a < outBase + relOff ∨ outBase + relOff + 2 ^ M ≤ a → z.mem a = mem₀ a) ∧
        ∃ sd : Fin (2 ^ (w₀ - 1)), z.regs bSeed = sd.val ∧
          Set.InjOn (multiplyShift w₀ M sd) (L.toFinset : Set (Fin (2 ^ w₀))) ∧
          SecSlotsAt M sd L outBase relOff z.mem := by
  classical
  intro M
  let Is (z : Data rBuild) : Prop :=
    (∀ r, r ≠ bKey → r ≠ bTmp → r ≠ bI → r ≠ bAddr → r ≠ bOk → r ≠ bSeed →
      z.regs r = u₃.regs r) ∧
    (∀ a, a < outBase + relOff ∨ outBase + relOff + 2 ^ M ≤ a → z.mem a = mem₀ a)
  let Qs (z : Data rBuild) : Prop :=
    Is z ∧ ∃ sd : Fin (2 ^ (w₀ - 1)), z.regs bSeed = sd.val ∧
      Set.InjOn (multiplyShift w₀ M sd) (L.toFinset : Set (Fin (2 ^ w₀))) ∧
      SecSlotsAt M sd L outBase relOff z.mem
  have htrial : ∀ z, Is z → ∃ μ, ExecCodeDist w secTrialCode z μ (21 * 2 ^ M + 10 : ℕ) ∧
      (∀ y ∈ μ.support, PMF.LoopStateInv (Cond.eq bOk bZero).Holds Is Qs y) ∧
      (2⁻¹ : ℝ≥0∞) ≤ μ.toOuterMeasure {y | ¬(Cond.eq bOk bZero).Holds y} := fun z ⟨hzreg, hzf⟩ => by
    obtain ⟨μ, hdist, hsupp, hhalf⟩ := secTrialCode_execCodeDist hw₀ hw hnd hne hfit_blk hfit_slice
      hdisj hslice (by regs_frame) hzf
    refine ⟨μ, hdist, fun y hy => ?_, hhalf⟩
    obtain ⟨hyreg, hyb, hyf, sd, hsd, hyok⟩ := hsupp y hy
    have hyreg' : ∀ r, r ≠ bKey → r ≠ bTmp → r ≠ bI → r ≠ bAddr → r ≠ bOk → r ≠ bSeed →
        y.regs r = u₃.regs r := fun r h1' h2' h3' h4' h5' h6' =>
      (hyreg r h1' h2' h3' h4' h5' h6').trans (hzreg r h1' h2' h3' h4' h5' h6')
    have hy0 : y.regs bZero = 0 := by regs_frame
    rcases hyb with h0' | h1'
    · exact Or.inl ⟨by simp [Cond.Holds, hy0, h0'], hyreg', hyf⟩
    · obtain ⟨hinj, hsl⟩ := hyok h1'
      exact Or.inr ⟨by simp [Cond.Holds, hy0, h1'], ⟨hyreg', hyf⟩, sd, hsd, hinj, hsl⟩
  choose! μ_s h_sd h_si h_sh using htrial
  have hstart_inv : PMF.LoopStateInv (Cond.eq bOk bZero).Holds Is Qs u₃ :=
    Or.inl ⟨by simp [Cond.Holds, hsec.h0, hok0], fun _ _ _ _ _ _ _ => rfl, hfr0⟩
  have hloop := ExecCodeDist.loop_geometric Is Qs (p_exit := 2⁻¹) (by norm_num) (by norm_num)
    (μ_body := μ_s) (T_body := fun _ => ((21 * 2 ^ M + 10 : ℕ) : ℝ≥0∞))
    (B_body := ((21 * 2 ^ M + 10 : ℕ) : ℝ≥0∞))
    (fun z hz _ => h_sd z hz) (fun _ _ _ => le_rfl) (fun z hz _ => h_si z hz)
    (fun z hz _ => h_sh z hz) hstart_inv
  refine ⟨PMF.loopExit (Cond.eq bOk bZero).Holds μ_s u₃,
    hloop.mono (by rw [div_inv_two_eq_two_mul]; push_cast; ring_nf; exact le_rfl), fun z hz => ?_⟩
  obtain ⟨⟨_, ⟨hzreg, hzf⟩, sd, hsd, hinj, hsl⟩, _⟩ :=
    PMF.mem_support_loopExit (by norm_num) (fun w hw _ => h_si w hw)
      (fun w hw _ => h_sh w hw) hstart_inv hz
  exact ⟨hzreg, hzf, sd, hsd, hinj, hsl⟩

private theorem bucket_mul_pred_le_of_sum_sq_le {w₀ : ℕ} {keys : List (Fin (2 ^ w₀))}
    (hnd : keys.Nodup) {topSeed : Fin (2 ^ (w₀ - 1))} (hsq : GoodTopSeed keys topSeed)
    {j : ℕ} (hlt : j < 2 ^ topBits w₀ keys.length) :
    let bj := (topBucketList keys topSeed j).length
    bj * (bj - 1) ≤ 4 * keys.length := by
  intro bj
  let jFin : Fin (2 ^ topBits w₀ keys.length) := ⟨j, hlt⟩
  have hcard_eq : (keys.toFinset.filter fun k =>
      multiplyShift w₀ (topBits w₀ keys.length) topSeed k = jFin.val).card = bj := by
    dsimp only [bj, jFin]; rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1; ext x; simp
  have hbj_sq : bj ^ 2 ≤ 4 * keys.length := hcard_eq ▸
    (Finset.single_le_sum (f := fun j : Fin (2 ^ topBits w₀ keys.length) =>
      (keys.toFinset.filter fun k =>
        multiplyShift w₀ (topBits w₀ keys.length) topSeed k = j.val).card ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ jFin)).trans hsq
  exact (by rw [sq]; exact Nat.mul_le_mul_left bj (Nat.sub_le _ _) : bj * (bj - 1) ≤ bj ^ 2).trans
    hbj_sq

private theorem buildOneBucket_nonempty_prep {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    {topSeed : Fin (2 ^ (w₀ - 1))} (hsq : GoodTopSeed keys topSeed)
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    {mem₁ : ℕ → ℕ}
    (hst : ∀ j < 2 ^ topBits w₀ keys.length,
      mem₁ (outBase + spaceBound keys.length + 2 ^ topBits w₀ keys.length + j) =
        topBucketStart keys topSeed j)
    {u u₀ : Data rBuild} (hu : BucketInv keys topSeed inBase outBase mem₁ u)
    (hlt : u.regs bJ < 2 ^ topBits w₀ keys.length)
    (hne : (topBucketList keys topSeed (u.regs bJ)).length ≠ 0)
    (hu0_exec : ExecWithin w (ram_exact[bAddr ← bWork + bJ; bTarget ← *bAddr]) u u₀ 2)
    (hu0t : u₀.regs bTarget = (topBucketList keys topSeed (u.regs bJ)).length) :
    let m₀ := 2 ^ topBits w₀ keys.length
    let wb := outBase + spaceBound keys.length
    let bj := (topBucketList keys topSeed (u.regs bJ)).length
    let stj := topBucketStart keys topSeed (u.regs bJ)
    ∃ u₃, ExecWithin w
        (.seq (ram_exact[
          bAddr ← bWork + bM0; bAddr ← bAddr + bJ; bStart ← *bAddr;
          bAddr ← bWork + bM0; bAddr ← bAddr + bM0; bAddr ← bAddr + bM0;
          bStart ← bAddr + bStart;
          bTmp ← bTarget - bOne; bTmp ← bTarget * bTmp; bTmp ← bTmp + bTmp])
          (.seq clog2CapCode (ram_exact[bShift ← bW0 - bSecBits; bOk ← #0]))) u₀ u₃
        (8 * 2 ^ secBits w₀ bj + 25) ∧
      BaseRegs w₀ keys.length inBase outBase u₃ ∧ u₃.regs bJ = u.regs bJ ∧
      SecRegs w₀ outBase (u.regs bRelOff) (wb + 3 * m₀ + stj) bj u₃ ∧
      u₃.regs bSecBits = secBits w₀ bj ∧ u₃.regs bOk = 0 ∧ u₃.mem = u.mem := by
  intro m₀ wb bj stj
  have hm0_le := two_pow_topBits_le w₀ keys.length
  have hbj_mul : bj * (bj - 1) ≤ 4 * keys.length := bucket_mul_pred_le_of_sum_sq_le hnd hsq hlt
  have hstj_le : stj + bj ≤ keys.length := sum_filter_prefix_add_le keys topSeed hlt
  have hu0m : u₀.mem = u.mem := by mem_frame
  have hmem_s : u.mem (outBase + spaceBound keys.length + 2 ^ topBits w₀ keys.length + u.regs bJ) =
      stj := by
    rw [hu.hframe _ (by wram_omega)]; exact hst _ hlt
  have hfit_addr : Fits w (wb + 3 * m₀ + stj) := by wram_omega
  have hfit_b1 : Fits w (bj - 1) := by wram_omega
  have hfit_mul : Fits w (bj * (bj - 1)) := by wram_omega
  have hfit_2m : Fits w (2 * bj * (bj - 1)) := by rw [Nat.mul_assoc]; wram_omega
  have hMj_le : secBits w₀ bj ≤ w₀ := secBits_le w₀ bj
  have hMj_lt : min w₀ (Nat.clog 2 (2 * bj * (bj - 1))) ≤ 2 ^ secBits w₀ bj :=
    Nat.lt_two_pow_self.le
  refine WP.exists_execWithin ?_
  wram_exec * [hu0t, hmem_s,
    show outBase + spaceBound keys.length + 2 ^ topBits w₀ keys.length +
      2 ^ topBits w₀ keys.length + 2 ^ topBits w₀ keys.length = wb + 3 * m₀ by
      dsimp only [wb, m₀]; omega,
    show (topBucketList keys topSeed (u.regs bJ)).length *
      ((topBucketList keys topSeed (u.regs bJ)).length - 1) +
      (topBucketList keys topSeed (u.regs bJ)).length *
      ((topBucketList keys topSeed (u.regs bJ)).length - 1) = 2 * bj * (bj - 1) by
      dsimp only [bj]; ring]
  wram_call (clog2CapCode_execWithin (target := 2 * bj * (bj - 1)))
    with u₂ ⟨h2m, h2w, h2mem, h2reg⟩
  wram_exec * [h2m, h2w,
    show min w₀ (Nat.clog 2 (2 * bj * (bj - 1))) = secBits w₀ bj from rfl]
  exact ⟨by omega, by regs_frame, by regs_frame, by regs_frame,
    by regs_frame, by regs_frame, h2mem.trans hu0m⟩

private theorem buildOneBucket_nonempty_hdr {w w₀ inBase outBase : ℕ}
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) {topSeed : Fin (2 ^ (w₀ - 1))}
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    {mem₁ : ℕ → ℕ} {u z : Data rBuild}
    (hu : BucketInv keys topSeed inBase outBase mem₁ u)
    (hlt : u.regs bJ < 2 ^ topBits w₀ keys.length)
    (hne : (topBucketList keys topSeed (u.regs bJ)).length ≠ 0)
    (hrel_add_le : u.regs bRelOff + 2 ^ secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length ≤
      spaceBound keys.length)
    (hzbase : BaseRegs w₀ keys.length inBase outBase z)
    (hzj : z.regs bJ = u.regs bJ) (hzrel : z.regs bRelOff = u.regs bRelOff)
    (hzsb : z.regs bSecBits = secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length)
    (hzw : z.regs bWidth = 2 ^ secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length)
    {sd : Fin (2 ^ (w₀ - 1))} (hsd : z.regs bSeed = sd.val)
    (hzf : ∀ a, a < outBase + u.regs bRelOff ∨ outBase + u.regs bRelOff +
      2 ^ secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length ≤ a → z.mem a = u.mem a)
    (hinj : Set.InjOn
      (multiplyShift w₀ (secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length) sd)
      ((topBucketList keys topSeed (u.regs bJ)).toFinset : Set (Fin (2 ^ w₀))))
    (hsl : SecSlotsAt (secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length) sd
      (topBucketList keys topSeed (u.regs bJ)) outBase (u.regs bRelOff) z.mem) :
    ∃ v₁, ExecWithin w
        (ram_exact[
          bTmp ← bJ + bJ; bTmp ← bTmp + bJ; bAddr ← bBase + bThree; bAddr ← bAddr + bTmp;
          *bAddr ← bRelOff; bAddr ← bAddr + bOne; *bAddr ← bSecBits;
          bAddr ← bAddr + bOne; *bAddr ← bSeed; bRelOff ← bRelOff + bWidth] : Code .exact rBuild)
        z v₁ 10 ∧
      v₁.regs bJ = u.regs bJ ∧ v₁.regs bOne = 1 ∧
      BucketInv keys topSeed inBase outBase mem₁ (v₁.set bJ (v₁.regs bJ + 1)) := by
  let bj := (topBucketList keys topSeed (u.regs bJ)).length
  let Mj := secBits w₀ bj
  let wj := 2 ^ Mj
  have hm0_le := two_pow_topBits_le w₀ keys.length
  have hfit_hdr : Fits w (outBase + 3 + 3 * u.regs bJ + 2) := by wram_omega
  have hfit_rel' : Fits w (u.regs bRelOff + wj) := by wram_omega
  have hwr : ∃ v₁, ExecWithin w
      (ram_exact[
        bTmp ← bJ + bJ; bTmp ← bTmp + bJ; bAddr ← bBase + bThree; bAddr ← bAddr + bTmp;
        *bAddr ← bRelOff; bAddr ← bAddr + bOne; *bAddr ← bSecBits;
        bAddr ← bAddr + bOne; *bAddr ← bSeed; bRelOff ← bRelOff + bWidth] : Code .exact rBuild)
      z v₁ 10 ∧ v₁.regs bRelOff = u.regs bRelOff + wj ∧
      v₁.mem = Function.update (Function.update (Function.update z.mem
        (outBase + 3 + 3 * u.regs bJ) (u.regs bRelOff))
        (outBase + 3 + 3 * u.regs bJ + 1) Mj) (outBase + 3 + 3 * u.regs bJ + 2) sd.val := by
    refine WP.exists_execWithin ?_
    wram_exec * [hzj, hzrel, hzsb, hsd, hzw,
      show u.regs bJ + u.regs bJ + u.regs bJ = 3 * u.regs bJ by omega,
      show outBase + 3 + 3 * u.regs bJ + 1 + 1 = outBase + 3 + 3 * u.regs bJ + 2 by omega]
    exact ⟨by wram_simp [wj, Mj, bj], rfl⟩
  obtain ⟨v₁, hv₁, hv1rel, hv1m⟩ := hwr
  exact ⟨v₁, hv₁, by regs_frame, by regs_frame,
    bucketInv_update_nonempty hnd hu hlt hne hrel_add_le (by regs_frame)
      (by regs_frame) (by regs_frame) hzf hv1m hinj hsl⟩

private theorem buildOneBucket_nonempty_step {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) {topSeed : Fin (2 ^ (w₀ - 1))}
    (hsq : GoodTopSeed keys topSeed)
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    {mem₁ : ℕ → ℕ} (hp1 : Phase1Mem keys topSeed outBase mem₁)
    {u : Data rBuild} (hu : BucketInv keys topSeed inBase outBase mem₁ u)
    (hlt : u.regs bJ < 2 ^ topBits w₀ keys.length)
    (hne : (topBucketList keys topSeed (u.regs bJ)).length ≠ 0) :
    let bj := (topBucketList keys topSeed (u.regs bJ)).length
    ∃ μ, ExecCodeDist w (.seq buildOneBucketCode (ram_exact[bJ ← bJ + bOne])) u μ
        (50 * 2 ^ secBits w₀ bj + 66 : ℕ) ∧
      ∀ v ∈ μ.support,
        v.regs bJ = u.regs bJ + 1 ∧ BucketInv keys topSeed inBase outBase mem₁ v := by
  classical
  intro bj
  let L := topBucketList keys topSeed (u.regs bJ)
  let wj := 2 ^ secBits w₀ bj
  let stj := topBucketStart keys topSeed (u.regs bJ)
  have hm0_le := two_pow_topBits_le w₀ keys.length
  have hstj_le := sum_filter_prefix_add_le keys topSeed hlt
  have hrel_add_le := hu.relOffset_add_width_le hnd hsq hlt hne
  obtain ⟨u₀, hu₀, hu0t⟩ : ∃ u₀, ExecWithin w
      (ram_exact[bAddr ← bWork + bJ; bTarget ← *bAddr] : Code .exact rBuild) u u₀ 2 ∧
      u₀.regs bTarget = bj := by
    have hmem_c : u.mem (outBase + spaceBound keys.length + u.regs bJ) = bj :=
      (hu.hframe _ (by omega)).trans (hp1.hcnt _ hlt)
    have hfit_cnt : Fits w (outBase + spaceBound keys.length + u.regs bJ) := by wram_omega
    refine WP.exists_execWithin ?_; wram_exec [hu.base.hwork, hmem_c]
    exact by wram_simp
  obtain ⟨u₃, hu₃, hu3b, hu3j, hu3sec, hu3sb, hu3ok, hu3m⟩ :=
    buildOneBucket_nonempty_prep hw₀ hw hnd hsq hfit_out hp1.hst hu hlt hne hu₀ hu0t
  obtain ⟨μ_s, hloop, hloop_supp⟩ := secBucketLoop_execCodeDist (outBase := outBase)
    (relOff := u.regs bRelOff) hw₀ hw (L := L) (hnd.filter _) hne
    (by wram_omega) (by wram_omega) (Or.inr (by wram_omega))
    (fun k hk => (hu.hframe _ (by omega)).trans (hp1.hscat _ hlt k hk))
    hu3sec hu3ok (fun a _ => congrFun hu3m a)
  choose! g hg_exec hg_j hg_1 hg_inv using fun z (hz : z ∈ μ_s.support) =>
    let ⟨hzreg, hzf, _, hsd, hinj, hsl⟩ := hloop_supp z hz
    buildOneBucket_nonempty_hdr hnd hfit_out hu hlt hne hrel_add_le
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
      hsd hzf hinj hsl
  have hinc : ∀ v₁ ∈ (μ_s.bind fun z => PMF.pure (g z)).support,
      ExecCodeDist w (ram_exact[bJ ← bJ + bOne] : Code .exact rBuild) v₁
        (PMF.pure (v₁.set bJ (v₁.regs bJ + 1))) 1 := fun v₁ hv₁ => by
    supp_cases hv₁ with ⟨z, hz, rfl⟩
    have hfit_gz : Fits w ((g z).regs bJ + 1) := by rw [hg_j z hz]; wram_omega
    exact (ExecCodeDist.of_exec (Exec.op (o := .exactBin .add bJ bJ bOne) (by
      simp [Op.exactBin, Op.eval, StandardOp.evalExact, BinOp.evalExact, hg_1 z hz,
        Data.put_of_fits hfit_gz]))).mono (by simp)
  have hneg : ¬(Cond.eq bTarget bZero).Holds u₀ := by
    have h0' : u₀.regs bZero = 0 := by regs_frame
    simp only [Cond.Holds, hu0t, h0']; exact hne
  refine ⟨(μ_s.bind fun z => PMF.pure (g z)).bind (fun v₁ => PMF.pure (v₁.set bJ (v₁.regs bJ + 1))),
    (ExecCodeDist.seq_const ((ExecCodeDist.of_execWithin hu₀).seq_pure (ExecCodeDist.branch_neg hneg
      ((ExecCodeDist.of_execWithin hu₃).seq_pure (ExecCodeDist.seq_const hloop
        (μ₂ := fun z => PMF.pure (g z)) (T₂ := fun _ => (10 : ℝ≥0∞)) (B₂ := 10)
        (fun z hz => ExecCodeDist.of_execWithin (hg_exec z hz)) (fun _ _ => le_rfl)))))
      hinc (fun _ _ => le_rfl)).mono (by exact_mod_cast
        (show 2 + (8 * wj + 25 + (42 * wj + 26 + 10) + 2) + 1 ≤ 50 * wj + 66 by omega)),
    fun v hv => by
      supp_cases hv with ⟨v₁, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨by simp [hg_j z hz], hg_inv z hz⟩⟩

private theorem sum_bucket_potential_le {w₀ : ℕ} {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    {topSeed : Fin (2 ^ (w₀ - 1))} (hsq : GoodTopSeed keys topSeed) :
    let M₀ := topBits w₀ keys.length
    let bj (k : ℕ) : ℕ := (topBucketList keys topSeed k).length
    let wid (k : ℕ) : ℕ := if bj k = 0 then 0 else 2 ^ secBits w₀ (bj k)
    (∑ k ∈ Finset.range (2 ^ M₀), ((50 * wid k + 68 : ℕ) : ℝ≥0∞)) + 2 ≤
      ((1072 * keys.length + 70 : ℕ) : ℝ≥0∞) := by
  intro M₀ bj wid
  have hm0_le : 2 ^ M₀ ≤ 4 * keys.length + 1 := two_pow_topBits_le w₀ keys.length
  let defSeeds : Fin (2 ^ M₀) → Fin (2 ^ (w₀ - 1)) := fun _ => ⟨0, Nat.one_le_two_pow⟩
  have hsum_w : ∑ k ∈ Finset.range (2 ^ M₀), wid k ≤ 16 * keys.length := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact (Finset.sum_congr rfl fun k _ => by
      dsimp only [wid, bj]; unfold Table.width; rw [canonicalTable_bucket_card hnd]).trans_le
      (canonicalTable_sum_width_le hnd hsq defSeeds)
  have hnat : (∑ k ∈ Finset.range (2 ^ M₀), (50 * wid k + 68)) + 2 ≤ 1072 * keys.length + 70 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      smul_eq_mul]; omega
  exact_mod_cast hnat

/-- Phase-2 `ExecCodeDist` certificate (`≤ 1072 * n + 74` expected instructions): builds every
bucket header and secondary slot block via `ExecCodeDist.loop_potential`. -/
private theorem buildBucketsCode_execCodeDist {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) {topSeed : Fin (2 ^ (w₀ - 1))}
    (hsq : GoodTopSeed keys topSeed)
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    {x : Data rBuild} (hxbase : BaseRegs w₀ keys.length inBase outBase x)
    (hglob : x.mem outBase = w₀ ∧ x.mem (outBase + 1) = topBits w₀ keys.length ∧
      x.mem (outBase + 2) = topSeed.val)
    (hp1 : Phase1Mem keys topSeed outBase x.mem) :
    ∃ μ, ExecCodeDist w buildBucketsCode x μ (1072 * keys.length + 74 : ℕ) ∧
      ∀ y ∈ μ.support,
        y.regs bBase = outBase ∧
        (∃ T : Table w₀, T.Valid keys ∧ T.topBits = topBits w₀ keys.length ∧
          T.wordSize keys ≤ spaceBound keys.length ∧ T.StoredAt keys outBase y.mem) ∧
        (∀ a, a < outBase ∨ outBase + spaceBound keys.length ≤ a → y.mem a = x.mem a) := by
  let M₀ := topBits w₀ keys.length
  let m₀ := 2 ^ M₀
  have hm0_le : m₀ ≤ 4 * keys.length + 1 := two_pow_topBits_le w₀ keys.length
  have hinit : ∃ u₀, ExecWithin w
      (ram_exact[bRelOff ← bM0 + bM0; bRelOff ← bRelOff + bM0;
        bRelOff ← bRelOff + bThree; bJ ← #0] : Code .exact rBuild) x u₀ 4 ∧
      u₀.regs bJ = 0 ∧ BucketInv keys topSeed inBase outBase x.mem u₀ := by
    have hfit_hdr : Fits w (3 * m₀ + 3) := by wram_omega
    refine WP.exists_execWithin ?_
    wram_exec *
    refine ⟨by wram_simp, ⟨by regs_frame, by wram_simp; exact Nat.zero_le _, hglob, fun _ _ => rfl,
      ⟨fun _ => ⟨0, Nat.one_le_two_pow⟩, by
        wram_simp
        simp only [Finset.filter_false, Finset.sum_empty, add_zero]
        wram_omega,
        fun _ hk => by wram_simp at hk⟩⟩⟩
  obtain ⟨u₀, hu₀, hu0j, hu0I⟩ := hinit
  let bj (k : ℕ) : ℕ := (topBucketList keys topSeed k).length
  let wid (k : ℕ) : ℕ := if bj k = 0 then 0 else 2 ^ secBits w₀ (bj k)
  let Φ (u : Data rBuild) : ℝ≥0∞ :=
    ∑ k ∈ Finset.Ico (u.regs bJ) m₀, ((50 * wid k + 68 : ℕ) : ℝ≥0∞)
  obtain ⟨μ, hμ, hμ_supp⟩ := ExecCodeDist.loop_potential (w := w) (cond := .lt bJ bM0)
    (body := .seq buildOneBucketCode (ram_exact[bJ ← bJ + bOne]))
    (BucketInv keys topSeed inBase outBase x.mem) (fun u => m₀ - u.regs bJ) Φ
    (fun z hz hc => by
      have hlt : z.regs bJ < m₀ := by simpa [Cond.Holds, hz.base.hm0] using hc
      have hsplit : Φ z = ((50 * wid (z.regs bJ) + 68 : ℕ) : ℝ≥0∞) +
          ∑ k ∈ Finset.Ico (z.regs bJ + 1) m₀, ((50 * wid k + 68 : ℕ) : ℝ≥0∞) := by
        dsimp only [Φ]; rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
      by_cases hempty : bj (z.regs bJ) = 0
      · obtain ⟨v, hv, hvj, hvI⟩ := buildOneBucket_empty_step hnd hfit_out hp1.hcnt hz hlt hempty
        refine ⟨PMF.pure v, (66 : ℝ≥0∞), (ExecCodeDist.of_execWithin hv).mono (by norm_num),
          fun y hy => by
            supp_cases hy
            refine ⟨hvI, by omega, ?_⟩
            rw [hsplit]; dsimp only [Φ, wid]; rw [hvj, ite_eq_left hempty]; norm_num⟩
      · obtain ⟨μb, hμb, hsupp⟩ :=
          buildOneBucket_nonempty_step hw₀ hw hnd hsq hfit_out hp1 hz hlt hempty
        refine ⟨μb, ((50 * 2 ^ secBits w₀ (bj (z.regs bJ)) + 66 : ℕ) : ℝ≥0∞), hμb, fun y hy => by
          obtain ⟨hyj, hyI⟩ := hsupp y hy
          refine ⟨hyI, by omega, ?_⟩
          rw [hsplit]; dsimp only [Φ, wid]; rw [hyj, ite_eq_right hempty]
          push_cast; ring_nf; exact le_rfl⟩) hu0I
  have hΦ_le : Φ u₀ + 2 ≤ ((1072 * keys.length + 70 : ℕ) : ℝ≥0∞) := by
    dsimp only [Φ]; rw [hu0j, Nat.Ico_zero_eq_range]; exact sum_bucket_potential_le hnd hsq
  refine ⟨μ, ((ExecCodeDist.of_execWithin hu₀).seq_pure hμ).mono
    ((add_le_add le_rfl hΦ_le).trans (by norm_cast; omega)), fun y hy => ?_⟩
  obtain ⟨hyI, hnotc⟩ := hμ_supp y hy
  have hyj : y.regs bJ = m₀ := by
    have : ¬(y.regs bJ < m₀) := by simpa [Cond.Holds, hyI.base.hm0] using hnotc
    have hle : y.regs bJ ≤ m₀ := hyI.hj_le; omega
  exact ⟨hyI.base.hbase, hyI.to_table hnd hsq hyj, hyI.hframe⟩

/-! ### Complete FKS randomized Word-RAM builder (`buildCode`) and end-to-end theorems -/

/-- Single fixed unparameterized exact-basis randomized Word-RAM FKS table builder.
Reads `(inBase, n, w₀, outBase)` from `(bIn, bN, bW0, bBase)`, uses
`[outBase, outBase + buildSpace n)` (`buildSpace n = 41 * n + 9`), and writes a valid `Table w₀`
at `[outBase, outBase + wordSize)` (`wordSize ≤ 28 * n + 6`) in expected
`≤ buildExpectedTime n = 1328 * n + 214` instructions. -/
def buildCode : Code .exact rBuild :=
  .seq buildInitCode (.seq topLevelPhaseCode buildBucketsCode)

/-- **Compositional `ExecCodeDist` certificate for `buildCode`**: from any `w`-bounded state `x`
holding a duplicate-free `w₀`-bit key array `keys` of length `n` at `[inBase, inBase + n)` disjoint
from `[outBase, outBase + buildSpace n)` (`buildSpace n = 41 * n + 9`) with `0 < w₀` and
`2 * w₀ ≤ w`, `buildCode` terminates into a distribution `μ` in expected
`≤ buildExpectedTime n = 1328 * n + 214` instructions such that every supported output
`y ∈ μ.support` is `w`-bounded, preserves `bBase = outBase` and all memory outside
`[outBase, outBase + buildSpace n)`, and stores a `Table.Valid` FKS table at
`[outBase, outBase + T.wordSize keys)` with `T.wordSize keys ≤ spaceBound n = 28 * n + 6`. -/
theorem buildCode_execCodeDist {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    (hdisj : inBase + keys.length ≤ outBase ∨ outBase + buildSpace keys.length ≤ inBase)
    {x : Data rBuild} (hbdd : x.Bounded w)
    (hkeys : ∀ i (hi : i < keys.length), x.mem (inBase + i) = keys[i].val)
    (hin : x.regs bIn = inBase) (hn : x.regs bN = keys.length)
    (hw0 : x.regs bW0 = w₀) (hbase : x.regs bBase = outBase) :
    ∃ μ, ExecCodeDist w buildCode x μ (buildExpectedTime keys.length) ∧
      ∀ y ∈ μ.support,
        y.Bounded w ∧
        y.regs bBase = outBase ∧
        (∃ T : Table w₀,
          T.Valid keys ∧
          T.topBits = topBits w₀ keys.length ∧
          T.wordSize keys ≤ spaceBound keys.length ∧
          T.StoredAt keys outBase y.mem) ∧
        (∀ a, a < outBase ∨ outBase + buildSpace keys.length ≤ a → y.mem a = x.mem a) := by
  classical
  let M₀ := topBits w₀ keys.length
  let m₀ := 2 ^ M₀
  let wb := outBase + spaceBound keys.length
  have hm0_le : m₀ ≤ 4 * keys.length + 1 := two_pow_topBits_le w₀ keys.length
  obtain ⟨u₁, hu₁, h1base, h1sh, h1m_0, h1m_1, h1fr⟩ :=
    buildInitCode_execWithin hw₀ hw hfit_out hin hn hw0 hbase
  have hu1_keys : ∀ i (hi : i < keys.length), u₁.mem (inBase + i) = keys[i].val := fun i hi =>
    (h1fr _ (by wram_omega) (by wram_omega)).trans (hkeys i hi)
  obtain ⟨μ₁, hμ₁, hμ₁_supp⟩ := topLevelPhaseCode_execCodeDist hw₀ hw hnd hfit_in hfit_out hdisj
    hu1_keys ⟨h1base, h1sh, fun _ _ => rfl⟩
  have hstage2 : ∀ u ∈ μ₁.support, ∃ μ₂,
      ExecCodeDist w buildBucketsCode u μ₂ (1072 * keys.length + 74 : ℕ) ∧
      ∀ y ∈ μ₂.support, y.regs bBase = outBase ∧
        (∃ T : Table w₀, T.Valid keys ∧ T.topBits = M₀ ∧
          T.wordSize keys ≤ spaceBound keys.length ∧ T.StoredAt keys outBase y.mem) ∧
        (∀ a, a < outBase ∨ outBase + buildSpace keys.length ≤ a → y.mem a = x.mem a) := by
    intro u hu
    obtain ⟨hubase, seed, hu2, hsq, hp1, hufr⟩ := hμ₁_supp u hu
    obtain ⟨μ₂, hμ₂, hμ₂_supp⟩ := buildBucketsCode_execCodeDist (inBase := inBase) hw₀ hw hnd hsq
      hfit_out hubase
      ⟨(hufr outBase (by omega) (Or.inl (by wram_omega))).trans h1m_0,
       (hufr (outBase + 1) (by omega) (Or.inl (by wram_omega))).trans h1m_1, hu2⟩
      hp1
    refine ⟨μ₂, hμ₂, fun y hy => ?_⟩
    obtain ⟨hyb, hT, hyf⟩ := hμ₂_supp y hy
    exact ⟨hyb, hT, fun a ha => (hyf a (by wram_omega)).trans
      ((hufr a (by wram_omega) (by wram_omega)).trans
        (h1fr a (by wram_omega) (by wram_omega)))⟩
  choose! μ₂ hμ₂ hμ₂_supp using hstage2
  have hdist : ExecCodeDist w buildCode x (μ₁.bind μ₂) (buildExpectedTime keys.length) :=
    ((ExecCodeDist.of_execWithin hu₁).seq_pure
      (ExecCodeDist.seq_const hμ₁ hμ₂ (fun _ _ => le_rfl))).mono (by
        exact_mod_cast (show (32 * keys.length + 46) + ((224 * keys.length + 94) +
          (1072 * keys.length + 74)) ≤ buildExpectedTime keys.length by wram_omega))
  refine ⟨μ₁.bind μ₂, hdist, fun y hy => ?_⟩
  have hybdd : y.Bounded w := hdist.bounded hbdd y hy
  supp_cases hy with ⟨u, hu, hyu⟩
  exact ⟨hybdd, hμ₂_supp u hu y hyu⟩

private theorem buildCode_halts_of_execCodeDist {B : Basis} {c : Code B rBuild}
    {w w₀ outBase n : ℕ} {keys : List (Fin (2 ^ w₀))} {x : Data rBuild} {μ : PMF (Data rBuild)}
    (hdist : ExecCodeDist w c x μ (buildExpectedTime n))
    (hsupp : ∀ y ∈ μ.support, y.Bounded w ∧ y.regs bBase = outBase ∧
      (∃ T : Table w₀, T.Valid keys ∧ T.topBits = topBits w₀ keys.length ∧
        T.wordSize keys ≤ spaceBound keys.length ∧ T.StoredAt keys outBase y.mem) ∧
      (∀ a, a < outBase ∨ outBase + buildSpace keys.length ≤ a → y.mem a = x.mem a)) :
    expectedTime w (c.program bBase) ⟨0, x⟩ ≤ ((buildExpectedTime n + 1 : ℕ) : ℝ≥0∞) ∧
    RandFaultFree w (c.program bBase) ⟨0, x⟩ ∧
    AlmostSurelyHalts w (c.program bBase) ⟨0, x⟩ ∧
    (∀ y : Data rBuild,
      μ y ≤ ⨆ T_hor : ℕ, evalRand w (c.program bBase) T_hor ⟨0, x⟩ (.halted outBase y)) ∧
    ∀ y ∈ μ.support, y.Bounded w ∧ y.regs bBase = outBase ∧
      (∃ T : Table w₀, T.Valid keys ∧ T.topBits = topBits w₀ keys.length ∧
        T.wordSize keys ≤ spaceBound keys.length ∧ T.StoredAt keys outBase y.mem) ∧
      (∀ a, a < outBase ∨ outBase + buildSpace keys.length ≤ a → y.mem a = x.mem a) := by
  obtain ⟨hexp, hff, hash, hhalt⟩ := hdist.program_halts bBase
  refine ⟨by simpa [Nat.cast_add, Nat.cast_one] using hexp, hff, hash (by simp), fun y => ?_, hsupp⟩
  by_cases hy : y ∈ μ.support
  · obtain ⟨_, hbase, _⟩ := hsupp y hy
    simpa only [hbase] using hhalt y
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hy]

/-- **Compiled flat randomized Word-RAM FKS builder (`Basis.exact`)**: from any `w`-bounded state
`x`, `buildCode.program bBase` halts almost surely without faulting in expected
`≤ buildExpectedTime n + 1 = 1328 * n + 215` instructions, returning `outBase` with a `w`-bounded
state holding a valid FKS table at `[outBase, outBase + wordSize)`. -/
theorem buildCode_program_halts {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    (hdisj : inBase + keys.length ≤ outBase ∨ outBase + buildSpace keys.length ≤ inBase)
    {x : Data rBuild} (hbdd : x.Bounded w)
    (hkeys : ∀ i (hi : i < keys.length), x.mem (inBase + i) = keys[i].val)
    (hin : x.regs bIn = inBase) (hn : x.regs bN = keys.length)
    (hw0 : x.regs bW0 = w₀) (hbase : x.regs bBase = outBase) :
    ∃ μ : PMF (Data rBuild),
      expectedTime w (buildCode.program bBase) ⟨0, x⟩ ≤
        ((buildExpectedTime keys.length + 1 : ℕ) : ℝ≥0∞) ∧
      RandFaultFree w (buildCode.program bBase) ⟨0, x⟩ ∧
      AlmostSurelyHalts w (buildCode.program bBase) ⟨0, x⟩ ∧
      (∀ y : Data rBuild,
        μ y ≤ ⨆ T_hor : ℕ,
          evalRand w (buildCode.program bBase) T_hor ⟨0, x⟩ (.halted outBase y)) ∧
      ∀ y ∈ μ.support, y.Bounded w ∧ y.regs bBase = outBase ∧
        (∃ T : Table w₀, T.Valid keys ∧ T.topBits = topBits w₀ keys.length ∧
          T.wordSize keys ≤ spaceBound keys.length ∧ T.StoredAt keys outBase y.mem) ∧
        (∀ a, a < outBase ∨ outBase + buildSpace keys.length ≤ a → y.mem a = x.mem a) := by
  obtain ⟨μ, hdist, hsupp⟩ :=
    buildCode_execCodeDist hw₀ hw hnd hfit_in hfit_out hdisj hbdd hkeys hin hn hw0 hbase
  exact ⟨μ, buildCode_halts_of_execCodeDist hdist hsupp⟩

/-- **Compiled flat randomized Word-RAM FKS builder (`Basis.standard`)**: from any `w`-bounded
state `x`, lifting `buildCode` via `Code.mapSimulates .exactStandard` preserves the exact expected
time (`≤ 1328 * n + 215`), fault-freedom, almost-sure halting, `w`-boundedness, and valid FKS
table output distribution. -/
theorem buildCode_toStandard_program_halts {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    (hdisj : inBase + keys.length ≤ outBase ∨ outBase + buildSpace keys.length ≤ inBase)
    {x : Data rBuild} (hbdd : x.Bounded w)
    (hkeys : ∀ i (hi : i < keys.length), x.mem (inBase + i) = keys[i].val)
    (hin : x.regs bIn = inBase) (hn : x.regs bN = keys.length)
    (hw0 : x.regs bW0 = w₀) (hbase : x.regs bBase = outBase) :
    ∃ μ : PMF (Data rBuild),
      expectedTime w ((buildCode.mapSimulates .exactStandard).program bBase) ⟨0, x⟩ ≤
        ((buildExpectedTime keys.length + 1 : ℕ) : ℝ≥0∞) ∧
      RandFaultFree w ((buildCode.mapSimulates .exactStandard).program bBase) ⟨0, x⟩ ∧
      AlmostSurelyHalts w ((buildCode.mapSimulates .exactStandard).program bBase) ⟨0, x⟩ ∧
      (∀ y : Data rBuild,
        μ y ≤ ⨆ T_hor : ℕ,
          evalRand w ((buildCode.mapSimulates .exactStandard).program bBase) T_hor ⟨0, x⟩
            (.halted outBase y)) ∧
      ∀ y ∈ μ.support, y.Bounded w ∧ y.regs bBase = outBase ∧
        (∃ T : Table w₀, T.Valid keys ∧ T.topBits = topBits w₀ keys.length ∧
          T.wordSize keys ≤ spaceBound keys.length ∧ T.StoredAt keys outBase y.mem) ∧
        (∀ a, a < outBase ∨ outBase + buildSpace keys.length ≤ a → y.mem a = x.mem a) := by
  obtain ⟨μ, hdist, hsupp⟩ :=
    buildCode_execCodeDist hw₀ hw hnd hfit_in hfit_out hdisj hbdd hkeys hin hn hw0 hbase
  exact ⟨μ, buildCode_halts_of_execCodeDist (hdist.mapSimulates .exactStandard) hsupp⟩

/-- **End-to-end build-then-lookup bridge**: building an FKS table from a `w`-bounded state `x` via
`buildCode` (in expected `≤ 1328 * n + 214` instructions, over both `Basis.exact` and
`Basis.standard`) produces a memory image on which every `w`-bit membership query `key` satisfies
`Rep w₀ w outBase (spaceBound n) (keySet keys)` and is answered by `lookupCode` (and
`lookupCode.mapSimulates .exactStandard`) in `≤ lookupTime` (`41`) worst-case deterministic
instructions. -/
theorem build_then_lookup {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    (hdisj : inBase + keys.length ≤ outBase ∨ outBase + buildSpace keys.length ≤ inBase)
    {x : Data rBuild} (hbdd : x.Bounded w)
    (hkeys : ∀ i (hi : i < keys.length), x.mem (inBase + i) = keys[i].val)
    (hin : x.regs bIn = inBase) (hn : x.regs bN = keys.length)
    (hw0 : x.regs bW0 = w₀) (hbase : x.regs bBase = outBase) :
    ∃ μ,
      ExecCodeDist w buildCode x μ (buildExpectedTime keys.length) ∧
      ExecCodeDist w (buildCode.mapSimulates .exactStandard) x μ (buildExpectedTime keys.length) ∧
      ∀ y ∈ μ.support, ∀ key : ℕ, Fits w key →
        let dq : Data rLookup := ⟨encode outBase (.member key), y.mem⟩
        Rep w₀ w outBase (spaceBound keys.length) (keySet keys) dq ∧
        (∃ z, ExecWithin w lookupCode dq z lookupTime ∧
          z.mem = y.mem ∧ z.regs regOut = if key ∈ keySet keys then 1 else 0) ∧
        (∃ z, ExecWithin w (lookupCode.mapSimulates .exactStandard) dq z lookupTime ∧
          z.mem = y.mem ∧ z.regs regOut = if key ∈ keySet keys then 1 else 0) := by
  obtain ⟨μ, hdist, hsupp⟩ :=
    buildCode_execCodeDist hw₀ hw hnd hfit_in hfit_out hdisj hbdd hkeys hin hn hw0 hbase
  refine ⟨μ, hdist, hdist.mapSimulates .exactStandard, fun y hy key hkey => ?_⟩
  obtain ⟨hybdd, _, ⟨T, hvalid, _, hws, hst⟩, _⟩ := hsupp y hy
  have hdqbdd : (⟨encode outBase (.member key), y.mem⟩ : Data rLookup).Bounded w := by
    refine ⟨fun i => ?_, hybdd.2⟩
    dsimp only [encode]
    split_ifs <;> fits
  have hfit_end : Fits w (outBase + T.wordSize keys) := by wram_omega
  obtain ⟨z, hz, hzm, _, _, hzout⟩ := lookupCode_execWithin (key := key)
    (d := ⟨encode outBase (.member key), y.mem⟩) hw₀ hw hfit_end
    hvalid.secondaryInjective hst (by simp [encode]) (by simp [encode])
  exact ⟨⟨hdqbdd, T, keys, hvalid.secondaryInjective, hws, hst, rfl⟩,
    ⟨z, hz, hzm, hzout⟩, ⟨z, hz.mapSimulates .exactStandard, hzm, hzout⟩⟩

end Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM
