/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch.QueryExpand
import CslibFrontier.Algorithms.WordRAM.Yates
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Split-Ternary-Zeta `#PartialMatch` Word-RAM Programs, `pmToOV` Bridge, and Subquadratic Bounds

Assembles the shared preprocessing (`TernaryYates`) and query-expansion (`QueryExpand`) phases into
the parameterized and autonomous width-blind deterministic `Basis.standard` Word-RAM `#PartialMatch`
solvers, proves exactness and streaming `MultiTapeTM` complexity of the `2d`-coordinate reduction
`pmToOV`, and establishes the quantitative subquadratic runtime bound for `d ≤ c log₂ N`
(`c < log₃ 6 ≈ 1.6309`).

## Main results

* `Cslib.Algorithms.WordRAM.OrthogonalVectors.orthogonal_pmEmbed_iff`,
  `sharpPartialMatch_eq_sharpOV_pmToOV`, `pmToOV_mem_OV_iff`, `dim_pmToOV_le`: exactness and
  dimension bound of `pmToOV`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_computableInO_pmToOV`: single-pass streaming
  `MultiTapeTM` bound for `pmToOV`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.splitZeta_optimal_time_le_rpow`,
  `splitZeta_exponent_lt_two`: explicit `O((d + 2) · N ^ max 1 (1 + c - log_3 2))` subquadratic
  bound for `c < log_3 6`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_sharpPartialMatch_splitZeta_program`:
  parameterized width-blind deterministic `Program .standard` computing `sharpPartialMatch`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_sharpPartialMatch_subquad_program`:
  autonomous width-blind deterministic `Program .standard` computing `sharpPartialMatch` with
  on-chip optimal split selection.

## Implementation notes

* Both top-level solvers delegate to the shared core `splitZetaCoreProg`, differing only in the
  flat header layout (`[d, d₁, n, q]` at data offset `5` vs. `[d, n, q]` with on-chip `optSplitProg`
  at data offset `4`).
* All top-level safety predicates (`SplitCoreSafe`, `SplitZetaFlatSafe`, `SplitZetaAutoSafe`) are
  `Prop`-valued `structure`s with named fields, eliminating nested `∧`-projection chains in
  `realize` proofs.
* Keeping the `pmToOV` reduction theorems, quantitative bounds, and split-ternary-zeta Word-RAM
  solvers in one module allows downstream result-registry entries to cite them from a single
  defining module.
-/

public section

namespace Cslib.Algorithms.WordRAM.OrthogonalVectors

open Cslib.Complexity Cslib.WordRAM

section SplitZetaProgramImpl

open Cslib.BitString Cslib.DataStructure Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.FramedLoop
open Cslib.Algorithms.WordRAM
open Cslib.Algorithms.WordRAM.OrthogonalVectors.Internal

/-! ### Shared `splitZetaCoreProg` and its exact realization -/

private structure SplitCoreArgs where
  d : ℕ
  d1 : ℕ
  n : ℕ
  q : ℕ
  dataBase : ℕ

private word_enc_structure encSplitCoreArgs : SplitCoreArgs where
  d : wordWords, d1 : wordWords, n : wordWords, q : wordWords, dataBase : wordWords

private instance : WordEncoding SplitCoreArgs := ⟨5, encSplitCoreArgs⟩

private def splitZetaCoreProg (a : SplitCoreArgs) : Memory.Prog ℕ := do
  let d1 ← pure (min a.d1 a.d)
  let d2 ← pure (a.d - d1)
  let pow3D1 ← powProg (3, d1)
  let pow2D2 ← Yates.pow2Prog d2
  let tableSize ← pure (pow3D1 * pow2D2)
  let baseG ← Memory.alloc tableSize
  let bufBase ← Memory.allocDirty pow2D2
  let outLen ← pure (a.q + 1)
  let outBase ← Memory.allocDirty outLen
  forRangeProg pmScatterBody ⟨a.d, d1, d2, a.dataBase, pow2D2, baseG⟩ a.n
  let third ← pure (tableSize / 3)
  let _ ← iterate pmTernOuterStep ⟨baseG, third⟩ d1 pow2D2
  Memory.write outBase a.q
  let qDataBase ← pure (a.dataBase + a.n * a.d)
  forRangeProg pmQueryBody
    ⟨a.d, d1, d2, qDataBase, pow2D2, baseG, bufBase, outBase⟩ a.q
  pure outBase

private abbrev coreD1 (a : SplitCoreArgs) : ℕ := min a.d1 a.d
private abbrev coreD2 (a : SplitCoreArgs) : ℕ := a.d - coreD1 a

private abbrev corePow3 (a : SplitCoreArgs) (s : Memory.State) : ℕ :=
  (Memory.spec 0).clientResult s (powProg (3, coreD1 a))

private abbrev coreS1 (a : SplitCoreArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState s (powProg (3, coreD1 a))

private abbrev corePow2 (a : SplitCoreArgs) (s : Memory.State) : ℕ :=
  (Memory.spec 0).clientResult (coreS1 a s) (Yates.pow2Prog (coreD2 a))

private abbrev coreS2 (a : SplitCoreArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (coreS1 a s) (Yates.pow2Prog (coreD2 a))

private abbrev coreTableSize (a : SplitCoreArgs) (s : Memory.State) : ℕ :=
  corePow3 a s * corePow2 a s

private abbrev coreBaseG (a : SplitCoreArgs) (s : Memory.State) : ℕ :=
  (coreS2 a s).frontier

private abbrev coreS3 (a : SplitCoreArgs) (s : Memory.State) : Memory.State :=
  ⟨clear (coreS2 a s).mem (coreBaseG a s) (coreTableSize a s),
    coreBaseG a s + coreTableSize a s⟩

private abbrev coreBufBase (a : SplitCoreArgs) (s : Memory.State) : ℕ :=
  (coreS3 a s).frontier

private abbrev coreOutBase (a : SplitCoreArgs) (s : Memory.State) : ℕ :=
  coreBufBase a s + corePow2 a s

private abbrev coreS5 (a : SplitCoreArgs) (s : Memory.State) : Memory.State :=
  ⟨(coreS3 a s).mem, coreOutBase a s + (a.q + 1)⟩

private abbrev coreS6 (a : SplitCoreArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (coreS5 a s)
    (forRangeProg pmScatterBody
      ⟨a.d, coreD1 a, coreD2 a, a.dataBase, corePow2 a s, coreBaseG a s⟩ a.n)

private abbrev coreS7 (a : SplitCoreArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (coreS6 a s)
    (iterate pmTernOuterStep ⟨coreBaseG a s, coreTableSize a s / 3⟩ (coreD1 a) (corePow2 a s))

private abbrev coreS8 (a : SplitCoreArgs) (s : Memory.State) : Memory.State :=
  ⟨Function.update (coreS7 a s).mem (coreOutBase a s) a.q, (coreS7 a s).frontier⟩

private structure SplitCoreSafe (w : ℕ) (a : SplitCoreArgs) (s : Memory.State) : Prop where
  fitsThree : Fits w 3
  pow3Safe : PowProgSafe w (3, coreD1 a) s
  pow2Safe : Yates.Pow2ProgSafe w (coreD2 a) (coreS1 a s)
  tableSizeFits : Fits w (coreTableSize a s)
  outLenFits : Fits w (a.q + 1)
  scatterSafe : forRangeSafe pmScatterBody PMScatterBodySafe w
    ⟨a.d, coreD1 a, coreD2 a, a.dataBase, corePow2 a s, coreBaseG a s⟩ a.n (coreS5 a s)
  yatesSafe : iterationSafe pmTernOuterStep PMTernOuterStepSafe w
    ⟨coreBaseG a s, coreTableSize a s / 3⟩ (coreD1 a) (corePow2 a s) (coreS6 a s)
  qDataBaseFits : Fits w (a.dataBase + a.n * a.d)
  querySafe : forRangeSafe pmQueryBody PMQueryBodySafe w
    ⟨a.d, coreD1 a, coreD2 a, a.dataBase + a.n * a.d, corePow2 a s,
      coreBaseG a s, coreBufBase a s, coreOutBase a s⟩ a.q (coreS8 a s)

private theorem splitZetaCoreProg_realizes :
    Realizes .exact splitZetaCoreProg encSplitCoreArgs wordWords
      SplitCoreSafe (fun a _ => a.d) := by
  unfold splitZetaCoreProg
  realize [powProg_realizes, Yates.pow2Prog_realizes,
    forRangeProg_pmScatterBody_realizes, pmTernOuterStep_realizes,
    forRangeProg_pmQueryBody_realizes]
  all_goals
    first
    | exact min_le_right _ _
    | exact h.fitsThree
    | exact by omega
    | exact h.pow3Safe
    | exact h.pow2Safe
    | exact h.tableSizeFits
    | exact h.outLenFits
    | exact h.scatterSafe
    | exact iterationSafe_imp h.yatesSafe (fun _ => rfl) (fun _ _ hs => hs)
    | exact h.qDataBaseFits
    | exact h.querySafe
    | (rw [iterationWork_zero]
       omega)

/-! ### Budget bound and core `FramedTriple` specification -/

private theorem splitZetaCore_budget_le (n q d d1 : ℕ) :
    d1 + 3 ^ d1 * 2 ^ (d - d1) + 4 + (d + 3) * n +
        (1 + 3 * ((3 ^ d1 * 2 ^ (d - d1)) / 3)) * d1 + 4 * (d + 2 ^ (d - d1) + 1) * q ≤
      8 * (n * (d + 1) + (d1 + 1) * (3 ^ d1 * 2 ^ (d - d1)) + q * (d + 2 ^ (d - d1) + 1) + 1) := by
  set d2 := d - d1
  set tableSize := 3 ^ d1 * 2 ^ d2
  have hp3_pos : 1 ≤ 3 ^ d1 := Nat.one_le_pow d1 3 (by decide)
  have htbl_pos : 1 ≤ tableSize := Nat.mul_pos hp3_pos (Nat.two_pow_pos d2)
  have hd1_mul : d1 ≤ d1 * tableSize := Nat.le_mul_of_pos_right _ htbl_pos
  have hq_le : q ≤ q * (d + 2 ^ d2 + 1) := Nat.le_mul_of_pos_right q (Nat.succ_pos _)
  have hsc_cost : (d + 3) * n ≤ 3 * (n * (d + 1)) := by
    have : 0 ≤ n * d := Nat.zero_le _
    have h1 : (d + 3) * n = n * d + 3 * n := by ring
    have h2 : n * (d + 1) = n * d + n := by ring
    linarith
  have hyt_cost : (1 + 3 * (tableSize / 3)) * d1 ≤ 2 * (d1 * tableSize) := by
    have hdiv : 3 * (tableSize / 3) ≤ tableSize := Nat.mul_div_le _ _
    calc (1 + 3 * (tableSize / 3)) * d1 ≤ (2 * tableSize) * d1 :=
          Nat.mul_le_mul_right d1 (by omega)
      _ = 2 * (d1 * tableSize) := by ring
  have hq_cost : 4 * (d + 2 ^ d2 + 1) * q = 4 * (q * (d + 2 ^ d2 + 1)) := by ring
  have hbud_eq : 8 * (n * (d + 1) + (d1 + 1) * tableSize + q * (d + 2 ^ d2 + 1) + 1) =
      8 * (n * (d + 1)) + 8 * (d1 * tableSize) + 8 * tableSize +
        8 * (q * (d + 2 ^ d2 + 1)) + 8 := by ring
  rw [hq_cost, hbud_eq]
  omega

private theorem splitZetaCoreProg_spec (I : PartialMatchInstance) (d1In dataBase : ℕ) {w : ℕ}
    (s₀ : Memory.State)
    (hfr0 : s₀.frontier = dataBase + (I.db.length + I.queries.length) * pmEffectiveDim I)
    (hdata_pos : 0 < dataBase)
    (hmem_db : ∀ i (hi : i < I.db.length), ∀ k < pmEffectiveDim I,
      s₀.mem (dataBase + i * pmEffectiveDim I + k) = (I.db[i].getD k false).toNat)
    (hmem_q : ∀ j (hj : j < I.queries.length), ∀ k < pmEffectiveDim I,
      s₀.mem (dataBase + I.db.length * pmEffectiveDim I + j * pmEffectiveDim I + k) =
        symCodeNat (I.queries[j].getD k .star))
    (hfit_raw : Fits w (8 * (3 ^ min d1In (pmEffectiveDim I) *
        2 ^ (pmEffectiveDim I - min d1In (pmEffectiveDim I)) +
      (I.db.length + I.queries.length + 1) * (pmEffectiveDim I + 2) + 32)))
    (hdb_pos : dataBase ≤ 8) :
    SplitCoreSafe w ⟨pmEffectiveDim I, d1In, I.db.length, I.queries.length, dataBase⟩ s₀ ∧
      Memory.FramedTriple w s₀
        (splitZetaCoreProg ⟨pmEffectiveDim I, d1In, I.db.length, I.queries.length, dataBase⟩)
        (8 * (I.db.length * (pmEffectiveDim I + 1) +
          (min d1In (pmEffectiveDim I) + 1) * 3 ^ min d1In (pmEffectiveDim I) *
            2 ^ (pmEffectiveDim I - min d1In (pmEffectiveDim I)) +
          I.queries.length *
            (pmEffectiveDim I + 2 ^ (pmEffectiveDim I - min d1In (pmEffectiveDim I)) + 1) + 1))
        Set.univ fun r t =>
          outputList t.mem r = sharpPartialMatch I ∧
            Fits w (r + (sharpPartialMatch I).length) := by
  set d := pmEffectiveDim I
  set d1 := min d1In d
  set a : SplitCoreArgs := ⟨d, d1In, I.db.length, I.queries.length, dataBase⟩
  set d2 := d - d1
  set tableSize := 3 ^ d1 * 2 ^ d2
  set budget := 8 * (I.db.length * (d + 1) + (d1 + 1) * 3 ^ d1 * 2 ^ d2 +
    I.queries.length * (d + 2 ^ d2 + 1) + 1)
  have hp2_pos : 1 ≤ 2 ^ d2 := Nat.one_le_two_pow
  have htbl_pos : 1 ≤ tableSize := Nat.mul_pos (Nat.pow_pos (by decide)) hp2_pos
  have hp2_le_tbl : 2 ^ d2 ≤ tableSize := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have hp3_le_tbl : 3 ^ d1 ≤ tableSize := Nat.le_mul_of_pos_right _ hp2_pos
  have hmul_split : (I.db.length + I.queries.length) * d =
      I.db.length * d + I.queries.length * d := Nat.add_mul _ _ _
  -- Phase 1: lay out table (`baseG`), suffix buffer (`bufBase`), and output slice (`outBase`).
  let baseG := s₀.frontier
  have hbaseG : baseG = dataBase + (I.db.length + I.queries.length) * d := hfr0
  let s₃ : Memory.State := ⟨clear s₀.mem baseG tableSize, baseG + tableSize⟩
  let bufBase := s₃.frontier
  let s₄ : Memory.State := ⟨s₃.mem, bufBase + 2 ^ d2⟩
  let outBase := s₄.frontier
  let s₅ : Memory.State := ⟨s₄.mem, outBase + (I.queries.length + 1)⟩
  have hbufBase_eq : bufBase = baseG + tableSize := rfl
  have houtBase_eq : outBase = bufBase + 2 ^ d2 := rfl
  have hwb_exp : (I.db.length + I.queries.length + 1) * (d + 2) =
      (I.db.length + I.queries.length) * d + 2 * (I.db.length + I.queries.length) + d + 2 := by ring
  have hfit_allocOut : Fits w (outBase + (I.queries.length + 1)) :=
    hfit_raw.of_le (by
      rw [houtBase_eq, hbufBase_eq, hbaseG]
      omega)
  have hfit_n2 : Fits w (I.db.length + 2) := hfit_raw.of_le (by omega)
  have hfit_3 : Fits w 3 := by fits
  have hfit_allocG : Fits w (baseG + 3 ^ d1 * 2 ^ (pmEffectiveDim I - d1)) := by
    change Fits w (baseG + tableSize)
    fits
  -- Phase 2: compute `3 ^ d1` and `2 ^ d2`, then run scatter and ternary Yates passes.
  obtain ⟨hp1_safe, hp1⟩ := powProg_spec (w := w) 3 d1 (by decide) s₀ (by omega) (by fits)
  obtain ⟨hp2_safe, hp2⟩ := Yates.pow2Prog_spec (w := w) d2 s₀ (by fits)
  have hp1_post := hp1.post
  have hp2_post := hp2.post
  rw [clientResult_width, clientState_width] at hp1_post hp2_post
  obtain ⟨hsc_safe, hyt_safe, hsc, hyt, hs₇_fr, hs₇_G, hs₇_lo⟩ :=
    pmScatter_ternYates_spec I d1 dataBase baseG s₀ s₅ (min_le_right _ _) rfl
      (by wram_omega) hbaseG hmem_db hfit_3 hfit_allocG hfit_n2
  -- Phase 3: write output length header and run the query-expansion loop.
  let s₆ := (Memory.spec 0).clientState s₅
    (forRangeProg pmScatterBody ⟨d, d1, d2, dataBase, 2 ^ d2, baseG⟩ I.db.length)
  let s₇ := (Memory.spec 0).clientState s₆
    (iterate pmTernOuterStep ⟨baseG, tableSize / 3⟩ d1 (2 ^ d2))
  let s₈ : Memory.State := ⟨Function.update s₇.mem outBase I.queries.length, s₇.frontier⟩
  obtain ⟨hq_safe, hq_ft⟩ := pmQuery_spec I d1 dataBase baseG bufBase outBase (min_le_right _ _)
    s₈ rfl rfl hs₇_fr (Function.update_self _ _ _) hbaseG.ge
    (fun j hj k hk => by
      let addr := dataBase + I.db.length * d + j * d + k
      have hk_d : k < d := hk
      have hlt_G : addr < baseG := by
        have := Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hj hk_d
        omega
      have h0 : s₈.mem addr = s₇.mem addr := Function.update_of_ne (by omega) _ _
      exact (h0.trans (hs₇_lo addr hlt_G)).trans (hmem_q j hj k hk))
    (fun idx hidx => (Function.update_of_ne (by wram_omega) _ _).trans (hs₇_G idx hidx))
    hfit_3 hfit_allocOut (by fits)
  obtain ⟨_, t_end, -, -, hq_eq, -, ht_out0, ht_elem⟩ := hq_ft.exists_eq
  -- Phase 4: discharge `SplitCoreSafe` and assemble the total step budget.
  refine ⟨by
    constructor
    all_goals dsimp -failIfUnchanged only [coreS8, coreS7, coreS6, coreS5]
    all_goals dsimp -failIfUnchanged only [coreOutBase, coreBufBase, coreS3, coreBaseG,
      coreTableSize]
    all_goals dsimp -failIfUnchanged only [coreS2, corePow2, coreS1, corePow3, coreD2, coreD1, a]
    all_goals try rw [hp1_post.1]
    all_goals try rw [hp1_post.2]
    all_goals try rw [hp2_post.1]
    all_goals try rw [hp2_post.2]
    all_goals
      first
      | exact hfit_3 | exact hp1_safe | exact hp2_safe
      | exact hsc_safe | exact hyt_safe | exact hq_safe | fits, ?_⟩
  have hstep_cost : d1 + 3 ^ d1 * 2 ^ (pmEffectiveDim I - d1) + 4 +
      (pmEffectiveDim I + 3) * I.db.length +
      (1 + 3 * (3 ^ d1 * 2 ^ (pmEffectiveDim I - d1) / 3)) * d1 +
      4 * (pmEffectiveDim I + 2 ^ (pmEffectiveDim I - d1) + 1) * I.queries.length ≤ budget := by
    have hbd := splitZetaCore_budget_le I.db.length I.queries.length d d1
    rw [← mul_assoc (d1 + 1) (3 ^ d1) (2 ^ d2)] at hbd
    exact hbd
  unfold splitZetaCoreProg
  simp only [pure_bind]
  refine Memory.FramedTriple.mono (hQ := fun _ _ => id) ?_ hstep_cost
  dsimp only [a]
  dsimp only [d, d2, tableSize] at hp1 hp2 hsc hyt hq_eq ⊢
  framed_walk
  refine ⟨outputList_eq_of_mem_getD (by simpa [sharpPartialMatch, outBase] using ht_out0)
    (fun j hj => ht_elem j (by simpa [sharpPartialMatch] using hj)), ?_⟩
  simp only [sharpPartialMatch, List.length_map]
  exact hfit_allocOut.of_le (Nat.add_le_add_left (Nat.le_succ _) outBase)

/-! ### Flat and autonomous top-level wrappers -/

private structure FlatHeader where
  d : ℕ
  d1 : ℕ
  n : ℕ
  q : ℕ

private word_enc_structure encFlatHeader : FlatHeader where
  d : wordWords, d1 : wordWords, n : wordWords, q : wordWords

private instance : WordEncoding FlatHeader := ⟨4, encFlatHeader⟩

private def splitZetaFlatProg (hdr : FlatHeader) : Memory.Prog ℕ :=
  splitZetaCoreProg ⟨hdr.d, hdr.d1, hdr.n, hdr.q, 5⟩

private structure SplitZetaFlatSafe (w : ℕ) (hdr : FlatHeader) (s : Memory.State) : Prop where
  fitsFive : Fits w 5
  coreSafe : SplitCoreSafe w ⟨hdr.d, hdr.d1, hdr.n, hdr.q, 5⟩ s

private theorem splitZetaFlatProg_realizes :
    Realizes .exact splitZetaFlatProg encFlatHeader wordWords
      SplitZetaFlatSafe (fun hdr _ => hdr.d) := by
  unfold splitZetaFlatProg
  realize [splitZetaCoreProg_realizes]
  · exact h.fitsFive
  · exact h.coreSafe

private def splitZetaAutoProg (hdr : OVHeader) : Memory.Prog ℕ := do
  let d1 ← optSplitProg (hdr.d, hdr.nB)
  splitZetaCoreProg ⟨hdr.d, d1, hdr.nA, hdr.nB, 4⟩

private structure SplitZetaAutoSafe (w : ℕ) (hdr : OVHeader) (s : Memory.State) : Prop where
  fitsFour : Fits w 4
  optSplitSafe : OptSplitProgSafe w (hdr.d, hdr.nB) s
  coreSafe : SplitCoreSafe w
    ⟨hdr.d, (Memory.spec 0).clientResult s (optSplitProg (hdr.d, hdr.nB)), hdr.nA, hdr.nB, 4⟩
    ((Memory.spec 0).clientState s (optSplitProg (hdr.d, hdr.nB)))

private theorem splitZetaAutoProg_realizes :
    Realizes .exact splitZetaAutoProg encOVHeader wordWords
      SplitZetaAutoSafe (fun hdr _ => hdr.d) := by
  unfold splitZetaAutoProg
  realize [optSplitProg_realizes, splitZetaCoreProg_realizes]
  · exact h.optSplitSafe
  · exact h.fitsFour
  · exact h.coreSafe

private theorem dim_le_splitZeta_table {d d1 : ℕ} (hd1 : d1 ≤ d) :
    d ≤ (d1 + 1) * 3 ^ d1 * 2 ^ (d - d1) := by
  have hp3 : 1 ≤ 3 ^ d1 := Nat.one_le_pow d1 3 (by decide)
  have hp2 : 1 ≤ 2 ^ (d - d1) := Nat.one_le_two_pow
  have h1 : d - d1 ≤ 3 ^ d1 * 2 ^ (d - d1) :=
    (Nat.lt_two_pow_self (n := d - d1)).le.trans (Nat.le_mul_of_pos_left _ hp3)
  have h2 : d1 ≤ d1 * (3 ^ d1 * 2 ^ (d - d1)) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos hp3 hp2)
  have h4 : (d1 + 1) * 3 ^ d1 * 2 ^ (d - d1) =
      d1 * (3 ^ d1 * 2 ^ (d - d1)) + 3 ^ d1 * 2 ^ (d - d1) := by ring
  omega

end SplitZetaProgramImpl

/-- **Native width-blind deterministic `Basis.standard` Word-RAM `#PartialMatch` solver**
at caller-chosen split `d₁ = min splitDim (pmEffectiveDim I)`, running in
`C * (|db| * (d + 1) + (d₁ + 1) * 3 ^ d₁ * 2 ^ (d - d₁) + |queries| * (d + 2 ^ (d - d₁) + 1) + 1)`
instructions (`¬prog.ReadsWidth`, `prog.IsRandFree`). -/
theorem exists_sharpPartialMatch_splitZeta_program :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesListInTime (fun _ (p : PartialMatchInstance × ℕ) => p.1.encodeFlat p.2)
        (fun p _ =>
          C * (p.1.db.length * (pmEffectiveDim p.1 + 1) +
            (min p.2 (pmEffectiveDim p.1) + 1) * 3 ^ min p.2 (pmEffectiveDim p.1) *
              2 ^ (pmEffectiveDim p.1 - min p.2 (pmEffectiveDim p.1)) +
            p.1.queries.length *
              (pmEffectiveDim p.1 + 2 ^ (pmEffectiveDim p.1 - min p.2 (pmEffectiveDim p.1)) + 1) +
            1))
        (fun p w => p.1.FitsWidth p.2 w)
        (fun p => sharpPartialMatch p.1) := by
  obtain ⟨r, C₀, prog, hnw, hrf, hcomp⟩ := Internal.exists_standard_list_program_of_realizes
    splitZetaFlatProg_realizes
    (fun p : PartialMatchInstance × ℕ =>
      (⟨pmEffectiveDim p.1, min p.2 (pmEffectiveDim p.1), p.1.db.length, p.1.queries.length⟩ :
        FlatHeader))
    (fun p => p.1.encodeFlat p.2) (fun p w => p.1.FitsWidth p.2 w)
    (fun p =>
      8 * (p.1.db.length * (pmEffectiveDim p.1 + 1) +
        (min p.2 (pmEffectiveDim p.1) + 1) * 3 ^ min p.2 (pmEffectiveDim p.1) *
          2 ^ (pmEffectiveDim p.1 - min p.2 (pmEffectiveDim p.1)) +
        p.1.queries.length *
          (pmEffectiveDim p.1 + 2 ^ (pmEffectiveDim p.1 - min p.2 (pmEffectiveDim p.1)) + 1) + 1))
    (fun p => sharpPartialMatch p.1)
    (fun p j => by fin_cases j <;> rfl)
    (fun p => by simp [PartialMatchInstance.encodeFlat])
    (fun p {w} hfit => hfit.of_le (by
      rw [PartialMatchInstance.length_encodeFlat, Nat.add_mul]
      have hmul : (p.1.db.length + p.1.queries.length + 1) * (pmEffectiveDim p.1 + 2) =
          p.1.db.length * pmEffectiveDim p.1 + p.1.queries.length * pmEffectiveDim p.1 +
            2 * p.1.db.length + 2 * p.1.queries.length + pmEffectiveDim p.1 + 2 := by ring
      dsimp only [PartialMatchInstance.wordBound]
      omega))
    (fun _ => by omega)
    (fun p => by
      have h := dim_le_splitZeta_table (min_le_right p.2 (pmEffectiveDim p.1))
      dsimp only
      omega)
    (fun p {w} {_} hfit hS => by
      subst hS
      let I := p.1
      let d := pmEffectiveDim I
      let d1 := min p.2 d
      have hd1_idem : min d1 d = d1 := min_eq_left (min_le_right _ _)
      have hlen_enc : (I.encodeFlat p.2).length = 4 + (I.db.length + I.queries.length) * d :=
        I.length_encodeFlat p.2
      obtain ⟨hmem_db, hmem_q⟩ := Internal.init_mem_flatBlock [d, d1, I.db.length, I.queries.length]
        I.db I.queries d (fun x r => (x.getD r false).toNat)
        (fun u r => match u.getD r .star with | .zero => 0 | .one => 1 | .star => 2)
      have hspec := splitZetaCoreProg_spec I d1 5
        (Cslib.DataStructure.Memory.State.init (I.encodeFlat p.2))
        (by
          dsimp only [d] at hlen_enc
          simp only [Cslib.DataStructure.Memory.State.init, hlen_enc]
          omega)
        (by decide) hmem_db
        (fun j hj k hk => (hmem_q j hj k hk).trans (by cases I.queries[j].getD k .star <;> rfl))
        (by
          rw [hd1_idem]
          exact hfit)
        (by decide)
      rw [hd1_idem] at hspec
      unfold splitZetaFlatProg
      exact ⟨⟨hfit.of_le (by
          dsimp only [PartialMatchInstance.wordBound]
          omega), hspec.1⟩,
        hspec.2⟩)
  refine ⟨r, 8 * C₀, prog, hnw, hrf,
    hcomp.mono (fun _ _ => by rw [mul_left_comm, ← mul_assoc]) (fun _ _ h => h)⟩

/-- **Autonomous native width-blind deterministic `Basis.standard` Word-RAM `#PartialMatch`
solver:** computes `d₁ = I.optimalSplitDim = min d ⌊log_3 (max 1 |queries|)⌋` on-chip from
`I.encodeAutoFlat` without caller-supplied split advice, running in
`C * (|db| * (d + 1) + (d₁ + 1) * 3 ^ d₁ * 2 ^ (d - d₁) + |queries| * (d + 2 ^ (d - d₁) + 1) + 1)`
instructions. -/
theorem exists_sharpPartialMatch_subquad_program :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesListInTime (fun _ I => I.encodeAutoFlat)
        (fun I _ =>
          C * (I.db.length * (pmEffectiveDim I + 1) +
            (I.optimalSplitDim + 1) * 3 ^ I.optimalSplitDim *
              2 ^ (pmEffectiveDim I - I.optimalSplitDim) +
            I.queries.length *
              (pmEffectiveDim I + 2 ^ (pmEffectiveDim I - I.optimalSplitDim) + 1) + 1))
        PartialMatchInstance.AutoFitsWidth
        sharpPartialMatch := by
  obtain ⟨r, C₀, prog, hnw, hrf, hcomp⟩ := Internal.exists_standard_list_program_of_realizes
    splitZetaAutoProg_realizes
    (fun I : PartialMatchInstance =>
      (⟨pmEffectiveDim I, I.db.length, I.queries.length⟩ : Internal.OVHeader))
    PartialMatchInstance.encodeAutoFlat PartialMatchInstance.AutoFitsWidth
    (fun I =>
      10 * (I.db.length * (pmEffectiveDim I + 1) +
        (I.optimalSplitDim + 1) * 3 ^ I.optimalSplitDim *
          2 ^ (pmEffectiveDim I - I.optimalSplitDim) +
        I.queries.length *
          (pmEffectiveDim I + 2 ^ (pmEffectiveDim I - I.optimalSplitDim) + 1) + 1))
    sharpPartialMatch
    (fun I j => by fin_cases j <;> rfl)
    (fun I => by simp [PartialMatchInstance.encodeAutoFlat])
    (fun I {w} hfit => hfit.of_le (by
      rw [PartialMatchInstance.length_encodeAutoFlat, Nat.add_mul]
      have hmul : (I.db.length + I.queries.length + 1) * (pmEffectiveDim I + 2) =
          I.db.length * pmEffectiveDim I + I.queries.length * pmEffectiveDim I +
            2 * I.db.length + 2 * I.queries.length + pmEffectiveDim I + 2 := by ring
      dsimp only [PartialMatchInstance.autoWordBound]
      omega))
    (fun _ => by omega)
    (fun I => by
      have h := dim_le_splitZeta_table
        (min_le_left (pmEffectiveDim I) (Nat.log 3 (max 1 I.queries.length)))
      dsimp only [PartialMatchInstance.optimalSplitDim] at h ⊢
      omega)
    (fun I {w} {_} hfit hS => by
      subst hS
      set d := pmEffectiveDim I
      set d1 := I.optimalSplitDim
      set s₀ := Cslib.DataStructure.Memory.State.init I.encodeAutoFlat
      have hd1_idem : min d1 d = d1 := min_eq_left (min_le_left _ _)
      have hlen_enc : I.encodeAutoFlat.length = 3 + (I.db.length + I.queries.length) * d :=
        I.length_encodeAutoFlat
      have hfr0 : s₀.frontier = 4 + (I.db.length + I.queries.length) * d := by
        simp only [s₀, Cslib.DataStructure.Memory.State.init, hlen_enc]
        omega
      have htbl_pos_d1 : 1 ≤ 3 ^ d1 * 2 ^ (d - d1) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _)
      -- Phase 1: run on-chip `optSplitProg` to obtain `d1 = I.optimalSplitDim`.
      obtain ⟨hopt_safe, hopt_ft⟩ := Internal.optSplitProg_spec (w := w) d I.queries.length s₀
        (by omega)
        (hfit.of_le (by
          dsimp only [PartialMatchInstance.autoWordBound]
          omega))
        (hfit.of_le (by
          have hmul : (I.db.length + I.queries.length + 1) * (d + 2) =
              I.db.length * d + I.queries.length * d +
                2 * I.db.length + 2 * I.queries.length + d + 2 := by ring
          dsimp only [PartialMatchInstance.autoWordBound, d, d1] at hmul ⊢
          omega))
      have hopt_post := hopt_ft.post
      rw [Cslib.WordRAM.Realization.clientResult_width,
        Cslib.WordRAM.Realization.clientState_width] at hopt_post
      -- Phase 2: invoke `splitZetaCoreProg_spec` at the computed split dimension `d1`.
      obtain ⟨hmem_db, hmem_q⟩ := Internal.init_mem_flatBlock [d, I.db.length, I.queries.length]
        I.db I.queries d (fun x r => (x.getD r false).toNat)
        (fun u r => match u.getD r .star with | .zero => 0 | .one => 1 | .star => 2)
      have hspec := splitZetaCoreProg_spec I d1 4 s₀ hfr0 (by decide) hmem_db
        (fun j hj k hk => (hmem_q j hj k hk).trans (by cases I.queries[j].getD k .star <;> rfl))
        (by
          rw [hd1_idem]
          exact hfit)
        (by decide)
      rw [hd1_idem] at hspec
      have hauto_safe : SplitZetaAutoSafe w ⟨d, I.db.length, I.queries.length⟩ s₀ := by
        refine ⟨hfit.of_le (by
          dsimp only [PartialMatchInstance.autoWordBound]
          omega), hopt_safe, ?_⟩
        dsimp only
        rw [hopt_post.1, hopt_post.2]
        exact hspec.1
      refine ⟨hauto_safe, ?_⟩
      unfold splitZetaAutoProg
      eapply Cslib.DataStructure.Memory.FramedTriple.mono (hQ := fun _ _ => id)
      · exact Cslib.DataStructure.Memory.FramedTriple.call_eq hopt_ft (Set.subset_univ _) hspec.2
      · have hd_le := dim_le_splitZeta_table (d := d) (d1 := d1) (min_le_left _ _)
        dsimp only [d, d1] at hd_le ⊢
        omega)
  refine ⟨r, 10 * C₀, prog, hnw, hrf,
    hcomp.mono (fun _ _ => by rw [mul_left_comm, ← mul_assoc]) (fun _ _ h => h)⟩


/-! ## 1. `pmToOV` exactness, dimension bound, and streaming `MultiTapeTM` complexity -/

section DimDoubling

open Turing.MultiTapeTM

private theorem length_pmEmbedPoint (d : ℕ) (x : List Bool) :
    (pmEmbedPoint d x).length = 2 * d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [pmEmbedPoint, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
    rw [ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
      List.length_nil]
    omega

private theorem length_pmEmbedQuery (d : ℕ) (u : List WildcardSym) :
    (pmEmbedQuery d u).length = 2 * d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    unfold pmEmbedQuery at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    cases hs : u.getD d .star <;>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hs, List.length_cons,
        List.length_nil] <;> omega

private theorem orthogonal_append_iff {a₁ a₂ b₁ b₂ : List Bool} (hlen : a₁.length = b₁.length) :
    OV.Orthogonal (a₁ ++ a₂) (b₁ ++ b₂) ↔ OV.Orthogonal a₁ b₁ ∧ OV.Orthogonal a₂ b₂ := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rcases lt_or_ge i a₁.length with hi | hi
      · have hbi : i < b₁.length := hlen ▸ hi
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
          List.getElem?_append_left hbi] using h i
      · left
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
    · have hj := h (a₁.length + j)
      have ha : (a₁ ++ a₂).getD (a₁.length + j) false = a₂.getD j false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]
      have hb : (b₁ ++ b₂).getD (a₁.length + j) false = b₂.getD j false := by
        rw [hlen]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]
      rwa [ha, hb] at hj
  · rintro ⟨h₁, h₂⟩ i
    rcases lt_or_ge i a₁.length with hi | hi
    · have hbi : i < b₁.length := hlen ▸ hi
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
        List.getElem?_append_left hbi] using h₁ i
    · have ha : (a₁ ++ a₂).getD i false = a₂.getD (i - a₁.length) false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]
      have hb : (b₁ ++ b₂).getD i false = b₂.getD (i - a₁.length) false := by
        have hbi : b₁.length ≤ i := hlen ▸ hi
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hbi, hlen]
      rw [ha, hb]
      exact h₂ (i - a₁.length)

private theorem orthogonal_pair_iff (b : Bool) (s : WildcardSym) :
    OV.Orthogonal [!b, b]
      (match s with | .zero => [false, true] | .one => [true, false] | .star => [false, false]) ↔
      (match s with | .zero => b = false | .one => b = true | .star => True) := by
  cases b <;> cases s <;> decide

private theorem orthogonal_pmEmbed_iff_lt (d : ℕ) (x : List Bool) (u : List WildcardSym) :
    OV.Orthogonal (pmEmbedPoint d x) (pmEmbedQuery d u) ↔
      ∀ i < d, match u.getD i .star with
        | .zero => x.getD i false = false
        | .one => x.getD i false = true
        | .star => True := by
  induction d with
  | zero =>
    simp [pmEmbedPoint, pmEmbedQuery, OV.Orthogonal]
  | succ d ih =>
    have hp : pmEmbedPoint (d + 1) x = pmEmbedPoint d x ++ [!x.getD d false, x.getD d false] := by
      simp [pmEmbedPoint, List.range_succ]
    have hq : pmEmbedQuery (d + 1) u = pmEmbedQuery d u ++
        (match u.getD d .star with
          | .zero => [false, true] | .one => [true, false] | .star => [false, false]) := by
      simp only [pmEmbedQuery, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rfl
    rw [hp, hq, orthogonal_append_iff
      ((length_pmEmbedPoint d x).trans (length_pmEmbedQuery d u).symm), orthogonal_pair_iff, ih]
    exact ⟨fun ⟨hpre, hd⟩ i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · exact hpre i h
        · exact hd,
      fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h d (Nat.lt_succ_self d)⟩⟩

/-- **Pointwise exactness of the `2d`-coordinate embedding.** Whenever `u.length ≤ d`, the embedded
vectors `pmEmbedPoint d x` and `pmEmbedQuery d u` are orthogonal iff `MatchesWildcard x u`. -/
theorem orthogonal_pmEmbed_iff {d : ℕ} {x : List Bool} {u : List WildcardSym}
    (hu : u.length ≤ d) :
    OV.Orthogonal (pmEmbedPoint d x) (pmEmbedQuery d u) ↔ MatchesWildcard x u := by
  rw [orthogonal_pmEmbed_iff_lt]
  refine ⟨fun h i hi => h i (lt_of_lt_of_le hi hu), fun h i _ => ?_⟩
  rcases lt_or_ge i u.length with hi | hi
  · exact h i hi
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
    trivial

/-- **Exactness of `pmToOV` for per-query counting (`#PartialMatch = #OV ∘ pmToOV`).** -/
theorem sharpPartialMatch_eq_sharpOV_pmToOV (I : PartialMatchInstance) :
    sharpPartialMatch I = sharpOV (pmToOV I) := by
  simp only [sharpPartialMatch, sharpOV, pmToOV, List.map_map]
  refine List.map_congr_left fun u hu => ?_
  dsimp only [Function.comp_apply]
  have hu_le : u.length ≤ pmDataDim I :=
    (le_listMax (f := List.length) hu).trans (le_max_right _ _)
  rw [List.countP_map]
  refine List.countP_congr fun x _ => ?_
  dsimp only [Function.comp_apply]
  simp only [decide_eq_true_eq]
  exact (orthogonal_pmEmbed_iff hu_le).symm

/-- **Exactness of `pmToOV` for decision membership (`pmToOV I ∈ OV ↔ I ∈ PartialMatch`).** -/
theorem pmToOV_mem_OV_iff (I : PartialMatchInstance) :
    pmToOV I ∈ OV ↔ I ∈ PartialMatch := by
  simp only [OV, PartialMatch, pmToOV, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨u, hu, rfl⟩, horth⟩
    have hu_le : u.length ≤ pmDataDim I :=
      (le_listMax (f := List.length) hu).trans (le_max_right _ _)
    exact ⟨x, hx, u, hu, (orthogonal_pmEmbed_iff hu_le).mp horth⟩
  · rintro ⟨x, hx, u, hu, hm⟩
    have hu_le : u.length ≤ pmDataDim I :=
      (le_listMax (f := List.length) hu).trans (le_max_right _ _)
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨u, hu, rfl⟩, (orthogonal_pmEmbed_iff hu_le).mpr hm⟩

/-- **Dimension bound for `pmToOV`:** `OV.dim (pmToOV I) ≤ 2 * pmEffectiveDim I`. -/
theorem dim_pmToOV_le (I : PartialMatchInstance) :
    OV.dim (pmToOV I) ≤ 2 * pmEffectiveDim I := by
  refine listMax_le fun v hv => ?_
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
    rw [length_pmEmbedPoint]
    exact Nat.mul_le_mul_left 2 (le_max_right _ _)
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    rw [length_pmEmbedQuery]
    exact Nat.mul_le_mul_left 2 (le_max_right _ _)

end DimDoubling

section StreamingTM

open Turing.MultiTapeTM

variable {α : Type}

private theorem foldl_max_eq_max_listMax (f : α → ℕ) (l : List α) (s : ℕ) :
    l.foldl (fun m a => max m (f a)) s = max s (listMax f l) := by
  induction l generalizing s with
  | nil => simp [listMax]
  | cons _ t ih =>
    simp only [List.foldl_cons, listMax, List.map_cons, List.foldr_cons]
    rw [ih, ← max_assoc]
    rfl

private theorem listMax_take_le (f : α → ℕ) (l : List α) (j : ℕ) :
    listMax f (l.take j) ≤ listMax f l :=
  listMax_le fun _ ha => le_listMax (List.mem_of_mem_take ha)

private theorem length_encWildcardSym (s : WildcardSym) : (encWildcardSym s).length = 2 := by
  cases s <;> rfl

private theorem length_encList_encWildcardSym (u : List WildcardSym) :
    (encList encWildcardSym u).length = 5 * u.length := by
  induction u with
  | nil => rfl
  | cons s t ih =>
    simp only [encList_cons, List.length_append, List.length_cons, length_delimit,
      length_encWildcardSym, ih]
    omega

/-- Shared streaming `MultiTapeTM` fold computing `listMax f (proj I)` in unary whenever each
element's encoding has length at most `c * f a` and `f` is polynomial-time computable in unary. -/
private theorem exists_computableInO_listMax_proj {encA : α ↪ List Bool} (f : α → ℕ) (c : ℕ)
    (hc : 1 ≤ c) (hf : ComputableInPolyTime f encA encUnary)
    (henc : ∀ a, (encA a).length ≤ c * f a)
    (proj : PartialMatchInstance → List α)
    (hproj : ComputableInOWithOutput proj encPartialMatchInstance (encList encA)
      (fun I => (encPartialMatchInstance I).length)
      (fun I => (encPartialMatchInstance I).length))
    (hbound : ∀ I, listMax f (proj I) ≤ pmDataDim I) :
    ∃ D : ℕ, ComputableInOWithOutput (fun I => listMax f (proj I)) encPartialMatchInstance encUnary
      (fun I => 2 * (encPartialMatchInstance I).length +
        c ^ D * ((proj I).length + 1) * (pmDataDim I + 1) ^ D)
      (fun I => (encPartialMatchInstance I).length + c ^ D * (pmDataDim I + 1) ^ D) := by
  have hnext : ComputableInPolyTime (fun p : ℕ × α => max p.1 (f p.2))
      (encProd encUnary encA) encUnary :=
    ComputableInPolyTime.unary_max.comp
      (.prod (ComputableInPolyTime.fst _ _) (hf.comp (ComputableInPolyTime.snd _ _)))
  obtain ⟨D, hfold⟩ := ComputableInOWithOutput.streamFold_pair_final
    (encA := encA) (encS := encUnary) (encOut := encUnary)
    hnext (ComputableInPolyTime.of_eq (f := _root_.id) fun _ => rfl)
    (lMax := fun p => p.1 + c * listMax f p.2)
    (fun p j _ => by
      simp only [streamState, encUnary_apply, List.length_replicate, foldl_max_eq_max_listMax]
      have htake := listMax_take_le f p.2 j
      have hmul : listMax f p.2 ≤ c * listMax f p.2 := Nat.le_mul_of_pos_left _ hc
      omega)
    (fun p j hj => by
      have hmem : f p.2[j] ≤ listMax f p.2 := le_listMax (List.getElem_mem hj)
      have h1 := henc p.2[j]
      have h2 : c * f p.2[j] ≤ c * listMax f p.2 := Nat.mul_le_mul_left c hmem
      omega)
  -- Bound the per-step polynomial term `(c * listMax + 1) ^ D ≤ c ^ D * (pmDataDim I + 1) ^ D`.
  have hpow (I : PartialMatchInstance) :
      (0 + c * listMax f (proj I) + 1) ^ D ≤ c ^ D * (pmDataDim I + 1) ^ D := by
    have hle : listMax f (proj I) ≤ pmDataDim I := hbound I
    have hlin : 0 + c * listMax f (proj I) + 1 ≤ c * (pmDataDim I + 1) := by
      have : c * listMax f (proj I) ≤ c * pmDataDim I := Nat.mul_le_mul_left c hle
      have : c * (pmDataDim I + 1) = c * pmDataDim I + c := by ring
      omega
    exact (Nat.pow_le_pow_left hlin D).trans (Nat.mul_pow c (pmDataDim I + 1) D).le
  refine ⟨D, ((hfold.comp ((ComputableInOWithOutput.constZero 0).prod hproj)).of_enc_eq
    fun I => by simp [Function.comp_apply, foldl_max_eq_max_listMax]).mono 1 ?_ ?_⟩
  · intro I
    dsimp only [Function.comp_apply]
    have hmul := Nat.mul_le_mul_left ((proj I).length + 1) (hpow I)
    have hcomm : ((proj I).length + 1) * (c ^ D * (pmDataDim I + 1) ^ D) =
        c ^ D * ((proj I).length + 1) * (pmDataDim I + 1) ^ D := by ring
    omega
  · intro I
    dsimp only [Function.comp_apply]
    have h1 := hpow I
    omega

private theorem computableInPolyTime_pmEmbedPoint :
    ComputableInPolyTime (fun p : ℕ × List Bool => pmEmbedPoint p.1 p.2)
      (encProd encUnary encBits) encBits :=
  ComputableInPolyTime.flatMapToBitsWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _))
    ((ComputableInPolyTime.of_finite (fun b : Bool => [!b, b])).comp
      (ComputableInPolyTime.bitsGetDWithInput
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) false))

private theorem computableInPolyTime_pmEmbedQuery :
    ComputableInPolyTime (fun p : ℕ × List WildcardSym => pmEmbedQuery p.1 p.2)
      (encProd encUnary (encList encWildcardSym)) encBits :=
  ComputableInPolyTime.flatMapToBitsWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _))
    ((ComputableInPolyTime.of_finite fun s : WildcardSym => match s with
      | .zero => [false, true] | .one => [true, false] | .star => [false, false]).comp
      (ComputableInPolyTime.listGetDWithInput
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) .star))

/-- Streaming `MultiTapeTM` computation of `pmDataDim I` in unary. -/
private theorem exists_computableInO_pmDataDim :
    ∃ D₁ D₂ D₃ : ℕ,
      ComputableInOWithOutput pmDataDim encPartialMatchInstance encUnary
        (fun I =>
          (2 * (encPartialMatchInstance I).length +
            1 ^ D₁ * (I.db.length + 1) * (pmDataDim I + 1) ^ D₁) +
          (2 * (encPartialMatchInstance I).length +
            5 ^ D₂ * (I.queries.length + 1) * (pmDataDim I + 1) ^ D₂) +
          ((encProd encUnary encUnary
            (listMax List.length I.db, listMax List.length I.queries)).length + 1) ^ D₃)
        (fun I =>
          ((encPartialMatchInstance I).length + 1 ^ D₁ * (pmDataDim I + 1) ^ D₁) +
          ((encPartialMatchInstance I).length + 5 ^ D₂ * (pmDataDim I + 1) ^ D₂) +
          ((encProd encUnary encUnary
            (listMax List.length I.db, listMax List.length I.queries)).length + 1) ^ D₃) := by
  obtain ⟨D₁, hmax_db⟩ := exists_computableInO_listMax_proj (encA := encBits) List.length 1 le_rfl
    ComputableInPolyTime.length_bits (fun x => by simp) PartialMatchInstance.db
    encPartialMatchInstance_db_inO (fun I => le_max_left _ _)
  obtain ⟨D₂, hmax_q⟩ := exists_computableInO_listMax_proj (encA := encList encWildcardSym)
    List.length 5 (by omega) (ComputableInPolyTime.length_list encWildcardSym)
    (fun u => by rw [length_encList_encWildcardSym]) PartialMatchInstance.queries
    encPartialMatchInstance_queries_inO (fun I => le_max_right _ _)
  obtain ⟨D₃, _, hmax_deg⟩ := ComputableInPolyTime.unary_max.exists_degree
  exact ⟨D₁, D₂, D₃, hmax_deg.inO.comp (hmax_db.prod hmax_q)⟩

private theorem pmToOV_bound_common (D₁ D₂ D₃ D₄ D₅ : ℕ) (I : PartialMatchInstance) :
    (2 * (encPartialMatchInstance I).length +
      1 ^ D₁ * (I.db.length + 1) * (pmDataDim I + 1) ^ D₁) +
      (2 * (encPartialMatchInstance I).length +
        5 ^ D₂ * (I.queries.length + 1) * (pmDataDim I + 1) ^ D₂) +
      ((encProd encUnary encUnary
        (listMax List.length I.db, listMax List.length I.queries)).length + 1) ^ D₃ +
      (encPartialMatchInstance I).length +
      ((encProd encUnary (encList encBits) (pmDataDim I, I.db)).length +
        (I.db.length + 1) * ((encUnary (pmDataDim I)).length +
          listMax (fun x => (encBits x).length) I.db + 1) ^ D₄) +
      ((2 * (encPartialMatchInstance I).length +
        1 ^ D₁ * (I.db.length + 1) * (pmDataDim I + 1) ^ D₁) +
        (2 * (encPartialMatchInstance I).length +
          5 ^ D₂ * (I.queries.length + 1) * (pmDataDim I + 1) ^ D₂) +
        ((encProd encUnary encUnary
          (listMax List.length I.db, listMax List.length I.queries)).length + 1) ^ D₃ +
        (encPartialMatchInstance I).length +
        ((encProd encUnary encWildcardQueries (pmDataDim I, I.queries)).length +
          (I.queries.length + 1) * ((encUnary (pmDataDim I)).length +
            listMax (fun u => (encList encWildcardSym u).length) I.queries + 1) ^ D₅)) ≤
      (20 + (2 * 5 ^ D₂ + 2 * 4 ^ D₃ + 2 ^ D₄ + 6 ^ D₅)) *
        ((encPartialMatchInstance I).length +
          (I.db.length + I.queries.length + 1) *
            (pmDataDim I + 1) ^ (D₁ + D₂ + D₃ + D₄ + D₅ + 1) + 1) := by
  set E := D₁ + D₂ + D₃ + D₄ + D₅ + 1
  set K := 20 + (2 * 5 ^ D₂ + 2 * 4 ^ D₃ + 2 ^ D₄ + 6 ^ D₅)
  set P := (pmDataDim I + 1) ^ E
  set N1 := I.db.length + I.queries.length + 1
  set L := (encPartialMatchInstance I).length
  have hN_ge : 1 ≤ N1 := Nat.succ_pos _
  have hpow_le {k : ℕ} (hk : k ≤ E) : (pmDataDim I + 1) ^ k ≤ P :=
    Nat.pow_le_pow_right (Nat.succ_pos _) hk
  -- Bound each polynomial stage term against `c ^ k * (N1 * P)`.
  have hpair_max :
      (encProd encUnary encUnary (listMax List.length I.db, listMax List.length I.queries)).length +
        1 ≤ 4 * (pmDataDim I + 1) := by
    rw [length_encProd]
    simp only [encUnary_apply, List.length_replicate]
    have h1 : listMax List.length I.db ≤ pmDataDim I := le_max_left _ _
    have h2 : listMax List.length I.queries ≤ pmDataDim I := le_max_right _ _
    omega
  have hlmax_db : listMax (fun x => (encBits x).length) I.db ≤ pmDataDim I :=
    listMax_le fun _ hx => (le_listMax (f := List.length) hx).trans (le_max_left _ _)
  have hlmax_q : listMax (fun u => (encList encWildcardSym u).length) I.queries ≤ 5 * pmDataDim I :=
    listMax_le fun u hu => by
      rw [length_encList_encWildcardSym]
      exact Nat.mul_le_mul_left 5 ((le_listMax (f := List.length) hu).trans (le_max_right _ _))
  have hmul_pow {c k m n : ℕ} (hk : k ≤ E) (hm : m ≤ N1) (hn : n ≤ c * (pmDataDim I + 1)) :
      m * n ^ k ≤ c ^ k * (N1 * P) := by
    have hpow : n ^ k ≤ c ^ k * P := by
      calc n ^ k ≤ (c * (pmDataDim I + 1)) ^ k := Nat.pow_le_pow_left hn k
        _ = c ^ k * (pmDataDim I + 1) ^ k := Nat.mul_pow _ _ _
        _ ≤ c ^ k * P := Nat.mul_le_mul_left _ (hpow_le hk)
    calc m * n ^ k ≤ N1 * (c ^ k * P) := Nat.mul_le_mul hm hpow
      _ = c ^ k * (N1 * P) := by ring
  have hp1 : 1 ^ D₁ * (I.db.length + 1) * (pmDataDim I + 1) ^ D₁ ≤ N1 * P := by
    rw [one_pow, one_mul]
    exact Nat.mul_le_mul (by omega) (hpow_le (by omega))
  have hp2 : 5 ^ D₂ * (I.queries.length + 1) * (pmDataDim I + 1) ^ D₂ ≤ 5 ^ D₂ * (N1 * P) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (hpow_le (by omega)))
  have hp3 : ((encProd encUnary encUnary
        (listMax List.length I.db, listMax List.length I.queries)).length + 1) ^ D₃ ≤
      4 ^ D₃ * (N1 * P) := by
    simpa only [one_mul] using
      hmul_pow (c := 4) (k := D₃) (m := 1) (by omega) hN_ge hpair_max
  have hp4 : (I.db.length + 1) * ((encUnary (pmDataDim I)).length +
        listMax (fun x => (encBits x).length) I.db + 1) ^ D₄ ≤ 2 ^ D₄ * (N1 * P) := by
    simp only [encUnary_apply, List.length_replicate]
    exact hmul_pow (c := 2) (by omega) (by omega) (by omega)
  have hp5 : (I.queries.length + 1) * ((encUnary (pmDataDim I)).length +
        listMax (fun u => (encList encWildcardSym u).length) I.queries + 1) ^ D₅ ≤
      6 ^ D₅ * (N1 * P) := by
    simp only [encUnary_apply, List.length_replicate]
    exact hmul_pow (c := 6) (by omega) (by omega) (by omega)
  -- Bound the two intermediate `(pmDataDim I, list)` product encodings.
  have hd_le : pmDataDim I + 1 ≤ N1 * P :=
    (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left P hN_ge)
  have hpair_len {β : Type} (encB : β ↪ List Bool) (b : β) (hb : (encB b).length ≤ L) :
      (encProd encUnary encB (pmDataDim I, b)).length ≤ 2 * (N1 * P) + L := by
    rw [length_encProd]
    simp only [encUnary_apply, List.length_replicate]
    linarith
  have hdb_len := hpair_len (encList encBits) I.db (encPartialMatchInstance_db_length_le I)
  have hq_len := hpair_len encWildcardQueries I.queries
    (encPartialMatchInstance_queries_length_le I)
  have hK_L : 20 * L ≤ K * L := Nat.mul_le_mul_right L (Nat.le_add_right 20 _)
  have hK_exp : K * (L + N1 * P + 1) =
      K * L + 20 * (N1 * P) + 2 * (5 ^ D₂ * (N1 * P)) + 2 * (4 ^ D₃ * (N1 * P)) +
        2 ^ D₄ * (N1 * P) + 6 ^ D₅ * (N1 * P) +
        (20 + 2 * 5 ^ D₂ + 2 * 4 ^ D₃ + 2 ^ D₄ + 6 ^ D₅) := by
    dsimp [K]
    ring
  rw [hK_exp]
  linarith only [hp1, hp2, hp3, hp4, hp5, hdb_len, hq_len, hK_L, Nat.zero_le L,
    Nat.zero_le (N1 * P), Nat.zero_le (20 + 2 * 5 ^ D₂ + 2 * 4 ^ D₃ + 2 ^ D₄ + 6 ^ D₅)]

/-- **Streaming `MultiTapeTM` complexity of `pmToOV`:** computable in time and space
`O(|encPartialMatchInstance I| + (|I.db| + |I.queries| + 1) · (pmDataDim I + 1) ^ e)`. -/
theorem exists_computableInO_pmToOV :
    ∃ e : ℕ, ComputableInOWithOutput pmToOV encPartialMatchInstance encOV
      (fun I => (encPartialMatchInstance I).length +
        (I.db.length + I.queries.length + 1) * (pmDataDim I + 1) ^ e)
      (fun I => (encPartialMatchInstance I).length +
        (I.db.length + I.queries.length + 1) * (pmDataDim I + 1) ^ e) := by
  obtain ⟨D₁, D₂, D₃, hdim_raw⟩ := exists_computableInO_pmDataDim
  obtain ⟨D₄, hmap_db⟩ := computableInO_streamMapWith _ computableInPolyTime_pmEmbedPoint
  obtain ⟨D₅, hmap_q⟩ := computableInO_streamMapWith _ computableInPolyTime_pmEmbedQuery
  have hout_db := hmap_db.comp (hdim_raw.prod encPartialMatchInstance_db_inO)
  have hout_q := hmap_q.comp (hdim_raw.prod encPartialMatchInstance_queries_inO)
  have hfull := encOV_mk_inO hout_db hout_q
  let E := D₁ + D₂ + D₃ + D₄ + D₅ + 1
  let K := 20 + (2 * 5 ^ D₂ + 2 * 4 ^ D₃ + 2 ^ D₄ + 6 ^ D₅)
  refine ⟨E, hfull.mono K (pmToOV_bound_common D₁ D₂ D₃ D₄ D₅) fun I => ?_⟩
  refine le_trans ?_ (pmToOV_bound_common D₁ D₂ D₃ D₄ D₅ I)
  dsimp only [Function.comp_apply, encWildcardQueries, pmDataDim]
  have h1 : 1 ^ D₁ * (max (listMax List.length I.db) (listMax List.length I.queries) + 1) ^ D₁ ≤
      1 ^ D₁ * (I.db.length + 1) *
        (max (listMax List.length I.db) (listMax List.length I.queries) + 1) ^ D₁ := by
    rw [one_pow, one_mul, one_mul]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h2 : 5 ^ D₂ * (max (listMax List.length I.db) (listMax List.length I.queries) + 1) ^ D₂ ≤
      5 ^ D₂ * (I.queries.length + 1) *
        (max (listMax List.length I.db) (listMax List.length I.queries) + 1) ^ D₂ := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  linarith

end StreamingTM

/-! ## 2. Quantitative subquadratic bounds -/

section QuantitativeBounds

/-- **Quantitative subquadratic runtime bound at `optimalSplitDim`:** whenever
`(pmEffectiveDim I : ℝ) ≤ c * Real.logb 2 ((I.db.length + I.queries.length + 2 : ℕ) : ℝ)`, the
optimal-split work factor is at most `6 * (pmEffectiveDim I + 2) * ⌈N ^ max 1 (1 + c - log_3 2)⌉₊`
where `N = |I.db| + |I.queries| + 2`. -/
theorem splitZeta_optimal_time_le_rpow (I : PartialMatchInstance) {c : ℝ}
    (hd : (pmEffectiveDim I : ℝ) ≤
      c * Real.logb 2 ((I.db.length + I.queries.length + 2 : ℕ) : ℝ)) :
    I.db.length * (pmEffectiveDim I + 1) +
        (I.optimalSplitDim + 1) * 3 ^ I.optimalSplitDim *
          2 ^ (pmEffectiveDim I - I.optimalSplitDim) +
        I.queries.length *
          (pmEffectiveDim I + 2 ^ (pmEffectiveDim I - I.optimalSplitDim) + 1) + 1 ≤
      6 * (pmEffectiveDim I + 2) *
        ⌈((I.db.length + I.queries.length + 2 : ℕ) : ℝ) ^
          max (1 : ℝ) (1 + c - Real.logb 3 2)⌉₊ := by
  set d := pmEffectiveDim I
  set q := I.queries.length
  set n := I.db.length
  set d1 := I.optimalSplitDim
  set N := n + q + 2
  set α : ℝ := max (1 : ℝ) (1 + c - Real.logb 3 2)
  set M : ℕ := ⌈(N : ℝ) ^ α⌉₊
  have hN_ge2 : 2 ≤ N := by omega
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hd1_le_d : d1 ≤ d := min_le_left _ _
  have hd1_le_log : d1 ≤ Nat.log 3 (max 1 q) := min_le_right _ _
  have hN_le_M : N ≤ M := Internal.nat_le_ceil_rpow_of_one_le (by omega) (le_max_left _ _)
  -- Phase 1: bound `(3 / 2) ^ d1 ≤ N ^ (1 - log_3 2)` and `3 ^ d1 * 2 ^ (d - d1) ≤ M`.
  have h2d_le : ((2 ^ d : ℕ) : ℝ) ≤ (N : ℝ) ^ c := Internal.two_pow_le_rpow_of_le_logb hN_ge2 hd
  have h3d1_le_N : 3 ^ d1 ≤ N := by
    have hmax_pos : max 1 q ≠ 0 := by positivity
    calc 3 ^ d1 ≤ 3 ^ Nat.log 3 (max 1 q) := Nat.pow_le_pow_right (by norm_num) hd1_le_log
      _ ≤ max 1 q := Nat.pow_log_le_self 3 hmax_pos
      _ ≤ N := by omega
  have hlog32_le_one : Real.logb 3 2 ≤ 1 := by
    calc Real.logb 3 2 ≤ Real.logb 3 3 :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      _ = 1 := Real.logb_self_eq_one (by norm_num)
  have h3_div_2 : (3 : ℝ) / 2 = (3 : ℝ) ^ (1 - Real.logb 3 2) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one,
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  have hratio_le : ((3 : ℝ) / 2) ^ d1 ≤ (N : ℝ) ^ (1 - Real.logb 3 2) := by
    calc ((3 : ℝ) / 2) ^ d1 = ((3 : ℝ) ^ (1 - Real.logb 3 2)) ^ (d1 : ℝ) := by
          rw [h3_div_2, Real.rpow_natCast]
      _ = ((3 : ℝ) ^ (d1 : ℝ)) ^ (1 - Real.logb 3 2) := by
          rw [← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num)]
      _ = ((3 ^ d1 : ℕ) : ℝ) ^ (1 - Real.logb 3 2) := by
          rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (N : ℝ) ^ (1 - Real.logb 3 2) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast h3d1_le_N) (by linarith)
  have htbl_le_M : 3 ^ d1 * 2 ^ (d - d1) ≤ M := by
    have hsplit : ((3 ^ d1 * 2 ^ (d - d1) : ℕ) : ℝ) = ((2 ^ d : ℕ) : ℝ) * ((3 : ℝ) / 2) ^ d1 := by
      have hd_eq : (2 : ℝ) ^ d = (2 : ℝ) ^ d1 * (2 : ℝ) ^ (d - d1) := by
        rw [← pow_add, Nat.add_sub_of_le hd1_le_d]
      push_cast
      rw [hd_eq, div_pow]
      have h2ne : ((2 : ℝ) ^ d1) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h2ne]
    have hreal : ((3 ^ d1 * 2 ^ (d - d1) : ℕ) : ℝ) ≤ (N : ℝ) ^ α := by
      calc ((3 ^ d1 * 2 ^ (d - d1) : ℕ) : ℝ)
          = ((2 ^ d : ℕ) : ℝ) * ((3 : ℝ) / 2) ^ d1 := hsplit
        _ ≤ (N : ℝ) ^ c * (N : ℝ) ^ (1 - Real.logb 3 2) :=
            mul_le_mul h2d_le hratio_le (by positivity) (by positivity)
        _ = (N : ℝ) ^ (1 + c - Real.logb 3 2) := by
            rw [← Real.rpow_add hN_pos]
            congr 1
            ring
        _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hN_one (le_max_right _ _)
    exact Nat.cast_le.mp (hreal.trans (Nat.le_ceil _))
  -- Phase 2: bound query completions `q * 2 ^ (d - d1) ≤ 3 * M`.
  have hq_pow_le : q * 2 ^ (d - d1) ≤ 3 * M := by
    rcases le_or_gt d (Nat.log 3 (max 1 q)) with hle | hgt
    · have hd1_eq : d1 = d := min_eq_left hle
      rw [hd1_eq, Nat.sub_self, pow_zero, mul_one]
      omega
    · have hd1_eq : d1 = Nat.log 3 (max 1 q) := min_eq_right hgt.le
      have hlt3 : max 1 q < 3 ^ (d1 + 1) := by
        rw [hd1_eq]
        exact Nat.lt_pow_succ_log_self (by decide) (max 1 q)
      have hq_le_3 : q ≤ 3 * 3 ^ d1 := by
        have : 3 ^ (d1 + 1) = 3 * 3 ^ d1 := by ring
        omega
      calc q * 2 ^ (d - d1) ≤ (3 * 3 ^ d1) * 2 ^ (d - d1) := Nat.mul_le_mul_right _ hq_le_3
        _ = 3 * (3 ^ d1 * 2 ^ (d - d1)) := by ring
        _ ≤ 3 * M := Nat.mul_le_mul_left 3 htbl_le_M
  -- Phase 3: assemble database scan, ternary table, and query-expansion terms.
  have hlin : n * (d + 1) + q * (d + 1) + 1 ≤ (d + 2) * M := by
    have h1 : (n + q + 2) * (d + 1) ≤ M * (d + 1) := Nat.mul_le_mul_right _ hN_le_M
    have h2 : M * (d + 1) ≤ (d + 2) * M := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right M (by omega)
    have h3 : (n + q + 2) * (d + 1) = n * (d + 1) + q * (d + 1) + 2 * d + 2 := by ring
    omega
  have htbl_mul : (d1 + 1) * (3 ^ d1 * 2 ^ (d - d1)) ≤ (d + 2) * M :=
    Nat.mul_le_mul (by omega) htbl_le_M
  have hq_mul : q * 2 ^ (d - d1) ≤ 3 * (d + 2) * M := by
    have h1 : 3 * M ≤ 3 * (d + 2) * M := by
      rw [Nat.mul_right_comm]
      exact Nat.le_mul_of_pos_right (3 * M) (by omega)
    exact hq_pow_le.trans h1
  have hq_exp : q * (d + 2 ^ (d - d1) + 1) = q * (d + 1) + q * 2 ^ (d - d1) := by ring
  have htbl_assoc : (d1 + 1) * 3 ^ d1 * 2 ^ (d - d1) = (d1 + 1) * (3 ^ d1 * 2 ^ (d - d1)) :=
    Nat.mul_assoc _ _ _
  have h6 : 6 * (d + 2) * M = (d + 2) * M + (d + 2) * M + 3 * (d + 2) * M + (d + 2) * M := by ring
  omega

/-- **Strict subquadraticity threshold (`c < log_3 6 ≈ 1.63093`):** for every dimension constant
`c < Real.logb 3 6`, the split-zeta exponent `max 1 (1 + c - Real.logb 3 2)` is strictly below
`2`. -/
theorem splitZeta_exponent_lt_two {c : ℝ} (hc : c < Real.logb 3 6) :
    max (1 : ℝ) (1 + c - Real.logb 3 2) < 2 := by
  have hlog6 : Real.logb 3 6 = 1 + Real.logb 3 2 := by
    calc Real.logb 3 6 = Real.logb 3 (3 * 2) := by norm_num
      _ = Real.logb 3 3 + Real.logb 3 2 := Real.logb_mul (by norm_num) (by norm_num)
      _ = 1 + Real.logb 3 2 := by rw [Real.logb_self_eq_one (by norm_num)]
  exact max_lt (by norm_num) (by linarith)

end QuantitativeBounds

end Cslib.Algorithms.WordRAM.OrthogonalVectors
