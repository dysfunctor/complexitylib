/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.CellProbe.Randomized.ObliviousSequence
public import CslibFrontier.DataStructure.PrefixSums.CellProbe.LowerBound
public import CslibFrontier.DataStructure.PrefixSums.Spec
public import CslibFrontier.Foundations.Data.Nat.Radix.Reversal

import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Nat.Radix
import CslibFrontier.Probability.Minimax
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Amortized and Las Vegas randomized Fredman–Saks lower bounds for dynamic prefix parity

This module extends `CslibFrontier/DataStructure/PrefixSums/CellProbe/LowerBound.lean` with the
**Fredman–Saks (1989)** trade-off `t_q = Ω(log n / log (t_u (w + 1)))` [FredmanSaks1989] for:

1. **Deterministic schemes with amortized updates**: step-indexed schemes
   `D : Cslib.CellProbe.IndexedScheme Op Result S w` bounded only in total (amortized) update probes
   across the update sequence rather than worst-case per-update depth.
2. **Las Vegas (zero-error) randomized schemes** (`Cslib.CellProbe.Randomized.Scheme`): via
   cell-probe Yao averaging (`Cslib.CellProbe.Randomized.Scheme.runSeq_eq_indexedSchemeLaw_bind`,
   [Yao1977]) with simultaneous two-budget coin fixing on update and query probes.
3. **Certified `PrefixSums.spec (ZMod 2)` implementations**: bridges to deterministic
   `DataStructure.CellProbe.StateTransitionImpl`, randomized
   `DataStructure.CellProbe.Randomized.StateTransitionImpl`, and `ObliviousSequenceImpl`.

## Main definitions

* `Cslib.DataStructure.PrefixSums.CellProbe.FSInput`: bit-assignment inputs for the `β ^ L`-step
  amortized chronogram sequence.
* `Cslib.DataStructure.PrefixSums.CellProbe.fsUpdates`, `fsPrefix`, `fsQueryIdx`, `fsFullSeq`,
  `fsAnswer`: the bit-reversed update sequence, prefixes, query indices, and target parity answers.
* `Cslib.DataStructure.PrefixSums.CellProbe.FSAnswersOn`: pointwise correctness on a single
  `(t, X, q)` chronogram instance.
* `Cslib.DataStructure.PrefixSums.CellProbe.AnswersQueriesRandomized`: zero-error (Las Vegas)
  correctness for a randomized cell-probe scheme on dynamic prefix parity.

## Main results

* `Cslib.DataStructure.PrefixSums.CellProbe.card_fs_mul_le_sum_probes` and `le_mul_of_amortized`:
  sum-form and probe-depth amortized Fredman–Saks bounds for step-indexed deterministic schemes.
* `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_amortized` and `log_le_of_amortized_word`:
  logarithmic amortized Fredman–Saks lower bounds on `Op n`.
* `Cslib.DataStructure.PrefixSums.CellProbe.le_mul_expectedProbes_of_randomized`,
  `log_le_of_randomized`, and `log_le_of_randomized_word`: Las Vegas randomized Fredman–Saks lower
  bounds via two-budget Yao averaging [Yao1977].
* `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_prefixSums_det_stateTransitionImpl`,
  `log_le_of_prefixSums_rand_stateTransitionImpl`, and
  `log_le_of_prefixSums_obliviousSequenceImpl`: bridges to certified `PrefixSums.spec (ZMod 2)`
  implementations.

## Scope

* **Initial potential inside the logarithm base:** the logarithmic lower bounds fold `initPot`
  (or `C.initPotential`) additively into the update cost `initPot + tu` inside the base
  `β = max 32 (32 * (initPot + tu) * ((c + 1) * w + 1))` (and `64 * (initPot + tu) * ...` in the
  randomized case), via the coarse bound `initPot ≤ β ^ L * initPot`. Consequently, the full
  asymptotic trade-off `t_q = Ω(log n / log (t_u (w + 1)))` applies when `initPot = O(tu)` (in
  particular `initPot = 0`), whereas `initPot = Θ(n)` makes `Nat.log β n` degenerate.
* **Query-probe hypotheses:** the randomized logarithmic bounds assume expected query probes
  `P.expectedStepProbes ops (.query i) ≤ tq` (or `P.expectedStepProbes ops (.sum len) ≤ tq`),
  averaged over `P.init` and all internal coins of `ops` and the query, after every update-only
  sequence `ops` (rather than worst-case over arbitrary or unreachable memories). Likewise, the
  deterministic amortized bounds assume query probes are bounded on memories reachable after
  update-only sequences `(D.runSeq ops).2` / `(P.runSeq ops).2`.

## References

* [M. L. Fredman and M. E. Saks, *The cell probe complexity of dynamic data
  structures*][FredmanSaks1989]
* [A. C.-C. Yao, *Probabilistic Computations: Toward a Unified Measure of Complexity*][Yao1977]
-/

public section

namespace Cslib.DataStructure.PrefixSums.CellProbe

open Finset Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.PrefixSums Cslib.Radix
open scoped ENNReal

/-! ### Base-`β` digit reversal and prefix decomposition -/

/-- Digit `k < L` from most-significant to least-significant in base `β`
(weight `β ^ (L - 1 - k)`). -/
private abbrev baseDigit (β L t k : ℕ) : ℕ :=
  Cslib.Radix.digit β t (L - 1 - k)

/-- Cumulative prefix offset before digit `k` of `t` in `L` base-`β` digits. -/
private def segStartIdx (β L t k : ℕ) : ℕ :=
  (t / β ^ (L - k)) * β ^ (L - k)

private theorem segStartIdx_zero {β L t : ℕ} (ht : t < β ^ L) : segStartIdx β L t 0 = 0 := by
  simp [segStartIdx, Nat.div_eq_of_lt ht]

private theorem segStartIdx_eq_self {β L t : ℕ} : segStartIdx β L t L = t := by
  simp [segStartIdx]

private theorem segStartIdx_succ {β L t k : ℕ} (hk : k < L) :
    segStartIdx β L t (k + 1) =
      segStartIdx β L t k + baseDigit β L t k * β ^ (L - 1 - k) := by
  unfold segStartIdx
  rw [baseDigit, Cslib.Radix.digit_eq_div_pow_mod]
  have hL : L - k = (L - 1 - k) + 1 := by omega
  have hpow : β ^ (L - k) = β ^ (L - 1 - k) * β := by rw [hL, pow_succ]
  have h2 : L - (k + 1) = L - 1 - k := by omega
  set q := t / β ^ (L - 1 - k)
  have hq : t / β ^ (L - k) = q / β := by
    rw [hpow, ← Nat.div_div_eq_div_mul]
  have hdm : β * (q / β) + q % β = q := Nat.div_add_mod q β
  rw [h2, hq, hpow]
  calc q * β ^ (L - 1 - k) = (β * (q / β) + q % β) * β ^ (L - 1 - k) := by rw [hdm]
    _ = (q / β) * (β ^ (L - 1 - k) * β) + (q % β) * β ^ (L - 1 - k) := by ring

private theorem segStartIdx_mono {β L t : ℕ} {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ L) :
    segStartIdx β L t k₁ ≤ segStartIdx β L t k₂ := by
  induction hk₁ with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact (ih (by omega)).trans (by rw [segStartIdx_succ (by omega)]; omega)

private theorem segStartIdx_le {β L t k : ℕ} (hk : k ≤ L) :
    segStartIdx β L t k ≤ t := by
  simpa [segStartIdx_eq_self] using segStartIdx_mono hk le_rfl

/-! ### Amortized chronogram hard instance on `Op n` -/

/-- Inputs for the `β ^ L`-step amortized Fredman–Saks sequence. -/
abbrev FSInput (β L : ℕ) : Type := Fin (β ^ L) → ZMod 2

section HardSeq

variable {β L n : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n)

/-- Full `β ^ L`-update sequence writing `X s` at `rev β L s`. -/
def fsUpdates (X : FSInput β L) : List (Op n) :=
  List.ofFn fun s : Fin (β ^ L) =>
    Op.update ⟨rev β L s, (rev_lt hβ L s).trans_le hn⟩ (X s)

/-- Prefix of `fsUpdates` of length `t < β ^ L`. -/
def fsPrefix (X : FSInput β L) (t : Fin (β ^ L)) : List (Op n) :=
  (fsUpdates hβ hn X).take t.val

/-- Epoch `k < L` of `fsPrefix X t`: slice `[segStartIdx β L t k, segStartIdx β L t (k + 1))`. -/
private def fsSeg (X : FSInput β L) (t : Fin (β ^ L)) (k : ℕ) : List (Op n) :=
  if k < L then
    ((fsUpdates hβ hn X).drop (segStartIdx β L t.val k)).take
      (baseDigit β L t.val k * β ^ (L - 1 - k))
  else []

/-- Query index for `q < β ^ L`. -/
def fsQueryIdx (q : Fin (β ^ L)) : Fin n :=
  ⟨q.val, q.isLt.trans_le hn⟩

/-- Sequence of prefix updates followed by a single query at `q`. -/
def fsFullSeq (X : FSInput β L) (t q : Fin (β ^ L)) : List (Op n) :=
  fsPrefix hβ hn X t ++ [.query (fsQueryIdx hn q)]

/-- Answer to query `q` after running the first `t` updates of `X`. -/
@[expose] def fsAnswer (t : Fin (β ^ L)) (X : FSInput β L) (q : Fin (β ^ L)) : ZMod 2 :=
  ∑ s : Fin (β ^ L), if s.val < t.val ∧ rev β L s.val ≤ q.val then X s else 0

@[simp]
theorem length_fsUpdates (X : FSInput β L) : (fsUpdates hβ hn X).length = β ^ L := by
  simp [fsUpdates]

@[simp]
theorem length_fsPrefix (X : FSInput β L) (t : Fin (β ^ L)) :
    (fsPrefix hβ hn X t).length = t.val := by
  simp [fsPrefix, length_fsUpdates]

@[simp]
theorem length_fsFullSeq (X : FSInput β L) (t q : Fin (β ^ L)) :
    (fsFullSeq hβ hn X t q).length = t.val + 1 := by
  simp [fsFullSeq]

private theorem flatMap_fsSeg_take_eq (X : FSInput β L) (t : Fin (β ^ L)) {k' : ℕ} (hk' : k' ≤ L) :
    (List.range k').flatMap (fsSeg hβ hn X t) =
      (fsUpdates hβ hn X).take (segStartIdx β L t.val k') := by
  induction k' with
  | zero => simp [segStartIdx_zero t.isLt]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih (by omega)]
    unfold fsSeg
    rw [ite_eq_left (show k < L by omega), ← List.take_add, ← segStartIdx_succ (by omega)]

private theorem flatMap_fsSeg_eq_fsPrefix (X : FSInput β L) (t : Fin (β ^ L)) :
    (List.range L).flatMap (fsSeg hβ hn X t) = fsPrefix hβ hn X t := by
  rw [flatMap_fsSeg_take_eq hβ hn X t le_rfl, segStartIdx_eq_self]
  rfl

private theorem update_mem_fsPrefix_iff {X : FSInput β L} {t : Fin (β ^ L)} {i : Fin n}
    {b : ZMod 2} :
    Op.update i b ∈ fsPrefix hβ hn X t ↔
      ∃ s : Fin (β ^ L), s.val < t.val ∧ i.val = rev β L s.val ∧ b = X s := by
  unfold fsPrefix fsUpdates
  rw [List.mem_take_iff_getElem]
  simp only [List.length_ofFn, Nat.min_eq_left t.isLt.le, List.getElem_ofFn, Op.update.injEq,
    Fin.ext_iff]
  constructor
  · rintro ⟨m, hm, hi, hb⟩
    exact ⟨⟨m, hm.trans t.isLt⟩, hm, hi.symm, hb.symm⟩
  · rintro ⟨s, hs, hi, hb⟩
    exact ⟨s.val, hs, hi.symm, hb.symm⟩

private theorem arrayOf_fsPrefix_apply (X : FSInput β L) (t : Fin (β ^ L)) (i : Fin n) :
    arrayOf (fsPrefix hβ hn X t) i =
      if _ : i.val < β ^ L ∧ rev β L i.val < t.val then
        X ⟨rev β L i.val, rev_lt hβ L _⟩
      else 0 := by
  by_cases hi : i.val < β ^ L ∧ rev β L i.val < t.val
  · set s : Fin (β ^ L) := ⟨rev β L i.val, rev_lt hβ L _⟩
    have hmem : Op.update i (X s) ∈ fsPrefix hβ hn X t :=
      (update_mem_fsPrefix_iff hβ hn).mpr ⟨s, hi.2, (rev_involutive hβ hi.1).symm, rfl⟩
    have huniq : ∀ b, Op.update i b ∈ fsPrefix hβ hn X t → b = X s := by
      intro b hb
      obtain ⟨s', _, his', rfl⟩ := (update_mem_fsPrefix_iff hβ hn).mp hb
      have hs_eq : s' = s := Fin.ext (by
        have := congrArg (rev β L) his'
        simpa only [rev_involutive hβ s'.isLt, s] using this.symm)
      rw [hs_eq]
    unfold arrayOf
    rw [foldl_applyOp_apply _ _ _ (X s) huniq, ite_eq_left ⟨X s, hmem⟩, dite_eq_left hi]
  · have hno : ∀ b, Op.update i b ∉ fsPrefix hβ hn X t := by
      intro b hb
      obtain ⟨s', hs', his', -⟩ := (update_mem_fsPrefix_iff hβ hn).mp hb
      apply hi
      refine ⟨his' ▸ rev_lt hβ L s'.val, ?_⟩
      rw [his', rev_involutive hβ s'.isLt]
      exact hs'
    unfold arrayOf
    rw [foldl_applyOp_apply _ _ _ 0 fun b hb => absurd hb (hno b)]
    simp [hno, dite_eq_right hi]

theorem prefixParity_fsPrefix (X : FSInput β L) (t q : Fin (β ^ L)) :
    prefixParity (arrayOf (fsPrefix hβ hn X t)) (fsQueryIdx hn q) = fsAnswer t X q := by
  rw [prefixParity, fsAnswer]
  have h1 : ∑ k ∈ Iic (fsQueryIdx hn q), arrayOf (fsPrefix hβ hn X t) k =
      ∑ k ∈ range (q.val + 1),
        if h : rev β L k < t.val then X ⟨rev β L k, rev_lt hβ L k⟩ else 0 := by
    change prefixParity (arrayOf (fsPrefix hβ hn X t)) (fsQueryIdx hn q) = _
    rw [prefixParity_eq_sum_range]
    refine sum_congr rfl fun k hk => ?_
    have hk_lt : k < β ^ L := (mem_range.mp hk).trans_le q.isLt
    have hkn : k < n := hk_lt.trans_le hn
    rw [dite_eq_left hkn, arrayOf_fsPrefix_apply hβ hn X t ⟨k, hkn⟩]
    simp only [hk_lt, true_and]
  rw [h1]
  refine sum_bij_ne_zero (fun k hk _ => ⟨rev β L k, rev_lt hβ L k⟩)
    (fun k hk _ => mem_univ _)
    (fun k₁ hk₁ _ k₂ hk₂ _ heq =>
      rev_injOn hβ ((mem_range.mp hk₁).trans_le q.isLt)
        ((mem_range.mp hk₂).trans_le q.isLt) (congrArg Fin.val heq))
    (fun s _ hs => by
      simp only [ne_eq, ite_eq_right_iff, not_forall] at hs
      rcases hs with ⟨⟨hst, hsq⟩, hne⟩
      refine ⟨rev β L s.val, mem_range.mpr (Nat.lt_succ_of_le hsq), ?_, ?_⟩
      · have hst' : rev β L (rev β L s.val) < t.val := by
          simpa only [rev_involutive hβ s.isLt] using hst
        rw [dite_eq_left hst']
        simpa only [rev_involutive hβ s.isLt] using hne
      · exact Fin.ext (rev_involutive hβ s.isLt))
    (fun k hk _ => by
      have hk_lt : k < β ^ L := (mem_range.mp hk).trans_le q.isLt
      have hinv : rev β L (rev β L k) = k := rev_involutive hβ hk_lt
      by_cases hrev : rev β L k < t.val
      · simp [hrev, hinv, Nat.lt_succ_iff.mp (mem_range.mp hk)]
      · simp [hrev])

end HardSeq

/-! ### Child-block probe accounting and amortized segment reindexing -/

section Encoding

variable {β L n S w : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n) (D : IndexedScheme (Op n) Result S w)

/-- Probes made by `D` inside `[b * len, (b + 1) * len)` while executing `ops`. -/
private def childProbes (ops : List (Op n)) (b len : ℕ) : ℕ :=
  D.probesInterval (b * len) (D.runInterval 0 D.init (ops.take (b * len))).2
    ((ops.drop (b * len)).take len)

private theorem probesInterval_take_le (t₀ : ℕ) (m : Mem S w) (ops : List (Op n)) (a : ℕ) :
    D.probesInterval t₀ m (ops.take a) ≤ D.probesInterval t₀ m ops := by
  conv_rhs => rw [← List.take_append_drop a ops]
  rw [D.probesInterval_append]
  exact Nat.le_add_right _ _

private theorem sum_childProbes_eq_seqProbes (ops : List (Op n)) {m len : ℕ}
    (hlen : ops.length = m * len) :
    ∑ b ∈ range m, childProbes D ops b len = D.seqProbes ops := by
  have hgen : ∀ r ≤ m, ∑ b ∈ range r, childProbes D ops b len =
      D.probesInterval 0 D.init (ops.take (r * len)) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, ih (by omega), Nat.succ_mul]
      have hlen_r : (ops.take (r * len)).length = r * len := by
        rw [List.length_take, hlen]
        exact Nat.min_eq_left (Nat.mul_le_mul_right len (by omega))
      conv_rhs => rw [List.take_add]
      rw [D.probesInterval_append, zero_add, hlen_r]
      rfl
  rw [hgen m le_rfl, ← hlen, List.take_length]
  rfl

private theorem sum_div_childProbes_eq {a : ℕ} (ha : 0 < a) (m : ℕ) (f : ℕ → ℕ) :
    ∑ t ∈ range (m * a), f (t / a) = a * ∑ b ∈ range m, f b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    have hconst : ∀ i ∈ range a, f ((m * a + i) / a) = f m := fun i hi => by
      rw [add_comm, Nat.add_mul_div_right _ _ ha, Nat.div_eq_of_lt (mem_range.mp hi), zero_add]
    rw [sum_congr rfl hconst, sum_const, card_range, smul_eq_mul]

private theorem laterCells_subset_probedCellsInterval_drop (seg : ℕ → List (Op n))
    (t₀ : ℕ) (m₀ : Mem S w) (L k : ℕ) :
    D.laterCells seg t₀ m₀ L k ⊆
      D.probedCellsInterval (IndexedScheme.segStart seg t₀ (k + 1))
        (D.segMem seg t₀ m₀ (k + 1)) (((List.range L).drop (k + 1)).flatMap seg) := by
  induction L with
  | zero =>
    simp [IndexedScheme.laterCells]
  | succ M ih =>
    by_cases hM : k < M
    · have hI : Ioo k (M + 1) = insert M (Ioo k M) := by
        ext x; simp [mem_Ioo]; omega
      have hdrop : (List.range (M + 1)).drop (k + 1) =
          (List.range M).drop (k + 1) ++ [M] := by
        rw [List.range_succ, List.drop_append_of_le_length]
        simp [show k + 1 ≤ M by omega]
      have hsub := D.runInterval_flatMap_range seg t₀ m₀ (k + 1)
      have hsubM := D.runInterval_flatMap_range seg t₀ m₀ M
      have hsplit : (List.range M).flatMap seg =
          (List.range (k + 1)).flatMap seg ++ ((List.range M).drop (k + 1)).flatMap seg := by
        rw [← List.flatMap_append, ← List.take_append_drop (k + 1) (List.range M)]
        congr 1
        simp [List.take_range, show k + 1 ≤ M by omega]
      have hstep :
          (D.runInterval (IndexedScheme.segStart seg t₀ (k + 1)) (D.segMem seg t₀ m₀ (k + 1))
            (((List.range M).drop (k + 1)).flatMap seg)).2 = D.segMem seg t₀ m₀ M ∧
          IndexedScheme.segStart seg t₀ (k + 1) +
            (((List.range M).drop (k + 1)).flatMap seg).length =
            IndexedScheme.segStart seg t₀ M := by
        have hrun := hsubM.1
        have hlen := hsubM.2
        conv_lhs at hrun => rw [hsplit, D.runInterval_append, hsub.1, hsub.2]
        conv_lhs at hlen => rw [hsplit, List.length_append, ← Nat.add_assoc, hsub.2]
        exact ⟨hrun, hlen⟩
      rw [IndexedScheme.laterCells, hI, biUnion_insert, hdrop, List.flatMap_append,
        List.flatMap_singleton, D.probedCellsInterval_append, hstep.1, hstep.2]
      exact union_subset (Subset.trans (subset_refl _) subset_union_right)
        (Subset.trans ih subset_union_left)
    · have hI : Ioo k (M + 1) = ∅ := by
        ext x
        simp only [mem_Ioo, notMem_empty, iff_false]
        omega
      simp only [IndexedScheme.laterCells, hI, biUnion_empty, empty_subset]

/-- Later-epoch cells probed after `fsSeg X t k` are bounded by `childProbes` on block `t / β^h`. -/
private theorem card_laterCells_fsSeg_le (X : FSInput β L) (t : Fin (β ^ L)) (k : Fin L) :
    #(D.laterCells (fsSeg hβ hn X t) 0 D.init L k.val) ≤
      childProbes D (fsUpdates hβ hn X) (t.val / β ^ (L - 1 - k.val)) (β ^ (L - 1 - k.val)) := by
  set h := L - 1 - k.val
  set s₀ := segStartIdx β L t.val (k.val + 1)
  have hs₀ : s₀ = (t.val / β ^ h) * β ^ h := by
    simp [s₀, segStartIdx, show L - (k.val + 1) = h by omega]
  have htake : (List.range (k.val + 1)).flatMap (fsSeg hβ hn X t) =
      (fsUpdates hβ hn X).take s₀ := flatMap_fsSeg_take_eq hβ hn X t k.isLt
  have hprefix : (List.range L).flatMap (fsSeg hβ hn X t) =
      (fsUpdates hβ hn X).take t.val := flatMap_fsSeg_eq_fsPrefix hβ hn X t
  have hsplit : (List.range L).flatMap (fsSeg hβ hn X t) =
      (List.range (k.val + 1)).flatMap (fsSeg hβ hn X t) ++
        ((List.range L).drop (k.val + 1)).flatMap (fsSeg hβ hn X t) := by
    rw [← List.flatMap_append, ← List.take_append_drop (k.val + 1) (List.range L)]
    congr 1
    simp [List.take_range]
  have hs₀_le : s₀ ≤ t.val := segStartIdx_le k.isLt
  have hdrop_eq : ((List.range L).drop (k.val + 1)).flatMap (fsSeg hβ hn X t) =
      ((fsUpdates hβ hn X).drop s₀).take (t.val - s₀) := by
    have h1 : (fsUpdates hβ hn X).take s₀ ++
        ((List.range L).drop (k.val + 1)).flatMap (fsSeg hβ hn X t) =
        (fsUpdates hβ hn X).take t.val := by
      rw [← htake, ← hsplit, hprefix]
    have h2 : (fsUpdates hβ hn X).take t.val =
        (fsUpdates hβ hn X).take s₀ ++ ((fsUpdates hβ hn X).drop s₀).take (t.val - s₀) := by
      rw [← List.take_add, Nat.add_sub_cancel' hs₀_le]
    exact List.append_cancel_left (h1.trans h2)
  have hrun := D.runInterval_flatMap_range (fsSeg hβ hn X t) 0 D.init (k.val + 1)
  rw [htake, zero_add, List.length_take, length_fsUpdates,
    Nat.min_eq_left (hs₀_le.trans t.isLt.le)] at hrun
  refine (card_le_card (laterCells_subset_probedCellsInterval_drop D _ _ _ _ _)).trans ?_
  refine (D.card_probedCellsInterval_le_probesInterval _ _ _).trans ?_
  rw [hdrop_eq, ← hrun.1, ← hrun.2]
  have hlt : t.val - s₀ ≤ β ^ h := by
    rw [hs₀]
    stride_omega [pow_pos hβ h]
  have htake2 : ((fsUpdates hβ hn X).drop s₀).take (t.val - s₀) =
      (((fsUpdates hβ hn X).drop s₀).take (β ^ h)).take (t.val - s₀) := by
    rw [List.take_take, Nat.min_eq_left hlt]
  rw [htake2, hs₀]
  exact probesInterval_take_le D _ _ _ _

end Encoding

section SegEdit

variable {β L : ℕ} (hβ : 0 < β)

/-- Raw segment offset `< c * β ^ h` to sorted output index `< c * β ^ h`. -/
private def segIdx (β h c m : ℕ) : ℕ :=
  rev β h (m % β ^ h) * c + m / β ^ h

/-- Sorted output index `< c * β ^ h` to raw segment offset `< c * β ^ h`. -/
private def segOffset (β h c idx : ℕ) : ℕ :=
  (idx % c) * β ^ h + rev β h (idx / c)

private theorem segIdx_lt {β h c m : ℕ} (hβ : 0 < β) (hm : m < c * β ^ h) :
    segIdx β h c m < c * β ^ h := by
  unfold segIdx
  have hdiv : m / β ^ h < c := by stride_omega [pow_pos hβ h]
  stride_omega [pow_pos hβ h, rev_lt hβ h (m % β ^ h)]

private theorem segOffset_lt {β h c idx : ℕ} (hβ : 0 < β) (hc : 0 < c) :
    segOffset β h c idx < c * β ^ h := by
  unfold segOffset
  stride_omega [pow_pos hβ h, rev_lt hβ h (idx / c)]

private theorem segOffset_segIdx {β h c m : ℕ} (hβ : 0 < β) (hm : m < c * β ^ h) :
    segOffset β h c (segIdx β h c m) = m := by
  unfold segOffset segIdx
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · simp at hm
    · exact hpos
  have hdiv : m / β ^ h < c := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hpow : 0 < β ^ h := pow_pos hβ h
  rw [mul_comm (rev β h (m % β ^ h)) c, Nat.mul_add_mod, Nat.mod_eq_of_lt hdiv,
    Nat.mul_add_div hc0, Nat.div_eq_of_lt hdiv, add_zero,
    rev_involutive hβ (Nat.mod_lt m hpow), Nat.div_add_mod' m (β ^ h)]

private theorem segIdx_segOffset {β h c idx : ℕ} (hβ : 0 < β) (_hc : 0 < c)
    (hidx : idx < c * β ^ h) :
    segIdx β h c (segOffset β h c idx) = idx := by
  unfold segIdx segOffset
  have hpow : 0 < β ^ h := pow_pos hβ h
  have hrev : rev β h (idx / c) < β ^ h := rev_lt hβ h _
  have hdiv : idx / c < β ^ h := Nat.div_lt_of_lt_mul hidx
  rw [mul_comm (idx % c) (β ^ h), Nat.mul_add_mod, Nat.mod_eq_of_lt hrev, Nat.mul_add_div hpow,
    Nat.div_eq_of_lt hrev, add_zero, rev_involutive hβ hdiv, Nat.div_add_mod']

/-- Replace the bits of epoch `k` in `X` using sorted vector `y : Fin (c * β ^ h) → ZMod 2`. -/
private def replaceSeg (X : FSInput β L) (t : Fin (β ^ L)) (k : Fin L)
    (y : Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val)) → ZMod 2) : FSInput β L :=
  fun s =>
    if hs : segStartIdx β L t.val k.val ≤ s.val ∧ s.val < segStartIdx β L t.val (k.val + 1) then
      let m := s.val - segStartIdx β L t.val k.val
      have hm : m < baseDigit β L t.val k.val * β ^ (L - 1 - k.val) := by
        have := segStartIdx_succ k.isLt (β := β) (t := t.val)
        omega
      y ⟨segIdx β (L - 1 - k.val) (baseDigit β L t.val k.val) m, segIdx_lt hβ hm⟩
    else X s

/-- Extract the sorted vector `y` of epoch `k` from `X`. -/
private def extractSeg (X : FSInput β L) (t : Fin (β ^ L)) (k : Fin L) :
    Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val)) → ZMod 2 :=
  fun idx =>
    have hc : 0 < baseDigit β L t.val k.val := by
      rcases Nat.eq_zero_or_pos (baseDigit β L t.val k.val) with h0 | hpos
      · have h1 := idx.isLt
        simp only [h0, zero_mul] at h1
        exact absurd h1 (Nat.not_lt_zero _)
      · exact hpos
    have hlt : segStartIdx β L t.val k.val +
        segOffset β (L - 1 - k.val) (baseDigit β L t.val k.val) idx.val < β ^ L := by
      have h1 : segOffset β (L - 1 - k.val) (baseDigit β L t.val k.val) idx.val <
          baseDigit β L t.val k.val * β ^ (L - 1 - k.val) := segOffset_lt hβ hc
      have h2 := segStartIdx_succ k.isLt (β := β) (t := t.val)
      have h3 : segStartIdx β L t.val (k.val + 1) ≤ t.val := segStartIdx_le k.isLt
      omega
    X ⟨segStartIdx β L t.val k.val +
      segOffset β (L - 1 - k.val) (baseDigit β L t.val k.val) idx.val, hlt⟩

private theorem sum_replaceSeg (g : FSInput β L → ℕ) (t : Fin (β ^ L)) (k : Fin L) :
    ∑ X : FSInput β L,
      ∑ y : Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val)) → ZMod 2,
        g (replaceSeg hβ X t k y) =
      2 ^ (baseDigit β L t.val k.val * β ^ (L - 1 - k.val)) * ∑ X : FSInput β L, g X := by
  set K := baseDigit β L t.val k.val * β ^ (L - 1 - k.val)
  let swapFun : FSInput β L × (Fin K → ZMod 2) → FSInput β L × (Fin K → ZMod 2) :=
    fun p => (replaceSeg hβ p.1 t k p.2, extractSeg hβ p.1 t k)
  have hinv : Function.Involutive swapFun := by
    intro ⟨X, y⟩
    ext s
    · dsimp [swapFun, replaceSeg, extractSeg]
      by_cases hs : segStartIdx β L t.val k.val ≤ s.val ∧ s.val < segStartIdx β L t.val (k.val + 1)
      · simp only [dite_eq_left hs]
        have hm : s.val - segStartIdx β L t.val k.val < K := by
          have := segStartIdx_succ k.isLt (β := β) (t := t.val); omega
        have heq := segOffset_segIdx hβ hm
        have hadd : segStartIdx β L t.val k.val +
            segOffset β (L - 1 - k.val) (baseDigit β L t.val k.val)
              (segIdx β (L - 1 - k.val) (baseDigit β L t.val k.val)
                (s.val - segStartIdx β L t.val k.val)) = s.val := by
          rw [heq]; omega
        simp only [hadd, Fin.eta]
      · simp only [dite_eq_right hs]
    · dsimp [swapFun, replaceSeg, extractSeg]
      have hc : 0 < baseDigit β L t.val k.val := by
        rcases Nat.eq_zero_or_pos (baseDigit β L t.val k.val) with h0 | hpos
        · have hlt := s.isLt; simp only [K, h0, zero_mul] at hlt
          exact absurd hlt (Nat.not_lt_zero _)
        · exact hpos
      have hoff : segOffset β (L - 1 - k.val) (baseDigit β L t.val k.val) s.val < K :=
        segOffset_lt hβ hc
      have hs : segStartIdx β L t.val k.val ≤ segStartIdx β L t.val k.val +
            segOffset β (L - 1 - k.val) (baseDigit β L t.val k.val) s.val ∧
          segStartIdx β L t.val k.val +
            segOffset β (L - 1 - k.val) (baseDigit β L t.val k.val) s.val <
            segStartIdx β L t.val (k.val + 1) := by
        have := segStartIdx_succ k.isLt (β := β) (t := t.val)
        omega
      simp only [dite_eq_left hs, Nat.add_sub_cancel_left, segIdx_segOffset hβ hc s.isLt, Fin.eta]
  let e : FSInput β L × (Fin K → ZMod 2) ≃ FSInput β L × (Fin K → ZMod 2) :=
    { toFun := swapFun
      invFun := swapFun
      left_inv := hinv
      right_inv := hinv }
  have hcard : Fintype.card (Fin K → ZMod 2) = 2 ^ K := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  calc ∑ X : FSInput β L, ∑ y : Fin K → ZMod 2, g (replaceSeg hβ X t k y)
      = ∑ p : FSInput β L × (Fin K → ZMod 2), g (replaceSeg hβ p.1 t k p.2) :=
        (Fintype.sum_prod_type' _).symm
    _ = ∑ p : FSInput β L × (Fin K → ZMod 2), g p.1 := Fintype.sum_equiv e _ _ fun _ => rfl
    _ = 2 ^ K * ∑ X : FSInput β L, g X := by
        rw [Fintype.sum_prod_type]
        simp only [sum_const, card_univ, hcard, smul_eq_mul, mul_sum]

end SegEdit

/-! ### Amortized chronogram lower bound on `Op n` -/

section AmortizedLowerBound

variable {β L n S w : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n) (D : IndexedScheme (Op n) Result S w)

/-- Pointwise correctness on the `(t, X, q)` instance of the amortized chronogram. -/
@[expose] def FSAnswersOn (t : Fin (β ^ L)) (X : FSInput β L) (q : Fin (β ^ L)) : Prop :=
  ((D.step t.val (.query (fsQueryIdx hn q))).run (D.runSeq (fsPrefix hβ hn X t)).2).1 =
    fsAnswer t X q

theorem AnswersQueries.fsAnswersOn (hD : AnswersQueries D)
    (t : Fin (β ^ L)) (X : FSInput β L) (q : Fin (β ^ L)) :
    FSAnswersOn hβ hn D t X q := by
  have h := hD (fsPrefix hβ hn X t) (fsQueryIdx hn q)
  rw [length_fsPrefix, prefixParity_fsPrefix] at h
  exact h

private def fsMem (X : FSInput β L) (t : Fin (β ^ L)) (j : ℕ) : Mem S w :=
  D.segMem (fsSeg hβ hn X t) 0 D.init j

private def fsQuery (t q : Fin (β ^ L)) : ProbeTree S w (ZMod 2) :=
  D.step t.val (.query (fsQueryIdx hn q))

private def fsOverlay (X : FSInput β L) (t : Fin (β ^ L)) (j : ℕ) : Mem S w :=
  D.overlayMem (fsSeg hβ hn X t) 0 D.init L j

private def fsBadSet (X : FSInput β L) (t : Fin (β ^ L)) (j : ℕ) : Finset (Fin (β ^ L)) :=
  {q | ((fsQuery hn D t q).probedCells (fsMem hβ hn D X t L) ∩
    D.lastCells (fsSeg hβ hn X t) 0 D.init L j).Nonempty}

private theorem runSeq_fsPrefix (X : FSInput β L) (t : Fin (β ^ L)) :
    (D.runSeq (fsPrefix hβ hn X t)).2 = fsMem hβ hn D X t L := by
  unfold IndexedScheme.runSeq fsMem
  rw [← flatMap_fsSeg_eq_fsPrefix hβ hn X t]
  exact (D.runInterval_flatMap_range (fsSeg hβ hn X t) 0 D.init L).1

private theorem run_fsOverlay (X : FSInput β L) (t : Fin (β ^ L))
    (hD : ∀ q, FSAnswersOn hβ hn D t X q) {j : ℕ} (hj : j < L) {q : Fin (β ^ L)}
    (hq : q ∉ fsBadSet hβ hn D X t j) :
    ((fsQuery hn D t q).run (fsOverlay hβ hn D X t j)).1 = fsAnswer t X q := by
  have hq' := hD q
  rw [FSAnswersOn, runSeq_fsPrefix] at hq'
  rw [← hq']
  refine (D.run_overlayMem_eq _ 0 D.init hj _ ?_).1
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  exact fun hne => hq (mem_filter.mpr ⟨mem_univ _, hne⟩)

private theorem fsSeg_replaceSeg_of_lt (X : FSInput β L) (t : Fin (β ^ L)) (k : Fin L)
    (y : Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val)) → ZMod 2)
    {m : ℕ} (hm : m < k.val) :
    fsSeg hβ hn (replaceSeg hβ X t k y) t m = fsSeg hβ hn X t m := by
  have hmL : m < L := hm.trans k.isLt
  simp only [fsSeg, hmL, ↓reduceIte]
  refine List.ext_getElem ?_ fun i hi₁ hi₂ => ?_
  · simp [length_fsUpdates]
  · simp only [List.getElem_take, List.getElem_drop, fsUpdates, List.getElem_ofFn]
    have hidx : segStartIdx β L t.val m + i < segStartIdx β L t.val k.val := by
      have hi_lt : i < baseDigit β L t.val m * β ^ (L - 1 - m) := by
        rw [List.length_take, List.length_drop, length_fsUpdates] at hi₁
        exact hi₁.trans_le (Nat.min_le_left _ _)
      have h1 := segStartIdx_succ hmL (β := β) (t := t.val)
      have h2 := segStartIdx_mono (β := β) (t := t.val) (show m + 1 ≤ k.val by omega) k.isLt.le
      omega
    have hne : ¬ (segStartIdx β L t.val k.val ≤ segStartIdx β L t.val m + i ∧
        segStartIdx β L t.val m + i < segStartIdx β L t.val (k.val + 1)) := by omega
    simp [replaceSeg, hne]

private theorem fsMem_replaceSeg (X : FSInput β L) (t : Fin (β ^ L)) (k : Fin L)
    (y : Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val)) → ZMod 2) :
    fsMem hβ hn D (replaceSeg hβ X t k y) t k.val = fsMem hβ hn D X t k.val :=
  D.segMem_congr 0 D.init fun _ hm => fsSeg_replaceSeg_of_lt hβ hn X t k y hm

private theorem rev_replaceSeg_pos (hβ : 0 < β) {t : Fin (β ^ L)} {k : Fin L}
    {idx : Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val))} :
    rev β L (segStartIdx β L t.val k.val +
      segOffset β (L - 1 - k.val) (baseDigit β L t.val k.val) idx.val) =
      ((idx.val / baseDigit β L t.val k.val) * β +
          idx.val % baseDigit β L t.val k.val) * β ^ k.val +
        rev β k.val (t.val / β ^ (L - k.val)) := by
  let h := L - 1 - k.val
  let c := baseDigit β L t.val k.val
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · have h1 := idx.isLt; simp only [c, h0, zero_mul] at h1; omega
    · exact hpos
  have hcβ : c < β := by
    rw [show c = (t.val / β ^ (L - 1 - k.val)) % β from Cslib.Radix.digit_eq_div_pow_mod ..]
    exact Nat.mod_lt _ hβ
  have hL : h + 1 + k.val = L := by omega
  have hL2 : L - k.val = h + 1 := by omega
  have hoff : segOffset β h c idx.val < β ^ (h + 1) := by
    calc segOffset β h c idx.val < c * β ^ h := segOffset_lt hβ hc0
      _ ≤ β * β ^ h := Nat.mul_le_mul_right _ hcβ.le
      _ = β ^ (h + 1) := (pow_succ' β h).symm
  rw [segStartIdx, hL2]
  have hrev :=
      rev_add_mul_pow hβ k.val (h + 1) (t.val / β ^ (h + 1)) (segOffset β h c idx.val) hoff
  rw [hL] at hrev
  dsimp only [h, c] at hrev
  rw [hrev]
  congr 1
  unfold segOffset
  have hdiv : idx.val / baseDigit β L t.val k.val < β ^ (L - 1 - k.val) :=
      Nat.div_lt_of_lt_mul idx.isLt
  have hmod_lt : idx.val % baseDigit β L t.val k.val < β :=
    (Nat.mod_lt idx.val hc0).trans hcβ
  rw [rev_add_mul_pow hβ 1 (L - 1 - k.val) _ _ (rev_lt hβ (L - 1 - k.val) _),
    rev_involutive hβ hdiv, pow_one]
  congr 1
  simp only [rev_succ, rev_zero, pow_zero, mul_one, add_zero, Nat.mod_eq_of_lt hmod_lt]

private theorem segStartIdx_add_segOffset_lt {β L : ℕ} (hβ : 0 < β) (t : Fin (β ^ L)) (k : Fin L)
    (idx : Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val))) :
    0 < baseDigit β L t.val k.val ∧
      segStartIdx β L t.val k.val +
        segOffset β (L - 1 - k.val) (baseDigit β L t.val k.val) idx.val <
        segStartIdx β L t.val (k.val + 1) := by
  have hc0 : 0 < baseDigit β L t.val k.val := by
    rcases Nat.eq_zero_or_pos (baseDigit β L t.val k.val) with h0 | hpos
    · have h1 := idx.isLt; simp only [h0, zero_mul] at h1; omega
    · exact hpos
  have hoff := segOffset_lt (β := β) (h := L - 1 - k.val) (c := baseDigit β L t.val k.val)
    (idx := idx.val) hβ hc0
  have hsuc := segStartIdx_succ k.isLt (β := β) (t := t.val)
  exact ⟨hc0, by omega⟩

private theorem fsAnswer_replaceSeg_term {β L : ℕ} (hβ : 0 < β) (X : FSInput β L)
    (t : Fin (β ^ L)) (k : Fin L)
    (y : Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val)) → ZMod 2) (q : Fin (β ^ L))
    {s : Fin (β ^ L)}
    (hPs : segStartIdx β L t.val k.val ≤ s.val ∧ s.val < segStartIdx β L t.val (k.val + 1))
    (hm : s.val - segStartIdx β L t.val k.val <
      baseDigit β L t.val k.val * β ^ (L - 1 - k.val)) :
    let idx : Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val)) :=
      ⟨segIdx β (L - 1 - k.val) (baseDigit β L t.val k.val)
          (s.val - segStartIdx β L t.val k.val), segIdx_lt hβ hm⟩
    (if s.val < t.val ∧ rev β L s.val ≤ q.val then replaceSeg hβ X t k y s else 0) =
      if ((idx.val / baseDigit β L t.val k.val) * β +
          idx.val % baseDigit β L t.val k.val) * β ^ k.val +
          rev β k.val (t.val / β ^ (L - k.val)) ≤ q.val then y idx else 0 := by
  intro idx
  have hle : segStartIdx β L t.val (k.val + 1) ≤ t.val := segStartIdx_le k.isLt
  have hst : s.val < t.val := by omega
  have hs_eq : s.val = segStartIdx β L t.val k.val +
      segOffset β (L - 1 - k.val) (baseDigit β L t.val k.val) idx.val := by
    have := segOffset_segIdx hβ hm
    dsimp only [idx]; omega
  have hrev : rev β L s.val =
      ((idx.val / baseDigit β L t.val k.val) * β +
          idx.val % baseDigit β L t.val k.val) * β ^ k.val +
        rev β k.val (t.val / β ^ (L - k.val)) := by
    rw [hs_eq]
    exact rev_replaceSeg_pos hβ
  have hrep : replaceSeg hβ X t k y s = y idx := by
    rw [replaceSeg, dite_eq_left hPs]
  simp only [hst, true_and, hrep, hrev]

private theorem fsAnswer_replaceSeg (X : FSInput β L) (t : Fin (β ^ L)) (k : Fin L)
    (y : Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val)) → ZMod 2) (q : Fin (β ^ L)) :
    fsAnswer t (replaceSeg hβ X t k y) q =
      (∑ idx : Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val)),
        if ((idx.val / baseDigit β L t.val k.val) * β +
            idx.val % baseDigit β L t.val k.val) * β ^ k.val +
            rev β k.val (t.val / β ^ (L - k.val)) ≤ q.val then y idx else 0) +
      (∑ s : Fin (β ^ L),
        if ¬ (segStartIdx β L t.val k.val ≤ s.val ∧ s.val < segStartIdx β L t.val (k.val + 1)) ∧
            s.val < t.val ∧ rev β L s.val ≤ q.val then X s else 0) := by
  let P : Fin (β ^ L) → Prop := fun s =>
    segStartIdx β L t.val k.val ≤ s.val ∧ s.val < segStartIdx β L t.val (k.val + 1)
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Fin (β ^ L))) P
    (fun s => if s.val < t.val ∧ rev β L s.val ≤ q.val then replaceSeg hβ X t k y s else 0)
  unfold fsAnswer
  rw [← hsplit]
  congr 1
  · refine sum_bij
      (fun s hs =>
        ⟨segIdx β (L - 1 - k.val) (baseDigit β L t.val k.val)
            (s.val - segStartIdx β L t.val k.val),
          segIdx_lt hβ (by
            have hPs : P s := (mem_filter.mp hs).2
            have := segStartIdx_succ k.isLt (β := β) (t := t.val)
            dsimp only [P] at hPs; omega)⟩)
      (fun _ _ => mem_univ _)
      (fun s₁ hs₁ s₂ hs₂ heq => by
        have hPs₁ : P s₁ := (mem_filter.mp hs₁).2
        have hPs₂ : P s₂ := (mem_filter.mp hs₂).2
        have hsuc := segStartIdx_succ k.isLt (β := β) (t := t.val)
        dsimp only [P] at hPs₁ hPs₂
        have h1 := segOffset_segIdx hβ
          (m := s₁.val - segStartIdx β L t.val k.val) (c := baseDigit β L t.val k.val)
          (h := L - 1 - k.val) (by omega)
        have h2 := segOffset_segIdx hβ
          (m := s₂.val - segStartIdx β L t.val k.val) (c := baseDigit β L t.val k.val)
          (h := L - 1 - k.val) (by omega)
        have hval :=
          congrArg (segOffset β (L - 1 - k.val) (baseDigit β L t.val k.val) ∘ Fin.val) heq
        dsimp at hval
        rw [h1, h2] at hval
        exact Fin.ext (by omega))
      (fun idx _ => by
        obtain ⟨hc0, hlt_seg⟩ := segStartIdx_add_segOffset_lt hβ t k idx
        have hle : segStartIdx β L t.val (k.val + 1) ≤ t.val := segStartIdx_le k.isLt
        let s : Fin (β ^ L) := ⟨segStartIdx β L t.val k.val +
          segOffset β (L - 1 - k.val) (baseDigit β L t.val k.val) idx.val, by omega⟩
        refine ⟨s, mem_filter.mpr ⟨mem_univ _, ⟨Nat.le_add_right _ _, hlt_seg⟩⟩, Fin.ext (by
          simp only [s, Nat.add_sub_cancel_left, segIdx_segOffset hβ hc0 idx.isLt])⟩)
      (fun s hs => fsAnswer_replaceSeg_term hβ X t k y q (mem_filter.mp hs).2 (by
        have hPs : P s := (mem_filter.mp hs).2
        have := segStartIdx_succ k.isLt (β := β) (t := t.val)
        dsimp only [P] at hPs; omega))
  · rw [sum_filter]
    refine sum_congr rfl fun s _ => ?_
    dsimp only [P]
    by_cases hPs : segStartIdx β L t.val k.val ≤ s.val ∧ s.val < segStartIdx β L t.val (k.val + 1)
    · simp [hPs]
    · simp [hPs, replaceSeg]

private theorem prefixParity_eq_of_fsOverlay_eq (X : FSInput β L) (t : Fin (β ^ L)) (k : Fin L)
    (y y' : Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val)) → ZMod 2)
    (hD : ∀ q, FSAnswersOn hβ hn D t (replaceSeg hβ X t k y) q)
    (hD' : ∀ q, FSAnswersOn hβ hn D t (replaceSeg hβ X t k y') q)
    (hov : fsOverlay hβ hn D (replaceSeg hβ X t k y) t k.val =
      fsOverlay hβ hn D (replaceSeg hβ X t k y') t k.val)
    {q : Fin (β ^ L)} (hq : q ∉ fsBadSet hβ hn D (replaceSeg hβ X t k y) t k.val)
    (hq' : q ∉ fsBadSet hβ hn D (replaceSeg hβ X t k y') t k.val) :
    (∑ idx : Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val)),
      if ((idx.val / baseDigit β L t.val k.val) * β +
          idx.val % baseDigit β L t.val k.val) * β ^ k.val +
          rev β k.val (t.val / β ^ (L - k.val)) ≤ q.val then y idx else 0) =
    (∑ idx : Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val)),
      if ((idx.val / baseDigit β L t.val k.val) * β +
          idx.val % baseDigit β L t.val k.val) * β ^ k.val +
          rev β k.val (t.val / β ^ (L - k.val)) ≤ q.val then y' idx else 0) := by
  have h1 := run_fsOverlay hβ hn D (replaceSeg hβ X t k y) t hD k.isLt hq
  have h2 := run_fsOverlay hβ hn D (replaceSeg hβ X t k y') t hD' k.isLt hq'
  rw [hov, h2, fsAnswer_replaceSeg, fsAnswer_replaceSeg] at h1
  exact (add_right_cancel h1).symm

private theorem mul_add_lt_mul_add {u a u' a' b : ℕ} (ha : a < b) (hu : u < u') :
    u * b + a < u' * b + a' := by
  have : (u + 1) * b ≤ u' * b := Nat.mul_le_mul_right b hu
  rw [add_mul, one_mul] at this
  omega

private theorem mul_add_mul_le_iff {u a u' a' c β : ℕ} (ha : a < c) (ha' : a' < c) (hc : c ≤ β) :
    u * β + a ≤ u' * β + a' ↔ u * c + a ≤ u' * c + a' := by
  rcases lt_trichotomy u u' with hlt | rfl | hgt
  · exact ⟨fun _ => (mul_add_lt_mul_add ha hlt).le,
      fun _ => (mul_add_lt_mul_add (ha.trans_le hc) hlt).le⟩
  · simp only [Nat.add_le_add_iff_left]
  · exact ⟨fun h => absurd h (not_le_of_gt (mul_add_lt_mul_add (ha'.trans_le hc) hgt)),
      fun h => absurd h (not_le_of_gt (mul_add_lt_mul_add ha' hgt))⟩

private theorem mul_add_mul_lt_iff {u a u' a' c β : ℕ} (ha : a < c) (ha' : a' < c) (hc : c ≤ β) :
    u * β + a < u' * β + a' ↔ u * c + a < u' * c + a' := by
  rw [← not_le, ← not_le]
  exact not_congr (mul_add_mul_le_iff ha' ha hc)

private def initVec {K : ℕ} (z : Fin K → ZMod 2) : Fin (K - 1) → ZMod 2 :=
  fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le K 1)⟩

private theorem card_filter_lt_fin {M v : ℕ} (hv : v < M) :
    #(univ.filter fun d : Fin M => d.val < v) = v := by
  conv_rhs => rw [← Fintype.card_fin v, ← card_univ]
  exact card_bij (fun d hd => ⟨d.val, (mem_filter.mp hd).2⟩) (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun x _ => ⟨⟨x.val, x.isLt.trans hv⟩, mem_filter.mpr ⟨mem_univ _, x.isLt⟩, rfl⟩)

private def fsDset (M v' : ℕ) : Finset (Fin M) :=
  if v' ≤ M / 2 then univ.filter (fun d : Fin M => v' ≤ d.val)
  else univ.filter (fun d : Fin M => d.val < v')

private theorem card_fsDset_ge {M v' : ℕ} (hv' : v' < M) :
    (M + 1) / 2 ≤ #(fsDset M v') := by
  unfold fsDset
  by_cases hv : v' ≤ M / 2
  · rw [ite_eq_left hv]
    have hcomp := card_filter_add_card_filter_not (s := (univ : Finset (Fin M)))
      (fun d : Fin M => v' ≤ d.val)
    have hlt : #(univ.filter fun d : Fin M => ¬ v' ≤ d.val) = v' := by
      simpa only [not_le] using card_filter_lt_fin hv'
    change #(univ.filter fun d : Fin M => v' ≤ d.val) +
        #(univ.filter fun d : Fin M => ¬ v' ≤ d.val) = #(univ : Finset (Fin M)) at hcomp
    rw [hlt, card_univ, Fintype.card_fin] at hcomp
    omega
  · rw [ite_eq_right hv, card_filter_lt_fin hv']
    omega

private theorem fsQMap_lt {β L : ℕ} (hβ : 0 < β) (t : Fin (β ^ L)) (k : Fin L)
    (hc : 2 ≤ baseDigit β L t.val k.val)
    (p : Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val) - 1) × Fin (β ^ k.val)) :
    let c := baseDigit β L t.val k.val
    let M := β ^ k.val
    let idx' := p.1.val + (if rev β k.val (t.val / β ^ (L - k.val)) ≤ M / 2 then 0 else 1)
    ((idx' / c) * β + idx' % c) * M + p.2.val < β ^ L := by
  let h := L - 1 - k.val
  let c := baseDigit β L t.val k.val
  let M := β ^ k.val
  let r₀ : ℕ := if rev β k.val (t.val / β ^ (L - k.val)) ≤ M / 2 then 0 else 1
  let idx' := p.1.val + r₀
  have hc0 : 0 < c := by omega
  have hcβ : c ≤ β := by
    rw [show c = (t.val / β ^ h) % β from Cslib.Radix.digit_eq_div_pow_mod ..]
    exact (Nat.mod_lt _ hβ).le
  have hM : β ^ L = β ^ h * β * M := by
    rw [← pow_succ, ← pow_add, show h + 1 + k.val = L by omega]
  have hK1 : 1 ≤ c * β ^ h :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hc0.ne' (pow_pos hβ h).ne')
  have hidx' : idx' < c * β ^ h := by
    have hp1 : p.1.val < c * β ^ h - 1 := p.1.isLt
    dsimp only [idx', r₀]
    split_ifs <;> omega
  have hdiv : idx' / c < β ^ h := Nat.div_lt_of_lt_mul (mul_comm c (β ^ h) ▸ hidx')
  have hmod : idx' % c < β := (Nat.mod_lt _ hc0).trans_le hcβ
  have htop : (idx' / c) * β + idx' % c < β ^ h * β := by
    calc (idx' / c) * β + idx' % c < (idx' / c + 1) * β := by rw [add_mul, one_mul]; omega
      _ ≤ β ^ h * β := Nat.mul_le_mul_right β hdiv
  calc ((idx' / c) * β + idx' % c) * M + p.2.val
      < ((idx' / c) * β + idx' % c) * M + M := Nat.add_lt_add_left p.2.isLt _
    _ = ((idx' / c) * β + idx' % c + 1) * M := by ring
    _ ≤ (β ^ h * β) * M := Nat.mul_le_mul_right M htop
    _ = β ^ L := hM.symm

private def fsQMap {β L : ℕ} (hβ : 0 < β) (t : Fin (β ^ L)) (k : Fin L)
    (hc : 2 ≤ baseDigit β L t.val k.val)
    (p : Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val) - 1) × Fin (β ^ k.val)) :
    Fin (β ^ L) :=
  let c := baseDigit β L t.val k.val
  let M := β ^ k.val
  let idx' := p.1.val + (if rev β k.val (t.val / β ^ (L - k.val)) ≤ M / 2 then 0 else 1)
  ⟨((idx' / c) * β + idx' % c) * M + p.2.val, fsQMap_lt hβ t k hc p⟩

private theorem fsQMap_injective {β L : ℕ} (hβ : 0 < β) (t : Fin (β ^ L)) (k : Fin L)
    (hc : 2 ≤ baseDigit β L t.val k.val) :
    Function.Injective (fsQMap hβ t k hc) := by
  intro ⟨i₁, d₁⟩ ⟨i₂, d₂⟩ hq
  let c := baseDigit β L t.val k.val
  let M := β ^ k.val
  let v' := rev β k.val (t.val / β ^ (L - k.val))
  let r₀ : ℕ := if v' ≤ M / 2 then 0 else 1
  have hcβ : c ≤ β := by
    rw [show c = (t.val / β ^ (L - 1 - k.val)) % β from Cslib.Radix.digit_eq_div_pow_mod ..]
    exact (Nat.mod_lt _ hβ).le
  have hval := congrArg Fin.val hq
  dsimp only [fsQMap] at hval
  have hd : d₁ = d₂ := Fin.ext (by stride_omega)
  have htop : (i₁.val + r₀) / c * β + (i₁.val + r₀) % c =
      (i₂.val + r₀) / c * β + (i₂.val + r₀) % c :=
    Nat.mul_right_cancel (pow_pos hβ k.val) (Nat.add_right_cancel (congrArg Fin.val hd ▸ hval))
  have hdivc : (i₁.val + r₀) / c = (i₂.val + r₀) / c := by
    stride_omega [show 0 < c by omega]
  have hmodc : (i₁.val + r₀) % c = (i₂.val + r₀) % c := by
    stride_omega [show 0 < c by omega]
  have hi : i₁ = i₂ := Fin.ext (by stride_omega)
  exact Prod.ext hi hd

private theorem initVec_prefixParity_eq_sum {K : ℕ} (z : Fin K → ZMod 2) (i : Fin (K - 1)) :
    initVec (prefixParity z) i = ∑ idx : Fin K, if idx.val ≤ i.val then z idx else 0 := by
  rw [initVec, prefixParity]
  refine sum_bij_ne_zero (fun j _ _ => ⟨j.val, by omega⟩) (fun _ _ _ => mem_univ _)
    (fun _ _ _ _ _ _ heq => Fin.ext (Fin.mk.inj heq))
    (fun idx _ hne => by
      have hle : idx.val ≤ i.val := by
        by_contra hgt; simp only [hgt, ↓reduceIte] at hne; exact hne rfl
      exact ⟨⟨idx.val, by omega⟩, mem_Iic.mpr (Fin.mk_le_mk.mpr hle),
        by simpa only [hle, ↓reduceIte] using hne, rfl⟩)
    (fun j hj _ => by simp only [Fin.mk_le_mk.mp (mem_Iic.mp hj), ↓reduceIte])

private theorem sum_le_fsQMap_eq_initVec {β L : ℕ} (hβ : 0 < β) (t : Fin (β ^ L)) (k : Fin L)
    (hc : 2 ≤ baseDigit β L t.val k.val)
    (z : Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val)) → ZMod 2)
    (i : Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val) - 1)) (d : Fin (β ^ k.val))
    (hd : d ∈ fsDset (β ^ k.val) (rev β k.val (t.val / β ^ (L - k.val)))) :
    (∑ idx : Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val)),
      if ((idx.val / baseDigit β L t.val k.val) * β +
          idx.val % baseDigit β L t.val k.val) * β ^ k.val +
          rev β k.val (t.val / β ^ (L - k.val)) ≤ (fsQMap hβ t k hc (i, d)).val then
        z idx else 0) = initVec (prefixParity z) i := by
  let c := baseDigit β L t.val k.val
  let M := β ^ k.val
  let v' := rev β k.val (t.val / β ^ (L - k.val))
  have hv' : v' < M := rev_lt hβ k.val _
  have hcβ : c ≤ β := by
    rw [show c = (t.val / β ^ (L - 1 - k.val)) % β from Cslib.Radix.digit_eq_div_pow_mod ..]
    exact (Nat.mod_lt _ hβ).le
  rw [initVec_prefixParity_eq_sum]
  refine sum_congr rfl fun idx _ => ?_
  have ha : idx.val % c < c := Nat.mod_lt _ (by omega)
  change d ∈ fsDset M v' at hd
  suffices hcond :
      ((idx.val / c) * β + idx.val % c) * M + v' ≤ (fsQMap hβ t k hc (i, d)).val ↔
        idx.val ≤ i.val by
    dsimp only [c, M, v'] at hcond
    simp only [hcond]
  dsimp only [fsQMap]
  change ((idx.val / c) * β + idx.val % c) * M + v' ≤
      (((i.val + if v' ≤ M / 2 then 0 else 1) / c) * β +
        (i.val + if v' ≤ M / 2 then 0 else 1) % c) * M + d.val ↔ idx.val ≤ i.val
  by_cases hv : v' ≤ M / 2
  · have hdv : v' ≤ d.val := by
      simp only [fsDset, hv, ↓reduceIte, mem_filter, mem_univ, true_and] at hd; exact hd
    have ha' : i.val % c < c := Nat.mod_lt _ (by omega)
    rw [ite_eq_left hv, Nat.add_zero]
    have hcmp : ((idx.val / c) * β + idx.val % c) * M + v' ≤
        ((i.val / c) * β + i.val % c) * M + d.val ↔
        (idx.val / c) * β + idx.val % c ≤ (i.val / c) * β + i.val % c :=
      ⟨fun hle => not_lt.mp fun hgt => not_le_of_gt (mul_add_lt_mul_add d.isLt hgt) hle,
       fun hle => Nat.add_le_add (Nat.mul_le_mul_right M hle) hdv⟩
    rw [hcmp, mul_add_mul_le_iff ha ha' hcβ, Nat.div_add_mod', Nat.div_add_mod']
  · have hdv : d.val < v' := by
      simp only [fsDset, hv, ↓reduceIte, mem_filter, mem_univ, true_and] at hd; exact hd
    have ha' : (i.val + 1) % c < c := Nat.mod_lt _ (by omega)
    rw [ite_eq_right hv]
    have hcmp : ((idx.val / c) * β + idx.val % c) * M + v' ≤
        (((i.val + 1) / c) * β + (i.val + 1) % c) * M + d.val ↔
        (idx.val / c) * β + idx.val % c < ((i.val + 1) / c) * β + (i.val + 1) % c :=
      ⟨fun hle => not_le.mp fun hge => by have := Nat.mul_le_mul_right M hge; omega,
       fun hlt => (mul_add_lt_mul_add hv' hlt).le⟩
    rw [hcmp, mul_add_mul_lt_iff ha ha' hcβ, Nat.div_add_mod', Nat.div_add_mod']
    omega

private theorem hammingDist_fs_mul_le (X : FSInput β L) (t : Fin (β ^ L)) (k : Fin L)
    (hc : 2 ≤ baseDigit β L t.val k.val)
    (y y' : Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val)) → ZMod 2)
    (hD : ∀ q, FSAnswersOn hβ hn D t (replaceSeg hβ X t k y) q)
    (hD' : ∀ q, FSAnswersOn hβ hn D t (replaceSeg hβ X t k y') q)
    (hov : fsOverlay hβ hn D (replaceSeg hβ X t k y) t k.val =
      fsOverlay hβ hn D (replaceSeg hβ X t k y') t k.val) :
    hammingDist (initVec (prefixParity y)) (initVec (prefixParity y')) *
        ((β ^ k.val + 1) / 2) ≤
      #(fsBadSet hβ hn D (replaceSeg hβ X t k y) t k.val) +
        #(fsBadSet hβ hn D (replaceSeg hβ X t k y') t k.val) := by
  let K := baseDigit β L t.val k.val * β ^ (L - 1 - k.val)
  let M := β ^ k.val
  let v' := rev β k.val (t.val / β ^ (L - k.val))
  have hDcard : (M + 1) / 2 ≤ #(fsDset M v') := card_fsDset_ge (rev_lt hβ k.val _)
  have hle_mul :
      hammingDist (initVec (prefixParity y)) (initVec (prefixParity y')) * #(fsDset M v') ≤
        #(fsBadSet hβ hn D (replaceSeg hβ X t k y) t k.val ∪
          fsBadSet hβ hn D (replaceSeg hβ X t k y') t k.val) := by
    have hhd : hammingDist (initVec (prefixParity y)) (initVec (prefixParity y')) =
        #(univ.filter fun i : Fin (K - 1) =>
          initVec (prefixParity y) i ≠ initVec (prefixParity y') i) := by
      simp only [hammingDist, card_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : initVec (prefixParity y) i = initVec (prefixParity y') i <;> simp [h]
    rw [hhd, ← card_product]
    refine card_le_card_of_injOn (fsQMap hβ t k hc) (fun p hp => ?_)
      (fsQMap_injective hβ t k hc).injOn
    rw [mem_coe, mem_product, mem_filter] at hp
    obtain ⟨⟨_, hp_ne⟩, hp_mem⟩ := hp
    by_contra hnot
    rw [mem_coe, mem_union, not_or] at hnot
    apply hp_ne
    have hov_eq := prefixParity_eq_of_fsOverlay_eq hβ hn D X t k y y' hD hD' hov hnot.1 hnot.2
    rw [sum_le_fsQMap_eq_initVec hβ t k hc y p.1 p.2 hp_mem,
      sum_le_fsQMap_eq_initVec hβ t k hc y' p.1 p.2 hp_mem] at hov_eq
    exact hov_eq
  calc hammingDist (initVec (prefixParity y)) (initVec (prefixParity y')) * ((M + 1) / 2)
      ≤ hammingDist (initVec (prefixParity y)) (initVec (prefixParity y')) * #(fsDset M v') :=
        Nat.mul_le_mul_left _ hDcard
    _ ≤ #(fsBadSet hβ hn D (replaceSeg hβ X t k y) t k.val ∪
          fsBadSet hβ hn D (replaceSeg hβ X t k y') t k.val) := hle_mul
    _ ≤ _ := card_union_le _ _

private theorem card_fiber_init_prefixParity_le {K r : ℕ} (hK : 1 ≤ K) (z₀ : Fin K → ZMod 2) :
    #{y : Fin K → ZMod 2 |
      hammingDist (initVec (prefixParity y)) (initVec (prefixParity z₀)) ≤ r} ≤
      2 * ∑ i ∈ range (r + 1), K.choose i := by
  let φ : (Fin K → ZMod 2) → (Fin (K - 1) → ZMod 2) × ZMod 2 :=
    fun y => (initVec (prefixParity y), (prefixParity y) ⟨K - 1, by omega⟩)
  have hφ_inj : Function.Injective φ := by
    intro y₁ y₂ heq
    apply prefixParity_injective
    funext i
    by_cases hi : i.val < K - 1
    · have := congrArg (fun p : (Fin (K - 1) → ZMod 2) × ZMod 2 => p.1 ⟨i.val, hi⟩) heq
      simpa [φ, initVec] using this
    · have hi' : i = ⟨K - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi']
      exact congrArg Prod.snd heq
  have hball : #{w : Fin (K - 1) → ZMod 2 |
      hammingDist w (initVec (prefixParity z₀)) ≤ r} =
      ∑ i ∈ range (r + 1), (K - 1).choose i := by
    simp_rw [hammingDist_comm _ (initVec (prefixParity z₀))]
    rw [Code.card_filter_hammingDist_le_eq_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Code.card_filter_hammingDist_eq_choose_mul_pow (q := 2) (fun _ => ZMod.card 2)]
    simp
  have hsub : #{y : Fin K → ZMod 2 |
      hammingDist (initVec (prefixParity y)) (initVec (prefixParity z₀)) ≤ r} ≤
      #(({w : Fin (K - 1) → ZMod 2 |
        hammingDist w (initVec (prefixParity z₀)) ≤ r} : Finset _) ×ˢ
        (univ : Finset (ZMod 2))) := by
    refine card_le_card_of_injOn φ (fun y hy => ?_) (hφ_inj.injOn)
    simp only [mem_coe, mem_product, mem_filter, mem_univ, true_and, and_true, φ] at hy ⊢
    exact hy
  rw [card_product, card_univ, ZMod.card, hball, mul_comm] at hsub
  refine hsub.trans (Nat.mul_le_mul_left 2 (sum_le_sum fun i _ => ?_))
  exact Nat.choose_le_choose i (Nat.sub_le K 1)

private theorem hammingDist_le_div_sixteen_of_fsOverlay_eq (hβ32 : 32 ≤ β) (hβ_even : 2 ∣ β)
    (X : FSInput β L) (t : Fin (β ^ L)) (k : Fin L) (hc : β / 2 ≤ baseDigit β L t.val k.val)
    {y y' : Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val)) → ZMod 2}
    (hD : ∀ q, FSAnswersOn hβ hn D t (replaceSeg hβ X t k y) q)
    (hD' : ∀ q, FSAnswersOn hβ hn D t (replaceSeg hβ X t k y') q)
    (hb : 128 * #(fsBadSet hβ hn D (replaceSeg hβ X t k y) t k.val) < β ^ L)
    (hb' : 128 * #(fsBadSet hβ hn D (replaceSeg hβ X t k y') t k.val) < β ^ L)
    (hov : fsOverlay hβ hn D (replaceSeg hβ X t k y) t k.val =
      fsOverlay hβ hn D (replaceSeg hβ X t k y') t k.val) :
    hammingDist (initVec (prefixParity y)) (initVec (prefixParity y')) ≤
      (baseDigit β L t.val k.val * β ^ (L - 1 - k.val)) / 16 := by
  let h := L - 1 - k.val
  let c := baseDigit β L t.val k.val
  let K := c * β ^ h
  have hmul := hammingDist_fs_mul_le hβ hn D X t k (by omega) y y' hD hD' hov
  have hM : β ^ L ≤ 4 * K * ((β ^ k.val + 1) / 2) := by
    have hL : β ^ L = β ^ h * β * β ^ k.val := by
      rw [← pow_succ, ← pow_add, show h + 1 + k.val = L by omega]
    have hβ2 : β ≤ 2 * c := by
      have hmod : β % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hβ_even
      dsimp only [c]; omega
    have hM2 : β ^ k.val ≤ 2 * ((β ^ k.val + 1) / 2) := by omega
    calc β ^ L = β ^ h * β * β ^ k.val := hL
      _ ≤ β ^ h * (2 * c) * (2 * ((β ^ k.val + 1) / 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hβ2) hM2
      _ = 4 * K * ((β ^ k.val + 1) / 2) := by simp only [K]; ring
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  refine (Nat.lt_of_mul_lt_mul_right (a := (β ^ k.val + 1) / 2) ?_).le
  calc hammingDist (initVec (prefixParity y)) (initVec (prefixParity y')) * 16 *
        ((β ^ k.val + 1) / 2)
      = 16 * (hammingDist (initVec (prefixParity y)) (initVec (prefixParity y')) *
          ((β ^ k.val + 1) / 2)) := by ring
    _ ≤ 16 * (#(fsBadSet hβ hn D (replaceSeg hβ X t k y) t k.val) +
          #(fsBadSet hβ hn D (replaceSeg hβ X t k y') t k.val)) :=
        Nat.mul_le_mul_left 16 hmul
    _ < K * ((β ^ k.val + 1) / 2) := by
        have : 64 * (#(fsBadSet hβ hn D (replaceSeg hβ X t k y) t k.val) +
            #(fsBadSet hβ hn D (replaceSeg hβ X t k y') t k.val)) < β ^ L := by omega
        nlinarith [hM]

private theorem card_image_fsOverlay_le (X : FSInput β L) (t : Fin (β ^ L)) (k : Fin L) (R : ℕ)
    (G : Finset (Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val)) → ZMod 2))
    (hG : ∀ y ∈ G, #(D.laterCells (fsSeg hβ hn (replaceSeg hβ X t k y) t) 0 D.init L k.val) ≤ R) :
    #(G.image fun y => fsOverlay hβ hn D (replaceSeg hβ X t k y) t k.val) ≤
      (S * 2 ^ w + 1) ^ R := by
  have hsub :
      (G.image fun y => fsOverlay hβ hn D (replaceSeg hβ X t k y) t k.val) ⊆
        ({m : Mem S w | hammingDist (fsMem hβ hn D X t k.val) m ≤ R} : Finset (Mem S w)) := by
    intro m hm
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hm
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← fsMem_replaceSeg hβ hn D X t k y]
    exact (D.hammingDist_overlayMem_le _ 0 D.init L k.val).trans (hG y hy)
  refine (card_le_card hsub).trans ((card_filter_hammingDist_le_le_pow _ R).trans ?_)
  exact Nat.pow_le_pow_left (by have := Nat.sub_le (2 ^ w) 1; nlinarith) R

private theorem four_mul_card_good_le (hβ32 : 32 ≤ β) (hβ_even : 2 ∣ β) (tu : ℕ)
    (hH : (S * 2 ^ w + 1) ^ (16 * tu) ≤ 2 ^ (β / 2))
    (X : FSInput β L) (t : Fin (β ^ L)) (k : Fin L) (hc : β / 2 ≤ baseDigit β L t.val k.val)
    (hD : ∀ y q, FSAnswersOn hβ hn D t (replaceSeg hβ X t k y) q) :
    4 * #{y : Fin (baseDigit β L t.val k.val * β ^ (L - 1 - k.val)) → ZMod 2 |
      128 * #(fsBadSet hβ hn D (replaceSeg hβ X t k y) t k.val) < β ^ L ∧
      #(D.laterCells (fsSeg hβ hn (replaceSeg hβ X t k y) t) 0 D.init L k.val) ≤
        4 * tu * β ^ (L - 1 - k.val)} ≤
      2 ^ (baseDigit β L t.val k.val * β ^ (L - 1 - k.val)) := by
  let h := L - 1 - k.val
  let c := baseDigit β L t.val k.val
  let K := c * β ^ h
  let R := 4 * tu * β ^ h
  have hc16 : 16 ≤ c := by omega
  have hK16 : 16 ≤ K := hc16.trans (Nat.le_mul_of_pos_right c (pow_pos hβ h))
  let G : Finset (Fin K → ZMod 2) :=
    {y | 128 * #(fsBadSet hβ hn D (replaceSeg hβ X t k y) t k.val) < β ^ L ∧
      #(D.laterCells (fsSeg hβ hn (replaceSeg hβ X t k y) t) 0 D.init L k.val) ≤ R}
  let ov : (Fin K → ZMod 2) → Mem S w := fun y =>
    fsOverlay hβ hn D (replaceSeg hβ X t k y) t k.val
  have himage : #(G.image ov) ≤ (S * 2 ^ w + 1) ^ R :=
    card_image_fsOverlay_le hβ hn D X t k R G fun y hy => (mem_filter.mp hy).2.2
  have hfibre : ∀ m ∈ G.image ov, #{y ∈ G | ov y = m} ≤
      2 * ∑ i ∈ range (K / 16 + 1), K.choose i := by
    intro m hm
    obtain ⟨y₀, hy₀, rfl⟩ := mem_image.mp hm
    refine (card_le_card fun y hy => ?_).trans (card_fiber_init_prefixParity_le (by omega) y₀)
    have hy' := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_univ _, hammingDist_le_div_sixteen_of_fsOverlay_eq hβ hn D hβ32
      hβ_even X t k hc (hD y) (hD y₀) (mem_filter.mp hy'.1).2.1 (mem_filter.mp hy₀).2.1 hy'.2⟩
  have hN : ((S * 2 ^ w + 1) ^ R) ^ 4 ≤ 2 ^ K := by
    calc ((S * 2 ^ w + 1) ^ R) ^ 4
        = ((S * 2 ^ w + 1) ^ (16 * tu)) ^ (β ^ h) := by
          rw [← pow_mul, ← pow_mul]; simp only [R]; ring_nf
      _ ≤ (2 ^ (β / 2)) ^ (β ^ h) := Nat.pow_le_pow_left hH _
      _ = 2 ^ ((β / 2) * β ^ h) := by rw [← pow_mul]
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hc)
  have h8 : 8 ^ 4 ≤ 2 ^ K := by
    rw [show 8 ^ 4 = 2 ^ 12 by norm_num]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hvol := Code.c_mul_sum_choose_mul_le h8 hN
  calc 4 * #G ≤ 4 * ((2 * ∑ i ∈ range (K / 16 + 1), K.choose i) * #(G.image ov)) :=
        Nat.mul_le_mul_left 4 ((card_le_mul_card_image G _ hfibre).trans (by rw [mul_comm]))
    _ = 8 * ((∑ i ∈ range (K / 16 + 1), K.choose i) * #(G.image ov)) := by ring
    _ ≤ 8 * ((∑ i ∈ range (K / 16 + 1), K.choose i) * (S * 2 ^ w + 1) ^ R) := by gcongr
    _ ≤ 2 ^ K := hvol

private theorem sum_laterCells_fsSeg_le (X : FSInput β L) (k : Fin L) :
    ∑ t : Fin (β ^ L), #(D.laterCells (fsSeg hβ hn X t) 0 D.init L k.val) ≤
      β ^ (L - 1 - k.val) * D.seqProbes (fsUpdates hβ hn X) := by
  let h := L - 1 - k.val
  calc ∑ t : Fin (β ^ L), #(D.laterCells (fsSeg hβ hn X t) 0 D.init L k.val)
      ≤ ∑ t : Fin (β ^ L),
          childProbes D (fsUpdates hβ hn X) (t.val / β ^ h) (β ^ h) :=
        sum_le_sum fun t _ => card_laterCells_fsSeg_le hβ hn D X t k
    _ = ∑ t ∈ range (β ^ (k.val + 1) * β ^ h),
          childProbes D (fsUpdates hβ hn X) (t / β ^ h) (β ^ h) := by
        have hpow : β ^ L = β ^ (k.val + 1) * β ^ h := by
          rw [← pow_add, show k.val + 1 + h = L by omega]
        rw [← hpow, Fin.sum_univ_eq_sum_range (fun t =>
          childProbes D (fsUpdates hβ hn X) (t / β ^ h) (β ^ h))]
    _ = β ^ h * ∑ b ∈ range (β ^ (k.val + 1)),
          childProbes D (fsUpdates hβ hn X) b (β ^ h) :=
        sum_div_childProbes_eq (pow_pos hβ h) (β ^ (k.val + 1))
          (fun b => childProbes D (fsUpdates hβ hn X) b (β ^ h))
    _ = β ^ h * D.seqProbes (fsUpdates hβ hn X) := by
        congr 1
        refine sum_childProbes_eq_seqProbes D (fsUpdates hβ hn X) ?_
        rw [length_fsUpdates, ← pow_add, show k.val + 1 + h = L by omega]

private theorem add_half_mul_pow_lt {β L : ℕ} (hβ : 0 < β) (hβ2 : 2 ∣ β) (k : Fin L)
    (t : Fin (β ^ L)) (hnot : baseDigit β L t.val k.val < β / 2) :
    t.val + (β / 2) * β ^ (L - 1 - k.val) < β ^ L := by
  let h := L - 1 - k.val
  let m := β / 2
  have hm2 : 2 * m = β := Nat.mul_div_cancel' hβ2
  have hpowL : β ^ L = β ^ k.val * (β * β ^ h) := by
    rw [← pow_succ', ← pow_add, show k.val + (h + 1) = L by omega]
  rw [baseDigit, Cslib.Radix.digit_eq_div_pow_mod] at hnot
  set q := t.val / β ^ h
  have hdm : t.val = q * β ^ h + t.val % β ^ h := by
    rw [mul_comm]; exact (Nat.div_add_mod t.val (β ^ h)).symm
  have hq : q / β < β ^ k.val := by
    have hq_mul : q < β ^ k.val * β := Nat.div_lt_of_lt_mul (by
      calc t.val < β ^ L := t.isLt
        _ = β ^ h * (β ^ k.val * β) := by rw [hpowL]; ring)
    exact Nat.div_lt_of_lt_mul (by simpa [mul_comm β (β ^ k.val)] using hq_mul)
  have hrem : q % β + m < β := by omega
  have hqm : q = (q / β) * β + q % β := by
    rw [mul_comm]; exact (Nat.div_add_mod q β).symm
  calc t.val + m * β ^ h
      = (q * β ^ h + t.val % β ^ h) + m * β ^ h := by nth_rw 1 [hdm]
    _ = ((q / β) * β + (q % β + m)) * β ^ h + t.val % β ^ h := by
        nth_rw 1 [hqm]; ring
    _ < ((q / β) * β + β) * β ^ h := by
        have hrm := Nat.mod_lt t.val (pow_pos hβ h)
        nlinarith [pow_pos hβ h]
    _ = (q / β + 1) * (β * β ^ h) := by ring
    _ ≤ β ^ k.val * (β * β ^ h) := Nat.mul_le_mul_right _ hq
    _ = β ^ L := hpowL.symm

private theorem baseDigit_add_half_mul_pow {β L : ℕ} (hβ : 0 < β) (hβ2 : 2 ∣ β) (k : Fin L)
    (t : ℕ) (hnot : baseDigit β L t k.val < β / 2) :
    β / 2 ≤ baseDigit β L (t + (β / 2) * β ^ (L - 1 - k.val)) k.val := by
  let h := L - 1 - k.val
  let m := β / 2
  have hm2 : 2 * m = β := Nat.mul_div_cancel' hβ2
  rw [baseDigit, Cslib.Radix.digit_eq_div_pow_mod] at hnot ⊢
  change t / β ^ h % β < m at hnot
  change m ≤ (t + m * β ^ h) / β ^ h % β
  rw [Nat.add_mul_div_right _ _ (pow_pos hβ h)]
  stride_omega

private theorem baseDigit_sub_half_mul_pow {β L : ℕ} (hβ : 0 < β) (hβ2 : 2 ∣ β) (k : Fin L)
    (t' : ℕ) (hmle : β / 2 ≤ baseDigit β L t' k.val) :
    (β / 2) * β ^ (L - 1 - k.val) ≤ t' ∧
      ¬ (β / 2 ≤ baseDigit β L (t' - (β / 2) * β ^ (L - 1 - k.val)) k.val) := by
  let h := L - 1 - k.val
  let m := β / 2
  have hm2 : 2 * m = β := Nat.mul_div_cancel' hβ2
  rw [baseDigit, Cslib.Radix.digit_eq_div_pow_mod] at hmle ⊢
  set q' := t' / β ^ h
  have hpow : 0 < β ^ h := pow_pos hβ h
  have hm_le_q : m ≤ q' := by stride_omega
  refine ⟨by stride_omega, ?_⟩
  change ¬ m ≤ (t' - m * β ^ h) / β ^ h % β
  rw [Nat.mul_comm m (β ^ h), Nat.sub_mul_div]
  stride_omega

private theorem pow_le_two_mul_card_goodDigit {β L : ℕ} (hβ : 0 < β) (hβ2 : 2 ∣ β)
    (k : Fin L) :
    β ^ L ≤ 2 * #{t : Fin (β ^ L) | β / 2 ≤ baseDigit β L t.val k.val} := by
  let h := L - 1 - k.val
  let m := β / 2
  have hbij :
      #{t : Fin (β ^ L) | ¬ m ≤ baseDigit β L t.val k.val} =
        #{t : Fin (β ^ L) | m ≤ baseDigit β L t.val k.val} := by
    refine card_bij
      (fun t ht => ⟨t.val + m * β ^ h,
        add_half_mul_pow_lt hβ hβ2 k t (Nat.lt_of_not_ge (mem_filter.mp ht).2)⟩)
      (fun t ht => mem_filter.mpr ⟨mem_univ _,
        baseDigit_add_half_mul_pow hβ hβ2 k t.val (Nat.lt_of_not_ge (mem_filter.mp ht).2)⟩)
      (fun t₁ _ t₂ _ heq => Fin.ext (by have hval := congrArg Fin.val heq; dsimp at hval; omega))
      (fun t' ht' => by
        obtain ⟨hlt_pow, hnot⟩ := baseDigit_sub_half_mul_pow hβ hβ2 k t'.val (mem_filter.mp ht').2
        exact ⟨⟨t'.val - m * β ^ h, by omega⟩, mem_filter.mpr ⟨mem_univ _, hnot⟩,
          Fin.ext (by dsimp only [m, h] at hlt_pow ⊢; omega)⟩)
  have hcomp := card_filter_add_card_filter_not (s := (univ : Finset (Fin (β ^ L))))
    (fun t : Fin (β ^ L) => m ≤ baseDigit β L t.val k.val)
  rw [add_comm, hbij, card_univ, Fintype.card_fin] at hcomp
  dsimp only [m] at hcomp
  omega

private theorem three_mul_card_le_bad_add_heavy {tu : ℕ} (hβ32 : 32 ≤ β) (hβ2 : 2 ∣ β)
    (hD : ∀ t X q, FSAnswersOn hβ hn D t X q)
    (hH : (S * 2 ^ w + 1) ^ (16 * tu) ≤ 2 ^ (β / 2))
    (k : Fin L) (t : Fin (β ^ L)) (hct : β / 2 ≤ baseDigit β L t.val k.val) :
    3 * Fintype.card (FSInput β L) ≤
      4 * #{X : FSInput β L | β ^ L ≤ 128 * #(fsBadSet hβ hn D X t k.val)} +
      4 * #{X : FSInput β L |
        4 * tu * β ^ (L - 1 - k.val) < #(D.laterCells (fsSeg hβ hn X t) 0 D.init L k.val)} := by
  let U := Fintype.card (FSInput β L)
  let h := L - 1 - k.val
  let K := baseDigit β L t.val k.val * β ^ h
  let P_good : FSInput β L → Prop := fun X =>
    128 * #(fsBadSet hβ hn D X t k.val) < β ^ L ∧
      #(D.laterCells (fsSeg hβ hn X t) 0 D.init L k.val) ≤ 4 * tu * β ^ h
  have hXsum : 4 * (2 ^ K * #{X : FSInput β L | P_good X}) ≤ U * 2 ^ K := by
    have hstep :
        ∑ X : FSInput β L, 4 * #{y : Fin K → ZMod 2 | P_good (replaceSeg hβ X t k y)} ≤
          ∑ _X : FSInput β L, 2 ^ K :=
      sum_le_sum fun X _ =>
        four_mul_card_good_le hβ hn D hβ32 hβ2 tu hH X t k hct (fun y q => hD t _ q)
    rw [← mul_sum, sum_const, card_univ, smul_eq_mul] at hstep
    simp_rw [card_filter] at hstep ⊢
    rw [sum_replaceSeg hβ (fun X => if P_good X then 1 else 0) t k] at hstep
    simpa [U] using hstep
  have hleU : 4 * #{X : FSInput β L | P_good X} ≤ U := by
    refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (by norm_num : 0 < 2) K)
    calc 4 * #{X : FSInput β L | P_good X} * 2 ^ K
        = 4 * (2 ^ K * #{X : FSInput β L | P_good X}) := by ring
      _ ≤ U * 2 ^ K := hXsum
  have hcover :
      U ≤ #{X : FSInput β L | P_good X} +
        #{X : FSInput β L | β ^ L ≤ 128 * #(fsBadSet hβ hn D X t k.val)} +
        #{X : FSInput β L |
          4 * tu * β ^ h < #(D.laterCells (fsSeg hβ hn X t) 0 D.init L k.val)} := by
    have huniv : (univ : Finset (FSInput β L)) ⊆
        (univ.filter P_good) ∪
          (univ.filter fun X => β ^ L ≤ 128 * #(fsBadSet hβ hn D X t k.val)) ∪
          (univ.filter fun X =>
            4 * tu * β ^ h < #(D.laterCells (fsSeg hβ hn X t) 0 D.init L k.val)) := by
      intro X _
      simp only [mem_union, mem_filter, mem_univ, true_and, P_good]
      omega
    calc U = #(univ : Finset (FSInput β L)) := (card_univ).symm
      _ ≤ _ := (card_le_card huniv).trans
          ((card_union_le _ _).trans (add_le_add (card_union_le _ _) le_rfl))
  dsimp only [U, h] at hleU hcover
  omega

private theorem eight_mul_sum_heavy_later_le {tu : ℕ}
    (htu : ∑ X : FSInput β L, D.seqProbes (fsUpdates hβ hn X) ≤
      Fintype.card (FSInput β L) * (β ^ L * tu)) (k : Fin L) :
    8 * ∑ t : Fin (β ^ L), #{X : FSInput β L |
        4 * tu * β ^ (L - 1 - k.val) < #(D.laterCells (fsSeg hβ hn X t) 0 D.init L k.val)} ≤
      2 * Fintype.card (FSInput β L) * β ^ L := by
  let U := Fintype.card (FSInput β L)
  let h := L - 1 - k.val
  have htot :
      ∑ t : Fin (β ^ L), ∑ X : FSInput β L,
          #(D.laterCells (fsSeg hβ hn X t) 0 D.init L k.val) ≤
        β ^ h * (U * (β ^ L * tu)) := by
    rw [sum_comm]
    calc ∑ X : FSInput β L, ∑ t : Fin (β ^ L),
          #(D.laterCells (fsSeg hβ hn X t) 0 D.init L k.val)
        ≤ ∑ X : FSInput β L, β ^ h * D.seqProbes (fsUpdates hβ hn X) :=
          sum_le_sum fun X _ => sum_laterCells_fsSeg_le hβ hn D X k
      _ = β ^ h * ∑ X : FSInput β L, D.seqProbes (fsUpdates hβ hn X) := (mul_sum _ _ _).symm
      _ ≤ β ^ h * (U * (β ^ L * tu)) := Nat.mul_le_mul_left _ htu
  rcases Nat.eq_zero_or_pos tu with rfl | htu_pos
  · have hzero : ∀ X : FSInput β L, D.seqProbes (fsUpdates hβ hn X) = 0 := by simpa using htu
    have hl0 : ∀ X t, D.laterCells (fsSeg hβ hn X t) 0 D.init L k.val = ∅ := fun X => by
      simpa [hzero X] using sum_laterCells_fsSeg_le hβ hn D X k
    simp [hl0]
  · have hmarkov :
        (4 * tu * β ^ h) * ∑ t : Fin (β ^ L), #{X : FSInput β L |
            4 * tu * β ^ h < #(D.laterCells (fsSeg hβ hn X t) 0 D.init L k.val)} ≤
          (tu * β ^ h) * (U * β ^ L) := by
      calc (4 * tu * β ^ h) * ∑ t : Fin (β ^ L), #{X : FSInput β L |
              4 * tu * β ^ h < #(D.laterCells (fsSeg hβ hn X t) 0 D.init L k.val)}
          = ∑ t : Fin (β ^ L), ∑ X : FSInput β L,
              (if 4 * tu * β ^ h < #(D.laterCells (fsSeg hβ hn X t) 0 D.init L k.val)
               then 4 * tu * β ^ h else 0) := by
            simp_rw [card_filter, mul_sum]
            refine sum_congr rfl fun t _ => sum_congr rfl fun X _ => by split_ifs <;> simp
        _ ≤ ∑ t : Fin (β ^ L), ∑ X : FSInput β L,
              #(D.laterCells (fsSeg hβ hn X t) 0 D.init L k.val) :=
            sum_le_sum fun t _ => sum_le_sum fun X _ => by split_ifs <;> omega
        _ ≤ β ^ h * (U * (β ^ L * tu)) := htot
        _ = (tu * β ^ h) * (U * β ^ L) := by ring
    have hdiv4 :
        4 * ∑ t : Fin (β ^ L), #{X : FSInput β L |
            4 * tu * β ^ h < #(D.laterCells (fsSeg hβ hn X t) 0 D.init L k.val)} ≤
          U * β ^ L :=
      Nat.le_of_mul_le_mul_left (by convert hmarkov using 1; ring)
        (Nat.mul_pos htu_pos (pow_pos hβ h))
    linarith

private theorem card_fs_mul_le_sum_fsBadSet_epoch {tu : ℕ} (hβ32 : 32 ≤ β) (hβ2 : 2 ∣ β)
    (hD : ∀ t X q, FSAnswersOn hβ hn D t X q)
    (htu : ∑ X : FSInput β L, D.seqProbes (fsUpdates hβ hn X) ≤
      Fintype.card (FSInput β L) * (β ^ L * tu))
    (hH : (S * 2 ^ w + 1) ^ (16 * tu) ≤ 2 ^ (β / 2)) (k : Fin L) :
    Fintype.card (FSInput β L) * (β ^ L) ^ 2 ≤
      1024 * ∑ X : FSInput β L, ∑ t : Fin (β ^ L), #(fsBadSet hβ hn D X t k.val) := by
  let U := Fintype.card (FSInput β L)
  let h := L - 1 - k.val
  let GoodT : Finset (Fin (β ^ L)) := univ.filter fun t : Fin (β ^ L) =>
    β / 2 ≤ baseDigit β L t.val k.val
  have hgoodT : β ^ L ≤ 2 * #GoodT := pow_le_two_mul_card_goodDigit hβ hβ2 k
  have hsumT :
      3 * U * #GoodT ≤
        4 * ∑ t : Fin (β ^ L), #{X : FSInput β L | β ^ L ≤ 128 * #(fsBadSet hβ hn D X t k.val)} +
        4 * ∑ t : Fin (β ^ L), #{X : FSInput β L |
          4 * tu * β ^ h < #(D.laterCells (fsSeg hβ hn X t) 0 D.init L k.val)} := by
    have h1 : 3 * U * #GoodT = ∑ _t ∈ GoodT, (3 * U) := by
      rw [sum_const, smul_eq_mul, mul_comm]
    have h2 := sum_le_sum fun t (ht : t ∈ GoodT) =>
      three_mul_card_le_bad_add_heavy hβ hn D hβ32 hβ2 hD hH k t (mem_filter.mp ht).2
    rw [← h1, sum_add_distrib, ← mul_sum, ← mul_sum] at h2
    exact h2.trans (add_le_add (Nat.mul_le_mul_left 4 (sum_le_sum_of_subset (subset_univ _)))
      (Nat.mul_le_mul_left 4 (sum_le_sum_of_subset (subset_univ _))))
  have hlat := eight_mul_sum_heavy_later_le hβ hn D htu k
  have hbad_single :
      U * β ^ L ≤
        8 * ∑ t : Fin (β ^ L),
          #{X : FSInput β L | β ^ L ≤ 128 * #(fsBadSet hβ hn D X t k.val)} := by
    have h2 : 3 * (U * β ^ L) ≤
        8 * ∑ t : Fin (β ^ L), #{X : FSInput β L | β ^ L ≤ 128 * #(fsBadSet hβ hn D X t k.val)} +
        8 * ∑ t : Fin (β ^ L), #{X : FSInput β L |
          4 * tu * β ^ h < #(D.laterCells (fsSeg hβ hn X t) 0 D.init L k.val)} := by
      calc 3 * (U * β ^ L) = 3 * U * β ^ L := by ring
        _ ≤ 3 * U * (2 * #GoodT) := Nat.mul_le_mul_left _ hgoodT
        _ = 2 * (3 * U * #GoodT) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left 2 hsumT).trans_eq (by ring)
    have h3 : 3 * (U * β ^ L) ≤
        8 * ∑ t : Fin (β ^ L), #{X : FSInput β L | β ^ L ≤ 128 * #(fsBadSet hβ hn D X t k.val)} +
          2 * (U * β ^ L) :=
      h2.trans ((Nat.add_le_add_left hlat _).trans_eq (by ring))
    omega
  calc U * (β ^ L) ^ 2 = β ^ L * (U * β ^ L) := by ring
    _ ≤ β ^ L * (8 * ∑ t : Fin (β ^ L),
          #{X : FSInput β L | β ^ L ≤ 128 * #(fsBadSet hβ hn D X t k.val)}) :=
        Nat.mul_le_mul_left _ hbad_single
    _ = 8 * ∑ t : Fin (β ^ L), ∑ X : FSInput β L,
          (if β ^ L ≤ 128 * #(fsBadSet hβ hn D X t k.val) then β ^ L else 0) := by
        rw [mul_left_comm, mul_sum]
        refine congrArg (8 * ·) (sum_congr rfl fun t _ => ?_)
        simp_rw [card_filter, mul_sum]
        refine sum_congr rfl fun X _ => by split_ifs <;> simp
    _ ≤ 8 * ∑ t : Fin (β ^ L), ∑ X : FSInput β L, (128 * #(fsBadSet hβ hn D X t k.val)) :=
        Nat.mul_le_mul_left 8 (sum_le_sum fun t _ => sum_le_sum fun X _ => by
          split_ifs with hb
          · exact hb
          · exact Nat.zero_le _)
    _ = 1024 * ∑ X : FSInput β L, ∑ t : Fin (β ^ L), #(fsBadSet hβ hn D X t k.val) := by
        rw [sum_comm]; simp only [← mul_sum]; ring

private theorem sum_card_fsBadSet_le_sum_probes (X : FSInput β L) (t : Fin (β ^ L)) :
    ∑ k : Fin L, #(fsBadSet hβ hn D X t k.val) ≤
      ∑ q : Fin (β ^ L),
        (D.step t.val (.query (fsQueryIdx hn q))).probes (D.runSeq (fsPrefix hβ hn X t)).2 := by
  calc ∑ k : Fin L, #(fsBadSet hβ hn D X t k.val)
      = ∑ k : Fin L, ∑ q : Fin (β ^ L),
          (if ((fsQuery hn D t q).probedCells (fsMem hβ hn D X t L) ∩
              D.lastCells (fsSeg hβ hn X t) 0 D.init L k.val).Nonempty then 1 else 0) :=
        sum_congr rfl fun k _ => by simp only [fsBadSet, card_filter]
    _ = ∑ q : Fin (β ^ L), ∑ k : Fin L,
          (if ((fsQuery hn D t q).probedCells (fsMem hβ hn D X t L) ∩
              D.lastCells (fsSeg hβ hn X t) 0 D.init L k.val).Nonempty then 1 else 0) :=
        sum_comm
    _ = ∑ q : Fin (β ^ L), #{k ∈ range L |
          ((fsQuery hn D t q).probedCells (fsMem hβ hn D X t L) ∩
            D.lastCells (fsSeg hβ hn X t) 0 D.init L k).Nonempty} := by
        refine sum_congr rfl fun q _ => ?_
        rw [Fin.sum_univ_eq_sum_range (fun k =>
          if ((fsQuery hn D t q).probedCells (fsMem hβ hn D X t L) ∩
            D.lastCells (fsSeg hβ hn X t) 0 D.init L k).Nonempty then 1 else 0),
          ← card_filter]
    _ ≤ ∑ q : Fin (β ^ L), #((fsQuery hn D t q).probedCells (fsMem hβ hn D X t L)) :=
        sum_le_sum fun q _ => D.card_filter_lastCells_le (fsSeg hβ hn X t) 0 D.init L _
    _ ≤ ∑ q : Fin (β ^ L), (fsQuery hn D t q).probes (fsMem hβ hn D X t L) :=
        sum_le_sum fun q _ => (fsQuery hn D t q).card_probedCells_le_probes _
    _ = ∑ q : Fin (β ^ L),
          (D.step t.val (.query (fsQueryIdx hn q))).probes (D.runSeq (fsPrefix hβ hn X t)).2 :=
        sum_congr rfl fun q _ => by rw [runSeq_fsPrefix]; rfl

/-- **Amortized Fredman–Saks lower bound (sum form):** on the uniform distribution over
`(X, t, q)`, any deterministic `IndexedScheme` answering all `(t, X, q)` instances of the
amortized chronogram with average update probes `≤ β ^ L * tu` satisfies
`#FSInput * (β ^ L) ^ 2 * L ≤ 1024 * ∑ X, ∑ t, ∑ q, queryProbes`. -/
theorem card_fs_mul_le_sum_probes {tu : ℕ} (hβ32 : 32 ≤ β) (hβ2 : 2 ∣ β)
    (hD : ∀ t X q, FSAnswersOn hβ hn D t X q)
    (htu : ∑ X : FSInput β L, D.seqProbes (fsUpdates hβ hn X) ≤
      Fintype.card (FSInput β L) * (β ^ L * tu))
    (hH : (S * 2 ^ w + 1) ^ (16 * tu) ≤ 2 ^ (β / 2)) :
    Fintype.card (FSInput β L) * (β ^ L) ^ 2 * L ≤
      1024 * ∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L),
        (D.step t.val (.query (fsQueryIdx hn q))).probes (D.runSeq (fsPrefix hβ hn X t)).2 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp only [mul_zero, Nat.zero_le]
  calc Fintype.card (FSInput β L) * (β ^ L) ^ 2 * L
      = ∑ _k : Fin L, Fintype.card (FSInput β L) * (β ^ L) ^ 2 := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    _ ≤ ∑ k : Fin L, 1024 * ∑ X : FSInput β L, ∑ t : Fin (β ^ L),
          #(fsBadSet hβ hn D X t k.val) :=
        sum_le_sum fun k _ => card_fs_mul_le_sum_fsBadSet_epoch hβ hn D hβ32 hβ2 hD htu hH k
    _ = 1024 * ∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ k : Fin L,
        #(fsBadSet hβ hn D X t k.val) := by
        rw [← mul_sum, sum_comm]
        refine congrArg (1024 * ·) (sum_congr rfl fun X _ => sum_comm)
    _ ≤ 1024 * ∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L),
          (D.step t.val (.query (fsQueryIdx hn q))).probes (D.runSeq (fsPrefix hβ hn X t)).2 :=
        Nat.mul_le_mul_left 1024 (sum_le_sum fun X _ => sum_le_sum fun t _ =>
          sum_card_fsBadSet_le_sum_probes hβ hn D X t)

private theorem le_mul_of_card_fs_mul_le {β L rhs : ℕ} (hβ : 0 < β)
    (h : Fintype.card (FSInput β L) * (β ^ L) ^ 2 * L ≤
      Fintype.card (FSInput β L) * (β ^ L) ^ 2 * rhs) :
    L ≤ rhs :=
  Nat.le_of_mul_le_mul_left h (Nat.mul_pos Fintype.card_pos (pow_pos (pow_pos hβ L) 2))

private theorem le_mul_of_query_probe_bound {β L n S w tu tq : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n)
    (D : IndexedScheme (Op n) Result S w) (hβ32 : 32 ≤ β) (hβ2 : 2 ∣ β)
    (hD : ∀ t X q, FSAnswersOn hβ hn D t X q)
    (htu : ∑ X : FSInput β L, D.seqProbes (fsUpdates hβ hn X) ≤
      Fintype.card (FSInput β L) * (β ^ L * tu))
    (htq : ∀ X t q, (D.step t.val (.query (fsQueryIdx hn q))).probes
      (D.runSeq (fsPrefix hβ hn X t)).2 ≤ tq)
    (hH : (S * 2 ^ w + 1) ^ (16 * tu) ≤ 2 ^ (β / 2)) :
    L ≤ 1024 * tq := by
  have hsum := card_fs_mul_le_sum_probes hβ hn D hβ32 hβ2 hD htu hH
  have hq :
      ∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L),
        (D.step t.val (.query (fsQueryIdx hn q))).probes (D.runSeq (fsPrefix hβ hn X t)).2 ≤
        Fintype.card (FSInput β L) * (β ^ L) ^ 2 * tq := by
    calc ∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L),
            (D.step t.val (.query (fsQueryIdx hn q))).probes (D.runSeq (fsPrefix hβ hn X t)).2
        ≤ ∑ _X : FSInput β L, ∑ _t : Fin (β ^ L), ∑ _q : Fin (β ^ L), tq :=
          sum_le_sum fun X _ => sum_le_sum fun t _ => sum_le_sum fun q _ => htq X t q
      _ = Fintype.card (FSInput β L) * (β ^ L) ^ 2 * tq := by
          simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  exact le_mul_of_card_fs_mul_le hβ (hsum.trans ((Nat.mul_le_mul_left 1024 hq).trans_eq (by ring)))

/-- **Amortized Fredman–Saks lower bound (probe-depth form).** -/
theorem le_mul_of_amortized {tu tq : ℕ} (hβ32 : 32 ≤ β) (hβ2 : 2 ∣ β)
    (hD : AnswersQueries D)
    (htu : ∑ X : FSInput β L, D.seqProbes (fsUpdates hβ hn X) ≤
      Fintype.card (FSInput β L) * (β ^ L * tu))
    (htq : ∀ X t q, (D.step t.val (.query (fsQueryIdx hn q))).probes
      (D.runSeq (fsPrefix hβ hn X t)).2 ≤ tq)
    (hH : (S * 2 ^ w + 1) ^ (16 * tu) ≤ 2 ^ (β / 2)) :
    L ≤ 1024 * tq :=
  le_mul_of_query_probe_bound hβ hn D hβ32 hβ2
    (fun t X q => hD.fsAnswersOn hβ hn D t X q) htu htq hH

end AmortizedLowerBound

private theorem two_dvd_max32_mul (m k : ℕ) (hm : 2 ∣ m) : 2 ∣ max 32 (m * k) := by
  by_cases h : 32 ≤ m * k
  · rw [max_eq_right h]
    exact dvd_mul_of_dvd_left hm k
  · rw [max_eq_left (by omega)]
    exact ⟨16, by norm_num⟩

private theorem pow_add_one_mul_le_two_pow_half {S c w k beta : ℕ}
    (hS : S ≤ 2 ^ (c * w)) (hk : 2 * k * ((c + 1) * w + 1) ≤ beta) :
    (S * 2 ^ w + 1) ^ k ≤ 2 ^ (beta / 2) := by
  have h1 : S * 2 ^ w + 1 ≤ 2 ^ ((c + 1) * w + 1) := by
    have hmul : S * 2 ^ w ≤ 2 ^ (c * w) * 2 ^ w := Nat.mul_le_mul_right _ hS
    have hpow : 2 ^ (c * w) * 2 ^ w = 2 ^ ((c + 1) * w) := by
      rw [← pow_add]; congr 1; ring
    have hpos : 1 ≤ 2 ^ ((c + 1) * w) := Nat.one_le_pow _ 2 (by norm_num)
    rw [pow_succ']
    omega
  have hk' : 2 * (k * ((c + 1) * w + 1)) ≤ beta := by
    simpa [mul_assoc] using hk
  calc (S * 2 ^ w + 1) ^ k ≤ (2 ^ ((c + 1) * w + 1)) ^ k := Nat.pow_le_pow_left h1 k
    _ = 2 ^ (k * ((c + 1) * w + 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (beta / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem log_le_of_fs_params {n S c w m k Tu rhs : ℕ} (hS : S ≤ 2 ^ (c * w))
    (hm : m = 2 * k)
    (hstep : ∀ {β L : ℕ}, 0 < β → β ^ L ≤ n →
      32 ≤ β → 2 ∣ β → (S * 2 ^ w + 1) ^ (k * Tu) ≤ 2 ^ (β / 2) → L ≤ rhs) :
    Nat.log (max 32 (m * Tu * ((c + 1) * w + 1))) n ≤ rhs := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [Nat.log_zero_right, Nat.zero_le]
  let β := max 32 (m * Tu * ((c + 1) * w + 1))
  have hβ32 : 32 ≤ β := le_max_left _ _
  have hβ2 : 2 ∣ β := two_dvd_max32_mul (m * Tu) _ ⟨k * Tu, by rw [hm]; ring⟩
  have hH : (S * 2 ^ w + 1) ^ (k * Tu) ≤ 2 ^ (β / 2) :=
    pow_add_one_mul_le_two_pow_half hS (by
      calc 2 * (k * Tu) * ((c + 1) * w + 1) = m * Tu * ((c + 1) * w + 1) := by rw [hm]; ring
        _ ≤ β := le_max_right _ _)
  exact hstep (by omega) (Nat.pow_log_le_self β hn0.ne') hβ32 hβ2 hH

private theorem initPot_add_pow_mul_le {β L initPot tu : ℕ} (hβ : 0 < β) :
    initPot + β ^ L * tu ≤ β ^ L * (initPot + tu) := by
  have hinit : initPot ≤ β ^ L * initPot := Nat.le_mul_of_pos_left initPot (Nat.one_le_pow L β hβ)
  linarith

private theorem runSeq_fsFullSeq_fst {β L n S w : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n)
    (D : IndexedScheme (Op n) Result S w) (X : FSInput β L) (t q : Fin (β ^ L)) :
    (D.runSeq (fsFullSeq hβ hn X t q)).1 =
      (D.runSeq (fsPrefix hβ hn X t)).1 ++
        [⟨.query (fsQueryIdx hn q),
          ((D.step t.val (.query (fsQueryIdx hn q))).run
            (D.runSeq (fsPrefix hβ hn X t)).2).1⟩] := by
  unfold IndexedScheme.runSeq fsFullSeq
  rw [D.runInterval_append, zero_add, length_fsPrefix]
  rfl

private theorem mem_fsUpdates_isUpdate {β L n : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n)
    (X : FSInput β L) {o : Op n} (ho : o ∈ fsUpdates hβ hn X) :
    ∃ i b, o = .update i b := by
  rw [fsUpdates, List.mem_ofFn] at ho
  obtain ⟨s, rfl⟩ := ho
  exact ⟨_, _, rfl⟩

private theorem mem_fsPrefix_isUpdate {β L n : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n)
    (X : FSInput β L) (t : Fin (β ^ L)) {o : Op n} (ho : o ∈ fsPrefix hβ hn X t) :
    ∃ i b, o = .update i b :=
  mem_fsUpdates_isUpdate hβ hn X (List.mem_of_mem_take ho)

/-- **Fredman–Saks amortized lower bound** [FredmanSaks1989] for dynamic prefix parity:
any deterministic step-indexed scheme with `S ≤ 2 ^ (c * w)` cells of `w` bits answering prefix
parity queries with amortized update cost `≤ initPot + ops.length * tu` on update-only sequences
and query probes `(D.step ops.length (.query i)).probes (D.runSeq ops).2 ≤ tq` on reachable
post-update memories satisfies
`Nat.log (max 32 (32 * (initPot + tu) * ((c + 1) * w + 1))) n ≤ 1024 * tq`. -/
theorem log_le_of_amortized {n S c w initPot tu tq : ℕ}
    (D : IndexedScheme (Op n) Result S w) (hD : AnswersQueries D)
    (hS : S ≤ 2 ^ (c * w))
    (htu : ∀ ops : List (Op n), (∀ o ∈ ops, ∃ i b, o = .update i b) →
      D.seqProbes ops ≤ initPot + ops.length * tu)
    (htq : ∀ ops : List (Op n), (∀ o ∈ ops, ∃ j b, o = .update j b) →
      ∀ i, (D.step ops.length (.query i)).probes (D.runSeq ops).2 ≤ tq) :
    Nat.log (max 32 (32 * (initPot + tu) * ((c + 1) * w + 1))) n ≤ 1024 * tq :=
  log_le_of_fs_params (m := 32) (k := 16) (Tu := initPot + tu) hS rfl
    fun {β L} hβ hn hβ32 hβ2 hH =>
      le_mul_of_amortized hβ hn D hβ32 hβ2 hD
        (calc ∑ X : FSInput β L, D.seqProbes (fsUpdates hβ hn X)
            ≤ ∑ _X : FSInput β L, (β ^ L * (initPot + tu)) :=
              sum_le_sum fun X _ => by
                have hseq := htu (fsUpdates hβ hn X) fun _ ho => mem_fsUpdates_isUpdate hβ hn X ho
                rw [length_fsUpdates] at hseq
                exact hseq.trans (initPot_add_pow_mul_le hβ)
          _ = Fintype.card (FSInput β L) * (β ^ L * (initPot + tu)) := by
              rw [sum_const, card_univ, smul_eq_mul])
        (fun X t q => by
          simpa only [length_fsPrefix] using
            htq (fsPrefix hβ hn X t) (fun _ ho => mem_fsPrefix_isUpdate hβ hn X t ho)
              (fsQueryIdx hn q))
        hH

/-- Word-sized (`S ≤ 2 ^ w`, zero initial potential) specialization of `log_le_of_amortized`,
assuming query probes `(D.step ops.length (.query i)).probes (D.runSeq ops).2 ≤ tq` on reachable
post-update memories. -/
theorem log_le_of_amortized_word {n S w tu tq : ℕ}
    (D : IndexedScheme (Op n) Result S w) (hD : AnswersQueries D)
    (hS : S ≤ 2 ^ w)
    (htu : ∀ ops : List (Op n), (∀ o ∈ ops, ∃ i b, o = .update i b) →
      D.seqProbes ops ≤ ops.length * tu)
    (htq : ∀ ops : List (Op n), (∀ o ∈ ops, ∃ j b, o = .update j b) →
      ∀ i, (D.step ops.length (.query i)).probes (D.runSeq ops).2 ≤ tq) :
    Nat.log (max 32 (32 * tu * (2 * w + 1))) n ≤ 1024 * tq := by
  simpa only [zero_add, one_mul] using
    log_le_of_amortized (c := 1) (initPot := 0) D hD (by simpa only [one_mul] using hS)
      (fun ops hops => by simpa only [zero_add] using htu ops hops) htq

/-! ### Las Vegas randomized Fredman–Saks lower bound via two-budget Yao averaging -/

section RandomizedLowerBound

private def opUniv (n : ℕ) : Finset (Op n) :=
  (univ.image fun p : Fin n × ZMod 2 => Op.update p.1 p.2) ∪ (univ.image Op.query)

private theorem mem_opUniv {n : ℕ} (o : Op n) : o ∈ opUniv n := by
  cases o with
  | update i b =>
    exact mem_union_left _ (mem_image.mpr ⟨(i, b), mem_univ _, rfl⟩)
  | query i =>
    exact mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)

/-- **Zero-error (Las Vegas) correctness** for a randomized cell-probe scheme on dynamic prefix
parity: every supported transcript of `P.runSeq (ops ++ [.query i])` outputs
`prefixParity (arrayOf ops) i` on its final query. -/
@[expose] def AnswersQueriesRandomized {n S w : ℕ}
    (P : Randomized.Scheme (Op n) Result S w) : Prop :=
  ∀ (ops : List (Op n)) (i : Fin n),
    ∀ tr ∈ ((P.runSeq (ops ++ [.query i])).map Prod.fst).support,
      tr.getLast? = some ⟨.query i, prefixParity (arrayOf ops) i⟩

private theorem fsAnswersOn_of_mem_indexedSchemeLaw {β L n S w : ℕ} (hβ : 0 < β)
    (hn : β ^ L ≤ n) [∀ o : Op n, Inhabited (Result o)]
    (P : Randomized.Scheme (Op n) Result S w) {horizon : ℕ} (opsAlphabet : Finset (Op n))
    (hP : ∀ (t : Fin (β ^ L)) (X : FSInput β L) (q : Fin (β ^ L)),
      ∀ tr ∈ ((P.runSeq (fsFullSeq hβ hn X t q)).map Prod.fst).support,
        tr.getLast? = some ⟨.query (fsQueryIdx hn q), fsAnswer t X q⟩)
    {D : IndexedScheme (Op n) Result S w}
    (hD : D ∈ (P.indexedSchemeLaw horizon opsAlphabet).support)
    (hhor : β ^ L + 1 ≤ horizon) (halph : ∀ o : Op n, o ∈ opsAlphabet)
    (t : Fin (β ^ L)) (X : FSInput β L) (q : Fin (β ^ L)) :
    FSAnswersOn hβ hn D t X q := by
  have hlen : (fsFullSeq hβ hn X t q).length ≤ horizon := by
    rw [length_fsFullSeq]; omega
  have hlaw := P.runSeq_eq_indexedSchemeLaw_bind hlen (fun o _ => halph o)
  have htr :
      (D.runSeq (fsFullSeq hβ hn X t q)).1 ∈
        ((P.runSeq (fsFullSeq hβ hn X t q)).map Prod.fst).support := by
    rw [hlaw, PMF.mem_support_map_iff]
    exact ⟨((D.runSeq (fsFullSeq hβ hn X t q)).1, D.seqProbes (fsFullSeq hβ hn X t q)),
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨D, hD, by simp⟩, rfl⟩
  have hlast := hP t X q (D.runSeq (fsFullSeq hβ hn X t q)).1 htr
  rw [runSeq_fsFullSeq_fst hβ hn D X t q] at hlast
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
    Option.some.injEq] at hlast
  exact eq_of_heq (Sigma.ext_iff.mp hlast).2

private theorem tsum_indexedSchemeLaw_fsUpdates {β L n S w : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n)
    [∀ o : Op n, Inhabited (Result o)] (P : Randomized.Scheme (Op n) Result S w) :
    ∑' D, P.indexedSchemeLaw (β ^ L + 1) (opUniv n) D *
        (∑ X : FSInput β L, (D.seqProbes (fsUpdates hβ hn X) : ℝ≥0∞)) =
      ∑ X : FSInput β L, P.expectedSeqProbes (fsUpdates hβ hn X) := by
  calc ∑' D, P.indexedSchemeLaw (β ^ L + 1) (opUniv n) D *
          (∑ X : FSInput β L, (D.seqProbes (fsUpdates hβ hn X) : ℝ≥0∞))
      = ∑' D, ∑ X : FSInput β L, P.indexedSchemeLaw (β ^ L + 1) (opUniv n) D *
          (D.seqProbes (fsUpdates hβ hn X) : ℝ≥0∞) :=
        tsum_congr fun _ => Finset.mul_sum ..
    _ = ∑ X : FSInput β L, ∑' D, P.indexedSchemeLaw (β ^ L + 1) (opUniv n) D *
          (D.seqProbes (fsUpdates hβ hn X) : ℝ≥0∞) :=
        Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
    _ = ∑ X : FSInput β L, P.expectedSeqProbes (fsUpdates hβ hn X) :=
        sum_congr rfl fun X _ => (P.expectedSeqProbes_eq_indexedSchemeLaw_tsum
          (horizon := β ^ L + 1) (opsAlphabet := opUniv n)
          (by simp only [length_fsUpdates, Nat.le_succ]) (fun o _ => mem_opUniv o)).symm

private theorem tsum_indexedSchemeLaw_fsQueries {β L n S w : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n)
    [∀ o : Op n, Inhabited (Result o)] (P : Randomized.Scheme (Op n) Result S w)
    (hfin_pref : ∀ (X : FSInput β L) (t : Fin (β ^ L)),
      P.expectedSeqProbes (fsPrefix hβ hn X t) ≠ ⊤) :
    ∑' D, P.indexedSchemeLaw (β ^ L + 1) (opUniv n) D *
        (∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L),
          (((D.step t.val (.query (fsQueryIdx hn q))).probes
            (D.runSeq (fsPrefix hβ hn X t)).2 : ℕ) : ℝ≥0∞)) =
      ∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L),
        P.expectedStepProbes (fsPrefix hβ hn X t) (.query (fsQueryIdx hn q)) := by
  calc ∑' D, P.indexedSchemeLaw (β ^ L + 1) (opUniv n) D *
          (∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L),
            (((D.step t.val (.query (fsQueryIdx hn q))).probes
              (D.runSeq (fsPrefix hβ hn X t)).2 : ℕ) : ℝ≥0∞))
      = ∑' D, ∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L),
          P.indexedSchemeLaw (β ^ L + 1) (opUniv n) D *
            (((D.step t.val (.query (fsQueryIdx hn q))).probes
              (D.runSeq (fsPrefix hβ hn X t)).2 : ℕ) : ℝ≥0∞) :=
        tsum_congr fun _ => by simp only [Finset.mul_sum]
    _ = ∑ X : FSInput β L, ∑' D, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L),
          P.indexedSchemeLaw (β ^ L + 1) (opUniv n) D *
            (((D.step t.val (.query (fsQueryIdx hn q))).probes
              (D.runSeq (fsPrefix hβ hn X t)).2 : ℕ) : ℝ≥0∞) :=
        Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
    _ = ∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L), ∑' D,
          P.indexedSchemeLaw (β ^ L + 1) (opUniv n) D *
            (((D.step t.val (.query (fsQueryIdx hn q))).probes
              (D.runSeq (fsPrefix hβ hn X t)).2 : ℕ) : ℝ≥0∞) := by
        refine sum_congr rfl fun X _ => ?_
        rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
        exact sum_congr rfl fun _ _ => Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
    _ = ∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L),
          P.expectedStepProbes (fsPrefix hβ hn X t) (.query (fsQueryIdx hn q)) := by
        refine sum_congr rfl fun X _ => sum_congr rfl fun t _ => sum_congr rfl fun q _ => ?_
        have hlen : (fsPrefix hβ hn X t).length + 1 ≤ β ^ L + 1 := by
          rw [length_fsPrefix]; omega
        simpa only [length_fsPrefix] using
          P.tsum_indexedSchemeLaw_stepProbes hlen (fun o _ => mem_opUniv o) (hfin_pref X t)

/-- **Las Vegas randomized Fredman–Saks lower bound (expected-probe form):**
if `P : Randomized.Scheme (Op n) Result S w` answers all `(t, X, q)` instances with zero error,
has `E[P.seqProbes (fsUpdates X)] ≤ β ^ L * Tu` on average over `X`, and has expected query
probes `P.expectedStepProbes (fsPrefix X t) (.query q) ≤ tq` on average over `(X, t, q)`, then
`L ≤ 2048 * tq`. -/
theorem le_mul_expectedProbes_of_randomized {β L n S w Tu tq : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n)
    (hβ32 : 32 ≤ β) (hβ2 : 2 ∣ β)
    (P : Randomized.Scheme (Op n) Result S w)
    (hP : ∀ (t : Fin (β ^ L)) (X : FSInput β L) (q : Fin (β ^ L)),
      ∀ tr ∈ ((P.runSeq (fsFullSeq hβ hn X t q)).map Prod.fst).support,
        tr.getLast? = some ⟨.query (fsQueryIdx hn q), fsAnswer t X q⟩)
    (htu : ∑ X : FSInput β L, P.expectedSeqProbes (fsUpdates hβ hn X) ≤
      ((Fintype.card (FSInput β L) * (β ^ L * Tu) : ℕ) : ℝ≥0∞))
    (htq : ∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L),
      P.expectedStepProbes (fsPrefix hβ hn X t) (.query (fsQueryIdx hn q)) ≤
      ((Fintype.card (FSInput β L) * (β ^ L) ^ 2 * tq : ℕ) : ℝ≥0∞))
    (hH : (S * 2 ^ w + 1) ^ (32 * Tu) ≤ 2 ^ (β / 2)) :
    L ≤ 2048 * tq := by
  have : ∀ o : Op n, Inhabited (Result o) := fun
    | .update _ _ => ⟨()⟩
    | .query _ => ⟨0⟩
  let μ := P.indexedSchemeLaw (β ^ L + 1) (opUniv n)
  let f₁ : IndexedScheme (Op n) Result S w → ℝ≥0∞ := fun D =>
    ∑ X : FSInput β L, (D.seqProbes (fsUpdates hβ hn X) : ℝ≥0∞)
  let f₂ : IndexedScheme (Op n) Result S w → ℝ≥0∞ := fun D =>
    ∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L),
      (((D.step t.val (.query (fsQueryIdx hn q))).probes
        (D.runSeq (fsPrefix hβ hn X t)).2 : ℕ) : ℝ≥0∞)
  have hfin_pref : ∀ (X : FSInput β L) (t : Fin (β ^ L)),
      P.expectedSeqProbes (fsPrefix hβ hn X t) ≠ ⊤ := fun X t => by
    have hfin_upd : P.expectedSeqProbes (fsUpdates hβ hn X) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
        ((Finset.single_le_sum (f := fun X => P.expectedSeqProbes (fsUpdates hβ hn X))
          (fun _ _ => zero_le) (mem_univ X)).trans htu)
    have hle := P.expectedSeqProbes_le_append (fsPrefix hβ hn X t) ((fsUpdates hβ hn X).drop t.val)
    rw [show fsPrefix hβ hn X t ++ (fsUpdates hβ hn X).drop t.val = fsUpdates hβ hn X by
      simp [fsPrefix, List.take_append_drop]] at hle
    exact ne_top_of_le_ne_top hfin_upd hle
  obtain ⟨D_det, hD_mem, hD₁, hD₂⟩ :=
    Cslib.Probability.PMF.exists_mem_support_two_bounds μ f₁ f₂
      (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
      ((tsum_indexedSchemeLaw_fsUpdates hβ hn P).trans_le htu)
      ((tsum_indexedSchemeLaw_fsQueries hβ hn P hfin_pref).trans_le htq)
  have hD₁_nat :
      ∑ X : FSInput β L, D_det.seqProbes (fsUpdates hβ hn X) ≤
        Fintype.card (FSInput β L) * (β ^ L * (2 * Tu)) := by
    have hcast :
        ((∑ X : FSInput β L, D_det.seqProbes (fsUpdates hβ hn X) : ℕ) : ℝ≥0∞) ≤
          ((2 * (Fintype.card (FSInput β L) * (β ^ L * Tu)) : ℕ) : ℝ≥0∞) := by
      simpa [f₁, Nat.cast_sum, Nat.cast_mul] using hD₁
    exact (Nat.cast_le.mp hcast).trans_eq (by ring)
  have hD₂_nat :
      ∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L),
        (D_det.step t.val (.query (fsQueryIdx hn q))).probes
          (D_det.runSeq (fsPrefix hβ hn X t)).2 ≤
        Fintype.card (FSInput β L) * (β ^ L) ^ 2 * (2 * tq) := by
    have hcast :
        ((∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L),
          (D_det.step t.val (.query (fsQueryIdx hn q))).probes
            (D_det.runSeq (fsPrefix hβ hn X t)).2 : ℕ) : ℝ≥0∞) ≤
          ((2 * (Fintype.card (FSInput β L) * (β ^ L) ^ 2 * tq) : ℕ) : ℝ≥0∞) := by
      simpa [f₂, Nat.cast_sum, Nat.cast_mul] using hD₂
    exact (Nat.cast_le.mp hcast).trans_eq (by ring)
  have hsum := card_fs_mul_le_sum_probes hβ hn D_det hβ32 hβ2
    (fun t X q => fsAnswersOn_of_mem_indexedSchemeLaw hβ hn P (opUniv n) hP
      hD_mem le_rfl mem_opUniv t X q) hD₁_nat
    (by simpa [show 16 * (2 * Tu) = 32 * Tu by ring] using hH)
  exact le_mul_of_card_fs_mul_le hβ
    (hsum.trans ((Nat.mul_le_mul_left 1024 hD₂_nat).trans_eq (by ring)))

private theorem log_le_of_randomized_fsUpdates {n S c w initPot tu tq : ℕ}
    (P : Randomized.Scheme (Op n) Result S w) (hS : S ≤ 2 ^ (c * w))
    (hP : ∀ {β L : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n) (t : Fin (β ^ L)) (X : FSInput β L)
      (q : Fin (β ^ L)),
      ∀ tr ∈ ((P.runSeq (fsFullSeq hβ hn X t q)).map Prod.fst).support,
        tr.getLast? = some ⟨.query (fsQueryIdx hn q), fsAnswer t X q⟩)
    (htu : ∀ {β L : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n) (X : FSInput β L),
      P.expectedSeqProbes (fsUpdates hβ hn X) ≤ ((initPot + β ^ L * tu : ℕ) : ℝ≥0∞))
    (htq : ∀ ops : List (Op n), (∀ o ∈ ops, ∃ j b, o = .update j b) →
      ∀ i, P.expectedStepProbes ops (.query i) ≤ (tq : ℝ≥0∞)) :
    Nat.log (max 32 (64 * (initPot + tu) * ((c + 1) * w + 1))) n ≤ 2048 * tq :=
  log_le_of_fs_params (m := 64) (k := 32) (Tu := initPot + tu) hS rfl
    fun {β L} hβ hn hβ32 hβ2 hH =>
      le_mul_expectedProbes_of_randomized hβ hn hβ32 hβ2 P (hP hβ hn)
        (calc ∑ X : FSInput β L, P.expectedSeqProbes (fsUpdates hβ hn X)
            ≤ ∑ _X : FSInput β L, ((β ^ L * (initPot + tu) : ℕ) : ℝ≥0∞) :=
              sum_le_sum fun X _ =>
                (htu hβ hn X).trans (Nat.cast_le.mpr (initPot_add_pow_mul_le hβ))
          _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.cast_mul])
        (calc ∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L),
                P.expectedStepProbes (fsPrefix hβ hn X t) (.query (fsQueryIdx hn q))
            ≤ ∑ _X : FSInput β L, ∑ _t : Fin (β ^ L), ∑ _q : Fin (β ^ L), (tq : ℝ≥0∞) :=
              sum_le_sum fun X _ => sum_le_sum fun t _ => sum_le_sum fun q _ =>
                htq (fsPrefix hβ hn X t) (fun _ ho => mem_fsPrefix_isUpdate hβ hn X t ho)
                  (fsQueryIdx hn q)
          _ = _ := by
              simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_mul]
              congr 1; ring)
        hH

/-- **Las Vegas randomized Fredman–Saks lower bound** [FredmanSaks1989] [Yao1977]:
any zero-error randomized scheme `P : Randomized.Scheme (Op n) Result S w` with
`S ≤ 2 ^ (c * w)` cells of `w` bits, expected amortized update probes
`≤ initPot + ops.length * tu` on update-only sequences, and expected query probes
`P.expectedStepProbes ops (.query i) ≤ tq` (averaged over `P.init` and all internal coins of
`ops` and `.query i`) after every update-only sequence `ops` satisfies
`Nat.log (max 32 (64 * (initPot + tu) * ((c + 1) * w + 1))) n ≤ 2048 * tq`. -/
theorem log_le_of_randomized {n S c w initPot tu tq : ℕ}
    (P : Randomized.Scheme (Op n) Result S w) (hP : AnswersQueriesRandomized P)
    (hS : S ≤ 2 ^ (c * w))
    (htu : ∀ ops : List (Op n), (∀ o ∈ ops, ∃ i b, o = .update i b) →
      P.expectedSeqProbes ops ≤ ((initPot + ops.length * tu : ℕ) : ℝ≥0∞))
    (htq : ∀ ops : List (Op n), (∀ o ∈ ops, ∃ j b, o = .update j b) →
      ∀ i, P.expectedStepProbes ops (.query i) ≤ (tq : ℝ≥0∞)) :
    Nat.log (max 32 (64 * (initPot + tu) * ((c + 1) * w + 1))) n ≤ 2048 * tq :=
  log_le_of_randomized_fsUpdates P hS
    (fun hβ hn t X q tr htr => by
      have h := hP (fsPrefix hβ hn X t) (fsQueryIdx hn q) tr htr
      rwa [prefixParity_fsPrefix] at h)
    (fun hβ hn X => by
      simpa only [length_fsUpdates] using
        htu (fsUpdates hβ hn X) (fun _ ho => mem_fsUpdates_isUpdate hβ hn X ho))
    htq

/-- Word-sized (`S ≤ 2 ^ w`, zero initial potential) specialization of `log_le_of_randomized`,
assuming expected query probes `P.expectedStepProbes ops (.query i) ≤ tq` (averaged over `P.init`
and all internal coins) after every update-only sequence `ops`. -/
theorem log_le_of_randomized_word {n S w tu tq : ℕ}
    (P : Randomized.Scheme (Op n) Result S w) (hP : AnswersQueriesRandomized P)
    (hS : S ≤ 2 ^ w)
    (htu : ∀ ops : List (Op n), (∀ o ∈ ops, ∃ i b, o = .update i b) →
      P.expectedSeqProbes ops ≤ ((ops.length * tu : ℕ) : ℝ≥0∞))
    (htq : ∀ ops : List (Op n), (∀ o ∈ ops, ∃ j b, o = .update j b) →
      ∀ i, P.expectedStepProbes ops (.query i) ≤ (tq : ℝ≥0∞)) :
    Nat.log (max 32 (64 * tu * (2 * w + 1))) n ≤ 2048 * tq := by
  simpa only [zero_add, one_mul] using
    log_le_of_randomized (c := 1) (initPot := 0) P hP (by simpa only [one_mul] using hS)
      (fun ops hops => by simpa only [zero_add] using htu ops hops) htq

end RandomizedLowerBound

/-! ### Certified `PrefixSums.spec (ZMod 2)` implementation bridges -/

section PrefixSumsSpecBridge

/-- Map dynamic prefix-parity operations on `Fin n` into `PrefixSums.Op (ZMod 2)`. -/
private def opToSpec (n : ℕ) : Op n → PrefixSums.Op (ZMod 2)
  | .update i b => .add i.val b
  | .query i => .sum (i.val + 1)

private theorem opToSpec_injective (n : ℕ) : Function.Injective (opToSpec n) := by
  intro o₁ o₂ h
  cases o₁ with
  | update i₁ b₁ =>
    cases o₂ with
    | update i₂ b₂ =>
      simp only [opToSpec, PrefixSums.Op.add.injEq] at h
      exact congrArg₂ Op.update (Fin.ext h.1) h.2
    | query i₂ => cases h
  | query i₁ =>
    cases o₂ with
    | update i₂ b₂ => cases h
    | query i₂ =>
      simp only [opToSpec, PrefixSums.Op.sum.injEq] at h
      exact congrArg Op.query (Fin.ext (Nat.succ.inj h))

/-- Result-type equivalence between `PrefixSums.Op (ZMod 2)` and `PrefixSums.CellProbe.Op n`
along `opToSpec n`. -/
private def resultToSpecEquiv (n : ℕ) :
    ∀ o : Op n, PrefixSums.Op.Result (ZMod 2) (opToSpec n o) ≃ Result o
  | .update _ _ => Equiv.refl PUnit
  | .query _ => Equiv.refl (ZMod 2)

/-- Pull back a deterministic `PrefixSums.Op (ZMod 2)` scheme to `PrefixSums.CellProbe.Op n`. -/
private def pullbackDetScheme {n S w : ℕ}
    (P : Cslib.CellProbe.Scheme (PrefixSums.Op (ZMod 2)) (PrefixSums.Op.Result (ZMod 2)) S w) :
    Cslib.CellProbe.Scheme (Op n) Result S w :=
  P.pullback (opToSpec n) (resultToSpecEquiv n)

/-- Pull back a randomized `PrefixSums.Op (ZMod 2)` scheme to `PrefixSums.CellProbe.Op n`. -/
private def pullbackRandScheme {n S w : ℕ}
    (P : Cslib.CellProbe.Randomized.Scheme (PrefixSums.Op (ZMod 2))
      (PrefixSums.Op.Result (ZMod 2)) S w) :
    Cslib.CellProbe.Randomized.Scheme (Op n) Result S w :=
  P.pullback (opToSpec n) (resultToSpecEquiv n)

private abbrev labelToSpec {n : ℕ} :
    Sigma (Result (n := n)) → Sigma (PrefixSums.Op.Result (ZMod 2)) :=
  Cslib.CellProbe.pullbackLabel (opToSpec n) (resultToSpecEquiv n)

private theorem labelToSpec_injective {n : ℕ} : Function.Injective (labelToSpec (n := n)) :=
  Cslib.CellProbe.pullbackLabel_injective (opToSpec_injective n) (resultToSpecEquiv n)

private theorem sum_take_eq_sum_range (s : List (ZMod 2)) {m : ℕ} (hm : m ≤ s.length) :
    (s.take m).sum = ∑ k ∈ range m, s.getD k 0 := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    cases s with
    | nil => simp at hm
    | cons x xs =>
      rw [List.take_succ_cons, List.sum_cons, sum_range_succ', ih xs (by simp_all)]
      simp [add_comm]

private def updateIndices {n : ℕ} : List (Op n) → List (Fin n)
  | [] => []
  | .update i _ :: rest => i :: updateIndices rest
  | .query _ :: rest => updateIndices rest

private theorem mem_updateIndices_iff {n : ℕ} {ops : List (Op n)} {i : Fin n} :
    i ∈ updateIndices ops ↔ ∃ b, Op.update i b ∈ ops := by
  induction ops with
  | nil => simp [updateIndices]
  | cons o rest ih =>
    cases o with
    | update i' b' =>
      simp only [updateIndices, List.mem_cons, Op.update.injEq, ih]
      constructor
      · rintro (rfl | ⟨b, hb⟩)
        · exact ⟨b', Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨b, Or.inr hb⟩
      · rintro ⟨b, (⟨rfl, _⟩ | hb)⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨b, hb⟩
    | query j =>
      simp [updateIndices, ih]

private theorem updateIndices_append {n : ℕ} (ops₁ ops₂ : List (Op n)) :
    updateIndices (ops₁ ++ ops₂) = updateIndices ops₁ ++ updateIndices ops₂ := by
  induction ops₁ with
  | nil => rfl
  | cons o rest ih => cases o <;> simp [updateIndices, ih]

private theorem updateIndices_ofFn {m n : ℕ} (f : Fin m → Fin n) (g : Fin m → ZMod 2) :
    updateIndices (List.ofFn fun s => Op.update (f s) (g s)) = List.ofFn f := by
  induction m with
  | zero => simp [List.ofFn_zero, updateIndices]
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, updateIndices, ih]

private theorem updateIndices_fsUpdates {β L n : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n)
    (X : FSInput β L) :
    updateIndices (fsUpdates hβ hn X) =
      List.ofFn fun s : Fin (β ^ L) => ⟨rev β L s, (rev_lt hβ L s).trans_le hn⟩ :=
  updateIndices_ofFn _ X

private theorem nodup_updateIndices_fsFullSeq {β L n : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n)
    (X : FSInput β L) (t q : Fin (β ^ L)) :
    (updateIndices (fsFullSeq hβ hn X t q)).Nodup := by
  have htake : ∀ (l : List (Op n)) (k : ℕ), updateIndices (l.take k) =
      (updateIndices l).take (updateIndices (l.take k)).length := by
    intro l k
    induction l generalizing k with
    | nil => simp [updateIndices]
    | cons o rest ih =>
      cases k with
      | zero => simp [updateIndices]
      | succ k =>
        cases o with
        | update i b =>
          simp only [List.take_succ_cons, updateIndices, List.length_cons]
          congr 1
          exact ih k
        | query j =>
          simp only [List.take_succ_cons, updateIndices]
          exact ih k
  have hof : (updateIndices (fsUpdates hβ hn X)).Nodup := by
    rw [updateIndices_fsUpdates, List.nodup_ofFn]
    intro s₁ s₂ heq
    exact Fin.ext (rev_injOn hβ s₁.isLt s₂.isLt (congrArg Fin.val heq))
  unfold fsFullSeq fsPrefix
  rw [updateIndices_append, show updateIndices [.query (fsQueryIdx hn q)] = [] from rfl,
    List.append_nil, htake]
  exact hof.take

private theorem run_prefixSums_map_opToSpec {n : ℕ} (ops : List (Op n))
    (hnodup : (updateIndices ops).Nodup) :
    ∀ (s : List (ZMod 2)) (A : Fin n → ZMod 2),
      s.length = n →
      (∀ j : Fin n, s.getD j.val 0 = A j) →
      (∀ i b, Op.update i b ∈ ops → A i = 0) →
      ((PrefixSums.spec (ZMod 2)).run s (ops.map (opToSpec n))).1.length = n ∧
      (∀ j : Fin n,
        ((PrefixSums.spec (ZMod 2)).run s (ops.map (opToSpec n))).1.getD j.val 0 =
          ops.foldl applyOp A j) ∧
      ((PrefixSums.spec (ZMod 2)).run s (ops.map (opToSpec n))).2.map id =
        ((PrefixSums.spec (ZMod 2)).run s (ops.map (opToSpec n))).2 := by
  induction ops with
  | nil =>
    intro s A hs hA _
    refine ⟨hs, hA, rfl⟩
  | cons o rest ih =>
    intro s A hs hA hzero
    cases o with
    | update i b =>
      simp only [updateIndices, List.nodup_cons] at hnodup
      have hAi : A i = 0 := hzero i b List.mem_cons_self
      have hsi : s.getD i.val 0 = 0 := (hA i).trans hAi
      have hlen' : (PrefixSums.addAt s i.val b).length = n := by rw [PrefixSums.length_addAt, hs]
      have hA' : ∀ j : Fin n,
          (PrefixSums.addAt s i.val b).getD j.val 0 = Function.update A i b j := by
        intro j
        rw [PrefixSums.getD_addAt s b (hs ▸ i.isLt)]
        by_cases hj : j = i
        · subst hj
          simpa [List.getD_eq_getElem?_getD] using hsi
        · have hj' : j.val ≠ i.val := fun h => hj (Fin.ext h)
          simp only [hj', ↓reduceIte, Function.update_of_ne hj, hA j]
      have hzero' : ∀ i' b', Op.update i' b' ∈ rest → Function.update A i b i' = 0 := by
        intro i' b' hm
        have hne : i' ≠ i := by
          intro heq
          subst heq
          exact hnodup.1 (mem_updateIndices_iff.mpr ⟨b', hm⟩)
        rw [Function.update_of_ne hne]
        exact hzero i' b' (List.mem_cons_of_mem _ hm)
      have hrec := ih hnodup.2 (PrefixSums.addAt s i.val b) (Function.update A i b) hlen' hA' hzero'
      simpa only [List.map_cons, List.map_id, id_eq, StateTransitionSpec.run_cons,
        StateTransitionSpec.stepFn, PrefixSums.spec, PrefixSums.step, opToSpec, List.foldl_cons,
        applyOp] using hrec
    | query q =>
      simp only [updateIndices] at hnodup
      have hzero' : ∀ i' b', Op.update i' b' ∈ rest → A i' = 0 :=
        fun i' b' hm => hzero i' b' (List.mem_cons_of_mem _ hm)
      have hrec := ih hnodup s A hs hA hzero'
      simpa only [List.map_cons, List.map_id, id_eq, StateTransitionSpec.run_cons,
        StateTransitionSpec.stepFn, PrefixSums.spec, PrefixSums.step, opToSpec, List.foldl_cons,
        applyOp] using hrec

private theorem run_prefixSums_fsFullSeq {β L n : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n)
    (X : FSInput β L) (t q : Fin (β ^ L)) :
    ((PrefixSums.spec (ZMod 2)).run (List.replicate n 0)
        ((fsFullSeq hβ hn X t q).map (opToSpec n))).2.getLast? =
      some ⟨.sum ((fsQueryIdx hn q).val + 1), fsAnswer t X q⟩ := by
  have hnodup_pref : (updateIndices (fsPrefix hβ hn X t)).Nodup := by
    have h1 := nodup_updateIndices_fsFullSeq hβ hn X t q
    unfold fsFullSeq at h1
    rw [updateIndices_append] at h1
    exact List.nodup_append.mp h1 |>.1
  obtain ⟨hpref_len, hpref_get, _⟩ := run_prefixSums_map_opToSpec (fsPrefix hβ hn X t) hnodup_pref
    (List.replicate n 0) 0 (List.length_replicate)
    (fun j => by simp [List.getD_eq_getElem?_getD]) (fun _ _ _ => rfl)
  unfold fsFullSeq
  rw [List.map_append, StateTransitionSpec.run_append, List.map_singleton,
    StateTransitionSpec.run_cons, StateTransitionSpec.run_nil]
  simp only [StateTransitionSpec.stepFn, PrefixSums.spec, PrefixSums.step, opToSpec,
    List.getLast?_append, List.getLast?_singleton, Option.some_or]
  refine congrArg (fun x : ZMod 2 =>
    some (⟨PrefixSums.Op.sum ((fsQueryIdx hn q).val + 1), x⟩ :
      Sigma (PrefixSums.Op.Result (ZMod 2)))) ?_
  rw [sum_take_eq_sum_range _ (by rw [hpref_len]; exact (fsQueryIdx hn q).isLt)]
  rw [← prefixParity_fsPrefix hβ hn X t q, prefixParity_eq_sum_range]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k < n := (mem_range.mp hk).trans_le (fsQueryIdx hn q).isLt
  rw [dite_eq_left hkn, hpref_get ⟨k, hkn⟩]
  rfl

private theorem validHistory_prefixSums_zmod2 (s : List (ZMod 2))
    (ops : List (PrefixSums.Op (ZMod 2))) :
    (PrefixSums.spec (ZMod 2)).ValidHistory s ops := by
  induction ops generalizing s with
  | nil => trivial
  | cons o rest ih => exact ⟨trivial, ih _⟩

private theorem totalCost_prefixSums_le {n : ℕ} (c : List (ZMod 2) → PrefixSums.Op (ZMod 2) → ℕ)
    {tu : ℕ} (htu : ∀ s pos δ, pos < n → c s (.add pos δ) ≤ tu)
    {β L : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n) (X : FSInput β L) :
    (PrefixSums.spec (ZMod 2)).totalCost c (List.replicate n 0)
        ((fsUpdates hβ hn X).map (opToSpec n)) ≤
      β ^ L * tu := by
  have hgen : ∀ (s : List (ZMod 2)) (l : List (Op n)),
      s.length = n → (∀ o ∈ l, ∃ i b, o = .update i b) →
      (PrefixSums.spec (ZMod 2)).totalCost c s (l.map (opToSpec n)) ≤ l.length * tu := by
    intro s l hs hl
    induction l generalizing s with
    | nil => simp
    | cons o rest ih =>
      obtain ⟨i, b, rfl⟩ := hl o List.mem_cons_self
      have hlen' :
          ((PrefixSums.spec (ZMod 2)).stepFn s (opToSpec n (.update i b))).1.length = n := by
        simpa [PrefixSums.length_stepFn] using hs
      have hrec := ih _ hlen' fun o' ho' => hl o' (List.mem_cons_of_mem _ ho')
      have hstep : c s (opToSpec n (.update i b)) ≤ tu := htu s i.val b i.isLt
      simp only [List.map_cons, StateTransitionSpec.totalCost_cons, List.length_cons,
        Nat.succ_mul]
      omega
  have hl := hgen (List.replicate n 0) (fsUpdates hβ hn X) List.length_replicate fun o ho => by
    rw [fsUpdates, List.mem_ofFn] at ho
    obtain ⟨s, rfl⟩ := ho
    exact ⟨_, _, rfl⟩
  simpa only [length_fsUpdates] using hl

private theorem det_sum_seqProbes_fsUpdates_le {n S w tu β L : ℕ} (hβ : 0 < β)
    (hn : β ^ L ≤ n)
    {P : Cslib.CellProbe.Scheme (PrefixSums.Op (ZMod 2)) (PrefixSums.Op.Result (ZMod 2)) S w}
    (C : Cslib.DataStructure.CellProbe.StateTransitionImpl (PrefixSums.spec (ZMod 2)) P
      (List.replicate n 0))
    (htu : ∀ s pos δ, pos < n → C.charge s (.add pos δ) ≤ tu) :
    ∑ X : FSInput β L,
      (pullbackDetScheme (n := n) P).toIndexed.seqProbes (fsUpdates hβ hn X) ≤
        Fintype.card (FSInput β L) * (β ^ L * (C.initPotential + tu)) := by
  have hsingle : ∀ X : FSInput β L,
      (pullbackDetScheme (n := n) P).toIndexed.seqProbes (fsUpdates hβ hn X) ≤
        β ^ L * (C.initPotential + tu) := by
    intro X
    obtain ⟨_, _, hpb_pr⟩ := P.toIndexed.runSeq_pullback (opToSpec n) (resultToSpecEquiv n)
      (fsUpdates hβ hn X)
    have hpb :
        (pullbackDetScheme (n := n) P).toIndexed.seqProbes (fsUpdates hβ hn X) =
          P.seqProbes ((fsUpdates hβ hn X).map (opToSpec n)) := by
      rw [pullbackDetScheme, Scheme.toIndexed_pullback]
      exact hpb_pr.trans (P.toIndexed_seqProbes _)
    have hle := C.seqProbes_le_ofFn ((fsUpdates hβ hn X).map (opToSpec n))
      (validHistory_prefixSums_zmod2 _ _)
    have hcost := totalCost_prefixSums_le C.charge htu hβ hn X
    exact (hpb.trans_le (hle.trans (Nat.add_le_add_left hcost _))).trans (initPot_add_pow_mul_le hβ)
  calc ∑ X : FSInput β L,
        (pullbackDetScheme (n := n) P).toIndexed.seqProbes (fsUpdates hβ hn X)
      ≤ ∑ _X : FSInput β L, (β ^ L * (C.initPotential + tu)) :=
        sum_le_sum fun X _ => hsingle X
    _ = Fintype.card (FSInput β L) * (β ^ L * (C.initPotential + tu)) := by
        rw [sum_const, card_univ, smul_eq_mul]

private theorem det_fsAnswersOn_of_stateTransitionImpl {n S w β L : ℕ} (hβ : 0 < β)
    (hn : β ^ L ≤ n)
    {P : Cslib.CellProbe.Scheme (PrefixSums.Op (ZMod 2)) (PrefixSums.Op.Result (ZMod 2)) S w}
    (C : Cslib.DataStructure.CellProbe.StateTransitionImpl (PrefixSums.spec (ZMod 2)) P
      (List.replicate n 0))
    (t : Fin (β ^ L)) (X : FSInput β L) (q : Fin (β ^ L)) :
    FSAnswersOn hβ hn (pullbackDetScheme (n := n) P).toIndexed t X q := by
  let D := (pullbackDetScheme (n := n) P).toIndexed
  have hrun := C.runSeq_ofFn ((fsFullSeq hβ hn X t q).map (opToSpec n))
    (validHistory_prefixSums_zmod2 _ _)
  obtain ⟨hpb_tr, _, _⟩ := P.toIndexed.runSeq_pullback (opToSpec n) (resultToSpecEquiv n)
    (fsFullSeq hβ hn X t q)
  have hget : (D.runSeq (fsFullSeq hβ hn X t q)).1.map labelToSpec =
      ((PrefixSums.spec (ZMod 2)).run (List.replicate n 0)
        ((fsFullSeq hβ hn X t q).map (opToSpec n))).2 := by
    dsimp only [D]
    rw [pullbackDetScheme, Scheme.toIndexed_pullback]
    exact hpb_tr.trans hrun.1
  have hlast := congrArg List.getLast? hget
  rw [runSeq_fsFullSeq_fst hβ hn D X t q, List.map_append, List.map_singleton,
    run_prefixSums_fsFullSeq hβ hn X t q] at hlast
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
    Option.some.injEq] at hlast
  exact eq_of_heq (Sigma.ext_iff.mp hlast).2

/-- **Deterministic Fredman–Saks amortized lower bound on `PrefixSums.spec (ZMod 2)`:**
any certified deterministic `DataStructure.CellProbe.StateTransitionImpl` on an `n`-bit array
with `S ≤ 2 ^ (c * w)` cells of `w` bits, update charge `≤ tu` on in-bounds `.add` operations,
and query probes `(P.step (.sum len)).probes (P.runSeq ops).2 ≤ tq` on memories reachable after
in-bounds `.add`-only sequences `ops` satisfies
`Nat.log (max 32 (32 * (C.initPotential + tu) * ((c + 1) * w + 1))) n ≤ 1024 * tq`. -/
theorem log_le_of_prefixSums_det_stateTransitionImpl {n S c w tu tq : ℕ}
    (hS : S ≤ 2 ^ (c * w))
    {P : Cslib.CellProbe.Scheme (PrefixSums.Op (ZMod 2)) (PrefixSums.Op.Result (ZMod 2)) S w}
    (C : Cslib.DataStructure.CellProbe.StateTransitionImpl (PrefixSums.spec (ZMod 2)) P
      (List.replicate n 0))
    (htu : ∀ s pos δ, pos < n → C.charge s (.add pos δ) ≤ tu)
    (htq : ∀ ops : List (PrefixSums.Op (ZMod 2)),
      (∀ o ∈ ops, ∃ pos δ, pos < n ∧ o = .add pos δ) →
      ∀ len, 1 ≤ len → len ≤ n → (P.step (.sum len)).probes (P.runSeq ops).2 ≤ tq) :
    Nat.log (max 32 (32 * (C.initPotential + tu) * ((c + 1) * w + 1))) n ≤ 1024 * tq :=
  log_le_of_fs_params (m := 32) (k := 16) (Tu := C.initPotential + tu) hS rfl
    fun hβ hn hβ32 hβ2 hH => by
      let D := (pullbackDetScheme (n := n) P).toIndexed
      exact le_mul_of_query_probe_bound hβ hn D hβ32 hβ2
        (det_fsAnswersOn_of_stateTransitionImpl hβ hn C)
        (det_sum_seqProbes_fsUpdates_le hβ hn C htu)
        (fun X t q => by
          obtain ⟨_, hmem, _⟩ := P.toIndexed.runSeq_pullback (opToSpec n) (resultToSpecEquiv n)
            (fsPrefix hβ hn X t)
          have hpr : (D.step t.val (.query (fsQueryIdx hn q))).probes
                (D.runSeq (fsPrefix hβ hn X t)).2 =
              (P.step (.sum ((fsQueryIdx hn q).val + 1))).probes
                (P.runSeq ((fsPrefix hβ hn X t).map (opToSpec n))).2 := by
            dsimp only [D]
            rw [pullbackDetScheme, Scheme.toIndexed_pullback, hmem, P.toIndexed_runSeq]
            exact ProbeTree.probes_map (resultToSpecEquiv n (.query (fsQueryIdx hn q)))
              (P.step (.sum ((fsQueryIdx hn q).val + 1))) _
          rw [hpr]
          exact htq ((fsPrefix hβ hn X t).map (opToSpec n))
            (fun o ho => by
              obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
              obtain ⟨j, b, rfl⟩ := mem_fsPrefix_isUpdate hβ hn X t ho'
              exact ⟨j.val, b, j.isLt, rfl⟩)
            ((fsQueryIdx hn q).val + 1) (Nat.succ_pos _) (fsQueryIdx hn q).isLt)
        hH

private theorem log_le_of_prefixSums_rand_aux {n S c w initPot tu tq : ℕ}
    (hS : S ≤ 2 ^ (c * w))
    (P : Cslib.CellProbe.Randomized.Scheme (PrefixSums.Op (ZMod 2))
      (PrefixSums.Op.Result (ZMod 2)) S w)
    (hcorr : ∀ ops : List (PrefixSums.Op (ZMod 2)),
      ∀ tr ∈ ((P.runSeq ops).map Prod.fst).support,
        tr = ((PrefixSums.spec (ZMod 2)).run (List.replicate n 0) ops).2)
    (htu_seq : ∀ (β L : ℕ) (hβ : 0 < β) (hn : β ^ L ≤ n) (X : FSInput β L),
      P.expectedSeqProbes ((fsUpdates hβ hn X).map (opToSpec n)) ≤
        ((initPot + β ^ L * tu : ℕ) : ℝ≥0∞))
    (htq : ∀ ops : List (PrefixSums.Op (ZMod 2)),
      (∀ o ∈ ops, ∃ pos δ, pos < n ∧ o = .add pos δ) →
      ∀ len, 1 ≤ len → len ≤ n → P.expectedStepProbes ops (.sum len) ≤ (tq : ℝ≥0∞)) :
    Nat.log (max 32 (64 * (initPot + tu) * ((c + 1) * w + 1))) n ≤ 2048 * tq :=
  log_le_of_randomized_fsUpdates (pullbackRandScheme (n := n) P) hS
    (fun hβ hn t X q tr htr => by
      have htr' : tr.map labelToSpec ∈
          ((P.runSeq ((fsFullSeq hβ hn X t q).map (opToSpec n))).map Prod.fst).support := by
        rw [← P.runSeq_pullback (opToSpec n) (resultToSpecEquiv n), PMF.map_comp,
          PMF.mem_support_map_iff]
        rw [pullbackRandScheme] at htr
        obtain ⟨tr', htr'', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htr
        exact ⟨tr', htr'', rfl⟩
      have hspec := hcorr _ _ htr'
      have hlast : (tr.map labelToSpec).getLast? =
          some (labelToSpec ⟨.query (fsQueryIdx hn q), fsAnswer t X q⟩) := by
        rw [hspec, run_prefixSums_fsFullSeq hβ hn X t q]
        rfl
      rw [List.getLast?_map] at hlast
      cases htr_last : tr.getLast? with
      | none => simp [htr_last] at hlast
      | some l =>
        rw [htr_last, Option.map_some, Option.some.injEq] at hlast
        rw [labelToSpec_injective hlast])
    (fun hβ hn X => by
      rw [pullbackRandScheme, P.expectedSeqProbes_pullback]
      exact htu_seq _ _ hβ hn X)
    (fun ops hops i => by
      rw [pullbackRandScheme, P.expectedStepProbes_pullback]
      exact htq (ops.map (opToSpec n))
        (fun o ho => by
          obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
          obtain ⟨j, b, rfl⟩ := hops o' ho'
          exact ⟨j.val, b, j.isLt, rfl⟩)
        (i.val + 1) (Nat.succ_pos _) i.isLt)

/-- **Las Vegas randomized Fredman–Saks lower bound on `PrefixSums.spec (ZMod 2)`:**
any certified `Randomized.StateTransitionImpl` on an `n`-bit array with `S ≤ 2 ^ (c * w)` cells of
`w` bits, update charge `≤ tu` on in-bounds `.add` operations, and expected query probes
`P.expectedStepProbes ops (.sum len) ≤ tq` (averaged over `P.init` and all internal coins) after
every in-bounds `.add`-only sequence `ops` satisfies
`Nat.log (max 32 (64 * (C.initPotential + tu) * ((c + 1) * w + 1))) n ≤ 2048 * tq`. -/
theorem log_le_of_prefixSums_rand_stateTransitionImpl {n S c w tu tq : ℕ}
    (hS : S ≤ 2 ^ (c * w))
    {P : Cslib.CellProbe.Randomized.Scheme (PrefixSums.Op (ZMod 2))
      (PrefixSums.Op.Result (ZMod 2)) S w}
    (C : Cslib.DataStructure.CellProbe.Randomized.StateTransitionImpl (PrefixSums.spec (ZMod 2))
      P (List.replicate n 0))
    (htu : ∀ s pos δ, pos < n → C.charge s (.add pos δ) ≤ tu)
    (htq : ∀ ops : List (PrefixSums.Op (ZMod 2)),
      (∀ o ∈ ops, ∃ pos δ, pos < n ∧ o = .add pos δ) →
      ∀ len, 1 ≤ len → len ≤ n → P.expectedStepProbes ops (.sum len) ≤ (tq : ℝ≥0∞)) :
    Nat.log (max 32 (64 * (C.initPotential + tu) * ((c + 1) * w + 1))) n ≤ 2048 * tq :=
  log_le_of_prefixSums_rand_aux hS P
    (fun ops tr htr => by
      obtain ⟨_, hcorr, _⟩ := C.seq_expected_amortized_ofFn ops (validHistory_prefixSums_zmod2 _ _)
      exact hcorr tr htr)
    (fun β L hβ hn X => by
      have h1 := C.expectedSeqProbes_le_ofFn ((fsUpdates hβ hn X).map (opToSpec n))
        (validHistory_prefixSums_zmod2 _ _)
      have hcost := totalCost_prefixSums_le C.charge htu hβ hn X
      exact h1.trans (by
        rw [← Nat.cast_add]
        exact Nat.cast_le.mpr (Nat.add_le_add_left hcost _)))
    htq

/-- **Las Vegas randomized Fredman–Saks lower bound on `ObliviousSequenceImpl`:**
any certified `ObliviousSequenceImpl` of `(PrefixSums.spec (ZMod 2)).toObliviousSequenceSpec
(List.replicate n 0)` with `S ≤ 2 ^ (c * w)` cells of `w` bits, update charge `≤ tu` on in-bounds
`.add` operations, and expected query probes `P.expectedStepProbes ops (.sum len) ≤ tq` (averaged
over `P.init` and all internal coins) after every in-bounds `.add`-only sequence `ops` satisfies
`Nat.log (max 32 (64 * (C.initPotential + tu) * ((c + 1) * w + 1))) n ≤ 2048 * tq`. -/
theorem log_le_of_prefixSums_obliviousSequenceImpl {n S c w tu tq : ℕ}
    (hS : S ≤ 2 ^ (c * w))
    {P : Cslib.CellProbe.Randomized.Scheme (PrefixSums.Op (ZMod 2))
      (PrefixSums.Op.Result (ZMod 2)) S w}
    (C : Cslib.DataStructure.CellProbe.Randomized.ObliviousSequenceImpl
      ((PrefixSums.spec (ZMod 2)).toObliviousSequenceSpec (List.replicate n 0)) P)
    (htu : ∀ pos δ, pos < n → C.charge (.add pos δ) ≤ tu)
    (htq : ∀ ops : List (PrefixSums.Op (ZMod 2)),
      (∀ o ∈ ops, ∃ pos δ, pos < n ∧ o = .add pos δ) →
      ∀ len, 1 ≤ len → len ≤ n → P.expectedStepProbes ops (.sum len) ≤ (tq : ℝ≥0∞)) :
    Nat.log (max 32 (64 * (C.initPotential + tu) * ((c + 1) * w + 1))) n ≤ 2048 * tq :=
  log_le_of_prefixSums_rand_aux hS P
    (fun ops tr htr =>
      (((PrefixSums.spec (ZMod 2)).toObliviousSequenceSpec_contract_iff_of_hasStepFn
        (List.replicate n 0) (validHistory_prefixSums_zmod2 _ _) _).mp
        (C.contract_runSeq ((PrefixSums.spec (ZMod 2)).validOpSeq_iff_validHistory _ _ |>.mpr
          (validHistory_prefixSums_zmod2 _ _)))) tr htr)
    (fun β L hβ hn X => by
      have hv : ((PrefixSums.spec (ZMod 2)).toObliviousSequenceSpec
          (List.replicate n 0)).ValidOpSeq ((fsUpdates hβ hn X).map (opToSpec n)) :=
        (PrefixSums.spec (ZMod 2)).validOpSeq_iff_validHistory _ _ |>.mpr
          (validHistory_prefixSums_zmod2 _ _)
      have h1 := C.expectedSeqProbes_le hv
      have hcost : (((fsUpdates hβ hn X).map (opToSpec n)).map C.charge).sum ≤ β ^ L * tu := by
        have hlen : (((fsUpdates hβ hn X).map (opToSpec n)).map C.charge).length = β ^ L := by
          simp [length_fsUpdates]
        calc (((fsUpdates hβ hn X).map (opToSpec n)).map C.charge).sum
            = (((fsUpdates hβ hn X).map (fun o => C.charge (opToSpec n o)))).sum := by
              rw [List.map_map]
              rfl
          _ ≤ (fsUpdates hβ hn X).length * tu := by
              have hb : ∀ o ∈ fsUpdates hβ hn X, C.charge (opToSpec n o) ≤ tu := by
                intro o ho
                rw [fsUpdates, List.mem_ofFn] at ho
                obtain ⟨s, rfl⟩ := ho
                exact htu _ _ (rev_lt hβ L s |>.trans_le hn)
              have hsum_map : ∀ (l : List (Op n)) (f : Op n → ℕ),
                  (∀ o ∈ l, f o ≤ tu) → (l.map f).sum ≤ l.length * tu := by
                intro l f hf
                induction l with
                | nil => simp
                | cons o rest ih =>
                  simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
                  rw [Nat.add_comm (rest.length * tu) tu]
                  exact Nat.add_le_add (hf o List.mem_cons_self)
                    (ih fun o' ho' => hf o' (List.mem_cons_of_mem _ ho'))
              exact hsum_map _ _ hb
          _ = β ^ L * tu := by rw [length_fsUpdates]
      exact h1.trans (by
        rw [← Nat.cast_add]
        exact Nat.cast_le.mpr (Nat.add_le_add_left hcost _)))
    htq

end PrefixSumsSpecBridge

end Cslib.DataStructure.PrefixSums.CellProbe
