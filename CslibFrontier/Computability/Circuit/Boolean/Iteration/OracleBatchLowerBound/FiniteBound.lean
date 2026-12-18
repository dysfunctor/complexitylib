/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.OracleBatchLowerBound.QueryTree
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
import CslibFrontier.Probability.Coding.PrefixFreeEntropy
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact finite advice–query lower bound for batched permutation inversion

This module proves the exact finite compression lower bound for deterministic adaptive oracle
algorithms that invert a permutation `π : Equiv.Perm (Fin N)` on every `k`-tuple of distinct
elements using `S` bits of advice and at most `Q` oracle queries per `k`-tuple, extending Yao's
and De–Trevisan–Tulsiani's compression argument to `k`-instance batches.

## Main results

* `Cslib.Circuits.Boolean.Iteration.oracle_batch_inversion_finite_lower_bound`: for `1 ≤ k < N`
  and `1 ≤ r` with `r * k ≤ N`, any `(S, Q)` batched inverter satisfies
  `log₂((r * k)!) - (r * k) * (1 + ⌈log₂ k⌉) -`
  `(Q * (r * k) * (r * k - k)) / (k * (N - k)) * (1 + ⌈log₂ (r * k)⌉) ≤ S + 1`.

## Implementation notes

Fix a sequence `Y : Fin (r * k) ↪ Fin N` of `r` disjoint `k`-batches. The encoder writes the
`S`-bit advice, the restriction of `π.symm` outside `Set.range Y`, and then sequentially simulates
the query trees on the `r` batches while maintaining the set `known` of inputs whose `π`-values
are already determined (bundled with the emitted hint stream in `SimState`). Every unknown query
whose answer falls in `Set.range Y` emits a prefix-free hint (`encodeHint`) tagged by whether the
answer belongs to the current batch (`1 + ⌈log₂ k⌉` bits) or another batch (`1 + ⌈log₂ (r * k)⌉`
bits). Prefix-freeness yields the Kraft–Gibbs entropy lower bound, while double-counting over
`Y : Fin (r * k) ↪ Fin N` via `embeddingSplitEquiv` bounds the average cross-batch query cost.
-/

public section

namespace Cslib.Circuits.Boolean.Iteration

open scoped BigOperators

section CompressionCodec

/-- Output of simulating a query tree or sequence of batches: the emitted prefix-free hint stream
together with the updated set of inputs whose oracle values are known to the decoder. -/
private structure SimState (N : ℕ) where
  /-- Prefix-free hint bits emitted during the simulation. -/
  bits : List Bool
  /-- Inputs `x : Fin N` whose oracle value `π x` is known after the simulation. -/
  known : Finset (Fin N)

/-- The `i`-th disjoint `k`-tuple extracted from an embedding `Y : Fin (r * k) ↪ Fin N`. -/
private def batchEmbed {N k r : ℕ} (Y : Fin (r * k) ↪ Fin N) (i : Fin r) : Fin k ↪ Fin N :=
  ⟨fun j => Y (finProdFinEquiv (i, j)), fun _ _ h =>
    congrArg Prod.snd (finProdFinEquiv.injective (Y.injective h))⟩

section ExtMapCodec

variable {N m : ℕ} (Y : Fin m ↪ Fin N)

/-- Restriction of `π.symm` to elements outside `Set.range Y`. -/
private def extMap (π : Equiv.Perm (Fin N)) :
    {y : Fin N // y ∉ Set.range Y} ↪ Fin N :=
  ⟨fun y => π.symm y.val, fun _ _ h => Subtype.ext (π.symm.injective h)⟩

open scoped Classical in
/-- Initial set of inputs whose images under `π` lie outside `Set.range Y`. -/
private noncomputable def initKnown (π : Equiv.Perm (Fin N)) :
    Finset (Fin N) :=
  Finset.univ.filter fun x => π x ∉ Set.range Y

private theorem mem_initKnown_iff (π : Equiv.Perm (Fin N)) (x : Fin N) :
    x ∈ initKnown Y π ↔ π x ∉ Set.range Y := by
  classical
  simp [initKnown]

private theorem extMap_eq_imp_initKnown {Y : Fin m ↪ Fin N}
    {π₁ π₂ : Equiv.Perm (Fin N)} (h : extMap Y π₁ = extMap Y π₂) :
    initKnown Y π₁ = initKnown Y π₂ ∧ ∀ x ∈ initKnown Y π₁, π₁ x = π₂ x := by
  have hagree : ∀ x, π₁ x ∉ Set.range Y → π₁ x = π₂ x := by
    intro x hx
    have heq : π₁.symm (π₁ x) = π₂.symm (π₁ x) := congrArg (fun f => f ⟨π₁ x, hx⟩) h
    rw [π₁.symm_apply_apply] at heq
    exact (Equiv.symm_apply_eq π₂).mp heq.symm
  have hagree_symm : ∀ x, π₂ x ∉ Set.range Y → π₂ x = π₁ x := by
    intro x hx
    have heq : π₂.symm (π₂ x) = π₁.symm (π₂ x) := congrArg (fun f => f ⟨π₂ x, hx⟩) h.symm
    rw [π₂.symm_apply_apply] at heq
    exact (Equiv.symm_apply_eq π₁).mp heq.symm
  refine ⟨?_, fun x hx => hagree x ((mem_initKnown_iff Y π₁ x).mp hx)⟩
  ext x
  simp only [mem_initKnown_iff]
  exact ⟨fun hx => hagree x hx ▸ hx, fun hx => hagree_symm x hx ▸ hx⟩

private theorem card_extMap_mul_factorial (hm : m ≤ N) :
    Fintype.card ({y : Fin N // y ∉ Set.range Y} ↪ Fin N) * m.factorial = N.factorial := by
  classical
  rw [Fintype.card_embedding_eq, Fintype.card_fin]
  have hcard_range : Fintype.card (Set.range Y) = m :=
    (Fintype.card_congr (Equiv.ofInjective Y Y.injective)).symm.trans (Fintype.card_fin m)
  have hcard_compl : Fintype.card {y : Fin N // y ∉ Set.range Y} = N - m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcard_range]
  rw [hcard_compl, Nat.descFactorial_eq_factorial_mul_choose]
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le N m)
  rw [Nat.sub_sub_self hm] at hchoose
  linarith [mul_comm (N - m).factorial (N.choose (N - m))]

private theorem length_encodeFintype_extMap_le (hm : m ≤ N) (π : Equiv.Perm (Fin N)) :
    ((Cslib.BitString.encodeFintype (extMap Y π)).length : ℝ) ≤
      Real.logb 2 (N.factorial : ℝ) - Real.logb 2 (m.factorial : ℝ) + 1 := by
  classical
  rw [Cslib.BitString.length_encodeFintype]
  have hprod := card_extMap_mul_factorial Y hm
  have hcard_pos : 1 ≤ Fintype.card ({y : Fin N // y ∉ Set.range Y} ↪ Fin N) := by
    by_contra h0
    have hzero : Fintype.card ({y : Fin N // y ∉ Set.range Y} ↪ Fin N) = 0 := by omega
    rw [hzero, zero_mul] at hprod
    exact (Nat.factorial_pos N).ne hprod
  have hlt := Cslib.BitString.clog_two_lt_logb_add_one hcard_pos
  have hprod_real :
      (Fintype.card ({y : Fin N // y ∉ Set.range Y} ↪ Fin N) : ℝ) * (m.factorial : ℝ) =
        (N.factorial : ℝ) := by
    exact_mod_cast hprod
  have hc_pos : (0 : ℝ) < (Fintype.card ({y : Fin N // y ∉ Set.range Y} ↪ Fin N) : ℝ) := by
    exact_mod_cast hcard_pos
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hlog :
      Real.logb 2 (Fintype.card ({y : Fin N // y ∉ Set.range Y} ↪ Fin N) : ℝ) +
        Real.logb 2 (m.factorial : ℝ) = Real.logb 2 (N.factorial : ℝ) := by
    rw [← Real.logb_mul hc_pos.ne' hm_pos.ne', hprod_real]
  linarith

end ExtMapCodec

section TreeSimulation

variable {N k r : ℕ} (Y : Fin (r * k) ↪ Fin N)

open scoped Classical in
/-- Prefix-free hint identifying `y ∈ Set.range Y`: tag `false` followed by the `⌈log₂ k⌉`-bit
index inside batch `i`, or tag `true` followed by the `⌈log₂ (r * k)⌉`-bit index inside `Y`. -/
private noncomputable def encodeHint (i : Fin r) (y : Fin N) : List Bool :=
  if h₁ : ∃ j : Fin k, batchEmbed Y i j = y then
    false :: Cslib.BitString.finIdxBits k (Classical.choose h₁)
  else if h₂ : ∃ p : Fin (r * k), Y p = y then
    true :: Cslib.BitString.finIdxBits (r * k) (Classical.choose h₂)
  else
    []

private theorem encodeHint_prefix_spec (i : Fin r) {y₁ y₂ : Fin N}
    (hy₁ : y₁ ∈ Set.range Y) (hy₂ : y₂ ∈ Set.range Y) {tail₁ tail₂ : List Bool}
    (hpref : encodeHint Y i y₁ ++ tail₁ <+: encodeHint Y i y₂ ++ tail₂) :
    y₁ = y₂ ∧ tail₁ <+: tail₂ := by
  have hY₁ : ∃ p : Fin (r * k), Y p = y₁ := hy₁
  have hY₂ : ∃ p : Fin (r * k), Y p = y₂ := hy₂
  by_cases h₁ : ∃ j : Fin k, batchEmbed Y i j = y₁ <;>
    by_cases h₂ : ∃ j : Fin k, batchEmbed Y i j = y₂
  · simp only [encodeHint, h₁, h₂, ↓reduceDIte] at hpref
    have hlen :
        (false :: Cslib.BitString.finIdxBits k (Classical.choose h₁)).length =
          (false :: Cslib.BitString.finIdxBits k (Classical.choose h₂)).length := by
      simp [Cslib.BitString.length_finIdxBits]
    obtain ⟨heq, htail⟩ := Cslib.BitString.prefix_append_of_length_eq hlen hpref
    have hj : Classical.choose h₁ = Classical.choose h₂ :=
      Cslib.BitString.finIdxBits_injective k (List.cons.inj heq).2
    exact ⟨by rw [← Classical.choose_spec h₁, hj, Classical.choose_spec h₂], htail⟩
  · rcases hpref with ⟨w, hw⟩
    simp [encodeHint, h₁, h₂, hY₂] at hw
  · rcases hpref with ⟨w, hw⟩
    simp [encodeHint, h₁, h₂, hY₁] at hw
  · simp only [encodeHint, h₁, h₂, hY₁, hY₂, ↓reduceDIte] at hpref
    have hlen :
        (true :: Cslib.BitString.finIdxBits (r * k) (Classical.choose hY₁)).length =
          (true :: Cslib.BitString.finIdxBits (r * k) (Classical.choose hY₂)).length := by
      simp [Cslib.BitString.length_finIdxBits]
    obtain ⟨heq, htail⟩ := Cslib.BitString.prefix_append_of_length_eq hlen hpref
    have hp : Classical.choose hY₁ = Classical.choose hY₂ :=
      Cslib.BitString.finIdxBits_injective (r * k) (List.cons.inj heq).2
    exact ⟨by rw [← Classical.choose_spec hY₁, hp, Classical.choose_spec hY₂], htail⟩

open scoped Classical in
/-- Adaptive hint stream and updated known-input set produced by simulating a single query tree
on batch `i`. -/
private noncomputable def encodeTree {α : Type} (π : Equiv.Perm (Fin N)) (i : Fin r) :
    {q : ℕ} → QueryTree (Fin N) (Fin N) α q → Finset (Fin N) → SimState N
  | _, .ret _, K => ⟨[], K⟩
  | _, .query x next, K =>
      if x ∈ K then
        encodeTree π i (next (π x)) K
      else
        let res := encodeTree π i (next (π x)) (insert x K)
        ⟨encodeHint Y i (π x) ++ res.bits, res.known⟩

private theorem subset_encodeTree_known {α : Type} (π : Equiv.Perm (Fin N)) (i : Fin r)
    {q : ℕ} (t : QueryTree (Fin N) (Fin N) α q) (K : Finset (Fin N)) :
    K ⊆ (encodeTree Y π i t K).known := by
  induction t generalizing K with
  | ret _ => exact Finset.Subset.rfl
  | query x next ih =>
      by_cases hxK : x ∈ K
      · simp only [encodeTree, hxK, ↓reduceIte]
        exact ih (π x) K
      · simp only [encodeTree, hxK, ↓reduceIte]
        exact (Finset.subset_insert x K).trans (ih (π x) (insert x K))

/-- Mutual agreement established when two permutations emit compatible hint prefixes while
simulating a single query tree `t` from the same known set `K`. -/
private structure TreePrefixSpec {α : Type} (π₁ π₂ : Equiv.Perm (Fin N)) (i : Fin r)
    {q : ℕ} (t : QueryTree (Fin N) (Fin N) α q) (K : Finset (Fin N))
    (tail₁ tail₂ : List Bool) : Prop where
  /-- Emitted hint bitstreams coincide. -/
  bits_eq : (encodeTree Y π₁ i t K).bits = (encodeTree Y π₂ i t K).bits
  /-- Resulting known-input sets coincide. -/
  known_eq : (encodeTree Y π₁ i t K).known = (encodeTree Y π₂ i t K).known
  /-- Both permutations produce the same query-tree output. -/
  eval_eq : t.eval π₁ = t.eval π₂
  /-- Both permutations agree on every newly and previously known input. -/
  agree_known : ∀ x ∈ (encodeTree Y π₁ i t K).known, π₁ x = π₂ x
  /-- The remaining suffixes remain prefix-related. -/
  tail_prefix : tail₁ <+: tail₂

private theorem encodeTree_prefix_spec {α : Type} (π₁ π₂ : Equiv.Perm (Fin N)) (i : Fin r)
    {q : ℕ} (t : QueryTree (Fin N) (Fin N) α q) (K : Finset (Fin N))
    (hK₁ : ∀ x ∉ K, π₁ x ∈ Set.range Y)
    (hK₂ : ∀ x ∉ K, π₂ x ∈ Set.range Y)
    (hAgree : ∀ x ∈ K, π₁ x = π₂ x)
    {tail₁ tail₂ : List Bool}
    (hpref : (encodeTree Y π₁ i t K).bits ++ tail₁ <+: (encodeTree Y π₂ i t K).bits ++ tail₂) :
    TreePrefixSpec Y π₁ π₂ i t K tail₁ tail₂ := by
  induction t generalizing K with
  | ret val =>
      simp only [encodeTree, List.nil_append] at hpref
      exact ⟨rfl, rfl, rfl, hAgree, hpref⟩
  | query x next ih =>
      by_cases hxK : x ∈ K
      · have hpx : π₁ x = π₂ x := hAgree x hxK
        simp only [encodeTree, hxK, ↓reduceIte, hpx] at hpref
        have hrec := ih (π₂ x) K hK₁ hK₂ hAgree hpref
        refine ⟨?_, ?_, ?_, ?_, hrec.tail_prefix⟩
        · simp only [encodeTree, hxK, ↓reduceIte, hpx, hrec.bits_eq]
        · simp only [encodeTree, hxK, ↓reduceIte, hpx, hrec.known_eq]
        · simp only [QueryTree.eval, hpx, hrec.eval_eq]
        · intro z hz
          simp only [encodeTree, hxK, ↓reduceIte, hpx] at hz
          exact hrec.agree_known z hz
      · simp only [encodeTree, hxK, ↓reduceIte, List.append_assoc] at hpref
        obtain ⟨hpx, htail⟩ := encodeHint_prefix_spec Y i (hK₁ x hxK) (hK₂ x hxK) hpref
        have hK₁' : ∀ z ∉ insert x K, π₁ z ∈ Set.range Y := fun z hz =>
          hK₁ z fun h => hz (Finset.mem_insert_of_mem h)
        have hK₂' : ∀ z ∉ insert x K, π₂ z ∈ Set.range Y := fun z hz =>
          hK₂ z fun h => hz (Finset.mem_insert_of_mem h)
        have hAgree' : ∀ z ∈ insert x K, π₁ z = π₂ z := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzK
          · exact hpx
          · exact hAgree z hzK
        rw [hpx] at htail
        have hrec := ih (π₂ x) (insert x K) hK₁' hK₂' hAgree' htail
        refine ⟨?_, ?_, ?_, ?_, hrec.tail_prefix⟩
        · simp only [encodeTree, hxK, ↓reduceIte, hpx, hrec.bits_eq]
        · simp only [encodeTree, hxK, ↓reduceIte, hpx, hrec.known_eq]
        · simp only [QueryTree.eval, hpx, hrec.eval_eq]
        · intro z hz
          simp only [encodeTree, hxK, ↓reduceIte, hpx] at hz
          exact hrec.agree_known z hz

/-- Case-1 preimages for batch `i`: `{x | π x ∈ Set.range (batchEmbed Y i)}`. -/
private noncomputable def batchPreimage (π : Equiv.Perm (Fin N)) (i : Fin r) : Finset (Fin N) :=
  Finset.univ.image fun j : Fin k => π.symm (batchEmbed Y i j)

open scoped Classical in
/-- Case-2 preimages for batch `i`: `{x | π x ∈ Set.range Y ∧ π x ∉ Set.range (batchEmbed Y i)}`. -/
private noncomputable def otherPreimage (π : Equiv.Perm (Fin N)) (i : Fin r) : Finset (Fin N) :=
  Finset.univ.filter fun x => π x ∈ Set.range Y ∧ π x ∉ Set.range (batchEmbed Y i)

private theorem card_batchPreimage (π : Equiv.Perm (Fin N)) (i : Fin r) :
    (batchPreimage Y π i).card = k := by
  rw [batchPreimage,
    Finset.card_image_of_injective _ (fun _ _ h => (batchEmbed Y i).injective (π.symm.injective h)),
    Finset.card_fin]

private theorem mem_batchPreimage_iff (π : Equiv.Perm (Fin N)) (i : Fin r) (x : Fin N) :
    x ∈ batchPreimage Y π i ↔ ∃ j : Fin k, batchEmbed Y i j = π x := by
  simp only [batchPreimage, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, (π.apply_symm_apply _).symm⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, by rw [hj, π.symm_apply_apply]⟩

private theorem mem_otherPreimage_iff (π : Equiv.Perm (Fin N)) (i : Fin r) (x : Fin N) :
    x ∈ otherPreimage Y π i ↔ π x ∈ Set.range Y ∧ π x ∉ Set.range (batchEmbed Y i) := by
  classical
  simp [otherPreimage]

private theorem encodeTree_length_le {α : Type} (π : Equiv.Perm (Fin N)) (i : Fin r)
    {q : ℕ} (t : QueryTree (Fin N) (Fin N) α q) (K : Finset (Fin N)) :
    (encodeTree Y π i t K).bits.length ≤
      (batchPreimage Y π i \ K).card * (1 + Nat.clog 2 k) +
      ((t.queries π ∩ otherPreimage Y π i) \ K).card * (1 + Nat.clog 2 (r * k)) := by
  induction t generalizing K with
  | ret _ =>
      simp only [encodeTree, List.length_nil, Nat.zero_le]
  | query x next ih =>
      classical
      have hsub_other (S : Finset (Fin N)) (hKS : K ⊆ S) :
          ((next (π x)).queries π ∩ otherPreimage Y π i) \ S ⊆
            ((QueryTree.query x next).queries π ∩ otherPreimage Y π i) \ K := by
        intro z hz
        simp only [Finset.mem_sdiff, Finset.mem_inter, QueryTree.queries, Finset.mem_insert] at hz ⊢
        obtain ⟨⟨hzq, hzo⟩, hzS⟩ := hz
        exact ⟨⟨Or.inr hzq, hzo⟩, fun h => hzS (hKS h)⟩
      by_cases hxK : x ∈ K
      · simp only [encodeTree, hxK, ↓reduceIte]
        exact (ih (π x) K).trans (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (Finset.card_le_card (hsub_other K Finset.Subset.rfl))) _)
      · simp only [encodeTree, hxK, ↓reduceIte, List.length_append]
        have hih := ih (π x) (insert x K)
        have hsubA : batchPreimage Y π i \ insert x K ⊆ batchPreimage Y π i \ K :=
          Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert x K)
        by_cases h₁ : ∃ j : Fin k, batchEmbed Y i j = π x
        · -- Case 1: `π x` lies in batch `i`, paying `1 + ⌈log₂ k⌉` bits.
          simp only [encodeHint, h₁, ↓reduceDIte, List.length_cons,
            Cslib.BitString.length_finIdxBits]
          have hxA : x ∈ batchPreimage Y π i \ K :=
            Finset.mem_sdiff.mpr ⟨(mem_batchPreimage_iff Y π i x).mpr h₁, hxK⟩
          have hcardA : (batchPreimage Y π i \ insert x K).card + 1 =
              (batchPreimage Y π i \ K).card := by
            have heq : batchPreimage Y π i \ insert x K = (batchPreimage Y π i \ K).erase x := by
              ext z
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
              tauto
            rw [heq, Finset.card_erase_add_one hxA]
          have hcardB : (((next (π x)).queries π ∩ otherPreimage Y π i) \ insert x K).card ≤
              (((QueryTree.query x next).queries π ∩ otherPreimage Y π i) \ K).card :=
            Finset.card_le_card (hsub_other (insert x K) (Finset.subset_insert x K))
          nlinarith
        · by_cases h₂ : ∃ p : Fin (r * k), Y p = π x
          · -- Case 2: `π x` lies in another batch of `Y`, paying `1 + ⌈log₂ (r * k)⌉` bits.
            simp only [encodeHint, h₁, h₂, ↓reduceDIte, List.length_cons,
              Cslib.BitString.length_finIdxBits]
            have hxB : x ∈ ((QueryTree.query x next).queries π ∩ otherPreimage Y π i) \ K :=
              Finset.mem_sdiff.mpr
                ⟨Finset.mem_inter.mpr
                  ⟨Finset.mem_insert_self x _, (mem_otherPreimage_iff Y π i x).mpr ⟨h₂, h₁⟩⟩, hxK⟩
            have hsubB : ((next (π x)).queries π ∩ otherPreimage Y π i) \ insert x K ⊆
                (((QueryTree.query x next).queries π ∩ otherPreimage Y π i) \ K).erase x := by
              intro z hz
              simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hz
              obtain ⟨hzq, hzx, hzK⟩ := hz
              exact Finset.mem_erase.mpr
                ⟨hzx, hsub_other K Finset.Subset.rfl (Finset.mem_sdiff.mpr ⟨hzq, hzK⟩)⟩
            have hcardB : (((next (π x)).queries π ∩ otherPreimage Y π i) \ insert x K).card + 1 ≤
                (((QueryTree.query x next).queries π ∩ otherPreimage Y π i) \ K).card := by
              calc (((next (π x)).queries π ∩ otherPreimage Y π i) \ insert x K).card + 1
                  ≤ ((((QueryTree.query x next).queries π ∩ otherPreimage Y π i) \ K).erase
                      x).card + 1 :=
                    Nat.add_le_add_right (Finset.card_le_card hsubB) 1
                _ = (((QueryTree.query x next).queries π ∩ otherPreimage Y π i) \ K).card :=
                    Finset.card_erase_add_one hxB
            have hcardA := Finset.card_le_card hsubA
            nlinarith
          · -- Case 3: `π x ∉ Set.range Y`, emitting no hint bits.
            simp only [encodeHint, h₁, h₂, ↓reduceDIte, List.length_nil, zero_add]
            exact hih.trans (Nat.add_le_add
              (Nat.mul_le_mul_right _ (Finset.card_le_card hsubA))
              (Nat.mul_le_mul_right _ (Finset.card_le_card
                (hsub_other (insert x K) (Finset.subset_insert x K)))))

end TreeSimulation

section BatchSimulation

variable {N k r S Q : ℕ}
variable (advice : Equiv.Perm (Fin N) → BitString S)
variable (alg : BitString S → (Fin k ↪ Fin N) → QueryTree (Fin N) (Fin N) (Fin k → Fin N) Q)

/-- Sequentially simulate batches `0, …, t - 1`, emitting adaptive hints and updating `known`. -/
private noncomputable def encodeBatches (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N)) :
    (t : ℕ) → t ≤ r → Finset (Fin N) → SimState N
  | 0, _, K => ⟨[], K⟩
  | t + 1, ht, K =>
      let prev := encodeBatches Y π t (Nat.le_of_succ_le ht) K
      let i : Fin r := ⟨t, ht⟩
      let tree := alg (advice π) (batchEmbed Y i)
      let cur := encodeTree Y π i tree prev.known
      ⟨prev.bits ++ cur.bits, cur.known ∪ Finset.univ.image (fun j : Fin k => tree.eval π j)⟩

private theorem subset_encodeBatches_known (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N))
    (t : ℕ) (ht : t ≤ r) (K : Finset (Fin N)) :
    K ⊆ (encodeBatches advice alg Y π t ht K).known := by
  induction t with
  | zero => exact Finset.Subset.rfl
  | succ t ih =>
      simp only [encodeBatches]
      exact (ih (Nat.le_of_succ_le ht)).trans
        ((subset_encodeTree_known Y π ⟨t, ht⟩ _ _).trans Finset.subset_union_left)

private theorem mem_encodeBatches_known_of_lt
    (halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j))
    (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N))
    (t : ℕ) (ht : t ≤ r) (K : Finset (Fin N))
    (i : Fin r) (hi : i.val < t) (j : Fin k) :
    π.symm (batchEmbed Y i j) ∈ (encodeBatches advice alg Y π t ht K).known := by
  induction t with
  | zero => omega
  | succ t ih =>
      simp only [encodeBatches]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact (subset_encodeTree_known Y π ⟨t, ht⟩ _ _ |>.trans Finset.subset_union_left)
          (ih (Nat.le_of_succ_le ht) hlt)
      · have hi' : i = ⟨t, ht⟩ := Fin.ext heq
        subst hi'
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩)
        exact halg π (batchEmbed Y ⟨t, ht⟩) j

/-- Mutual agreement established when two permutations sharing the same advice produce compatible
hint prefixes across the first `t` batches. -/
private structure BatchesPrefixSpec (Y : Fin (r * k) ↪ Fin N) (π₁ π₂ : Equiv.Perm (Fin N))
    (t : ℕ) (ht : t ≤ r) (K : Finset (Fin N)) (tail₁ tail₂ : List Bool) : Prop where
  /-- Concatenated hint bitstreams coincide across the first `t` batches. -/
  bits_eq : (encodeBatches advice alg Y π₁ t ht K).bits =
    (encodeBatches advice alg Y π₂ t ht K).bits
  /-- Resulting known-input sets coincide. -/
  known_eq : (encodeBatches advice alg Y π₁ t ht K).known =
    (encodeBatches advice alg Y π₂ t ht K).known
  /-- Both permutations agree on every input known after `t` batches. -/
  agree_known : ∀ x ∈ (encodeBatches advice alg Y π₁ t ht K).known, π₁ x = π₂ x
  /-- The remaining suffixes remain prefix-related. -/
  tail_prefix : tail₁ <+: tail₂

private theorem encodeBatches_prefix_spec
    (halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j))
    (Y : Fin (r * k) ↪ Fin N) (π₁ π₂ : Equiv.Perm (Fin N))
    (hadv : advice π₁ = advice π₂)
    (t : ℕ) (ht : t ≤ r) (K : Finset (Fin N))
    (hK₁ : ∀ x ∉ K, π₁ x ∈ Set.range Y)
    (hK₂ : ∀ x ∉ K, π₂ x ∈ Set.range Y)
    (hAgree : ∀ x ∈ K, π₁ x = π₂ x)
    {tail₁ tail₂ : List Bool}
    (hpref : (encodeBatches advice alg Y π₁ t ht K).bits ++ tail₁ <+:
      (encodeBatches advice alg Y π₂ t ht K).bits ++ tail₂) :
    BatchesPrefixSpec advice alg Y π₁ π₂ t ht K tail₁ tail₂ := by
  induction t generalizing tail₁ tail₂ with
  | zero =>
      simp only [encodeBatches, List.nil_append] at hpref
      exact ⟨rfl, rfl, hAgree, hpref⟩
  | succ t ih =>
      simp only [encodeBatches, List.append_assoc] at hpref
      have hprev := ih (Nat.le_of_succ_le ht) hpref
      set K₁ := (encodeBatches advice alg Y π₁ t (Nat.le_of_succ_le ht) K).known
      have hK_sub : K ⊆ K₁ := subset_encodeBatches_known advice alg Y π₁ t (Nat.le_of_succ_le ht) K
      set i : Fin r := ⟨t, ht⟩
      set tree := alg (advice π₁) (batchEmbed Y i)
      have htail₁ := hprev.tail_prefix
      rw [← hprev.known_eq, ← hadv] at htail₁
      have hcur := encodeTree_prefix_spec Y π₁ π₂ i tree K₁
        (fun x hx => hK₁ x fun h => hx (hK_sub h))
        (fun x hx => hK₂ x fun h => hx (hK_sub h))
        hprev.agree_known htail₁
      refine ⟨?_, ?_, ?_, hcur.tail_prefix⟩
      · dsimp only [encodeBatches]
        rw [hprev.bits_eq, ← hprev.known_eq, ← hadv, hcur.bits_eq]
      · dsimp only [encodeBatches]
        rw [← hprev.known_eq, ← hadv, hcur.known_eq, hcur.eval_eq]
      · intro x hx
        simp only [encodeBatches] at hx
        rcases Finset.mem_union.mp hx with hxK₂ | hxImg
        · exact hcur.agree_known x hxK₂
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxImg
          have h1 : π₁ (tree.eval π₁ j) = batchEmbed Y i j := by
            rw [halg π₁ (batchEmbed Y i) j, π₁.apply_symm_apply]
          have h2 : π₂ (tree.eval π₁ j) = batchEmbed Y i j := by
            rw [hcur.eval_eq]
            dsimp only [tree]
            rw [hadv, halg π₂ (batchEmbed Y i) j, π₂.apply_symm_apply]
          rw [h1, h2]

private theorem encodeBatches_length_le (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N))
    (t : ℕ) (ht : t ≤ r) (K : Finset (Fin N)) :
    (encodeBatches advice alg Y π t ht K).bits.length ≤
      (t * k) * (1 + Nat.clog 2 k) +
      (∑ j : Fin t,
        ((alg (advice π) (batchEmbed Y ⟨j.val, lt_of_lt_of_le j.isLt ht⟩)).queries π ∩
          otherPreimage Y π ⟨j.val, lt_of_lt_of_le j.isLt ht⟩).card) *
        (1 + Nat.clog 2 (r * k)) := by
  induction t with
  | zero =>
      simp only [encodeBatches, List.length_nil, Nat.zero_le]
  | succ t ih =>
      simp only [encodeBatches, List.length_append]
      have hprev := ih (Nat.le_of_succ_le ht)
      set i : Fin r := ⟨t, ht⟩
      set tree := alg (advice π) (batchEmbed Y i)
      set K₁ := (encodeBatches advice alg Y π t (Nat.le_of_succ_le ht) K).known
      have hcur := encodeTree_length_le Y π i tree K₁
      have hA : (batchPreimage Y π i \ K₁).card ≤ k :=
        (Finset.card_le_card Finset.sdiff_subset).trans_eq (card_batchPreimage Y π i)
      have hB : ((tree.queries π ∩ otherPreimage Y π i) \ K₁).card ≤
          (tree.queries π ∩ otherPreimage Y π i).card :=
        Finset.card_le_card Finset.sdiff_subset
      have hcur' : (encodeTree Y π i tree K₁).bits.length ≤
          k * (1 + Nat.clog 2 k) +
          (tree.queries π ∩ otherPreimage Y π i).card * (1 + Nat.clog 2 (r * k)) :=
        hcur.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hB))
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      calc (encodeBatches advice alg Y π t (Nat.le_of_succ_le ht) K).bits.length +
            (encodeTree Y π i tree K₁).bits.length
          ≤ ((t * k) * (1 + Nat.clog 2 k) +
              (∑ x : Fin t, ((alg (advice π) (batchEmbed Y ⟨x.val, _⟩)).queries π ∩
                otherPreimage Y π ⟨x.val, _⟩).card) * (1 + Nat.clog 2 (r * k))) +
            (k * (1 + Nat.clog 2 k) +
              (tree.queries π ∩ otherPreimage Y π i).card * (1 + Nat.clog 2 (r * k))) :=
            Nat.add_le_add hprev hcur'
        _ = ((t + 1) * k) * (1 + Nat.clog 2 k) +
              ((∑ x : Fin t, ((alg (advice π) (batchEmbed Y ⟨x.val, _⟩)).queries π ∩
                otherPreimage Y π ⟨x.val, _⟩).card) +
                (tree.queries π ∩ otherPreimage Y π i).card) * (1 + Nat.clog 2 (r * k)) := by
            ring

/-- Full self-delimiting codeword for `π` relative to a shared sequence of `r` disjoint `k`-batches
`Y : Fin (r * k) ↪ Fin N`. -/
private noncomputable def encodePerm (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N)) :
    List Bool :=
  List.ofFn (advice π) ++
    Cslib.BitString.encodeFintype (extMap Y π) ++
    (encodeBatches advice alg Y π r le_rfl (initKnown Y π)).bits

private theorem encodePerm_eq_of_prefix
    (halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j))
    (Y : Fin (r * k) ↪ Fin N) {π₁ π₂ : Equiv.Perm (Fin N)}
    (hpref : encodePerm advice alg Y π₁ <+: encodePerm advice alg Y π₂) :
    π₁ = π₂ := by
  -- Peel off the fixed-length advice and `extMap` headers.
  simp only [encodePerm, List.append_assoc] at hpref
  have hlen1 : (List.ofFn (advice π₁)).length = (List.ofFn (advice π₂)).length := by
    simp only [List.length_ofFn]
  obtain ⟨hadv_list, hpref2⟩ := Cslib.BitString.prefix_append_of_length_eq hlen1 hpref
  have hadv : advice π₁ = advice π₂ := List.ofFn_injective hadv_list
  have hlen2 : (Cslib.BitString.encodeFintype (extMap Y π₁)).length =
      (Cslib.BitString.encodeFintype (extMap Y π₂)).length := by
    simp only [Cslib.BitString.length_encodeFintype]
  obtain ⟨hext_bits, hpref3⟩ := Cslib.BitString.prefix_append_of_length_eq hlen2 hpref2
  have hext : extMap Y π₁ = extMap Y π₂ := Cslib.BitString.encodeFintype_injective hext_bits
  obtain ⟨hKeq, hAgree0⟩ := extMap_eq_imp_initKnown hext
  -- Decode all `r` batches from the remaining hint suffix.
  rw [← hKeq] at hpref3
  have hpref3' : (encodeBatches advice alg Y π₁ r le_rfl (initKnown Y π₁)).bits ++ [] <+:
      (encodeBatches advice alg Y π₂ r le_rfl (initKnown Y π₁)).bits ++ [] := by
    simpa only [List.append_nil] using hpref3
  have hK₁ : ∀ x ∉ initKnown Y π₁, π₁ x ∈ Set.range Y := fun x hx =>
    not_not.mp ((mem_initKnown_iff Y π₁ x).not.mp hx)
  have hK₂ : ∀ x ∉ initKnown Y π₁, π₂ x ∈ Set.range Y := fun x hx =>
    not_not.mp ((mem_initKnown_iff Y π₂ x).not.mp (hKeq ▸ hx))
  have hspec :=
    encodeBatches_prefix_spec advice alg halg Y π₁ π₂ hadv r le_rfl (initKnown Y π₁)
      hK₁ hK₂ hAgree0 hpref3'
  -- Every `x : Fin N` is either in `initKnown` or recovered in one of the `r` batches.
  refine Equiv.ext fun x => ?_
  by_cases hx : π₁ x ∈ Set.range Y
  · obtain ⟨p, hp⟩ := hx
    set ij := finProdFinEquiv.symm p
    have hbatch : batchEmbed Y ij.1 ij.2 = π₁ x := by
      change Y (finProdFinEquiv (ij.1, ij.2)) = π₁ x
      rwa [Prod.mk.eta, Equiv.apply_symm_apply]
    have hx_mem : x ∈ (encodeBatches advice alg Y π₁ r le_rfl (initKnown Y π₁)).known := by
      have hm := mem_encodeBatches_known_of_lt advice alg halg Y π₁ r le_rfl (initKnown Y π₁)
        ij.1 ij.1.isLt ij.2
      rwa [hbatch, π₁.symm_apply_apply] at hm
    exact hspec.agree_known x hx_mem
  · exact hspec.agree_known x (subset_encodeBatches_known advice alg Y π₁ r le_rfl (initKnown Y π₁)
      ((mem_initKnown_iff Y π₁ x).mpr hx))

end BatchSimulation

section CrossBatchDoubleCounting

/-- Positions in `Fin (r * k)` outside the `i`-th batch. -/
private abbrev OtherIdx (k r : ℕ) (i : Fin r) : Type :=
  {p : Fin (r * k) // (finProdFinEquiv.symm p).1 ≠ i}

/-- Domain elements of `Fin N` outside the range of a single `k`-batch `B`. -/
private abbrev OutsideRange {N k : ℕ} (B : Fin k ↪ Fin N) : Type :=
  {y : Fin N // y ∉ Set.range B}

/-- Double-counting lemma: for any finite types `α, β` and any fixed element `v₀ : β`, the number
of embeddings `g : α ↪ β` hitting `v₀` satisfies `#{g | v₀ ∈ range g} * |β| = |α| * |α ↪ β|`. -/
private theorem card_embedding_mem_range_mul {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (v₀ : β) :
    (Finset.univ.filter fun g : α ↪ β => v₀ ∈ Set.range g).card * Fintype.card β =
      Fintype.card α * Fintype.card (α ↪ β) := by
  classical
  -- Symmetry via transpositions shows every `v : β` is hit by the same number of embeddings.
  have hconst : ∀ v : β,
      (Finset.univ.filter fun g : α ↪ β => v₀ ∈ Set.range g).card =
        (Finset.univ.filter fun g : α ↪ β => v ∈ Set.range g).card := by
    intro v
    refine Finset.card_bij (fun g _ => g.trans (Equiv.swap v₀ v).toEmbedding) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      obtain ⟨a, ha⟩ := hg
      exact ⟨a, by simp [ha]⟩
    · intro g₁ _ g₂ _ heq
      ext a
      have h := congrArg (fun f : α ↪ β => f a) heq
      simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply] at h
      exact (Equiv.swap v₀ v).injective h
    · intro g hg
      refine ⟨g.trans (Equiv.swap v₀ v).toEmbedding, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        obtain ⟨a, ha⟩ := hg
        exact ⟨a, by simp [ha]⟩
      · ext a
        simp
  -- Double-count pairs `(v, g)` with `v ∈ Set.range g`.
  calc (Finset.univ.filter fun g : α ↪ β => v₀ ∈ Set.range g).card * Fintype.card β
      = ∑ v : β, (Finset.univ.filter fun g : α ↪ β => v ∈ Set.range g).card := by
        rw [← Finset.card_univ, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun v _ => hconst v
    _ = ∑ v : β, ∑ g : α ↪ β, if v ∈ Set.range g then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.card_filter]
    _ = ∑ g : α ↪ β, ∑ v : β, if v ∈ Set.range g then 1 else 0 := Finset.sum_comm
    _ = ∑ g : α ↪ β, Fintype.card α := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.card_filter]
        have hfilt : Finset.univ.filter (fun v : β => v ∈ Set.range g) = Finset.univ.image g := by
          ext v
          simp
        rw [hfilt, Finset.card_image_of_injective _ g.injective, Finset.card_univ]
    _ = Fintype.card α * Fintype.card (α ↪ β) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

open scoped Classical in
/-- Reassemble an embedding `Fin (r * k) ↪ Fin N` from its `i`-th batch `B` and the remaining
embedding `g : OtherIdx k r i ↪ OutsideRange B`. -/
private noncomputable def embeddingSplitInv {N k r : ℕ} (i : Fin r) :
    (Σ B : Fin k ↪ Fin N, (OtherIdx k r i ↪ OutsideRange B)) → Fin (r * k) ↪ Fin N
  | ⟨B, g⟩ =>
    ⟨fun p =>
      if h : (finProdFinEquiv.symm p).1 = i then
        B (finProdFinEquiv.symm p).2
      else
        (g ⟨p, h⟩).val,
    fun p₁ p₂ heq => by
      dsimp only at heq
      split_ifs at heq with h₁ h₂ h₂
      · have hj : (finProdFinEquiv.symm p₁).2 = (finProdFinEquiv.symm p₂).2 := B.injective heq
        exact finProdFinEquiv.symm.injective (Prod.ext (h₁.trans h₂.symm) hj)
      · exact False.elim ((g ⟨p₂, h₂⟩).property ⟨_, heq⟩)
      · exact False.elim ((g ⟨p₁, h₁⟩).property ⟨_, heq.symm⟩)
      · exact congrArg Subtype.val (g.injective (Subtype.ext heq))⟩

private theorem batchEmbed_embeddingSplitInv {N k r : ℕ} (i : Fin r)
    (B : Fin k ↪ Fin N) (g : OtherIdx k r i ↪ OutsideRange B) :
    batchEmbed (embeddingSplitInv i ⟨B, g⟩) i = B := by
  refine Function.Embedding.ext fun j => ?_
  change (if h : (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 = i then
      B (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2
    else _) = B j
  simp only [Equiv.symm_apply_apply, ↓reduceDIte]

open scoped Classical in
/-- Splitting `Y : Fin (r * k) ↪ Fin N` into its `i`-th batch `B : Fin k ↪ Fin N` and the
remaining `r * k - k` entries mapped into `OutsideRange B`. -/
private noncomputable def embeddingSplitEquiv {N k r : ℕ} (i : Fin r) :
    (Fin (r * k) ↪ Fin N) ≃ Σ B : Fin k ↪ Fin N, (OtherIdx k r i ↪ OutsideRange B) where
  toFun Y :=
    ⟨batchEmbed Y i,
      ⟨fun p => ⟨Y p.val, by
        rintro ⟨j, hj⟩
        have hp : p.val = finProdFinEquiv (i, j) := Y.injective hj.symm
        exact p.property (by rw [hp, Equiv.symm_apply_apply])⟩,
      fun p₁ p₂ h => Subtype.ext (Y.injective (congrArg Subtype.val h))⟩⟩
  invFun := embeddingSplitInv i
  left_inv Y := by
    refine Function.Embedding.ext fun p => ?_
    change (if h : (finProdFinEquiv.symm p).1 = i then
        batchEmbed Y i (finProdFinEquiv.symm p).2
      else Y p) = Y p
    split_ifs with h
    · change Y (finProdFinEquiv (i, (finProdFinEquiv.symm p).2)) = Y p
      rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]
    · rfl
  right_inv := fun ⟨B, g⟩ => by
    have hB : batchEmbed (embeddingSplitInv i ⟨B, g⟩) i = B :=
      batchEmbed_embeddingSplitInv i B g
    refine Sigma.ext hB ?_
    have hheq : ∀ {B₁ B₂ : Fin k ↪ Fin N} (_ : B₁ = B₂)
        (f₁ : OtherIdx k r i ↪ OutsideRange B₁) (f₂ : OtherIdx k r i ↪ OutsideRange B₂),
        (∀ p, (f₁ p).val = (f₂ p).val) → HEq f₁ f₂ := by
      rintro B₁ _ rfl f₁ f₂ hval
      exact heq_of_eq (Function.Embedding.ext fun p => Subtype.ext (hval p))
    refine hheq hB _ g fun p => ?_
    change (if h : (finProdFinEquiv.symm p.val).1 = i then
        B (finProdFinEquiv.symm p.val).2
      else (g ⟨p.val, h⟩).val) = (g p).val
    simp only [p.property, ↓reduceDIte]

private theorem batchEmbed_embeddingSplitEquiv_symm {N k r : ℕ} (i : Fin r)
    (B : Fin k ↪ Fin N) (g : OtherIdx k r i ↪ OutsideRange B) :
    batchEmbed ((embeddingSplitEquiv (N := N) (k := k) (r := r) i).symm ⟨B, g⟩) i = B :=
  batchEmbed_embeddingSplitInv i B g

private theorem card_otherIdx {k r : ℕ} (i : Fin r) :
    Fintype.card (OtherIdx k r i) = r * k - k := by
  classical
  let e : {p : Fin (r * k) // (finProdFinEquiv.symm p).1 = i} ≃ Fin k :=
    { toFun := fun p => (finProdFinEquiv.symm p.val).2
      invFun := fun j => ⟨finProdFinEquiv (i, j), by simp only [Equiv.symm_apply_apply]⟩
      left_inv := fun ⟨p, hp⟩ => by
        refine Subtype.ext ?_
        change finProdFinEquiv (i, (finProdFinEquiv.symm p).2) = p
        rw [← hp, Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun j => by
        change (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = j
        simp only [Equiv.symm_apply_apply] }
  have h1 : Fintype.card {p : Fin (r * k) // (finProdFinEquiv.symm p).1 = i} = k :=
    (Fintype.card_congr e).trans (Fintype.card_fin k)
  rw [Fintype.card_subtype_compl, Fintype.card_fin, h1]

private theorem card_otherVal {N k : ℕ} (B : Fin k ↪ Fin N) :
    Fintype.card (OutsideRange B) = N - k := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_fin]
  have hrange : Fintype.card (Set.range B) = k :=
    (Fintype.card_congr (Equiv.ofInjective B B.injective)).symm.trans (Fintype.card_fin k)
  rw [hrange]

private theorem sum_otherPreimage_mul_le {N k r S Q : ℕ}
    (advice : Equiv.Perm (Fin N) → BitString S)
    (alg : BitString S → (Fin k ↪ Fin N) → QueryTree (Fin N) (Fin N) (Fin k → Fin N) Q)
    (π : Equiv.Perm (Fin N)) (i : Fin r) :
    (N - k) * ∑ Y : Fin (r * k) ↪ Fin N,
        ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card ≤
      Q * (r * k - k) * Fintype.card (Fin (r * k) ↪ Fin N) := by
  classical
  -- Phase 1: Reindex `Y` by its `i`-th batch `B` and the remaining embedding `g`.
  let e := embeddingSplitEquiv (N := N) (k := k) (r := r) i
  have hreindex :
      ∑ Y : Fin (r * k) ↪ Fin N,
        ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card =
      ∑ B : Fin k ↪ Fin N, ∑ g : OtherIdx k r i ↪ OutsideRange B,
        ((alg (advice π) B).queries π ∩ otherPreimage (e.symm ⟨B, g⟩) π i).card := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun g _ => ?_
    rw [batchEmbed_embeddingSplitEquiv_symm i B g]
  have hcard_total :
      Fintype.card (Fin (r * k) ↪ Fin N) =
        ∑ B : Fin k ↪ Fin N, Fintype.card (OtherIdx k r i ↪ OutsideRange B) := by
    rw [Fintype.card_congr e, Fintype.card_sigma]
  rw [hreindex, hcard_total, Finset.mul_sum, Finset.mul_sum]
  -- Phase 2: Fix `B`, swap the sum over `g` and `x ∈ T`, and apply `card_embedding_mem_range_mul`.
  refine Finset.sum_le_sum fun B _ => ?_
  set T := (alg (advice π) B).queries π
  have hT_le : T.card ≤ Q := QueryTree.card_queries_le _ π
  let GType := OtherIdx k r i ↪ OutsideRange B
  have hmem_iff : ∀ (g : GType) (x : Fin N),
      x ∈ otherPreimage (e.symm ⟨B, g⟩) π i ↔
        ∃ h : π x ∉ Set.range B, (⟨π x, h⟩ : OutsideRange B) ∈ Set.range g := by
    intro g x
    rw [mem_otherPreimage_iff, batchEmbed_embeddingSplitEquiv_symm i B g]
    constructor
    · rintro ⟨⟨p, hp⟩, hnotB⟩
      refine ⟨hnotB, ?_⟩
      change (if h : (finProdFinEquiv.symm p).1 = i then B (finProdFinEquiv.symm p).2
        else (g ⟨p, h⟩).val) = π x at hp
      split_ifs at hp with hpi
      · exact False.elim (hnotB ⟨_, hp⟩)
      · exact ⟨⟨p, hpi⟩, Subtype.ext hp⟩
    · rintro ⟨hnotB, ⟨p, hp⟩⟩
      refine ⟨⟨p.val, ?_⟩, hnotB⟩
      change (if h : (finProdFinEquiv.symm p.val).1 = i then B (finProdFinEquiv.symm p.val).2
        else (g ⟨p.val, h⟩).val) = π x
      simp only [p.property, ↓reduceDIte]
      exact congrArg Subtype.val hp
  have hswap :
      ∑ g : GType, (T ∩ otherPreimage (e.symm ⟨B, g⟩) π i).card =
      ∑ x ∈ T,
        (Finset.univ.filter fun g : GType => x ∈ otherPreimage (e.symm ⟨B, g⟩) π i).card := by
    calc ∑ g : GType, (T ∩ otherPreimage (e.symm ⟨B, g⟩) π i).card
        = ∑ g : GType, ∑ x ∈ T, if x ∈ otherPreimage (e.symm ⟨B, g⟩) π i then 1 else 0 := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
      _ = ∑ x ∈ T, ∑ g : GType, if x ∈ otherPreimage (e.symm ⟨B, g⟩) π i then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ x ∈ T, (Finset.univ.filter fun g : GType =>
            x ∈ otherPreimage (e.symm ⟨B, g⟩) π i).card := by
            refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
  rw [hswap, Finset.mul_sum]
  have hterm : ∀ x ∈ T,
      (N - k) * (Finset.univ.filter fun g : GType => x ∈ otherPreimage (e.symm ⟨B, g⟩) π i).card ≤
      (r * k - k) * Fintype.card GType := by
    intro x _
    by_cases hxB : π x ∈ Set.range B
    · have hempty : (Finset.univ.filter fun g : GType =>
          x ∈ otherPreimage (e.symm ⟨B, g⟩) π i) = ∅ := by
        ext g
        simp [hmem_iff, hxB]
      rw [hempty, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
    · have hfilt : (Finset.univ.filter fun g : GType =>
          x ∈ otherPreimage (e.symm ⟨B, g⟩) π i) =
          (Finset.univ.filter fun g : GType => (⟨π x, hxB⟩ : OutsideRange B) ∈ Set.range g) := by
        ext g
        simp [hmem_iff, hxB]
      rw [hfilt, mul_comm, ← card_otherVal B,
        card_embedding_mem_range_mul (⟨π x, hxB⟩ : OutsideRange B), card_otherIdx i]
  calc ∑ x ∈ T, (N - k) * (Finset.univ.filter fun g : GType =>
        x ∈ otherPreimage (e.symm ⟨B, g⟩) π i).card
      ≤ ∑ _x ∈ T, (r * k - k) * Fintype.card GType := Finset.sum_le_sum hterm
    _ = T.card * ((r * k - k) * Fintype.card GType) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Q * (r * k - k) * Fintype.card GType := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_right _ hT_le

end CrossBatchDoubleCounting

end CompressionCodec

/-- Kraft–Gibbs lower bound on the total encoding length of `encodePerm advice alg Y` summed over
all permutations `π : Equiv.Perm (Fin N)`. -/
private theorem sum_encodePerm_length_ge_kraft {N k S Q r : ℕ}
    (advice : Equiv.Perm (Fin N) → BitString S)
    (alg : BitString S → (Fin k ↪ Fin N) → QueryTree (Fin N) (Fin N) (Fin k → Fin N) Q)
    (halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j))
    (Y : Fin (r * k) ↪ Fin N) :
    (N.factorial : ℝ) * Real.logb 2 (N.factorial : ℝ) ≤
      ∑ π : Equiv.Perm (Fin N), ((encodePerm advice alg Y π).length : ℝ) := by
  classical
  have hperm_card : Fintype.card (Equiv.Perm (Fin N)) = N.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hN_fac_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  let p : PMF (Equiv.Perm (Fin N)) := Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N))
  have hinj : Set.InjOn (encodePerm advice alg Y) p.support := fun π₁ _ π₂ _ heq =>
    encodePerm_eq_of_prefix advice alg halg Y (heq ▸ List.prefix_refl _)
  have hpf : InformationTheory.IsPrefixFree (encodePerm advice alg Y '' p.support) := by
    rintro _ ⟨π₁, _, rfl⟩ _ ⟨π₂, _, rfl⟩ hpre
    exact congrArg (encodePerm advice alg Y) (encodePerm_eq_of_prefix advice alg halg Y hpre)
  have hbound := Cslib.Probability.Coding.entropy_le_expected_length_of_isPrefixFree
    (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N)))
    (encodePerm advice alg Y) hinj hpf
  rw [Cslib.Probability.PMF.entropy_uniform, hperm_card] at hbound
  have hmul : ∀ π : Equiv.Perm (Fin N),
      (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N)) π).toReal =
        (N.factorial : ℝ)⁻¹ := fun π => by
    simp [Cslib.Probability.PMF.uniformOfFintype_apply, hperm_card]
  simp only [hmul, ← Finset.mul_sum] at hbound
  have h := mul_le_mul_of_nonneg_left hbound hN_fac_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hN_fac_pos.ne', one_mul] at h

/-- **Theorem 4 (Part 1, exact finite inequality, `k < N`)**: Any deterministic adaptive oracle
algorithm using `S` bits of advice on `π ∈ Equiv.Perm (Fin N)` and at most `Q` queries per
`k`-tuple to invert `π` on every `k`-tuple of distinct elements satisfies, for every multiple
`m = r * k` with `1 ≤ r` and `m ≤ N`:
`S + 1 ≥ log₂(m!) - m * (1 + ⌈log₂ k⌉) - (Q * m * (m - k)) / (k * (N - k)) * (1 + ⌈log₂ m⌉)`. -/
theorem oracle_batch_inversion_finite_lower_bound {N k r S Q : ℕ}
    (hk : 1 ≤ k) (hkN : k < N) (hr : 1 ≤ r) (hm : r * k ≤ N)
    (advice : Equiv.Perm (Fin N) → BitString S)
    (alg : BitString S → (Fin k ↪ Fin N) → QueryTree (Fin N) (Fin N) (Fin k → Fin N) Q)
    (halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j)) :
    Real.logb 2 ((r * k).factorial : ℝ) - ((r * k : ℕ) : ℝ) * (1 + (Nat.clog 2 k : ℝ)) -
      ((Q * (r * k) * (r * k - k) : ℕ) : ℝ) / ((k * (N - k) : ℕ) : ℝ) *
        (1 + (Nat.clog 2 (r * k) : ℝ)) ≤
      (S : ℝ) + 1 := by
  classical
  set m := r * k
  have hY_nonempty : Nonempty (Fin m ↪ Fin N) := ⟨⟨Fin.castLE hm, Fin.castLE_injective hm⟩⟩
  have hY_card_pos : (0 : ℝ) < (Fintype.card (Fin m ↪ Fin N) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin m ↪ Fin N)
  have hperm_card : Fintype.card (Equiv.Perm (Fin N)) = N.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hN_fac_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hNk_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkN
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  -- Phase 1: Sum the Kraft–Gibbs lower bound over all `Y : Fin m ↪ Fin N`.
  have hsum_kraft :
      (Fintype.card (Fin m ↪ Fin N) : ℝ) * (N.factorial : ℝ) * Real.logb 2 (N.factorial : ℝ) ≤
        ∑ π : Equiv.Perm (Fin N),
          ∑ Y : Fin m ↪ Fin N, ((encodePerm advice alg Y π).length : ℝ) := by
    calc (Fintype.card (Fin m ↪ Fin N) : ℝ) * (N.factorial : ℝ) * Real.logb 2 (N.factorial : ℝ)
        = ∑ _Y : Fin m ↪ Fin N, (N.factorial : ℝ) * Real.logb 2 (N.factorial : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ Y : Fin m ↪ Fin N, ∑ π : Equiv.Perm (Fin N), ((encodePerm advice alg Y π).length : ℝ) :=
          Finset.sum_le_sum fun Y _ => sum_encodePerm_length_ge_kraft advice alg halg Y
      _ = ∑ π : Equiv.Perm (Fin N), ∑ Y : Fin m ↪ Fin N, ((encodePerm advice alg Y π).length : ℝ) :=
          Finset.sum_comm
  -- Phase 2: Upper-bound `∑ Y, |encodePerm Y π|` for each fixed `π` via double counting.
  have hpi_upper : ∀ π : Equiv.Perm (Fin N),
      ∑ Y : Fin m ↪ Fin N, ((encodePerm advice alg Y π).length : ℝ) ≤
        (Fintype.card (Fin m ↪ Fin N) : ℝ) *
          ((S : ℝ) + (Real.logb 2 (N.factorial : ℝ) - Real.logb 2 (m.factorial : ℝ) + 1) +
            (m : ℝ) * (1 + (Nat.clog 2 k : ℝ)) +
            ((Q * m * (m - k) : ℕ) : ℝ) / ((k * (N - k) : ℕ) : ℝ) *
              (1 + (Nat.clog 2 m : ℝ))) := by
    intro π
    have hY_len : ∀ Y : Fin m ↪ Fin N,
        ((encodePerm advice alg Y π).length : ℝ) ≤
          ((S : ℝ) + (Real.logb 2 (N.factorial : ℝ) - Real.logb 2 (m.factorial : ℝ) + 1) +
            (m : ℝ) * (1 + (Nat.clog 2 k : ℝ))) +
          ((∑ i : Fin r,
            ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card : ℕ) : ℝ) *
            (1 + (Nat.clog 2 m : ℝ)) := by
      intro Y
      have hlen_nat : (encodePerm advice alg Y π).length =
          S + (Cslib.BitString.encodeFintype (extMap Y π)).length +
            (encodeBatches advice alg Y π r le_rfl (initKnown Y π)).bits.length := by
        simp only [encodePerm, List.length_append, List.length_ofFn]
      have hlen_split : ((encodePerm advice alg Y π).length : ℝ) =
          (S : ℝ) + ((Cslib.BitString.encodeFintype (extMap Y π)).length : ℝ) +
            ((encodeBatches advice alg Y π r le_rfl (initKnown Y π)).bits.length : ℝ) := by
        exact_mod_cast hlen_nat
      have hfield2 := length_encodeFintype_extMap_le Y hm π
      have hfield3 : ((encodeBatches advice alg Y π r le_rfl (initKnown Y π)).bits.length : ℝ) ≤
          (m : ℝ) * (1 + (Nat.clog 2 k : ℝ)) +
          ((∑ i : Fin r,
            ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card : ℕ) : ℝ) *
            (1 + (Nat.clog 2 m : ℝ)) := by
        exact_mod_cast encodeBatches_length_le advice alg Y π r le_rfl (initKnown Y π)
      linarith
    have hcase2_sum :
        ∑ Y : Fin m ↪ Fin N,
          ((∑ i : Fin r,
            ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card : ℕ) : ℝ) ≤
        (Fintype.card (Fin m ↪ Fin N) : ℝ) *
          (((Q * m * (m - k) : ℕ) : ℝ) / ((k * (N - k) : ℕ) : ℝ)) := by
      have hnat : (N - k) * ∑ Y : Fin m ↪ Fin N,
          ∑ i : Fin r, ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card ≤
          r * (Q * (m - k) * Fintype.card (Fin m ↪ Fin N)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        calc ∑ i : Fin r, (N - k) * ∑ Y : Fin m ↪ Fin N,
              ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card
            ≤ ∑ _i : Fin r, Q * (m - k) * Fintype.card (Fin m ↪ Fin N) :=
              Finset.sum_le_sum fun i _ => sum_otherPreimage_mul_le advice alg π i
          _ = r * (Q * (m - k) * Fintype.card (Fin m ↪ Fin N)) := by
              rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      have hreal : ((N - k : ℕ) : ℝ) *
          ∑ Y : Fin m ↪ Fin N,
            ((∑ i : Fin r,
              ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card : ℕ) : ℝ) ≤
          (r : ℝ) * (Q : ℝ) * ((m - k : ℕ) : ℝ) * (Fintype.card (Fin m ↪ Fin N) : ℝ) := by
        have h' : (((N - k) * ∑ Y : Fin m ↪ Fin N,
            ∑ i : Fin r,
              ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card : ℕ) : ℝ) ≤
            ((r * (Q * (m - k) * Fintype.card (Fin m ↪ Fin N)) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at h'
        linarith
      have hfrac_eq :
          (r : ℝ) * (Q : ℝ) * ((m - k : ℕ) : ℝ) / ((N - k : ℕ) : ℝ) =
            ((Q * m * (m - k) : ℕ) : ℝ) / ((k * (N - k) : ℕ) : ℝ) := by
        have hm_real : (m : ℝ) = (r : ℝ) * (k : ℝ) := by exact_mod_cast rfl
        push_cast
        rw [hm_real]
        field_simp [hk_pos.ne', hNk_pos.ne']
      rw [← hfrac_eq, ← mul_div_assoc, le_div_iff₀ hNk_pos]
      linarith
    calc ∑ Y : Fin m ↪ Fin N, ((encodePerm advice alg Y π).length : ℝ)
        ≤ ∑ Y : Fin m ↪ Fin N,
            (((S : ℝ) + (Real.logb 2 (N.factorial : ℝ) - Real.logb 2 (m.factorial : ℝ) + 1) +
              (m : ℝ) * (1 + (Nat.clog 2 k : ℝ))) +
            ((∑ i : Fin r,
              ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card : ℕ) : ℝ) *
              (1 + (Nat.clog 2 m : ℝ))) := Finset.sum_le_sum fun Y _ => hY_len Y
      _ = (Fintype.card (Fin m ↪ Fin N) : ℝ) *
            ((S : ℝ) + (Real.logb 2 (N.factorial : ℝ) - Real.logb 2 (m.factorial : ℝ) + 1) +
              (m : ℝ) * (1 + (Nat.clog 2 k : ℝ))) +
          (∑ Y : Fin m ↪ Fin N,
            ((∑ i : Fin r,
              ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card : ℕ) : ℝ)) *
            (1 + (Nat.clog 2 m : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.sum_mul]
      _ ≤ (Fintype.card (Fin m ↪ Fin N) : ℝ) *
            ((S : ℝ) + (Real.logb 2 (N.factorial : ℝ) - Real.logb 2 (m.factorial : ℝ) + 1) +
              (m : ℝ) * (1 + (Nat.clog 2 k : ℝ))) +
          ((Fintype.card (Fin m ↪ Fin N) : ℝ) *
            (((Q * m * (m - k) : ℕ) : ℝ) / ((k * (N - k) : ℕ) : ℝ))) *
            (1 + (Nat.clog 2 m : ℝ)) := by
          gcongr
      _ = (Fintype.card (Fin m ↪ Fin N) : ℝ) *
            ((S : ℝ) + (Real.logb 2 (N.factorial : ℝ) - Real.logb 2 (m.factorial : ℝ) + 1) +
              (m : ℝ) * (1 + (Nat.clog 2 k : ℝ)) +
              ((Q * m * (m - k) : ℕ) : ℝ) / ((k * (N - k) : ℕ) : ℝ) *
                (1 + (Nat.clog 2 m : ℝ))) := by
          ring
  -- Phase 3: Sum over all `π : Equiv.Perm (Fin N)` and divide by `|Fin m ↪ Fin N| * N! > 0`.
  have htotal :
      (Fintype.card (Fin m ↪ Fin N) : ℝ) * (N.factorial : ℝ) * Real.logb 2 (N.factorial : ℝ) ≤
        (Fintype.card (Fin m ↪ Fin N) : ℝ) * (N.factorial : ℝ) *
          ((S : ℝ) + (Real.logb 2 (N.factorial : ℝ) - Real.logb 2 (m.factorial : ℝ) + 1) +
            (m : ℝ) * (1 + (Nat.clog 2 k : ℝ)) +
            ((Q * m * (m - k) : ℕ) : ℝ) / ((k * (N - k) : ℕ) : ℝ) *
              (1 + (Nat.clog 2 m : ℝ))) := by
    calc _ ≤ ∑ π : Equiv.Perm (Fin N), ∑ Y : Fin m ↪ Fin N,
              ((encodePerm advice alg Y π).length : ℝ) := hsum_kraft
      _ ≤ ∑ _π : Equiv.Perm (Fin N), _ := Finset.sum_le_sum fun π _ => hpi_upper π
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, hperm_card, nsmul_eq_mul]
          ring
  have hcancel := le_of_mul_le_mul_left htotal (mul_pos hY_card_pos hN_fac_pos)
  linarith

end Cslib.Circuits.Boolean.Iteration
