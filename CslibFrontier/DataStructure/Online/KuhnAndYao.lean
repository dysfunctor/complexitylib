/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Online.Behavioral
public import CslibFrontier.DataStructure.Online.Randomized
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.Probability.Minimax
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases

/-!
# Finite-Horizon Kuhn Realization and Additive-Slack Yao Compiler for Online Algorithms

Bridges `BehavioralStrategy P` and `RandStrategy P` on arbitrary `Online.Problem` instances without
requiring `[Finite B.Mem]` ([Borodin and El-Yaniv][BorodinElYaniv1998]; cf. [Kuhn][Kuhn1953]),
yielding reusable oblivious `(c, b)`-competitiveness lower-bound compilers for every finite
additive slack `b ≠ ⊤` ([Yao][Yao1977]).

## Main results

* `Cslib.DataStructure.Online.exists_randStrategy_expectedCost_eq`: finite-horizon Kuhn
  realization of any `BehavioralStrategy P` by a `RandStrategy P` matching expected cost on any
  finite set of request sequences, without finiteness assumptions on `B.Mem`.
* `Cslib.DataStructure.Online.exists_le_mul_expectedCost_behavioral`: finite-support behavioural
  Yao principle.
* `Cslib.DataStructure.Online.not_isCompetitiveFrom_rand_of_yao`: additive-slack Yao lower-bound
  compiler for mixed randomized strategies (`RandStrategy P`) and every finite `b ≠ ⊤`.
* `Cslib.DataStructure.Online.not_isCompetitiveFrom_behavioral_of_yao`: additive-slack Yao
  lower-bound compiler for behavioural strategies (`BehavioralStrategy P`) and every finite `b ≠ ⊤`.

## References

* [A. Borodin and R. El-Yaniv, *Online Computation and Competitive Analysis*][BorodinElYaniv1998]
* [H. W. Kuhn, *Extensive Games and the Problem of Information*][Kuhn1953]
* [A. C.-C. Yao, *Probabilistic computations: toward a unified measure of complexity*][Yao1977]
-/

public section

namespace Cslib.DataStructure.Online

open Finset
open scoped BigOperators ENNReal

section Kuhn

/-! ### Finite-horizon Kuhn realization -/

/-- Independent product of `PMF`s over a list of coordinates, defaulting outside the list. -/
private noncomputable def prodPMFList {α β : Type} [DecidableEq α] (d : β) :
    List α → (α → PMF β) → PMF (α → β)
  | [], _ => PMF.pure (fun _ => d)
  | a :: as, p =>
    (p a).bind fun x =>
      (prodPMFList d as p).map fun f => Function.update f a x

private theorem mem_support_prodPMFList {α β : Type} [DecidableEq α] (d : β)
    {l : List α} (hl : l.Nodup) (p : α → PMF β) {f : α → β}
    (hf : f ∈ (prodPMFList d l p).support) {a : α} (ha : a ∈ l) :
    f a ∈ (p a).support := by
  induction l generalizing f with
  | nil => cases ha
  | cons a' as ih =>
    rw [List.nodup_cons] at hl
    supp_cases hf [prodPMFList] with ⟨x, hx, g, hg, rfl⟩
    by_cases h : a = a'
    · subst h
      simpa only [Function.update_self] using hx
    · have ha' : a ∈ as := (List.mem_cons.mp ha).resolve_left h
      simpa only [Function.update_of_ne h] using ih hl.2 hg ha'

private theorem tsum_prodPMFList_eval {α β : Type} [DecidableEq α] (d : β)
    {l : List α} (hl : l.Nodup) (p : α → PMF β) {a : α} (ha : a ∈ l) (g : β → ℝ≥0∞) :
    ∑' f, prodPMFList d l p f * g (f a) = ∑' x, p a x * g x := by
  induction l with
  | nil => cases ha
  | cons a' as ih =>
    rw [List.nodup_cons] at hl
    simp only [prodPMFList, Cslib.Probability.PMF.tsum_bind_mul, Cslib.Probability.PMF.tsum_map_mul]
    by_cases h : a = a'
    · subst h
      refine tsum_congr fun x => ?_
      simp only [Function.update_self, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    · have ha' : a ∈ as := (List.mem_cons.mp ha).resolve_left h
      simp only [Function.update_of_ne h, ih hl.2 ha', ENNReal.tsum_mul_right, PMF.tsum_coe,
        one_mul]

/-- Prefix-indexed memory table validity along a request sequence. -/
private def TableValidOn {P : Problem} (B : BehavioralStrategy P) :
    B.Mem → (List P.Req → B.Mem) → List P.Req → Prop
  | m, tbl, [] => tbl [] = m
  | m, tbl, r :: rs =>
    tbl [] = m ∧
    tbl [r] ∈ (B.step m r).support ∧
    TableValidOn B (tbl [r]) (fun rest => tbl (r :: rest)) rs

/-- Total step cost induced by a prefix-indexed memory table along a request sequence. -/
private def tableCost {P : Problem} (B : BehavioralStrategy P) :
    B.Mem → (List P.Req → B.Mem) → List P.Req → ℕ
  | _, _, [] => 0
  | m, tbl, r :: rs =>
    P.stepCost (B.project m) r (B.project (tbl [r])) +
      tableCost B (tbl [r]) (fun rest => tbl (r :: rest)) rs

/-- Deterministic online strategy following a prefix-indexed memory table from `s₀` whenever
supported by `B.step`, falling back to an arbitrary supported transition otherwise. -/
private noncomputable def detOfTable {P : Problem}
    (B : BehavioralStrategy P) (s₀ : P.State) (tbl : List P.Req → B.Mem) : DetStrategy P where
  Mem := P.State × List P.Req × B.Mem
  ValidMem := fun (_, _, m) => B.ValidMem m
  project := fun (_, _, m) => B.project m
  init s := (s, [], B.init s)
  step := fun (s, hist, m) r =>
    open Classical in
    let hist' := hist ++ [r]
    let m' :=
      if s = s₀ ∧ tbl hist' ∈ (B.step m r).support then tbl hist'
      else (B.step m r).support_nonempty.choose
    (s, hist', m')
  valid_init hs := B.valid_init hs
  valid_step r hm := by
    dsimp only
    split_ifs with h
    · exact B.valid_step r hm _ h.2
    · exact B.valid_step r hm _ (B.step _ r).support_nonempty.choose_spec

private theorem detOfTable_costFrom_eq {P : Problem}
    (B : BehavioralStrategy P) (s₀ : P.State) (tbl : List P.Req → B.Mem)
    (hist : List P.Req) (m : B.Mem) (reqs : List P.Req)
    (hv : TableValidOn B m (fun rest => tbl (hist ++ rest)) reqs) :
    (detOfTable B s₀ tbl).costFrom (s₀, hist, m) reqs =
      tableCost B m (fun rest => tbl (hist ++ rest)) reqs := by
  induction reqs generalizing hist m with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨_, hstep, hrest⟩ := hv
    have hstep' : tbl (hist ++ [r]) ∈ (B.step m r).support := hstep
    have hact : (detOfTable B s₀ tbl).step (s₀, hist, m) r =
        (s₀, hist ++ [r], tbl (hist ++ [r])) := by
      simp only [detOfTable, true_and, hstep', ↓reduceIte]
    have hshift : (fun rest => tbl ((hist ++ [r]) ++ rest)) =
        (fun rest => tbl (hist ++ (r :: rest))) := by
      funext rest
      simp only [List.append_assoc, List.singleton_append]
    rw [DetStrategy.costFrom_cons (A := detOfTable B s₀ tbl) (m := (s₀, hist, m)),
      hact, ih (hist ++ [r]) (tbl (hist ++ [r])) (hshift ▸ hrest)]
    simp only [detOfTable, tableCost, hshift]

/-- Combine a root memory `m` with per-first-request sub-tables. -/
private def combineTable {P : Problem} (B : BehavioralStrategy P)
    (m : B.Mem) (f : P.Req → List P.Req → B.Mem) : List P.Req → B.Mem
  | [] => m
  | r :: rs => f r rs

/-- Finite-depth prefix-tree sampler realizing `B` from memory `m` over all request sequences in
`S` of length at most `k`. -/
private noncomputable def sampleTree {P : Problem} [DecidableEq P.Req]
    (B : BehavioralStrategy P) :
    ℕ → B.Mem → Finset (List P.Req) → PMF (List P.Req → B.Mem)
  | 0, m, _ => PMF.pure (fun _ => m)
  | k + 1, m, S =>
    let firstReqs : Finset P.Req := S.biUnion fun
      | [] => ∅
      | r :: _ => {r}
    let tailS (r : P.Req) : Finset (List P.Req) := S.biUnion fun
      | [] => ∅
      | r' :: rs => if r' = r then {rs} else ∅
    let branch (r : P.Req) : PMF (List P.Req → B.Mem) :=
      (B.step m r).bind fun m' => sampleTree B k m' (tailS r)
    (prodPMFList (fun _ => m) firstReqs.toList branch).map (combineTable B m)

private theorem sampleTree_support_valid {P : Problem} [DecidableEq P.Req]
    (B : BehavioralStrategy P) :
    ∀ (k : ℕ) (m : B.Mem) (S : Finset (List P.Req)) (tbl : List P.Req → B.Mem),
      tbl ∈ (sampleTree B k m S).support →
      tbl [] = m ∧ ∀ reqs ∈ S, reqs.length ≤ k → TableValidOn B m tbl reqs
  | 0, m, S, tbl, htbl => by
    supp_cases htbl [sampleTree]
    refine ⟨rfl, fun reqs _ hlen => ?_⟩
    cases reqs with
    | nil => rfl
    | cons _ _ =>
      simp only [List.length_cons] at hlen
      omega
  | k + 1, m, S, tbl, htbl => by
    supp_cases htbl [sampleTree] with ⟨f, hf, rfl⟩
    refine ⟨rfl, fun reqs hreqs hlen => ?_⟩
    cases reqs with
    | nil => rfl
    | cons r rs =>
      have hr : r ∈ (S.biUnion fun | [] => ∅ | r :: _ => {r}).toList := by
        rw [Finset.mem_toList, Finset.mem_biUnion]
        exact ⟨r :: rs, hreqs, by simp only [Finset.mem_singleton]⟩
      have hfr := mem_support_prodPMFList (fun _ => m) (Finset.nodup_toList _) _ hf hr
      supp_cases hfr with ⟨m', hm', hsub⟩
      have hrs : rs ∈ S.biUnion fun | [] => ∅ | r' :: rs => if r' = r then {rs} else ∅ := by
        rw [Finset.mem_biUnion]
        exact ⟨r :: rs, hreqs, by simp only [↓reduceIte, Finset.mem_singleton]⟩
      have hih := sampleTree_support_valid B k m' _ (f r) hsub
      have hhead : f r [] = m' := hih.1
      refine ⟨rfl, ?_, ?_⟩
      · simpa only [combineTable, hhead] using hm'
      · simpa only [combineTable, hhead] using
          hih.2 rs hrs (Nat.le_of_succ_le_succ hlen)

private theorem sampleTree_expected_cost {P : Problem} [DecidableEq P.Req]
    (B : BehavioralStrategy P) :
    ∀ (k : ℕ) (m : B.Mem) (S : Finset (List P.Req)) (reqs : List P.Req),
      reqs ∈ S → reqs.length ≤ k →
      ∑' tbl, sampleTree B k m S tbl * (tableCost B m tbl reqs : ℝ≥0∞) =
        B.expectedCostFrom m reqs
  | 0, m, _, reqs, _, hlen => by
    cases reqs with
    | nil => simp only [tableCost, Nat.cast_zero, mul_zero, tsum_zero,
        BehavioralStrategy.expectedCostFrom_nil]
    | cons _ _ =>
      simp only [List.length_cons] at hlen
      omega
  | k + 1, m, S, reqs, hreqs, hlen => by
    cases reqs with
    | nil => simp only [tableCost, Nat.cast_zero, mul_zero, tsum_zero,
        BehavioralStrategy.expectedCostFrom_nil]
    | cons r rs =>
      simp only [sampleTree, Cslib.Probability.PMF.tsum_map_mul]
      have hr : r ∈ (S.biUnion fun | [] => ∅ | r :: _ => {r}).toList := by
        rw [Finset.mem_toList, Finset.mem_biUnion]
        exact ⟨r :: rs, hreqs, by simp only [Finset.mem_singleton]⟩
      set tailS : Finset (List P.Req) :=
        S.biUnion fun | [] => ∅ | r' :: rs => if r' = r then {rs} else ∅
      have hrs : rs ∈ tailS := by
        rw [Finset.mem_biUnion]
        exact ⟨r :: rs, hreqs, by simp only [↓reduceIte, Finset.mem_singleton]⟩
      have hcost : ∀ f : P.Req → List P.Req → B.Mem,
          (tableCost B m (combineTable B m f) (r :: rs) : ℝ≥0∞) =
            (P.stepCost (B.project m) r (B.project (f r [])) : ℝ≥0∞) +
              (tableCost B (f r []) (f r) rs : ℝ≥0∞) := fun f => by
        simp only [tableCost, combineTable, Nat.cast_add]
      simp_rw [hcost]
      rw [tsum_prodPMFList_eval (fun _ => m) (Finset.nodup_toList _) _ hr
        (fun sub => (P.stepCost (B.project m) r (B.project (sub [])) : ℝ≥0∞) +
          (tableCost B (sub []) sub rs : ℝ≥0∞))]
      rw [Cslib.Probability.PMF.tsum_bind_mul, BehavioralStrategy.expectedCostFrom_cons]
      refine tsum_congr fun m' => ?_
      congr 1
      have hsub_eq : ∀ sub,
          sampleTree B k m' tailS sub *
            ((P.stepCost (B.project m) r (B.project (sub [])) : ℝ≥0∞) +
              (tableCost B (sub []) sub rs : ℝ≥0∞)) =
          sampleTree B k m' tailS sub *
            ((P.stepCost (B.project m) r (B.project m') : ℝ≥0∞) +
              (tableCost B m' sub rs : ℝ≥0∞)) := fun sub => by
        by_cases hs : sub ∈ (sampleTree B k m' tailS).support
        · rw [(sampleTree_support_valid B k m' tailS sub hs).1]
        · rw [(PMF.apply_eq_zero_iff _ sub).mpr hs, zero_mul, zero_mul]
      change ∑' sub, sampleTree B k m' tailS sub *
          ((P.stepCost (B.project m) r (B.project (sub [])) : ℝ≥0∞) +
            (tableCost B (sub []) sub rs : ℝ≥0∞)) = _
      simp_rw [hsub_eq, mul_add]
      rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
        sampleTree_expected_cost B k m' tailS rs hrs (Nat.le_of_succ_le_succ hlen)]

/-- **Finite-horizon Kuhn realization** (without any finiteness assumption on `B.Mem`): for any
behavioural strategy `B`, admissible initial state `s₀`, and finite set `S` of request sequences,
there exists a mixed strategy `μ : RandStrategy P` with identical expected cost on every sequence
in `S`. -/
theorem exists_randStrategy_expectedCost_eq {P : Problem} (B : BehavioralStrategy P)
    {s₀ : P.State} (hs₀ : P.ValidInit s₀) (S : Finset (List P.Req)) :
    ∃ μ : RandStrategy P, ∀ reqs ∈ S,
      RandStrategy.expectedCost μ s₀ reqs = B.expectedCost s₀ reqs := by
  classical
  let k := S.sup List.length
  let ν := sampleTree B k (B.init s₀) S
  refine ⟨ν.map (detOfTable B s₀), fun reqs hreqs => ?_⟩
  rw [RandStrategy.expectedCost_map, BehavioralStrategy.expectedCost]
  have hlen : reqs.length ≤ k := Finset.le_sup (f := List.length) hreqs
  have hcongr : ∀ tbl,
      ν tbl * ((detOfTable B s₀ tbl).cost s₀ reqs : ℝ≥0∞) =
        ν tbl * (tableCost B (B.init s₀) tbl reqs : ℝ≥0∞) := fun tbl => by
    by_cases htbl : tbl ∈ ν.support
    · have hv := (sampleTree_support_valid B k (B.init s₀) S tbl htbl).2 reqs hreqs hlen
      rw [(detOfTable B s₀ tbl).cost_eq_costFrom hs₀]
      simpa only [detOfTable, List.nil_append] using
        congrArg (fun n : ℕ => ν tbl * (n : ℝ≥0∞))
          (detOfTable_costFrom_eq B s₀ tbl [] (B.init s₀) reqs hv)
    · rw [(PMF.apply_eq_zero_iff ν tbl).mpr htbl, zero_mul, zero_mul]
  simp_rw [hcongr]
  exact sampleTree_expected_cost B k (B.init s₀) S reqs hreqs hlen

end Kuhn

section Yao

/-! ### Behavioural Yao principle and additive-slack Yao compilers -/

/-- **Finite-support behavioural Yao principle**: if every deterministic strategy has `ν`-mean
cost at least `(1 / c)` times the finite `ν`-mean of `g`, then every behavioural strategy `B`
incurs `g i ≤ c * B.expectedCost s₀ (f i)` on some supported index `i ∈ ν.support`. -/
theorem exists_le_mul_expectedCost_behavioral {P : Problem} {ι : Type} [Fintype ι]
    (ν : PMF ι) {s₀ : P.State} (hs₀ : P.ValidInit s₀) (f : ι → List P.Req)
    (g : ι → ℝ≥0∞) (c : ℝ≥0∞) (hg : ∑ i, ν i * g i ≠ ⊤)
    (hdet : ∀ A : DetStrategy P,
      ∑ i, ν i * g i ≤ c * ∑ i, ν i * (A.cost s₀ (f i) : ℝ≥0∞))
    (B : BehavioralStrategy P) :
    ∃ i ∈ ν.support, g i ≤ c * B.expectedCost s₀ (f i) := by
  classical
  obtain ⟨μ, hμ⟩ := exists_randStrategy_expectedCost_eq B hs₀ (Finset.univ.image f)
  have hg' : ∑' i, ν i * g i ≠ ⊤ := by rwa [tsum_fintype]
  have hdet' : ∀ A : DetStrategy P,
      ∑' i, ν i * g i ≤ c * ∑' i, ν i * (A.cost s₀ (f i) : ℝ≥0∞) := fun A => by
    simpa only [tsum_fintype] using hdet A
  obtain ⟨i, hi, hle⟩ := RandStrategy.exists_le_mul_expectedCost ν s₀ f g c hg' hdet' μ
  exact ⟨i, hi, hμ (f i) (Finset.mem_image_of_mem f (Finset.mem_univ i)) ▸ hle⟩

/-- Core single-distribution Yao contradiction with finite additive slack `b ≠ ⊤`: given `N`
satisfying `q * b < N * (p - c * q)` and a finite-support input distribution with mean offline
cost `≥ N` and deterministic lower bound `p * E[OPT] ≤ q * E[A]`, no mixed strategy `μ` can
satisfy `E_μ[cost on reqs i] ≤ c * scheduleCost i + b` pointwise on all `i`. -/
private theorem not_forall_expectedCost_le_of_yao {P : Problem} {s₀ : P.State}
    {p q : ℕ} {c b : ℝ≥0∞} (hcq_lt : c * (q : ℝ≥0∞) < (p : ℝ≥0∞))
    {ι : Type} [Fintype ι] (ν : PMF ι) (reqs : ι → List P.Req) (states : ι → List P.State)
    {N : ℕ} (hN_gap : (q : ℝ≥0∞) * b < (N : ℝ≥0∞) * ((p : ℝ≥0∞) - c * (q : ℝ≥0∞)))
    (hN : (N : ℝ≥0∞) ≤ ∑ i, ν i * (P.scheduleCost s₀ (reqs i) (states i) : ℝ≥0∞))
    (hdet : ∀ A : DetStrategy P,
      (p : ℝ≥0∞) * ∑ i, ν i * (P.scheduleCost s₀ (reqs i) (states i) : ℝ≥0∞) ≤
        (q : ℝ≥0∞) * ∑ i, ν i * (A.cost s₀ (reqs i) : ℝ≥0∞))
    (μ : RandStrategy P)
    (hle : ∀ i, RandStrategy.expectedCost μ s₀ (reqs i) ≤
      c * (P.scheduleCost s₀ (reqs i) (states i) : ℝ≥0∞) + b) : False := by
  set opt : ℝ≥0∞ := ∑ i, ν i * (P.scheduleCost s₀ (reqs i) (states i) : ℝ≥0∞)
  have hopttop : opt ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top ν i) (ENNReal.natCast_ne_top _)
  obtain ⟨A, -, hA⟩ := Cslib.Probability.PMF.exists_mem_support_tsum_mul_le_tsum_mul μ ν
    fun A i => (A.cost s₀ (reqs i) : ℝ≥0∞)
  have hmean := hA.trans (Cslib.Probability.PMF.tsum_mul_mono_support ν fun i _ => hle i)
  rw [Cslib.Probability.PMF.tsum_mul_affine, tsum_fintype, tsum_fintype] at hmean
  have hcomb : (p : ℝ≥0∞) * opt ≤ c * (q : ℝ≥0∞) * opt + (q : ℝ≥0∞) * b := by
    refine ((hdet A).trans (mul_le_mul_of_nonneg_left hmean zero_le)).trans_eq ?_
    ring
  have hsplit : (p : ℝ≥0∞) * opt = c * (q : ℝ≥0∞) * opt + ((p : ℝ≥0∞) - c * (q : ℝ≥0∞)) * opt := by
    rw [← add_mul, add_tsub_cancel_of_le hcq_lt.le]
  have hstrict : (q : ℝ≥0∞) * b < ((p : ℝ≥0∞) - c * (q : ℝ≥0∞)) * opt :=
    hN_gap.trans_le (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hN zero_le)
  have hcqopt_top : c * (q : ℝ≥0∞) * opt ≠ ⊤ :=
    ENNReal.mul_ne_top (ne_top_of_lt (hcq_lt.trans_le le_top)) hopttop
  have hlt : c * (q : ℝ≥0∞) * opt + (q : ℝ≥0∞) * b < (p : ℝ≥0∞) * opt := by
    rw [hsplit]
    exact ENNReal.add_lt_add_left hcqopt_top hstrict
  exact hlt.not_ge hcomb

/-- Choose a natural threshold `N` beating the finite additive slack `q * b` against the ratio
gap `p - c * q > 0`. -/
private theorem exists_slack_threshold {p q : ℕ} (hq : 0 < q) {c b : ℝ≥0∞}
    (hc : c < (p : ℝ≥0∞) / (q : ℝ≥0∞)) (hb : b ≠ ⊤) :
    ∃ N : ℕ, c * (q : ℝ≥0∞) < (p : ℝ≥0∞) ∧
      (q : ℝ≥0∞) * b < (N : ℝ≥0∞) * ((p : ℝ≥0∞) - c * (q : ℝ≥0∞)) := by
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hqtop : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  have hcq_lt : c * (q : ℝ≥0∞) < (p : ℝ≥0∞) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hq0) (Or.inl hqtop)).mp hc
  set δ : ℝ≥0∞ := (p : ℝ≥0∞) - c * (q : ℝ≥0∞)
  have hδ0 : δ ≠ 0 := tsub_pos_of_lt hcq_lt |>.ne'
  have hδtop : δ ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top p) tsub_le_self
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top (ENNReal.mul_ne_top hqtop hb) hδ0)
  exact ⟨N, hcq_lt, (ENNReal.div_lt_iff (Or.inl hδ0) (Or.inl hδtop)).mp hN⟩

/-- **Additive-slack Yao lower-bound compiler (mixed strategies, all `b ≠ ⊤`)**: if for every
target offline expectation `N` there is a finite-support distribution over valid schedules with
mean offline cost at least `N` on which every deterministic strategy incurs at least `(p / q)`
times the mean offline cost, then no mixed strategy `μ : RandStrategy P` is `(c, b)`-competitive
from `s₀` for any `c < p / q` and any finite `b ≠ ⊤`. -/
theorem not_isCompetitiveFrom_rand_of_yao {P : Problem} {s₀ : P.State}
    {p q : ℕ} (hq : 0 < q)
    (hadv : ∀ N : ℕ, ∃ (ι : Type) (_ : Fintype ι) (ν : PMF ι)
      (reqs : ι → List P.Req) (states : ι → List P.State),
      (∀ i, P.ValidSchedule s₀ (reqs i) (states i)) ∧
      (N : ℝ≥0∞) ≤ ∑ i, ν i * (P.scheduleCost s₀ (reqs i) (states i) : ℝ≥0∞) ∧
      ∀ A : DetStrategy P,
        (p : ℝ≥0∞) * ∑ i, ν i * (P.scheduleCost s₀ (reqs i) (states i) : ℝ≥0∞) ≤
          (q : ℝ≥0∞) * ∑ i, ν i * (A.cost s₀ (reqs i) : ℝ≥0∞))
    (μ : RandStrategy P) {c b : ℝ≥0∞} (hc : c < (p : ℝ≥0∞) / (q : ℝ≥0∞)) (hb : b ≠ ⊤) :
    ¬ RandStrategy.IsCompetitiveFrom μ s₀ c b := by
  intro hcomp
  obtain ⟨N, hcq_lt, hN_gap⟩ := exists_slack_threshold hq hc hb
  obtain ⟨ι, _, ν, reqs, states, hvalid, hN, hdet⟩ := hadv N
  exact not_forall_expectedCost_le_of_yao hcq_lt ν reqs states hN_gap hN hdet μ
    fun i => hcomp (reqs i) (states i) (hvalid i)

/-- **Additive-slack Yao lower-bound compiler (behavioural strategies, all `b ≠ ⊤`)**: under the
same family of finite-support Yao input distributions, no behavioural strategy
`B : BehavioralStrategy P` is `(c, b)`-competitive from an admissible `s₀` for any `c < p / q` and
any finite `b ≠ ⊤`. -/
theorem not_isCompetitiveFrom_behavioral_of_yao {P : Problem} {s₀ : P.State}
    (hs₀ : P.ValidInit s₀) {p q : ℕ} (hq : 0 < q)
    (hadv : ∀ N : ℕ, ∃ (ι : Type) (_ : Fintype ι) (ν : PMF ι)
      (reqs : ι → List P.Req) (states : ι → List P.State),
      (∀ i, P.ValidSchedule s₀ (reqs i) (states i)) ∧
      (N : ℝ≥0∞) ≤ ∑ i, ν i * (P.scheduleCost s₀ (reqs i) (states i) : ℝ≥0∞) ∧
      ∀ A : DetStrategy P,
        (p : ℝ≥0∞) * ∑ i, ν i * (P.scheduleCost s₀ (reqs i) (states i) : ℝ≥0∞) ≤
          (q : ℝ≥0∞) * ∑ i, ν i * (A.cost s₀ (reqs i) : ℝ≥0∞))
    (B : BehavioralStrategy P) {c b : ℝ≥0∞} (hc : c < (p : ℝ≥0∞) / (q : ℝ≥0∞)) (hb : b ≠ ⊤) :
    ¬ B.IsCompetitiveFrom s₀ c b := by
  classical
  intro hcomp
  obtain ⟨N, hcq_lt, hN_gap⟩ := exists_slack_threshold hq hc hb
  obtain ⟨ι, _, ν, reqs, states, hvalid, hN, hdet⟩ := hadv N
  obtain ⟨μ, hμ⟩ := exists_randStrategy_expectedCost_eq B hs₀ (Finset.univ.image reqs)
  exact not_forall_expectedCost_le_of_yao hcq_lt ν reqs states hN_gap hN hdet μ fun i =>
    (hμ (reqs i) (Finset.mem_image_of_mem reqs (Finset.mem_univ i))).trans_le
      (hcomp (reqs i) (states i) (hvalid i))

end Yao

end Cslib.DataStructure.Online
