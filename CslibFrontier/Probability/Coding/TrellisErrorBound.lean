/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Concatenation
public import CslibFrontier.Foundations.Data.Code.LinearStateMachine
public import CslibFrontier.Probability.Coding.Bhattacharyya

/-!
# Error probability of maximum-likelihood decoding of a convolutional code

A linear state machine generates a path from a stream of tags, and the labels of the path are sent
over a memoryless channel. The decoder returns a likeliest path. This file bounds the probability
that the decoded path is off the sent one at a given time. The bound does not grow with the length
of the transmission.

If the decoded path is off at time `i`, its difference from the sent path contains a fundamental
cycle around `i`: a path from the zero state to itself that starts with a nonzero tag and has no
zero state strictly in between.
A likeliest path is at least as likely with this detour as without it, so the detour alone already
makes the sent path no less likely. The Bhattacharyya bound limits the probability of that for each
detour, and a cycle of length `h` has at most `h` places around `i`.

The source sends a cycle at the zero state over the `q`-ary symmetric channel and first reduces to
the zero word by symmetry of the channel. Here the channel is any memoryless channel with finitely
many outputs, `γ` bounds the Bhattacharyya coefficients of distinct inputs, and the sent path is
arbitrary: it may start in any state, and the decoder knows its first and last state. The labels lie
in any finite ring, and the machine need not be lossless.

## Main definitions

* `Cslib.Code.LinearStateMachine.IsFundamental`: the fundamental cycles.
* `Cslib.Code.LinearStateMachine.cycleSum`: the coefficients of the length–weight enumerator in the
  length, with a number substituted for the weight variable.

## Main results

* `Cslib.Code.LinearStateMachine.off_path_le`: the probability of being off the sent path at a given
  time is at most the sum of the length–weight enumerator over the fundamental cycles, each weighted
  by its length. The sum may be infinite. If the enumerator converges, the source writes it as the
  derivative in the length at `(1, γ)`.
* `Cslib.Code.LinearStateMachine.tsum_cycleSum_le`: an upper bound on that sum from two
  functions on the states, with one inequality for each at every nonzero state. The source
  inverts a matrix instead.

`CslibFrontier.Probability.Coding.TrellisErrorBoundSevenFive` applies both to a four-state code.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §§14.7.1–14.7.2, pp. 486–494][Roth2006]
-/

public section

namespace Cslib.Code.LinearStateMachine

open Matrix Finset Cslib.Probability MeasureTheory
open scoped ENNReal

variable {F : Type*} {k n m : ℕ} (G : LinearStateMachine F k n m)

/-! ### Differences of paths -/

/-- The tags `c`, sent from time `a` on, with zero tags before and after. -/
@[expose] def burst [Zero F] {h : ℕ} (a : ℕ) (c : Fin h → Fin k → F) (t : ℕ) : Fin k → F :=
  if ht : a ≤ t ∧ t < a + h then c ⟨t - a, by omega⟩ else 0

section

variable [Semiring F]

private theorem state_zero (t : ℕ) : G.state 0 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [state, nextState, ih]

private theorem state_zero_of_zero {v : ℕ → Fin k → F} {a b : ℕ} (hab : a ≤ b)
    (h0 : G.state 0 v a = 0) (hv : ∀ t, a ≤ t → t < b → v t = 0) : G.state 0 v b = 0 :=
  (G.state_congr_of_le hab (h0.trans (G.state_zero a).symm) hv).trans (G.state_zero b)

private theorem burst_eq_zero {h a t : ℕ} (c : Fin h → Fin k → F) (ht : ¬ (a ≤ t ∧ t < a + h)) :
    burst a c t = 0 := by
  simp only [burst]
  exact dite_eq_right ht

private theorem state_burst_of_le {h a t : ℕ} (c : Fin h → Fin k → F) (ht : t ≤ a) :
    G.state 0 (burst a c) t = 0 :=
  G.state_zero_of_zero (Nat.zero_le t) rfl fun _ _ hq => burst_eq_zero c (by omega)

private theorem state_burst {h : ℕ} (a : ℕ) (c : Fin h → Fin k → F) (t : ℕ) :
    G.state 0 (burst a c) (a + t) = G.state 0 (burst 0 c) t := by
  rw [← G.state_shift, G.state_burst_of_le c le_rfl]
  congr 1
  funext j
  simp [burst]

private theorem output_burst {h : ℕ} (a : ℕ) (c : Fin h → Fin k → F) (t : ℕ) :
    G.output 0 (burst a c) (a + t) = G.output 0 (burst 0 c) t := by
  rw [output, output, state_burst]
  congr 1
  simp [burst]

/-- A burst that returns to zero at its end stays there. -/
private theorem state_burst_of_end_le {h a t : ℕ} {c : Fin h → Fin k → F}
    (hz : G.state 0 (burst 0 c) h = 0) (ht : a + h ≤ t) : G.state 0 (burst a c) t = 0 :=
  G.state_zero_of_zero ht ((G.state_burst a c h).trans hz) fun _ hq _ => burst_eq_zero c (by omega)

/-- A burst that returns to zero at its end has zero labels outside its window. -/
private theorem output_burst_eq_zero {h a t : ℕ} {c : Fin h → Fin k → F}
    (hz : G.state 0 (burst 0 c) h = 0) (ht : ¬ (a ≤ t ∧ t < a + h)) :
    G.output 0 (burst a c) t = 0 := by
  have hs : G.state 0 (burst a c) t = 0 := by
    rcases le_or_gt t a with h' | h'
    · exact G.state_burst_of_le c h'
    · exact G.state_burst_of_end_le hz (by omega)
  rw [output, hs, burst_eq_zero c ht]
  simp [label]

/-! ### Fundamental cycles -/

/-- The path with tags `c` from state `s` ends at zero and has no zero state strictly in between. -/
@[expose] def IsFirstReturn (s : Fin m → F) {h : ℕ} (c : Fin h → Fin k → F) : Prop :=
  (∀ t, 0 < t → t < h → G.state s (burst 0 c) t ≠ 0) ∧ G.state s (burst 0 c) h = 0

/-- The path with tags `c` from the zero state starts with a nonzero tag, ends at zero, and has no
zero state strictly in between: a fundamental cycle of [Roth2006], §14.7.1. A nonzero tag that `B`
sends to zero is a cycle of length one, which never leaves the zero state. -/
@[expose] def IsFundamental {h : ℕ} (c : Fin h → Fin k → F) : Prop :=
  burst 0 c 0 ≠ 0 ∧ G.IsFirstReturn 0 c

-- A nonzero tag that `B` sends to zero counts as a cycle, although the state never leaves zero.
private example : (⟨0, 0, 0, 0⟩ : LinearStateMachine (ZMod 2) 1 1 1).IsFundamental
    (fun _ : Fin 1 => (1 : Fin 1 → ZMod 2)) :=
  ⟨by decide, fun t h₀ h => by omega, by simp [state, nextState]⟩

variable [DecidableEq F]

/-- The Hamming weight of the word generated along `c` from state `s`. -/
@[expose] def pathWeight (s : Fin m → F) {h : ℕ} (c : Fin h → Fin k → F) : ℕ :=
  ∑ t ∈ range h, hammingNorm (G.output s (burst 0 c) t)

open scoped Classical in
/-- The fundamental cycles of length `h`, each counted with weight `γ` to the power of its Hamming
weight: the coefficient of `x ^ h` in the length–weight enumerator `W(x, γ)` of [Roth2006],
§14.7.1. -/
@[expose] noncomputable def cycleSum [Fintype F] (γ : ℝ≥0∞) (h : ℕ) : ℝ≥0∞ :=
  ∑ c : Fin h → Fin k → F with G.IsFundamental c, γ ^ G.pathWeight 0 c

private theorem sum_burst {h : ℕ} {a N : ℕ} (c : Fin h → Fin k → F) (hN : a + h ≤ N)
    (hc : G.IsFundamental c) :
    ∑ t ∈ range N, hammingNorm (G.output 0 (burst a c) t) = G.pathWeight 0 c := by
  rw [← sum_subset (s₁ := Ico a (a + h)) (fun t ht => mem_range.mpr (by grind))
      fun t _ ht => by rw [G.output_burst_eq_zero hc.2.2 (mem_Ico.not.mp ht), hammingNorm_zero],
    sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simp only [output_burst, pathWeight]

omit [DecidableEq F] in
/-- A path `e` from zero to zero that is not at rest at time `i` contains a fundamental cycle
around that time. -/
private theorem exists_cycle {e : ℕ → Fin k → F} {i N : ℕ} (hi : i < N)
    (hend : G.state 0 e N = 0) (hne : (G.state 0 e i, e i) ≠ (0, 0)) :
    ∃ a h, ∃ c : Fin h → Fin k → F, a ≤ i ∧ i < a + h ∧ a + h ≤ N ∧ G.IsFundamental c ∧
      (∀ t, G.output 0 (burst a c) t = if a ≤ t ∧ t < a + h then G.output 0 e t else 0) ∧
      G.state 0 (burst a c) N = 0 := by
  classical
  let a := Nat.findGreatest (fun t => G.state 0 e t = 0) i
  have ha : G.state 0 e a = 0 := Nat.findGreatest_spec (P := fun t => G.state 0 e t = 0)
    (Nat.zero_le i) rfl
  have hai : a ≤ i := Nat.findGreatest_le i
  have hleft (t : ℕ) (h₁ : a < t) (h₂ : t ≤ i) : G.state 0 e t ≠ 0 :=
    Nat.findGreatest_is_greatest h₁ h₂
  have hex : ∃ b, i < b ∧ G.state 0 e b = 0 := ⟨N, hi, hend⟩
  obtain ⟨hib, hb⟩ := Nat.find_spec hex
  have hbN : Nat.find hex ≤ N := Nat.find_min' hex ⟨hi, hend⟩
  have hright (t : ℕ) (h₁ : i < t) (h₂ : t < Nat.find hex) : G.state 0 e t ≠ 0 :=
    fun h => Nat.find_min hex h₂ ⟨h₁, h⟩
  generalize Nat.find hex = b at hib hb hbN hright
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le (hai.trans hib.le)
  let c : Fin h → Fin k → F := fun j => e (a + j)
  have hc {t : ℕ} (h₁ : a ≤ t) (h₂ : t < a + h) : burst a c t = e t := by
    simp only [burst, c, h₁, h₂, and_self, dite_true, Nat.add_sub_cancel' h₁]
  have hs (t : ℕ) (ht : t ≤ h) : G.state 0 (burst a c) (a + t) = G.state 0 e (a + t) :=
    G.state_congr_of_le (Nat.le_add_right a t) ((G.state_burst_of_le c le_rfl).trans ha.symm)
      fun q h₁ _ => hc h₁ (by omega)
  have hs' (t : ℕ) (ht : t ≤ h) : G.state 0 (burst 0 c) t = G.state 0 e (a + t) :=
    (G.state_burst a c t).symm.trans (hs t ht)
  have hz := (hs' h le_rfl).trans hb
  refine ⟨a, h, c, hai, hib, hbN, ⟨?_, fun t h₁ h₂ => ?_, hz⟩, fun t => ?_,
    G.state_burst_of_end_le hz hbN⟩
  · have h0 : burst 0 c 0 = e a := by simp [burst, c, show 0 < h by omega]
    rw [h0]
    intro h0
    rcases hai.eq_or_lt with h | h
    · rw [← h] at hne
      exact hne (by rw [ha, h0])
    · exact hleft (a + 1) (Nat.lt_succ_self a) h (by rw [state, ha, h0]; simp [nextState])
  · rw [hs' t h₂.le]
    rcases le_or_gt (a + t) i with h | h
    · exact hleft _ (by omega) h
    · exact hright _ h (by omega)
  · split_ifs with ht
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le ht.1
      rw [output, output, hs q (by omega), hc ht.1 ht.2]
    · exact G.output_burst_eq_zero hz ht

end

/-! ### The decoder -/

section Decoder

variable [Ring F] [DecidableEq F]

omit [DecidableEq F] in
private theorem output_add_right (s : Fin m → F) (u ψ : ℕ → Fin k → F) (t : ℕ) :
    G.output s (u + ψ) t = G.output s u t + G.output 0 ψ t := by
  simpa only [add_zero] using G.output_add s 0 u ψ t

/-- The word generated in the first `N` steps. -/
local notation "word[" G ", " s ", " u ", " N "]" =>
  concat id (fun t : Fin N => LinearStateMachine.output G s u t)

variable {Y : Type*} [Finite Y] (W : F → PMF Y) (s : Fin m → F) (u : ℕ → Fin k → F) {N : ℕ}

/-- The received word makes the sent path with the detour `c` at time `a` at least as likely as
the sent path. -/
private def Prefers {h : ℕ} (a : ℕ) (c : Fin h → Fin k → F) : Set (Fin N × Fin n → Y) :=
  {y | PMF.pi (W ∘ word[G, s, u, N]) y ≤ PMF.pi (W ∘ word[G, s, u + burst a c, N]) y}

private theorem prefers_le {γ : ℝ≥0∞}
    (hγ : ∀ x x', x ≠ x' → ENNReal.ofReal (PMF.bhattacharyya (W x) (W x')) ≤ γ)
    {h a : ℕ} (c : Fin h → Fin k → F) (hN : a + h ≤ N) (hc : G.IsFundamental c) :
    (PMF.pi (W ∘ word[G, s, u, N])).toOuterMeasure (G.Prefers W s u a c) ≤
      γ ^ G.pathWeight 0 c := by
  have hb := memoryless_likelihood_le_bhattacharyya W (word[G, s, u, N])
    (word[G, s, u + burst a c, N])
  have hcard : (univ.filter fun p =>
      word[G, s, u, N] p ≠ word[G, s, u + burst a c, N] p).card = G.pathWeight 0 c := by
    refine (hammingDist_concat id _ _).trans ?_
    rw [← G.sum_burst c hN hc, sum_range]
    refine sum_congr rfl fun t _ => ?_
    rw [id, id, output_add_right, hammingDist_eq_hammingNorm, neg_add_cancel_left]
  rw [← hcard, ← prod_const]
  refine (ENNReal.le_ofReal_iff_toReal_le ?_ ?_).mpr hb |>.trans ?_
  · refine ne_top_of_le_ne_top ENNReal.one_ne_top ((OuterMeasure.mono _ (Set.subset_univ _)).trans
      ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)).le)
  · exact prod_nonneg fun _ _ => PMF.bhattacharyya_nonneg _ _
  · rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => PMF.bhattacharyya_nonneg _ _]
    exact prod_le_prod fun p hp => hγ _ _ (mem_filter.mp hp).2

omit [DecidableEq F] in
/-- If the received word `y` is possible and `v` is a likeliest path for it, the sent path is no
likelier than its variant with one detour of `v`. -/
private theorem prefers_of_max {v ψ : ℕ → Fin k → F} {S : ℕ → Prop} [DecidablePred S]
    (hψ : ∀ t, G.output 0 ψ t = if S t then G.output 0 (v - u) t else 0)
    {y : Fin N × Fin n → Y} (hy : PMF.pi (W ∘ word[G, s, u, N]) y ≠ 0)
    (hu : PMF.pi (W ∘ word[G, s, u, N]) y ≤ PMF.pi (W ∘ word[G, s, v, N]) y)
    (hv : PMF.pi (W ∘ word[G, s, v - ψ, N]) y ≤ PMF.pi (W ∘ word[G, s, v, N]) y) :
    PMF.pi (W ∘ word[G, s, u, N]) y ≤ PMF.pi (W ∘ word[G, s, u + ψ, N]) y := by
  have ho (t : ℕ) : G.output s v t = G.output s u t + G.output 0 (v - u) t := by
    rw [← sub_self s, output_sub, add_sub_cancel]
  have h₁ (t : ℕ) : G.output s (u + ψ) t = if S t then G.output s v t else G.output s u t := by
    rw [output_add_right, hψ, ho]
    split_ifs <;> simp
  have h₂ (t : ℕ) : G.output s (v - ψ) t = if S t then G.output s u t else G.output s v t := by
    have := G.output_sub s 0 v ψ t
    rw [sub_zero] at this
    rw [this, hψ, ho]
    split_ifs <;> simp
  let f (w : ℕ → Fin k → F) (p : Fin N × Fin n) : ℝ≥0∞ := W (word[G, s, w, N] p) (y p)
  have hf (w : ℕ → Fin k → F) : PMF.pi (W ∘ word[G, s, w, N]) y = ∏ p, f w p := PMF.pi_apply _ _
  have f₁ (p : Fin N × Fin n) : f (u + ψ) p = if S p.1 then f v p else f u p := by
    simp only [f, concat, id, h₁]
    split_ifs <;> rfl
  have f₂ (p : Fin N × Fin n) : f (v - ψ) p = if S p.1 then f u p else f v p := by
    simp only [f, concat, id, h₂]
    split_ifs <;> rfl
  have hpos : PMF.pi (W ∘ word[G, s, v, N]) y ≠ 0 := fun h =>
    hy (nonpos_iff_eq_zero.mp (h ▸ hu))
  simp only [hf, f₁, f₂, prod_ite] at hv hpos ⊢
  rw [← prod_filter_mul_prod_filter_not univ fun p : Fin N × Fin n => S p.1] at hv hpos ⊢
  exact mul_le_mul_left ((ENNReal.mul_le_mul_iff_left (right_ne_zero_of_mul hpos)
    (ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top _ _)).mp hv) _

/-- **Off the sent path.** The tags `u` are sent from state `s` for `N` steps over a memoryless
channel on which distinct inputs have Bhattacharyya coefficient at most `γ`. A decoder `d` returns a
likeliest path among those with the same end. At any one time, the probability that its state or tag
is wrong is at most the sum over all fundamental cycles of their length times `γ` to the power of
their weight, [Roth2006], §14.7.2, (14.39)–(14.43). The tag alone is wrong at most as often. -/
theorem off_path_le [Fintype F] {γ : ℝ≥0∞}
    (hγ : ∀ x x', x ≠ x' → ENNReal.ofReal (PMF.bhattacharyya (W x) (W x')) ≤ γ)
    (d : (Fin N × Fin n → Y) → ℕ → Fin k → F)
    (hend : ∀ y, G.state s (d y) N = G.state s u N)
    (hd : ∀ y v, G.state s v N = G.state s u N →
      PMF.pi (W ∘ concat id fun t : Fin N => G.output s v t) y ≤
        PMF.pi (W ∘ concat id fun t : Fin N => G.output s (d y) t) y) {i : ℕ} (hi : i < N) :
    (PMF.pi (W ∘ concat id fun t : Fin N => G.output s u t)).toOuterMeasure
        {y | (G.state s (d y) i, d y i) ≠ (G.state s u i, u i)} ≤
      ∑' h, h * G.cycleSum γ h := by
  classical
  let E (h j : ℕ) (c : Fin h → Fin k → F) : Set (Fin N × Fin n → Y) :=
    if j ≤ i ∧ i - j + h ≤ N then G.Prefers W s u (i - j) c else ∅
  have sub : {y | (G.state s (d y) i, d y i) ≠ (G.state s u i, u i)} ∩
      (PMF.pi (W ∘ word[G, s, u, N])).support ⊆
      ⋃ h ∈ range (N + 1), ⋃ j ∈ range h, ⋃ c ∈ univ.filter (G.IsFundamental (h := h)),
        E h j c := by
    rintro y ⟨hy, hsupp⟩
    have hst (t : ℕ) : G.state s (d y) t = G.state s u t + G.state 0 (d y - u) t := by
      rw [← sub_self s, state_sub, add_sub_cancel]
    obtain ⟨a, h, c, hai, hib, hbN, hc, ho, hz⟩ := G.exists_cycle (e := d y - u) hi
      (by simpa [hend y] using hst N) (by
        intro h0
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj h0
        exact hy (Prod.ext (by rw [hst, h₁, add_zero]) (sub_eq_zero.mp h₂)))
    have hv : G.state s (d y - burst a c) N = G.state s u N := by
      simpa only [sub_zero, hz, hend y] using G.state_sub s 0 (d y) (burst a c) N
    simp only [Set.mem_iUnion]
    refine ⟨h, mem_range.mpr (by omega), i - a, mem_range.mpr (by omega), c,
      mem_filter.mpr ⟨mem_univ _, hc⟩, ?_⟩
    simp only [E, Nat.sub_sub_self hai, show i - a ≤ i ∧ a + h ≤ N from ⟨Nat.sub_le _ _, hbN⟩,
      and_self, ite_true]
    exact G.prefers_of_max W s u ho hsupp (hd y u rfl) (hd y _ hv)
  refine ((PMF.pi _).toOuterMeasure_mono sub).trans ?_
  calc
    _ ≤ ∑ h ∈ range (N + 1), ∑ j ∈ range h, ∑ c ∈ univ.filter (G.IsFundamental (h := h)),
        (PMF.pi (W ∘ word[G, s, u, N])).toOuterMeasure (E h j c) :=
      (measure_biUnion_finset_le _ _).trans (sum_le_sum fun h _ =>
        (measure_biUnion_finset_le _ _).trans (sum_le_sum fun j _ =>
          measure_biUnion_finset_le _ _))
    _ ≤ ∑ h ∈ range (N + 1), ∑ j ∈ range h, G.cycleSum γ h := by
      refine sum_le_sum fun h _ => sum_le_sum fun j _ => ?_
      rw [cycleSum]
      refine sum_le_sum fun c hc => ?_
      simp only [E]
      split_ifs with hj
      · exact G.prefers_le W s u hγ c hj.2 (mem_filter.mp hc).2
      · simp
    _ = ∑ h ∈ range (N + 1), h * G.cycleSum γ h := by simp
    _ ≤ _ := sum_le_tsum _

/-- A decoder as in `off_path_le` exists. -/
private example [Finite F] : ∃ d : (Fin N × Fin n → Y) → ℕ → Fin k → F,
    (∀ y, G.state s (d y) N = G.state s u N) ∧
      ∀ y v, G.state s v N = G.state s u N →
        PMF.pi (W ∘ word[G, s, v, N]) y ≤ PMF.pi (W ∘ word[G, s, d y, N]) y := by
  have h (y : Fin N × Fin n → Y) : ∃ v, G.state s v N = G.state s u N ∧
      ∀ w, G.state s w N = G.state s u N →
        PMF.pi (W ∘ word[G, s, w, N]) y ≤ PMF.pi (W ∘ word[G, s, v, N]) y := by
    obtain ⟨_, ⟨v, hv, rfl⟩, hmax⟩ := Set.exists_max_image
      ((fun v => word[G, s, v, N]) '' {v | G.state s v N = G.state s u N})
      (fun w => PMF.pi (W ∘ w) y)
      (Set.toFinite _) ⟨_, u, rfl, rfl⟩
    exact ⟨v, hv, fun w hw => hmax _ ⟨w, hw, rfl⟩⟩
  choose d hd using h
  exact ⟨d, fun y => (hd y).1, fun y => (hd y).2⟩

end Decoder

/-! ### Summing over the fundamental cycles -/

section

variable [Semiring F] (s : Fin m → F)

private theorem burst_cons_zero {h : ℕ} (a : Fin k → F) (c : Fin h → Fin k → F) :
    burst 0 (Fin.cons a c : Fin (h + 1) → Fin k → F) 0 = a := by simp [burst]

private theorem burst_cons_succ {h : ℕ} (a : Fin k → F) (c : Fin h → Fin k → F) (t : ℕ) :
    burst 0 (Fin.cons a c : Fin (h + 1) → Fin k → F) (t + 1) = burst 0 c t := by
  simp only [burst, Nat.zero_le, true_and, zero_add, Nat.sub_zero, Nat.add_lt_add_iff_right]
  split_ifs with ht
  · exact Fin.cons_succ (α := fun _ => Fin k → F) a c ⟨t, ht⟩
  · rfl

private theorem state_cons {h : ℕ} (a : Fin k → F) (c : Fin h → Fin k → F) (t : ℕ) :
    G.state s (burst 0 (Fin.cons a c : Fin (h + 1) → Fin k → F)) (t + 1) =
      G.state (G.nextState s a) (burst 0 c) t := by
  rw [state_succ', burst_cons_zero]
  simp only [burst_cons_succ]

variable [DecidableEq F]

/-- The number `γ` to the power of the Hamming weight of the label on the edge with tag `a` out of
state `s`. -/
@[expose] noncomputable def edgeWeight (γ : ℝ≥0∞) (s : Fin m → F) (a : Fin k → F) : ℝ≥0∞ :=
  γ ^ hammingNorm (G.label s a)

/-- The path reaches zero for the first time at its end. -/
private def IsFirstVisit (s : Fin m → F) {h : ℕ} (c : Fin h → Fin k → F) : Prop :=
  (∀ t < h, G.state s (burst 0 c) t ≠ 0) ∧ G.state s (burst 0 c) h = 0

open scoped Classical in
/-- Paths of length `h` from `s` that reach zero for the first time at their end. -/
private noncomputable def homeSum [Fintype F] (γ : ℝ≥0∞) (s : Fin m → F) (h : ℕ) : ℝ≥0∞ :=
  ∑ c : Fin h → Fin k → F with G.IsFirstVisit s c, γ ^ G.pathWeight s c

private theorem weight_cons {h : ℕ} (γ : ℝ≥0∞) (a : Fin k → F) (c : Fin h → Fin k → F) :
    γ ^ G.pathWeight s (Fin.cons a c : Fin (h + 1) → Fin k → F) =
      G.edgeWeight γ s a * γ ^ G.pathWeight (G.nextState s a) c := by
  have ht (t : ℕ) : G.output s (burst 0 (Fin.cons a c : Fin (h + 1) → Fin k → F)) (t + 1) =
      G.output (G.nextState s a) (burst 0 c) t := by
    rw [output, state_cons, burst_cons_succ, output]
  rw [pathWeight, sum_range_succ', pow_add, mul_comm]
  simp only [ht]
  rw [output, burst_cons_zero, edgeWeight]
  rfl

open scoped Classical in
/-- The first edge of a path that ends at zero and is not at zero in between. The first tag
satisfies `p`. -/
private theorem sum_first_edge [Fintype F] (γ : ℝ≥0∞) (p : (Fin k → F) → Prop) (h : ℕ) :
    ∑ c : Fin (h + 1) → Fin k → F with p (burst 0 c 0) ∧ G.IsFirstReturn s c,
        γ ^ G.pathWeight s c =
      ∑ a with p a, G.edgeWeight γ s a * G.homeSum γ (G.nextState s a) h := by
  simp only [homeSum, sum_filter, mul_sum]
  rw [← (Fin.consEquiv fun _ : Fin (h + 1) => Fin k → F).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have e (c : Fin h → Fin k → F) :
      G.IsFirstReturn s (Fin.cons a c : Fin (h + 1) → Fin k → F) ↔
        G.IsFirstVisit (G.nextState s a) c := by
    rw [IsFirstReturn, IsFirstVisit, state_cons]
    refine and_congr_left fun _ => ⟨fun H t ht => ?_, fun H t h₀ ht => ?_⟩
    · rw [← state_cons]
      exact H _ (by omega) (by omega)
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₀.ne'
      rw [Nat.succ_eq_add_one, state_cons]
      exact H t (by omega)
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, burst_cons_zero, e, weight_cons]
  by_cases ha : p a <;> simp [ha]

private theorem homeSum_succ [Fintype F] (γ : ℝ≥0∞) {s : Fin m → F} (hs : s ≠ 0) (h : ℕ) :
    G.homeSum γ s (h + 1) =
      ∑ a, G.edgeWeight γ s a * G.homeSum γ (G.nextState s a) h := by
  classical
  have e (c : Fin (h + 1) → Fin k → F) :
      G.IsFirstVisit s c ↔ G.IsFirstReturn s c := by
    refine and_congr_left fun _ => ⟨fun H t _ => H t, fun H t ht => ?_⟩
    rcases Nat.eq_zero_or_pos t with rfl | h₀
    · exact hs
    · exact H t h₀ ht
  have key := G.sum_first_edge s γ (fun _ => True) h
  simp only [true_and, filter_true] at key
  rw [← key, homeSum]
  simp only [e]

private theorem homeSum_zero_right [Fintype F] (γ : ℝ≥0∞) {s : Fin m → F} (hs : s ≠ 0) :
    G.homeSum γ s 0 = 0 := by
  classical
  simp [homeSum, IsFirstVisit, state, hs]

private theorem homeSum_zero_left [Fintype F] (γ : ℝ≥0∞) (h : ℕ) :
    G.homeSum γ 0 h = if h = 0 then 1 else 0 := by
  classical
  split_ifs with hh
  · subst hh
    simp [homeSum, IsFirstVisit, state, pathWeight]
  · refine sum_eq_zero fun c hc => ?_
    exact absurd rfl ((mem_filter.mp hc).2.1 0 (Nat.pos_of_ne_zero hh))

open scoped Classical in
private theorem cycleSum_succ [Fintype F] (γ : ℝ≥0∞) (h : ℕ) :
    G.cycleSum γ (h + 1) =
      ∑ a with a ≠ 0, G.edgeWeight γ 0 a * G.homeSum γ (G.nextState 0 a) h := by
  rw [cycleSum]
  convert G.sum_first_edge 0 γ (· ≠ 0) h
  rfl

/-- **A finite certificate for the enumerator.** The sum over the fundamental cycles, each counted
with its length, is at most a sum over their first edges. `V` bounds the weight of the paths from a
state to zero and `L` the same sum with each path counted once for every edge. It is enough that `V`
is at least one at zero and that each satisfies one inequality at every nonzero state. -/
theorem tsum_cycleSum_le [Fintype F] (γ : ℝ≥0∞) (V L : (Fin m → F) → ℝ≥0∞)
    (hV₀ : 1 ≤ V 0)
    (hV : ∀ s ≠ 0, ∑ a, G.edgeWeight γ s a * V (G.nextState s a) ≤ V s)
    (hL : ∀ s ≠ 0, ∑ a, G.edgeWeight γ s a *
      (V (G.nextState s a) + L (G.nextState s a)) ≤ L s) :
    ∑' h, h * G.cycleSum γ h ≤
      ∑ a : Fin k → F with a ≠ 0,
        G.edgeWeight γ 0 a * (V (G.nextState 0 a) + L (G.nextState 0 a)) := by
  classical
  have zeroV (H : ℕ) : ∑ h ∈ range (H + 1), G.homeSum γ 0 h = 1 := by
    simp [homeSum_zero_left]
  have zeroL (H : ℕ) : ∑ h ∈ range (H + 1), (h : ℝ≥0∞) * G.homeSum γ 0 h = 0 := by
    refine sum_eq_zero fun h _ => ?_
    rw [homeSum_zero_left]
    split_ifs with hh <;> simp [hh]
  have boundV (H : ℕ) (s : Fin m → F) : ∑ h ∈ range H, G.homeSum γ s h ≤ V s := by
    induction H generalizing s with
    | zero => simp
    | succ H ih =>
      by_cases hs : s = 0
      · rw [hs, zeroV]; exact hV₀
      · rw [sum_range_succ', G.homeSum_zero_right γ hs, add_zero]
        simp only [G.homeSum_succ γ hs]
        rw [sum_comm]
        simp only [← mul_sum]
        exact (sum_le_sum fun a _ => mul_le_mul_right (ih _) _).trans (hV s hs)
  have first (H : ℕ) (s : Fin m → F) (A : Finset (Fin k → F)) (f : ℕ → ℝ≥0∞)
      (hf : ∀ h, f (h + 1) = ∑ a ∈ A, G.edgeWeight γ s a * G.homeSum γ (G.nextState s a) h)
      (ih : ∀ s, ∑ h ∈ range (H + 1), (h : ℝ≥0∞) * G.homeSum γ s h ≤ L s) :
      ∑ h ∈ range (H + 1 + 1), (h : ℝ≥0∞) * f h ≤
        ∑ a ∈ A, G.edgeWeight γ s a * (V (G.nextState s a) + L (G.nextState s a)) := by
    rw [sum_range_succ', Nat.cast_zero, zero_mul, add_zero]
    simp only [hf, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun a _ => ?_
    simp only [mul_left_comm _ (G.edgeWeight γ s a), ← mul_sum, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, sum_add_distrib]
    rw [add_comm]
    exact mul_le_mul_right (add_le_add (boundV (H + 1) _) (ih _)) _
  have boundL (H : ℕ) (s : Fin m → F) :
      ∑ h ∈ range (H + 1), (h : ℝ≥0∞) * G.homeSum γ s h ≤ L s := by
    induction H generalizing s with
    | zero => simp
    | succ H ih =>
      by_cases hs : s = 0
      · rw [hs, zeroL]; exact zero_le
      · exact (first H s univ _ (G.homeSum_succ γ hs) ih).trans (hL s hs)
  refine ENNReal.tsum_le_of_sum_range_le fun H => ?_
  refine (sum_le_sum_of_subset (range_mono (by omega : H ≤ H + 1 + 1))).trans ?_
  exact first H 0 _ _ (fun h => by rw [cycleSum_succ]) (boundL H)

end

end Cslib.Code.LinearStateMachine
