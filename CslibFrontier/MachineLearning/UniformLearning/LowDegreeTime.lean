/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.KnownSpectrum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polynomial-time implementation of the Low-Degree Algorithm

Generate low-degree masks by adjoining one coordinate at a time. The number of
examples bounds the number of masks retained at each step. This keeps the
running time polynomial in the batch length even on undersized batches.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §3.4, p. 81.
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset PACLearning Turing.MultiTapeTM
open Complexity.XORSAT
open scoped Complexity.XORSAT.Dense

variable {n m t : ℕ}

private def extendMasks (n : ℕ) (ws : List (List Bool)) : List (List Bool) :=
  (ws.flatMap fun w => w :: (List.range n).map fun i => w.set i true).dedup

/-- Starting at the empty mask, perform `t` rounds of insertions, retaining at most
`m` masks per round. -/
def lowDegreeMasks (n m t : ℕ) : List (List Bool) :=
  (fun ws => (extendMasks n ws).take m)^[t] [List.replicate n false]

/-- Unary degree followed by the dense sample encoding (unary width and framed examples). -/
abbrev encDegreeSample := encProd encUnary Dense.encInput

/-- Compile all the low-degree masks and the examples to signed parity gates. -/
def lowDegreeVotes (p : ℕ × Dense.Input) : Dense.System :=
  spectrumVotes (lowDegreeMasks p.2.width p.2.rows.length p.1, p.2.rows)

/-- The full machine including mask enumeration is polynomial time on a unary degree
and the dense labeled batch. -/
theorem computableInPolyTime_lowDegreeVotes :
    ComputableInPolyTime lowDegreeVotes encDegreeSample Dense.encSystem := by
  have hmask : ComputableInPolyTime
      (fun p : ℕ × Dense.Input => lowDegreeMasks p.2.width p.2.rows.length p.1)
      encDegreeSample (encList encBits) := by
    let step (p : ℕ × Dense.Input) (ws : List (List Bool)) :=
      (extendMasks p.2.width ws).take p.2.rows.length
    have hs : ComputableInPolyTime (fun p : (ℕ × Dense.Input) × List (List Bool) =>
        step p.1 p.2) (encProd encDegreeSample (encList encBits)) (encList encBits) := by
      unfold step extendMasks encDegreeSample
      simp_rw [List.set_eq_take_append_cons_drop]
      polytime
    have hsize : ComputableInPolyTime (fun p : ℕ × Dense.Input =>
        (p.2.rows.length + 1) * (2 * p.2.width + 1)) encDegreeSample encUnary := by
      unfold encDegreeSample
      polytime
    refine (ComputableInPolyTime.iterateWith_spec .id' (ComputableInPolyTime.fst _ _)
      (init := fun p => [List.replicate p.2.width false]) (step := step)
      (by polytime) hs
      (fun p _ ws => ws.length ≤ p.2.rows.length + 1 ∧ ∀ w ∈ ws, w.length = p.2.width)
      (by simp) ?_ hsize.polyBounded ?_).1
    · intro p i ws _ hw
      refine ⟨(List.length_take_le _ _).trans (Nat.le_succ _), ?_⟩
      intro w h
      obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp (List.mem_dedup.mp (List.mem_of_mem_take h))
      rcases List.mem_cons.mp he with rfl | hmem
      · exact hw.2 w hv
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmem
      simpa using hw.2 v hv
    · intro p i ws _ hw
      rw [length_encList_of_forall encBits ws (k := p.2.width) (by simpa using hw.2)]
      exact Nat.mul_le_mul_right _ hw.1
  exact computableInPolyTime_spectrumVotes.comp (hmask.prod (by unfold encDegreeSample; polytime))

private theorem mem_extendMasks {ws : List (List Bool)}
    (hws : ∀ w, w ∈ ws ↔ ∃ S : Finset (Fin n), #S ≤ t ∧ indicatorList S = w)
    (w : List Bool) :
    w ∈ extendMasks n ws ↔ ∃ S : Finset (Fin n), #S ≤ t + 1 ∧ indicatorList S = w := by
  simp only [extendMasks, List.mem_dedup, List.mem_flatMap, List.mem_cons, List.mem_map,
    List.mem_range, hws]
  constructor
  · rintro ⟨v, ⟨S, hs, rfl⟩, rfl | ⟨i, hi, rfl⟩⟩
    · exact ⟨S, by omega, rfl⟩
    · exact ⟨insert ⟨i, hi⟩ S, (card_insert_le _ _).trans (Nat.succ_le_succ hs),
        indicatorList_insert S ⟨i, hi⟩⟩
  · rintro ⟨S, hs, rfl⟩
    by_cases ht : #S ≤ t
    · exact ⟨_, ⟨S, ht, rfl⟩, Or.inl rfl⟩
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < #S by omega)
    refine ⟨_, ⟨S.erase i, by rw [card_erase_of_mem hi]; omega, rfl⟩,
      Or.inr ⟨i.val, i.isLt, ?_⟩⟩
    rw [← indicatorList_insert, insert_erase hi]

private theorem mem_mask_iff (n t : ℕ) (w : List Bool) :
    w ∈ ({S : Finset (Fin n) | #S ≤ t} : Finset _).toList.map indicatorList ↔
      ∃ S : Finset (Fin n), #S ≤ t ∧ indicatorList S = w := by
  simp

/-- The cap cannot truncate a valid list when the number of examples is at least the
number of masks. Every mask of degree at most `t` occurs exactly once. -/
theorem lowDegreeMasks_perm (hm : #{S : Finset (Fin n) | #S ≤ t} ≤ m) :
    (lowDegreeMasks n m t).Perm
      (({S : Finset (Fin n) | #S ≤ t} : Finset _).toList.map indicatorList) := by
  induction t with
  | zero =>
    apply List.perm_ext_iff_of_nodup (by simp [lowDegreeMasks])
      ((nodup_toList _).map indicatorList_injective) |>.mpr
    intro w
    rw [mem_mask_iff]
    simp [lowDegreeMasks, indicatorList, List.ofFn_const, eq_comm]
  | succ t ih =>
    have hsub : ({S : Finset (Fin n) | #S ≤ t} : Finset _) ⊆
        ({S : Finset (Fin n) | #S ≤ t + 1} : Finset _) := by
      intro S h
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.trans (Nat.le_succ _)⟩
    have hp := ih ((card_le_card hsub).trans hm)
    have hs : (extendMasks n (lowDegreeMasks n m t)).Perm
        (({S : Finset (Fin n) | #S ≤ t + 1} : Finset _).toList.map indicatorList) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_dedup _)
        ((nodup_toList _).map indicatorList_injective)).mpr fun w => ?_
      rw [mem_mask_iff]
      exact mem_extendMasks (fun v => hp.mem_iff.trans (mem_mask_iff n t v)) w
    have hl := hs.length_eq
    rw [List.length_map, length_toList] at hl
    have he : lowDegreeMasks n m (t + 1) = (extendMasks n (lowDegreeMasks n m t)).take m :=
      Function.iterate_succ_apply' _ _ _
    rw [he, List.take_of_length_le (hl.trans_le hm)]
    exact hs

/-- Clipping an oversized degree at the input length leaves all masks unchanged. -/
private theorem filter_card_le_min (n t : ℕ) :
    ({S : Finset (Fin n) | #S ≤ min t n} : Finset _) =
      ({S : Finset (Fin n) | #S ≤ t} : Finset _) := by
  ext S
  have h : #S ≤ n := by simpa using card_le_univ S
  simp [le_min_iff, h]

/-- On every sufficiently large batch the machine output represents exactly the existing
real-valued empirical learner, including its tie convention. -/
theorem lowDegreeLearner_eq_spectrumCircuit
    (hm : #{S : Finset (Fin n) | #S ≤ t} ≤ m) :
    lowDegreeLearner (Fin n) t m = fun e x =>
      (spectrumCircuit n (lowDegreeVotes (min t n, sampleSystem e))).eval
        Circuits.Boolean.interpretation x 0 := by
  have hm' : 0 < m := lt_of_lt_of_le (card_filter_card_le_pos t) hm
  have hp := lowDegreeMasks_perm (t := min t n) (m := m) (n := n)
    (by rwa [filter_card_le_min])
  rw [filter_card_le_min] at hp
  funext e
  simpa only [lowDegreeLearner, lowDegreeHypothesis, lowDegreeVotes,
    sampleSystem, List.length_ofFn, spectrumInput] using
    (eval_spectrumCircuit _ hp e hm').symm

/-- The exact input length is linear in the batch size at fixed dimension. -/
theorem length_encDegreeSample (t : ℕ) (e : LabeledSample (BitString n) Bool m) :
    (encDegreeSample (min t n, sampleSystem e)).length =
      2 * min t n + 1 + (2 * n + 1 + m * (2 * (2 * n + 2) + 1)) := by
  rw [encDegreeSample, Encoding.length_encProd, length_sampleSystem, encUnary_apply,
    List.length_replicate]

/-- One polynomial batch size meets both the enumeration cap and the confidence
condition of `lowDegreeLearner_learns` at failure probability `1/10`. -/
theorem lowDegree_batch_bounds {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hm : 80 * ((n + 1 : ℝ) ^ min t n) ^ 2 / ε ≤ m) :
    #{S : Finset (Fin n) | #S ≤ t} ≤ m ∧
      4 * #{S : Finset (Fin n) | #S ≤ t} / ε *
        Real.log (2 * #{S : Finset (Fin n) | #S ≤ t} / (1 / 10)) ≤ m := by
  set N := #{S : Finset (Fin n) | #S ≤ t}
  have hN : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (card_filter_card_le_pos t)
  have hpow : (N : ℝ) ≤ (n + 1 : ℝ) ^ min t n := by
    have h := card_filter_card_le_le_pow (ι := Fin n) (min t n)
    rw [filter_card_le_min, Fintype.card_fin] at h
    exact_mod_cast h
  have hbound : 80 * (N : ℝ) ^ 2 / ε ≤ m := by
    refine le_trans ?_ hm
    gcongr
  constructor
  · apply Nat.cast_le (α := ℝ) |>.mp
    refine le_trans ?_ hbound
    rw [le_div_iff₀ hε]
    nlinarith
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity))
      (le_trans ?_ hbound)
    exact le_of_eq (by ring)

/-- For `t ≥ 1` the sample bound and the input length are polynomial in `n^t, 1/ε`.
Clipping handles the one-bit cube uniformly in the requested degree. -/
theorem add_one_pow_min_le_two_add_sq (n t : ℕ) :
    (n + 1) ^ min t n ≤ 2 + (n ^ t) ^ 2 := by
  by_cases hn : n ≤ 1
  · exact (Nat.pow_le_pow_right (Nat.succ_pos n) ((min_le_right t n).trans hn)).trans
      (by rw [pow_one]; omega)
  refine (Nat.pow_le_pow_right (Nat.succ_pos n) (min_le_left t n)).trans (le_add_left ?_)
  rw [pow_right_comm]
  exact Nat.pow_le_pow_left (by nlinarith) _

/-- **The Low-Degree Algorithm** [O'Donnell, §3.4, p. 81][ODonnell2014].
For the stated polynomial batch size the decoded machine output learns any class
with Fourier weight at most `ε/2` above degree `t`. -/
theorem learns_lowDegreeVotes {ε : ℝ} (hε : 0 < ε)
    (hm : 80 * ((n + 1 : ℝ) ^ min t n) ^ 2 / ε ≤ m)
    {C : ConceptClass (BitString n) Bool}
    (hC : ∀ f ∈ C, ∑ S with t < #S, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤ ε / 2) :
    Learns (fun e x => (spectrumCircuit n
      (lowDegreeVotes (min t n, sampleSystem (m := m) e))).eval
        Circuits.Boolean.interpretation x 0) C ε (1 / 10) := by
  by_cases hlarge : 1 ≤ ε
  · rw [learns_iff]
    intro f _
    have hnone (g : BooleanFunction n) : ¬ε < uniformError f g :=
      not_lt.mpr ((uniformError_le_one f g).trans hlarge)
    simp [hnone]
  obtain ⟨hsize, hlog⟩ := lowDegree_batch_bounds hε (not_le.mp hlarge).le hm
  rw [← lowDegreeLearner_eq_spectrumCircuit hsize]
  exact lowDegreeLearner_learns hε (by norm_num) hlog hC

end Cslib.MachineLearning.UniformLearning
