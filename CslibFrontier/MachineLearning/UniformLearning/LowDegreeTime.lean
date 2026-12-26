/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.KnownSpectrum
public import CslibFrontier.MachineLearning.UniformLearning.LowDegreeClasses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polynomial-time implementation of the Low-Degree Algorithm

Generate low-degree masks by adjoining one coordinate at a time. The number of
examples bounds the number of masks retained at each step. This keeps the
running time polynomial in the batch length even on undersized batches.

For `t ≥ 1` take `⌈80 (2 + (n ^ t) ^ 2) ^ 2 / ε⌉` examples. The unary cutoff is
clipped at `n`. The input length and hence the time to emit the signed parity
instructions are polynomial in `n ^ t` and `1 / ε`. The fixed decoder of Theorem 3.29
turns those instructions into a De Morgan circuit.

## Main definitions

* `lowDegreeMasks` enumerates masks with a cap on intermediate list lengths.
* `lowDegreeVotes` generates the signed parity instructions.
* `lowDegreeSampleLearner` returns the circuit represented by those instructions.

## Main results

* `computableInPolyTime_lowDegreeVotes` and `length_encDegreeSample` give the time bound.
* `lowDegreeLearner_eq_spectrumCircuit` identifies the output with the statistical learner.
* `learns_lowDegreeVotes` and its four specializations prove the guarantees in §3.4.

## References

O'Donnell credits Linial, Mansour and Nisan for the algorithm, Bshouty and Tamon for
the monotone case, and Klivans, O'Donnell and Servedio for the noise sensitivity
approach [ODonnell2014, p. 92].

* [N. Linial, Y. Mansour, N. Nisan, *Constant depth circuits, Fourier transform, and
  learnability*][LinialMansourNisan1993]

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §3.4, pp. 81–82.
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset PACLearning Turing.MultiTapeTM Cslib.Probability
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

/-- Compile all the low-degree masks and the examples to signed parity instructions. -/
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

/-- Decode the machine output for a batch of `m` examples at degree `t`.
All randomness comes from the examples. -/
@[expose] def lowDegreeSampleLearner (n t m : ℕ) :
    SampleCircuitLearner n (fun _ => Unit) (fun _ => m) :=
  fun _ _ e => spectrumCircuit n (lowDegreeVotes (min t n, sampleSystem e))

variable {ε : Accuracy}

private theorem learns_lowDegreeVotes_of_sample_bound (hε : 0 < (ε : ℝ))
    (hm : 80 * (2 + ((n : ℝ) ^ t) ^ 2) ^ 2 / ε ≤ m)
    {C : ConceptClass (BitString n) Bool}
    (hs : 4 * #{S : Finset (Fin n) | #S ≤ t} / (ε : ℝ) *
      Real.log (2 * #{S : Finset (Fin n) | #S ≤ t} / (1 / 10)) ≤ m →
        Learns (lowDegreeLearner (Fin n) t m) C ε (1 / 10)) :
    (lowDegreeSampleLearner n t m).Learns C ε := by
  set N := #{S : Finset (Fin n) | #S ≤ t}
  have hN : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (card_filter_card_le_pos t)
  have hpow : (N : ℝ) ≤ 2 + ((n : ℝ) ^ t) ^ 2 := by
    have h := card_lowDegreeMasks_le_two_add_sq_pow (ι := Fin n) t
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hbound : 80 * (N : ℝ) ^ 2 / ε ≤ m := by
    refine le_trans ?_ hm
    gcongr
  have hsize : N ≤ m := by
    apply Nat.cast_le (α := ℝ) |>.mp
    refine le_trans ?_ hbound
    rw [le_div_iff₀ hε]
    nlinarith [ε.property.2]
  have hlog : 4 * N / (ε : ℝ) * Real.log (2 * N / (1 / 10)) ≤ m := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity))
      (le_trans ?_ hbound)
    exact le_of_eq (by ring)
  have h := hs hlog
  rw [lowDegreeLearner_eq_spectrumCircuit hsize, learns_iff] at h
  rw [SampleCircuitLearner.learns_iff]
  intro f hf
  specialize h f hf
  rw [← PMF.uniformOfFintype_prod_map_snd (α := Unit), PMF.toOuterMeasure_map_apply] at h
  exact h

/-- **The Low-Degree Algorithm** [O'Donnell, §3.4, p. 81][ODonnell2014].
The decoded output learns any class with Fourier weight at most `ε/2` above degree `t`. -/
theorem learns_lowDegreeVotes (hε : 0 < (ε : ℝ))
    (hm : 80 * (2 + ((n : ℝ) ^ t) ^ 2) ^ 2 / ε ≤ m)
    {C : ConceptClass (BitString n) Bool}
    (hC : ∀ f ∈ C, ∑ S with t < #S, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤ (ε : ℝ) / 2) :
    (lowDegreeSampleLearner n t m).Learns C ε :=
  learns_lowDegreeVotes_of_sample_bound hε hm fun hlog =>
    lowDegreeLearner_learns hε (by norm_num) hlog hC

/-- **Bounded total influence** [O'Donnell, Corollary 3.32][ODonnell2014].
Take `t = ⌈2K/ε⌉` for `K ≥ 1`. -/
theorem learns_lowDegreeVotes_totalInfluence_le {K : ℝ} (hε : 0 < (ε : ℝ))
    (ht : 2 * K ≤ (ε : ℝ) * (t + 1))
    (hm : 80 * (2 + ((n : ℝ) ^ t) ^ 2) ^ 2 / ε ≤ m) :
    (lowDegreeSampleLearner n t m).Learns {f | totalInfluence (fun x => signVal (f x)) ≤ K} ε :=
  learns_lowDegreeVotes_of_sample_bound hε hm fun hlog =>
    lowDegreeLearner_learns_totalInfluence_le hε (by norm_num) ht hlog

/-- **Monotone functions** [O'Donnell, Corollary 3.33][ODonnell2014].
Take `t = ⌈2√n/ε⌉`. -/
theorem learns_lowDegreeVotes_monotone (hε : 0 < (ε : ℝ))
    (ht : 2 * √(n : ℝ) ≤ (ε : ℝ) * (t + 1))
    (hm : 80 * (2 + ((n : ℝ) ^ t) ^ 2) ^ 2 / ε ≤ m) :
    (lowDegreeSampleLearner n t m).Learns {f | Monotone f} ε :=
  learns_lowDegreeVotes_of_sample_bound hε hm fun hlog =>
    lowDegreeLearner_learns_monotone hε (by norm_num) (by simpa using ht) hlog

/-- **Noise sensitivity** [O'Donnell, Corollary 3.34][ODonnell2014].
Take `t = ⌈1/η⌉` for noise rate `0 < η ≤ 1/2`. -/
theorem learns_lowDegreeVotes_noiseSensitivity_le {η : ℝ} (hε : 0 < (ε : ℝ))
    (hη : η ≤ 1 / 2) (ht : 1 ≤ η * (t + 1))
    (hm : 80 * (2 + ((n : ℝ) ^ t) ^ 2) ^ 2 / ε ≤ m) :
    (lowDegreeSampleLearner n t m).Learns {f | noiseSensitivity η f ≤ (ε : ℝ) / 6} ε :=
  learns_lowDegreeVotes_of_sample_bound hε hm fun hlog =>
    lowDegreeLearner_learns_noiseSensitivity_le hε (by norm_num) hη ht hlog

/-- **Small decision trees** [O'Donnell, Corollary 3.35][ODonnell2014].
Take `t = ⌈log₂(s/ε)⌉` for `s ≥ 1` leaves. -/
theorem learns_lowDegreeVotes_decisionTreeClass {s : ℕ} (hε : 0 < (ε : ℝ))
    (ht : 2 * s ≤ (ε : ℝ) * 2 ^ (t + 1))
    (hm : 80 * (2 + ((n : ℝ) ^ t) ^ 2) ^ 2 / ε ≤ m) :
    (lowDegreeSampleLearner n t m).Learns (decisionTreeClass (Fin n) s) ε :=
  learns_lowDegreeVotes_of_sample_bound hε hm fun hlog =>
    lowDegreeLearner_learns_decisionTreeClass hε (by norm_num) ht hlog

end Cslib.MachineLearning.UniformLearning
