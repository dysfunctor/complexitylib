/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Support
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.CombinatorialLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Canonical tuples for low-degree masks

A set of at most k coordinates has a unique increasing listing padded to
length k with the sentinel n. Testing for this form avoids a global
deduplication pass over the exponential family.

## Main results

* `exactMasks_perm` identifies the accepted masks with all sets of size at most k.
* `computableInO_exactMasks_flatMap` bounds the time to stream a block per mask.
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Turing.MultiTapeTM BitString Finset

private def canonical (n k : ℕ) (l : List ℕ) : Bool :=
  l == List.rightpad k n ((List.range n).filter fun i => l.contains i)

/-- Enumerate low-degree masks by filtering padded tuples locally. -/
def exactMasks (n k : ℕ) : List (List Bool) :=
  ((allBaseTuples k (n + 1)).filter (canonical n k)).map
    (fun l => List.ofFn (indicatorVector n l.toFinset))

variable {n k : ℕ}

private def digits (S : Finset (Fin n)) :=
  (List.range n).filter fun i => decide (i ∈ S.image Fin.val)

private theorem digits_length (S : Finset (Fin n)) : (digits S).length = #S := by
  have h : (digits S).toFinset = S.image Fin.val := by
    ext i
    simp only [digits, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact and_iff_right_of_imp fun hi => by
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact j.isLt
  have hd : (digits S).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hd, h, card_image_of_injective _ Fin.val_injective]

private def decoded (n : ℕ) (l : List ℕ) : Finset (Fin n) :=
  supportOfList n (List.ofFn (indicatorVector n l.toFinset))

private theorem digits_decoded (n : ℕ) (l : List ℕ) :
    digits (decoded n l) = (List.range n).filter fun i => l.contains i := by
  apply List.filter_congr
  intro i hi
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.contains_iff_mem]
  suffices (∃ j : Fin n, j.val ∈ l ∧ j.val = i) ↔ i ∈ l by simpa [decoded]
  exact ⟨fun ⟨_, h, he⟩ => he ▸ h, fun h => ⟨⟨i, List.mem_range.mp hi⟩, h, rfl⟩⟩

private theorem decoded_pad (S : Finset (Fin n)) (k : ℕ) :
    decoded n (List.rightpad k n (digits S)) = S := by
  ext i
  simp [decoded, List.rightpad, digits, List.mem_replicate, i.isLt.ne, Fin.val_inj]

private theorem canonical_iff (n k : ℕ) (l : List ℕ) :
    canonical n k l = true ↔ l = List.rightpad k n (digits (decoded n l)) := by
  rw [canonical, beq_iff_eq, digits_decoded]

private theorem canonical_perm (n k : ℕ) :
    ((allBaseTuples k (n + 1)).filter (canonical n k)).Perm
      ((univ.filter fun S : Finset (Fin n) => #S ≤ k).toList.map fun S =>
        List.rightpad k n (digits S)) := by
  have hinj : Function.Injective (fun S : Finset (Fin n) => List.rightpad k n (digits S)) :=
    Function.LeftInverse.injective (g := decoded n) fun S => decoded_pad S k
  refine (List.perm_ext_iff_of_nodup ((nodup_allBaseTuples _ _).filter _)
    ((nodup_toList _).map hinj)).mpr fun l => ?_
  simp only [List.mem_filter, mem_allBaseTuples_iff, canonical_iff, List.mem_map, mem_toList,
    mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨hl, _⟩, he⟩
    refine ⟨decoded n l, ?_, he.symm⟩
    have hv := congrArg List.length he
    rw [List.rightpad, List.length_append, digits_length] at hv
    omega
  · rintro ⟨S, hS, rfl⟩
    refine ⟨⟨?_, ?_⟩, by rw [decoded_pad]⟩
    · rw [List.rightpad, List.length_append, List.length_replicate, digits_length,
        Nat.add_sub_of_le hS]
    · intro i hi
      rcases List.mem_append.mp hi with h | h
      · exact Nat.lt_succ_of_lt (List.mem_range.mp (List.mem_filter.mp h).1)
      · rw [(List.mem_replicate.mp h).2]
        exact Nat.lt_succ_self _

/-- Each subset of at most k coordinates is emitted exactly once. -/
theorem exactMasks_perm (n k : ℕ) :
    (exactMasks n k).Perm
      ((univ.filter fun S : Finset (Fin n) => #S ≤ k).toList.map indicatorList) := by
  have hmask (l : List ℕ) :
      List.ofFn (indicatorVector n l.toFinset) = indicatorList (decoded n l) :=
    (indicatorList_supportOfList List.length_ofFn).symm
  refine ((canonical_perm n k).map (fun l => List.ofFn (indicatorVector n l.toFinset))).trans ?_
  simp only [List.map_map, Function.comp_def, hmask, decoded_pad, List.Perm.refl]

open ComputableInPolyTime

private theorem canonical_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => canonical p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) (encList encNat)) encBool := by
  unfold canonical List.rightpad
  apply ComputableInPolyTime.beq (encB := encList encNat) (snd _ _)
  have h : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.1.1)
      (encProd (encProd encUnary encUnary) (encList encNat)) encNat :=
    unary_to_binary.comp (by polytime)
  have hfilter : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ =>
      (List.range p.1.1).filter fun i => p.2.contains i)
      (encProd (encProd encUnary encUnary) (encList encNat)) (encList encNat) := by
    apply filterWithInput (encA := encNat) (range_binary' (by polytime))
    polytime
  polytime

private theorem mask_poly :
    ComputableInPolyTime (fun p : ℕ × List ℕ => List.ofFn (indicatorVector p.1 p.2.toFinset))
      (encProd encUnary (encList encNat)) encBits := by
  have he (n : ℕ) (l : List ℕ) :
      List.ofFn (indicatorVector n l.toFinset) = (List.range n).map (fun i => l.contains i) := by
    refine List.ext_getElem (by simp) fun i hi hj => ?_
    simp
  simp_rw [he]
  polytime

/-- Stream a polynomial-time block of output for each low-degree mask. The
multitape clock is linear in the number of length-k tuples, with a polynomial
factor in the input size and the maximum encoded tuple length. -/
theorem computableInO_exactMasks_flatMap {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {dim deg : α → ℕ} {step : α × List Bool → List β}
    (hn : ComputableInPolyTime dim input encUnary)
    (hk : ComputableInPolyTime deg input encUnary)
    (hs : ComputableInPolyTime step (encProd input encBits) (encList output)) :
    ∃ d, ComputableInOWithOutput
      (fun x => (exactMasks (dim x) (deg x)).flatMap fun w => step (x, w))
      input (encList output)
      (fun x => linearPolyBox 0 ((dim x + 1) ^ deg x)
        ((input x).length + (deg x + 1) * (dim x + 1)) d)
      (fun x => linearPolyBox 0 ((dim x + 1) ^ deg x)
        ((input x).length + (deg x + 1) * (dim x + 1)) d) := by
  let W := fun x => (input x).length + (deg x + 1) * (dim x + 1)
  let N := fun x => (dim x + 1) ^ deg x
  have hi : (fun x => (input x).length) ≼ W := BigOLe.of_le fun x => Nat.le_add_right _ _
  have h1 : deg ≼ W := BigOLe.of_le fun x => by unfold W; nlinarith
  have h2 : (fun x => dim x + 1) ≼ W := BigOLe.of_le fun x => by unfold W; nlinarith
  obtain ⟨_, hdeg⟩ := computableInO_of_polyTime_box (E := fun _ => 0) (N := N)
    (unary_to_binary.comp hk) hi
  obtain ⟨_, hbase⟩ := computableInO_of_polyTime_box (E := fun _ => 0) (N := N)
    (by polytime : ComputableInPolyTime (fun x => dim x + 1) input encUnary) hi
  obtain ⟨_, htuples⟩ := computableInO_allBaseTuples_box hdeg hbase h1 h2 (BigOLe.refl N)
  obtain ⟨_, hid⟩ := computableInO_of_polyTime_box (E := fun _ => 0) (N := N)
    (id' (encIn := input)) hi
  have hstep : ComputableInPolyTime (fun p : α × List ℕ =>
      if canonical (dim p.1) (deg p.1) p.2 then
        step (p.1, List.ofFn (indicatorVector (dim p.1) p.2.toFinset)) else [])
      (encProd input (encList encNat)) (encList output) := by
    have hn₁ := hn.comp (fst input (encList encNat))
    have hk₁ := hk.comp (fst input (encList encNat))
    have hl := snd input (encList encNat)
    exact (canonical_poly.comp ((hn₁.prod hk₁).prod hl)).ite
      (hs.comp ((fst _ _).prod (mask_poly.comp (hn₁.prod hl)))) (const [])
  obtain ⟨d, h⟩ := computableInO_streamFlatMapWith_box hid htuples hstep hi
    (by simp only [length_allBaseTuples]; exact BigOLe.refl N) (by
      refine ⟨3, fun x a ha => ?_⟩
      obtain ⟨he, hv⟩ := mem_allBaseTuples_iff.mp ha
      have hb : (encList encNat a).length ≤ deg x * (2 * dim x + 1) :=
        length_encList_le_mul encNat he.le fun i hi =>
          (length_encNat_le_self i).trans (Nat.le_of_lt_succ (hv i hi))
      unfold W
      nlinarith)
  refine ⟨d, h.of_enc_eq fun x => congrArg (encList output) ?_⟩
  unfold exactMasks
  simp only [List.flatMap_map, Function.comp_def]
  induction allBaseTuples (deg x) (dim x + 1) with
  | nil => rfl
  | cons a l ih => cases ha : canonical (dim x) (deg x) a <;> simp [ha, ih]

end Cslib.MachineLearning.UniformLearning
