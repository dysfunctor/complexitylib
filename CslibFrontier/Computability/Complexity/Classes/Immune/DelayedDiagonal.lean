/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Immune.Core
public import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.CourseOfValues -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Fold -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.CourseOfValues -- shake: keep
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Set.Finite.List

/-!
# Delayed diagonalization for complexity cores

A delayed diagonalization that builds, for a decidable problem `A` on bit strings outside a class
`C`, an infinite complexity core of `A` for `C` inside `A`. The class enters through a family of
requirements `req : ℕ → Set (List Bool)` covering `C` and a Boolean test `memReq e n w`, which
holds when the clock of `e` (`Cslib.Complexity.Ladner.clock`) on `w` is at most `n` and `w` is in
requirement `e`. `Immune.RecursiveCore` instantiates it for `P` with clocked universal simulation,
while `Cslib.Complexity.DelayedDiagonal.computableInPolySpace_selects` prepares the stage
certificate for polynomial-space requirement tests.

## The construction

Fix the description `d` of a decider of `A`, whose clocked runs
(`Turing.MultiTapeTM.Universal.runBool`) are sound and eventually complete
(`Turing.MultiTapeTM.IsComputable.exists_runBool`).

Stage `n` decides whether the `n`-th word (`Cslib.Complexity.Ladner.word`) is selected
(`Cslib.Complexity.DelayedDiagonal.selects`). Everything at stage `n` is clocked by `n`. The decider
of `A` is run for `n` steps, and membership in requirement `e` is known at stage `n` only when the
clock of `e` is at most `n`. The *count* at stage `n` is the number of earlier selected words that
the decider has accepted within `n` steps. Requirement `e` is *refuted* at stage `n` when an earlier
word is known to be in requirement `e` and rejected by the decider within `n` steps. The `n`-th word
is selected when every requirement below the count is refuted or is not known to contain the word.
The core is `A ∩ selected memReq d` (`Cslib.Complexity.DelayedDiagonal.core`).

**The core is a core** (`Cslib.Complexity.DelayedDiagonal.isComplexityCore_core`). Let `B ∈ C` lie
inside `A`, and let `B` be requirement `e`. Every refutation is sound, so `e` is never refuted. If
the core is infinite, then from some stage on the count exceeds `e`, and from some length on the
clock of `e` on the `n`-th word is at most `n`. Past both, the core avoids `B`.

**The core is infinite** (`Cslib.Complexity.DelayedDiagonal.infinite_core`). If it were finite, the
count would stay below its size `K`. Every requirement below `K` that is not inside `A` is
eventually refuted, since the decider of `A` eventually rejects a witness. From then on, every
word of `A` outside the core lies in one of the requirements below `K` inside `A`. So `A` is a
finite union of problems in `C` and a finite set, and `A` would be in `C`.

## Main definitions

* `Cslib.Complexity.DelayedDiagonal.selects`: the decision at each stage.
* `Cslib.Complexity.DelayedDiagonal.selected`, `Cslib.Complexity.DelayedDiagonal.core`: the words
  selected by the stages, and the core.

## Main results

* `Cslib.Complexity.DelayedDiagonal.computableInPolyTime_selects`,
  `Cslib.Complexity.DelayedDiagonal.computableInPolySpace_selects`: the stage decisions are
  polynomial-time, or polynomial-space, in the stage in unary when `memReq` is.
* `Cslib.Complexity.DelayedDiagonal.isComplexityCore_core`,
  `Cslib.Complexity.DelayedDiagonal.infinite_core`: the core is a complexity core for the class, and
  it is infinite when the problem is outside the class.
-/

public section

namespace Cslib.Complexity.DelayedDiagonal

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Ladner
open Cslib.ForMathlib.List (courseOfValues courseOfValues_eq length_courseOfValues)

/-! ### Clocked runs of the decider -/

/-- The decider described by `d` halts on the `m`-th word within `n` steps with answer `b`. -/
private def decAt (d : Desc) (n m : ℕ) (b : Bool) : Bool :=
  decide (runBool d (word m) n = some b)

/-- The count at stage `T.length`, from the table `T` of the earlier stages: the number of earlier
selected words that the decider accepts within `T.length` steps. -/
private def coreCount (d : Desc) (T : List Bool) : ℕ :=
  (List.range T.length).countP fun m => T.getD m false && decAt d T.length m true

private theorem computableInPolyTime_decAt (d : Desc) :
    ComputableInPolyTime (fun p : ℕ × ℕ × Bool => decAt d p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBool)) encBool := by
  fun_prop [decAt]

private theorem computableInPolyTime_coreCount (d : Desc) :
    ComputableInPolyTime (coreCount d) encBits encUnary := by
  have h := computableInPolyTime_decAt d
  fun_prop [coreCount]

private theorem decAt_eq_true_iff {d : Desc} {n m : ℕ} {b : Bool} :
    decAt d n m b = true ↔ runBool d (word m) n = some b :=
  decide_eq_true_iff

private theorem runBool_sound_of_complete {d : Desc} {A : Set (List Bool)}
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w))
    {w : List Bool} {t : ℕ} {b : Bool} (h : runBool d w t = some b) :
    b = indicator A w := by
  obtain ⟨T, hT⟩ := hc w
  exact Option.some.inj ((runBool_mono (le_max_left t T) h).symm.trans
    (hT (max t T) (le_max_right t T)))

private theorem decAt_sound {d : Desc} {A : Set (List Bool)}
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w)) {n m : ℕ}
    {b : Bool} (h : decAt d n m b = true) : b = indicator A (word m) :=
  runBool_sound_of_complete hc (decAt_eq_true_iff.mp h)

private theorem decAt_complete {d : Desc} {A : Set (List Bool)}
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w)) (m : ℕ) :
    ∃ T, ∀ n ≥ T, decAt d n m (indicator A (word m)) = true :=
  let ⟨T, hT⟩ := hc (word m)
  ⟨T, fun n hn => decAt_eq_true_iff.mpr (hT n hn)⟩

/-! ### The stages -/

section Stages

variable (memReq : ℕ → ℕ → List Bool → Bool) (d : Desc)

/-- Requirement `e` is refuted at stage `n`: an earlier word is known at stage `n` to be in
requirement `e`, and the decider rejects it within `n` steps. -/
private def refuted (e n : ℕ) : Bool :=
  (List.range n).any fun m => memReq e n (word m) && decAt d n m false

/-- The decision of stage `T.length`, from the table `T` of the earlier stages: every requirement
below the count is refuted or is not known to contain the word. -/
private def stageBit (T : List Bool) : Bool :=
  (List.range (coreCount d T)).all fun e =>
    refuted memReq d e T.length || !memReq e T.length (word T.length)

/-- The table of the decisions of the first `n` stages. -/
private def table (n : ℕ) : List Bool := courseOfValues (stageBit memReq d) n

/-- Stage `n` selects the `n`-th word. -/
def selects (n : ℕ) : Bool := stageBit memReq d (table memReq d n)

/-- The words selected by their stage. -/
def selected : Set (List Bool) := {w | selects memReq d (index w) = true}

/-- **The core**: the selected words of `A`. -/
def core (A : Set (List Bool)) : Set (List Bool) := A ∩ selected memReq d

theorem selected_eq : selected memReq d = {w | selects memReq d (index w) = true} := by
  rw [selected]

theorem core_eq (A : Set (List Bool)) : core memReq d A = A ∩ selected memReq d := by
  rw [core]

theorem core_subset (A : Set (List Bool)) : core memReq d A ⊆ A := Set.inter_subset_left

private theorem table_eq (n : ℕ) : table memReq d n = (List.range n).map (selects memReq d) :=
  courseOfValues_eq (stageBit memReq d) n

private theorem length_table (n : ℕ) : (table memReq d n).length = n :=
  length_courseOfValues (stageBit memReq d) n

end Stages

section Computability

private theorem computableInPolyTime_refuted {memReq : ℕ → ℕ → List Bool → Bool}
    (hmem : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => memReq p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) encBool)
    (d : Desc) :
    ComputableInPolyTime (fun p : ℕ × ℕ => refuted memReq d p.1 p.2)
      (encProd encUnary encUnary) encBool := by
  have h₁ := computableInPolyTime_decAt d
  fun_prop [refuted]

private theorem computableInPolyTime_stageBit {memReq : ℕ → ℕ → List Bool → Bool}
    (hmem : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => memReq p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) encBool)
    (d : Desc) :
    ComputableInPolyTime (stageBit memReq d) encBits encBool := by
  have h₁ := computableInPolyTime_coreCount d
  have h₂ := computableInPolyTime_refuted hmem d
  fun_prop [stageBit]

private theorem computableInPolyTime_table {memReq : ℕ → ℕ → List Bool → Bool}
    (hmem : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => memReq p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) encBool)
    (d : Desc) :
    ComputableInPolyTime (table memReq d) encUnary encBits :=
  .bitsCourseOfValues (computableInPolyTime_stageBit hmem d)

/-- **The stage decisions are polynomial-time** in the stage, in unary, when `memReq` is
polynomial-time. -/
theorem computableInPolyTime_selects {memReq : ℕ → ℕ → List Bool → Bool}
    (hmem : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => memReq p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) encBool)
    (d : Desc) :
    ComputableInPolyTime (selects memReq d) encUnary encBool := by
  have h₁ := computableInPolyTime_stageBit hmem d
  have h₂ := computableInPolyTime_table hmem d
  fun_prop [selects]

private theorem computableInPolySpace_refuted {memReq : ℕ → ℕ → List Bool → Bool}
    (hmem : ComputableInPolySpace (fun p : ℕ × ℕ × List Bool => memReq p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) encBool)
    (d : Desc) :
    ComputableInPolySpace (fun p : ℕ × ℕ => refuted memReq d p.1 p.2)
      (encProd encUnary encUnary) encBool := by
  have h1 : ComputableInPolySpace
      (fun q : (ℕ × ℕ) × ℕ => memReq q.1.1 q.1.2 (word q.2))
      (encProd (encProd encUnary encUnary) encUnary) encBool :=
    hmem.comp (.of_polyTime
      (f := fun q : (ℕ × ℕ) × ℕ => (q.1.1, q.1.2, word q.2)) (by fun_prop))
  have hdec := computableInPolyTime_decAt d
  have h2 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => decAt d q.1.2 q.2 false)
      (encProd (encProd encUnary encUnary) encUnary) encBool := by
    fun_prop
  have hand : ComputableInPolyTime (fun b : Bool × Bool => b.1 && b.2)
      (encProd encBool encBool) encBool := by fun_prop
  exact ComputableInPolySpace.anyRange (by fun_prop)
    ((ComputableInPolySpace.of_polyTime hand).comp
      (h1.prod (ComputableInPolySpace.of_polyTime h2)))

private theorem computableInPolySpace_stageBit {memReq : ℕ → ℕ → List Bool → Bool}
    (hmem : ComputableInPolySpace (fun p : ℕ × ℕ × List Bool => memReq p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) encBool)
    (d : Desc) :
    ComputableInPolySpace (stageBit memReq d) encBits encBool := by
  have hpair : ComputableInPolyTime (fun q : List Bool × ℕ => (q.2, q.1.length))
      (encProd encBits encUnary) (encProd encUnary encUnary) := by polytime
  have h1 : ComputableInPolySpace (fun q : List Bool × ℕ => refuted memReq d q.2 q.1.length)
      (encProd encBits encUnary) encBool :=
    (computableInPolySpace_refuted hmem d).comp (ComputableInPolySpace.of_polyTime hpair)
  have h2 : ComputableInPolySpace
      (fun q : List Bool × ℕ => memReq q.2 q.1.length (word q.1.length))
      (encProd encBits encUnary) encBool :=
    hmem.comp (.of_polyTime
      (f := fun q : List Bool × ℕ => (q.2, q.1.length, word q.1.length)) (by polytime))
  have hcomb : ComputableInPolyTime (fun b : Bool × Bool => b.1 || !b.2)
      (encProd encBool encBool) encBool := by polytime
  exact ComputableInPolySpace.allRange (computableInPolyTime_coreCount d)
    ((ComputableInPolySpace.of_polyTime hcomb).comp (h1.prod h2))

/-- **The stage decisions are polynomial-space** in the stage, in unary, when `memReq` is
polynomial-space. -/
theorem computableInPolySpace_selects {memReq : ℕ → ℕ → List Bool → Bool}
    (hmem : ComputableInPolySpace (fun p : ℕ × ℕ × List Bool => memReq p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) encBool)
    (d : Desc) :
    ComputableInPolySpace (selects memReq d) encUnary encBool :=
  (computableInPolySpace_stageBit hmem d).comp
    (.bitsCourseOfValues (computableInPolySpace_stageBit hmem d))

end Computability

section Correctness

variable {memReq : ℕ → ℕ → List Bool → Bool} {d : Desc} {A : Set (List Bool)}

private theorem coreCount_table (memReq : ℕ → ℕ → List Bool → Bool) (d : Desc) (n : ℕ) :
    coreCount d (table memReq d n) =
      ((List.range n).filter fun m =>
        selects memReq d m && decAt d n m true).length := by
  rw [coreCount, length_table, List.countP_eq_length_filter]
  congr 1
  refine List.filter_congr fun m hm => ?_
  rw [table_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (List.mem_range.mp hm)]
  rfl

/-- Stage `n` selects its word exactly when every requirement below the count is refuted or is not
known to contain the word. -/
private theorem selects_eq_true_iff {n : ℕ} : selects memReq d n = true ↔
    ∀ e < coreCount d (table memReq d n),
      refuted memReq d e n = true ∨ memReq e n (word n) = false := by
  rw [selects, stageBit, List.all_eq_true, length_table]
  simp only [List.mem_range, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]

private theorem not_subset_of_refuted {req : ℕ → Set (List Bool)}
    (hmem : ∀ {e n w}, memReq e n w = true ↔ clock e w.length ≤ n ∧ w ∈ req e)
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w))
    {e n : ℕ} (h : refuted memReq d e n = true) : ¬ req e ⊆ A := by
  intro hsub
  obtain ⟨m, -, hm⟩ := List.any_eq_true.mp h
  obtain ⟨hm₁, hm₂⟩ := Bool.and_eq_true_iff.mp hm
  exact indicator_eq_false_iff.mp (decAt_sound hc hm₂).symm
    (hsub (hmem.mp hm₁).2)

private theorem exists_refuted {req : ℕ → Set (List Bool)}
    (hmem : ∀ {e n w}, memReq e n w = true ↔ clock e w.length ≤ n ∧ w ∈ req e)
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w))
    {e : ℕ} (h : ¬ req e ⊆ A) : ∃ N, ∀ n ≥ N, refuted memReq d e n = true := by
  obtain ⟨w, hwB, hwA⟩ := Set.not_subset.mp h
  obtain ⟨T, hT⟩ := decAt_complete hc (index w)
  refine ⟨T + index w + 1 + clock e w.length, fun n hn => List.any_eq_true.mpr
    ⟨index w, List.mem_range.mpr (by omega), ?_⟩⟩
  rw [Bool.and_eq_true, word_index, hmem]
  refine ⟨⟨by omega, hwB⟩, ?_⟩
  simpa only [word_index, indicator_eq_false_iff.mpr hwA] using hT n (by omega)

private theorem coreCount_le
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w))
    {S : Finset ℕ} (hS : ∀ m, word m ∈ core memReq d A → m ∈ S) (n : ℕ) :
    coreCount d (table memReq d n) ≤ S.card :=
  (coreCount_table memReq d n).symm ▸ (List.nodup_range.filter _).length_le_card_of_subset
    fun m hm => by
      obtain ⟨-, h1, h2⟩ := by simpa only [List.mem_filter, Bool.and_eq_true] using hm
      exact hS m ⟨indicator_eq_true_iff.mp (decAt_sound hc h2).symm,
        by simpa [selected] using h1⟩

private theorem exists_card_le_coreCount
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w)) (F : Finset ℕ)
    (hF : ∀ m ∈ F, word m ∈ core memReq d A) :
    ∃ N, ∀ n ≥ N, F.card ≤ coreCount d (table memReq d n) := by
  choose T hT using decAt_complete hc
  refine ⟨F.sup fun m => T m + m + 1, fun n hn => (coreCount_table memReq d n).symm ▸
    Finset.card_le_length_of_subset fun m hm => ?_⟩
  have hle := (Finset.le_sup (f := fun m => T m + m + 1) hm).trans hn
  obtain ⟨hA, hY⟩ := hF m hm
  rw [List.mem_filter, Bool.and_eq_true, List.mem_range]
  exact ⟨by omega, by simpa [selected] using hY,
    indicator_eq_true_iff.mpr hA ▸ hT m n (by omega)⟩

/-- **The delayed-diagonalization core is a complexity core of `A` for `C`**, whenever every
member of `C` is a requirement and `memReq` agrees with `req` once `clock` is below stage `n`. -/
theorem isComplexityCore_core {C : Set (Set (List Bool))} {req : ℕ → Set (List Bool)}
    (hmem : ∀ {e n w}, memReq e n w = true ↔ clock e w.length ≤ n ∧ w ∈ req e)
    (hex : ∀ B ∈ C, ∃ e, req e = B)
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w)) :
    IsComplexityCore C A (core memReq d A) := by
  rw [isComplexityCore_iff]
  rintro B hB (hBA | hBA)
  swap
  · exact Set.finite_empty.subset fun w ⟨hwB, hwA, _⟩ => hBA hwB hwA
  by_contra hinf
  rw [Set.not_finite] at hinf
  obtain ⟨e, rfl⟩ := hex B hB
  have hcore : {m | word m ∈ core memReq d A}.Infinite := fun hfin' =>
    (hinf.mono Set.inter_subset_right) ((hfin'.image word).subset fun w hw =>
      ⟨index w, by simpa using hw, word_index w⟩)
  obtain ⟨F, hFsub, hFcard⟩ := hcore.exists_subset_card_eq (e + 1)
  obtain ⟨N, hN⟩ := exists_card_le_coreCount hc F fun m hm => hFsub hm
  have hclock : PolynomiallyBounded (clock e) := by unfold clock; fun_prop
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp hclock.eventually_lt_two_pow
  refine hinf (((List.finite_length_lt Bool L).union
    ((Set.finite_lt_nat N).image word)).subset fun w ⟨hwB, hwA, hwY⟩ => ?_)
  by_contra hw
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, not_or, not_lt, not_exists,
    not_and] at hw
  have hNi : N ≤ index w := not_lt.mp fun h => hw.2 (index w) h (word_index w)
  have he : e < coreCount d (table memReq d (index w)) := by
    have := hN (index w) hNi; omega
  rcases (selects_eq_true_iff.mp hwY) e he with href | hmem'
  · exact not_subset_of_refuted hmem hc href hBA
  · have hlt := hL w.length hw.1
    have hidx' := word_index w ▸ two_pow_length_word_le (index w)
    rw [word_index, Bool.eq_false_iff, Ne, hmem] at hmem'
    exact hmem' ⟨by omega, hwB⟩

/-- **The delayed-diagonalization core is infinite when `A ∉ C`**, whenever `C` contains all
requirements, all finite sets, and is closed under binary unions. -/
theorem infinite_core {C : Set (Set (List Bool))} {req : ℕ → Set (List Bool)}
    (hmem : ∀ {e n w}, memReq e n w = true ↔ clock e w.length ≤ n ∧ w ∈ req e)
    (hreq : ∀ e, req e ∈ C)
    (hfin : ∀ F : Set (List Bool), F.Finite → F ∈ C)
    (hunion : ∀ B ∈ C, ∀ B' ∈ C, B ∪ B' ∈ C)
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w))
    (hA : A ∉ C) : (core memReq d A).Infinite := by
  classical
  intro hfinA
  set S := (hfinA.preimage word_injective.injOn).toFinset
  have hS : ∀ m, word m ∈ core memReq d A → m ∈ S := fun m hm => by simpa [S] using hm
  choose! R hR using fun e (h : ¬ req e ⊆ A) => exists_refuted hmem hc h
  let N := (Finset.range S.card).sup R
  let U := ((Finset.range S.card).filter fun e => req e ⊆ A).sup req
  have hUC : U ∈ C :=
    Finset.sup_mem C (hfin ∅ Set.finite_empty) (fun _ hx _ hy => hunion _ hx _ hy) _ _
      fun e _ => hreq e
  have hUA : U ⊆ A := Finset.sup_le fun e he => (Finset.mem_filter.mp he).2
  have hfin' : (A \ U).Finite :=
    (hfinA.union ((Set.finite_lt_nat N).image word)).subset fun w ⟨hwA, hwU⟩ => by
      by_contra hw
      simp only [core, Set.mem_union, Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, not_or,
        not_and, not_exists] at hw
      have hNi : N ≤ index w := not_lt.mp fun h => hw.2 (index w) h (word_index w)
      obtain ⟨e, he, hnref, hmem'⟩ : ∃ e < coreCount d (table memReq d (index w)),
          ¬ refuted memReq d e (index w) = true ∧ memReq e (index w) w = true := by
        simpa [selected, selects_eq_true_iff, word_index] using hw.1 hwA
      have heS : e < S.card := he.trans_le (coreCount_le hc hS _)
      by_cases hsub : req e ⊆ A
      · exact hwU (Finset.le_sup (f := req)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr heS, hsub⟩) (hmem.mp hmem').2)
      · exact hnref (hR e hsub (index w)
          ((Finset.le_sup (f := R) (Finset.mem_range.mpr heS)).trans hNi))
  exact hA (Set.union_sdiff_cancel hUA ▸ hunion _ hUC _ (hfin _ hfin'))

end Correctness

end Cslib.Complexity.DelayedDiagonal
