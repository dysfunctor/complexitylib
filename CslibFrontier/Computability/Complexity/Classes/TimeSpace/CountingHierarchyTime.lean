/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Constructible
public import CslibFrontier.Computability.Complexity.Classes.PP.Time
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Complexity.Classes.Constructible.Pow2Clock
import CslibFrontier.Computability.Complexity.Classes.Constructible.UnaryClock
import CslibFrontier.Computability.Complexity.Classes.Time.SampleVerify
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.LinearClock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.AcceptCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayVerdict
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time-bounded Counting Hierarchy (`MajKTIME`) and Majority Quantifier Elimination

Defines the constant-level time-bounded Counting Hierarchy `Cslib.Complexity.MajKTIME k enc t`
over canonical binary multi-tape Turing machines (`Turing.MultiTapeTM` / `Turing.MultiTapePTM`),
matching the strict-majority convention (`2 ^ L < 2 * count`, ties reject) of
`Cslib.Complexity.PPTIME` [Gill1977], [Wagner1986], [vanMelkebeekWatson2012].

## Definitions

* `Cslib.Complexity.MajQuant`: nested strict-majority quantification over a list of block lengths.
* `Cslib.Complexity.MajKTIME`: `k`-level strict-majority time class `Maj_k TIME(t)`, defined as
  `DTIME enc t` at `k = 0` and via linear-time deterministic verifiers on `k` equal-length blocks
  of every length `L ≥ c₁ * t n + c₂` for `k ≥ 1`.

## Main results

* `Cslib.Complexity.MajQuant_append`, `Cslib.Complexity.MajQuant_take_block`,
  `Cslib.Complexity.MajQuant_dummy_block`, `Cslib.Complexity.MajQuant_and`,
  `Cslib.Complexity.MajQuant_not_singleton`, `Cslib.Complexity.MajQuant_forall_bounded`,
  `Cslib.Complexity.MajQuant_exists`, `Cslib.Complexity.MajQuant_threshold_sum`:
  exact combinatorial laws for strict-majority quantification.
* `Cslib.Complexity.DTIME_subset_PPTIME`, `Cslib.Complexity.PPTIME_subset_MajKTIME_one`,
  `Cslib.Complexity.MajKTIME_one_eq_PPTIME`: exact agreement with canonical `PPTIME` at level `1`
  (for time-constructible `t` with `n ≤ t n`) and embedding of canonical `DTIME`.
* `Cslib.Complexity.MajKTIME_mono_of_le_mul_add`, `Cslib.Complexity.MajKTIME_mono`,
  `Cslib.Complexity.MajKTIME_subset_succ`, `Cslib.Complexity.mem_MajKTIME_of_time_le`:
  structural closure, monotonicity, level inclusion, and linear-on-valid-blocks verifier lifting.
* `Cslib.Complexity.MajKTIME_add_two_subset_MajKTIME_add_one`,
  `Cslib.Complexity.MajKTIME_rational_subset_PPTIME_succ_pow`,
  `Cslib.Complexity.MajKTIME_succ_pow_subset_PPTIME_succ_pow`: counting-hierarchy quantifier
  elimination (slowdown lemma) [vanMelkebeekWatson2012].

## References

* [J. Gill, *Computational complexity of probabilistic Turing machines*][Gill1977]
* [K. W. Wagner, *The complexity of combinatorial problems with succinct input
  representation*][Wagner1986]
* [D. van Melkebeek, T. Watson, *Time-Space Efficient Simulations of Quantum
  Computations*][vanMelkebeekWatson2012]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open Cslib Cslib.Probability
open scoped ENNReal

/-! ### Section 1: Nested strict-majority quantification (`MajQuant`) -/

/-- Nested strict-majority quantification over bitstring blocks of lengths `bs`.
`MajQuant [] P` is `P []`, and `MajQuant (L :: bs) P` holds iff strictly more than half of the
`2 ^ L` bitstrings `u` of length `L` satisfy `MajQuant bs (fun w => P (u ++ w))`. Ties reject. -/
@[expose] noncomputable def MajQuant : List ℕ → (List Bool → Prop) → Prop
  | [], P => P []
  | L :: bs, P =>
    2 ^ L < 2 * (@Finset.filter (Fin L → Bool)
      (fun u => MajQuant bs fun w => P (List.ofFn u ++ w))
      (fun _ => Classical.propDecidable _) Finset.univ).card

@[simp] theorem MajQuant_nil (P : List Bool → Prop) : MajQuant [] P ↔ P [] :=
  Iff.rfl

private theorem MajQuant_cons_iff (L : ℕ) (bs : List ℕ) (P : List Bool → Prop)
    [d : DecidablePred fun u : Fin L → Bool => MajQuant bs fun w => P (List.ofFn u ++ w)] :
    MajQuant (L :: bs) P ↔
      2 ^ L < 2 * (@Finset.filter _ (fun u : Fin L → Bool =>
        MajQuant bs fun w => P (List.ofFn u ++ w)) d Finset.univ).card := by
  unfold MajQuant
  exact iff_of_eq (congrArg (fun n => 2 ^ L < 2 * n)
    (congrArg Finset.card (@Finset.filter_congr_decidable _ (Finset.univ : Finset (Fin L → Bool)) _
      (fun u => Classical.propDecidable _) d)))

private theorem MajQuant_singleton_pred_iff (L : ℕ) (P : List Bool → Prop)
    [d : DecidablePred fun u : Fin L → Bool => P (List.ofFn u)] :
    MajQuant [L] P ↔
      2 ^ L < 2 * (@Finset.filter _ (fun u : Fin L → Bool =>
        P (List.ofFn u)) d Finset.univ).card := by
  classical
  rw [MajQuant_cons_iff]
  have hcard :
      (Finset.univ.filter fun u : Fin L → Bool => MajQuant [] fun w => P (List.ofFn u ++ w)).card =
      (@Finset.filter _ (fun u : Fin L → Bool => P (List.ofFn u)) d Finset.univ).card :=
    congrArg Finset.card (Finset.filter_congr fun u _ => by simp [MajQuant])
  rw [hcard]

/-- `MajQuant bs` depends only on the values of `P` on strings of exact length `bs.sum`. -/
theorem MajQuant_congr : ∀ {bs : List ℕ} {P Q : List Bool → Prop},
    (∀ w, w.length = bs.sum → (P w ↔ Q w)) → (MajQuant bs P ↔ MajQuant bs Q)
  | [], P, Q, h => h [] rfl
  | L :: bs, P, Q, h => by
    classical
    rw [MajQuant_cons_iff, MajQuant_cons_iff]
    rw [congrArg Finset.card (Finset.filter_congr fun u _ =>
      MajQuant_congr fun w hw => h (List.ofFn u ++ w) (by simp [hw]))]

/-- Monotonicity of `MajQuant bs` in the predicate `P`. -/
theorem MajQuant_mono : ∀ {bs : List ℕ} {P Q : List Bool → Prop},
    (∀ w, w.length = bs.sum → P w → Q w) → MajQuant bs P → MajQuant bs Q
  | [], P, Q, h, hP => h [] rfl hP
  | L :: bs, P, Q, h, hP => by
    classical
    rw [MajQuant_cons_iff] at hP ⊢
    have hcard :
        (Finset.univ.filter fun u : Fin L → Bool =>
          MajQuant bs fun w => P (List.ofFn u ++ w)).card ≤
        (Finset.univ.filter fun u : Fin L → Bool =>
          MajQuant bs fun w => Q (List.ofFn u ++ w)).card := by
      refine Finset.card_le_card fun u hu => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact MajQuant_mono (fun w hw hPw => h (List.ofFn u ++ w) (by simp [hw]) hPw) hu
    exact hP.trans_le (Nat.mul_le_mul_left 2 hcard)

/-- Block concatenation law: `MajQuant (bs₁ ++ bs₂)` splits cleanly into nested `MajQuant`. -/
theorem MajQuant_append : ∀ (bs₁ bs₂ : List ℕ) (P : List Bool → Prop),
    MajQuant (bs₁ ++ bs₂) P ↔ MajQuant bs₁ (fun u => MajQuant bs₂ (fun v => P (u ++ v)))
  | [], bs₂, P => by
    simp only [List.nil_append, MajQuant_nil]
  | L :: bs₁, bs₂, P => by
    classical
    simp only [List.cons_append]
    rw [MajQuant_cons_iff, MajQuant_cons_iff]
    rw [congrArg Finset.card (Finset.filter_congr fun u _ =>
      (MajQuant_append bs₁ bs₂ _).trans
        (MajQuant_congr fun v _ => MajQuant_congr fun w _ => by rw [← List.append_assoc]))]

/-- Single-block `MajQuant [L]` agrees identically with canonical `Cslib.Complexity.acceptCount`. -/
theorem MajQuant_singleton_iff {α : Type} (V : α × List Bool → Bool) (a : α) (L : ℕ) :
    MajQuant [L] (fun w => V (a, w) = true) ↔ 2 ^ L < 2 * acceptCount V a L := by
  rw [MajQuant_singleton_pred_iff]
  rfl

/-- **Prefix-truncation invariance:** enlarging a block from `L` to `L' ≥ L` and taking its
`L`-bit prefix preserves `MajQuant` identically. -/
theorem MajQuant_take_block {L L' : ℕ} (hL : L ≤ L') (bs : List ℕ) (P : List Bool → Prop) :
    MajQuant (L' :: bs) (fun w => P ((w.take L').take L ++ w.drop L')) ↔ MajQuant (L :: bs) P := by
  classical
  rw [MajQuant_cons_iff, MajQuant_cons_iff]
  have hcard :
      (Finset.univ.filter fun u : Fin L' → Bool =>
        MajQuant bs fun w =>
          P (((List.ofFn u ++ w).take L').take L ++ (List.ofFn u ++ w).drop L')).card =
      2 ^ (L' - L) * (Finset.univ.filter fun u : Fin L → Bool =>
        MajQuant bs fun w => P (List.ofFn u ++ w)).card := by
    rw [← Cslib.BitString.card_filter_take hL (fun u => MajQuant bs fun w => P (u ++ w))]
    exact congrArg Finset.card (Finset.filter_congr fun u _ => MajQuant_congr fun w _ => by
      rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn])
  rw [hcard, ← Nat.mul_left_comm]
  conv_lhs =>
    lhs
    rw [← Nat.sub_add_cancel hL, pow_add]
  exact Nat.mul_lt_mul_left (Nat.two_pow_pos (L' - L))

/-- Adding an unused dummy majority block of any length `L` preserves `MajQuant`. -/
theorem MajQuant_dummy_block (L : ℕ) (bs : List ℕ) (P : List Bool → Prop) :
    MajQuant (L :: bs) (fun w => P (w.drop L)) ↔ MajQuant bs P := by
  classical
  rw [MajQuant_cons_iff]
  have hcard :
      (Finset.univ.filter fun u : Fin L → Bool =>
        MajQuant bs fun w => P ((List.ofFn u ++ w).drop L)).card =
      (Finset.univ.filter fun _ : Fin L → Bool => MajQuant bs P).card :=
    congrArg Finset.card (Finset.filter_congr fun u _ => MajQuant_congr fun w _ => by
      rw [List.drop_left' List.length_ofFn])
  rw [hcard]
  by_cases hP : MajQuant bs P
  · have hall : (Finset.univ.filter fun _ : Fin L → Bool => MajQuant bs P) = Finset.univ := by
      ext u
      simp [hP]
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpos : 0 < 2 ^ L := Nat.two_pow_pos L
    exact iff_of_true (by omega) hP
  · have hemp : (Finset.univ.filter fun _ : Fin L → Bool => MajQuant bs P) = ∅ := by
      ext u
      simp [hP]
    rw [hemp, Finset.card_empty, mul_zero]
    exact iff_of_false (Nat.not_lt_zero _) hP

/-- **Conjunction via 1-bit majority:** `MajQuant [1]` of `(if bit then P else Q)` is `P ∧ Q`. -/
theorem MajQuant_and (P Q : Prop) :
    MajQuant [1] (fun w => if w.headD false then P else Q) ↔ P ∧ Q := by
  classical
  rw [MajQuant_singleton_pred_iff,
    Cslib.BitString.card_filter_ofFn_succ 0 (fun l => if l.headD false then P else Q)]
  simp only [List.headD_cons, ↓reduceIte, Bool.false_eq_true]
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma list_ofFn_eq_replicate_false_iff {L : ℕ} (u : Fin L → Bool) :
    List.ofFn u = List.replicate L false ↔ u = fun _ => false := by
  constructor
  · intro hu
    funext i
    have := congrArg (fun l => l[i.val]?) hu
    simpa [i.isLt] using this
  · rintro rfl
    apply List.ext_getElem <;> simp

/-- **Complementation of `MajQuant` with 2 extra bits:** negating a single `L`-bit strict majority
adds only `2` bits (`L + 2`) and zero extra quantifier levels. -/
theorem MajQuant_not_singleton (L : ℕ) (P : List Bool → Prop) :
    MajQuant [L + 2] (fun w =>
      match w with
      | b₁ :: b₂ :: u => if b₁ then (if b₂ then u = List.replicate L false else True) else ¬P u
      | _ => False) ↔ ¬MajQuant [L] P := by
  classical
  let G : List Bool → Prop := fun w =>
    match w with
    | b₁ :: b₂ :: u => if b₁ then (if b₂ then u = List.replicate L false else True) else ¬P u
    | _ => False
  rw [MajQuant_singleton_pred_iff, MajQuant_singleton_pred_iff]
  have hcard :
      (Finset.univ.filter fun f : Fin (L + 2) → Bool => G (List.ofFn f)).card =
      1 + 2 ^ L + 2 * (Finset.univ.filter fun u : Fin L → Bool => ¬P (List.ofFn u)).card := by
    rw [Cslib.BitString.card_filter_ofFn_succ (L + 1) G,
      Cslib.BitString.card_filter_ofFn_succ L (fun l => G (true :: l)),
      Cslib.BitString.card_filter_ofFn_succ L (fun l => G (false :: l))]
    have hzero : (Finset.univ.filter fun u : Fin L → Bool =>
        List.ofFn u = List.replicate L false).card = 1 := by
      have heq : (Finset.univ.filter fun u : Fin L → Bool =>
          List.ofFn u = List.replicate L false) = {fun _ => false} := by
        ext u
        simp [list_ofFn_eq_replicate_false_iff]
      rw [heq, Finset.card_singleton]
    simp only [G, ↓reduceIte, Bool.false_eq_true, Finset.filter_true, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hzero]
    omega
  have hcompl :
      (Finset.univ.filter fun u : Fin L → Bool => P (List.ofFn u)).card +
        (Finset.univ.filter fun u : Fin L → Bool => ¬P (List.ofFn u)).card = 2 ^ L := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ (L + 2) = 4 * 2 ^ L := by
    rw [pow_add]
    ring
  change 2 ^ (L + 2) <
    2 * (Finset.univ.filter fun f : Fin (L + 2) → Bool => G (List.ofFn f)).card ↔ _
  rw [hcard, hpow]
  omega

private lemma card_filter_ofBits_lt (b K : ℕ) (hK : K ≤ 2 ^ b) :
    (Finset.univ.filter fun u : Fin b → Bool => ofBits (List.ofFn u) < K).card = K := by
  have heq :
      (Finset.univ.filter fun u : Fin b → Bool => ofBits (List.ofFn u) < K).card =
      (Finset.univ.filter fun n : Fin (2 ^ b) => n.val < K).card :=
    Finset.card_equiv (Cslib.BitString.equivFin b) fun u => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ofBits_ofFn]
  rw [heq]
  have hbij : (Finset.univ.filter fun n : Fin (2 ^ b) => n.val < K).card =
      (Finset.range K).card := by
    refine Finset.card_bij (fun n _ => n.val)
      (fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)
      (fun _ _ _ _ h => Fin.ext h) fun m hm => ?_
    have hm' := Finset.mem_range.mp hm
    exact ⟨⟨m, hm'.trans_le hK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- **Bounded universal quantifier via one `MajQuant`:** `∀ i < B, Q i` (with `1 ≤ B ≤ 2 ^ b`)
is equivalent to a single `(b + 1)`-bit strict majority. -/
theorem MajQuant_forall_bounded {b B : ℕ} (hB1 : 1 ≤ B) (hB : B ≤ 2 ^ b) (Q : ℕ → Prop) :
    MajQuant [b + 1] (fun w =>
      match w with
      | s :: u => if s then ofBits u < 2 ^ b - B + 1 else (ofBits u < B ∧ Q (ofBits u))
      | [] => False) ↔ ∀ i < B, Q i := by
  classical
  let G : List Bool → Prop := fun w =>
    match w with
    | s :: u => if s then ofBits u < 2 ^ b - B + 1 else (ofBits u < B ∧ Q (ofBits u))
    | [] => False
  rw [MajQuant_singleton_pred_iff]
  change 2 ^ (b + 1) <
    2 * (Finset.univ.filter fun f : Fin (b + 1) → Bool => G (List.ofFn f)).card ↔ _
  rw [Cslib.BitString.card_filter_ofFn_succ b G]
  simp only [G, ↓reduceIte, Bool.false_eq_true,
    card_filter_ofBits_lt b (2 ^ b - B + 1) (by omega)]
  have hsub : (Finset.univ.filter fun u : Fin b → Bool =>
      ofBits (List.ofFn u) < B ∧ Q (ofBits (List.ofFn u))) ⊆
      (Finset.univ.filter fun u : Fin b → Bool => ofBits (List.ofFn u) < B) := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩
  have hle : (Finset.univ.filter fun u : Fin b → Bool =>
      ofBits (List.ofFn u) < B ∧ Q (ofBits (List.ofFn u))).card ≤ B :=
    (Finset.card_le_card hsub).trans_eq (card_filter_ofBits_lt b B hB)
  have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by
    rw [pow_succ]
    ring
  rw [hpow]
  constructor
  · intro hlt i hi
    have hcard_eq : (Finset.univ.filter fun u : Fin b → Bool =>
        ofBits (List.ofFn u) < B ∧ Q (ofBits (List.ofFn u))).card =
        (Finset.univ.filter fun u : Fin b → Bool => ofBits (List.ofFn u) < B).card := by
      rw [card_filter_ofBits_lt b B hB]
      omega
    have hset_eq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    let u := (Cslib.BitString.equivFin b).symm ⟨i, hi.trans_le hB⟩
    have hu_val : ofBits (List.ofFn u) = i := by
      rw [ofBits_ofFn]
      exact congrArg Fin.val ((Cslib.BitString.equivFin b).apply_symm_apply ⟨i, hi.trans_le hB⟩)
    have hmem : u ∈ Finset.univ.filter fun v : Fin b → Bool =>
        ofBits (List.ofFn v) < B ∧ Q (ofBits (List.ofFn v)) := by
      rw [hset_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hQ := (Finset.mem_filter.mp hmem).2.2
    rwa [hu_val] at hQ
  · intro hall
    have hset_eq : (Finset.univ.filter fun u : Fin b → Bool =>
        ofBits (List.ofFn u) < B ∧ Q (ofBits (List.ofFn u))) =
        (Finset.univ.filter fun u : Fin b → Bool => ofBits (List.ofFn u) < B) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      exact hall _
    rw [hset_eq, card_filter_ofBits_lt b B hB]
    omega

/-- **Existential quantifier via one `MajQuant`:** `∃ u, u.length = L ∧ Q u` is equivalent to a
single `(L + 1)`-bit strict majority using one selector bit (`if s then True else Q u`). -/
theorem MajQuant_exists (L : ℕ) (Q : List Bool → Prop) :
    MajQuant [L + 1] (fun w =>
      match w with
      | s :: u => if s then True else Q u
      | [] => False) ↔ ∃ u : List Bool, u.length = L ∧ Q u := by
  classical
  let G : List Bool → Prop := fun w =>
    match w with
    | s :: u => if s then True else Q u
    | [] => False
  rw [MajQuant_singleton_pred_iff]
  change 2 ^ (L + 1) <
    2 * (Finset.univ.filter fun f : Fin (L + 1) → Bool => G (List.ofFn f)).card ↔ _
  rw [Cslib.BitString.card_filter_ofFn_succ L G]
  simp only [G, ↓reduceIte, Bool.false_eq_true, Finset.filter_true, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by
    rw [pow_succ]
    ring
  have hcard_pos : 0 < (Finset.univ.filter fun u : Fin L → Bool => Q (List.ofFn u)).card ↔
      ∃ u : List Bool, u.length = L ∧ Q u := by
    rw [Finset.card_pos, Finset.filter_nonempty_iff]
    constructor
    · rintro ⟨u, -, hu⟩
      exact ⟨List.ofFn u, List.length_ofFn, hu⟩
    · rintro ⟨u, huL, hu⟩
      refine ⟨fun i => u[i.val]'(by omega), Finset.mem_univ _, ?_⟩
      have : List.ofFn (fun i : Fin L => u[i.val]'(by omega)) = u := by
        apply List.ext_getElem <;> simp [huL]
      rwa [this]
  rw [hpow, ← hcard_pos]
  omega

private lemma card_filter_lt_apply_eq_sum {L b : ℕ} (f : (Fin L → Bool) → ℕ)
    (hf : ∀ u, f u ≤ 2 ^ b) :
    (Finset.univ.filter fun r : Fin (L + b) → Bool =>
      ofBits ((List.ofFn r).drop L) <
        f (fun i => ((List.ofFn r).take L).getD i.val false)).card =
      ∑ u : Fin L → Bool, f u := by
  classical
  have hadd := Cslib.BitString.card_filter_ofFn_add L b
    (fun a c => ofBits c < f (fun i => a.getD i.val false))
  rw [hadd]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hu : (fun i : Fin L => (List.ofFn u).getD i.val false) = u := by
    funext i
    simp [List.getD_eq_getElem?_getD, i.isLt]
  rw [hu]
  exact card_filter_ofBits_lt b (f u) (hf u)

/-- **Weighted-sum threshold comparison via one `MajQuant`:** for any `f : (Fin L → Bool) → ℕ`
with `∀ u, f u ≤ 2 ^ b` and any threshold `K : ℕ`, `K ≤ ∑ u, f u` is equivalent to a single
`(L + b + 1)`-bit strict majority. -/
theorem MajQuant_threshold_sum {L b : ℕ} (f : (Fin L → Bool) → ℕ) (hf : ∀ u, f u ≤ 2 ^ b)
    (K : ℕ) :
    MajQuant [L + b + 1] (fun w =>
      match w with
      | s :: rest =>
        if K = 0 then True
        else if 2 ^ (L + b) < K then False
        else if s then ofBits rest < 2 ^ (L + b) - K + 1
        else ofBits (rest.drop L) < f (fun i => (rest.take L).getD i.val false)
      | [] => False) ↔ K ≤ ∑ u : Fin L → Bool, f u := by
  classical
  let G : List Bool → Prop := fun w =>
    match w with
    | s :: rest =>
      if K = 0 then True
      else if 2 ^ (L + b) < K then False
      else if s then ofBits rest < 2 ^ (L + b) - K + 1
      else ofBits (rest.drop L) < f (fun i => (rest.take L).getD i.val false)
    | [] => False
  rw [MajQuant_singleton_pred_iff]
  change 2 ^ (L + b + 1) <
    2 * (Finset.univ.filter fun g : Fin (L + b + 1) → Bool => G (List.ofFn g)).card ↔ _
  rw [Cslib.BitString.card_filter_ofFn_succ (L + b) G]
  have hsum_le : ∑ u : Fin L → Bool, f u ≤ 2 ^ (L + b) := by
    calc ∑ u : Fin L → Bool, f u ≤ ∑ _u : Fin L → Bool, 2 ^ b :=
          Finset.sum_le_sum fun u _ => hf u
      _ = 2 ^ L * 2 ^ b := by simp
      _ = 2 ^ (L + b) := (pow_add 2 L b).symm
  have hpow : 2 ^ (L + b + 1) = 2 * 2 ^ (L + b) := by
    rw [pow_succ]
    ring
  by_cases hK0 : K = 0
  · subst hK0
    simp only [G, ↓reduceIte, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, hpow]
    have := Nat.two_pow_pos (L + b)
    exact iff_of_true (by omega) (Nat.zero_le _)
  · by_cases hKbig : 2 ^ (L + b) < K
    · simp only [G, hK0, hKbig, ↓reduceIte, Finset.filter_false, Finset.card_empty,
        add_zero, mul_zero]
      exact ⟨fun h => absurd h (Nat.not_lt_zero _),
        fun h => absurd (h.trans hsum_le) (not_le.2 hKbig)⟩
    · simp only [G, hK0, hKbig, ↓reduceIte, Bool.false_eq_true]
      rw [card_filter_ofBits_lt (L + b) (2 ^ (L + b) - K + 1) (by omega),
        card_filter_lt_apply_eq_sum f hf, hpow]
      omega

/-! ### Section 2: `MajKTIME` definition, monotonicity, and `DTIME`/`PPTIME` equivalences -/

variable {α : Type} {enc : α ↪ List Bool}

/-- **`k`-level strict-majority time (`Maj_k TIME(t)`):**
* For `k = 0`, deterministic time `DTIME enc t`.
* For `k ≥ 1`, the problems `A` with a deterministic verifier `V : α × List Bool → Bool`
  computable in linear time and space on encoded pairs `(a, w)` and constants `c₁, c₂` such that
  for every block length `L ≥ c₁ * t (enc a).length + c₂`, `a ∈ A` iff
  `MajQuant (List.replicate k L) (fun w => V (a, w) = true)`. -/
def MajKTIME : ℕ → (α ↪ List Bool) → (ℕ → ℕ) → Set (Set α)
  | 0, enc, t => DTIME enc t
  | k + 1, enc, t =>
    {A | ∃ (V : α × List Bool → Bool) (c₁ c₂ : ℕ),
      ComputableInOWithOutput V (encProd enc encBits) encBool
        (fun x => (encProd enc encBits x).length)
        (fun x => (encProd enc encBits x).length) ∧
      ∀ a L, c₁ * t (enc a).length + c₂ ≤ L →
        (a ∈ A ↔ MajQuant (List.replicate (k + 1) L) fun w => V (a, w) = true)}

/-- Level `0` of `MajKTIME` is `DTIME`. -/
@[simp] theorem MajKTIME_zero_eq_DTIME (enc : α ↪ List Bool) (t : ℕ → ℕ) :
    MajKTIME 0 enc t = DTIME enc t := by
  unfold MajKTIME
  rfl

/-- Membership characterization for `MajKTIME (k + 1)` via a linear-time verifier. -/
theorem mem_MajKTIME_succ_iff {k : ℕ} {A : Set α} {t : ℕ → ℕ} :
    A ∈ MajKTIME (k + 1) enc t ↔
      ∃ (V : α × List Bool → Bool) (c₁ c₂ : ℕ),
        ComputableInOWithOutput V (encProd enc encBits) encBool
          (fun x => (encProd enc encBits x).length)
          (fun x => (encProd enc encBits x).length) ∧
        ∀ a L, c₁ * t (enc a).length + c₂ ≤ L →
          (a ∈ A ↔ MajQuant (List.replicate (k + 1) L) fun w => V (a, w) = true) :=
  Iff.rfl

/-- `MajKTIME` absorbs constant factors and additive constants in the time bound. -/
theorem MajKTIME_mono_of_le_mul_add {k : ℕ} {t₁ t₂ : ℕ → ℕ} {C : ℕ}
    (h : ∀ n, t₁ n ≤ C * t₂ n + C) : MajKTIME k enc t₁ ⊆ MajKTIME k enc t₂ := by
  cases k with
  | zero => exact DTIME_mono_of_le_mul_add h
  | succ k =>
    rintro A ⟨V, c₁, c₂, hV, hA⟩
    refine ⟨V, c₁ * C, c₁ * C + c₂, hV, fun a L hL => hA a L ?_⟩
    have h1 := Nat.mul_le_mul_left c₁ (h (enc a).length)
    rw [Nat.mul_add, ← Nat.mul_assoc] at h1
    omega

/-- `MajKTIME` is monotone in the time bound. -/
theorem MajKTIME_mono {k : ℕ} {t₁ t₂ : ℕ → ℕ} (h : ∀ n, t₁ n ≤ t₂ n) :
    MajKTIME k enc t₁ ⊆ MajKTIME k enc t₂ :=
  MajKTIME_mono_of_le_mul_add (C := 1) fun n => by
    have := h n
    omega

/-- **Verifier lifting for `MajKTIME`:** if `V` is computable in time `T` and space `S` and `T` is
linear in `|encProd enc encBits (a, w)|` whenever `w.length = (k + 1) * L` for
`L ≥ c₁ * t |enc a| + c₂`, then `A ∈ MajKTIME (k + 1) enc t`. -/
theorem mem_MajKTIME_of_time_le {k : ℕ} {A : Set α} {t : ℕ → ℕ}
    {V : α × List Bool → Bool} {T S : α × List Bool → ℕ} {c₁ c₂ K : ℕ}
    (hV : ComputableInOWithOutput V (encProd enc encBits) encBool T S)
    (hT : ∀ a L, c₁ * t (enc a).length + c₂ ≤ L → ∀ w : List Bool, w.length = (k + 1) * L →
      T (a, w) ≤ K * (encProd enc encBits (a, w)).length + K)
    (hA : ∀ a L, c₁ * t (enc a).length + c₂ ≤ L →
      (a ∈ A ↔ MajQuant (List.replicate (k + 1) L) fun w => V (a, w) = true)) :
    A ∈ MajKTIME (k + 1) enc t := by
  obtain ⟨g, hg, hgV⟩ := hV.exists_linear_eq_of_time_le K
  refine ⟨g, c₁, c₂, hg, fun a L hL => (hA a L hL).trans ?_⟩
  refine MajQuant_congr fun w hw => ?_
  have hwlen : w.length = (k + 1) * L := by simpa [List.sum_replicate] using hw
  rw [hgV (a, w) (hT a L hL w hwlen)]

private theorem decidesByMajorityInTime_at_ge {m : ℕ} {State : Type}
    {machine : MultiTapePTM m Bool State} {A : Set α} {t : α → ℕ}
    (hA : machine.DecidesByMajorityInTime enc A t) (a : α) {L : ℕ} (hL : t a ≤ L) :
    a ∈ A ↔ 2 ^ L < 2 * acceptCount
      (fun p : α × List Bool => decide (machine.runClosedCoins p.2 (enc p.1) = [true])) a L := by
  obtain ⟨hhalt, hmem⟩ := hA a
  have hmem' : a ∈ A ↔ 1 / 2 < ProbComp.eval (machine.runClosed L (enc a)) [true] := by
    rwa [machine.eval_runClosed_eq_of_halted (enc a) hL hhalt]
  rw [hmem', one_div, machine.half_lt_eval_runClosed_apply_iff (enc a) L]
  rfl

/-- **Deterministic time embeds into `PPTIME`.** -/
theorem DTIME_subset_PPTIME {t : ℕ → ℕ} :
    DTIME enc t ⊆ PPTIME enc t := by
  intro A hA
  obtain ⟨c, ⟨m, State, _, tm, htm⟩, -⟩ := computableInO_indicator_of_mem_DTIME hA
  refine ⟨c, c, m, State, inferInstance, MultiTapePTM.ofDeterministic tm, fun a => ?_⟩
  obtain ⟨hhalt, hout⟩ := (htm a).runFrom_of_le (J := c * t (enc a).length + c)
    (by dsimp only; rw [Nat.mul_add, Nat.mul_one])
  refine ⟨fun final hfinal => ?_, ?_⟩
  · rw [MultiTapePTM.eval_runClosedConfigFrom_ofDeterministic, PMF.mem_support_pure_iff] at hfinal
    exact hfinal ▸ hhalt
  · rw [MultiTapePTM.eval_runClosed_ofDeterministic, hout, PMF.pure_apply, encBool_apply]
    by_cases ha : a ∈ A
    · have hind : MultiTapeTM.indicator A a = true := by simp [MultiTapeTM.indicator, ha]
      rw [hind, ite_eq_left rfl]
      refine iff_of_true ha ?_
      rw [one_div, ENNReal.inv_lt_one]
      exact ENNReal.one_lt_two
    · have hind : MultiTapeTM.indicator A a = false := by simp [MultiTapeTM.indicator, ha]
      rw [hind, ite_eq_right (by decide)]
      exact iff_of_false ha (not_lt.2 zero_le)

/-- **Canonical `PPTIME` embeds unconditionally into `MajKTIME 1`** for every time bound `t`. -/
theorem PPTIME_subset_MajKTIME_one {t : ℕ → ℕ} :
    PPTIME enc t ⊆ MajKTIME 1 enc t := by
  rintro A ⟨c₁, c₂, m, State, _, machine, hA⟩
  let V : α × List Bool → Bool := fun p => decide (machine.runClosedCoins p.2 (enc p.1) = [true])
  refine ⟨V, c₁, c₂, MultiTapePTM.computableInO_decide_runClosedCoins machine, fun a L hL => ?_⟩
  change a ∈ A ↔ MajQuant [L] fun w => V (a, w) = true
  rw [MajQuant_singleton_iff V a L]
  exact decidesByMajorityInTime_at_ge hA a hL

private theorem MajKTIME_one_subset_PPTIME {t : ℕ → ℕ} (ht : TimeConstructible t)
    (hn : ∀ n, n ≤ t n) :
    MajKTIME 1 enc t ⊆ PPTIME enc t := by
  rintro A ⟨V, c₁, c₂, hV, hA⟩
  let c := c₁ + c₂
  have hL_bits :
    ComputableInOWithOutput (fun a : α => c * 2 ^ Nat.size (t (enc a).length)) enc encUnary
      (fun a => t (enc a).length) (fun a => t (enc a).length) := by
    have hclock := (ht.computableInO_unaryClock c).of_enc_eq
      (g := fun x : List Bool => c * 2 ^ Nat.size (t x.length)) (encC := encUnary) fun _ => rfl
    have hcomp :=
      hclock.comp (ComputableInOWithOutput.of_eq (f := fun a : α => enc a) (encIn := enc)
      (encMid := encBits) fun _ => rfl)
    refine hcomp.mono 2 (fun a => ?_) (fun a => ?_)
    · have := hn (enc a).length
      omega
    · have := hn (enc a).length
      omega
  have hbound (n : ℕ) : c₁ * t n + c₂ ≤ c * 2 ^ Nat.size (t n) ∧
      c * 2 ^ Nat.size (t n) ≤ 2 * c * t n + c := by
    have h1 := Nat.mul_le_mul_left c (Nat.succ_le_of_lt (Nat.lt_size_self (t n)))
    have h2 := Nat.mul_le_mul_left c (Nat.two_pow_size_le (t n))
    dsimp only [c] at h1 h2 ⊢
    constructor <;> nlinarith
  obtain ⟨k₁, k₂, m, State, _, machine, hmachine⟩ := exists_machine_sampleVerify
    (t := t) (C := 2 * c + 5) hL_bits hV fun a w hw => by
      have hlen : (encProd enc encBits (a, w)).length = 2 * (enc a).length + 1 + w.length := by
        rw [length_encProd, encBits_apply]
      have hna := hn (enc a).length
      have hba := (hbound (enc a).length).2
      rw [hlen, hw]
      nlinarith
  refine ⟨k₁, k₂, m, State, inferInstance, machine, fun a => ?_⟩
  obtain ⟨hhalt, heval⟩ := hmachine a
  refine ⟨hhalt, ?_⟩
  have hAa := hA a _ (hbound (enc a).length).1
  change a ∈ A ↔ MajQuant [c * 2 ^ Nat.size (t (enc a).length)] fun w => V (a, w) = true at hAa
  rw [hAa, MajQuant_singleton_iff V a _, heval]
  have happly :
      (((BitString.uniformList (c * 2 ^ Nat.size (t (enc a).length))).map fun w => [V (a, w)])
        [true]) =
      (acceptCount V a (c * 2 ^ Nat.size (t (enc a).length)) : ℝ≥0∞) /
        2 ^ (c * 2 ^ Nat.size (t (enc a).length)) := by
    rw [BitString.uniformList_map_apply]
    simp [acceptCount]
  rw [happly, one_div, ENNReal.lt_div_iff_mul_lt (by simp) (by simp), ← ENNReal.div_eq_inv_mul,
    ENNReal.div_lt_iff (by simp) (by simp), mul_comm (acceptCount _ _ _ : ℝ≥0∞) 2]
  exact_mod_cast Iff.rfl

/-- **Exact level-1 equivalence:** for every time-constructible `t` with `∀ n, n ≤ t n`,
`MajKTIME 1 enc t = PPTIME enc t`. -/
theorem MajKTIME_one_eq_PPTIME {t : ℕ → ℕ} (ht : TimeConstructible t) (hn : ∀ n, n ≤ t n) :
    MajKTIME 1 enc t = PPTIME enc t :=
  Set.Subset.antisymm (MajKTIME_one_subset_PPTIME ht hn) PPTIME_subset_MajKTIME_one

/-! ### Section 3: Linear-time length division, level inclusion, and slowdown -/

private theorem computableInO_bitsTake :
    ComputableInOWithOutput (fun p : List Bool × ℕ => p.1.take p.2)
      (encProd encBits encUnary) encBits
      (fun p => (encProd encBits encUnary p).length)
      (fun p => (encProd encBits encUnary p).length) :=
  ComputableInOWithOutput.of_linear ComputableInDegree.bitsTake

private theorem computableInO_bitsDrop :
    ComputableInOWithOutput (fun p : List Bool × ℕ => p.1.drop p.2)
      (encProd encBits encUnary) encBits
      (fun p => (encProd encBits encUnary p).length)
      (fun p => (encProd encBits encUnary p).length) :=
  ComputableInOWithOutput.of_linear ComputableInDegree.bitsDrop

/-- Truncating `m` concatenated blocks of length `M` to their `L`-bit prefixes (`m * L` bits). -/
private def takePrefixBlocks : ℕ → ℕ → ℕ → List Bool → List Bool
  | 0, _, _, _ => []
  | m + 1, M, L, w => (w.take M).take L ++ takePrefixBlocks m M L (w.drop M)

private lemma takePrefixBlocks_length_le : ∀ (j M L : ℕ) (w : List Bool),
    (takePrefixBlocks j M L w).length ≤ j * w.length
  | 0, _, _, _ => by simp [takePrefixBlocks]
  | j + 1, M, L, w => by
    simp only [takePrefixBlocks, List.length_append]
    have h1 : ((w.take M).take L).length ≤ w.length := by
      simp only [List.length_take]
      omega
    have h2 : (takePrefixBlocks j M L (w.drop M)).length ≤ j * w.length :=
      (takePrefixBlocks_length_le j M L (w.drop M)).trans
        (Nat.mul_le_mul_left j (by rw [List.length_drop]; omega))
    rw [Nat.succ_mul]
    omega

private lemma takePrefixBlocks_length_eq {M L : ℕ} (hLM : L ≤ M) :
    ∀ (j : ℕ) (w : List Bool), w.length = j * M → (takePrefixBlocks j M L w).length = j * L
  | 0, _, _ => by simp [takePrefixBlocks]
  | j + 1, w, hw => by
    simp only [takePrefixBlocks, List.length_append]
    have hwge : M ≤ w.length := by
      rw [hw, Nat.succ_mul]
      omega
    have h1 : ((w.take M).take L).length = L := by
      simp only [List.length_take]
      omega
    have h2 := takePrefixBlocks_length_eq hLM j (w.drop M)
      (by rw [List.length_drop, hw, Nat.succ_mul]; omega)
    rw [h1, h2, Nat.succ_mul]
    omega

private lemma takePrefixBlocks_append_left {M L : ℕ} :
    ∀ (j : ℕ) (a b : List Bool), a.length = j * M →
      takePrefixBlocks j M L (a ++ b) = takePrefixBlocks j M L a
  | 0, _, _, _ => rfl
  | j + 1, a, b, ha => by
    simp only [takePrefixBlocks]
    have ha_ge : M ≤ a.length := by
      rw [ha, Nat.succ_mul]
      omega
    rw [List.take_append_of_le_length ha_ge, List.drop_append_of_le_length ha_ge,
      takePrefixBlocks_append_left j (a.drop M) b
        (by rw [List.length_drop, ha, Nat.succ_mul]; omega)]

private lemma computableInO_takePrefixBlocks_cut
    {f : List Bool × ℕ → List Bool}
    (hf : ComputableInOWithOutput f (encProd encBits encUnary) encBits
      (fun p => (encProd encBits encUnary p).length)
      (fun p => (encProd encBits encUnary p).length))
    {g : (ℕ × ℕ) × List Bool → List Bool} {h : (ℕ × ℕ) × List Bool → ℕ}
    (hg : ComputableInOWithOutput g (encProd (encProd encUnary encUnary) encBits) encBits
      (fun q => (encProd (encProd encUnary encUnary) encBits q).length)
      (fun q => (encProd (encProd encUnary encUnary) encBits q).length))
    (hh : ComputableInOWithOutput h (encProd (encProd encUnary encUnary) encBits) encUnary
      (fun q => (encProd (encProd encUnary encUnary) encBits q).length)
      (fun q => (encProd (encProd encUnary encUnary) encBits q).length))
    (hg_len : ∀ q, (g q).length ≤ q.2.length)
    (hh_len : ∀ q, h q ≤ q.1.1 + q.1.2) :
    ComputableInOWithOutput (fun q => f (g q, h q))
      (encProd (encProd encUnary encUnary) encBits) encBits
      (fun q => (encProd (encProd encUnary encUnary) encBits q).length)
      (fun q => (encProd (encProd encUnary encUnary) encBits q).length) := by
  refine (hf.comp (hg.prod hh)).mono 8 (fun q => ?_) (fun q => ?_) <;>
    · have := hg_len q
      have := hh_len q
      enc_len [Function.comp_apply]

private lemma computableInO_takePrefixBlocks (m : ℕ) :
    ComputableInOWithOutput (fun q : (ℕ × ℕ) × List Bool => takePrefixBlocks m q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encBits) encBits
      (fun q => (encProd (encProd encUnary encUnary) encBits q).length)
      (fun q => (encProd (encProd encUnary encUnary) encBits q).length) := by
  induction m with
  | zero =>
    exact (ComputableInOWithOutput.const (encIn := encProd (encProd encUnary encUnary) encBits)
      (encMid := encBits) ([] : List Bool)).mono 1 (fun _ => by omega) fun _ => by omega
  | succ m ih =>
    have hML := ComputableInOWithOutput.fst (encProd encUnary encUnary) encBits
    have hM := (ComputableInOWithOutput.fst encUnary encUnary).comp_linear hML
    have hL := (ComputableInOWithOutput.snd encUnary encUnary).comp_linear hML
    have hw := ComputableInOWithOutput.snd (encProd encUnary encUnary) encBits
    have htakeM := computableInO_takePrefixBlocks_cut computableInO_bitsTake hw hM
      (fun _ => le_rfl) fun q => Nat.le_add_right q.1.1 q.1.2
    have hhead := computableInO_takePrefixBlocks_cut computableInO_bitsTake htakeM hL
      (fun q => by rw [List.length_take]; exact Nat.min_le_right _ _)
      fun q => Nat.le_add_left q.1.2 q.1.1
    have hdropM := computableInO_takePrefixBlocks_cut computableInO_bitsDrop hw hM
      (fun _ => le_rfl) fun q => Nat.le_add_right q.1.1 q.1.2
    have htail : ComputableInOWithOutput
        (fun q : (ℕ × ℕ) × List Bool => takePrefixBlocks m q.1.1 q.1.2 (q.2.drop q.1.1))
        (encProd (encProd encUnary encUnary) encBits) encBits
        (fun q => (encProd (encProd encUnary encUnary) encBits q).length)
        (fun q => (encProd (encProd encUnary encUnary) encBits q).length) := by
      refine (ih.comp (hML.prod hdropM)).mono 8 (fun q => ?_) (fun q => ?_) <;>
        · have : (q.2.drop q.1.1).length ≤ q.2.length := by
            rw [List.length_drop]
            omega
          enc_len [Function.comp_apply]
    exact (ComputableInOWithOutput.bitsAppend' hhead htail).mono 2
      (fun _ => by enc_len) fun _ => by enc_len

private lemma MajQuant_takePrefixBlocks : ∀ (m : ℕ) {L M : ℕ} (_hLM : L ≤ M) (P : List Bool → Prop),
    MajQuant (List.replicate m M) (fun w => P (takePrefixBlocks m M L w)) ↔
      MajQuant (List.replicate m L) P
  | 0, _, _, _, P => Iff.rfl
  | m + 1, L, M, hLM, P => by
    classical
    simp only [List.replicate_succ]
    have hstep :
        MajQuant (M :: List.replicate m M) (fun w => P (takePrefixBlocks (m + 1) M L w)) ↔
        MajQuant (L :: List.replicate m M)
          (fun w => P (w.take L ++ takePrefixBlocks m M L (w.drop L))) := by
      have h1 := MajQuant_take_block hLM (List.replicate m M)
        (fun w => P (w.take L ++ takePrefixBlocks m M L (w.drop L)))
      refine (MajQuant_congr fun w hw => ?_).trans h1
      have hlen : ((w.take M).take L).length = L := by
        simp only [List.length_take, List.sum_cons, List.sum_replicate, smul_eq_mul] at hw ⊢
        omega
      rw [List.take_left' hlen, List.drop_left' hlen]
      rfl
    rw [hstep, MajQuant_cons_iff, MajQuant_cons_iff]
    rw [congrArg Finset.card (Finset.filter_congr fun u _ =>
      (MajQuant_congr fun w _ => by
        rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]).trans
      (MajQuant_takePrefixBlocks m hLM (fun w => P (List.ofFn u ++ w))))]

/-- **Hierarchy inclusion:** `MajKTIME k enc t ⊆ MajKTIME (k + 1) enc t`. -/
theorem MajKTIME_subset_succ {k : ℕ} {t : ℕ → ℕ} :
    MajKTIME k enc t ⊆ MajKTIME (k + 1) enc t := by
  cases k with
  | zero =>
    intro A hA
    exact PPTIME_subset_MajKTIME_one (DTIME_subset_PPTIME hA)
  | succ k =>
    rintro A ⟨V, c₁, c₂, hV, hA⟩
    let encIn := encProd enc encBits
    have ha := ComputableInOWithOutput.fst enc encBits
    have hw := ComputableInOWithOutput.snd enc encBits
    have hdiv := (ComputableInOWithOutput.bitsLengthDivConst (k := k + 2) (by omega)).comp hw
    have hdrop : ComputableInOWithOutput (fun p : α × List Bool => p.2.drop (p.2.length / (k + 2)))
        encIn encBits (fun p => (encIn p).length) (fun p => (encIn p).length) := by
      refine (computableInO_bitsDrop.comp (hw.prod hdiv)).mono 8 (fun p => ?_) (fun p => ?_) <;>
        · have : p.2.length / (k + 2) ≤ p.2.length := Nat.div_le_self _ _
          dsimp only [encIn]
          enc_len [Function.comp_apply]
    have hV' :
      ComputableInOWithOutput (fun p : α × List Bool => V (p.1, p.2.drop (p.2.length / (k + 2))))
        encIn encBool (fun p => (encIn p).length) (fun p => (encIn p).length) := by
      refine (hV.comp (ha.prod hdrop)).mono 8 (fun p => ?_) (fun p => ?_) <;>
        · have : (p.2.drop (p.2.length / (k + 2))).length ≤ p.2.length := by
            rw [List.length_drop]
            exact Nat.sub_le _ _
          dsimp only [encIn]
          enc_len
    refine ⟨_, c₁, c₂, hV', fun a L hL => ?_⟩
    rw [hA a L hL, List.replicate_succ]
    refine (MajQuant_dummy_block L (List.replicate (k + 1) L)
      (fun w => V (a, w) = true)).symm.trans ?_
    refine MajQuant_congr fun w hw => ?_
    have hwlen : w.length = (k + 2) * L := by
      simp only [List.sum_cons, List.sum_replicate, smul_eq_mul] at hw
      have : (k + 1) * L + L = (k + 2) * L := by ring
      omega
    rw [show w.length / (k + 2) = L by rw [hwlen, Nat.mul_div_right _ (by omega)]]

private theorem computableInO_mulConstUnary (k : ℕ) :
    ComputableInOWithOutput (fun n : ℕ => k * n) encUnary encUnary id id := by
  induction k with
  | zero =>
    have h0 : ComputableInOWithOutput (fun n : ℕ => 0 * n) encUnary encUnary
        (fun n => (encUnary n).length) (fun n => (encUnary n).length) :=
      (ComputableInOWithOutput.const (encIn := encUnary) (encMid := encUnary) 0).of_enc_eq
        fun n => by simp
    exact h0.mono 1 (fun n => by simp [encUnary_apply]) fun n => by simp [encUnary_apply]
  | succ j ih =>
    have h1 :
      ComputableInOWithOutput (fun n : ℕ => List.replicate (j * n) true) encUnary encBits id id :=
      ih.of_enc_eq fun _ => rfl
    have h2 : ComputableInOWithOutput (fun n : ℕ => List.replicate n true) encUnary encBits id id :=
      (ComputableInOWithOutput.of_eq (encIn := encUnary) (encMid := encBits) fun _ => rfl).mono 1
        (fun n => by simp [encUnary_apply]) fun n => by simp [encUnary_apply]
    have hadd := (ComputableInOWithOutput.bitsAppend' h1 h2).of_enc_eq (g := fun n => (j + 1) * n)
      (encC := encUnary) fun n => by
        simp only [encUnary_apply, encBits_apply, Nat.succ_mul, List.replicate_add]
    refine hadd.mono 2 (fun n => ?_) (fun n => ?_) <;>
      · simp only [id_eq]
        omega

private def slowdownBlkLen (k : ℕ) (z : List Bool) : ℕ :=
  if k = 0 then (dropDelimited z).length else (dropDelimited z).length / k

private def slowdownInnerPrefix (k : ℕ) (z : List Bool) : List Bool :=
  if k = 0 then [] else dropDelimited z

private lemma slowdownBlkLen_le (k : ℕ) (z : List Bool) : slowdownBlkLen k z ≤ z.length := by
  dsimp only [slowdownBlkLen]
  split_ifs
  · exact length_dropDelimited_le z
  · exact (Nat.div_le_self _ _).trans (length_dropDelimited_le z)

private lemma slowdownInnerPrefix_length_le (k : ℕ) (z : List Bool) :
    (slowdownInnerPrefix k z).length ≤ z.length := by
  dsimp only [slowdownInnerPrefix]
  split_ifs
  · simp
  · exact length_dropDelimited_le z

private lemma computableInO_slowdown_inner_parts (k : ℕ) :
    let encIn := encProd encBits encBits
    ComputableInOWithOutput (fun p : List Bool × List Bool => slowdownBlkLen k p.1) encIn encUnary
      (fun p => (encIn p).length) (fun p => (encIn p).length) ∧
    ComputableInOWithOutput
      (fun p : List Bool × List Bool => slowdownInnerPrefix k p.1) encIn encBits
      (fun p => (encIn p).length) (fun p => (encIn p).length) := by
  intro encIn
  have hz := ComputableInOWithOutput.fst encBits encBits
  have hdropF : ComputableInOWithOutput (fun p : List Bool × List Bool => dropDelimited p.1)
      encIn encBits (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ((ComputableInOWithOutput.dropDelimited'
      (ComputableInOWithOutput.of_eq (encIn := encBits) (encMid := encBits)
      fun _ => rfl)).comp hz).mono 4 (fun _ => by enc_len [encIn]) fun _ => by enc_len [encIn]
  refine ⟨?_, ?_⟩
  · by_cases hk0 : k = 0
    · have heq : (fun p : List Bool × List Bool => slowdownBlkLen k p.1) =
          fun p => (dropDelimited p.1).length := funext fun _ => by simp [slowdownBlkLen, hk0]
      rw [heq]
      exact ComputableInOWithOutput.bitsLengthUnary' hdropF
    · have heq : (fun p : List Bool × List Bool => slowdownBlkLen k p.1) =
          fun p => (dropDelimited p.1).length / k := funext fun _ => by simp [slowdownBlkLen, hk0]
      rw [heq]
      refine
        ((ComputableInOWithOutput.bitsLengthDivConst (Nat.pos_of_ne_zero hk0)).comp hdropF).mono 4
        (fun p => ?_) (fun p => ?_) <;>
        · have := length_dropDelimited_le p.1
          enc_len [encIn]
  · by_cases hk0 : k = 0
    · have heq : (fun p : List Bool × List Bool => slowdownInnerPrefix k p.1) = fun _ => [] :=
        funext fun _ => by simp [slowdownInnerPrefix, hk0]
      rw [heq]
      exact
        (ComputableInOWithOutput.const (encIn := encIn) (encMid := encBits) ([] : List Bool)).mono 1
        (fun _ => by omega) fun _ => by omega
    · have heq : (fun p : List Bool × List Bool => slowdownInnerPrefix k p.1) =
          fun p => dropDelimited p.1 := funext fun _ => by simp [slowdownInnerPrefix, hk0]
      rw [heq]
      exact hdropF

private lemma slowdown_inner_mem_MajKTIME_two (k : ℕ) {V : List Bool × List Bool → Bool}
    (hV : ComputableInOWithOutput V (encProd encBits encBits) encBool
      (fun x => (encProd encBits encBits x).length)
      (fun x => (encProd encBits encBits x).length)) :
    {z : List Bool | MajQuant [slowdownBlkLen k z, slowdownBlkLen k z]
      fun v => V (undelimit z, slowdownInnerPrefix k z ++ v) = true} ∈
      MajKTIME 2 encBits id := by
  let encIn := encProd encBits encBits
  have hz := ComputableInOWithOutput.fst encBits encBits
  have hw := ComputableInOWithOutput.snd encBits encBits
  obtain ⟨hblkLen, hpref⟩ := computableInO_slowdown_inner_parts k
  have hunf : ComputableInOWithOutput (fun p : List Bool × List Bool => undelimit p.1) encIn encBits
      (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ((ComputableInOWithOutput.undelimit'
      (ComputableInOWithOutput.of_eq (encIn := encBits) (encMid := encBits)
      fun _ => rfl)).comp hz).mono 4 (fun _ => by enc_len [encIn]) fun _ => by enc_len [encIn]
  have hhalfW :
    ComputableInOWithOutput (fun p : List Bool × List Bool => p.2.length / 2) encIn encUnary
      (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ((ComputableInOWithOutput.bitsLengthDivConst (k := 2) (by omega)).comp hw).mono 4
      (fun _ => by enc_len [encIn]) fun _ => by enc_len [encIn]
  have htrunc : ComputableInOWithOutput
      (fun p : List Bool × List Bool =>
        takePrefixBlocks 2 (p.2.length / 2) (slowdownBlkLen k p.1) p.2)
      encIn encBits (fun p => (encIn p).length) (fun p => (encIn p).length) := by
    refine ((computableInO_takePrefixBlocks 2).comp ((hhalfW.prod hblkLen).prod hw)).mono 16
      (fun p => ?_) (fun p => ?_) <;>
      · have h1 : p.2.length / 2 ≤ p.2.length := Nat.div_le_self _ _
        have h2 := slowdownBlkLen_le k p.1
        enc_len [encIn]
  have hcat : ComputableInOWithOutput
      (fun p : List Bool × List Bool =>
        slowdownInnerPrefix k p.1 ++
          takePrefixBlocks 2 (p.2.length / 2) (slowdownBlkLen k p.1) p.2)
      encIn encBits (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    (ComputableInOWithOutput.bitsAppend' hpref htrunc).mono 2
      (fun _ => by dsimp only [encIn]; omega) fun _ => by dsimp only [encIn]; omega
  have hV' : ComputableInOWithOutput
      (fun p : List Bool × List Bool =>
        V (undelimit p.1, slowdownInnerPrefix k p.1 ++
          takePrefixBlocks 2 (p.2.length / 2) (slowdownBlkLen k p.1) p.2))
      encIn encBool (fun p => (encIn p).length) (fun p => (encIn p).length) := by
    refine (hV.comp (hunf.prod hcat)).mono 8 (fun p => ?_) (fun p => ?_) <;>
      · have h0 := length_undelimit_le p.1
        have h1 := slowdownInnerPrefix_length_le k p.1
        have h2 := takePrefixBlocks_length_le 2 (p.2.length / 2) (slowdownBlkLen k p.1) p.2
        dsimp only [encIn]
        enc_len
  refine ⟨_, 1, 0, hV', fun z M hM => ?_⟩
  simp only [encBits_apply, id_eq, one_mul, Nat.add_zero] at hM
  have hblk_le : slowdownBlkLen k z ≤ M := (slowdownBlkLen_le k z).trans hM
  change MajQuant [slowdownBlkLen k z, slowdownBlkLen k z]
    (fun v => V (undelimit z, slowdownInnerPrefix k z ++ v) = true) ↔ _
  rw [show ([slowdownBlkLen k z, slowdownBlkLen k z] : List ℕ) =
      List.replicate 2 (slowdownBlkLen k z) from rfl,
    ← MajQuant_takePrefixBlocks 2 hblk_le
      (fun v => V (undelimit z, slowdownInnerPrefix k z ++ v) = true)]
  refine MajQuant_congr fun w hw => ?_
  have hwlen : w.length = 2 * M := by
    simp only [List.sum_replicate, smul_eq_mul] at hw
    exact hw
  rw [show w.length / 2 = M by rw [hwlen]; omega]

private def slowdownMkZ (k : ℕ) (L₀ : List Bool → ℕ) (p : List Bool × List Bool) : List Bool :=
  delimit p.1 ++
    (if k = 0 then List.replicate (L₀ p.1) true
     else takePrefixBlocks k (p.2.length / (k + 1)) (L₀ p.1) p.2)

private lemma computableInO_slowdown_blkDiv (k : ℕ) (t : ℕ → ℕ) :
    ComputableInOWithOutput (fun p : List Bool × List Bool => p.2.length / (k + 1))
      (encProd encBits encBits) encUnary
      (fun p => p.1.length + t p.1.length + p.2.length)
      (fun p => p.1.length + t p.1.length + p.2.length) :=
  ((ComputableInOWithOutput.bitsLengthDivConst (k := k + 1) (by omega)).comp
    (ComputableInOWithOutput.snd encBits encBits)).mono 4
    (fun _ => by enc_len) fun _ => by enc_len

private lemma computableInO_slowdownMkZ (k c : ℕ) {t : ℕ → ℕ} {L₀ : List Bool → ℕ}
    (hL₀_bound : ∀ y, L₀ y ≤ 2 * c * t y.length + c)
    (hL₀_inO :
      ComputableInOWithOutput L₀ encBits encUnary (fun y => t y.length) (fun y => t y.length)) :
    ComputableInOWithOutput (slowdownMkZ k L₀) (encProd encBits encBits) encBits
      (fun p => p.1.length + t p.1.length + p.2.length)
      (fun p => p.1.length + t p.1.length + p.2.length) := by
  let encIn := encProd encBits encBits
  have hy := ComputableInOWithOutput.fst encBits encBits
  have hw := ComputableInOWithOutput.snd encBits encBits
  have hLnew := computableInO_slowdown_blkDiv k t
  have hL₀_p : ComputableInOWithOutput (fun p : List Bool × List Bool => L₀ p.1) encIn encUnary
      (fun p => p.1.length + t p.1.length + p.2.length)
      (fun p => p.1.length + t p.1.length + p.2.length) :=
    (hL₀_inO.comp hy).mono 4 (fun _ => by enc_len [encIn]) fun _ => by enc_len [encIn]
  have htail : ComputableInOWithOutput
      (fun p : List Bool × List Bool =>
        if k = 0 then List.replicate (L₀ p.1) true
        else takePrefixBlocks k (p.2.length / (k + 1)) (L₀ p.1) p.2)
      encIn encBits (fun p => p.1.length + t p.1.length + p.2.length)
      (fun p => p.1.length + t p.1.length + p.2.length) := by
    by_cases hk0 : k = 0
    · have heq : (fun p : List Bool × List Bool =>
          if k = 0 then List.replicate (L₀ p.1) true
          else takePrefixBlocks k (p.2.length / (k + 1)) (L₀ p.1) p.2) =
          fun p => List.replicate (L₀ p.1) true := funext fun _ => by simp [hk0]
      rw [heq]
      exact hL₀_p.of_enc_eq fun p => by simp [encUnary_apply, encBits_apply]
    · have heq : (fun p : List Bool × List Bool =>
          if k = 0 then List.replicate (L₀ p.1) true
          else takePrefixBlocks k (p.2.length / (k + 1)) (L₀ p.1) p.2) =
          fun p => takePrefixBlocks k (p.2.length / (k + 1)) (L₀ p.1) p.2 :=
        funext fun _ => by simp [hk0]
      rw [heq]
      refine ((computableInO_takePrefixBlocks k).comp ((hLnew.prod hL₀_p).prod hw)).mono
        (16 * (2 * c + 2)) (fun p => ?_) (fun p => ?_) <;>
        · have h1 : p.2.length / (k + 1) ≤ p.2.length := Nat.div_le_self _ _
          have h2 := hL₀_bound p.1
          have h3 : (encProd (encProd encUnary encUnary) encBits
              ((p.2.length / (k + 1), L₀ p.1), p.2)).length =
              2 * (2 * (p.2.length / (k + 1)) + 1 + L₀ p.1) + 1 + p.2.length := by
            simp only [length_encProd, encUnary_apply, encBits_apply, List.length_replicate]
          have h4 : (encProd encBits encBits p).length = 2 * p.1.length + 1 + p.2.length := by
            simp only [length_encProd, encBits_apply]
          change p.1.length + t p.1.length + p.2.length +
              (p.1.length + t p.1.length + p.2.length) +
              (encProd encBits encBits p).length +
              (encProd (encProd encUnary encUnary) encBits
                ((p.2.length / (k + 1), L₀ p.1), p.2)).length ≤ _
          rw [h3, h4]
          nlinarith
  exact (ComputableInOWithOutput.bitsAppend' (ComputableInOWithOutput.delimit' hy) htail).mono 4
    (fun _ => by enc_len [encIn]) fun _ => by enc_len [encIn]

private lemma computableInO_slowdown_lastBlk (k : ℕ) (t : ℕ → ℕ) :
    ComputableInOWithOutput (fun p : List Bool × List Bool => p.2.drop (k * (p.2.length / (k + 1))))
      (encProd encBits encBits) encBits
      (fun p => p.1.length + t p.1.length + p.2.length)
      (fun p => p.1.length + t p.1.length + p.2.length) := by
  let encIn := encProd encBits encBits
  have hw := ComputableInOWithOutput.snd encBits encBits
  have hLnew := computableInO_slowdown_blkDiv k t
  have hmul : ComputableInOWithOutput (fun p : List Bool × List Bool => k * (p.2.length / (k + 1)))
      encIn encUnary (fun p => p.1.length + t p.1.length + p.2.length)
      (fun p => p.1.length + t p.1.length + p.2.length) := by
    refine ((computableInO_mulConstUnary k).comp hLnew).mono 4 (fun p => ?_) (fun p => ?_) <;>
      · have : p.2.length / (k + 1) ≤ p.2.length := Nat.div_le_self _ _
        simp only [id_eq]
        omega
  refine (computableInO_bitsDrop.comp (hw.prod hmul)).mono (k + 4) (fun p => ?_) (fun p => ?_) <;>
    · have h1 : p.2.length / (k + 1) ≤ p.2.length := Nat.div_le_self _ _
      have h2 : k * (p.2.length / (k + 1)) ≤ k * p.2.length := Nat.mul_le_mul_left k h1
      have h3 : (encProd encBits encUnary (p.2, k * (p.2.length / (k + 1)))).length =
          2 * p.2.length + 1 + k * (p.2.length / (k + 1)) := by
        simp only [length_encProd, encBits_apply, encUnary_apply, List.length_replicate]
      have h4 : (encProd encBits encBits p).length = 2 * p.1.length + 1 + p.2.length := by
        simp only [length_encProd, encBits_apply]
      change (encProd encBits encBits p).length + (p.1.length + t p.1.length + p.2.length) +
          (encProd encBits encUnary (p.2, k * (p.2.length / (k + 1)))).length ≤ _
      rw [h3, h4]
      nlinarith

private lemma computableInO_slowdown_outer (k c : ℕ) {t : ℕ → ℕ} {L₀ : List Bool → ℕ}
    {V₁ : List Bool × List Bool → Bool}
    (hL₀_bound : ∀ y, L₀ y ≤ 2 * c * t y.length + c)
    (hL₀_inO :
      ComputableInOWithOutput L₀ encBits encUnary (fun y => t y.length) (fun y => t y.length))
    (hV₁ : ComputableInOWithOutput V₁ (encProd encBits encBits) encBool
      (fun x => (encProd encBits encBits x).length)
      (fun x => (encProd encBits encBits x).length)) :
    ComputableInOWithOutput
      (fun p : List Bool × List Bool =>
        V₁ (slowdownMkZ k L₀ p, p.2.drop (k * (p.2.length / (k + 1)))))
      (encProd encBits encBits) encBool
      (fun p => p.1.length + t p.1.length + p.2.length)
      (fun p => p.1.length + t p.1.length + p.2.length) := by
  have hmkZ := computableInO_slowdownMkZ k c hL₀_bound hL₀_inO
  have hlast := computableInO_slowdown_lastBlk k t
  refine (hV₁.comp (hmkZ.prod hlast)).mono (4 * c + 2 * k + 10) (fun p => ?_) (fun p => ?_) <;>
    · have hmkZ_len : (slowdownMkZ k L₀ p).length ≤
          2 * p.1.length + 1 + (2 * c * t p.1.length + c + k * p.2.length) := by
        dsimp only [slowdownMkZ]
        rw [List.length_append, length_delimit]
        split_ifs
        · rw [List.length_replicate]
          have := hL₀_bound p.1
          omega
        · have := takePrefixBlocks_length_le k (p.2.length / (k + 1)) (L₀ p.1) p.2
          omega
      have hlast_len : (p.2.drop (k * (p.2.length / (k + 1)))).length ≤ p.2.length := by
        rw [List.length_drop]
        omega
      have h3 : (encProd encBits encBits
          (slowdownMkZ k L₀ p, p.2.drop (k * (p.2.length / (k + 1))))).length =
          2 * (slowdownMkZ k L₀ p).length + 1 +
            (p.2.drop (k * (p.2.length / (k + 1)))).length := by
        simp only [length_encProd, encBits_apply]
      change (p.1.length + t p.1.length + p.2.length) +
          (p.1.length + t p.1.length + p.2.length) +
          (encProd encBits encBits
            (slowdownMkZ k L₀ p, p.2.drop (k * (p.2.length / (k + 1))))).length ≤ _
      rw [h3]
      nlinarith

private lemma slowdown_z_equiv (k : ℕ) (V : List Bool × List Bool → Bool) (y : List Bool) (L : ℕ)
    (u : List Bool) (hu : u.length = k * L) :
    MajQuant [slowdownBlkLen k (delimit y ++ if k = 0 then List.replicate L true else u),
        slowdownBlkLen k (delimit y ++ if k = 0 then List.replicate L true else u)]
        (fun v => V (undelimit (delimit y ++ if k = 0 then List.replicate L true else u),
          slowdownInnerPrefix k (delimit y ++ if k = 0 then List.replicate L true else u) ++ v) =
          true) ↔
      MajQuant [L, L] fun v => V (y, u ++ v) = true := by
  let z := delimit y ++ (if k = 0 then List.replicate L true else u)
  change MajQuant [slowdownBlkLen k z, slowdownBlkLen k z]
    (fun v => V (undelimit z, slowdownInnerPrefix k z ++ v) = true) ↔ _
  have hunf_z : undelimit z = y := undelimit_delimit_append _ _
  have hdrop_z : dropDelimited z = if k = 0 then List.replicate L true else u :=
    dropDelimited_delimit_append _ _
  have hblk_z : slowdownBlkLen k z = L := by
    dsimp only [slowdownBlkLen]
    rw [hdrop_z]
    split_ifs with hk0
    · simp
    · rw [hu, Nat.mul_div_right _ (Nat.pos_of_ne_zero hk0)]
  have hpref_z : slowdownInnerPrefix k z = u := by
    dsimp only [slowdownInnerPrefix]
    rw [hdrop_z]
    split_ifs with hk0
    · subst hk0
      simp only [zero_mul, List.length_eq_zero_iff] at hu
      exact hu.symm
    · rfl
  rw [hunf_z, hblk_z, hpref_z]

private lemma slowdown_mem_iff_outer {k c d₁ d₂ D : ℕ} {t t' τ : ℕ → ℕ}
    {V V₁ : List Bool × List Bool → Bool} {L₀ : List Bool → ℕ}
    (hL₀_le : ∀ y, L₀ y ≤ 2 * c * t y.length + c)
    (hB₁ : ∀ z L, d₁ * t' (encBits z).length + d₂ ≤ L →
      (z ∈ {z : List Bool | MajQuant [slowdownBlkLen k z, slowdownBlkLen k z]
          fun v => V (undelimit z, slowdownInnerPrefix k z ++ v) = true} ↔
        MajQuant (List.replicate 1 L) fun w => V₁ (z, w) = true))
    (hD : ∀ n m, m ≤ ((k + 1) * (2 * c) + c * (k + 1) + 4) * (n + t n) +
        ((k + 1) * (2 * c) + c * (k + 1) + 4) →
      n + t n + t' m ≤ D * τ n + D)
    {y : List Bool} {L_new : ℕ}
    (hL_new : (d₁ + d₂ + 2 * c + 2) * (D + 1) * τ y.length +
        (d₁ + d₂ + 2 * c + 2) * (D + 1) ≤ L_new) :
    MajQuant (List.replicate (k + 2) (L₀ y)) (fun w => V (y, w) = true) ↔
      MajQuant (List.replicate (k + 1) L_new) fun w =>
        V₁ (slowdownMkZ k L₀ (y, w), w.drop (k * (w.length / (k + 1)))) = true := by
  have hD0 := hD y.length 0 (by omega)
  have hL0_le_Lnew : L₀ y ≤ L_new := by
    have h1 := hL₀_le y
    have h3 : (2 * c + 1) * (D * τ y.length + D + 1) ≤
        (d₁ + d₂ + 2 * c + 2) * (D + 1) * τ y.length + (d₁ + d₂ + 2 * c + 2) * (D + 1) := by
      nlinarith
    nlinarith
  rw [show List.replicate (k + 2) (L₀ y) = List.replicate k (L₀ y) ++ [L₀ y, L₀ y] by
      rw [List.replicate_add]; rfl,
    MajQuant_append,
    show List.replicate (k + 1) L_new = List.replicate k L_new ++ [L_new] by
      rw [List.replicate_add]; rfl,
    MajQuant_append,
    ← MajQuant_takePrefixBlocks k hL0_le_Lnew
      (fun u => MajQuant [L₀ y, L₀ y] fun v => V (y, u ++ v) = true)]
  refine MajQuant_congr fun u hu => ?_
  have hulen : u.length = k * L_new := by simpa [List.sum_replicate] using hu
  have htb_len := takePrefixBlocks_length_eq hL0_le_Lnew k u hulen
  let z := delimit y ++
    (if k = 0 then List.replicate (L₀ y) true else takePrefixBlocks k L_new (L₀ y) u)
  have hzlen : z.length ≤ ((k + 1) * (2 * c) + c * (k + 1) + 4) * (y.length + t y.length) +
      ((k + 1) * (2 * c) + c * (k + 1) + 4) := by
    dsimp only [z]
    rw [List.length_append, length_delimit]
    have h1 := hL₀_le y
    split_ifs
    · rw [List.length_replicate]
      have := Nat.mul_le_mul_right (2 * c * t y.length)
        (Nat.le_mul_of_pos_left 1 (Nat.succ_pos k))
      have := Nat.le_mul_of_pos_right c (Nat.succ_pos k)
      nlinarith
    · rw [htb_len]
      have := Nat.mul_le_mul (Nat.le_succ k) h1
      nlinarith
  have hDz := hD y.length z.length hzlen
  have hL_ge : d₁ * t' z.length + d₂ ≤ L_new := by
    have : (d₁ + d₂) * (D * τ y.length + D) + d₂ ≤
        (d₁ + d₂ + 2 * c + 2) * (D + 1) * τ y.length + (d₁ + d₂ + 2 * c + 2) * (D + 1) := by
      nlinarith
    nlinarith
  rw [← slowdown_z_equiv k V y (L₀ y) (takePrefixBlocks k L_new (L₀ y) u) htb_len]
  change z ∈ {z : List Bool | MajQuant [slowdownBlkLen k z, slowdownBlkLen k z]
    fun v => V (undelimit z, slowdownInnerPrefix k z ++ v) = true} ↔ _
  rw [hB₁ z L_new (by simpa only [encBits_apply] using hL_ge)]
  refine MajQuant_congr fun v hv => ?_
  have hvlen : v.length = L_new := by simpa using hv
  have hdiv : (u ++ v).length / (k + 1) = L_new := by
    rw [List.length_append, hulen, hvlen, ← Nat.succ_mul, Nat.mul_div_right _ (by omega)]
  have hmkZ_eq : slowdownMkZ k L₀ (y, u ++ v) = z := by
    dsimp only [slowdownMkZ, z]
    rw [hdiv]
    split_ifs
    · rfl
    · rw [takePrefixBlocks_append_left k u v hulen]
  have hlast_eq : (u ++ v).drop (k * ((u ++ v).length / (k + 1))) = v := by
    rw [hdiv, ← hulen, List.drop_left]
  simp only [hmkZ_eq, hlast_eq]

/-- **Counting-hierarchy quantifier elimination (slowdown lemma):**
if `MajKTIME 2 encBits id ⊆ PPTIME encBits t'` and `t` is time-constructible, then one majority
quantifier can be eliminated from `MajKTIME (k + 2) encBits t` at the cost of one application of
`t'`, placing `MajKTIME (k + 2) encBits t ⊆ MajKTIME (k + 1) encBits τ` whenever
`n + t n + t'(O(n + t n)) = O(τ n)` [vanMelkebeekWatson2012]. -/
theorem MajKTIME_add_two_subset_MajKTIME_add_one {k : ℕ} {t t' τ : ℕ → ℕ}
    (ht : TimeConstructible t)
    (h2 : MajKTIME 2 encBits id ⊆ PPTIME encBits t')
    (hτ : ∀ C, ∃ D, ∀ n m, m ≤ C * (n + t n) + C → n + t n + t' m ≤ D * τ n + D) :
    MajKTIME (k + 2) encBits t ⊆ MajKTIME (k + 1) encBits τ := by
  rintro A ⟨V, c₁, c₂, hV, hmem⟩
  let c := c₁ + c₂ + 1
  let L₀ (y : List Bool) : ℕ := c * 2 ^ Nat.size (t y.length)
  have hL₀_bound (y : List Bool) : c₁ * t y.length + c₂ ≤ L₀ y ∧ L₀ y ≤ 2 * c * t y.length + c := by
    have h1 := Nat.mul_le_mul_left c (Nat.succ_le_of_lt (Nat.lt_size_self (t y.length)))
    have h2 := Nat.mul_le_mul_left c (Nat.two_pow_size_le (t y.length))
    dsimp only [L₀, c] at h1 h2 ⊢
    constructor <;> nlinarith
  have hL₀_inO :
    ComputableInOWithOutput L₀ encBits encUnary (fun y => t y.length) (fun y => t y.length) :=
    (ht.computableInO_unaryClock c).of_enc_eq fun _ => rfl
  obtain ⟨V₁, d₁, d₂, hV₁, hB₁⟩ :=
    PPTIME_subset_MajKTIME_one (h2 (slowdown_inner_mem_MajKTIME_two k hV))
  obtain ⟨D, hD⟩ := hτ ((k + 1) * (2 * c) + c * (k + 1) + 4)
  let D_tot := (d₁ + d₂ + 2 * c + 2) * (D + 1)
  have hV_out := computableInO_slowdown_outer k c (fun y => (hL₀_bound y).2) hL₀_inO hV₁
  refine mem_MajKTIME_of_time_le (c₁ := D_tot) (c₂ := D_tot) (K := 4) hV_out ?_ ?_
  · intro y L_new hL_new w hwlen
    have hD0 := hD y.length 0 (by omega)
    have hL_ge : y.length + t y.length ≤ L_new := by
      have : D * τ y.length + D ≤ D_tot * τ y.length + D_tot := by
        dsimp only [D_tot]
        nlinarith
      simp only [encBits_apply] at hL_new
      omega
    have hw_ge : L_new ≤ w.length := by
      rw [hwlen]
      exact Nat.le_mul_of_pos_left _ (by omega)
    enc_len
  · intro y L_new hL_new
    rw [hmem y (L₀ y) (hL₀_bound y).1]
    exact slowdown_mem_iff_outer (fun y => (hL₀_bound y).2) hB₁ hD
      (by simpa only [encBits_apply] using hL_new)

private lemma pow2CeilClock_le_next {p q E D : ℕ} (hq : 0 < q) (hqp : q ≤ p) (hD : 0 < D)
    (n : ℕ) :
    pow2CeilClock E D n ≤ 2 ^ (E + 2 * D) * pow2CeilClock (E * p) (D * q) n := by
  have hDq : 0 < D * q := Nat.mul_pos hD hq
  refine (Nat.pow_le_pow_iff_left hDq.ne').mp ?_
  calc (pow2CeilClock E D n) ^ (D * q)
      = ((pow2CeilClock E D n) ^ D) ^ q := pow_mul _ _ _
    _ ≤ (2 ^ (E + 2 * D) * (n + 1) ^ E) ^ q :=
          Nat.pow_le_pow_left (pow2CeilClock_pow_le E D n) q
    _ = (2 ^ (E + 2 * D)) ^ q * (n + 1) ^ (E * q) := by
          rw [mul_pow]
          congr 1
          exact (pow_mul _ _ _).symm
    _ ≤ (2 ^ (E + 2 * D)) ^ (D * q) * (n + 1) ^ (E * p) :=
          Nat.mul_le_mul
            (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.le_mul_of_pos_left q hD))
            (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.mul_le_mul_left E hqp))
    _ ≤ (2 ^ (E + 2 * D)) ^ (D * q) * (pow2CeilClock (E * p) (D * q) n) ^ (D * q) :=
          Nat.mul_le_mul_left _ (pow_le_pow2CeilClock_pow hDq n)
    _ = (2 ^ (E + 2 * D) * pow2CeilClock (E * p) (D * q) n) ^ (D * q) := (mul_pow _ _ _).symm

private lemma pow2CeilClock_step_t'_le {t' : ℕ → ℕ} {p q C E D K₁ : ℕ}
    (ht' : ∀ m, t' m ^ q ≤ C * (m + 1) ^ p) (hq : 0 < q) (hD : 0 < D)
    {n m : ℕ} (hm1 : m + 1 ≤ K₁ * pow2CeilClock E D n) :
    t' m ≤ (C * K₁ ^ p * 2 ^ ((E + 2 * D) * p) + 1) * pow2CeilClock (E * p) (D * q) n := by
  have hDq : 0 < D * q := Nat.mul_pos hD hq
  let M : ℕ := C * K₁ ^ p * 2 ^ ((E + 2 * D) * p) + 1
  refine (Nat.pow_le_pow_iff_left hDq.ne').mp ?_
  calc (t' m) ^ (D * q)
      = (t' m ^ q) ^ D := by rw [Nat.mul_comm, pow_mul]
    _ ≤ (C * (m + 1) ^ p) ^ D := Nat.pow_le_pow_left (ht' m) D
    _ ≤ (C * (K₁ * pow2CeilClock E D n) ^ p) ^ D :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hm1 p)) D
    _ = C ^ D * K₁ ^ (p * D) * ((pow2CeilClock E D n) ^ D) ^ p := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm p D]
          ring
    _ ≤ C ^ D * K₁ ^ (p * D) * (2 ^ (E + 2 * D) * (n + 1) ^ E) ^ p :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pow2CeilClock_pow_le E D n) p)
    _ = (C ^ D * K₁ ^ (p * D) * (2 ^ (E + 2 * D)) ^ p) * (n + 1) ^ (E * p) := by
          rw [mul_pow, ← pow_mul]
          ring
    _ ≤ M ^ (D * q) * (n + 1) ^ (E * p) := by
          refine Nat.mul_le_mul_right _ ?_
          have hpow : (C * K₁ ^ p * 2 ^ ((E + 2 * D) * p)) ^ D =
              C ^ D * K₁ ^ (p * D) * (2 ^ (E + 2 * D)) ^ (p * D) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_assoc]
            ring
          have hle2 : (2 ^ (E + 2 * D)) ^ p ≤ (2 ^ (E + 2 * D)) ^ (p * D) :=
            Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.le_mul_of_pos_right p hD)
          have hbase : C ^ D * K₁ ^ (p * D) * (2 ^ (E + 2 * D)) ^ p ≤ M ^ D := by
            calc C ^ D * K₁ ^ (p * D) * (2 ^ (E + 2 * D)) ^ p
                ≤ C ^ D * K₁ ^ (p * D) * (2 ^ (E + 2 * D)) ^ (p * D) :=
                    Nat.mul_le_mul_left _ hle2
              _ = (C * K₁ ^ p * 2 ^ ((E + 2 * D) * p)) ^ D := hpow.symm
              _ ≤ M ^ D := Nat.pow_le_pow_left (Nat.le_succ _) D
          exact hbase.trans (Nat.pow_le_pow_right (by dsimp only [M]; omega)
            (Nat.le_mul_of_pos_right D hq))
    _ ≤ M ^ (D * q) * (pow2CeilClock (E * p) (D * q) n) ^ (D * q) :=
          Nat.mul_le_mul_left _ (pow_le_pow2CeilClock_pow hDq n)
    _ = (M * pow2CeilClock (E * p) (D * q) n) ^ (D * q) := (mul_pow _ _ _).symm

private theorem MajKTIME_pow2CeilClock_step {t' : ℕ → ℕ} {p q C : ℕ}
    (h2 : MajKTIME 2 encBits id ⊆ PPTIME encBits t')
    (ht' : ∀ m, t' m ^ q ≤ C * (m + 1) ^ p) (hq : 0 < q) (hqp : q ≤ p)
    {k E D : ℕ} (hD : 0 < D) (hDE : D ≤ E) :
    MajKTIME (k + 2) encBits (pow2CeilClock E D) ⊆
      MajKTIME (k + 1) encBits (pow2CeilClock (E * p) (D * q)) := by
  refine MajKTIME_add_two_subset_MajKTIME_add_one (timeConstructible_pow2CeilClock hD hDE) h2
    fun C₁ => ?_
  let K₁ : ℕ := 2 * C₁ + 2
  let M : ℕ := C * K₁ ^ p * 2 ^ ((E + 2 * D) * p) + 1
  refine ⟨M + 2 * 2 ^ (E + 2 * D) + 4, fun n m hm => ?_⟩
  have hn_le_clk : n + 1 ≤ pow2CeilClock E D n :=
    (Nat.pow_le_pow_iff_left hD.ne').mp <|
      (Nat.pow_le_pow_right (Nat.succ_pos n) hDE).trans (pow_le_pow2CeilClock_pow hD n)
  have hclk_le_next := pow2CeilClock_le_next (E := E) hq hqp hD n
  have hm1 : m + 1 ≤ K₁ * pow2CeilClock E D n := by
    dsimp only [K₁]
    nlinarith
  have ht'm := pow2CeilClock_step_t'_le ht' hq hD hm1
  dsimp only [M] at *
  nlinarith

private lemma MajKTIME_pow2CeilClock_iter {t' : ℕ → ℕ} {p q C : ℕ}
    (h2 : MajKTIME 2 encBits id ⊆ PPTIME encBits t')
    (ht' : ∀ m, t' m ^ q ≤ C * (m + 1) ^ p) (hq : 0 < q) (hqp : q ≤ p) :
    ∀ (r E D : ℕ), 0 < D → D ≤ E →
      MajKTIME (r + 1) encBits (pow2CeilClock E D) ⊆
        MajKTIME 1 encBits (pow2CeilClock (E * p ^ r) (D * q ^ r))
  | 0, _, _, _, _ => by simpa only [pow_zero, mul_one] using Set.Subset.rfl
  | r + 1, E, D, hD, hDE => by
    have h1 := MajKTIME_pow2CeilClock_step h2 ht' hq hqp (k := r) hD hDE
    have h2' := MajKTIME_pow2CeilClock_iter h2 ht' hq hqp r (E * p) (D * q)
      (Nat.mul_pos hD hq) (Nat.mul_le_mul hDE hqp)
    refine h1.trans (h2'.trans ?_)
    have hEeq : E * p * p ^ r = E * p ^ (r + 1) := by
      rw [pow_succ']
      ring
    have hDeq : D * q * q ^ r = D * q ^ (r + 1) := by
      rw [pow_succ']
      ring
    rw [hEeq, hDeq]

private lemma pow2CeilClock_le_succ_pow {E D b : ℕ} (hD : 0 < D) (hpow : E ≤ b * D) (n : ℕ) :
    pow2CeilClock E D n ≤ 2 ^ (E + 2 * D) * (n + 1) ^ b := by
  refine (Nat.pow_le_pow_iff_left hD.ne').mp ?_
  calc (pow2CeilClock E D n) ^ D
      ≤ 2 ^ (E + 2 * D) * (n + 1) ^ E := pow2CeilClock_pow_le E D n
    _ ≤ (2 ^ (E + 2 * D)) ^ D * (n + 1) ^ (b * D) :=
          Nat.mul_le_mul (Nat.le_self_pow hD.ne' _) (Nat.pow_le_pow_right (Nat.succ_pos n) hpow)
    _ = (2 ^ (E + 2 * D) * (n + 1) ^ b) ^ D := by
          rw [mul_pow]
          congr 1
          exact pow_mul (n + 1) b D

/-- **Iterated rational-exponent counting-hierarchy slowdown:**
if `MajKTIME 2 encBits id ⊆ PPTIME encBits t'` with `t' m ^ q ≤ C * (m + 1) ^ p` (`0 < q`,
`q ≤ p`), then for any rational starting bound `t_0 n ^ D ≤ K * (n + 1) ^ E` (`0 < D ≤ E`) and
integer target exponent `b` with `E * p ^ r ≤ b * D * q ^ r`:
`MajKTIME (r + 1) encBits t_0 ⊆ PPTIME encBits ((n + 1) ^ b)`. -/
theorem MajKTIME_rational_subset_PPTIME_succ_pow {t' t₀ : ℕ → ℕ} {p q C E D K : ℕ}
    (h2 : MajKTIME 2 encBits id ⊆ PPTIME encBits t')
    (ht' : ∀ m, t' m ^ q ≤ C * (m + 1) ^ p) (hq : 0 < q) (hqp : q ≤ p)
    (ht₀ : ∀ n, t₀ n ^ D ≤ K * (n + 1) ^ E) (hD : 0 < D) (hDE : D ≤ E)
    {r b : ℕ} (hpow : E * p ^ r ≤ b * (D * q ^ r)) :
    MajKTIME (r + 1) encBits t₀ ⊆ PPTIME encBits (fun n => (n + 1) ^ b) := by
  have hDqpos : 0 < D * q ^ r := Nat.mul_pos hD (Nat.pow_pos hq)
  have hb : 1 ≤ b := by
    have hEp : D * q ^ r ≤ E * p ^ r := Nat.mul_le_mul hDE (Nat.pow_le_pow_left hqp r)
    by_contra hb0
    have hbz : b = 0 := by omega
    subst hbz
    simp only [zero_mul] at hpow
    omega
  have hstart : MajKTIME (r + 1) encBits t₀ ⊆ MajKTIME (r + 1) encBits (pow2CeilClock E D) := by
    refine MajKTIME_mono_of_le_mul_add (C := K + 1) fun n => ?_
    have hle : t₀ n ≤ (K + 1) * pow2CeilClock E D n := by
      refine (Nat.pow_le_pow_iff_left hD.ne').mp ?_
      calc t₀ n ^ D ≤ K * (n + 1) ^ E := ht₀ n
        _ ≤ (K + 1) ^ D * (pow2CeilClock E D n) ^ D :=
              Nat.mul_le_mul
                ((Nat.le_succ K).trans (Nat.le_self_pow hD.ne' (K + 1)))
                (pow_le_pow2CeilClock_pow hD n)
        _ = ((K + 1) * pow2CeilClock E D n) ^ D := (mul_pow _ _ _).symm
    omega
  have hmid := MajKTIME_pow2CeilClock_iter h2 ht' hq hqp r E D hD hDE
  have hend : MajKTIME 1 encBits (pow2CeilClock (E * p ^ r) (D * q ^ r)) ⊆
      MajKTIME 1 encBits (fun n => (n + 1) ^ b) :=
    MajKTIME_mono_of_le_mul_add (C := 2 ^ (E * p ^ r + 2 * (D * q ^ r))) fun n =>
      (pow2CeilClock_le_succ_pow hDqpos hpow n).trans (Nat.le_add_right _ _)
  have hPP : MajKTIME 1 encBits (fun n => (n + 1) ^ b) ⊆ PPTIME encBits (fun n => (n + 1) ^ b) :=
    (MajKTIME_one_eq_PPTIME (timeConstructible_succ_pow b)
      (fun n => (Nat.le_succ n).trans (Nat.le_self_pow (by omega) (n + 1)))).subset
  exact hstart.trans (hmid.trans (hend.trans hPP))

/-- **Iterated polynomial counting-hierarchy slowdown:**
if `MajKTIME 2 encBits id ⊆ PPTIME encBits t'` with `t' m ^ q ≤ C * (m + 1) ^ p` (`0 < q`,
`q ≤ p`), then for every `r : ℕ`, `1 ≤ a`, and `a * p ^ r ≤ b * q ^ r`:
`MajKTIME (r + 1) encBits ((n + 1) ^ a) ⊆ PPTIME encBits ((n + 1) ^ b)`
[vanMelkebeekWatson2012]. -/
theorem MajKTIME_succ_pow_subset_PPTIME_succ_pow {t' : ℕ → ℕ} {p q C : ℕ}
    (h2 : MajKTIME 2 encBits id ⊆ PPTIME encBits t')
    (ht' : ∀ m, t' m ^ q ≤ C * (m + 1) ^ p) (hq : 0 < q) (hqp : q ≤ p) :
    ∀ (r a b : ℕ), 1 ≤ a → a * p ^ r ≤ b * q ^ r →
      MajKTIME (r + 1) encBits (fun n => (n + 1) ^ a) ⊆
        PPTIME encBits (fun n => (n + 1) ^ b) := fun r a b ha hpow =>
  MajKTIME_rational_subset_PPTIME_succ_pow h2 ht' hq hqp
    (E := a) (D := 1) (K := 1) (fun n => by simp) one_pos ha
    (by simpa only [one_mul] using hpow)

end Cslib.Complexity
