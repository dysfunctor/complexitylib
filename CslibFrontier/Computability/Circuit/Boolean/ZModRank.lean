/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Synthesis
public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.GaussJordan
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Computability.Circuit.Boolean.GF2Rank
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Tactic.Synthesis
import Mathlib.Tactic.Linarith

/-!
# De Morgan circuits for the rank of a matrix over `ZMod p`

This module generalizes `CslibFrontier.Computability.Circuit.Boolean.GF2Rank` from `ZMod 2` to
every prime field `ZMod p`. A matrix `A x : Matrix (Fin r) (Fin c) (ZMod p)` that depends on the
circuit input `x : BitString N` is represented by its one-hot entry indicators
`entryOneHot A := {fun x => decide (A x i l = v) | i, l, v}`.

One Gauss–Jordan stage at column `k` follows `Matrix.GaussJordan.stage`, computing candidate rows,
the first candidate (pivot row), whether a pivot exists, the pivot row's entries, the elimination
ratios `A x i k / A x piv k`, their products with the pivot row, and the updated one-hot entries
within `12 * p ^ 3 * (r + 1) * (r + c + 1)` De Morgan gates (`synthesis_entryOneHot_stage`).
Iterating across all `c` columns and counting nonzero rows via `synthesis_atLeast` decides the
rank threshold `t ≤ (A x).rank` within `14 * p ^ 3 * (c + 1) * (r + 1) * (r + c + 1)` gates on top
of `entryOneHot A` (`synthesis_le_rank_zmod`).

Only gate counts are bounded; depth is not certified here.

## Main definitions

* `Cslib.Circuits.Boolean.entryOneHot A`: the one-hot indicator family of a `ZMod p`-valued matrix
  function `A`.

## Main results

* `Cslib.Circuits.Boolean.synthesis_entryOneHot_stage`: one Gauss–Jordan stage over `ZMod p`.
* `Cslib.Circuits.Boolean.synthesis_entryOneHot_reduceUpTo`,
  `Cslib.Circuits.Boolean.synthesis_entryOneHot_reduce`: iterated Gauss–Jordan elimination.
* `Cslib.Circuits.Boolean.synthesis_le_rank_zmod`,
  `Cslib.Circuits.Boolean.synthesis_le_rank_zmod_of_synthesis`: rank threshold `t ≤ (A x).rank`
  over `ZMod p`.

## References

* [A. A. Razborov, S. Rudich, *Natural proofs*, §3.2][RazborovRudich1997]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Matrix Matrix.GaussJordan Cslib.BitString

/-- Index record `(row, col, val)` for one-hot `ZMod p` matrix entry indicators. -/
private structure EntryOHIdx (p r c : ℕ) where
  row : Fin r
  col : Fin c
  val : ZMod p
deriving DecidableEq

private def EntryOHIdx.equivProd (p r c : ℕ) : EntryOHIdx p r c ≃ Fin r × Fin c × ZMod p where
  toFun q := (q.row, q.col, q.val)
  invFun := fun (row, col, val) => ⟨row, col, val⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance (p r c : ℕ) [NeZero p] : Fintype (EntryOHIdx p r c) :=
  Fintype.ofEquiv _ (EntryOHIdx.equivProd p r c).symm

/-- Index record `(col, val)` for pivot-row one-hot indicators. -/
private structure ColValIdx (p c : ℕ) where
  col : Fin c
  val : ZMod p
deriving DecidableEq

private def ColValIdx.equivProd (p c : ℕ) : ColValIdx p c ≃ Fin c × ZMod p where
  toFun q := (q.col, q.val)
  invFun := fun (col, val) => ⟨col, val⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance (p c : ℕ) [NeZero p] : Fintype (ColValIdx p c) :=
  Fintype.ofEquiv _ (ColValIdx.equivProd p c).symm

/-- Index record `(row, val)` for row-ratio one-hot indicators. -/
private structure RowValIdx (p r : ℕ) where
  row : Fin r
  val : ZMod p
deriving DecidableEq

private def RowValIdx.equivProd (p r : ℕ) : RowValIdx p r ≃ Fin r × ZMod p where
  toFun q := (q.row, q.val)
  invFun := fun (row, val) => ⟨row, val⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance (p r : ℕ) [NeZero p] : Fintype (RowValIdx p r) :=
  Fintype.ofEquiv _ (RowValIdx.equivProd p r).symm

/-- One-hot indicator family of a `ZMod p`-matrix function
`A : BitString N → Matrix (Fin r) (Fin c) (ZMod p)`. -/
def entryOneHot {p N r c : ℕ} (A : BitString N → Matrix (Fin r) (Fin c) (ZMod p)) :
    Set (BooleanFunction N) :=
  Set.range fun q : EntryOHIdx p r c => fun x => decide (A x q.row q.col = q.val)

/-- Membership characterization for `entryOneHot`. -/
theorem mem_entryOneHot {p N r c : ℕ} {A : BitString N → Matrix (Fin r) (Fin c) (ZMod p)}
    {f : BooleanFunction N} :
    f ∈ entryOneHot A ↔ ∃ i l v, (fun x => decide (A x i l = v)) = f := by
  constructor
  · rintro ⟨⟨i, l, v⟩, rfl⟩
    exact ⟨i, l, v, rfl⟩
  · rintro ⟨i, l, v, rfl⟩
    exact ⟨⟨i, l, v⟩, rfl⟩

/-- Every single-entry indicator belongs to `entryOneHot A`. -/
theorem entry_mem_entryOneHot {p N r c : ℕ}
    (A : BitString N → Matrix (Fin r) (Fin c) (ZMod p)) (i : Fin r) (l : Fin c) (v : ZMod p) :
    (fun x => decide (A x i l = v)) ∈ entryOneHot A :=
  ⟨⟨i, l, v⟩, rfl⟩

/-! ### One Gauss–Jordan stage over `ZMod p` -/

section ZModStage

variable {p N r c : ℕ} [Fact p.Prime]
variable (A : BitString N → Matrix (Fin r) (Fin c) (ZMod p)) (k : Fin c)

private def zmodCandFn (i : Fin r) : BooleanFunction N := fun x =>
  decide (∀ l ∈ univ.filter fun l : Fin c => l.val < k.val, decide (A x i l = 0) = true) &&
    !decide (A x i k = 0)

private def zmodHasPivFn : BooleanFunction N := fun x =>
  decide (∃ i ∈ (univ : Finset (Fin r)), firstTrue (zmodCandFn A k) i x = true)

private def zmodPivEntryFn (q : ColValIdx p c) : BooleanFunction N := fun x =>
  decide (∃ i ∈ (univ : Finset (Fin r)),
    (firstTrue (zmodCandFn A k) i x && decide (A x i q.col = q.val)) = true)

private def zmodRatioFn (q : RowValIdx p r) : BooleanFunction N := fun x =>
  decide (∃ bc ∈ (univ : Finset (ZMod p × ZMod p)).filter
      (fun bc => bc.2 ≠ 0 ∧ bc.1 / bc.2 = q.val),
    (decide (A x q.row k = bc.1) && zmodPivEntryFn A k ⟨k, bc.2⟩ x) = true)

private def zmodProdFn (q : EntryOHIdx p r c) : BooleanFunction N := fun x =>
  decide (∃ ud ∈ (univ : Finset (ZMod p × ZMod p)).filter (fun ud => ud.1 * ud.2 = q.val),
    (zmodRatioFn A k ⟨q.row, ud.1⟩ x && zmodPivEntryFn A k ⟨q.col, ud.2⟩ x) = true)

private def zmodNewEntryFn (q : EntryOHIdx p r c) : BooleanFunction N := fun x =>
  ((!zmodHasPivFn A k x || firstTrue (zmodCandFn A k) q.row x) &&
      decide (A x q.row q.col = q.val)) ||
    ((zmodHasPivFn A k x && !firstTrue (zmodCandFn A k) q.row x) &&
      decide (∃ w ∈ (univ : Finset (ZMod p)),
        (decide (A x q.row q.col = q.val + w) && zmodProdFn A k ⟨q.row, q.col, w⟩ x) = true))

private theorem zmodCandFn_eq_true_iff (x : BitString N) (i : Fin r) :
    zmodCandFn A k i x = true ↔ IsFreeBefore (A x) k i ∧ A x i k ≠ 0 := by
  simp only [zmodCandFn, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, mem_filter, mem_univ, true_and, IsFreeBefore]

private theorem zmodPivFn_eq_true_iff (x : BitString N) (i : Fin r) :
    firstTrue (zmodCandFn A k) i x = true ↔ pivotRow (A x) k = some i :=
  firstTrue_eq_true_iff_pivotRow A k (zmodCandFn A k) x (zmodCandFn_eq_true_iff A k x) i

private theorem zmodHasPivFn_eq_true_iff (x : BitString N) :
    zmodHasPivFn A k x = true ↔ (pivotRow (A x) k).isSome := by
  simp only [zmodHasPivFn, decide_eq_true_eq, mem_univ, true_and, zmodPivFn_eq_true_iff,
    Option.isSome_iff_exists]

private theorem zmodPivEntryFn_eq_true_iff_of_some {x : BitString N} {piv : Fin r}
    (hp : pivotRow (A x) k = some piv) (l : Fin c) (v : ZMod p) :
    zmodPivEntryFn A k ⟨l, v⟩ x = true ↔ A x piv l = v := by
  simp only [zmodPivEntryFn, decide_eq_true_eq, mem_univ, true_and, Bool.and_eq_true,
    zmodPivFn_eq_true_iff, hp, Option.some.injEq]
  exact ⟨fun ⟨_, hq, hv⟩ => hq ▸ hv, fun hv => ⟨piv, rfl, hv⟩⟩

private theorem zmodRatioFn_eq_true_iff_of_some {x : BitString N} {piv : Fin r}
    (hp : pivotRow (A x) k = some piv) (i : Fin r) (u : ZMod p) :
    zmodRatioFn A k ⟨i, u⟩ x = true ↔ A x i k / A x piv k = u := by
  have hpiv_ne : A x piv k ≠ 0 := (pivotRow_eq_some_iff.mp hp).2.1
  simp only [zmodRatioFn, decide_eq_true_eq, mem_filter, mem_univ, true_and, Bool.and_eq_true,
    zmodPivEntryFn_eq_true_iff_of_some A k hp]
  exact ⟨fun ⟨⟨_, _⟩, ⟨_, hd⟩, hb, hc'⟩ => hb ▸ hc' ▸ hd,
    fun h => ⟨(A x i k, A x piv k), ⟨hpiv_ne, h⟩, rfl, rfl⟩⟩

private theorem zmodProdFn_eq_true_iff_of_some {x : BitString N} {piv : Fin r}
    (hp : pivotRow (A x) k = some piv) (i : Fin r) (l : Fin c) (w : ZMod p) :
    zmodProdFn A k ⟨i, l, w⟩ x = true ↔ A x i k / A x piv k * A x piv l = w := by
  simp only [zmodProdFn, decide_eq_true_eq, mem_filter, mem_univ, true_and, Bool.and_eq_true,
    zmodRatioFn_eq_true_iff_of_some A k hp, zmodPivEntryFn_eq_true_iff_of_some A k hp]
  exact ⟨fun ⟨⟨_, _⟩, hm, hu, hd'⟩ => hu ▸ hd' ▸ hm,
    fun h => ⟨(A x i k / A x piv k, A x piv l), h, rfl, rfl⟩⟩

private theorem zmodNewEntryFn_eq (q : EntryOHIdx p r c) :
    zmodNewEntryFn A k q = fun x => decide (stage (A x) k q.row q.col = q.val) := by
  funext x
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  rcases h : pivotRow (A x) k with _ | piv
  · have hhas : zmodHasPivFn A k x = false :=
      Bool.eq_false_iff.mpr (mt (zmodHasPivFn_eq_true_iff A k x).mp (by simp [h]))
    simp only [zmodNewEntryFn, hhas, Bool.not_false, Bool.true_or, Bool.true_and,
      Bool.false_and, Bool.or_false, decide_eq_true_eq, stage_of_pivotRow_eq_none h]
  · have hhas : zmodHasPivFn A k x = true := (zmodHasPivFn_eq_true_iff A k x).mpr (by simp [h])
    by_cases hrow : q.row = piv
    · have hpiv : firstTrue (zmodCandFn A k) q.row x = true :=
        (zmodPivFn_eq_true_iff A k x q.row).mpr (hrow ▸ h)
      simp only [zmodNewEntryFn, hhas, hpiv, Bool.or_true, Bool.true_and, Bool.not_true,
        Bool.and_false, Bool.false_and, Bool.or_false, decide_eq_true_eq,
        stage_of_pivotRow_eq_some h]
      rw [hrow, eliminate_apply_self]
    · have hpiv : firstTrue (zmodCandFn A k) q.row x = false :=
        Bool.eq_false_iff.mpr
          (mt (zmodPivFn_eq_true_iff A k x q.row).mp (by simp [h, Ne.symm hrow]))
      simp only [zmodNewEntryFn, hhas, hpiv, Bool.not_true, Bool.or_false, Bool.false_and,
        Bool.not_false, Bool.and_true, Bool.true_and, Bool.false_or, decide_eq_true_eq, mem_univ,
        true_and, Bool.and_eq_true, zmodProdFn_eq_true_iff_of_some A k h,
        stage_of_pivotRow_eq_some h, eliminate_apply_of_ne hrow]
      exact ⟨fun ⟨_, h1, h2⟩ => by rw [h1, h2, add_sub_cancel_right],
        fun heq => ⟨A x q.row k / A x piv k * A x piv q.col, by rw [← heq, sub_add_cancel], rfl⟩⟩

private theorem synthesis_zmodCandFn {s : Set (BooleanFunction N)} (hA : entryOneHot A ⊆ s) :
    Synthesis interpretation s (Set.range (zmodCandFn A k)) (r * (c + 3)) := by
  refine (Synthesis.family (zmodCandFn A k) (fun _ => c + 3) fun i => ?_).mono Set.Subset.rfl
    Set.Subset.rfl (by simp)
  have h0 (l : Fin c) : Synthesis interpretation s {fun x => decide (A x i l = 0)} 0 :=
    Synthesis.of_mem (hA (entry_mem_entryOneHot A i l 0))
  refine (Synthesis.congr_iff ((Synthesis.forall_mem (univ.filter fun l : Fin c => l.val < k.val)
    (fun l x => decide (A x i l = 0)) (fun _ => 0) fun l _ => h0 l).and
    (h0 k).not) (fun x => by simp [zmodCandFn])).mono Set.Subset.rfl Set.Subset.rfl ?_
  have : (univ.filter fun l : Fin c => l.val < k.val).card ≤ c :=
    (card_filter_le _ _).trans (by simp)
  simp only [sum_const, smul_eq_mul, zero_add, mul_one]
  omega

private theorem synthesis_zmodHasPivFn {s : Set (BooleanFunction N)}
    (hPiv : Set.range (firstTrue (zmodCandFn A k)) ⊆ s) :
    Synthesis interpretation s {zmodHasPivFn A k} (r + 1) := by
  refine (Synthesis.congr_iff (Synthesis.exists_mem (univ : Finset (Fin r))
    (firstTrue (zmodCandFn A k)) (fun _ => 0)
    fun i _ => Synthesis.of_mem (hPiv ⟨i, rfl⟩))
    (fun x => by simp [zmodHasPivFn])).mono Set.Subset.rfl Set.Subset.rfl ?_
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, zero_add, mul_one, le_refl]

private theorem synthesis_zmodPivEntryFn {s : Set (BooleanFunction N)} (hA : entryOneHot A ⊆ s)
    (hPiv : Set.range (firstTrue (zmodCandFn A k)) ⊆ s) :
    Synthesis interpretation s (Set.range (zmodPivEntryFn A k)) (c * p * (2 * r + 1)) := by
  refine (Synthesis.family (zmodPivEntryFn A k) (fun _ => 2 * r + 1) fun q => ?_).mono
    Set.Subset.rfl Set.Subset.rfl ?_
  · refine (Synthesis.congr_iff (Synthesis.exists_mem (univ : Finset (Fin r))
      (fun i x => firstTrue (zmodCandFn A k) i x && decide (A x i q.col = q.val)) (fun _ => 1)
      fun i _ =>
        (Synthesis.of_mem (hPiv ⟨i, rfl⟩)).and
          (Synthesis.of_mem (hA (entry_mem_entryOneHot A i q.col q.val))))
      (fun x => by simp [zmodPivEntryFn])).mono Set.Subset.rfl Set.Subset.rfl ?_
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  · simp only [sum_const, card_univ, Fintype.card_congr (ColValIdx.equivProd p c),
      Fintype.card_prod, Fintype.card_fin, ZMod.card, smul_eq_mul, le_refl]

private theorem synthesis_zmodRatioFn {s : Set (BooleanFunction N)} (hA : entryOneHot A ⊆ s)
    (hPE : Set.range (zmodPivEntryFn A k) ⊆ s) :
    Synthesis interpretation s (Set.range (zmodRatioFn A k)) (r * p * (2 * p ^ 2 + 1)) := by
  refine (Synthesis.family (zmodRatioFn A k) (fun _ => 2 * p ^ 2 + 1) fun q => ?_).mono
    Set.Subset.rfl Set.Subset.rfl ?_
  · refine (Synthesis.congr_iff (Synthesis.exists_mem
      ((univ : Finset (ZMod p × ZMod p)).filter fun bc => bc.2 ≠ 0 ∧ bc.1 / bc.2 = q.val)
      (fun bc x => decide (A x q.row k = bc.1) && zmodPivEntryFn A k ⟨k, bc.2⟩ x)
      (fun _ => 1) fun bc _ =>
        (Synthesis.of_mem (hA (entry_mem_entryOneHot A q.row k bc.1))).and
          (Synthesis.of_mem (hPE ⟨⟨k, bc.2⟩, rfl⟩)))
      (fun x => by simp [zmodRatioFn])).mono Set.Subset.rfl Set.Subset.rfl ?_
    have hcard : ((univ : Finset (ZMod p × ZMod p)).filter
        fun bc => bc.2 ≠ 0 ∧ bc.1 / bc.2 = q.val).card ≤ p ^ 2 := by
      refine (card_filter_le _ _).trans ?_
      simp only [card_univ, Fintype.card_prod, ZMod.card, sq, le_refl]
    simp only [sum_const, smul_eq_mul]
    omega
  · simp only [sum_const, card_univ, Fintype.card_congr (RowValIdx.equivProd p r),
      Fintype.card_prod, Fintype.card_fin, ZMod.card, smul_eq_mul, le_refl]

private theorem synthesis_zmodProdFn {s : Set (BooleanFunction N)}
    (hPE : Set.range (zmodPivEntryFn A k) ⊆ s) (hRat : Set.range (zmodRatioFn A k) ⊆ s) :
    Synthesis interpretation s (Set.range (zmodProdFn A k)) (r * c * p * (2 * p ^ 2 + 1)) := by
  refine (Synthesis.family (zmodProdFn A k) (fun _ => 2 * p ^ 2 + 1) fun q => ?_).mono
    Set.Subset.rfl Set.Subset.rfl ?_
  · refine (Synthesis.congr_iff (Synthesis.exists_mem
      ((univ : Finset (ZMod p × ZMod p)).filter fun ud => ud.1 * ud.2 = q.val)
      (fun ud x => zmodRatioFn A k ⟨q.row, ud.1⟩ x && zmodPivEntryFn A k ⟨q.col, ud.2⟩ x)
      (fun _ => 1) fun ud _ =>
        (Synthesis.of_mem (hRat ⟨⟨q.row, ud.1⟩, rfl⟩)).and
          (Synthesis.of_mem (hPE ⟨⟨q.col, ud.2⟩, rfl⟩)))
      (fun x => by simp [zmodProdFn])).mono Set.Subset.rfl Set.Subset.rfl ?_
    have hcard : ((univ : Finset (ZMod p × ZMod p)).filter
        fun ud => ud.1 * ud.2 = q.val).card ≤ p ^ 2 := by
      refine (card_filter_le _ _).trans ?_
      simp only [card_univ, Fintype.card_prod, ZMod.card, sq, le_refl]
    simp only [sum_const, smul_eq_mul]
    omega
  · simp only [sum_const, card_univ, Fintype.card_congr (EntryOHIdx.equivProd p r c),
      Fintype.card_prod, Fintype.card_fin, ZMod.card, smul_eq_mul, mul_assoc, le_refl]

private theorem synthesis_zmodNewEntryFn {s : Set (BooleanFunction N)} (hA : entryOneHot A ⊆ s)
    (hPiv : Set.range (firstTrue (zmodCandFn A k)) ⊆ s) (hHas : zmodHasPivFn A k ∈ s)
    (hProd : Set.range (zmodProdFn A k) ⊆ s) :
    Synthesis interpretation s (Set.range (zmodNewEntryFn A k)) (r * c * p * (2 * p + 8)) := by
  refine (Synthesis.family (zmodNewEntryFn A k) (fun _ => 2 * p + 8) fun q => ?_).mono
    Set.Subset.rfl Set.Subset.rfl ?_
  · have hhas : Synthesis interpretation s {zmodHasPivFn A k} 0 := Synthesis.of_mem hHas
    have hpiv : Synthesis interpretation s {firstTrue (zmodCandFn A k) q.row} 0 :=
      Synthesis.of_mem (hPiv ⟨q.row, rfl⟩)
    have hent (v : ZMod p) : Synthesis interpretation s {fun x => decide (A x q.row q.col = v)} 0 :=
      Synthesis.of_mem (hA (entry_mem_entryOneHot A q.row q.col v))
    have hsum := Synthesis.exists_mem (univ : Finset (ZMod p))
      (fun w x => decide (A x q.row q.col = q.val + w) && zmodProdFn A k ⟨q.row, q.col, w⟩ x)
      (fun _ => 1) fun w _ =>
        (hent (q.val + w)).and (Synthesis.of_mem (hProd ⟨⟨q.row, q.col, w⟩, rfl⟩))
    refine (Synthesis.congr_iff (((hhas.not.or hpiv).and (hent q.val)).or
      ((hhas.and hpiv.not).and hsum)) (fun x => by simp [zmodNewEntryFn])).mono
      Set.Subset.rfl Set.Subset.rfl ?_
    simp only [sum_const, card_univ, ZMod.card, smul_eq_mul]
    omega
  · simp only [sum_const, card_univ, Fintype.card_congr (EntryOHIdx.equivProd p r c),
      Fintype.card_prod, Fintype.card_fin, ZMod.card, smul_eq_mul, mul_assoc, le_refl]

/-- **One Gauss–Jordan stage over `ZMod p`**: the one-hot indicators of `stage (A x) k` cost at
most `12 * p ^ 3 * (r + 1) * (r + c + 1)` De Morgan gates on top of `entryOneHot A`. -/
theorem synthesis_entryOneHot_stage {s : Set (BooleanFunction N)} (hA : entryOneHot A ⊆ s) :
    Synthesis interpretation s (entryOneHot fun x => stage (A x) k)
      (12 * p ^ 3 * (r + 1) * (r + c + 1)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let build := Synthesis.Builder.start interpretation s
  synthesis_step build using synthesis_zmodCandFn A k
  synthesis_step build using synthesis_firstTrue (zmodCandFn A k)
  synthesis_step build using synthesis_zmodHasPivFn A k
  synthesis_step build using synthesis_zmodPivEntryFn A k
  synthesis_step build using synthesis_zmodRatioFn A k
  synthesis_step build using synthesis_zmodProdFn A k
  synthesis_step build using synthesis_zmodNewEntryFn A k
  refine build.finish ?_ ?_
  · unfold entryOneHot
    rw [← congrArg Set.range (funext (zmodNewEntryFn_eq A k))]
    synthesis_available
  · dsimp +zetaDelta [Synthesis.Builder.add, Synthesis.Builder.start]
    have hp_sq : 4 ≤ p ^ 2 := by nlinarith
    have hp_cube : 8 ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
    have h1 : p * (2 * p ^ 2 + 1) + p * (2 * p + 8) ≤ 9 * p ^ 3 := by nlinarith
    have h2 : r * c * (p * (2 * p ^ 2 + 1)) + r * c * (p * (2 * p + 8)) ≤ 9 * p ^ 3 * (r * c) := by
      nlinarith [Nat.zero_le (r * c)]
    have h3 : r * (c + 3) + r * (r + 3) + (r + 1) + c * p * (2 * r + 1) +
        r * p * (2 * p ^ 2 + 1) ≤
        3 * p ^ 3 * (r * c) + 12 * p ^ 3 * (r * r + 2 * r + c + 1) := by
      have : 1 + 2 * p ≤ 3 * p ^ 3 := by nlinarith
      have hrc : r * c + 2 * p * (r * c) ≤ 3 * p ^ 3 * (r * c) := by nlinarith [Nat.zero_le (r * c)]
      nlinarith [Nat.zero_le (r * r), Nat.zero_le r, Nat.zero_le c]
    have htot : 12 * p ^ 3 * (r + 1) * (r + c + 1) =
        12 * p ^ 3 * (r * c) + 12 * p ^ 3 * (r * r + 2 * r + c + 1) := by ring
    nlinarith [h2, h3, htot]

end ZModStage

/-! ### All stages and rank threshold over `ZMod p` -/

/-- The one-hot indicators of the first `k` Gauss–Jordan stages over `ZMod p` cost at most `k`
times the cost of one stage. -/
theorem synthesis_entryOneHot_reduceUpTo {p N r c : ℕ} [Fact p.Prime]
    (A : BitString N → Matrix (Fin r) (Fin c) (ZMod p)) {s : Set (BooleanFunction N)}
    (hA : entryOneHot A ⊆ s) (k : ℕ) :
    Synthesis interpretation s (entryOneHot fun x => reduceUpTo (A x) k)
      (k * (12 * p ^ 3 * (r + 1) * (r + c + 1))) :=
  synthesis_reduceUpTo_of_stage entryOneHot _ (fun B j _ hB => synthesis_entryOneHot_stage B j hB)
    A hA k

/-- **Gauss–Jordan elimination over `ZMod p`**: the one-hot indicators of `reduce (A x)` cost at
most `c * (12 * p ^ 3 * (r + 1) * (r + c + 1))` De Morgan gates on top of `entryOneHot A`. -/
theorem synthesis_entryOneHot_reduce {p N r c : ℕ} [Fact p.Prime]
    (A : BitString N → Matrix (Fin r) (Fin c) (ZMod p)) {s : Set (BooleanFunction N)}
    (hA : entryOneHot A ⊆ s) :
    Synthesis interpretation s (entryOneHot fun x => reduce (A x))
      (c * (12 * p ^ 3 * (r + 1) * (r + c + 1))) :=
  synthesis_entryOneHot_reduceUpTo A hA c

/-- **Rank threshold over `ZMod p`**: given `entryOneHot A`, deciding `t ≤ (A x).rank` costs at
most `14 * p ^ 3 * (c + 1) * (r + 1) * (r + c + 1)` De Morgan gates. -/
theorem synthesis_le_rank_zmod {p N r c : ℕ} [Fact p.Prime]
    (A : BitString N → Matrix (Fin r) (Fin c) (ZMod p)) {s : Set (BooleanFunction N)}
    (hA : entryOneHot A ⊆ s) (t : ℕ) :
    Synthesis interpretation s {fun x => decide (t ≤ (A x).rank)}
      (14 * p ^ 3 * (c + 1) * (r + 1) * (r + c + 1)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hred := synthesis_entryOneHot_reduce A hA
  have hrank := synthesis_le_rank_of_reduce_nonzero A
    (s := s ∪ entryOneHot fun x => reduce (A x)) (ecost := 1)
    (fun i l x => !decide (reduce (A x) i l = 0))
    (fun _ _ _ => by simp)
    (fun i l => (Synthesis.of_mem (Or.inr (entry_mem_entryOneHot _ i l 0))).not) t
  refine (hred.trans hrank).mono Set.Subset.rfl Set.Subset.rfl ?_
  have hp3 : 8 ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
  have hrow_le : r * (c * (1 + 1) + 1) + (2 + r * (2 * (r + 2))) ≤
      2 * p ^ 3 * (c + 1) * (r + 1) * (r + c + 1) := by
    have hbase : r * (c * (1 + 1) + 1) + (2 + r * (2 * (r + 2))) ≤
        16 * (c + 1) * (r + 1) * (r + c + 1) := by
      nlinarith [Nat.zero_le (r * c), Nat.zero_le (r * r), Nat.zero_le (c * c),
        Nat.zero_le (c * r * r), Nat.zero_le (c * c * r)]
    nlinarith [Nat.zero_le ((c + 1) * (r + 1) * (r + c + 1))]
  have h1 : c * (12 * p ^ 3 * (r + 1) * (r + c + 1)) ≤
      12 * p ^ 3 * (c + 1) * (r + 1) * (r + c + 1) := by
    have : c * (12 * p ^ 3 * (r + 1) * (r + c + 1)) =
        12 * p ^ 3 * c * (r + 1) * (r + c + 1) := by ring
    rw [this]
    gcongr
    exact Nat.le_succ c
  nlinarith

/-- Rank threshold over `ZMod p` when the one-hot entry indicators are themselves synthesized. -/
theorem synthesis_le_rank_zmod_of_synthesis {p N r c : ℕ} [Fact p.Prime]
    (A : BitString N → Matrix (Fin r) (Fin c) (ZMod p)) {s : Set (BooleanFunction N)} {cost : ℕ}
    (hA : Synthesis interpretation s (entryOneHot A) cost) (t : ℕ) :
    Synthesis interpretation s {fun x => decide (t ≤ (A x).rank)}
      (cost + 14 * p ^ 3 * (c + 1) * (r + 1) * (r + c + 1)) :=
  hA.trans (synthesis_le_rank_zmod A Set.subset_union_right t)

end Cslib.Circuits.Boolean
