/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.TrinomialWord
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.Code.Hadamard
public import CslibFrontier.Foundations.Data.Code.ListDecoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Subtraction
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
# Polynomial-time concatenated RS ∘ Hadamard list decoder over `Cslib.TrinomialField`

Word-level (`encNat` / `encBits` / `encUnary`) implementation and `ComputableInPolyTime`
certificates for Sudan box interpolation and Roth–Ruckenstein bivariate factorization
(`Cslib.Code.RothRuckenstein`) specialized to `Cslib.TrinomialField t`, together with the
executable encoding/decoding bridge to `Cslib.ListCode`.

## Main definitions

* `Cslib.Kolmogorov.KtNonBlackBox.hadamardDotWord`, `rsHadamardInnerPointsWord`,
  `sudanBoxRowsWord`, `bivOfBoxVecWord`, `sudanBoxBivWord`: inner Hadamard agreement filtering
  and Sudan linear-system setup on `encNat` words.
* `Cslib.Kolmogorov.KtNonBlackBox.stripXWord`, `shiftYWord`, `rrStepWord`, `rrLevelsWord`,
  `rrRootsWord`: bivariate Roth–Ruckenstein root-finding over `TrinomialField t`.
* `Cslib.Kolmogorov.KtNonBlackBox.rsHadamardEncodeWord`, `rsHadamardDecodeWord`,
  `rsHadamardListCode`: concatenated Reed–Solomon ∘ Hadamard list code and its polynomial-time
  word algorithms.

## Main results

* `Cslib.Kolmogorov.KtNonBlackBox.computableInPolyTime_rsHadamardEncodeWord`: polynomial-time
  concatenated codeword evaluation.
* `Cslib.Kolmogorov.KtNonBlackBox.computableInPolyTime_rsHadamardDecodeWord`: polynomial-time
  list decoding when `(r_tr, Qsize) = (3 ^ t, 2 ^ (2 * 3 ^ t))`.
* `Cslib.Kolmogorov.KtNonBlackBox.listDecodes_rsHadamardListCode`: Sudan + Roth–Ruckenstein
  list decoding up to relative Hamming distance `1 / 2 - 1 / M`, for `2 ≤ M` and a field of size
  `2 ^ (2 * 3 ^ t) ≥ 16 * max 1 (k_rs - 1) * M ^ 4`.
-/

@[expose] public section

namespace Cslib.Kolmogorov.KtNonBlackBox

open Cslib Cslib.Code.RothRuckenstein Cslib.BitString Finset
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Generic binary, list, and `TrinomialField` word bridges -/

private theorem list_filter_map_eq {α β : Type*} {l : List α} (p : α → Bool) (f : α → β) :
    (l.filter p).map f =
      l.flatMap fun a => if p a then [f a] else [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, List.flatMap_cons]
    cases hp : p a <;> simp [ih]

private theorem foldl_snoc_ite {α β : Type*} (l : List α) (p : α → Bool) (f : α → β)
    (init : List β) :
    l.foldl (fun acc x => if p x then acc ++ [f x] else acc) init =
      init ++ (l.filter p).map f := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases hp : p a
    · simp [ih]
    · simp [ih, List.append_assoc]

private theorem foldl_range_mul_eq {γ : Type*} (n k : ℕ) (p : ℕ → ℕ → Bool)
    (f : ℕ → ℕ → γ) (init : List γ) :
    (List.range (n * k)).foldl
        (fun acc idx => if p (idx / k) (idx % k) then acc ++ [f (idx / k) (idx % k)] else acc)
        init =
      init ++ (List.range n).flatMap (fun i =>
        ((List.range k).filter fun j => p i j).map fun j => f i j) := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, List.range_add, List.foldl_append, ih]
    have hblk :
        ((List.range k).map (n * k + ·)).foldl
            (fun acc idx =>
              if p (idx / k) (idx % k) then acc ++ [f (idx / k) (idx % k)] else acc)
            (init ++ (List.range n).flatMap fun i =>
              ((List.range k).filter fun j => p i j).map fun j => f i j) =
          (init ++ (List.range n).flatMap fun i =>
              ((List.range k).filter fun j => p i j).map fun j => f i j) ++
            ((List.range k).filter fun j => p n j).map fun j => f n j := by
      rw [List.foldl_map]
      have hcongr :
          (List.range k).foldl
              (fun acc j =>
                if p ((n * k + j) / k) ((n * k + j) % k) then
                  acc ++ [f ((n * k + j) / k) ((n * k + j) % k)]
                else acc)
              (init ++ (List.range n).flatMap fun i =>
                ((List.range k).filter fun j => p i j).map fun j => f i j) =
            (List.range k).foldl
              (fun acc j => if p n j then acc ++ [f n j] else acc)
              (init ++ (List.range n).flatMap fun i =>
                ((List.range k).filter fun j => p i j).map fun j => f i j) := by
        have hstep : ∀ (l : List ℕ) (a : List γ),
            (∀ j ∈ l, j < k) →
            l.foldl
              (fun acc j =>
                if p ((n * k + j) / k) ((n * k + j) % k) then
                  acc ++ [f ((n * k + j) / k) ((n * k + j) % k)]
                else acc) a =
            l.foldl (fun acc j => if p n j then acc ++ [f n j] else acc) a := by
          intro l a hl
          induction l generalizing a with
          | nil => rfl
          | cons j js ihj =>
            have hj : j < k := hl j List.mem_cons_self
            have hkpos : 0 < k := Nat.zero_lt_of_lt hj
            have hdiv : (n * k + j) / k = n := by
              rw [Nat.mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hj, add_zero]
            have hmod : (n * k + j) % k = j := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
            simp only [List.foldl_cons, hdiv, hmod]
            exact ihj _ fun x hx => hl x (List.mem_cons_of_mem _ hx)
        exact hstep (List.range k) _ fun j hj => List.mem_range.mp hj
      rw [hcongr, foldl_snoc_ite]
    rw [hblk, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]

private theorem foldl_xor_bits_eq (k m : ℕ) (hm : m < 2 ^ k) :
    m.bits.foldl xor false = ∑ i : Fin k, m.testBit i.val := by
  induction k generalizing m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    rfl
  | succ k ih =>
    rcases eq_or_ne m 0 with rfl | hne
    · have hsum0 : (∑ i : Fin (k + 1), (0 : ℕ).testBit i.val) = (0 : Bool) := by
        refine Finset.sum_eq_zero fun _ _ => ?_
        simp only [Nat.zero_testBit]
        rfl
      rw [hsum0]
      rfl
    · have hhalf : m / 2 < 2 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
        exact hm
      have hbits : m.bits = decide (m % 2 = 1) :: (m / 2).bits := by
        have hdecomp : Nat.bit (decide (m % 2 = 1)) (m / 2) = m := by
          cases hmod : m % 2 with
          | zero =>
            simp [Nat.bit_val]
            omega
          | succ r =>
            have hr : r = 0 := by omega
            subst hr
            simp [Nat.bit_val]
            omega
        conv_lhs => rw [← hdecomp]
        exact Nat.bits_append_bit (m / 2) (decide (m % 2 = 1)) fun h0 => by
          rw [h0] at hdecomp
          cases hmod : m % 2 <;> simp [Nat.bit_val, hmod] at hdecomp ⊢ <;> omega
      have hfold_comm (l : List Bool) (a : Bool) :
          l.foldl xor a = xor a (l.foldl xor false) := by
        induction l generalizing a with
        | nil => simp
        | cons x xs ihx =>
          rw [List.foldl_cons, ihx (a ^^ x), List.foldl_cons, ihx (false ^^ x),
            Bool.false_xor, Bool.xor_assoc]
      rw [hbits, List.foldl_cons, hfold_comm, Bool.false_xor, ih (m / 2) hhalf,
        Fin.sum_univ_succ]
      simp_rw [Fin.val_zero, Fin.val_succ, Nat.testBit_zero, Nat.testBit_succ]
      rfl

private theorem equivFin_symm_equivFin (t : ℕ) (x : TrinomialField t) :
    (BitString.equivFin (2 * 3 ^ t)).symm (TrinomialField.equivFin t x) =
      TrinomialField.equivBits t x :=
  (BitString.equivFin (2 * 3 ^ t)).symm_apply_apply (TrinomialField.equivBits t x)

private theorem equivFin_symm_val_equivFin (t : ℕ) (x : TrinomialField t) :
    (BitString.equivFin (2 * 3 ^ t)).symm
      ⟨(TrinomialField.equivFin t x).val, (TrinomialField.equivFin t x).isLt⟩ =
      TrinomialField.equivBits t x :=
  equivFin_symm_equivFin t x

private theorem val_equivFin_equivBits_symm (t : ℕ) (v : BitString (2 * 3 ^ t)) :
    (TrinomialField.equivFin t ((TrinomialField.equivBits t).symm v)).val =
      (BitString.equivFin (2 * 3 ^ t) v).val := by
  simp [TrinomialField.equivFin]

private theorem val_equivFin_two_mul {w : ℕ} (z : BitString (2 * w)) :
    (BitString.equivFin (2 * w) z).val =
      (BitString.equivFin w (BitString.block z 0)).val +
        (BitString.equivFin w (BitString.block z 1)).val * 2 ^ w := by
  rw [BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum]
  have hsum :
      (∑ i : Fin (2 * w), (z i).toNat * 2 ^ i.val) =
        ∑ p : Fin 2 × Fin w, (z (finProdFinEquiv p)).toNat * 2 ^ (finProdFinEquiv p).val :=
    (Fintype.sum_equiv (finProdFinEquiv : Fin 2 × Fin w ≃ Fin (2 * w)) _ _ (fun _ => rfl)).symm
  rw [hsum, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_mul]
  have h0 :
      (∑ j : Fin w, (z (finProdFinEquiv ((0 : Fin 2), j))).toNat *
          2 ^ (finProdFinEquiv ((0 : Fin 2), j)).val) =
        ∑ j : Fin w, (BitString.block z 0 j).toNat * 2 ^ j.val := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hidx : (finProdFinEquiv ((0 : Fin 2), j)).val = j.val := by simp [finProdFinEquiv]
    have hblk : BitString.block z 0 j = z (finProdFinEquiv (0, j)) := rfl
    rw [hidx, hblk]
  have h1 :
      (∑ j : Fin w, (z (finProdFinEquiv ((1 : Fin 2), j))).toNat *
          2 ^ (finProdFinEquiv ((1 : Fin 2), j)).val) =
        ∑ j : Fin w, (BitString.block z 1 j).toNat * 2 ^ j.val * 2 ^ w := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hidx : (finProdFinEquiv ((1 : Fin 2), j)).val = j.val + w := by
      simp [finProdFinEquiv]
    have hblk : BitString.block z 1 j = z (finProdFinEquiv (1, j)) := rfl
    rw [hidx, pow_add, hblk]
    ring
  rw [h0, h1]

private theorem val_equivFin_pair_blocks {w α β : ℕ} (hα : α < 2 ^ w) (hβ : β < 2 ^ w) :
    let u₀ : BitString w := (BitString.equivFin w).symm ⟨α, hα⟩
    let u₁ : BitString w := (BitString.equivFin w).symm ⟨β, hβ⟩
    let z : BitString (2 * w) :=
      (BitString.blocksEquiv (m := 2) (k := w)).symm fun i => if i = 0 then u₀ else u₁
    BitString.block z 0 = u₀ ∧
      BitString.block z 1 = u₁ ∧
      (BitString.equivFin (2 * w) z).val = α + β * 2 ^ w := by
  intro u₀ u₁ z
  have h0 : BitString.block z 0 = u₀ := by
    ext j
    change (BitString.blocksEquiv (m := 2) (k := w) z) 0 j = u₀ j
    rw [Equiv.apply_symm_apply]
    simp
  have h1 : BitString.block z 1 = u₁ := by
    ext j
    change (BitString.blocksEquiv (m := 2) (k := w) z) 1 j = u₁ j
    rw [Equiv.apply_symm_apply]
    simp
  refine ⟨h0, h1, ?_⟩
  rw [val_equivFin_two_mul z, h0, h1]
  simp [u₀, u₁]

private theorem ofBits_take_drop_eq_val_equivFin (k_rs w : ℕ) (xBits : List Bool)
    {i : ℕ} (hi : i < k_rs) :
    Turing.MultiTapeTM.ofBits ((xBits.drop (i * w)).take w) =
      (BitString.equivFin w
        (BitString.block (BitString.ofList (k_rs * w) xBits) ⟨i, hi⟩)).val := by
  let x := BitString.ofList (k_rs * w) xBits
  let blk := BitString.block x ⟨i, hi⟩
  have hsum :
      (BitString.equivFin w blk).val =
        ∑ j : Fin w, ((xBits.drop (i * w)).getD j.val false).toNat * 2 ^ j.val := by
    rw [BitString.val_equivFin_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hblk : blk j = xBits.getD (i * w + j.val) false := by
      change BitString.ofList (k_rs * w) xBits (finProdFinEquiv (⟨i, hi⟩, j)) = _
      simp [BitString.ofList, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
    rw [hblk, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hof :
      ∀ l : List Bool,
        Turing.MultiTapeTM.ofBits l =
          ∑ j : Fin l.length, (l.getD j.val false).toNat * 2 ^ j.val := by
    intro l
    induction l with
    | nil => simp [Turing.MultiTapeTM.ofBits]
    | cons b l ih =>
      have hof_cons : Turing.MultiTapeTM.ofBits (b :: l) =
          2 * Turing.MultiTapeTM.ofBits l + b.toNat := by
        simp [Turing.MultiTapeTM.ofBits, Nat.bit_val]
      rw [hof_cons, ih, Nat.add_comm (2 * _)]
      conv_rhs => rw [List.length_cons, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, List.getD_cons_zero, Fin.val_succ,
        List.getD_cons_succ, pow_succ]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
  set sl := (xBits.drop (i * w)).take w
  have hsl_len : sl.length ≤ w := List.length_take_le w (xBits.drop (i * w))
  have hcongr :
      (∑ j : Fin sl.length, (sl.getD j.val false).toNat * 2 ^ j.val) =
        ∑ j : Fin sl.length, ((xBits.drop (i * w)).getD j.val false).toNat * 2 ^ j.val := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hjw : j.val < w := j.isLt.trans_le hsl_len
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hjw]
  have hsplit :=
    Fin.sum_univ_add (a := sl.length) (b := w - sl.length)
      (fun j : Fin (sl.length + (w - sl.length)) =>
        ((xBits.drop (i * w)).getD j.val false).toNat * 2 ^ j.val)
  have hzero :
      (∑ j : Fin (w - sl.length),
        ((xBits.drop (i * w)).getD (sl.length + j.val) false).toNat *
          2 ^ (sl.length + j.val)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hge : (xBits.drop (i * w)).length ≤ sl.length + j.val := by
      have : sl.length = min w (xBits.drop (i * w)).length := List.length_take
      have hjw : sl.length + j.val < w := by omega
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
    simp
  have hw_eq : sl.length + (w - sl.length) = w := by omega
  have hsum2 :
      (∑ j : Fin w, ((xBits.drop (i * w)).getD j.val false).toNat * 2 ^ j.val) =
        ∑ j : Fin (sl.length + (w - sl.length)),
          ((xBits.drop (i * w)).getD j.val false).toNat * 2 ^ j.val :=
    Fintype.sum_equiv (finCongr hw_eq) _ _ (fun _ => rfl) |>.symm
  rw [hof sl, hcongr, hsum, hsum2, hsplit]
  simp only [Fin.val_castAdd, Fin.val_natAdd, hzero, add_zero]

/-- Maximum row length of a list of rows (`0` if empty). -/
def maxRowLen (Q : List (List ℕ)) : ℕ :=
  Q.foldl (fun m row => max m row.length) 0

theorem le_maxRowLen_of_mem {Q : List (List ℕ)} {row : List ℕ} (h : row ∈ Q) :
    row.length ≤ maxRowLen Q := by
  have hgen : ∀ (l : List (List ℕ)) (m : ℕ),
      (row ∈ l → row.length ≤ l.foldl (fun acc r => max acc r.length) m) ∧
        m ≤ l.foldl (fun acc r => max acc r.length) m := by
    intro l
    induction l with
    | nil =>
      intro m
      exact ⟨fun hmem => absurd hmem (List.not_mem_nil), le_rfl⟩
    | cons r rs ih =>
      intro m
      constructor
      · intro hmem
        rcases List.mem_cons.mp hmem with rfl | hrs
        · exact (le_max_right m row.length).trans (ih (max m row.length)).2
        · exact (ih (max m r.length)).1 hrs
      · exact (le_max_left m r.length).trans (ih (max m r.length)).2
  exact (hgen Q 0).1 h

theorem maxRowLen_le {Q : List (List ℕ)} {W : ℕ} (h : ∀ row ∈ Q, row.length ≤ W) :
    maxRowLen Q ≤ W := by
  have hgen : ∀ (l : List (List ℕ)) (m : ℕ),
      m ≤ W → (∀ row ∈ l, row.length ≤ W) →
        l.foldl (fun acc r => max acc r.length) m ≤ W := by
    intro l
    induction l with
    | nil => intro m hm _; exact hm
    | cons r rs ih =>
      intro m hm hrows
      exact ih (max m r.length) (max_le hm (hrows r List.mem_cons_self))
        fun row hmem => hrows row (List.mem_cons_of_mem _ hmem)
  exact hgen Q 0 (Nat.zero_le W) h

private theorem row_len_le_encList_len (Q : List (List ℕ)) {row : List ℕ} (hrow : row ∈ Q) :
    row.length ≤ (encList (encList encNat) Q).length := by
  have h1 : row.length ≤ (encList encNat row).length :=
    SizedListEncoding.length_le encNat row
  have h2 : (encList encNat row).length ≤ (encList (encList encNat) Q).length :=
    SizedListEncoding.length_elem_le Q row hrow
  exact h1.trans h2

private theorem q_len_le_encList_len (Q : List (List ℕ)) :
    Q.length ≤ (encList (encList encNat) Q).length :=
  SizedListEncoding.length_le (encList encNat) Q

@[local fun_prop]
private theorem computableInPolyTime_maxRowLen :
    ComputableInPolyTime maxRowLen (encList (encList encNat)) encUnary := by
  have hfold := foldl' (encA := encList encNat) (encL := encList (encList encNat))
    (encB := encUnary) (list := id) (init := fun _ => 0) (step := fun acc row => max acc row.length)
    (by polytime) (by polytime) (by polytime)
    (B := fun Q => (encList (encList encNat) Q).length)
    .self (fun Q i _ => by
      simp only [encUnary_apply, List.length_replicate]
      exact maxRowLen_le fun row hrow =>
        row_len_le_encList_len Q (List.mem_of_mem_take hrow))
  exact hfold.of_enc_eq fun _ => rfl

/-! ### 2. Inner Hadamard filtering and Sudan box linear system -/

attribute [local fun_prop] computableInPolyTime_trinomialMul

@[local fun_prop]
private theorem polyTime_evalPolyGFWord' {γ : Type} {enc : γ ↪ List Bool}
    {r α : γ → ℕ} {cs : γ → List ℕ}
    (hr : ComputableInPolyTime r enc encUnary)
    (hcs : ComputableInPolyTime cs enc (encList encNat))
    (hα : ComputableInPolyTime α enc encNat) :
    ComputableInPolyTime (fun x => evalPolyGFWord (r x) (cs x) (α x)) enc encNat :=
  computableInPolyTime_evalPolyGFWord.comp (g := fun x => ((r x, α x), cs x)) (by polytime)

/-- Boolean inner product `y ⬝ᵥ β` in `GF(2)` over binary `encNat` words. -/
def hadamardDotWord (y β : ℕ) : Bool :=
  (y &&& β).bits.foldl xor false

theorem hadamardDotWord_eq {w y β : ℕ} (hy : y < 2 ^ w) (hβ : β < 2 ^ w) :
    hadamardDotWord y β =
      BitString.hadamardCode ((BitString.equivFin w).symm ⟨y, hy⟩)
        ((BitString.equivFin w).symm ⟨β, hβ⟩) := by
  dsimp only [hadamardDotWord]
  have hm : y &&& β < 2 ^ w := Nat.and_le_left.trans_lt hy
  rw [foldl_xor_bits_eq w (y &&& β) hm, BitString.hadamardCode_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [BitString.equivFin_symm_apply, BitString.equivFin_symm_apply, Nat.testBit_and]
  rfl

theorem computableInPolyTime_hadamardDotWord :
    ComputableInPolyTime (fun p : ℕ × ℕ => hadamardDotWord p.1 p.2)
      (encProd encNat encNat) encBool := by
  have hbits : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 &&& p.2).bits)
      (encProd encNat encNat) encBits :=
    (of_eq (f := Nat.bits) (encIn := encNat) (encOut := encBits) fun _ => rfl).comp binary_and
  have hstep : ComputableInPolyTime (fun q : Bool × Bool => xor q.1 q.2)
      (encProd encBool encBool) encBool :=
    of_finite _
  have hfold := foldl' (encA := encBool) (encL := encBits) (encB := encBool)
    (list := fun p : ℕ × ℕ => (p.1 &&& p.2).bits)
    (step := fun acc bit => xor acc bit) hbits (const false) hstep
    (B := fun _ => 1) (.const 1) (fun _ _ _ => by simp [encBool_apply])
  exact hfold.of_enc_eq fun _ => rfl

attribute [local fun_prop] computableInPolyTime_hadamardDotWord

/-- Agreement count of `table[α + β * Qsize]` with `hadamardDotWord y β` over `β < Qsize`. -/
def hadamardAgreeWord (Qsize α : ℕ) (table : List Bool) (y : ℕ) : ℕ :=
  (List.range Qsize).countP fun β =>
    table.getD (α + β * Qsize) false == hadamardDotWord y β

theorem hadamardAgreeWord_eq (t : ℕ) (f : BitString (2 * (2 * 3 ^ t)) → Bool)
    (table : List Bool)
    (htable : ∀ α β : ℕ, ∀ hα : α < 2 ^ (2 * 3 ^ t), ∀ hβ : β < 2 ^ (2 * 3 ^ t),
      table.getD (α + β * 2 ^ (2 * 3 ^ t)) false =
        f ((BitString.blocksEquiv (m := 2) (k := 2 * 3 ^ t)).symm fun i =>
          if i = 0 then (BitString.equivFin (2 * 3 ^ t)).symm ⟨α, hα⟩
          else (BitString.equivFin (2 * 3 ^ t)).symm ⟨β, hβ⟩))
    (α : TrinomialField t) (y : TrinomialField t) :
    let w := 2 * 3 ^ t
    let g : TrinomialField t → BitString w → Bool := fun a b =>
      f ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
        if i = 0 then TrinomialField.equivBits t a else b)
    hadamardAgreeWord (2 ^ w) (TrinomialField.equivFin t α).val table
        (TrinomialField.equivFin t y).val =
      hadamardAgreeCount (g α) (TrinomialField.equivBits t y) := by
  intro w g
  have hα : (TrinomialField.equivFin t α).val < 2 ^ w := (TrinomialField.equivFin t α).isLt
  have hy : (TrinomialField.equivFin t y).val < 2 ^ w := (TrinomialField.equivFin t y).isLt
  rw [hadamardAgreeWord, hadamardAgreeCount, List.countP_eq_length_filter]
  set filt := (List.range (2 ^ w)).filter fun β =>
    table.getD ((TrinomialField.equivFin t α).val + β * 2 ^ w) false ==
      hadamardDotWord (TrinomialField.equivFin t y).val β
  have hnd : filt.Nodup := List.pairwise_lt_range.nodup.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  symm
  refine Finset.card_bij (fun b _ => (BitString.equivFin w b).val)
    (fun b hb => ?_) (fun b₁ _ b₂ _ h => ?_) (fun β hβ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [List.mem_toFinset]
    simp only [filt, List.mem_filter, List.mem_range, beq_iff_eq]
    have hblt : (BitString.equivFin w b).val < 2 ^ w := (BitString.equivFin w b).isLt
    have hb_eq : (BitString.equivFin w).symm ⟨(BitString.equivFin w b).val, hblt⟩ = b :=
      (BitString.equivFin w).symm_apply_apply b
    have ht_eq := htable (TrinomialField.equivFin t α).val (BitString.equivFin w b).val hα hblt
    have hdot := hadamardDotWord_eq hy hblt
    refine ⟨hblt, ?_⟩
    rw [ht_eq, hdot, hb_eq]
    simpa [g, w, equivFin_symm_equivFin] using hb
  · exact (BitString.equivFin w).injective (Fin.ext h)
  · rw [List.mem_toFinset] at hβ
    simp only [filt, List.mem_filter, List.mem_range, beq_iff_eq] at hβ
    rcases hβ with ⟨hβlt, hagree⟩
    refine ⟨(BitString.equivFin w).symm ⟨β, hβlt⟩, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have ht_eq := htable (TrinomialField.equivFin t α).val β hα hβlt
    have hdot := hadamardDotWord_eq hy hβlt
    rw [ht_eq] at hagree
    rw [hdot] at hagree
    simpa [g, w, equivFin_symm_equivFin] using hagree

private theorem computableInPolyTime_hadamardAgreeWord :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × ℕ => hadamardAgreeWord p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) encBits) encNat) encUnary := by
  polytime [hadamardAgreeWord]

/-- Word-level Sudan candidate inner points `(α, y)` matching `rsHadamardInnerPoints`. -/
def rsHadamardInnerPointsWord (Qsize M : ℕ) (table : List Bool) : List (ℕ × ℕ) :=
  (List.range (Qsize * Qsize)).foldl (fun acc idx =>
    let α := idx / Qsize
    let y := idx % Qsize
    if (M + 1) * Qsize ≤ 2 * M * hadamardAgreeWord Qsize α table y then
      acc ++ [(α, y)]
    else acc) []

theorem rsHadamardInnerPointsWord_eq_flatMap (Qsize M : ℕ) (table : List Bool) :
    rsHadamardInnerPointsWord Qsize M table =
      (List.range Qsize).flatMap fun α =>
        ((List.range Qsize).filter fun y =>
          decide ((M + 1) * Qsize ≤ 2 * M * hadamardAgreeWord Qsize α table y)).map fun y =>
            (α, y) := by
  simpa [rsHadamardInnerPointsWord, decide_eq_true_eq] using
    foldl_range_mul_eq Qsize Qsize
      (fun α y => decide ((M + 1) * Qsize ≤ 2 * M * hadamardAgreeWord Qsize α table y))
      (fun α y => (α, y)) []

theorem rsHadamardInnerPointsWord_lt {Qsize M : ℕ} {table : List Bool}
    {p : ℕ × ℕ} (hp : p ∈ rsHadamardInnerPointsWord Qsize M table) :
    p.1 < Qsize ∧ p.2 < Qsize := by
  rw [rsHadamardInnerPointsWord_eq_flatMap] at hp
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hp
  rcases hp with ⟨α, hα, y, ⟨hy, _⟩, rfl⟩
  exact ⟨hα, hy⟩

theorem length_rsHadamardInnerPointsWord_le (Qsize M : ℕ) (table : List Bool) :
    (rsHadamardInnerPointsWord Qsize M table).length ≤ Qsize * Qsize := by
  rw [rsHadamardInnerPointsWord_eq_flatMap, List.length_flatMap]
  have hle : ∀ α ∈ List.range Qsize,
      (((List.range Qsize).filter fun y =>
        decide ((M + 1) * Qsize ≤ 2 * M * hadamardAgreeWord Qsize α table y)).map
          fun y => (α, y)).length ≤ Qsize := fun α _ => by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have hsum : ∀ (l : List ℕ) (g : ℕ → ℕ), (∀ x ∈ l, g x ≤ Qsize) →
      (l.map g).sum ≤ l.length * Qsize := by
    intro l g hg
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      calc g a + (l.map g).sum
          ≤ Qsize + l.length * Qsize :=
            Nat.add_le_add (hg a List.mem_cons_self)
              (ih fun x hx => hg x (List.mem_cons_of_mem _ hx))
        _ = (l.length + 1) * Qsize := by rw [Nat.succ_mul, Nat.add_comm]
  simpa [List.length_range] using hsum (List.range Qsize) _ hle

theorem rsHadamardInnerPointsWord_equiv (t M : ℕ) (f : BitString (2 * (2 * 3 ^ t)) → Bool)
    (table : List Bool)
    (htable : ∀ α β : ℕ, ∀ hα : α < 2 ^ (2 * 3 ^ t), ∀ hβ : β < 2 ^ (2 * 3 ^ t),
      table.getD (α + β * 2 ^ (2 * 3 ^ t)) false =
        f ((BitString.blocksEquiv (m := 2) (k := 2 * 3 ^ t)).symm fun i =>
          if i = 0 then (BitString.equivFin (2 * 3 ^ t)).symm ⟨α, hα⟩
          else (BitString.equivFin (2 * 3 ^ t)).symm ⟨β, hβ⟩)) :
    let w := 2 * 3 ^ t
    let g : TrinomialField t → BitString w → Bool := fun a b =>
      f ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
        if i = 0 then TrinomialField.equivBits t a else b)
    rsHadamardInnerPointsWord (2 ^ w) M table =
      (rsHadamardInnerPoints (TrinomialField.equivBits t) (enumTrinomialField t) M g).map fun p =>
        ((TrinomialField.equivFin t p.1).val, (TrinomialField.equivFin t p.2).val) := by
  intro w g
  rw [rsHadamardInnerPointsWord_eq_flatMap]
  dsimp only [rsHadamardInnerPoints, enumTrinomialField, w]
  rw [List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun α hαmem => ?_
  have hα : α < 2 ^ (2 * 3 ^ t) := List.mem_range.mp hαmem
  rw [list_filter_map_eq, List.map_map, list_filter_map_eq, List.flatMap_map]
  refine List.flatMap_congr fun y hymem => ?_
  have hy : y < 2 ^ (2 * 3 ^ t) := List.mem_range.mp hymem
  simp only [Function.comp_def, hα, hy, ↓reduceDIte, Equiv.apply_symm_apply]
  have hagree := hadamardAgreeWord_eq t f table htable
    ((TrinomialField.equivFin t).symm ⟨α, hα⟩)
    ((TrinomialField.equivFin t).symm ⟨y, hy⟩)
  simp only [Equiv.apply_symm_apply] at hagree
  rw [hagree]
  rfl

private theorem computableInPolyTime_rsHadamardInnerPointsWord :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => rsHadamardInnerPointsWord p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encBits)
      (encList (encProd encUnary encUnary)) := by
  simp_rw [rsHadamardInnerPointsWord_eq_flatMap]
  let InnerIn := (((ℕ × ℕ) × List Bool) × ℕ) × ℕ
  let encInner : InnerIn ↪ List Bool :=
    encProd (encProd (encProd (encProd encUnary encUnary) encBits) encUnary) encUnary
  have hagree : ComputableInPolyTime
      (fun q : InnerIn => hadamardAgreeWord q.1.1.1.1 q.1.2 q.1.1.2 q.2) encInner encUnary :=
    computableInPolyTime_hadamardAgreeWord.comp
      (g := fun q : InnerIn => (((q.1.1.1.1, q.1.2), q.1.1.2), q.2))
      (by
        have hy : ComputableInPolyTime (fun q : InnerIn => q.2) encInner encNat :=
          unary_to_binary.comp (g := fun q : InnerIn => q.2) (by polytime)
        polytime)
  polytime

/-- Rows of the Sudan box interpolation matrix on word-encoded `(α, y)` candidate points. -/
def sudanBoxRowsWord (r_tr Qsize M : ℕ) (table : List Bool) : List (List ℕ) :=
  let A_X := Qsize / (2 * M)
  let B_Y := 4 * M ^ 3
  let cols := A_X * B_Y
  (rsHadamardInnerPointsWord Qsize M table).map fun p =>
    (List.range cols).map fun col =>
      trinomialMul r_tr (gfPowWord r_tr p.1 (col % A_X)) (gfPowWord r_tr p.2 (col / A_X))

/-- Reconstruct bivariate coefficient rows (`B_Y` rows of `A_X` words) from flattened vector. -/
def bivOfBoxVecWord (A_X B_Y : ℕ) (vec : List ℕ) : List (List ℕ) :=
  (List.range B_Y).map fun b =>
    (List.range A_X).map fun a => vec.getD (b * A_X + a) 0

/-- Bivariate Sudan box interpolant computed via `kernelVecWord`. -/
def sudanBoxBivWord (r_tr Qsize M : ℕ) (table : List Bool) : List (List ℕ) :=
  let A_X := Qsize / (2 * M)
  let B_Y := 4 * M ^ 3
  bivOfBoxVecWord A_X B_Y
    (kernelVecWord r_tr (A_X * B_Y) (sudanBoxRowsWord r_tr Qsize M table))

private theorem computableInPolyTime_sudanBoxBivWord :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List Bool => sudanBoxBivWord p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encBits)
      (encList (encList encNat)) := by
  let PIn := ((ℕ × ℕ) × ℕ) × List Bool
  let encIn : PIn ↪ List Bool := encProd (encProd (encProd encUnary encUnary) encUnary) encBits
  let InnerIn := (PIn × (ℕ × ℕ)) × ℕ
  let encInner : InnerIn ↪ List Bool := encProd (encProd encIn (encProd encUnary encUnary)) encUnary
  have hpts := computableInPolyTime_rsHadamardInnerPointsWord.comp (encIn := encIn)
    (g := fun p : PIn => ((p.1.1.2, p.1.2), p.2)) (by polytime)
  have hbin1 := unary_to_binary.comp (encIn := encInner) (g := fun q : InnerIn => q.1.2.1)
    (by polytime)
  have hbin2 := unary_to_binary.comp (encIn := encInner) (g := fun q : InnerIn => q.1.2.2)
    (by polytime)
  have hpow1 := computableInPolyTime_gfPowWord.comp (encIn := encInner)
    (g := fun q : InnerIn => ((q.1.1.1.1.1, q.1.2.1), q.2 % (q.1.1.1.1.2 / (2 * q.1.1.1.2))))
    (by polytime)
  have hpow2 := computableInPolyTime_gfPowWord.comp (encIn := encInner)
    (g := fun q : InnerIn => ((q.1.1.1.1.1, q.1.2.2), q.2 / (q.1.1.1.1.2 / (2 * q.1.1.1.2))))
    (by polytime)
  have hrows : ComputableInPolyTime (fun p : PIn => sudanBoxRowsWord p.1.1.1 p.1.1.2 p.1.2 p.2)
      encIn (encList (encList encNat)) := by
    polytime [sudanBoxRowsWord]
  have hvec := computableInPolyTime_kernelVecWord.comp (encIn := encIn)
    (g := fun p : PIn => ((p.1.1.1, p.1.1.2 / (2 * p.1.2) * (4 * p.1.2 ^ 3)),
      sudanBoxRowsWord p.1.1.1 p.1.1.2 p.1.2 p.2)) (by polytime)
  dsimp only [Function.comp_def] at hvec
  polytime [sudanBoxBivWord, bivOfBoxVecWord]

/-! ### 3. Word bivariate polynomials and Roth–Ruckenstein solver -/

/-- Every word in `row` fits strictly below `2 ^ (2 * r_tr)`. -/
def RowBounded (r_tr : ℕ) (row : List ℕ) : Prop :=
  ∀ v ∈ row, v < 2 ^ (2 * r_tr)

/-- Every row of `Q` satisfies `RowBounded r_tr`. -/
def BivBounded (r_tr : ℕ) (Q : List (List ℕ)) : Prop :=
  ∀ row ∈ Q, RowBounded r_tr row

private theorem bivBounded_sudanBoxBivWord (r_tr Qsize M : ℕ) (table : List Bool) :
    BivBounded r_tr (sudanBoxBivWord r_tr Qsize M table) := by
  intro row hrow v hv
  dsimp only [sudanBoxBivWord, bivOfBoxVecWord] at hrow
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hrow
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
  set vec := kernelVecWord r_tr (Qsize / (2 * M) * (4 * M ^ 3))
    (sudanBoxRowsWord r_tr Qsize M table)
  by_cases hlt : b * (Qsize / (2 * M)) + a < vec.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact kernelVecWord_lt _ (List.getElem_mem hlt)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    exact Nat.two_pow_pos _

/-- Field element in `TrinomialField t` represented by masked `v`. -/
noncomputable def fieldOfWord (t v : ℕ) : TrinomialField t :=
  (TrinomialField.equivFin t).symm
    ⟨v &&& (2 ^ (2 * 3 ^ t) - 1),
      Nat.and_two_pow_sub_one_eq_mod v (2 * 3 ^ t) ▸ Nat.mod_lt v (Nat.two_pow_pos _)⟩

/-- Univariate polynomial in `(TrinomialField t)[X]` from word coefficients. -/
noncomputable def polyOfRowWord (t : ℕ) (row : List ℕ) : Polynomial (TrinomialField t) :=
  polyOfCoeffs (row.map (fieldOfWord t))

/-- Bivariate polynomial in `(TrinomialField t)[X][Y]` from word coefficient rows. -/
noncomputable def polyOfBivWord (t : ℕ) (Q : List (List ℕ)) :
    Polynomial (Polynomial (TrinomialField t)) :=
  polyOfCoeffs (Q.map (polyOfRowWord t))

private theorem fieldOfWord_zero (t : ℕ) : fieldOfWord t 0 = 0 := by
  apply (TrinomialField.equivFin t).injective
  apply Fin.ext
  simp [fieldOfWord, equivFin_zero_trinomial]

private theorem val_equivFin_fieldOfWord (t : ℕ) {v : ℕ} (hv : v < 2 ^ (2 * 3 ^ t)) :
    (TrinomialField.equivFin t (fieldOfWord t v)).val = v := by
  simp only [fieldOfWord, Equiv.apply_symm_apply, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt hv]

private theorem fieldOfWord_eq_zero_iff (t : ℕ) {v : ℕ} (hv : v < 2 ^ (2 * 3 ^ t)) :
    fieldOfWord t v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hval := congrArg (fun x => (TrinomialField.equivFin t x).val) h
    rw [val_equivFin_fieldOfWord t hv, equivFin_zero_trinomial] at hval
    exact hval
  · rintro rfl
    exact fieldOfWord_zero t

private theorem coeff_polyOfRowWord (t : ℕ) (row : List ℕ) (i : ℕ) :
    (polyOfRowWord t row).coeff i = fieldOfWord t (row.getD i 0) := by
  rw [polyOfRowWord, coeff_polyOfCoeffs]
  by_cases hi : i < row.length
  · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
      fieldOfWord_zero]

private theorem coeff_polyOfBivWord (t : ℕ) (Q : List (List ℕ)) (j : ℕ) :
    (polyOfBivWord t Q).coeff j = polyOfRowWord t (Q.getD j []) := by
  rw [polyOfBivWord, coeff_polyOfCoeffs]
  by_cases hj : j < Q.length
  · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    simp [polyOfRowWord, polyOfCoeffs_nil]

private theorem polyOfRowWord_nil (t : ℕ) : polyOfRowWord t [] = 0 := by
  simp [polyOfRowWord, polyOfCoeffs_nil]

private theorem polyOfBivWord_nil (t : ℕ) : polyOfBivWord t [] = 0 := by
  simp [polyOfBivWord, polyOfCoeffs_nil]

private theorem polyOfBivWord_cons (t : ℕ) (c : List ℕ) (cs : List (List ℕ)) :
    polyOfBivWord t (c :: cs) =
      Polynomial.C (polyOfRowWord t c) + Polynomial.X * polyOfBivWord t cs := by
  rw [polyOfBivWord, List.map_cons, polyOfCoeffs_cons]
  rfl

private theorem poly_eq_of_coeff_eq {R : Type*} [Semiring R] {p q : Polynomial R}
    (h : ∀ i, p.coeff i = q.coeff i) : p = q := by
  rcases p with ⟨p⟩
  rcases q with ⟨q⟩
  congr 1
  exact Finsupp.ext h

private theorem natDegree_polyOfBivWord_le (t : ℕ) (Q : List (List ℕ)) :
    (polyOfBivWord t Q).natDegree ≤ Q.length := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  rw [coeff_polyOfBivWord, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
    Option.getD_none, polyOfRowWord_nil]

private theorem evalPolyGFWord_polyOfRowWord (t : ℕ) {row : List ℕ} (hrow : RowBounded (3 ^ t) row)
    (α : TrinomialField t) :
    evalPolyGFWord (3 ^ t) row (TrinomialField.equivFin t α).val =
      (TrinomialField.equivFin t ((polyOfRowWord t row).eval α)).val := by
  have hmap :
      (row.map (fieldOfWord t)).map (fun c => (TrinomialField.equivFin t c).val) = row := by
    rw [List.map_map]
    exact (List.map_congr_left fun v hv => val_equivFin_fieldOfWord t (hrow v hv)).trans
      (List.map_id _)
  have hev := evalPolyGFWord_equivFin t (row.map (fieldOfWord t)) α
  rw [hmap] at hev
  exact hev

/-- Check whether every masked entry in a row is zero. -/
def rowIsZeroWord (r_tr : ℕ) (row : List ℕ) : Bool :=
  row.all fun v => (v &&& (2 ^ (2 * r_tr) - 1)) == 0

/-- Check whether every masked entry in a bivariate coefficient table is zero. -/
def bivIsZeroWord (r_tr : ℕ) (Q : List (List ℕ)) : Bool :=
  Q.all (rowIsZeroWord r_tr)

private theorem polyOfRowWord_eq_zero_iff (t : ℕ) {row : List ℕ} (hrow : RowBounded (3 ^ t) row) :
    polyOfRowWord t row = 0 ↔ rowIsZeroWord (3 ^ t) row = true := by
  rw [rowIsZeroWord, List.all_eq_true]
  constructor
  · intro h v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hi' := congrArg (fun p : Polynomial (TrinomialField t) => p.coeff i) h
    rw [coeff_polyOfRowWord, List.getD_eq_getElem _ _ hi, Polynomial.coeff_zero] at hi'
    have h0 := (fieldOfWord_eq_zero_iff t (hrow _ (List.getElem_mem hi))).mp hi'
    rw [beq_iff_eq, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (hrow _ (List.getElem_mem hi)), h0]
  · intro h
    refine poly_eq_of_coeff_eq fun i => ?_
    rw [coeff_polyOfRowWord, Polynomial.coeff_zero]
    by_cases hi : i < row.length
    · rw [List.getD_eq_getElem _ _ hi]
      have h0 := beq_iff_eq.mp (h row[i] (List.getElem_mem hi))
      rw [Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (hrow _ (List.getElem_mem hi))] at h0
      exact (fieldOfWord_eq_zero_iff t (hrow _ (List.getElem_mem hi))).mpr h0
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
        fieldOfWord_zero]

private theorem polyOfBivWord_eq_zero_iff (t : ℕ) {Q : List (List ℕ)}
    (hQ : BivBounded (3 ^ t) Q) :
    polyOfBivWord t Q = 0 ↔ bivIsZeroWord (3 ^ t) Q = true := by
  rw [bivIsZeroWord, List.all_eq_true]
  constructor
  · intro h row hrow
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hrow
    have hj' := congrArg (fun p : Polynomial (Polynomial (TrinomialField t)) => p.coeff j) h
    rw [coeff_polyOfBivWord, List.getD_eq_getElem _ _ hj, Polynomial.coeff_zero] at hj'
    exact (polyOfRowWord_eq_zero_iff t (hQ _ (List.getElem_mem hj))).mp hj'
  · intro h
    refine poly_eq_of_coeff_eq fun j => ?_
    rw [coeff_polyOfBivWord, Polynomial.coeff_zero]
    by_cases hj : j < Q.length
    · rw [List.getD_eq_getElem _ _ hj]
      exact (polyOfRowWord_eq_zero_iff t (hQ _ (List.getElem_mem hj))).mpr
        (h Q[j] (List.getElem_mem hj))
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
        polyOfRowWord_nil]

private theorem length_encList_row_le {r_tr W : ℕ} {row : List ℕ}
    (hR : RowBounded r_tr row) (hW : row.length ≤ W) :
    (encList encNat row).length ≤ W * (4 * r_tr + 1) := by
  have hsz := length_encList_le encNat row (b := 2 * r_tr) fun v hv => by
    have hvs : v.size ≤ 2 * r_tr := Nat.size_le.2 (hR v hv)
    simpa [encNat_apply, Nat.size_eq_bits_len] using hvs
  have hsz' : (encList encNat row).length ≤ row.length * (4 * r_tr + 1) := by
    simpa [show 2 * (2 * r_tr) + 1 = 4 * r_tr + 1 by omega] using hsz
  exact hsz'.trans (Nat.mul_le_mul_right _ hW)

private theorem length_encList_biv_le {r_tr L W : ℕ} {Q : List (List ℕ)}
    (hB : BivBounded r_tr Q) (hL : Q.length ≤ L) (hW : maxRowLen Q ≤ W) :
    (encList (encList encNat) Q).length ≤ L * (2 * (W * (4 * r_tr + 1)) + 1) :=
  (length_encList_le (encList encNat) Q (b := W * (4 * r_tr + 1)) fun row hrow =>
    length_encList_row_le (hB row hrow) ((le_maxRowLen_of_mem hrow).trans hW)).trans
    (Nat.mul_le_mul_right _ hL)

@[local fun_prop]
private theorem computableInPolyTime_rowIsZeroWord {γ : Type} {enc : γ ↪ List Bool}
    {r : γ → ℕ} {row : γ → List ℕ}
    (hr : ComputableInPolyTime r enc encUnary)
    (hrow : ComputableInPolyTime row enc (encList encNat)) :
    ComputableInPolyTime (fun x => rowIsZeroWord (r x) (row x)) enc encBool := by
  polytime [rowIsZeroWord]

@[local fun_prop]
private theorem computableInPolyTime_bivIsZeroWord {γ : Type} {enc : γ ↪ List Bool}
    {r : γ → ℕ} {Q : γ → List (List ℕ)}
    (hr : ComputableInPolyTime r enc encUnary)
    (hQ : ComputableInPolyTime Q enc (encList (encList encNat))) :
    ComputableInPolyTime (fun x => bivIsZeroWord (r x) (Q x)) enc encBool := by
  polytime [bivIsZeroWord]

/-- Evaluate `Q(0, Y)` by taking the `X^0` entry of each row. -/
def evalZeroPolyWord (Q : List (List ℕ)) : List ℕ :=
  Q.map fun row => row.getD 0 0

private theorem rowBounded_evalZeroPolyWord {r_tr : ℕ} {Q : List (List ℕ)}
    (hQ : BivBounded r_tr Q) : RowBounded r_tr (evalZeroPolyWord Q) := by
  intro v hv
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hv
  cases row with
  | nil => exact Nat.two_pow_pos _
  | cons a _ => exact hQ _ hrow a List.mem_cons_self

private theorem evalZeroPolyWord_equiv (t : ℕ) (Q : List (List ℕ)) :
    polyOfRowWord t (evalZeroPolyWord Q) = evalZeroPoly (polyOfBivWord t Q) := by
  refine poly_eq_of_coeff_eq fun j => ?_
  rw [coeff_evalZeroPoly, coeff_polyOfRowWord, coeff_polyOfBivWord, coeff_polyOfRowWord,
    evalZeroPolyWord]
  by_cases hj : j < Q.length
  · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj, List.getElem_map]
  · have hQj : Q.getD j [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      hQj, List.getD_nil]

/-- Largest common power `X^k` dividing every row of `Q` (`0` if all rows vanish). -/
def xValWord (r_tr : ℕ) (Q : List (List ℕ)) : ℕ :=
  let m := 2 ^ (2 * r_tr) - 1
  let W := maxRowLen Q
  ((List.range W).filter fun i =>
    decide (Q.any fun row => (row.getD i 0 &&& m) != 0)).headD 0

private theorem computableInPolyTime_xValWord :
    ComputableInPolyTime (fun p : ℕ × List (List ℕ) => xValWord p.1 p.2)
      (encProd encUnary (encList (encList encNat))) encUnary := by
  let encIn := encProd encUnary (encList (encList encNat))
  have hpred : (fun q : (ℕ × List (List ℕ)) × ℕ =>
      decide (q.1.2.any fun row => (row.getD q.2 0 &&& (2 ^ (2 * q.1.1) - 1)) != 0)) =
      fun q => q.1.2.any fun row => (row.getD q.2 0 &&& (2 ^ (2 * q.1.1) - 1)) != 0 := by
    funext q
    exact Bool.decide_eq_true
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × List (List ℕ) => (List.range (maxRowLen p.2)).filter fun i =>
        decide (p.2.any fun row => (row.getD i 0 &&& (2 ^ (2 * p.1) - 1)) != 0))
      encIn (encList encUnary) := by
    refine filterWithInput (by polytime) ?_
    rw [hpred]
    polytime
  polytime [xValWord]

/-- Divide `Q(X, Y)` by `X^(xValWord r_tr Q)` (`[]` if `Q = 0`). -/
def stripXWord (r_tr : ℕ) (Q : List (List ℕ)) : List (List ℕ) :=
  if bivIsZeroWord r_tr Q then []
  else
    let k := xValWord r_tr Q
    Q.map fun row => row.drop k

private theorem bivBounded_stripXWord {r_tr : ℕ} {Q : List (List ℕ)} (hQ : BivBounded r_tr Q) :
    BivBounded r_tr (stripXWord r_tr Q) := by
  dsimp only [stripXWord]
  split_ifs
  · intro _ h; exact absurd h List.not_mem_nil
  · intro row hrow v hv
    obtain ⟨row', hrow', rfl⟩ := List.mem_map.mp hrow
    exact hQ row' hrow' v (List.mem_of_mem_drop hv)

private theorem length_stripXWord_le (r_tr : ℕ) (Q : List (List ℕ)) :
    (stripXWord r_tr Q).length ≤ Q.length := by
  dsimp only [stripXWord]
  split_ifs <;> simp

private theorem maxRowLen_stripXWord_le (r_tr : ℕ) (Q : List (List ℕ)) :
    maxRowLen (stripXWord r_tr Q) ≤ maxRowLen Q := by
  dsimp only [stripXWord]
  split_ifs
  · simp [maxRowLen]
  · refine maxRowLen_le fun row hrow => ?_
    obtain ⟨row', hrow', rfl⟩ := List.mem_map.mp hrow
    exact (List.length_drop).trans_le ((Nat.sub_le _ _).trans (le_maxRowLen_of_mem hrow'))

private theorem coeff_coeff_stripX_eq {F : Type*} [Field F] (Q : Polynomial (Polynomial F))
    (j i : ℕ) :
    ((stripX Q).coeff j).coeff i = (Q.coeff j).coeff (i + xVal Q) := by
  have h := congrArg (fun R : Polynomial (Polynomial F) => (R.coeff j).coeff (i + xVal Q))
    (C_X_pow_mul_stripX Q)
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left _ _),
    Nat.add_sub_cancel] at h
  exact h

private theorem coeff_coeff_eq_zero_of_lt_xVal_eq {F : Type*} [Field F]
    (Q : Polynomial (Polynomial F)) (j : ℕ) {i : ℕ} (hi : i < xVal Q) :
    (Q.coeff j).coeff i = 0 := by
  have h := congrArg (fun R : Polynomial (Polynomial F) => (R.coeff j).coeff i)
    (C_X_pow_mul_stripX Q)
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_right (not_le.mpr hi)] at h
  exact h.symm

private theorem xValWord_eq_xVal (t : ℕ) {Q : List (List ℕ)} (hQ : BivBounded (3 ^ t) Q)
    (hne : bivIsZeroWord (3 ^ t) Q = false) :
    xValWord (3 ^ t) Q = xVal (polyOfBivWord t Q) := by
  have hQne : polyOfBivWord t Q ≠ 0 := by
    intro h0
    have htrue := (polyOfBivWord_eq_zero_iff t hQ).mp h0
    rw [htrue] at hne
    exact Bool.false_ne_true hne.symm
  let m := 2 ^ (2 * 3 ^ t) - 1
  let W := maxRowLen Q
  have hex : ∃ i < W, (Q.any fun row => (row.getD i 0 &&& m) != 0) = true := by
    by_contra hnone
    push Not at hnone
    have hzero : bivIsZeroWord (3 ^ t) Q = true := by
      rw [bivIsZeroWord, List.all_eq_true]
      intro row hrow
      rw [rowIsZeroWord, List.all_eq_true]
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      have hiW : i < W := hi.trans_le (le_maxRowLen_of_mem hrow)
      have hfalse : ¬ (Q.any fun r => (r.getD i 0 &&& m) != 0) = true := hnone i hiW
      have hrow_f : ((row.getD i 0 &&& m) != 0) = false := by
        by_contra hne_b
        apply hfalse
        rw [List.any_eq_true]
        exact ⟨row, hrow, by simpa using hne_b⟩
      rw [List.getD_eq_getElem _ _ hi] at hrow_f
      have h0 : (row[i] &&& m) = 0 := by simpa using hrow_f
      exact beq_iff_eq.mpr h0
    rw [hzero] at hne
    exact Bool.false_ne_true hne.symm
  let k0 := Nat.find hex
  have hk0_spec : k0 < W ∧ (Q.any fun row => (row.getD k0 0 &&& m) != 0) = true :=
    Nat.find_spec hex
  have hk0_min : ∀ i < k0, decide (Q.any fun row => (row.getD i 0 &&& m) != 0) = false := by
    intro i hi
    rw [decide_eq_false_iff_not]
    intro htrue
    exact Nat.find_min hex hi ⟨hi.trans hk0_spec.1, htrue⟩
  have hhead : xValWord (3 ^ t) Q = k0 :=
    headD_filter_range_eq (fun i => decide (Q.any fun row => (row.getD i 0 &&& m) != 0))
      k0 hk0_spec.1 (decide_eq_true hk0_spec.2) hk0_min
  rw [hhead]
  have hcoeff_iff : ∀ j i, ((polyOfBivWord t Q).coeff j).coeff i = 0 ↔
      ¬(j < Q.length ∧ i < (Q.getD j []).length ∧ ((Q.getD j []).getD i 0 &&& m) ≠ 0) := by
    intro j i
    rw [coeff_polyOfBivWord, coeff_polyOfRowWord]
    by_cases hj : j < Q.length
    · rw [List.getD_eq_getElem _ _ hj]
      by_cases hi : i < Q[j].length
      · rw [List.getD_eq_getElem _ _ hi]
        have hbd : Q[j][i] < 2 ^ (2 * 3 ^ t) :=
          hQ Q[j] (List.getElem_mem hj) Q[j][i] (List.getElem_mem hi)
        rw [fieldOfWord_eq_zero_iff t hbd, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hbd]
        simp [hj, hi]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
          fieldOfWord_zero]
        simp [hj, hi]
    · have hQj : Q.getD j [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      rw [hQj, List.getD_nil, fieldOfWord_zero]
      simp [hj]
  obtain ⟨row, hrow, hnz⟩ := List.any_eq_true.mp hk0_spec.2
  obtain ⟨j0, hj0, rfl⟩ := List.mem_iff_getElem.mp hrow
  have hlt_k0 : k0 < Q[j0].length := by
    by_contra hge
    have hget : Q[j0].getD k0 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    rw [hget] at hnz
    simp at hnz
  have hne0 : ((polyOfBivWord t Q).coeff j0).coeff k0 ≠ 0 := by
    intro hc0
    have hnot := (hcoeff_iff j0 k0).mp hc0
    apply hnot
    refine ⟨hj0, by rwa [List.getD_eq_getElem _ _ hj0], ?_⟩
    rw [List.getD_eq_getElem _ _ hj0]
    simpa [m] using hnz
  have hstrip_ne : evalZeroPoly (stripX (polyOfBivWord t Q)) ≠ 0 :=
    evalZeroPoly_stripX_ne_zero hQne
  have hx_lt_k0 : ¬ xVal (polyOfBivWord t Q) < k0 := by
    intro hx
    have hex_j : ∃ j1, (evalZeroPoly (stripX (polyOfBivWord t Q))).coeff j1 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hstrip_ne (poly_eq_of_coeff_eq fun j1 => by simpa using hall j1)
    obtain ⟨j1, hj1⟩ := hex_j
    rw [coeff_evalZeroPoly, coeff_coeff_stripX_eq, zero_add] at hj1
    have hnot := mt (hcoeff_iff j1 (xVal (polyOfBivWord t Q))).mpr hj1
    push Not at hnot
    obtain ⟨hj1_len, _, hx_nz⟩ := hnot
    have hfalse := hk0_min (xVal (polyOfBivWord t Q)) hx
    rw [decide_eq_false_iff_not] at hfalse
    apply hfalse
    rw [List.any_eq_true]
    refine ⟨Q[j1], List.getElem_mem hj1_len, ?_⟩
    rw [← List.getD_eq_getElem _ _ hj1_len]
    simpa [m] using hx_nz
  have hk0_lt_x : ¬ k0 < xVal (polyOfBivWord t Q) := by
    intro hx
    exact hne0 (coeff_coeff_eq_zero_of_lt_xVal_eq (polyOfBivWord t Q) j0 hx)
  omega

private theorem stripXWord_equiv (t : ℕ) {Q : List (List ℕ)} (hQ : BivBounded (3 ^ t) Q) :
    polyOfBivWord t (stripXWord (3 ^ t) Q) = stripX (polyOfBivWord t Q) := by
  dsimp only [stripXWord]
  by_cases hz : bivIsZeroWord (3 ^ t) Q = true
  · simp only [hz, ite_true, polyOfBivWord_nil]
    have hQ0 : polyOfBivWord t Q = 0 := (polyOfBivWord_eq_zero_iff t hQ).mpr hz
    rw [hQ0]
    refine poly_eq_of_coeff_eq fun j => poly_eq_of_coeff_eq fun i => ?_
    rw [coeff_coeff_stripX_eq]
    simp
  · have hfalse : bivIsZeroWord (3 ^ t) Q = false := Bool.eq_false_iff.mpr hz
    simp only [hfalse, Bool.false_eq_true, ite_false]
    have hx := xValWord_eq_xVal t hQ hfalse
    refine poly_eq_of_coeff_eq fun j => poly_eq_of_coeff_eq fun i => ?_
    rw [coeff_coeff_stripX_eq, ← hx, coeff_polyOfBivWord, coeff_polyOfBivWord,
      coeff_polyOfRowWord, coeff_polyOfRowWord]
    set k := xValWord (3 ^ t) Q
    by_cases hj : j < Q.length
    · have hQj : (Q.map fun row => row.drop k).getD j [] = Q[j].drop k := by
        rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
      have hQjv : Q.getD j [] = Q[j] := List.getD_eq_getElem _ _ hj
      rw [hQj, hQjv]
      congr 1
      by_cases hi : i < Q[j].length - k
      · rw [List.getD_eq_getElem _ _ (by simp only [List.length_drop]; exact hi), List.getElem_drop,
          List.getD_eq_getElem _ _ (by omega)]
        congr 1
        exact (Nat.add_comm i k).symm
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
          Option.getD_none, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
          Option.getD_none]
    · have hQj : (Q.map fun row => row.drop k).getD j [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hj),
          Option.getD_none]
      have hQjv : Q.getD j [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      rw [hQj, hQjv, List.getD_nil, List.getD_nil]

@[local fun_prop]
private theorem computableInPolyTime_stripXWord {γ : Type} {enc : γ ↪ List Bool}
    {r : γ → ℕ} {Q : γ → List (List ℕ)}
    (hr : ComputableInPolyTime r enc encUnary)
    (hQ : ComputableInPolyTime Q enc (encList (encList encNat))) :
    ComputableInPolyTime (fun x => stripXWord (r x) (Q x)) enc (encList (encList encNat)) := by
  have hxval : ∀ {δ : Type} {e : δ ↪ List Bool} {r' : δ → ℕ} {Q' : δ → List (List ℕ)},
      ComputableInPolyTime r' e encUnary →
      ComputableInPolyTime Q' e (encList (encList encNat)) →
      ComputableInPolyTime (fun x => xValWord (r' x) (Q' x)) e encUnary :=
    fun hr' hQ' => computableInPolyTime_xValWord.comp (hr'.prod hQ')
  polytime [stripXWord]

/-- Mask every element of a row to `2 * r_tr` bits. -/
def maskRowWord (r_tr : ℕ) (row : List ℕ) : List ℕ :=
  row.map fun v => v &&& (2 ^ (2 * r_tr) - 1)

/-- Add two masked polynomial coefficient rows over `TrinomialField`. -/
def addRowWord (r_tr : ℕ) (u v : List ℕ) : List ℕ :=
  let m := 2 ^ (2 * r_tr) - 1
  (List.range (max u.length v.length)).map fun i =>
    gfAddWord (u.getD i 0 &&& m) (v.getD i 0 &&& m)

/-- Multiply a polynomial row by scalar `α : TrinomialField`. -/
def scaleRowWord (r_tr α : ℕ) (row : List ℕ) : List ℕ :=
  row.map fun v => trinomialMul r_tr α v

/-- Horner step for `shiftY`: computes `c(X) + (β + X * Y) * R(X, Y)`. -/
def shiftYStepWord (r_tr β : ℕ) (c : List ℕ) (R : List (List ℕ)) : List (List ℕ) :=
  addRowWord r_tr c (scaleRowWord r_tr β (R.getD 0 [])) ::
    (List.range R.length).map fun j =>
      addRowWord r_tr (scaleRowWord r_tr β (R.getD (j + 1) []))
        (0 :: maskRowWord r_tr (R.getD j []))

/-- Word implementation of `RothRuckenstein.shiftY`. -/
def shiftYWord (r_tr : ℕ) (Q : List (List ℕ)) (β : ℕ) : List (List ℕ) :=
  Q.reverse.foldl (fun R c => shiftYStepWord r_tr β c R) []

private theorem length_addRowWord (r_tr : ℕ) (u v : List ℕ) :
    (addRowWord r_tr u v).length = max u.length v.length := by
  simp [addRowWord]

private theorem rowBounded_addRowWord (r_tr : ℕ) (u v : List ℕ) :
    RowBounded r_tr (addRowWord r_tr u v) := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  have hmask (w : ℕ) : w &&& (2 ^ (2 * r_tr) - 1) < 2 ^ (2 * r_tr) :=
    Nat.and_two_pow_sub_one_eq_mod w (2 * r_tr) ▸ Nat.mod_lt w (Nat.two_pow_pos _)
  exact Nat.xor_lt_two_pow (hmask _) (hmask _)

private theorem bivBounded_shiftYStepWord (r_tr β : ℕ) (c : List ℕ) (R : List (List ℕ)) :
    BivBounded r_tr (shiftYStepWord r_tr β c R) := by
  intro row hrow
  rcases List.mem_cons.mp hrow with rfl | htail
  · exact rowBounded_addRowWord _ _ _
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp htail
    exact rowBounded_addRowWord _ _ _

private theorem bivBounded_shiftYWord (r_tr : ℕ) (Q : List (List ℕ)) (β : ℕ) :
    BivBounded r_tr (shiftYWord r_tr Q β) := by
  dsimp only [shiftYWord]
  cases hrev : Q.reverse with
  | nil =>
    intro _ h; exact absurd h List.not_mem_nil
  | cons c cs =>
    have hlast : ∀ (l R : List (List ℕ)), BivBounded r_tr R →
        BivBounded r_tr (l.foldl (fun R c => shiftYStepWord r_tr β c R) R) := by
      intro l
      induction l with
      | nil => intro R hR; exact hR
      | cons x xs ih =>
        intro R _
        exact ih _ (bivBounded_shiftYStepWord _ _ _ _)
    rw [List.foldl_cons]
    exact hlast cs _ (bivBounded_shiftYStepWord _ _ _ _)

private theorem length_shiftYStepWord (r_tr β : ℕ) (c : List ℕ) (R : List (List ℕ)) :
    (shiftYStepWord r_tr β c R).length = R.length + 1 := by
  simp [shiftYStepWord]

private theorem maxRowLen_shiftYStepWord (r_tr β : ℕ) (c : List ℕ) (R : List (List ℕ)) :
    maxRowLen (shiftYStepWord r_tr β c R) ≤ max c.length (maxRowLen R + 1) := by
  refine maxRowLen_le fun row hrow => ?_
  rcases List.mem_cons.mp hrow with rfl | htail
  · rw [length_addRowWord, scaleRowWord, List.length_map]
    refine max_le (le_max_left _ _) ?_
    by_cases hR : R.length = 0
    · have hnil : R = [] := List.eq_nil_iff_length_eq_zero.mpr hR
      simp [hnil]
    · have hmem : R.getD 0 [] ∈ R := by
        rw [List.getD_eq_getElem _ _ (Nat.pos_of_ne_zero hR)]
        exact List.getElem_mem _
      exact (le_maxRowLen_of_mem hmem).trans ((Nat.le_succ _).trans (le_max_right _ _))
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp htail
    have hj_lt : j < R.length := List.mem_range.mp hj
    rw [length_addRowWord, scaleRowWord, List.length_map, List.length_cons, maskRowWord,
      List.length_map]
    have hj_mem : R.getD j [] ∈ R := by
      rw [List.getD_eq_getElem _ _ hj_lt]
      exact List.getElem_mem hj_lt
    have hj1_le : (R.getD (j + 1) []).length ≤ maxRowLen R := by
      by_cases hj1 : j + 1 < R.length
      · rw [List.getD_eq_getElem _ _ hj1]
        exact le_maxRowLen_of_mem (List.getElem_mem hj1)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        simp
    refine max_le (hj1_le.trans ((Nat.le_succ _).trans (le_max_right _ _))) ?_
    exact (Nat.add_le_add_right (le_maxRowLen_of_mem hj_mem) 1).trans (le_max_right _ _)

private theorem shiftYWord_bounds (r_tr : ℕ) (Q : List (List ℕ)) (β : ℕ) :
    (shiftYWord r_tr Q β).length = Q.length ∧
      maxRowLen (shiftYWord r_tr Q β) ≤ maxRowLen Q + Q.length := by
  dsimp only [shiftYWord]
  have hgen : ∀ (l R : List (List ℕ)),
      (∀ c ∈ l, c.length ≤ maxRowLen Q) →
      (l.foldl (fun R c => shiftYStepWord r_tr β c R) R).length = R.length + l.length ∧
        maxRowLen (l.foldl (fun R c => shiftYStepWord r_tr β c R) R) ≤
          max (maxRowLen Q) (maxRowLen R) + l.length := by
    intro l
    induction l with
    | nil =>
      intro R _
      simp
    | cons c cs ih =>
      intro R hc
      rw [List.foldl_cons, List.length_cons]
      have hc0 := hc c List.mem_cons_self
      have hsub := ih (shiftYStepWord r_tr β c R) fun x hx => hc x (List.mem_cons_of_mem _ hx)
      rw [length_shiftYStepWord] at hsub
      refine ⟨by omega, hsub.2.trans ?_⟩
      have hstep := maxRowLen_shiftYStepWord r_tr β c R
      have hc0_le : c.length ≤ max (maxRowLen Q) (maxRowLen R) + 1 :=
        hc0.trans ((le_max_left _ (maxRowLen R)).trans (Nat.le_succ _))
      have hr_le : maxRowLen R + 1 ≤ max (maxRowLen Q) (maxRowLen R) + 1 :=
        Nat.add_le_add_right (le_max_right (maxRowLen Q) (maxRowLen R)) 1
      have hmax : max (maxRowLen Q) (maxRowLen (shiftYStepWord r_tr β c R)) ≤
          max (maxRowLen Q) (maxRowLen R) + 1 :=
        max_le ((le_max_left _ (maxRowLen R)).trans (Nat.le_succ _))
          (hstep.trans (max_le hc0_le hr_le))
      omega
  have hres := hgen Q.reverse [] fun c hc => le_maxRowLen_of_mem (List.mem_reverse.mp hc)
  simpa [maxRowLen] using hres

private theorem polyOfRowWord_maskRow (t : ℕ) (row : List ℕ) :
    polyOfRowWord t (maskRowWord (3 ^ t) row) = polyOfRowWord t row := by
  refine poly_eq_of_coeff_eq fun i => ?_
  rw [coeff_polyOfRowWord, coeff_polyOfRowWord, maskRowWord]
  by_cases hi : i < row.length
  · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getD_eq_getElem _ _ hi]
    apply (TrinomialField.equivFin t).injective
    apply Fin.ext
    simp only [fieldOfWord, Equiv.apply_symm_apply, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

private theorem polyOfRowWord_addRow (t : ℕ) (u v : List ℕ) :
    polyOfRowWord t (addRowWord (3 ^ t) u v) = polyOfRowWord t u + polyOfRowWord t v := by
  refine poly_eq_of_coeff_eq fun i => ?_
  rw [Polynomial.coeff_add, coeff_polyOfRowWord, coeff_polyOfRowWord, coeff_polyOfRowWord,
    addRowWord]
  have hmask_lt (x : ℕ) : x &&& (2 ^ (2 * 3 ^ t) - 1) < 2 ^ (2 * 3 ^ t) :=
    Nat.and_two_pow_sub_one_eq_mod x (2 * 3 ^ t) ▸ Nat.mod_lt x (Nat.two_pow_pos _)
  have hfield_mask (x : ℕ) : fieldOfWord t (x &&& (2 ^ (2 * 3 ^ t) - 1)) = fieldOfWord t x := by
    apply (TrinomialField.equivFin t).injective
    apply Fin.ext
    simp only [fieldOfWord, Equiv.apply_symm_apply, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  by_cases hi : i < max u.length v.length
  · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
    apply (TrinomialField.equivFin t).injective
    apply Fin.ext
    rw [TrinomialField.val_equivFin_add, gfAddWord,
      val_equivFin_fieldOfWord t (Nat.xor_lt_two_pow (hmask_lt _) (hmask_lt _)),
      ← hfield_mask (u.getD i 0), ← hfield_mask (v.getD i 0),
      val_equivFin_fieldOfWord t (hmask_lt _), val_equivFin_fieldOfWord t (hmask_lt _)]
  · have hgu : u.getD i 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    have hgv : v.getD i 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      hgu, hgv, fieldOfWord_zero, add_zero]

private theorem polyOfRowWord_scaleRow (t : ℕ) (β : TrinomialField t) (row : List ℕ) :
    polyOfRowWord t (scaleRowWord (3 ^ t) (TrinomialField.equivFin t β).val row) =
      Polynomial.C β * polyOfRowWord t row := by
  refine poly_eq_of_coeff_eq fun i => ?_
  rw [Polynomial.coeff_C_mul, coeff_polyOfRowWord, coeff_polyOfRowWord, scaleRowWord]
  by_cases hi : i < row.length
  · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getD_eq_getElem _ _ hi]
    apply (TrinomialField.equivFin t).injective
    apply Fin.ext
    rw [val_equivFin_fieldOfWord t (trinomialMul_lt _ _ _)]
    have hfield : trinomialMul (3 ^ t) (TrinomialField.equivFin t β).val row[i] =
        trinomialMul (3 ^ t) (TrinomialField.equivFin t β).val
          (TrinomialField.equivFin t (fieldOfWord t row[i])).val := by
      simp only [trinomialMul, fieldOfWord, Equiv.apply_symm_apply, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod]
    rw [hfield, trinomialMul_equivFin]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
      fieldOfWord_zero, mul_zero]

private theorem polyOfBivWord_shiftYStep (t : ℕ) (β : TrinomialField t)
    (c : List ℕ) (R : List (List ℕ)) :
    polyOfBivWord t (shiftYStepWord (3 ^ t) (TrinomialField.equivFin t β).val c R) =
      Polynomial.C (polyOfRowWord t c) +
        (Polynomial.C (Polynomial.C β) + Polynomial.C Polynomial.X * Polynomial.X) *
          polyOfBivWord t R := by
  refine poly_eq_of_coeff_eq fun k => ?_
  rw [coeff_polyOfBivWord, shiftYStepWord, Polynomial.coeff_add, add_mul, Polynomial.coeff_add,
    Polynomial.coeff_C_mul]
  have hmulX :
      ((Polynomial.C Polynomial.X * Polynomial.X) * polyOfBivWord t R).coeff k =
        if 0 < k then Polynomial.X * (polyOfBivWord t R).coeff (k - 1) else 0 := by
    rw [mul_assoc, Polynomial.coeff_C_mul]
    cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_X_mul]
  rw [hmulX]
  cases k with
  | zero =>
    simp only [List.getD_cons_zero, Polynomial.coeff_C_zero, lt_self_iff_false, ite_false,
      add_zero]
    rw [polyOfRowWord_addRow, polyOfRowWord_scaleRow, coeff_polyOfBivWord]
  | succ k =>
    simp only [Nat.succ_pos', ite_true, Polynomial.coeff_C_succ, zero_add,
      List.getD_cons_succ, Nat.add_sub_cancel]
    by_cases hk : k < R.length
    · rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]
      have hzero : polyOfRowWord t (0 :: maskRowWord (3 ^ t) (R.getD k [])) =
          Polynomial.X * polyOfRowWord t (R.getD k []) := by
        rw [polyOfRowWord, List.map_cons, polyOfCoeffs_cons, fieldOfWord_zero, Polynomial.C_0,
          zero_add]
        exact congrArg (Polynomial.X * ·) (polyOfRowWord_maskRow t _)
      rw [polyOfRowWord_addRow, polyOfRowWord_scaleRow, hzero,
        coeff_polyOfBivWord, coeff_polyOfBivWord]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
        polyOfRowWord_nil, coeff_polyOfBivWord, coeff_polyOfBivWord,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
        polyOfRowWord_nil, mul_zero, mul_zero, add_zero]

private theorem shiftYWord_equiv (t : ℕ) (Q : List (List ℕ)) (β : TrinomialField t) :
    polyOfBivWord t (shiftYWord (3 ^ t) Q (TrinomialField.equivFin t β).val) =
      shiftY (polyOfBivWord t Q) β := by
  have hinf : Infinite (Polynomial (TrinomialField t)) :=
    Infinite.of_injective (fun n : ℕ => (Polynomial.X : Polynomial (TrinomialField t)) ^ n)
      fun m n h => by
        simpa using congrArg (fun p : Polynomial (TrinomialField t) => p.natDegree) h
  dsimp only [shiftYWord]
  induction Q with
  | nil =>
    rw [List.reverse_nil, List.foldl_nil, polyOfBivWord_nil]
    refine Polynomial.funext fun P => ?_
    rw [eval_shiftY, Polynomial.eval_zero, Polynomial.eval_zero]
  | cons c cs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      polyOfBivWord_shiftYStep, ih, polyOfBivWord_cons]
    refine Polynomial.funext fun P => ?_
    simp only [eval_shiftY, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X]

private theorem computableInPolyTime_shiftYStepWord :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List ℕ)) × List ℕ => shiftYStepWord p.1.1.1 p.1.1.2 p.2 p.1.2)
      (encProd (encProd (encProd encUnary encNat) (encList (encList encNat))) (encList encNat))
      (encList (encList encNat)) := by
  let StepIn := ((ℕ × ℕ) × List (List ℕ)) × List ℕ
  let encStep : StepIn ↪ List Bool :=
    encProd (encProd (encProd encUnary encNat) (encList (encList encNat))) (encList encNat)
  have hscale : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => scaleRowWord q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encNat) (encList encNat)) (encList encNat) := by
    polytime [scaleRowWord]
  have hmask : ComputableInPolyTime (fun q : ℕ × List ℕ => maskRowWord q.1 q.2)
      (encProd encUnary (encList encNat)) (encList encNat) := by
    polytime [maskRowWord]
  have hadd : ComputableInPolyTime (fun q : (ℕ × List ℕ) × List ℕ => addRowWord q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encList encNat)) (encList encNat)) (encList encNat) := by
    polytime [addRowWord, gfAddWord]
  have hhead : ComputableInPolyTime
      (fun p : StepIn => addRowWord p.1.1.1 p.2 (scaleRowWord p.1.1.1 p.1.1.2 (p.1.2.getD 0 [])))
      encStep (encList encNat) := by
    have hs : ComputableInPolyTime
        (fun p : StepIn => scaleRowWord p.1.1.1 p.1.1.2 (p.1.2.getD 0 []))
        encStep (encList encNat) :=
      hscale.comp (g := fun p : StepIn => ((p.1.1.1, p.1.1.2), p.1.2.getD 0 [])) (by polytime)
    exact hadd.comp
      (g := fun p : StepIn => ((p.1.1.1, p.2), scaleRowWord p.1.1.1 p.1.1.2 (p.1.2.getD 0 [])))
      (by polytime)
  have htail_entry : ComputableInPolyTime
      (fun q : StepIn × ℕ =>
        addRowWord q.1.1.1.1
          (scaleRowWord q.1.1.1.1 q.1.1.1.2 (q.1.1.2.getD (q.2 + 1) []))
          (0 :: maskRowWord q.1.1.1.1 (q.1.1.2.getD q.2 [])))
      (encProd encStep encUnary) (encList encNat) := by
    have hs : ComputableInPolyTime
        (fun q : StepIn × ℕ => scaleRowWord q.1.1.1.1 q.1.1.1.2 (q.1.1.2.getD (q.2 + 1) []))
        (encProd encStep encUnary) (encList encNat) :=
      hscale.comp (g := fun q : StepIn × ℕ => ((q.1.1.1.1, q.1.1.1.2), q.1.1.2.getD (q.2 + 1) []))
        (by polytime)
    have hm : ComputableInPolyTime
        (fun q : StepIn × ℕ => maskRowWord q.1.1.1.1 (q.1.1.2.getD q.2 []))
        (encProd encStep encUnary) (encList encNat) :=
      hmask.comp (g := fun q : StepIn × ℕ => (q.1.1.1.1, q.1.1.2.getD q.2 [])) (by polytime)
    exact hadd.comp
      (g := fun q : StepIn × ℕ =>
        ((q.1.1.1.1, scaleRowWord q.1.1.1.1 q.1.1.1.2 (q.1.1.2.getD (q.2 + 1) [])),
          0 :: maskRowWord q.1.1.1.1 (q.1.1.2.getD q.2 [])))
      (by polytime)
  polytime [shiftYStepWord]

private theorem computableInPolyTime_shiftYWord :
    ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × ℕ => shiftYWord p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList (encList encNat))) encNat)
      (encList (encList encNat)) := by
  let encRQ := encProd encUnary (encList (encList encNat))
  let encIn := encProd encRQ encNat
  have hmax : ComputableInPolyTime (fun p : (ℕ × List (List ℕ)) × ℕ => maxRowLen p.1.2)
      encIn encUnary := by
    polytime
  have hfold := (foldlWith_spec (encIn := encIn) (encA := encList encNat)
    (encB := encList (encList encNat)) (encL := encList (encList encNat))
    (encP := encProd encUnary encNat)
    (par := fun p => (p.1.1, p.2)) (list := fun p => p.1.2.reverse)
    (init := fun _ => []) (step := fun rb R c => shiftYStepWord rb.1 rb.2 c R)
    (by polytime) (by polytime) (by polytime) computableInPolyTime_shiftYStepWord
    (fun p l st =>
      BivBounded p.1.1 st ∧ st.length = l.length ∧
        maxRowLen st ≤ maxRowLen p.1.2 + l.length)
    (fun _ => ⟨fun _ h => absurd h List.not_mem_nil, rfl, by simp [maxRowLen]⟩)
    (fun p l st c hc_mem hinv => by
      have hc_in : c ∈ p.1.2 := by
        obtain ⟨tl, htl⟩ := hc_mem
        have hmem : c ∈ p.1.2.reverse := by
          rw [← htl]
          simp
        exact List.mem_reverse.mp hmem
      refine ⟨bivBounded_shiftYStepWord _ _ _ _, by simp [length_shiftYStepWord, hinv.2.1], ?_⟩
      have hstep := maxRowLen_shiftYStepWord p.1.1 p.2 c st
      have hc_le : c.length ≤ maxRowLen p.1.2 := le_maxRowLen_of_mem hc_in
      have hle : max c.length (maxRowLen st + 1) ≤ maxRowLen p.1.2 + (l.length + 1) :=
        max_le (hc_le.trans (by omega)) (by omega)
      simpa [List.length_append, List.length_singleton] using hstep.trans hle)
    (size := fun p =>
      p.1.2.length * (2 * ((maxRowLen p.1.2 + p.1.2.length) * (4 * p.1.1 + 1)) + 1))
    (by growth_poly)
    (fun p l st hpref hinv => by
      have hlen_l : l.length ≤ p.1.2.length := by
        simpa using hpref.length_le
      exact length_encList_biv_le hinv.1 (hinv.2.1 ▸ hlen_l)
        (hinv.2.2.trans (Nat.add_le_add_left hlen_l _)))).1
  exact hfold.of_enc_eq fun _ => rfl

/-- Single breadth-first Roth–Ruckenstein expansion step at word level. -/
def rrStepWord (r_tr Qsize : ℕ)
    (L : List (List ℕ × List (List ℕ))) : List (List ℕ × List (List ℕ)) :=
  (List.range (L.length * Qsize)).foldl (fun acc idx =>
    let p := L.getD (idx / Qsize) ([], [])
    let mβ := (idx % Qsize) &&& (2 ^ (2 * r_tr) - 1)
    if evalPolyGFWord r_tr (evalZeroPolyWord p.2) mβ == 0 then
      acc ++ [(p.1 ++ [mβ], stripXWord r_tr (shiftYWord r_tr p.2 mβ))]
    else acc) []

/-- Iterated `k_rs`-step Roth–Ruckenstein frontier over word pairs `(pref, Q_s)`. -/
def rrLevelsWord (r_tr Qsize k_rs : ℕ) (Q : List (List ℕ)) :
    List (List ℕ × List (List ℕ)) :=
  (rrStepWord r_tr Qsize)^[k_rs]
    (if bivIsZeroWord r_tr Q then [] else [([], stripXWord r_tr Q)])

/-- Word-level Roth–Ruckenstein roots extracted at `Y = 0` after `k_rs` steps. -/
def rrRootsWord (r_tr Qsize k_rs : ℕ) (Q : List (List ℕ)) : List (List ℕ) :=
  ((rrLevelsWord r_tr Qsize k_rs Q).filter fun p =>
    rowIsZeroWord r_tr (p.2.getD 0 [])).map Prod.fst

private theorem rrStepWord_eq_flatMap (r_tr Qsize : ℕ)
    (L : List (List ℕ × List (List ℕ))) :
    rrStepWord r_tr Qsize L =
      L.flatMap fun p =>
        ((List.range Qsize).filter fun β =>
          evalPolyGFWord r_tr (evalZeroPolyWord p.2) (β &&& (2 ^ (2 * r_tr) - 1)) == 0).map
            fun β =>
              let mβ := β &&& (2 ^ (2 * r_tr) - 1)
              (p.1 ++ [mβ], stripXWord r_tr (shiftYWord r_tr p.2 mβ)) := by
  rw [rrStepWord]
  have h1 := foldl_range_mul_eq L.length Qsize
    (fun i β =>
      evalPolyGFWord r_tr (evalZeroPolyWord (L.getD i ([], [])).2)
        (β &&& (2 ^ (2 * r_tr) - 1)) == 0)
    (fun i β =>
      let p := L.getD i ([], [])
      let mβ := β &&& (2 ^ (2 * r_tr) - 1)
      (p.1 ++ [mβ], stripXWord r_tr (shiftYWord r_tr p.2 mβ))) []
  rw [List.nil_append] at h1
  have hcongr :
      (List.range L.length).flatMap (fun i =>
        ((List.range Qsize).filter fun β =>
          evalPolyGFWord r_tr (evalZeroPolyWord (L.getD i ([], [])).2)
            (β &&& (2 ^ (2 * r_tr) - 1)) == 0).map fun β =>
          let p := L.getD i ([], [])
          let mβ := β &&& (2 ^ (2 * r_tr) - 1)
          (p.1 ++ [mβ], stripXWord r_tr (shiftYWord r_tr p.2 mβ))) =
      L.flatMap (fun p =>
        ((List.range Qsize).filter fun β =>
          evalPolyGFWord r_tr (evalZeroPolyWord p.2) (β &&& (2 ^ (2 * r_tr) - 1)) == 0).map
            fun β =>
              let mβ := β &&& (2 ^ (2 * r_tr) - 1)
              (p.1 ++ [mβ], stripXWord r_tr (shiftYWord r_tr p.2 mβ))) := by
    have hof : L = (List.range L.length).map fun i => L.getD i ([], []) := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      have hilt : i < L.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_range]
      exact (List.getD_eq_getElem L ([], []) hilt).symm
    conv_rhs => rw [hof, List.flatMap_map]
  exact h1.trans hcongr

private theorem evalPolyGFWord_evalZeroPolyWord_beq_zero_iff (t : ℕ) {Q : List (List ℕ)}
    (hQ : BivBounded (3 ^ t) Q) {β : ℕ} (hβ : β < 2 ^ (2 * 3 ^ t)) :
    (evalPolyGFWord (3 ^ t) (evalZeroPolyWord Q) (β &&& (2 ^ (2 * 3 ^ t) - 1)) == 0) = true ↔
      (evalZeroPoly (polyOfBivWord t Q)).eval (fieldOfWord t β) = 0 := by
  have hmask : β &&& (2 ^ (2 * 3 ^ t) - 1) = β := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hβ]
  rw [hmask, beq_iff_eq]
  have hval : (TrinomialField.equivFin t (fieldOfWord t β)).val = β :=
    val_equivFin_fieldOfWord t hβ
  have hev : evalPolyGFWord (3 ^ t) (evalZeroPolyWord Q) β =
      (TrinomialField.equivFin t
        ((evalZeroPoly (polyOfBivWord t Q)).eval (fieldOfWord t β))).val := by
    conv_lhs => rw [← hval]
    rw [evalPolyGFWord_polyOfRowWord t (rowBounded_evalZeroPolyWord hQ), evalZeroPolyWord_equiv]
  rw [hev]
  constructor
  · intro h0
    apply (TrinomialField.equivFin t).injective
    apply Fin.ext
    rw [h0, equivFin_zero_trinomial]
  · intro h0
    rw [h0, equivFin_zero_trinomial]

private theorem polyOfBivWord_stripXWord_shiftYWord (t : ℕ) (Q : List (List ℕ)) {β : ℕ}
    (hβ : β < 2 ^ (2 * 3 ^ t)) :
    polyOfBivWord t
        (stripXWord (3 ^ t) (shiftYWord (3 ^ t) Q (β &&& (2 ^ (2 * 3 ^ t) - 1)))) =
      stripX (shiftY (polyOfBivWord t Q) (fieldOfWord t β)) := by
  have hmask : β &&& (2 ^ (2 * 3 ^ t) - 1) = β := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hβ]
  rw [hmask, stripXWord_equiv t (bivBounded_shiftYWord _ _ _)]
  conv_lhs => rw [← val_equivFin_fieldOfWord t hβ]
  rw [shiftYWord_equiv]

private theorem rrLevelsWord_rowBounds (r_tr Qsize : ℕ) (Q : List (List ℕ)) (s : ℕ)
    (hQ : BivBounded r_tr Q) :
    ∀ p ∈ rrLevelsWord r_tr Qsize s Q,
      RowBounded r_tr p.1 ∧
      BivBounded r_tr p.2 ∧
      p.1.length = s ∧
      p.2.length ≤ Q.length ∧
      maxRowLen p.2 ≤ maxRowLen Q + s * Q.length := by
  induction s with
  | zero =>
    intro p hp
    rw [rrLevelsWord, Function.iterate_zero, id_eq] at hp
    by_cases hz : bivIsZeroWord r_tr Q = true
    · simp [hz] at hp
    · simp only [hz, Bool.false_eq_true, ite_false, List.mem_singleton] at hp
      subst hp
      exact ⟨fun _ h => absurd h List.not_mem_nil, bivBounded_stripXWord hQ, rfl,
        length_stripXWord_le r_tr Q, (maxRowLen_stripXWord_le r_tr Q).trans (by simp)⟩
  | succ s ih =>
    intro p hp
    rw [rrLevelsWord, Function.iterate_succ_apply', ← rrLevelsWord, rrStepWord_eq_flatMap] at hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at hp
    obtain ⟨q, hq, β, _, rfl⟩ := hp
    obtain ⟨hq1, hq2, hq1_len, hq2_len, hq2_cols⟩ := ih q hq
    refine ⟨fun v hv => ?_, bivBounded_stripXWord (bivBounded_shiftYWord _ _ _), ?_, ?_, ?_⟩
    · rcases List.mem_append.mp hv with h1 | h2
      · exact hq1 v h1
      · rw [List.mem_singleton] at h2
        subst h2
        exact Nat.and_two_pow_sub_one_eq_mod β (2 * r_tr) ▸ Nat.mod_lt β (Nat.two_pow_pos _)
    · simp [hq1_len]
    · exact (length_stripXWord_le _ _).trans
        ((shiftYWord_bounds _ _ _).1.le.trans hq2_len)
    · have h1 := (maxRowLen_stripXWord_le r_tr _).trans
        (shiftYWord_bounds r_tr q.2 (β &&& (2 ^ (2 * r_tr) - 1))).2
      calc maxRowLen (stripXWord r_tr (shiftYWord r_tr q.2 (β &&& (2 ^ (2 * r_tr) - 1))))
          ≤ maxRowLen q.2 + q.2.length := h1
        _ ≤ (maxRowLen Q + s * Q.length) + Q.length := Nat.add_le_add hq2_cols hq2_len
        _ = maxRowLen Q + (s + 1) * Q.length := by rw [Nat.succ_mul]; omega

private theorem rrLevelsWord_equiv (t : ℕ) {Q : List (List ℕ)} (hQ : BivBounded (3 ^ t) Q)
    (s : ℕ) :
    (rrLevelsWord (3 ^ t) (2 ^ (2 * 3 ^ t)) s Q).map
        (fun p => (p.1.map (fieldOfWord t), polyOfBivWord t p.2)) =
      rrLevels (enumTrinomialField t) (polyOfBivWord t Q) s := by
  induction s with
  | zero =>
    rw [rrLevelsWord, Function.iterate_zero, id_eq, rrLevels_zero]
    by_cases hz : bivIsZeroWord (3 ^ t) Q = true
    · rw [ite_eq_left hz, ite_eq_left ((polyOfBivWord_eq_zero_iff t hQ).mpr hz)]
      rfl
    · have hne : polyOfBivWord t Q ≠ 0 := fun h0 =>
        hz ((polyOfBivWord_eq_zero_iff t hQ).mp h0)
      rw [ite_eq_right hz, ite_eq_right hne]
      simp [stripXWord_equiv t hQ]
  | succ s ih =>
    rw [rrLevelsWord, Function.iterate_succ_apply', ← rrLevelsWord, rrStepWord_eq_flatMap,
      rrLevels_succ, ← ih, List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun p hp => ?_
    have hp_bd : BivBounded (3 ^ t) p.2 := (rrLevelsWord_rowBounds _ _ Q s hQ p hp).2.1
    dsimp only [enumTrinomialField]
    rw [List.map_map, list_filter_map_eq, list_filter_map_eq, List.flatMap_map]
    refine List.flatMap_congr fun β hβ => ?_
    have hβ_lt : β < 2 ^ (2 * 3 ^ t) := List.mem_range.mp hβ
    have hmask : β &&& (2 ^ (2 * 3 ^ t) - 1) = β := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hβ_lt]
    have hfield : fieldOfWord t β = (TrinomialField.equivFin t).symm ⟨β, hβ_lt⟩ := by
      simp only [fieldOfWord, hmask]
    have hcond :
        (evalPolyGFWord (3 ^ t) (evalZeroPolyWord p.2) (β &&& (2 ^ (2 * 3 ^ t) - 1)) == 0) =
          decide ((evalZeroPoly (polyOfBivWord t p.2)).eval
            ((TrinomialField.equivFin t).symm ⟨β, hβ_lt⟩) = 0) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq,
        evalPolyGFWord_evalZeroPolyWord_beq_zero_iff t hp_bd hβ_lt, hfield]
    simp only [Function.comp_def, hβ_lt, ↓reduceDIte, hcond]
    split_ifs
    · rw [List.map_append, List.map_singleton,
        polyOfBivWord_stripXWord_shiftYWord t p.2 hβ_lt, hmask, hfield]
    · rfl

private theorem computableInPolyTime_rrStepWord :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ × List (List ℕ)) => rrStepWord p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary)
        (encList (encProd (encList encNat) (encList (encList encNat)))))
      (encList (encProd (encList encNat) (encList (encList encNat)))) := by
  simp_rw [rrStepWord_eq_flatMap]
  let encPairItem := encProd (encList encNat) (encList (encList encNat))
  let encIn := encProd (encProd encUnary encUnary) (encList encPairItem)
  let InnerIn := (((ℕ × ℕ) × List (List ℕ × List (List ℕ))) × (List ℕ × List (List ℕ))) × ℕ
  let encInner : InnerIn ↪ List Bool := encProd (encProd encIn encPairItem) encUnary
  have hmβ : ComputableInPolyTime
      (fun q : InnerIn => q.2 &&& (2 ^ (2 * q.1.1.1.1) - 1)) encInner encNat := by
    have hβ : ComputableInPolyTime (fun q : InnerIn => q.2) encInner encNat :=
      unary_to_binary.comp (g := fun q : InnerIn => q.2) (by polytime)
    exact binary_and' hβ (by polytime)
  have hsh : ComputableInPolyTime
      (fun q : InnerIn => shiftYWord q.1.1.1.1 q.1.2.2 (q.2 &&& (2 ^ (2 * q.1.1.1.1) - 1)))
      encInner (encList (encList encNat)) :=
    computableInPolyTime_shiftYWord.comp
      (g := fun q : InnerIn => ((q.1.1.1.1, q.1.2.2), q.2 &&& (2 ^ (2 * q.1.1.1.1) - 1)))
      (by polytime)
  polytime [evalZeroPolyWord]

private theorem computableInPolyTime_rrLevelsWord {γ : Type} {encIn : γ ↪ List Bool}
    {r_tr Qsize k_rs : γ → ℕ} {Q : γ → List (List ℕ)}
    (hr : ComputableInPolyTime r_tr encIn encUnary)
    (hQsize : ComputableInPolyTime Qsize encIn encUnary)
    (hk : ComputableInPolyTime k_rs encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn (encList (encList encNat)))
    (ht : ∀ a, ∃ t, r_tr a = 3 ^ t ∧ Qsize a = 2 ^ (2 * 3 ^ t))
    (hBiv : ∀ a, BivBounded (r_tr a) (Q a)) :
    ComputableInPolyTime (fun a => rrLevelsWord (r_tr a) (Qsize a) (k_rs a) (Q a))
      encIn (encList (encProd (encList encNat) (encList (encList encNat)))) := by
  let encPairItem := encProd (encList encNat) (encList (encList encNat))
  let encL := encList encPairItem
  have hiter := (iterateWith_spec (encIn := encIn) (encPar := encProd encUnary encUnary)
    (encState := encL) (par := fun a => (r_tr a, Qsize a)) (count := k_rs)
    (init := fun a => if bivIsZeroWord (r_tr a) (Q a) then []
      else [([], stripXWord (r_tr a) (Q a))])
    (step := fun rq L => rrStepWord rq.1 rq.2 L)
    (by polytime) hk (by polytime) computableInPolyTime_rrStepWord
    (fun a i L => L = rrLevelsWord (r_tr a) (Qsize a) i (Q a))
    (fun a => by simp [rrLevelsWord])
    (fun a i L _ hL => by
      subst hL
      simp [rrLevelsWord, Function.iterate_succ_apply'])
    (size := fun a =>
      ((encList (encList encNat) (Q a)).length + 1) *
        (2 * (2 * (k_rs a * (4 * r_tr a + 1)) +
          ((encList (encList encNat) (Q a)).length *
            (2 * (((encList (encList encNat) (Q a)).length +
              k_rs a * (encList (encList encNat) (Q a)).length) * (4 * r_tr a + 1)) + 1)) + 2) + 1))
    (by growth_poly)
    (fun a i L hi hL => by
      subst hL
      obtain ⟨t, ht_r, ht_Q⟩ := ht a
      have hBiv_t : BivBounded (3 ^ t) (Q a) := ht_r ▸ hBiv a
      have hlen : (rrLevelsWord (r_tr a) (Qsize a) i (Q a)).length ≤ (Q a).length + 1 := by
        rw [ht_r, ht_Q]
        cases i with
        | zero =>
          rw [rrLevelsWord, Function.iterate_zero, id_eq]
          split_ifs <;> simp
        | succ i =>
          have heq := congrArg List.length (rrLevelsWord_equiv t hBiv_t (i + 1))
          rw [List.length_map] at heq
          rw [heq]
          exact (length_rrLevels_le (nodup_enumTrinomialField t) (polyOfBivWord t (Q a))
            (Nat.succ_pos i)).trans ((natDegree_polyOfBivWord_le t (Q a)).trans (Nat.le_succ _))
      have hN_len : (Q a).length ≤ (encList (encList encNat) (Q a)).length :=
        q_len_le_encList_len (Q a)
      have hM_len : maxRowLen (Q a) ≤ (encList (encList encNat) (Q a)).length :=
        maxRowLen_le fun row hrow => row_len_le_encList_len (Q a) hrow
      have hsz := length_encList_le encPairItem
        (rrLevelsWord (r_tr a) (Qsize a) i (Q a))
        (b := 2 * (k_rs a * (4 * r_tr a + 1)) +
          ((encList (encList encNat) (Q a)).length *
            (2 * (((encList (encList encNat) (Q a)).length +
              k_rs a * (encList (encList encNat) (Q a)).length) * (4 * r_tr a + 1)) + 1)) + 2)
        fun item hitem => by
          obtain ⟨h1, h2, h3, h4, h5⟩ := rrLevelsWord_rowBounds (r_tr a) (Qsize a) (Q a) i
            (hBiv a) item hitem
          have hi1 : (encList encNat item.1).length ≤ k_rs a * (4 * r_tr a + 1) :=
            length_encList_row_le h1 (h3 ▸ hi)
          have hi2 : (encList (encList encNat) item.2).length ≤
              (encList (encList encNat) (Q a)).length *
                (2 * (((encList (encList encNat) (Q a)).length +
                  k_rs a * (encList (encList encNat) (Q a)).length) * (4 * r_tr a + 1)) + 1) :=
            length_encList_biv_le h2 (h4.trans hN_len)
              (h5.trans (Nat.add_le_add hM_len (Nat.mul_le_mul hi hN_len)))
          enc_len [encPairItem]
      exact hsz.trans (Nat.mul_le_mul_right _ (hlen.trans (Nat.add_le_add_right hN_len 1))))).1
  exact hiter.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_rrRootsWord {γ : Type} {encIn : γ ↪ List Bool}
    {r_tr Qsize k_rs : γ → ℕ} {Q : γ → List (List ℕ)}
    (hr : ComputableInPolyTime r_tr encIn encUnary)
    (hQsize : ComputableInPolyTime Qsize encIn encUnary)
    (hk : ComputableInPolyTime k_rs encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn (encList (encList encNat)))
    (ht : ∀ a, ∃ t, r_tr a = 3 ^ t ∧ Qsize a = 2 ^ (2 * 3 ^ t))
    (hBiv : ∀ a, BivBounded (r_tr a) (Q a)) :
    ComputableInPolyTime (fun a => rrRootsWord (r_tr a) (Qsize a) (k_rs a) (Q a))
      encIn (encList (encList encNat)) := by
  have hlev := computableInPolyTime_rrLevelsWord hr hQsize hk hQ ht hBiv
  polytime [rrRootsWord]

/-! ### 4. Concatenated RS ∘ Hadamard encoder, decoder, and `ListDecodes` -/

/-- Word-level concatenated RS ∘ Hadamard codeword evaluation at `zBits`. -/
def rsHadamardEncodeWord (r_tr k_rs : ℕ) (xBits zBits : List Bool) : Bool :=
  let w := 2 * r_tr
  let cs := (List.range k_rs).map fun i => Turing.MultiTapeTM.ofBits ((xBits.drop (i * w)).take w)
  let α := Turing.MultiTapeTM.ofBits (zBits.take w)
  let β := Turing.MultiTapeTM.ofBits ((zBits.drop w).take w)
  hadamardDotWord (evalPolyGFWord r_tr cs α) β

/-- Convert natural `v` into `w` LSB-first Booleans (`v.testBit 0, ..., v.testBit (w - 1)`). -/
def wordToLowBits (w v : ℕ) : List Bool :=
  (List.range w).map fun j => v.bits.getD j false

/-- Flatten `k_rs` word coefficients (`< 2 ^ w`) into `k_rs * w` LSB-first Booleans. -/
def wordsToBits (k_rs w : ℕ) (cs : List ℕ) : List Bool :=
  (List.range k_rs).foldl (fun acc i => acc ++ wordToLowBits w (cs.getD i 0)) []

/-- Word-level Sudan + Roth–Ruckenstein candidate root list. -/
def rsHadamardRootsWord (r_tr Qsize k_rs M : ℕ) (table : List Bool) : List (List ℕ) :=
  rrRootsWord r_tr Qsize k_rs (sudanBoxBivWord r_tr Qsize M table)

/-- Word-level `k`-th decoded `k_rs * (2 * r_tr)`-bit message from `rsHadamardRootsWord`. -/
def rsHadamardDecodeWord (r_tr Qsize k_rs M : ℕ) (table : List Bool) (k : ℕ) : List Bool :=
  wordsToBits k_rs (2 * r_tr) ((rsHadamardRootsWord r_tr Qsize k_rs M table).getD k [])

theorem computableInPolyTime_rsHadamardEncodeWord {γ : Type} {encIn : γ ↪ List Bool}
    {r_tr k_rs : γ → ℕ} {xBits zBits : γ → List Bool}
    (hr : ComputableInPolyTime r_tr encIn encUnary)
    (hk : ComputableInPolyTime k_rs encIn encUnary)
    (hx : ComputableInPolyTime xBits encIn encBits)
    (hz : ComputableInPolyTime zBits encIn encBits) :
    ComputableInPolyTime
      (fun a => rsHadamardEncodeWord (r_tr a) (k_rs a) (xBits a) (zBits a))
      encIn encBool := by
  polytime [rsHadamardEncodeWord]

private theorem computableInPolyTime_wordsToBits :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => wordsToBits p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) (encList encNat)) encBits := by
  let encIn := encProd (encProd encUnary encUnary) (encList encNat)
  let step : (ℕ × List ℕ) → List Bool → ℕ → List Bool :=
    fun wcs acc i => acc ++ wordToLowBits wcs.1 (wcs.2.getD i 0)
  have hword : ComputableInPolyTime (fun p : ℕ × ℕ => wordToLowBits p.1 p.2)
      (encProd encUnary encNat) encBits := by
    have hmap : ComputableInPolyTime (fun p : ℕ × ℕ => wordToLowBits p.1 p.2)
        (encProd encUnary encNat) (encList encBool) := by
      polytime [wordToLowBits]
    exact ((bits_encList_polyTime encBool).2.comp hmap).of_enc_eq fun _ => rfl
  have hfold := (foldlWith_spec (encIn := encIn) (encA := encUnary) (encB := encBits)
    (encL := encList encUnary) (encP := encProd encUnary (encList encNat))
    (par := fun p => (p.1.2, p.2)) (list := fun p => List.range p.1.1)
    (init := fun _ => []) (step := step)
    (by polytime) (by polytime) (by polytime) (by polytime [step])
    (fun p l st => st.length = l.length * p.1.2)
    (fun _ => by simp)
    (fun p l st i _ hst => by
      dsimp only [step]
      simp only [List.length_append, wordToLowBits, List.length_map, List.length_range,
        List.length_singleton, Nat.succ_mul]
      omega)
    (size := fun p => p.1.1 * p.1.2)
    (by growth_poly)
    (fun p l st hpref hinv => by
      have hlen_l : l.length ≤ p.1.1 := by simpa using hpref.length_le
      simp only [encBits_apply, hinv]
      exact Nat.mul_le_mul_right _ hlen_l)).1
  exact hfold.of_enc_eq fun _ => rfl

theorem computableInPolyTime_rsHadamardDecodeWord {γ : Type} {encIn : γ ↪ List Bool}
    {r_tr Qsize k_rs M : γ → ℕ} {table : γ → List Bool} {k : γ → ℕ}
    (hr : ComputableInPolyTime r_tr encIn encUnary)
    (hQsize : ComputableInPolyTime Qsize encIn encUnary)
    (hk : ComputableInPolyTime k_rs encIn encUnary)
    (hM : ComputableInPolyTime M encIn encUnary)
    (htbl : ComputableInPolyTime table encIn encBits)
    (hkIdx : ComputableInPolyTime k encIn encUnary)
    (ht : ∀ a, ∃ t, r_tr a = 3 ^ t ∧ Qsize a = 2 ^ (2 * 3 ^ t)) :
    ComputableInPolyTime
      (fun a => rsHadamardDecodeWord (r_tr a) (Qsize a) (k_rs a) (M a) (table a) (k a))
      encIn encBits := by
  have hbiv : ComputableInPolyTime
      (fun a => sudanBoxBivWord (r_tr a) (Qsize a) (M a) (table a))
      encIn (encList (encList encNat)) :=
    computableInPolyTime_sudanBoxBivWord.comp
      (g := fun a => (((r_tr a, Qsize a), M a), table a)) (by polytime)
  have hroots : ComputableInPolyTime
      (fun a => rsHadamardRootsWord (r_tr a) (Qsize a) (k_rs a) (M a) (table a))
      encIn (encList (encList encNat)) :=
    computableInPolyTime_rrRootsWord hr hQsize hk hbiv ht
      fun a => bivBounded_sudanBoxBivWord (r_tr a) (Qsize a) (M a) (table a)
  exact computableInPolyTime_wordsToBits.comp
    (g := fun a => ((k_rs a, 2 * r_tr a),
      (rsHadamardRootsWord (r_tr a) (Qsize a) (k_rs a) (M a) (table a)).getD (k a) []))
    (by polytime)

/-- Polynomial in `(TrinomialField t)[X]` associated to message `x : BitString (k_rs * w)`. -/
noncomputable def rsPolyOfMsg (t k_rs : ℕ) (x : BitString (k_rs * (2 * 3 ^ t))) :
    Polynomial (TrinomialField t) :=
  polyOfCoeffs (List.ofFn fun i : Fin k_rs =>
    (TrinomialField.equivBits t).symm (BitString.block x i))

private theorem degree_rsPolyOfMsg_lt (t k_rs : ℕ) (x : BitString (k_rs * (2 * 3 ^ t))) :
    (rsPolyOfMsg t k_rs x).degree < k_rs := by
  simpa [rsPolyOfMsg] using degree_polyOfCoeffs_lt
    (List.ofFn fun i : Fin k_rs => (TrinomialField.equivBits t).symm (BitString.block x i))

private theorem coeff_rsPolyOfMsg (t k_rs : ℕ) (x : BitString (k_rs * (2 * 3 ^ t)))
    (i : Fin k_rs) :
    (rsPolyOfMsg t k_rs x).coeff i.val =
      (TrinomialField.equivBits t).symm (BitString.block x i) := by
  rw [rsPolyOfMsg, coeff_polyOfCoeffs, List.getD_eq_getElem _ _ (by simp [i.isLt]),
    List.getElem_ofFn]

/-- Concatenated RS ∘ Hadamard encoder over `TrinomialField t`. -/
noncomputable def rsHadamardEncode (t k_rs : ℕ) (x : BitString (k_rs * (2 * 3 ^ t)))
    (z : BitString (2 * (2 * 3 ^ t))) : Bool :=
  let P := rsPolyOfMsg t k_rs x
  let α := (TrinomialField.equivBits t).symm (BitString.block z 0)
  let β := BitString.block z 1
  BitString.hadamardCode (TrinomialField.equivBits t (P.eval α)) β

/-- Concatenated RS ∘ Hadamard Sudan + Roth–Ruckenstein list decoder over `TrinomialField t`. -/
noncomputable def rsHadamardDecode (t k_rs M : ℕ)
    (f : BitString (2 * (2 * 3 ^ t)) → Bool) (k : Fin (4 * M ^ 3)) :
    BitString (k_rs * (2 * 3 ^ t)) :=
  let w := 2 * 3 ^ t
  let table : List Bool :=
    List.ofFn fun i : Fin (2 ^ (2 * w)) => f ((BitString.equivFin (2 * w)).symm i)
  BitString.ofList (k_rs * w) (rsHadamardDecodeWord (3 ^ t) (2 ^ w) k_rs M table k.val)

/-- Concatenated RS ∘ Hadamard `ListCode` over `TrinomialField t`. -/
noncomputable def rsHadamardListCode (t k_rs M : ℕ) :
    ListCode (BitString (k_rs * (2 * 3 ^ t))) (BitString (2 * (2 * 3 ^ t))) Bool (4 * M ^ 3) where
  encode := rsHadamardEncode t k_rs
  decode := rsHadamardDecode t k_rs M

theorem rsHadamardEncode_eq_rsHadamardEncodeWord (t k_rs : ℕ) (xBits zBits : List Bool) :
    rsHadamardEncode t k_rs (BitString.ofList (k_rs * (2 * 3 ^ t)) xBits)
        (BitString.ofList (2 * (2 * 3 ^ t)) zBits) =
      rsHadamardEncodeWord (3 ^ t) k_rs xBits zBits := by
  dsimp only [rsHadamardEncode, rsHadamardEncodeWord]
  set w := 2 * 3 ^ t
  set x := BitString.ofList (k_rs * w) xBits
  set z := BitString.ofList (2 * w) zBits
  have hcs :
      (List.range k_rs).map (fun i => Turing.MultiTapeTM.ofBits ((xBits.drop (i * w)).take w)) =
        (List.ofFn fun i : Fin k_rs => (TrinomialField.equivBits t).symm (BitString.block x i)).map
          fun c => (TrinomialField.equivFin t c).val := by
    rw [List.map_ofFn]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hilt : i < k_rs := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_def]
    rw [ofBits_take_drop_eq_val_equivFin k_rs w xBits hilt, val_equivFin_equivBits_symm]
  have hα_of : Turing.MultiTapeTM.ofBits (zBits.take w) =
      (TrinomialField.equivFin t
        ((TrinomialField.equivBits t).symm (BitString.block z 0))).val := by
    have h0 := ofBits_take_drop_eq_val_equivFin 2 w zBits (i := 0) (by decide)
    simpa [Nat.zero_mul, List.drop_zero, val_equivFin_equivBits_symm, z, w] using h0
  have hβ_of : Turing.MultiTapeTM.ofBits ((zBits.drop w).take w) =
      (BitString.equivFin w (BitString.block z 1)).val := by
    have h1 := ofBits_take_drop_eq_val_equivFin 2 w zBits (i := 1) (by decide)
    simpa [Nat.one_mul, z, w] using h1
  rw [hcs, hα_of, hβ_of]
  change BitString.hadamardCode
      (TrinomialField.equivBits t
        ((rsPolyOfMsg t k_rs x).eval ((TrinomialField.equivBits t).symm (BitString.block z 0))))
      (BitString.block z 1) =
    hadamardDotWord
      (evalPolyGFWord (3 ^ t)
        ((List.ofFn fun i : Fin k_rs => (TrinomialField.equivBits t).symm (BitString.block x i)).map
          fun c => (TrinomialField.equivFin t c).val)
        (TrinomialField.equivFin t ((TrinomialField.equivBits t).symm (BitString.block z 0))).val)
      (BitString.equivFin w (BitString.block z 1)).val
  rw [evalPolyGFWord_equivFin]
  change BitString.hadamardCode
      (TrinomialField.equivBits t
        ((rsPolyOfMsg t k_rs x).eval ((TrinomialField.equivBits t).symm (BitString.block z 0))))
      (BitString.block z 1) =
    hadamardDotWord
      (TrinomialField.equivFin t ((rsPolyOfMsg t k_rs x).eval
        ((TrinomialField.equivBits t).symm (BitString.block z 0)))).val
      (BitString.equivFin w (BitString.block z 1)).val
  have hy_lt : (TrinomialField.equivFin t ((rsPolyOfMsg t k_rs x).eval
      ((TrinomialField.equivBits t).symm (BitString.block z 0)))).val < 2 ^ w :=
    (TrinomialField.equivFin t _).isLt
  have hβ_lt : (BitString.equivFin w (BitString.block z 1)).val < 2 ^ w :=
    (BitString.equivFin w _).isLt
  rw [hadamardDotWord_eq hy_lt hβ_lt]
  have hy_eq : (BitString.equivFin w).symm
      ⟨(TrinomialField.equivFin t ((rsPolyOfMsg t k_rs x).eval
        ((TrinomialField.equivBits t).symm (BitString.block z 0)))).val, hy_lt⟩ =
      TrinomialField.equivBits t ((rsPolyOfMsg t k_rs x).eval
        ((TrinomialField.equivBits t).symm (BitString.block z 0))) :=
    equivFin_symm_val_equivFin t _
  have hβ_eq : (BitString.equivFin w).symm
      ⟨(BitString.equivFin w (BitString.block z 1)).val, hβ_lt⟩ = BitString.block z 1 :=
    (BitString.equivFin w).symm_apply_apply _
  rw [hy_eq, hβ_eq]

private theorem wordsToBits_eq_list_ofFn (k_rs w : ℕ) (cs : List ℕ) :
    wordsToBits k_rs w cs =
      List.ofFn ((BitString.blocksEquiv (m := k_rs) (k := w)).symm fun i =>
        fun j => (cs.getD i.val 0).testBit j.val) := by
  dsimp only [wordsToBits]
  have hgen : ∀ n : ℕ,
      (List.range n).foldl (fun acc i => acc ++ wordToLowBits w (cs.getD i 0)) [] =
        List.ofFn (fun p : Fin (n * w) =>
          (cs.getD (p.val / w) 0).testBit (p.val % w)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      refine List.ext_getElem (by simp [wordToLowBits, Nat.succ_mul]) fun idx hidx _ => ?_
      have hlt : idx < n * w + w := by simpa [wordToLowBits, Nat.succ_mul] using hidx
      simp only [List.getElem_ofFn, wordToLowBits]
      by_cases hleft : idx < n * w
      · rw [List.getElem_append_left (by simpa using hleft)]
        simp
      · rw [List.getElem_append_right (by simpa using hleft)]
        have hwpos : 0 < w := by omega
        have hsub : idx - n * w < w := by omega
        simp only [List.length_ofFn, List.getElem_map, List.getElem_range]
        rw [Turing.MultiTapeTM.BinarySub.bits_getD]
        have hdiv : idx / w = n := by
          have : idx = w * n + (idx - n * w) := by rw [Nat.mul_comm w n]; omega
          rw [this, Nat.mul_add_div hwpos, Nat.div_eq_of_lt hsub, add_zero]
        have hmod : idx % w = idx - n * w := by
          have : idx = w * n + (idx - n * w) := by rw [Nat.mul_comm w n]; omega
          conv_lhs => rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hsub]
        rw [hdiv, hmod]
  rw [hgen k_rs]
  refine List.ext_getElem (by simp) fun idx hidx _ => ?_
  have hlt : idx < k_rs * w := by simpa using hidx
  have hwpos : 0 < w := by
    by_contra h0
    have hw0 : w = 0 := by omega
    simp [hw0] at hlt
  simp only [List.getElem_ofFn]
  set p : Fin (k_rs * w) := ⟨idx, hlt⟩
  let i : Fin k_rs := ⟨idx / w, (Nat.div_lt_iff_lt_mul hwpos).mpr hlt⟩
  let j : Fin w := ⟨idx % w, Nat.mod_lt _ hwpos⟩
  have hp_eq : p = finProdFinEquiv (i, j) := by
    ext
    change idx = idx % w + w * (idx / w)
    rw [Nat.add_comm]
    exact (Nat.div_add_mod idx w).symm
  have hblk :
      BitString.block ((BitString.blocksEquiv (m := k_rs) (k := w)).symm fun i j =>
        (cs.getD i.val 0).testBit j.val) i j =
      ((BitString.blocksEquiv (m := k_rs) (k := w)).symm fun i j =>
        (cs.getD i.val 0).testBit j.val) (finProdFinEquiv (i, j)) := rfl
  rw [← hp_eq] at hblk
  have hblk_apply :
      BitString.block ((BitString.blocksEquiv (m := k_rs) (k := w)).symm fun i j =>
        (cs.getD i.val 0).testBit j.val) i j = (cs.getD i.val 0).testBit j.val := by
    change ((BitString.blocksEquiv (m := k_rs) (k := w))
      ((BitString.blocksEquiv (m := k_rs) (k := w)).symm fun i j =>
        (cs.getD i.val 0).testBit j.val)) i j = _
    rw [Equiv.apply_symm_apply]
  rw [← hblk, hblk_apply]

private theorem rsHadamardInnerPointsWord_congr_table {Qsize M : ℕ} {t₁ t₂ : List Bool}
    (h : ∀ idx < Qsize * Qsize, t₁.getD idx false = t₂.getD idx false) :
    rsHadamardInnerPointsWord Qsize M t₁ = rsHadamardInnerPointsWord Qsize M t₂ := by
  rw [rsHadamardInnerPointsWord_eq_flatMap, rsHadamardInnerPointsWord_eq_flatMap]
  refine List.flatMap_congr fun α hα => ?_
  have hα_lt : α < Qsize := List.mem_range.mp hα
  congr 1
  refine List.filter_congr fun y _ => ?_
  have hagree : hadamardAgreeWord Qsize α t₁ y = hadamardAgreeWord Qsize α t₂ y := by
    rw [hadamardAgreeWord, hadamardAgreeWord, List.countP_eq_length_filter,
      List.countP_eq_length_filter]
    congr 1
    refine List.filter_congr fun β hβ => ?_
    have hβ_lt : β < Qsize := List.mem_range.mp hβ
    have hidx : α + β * Qsize < Qsize * Qsize := by
      have h1 : β + 1 ≤ Qsize := hβ_lt
      calc α + β * Qsize < Qsize + β * Qsize := Nat.add_lt_add_right hα_lt _
        _ = (β + 1) * Qsize := by ring
        _ ≤ Qsize * Qsize := Nat.mul_le_mul_right _ h1
    rw [h _ hidx]
  rw [hagree]

theorem list_ofFn_rsHadamardDecode_eq_decodeWord (t k_rs M : ℕ) (table : List Bool)
    (k : Fin (4 * M ^ 3)) :
    List.ofFn ((rsHadamardListCode t k_rs M).decode
        (fun z => table.getD (BitString.equivFin (2 * (2 * 3 ^ t)) z).val false) k) =
      rsHadamardDecodeWord (3 ^ t) (2 ^ (2 * 3 ^ t)) k_rs M table k.val := by
  dsimp only [rsHadamardListCode, rsHadamardDecode]
  set w := 2 * 3 ^ t
  let table' : List Bool :=
    List.ofFn fun i : Fin (2 ^ (2 * w)) =>
      table.getD (BitString.equivFin (2 * w) ((BitString.equivFin (2 * w)).symm i)).val false
  have hlen :
      (rsHadamardDecodeWord (3 ^ t) (2 ^ w) k_rs M table' k.val).length = k_rs * w := by
    dsimp only [rsHadamardDecodeWord]
    rw [wordsToBits_eq_list_ofFn, List.length_ofFn]
  rw [BitString.ofFn_ofList hlen]
  have hpts : rsHadamardInnerPointsWord (2 ^ w) M table' =
      rsHadamardInnerPointsWord (2 ^ w) M table := by
    refine rsHadamardInnerPointsWord_congr_table fun idx hidx => ?_
    have hlt : idx < 2 ^ (2 * w) := by
      rw [two_mul, pow_add]
      exact hidx
    dsimp only [table']
    rw [getD_ofFn_eq, dite_eq_left hlt, Equiv.apply_symm_apply]
  dsimp only [rsHadamardDecodeWord, rsHadamardRootsWord, sudanBoxBivWord, sudanBoxRowsWord]
  rw [hpts]

private theorem exists_rsHadamardDecode_eq_of_agree {t k_rs M : ℕ}
    (hQ_large : 16 * max 1 (k_rs - 1) * M ^ 4 ≤ 2 ^ (2 * 3 ^ t))
    (x : BitString (k_rs * (2 * 3 ^ t))) (f : BitString (2 * (2 * 3 ^ t)) → Bool)
    (hagree_nat :
      let w := 2 * 3 ^ t
      let g : TrinomialField t → BitString w → Bool := fun a b =>
        f ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
          if i = 0 then TrinomialField.equivBits t a else b)
      (M + 2) * (2 ^ w) ^ 2 ≤
        2 * M * ∑ α : TrinomialField t,
          hadamardAgreeCount (g α) (TrinomialField.equivBits t ((rsPolyOfMsg t k_rs x).eval α))) :
    ∃ k : Fin (4 * M ^ 3), rsHadamardDecode t k_rs M f k = x := by
  let w := 2 * 3 ^ t
  let Qsize := 2 ^ w
  let g : TrinomialField t → BitString w → Bool := fun a b =>
    f ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
      if i = 0 then TrinomialField.equivBits t a else b)
  let table := List.ofFn fun i : Fin (2 ^ (2 * w)) => f ((BitString.equivFin (2 * w)).symm i)
  let pts := rsHadamardInnerPoints (TrinomialField.equivBits t).toEquiv (enumTrinomialField t) M g
  set A_X := Qsize / (2 * M)
  set B_Y := 4 * M ^ 3
  have hQ_eq : polyOfBivWord t (sudanBoxBivWord (3 ^ t) Qsize M table) =
      sudanBoxInterpolant pts A_X B_Y := by
    let mat : Matrix (Fin pts.length) (Fin (A_X * B_Y)) (TrinomialField t) :=
      fun row col => (pts[row.val]).1 ^ (col.val % A_X) * (pts[row.val]).2 ^ (col.val / A_X)
    have hrows : sudanBoxRowsWord (3 ^ t) Qsize M table =
        List.ofFn fun i : Fin pts.length =>
          List.ofFn fun col : Fin (A_X * B_Y) => (TrinomialField.equivFin t (mat i col)).val := by
      rw [sudanBoxRowsWord, rsHadamardInnerPointsWord_equiv t M f table fun α β hα hβ => by
        have hp := (val_equivFin_pair_blocks hα hβ).2.2
        have hlt : α + β * 2 ^ w < 2 ^ (2 * w) := hp ▸ (BitString.equivFin (2 * w) _).isLt
        rw [getD_ofFn_eq, dite_eq_left hlt]
        exact congrArg f ((BitString.equivFin (2 * w)).injective
          (Fin.ext ((congrArg Fin.val (Equiv.apply_symm_apply _ _)).trans hp.symm)))]
      refine List.ext_getElem (by simp [pts, g, w]) fun i hi _ =>
        List.ext_getElem (by simp [A_X, B_Y, Qsize]) fun col hcol _ => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, mat, pts, g, A_X, w]
      rw [gfPowWord_equivFin, gfPowWord_equivFin, trinomialMul_equivFin]
      rfl
    have hvec := hrows ▸ kernelVecWord_equivFin mat
    set vec := kernelVecWord (3 ^ t) (A_X * B_Y) (sudanBoxRowsWord (3 ^ t) Qsize M table)
    ext b a
    rw [coeff_polyOfBivWord, coeff_polyOfRowWord, sudanBoxBivWord, coeff_coeff_sudanBoxInterpolant]
    by_cases hb : b < B_Y
    · rw [show (bivOfBoxVecWord A_X B_Y vec).getD b [] =
          (List.range A_X).map fun a => vec.getD (b * A_X + a) 0 from by
        rw [bivOfBoxVecWord, List.getD_eq_getElem _ _ (by simp [hb]), List.getElem_map,
          List.getElem_range]]
      by_cases ha : a < A_X
      · have hmul_lt : b * A_X + a < A_X * B_Y := by nlinarith [Nat.mul_le_mul_right A_X hb]
        rw [dite_eq_left ⟨ha, hb⟩, List.getD_eq_getElem _ _ (by simp [ha]), List.getElem_map,
          List.getElem_range, hvec, getD_ofFn_eq, dite_eq_left hmul_lt]
        simp only [fieldOfWord, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt (TrinomialField.equivFin t _).isLt, Fin.eta, Equiv.symm_apply_apply]
        rfl
      · rw [dite_eq_right (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simpa using Nat.le_of_not_lt ha), Option.getD_none,
          fieldOfWord_zero]
    · rw [dite_eq_right (by omega), show (bivOfBoxVecWord A_X B_Y vec).getD b [] = [] from by
          rw [bivOfBoxVecWord, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hb), Option.getD_none],
        List.getD_nil, fieldOfWord_zero]
  obtain ⟨_, _, _, hmem_rr, hlen_rr⟩ := mem_rsHadamardSudanRoots
    (TrinomialField.equivBits t).toEquiv (nodup_enumTrinomialField t) (mem_enumTrinomialField t)
    hQ_large g (degree_rsPolyOfMsg_lt t k_rs x) hagree_nat
  have hrr_eq : (rsHadamardRootsWord (3 ^ t) Qsize k_rs M table).map (List.map (fieldOfWord t)) =
      rrRoots (enumTrinomialField t) (sudanBoxInterpolant pts A_X B_Y) k_rs := by
    rw [rsHadamardRootsWord, rrRootsWord, rrRoots_eq, ← hQ_eq,
      ← rrLevelsWord_equiv t (bivBounded_sudanBoxBivWord _ _ _ _) k_rs,
      list_filter_map_eq, List.map_flatMap, list_filter_map_eq, List.flatMap_map]
    refine List.flatMap_congr fun p hp => ?_
    have hrow_bd : RowBounded (3 ^ t) (p.2.getD 0 []) := match hp2 : p.2 with
      | [] => fun _ h => absurd h List.not_mem_nil
      | r :: _ => (rrLevelsWord_rowBounds _ _ _ k_rs (bivBounded_sudanBoxBivWord _ _ _ _) p hp).2.1
          r (hp2 ▸ List.mem_cons_self)
    rw [show rowIsZeroWord (3 ^ t) (p.2.getD 0 []) = decide ((polyOfBivWord t p.2).coeff 0 = 0)
      from by rw [Bool.eq_iff_iff, decide_eq_true_eq, coeff_polyOfBivWord,
        polyOfRowWord_eq_zero_iff t hrow_bd]]
    split_ifs <;> rfl
  rw [← hrr_eq] at hmem_rr hlen_rr
  obtain ⟨cs, hcs_mem, hcs_map⟩ := List.mem_map.mp hmem_rr
  obtain ⟨kval, hkval, hcs_eq⟩ := List.mem_iff_getElem.mp hcs_mem
  refine ⟨⟨kval, hkval.trans (by simpa using hlen_rr)⟩, ?_⟩
  dsimp only [rsHadamardDecode, rsHadamardDecodeWord]
  rw [List.getD_eq_getElem _ _ hkval, hcs_eq, wordsToBits_eq_list_ofFn, BitString.ofList_ofFn]
  apply (BitString.blocksEquiv (m := k_rs) (k := w)).injective
  ext i j
  rw [Equiv.apply_symm_apply]
  have hi_cs : i.val < cs.length :=
    (show cs.length = k_rs by simpa using congrArg List.length hcs_map).symm ▸ i.isLt
  have hfield_i := congrArg (fun l => l[i.val]?) hcs_map
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi_cs, Option.map_some,
    List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq, coeff_rsPolyOfMsg] at hfield_i
  have hm := Nat.and_two_pow_sub_one_eq_mod cs[i.val] w ▸ Nat.mod_lt _ (Nat.two_pow_pos w)
  have htest : cs[i.val].testBit j.val = (cs[i.val] &&& (2 ^ w - 1)).testBit j.val := by
    simp [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, j.isLt]
  have hbits : (BitString.equivFin w).symm ⟨cs[i.val] &&& (2 ^ w - 1), hm⟩ =
      TrinomialField.equivBits t (fieldOfWord t cs[i.val]) := by
    rw [← equivFin_symm_equivFin, fieldOfWord, Equiv.apply_symm_apply]
  rw [List.getD_eq_getElem _ _ hi_cs, htest, ← BitString.equivFin_symm_apply ⟨_, hm⟩ j,
    hbits, hfield_i, AddEquiv.apply_symm_apply]
  rfl

/-- **Concatenated RS ∘ Hadamard list decoding theorem** for `rsHadamardListCode t k_rs M` at
relative Hamming distance `1 / 2 - 1 / M`, for `2 ≤ M` and a field `TrinomialField t` of size
`2 ^ (2 * 3 ^ t) ≥ 16 * max 1 (k_rs - 1) * M ^ 4`. -/
theorem listDecodes_rsHadamardListCode {t k_rs M : ℕ} (hM : 2 ≤ M)
    (hQ_large : 16 * max 1 (k_rs - 1) * M ^ 4 ≤ 2 ^ (2 * 3 ^ t)) :
    (rsHadamardListCode t k_rs M).ListDecodes (1 / 2 - 1 / (M : ℝ)) := by
  intro x f hdist
  let w := 2 * 3 ^ t
  let Qsize := 2 ^ w
  let P := rsPolyOfMsg t k_rs x
  let g : TrinomialField t → BitString w → Bool := fun a b =>
    f ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
      if i = 0 then TrinomialField.equivBits t a else b)
  let ePairs : (TrinomialField t × BitString w) ≃ BitString (2 * w) :=
    { toFun := fun p => (BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
        if i = 0 then TrinomialField.equivBits t p.1 else p.2
      invFun := fun z =>
        ((TrinomialField.equivBits t).symm (BitString.block z 0), BitString.block z 1)
      left_inv := fun ⟨a, b⟩ => by simp [BitString.block_blocksEquiv_symm]
      right_inv := fun z => by
        apply (BitString.blocksEquiv (m := 2) (k := w)).injective
        ext i j
        fin_cases i <;> simp [BitString.block] }
  have hagree_sum :
      ∑ α : TrinomialField t, hadamardAgreeCount (g α) (TrinomialField.equivBits t (P.eval α)) =
        (Finset.univ.filter fun z : BitString (2 * w) =>
          f z = (rsHadamardListCode t k_rs M).encode x z).card := by
    have hcard_eq :
        ∑ α : TrinomialField t,
            (Finset.univ.filter fun β : BitString w =>
              g α β = BitString.hadamardCode (TrinomialField.equivBits t (P.eval α)) β).card =
          (Finset.univ.filter fun p : TrinomialField t × BitString w =>
            g p.1 p.2 =
              BitString.hadamardCode (TrinomialField.equivBits t (P.eval p.1)) p.2).card := by
      simp_rw [← Fintype.card_coe]
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr
        { toFun := fun ⟨α, ⟨β, hβ⟩⟩ =>
            ⟨(α, β), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hβ).2⟩⟩
          invFun := fun ⟨⟨α, β⟩, h⟩ =>
            ⟨α, ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩⟩⟩
          left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [show ∑ α, hadamardAgreeCount (g α) (TrinomialField.equivBits t (P.eval α)) = _
      from hcard_eq]
    refine Finset.card_bij (fun p _ => ePairs p) ?_ (fun _ _ _ _ h => ePairs.injective h) ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [rsHadamardListCode, rsHadamardEncode, g, ePairs,
        BitString.block_blocksEquiv_symm] using hp
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨ePairs.symm z, ?_, ePairs.apply_symm_apply z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [show g (ePairs.symm z).1 (ePairs.symm z).2 = f z
        from congrArg f (ePairs.apply_symm_apply z)]
  have hcard2w : Fintype.card (BitString (2 * w)) = Qsize ^ 2 := by
    simp only [Qsize, w, BitString.card, two_mul, pow_add, sq]
  have hhd : hammingDist ((rsHadamardListCode t k_rs M).encode x) f =
      (Finset.univ.filter fun z : BitString (2 * w) =>
        ¬ (f z = (rsHadamardListCode t k_rs M).encode x z)).card := by
    rw [hammingDist]
    congr 1
    ext z
    simp [eq_comm]
  have htot :
      (Finset.univ.filter fun z : BitString (2 * w) =>
          f z = (rsHadamardListCode t k_rs M).encode x z).card +
        hammingDist ((rsHadamardListCode t k_rs M).encode x) f = Qsize ^ 2 := by
    rw [← hcard2w, hhd]
    exact Finset.card_filter_add_card_filter_not _
  have hagree_real :
      ((1 / 2 + 1 / (M : ℝ)) * (Qsize ^ 2 : ℝ)) ≤
        (∑ α : TrinomialField t,
          hadamardAgreeCount (g α) (TrinomialField.equivBits t (P.eval α)) : ℝ) := by
    rw [← Nat.cast_sum, hagree_sum]
    have htot_r :
        ((Finset.univ.filter fun z : BitString (2 * w) =>
            f z = (rsHadamardListCode t k_rs M).encode x z).card : ℝ) +
          (hammingDist ((rsHadamardListCode t k_rs M).encode x) f : ℝ) = (Qsize ^ 2 : ℝ) := by
      exact_mod_cast htot
    have hdist_r : (hammingDist ((rsHadamardListCode t k_rs M).encode x) f : ℝ) ≤
        (1 / 2 - 1 / (M : ℝ)) * (Qsize ^ 2 : ℝ) := by
      simpa [Qsize, w, BitString.card, two_mul, pow_add, sq] using hdist
    linarith
  have hagree_nat :
      (M + 2) * Qsize ^ 2 ≤
        2 * M * ∑ α : TrinomialField t,
          hadamardAgreeCount (g α) (TrinomialField.equivBits t (P.eval α)) := by
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hmul := mul_le_mul_of_nonneg_left hagree_real (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ))
    have hid : (2 * (M : ℝ)) * ((1 / 2 + 1 / (M : ℝ)) * (Qsize ^ 2 : ℝ)) =
        (((M + 2) * Qsize ^ 2 : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [hid] at hmul
    exact_mod_cast hmul
  exact exists_rsHadamardDecode_eq_of_agree hQ_large x f hagree_nat

end Cslib.Kolmogorov.KtNonBlackBox
