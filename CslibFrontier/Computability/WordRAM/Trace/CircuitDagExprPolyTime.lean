/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmented
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPrevSearch
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.CourseOfValues
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Polynomial-time encodings and `WireExpr` evaluators for `AugDag`

This module defines compact binary/unary encodings for `WireExpr`, `SubstExpr`, `AugFamily`,
`AugNode`, `AugDag`, `DagCache`, `ClockLeaves`, `PrevResult`, and `PredStep`, together with
polynomial-time helpers and `WireExpr` evaluators:

* binary arithmetic, list deduplication, binary indexing, `listSum_binary`, `dagLocate`,
  `maxOptList`, `listPrevIdx`, `argWires`, `dagArity`, and `argSlots`;
* `WireExpr` constructors, `WireExpr.eval`, `WireExpr.rangeBound`, `WireExpr.inputImage`, and
  capped `wireCandsBounded` / `wirePreimagesBounded`.

Node indices and small circuit widths (`k`, `width`, `a`, `w`, `D.nodes.length`) are encoded in
unary (`encUnary`), while wire indices, gate indices, trace lengths, and family counts are encoded
in binary (`encNat`), so all evaluators run in time polynomial in `O(log t + |adviceSlice|)`.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Cslib.Algorithms.Lean
open Circuits.Circuit (argSlots)
open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation

/-- Project a polynomial-time computation of a product onto the named fields.
Tuples associate to the right. Use `_` to skip a field, or nest a pattern to open a subtuple. -/
scoped syntax (name := polyFields) "poly_fields " term:max " := " term : tactic

macro_rules
  | `(tactic| poly_fields ⟨$x, $y⟩ := $h) =>
    `(tactic| (have pair := $h
               poly_fields $x := fst' pair
               poly_fields $y := snd' pair))
  | `(tactic| poly_fields ⟨$x, $y, $xs,*⟩ := $h) =>
    `(tactic| poly_fields ⟨$x, ⟨$y, $xs,*⟩⟩ := $h)
  | `(tactic| poly_fields $x:ident := $h) => `(tactic| have $x := $h)
  | `(tactic| poly_fields _ := $_) => `(tactic| skip)

/-- Project the identity computation on the input encoding into its individual fields. -/
scoped macro (name := polyInputFields) "poly_fields " pat:term:max " from " enc:term : tactic =>
  `(tactic| poly_fields $pat := id' (encIn := $enc))

/-! ### Section 1: Binary, list, and bisection PolyTime helpers -/

section Helpers

variable {γ α β : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}

/-- Binary equality of computed binary naturals. -/
theorem binary_beq' {a b : γ → ℕ} (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => a x == b x) encIn encBool := by
  have h := bool_and' (binary_le' ha hb) (binary_le' hb ha)
  refine h.of_enc_eq fun x => ?_
  by_cases he : a x = b x
  · simp [he]
  · rcases Nat.lt_or_gt_of_ne he with h1 | h1 <;> simp [he, Nat.not_le.mpr h1]

/-- Exact `Nat.testBit` with both arguments in binary: returns `false` when `k ≥ n.size`. -/
theorem binary_testBit_binary {n k : γ → ℕ} (hn : ComputableInPolyTime n encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => (n x).testBit (k x)) encIn encBool := by
  have hsz : ComputableInPolyTime (fun x => (n x).size) encIn encUnary := binary_size.comp hn
  have hlt : ComputableInPolyTime (fun x => decide (k x < (n x).size)) encIn encBool :=
    binary_lt' hk (unary_to_binary.comp hsz)
  have hmin : ComputableInPolyTime (fun x => min (n x).size (k x)) encIn encUnary :=
    binary_min_unary' hsz hk
  have htb := binary_testBit hn hmin
  have h := ite_decide hlt htb (const false)
  refine h.of_enc_eq fun x => ?_
  by_cases hkx : k x < (n x).size
  · simp [hkx, Nat.min_eq_right hkx.le]
  · have hge : (n x).size ≤ k x := Nat.not_lt.mp hkx
    have hpow : n x < 2 ^ k x :=
      lt_of_lt_of_le (Nat.lt_size_self (n x)) (Nat.pow_le_pow_right (by decide) hge)
    simp [hkx, Nat.testBit_lt_two_pow hpow]

/-- Optional lookup `l[i]?` in a framed list at a binary index `i`. -/
theorem listGetElem?_binary {l : γ → List α} {i : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => (l x)[i x]?) encIn (encOption encA) := by
  have hmap : ComputableInPolyTime (fun x => (l x).map some) encIn (encList (encOption encA)) :=
    (map (optionSome encA)).comp hl
  have hget := listGetD_binary (encA := encOption encA) (encL := encList (encOption encA))
    none hmap hi
  refine hget.of_enc_eq fun x => ?_
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (l x)[i x]? <;> rfl

/-- Exact equality `l.reverse.foldl step [] = l.dedup` for `step acc a`. -/
private theorem foldl_reverse_dedup_eq (l : List ℕ) :
    l.reverse.foldl (fun acc a => if acc.any (· == a) then acc else a :: acc) [] = l.dedup := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    simp only [List.dedup_cons, List.any_eq_true, beq_iff_eq]
    by_cases hx : x ∈ xs.dedup
    · have h2 : x ∈ xs := List.mem_dedup.1 hx
      simp [hx, h2]
    · have h2 : x ∉ xs := fun h => hx (List.mem_dedup.2 h)
      simp [hx, h2]

private theorem length_encList_cons_le (enc : α ↪ List Bool) (a : α) (l : List α) :
    (encList enc (a :: l)).length = (encList enc l).length + (2 * (enc a).length + 1) := by
  simp only [Cslib.Encoding.length_encList, List.map_cons, List.sum_cons, List.length_cons]
  omega

private theorem length_encList_append (enc : α ↪ List Bool) (l₁ l₂ : List α) :
    (encList enc (l₁ ++ l₂)).length = (encList enc l₁).length + (encList enc l₂).length := by
  simp only [Cslib.Encoding.length_encList, List.map_append, List.sum_append, List.length_append]
  omega

/-- Deduplicate a list of binary naturals in polynomial time. -/
theorem listDedup_polyTime {l : γ → List ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (l x).dedup) encIn (encList encNat) := by
  let step : List ℕ → ℕ → List ℕ := fun acc a => if acc.any (· == a) then acc else a :: acc
  have hstep : ComputableInPolyTime (fun p : List ℕ × ℕ => step p.1 p.2)
      (encProd (encList encNat) encNat) (encList encNat) := by
    have hany : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.any (· == p.2))
        (encProd (encList encNat) encNat) encBool := by
      refine anyWithInput (fst (encList encNat) encNat) ?_
      exact binary_beq' (snd _ _) ((snd (encList encNat) encNat).comp (fst _ _))
    exact hany.ite (fst (encList encNat) encNat)
      (cons' (snd (encList encNat) encNat) (fst (encList encNat) encNat))
  have hrev : ComputableInPolyTime (fun x => (l x).reverse) encIn (encList encNat) :=
    (listReverse encNat).comp hl
  have hfold : ComputableInPolyTime (fun x => (l x).reverse.foldl step [])
      encIn (encList encNat) :=
    (foldl_spec hrev (const []) hstep
      (fun _ consumed acc => (encList encNat acc).length ≤ (encList encNat consumed).length)
      (by intro _; simp)
      (by
        intro _ consumed acc a _ hinv
        dsimp only [step]
        rw [length_encList_append]
        have hsing : (encList encNat [a]).length = 2 * (encNat a).length + 1 := by
          simp
        rw [hsing]
        split_ifs
        · omega
        · rw [length_encList_cons_le]; omega)
      (size := fun x => (encList encNat (l x)).length)
      hl.polyBounded_length
      (by
        intro x consumed acc hpref hinv
        have hle : (encList encNat consumed).length ≤ (encList encNat (l x).reverse).length := by
          obtain ⟨t, ht⟩ := hpref
          rw [← ht, length_encList_append]
          omega
        rw [length_encList_reverse] at hle
        exact hinv.trans hle)).1
  refine hfold.of_enc_eq fun x => ?_
  rw [foldl_reverse_dedup_eq]

/-- One step of `lowerBound` for segment lookup on the closed interval `[lo, hi]`. -/
private def dagSegStep (S : ℕ → ℕ) (x : ℕ) (lh : ℕ × ℕ) : ℕ × ℕ :=
  if lh.2 ≤ lh.1 then lh
  else if S ((lh.1 + lh.2) / 2 + 1) ≤ x then ((lh.1 + lh.2) / 2 + 1, lh.2)
  else (lh.1, (lh.1 + lh.2) / 2)

private theorem dagSegStep_fixed (S : ℕ → ℕ) (x : ℕ) {lo hi : ℕ} (h : hi ≤ lo) :
    ∀ fuel, ((dagSegStep S x)^[fuel] (lo, hi)).1 = lo
  | 0 => rfl
  | fuel + 1 => by
    rw [Function.iterate_succ_apply, dagSegStep, ite_eq_left h]
    exact dagSegStep_fixed S x h fuel

private theorem lowerBound_eq_iterate (S : ℕ → ℕ) (x : ℕ) :
    ∀ fuel lo hi, hi < lo + 2 ^ fuel →
      lowerBound (fun j => decide (S (j + 1) ≤ x)) lo hi =
        ((dagSegStep S x)^[fuel] (lo, hi)).1
  | 0, lo, hi, h => by
    rw [pow_zero] at h
    rw [lowerBound, dite_eq_right (by omega)]
    rfl
  | fuel + 1, lo, hi, h => by
    rw [pow_succ] at h
    rw [lowerBound]
    by_cases hle : hi ≤ lo
    · rw [dite_eq_right (not_lt.mpr hle), dagSegStep_fixed S x hle]
    rw [dite_eq_left (lt_of_not_ge hle), Function.iterate_succ_apply,
      dagSegStep, ite_eq_right hle]
    simp only [decide_eq_true_eq]
    split
    · exact lowerBound_eq_iterate S x fuel _ _ (by omega)
    · exact lowerBound_eq_iterate S x fuel _ _ (by omega)

/-- `dagLocate` in polynomial time for any binary polynomial-time prefix-sum function `S`. -/
theorem dagLocate_polyTime {π : Type} {encP : π ↪ List Bool}
    {par : γ → π} {k x : γ → ℕ} {S : π → ℕ → ℕ}
    (hpar : ComputableInPolyTime par encIn encP)
    (hk : ComputableInPolyTime k encIn encNat)
    (hx : ComputableInPolyTime x encIn encNat)
    (hS : ComputableInPolyTime (fun p : π × ℕ => S p.1 p.2) (encProd encP encNat) encNat) :
    ComputableInPolyTime (fun a => dagLocate (S (par a)) (k a) (x a)) encIn encNat := by
  have hstep : ComputableInPolyTime
      (fun q : (π × ℕ) × (ℕ × ℕ) => dagSegStep (S q.1.1) q.1.2 q.2)
      (encProd (encProd encP encNat) (encProd encNat encNat)) (encProd encNat encNat) := by
    have hparP := (fst (encProd encP encNat) (encProd encNat encNat)).fst'
    have hxP := (fst (encProd encP encNat) (encProd encNat encNat)).snd'
    have hlo := (snd (encProd encP encNat) (encProd encNat encNat)).fst'
    have hhi := (snd (encProd encP encNat) (encProd encNat encNat)).snd'
    have hmid : ComputableInPolyTime (fun q : (π × ℕ) × (ℕ × ℕ) => (q.2.1 + q.2.2) / 2)
        (encProd (encProd encP encNat) (encProd encNat encNat)) encNat :=
      binary_div' (binary_add' hlo hhi) (const 2)
    have hSmid : ComputableInPolyTime
        (fun q : (π × ℕ) × (ℕ × ℕ) => S q.1.1 ((q.2.1 + q.2.2) / 2 + 1))
        (encProd (encProd encP encNat) (encProd encNat encNat)) encNat :=
      hS.comp (hparP.prod (binary_add' hmid (const 1)))
    have hcond1 := binary_le' hhi hlo
    have hcond2 := binary_le' hSmid hxP
    exact ite_decide hcond1 (snd (encProd encP encNat) (encProd encNat encNat))
      (ite_decide hcond2 ((binary_add' hmid (const 1)).prod hhi) (hlo.prod hmid))
  have hfuel : ComputableInPolyTime (fun a => Nat.log 2 (k a) + 1) encIn encUnary :=
    unary_add' (binary_log_two.comp hk) (const 1)
  have hinit : ComputableInPolyTime (fun a => (0, k a - 1)) encIn (encProd encNat encNat) :=
    (const (encOut := encNat) 0).prod (binary_sub' hk (const 1))
  have hiter := (iterateWith_spec (par := fun a => (par a, x a))
    (step := fun p lh => dagSegStep (S p.1) p.2 lh)
    (hpar.prod hx) hfuel hinit hstep
    (fun a _ st => st.1 ≤ k a ∧ st.2 ≤ k a)
    (fun _ => ⟨Nat.zero_le _, Nat.sub_le _ _⟩)
    (fun a _ st _ ⟨h1, h2⟩ => by
      dsimp only [dagSegStep]
      split_ifs <;> exact ⟨by omega, by omega⟩)
    (size := fun a => 3 * (encNat (k a)).length + 1)
    (((PolyBounded.const 3).mul hk.polyBounded_length).add (.const 1))
    (fun a _ st _ ⟨h1, h2⟩ => by
      simp only [length_encProd, length_encNat_eq_size]
      have hs1 : st.1.size ≤ (k a).size := Nat.size_le_size h1
      have hs2 : st.2.size ≤ (k a).size := Nat.size_le_size h2
      omega)).1
  have hres := (fst encNat encNat).comp hiter
  refine hres.of_enc_eq fun a => ?_
  congr 1
  simpa only [dagLocate, Function.comp_apply] using
    lowerBound_eq_iterate (S (par a)) (x a) (Nat.log 2 (k a) + 1) 0 (k a - 1) (by
      have := Nat.lt_pow_succ_log_self Nat.one_lt_two (k a)
      omega)

/-- `maxOpt` on `encOption encNat`. -/
theorem maxOpt_polyTime {a b : γ → Option ℕ}
    (ha : ComputableInPolyTime a encIn (encOption encNat))
    (hb : ComputableInPolyTime b encIn (encOption encNat)) :
    ComputableInPolyTime (fun x => maxOpt (a x) (b x)) encIn (encOption encNat) := by
  have h : ComputableInPolyTime
      (fun x => (a x).elim (b x) fun va => (b x).elim (some va) fun vb => some (max va vb))
      encIn (encOption encNat) := by
    refine ha.optionElimWithInput hb ?_
    have hb' := hb.comp (fst encIn encNat)
    refine hb'.optionElimWithInput ((optionSome encNat).comp (snd encIn encNat)) ?_
    exact (optionSome encNat).comp
      (binary_max' ((snd encIn encNat).comp (fst (encProd encIn encNat) encNat)) (snd _ _))
  refine h.of_enc_eq fun x => ?_
  cases a x <;> cases b x <;> rfl

/-- `maxOptList` on `encList (encOption encNat)`. -/
theorem maxOptList_polyTime {l : γ → List (Option ℕ)}
    (hl : ComputableInPolyTime l encIn (encList (encOption encNat))) :
    ComputableInPolyTime (fun x => maxOptList (l x)) encIn (encOption encNat) := by
  have hstep : ComputableInPolyTime (fun p : Option ℕ × Option ℕ => maxOpt p.1 p.2)
      (encProd (encOption encNat) (encOption encNat)) (encOption encNat) :=
    maxOpt_polyTime (fst _ _) (snd _ _)
  have hfold : ComputableInPolyTime (fun x => (l x).foldl maxOpt none)
      encIn (encOption encNat) :=
    (foldl_spec hl (const none) hstep
      (fun x _ acc => acc = none ∨ acc ∈ l x)
      (fun _ => Or.inl rfl)
      (fun x consumed acc v hpref hinv => by
        have hv : v ∈ l x := hpref.subset (by simp)
        cases acc with
        | none => cases v <;> simp [maxOpt, hv]
        | some a =>
          cases v with
          | none => simpa [maxOpt] using hinv
          | some b =>
            simp only [maxOpt]
            by_cases hle : a ≤ b
            · rw [max_eq_right hle]; exact Or.inr hv
            · rw [max_eq_left (by omega)]; exact hinv)
      (size := fun x => (encList (encOption encNat) (l x)).length + 2)
      (hl.polyBounded_length.add (.const 2))
      (fun x _ acc _ hinv => by
        rcases hinv with rfl | hmem
        · simp [encOption]
        · have hle := SizedListEncoding.length_elem_le (encA := encOption encNat)
            (encL := encList (encOption encNat)) (l x) acc hmem
          omega)).1
  have heq : ∀ xs : List (Option ℕ), xs.foldl maxOpt none = maxOptList xs := by
    have hcomm : ∀ a b : Option ℕ, maxOpt a b = maxOpt b a := by
      intro a b; cases a <;> cases b <;> simp [maxOpt, Nat.max_comm]
    have hassoc : ∀ a b c : Option ℕ, maxOpt (maxOpt a b) c = maxOpt a (maxOpt b c) := by
      intro a b c; cases a <;> cases b <;> cases c <;> simp [maxOpt, Nat.max_assoc]
    have hfold_acc : ∀ (xs : List (Option ℕ)) (acc : Option ℕ),
        xs.foldl maxOpt acc = maxOpt acc (maxOptList xs) := by
      intro xs
      induction xs with
      | nil => intro acc; cases acc <;> rfl
      | cons y ys ih =>
        intro acc
        simp only [List.foldl_cons, maxOptList, ih, hassoc]
    intro xs
    rw [hfold_acc]; cases maxOptList xs <;> rfl
  refine hfold.of_enc_eq fun x => ?_
  rw [heq]

/-- `listPrevIdx l (P x) k` in polynomial time for any polytime list `l`, predicate `P`, and
binary bound `k`. -/
theorem listPrevIdx_polyTime {l : γ → List ℕ} {P : γ → ℕ → Bool} {k : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat))
    (hP : ComputableInPolyTime (fun p : γ × ℕ => P p.1 p.2) (encProd encIn encNat) encBool)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => listPrevIdx (l x) (P x) (k x)) encIn (encOption encNat) := by
  have hlen : ComputableInPolyTime (fun x => (l x).length) encIn encUnary := by fun_prop
  have hmin : ComputableInPolyTime (fun x => min (l x).length (k x)) encIn encUnary :=
    binary_min_unary' hlen hk
  have hrng : ComputableInPolyTime (fun x => List.range (min (l x).length (k x)))
      encIn (encList encUnary) := by fun_prop
  have hfilt : ComputableInPolyTime
      (fun x => (List.range (min (l x).length (k x))).filter fun j => ((l x)[j]?).any (P x))
      encIn (encList encUnary) := by
    refine filterWithInput hrng ?_
    have hget : ComputableInPolyTime (fun p : γ × ℕ => (l p.1)[p.2]?)
        (encProd encIn encUnary) (encOption encNat) := by
      have h1 := hl.comp (fst encIn encUnary)
      have h2 := snd encIn encUnary
      fun_prop
    have hany : ComputableInPolyTime (fun p : γ × ℕ => (l p.1)[p.2]?.elim false (P p.1))
        (encProd encIn encUnary) encBool :=
      hget.optionElimWithInput (const false)
        (hP.comp (((fst encIn encUnary).comp (fst _ _)).prod (snd _ _)))
    refine hany.of_enc_eq fun p => ?_
    cases (l p.1)[p.2]? <;> rfl
  have hlast : ComputableInPolyTime
      (fun x => ((List.range (min (l x).length (k x))).filter fun j =>
        ((l x)[j]?).any (P x)).getLast?)
      encIn (encOption encUnary) := by
    have hrev : ComputableInPolyTime
        (fun x => ((List.range (min (l x).length (k x))).filter fun j =>
          ((l x)[j]?).any (P x)).reverse) encIn (encList encUnary) :=
      (listReverse encUnary).comp hfilt
    have hhd : ComputableInPolyTime
        (fun x => (((List.range (min (l x).length (k x))).filter fun j =>
          ((l x)[j]?).any (P x)).reverse).head?) encIn (encOption encUnary) := by fun_prop
    refine hhd.of_enc_eq fun x => ?_
    congr 1
    exact List.head?_reverse.symm
  have hbin : ComputableInPolyTime
      (fun x => (((List.range (min (l x).length (k x))).filter fun j =>
        ((l x)[j]?).any (P x)).getLast?).elim none some) encIn (encOption encNat) := by
    refine hlast.optionElimWithInput (const none) ?_
    exact (optionSome encNat).comp (unary_to_binary.comp (snd encIn encUnary))
  refine hbin.of_enc_eq fun x => ?_
  congr 1
  simp only [listPrevIdx, Nat.min_comm (k x)]
  cases ((List.range (min (l x).length (k x))).filter fun j =>
    ((l x)[j]?).any (P x)).getLast? <;> rfl

/-- `argWires` of a raw circuit code in polynomial time. -/
theorem argWires_polyTime {c : γ → RawCode}
    (hc : ComputableInPolyTime c encIn encCode) :
    ComputableInPolyTime (fun x => argWires (c x)) encIn (encList encNat) := by
  unfold argWires
  have hgates : ComputableInPolyTime (fun x => (c x).1) encIn (encList encGate) :=
    (fst _ _).comp hc
  exact flatMapWithInput hgates ((snd encOp (encList encNat)).comp (snd encIn encGate))

/-- `dagArity` of a gate list in polynomial time (unary output, bounded by total code size). -/
theorem dagArity_unary_polyTime {l : γ → List (Circuits.Boolean.Op × List ℕ)}
    (hl : ComputableInPolyTime l encIn (encList encGate)) :
    ComputableInPolyTime (fun x => dagArity (l x)) encIn encUnary := by
  have hlens : ComputableInPolyTime (fun x => (l x).map fun g => g.2.length)
      encIn (encList encUnary) := by
    refine mapWithInput hl ?_
    have h2 : ComputableInPolyTime (fun p : γ × (Circuits.Boolean.Op × List ℕ) => p.2.2)
        (encProd encIn encGate) (encList encNat) :=
      (snd encOp (encList encNat)).comp (snd encIn encGate)
    fun_prop
  have hsum : ComputableInPolyTime List.sum (encList encUnary) encUnary := by
    have h := foldl' (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
      (list := id) (init := fun _ => 0) (step := fun acc a => acc + a) id' (const 0)
      unary_add (B := fun xs => (encList encUnary xs).length) .self (fun xs i _ => by
        simp only [id_eq, encUnary_apply, List.length_replicate, ← List.sum_eq_foldl,
          Cslib.Encoding.length_encList, List.map_id']
        have := List.sum_take_add_sum_drop xs i
        omega)
    simpa only [id_eq, ← List.sum_eq_foldl] using h
  exact hsum.comp hlens

/-- `argSlots` of a gate list in polynomial time (binary pairs `(g, a)`). -/
theorem argSlots_polyTime {l : γ → List (Circuits.Boolean.Op × List ℕ)}
    (hl : ComputableInPolyTime l encIn (encList encGate)) :
    ComputableInPolyTime (fun x => argSlots (l x)) encIn (encList (encProd encNat encNat)) := by
  have hzip : ComputableInPolyTime (fun x => (l x).zipIdx)
      encIn (encList (encProd encGate encUnary)) := (zipIdx encGate).comp hl
  have hflat : ComputableInPolyTime
      (fun x => (l x).zipIdx.flatMap fun p =>
        (List.range p.1.2.length).map fun a => (p.2, a))
      encIn (encList (encProd encNat encNat)) := by
    refine flatMapWithInput hzip ?_
    have hga : ComputableInPolyTime
        (fun q : γ × ((Circuits.Boolean.Op × List ℕ) × ℕ) => List.range q.2.1.2.length)
        (encProd encIn (encProd encGate encUnary)) (encList encUnary) := by
      have h2 : ComputableInPolyTime
          (fun q : γ × ((Circuits.Boolean.Op × List ℕ) × ℕ) => q.2.1.2)
          (encProd encIn (encProd encGate encUnary)) (encList encNat) :=
        (snd encOp (encList encNat)).comp ((fst encGate encUnary).comp (snd encIn _))
      fun_prop
    refine mapWithInput hga ?_
    have hg : ComputableInPolyTime
        (fun r : (γ × ((Circuits.Boolean.Op × List ℕ) × ℕ)) × ℕ => r.1.2.2)
        (encProd (encProd encIn (encProd encGate encUnary)) encUnary) encNat :=
      unary_to_binary.comp ((snd encGate encUnary).comp ((snd encIn _).comp (fst _ _)))
    exact hg.prod (unary_to_binary.comp (snd _ _))
  have heq : ∀ (xs : List (Circuits.Boolean.Op × List ℕ)) (off : ℕ),
      (xs.zipIdx off).flatMap (fun p => (List.range p.1.2.length).map fun a => (p.2, a)) =
        (argSlots xs).map (dagSlotShift off) := by
    intro xs
    induction xs with
    | nil => intro off; simp [argSlots]
    | cons x xs ih =>
      intro off
      simp only [List.zipIdx_cons, List.flatMap_cons, argSlots, List.map_append,
        List.map_map, ih (off + 1)]
      congr 1
      · refine List.map_congr_left fun a _ => ?_; simp [dagSlotShift]
      · refine List.map_congr_left fun ⟨i, j⟩ _ => ?_
        change (i + (off + 1), j) = (i + 1 + off, j)
        exact Prod.ext (by dsimp; omega) rfl
  refine hflat.of_enc_eq fun x => ?_
  congr 1
  have h := heq (l x) 0
  have hmap : (argSlots (l x)).map (dagSlotShift 0) = argSlots (l x) := by
    rw [show dagSlotShift 0 = _root_.id from rfl, List.map_id]
  rw [hmap] at h
  exact h.symm

/-- Pair-uncurried `optionElimWithInput` avoiding higher-order unification issues. -/
theorem optionElimPair {opt : γ → Option α} {noneCase : γ → β} {someCase : γ × α → β}
    (ho : ComputableInPolyTime opt encIn (encOption encA))
    (hn : ComputableInPolyTime noneCase encIn encB)
    (hs : ComputableInPolyTime someCase (encProd encIn encA) encB) :
    ComputableInPolyTime (fun x => (opt x).elim (noneCase x) fun a => someCase (x, a))
      encIn encB :=
  ho.optionElimWithInput hn hs

/-- Pair-uncurried `mapWithInput`. -/
theorem mapPair {xs : γ → List α} {f : γ × α → β}
    (hxs : ComputableInPolyTime xs encIn (encList encA))
    (hf : ComputableInPolyTime f (encProd encIn encA) encB) :
    ComputableInPolyTime (fun x => (xs x).map fun a => f (x, a)) encIn (encList encB) :=
  mapWithInput hxs hf

/-- Pair-uncurried `flatMapWithInput`. -/
theorem flatMapPair {xs : γ → List α} {f : γ × α → List β}
    (hxs : ComputableInPolyTime xs encIn (encList encA))
    (hf : ComputableInPolyTime f (encProd encIn encA) (encList encB)) :
    ComputableInPolyTime (fun x => (xs x).flatMap fun a => f (x, a)) encIn (encList encB) :=
  flatMapWithInput hxs hf

/-- Pair-uncurried `filterWithInput`. -/
theorem filterPair {xs : γ → List α} {p : γ × α → Bool}
    (hxs : ComputableInPolyTime xs encIn (encList encA))
    (hp : ComputableInPolyTime p (encProd encIn encA) encBool) :
    ComputableInPolyTime (fun x => (xs x).filter fun a => p (x, a)) encIn (encList encA) :=
  filterWithInput hxs hp

/-- Concatenate two computed framed lists in polynomial time. -/
theorem append' {a b : γ → List α}
    (ha : ComputableInPolyTime a encIn (encList encA))
    (hb : ComputableInPolyTime b encIn (encList encA)) :
    ComputableInPolyTime (fun x => a x ++ b x) encIn (encList encA) :=
  (listAppend encA).comp (ha.prod hb)

/-- Binary sum of a list of binary naturals in polynomial time. -/
theorem listSum_binary {l : γ → List ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (l x).sum) encIn encNat := by
  have hfold : ComputableInPolyTime (fun x => (l x).foldl (· + ·) 0) encIn encNat :=
    (foldl_spec hl (const 0) (binary_add' (fst encNat encNat) (snd encNat encNat))
      (fun _ consumed acc => (encNat acc).length ≤ (encList encNat consumed).length)
      (by intro _; simp [encNat])
      (by
        intro _ consumed acc a _ hinv
        have hadd := length_encNat_add_le_add acc a
        rw [length_encList_append]
        have hsing : (encList encNat [a]).length = 2 * (encNat a).length + 1 := by simp
        rw [hsing]; omega)
      (size := fun x => (encList encNat (l x)).length)
      hl.polyBounded_length
      (by
        intro x consumed acc hpref hinv
        obtain ⟨t, ht⟩ := hpref
        rw [← ht, length_encList_append]
        omega)).1
  refine hfold.of_enc_eq fun x => ?_
  congr 1
  exact List.sum_eq_foldl

/-- `intervalUnion` on binary pairs in polynomial time. -/
theorem intervalUnion_polyTime {a b : γ → ℕ × ℕ}
    (ha : ComputableInPolyTime a encIn (encProd encNat encNat))
    (hb : ComputableInPolyTime b encIn (encProd encNat encNat)) :
    ComputableInPolyTime (fun x => intervalUnion (a x) (b x)) encIn (encProd encNat encNat) := by
  unfold intervalUnion
  exact ite_decide (binary_le' ha.snd' ha.fst') hb
    (ite_decide (binary_le' hb.snd' hb.fst') ha
      ((binary_min' ha.fst' hb.fst').prod (binary_max' ha.snd' hb.snd')))

/-- `shiftInterval` on binary pairs in polynomial time. -/
theorem shiftInterval_polyTime {c : γ → ℕ} {r : γ → ℕ × ℕ}
    (hc : ComputableInPolyTime c encIn encNat)
    (hr : ComputableInPolyTime r encIn (encProd encNat encNat)) :
    ComputableInPolyTime (fun x => shiftInterval (c x) (r x)) encIn (encProd encNat encNat) := by
  unfold shiftInterval
  exact ite_decide (binary_le' hr.snd' hr.fst') (const (0, 0))
    ((binary_add' hc hr.fst').prod (binary_add' hc hr.snd'))

end Helpers

/-! ### Section 2: Compact binary/unary encodings for `AugDag` and expressions -/

/-- Flat preorder token for `WireExpr` carrying its left subtree token count. -/
inductive WireTok where
  | affine (a b : ℕ)
  | digits (R hiSize : ℕ)
  | cond (R c loSize : ℕ)
  | comp (fSize : ℕ)
  | table (l : List ℕ)
  deriving DecidableEq, Inhabited

/-- Encoding of `WireTok`: arithmetic parameters in binary, subtree sizes in unary. -/
enc_inductive eWireTok : WireTok where
  | affine : encNat, encNat
  | digits : encNat, encUnary
  | cond : encNat, encNat, encUnary
  | comp : encUnary
  | table : (encList encNat)

attribute [nolint defsWithUnderscore] eWireTok_toSum eWireTok_elim

/-- Flatten a `WireExpr` to a preorder `List WireTok`. -/
def wireToFlat : WireExpr → List WireTok
  | .affine a b => [.affine a b]
  | .digits R hi lo => .digits R (wireToFlat hi).length :: (wireToFlat hi ++ wireToFlat lo)
  | .cond R c lo hi => .cond R c (wireToFlat lo).length :: (wireToFlat lo ++ wireToFlat hi)
  | .comp f g => .comp (wireToFlat f).length :: (wireToFlat f ++ wireToFlat g)
  | .table l => [.table l]

theorem wireToFlat_injective : Function.Injective wireToFlat := by
  intro f
  induction f with
  | affine a b =>
    intro g hg; cases g <;> simp_all [wireToFlat]
  | digits R hi lo ihHi ihLo =>
    intro g hg
    cases g with
    | digits R' hi' lo' =>
      simp only [wireToFlat, List.cons.injEq, WireTok.digits.injEq] at hg
      obtain ⟨⟨rfl, hlen⟩, happ⟩ := hg
      obtain ⟨h1, h2⟩ := List.append_inj happ hlen
      rw [ihHi h1, ihLo h2]
    | _ => simp [wireToFlat] at hg
  | cond R c lo hi ihLo ihHi =>
    intro g hg
    cases g with
    | cond R' c' lo' hi' =>
      simp only [wireToFlat, List.cons.injEq, WireTok.cond.injEq] at hg
      obtain ⟨⟨rfl, rfl, hlen⟩, happ⟩ := hg
      obtain ⟨h1, h2⟩ := List.append_inj happ hlen
      rw [ihLo h1, ihHi h2]
    | _ => simp [wireToFlat] at hg
  | comp f g ihF ihG =>
    intro h hh
    cases h with
    | comp f' g' =>
      simp only [wireToFlat, List.cons.injEq, WireTok.comp.injEq] at hh
      obtain ⟨hlen, happ⟩ := hh
      obtain ⟨h1, h2⟩ := List.append_inj happ hlen
      rw [ihF h1, ihG h2]
    | _ => simp [wireToFlat] at hh
  | table l =>
    intro g hg; cases g <;> simp_all [wireToFlat]

/-- Compact encoding of `WireExpr` via its flat preorder token list. -/
def eWireExpr : WireExpr ↪ List Bool :=
  ⟨fun f => encList eWireTok (wireToFlat f),
    (encList eWireTok).injective.comp wireToFlat_injective⟩

/-- Flat preorder token for `SubstExpr` carrying its left subtree token count. -/
inductive SubstTok where
  | inp (f : WireExpr)
  | const (b : Bool)
  | bit (f : WireExpr) (c : ℕ) (g : WireExpr)
  | adv (base : ℕ) (slice : List ℕ) (f : WireExpr) (c : ℕ) (g : WireExpr)
  | bitLsb (f g : WireExpr)
  | advLsb (base : ℕ) (slice : List ℕ) (f g : WireExpr)
  | cond (R c loSize : ℕ)
  | bind (sSize : ℕ)
  deriving DecidableEq, Inhabited

/-- Encoding of `SubstTok`: numbers/slices in binary, subtree sizes in unary. -/
enc_inductive eSubstTok : SubstTok where
  | inp : eWireExpr
  | const : encBool
  | bit : eWireExpr, encNat, eWireExpr
  | adv : encNat, (encList encNat), eWireExpr, encNat, eWireExpr
  | bitLsb : eWireExpr, eWireExpr
  | advLsb : encNat, (encList encNat), eWireExpr, eWireExpr
  | cond : encNat, encNat, encUnary
  | bind : encUnary

attribute [nolint defsWithUnderscore] eSubstTok_toSum eSubstTok_elim

/-- Flatten a `SubstExpr` to a preorder `List SubstTok`. -/
def substToFlat : SubstExpr → List SubstTok
  | .inp f => [.inp f]
  | .const b => [.const b]
  | .bit f c g => [.bit f c g]
  | .adv base sl f c g => [.adv base sl f c g]
  | .bitLsb f g => [.bitLsb f g]
  | .advLsb base sl f g => [.advLsb base sl f g]
  | .cond R c lo hi => .cond R c (substToFlat lo).length :: (substToFlat lo ++ substToFlat hi)
  | .bind s t => .bind (substToFlat s).length :: (substToFlat s ++ substToFlat t)

theorem substToFlat_injective : Function.Injective substToFlat := by
  intro s
  induction s with
  | inp f => intro t ht; cases t <;> simp_all [substToFlat]
  | const b => intro t ht; cases t <;> simp_all [substToFlat]
  | bit f c g => intro t ht; cases t <;> simp_all [substToFlat]
  | adv base sl f c g => intro t ht; cases t <;> simp_all [substToFlat]
  | bitLsb f g => intro t ht; cases t <;> simp_all [substToFlat]
  | advLsb base sl f g => intro t ht; cases t <;> simp_all [substToFlat]
  | cond R c lo hi ihLo ihHi =>
    intro t ht
    cases t with
    | cond R' c' lo' hi' =>
      simp only [substToFlat, List.cons.injEq, SubstTok.cond.injEq] at ht
      obtain ⟨⟨rfl, rfl, hlen⟩, happ⟩ := ht
      obtain ⟨h1, h2⟩ := List.append_inj happ hlen
      rw [ihLo h1, ihHi h2]
    | _ => simp [substToFlat] at ht
  | bind s t ihS ihT =>
    intro u hu
    cases u with
    | bind s' t' =>
      simp only [substToFlat, List.cons.injEq, SubstTok.bind.injEq] at hu
      obtain ⟨hlen, happ⟩ := hu
      obtain ⟨h1, h2⟩ := List.append_inj happ hlen
      rw [ihS h1, ihT h2]
    | _ => simp [substToFlat] at hu

/-- Compact encoding of `SubstExpr` via its flat preorder token list. -/
def eSubstExpr : SubstExpr ↪ List Bool :=
  ⟨fun s => encList eSubstTok (substToFlat s),
    (encList eSubstTok).injective.comp substToFlat_injective⟩

/-- Encoding of `AugFamily`: member counts (`count`, `n`) in binary; small widths (`k`, `width`,
`a`, `w`) in unary. -/
enc_inductive eAugFamily : AugFamily where
  | broadcastSources : encNat, encUnary, encUnary
  | broadcastLinks : encNat, encUnary, encUnary
  | adjacentRow : encNat, encUnary, encUnary

attribute [nolint defsWithUnderscore] eAugFamily_toSum eAugFamily_elim

/-- Monomorphic mirror of `AugNode` so `enc_inductive` applies without type parameters. -/
inductive AugNodeData where
  | leaf (n : ℕ) (code : RawCode)
  | gen (n : ℕ) (fam : AugFamily) (t : ℕ)
  | comp (n d c : ℕ)
  | append (n c d : ℕ)
  | replicate (n k c : ℕ)
  | parallel (n p a b : ℕ)
  | wire (n m : ℕ) (f : WireExpr)
  | subst (n m : ℕ) (ρ : SubstExpr)
  | pi (n k : ℕ) (fam : AugFamily)
  | balanced (n op unit k : ℕ) (fam : AugFamily)
  | propagate (count : ℕ)

/-- Convert `AugNode` to `AugNodeData`. -/
def augNodeToData : AugNode → AugNodeData
  | .leaf n cd => .leaf n cd
  | .gen n fam t => .gen n fam t
  | .comp n d c => .comp n d c
  | .append n c d => .append n c d
  | .replicate n k c => .replicate n k c
  | .parallel n p a b => .parallel n p a b
  | .wire n m f => .wire n m f
  | .subst n m ρ => .subst n m ρ
  | .pi n k fam => .pi n k fam
  | .balanced n op unit k fam => .balanced n op unit k fam
  | .propagate count => .propagate count

/-- Convert `AugNodeData` back to `AugNode`. -/
def augNodeOfData : AugNodeData → AugNode
  | .leaf n cd => .leaf n cd
  | .gen n fam t => .gen n fam t
  | .comp n d c => .comp n d c
  | .append n c d => .append n c d
  | .replicate n k c => .replicate n k c
  | .parallel n p a b => .parallel n p a b
  | .wire n m f => .wire n m f
  | .subst n m ρ => .subst n m ρ
  | .pi n k fam => .pi n k fam
  | .balanced n op unit k fam => .balanced n op unit k fam
  | .propagate count => .propagate count

theorem augNodeToData_injective : Function.Injective augNodeToData := by
  intro x y h
  have h1 := congrArg augNodeOfData h
  cases x <;> cases y <;> simp [augNodeToData, augNodeOfData] at h1 <;>
    simp_all

/-- Encoding of `AugNodeData`: node indices in unary, counts/wires in binary. -/
enc_inductive eAugNodeData : AugNodeData where
  | leaf : encNat, encCode
  | gen : encNat, eAugFamily, encNat
  | comp : encNat, encUnary, encUnary
  | append : encNat, encUnary, encUnary
  | replicate : encNat, encNat, encUnary
  | parallel : encNat, encNat, encUnary, encUnary
  | wire : encNat, encNat, eWireExpr
  | subst : encNat, encNat, eSubstExpr
  | pi : encNat, encNat, eAugFamily
  | balanced : encNat, encUnary, encUnary, encNat, eAugFamily
  | propagate : encNat

attribute [nolint defsWithUnderscore] eAugNodeData_toSum eAugNodeData_elim

/-- Compact encoding of `AugNode`. -/
def eAugNode : AugNode ↪ List Bool :=
  ⟨fun x => eAugNodeData (augNodeToData x), eAugNodeData.injective.comp augNodeToData_injective⟩

/-- Compact encoding of `AugDag`: node list plus unary root index. -/
def eAugDag : AugDag ↪ List Bool :=
  ⟨fun D => encProd (encList eAugNode) encUnary (D.nodes, D.root), by
    rintro ⟨n1, r1⟩ ⟨n2, r2⟩ h
    have hp := (encProd (encList eAugNode) encUnary).injective h
    simp only [Prod.mk.injEq] at hp
    rw [hp.1, hp.2]⟩

/-- Compact encoding of `DagCache`: three lists of binary counts. -/
enc_structure eDagCache : DagCache where
  sizes : (encList encNat), outputs : (encList encNat), arities : (encList encNat)

/-- Compact encoding of `ClockLeaves`. -/
enc_structure eClockLeaves : ClockLeaves where
  addrCode : encCode, familyCode : encCode, aluCode : encCode, allInputsCode : encCode,
  selCode : encCode, cmpCode : encCode, emitCode : encCode, progLen : encUnary,
  opcodes : (encList encNat), argsA : (encList encNat), argsB : (encList encNat),
  argsC : (encList encNat)

/-- Compact encoding of `PrevResult`. -/
enc_inductive ePrevResult : PrevResult where
  | hit : encNat
  | miss
  | unknown

attribute [nolint defsWithUnderscore] ePrevResult_toSum ePrevResult_elim

/-- Compact encoding of `PredStep`: shift offset in binary, node index in unary, optional limit in
binary. -/
enc_inductive ePredStep : PredStep where
  | shift : encNat
  | out : encUnary, (encOption encNat)

attribute [nolint defsWithUnderscore] ePredStep_toSum ePredStep_elim

section Transport

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem wireToFlat_polyTime {f : γ → WireExpr}
    (hf : ComputableInPolyTime f encIn eWireExpr) :
    ComputableInPolyTime (fun x => wireToFlat (f x)) encIn (encList eWireTok) :=
  hf.of_enc_eq fun _ => rfl

theorem of_wireToFlat_polyTime {f : γ → WireExpr}
    (hf : ComputableInPolyTime (fun x => wireToFlat (f x)) encIn (encList eWireTok)) :
    ComputableInPolyTime f encIn eWireExpr :=
  hf.of_enc_eq fun _ => rfl

theorem substToFlat_polyTime {s : γ → SubstExpr}
    (hs : ComputableInPolyTime s encIn eSubstExpr) :
    ComputableInPolyTime (fun x => substToFlat (s x)) encIn (encList eSubstTok) :=
  hs.of_enc_eq fun _ => rfl

theorem of_substToFlat_polyTime {s : γ → SubstExpr}
    (hs : ComputableInPolyTime (fun x => substToFlat (s x)) encIn (encList eSubstTok)) :
    ComputableInPolyTime s encIn eSubstExpr :=
  hs.of_enc_eq fun _ => rfl

theorem augNodeToData_polyTime {n : γ → AugNode}
    (hn : ComputableInPolyTime n encIn eAugNode) :
    ComputableInPolyTime (fun x => augNodeToData (n x)) encIn eAugNodeData :=
  hn.of_enc_eq fun _ => rfl

theorem of_augNodeToData_polyTime {n : γ → AugNode}
    (hn : ComputableInPolyTime (fun x => augNodeToData (n x)) encIn eAugNodeData) :
    ComputableInPolyTime n encIn eAugNode :=
  hn.of_enc_eq fun _ => rfl

theorem augDag_nodes_polyTime {D : γ → AugDag}
    (hD : ComputableInPolyTime D encIn eAugDag) :
    ComputableInPolyTime (fun x => (D x).nodes) encIn (encList eAugNode) := by
  have hp : ComputableInPolyTime (fun x => ((D x).nodes, (D x).root))
      encIn (encProd (encList eAugNode) encUnary) := hD.of_enc_eq fun _ => rfl
  exact (fst (encList eAugNode) encUnary).comp hp

theorem augDag_root_polyTime {D : γ → AugDag}
    (hD : ComputableInPolyTime D encIn eAugDag) :
    ComputableInPolyTime (fun x => (D x).root) encIn encUnary := by
  have hp : ComputableInPolyTime (fun x => ((D x).nodes, (D x).root))
      encIn (encProd (encList eAugNode) encUnary) := hD.of_enc_eq fun _ => rfl
  exact (snd (encList eAugNode) encUnary).comp hp

theorem augDag_mk_polyTime {ns : γ → List AugNode} {r : γ → ℕ}
    (hns : ComputableInPolyTime ns encIn (encList eAugNode))
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun x => (⟨ns x, r x⟩ : AugDag)) encIn eAugDag :=
  (hns.prod hr).of_enc_eq fun _ => rfl

end Transport

/-! ### Bit-length and flat-sublist utilities -/

theorem length_encList_le_of_forall {α : Type} (enc : α ↪ List Bool) (l : List α)
    (B : ℕ) (h : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [length_encList_cons_le, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a List.mem_cons_self
    have htl := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    omega

/-- Bound the encoding of the command and value stacks from their depths and
the maximum encoded width of one entry in each stack. -/
theorem length_encStacks_le {Cmd Val : Type} (encCmd : Cmd ↪ List Bool) (encVal : Val ↪ List Bool)
    (st : List Cmd × List Val) {C V P B : ℕ} (hC : st.1.length ≤ C) (hV : st.2.length ≤ V)
    (hc : ∀ c ∈ st.1, (encCmd c).length ≤ P) (hv : ∀ v ∈ st.2, (encVal v).length ≤ B) :
    (encProd (encList encCmd) (encList encVal) st).length ≤
      2 * (C * (2 * P + 1)) + V * (2 * B + 1) + 1 := by
  have hcs := length_encList_le_of_forall encCmd st.1 P hc
  have hvs := length_encList_le_of_forall encVal st.2 B hv
  rw [length_encProd, Nat.add_right_comm _ 1]
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left 2 (hcs.trans (Nat.mul_le_mul_right _ hC)))
      (hvs.trans (Nat.mul_le_mul_right _ hV))) 1

/-- The bound in `length_encStacks_le` is polynomial when both depths and
both entry widths are polynomial. -/
theorem polyBounded_encStacks {α : Type} {size C V P B : α → ℕ}
    (hC : PolyBounded size C) (hV : PolyBounded size V)
    (hP : PolyBounded size P) (hB : PolyBounded size B) :
    PolyBounded size fun x => 2 * (C x * (2 * P x + 1)) + V x * (2 * B x + 1) + 1 := by
  have hc := hC.mul (((PolyBounded.const 2).mul hP).add (PolyBounded.const 1))
  have hv := hV.mul (((PolyBounded.const 2).mul hB).add (PolyBounded.const 1))
  exact (((PolyBounded.const 2).mul hc).add hv).add (PolyBounded.const 1)

theorem size_add_le_max (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  refine Nat.size_le.mpr ?_
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ max a.size b.size :=
    Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  have h2 : 2 ^ b.size ≤ 2 ^ max a.size b.size :=
    Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  rw [pow_succ]
  omega

theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  simpa only [length_encNat_eq_size] using length_encNat_mul_le a b

theorem size_sum_le (l : List ℕ) : l.sum.size ≤ (l.map Nat.size).sum + l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.sum_cons, List.map_cons, List.length_cons]
    have hadd := length_encNat_add_le_add a tl.sum
    simp only [length_encNat_eq_size] at hadd
    omega

theorem size_getD_le (l : List ℕ) (j : ℕ) :
    (l.getD j j).size ≤ j.size + (l.map Nat.size).sum := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[j]? with
  | none => simp
  | some v =>
    have hmem : v ∈ l := List.mem_of_getElem? h
    have hv : v.size ≤ (l.map Nat.size).sum :=
      List.le_sum_of_mem (List.mem_map.2 ⟨v, hmem, rfl⟩)
    simp only [Option.getD_some]
    omega

/-- Matching a flattened expression at an offset determines its first token. -/
theorem sub_head {α : Type} {toks rest : List α} {t : α} {pos : ℕ}
    (hsub : ∀ k < (t :: rest).length, toks[pos + k]? = (t :: rest)[k]?) :
    toks[pos]? = some t := by
  simpa using hsub 0 (by simp)

theorem sub_left {α : Type} {toks l₁ l₂ : List α} {t : α} {pos : ℕ}
    (hsub : ∀ k < (t :: (l₁ ++ l₂)).length, toks[pos + k]? = (t :: (l₁ ++ l₂))[k]?) :
    ∀ k < l₁.length, toks[(pos + 1) + k]? = l₁[k]? := by
  intro k hk
  have h1 := hsub (k + 1) (by simp; omega)
  rw [show pos + (k + 1) = (pos + 1) + k by omega] at h1
  rw [h1, List.getElem?_cons_succ, List.getElem?_append_left hk]

theorem sub_right {α : Type} {toks l₁ l₂ : List α} {t : α} {pos : ℕ}
    (hsub : ∀ k < (t :: (l₁ ++ l₂)).length, toks[pos + k]? = (t :: (l₁ ++ l₂))[k]?) :
    ∀ k < l₂.length, toks[(pos + 1 + l₁.length) + k]? = l₂[k]? := by
  intro k hk
  have h1 := hsub (1 + l₁.length + k) (by simp; omega)
  rw [show pos + (1 + l₁.length + k) = (pos + 1 + l₁.length) + k by omega] at h1
  rw [h1, show 1 + l₁.length + k = (l₁.length + k) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem iterate_fixed {α : Type*} (f : α → α) {x : α} (hf : f x = x) :
    ∀ k, f^[k] x = x
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, hf]; exact iterate_fixed f hf k

theorem iterate_add_of_fixed {α : Type*} (f : α → α) {x y : α} {k n : ℕ}
    (hk : f^[k] x = y) (hy : f y = y) (hle : k ≤ n) : f^[n] x = y := by
  rw [show n = (n - k) + k by omega, Function.iterate_add_apply, hk]
  exact iterate_fixed f hy (n - k)

theorem wireToFlat_pos (f : WireExpr) : 0 < (wireToFlat f).length := by
  cases f <;> simp [wireToFlat]

theorem substToFlat_pos (s : SubstExpr) : 0 < (substToFlat s).length := by
  cases s <;> simp [substToFlat]

/-! ### Section 3: `WireExpr` constructors and polynomial-time evaluators -/

section WireExprCtors

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem wireExpr_affine_polyTime {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => WireExpr.affine (a x) (b x)) encIn eWireExpr :=
  of_wireToFlat_polyTime (cons' (eWireTok_affine_polyTime ha hb) (const []))

theorem wireExpr_table_polyTime {l : γ → List ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat)) :
    ComputableInPolyTime (fun x => WireExpr.table (l x)) encIn eWireExpr :=
  of_wireToFlat_polyTime (cons' (eWireTok_table_polyTime hl) (const []))

theorem wireExpr_digits_polyTime {R : γ → ℕ} {hi lo : γ → WireExpr}
    (hR : ComputableInPolyTime R encIn encNat)
    (hhi : ComputableInPolyTime hi encIn eWireExpr)
    (hlo : ComputableInPolyTime lo encIn eWireExpr) :
    ComputableInPolyTime (fun x => WireExpr.digits (R x) (hi x) (lo x)) encIn eWireExpr := by
  have h1 := wireToFlat_polyTime hhi
  have h2 := wireToFlat_polyTime hlo
  have hlen : ComputableInPolyTime (fun x => (wireToFlat (hi x)).length) encIn encUnary := by
    fun_prop
  exact of_wireToFlat_polyTime
    (cons' (eWireTok_digits_polyTime hR hlen) (append' h1 h2))

theorem wireExpr_cond_polyTime {R c : γ → ℕ} {lo hi : γ → WireExpr}
    (hR : ComputableInPolyTime R encIn encNat)
    (hc : ComputableInPolyTime c encIn encNat)
    (hlo : ComputableInPolyTime lo encIn eWireExpr)
    (hhi : ComputableInPolyTime hi encIn eWireExpr) :
    ComputableInPolyTime (fun x => WireExpr.cond (R x) (c x) (lo x) (hi x)) encIn eWireExpr := by
  have h1 := wireToFlat_polyTime hlo
  have h2 := wireToFlat_polyTime hhi
  have hlen : ComputableInPolyTime (fun x => (wireToFlat (lo x)).length) encIn encUnary := by
    fun_prop
  exact of_wireToFlat_polyTime
    (cons' (eWireTok_cond_polyTime hR hc hlen) (append' h1 h2))

theorem wireExpr_comp_polyTime {f g : γ → WireExpr}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hg : ComputableInPolyTime g encIn eWireExpr) :
    ComputableInPolyTime (fun x => WireExpr.comp (f x) (g x)) encIn eWireExpr := by
  have h1 := wireToFlat_polyTime hf
  have h2 := wireToFlat_polyTime hg
  have hlen : ComputableInPolyTime (fun x => (wireToFlat (f x)).length) encIn encUnary := by
    fun_prop
  exact of_wireToFlat_polyTime
    (cons' (eWireTok_comp_polyTime hlen) (append' h1 h2))

end WireExprCtors

/-- Bit-size budget for a single `WireTok` (bounded linearly by `|(eWireTok t)|`). -/
private def wireTokBits : WireTok → ℕ
  | .affine a b => a.size + b.size + 3
  | .digits R hiSz => R.size + hiSz + 3
  | .cond R c loSz => R.size + c.size + loSz + 3
  | .comp fSz => fSz + 3
  | .table l => (l.map Nat.size).sum + l.length + 3

private theorem wireTokBits_le_len (t : WireTok) :
    wireTokBits t ≤ (eWireTok t).length + 3 := by
  cases t <;>
    simp only [wireTokBits, eWireTok_apply, eWireTok_toSum, encSum_inl, encSum_inr,
      List.length_cons, length_encProd, length_encNat_eq_size, encUnary_apply,
      List.length_replicate, Cslib.Encoding.length_encList]
  case' table l => rw [show (l.map fun a => a.size) = l.map Nat.size from rfl]
  all_goals omega

private theorem wireTokBits_mem_le {toks : List WireTok} {t : WireTok} (ht : t ∈ toks) :
    wireTokBits t ≤ (encList eWireTok toks).length + 3 := by
  have h1 := wireTokBits_le_len t
  have h2 : (eWireTok t).length ≤ (toks.map fun u => (eWireTok u).length).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨t, ht, rfl⟩)
  have h3 := sum_length_le_length_encList eWireTok toks
  omega

theorem list_length_le_encList {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  simp only [Cslib.Encoding.length_encList]; omega

/-! #### `WireExpr.eval` stack evaluator -/

/-- Control command for stack evaluation of a flattened `WireExpr`. -/
inductive WEvalCmd where
  | eval (pos j : ℕ)
  | apply (pos : ℕ)
  | add
  deriving DecidableEq, Inhabited

enc_inductive eWEvalCmd : WEvalCmd where
  | eval : encUnary, encNat
  | apply : encUnary
  | add

attribute [nolint defsWithUnderscore] eWEvalCmd_toSum eWEvalCmd_elim

/-- One stack-machine step for `WireExpr.eval`. -/
def wEvalStep (toks : List WireTok) : List WEvalCmd × List ℕ → List WEvalCmd × List ℕ
  | ([], vs) => ([], vs)
  | (.eval pos j :: cs, vs) =>
    match toks[pos]? with
    | none => (cs, 0 :: vs)
    | some (.affine a b) => (cs, (a * j + b) :: vs)
    | some (.table l) => (cs, (l.getD j j) :: vs)
    | some (.digits R hiSz) =>
      (.eval (pos + 1) (j / R) :: .eval (pos + 1 + hiSz) (j % R) :: .add :: cs, vs)
    | some (.cond R c loSz) =>
      if j % R < c then (.eval (pos + 1) j :: cs, vs)
      else (.eval (pos + 1 + loSz) (j - c) :: cs, vs)
    | some (.comp fSz) => (.eval (pos + 1 + fSz) j :: .apply (pos + 1) :: cs, vs)
  | (.apply pos :: cs, v :: vs) => (.eval pos v :: cs, vs)
  | (.apply _ :: cs, []) => (cs, [])
  | (.add :: cs, v2 :: v1 :: vs) => (cs, (v1 + v2) :: vs)
  | (.add :: cs, vs) => (cs, vs)

/-- Stack-machine evaluation of flattened `WireExpr` tokens starting at `pos` on input `j`. -/
def wEvalRun (toks : List WireTok) (pos j : ℕ) : ℕ :=
  (((wEvalStep toks)^[3 * toks.length] ([.eval pos j], [])).2).headD 0

private def wEvalCmdOk (P B : ℕ) : WEvalCmd → Prop
  | .eval pos j => pos ≤ P ∧ j.size ≤ B
  | .apply pos => pos ≤ P
  | .add => True

private theorem length_eWEvalCmd_le {P B : ℕ} {c : WEvalCmd} (hc : wEvalCmdOk P B c) :
    (eWEvalCmd c).length ≤ 2 * P + B + 4 := by
  cases c <;>
    simp only [wEvalCmdOk, eWEvalCmd_apply, eWEvalCmd_toSum, encSum_inl, encSum_inr,
      encUnit_apply, List.length_cons, List.length_nil, length_encProd, encUnary_apply,
      List.length_replicate, length_encNat_eq_size] at hc ⊢ <;>
    omega

/-- Bounds for a machine with separate command and value stacks. -/
abbrev StackBounds {Cmd Val : Type} (C V : ℕ) (cmd : Cmd → Prop) (val : Val → Prop)
    (st : List Cmd × List Val) : Prop :=
  st.1.length ≤ C ∧ st.2.length ≤ V ∧ (∀ c ∈ st.1, cmd c) ∧ (∀ v ∈ st.2, val v)

/-- To bound one step it suffices to handle the command at the top. The remaining
commands and values already satisfy the enlarged bounds, including after a pop
or a push of one admissible value. The empty command stack is stationary. -/
theorem StackBounds.step {Cmd Val : Type} {C V C' : ℕ}
    {cmd cmd' : Cmd → Prop} {val val' : Val → Prop}
    {st : List Cmd × List Val} {step : List Cmd × List Val → List Cmd × List Val}
    (h : StackBounds C V cmd val st) (room : C ≤ C')
    (hc : ∀ c, cmd c → cmd' c) (hv : ∀ v, val v → val' v)
    (idle : ∀ vs, step ([], vs) = ([], vs))
    (run : ∀ c (rest : List Cmd) (vs : List Val), cmd c → rest.length + 1 ≤ C → vs.length ≤ V →
      (∀ d ∈ rest, cmd' d) → (∀ v ∈ vs, val v) → (∀ v ∈ vs, val' v) →
      StackBounds C' (V + 1) cmd' val' (rest, vs) →
      (∀ v, val' v → StackBounds C' (V + 1) cmd' val' (rest, v :: vs)) →
      StackBounds C' (V + 1) cmd' val' (step (c :: rest, vs))) :
    StackBounds C' (V + 1) cmd' val' (step st) := by
  rcases st with ⟨cs, vs⟩
  obtain ⟨hC, hV, hcs, hvs⟩ := h
  dsimp only at hC hV hcs hvs
  have hvs' : ∀ v ∈ vs, val' v := fun v h => hv v (hvs v h)
  cases cs with
  | nil =>
    rw [idle]
    exact ⟨Nat.zero_le _, hV.trans (Nat.le_succ _), by simp, hvs'⟩
  | cons c rest =>
    obtain ⟨hcmd, htail⟩ := List.forall_mem_cons.mp hcs
    have hrest : ∀ d ∈ rest, cmd' d := fun d h => hc d (htail d h)
    have hlen := (Nat.le_succ rest.length).trans (hC.trans room)
    refine run c rest vs hcmd hC hV hrest hvs hvs' ?_ ?_
    · exact ⟨hlen, hV.trans (Nat.le_succ _), hrest, hvs'⟩
    · exact fun v h => ⟨hlen, Nat.succ_le_succ hV, hrest, List.forall_mem_cons.mpr ⟨h, hvs'⟩⟩

private def wEvalStateOk (C V P B : ℕ) (st : List WEvalCmd × List ℕ) : Prop :=
  StackBounds C V (wEvalCmdOk P B) (fun v => v.size ≤ B) st

private theorem wEvalStep_ok (toks : List WireTok) {C V P B : ℕ}
    {st : List WEvalCmd × List ℕ} (h : wEvalStateOk C V P B st) :
    let M := (encList eWireTok toks).length + 4
    wEvalStateOk (C + 2) (V + 1) (P + M) (B + M) (wEvalStep toks st) := by
  dsimp only
  set M := (encList eWireTok toks).length + 4
  refine StackBounds.step (step := wEvalStep toks) h (Nat.le_add_right ..) ?_
    (fun _ h => h.trans (Nat.le_add_right ..)) (fun _ => rfl) ?_
  · intro c hc
    cases c <;> simp only [wEvalCmdOk] at hc ⊢ <;> omega
  · intro cmd rest vs hcmd hC hV hrest hvs hvs' pop push
    cases cmd with
    | eval pos j =>
      simp only [wEvalCmdOk] at hcmd
      simp only [wEvalStep]
      cases htok : toks[pos]? with
      | none => exact push 0 (by simp)
      | some tok =>
        have htb := wireTokBits_mem_le (List.mem_of_getElem? htok)
        cases tok with
        | affine a b =>
          simp only [wireTokBits] at htb
          have := size_add_le_max (a * j) b
          have := size_mul_le a j
          exact push _ (by omega)
        | table l =>
          simp only [wireTokBits] at htb
          have := size_getD_le l j
          exact push _ (by omega)
        | digits R hiSz =>
          simp only [wireTokBits] at htb
          simp only [StackBounds, List.length_cons, List.forall_mem_cons, wEvalCmdOk]
          have := Nat.size_le_size (Nat.div_le_self j R)
          have := Nat.size_le_size (Nat.mod_le j R)
          exact ⟨by omega, by omega, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial, hrest⟩,
            hvs'⟩
        | cond R c loSz =>
          simp only [wireTokBits] at htb
          have := Nat.size_le_size (Nat.sub_le j c)
          dsimp only
          split_ifs <;>
            simp only [StackBounds, List.length_cons, List.forall_mem_cons, wEvalCmdOk] <;>
            exact ⟨by omega, by omega, ⟨⟨by omega, by omega⟩, hrest⟩, hvs'⟩
        | comp fSz =>
          simp only [wireTokBits] at htb
          simp only [StackBounds, List.length_cons, List.forall_mem_cons, wEvalCmdOk]
          exact ⟨by omega, by omega, ⟨⟨by omega, by omega⟩, by omega, hrest⟩, hvs'⟩
    | apply pos =>
      simp only [wEvalCmdOk] at hcmd
      cases vs with
      | nil => exact pop
      | cons v vs' =>
        rw [List.length_cons] at hV
        simp only [wEvalStep, StackBounds, List.length_cons, List.forall_mem_cons, wEvalCmdOk]
        exact ⟨by omega, by omega, ⟨⟨by omega, hvs' v List.mem_cons_self⟩, hrest⟩,
          (List.forall_mem_cons.mp hvs').2⟩
    | add =>
      rcases vs with _ | ⟨b, _ | ⟨a, vs⟩⟩
      · exact pop
      · exact pop
      · simp only [List.length_cons] at hV
        simp only [List.forall_mem_cons] at hvs hvs'
        have := size_add_le_max a b
        simp only [wEvalStep, StackBounds, List.length_cons, List.forall_mem_cons]
        exact ⟨by omega, by omega, hrest, by omega, hvs'.2.2⟩

/-- Map the top value using the input and retain the command tail.
An empty value stack remains empty. -/
theorem unaryStackWithInput {γ Cmd Val : Type} {encIn : γ ↪ List Bool}
    {encCmd : Cmd ↪ List Bool} {encVal : Val ↪ List Bool}
    {cs : γ → List Cmd} {vs : γ → List Val} {op : γ × Val → Val}
    (hcs : ComputableInPolyTime cs encIn (encList encCmd))
    (hvs : ComputableInPolyTime vs encIn (encList encVal))
    (hop : ComputableInPolyTime op (encProd encIn encVal) encVal) :
    ComputableInPolyTime (fun x => (vs x).head?.elim (cs x, []) fun v =>
      (cs x, op (x, v) :: (vs x).tail)) encIn (encProd (encList encCmd) (encList encVal)) := by
  have base := fst encIn encVal
  have tail := (listTail encVal).comp hvs
  exact optionElimPair ((head? encVal).comp hvs) (hcs.prod (const []))
    ((hcs.comp base).prod (cons' hop (tail.comp base)))

/-- Apply a computed binary operation to the top two values and retain the command tail.
The operation can read the input, for example to cap the combined candidate list. Underflow
leaves the value stack unchanged. -/
theorem binaryStackWithInput {γ Cmd Val : Type} {encIn : γ ↪ List Bool}
    {encCmd : Cmd ↪ List Bool} {encVal : Val ↪ List Bool}
    {cs : γ → List Cmd} {vs : γ → List Val} {op : γ × Val × Val → Val}
    (hcs : ComputableInPolyTime cs encIn (encList encCmd))
    (hvs : ComputableInPolyTime vs encIn (encList encVal))
    (hop : ComputableInPolyTime op (encProd encIn (encProd encVal encVal)) encVal) :
    ComputableInPolyTime (fun x => (vs x).head?.elim (cs x, vs x) fun right =>
      (vs x).tail.head?.elim (cs x, vs x) fun left =>
        (cs x, op (x, left, right) :: (vs x).tail.tail))
      encIn (encProd (encList encCmd) (encList encVal)) := by
  have keep := hcs.prod hvs
  have tail := (listTail encVal).comp hvs
  have rest := (listTail encVal).comp tail
  have base := fst encIn encVal
  have pair := fst (encProd encIn encVal) encVal
  have args := (snd (encProd encIn encVal) encVal).prod ((snd encIn encVal).comp pair)
  have value := hop.comp ((base.comp pair).prod args)
  exact optionElimPair ((head? encVal).comp hvs) keep
    (optionElimPair (((head? encVal).comp tail).comp base) (keep.comp base)
      ((hcs.comp (base.comp pair)).prod (cons' value (rest.comp (base.comp pair)))))

private theorem wEvalStep_polyTime :
    ComputableInPolyTime (fun q : List WireTok × (List WEvalCmd × List ℕ) => wEvalStep q.1 q.2)
      (encProd (encList eWireTok) (encProd (encList eWEvalCmd) (encList encNat)))
      (encProd (encList eWEvalCmd) (encList encNat)) := by
  let encToks := encList eWireTok
  let encSt := encProd (encList eWEvalCmd) (encList encNat)
  let encQ := encProd encToks encSt
  poly_fields ⟨htoks, hcs, hvs⟩ from encQ
  have hhd := (head? eWEvalCmd).comp hcs
  have htl := (listTail eWEvalCmd).comp hcs
  have hcases := optionElimPair hhd ((const []).prod hvs) (eWEvalCmd_elim_polyTime
    (by
      let encE := encProd encQ (encProd encUnary encNat)
      poly_fields ⟨hq, hpos, hj⟩ from encE
      have hget := ComputableInPolyTime.getElem? (encA := eWireTok) (htoks.comp hq) hpos
      exact optionElimPair hget
        ((htl.comp hq).prod (cons' (const (encOut := encNat) 0) (hvs.comp hq)))
        (eWireTok_elim_polyTime
          (by
            have hp := fst encE (encProd encNat encNat)
            have ha := (fst encNat encNat).comp (snd encE (encProd encNat encNat))
            have hb := (snd encNat encNat).comp (snd encE (encProd encNat encNat))
            exact (htl.comp (hq.comp hp)).prod
              (cons' (binary_add' (binary_mul' ha (hj.comp hp)) hb) (hvs.comp (hq.comp hp))))
          (by
            have hp := fst encE (encProd encNat encUnary)
            have hR := (fst encNat encUnary).comp (snd encE (encProd encNat encUnary))
            have hhi := (snd encNat encUnary).comp (snd encE (encProd encNat encUnary))
            have hp1 := unary_add' (hpos.comp hp) (const 1)
            have hp2 := unary_add' hp1 hhi
            have hc1 := eWEvalCmd_eval_polyTime hp1 (binary_div' (hj.comp hp) hR)
            have hc2 := eWEvalCmd_eval_polyTime hp2 (binary_mod' (hj.comp hp) hR)
            exact (cons' hc1 (cons' hc2 (cons' eWEvalCmd_add_polyTime
              (htl.comp (hq.comp hp))))).prod (hvs.comp (hq.comp hp)))
          (by
            have hp := fst encE (encProd encNat (encProd encNat encUnary))
            have hR := (fst encNat _).comp (snd encE (encProd encNat (encProd encNat encUnary)))
            have hc := (fst encNat encUnary).comp
              ((snd encNat _).comp (snd encE (encProd encNat (encProd encNat encUnary))))
            have hlo := (snd encNat encUnary).comp
              ((snd encNat _).comp (snd encE (encProd encNat (encProd encNat encUnary))))
            have hp1 := unary_add' (hpos.comp hp) (const 1)
            have hp2 := unary_add' hp1 hlo
            have hcond := binary_lt' (binary_mod' (hj.comp hp) hR) hc
            have hthen := (cons' (eWEvalCmd_eval_polyTime hp1 (hj.comp hp))
              (htl.comp (hq.comp hp))).prod (hvs.comp (hq.comp hp))
            have helse := (cons' (eWEvalCmd_eval_polyTime hp2 (binary_sub' (hj.comp hp) hc))
              (htl.comp (hq.comp hp))).prod (hvs.comp (hq.comp hp))
            exact ite_decide hcond hthen helse)
          (by
            poly_fields ⟨hp, hfSz⟩ from encProd encE encUnary
            have hp1 := unary_add' (hpos.comp hp) (const 1)
            have hp2 := unary_add' hp1 hfSz
            have hc1 := eWEvalCmd_eval_polyTime hp2 (hj.comp hp)
            have hc2 := eWEvalCmd_apply_polyTime hp1
            exact (cons' hc1 (cons' hc2 (htl.comp (hq.comp hp)))).prod (hvs.comp (hq.comp hp)))
          (by
            poly_fields ⟨hp, hl⟩ from encProd encE (encList encNat)
            have hgetD := optionGetDWithInput (listGetElem?_binary hl (hj.comp hp)) (hj.comp hp)
            exact (htl.comp (hq.comp hp)).prod (cons' hgetD (hvs.comp (hq.comp hp))))))
    (by
      poly_fields ⟨hq, hpos⟩ from encProd encQ encUnary
      have hvh := (head? encNat).comp (hvs.comp hq)
      have hvt := (listTail encNat).comp (hvs.comp hq)
      exact optionElimPair hvh ((htl.comp hq).prod (const [])) (by
        poly_fields ⟨hp, hv⟩ from encProd (encProd encQ encUnary) encNat
        exact (cons' (eWEvalCmd_eval_polyTime (hpos.comp hp) hv)
          (htl.comp (hq.comp hp))).prod (hvt.comp hp)))
    ((binaryStackWithInput htl hvs (binary_add.comp (snd _ _))).comp (fst encQ encUnit)))
  refine hcases.of_enc_eq fun q => ?_
  congr 1
  rcases q with ⟨toks, ⟨cs, vs⟩⟩
  cases cs with
  | nil => rfl
  | cons cmd rest =>
    cases cmd with
    | eval pos j =>
      simp only [Function.comp_apply, List.head?_cons, Option.elim_some, eWEvalCmd_elim,
        eWEvalCmd_toSum, Sum.elim_inl, wEvalStep]
      cases h : toks[pos]? with
      | none => rfl
      | some tok =>
        cases tok <;> simp [eWireTok_elim, eWireTok_toSum, List.getD_eq_getElem?_getD]
    | apply pos =>
      cases vs <;> rfl
    | add =>
      cases vs with
      | nil => rfl
      | cons v2 vs1 => cases vs1 <;> rfl

/-- The natural-valued result grows by at most the per-step width allowance. -/
theorem StackBounds.headD_size_le {Cmd : Type} (cmd : ℕ → ℕ → Cmd → Prop)
    (step : List Cmd × List ℕ → List Cmd × List ℕ) (growth L M : ℕ)
    {start : Cmd} {p b : ℕ} (init : cmd p b start)
    (preserve : ∀ {C V P B st}, StackBounds C V (cmd P B) (fun v => v.size ≤ B) st →
      StackBounds (C + growth) (V + 1) (cmd (P + L) (B + M)) (fun v => v.size ≤ B + M) (step st))
    (k : ℕ) : ((step^[k] ([start], [])).2.headD 0).size ≤ b + k * M := by
  have hiter : StackBounds (1 + growth * k) k (cmd (p + k * L) (b + k * M))
      (fun v => v.size ≤ b + k * M) (step^[k] ([start], [])) := by
    induction k with
    | zero => simp [StackBounds, init]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simpa only [Nat.mul_succ, Nat.succ_mul, Nat.add_assoc] using preserve ih
  cases hv : (step^[k] ([start], [])).2 with
  | nil => simp
  | cons v vs => exact hiter.2.2.2 v (by simp [hv])

/-- A binary result has polynomially bounded bit length. -/
theorem polyBounded_natSize {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) :
    PolyBounded (fun q => (encIn q).length) (fun q => (f q).size) := by
  simpa only [length_encNat_eq_size] using hf.polyBounded_length

/-- Stack machines whose positions and widths grow by fixed amounts per step.
Unary step counts give a polynomial bound at the actual stopping time. The
command encoding depends on both position and value width. The value encoding
can be scalar or a pair of binary endpoints. -/
theorem boundedStackRun_polyTime {α Par Cmd Val : Type} {encIn : α ↪ List Bool}
    {encPar : Par ↪ List Bool} {encCmd : Cmd ↪ List Bool} {encVal : Val ↪ List Bool}
    {par : α → Par} {steps : α → ℕ} {start : α → Cmd}
    (step : Par → List Cmd × List Val → List Cmd × List Val)
    (hpar : ComputableInPolyTime par encIn encPar)
    (hsteps : ComputableInPolyTime steps encIn encUnary)
    (hstart : ComputableInPolyTime start encIn encCmd)
    (advance : ComputableInPolyTime (fun q : Par × List Cmd × List Val => step q.1 q.2)
      (encProd encPar (encProd (encList encCmd) (encList encVal)))
      (encProd (encList encCmd) (encList encVal)))
    (cmd : α → ℕ → ℕ → Cmd → Prop) (val : ℕ → Val → Prop)
    (fallback : Val) (growth cmdWidth : ℕ) {valWidth valOverhead : ℕ}
    {p b L M extra : α → ℕ}
    (hp : PolyBounded (fun q => (encIn q).length) p)
    (hb : PolyBounded (fun q => (encIn q).length) b)
    (hL : PolyBounded (fun q => (encIn q).length) L)
    (hM : PolyBounded (fun q => (encIn q).length) M)
    (he : PolyBounded (fun q => (encIn q).length) extra)
    (init : ∀ q, cmd q (p q) (b q) (start q))
    (length : ∀ q {P B c}, cmd q P B c → (encCmd c).length ≤ 2 * P + cmdWidth * B + extra q)
    (valLength : ∀ {B v}, val B v → (encVal v).length ≤ valWidth * B + valOverhead)
    (preserve : ∀ q {C V P B st},
      StackBounds C V (cmd q P B) (val B) st →
      StackBounds (C + growth) (V + 1) (cmd q (P + L q) (B + M q))
        (val (B + M q)) (step (par q) st)) :
    ComputableInPolyTime
      (fun q => (((step (par q))^[steps q] ([start q], [])).2).headD fallback)
      encIn encVal := by
  have hinit := (cons' hstart (const [])).prod (const (encOut := encList encVal) [])
  have hT := hsteps.polyBounded
  have hP := hp.add (hT.mul hL)
  have hB := hb.add (hT.mul hM)
  have hiter := (iterateWith_spec (step := step) hpar hsteps hinit advance
    (fun q s st =>
      let B := b q + s * M q
      StackBounds (1 + growth * s) s (cmd q (p q + s * L q) B) (val B) st)
    (fun q => by simp [StackBounds, init])
    (fun q s st _ hok => by
      dsimp only at hok ⊢
      simpa only [Nat.mul_succ, Nat.succ_mul, Nat.add_assoc] using preserve q hok)
    (polyBounded_encStacks (.add (.const 1) (.mul (.const growth) hT)) hT
      (.add (.add (.mul (.const 2) hP) (.mul (.const cmdWidth) hB)) he)
      (.add (.mul (.const valWidth) hB) (.const valOverhead)))
    (fun q s st hs hok => by
      dsimp only at hok ⊢
      have hpos := Nat.add_le_add_left (Nat.mul_le_mul_right (L q) hs) (p q)
      have hval := Nat.add_le_add_left (Nat.mul_le_mul_right (M q) hs) (b q)
      have hC := hok.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left growth hs) 1)
      refine length_encStacks_le encCmd encVal st hC (hok.2.1.trans hs) ?_ ?_
      · intro c hc
        exact (length q (hok.2.2.1 c hc)).trans (Nat.add_le_add_right
          (Nat.add_le_add (Nat.mul_le_mul_left _ hpos) (Nat.mul_le_mul_left _ hval)) _)
      · intro v hv
        exact (valLength (hok.2.2.2 v hv)).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ hval) _))).1
  exact (headD (encA := encVal) (encL := encList encVal) fallback).comp (snd' hiter)

/-- The interval machines bound each binary endpoint separately. -/
theorem intervalValueLength {B : ℕ} {v : ℕ × ℕ} (hv : v.1.size ≤ B ∧ v.2.size ≤ B) :
    (encProd encNat encNat v).length ≤ 3 * B + 1 := by
  rw [length_encProd, length_encNat_eq_size, length_encNat_eq_size]
  omega

/-- Evaluation and range computation take three machine steps per token. The command
stack grows by at most `growth` per step. A step advances the position bound by the
padded token length and the value bound by a polynomial cost in that length. -/
theorem stackRun_polyTime {Tok Cmd Val : Type} (encTok : Tok ↪ List Bool)
    (encCmd : Cmd ↪ List Bool) (encVal : Val ↪ List Bool) (fallback : Val)
    (eval : ℕ → ℕ → Cmd) (step : List Tok → List Cmd × List Val → List Cmd × List Val)
    (cmd : ℕ → ℕ → Cmd → Prop) (val : ℕ → Val → Prop) (growth padding overhead : ℕ)
    (cost : ℕ → ℕ) (hcost : PolyBounded id cost)
    (init : ∀ p j : ℕ, cmd p j.size (eval p j))
    (cmdLength : ∀ {P B c}, cmd P B c → (encCmd c).length ≤ 2 * P + B + overhead)
    (valLength : ∀ {B v}, val B v → (encVal v).length ≤ B + 2)
    (preserve : ∀ toks {C V P B st}, StackBounds C V (cmd P B) (val B) st →
      let L := (encList encTok toks).length + padding
      let M := cost L
      StackBounds (C + growth) (V + 1) (cmd (P + L) (B + M)) (val (B + M)) (step toks st))
    (mk : ComputableInPolyTime (fun q : ℕ × ℕ => eval q.1 q.2) (encProd encUnary encNat) encCmd)
    (advance : ComputableInPolyTime (fun q : List Tok × List Cmd × List Val => step q.1 q.2)
      (encProd (encList encTok) (encProd (encList encCmd) (encList encVal)))
      (encProd (encList encCmd) (encList encVal))) :
    ComputableInPolyTime (fun q : (List Tok × ℕ) × ℕ =>
      (((step q.1.1)^[3 * q.1.1.length] ([eval q.1.2 q.2], [])).2).headD fallback)
      (encProd (encProd (encList encTok) encUnary) encNat) encVal := by
  poly_fields ⟨⟨htoks, hpos⟩, hj⟩ from encProd (encProd (encList encTok) encUnary) encNat
  have hsteps := unary_mul.comp ((const 3).prod ((length_list encTok).comp htoks))
  have hL := htoks.polyBounded_length.add (.const padding)
  refine boundedStackRun_polyTime step htoks hsteps (mk.comp (hpos.prod hj)) advance
    (fun _ => cmd) val fallback growth 1 (valWidth := 1) (valOverhead := 2)
    hpos.polyBounded (polyBounded_natSize hj)
    hL (hcost.comp hL) (.const overhead) (fun q => init q.1.2 q.2) ?_ ?_
    (fun q => preserve q.1.1)
  · intro _ P B c hc
    simpa only [one_mul] using cmdLength hc
  · intro B v hv
    simpa only [one_mul] using valLength hv

theorem wEvalRun_polyTime :
    ComputableInPolyTime (fun q : (List WireTok × ℕ) × ℕ => wEvalRun q.1.1 q.1.2 q.2)
      (encProd (encProd (encList eWireTok) encUnary) encNat) encNat := by
  exact stackRun_polyTime eWireTok eWEvalCmd encNat 0 WEvalCmd.eval wEvalStep wEvalCmdOk
    (fun B v => v.size ≤ B) 2 4 4 id .self (fun _ _ => ⟨le_rfl, le_rfl⟩)
    length_eWEvalCmd_le (by intros; rw [length_encNat_eq_size]; omega) wEvalStep_ok
    (eWEvalCmd_eval_polyTime (fst _ _) (snd _ _)) wEvalStep_polyTime

private theorem wEvalStep_run (toks : List WireTok) (pos : ℕ) (f : WireExpr)
    (hsub : ∀ k < (wireToFlat f).length, toks[pos + k]? = (wireToFlat f)[k]?)
    (j : ℕ) (cs : List WEvalCmd) (vs : List ℕ) :
    ∃ steps ≤ 3 * (wireToFlat f).length,
      (wEvalStep toks)^[steps] (.eval pos j :: cs, vs) = (cs, f.eval j :: vs) := by
  induction f generalizing pos j cs vs with
  | affine _ _ | table _ =>
    refine ⟨1, by simp [wireToFlat], ?_⟩
    simp [wEvalStep, sub_head hsub, WireExpr.eval]
  | digits R hi lo ihHi ihLo =>
    have h0 := sub_head hsub
    obtain ⟨s1, hs1, hr1⟩ := ihHi (pos + 1) (sub_left hsub) (j / R)
      (.eval (pos + 1 + (wireToFlat hi).length) (j % R) :: .add :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihLo (pos + 1 + (wireToFlat hi).length) (sub_right hsub) (j % R)
      (.add :: cs) (hi.eval (j / R) :: vs)
    refine ⟨1 + (s2 + (s1 + 1)), by simp [wireToFlat]; omega, ?_⟩
    simp only [Function.iterate_add_apply, Function.iterate_one, wEvalStep, h0]
    rw [hr1, hr2]
    simp [WireExpr.eval]
  | cond R c lo hi ihLo ihHi =>
    have h0 := sub_head hsub
    by_cases hc : j % R < c
    · obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) (sub_left hsub) j cs vs
      refine ⟨s1 + 1, by simp [wireToFlat]; omega, ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_one]
      simp only [wEvalStep, h0, ite_eq_left hc, WireExpr.eval]
      exact hr1
    · obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (wireToFlat lo).length) (sub_right hsub) (j - c)
        cs vs
      refine ⟨s2 + 1, by simp [wireToFlat]; omega, ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_one]
      simp only [wEvalStep, h0, ite_eq_right hc, WireExpr.eval]
      exact hr2
  | comp f g ihF ihG =>
    have h0 := sub_head hsub
    obtain ⟨s1, hs1, hr1⟩ := ihG (pos + 1 + (wireToFlat f).length) (sub_right hsub) j
      (.apply (pos + 1) :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihF (pos + 1) (sub_left hsub) (g.eval j) cs vs
    refine ⟨s2 + (1 + (s1 + 1)), by simp [wireToFlat]; omega, ?_⟩
    simp only [Function.iterate_add_apply, Function.iterate_one, wEvalStep, h0]
    rw [hr1]
    exact hr2

theorem wEvalRun_eq (toks : List WireTok) (pos : ℕ) (f : WireExpr)
    (hsub : ∀ k < (wireToFlat f).length, toks[pos + k]? = (wireToFlat f)[k]?)
    (hlen : (wireToFlat f).length ≤ toks.length) (j : ℕ) :
    wEvalRun toks pos j = f.eval j := by
  obtain ⟨steps, hsteps, hrun⟩ := wEvalStep_run toks pos f hsub j [] []
  have hfin := iterate_add_of_fixed (wEvalStep toks) hrun rfl (by omega : steps ≤ 3 * toks.length)
  simp [wEvalRun, hfin]

theorem wireExpr_eval_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f : γ → WireExpr} {j : γ → ℕ}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => (f x).eval (j x)) encIn encNat := by
  have h := wEvalRun_polyTime.comp (((wireToFlat_polyTime hf).prod (const 0)).prod hj)
  refine h.of_enc_eq fun x => ?_
  congr 1
  exact (wEvalRun_eq (wireToFlat (f x)) 0 (f x) (fun k _ => by simp) le_rfl (j x)).symm

/-! #### `WireExpr.rangeBound` stack evaluator -/

/-- Control command for stack evaluation of `WireExpr.rangeBound`. -/
inductive WRangeCmd where
  | eval (pos n : ℕ)
  | apply (pos : ℕ)
  | add
  | maxOp
  deriving DecidableEq, Inhabited

enc_inductive eWRangeCmd : WRangeCmd where
  | eval : encUnary, encNat
  | apply : encUnary
  | add
  | maxOp

attribute [nolint defsWithUnderscore] eWRangeCmd_toSum eWRangeCmd_elim

/-- One stack-machine step for `WireExpr.rangeBound`. -/
def wRangeStep (toks : List WireTok) : List WRangeCmd × List ℕ → List WRangeCmd × List ℕ
  | ([], vs) => ([], vs)
  | (.eval pos n :: cs, vs) =>
    match toks[pos]? with
    | none => (cs, 0 :: vs)
    | some (.affine a b) => (cs, (a * n + b + 1) :: vs)
    | some (.table l) => (cs, (l.sum + n + 1) :: vs)
    | some (.digits R hiSz) =>
      (.eval (pos + 1) n :: .eval (pos + 1 + hiSz) (max R n) :: .add :: cs, vs)
    | some (.cond _ _ loSz) =>
      (.eval (pos + 1) n :: .eval (pos + 1 + loSz) n :: .maxOp :: cs, vs)
    | some (.comp fSz) => (.eval (pos + 1 + fSz) n :: .apply (pos + 1) :: cs, vs)
  | (.apply pos :: cs, v :: vs) => (.eval pos v :: cs, vs)
  | (.apply _ :: cs, []) => (cs, [])
  | (.add :: cs, v2 :: v1 :: vs) => (cs, (v1 + v2) :: vs)
  | (.add :: cs, vs) => (cs, vs)
  | (.maxOp :: cs, v2 :: v1 :: vs) => (cs, (max v1 v2) :: vs)
  | (.maxOp :: cs, vs) => (cs, vs)

/-- Stack-machine evaluation of `WireExpr.rangeBound` on flattened tokens starting at `pos`. -/
def wRangeRun (toks : List WireTok) (pos n : ℕ) : ℕ :=
  (((wRangeStep toks)^[3 * toks.length] ([.eval pos n], [])).2).headD 0

private def wRangeCmdOk (P B : ℕ) : WRangeCmd → Prop
  | .eval pos n => pos ≤ P ∧ n.size ≤ B
  | .apply pos => pos ≤ P
  | .add | .maxOp => True

private theorem length_eWRangeCmd_le {P B : ℕ} {c : WRangeCmd} (hc : wRangeCmdOk P B c) :
    (eWRangeCmd c).length ≤ 2 * P + B + 5 := by
  cases c <;>
    simp only [wRangeCmdOk, eWRangeCmd_apply, eWRangeCmd_toSum, encSum_inl, encSum_inr,
      encUnit_apply, List.length_cons, List.length_nil, length_encProd, encUnary_apply,
      List.length_replicate, length_encNat_eq_size] at hc ⊢ <;>
    omega

private def wRangeStateOk (C V P B : ℕ) (st : List WRangeCmd × List ℕ) : Prop :=
  StackBounds C V (wRangeCmdOk P B) (fun v => v.size ≤ B) st

private theorem wRangeStep_ok (toks : List WireTok) {C V P B : ℕ}
    {st : List WRangeCmd × List ℕ} (h : wRangeStateOk C V P B st) :
    let M := (encList eWireTok toks).length + 6
    wRangeStateOk (C + 2) (V + 1) (P + M) (B + M) (wRangeStep toks st) := by
  dsimp only
  set M := (encList eWireTok toks).length + 6
  refine StackBounds.step (step := wRangeStep toks) h (Nat.le_add_right ..) ?_
    (fun _ h => h.trans (Nat.le_add_right ..)) (fun _ => rfl) ?_
  · intro c hc
    cases c <;> simp only [wRangeCmdOk] at hc ⊢ <;> omega
  · intro cmd rest vs hcmd hC hV hrest hvs hvs' pop push
    cases cmd with
    | eval pos j =>
      simp only [wRangeCmdOk] at hcmd
      simp only [wRangeStep]
      cases htok : toks[pos]? with
      | none => exact push 0 (by simp)
      | some tok =>
        have htb := wireTokBits_mem_le (List.mem_of_getElem? htok)
        cases tok with
        | affine a b =>
          simp only [wireTokBits] at htb
          have := size_add_le_max (a * j + b) 1
          have := size_add_le_max (a * j) b
          have := size_mul_le a j
          have : (1 : ℕ).size = 1 := by decide
          exact push _ (by omega)
        | table l =>
          simp only [wireTokBits] at htb
          have := size_add_le_max (l.sum + j) 1
          have := size_add_le_max l.sum j
          have := size_sum_le l
          have : (1 : ℕ).size = 1 := by decide
          exact push _ (by omega)
        | digits R hiSz =>
          simp only [wireTokBits] at htb
          simp only [StackBounds, List.length_cons, List.forall_mem_cons, wRangeCmdOk]
          have hmax : (max R j).size ≤ B + M := by
            rcases max_cases R j with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> omega
          exact ⟨by omega, by omega, ⟨⟨by omega, by omega⟩, ⟨by omega, hmax⟩, trivial, hrest⟩,
            hvs'⟩
        | cond _ _ loSz =>
          simp only [wireTokBits] at htb
          simp only [StackBounds, List.length_cons, List.forall_mem_cons, wRangeCmdOk]
          exact ⟨by omega, by omega, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial, hrest⟩,
            hvs'⟩
        | comp fSz =>
          simp only [wireTokBits] at htb
          simp only [StackBounds, List.length_cons, List.forall_mem_cons, wRangeCmdOk]
          exact ⟨by omega, by omega, ⟨⟨by omega, by omega⟩, by omega, hrest⟩, hvs'⟩
    | apply pos =>
      simp only [wRangeCmdOk] at hcmd
      cases vs with
      | nil => exact pop
      | cons v vs' =>
        rw [List.length_cons] at hV
        simp only [wRangeStep, StackBounds, List.length_cons, List.forall_mem_cons, wRangeCmdOk]
        exact ⟨by omega, by omega, ⟨⟨by omega, hvs' v List.mem_cons_self⟩, hrest⟩,
          (List.forall_mem_cons.mp hvs').2⟩
    | add | maxOp =>
      rcases vs with _ | ⟨b, _ | ⟨a, vs⟩⟩
      · exact pop
      · exact pop
      · simp only [List.length_cons] at hV
        simp only [List.forall_mem_cons] at hvs hvs'
        have := size_add_le_max a b
        have := Nat.size_le_size (show max a b ≤ a + b by omega)
        simp only [wRangeStep, StackBounds, List.length_cons, List.forall_mem_cons]
        exact ⟨by omega, by omega, hrest, by omega, hvs'.2.2⟩

private theorem wRangeRun_size_le (toks : List WireTok) (pos n : ℕ) :
    (wRangeRun toks pos n).size ≤
      n.size + 3 * toks.length * ((encList eWireTok toks).length + 6) := by
  exact StackBounds.headD_size_le wRangeCmdOk (wRangeStep toks) 2 _ _
    (show wRangeCmdOk pos n.size (.eval pos n) from ⟨le_rfl, le_rfl⟩) (wRangeStep_ok toks) _

private theorem wRangeStep_polyTime :
    ComputableInPolyTime (fun q : List WireTok × (List WRangeCmd × List ℕ) => wRangeStep q.1 q.2)
      (encProd (encList eWireTok) (encProd (encList eWRangeCmd) (encList encNat)))
      (encProd (encList eWRangeCmd) (encList encNat)) := by
  let encToks := encList eWireTok
  let encSt := encProd (encList eWRangeCmd) (encList encNat)
  let encQ := encProd encToks encSt
  poly_fields ⟨htoks, hcs, hvs⟩ from encQ
  have hhd := (head? eWRangeCmd).comp hcs
  have htl := (listTail eWRangeCmd).comp hcs
  have args := snd encQ (encProd encNat encNat)
  have hcases := optionElimPair hhd ((const []).prod hvs) (eWRangeCmd_elim_polyTime
    (by
      let encE := encProd encQ (encProd encUnary encNat)
      poly_fields ⟨hq, hpos, hn⟩ from encE
      have hget := ComputableInPolyTime.getElem? (encA := eWireTok) (htoks.comp hq) hpos
      exact optionElimPair hget
        ((htl.comp hq).prod (cons' (const (encOut := encNat) 0) (hvs.comp hq)))
        (eWireTok_elim_polyTime
          (by
            have hp := fst encE (encProd encNat encNat)
            have ha := (fst encNat encNat).comp (snd encE (encProd encNat encNat))
            have hb := (snd encNat encNat).comp (snd encE (encProd encNat encNat))
            exact (htl.comp (hq.comp hp)).prod
              (cons' (binary_add' (binary_add' (binary_mul' ha (hn.comp hp)) hb) (const 1))
                (hvs.comp (hq.comp hp))))
          (by
            have hp := fst encE (encProd encNat encUnary)
            have hR := (fst encNat encUnary).comp (snd encE (encProd encNat encUnary))
            have hhi := (snd encNat encUnary).comp (snd encE (encProd encNat encUnary))
            have hp1 := unary_add' (hpos.comp hp) (const 1)
            have hp2 := unary_add' hp1 hhi
            exact (cons' (eWRangeCmd_eval_polyTime hp1 (hn.comp hp))
              (cons' (eWRangeCmd_eval_polyTime hp2 (binary_max' hR (hn.comp hp)))
                (cons' eWRangeCmd_add_polyTime (htl.comp (hq.comp hp))))).prod
              (hvs.comp (hq.comp hp)))
          (by
            have hp := fst encE (encProd encNat (encProd encNat encUnary))
            have hlo := (snd encNat encUnary).comp
              ((snd encNat _).comp (snd encE (encProd encNat (encProd encNat encUnary))))
            have hp1 := unary_add' (hpos.comp hp) (const 1)
            have hp2 := unary_add' hp1 hlo
            exact (cons' (eWRangeCmd_eval_polyTime hp1 (hn.comp hp))
              (cons' (eWRangeCmd_eval_polyTime hp2 (hn.comp hp))
                (cons' eWRangeCmd_maxOp_polyTime (htl.comp (hq.comp hp))))).prod
              (hvs.comp (hq.comp hp)))
          (by
            poly_fields ⟨hp, hfSz⟩ from encProd encE encUnary
            have hp1 := unary_add' (hpos.comp hp) (const 1)
            have hp2 := unary_add' hp1 hfSz
            exact (cons' (eWRangeCmd_eval_polyTime hp2 (hn.comp hp))
              (cons' (eWRangeCmd_apply_polyTime hp1) (htl.comp (hq.comp hp)))).prod
              (hvs.comp (hq.comp hp)))
          (by
            poly_fields ⟨hp, hl⟩ from encProd encE (encList encNat)
            exact (htl.comp (hq.comp hp)).prod
              (cons' (binary_add' (binary_add' (listSum_binary hl) (hn.comp hp)) (const 1))
                (hvs.comp (hq.comp hp))))))
    (by
      poly_fields ⟨hq, hpos⟩ from encProd encQ encUnary
      have hvh := (head? encNat).comp (hvs.comp hq)
      have hvt := (listTail encNat).comp (hvs.comp hq)
      exact optionElimPair hvh ((htl.comp hq).prod (const [])) (by
        poly_fields ⟨hp, hv⟩ from encProd (encProd encQ encUnary) encNat
        exact (cons' (eWRangeCmd_eval_polyTime (hpos.comp hp) hv)
          (htl.comp (hq.comp hp))).prod (hvt.comp hp)))
    ((binaryStackWithInput htl hvs (binary_add.comp (snd _ _))).comp (fst encQ encUnit))
    ((binaryStackWithInput htl hvs (binary_max' (fst' args) (snd' args))).comp
      (fst encQ encUnit)))
  refine hcases.of_enc_eq fun q => ?_
  congr 1
  rcases q with ⟨toks, ⟨cs, vs⟩⟩
  cases cs with
  | nil => rfl
  | cons cmd rest =>
    cases cmd with
    | eval pos n =>
      simp only [Function.comp_apply, List.head?_cons, Option.elim_some, eWRangeCmd_elim,
        eWRangeCmd_toSum, Sum.elim_inl, wRangeStep]
      cases h : toks[pos]? with
      | none => rfl
      | some tok => cases tok <;> simp [eWireTok_elim, eWireTok_toSum]
    | apply pos => cases vs <;> rfl
    | add => cases vs with | nil => rfl | cons _ vs1 => cases vs1 <;> rfl
    | maxOp => cases vs with | nil => rfl | cons _ vs1 => cases vs1 <;> rfl

theorem wRangeRun_polyTime :
    ComputableInPolyTime (fun q : (List WireTok × ℕ) × ℕ => wRangeRun q.1.1 q.1.2 q.2)
      (encProd (encProd (encList eWireTok) encUnary) encNat) encNat := by
  exact stackRun_polyTime eWireTok eWRangeCmd encNat 0 WRangeCmd.eval wRangeStep wRangeCmdOk
    (fun B v => v.size ≤ B) 2 6 5 id .self (fun _ _ => ⟨le_rfl, le_rfl⟩)
    length_eWRangeCmd_le (by intros; rw [length_encNat_eq_size]; omega) wRangeStep_ok
    (eWRangeCmd_eval_polyTime (fst _ _) (snd _ _)) wRangeStep_polyTime

private theorem wRangeStep_run (toks : List WireTok) (pos : ℕ) (f : WireExpr)
    (hsub : ∀ k < (wireToFlat f).length, toks[pos + k]? = (wireToFlat f)[k]?)
    (n : ℕ) (cs : List WRangeCmd) (vs : List ℕ) :
    ∃ steps ≤ 3 * (wireToFlat f).length,
      (wRangeStep toks)^[steps] (.eval pos n :: cs, vs) = (cs, f.rangeBound n :: vs) := by
  induction f generalizing pos n cs vs with
  | affine _ _ | table _ =>
    refine ⟨1, by simp [wireToFlat], ?_⟩
    simp [wRangeStep, sub_head hsub, WireExpr.rangeBound]
  | digits R hi lo ihHi ihLo =>
    have h0 := sub_head hsub
    obtain ⟨s1, hs1, hr1⟩ := ihHi (pos + 1) (sub_left hsub) n
      (.eval (pos + 1 + (wireToFlat hi).length) (max R n) :: .add :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihLo (pos + 1 + (wireToFlat hi).length) (sub_right hsub) (max R n)
      (.add :: cs) (hi.rangeBound n :: vs)
    refine ⟨1 + (s2 + (s1 + 1)), by simp [wireToFlat]; omega, ?_⟩
    simp only [Function.iterate_add_apply, Function.iterate_one, wRangeStep, h0]
    rw [hr1, hr2]
    simp [WireExpr.rangeBound]
  | cond R c lo hi ihLo ihHi =>
    have h0 := sub_head hsub
    obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) (sub_left hsub) n
      (.eval (pos + 1 + (wireToFlat lo).length) n :: .maxOp :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (wireToFlat lo).length) (sub_right hsub) n
      (.maxOp :: cs) (lo.rangeBound n :: vs)
    refine ⟨1 + (s2 + (s1 + 1)), by simp [wireToFlat]; omega, ?_⟩
    simp only [Function.iterate_add_apply, Function.iterate_one, wRangeStep, h0]
    rw [hr1, hr2]
    simp [WireExpr.rangeBound]
  | comp f g ihF ihG =>
    have h0 := sub_head hsub
    obtain ⟨s1, hs1, hr1⟩ := ihG (pos + 1 + (wireToFlat f).length) (sub_right hsub) n
      (.apply (pos + 1) :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihF (pos + 1) (sub_left hsub) (g.rangeBound n) cs vs
    refine ⟨s2 + (1 + (s1 + 1)), by simp [wireToFlat]; omega, ?_⟩
    simp only [Function.iterate_add_apply, Function.iterate_one, wRangeStep, h0]
    rw [hr1]
    exact hr2

theorem wRangeRun_eq (toks : List WireTok) (pos : ℕ) (f : WireExpr)
    (hsub : ∀ k < (wireToFlat f).length, toks[pos + k]? = (wireToFlat f)[k]?)
    (hlen : (wireToFlat f).length ≤ toks.length) (n : ℕ) :
    wRangeRun toks pos n = f.rangeBound n := by
  obtain ⟨steps, hsteps, hrun⟩ := wRangeStep_run toks pos f hsub n [] []
  have hfin := iterate_add_of_fixed (wRangeStep toks) hrun rfl (by omega : steps ≤ 3 * toks.length)
  simp [wRangeRun, hfin]

theorem wireExpr_rangeBound_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → WireExpr} {n : γ → ℕ}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => (f x).rangeBound (n x)) encIn encNat := by
  have h := wRangeRun_polyTime.comp (((wireToFlat_polyTime hf).prod (const 0)).prod hn)
  refine h.of_enc_eq fun x => ?_
  congr 1
  exact (wRangeRun_eq (wireToFlat (f x)) 0 (f x) (fun k _ => by simp) le_rfl (n x)).symm

/-! #### `WireExpr.inputImage` stack evaluator -/

/-- Control command for stack evaluation of `WireExpr.inputImage`. -/
inductive WImgCmd where
  | eval (pos m : ℕ)
  | shift (c : ℕ)
  | union
  deriving DecidableEq, Inhabited

enc_inductive eWImgCmd : WImgCmd where
  | eval : encUnary, encNat
  | shift : encNat
  | union

attribute [nolint defsWithUnderscore] eWImgCmd_toSum eWImgCmd_elim

/-- One stack-machine step for `WireExpr.inputImage`. -/
def wImgStep (toks : List WireTok) (lo hi : ℕ) :
    List WImgCmd × List (ℕ × ℕ) → List WImgCmd × List (ℕ × ℕ)
  | ([], vs) => ([], vs)
  | (.eval pos m :: cs, vs) =>
    match toks[pos]? with
    | some (.affine a b) =>
      let r :=
        if hi ≤ lo then (0, 0)
        else if a = 0 then (if lo ≤ b ∧ b < hi then (0, m) else (0, 0))
        else if hi ≤ b then (0, 0)
        else ((lo - b) / a, min m ((hi - b + a - 1) / a))
      (cs, r :: vs)
    | some (.digits R hiSz) =>
      let r :=
        match toks[pos + 1]? with
        | some (.affine a b) =>
          if hi ≤ lo then (0, 0)
          else if R = 0 ∨ a = 0 then (0, m)
          else if hi ≤ b then (0, 0)
          else
            let qLo := (lo - (b + wRangeRun toks (pos + 1 + hiSz) R)) / a
            let qHi := (hi - b + a - 1) / a
            (qLo * R, min m (qHi * R))
        | _ => if hi ≤ lo then (0, 0) else (0, m)
      (cs, r :: vs)
    | some (.cond R c loSz) =>
      if R = 0 then
        (.eval (pos + 1) (min c m) :: .eval (pos + 1 + loSz) (m - c) :: .shift c :: .union :: cs,
          vs)
      else (cs, (if hi ≤ lo then (0, 0) else (0, m)) :: vs)
    | _ => (cs, (if hi ≤ lo then (0, 0) else (0, m)) :: vs)
  | (.shift c :: cs, r :: vs) => (cs, shiftInterval c r :: vs)
  | (.shift _ :: cs, []) => (cs, [])
  | (.union :: cs, r2 :: r1 :: vs) => (cs, intervalUnion r1 r2 :: vs)
  | (.union :: cs, vs) => (cs, vs)

/-- Stack-machine evaluation of `WireExpr.inputImage` on flattened tokens starting at `pos`. -/
def wImgRun (toks : List WireTok) (pos m lo hi : ℕ) : ℕ × ℕ :=
  (((wImgStep toks lo hi)^[3 * toks.length] ([.eval pos m], [])).2).headD (0, 0)

private def wImgCmdOk (P B : ℕ) : WImgCmd → Prop
  | .eval pos m => pos ≤ P ∧ m.size ≤ B
  | .shift c => c.size ≤ B
  | .union => True

private theorem length_eWImgCmd_le {P B : ℕ} {c : WImgCmd} (hc : wImgCmdOk P B c) :
    (eWImgCmd c).length ≤ 2 * P + B + 5 := by
  cases c <;>
    simp only [wImgCmdOk, eWImgCmd_apply, eWImgCmd_toSum, encSum_inl, encSum_inr,
      encUnit_apply, List.length_cons, List.length_nil, length_encProd, encUnary_apply,
      List.length_replicate, length_encNat_eq_size] at hc ⊢ <;>
    omega

/-- Shifting a nonempty interval adds at most one bit to the larger operand width.
Empty intervals are sent to zero. -/
theorem size_shiftInterval_le (c : ℕ) (r : ℕ × ℕ) :
    (shiftInterval c r).1.size ≤ max c.size r.1.size + 1 ∧
    (shiftInterval c r).2.size ≤ max c.size r.2.size + 1 := by
  unfold shiftInterval
  split
  · simp
  · exact ⟨size_add_le_max _ _, size_add_le_max _ _⟩

/-- Each endpoint of the enclosing interval fits in the larger of the two
corresponding input widths, including when one input is empty. -/
theorem size_intervalUnion_le (a b : ℕ × ℕ) :
    (intervalUnion a b).1.size ≤ max a.1.size b.1.size ∧
    (intervalUnion a b).2.size ≤ max a.2.size b.2.size := by
  unfold intervalUnion
  split_ifs
  · exact ⟨le_max_right _ _, le_max_right _ _⟩
  · exact ⟨le_max_left _ _, le_max_left _ _⟩
  · exact ⟨(Nat.size_le_size (min_le_left _ _)).trans (le_max_left _ _),
      by dsimp only; rw [max_def]; split <;> omega⟩

private def wImgStateOk (C V P B : ℕ) (st : List WImgCmd × List (ℕ × ℕ)) : Prop :=
  StackBounds C V (wImgCmdOk P B) (fun r => r.1.size ≤ B ∧ r.2.size ≤ B) st

private theorem wImgStep_ok (toks : List WireTok) (lo hi : ℕ) {C V P B : ℕ}
    {st : List WImgCmd × List (ℕ × ℕ)} (h : wImgStateOk C V P B st) :
    let M := (encList eWireTok toks).length + lo.size + hi.size + 6
    wImgStateOk (C + 3) (V + 1) (P + M) (B + M) (wImgStep toks lo hi st) := by
  dsimp only
  set M := (encList eWireTok toks).length + lo.size + hi.size + 6
  refine StackBounds.step (step := wImgStep toks lo hi) h (Nat.le_add_right ..) ?_
    (fun _ h => ⟨h.1.trans (Nat.le_add_right ..), h.2.trans (Nat.le_add_right ..)⟩)
    (fun _ => rfl) ?_
  · intro c hc
    cases c <;> simp only [wImgCmdOk] at hc ⊢ <;> omega
  · intro cmd rest vs hcmd hC hV hrest hvs hvs' pop push
    cases cmd with
    | eval pos m =>
      simp only [wImgCmdOk] at hcmd
      simp only [wImgStep]
      have htriv := push (if hi ≤ lo then (0, 0) else (0, m)) (by
        split
        · simp
        · simp; omega)
      cases htok : toks[pos]? with
      | none => exact htriv
      | some tok =>
        have htb := wireTokBits_mem_le (List.mem_of_getElem? htok)
        cases tok with
        | affine a b =>
          dsimp only
          apply push
          split_ifs
          · simp
          · simp; omega
          · simp
          · simp
          · exact ⟨le_trans (Nat.size_le_size (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)))
              (by omega), le_trans (Nat.size_le_size (min_le_left _ _)) (by omega)⟩
        | digits R hiSz =>
          simp only [wireTokBits] at htb
          dsimp only
          cases htok1 : toks[pos + 1]? with
          | none => exact htriv
          | some tok1 =>
            cases tok1 with
            | affine a b =>
              dsimp only
              apply push
              split_ifs
              · simp
              · simp; omega
              · simp
              · have hdiv : ((lo - (b + wRangeRun toks (pos + 1 + hiSz) R)) / a).size ≤
                    lo.size :=
                  Nat.size_le_size (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))
                have hmul := size_mul_le ((lo - (b + wRangeRun toks (pos + 1 + hiSz) R)) / a) R
                exact ⟨by dsimp only; omega,
                  le_trans (Nat.size_le_size (min_le_left _ _)) (by omega)⟩
            | _ => exact htriv
        | cond R c loSz =>
          simp only [wireTokBits] at htb
          dsimp only
          split
          · have := Nat.size_le_size (min_le_right c m)
            have := Nat.size_le_size (Nat.sub_le m c)
            simp only [StackBounds, List.length_cons, List.forall_mem_cons, wImgCmdOk]
            exact ⟨by omega, by omega,
              ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, trivial, hrest⟩, hvs'⟩
          · exact htriv
        | comp _ | table _ => exact htriv
    | shift c =>
      simp only [wImgCmdOk] at hcmd
      cases vs with
      | nil => exact pop
      | cons r vs' =>
        rw [List.length_cons] at hV
        have hr := hvs r List.mem_cons_self
        have := size_shiftInterval_le c r
        simp only [wImgStep, StackBounds, List.forall_mem_cons, List.length_cons]
        exact ⟨by omega, by omega, hrest, ⟨by omega, by omega⟩, (List.forall_mem_cons.mp hvs').2⟩
    | union =>
      rcases vs with _ | ⟨b, _ | ⟨a, vs⟩⟩
      · exact pop
      · exact pop
      · simp only [List.length_cons] at hV
        simp only [List.forall_mem_cons] at hvs'
        have := size_intervalUnion_le a b
        simp only [wImgStep, StackBounds, List.forall_mem_cons, List.length_cons]
        exact ⟨by omega, by omega, hrest, ⟨by omega, by omega⟩, hvs'.2.2⟩

private theorem wImgStep_polyTime :
    ComputableInPolyTime
      (fun q : (List WireTok × (ℕ × ℕ)) × (List WImgCmd × List (ℕ × ℕ)) =>
        wImgStep q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encProd (encProd (encList eWireTok) (encProd encNat encNat))
        (encProd (encList eWImgCmd) (encList (encProd encNat encNat))))
      (encProd (encList eWImgCmd) (encList (encProd encNat encNat))) := by
  let encPar := encProd (encList eWireTok) (encProd encNat encNat)
  let encProdN := encProd encNat encNat
  let encSt := encProd (encList eWImgCmd) (encList encProdN)
  let encQ := encProd encPar encSt
  poly_fields ⟨⟨htoks, hlo, hhi⟩, hcs, hvs⟩ from encQ
  have hhd := (head? eWImgCmd).comp hcs
  have htl := (listTail eWImgCmd).comp hcs
  have hcases := optionElimPair hhd ((const []).prod hvs) (eWImgCmd_elim_polyTime
    (by
      let encE := encProd encQ (encProd encUnary encNat)
      poly_fields ⟨hq, hpos, hm⟩ from encE
      have hdefR : ComputableInPolyTime (fun p : ((List WireTok × (ℕ × ℕ)) ×
          (List WImgCmd × List (ℕ × ℕ))) × (ℕ × ℕ) =>
          if p.1.1.2.2 ≤ p.1.1.2.1 then (0, 0) else (0, p.2.2)) encE encProdN :=
        ite_decide (binary_le' (hhi.comp hq) (hlo.comp hq)) (const (0, 0))
          ((const (encOut := encNat) 0).prod hm)
      have hget := ComputableInPolyTime.getElem? (encA := eWireTok) (htoks.comp hq) hpos
      exact optionElimPair hget ((htl.comp hq).prod (cons' hdefR (hvs.comp hq)))
        (eWireTok_elim_polyTime
          (by
            have hp := fst encE (encProd encNat encNat)
            have ha := (fst encNat encNat).comp (snd encE (encProd encNat encNat))
            have hb := (snd encNat encNat).comp (snd encE (encProd encNat encNat))
            have hlo' := hlo.comp (hq.comp hp)
            have hhi' := hhi.comp (hq.comp hp)
            have hm' := hm.comp hp
            have hr := ite_decide (binary_le' hhi' hlo') (const (0, 0))
              (ite_decide (binary_le' ha (const 0))
                ((bool_and' (binary_le' hlo' hb) (binary_lt' hb hhi')).ite
                  ((const (encOut := encNat) 0).prod hm') (const (0, 0)))
                (ite_decide (binary_le' hhi' hb) (const (0, 0))
                  ((binary_div' (binary_sub' hlo' hb) ha).prod
                    (binary_min' hm'
                      (binary_div' (binary_sub' (binary_add' (binary_sub' hhi' hb) ha) (const 1))
                        ha)))))
            exact (htl.comp (hq.comp hp)).prod (cons' hr (hvs.comp (hq.comp hp))))
          (by
            let encD := encProd encE (encProd encNat encUnary)
            have hp : ComputableInPolyTime (fun r : (((List WireTok × (ℕ × ℕ)) ×
                (List WImgCmd × List (ℕ × ℕ))) × (ℕ × ℕ)) × (ℕ × ℕ) => r.1) encD encE := fst _ _
            have hR : ComputableInPolyTime (fun r : (((List WireTok × (ℕ × ℕ)) ×
                (List WImgCmd × List (ℕ × ℕ))) × (ℕ × ℕ)) × (ℕ × ℕ) => r.2.1) encD encNat :=
              (fst _ _).comp (snd _ _)
            have hhiSz : ComputableInPolyTime (fun r : (((List WireTok × (ℕ × ℕ)) ×
                (List WImgCmd × List (ℕ × ℕ))) × (ℕ × ℕ)) × (ℕ × ℕ) => r.2.2) encD encUnary :=
              (snd _ _).comp (snd _ _)
            have hget1 : ComputableInPolyTime (fun r : (((List WireTok × (ℕ × ℕ)) ×
                (List WImgCmd × List (ℕ × ℕ))) × (ℕ × ℕ)) × (ℕ × ℕ) => r.1.1.1.1[r.1.2.1 + 1]?)
                encD (encOption eWireTok) := by
              have h1 := htoks.comp (hq.comp hp)
              have h2 := unary_add' (hpos.comp hp) (const 1)
              fun_prop
            have hr := optionElimPair hget1 (hdefR.comp hp)
              (eWireTok_elim_polyTime
                (by
                  have hr' := fst encD (encProd encNat encNat)
                  have ha := (fst encNat encNat).comp (snd encD (encProd encNat encNat))
                  have hb := (snd encNat encNat).comp (snd encD (encProd encNat encNat))
                  have hlo' := hlo.comp (hq.comp (hp.comp hr'))
                  have hhi' := hhi.comp (hq.comp (hp.comp hr'))
                  have hm' := hm.comp (hp.comp hr')
                  have hR' := hR.comp hr'
                  have hrb := wRangeRun_polyTime.comp
                    (((htoks.comp (hq.comp (hp.comp hr'))).prod
                      (unary_add' (unary_add' (hpos.comp (hp.comp hr')) (const 1))
                        (hhiSz.comp hr'))).prod hR')
                  have hqLo := binary_div' (binary_sub' hlo' (binary_add' hb hrb)) ha
                  have hqHi := binary_div'
                    (binary_sub' (binary_add' (binary_sub' hhi' hb) ha) (const 1)) ha
                  exact ite_decide (binary_le' hhi' hlo') (const (0, 0))
                    ((bool_or' (binary_le' hR' (const 0)) (binary_le' ha (const 0))).ite
                      ((const (encOut := encNat) 0).prod hm')
                      (ite_decide (binary_le' hhi' hb) (const (0, 0))
                        ((binary_mul' hqLo hR').prod (binary_min' hm' (binary_mul' hqHi hR'))))))
                (hdefR.comp (hp.comp (fst encD _))) (hdefR.comp (hp.comp (fst encD _)))
                (hdefR.comp (hp.comp (fst encD _))) (hdefR.comp (hp.comp (fst encD _))))
            exact (htl.comp (hq.comp hp)).prod (cons' hr (hvs.comp (hq.comp hp))))
          (by
            have hp := fst encE (encProd encNat (encProd encNat encUnary))
            have hR := (fst encNat _).comp (snd encE (encProd encNat (encProd encNat encUnary)))
            have hc := (fst encNat encUnary).comp
              ((snd encNat _).comp (snd encE (encProd encNat (encProd encNat encUnary))))
            have hloSz := (snd encNat encUnary).comp
              ((snd encNat _).comp (snd encE (encProd encNat (encProd encNat encUnary))))
            have hp1 := unary_add' (hpos.comp hp) (const 1)
            have hp2 := unary_add' hp1 hloSz
            have hthen := (cons' (eWImgCmd_eval_polyTime hp1 (binary_min' hc (hm.comp hp)))
              (cons' (eWImgCmd_eval_polyTime hp2 (binary_sub' (hm.comp hp) hc))
                (cons' (eWImgCmd_shift_polyTime hc)
                  (cons' eWImgCmd_union_polyTime (htl.comp (hq.comp hp)))))).prod
              (hvs.comp (hq.comp hp))
            have helse := (htl.comp (hq.comp hp)).prod
              (cons' (hdefR.comp hp) (hvs.comp (hq.comp hp)))
            exact ite_decide (binary_le' hR (const 0)) hthen helse)
          (by
            have hp := fst encE encUnary
            exact (htl.comp (hq.comp hp)).prod (cons' (hdefR.comp hp) (hvs.comp (hq.comp hp))))
          (by
            have hp := fst encE (encList encNat)
            exact (htl.comp (hq.comp hp)).prod (cons' (hdefR.comp hp) (hvs.comp (hq.comp hp))))))
    (by
      have hq := fst encQ encNat
      have hp := fst (encProd encQ encNat) encProdN
      exact unaryStackWithInput (htl.comp hq) (hvs.comp hq)
        (shiftInterval_polyTime (snd' hp) (snd _ _)))
    (by
      have args := snd encQ (encProd encProdN encProdN)
      exact (binaryStackWithInput htl hvs
        (intervalUnion_polyTime (fst' args) (snd' args))).comp (fst encQ encUnit)))
  refine hcases.of_enc_eq fun q => ?_
  congr 1
  rcases q with ⟨⟨toks, ⟨lo, hi⟩⟩, ⟨cs, vs⟩⟩
  cases cs with
  | nil => rfl
  | cons cmd rest =>
    cases cmd with
    | eval pos m =>
      simp only [Function.comp_apply, List.head?_cons, Option.elim_some, eWImgCmd_elim,
        eWImgCmd_toSum, Sum.elim_inl, wImgStep]
      cases h : toks[pos]? with
      | none => rfl
      | some tok =>
        cases tok with
        | digits R hiSz =>
          simp only [Option.elim_some, eWireTok_elim, eWireTok_toSum, Sum.elim_inr, Sum.elim_inl]
          cases toks[pos + 1]? with
          | none => rfl
          | some tok1 =>
            cases tok1 <;> simp
        | _ =>
          simp [eWireTok_elim, eWireTok_toSum, Bool.and_eq_true, decide_eq_true_eq]
    | shift c => cases vs <;> rfl
    | union => cases vs with | nil => rfl | cons _ vs1 => cases vs1 <;> rfl

theorem wImgRun_polyTime :
    ComputableInPolyTime
      (fun q : ((List WireTok × ℕ) × ℕ) × (ℕ × ℕ) =>
        wImgRun q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encProd (encProd (encProd (encList eWireTok) encUnary) encNat) (encProd encNat encNat))
      (encProd encNat encNat) := by
  let encProdN := encProd encNat encNat
  let encQ := encProd (encProd (encProd (encList eWireTok) encUnary) encNat) encProdN
  poly_fields ⟨⟨⟨htoks, hpos⟩, hm⟩, hlo, hhi⟩ from encQ
  have hsteps := unary_mul.comp ((const 3).prod ((length_list eWireTok).comp htoks))
  have hL := ((htoks.polyBounded_length.add (polyBounded_natSize hlo)).add
    (polyBounded_natSize hhi)).add (.const 6)
  refine boundedStackRun_polyTime (fun p : List WireTok × ℕ × ℕ => wImgStep p.1 p.2.1 p.2.2)
    (htoks.prod (snd _ _)) hsteps (eWImgCmd_eval_polyTime hpos hm) wImgStep_polyTime
    (fun _ => wImgCmdOk)
    (fun B v => v.1.size ≤ B ∧ v.2.size ≤ B) (0, 0) 3 1
    hpos.polyBounded (polyBounded_natSize hm) hL hL (.const 5)
    (fun _ => ⟨le_rfl, le_rfl⟩) ?_ intervalValueLength (fun q => wImgStep_ok q.1.1.1 q.2.1 q.2.2)
  intro _ P B c hc
  simpa only [one_mul] using length_eWImgCmd_le hc

private theorem wImgStep_run (toks : List WireTok) (pos : ℕ) (f : WireExpr)
    (hsub : ∀ k < (wireToFlat f).length, toks[pos + k]? = (wireToFlat f)[k]?)
    (hlen : (wireToFlat f).length ≤ toks.length) (m lo hi : ℕ)
    (cs : List WImgCmd) (vs : List (ℕ × ℕ)) :
    ∃ steps ≤ 3 * (wireToFlat f).length,
      (wImgStep toks lo hi)^[steps] (.eval pos m :: cs, vs) = (cs, f.inputImage m lo hi :: vs) := by
  induction f generalizing pos m cs vs with
  | affine _ _ | table _ =>
    refine ⟨1, by simp [wireToFlat], ?_⟩
    simp [wImgStep, sub_head hsub, WireExpr.inputImage]
  | comp f g _ _ =>
    refine ⟨1, by simp [wireToFlat]; omega, ?_⟩
    simp [wImgStep, sub_head hsub, WireExpr.inputImage]
  | digits R hiE loE _ _ =>
    refine ⟨1, by simp [wireToFlat]; omega, ?_⟩
    have h0 := sub_head hsub
    have h1 := sub_left hsub 0 (wireToFlat_pos hiE)
    simp only [Nat.add_zero] at h1
    cases hiE with
    | affine a b =>
      simp only [wireToFlat, List.getElem?_cons_zero] at h1
      have hloSub := sub_right hsub
      have hloLen : (wireToFlat loE).length ≤ toks.length := by
        simp only [wireToFlat, List.length_cons, List.length_append] at hlen; omega
      have hrb := wRangeRun_eq toks (pos + 1 + (wireToFlat (WireExpr.affine a b)).length) loE
        hloSub hloLen R
      simp only [Function.iterate_one, wImgStep, h0, h1, hrb, WireExpr.inputImage]
    | digits _ _ _ | cond _ _ _ _ | comp _ _ | table _ =>
      simp only [wireToFlat, List.getElem?_cons_zero] at h1
      simp [wImgStep, h0, h1, WireExpr.inputImage]
  | cond R c loE hiE ihLo ihHi =>
    have h0 := sub_head hsub
    cases R with
    | zero =>
      simp only [wireToFlat, List.length_cons, List.length_append] at hlen
      obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) (sub_left hsub) (by omega) (min c m)
        (.eval (pos + 1 + (wireToFlat loE).length) (m - c) :: .shift c :: .union :: cs) vs
      obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (wireToFlat loE).length) (sub_right hsub) (by omega)
        (m - c) (.shift c :: .union :: cs) (loE.inputImage (min c m) lo hi :: vs)
      refine ⟨1 + (1 + (s2 + (s1 + 1))), by simp [wireToFlat]; omega, ?_⟩
      simp only [Function.iterate_add_apply, Function.iterate_one, wImgStep, h0, ↓reduceIte]
      rw [hr1, hr2]
      simp [WireExpr.inputImage]
    | succ R =>
      refine ⟨1, by simp [wireToFlat]; omega, ?_⟩
      simp [wImgStep, h0, WireExpr.inputImage]

theorem wImgRun_eq (toks : List WireTok) (pos : ℕ) (f : WireExpr)
    (hsub : ∀ k < (wireToFlat f).length, toks[pos + k]? = (wireToFlat f)[k]?)
    (hlen : (wireToFlat f).length ≤ toks.length) (m lo hi : ℕ) :
    wImgRun toks pos m lo hi = f.inputImage m lo hi := by
  obtain ⟨steps, hsteps, hrun⟩ := wImgStep_run toks pos f hsub hlen m lo hi [] []
  have hfin := iterate_add_of_fixed (wImgStep toks lo hi) hrun rfl
    (by omega : steps ≤ 3 * toks.length)
  simp [wImgRun, hfin]

theorem wireExpr_inputImage_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → WireExpr} {m lo hi : γ → ℕ}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hm : ComputableInPolyTime m encIn encNat)
    (hlo : ComputableInPolyTime lo encIn encNat)
    (hhi : ComputableInPolyTime hi encIn encNat) :
    ComputableInPolyTime (fun x => (f x).inputImage (m x) (lo x) (hi x))
      encIn (encProd encNat encNat) := by
  have h := wImgRun_polyTime.comp
    ((((wireToFlat_polyTime hf).prod (const 0)).prod hm).prod (hlo.prod hhi))
  refine h.of_enc_eq fun x => ?_
  congr 1
  exact (wImgRun_eq (wireToFlat (f x)) 0 (f x) (fun k _ => by simp) le_rfl (m x) (lo x) (hi x)).symm

/-! #### `WireExpr.candsBounded` and `WireExpr.preimagesBounded` -/

/-- Control command for capped stack enumeration of `WireExpr.cands`. -/
inductive WCandCmd where
  | cands (pos y n : ℕ)
  | mapMulAdd (R s : ℕ)
  | mapAdd (c : ℕ)
  | append
  | flatMap (pos n : ℕ)
  deriving DecidableEq, Inhabited

enc_inductive eWCandCmd : WCandCmd where
  | cands : encUnary, encNat, encNat
  | mapMulAdd : encNat, encNat
  | mapAdd : encNat
  | append
  | flatMap : encUnary, encNat

attribute [nolint defsWithUnderscore] eWCandCmd_toSum eWCandCmd_elim

/-- One stack-machine step for capped `WireExpr.cands`. -/
def wCandStep (toks : List WireTok) (cap : ℕ) :
    List WCandCmd × List (List ℕ) → List WCandCmd × List (List ℕ)
  | ([], vs) => ([], vs)
  | (.cands pos y n :: cs, vs) =>
    match toks[pos]? with
    | none => (cs, [] :: vs)
    | some (.affine a b) =>
      let res :=
        if a = 0 then []
        else if b ≤ y ∧ (y - b) % a = 0 then [(y - b) / a].take cap
        else []
      (cs, res :: vs)
    | some (.table l) =>
      let res := ((List.range l.length).filter (fun i => l.getD i i == y) ++ [y]).take cap
      (cs, res :: vs)
    | some (.digits R hiSz) =>
      if R = 0 then
        (.cands (pos + 1 + hiSz) (y - wEvalRun toks (pos + 1) 0) n :: cs, vs)
      else if cap < R then (cs, [] :: vs)
      else
        let cmds := (List.range (min cap R)).flatMap fun s =>
          [.cands (pos + 1) (y - wEvalRun toks (pos + 1 + hiSz) s) n, .mapMulAdd R s, .append]
        (cmds ++ cs, [] :: vs)
    | some (.cond _ c loSz) =>
      (.cands (pos + 1) y n :: .cands (pos + 1 + loSz) y n :: .mapAdd c :: .append :: cs, vs)
    | some (.comp fSz) =>
      let gn := wRangeRun toks (pos + 1 + fSz) n
      (.cands (pos + 1) y gn :: .flatMap (pos + 1 + fSz) n :: cs, vs)
  | (.mapMulAdd R s :: cs, xs :: vs) => (cs, (xs.map (· * R + s)).take cap :: vs)
  | (.mapMulAdd _ _ :: cs, []) => (cs, [])
  | (.mapAdd c :: cs, xs :: vs) => (cs, (xs.map (· + c)).take cap :: vs)
  | (.mapAdd _ :: cs, []) => (cs, [])
  | (.append :: cs, r :: l :: vs) => (cs, (l ++ r).take cap :: vs)
  | (.append :: cs, vs) => (cs, vs)
  | (.flatMap pos n :: cs, zs :: vs) =>
    let cmds := (zs.take cap).flatMap fun z => [.cands pos z n, .append]
    (cmds ++ cs, [] :: vs)
  | (.flatMap _ _ :: cs, []) => (cs, [])

/-- Capped stack enumeration of candidate preimages for flattened `WireExpr` tokens. -/
def wCandRun (toks : List WireTok) (pos cap y n : ℕ) : List ℕ :=
  (((wCandStep toks cap)^[4 * toks.length * (cap + 1)] ([.cands pos y n], [])).2).headD []

/-- Capped candidate preimages of `WireExpr` (equals `f.cands y n` when
`f.Nondeg ∧ f.fanout ≤ cap`). -/
def wireCandsBounded (f : WireExpr) (cap y n : ℕ) : List ℕ :=
  wCandRun (wireToFlat f) 0 cap y n

/-- Capped exact preimages of `WireExpr` (equals `f.preimages y n` when
`f.Nondeg ∧ f.fanout ≤ cap`). -/
def wirePreimagesBounded (f : WireExpr) (cap y n : ℕ) : List ℕ :=
  ((wireCandsBounded f cap y n).filter fun j => decide (j < n ∧ f.eval j = y)).dedup

-- Candidate widths depend on y. The larger growth of the range parameter n
-- only matters for the state encoding, so keep these two bounds separate.
private def wCandCmdBound (L cap P Y N : ℕ) : WCandCmd → Prop
  | .cands pos y n => pos ≤ P ∧ y.size ≤ Y ∧ n.size ≤ N
  | .mapMulAdd R s => R.size ≤ L ∧ s.size ≤ cap
  | .mapAdd c => c.size ≤ L
  | .append => True
  | .flatMap pos n => pos ≤ P ∧ n.size ≤ N

private theorem length_eWCandCmd_le {L cap P Y N : ℕ} {c : WCandCmd}
    (hc : wCandCmdBound L cap P Y N c) :
    (eWCandCmd c).length ≤ 2 * P + 2 * Y + N + (2 * L + cap + 8) := by
  cases c <;>
    simp only [wCandCmdBound, eWCandCmd_apply, eWCandCmd_toSum, encSum_inl,
      encSum_inr, encUnit_apply, List.length_cons, List.length_nil, length_encProd,
      encUnary_apply, List.length_replicate, length_encNat_eq_size] at hc ⊢ <;>
    omega

private def wCandBound (L cap C V P Y N : ℕ) (st : List WCandCmd × List (List ℕ)) : Prop :=
  StackBounds C V (wCandCmdBound L cap P Y N) (fun xs => xs.length ≤ cap ∧ ∀ v ∈ xs, v.size ≤ Y) st

private theorem wCandBound.step (toks : List WireTok) (cap : ℕ) {C V P Y N : ℕ}
    {st : List WCandCmd × List (List ℕ)}
    (h : wCandBound ((encList eWireTok toks).length + 6) cap C V P Y N st) :
    let L := (encList eWireTok toks).length + 6
    let My := L + cap + 4
    let Mn := 3 * L * L + cap + 4
    wCandBound L cap (C + (3 * cap + 3)) (V + 1) (P + L) (Y + My) (N + Mn)
      (wCandStep toks cap st) := by
  dsimp only
  set L := (encList eWireTok toks).length + 6
  set My := L + cap + 4
  set Mn := 3 * L * L + cap + 4
  have hlenToks : toks.length ≤ L := le_trans (list_length_le_encList eWireTok toks) (by omega)
  refine StackBounds.step (step := wCandStep toks cap) h (Nat.le_add_right ..) ?_
    (fun _ h => ⟨h.1, fun v hv => (h.2 v hv).trans (Nat.le_add_right ..)⟩) (fun _ => rfl) ?_
  · intro c hc
    cases c <;> simp only [wCandCmdBound] at hc ⊢ <;> omega
  · intro cmd rest vs hcmd hC hV hrest hvs hvs' pop push
    have mapTop (f : ℕ → ℕ) (hf : ∀ u : ℕ, u.size ≤ Y → (f u).size ≤ Y + My) :
        wCandBound L cap (C + (3 * cap + 3)) (V + 1) (P + L) (Y + My) (N + Mn)
          (rest, vs.modifyHead (fun xs => (xs.map f).take cap)) := by
      cases vs with
      | nil => exact pop
      | cons xs vs' =>
        rw [List.length_cons] at hV
        simp only [List.modifyHead, wCandBound, StackBounds, List.length_cons, List.forall_mem_cons]
        refine ⟨by omega, by omega, hrest, ⟨by simp, ?_⟩, (List.forall_mem_cons.mp hvs').2⟩
        intro v hv
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hv)
        exact hf u ((hvs xs List.mem_cons_self).2 u hu)
    cases cmd with
    | cands pos y n =>
      simp only [wCandCmdBound] at hcmd
      simp only [wCandStep]
      cases htok : toks[pos]? with
      | none => exact push [] (by simp)
      | some tok =>
        have htb := wireTokBits_mem_le (List.mem_of_getElem? htok)
        cases tok with
        | affine a b =>
          dsimp only
          split_ifs
          · exact push [] (by simp)
          · refine push _ ⟨by simp, fun v hv => ?_⟩
            have hv' := List.mem_of_mem_take hv
            rw [List.mem_singleton] at hv'
            subst v
            exact (Nat.size_le_size ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))).trans
              (by omega)
          · exact push [] (by simp)
        | table l =>
          simp only [wireTokBits] at htb
          refine push _ ⟨by simp, fun v hv => ?_⟩
          have hv' := List.mem_of_mem_take hv
          simp only [List.mem_append, List.mem_filter, List.mem_range, List.mem_singleton] at hv'
          rcases hv' with ⟨hlt, _⟩ | rfl
          · exact (Nat.size_le_self v).trans (by omega)
          · omega
        | digits R hiSz =>
          simp only [wireTokBits] at htb
          dsimp only
          split_ifs
          · simp only [StackBounds, List.length_cons, List.forall_mem_cons, wCandCmdBound]
            have := Nat.size_le_size (Nat.sub_le y (wEvalRun toks (pos + 1) 0))
            exact ⟨by omega, by omega, ⟨⟨by omega, by omega, by omega⟩, hrest⟩, hvs'⟩
          · exact push [] (by simp)
          · refine ⟨?_, by simp only [List.length_cons]; omega,
              List.forall_mem_append.mpr ⟨?_, hrest⟩, List.forall_mem_cons.mpr ⟨by simp, hvs'⟩⟩
            · simp only [List.length_append, List.length_flatMap, List.length_cons,
                List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul,
                List.length_range]
              omega
            · intro cm hcm
              obtain ⟨s, hs, hcm⟩ := List.mem_flatMap.mp hcm
              have hs' := List.mem_range.mp hs
              have := Nat.size_le_self s
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
              rcases hcm with rfl | rfl | rfl
              · exact ⟨by omega, (Nat.size_le_size (Nat.sub_le _ _)).trans (by omega), by omega⟩
              · exact ⟨by omega, by omega⟩
              · trivial
        | cond _ c loSz =>
          simp only [wireTokBits] at htb
          simp only [StackBounds, List.length_cons, List.forall_mem_cons, wCandCmdBound]
          exact ⟨by omega, by omega,
            ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, by omega, trivial,
              hrest⟩, hvs'⟩
        | comp fSz =>
          simp only [wireTokBits] at htb
          have hrb : (wRangeRun toks (pos + 1 + fSz) n).size ≤ n.size + 3 * toks.length * L :=
            wRangeRun_size_le toks (pos + 1 + fSz) n
          have hmul : 3 * toks.length * L ≤ 3 * L * L :=
            Nat.mul_le_mul_right L (Nat.mul_le_mul_left 3 hlenToks)
          simp only [StackBounds, List.length_cons, List.forall_mem_cons, wCandCmdBound]
          exact ⟨by omega, by omega,
            ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, hrest⟩, hvs'⟩
    | mapMulAdd R s =>
      simp only [wCandCmdBound] at hcmd
      have hm := mapTop (· * R + s) fun u hu => by
        have := size_mul_le u R
        exact (size_add_le_max (u * R) s).trans (by omega)
      cases vs <;> exact hm
    | mapAdd c =>
      simp only [wCandCmdBound] at hcmd
      have hm := mapTop (· + c) fun u hu => (size_add_le_max u c).trans (by omega)
      cases vs <;> exact hm
    | append =>
      rcases vs with _ | ⟨r, _ | ⟨l, vs⟩⟩
      · exact pop
      · exact pop
      · simp only [List.length_cons] at hV
        simp only [List.forall_mem_cons] at hvs'
        obtain ⟨⟨_, hr⟩, ⟨_, hl⟩, htail⟩ := hvs'
        simp only [wCandStep, StackBounds, List.length_cons, List.forall_mem_cons]
        refine ⟨by omega, by omega, hrest, ⟨by simp, fun v hv => ?_⟩, htail⟩
        exact (List.mem_append.mp (List.mem_of_mem_take hv)).elim (hl v) (hr v)
    | flatMap pos n =>
      simp only [wCandCmdBound] at hcmd
      cases vs with
      | nil => exact pop
      | cons zs vs' =>
        rw [List.length_cons] at hV
        simp only [wCandStep]
        refine ⟨?_, by simp only [List.length_cons]; omega,
          List.forall_mem_append.mpr ⟨?_, hrest⟩,
          List.forall_mem_cons.mpr ⟨by simp, (List.forall_mem_cons.mp hvs').2⟩⟩
        · simp only [List.length_append, List.length_flatMap, List.length_cons, List.length_nil,
            List.map_const', List.sum_replicate, smul_eq_mul, List.length_take]
          omega
        · intro cm hcm
          obtain ⟨z, hz, hcm⟩ := List.mem_flatMap.mp hcm
          have := (hvs zs List.mem_cons_self).2 z (List.mem_of_mem_take hz)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
          rcases hcm with rfl | rfl
          · exact ⟨by omega, by omega, by omega⟩
          · trivial

private theorem wCandStep_polyTime :
    ComputableInPolyTime
      (fun q : (List WireTok × ℕ) × (List WCandCmd × List (List ℕ)) => wCandStep q.1.1 q.1.2 q.2)
      (encProd (encProd (encList eWireTok) encUnary)
        (encProd (encList eWCandCmd) (encList (encList encNat))))
      (encProd (encList eWCandCmd) (encList (encList encNat))) := by
  let encPar := encProd (encList eWireTok) encUnary
  let encLN := encList encNat
  let encSt := encProd (encList eWCandCmd) (encList encLN)
  let encQ := encProd encPar encSt
  poly_fields ⟨⟨htoks, hcap⟩, hcs, hvs⟩ from encQ
  have hhd := (head? eWCandCmd).comp hcs
  have htl := (listTail eWCandCmd).comp hcs
  have hcases := optionElimPair hhd ((const []).prod hvs) (eWCandCmd_elim_polyTime
    (by
      let encE := encProd encQ (encProd encUnary (encProd encNat encNat))
      poly_fields ⟨hq, hpos, hy, hn⟩ from encE
      have hget := ComputableInPolyTime.getElem? (encA := eWireTok) (htoks.comp hq) hpos
      exact optionElimPair hget ((htl.comp hq).prod (cons' (const []) (hvs.comp hq)))
        (eWireTok_elim_polyTime
          (by
            have hp := fst encE (encProd encNat encNat)
            have ha := (fst encNat encNat).comp (snd encE (encProd encNat encNat))
            have hb := (snd encNat encNat).comp (snd encE (encProd encNat encNat))
            have hy' := hy.comp hp
            have hsub := binary_sub' hy' hb
            have hsing := cons' (binary_div' hsub ha) (const (encOut := encLN) [])
            have htake := listTakeWithInput hsing (hcap.comp (hq.comp hp))
            have hres := ite_decide (binary_le' ha (const 0)) (const [])
              ((bool_and' (binary_le' hb hy')
                (binary_le' (binary_mod' hsub ha) (const 0))).ite htake (const []))
            exact (htl.comp (hq.comp hp)).prod (cons' hres (hvs.comp (hq.comp hp))))
          (by
            let encD := encProd encE (encProd encNat encUnary)
            have hp : ComputableInPolyTime (fun r : (((List WireTok × ℕ) ×
                (List WCandCmd × List (List ℕ))) × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ) => r.1) encD encE :=
              fst _ _
            have hR : ComputableInPolyTime (fun r : (((List WireTok × ℕ) ×
                (List WCandCmd × List (List ℕ))) × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ) => r.2.1) encD encNat :=
              (fst _ _).comp (snd _ _)
            have hhiSz : ComputableInPolyTime (fun r : (((List WireTok × ℕ) ×
                (List WCandCmd × List (List ℕ))) × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ) => r.2.2)
                encD encUnary := (snd _ _).comp (snd _ _)
            have hp1 := unary_add' (hpos.comp hp) (const 1)
            have hp2 := unary_add' hp1 hhiSz
            have hev0 := wEvalRun_polyTime.comp
              (((htoks.comp (hq.comp hp)).prod hp1).prod (const 0))
            have hbr0 := (cons' (eWCandCmd_cands_polyTime hp2 (binary_sub' (hy.comp hp) hev0)
              (hn.comp hp)) (htl.comp (hq.comp hp))).prod (hvs.comp (hq.comp hp))
            have hcapB := unary_to_binary.comp (hcap.comp (hq.comp hp))
            have hminU := binary_min_unary' (hcap.comp (hq.comp hp)) hR
            have hrng : ComputableInPolyTime (fun r : (((List WireTok × ℕ) ×
                (List WCandCmd × List (List ℕ))) × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ) =>
                List.range (min r.1.1.1.2 r.2.1)) encD (encList encUnary) := by fun_prop
            have hcmds := flatMapPair hrng (by
              have hr' := fst encD encUnary
              have hsB := unary_to_binary.comp (snd encD encUnary)
              have hevs := wEvalRun_polyTime.comp
                (((htoks.comp (hq.comp (hp.comp hr'))).prod (hp2.comp hr')).prod hsB)
              exact cons' (eWCandCmd_cands_polyTime (hp1.comp hr')
                  (binary_sub' (hy.comp (hp.comp hr')) hevs) (hn.comp (hp.comp hr')))
                (cons' (eWCandCmd_mapMulAdd_polyTime (hR.comp hr') hsB)
                  (cons' eWCandCmd_append_polyTime (const []))))
            have hbr1 := (htl.comp (hq.comp hp)).prod (cons' (const []) (hvs.comp (hq.comp hp)))
            have hbr2 := (append' hcmds (htl.comp (hq.comp hp))).prod
              (cons' (const []) (hvs.comp (hq.comp hp)))
            exact ite_decide (binary_le' hR (const 0)) hbr0
              (ite_decide (binary_lt' hcapB hR) hbr1 hbr2))
          (by
            have hp := fst encE (encProd encNat (encProd encNat encUnary))
            have hc := (fst encNat encUnary).comp
              ((snd encNat _).comp (snd encE (encProd encNat (encProd encNat encUnary))))
            have hloSz := (snd encNat encUnary).comp
              ((snd encNat _).comp (snd encE (encProd encNat (encProd encNat encUnary))))
            have hp1 := unary_add' (hpos.comp hp) (const 1)
            have hp2 := unary_add' hp1 hloSz
            exact (cons' (eWCandCmd_cands_polyTime hp1 (hy.comp hp) (hn.comp hp))
              (cons' (eWCandCmd_cands_polyTime hp2 (hy.comp hp) (hn.comp hp))
                (cons' (eWCandCmd_mapAdd_polyTime hc)
                  (cons' eWCandCmd_append_polyTime (htl.comp (hq.comp hp)))))).prod
              (hvs.comp (hq.comp hp)))
          (by
            poly_fields ⟨hp, hfSz⟩ from encProd encE encUnary
            have hp1 := unary_add' (hpos.comp hp) (const 1)
            have hp2 := unary_add' hp1 hfSz
            have hgn := wRangeRun_polyTime.comp
              (((htoks.comp (hq.comp hp)).prod hp2).prod (hn.comp hp))
            exact (cons' (eWCandCmd_cands_polyTime hp1 (hy.comp hp) hgn)
              (cons' (eWCandCmd_flatMap_polyTime hp2 (hn.comp hp))
                (htl.comp (hq.comp hp)))).prod (hvs.comp (hq.comp hp)))
          (by
            poly_fields ⟨hp, hl⟩ from encProd encE encLN
            have hrng : ComputableInPolyTime (fun r : (((List WireTok × ℕ) ×
                (List WCandCmd × List (List ℕ))) × (ℕ × (ℕ × ℕ))) × List ℕ =>
                List.range r.2.length) (encProd encE encLN) (encList encUnary) := by fun_prop
            have hfilt := filterPair hrng (by
              poly_fields ⟨hr', hi⟩ from encProd (encProd encE encLN) encUnary
              have hgetI : ComputableInPolyTime (fun s : ((((List WireTok × ℕ) ×
                  (List WCandCmd × List (List ℕ))) × (ℕ × (ℕ × ℕ))) × List ℕ) × ℕ => s.1.2[s.2]?)
                  (encProd (encProd encE encLN) encUnary) (encOption encNat) := by
                have hl' := hl.comp hr'; fun_prop
              have hval := optionGetDWithInput hgetI (unary_to_binary.comp hi)
              exact binary_beq' hval (hy.comp (hp.comp hr')))
            have hbin := mapPair hfilt (unary_to_binary.comp (snd _ _))
            have htake := listTakeWithInput (append' hbin (cons' (hy.comp hp) (const [])))
              (hcap.comp (hq.comp hp))
            exact (htl.comp (hq.comp hp)).prod (cons' htake (hvs.comp (hq.comp hp))))))
    (by
      let payload := encProd encNat encNat
      have hq := fst encQ payload
      poly_fields ⟨hp, hxs⟩ from encProd (encProd encQ payload) encLN
      have params := (snd' hp).comp (fst _ encNat)
      have hmap := mapPair hxs
        (binary_add' (binary_mul' (snd _ _) (fst' params)) (snd' params))
      exact unaryStackWithInput (htl.comp hq) (hvs.comp hq)
        (listTakeWithInput hmap (hcap.comp (hq.comp hp))))
    (by
      have hq := fst encQ encNat
      poly_fields ⟨hp, hxs⟩ from encProd (encProd encQ encNat) encLN
      have hmap := mapPair hxs (binary_add' (snd _ _) ((snd' hp).comp (fst _ _)))
      exact unaryStackWithInput (htl.comp hq) (hvs.comp hq)
        (listTakeWithInput hmap (hcap.comp (hq.comp hp))))
    (by
      have args := snd encQ (encProd encLN encLN)
      have cap := hcap.comp (fst encQ (encProd encLN encLN))
      exact (binaryStackWithInput htl hvs
        (listTakeWithInput (append' (fst' args) (snd' args)) cap)).comp (fst encQ encUnit))
    (by
      have hq := fst encQ (encProd encUnary encNat)
      have hpos := (fst encUnary encNat).comp (snd encQ (encProd encUnary encNat))
      have hn := (snd encUnary encNat).comp (snd encQ (encProd encUnary encNat))
      have hvh := (head? encLN).comp (hvs.comp hq)
      have hvt := (listTail encLN).comp (hvs.comp hq)
      exact optionElimPair hvh ((htl.comp hq).prod (const [])) (by
        poly_fields ⟨hp, hzs⟩ from encProd (encProd encQ (encProd encUnary encNat)) encLN
        have htake := listTakeWithInput hzs (hcap.comp (hq.comp hp))
        have hcmds := flatMapPair htake
          (cons' (eWCandCmd_cands_polyTime (hpos.comp (hp.comp (fst _ _))) (snd _ _)
            (hn.comp (hp.comp (fst _ _))))
            (cons' eWCandCmd_append_polyTime (const [])))
        exact (append' hcmds (htl.comp (hq.comp hp))).prod (cons' (const []) (hvt.comp hp)))))
  refine hcases.of_enc_eq fun q => ?_
  congr 1
  rcases q with ⟨⟨toks, cap⟩, ⟨cs, vs⟩⟩
  cases cs with
  | nil => rfl
  | cons cmd rest =>
    cases cmd with
    | cands pos y n =>
      simp only [Function.comp_apply, List.head?_cons, Option.elim_some, eWCandCmd_elim,
        eWCandCmd_toSum, Sum.elim_inl, wCandStep]
      cases h : toks[pos]? with
      | none => rfl
      | some tok =>
        cases tok <;>
          simp [eWireTok_elim, eWireTok_toSum, Bool.and_eq_true, decide_eq_true_eq,
            List.getD_eq_getElem?_getD, List.map_id']
    | mapMulAdd _ _ => cases vs <;> rfl
    | mapAdd _ => cases vs <;> rfl
    | append => cases vs with | nil => rfl | cons _ vs1 => cases vs1 <;> rfl
    | flatMap _ _ => cases vs <;> rfl

/-- A capped candidate machine tracks three widths. Only the target width `Y`
contributes to the returned values. The range width `N` can grow faster, and
is needed to bound the internal command encoding. -/
theorem candidateStack_spec {α Par Cmd : Type} {encIn : α ↪ List Bool}
    {encPar : Par ↪ List Bool} {encCmd : Cmd ↪ List Bool}
    {par : α → Par} {steps : α → ℕ} {start : α → Cmd}
    (step : Par → List Cmd × List (List ℕ) → List Cmd × List (List ℕ))
    (hpar : ComputableInPolyTime par encIn encPar)
    (hsteps : ComputableInPolyTime steps encIn encUnary)
    (hstart : ComputableInPolyTime start encIn encCmd)
    (advance : ComputableInPolyTime (fun q : Par × List Cmd × List (List ℕ) => step q.1 q.2)
      (encProd encPar (encProd (encList encCmd) (encList (encList encNat))))
      (encProd (encList encCmd) (encList (encList encNat))))
    (cmd : α → ℕ → ℕ → ℕ → Cmd → Prop)
    {p y n cap L My Mn growth extra : α → ℕ}
    (hp : PolyBounded (fun q => (encIn q).length) p)
    (hy : PolyBounded (fun q => (encIn q).length) y)
    (hn : PolyBounded (fun q => (encIn q).length) n)
    (hcap : PolyBounded (fun q => (encIn q).length) cap)
    (hL : PolyBounded (fun q => (encIn q).length) L)
    (hMy : PolyBounded (fun q => (encIn q).length) My)
    (hMn : PolyBounded (fun q => (encIn q).length) Mn)
    (hg : PolyBounded (fun q => (encIn q).length) growth)
    (he : PolyBounded (fun q => (encIn q).length) extra)
    (init : ∀ q, cmd q (p q) (y q) (n q) (start q))
    (length : ∀ q {P Y N c}, cmd q P Y N c → (encCmd c).length ≤ 2 * P + 2 * Y + N + extra q)
    (preserve : ∀ q {C V P Y N st},
      StackBounds C V (cmd q P Y N)
        (fun xs : List ℕ => xs.length ≤ cap q ∧ ∀ v ∈ xs, v.size ≤ Y) st →
      StackBounds (C + growth q) (V + 1) (cmd q (P + L q) (Y + My q) (N + Mn q))
        (fun xs => xs.length ≤ cap q ∧ ∀ v ∈ xs, v.size ≤ Y + My q) (step (par q) st)) :
    let result := fun q => (((step (par q))^[steps q] ([start q], [])).2).headD []
    ComputableInPolyTime result encIn (encList encNat) ∧
      ∀ q, (result q).length ≤ cap q ∧ ∀ v ∈ result q, v.size ≤ y q + steps q * My q := by
  let encLN := encList encNat
  have hinit := (cons' hstart (const [])).prod (const (encOut := encList encLN) [])
  have hT := hsteps.polyBounded
  have hP := hp.add (hT.mul hL)
  have hY := hy.add (hT.mul hMy)
  have hN := hn.add (hT.mul hMn)
  have hiter := iterateWith_spec (step := step) hpar hsteps hinit advance
    (fun q s st =>
      let Y := y q + s * My q
      StackBounds (1 + s * growth q) s (cmd q (p q + s * L q) Y (n q + s * Mn q))
        (fun xs => xs.length ≤ cap q ∧ ∀ v ∈ xs, v.size ≤ Y) st)
    (fun q => by simp [StackBounds, init])
    (fun q s st _ hok => by
      dsimp only at hok ⊢
      simpa only [Nat.succ_mul, Nat.add_assoc] using preserve q hok)
    (polyBounded_encStacks (.add (.const 1) (hT.mul hg)) hT
      (.add (.add (.add (.mul (.const 2) hP) (.mul (.const 2) hY)) hN) he)
      (hcap.mul (.add (.mul (.const 2) hY) (.const 1))))
    (fun q s st hs hok => by
      dsimp only at hok ⊢
      have hpos := Nat.add_le_add_left (Nat.mul_le_mul_right (L q) hs) (p q)
      have hval := Nat.add_le_add_left (Nat.mul_le_mul_right (My q) hs) (y q)
      have hlast := Nat.add_le_add_left (Nat.mul_le_mul_right (Mn q) hs) (n q)
      have hC := hok.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) 1)
      refine length_encStacks_le encCmd encLN st hC (hok.2.1.trans hs) ?_ ?_
      · exact fun c hc => (length q (hok.2.2.1 c hc)).trans (by omega)
      · intro xs hxs
        obtain ⟨hlen, hmem⟩ := hok.2.2.2 xs hxs
        have hl := length_encList_le_of_forall encNat xs (y q + steps q * My q)
          (fun v hv => by rw [length_encNat_eq_size]; exact (hmem v hv).trans hval)
        exact hl.trans (Nat.mul_le_mul_right _ hlen))
  refine ⟨(headD (encA := encLN) (encL := encList encLN) []).comp (snd' hiter.1), ?_⟩
  intro q
  dsimp only
  cases h : ((step (par q))^[steps q] ([start q], [])).2 with
  | nil => simp
  | cons xs vs => exact (hiter.2 q).2.2.2 xs (by simp [h])

private theorem wCandRun_spec :
    ComputableInPolyTime
      (fun q : ((List WireTok × ℕ) × ℕ) × (ℕ × ℕ) =>
        wCandRun q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encProd (encProd (encProd (encList eWireTok) encUnary) encUnary) (encProd encNat encNat))
      (encList encNat) ∧
      ∀ toks pos cap y n,
        let L := (encList eWireTok toks).length + 6
        let xs := wCandRun toks pos cap y n
        xs.length ≤ cap ∧ ∀ v ∈ xs,
          v.size ≤ y.size + 4 * toks.length * (cap + 1) * (L + cap + 4) := by
  let encQ := encProd (encProd (encProd (encList eWireTok) encUnary) encUnary)
    (encProd encNat encNat)
  poly_fields ⟨⟨⟨htoks, hpos⟩, hcap⟩, hy, hn⟩ from encQ
  have hlen := (length_list eWireTok).comp htoks
  have hsteps := unary_mul.comp
    ((unary_mul.comp ((const 4).prod hlen)).prod (unary_add' hcap (const 1)))
  have hL := htoks.polyBounded_length.add (.const 6)
  have hK := hcap.polyBounded
  have hMy := (hL.add hK).add (.const 4)
  have hMn := ((((PolyBounded.const 3).mul hL).mul hL).add hK).add (.const 4)
  have hspec := candidateStack_spec (fun p : List WireTok × ℕ => wCandStep p.1 p.2)
    (htoks.prod hcap) hsteps (eWCandCmd_cands_polyTime hpos hy hn) wCandStep_polyTime
    (fun q => wCandCmdBound ((encList eWireTok q.1.1.1).length + 6) q.1.2)
    hpos.polyBounded (polyBounded_natSize hy) (polyBounded_natSize hn) hK hL hMy hMn
    (((PolyBounded.const 3).mul hK).add (.const 3))
    ((((PolyBounded.const 2).mul hL).add hK).add (.const 8))
    (fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)
    (fun _ => length_eWCandCmd_le) (fun q => wCandBound.step q.1.1.1 q.1.2)
  exact ⟨hspec.1, fun toks pos cap y n => hspec.2 (((toks, pos), cap), y, n)⟩

theorem wCandRun_polyTime :
    ComputableInPolyTime
      (fun q : ((List WireTok × ℕ) × ℕ) × (ℕ × ℕ) =>
        wCandRun q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encProd (encProd (encProd (encList eWireTok) encUnary) encUnary) (encProd encNat encNat))
      (encList encNat) :=
  wCandRun_spec.1

theorem wireFanout_pos (f : WireExpr) : 1 ≤ f.fanout := by
  induction f with
  | affine _ _ => simp [WireExpr.fanout]
  | table _ => simp [WireExpr.fanout]
  | digits R hi lo ihHi ihLo =>
    simp only [WireExpr.fanout]
    split_ifs with hR
    · exact ihLo
    · exact Nat.mul_pos (Nat.pos_of_ne_zero hR) ihHi
  | cond _ _ lo hi ihLo ihHi => simp only [WireExpr.fanout]; omega
  | comp f g ihF ihG => exact Nat.mul_pos ihF ihG

private theorem wCandStep_run_list (toks : List WireTok) (cap : ℕ)
    {α : Type*} (xs : List α) (mkCmd : α → List WCandCmd) (val : α → List ℕ)
    (cost : ℕ)
    (hstep : ∀ a ∈ xs, ∀ (cs : List WCandCmd) (acc : List ℕ) (vs : List (List ℕ)),
      (acc ++ val a).length ≤ cap →
      ∃ s ≤ cost, (wCandStep toks cap)^[s] (mkCmd a ++ cs, acc :: vs) =
        (cs, (acc ++ val a) :: vs)) :
    ∀ (cs : List WCandCmd) (acc : List ℕ) (vs : List (List ℕ)),
      (acc ++ xs.flatMap val).length ≤ cap →
      ∃ s ≤ xs.length * cost,
        (wCandStep toks cap)^[s] (xs.flatMap mkCmd ++ cs, acc :: vs) =
          (cs, (acc ++ xs.flatMap val) :: vs) := by
  induction xs with
  | nil => intro cs acc vs _; exact ⟨0, by simp, by simp⟩
  | cons a tl ih =>
    intro cs acc vs hcap
    rw [List.flatMap_cons, List.append_assoc]
    have h1cap : (acc ++ val a).length ≤ cap := by
      simp only [List.length_append, List.flatMap_cons] at hcap ⊢; omega
    obtain ⟨s1, hs1, hr1⟩ := hstep a List.mem_cons_self (tl.flatMap mkCmd ++ cs) acc vs h1cap
    have h2cap : ((acc ++ val a) ++ tl.flatMap val).length ≤ cap := by
      simpa only [List.append_assoc, List.flatMap_cons] using hcap
    obtain ⟨s2, hs2, hr2⟩ := ih (fun b hb => hstep b (List.mem_cons_of_mem a hb)) cs (acc ++ val a)
      vs h2cap
    refine ⟨s2 + s1, by rw [List.length_cons, Nat.succ_mul]; omega, ?_⟩
    rw [Function.iterate_add_apply, hr1, hr2, List.flatMap_cons, List.append_assoc]

private theorem wCandStep_run (toks : List WireTok) (pos cap : ℕ) (f : WireExpr)
    (hsub : ∀ k < (wireToFlat f).length, toks[pos + k]? = (wireToFlat f)[k]?)
    (hlen : (wireToFlat f).length ≤ toks.length)
    (hnd : f.Nondeg) (hcap : f.fanout ≤ cap) (y n : ℕ)
    (cs : List WCandCmd) (vs : List (List ℕ)) :
    ∃ steps ≤ 4 * (wireToFlat f).length * f.fanout,
      (wCandStep toks cap)^[steps] (.cands pos y n :: cs, vs) = (cs, f.cands y n :: vs) := by
  induction f generalizing pos y n cs vs with
  | affine a b =>
    have ha : a ≠ 0 := by simp [WireExpr.Nondeg] at hnd; omega
    have h0 := sub_head hsub
    refine ⟨1, by simp [wireToFlat, WireExpr.fanout], ?_⟩
    simp only [Function.iterate_one, wCandStep, h0, ite_eq_right ha, WireExpr.cands]
    split_ifs
    · have h1 : 1 ≤ cap := by simpa [WireExpr.fanout] using hcap
      simp [List.take_of_length_le (show [(y - b) / a].length ≤ cap by simp; omega)]
    · rfl
  | table l =>
    have h0 := sub_head hsub
    refine ⟨1, by simp only [wireToFlat, List.length_singleton, WireExpr.fanout]; omega, ?_⟩
    simp only [Function.iterate_one, wCandStep, h0, WireExpr.cands]
    congr 2
    have hlenC : ((List.range l.length).filter (fun i => l.getD i i == y) ++ [y]).length ≤ cap := by
      simp only [List.length_append, List.length_singleton]
      have hf : ((List.range l.length).filter (fun i => l.getD i i == y)).length ≤ l.length :=
        (List.length_filter_le _ _).trans (by simp)
      simp only [WireExpr.fanout] at hcap; omega
    rw [List.take_of_length_le hlenC]
    congr 1
  | digits R hi lo ihHi ihLo =>
    have h0 := sub_head hsub
    simp only [wireToFlat, List.length_cons, List.length_append] at hlen
    have hhiLen : (wireToFlat hi).length ≤ toks.length := by omega
    have hloLen : (wireToFlat lo).length ≤ toks.length := by omega
    by_cases hR : R = 0
    · subst hR
      have hloNd : lo.Nondeg := hnd.1 rfl
      have hloCap : lo.fanout ≤ cap := by simpa [WireExpr.fanout] using hcap
      have hev0 := wEvalRun_eq toks (pos + 1) hi (sub_left hsub) hhiLen 0
      obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1 + (wireToFlat hi).length) (sub_right hsub) hloLen
        hloNd hloCap (y - hi.eval 0) n cs vs
      refine ⟨s1 + 1, ?_, ?_⟩
      · have := wireFanout_pos lo
        simp only [wireToFlat, List.length_cons, List.length_append, WireExpr.fanout, ↓reduceIte]
        nlinarith
      · rw [Function.iterate_add_apply, Function.iterate_one]
        simp only [wCandStep, h0, ↓reduceIte, hev0, WireExpr.cands]
        exact hr1
    · have hhiNd : hi.Nondeg := hnd.2 hR
      have hhiFan : 1 ≤ hi.fanout := wireFanout_pos hi
      have hRpos : 1 ≤ R := Nat.pos_of_ne_zero hR
      have hfanEq : (WireExpr.digits R hi lo).fanout = R * hi.fanout := by
        simp [WireExpr.fanout, hR]
      rw [hfanEq] at hcap
      have hRle : R ≤ cap := le_trans (Nat.le_mul_of_pos_right R hhiFan) hcap
      have hhiCap : hi.fanout ≤ cap := le_trans (Nat.le_mul_of_pos_left _ hRpos) hcap
      have hmin : min cap R = R := Nat.min_eq_right hRle
      have hitem : ∀ s ∈ List.range R,
          ∀ (cs' : List WCandCmd) (acc : List ℕ) (vs' : List (List ℕ)),
          (acc ++ (hi.cands (y - lo.eval s) n).map (· * R + s)).length ≤ cap →
          ∃ st ≤ 4 * (wireToFlat hi).length * hi.fanout + 2,
            (wCandStep toks cap)^[st]
              ([.cands (pos + 1) (y - wEvalRun toks (pos + 1 + (wireToFlat hi).length) s) n,
                .mapMulAdd R s, .append] ++ cs', acc :: vs') =
              (cs', (acc ++ (hi.cands (y - lo.eval s) n).map (· * R + s)) :: vs') := by
        intro s _ cs' acc vs' hacc
        have hevs := wEvalRun_eq toks (pos + 1 + (wireToFlat hi).length) lo (sub_right hsub)
          hloLen s
        obtain ⟨s1, hs1, hr1⟩ := ihHi (pos + 1) (sub_left hsub) hhiLen hhiNd hhiCap
          (y - lo.eval s) n (.mapMulAdd R s :: .append :: cs') (acc :: vs')
        refine ⟨1 + (1 + s1), by omega, ?_⟩
        simp only [Function.iterate_add_apply, List.cons_append, List.nil_append, hevs]
        rw [hr1]
        have hlen1 : ((hi.cands (y - lo.eval s) n).map (· * R + s)).length ≤ cap := by
          simp only [List.length_append] at hacc; omega
        simp only [Function.iterate_one, wCandStep, List.take_of_length_le hlen1,
          List.take_of_length_le hacc]
      have htotCap : ([] ++ (List.range R).flatMap fun s =>
          (hi.cands (y - lo.eval s) n).map (· * R + s)).length ≤ cap := by
        simp only [List.nil_append]
        have := (WireExpr.digits R hi lo).length_cands_le hnd y n
        simpa [WireExpr.cands, WireExpr.fanout, hR] using this.trans (by rw [hfanEq]; exact hcap)
      obtain ⟨sL, hsL, hrL⟩ := wCandStep_run_list toks cap (List.range R)
        (fun s => [.cands (pos + 1) (y - wEvalRun toks (pos + 1 + (wireToFlat hi).length) s) n,
          .mapMulAdd R s, .append])
        (fun s => (hi.cands (y - lo.eval s) n).map (· * R + s))
        (4 * (wireToFlat hi).length * hi.fanout + 2) hitem cs [] vs htotCap
      refine ⟨sL + 1, ?_, ?_⟩
      · rw [List.length_range] at hsL
        have hloPos := wireToFlat_pos lo
        simp only [wireToFlat, List.length_cons, List.length_append, hfanEq]
        nlinarith
      · rw [Function.iterate_add_apply, Function.iterate_one]
        simp only [wCandStep, h0, ite_eq_right hR, ite_eq_right (show ¬ cap < R by omega), hmin]
        rw [hrL]
        simp [WireExpr.cands, hR]
  | cond R c lo hi ihLo ihHi =>
    have h0 := sub_head hsub
    simp only [wireToFlat, List.length_cons, List.length_append] at hlen
    have hloCap : lo.fanout ≤ cap := by simp only [WireExpr.fanout] at hcap; omega
    have hhiCap : hi.fanout ≤ cap := by simp only [WireExpr.fanout] at hcap; omega
    obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) (sub_left hsub) (by omega) hnd.1 hloCap y n
      (.cands (pos + 1 + (wireToFlat lo).length) y n :: .mapAdd c :: .append :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (wireToFlat lo).length) (sub_right hsub) (by omega)
      hnd.2 hhiCap y n (.mapAdd c :: .append :: cs) (lo.cands y n :: vs)
    have hlenHi : ((hi.cands y n).map (· + c)).length ≤ cap := by
      rw [List.length_map]; exact (hi.length_cands_le hnd.2 y n).trans hhiCap
    have hlenBoth : (lo.cands y n ++ (hi.cands y n).map (· + c)).length ≤ cap := by
      have := (WireExpr.cond R c lo hi).length_cands_le hnd y n
      simpa [WireExpr.cands] using this.trans hcap
    refine ⟨1 + (1 + (s2 + (s1 + 1))), ?_, ?_⟩
    · have h1 := wireFanout_pos lo
      have h2 := wireFanout_pos hi
      have h3 := wireToFlat_pos lo
      have h4 := wireToFlat_pos hi
      simp only [wireToFlat, List.length_cons, List.length_append, WireExpr.fanout]
      nlinarith
    · simp only [Function.iterate_add_apply, Function.iterate_one, wCandStep, h0]
      rw [hr1, hr2]
      simp only [List.take_of_length_le hlenHi, List.take_of_length_le hlenBoth, WireExpr.cands]
  | comp f g ihF ihG =>
    have h0 := sub_head hsub
    simp only [wireToFlat, List.length_cons, List.length_append] at hlen
    have hgLen : (wireToFlat g).length ≤ toks.length := by omega
    have hfFan := wireFanout_pos f
    have hgFan := wireFanout_pos g
    have hfCap : f.fanout ≤ cap :=
      le_trans (Nat.le_mul_of_pos_right f.fanout hgFan) (by simpa [WireExpr.fanout] using hcap)
    have hgCap : g.fanout ≤ cap :=
      le_trans (Nat.le_mul_of_pos_left g.fanout hfFan) (by simpa [WireExpr.fanout] using hcap)
    have hgn := wRangeRun_eq toks (pos + 1 + (wireToFlat f).length) g (sub_right hsub) hgLen n
    obtain ⟨s1, hs1, hr1⟩ := ihF (pos + 1) (sub_left hsub) (by omega) hnd.1 hfCap y (g.rangeBound n)
      (.flatMap (pos + 1 + (wireToFlat f).length) n :: cs) vs
    set zs := f.cands y (g.rangeBound n)
    have hzsLen : zs.length ≤ f.fanout := f.length_cands_le hnd.1 y (g.rangeBound n)
    have hzsCap : zs.length ≤ cap := hzsLen.trans hfCap
    have hitem : ∀ z ∈ zs, ∀ (cs' : List WCandCmd) (acc : List ℕ) (vs' : List (List ℕ)),
        (acc ++ g.cands z n).length ≤ cap →
        ∃ st ≤ 4 * (wireToFlat g).length * g.fanout + 1,
          (wCandStep toks cap)^[st]
            ([.cands (pos + 1 + (wireToFlat f).length) z n, .append] ++ cs', acc :: vs') =
            (cs', (acc ++ g.cands z n) :: vs') := by
      intro z _ cs' acc vs' hacc
      obtain ⟨sg, hsg, hrg⟩ := ihG (pos + 1 + (wireToFlat f).length) (sub_right hsub) hgLen
        hnd.2 hgCap z n (.append :: cs') (acc :: vs')
      refine ⟨1 + sg, by omega, ?_⟩
      rw [Function.iterate_add_apply]
      simp only [List.cons_append, List.nil_append]
      rw [hrg]
      simp only [Function.iterate_one, wCandStep, List.take_of_length_le hacc]
    have htotCap : ([] ++ zs.flatMap fun z => g.cands z n).length ≤ cap := by
      simp only [List.nil_append]
      have := (WireExpr.comp f g).length_cands_le hnd y n
      simpa [WireExpr.cands, zs] using this.trans hcap
    obtain ⟨s2, hs2, hr2⟩ := wCandStep_run_list toks cap zs
      (fun z => [.cands (pos + 1 + (wireToFlat f).length) z n, .append])
      (fun z => g.cands z n) (4 * (wireToFlat g).length * g.fanout + 1) hitem cs [] vs htotCap
    refine ⟨s2 + (1 + (s1 + 1)), ?_, ?_⟩
    · have hfPos := wireToFlat_pos f
      have hgPos := wireToFlat_pos g
      have hs2' : s2 ≤ f.fanout * (4 * (wireToFlat g).length * g.fanout + 1) :=
        hs2.trans (Nat.mul_le_mul_right _ hzsLen)
      have hmul1 : 4 * (wireToFlat f).length * f.fanout ≤
          4 * (wireToFlat f).length * (f.fanout * g.fanout) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hgFan)
      have hfg : f.fanout ≤ f.fanout * g.fanout := Nat.le_mul_of_pos_right _ hgFan
      simp only [wireToFlat, List.length_cons, List.length_append, WireExpr.fanout]
      nlinarith
    · simp only [Function.iterate_add_apply, Function.iterate_one, wCandStep, h0, hgn]
      rw [hr1]
      simp only [List.take_of_length_le hzsCap]
      rw [hr2]
      simp [WireExpr.cands, zs]

theorem wCandRun_eq (toks : List WireTok) (pos cap : ℕ) (f : WireExpr)
    (hsub : ∀ k < (wireToFlat f).length, toks[pos + k]? = (wireToFlat f)[k]?)
    (hlen : (wireToFlat f).length ≤ toks.length)
    (hnd : f.Nondeg) (hcap : f.fanout ≤ cap) (y n : ℕ) :
    wCandRun toks pos cap y n = f.cands y n := by
  obtain ⟨steps, hsteps, hrun⟩ := wCandStep_run toks pos cap f hsub hlen hnd hcap y n [] []
  have hle : steps ≤ 4 * toks.length * (cap + 1) :=
    hsteps.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hlen) (by omega))
  have hfin := iterate_add_of_fixed (wCandStep toks cap) hrun rfl hle
  simp [wCandRun, hfin]

theorem wireCandsBounded_eq {f : WireExpr} (hnd : f.Nondeg) {cap : ℕ} (hcap : f.fanout ≤ cap)
    (y n : ℕ) : wireCandsBounded f cap y n = f.cands y n :=
  wCandRun_eq (wireToFlat f) 0 cap f (fun k _ => by simp) le_rfl hnd hcap y n

theorem wirePreimagesBounded_eq {f : WireExpr} (hnd : f.Nondeg) {cap : ℕ} (hcap : f.fanout ≤ cap)
    (y n : ℕ) : wirePreimagesBounded f cap y n = f.preimages y n := by
  simp only [wirePreimagesBounded, WireExpr.preimages, wireCandsBounded_eq hnd hcap]

theorem wireCandsBounded_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → WireExpr} {cap y n : γ → ℕ}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hy : ComputableInPolyTime y encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => wireCandsBounded (f x) (cap x) (y x) (n x))
      encIn (encList encNat) :=
  wCandRun_polyTime.comp ((((wireToFlat_polyTime hf).prod (const 0)).prod hcap).prod (hy.prod hn))

theorem wirePreimagesBounded_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → WireExpr} {cap y n : γ → ℕ}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hy : ComputableInPolyTime y encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => wirePreimagesBounded (f x) (cap x) (y x) (n x))
      encIn (encList encNat) := by
  unfold wirePreimagesBounded
  refine listDedup_polyTime (filterWithInput (wireCandsBounded_polyTime hf hcap hy hn) ?_)
  poly_fields ⟨h1, hj⟩ from encProd encIn encNat
  have hlt := binary_lt' hj (hn.comp h1)
  have heq := binary_beq' (wireExpr_eval_polyTime (hf.comp h1) hj) (hy.comp h1)
  have hand := bool_and' hlt heq
  refine hand.of_enc_eq fun p => ?_
  congr 1

theorem wireEval_size_le (f : WireExpr) (j : ℕ) :
    (f.eval j).size ≤ j.size + 3 * (eWireExpr f).length * ((eWireExpr f).length + 4) := by
  rw [← wEvalRun_eq (wireToFlat f) 0 f (fun k _ => by simp) le_rfl j]
  have h := StackBounds.headD_size_le wEvalCmdOk (wEvalStep (wireToFlat f)) 2 _ _
    (show wEvalCmdOk 0 j.size (.eval 0 j) from ⟨le_rfl, le_rfl⟩)
    (wEvalStep_ok (wireToFlat f)) (3 * (wireToFlat f).length)
  have hlen := list_length_le_encList eWireTok (wireToFlat f)
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hlen)) _)

theorem wireRangeBound_size_le (f : WireExpr) (n : ℕ) :
    (f.rangeBound n).size ≤ n.size + 3 * (eWireExpr f).length * ((eWireExpr f).length + 6) := by
  have heq : f.rangeBound n = wRangeRun (wireToFlat f) 0 n :=
    (wRangeRun_eq (wireToFlat f) 0 f (fun k _ => by simp) le_rfl n).symm
  rw [heq]
  have h := wRangeRun_size_le (wireToFlat f) 0 n
  have hlen := list_length_le_encList eWireTok (wireToFlat f)
  have hmul : 3 * (wireToFlat f).length * ((encList eWireTok (wireToFlat f)).length + 6) ≤
      3 * (eWireExpr f).length * ((eWireExpr f).length + 6) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hlen)
  exact h.trans (Nat.add_le_add_left hmul _)

theorem wireInputImage_size_le (f : WireExpr) (m lo hi : ℕ) :
    (f.inputImage m lo hi).1.size ≤ max m.size lo.size + (eWireExpr f).length ∧
    (f.inputImage m lo hi).2 ≤ m := by
  induction f generalizing m with
  | affine a b =>
    simp only [WireExpr.inputImage]
    split_ifs
    · exact ⟨by simp, Nat.zero_le _⟩
    · exact ⟨by simp, le_rfl⟩
    · exact ⟨by simp, Nat.zero_le _⟩
    · exact ⟨by simp, Nat.zero_le _⟩
    · refine ⟨?_, min_le_left _ _⟩
      have h1 : ((lo - b) / a).size ≤ lo.size :=
        Nat.size_le_size (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))
      exact h1.trans (le_trans (le_max_right _ _) (Nat.le_add_right _ _))
  | digits R hiE loE _ _ =>
    cases hiE with
    | affine a b =>
      simp only [WireExpr.inputImage]
      split_ifs
      · exact ⟨by simp, Nat.zero_le _⟩
      · exact ⟨by simp, le_rfl⟩
      · exact ⟨by simp, Nat.zero_le _⟩
      · refine ⟨?_, min_le_left _ _⟩
        have hq : ((lo - (b + loE.rangeBound R)) / a).size ≤ lo.size :=
          Nat.size_le_size (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))
        have hmul := size_mul_le ((lo - (b + loE.rangeBound R)) / a) R
        have htb := wireTokBits_mem_le (toks := wireToFlat (WireExpr.digits R (.affine a b) loE))
          (t := .digits R (wireToFlat (.affine a b)).length) (by simp [wireToFlat])
        simp only [wireTokBits] at htb
        change ((lo - (b + loE.rangeBound R)) / a * R).size ≤
            max m.size lo.size + (encList eWireTok _).length
        omega
    | digits _ _ _ | cond _ _ _ _ | comp _ _ | table _ =>
      simp only [WireExpr.inputImage]
      split_ifs <;> exact ⟨by simp, by omega⟩
  | cond R c loE hiE ihLo ihHi =>
    cases R with
    | zero =>
      simp only [WireExpr.inputImage]
      obtain ⟨hlo1, hlo2⟩ := ihLo (min c m)
      obtain ⟨hhi1, hhi2⟩ := ihHi (m - c)
      have hlen1 : (eWireExpr loE).length ≤ (eWireExpr (WireExpr.cond 0 c loE hiE)).length := by
        change (encList eWireTok _).length ≤ (encList eWireTok _).length
        simp only [wireToFlat, length_encList_cons_le, length_encList_append]; omega
      have hms : (min c m).size ≤ m.size := Nat.size_le_size (min_le_right c m)
      have hlo1' : (loE.inputImage (min c m) lo hi).1.size ≤
          max m.size lo.size + (eWireExpr (WireExpr.cond 0 c loE hiE)).length := by omega
      have hlo2' : (loE.inputImage (min c m) lo hi).2 ≤ m := hlo2.trans (min_le_right c m)
      have hsh : (shiftInterval c (hiE.inputImage (m - c) lo hi)).1.size ≤ m.size ∧
          (shiftInterval c (hiE.inputImage (m - c) lo hi)).2 ≤ m := by
        unfold shiftInterval
        split_ifs with hle
        · exact ⟨by simp, Nat.zero_le _⟩
        · have hlt : (hiE.inputImage (m - c) lo hi).1 < (hiE.inputImage (m - c) lo hi).2 :=
            Nat.lt_of_not_le hle
          have hcm : c + (hiE.inputImage (m - c) lo hi).2 ≤ m := by omega
          exact ⟨Nat.size_le_size (by omega), hcm⟩
      unfold intervalUnion
      split_ifs
      · exact ⟨hsh.1.trans (le_trans (le_max_left _ _) (Nat.le_add_right _ _)), hsh.2⟩
      · exact ⟨hlo1', hlo2'⟩
      · refine ⟨?_, max_le hlo2' hsh.2⟩
        dsimp only
        rcases min_cases (loE.inputImage (min c m) lo hi).1
          (shiftInterval c (hiE.inputImage (m - c) lo hi)).1 with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
          rw [hm] <;> omega
    | succ R =>
      simp only [WireExpr.inputImage]
      split_ifs <;> exact ⟨by simp, by omega⟩
  | comp _ _ _ _ | table _ =>
    simp only [WireExpr.inputImage]
    split_ifs <;> exact ⟨by simp, by omega⟩

theorem wireCandsBounded_ok (f : WireExpr) (cap y n : ℕ) :
    let L := (eWireExpr f).length + 6
    let My := L + cap + 4
    (wireCandsBounded f cap y n).length ≤ cap ∧
    ∀ v ∈ wireCandsBounded f cap y n,
      v.size ≤ y.size + 4 * (eWireExpr f).length * (cap + 1) * My := by
  obtain ⟨hcap, hmem⟩ := wCandRun_spec.2 (wireToFlat f) 0 cap y n
  have hlen := list_length_le_encList eWireTok (wireToFlat f)
  have hsteps := Nat.mul_le_mul_right (cap + 1) (Nat.mul_le_mul_left 4 hlen)
  exact ⟨hcap, fun v hv => (hmem v hv).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hsteps) _)⟩

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime
