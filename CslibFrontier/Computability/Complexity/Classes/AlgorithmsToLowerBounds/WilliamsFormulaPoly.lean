/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Poly
public import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.WilliamsNCAndPPoly
public import CslibFrontier.Computability.Complexity.Problems.FormulaValue
import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Unfolding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Williams Exact-SAT and IKW Subexponential-CAPP Bridges for `FormulaPoly`

This module reduces `NC¹`-`CircuitSAT` and `NC¹`-`CAPP` (`WilliamsNCAndPPoly`)
to polynomial-size De Morgan formula `SAT` and `CAPP` on the canonical prefix-token encoding
`Cslib.Circuits.Boolean.encDeMorganFormula` (defined in `Complexity.Problems.FormulaValue`):

* Polynomial-time bounded depth-`O(log n)` circuit-to-formula unfolding reduces
  `HasSuperpolySavingsNCSAT 1` to `HasSuperpolySavingsFormulaSAT`
  (`hasSuperpolySavingsNCSAT_one_of_fast_FormulaSAT`) and `HasForallSubexpNCCAPP 1` to
  `HasForallSubexpFormulaCAPP` (`hasForallSubexpNCCAPP_one_of_forall_subexp_FormulaCAPP`).
* Combining these reductions with `FormulaPoly_eq_NC_one` yields PCP-free `E^NP ⊄ FormulaPoly`
  and `NEXP ⊄ FormulaPoly` from fast deterministic `Formula-SAT`, and `NEXP ⊄ FormulaPoly` from
  subexponential white-box `Formula-CAPP` ([Williams2010], [Williams2014],
  [ImpagliazzoKabanetsWigderson2002]).

## Main definitions

* `Cslib.Circuits.Boolean.HasSuperpolySavingsFormulaSAT`,
  `Cslib.Circuits.Boolean.HasForallSubexpFormulaCAPP`: transparent `ComputableInOWithOutput`
  algorithmic
  predicates for superpolynomial-savings deterministic `Formula-SAT` and subexponential white-box
  `Formula-CAPP` on polynomial-size De Morgan formulas.

## Main results

* `Cslib.Circuits.Boolean.hasSuperpolySavingsNCSAT_one_of_fast_FormulaSAT`,
  `Cslib.Circuits.Boolean.hasForallSubexpNCCAPP_one_of_forall_subexp_FormulaCAPP`: polynomial-time
  bounded unfolding reductions from `Formula-SAT`/`Formula-CAPP` to `NC¹`-`CircuitSAT`/`CAPP`.
* `Cslib.Circuits.Boolean.exists_mem_ENP_notMem_FormulaPoly_of_fast_FormulaSAT`,
  `Cslib.Circuits.Boolean.exists_mem_NEXP_notMem_FormulaPoly_of_fast_FormulaSAT`,
  `Cslib.Circuits.Boolean.exists_mem_NEXP_notMem_FormulaPoly_of_forall_subexp_FormulaCAPP`:
  Williams and Impagliazzo–Kabanets–Wigderson lower-bound bridges against `FormulaPoly`.

## References

* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In Search of an Easy Witness: Exponential Time vs.
  Probabilistic Polynomial Time*][ImpagliazzoKabanetsWigderson2002]
* [R. Williams, *Improving Exhaustive Search Implies Superpolynomial Lower Bounds*][Williams2010]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Complexity Cslib.Complexity.AlgorithmsToLowerBounds _root_.Turing
open _root_.Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Formula Filter

attribute [local irreducible] ComputableInOWithOutput

/-- **Transparent `ComputableInOWithOutput` predicate for superpolynomial-savings deterministic
`Formula-SAT`** on polynomial-size De Morgan formulas (`Formula Boolean.signature`, encoded via
`encDeMorganFormula`): for every polynomial size envelope `c_size * (n + 1) ^ c_size`, there is a
single deterministic multi-tape Turing machine deciding satisfiability in time
`O(2 ^ n / (n + 1) ^ d)` for every `d : ℕ`. -/
@[expose] def HasSuperpolySavingsFormulaSAT : Prop :=
  ∀ c_size : ℕ, ∃ (decideSat : (Σ n, Formula signature n) → Bool)
    (T S : (Σ n, Formula signature n) → ℕ),
    ComputableInOWithOutput decideSat encDeMorganFormula encBool T S ∧
    (∀ x : Σ n, Formula signature n,
      x.2.size ≤ c_size * (x.1 + 1) ^ c_size →
      (decideSat x = true ↔ ∃ a : BitString x.1, x.2.eval interpretation a = true)) ∧
    ∀ d : ℕ, ∃ M : ℕ, ∀ x : Σ n, Formula signature n,
      M ≤ x.1 → x.2.size ≤ c_size * (x.1 + 1) ^ c_size →
      T x ≤ 2 ^ x.1 / (x.1 + 1) ^ d

/-- **Transparent `ComputableInOWithOutput` predicate for subexponential white-box `Formula-CAPP`**
on
polynomial-size De Morgan formulas (`±1/6` additive approximation in
`2 ^ Nat.nthRoot r n * poly(|enc|)` time for every `r ≥ 1`). -/
@[expose] def HasForallSubexpFormulaCAPP : Prop :=
  ∀ c_size r : ℕ, 1 ≤ r → ∃ (approx : (Σ n, Formula signature n) → ℚ)
    (T S : (Σ n, Formula signature n) → ℕ) (p : ℕ → ℕ),
    PolynomiallyBounded p ∧
    ComputableInOWithOutput approx encDeMorganFormula encRat T S ∧
    ∀ x : Σ n, Formula signature n,
      x.2.size ≤ c_size * (x.1 + 1) ^ c_size →
      |(approx x : ℝ) -
          ((Finset.univ.filter fun a => x.2.eval interpretation a = true).card : ℝ) /
            (2 ^ x.1 : ℝ)| ≤ 1 / 6 ∧
      T x ≤ 2 ^ Nat.nthRoot r x.1 * p ((encDeMorganFormula x).length)

/-! ### Bounded depth-`O(log n)` unfolding -/

private def wireFormulaBounded {n g : ℕ} (p : Program signature n g) :
    ℕ → Wire n g → Formula signature n
  | 0, .input i => .input i
  | 0, .gate _ => .const false
  | _ + 1, .input i => .input i
  | d + 1, .gate k =>
      .gate (p.lines k).op fun a => wireFormulaBounded p d ((p.lines k).wires a)

private theorem wireFormulaBounded_eq_wireFormula {n g : ℕ} (p : Program signature n g) :
    ∀ (d : ℕ) (w : Wire n g), p.wireDepths w ≤ d → wireFormulaBounded p d w = p.wireFormula w
  | 0, .input _, _ => rfl
  | 0, .gate k, h => by have := Program.depths_pos p k; change p.depths k ≤ 0 at h; omega
  | _ + 1, .input _, _ => rfl
  | d + 1, .gate k, h => by
    rw [wireFormulaBounded, Program.wireFormula_gate, Program.gateFormula_eq_gate]
    congr 1 with a : 1
    exact wireFormulaBounded_eq_wireFormula p d _
      (by change p.depths k ≤ d + 1 at h; have := Program.wireDepths_lines_lt p k a; omega)

private theorem size_wireFormulaBounded_lt {n g : ℕ} (p : Program signature n g) :
    ∀ (d : ℕ) (w : Wire n g), (wireFormulaBounded p d w).size < 2 ^ (d + 1)
  | 0, .input _ => by simp [wireFormulaBounded]
  | 0, .gate _ => by simp [wireFormulaBounded]
  | d + 1, .input _ => by simp [wireFormulaBounded]
  | d + 1, .gate k => by
    rw [wireFormulaBounded, Formula.size_gate]
    have hsum : ∑ a : Fin (signature.Arity (p.lines k).op),
        (wireFormulaBounded p d ((p.lines k).wires a)).size ≤ 2 * (2 ^ (d + 1) - 1) := by
      have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
        Nat.le_sub_one_of_lt (size_wireFormulaBounded_lt p d ((p.lines k).wires a))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
      exact h1.trans (Nat.mul_le_mul_right _ (Boolean.arity_le_two _))
    have : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
    rw [pow_succ]
    omega

private def expandTok (n : ℕ) (gates : List (Op × List ℕ)) : ℕ ⊕ Op → List (ℕ ⊕ Op)
  | Sum.inr op => [Sum.inr op]
  | Sum.inl w =>
      if w < n then [Sum.inl w]
      else
        let g := gates.getD (w - n) (.const false, [])
        Sum.inr g.1 :: g.2.map Sum.inl

private def expandToks (n : ℕ) (gates : List (Op × List ℕ)) (toks : List (ℕ ⊕ Op)) :
    List (ℕ ⊕ Op) :=
  toks.flatMap (expandTok n gates)

private def finishToks (n : ℕ) (toks : List (ℕ ⊕ Op)) : List (ℕ ⊕ Op) :=
  toks.map fun tok =>
    match tok with
    | Sum.inl w => if w < n then Sum.inl w else Sum.inr (.const false)
    | Sum.inr op => Sum.inr op

private theorem iterate_expandToks_append (n : ℕ) (gates : List (Op × List ℕ)) :
    ∀ (d : ℕ) (l₁ l₂ : List (ℕ ⊕ Op)),
      (expandToks n gates)^[d] (l₁ ++ l₂) =
        (expandToks n gates)^[d] l₁ ++ (expandToks n gates)^[d] l₂
  | 0, _, _ => rfl
  | d + 1, l₁, l₂ => by
    simp only [Function.iterate_succ_apply, expandToks, List.flatMap_append]
    exact iterate_expandToks_append n gates d _ _

private theorem iterate_expandToks_inr (n : ℕ) (gates : List (Op × List ℕ)) (op : Op) :
    ∀ d : ℕ, (expandToks n gates)^[d] [Sum.inr op] = [Sum.inr op]
  | 0 => rfl
  | d + 1 => by
    simpa only [Function.iterate_succ_apply, expandToks, expandTok, List.flatMap_singleton] using
      iterate_expandToks_inr n gates op d

private theorem iterate_expandToks_flatMap (n : ℕ) (gates : List (Op × List ℕ)) (d : ℕ)
    {α : Type*} (l : List α) (f : α → List (ℕ ⊕ Op)) :
    (expandToks n gates)^[d] (l.flatMap f) =
      l.flatMap fun a => (expandToks n gates)^[d] (f a) := by
  induction l with
  | nil =>
    rw [List.flatMap_nil, List.flatMap_nil]
    induction d with
    | zero => rfl
    | succ d ih => simpa only [Function.iterate_succ_apply, expandToks, List.flatMap_nil] using ih
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, iterate_expandToks_append, ih]

private def toFormulaToken : ℕ ⊕ Op → FormulaToken
  | Sum.inl w => .input w
  | Sum.inr (.const b) => .const b
  | Sum.inr .not => .not
  | Sum.inr .and => .and
  | Sum.inr .or => .or

private theorem finishToks_iterate_expandToks_eq_tokens {n g : ℕ} (p : Program signature n g) :
    ∀ (d : ℕ) (w : Wire n g),
      (finishToks n ((expandToks n p.code)^[d] [Sum.inl w.toNat])).map toFormulaToken =
        (wireFormulaBounded p d w).tokens
  | 0, .input i => by
    simp [finishToks, toFormulaToken, wireFormulaBounded, Wire.toNat, i.isLt, Formula.tokens]
  | 0, .gate k => by
    simp [finishToks, toFormulaToken, wireFormulaBounded, Wire.toNat,
      show ¬ n + k.val < n by omega, Formula.const, Formula.tokens]
  | d + 1, .input i => by
    rw [Function.iterate_succ_apply,
      show expandToks n p.code [Sum.inl (Wire.input i : Wire n g).toNat] =
        [Sum.inl (Wire.input i : Wire n g).toNat] by
          simp [expandToks, expandTok, Wire.toNat, i.isLt],
      finishToks_iterate_expandToks_eq_tokens p d (.input i)]
    cases d <;> rfl
  | d + 1, .gate k => by
    rw [Function.iterate_succ_apply]
    have hstep : expandToks n p.code [Sum.inl (Wire.gate k : Wire n g).toNat] =
        [Sum.inr (p.lines k).op] ++ (List.finRange (signature.Arity (p.lines k).op)).flatMap
          fun a => [Sum.inl ((p.lines k).wires a).toNat] := by
      simp only [expandToks, List.flatMap_singleton, expandTok, Wire.toNat_gate,
        show ¬ n + k.val < n by omega, ↓reduceIte, Nat.add_sub_cancel_left, List.singleton_append]
      rw [Program.getD_code p k]
      simp only [Line.code, List.ofFn_eq_map, List.map_map]
      congr 1
      induction List.finRange (signature.Arity (p.lines k).op) with
      | nil => rfl
      | cons a l ih => simp [ih]
    rw [hstep, iterate_expandToks_append, iterate_expandToks_inr, iterate_expandToks_flatMap,
      wireFormulaBounded]
    have hfin : (finishToks n ([Sum.inr (p.lines k).op] ++
        (List.finRange (signature.Arity (p.lines k).op)).flatMap fun a =>
          (expandToks n p.code)^[d] [Sum.inl ((p.lines k).wires a).toNat])).map toFormulaToken =
        toFormulaToken (Sum.inr (p.lines k).op) ::
          (List.finRange (signature.Arity (p.lines k).op)).flatMap fun a =>
            (wireFormulaBounded p d ((p.lines k).wires a)).tokens := by
      simp only [finishToks, List.singleton_append, List.map_cons, List.map_flatMap]
      congr 1
      refine List.flatMap_congr fun a _ => ?_
      simpa only [finishToks] using
        finishToks_iterate_expandToks_eq_tokens p d ((p.lines k).wires a)
    rw [hfin]
    cases hline : p.lines k with
    | mk op wires =>
      cases op <;> simp [Formula.tokens, toFormulaToken, List.finRange_succ]

private theorem expandToks_invariants {n g : ℕ} (p : Program signature n g) :
    ∀ (d : ℕ) (toks : List (ℕ ⊕ Op)),
      (∀ w, Sum.inl w ∈ toks → w < n + g) →
      ((expandToks n p.code)^[d] toks).length ≤ 3 ^ d * toks.length ∧
      ∀ w, Sum.inl w ∈ (expandToks n p.code)^[d] toks → w < n + g
  | 0, toks, htoks => ⟨by simp, htoks⟩
  | d + 1, toks, htoks => by
    rw [Function.iterate_succ_apply]
    have h1_len : (expandToks n p.code toks).length ≤ 3 * toks.length := by
      rw [expandToks, List.length_flatMap]
      have heach : ∀ tok ∈ toks, (expandTok n p.code tok).length ≤ 3 := by
        intro tok _
        cases tok with
        | inr op => simp [expandTok]
        | inl w =>
          dsimp only [expandTok]
          split_ifs
          · simp
          · by_cases hlt : w - n < g
            · rw [Program.getD_code p ⟨w - n, hlt⟩, List.length_cons, List.length_map,
                Line.length_code_snd]
              have := Boolean.arity_le_two (p.lines ⟨w - n, hlt⟩).op; omega
            · rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (by rw [Program.length_code]; omega)]; simp
      have hle := List.sum_le_length_nsmul (toks.map fun tok => (expandTok n p.code tok).length) 3
        fun x hx => by obtain ⟨tok, htok, rfl⟩ := List.mem_map.mp hx; exact heach tok htok
      simp only [List.length_map, smul_eq_mul] at hle
      omega
    have h1_mem : ∀ w, Sum.inl w ∈ expandToks n p.code toks → w < n + g := by
      intro w hw
      obtain ⟨tok, htok, hw'⟩ := List.mem_flatMap.mp hw
      cases tok with
      | inr op => simp [expandTok] at hw'
      | inl u =>
        dsimp only [expandTok] at hw'
        split_ifs at hw' with hu
        · simp only [List.mem_singleton, Sum.inl.injEq] at hw'; omega
        · simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_map, Sum.inl.injEq] at hw'
          obtain ⟨v, hv, rfl⟩ := hw'
          have hsub_lt : u - n < g := by have := htoks u htok; omega
          rw [Program.getD_code p ⟨u - n, hsub_lt⟩, Line.code, List.mem_ofFn] at hv
          obtain ⟨a, rfl⟩ := hv
          exact Wire.toNat_lt _
    obtain ⟨hlen, hmem⟩ := expandToks_invariants p d (expandToks n p.code toks) h1_mem
    refine ⟨hlen.trans ((Nat.mul_le_mul_left (3 ^ d) h1_len).trans_eq ?_), hmem⟩
    rw [pow_succ]
    ring

private def unfoldBounded (c_d : ℕ) (c : Σ n, Circuit signature n 1) :
    Σ n, Formula signature n :=
  ⟨c.1, wireFormulaBounded c.2.program (c_d * (Nat.log 2 c.1 + 1)) (c.2.outputs 0)⟩

private abbrev encUnfoldTok : (ℕ ⊕ Op) ↪ List Bool :=
  encSum encNat Boolean.encOp

private abbrev encUnfoldToks : List (ℕ ⊕ Op) ↪ List Bool :=
  encList encUnfoldTok

private abbrev encUnfoldPar : (ℕ × List (Op × List ℕ)) ↪ List Bool :=
  encProd encNat (encList Boolean.encGate)

private theorem computableInPolyTime_expandToks :
    ComputableInPolyTime
      (fun p : (ℕ × List (Op × List ℕ)) × List (ℕ ⊕ Op) => expandToks p.1.1 p.1.2 p.2)
      (encProd encUnfoldPar encUnfoldToks) encUnfoldToks := by
  open ComputableInPolyTime in
  let Q := (ℕ × List (Op × List ℕ)) × List (ℕ ⊕ Op)
  let encQ := encProd encUnfoldPar encUnfoldToks
  let fL (q : Q) (w : ℕ) : List (ℕ ⊕ Op) :=
    if w < q.1.1 then [Sum.inl w]
    else let g := q.1.2.getD (w - q.1.1) (.const false, []); Sum.inr g.1 :: g.2.map Sum.inl
  have hleft : ComputableInPolyTime (fun r : Q × ℕ => fL r.1 r.2)
      (encProd encQ encNat) encUnfoldToks := by
    have hlt := binary_lt' (input := encProd encQ encNat) (left := fun r : Q × ℕ => r.2)
      (right := fun r => r.1.1.1) (by polytime) (by polytime)
    have hgate : ComputableInPolyTime (fun r : Q × ℕ =>
        r.1.1.2.getD (r.2 - r.1.1.1) (Op.const false, [])) (encProd encQ encNat) Boolean.encGate :=
      listGetD_binary (Op.const false, []) (by polytime)
        (binary_sub' (input := encProd encQ encNat) (left := fun r : Q × ℕ => r.2)
          (right := fun r => r.1.1.1) (by polytime) (by polytime))
    exact (hlt.ite (by polytime : ComputableInPolyTime
        (fun r : Q × ℕ => [(Sum.inl r.2 : ℕ ⊕ Op)]) (encProd encQ encNat) encUnfoldToks)
      ((cons encUnfoldTok).comp
        (((sumInr (left := encNat) (right := Boolean.encOp)).comp hgate.fst').prod
          ((map (sumInl (left := encNat) (right := Boolean.encOp))).comp hgate.snd')))).of_enc_eq
      fun r => by
        dsimp only [fL]
        by_cases h : r.2 < r.1.1.1 <;> simp [h]
  exact flatMapWithInput (snd encUnfoldPar encUnfoldToks)
    ((sumElimSnd (left := fL) (right := fun (_ : Q) (op : Op) => [Sum.inr op])
      hleft (by polytime)).of_enc_eq fun q => by
        rcases q with ⟨⟨⟨n, gates⟩, toks⟩, w | op⟩ <;> rfl)

private theorem computableInPolyTime_toFormulaToken :
    ComputableInPolyTime toFormulaToken encUnfoldTok encFormulaToken := by
  have hl : ComputableInPolyTime (fun w : ℕ => FormulaToken.input w) encNat encFormulaToken :=
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const (encIn := encNat) [false, true])
      (ComputableInPolyTime.of_eq (encIn := encNat) (encOut := encBits) (f := encNat)
        fun _ => rfl)).of_enc_eq fun _ => rfl
  refine (ComputableInPolyTime.sumElim hl
    (ComputableInPolyTime.of_finite fun op : Op => toFormulaToken (Sum.inr op))).of_enc_eq
      fun tok => ?_
  cases tok <;> rfl

private theorem computableInPolyTime_unfoldBounded (c_d : ℕ) :
    ComputableInPolyTime (unfoldBounded c_d) (Boolean.encCircuit 1) encDeMorganFormula := by
  open ComputableInPolyTime in
  have hcode := Boolean.computableInPolyTime_arity_code 1
  have hpar : ComputableInPolyTime (fun c : Σ n, Circuit signature n 1 => (c.1, c.2.code.1))
      (Boolean.encCircuit 1) encUnfoldPar := (unary_to_binary.comp hcode.fst').prod hcode.snd'.fst'
  have hlog : ComputableInPolyTime (fun c : Σ n, Circuit signature n 1 => Nat.log 2 c.1)
      (Boolean.encCircuit 1) encUnary := binary_log_two.comp hpar.fst'
  have hget : ComputableInPolyTime (fun c : Σ n, Circuit signature n 1 => c.2.code.2.getD 0 0)
      (Boolean.encCircuit 1) encNat := listGetDWithInput hcode.snd'.snd' (const 0) 0
  have hiter : ComputableInPolyTime (fun c : Σ n, Circuit signature n 1 =>
      (expandToks c.1 c.2.code.1)^[c_d * (Nat.log 2 c.1 + 1)] [Sum.inl (c.2.code.2.getD 0 0)])
      (Boolean.encCircuit 1) encUnfoldToks := by
    refine iterateWith (step := fun par toks => expandToks par.1 par.2 toks)
      hpar (by polytime) (by polytime) computableInPolyTime_expandToks
      (PolyBounded.of_polynomiallyBounded
        (fun c : Σ n, Circuit signature n 1 => (Boolean.encCircuit 1 c).length)
        (show PolynomiallyBounded fun m =>
            2 ^ (2 * c_d) * (m + 1) ^ (2 * c_d) * (2 * (2 * m + 6) + 1) by fun_prop))
      fun c i hi => ?_
    rw [show c.2.code.2.getD 0 0 = (c.2.outputs 0).toNat by simp [Circuit.code]]
    have hinv := expandToks_invariants c.2.program i [Sum.inl (c.2.outputs 0).toNat] fun w hw => by
      simp only [List.mem_singleton, Sum.inl.injEq] at hw
      exact hw ▸ Wire.toNat_lt _
    have hlen_c1 : c.1 ≤ (Boolean.encCircuit 1 c).length := Boolean.le_length_encCircuit c
    have hlen_sz : c.2.size ≤ (Boolean.encCircuit 1 c).length :=
      Circuit.size_le_length_encCircuit (σ := signature) Boolean.encOp c
    have helem : ∀ tok ∈ (expandToks c.1 c.2.program.code)^[i] [Sum.inl (c.2.outputs 0).toNat],
        (encUnfoldTok tok).length ≤ 2 * (Boolean.encCircuit 1 c).length + 6 := by
      intro tok htok
      rw [length_encSum]
      cases tok with
      | inl w =>
        have := hinv.2 w htok
        have := length_encNat_le_self w
        dsimp only [Sum.elim]
        omega
      | inr op =>
        have : (Boolean.encOp op).length ≤ 4 := by rcases op with ⟨_ | _⟩ | _ | _ | _ <;> decide
        dsimp only [Sum.elim]
        omega
    have h3pow : 3 ^ i ≤ 2 ^ (2 * c_d) * ((Boolean.encCircuit 1 c).length + 1) ^ (2 * c_d) :=
      calc 3 ^ i ≤ (2 ^ 2) ^ (c_d * (Nat.log 2 c.1 + 1)) :=
            (Nat.pow_le_pow_left (by decide) i).trans (Nat.pow_le_pow_right (by decide) hi)
        _ = 2 ^ (2 * c_d) * (2 ^ Nat.log 2 c.1) ^ (2 * c_d) := by
            rw [← pow_mul, show 2 * (c_d * (Nat.log 2 c.1 + 1)) =
              2 * c_d + Nat.log 2 c.1 * (2 * c_d) by ring, pow_add, pow_mul 2 (Nat.log 2 c.1)]
        _ ≤ 2 ^ (2 * c_d) * ((Boolean.encCircuit 1 c).length + 1) ^ (2 * c_d) :=
            Nat.mul_le_mul_left _
              (Nat.pow_le_pow_left ((Nat.pow_log_le_add_one 2 c.1).trans (by omega)) _)
    exact (length_encList_le encUnfoldTok _ helem).trans
      (Nat.mul_le_mul_right _ ((hinv.1.trans_eq (Nat.mul_one _)).trans h3pow))
  have hfl : ComputableInPolyTime
      (fun p : ℕ × ℕ => if p.2 < p.1 then (Sum.inl p.2 : ℕ ⊕ Op) else Sum.inr (.const false))
      (encProd encNat encNat) encUnfoldTok :=
    ((binary_lt' (snd encNat encNat) (fst encNat encNat)).ite
      ((sumInl encNat Boolean.encOp).comp (snd encNat encNat))
      (const (Sum.inr (Op.const false)))).of_enc_eq fun p => by
        by_cases h : p.2 < p.1 <;> simp [h]
  have hfinishTok : ComputableInPolyTime (fun p : ℕ × (ℕ ⊕ Op) => match p.2 with
        | Sum.inl w => if w < p.1 then Sum.inl w else Sum.inr (.const false)
        | Sum.inr op => Sum.inr op) (encProd encNat encUnfoldTok) encUnfoldTok :=
    (sumElimSnd (left := fun n w => if w < n then (Sum.inl w : ℕ ⊕ Op) else Sum.inr (.const false))
      (right := fun _ op => (Sum.inr op : ℕ ⊕ Op)) hfl (by polytime)).of_enc_eq fun p => by
      rcases p with ⟨n, w | op⟩ <;> rfl
  refine (hcode.fst'.prod ((map computableInPolyTime_toFormulaToken).comp
    (mapWith hfinishTok hpar.fst' hiter))).of_enc_eq fun c => ?_
  change encProd encUnary (encList encFormulaToken) (c.1, (unfoldBounded c_d c).2.tokens) = _
  refine congrArg (encProd encUnary (encList encFormulaToken)) (Prod.ext rfl ?_)
  dsimp only [Function.comp_apply]
  rw [show c.2.code.2.getD 0 0 = (c.2.outputs 0).toNat by simp [Circuit.code]]
  exact (finishToks_iterate_expandToks_eq_tokens c.2.program (c_d * (Nat.log 2 c.1 + 1))
    (c.2.outputs 0)).symm

private theorem size_unfoldBounded_le (c_d : ℕ) (c : Σ n, Circuit signature n 1) :
    let c_size := max (2 ^ (c_d + 1)) c_d
    (unfoldBounded c_d c).2.size ≤ c_size * (c.1 + 1) ^ c_size := by
  intro c_size
  have hlt := size_wireFormulaBounded_lt c.2.program (c_d * (Nat.log 2 c.1 + 1)) (c.2.outputs 0)
  have hpow : 2 ^ (c_d * (Nat.log 2 c.1 + 1) + 1) ≤ 2 ^ (c_d + 1) * (c.1 + 1) ^ c_d := by
    calc 2 ^ (c_d * (Nat.log 2 c.1 + 1) + 1)
        = 2 ^ (c_d + 1) * (2 ^ Nat.log 2 c.1) ^ c_d := by
          rw [mul_add, mul_one, add_assoc, pow_add, pow_add, mul_comm c_d, pow_mul]; ring
      _ ≤ 2 ^ (c_d + 1) * (c.1 + 1) ^ c_d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_add_one 2 c.1) _)
  exact hlt.le.trans (hpow.trans (Nat.mul_le_mul (le_max_left _ _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))))

private theorem length_deMorgan_tokens {n : ℕ} (F : Formula signature n) :
    F.tokens.length = F.leafSize + F.size := by
  induction F with
  | input i => simp [Formula.tokens]
  | gate op args ih =>
    cases op with
    | const b => simp [Formula.tokens]
    | not => simp [Formula.tokens, ih 0]; omega
    | and | or => simp [Formula.tokens, ih 0, ih 1]; omega

private theorem length_encDeMorganFormula_le {n : ℕ} (F : Formula signature n) :
    (encDeMorganFormula ⟨n, F⟩).length ≤
      2 * n + 1 + (2 * F.size + 1) * (2 * (n + 5) + 1) := by
  have hmem_in : ∀ (G : Formula signature n) (w : ℕ), FormulaToken.input w ∈ G.tokens → w < n := by
    intro G
    induction G with
    | input i =>
      intro w hw
      simp only [Formula.tokens, List.mem_singleton, FormulaToken.input.injEq] at hw
      exact hw ▸ i.isLt
    | gate op args ih =>
      intro w hw
      cases op with
      | const _ => simp [Formula.tokens] at hw
      | not => exact ih 0 w (by simpa [Formula.tokens] using hw)
      | and | or =>
        simp only [Formula.tokens, List.mem_cons, reduceCtorEq, false_or, List.mem_append] at hw
        exact hw.elim (ih 0 w) (ih 1 w)
  have htok_le : ∀ tok ∈ F.tokens, (encFormulaToken tok).length ≤ n + 5 := by
    intro tok htok
    cases tok with
    | input w =>
      have := hmem_in F w htok
      have := length_encNat_le_self w
      change (false :: true :: encNat w).length ≤ n + 5
      simp only [List.length_cons]
      omega
    | const _ => exact Nat.le_add_left 3 n |>.trans (by omega)
    | not => exact Nat.le_add_left 2 n |>.trans (by omega)
    | and | or => exact Nat.le_add_left 3 n |>.trans (by omega)
  have hleaf : F.leafSize ≤ F.size + 1 := by simpa using F.leafSize_le Boolean.arity_le_two
  have hlen_t : F.tokens.length ≤ 2 * F.size + 1 := by
    rw [length_deMorgan_tokens]
    omega
  change (encProd encUnary (encList encFormulaToken) (n, F.tokens)).length ≤ _
  rw [length_encProd, encUnary_apply, List.length_replicate]
  exact Nat.add_le_add_left
    ((length_encList_le encFormulaToken F.tokens htok_le).trans (Nat.mul_le_mul_right _ hlen_t)) _

/-! ### Reductions to `NC¹`-`CircuitSAT` / `NC¹`-`CAPP` and `FormulaPoly` lower-bound bridges -/

/-- **Polynomial-time bounded unfolding reduction from `Formula-SAT` to `NC¹`-`CircuitSAT`:**
superpolynomial-savings deterministic `Formula-SAT` on polynomial-size De Morgan formulas implies
`WilliamsNCAndPPoly.HasSuperpolySavingsNCSAT 1`. -/
theorem hasSuperpolySavingsNCSAT_one_of_fast_FormulaSAT
    (hSat : HasSuperpolySavingsFormulaSAT) :
    HasSuperpolySavingsNCSAT 1 := by
  intro d_s c_d
  let c_size : ℕ := max (2 ^ (c_d + 1)) c_d
  obtain ⟨decideSat, T_f, S_f, hO_f, hspec_f, htime_f⟩ := hSat c_size
  obtain ⟨T_u, S_u, hTu_poly, _, hO_u⟩ :=
    (computableInPolyTime_unfoldBounded c_d).exists_computableInO
  obtain ⟨Cu, du, hCu⟩ := hTu_poly.exists_le
  obtain ⟨E_bd, hE_pb, hE_bd⟩ := Boolean.exists_polynomiallyBounded_length_encCircuit 1
    (q := id) (g := fun n => (n + 1) ^ d_s) (by fun_prop) (by fun_prop)
  refine ⟨decideSat ∘ unfoldBounded c_d, _, _, hO_f.comp hO_u, fun c _ hdep => ?_, fun a => ?_⟩
  · rw [pow_one] at hdep
    have hunf : (unfoldBounded c_d c).2 = c.2.toFormula 0 :=
      wireFormulaBounded_eq_wireFormula c.2.program _ _ ((c.2.outputDepths_le_depth 0).trans hdep)
    rw [Function.comp_apply, hspec_f _ (size_unfoldBounded_le c_d c), hunf, mem_CircuitSAT]
    dsimp only [unfoldBounded]
    exact exists_congr fun x => by rw [Circuit.eval_toFormula]
  · obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp <| PolynomiallyBounded.eventually_lt_two_pow
      (f := fun n => 2 * (Cu * (E_bd n + 1) ^ du) * (n + 1) ^ a + 2 * (n + 1) ^ a) (by fun_prop)
    obtain ⟨M₂, hM₂⟩ := htime_f (a + 1)
    refine ⟨max (max M₁ M₂) 1, fun c hMc hsz _ => ?_⟩
    have hc1 : 1 ≤ c.1 := (le_max_right _ 1).trans hMc
    have hTu_le : T_u c ≤ Cu * (E_bd c.1 + 1) ^ du :=
      (hCu c).trans (Nat.mul_le_mul_left Cu
        (Nat.pow_le_pow_left (Nat.add_le_add_right (hE_bd c.1 c le_rfl hsz) 1) du))
    have hTf_le := hM₂ (unfoldBounded c_d c)
      (((le_max_right M₁ M₂).trans (le_max_left _ 1)).trans hMc)
      (size_unfoldBounded_le c_d c)
    dsimp only [unfoldBounded] at hTf_le
    have hTf_mul : 2 * T_f (unfoldBounded c_d c) * (c.1 + 1) ^ a ≤ 2 ^ c.1 := by
      have h1 : T_f (unfoldBounded c_d c) * (c.1 + 1) ^ (a + 1) ≤ 2 ^ c.1 :=
        (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos c.1))).mp hTf_le
      have h2 : 2 * (c.1 + 1) ^ a ≤ (c.1 + 1) ^ (a + 1) := by
        rw [pow_succ, mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      calc 2 * T_f (unfoldBounded c_d c) * (c.1 + 1) ^ a
          = T_f (unfoldBounded c_d c) * (2 * (c.1 + 1) ^ a) := by ring
        _ ≤ T_f (unfoldBounded c_d c) * (c.1 + 1) ^ (a + 1) := Nat.mul_le_mul_left _ h2
        _ ≤ 2 ^ c.1 := h1
    have hTu_mul : 2 * T_u c * (c.1 + 1) ^ a ≤ 2 ^ c.1 := by
      have := hM₁ c.1 (((le_max_left M₁ M₂).trans (le_max_left _ 1)).trans hMc)
      have := Nat.mul_le_mul_right ((c.1 + 1) ^ a) (Nat.mul_le_mul_left 2 hTu_le)
      omega
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos c.1))).mpr (by linarith)

/-- **Williams Formula-SAT-to-Lower-Bound Bridge (`E^NP ⊄ FormulaPoly`)**: superpolynomial-savings
deterministic `Formula-SAT` on polynomial-size De Morgan formulas implies `E^NP ⊄ FormulaPoly`
(`= NC¹`) without PCPs ([Williams2010], [Williams2014]). -/
theorem exists_mem_ENP_notMem_FormulaPoly_of_fast_FormulaSAT
    (hSat : HasSuperpolySavingsFormulaSAT) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧ L ∉ FormulaPoly := by
  obtain ⟨L, hL, hnot⟩ :=
    exists_mem_ENP_notMem_NC_of_fast_NC_SAT (k := 1)
      (hasSuperpolySavingsNCSAT_one_of_fast_FormulaSAT hSat)
  exact ⟨L, hL, by rwa [FormulaPoly_eq_NC_one]⟩

/-- **Williams Formula-SAT-to-Lower-Bound Bridge (`NEXP ⊄ FormulaPoly`)**: superpolynomial-savings
deterministic `Formula-SAT` on polynomial-size De Morgan formulas implies `NEXP ⊄ FormulaPoly`
(`= NC¹`) without PCPs ([Williams2010], [Williams2014]). -/
theorem exists_mem_NEXP_notMem_FormulaPoly_of_fast_FormulaSAT
    (hSat : HasSuperpolySavingsFormulaSAT) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ FormulaPoly := by
  obtain ⟨L, hL, hnot⟩ :=
    exists_mem_NEXP_notMem_NC_of_fast_NC_SAT (k := 1)
      (hasSuperpolySavingsNCSAT_one_of_fast_FormulaSAT hSat)
  exact ⟨L, hL, by rwa [FormulaPoly_eq_NC_one]⟩

/-- **Polynomial-time bounded unfolding reduction from `Formula-CAPP` to `NC¹`-`CAPP`:**
subexponential deterministic white-box `Formula-CAPP` on polynomial-size De Morgan formulas implies
`WilliamsNCAndPPoly.HasForallSubexpNCCAPP 1`. -/
theorem hasForallSubexpNCCAPP_one_of_forall_subexp_FormulaCAPP
    (hCapp : HasForallSubexpFormulaCAPP) :
    HasForallSubexpNCCAPP 1 := by
  intro d_s c_d r_exp hr_exp
  let c_size : ℕ := max (2 ^ (c_d + 1)) c_d
  obtain ⟨approx, T_a, S_a, p, hp, hO_a, hspec_a⟩ := hCapp c_size (2 * r_exp) (by omega)
  obtain ⟨T_u, S_u, hTu_poly, _, hO_u⟩ :=
    (computableInPolyTime_unfoldBounded c_d).exists_computableInO
  obtain ⟨Cu, du, hCu⟩ := hTu_poly.exists_le
  obtain ⟨Cp, dp, hCp⟩ := polynomiallyBounded_iff_le.mp hp
  obtain ⟨E_bd, hE_pb, hE_bd⟩ := Boolean.exists_polynomiallyBounded_length_encCircuit 1
    (q := id) (g := fun n => (n + 1) ^ d_s) (by fun_prop) (by fun_prop)
  let F_len_bd (n : ℕ) : ℕ :=
    2 * n + 1 + (2 * (c_size * (n + 1) ^ c_size) + 1) * (2 * (n + 5) + 1)
  obtain ⟨Cq, dq, hCq⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded (fun n => Cu * (E_bd n + 1) ^ du + Cp * (F_len_bd n + 1) ^ dp) by
      dsimp only [F_len_bd]; fun_prop)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (Nat.eventually_mul_pow_mul_two_pow_nthRoot_le (by omega : 0 < r_exp)
      (by omega : r_exp < 2 * r_exp) Cq dq 1)
  let C_fin : ℕ := Cq * (N₀ + 1) ^ dq * 2 ^ N₀ + 1
  refine ⟨approx ∘ unfoldBounded c_d, fun c => T_u c + T_a (unfoldBounded c_d c), _, C_fin,
    hO_a.comp hO_u, fun c hsz hdep => ?_⟩
  rw [pow_one] at hdep
  have hunf : (unfoldBounded c_d c).2 = c.2.toFormula 0 :=
    wireFormulaBounded_eq_wireFormula c.2.program _ _ ((c.2.outputDepths_le_depth 0).trans hdep)
  obtain ⟨herr, hTa⟩ := hspec_a (unfoldBounded c_d c) (size_unfoldBounded_le c_d c)
  constructor
  · rw [← Rat.cast_le (K := ℝ)]
    have hsat_eq : (Finset.univ.filter fun a : BitString (unfoldBounded c_d c).1 =>
        (unfoldBounded c_d c).2.eval interpretation a = true).card =
        c.2.satCount interpretation := by
      rw [Circuit.satCount]
      refine congrArg Finset.card (Finset.filter_congr fun a _ => ?_)
      dsimp only [unfoldBounded] at a hunf ⊢
      rw [hunf, Circuit.eval_toFormula]
    rw [hsat_eq, show (unfoldBounded c_d c).1 = c.1 from rfl] at herr
    simpa only [Function.comp_apply, Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using herr
  · have hTu_le : T_u c ≤ Cu * (E_bd c.1 + 1) ^ du :=
      (hCu c).trans (Nat.mul_le_mul_left Cu
        (Nat.pow_le_pow_left (Nat.add_le_add_right (hE_bd c.1 c le_rfl hsz) 1) du))
    have hF_len : (encDeMorganFormula (unfoldBounded c_d c)).length ≤ F_len_bd c.1 := by
      have h1 := length_encDeMorganFormula_le (unfoldBounded c_d c).2
      have h2 := size_unfoldBounded_le c_d c
      dsimp only [unfoldBounded, F_len_bd] at h1 h2 ⊢
      exact h1.trans (by gcongr)
    have htot_le : T_u c + T_a (unfoldBounded c_d c) ≤
        Cq * (c.1 + 1) ^ dq * 2 ^ Nat.nthRoot (2 * r_exp) c.1 := by
      dsimp only [unfoldBounded] at hF_len hTa
      have hTa' : T_a (unfoldBounded c_d c) ≤
          2 ^ Nat.nthRoot (2 * r_exp) c.1 * (Cp * (F_len_bd c.1 + 1) ^ dp) :=
        hTa.trans (Nat.mul_le_mul_left _
          ((hCp _).trans (Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left (by omega) dp))))
      have := hCq c.1
      have : 1 ≤ 2 ^ Nat.nthRoot (2 * r_exp) c.1 := Nat.one_le_two_pow
      nlinarith
    by_cases hbig : N₀ ≤ c.1
    · have hdom := htot_le.trans (by simpa only [one_mul] using hN₀ c.1 hbig)
      have : 1 ≤ C_fin := by dsimp only [C_fin]; omega
      nlinarith
    · have hnr_le : Nat.nthRoot (2 * r_exp) c.1 ≤ N₀ :=
        ((Nat.le_self_pow (by omega : 2 * r_exp ≠ 0) _).trans
          (Nat.pow_nthRoot_le (n := 2 * r_exp) (a := c.1) (Or.inl (by omega)))).trans (by omega)
      have hsmall : Cq * (c.1 + 1) ^ dq * 2 ^ Nat.nthRoot (2 * r_exp) c.1 ≤
          Cq * (N₀ + 1) ^ dq * 2 ^ N₀ := by gcongr; omega
      dsimp only [C_fin]
      omega

/-- **Williams–IKW Formula-CAPP-to-Lower-Bound Bridge (`NEXP ⊄ FormulaPoly`)**: subexponential
deterministic white-box `Formula-CAPP` on polynomial-size De Morgan formulas implies
`NEXP ⊄ FormulaPoly` (`= NC¹`) without PCPs ([ImpagliazzoKabanetsWigderson2002],
[Williams2014]). -/
theorem exists_mem_NEXP_notMem_FormulaPoly_of_forall_subexp_FormulaCAPP
    (hCapp : HasForallSubexpFormulaCAPP) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ FormulaPoly := by
  obtain ⟨L, hL, hnot⟩ :=
    exists_mem_NEXP_notMem_NC_of_forall_subexp_NC_CAPP (k := 1)
      (hasForallSubexpNCCAPP_one_of_forall_subexp_FormulaCAPP hCapp)
  exact ⟨L, hL, by rwa [FormulaPoly_eq_NC_one]⟩

end Cslib.Circuits.Boolean
