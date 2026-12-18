/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Logics.Propositional.CNF.Encoding
public import CslibFrontier.Logics.Propositional.MaxSAT
import CslibFrontier.Computability.Complexity.FineGrained.BinaryWeightedCounting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Foundations.Data.List.Boole
import CslibFrontier.Foundations.Data.Nat.Bitwise.Packing
import CslibFrontier.Logics.Propositional.CSP.MaxCSP
import CslibFrontier.Logics.Propositional.CSP.PartitionFunction.Properties
import CslibFrontier.Tactic.PolyTime

/-!
# Exact weighted partial MAX-SAT histograms and optima via one partition-function call

For a weighted partial MAX-SAT instance `φ : Cslib.Logic.PL.MaxSAT V` over a finite variable set
`S : Finset V` and any radix `b > 2 ^ S.card` (in particular `b = 2 ^ (S.card + 1)`), assigning
weight `0` to falsified hard clauses and weight `b ^ w` (vs. `1`) to satisfied (vs. falsified)
soft clauses of weight `w` packs the entire feasible score distribution into one natural partition
sum: digit `q` in base `b` equals the number of feasible assignments of satisfied soft weight `q`
(`packedWeightOn_div_pow_mod`). For `b = 2 ^ (S.card + 1)`, each digit is extracted in polynomial
time by bit-shifting and masking.

Translating non-empty hard and soft clauses of `φ : Cslib.Logic.PL.MaxSAT ℕ` to a weighted Boolean
CSP and invoking `Cslib.Complexity.BinaryWeightedCounting.certificate` once computes, in
polynomial space and time `2 ^ O((N + 1) / √⌊log₂ (N + 2)⌋) * poly(L)` (for fixed clause width `k`
and non-empty soft clause weights at most `(N + 1) ^ d`, where `N = φ.vars.length` is the literal
occurrence count and `L` is the binary encoded input length):

* the complete occurring-variable score histogram `occHistogram φ`
  (`exists_occHistogram_algorithm`, with bounded-occurrence variable rate in
  `exists_occHistogram_algorithm_boundedDegree`);
* the declared-variable score histogram `declaredHistogram F` for `F : DeclaredInstance`, scaling
  free variables by `2 ^ (F.numVars - F.formula.vars.toFinset.card)` without restricting
  `F.numVars` relative to `N` (`exists_declaredHistogram_algorithm`);
* the exact propositional `Cslib.Logic.PL.MaxSAT.maxSatisfiedWeight` and
  `Cslib.Logic.PL.MaxSAT.optimum` (`exists_maxSatisfiedWeight_algorithm`,
  `exists_optimum_algorithm`).

Empty hard clauses (which make the instance infeasible), empty soft clauses (which are always
falsified and may carry arbitrary binary weights), repeated clauses, repeated variables within a
clause, and zero weights are all handled faithfully. These are original formalizations combining
radix digit packing with `BinaryWeightedCounting`.

## Main definitions

* `MaxSAT.Weighted.encWeightedMaxSAT`: binary encoding of `Cslib.Logic.PL.MaxSAT ℕ`.
* `MaxSAT.Weighted.DeclaredInstance`, `MaxSAT.Weighted.encDeclaredInstance`: weighted partial
  MAX-SAT paired with a unary declared variable count.
* `MaxSAT.Weighted.nonEmptySoftWeight`: total weight of non-empty soft clauses.
* `MaxSAT.Weighted.exactCountOn`, `MaxSAT.Weighted.packedWeightOn`:
  feasible score counts and radix-packed partition sums.
* `MaxSAT.Weighted.occHistogram`, `MaxSAT.Weighted.declaredHistogram`: occurring-variable and
  declared-variable weighted score histograms.

## Main results

* `MaxSAT.Weighted.packedWeightOn_div_pow_mod`: radix-`b` digit `q` of `packedWeightOn S b φ`
  equals `exactCountOn S φ q` for every `b > 2 ^ S.card` and every `q : ℕ`.
* `MaxSAT.Weighted.exactCountOn_of_subset`: enlarging the variable set scales counts by
  `2 ^ (T \ S).card`.
* `MaxSAT.Weighted.exists_occHistogram_algorithm`,
  `MaxSAT.Weighted.exists_occHistogram_algorithm_boundedDegree`: single-call native weighted
  score histogram in occurrence and bounded-occurrence variable rates.
* `MaxSAT.Weighted.exists_declaredHistogram_algorithm`: single-call native histogram over
  declared variables including arbitrary free variables.
* `MaxSAT.Weighted.exists_maxSatisfiedWeight_algorithm`,
  `MaxSAT.Weighted.exists_optimum_algorithm`: single-call native exact weighted partial MAX-SAT
  optimization matching `Cslib.Logic.PL.MaxSAT.maxSatisfiedWeight` and `.optimum`.
-/

public section

namespace Cslib.Complexity.MaxSAT.Weighted

open Cslib.Logic.PL Cslib.Circuits.Frontier Cslib.Circuits.Frontier.ClauseNetwork
  Cslib.GenericRAM Turing.MultiTapeTM ComputableInPolyTime

/-! ### Encodings and exact weighted score distributions -/

/-- Binary encoding of a weighted partial MaxSAT instance over `ℕ`: hard clauses (`encCNF`)
followed by soft `(clause, weight)` pairs with binary variable indices and binary weights. -/
enc_structure encWeightedMaxSAT : Cslib.Logic.PL.MaxSAT ℕ where
  hard : encCNF, soft : (encList (encProd (encClause encNat) encNat))

/-- A weighted partial MaxSAT instance paired with a declared Boolean variable count
`0, …, numVars - 1` (which may include unused free variables). -/
@[ext]
structure DeclaredInstance where
  /-- Number of declared Boolean variables (`0, …, numVars - 1`). -/
  numVars : ℕ
  /-- Underlying weighted partial MaxSAT formula. -/
  formula : Cslib.Logic.PL.MaxSAT ℕ

/-- Unary declared variable count followed by `encWeightedMaxSAT`. -/
enc_structure encDeclaredInstance : DeclaredInstance where
  numVars : encUnary, formula : encWeightedMaxSAT

open scoped Cslib.Complexity.MaxSAT.Weighted

/-- Total weight of all non-empty soft clauses of `φ`. Because empty soft clauses are always
falsified, every assignment's satisfied weight is at most `nonEmptySoftWeight φ`. -/
@[expose] def nonEmptySoftWeight {V : Type*} (φ : Cslib.Logic.PL.MaxSAT V) : ℕ :=
  ((φ.soft.filter fun cw => !cw.1.isEmpty).map Prod.snd).sum

/-- Number of feasible assignments on `S → Bool` (extended by `false` outside `S`) attaining
satisfied soft weight `q`. -/
@[expose] def exactCountOn {V : Type*} [DecidableEq V] (S : Finset V)
    (φ : Cslib.Logic.PL.MaxSAT V) (q : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : S → Bool =>
    φ.hard.eval (fun v => if h : v ∈ S then σ ⟨v, h⟩ else false) = true ∧
    φ.satisfiedWeight (fun v => if h : v ∈ S then σ ⟨v, h⟩ else false) = q).card

/-- Radix-`b` partition sum of `φ` over assignments on `S → Bool`: feasible assignments contribute
the product of `b ^ w` over satisfied soft clauses of weight `w` (and `1` for falsified ones),
while infeasible assignments contribute `0`. -/
@[expose] def packedWeightOn {V : Type*} [DecidableEq V] (S : Finset V) (b : ℕ)
    (φ : Cslib.Logic.PL.MaxSAT V) : ℕ :=
  ∑ σ : S → Bool,
    if φ.hard.eval (fun v => if h : v ∈ S then σ ⟨v, h⟩ else false) = true then
      (φ.soft.map fun cw =>
        if cw.1.eval (fun v => if h : v ∈ S then σ ⟨v, h⟩ else false) then b ^ cw.2 else 1).prod
    else 0

/-- Score histogram over occurring variables `φ.vars.toFinset`, for scores
`0, …, nonEmptySoftWeight φ`. -/
@[expose] def occHistogram (φ : Cslib.Logic.PL.MaxSAT ℕ) : List ℕ :=
  (List.range (nonEmptySoftWeight φ + 1)).map (exactCountOn φ.vars.toFinset φ)

/-- Score histogram over declared variables `0, …, F.numVars - 1`, for scores
`0, …, nonEmptySoftWeight F.formula`. -/
@[expose] def declaredHistogram (F : DeclaredInstance) : List ℕ :=
  (List.range (nonEmptySoftWeight F.formula + 1)).map
    (exactCountOn (Finset.range F.numVars) F.formula)

/-! ### Packing and free-variable scaling -/

private theorem satisfiedWeight_eq_filter_nonEmpty {V : Type*} (φ : Cslib.Logic.PL.MaxSAT V)
    (σ : V → Bool) :
    φ.satisfiedWeight σ =
      ((φ.soft.filter fun cw => !cw.1.isEmpty).map fun cw =>
        if cw.1.eval σ then cw.2 else 0).sum := by
  unfold Cslib.Logic.PL.MaxSAT.satisfiedWeight
  induction φ.soft with
  | nil => rfl
  | cons cw cs ih =>
    rcases cw with ⟨c, w⟩
    cases c with
    | nil => simp [ih]
    | cons l ls => simp [ih]

/-- Empty soft clauses never contribute to satisfied weight, so every assignment's score is at
most `nonEmptySoftWeight φ`. -/
theorem satisfiedWeight_le_nonEmptySoftWeight {V : Type*} (φ : Cslib.Logic.PL.MaxSAT V)
    (σ : V → Bool) : φ.satisfiedWeight σ ≤ nonEmptySoftWeight φ := by
  rw [satisfiedWeight_eq_filter_nonEmpty, nonEmptySoftWeight]
  induction (φ.soft.filter fun cw => !cw.1.isEmpty) with
  | nil => simp
  | cons cw cs ih =>
    simp only [List.map_cons, List.sum_cons]
    split_ifs <;> omega

/-- When no soft clause is empty, `nonEmptySoftWeight φ` equals `φ.totalWeight`. -/
theorem nonEmptySoftWeight_eq_totalWeight {V : Type*} {φ : Cslib.Logic.PL.MaxSAT V}
    (hne : ∀ cw ∈ φ.soft, cw.1 ≠ []) : nonEmptySoftWeight φ = φ.totalWeight := by
  have hf : φ.soft.filter (fun cw => !cw.1.isEmpty) = φ.soft :=
    List.filter_eq_self.mpr fun cw hcw => by
      simp [List.isEmpty_eq_false_iff.mpr (hne cw hcw)]
  simp only [nonEmptySoftWeight, Cslib.Logic.PL.MaxSAT.totalWeight, hf]

private theorem prod_soft_pow {V : Type*} (b : ℕ) (soft : List (Clause V × ℕ)) (σ : V → Bool) :
    (soft.map fun cw => if cw.1.eval σ then b ^ cw.2 else 1).prod =
      b ^ (soft.map fun cw => if cw.1.eval σ then cw.2 else 0).sum := by
  induction soft with
  | nil => simp
  | cons cw cs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]
    cases cw.1.eval σ <;> simp

private theorem exactCountOn_le_two_pow {V : Type*} [DecidableEq V] (S : Finset V)
    (φ : Cslib.Logic.PL.MaxSAT V) (q : ℕ) : exactCountOn S φ q ≤ 2 ^ S.card := by
  refine (Finset.card_le_univ _).trans_eq ?_
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

private theorem packedWeightOn_eq_packRadix {V : Type*} [DecidableEq V] (S : Finset V) (b : ℕ)
    (φ : Cslib.Logic.PL.MaxSAT V) :
    packedWeightOn S b φ =
      Cslib.BitString.packRadix b (nonEmptySoftWeight φ + 1) (exactCountOn S φ) := by
  unfold packedWeightOn Cslib.BitString.packRadix
  let ext (σ : S → Bool) (v : V) : Bool := if h : v ∈ S then σ ⟨v, h⟩ else false
  have h1 : ∀ σ : S → Bool,
      (if φ.hard.eval (ext σ) = true then
        (φ.soft.map fun cw => if cw.1.eval (ext σ) then b ^ cw.2 else 1).prod
      else 0) =
      if φ.hard.eval (ext σ) = true then b ^ φ.satisfiedWeight (ext σ) else 0 := fun σ => by
    split_ifs
    · exact prod_soft_pow b φ.soft (ext σ)
    · rfl
  change ∑ σ : S → Bool, (if φ.hard.eval (ext σ) = true then
    (φ.soft.map fun cw => if cw.1.eval (ext σ) then b ^ cw.2 else 1).prod else 0) = _
  simp_rw [h1]
  rw [← Finset.sum_filter,
    ← Finset.sum_fiberwise_of_maps_to
      (g := fun σ : S → Bool => φ.satisfiedWeight (ext σ))
      (t := Finset.range (nonEmptySoftWeight φ + 1))
      (fun σ _ => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (satisfiedWeight_le_nonEmptySoftWeight φ _)))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]),
    Finset.sum_const, smul_eq_mul, Finset.filter_filter, exactCountOn]

/-- **Radix-`b` score recovery:** whenever `2 ^ S.card < b`, digit `q` in base `b` of
`packedWeightOn S b φ` equals the exact count `exactCountOn S φ q` for every `q : ℕ` (including
scores above `nonEmptySoftWeight φ`, infeasible instances, empty clauses, and zero weights). -/
theorem packedWeightOn_div_pow_mod {V : Type*} [DecidableEq V] (S : Finset V) {b : ℕ}
    (hb : 2 ^ S.card < b) (φ : Cslib.Logic.PL.MaxSAT V) (q : ℕ) :
    packedWeightOn S b φ / b ^ q % b = exactCountOn S φ q := by
  have hlt : ∀ j, exactCountOn S φ j < b := fun j => (exactCountOn_le_two_pow S φ j).trans_lt hb
  rw [packedWeightOn_eq_packRadix]
  by_cases hq : q < nonEmptySoftWeight φ + 1
  · exact Cslib.BitString.packRadix_field (exactCountOn S φ) (fun j _ => hlt j) hq
  · have hzero : exactCountOn S φ q = 0 := by
      rw [exactCountOn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _ h
      have := satisfiedWeight_le_nonEmptySoftWeight φ
        (fun v => if h : v ∈ S then σ ⟨v, h⟩ else false)
      omega
    have hpack : Cslib.BitString.packRadix b (nonEmptySoftWeight φ + 1) (exactCountOn S φ) <
        b ^ q := by
      refine (Cslib.BitString.packRadix_lt (exactCountOn S φ) fun j _ => hlt j).trans_le ?_
      exact Nat.pow_le_pow_right (by have := Nat.two_pow_pos S.card; omega) (by omega)
    rw [hzero, Nat.div_eq_of_lt hpack, Nat.zero_mod]

/-- Enlarging the variable set from `S` to `T` multiplies every score count by `2 ^ (T \ S).card`
whenever every occurring variable of `φ` already lies in `S`. -/
theorem exactCountOn_of_subset {V : Type*} [DecidableEq V] {S T : Finset V}
    {φ : Cslib.Logic.PL.MaxSAT V} (hvars : φ.vars.toFinset ⊆ S) (hST : S ⊆ T) (q : ℕ) :
    exactCountOn T φ q = 2 ^ (T \ S).card * exactCountOn S φ q := by
  let eSplit := CSP.sdiffPiEquiv (D := Bool) hST
  let ext {U : Finset V} (σ : U → Bool) (v : V) : Bool := if h : v ∈ U then σ ⟨v, h⟩ else false
  have hagree : ∀ (σ : T → Bool),
      ∀ v ∈ φ.vars, ext σ v = ext (eSplit σ).1 v := fun σ v hv => by
    have hvS : v ∈ S := hvars (List.mem_toFinset.mpr hv)
    have hvT : v ∈ T := hST hvS
    have hsymm := CSP.sdiffPiEquiv_symm_apply_left hST (eSplit σ) hvS hvT
    rw [Equiv.symm_apply_apply] at hsymm
    simp only [ext, hvS, hvT, dite_true, hsymm]
  have hpred : ∀ σ : T → Bool,
      (φ.hard.eval (ext σ) = true ∧ φ.satisfiedWeight (ext σ) = q) ↔
      (φ.hard.eval (ext (eSplit σ).1) = true ∧
        φ.satisfiedWeight (ext (eSplit σ).1) = q) := fun σ => by
    have hf : φ.feasible (ext σ) ↔ φ.feasible (ext (eSplit σ).1) :=
      Cslib.Logic.PL.MaxSAT.feasible_congr (hagree σ)
    have hw : φ.satisfiedWeight (ext σ) = φ.satisfiedWeight (ext (eSplit σ).1) :=
      Cslib.Logic.PL.MaxSAT.satisfiedWeight_congr (hagree σ)
    simp only [Cslib.Logic.PL.MaxSAT.feasible] at hf
    rw [hf, hw]
  unfold exactCountOn
  rw [Finset.card_filter, Finset.card_filter,
    Fintype.sum_equiv eSplit _ (fun p => if φ.hard.eval (ext p.1) = true ∧
      φ.satisfiedWeight (ext p.1) = q then (1 : ℕ) else 0) (fun σ => by
        exact if_congr (hpred σ) rfl rfl),
    Fintype.sum_prod_type_right]
  simp [Finset.sum_const, ext]

/-! ### Compiling weighted partial MAX-SAT to a weighted Boolean CSP -/

private structure PackedRel where
  isSoft : Bool
  polarities : List Bool
  shift : ℕ
  deriving DecidableEq, Repr

private enc_structure encPackedRel : PackedRel where
  isSoft : encBool, polarities : (encList encBool), shift : encUnary

private def packedRelWeight (R : PackedRel) (w : List Bool) : ℕ :=
  if R.isSoft then
    if MaxCSP.clauseSem R.polarities w then 2 ^ R.shift else 1
  else
    if MaxCSP.clauseSem R.polarities w then 1 else 0

private def maxSATNumVars (φ : Cslib.Logic.PL.MaxSAT ℕ) : ℕ :=
  (φ.hard ++ φ.softClauses).numVars

private theorem maxSATNumVars_eq (φ : Cslib.Logic.PL.MaxSAT ℕ) :
    maxSATNumVars φ = φ.vars.toFinset.card := by
  simp only [maxSATNumVars, CNF.numVars, Cslib.Logic.PL.MaxSAT.vars, CNF.vars,
    List.flatten_append, List.map_append]

private def toPackedCSP (d : ℕ) (φ : Cslib.Logic.PL.MaxSAT ℕ) : CSP PackedRel ℕ :=
  let cap := (φ.vars.length + 1) ^ d
  let radExp := maxSATNumVars φ + 1
  let hardPart : CSP PackedRel ℕ := (φ.hard.filter fun c => !c.isEmpty).map fun c =>
    ⟨⟨false, c.map Prod.snd, 0⟩, c.map Prod.fst⟩
  let softPart : CSP PackedRel ℕ := (φ.soft.filter fun cw => !cw.1.isEmpty).map fun cw =>
    ⟨⟨true, cw.1.map Prod.snd, radExp * min cap cw.2⟩, cw.1.map Prod.fst⟩
  hardPart ++ softPart

private theorem vars_filter_nonEmpty_cnf (φ : CNF ℕ) :
    CNF.vars (φ.filter fun c => !c.isEmpty) = φ.vars := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | nil =>
      simpa only [CNF.vars, List.filter_cons, List.isEmpty_nil, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, List.flatten_cons, List.nil_append] using ih
    | cons l ls =>
      simpa only [CNF.vars, List.filter_cons, List.isEmpty_cons, Bool.not_false, ↓reduceIte,
        List.flatten_cons, List.map_append] using congrArg ((l :: ls).map Prod.fst ++ ·) ih

private theorem vars_toPackedCSP (d : ℕ) (φ : Cslib.Logic.PL.MaxSAT ℕ) :
    (toPackedCSP d φ).vars = φ.vars := by
  have hhard :
      CSP.vars ((φ.hard.filter fun c => !c.isEmpty).map fun c =>
        Constraint.mk (⟨false, c.map Prod.snd, 0⟩ : PackedRel) (c.map Prod.fst)) =
      CNF.vars (φ.hard.filter fun c => !c.isEmpty) := by
    simp only [CSP.vars, CNF.vars, List.flatMap_map, List.flatten_eq_flatMap,
      List.map_flatMap, id_eq]
  have hsoft :
      CSP.vars ((φ.soft.filter fun cw => !cw.1.isEmpty).map fun cw =>
        Constraint.mk (⟨true, cw.1.map Prod.snd,
          (maxSATNumVars φ + 1) * min ((φ.vars.length + 1) ^ d) cw.2⟩ : PackedRel)
          (cw.1.map Prod.fst)) =
      CNF.vars (φ.softClauses.filter fun c => !c.isEmpty) := by
    simp only [CSP.vars, CNF.vars, Cslib.Logic.PL.MaxSAT.softClauses, List.filter_map,
      List.flatMap_map, Function.comp_def, List.flatten_eq_flatMap, List.map_flatMap, id_eq]
  change CSP.vars (_ ++ _) = _
  rw [CSP.vars, List.flatMap_append]
  exact congrArg₂ (· ++ ·) (hhard.trans (vars_filter_nonEmpty_cnf φ.hard))
    (hsoft.trans (vars_filter_nonEmpty_cnf φ.softClauses))

private theorem scope_length_toPackedCSP {d k : ℕ} {φ : Cslib.Logic.PL.MaxSAT ℕ}
    (hh : ∀ c ∈ φ.hard, c.length ≤ k) (hs : ∀ cw ∈ φ.soft, cw.1.length ≤ k) :
    ∀ c ∈ toPackedCSP d φ, 1 ≤ c.scope.length ∧ c.scope.length ≤ k := by
  intro c hc
  simp only [toPackedCSP, List.mem_append, List.mem_map, List.mem_filter,
    Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff] at hc
  rcases hc with ⟨cl, ⟨hcl, hne⟩, rfl⟩ | ⟨cw, ⟨hcw, hne⟩, rfl⟩
  · simpa only [List.length_map] using ⟨Nat.succ_le_of_lt (List.length_pos_iff.mpr hne), hh cl hcl⟩
  · simpa only [List.length_map] using ⟨Nat.succ_le_of_lt (List.length_pos_iff.mpr hne), hs cw hcw⟩

private theorem size_packedRelWeight_toPackedCSP (d : ℕ) (φ : Cslib.Logic.PL.MaxSAT ℕ) :
    ∀ c ∈ toPackedCSP d φ, ∀ w : List Bool, w.length = c.scope.length →
      (packedRelWeight c.rel w).size ≤ ((toPackedCSP d φ).vars.length + 1) ^ (d + 2) := by
  intro c hc w _
  have hlen : c.scope.length ≤ φ.vars.length := by
    rw [← vars_toPackedCSP d φ, CSP.vars, List.length_flatMap]
    exact List.le_sum_of_mem (List.mem_map_of_mem hc)
  rw [vars_toPackedCSP]
  set N := φ.vars.length
  have h1 : 1 ≤ (N + 1) ^ (d + 2) := Nat.one_le_pow _ _ (by omega)
  simp only [toPackedCSP, List.mem_append, List.mem_map, List.mem_filter] at hc
  rcases hc with ⟨cl, _, rfl⟩ | ⟨cw, ⟨_, hne⟩, rfl⟩
  · simp only [packedRelWeight, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp [h1]
  · simp only [packedRelWeight, ↓reduceIte]
    split_ifs
    · have hNpos : 1 ≤ N := by
        have : 0 < cw.1.length := List.length_pos_iff.mpr
          (List.isEmpty_eq_false_iff.mp (by simpa using hne))
        simp only [List.length_map] at hlen
        omega
      have hnum : maxSATNumVars φ ≤ N := maxSATNumVars_eq φ ▸ List.toFinset_card_le φ.vars
      have hshift : (maxSATNumVars φ + 1) * min ((N + 1) ^ d) cw.2 ≤ (N + 1) ^ (d + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul (by omega) (Nat.min_le_left _ _)
      have hsize := Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2)
        (Nat.lt_succ_self ((maxSATNumVars φ + 1) * min ((N + 1) ^ d) cw.2)))
      have hpow : 1 ≤ (N + 1) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ']
      nlinarith
    · simpa only [Nat.size_one] using h1

private theorem partitionFunction_toPackedCSP {d : ℕ} {φ : Cslib.Logic.PL.MaxSAT ℕ}
    (hneHard : φ.hard.any List.isEmpty = false)
    (hw : ∀ cw ∈ φ.soft, cw.1 ≠ [] → cw.2 ≤ (φ.vars.length + 1) ^ d) :
    (toPackedCSP d φ).partitionFunction packedRelWeight =
      packedWeightOn φ.vars.toFinset (2 ^ (maxSATNumVars φ + 1)) φ := by
  have hhardFilter : φ.hard.filter (fun c => !c.isEmpty) = φ.hard :=
    List.filter_eq_self.mpr fun c hc => by simp [List.any_eq_false.mp hneHard c hc]
  have hwt : ∀ σ : ℕ → Bool,
      (toPackedCSP d φ).weight packedRelWeight σ =
        if φ.hard.eval σ = true then
          (φ.soft.map fun cw => if cw.1.eval σ then (2 ^ (maxSATNumVars φ + 1)) ^ cw.2 else 1).prod
        else 0 := fun σ => by
    rw [toPackedCSP, CSP.weight_append, hhardFilter]
    have hcl (c : Clause ℕ) :
        MaxCSP.clauseSem (c.map Prod.snd) ((c.map Prod.fst).map σ) = c.eval σ :=
      Constraint.eval_ofClause σ c
    have hhard : CSP.weight packedRelWeight
        (φ.hard.map fun c => Constraint.mk (⟨false, c.map Prod.snd, 0⟩ : PackedRel)
          (c.map Prod.fst)) σ = if φ.hard.eval σ = true then 1 else 0 := by
      rw [CSP.weight, List.map_map,
        List.map_congr_left (g := fun c : Clause ℕ => if c.eval σ = true then 1 else 0)
          fun c _ => by
            simp only [Function.comp_apply, packedRelWeight, Bool.false_eq_true, ↓reduceIte, hcl],
        List.prod_map_boole]
      exact if_congr (by simp [CNF.eval, List.all_eq_true]) rfl rfl
    have hsoft : CSP.weight packedRelWeight
        ((φ.soft.filter fun cw => !cw.1.isEmpty).map fun cw =>
          Constraint.mk (⟨true, cw.1.map Prod.snd,
            (maxSATNumVars φ + 1) * min ((φ.vars.length + 1) ^ d) cw.2⟩ : PackedRel)
            (cw.1.map Prod.fst)) σ =
        (φ.soft.map fun cw =>
          if cw.1.eval σ then (2 ^ (maxSATNumVars φ + 1)) ^ cw.2 else 1).prod := by
      rw [CSP.weight, List.map_map, prod_soft_pow]
      change _ = (2 ^ (maxSATNumVars φ + 1)) ^ φ.satisfiedWeight σ
      rw [satisfiedWeight_eq_filter_nonEmpty,
        ← prod_soft_pow (2 ^ (maxSATNumVars φ + 1)) (φ.soft.filter fun cw => !cw.1.isEmpty) σ]
      refine congrArg List.prod (List.map_congr_left fun cw hcw => ?_)
      obtain ⟨hmem, hne⟩ := List.mem_filter.mp hcw
      have hmin : min ((φ.vars.length + 1) ^ d) cw.2 = cw.2 :=
        Nat.min_eq_right (hw cw hmem (List.isEmpty_eq_false_iff.mp (by simpa using hne)))
      simp only [Function.comp_apply, packedRelWeight, ↓reduceIte, hcl, hmin, pow_mul]
    rw [hhard, hsoft]
    split_ifs <;> simp
  rw [CSP.partitionFunction_eq_partitionFunctionOn, vars_toPackedCSP, CSP.partitionFunctionOn,
    packedWeightOn]
  exact Finset.sum_congr rfl fun σ _ => hwt _

/-! ### Polynomial-time compilation and decoding -/

private def clampedSoftWeight (d : ℕ) (φ : Cslib.Logic.PL.MaxSAT ℕ) : ℕ :=
  ((φ.soft.filter fun cw => !cw.1.isEmpty).map fun cw => min ((φ.vars.length + 1) ^ d) cw.2).sum

private theorem clampedSoftWeight_eq {d : ℕ} {φ : Cslib.Logic.PL.MaxSAT ℕ}
    (hw : ∀ cw ∈ φ.soft, cw.1 ≠ [] → cw.2 ≤ (φ.vars.length + 1) ^ d) :
    clampedSoftWeight d φ = nonEmptySoftWeight φ := by
  unfold clampedSoftWeight nonEmptySoftWeight
  congr 1
  refine List.map_congr_left fun cw hcw => ?_
  obtain ⟨hmem, hne⟩ := List.mem_filter.mp hcw
  exact Nat.min_eq_right (hw cw hmem (List.isEmpty_eq_false_iff.mp (by simpa using hne)))

private def packedDigit (n q z : ℕ) : ℕ :=
  z / (2 ^ (n + 1)) ^ q % 2 ^ (n + 1)

private def decodeOccHistogram (d : ℕ) (φ : Cslib.Logic.PL.MaxSAT ℕ) (z : ℕ) : List ℕ :=
  let z' := if φ.hard.any List.isEmpty then 0 else z
  (List.range (clampedSoftWeight d φ + 1)).map fun q => packedDigit (maxSATNumVars φ) q z'

private def maxPosIdx (counts : List ℕ) : Option ℕ :=
  ((counts.zipIdx.filter fun p => decide (0 < p.1)).reverse.head?).map Prod.snd

private theorem maxPosIdx_append_singleton (l : List ℕ) (v : ℕ) :
    maxPosIdx (l ++ [v]) = if 0 < v then some l.length else maxPosIdx l := by
  simp only [maxPosIdx, List.zipIdx_append, List.zipIdx_singleton, List.filter_append,
    List.filter_cons, List.filter_nil, List.reverse_append, decide_eq_true_eq]
  split_ifs <;> simp

private theorem maxPosIdx_map_range_eq_none_iff (n : ℕ) (f : ℕ → ℕ) :
    maxPosIdx ((List.range n).map f) = none ↔ ∀ q < n, f q = 0 := by
  induction n with
  | zero => simp [maxPosIdx]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, maxPosIdx_append_singleton,
      List.length_map, List.length_range]
    split_ifs with h
    · exact ⟨False.elim, fun hall => absurd (hall n (Nat.lt_succ_self n)) h.ne'⟩
    · rw [ih]
      exact ⟨fun hall q hq => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | rfl
        · exact hall q hlt
        · omega, fun hall q hq => hall q (Nat.lt_succ_of_lt hq)⟩

private theorem maxPosIdx_map_range_eq_some_iff (n : ℕ) (f : ℕ → ℕ) (m : ℕ) :
    maxPosIdx ((List.range n).map f) = some m ↔
      m < n ∧ 0 < f m ∧ ∀ q, m < q → q < n → f q = 0 := by
  induction n with
  | zero => simp [maxPosIdx]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, maxPosIdx_append_singleton,
      List.length_map, List.length_range]
    split_ifs with h
    · simp only [Option.some.injEq]
      refine ⟨by rintro rfl; exact ⟨Nat.lt_succ_self n, h, fun q h1 h2 => by omega⟩, ?_⟩
      rintro ⟨hm, _, hmax⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact absurd (hmax n hlt (Nat.lt_succ_self n)) h.ne'
      · rfl
    · rw [ih]
      refine ⟨fun ⟨hm, hpos, hmax⟩ => ⟨Nat.lt_succ_of_lt hm, hpos, fun q h1 h2 => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | rfl
        · exact hmax q h1 hlt
        · omega⟩, fun ⟨hm, hpos, hmax⟩ => ⟨by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
          · exact hlt
          · omega, hpos, fun q h1 h2 => hmax q h1 (Nat.lt_succ_of_lt h2)⟩⟩

private theorem maxPosIdx_occHistogram_eq (φ : Cslib.Logic.PL.MaxSAT ℕ) :
    (maxPosIdx (occHistogram φ)).elim ⊥ (fun m => (m : WithBot ℕ)) = φ.maxSatisfiedWeight := by
  have hpos_iff (q : ℕ) :
      0 < exactCountOn φ.vars.toFinset φ q ↔
        ∃ σ : ℕ → Bool, φ.feasible σ ∧ φ.satisfiedWeight σ = q := by
    rw [exactCountOn, Finset.card_pos]
    constructor
    · rintro ⟨σ, hσ⟩
      obtain ⟨_, hfeas, hwt⟩ := Finset.mem_filter.mp hσ
      exact ⟨fun v => if h : v ∈ φ.vars.toFinset then σ ⟨v, h⟩ else false, hfeas, hwt⟩
    · rintro ⟨σ, hfeas, hwt⟩
      let τ : φ.vars.toFinset → Bool := fun v => σ v.val
      have hagree : ∀ v ∈ φ.vars,
          (fun v => if h : v ∈ φ.vars.toFinset then τ ⟨v, h⟩ else false) v = σ v := fun v hv => by
        simp [τ, List.mem_toFinset.mpr hv]
      exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Cslib.Logic.PL.MaxSAT.feasible_congr hagree).mpr hfeas,
        (Cslib.Logic.PL.MaxSAT.satisfiedWeight_congr hagree).trans hwt⟩⟩
  cases hm : maxPosIdx (occHistogram φ) with
  | none =>
    simp only [Option.elim_none]
    symm
    rw [Cslib.Logic.PL.MaxSAT.maxSatisfiedWeight_eq_bot_iff]
    rintro ⟨σ, hσ⟩
    have hzero := (maxPosIdx_map_range_eq_none_iff _ _).mp hm (φ.satisfiedWeight σ)
      (Nat.lt_succ_of_le (satisfiedWeight_le_nonEmptySoftWeight φ σ))
    have hpos := (hpos_iff (φ.satisfiedWeight σ)).mpr ⟨σ, hσ, rfl⟩
    omega
  | some m =>
    simp only [Option.elim_some]
    symm
    obtain ⟨_, hpos, hmax⟩ := (maxPosIdx_map_range_eq_some_iff _ _ m).mp hm
    refine (Cslib.Logic.PL.MaxSAT.maxSatisfiedWeight_eq_coe_iff (t := m)).mpr
      ⟨(hpos_iff m).mp hpos, fun σ hσ => ?_⟩
    by_contra hgt
    have hzero := hmax (φ.satisfiedWeight σ) (by omega)
      (Nat.lt_succ_of_le (satisfiedWeight_le_nonEmptySoftWeight φ σ))
    have hpos' := (hpos_iff (φ.satisfiedWeight σ)).mpr ⟨σ, hσ, rfl⟩
    omega

private theorem optFromMaxSat_eq (φ : Cslib.Logic.PL.MaxSAT ℕ) :
    ((maxPosIdx (occHistogram φ)).map fun m => φ.totalWeight - m).elim ⊤
      (fun k => (k : WithTop ℕ)) = φ.optimum := by
  have hms := maxPosIdx_occHistogram_eq φ
  cases hm : maxPosIdx (occHistogram φ) with
  | none =>
    rw [hm, Option.elim_none] at hms
    have hunsat : ¬ φ.hard.Satisfiable :=
      (Cslib.Logic.PL.MaxSAT.maxSatisfiedWeight_eq_bot_iff φ).mp hms.symm
    simpa [Option.map_none] using (Cslib.Logic.PL.MaxSAT.optimum_eq_top_iff φ).mpr hunsat |>.symm
  | some m =>
    rw [hm, Option.elim_some] at hms
    have hsat : φ.hard.Satisfiable :=
      not_not.mp ((Cslib.Logic.PL.MaxSAT.maxSatisfiedWeight_eq_bot_iff φ).not.mp (by
        rw [← hms]; exact WithBot.coe_ne_bot))
    obtain ⟨opt, maxSat, hopt, hmax, hsum⟩ :=
      Cslib.Logic.PL.MaxSAT.optimum_add_maxSatisfiedWeight hsat
    have hmEq : m = maxSat := WithBot.coe_injective (hms.trans hmax)
    rw [hopt, Option.map_some, Option.elim_some]
    exact congrArg ((↑) : ℕ → WithTop ℕ) (by omega)

private theorem packedRelWeight_polyTime (w : List Bool) :
    ComputableInPolyTime (fun R : PackedRel => packedRelWeight R w) encPackedRel encNat := by
  have _ : ComputableInPolyTime (fun _ : PackedRel => w) encPackedRel (encList encBool) := const w
  have _ : ComputableInPolyTime (fun p : Bool × Bool => p.1 == p.2)
      (encProd encBool encBool) encBool := of_finite _
  polytime [packedRelWeight, MaxCSP.clauseSem]

@[local fun_prop]
private theorem maxSATAllClauses_polyTime :
    ComputableInPolyTime (fun φ : Cslib.Logic.PL.MaxSAT ℕ => φ.hard ++ φ.softClauses)
      encWeightedMaxSAT encCNF := by
  polytime [Cslib.Logic.PL.MaxSAT.softClauses]

@[local fun_prop]
private theorem maxSATVarsLen_polyTime :
    ComputableInPolyTime (fun φ : Cslib.Logic.PL.MaxSAT ℕ => φ.vars.length)
      encWeightedMaxSAT encUnary := by
  have hvars : ComputableInPolyTime (fun φ : Cslib.Logic.PL.MaxSAT ℕ => φ.vars)
      encWeightedMaxSAT (encList encNat) := by
    refine ((CNF.computableInPolyTime_vars encNat).comp maxSATAllClauses_polyTime).of_enc_eq
      fun φ => ?_
    simp only [Function.comp_apply, CNF.vars, Cslib.Logic.PL.MaxSAT.vars, List.flatten_append,
      List.map_append]
  exact (length_list encNat).comp hvars

@[local fun_prop]
private theorem maxSATNumVars_polyTime :
    ComputableInPolyTime maxSATNumVars encWeightedMaxSAT encUnary :=
  (CNF.computableInPolyTime_numVars encNat).comp maxSATAllClauses_polyTime

@[local fun_prop]
private theorem maxSATCap_polyTime {α : Type} {enc : α ↪ List Bool}
    {φ : α → Cslib.Logic.PL.MaxSAT ℕ} (hφ : ComputableInPolyTime φ enc encWeightedMaxSAT) (d : ℕ) :
    ComputableInPolyTime (fun a => ((φ a).vars.length + 1) ^ d) enc encUnary := by
  have _ := maxSATVarsLen_polyTime.comp hφ
  have _ := unary_pow d
  polytime

private theorem toPackedCSP_polyTime (d : ℕ) :
    ComputableInPolyTime (toPackedCSP d) encWeightedMaxSAT (encCSP encPackedRel encNat) := by
  polytime [toPackedCSP]

@[local fun_prop]
private theorem clampedSoftWeight_polyTime (d : ℕ) :
    ComputableInPolyTime (clampedSoftWeight d) encWeightedMaxSAT encUnary := by
  have _ := unary_sum
  polytime [clampedSoftWeight]

@[local fun_prop]
private theorem packedDigit_polyTime {α : Type} {enc : α ↪ List Bool} {n q z : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hz : ComputableInPolyTime z enc encNat) :
    ComputableInPolyTime (fun a => packedDigit (n a) (q a) (z a)) enc encNat := by
  have heq : (fun a => packedDigit (n a) (q a) (z a)) =
      fun a => (z a >>> ((n a + 1) * q a)) % 2 ^ (n a + 1) := by
    funext a
    simp only [packedDigit, Nat.shiftRight_eq_div_pow, pow_mul]
  rw [heq]
  have _ := binary_shiftRight' (input := enc) hz
    (binary_mul' (unary_to_binary.comp (unary_add' hn (const 1))) hq)
  polytime

private theorem decodeOccHistogram_polyTime (d : ℕ) :
    ComputableInPolyTime (fun p : Cslib.Logic.PL.MaxSAT ℕ × ℕ => decodeOccHistogram d p.1 p.2)
      (encProd encWeightedMaxSAT encNat) (encList encNat) := by
  have _ := range_binary
  polytime [decodeOccHistogram]

@[local fun_prop]
private theorem maxPosIdx_polyTime :
    ComputableInPolyTime maxPosIdx (encList encNat) (encSilentOption encNat) := by
  have _ := binary_pos
  have _ := unary_to_binary
  polytime [maxPosIdx]

/-! ### Native single-call weighted MAX-SAT algorithms -/

private def rawPacked (k d : ℕ) (φ : Cslib.Logic.PL.MaxSAT ℕ) : ℕ :=
  BinaryWeightedCounting.count k (3 * 2 ^ (max k 4) + 1) (d + 3) packedRelWeight
    (toPackedCSP d φ)

private noncomputable def rawPackedCertificate (k d : ℕ) :
    NativeCertificate (rawPacked k d) encWeightedMaxSAT encNat :=
  ((BinaryWeightedCounting.certificate encPackedRel k (3 * 2 ^ (max k 4) + 1) (d + 3)
    packedRelWeight fun w _ => packedRelWeight_polyTime w).comp
      (NativeCertificate.ofPolyTime (toPackedCSP_polyTime d))).congr fun _ => rfl

private theorem rawPackedCertificate_factor (k d : ℕ) :
    ∃ A : ℕ, (rawPackedCertificate k d).FactorTimePolySpace
      (fun φ => 2 ^ (A * (φ.vars.length + 1) / Nat.sqrt (Nat.log 2 (φ.vars.length + 2)))) := by
  obtain ⟨A, C, e, hbound⟩ := BinaryWeightedCounting.certificate_bound encPackedRel k
    (3 * 2 ^ (max k 4) + 1) (d + 3) packedRelWeight (fun w _ => packedRelWeight_polyTime w)
  have hbase : (BinaryWeightedCounting.certificate encPackedRel k (3 * 2 ^ (max k 4) + 1) (d + 3)
      packedRelWeight fun w _ => packedRelWeight_polyTime w).FactorTimePolySpace
      (fun F => 2 ^ (A * (F.vars.length + 1) / Nat.sqrt (Nat.log 2 (F.vars.length + 2)))) := by
    refine ⟨C, e, fun F => ⟨?_, (hbound F).2⟩⟩
    simpa only [mul_assoc, mul_comm, mul_left_comm] using (hbound F).1
  refine ⟨A, ?_⟩
  have hcomp := (hbase.comp_polyPre (toPackedCSP_polyTime d) fun _ => Nat.one_le_two_pow).congr
    (f' := rawPacked k d) fun _ => rfl
  simpa only [rawPackedCertificate, vars_toPackedCSP] using hcomp

private theorem decodeOccHistogram_rawPacked_eq {k d : ℕ} {φ : Cslib.Logic.PL.MaxSAT ℕ}
    (hh : ∀ c ∈ φ.hard, c.length ≤ k) (hs : ∀ cw ∈ φ.soft, cw.1.length ≤ k)
    (hw : ∀ cw ∈ φ.soft, cw.1 ≠ [] → cw.2 ≤ (φ.vars.length + 1) ^ d) :
    decodeOccHistogram d φ (rawPacked k d φ) = occHistogram φ := by
  unfold decodeOccHistogram occHistogram
  rw [clampedSoftWeight_eq hw]
  refine List.map_congr_left fun q _ => ?_
  by_cases hempty : φ.hard.any List.isEmpty = true
  · simp only [hempty, ↓reduceIte, packedDigit, Nat.zero_div, Nat.zero_mod]
    obtain ⟨c, hc, hcEmpty⟩ := List.any_eq_true.mp hempty
    have hnil : c = [] := List.isEmpty_iff.mp hcEmpty
    rw [eq_comm, exactCountOn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ h
    have hfalse := (CNF.eval_eq_true_iff _ φ.hard).mp h.1 c hc
    rw [hnil, Clause.eval_nil] at hfalse
    exact Bool.noConfusion hfalse
  · have hneHard : φ.hard.any List.isEmpty = false := Bool.eq_false_iff.mpr hempty
    have hcount : rawPacked k d φ =
        packedWeightOn φ.vars.toFinset (2 ^ (maxSATNumVars φ + 1)) φ := by
      unfold rawPacked
      rw [BinaryWeightedCounting.count_eq (scope_length_toPackedCSP hh hs)
        (binaryTableBound_cspNetwork_le (d + 2) (scope_length_toPackedCSP hh hs)
          (size_packedRelWeight_toPackedCSP d φ))]
      exact partitionFunction_toPackedCSP hneHard hw
    simp only [hempty, packedDigit, hcount, Bool.false_eq_true, ↓reduceIte]
    refine packedWeightOn_div_pow_mod φ.vars.toFinset ?_ φ q
    rw [maxSATNumVars_eq]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

private noncomputable def occHistogramCertificate (k d : ℕ) :
    NativeCertificate (fun φ => decodeOccHistogram d φ (rawPacked k d φ))
      encWeightedMaxSAT (encList encNat) :=
  (NativeCertificate.ofPolyTime (decodeOccHistogram_polyTime d)).comp
    ((NativeCertificate.ofPolyTime id').prod (rawPackedCertificate k d))

private theorem occHistogramCertificate_factor (k d : ℕ) :
    ∃ A : ℕ, (occHistogramCertificate k d).FactorTimePolySpace
      (fun φ => 2 ^ (A * (φ.vars.length + 1) / Nat.sqrt (Nat.log 2 (φ.vars.length + 2)))) := by
  obtain ⟨A, hraw⟩ := rawPackedCertificate_factor k d
  have hid := NativeCertificate.expTimePolySpace_ofPolyTime (id' (encIn := encWeightedMaxSAT))
    (fun φ => A * (φ.vars.length + 1) / Nat.sqrt (Nat.log 2 (φ.vars.length + 2)))
  exact ⟨A, (hid.prod_same hraw).comp_ofPolyTime (fun _ => Nat.one_le_two_pow)
    (decodeOccHistogram_polyTime d)⟩

/-- **Single-call native weighted partial MAX-SAT histogram:** for fixed clause width `k` and
polynomial weight degree `d`, one native machine computes `occHistogram φ` on every instance with
clause width at most `k` and non-empty soft clause weights at most `(φ.vars.length + 1) ^ d`, in
time `2 ^ O((N + 1) / √⌊log₂ (N + 2)⌋) * poly(L)` and polynomial space. -/
theorem exists_occHistogram_algorithm (k d : ℕ) :
    ∃ (alg : Cslib.Logic.PL.MaxSAT ℕ → List ℕ) (A e : ℕ),
      (∀ φ : Cslib.Logic.PL.MaxSAT ℕ,
        (∀ c ∈ φ.hard, c.length ≤ k) → (∀ cw ∈ φ.soft, cw.1.length ≤ k) →
        (∀ cw ∈ φ.soft, cw.1 ≠ [] → cw.2 ≤ (φ.vars.length + 1) ^ d) →
        alg φ = occHistogram φ) ∧
      ComputableInOWithOutput alg encWeightedMaxSAT (encList encNat)
        (fun φ => 2 ^ (A * (φ.vars.length + 1) / Nat.sqrt (Nat.log 2 (φ.vars.length + 2))) *
          ((encWeightedMaxSAT φ).length + 1) ^ e)
        (fun φ => ((encWeightedMaxSAT φ).length + 1) ^ e) := by
  obtain ⟨A, hfac⟩ := occHistogramCertificate_factor k d
  obtain ⟨e, hc⟩ := hfac.computableInO
  exact ⟨_, A, e, fun φ hh hs hw => decodeOccHistogram_rawPacked_eq hh hs hw, hc⟩

/-- **Bounded-occurrence variable-rate histogram:** when each variable occurs at most `Δ` times,
the occurrence exponent converts to the occurring variable count `φ.vars.toFinset.card`. The
machine and polynomial exponent are fixed before `Δ`. -/
theorem exists_occHistogram_algorithm_boundedDegree (k d : ℕ) :
    ∃ (alg : Cslib.Logic.PL.MaxSAT ℕ → List ℕ) (T S : Cslib.Logic.PL.MaxSAT ℕ → ℕ) (e : ℕ),
      (∀ φ : Cslib.Logic.PL.MaxSAT ℕ,
        (∀ c ∈ φ.hard, c.length ≤ k) → (∀ cw ∈ φ.soft, cw.1.length ≤ k) →
        (∀ cw ∈ φ.soft, cw.1 ≠ [] → cw.2 ≤ (φ.vars.length + 1) ^ d) →
        alg φ = occHistogram φ) ∧
      ComputableInOWithOutput alg encWeightedMaxSAT (encList encNat) T S ∧
      (∀ φ, S φ = ((encWeightedMaxSAT φ).length + 1) ^ e) ∧
      ∀ Δ : ℕ, ∃ A : ℕ, ∀ φ : Cslib.Logic.PL.MaxSAT ℕ, (∀ v, φ.vars.count v ≤ Δ) →
        T φ ≤ 2 ^ (A * (φ.vars.toFinset.card + 1) /
          Nat.sqrt (Nat.log 2 (φ.vars.toFinset.card + 2))) *
          ((encWeightedMaxSAT φ).length + 1) ^ e := by
  obtain ⟨alg, A, e, hcorrect, hc⟩ := exists_occHistogram_algorithm k d
  refine ⟨alg, _, _, e, hcorrect, hc, fun _ => rfl, fun Δ => ⟨A * (Δ + 1), fun φ hΔ => ?_⟩⟩
  have hn : φ.vars.toFinset.card ≤ φ.vars.length := List.toFinset_card_le φ.vars
  have hocc : φ.vars.length ≤ Δ * φ.vars.toFinset.card := by
    rw [← List.sum_toFinset_count_eq_length, mul_comm]
    exact Finset.sum_le_card_nsmul _ _ _ fun v _ => hΔ v
  have hnum : A * (φ.vars.length + 1) ≤ A * (Δ + 1) * (φ.vars.toFinset.card + 1) := by
    nlinarith
  have hden : Nat.sqrt (Nat.log 2 (φ.vars.toFinset.card + 2)) ≤
      Nat.sqrt (Nat.log 2 (φ.vars.length + 2)) :=
    Nat.sqrt_le_sqrt (Nat.log_mono_right (by omega))
  have hpos : 0 < Nat.sqrt (Nat.log 2 (φ.vars.toFinset.card + 2)) :=
    Nat.sqrt_pos.mpr (Nat.log_pos (by decide) (by omega))
  exact Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_div hnum hden hpos.ne'))

/-- **Single-call declared-variable weighted histogram:** for `F : DeclaredInstance` whose
occurring variables lie below `F.numVars`, one native machine computes `declaredHistogram F` in
time `2 ^ O((N + 1) / √⌊log₂ (N + 2)⌋) * poly(L)` and polynomial space, handling arbitrarily many
declared free variables without bounding `F.numVars` by `N`. -/
theorem exists_declaredHistogram_algorithm (k d : ℕ) :
    ∃ (alg : DeclaredInstance → List ℕ) (A e : ℕ),
      (∀ F : DeclaredInstance,
        (∀ v ∈ F.formula.vars, v < F.numVars) →
        (∀ c ∈ F.formula.hard, c.length ≤ k) → (∀ cw ∈ F.formula.soft, cw.1.length ≤ k) →
        (∀ cw ∈ F.formula.soft, cw.1 ≠ [] → cw.2 ≤ (F.formula.vars.length + 1) ^ d) →
        alg F = declaredHistogram F) ∧
      ComputableInOWithOutput alg encDeclaredInstance (encList encNat)
        (fun F => 2 ^ (A * (F.formula.vars.length + 1) /
          Nat.sqrt (Nat.log 2 (F.formula.vars.length + 2))) *
          ((encDeclaredInstance F).length + 1) ^ e)
        (fun F => ((encDeclaredInstance F).length + 1) ^ e) := by
  obtain ⟨A, hocc⟩ := occHistogramCertificate_factor k d
  have hpre := hocc.comp_polyPre (encDeclaredInstance_formula_polyTime id')
    fun _ => Nat.one_le_two_pow
  have hid := NativeCertificate.expTimePolySpace_ofPolyTime (id' (encIn := encDeclaredInstance))
    (fun F => A * (F.formula.vars.length + 1) / Nat.sqrt (Nat.log 2 (F.formula.vars.length + 2)))
  let scale : DeclaredInstance × List ℕ → List ℕ := fun p =>
    p.2.map fun cnt => 2 ^ (p.1.numVars - maxSATNumVars p.1.formula) * cnt
  have hscale : ComputableInPolyTime scale (encProd encDeclaredInstance (encList encNat))
      (encList encNat) := by polytime [scale]
  obtain ⟨e, hc⟩ := ((hid.prod_same hpre).comp_ofPolyTime (fun _ => Nat.one_le_two_pow) hscale)
    |>.computableInO
  refine ⟨_, A, e, fun F hvars hh hs hw => ?_, hc⟩
  change (decodeOccHistogram d F.formula (rawPacked k d F.formula)).map
    (fun cnt => 2 ^ (F.numVars - maxSATNumVars F.formula) * cnt) = declaredHistogram F
  rw [decodeOccHistogram_rawPacked_eq hh hs hw, occHistogram, declaredHistogram, List.map_map]
  have hsub : F.formula.vars.toFinset ⊆ Finset.range F.numVars := fun v hv =>
    Finset.mem_range.mpr (hvars v (List.mem_toFinset.mp hv))
  have hcard : (Finset.range F.numVars \ F.formula.vars.toFinset).card =
      F.numVars - maxSATNumVars F.formula := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, maxSATNumVars_eq]
  refine List.map_congr_left fun q _ => ?_
  rw [Function.comp_apply, exactCountOn_of_subset Finset.Subset.rfl hsub q, hcard]

/-- **Single-call native exact maximum satisfied weight:** computes
`Cslib.Logic.PL.MaxSAT.maxSatisfiedWeight` (returning `none` for `⊥` and `some m` for `↑m`) in one
partition-function call at the contraction rate and polynomial space. -/
theorem exists_maxSatisfiedWeight_algorithm (k d : ℕ) :
    ∃ (alg : Cslib.Logic.PL.MaxSAT ℕ → Option ℕ) (A e : ℕ),
      (∀ φ : Cslib.Logic.PL.MaxSAT ℕ,
        (∀ c ∈ φ.hard, c.length ≤ k) → (∀ cw ∈ φ.soft, cw.1.length ≤ k) →
        (∀ cw ∈ φ.soft, cw.1 ≠ [] → cw.2 ≤ (φ.vars.length + 1) ^ d) →
        (alg φ).elim ⊥ (fun m => (m : WithBot ℕ)) = φ.maxSatisfiedWeight) ∧
      ComputableInOWithOutput alg encWeightedMaxSAT (encSilentOption encNat)
        (fun φ => 2 ^ (A * (φ.vars.length + 1) / Nat.sqrt (Nat.log 2 (φ.vars.length + 2))) *
          ((encWeightedMaxSAT φ).length + 1) ^ e)
        (fun φ => ((encWeightedMaxSAT φ).length + 1) ^ e) := by
  obtain ⟨A, hocc⟩ := occHistogramCertificate_factor k d
  obtain ⟨e, hc⟩ := (hocc.comp_ofPolyTime (fun _ => Nat.one_le_two_pow) maxPosIdx_polyTime)
    |>.computableInO
  refine ⟨_, A, e, fun φ hh hs hw => ?_, hc⟩
  change (maxPosIdx (decodeOccHistogram d φ (rawPacked k d φ))).elim ⊥ (fun m => (m : WithBot ℕ)) =
    φ.maxSatisfiedWeight
  rw [decodeOccHistogram_rawPacked_eq hh hs hw, maxPosIdx_occHistogram_eq]

/-- **Single-call native exact weighted partial MAX-SAT optimum:** computes
`Cslib.Logic.PL.MaxSAT.optimum` (returning `none` for `⊤` and `some c` for `↑c`, including the
cost of arbitrary-weight empty soft clauses) in one partition-function call at the contraction
rate and polynomial space. -/
theorem exists_optimum_algorithm (k d : ℕ) :
    ∃ (alg : Cslib.Logic.PL.MaxSAT ℕ → Option ℕ) (A e : ℕ),
      (∀ φ : Cslib.Logic.PL.MaxSAT ℕ,
        (∀ c ∈ φ.hard, c.length ≤ k) → (∀ cw ∈ φ.soft, cw.1.length ≤ k) →
        (∀ cw ∈ φ.soft, cw.1 ≠ [] → cw.2 ≤ (φ.vars.length + 1) ^ d) →
        (alg φ).elim ⊤ (fun c => (c : WithTop ℕ)) = φ.optimum) ∧
      ComputableInOWithOutput alg encWeightedMaxSAT (encSilentOption encNat)
        (fun φ => 2 ^ (A * (φ.vars.length + 1) / Nat.sqrt (Nat.log 2 (φ.vars.length + 2))) *
          ((encWeightedMaxSAT φ).length + 1) ^ e)
        (fun φ => ((encWeightedMaxSAT φ).length + 1) ^ e) := by
  obtain ⟨A, hocc⟩ := occHistogramCertificate_factor k d
  have hid := NativeCertificate.expTimePolySpace_ofPolyTime (id' (encIn := encWeightedMaxSAT))
    (fun φ => A * (φ.vars.length + 1) / Nat.sqrt (Nat.log 2 (φ.vars.length + 2)))
  let post : Cslib.Logic.PL.MaxSAT ℕ × List ℕ → Option ℕ := fun p =>
    (maxPosIdx p.2).map fun m => p.1.totalWeight - m
  have hpost : ComputableInPolyTime post (encProd encWeightedMaxSAT (encList encNat))
      (encSilentOption encNat) := by
    have _ := binary_sum
    polytime [post, Cslib.Logic.PL.MaxSAT.totalWeight]
  obtain ⟨e, hc⟩ := ((hid.prod_same hocc).comp_ofPolyTime (fun _ => Nat.one_le_two_pow) hpost)
    |>.computableInO
  refine ⟨_, A, e, fun φ hh hs hw => ?_, hc⟩
  change ((maxPosIdx (decodeOccHistogram d φ (rawPacked k d φ))).map
    fun m => φ.totalWeight - m).elim ⊤ (fun c => (c : WithTop ℕ)) = φ.optimum
  rw [decodeOccHistogram_rawPacked_eq hh hs hw, optFromMaxSat_eq]

/-! ### Checked boundary witnesses -/

-- Weighted partial instance with a hard clause `x₀ ∨ x₁`, varying soft weights (`2`, `1`),
-- a repeated clause, a zero weight, a repeated variable `x₀ ∨ ¬x₀`, an empty soft clause of
-- weight `10`, and one declared free variable `x₂` (`numVars = 3`, occurring variables `{0, 1}`).
-- Feasible assignments on `{0, 1}` achieve weights `4, 1, 4`, giving histogram `[0, 1, 0, 0, 2]`,
-- declared histogram `[0, 2, 0, 0, 4]`, `maxSatisfiedWeight = some 4`, and `optimum = some 10`.
private def witnessWeighted : Cslib.Logic.PL.MaxSAT ℕ where
  hard := [[(0, true), (1, true)]]
  soft := [([(0, true)], 2), ([(0, true)], 1), ([(1, false)], 0),
    ([(0, true), (0, false)], 1), ([], 10)]

private example :
    occHistogram witnessWeighted = [0, 1, 0, 0, 2] ∧
    declaredHistogram ⟨3, witnessWeighted⟩ = [0, 2, 0, 0, 4] ∧
    (toPackedCSP 1 witnessWeighted).partitionFunction packedRelWeight = 2 * 8 ^ 4 + 8 ^ 1 ∧
    maxPosIdx (occHistogram witnessWeighted) = some 4 ∧
    (maxPosIdx (occHistogram witnessWeighted)).map (fun m => witnessWeighted.totalWeight - m) =
      some 10 := by
  decide

-- Empty hard clause (infeasible), contradictory non-empty hard clauses (infeasible), and
-- empty formula with declared free variables.
private def witnessEmptyHard : Cslib.Logic.PL.MaxSAT ℕ where
  hard := [[]]
  soft := [([(0, true)], 1)]

private def witnessUnsatHard : Cslib.Logic.PL.MaxSAT ℕ where
  hard := [[(0, true)], [(0, false)]]
  soft := [([(0, true)], 1)]

private example :
    occHistogram witnessEmptyHard = [0, 0] ∧
    maxPosIdx (occHistogram witnessEmptyHard) = none ∧
    occHistogram witnessUnsatHard = [0, 0] ∧
    (toPackedCSP 0 witnessUnsatHard).partitionFunction packedRelWeight = 0 ∧
    maxPosIdx (occHistogram witnessUnsatHard) = none ∧
    occHistogram ⟨[], []⟩ = [1] ∧
    declaredHistogram ⟨3, ⟨[], []⟩⟩ = [8] ∧
    (toPackedCSP 0 ⟨[], []⟩).partitionFunction packedRelWeight = 1 := by
  decide

end Cslib.Complexity.MaxSAT.Weighted
