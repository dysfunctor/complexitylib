/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Logics.Propositional.PropositionEncoding
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Length
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SumRing

/-!
# Compound Prediction Market Order Matching and `coNP`-Completeness

This module formalizes compound conditional securities, indivisible and divisible order matching,
the linear-programming and small-support Farkas dual characterizations, and the native
`coNP`-completeness of divisible compound order matching from
[PennockSami2007, §26.3-§26.3.1, pp. 658-661].

## Model and conventions

Base events are indexed by natural numbers (`ℕ`), so a state of the world is a Boolean assignment
`ω : ℕ → Bool`. Two formula representations are supported:

1. **General Boolean-formula orders (`FormulaCompoundOrder`, `encFormulaOrderList`)**: each
   conditional security `S_{φ|ψ}` specifies arbitrary propositional formulas
   `φ, ψ : Cslib.Logic.PL.Proposition ℕ` (encoded in RPN by `Cslib.Logic.PL.encProposition`, with
   `⊤ := Proposition.imp .falsum .falsum` representing unconditional orders), matching the general
   Boolean-formula model of [PennockSami2007, §26.3-§26.3.1, pp. 658-661].
2. **CNF specialization (`CompoundOrder`, `encOrderList`)**: each conditional security restricts
   `φ, ψ : Cslib.Logic.PL.CNF ℕ` (encoded by `Cslib.Complexity.encCNF`, with `[] : CNF ℕ`
   representing `⊤`), embedding into `FormulaCompoundOrder` in polynomial time via
   `Cslib.Logic.PL.cnfToProposition` and `FormulaCompoundOrder.ofCompoundOrder`.

In both models, each order carries a rational quantity `q : ℚ` (`q > 0` for a buy order, `q < 0`
for a sell order; `q = 0` orders carry zero traded shares and cannot witness a match) and an
unconstrained rational unit limit price `p : ℚ`. Economically rational orders on a `[0, 1]`-paying
binary security satisfy `p ∈ [0, 1]`; keeping `p : ℚ` unconstrained makes the payoff formula,
LP/Farkas dual characterizations, and `coNP` upper bound strictly more general (even though orders
with `p ∉ [0, 1]` can yield guaranteed auctioneer surplus regardless of state), while the `UNSAT`
hardness reduction emits only orders with `q = 1 ≠ 0` and `p = 1 / 2 ∈ [0, 1]`.

* **Order payoff** (`formulaOrderPayoff`, `orderPayoff`, §26.3.1.1, p. 659):
  `ϒ(ω) = q * 1_{ω ∈ ψ} * (1_{ω ∈ φ} - p)`.
* **Auctioneer surplus** (`formulaAuctioneerPayoff`, `auctioneerPayoff`, §26.3.1.2, p. 659):
  for acceptance fractions `α : Fin O.length → ℝ`,
  `ϒ_auc(ω) = ∑ i, -(α i) * orderPayoff O[i] ω`.
* **Indivisible and divisible matching** (`HasFormulaIndivisibleMatch` / `HasIndivisibleMatch`,
  Definition 26.3, p. 659; `HasFormulaDivisibleMatch` / `HasDivisibleMatch`, Definition 26.5,
  p. 660): whether there exist acceptance fractions `α` in `{0, 1}` (resp. `[0, 1]`) trading a
  strictly positive quantity on at least one order (`∃ i, 0 < α i * |O[i].quantity|`, so
  zero-quantity orders cannot witness a vacuous match) with `∀ ω, 0 ≤ auctioneerPayoff O α ω`.

## Theorem 26.6(i) and Theorem 26.6(ii)

* **Theorem 26.6(i) LP equivalence** (`hasFormulaDivisibleMatch_iff_exists_pos_sum`,
  `hasFormulaDivisibleMatch_iff_exists_unit_sum`, and their CNF specializations
  `hasDivisibleMatch_iff_exists_pos_sum`, `hasDivisibleMatch_iff_exists_unit_sum`):
  divisible matching holds iff the finite-variable linear program `0 ≤ α i ≤ 1`,
  `∀ ω, 0 ≤ auctioneerPayoff O α ω` attains strictly positive total traded volume
  `0 < ∑ i, α i * |O[i].quantity|` (equivalently `0 ≤ α`, `∑ i, α i * |O[i].quantity| = 1`,
  `∀ ω, ...`), where only assignments to the base variables occurring in `O` matter.
  With `O(log n)` base events and CNF formulas the problem is in `P`
  (`LogBoundedDivisibleOrderMatching_mem_P`, in `IndivisibleMatching`).
* **Small-support Farkas / Carathéodory characterization**
  (`not_hasFormulaDivisibleMatch_iff_exists_small_farkas`,
  `not_hasFormulaDivisibleMatch_iff_exists_small_subset`, and their CNF specializations): by
  Farkas' lemma (`Matrix.exists_prob_mulVec_le_zero_iff`) and sparse basic solutions
  (`Matrix.exists_int_nonneg_mulVec_eq_card_support_le`), infeasibility holds iff there exists a set
  `S` of **at most `O.length`** states (a fortiori `≤ O.length + 1`, [PennockSami2007, p. 661])
  admitting a nonnegative rational Farkas dual certificate `w : (ℕ → Bool) → ℚ` with
  `∀ i, O[i].quantity ≠ 0 → 0 < ∑ ω ∈ S, w ω * orderPayoff O[i] ω`.
* **Theorem 26.6(ii) native `coNP`-completeness** (`FormulaDivisibleOrderMatching_coNPComplete` for
  arbitrary `Proposition ℕ` formulas, and `DivisibleOrderMatching_coNPComplete` for `CNF ℕ`):
  - **Upper bound (`FormulaDivisibleOrderMatching_mem_coNP`, `DivisibleOrderMatching_mem_coNP`)**:
    clearing rational denominators order by order and applying
    `Matrix.exists_int_nonneg_mulVec_eq_card_support_le` yields a polynomial-bit-size integer
    Farkas certificate on at most `O.length` states, verified natively in polynomial time on
    multi-tape Turing machines via `Cslib.Complexity.mem_NP_of_check` using the single-pass RPN
    stack evaluator for `Proposition.eval` (`Cslib.Logic.PL.Proposition.computableInPolyTime_eval`).
  - **Lower bound (`FormulaDivisibleOrderMatching_coNPHard`, `DivisibleOrderMatching_coNPHard`)**:
    the single-order polynomial-time reduction `φ ↦ [⟨1, 1 / 2, φ, []⟩]` reduces `UNSAT` to
    `DivisibleOrderMatching`, and `FormulaCompoundOrder.ofCompoundOrder` reduces
    `DivisibleOrderMatching` to `FormulaDivisibleOrderMatching` [PennockSami2007, p. 661].

## Main definitions

* `Cslib.GameTheory.PredictionMarket.FormulaCompoundOrder`,
  `Cslib.GameTheory.PredictionMarket.encFormulaCompoundOrder`,
  `Cslib.GameTheory.PredictionMarket.encFormulaOrderList`: general Boolean-formula compound
  conditional orders over `Proposition ℕ` and their multi-tape TM binary encoding.
* `Cslib.GameTheory.PredictionMarket.formulaOrderPayoff`,
  `Cslib.GameTheory.PredictionMarket.formulaAuctioneerPayoff`,
  `Cslib.GameTheory.PredictionMarket.HasFormulaIndivisibleMatch`,
  `Cslib.GameTheory.PredictionMarket.HasFormulaDivisibleMatch`,
  `Cslib.GameTheory.PredictionMarket.HasFormulaDivisibleMatchOn`,
  `Cslib.GameTheory.PredictionMarket.FormulaDivisibleOrderMatching`: payoffs and matching problems
  for general Boolean-formula compound conditional orders.
* `Cslib.GameTheory.PredictionMarket.CompoundOrder`,
  `Cslib.GameTheory.PredictionMarket.encCompoundOrder`,
  `Cslib.GameTheory.PredictionMarket.encOrderList`,
  `Cslib.GameTheory.PredictionMarket.FormulaCompoundOrder.ofCompoundOrder`: CNF compound
  conditional orders, their binary encoding, and their semantics-preserving embedding into
  `FormulaCompoundOrder`.
* `Cslib.GameTheory.PredictionMarket.orderPayoff`,
  `Cslib.GameTheory.PredictionMarket.auctioneerPayoff`,
  `Cslib.GameTheory.PredictionMarket.HasIndivisibleMatch`,
  `Cslib.GameTheory.PredictionMarket.HasDivisibleMatch`,
  `Cslib.GameTheory.PredictionMarket.HasDivisibleMatchOn`,
  `Cslib.GameTheory.PredictionMarket.DivisibleOrderMatching`: CNF specialization of trader payoff,
  auctioneer surplus, and indivisible/divisible matching
  [PennockSami2007, Definitions 26.3 and 26.5, pp. 659-660].

## Main results

* `Cslib.GameTheory.PredictionMarket.hasFormulaDivisibleMatch_of_hasFormulaIndivisibleMatch`,
  `Cslib.GameTheory.PredictionMarket.hasDivisibleMatch_of_hasIndivisibleMatch`: every indivisible
  match is a divisible match.
* `Cslib.GameTheory.PredictionMarket.hasFormulaDivisibleMatch_iff_exists_pos_sum`,
  `Cslib.GameTheory.PredictionMarket.hasFormulaDivisibleMatch_iff_exists_unit_sum`,
  `Cslib.GameTheory.PredictionMarket.hasDivisibleMatch_iff_exists_pos_sum`,
  `Cslib.GameTheory.PredictionMarket.hasDivisibleMatch_iff_exists_unit_sum`: LP objective and
  simplex-normalized feasibility characterizations [PennockSami2007, Theorem 26.6(i), pp. 660-661].
* `Cslib.GameTheory.PredictionMarket.not_hasFormulaDivisibleMatch_iff_exists_small_farkas`,
  `Cslib.GameTheory.PredictionMarket.not_hasFormulaDivisibleMatch_iff_exists_small_subset`,
  `Cslib.GameTheory.PredictionMarket.not_hasDivisibleMatch_iff_exists_small_farkas`,
  `Cslib.GameTheory.PredictionMarket.not_hasDivisibleMatch_iff_exists_small_subset`: at most
  `O.length` (hence `≤ O.length + 1`) states certify infeasibility via a rational Farkas dual
  [PennockSami2007, Theorem 26.6(ii), p. 661].
* `Cslib.GameTheory.PredictionMarket.polyTimeReducible_DivisibleOrderMatching_Formula`,
  `Cslib.GameTheory.PredictionMarket.polyTimeReducible_UNSAT_FormulaDivisibleOrderMatching`,
  `Cslib.GameTheory.PredictionMarket.FormulaDivisibleOrderMatching_coNPHard`,
  `Cslib.GameTheory.PredictionMarket.FormulaDivisibleOrderMatching_mem_coNP`,
  `Cslib.GameTheory.PredictionMarket.FormulaDivisibleOrderMatching_coNPComplete`: native
  `coNP`-completeness of general Boolean-formula divisible compound order matching
  [PennockSami2007, Theorem 26.6(ii), pp. 660-661].
* `Cslib.GameTheory.PredictionMarket.polyTimeReducible_UNSAT_DivisibleOrderMatching`,
  `Cslib.GameTheory.PredictionMarket.DivisibleOrderMatching_coNPHard`,
  `Cslib.GameTheory.PredictionMarket.DivisibleOrderMatching_mem_coNP`,
  `Cslib.GameTheory.PredictionMarket.DivisibleOrderMatching_coNPComplete`: native
  `coNP`-completeness of the CNF specialization.

## References

* [D. M. Pennock, R. Sami, *Computational Aspects of Prediction Markets*, Chapter 26 of
  *Algorithmic Game Theory*, §26.3-§26.3.1, pp. 658-661][PennockSami2007]
-/

public section

open Finset Matrix Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

namespace Cslib.GameTheory.PredictionMarket

/-! ### General Boolean-formula compound conditional orders (§26.3.1, pp. 659-660) -/

/-- A general compound conditional order "`quantity` units of security `S_{event | condition}` at
unit limit price `price`" with arbitrary Boolean formulas `event, condition : Proposition ℕ`
[PennockSami2007, §26.3.1.1, p. 659]. Positive `quantity` represents a buy order and negative
`quantity` represents a sell order (`quantity = 0` carries zero traded shares and cannot witness a
match); `price : ℚ` is unconstrained (generalizing the economic `[0, 1]` range);
`condition = Proposition.imp .falsum .falsum` represents the unconditional tautology `⊤`. -/
@[ext]
structure FormulaCompoundOrder where
  /-- Signed order quantity `q` (`q > 0` buy, `q < 0` sell). -/
  quantity : ℚ
  /-- Signed rational unit limit price `p` (economically `p ∈ [0, 1]`). -/
  price : ℚ
  /-- Event formula `φ` paying `$1` when satisfied under `condition`. -/
  event : Proposition ℕ
  /-- Conditioning formula `ψ` (the order is cancelled and refunded if `ψ` is false). -/
  condition : Proposition ℕ
  deriving DecidableEq

/-- Framed `encRat` (quantity), framed `encRat` (price), framed `encProposition` (event), and
`encProposition` (condition), encoding `FormulaCompoundOrder`. -/
enc_structure encFormulaCompoundOrder : FormulaCompoundOrder where
  quantity : encRat,
  price : encRat,
  event : encProposition,
  condition : encProposition

attribute [fun_prop] encFormulaCompoundOrder_quantity_polyTime
  encFormulaCompoundOrder_price_polyTime encFormulaCompoundOrder_event_polyTime
  encFormulaCompoundOrder_condition_polyTime encFormulaCompoundOrder_mk_polyTime

/-- Encoded list of general Boolean-formula compound orders: `encList encFormulaCompoundOrder`. -/
abbrev encFormulaOrderList : List FormulaCompoundOrder ↪ List Bool :=
  encList encFormulaCompoundOrder

/-- Trader payoff `ϒ^ω = q · 1_{ω ∈ ψ} · (1_{ω ∈ φ} - p)` of general compound order `o` in state
`ω` [PennockSami2007, §26.3.1.1, p. 659]. -/
@[expose] noncomputable def formulaOrderPayoff (o : FormulaCompoundOrder) (ω : ℕ → Bool) : ℝ :=
  if o.condition.eval ω then
    (o.quantity : ℝ) * ((if o.event.eval ω then (1 : ℝ) else 0) - (o.price : ℝ))
  else 0

/-- Auctioneer payoff (surplus) `ϒ_auc^ω = ∑ i, -(α i) * ϒ_i^ω` under acceptance vector `α` in
state `ω` for general compound orders [PennockSami2007, §26.3.1.2, p. 659]. -/
@[expose] noncomputable def formulaAuctioneerPayoff (O : List FormulaCompoundOrder)
    (α : Fin O.length → ℝ) (ω : ℕ → Bool) : ℝ :=
  ∑ i : Fin O.length, -(α i) * formulaOrderPayoff O[i] ω

/-- **General indivisible matching problem** [PennockSami2007, Definition 26.3, p. 659]: there exist
`α_i ∈ {0, 1}` trading a strictly positive quantity on at least one order
(`∃ i, 0 < α i * |O[i].quantity|`) such that the auctioneer never loses money in any state `ω`. -/
@[expose] def HasFormulaIndivisibleMatch (O : List FormulaCompoundOrder) : Prop :=
  ∃ α : Fin O.length → ℝ, (∀ i, α i = 0 ∨ α i = 1) ∧
    (∃ i, 0 < α i * |(O[i].quantity : ℝ)|) ∧
    ∀ ω : ℕ → Bool, 0 ≤ formulaAuctioneerPayoff O α ω

/-- **General divisible matching problem** [PennockSami2007, Definition 26.5, p. 660]: there exist
`α_i ∈ [0, 1]` trading a strictly positive quantity on at least one order
(`∃ i, 0 < α i * |O[i].quantity|`) such that the auctioneer never loses money in any state `ω`. -/
@[expose] def HasFormulaDivisibleMatch (O : List FormulaCompoundOrder) : Prop :=
  ∃ α : Fin O.length → ℝ, (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧
    (∃ i, 0 < α i * |(O[i].quantity : ℝ)|) ∧
    ∀ ω : ℕ → Bool, 0 ≤ formulaAuctioneerPayoff O α ω

/-- General divisible matching restricted to a finite set `S` of states. -/
@[expose] def HasFormulaDivisibleMatchOn (O : List FormulaCompoundOrder)
    (S : Finset (ℕ → Bool)) : Prop :=
  ∃ α : Fin O.length → ℝ, (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧
    (∃ i, 0 < α i * |(O[i].quantity : ℝ)|) ∧
    ∀ ω ∈ S, 0 ≤ formulaAuctioneerPayoff O α ω

/-- Decision problem **General Divisible Compound Order Matching**
[PennockSami2007, Definition 26.5 & Theorem 26.6, pp. 660-661]: lists of general Boolean-formula
compound orders admitting a divisible match. -/
@[expose] def FormulaDivisibleOrderMatching : Set (List FormulaCompoundOrder) :=
  {O | HasFormulaDivisibleMatch O}

/-- Every indivisible match on general compound orders is in particular a divisible match. -/
theorem hasFormulaDivisibleMatch_of_hasFormulaIndivisibleMatch {O : List FormulaCompoundOrder}
    (h : HasFormulaIndivisibleMatch O) : HasFormulaDivisibleMatch O := by
  obtain ⟨α, h01, ⟨i₀, hi₀⟩, hpay⟩ := h
  refine ⟨α, fun i => ?_, ⟨i₀, hi₀⟩, hpay⟩
  rcases h01 i with h0 | h1 <;> constructor <;> linarith

private theorem formulaOrderPayoff_eq_zero_of_quantity_eq_zero {o : FormulaCompoundOrder}
    (hq : o.quantity = 0) (ω : ℕ → Bool) : formulaOrderPayoff o ω = 0 := by
  simp [formulaOrderPayoff, hq]

private theorem formulaAuctioneerPayoff_eq_neg_sum_nonzero (O : List FormulaCompoundOrder)
    (α : Fin O.length → ℝ) (ω : ℕ → Bool) :
    formulaAuctioneerPayoff O α ω =
      -∑ i : {i : Fin O.length // O[i].quantity ≠ 0},
        α i.val * formulaOrderPayoff O[i.val] ω := by
  classical
  simp only [formulaAuctioneerPayoff, neg_mul, sum_neg_distrib, neg_inj]
  rw [← sum_filter_of_ne (p := fun i : Fin O.length => O[i].quantity ≠ 0)
    fun i _ h hq => h (by
      simp only [Fin.getElem_fin] at hq
      simp [formulaOrderPayoff_eq_zero_of_quantity_eq_zero hq])]
  exact Finset.sum_subtype (p := fun i : Fin O.length => O[i].quantity ≠ 0)
    (univ.filter fun i : Fin O.length => O[i].quantity ≠ 0)
    (fun _ => by simp) fun i => α i * formulaOrderPayoff O[i] ω

/-! ### Linear-programming characterizations for general orders (Theorem 26.6(i)) -/

/-- **LP objective equivalence for general orders**
[PennockSami2007, Theorem 26.6(i) proof, pp. 660-661]: `HasFormulaDivisibleMatch O` holds iff the
linear program `0 ≤ α i ≤ 1`, `∀ ω, 0 ≤ formulaAuctioneerPayoff O α ω` attains strictly positive
total traded volume `0 < ∑ i, α i * |O[i].quantity|`. -/
theorem hasFormulaDivisibleMatch_iff_exists_pos_sum (O : List FormulaCompoundOrder) :
    HasFormulaDivisibleMatch O ↔
      ∃ α : Fin O.length → ℝ, (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧
        (∀ ω : ℕ → Bool, 0 ≤ formulaAuctioneerPayoff O α ω) ∧
        0 < ∑ i, α i * |(O[i].quantity : ℝ)| := by
  constructor
  · rintro ⟨α, hbounds, ⟨i₀, hi₀⟩, hpay⟩
    exact ⟨α, hbounds, hpay,
      sum_pos' (fun i _ => mul_nonneg (hbounds i).1 (abs_nonneg _)) ⟨i₀, mem_univ i₀, hi₀⟩⟩
  · rintro ⟨α, hbounds, hpay, hpos⟩
    obtain ⟨i₀, -, hi₀⟩ :=
      (sum_pos_iff_of_nonneg fun i _ => mul_nonneg (hbounds i).1 (abs_nonneg _)).mp hpos
    exact ⟨α, hbounds, ⟨i₀, hi₀⟩, hpay⟩

/-- **Volume-normalized LP feasibility equivalence for general orders**: by homogeneity of
`formulaAuctioneerPayoff`, `HasFormulaDivisibleMatch O` holds iff there exists `α ≥ 0` with
`∑ i, α i * |O[i].quantity| = 1` and `∀ ω, 0 ≤ formulaAuctioneerPayoff O α ω`. -/
theorem hasFormulaDivisibleMatch_iff_exists_unit_sum (O : List FormulaCompoundOrder) :
    HasFormulaDivisibleMatch O ↔
      ∃ α : Fin O.length → ℝ, (∀ i, 0 ≤ α i) ∧
        ∑ i, α i * |(O[i].quantity : ℝ)| = 1 ∧
        ∀ ω : ℕ → Bool, 0 ≤ formulaAuctioneerPayoff O α ω := by
  rw [hasFormulaDivisibleMatch_iff_exists_pos_sum]
  constructor
  · rintro ⟨α, hbounds, hpay, hpos⟩
    set S : ℝ := ∑ i, α i * |(O[i].quantity : ℝ)|
    refine ⟨fun i => α i / S, fun i => div_nonneg (hbounds i).1 hpos.le, ?_, fun ω => ?_⟩
    · simp only [div_mul_eq_mul_div, ← sum_div]
      exact div_self hpos.ne'
    · have hscale : formulaAuctioneerPayoff O (fun i => α i / S) ω =
          formulaAuctioneerPayoff O α ω / S := by
        sum_ring [formulaAuctioneerPayoff]
      rw [hscale]
      exact div_nonneg (hpay ω) hpos.le
  · rintro ⟨α, hnn, hsum, hpay⟩
    have hpos : 0 < ∑ i, α i * |(O[i].quantity : ℝ)| := by linarith
    obtain ⟨i₀, -, hi₀⟩ :=
      (sum_pos_iff_of_nonneg fun i _ => mul_nonneg (hnn i) (abs_nonneg _)).mp hpos
    have hα₀ : 0 < α i₀ := pos_of_mul_pos_left hi₀ (abs_nonneg _)
    set T : ℝ := ∑ i, α i
    have hT : 0 < T := sum_pos' (fun i _ => hnn i) ⟨i₀, mem_univ i₀, hα₀⟩
    refine ⟨fun i => α i / T,
      fun i => ⟨div_nonneg (hnn i) hT.le,
        (div_le_one hT).2 (single_le_sum (fun j _ => hnn j) (mem_univ i))⟩,
      fun ω => ?_, ?_⟩
    · have hscale : formulaAuctioneerPayoff O (fun i => α i / T) ω =
          formulaAuctioneerPayoff O α ω / T := by
        sum_ring [formulaAuctioneerPayoff]
      rw [hscale]
      exact div_nonneg (hpay ω) hT.le
    · simp only [div_mul_eq_mul_div, ← sum_div, hsum]
      exact div_pos one_pos hT

/-! ### Finite-variable projection, Farkas duality, and small integer certificates -/

/-- All atom occurrences across all event and conditioning formulas of `O`. -/
private def formulaOrderVars (O : List FormulaCompoundOrder) : List ℕ :=
  O.flatMap fun o => o.event.atoms ++ o.condition.atoms

/-- Assignment described by a certificate bit-list `bits` along `formulaOrderVars O`. -/
private def formulaOrderAssignment (O : List FormulaCompoundOrder) (bits : List Bool)
    (v : ℕ) : Bool :=
  bits.getD ((formulaOrderVars O).idxOf v) false

/-- Integer-scaled trader payoff `(q.den * p.den) * formulaOrderPayoff o ω`. -/
private def intFormulaOrderPayoff (o : FormulaCompoundOrder) (ω : ℕ → Bool) : ℤ :=
  if o.condition.eval ω then
    o.quantity.num * ((if o.event.eval ω then (o.price.den : ℤ) else 0) - o.price.num)
  else 0

/-- Casting `intFormulaOrderPayoff` to `ℝ` recovers `(q.den * p.den) * formulaOrderPayoff`. -/
private theorem intFormulaOrderPayoff_cast_eq (o : FormulaCompoundOrder) (ω : ℕ → Bool) :
    (intFormulaOrderPayoff o ω : ℝ) =
      (o.quantity.den : ℝ) * (o.price.den : ℝ) * formulaOrderPayoff o ω := by
  have hqd : (o.quantity.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr o.quantity.den_nz
  have hpd : (o.price.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr o.price.den_nz
  have hq : (o.quantity : ℝ) = (o.quantity.num : ℝ) / (o.quantity.den : ℝ) := by
    exact_mod_cast (Rat.num_div_den o.quantity).symm
  have hp : (o.price : ℝ) = (o.price.num : ℝ) / (o.price.den : ℝ) := by
    exact_mod_cast (Rat.num_div_den o.price).symm
  simp only [intFormulaOrderPayoff, formulaOrderPayoff]
  split_ifs with hc he
  · push_cast
    rw [hq, hp]
    field_simp [hqd, hpd]
  · push_cast
    rw [hq, hp]
    field_simp [hqd, hpd]
    ring
  · simp

/-- The denominator product `q.den * p.den` for a general compound order is at least `1`. -/
private theorem one_le_formula_den_mul_den (o : FormulaCompoundOrder) :
    (1 : ℝ) ≤ (o.quantity.den : ℝ) * (o.price.den : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero o.quantity.den_nz o.price.den_nz)

private theorem pos_of_formula_den_mul_den_mul_eq {o : FormulaCompoundOrder} {x : ℝ} {z : ℤ}
    (h : (o.quantity.den : ℝ) * (o.price.den : ℝ) * x = z) (hz : 0 < z) : 0 < x :=
  pos_of_mul_pos_right (h ▸ Int.cast_pos.2 hz) (zero_le_one.trans (one_le_formula_den_mul_den o))

/-- `formulaOrderPayoff` depends only on the values assigned to the atoms occurring in `o`. -/
theorem formulaOrderPayoff_congr {o : FormulaCompoundOrder} {ω₁ ω₂ : ℕ → Bool}
    (h : ∀ v ∈ o.event.atoms ++ o.condition.atoms, ω₁ v = ω₂ v) :
    formulaOrderPayoff o ω₁ = formulaOrderPayoff o ω₂ := by
  have he : o.event.eval ω₁ = o.event.eval ω₂ :=
    Proposition.eval_congr fun v hv => h v (List.mem_append_left _ hv)
  have hc : o.condition.eval ω₁ = o.condition.eval ω₂ :=
    Proposition.eval_congr fun v hv => h v (List.mem_append_right _ hv)
  simp only [formulaOrderPayoff, he, hc]

/-- Mapping `ω` over `formulaOrderVars O` recovers `ω` on every occurring variable. -/
private theorem formulaOrderAssignment_vars_map (O : List FormulaCompoundOrder) (ω : ℕ → Bool)
    {v : ℕ} (hv : v ∈ formulaOrderVars O) :
    formulaOrderAssignment O ((formulaOrderVars O).map ω) v = ω v := by
  simp [formulaOrderAssignment, List.getD_eq_getElem?_getD, List.idxOf_lt_length_iff.mpr hv]

private def evalFormulaState (O : List FormulaCompoundOrder)
    (s : Fin (formulaOrderVars O).length → Bool) : ℕ → Bool :=
  formulaOrderAssignment O (List.ofFn s)

private theorem exists_evalFormulaState_eq_payoff (O : List FormulaCompoundOrder) (ω : ℕ → Bool) :
    ∃ s : Fin (formulaOrderVars O).length → Bool,
      ∀ o ∈ O, formulaOrderPayoff o (evalFormulaState O s) = formulaOrderPayoff o ω := by
  refine ⟨fun k => ω (formulaOrderVars O)[k.val], fun o ho => ?_⟩
  have hofFn :
      List.ofFn (fun k : Fin (formulaOrderVars O).length => ω (formulaOrderVars O)[k.val]) =
        (formulaOrderVars O).map ω := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  refine formulaOrderPayoff_congr fun v hv => ?_
  have hvO : v ∈ formulaOrderVars O := List.mem_flatMap.mpr ⟨o, ho, hv⟩
  rw [evalFormulaState, hofFn, formulaOrderAssignment_vars_map O ω hvO]

private theorem length_flatMap_pair_le {α : Type} (enc : α ↪ List Bool) (f g : α → List ℕ)
    (O : List α) (h : ∀ o, (f o).length + (g o).length ≤ (enc o).length) :
    (O.flatMap fun o => f o ++ g o).length ≤ (encList enc O).length := by
  rw [List.length_flatMap]
  simpa only [List.length_append] using
    (List.sum_le_sum fun o _ => h o).trans (sum_length_le_length_encList enc O)

/-- The total number of atom occurrences in `O` is at most the encoded bit-length of `O`. -/
private theorem length_formulaOrderVars_le (O : List FormulaCompoundOrder) :
    (formulaOrderVars O).length ≤ (encFormulaOrderList O).length := by
  have hatoms (F : Proposition ℕ) : F.atoms.length ≤ F.size := by
    induction F with
    | atom _ | falsum => simp [Proposition.atoms, Proposition.size]
    | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      simp only [Proposition.atoms, Proposition.size, List.length_append]
      omega
  refine length_flatMap_pair_le encFormulaCompoundOrder _ _ O fun o => ?_
  have he := (hatoms o.event).trans o.event.size_le_length_encProposition
  have hc := (hatoms o.condition).trans o.condition.size_le_length_encProposition
  simp only [encFormulaCompoundOrder_apply, length_encProd]
  omega

/-- Magnitude bound on the integer-scaled payoff of any order in `O`. -/
private theorem abs_intFormulaOrderPayoff_le {O : List FormulaCompoundOrder}
    {o : FormulaCompoundOrder} (ho : o ∈ O) (ω : ℕ → Bool) :
    |intFormulaOrderPayoff o ω| ≤ ((2 ^ (2 * (encFormulaOrderList O).length + 1) : ℕ) : ℤ) := by
  set L := (encFormulaOrderList O).length
  have hle {a k} (ha : a < 2 ^ k) (hk : k ≤ L) := ha.le.trans (Nat.pow_le_pow_right (by decide) hk)
  have ho_le := length_le_encList_of_mem encFormulaCompoundOrder ho
  have hq := hle (natAbs_num_lt_two_pow_length_encRat o.quantity)
    ((encFormulaCompoundOrder_quantity_length_le o).trans ho_le)
  have hp_len := (encFormulaCompoundOrder_price_length_le o).trans ho_le
  have hp := hle (natAbs_num_lt_two_pow_length_encRat o.price) hp_len
  have hd := hle (den_lt_two_pow_length_encRat o.price) hp_len
  cases hc : o.condition.eval ω
  · simp [intFormulaOrderPayoff, hc]
  · simp only [intFormulaOrderPayoff, hc, ↓reduceIte, abs_mul]
    exact (mul_le_mul (b := ((2 ^ L : ℕ) : ℤ)) (d := 2 * ((2 ^ L : ℕ) : ℤ))
      (abs_le.2 (by omega)) (by split_ifs <;> rw [abs_le] <;> omega) (abs_nonneg _)
      (by positivity)).trans_eq (by simp [two_mul, pow_succ, pow_add, mul_comm, mul_add])

/-- Real Farkas dual witness over the finite variable-assignment table for an unmatchable general
order book. -/
private theorem exists_real_farkas_formula (O : List FormulaCompoundOrder)
    (hno : ¬ HasFormulaDivisibleMatch O) :
    let U : Matrix (Fin (formulaOrderVars O).length → Bool)
        {i : Fin O.length // O[i].quantity ≠ 0} ℝ :=
      of fun s i => formulaOrderPayoff O[i.val] (evalFormulaState O s)
    ∃ lam, 0 ≤ lam ∧ ∀ i, 1 ≤ (lam ᵥ* U) i := by
  by_contra h
  obtain ⟨α, hα0, hα1, hUα⟩ := (exists_prob_mulVec_le_zero_iff _).2 h
  obtain ⟨i₀, -, hi₀⟩ := (sum_pos_iff_of_nonneg fun i _ => hα0 i).mp (by linarith : 0 < ∑ i, α i)
  refine hno ⟨fun i => if h : O[i].quantity ≠ 0 then α ⟨i, h⟩ else 0, fun i => ?_, ?_, fun ω => ?_⟩
  · dsimp only
    split_ifs with hi
    · exact ⟨hα0 _, (single_le_sum (fun j _ => hα0 j) (mem_univ _)).trans_eq hα1⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨i₀.val, by simpa only [dite_eq_left i₀.property] using
                      mul_pos hi₀ (abs_pos.2 <| Rat.cast_ne_zero.2 i₀.property)⟩
  · obtain ⟨s, hs⟩ := exists_evalFormulaState_eq_payoff O ω
    rw [formulaAuctioneerPayoff_eq_neg_sum_nonzero, neg_nonneg]
    refine (le_of_eq <| sum_congr rfl fun i _ => ?_).trans (hUα s)
    simp only [dite_eq_left i.property, Subtype.eta, of_apply, hs O[i.val] (by simp), mul_comm]

/-- Small-support integer Farkas certificate extraction for general Boolean-formula orders. -/
private theorem exists_small_int_farkas_formula (O : List FormulaCompoundOrder)
    (hno : ¬ HasFormulaDivisibleMatch O) :
    ∃ (T : Finset (Fin (formulaOrderVars O).length → Bool))
      (w : (Fin (formulaOrderVars O).length → Bool) → ℤ),
      T.card ≤ O.length ∧
      (∀ s ∈ T, 0 ≤ w s ∧
        w s ≤ ((2 ^ ((5 * (encFormulaOrderList O).length + 3) *
          (4 * (encFormulaOrderList O).length)) : ℕ) : ℤ)) ∧
      ∀ i : Fin O.length, O[i].quantity ≠ 0 →
        0 < ∑ s ∈ T, w s * intFormulaOrderPayoff O[i] (evalFormulaState O s) := by
  classical
  set N := (formulaOrderVars O).length
  set L := (encFormulaOrderList O).length
  let Nz := {i : Fin O.length // O[i].quantity ≠ 0}
  set m' := Fintype.card Nz
  have hm'_le_len : m' ≤ O.length := by simp [m', Nz, Fintype.card_fin]
  let U : Matrix (Fin N → Bool) Nz ℝ :=
    of fun s i => formulaOrderPayoff O[i.val] (evalFormulaState O s)
  obtain ⟨lam, hlam_nn, hlam⟩ := exists_real_farkas_formula O hno
  let V : Matrix Nz (Fin N → Bool) ℤ :=
    of fun i s => intFormulaOrderPayoff O[i.val] (evalFormulaState O s)
  let Aint : Matrix Nz ((Fin N → Bool) ⊕ Nz) ℤ := fromCols V (-1)
  have hV (i : Nz) : 1 ≤ (V.map (Int.cast : ℤ → ℝ) *ᵥ lam) i := by
    rw [show (V.map (Int.cast : ℤ → ℝ) *ᵥ lam) i =
        (O[i.val].quantity.den : ℝ) * (O[i.val].price.den : ℝ) * (lam ᵥ* U) i by
      sum_ring [V, U, mulVec, vecMul, dotProduct, map_apply, of_apply,
        intFormulaOrderPayoff_cast_eq]]
    exact one_le_mul_of_one_le_of_one_le (one_le_formula_den_mul_den O[i.val]) (hlam i)
  set B : ℕ := 2 ^ (2 * L + 1)
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  have hAint (i : Nz) (k) : |Aint i k| ≤ (B : ℤ) := by
    rcases k with s | j
    · exact abs_intFormulaOrderPayoff_le (List.getElem_mem i.val.isLt) (evalFormulaState O s)
    · simp only [Aint, fromCols_apply_inr, Matrix.neg_apply, abs_neg, Matrix.one_apply]
      split_ifs <;> simp [hB1]
  obtain ⟨d, p, hd, hp_nn, hAp, hp_card, -, hp_le⟩ :=
    exists_int_nonneg_mulVec_eq_card_support_le (b := 1) hAint (fun _ => by simp [hB1])
      (x := Sum.elim lam (V.map (Int.cast : ℤ → ℝ) *ᵥ lam - 1))
      (by rintro (s | i); exacts [hlam_nn s, sub_nonneg.2 (hV i)])
      (by ext i; simp [Aint, fromCols_map, Matrix.map_neg, Matrix.map_one, neg_mulVec])
  have hm'_le : m' ≤ L := hm'_le_len.trans (length_le_length_encList encFormulaCompoundOrder O)
  have hbound : m'.factorial * (m' * B ^ 2 + 1) ^ m' ≤ 2 ^ ((5 * L + 3) * (4 * L)) := by
    have : m' ≤ 2 ^ m' := Nat.lt_two_pow_self.le
    have : m'.factorial ≤ m' ^ m' := Nat.factorial_le_pow m'
    have : m' * B ^ 2 + 1 ≤ 2 ^ (5 * L + 3) :=
      (by nlinarith : m' * B ^ 2 + 1 ≤ (m' + 1) * B ^ 2).trans (by nat_log)
    have : m' * m' + (5 * L + 3) * m' ≤ (5 * L + 3) * (4 * L) := by nlinarith
    nat_log
  refine ⟨({s | p (.inl s) ≠ 0} : Finset _), fun s => p (.inl s),
    ((card_le_card_of_injOn Sum.inl (fun s hs => by simpa using hs)
      Sum.inl_injective.injOn).trans hp_card).trans hm'_le_len,
    fun s _ => ⟨hp_nn _, (hp_le _).trans (by exact_mod_cast hbound)⟩, fun i hi => ?_⟩
  have h := congrFun hAp ⟨i, hi⟩
  simp only [Aint, fromCols_mulVec, neg_mulVec, one_mulVec, Pi.add_apply, Pi.neg_apply,
    Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
  simp only [V, mulVec, dotProduct, of_apply, Function.comp_apply] at h
  rw [sum_filter_of_ne fun s _ (hs : p (.inl s) * _ ≠ 0) => left_ne_zero_of_mul hs]
  simp only [mul_comm (p _)]
  linarith [show 0 ≤ p (.inr ⟨i, hi⟩) from hp_nn _]

private theorem not_hasFormulaDivisibleMatchOn_of_weighted {O : List FormulaCompoundOrder}
    {S : Finset (ℕ → Bool)} {κ : Type*} [Fintype κ] (st : κ → ℕ → Bool) (w : κ → ℝ)
    (hst : ∀ k, st k ∈ S) (hw : ∀ k, 0 ≤ w k)
    (hpos : ∀ i : Fin O.length, O[i].quantity ≠ 0 →
      0 < ∑ k, w k * formulaOrderPayoff O[i] (st k)) :
    ¬ HasFormulaDivisibleMatchOn O S := by
  rintro ⟨α, hbounds, ⟨i₀, hi₀⟩, hpay⟩
  let Nz := {i : Fin O.length // O[i].quantity ≠ 0}
  let U : Matrix κ Nz ℝ := of fun k i => formulaOrderPayoff O[i.val] (st k)
  have hq₀ : O[i₀].quantity ≠ 0 := fun hq => by
    simp only [Fin.getElem_fin] at hq
    simp [hq] at hi₀
  refine (Cslib.ForMathlib.Matrix.exists_nonneg_ne_zero_mulVec_le_zero_iff U).1
    ⟨fun i => α i.val, fun i => (hbounds i.val).1, fun h0 => ?_, fun k => ?_⟩
    ⟨w, hw, fun i => hpos i.val i.property⟩
  · have hα₀ : α i₀ = 0 := congrFun h0 ⟨i₀, hq₀⟩
    simp [hα₀] at hi₀
  · have hk := hpay (st k) (hst k)
    rw [formulaAuctioneerPayoff_eq_neg_sum_nonzero, neg_nonneg] at hk
    simpa only [U, mulVec, dotProduct, of_apply, Pi.zero_apply, mul_comm] using hk

private theorem not_hasFormulaDivisibleMatchOn_of_farkas {O : List FormulaCompoundOrder}
    {S : Finset (ℕ → Bool)} {w : (ℕ → Bool) → ℚ}
    (hw_nn : ∀ ω ∈ S, 0 ≤ w ω)
    (hw_pos : ∀ i : Fin O.length, O[i].quantity ≠ 0 →
      0 < ∑ ω ∈ S, (w ω : ℝ) * formulaOrderPayoff O[i] ω) :
    ¬ HasFormulaDivisibleMatchOn O S :=
  not_hasFormulaDivisibleMatchOn_of_weighted (κ := S) Subtype.val (fun ω => (w ω.val : ℝ))
    (fun ω => ω.property) (fun ω => by exact_mod_cast hw_nn ω.val ω.property) fun i hi => by
      rw [Finset.sum_coe_sort S fun ω => (w ω : ℝ) * formulaOrderPayoff O[i] ω]
      exact hw_pos i hi

/-- **Small-support rational Farkas certificate for general Boolean-formula orders**
[PennockSami2007, Theorem 26.6(ii) proof, p. 661]: a list of `m = O.length` general compound orders
admits no divisible match iff there exist at most `m` states `S` and nonnegative rational weights
`w : (ℕ → Bool) → ℚ` giving every nonzero-quantity order strictly positive weighted payoff on `S`.
-/
theorem not_hasFormulaDivisibleMatch_iff_exists_small_farkas (O : List FormulaCompoundOrder) :
    ¬ HasFormulaDivisibleMatch O ↔
      ∃ (S : Finset (ℕ → Bool)) (w : (ℕ → Bool) → ℚ),
        S.card ≤ O.length ∧ (∀ ω ∈ S, 0 ≤ w ω) ∧
        ∀ i : Fin O.length, O[i].quantity ≠ 0 →
          0 < ∑ ω ∈ S, (w ω : ℝ) * formulaOrderPayoff O[i] ω := by
  classical
  constructor
  · intro hno
    obtain ⟨T, wint, hTcard, hw_nn, hw_pos⟩ := exists_small_int_farkas_formula O hno
    let S : Finset (ℕ → Bool) := T.image (evalFormulaState O)
    let w : (ℕ → Bool) → ℚ := fun ω =>
      ∑ s ∈ T.filter fun s => evalFormulaState O s = ω, (wint s : ℚ)
    refine ⟨S, w, Finset.card_image_le.trans hTcard, fun ω _ =>
      sum_nonneg fun s hs => by exact_mod_cast (hw_nn s (mem_filter.mp hs).1).1, fun i hi => ?_⟩
    have hsum_eq : ∑ ω ∈ S, (w ω : ℝ) * formulaOrderPayoff O[i] ω =
        (∑ s ∈ T, (wint s : ℝ) * formulaOrderPayoff O[i] (evalFormulaState O s)) := by
      have hfib : ∑ ω ∈ S, ∑ s ∈ T.filter (fun s => evalFormulaState O s = ω),
            (wint s : ℝ) * formulaOrderPayoff O[i] (evalFormulaState O s) =
          ∑ s ∈ T, (wint s : ℝ) * formulaOrderPayoff O[i] (evalFormulaState O s) :=
        Finset.sum_fiberwise_of_maps_to (fun s hs => mem_image_of_mem _ hs) _
      rw [← hfib]
      refine sum_congr rfl fun ω _ => ?_
      simp only [w, Rat.cast_sum, Rat.cast_intCast, sum_mul]
      exact sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2]
    have hmul_eq : (O[i].quantity.den : ℝ) * (O[i].price.den : ℝ) *
        ∑ ω ∈ S, (w ω : ℝ) * formulaOrderPayoff O[i] ω =
        ((∑ s ∈ T, wint s * intFormulaOrderPayoff O[i] (evalFormulaState O s) : ℤ) : ℝ) := by
      rw [hsum_eq]
      push_cast
      sum_ring [intFormulaOrderPayoff_cast_eq]
    exact pos_of_formula_den_mul_den_mul_eq hmul_eq (hw_pos i hi)
  · rintro ⟨S, w, -, hw_nn, hw_pos⟩ ⟨α, hbounds, hpos, hpay⟩
    exact not_hasFormulaDivisibleMatchOn_of_farkas hw_nn hw_pos
      ⟨α, hbounds, hpos, fun ω _ => hpay ω⟩

/-- **Small-constraint infeasibility characterization for general orders**
[PennockSami2007, Theorem 26.6(ii) proof, p. 661]: no divisible match exists for `m = O.length`
general orders iff some subset `S` of at most `m` states already forbids every divisible match. -/
theorem not_hasFormulaDivisibleMatch_iff_exists_small_subset (O : List FormulaCompoundOrder) :
    ¬ HasFormulaDivisibleMatch O ↔
      ∃ S : Finset (ℕ → Bool), S.card ≤ O.length ∧ ¬ HasFormulaDivisibleMatchOn O S := by
  constructor
  · intro hno
    obtain ⟨S, w, hcard, hw_nn, hw_pos⟩ :=
      (not_hasFormulaDivisibleMatch_iff_exists_small_farkas O).mp hno
    exact ⟨S, hcard, not_hasFormulaDivisibleMatchOn_of_farkas hw_nn hw_pos⟩
  · rintro ⟨S, -, hnoS⟩ ⟨α, hbounds, hpos, hpay⟩
    exact hnoS ⟨α, hbounds, hpos, fun ω _ => hpay ω⟩

/-! ### Native `coNP`-membership of `FormulaDivisibleOrderMatching` -/

/-- Encoding of an integer Farkas certificate `List (List Bool × ℤ)` pairing raw assignment bit
lists with signed-binary integer weights. -/
private abbrev encFarkasCert : List (List Bool × ℤ) ↪ List Bool :=
  encList (encProd encBits encIntBin)

private def formulaFarkasCertCheck : List FormulaCompoundOrder × List (List Bool × ℤ) → Bool
  | (O, cert) =>
    cert.all (fun p => decide (0 ≤ p.2)) &&
      O.all fun o =>
        decide (o.quantity.num = 0) ||
          decide (0 < (cert.map fun p =>
            p.2 * intFormulaOrderPayoff o (formulaOrderAssignment O p.1)).sum)

private theorem formulaCert_scale_eq (O : List FormulaCompoundOrder) (o : FormulaCompoundOrder)
    (cert : List (List Bool × ℤ)) :
    (o.quantity.den : ℝ) * (o.price.den : ℝ) *
        (cert.map fun p => (p.2 : ℝ) * formulaOrderPayoff o (formulaOrderAssignment O p.1)).sum =
      ((cert.map fun p =>
        p.2 * intFormulaOrderPayoff o (formulaOrderAssignment O p.1)).sum : ℝ) := by
  induction cert with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, mul_add]
    rw [ih, intFormulaOrderPayoff_cast_eq]
    ring

private theorem notMem_formula_of_farkasCertCheck {O : List FormulaCompoundOrder}
    {cert : List (List Bool × ℤ)} (h : formulaFarkasCertCheck (O, cert) = true) :
    O ∉ FormulaDivisibleOrderMatching := by
  classical
  simp only [formulaFarkasCertCheck, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  let st : Fin cert.length → ℕ → Bool := fun k => formulaOrderAssignment O cert[k].1
  have hnoS := not_hasFormulaDivisibleMatchOn_of_weighted st (fun k => (cert[k].2 : ℝ))
    (fun k => mem_image_of_mem st (mem_univ k))
    (fun k => by exact_mod_cast h.1 cert[k] (List.getElem_mem k.isLt)) fun i hq => by
      have hsum : ∑ k : Fin cert.length, (cert[k].2 : ℝ) * formulaOrderPayoff O[i] (st k) =
          (cert.map fun p =>
            (p.2 : ℝ) * formulaOrderPayoff O[i] (formulaOrderAssignment O p.1)).sum := by
        rw [← List.sum_ofFn]
        exact congrArg List.sum (List.ext_getElem (by simp) fun j _ _ => by simp [st])
      rw [hsum]
      exact pos_of_formula_den_mul_den_mul_eq (formulaCert_scale_eq O O[i] cert)
        ((h.2 O[i] (List.getElem_mem i.isLt)).resolve_left (mt Rat.num_eq_zero.mp hq))
  exact fun ⟨α, hb, hp, hpay⟩ => hnoS ⟨α, hb, hp, fun ω _ => hpay ω⟩

private noncomputable def certPoly : Polynomial ℕ :=
  Polynomial.X * (2 * ((5 * Polynomial.X + 3) * (4 * Polynomial.X) + 2 * Polynomial.X + 3) + 1)

private theorem eval_certPoly (L : ℕ) :
    certPoly.eval L = L * (2 * ((5 * L + 3) * (4 * L) + 2 * L + 3) + 1) := by
  simp [certPoly]

private theorem exists_formulaFarkasCertCheck_of_notMem {O : List FormulaCompoundOrder}
    (hO : O ∉ FormulaDivisibleOrderMatching) :
    ∃ cert : List (List Bool × ℤ), formulaFarkasCertCheck (O, cert) = true ∧
      (encFarkasCert cert).length ≤ certPoly.eval (encFormulaOrderList O).length := by
  classical
  obtain ⟨T, w, hTcard, hw_bound, hw_pos⟩ := exists_small_int_farkas_formula O hO
  set L := (encFormulaOrderList O).length
  set E := (5 * L + 3) * (4 * L)
  let cert : List (List Bool × ℤ) := T.toList.map fun s => (List.ofFn s, w s)
  refine ⟨cert, ?_, ?_⟩
  · simp only [formulaFarkasCertCheck, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
      decide_eq_true_eq]
    refine ⟨fun p hp => ?_, fun o ho => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
      exact (hw_bound s (Finset.mem_toList.mp hs)).1
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
      by_cases hq : O[i].quantity = 0
      · exact Or.inl (Rat.num_eq_zero.2 hq)
      · refine Or.inr ?_
        have hsum : (cert.map fun p =>
              p.2 * intFormulaOrderPayoff O[i] (formulaOrderAssignment O p.1)).sum =
            ∑ s ∈ T, w s * intFormulaOrderPayoff O[i] (evalFormulaState O s) := by
          simp only [cert, List.map_map, Function.comp_def, evalFormulaState,
            ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.sum]
        exact hsum ▸ hw_pos ⟨i, hi⟩ hq
  · rw [eval_certPoly]
    have hvars_le : (formulaOrderVars O).length ≤ L := length_formulaOrderVars_le O
    have hcert_len : cert.length ≤ L :=
      (List.length_map _).trans_le <| (Finset.length_toList T).trans_le <|
        hTcard.trans (length_le_length_encList encFormulaCompoundOrder O)
    refine (length_encList_le (encProd encBits encIntBin) cert (b := E + 2 * L + 3) ?_).trans ?_
    · intro p hp
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
      have hw := hw_bound s (Finset.mem_toList.mp hs)
      rw [length_encProd, encBits_apply, List.length_ofFn]
      dsimp only
      have hw_len := length_encIntBin_le_of_natAbs_le (z := w s) (e := E) (by omega)
      omega
    · exact Nat.mul_le_mul_right _ hcert_len

/-- Listing all atom occurrences across a general order book is polynomial-time. -/
@[fun_prop]
private theorem computableInPolyTime_formulaOrderVars :
    ComputableInPolyTime formulaOrderVars encFormulaOrderList (encList encNat) := by
  polytime [formulaOrderVars]

/-- Evaluating the certificate bit-list assignment `formulaOrderAssignment` is polynomial-time. -/
@[fun_prop]
private theorem computableInPolyTime_formulaOrderAssignment :
    ComputableInPolyTime
      (fun p : (List FormulaCompoundOrder × List Bool) × ℕ =>
        formulaOrderAssignment p.1.1 p.1.2 p.2)
      (encProd (encProd encFormulaOrderList encBits) encNat) encBool := by
  polytime [formulaOrderAssignment]

/-- Evaluating the integer-scaled payoff `intFormulaOrderPayoff` under `formulaOrderAssignment` is
polynomial-time. -/
@[fun_prop]
private theorem computableInPolyTime_intFormulaOrderPayoff :
    ComputableInPolyTime
      (fun p : (List FormulaCompoundOrder × List Bool) × FormulaCompoundOrder =>
        intFormulaOrderPayoff p.2 (formulaOrderAssignment p.1.1 p.1.2))
      (encProd (encProd encFormulaOrderList encBits) encFormulaCompoundOrder) encIntBin := by
  have _ : ComputableInPolyTime
      (fun q : ((List FormulaCompoundOrder × List Bool) × FormulaCompoundOrder) × ℕ =>
        formulaOrderAssignment q.1.1.1 q.1.1.2 q.2)
      (encProd (encProd (encProd encFormulaOrderList encBits) encFormulaCompoundOrder) encNat)
      encBool :=
    computableInPolyTime_formulaOrderAssignment.comp
      (((fst _ _).comp (fst _ _)).prod (snd _ _))
  polytime [intFormulaOrderPayoff]

private theorem computableInPolyTime_formulaFarkasCertCheck :
    ComputableInPolyTime formulaFarkasCertCheck
      (encProd encFormulaOrderList encFarkasCert) encBool := by
  have _ := computableInPolyTime_intFormulaOrderPayoff.comp (by polytime : ComputableInPolyTime
    (fun r : ((List FormulaCompoundOrder × List (List Bool × ℤ)) × FormulaCompoundOrder) ×
        (List Bool × ℤ) => ((r.1.1.1, r.2.1), r.1.2))
    (encProd (encProd (encProd encFormulaOrderList encFarkasCert) encFormulaCompoundOrder)
      (encProd encBits encIntBin))
    (encProd (encProd encFormulaOrderList encBits) encFormulaCompoundOrder))
  polytime [formulaFarkasCertCheck]

/-- **General divisible compound order matching belongs to `coNP`**
[PennockSami2007, Theorem 26.6(ii), pp. 660-661]: every non-matchable list of general
Boolean-formula compound orders has a polynomial-size integer Farkas certificate supported on at
most `O.length` states, verified natively in polynomial time on multi-tape Turing machines. -/
theorem FormulaDivisibleOrderMatching_mem_coNP :
    FormulaDivisibleOrderMatching ∈ coNP encFormulaOrderList :=
  mem_NP_of_check (.list (.pair .bits .intBin)) computableInPolyTime_formulaFarkasCertCheck
    (fun _ _ h => notMem_formula_of_farkasCertCheck h)
    fun _ hO => exists_formulaFarkasCertCheck_of_notMem hO

/-! ### CNF compound conditional orders and embedding into `FormulaCompoundOrder` -/

/-- A CNF compound conditional order "`quantity` units of security `S_{event | condition}` at unit
limit price `price`" [PennockSami2007, §26.3.1.1, p. 659], specializing `FormulaCompoundOrder` to
CNF formulas (`CNF ℕ`). Positive `quantity` represents a buy order and negative `quantity`
represents a sell order (`quantity = 0` carries zero traded shares and cannot witness a match);
`price : ℚ` is unconstrained (generalizing the economic `[0, 1]` range); `condition = []`
represents the unconditional tautology `⊤`. -/
@[ext]
structure CompoundOrder where
  /-- Signed order quantity `q` (`q > 0` buy, `q < 0` sell). -/
  quantity : ℚ
  /-- Signed rational unit limit price `p` (economically `p ∈ [0, 1]`). -/
  price : ℚ
  /-- Event formula `φ` paying `$1` when satisfied under `condition`. -/
  event : CNF ℕ
  /-- Conditioning formula `ψ` (the order is cancelled and refunded if `ψ` is false). -/
  condition : CNF ℕ
  deriving DecidableEq, Repr

/-- Framed `encRat` (quantity), framed `encRat` (price), framed `encCNF` (event), and `encCNF`
(condition), encoding `CompoundOrder`. -/
enc_structure encCompoundOrder : CompoundOrder where
  quantity : encRat,
  price : encRat,
  event : encCNF,
  condition : encCNF

attribute [fun_prop] encCompoundOrder_quantity_polyTime encCompoundOrder_price_polyTime
  encCompoundOrder_event_polyTime encCompoundOrder_condition_polyTime encCompoundOrder_mk_polyTime

/-- Encoded list of CNF compound orders: `encList encCompoundOrder`. -/
abbrev encOrderList : List CompoundOrder ↪ List Bool :=
  encList encCompoundOrder

/-- Trader payoff `ϒ^ω = q · 1_{ω ∈ ψ} · (1_{ω ∈ φ} - p)` of CNF compound order `o` in state `ω`
[PennockSami2007, §26.3.1.1, p. 659]. -/
@[expose] noncomputable def orderPayoff (o : CompoundOrder) (ω : ℕ → Bool) : ℝ :=
  if o.condition.eval ω then
    (o.quantity : ℝ) * ((if o.event.eval ω then (1 : ℝ) else 0) - (o.price : ℝ))
  else 0

/-- Auctioneer payoff (surplus) `ϒ_auc^ω = ∑ i, -(α i) * ϒ_i^ω` under acceptance vector `α` in
state `ω` [PennockSami2007, §26.3.1.2, p. 659]. -/
@[expose] noncomputable def auctioneerPayoff (O : List CompoundOrder) (α : Fin O.length → ℝ)
    (ω : ℕ → Bool) : ℝ :=
  ∑ i : Fin O.length, -(α i) * orderPayoff O[i] ω

/-- **Indivisible matching problem** (CNF specialization) [PennockSami2007, Definition 26.3,
p. 659]: there exist `α_i ∈ {0, 1}` trading a strictly positive quantity on at least one order
(`∃ i, 0 < α i * |O[i].quantity|`, ruling out vacuous acceptance of `quantity = 0` orders) such
that the auctioneer never loses money in any state `ω`. -/
@[expose] def HasIndivisibleMatch (O : List CompoundOrder) : Prop :=
  ∃ α : Fin O.length → ℝ, (∀ i, α i = 0 ∨ α i = 1) ∧
    (∃ i, 0 < α i * |(O[i].quantity : ℝ)|) ∧
    ∀ ω : ℕ → Bool, 0 ≤ auctioneerPayoff O α ω

/-- **Divisible matching problem** (CNF specialization) [PennockSami2007, Definition 26.5, p. 660]:
there exist `α_i ∈ [0, 1]` trading a strictly positive quantity on at least one order
(`∃ i, 0 < α i * |O[i].quantity|`, ruling out vacuous acceptance of `quantity = 0` orders) such
that the auctioneer never loses money in any state `ω`. -/
@[expose] def HasDivisibleMatch (O : List CompoundOrder) : Prop :=
  ∃ α : Fin O.length → ℝ, (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧
    (∃ i, 0 < α i * |(O[i].quantity : ℝ)|) ∧
    ∀ ω : ℕ → Bool, 0 ≤ auctioneerPayoff O α ω

/-- Divisible matching restricted to a finite set `S` of states (CNF specialization). -/
@[expose] def HasDivisibleMatchOn (O : List CompoundOrder) (S : Finset (ℕ → Bool)) : Prop :=
  ∃ α : Fin O.length → ℝ, (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧
    (∃ i, 0 < α i * |(O[i].quantity : ℝ)|) ∧
    ∀ ω ∈ S, 0 ≤ auctioneerPayoff O α ω

/-- Decision problem **Divisible Compound Order Matching** (CNF specialization)
[PennockSami2007, Definition 26.5 & Theorem 26.6, pp. 660-661]. -/
@[expose] def DivisibleOrderMatching : Set (List CompoundOrder) :=
  {O | HasDivisibleMatch O}

/-- Every indivisible match is in particular a divisible match. -/
theorem hasDivisibleMatch_of_hasIndivisibleMatch {O : List CompoundOrder}
    (h : HasIndivisibleMatch O) : HasDivisibleMatch O := by
  obtain ⟨α, h01, ⟨i₀, hi₀⟩, hpay⟩ := h
  refine ⟨α, fun i => ?_, ⟨i₀, hi₀⟩, hpay⟩
  rcases h01 i with h0 | h1 <;> constructor <;> linarith

/-- All variable occurrences across all event and conditioning CNF formulas of `O`. -/
@[expose] def orderVars (O : List CompoundOrder) : List ℕ :=
  O.flatMap fun o => o.event.vars ++ o.condition.vars

/-- Assignment described by a certificate bit-list `bits` along `orderVars O`. -/
@[expose] def orderAssignment (O : List CompoundOrder) (bits : List Bool) (v : ℕ) : Bool :=
  bits.getD ((orderVars O).idxOf v) false

/-- Integer-scaled trader payoff `(q.den * p.den) * orderPayoff o ω`. -/
@[expose] def intOrderPayoff (o : CompoundOrder) (ω : ℕ → Bool) : ℤ :=
  if o.condition.eval ω then
    o.quantity.num * ((if o.event.eval ω then (o.price.den : ℤ) else 0) - o.price.num)
  else 0

/-- Embed a CNF `CompoundOrder` into `FormulaCompoundOrder` via `cnfToProposition`. -/
@[expose] def FormulaCompoundOrder.ofCompoundOrder (o : CompoundOrder) : FormulaCompoundOrder :=
  ⟨o.quantity, o.price, cnfToProposition o.event, cnfToProposition o.condition⟩

/-- Embedding a `CompoundOrder` via `FormulaCompoundOrder.ofCompoundOrder` preserves payoff. -/
@[simp]
theorem formulaOrderPayoff_ofCompoundOrder (o : CompoundOrder) (ω : ℕ → Bool) :
    formulaOrderPayoff (FormulaCompoundOrder.ofCompoundOrder o) ω = orderPayoff o ω := by
  simp [FormulaCompoundOrder.ofCompoundOrder, formulaOrderPayoff, orderPayoff]

private theorem intFormulaOrderPayoff_ofCompoundOrder (o : CompoundOrder) (ω : ℕ → Bool) :
    intFormulaOrderPayoff (FormulaCompoundOrder.ofCompoundOrder o) ω = intOrderPayoff o ω := by
  simp [FormulaCompoundOrder.ofCompoundOrder, intFormulaOrderPayoff, intOrderPayoff]

/-- Casting `intOrderPayoff` to `ℝ` recovers `(q.den * p.den) * orderPayoff`. -/
theorem intOrderPayoff_cast_eq (o : CompoundOrder) (ω : ℕ → Bool) :
    (intOrderPayoff o ω : ℝ) =
      (o.quantity.den : ℝ) * (o.price.den : ℝ) * orderPayoff o ω := by
  rw [← intFormulaOrderPayoff_ofCompoundOrder, ← formulaOrderPayoff_ofCompoundOrder]
  exact intFormulaOrderPayoff_cast_eq (FormulaCompoundOrder.ofCompoundOrder o) ω

/-- The factor `q.den * p.den` relating `intOrderPayoff` to `orderPayoff` is at least `1`. -/
theorem one_le_den_mul_den (o : CompoundOrder) :
    (1 : ℝ) ≤ (o.quantity.den : ℝ) * (o.price.den : ℝ) :=
  one_le_formula_den_mul_den (FormulaCompoundOrder.ofCompoundOrder o)

theorem orderPayoff_congr {o : CompoundOrder} {ω₁ ω₂ : ℕ → Bool}
    (h : ∀ v ∈ o.event.vars ++ o.condition.vars, ω₁ v = ω₂ v) :
    orderPayoff o ω₁ = orderPayoff o ω₂ := by
  have he : o.event.eval ω₁ = o.event.eval ω₂ :=
    CNF.eval_congr fun v hv => h v (List.mem_append_left _ hv)
  have hc : o.condition.eval ω₁ = o.condition.eval ω₂ :=
    CNF.eval_congr fun v hv => h v (List.mem_append_right _ hv)
  simp only [orderPayoff, he, hc]

theorem orderAssignment_vars_map (O : List CompoundOrder) (ω : ℕ → Bool) {v : ℕ}
    (hv : v ∈ orderVars O) :
    orderAssignment O ((orderVars O).map ω) v = ω v := by
  simp [orderAssignment, List.getD_eq_getElem?_getD, List.idxOf_lt_length_iff.mpr hv]

theorem length_orderVars_le (O : List CompoundOrder) :
    (orderVars O).length ≤ (encOrderList O).length := by
  refine length_flatMap_pair_le encCompoundOrder _ _ O fun o => ?_
  have he := SAT.length_vars_le o.event
  have hc := SAT.length_vars_le o.condition
  simp only [encCompoundOrder_apply, length_encProd]
  omega

@[fun_prop]
theorem computableInPolyTime_orderVars :
    ComputableInPolyTime orderVars encOrderList (encList encNat) := by
  polytime [orderVars]

@[fun_prop]
theorem computableInPolyTime_orderAssignment :
    ComputableInPolyTime
      (fun p : (List CompoundOrder × List Bool) × ℕ => orderAssignment p.1.1 p.1.2 p.2)
      (encProd (encProd encOrderList encBits) encNat) encBool := by
  polytime [orderAssignment]

@[fun_prop]
theorem computableInPolyTime_intOrderPayoff :
    ComputableInPolyTime
      (fun p : (List CompoundOrder × List Bool) × CompoundOrder =>
        intOrderPayoff p.2 (orderAssignment p.1.1 p.1.2))
      (encProd (encProd encOrderList encBits) encCompoundOrder) encIntBin := by
  have hassign : ComputableInPolyTime
      (fun q : ((List CompoundOrder × List Bool) × CompoundOrder) × ℕ =>
        orderAssignment q.1.1.1 q.1.1.2 q.2)
      (encProd (encProd (encProd encOrderList encBits) encCompoundOrder) encNat) encBool :=
    computableInPolyTime_orderAssignment.comp
      (by polytime : ComputableInPolyTime
        (fun q : ((List CompoundOrder × List Bool) × CompoundOrder) × ℕ => (q.1.1, q.2))
        (encProd (encProd (encProd encOrderList encBits) encCompoundOrder) encNat)
        (encProd (encProd encOrderList encBits) encNat))
  polytime [intOrderPayoff]

private theorem formulaAuctioneerPayoff_map_ofCompoundOrder (O : List CompoundOrder)
    (α : Fin O.length → ℝ) (ω : ℕ → Bool) :
    formulaAuctioneerPayoff (O.map FormulaCompoundOrder.ofCompoundOrder)
        (fun i => α (i.cast (List.length_map _))) ω =
      auctioneerPayoff O α ω := by
  rw [formulaAuctioneerPayoff, auctioneerPayoff]
  refine Finset.sum_equiv (finCongr (List.length_map _)) (fun _ => by simp) fun i _ => ?_
  simp [formulaOrderPayoff_ofCompoundOrder]

private theorem hasDivisibleMatch_iff_formula_map (O : List CompoundOrder) :
    HasDivisibleMatch O ↔
      HasFormulaDivisibleMatch (O.map FormulaCompoundOrder.ofCompoundOrder) := by
  constructor
  · rintro ⟨α, hbounds, ⟨i₀, hi₀⟩, hpay⟩
    refine ⟨fun i => α (i.cast (List.length_map _)), fun i => hbounds _,
      ⟨i₀.cast (List.length_map _).symm, by simpa [FormulaCompoundOrder.ofCompoundOrder] using hi₀⟩,
      fun ω => by rw [formulaAuctioneerPayoff_map_ofCompoundOrder]; exact hpay ω⟩
  · rintro ⟨α, hbounds, ⟨i₀, hi₀⟩, hpay⟩
    refine ⟨fun i => α (i.cast (List.length_map _).symm), fun i => hbounds _,
      ⟨i₀.cast (List.length_map _), by simpa [FormulaCompoundOrder.ofCompoundOrder] using hi₀⟩,
      fun ω => ?_⟩
    rw [← formulaAuctioneerPayoff_map_ofCompoundOrder]
    exact hpay ω

private theorem hasDivisibleMatchOn_iff_formula_map (O : List CompoundOrder)
    (S : Finset (ℕ → Bool)) :
    HasDivisibleMatchOn O S ↔
      HasFormulaDivisibleMatchOn (O.map FormulaCompoundOrder.ofCompoundOrder) S := by
  constructor
  · rintro ⟨α, hbounds, ⟨i₀, hi₀⟩, hpay⟩
    refine ⟨fun i => α (i.cast (List.length_map _)), fun i => hbounds _,
      ⟨i₀.cast (List.length_map _).symm, by simpa [FormulaCompoundOrder.ofCompoundOrder] using hi₀⟩,
      fun ω hω => by rw [formulaAuctioneerPayoff_map_ofCompoundOrder]; exact hpay ω hω⟩
  · rintro ⟨α, hbounds, ⟨i₀, hi₀⟩, hpay⟩
    refine ⟨fun i => α (i.cast (List.length_map _).symm), fun i => hbounds _,
      ⟨i₀.cast (List.length_map _), by simpa [FormulaCompoundOrder.ofCompoundOrder] using hi₀⟩,
      fun ω hω => ?_⟩
    rw [← formulaAuctioneerPayoff_map_ofCompoundOrder]
    exact hpay ω hω

/-- Converting a `CompoundOrder` into `FormulaCompoundOrder` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_ofCompoundOrder :
    ComputableInPolyTime FormulaCompoundOrder.ofCompoundOrder
      encCompoundOrder encFormulaCompoundOrder := by
  have _ : ComputableInPolyTime cnfToProposition encCNF encProposition :=
    computableInPolyTime_cnfToProposition
  polytime [FormulaCompoundOrder.ofCompoundOrder]

/-- Polynomial-time many-one reduction `DivisibleOrderMatching ≤ₚ FormulaDivisibleOrderMatching`. -/
theorem polyTimeReducible_DivisibleOrderMatching_Formula :
    PolyTimeReducible encOrderList encFormulaOrderList
      DivisibleOrderMatching FormulaDivisibleOrderMatching :=
  ⟨List.map FormulaCompoundOrder.ofCompoundOrder, by polytime, hasDivisibleMatch_iff_formula_map⟩

/-! ### CNF specializations of Theorem 26.6(i)-(ii) -/

/-- **LP objective equivalence** (CNF specialization)
[PennockSami2007, Theorem 26.6(i) proof, pp. 660-661]. -/
theorem hasDivisibleMatch_iff_exists_pos_sum (O : List CompoundOrder) :
    HasDivisibleMatch O ↔
      ∃ α : Fin O.length → ℝ, (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧
        (∀ ω : ℕ → Bool, 0 ≤ auctioneerPayoff O α ω) ∧
        0 < ∑ i, α i * |(O[i].quantity : ℝ)| := by
  rw [hasDivisibleMatch_iff_formula_map, hasFormulaDivisibleMatch_iff_exists_pos_sum]
  constructor
  · rintro ⟨α, hbounds, hpay, hpos⟩
    refine ⟨fun i => α (i.cast (List.length_map _).symm), fun i => hbounds _, fun ω => ?_, ?_⟩
    · rw [← formulaAuctioneerPayoff_map_ofCompoundOrder]
      exact hpay ω
    · convert hpos using 1
      refine (Finset.sum_equiv (finCongr (List.length_map _)) (fun _ => by simp) fun i _ => ?_).symm
      simp [FormulaCompoundOrder.ofCompoundOrder]
  · rintro ⟨α, hbounds, hpay, hpos⟩
    refine ⟨fun i => α (i.cast (List.length_map _)), fun i => hbounds _, fun ω => ?_, ?_⟩
    · rw [formulaAuctioneerPayoff_map_ofCompoundOrder]
      exact hpay ω
    · convert hpos using 1
      refine Finset.sum_equiv (finCongr (List.length_map _)) (fun _ => by simp) fun i _ => ?_
      simp [FormulaCompoundOrder.ofCompoundOrder]

/-- **Volume-normalized LP feasibility equivalence** (CNF specialization). -/
theorem hasDivisibleMatch_iff_exists_unit_sum (O : List CompoundOrder) :
    HasDivisibleMatch O ↔
      ∃ α : Fin O.length → ℝ, (∀ i, 0 ≤ α i) ∧
        ∑ i, α i * |(O[i].quantity : ℝ)| = 1 ∧
        ∀ ω : ℕ → Bool, 0 ≤ auctioneerPayoff O α ω := by
  rw [hasDivisibleMatch_iff_formula_map, hasFormulaDivisibleMatch_iff_exists_unit_sum]
  constructor
  · rintro ⟨α, hnn, hsum, hpay⟩
    refine ⟨fun i => α (i.cast (List.length_map _).symm), fun i => hnn _, ?_, fun ω => ?_⟩
    · rw [← hsum]
      refine (Finset.sum_equiv (finCongr (List.length_map _)) (fun _ => by simp) fun i _ => ?_).symm
      simp [FormulaCompoundOrder.ofCompoundOrder]
    · rw [← formulaAuctioneerPayoff_map_ofCompoundOrder]
      exact hpay ω
  · rintro ⟨α, hnn, hsum, hpay⟩
    refine ⟨fun i => α (i.cast (List.length_map _)), fun i => hnn _, ?_,
      fun ω => by rw [formulaAuctioneerPayoff_map_ofCompoundOrder]; exact hpay ω⟩
    rw [← hsum]
    refine Finset.sum_equiv (finCongr (List.length_map _)) (fun _ => by simp) fun i _ => ?_
    simp [FormulaCompoundOrder.ofCompoundOrder]

/-- **Small-support rational Farkas certificate** (CNF specialization)
[PennockSami2007, Theorem 26.6(ii) proof, p. 661]. -/
theorem not_hasDivisibleMatch_iff_exists_small_farkas (O : List CompoundOrder) :
    ¬ HasDivisibleMatch O ↔
      ∃ (S : Finset (ℕ → Bool)) (w : (ℕ → Bool) → ℚ),
        S.card ≤ O.length ∧ (∀ ω ∈ S, 0 ≤ w ω) ∧
        ∀ i : Fin O.length, O[i].quantity ≠ 0 →
          0 < ∑ ω ∈ S, (w ω : ℝ) * orderPayoff O[i] ω := by
  rw [hasDivisibleMatch_iff_formula_map, not_hasFormulaDivisibleMatch_iff_exists_small_farkas]
  simp only [List.length_map]
  refine exists₂_congr fun S w => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h i hi
    have h' := h (i.cast (List.length_map _).symm)
      (by simpa [FormulaCompoundOrder.ofCompoundOrder] using hi)
    simpa only [Fin.getElem_fin, Fin.val_cast, List.getElem_map,
      formulaOrderPayoff_ofCompoundOrder] using h'
  · intro h i hi
    have h' := h (i.cast (List.length_map _))
      (by simpa [FormulaCompoundOrder.ofCompoundOrder] using hi)
    simpa only [Fin.getElem_fin, Fin.val_cast, List.getElem_map,
      formulaOrderPayoff_ofCompoundOrder] using h'

/-- **Small-constraint infeasibility characterization** (CNF specialization)
[PennockSami2007, Theorem 26.6(ii) proof, p. 661]. -/
theorem not_hasDivisibleMatch_iff_exists_small_subset (O : List CompoundOrder) :
    ¬ HasDivisibleMatch O ↔
      ∃ S : Finset (ℕ → Bool), S.card ≤ O.length ∧ ¬ HasDivisibleMatchOn O S := by
  rw [hasDivisibleMatch_iff_formula_map, not_hasFormulaDivisibleMatch_iff_exists_small_subset]
  simp only [List.length_map, hasDivisibleMatchOn_iff_formula_map]

/-- **Divisible compound order matching (CNF specialization) belongs to `coNP`**
[PennockSami2007, Theorem 26.6(ii), pp. 660-661]. -/
theorem DivisibleOrderMatching_mem_coNP :
    DivisibleOrderMatching ∈ coNP encOrderList :=
  polyTimeReducible_DivisibleOrderMatching_Formula.mem_coNP
    FormulaDivisibleOrderMatching_mem_coNP

/-! ### Native `coNP`-hardness and `coNP`-completeness (Theorem 26.6(ii), p. 661) -/

/-- The single-order reduction `φ ↦ [⟨1, 1 / 2, φ, []⟩]` from `UNSAT` to
`DivisibleOrderMatching` [PennockSami2007, Theorem 26.6(ii) proof, p. 661]. -/
private def unsatToOrderMatching (φ : CNF ℕ) : List CompoundOrder :=
  [⟨1, 1 / 2, φ, []⟩]

private theorem unsatToOrderMatching_mem_iff (φ : CNF ℕ) :
    φ ∈ UNSAT ↔ unsatToOrderMatching φ ∈ DivisibleOrderMatching := by
  let o : CompoundOrder := ⟨1, 1 / 2, φ, []⟩
  change ¬ φ.Satisfiable ↔ HasDivisibleMatch [o]
  have hpay_single (α : Fin [o].length → ℝ) (ω : ℕ → Bool) :
      auctioneerPayoff [o] α ω = -(α ⟨0, by simp⟩) * orderPayoff o ω := by
    simp only [auctioneerPayoff]
    exact Fin.sum_univ_one fun i : Fin 1 => -(α i) * orderPayoff [o][i] ω
  constructor
  · intro hunsat
    refine ⟨fun _ => 1, fun _ => ⟨by norm_num, le_rfl⟩, ⟨⟨0, by simp⟩, by simp [o]⟩, fun ω => ?_⟩
    have hfalse : φ.eval ω = false := by
      cases h : φ.eval ω
      · rfl
      · exact absurd ⟨ω, h⟩ hunsat
    rw [hpay_single]
    simp only [orderPayoff, o, CNF.eval_nil, ↓reduceIte, hfalse, Bool.false_eq_true]
    norm_num
  · rintro ⟨α, -, ⟨⟨k, hk⟩, hi₀⟩, hpay⟩ ⟨ω, hω⟩
    have hk0 : k = 0 := by simp only [List.length_singleton] at hk; omega
    subst hk0
    have h := hpay ω
    rw [hpay_single] at h
    simp only [orderPayoff, o, CNF.eval_nil, ↓reduceIte, hω] at h
    have h0 : (⟨0, hk⟩ : Fin [o].length) = 0 := rfl
    rw [h0] at hi₀
    have hα0 : 0 < α 0 := pos_of_mul_pos_left hi₀ (abs_nonneg _)
    norm_num at h
    linarith

private theorem computableInPolyTime_unsatToOrderMatching :
    ComputableInPolyTime unsatToOrderMatching encCNF encOrderList := by
  polytime [unsatToOrderMatching]

/-- Polynomial-time many-one reduction `UNSAT ≤ₚ DivisibleOrderMatching`
[PennockSami2007, Theorem 26.6(ii) proof, p. 661]. -/
theorem polyTimeReducible_UNSAT_DivisibleOrderMatching :
    PolyTimeReducible encCNF encOrderList UNSAT DivisibleOrderMatching :=
  ⟨unsatToOrderMatching, computableInPolyTime_unsatToOrderMatching, unsatToOrderMatching_mem_iff⟩

/-- **Divisible compound order matching (CNF specialization) is `coNP`-hard**
[PennockSami2007, Theorem 26.6(ii), pp. 660-661]. -/
theorem DivisibleOrderMatching_coNPHard :
    coNPHard encOrderList DivisibleOrderMatching :=
  CookLevin.UNSAT_coNPComplete.2.trans polyTimeReducible_UNSAT_DivisibleOrderMatching

/-- **Theorem 26.6(ii) (CNF specialization)** ([PennockSami2007, pp. 660-661]): the divisible
order-matching problem for CNF compound conditional securities with unlimited base events is
**`coNP`-complete**. -/
theorem DivisibleOrderMatching_coNPComplete :
    coNPComplete encOrderList DivisibleOrderMatching :=
  ⟨DivisibleOrderMatching_mem_coNP, DivisibleOrderMatching_coNPHard⟩

/-- Polynomial-time many-one reduction `UNSAT ≤ₚ FormulaDivisibleOrderMatching`
[PennockSami2007, Theorem 26.6(ii) proof, p. 661]. -/
theorem polyTimeReducible_UNSAT_FormulaDivisibleOrderMatching :
    PolyTimeReducible encCNF encFormulaOrderList UNSAT FormulaDivisibleOrderMatching :=
  polyTimeReducible_UNSAT_DivisibleOrderMatching.trans
    polyTimeReducible_DivisibleOrderMatching_Formula

/-- **General divisible compound order matching is `coNP`-hard**
[PennockSami2007, Theorem 26.6(ii), pp. 660-661]. -/
theorem FormulaDivisibleOrderMatching_coNPHard :
    coNPHard encFormulaOrderList FormulaDivisibleOrderMatching :=
  DivisibleOrderMatching_coNPHard.trans
    polyTimeReducible_DivisibleOrderMatching_Formula

/-- **Theorem 26.6(ii)** ([PennockSami2007, pp. 660-661]): the divisible order-matching problem
for general Boolean-formula compound conditional securities (`Proposition ℕ`) with unlimited base
events is **`coNP`-complete**. -/
theorem FormulaDivisibleOrderMatching_coNPComplete :
    coNPComplete encFormulaOrderList FormulaDivisibleOrderMatching :=
  ⟨FormulaDivisibleOrderMatching_mem_coNP, FormulaDivisibleOrderMatching_coNPHard⟩

end Cslib.GameTheory.PredictionMarket
