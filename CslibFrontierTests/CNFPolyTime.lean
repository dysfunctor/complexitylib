/-
Copyright (c) 2026 Samuel Schlesinger, Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Anton Kovsharov
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.PolyTime.CNF.GreedyParityContext
import CslibFrontier.Foundations.Data.BitString.List.Dot
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# Polynomial-time CNF construction, encoding, and greedy parity search tests

Consolidated polynomial-time, encoding-layout (`encOccurrence`, `encSelectBestAcc`),
declared-variable model-counting, and boundary tests for CNF constructions and greedy parity
search.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Merged.CNFPolyTime

namespace CslibFrontierTests.CNFPolyTime

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

example {V : Type} [DecidableEq V] (enc : V ↪ List Bool) :
    ComputableInPolyTime
      (fun p : List V × V => CNF.exactlyOne p.1 ++ [Clause.imp p.1 p.2])
      (encProd (encList enc) enc) (encList (encList (encProd enc encBool))) := by
  fun_prop

-- Enumeration uses unary indices, while the resulting SAT instance has binary labels.
example : ComputableInPolyTime (fun n => CNF.exactlyOne (List.range n))
    encUnary encCNF := by
  have h := (CNF.computableInPolyTime_relabel (f := id)
    ComputableInPolyTime.unary_to_binary).comp
    ((CNF.computableInPolyTime_exactlyOne encUnary).comp
      ComputableInPolyTime.range)
  simpa only [Function.comp_def, CNF.relabel_id, encCNF] using h

-- Computability of relabelling does not require the renaming to be injective.
example : ComputableInPolyTime (CNF.relabel fun _ : ℕ => 0) encCNF encCNF := by
  fun_prop

-- Evaluation composes without unfolding `CNF.eval`, `Clause.eval` or `Literal.eval`: the
-- assignment needs a certificate as a function of the input and the variable.
example {V : Type} (enc : V ↪ List Bool) {σ : List Bool → V → Bool}
    (hσ : ComputableInPolyTime (fun p : List Bool × V => σ p.1 p.2) (encProd encBits enc)
      encBool) :
    ComputableInPolyTime (fun p : CNF V × List Bool => p.1.eval (σ p.2) && !p.1.isEmpty)
      (encProd (encCNFOver enc) encBits) encBool := by
  have hσ' : ComputableInPolyTime (fun p : (CNF V × List Bool) × V => σ p.1.2 p.2)
      (encProd (encProd (encCNFOver enc) encBits) enc) encBool := by fun_prop
  fun_prop

-- An arbitrary assignment still needs its own certificate.
example {V : Type} (_enc : V ↪ List Bool) (_σ : List Bool → V → Bool) : True := by
  fail_if_success
    have : ComputableInPolyTime (fun p : CNF V × List Bool => p.1.eval (_σ p.2))
        (encProd (encCNFOver _enc) encBits) encBool := by fun_prop
  trivial

example : CNF.exactlyOne ([] : List ℕ) = [[]] := rfl

example : (CNF.exactlyOne [7, 7]).eval (fun _ => true) = true := rfl

example : (CNF.exactlyOne [7, 9]).eval (fun _ => true) = false := rfl

-- Occurrences record clause and literal positions, keeping repeated literals.
example : occurrences [[(7, true), (7, true)], [(9, false)]] =
    [⟨0, 0, (7, true)⟩, ⟨0, 1, (7, true)⟩, ⟨1, 0, (9, false)⟩] := by decide

-- The occurrence record has the same encoded words as the right-nested tuple
-- `(clause, pos, lit)`.
example {V : Type} (enc : V ↪ List Bool) (o : Occurrence V) :
    encOccurrence enc o = encProd encUnary (encProd encUnary (encProd enc encBool))
      (o.clause, o.pos, o.lit) := rfl

-- Field reads compose through the generated rules without unfolding the encoding.
example {α V : Type} {encA : α ↪ List Bool} (enc : V ↪ List Bool) {f : α → Occurrence V}
    (hf : ComputableInPolyTime f encA (encOccurrence enc)) :
    ComputableInPolyTime (fun a => ((f a).clause, (f a).lit.1)) encA (encProd encUnary enc) := by
  fun_prop

end CslibFrontierTests.CNFPolyTime

end CslibFrontierTests.Merged.CNFPolyTime

namespace CslibFrontierTests.Merged.CNFGreedyParityContext

open Finset Cslib.BitString Cslib.GenericRAM Cslib.Logic.PL Cslib.Logic.PL.CNF Turing.MultiTapeTM

namespace CslibFrontierTests.CNFGreedyParityContext

-- The first context component chooses a unit clause or a tautology; the remaining bits are
-- retained runtime data. The same native counter handles both choices and all payload lengths.
private abbrev Context := Bool × List Bool
private def encContext : Context ↪ List Bool := encProd encBool encBits

private def count (p : Context × List (List Bool)) : ℕ :=
  if p.1.1 then 2 else if p.2.flatten.count true = 0 then 2 else 1

private theorem count_polyTime :
    ComputableInPolyTime count (encProd encContext (encList encBits)) encNat := by
  unfold count encContext
  fun_prop

private noncomputable def cert := NativeCertificate.ofPolyTime count_polyTime

private def unitContext : Context := (false, [])
private def tautContext : Context := (true, [true, false])

-- Context changes actual execution, including the final count. Enumeration ties still retain
-- the first row after the unit clause has been enforced.
example :
    selectBestTestRow (fun r => count (unitContext, r)) 1 1 [] = [true] ∧
    selectBestTestRow (fun r => count (tautContext, r)) 1 1 [] = [false] ∧
    greedyParityRows (fun r => count (unitContext, r)) 1 1 1 [] =
      [[true], [false], [false]] ∧
    greedyParityRows (fun r => count (tautContext, r)) 1 1 1 [] =
      [[false], [false], [false]] ∧
    (count (unitContext, greedyParityRows (fun r => count (unitContext, r)) 1 1 1 []) = 1 ∧
      count (tautContext, greedyParityRows (fun r => count (tautContext, r)) 1 1 1 []) = 2) := by
  decide

-- The joint runtime encoding charges every captured payload bit even with no outer rounds.
theorem context_encoding_charges_payload (payload : List Bool) :
    (GreedyContext.encGreedyInput (encProd encBool encBits)
      ((false, payload), 0, 1, 1, [])).length =
    (GreedyContext.encGreedyInput (encProd encBool encBits)
      ((false, []), 0, 1, 1, [])).length + 2 * payload.length := by
  simp only [GreedyContext.encGreedyInput, length_encProd, encBits_apply, List.length_nil]
  omega

-- Arbitrarily long captured payloads remain in the encoded joint input even at zero rounds, and
-- the empty tuple space has a zero-row fallback while P = 0 has one empty tuple.
example :
    (GreedyContext.encGreedyInput encContext
      ((false, List.replicate 11 true), 0, 1, 1, [])).length =
      (GreedyContext.encGreedyInput encContext (unitContext, 0, 1, 1, [])).length + 22 ∧
    greedyParityRows (fun r => count ((false, List.replicate 11 true), r)) 0 1 1 [[true]] =
      [[true]] ∧
    selectBestTestRow (fun r => count (unitContext, r)) 0 1 [[true]] = [] ∧
    selectBestTestRow (fun r => count (tautContext, r)) 3 0 [] = [false, false, false] := by
  decide

-- This is one joint-input certificate, not a separate certificate selected for each context.
example : ComputableInPolySpace
    (fun a : Context × ℕ × ℕ × ℕ × List (List Bool) =>
      greedyParityRows (fun r => count (a.1, r)) a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
    (GreedyContext.encGreedyInput encContext) (encList encBits) :=
  GreedyContext.computableInPolySpace_greedy cert
    (NativeCertificate.ofPolyTime_isPolynomial count_polyTime).2

-- External `module` usability of certificate-level `.space`/`.time` bounds without `import all`.
example :
    PolyBounded (fun a => (GreedyContext.encInput encContext a).length)
      (GreedyContext.selectCertificate cert).space ∧
    PolyBounded (fun a => (GreedyContext.encGreedyInput encContext a).length)
      (GreedyContext.greedyCertificate cert).space ∧
    (∃ poly : ℕ → ℕ, Cslib.PolynomiallyBounded poly ∧
      (∀ c m rows,
        let a := (c, m, 0, rows)
        (GreedyContext.selectCertificate cert).time a ≤
          2 * (poly (GreedyContext.encInput encContext a).length +
            cert.time (c, rows ++ [List.replicate m false]))) ∧
      (∀ c m rows,
        let a := (c, 0, m, 0, rows)
        (GreedyContext.greedyCertificate cert).time a ≤
          2 * (poly (GreedyContext.encGreedyInput encContext a).length +
            cert.time (c, rows ++ [List.replicate m false])))) := by
  have hSp := (NativeCertificate.ofPolyTime_isPolynomial count_polyTime).2
  obtain ⟨p₁, hp₁, -, hB₁⟩ := GreedyContext.selectCertificate_bounds cert hSp
  obtain ⟨p₂, hp₂, -, hB₂⟩ := GreedyContext.greedyCertificate_bounds cert hSp
  have hm0 (m j : ℕ) : materializeTestRow m (decodeTestTuple m 0 j) = List.replicate m false := by
    simp only [decodeTestTuple_zero_right, materializeTestRow, List.foldl_nil, List.map_const',
      List.length_range]
  refine ⟨GreedyContext.polyBounded_selectCertificate_space cert hSp,
    GreedyContext.polyBounded_greedyCertificate_space cert hSp,
    fun L => p₁ L + p₂ L, hp₁.add hp₂, fun c m rows => ?_, fun c m rows => ?_⟩
  · have h := (hB₁ (c, m, 0, rows)).2 (cert.time (c, rows ++ [List.replicate m false]))
      (fun j _ => by rw [hm0])
    simp only [candidateTupleCount_zero_right] at h; dsimp only; omega
  · have h := (hB₂ (c, 0, m, 0, rows)).2 (cert.time (c, rows ++ [List.replicate m false]))
      (fun i hi j _ => by cases Nat.eq_zero_of_le_zero hi; rw [greedyParityRowsAt_zero, hm0])
    simp only [candidateTupleCount_zero_right] at h; dsimp only; omega

private def formula (c : Context) : CNF (Fin 1) :=
  if c.1 then [[(0, true), (0, false)]] else [[(0, true)]]

-- A finite bounded-candidate agreement check, including all retained-row prefixes of this run.
private theorem count_agrees (c : Context) (rows : List (List Bool))
    (hwidth : ∀ r ∈ rows, r.length = (formula c).length) (hlen : rows.length ≤ 3) :
    count (c, rows) = numPassing (formula c).violations (rows.map (ofList (formula c).length)) := by
  rcases c with ⟨b, payload⟩
  cases b <;> simp only [formula, Bool.false_eq_true, ↓reduceIte, List.length_cons,
    List.length_nil, Nat.zero_add] at hwidth ⊢
  all_goals
    have hrow (r : List Bool) (hr : r ∈ rows) : r = [false] ∨ r = [true] := by
      have h := hwidth r hr
      rcases r with _ | ⟨x, r⟩
      · simp only [List.length_nil] at h; omega
      · have hrnil : r = [] := List.eq_nil_of_length_eq_zero (by simpa using Nat.succ.inj h)
        subst r
        cases x <;> simp
    clear hwidth
    rcases rows with _ | ⟨r₁, rows⟩
    · dsimp only [count]; rfl
    · rcases hrow r₁ (by simp) with rfl | rfl
      all_goals
        rcases rows with _ | ⟨r₂, rows⟩
        · dsimp only [count]; rfl
        · rcases hrow r₂ (by simp) with rfl | rfl
          all_goals
            rcases rows with _ | ⟨r₃, rows⟩
            · dsimp only [count]; rfl
            · rcases hrow r₃ (by simp) with rfl | rfl
              all_goals
                have : rows = [] := List.eq_nil_of_length_eq_zero (by
                  simp only [List.length_cons] at hlen
                  omega)
                subst rows
                dsimp only [count]
                rfl

private theorem support (c : Context) (σ : Fin 1 → Bool) (heval : (formula c).eval σ = false) :
    (formula c).length ≤ 1 * weight ((formula c).violations σ) := by
  have hne : (formula c).violations σ ≠ 0 := fun h =>
    Bool.false_ne_true (heval.symm.trans ((CNF.violations_eq_zero_iff _ _).mp h))
  have hw : weight ((formula c).violations σ) ≠ 0 := by
    rw [weight_eq_hammingNorm, ne_eq, hammingNorm_eq_zero]
    exact hne
  have hlen : (formula c).length = 1 := by unfold formula; split <;> rfl
  omega

-- Pointwise correctness is reused on both formulas, with the same executable counter.
example (c : Context) :
    count (c, greedyParityRows (fun r => count (c, r)) 1 (formula c).length 1 []) =
      #{σ : Fin 1 → Bool | (formula c).eval σ = true} := by
  exact GreedyContext.count_greedy_eq_card_sat count c (formula c) (by decide) (by decide)
    (fun _ h => nomatch h) (fun rows hw hl _ => count_agrees c rows hw (by simpa using hl))
    (fun σ _ he => support c σ he)

-- Counterexamples when the counter is mismatched, `P = 0`, or `|V| = 0`.
example :
    (let bad := fun _ : Context × List (List Bool) => 9;
      bad (unitContext, greedyParityRows (fun r => bad (unitContext, r)) 1 1 1 []) = 9 ∧
        #{σ : Fin 1 → Bool | (formula unitContext).eval σ = true} = 1) ∧
    (count (unitContext, greedyParityRows (fun r => count (unitContext, r)) 1 1 0 []) = 2 ∧
      #{σ : Fin 1 → Bool | (formula unitContext).eval σ = true} = 1) ∧
    (let φ : CNF (Fin 0) := [[]];
      let ctr := fun rows : List (List Bool) =>
        numPassing φ.violations (rows.map (ofList φ.length));
      ctr (greedyParityRows ctr 0 1 1 []) = 1 ∧
        #{σ : Fin 0 → Bool | φ.eval σ = true} = 0) := by
  decide

end CslibFrontierTests.CNFGreedyParityContext

end CslibFrontierTests.Merged.CNFGreedyParityContext

namespace CslibFrontierTests.Merged.CNFGreedyParitySearch

open Finset Cslib.BitString Cslib.GenericRAM Cslib.Logic.PL Cslib.Logic.PL.CNF Turing.MultiTapeTM

namespace CslibFrontierTests.CNFGreedyParitySearch

-- `encSelectBestAcc` preserves the exact encoded words of the former tuple encoding.
example (acc : SelectBestAcc) :
    encSelectBestAcc acc =
      encProd (encProd encUnary encUnary)
        (encProd (encList encBits) (encSilentOption (encProd encBits encNat)))
        (acc.dims, acc.rows, acc.best) :=
  rfl

-- Boundary regimes: P = 0 yields 1 empty candidate and an all-false row; m = 0 and n = 0 are total.
theorem boundary_empty_tuple :
    candidateTupleCount 5 0 = 1 ∧
    decodeTestTuple 5 0 0 = [] ∧
    materializeTestRow 5 (decodeTestTuple 5 0 0) = [false, false, false, false, false] ∧
    selectBestTestRow List.length 3 0 [] = [false, false, false] ∧
    candidateTupleCount 0 2 = 0 ∧
    decodeTestTuple 0 2 99 = [(0, false), (0, false)] ∧
    materializeTestRow 0 [(0, true), (1, true)] = [] ∧
    selectBestTestRow (fun _ => 7) 0 2 [] = [] ∧
    greedyParityRows (fun _ => 0) 0 3 2 [[true, false, true]] = [[true, false, true]] :=
  ⟨rfl, rfl, rfl, by decide, by decide, by decide, rfl, by decide, rfl⟩

-- Base-2m codec round-trips, mod-2 cancellation in `materializeTestRow`, out-of-range clause
-- indices, and concrete bridge to `Cslib.BitString.testRow`.
example :
    encodeTestTuple 3 [(2, true), (0, false), (1, true)] = 113 ∧
    decodeTestTuple 3 3 113 = [(2, true), (0, false), (1, true)] ∧
    ((List.range (candidateTupleCount 2 2)).map fun j =>
      encodeTestTuple 2 (decodeTestTuple 2 2 j)) = List.range 16 ∧
    materializeTestRow 3 [(0, true), (2, true), (0, true), (1, false)] = [false, false, true] ∧
    (materializeTestRow 3 [(0, true), (2, true), (0, true), (1, false)]).count true = 1 ∧
    materializeTestRow 2 [(0, true), (5, true)] = [true, false] ∧
    (let γ : Fin 3 → Fin 3 × Bool := ![(0, true), (2, true), (0, true)];
      materializeTestRow 3 (List.ofFn fun r => ((γ r).1.val, (γ r).2)) = List.ofFn (testRow γ) ∧
        List.ofFn (testRow γ) = [false, false, true]) := by
  decide

-- Enumeration-order tie-breaking: j = 1 ([true, false]) and j = 3 ([false, true]) tie at count 2;
-- selectBestTestRow must pick the earlier index j = 1 rather than j = 3.
private def tieCount : List (List Bool) → ℕ
  | [[true, false]] | [[false, true]] => 2
  | _ => 5
example :
    (decodeTestTuple 2 1 1 = [(0, true)] ∧ decodeTestTuple 2 1 3 = [(1, true)]) ∧
    selectBestTestRow tieCount 2 1 [] = [true, false] := by decide

-- Concrete 2-variable CNF φ = x₀ ∧ x₁: executable list-based common-zero counter on all 4 inputs.
private def twoVarViolations : List (List Bool) :=
  [[true, true], [true, false], [false, true], [false, false]]
private def rowPassesList (row v : List Bool) : Bool :=
  !listDot row v
private def twoVarCountSys (rows : List (List Bool)) : ℕ :=
  (twoVarViolations.filter fun v => rows.all fun r => rowPassesList r v).length

example :
    twoVarCountSys [] = 4 ∧
    twoVarCountSys (greedyParityRows twoVarCountSys 2 2 2 []) = 1 ∧
    (greedyParityRows twoVarCountSys 2 2 2 []).length = 6 ∧
    (greedyParityRows twoVarCountSys 2 2 2 []).all
      (fun r => decide (r.length = 2 ∧ r.count true ≤ 2)) = true := by
  decide

-- Nonvacuous instantiation of numPassing_greedyParityRows_fin on twoVarAnd : CNF (Fin 2).
private def twoVarAnd : CNF (Fin 2) := [[(0, true)], [(1, true)]]
private theorem twoVarAnd_init_bound (σ : Fin 2 → Bool)
    (_ : PassesTests twoVarAnd.violations ([].map (ofList twoVarAnd.length)) σ)
    (heval : twoVarAnd.eval σ = false) :
    twoVarAnd.length ≤ 2 * weight (twoVarAnd.violations σ) := by
  have hne : twoVarAnd.violations σ ≠ 0 := fun h0 =>
    Bool.false_ne_true (heval.symm.trans ((CNF.violations_eq_zero_iff _ _).mp h0))
  have hw : weight (twoVarAnd.violations σ) ≠ 0 := by
    rw [weight_eq_hammingNorm, ne_eq, hammingNorm_eq_zero]; exact hne
  change 2 ≤ 2 * weight (twoVarAnd.violations σ); omega

example :
    let countSys := fun rows : List (List Bool) =>
      numPassing twoVarAnd.violations (rows.map (ofList twoVarAnd.length))
    let finalRows := greedyParityRows countSys 2 twoVarAnd.length 2 []
    countSys finalRows = #{σ : Fin 2 → Bool | twoVarAnd.eval σ = true} ∧
      #{σ : Fin 2 → Bool |
        PassesTests twoVarAnd.violations (finalRows.map (ofList twoVarAnd.length)) σ ∧
          twoVarAnd.eval σ = false} = 0 :=
  numPassing_greedyParityRows_fin twoVarAnd (by omega) (by omega) []
    (fun _ h => nomatch h) twoVarAnd_init_bound

-- Capacity-guarded Theorem 2.2 counter returning 999 if rows.length > 6 or any row has weight > 2.
private def guardedTwoVarCount (rows : List (List Bool)) : ℕ :=
  if rows.length ≤ 6 ∧ rows.all (fun r => decide (r.count true ≤ 2)) then
    numPassing twoVarAnd.violations (rows.map (ofList twoVarAnd.length))
  else 999
example :
    guardedTwoVarCount (List.replicate 7 [false, false]) = 999 ∧
    guardedTwoVarCount [[true, true, true]] = 999 ∧
    guardedTwoVarCount (greedyParityRows guardedTwoVarCount (Fintype.card (Fin 2))
      twoVarAnd.length 2 []) = #{σ : Fin 2 → Bool | twoVarAnd.eval σ = true} := by
  refine ⟨by decide, by decide, ?_⟩
  refine countSys_greedyParityRows_eq_card_sat twoVarAnd (by decide) (by omega)
    (fun _ h => nomatch h) (fun rows _ hlen hwt => ?_) twoVarAnd_init_bound
  have hlen' : rows.length ≤ 6 := by simpa only [List.length_nil, Fintype.card_fin] using hlen
  have hall : rows.all (fun r => decide (r.count true ≤ 2)) = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true ((hwt r hr).elim (fun h => nomatch h) id)
  simp only [guardedTwoVarCount, hlen', hall, and_self, ↓reduceIte]

-- Concrete NativeCertificate instantiation for ComputableInOWithOutput and ComputableInPolySpace
-- bounds.
private noncomputable def zeroCountCert :
    NativeCertificate (fun _ : List (List Bool) => 0) (encList encBits) encNat :=
  NativeCertificate.const 0

-- Compositional fun_prop check for candidate decoding + mod-2 row materialization, plus
-- ComputableInOWithOutput and ComputableInPolySpace bounds.
example :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => materializeTestRow p.1.1 (decodeTestTuple p.1.1 p.1.2 p.2))
      (encProd (encProd encUnary encUnary) encNat) encBits ∧
    (∃ poly : ℕ → ℕ, Cslib.PolynomiallyBounded poly ∧
      ComputableInOWithOutput
        (fun a : ℕ × ℕ × List (List Bool) => selectBestTestRow (fun _ => 0) a.1 a.2.1 a.2.2)
        encSelectBestIn encBits
        (fun a => (candidateTupleCount a.1 a.2.1 + 1) *
          (poly (encSelectBestIn a).length + ((encList encBits a.2.2).length + (2 * a.1 + 1))))
        (fun a => poly (encSelectBestIn a).length)) ∧
    ComputableInPolySpace (fun a : ℕ × ℕ × ℕ × List (List Bool) =>
      greedyParityRows (fun _ => 0) a.1 a.2.1 a.2.2.1 a.2.2.2) encGreedyIn (encList encBits) := by
  refine ⟨by fun_prop, ?_, computableInPolySpace_greedyParityRows zeroCountCert .self⟩
  refine computableInO_selectBestTestRow zeroCountCert .self
    (fun a => (encList encBits a.2.2).length + (2 * a.1 + 1)) fun a j _ => ?_
  change (encList encBits (a.2.2 ++ [materializeTestRow a.1 (decodeTestTuple a.1 a.2.1 j)])).length
    ≤ _
  simp only [encList_append, List.length_append, encList_cons, encList_nil, List.append_nil,
    length_delimit, encBits_apply, length_materializeTestRow]; omega

end CslibFrontierTests.CNFGreedyParitySearch

end CslibFrontierTests.Merged.CNFGreedyParitySearch

namespace CslibFrontierTests.CNFDeclaredCount

open Cslib.Logic.PL

-- The ambient variable type and the declared set can both be empty.
theorem empty_declared_count : CNF.modelCountOn ([] : CNF Empty) ∅ = 1 := by decide

-- Other declared and occurring model counts across unit, tautological and undeclared variables.
example (n : ℕ) :
    CNF.modelCountOn ([[]] : CNF Empty) ∅ = 0 ∧
    CNF.modelCountOn ([] : CNF (Fin 0)) Finset.univ = 1 ∧
    CNF.modelCountOn ([] : CNF (Fin n)) Finset.univ = 2 ^ n ∧
    CNF.modelCountOn ([[]] : CNF ℕ) (Finset.range 4) = 0 ∧
    CNF.modelCountOn ([[(0, true)]] : CNF ℕ) (Finset.range 3) = 4 ∧
    CNF.modelCountOn ([[(1, true)]] : CNF (Fin 3)) Finset.univ = 4 ∧
    CNF.modelCount ([[(0, true)]] : CNF ℕ) = 1 ∧
    CNF.modelCount ([] : CNF ℕ) = 1 ∧
    CNF.modelCountOn ([[(0, true), (0, false)]] : CNF ℕ) (Finset.range 3) =
      CNF.modelCountOn ([] : CNF ℕ) (Finset.range 3) ∧
    (let φ : CNF ℕ := [[(0, true)]];
      ¬φ.vars.toFinset ⊆ (∅ : Finset ℕ) ∧
        φ.modelCountOn ∅ ≠ 2 ^ ((∅ : Finset ℕ).card - φ.numVars) * φ.modelCount) :=
  ⟨by decide, by decide, by simp, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide⟩

private def repeated : CNF ℕ :=
  [[(9, true), (9, true), (1000000000000, false)],
    [(9, true), (9, true), (1000000000000, false)]]

-- Dense renaming keeps literal order, repeats, and clause widths while contrasting with
-- first-occurrence `compact`.
example :
    repeated.relabel repeated.distinctVars.idxOf =
      [[(0, true), (0, true), (1, false)], [(0, true), (0, true), (1, false)]] ∧
    repeated.compact =
      [[(0, true), (0, true), (2, false)], [(0, true), (0, true), (2, false)]] ∧
    repeated.modelCount = 3 ∧
    (repeated.relabel repeated.distinctVars.idxOf).vars.toFinset = Finset.range 2 ∧
    (repeated.relabel repeated.distinctVars.idxOf).modelCountOn (Finset.range 2) = 3 ∧
    CNF.modelCountOn (CNF.relabel (CNF.distinctVars ([] : CNF ℕ)).idxOf []) (Finset.range 0) = 1 ∧
    (repeated.relabel repeated.distinctVars.idxOf).map List.length = repeated.map List.length := by
  decide

universe u

-- The transport preserves the raw width contract, rather than deduplicating literals.
example {V : Type u} [DecidableEq V] (φ : CNF V) :
    (φ.relabel φ.distinctVars.idxOf).map List.length = φ.map List.length := by
  simp [CNF.relabel, Clause.relabel]

end CslibFrontierTests.CNFDeclaredCount
