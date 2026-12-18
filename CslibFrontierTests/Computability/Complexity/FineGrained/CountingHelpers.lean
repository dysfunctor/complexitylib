/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.FineGrained.BinaryWeightedCounting
import CslibFrontier.Computability.Complexity.FineGrained.CountingTreeBound
import CslibFrontier.Computability.Complexity.FineGrained.MaxSAT.Histogram
import CslibFrontier.Computability.Complexity.FineGrained.SharpThreeOccurrenceReduction

/-!
# Fine-Grained Counting, Normalized Leaves, MaxSAT Histogram, and 3-Occurrence Tests

Consolidated concrete weighted counting, normalized leaf search, MaxSAT histogram, and
3-occurrence reduction tests.
-/

set_option linter.privateModule false
namespace Cslib.Complexity.BinaryWeightedCountingTests

open Cslib.Logic.PL Cslib.Circuits.Frontier Cslib.Circuits.Frontier.ClauseNetwork
  Turing.MultiTapeTM Cslib.GenericRAM BinaryWeightedCounting

/-- One unary relation whose two table entries are part of the input. -/
def weightedVariable : CSP (List ℕ) ℕ := [⟨[5, 13], [0]⟩]

private theorem tableWeight_polyTime (w : List Bool) :
    ComputableInPolyTime (fun table : List ℕ => ExplicitTensorNetwork.entry table w)
      (encList encNat) encNat :=
  ComputableInPolyTime.listGetDWithInput ComputableInPolyTime.id'
    (ComputableInPolyTime.const (BitString.lsbValue w)) 0

example : weightedVariable.partitionFunction ExplicitTensorNetwork.entry = 18 := by decide

example : guard 1 16 1 ExplicitTensorNetwork.entry weightedVariable = true := by decide

example : count 1 16 1 ExplicitTensorNetwork.entry weightedVariable = 18 := by
  rw [count_eq (by decide) (by decide)]
  decide

example : count 1 0 1 ExplicitTensorNetwork.entry weightedVariable = 0 := by decide

example : count 1 16 1 ExplicitTensorNetwork.entry ([] : CSP (List ℕ) ℕ) = 1 := count_nil ..

example : count 1 16 1 ExplicitTensorNetwork.entry [⟨[5, 13], []⟩] = 0 := by decide

-- The supplied local weight certificate produces an ordinary native machine for the input tables.
example : ComputableInOWithOutput (count 1 16 1 ExplicitTensorNetwork.entry)
    (encCSP (encList encNat) encNat) encNat
    (certificate (encList encNat) 1 16 1 ExplicitTensorNetwork.entry
      (fun w _ => tableWeight_polyTime w)).time
    (certificate (encList encNat) 1 16 1 ExplicitTensorNetwork.entry
      (fun w _ => tableWeight_polyTime w)).space :=
  (certificate (encList encNat) 1 16 1 ExplicitTensorNetwork.entry
    (fun w _ => tableWeight_polyTime w)).computes

-- Per-entry four-bit bounds imply the network's total table-bit budget, with explicit constants.
example : (cspNetwork 1 ExplicitTensorNetwork.entry weightedVariable).2.binaryTableBound ≤
    49 * ((cspNetwork 1 ExplicitTensorNetwork.entry weightedVariable).2.numEdges + 1) ^ 3 := by
  apply binaryTableBound_cspNetwork_le 2 (by decide)
  intro c hc w hw
  have hc' : c = ⟨[5, 13], [0]⟩ := by simpa [weightedVariable] using hc
  subst c
  apply ExplicitTensorNetwork.size_entry_le
  decide

end Cslib.Complexity.BinaryWeightedCountingTests

namespace Cslib.Complexity.CountingNormalizedLeavesTests

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Logic.PL.CNF.Sparsification
open Cslib.Logic.PL.ClauseSet.Sparsification Cslib.Complexity.CountingSparsify

/-- A bounded declared-variable provider that is exact only below the promised leaf-length cap. -/
def boundedDeclared (K M : ℕ) (x : ℕ × CNF ℕ) : ℕ :=
  if x.2.length ≤ occBound K M * x.1 + 1 then
    x.2.modelCountOn (Finset.range x.1)
  else 2 ^ x.1

/-- Even on inputs outside its correctness promise, the provider respects the output bound. -/
theorem boundedDeclared_le (K M : ℕ) (x : ℕ × CNF ℕ) :
    boundedDeclared K M x ≤ 2 ^ x.1 := by
  unfold boundedDeclared
  split_ifs
  · unfold CNF.modelCountOn
    refine (Finset.card_filter_le _ _).trans ?_
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      Finset.card_range, le_rfl]
  · exact le_rfl

/-- Long duplicate lists are sparse but violate the provider's size promise. In particular,
the unrestricted sparse-leaf correctness premise is false for this bounded provider. -/
example :
    isSparse (countingThreshold 2) 1 (List.replicate 4 [(0, true)] : CNF ℕ) = true ∧
    boundedDeclared 1 2 (1, List.replicate 4 [(0, true)]) = 2 ∧
    CNF.modelCountOn (List.replicate 4 [(0, true)]) (Finset.range 1) = 1 := by
  decide

private theorem treeBound : CountingTreeBound 2 1 1 0 (by decide) (by decide) :=
  countingTreeBound_of_budget (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem search_boundedDeclared (N : ℕ) {φ : CNF ℕ}
    (hw : ∀ c ∈ φ, c.length ≤ 1) (hsub : φ.vars.toFinset ⊆ Finset.range N) :
    searchDeclaredWith id (fun _ => 2) (fun _ => 1) 1 1
      (normalizeDeclaredLeaf id (boundedDeclared 1 2)) N φ = φ.modelCountOn (Finset.range N) := by
  refine searchDeclaredWith_normalizeDeclaredLeaf_eq_modelCountOn_of_normalized
    (by decide) (by decide) (by decide) le_rfl treeBound ?_ hw hsub
  intro ψ _ _ _ _ hlen
  exact ite_eq_left hlen

/-- Normalized-leaf correctness despite the provider's wrong answer (`8`) on unnormalized duplicate
clauses, tautological-clause disappearance at `N = 3`, zero-variable empty/empty-clause boundaries,
and out-of-range variable rejection. -/
-- The theorem proves correctness although the provider gives 8 on the input itself;
-- the two unused declared variables contribute a factor 4 to the normalized answer.
example :
    searchDeclaredWith id (fun _ => 2) (fun _ => 1) 1 1
      (normalizeDeclaredLeaf id (boundedDeclared 1 2)) 3 (List.replicate 8 [(0, true)]) = 4 ∧
    boundedDeclared 1 2 (3, List.replicate 8 [(0, true)]) = 8 ∧
    -- A tautological clause disappears; its variable and the two unused variables still count.
    searchDeclaredWith id (fun _ => 64) (fun _ => 1) 2 2
      (normalizeDeclaredLeaf id (boundedDeclared 2 64)) 3 [[(0, true), (0, false)]] = 8 ∧
    -- At zero declared variables, the empty formula has one assignment and an empty clause none.
    searchDeclaredWith id (fun _ => 2) (fun _ => 1) 1 1
      (normalizeDeclaredLeaf id (boundedDeclared 1 2)) 0 [] = 1 ∧
    searchDeclaredWith id (fun _ => 2) (fun _ => 1) 1 1
      (normalizeDeclaredLeaf id (boundedDeclared 1 2)) 0 [[]] = 0 ∧
    boundedDeclared 1 2 (0, [[]]) = 0 ∧
    searchDeclaredWith id (fun _ => 2) (fun _ => 1) 1 1
      (normalizeDeclaredLeaf id (boundedDeclared 1 2)) 1 [[(1, true)]] = 0 := by
  have h1 :
      searchDeclaredWith id (fun _ => 2) (fun _ => 1) 1 1
        (normalizeDeclaredLeaf id (boundedDeclared 1 2)) 3 (List.replicate 8 [(0, true)]) = 4 :=
    (search_boundedDeclared 3
      (φ := List.replicate 8 [(0, true)]) (by decide) (by decide)).trans (by decide)
  have h2 :
      searchDeclaredWith id (fun _ => 64) (fun _ => 1) 2 2
        (normalizeDeclaredLeaf id (boundedDeclared 2 64)) 3 [[(0, true), (0, false)]] =
        CNF.modelCountOn [[(0, true), (0, false)]] (Finset.range 3) :=
    searchDeclaredWith_normalizeDeclaredLeaf_eq_modelCountOn_of_normalized
      (NOf := id) (MOf := fun _ : ℕ => 64) (BOf := fun _ : ℕ => 1)
      (K := 2) (k := 2) (p := 3) (φ := [[(0, true), (0, false)]])
      (h := boundedDeclared 2 64) (L_coeff := countingDepthCoeff 2 64)
      (by decide) (by decide) (by decide) le_rfl
      (countingTreeBound_of_budget (M := 64) (K := 2) (B := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide))
      (fun _ _ _ _ _ hlen => ite_eq_left hlen) (by decide) (by decide)
  exact ⟨h1, by decide, h2.trans (by decide), by decide, by decide, by decide, by decide⟩

end Cslib.Complexity.CountingNormalizedLeavesTests

namespace CslibFrontierTests.MaxSATHistogram

open Cslib.Complexity.MaxSAT

example : histogram ⟨0, []⟩ = [1] := by decide
example : optimum ⟨0, []⟩ = 0 := by decide

/-- Three unused variables still give eight assignments of score zero. -/
example : histogram ⟨3, []⟩ = [8] := by decide
example : thresholdCounts ⟨3, []⟩ = [8, 0] := by decide

/-- Repeated clauses retain their multiplicity: score one is impossible here. -/
example : histogram ⟨1, [[(0, true)], [(0, true)]]⟩ = [1, 0, 1] := by decide
example : optimum ⟨1, [[(0, true)], [(0, true)]]⟩ = 2 := by decide

/-- Opposite literals and an empty clause force score one; the second declared variable is free. -/
example : histogram ⟨2, [[(0, true)], [(0, false)], []]⟩ = [0, 4, 0, 0] := by decide
example : optimum ⟨2, [[(0, true)], [(0, false)], []]⟩ = 1 := by decide

/-- With no declared variables, the undeclared variable reads false. -/
example : histogram ⟨0, [[(0, true)], [(0, false)]]⟩ = [0, 1, 0] := by decide

/-- The runtime postprocessors agree with the exact semantics on a nontrivial example. -/
example : histogramFromCounts (thresholdCounts ⟨2, [[(0, true)], [(0, false)], []]⟩) =
    [0, 4, 0, 0] := by decide
example : optimumFromCounts (thresholdCounts ⟨2, [[(0, true)], [(0, false)], []]⟩) = 1 := by decide

/-- Width and density permit the empty instance even at zero parameters. -/
example : SparseInstance 0 0 := ⟨⟨0, []⟩, by simp⟩

end CslibFrontierTests.MaxSATHistogram

namespace Cslib.Complexity.Tests.ThreeOccurrenceReduction

open Cslib.Logic.PL

/-- A nontrivial formula with non-contiguous variable labels (`2, 5, 9`) and repeated variable
occurrences (`2` occurs 3 times, `5` occurs 2 times, `9` occurs once; 6 literal occurrences in
total). -/
def sampleThreeCNF : CNF ℕ :=
  [[(2, true), (5, false)], [(2, false), (9, true)], [(2, true), (5, true)]]

example :
    (toThreeOccurrenceDense ([] : CNF ℕ)).numVars = 0 ∧
      (toThreeOccurrenceDense ([] : CNF ℕ)).length = 0 ∧
      (toThreeOccurrenceDense ([] : CNF ℕ)).modelCount = 1 ∧
      (toThreeOccurrenceDense ([[]] : CNF ℕ)).numVars = 0 ∧
      (toThreeOccurrenceDense ([[]] : CNF ℕ)).length = 1 ∧
      (toThreeOccurrenceDense ([[]] : CNF ℕ)).modelCount = 0 ∧
      sampleThreeCNF.vars.length = 6 ∧
      (toThreeOccurrenceDense sampleThreeCNF).numVars = 6 ∧
      (toThreeOccurrenceDense sampleThreeCNF).vars.toFinset = Finset.range 6 ∧
      (toThreeOccurrenceDense sampleThreeCNF).length = 9 ∧
      (toThreeOccurrenceDense sampleThreeCNF).vars.length = 18 ∧
      (toThreeOccurrenceDense sampleThreeCNF).all (fun c => decide (c.length ≤ 3)) = true ∧
      ((List.range 6).all fun v =>
        decide ((toThreeOccurrenceDense sampleThreeCNF).vars.count v ≤ 3)) = true ∧
      (toThreeOccurrenceDense sampleThreeCNF).modelCount = sampleThreeCNF.modelCount :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    modelCount_toThreeOccurrenceDense sampleThreeCNF⟩

example :
    guardOccurrenceCounter 3 CNF.modelCount sampleThreeCNF = sampleThreeCNF.modelCount ∧
      guardOccurrenceCounter 3 CNF.modelCount
        [[(0, true), (1, true), (2, true), (3, true)]] = 0 ∧
      CountingSparsify.search 2 3 3 2 (guardOccurrenceCounter 3 CNF.modelCount) sampleThreeCNF =
        sampleThreeCNF.modelCount ∧
      0 < guardOccurrenceCounter 3 CNF.modelCount sampleThreeCNF :=
  ⟨guardOccurrenceCounter_eq_modelCount (by decide : 2 ≤ 3) (fun _ _ _ _ => rfl) (by decide),
    by decide, by decide, by decide⟩

example {B L_coeff : ℕ}
    (hTB : CountingSparsify.CountingTreeBound 2 3 B L_coeff (by decide) (by decide))
    {f tf : CNF ℕ → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInOWithOutput f encCNF Turing.MultiTapeTM.encNat tf tf)
    (hf_eq : ∀ χ : CNF ℕ, (∀ c ∈ χ, c.length ≤ 3) → (∀ v, χ.vars.count v ≤ 3) →
      χ.vars.toFinset = Finset.range χ.numVars → f χ = χ.modelCount)
    {δ : ℝ} (hδ : 0 ≤ δ) {c e : ℕ}
    (ht : ∀ χ : CNF ℕ,
      (tf χ : ℝ) ≤ c * (2 ^ (δ * χ.numVars) * ((encCNF χ).length + 1) ^ e) + c) :
    ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ 3) →
      CountingSparsify.search 2 3 3 B (guardOccurrenceCounter 3 f) φ = φ.modelCount :=
  (CountingSparsify.exists_computableInO_search_of_threeOccurrence_counter
    (by decide) (by decide) (by decide) (by decide) le_rfl hTB hf hf_eq hδ ht).1

example {B L_coeff : ℕ}
    (hTB : CountingSparsify.CountingTreeBound 2 3 B L_coeff (by decide) (by decide))
    {f tf : CNF ℕ → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInOWithOutput f encCNF Turing.MultiTapeTM.encNat tf tf)
    (hf_eq : ∀ χ : CNF ℕ, (∀ c ∈ χ, c.length ≤ 3) → (∀ v, χ.vars.count v ≤ 3) →
      χ.vars.toFinset = Finset.range χ.numVars → f χ = χ.modelCount)
    {δ : ℝ} (hδ : 0 ≤ δ) {c e : ℕ}
    (ht : ∀ χ : CNF ℕ, (∀ d ∈ χ, d.length ≤ 3) → (∀ v, χ.vars.count v ≤ 3) →
      χ.vars.toFinset = Finset.range χ.numVars →
      (tf χ : ℝ) ≤ c * (2 ^ (δ * χ.numVars) * ((encCNF χ).length + 1) ^ e) + c) :
    ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ 3) →
      CountingSparsify.search 2 3 3 B (guardOccurrenceCounter 3 f) φ = φ.modelCount :=
  (CountingSparsify.exists_computableInO_search_threeOccurrence_of_promise
    (by decide) (by decide) (by decide) (by decide) le_rfl hTB hf hf_eq hδ ht).1

/-- SH excludes a square-root exponent for both size parameters of bounded-occurrence 3SAT. -/
example (h : SH) :
    (¬DecidableInPowerExpTime ThreeSATThree encCNF CNF.numVars (1 / 2)) ∧
      (¬DecidableInPowerExpTime ThreeSATThree encCNF List.length (1 / 2)) :=
  ⟨h.not_decidableInPowerExpTime_threeSATThree_numVars (by norm_num) (by norm_num),
    h.not_decidableInPowerExpTime_threeSATThree_length (by norm_num) (by norm_num)⟩

/-- #SH excludes a square-root exponent for exact counting in both size parameters. -/
example (h : SharpSH) :
    (¬ComputableInPowerExpTime SharpThreeSATThree encCNF Turing.MultiTapeTM.encNat
      CNF.numVars (1 / 2)) ∧
    (¬ComputableInPowerExpTime SharpThreeSATThree encCNF Turing.MultiTapeTM.encNat
      List.length (1 / 2)) :=
  ⟨h.not_computableInPowerExpTime_sharpThreeSATThree_numVars (by norm_num) (by norm_num),
    h.not_computableInPowerExpTime_sharpThreeSATThree_length (by norm_num) (by norm_num)⟩

end Cslib.Complexity.Tests.ThreeOccurrenceReduction
