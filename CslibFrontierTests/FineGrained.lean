/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.FineGrained.OrthogonalVectors
import CslibFrontier.Computability.Complexity.FineGrained.CountingNativeEndpoint
import CslibFrontier.Computability.Complexity.FineGrained.Diameter
import CslibFrontier.Computability.Complexity.FineGrained.GraphProblems
import CslibFrontier.Computability.Complexity.FineGrained.KarpGraphSH
import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Directed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB
import CslibFrontier.Computability.Complexity.FineGrained.Sparsification

/-!
# Fine-grained complexity, ETH/SETH statement pins, OV/diameter, linear-size graph reductions,
and sparsification tests

Consolidated concrete evaluation, boundary, and axiom-guard tests for fine-grained complexity.
-/

set_option linter.privateModule false

/-! ## Tests: the exponential time hypotheses -/
namespace Section_FineGrained
namespace CslibFrontierTests.FineGrained

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- `(x₀ ∨ ¬x₁) ∧ (x₁ ∨ ¬x₀) ∧ x₂`. -/
private def φ₁ : CNF ℕ := [[(0, true), (1, false)], [(1, true), (0, false)], [(2, true)]]

/-- `x₀ ∧ ¬x₀`. -/
private def φ₂ : CNF ℕ := [[(0, true)], [(0, false)]]

/-! ### Variables and `k`-SAT -/

example : φ₁.numVars = 3 := by decide

example : φ₁.distinctVars = [0, 1, 2] := by decide

/-- Repeated variables count once; variables are numbered arbitrarily. -/
example : CNF.numVars ([[(7, true), (7, false)], [(100, true)]] : CNF ℕ) = 2 := by decide

example : CNF.numVars ([] : CNF ℕ) = 0 := rfl

example : φ₁ ∈ KSAT 2 := ⟨by decide, fun _ => true, rfl⟩

example : φ₁ ∉ KSAT 1 := fun h => absurd (h.1 _ List.mem_cons_self) (by decide)

example : φ₁ ∈ ThreeSAT := KSAT_three ▸ ⟨by decide, fun _ => true, rfl⟩

example : φ₂ ∉ ThreeSAT := KSAT_three ▸ fun ⟨_, σ, hσ⟩ => by
  cases h : σ 0 <;> simp [φ₂, h] at hσ

/-! ### Numbered assignments and exhaustive search -/

/-- `2 = 0b10`: the variable at position `1` is true, the one at position `0` false. -/
example : bitsAssignment [3, 7] 2 7 = true := by decide

example : bitsAssignment [3, 7] 2 3 = false := by decide

example : BruteForce.search φ₁ = true := by decide

example : BruteForce.search φ₂ = false := by decide

/-- The formula with no clauses is satisfiable, and the empty clause is not. -/
example : BruteForce.search [] = true := by decide

example : BruteForce.search [[]] = false := by decide

example : φ₂ ∉ SAT := fun h => absurd ((BruteForce.search_eq_true_iff φ₂).mpr h) (by decide)

/-! ### Orthogonal vectors -/

example : (⟨[[true, false]], [[false, true]]⟩ : OVInstance) ∈ OV := by decide

example : (⟨[[true, true]], [[true, false], [false, true]]⟩ : OVInstance) ∉ OV := by decide

/-- Missing coordinates count as `false`. -/
example : (⟨[[true]], [[false, true]]⟩ : OVInstance) ∈ OV := by decide

/-- An empty side has no orthogonal pair. -/
example : (⟨[], [[false]]⟩ : OVInstance) ∉ OV := by decide

example : OV.dim ⟨[[true, false, true]], [[false]]⟩ = 3 := rfl

/-- `encOV` preserves the exact encoded words of the former pair encoding
`encProd (encList encBits) (encList encBits)`. -/
example (p : OVInstance) :
    encOV p = encProd (encList encBits) (encList encBits) (p.left, p.right) :=
  rfl

/-! ### The split-and-list reduction -/

/-- `x₀`: no variable in the first half, one in the second. -/
example : toOV [[(0, true)]] = ⟨[[true]], [[true], [false]]⟩ := by decide

example : toOV [[(0, true)]] ∈ OV := by decide

example : toOV φ₁ ∈ OV := by decide

example : toOV φ₂ ∉ OV := by decide

example : (toOV φ₁).left.length = 2 ∧ (toOV φ₁).right.length = 4 := by decide

/-- The reduction agrees with satisfiability. -/
example : φ₁ ∈ SAT := (toOV_mem_OV_iff φ₁).mp (by decide)

example : OV.dim (toOV φ₁) ≤ 3 := (OV.dim_toOV_le φ₁).trans (by decide)

/-! ### Non-vacuity -/

/-- Exhaustive search places `ThreeSAT` in exponential time with exponent `1`. -/
example : DecidableInExpTime ThreeSAT encCNF CNF.numVars 1 :=
  KSAT_three ▸ KSAT_decidableInExpTime_one 3

example : 0 ≤ satExponent 4 ∧ satExponent 3 ≤ 1 :=
  ⟨(satExponent_nonneg 3).trans (satExponent_mono (by norm_num)),
    (satExponent_mono (by norm_num)).trans (satExponent_le_one 4)⟩

/-- A trivial problem is decidable within linear time, in either form. -/
example : DecidableInTimeO (∅ : Set (CNF ℕ)) encCNF fun φ => (encCNF φ).length :=
  DecidableInTimeO.of_computableInO (ComputableInOWithOutput.const false) (by simp) fun _ =>
    le_rfl

example : (∅ : Set (CNF ℕ)) ∈ DTIME encCNF id :=
  mem_DTIME_iff_decidableInTimeO.mpr
    (DecidableInTimeO.of_computableInO (ComputableInOWithOutput.const false) (by simp)
      fun _ => le_rfl)

/-- The hypotheses in terms of the exponents. -/
example (h : ETH) : 0 < satExponent 4 :=
  (ETH_iff_satExponent_pos.mp h).trans_le (satExponent_mono (by norm_num))

example (h : ∀ δ : ℝ, δ < 1 → ¬DecidableInExpTime SAT encCNF CNF.numVars δ) : OVH :=
  OVH_of_not_decidableInExpTime_SAT h

end CslibFrontierTests.FineGrained
end Section_FineGrained

/-! ## Statement pin for the refutations of ETH and SETH -/
namespace Section_ETHStatement
namespace CslibFrontierTests.ETHStatement

open Turing.MultiTapeTM
open Cslib.Complexity (encCNF)

/-- Formulas in conjunctive normal form: a list of clauses, each a list of literals `(v, b)`, where
`(v, true)` is the variable `v` and `(v, false)` is its negation. -/
private abbrev Formula : Type := List (List (ℕ × Bool))

/-- The number of distinct variables occurring in a formula. -/
private def numVars (φ : Formula) : ℕ := (φ.flatten.map Prod.fst).toFinset.card

/-- Some assignment makes a literal true in every clause. -/
private def Satisfiable (φ : Formula) : Prop :=
  ∃ σ : ℕ → Bool, (φ.all fun clause => clause.any fun l => σ l.1 == l.2) = true

/-- Satisfiability of formulas with at most `k` literals per clause is decidable within time
`c * (2 ^ (r * n) * (L + 1) ^ e) + c` for some naturals `e` and `c`, on formulas with `n` variables
and encoding of length `L`, by a multi-tape machine reading the encoded formula. -/
private def DecidableAtRate (k : ℕ) (r : ℝ) : Prop :=
  ∃ (e c : ℕ) (t s : Formula → ℕ),
    (∀ φ, (t φ : ℝ) ≤ c * (2 ^ (r * numVars φ) * ((encCNF φ).length + 1) ^ e) + c) ∧
    DecidableInTimeAndSpace {φ : Formula | (∀ clause ∈ φ, clause.length ≤ k) ∧ Satisfiable φ}
      encCNF t s

/-! ### The hypotheses are their restatements, definitionally -/

example : Cslib.Complexity.ETH ↔ ¬(∀ δ : ℝ, 0 < δ → DecidableAtRate 3 δ) := Iff.rfl

example : Cslib.Complexity.SETH ↔ ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ¬DecidableAtRate k (1 - ε) := Iff.rfl

/-! ### The two theorems, unfolded -/

/-- `¬ETH`, unfolded: for every `δ > 0`, 3SAT is decidable within time `2 ^ (δ * n)` times a
polynomial in the length of the encoded formula. -/
private theorem decidableAtRate_three : ∀ δ : ℝ, 0 < δ → DecidableAtRate 3 δ :=
  of_not_not Cslib.Complexity.CountingNativeEndpoint.not_ETH

/-- `¬SETH`, unfolded: for some `ε > 0` and every width `k`, `k`-SAT is decidable within time
`2 ^ ((1 - ε) * n)` times a polynomial in the length of the encoded formula. -/
private theorem exists_forall_decidableAtRate :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, DecidableAtRate k (1 - ε) :=
  of_not_not fun h => Cslib.Complexity.CountingNativeEndpoint.not_SETH fun ε hε =>
    of_not_not fun hk => h ⟨ε, hε, fun k => of_not_not fun hd => hk ⟨k, hd⟩⟩

/-! ### The parameter and the encoding on small formulas -/

-- Variables are counted once each, whatever their labels, signs and repetitions.
example : numVars [] = 0 := by decide
example : numVars [[]] = 0 := by decide
example : numVars [[(100, true), (100, false)], [(7, true)]] = 2 := by decide
example (φ : Formula) : numVars φ = Cslib.Logic.PL.CNF.numVars φ := rfl

-- The empty formula is satisfiable; a formula with an empty clause is not.
example : Satisfiable [] := ⟨fun _ => false, rfl⟩
example : ¬Satisfiable [[]] := fun ⟨_, h⟩ => Bool.false_ne_true h
example : Satisfiable [[(0, true), (1, false)], [(0, false)]] := ⟨fun _ => false, by decide⟩
example : ¬Satisfiable [[(0, true)], [(0, false)]] := by
  rintro ⟨σ, h⟩
  cases hσ : σ 0 <;> simp [hσ] at h

-- The encoding is the generic list encoding of clauses, each the list encoding of its literals
-- `(v, b)`, encoded as the framed binary digits of `v` followed by the bit `b`.
example : encCNF = encList (encList (encProd encNat encBool)) := rfl
example : encCNF [] = [] := by decide
example : encCNF [[]] = [false] := by decide
example : encCNF [[(0, false)]] =
    [true, true, true, false, true, true, true, false, true, false, false] := by decide
example : (encCNF [[(2, true)]]).length = 27 := by decide
example : (encCNF [[(0, false)], []]).length = 12 := by decide

end CslibFrontierTests.ETHStatement
end Section_ETHStatement

/-! ## Tests: orthogonal vectors hardness of diameter two versus three -/
namespace Section_Diameter
namespace CslibFrontierTests.FineGrained.Diameter

open Cslib.Complexity Cslib.Complexity.OV

/-- One vector per list, `[true, false]` and `[false, true]`, an orthogonal pair. -/
private def p₁ : OVInstance := ⟨[[true, false]], [[false, true]]⟩

/-- One vector per list, `[true, true]` and `[false, true]`, sharing the coordinate `1`. -/
private def p₂ : OVInstance := ⟨[[true, true]], [[false, true]]⟩

/-! ### The graph -/

/-- The coordinates `0 ↦ 4` and `1 ↦ 6`, the vectors `0 ↦ 5` and `1 ↦ 7`, and the constants. -/
example : toDiameter p₁ =
    ⟨[4, 6, 5, 4, 6, 7, 0, 1, 2, 3],
      [(0, 4), (1, 4), (4, 5), (0, 6), (1, 6), (0, 5),
        (0, 4), (1, 4), (0, 6), (1, 6), (6, 7), (1, 7),
        (0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]⟩ := rfl

/-- The instance with no vectors: the hubs and the padding vertices. -/
example : toDiameter ⟨[], []⟩ =
    ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]⟩ := rfl

/-- The parser emits the same vertices on the encoded instance. -/
example : parseRun Diameter.bitVertices Diameter.endVertices ⟨false, false, false, 0, 0⟩
    (encOV p₁) ++ Diameter.constVertices = (toDiameter p₁).vertices := by decide

/-- `encParseState` preserves the left-nested tuple wire layout
`((((inSecond, afterOuter), expectBit), coord), vec)`. -/
example (inSecond afterOuter expectBit : Bool) (coord vec : ℕ) :
    encParseState ⟨inSecond, afterOuter, expectBit, coord, vec⟩ =
      Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool)
            Turing.MultiTapeTM.encBool)
          Turing.MultiTapeTM.encNat)
        Turing.MultiTapeTM.encNat
        ((((inSecond, afterOuter), expectBit), coord), vec) :=
  rfl

/-! ### The diameter -/

/-- An orthogonal pair: diameter three. -/
example : (toDiameter p₁).induced.ediam = 3 := by
  have h : p₁ ∈ OV := ⟨[true, false], List.mem_singleton_self _, [false, true],
    List.mem_singleton_self _, fun i => by
      rcases i with _ | _ | i <;> simp⟩
  simp only [ediam_toDiameter, h, ↓reduceIte]

/-- A non-orthogonal pair: diameter two. -/
example : (toDiameter p₂).induced.ediam = 2 := by
  have h : p₂ ∉ OV := by
    rintro ⟨a, ha, b, hb, h⟩
    simp only [p₂, List.mem_singleton] at ha hb
    subst ha hb
    rcases h 1 with h | h <;> simp at h
  simp only [ediam_toDiameter, h, ↓reduceIte]

/-- The instance with no vectors has diameter two, thanks to the padding vertices. -/
example : (toDiameter ⟨[], []⟩).induced.ediam = 2 := by
  have h : (⟨[], []⟩ : OVInstance) ∉ OV := by
    rintro ⟨a, ha, -⟩
    simp at ha
  simp only [ediam_toDiameter, h, ↓reduceIte]

/-- Vectors of different lengths are padded with `false`: `[true]` and `[false, true]` are
orthogonal, so the diameter is three. -/
example : (toDiameter ⟨[[true]], [[false, true]]⟩).induced.ediam = 3 := by
  have h : (⟨[[true]], [[false, true]]⟩ : OVInstance) ∈ OV :=
    ⟨[true], List.mem_singleton_self _, [false, true], List.mem_singleton_self _, fun i => by
      rcases i with _ | _ | i <;> simp⟩
  simp only [ediam_toDiameter, h, ↓reduceIte]

/-! ### The conditional lower bound -/

/-- The set of graphs of diameter at most two separates diameter two from diameter three. -/
example : (∀ G : Graph, G.induced.ediam ≤ 2 → G ∈ {G : Graph | G.induced.ediam ≤ 2}) ∧
    (∀ G : Graph, G.induced.ediam = 3 → G ∉ {G : Graph | G.induced.ediam ≤ 2}) :=
  ⟨fun _ h => h, fun G h hG => by
    have h₂ : G.induced.ediam ≤ 2 := hG
    rw [h] at h₂
    exact absurd h₂ (by decide)⟩

/-- Under `OVH`, the size form excludes deciders within time `(n + m) ^ 1.5 + L`. -/
example (h : OVH) : ¬DecidableInTimeO {G : Graph | G.induced.ediam ≤ 2} encGraph
    fun G => ((G.vertices.length + G.edges.length : ℕ) : ℝ) ^ (2 - (1 / 2 : ℝ)) +
      (encGraph G).length :=
  not_decidableInTimeO_diameter_size_of_OVH h (by norm_num) (fun _ h => h) fun G h hG => by
    have h₂ : G.induced.ediam ≤ 2 := hG
    rw [h] at h₂
    exact absurd h₂ (by decide)

end CslibFrontierTests.FineGrained.Diameter
end Section_Diameter

/-! ## Tests: linear-size reductions from 3SAT to graph problems -/
namespace Section_GraphProblems
namespace CslibFrontierTests.FineGrained.GraphProblems

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- `(x₀ ∨ ¬x₁) ∧ (x₁ ∨ ¬x₀) ∧ x₂`. -/
private def φ₁ : CNF ℕ := [[(0, true), (1, false)], [(1, true), (0, false)], [(2, true)]]

/-- `x₀ ∧ ¬x₀`. -/
private def φ₂ : CNF ℕ := [[(0, true)], [(0, false)]]

/-- `x₀ ∧ ¬x₀ ∧ x₀ ∧ ¬x₀ ∧ ⋯`, with `8` clauses. -/
private def ψ : CNF ℕ := (List.range 8).map fun i => [(0, decide (i % 2 = 0))]

/-! ### The reduction with variable edges -/

/-- Three variables and three clauses: the target is `3 + 3`. -/
example : (SAT.toSparseIndependentSet φ₁).m = 6 := by decide

/-- `2 n + L = 6 + 5` vertices and `n + Σ |c| ^ 2 + L = 3 + 9 + 5` edges. -/
example : (SAT.toSparseIndependentSet φ₁).graph.vertices.length = 11 ∧
    (SAT.toSparseIndependentSet φ₁).graph.edges.length = 17 := by decide

example : (SAT.toSparseIndependentSet φ₁).graph.vertices.length +
    (SAT.toSparseIndependentSet φ₁).graph.edges.length ≤
    (2 * 2 + 5 * 2) * φ₁.length :=
  SAT.length_toSparseIndependentSet_le (by decide)

/-- Karp's reduction joins every positive occurrence of `x₀` in `ψ` to every negative one, in both
directions; the reduction with variable edges has `1 + 8 + 8` edges. -/
example : (SAT.toIndependentSet ψ).graph.edges.length = 32 ∧
    (SAT.toSparseIndependentSet ψ).graph.edges.length = 17 := by decide

example : SAT.toSparseIndependentSet φ₁ ∈ IndependentSet :=
  (SAT.toSparseIndependentSet_mem_iff φ₁).2 ⟨fun _ => true, by decide⟩

example : SAT.toSparseIndependentSet φ₂ ∉ IndependentSet := fun h => by
  obtain ⟨σ, hσ⟩ := (SAT.toSparseIndependentSet_mem_iff φ₂).1 h
  cases h : σ 0 <;> simp [φ₂, h] at hσ

/-- The formula with no clauses asks for the empty independent set; the empty clause has no
vertex to choose. -/
example : SAT.toSparseIndependentSet [] ∈ IndependentSet :=
  (SAT.toSparseIndependentSet_mem_iff []).2 ⟨fun _ => true, rfl⟩

example : SAT.toSparseIndependentSet [[]] ∉ IndependentSet := fun h => by
  obtain ⟨σ, hσ⟩ := (SAT.toSparseIndependentSet_mem_iff [[]]).1 h
  simp at hσ

/-! ### The sparse diamond reduction -/

/-- One diamond for the single variable of `ψ`, with a slot for each of its `8` occurrences:
`2` tops, `3 * 8 + 3` row nodes and `8` clause nodes. Sipser's construction has a diamond for each
occurrence, each with a pair of nodes for each clause: `9` tops, `8 * 27` row nodes and `8` clause
nodes. -/
example : (SAT.sparseDiamondGraph ψ).vertices.length = 37 ∧
    (SAT.toDirHamPath ψ).graph.vertices.length = 233 := by
  decide +kernel

example : (SAT.sparseDiamondGraph φ₁).vertices.length + (SAT.sparseDiamondGraph φ₁).edges.length ≤
    (23 * 2 + 1) * φ₁.length + 1 :=
  SAT.length_sparseDiamondGraph_le (by decide)

example : SAT.toSparseDirHamPath φ₁ ∈ DirHamPath :=
  (SAT.toSparseDirHamPath_mem_iff φ₁).2 ⟨fun _ => true, by decide⟩

example : SAT.toSparseDirHamPath φ₂ ∉ DirHamPath := fun h => by
  obtain ⟨σ, hσ⟩ := (SAT.toSparseDirHamPath_mem_iff φ₂).1 h
  cases h : σ 0 <;> simp [φ₂, h] at hσ

example : SAT.toSparseDirHamCycle φ₁ ∈ DirHamCycle :=
  (SAT.toSparseDirHamCycle_mem_iff φ₁).2 ⟨fun _ => true, by decide⟩

example : SAT.toSparseHamCycle φ₁ ∈ HamCycle :=
  (SAT.toSparseHamCycle_mem_iff φ₁).2 ⟨fun _ => true, by decide⟩

example : SAT.toSparseHamCycle φ₂ ∉ HamCycle := fun h => by
  obtain ⟨σ, hσ⟩ := (SAT.toSparseHamCycle_mem_iff φ₂).1 h
  cases h : σ 0 <;> simp [φ₂, h] at hσ

/-- The formula with no clauses gives the graph of a single top, which a path visits without arcs;
the empty clause gives a clause node that no detour reaches. -/
example : SAT.toSparseDirHamPath [] =
    ⟨⟨[Diamond.topNode 0], []⟩, Diamond.topNode 0, Diamond.topNode 0⟩ := by decide

example : SAT.toSparseDirHamCycle [[]] ∉ DirHamCycle := fun h => by
  obtain ⟨σ, hσ⟩ := (SAT.toSparseDirHamCycle_mem_iff [[]]).1 h
  simp at hσ

/-! ### The 3-coloring reduction -/

example : (SAT.toThreeColoring φ₁).vertices.length + (SAT.toThreeColoring φ₁).edges.length ≤
    (24 * 2 + 12) * φ₁.length + 9 :=
  SAT.length_toThreeColoring_le (by decide)

/-! ### Non-vacuity -/

/-- The subexponential time predicate holds for a trivial problem. -/
example : DecidableInSubexpTime (∅ : Set Graph) encGraph fun G =>
    G.vertices.length + G.edges.length :=
  fun δ hδ => DecidableInExpTime.of_computableInO (ComputableInOWithOutput.const false)
    (by simp) 1 1 fun G => by
    have h₁ : (1 : ℝ) ≤ 2 ^ (δ * ((G.vertices.length + G.edges.length : ℕ) : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have h₀ : (0 : ℝ) ≤ (encGraph G).length := Nat.cast_nonneg _
    simp only [Nat.cast_one, pow_one, one_mul]
    nlinarith

/-- The SH transfer specializes to a square-root exponent with polynomial input overhead. -/
example (h : SH) :
    ¬DecidableInPowerExpTime ThreeColoring encGraph
      (fun G => G.vertices.length + G.edges.length) (1 / 2) :=
  h.not_decidableInPowerExpTime_ThreeColoring (by norm_num) (by norm_num)

/-- The square-root bound specializes to a vertex-only measure and to directed path instances. -/
example (h : SH) :
    (¬DecidableInPowerExpTime IndependentSet encIndependentSetInstance
      (fun x => x.graph.vertices.length) (1 / 2)) ∧
    (¬DecidableInPowerExpTime DirHamPath encPathInstance
      (fun x => x.graph.vertices.length + x.graph.edges.length) (1 / 2)) :=
  ⟨h.not_decidableInPowerExpTime_IndependentSet_vertices (by norm_num) (by norm_num),
    h.not_decidableInPowerExpTime_DirHamPath (by norm_num) (by norm_num)⟩

/-! ### Axioms -/

/-- info: 'Cslib.Complexity.SAT.toDirHamPath_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.SAT.toDirHamPath_eq

end CslibFrontierTests.FineGrained.GraphProblems
end Section_GraphProblems

/-! ## Ordinary-module clients of the orthogonal-vectors stream -/
namespace Section_OrthogonalVectorsStreaming
namespace CslibFrontierTests.FineGrained.OrthogonalVectorsStreaming

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- Mark each streamed vector and append a distinct final marker. -/
def markedFirstHalf (φ : CNF ℕ) : List Bool :=
  ((OV.halfVectors φ (OV.firstVars φ)).map (fun word => word ++ [false])).flatten ++ [true]

example : ∃ e, ComputableInOWithOutput markedFirstHalf encCNF encBits
    (fun φ => 2 ^ (OV.firstVars φ).length * ((encCNF φ).length + 1) ^ e)
    (fun φ => 2 ^ (OV.firstVars φ).length * ((encCNF φ).length + 1) ^ e) := by
  have hwrap : ComputableInPolyTime (fun word : List Bool => word ++ [false]) encBits encBits :=
    ComputableInPolyTime.bitsAppend .id' (.const [false])
  exact OV.exists_computableInO_stream OV.computableInPolyTime_firstVars
    OV.length_firstVars_le hwrap [true]

example : markedFirstHalf [] = [false, true] := by decide +kernel

example : markedFirstHalf [[(0, true)]] = [true, false, true] := by decide +kernel

example : markedFirstHalf [[(0, true), (1, true)]] = [true, false, false, false, true] := by
  decide +kernel

end CslibFrontierTests.FineGrained.OrthogonalVectorsStreaming
end Section_OrthogonalVectorsStreaming

/-! ## Tests: algorithmic sparsification -/
namespace Section_Sparsification
namespace CslibFrontierTests.FineGrained.Sparsification

open Cslib.Complexity Cslib.Logic.PL Cslib.Logic.PL.CNF.Sparsification

/-- The thresholds for width three and `α = 1`: `θ 1 = 6`, `θ 2 = 6 ^ 3`. -/
private abbrev θ : ℕ → ℕ := Cslib.Logic.PL.ClauseSet.Sparsification.threshold 3 1

example : θ 0 = 1 ∧ θ 1 = 6 ∧ θ 2 = 216 := by decide

/-- A flower: six clauses of size two through the literal `x₀`. -/
private def ψ₆ : CNF ℕ := (List.range 6).map fun i => [(0, true), (i + 1, true)]

/-! ### The list-level step -/

/-- The literal `x₀` is a heavy heart of `ψ₆`: it lies in `θ 1 = 6` clauses of size two. -/
example : isSparse θ 3 ψ₆ = false := by decide

example : choice θ 3 ψ₆ = (2, [(0, true)]) := by decide

/-- The heart child: the clause `x₀` absorbs the flower. -/
example : next θ 3 ψ₆ false = [[(0, true)]] := by decide

/-- The petal child: the petals absorb the flower. -/
example : next θ 3 ψ₆ true = (List.range 6).map fun i => [(i + 1, true)] := by decide

example : isSparse θ 3 (next θ 3 ψ₆ true) = true := by decide

/-- Five clauses through `x₀` are not enough. -/
example : isSparse θ 3 (ψ₆.drop 1) = true := by decide

/-- Normalization removes repeated literals and clauses and the clauses containing others. -/
example : normalize ([[(0, true), (0, true)], [(0, true)], [(1, false), (0, true)]] : CNF ℕ) =
    [[(0, true)]] := by decide

example : normalize ([[(1, false), (0, true)], [(0, true), (1, false)]] : CNF ℕ) =
    [[(1, false), (0, true)]] := by decide

/-! ### The search -/

example : Sparsify.search 3 1 3 1 BruteForce.search
    [[(0, true), (1, false)], [(1, true)], [(0, false), (2, true)]] = true := by decide

example : Sparsify.search 3 1 3 1 BruteForce.search [[(0, true)], [(0, false)]] = false := by
  decide

/-- The formula with no clauses is satisfiable, and the empty clause is not. -/
example : Sparsify.search 3 1 3 1 BruteForce.search [] = true := by decide

example : Sparsify.search 3 1 3 1 BruteForce.search [[]] = false := by decide

/-- A search through both children of a heavy heart. -/
example : Sparsify.search 3 1 3 7 BruteForce.search ψ₆ = true := by decide

/-- Wider formulas start from the formula without clauses; `k`-SAT rejects them separately. -/
example : Sparsify.root 1 ψ₆ = [] := by decide

example : Sparsify.root 2 ψ₆ = ψ₆ := by decide

/-! ### Non-vacuity -/

/-- The bound on the leaves holds for width one. -/
theorem leafBound_one : Sparsify.LeafBound 1 1 1 := fun N => by simpa using Nat.one_le_two_pow

/-- The search decides `1`-SAT, with exhaustive search at the leaves. -/
example (φ : CNF ℕ) (hφ : ∀ c ∈ φ, c.length ≤ 1) :
    Sparsify.search 1 1 1 1 BruteForce.search φ = true ↔ φ.Satisfiable :=
  Sparsify.search_eq_true_iff le_rfl le_rfl le_rfl leafBound_one
    (fun ψ _ => (BruteForce.search_eq_true_iff ψ).trans mem_SAT) hφ

/-- A decider for 3SAT in the number of clauses: exhaustive search, as `n ≤ 3 m`. -/
example : DecidableInExpTime (KSAT 3) encCNF List.length (3 * 1) :=
  (KSAT_decidableInExpTime_one 3).length_of_numVars zero_le_one

/-- The two directions together: back from clauses to variables. -/
example : ∃ c : ℕ, DecidableInExpTime (KSAT 3) encCNF CNF.numVars (1 + c * (3 * 1)) := by
  obtain ⟨c, hc⟩ := exists_decidableInExpTime_numVars_of_length 3 one_pos
  exact ⟨c, hc _ (by norm_num) ((KSAT_decidableInExpTime_one 3).length_of_numVars zero_le_one)⟩

example (h : ¬DecidableInSubexpTime ThreeSAT encCNF List.length) : 0 < satExponent 3 :=
  ETH_iff_satExponent_pos.mp (ETH_iff_not_decidableInSubexpTime_length.mpr h)

end CslibFrontierTests.FineGrained.Sparsification
end Section_Sparsification

/-! ## Tests: Karp graph, set, and TSP lower bounds under SH and rSH -/
namespace Section_KarpGraphSH
namespace CslibFrontierTests.FineGrained.KarpGraphSH

open Cslib.Complexity Cslib.Complexity.PromiseProblem Turing.MultiTapeTM

/-! ### Non-vacuity of refuted power-exponential predicates -/

/-- The empty `TSP` language is decidable in power-exponential time at `p = 1 / 2`. -/
private theorem empty_TSP_decidableInPowerExpTime :
    DecidableInPowerExpTime (∅ : Set TSPInstance) encTSP (fun x => x.dist.length) (1 / 2) := by
  refine
    ⟨1, 1,
    DecidableInTimeO.of_computableInO (ComputableInOWithOutput.const false) (by simp) fun x => ?_⟩
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℕ) * (x.dist.length + 1 : ℝ) ^ (1 / 2 : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have h2 : ((encTSP x).length : ℝ) ≤ ((encTSP x).length + 1 : ℝ) ^ (1 : ℕ) := by
    simp only [pow_one, le_add_iff_nonneg_right, zero_le_one]
  exact h2.trans (le_mul_of_one_le_left (by positivity) h1)

/-- The empty `TSP` language also admits a bounded-error solver at `p = 1 / 2`. -/
example :
    SolvesWithErrorInPowerExpTime (ofSet (∅ : Set TSPInstance)) encTSP ErrorModel.bounded
      (fun x => x.dist.length) (1 / 2) :=
  (solvesWithErrorInPowerExpTime_deterministic_iff.mpr empty_TSP_decidableInPowerExpTime).mono_error
    (ErrorModel.deterministic_le ErrorModel.bounded)

end CslibFrontierTests.FineGrained.KarpGraphSH
end Section_KarpGraphSH

/-! ## Tests: Valiant series-parallel circuits and `¬NSETH` lower bound -/
namespace Section_ValiantSPCircuitLB
namespace CslibFrontierTests.FineGrained.ValiantSPCircuitLB

open Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM

/-- Concrete 10-gate synchronous `1`-subdivision of `K_4` (4 layer-1 gates and 6 layer-2 binary
gates, one per edge of `K_4`): across the opaque module boundary, it satisfies `IsValiantSPCircuit`
via a non-injective 3-level labeling and admits a strictly sub-size separator cut `Cut.card ≤ 6`
at `k = 3`. -/
example :
    ∃ C : Circuit (fullSignature 2 Bool) 2 1,
      C.size = 10 ∧ IsValiantSPCircuit C ∧
      ∃ Cut : Finset (Fin C.size),
        Cut.card ≤ 6 ∧
        (∀ w : Wire 2 C.size, (residualWireDep C Cut w).card ≤ 64) ∧
        (∀ j : Fin C.size, (gateCheckWireDep C Cut j).card ≤ 128) := by
  let inL (f : (Fin 2 → Bool) → Bool) (g : ℕ) : Line (fullSignature 2 Bool) 2 g :=
    ⟨.fn f, fun i => if i.val = 0 then .input 0 else .input 1⟩
  let edL (u v g : ℕ) (hu : u < g) (hv : v < g) : Line (fullSignature 2 Bool) 2 g :=
    ⟨.fn fun t => t 0 && t 1, fun i => if i.val = 0 then .gate ⟨u, hu⟩ else .gate ⟨v, hv⟩⟩
  let p4 := (((Program.empty.gate (inL (fun t => t 0 && t 1) 0)).gate
    (inL (fun t => t 0 || t 1) 1)).gate (inL (fun t => t 0 ^^ t 1) 2)).gate
    (inL (fun t => !t 0 && t 1) 3)
  let p10 := (((((p4.gate (edL 0 1 4 (by decide) (by decide))).gate
    (edL 0 2 5 (by decide) (by decide))).gate (edL 0 3 6 (by decide) (by decide))).gate
    (edL 1 2 7 (by decide) (by decide))).gate (edL 1 3 8 (by decide) (by decide))).gate
    (edL 2 3 9 (by decide) (by decide))
  let C : Circuit (fullSignature 2 Bool) 2 1 := ⟨p10, fun _ => .gate 9⟩
  let lv {g : ℕ} : Wire 2 g → ℕ
    | .input _ => 0
    | .gate j => if j.val < 4 then 1 else 2
  have hgate : ∀ {g : ℕ} (p : Program (fullSignature 2 Bool) 2 g)
      (line : Line (fullSignature 2 Bool) 2 g),
      (∀ (j : Fin g) a, lv ((p.lines j).wires a) + 1 = lv (.gate j)) →
      (∀ a, lv (line.wires a) + 1 = lv (.gate (Fin.last g))) →
      ∀ (j : Fin (g + 1)) a, lv (((p.gate line).lines j).wires a) + 1 = lv (.gate j) := by
    intro g p line hp hline j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Program.lines_gate_last]
      intro a
      have ha := hline a
      change lv (Wire.Renaming.castSucc.apply (line.wires a)) + 1 = _
      cases hw : line.wires a <;>
        simpa [hw, lv, Wire.Renaming.castSucc, Wire.Renaming.apply] using ha
    · rw [Program.lines_gate_castSucc]
      intro a
      have ha := hp k a
      change lv (Wire.Renaming.castSucc.apply ((p.lines k).wires a)) + 1 = _
      cases hw : (p.lines k).wires a <;>
        simpa [hw, lv, Wire.Renaming.castSucc, Wire.Renaming.apply] using ha
  have hlines : ∀ (j : Fin C.size) (a : Fin ((fullSignature 2 Bool).Arity (C.program.lines j).op)),
      lv ((C.program.lines j).wires a) + 1 = lv (.gate j) := by
    iterate 10
      refine hgate _ _ ?_ (fun a => by fin_cases a <;> rfl)
    exact fun j => Fin.elim0 j
  have hstep : ∀ e ∈ wireEdges C, lv e.1 + 1 = lv e.2 := by
    intro e he
    simp only [wireEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at he
    obtain ⟨j, a, -, rfl⟩ := he
    exact hlines j a
  have hvsp : IsValiantSPCircuit C :=
    ⟨lv, fun e he => Nat.lt_of_succ_le (hstep e he).le,
      fun e₁ he₁ e₂ he₂ ⟨h1, h2, _⟩ => by
        have := hstep e₁ he₁
        omega⟩
  have hfan : C.FanInAtMost 2 := by
    simp [Circuit.FanInAtMost, Program.FanInAtMost, C, p10, p4, inL, edL, fullSignature]
  obtain ⟨Cut, hCut, hres, hchk⟩ :=
    exists_circuit_valiantSP_separator C (r := 2) (by decide) hfan hvsp (k := 3) (by decide)
  exact ⟨C, rfl, hvsp, Cut, by simpa [C] using hCut, hres, hchk⟩

/-- Boundary `k = 1` check on `exists_circuit_valiantSP_separator`: every wire has at most
`2 ^ (2 ^ 1 - 2) = 1` boundary dependency and every gate has at most `2 ^ (2 ^ 1 - 1) = 2` check
dependencies. -/
example :
    ∃ C : Circuit (fullSignature 2 Bool) 2 1,
      C.size = 2 ∧
      ∃ Cut : Finset (Fin C.size),
        Cut.card ≤ 4 ∧
        (∀ w : Wire 2 C.size, (residualWireDep C Cut w).card ≤ 1) ∧
        (∀ j : Fin C.size, (gateCheckWireDep C Cut j).card ≤ 2) := by
  let g0 : Line (fullSignature 2 Bool) 2 0 :=
    ⟨.fn fun t => t 0 && t 1, fun i => if i.val = 0 then .input 0 else .input 1⟩
  let g1 : Line (fullSignature 2 Bool) 2 1 :=
    ⟨.fn fun t => !t 0, fun _ => .gate 0⟩
  let C : Circuit (fullSignature 2 Bool) 2 1 := ⟨.gate (.gate .empty g0) g1, fun _ => .gate 1⟩
  let ℓ : Wire 2 C.size → ℕ
    | .input _ => 0
    | .gate j => j.val + 1
  have hstep : ∀ e ∈ wireEdges C, ℓ e.1 + 1 = ℓ e.2 := by
    intro e he
    simp only [wireEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at he
    obtain ⟨j, a, -, rfl⟩ := he
    fin_cases j <;> fin_cases a <;> rfl
  have hvsp : IsValiantSPCircuit C :=
    ⟨ℓ, fun e he => by
      have := hstep e he
      omega,
      fun e₁ he₁ e₂ he₂ => by
        have := hstep e₁ he₁
        have := hstep e₂ he₂
        omega⟩
  have hfan : C.FanInAtMost 2 := by
    simp [Circuit.FanInAtMost, Program.FanInAtMost, C, g0, g1, fullSignature]
  obtain ⟨Cut, hCut, hres, hchk⟩ :=
    exists_circuit_valiantSP_separator C (r := 2) (by decide) hfan hvsp (k := 1) (by decide)
  exact ⟨C, rfl, Cut, by simpa [C] using hCut, hres, hchk⟩

/-- Opaque-module integration check connecting `CountingNativeEndpoint.not_SETH`, `SETH_of_NSETH`,
and `exists_mem_ENP_notMem_valiantSPLinearSize_of_not_NSETH`. -/
example : ∃ L ∈ ENP encBits, L ∉ ValiantSPLinearSize (fullInterpretation (k := 2)) :=
  exists_mem_ENP_notMem_valiantSPLinearSize_of_not_NSETH fun h =>
    CountingNativeEndpoint.not_SETH (SETH_of_NSETH h)

end CslibFrontierTests.FineGrained.ValiantSPCircuitLB
end Section_ValiantSPCircuitLB
