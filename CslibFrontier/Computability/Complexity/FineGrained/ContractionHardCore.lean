/-
Copyright (c) 2026 Samuel Schlesinger, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.ContractionPartitionFunction
public import CslibFrontier.Computability.Complexity.Problems.Graph.HardCore
import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatchingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Preprocess
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.PolyTime.CSP.Vars
import CslibFrontier.Logics.Propositional.CSP.Vars

/-!
# Independent sets of bounded-degree graphs by tensor contraction

For each fugacity `t`, one machine reads a graph `G` (encoded by `Cslib.Complexity.encGraph`, read
as `Cslib.Complexity.Graph.induced`) and outputs the sum of `t ^ |I|` over the independent sets `I`
of `G.induced` — for `t = 1`, their number — in polynomial space
(`ContractionHardCore.exists_hardCoreCounter`). For each maximum degree bound `Δ`, its time on
graphs in which every vertex of `G.induced` has at most `Δ` neighbours is
`2 ^ (A (n + 1) / √⌊log₂ (n + 2)⌋)` times a polynomial in the encoding length, for `n` distinct
declared vertices. The machine, its time and space bounds, and the polynomial degrees `e` and `b`
are fixed before `Δ`; only `A` depends on `Δ`.

A polynomial-time reduction (`Cslib.Complexity.Graph.computableInPolyTime_hardCoreInstance`) builds
the hard-core instance `Cslib.Complexity.Graph.hardCoreInstance` on the positions of the distinct
declared vertices, whose constraints have arity `1` or `2` on every input and whose hard-core
partition function is the weighted count of independent sets
(`Cslib.Complexity.Graph.partitionFunction_hardCoreInstance`). Composing
`ContractionPartitionFunction.exists_partitionFunctionCounter` with this reduction through
`Turing.MultiTapeTM.ComputableInOWithOutput.comp_polyTime` gives the counter and its polynomial
space bound.
When `G.induced` has maximum degree at most `Δ`, every variable occurs at most `Δ + 1` times
(`Cslib.Complexity.Graph.count_vars_hardCoreInstance_le`), so
`Cslib.Logic.PL.CSP.length_vars_le_mul_numVars` bounds the occurrence count by `(Δ + 1) n` and
yields the subexponential time bound.

This is the graph-level form of `ContractionPartitionFunction.exists_hardCoreCounter`, which reads
an encoded hard-core instance rather than a graph. No novelty is claimed: the rate is that of
Theorem D.1 of [OpenAI2026ETH], and the instance is the constraint network of Appendix D.2 with
hard-core tables.

## Main results

* `Cslib.Complexity.Graph.computableInPolyTime_hardCoreInstance`: the hard-core instance of a graph
  is polynomial-time.
* `Cslib.Complexity.ContractionHardCore.exists_hardCoreCounter`: the weighted count of independent
  sets of bounded-degree graphs.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Appendix D.2 (p. 54) and
  Theorem D.1 (p. 53).
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-- Building the hard-core instance of a graph is polynomial-time. -/
theorem Graph.computableInPolyTime_hardCoreInstance :
    ComputableInPolyTime Graph.hardCoreInstance encGraph (encCSP encBool encNat) := by
  have hE := Graph.computableInPolyTime_edgeList
  refine (Complexity.CSP.computableInPolyTime_unary_to_binary encBool).comp
    (?_ : ComputableInPolyTime (fun G : Graph => G.hardCoreInstance) _ _)
  unfold Graph.hardCoreInstance CSP.hardCore Graph.positionEdges
  fun_prop

namespace ContractionHardCore

/-- **Independent sets of bounded-degree graphs in time `2 ^ O(n / √log n)`.** For each fugacity
`t`, one machine reads a graph `G` (encoded by `encGraph`) and outputs the sum of `t ^ |I|` over
the independent sets `I` of `G.induced` (for `t = 1`, their number), in polynomial space. For each
maximum degree bound `Δ`, its time on graphs whose vertices in `G.induced` have at most `Δ`
neighbours is `2 ^ (A (n + 1) / √⌊log₂ (n + 2)⌋)` times a polynomial in the encoding length, where
`n` is the number of distinct declared vertices. The machine, its time and space bounds, and the
degrees `e` and `b` are fixed before `Δ`; only `A` depends on `Δ`. -/
theorem exists_hardCoreCounter (t : ℕ) :
    ∃ (count : Graph → ℕ) (T S : Graph → ℕ) (e b : ℕ),
      (∀ G : Graph,
        count G = ∑ I ∈ Finset.univ.filter (fun I : Finset {v // v ∈ G.vertices} =>
          G.induced.IsIndepSet (I : Set {v // v ∈ G.vertices})), t ^ I.card) ∧
      ComputableInOWithOutput count encGraph encNat T S ∧
      (∀ G, S G = ((encGraph G).length + 1) ^ b) ∧
      ∀ Δ : ℕ, ∃ A : ℕ, ∀ G : Graph, (∀ v, Nat.card (G.induced.neighborSet v) ≤ Δ) →
        T G ≤ 2 ^ (A * (G.vertices.toFinset.card + 1) /
            Nat.sqrt (Nat.log 2 (G.vertices.toFinset.card + 2))) *
          ((encGraph G).length + 1) ^ e := by
  obtain ⟨count₀, A₀, e₀, b₀, hcount₀, hc₀⟩ :=
    ContractionPartitionFunction.exists_partitionFunctionCounter encBool 2 (max 1 t)
      (CSP.hardCoreWeight t) (fun _ _ => ComputableInPolyTime.of_finite _) fun R w _ => by
        unfold CSP.hardCoreWeight
        split_ifs <;> omega
  obtain ⟨e, b, hc⟩ := hc₀.comp_polyTime Graph.computableInPolyTime_hardCoreInstance
    (E := fun G => A₀ * (G.hardCoreInstance.vars.length + 1) /
      Nat.sqrt (Nat.log 2 (G.hardCoreInstance.numVars + 2)))
    (fun _ => le_rfl) (fun _ => le_rfl)
  refine ⟨fun G => count₀ G.hardCoreInstance, _, _, e, b, fun G => ?_, hc, fun _ => rfl,
    fun Δ => ⟨A₀ * (Δ + 1), fun G hdeg => ?_⟩⟩
  · dsimp only
    rw [hcount₀ _ fun c hc => ?_, Graph.partitionFunction_hardCoreInstance]
    simp only [Graph.hardCoreInstance, CSP.hardCore, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨v, -, rfl⟩ | ⟨x, -, rfl⟩
    · exact ⟨le_rfl, Nat.le_succ 1⟩
    · exact ⟨Nat.le_succ 1, le_rfl⟩
  · rw [Graph.numVars_hardCoreInstance]
    refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.div_le_div_right ?_))
    have h := CSP.length_vars_le_mul_numVars (Graph.count_vars_hardCoreInstance_le hdeg)
    rw [Graph.numVars_hardCoreInstance] at h
    calc A₀ * (G.hardCoreInstance.vars.length + 1)
        ≤ A₀ * ((Δ + 1) * G.vertices.toFinset.card + 1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1)
      _ ≤ A₀ * ((Δ + 1) * (G.vertices.toFinset.card + 1)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le Δ)) _)
      _ = A₀ * (Δ + 1) * (G.vertices.toFinset.card + 1) := (Nat.mul_assoc ..).symm

-- Concrete boundary witnesses: a path `5 - 7 - 9` with a repeated vertex, a reversed edge, a loop,
-- and an edge to an undeclared vertex `3` drops the noise and has `5` independent sets (weight `11`
-- at fugacity `2`).
private example :
    let path : Graph := ⟨[5, 7, 9, 7], [(5, 7), (7, 5), (7, 9), (9, 9), (3, 5)]⟩
    path.distinctVertices = [5, 7, 9] ∧ path.positionEdges = [(0, 1), (1, 2)] ∧
      path.hardCoreInstance = CSP.hardCore 3 [(0, 1), (1, 2)] := by
  decide

private example :
    let path : Graph := ⟨[5, 7, 9, 7], [(5, 7), (7, 5), (7, 9), (9, 9), (3, 5)]⟩
    path.hardCoreInstance.partitionFunction (CSP.hardCoreWeight 1) = 5 ∧
      path.hardCoreInstance.partitionFunction (CSP.hardCoreWeight 2) = 11 := by
  decide +kernel

private example :
    let path : Graph := ⟨[5, 7, 9, 7], [(5, 7), (7, 5), (7, 9), (9, 9), (3, 5)]⟩
    ∑ I ∈ Finset.univ.filter (fun I : Finset {v // v ∈ path.vertices} =>
      path.induced.IsIndepSet (I : Set {v // v ∈ path.vertices})), 2 ^ I.card = 11 := by
  intro path
  rw [← Graph.partitionFunction_hardCoreInstance 2 path]
  decide +kernel

-- The star `K₁,₃` has `2 ^ 3 + 1 = 9` independent sets, and the `t = 1` counter outputs `9`
-- unconditionally without a degree hypothesis.
private example :
    ∃ count : Graph → ℕ, count ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3)]⟩ = 9 := by
  obtain ⟨count, -, -, -, -, hcount, -⟩ := exists_hardCoreCounter 1
  refine ⟨count, ?_⟩
  rw [hcount, ← Graph.partitionFunction_hardCoreInstance]
  decide +kernel

-- At fugacity `t = 0`, only the empty independent set contributes (`0 ^ 0 = 1`), and on the empty
-- graph the counter also outputs `1`.
private example :
    ∃ count : Graph → ℕ,
      count ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3)]⟩ = 1 ∧ count ⟨[], []⟩ = 1 := by
  obtain ⟨count, -, -, -, -, hcount, -⟩ := exists_hardCoreCounter 0
  refine ⟨count, ?_, ?_⟩
  · rw [hcount, ← Graph.partitionFunction_hardCoreInstance]
    decide +kernel
  · rw [hcount, ← Graph.partitionFunction_hardCoreInstance]
    decide +kernel

end ContractionHardCore

end Cslib.Complexity
