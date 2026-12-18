/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Problems.Coloring
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Directed
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Undirected
import CslibFrontier.Computability.Complexity.Problems.TSP
import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian

/-! # NP-complete graph problems: VertexCover, Coloring, Hamiltonian, and TSP tests -/

namespace CslibFrontierTests.NPCompleteGraphs

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Compositional `fun_prop` synthesis -/

example :
    ComputableInPolyTime IndependentSet.toVertexCover encIndependentSetInstance
        encVertexCoverInstance ∧
      ComputableInPolyTime VertexCover.verifier
        (encProd encVertexCoverInstance encBits) encBool ∧
      ComputableInPolyTime (KColoring.verifier 3) (encProd encGraph encBits) encBool ∧
      ComputableInPolyTime SAT.toThreeColoring encCNF encGraph ∧
      ComputableInPolyTime (SAT.toKColoring 2) encCNF encGraph ∧
      ComputableInPolyTime SAT.toDirHamPath encCNF encPathInstance ∧
      ComputableInPolyTime SAT.toDirHamCycle encCNF encGraph ∧
      ComputableInPolyTime
        (fun φ => IndependentSet.toVertexCover (SAT.toIndependentSet φ))
        encCNF encVertexCoverInstance := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> fun_prop

/-! ### `VertexCover` concrete and boundary tests -/

private def triangle : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩

-- A triangle has vertex covers with two vertices but none with one.
example :
    VertexCover.verifier (⟨triangle, 2⟩, [true, true, false]) = true ∧
      VertexCover.verifier (⟨triangle, 2⟩, [false, true, true]) = true ∧
      VertexCover.verifier (⟨triangle, 1⟩, [true, false, false]) = false ∧
      VertexCover.verifier (⟨triangle, 2⟩, [true, false, false]) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

example : (⟨triangle, 2⟩ : VertexCoverInstance) ∈ VertexCover := by
  rw [mem_VertexCover_iff]
  refine ⟨{0, 1}, by decide, fun u hu v hv huv => ?_, rfl⟩
  simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact (huv.ne rfl).elim | simp

example : (⟨triangle, 1⟩ : VertexCoverInstance) ∉ VertexCover := by
  rw [mem_VertexCover_iff]
  rintro ⟨S, -, hS, hcard⟩
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hcard
  have h₀₁ := hS 0 (by simp [triangle]) 1 (by simp [triangle])
    ((Graph.adjBool_eq_true_iff _ _ _).1 rfl)
  have h₁₂ := hS 1 (by simp [triangle]) 2 (by simp [triangle])
    ((Graph.adjBool_eq_true_iff _ _ _).1 rfl)
  have h₂₀ := hS 2 (by simp [triangle]) 0 (by simp [triangle])
    ((Graph.adjBool_eq_true_iff _ _ _).1 rfl)
  simp only [Finset.mem_singleton] at h₀₁ h₁₂ h₂₀
  omega

-- Covers have exactly `k` vertices: the triangle has one of all three vertices, but none of four.
example : (⟨triangle, 3⟩ : VertexCoverInstance) ∈ VertexCover ∧
    (⟨triangle, 4⟩ : VertexCoverInstance) ∉ VertexCover := by
  refine ⟨?_, fun h => absurd (mem_VertexCover_iff_exists_card_le.1 h).1 (by decide)⟩
  rw [mem_VertexCover_iff]
  refine ⟨{0, 1, 2}, by decide, fun u hu _ _ _ => Or.inl ?_, rfl⟩
  simpa [triangle] using hu

-- Empty graph: `k = 0` is accepted and `k = 1` is rejected.
example :
    VertexCover.verifier (⟨⟨[], []⟩, 0⟩, []) = true ∧
      VertexCover.verifier (⟨⟨[], []⟩, 1⟩, [true]) = false ∧
      (⟨⟨[], []⟩, 0⟩ : VertexCoverInstance) ∈ VertexCover ∧
      (⟨⟨[], []⟩, 1⟩ : VertexCoverInstance) ∉ VertexCover :=
  ⟨rfl, rfl, mem_VertexCover_iff.2 ⟨∅, by simp, by simp, rfl⟩, fun h =>
    absurd (mem_VertexCover_iff_exists_card_le.1 h).1 (by decide)⟩

-- Duplicate vertices count once; edges with an undeclared endpoint and self-loops are ignored;
-- oversized binary targets are rejected without unary expansion; and `toVertexCover` complements
-- the target within distinct declared vertices.
example :
    VertexCover.verifier (⟨⟨[0, 0, 1], [(0, 1)]⟩, 2⟩, [true, true, false]) = false ∧
      VertexCover.verifier (⟨⟨[0, 0, 1], [(0, 1)]⟩, 1⟩, [true, false, false]) = true ∧
      VertexCover.verifier
        (⟨⟨[10, 20], [(10, 99), (99, 20), (10, 10)]⟩, 0⟩, [false, false]) = true ∧
      VertexCover.verifier (⟨⟨[0, 1], [(0, 1)]⟩, 2 ^ 100⟩, [true, true]) = false ∧
      IndependentSet.toVertexCover ⟨triangle, 1⟩ = ⟨triangle, 2⟩ ∧
      IndependentSet.toVertexCover ⟨⟨[0, 0, 1], []⟩, 2⟩ = ⟨⟨[0, 0, 1], []⟩, 0⟩ ∧
      IndependentSet.toVertexCover ⟨triangle, 4⟩ = ⟨triangle, 4⟩ ∧
      IndependentSet.toVertexCover ⟨⟨[], []⟩, 0⟩ = ⟨⟨[], []⟩, 0⟩ :=
  ⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

/-! ### `KColoring` and `ThreeColoring` concrete and boundary tests -/

-- A certificate from a coloring `c`: block `i` of `k` bits has `c` of vertex `i` set bits.
private def certificate (k : ℕ) (G : Graph) (c : ℕ → ℕ) : List Bool :=
  (List.range (k * G.vertices.length)).map fun j =>
    decide (j % k < c (G.vertices.getD (j / k) 0))

-- Colors are counts of set bits in each vertex's block of `k` bits, and the triangle is
-- 3-colorable but not 2-colorable.
example :
    KColoring.colorOf 3 [5, 7] [true, false, false, true, true, false] 7 = 2 ∧
      KColoring.colorOf 3 [5, 7] [true, false, false, true, true, false] 5 = 1 ∧
      KColoring.verifier 3 (triangle, certificate 3 triangle id) = true ∧
      KColoring.verifier 2 (triangle, [false, false, true, false, true, true]) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

example : triangle ∈ ThreeColoring := by
  rw [mem_KColoring_iff]
  refine ⟨id, by decide, fun u _ v _ huv => huv.ne⟩

example : triangle ∉ KColoring 2 := by
  rw [mem_KColoring_iff]
  rintro ⟨c, hc, hadj⟩
  have h₀ := hc 0 (by simp [triangle])
  have h₁ := hc 1 (by simp [triangle])
  have h₂ := hc 2 (by simp [triangle])
  have h₀₁ := hadj 0 (by simp [triangle]) 1 (by simp [triangle])
    ((Graph.adjBool_eq_true_iff _ _ _).1 rfl)
  have h₁₂ := hadj 1 (by simp [triangle]) 2 (by simp [triangle])
    ((Graph.adjBool_eq_true_iff _ _ _).1 rfl)
  have h₂₀ := hadj 2 (by simp [triangle]) 0 (by simp [triangle])
    ((Graph.adjBool_eq_true_iff _ _ _).1 rfl)
  omega

-- The complete graph on four vertices is not 3-colorable.
private def k4 : Graph := ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]⟩

example : k4 ∉ ThreeColoring := by
  rw [mem_KColoring_iff]
  rintro ⟨c, hc, hadj⟩
  have h₀ := hc 0 (by simp [k4])
  have h₁ := hc 1 (by simp [k4])
  have h₂ := hc 2 (by simp [k4])
  have h₃ := hc 3 (by simp [k4])
  have h₀₁ := hadj 0 (by simp [k4]) 1 (by simp [k4]) ((Graph.adjBool_eq_true_iff _ _ _).1 rfl)
  have h₀₂ := hadj 0 (by simp [k4]) 2 (by simp [k4]) ((Graph.adjBool_eq_true_iff _ _ _).1 rfl)
  have h₀₃ := hadj 0 (by simp [k4]) 3 (by simp [k4]) ((Graph.adjBool_eq_true_iff _ _ _).1 rfl)
  have h₁₂ := hadj 1 (by simp [k4]) 2 (by simp [k4]) ((Graph.adjBool_eq_true_iff _ _ _).1 rfl)
  have h₁₃ := hadj 1 (by simp [k4]) 3 (by simp [k4]) ((Graph.adjBool_eq_true_iff _ _ _).1 rfl)
  have h₂₃ := hadj 2 (by simp [k4]) 3 (by simp [k4]) ((Graph.adjBool_eq_true_iff _ _ _).1 rfl)
  omega

example : KColoring.verifier 4 (k4, certificate 4 k4 id) = true := rfl

-- A block with all bits set encodes the out-of-range color `k`.
example : KColoring.verifier 3 (⟨[0], []⟩, [true, true, true]) = false := rfl

-- With `k = 0`, exactly the graphs without declared vertices are colorable.
example : KColoring.verifier 0 (⟨[], [(0, 1)]⟩, []) = true := rfl
example : KColoring.verifier 0 (⟨[0], []⟩, []) = false := rfl
example : (⟨[], [(0, 1)]⟩ : Graph) ∈ KColoring 0 :=
  mem_KColoring_iff.2 ⟨fun _ => 0, by simp, by simp⟩
example : (⟨[0], []⟩ : Graph) ∉ KColoring 0 := by
  rw [mem_KColoring_iff]
  rintro ⟨c, hc, -⟩
  exact Nat.not_lt_zero _ (hc 0 (by simp))

-- Duplicate vertices share the block of their first occurrence; undeclared edges are ignored.
example : KColoring.verifier 2
    (⟨[0, 1, 0], [(0, 1), (1, 7), (7, 0)]⟩, [false, false, true, false]) = true := rfl

/-! ### The 3-coloring gadget -/

-- The gadget graph of the empty formula is the palette triangle.
example : (SAT.toThreeColoring []).edges = [(0, 1), (1, 4), (4, 0)] := by decide
example : SAT.toThreeColoring [] ∈ ThreeColoring :=
  (SAT.toThreeColoring_mem_iff _).2 ⟨fun _ => true, rfl⟩

-- The stage `0` output of an empty clause is adjacent to all three palette vertices.
example : (SAT.toThreeColoring [[]]).edges =
    [(0, 1), (1, 4), (4, 0), (258, 0), (258, 4), (258, 1), (258, 4)] := by decide
example : SAT.toThreeColoring [[]] ∉ ThreeColoring := by
  rw [SAT.toThreeColoring_mem_iff]
  rintro ⟨σ, hσ⟩
  simp at hσ

-- A satisfiable formula: a coloring certificate read off a satisfying assignment.
private def unitFormula : CNF ℕ := [[(0, true)]]

private def unitColoring (v : ℕ) : ℕ :=
  if v = SAT.paletteVertex 1 ∨ v = SAT.literalVertex unitFormula (0, false) ∨
      v = SAT.gadgetVertex 0 0 2 ∨ v = SAT.gadgetVertex 0 1 1 then 1
  else if v = SAT.paletteVertex 2 ∨ v = SAT.gadgetVertex 0 1 0 then 2
  else 0

example : KColoring.verifier 3 (SAT.toThreeColoring unitFormula,
    certificate 3 (SAT.toThreeColoring unitFormula) unitColoring) = true := by decide

-- Complementary unit clauses: the gadget graph is not 3-colorable.
example : SAT.toThreeColoring [[(0, true)], [(0, false)]] ∉ ThreeColoring := by
  rw [SAT.toThreeColoring_mem_iff]
  rintro ⟨σ, hσ⟩
  cases h : σ 0 <;> simp [h] at hσ

-- A clause of width four is handled by the chain of OR gadgets.
example : SAT.toThreeColoring [[(0, false), (1, false), (2, false), (3, true)]] ∈ ThreeColoring :=
  (SAT.toThreeColoring_mem_iff _).2 ⟨fun _ => true, rfl⟩

-- Universal vertices for more colors: four colors for the gadget graph with one universal vertex.
example : (SAT.toKColoring 1 []).edges =
    [(0, 1), (1, 4), (4, 0), (12, 0), (12, 1), (12, 1), (12, 4), (12, 4), (12, 0)] := by
  decide
example : SAT.toKColoring 1 [[(0, true)]] ∈ KColoring 4 :=
  (SAT.toKColoring_mem_iff 1 _).2 ⟨fun _ => true, rfl⟩
example : SAT.toKColoring 2 [[(0, true)], [(0, false)]] ∉ KColoring 5 := by
  rw [SAT.toKColoring_mem_iff]
  rintro ⟨σ, hσ⟩
  cases h : σ 0 <;> simp [h] at hσ

/-! ### Directed Hamiltonian paths and cycles -/

-- A directed path through all vertices, and the boundary conventions for cycles: a single
-- vertex needs a self-loop.
example : (⟨⟨[0, 1, 2], [(0, 1), (1, 2)]⟩, 0, 2⟩ : PathInstance) ∈ DirHamPath :=
  ⟨[0, 1, 2], by decide, fun _ => Iff.rfl, rfl, rfl, by decide⟩

example : (⟨[0], [(0, 0)]⟩ : Graph) ∈ DirHamCycle :=
  ⟨[0], by decide, fun _ => Iff.rfl, by decide, (Cycle.chain_singleton _ _).2 (by decide)⟩

example : (⟨[0], []⟩ : Graph) ∉ DirHamCycle := by
  rintro ⟨p, hnd, hcov, hne, hch⟩
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have ha : a = 0 := by simpa using (hcov a).1 List.mem_cons_self
  obtain rfl : rest = [] := List.eq_nil_iff_forall_not_mem.2 fun b hb => by
    have hb0 : b = 0 := by simpa using (hcov b).1 (List.mem_cons_of_mem _ hb)
    exact (List.nodup_cons.1 hnd).1 (by rw [ha, ← hb0]; exact hb)
  simp at hch

-- Closing a path into a cycle needs an arc back to a start vertex that no arc enters.
example : (⟨[0, 1, 2], [(2, 0), (0, 1), (1, 2)]⟩ : Graph) ∈ DirHamCycle :=
  (Graph.mem_DirHamCycle_cons_iff (G := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩) (by decide)
    (fun u => by simp)).2 ⟨[0, 1, 2], by decide, fun _ => Iff.rfl, rfl, rfl, by decide⟩

-- The diamond graph of the empty formula is the single top node, and that of a unit clause has
-- one diamond with a row of six nodes and one clause node.
example : SAT.toDirHamPath [] = ⟨⟨[0], []⟩, 0, 0⟩ := by decide
example : SAT.toDirHamPath [] ∈ DirHamPath := (SAT.toDirHamPath_mem_iff _).2 ⟨fun _ => true, rfl⟩

example : SAT.toDirHamPath [[(0, true)]] =
    ⟨⟨[0, 1, 2, 3, 17, 82, 257, 626, 6],
      [(0, 2), (0, 626), (2, 1), (626, 1), (2, 3), (3, 2), (3, 17), (17, 3), (17, 82), (82, 17),
        (82, 257), (257, 82), (257, 626), (626, 257), (17, 6), (6, 82)]⟩, 0, 1⟩ := by
  decide

-- The rightward traversal with the detour through the clause node.
example : (SAT.toDirHamPath [[(0, true)]]).graph.IsDirHamPath 0 1
    [0, 2, 3, 17, 6, 82, 257, 626, 1] :=
  ⟨by decide, fun _ => (show [0, 2, 3, 17, 6, 82, 257, 626, 1].Perm
    [0, 1, 2, 3, 17, 82, 257, 626, 6] by decide).mem_iff, rfl, rfl, by decide⟩

-- The empty clause has no detour into its node, and complementary unit clauses are unsatisfiable.
example : SAT.toDirHamPath [[]] ∉ DirHamPath := by
  rw [SAT.toDirHamPath_mem_iff]
  rintro ⟨σ, hσ⟩
  simp at hσ

example : SAT.toDirHamCycle [[(0, true)]] ∈ DirHamCycle :=
  (SAT.toDirHamCycle_mem_iff _).2 ⟨fun _ => true, rfl⟩

example : SAT.toDirHamCycle [[(0, true)], [(0, false)]] ∉ DirHamCycle := by
  rw [SAT.toDirHamCycle_mem_iff]
  rintro ⟨σ, hσ⟩
  cases h : σ 0 <;> simp [h] at hσ

-- Clauses wider than three literals and repeated variables are handled.
example : SAT.toDirHamPath [[(0, false), (1, false), (0, true), (2, false)], [(1, true)]] ∈
    DirHamPath :=
  (SAT.toDirHamPath_mem_iff _).2 ⟨fun _ => true, rfl⟩

/-! ### Diamond detours -/

example :
    Diamond.detourArcs { clause := 1, row := 0, slot := 2, leftToRight := true } =
      [(Diamond.rowNode 0 8, Diamond.clauseNode 1),
        (Diamond.clauseNode 1, Diamond.rowNode 0 9)] := rfl

example :
    Diamond.detourArcs ⟨1, 0, 2, false⟩ =
      [(Diamond.rowNode 0 9, Diamond.clauseNode 1),
        (Diamond.clauseNode 1, Diamond.rowNode 0 8)] := rfl

example {a b : Diamond.Detour} (h0 : a.clause = b.clause) (h1 : a.row = b.row)
    (h2 : a.slot = b.slot) (h3 : a.leftToRight = b.leftToRight) : a = b :=
  Diamond.Detour.ext h0 h1 h2 h3

example : ComputableInPolyTime (fun d : Diamond.Detour => d.clause)
    Diamond.encDetour encUnary := by
  fun_prop

example : ComputableInPolyTime (fun d : Diamond.Detour => d.row)
    Diamond.encDetour encUnary := by
  fun_prop

example : ComputableInPolyTime (fun d : Diamond.Detour => d.slot)
    Diamond.encDetour encUnary := by
  fun_prop

example : ComputableInPolyTime (fun d : Diamond.Detour => d.leftToRight)
    Diamond.encDetour encBool := by
  fun_prop

example :
    ComputableInPolyTime
      (fun d : Diamond.Detour => Diamond.Detour.mk d.clause d.row d.slot (!d.leftToRight))
      Diamond.encDetour Diamond.encDetour := by
  fun_prop

end CslibFrontierTests.NPCompleteGraphs

namespace CslibFrontierTests.NPCompleteGraphs.Hamiltonian

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Compositional `fun_prop` synthesis and extensionality -/

example {x y : PathInstance} (hg : x.graph = y.graph) (hs : x.source = y.source)
    (ht : x.target = y.target) : x = y := by
  ext <;> simp [*]

example :
    ComputableInPolyTime PathInstance.graph encPathInstance encGraph ∧
      ComputableInPolyTime PathInstance.source encPathInstance encNat ∧
      ComputableInPolyTime PathInstance.target encPathInstance encNat ∧
      ComputableInPolyTime (fun x : PathInstance => (⟨x.graph, x.target, x.source⟩ : PathInstance))
        encPathInstance encPathInstance := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fun_prop

example : ComputableInPolyTime DirHamPath.verifier (encProd encPathInstance encBits) encBool := by
  fun_prop

example : ComputableInPolyTime DirHamCycle.verifier (encProd encGraph encBits) encBool := by
  fun_prop

example : ComputableInPolyTime HamPath.verifier (encProd encPathInstance encBits) encBool := by
  fun_prop

example : ComputableInPolyTime HamCycle.verifier (encProd encGraph encBits) encBool := by
  fun_prop

example : ComputableInPolyTime (fun x : List ℕ × List Bool => Graph.decodeVertexList x.1 x.2)
    (encProd (encList encNat) encBits) (encList encNat) := by
  fun_prop

/-! ### Decoding certificates -/

-- A certificate naming the list `p` of vertices of `V`: one block of `V.length` bits for each
-- entry of `p`, whose number of set bits is the first position of the entry in `V`.
private def certificate (V p : List ℕ) : List Bool :=
  p.flatMap fun v => (List.range V.length).map fun c => decide (c < V.idxOf v)

example : Graph.decodeVertexList [3, 5, 7] (certificate [3, 5, 7] [7, 3, 5]) = [7, 3, 5] := rfl

-- One block for each distinct vertex; trailing bits are ignored.
example : Graph.decodeVertexList [3, 5, 3] (certificate [3, 5, 3] [5, 3] ++ [true, true]) =
    [5, 3] := rfl

-- Decoding is total: missing bits read as `false`, and a block with all bits set names the
-- fallback vertex `0`.
example : Graph.decodeVertexList [3, 5, 7] [] = [3, 3, 3] := rfl
example : Graph.decodeVertexList [3, 5] [true, true, false, true] = [0, 5] := rfl

-- The executable list tests.
example : Graph.enumeratesBool [3, 5, 3] [5, 3] = true := rfl
example : Graph.enumeratesBool [3, 5, 3] [5, 3, 5] = false := rfl
example : Graph.enumeratesBool [3, 5] [5, 3, 0] = false := rfl
example : Graph.enumeratesBool [3, 5] [5] = false := rfl
example : Graph.chainBool (fun u v => decide (v = u + 1)) [2, 3, 4] = true := rfl
example : Graph.chainBool (fun u v => decide (v = u + 1)) [2, 4] = false := rfl
example : Graph.cycleChainBool (fun u v => decide (v = u + 1)) [2, 3, 4] = false := rfl
example : Graph.cycleChainBool (fun u v => decide (v % 3 = (u + 1) % 3)) [2, 3, 4] = true := rfl
example : Graph.cycleChainBool (fun _ _ => false) [] = true := rfl
example : Graph.cycleChainBool (fun u v => decide (u = v)) [7] = true := rfl

/-! ### Directed Hamiltonian paths -/

private def dpath : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩

example : DirHamPath.verifier (⟨dpath, 0, 2⟩, certificate dpath.vertices [0, 1, 2]) = true := rfl
-- Arcs are directed.
example : DirHamPath.verifier (⟨dpath, 2, 0⟩, certificate dpath.vertices [2, 1, 0]) = false := rfl
-- Wrong endpoints, a repeated vertex, and a missing arc are rejected.
example : DirHamPath.verifier (⟨dpath, 0, 1⟩, certificate dpath.vertices [0, 1, 2]) = false := rfl
example : DirHamPath.verifier (⟨dpath, 0, 2⟩, certificate dpath.vertices [0, 1, 1]) = false := rfl
example : DirHamPath.verifier (⟨dpath, 1, 2⟩, certificate dpath.vertices [1, 0, 2]) = false := rfl

example : (⟨dpath, 0, 2⟩ : PathInstance) ∈ DirHamPath :=
  ⟨[0, 1, 2], by decide, fun v => by simp [dpath], rfl, rfl, by simp [dpath]⟩

-- An undeclared endpoint is rejected.
example : DirHamPath.verifier (⟨dpath, 0, 9⟩, certificate dpath.vertices [0, 1, 2]) = false := rfl

example : (⟨dpath, 0, 9⟩ : PathInstance) ∉ DirHamPath := by
  rintro ⟨p, -, hmem, -, ht, -⟩
  have := (hmem 9).1 (List.mem_of_getLast? ht)
  simp [dpath] at this

-- `s = t` on a one-vertex graph is accepted.
example : DirHamPath.verifier (⟨⟨[5], []⟩, 5, 5⟩, [false]) = true := rfl

example : (⟨⟨[5], []⟩, 5, 5⟩ : PathInstance) ∈ DirHamPath :=
  ⟨[5], by decide, fun v => by simp, rfl, rfl, by simp⟩

-- The empty graph has no Hamiltonian path.
example : DirHamPath.verifier (⟨⟨[], []⟩, 0, 0⟩, []) = false := rfl

example : (⟨⟨[], []⟩, 0, 0⟩ : PathInstance) ∉ DirHamPath := by
  rintro ⟨p, -, hmem, hs, -⟩
  have := (hmem 0).1 (List.mem_of_head? hs)
  simp at this

-- Duplicate vertex entries count once.
example : DirHamPath.verifier (⟨⟨[0, 1, 0], [(0, 1)]⟩, 0, 1⟩, certificate [0, 1, 0] [0, 1]) =
    true := rfl

-- Arcs with an undeclared endpoint are never used.
private def detour : Graph := ⟨[0, 1], [(0, 7), (7, 1)]⟩

example : DirHamPath.verifier (⟨detour, 0, 1⟩, certificate detour.vertices [0, 1]) = false := rfl

example : (⟨detour, 0, 1⟩ : PathInstance) ∉ DirHamPath := by
  rintro ⟨p, hnd, hmem, hs, ht, hch⟩
  have hlen := ((List.perm_ext_iff_of_nodup hnd (by decide : [0, 1].Nodup)).2 hmem).length_eq
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
  simp only [List.head?_cons, Option.some.injEq] at hs
  simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at ht
  subst hs ht
  simp [detour] at hch

/-! ### Directed Hamiltonian cycles -/

private def dtriangle : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩

example : DirHamCycle.verifier (dtriangle, certificate dtriangle.vertices [0, 1, 2]) = true := rfl
example : DirHamCycle.verifier (dtriangle, certificate dtriangle.vertices [1, 2, 0]) = true := rfl
example : DirHamCycle.verifier (dtriangle, certificate dtriangle.vertices [0, 2, 1]) = false := rfl
-- The closing arc is checked: the path graph has no Hamiltonian cycle.
example : DirHamCycle.verifier (dpath, certificate dpath.vertices [0, 1, 2]) = false := rfl

-- Two vertices need arcs in both directions.
example : DirHamCycle.verifier (⟨[0, 1], [(0, 1), (1, 0)]⟩, certificate [0, 1] [0, 1]) = true :=
  rfl
example : DirHamCycle.verifier (⟨[0, 1], [(0, 1)]⟩, certificate [0, 1] [0, 1]) = false := rfl

-- A single vertex with a self-loop has a directed Hamiltonian cycle; without it, it has none.
example : DirHamCycle.verifier (⟨[0], [(0, 0)]⟩, [false]) = true := rfl
example : DirHamCycle.verifier (⟨[0], []⟩, [false]) = false := rfl

example : (⟨[0], [(0, 0)]⟩ : Graph) ∈ DirHamCycle :=
  ⟨[0], by decide, fun v => by simp, by simp, by simp⟩

-- The empty graph has no directed Hamiltonian cycle.
example : DirHamCycle.verifier (⟨[], []⟩, []) = false := rfl

example : (⟨[], []⟩ : Graph) ∉ DirHamCycle := by
  rintro ⟨p, -, hmem, hne, -⟩
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil p hne
  simpa using (hmem a).1 ha

/-! ### Undirected Hamiltonian paths -/

example : HamPath.verifier (⟨dpath, 0, 2⟩, certificate dpath.vertices [0, 1, 2]) = true := rfl
-- Edges are undirected.
example : HamPath.verifier (⟨dpath, 2, 0⟩, certificate dpath.vertices [2, 1, 0]) = true := rfl
example : HamPath.verifier (⟨dpath, 1, 2⟩, certificate dpath.vertices [1, 0, 2]) = false := rfl

example : (⟨dpath, 2, 0⟩ : PathInstance) ∈ HamPath := by
  rw [mem_HamPath_iff]
  refine ⟨[2, 1, 0], by decide,
    fun _ => (by decide : [2, 1, 0].Perm dpath.vertices).mem_iff, rfl, rfl, ?_⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨(Graph.adjBool_eq_true_iff _ _ _).1 rfl, (Graph.adjBool_eq_true_iff _ _ _).1 rfl⟩

-- An undeclared endpoint is rejected.
example : HamPath.verifier (⟨dpath, 9, 2⟩, certificate dpath.vertices [0, 1, 2]) = false := rfl

example : (⟨dpath, 9, 2⟩ : PathInstance) ∉ HamPath := by
  rintro ⟨hs, -⟩
  simp [dpath] at hs

-- `s = t` on a one-vertex graph is accepted.
example : HamPath.verifier (⟨⟨[5], []⟩, 5, 5⟩, [false]) = true := rfl

example : (⟨⟨[5], []⟩, 5, 5⟩ : PathInstance) ∈ HamPath := by
  rw [mem_HamPath_iff]
  exact ⟨[5], by decide, fun v => by simp, rfl, rfl, by simp⟩

-- The empty graph has no Hamiltonian path.
example : HamPath.verifier (⟨⟨[], []⟩, 0, 0⟩, []) = false := rfl

example : (⟨⟨[], []⟩, 0, 0⟩ : PathInstance) ∉ HamPath := by
  rintro ⟨hs, -⟩
  simp at hs

-- Duplicate vertex entries count once.
example : HamPath.verifier (⟨⟨[0, 1, 0], [(1, 0)]⟩, 0, 1⟩, certificate [0, 1, 0] [0, 1]) = true :=
  rfl

-- Edges with an undeclared endpoint are never used.
example : HamPath.verifier (⟨detour, 0, 1⟩, certificate detour.vertices [0, 1]) = false := rfl

example : (⟨detour, 0, 1⟩ : PathInstance) ∉ HamPath := by
  rw [mem_HamPath_iff]
  rintro ⟨p, hnd, hmem, hs, ht, hch⟩
  have hlen := ((List.perm_ext_iff_of_nodup hnd (by decide : [0, 1].Nodup)).2 hmem).length_eq
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
  simp only [List.head?_cons, Option.some.injEq] at hs
  simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at ht
  subst hs ht
  rw [List.isChain_pair, ← Graph.adjBool_eq_true_iff] at hch
  exact absurd hch (by decide)

/-! ### Undirected Hamiltonian cycles -/

example : HamCycle.verifier (dtriangle, certificate dtriangle.vertices [0, 1, 2]) = true := rfl
-- Edges are undirected.
example : HamCycle.verifier (dtriangle, certificate dtriangle.vertices [0, 2, 1]) = true := rfl
-- The path graph has a Hamiltonian path but no Hamiltonian cycle.
example : HamCycle.verifier (dpath, certificate dpath.vertices [0, 1, 2]) = false := rfl

example : dtriangle ∈ HamCycle := by
  rw [mem_HamCycle_iff]
  refine ⟨[0, 1, 2], by decide, fun v => by simp [dtriangle], le_rfl, ?_⟩
  rw [← Graph.cycleChainBool_eq_true_iff (Graph.adjBool_eq_true_iff dtriangle)]
  rfl

-- A Hamiltonian cycle needs three vertices: one or two vertices never suffice, even with a
-- self-loop or with edges in both directions.
example : HamCycle.verifier (⟨[0], [(0, 0)]⟩, [false]) = false := rfl
example : HamCycle.verifier (⟨[0, 1], [(0, 1), (1, 0)]⟩, certificate [0, 1] [0, 1]) = false := rfl

example : (⟨[0], [(0, 0)]⟩ : Graph) ∉ HamCycle := by
  rw [mem_HamCycle_iff]
  rintro ⟨p, hnd, hmem, hlen, -⟩
  have := ((List.perm_ext_iff_of_nodup hnd (by decide : [0].Nodup)).2 hmem).length_eq
  simp only [List.length_singleton] at this
  omega

-- The empty graph has no Hamiltonian cycle.
example : HamCycle.verifier (⟨[], []⟩, []) = false := rfl

example : (⟨[], []⟩ : Graph) ∉ HamCycle := by
  rw [mem_HamCycle_iff]
  rintro ⟨p, -, hmem, hlen, -⟩
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil p (List.ne_nil_of_length_pos (by omega))
  simpa using (hmem a).1 ha

-- Duplicate vertex entries count once.
example : HamCycle.verifier (⟨[0, 1, 2, 0], [(0, 1), (1, 2), (2, 0)]⟩,
    certificate [0, 1, 2, 0] [0, 1, 2]) = true := rfl

end CslibFrontierTests.NPCompleteGraphs.Hamiltonian

namespace CslibFrontierTests.NPCompleteGraphs.TSP

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Compositional `fun_prop` synthesis -/

example : ComputableInPolyTime HamCycle.toTSP encGraph encTSP := by fun_prop

example : ComputableInPolyTime TSP.verifier (encProd encTSP encBits) encBool := by fun_prop

example : ComputableInPolyTime (fun x : TSPInstance => (⟨x.dist, x.bound + 1⟩ : TSPInstance))
    encTSP encTSP := by fun_prop

example : ComputableInPolyTime (fun x : List (List ℕ) × List ℕ => TSP.tourLength x.1 x.2)
    (encProd (encList (encList encNat)) (encList encNat)) encNat := by
  fun_prop

-- Tour lengths compose with the binary comparison and sum certificates.
example : ComputableInPolyTime
    (fun x : (List (List ℕ) × List ℕ) × ℕ => decide (TSP.tourLength x.1.1 x.1.2 + x.2 ≤ x.2 * 2))
    (encProd (encProd (encList (encList encNat)) (encList encNat)) encNat) encBool := by
  fun_prop

/-- Non-membership in `TSP`, checked over the permutations of the cities. -/
private theorem notMem_TSP {x : TSPInstance}
    (h : ∀ p ∈ (List.range x.dist.length).permutations', x.bound < TSP.tourLength x.dist p) :
    x ∉ TSP := fun ⟨p, hp, hlen⟩ =>
  absurd hlen (Nat.not_le.2 (h p (List.mem_permutations'.2 hp)))

/-! ### Distances and tour lengths -/

-- Four cities on a cycle of distance-`1` steps, with distance `5` across.
private def square : List (List ℕ) := [[0, 1, 5, 1], [1, 0, 1, 5], [5, 1, 0, 1], [1, 5, 1, 0]]

example : TSP.dist square 0 2 = 5 := rfl
example : TSP.tourLength square [0, 1, 2, 3] = 4 := rfl
example : TSP.tourLength square [1, 2, 3, 0] = 4 := rfl
example : TSP.tourLength square [0, 2, 1, 3] = 12 := rfl

-- Distances need not be symmetric: the direction of the tour matters.
private def oneWay : List (List ℕ) := [[0, 1, 9], [9, 0, 1], [1, 9, 0]]

example : TSP.tourLength oneWay [0, 1, 2] = 3 := rfl
example : TSP.tourLength oneWay [0, 2, 1] = 27 := rfl

-- The tour length as a sum over positions, the last one returning to the first city.
example : TSP.tourLength oneWay [0, 1, 2] =
    TSP.dist oneWay 0 1 + TSP.dist oneWay 1 2 + TSP.dist oneWay 2 0 := by
  rw [TSP.tourLength_eq_sum]
  rfl

-- The empty tour has length `0`; a tour of one city pays its diagonal entry.
example : TSP.tourLength square [] = 0 := rfl
example : TSP.tourLength [[7]] [0] = 7 := rfl

-- Entries missing from ragged rows, or from missing rows, read `0`.
example : TSP.dist [[3], []] 0 0 = 3 := rfl
example : TSP.dist [[3], []] 0 1 = 0 := rfl
example : TSP.dist [[3], []] 5 0 = 0 := rfl
example : TSP.tourLength [[3], []] [0, 1] = 0 := rfl

/-! ### Membership in `TSP` -/

example : (⟨square, 4⟩ : TSPInstance) ∈ TSP := ⟨[0, 1, 2, 3], by decide, by decide⟩
example : (⟨square, 3⟩ : TSPInstance) ∉ TSP := notMem_TSP (by decide)
example : (⟨oneWay, 3⟩ : TSPInstance) ∈ TSP := ⟨[0, 1, 2], by decide, by decide⟩
example : (⟨oneWay, 2⟩ : TSPInstance) ∉ TSP := notMem_TSP (by decide)

-- The matrix without rows is a yes-instance, through the empty tour.
example : (⟨[], 0⟩ : TSPInstance) ∈ TSP := ⟨[], by decide, by decide⟩

-- One city: the tour pays the diagonal entry.
example : (⟨[[0]], 0⟩ : TSPInstance) ∈ TSP := ⟨[0], by decide, by decide⟩
example : (⟨[[1]], 0⟩ : TSPInstance) ∉ TSP := notMem_TSP (by decide)

-- Ragged matrices: missing entries read `0`, so here every tour has length `0`.
example : (⟨[[3], []], 0⟩ : TSPInstance) ∈ TSP := ⟨[0, 1], by decide, by decide⟩

-- Rows of different lengths: the tour `[0, 2, 1]` pays `0 + 7 + 1`, and `[0, 1, 2]` pays
-- `2 + 0 + 7`.
private def ragged : List (List ℕ) := [[0, 2], [1], [7, 7, 7]]

example : (⟨ragged, 8⟩ : TSPInstance) ∈ TSP := ⟨[0, 2, 1], by decide, by decide⟩
example : (⟨ragged, 7⟩ : TSPInstance) ∉ TSP := notMem_TSP (by decide)

-- The budget is a natural number of any size; the binary encoding stays short.
example : (⟨square, 2 ^ 100⟩ : TSPInstance) ∈ TSP := ⟨[0, 1, 2, 3], by decide, by decide⟩
example : (encNat (2 ^ 100)).length = 101 := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_pow]

/-! ### The verifier -/

-- A certificate naming the tour `p` of `n` cities: one block of `n` bits for each city of `p`,
-- whose number of set bits is that city.
private def tour (n : ℕ) (p : List ℕ) : List Bool :=
  p.flatMap fun c => (List.range n).map fun i => decide (i < c)

example : Graph.decodeVertexList (List.range 4) (tour 4 [0, 2, 1, 3]) = [0, 2, 1, 3] := rfl

-- The cheapest tour of `square` is accepted at budget `4` and rejected at budget `3`; a costlier
-- tour needs a larger budget.
example : TSP.verifier (⟨square, 4⟩, tour 4 [0, 1, 2, 3]) = true := rfl
example : TSP.verifier (⟨square, 3⟩, tour 4 [0, 1, 2, 3]) = false := rfl
example : TSP.verifier (⟨square, 12⟩, tour 4 [0, 2, 1, 3]) = true := rfl
example : TSP.verifier (⟨square, 11⟩, tour 4 [0, 2, 1, 3]) = false := rfl

-- An ordering that repeats or omits a city is rejected whatever the budget.
example : TSP.verifier (⟨square, 100⟩, tour 4 [0, 0, 1, 2]) = false := rfl
example : TSP.verifier (⟨square, 100⟩, []) = false := rfl

-- The direction of the tour matters for asymmetric distances.
example : TSP.verifier (⟨oneWay, 3⟩, tour 3 [0, 1, 2]) = true := rfl
example : TSP.verifier (⟨oneWay, 3⟩, tour 3 [0, 2, 1]) = false := rfl

-- Boundaries: the matrix without rows is accepted with the empty certificate, and a single city
-- pays its diagonal entry.
example : TSP.verifier (⟨[], 0⟩, []) = true := rfl
example : TSP.verifier (⟨[[1]], 0⟩, tour 1 [0]) = false := rfl
example : TSP.verifier (⟨[[1]], 1⟩, tour 1 [0]) = true := rfl

-- Ragged matrices: missing entries read `0`.
example : TSP.verifier (⟨ragged, 8⟩, tour 3 [0, 2, 1]) = true := rfl
example : TSP.verifier (⟨ragged, 7⟩, tour 3 [0, 2, 1]) = false := rfl

-- Binary distances and budgets: distances `2 ^ 100` are added and compared without unary
-- expansion.
example : TSP.verifier (⟨[[0, 2 ^ 100], [2 ^ 100, 0]], 2 ^ 101⟩, tour 2 [0, 1]) = true := by
  decide
example : TSP.verifier (⟨[[0, 2 ^ 100], [2 ^ 100, 0]], 2 ^ 101 - 1⟩, tour 2 [1, 0]) = false := by
  decide

/-! ### The reduction from `HamCycle` -/

-- The cycle on four vertices: distance `1` along the cycle, `2` across and on the diagonal.
private def c4 : Graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3), (3, 0)]⟩

example : HamCycle.toTSP c4 =
    ⟨[[2, 1, 2, 1], [1, 2, 1, 2], [2, 1, 2, 1], [1, 2, 1, 2]], 4⟩ := by decide

example : HamCycle.toTSP c4 ∈ TSP := ⟨[0, 1, 2, 3], by decide, by decide⟩
example : c4 ∈ HamCycle := (HamCycle.toTSP_mem_iff c4).1 ⟨[0, 1, 2, 3], by decide, by decide⟩

-- The path on four vertices has no Hamiltonian cycle: every tour pays `2` for a missing edge.
private def p4 : Graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3)]⟩

example : p4 ∉ HamCycle := fun h => notMem_TSP (by decide) ((HamCycle.toTSP_mem_iff p4).2 h)

-- Cities are the distinct declared vertices in the order of their first occurrences; labels
-- need not be contiguous, and self-loops are ignored.
private def triangle : Graph :=
  ⟨[10, 20, 10, 30], [(10, 20), (20, 30), (30, 10), (10, 10)]⟩

example : triangle.distinctVertices = [10, 20, 30] := by decide
example : HamCycle.toTSP triangle = ⟨[[2, 1, 1], [1, 2, 1], [1, 1, 2]], 3⟩ := by decide
example : triangle ∈ HamCycle :=
  (HamCycle.toTSP_mem_iff triangle).1 ⟨[0, 1, 2], by decide, by decide⟩

-- Edges with an undeclared endpoint are never used: `0 - 7 - 2` does not close the path.
private def detour : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 7), (7, 0)]⟩

example : HamCycle.toTSP detour = ⟨[[2, 1, 2], [1, 2, 1], [2, 1, 2]], 3⟩ := by decide
example : detour ∉ HamCycle :=
  fun h => notMem_TSP (by decide) ((HamCycle.toTSP_mem_iff detour).2 h)

-- Graphs with fewer than three distinct vertices map to a fixed no-instance.
example : HamCycle.toTSP ⟨[0, 1, 0], [(0, 1)]⟩ = ⟨[[1]], 0⟩ := by decide
example : HamCycle.toTSP ⟨[], []⟩ = ⟨[[1]], 0⟩ := by decide
example : (⟨[0, 1, 0], [(0, 1)]⟩ : Graph) ∉ HamCycle :=
  fun h => notMem_TSP (by decide) ((HamCycle.toTSP_mem_iff _).2 h)
example : (⟨[], []⟩ : Graph) ∉ HamCycle :=
  fun h => notMem_TSP (by decide) ((HamCycle.toTSP_mem_iff _).2 h)

end CslibFrontierTests.NPCompleteGraphs.TSP

namespace CslibFrontierTests.NPCompleteGraphs.Undirected

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Polynomial-time reductions -/

example : ComputableInPolyTime Graph.split encGraph encGraph := by fun_prop

example : ComputableInPolyTime DirHamPath.toHamPath encPathInstance encPathInstance := by
  fun_prop

-- Certificates compose: splitting twice is polynomial-time.
example : ComputableInPolyTime (fun G : Graph => G.split.split) encGraph encGraph := by
  fun_prop

/-! ### The split graph -/

-- Gadget vertices are `Nat.pair` of the first-occurrence index and the position in the gadget.
example : Graph.split ⟨[0, 1], [(0, 1)]⟩ =
    ⟨[0, 1, 4, 2, 3, 5], [(0, 1), (1, 4), (2, 3), (3, 5), (4, 2)]⟩ := by decide

-- A self-loop `(v, v)` becomes the edge `out(v) - in(v)`: the split graph is a triangle.
example : Graph.split ⟨[0], [(0, 0)]⟩ = ⟨[0, 1, 4], [(0, 1), (1, 4), (4, 0)]⟩ := by decide

-- An arc to an undeclared vertex becomes an edge to the undeclared label `Nat.pair 1 0 = 2`.
example : Graph.split ⟨[0], [(0, 7)]⟩ = ⟨[0, 1, 4], [(0, 1), (1, 4), (4, 2)]⟩ := by decide
example : 2 ∉ (Graph.split ⟨[0], [(0, 7)]⟩).vertices := by decide

-- Repeated vertex entries share the gadget of their first occurrence.
example : Graph.split ⟨[5, 5], []⟩ =
    ⟨[0, 1, 4, 0, 1, 4], [(0, 1), (1, 4), (0, 1), (1, 4)]⟩ := by decide

-- The labels of an undeclared vertex are never declared vertices of the split graph.
example : Graph.splitVertex ⟨[0, 1], []⟩ 9 0 ∉ (Graph.split ⟨[0, 1], []⟩).vertices := by decide

/-! ### Hamiltonian paths -/

private def path3 : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩

private theorem path3_mem_DirHamPath : (⟨path3, 0, 2⟩ : PathInstance) ∈ DirHamPath :=
  ⟨[0, 1, 2], by decide, fun _ => Iff.rfl, rfl, rfl, by decide⟩

example : (⟨path3.split, path3.splitVertex 0 0, path3.splitVertex 2 2⟩ : PathInstance) ∈ HamPath :=
  (Graph.split_mem_HamPath_iff _ _ _).2 path3_mem_DirHamPath

example : DirHamPath.toHamPath ⟨path3, 0, 2⟩ ∈ HamPath :=
  (DirHamPath.toHamPath_mem_iff _).2 path3_mem_DirHamPath

-- The path cannot be traversed backwards: `2` has no outgoing arc.
example : (⟨path3.split, path3.splitVertex 2 0, path3.splitVertex 0 2⟩ : PathInstance) ∉
    HamPath := by
  rw [Graph.split_mem_HamPath_iff]
  rintro ⟨p, -, hcov, hs, -, hch⟩
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.1 hs
  rcases l with _ | ⟨y, l⟩
  · simpa [path3] using (hcov 0).2 (by decide)
  · have := (List.isChain_cons_cons.1 hch).1
    simp [path3] at this

-- An undeclared start vertex makes both instances negative.
example : (⟨path3.split, path3.splitVertex 7 0, path3.splitVertex 2 2⟩ : PathInstance) ∉
    HamPath := by
  rw [Graph.split_mem_HamPath_iff]
  rintro ⟨p, -, hcov, hs, -⟩
  simpa [path3] using (hcov 7).1 (List.mem_of_head? hs)

-- `s = t` in a one-vertex graph: the path `in(0) - mid(0) - out(0)`.
example : (⟨Graph.split ⟨[0], []⟩, Graph.splitVertex ⟨[0], []⟩ 0 0,
    Graph.splitVertex ⟨[0], []⟩ 0 2⟩ : PathInstance) ∈ HamPath :=
  (Graph.split_mem_HamPath_iff _ _ _).2 ⟨[0], by decide, fun _ => Iff.rfl, rfl, rfl, by decide⟩

/-! ### Hamiltonian cycles -/

/-- A declared vertex without outgoing arcs rules out a directed Hamiltonian cycle. -/
private theorem notMem_DirHamCycle_of_sink {G : Graph} {v : ℕ} (hv : v ∈ G.vertices)
    (hsink : ∀ w, (v, w) ∉ G.edges) : G ∉ DirHamCycle := by
  rintro ⟨p, -, hcov, -, hch⟩
  obtain ⟨A, B, rfl⟩ := List.append_of_mem ((hcov v).2 hv)
  rw [Cycle.coe_eq_coe.2 (List.isRotated_append (l := A) (l' := v :: B)), List.cons_append,
    Cycle.chain_coe_cons, List.isChain_cons] at hch
  rcases hBA : B ++ A with _ | ⟨y, l⟩
  · exact hsink v (hch.1 v (by simp [hBA]))
  · exact hsink y (hch.1 y (by simp [hBA]))

private def triangle : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩

example : triangle ∈ DirHamCycle :=
  ⟨[0, 1, 2], by decide, fun _ => Iff.rfl, by decide, by
    rw [Cycle.chain_coe_cons]
    decide⟩

example : triangle.split ∈ HamCycle :=
  (Graph.split_mem_HamCycle_iff _).2 ⟨[0, 1, 2], by decide, fun _ => Iff.rfl, by decide, by
    rw [Cycle.chain_coe_cons]
    decide⟩

-- The directed path `0 → 1 → 2` has no Hamiltonian cycle, so neither has its split graph.
example : path3.split ∉ HamCycle := by
  rw [Graph.split_mem_HamCycle_iff]
  exact notMem_DirHamCycle_of_sink (v := 2) (by decide) (by simp [path3])

-- A directed 2-cycle: its split graph is a 6-cycle.
example : Graph.split ⟨[0, 1], [(0, 1), (1, 0)]⟩ ∈ HamCycle :=
  (Graph.split_mem_HamCycle_iff _).2 ⟨[0, 1], by decide, fun _ => Iff.rfl, by decide, by
    rw [Cycle.chain_coe_cons]
    decide⟩

-- A single arc between two vertices gives a path, not a cycle.
example : Graph.split ⟨[0, 1], [(0, 1)]⟩ ∉ HamCycle := by
  rw [Graph.split_mem_HamCycle_iff]
  exact notMem_DirHamCycle_of_sink (v := 1) (by decide) (by simp)

-- A single vertex is a directed Hamiltonian cycle exactly with a self-loop; the split graph is
-- then a triangle, and otherwise a path on three vertices.
example : Graph.split ⟨[0], [(0, 0)]⟩ ∈ HamCycle :=
  (Graph.split_mem_HamCycle_iff _).2
    ⟨[0], by decide, fun _ => Iff.rfl, by decide, (Cycle.chain_singleton _ _).2 (by decide)⟩

example : Graph.split ⟨[0], []⟩ ∉ HamCycle := by
  rw [Graph.split_mem_HamCycle_iff]
  exact notMem_DirHamCycle_of_sink (v := 0) (by decide) (by simp)

-- The empty graph has no Hamiltonian cycle.
example : Graph.split ⟨[], []⟩ ∉ HamCycle := by
  rw [Graph.split_mem_HamCycle_iff]
  rintro ⟨p, -, hcov, hne, -⟩
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil p hne
  simpa using (hcov v).1 hv

end CslibFrontierTests.NPCompleteGraphs.Undirected
