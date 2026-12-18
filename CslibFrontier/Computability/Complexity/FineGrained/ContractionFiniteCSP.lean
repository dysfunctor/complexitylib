/-
Copyright (c) 2026 Samuel Schlesinger, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Positions
public import CslibFrontier.Computability.PolyTime.CSP.ToCNF
public import CslibFrontier.Logics.Propositional.CSP.ExpandBits
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Complexity.FineGrained.ContractionPartitionFunction
import CslibFrontier.Computability.Complexity.Problems.Graph.HardCore
import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatchingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Preprocess
import CslibFrontier.Computability.PolyTime.CSP.ToBoolean
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Boole
import CslibFrontier.Logics.Propositional.CSP.Vars
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Set.Finite.List

/-!
# Finite-domain weighted `#CSP` and proper `q`-colourings by tensor contraction

For any fixed finite domain `Fin q`, compiling a weighted CSP via binary codes (`CSP.expandBits`,
with invalid bit patterns weighted `0` inside each constraint table via `CSP.weightBoolean`) reduces
weighted `#CSP` over `Fin q` directly to Boolean weighted `#CSP`
(`ContractionPartitionFunction.exists_partitionFunctionCounter`) without auxiliary domain-validity
constraints or occurrence blowup. The asymptotic rate is inherited directly from Theorem D.1 of
[OpenAI2026ETH]; no claim of novelty is made over Theorem D.1.

## Main definitions

* `Cslib.Complexity.ContractionFiniteCSP.coloringWeight`: the vertex/edge weighting for proper
  `q`-colourings.
* `Cslib.Complexity.ContractionFiniteCSP.coloringInstance`: the proper-colouring CSP instance of a
  graph `G : Graph` (`encGraph`), with one unary constraint per distinct declared vertex and one
  binary disequality constraint per normalised edge.

## Main results

* `Cslib.Complexity.ContractionFiniteCSP.computableInPolyTime_expandBits`,
  `Cslib.Complexity.ContractionFiniteCSP.computableInPolyTime_weightBoolean`: compiling instances
  and evaluating lifted weights at bounded bit widths are polynomial-time.
* `Cslib.Complexity.ContractionFiniteCSP.exists_finitePartitionFunctionCounter`: for fixed `q`,
  arity `k`, and weight bound `W`, one machine computes `F.partitionFunction wt` in polynomial space
  and time `2 ^ (A * (N + 1) / √⌊log₂ (n + 2)⌋) * poly(|F|)` for `N` variable occurrences and `n`
  variables.
* `Cslib.Complexity.ContractionFiniteCSP.exists_finitePartitionFunctionCounter_boundedDegree`,
  `Cslib.Complexity.ContractionFiniteCSP.exists_finitePartitionFunctionCounter_of_finite`: one
  machine fixed before the occurrence bound `Δ` runs in polynomial space and time
  `2 ^ (A(Δ) * (n + 1) / √⌊log₂ (n + 2)⌋) * poly(|F|)` on instances where every variable occurs at
  most `Δ` times, and automatically over any finite relation alphabet.
* `Cslib.Complexity.ContractionFiniteCSP.partitionFunction_coloringInstance`,
  `Cslib.Complexity.ContractionFiniteCSP.exists_properColoringCounter`: for any fixed `q : ℕ`, one
  machine reads a graph `G : Graph` (`encGraph`) and computes
  `Nat.card (G.induced.Coloring (Fin q))` unconditionally in polynomial space, and for every
  maximum degree bound `Δ` in time `2 ^ (A(Δ) * (n + 1) / √⌊log₂ (n + 2)⌋) * poly(|G|)` on graphs
  of maximum degree at most `Δ`, where `n = G.vertices.toFinset.card`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Theorem D.1 (p. 53),
  Appendix D.2 (p. 54), and Appendix C.2, Corollary C.2.
-/

public section

namespace Cslib.Complexity.ContractionFiniteCSP

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

variable {Rel : Type}

/-! ### Polynomial-time compilation and lifted weights -/

/-- Expanding each variable of a CSP into its `CSP.bitWidth q` bit variables is computable in
polynomial time on `encCSP encRel encNat`. -/
@[fun_prop]
theorem computableInPolyTime_expandBits (encRel : Rel ↪ List Bool) (q : ℕ) :
    ComputableInPolyTime (CSP.expandBits (Rel := Rel) q)
      (encCSP encRel encNat) (encCSP encRel encNat) := by
  polytime [CSP.expandBits]

/-- Pattern-wise polynomial-time computability of the lifted Boolean weighting
`CSP.weightBoolean q wt`: whenever `fun r => wt r w` is polynomial-time for each `Fin q`-tuple of
length at most `k`, `fun r => CSP.weightBoolean q wt r bs` is polynomial-time for each bit word `bs`
of length at most `k * CSP.bitWidth q`. -/
theorem computableInPolyTime_weightBoolean {R : Type} [Zero R]
    (encRel : Rel ↪ List Bool) (encR : R ↪ List Bool) (q k : ℕ)
    (wt : Rel → List (Fin q) → R)
    (hwt : ∀ w : List (Fin q), w.length ≤ k →
      ComputableInPolyTime (fun r : Rel => wt r w) encRel encR)
    (bs : List Bool) (hbs : bs.length ≤ k * CSP.bitWidth q) :
    ComputableInPolyTime (fun r : Rel => CSP.weightBoolean q wt r bs) encRel encR := by
  unfold CSP.weightBoolean
  dsimp only
  split_ifs with hq hok
  · apply hwt
    rw [List.length_map, CSP.decodeChunks_length]
    exact (Nat.div_le_div_right hbs).trans_eq (Nat.mul_div_cancel k (CSP.one_le_bitWidth q))
  · exact ComputableInPolyTime.const 0
  · exact ComputableInPolyTime.const 0

/-! ### Finite-domain weighted `#CSP` counters -/

/-- Weighted `#CSP` over `Fin q` by tensor contraction. For each fixed domain size `q`, arity bound
`k`, and weight bound `W`, one machine computes `F.partitionFunction wt` on every instance `F` whose
constraints have between `1` and `k` variables, in time
`2 ^ (A * (N + 1) / √⌊log₂ (n + 2)⌋) * poly(|F|)` and polynomial space, where `N = F.vars.length` is
the number of variable occurrences and `n = F.numVars` is the number of variables. -/
theorem exists_finitePartitionFunctionCounter (encRel : Rel ↪ List Bool)
    (q : ℕ) [Inhabited (Fin q)] (k W : ℕ) (wt : Rel → List (Fin q) → ℕ)
    (hwt : ∀ w : List (Fin q), w.length ≤ k →
      ComputableInPolyTime (fun R : Rel => wt R w) encRel encNat)
    (hW : ∀ R w, w.length ≤ k → wt R w ≤ W) :
    ∃ (count : CSP Rel ℕ → ℕ) (A e b : ℕ),
      (∀ F : CSP Rel ℕ, (∀ c ∈ F, 1 ≤ c.scope.length ∧ c.scope.length ≤ k) →
        count F = F.partitionFunction wt) ∧
      ComputableInOWithOutput count (encCSP encRel encNat) encNat
        (fun F => 2 ^ (A * (F.vars.length + 1) / Nat.sqrt (Nat.log 2 (F.numVars + 2))) *
          ((encCSP encRel encNat F).length + 1) ^ e)
        (fun F => ((encCSP encRel encNat F).length + 1) ^ b) := by
  let w := CSP.bitWidth q
  have hw : 1 ≤ w := CSP.one_le_bitWidth q
  obtain ⟨count₀, A₀, e₀, b₀, hcount₀, hc₀⟩ :=
    ContractionPartitionFunction.exists_partitionFunctionCounter encRel (k * w) W
      (CSP.weightBoolean q wt) (computableInPolyTime_weightBoolean encRel encNat q k wt hwt)
      (CSP.weightBoolean_le hW)
  obtain ⟨e, b, hc⟩ := hc₀.comp_polyTime (computableInPolyTime_expandBits encRel q)
    (E := fun F => A₀ * w * (F.vars.length + 1) / Nat.sqrt (Nat.log 2 (F.numVars + 2)))
    (fun F => by
      refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos ?_)
      rw [CSP.length_vars_expandBits, CSP.numVars_expandBits]
      have hden_pos : 0 < Nat.sqrt (Nat.log 2 (F.numVars + 2)) :=
        Nat.sqrt_pos.mpr (Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ F.numVars + 2))
      have hden_le : Nat.sqrt (Nat.log 2 (F.numVars + 2)) ≤
          Nat.sqrt (Nat.log 2 (F.numVars * w + 2)) :=
        Nat.sqrt_le_sqrt (Nat.log_mono_right (by nlinarith))
      have hnum_le : A₀ * (F.vars.length * w + 1) ≤ A₀ * w * (F.vars.length + 1) := by
        nlinarith
      exact (Nat.div_le_div_left hden_le hden_pos).trans (Nat.div_le_div_right hnum_le))
    (fun _ => le_rfl)
  refine ⟨fun F => count₀ (F.expandBits q), A₀ * w, e, b, fun F hk => ?_, hc⟩
  dsimp only
  rw [hcount₀ _ (CSP.length_mem_expandBits hk), CSP.partitionFunction_expandBits]

/-- Weighted `#CSP` over `Fin q` on bounded-degree instances: one machine fixed before `Δ` computes
`F.partitionFunction wt` on all instances of constraint arity `1..k` in polynomial space, and runs
in time `2 ^ (A(Δ) * (n + 1) / √⌊log₂ (n + 2)⌋) * poly(|F|)` whenever every variable occurs at most
`Δ` times. -/
theorem exists_finitePartitionFunctionCounter_boundedDegree (encRel : Rel ↪ List Bool)
    (q : ℕ) [Inhabited (Fin q)] (k W : ℕ) (wt : Rel → List (Fin q) → ℕ)
    (hwt : ∀ w : List (Fin q), w.length ≤ k →
      ComputableInPolyTime (fun R : Rel => wt R w) encRel encNat)
    (hW : ∀ R w, w.length ≤ k → wt R w ≤ W) :
    ∃ (count : CSP Rel ℕ → ℕ) (T S : CSP Rel ℕ → ℕ) (e b : ℕ),
      (∀ F : CSP Rel ℕ, (∀ c ∈ F, 1 ≤ c.scope.length ∧ c.scope.length ≤ k) →
        count F = F.partitionFunction wt) ∧
      ComputableInOWithOutput count (encCSP encRel encNat) encNat T S ∧
      (∀ F, S F = ((encCSP encRel encNat F).length + 1) ^ b) ∧
      ∀ Δ : ℕ, ∃ A : ℕ, ∀ F : CSP Rel ℕ, (∀ v, F.vars.count v ≤ Δ) →
        T F ≤ 2 ^ (A * (F.numVars + 1) / Nat.sqrt (Nat.log 2 (F.numVars + 2))) *
          ((encCSP encRel encNat F).length + 1) ^ e := by
  obtain ⟨count, A, e, b, hcount, hc⟩ :=
    exists_finitePartitionFunctionCounter encRel q k W wt hwt hW
  refine ⟨count, _, _, e, b, hcount, hc, fun _ => rfl, fun Δ => ⟨A * (Δ + 1), fun F hF => ?_⟩⟩
  refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.div_le_div_right ?_))
  have h := CSP.length_vars_le_mul_numVars hF
  calc A * (F.vars.length + 1)
      ≤ A * ((Δ + 1) * (F.numVars + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = A * (Δ + 1) * (F.numVars + 1) := by ring

/-- Weighted `#CSP` over `Fin q` and a finite relation alphabet: weights at patterns of length at
most `k` are automatically bounded and polynomial-time in the relation symbol. -/
theorem exists_finitePartitionFunctionCounter_of_finite [Finite Rel] (encRel : Rel ↪ List Bool)
    (q : ℕ) [Inhabited (Fin q)] (k : ℕ) (wt : Rel → List (Fin q) → ℕ) :
    ∃ (count : CSP Rel ℕ → ℕ) (T S : CSP Rel ℕ → ℕ) (e b : ℕ),
      (∀ F : CSP Rel ℕ, (∀ c ∈ F, 1 ≤ c.scope.length ∧ c.scope.length ≤ k) →
        count F = F.partitionFunction wt) ∧
      ComputableInOWithOutput count (encCSP encRel encNat) encNat T S ∧
      (∀ F, S F = ((encCSP encRel encNat F).length + 1) ^ b) ∧
      ∀ Δ : ℕ, ∃ A : ℕ, ∀ F : CSP Rel ℕ, (∀ v, F.vars.count v ≤ Δ) →
        T F ≤ 2 ^ (A * (F.numVars + 1) / Nat.sqrt (Nat.log 2 (F.numVars + 2))) *
          ((encCSP encRel encNat F).length + 1) ^ e := by
  have hfin : ((fun p : Rel × List (Fin q) => wt p.1 p.2) ''
      (Set.univ ×ˢ {w : List (Fin q) | w.length ≤ k})).Finite :=
    (Set.finite_univ.prod (List.finite_length_le (Fin q) k)).image _
  obtain ⟨W, hW⟩ := hfin.bddAbove
  exact exists_finitePartitionFunctionCounter_boundedDegree encRel q k W wt
    (fun _ _ => of_finite _) fun R w hw => hW ⟨(R, w), ⟨Set.mem_univ _, hw⟩, rfl⟩

/-! ### Proper `q`-colourings of bounded-degree graphs -/

/-- The weighting for proper `q`-colourings: unary vertex constraints (`false`) always weigh `1`,
and binary edge constraints (`true`) weigh `1` when the two endpoints receive distinct colours and
`0` otherwise. -/
@[expose] def coloringWeight (q : ℕ) : Bool → List (Fin q) → ℕ
  | false, _ => 1
  | true, [c₁, c₂] => if c₁ ≠ c₂ then 1 else 0
  | true, _ => 0

/-- The proper-colouring CSP instance of a graph `G`: one unary constraint per distinct declared
vertex (so isolated vertices remain in the variable set) and one binary disequality constraint per
normalised edge of `G.edgeList`. -/
@[expose] def coloringInstance (G : Graph) : CSP Bool ℕ :=
  (G.distinctVertices.map fun v => ⟨false, [v]⟩) ++
  (G.edgeList.map fun e => ⟨true, [e.1, e.2]⟩)

/-- Every constraint of `coloringInstance G` has scope length `1` or `2`. -/
theorem length_mem_coloringInstance {G : Graph} {c : Constraint Bool ℕ}
    (hc : c ∈ coloringInstance G) : 1 ≤ c.scope.length ∧ c.scope.length ≤ 2 := by
  simp only [coloringInstance, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> simp

/-- The occurring variables of `coloringInstance G` are exactly the declared vertices of `G`. -/
theorem mem_vars_coloringInstance {G : Graph} {v : ℕ} :
    v ∈ (coloringInstance G).vars ↔ v ∈ G.vertices := by
  simp only [coloringInstance, CSP.vars, List.flatMap_append, List.flatMap_map, List.mem_append,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Graph.mem_distinctVertices]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨e, he, rfl | rfl⟩)
    · exact hu
    · exact (Graph.of_mem_edgeList he).2.2.1
    · exact (Graph.of_mem_edgeList he).2.2.2
  · intro hv
    exact Or.inl ⟨v, hv, rfl⟩

/-- The number of occurring variables of `coloringInstance G` is the number of distinct declared
vertices of `G`. -/
theorem numVars_coloringInstance (G : Graph) :
    (coloringInstance G).numVars = G.vertices.toFinset.card := by
  rw [CSP.numVars]
  congr 1
  ext v
  simp only [List.mem_toFinset, mem_vars_coloringInstance]

/-- On a graph of maximum degree at most `Δ`, every variable occurs at most `Δ + 1` times in
`coloringInstance G`. -/
theorem count_vars_coloringInstance_le {G : Graph} {Δ : ℕ}
    (hdeg : ∀ v, Nat.card (G.induced.neighborSet v) ≤ Δ) (v : ℕ) :
    (coloringInstance G).vars.count v ≤ Δ + 1 := by
  have hv_vars : (coloringInstance G).vars =
      G.distinctVertices ++ G.edgeList.flatMap fun e => [e.1, e.2] := by
    simp [coloringInstance, CSP.vars, List.flatMap_append, List.flatMap_map]
  rw [hv_vars, List.count_append]
  have h1 : G.distinctVertices.count v ≤ 1 :=
    List.nodup_iff_count_le_one.mp G.nodup_distinctVertices v
  have h2 : (G.edgeList.flatMap fun e => [e.1, e.2]).count v ≤ Δ := by
    have hcount_eq : (G.edgeList.flatMap fun e => [e.1, e.2]).count v =
        (G.edgeList.filter fun e => Graph.incident e v).length := by
      rw [List.count_flatMap, List.length_filter_eq_sum]
      refine congrArg List.sum (List.map_congr_left fun e he => ?_)
      have hne := (Graph.of_mem_edgeList he).2.1
      simp only [Function.comp_apply, Graph.incident, Bool.or_eq_true, decide_eq_true_eq,
        List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
    exact hcount_eq ▸ Graph.length_filter_incident_le hdeg v
  omega

/-- The partition function of `coloringInstance G` with `coloringWeight q` is the number of proper
`q`-colourings of `G.induced`. -/
theorem partitionFunction_coloringInstance {q : ℕ} [Inhabited (Fin q)] (G : Graph) :
    (coloringInstance G).partitionFunction (coloringWeight q) =
      Nat.card (G.induced.Coloring (Fin q)) := by
  classical
  let X := (coloringInstance G).vars.toFinset
  have hwt (σ : X → Fin q) :
      (coloringInstance G).weight (coloringWeight q)
        (fun v => if h : v ∈ X then σ ⟨v, h⟩ else default) =
        if ∀ e (he : e ∈ G.edgeList),
          σ ⟨e.1, List.mem_toFinset.mpr (mem_vars_coloringInstance.mpr
            (Graph.of_mem_edgeList he).2.2.1)⟩ ≠
          σ ⟨e.2, List.mem_toFinset.mpr (mem_vars_coloringInstance.mpr
            (Graph.of_mem_edgeList he).2.2.2)⟩ then 1 else 0 := by
    set σext := fun v => if h : v ∈ X then σ ⟨v, h⟩ else default
    simp only [CSP.weight, coloringInstance, List.map_append, List.prod_append, List.map_map,
      Function.comp_def, List.map_cons, List.map_nil]
    have hv1 : (G.distinctVertices.map fun v => coloringWeight q false [σext v]).prod = 1 :=
      List.prod_eq_one fun x hx => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
        rfl
    rw [hv1, one_mul]
    have hprod : (G.edgeList.map fun e => coloringWeight q true [σext e.1, σext e.2]).prod =
        if ∀ e ∈ G.edgeList, σext e.1 ≠ σext e.2 then 1 else 0 :=
      List.prod_map_boole G.edgeList (fun e => σext e.1 ≠ σext e.2)
    rw [hprod]
    refine if_congr (forall₂_congr fun e he => ?_) rfl rfl
    have h1 : e.1 ∈ X :=
      List.mem_toFinset.mpr (mem_vars_coloringInstance.mpr (Graph.of_mem_edgeList he).2.2.1)
    have h2 : e.2 ∈ X :=
      List.mem_toFinset.mpr (mem_vars_coloringInstance.mpr (Graph.of_mem_edgeList he).2.2.2)
    simp only [σext, h1, h2, dite_true]
  rw [CSP.partitionFunction, Finset.sum_congr rfl fun σ _ => hwt σ, ← Finset.card_filter,
    ← Nat.card_eq_finsetCard]
  symm
  refine Nat.card_congr
    { toFun := fun C =>
        ⟨fun x => C ⟨x.val, mem_vars_coloringInstance.mp (List.mem_toFinset.mp x.property)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => by
            obtain ⟨hG, hne, h1, h2⟩ := Graph.of_mem_edgeList he
            exact C.valid ((Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr
              ⟨hne, Or.inl hG⟩)⟩⟩
      invFun := fun s => SimpleGraph.Coloring.mk
        (fun v => s.val ⟨v.val, List.mem_toFinset.mpr (mem_vars_coloringInstance.mpr v.property)⟩)
        fun {u w} hadj => by
          have hprop := (Finset.mem_filter.mp s.property).2
          rcases Graph.exists_mem_edgeList hadj with he | he
          · exact hprop (u.val, w.val) he
          · exact (hprop (w.val, u.val) he).symm
      left_inv := fun C => by
        ext v
        rfl
      right_inv := fun s => by
        ext x
        rfl }

/-- Building the proper-colouring CSP instance of a graph is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_coloringInstance :
    ComputableInPolyTime coloringInstance encGraph (encCSP encBool encNat) := by
  have hE := Graph.computableInPolyTime_edgeList
  unfold coloringInstance
  fun_prop

/-- Exact counting of proper `q`-colourings on bounded-degree graphs in time
`2 ^ O(n / √log n)`. For each fixed `q : ℕ`, one machine reads a graph `G : Graph` (encoded by
`encGraph`) and unconditionally outputs `Nat.card (G.induced.Coloring (Fin q))` in polynomial space;
for each maximum degree bound `Δ`, its time on graphs whose vertices in `G.induced` have at most `Δ`
neighbours is `2 ^ (A * (n + 1) / √⌊log₂ (n + 2)⌋) * poly(|encGraph G|)` where
`n = G.vertices.toFinset.card`. The machine, its time and space bounds, and `e` and `b` are fixed
before `Δ`; only `A` depends on `Δ`. -/
theorem exists_properColoringCounter (q : ℕ) :
    ∃ (count : Graph → ℕ) (T S : Graph → ℕ) (e b : ℕ),
      (∀ G : Graph, count G = Nat.card (G.induced.Coloring (Fin q))) ∧
      ComputableInOWithOutput count encGraph encNat T S ∧
      (∀ G, S G = ((encGraph G).length + 1) ^ b) ∧
      ∀ Δ : ℕ, ∃ A : ℕ, ∀ G : Graph, (∀ v, Nat.card (G.induced.neighborSet v) ≤ Δ) →
        T G ≤ 2 ^ (A * (G.vertices.toFinset.card + 1) /
            Nat.sqrt (Nat.log 2 (G.vertices.toFinset.card + 2))) *
          ((encGraph G).length + 1) ^ e := by
  rcases q with _ | q'
  · have hpoly : ComputableInPolyTime (fun G : Graph => if G.vertices.isEmpty then 1 else 0)
        encGraph encNat := by
      polytime
    obtain ⟨d, _, hdeg⟩ := hpoly.exists_degree
    refine ⟨fun G => if G.vertices.isEmpty then 1 else 0,
      fun G => ((encGraph G).length + 1) ^ d, fun G => ((encGraph G).length + 1) ^ d,
      d, d, fun G => ?_, hdeg.inO, fun _ => rfl, fun _ => ⟨0, fun G _ => by simp⟩⟩
    dsimp only
    by_cases hV : G.vertices = []
    · simp only [hV, List.isEmpty_nil, ite_true]
      have : Unique (G.induced.Coloring (Fin 0)) :=
        ⟨⟨SimpleGraph.Coloring.mk (fun v => absurd v.property (by simp [hV]))
          fun {u} => absurd u.property (by simp [hV])⟩,
          fun C => by
            ext v
            exact absurd v.property (by simp [hV])⟩
      symm
      exact Nat.card_unique
    · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil G.vertices hV
      have hempty : G.vertices.isEmpty = false := List.isEmpty_eq_false_iff.mpr hV
      simp only [hempty, Bool.false_eq_true, ite_false]
      have : IsEmpty (G.induced.Coloring (Fin 0)) := ⟨fun C => (C ⟨v, hv⟩).elim0⟩
      symm
      exact Nat.card_eq_zero.mpr (Or.inl this)
  · obtain ⟨count₀, A₀, e₀, b₀, hcount₀, hc₀⟩ :=
      exists_finitePartitionFunctionCounter encBool (q' + 1) 2 1 (coloringWeight (q' + 1))
        (fun _ _ => of_finite _) fun R w _ => by
          cases R with
          | false => simp [coloringWeight]
          | true =>
            rcases w with _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩ <;> simp [coloringWeight]
            split_ifs <;> omega
    obtain ⟨e, b, hc⟩ := hc₀.comp_polyTime computableInPolyTime_coloringInstance
      (E := fun G => A₀ * ((coloringInstance G).vars.length + 1) /
        Nat.sqrt (Nat.log 2 ((coloringInstance G).numVars + 2)))
      (fun _ => le_rfl) (fun _ => le_rfl)
    refine ⟨fun G => count₀ (coloringInstance G), _, _, e, b, fun G => ?_, hc, fun _ => rfl,
      fun Δ => ⟨A₀ * (Δ + 2), fun G hdeg => ?_⟩⟩
    · dsimp only
      rw [hcount₀ _ fun _ hc => length_mem_coloringInstance hc,
        partitionFunction_coloringInstance]
    · rw [numVars_coloringInstance]
      refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.div_le_div_right ?_))
      have h := CSP.length_vars_le_mul_numVars (count_vars_coloringInstance_le hdeg)
      rw [numVars_coloringInstance] at h
      calc A₀ * ((coloringInstance G).vars.length + 1)
          ≤ A₀ * ((Δ + 2) * (G.vertices.toFinset.card + 1)) :=
            Nat.mul_le_mul_left _ (by nlinarith)
        _ = A₀ * (Δ + 2) * (G.vertices.toFinset.card + 1) := by ring

end Cslib.Complexity.ContractionFiniteCSP
