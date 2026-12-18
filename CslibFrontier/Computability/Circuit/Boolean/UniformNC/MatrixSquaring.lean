/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Writer
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
import CslibFrontier.Computability.Circuit.Boolean.DepthTime
import CslibFrontier.Computability.Circuit.Boolean.RevHeap
import CslibFrontier.Computability.Circuit.Encoding.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Relation.RelatesWithinSteps
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Uniform Boolean matrix-squaring circuits for directed reachability

Given `n` input wires, `V ≥ 1` vertices, and an edge-gate specification `baseGate u v` of depth at
most `1` reading only input wires `< n`, this module builds a fan-in-2 De Morgan circuit
`Cslib.Circuits.Boolean.MatrixSquaring.reachCircuit` computing directed reflexive-transitive
reachability from vertex `s` to vertex `t` via `r = Nat.size V` rounds of repeated Boolean matrix
squaring [Borodin][Borodin1977], [Arora and Barak][AroraBarak09], [Vollmer][Vollmer1999].

Each entry `(u, v)` of round `t + 1` computes `⋁_{k < V} (M_t[u, k] ∧ M_t[k, v])` using a
bottom-up reverse-heap complete binary `OR`-tree on `P = 2 ^ r` leaves (`2 * P - 1` gates in total:
indices `0 ≤ j < P` are leaves, and internal node `P + m` for `0 ≤ m < P - 1` reads children
`2 * m` and `2 * m + 1`, with root at `2 * P - 2`). This gives:

* exact gate count `numGates V = V * V + r * (V * V * (2 * P - 1))` (`size_reachCircuit`);
* depth at most `1 + r * (1 + r) = O((log₂ V + 1)²)` (`depth_reachCircuit_le`);
* exact reachability semantics `Relation.ReflTransGen` (`eval_reachCircuit_eq_true_iff`);
* linear-workspace gate generation (`gateCode_inSpace`) whenever `baseGate` is computable in the
  same space budget; and
* a reusable `WriterSpec`-based logspace emitter `computableInLogSpace_encCircuit` turning any
  polynomially sized linear-workspace gate specification into a `ComputableInLogSpace` circuit
  family `encUnary → encCircuit 1`.

Unlike `CslibFrontier.Computability.Circuit.Boolean.RepeatedSquaring` (whose `squareCircuit`
composes `Unbounded.signature` combinators via `Circuit.pi` and `Circuit.iterate` without diagonal
self-loops or logspace serialization), `reachCircuit` provides a closed-form fan-in-2 De Morgan
`gateCode` with diagonal self-loops and a linear-workspace `WriterSpec` emitter for `L`-uniformity.

## Main definitions

* `Cslib.Circuits.Boolean.MatrixSquaring.roundCount`, `leafCount`, `treeSize`, `roundSize`,
  `numGates`: circuit layout sizes for `V` vertices.
* `Cslib.Circuits.Boolean.MatrixSquaring.matWire`: output wire for entry `(u, v)` after `t`
  squaring rounds.
* `Cslib.Circuits.Boolean.MatrixSquaring.gateCode`: closed-form De Morgan gate at index `i`.
* `Cslib.Circuits.Boolean.MatrixSquaring.baseGateEval`: evaluation of a depth-1 input-reading gate.
* `Cslib.Circuits.Boolean.MatrixSquaring.inputQueryGate`: depth-1 De Morgan gate reading at most
  one input wire `q`.
* `Cslib.Circuits.Boolean.MatrixSquaring.reachCircuit`: the decoded `Circuit signature n 1`.

## Main results

* `Cslib.Circuits.Boolean.MatrixSquaring.code_reachCircuit`, `size_reachCircuit`: exact code and
  gate count of `reachCircuit`.
* `Cslib.Circuits.Boolean.MatrixSquaring.depth_reachCircuit_le`:
  `(reachCircuit ...).depth ≤ 1 + roundCount V * (1 + roundCount V)`.
* `Cslib.Circuits.Boolean.MatrixSquaring.eval_reachCircuit_eq_true_iff`: `reachCircuit` outputs
  `true` iff `t` is reachable from `s` in the directed graph induced by `baseGate` on `x`.
* `Cslib.Circuits.Boolean.MatrixSquaring.roundCount_inSpace`,
  `Cslib.Circuits.Boolean.MatrixSquaring.leafCount_inSpace`,
  `Cslib.Circuits.Boolean.MatrixSquaring.numGates_inSpace`,
  `Cslib.Circuits.Boolean.MatrixSquaring.matWire_inSpace`,
  `Cslib.Circuits.Boolean.MatrixSquaring.gateCode_inSpace`: linear-workspace certificates.
* `Cslib.Circuits.Boolean.MatrixSquaring.inputQueryGate_wf`,
  `Cslib.Circuits.Boolean.MatrixSquaring.baseGateEval_inputQueryGate`,
  `Cslib.Circuits.Boolean.MatrixSquaring.inputQueryGate_inSpace`: well-formedness, semantics, and
  linear-workspace computability of single-input query gates.
* `Cslib.Circuits.Boolean.MatrixSquaring.encStepIn_pair_inSpace`,
  `Cslib.Circuits.Boolean.MatrixSquaring.computableInLogSpace_encCircuit_of_chunks`,
  `Cslib.Circuits.Boolean.MatrixSquaring.computableInLogSpace_encCircuit`: reusable logspace
  `Circuit.encCircuit` emitters via `Cslib.Complexity.CircuitValue.WriterSpec`.

## References

* [A. Borodin, *On Relating Time and Space to Size and Depth*][Borodin1977]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
-/

public section

namespace Cslib.Circuits.Boolean.MatrixSquaring

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity.CircuitValue
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-! ### Layout geometry -/

/-- Number of squaring rounds `r = Nat.size V`, satisfying `V < 2 ^ r` and `1 ≤ r` when `1 ≤ V`. -/
@[expose] def roundCount (V : ℕ) : ℕ := Nat.size V

/-- Number of padded leaves `P = 2 ^ roundCount V` per binary `OR`-tree (`V < P ≤ 2 * V`). -/
@[expose] def leafCount (V : ℕ) : ℕ := 2 ^ roundCount V

/-- Number of gates `2 * P - 1` in one bottom-up reverse-heap `OR`-tree. -/
@[expose] def treeSize (V : ℕ) : ℕ := 2 * leafCount V - 1

/-- Number of gates in one full matrix-squaring round across all `V * V` vertex pairs. -/
@[expose] def roundSize (V : ℕ) : ℕ := V * V * treeSize V

/-- Total number of gates in the `V`-vertex repeated-squaring circuit. -/
@[expose] def numGates (V : ℕ) : ℕ := V * V + roundCount V * roundSize V

/-- Zero-based gate index of base matrix entry `(u, v)`. -/
private def baseGateIdx (V u v : ℕ) : ℕ := u * V + v

/-- Zero-based gate index of node `j` inside the `OR`-tree for round `t` and pair `(u, v)`. -/
private def treeGateIdx (V t u v j : ℕ) : ℕ :=
  V * V + t * roundSize V + (u * V + v) * treeSize V + j

/-- Zero-based gate index storing entry `(u, v)` after `t` squaring rounds
(`0 ≤ t ≤ roundCount V`). -/
private def matGateIdx (V t u v : ℕ) : ℕ :=
  if t = 0 then baseGateIdx V u v else treeGateIdx V (t - 1) u v (treeSize V - 1)

/-- Wire number storing entry `(u, v)` after `t` squaring rounds on an `n`-input circuit. -/
def matWire (n V t u v : ℕ) : ℕ := n + matGateIdx V t u v

private theorem lt_leafCount (V : ℕ) : V < leafCount V :=
  Nat.lt_size_self V

/-- For `1 ≤ V`, the padded leaf count satisfies `leafCount V ≤ 2 * V`. -/
theorem leafCount_le_two_mul {V : ℕ} (hV : 1 ≤ V) : leafCount V ≤ 2 * V := by
  have hr : 1 ≤ roundCount V := Nat.size_pos.mpr hV
  have hpred : 2 ^ (roundCount V - 1) ≤ V := by
    by_contra hlt
    push Not at hlt
    have hle : Nat.size V ≤ roundCount V - 1 := Nat.size_le.mpr hlt
    dsimp only [roundCount] at hle hr
    omega
  calc leafCount V = 2 ^ (roundCount V - 1 + 1) := by
        rw [leafCount, Nat.sub_add_cancel hr]
    _ = 2 * 2 ^ (roundCount V - 1) := pow_succ' _ _
    _ ≤ 2 * V := Nat.mul_le_mul_left 2 hpred

private theorem two_le_leafCount {V : ℕ} (hV : 1 ≤ V) : 2 ≤ leafCount V := by
  have := lt_leafCount V
  omega

private theorem treeSize_pos {V : ℕ} (hV : 1 ≤ V) : 1 ≤ treeSize V := by
  have := two_le_leafCount hV
  dsimp only [treeSize]
  omega

private theorem roundSize_pos {V : ℕ} (hV : 1 ≤ V) : 1 ≤ roundSize V :=
  Nat.mul_pos (Nat.mul_pos hV hV) (treeSize_pos hV)

private theorem baseGateIdx_lt {V u v : ℕ} (hu : u < V) (hv : v < V) :
    baseGateIdx V u v < V * V := by
  dsimp only [baseGateIdx]
  nlinarith

private theorem treeGateIdx_lt_next {V t u v j : ℕ} (hu : u < V) (hv : v < V)
    (hj : j < treeSize V) :
    treeGateIdx V t u v j < V * V + (t + 1) * roundSize V := by
  have hpair : u * V + v + 1 ≤ V * V := by nlinarith
  have hmul : (u * V + v) * treeSize V + treeSize V ≤ roundSize V := by
    dsimp only [roundSize]
    have := Nat.mul_le_mul_right (treeSize V) hpair
    nlinarith
  have hstep : (t + 1) * roundSize V = t * roundSize V + roundSize V := by
    rw [Nat.add_mul, Nat.one_mul]
  dsimp only [treeGateIdx]
  omega

private theorem matGateIdx_lt_round {V t u v : ℕ} (hV : 1 ≤ V) (hu : u < V) (hv : v < V) :
    matGateIdx V t u v < V * V + t * roundSize V := by
  cases t with
  | zero =>
    simp only [matGateIdx, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
    exact baseGateIdx_lt hu hv
  | succ t =>
    simp only [matGateIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have hts : treeSize V - 1 < treeSize V := by
      have := treeSize_pos hV
      omega
    exact treeGateIdx_lt_next hu hv hts

private theorem matGateIdx_lt_numGates {V t u v : ℕ} (hV : 1 ≤ V) (ht : t ≤ roundCount V)
    (hu : u < V) (hv : v < V) :
    matGateIdx V t u v < numGates V :=
  (matGateIdx_lt_round hV hu hv).trans_le
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _)

/-! ### Closed-form gate list and decoded circuit -/

/-- Closed-form De Morgan gate at zero-based index `i` in the `V`-vertex repeated-squaring circuit
on `n` inputs, adding reflexive self-loops `(.const true, [])` on the diagonal `u = v`. -/
def gateCode (n V : ℕ) (baseGate : ℕ → ℕ → Op × List ℕ) (i : ℕ) : Op × List ℕ :=
  if i < V * V then
    if i / V = i % V then (Op.const true, []) else baseGate (i / V) (i % V)
  else
    let i' := i - V * V
    let t := i' / roundSize V
    let rem := i' % roundSize V
    let pairIdx := rem / treeSize V
    let j := rem % treeSize V
    let u := pairIdx / V
    let v := pairIdx % V
    if j < leafCount V then
      if j < V then
        (Op.and, [matWire n V t u j, matWire n V t j v])
      else
        (Op.const false, [])
    else
      let m := j - leafCount V
      let base := n + V * V + t * roundSize V + pairIdx * treeSize V
      (Op.or, [base + 2 * m, base + 2 * m + 1])

/-- The full list of gates of the repeated-squaring circuit. -/
@[expose] def gates (n V : ℕ) (baseGate : ℕ → ℕ → Op × List ℕ) : List (Op × List ℕ) :=
  (List.range (numGates V)).map (gateCode n V baseGate)

@[simp] theorem length_gates (n V : ℕ) (baseGate : ℕ → ℕ → Op × List ℕ) :
    (gates n V baseGate).length = numGates V := by
  simp only [gates, List.length_map, List.length_range]

private theorem gateCode_baseGateIdx {n V u v : ℕ} (baseGate : ℕ → ℕ → Op × List ℕ)
    (hu : u < V) (hv : v < V) :
    gateCode n V baseGate (baseGateIdx V u v) =
      if u = v then (Op.const true, []) else baseGate u v := by
  have hlt : baseGateIdx V u v < V * V := baseGateIdx_lt hu hv
  have hdiv : baseGateIdx V u v / V = u := Nat.mul_add_div_of_lt u hv
  have hmod : baseGateIdx V u v % V = v := Nat.mul_add_mod_of_lt hv
  simp only [gateCode, hlt, ↓reduceIte, hdiv, hmod]

private theorem gateCode_treeGateIdx {n V t u v j : ℕ} (baseGate : ℕ → ℕ → Op × List ℕ)
    (hu : u < V) (hv : v < V) (hj : j < treeSize V) :
    gateCode n V baseGate (treeGateIdx V t u v j) =
      if j < leafCount V then
        if j < V then
          (Op.and, [matWire n V t u j, matWire n V t j v])
        else
          (Op.const false, [])
      else
        let m := j - leafCount V
        let base := n + V * V + t * roundSize V + (u * V + v) * treeSize V
        (Op.or, [base + 2 * m, base + 2 * m + 1]) := by
  have hnotlt : ¬ treeGateIdx V t u v j < V * V := by
    dsimp only [treeGateIdx]
    omega
  have hsub : treeGateIdx V t u v j - V * V =
      t * roundSize V + ((u * V + v) * treeSize V + j) := by
    dsimp only [treeGateIdx]
    omega
  have hrem_lt : (u * V + v) * treeSize V + j < roundSize V := by
    have hpair : u * V + v + 1 ≤ V * V := by nlinarith
    have hmul : (u * V + v) * treeSize V + treeSize V ≤ roundSize V := by
      dsimp only [roundSize]
      have := Nat.mul_le_mul_right (treeSize V) hpair
      nlinarith
    omega
  have ht_eq : (treeGateIdx V t u v j - V * V) / roundSize V = t := by
    rw [hsub, Nat.mul_add_div_of_lt t hrem_lt]
  have hrem_eq : (treeGateIdx V t u v j - V * V) % roundSize V =
      (u * V + v) * treeSize V + j := by
    rw [hsub, Nat.mul_add_mod_of_lt hrem_lt]
  have hpair_eq : ((u * V + v) * treeSize V + j) / treeSize V = u * V + v :=
    Nat.mul_add_div_of_lt (u * V + v) hj
  have hj_eq : ((u * V + v) * treeSize V + j) % treeSize V = j :=
    Nat.mul_add_mod_of_lt hj
  have hu_eq : (u * V + v) / V = u := Nat.mul_add_div_of_lt u hv
  have hv_eq : (u * V + v) % V = v := Nat.mul_add_mod_of_lt hv
  dsimp only [gateCode]
  rw [ite_eq_right hnotlt, ht_eq, hrem_eq, hpair_eq, hj_eq, hu_eq, hv_eq]

/-- Well-formedness hypothesis for a depth-1 input-reading base edge-gate generator on `n` inputs
and `V` vertices. -/
@[expose] def BaseGateWf (n V : ℕ) (baseGate : ℕ → ℕ → Op × List ℕ) : Prop :=
  ∀ u < V, ∀ v < V,
    (baseGate u v).2.length = signature.Arity (baseGate u v).1 ∧
      ∀ w ∈ (baseGate u v).2, w < n

private theorem isCodeFrom_treeGate {n V i : ℕ} {baseGate : ℕ → ℕ → Op × List ℕ} (hV : 1 ≤ V)
    (hbase_i : ¬ i < V * V) :
    (gateCode n V baseGate i).2.length = signature.Arity (gateCode n V baseGate i).1 ∧
      ∀ w ∈ (gateCode n V baseGate i).2, w < n + i := by
  set i' := i - V * V
  set t := i' / roundSize V
  set rem := i' % roundSize V
  set pairIdx := rem / treeSize V
  set j := rem % treeSize V
  set u := pairIdx / V
  set v := pairIdx % V
  have hrem_lt : rem < roundSize V := Nat.mod_lt i' (roundSize_pos hV)
  have hpair_lt : pairIdx < V * V :=
    Nat.div_lt_of_lt_mul (by simpa only [roundSize, Nat.mul_comm] using hrem_lt)
  have hj_lt : j < treeSize V := Nat.mod_lt rem (treeSize_pos hV)
  have hu_lt : u < V := Nat.div_lt_of_lt_mul hpair_lt
  have hv_lt : v < V := Nat.mod_lt pairIdx hV
  have hi_decomp : i = V * V + t * roundSize V + pairIdx * treeSize V + j := by
    have h1 : t * roundSize V + rem = i' := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod i' (roundSize V)
    have h2 : pairIdx * treeSize V + j = rem := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod rem (treeSize V)
    omega
  dsimp only [gateCode]
  rw [ite_eq_right hbase_i]
  set g : Op × List ℕ :=
    if j < leafCount V then
      if j < V then (Op.and, [matWire n V t u j, matWire n V t j v])
      else (Op.const false, [])
    else
      let m := j - leafCount V
      let base := n + V * V + t * roundSize V + pairIdx * treeSize V
      (Op.or, [base + 2 * m, base + 2 * m + 1]) with hg
  change g.2.length = signature.Arity g.1 ∧ ∀ w ∈ g.2, w < n + i
  by_cases hjP : j < leafCount V
  · by_cases hjV : j < V
    · rw [hg, ite_eq_left hjP, ite_eq_left hjV]
      refine ⟨rfl, fun w hw => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · have hlt := matGateIdx_lt_round (t := t) hV hu_lt hjV
        dsimp only [matWire]
        omega
      · have hlt := matGateIdx_lt_round (t := t) hV hjV hv_lt
        dsimp only [matWire]
        omega
    · rw [hg, ite_eq_left hjP, ite_eq_right hjV]
      exact ⟨rfl, fun _ h => by cases h⟩
  · rw [hg, ite_eq_right hjP]
    refine ⟨rfl, fun w hw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have hP : 2 * leafCount V - 1 = treeSize V := rfl
    have h2m : 2 * (j - leafCount V) + 1 < j := by omega
    rcases hw with rfl | rfl <;> omega

/-- The repeated-squaring gate list is a valid program code whenever `baseGate` satisfies
`BaseGateWf n V`. -/
theorem isCodeFrom_gates {n V : ℕ} {baseGate : ℕ → ℕ → Op × List ℕ}
    (hbase : BaseGateWf n V baseGate) :
    Program.IsCodeFrom signature n 0 (gates n V baseGate) := by
  refine Program.isCodeFrom_of_getElem fun i hi => ?_
  rw [length_gates] at hi
  have hV : 1 ≤ V := by
    by_contra h0
    have hV0 : V = 0 := by omega
    subst hV0
    simp [numGates, roundSize] at hi
  simp only [gates, List.getElem_map, List.getElem_range, Nat.add_zero]
  by_cases hbase_i : i < V * V
  · have hu : i / V < V := Nat.div_lt_of_lt_mul hbase_i
    have hv : i % V < V := Nat.mod_lt i hV
    dsimp only [gateCode]
    rw [ite_eq_left hbase_i]
    by_cases heq : i / V = i % V
    · simp only [heq, ↓reduceIte]
      exact ⟨rfl, fun _ h => by cases h⟩
    · simp only [heq, ↓reduceIte]
      obtain ⟨hlen, hlt⟩ := hbase (i / V) hu (i % V) hv
      exact ⟨hlen, fun w hw => (hlt w hw).trans_le (Nat.le_add_right n i)⟩
  · exact isCodeFrom_treeGate hV hbase_i

/-- **The repeated Boolean matrix-squaring circuit** on `n` inputs and `V` vertices, outputting
whether `t` is reachable from `s`. -/
def reachCircuit (n V : ℕ) (baseGate : ℕ → ℕ → Op × List ℕ)
    (hbase : BaseGateWf n V baseGate) (s t : ℕ) (hs : s < V) (ht : t < V) :
    Circuit signature n 1 :=
  (Circuit.ofCode n 1 (gates n V baseGate, [matWire n V (roundCount V) s t])).get <| by
    have hV : 1 ≤ V := by omega
    rw [Circuit.isSome_ofCode_iff]
    refine ⟨isCodeFrom_gates hbase, rfl, fun w hw => ?_⟩
    simp only [List.mem_singleton] at hw
    subst hw
    rw [length_gates, matWire]
    exact Nat.add_lt_add_left (matGateIdx_lt_numGates hV le_rfl hs ht) n

/-- Exact serialized code of `reachCircuit`. -/
theorem code_reachCircuit (n V : ℕ) (baseGate : ℕ → ℕ → Op × List ℕ)
    (hbase : BaseGateWf n V baseGate) (s t : ℕ) (hs : s < V) (ht : t < V) :
    (reachCircuit n V baseGate hbase s t hs ht).code =
      (gates n V baseGate, [matWire n V (roundCount V) s t]) :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

/-- Exact gate count of `reachCircuit`. -/
theorem size_reachCircuit (n V : ℕ) (baseGate : ℕ → ℕ → Op × List ℕ)
    (hbase : BaseGateWf n V baseGate) (s t : ℕ) (hs : s < V) (ht : t < V) :
    (reachCircuit n V baseGate hbase s t hs ht).size = numGates V := by
  rw [← Circuit.length_code_fst, code_reachCircuit, length_gates]

/-! ### Depth bound -/

private theorem depthInterpretation_le_one_of_zero {op : Op}
    {values : Fin (signature.Arity op) → ℕ} (hz : ∀ a, values a = 0) :
    depthInterpretation (σ := signature) 1 op values ≤ 1 := by
  simp only [depthInterpretation, Fin.foldl_max_eq_max_sup, Nat.zero_max, Pi.one_apply]
  exact Nat.add_le_add_right (Finset.sup_le fun a _ => (hz a).le) 1

private theorem getElem?_gates {n V : ℕ} {baseGate : ℕ → ℕ → Op × List ℕ} {i : ℕ}
    (hi : i < numGates V) :
    (gates n V baseGate)[i]? = some (gateCode n V baseGate i) := by
  simp only [gates, List.getElem?_map, List.getElem?_range hi, Option.map_some]

private theorem getElem?_gates_base_diag {n V u : ℕ} (baseGate : ℕ → ℕ → Op × List ℕ)
    (hu : u < V) :
    (gates n V baseGate)[baseGateIdx V u u]? = some (Op.const true, []) := by
  rw [getElem?_gates ((baseGateIdx_lt hu hu).trans_le (Nat.le_add_right _ _)),
    gateCode_baseGateIdx baseGate hu hu, ite_eq_left rfl]

private theorem getElem?_gates_base_offDiag {n V u v : ℕ} (baseGate : ℕ → ℕ → Op × List ℕ)
    (hu : u < V) (hv : v < V) (hne : u ≠ v) :
    (gates n V baseGate)[baseGateIdx V u v]? = some (baseGate u v) := by
  rw [getElem?_gates ((baseGateIdx_lt hu hv).trans_le (Nat.le_add_right _ _)),
    gateCode_baseGateIdx baseGate hu hv, ite_eq_right hne]

private theorem getElem?_gates_tree_leaf_lt {n V t u v j : ℕ} (baseGate : ℕ → ℕ → Op × List ℕ)
    (hV : 1 ≤ V) (ht : t < roundCount V) (hu : u < V) (hv : v < V) (hjV : j < V) :
    (gates n V baseGate)[treeGateIdx V t u v j]? =
      some (Op.and, [matWire n V t u j, matWire n V t j v]) := by
  have hjP : j < leafCount V := hjV.trans (lt_leafCount V)
  have hj_ts : j < treeSize V := by
    have := two_le_leafCount hV
    dsimp only [treeSize]
    omega
  rw [getElem?_gates ((treeGateIdx_lt_next hu hv hj_ts).trans_le
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _)),
    gateCode_treeGateIdx baseGate hu hv hj_ts, ite_eq_left hjP, ite_eq_left hjV]

private theorem getElem?_gates_tree_leaf_ge {n V t u v j : ℕ} (baseGate : ℕ → ℕ → Op × List ℕ)
    (hV : 1 ≤ V) (ht : t < roundCount V) (hu : u < V) (hv : v < V)
    (hjP : j < leafCount V) (hjV : ¬ j < V) :
    (gates n V baseGate)[treeGateIdx V t u v j]? = some (Op.const false, []) := by
  have hj_ts : j < treeSize V := by
    have := two_le_leafCount hV
    dsimp only [treeSize]
    omega
  rw [getElem?_gates ((treeGateIdx_lt_next hu hv hj_ts).trans_le
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _)),
    gateCode_treeGateIdx baseGate hu hv hj_ts, ite_eq_left hjP, ite_eq_right hjV]

private theorem getElem?_gates_tree_node {n V t u v j : ℕ} (baseGate : ℕ → ℕ → Op × List ℕ)
    (ht : t < roundCount V) (hu : u < V) (hv : v < V)
    (hjP : ¬ j < leafCount V) (hj_ts : j < treeSize V) :
    (gates n V baseGate)[treeGateIdx V t u v j]? =
      some (Op.or, [n + treeGateIdx V t u v (2 * (j - leafCount V)),
        n + treeGateIdx V t u v (2 * (j - leafCount V) + 1)]) := by
  rw [getElem?_gates ((treeGateIdx_lt_next hu hv hj_ts).trans_le
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _)),
    gateCode_treeGateIdx baseGate hu hv hj_ts, ite_eq_right hjP]
  simp only [treeGateIdx, Nat.add_assoc]

private theorem wireDepthsCode_base_le {n V : ℕ} {baseGate : ℕ → ℕ → Op × List ℕ}
    (hbase : BaseGateWf n V baseGate)
    (hwf : Program.IsCodeFrom signature n 0 (gates n V baseGate))
    {u v : ℕ} (hu : u < V) (hv : v < V) :
    (wireDepthsCode n (gates n V baseGate)).getD (matWire n V 0 u v) 0 ≤ 1 := by
  by_cases heq : u = v
  · subst heq
    exact (getD_wireDepthsCode_const hwf (getElem?_gates_base_diag baseGate hu)).le
  · have hget := getD_evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
      (by simpa only [List.length_replicate] using hwf)
      (getElem?_gates_base_offDiag baseGate hu hv heq)
    rw [List.length_replicate] at hget
    change (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
      (gates n V baseGate)).getD (n + baseGateIdx V u v) 0 ≤ 1
    rw [hget]
    refine depthInterpretation_le_one_of_zero fun a => ?_
    rcases ha : (baseGate u v).2[a.val]? with _ | w
    · rfl
    · have hw : w < n := (hbase u hu v hv).2 w (List.mem_of_getElem? ha)
      dsimp only [Option.elim]
      rw [getD_evalCode_of_lt _ _ _ _ (by simpa only [List.length_replicate] using hw)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hw, ↓reduceIte,
        Option.getD_some]

private theorem wireDepthsCode_tree_leaf_le {n V round u v j : ℕ}
    {baseGate : ℕ → ℕ → Op × List ℕ} (hV : 1 ≤ V)
    (hwf : Program.IsCodeFrom signature n 0 (gates n V baseGate))
    (hr_lt : round < roundCount V) (hu : u < V) (hv : v < V) (hjP : j < leafCount V)
    (ih : ∀ a < V, ∀ b < V,
      (wireDepthsCode n (gates n V baseGate)).getD (matWire n V round a b) 0 ≤
        1 + round * (1 + roundCount V)) :
    (wireDepthsCode n (gates n V baseGate)).getD (n + treeGateIdx V round u v j) 0 ≤
      (1 + round * (1 + roundCount V)) + 1 := by
  by_cases hjV : j < V
  · rw [getD_wireDepthsCode_and hwf (getElem?_gates_tree_leaf_lt baseGate hV hr_lt hu hv hjV)]
    have h1 := ih u hu j hjV
    have h2 := ih j hjV v hv
    omega
  · rw [getD_wireDepthsCode_const hwf (getElem?_gates_tree_leaf_ge baseGate hV hr_lt hu hv hjP hjV)]
    omega

private theorem wireDepthsCode_tree_le {n V round u v : ℕ} {baseGate : ℕ → ℕ → Op × List ℕ}
    (hV : 1 ≤ V)
    (hwf : Program.IsCodeFrom signature n 0 (gates n V baseGate))
    (hr_lt : round < roundCount V) (hu : u < V) (hv : v < V)
    (ih : ∀ a < V, ∀ b < V,
      (wireDepthsCode n (gates n V baseGate)).getD (matWire n V round a b) 0 ≤
        1 + round * (1 + roundCount V)) :
    ∀ lvl ≤ roundCount V, ∀ j < 2 * leafCount V - 2 ^ (roundCount V - lvl),
      (wireDepthsCode n (gates n V baseGate)).getD (n + treeGateIdx V round u v j) 0 ≤
        (1 + round * (1 + roundCount V)) + 1 + lvl := by
  intro lvl hlvl
  induction lvl with
  | zero =>
    intro j hj
    have hjP : j < leafCount V := by
      have hpow : 2 ^ (roundCount V - 0) = leafCount V := by
        rw [Nat.sub_zero]
        rfl
      omega
    exact wireDepthsCode_tree_leaf_le hV hwf hr_lt hu hv hjP ih
  | succ lvl ihlvl =>
    intro j hj
    by_cases hjP : j < leafCount V
    · have hpow : 2 ^ (roundCount V - lvl) ≤ leafCount V :=
        Nat.pow_le_pow_right two_pos (Nat.sub_le (roundCount V) lvl)
      exact (ihlvl (Nat.le_of_succ_le hlvl) j (by omega)).trans (Nat.le_succ _)
    · have hpow_pos : 1 ≤ 2 ^ (roundCount V - (lvl + 1)) := Nat.one_le_two_pow
      have hj_ts : j < treeSize V := by
        dsimp only [treeSize]
        omega
      rw [getD_wireDepthsCode_or hwf (getElem?_gates_tree_node baseGate hr_lt hu hv hjP hj_ts)]
      have hsub_pow : 2 ^ (roundCount V - lvl) = 2 * 2 ^ (roundCount V - (lvl + 1)) := by
        rw [show roundCount V - lvl = roundCount V - (lvl + 1) + 1 by omega, pow_succ']
      have hc1 := ihlvl (Nat.le_of_succ_le hlvl) (2 * (j - leafCount V)) (by omega)
      have hc2 := ihlvl (Nat.le_of_succ_le hlvl) (2 * (j - leafCount V) + 1) (by omega)
      omega

/-- **Quadratic-logarithmic depth bound**: `reachCircuit` has depth at most
`1 + roundCount V * (1 + roundCount V)`. -/
theorem depth_reachCircuit_le (n V : ℕ) (baseGate : ℕ → ℕ → Op × List ℕ)
    (hbase : BaseGateWf n V baseGate) (s t : ℕ) (hs : s < V) (ht : t < V) :
    (reachCircuit n V baseGate hbase s t hs ht).depth ≤
      1 + roundCount V * (1 + roundCount V) := by
  have hV : 1 ≤ V := by omega
  rw [← depthCode_code, code_reachCircuit]
  have hwf : Program.IsCodeFrom signature n 0 (gates n V baseGate) := isCodeFrom_gates hbase
  have hmat : ∀ round ≤ roundCount V, ∀ u < V, ∀ v < V,
      (wireDepthsCode n (gates n V baseGate)).getD (matWire n V round u v) 0 ≤
        1 + round * (1 + roundCount V) := by
    intro round hround
    induction round with
    | zero =>
      intro u hu v hv
      simpa only [Nat.zero_mul, Nat.add_zero] using wireDepthsCode_base_le hbase hwf hu hv
    | succ round ih =>
      intro u hu v hv
      have hr_lt : round < roundCount V := hround
      have hroot := wireDepthsCode_tree_le hV hwf hr_lt hu hv (ih hr_lt.le) (roundCount V) le_rfl
        (treeSize V - 1) (by
          have := two_le_leafCount hV
          simp only [Nat.sub_self, pow_zero, treeSize]
          omega)
      simpa only [matWire, matGateIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul, Nat.add_assoc] using hroot
  simp only [depthCode, List.foldl_cons, List.foldl_nil, Nat.zero_max]
  exact hmat (roundCount V) le_rfl s hs t ht

/-! ### Reachability correctness -/

/-- Evaluation of a single depth-1 base gate on an input bit string `x : BitString n`. -/
@[expose] def baseGateEval {n : ℕ} (x : BitString n) (g : Op × List ℕ) : Bool :=
  interpretation g.1 fun a => g.2[a.val]?.elim false ((List.ofFn x).getD · false)

/-- Depth-1 De Morgan gate computing a function of at most the single input wire `q`: outputs `e0`
on `some false`, `e1` on `some true`, and `eNone` when `q ≥ n`. -/
@[expose] def inputQueryGate (n q : ℕ) (e0 e1 eNone : Bool) : Op × List ℕ :=
  if q < n then
    if e0 then
      if e1 then (Op.const true, []) else (Op.not, [q])
    else
      if e1 then (Op.or, [q, q]) else (Op.const false, [])
  else
    (Op.const eNone, [])

/-- Well-formedness of `inputQueryGate`: exact arity match and all referenced wires `< n`. -/
theorem inputQueryGate_wf (n q : ℕ) (e0 e1 eNone : Bool) :
    (inputQueryGate n q e0 e1 eNone).2.length =
      signature.Arity (inputQueryGate n q e0 e1 eNone).1 ∧
    ∀ w ∈ (inputQueryGate n q e0 e1 eNone).2, w < n := by
  dsimp only [inputQueryGate]
  split_ifs with hq he0 he1 he1'
  · exact ⟨rfl, fun _ h => by cases h⟩
  · exact ⟨rfl, fun w hw => by
      simp only [List.mem_singleton] at hw
      exact hw ▸ hq⟩
  · exact ⟨rfl, fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> exact hq⟩
  · exact ⟨rfl, fun _ h => by cases h⟩
  · exact ⟨rfl, fun _ h => by cases h⟩

/-- Exact evaluation semantics of `inputQueryGate` on `x : BitString n`. -/
theorem baseGateEval_inputQueryGate {n : ℕ} (x : BitString n) (q : ℕ) (e0 e1 eNone : Bool) :
    baseGateEval x (inputQueryGate n q e0 e1 eNone) =
      match (List.ofFn x)[q]? with
      | some false => e0
      | some true => e1
      | none => eNone := by
  dsimp only [inputQueryGate]
  by_cases hq : q < n
  · rw [ite_eq_left hq]
    have hget : (List.ofFn x)[q]? = some (x ⟨q, hq⟩) := by
      simp only [List.getElem?_ofFn, hq, ↓reduceDIte]
    have hgetD : (List.ofFn x).getD q false = x ⟨q, hq⟩ := by
      rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
    have hnot : baseGateEval x (Op.not, [q]) = !(x ⟨q, hq⟩) := by
      change (!((List.ofFn x).getD q false)) = !(x ⟨q, hq⟩)
      rw [hgetD]
    have hor : baseGateEval x (Op.or, [q, q]) = x ⟨q, hq⟩ := by
      change ((List.ofFn x).getD q false || (List.ofFn x).getD q false) = x ⟨q, hq⟩
      rw [hgetD, Bool.or_self]
    have hconst (v : Bool) : baseGateEval x (Op.const v, []) = v := rfl
    rw [hget]
    cases hx : x ⟨q, hq⟩ <;> cases e0 <;> cases e1 <;> simp [hnot, hor, hconst, hx]
  · rw [ite_eq_right hq]
    have hget : (List.ofFn x)[q]? = none := List.getElem?_eq_none (by
      rw [List.length_ofFn]
      omega)
    rw [hget]
    rfl

private theorem eval_heapIdx_zero_eq_true_iff {n V round q : ℕ}
    (baseGate : ℕ → ℕ → Op × List ℕ) (hV : 1 ≤ V) (x : BitString n)
    (hwf : Program.IsCodeFrom signature (List.ofFn x).length 0 (gates n V baseGate))
    (hr_lt : round < roundCount V) (u v : Fin V) (hq : q < 2 ^ (roundCount V - 0))
    (ih : ∀ a b : Fin V,
      (evalCode interpretation false (List.ofFn x) (gates n V baseGate)).getD
          (matWire n V round a.val b.val) false = true ↔
        Relation.RelatesWithinSteps
          (fun p q : Fin V => baseGateEval x (baseGate p.val q.val) = true) a b (2 ^ round)) :
    (evalCode interpretation false (List.ofFn x) (gates n V baseGate)).getD
        (n + treeGateIdx V round u.val v.val (revHeapNode (roundCount V) 0 q)) false = true ↔
      ∃ w : Fin V, q * 2 ^ 0 ≤ w.val ∧ w.val < (q + 1) * 2 ^ 0 ∧
        Relation.RelatesWithinSteps
          (fun p q : Fin V => baseGateEval x (baseGate p.val q.val) = true) u w (2 ^ round) ∧
        Relation.RelatesWithinSteps
          (fun p q : Fin V => baseGateEval x (baseGate p.val q.val) = true) w v (2 ^ round) := by
  have hqP : q < leafCount V := by simpa only [Nat.sub_zero, leafCount] using hq
  rw [revHeapNode_zero]
  by_cases hqV : q < V
  · have hget := getD_evalCode_and hwf
      (getElem?_gates_tree_leaf_lt baseGate hV hr_lt u.isLt v.isLt hqV)
    rw [List.length_ofFn] at hget
    rw [hget, Bool.and_eq_true, ih u ⟨q, hqV⟩, ih ⟨q, hqV⟩ v]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨q, hqV⟩, by simp only [pow_zero, mul_one, le_rfl],
        by simp only [pow_zero, mul_one, Nat.lt_succ_self], h1, h2⟩
    · rintro ⟨w, hlo, hhi, h1, h2⟩
      have hwq : w = ⟨q, hqV⟩ := Fin.ext (by
        simp only [pow_zero, mul_one] at hlo hhi
        dsimp only
        omega)
      exact hwq ▸ ⟨h1, h2⟩
  · have hget := getD_evalCode_const hwf
      (getElem?_gates_tree_leaf_ge baseGate hV hr_lt u.isLt v.isLt hqP hqV)
    rw [List.length_ofFn] at hget
    rw [hget]
    constructor
    · intro hf
      cases hf
    · rintro ⟨w, hlo, hhi, -⟩
      simp only [pow_zero, mul_one] at hlo hhi
      exact absurd (lt_of_le_of_lt hlo w.isLt) hqV

private theorem eval_heapIdx_eq_true_iff {n V round : ℕ} (baseGate : ℕ → ℕ → Op × List ℕ)
    (hV : 1 ≤ V) (hbase : BaseGateWf n V baseGate) (x : BitString n)
    (hr_lt : round < roundCount V) (u v : Fin V)
    (ih : ∀ a b : Fin V,
      (evalCode interpretation false (List.ofFn x) (gates n V baseGate)).getD
          (matWire n V round a.val b.val) false = true ↔
        Relation.RelatesWithinSteps
          (fun p q : Fin V => baseGateEval x (baseGate p.val q.val) = true) a b (2 ^ round)) :
    ∀ lvl ≤ roundCount V, ∀ q < 2 ^ (roundCount V - lvl),
      (evalCode interpretation false (List.ofFn x) (gates n V baseGate)).getD
          (n + treeGateIdx V round u.val v.val (revHeapNode (roundCount V) lvl q)) false = true ↔
        ∃ w : Fin V, q * 2 ^ lvl ≤ w.val ∧ w.val < (q + 1) * 2 ^ lvl ∧
          Relation.RelatesWithinSteps
            (fun p q : Fin V => baseGateEval x (baseGate p.val q.val) = true) u w (2 ^ round) ∧
          Relation.RelatesWithinSteps
            (fun p q : Fin V => baseGateEval x (baseGate p.val q.val) = true) w v (2 ^ round) := by
  have hwf : Program.IsCodeFrom signature (List.ofFn x).length 0 (gates n V baseGate) := by
    simpa only [List.length_ofFn] using isCodeFrom_gates hbase
  intro lvl hlvl
  induction lvl with
  | zero =>
    intro q hq
    exact eval_heapIdx_zero_eq_true_iff baseGate hV x hwf hr_lt u v hq ih
  | succ lvl ihlvl =>
    intro q hq
    have hj_ge_P : ¬ revHeapNode (roundCount V) (lvl + 1) q < leafCount V :=
      Nat.not_lt.mpr (revHeapNode_succ_ge hlvl)
    have hj_ts : revHeapNode (roundCount V) (lvl + 1) q < treeSize V :=
      revHeapNode_lt hq
    have hget := getD_evalCode_or hwf
      (getElem?_gates_tree_node baseGate hr_lt u.isLt v.isLt hj_ge_P hj_ts)
    rw [List.length_ofFn] at hget
    rw [hget, Bool.or_eq_true, leafCount, two_mul_revHeapNode_succ_sub hlvl,
      revHeapNode_add_one (roundCount V) lvl (2 * q)]
    have hq2 : 2 * q + 1 < 2 ^ (roundCount V - lvl) := by
      have he : roundCount V - lvl = roundCount V - (lvl + 1) + 1 := by omega
      rw [he, pow_succ']
      omega
    rw [ihlvl (Nat.le_of_succ_le hlvl) (2 * q) (by omega),
      ihlvl (Nat.le_of_succ_le hlvl) (2 * q + 1) hq2]
    have hpow_split : 2 ^ (lvl + 1) = 2 * 2 ^ lvl := pow_succ' _ _
    constructor
    · rintro (⟨w, hlo, hhi, h1, h2⟩ | ⟨w, hlo, hhi, h1, h2⟩) <;>
        exact ⟨w, by
            rw [hpow_split]
            nlinarith,
          by
            rw [hpow_split]
            nlinarith,
          h1, h2⟩
    · rintro ⟨w, hlo, hhi, h1, h2⟩
      by_cases hmid : w.val < (2 * q + 1) * 2 ^ lvl
      · exact Or.inl ⟨w, by
          rw [hpow_split] at hlo
          nlinarith, hmid, h1, h2⟩
      · exact Or.inr ⟨w, Nat.not_lt.mp hmid, by
          rw [hpow_split] at hhi
          nlinarith, h1, h2⟩

private theorem eval_matWire_zero_eq_true_iff {n V : ℕ} (baseGate : ℕ → ℕ → Op × List ℕ)
    (hbase : BaseGateWf n V baseGate) (x : BitString n)
    (hwf : Program.IsCodeFrom signature (List.ofFn x).length 0 (gates n V baseGate))
    (u v : Fin V) :
    (evalCode interpretation false (List.ofFn x) (gates n V baseGate)).getD
        (matWire n V 0 u.val v.val) false = true ↔
      Relation.RelatesWithinSteps
        (fun p q : Fin V => baseGateEval x (baseGate p.val q.val) = true) u v (2 ^ 0) := by
  let R : Fin V → Fin V → Prop := fun p q => baseGateEval x (baseGate p.val q.val) = true
  have hwire : matWire n V 0 u.val v.val = n + baseGateIdx V u.val v.val := rfl
  rw [hwire, pow_zero, Relation.RelatesWithinSteps.one_iff]
  by_cases heq : u.val = v.val
  · have huv : u = v := Fin.ext heq
    subst huv
    have hget := getD_evalCode_const hwf (getElem?_gates_base_diag baseGate u.isLt)
    rw [List.length_ofFn] at hget
    rw [hget]
    exact ⟨fun _ => .refl, fun _ => rfl⟩
  · have huv : u ≠ v := fun h => heq (congrArg Fin.val h)
    have hget := getD_evalCode interpretation false (List.ofFn x) hwf
      (getElem?_gates_base_offDiag baseGate u.isLt v.isLt heq)
    rw [List.length_ofFn] at hget
    rw [hget]
    have heval : (interpretation (baseGate u.val v.val).1 fun a =>
        (baseGate u.val v.val).2[a.val]?.elim false
          ((evalCode interpretation false (List.ofFn x) (gates n V baseGate)).getD · false)) =
        baseGateEval x (baseGate u.val v.val) := by
      unfold baseGateEval
      congr 1 with a : 1
      rcases ha : (baseGate u.val v.val).2[a.val]? with _ | w
      · rfl
      · have hw : w < (List.ofFn x).length := by
          rw [List.length_ofFn]
          exact (hbase u.val u.isLt v.val v.isLt).2 w (List.mem_of_getElem? ha)
        dsimp only [Option.elim]
        exact getD_evalCode_of_lt _ _ _ _ hw
    rw [heval]
    exact ⟨fun h => Relation.ReflGen.single (r := R) h, fun h => by
      cases h with
      | refl => exact absurd rfl huv
      | single hr => exact hr⟩

/-- **Exact reachability semantics of `reachCircuit`**: the circuit evaluates to `true` on `x` if
and only if `⟨t, ht⟩` is reachable from `⟨s, hs⟩` in the directed graph whose edges are the pairs
`(u, v)` with `baseGateEval x (baseGate u v) = true`. -/
theorem eval_reachCircuit_eq_true_iff (n V : ℕ) (baseGate : ℕ → ℕ → Op × List ℕ)
    (hbase : BaseGateWf n V baseGate) (s t : ℕ) (hs : s < V) (ht : t < V) (x : BitString n) :
    (reachCircuit n V baseGate hbase s t hs ht).eval interpretation x 0 = true ↔
      Relation.ReflTransGen (fun u v : Fin V => baseGateEval x (baseGate u.val v.val) = true)
        ⟨s, hs⟩ ⟨t, ht⟩ := by
  have hV : 1 ≤ V := by omega
  let R : Fin V → Fin V → Prop := fun u v => baseGateEval x (baseGate u.val v.val) = true
  have hwf : Program.IsCodeFrom signature (List.ofFn x).length 0 (gates n V baseGate) := by
    simpa only [List.length_ofFn] using isCodeFrom_gates hbase
  have hmat : ∀ round ≤ roundCount V, ∀ (u v : Fin V),
      (evalCode interpretation false (List.ofFn x) (gates n V baseGate)).getD
          (matWire n V round u.val v.val) false = true ↔
        Relation.RelatesWithinSteps R u v (2 ^ round) := by
    intro round hround
    induction round with
    | zero =>
      exact eval_matWire_zero_eq_true_iff baseGate hbase x hwf
    | succ round ih =>
      intro u v
      have hr_lt : round < roundCount V := hround
      have hwire : matWire n V (round + 1) u.val v.val =
          n + treeGateIdx V round u.val v.val (revHeapNode (roundCount V) (roundCount V) 0) := by
        have htop : revHeapNode (roundCount V) (roundCount V) 0 = treeSize V - 1 := by
          have := two_le_leafCount hV
          rw [revHeapNode_top_eq]
          dsimp only [treeSize, leafCount] at this ⊢
          omega
        rw [htop]
        simp only [matWire, matGateIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
      rw [hwire,
        eval_heapIdx_eq_true_iff baseGate hV hbase x hr_lt u v (ih hr_lt.le) (roundCount V) le_rfl 0
          (by simp only [Nat.sub_self, pow_zero, Nat.one_pos]),
        Relation.RelatesWithinSteps.two_pow_succ_iff]
      constructor
      · rintro ⟨w, -, -, h1, h2⟩
        exact ⟨w, h1, h2⟩
      · rintro ⟨w, h1, h2⟩
        refine ⟨w, by rw [Nat.zero_mul]; exact Nat.zero_le _, ?_, h1, h2⟩
        rw [Nat.zero_add, one_mul]
        exact w.isLt.trans (lt_leafCount V)
  rw [Circuit.eval_eq_getD _ interpretation false x 0]
  have hout : ((reachCircuit n V baseGate hbase s t hs ht).outputs 0).toNat =
      matWire n V (roundCount V) s t := by
    have hc := congrArg Prod.snd (code_reachCircuit n V baseGate hbase s t hs ht)
    simp only [Circuit.code, List.ofFn_succ, List.ofFn_zero, Fin.isValue, List.cons.injEq,
      and_true] at hc
    exact hc
  have hcode1 : (reachCircuit n V baseGate hbase s t hs ht).code.1 = gates n V baseGate :=
    congrArg Prod.fst (code_reachCircuit n V baseGate hbase s t hs ht)
  rw [hout, hcode1]
  exact (hmat (roundCount V) le_rfl ⟨s, hs⟩ ⟨t, ht⟩).trans
    (Relation.reflTransGen_iff_relatesWithinSteps (N := 2 ^ roundCount V)
      (by rw [Nat.card_fin]; exact (lt_leafCount V).le.trans (Nat.le_succ _))).symm

/-! ### Linear-workspace certificates -/

section Space

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

/-- Computing `roundCount (V x) = Nat.size (V x)` preserves a space budget. -/
@[local fun_prop]
theorem roundCount_inSpace {V : α → ℕ} (hV : ComputableInSpaceWithOutput V encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => roundCount (V x)) encIn encNat Bs := by
  space [roundCount]

/-- Computing `leafCount (V x) = 2 ^ Nat.size (V x)` preserves a space budget covering `V x`. -/
@[local fun_prop]
theorem leafCount_inSpace {V : α → ℕ} (hV : ComputableInSpaceWithOutput V encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => leafCount (V x)) encIn encNat Bs := by
  have hr := roundCount_inSpace hV
  refine budget_natPow_variable (budget_const 2) hr ?_
  obtain ⟨c, hc⟩ := hV.length_le
  refine ⟨3 * c + 4, fun x => ?_⟩
  have hle : (encNat (V x)).length ≤ c * Bs x + c := hc x
  have hlen2 : (encNat 2).length = 2 := by decide
  have hsize_le : (encNat (roundCount (V x))).length ≤ roundCount (V x) := by
    rw [length_encNat_eq_size]
    exact Nat.size_le_self _
  have hr_eq : roundCount (V x) = (encNat (V x)).length := by
    rw [roundCount, length_encNat_eq_size]
  rw [hlen2]
  nlinarith

/-- Computing `treeSize (V x)` preserves a space budget. -/
@[local fun_prop]
private theorem treeSize_inSpace {V : α → ℕ} (hV : ComputableInSpaceWithOutput V encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => treeSize (V x)) encIn encNat Bs := by
  space [treeSize]

/-- Computing `roundSize (V x)` preserves a space budget. -/
@[local fun_prop]
private theorem roundSize_inSpace {V : α → ℕ} (hV : ComputableInSpaceWithOutput V encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => roundSize (V x)) encIn encNat Bs := by
  space [roundSize]

/-- Computing `numGates (V x)` preserves a space budget. -/
theorem numGates_inSpace {V : α → ℕ} (hV : ComputableInSpaceWithOutput V encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => numGates (V x)) encIn encNat Bs := by
  space [numGates]

/-- Computing `matWire (n x) (V x) (t x) (u x) (v x)` preserves a space budget. -/
@[local fun_prop]
theorem matWire_inSpace {n V t u v : α → ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hV : ComputableInSpaceWithOutput V encIn encNat Bs)
    (ht : ComputableInSpaceWithOutput t encIn encNat Bs)
    (hu : ComputableInSpaceWithOutput u encIn encNat Bs)
    (hv : ComputableInSpaceWithOutput v encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => matWire (n x) (V x) (t x) (u x) (v x)) encIn encNat Bs :=
      by
  space [matWire, matGateIdx, baseGateIdx, treeGateIdx]

/-- Computing `inputQueryGate` in `encGate` preserves a space budget. -/
theorem inputQueryGate_inSpace {n q : α → ℕ} {e0 e1 eNone : α → Bool}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
      (hq : ComputableInSpaceWithOutput q encIn encNat Bs)
    (he0 : ComputableInSpaceWithOutput e0 encIn encBool Bs)
      (he1 : ComputableInSpaceWithOutput e1 encIn encBool Bs)
    (heNone : ComputableInSpaceWithOutput eNone encIn encBool Bs) :
    ComputableInSpaceWithOutput (fun x => inputQueryGate (n x) (q x) (e0 x) (e1 x) (eNone x))
      encIn encGate Bs := by
  space [inputQueryGate]

/-- **Linear-workspace certificate for `gateCode`**: whenever `n`, `V`, `i`, and the base edge-gate
generator are computable within budget `Bs`, `gateCode` is computable within budget `Bs`. -/
theorem gateCode_inSpace {n V i : α → ℕ} {baseGate : ℕ → ℕ → ℕ → Op × List ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hV : ComputableInSpaceWithOutput V encIn encNat Bs)
    (hi : ComputableInSpaceWithOutput i encIn encNat Bs)
    (hbase : ComputableInSpaceWithOutput (fun x => baseGate (n x) (i x / V x) (i x % V x))
      encIn encGate Bs) :
    ComputableInSpaceWithOutput (fun x => gateCode (n x) (V x) (baseGate (n x)) (i x))
      encIn encGate Bs := by
  space [gateCode]

/-! ### Reusable logspace `Circuit.encCircuit` emitters -/

/-- Extracting `(n, i)` from a `WriterSpec.encStepIn` input within the writer's space budget
`wBudget p.1`. -/
theorem encStepIn_pair_inSpace :
    ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × Bool => p.1.2)
      WriterSpec.encStepIn (encProd encNat encNat) (fun p => wBudget p.1) := by
  have hin : (fun p : (ℕ × ℕ × ℕ) × Bool => (encProd encNat3 encBool p).length) ≼
      fun p => wBudget p.1 := .of_le_linear 2 0 fun p => by enc_len [wBudget]
  exact snd' ((ComputableInSpaceWithOutput.fst encNat3 encBool).weaken hin)

/-- **Signature-polymorphic logspace uniformity from chunk emitters**: if a family of single-output
circuits `C n` over any gate signature `(σ', encOp')` has serialized gate list `gs n` whose
doubled delimited encoding splits into polynomially many linear-workspace chunks `chunkFn n i`,
and whose output wire `outW n` is computable in the same workspace budget `wBudget`, then
`1^n ↦ ⟨n, C n⟩` is computable in deterministic logarithmic space
(`encUnary → Circuit.encCircuit encOp' 1`). -/
theorem computableInLogSpace_encCircuit_of_chunks {σ' : Signature}
    (encOp' : σ'.Op ↪ List Bool) (C : ∀ n, Circuit σ' n 1)
    (gs : ℕ → List (σ'.Op × List ℕ)) (numC : ℕ → ℕ) (chunkFn : ℕ → ℕ → List Bool) (outW : ℕ → ℕ)
    (hcode : ∀ n, (C n).code = (gs n, [outW n]))
    (hchunks : ∀ n, ((List.range (numC n)).map (chunkFn n)).flatten =
      ((gs n).map fun g => doubled (Cslib.Encoding.delimit (Circuit.encGate encOp' g))).flatten)
    (hpoly : PolynomiallyBounded numC)
    (hnumC : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × Bool => numC p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1)
    (hchunk : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × Bool => chunkFn p.1.2.1 p.1.2.2)
      WriterSpec.encStepIn encBits fun p => wBudget p.1)
    (houtW : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × Bool => outW p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1) :
    ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit σ' n 1))
      encUnary (Circuit.encCircuit encOp' 1) := by
  have hweaken : ∀ {β : Type} {encB : β ↪ List Bool} {f : (ℕ × ℕ × ℕ) × Bool → β},
      ComputableInSpaceWithOutput f WriterSpec.encStepIn encB (fun p => wBudget p.1) →
      ComputableInSpaceWithOutput f WriterSpec.encStepIn encB fun p =>
        (WriterSpec.encStepIn p).length :=
    fun hf => hf.weaken (.of_le fun p => by enc_len [wBudget, WriterSpec.encStepIn])
  have hnumC' := budget_comp_linear (hweaken hnumC) (by space : ComputableInSpaceWithOutput
    (fun n : ℕ => ((0, n, 0), false)) encNat WriterSpec.encStepIn fun n => (encNat n).length)
  have hchunk' := budget_comp_linear (hweaken hchunk) (by space : ComputableInSpaceWithOutput
    (fun p : ℕ × ℕ => ((0, p.1, p.2), false)) (encProd encNat encNat) WriterSpec.encStepIn
    fun p => (encProd encNat encNat p).length)
  have houtW' := budget_comp_linear (hweaken houtW) (by space : ComputableInSpaceWithOutput
    (fun n : ℕ => ((0, n, 0), false)) encNat WriterSpec.encStepIn fun n => (encNat n).length)
  have hchunks' (n : ℕ) : ((List.range (numC n)).map (chunkFn n)).flatten ++ [false] =
      Cslib.Encoding.delimit (encList (Circuit.encGate encOp') (gs n)) := by
    rw [hchunks n, delimit_eq_doubled, show encList (Circuit.encGate encOp') (gs n) =
      ((gs n).map fun g => Cslib.Encoding.delimit (Circuit.encGate encOp' g)).flatten from
      List.flatMap_def .., doubled_flatten, List.map_map]
    rfl
  exact Circuit.computableInLogSpace_encCircuit_of_chunks encOp' C gs numC chunkFn outW
    hcode hchunks' hpoly hnumC' hchunk' houtW'

/-- **Logspace uniformity from linear-workspace gate specifications**: if a family of single-output
De Morgan circuits `C n` has polynomially many gates `numG n` whose serialized gate `gCode n i` and
output wire `outW n` are computable in space linear in the binary lengths of `n` and `i`, then
`1^n ↦ ⟨n, C n⟩` is computable in deterministic logarithmic space (`encUnary → encCircuit 1`). -/
theorem computableInLogSpace_encCircuit (C : ∀ n, Circuit signature n 1)
    (numG : ℕ → ℕ) (gCode : ℕ → ℕ → Op × List ℕ) (outW : ℕ → ℕ)
    (hcode : ∀ n, (C n).code = ((List.range (numG n)).map (gCode n), [outW n]))
    (hpoly : PolynomiallyBounded numG)
    (hnumG : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × Bool => numG p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1)
    (hgCode : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × Bool => gCode p.1.2.1 p.1.2.2)
      WriterSpec.encStepIn encGate fun p => wBudget p.1)
    (houtW : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × Bool => outW p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1) :
    ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit signature n 1))
      encUnary (encCircuit 1) := by
  have hchunk : ComputableInSpaceWithOutput
      (fun p : (ℕ × ℕ × ℕ) × Bool =>
        doubled (Cslib.Encoding.delimit (Circuit.encGate encOp (gCode p.1.2.1 p.1.2.2))))
      WriterSpec.encStepIn encBits fun p => wBudget p.1 :=
    (budget_comp_linear Turing.MultiTapeTM.doubled_inSpace
      (budget_comp_linear (ComputableInSpaceWithOutput.delimit encGate) hgCode)).of_enc_eq fun _ =>
        rfl
  have hchunks : ∀ n,
      ((List.range (numG n)).map fun i =>
        doubled (Cslib.Encoding.delimit (Circuit.encGate encOp (gCode n i)))).flatten =
      (((List.range (numG n)).map (gCode n)).map fun g =>
        doubled (Cslib.Encoding.delimit (Circuit.encGate encOp g))).flatten := fun n => by
    rw [List.map_map]
    rfl
  exact computableInLogSpace_encCircuit_of_chunks (σ' := signature) encOp C
    (fun n => (List.range (numG n)).map (gCode n)) numG
    (fun n i => doubled (Cslib.Encoding.delimit (Circuit.encGate encOp (gCode n i)))) outW
    hcode hchunks hpoly hnumG hchunk houtW

end Space

end Cslib.Circuits.Boolean.MatrixSquaring
