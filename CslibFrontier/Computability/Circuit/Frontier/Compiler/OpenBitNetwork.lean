/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Open
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Open
public import CslibFrontier.Computability.Circuit.Frontier.Compiler.Network
import CslibFrontier.Computability.Circuit.Frontier.Compiler
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Constraint
import Mathlib.Algebra.BigOperators.Pi

/-!
# A Boolean circuit as an open bit tensor network

The constraint graph of a circuit checks its unique trace. Place each input wire at the vertex
reading it, supply a vertex with constant table one for each unread input, and expose each output
bit at its output vertex via a singleton acceptance set. The resulting network has a fixed graph
for every assignment to the exterior bits: its joint local weight is the indicator of the unique
trace together with the circuit's outputs, and its contraction is the graph indicator of circuit
evaluation over any commutative semiring. Capping the single output of a one-output circuit at
`true` recovers the acceptance-indicator network.

## Main definitions

* `Cslib.Circuits.Frontier.Compiler.openGraphNetwork`: the open bit network exposing every input
  and output of a Boolean circuit.

## Main results

* `Cslib.Circuits.Frontier.Compiler.openGraphNetwork_trivalent`: `openGraphNetwork` is trivalent
  for a circuit with fan-in at most two, counting both internal and exterior wires.
* `Cslib.Circuits.Frontier.Compiler.openGraphNetwork_weight`: the product of all local tensors is
  the indicator of the unique circuit trace and matching outputs.
* `Cslib.Circuits.Frontier.Compiler.openGraphNetwork_contraction`: contracting internal wires gives
  the graph indicator of circuit evaluation over any commutative semiring.
* `Cslib.Circuits.Frontier.Compiler.openGraphNetwork_volume_le`: the volume is at most
  `2 * n + 8 * c.size + 6 * m`.
* `Cslib.Circuits.Frontier.Compiler.exists_trivalent_openBitNetwork`: capping the output of a
  one-output circuit gives a trivalent acceptance-indicator network of volume at most
  `2 * n + 8 * c.size + 5`.
* `Cslib.Circuits.Frontier.Compiler.exists_trivalent_openBitNetwork_indicators` also records
  that each local tensor takes values in zero and one.
-/

namespace Cslib.Circuits.Frontier.Compiler

variable {σ : Signature} {n m : ℕ}

section GraphTensor

variable (c : Circuit σ n m)

private noncomputable abbrev inputSite (i : Fin n) : Vertex c ⊕ Fin n :=
  (site c i).elim (.inr i) Sum.inl

private theorem inputSite_inl {i : Fin n} {v : Vertex c} :
    inputSite c i = .inl v ↔ site c i = some v := by
  cases h : site c i <;> simp [inputSite, h]

private noncomputable def graphSite : Fin n ⊕ Fin m → Vertex c ⊕ Fin n
  | .inl i => inputSite c i
  | .inr o => .inl (.output o)

private theorem graphSite_injective : Function.Injective (graphSite c) := by
  rintro (i | o) (j | p) h
  · change inputSite c i = inputSite c j at h
    cases hi : site c i with
    | none =>
      cases hj : site c j with
      | none => exact congrArg Sum.inl (by simpa [inputSite, hi, hj] using h)
      | some v => simp [inputSite, hi, hj] at h
    | some v =>
      have hj : site c j = some v := (inputSite_inl c).mp
        (h.symm.trans ((inputSite_inl c).mpr hi))
      obtain ⟨_, hv⟩ := site_eq_some hi
      obtain ⟨_, hv'⟩ := site_eq_some hj
      exact congrArg Sum.inl
        (Wire.input.inj (congrArg Subtype.val (Vertex.signal.inj (hv.symm.trans hv'))))
  · obtain ⟨_, h⟩ := site_eq_some ((inputSite_inl c).mp h)
    cases h
  · obtain ⟨_, h⟩ := site_eq_some ((inputSite_inl c).mp h.symm)
    cases h
  · exact congrArg Sum.inr (Vertex.output.inj (Sum.inl.inj h))

variable (I : Interpretation σ Bool) (R : Type*) [CommSemiring R]

open scoped Classical in
private noncomputable abbrev openGraphNetworkTensor (v : Vertex c ⊕ Fin n) (α : Edge c → Bool)
    (z : Fin n ⊕ Fin m → Bool) : R :=
  match v with
  | .inl v =>
    ((network c I fun o => {z (.inr o)}).toTensorNetwork R (fun i => z (.inl i))).tensor v α
  | .inr _ => 1

open scoped Classical in
private theorem openGraphNetwork_exterior_congr (v : Vertex c ⊕ Fin n) (α : Edge c → Bool)
    (x y : Fin n ⊕ Fin m → Bool) (h : ∀ i, graphSite c i = v → x i = y i) :
    openGraphNetworkTensor c I R v α x = openGraphNetworkTensor c I R v α y := by
  cases v with
  | inr i => rfl
  | inl v =>
    let N := network c I fun o => {x (.inr o)}
    let M := network c I fun o => {y (.inr o)}
    have hxy : ∀ i, N.site i = some v → x (.inl i) = y (.inl i) :=
      fun i hi => h (.inl i) ((inputSite_inl c).mpr hi)
    have h₁ : N.Constraint v (fun i => x (.inl i)) α ↔
        N.Constraint v (fun i => y (.inl i)) α :=
      ⟨N.constraint_congr v _ _ α α hxy (fun _ _ => rfl),
        N.constraint_congr v _ _ α α (fun i hi => (hxy i hi).symm) (fun _ _ => rfl)⟩
    have h₂ : N.Constraint v (fun i => y (.inl i)) α ↔
        M.Constraint v (fun i => y (.inl i)) α := by
      cases v with
      | signal w => rfl
      | junction j => rfl
      | output o =>
        change α (outEdge c o) ∈ ({x (.inr o)} : Set Bool) ↔
          α (outEdge c o) ∈ ({y (.inr o)} : Set Bool)
        rw [h (.inr o) rfl]
    change (if N.Constraint v (fun i => x (.inl i)) α then (1 : R) else 0) =
      (if M.Constraint v (fun i => y (.inl i)) α then 1 else 0)
    exact if_congr (h₁.trans h₂) rfl rfl

open scoped Classical in
/-- The graph tensor of a Boolean circuit, with each input and output exposed as a separate bit.
The existing constraint compiler supplies the fan-out chains, gate tables and unique trace.
At an output, the accepting set is the singleton containing its exterior bit. -/
public noncomputable def openGraphNetwork :
    OpenBitNetwork R (Fin n ⊕ Fin m) (Vertex c ⊕ Fin n) (Edge c) where
  src e := .inl (src e)
  tgt e := .inl (tgt e)
  site := graphSite c
  tensor := openGraphNetworkTensor c I R
  tensor_congr v α β h := by
    funext z
    cases v with
    | inl v =>
      exact TensorNetwork.tensor_congr _ _ _ _ fun e he =>
        h e (he.imp (congrArg _) (congrArg _))
    | inr i => rfl
  exterior_congr := openGraphNetwork_exterior_congr c I R

private theorem incidenceSet_openGraphNetwork_inl (v : Vertex c) :
    (openGraphNetwork c I R).incidenceSet (.inl v) = (graph c).incidenceSet v := by
  ext e
  simp [Multigraph.mem_incidenceSet, openGraphNetwork]

private theorem incidenceSet_openGraphNetwork_inr (i : Fin n) :
    (openGraphNetwork c I R).incidenceSet (.inr i) = ∅ := by
  ext e
  simp [Multigraph.mem_incidenceSet, openGraphNetwork]

private theorem incidenceSet_graphSite_le_one (i : Fin n ⊕ Fin m) :
    ((openGraphNetwork c I R).incidenceSet (graphSite c i)).ncard ≤ 1 := by
  cases i with
  | inl i =>
    cases h : site c i with
    | none =>
      simp [graphSite, inputSite, h, incidenceSet_openGraphNetwork_inr]
    | some v =>
      simpa [graphSite, inputSite, h, incidenceSet_openGraphNetwork_inl] using
        ncard_incidenceSet_site_le_one h
  | inr o =>
    change ((openGraphNetwork c I R).incidenceSet (.inl (.output o))).ncard ≤ 1
    rw [incidenceSet_openGraphNetwork_inl]
    refine (Set.ncard_le_ncard (t := {outEdge c o}) (fun e he => ?_)).trans (by simp)
    rw [Set.mem_singleton_iff]
    rcases he with he | he
    · rcases e with ⟨_, ⟨_ | _, _⟩⟩ | j <;> cases he
    · exact eq_outEdge_of_tgt_eq_output he

/-- A full graph tensor for a fan-in-two circuit is trivalent, including the input and output
ports. Output vertices now compare their internal and exterior bits. -/
public theorem openGraphNetwork_trivalent (hfan : c.FanInAtMost 2) :
    (openGraphNetwork c I R).Trivalent := by
  intro v
  let N := openGraphNetwork c I R
  have hd : Disjoint {e | N.src e = v} {e | N.tgt e = v} :=
    Set.disjoint_left.2 fun e hs ht => loopless (c := c) e
      (Sum.inl.inj (hs.trans ht.symm))
  rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]
  change (N.incidenceSet v).ncard + {i | graphSite c i = v}.ncard ≤ 3
  rcases ({i | graphSite c i = v} : Set (Fin n ⊕ Fin m)).eq_empty_or_nonempty with h | ⟨i, hi⟩
  · rw [h, Set.ncard_empty, add_zero]
    cases v with
    | inl v =>
      rw [show N.incidenceSet (.inl v) = _ from incidenceSet_openGraphNetwork_inl c I R v]
      exact maxDegreeLE (by decide) hfan v
    | inr i => simp [N, incidenceSet_openGraphNetwork_inr]
  · change graphSite c i = v at hi
    subst v
    have h₁ := incidenceSet_graphSite_le_one c I R i
    have h₂ : {j | graphSite c j = graphSite c i}.ncard ≤ 1 :=
      (Set.ncard_le_one (Set.toFinite _)).mpr
        fun j hj j' hj' => graphSite_injective c (hj.trans hj'.symm)
    change (N.incidenceSet (graphSite c i)).ncard ≤ 1 at h₁
    omega

open scoped Classical in
/-- The joint product of all local tensors is the indicator of the unique circuit trace
and its corresponding outputs, before any internal wire is summed out. -/
public theorem openGraphNetwork_weight [Fintype (Vertex c)] (z : (Fin n ⊕ Fin m) → Bool)
    (α : Edge c → Bool) :
    (∏ v, (openGraphNetwork c I R).tensor v α z) =
      if (∀ o, c.eval I (fun i => z (.inl i)) o = z (.inr o)) ∧
        α = (fun e => c.program.trace I (fun i => z (.inl i)) e.signal.val)
      then 1 else 0 := by
  classical
  rw [Fintype.prod_sum_type]
  simp only [openGraphNetwork, openGraphNetworkTensor, Finset.prod_const_one, mul_one,
    Network.toTensorNetwork, Fintype.prod_boole]
  refine if_congr ?_ rfl rfl
  simpa only [Network.Satisfies, Set.mem_singleton_iff] using
    (satisfies_iff (c := c) (I := I) (Acc := fun o => {z (.inr o)})
      (x := fun i => z (.inl i)) (α := α))

/-- Summing the internal wires gives the graph indicator of circuit evaluation, not merely
the support of that indicator. This holds over every commutative semiring. -/
public theorem openGraphNetwork_contraction [Fintype (Vertex c)] [Fintype (Edge c)]
    [DecidableEq (Edge c)] (z : (Fin n ⊕ Fin m) → Bool) :
    (openGraphNetwork c I R).contraction z =
      if ∀ o, c.eval I (fun i => z (.inl i)) o = z (.inr o) then 1 else 0 := by
  simp only [TensorNetwork.contraction, Finset.sum_apply, Finset.prod_apply,
    openGraphNetwork_weight]
  by_cases h : ∀ o, c.eval I (fun i => z (.inl i)) o = z (.inr o)
  · rw [ite_eq_left h,
      Finset.sum_eq_single (fun e => c.program.trace I (fun i => z (.inl i)) e.signal.val)]
    · simp [h]
    · intro α _ hα
      simp [hα]
    · exact fun hmem => absurd (Finset.mem_univ _) hmem
  · simp [h]

/-- The graph network charges at most two vertices/wires per input, eight per circuit line,
and six per output. All original output coordinates, including repeated ones, remain visible. -/
public theorem openGraphNetwork_volume_le (hfan : c.FanInAtMost 2) :
    (openGraphNetwork c I R).volume ≤ 2 * n + 8 * c.size + 6 * m := by
  rw [OpenBitNetwork.volume, Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin]
  have hv := card_vertex_le hfan
  have he := card_edge_le hfan
  have hg := c.innerSize_le_size
  omega

end GraphTensor

section Acceptance

variable (c : Circuit σ n 1) (I : Interpretation σ Bool) (R : Type*) [CommSemiring R]

private theorem sum_pin_true {α : Type} [Fintype α] [DecidableEq α] (f : (α → Bool) → R) :
    (∑ z : α → Bool, (∏ i, if z i then (1 : R) else 0) * f z) = f (fun _ => true) := by
  rw [Finset.sum_eq_single (fun _ => true)]
  · simp
  · intro y _ hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)) _
  · simp

/-- The accepting network uses only zero and one in every local tensor, including
the tensor obtained by fixing the output to true. -/
public theorem exists_trivalent_openBitNetwork_indicators
    (hfan : c.FanInAtMost 2) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R (Fin n) V E), N.Trivalent ∧ N.volume ≤ 2 * n + 8 * c.size + 5 ∧
        (∀ v a x, N.tensor v a x = 0 ∨ N.tensor v a x = 1) ∧
        ∀ x, N.contraction x = if c.eval I x 0 then 1 else 0 := by
  classical
  let : Fintype (Vertex c) := Fintype.ofFinite _
  let : Fintype (Edge c) := Fintype.ofFinite _
  let : DecidableEq (Edge c) := Classical.decEq _
  let pin (_ : Fin 1) (b : Bool) : R := if b then 1 else 0
  refine ⟨_, _, inferInstance, inferInstance, inferInstance,
    (openGraphNetwork c I R).cap (Equiv.refl _) pin,
    (openGraphNetwork_trivalent c I R hfan).cap _ _, ?_, ?_, fun x => ?_⟩
  · have hvol := openGraphNetwork_volume_le c I R hfan
    simp only [OpenBitNetwork.volume, Nat.card_sum, Nat.card_fin] at hvol ⊢
    omega
  · intro v α x
    have indicator (z : Fin n ⊕ Fin 1 → Bool) :
        (openGraphNetwork c I R).tensor v α z = 0 ∨
        (openGraphNetwork c I R).tensor v α z = 1 := by
      cases v with
      | inr _ => exact Or.inr rfl
      | inl v =>
        let N := network c I fun o => {z (.inr o)}
        change (if N.Constraint v (fun i => z (.inl i)) α then (1 : R) else 0) = 0 ∨
          (if N.Constraint v (fun i => z (.inl i)) α then (1 : R) else 0) = 1
        split <;> simp
    simp only [OpenBitNetwork.cap, pin]
    rw [sum_pin_true]
    exact indicator _
  · rw [OpenBitNetwork.contraction_cap]
    simp only [pin, sum_pin_true]
    simp only [Equiv.refl_symm, openGraphNetwork_contraction]
    exact if_congr ⟨fun h => h 0, fun h o => Subsingleton.elim o 0 ▸ h⟩ rfl rfl

/-- A circuit with `n` input bits, one output and fan-in at most two computes the contraction
of a trivalent open bit network over any commutative semiring. Its volume counts all exterior
bits, internal edges and vertices. Circuit size counts operation gates. -/
public theorem exists_trivalent_openBitNetwork (hfan : c.FanInAtMost 2) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R (Fin n) V E), N.Trivalent ∧ N.volume ≤ 2 * n + 8 * c.size + 5 ∧
        ∀ x, N.contraction x = if c.eval I x 0 then 1 else 0 := by
  obtain ⟨V, E, hV, hE, hd, N, ht, hv, _, hc⟩ :=
    exists_trivalent_openBitNetwork_indicators c I R hfan
  exact ⟨V, E, hV, hE, hd, N, ht, hv, hc⟩

end Acceptance

end Cslib.Circuits.Frontier.Compiler
