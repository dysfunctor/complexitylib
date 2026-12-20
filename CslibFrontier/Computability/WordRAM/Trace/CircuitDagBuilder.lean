/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugFamily
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagWireClock
import all CslibFrontier.Computability.Circuit.Boolean.CircuitDag

/-!
# Stateful `Dag` builder preserving `WF`, `WiresBounded`, and `Realizes`

Constructing large shared-subcircuit `Dag`s node by node requires preserving `Dag.ChildrenEarlier`,
`Dag.WiresBounded`, and all earlier `Dag.Realizes` proofs across every append. This module provides
`DagState`, a lightweight node-list wrapper with `DagState.Extends`, `DagState.Valid`, and
`DagState.Has`, together with one preservation theorem per `DagNode` constructor.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits Circuits.Boolean

/-- Concrete `Dag` specialization used for `augmentedGraphCircuit`. -/
abbrev AugNode := DagNode WireExpr SubstExpr AugFamily

/-- Concrete `Dag` over `WireExpr`, `SubstExpr`, and `AugFamily`. -/
abbrev AugDag := Dag WireExpr SubstExpr AugFamily

/-- Each node contributes a lookup function to the table. Applying these functions
from left to right makes the table depend only on their ordered list. -/
theorem AugDag.table_eq_foldl {α : Type} (D : AugDag) (step : AugNode → (ℕ → α) → α)
    (junk : α) :
    D.table step junk = (D.nodes.map step).foldl
      (fun acc run => acc ++ [run fun j => acc.getD j junk]) [] := by
  rw [List.foldl_map]
  symm
  apply List.foldl_hom Array.toList (g₁ := Dag.tableStep step junk) (init := #[])
  intro acc x
  simp [Dag.tableStep, List.getD_eq_getElem?_getD]

/-- Mutable-style builder state holding the accumulated `Dag` node list. -/
structure DagState where
  /-- Accumulated nodes in topological order. -/
  nodes : List AugNode

namespace DagState

/-- Empty builder state. -/
def empty : DagState := ⟨[]⟩

/-- Package a builder state with a designated root index as an `AugDag`. -/
def toDag (s : DagState) (root : ℕ) : AugDag := ⟨s.nodes, root⟩

/-- Well-formedness of the accumulated node list. -/
def WF (s : DagState) : Prop := (s.toDag 0).ChildrenEarlier

/-- Wire-range and child-arity invariant of the accumulated node list. -/
def WiresBounded (s : DagState) : Prop := (s.toDag 0).WiresBounded

/-- Combined structural invariant maintained by all builder steps. -/
def Valid (s : DagState) : Prop := s.WF ∧ s.WiresBounded

/-- `s.Has i C` records that index `i` is in bounds, has input arity `n`, and realizes `C`. -/
def Has (s : DagState) (i : ℕ) {n m : ℕ} (C : Circuit signature n m) : Prop :=
  i < s.nodes.length ∧ (s.toDag 0).inputs i = n ∧ (s.toDag 0).Realizes i C

/-- `s₁.Extends s₂` means `s₂` preserves every existing node of `s₁`. -/
def Extends (s₁ s₂ : DagState) : Prop :=
  s₁.nodes.length ≤ s₂.nodes.length ∧ ∀ i < s₁.nodes.length, s₂.nodes[i]? = s₁.nodes[i]?

/-- Append a single node and return the updated state with the new node's index. -/
def push (s : DagState) (x : AugNode) : DagState × ℕ :=
  (⟨s.nodes ++ [x]⟩, s.nodes.length)

/-! ### Basic properties of `empty`, `Extends`, and `push` -/

theorem empty_valid : empty.Valid := by
  refine ⟨fun i hi => by simp [empty, toDag] at hi, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 6
  · intro i
    have hnone : (empty.toDag 0).nodes[i]? = none := by simp [empty, toDag]
    rw [Dag.code_of_getElem?_eq_none _ hnone]
    exact ⟨fun _ h => by simp [argWires] at h, fun _ h => by simp at h⟩
  all_goals intro i; intros; simp [empty, toDag] at *

theorem Extends.refl (s : DagState) : s.Extends s := ⟨le_rfl, fun _ _ => rfl⟩

theorem Extends.trans {s₁ s₂ s₃ : DagState} (h₁₂ : s₁.Extends s₂) (h₂₃ : s₂.Extends s₃) :
    s₁.Extends s₃ :=
  ⟨le_trans h₁₂.1 h₂₃.1, fun i hi => (h₂₃.2 i (lt_of_lt_of_le hi h₁₂.1)).trans (h₁₂.2 i hi)⟩

theorem push_length (s : DagState) (x : AugNode) :
    (s.push x).1.nodes.length = s.nodes.length + 1 := by
  simp [push]

theorem push_index (s : DagState) (x : AugNode) : (s.push x).2 = s.nodes.length := rfl

theorem push_lt (s : DagState) (x : AugNode) : (s.push x).2 < (s.push x).1.nodes.length := by
  simp [push]

theorem push_getElem?_self (s : DagState) (x : AugNode) :
    (s.push x).1.nodes[(s.push x).2]? = some x := by
  simp [push]

theorem push_extends (s : DagState) (x : AugNode) : s.Extends (s.push x).1 :=
  ⟨by simp [push], fun i hi => by simp [push, List.getElem?_append_left hi]⟩

/-- Package the extension of the DAG with validity and realization after one push.
The node is inferred from the supplied proof. -/
theorem push_with_extension {s : DagState} {x : AugNode} {n m : ℕ}
    {C : Circuit signature n m}
    (step : (s.push x).1.Valid ∧ (s.push x).1.Has (s.push x).2 C) :
    s.Extends (s.push x).1 ∧ (s.push x).1.Valid ∧ (s.push x).1.Has (s.push x).2 C :=
  ⟨push_extends s x, step⟩

theorem Extends.getElem?_eq {s₁ s₂ : DagState} (h : s₁.Extends s₂) {i : ℕ}
    (hi : i < s₁.nodes.length) : s₂.nodes[i]? = s₁.nodes[i]? :=
  h.2 i hi

theorem Extends.inputs_eq {s₁ s₂ : DagState} (h : s₁.Extends s₂) {i : ℕ}
    (hi : i < s₁.nodes.length) : (s₂.toDag 0).inputs i = (s₁.toDag 0).inputs i := by
  simp only [Dag.inputs, toDag, h.2 i hi]

theorem Extends.code_eq {s₁ s₂ : DagState} (hWF : s₁.WF) (h : s₁.Extends s₂) :
    ∀ i < s₁.nodes.length, (s₂.toDag 0).code i = (s₁.toDag 0).code i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hx₁ : (s₁.toDag 0).nodes[i]? = some s₁.nodes[i] := by
      simp [toDag, List.getElem?_eq_getElem hi]
    have hx₂ : (s₂.toDag 0).nodes[i]? = some s₁.nodes[i] := by
      simpa [toDag] using (h.2 i hi).trans hx₁
    have hlt : ∀ j ∈ s₁.nodes[i].children, j < i := fun j hj => hWF.lt hx₁ hj
    rw [Dag.code_of_getElem? _ hx₂ hlt, hWF.code_eq hx₁]
    exact DagNode.eval_congr _ fun j hj =>
      ih j (hlt j hj) (lt_trans (hlt j hj) hi)

theorem Extends.has {s₁ s₂ : DagState} (hWF : s₁.WF) (h : s₁.Extends s₂)
    {i n m : ℕ} {C : Circuit signature n m} (hC : s₁.Has i C) : s₂.Has i C :=
  ⟨lt_of_lt_of_le hC.1 h.1, (h.inputs_eq hC.1).trans hC.2.1,
    ⟨by
      change s₂.nodes[i]?.map DagNode.inputs = some n
      rw [h.getElem?_eq hC.1]
      exact hC.2.2.inputs, (h.code_eq hWF i hC.1).trans hC.2.2.code⟩⟩

theorem code_toDag_congr (s : DagState) (r₁ r₂ i : ℕ) :
    (s.toDag r₁).code i = (s.toDag r₂).code i := by
  simp only [Dag.code, ← Dag.getD_table, AugDag.table_eq_foldl, toDag]

theorem toDag_wf {s : DagState} (h : s.Valid) (r : ℕ) : (s.toDag r).ChildrenEarlier := h.1

theorem toDag_wiresBounded {s : DagState} (h : s.Valid) (r : ℕ) : (s.toDag r).WiresBounded := by
  have hcode : ∀ i, (s.toDag r).code i = (s.toDag 0).code i := code_toDag_congr s r 0
  have hin : ∀ i, (s.toDag r).inputs i = (s.toDag 0).inputs i := fun _ => rfl
  obtain ⟨⟨h2, h3, h4, h5, hE, hJ⟩, h1, h6, h6', h7, h8⟩ := h.2
  refine ⟨⟨fun i n d c hx => by rw [hin, hin, hcode]; exact h2 i n d c hx,
    fun i n c d hx => by rw [hin, hin]; exact h3 i n c d hx,
    fun i n k c hx => by rw [hin]; exact h4 i n k c hx,
    fun i n p a b hx => by rw [hin, hin]; exact h5 i n p a b hx,
    fun i n op unit fam hx => by rw [hin]; exact hE i n op unit fam hx,
    fun i n op unit k fam hx hk => by rw [hin, hcode]; exact hJ i n op unit k fam hx hk⟩,
    fun i => by rw [hin, hcode]; exact h1 i, h6,
    fun i n op unit fam hx => by rw [hin, hcode]; exact h6' i n op unit fam hx, h7, h8⟩

theorem toDag_realizes {s : DagState} {i n m : ℕ} {C : Circuit signature n m}
    (h : s.Has i C) (r : ℕ) : (s.toDag r).Realizes i C := by
  exact ⟨h.2.2.inputs, (code_toDag_congr s r 0 i).trans h.2.2.code⟩

/-! ### Generic `push` preservation of `WF` and `WiresBounded` -/

theorem push_wf {s : DagState} (hWF : s.WF) {x : AugNode}
    (hch : ∀ j ∈ x.children, j < s.nodes.length) : (s.push x).1.WF := by
  intro i hi j hj
  have hi' : i < (s.nodes ++ [x]).length := hi
  have hj' : j ∈ (s.nodes ++ [x])[i].children := hj
  by_cases hilt : i < s.nodes.length
  · rw [List.getElem_append_left hilt] at hj'
    exact hWF i hilt j hj'
  · have hlen : (s.nodes ++ [x]).length = s.nodes.length + 1 := by simp
    have hieq : i = s.nodes.length := by omega
    subst hieq
    have hget : (s.nodes ++ [x])[s.nodes.length] = x := by simp
    rw [hget] at hj'
    exact hch j hj'

private theorem push_code_self {s : DagState} (hWF : s.WF) {x : AugNode}
    (hch : ∀ j ∈ x.children, j < s.nodes.length) :
    ((s.push x).1.toDag 0).code (s.push x).2 = x.eval (s.toDag 0).code := by
  have hWF' := push_wf hWF hch
  rw [hWF'.code_eq (push_getElem?_self s x)]
  exact DagNode.eval_congr x fun j hj => (push_extends s x).code_eq hWF j (hch j hj)

private theorem push_inputs_self (s : DagState) (x : AugNode) :
    ((s.push x).1.toDag 0).inputs (s.push x).2 = x.inputs := by
  simp [Dag.inputs, toDag, push]

private theorem push_wiresBounded_aux {s : DagState} (hV : s.Valid) {x : AugNode}
    (hch : ∀ j ∈ x.children, j < s.nodes.length)
    (hCB : CodeBounded x.inputs (x.eval (s.toDag 0).code))
    (hComp : ∀ n d c, x = .comp n d c →
      (s.toDag 0).inputs c = n ∧ (s.toDag 0).inputs d = ((s.toDag 0).code c).2.length)
    (hApp : ∀ n c d, x = .append n c d → (s.toDag 0).inputs c = n ∧ (s.toDag 0).inputs d = n)
    (hRep : ∀ n k c, x = .replicate n k c → (s.toDag 0).inputs c = n)
    (hPar : ∀ n p a b, x = .parallel n p a b →
      (s.toDag 0).inputs a = n ∧ (s.toDag 0).inputs b = p)
    (hBal : ∀ n op unit k fam, x = .balanced n op unit k fam →
      (s.toDag 0).inputs unit = n ∧
        (s.toDag 0).inputs op = ((s.toDag 0).code op).2.length + ((s.toDag 0).code op).2.length ∧
        (∀ t < k, CodeBounded n (DagCodeFamily.member fam t) ∧
          (DagCodeFamily.member fam t).2.length = ((s.toDag 0).code op).2.length))
    (hPi : ∀ n k fam, x = .pi n k fam → ∀ t < k, CodeBounded n (DagCodeFamily.member fam t))
    (hSub : ∀ n m ρ, x = .subst n m ρ → ∀ o < m, ∀ p, DagSubstMap.subst ρ o = .inl p → p < n) :
    (s.push x).1.WiresBounded := by
  have hext := push_extends s x
  have hWF := hV.1
  obtain ⟨⟨oldComp, oldApp, oldRep, oldPar, oldEmpty, oldJoin⟩, oldCode, oldBal, oldSingle, oldPi,
    oldSub⟩ := hV.2
  have hget_lt : ∀ i, i < s.nodes.length →
      ((s.push x).1.toDag 0).nodes[i]? = (s.toDag 0).nodes[i]? :=
    fun i hi => hext.2 i hi
  have hget_gt : ∀ i, s.nodes.length < i → ((s.push x).1.toDag 0).nodes[i]? = none := by
    intro i hi
    rw [List.getElem?_eq_none]
    simp only [toDag, push, List.length_append, List.length_singleton]
    omega
  -- A successful lookup is either old or the new node. In both cases all its
  -- children lie in the old DAG, where their input widths and codes are known.
  have lookup {i : ℕ} {y : AugNode} (hy : ((s.push x).1.toDag 0).nodes[i]? = some y) :
      (∀ j ∈ y.children, j < s.nodes.length) ∧
        ((s.toDag 0).nodes[i]? = some y ∨ x = y) := by
    rcases lt_trichotomy i s.nodes.length with hlt | rfl | hgt
    · rw [hget_lt i hlt] at hy
      exact ⟨fun _ hj => lt_trans (hWF.lt hy hj) hlt, .inl hy⟩
    · have heq : x = y := Option.some.inj ((push_getElem?_self s x).symm.trans hy)
      exact ⟨heq ▸ hch, .inr heq⟩
    · rw [hget_gt i hgt] at hy
      cases hy
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i n d c hx
    obtain ⟨hlt, h⟩ := lookup hx
    have hc := hlt c (by simp [DagNode.children])
    have hd := hlt d (by simp [DagNode.children])
    rw [hext.inputs_eq hc, hext.inputs_eq hd, hext.code_eq hWF c hc]
    exact h.elim (oldComp i n d c) (hComp n d c)
  · intro i n c d hx
    obtain ⟨hlt, h⟩ := lookup hx
    have hc := hlt c (by simp [DagNode.children])
    have hd := hlt d (by simp [DagNode.children])
    rw [hext.inputs_eq hc, hext.inputs_eq hd]
    exact h.elim (oldApp i n c d) (hApp n c d)
  · intro i n k c hx
    obtain ⟨hlt, h⟩ := lookup hx
    rw [hext.inputs_eq (hlt c (by simp [DagNode.children]))]
    exact h.elim (oldRep i n k c) (hRep n k c)
  · intro i n p a b hx
    obtain ⟨hlt, h⟩ := lookup hx
    have ha := hlt a (by simp [DagNode.children])
    have hb := hlt b (by simp [DagNode.children])
    rw [hext.inputs_eq ha, hext.inputs_eq hb]
    exact h.elim (oldPar i n p a b) (hPar n p a b)
  · intro i n op unit fam hx
    obtain ⟨hlt, h⟩ := lookup hx
    rw [hext.inputs_eq (hlt unit (by simp [DagNode.children]))]
    exact h.elim (oldEmpty i n op unit fam) fun e => (hBal n op unit 0 fam e).1
  · intro i n op unit k fam hx hk
    obtain ⟨hlt, h⟩ := lookup hx
    have hop := hlt op (by simp [DagNode.children])
    rw [hext.inputs_eq hop, hext.code_eq hWF op hop]
    exact h.elim (fun e => oldJoin i n op unit k fam e hk) fun e =>
      ⟨(hBal n op unit k fam e).2.1, fun t ht => ((hBal n op unit k fam e).2.2 t ht).2⟩
  · intro i
    rcases lt_trichotomy i s.nodes.length with hlt | rfl | hgt
    · rw [hext.inputs_eq hlt, hext.code_eq hWF i hlt]; exact oldCode i
    · rw [← push_index s x, push_inputs_self, push_code_self hWF hch]; exact hCB
    · rw [Dag.code_of_getElem?_eq_none _ (hget_gt i hgt)]
      exact ⟨fun _ h => by simp [argWires] at h, fun _ h => by simp at h⟩
  · intro i n op unit k fam hx
    exact (lookup hx).2.elim (oldBal i n op unit k fam) fun e t ht =>
      ((hBal n op unit k fam e).2.2 t ht).1
  · intro i n op unit fam hx
    obtain ⟨hlt, h⟩ := lookup hx
    have hop := hlt op (by simp [DagNode.children])
    rw [hext.inputs_eq hop, hext.code_eq hWF op hop]
    exact h.elim (oldSingle i n op unit fam) fun e =>
      ⟨(hBal n op unit 1 fam e).2.1, ((hBal n op unit 1 fam e).2.2 0 Nat.one_pos).2⟩
  · intro i n k fam hx
    exact (lookup hx).2.elim (oldPi i n k fam) (hPi n k fam)
  · intro i n m ρ hx
    exact (lookup hx).2.elim (oldSub i n m ρ) (hSub n m ρ)

/-! ### Typed node-pushing lemmas (preserving `Valid` and producing `Has`) -/

/-- A realization supplies the code bound. Each constructor only needs its own
child and wire compatibility checks. -/
private theorem push_of_realizes {s : DagState} (hV : s.Valid) {x : AugNode} {m : ℕ}
    {C : Circuit signature x.inputs m}
    (hch : ∀ j ∈ x.children, j < s.nodes.length)
    (hR : ((s.push x).1.toDag 0).Realizes (s.push x).2 C)
    (wires : CodeBounded x.inputs (x.eval (s.toDag 0).code) → (s.push x).1.WiresBounded) :
    (s.push x).1.Valid ∧ (s.push x).1.Has (s.push x).2 C := by
  refine ⟨⟨push_wf hV.1 hch, wires ?_⟩, push_lt s _, push_inputs_self s _, hR⟩
  rw [← push_code_self hV.1 hch, hR.code]
  exact codeBounded_circuit _

theorem push_leaf {s : DagState} (hV : s.Valid) {n m : ℕ} (C : Circuit signature n m) :
    let res := s.push (.leaf n C.code)
    res.1.Valid ∧ res.1.Has res.2 C := by
  have hch : ∀ j ∈ (DagNode.leaf n C.code : AugNode).children, j < s.nodes.length := by
    simp [DagNode.children]
  refine push_of_realizes hV hch (Dag.realizes_leaf (push_getElem?_self s _)) ?_
  intro hCB
  apply push_wiresBounded_aux hV hch hCB <;> simp

theorem push_wire_of_realizes {s : DagState} (hV : s.Valid) {n m : ℕ} (f : WireExpr)
    (C : Circuit signature n m)
    (hR : ((s.push (.wire n m f)).1.toDag 0).Realizes (s.push (.wire n m f)).2 C) :
    let res := s.push (.wire n m f)
    res.1.Valid ∧ res.1.Has res.2 C := by
  have hch : ∀ j ∈ (DagNode.wire n m f : AugNode).children, j < s.nodes.length := by
    simp [DagNode.children]
  refine push_of_realizes hV hch hR ?_
  intro hCB
  apply push_wiresBounded_aux hV hch hCB <;> simp

theorem push_wire {s : DagState} (hV : s.Valid) {n m : ℕ} (f : WireExpr) (g : Fin m → Fin n)
    (hg : ∀ i : Fin m, f.eval i.val = (g i).val) :
    let res := s.push (.wire n m f)
    res.1.Valid ∧ res.1.Has res.2 (Circuit.wiring signature g) := by
  exact push_wire_of_realizes hV f _ (Dag.realizes_wiring g (push_getElem?_self s _) hg)

theorem push_id {s : DagState} (hV : s.Valid) (n : ℕ) :
    let res := s.push (.wire n n WireExpr.idE)
    res.1.Valid ∧ res.1.Has res.2 (Circuit.id signature n) := by
  have h := push_wire hV WireExpr.idE (id : Fin n → Fin n) (fun i => by simp)
  simpa only [Circuit.id] using h

theorem push_subst_of_realizes {s : DagState} (hV : s.Valid) {n m : ℕ} (ρ : SubstExpr)
    (C : Circuit signature n m)
    (hR : ((s.push (.subst n m ρ)).1.toDag 0).Realizes (s.push (.subst n m ρ)).2 C)
    (hinl : ∀ o < m, ∀ p, ρ.eval o = .inl p → p < n) :
    let res := s.push (.subst n m ρ)
    res.1.Valid ∧ res.1.Has res.2 C := by
  have hch : ∀ j ∈ (DagNode.subst n m ρ : AugNode).children, j < s.nodes.length := by
    simp [DagNode.children]
  refine push_of_realizes hV hch hR ?_
  intro hCB
  apply push_wiresBounded_aux hV hch hCB
  case hSub =>
    intro _ _ _ heq
    cases heq
    exact hinl
  all_goals simp

theorem push_subst {s : DagState} (hV : s.Valid) {n m : ℕ} (ρ : SubstExpr)
    (σ : Fin m → Fin n ⊕ Bool) (hσ : ∀ i : Fin m, ρ.eval i.val = (σ i).map Fin.val id) :
    let res := s.push (.subst n m ρ)
    res.1.Valid ∧ res.1.Has res.2 (substituteCircuit σ) := by
  refine push_subst_of_realizes hV ρ _ (Dag.realizes_subst σ (push_getElem?_self s _) hσ) ?_
  intro o ho p hp
  have h := hσ ⟨o, ho⟩
  rw [hp] at h
  cases hs : σ ⟨o, ho⟩ with
  | inl q =>
    simp only [hs, Sum.map_inl, Sum.inl.injEq] at h
    exact h ▸ q.isLt
  | inr b => simp [hs] at h

theorem push_propagate {s : DagState} (hV : s.Valid) (count : ℕ) :
    let res := s.push (.propagate count)
    res.1.Valid ∧ res.1.Has res.2 (propagateCircuit count) := by
  have hch : ∀ j ∈ (DagNode.propagate count : AugNode).children, j < s.nodes.length := by
    simp [DagNode.children]
  refine push_of_realizes hV hch
    (Dag.realizes_propagate (push_getElem?_self s _)) ?_
  intro hCB
  apply push_wiresBounded_aux hV hch hCB <;> simp

theorem push_comp {s : DagState} (hV : s.Valid) {n m p c d : ℕ}
    {C₁ : Circuit signature n m} {C₂ : Circuit signature m p}
    (hc : s.Has c C₁) (hd : s.Has d C₂) :
    let res := s.push (.comp n d c)
    res.1.Valid ∧ res.1.Has res.2 (C₂.comp C₁) := by
  have hch : ∀ j ∈ (DagNode.comp n d c : AugNode).children, j < s.nodes.length := by
    simp [DagNode.children, hd.1, hc.1]
  have hext := push_extends s (.comp n d c)
  refine push_of_realizes hV hch
    (Dag.realizes_comp (push_getElem?_self s _) hd.1 hc.1
      (hext.has hV.1 hd).2.2 (hext.has hV.1 hc).2.2) ?_
  intro hCB
  apply push_wiresBounded_aux hV hch hCB <;>
    simp [hc.2.1, hd.2.1, hc.2.2.code, Circuit.code]

theorem push_append {s : DagState} (hV : s.Valid) {n m p c d : ℕ}
    {C₁ : Circuit signature n m} {C₂ : Circuit signature n p}
    (hc : s.Has c C₁) (hd : s.Has d C₂) :
    let res := s.push (.append n c d)
    res.1.Valid ∧ res.1.Has res.2 (C₁.append C₂) := by
  have hch : ∀ j ∈ (DagNode.append n c d : AugNode).children, j < s.nodes.length := by
    simp [DagNode.children, hc.1, hd.1]
  have hext := push_extends s (.append n c d)
  refine push_of_realizes hV hch
    (Dag.realizes_append (push_getElem?_self s _) hc.1 hd.1
      (hext.has hV.1 hc).2.2 (hext.has hV.1 hd).2.2) ?_
  intro hCB
  apply push_wiresBounded_aux hV hch hCB <;>
    simp [hc.2.1, hd.2.1]

theorem push_replicate {s : DagState} (hV : s.Valid) {n m c : ℕ} (k : ℕ)
    {C : Circuit signature n m} (hc : s.Has c C) :
    let res := s.push (.replicate n k c)
    res.1.Valid ∧ res.1.Has res.2 (C.replicate k) := by
  have hch : ∀ j ∈ (DagNode.replicate n k c : AugNode).children, j < s.nodes.length := by
    simp [DagNode.children, hc.1]
  have hext := push_extends s (.replicate n k c)
  refine push_of_realizes hV hch
    (Dag.realizes_replicate (push_getElem?_self s _) hc.1
      (hext.has hV.1 hc).2.2) ?_
  intro hCB
  apply push_wiresBounded_aux hV hch hCB <;>
    simp [hc.2.1]

theorem push_parallel {s : DagState} (hV : s.Valid) {n m p q a b : ℕ}
    {A : Circuit signature n m} {B : Circuit signature p q}
    (ha : s.Has a A) (hb : s.Has b B) :
    let res := s.push (.parallel n p a b)
    res.1.Valid ∧ res.1.Has res.2 (A.parallel B) := by
  have hch : ∀ j ∈ (DagNode.parallel n p a b : AugNode).children, j < s.nodes.length := by
    simp [DagNode.children, ha.1, hb.1]
  have hext := push_extends s (.parallel n p a b)
  refine push_of_realizes hV hch
    (Dag.realizes_parallel (push_getElem?_self s _) ha.1 hb.1
      (hext.has hV.1 ha).2.2 (hext.has hV.1 hb).2.2) ?_
  intro hCB
  apply push_wiresBounded_aux hV hch hCB <;>
    simp [ha.2.1, hb.2.1]

theorem push_pi {s : DagState} (hV : s.Valid) {n k : ℕ} (fam : AugFamily)
    (cs : Fin k → Circuit signature n 1)
    (hc : ∀ t : Fin k, DagCodeFamily.member fam t.val = (cs t).code) :
    let res := s.push (.pi n k fam)
    res.1.Valid ∧ res.1.Has res.2 (Circuit.pi cs) := by
  have hch : ∀ j ∈ (DagNode.pi n k fam : AugNode).children, j < s.nodes.length := by
    simp [DagNode.children]
  refine push_of_realizes hV hch
    (Dag.realizes_pi cs (push_getElem?_self s _) hc) ?_
  intro hCB
  apply push_wiresBounded_aux hV hch hCB
  case hPi =>
    intro _ _ _ heq t ht
    cases heq
    rw [hc ⟨t, ht⟩]
    exact codeBounded_circuit _
  all_goals simp

theorem push_balanced {s : DagState} (hV : s.Valid) {n r k op unit : ℕ} (fam : AugFamily)
    {opC : Circuit signature (r + r) r} {unitC : Circuit signature n r}
    (leaves : Fin k → Circuit signature n r)
    (hop : s.Has op opC) (hunit : s.Has unit unitC)
    (hc : ∀ t : Fin k, DagCodeFamily.member fam t.val = (leaves t).code) :
    let res := s.push (.balanced n op unit k fam)
    res.1.Valid ∧ res.1.Has res.2 (Circuit.balanced opC unitC (List.ofFn leaves)) := by
  have hch : ∀ j ∈ (DagNode.balanced n op unit k fam : AugNode).children, j < s.nodes.length := by
    simp [DagNode.children, hop.1, hunit.1]
  have hext := push_extends s (.balanced n op unit k fam)
  refine push_of_realizes hV hch
    (Dag.realizes_balanced leaves (push_getElem?_self s _) hop.1 hunit.1
      (hext.has hV.1 hop).2.2 (hext.has hV.1 hunit).2.2 hc) ?_
  intro hCB
  apply push_wiresBounded_aux hV hch hCB
  case hBal =>
    intro _ _ _ _ _ heq
    cases heq
    refine ⟨hunit.2.1, ?_, fun t ht => ?_⟩
    · rw [hop.2.1, hop.2.2.code]
      simp [Circuit.code]
    · rw [hc ⟨t, ht⟩, hop.2.2.code]
      exact ⟨codeBounded_circuit _, by simp [Circuit.code]⟩
  all_goals simp

/-- Reindex a `Has` along an equality of input widths. -/
theorem Has.congr_inputs {s : DagState} {i n n' m m' : ℕ}
    {C : Circuit signature n m} {C' : Circuit signature n' m'}
    (h : s.Has i C) (hn : n = n') (hcode : C.code = C'.code) : s.Has i C' :=
  ⟨h.1, h.2.1.trans hn, ⟨h.2.2.inputs.trans (congrArg some hn), h.2.2.code.trans hcode⟩⟩

end DagState

end Cslib.WordRAM.RegisterTrace.Compiler
