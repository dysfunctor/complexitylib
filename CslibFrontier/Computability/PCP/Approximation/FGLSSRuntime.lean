/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.FGLSS
public import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.PCP.Approximation.AssignmentConsistency
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime

/-!
# Constructing the FGLSS graph on a native multi-tape machine

The construction enumerates the verifier's random strings and the answer strings for each
resulting query list. It retains the accepting self-consistent views and tests pairs for
conflicts, using binary query addresses throughout. The resulting edge-list graph is isomorphic
to `PCPVerifier.fglssGraph`.

This is the running-time step toward [Goldreich, Exercise 9.18][Goldreich2007DraftR5]
(`r5.pdf`, PDF pp. 67–68, printed pp. 449–450). The source permits adaptive queries. Here the
queries depend only on the input and the coins, and each answer string has the length of its
query list. Adding one to the encoded input length accounts for the empty word.

## Main results

* `Cslib.Complexity.PCPVerifier.fglssGraphIso`: the explicit edge list realizes the FGLSS graph.
* `Cslib.Complexity.PCPVerifier.computableInO_fglssEdgeList`: the native machine certificate.
* `Cslib.Complexity.PCPVerifier.computableInPolyTime_fglssEdgeList`: polynomial-time construction
  under logarithmic randomness and a constant query bound.
-/

public section

namespace Cslib.Complexity.PCPVerifier

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool} (V : PCPVerifier α)

private abbrev encWords := encList encBits
private abbrev encView := encProd encBits encBits

private def label (word : List Bool × List Bool) : ℕ :=
  ofBits (encView word ++ [true])

private theorem label_injective : Function.Injective label := fun _ _ h => by
  have hbits (w) : (label w).bits = encView w ++ [true] := by simp [label, bits_ofBits]
  exact encView.injective
    (List.append_inj_left' (by simpa only [hbits] using congrArg Nat.bits h) rfl)

private def assigned (a : α) (word : List Bool × List Bool) : List (ℕ × Bool) :=
  (V.queries (a, word.1)).zip word.2

private def keep (a : α) (word : List Bool × List Bool) : Bool :=
  V.verdict ⟨a, word.1, word.2⟩ &&
    SAT.consistentLits (V.assigned a word) (V.assigned a word)

-- The cap makes this stage polynomial in its explicit input. The caller chooses a budget
-- whose logarithm bounds the length of every query list.
private def viewsForRandom (a : α) (budget : ℕ) (ρ : List Bool) :
    List (List Bool × List Bool) :=
  ((BitString.enumList (min (V.queries (a, ρ)).length (Nat.log 2 budget))).map
    (fun bits => (ρ, bits))).filter (V.keep a)

private def viewsFrom (a : α) (randoms : List (List Bool)) (budget : ℕ) :
    List (List Bool × List Bool) :=
  randoms.flatMap (V.viewsForRandom a budget)

private def graphFrom (a : α) (views : List (List Bool × List Bool)) : Graph :=
  ⟨views.map label, views.flatMap fun u =>
    (views.filter fun v => !SAT.consistentLits (V.assigned a u) (V.assigned a v)).map
      fun v => (label u, label v)⟩

private def queryWidth (a : α) (randoms : List (List Bool)) : ℕ :=
  (randoms.map fun ρ => (V.queries (a, ρ)).length).foldl max 0

private theorem queryWidth_le (a : α) (randoms : List (List Bool)) {q : ℕ}
    (h : ∀ ρ ∈ randoms, (V.queries (a, ρ)).length ≤ q) :
    V.queryWidth a randoms ≤ q := by
  unfold queryWidth
  cases he : randoms.map (fun ρ => (V.queries (a, ρ)).length) with
  | nil => simp
  | cons n ns =>
    rw [List.foldl_max_eq_max (by simp), zero_max, List.max_le_iff]
    intro m hm
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp (he ▸ hm)
    exact h ρ hρ

private theorem length_queries_le_queryWidth (a : α) {randoms : List (List Bool)}
    {ρ : List Bool} (hρ : ρ ∈ randoms) : (V.queries (a, ρ)).length ≤ V.queryWidth a randoms := by
  have hm : (V.queries (a, ρ)).length ∈
      randoms.map (fun w => (V.queries (a, w)).length) := List.mem_map_of_mem hρ
  simpa [queryWidth, List.foldl_max_eq_max (List.ne_nil_of_mem hm)] using List.le_max_of_mem hm

/-- The edge-list realization of `fglssGraph`. A vertex label is the binary number obtained
by appending a high-order one to the framed pair of random and answer strings.
Each conflict is emitted in both orientations. -/
def fglssEdgeList (a : α) : Graph :=
  let randoms := BitString.enumList (V.coins a)
  V.graphFrom a (V.viewsFrom a randoms (2 ^ V.queryWidth a randoms))

private theorem consistent_assigned_iff {a : α} (u v : V.View a) :
    SAT.consistentLits (V.assigned a (List.ofFn u.random, List.ofFn u.answers))
      (V.assigned a (List.ofFn v.random, List.ofFn v.answers)) = true ↔ u.Consistent v := by
  rw [SAT.consistentLits_eq_true_iff]
  simp only [assigned, List.forall_mem_iff_getElem, List.length_zip, List.length_ofFn,
    min_self, List.getElem_zip, List.getElem_ofFn, View.Consistent]
  exact ⟨fun h i j => h i i.isLt j j.isLt, fun h i hi j hj => h ⟨i, hi⟩ ⟨j, hj⟩⟩

private def viewWords {a : α} (u : V.View a) : List Bool × List Bool :=
  (List.ofFn u.random, List.ofFn u.answers)

private theorem viewWords_injective (a : α) : Function.Injective (V.viewWords (a := a)) := by
  rintro ⟨u, x⟩ ⟨v, y⟩ h
  obtain rfl := List.ofFn_injective (congrArg Prod.fst h)
  obtain rfl := List.ofFn_injective (congrArg Prod.snd h)
  rfl

private theorem mem_viewsFrom_iff (a : α) (word : List Bool × List Bool) :
    word ∈ V.viewsFrom a (BitString.enumList (V.coins a))
      (2 ^ V.queryWidth a (BitString.enumList (V.coins a))) ↔
      ∃ u : V.View a, V.IsFGLSSVertex a u ∧ V.viewWords u = word := by
  rcases word with ⟨ρ, bits⟩
  have hwidth (hρ : ρ.length = V.coins a) :
      min (V.queries (a, ρ)).length
        (Nat.log 2 (2 ^ V.queryWidth a (BitString.enumList (V.coins a)))) =
        (V.queries (a, ρ)).length := by
    rw [Nat.log_pow (by decide)]
    exact min_eq_left (V.length_queries_le_queryWidth a (BitString.mem_enumList.mpr hρ))
  constructor
  · intro hm
    obtain ⟨w, hw, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨⟨bs, hbs, he⟩, hk⟩ := (List.mem_filter.mp hm).imp_left List.mem_map.mp
    rcases Prod.mk.inj he with ⟨rfl, rfl⟩
    have hρ := BitString.mem_enumList.mp hw
    have hb := BitString.mem_enumList.mp hbs
    rw [hwidth hρ] at hb
    have hr : List.ofFn (fun i : Fin (V.coins a) => w[i.val]'(hρ.symm ▸ i.isLt)) = w :=
      List.ext_getElem (by simp [hρ]) (by simp)
    let u : V.View a := ⟨fun i => w[i.val]'(hρ.symm ▸ i.isLt),
      fun i => bs[i.val]'(by simpa only [hr, ← hb] using i.isLt)⟩
    have huv : V.viewWords u = (w, bs) :=
      Prod.ext hr (List.ext_getElem (by simp [viewWords, u, hr, hb]) (by simp [viewWords, u]))
    obtain ⟨haccepts, hconsistent⟩ := Bool.and_eq_true_iff.mp (huv ▸ hk : V.keep a (V.viewWords u))
    exact ⟨u, ⟨haccepts, (V.consistent_assigned_iff u u).mp hconsistent⟩, huv⟩
  · rintro ⟨u, hu, h⟩
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    refine List.mem_flatMap.mpr ⟨_, BitString.mem_enumList.mpr List.length_ofFn,
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, BitString.mem_enumList.mpr ?_, rfl⟩, ?_⟩⟩
    · rw [hwidth List.length_ofFn, List.length_ofFn]
    · exact Bool.and_eq_true_iff.mpr ⟨hu.accepts, (V.consistent_assigned_iff u u).mpr hu.consistent⟩

private def fglssVertexMap (a : α) (u : {v : V.View a // V.IsFGLSSVertex a v}) :
    {n // n ∈ (V.fglssEdgeList a).vertices} :=
  ⟨label (V.viewWords u.val),
    List.mem_map_of_mem ((V.mem_viewsFrom_iff a _).mpr ⟨u.val, u.property, rfl⟩)⟩

private theorem fglssVertexMap_adj_iff (a : α)
    (u v : {v : V.View a // V.IsFGLSSVertex a v}) :
    (V.fglssEdgeList a).induced.Adj (V.fglssVertexMap a u) (V.fglssVertexMap a v) ↔
      (V.fglssGraph a).Adj u v := by
  have hl (x : {v : V.View a // V.IsFGLSSVertex a v}) :=
    (V.mem_viewsFrom_iff a _).mpr ⟨x.val, x.property, rfl⟩
  have edge (x y : {v : V.View a // V.IsFGLSSVertex a v}) :
      ((V.fglssVertexMap a x).val, (V.fglssVertexMap a y).val) ∈ (V.fglssEdgeList a).edges ↔
        ¬x.val.Consistent y.val := by
    simp only [fglssVertexMap, fglssEdgeList, graphFrom, List.mem_flatMap, List.mem_filter,
      List.mem_map, Prod.mk.injEq, label_injective.eq_iff, exists_eq_right_right, hl, true_and]
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.trans (not_congr (V.consistent_assigned_iff x.val y.val))
  rw [fglssGraph_adj, Graph.induced_adj, Graph.toSimpleGraph_adj, edge u v, edge v u]
  refine ⟨fun h => h.2.elim id fun h' h => h' h.symm, fun h => ⟨?_, Or.inl h⟩⟩
  intro heq
  have huv : u = v := Subtype.ext (V.viewWords_injective a (label_injective heq))
  subst v
  exact h u.property.consistent

/-- The edge-list realization has exactly the vertices and edges of the mathematical FGLSS
graph, up to relabeling. -/
noncomputable def fglssGraphIso (a : α) : V.fglssGraph a ≃g (V.fglssEdgeList a).induced :=
  let he : Function.Bijective (V.fglssVertexMap a) :=
    ⟨fun _ _ h => Subtype.ext (V.viewWords_injective a (label_injective (congrArg Subtype.val h))),
     fun ⟨n, hn⟩ => by
       obtain ⟨word, hw, rfl⟩ := List.mem_map.mp hn
       obtain ⟨u, hu, rfl⟩ := (V.mem_viewsFrom_iff a _).mp hw
       exact ⟨⟨u, hu⟩, rfl⟩⟩
  ⟨Equiv.ofBijective (V.fglssVertexMap a) he, fglssVertexMap_adj_iff (V := V) a _ _⟩

private theorem nativePostprocess {β γ : Type} {encIn : α ↪ List Bool}
    {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool} {size T S : α → ℕ}
    {f : α → β} {g : β → γ}
    (hf : ComputableInOWithOutput f encIn encMid T S) (hT : PolyBounded size T)
      (hS : PolyBounded size S)
    (hg : ComputableInPolyTime g encMid encOut) :
    ∃ T' S', PolyBounded size T' ∧ PolyBounded size S' ∧
      ComputableInOWithOutput (fun a => g (f a)) encIn encOut T' S' := by
  obtain ⟨c, hc⟩ := hf.length_le
  have hl : PolyBounded size (fun a => (encMid (f a)).length) :=
    ((PolyBounded.const c).mul (hS.add (.const 1))).mono hc
  obtain ⟨Tg, Sg, hTg, hSg, hg⟩ := hg.exists_computableInO
  exact ⟨_, _, hT.add (hTg.comp hl), hS.add (hSg.comp hl), hg.comp hf⟩

private theorem nativeTwoPow {encIn : α ↪ List Bool} {size T S width : α → ℕ}
    (h : ComputableInOWithOutput width encIn encUnary T S) (hT : PolyBounded size T)
    (hS : PolyBounded size S) (hw : PolyBounded size (fun a => 2 ^ width a)) :
    ∃ T' S', PolyBounded size T' ∧ PolyBounded size S' ∧
      ComputableInOWithOutput (fun a => 2 ^ width a) encIn encUnary T' S' := by
  refine ⟨_, _, hT.add ?_, hS.add hw, ComputableInOWithOutput.unary_two_pow.comp h⟩
  exact (hw.mul hw).mono fun a =>
    Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := width a))

private theorem polyEnumFromBudget :
    ComputableInPolyTime (fun n => BitString.enumList (Nat.log 2 n)) encUnary encWords :=
  bitsEnumList_of_polyBounded ComputableInPolyTime.unary_log_two <|
    (PolyBounded.self.add (.const 1)).mono fun n => by simpa using Nat.pow_log_le_add_one 2 n

private theorem polyQueryWidth (hV : V.PolyTime enc) :
    ComputableInPolyTime (fun p : α × List (List Bool) => V.queryWidth p.1 p.2)
      (encProd enc encWords) encUnary :=
  (unary_foldl_max 0).comp (by polytime)

private theorem polyGraphFrom (hV : V.PolyTime enc) :
    ComputableInPolyTime (fun p : (α × List (List Bool)) × ℕ =>
      V.graphFrom p.1.1 (V.viewsFrom p.1.1 p.1.2 p.2))
      (encProd (encProd enc encWords) encUnary) encGraph := by
  have hlabel : ComputableInPolyTime label encView encNat :=
    ComputableInPolyTime.bitsToNat.comp (bitsAppend (of_eq fun _ => rfl) (const [true]))
  have hassigned : ComputableInPolyTime (fun p : α × (List Bool × List Bool) =>
      V.assigned p.1 p.2) (encProd enc encView) (encList (encProd encNat encBool)) := by
    have := (bits_encList_polyTime encBool).1
    polytime [assigned]
  have hkeep : ComputableInPolyTime (fun p : α × (List Bool × List Bool) => V.keep p.1 p.2)
      (encProd enc encView) encBool := by
    have := SAT.computableInPolyTime_consistentLits
    polytime [keep]
  have hrow : ComputableInPolyTime (fun p : (α × ℕ) × List Bool =>
      V.viewsForRandom p.1.1 p.1.2 p.2)
      (encProd (encProd enc encUnary) encBits) (encList encView) := by
    have henum : ComputableInPolyTime
        (fun p : (α × ℕ) × List Bool =>
          BitString.enumList (min (V.queries (p.1.1, p.2)).length (Nat.log 2 p.1.2)))
        (encProd (encProd enc encUnary) encBits) (encList encBits) :=
      bitsEnumList_of_polyBounded (by polytime) (by growth_poly)
    polytime [viewsForRandom]
  have hviews : ComputableInPolyTime (fun p : (α × List (List Bool)) × ℕ =>
      V.viewsFrom p.1.1 p.1.2 p.2)
      (encProd (encProd enc encWords) encUnary) (encList encView) := by
    unfold viewsFrom
    refine flatMapWithInput (by polytime) ?_
    exact hrow.comp (by polytime : ComputableInPolyTime
      (fun q : ((α × List (List Bool)) × ℕ) × List Bool => ((q.1.1.1, q.1.2), q.2)) _ _)
  have hgraph : ComputableInPolyTime (fun p : α × List (List Bool × List Bool) =>
      V.graphFrom p.1 p.2) (encProd enc (encList encView)) encGraph := by
    unfold graphFrom
    fun_prop
  polytime

/-- A native multi-tape machine constructs the explicit FGLSS graph. Its time and charged space
are polynomial in `2 ^ (r + q) * (n + 1)`, where `n` is the encoded instance length, `r` is the
verifier's coin count, and `q` bounds the query list lengths on valid random strings. The only
machine hypotheses are the three component certificates of `PCPVerifier.PolyTime`. -/
theorem computableInO_fglssEdgeList (hV : V.PolyTime enc) (q : ℕ → ℕ)
    (hq : ∀ a ρ, ρ.length = V.coins a → (V.queries (a, ρ)).length ≤ q (enc a).length) :
    let size := fun a => 2 ^ (V.coins a + q (enc a).length) * ((enc a).length + 1)
    ∃ T S, PolyBounded size T ∧ PolyBounded size S ∧
      ComputableInOWithOutput (V.fglssEdgeList) enc encGraph T S := by
  let size := fun a => 2 ^ (V.coins a + q (enc a).length) * ((enc a).length + 1)
  have hi : PolyBounded size (fun a => (enc a).length) := PolyBounded.self.mono fun a => by
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hr : PolyBounded size (fun a => 2 ^ V.coins a) := PolyBounded.self.mono fun a =>
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨Tc, Sc, hTc, hSc, hc⟩ := hV.coins.exists_computableInO
  obtain ⟨Tp, Sp, hTp, hSp, hp⟩ := nativeTwoPow hc (hTc.comp hi) (hSc.comp hi) hr
  obtain ⟨Tr, Sr, hTr, hSr, hrand⟩ := nativePostprocess hp hTp hSp polyEnumFromBudget
  have hrand' := hrand.of_enc_eq (encC := encWords) (g := fun a => BitString.enumList (V.coins a))
    fun a => by simp [Nat.log_pow (by decide : 1 < 2)]
  have hx := ComputableInOWithOutput.id' (encMid := enc)
  obtain ⟨Tw, Sw, hTw, hSw, hw⟩ := nativePostprocess (hx.prod hrand')
    (hi.add hTr) (hi.add hSr) (V.polyQueryWidth hV)
  have hwidth : PolyBounded size
      (fun a => 2 ^ V.queryWidth a (BitString.enumList (V.coins a))) :=
    PolyBounded.self.mono fun a =>
      (Nat.pow_le_pow_right (by decide)
        ((V.queryWidth_le a _ (fun ρ hρ => hq a ρ (BitString.mem_enumList.mp hρ))).trans
          (Nat.le_add_left _ _))).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨Ta, Sa, hTa, hSa, ha⟩ := nativeTwoPow hw hTw hSw hwidth
  obtain ⟨T, S, hT, hS, h⟩ := nativePostprocess ((hx.prod hrand').prod ha)
    ((hi.add hTr).add hTa) ((hi.add hSr).add hSa) (V.polyGraphFrom hV)
  exact ⟨T, S, hT, hS, h⟩

/-- Under a logarithmic coin bound and a constant query bound on valid random strings, the explicit
FGLSS edge-list graph is computable in polynomial time. -/
theorem computableInPolyTime_fglssEdgeList (hV : V.PolyTime enc) {c d : ℕ}
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1))
    (hq : ∀ a ρ, ρ.length = V.coins a → (V.queries (a, ρ)).length ≤ d) :
    ComputableInPolyTime V.fglssEdgeList enc encGraph := by
  let size := fun a => 2 ^ (V.coins a + d) * ((enc a).length + 1)
  have hsize : PolyBounded (fun a => (enc a).length) size := by growth_poly
  obtain ⟨T, S, hT, hS, h⟩ := V.computableInO_fglssEdgeList hV (fun _ => d) hq
  exact h.computableInPolyTime (hT.comp hsize) (hS.comp hsize)

end Cslib.Complexity.PCPVerifier
