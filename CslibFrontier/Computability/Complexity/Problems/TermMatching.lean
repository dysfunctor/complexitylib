/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.TermGraphQuery
public import CslibFrontier.Foundations.TermRewriting.TermGraph.Matching
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Circuit.Boolean.UniformDepth
import CslibFrontier.Computability.Complexity.Classes.LogSpace.EquivalenceClosure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Circuit
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Complement
import CslibFrontier.Computability.Complexity.Classes.LogSpace.ReachabilityClosure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.TruthTableClosure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange

/-!
# One-sided matching of first-order terms on DAGs

Can a substitution on the left alone make the two terms equal? For example,
`x` matches `f(x, x)` even when both sides refer to the same variable. The
reverse match fails. The two indices belong to the query. Different queries
on the same graph share its validity proof and the terms at its vertices.

## Main definitions

* `matching` and `nonmatching` contain exactly the canonical encodings of valid
  DAGs giving the indicated answer. A malformed word belongs to neither.
* `simpleMatching` and `simpleNonmatching` require that only leaves are shared.
  Both use the general encoding and check the restriction on the input graph.

## Main results

* `validWords_mem_NL` and `simpleValidWords_mem_L` check a whole query, including
  acyclicity of components disjoint from both selected vertices.
* `nonmatching_mem_NL` and `simpleNonmatching_mem_L` give the two bounds in
  [DworkKanellakisMitchell1984], Theorem 3 (p. 48).
* `simpleMatching_mem_L` gives the positive case on p. 49.
* `matching_mem_NL` gives the general positive case by NL complementation.
* `matching_mem_logspaceUniformNC_two` gives a uniform circuit bound on all
  words, measured in bits.

## Proof guide

In §5 DKM close the pair of selected vertices under corresponding children,
take the equivalence closure and close under corresponding children again.
`TermGraph.Valid.matches_iff_homogeneous` proves their Lemma 1 for a ground
target. Here `TermGraph.Valid.matches_iff` compares the images of repeated
pattern vertices directly. It also handles target variables as rigid names.

* `aligned` uses reachability on ordered pairs (Lemma 2). The graph has one
  vertex per pair of rows, even when the unfolded terms are exponentially large.
* On simple graphs, `reflTransGen_mem_L_of_unique_predecessor` uses the same
  predecessor property as DKM. It reduces directed reachability to one
  undirected connectivity query in place of their depth-first enumeration.
* `acyclic` runs the path test on diagonal pairs over the entire table.
  `matchesByPaths` compares corresponding labels and checks that all targets
  paired with the same pattern vertex agree along their common paths.
* `classify` combines these checks. We use closure of NL under complement
  and the multitape and circuit bounds. DKM use RAM conventions in §2.3.

## References

* [*On the Sequential Nature of Unification*][DworkKanellakisMitchell1984],
  §§2.1–2.3 and 5, pp. 37–40 and 46–49.
-/

public section

open Turing.MultiTapeTM Cslib.TermRewriting
open Turing.MultiTapeTM.ComputableInLogSpace

namespace Cslib.Complexity.TermMatching

open TermGraphQuery

/-- Canonical words encoding valid DAGs in which the pattern matches the target. -/
@[expose] def matching : Set (List Bool) :=
  encInstance '' {p | p.InBounds ∧ ∃ h : p.graph.Valid, h.Matches p.lhs p.rhs}

/-- Valid DAGs that do not match. Malformed words are in neither decision language. -/
@[expose] def nonmatching : Set (List Bool) :=
  encInstance '' {p | p.InBounds ∧ ∃ h : p.graph.Valid, ¬h.Matches p.lhs p.rhs}

/-- Matching with sharing confined to leaves. -/
@[expose] def simpleMatching : Set (List Bool) :=
  encInstance '' {p | p.InBounds ∧ p.graph.Simple ∧
    ∃ h : p.graph.Valid, h.Matches p.lhs p.rhs}

/-- Nonmatching with sharing confined to leaves. -/
@[expose] def simpleNonmatching : Set (List Bool) :=
  encInstance '' {p | p.InBounds ∧ p.graph.Simple ∧
    ∃ h : p.graph.Valid, ¬h.Matches p.lhs p.rhs}

/-! ### Bounded tests

The parameter `det` selects L on simple graphs or NL on general graphs.
`Checks det e ok p` supplies a language that decides `p` whenever `ok` holds.
For example, the simple path test relies on uniqueness of predecessors.
`andThen` discharges that condition using an earlier check. At the outermost
level `ok` is `True`, so the bound covers every input. -/

private def spaceClass (det : Bool) {α : Type} (e : α ↪ List Bool) : Set (Set α) :=
  if det then L e else NL e

private def Checks (det : Bool) {α : Type} (e : α ↪ List Bool) (ok p : α → Prop) : Prop :=
  ∃ A ∈ spaceClass det e, ∀ a, ok a → (a ∈ A ↔ p a)

namespace Checks

variable {det : Bool} {α β : Type} {e : α ↪ List Bool} {e' : β ↪ List Bool}
  {ok p q : α → Prop} {r : α → ℕ}

private theorem of_L (h : {a | p a} ∈ L e) : Checks det e ok p := by
  refine ⟨{a | p a}, ?_, fun _ _ => Iff.rfl⟩
  cases det
  · exact L_subset_NL h
  · exact h

private theorem dec [∀ a, Decidable (p a)]
    (h : ComputableInLogSpace (fun a => decide (p a)) e encBool) : Checks det e ok p :=
  of_L ⟨_, h, fun _ => (decide_eq_true_iff).symm⟩

private theorem finish (h : Checks det e (fun _ => True) p) : {a | p a} ∈ spaceClass det e := by
  obtain ⟨A, hA, spec⟩ := h
  rwa [show {a | p a} = A from Set.ext fun a => (spec a trivial).symm]

private theorem congr (h : Checks det e ok p) (hpq : ∀ a, ok a → (p a ↔ q a)) :
    Checks det e ok q := by
  obtain ⟨A, hA, spec⟩ := h
  exact ⟨A, hA, fun a ha => (spec a ha).trans (hpq a ha)⟩

private theorem neg (h : Checks det e ok p) : Checks det e ok (fun a => ¬p a) := by
  obtain ⟨A, hA, spec⟩ := h
  refine ⟨Aᶜ, ?_, fun a ha => not_congr (spec a ha)⟩
  cases det
  · exact compl_mem_NL hA
  · exact compl_mem_L hA

private theorem andThen {ok' : α → Prop} (hp : Checks det e ok p) (hq : Checks det e ok' q)
    (guard : ∀ a, ok a → p a → ok' a) : Checks det e ok (fun a => p a ∧ q a) := by
  obtain ⟨A, hA, ha⟩ := hp
  obtain ⟨B, hB, hb⟩ := hq
  refine ⟨A ∩ B, ?_, fun a h =>
    (and_congr_left' (ha a h)).trans (and_congr_right fun hpa => hb a (guard a h hpa))⟩
  cases det
  · exact inter_mem_NL hA hB
  · obtain ⟨f, hf, hfa⟩ := hA
    obtain ⟨g, hg, hgb⟩ := hB
    exact ⟨_, hf.bool_and hg, fun a => by simp [hfa a, hgb a]⟩

private theorem and (hp : Checks det e ok p) (hq : Checks det e ok q) :
    Checks det e ok (fun a => p a ∧ q a) :=
  hp.andThen hq fun _ h _ => h

private theorem imp (hp : Checks det e ok p) (hq : Checks det e ok q) :
    Checks det e ok (fun a => p a → q a) :=
  (hp.and hq.neg).neg.congr fun _ _ => by simp

private theorem all {P : α → ℕ → Prop} (hr : ComputableInLogSpace r e encUnary)
    (h : Checks det (encProd e encUnary) (fun z => ok z.1 ∧ z.2 < r z.1)
      (fun z => P z.1 z.2)) : Checks det e ok (fun a => ∀ i < r a, P a i) := by
  obtain ⟨A, hA, spec⟩ := h
  refine ⟨{a | ∀ i < r a, (a, i) ∈ A}, ?_,
    fun a ha => forall_congr' fun i => forall_congr' fun hi => spec (a, i) ⟨ha, hi⟩⟩
  cases det
  · exact LogSpaceCTTReducible.mem_NL ⟨r, id, ⟨hr, .id⟩, fun _ => Iff.rfl⟩ hA
  · obtain ⟨f, hf, hfa⟩ := hA
    classical
    exact ⟨_, hr.forall_lt (P := fun a i => f (a, i) = true)
      (hf.congr_fun fun _ => by simp), fun _ => by simp [hfa]⟩

private theorem ex {P : α → ℕ → Prop} (hr : ComputableInLogSpace r e encUnary)
    (h : Checks det (encProd e encUnary) (fun z => ok z.1 ∧ z.2 < r z.1)
      (fun z => P z.1 z.2)) : Checks det e ok (fun a => ∃ i < r a, P a i) :=
  (all (P := fun a i => ¬P a i) hr h.neg).neg.congr fun _ _ => by simp

private theorem comap {ok p : β → Prop} {f : α → β}
    (h : Checks det e' ok p) (hf : ComputableInLogSpace f e e') :
    Checks det e (fun a => ok (f a)) (fun a => p (f a)) := by
  obtain ⟨A, hA, spec⟩ := h
  have red : LogSpaceReducible e e' (f ⁻¹' A) A := ⟨f, hf, fun _ => Iff.rfl⟩
  refine ⟨f ⁻¹' A, ?_, fun a => spec (f a)⟩
  cases det
  · exact red.mem_NL hA
  · exact red.mem_L hA

end Checks

open Relation

variable {α : Type} {e : α ↪ List Bool} {ok : α → Prop}

variable {det : Bool} {g : α → TermGraph (List Bool)} {x y u v : α → ℕ}

private theorem pairEdge_mem_L (hg : ComputableInLogSpace g e encGraph) :
    {(a, i, j) | (g a).pairEdge i j} ∈ L (encProd e (encProd encUnary encUnary)) := by
  simp only [TermGraph.pairEdge, TermGraph.Step, Prod.mk.injEq]
  apply Checks.finish (det := true)
  refine Checks.and (.dec ?_) (.and (.dec ?_)
    (.ex ?_ (.and (.dec ?_) (.and (.dec ?_) (.dec ?_)))))
  all_goals fun_prop

private def Ready (det : Bool) (G : TermGraph (List Bool)) : Prop :=
  G.WellFormed ∧ (det → G.Simple)

private theorem aligned (hg : ComputableInLogSpace g e encGraph)
    (hx : ComputableInLogSpace x e encUnary) (hy : ComputableInLogSpace y e encUnary)
    (hu : ComputableInLogSpace u e encUnary) (hv : ComputableInLogSpace v e encUnary)
    (pre : ∀ a, ok a → Ready det (g a))
    (src : ∀ a, ok a → x a < (g a).rows.length ∧ y a < (g a).rows.length)
    (dst : ∀ a, ok a → u a < (g a).rows.length ∧ v a < (g a).rows.length) :
    Checks det e ok (fun a => (g a).Aligned (x a) (y a) (u a) (v a)) := by
  let n a := (g a).rows.length
  have hn := size_logSpace hg
  have hN := hn.unaryMul hn
  have hs := (hn.unaryMul hx).unaryAdd hy
  have ht := (hn.unaryMul hu).unaryAdd hv
  have bounds : ∀ a, ok a → n a * x a + y a < n a * n a ∧ n a * u a + v a < n a * n a :=
    fun a h => ⟨Nat.mul_add_lt_mul_of_lt_of_lt (src a h).1 (src a h).2,
      Nat.mul_add_lt_mul_of_lt_of_lt (dst a h).1 (dst a h).2⟩
  refine Checks.congr (p := fun a =>
    ReflTransGen (fun b c => b < n a * n a ∧ c < n a * n a ∧ (g a).pairEdge b c)
      (n a * x a + y a) (n a * u a + v a)) ?_ fun a h =>
    ((pre a h).1.aligned_iff (src a h).2 (dst a h).2).symm
  cases det
  · exact ⟨_, reflTransGen_mem_NL hN hs ht (L_subset_NL (pairEdge_mem_L hg)),
      fun a h => ⟨fun p => p.2.2, fun p => ⟨(bounds a h).1, (bounds a h).2, p⟩⟩⟩
  · obtain ⟨A, hA, spec⟩ := reflTransGen_mem_L_of_unique_predecessor hN hs ht (pairEdge_mem_L hg)
    refine ⟨A, hA, fun a h => ?_⟩
    rw [spec a fun _ _ _ _ l r b =>
      ((pre a h).2 rfl).pairEdge_unique l.2.2 r.2.2 b.2.2]
    exact ⟨fun p => p.2.2, fun p => ⟨(bounds a h).1, (bounds a h).2, p⟩⟩

private theorem acyclic :
    Checks det encGraph (Ready det) (fun G => Acyclic G.Edge) := by
  simp_rw [TermGraph.acyclic_iff_no_diagonal_return]
  refine Checks.all (by fun_prop) (.all (by fun_prop) (.neg ?_))
  refine aligned (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ h => h.1.1) ?_ (fun _ h => ⟨h.1.2, h.1.2⟩)
  intro z h
  have b := h.1.1.1.closed _ h.1.2 _ h.2
  exact ⟨b, b⟩

private theorem sameHead (hg : ComputableInLogSpace g e encGraph)
    (hx : ComputableInLogSpace x e encUnary) (hy : ComputableInLogSpace y e encUnary) :
    Checks det e ok (fun a => (g a).SameHead (x a) (y a)) := by
  unfold TermGraph.SameHead
  refine Checks.and (.dec ?_) (.and (.dec ?_) (.dec ?_)) <;> fun_prop

private theorem agree (hg : ComputableInLogSpace g e encGraph)
    (hx : ComputableInLogSpace x e encUnary) (hy : ComputableInLogSpace y e encUnary)
    (pre : ∀ a, ok a → Ready det (g a))
    (src : ∀ a, ok a → x a < (g a).rows.length ∧ y a < (g a).rows.length) :
    Checks det e ok (fun a => (g a).Agree (x a) (y a)) := by
  unfold TermGraph.Agree
  refine Checks.all (by fun_prop) (.all (by fun_prop) (.imp ?_ ?_))
  · refine aligned ?_ ?_ ?_ ?_ ?_ (fun _ h => pre _ h.1.1)
      (fun _ h => src _ h.1.1) (fun _ h => ⟨h.1.2, h.2⟩) <;> fun_prop
  · refine sameHead ?_ ?_ ?_ <;> fun_prop

private theorem fromQuery {p : α → Instance} (hp : ComputableInLogSpace p e encInstance)
    (hx : ComputableInLogSpace x e encUnary) (hy : ComputableInLogSpace y e encUnary)
    (pre : ∀ a, ok a → (p a).InBounds ∧ Ready det (p a).graph)
    (dst : ∀ a, ok a → x a < (p a).graph.rows.length ∧ y a < (p a).graph.rows.length) :
    Checks det e ok (fun a => (p a).graph.Aligned (p a).lhs (p a).rhs (x a) (y a)) :=
  aligned (encInstance_graph_logSpace.comp' hp) (encInstance_lhs_logSpace.comp' hp)
    (encInstance_rhs_logSpace.comp' hp) hx hy (fun a h => (pre a h).2) (fun a h => (pre a h).1) dst

-- Check the head at each aligned pair, then compare all images of the left vertex.
private theorem matchesByPaths :
    Checks det encInstance (fun p => p.InBounds ∧ Ready det p.graph)
      (fun p => p.graph.MatchesByPaths p.lhs p.rhs) := by
  simp only [TermGraph.MatchesByPaths]
  refine Checks.all (by fun_prop) (.all (by fun_prop) (.imp ?_ (.and ?_ ?_)))
  · refine fromQuery ?_ ?_ ?_ (fun _ h => h.1.1) (fun _ h => ⟨h.1.2, h.2⟩) <;> fun_prop
  · refine Checks.imp (.dec ?_) (sameHead ?_ ?_ ?_) <;> fun_prop
  · refine Checks.all (by fun_prop) (.imp ?_ ?_)
    · refine fromQuery ?_ ?_ ?_ (fun _ h => h.1.1.1) (fun _ h => ⟨h.1.1.2, h.2⟩) <;> fun_prop
    · refine agree ?_ ?_ ?_ (fun _ h => h.1.1.1.2) (fun _ h => ⟨h.1.2, h.2⟩) <;> fun_prop

/-! ### From graph tests to languages on all bit strings -/

private theorem classify (det : Bool) (answer : Prop → Prop)
    (test : Checks det encInstance (fun p => p.InBounds ∧ Ready det p.graph)
      (fun p => answer (p.graph.MatchesByPaths p.lhs p.rhs))) :
    encInstance '' {p | p.InBounds ∧ (det → p.graph.Simple) ∧
      ∃ h : p.graph.Valid, answer (h.Matches p.lhs p.rhs)} ∈ spaceClass det encBits := by
  have gate := localWords_mem_L det
  rw [Function.LeftInverse.image_eq decoder.decode_enc] at gate ⊢
  have checks := test.andThen (acyclic.comap encInstance_graph_logSpace) (fun _ h _ => h.2)
  apply Checks.finish
  refine ((Checks.of_L gate).andThen (checks.comap decoder_logSpace) (fun _ _ h => h.2)).congr ?_
  intro w _
  constructor
  · rintro ⟨⟨hw, b, wf, d⟩, h, c⟩
    refine ⟨hw, b, d, ⟨wf, c⟩, ?_⟩
    rwa [TermGraph.Valid.matches_iff _ b.1 b.2]
  · rintro ⟨hw, b, d, H, h⟩
    rw [H.matches_iff b.1 b.2] at h
    exact ⟨⟨hw, b, H.toWellFormed, d⟩, h, H.acyclic⟩

/-! ### Space and circuit bounds -/

-- Asking for either answer leaves exactly the validity conditions.
private theorem validWords (det : Bool) :
    encInstance '' {p | p.InBounds ∧ (det → p.graph.Simple) ∧ p.graph.Valid}
      ∈ spaceClass det encBits := by
  simpa using classify det (fun _ => True) (Checks.dec (by fun_prop))

/-- Canonical encodings of in-bounds queries on valid DAGs are recognizable in NL. -/
theorem validWords_mem_NL :
    encInstance '' {p | p.InBounds ∧ p.graph.Valid} ∈ NL encBits := by
  simpa [spaceClass] using validWords false

/-- For simple DAGs, the full validity check is in deterministic logspace. -/
theorem simpleValidWords_mem_L :
    encInstance '' {p | p.InBounds ∧ p.graph.Simple ∧ p.graph.Valid} ∈ L encBits := by
  simpa [spaceClass] using validWords true

/-- Theorem 3 of [DworkKanellakisMitchell1984], general case. -/
theorem nonmatching_mem_NL : nonmatching ∈ NL encBits := by
  simpa [nonmatching, spaceClass] using classify false Not matchesByPaths.neg

/-- General matching is itself in NL, using closure under complement in the bounded tests. -/
theorem matching_mem_NL : matching ∈ NL encBits := by
  simpa [matching, spaceClass] using classify false id matchesByPaths

/-- Theorem 3 of [DworkKanellakisMitchell1984], simple case. -/
theorem simpleNonmatching_mem_L : simpleNonmatching ∈ L encBits := by
  simpa [simpleNonmatching, spaceClass] using classify true Not matchesByPaths.neg

/-- Matching on simple DAGs in deterministic logspace, including the simplicity test. -/
theorem simpleMatching_mem_L : simpleMatching ∈ L encBits := by
  simpa [simpleMatching, spaceClass] using classify true id matchesByPaths

/-- One-sided matching on shared term DAGs has logspace-uniform, polynomial-size
circuits with fan-in two and depth `O(log² n)` in the input word length. -/
theorem matching_mem_logspaceUniformNC_two : matching ∈ Circuits.Boolean.LogspaceUniformNC 2 :=
  NL_subset_logspaceUniformNC_two matching_mem_NL

/-! ### Boundary cases -/

open FirstOrder

section

attribute [local instance] Nat.decidableBallLT

-- Both queries share the same graph and validity proof. The target may contain
-- the pattern variable itself, so x matches f(x,x) and the reverse fails.
private example :
    let G : TermGraph (List Bool) := ⟨[⟨false, [], [1, 1]⟩, ⟨true, [], []⟩]⟩
    encInstance ⟨1, 0, G⟩ ∈ simpleMatching ∧ encInstance ⟨0, 1, G⟩ ∈ simpleNonmatching := by
  intro G
  have targets : ∀ x < G.rows.length, ∀ i < G.arity x,
      x < G.child x i ∧ G.arity (G.child x i) = 0 := by
    unfold G
    decide
  have wf : G.WellFormed := by unfold G; constructor <;> decide
  have h := wf.valid_of_lt_child fun x hx i hi => (targets x hx i hi).1
  have simple : G.Simple := fun a ha i hi _ _ _ _ _ positive =>
    (Nat.ne_of_gt positive (targets a ha i hi).2).elim
  have zero : 0 < G.rows.length := by decide
  have one : 1 < G.rows.length := by decide
  constructor
  · refine ⟨⟨1, 0, G⟩, ⟨⟨one, zero⟩, simple, h, fun _ => h.term 0, ?_⟩, rfl⟩
    change (h.term 1).subst _ = _
    rw [h.term_eq one]
    rfl
  · refine ⟨⟨0, 1, G⟩, ⟨⟨zero, one⟩, simple, h, ?_⟩, rfl⟩
    rintro ⟨σ, eq⟩
    change (h.term 0).subst σ = h.term 1 at eq
    rw [h.term_eq zero, h.term_eq one] at eq
    simp [TermGraph.row, Language.Term.subst, G] at eq

-- Two different slots of the same parent count as two arcs.
private example : ¬(TermGraph.mk
    [⟨false, [], [1, 1]⟩, ⟨false, [], [2]⟩, ⟨true, [], []⟩] : TermGraph (List Bool)).Simple := by
  intro simple
  exact Nat.zero_ne_one (simple 0 (by decide) 0 (by decide) 0 (by decide) 1
    (by decide) rfl (by decide)).2

end

-- Every positive unary index starts with a framed one.
private example (suffix : List Bool) : true :: false :: suffix ∉ matching := by
  rintro ⟨⟨l, r, G⟩, _, eq⟩
  cases l <;> simp [encInstance_apply, encInstanceFields, Cslib.Encoding.delimit,
    List.replicate_succ] at eq

-- Coincident out-of-range indices do not give a reflexive match.
private example (G : TermGraph (List Bool)) :
    encInstance ⟨G.rows.length, G.rows.length, G⟩ ∉ matching := by
  rintro ⟨p, ⟨bounds, _⟩, eq⟩
  obtain rfl := encInstance.injective eq
  exact Nat.lt_irrefl _ bounds.1

-- Even a cycle outside both selected subgraphs invalidates the table.
private example :
    let p : Instance := ⟨0, 0, ⟨[⟨false, [], []⟩, ⟨false, [], [1]⟩]⟩⟩
    encInstance p ∉ matching := by
  intro p
  rintro ⟨q, ⟨_, h, _⟩, eq⟩
  obtain rfl := encInstance.injective eq
  exact h.acyclic.irrefl 1 (.single ⟨by decide, 0, by decide, rfl⟩)

end Cslib.Complexity.TermMatching
