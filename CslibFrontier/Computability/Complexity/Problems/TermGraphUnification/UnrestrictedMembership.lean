/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.TermRewriting.TermGraph.Unrestricted
public import CslibFrontier.Computability.Complexity.Problems.TermGraphQuery
public import CslibFrontier.Computability.Complexity.Problems.Unification.ValidEquivalence
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Complexity.Problems.TermMatching
import CslibFrontier.Computability.Complexity.Problems.Unification.Membership
import CslibFrontier.Computability.Complexity.Classes.P.Closure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Deciding unrestricted unifiability on term DAGs

The input is a finite DAG. Cycles in the quotient after identifying the
selected vertices are harmless. A class containing different function symbols
is the only obstruction [DworkKanellakisMitchell1984], §3, p. 42.
We run the same Horn rules as the finite solver, directly on row indices.
The validity checks from one-sided matching include acyclicity in components
disjoint from both selected vertices.

## Main definitions

* `unrestrictedUnifiable` and `simpleUnrestrictedUnifiable` allow possibly infinite
  substitution images on general and leaf-sharing DAGs respectively.

## Main results

* `correspondenceEquivalence_iff` relates the shared Horn program's specification to
  correspondence on the vertices of a term graph.
* `noClash_iff` justifies DKM's homogeneity test on valid DAGs.
* `unrestrictedUnifiable_mem_P` and `simpleUnrestrictedUnifiable_mem_P` bound
  the cost of deciding the two languages on all bit strings.

## References

* [*On the Sequential Nature of Unification*][DworkKanellakisMitchell1984],
  §§2.1–2.3 and §3, pp. 37–42.
-/

public section

open Turing.MultiTapeTM Cslib.TermRewriting

namespace Cslib.Complexity.TermGraphUnification

open TermGraphQuery

/-- Valid DAG queries admitting one substitution into possibly infinite trees. -/
@[expose] def unrestrictedUnifiable : Set (List Bool) :=
  encInstance '' {p | p.InBounds ∧ ∃ h : p.graph.Valid,
    ⟨h.term p.lhs, h.term p.rhs⟩ ∈
      UnrestrictedUnifiable (TermGraph.language (List Bool)) (List Bool)}

/-- Unrestricted unification on valid DAGs with sharing confined to leaves. -/
@[expose] def simpleUnrestrictedUnifiable : Set (List Bool) :=
  encInstance '' {p | p.InBounds ∧ p.graph.Simple ∧ ∃ h : p.graph.Valid,
    ⟨h.term p.lhs, h.term p.rhs⟩ ∈
      UnrestrictedUnifiable (TermGraph.language (List Bool)) (List Bool)}

/-- Correspondence equivalence on the table means correspondence along argument
slots and equivalence on the actual vertices. Indices beyond the table need
not satisfy the equivalence laws. -/
theorem correspondenceEquivalence_iff {S : Type*} [Inhabited S]
    (G : TermGraph S) (R : ℕ → ℕ → Prop) :
    Unification.CorrespondenceEquivalence (List.range G.rows.length)
      (fun x => (G.row x).args) R ↔
      Equivalence (fun x y : Fin G.rows.length => R x y) ∧ G.IsCorrespondence R := by
  constructor
  · intro h
    have mem (x : Fin G.rows.length) := List.mem_range.mpr x.isLt
    refine ⟨⟨fun x => h.refl x (mem x), fun {x y} => h.symm x (mem x) y (mem y),
      fun {x y z} => h.trans x (mem x) y (mem y) z (mem z)⟩, ?_⟩
    rintro ⟨x, y⟩ z step r
    obtain ⟨hx, hy, hz⟩ := (G.step_iff_mem_zip x y z).mp step
    exact h.args x (List.mem_range.mpr hx) y (List.mem_range.mpr hy) r z hz
  · rintro ⟨e, c⟩
    let idx (x : ℕ) (hx : x ∈ List.range G.rows.length) : Fin G.rows.length :=
      ⟨x, List.mem_range.mp hx⟩
    exact ⟨fun x hx => e.refl (idx x hx), fun x hx y hy => e.symm (x := idx x hx) (y := idx y hy),
      fun x hx y hy z hz => e.trans (x := idx x hx) (y := idx y hy) (z := idx z hz),
      fun x hx y hy r z hz => c (a := (x, y)) (b := z)
        ((G.step_iff_mem_zip x y z).mpr ⟨List.mem_range.mp hx, List.mem_range.mp hy, hz⟩) r⟩

private def identified (p : Instance) : List (ℕ × ℕ) :=
  Unification.identify (List.range p.graph.rows.length)
    (fun x => (p.graph.row x).args) p.lhs p.rhs

private theorem identified_iff (p : Instance) (b : p.InBounds) (h : p.graph.Valid) :
    ⟨h.term p.lhs, h.term p.rhs⟩ ∈
      UnrestrictedUnifiable (TermGraph.language (List Bool)) (List Bool) ↔
      p.graph.Homogeneous (fun x y => (x, y) ∈ identified p) := by
  have least := Unification.isLeast_identify (List.range p.graph.rows.length)
    (fun x => (p.graph.row x).args) p.lhs p.rhs
  simp only [UnrestrictedUnifiable, Set.mem_ofPred_eq, h.unrestrictedUnifiable_iff b.1 b.2]
  constructor
  · rintro ⟨R, eqv, corr, hom, roots⟩ x hx y hy xy
    have ce := (correspondenceEquivalence_iff _ R).mpr ⟨eqv, corr⟩
    exact hom x hx y hy (least.2 ⟨ce, roots⟩ x y xy)
  · intro hom
    obtain ⟨eqv, corr⟩ := (correspondenceEquivalence_iff _ _).mp least.1.1
    exact ⟨_, eqv, corr, hom, least.1.2⟩

private def compatible (G : TermGraph (List Bool)) (x y : ℕ) : Bool :=
  (G.row x).isVar || (G.row y).isVar ||
    (decide ((G.row x).name = (G.row y).name) && decide (G.arity x = G.arity y))

/-- Check the least correspondence equivalence for incompatible function symbols.
This tests only homogeneity. The caller checks validity of the original DAG.
Evaluating this on large inputs can be slow because each pass scans all triples of rows. -/
def noClash (p : Instance) : Bool :=
  let ns := List.range p.graph.rows.length
  let pairs := identified p
  ns.all fun x => ns.all fun y => !(pairs.contains (x, y)) || compatible p.graph x y

/-- The homogeneity test of [DworkKanellakisMitchell1984], §3, p. 42, decides
unrestricted unifiability on a valid input, even if coalescing classes creates a cycle. -/
theorem noClash_iff (p : Instance) (b : p.InBounds) (h : p.graph.Valid) :
    noClash p = true ↔
      ⟨h.term p.lhs, h.term p.rhs⟩ ∈
        UnrestrictedUnifiable (TermGraph.language (List Bool)) (List Bool) := by
  rw [identified_iff p b h]
  simp only [noClash, compatible, TermGraph.Homogeneous, TermGraph.SameHead, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    Bool.and_eq_true, decide_eq_true_eq]
  grind only [= List.contains_eq_mem]

/-- Polynomial time in the length of the shared table encoding. -/
@[fun_prop]
theorem computableInPolyTime_noClash : ComputableInPolyTime noClash encInstance encBool := by
  have hn := ComputableInPolyTime.unary_range'
    (size_logSpace encInstance_graph_logSpace).computableInPolyTime
  have hargs : ComputableInLogSpace (fun z : Instance × ℕ => (z.1.graph.row z.2).args)
      (encProd encInstance encUnary) (encList encUnary) := by fun_prop
  have hident : ComputableInPolyTime identified encInstance (encList (encProd encUnary encUnary)) :=
    Unification.computableInPolyTime_identify hn hargs.computableInPolyTime
      encInstance_lhs_logSpace.computableInPolyTime encInstance_rhs_logSpace.computableInPolyTime
  fun_prop [noClash, compatible]

-- Separate validity of the entire input from the test on the two selected terms.
private theorem of_validWords (pre : Instance → Prop) (bounds : ∀ p, pre p → p.InBounds)
    (valid : encInstance '' {p | pre p ∧ p.graph.Valid} ∈ P encBits) :
    encInstance '' {p | pre p ∧ ∃ h : p.graph.Valid,
      ⟨h.term p.lhs, h.term p.rhs⟩ ∈
        UnrestrictedUnifiable (TermGraph.language (List Bool)) (List Bool)}
      ∈ P encBits := by
  have test : {w | noClash (decoder.decode w) = true} ∈ P encBits :=
    ⟨_, computableInPolyTime_noClash.comp decoder_logSpace.computableInPolyTime, fun _ => Iff.rfl⟩
  convert inter_mem_P valid test using 1
  rw [← Set.image_inter_preimage]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, decoder.decode_enc]
  constructor
  · rintro ⟨hp, H, e⟩
    exact ⟨⟨hp, H⟩, (noClash_iff p (bounds p hp) H).mpr e⟩
  · rintro ⟨⟨hp, H⟩, e⟩
    exact ⟨hp, H, (noClash_iff p (bounds p hp) H).mp e⟩

/-- Unrestricted unifiability on general term DAGs is in P. -/
theorem unrestrictedUnifiable_mem_P : unrestrictedUnifiable ∈ P encBits :=
  of_validWords Instance.InBounds (fun _ => id) (NL_subset_P TermMatching.validWords_mem_NL)

/-- The same decision bound with sharing confined to leaves. -/
theorem simpleUnrestrictedUnifiable_mem_P : simpleUnrestrictedUnifiable ∈ P encBits := by
  simp only [simpleUnrestrictedUnifiable, ← and_assoc]
  exact of_validWords (fun p => p.InBounds ∧ p.graph.Simple) (fun _ h => h.1)
    (by simpa only [and_assoc] using L_subset_P TermMatching.simpleValidWords_mem_L)

/-! ### Boundary cases -/

-- The two slots point to one variable. Identifying x and f(x,x) creates a loop
-- in the quotient. The finite solver rejects this same query.
attribute [local instance] Nat.decidableBallLT in
private example :
    let G : TermGraph (List Bool) := ⟨[⟨false, [], [1, 1]⟩, ⟨true, [], []⟩]⟩
    encInstance ⟨1, 0, G⟩ ∈ simpleUnrestrictedUnifiable := by
  intro G
  have wf : G.WellFormed := by constructor <;> decide
  have h := wf.valid_of_lt_child (by decide)
  have leaves : ∀ x < G.rows.length, ∀ i < G.arity x, G.arity (G.child x i) = 0 := by decide
  have s : G.Simple := fun x hx i hi _ _ _ _ _ pos =>
    False.elim (Nat.ne_of_gt pos (leaves x hx i hi))
  refine ⟨⟨1, 0, G⟩, ⟨⟨by decide, by decide⟩, s, h, ?_⟩, rfl⟩
  apply (h.unrestrictedUnifiable_iff (by decide) (by decide)).mpr
  refine ⟨fun _ _ => True, ⟨by simp, by simp, by simp⟩, fun _ _ _ _ => trivial, ?_, trivial⟩
  have only : ∀ x < G.rows.length, (G.row x).isVar = false → x = 0 := by decide
  intro x hx y hy _ fx fy
  rw [only x hx fx, only y hy fy]
  exact ⟨rfl, rfl, rfl⟩

-- A constant and a unary application with the same name still clash.
private example :
    let G : TermGraph (List Bool) := ⟨[⟨false, [], [1]⟩, ⟨false, [], []⟩]⟩
    encInstance ⟨0, 1, G⟩ ∉ unrestrictedUnifiable := by
  intro G
  rintro ⟨p, ⟨b, h, eq⟩, e⟩
  obtain rfl := encInstance.injective e
  obtain ⟨_, _, _, hom, roots⟩ := (h.unrestrictedUnifiable_iff b.1 b.2).mp eq
  exact Nat.one_ne_zero (hom _ b.1 _ b.2 roots rfl rfl).2.2

-- Cycles in the input are invalid even if the selected term is a constant.
private example :
    let G : TermGraph (List Bool) := ⟨[⟨false, [], []⟩, ⟨false, [], [1]⟩]⟩
    encInstance ⟨0, 0, G⟩ ∉ unrestrictedUnifiable := by
  intro G
  rintro ⟨p, ⟨_, h, _⟩, e⟩
  obtain rfl := encInstance.injective e
  exact h.acyclic.irrefl 1 (.single ⟨by decide, 0, by decide, rfl⟩)

end Cslib.Complexity.TermGraphUnification
