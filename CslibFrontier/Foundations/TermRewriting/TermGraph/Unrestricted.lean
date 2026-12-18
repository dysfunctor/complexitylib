/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.TermRewriting.InfiniteTerm
public import CslibFrontier.Foundations.TermRewriting.TermGraph.Correspondence

/-!
# Unrestricted unification on term graphs

The two inputs are finite terms selected in a valid graph. The classes formed
by identifying them may contain cycles. For example, identifying `x` with
`f(x, x)` forces a class to be its own child.

## Main results

* `Valid.unrestrictedUnifiable_iff` proves Proposition 1 of [DworkKanellakisMitchell1984]
  for substitutions into possibly infinite trees.

## References

* [*On the Sequential Nature of Unification*][DworkKanellakisMitchell1984], §2.2, p. 39.
-/

public section

namespace Cslib.TermRewriting.TermGraph.Valid

open scoped InfiniteTerm

variable {S : Type*} [Inhabited S] {G : TermGraph S} (h : G.Valid)

-- Equality of values imposes exactly the downward constraints on applications.
private theorem same_functions (σ : S → InfiniteTerm (language S) S) {x y : ℕ}
    (hx : x < G.rows.length) (hy : y < G.rows.length)
    (eq : (h.term x).realize σ = (h.term y).realize σ)
    (fx : (G.row x).isVar = false) (fy : (G.row y).isVar = false) :
    G.SameHead x y ∧ ∀ i < G.arity x,
      (h.term (G.child x i)).realize σ = (h.term (G.child y i)).realize σ := by
  rw [h.term_eq hx, h.term_eq hy] at eq
  simp only [fx, fy, Bool.false_eq_true, ↓reduceIte] at eq
  obtain ⟨hn, ha, args⟩ := InfiniteTerm.func_inj eq
  exact ⟨⟨fx.trans fy.symm, eq_of_heq hn, ha⟩, fun i hi => args ⟨i, hi⟩⟩

variable {R : ℕ → ℕ → Prop}

/-- At each class choose an application if one exists. When no function is forced,
a variable leaf suffices. Unfolding the resulting system gives well-defined trees
even if a class is its own descendant. -/
private theorem class_values (wf : G.WellFormed)
    (eqv : Equivalence fun x y : Fin G.rows.length => R x y)
    (corr : G.IsCorrespondence R) (hom : G.Homogeneous R) :
    ∃ val : ℕ → InfiniteTerm (language S) S,
      (∀ x < G.rows.length, ∀ y < G.rows.length, R x y → val x = val y) ∧
      ∀ x < G.rows.length, (G.row x).isVar = false →
        val x = InfiniteTerm.func (n := G.arity x) (G.row x).name (fun i => val (G.child x i)) := by
  classical
  let apps (x : ℕ) := {y | y < G.rows.length ∧ R x y ∧ (G.row y).isVar = false}
  let layer (s : Set ℕ) : (InfiniteTerm.shape (language S) S) ℕ :=
    if hs : s.Nonempty then
      .mk (.inr ⟨G.arity hs.choose, (G.row hs.choose).name⟩)
        (fun i : Fin (G.arity hs.choose) => G.child hs.choose i)
    else .mk (.inl default) Fin.elim0
  let val := PFunctor.M.corec (layer ∘ apps)
  have related (x : ℕ) (hx : x < G.rows.length) (y : ℕ) (hy : y < G.rows.length)
      (r : R x y) : val x = val y := by
    have e : apps x = apps y := by
      ext z
      refine and_congr_right fun hz => and_congr_left fun _ => ?_
      have congr (i j k : Fin G.rows.length) (e : R i j) : R i k ↔ R j k :=
        ⟨eqv.trans (x := j) (y := i) (z := k) (eqv.symm e),
          eqv.trans (x := i) (y := j) (z := k) e⟩
      exact congr ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ r
    unfold val
    rw [PFunctor.M.corec_def _ x, PFunctor.M.corec_def _ y, Function.comp_apply,
      Function.comp_apply, e]
  refine ⟨val, related, ?_⟩
  intro x hx fx
  have hex : (apps x).Nonempty := ⟨x, hx, eqv.refl ⟨x, hx⟩, fx⟩
  let y := hex.choose
  obtain ⟨hy, r, fy⟩ := hex.choose_spec
  obtain ⟨_, hn, ha⟩ := hom x hx y hy r fx fy
  have unfold_x : val x = InfiniteTerm.func (n := G.arity y) (G.row y).name
      (fun i => val (G.child y i)) := by
    unfold val
    rw [PFunctor.M.corec_def _ x, Function.comp_apply]
    simp only [layer, dite_eq_left hex]
    rfl
  rw [unfold_x, hn, ha]
  refine congrArg (InfiniteTerm.func _) (funext fun i => ?_)
  have hj := i.isLt.trans_le ha.ge
  exact (related _ (wf.closed x hx i hj) _ (wf.closed y hy i i.isLt)
    (corr (a := (x, y)) (b := (G.child x i, G.child y i)) ⟨hx, hy, i, hj, i.isLt, rfl⟩ r)).symm

-- Each variable occurs in just one row. Read the substitution from those rows
-- and leave all other variables unchanged.
private theorem realize_values (val : ℕ → InfiniteTerm (language S) S)
    (step : ∀ x < G.rows.length, (G.row x).isVar = false →
      val x = InfiniteTerm.func (n := G.arity x) (G.row x).name (fun i => val (G.child x i))) :
    ∃ σ : S → InfiniteTerm (language S) S, ∀ x < G.rows.length, (h.term x).realize σ = val x := by
  classical
  let names (a : S) (x : ℕ) :=
    x < G.rows.length ∧ (G.row x).isVar = true ∧ (G.row x).name = a
  let σ a := if p : ∃ x, names a x then val p.choose else InfiniteTerm.var a
  refine ⟨σ, ?_⟩
  intro x hx
  induction x, hx using h.induction with
  | step y hy ih =>
    rw [h.term_eq hy]
    split
    next hv =>
      have p : ∃ x, names (G.row y).name x := ⟨y, hy, hv, rfl⟩
      obtain ⟨hi, vi, e⟩ := p.choose_spec
      change σ (G.row y).name = _
      exact (dite_eq_left p).trans (congrArg val (h.unique _ hi _ hy vi hv e))
    next hf =>
      rw [step y hy (Bool.eq_false_iff.mpr hf)]
      exact congrArg (InfiniteTerm.func (G.row y).name) (funext fun i => ih i i.isLt)

/-- Proposition 1 of [DworkKanellakisMitchell1984], unrestricted case. The
equivalence laws concern exactly the vertices of the input graph. Corresponding
children of related vertices must be related, and no class may contain two
distinct function symbols. -/
theorem unrestrictedUnifiable_iff {u v : ℕ} (hu : u < G.rows.length) (hv : v < G.rows.length) :
    (∃ σ : S → InfiniteTerm (language S) S, IsUnrestrictedUnifier σ (h.term u) (h.term v)) ↔
      ∃ R : ℕ → ℕ → Prop,
        Equivalence (fun x y : Fin G.rows.length => R x y) ∧
        G.IsCorrespondence R ∧ G.Homogeneous R ∧ R u v := by
  constructor
  · rintro ⟨σ, e⟩
    let value x := (h.term x).realize σ
    refine ⟨fun x y => value x = value y, (Setoid.ker fun x : Fin G.rows.length => value x).iseqv,
      ?_, ?_, e⟩
    · rintro _ _ ⟨hx, hy, i, hi, hj, rfl⟩ eq
      exact (h.same_functions σ hx hy eq (h.func_of_slot hx hi) (h.func_of_slot hy hj)).2 i hi
    · exact fun _ hx _ hy eq fx fy => (h.same_functions σ hx hy eq fx fy).1
  · rintro ⟨R, eqv, corr, hom, r⟩
    obtain ⟨val, respect, step⟩ := class_values h.toWellFormed eqv corr hom
    obtain ⟨σ, atRow⟩ := h.realize_values val step
    exact ⟨σ, (atRow u hu).trans ((respect u hu v hv r).trans (atRow v hv).symm)⟩

end Cslib.TermRewriting.TermGraph.Valid
