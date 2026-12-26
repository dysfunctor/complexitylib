/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Annotation
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Compile
import CslibFrontier.Foundations.Data.List.Forall2

/-!
# One open STLC problem per region

Each reference occurrence gets its own stack position. A region can thus use
the same signature twice with incompatible instantiations. The shape of the
STLC term and the number of stack positions depend only on the source region.

## Main results

* `Region.types_iff` is the translation for arbitrary values of the parameters.
* `Region.annotated_of_satisfies` reads every slot of a region at its position.
* `Region.term_scoped` supplies scope evidence for the machine input.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open LocallyNameless.Untyped

namespace Region

universe u v

variable {Base : Type u} {X : Type v} {db : Results Base}
  {Δ : List (Mono Base X)} {a : Mono Base X} {r : Region} {n k : ℕ}

/-- Replace each reference by its own position after the surrounding stack.
`offset` counts reference occurrences preceding this region in traversal order. -/
@[expose] def term (depth offset : ℕ) : Region → Term Empty
  | .bvar i => .bvar i
  | .fvar _ => .bvar (depth + offset)
  | .abs b => .abs (term (depth + 1) offset b)
  | .app f x => .app (term depth offset f) (term depth (offset + (reads f).length) x)

theorem term_nodeCount (r : Region) (n k : ℕ) :
    (term n k r).nodeCount = r.nodeCount := by
  induction r generalizing n k <;> simp [term, Term.nodeCount, *]

private theorem lc {offset m : ℕ} (h : r.Scoped n k)
    (size : n + offset + r.reads.length ≤ m) : (term n offset r).LcAt m := by
  induction r generalizing n offset m with
  | bvar i =>
    have : i < n := h
    simp only [term, Term.LcAt, decide_eq_true_eq]
    omega
  | fvar i =>
    simp only [reads, List.length_cons, List.length_nil] at size
    simpa [term] using size
  | abs b ih =>
    rw [term, Term.LcAt]
    simp only [reads] at size
    exact ih h (by omega)
  | app f x fn arg =>
    simp only [reads, List.length_append] at size
    rw [term, Term.LcAt, Bool.and_eq_true]
    exact ⟨fn h.1 (by omega), arg h.2 (by omega)⟩

theorem term_scoped (h : r.Scoped n k) :
    (term n 0 r).LcAt (n + r.reads.length) := lc h le_rfl

/-- Call-site choices of instances in traversal order. -/
@[expose] def Instances (db : Results Base) (ids : List ℕ) (ts : List (Mono Base X)) :=
  List.Forall₂ (fun i a => Instance (db i) a) ids ts

private theorem place {k : ℕ} (h : Types db Δ r a) (scopeOK : r.Scoped Δ.length k) :
    ∃ ts, Instances db r.reads ts ∧ ∀ pre post : List (Mono Base X),
      HasAssignment [] (Δ ++ pre ++ ts ++ post) (term Δ.length pre.length r) a := by
  induction r generalizing Δ a with
  | bvar i =>
    refine ⟨[], .nil, fun pre post => ?_⟩
    rw [term, hasAssignment_bvar, List.append_assoc, List.append_assoc,
      List.getElem?_append_left (show i < Δ.length from scopeOK)]
    exact h
  | fvar i =>
    refine ⟨[a], .cons h .nil, fun pre post => ?_⟩
    rw [term, hasAssignment_bvar, ← List.length_append, List.append_assoc,
      List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  | abs b ih =>
    obtain ⟨d, c, rfl, hb⟩ := h
    obtain ⟨ts, ok, body⟩ := ih hb scopeOK
    exact ⟨ts, ok, fun pre post =>
      (hasAssignment_abs ..).mpr ⟨d, c, rfl, body pre post⟩⟩
  | app f x fn arg =>
    obtain ⟨b, hf, hx⟩ := h
    obtain ⟨us, ok, left⟩ := fn hf scopeOK.1
    obtain ⟨vs, ok', right⟩ := arg hx scopeOK.2
    refine ⟨us ++ vs, List.rel_append ok ok', fun pre post => (hasAssignment_app ..).mpr
      ⟨b, ?_, ?_⟩⟩
    · simpa only [List.append_assoc] using left pre (vs ++ post)
    · have size := List.Forall₂.length_eq ok
      simpa only [List.append_assoc, List.length_append, size] using right (pre ++ us) post

private theorem recover {i : ℕ} {τ : ℕ → Mono Base X} {ts : List (Mono Base X)}
    (pre post : List (Mono Base X))
    (h : Instances db r.reads ts) (ok : r.Scoped Δ.length k)
    (valid : (annotation τ i (term Δ.length pre.length r)).Satisfies []
      (Δ ++ pre ++ ts ++ post)) :
    Annotated db τ Δ i r := by
  induction r generalizing Δ pre post ts i with
  | bvar j =>
    change (Δ ++ pre ++ ts ++ post)[j]? = some (τ (2 * i)) at valid
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_left
      (show j < Δ.length from ok)] at valid
    exact valid
  | fvar j =>
    cases h with
    | cons inst tail =>
      change (Δ ++ pre ++ _ ++ post)[Δ.length + pre.length]? = some (τ (2 * i)) at valid
      rw [← List.length_append, List.append_assoc, List.getElem?_append_right le_rfl,
        Nat.sub_self] at valid
      obtain rfl := Option.some.inj valid
      exact inst
  | abs b ih =>
    change τ (2 * i) = .arrow (τ (2 * i + 1))
      (annotation τ (i + 1) (term (Δ.length + 1) pre.length b)).root ∧ _ at valid
    rw [annotation_root] at valid
    exact ⟨valid.1, ih pre post h ok valid.2⟩
  | app f x fn arg =>
    unfold Instances at h
    rw [reads] at h
    obtain ⟨us, vs, rfl, size, left, right⟩ := h.flip.split_right
    let a := annotation τ (i + 1) (term Δ.length pre.length f)
    let b := annotation τ (i + 1 + (term Δ.length pre.length f).nodeCount)
      (term Δ.length (pre.length + (reads f).length) x)
    let stack := Δ ++ pre ++ (us ++ vs) ++ post
    change a.root = .arrow b.root (τ (2 * i)) ∧ a.Satisfies [] stack ∧ b.Satisfies [] stack at valid
    simp only [a, b, annotation_root, term_nodeCount, stack] at valid
    refine ⟨valid.1, fn pre (vs ++ post) left.flip ok.1 ?_,
      arg (pre ++ us) post right.flip ok.2 ?_⟩
    · simpa only [List.append_assoc] using valid.2.1
    · rw [List.length_append, size]
      simpa only [List.append_assoc] using valid.2.2

theorem annotated_of_satisfies {τ : ℕ → Mono Base X} {ts : List (Mono Base X)}
    (h : Instances db r.reads ts)
    (ok : r.Scoped 0 k) (valid : (annotation τ 0 (term 0 0 r)).Satisfies [] ts) :
    Annotated db τ [] 0 r :=
  recover [] [] h ok (by simpa using valid)

theorem types_iff (scopeOK : r.Scoped Δ.length k) :
    Types db Δ r a ↔ ∃ ts, Instances db r.reads ts ∧
      HasAssignment [] (Δ ++ ts) (term Δ.length 0 r) a := by
  constructor
  · intro h
    obtain ⟨ts, valid, input⟩ := place h scopeOK
    exact ⟨ts, valid, by simpa only [List.length_nil, List.append_nil] using input [] []⟩
  · rintro ⟨ts, valid, ann, eq, input⟩
    let τ := Function.extend (TypeSlot.position 0) ann.atSlot (fun _ => a)
    have same : annotation τ 0 (term Δ.length 0 r) = ann := by
      have onSlots : τ ∘ TypeSlot.position 0 = ann.atSlot :=
        funext ((TypeSlot.position_injective 0).extend_apply ann.atSlot (fun _ => a))
      rw [annotation, onSlots, TypeAssignment.ofSlots_atSlot]
    have ok : Annotated db τ Δ 0 r := recover [] [] valid scopeOK (by
      simpa only [List.length_nil, List.append_nil, same] using input)
    rw [← eq, ← same, annotation_root]
    exact ok.types

end Region

end Cslib.LambdaCalculus.HindleyMilner
