/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.CompressorMapDegree
public import Mathlib.Data.Nat.Basic

/-!
# Composing width histories along a local-contraction expansion

A width history retains the literal lengths of its fields and the repetition
count at each map occurrence. Composition joins the two field and map families
at their common wire-width function. Thus later bounds also control intermediate
fields and wires between the two endpoints.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.Compressor

/-- Width data along a chosen sequence of local contractions. The incoming and
outgoing width functions use the network's actual dart labels. -/
structure KernelWidthHistory {E F : Type} (input : E → ℕ) (output : F → ℕ) (growth : ℕ) where
  /-- Positive amplification, including the accumulated factors of a composite history. -/
  growth_pos : 0 < growth
  /-- All local fields along the selected stages. -/
  FieldLabel : Type
  /-- Actual length of a field along the history. -/
  width : FieldLabel → ℕ
  /-- All map occurrences along the selected stages. -/
  MapLabel : Type
  /-- Repetitions of the base map in one occurrence. -/
  copies : MapLabel → ℕ
  /-- Parameter labels for the installed base table at a map occurrence. -/
  Parameters : MapLabel → Type
  /-- The actual local argument fields of a map occurrence. -/
  Arguments : MapLabel → Type
  /-- The symbolic map entry on its literal arguments. -/
  polynomial : (l : MapLabel) → Arguments l → MvPolynomial (Parameters l) ℤ
  /-- The parameter expression of each accepted entry has exactly the copy degree. -/
  monomial : ∀ l x, IsCopyMonomial (copies l) (polynomial l x)
  /-- All these lengths are bounded using an input envelope that includes one
  extra unit at every wire. -/
  bounds : ∀ W, 0 < W → (∀ e, input e + 1 ≤ W) →
    (∀ e, output e + 1 ≤ growth * W) ∧
      (∀ l, width l ≤ growth * W) ∧ ∀ l, copies l ≤ growth * W

namespace KernelWidthHistory

variable {E F G : Type} {w : E → ℕ} {x : F → ℕ} {y : G → ℕ} {a b : ℕ}

/-- A history of zero stages has just the original wires and no new map occurrences. -/
noncomputable def identity (w : E → ℕ) : KernelWidthHistory w w 1 where
  growth_pos := Nat.one_pos
  FieldLabel := E
  width := w
  MapLabel := Empty
  copies := fun _ => 0
  Parameters := fun _ => Empty
  Arguments := fun _ => Unit
  polynomial := fun _ _ => 0
  monomial := fun _ _ => Or.inl rfl
  bounds W _ h := ⟨fun e => by simpa using h e, fun e => by have := h e; omega,
    fun l => l.elim⟩

/-- Keep the earlier and later fields and maps. The common wire-width function
is the outgoing bound of the earlier history and the input to the later one. -/
def append (first : KernelWidthHistory w x a) (last : KernelWidthHistory x y b) :
    KernelWidthHistory w y (b * a) where
  growth_pos := Nat.mul_pos last.growth_pos first.growth_pos
  FieldLabel := first.FieldLabel ⊕ last.FieldLabel
  width := Sum.elim first.width last.width
  MapLabel := first.MapLabel ⊕ last.MapLabel
  copies := Sum.elim first.copies last.copies
  Parameters := Sum.elim first.Parameters last.Parameters
  Arguments := Sum.elim first.Arguments last.Arguments
  polynomial
    | .inl l => first.polynomial l
    | .inr l => last.polynomial l
  monomial := by
    rintro (l | l) x
    · exact first.monomial l x
    · exact last.monomial l x
  bounds W hW h := by
    obtain ⟨middle, hw, hc⟩ := first.bounds W hW h
    obtain ⟨final, fw, fc⟩ := last.bounds (a * W) (Nat.mul_pos first.growth_pos hW) middle
    have grow : a * W ≤ (b * a) * W := by
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ last.growth_pos
    refine ⟨fun e => by simpa only [Nat.mul_assoc] using final e, ?_, ?_⟩
    · rintro (l | l)
      · exact (hw l).trans grow
      · change last.width l ≤ _
        simpa only [Nat.mul_assoc] using fw l
    · rintro (l | l)
      · exact (hc l).trans grow
      · change last.copies l ≤ _
        simpa only [Nat.mul_assoc] using fc l

/-- Rename the endpoint wire labels through equivalences realizing their widths.
The already recorded intermediate fields and map counts are carried literally. -/
def reindex {E' F' : Type} {w' : E' → ℕ} {x' : F' → ℕ}
    (history : KernelWidthHistory w x a) (src : E' ≃ E) (dst : F' ≃ F)
    (old : ∀ e, w (src e) = w' e) (new : ∀ e, x (dst e) = x' e) :
    KernelWidthHistory w' x' a where
  growth_pos := history.growth_pos
  FieldLabel := history.FieldLabel
  width := history.width
  MapLabel := history.MapLabel
  copies := history.copies
  Parameters := history.Parameters
  Arguments := history.Arguments
  polynomial := history.polynomial
  monomial := history.monomial
  bounds W hW h := by
    have ho (e : E) : w e + 1 ≤ W := by
      rw [← src.apply_symm_apply e, old]
      exact h (src.symm e)
    obtain ⟨final, fields, maps⟩ := history.bounds W hW ho
    exact ⟨fun e => by rw [← new]; exact final (dst e), fields, maps⟩

/-- Every map entry along the path has the same degree envelope as its recorded copy count. -/
theorem totalDegree_le (history : KernelWidthHistory w x a) {W : ℕ} (hW : 0 < W)
    (h : ∀ e, w e + 1 ≤ W) (l : history.MapLabel) (arg : history.Arguments l) :
    (history.polynomial l arg).totalDegree ≤ a * W :=
  (history.monomial l arg).degree_le.trans ((history.bounds W hW h).2.2 l)

end KernelWidthHistory

end Cslib.Circuits.Frontier.Compressor
