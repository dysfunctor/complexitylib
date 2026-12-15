/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshRawIndex
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGuessTape

/-!
# Decoding a shrinking tape followed by its dependent refresh indices
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open PortRefresh RotationMap

/-- A partial decoder accepts precisely the written tapes, each at a unique index. -/
structure SelectionDecoder (Tape I : Type) where
  write : I → Tape
  read : Tape → Option I
  read_write (i) : read (write i) = some i
  write_read (t i) : read t = some i → write i = t

namespace SelectionDecoder

variable {W V I : Type}

theorem read_eq_some (a : SelectionDecoder W I) (w : W) (i : I) :
    a.read w = some i ↔ a.write i = w := ⟨a.write_read _ _, fun h => h ▸ a.read_write i⟩

/-- Accepted tapes, including the empty tape, are in bijection with the original indices. -/
def acceptedEquiv (a : SelectionDecoder W I) : {w // (a.read w).isSome} ≃ I where
  toFun w := (a.read w.val).get w.property
  invFun i := ⟨a.write i, by simp [a.read_write]⟩
  left_inv w := by
    apply Subtype.ext
    apply a.write_read
    exact (Option.some_get w.property).symm
  right_inv i := by
    apply Option.some.inj
    exact (Option.some_get _).trans (a.read_write i)

/-- Sum once over each accepted tape, with its decoded contribution. -/
noncomputable def acceptedSum {K : Type} [AddCommMonoid K] [Fintype I]
    (a : SelectionDecoder W I) (f : I → K) : K :=
  letI := Fintype.ofEquiv I a.acceptedEquiv.symm
  ∑ t : {w // (a.read w).isSome}, f (a.acceptedEquiv t)

theorem acceptedSum_eq {K : Type} [AddCommMonoid K] [Fintype I]
    (a : SelectionDecoder W I) (f : I → K) : a.acceptedSum f = ∑ i, f i := by
  let := Fintype.ofEquiv I a.acceptedEquiv.symm
  exact Fintype.sum_equiv a.acceptedEquiv _ _ fun _ => rfl

/-- Summing over all candidate tapes counts each index once when rejected tapes contribute zero. -/
theorem sum_read {K : Type} [AddCommMonoid K] [Fintype I] [Fintype W]
    (a : SelectionDecoder W I) (f : I → K) : ∑ i, f i = ∑ w, (a.read w).elim 0 f := by
  have inj : Function.Injective a.write := fun i j eq =>
    Option.some.inj ((a.read_write i).symm.trans ((congrArg a.read eq).trans (a.read_write j)))
  apply Fintype.sum_of_injective a.write inj f
  · intro w hw
    cases h : a.read w with
    | none => rfl
    | some i => exact (hw ⟨i, a.write_read w i h⟩).elim
  · intro i
    rw [a.read_write]
    rfl

def shrinking {n : ℕ} (a : PayloadCodec n I) : SelectionDecoder (PayloadTape n) I :=
  ⟨a.write, a.read, a.read_write, a.write_read⟩

/-- Test the raw words with the public direction for this incoming network before decoding. -/
noncomputable def refresh {X D K : Type} [Fintype D] [Field K] {n B s d₀ C : ℕ} {rate : ℚ}
    {G : RotationMap (Fin n) D} {P : BundlePlan X n}
    {S : (z : RefreshTie (Fin n) → Fin (B + 1)) → RefreshTable G (fun a => s * (z a).val) K}
    (idx : P.RawIndex S d₀ rate C I) : SelectionDecoder (X → Fin n × D → ℕ) I := by
  classical
  let legal (w : X → Fin n × D → ℕ) := ∀ x, BundlePlan.LegalRaw (P.blockWidth x) d₀ rate C
    (WireEnergyGrid.copies (Finset.univ.sup (P.blockWidth x)) B s) s (S (idx.direction x)).bound
    (w x)
  let put (i : I) := fun x => (idx.rows i x).val
  let get (w : X → Fin n × D → ℕ) : Option I :=
    if ok : legal w then some (idx.rows.symm (fun x => ⟨w x, ok x⟩)) else none
  refine ⟨put, get, ?_, ?_⟩
  · intro i
    have ok : legal (put i) := fun x => (idx.rows i x).property
    simp only [get, dite_eq_left ok, Option.some.injEq]
    exact idx.rows.symm_apply_apply i
  · intro w i yes
    by_cases ok : legal w
    · simp only [get, dite_eq_left ok, Option.some.injEq] at yes
      subst i
      funext x
      simp [put]
    · simp [get, ok] at yes

/-- The selected prefix determines which decoder and energy tests apply to the suffix. -/
def pair {J : I → Type} (a : SelectionDecoder W I) (b : ∀ i, SelectionDecoder V (J i)) :
    SelectionDecoder (W × V) (Sigma J) where
  write k := (a.write k.1, (b k.1).write k.2)
  read t := (a.read t.1).bind fun i => ((b i).read t.2).map (Sigma.mk i)
  read_write := by
    rintro ⟨i, j⟩
    simp only [a.read_write, Option.bind_some, (b i).read_write, Option.map_some]
  write_read := by
    rintro ⟨w, v⟩ k ok
    cases h : a.read w with
    | none => simp [h] at ok
    | some i =>
      cases g : (b i).read v with
      | none => simp [h, g] at ok
      | some j =>
        have eq : (⟨i, j⟩ : Sigma J) = k := by simpa [h, g] using ok
        subst k
        exact Prod.ext (a.write_read _ _ h) ((b i).write_read _ _ g)

/-- A decoded pair identifies both the shrinking history and its own refresh index. -/
theorem pair_read_some {J : I → Type} (a : SelectionDecoder W I)
    (b : ∀ i, SelectionDecoder V (J i)) (x : W) (y : V) (v : Sigma J) :
    (a.pair b).read (x, y) = some v ↔ a.read x = some v.1 ∧ (b v.1).read y = some v.2 := by
  rw [read_eq_some, read_eq_some, read_eq_some]
  exact Prod.mk.injEq .. ▸ Iff.rfl

end SelectionDecoder

end Cslib.Circuits.Frontier.ShrinkPacking
