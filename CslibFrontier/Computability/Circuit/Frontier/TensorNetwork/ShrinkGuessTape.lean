/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPayloadExpansion

/-!
# Unique physical tapes for a sequence of shrinking choices

Each level reads a publicly sized block of eight-word rows. The next level's legality can
depend on the preceding selected child. Accepted tapes round-trip exactly, including the
empty tape, so extra guesses or duplicate encodings cannot change the contraction sum.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

/-- A fixed number of consecutive eight-word rows at this stage of the history. -/
abbrev PayloadTape (n : ℕ) := Fin n → Fin 8 → ℕ

/-- Partial decoding of a physical tape, with exact readback in both directions. -/
structure PayloadCodec (n : ℕ) (I : Type) where
  /-- Put the chosen child in its physical row order. -/
  write : I → PayloadTape n
  /-- Reject or return the unique child represented by the input words. -/
  read : PayloadTape n → Option I
  /-- Every child has an accepted tape. -/
  read_write : ∀ i, read (write i) = some i
  /-- Every accepted tape is the exact encoding of its child. -/
  write_read : ∀ t i, read t = some i → write i = t

namespace PayloadCodec

/-- There is a single empty tape at a terminal node. -/
def empty : PayloadCodec 0 Unit where
  write _ := Fin.elim0
  read _ := some ()
  read_write _ := rfl
  write_read _ _ _ := funext fun i => i.elim0

/-- Decode a single numbered shrinking node by the exact legality predicate on its rows. -/
noncomputable def ofIndex {K I : Type} {S : ShrinkGrid K} {n : ℕ} (idx : S.GuessIndex n I) :
    PayloadCodec n I := by
  classical
  let valid (t : PayloadTape n) := ∀ i, LegalPayload S.rate.num.toNat (-S.rate.num).toNat
    S.rate.den S.allowance (SixPartyLayout.gridCopies (idx.demand i) S.resolution S.power) S.power
    (S.shape (idx.direction i)).bound (idx.demand i) (t i)
  let pack (i : I) : PayloadTape n := fun j => ((idx.rows i) j).val
  let parse (t : PayloadTape n) : Option I :=
    if h : valid t then some (idx.rows.symm (fun j => ⟨t j, h j⟩)) else none
  refine ⟨pack, parse, ?_, ?_⟩
  · intro i
    have ok : valid (pack i) := fun j => ((idx.rows i) j).property
    simp only [parse, dite_eq_left ok, Option.some.injEq]
    exact idx.rows.symm_apply_apply i
  · intro t i yes
    by_cases ok : valid t
    · simp only [parse, dite_eq_left ok, Option.some.injEq] at yes
      subst i
      funext j
      simp [pack, Equiv.apply_symm_apply]
    · simp [parse, ok] at yes

/-- The physical row decoder returns this child precisely on the child's full table. -/
theorem ofIndex_read_eq_some {K I : Type} {S : ShrinkGrid K} {n : ℕ} (idx : S.GuessIndex n I)
    (t : PayloadTape n) (child : I) :
    (ofIndex idx).read t = some child ↔ ∀ i, (idx.rows child i).val = t i := by
  constructor
  · intro yes i
    exact congrFun ((ofIndex idx).write_read t child yes) i
  · intro rows
    have equal : (ofIndex idx).write child = t := funext rows
    exact equal ▸ (ofIndex idx).read_write child

/-- Prefix rows select a child. The suffix is then decoded using that child's own bounds. -/
def append {m n : ℕ} {I : Type} {J : I → Type} (a : PayloadCodec m I)
    (b : ∀ i, PayloadCodec n (J i)) : PayloadCodec (m + n) (Sigma J) where
  write s := Fin.append (a.write s.1) ((b s.1).write s.2)
  read t := (a.read (t ∘ Fin.castAdd n)).bind fun i =>
    ((b i).read (t ∘ Fin.natAdd m)).map (Sigma.mk i)
  read_write := by
    rintro ⟨i, j⟩
    simp only [Function.comp_def, Fin.append_left, Fin.append_right, a.read_write, Option.bind_some,
      (b i).read_write, Option.map_some]
  write_read := by
    intro t s h
    cases aeq : a.read (t ∘ Fin.castAdd n) with
    | none => simp [aeq] at h
    | some i =>
      cases beq : (b i).read (t ∘ Fin.natAdd m) with
      | none => simp [aeq, beq] at h
      | some j =>
        have eq : (⟨i, j⟩ : Sigma J) = s := by simpa [aeq, beq] using h
        subst s
        rw [a.write_read _ i aeq, (b i).write_read _ j beq]
        exact Fin.append_castAdd_natAdd (m := m) (n := n) (f := t)

/-- Each complete physical tape represents at most one history. -/
theorem injective {n : ℕ} {I : Type} (c : PayloadCodec n I) : Function.Injective c.write := by
  intro i j eq
  exact Option.some.inj ((c.read_write i).symm.trans ((congrArg c.read eq).trans (c.read_write j)))

end PayloadCodec

end Cslib.Circuits.Frontier.ShrinkPacking
