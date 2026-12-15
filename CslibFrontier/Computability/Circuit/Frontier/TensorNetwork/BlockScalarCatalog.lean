/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockTables

/-! # Finite scalar indices for a fixed compressor over any field -/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

open SixPartyLayout RotationMap PartyTensor PortRefresh

variable {K D : Type} [Field K] [Fintype D] (T : BlockTables K D)

/-- A single injective numbering for the shrinking and port entries. Including zero
and one makes the list nonempty even when there are no selectors. -/
structure ScalarCatalog where
  /-- Number of distinct scalar labels. -/
  size : ℕ
  /-- The field element associated to a label. -/
  scalar : Fin size ↪ K
  /-- The zero element can be named. -/
  zero : (0 : K) ∈ Set.range scalar
  /-- The unit element can be named. -/
  one : (1 : K) ∈ Set.range scalar
  /-- Every shrinking entry has a label. -/
  shrink : ∀ z i, T.grid.scalar z i ∈ Set.range scalar
  /-- Every port entry has a label. -/
  refresh : ∀ z k v x y, (T.table z).entry k v x y ∈ Set.range scalar

variable {T} in
/-- Distinct labels for zero and one allow the same two-way control as in a finite field. -/
theorem ScalarCatalog.two_le_size (C : T.ScalarCatalog) : 2 ≤ C.size := by
  obtain ⟨i, hi⟩ := C.zero
  obtain ⟨j, hj⟩ := C.one
  have hne : i.val ≠ j.val := by
    intro he
    exact zero_ne_one (hi.symm.trans ((congrArg C.scalar (Fin.ext he)).trans hj))
  omega

/-- Only the two fixed table families contribute scalars. Arbitrarily many
repetitions of a block can use the same catalog. -/
theorem nonempty_scalarCatalog : Nonempty T.ScalarCatalog := by
  classical
  let I := Σ z, EntryIndex (T.grid.shape z).width (fun e => T.grid.power * (z e).val)
  let J := Σ z, Σ k : Fin (T.table z).count, Σ v : Fin (2 ^ T.port),
    WireEnds tieSrc tieDst (fun a => T.power * (z a).val) v ×
      ((e : T.graph.PortArcs v) → BitString ((T.table z).width k e.val))
  let a : Bool ⊕ I ⊕ J → K := Sum.elim (fun b => if b then 1 else 0)
    (Sum.elim (fun i => T.grid.scalar i.1 i.2)
      (fun j => (T.table j.1).entry j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2))
  let := (Set.finite_range a).fintype
  let e := (Fintype.equivFin (Set.range a)).symm
  let scalar := e.toEmbedding.trans (Function.Embedding.subtype _)
  have covers (i) : a i ∈ Set.range scalar :=
    ⟨e.symm ⟨a i, Set.mem_range_self i⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  exact ⟨⟨_, scalar, covers (.inl false), covers (.inl true),
    fun z i => covers (.inr (.inl ⟨z, i⟩)),
    fun z k v x y => covers (.inr (.inr ⟨z, k, v, x, y⟩))⟩⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
