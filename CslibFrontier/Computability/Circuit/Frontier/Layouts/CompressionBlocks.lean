/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Basic
import CslibFrontier.Tactic.FinsetCard
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Ordered cut-bounded block partitions of multigraphs

`CompressionBlocks` contains the block data shared by order-sensitive and weight-capped
compressions. Disjoint blocks can be concatenated when the cut of their union fits the
budget. The quotient preserves the cuts of unions of blocks and the degrees of individual blocks.
-/

public section

namespace Cslib.Circuits.Frontier.Multigraph

open Set

variable {V E : Type*}

/-- A partition of a multigraph into nonempty vertex lists whose cuts have `Set.ncard` at most
`d`. -/
structure CompressionBlocks (G : Multigraph V E) (d : ℕ) where
  /-- The blocks. -/
  blocks : Finset (List V)
  /-- Every vertex lies in a block. -/
  exists_mem : ∀ v, ∃ B ∈ blocks, v ∈ B
  /-- Blocks sharing a vertex are equal. -/
  eq_of_mem : ∀ B ∈ blocks, ∀ B' ∈ blocks, ∀ v ∈ B, v ∈ B' → B = B'
  /-- A block lists each of its vertices once. -/
  nodup : ∀ B ∈ blocks, B.Nodup
  /-- Blocks are nonempty. -/
  ne_nil : ∀ B ∈ blocks, B ≠ []
  /-- Every block has finite boundary, even if the graph contains infinitely many
  edges internal to a block. -/
  finite_edgeCut : ∀ B ∈ blocks, (G.edgeCut {v | v ∈ B}).Finite
  /-- At most `d` edges leave a block. -/
  ncard_edgeCut_le : ∀ B ∈ blocks, (G.edgeCut {v | v ∈ B}).ncard ≤ d

namespace CompressionBlocks

variable {G : Multigraph V E} {d : ℕ}

/-- The singleton partition of a graph of degree at most the cut budget. -/
def singletons [Fintype V] [DecidableEq V] [Finite E] (hG : G.MaxDegreeLE d) :
    CompressionBlocks G d where
  blocks := Finset.univ.image fun v => [v]
  exists_mem v := ⟨[v], Finset.mem_image_of_mem _ (Finset.mem_univ v),
    List.mem_singleton_self v⟩
  eq_of_mem := by simp
  nodup := by simp
  ne_nil := by simp
  finite_edgeCut := fun _ _ => Set.toFinite _
  ncard_edgeCut_le := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, List.mem_singleton]
    intro v
    refine (ncard_le_ncard fun e he => ?_).trans (hG v)
    simp only [mem_edgeCut, mem_ofPred_eq] at he
    rw [mem_incidenceSet]
    tauto

@[simp]
theorem blocks_singletons [Fintype V] [DecidableEq V] [Finite E] (hG : G.MaxDegreeLE d) :
    (singletons hG).blocks = Finset.univ.image (fun v => [v]) := by rfl

variable (c : CompressionBlocks G d)

/-- Concatenating two blocks in `c.blocks` never yields an existing block of `c`. -/
theorem notMem_blocks_append {B B' : List V} (hB : B ∈ c.blocks) (hB' : B' ∈ c.blocks) :
    B ++ B' ∉ c.blocks := by
  intro hm
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil B (c.ne_nil B hB)
  have heq := c.eq_of_mem (B ++ B') hm B hB v (List.mem_append_left _ hv) hv
  have hlen_eq := congrArg List.length heq
  rw [List.length_append] at hlen_eq
  have := List.length_pos_of_ne_nil (c.ne_nil B' hB')
  omega

/-- Concatenating distinct blocks decreases the block count by one. -/
theorem card_insert_append_erase_add_one [DecidableEq V] {B B' : List V}
    (hB : B ∈ c.blocks) (hB' : B' ∈ c.blocks) (hne : B ≠ B') :
    (insert (B ++ B') ((c.blocks.erase B).erase B')).card + 1 = c.blocks.card := by
  finset_card [c.notMem_blocks_append hB hB']

/-- Each old block is contained in a block after concatenating two blocks. -/
theorem exists_mergedBlock_superset [DecidableEq V] {B B' C : List V}
    (hB : B ∈ c.blocks) (hB' : B' ∈ c.blocks) (hC : C ∈ c.blocks) :
    ∃ D ∈ insert (B ++ B') ((c.blocks.erase B).erase B'), ∀ v ∈ C, v ∈ D := by
  by_cases h : C = B ∨ C = B'
  · refine ⟨B ++ B', Finset.mem_insert_self _ _, ?_⟩
    rcases h with rfl | rfl <;> intro v hv <;> simp [hv]
  · rw [not_or] at h
    exact ⟨C, Finset.mem_insert.2 (Or.inr (Finset.mem_erase.2
      ⟨h.2, Finset.mem_erase.2 ⟨h.1, hC⟩⟩)), fun v hv => hv⟩

/-- Concatenate two distinct blocks when the cut of their union fits the budget. -/
def merge [DecidableEq V] {B B' : List V} (hB : B ∈ c.blocks) (hB' : B' ∈ c.blocks)
    (hne : B ≠ B') (hcut : (G.edgeCut ({v | v ∈ B} ∪ {v | v ∈ B'})).ncard ≤ d) :
    CompressionBlocks G d where
  blocks := insert (B ++ B') ((c.blocks.erase B).erase B')
  exists_mem v := by
    obtain ⟨C, hC, hv⟩ := c.exists_mem v
    obtain ⟨D, hD, hCD⟩ := c.exists_mergedBlock_superset hB hB' hC
    exact ⟨D, hD, hCD _ hv⟩
  eq_of_mem := by
    simp only [Finset.mem_insert, Finset.mem_erase]
    rintro C (rfl | ⟨hC₁, hC₂, hC⟩) C' (rfl | ⟨hC₁', hC₂', hC'⟩) v hv hv'
    · rfl
    · rw [List.mem_append] at hv
      rcases hv with hv | hv
      · exact (hC₂' (c.eq_of_mem C' hC' B hB v hv' hv)).elim
      · exact (hC₁' (c.eq_of_mem C' hC' B' hB' v hv' hv)).elim
    · rw [List.mem_append] at hv'
      rcases hv' with hv' | hv'
      · exact (hC₂ (c.eq_of_mem C hC B hB v hv hv')).elim
      · exact (hC₁ (c.eq_of_mem C hC B' hB' v hv hv')).elim
    · exact c.eq_of_mem C hC C' hC' v hv hv'
  nodup := by
    simp only [Finset.mem_insert, Finset.mem_erase]
    rintro C (rfl | ⟨-, -, hC⟩)
    · exact List.nodup_append.2 ⟨c.nodup B hB, c.nodup B' hB',
        fun a ha b hb hab => hne (c.eq_of_mem B hB B' hB' a ha (hab ▸ hb))⟩
    · exact c.nodup C hC
  ne_nil := by
    simp only [Finset.mem_insert, Finset.mem_erase]
    rintro C (rfl | ⟨-, -, hC⟩)
    · exact List.append_ne_nil_of_left_ne_nil (c.ne_nil B hB) _
    · exact c.ne_nil C hC
  finite_edgeCut := by
    simp only [Finset.mem_insert, Finset.mem_erase]
    rintro C (rfl | ⟨-, -, hC⟩)
    · refine ((c.finite_edgeCut B hB).union (c.finite_edgeCut B' hB')).subset ?_
      intro e
      simp only [Set.mem_union, mem_edgeCut, Set.mem_ofPred_eq, List.mem_append]
      tauto
    · exact c.finite_edgeCut C hC
  ncard_edgeCut_le := by
    simp only [Finset.mem_insert, Finset.mem_erase]
    rintro C (rfl | ⟨-, -, hC⟩)
    · simpa only [List.mem_append, Set.ofPred_or] using hcut
    · exact c.ncard_edgeCut_le C hC

/-- The blocks of a merge replace the two input lists by their concatenation. -/
theorem blocks_merge [DecidableEq V] {B B' : List V} (hB : B ∈ c.blocks) (hB' : B' ∈ c.blocks)
    (hne : B ≠ B') (hcut : (G.edgeCut ({v | v ∈ B} ∪ {v | v ∈ B'})).ncard ≤ d) :
    (c.merge hB hB' hne hcut).blocks = insert (B ++ B') ((c.blocks.erase B).erase B') := by rfl

/-- The block containing a vertex. -/
noncomputable def blockOf (v : V) : c.blocks :=
  ⟨(c.exists_mem v).choose, (c.exists_mem v).choose_spec.1⟩

/-- Every vertex belongs to its assigned block. -/
theorem mem_blockOf (v : V) : v ∈ (c.blockOf v).val :=
  (c.exists_mem v).choose_spec.2

/-- A vertex belongs to a block `B` if and only if `c.blockOf v = B`. -/
theorem mem_iff_blockOf_eq {v : V} {B : c.blocks} : v ∈ B.val ↔ c.blockOf v = B :=
  ⟨fun h => Subtype.ext (c.eq_of_mem _ (c.blockOf v).property _ B.property v (c.mem_blockOf v) h),
    fun h => h ▸ c.mem_blockOf v⟩

/-- The vertices of a block are those it contains. -/
theorem preimage_blockOf_singleton (B : c.blocks) :
    c.blockOf ⁻¹' {B} = {v | v ∈ B.val} := by
  ext v
  simp [c.mem_iff_blockOf_eq]

/-- Distinct blocks are disjoint. -/
theorem disjoint_of_ne {B B' : c.blocks} (h : B ≠ B') :
    Disjoint {v | v ∈ B.val} {v | v ∈ B'.val} :=
  disjoint_left.mpr fun _ hv hv' =>
    h ((c.mem_iff_blockOf_eq.mp hv).symm.trans (c.mem_iff_blockOf_eq.mp hv'))

/-- There are at most as many blocks as vertices. -/
theorem card_blocks_le [Finite V] : c.blocks.card ≤ Nat.card V := by
  calc c.blocks.card = Nat.card c.blocks := by simp
    _ ≤ Nat.card V := Nat.card_le_card_of_surjective c.blockOf fun B =>
      let ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (c.ne_nil B.val B.property)
      ⟨v, c.mem_iff_blockOf_eq.mp hv⟩

/-- The cardinality of `{v | v ∈ B.1}` equals `B.1.length`. -/
theorem ncard_block_eq_length (B : c.blocks) : {v | v ∈ B.val}.ncard = B.val.length := by
  classical
  have : {v | v ∈ B.val} = (B.val.toFinset : Set V) := by ext; simp
  rw [this, ncard_coe_finset, List.toFinset_card_of_nodup (c.nodup B.val B.property)]

/-- An edge lies in the cut of a block `B` exactly when only one of its endpoints lies in `B`. -/
theorem mem_edgeCut_block {B : c.blocks} {e : E} :
    e ∈ G.edgeCut {v | v ∈ B.val} ↔ ¬(c.blockOf (G.src e) = B ↔ c.blockOf (G.tgt e) = B) := by
  simp only [mem_edgeCut, mem_ofPred_eq, c.mem_iff_blockOf_eq]

/-- In a connected multigraph, some edge leaves each block, unless there is only one. -/
theorem edgeCut_nonempty (hG : G.toSimpleGraph.Connected) (two : 1 < Nat.card c.blocks)
    (B : c.blocks) : (G.edgeCut {v | v ∈ B.val}).Nonempty := by
  have := Finite.one_lt_card_iff_nontrivial.mp two
  obtain ⟨B', hB'⟩ := exists_ne B
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (c.ne_nil _ B.property)
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (c.ne_nil _ B'.property)
  refine Multigraph.edgeCut_nonempty hG (S := {v | v ∈ B.val}) (v := w) hu fun h => hB' ?_
  rw [mem_ofPred_eq, c.mem_iff_blockOf_eq] at h
  rw [c.mem_iff_blockOf_eq] at hw
  exact hw.symm.trans h

/-- The *external* edges: those between distinct blocks. -/
@[expose] def external : Set E :=
  {e | c.blockOf (G.src e) ≠ c.blockOf (G.tgt e)}

/-- The edges outside the external edges are those inside a block. -/
theorem compl_external : c.externalᶜ = {e | ∃ B ∈ c.blocks, G.src e ∈ B ∧ G.tgt e ∈ B} := by
  ext e
  simp only [external, mem_compl_iff, mem_ofPred_eq, not_not]
  constructor
  · intro h
    exact ⟨_, (c.blockOf (G.src e)).property, c.mem_blockOf _, h ▸ c.mem_blockOf _⟩
  · rintro ⟨B, hB, hs, ht⟩
    rw [(c.mem_iff_blockOf_eq (B := ⟨B, hB⟩)).1 hs, (c.mem_iff_blockOf_eq (B := ⟨B, hB⟩)).1 ht]

/-- The *quotient* of a compression: the multigraph whose vertices are the blocks and whose
edges are the external edges, each joining the blocks of its endpoints. -/
@[expose] noncomputable def quotient : Multigraph c.blocks c.external where
  src e := c.blockOf (G.src e.val)
  tgt e := c.blockOf (G.tgt e.val)

/-- The source of an external edge in the quotient is the block of its source in `G`. -/
@[simp] theorem quotient_src (e : c.external) : c.quotient.src e = c.blockOf (G.src e.val) :=
  rfl

/-- The target of an external edge in the quotient is the block of its target in `G`. -/
@[simp] theorem quotient_tgt (e : c.external) : c.quotient.tgt e = c.blockOf (G.tgt e.val) :=
  rfl

/-- The quotient multigraph is loopless. -/
theorem quotient_loopless : c.quotient.Loopless :=
  fun e => e.property

/-- The cut of a union of whole blocks consists of the edges of the cut of the quotient. -/
theorem edgeCut_preimage (T : Set c.blocks) :
    G.edgeCut (c.blockOf ⁻¹' T) = Subtype.val '' c.quotient.edgeCut T := by
  ext e
  simp only [mem_edgeCut, mem_preimage, mem_image, Subtype.exists, exists_and_right,
    exists_eq_right, quotient_src, quotient_tgt]
  constructor
  · intro h
    exact ⟨fun h' => h (by rw [h']), h⟩
  · exact fun ⟨_, h⟩ => h

/-- **Cuts of unions of whole blocks** are cuts of the quotient. -/
theorem ncard_edgeCut_preimage (T : Set c.blocks) :
    (G.edgeCut (c.blockOf ⁻¹' T)).ncard = (c.quotient.edgeCut T).ncard := by
  rw [c.edgeCut_preimage, ncard_image_of_injective _ Subtype.val_injective]

/-- Edges leaving a block are exactly the original edges incident to it in the quotient. -/
theorem edgeCut_block (B : c.blocks) :
    G.edgeCut {v | v ∈ B.val} = Subtype.val '' c.quotient.incidenceSet B := by
  rw [← c.preimage_blockOf_singleton B, c.edgeCut_preimage,
    edgeCut_singleton _ c.quotient_loopless]

/-- The edges at a block of the quotient are the edges leaving the block. -/
theorem ncard_incidenceSet_quotient (B : c.blocks) :
    (c.quotient.incidenceSet B).ncard = (G.edgeCut {v | v ∈ B.val}).ncard := by
  rw [c.edgeCut_block, ncard_image_of_injective _ Subtype.val_injective]

/-- Every block in the quotient multigraph has degree at most `d`. -/
theorem quotient_maxDegreeLE [Finite E] : c.quotient.MaxDegreeLE d := fun B =>
  (c.ncard_incidenceSet_quotient B).trans_le (c.ncard_edgeCut_le _ B.property)

/-- Intersections of cuts of whole block unions have the same cardinality in the quotient. -/
theorem ncard_crossEdges_preimage (S T : Set c.blocks) :
    (G.edgeCut (c.blockOf ⁻¹' S) ∩ G.edgeCut (c.blockOf ⁻¹' T)).ncard =
      (c.quotient.edgeCut S ∩ c.quotient.edgeCut T).ncard := by
  rw [c.edgeCut_preimage, c.edgeCut_preimage, ← Set.image_inter Subtype.val_injective,
    ncard_image_of_injective _ Subtype.val_injective]

/-- In a connected multigraph with at least two blocks, every block has positive degree in the
quotient. -/
theorem incidenceSet_quotient_nonempty [Finite E] (hG : G.toSimpleGraph.Connected)
    (two : 1 < Nat.card c.blocks) (B : c.blocks) :
    (c.quotient.incidenceSet B).Nonempty := by
  rw [← ncard_pos (toFinite _), c.ncard_incidenceSet_quotient]
  exact (c.edgeCut_nonempty hG two B).ncard_pos

end CompressionBlocks

end Cslib.Circuits.Frontier.Multigraph
