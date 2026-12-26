/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeBlockKeys
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeDeps

/-!
# The dependencies of the halo quantities of a placement history

A selected iteration at a terminal position reads halo quantities (`BlockTables.HaloQuantity`):
the words of its halo (`BlockTables.VertexIteration.haloWords`) and the widths of the arcs of its
width halo at every stage of every block. Stage `(b, s)` is the level after `s` shrinking steps of
block `b`, and stage `(b + 1, 0)` the level after the refresh of block `b`. The rank of a quantity
(`BlockTables.HaloQuantity.rank`) is `0` for a word and orders the stages of the widths.

The *dependencies* of a halo quantity (`BlockTables.VertexIteration.deps`) are fixed by the
placement history alone. A width after a shrinking step of the first block depends on the
quantities its step reads (`ShrinkVertexHistory.depsAt`), embedded by `BlockTables.shrinkQuantity`.
A width after the refresh of the first block depends on its refresh keys (`BlockTables.refreshDeps`,
through `BlockTables.refreshKeys`): the pre-refresh widths of the old darts of its region and the
refresh words of that region. A width at a later stage depends on its dependencies in the
remaining blocks. Words and widths at stage `(0, 0)` have no dependencies.

For terminal arcs `W` and terminal positions `X`, the quantities of the halo
(`BlockTables.VertexIteration.quantities`) list its words and the widths of its width halo, sorted
by rank. The dependencies of a listed width are listed, at a smaller rank.

## Main definitions

* `BlockTables.HaloQuantity.rank`: the stage of a halo quantity, `0` for a word.
* `BlockTables.refreshDeps`, `BlockTables.VertexIteration.deps`: the dependencies of a width.
* `BlockTables.VertexIteration.quantities`: the quantities of a halo, sorted by rank
  (`BlockTables.VertexIteration.pairwise_quantities`).

## Main results

* `BlockTables.VertexIteration.deps_mem_quantities`: the dependencies of a listed width are
  listed, at a smaller rank.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

/-! ### The rank of a halo quantity -/

variable {K D : Type} [Fintype D] {T : BlockTables K D}

/-- **The stage of a halo quantity**: `0` for a word, and `1 +` the index of the stage for a
width, with `T.degrees.length + 1` stages per block. -/
def HaloQuantity.rank {r k n : ℕ} : T.HaloQuantity r k n → ℕ
  | .word _ => 0
  | .width b s _ => b * (T.degrees.length + 1) + s + 1

/-- Lifting a width to one more block raises its rank by the stages of one block. -/
private theorem HaloQuantity.rank_lift {r k n : ℕ} {q : T.HaloQuantity r k (T.nextBases n)}
    (hq : q.rank ≠ 0) : q.lift.rank = q.rank + (T.degrees.length + 1) := by
  rcases q with q | ⟨b, s, a⟩
  · exact absurd rfl hq
  · simp only [HaloQuantity.lift, HaloQuantity.rank]
    ring

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

end

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

/-! ### Dependencies -/

variable {K D : Type} [Fintype D] {T : BlockTables K D} (e : D ≃ Fin (Fintype.card D)) {r : ℕ}

/-- **The dependencies of a restored width** of a block: the refresh keys at the source position
of the arc numbered `a`, that is the pre-refresh widths of the old darts of the region of that
position and the refresh words of the region; none if `a` numbers no arc. -/
noncomputable def refreshDeps {k n : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r (k + 1))}
    {A : Level (T.nextBases n) (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
    {hn : 2 ≤ 2 ^ T.port} {nl : ∀ j i, T.graph.neighbor j i ≠ j}
    (block : BlockVertexHistory T.graph hn nl T.slots T.degrees L A) (a : ℕ) :
    List (T.HaloQuantity r (k + 1) n) :=
  match decodeArc (T.nextBases n) (2 ^ T.degrees.headD T.port) (T.inputLanes r k) a with
  | none => []
  | some b => refreshKeys e block (site b)

namespace VertexIteration

/-- **The dependencies of a halo quantity.** A width at stage `(0, s + 1)` depends on the
quantities that step `s + 1` of the first block reads, a width at stage `(1, 0)` on the refresh
keys of the first block, and a width at a later stage on its dependencies in the remaining blocks.
Words and widths at stage `(0, 0)` have no dependencies. -/
noncomputable def deps : {k n : ℕ} →
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)} →
    {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r} →
    VertexIteration T r k L F → T.HaloQuantity r k n → List (T.HaloQuantity r k n)
  | _, _, _, _, .nil _, _ => []
  | _ + 1, _, _, _, .cons _ _, .word _ => []
  | _ + 1, _, _, _, .cons block _, .width 0 s a =>
    (block.shrinking.depsAt s a).map (shrinkQuantity T)
  | _ + 1, _, _, _, .cons block rest, .width (b + 1) s a =>
    if b = 0 ∧ s = 0 then refreshDeps e block a
    else (deps rest (.width b s a)).map HaloQuantity.lift

/-- Words have no dependencies. -/
@[simp] theorem deps_word {k n : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
    {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
    (history : VertexIteration T r k L F) (q : T.IterationWord r k n) :
    history.deps e (.word q) = [] := by
  cases history <;> rfl

/-! ### The quantities of a halo -/

open Classical PlacementTable.NativeBlock in
/-- **The halo words of a placement history**, as a list. -/
noncomputable def wordList : {k n : ℕ} →
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)} →
    {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r} → VertexIteration T r k L F →
    Set (Arc (T.outputBases k n) (2 ^ T.degrees.headD T.port) r) →
    Set (Fin (T.outputBases k n) × BitString r) → List (T.IterationWord r k n)
  | _, _, _, _, .nil _, _, _ => []
  | _ + 1, _, _, _, .cons block rest, W, X =>
    ((Finset.univ.filter (· ∈ blockWords e block (rest.need W X)
        {y | rest.place y ∈ X})).toList.map Sum.inl : List (Fin _ ⊕ _)) ++
      (wordList rest W X).map Sum.inr

/-- **The widths of the width halo** of a placement history, as halo quantities: the arcs of the
width halo at every stage of every block, and the arcs of `W` at the terminal stage. -/
noncomputable def widthList : {k n : ℕ} →
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)} →
    {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r} → VertexIteration T r k L F →
    Set (Arc (T.outputBases k n) (2 ^ T.degrees.headD T.port) r) →
    Set (Fin (T.outputBases k n) × BitString r) → List (T.HaloQuantity r k n)
  | _, _, _, _, .nil _, W, _ => (arcNums W).map (.width 0 0)
  | _ + 1, _, _, _, .cons block rest, W, X =>
    (block.shrinking.widthList (block.midArcs (rest.need W X) {y | rest.place y ∈ X})
        (RefreshNumbering.vertices _ _ _ ⁻¹' {y | rest.place y ∈ X})).map
          (fun p => .width 0 p.1 p.2) ++
      (widthList rest W X).map HaloQuantity.lift

variable {k n : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
  {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}

/-- **The quantities of a halo**: its words and the widths of its width halo, sorted by rank. -/
noncomputable def quantities (history : VertexIteration T r k L F)
    (W : Set (Arc (T.outputBases k n) (2 ^ T.degrees.headD T.port) r))
    (X : Set (Fin (T.outputBases k n) × BitString r)) : List (T.HaloQuantity r k n) :=
  ((history.wordList e W X).map HaloQuantity.word ++ history.widthList W X).mergeSort
    fun p q => p.rank ≤ q.rank

/-- The listed words are the halo words. -/
theorem mem_wordList : ∀ {k n : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
    {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
    (history : VertexIteration T r k L F)
    (W : Set (Arc (T.outputBases k n) (2 ^ T.degrees.headD T.port) r))
    (X : Set (Fin (T.outputBases k n) × BitString r)) (q : T.IterationWord r k n),
    q ∈ history.wordList e W X ↔ q ∈ history.haloWords e W X
  | _, _, _, _, .nil _, _, _, q => (q : Empty).elim
  | _ + 1, _, _, _, .cons block rest, W, X, q => by
    refine List.mem_append.trans (or_congr (List.mem_map.trans ?_) (List.mem_map.trans ?_))
    · exact exists_congr fun _ => and_congr (by simp) Iff.rfl
    · exact exists_congr fun _ => and_congr (mem_wordList rest W X _) Iff.rfl

/-- The quantities of a halo are its listed words and its listed widths. -/
theorem mem_quantities (history : VertexIteration T r k L F)
    (W : Set (Arc (T.outputBases k n) (2 ^ T.degrees.headD T.port) r))
    (X : Set (Fin (T.outputBases k n) × BitString r)) (p : T.HaloQuantity r k n) :
    p ∈ history.quantities e W X ↔
      p ∈ (history.wordList e W X).map .word ∨ p ∈ history.widthList W X := by
  simp [quantities]

/-- The quantities of a halo are sorted by rank. -/
theorem pairwise_quantities (history : VertexIteration T r k L F)
    (W : Set (Arc (T.outputBases k n) (2 ^ T.degrees.headD T.port) r))
    (X : Set (Fin (T.outputBases k n) × BitString r)) :
    (history.quantities e W X).Pairwise fun p q => p.rank ≤ q.rank :=
  (List.pairwise_mergeSort (fun _ _ _ h₁ h₂ => by simp at h₁ h₂ ⊢; omega)
    (fun _ _ => by simp; omega) _).imp fun h => by simpa using h

/-- No word is a listed width. -/
theorem word_not_mem_widthList : ∀ {k n : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
    {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
    (history : VertexIteration T r k L F)
    {W : Set (Arc (T.outputBases k n) (2 ^ T.degrees.headD T.port) r)}
    {X : Set (Fin (T.outputBases k n) × BitString r)} (w : T.IterationWord r k n),
    .word w ∉ history.widthList W X
  | _, _, _, _, .nil _, _, _, _, h => by simp [widthList] at h
  | _ + 1, _, _, _, .cons _ rest, _, _, _, h => by
    rcases List.mem_append.mp h with h | h
    · simp at h
    · obtain ⟨q, hq, he⟩ := List.mem_map.mp h
      rcases q with w' | _
      · exact word_not_mem_widthList rest w' hq
      · cases he

/-! ### Listed dependencies -/

/-- A listed width at stage `(0, 0)` is an arc of the width halo. -/
private theorem mem_arcNums_need_of_mem_widthList (history : VertexIteration T r k L F)
    {W : Set (Arc (T.outputBases k n) (2 ^ T.degrees.headD T.port) r)}
    {X : Set (Fin (T.outputBases k n) × BitString r)} {a : ℕ}
    (h : .width 0 0 a ∈ history.widthList W X) : a ∈ arcNums (history.need W X) := by
  cases history with
  | nil => simpa [widthList, need] using! h
  | cons block rest =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨_, _⟩, hp, ⟨⟩⟩ := List.mem_map.mp h
      exact (block.shrinking.mem_widthList_zero).mp hp
    · obtain ⟨q, _, he⟩ := List.mem_map.mp h; rcases q with _ | ⟨_, _, _⟩ <;> cases he

/-- The refresh dependencies of a width listed at stage `(1, 0)` are listed, at stage `(0, 0)`
of the remaining blocks: the pre-refresh widths of the old darts of its region, at the last
shrinking stage of the first block, and the refresh words of that region. -/
private theorem refreshDeps_listed
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r (k + 1))}
    {A : Level (T.nextBases n) (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
    {F : Level (T.outputBases k (T.nextBases n)) (2 ^ T.degrees.headD T.port) r}
    {hn : 2 ≤ 2 ^ T.port} {nl : ∀ j i, T.graph.neighbor j i ≠ j}
    (block : BlockVertexHistory T.graph hn nl T.slots T.degrees L A)
    (rest : VertexIteration T r k A F)
    {W : Set (Arc (T.outputBases k (T.nextBases n)) (2 ^ T.degrees.headD T.port) r)}
    {X : Set (Fin (T.outputBases k (T.nextBases n)) × BitString r)} {a : ℕ}
    (h : .width 0 0 a ∈ rest.widthList W X) :
    ∀ p ∈ refreshDeps e block a,
      (p ∈ ((cons block rest).wordList e W X).map .word ∨
          p ∈ (cons block rest).widthList W X) ∧
        p.rank < (HaloQuantity.width 1 0 a : T.HaloQuantity r (k + 1) n).rank := by
  obtain ⟨c, hc, hd⟩ := decodeArc_of_mem_arcNums (rest.mem_arcNums_need_of_mem_widthList h)
  have hy : ((RefreshNumbering.output block.middle T.graph hn nl T.slots).nodes.symm
      (site c)).1 ∈ RefreshNumbering.regions (rest.need W X) {y | rest.place y ∈ X} :=
    Or.inr ⟨c, hc, rfl⟩
  simp only [refreshDeps, hd, forall_refreshKeys]
  exact ⟨fun _ ha₀ =>
      ⟨Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨(_, _),
        (block.shrinking.mem_widthList_length).mpr
          (mem_arcNums.mpr ⟨_, RefreshNumbering.incidentArcs_mono _
            (Set.singleton_subset_iff.mpr hy) ha₀, rfl⟩), rfl⟩)),
       by simp [HaloQuantity.rank]⟩,
    fun p d =>
      ⟨Or.inl (List.mem_map_of_mem ((mem_wordList e _ _ _ _).mpr
        (Or.inl ⟨_, Or.inr ⟨(_, p, d), ⟨hy, Set.mem_univ _⟩, rfl⟩, rfl⟩))),
       by simp [HaloQuantity.rank]⟩⟩

/-- The dependencies of a listed width are listed, at a smaller rank. -/
private theorem deps_listed : ∀ {k n : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
    {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
    (history : VertexIteration T r k L F)
    {W : Set (Arc (T.outputBases k n) (2 ^ T.degrees.headD T.port) r)}
    {X : Set (Fin (T.outputBases k n) × BitString r)} {b s a : ℕ},
    .width b s a ∈ history.widthList W X → ∀ p ∈ history.deps e (.width b s a),
      (p ∈ (history.wordList e W X).map .word ∨ p ∈ history.widthList W X) ∧
        p.rank < (HaloQuantity.width b s a : T.HaloQuantity r k n).rank
  | _, _, _, _, .nil _, _, _, _, _, _, _, _, hp => by simp [deps] at hp
  | k + 1, n, _, _, .cons block rest, W, X, b, s, a, h, p, hp => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨_, _⟩, hl, ⟨⟩⟩ := List.mem_map.mp h
      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
      obtain ⟨h₁, h₂⟩ := block.shrinking.depsAt_listed hl p' hp'
      rcases p' with ⟨_, _⟩ | ⟨i, c⟩
      · exact ⟨Or.inr (List.mem_append_left _ (List.mem_map_of_mem h₁)),
          by simpa [shrinkQuantity, HaloQuantity.rank] using h₂ _ rfl⟩
      · exact ⟨Or.inl (List.mem_map_of_mem ((mem_wordList e _ _ _ _).mpr
            (Or.inl ⟨_, Or.inl ⟨(i, c), ⟨h₁, Set.mem_univ _⟩, rfl⟩, rfl⟩))),
          by simp [shrinkQuantity, HaloQuantity.rank]⟩
    · obtain ⟨q, hq, he⟩ := List.mem_map.mp h
      rcases q with _ | ⟨b', s', a'⟩; · cases he
      cases he
      by_cases hbs : b' = 0 ∧ s = 0
      · obtain ⟨rfl, rfl⟩ := hbs
        simp only [deps, and_self, ite_true] at hp
        exact refreshDeps_listed e block rest hq p hp
      · simp only [deps, ite_eq_right hbs] at hp
        obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
        obtain ⟨hm, hlt⟩ := deps_listed rest hq p' hp'
        refine ⟨hm.elim (fun hm => by
            obtain ⟨_, hw, rfl⟩ := List.mem_map.mp hm
            exact Or.inl (List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem hw))))
          (fun hm => Or.inr (List.mem_append_right _ (List.mem_map_of_mem hm))), ?_⟩
        change p'.lift.rank < (HaloQuantity.width b' s a : T.HaloQuantity r k _).lift.rank
        rw [HaloQuantity.rank_lift (q := .width b' s a) (by simp [HaloQuantity.rank])]
        rcases p' with _ | ⟨_, _, _⟩
        · exact hlt.trans_le (Nat.le_add_right _ _)
        · rw [HaloQuantity.rank_lift (by simp [HaloQuantity.rank])]
          exact Nat.add_lt_add_right hlt _

/-- **The dependencies of a listed width are listed before it**: they are quantities of the
halo, at a smaller rank. -/
theorem deps_mem_quantities (history : VertexIteration T r k L F)
    (W : Set (Arc (T.outputBases k n) (2 ^ T.degrees.headD T.port) r))
    (X : Set (Fin (T.outputBases k n) × BitString r)) {b s a : ℕ}
    (h : .width b s a ∈ history.quantities e W X) (p : T.HaloQuantity r k n)
    (hp : p ∈ history.deps e (.width b s a)) :
    p ∈ history.quantities e W X ∧
      p.rank < (HaloQuantity.width b s a : T.HaloQuantity r k n).rank := by
  rcases (history.mem_quantities e W X _).mp h with h | h
  · obtain ⟨_, _, ⟨⟩⟩ := List.mem_map.mp h
  · exact (history.deps_listed e h p hp).imp_left (history.mem_quantities e W X p).mpr

end VertexIteration

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
