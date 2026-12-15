/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedStage

/-!
# Place a weighted iteration in the native stage order

Every summand of the selected weighted family determines adjacent machine stages.
Guess rows and raw refresh fields advance in two separate contiguous regions, while
each next graph and its labeled cursor are allocated after the preceding refreshed routes.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry ShrinkVertexStep BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

namespace FrameLayout

variable (x : FrameLayout) (T : BlockTables K D)

def guessWords := guessRows T.port x.suffix ((T.degrees.headD T.port) :: T.degrees.tail) x.n * 8

def indexWords := x.nodes T * 2 ^ x.suffix * (2 ^ T.port * Fintype.card D)

/-- Advance the graph workspace, guess offset and width bound using the current dimensions. -/
def nextCursor (n : ℕ) := entryCursor n (T.degrees.headD T.port) (x.frontier T)
  (x.work T).arrays.widths.width (x.cursor.guesses + x.guessWords T)
  (T.fieldGrowth * (x.cursor.widthBound + 1))

end FrameLayout

open ForbiddenRows in
omit [Field K] [DecidableEq D] in
/-- The next cursor leaves all preceding routes untouched. -/
theorem Capacity.frontier_le_next (T : BlockTables K D) (x : FrameLayout) :
    x.frontier T ≤ (x.nextCursor T (T.nextBases x.n)).base := by
  dsimp only [FrameLayout.nextCursor, entryCursor, NativeChildGraph.rawGraph,
    NativeNextLabels.frontier, NativeNextLabels.scratchBase, NativeNextLabels.labelBase]
  omega

namespace Stage

def guessWords (s : Stage T v) :=
  guessRows T.port s.suffix ((T.degrees.headD T.port) :: T.degrees.tail) s.n * 8

def indexWords (s : Stage T v) := s.nodes * 2 ^ s.suffix * (2 ^ T.port * Fintype.card D)

def nextCursor (s : Stage T v) := s.layoutArgs.nextCursor T

theorem nextBases (s : Stage T v) : T.nextBases s.n = s.nodes * 2 ^ T.port :=
  congrArg (fun ds => beforeRefresh ds s.n * 2 ^ T.port) (degrees_cons v)

private theorem inputBits (r : ℕ) (v : T.Valid) :
    shrinkBits (T.degrees.headD T.port) (laneBits T.port r T.degrees.tail) =
      laneBits T.port r T.degrees :=
  congrArg (laneBits T.port r) (degrees_cons v).symm

end Stage

/-- Follow a specific weighted summand through precisely the stage list supplied to the program. -/
inductive Encodes (v : T.Valid) (r : ℕ) : {t n : ℕ} →
    {L : Level n T.degree (T.inputLanes r t)} → {F : Level (T.outputBases t n) T.degree r} →
    (VertexIteration T r t L F) → L.Network K → F.Network K → List (Stage T v) → Prop
  | nil {n} (L : Level n T.degree r) (N : L.Network K) : Encodes v r (.nil L) N N []
  | cons {t n} {L : Level n T.degree (T.inputLanes r (t + 1))}
      {A : Level (T.nextBases n) T.degree (T.inputLanes r t)}
      {F : Level (T.outputBases t (T.nextBases n)) T.degree r}
      {block : BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees L A}
      {rest : VertexIteration T r t A F} {N : L.Network K} {M : A.Network K} {P : F.Network K}
      {s : Stage T v} {ss : List (Stage T v)} (choice : T.BlockSelection v block N M)
      (first : Represents choice s) (later : Encodes v r rest M P ss) :
      Encodes v r (.cons block rest) N P (s :: ss)

/-- Successive raw input intervals of the encoded history. -/
def PackedInputs : List (Stage T v) → Prop
  | [] | [_] => True
  | s :: u :: ss =>
    u.cursor = s.nextCursor u.n ∧ u.raw = s.raw + s.indexWords ∧ u.shapes = s.shapes ∧
      PackedInputs (u :: ss)

theorem Encodes.length {t n r : ℕ} {L : Level n T.degree (T.inputLanes r t)}
    {F : Level (T.outputBases t n) T.degree r} {h : VertexIteration T r t L F}
    {N : L.Network K} {P : F.Network K} {xs : List (Stage T v)} (enc : Encodes v r h N P xs) :
    xs.length = t := by
  induction enc with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg Nat.succ ih

/-- The first encoded stage reads the original numbered network and its full input lanes. -/
theorem Encodes.first {t n r : ℕ} {L : Level n T.degree (T.inputLanes r t)}
    {F : Level (T.outputBases t n) T.degree r} {h : VertexIteration T r t L F}
    {N : L.Network K} {P : F.Network K} {s : Stage T v} {ss : List (Stage T v)}
    (enc : Encodes v r h N P (s :: ss)) :
    s.n = n ∧ s.suffix = T.inputLanes r ss.length ∧
      shrinkBits (T.degrees.headD T.port) (laneBits T.port s.suffix T.degrees.tail) =
        T.inputLanes r t ∧ HEq s.A L ∧ HEq s.N N := by
  cases enc with
  | cons choice first later =>
    refine ⟨first.nodes, later.length.symm ▸ first.suffix, ?_, first.inputGraph, first.inputNetwork⟩
    rw [Stage.inputBits _ v, first.suffix]
    rfl

/-- Concrete stage arguments retain both components of the particular decoded tape. -/
def WordTrace (v : T.Valid) (r : ℕ) : (t n : ℕ) → T.IterationTape r t n → List (Stage T v) → Prop
  | 0, _, _, xs => xs = []
  | _ + 1, _, _, [] => False
  | t + 1, n, w, s :: ss =>
    let (head, tail) := w
    let (guesses, indices) := head
    s.n = n ∧ s.suffix = T.inputLanes r t ∧ HEq s.tape guesses ∧ HEq s.rawWords indices ∧
      WordTrace v r t (T.nextBases n) tail ss

/-- Materialize the same stage sequence as word replay while retaining a fixed-grid
certificate at every selected refresh when the decoder supplies it. -/
theorem encode_iteration_annotated_words {requireGrid : Prop} {t n r : ℕ}
    {L : Level n T.degree (T.inputLanes r t)}
    {F : Level (T.outputBases t n) T.degree r} (hist : VertexIteration T r t L F)
    (N : L.Network K) (P : F.Network K) {tape : T.IterationTape r t n}
    (chosen : hist.MatchesAnnotatedWords T requireGrid v N P tape)
    (cursor : Cursor) (raw shapes : ℕ) :
    ∃ xs, Encodes v r hist N P xs ∧ Adjacent xs ∧ PackedInputs xs ∧ WordTrace v r t n tape xs ∧
      (requireGrid → ∀ s ∈ xs, s.FollowsFixedGrid) ∧
      ∀ s ss, xs = s :: ss → s.cursor = cursor ∧ s.raw = raw ∧ s.shapes = shapes := by
  induction hist generalizing cursor raw with
  | nil L =>
    cases chosen
    exact ⟨[], .nil L N, trivial, trivial, rfl, by simp, by simp⟩
  | @cons t n L A F hn nl block rest ih =>
    obtain ⟨M, choice, exactWords, grid, later⟩ := chosen
    obtain ⟨s, sc, sr, sh, first, retainsGrid⟩ := exists_stage_with_grid choice cursor raw shapes
    obtain ⟨xs, enc, adjacent, packed, trace, fixed, origin⟩ :=
      ih M P later (s.nextCursor (T.nextBases n)) (raw + s.indexWords)
    refine ⟨s :: xs, .cons choice first enc, ?_, ?_, ?_, ?_, ?_⟩
    · cases xs with
      | nil => trivial
      | cons u us =>
        obtain ⟨uc, _, _⟩ := origin u us rfl
        cases enc with
        | cons ch second tail =>
          have nodes : u.n = s.nodes * 2 ^ T.port := by
            rw [← s.nextBases, first.nodes, second.nodes]
          have lanes : shrinkBits (T.degrees.headD T.port)
              (laneBits T.port u.suffix T.degrees.tail) = s.suffix := by
            rw [Stage.inputBits _ v, first.suffix, second.suffix]
            rfl
          refine ⟨⟨nodes, lanes, second.inputGraph.trans first.outputGraph.symm,
            second.inputNetwork.trans first.outputNetwork.symm, ?_⟩, adjacent⟩
          conv_lhs => rw [uc]
          rw [uc, second.nodes]
          rfl
    · cases xs with
      | nil => trivial
      | cons u us =>
        obtain ⟨uc, ur, ush⟩ := origin u us rfl
        cases enc with
        | cons _ second _ =>
          exact ⟨second.nodes.symm ▸ uc, sr ▸ ur, ush.trans sh.symm, packed⟩
    · exact ⟨first.nodes, first.suffix,
        first.guesses.trans (heq_of_eq (congrArg Prod.fst exactWords)),
        first.rawWords.trans (heq_of_eq (congrArg Prod.snd exactWords)), trace⟩
    · intro yes u belongs
      rcases List.mem_cons.mp belongs with rfl | later
      · exact retainsGrid (grid yes)
      · exact fixed yes u later
    · intro u us same
      cases same
      exact ⟨sc, sr, sh⟩

/-- Materialize the very words accepted by the weighted decoder at each stage. -/
theorem encode_iteration_words {t n r : ℕ} {L : Level n T.degree (T.inputLanes r t)}
    {F : Level (T.outputBases t n) T.degree r} (hist : VertexIteration T r t L F)
    (N : L.Network K) (P : F.Network K) {tape : T.IterationTape r t n}
    (chosen : hist.MatchesWords T v N P tape)
    (cursor : Cursor) (raw shapes : ℕ) :
    ∃ xs, Encodes v r hist N P xs ∧ Adjacent xs ∧ PackedInputs xs ∧ WordTrace v r t n tape xs ∧
      ∀ s ss, xs = s :: ss → s.cursor = cursor ∧ s.raw = raw ∧ s.shapes = shapes := by
  obtain ⟨xs, enc, adjacent, packed, trace, _, origin⟩ :=
    encode_iteration_annotated_words hist N P (chosen.annotated T) cursor raw shapes
  exact ⟨xs, enc, adjacent, packed, trace, origin⟩

/-- Every selected history admits a tape consisting of its actual block words. -/
theorem exists_matching_tape {r k m : ℕ} {A : Level m T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k m) T.degree r} (h : VertexIteration T r k A F)
    (N : A.Network K) (P : F.Network K) (sel : h.HasSelections T v N P) :
    ∃ w, h.MatchesWords T v N P w := by
  induction h with
  | nil => exact ⟨(), sel⟩
  | cons _ _ ih =>
    obtain ⟨M, ⟨choice⟩, later⟩ := sel
    obtain ⟨tail, tailMatch⟩ := ih M P later
    exact ⟨(choice.words T, tail), M, choice, rfl, tailMatch⟩

/-- For any public starting addresses the actual selected summand has a physically linked
stage list, of exactly the iteration depth. -/
theorem encode_iteration {t n r : ℕ} {L : Level n T.degree (T.inputLanes r t)}
    {F : Level (T.outputBases t n) T.degree r} (hist : VertexIteration T r t L F)
    (N : L.Network K) (P : F.Network K) (chosen : hist.HasSelections T v N P)
    (cursor : Cursor) (raw shapes : ℕ) :
    ∃ xs, Encodes v r hist N P xs ∧ Adjacent xs ∧ PackedInputs xs ∧
      ∀ s ss, xs = s :: ss → s.cursor = cursor ∧ s.raw = raw ∧ s.shapes = shapes := by
  obtain ⟨w, matchW⟩ := exists_matching_tape hist N P chosen
  obtain ⟨xs, enc, adj, packed, _, start⟩ :=
    encode_iteration_words hist N P matchW cursor raw shapes
  exact ⟨xs, enc, adj, packed, start⟩

omit [Field K] in
private theorem width_transport {n n' r r' d : ℕ} {A : Level n d r} {A' : Level n' d r'}
    {N : A.Network K} {N' : A'.Network K} (hn : n = n') (hr : r = r')
    (hg : HEq A A') (hm : HEq N N') (W : ℕ) (original : ∀ e, N'.width e ≤ W) :
    ∀ e, N.width e ≤ W := by
  subst n' r'
  cases eq_of_heq hg
  cases eq_of_heq hm
  exact original

/-- The initial width cap and the public growth factor suffice at every selected stage. -/
theorem Encodes.widths {t n r : ℕ} {L : Level n T.degree (T.inputLanes r t)}
    {F : Level (T.outputBases t n) T.degree r} {h : VertexIteration T r t L F}
    {N : L.Network K} {P : F.Network K} {xs : List (Stage T v)} (enc : Encodes v r h N P xs)
    (W : ℕ) (old : ∀ a, N.width a ≤ W) (packed : PackedInputs xs)
    (cap : ∀ s ss, xs = s :: ss → s.cursor.widthBound = W) :
    ∀ s ∈ xs, (∀ a, s.N.width a ≤ s.cursor.widthBound) ∧
      ∀ a, s.network.width a ≤ T.fieldGrowth * (s.cursor.widthBound + 1) := by
  induction enc generalizing W with
  | nil => simp
  | @cons k n L A F block rest N M P s ss choice first later ih =>
    have current := cap s ss rfl
    let next := T.fieldGrowth * (W + 1)
    have bound (a) : M.width a ≤ next := (Nat.le_succ _).trans (choice.growth W old a)
    intro u hu
    rcases List.mem_cons.mp hu with eq | inTail
    · subst u
      rw [current]
      refine ⟨width_transport first.nodes ?_ first.inputGraph first.inputNetwork W old,
        width_transport ?_ first.suffix first.outputGraph first.outputNetwork next bound⟩
      · rw [Stage.inputBits _ v, first.suffix]
        rfl
      · exact s.nextBases.symm.trans (congrArg T.nextBases first.nodes)
    · cases ss with
      | nil => simp at inTail
      | cons b bs =>
        obtain ⟨bc, _, _, tail⟩ := packed
        apply ih next bound tail _ u inTail
        intro a as eq
        cases eq
        rw [bc]
        exact congrArg (fun W => T.fieldGrowth * (W + 1)) current

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
