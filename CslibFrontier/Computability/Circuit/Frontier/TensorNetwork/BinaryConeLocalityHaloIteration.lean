/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryConeLocalityHalo

/-!
# The halo of a terminal position through a whole selected iteration

Fix a placement history, a set `W` of terminal arcs and a set `X` of terminal positions. Going
backward through the blocks, the halo collects the regions whose refresh word is read, the
shrinking rows whose payload is read, and the arcs whose widths are read. It depends only on the
placement history, and so only on the public layout bits.

Two selected iterations of one history on the same input network, whose words agree on the halo
of a terminal position, have terminal networks that agree at that position.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open WidthNetwork NativeOwnerSchedule PortRefresh

namespace RefreshNumbering

/-- The old darts leaving or entering one of the designated refresh regions. -/
def incidentArcs {n p r : ℕ} (L : Level n (2 ^ p) (p + r)) (R : Set (Fin n × BitString r)) :
    Set (Arc n (2 ^ p) (p + r)) :=
  {a | (oldSite ((input L).edges a)).1 ∈ R ∨ (base L ((input L).edges a).1).1 ∈ R}

end RefreshNumbering

namespace BlockVertexHistory

variable {K D : Type} {port d₀ pad suffix n : ℕ}
  {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {F : Level (beforeRefresh js n * 2 ^ port) d₀ suffix}
  (place : BlockVertexHistory ports hn nl slots js A F)

/-- The pre-refresh regions whose refresh word is read: the regions of the ports of the
positions of `X`, and the source regions of the arcs of `W`. -/
def regions (W : Set (Arc (beforeRefresh js n * 2 ^ port) d₀ suffix))
    (X : Set (Fin (beforeRefresh js n * 2 ^ port) × BitString suffix)) :
    Set (Fin (beforeRefresh js n) × BitString suffix) :=
  let out := RefreshNumbering.output place.middle ports hn nl slots
  (fun x => (out.nodes.symm x).1) '' X ∪ (fun b => (out.nodes.symm (site b)).1) '' W

/-- The pre-refresh arcs whose widths are read: the old darts leaving or entering a region
whose refresh word is read. -/
def midArcs (W : Set (Arc (beforeRefresh js n * 2 ^ port) d₀ suffix))
    (X : Set (Fin (beforeRefresh js n * 2 ^ port) × BitString suffix)) :
    Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix)) :=
  RefreshNumbering.incidentArcs place.middle (place.regions W X)

/-- The pre-refresh arcs of a region: the old darts leaving or entering it. -/
def regionArcs (y : Fin (beforeRefresh js n) × BitString suffix) :
    Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix)) :=
  RefreshNumbering.incidentArcs place.middle {y}

theorem regionArcs_subset_midArcs {W : Set (Arc (beforeRefresh js n * 2 ^ port) d₀ suffix)}
    {X : Set (Fin (beforeRefresh js n * 2 ^ port) × BitString suffix)}
    {y : Fin (beforeRefresh js n) × BitString suffix} (hy : y ∈ place.regions W X) :
    place.regionArcs y ⊆ place.midArcs W X := by
  have h := Set.singleton_subset_iff.mpr hy
  exact fun _ ha => ha.imp (@h _) (@h _)

/-- **The pre-refresh widths of a region are the widths of its arcs.** Two pre-refresh networks
with the same widths on the arcs `regionArcs y` agree on the widths of the region of `y`. -/
theorem regionWidthsAgree_of_regionArcs {N N' : place.middle.Network K}
    {y : Fin (beforeRefresh js n) × BitString suffix}
    (hw : ∀ a ∈ place.regionArcs y, N.width a = N'.width a) :
    BundlePlan.RegionWidthsAgree (RefreshNumbering.plan place.middle N)
      (RefreshNumbering.plan place.middle N') y := by
  intro k j
  constructor
  · refine hw ((RefreshNumbering.input place.middle).edges.symm ((y, k), j)) (Or.inl ?_)
    rw [Equiv.apply_symm_apply, Set.mem_singleton_iff]
  · refine hw ((RefreshNumbering.input place.middle).edges.symm
      ((RefreshNumbering.base place.middle).symm (y, k), j)) (Or.inr ?_)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Set.mem_singleton_iff]

/-- The pre-refresh positions restored into `X`. -/
def midPositions (X : Set (Fin (beforeRefresh js n * 2 ^ port) × BitString suffix)) :
    Set (Fin (beforeRefresh js n) × BitString (port + suffix)) :=
  {u | RefreshNumbering.vertices place.middle ports hn nl slots u ∈ X}

/-- **The width halo of a block.** The input arcs whose widths a selected block reads to produce
the widths of the arcs of `W` and the local data at the positions of `X`. -/
def need (W : Set (Arc (beforeRefresh js n * 2 ^ port) d₀ suffix))
    (X : Set (Fin (beforeRefresh js n * 2 ^ port) × BitString suffix)) :
    Set (Arc n (2 ^ js.headD port) (laneBits port suffix js)) :=
  place.shrinking.need (place.midArcs W X) (place.midPositions X)

end BlockVertexHistory

/-- Widths pass to networks equal to networks on an equal level. -/
theorem Level.width_eq_of_heq {K : Type} {n d r : ℕ} {F₀ F : Level n d r} (h : F₀ = F)
    {T T' : F₀.Network K} {M M' : F.Network K} (hM : HEq M T) (hM' : HEq M' T')
    {b : Arc n d r} (hT : T.width b = T'.width b) : M.width b = M'.width b := by
  subst h
  cases hM
  cases hM'
  exact hT

namespace BlockTables

open RefreshNumbering

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}

/-- **One block is local on its halo.** Two selections of one placed block following the fixed
grid, whose shrinking rows agree on the row halo, whose refresh words agree on the read regions,
and whose inputs have the same widths on the width halo, have the same local data at every
position of `X` and the same output widths on `W`. -/
theorem BlockSelection.stageAgree_of_halo {v : B.Valid} {n r : ℕ}
    {L : Level n B.degree (laneBits B.port r B.degrees)} {F : Level (B.nextBases n) B.degree r}
    {place : BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L F}
    {N N' : L.Network K} {M M' : F.Network K}
    (c : B.BlockSelection v place N M) (c' : B.BlockSelection v place N' M')
    {sh : SelectedShrinks B.grid B.port r place.shrinking N c.middle c.tape}
    {sh' : SelectedShrinks B.grid B.port r place.shrinking N' c'.middle c'.tape}
    (fc : c.FollowsFixedGrid) (fc' : c'.FollowsFixedGrid)
    {W : Set (Arc (B.nextBases n) B.degree r)} {X : Set (Fin (B.nextBases n) × BitString r)}
    (rows : sh.RowsAgree sh' (place.midArcs W X) (place.midPositions X))
    (hwords : ∀ y ∈ place.regions W X, (c.words B).2 y = (c'.words B).2 y)
    (hN : ∀ a ∈ place.need W X, N.width a = N'.width a) :
    (∀ x ∈ X, c.StageAgree c' sh sh' x) ∧ ∀ b ∈ W, M.width b = M'.width b := by
  obtain ⟨hA, hmid⟩ := rows.agree hN
  have hreg (y) (hy : y ∈ place.regions W X) : BundlePlan.RegionWidthsAgree
      (plan place.middle c.middle) (plan place.middle c'.middle) y :=
    place.regionWidthsAgree_of_regionArcs fun a ha => hmid a (place.regionArcs_subset_midArcs hy ha)
  refine ⟨fun x hx => ?_, fun b hb => ?_⟩
  · have hy : (refreshPort place x).1 ∈ place.regions W X := Or.inl ⟨x, hx, rfl⟩
    refine c.stageAgree_of_words c' fc fc' x (hA _ ?_) (hreg _ hy) (hwords _ hy)
    exact (congrArg (· ∈ X)
      ((vertices place.middle B.graph v.portOrder v.loopless B.slots).apply_symm_apply x)).mpr hx
  · have hy : (refreshPort place (site b)).1 ∈ place.regions W X := Or.inr ⟨b, hb, rfl⟩
    exact Level.width_eq_of_heq place.restored c.output c'.output
      (termNetwork_width_eq place.middle _ _ _ c.term c'.term b (hreg _ hy)
        (c.refresh_of_words c' fc fc' _ (hreg _ hy) (hwords _ hy)).1)

namespace VertexIteration

/-- **The width halo of a placement history.** The input arcs whose widths a selected iteration
reads to produce the widths of the terminal arcs of `W` and the local data at the terminal
positions of `X`. -/
def need {r : ℕ} : {t n : ℕ} → {A : Level n B.degree (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) B.degree r} → VertexIteration B r t A F →
    Set (Arc (B.outputBases t n) B.degree r) → Set (Fin (B.outputBases t n) × BitString r) →
    Set (Arc n B.degree (B.inputLanes r t))
  | _, _, _, _, .nil _, W, _ => W
  | _, _, _, _, .cons block rest, W, X => block.need (rest.need W X) {y | rest.place y ∈ X}

end VertexIteration

end BlockTables

namespace NativeOwnerSchedule.SelectedBlocks

open BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {r : ℕ}

/-- Every selected refresh follows the fixed port grid. -/
def AllFollowGrid : {t n : ℕ} → {A : Level n B.degree (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) B.degree r} → {history : VertexIteration B r t A F} →
    {input : A.Network K} → {output : F.Network K} → {tape : B.IterationTape r t n} →
    SelectedBlocks valid r history input output tape → Prop
  | 0, _, _, _, _, _, _, _, .nil .. => True
  | _ + 1, _, _, _, _, _, _, _, .cons choice _ _ later =>
    choice.FollowsFixedGrid B ∧ AllFollowGrid later
termination_by structural selection => selection

/-- **Decoded selections follow the fixed grid.** Words matched with fixed-grid certificates,
as produced for every summand by `weighted_iteration_decision_with_grid`, carry a selection
whose refreshes all follow the fixed port grid. -/
theorem of_gridWords {t n : ℕ} {A : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r} {history : VertexIteration B r t A F}
    {input : A.Network K} {output : F.Network K} {tape : B.IterationTape r t n}
    (h : history.MatchesGridWords B valid input output tape) :
    ∃ sel : SelectedBlocks valid r history input output tape, sel.AllFollowGrid := by
  induction history with
  | nil =>
    obtain rfl : input = output := h
    exact ⟨.nil input tape, trivial⟩
  | cons _ _ ih =>
    obtain ⟨middle, sel, words, grid, tail⟩ := h
    obtain ⟨shrinking⟩ := SelectedShrinks.of_match B.grid _ _ _ _ sel.matched
    obtain ⟨later, hl⟩ := ih tail
    exact ⟨.cons sel words shrinking later, grid trivial, hl⟩

/-- **Agreement on the halo.** At every block, both selections' shrinking words agree on the
rows of the row halo, and their refresh words agree on the read regions. The halo is that of
the terminal arcs `W` and positions `X`, pulled back through the later blocks. -/
inductive HaloAgree : {t n : ℕ} → {A : Level n B.degree (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) B.degree r} → {history : VertexIteration B r t A F} →
    {N N' : A.Network K} → {M M' : F.Network K} → {tape tape' : B.IterationTape r t n} →
    SelectedBlocks valid r history N M tape → SelectedBlocks valid r history N' M' tape' →
    Set (Arc (B.outputBases t n) B.degree r) → Set (Fin (B.outputBases t n) × BitString r) →
    Prop
  /-- Without blocks there is nothing to compare. -/
  | nil {n : ℕ} {A : Level n B.degree r} (N N' : A.Network K) (tape tape' : B.IterationTape r 0 n)
      (W : Set (Arc n B.degree r)) (X : Set (Fin n × BitString r)) :
      HaloAgree (.nil N tape) (.nil N' tape') W X
  /-- The first block agrees on its halo and the remaining blocks agree. -/
  | cons {t n : ℕ} {L : Level n B.degree (B.inputLanes r (t + 1))}
      {A : Level (B.nextBases n) B.degree (B.inputLanes r t)}
      {F : Level (B.outputBases t (B.nextBases n)) B.degree r}
      {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A}
      {rest : VertexIteration B r t A F}
      {input input' : L.Network K} {mid mid' : A.Network K} {output output' : F.Network K}
      {tape tape' : B.IterationTape r (t + 1) n}
      {choice : B.BlockSelection valid block input mid}
      {choice' : B.BlockSelection valid block input' mid'}
      {words : choice.words B = tape.1} {words' : choice'.words B = tape'.1}
      {shrinking : SelectedShrinks B.grid B.port (B.inputLanes r t)
        block.shrinking input choice.middle choice.tape}
      {shrinking' : SelectedShrinks B.grid B.port (B.inputLanes r t)
        block.shrinking input' choice'.middle choice'.tape}
      {later : SelectedBlocks valid r rest mid output tape.2}
      {later' : SelectedBlocks valid r rest mid' output' tape'.2}
      {W : Set (Arc (B.outputBases t (B.nextBases n)) B.degree r)}
      {X : Set (Fin (B.outputBases t (B.nextBases n)) × BitString r)}
      (rows : shrinking.RowsAgree shrinking'
        (block.midArcs (rest.need W X) {y | rest.place y ∈ X})
        (block.midPositions {y | rest.place y ∈ X}))
      (regions : ∀ y ∈ block.regions (rest.need W X) {y | rest.place y ∈ X},
        let (_, refresh) := tape.1
        let (_, refresh') := tape'.1
        refresh y = refresh' y)
      (tail : HaloAgree later later' W X) :
      HaloAgree (.cons choice words shrinking later) (.cons choice' words' shrinking' later') W X

/-- **A selected iteration is local on its halo.** Two selected iterations of one history that
follow the fixed grid and agree on the halo of `W` and `X`, with the same input widths on the
width halo, agree locally at every position of `X` and have the same terminal widths on `W`. -/
theorem HaloAgree.agree {t n : ℕ} {A : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r} {history : VertexIteration B r t A F}
    {N N' : A.Network K} {M M' : F.Network K} {tape tape' : B.IterationTape r t n}
    {sel : SelectedBlocks valid r history N M tape}
    {sel' : SelectedBlocks valid r history N' M' tape'}
    {W : Set (Arc (B.outputBases t n) B.degree r)} {X : Set (Fin (B.outputBases t n) × BitString r)}
    (h : HaloAgree sel sel' W X) (hg : sel.AllFollowGrid) (hg' : sel'.AllFollowGrid)
    (hN : ∀ a ∈ history.need W X, N.width a = N'.width a) :
    (∀ x ∈ X, Agree sel sel' x) ∧ ∀ b ∈ W, M.width b = M'.width b := by
  induction h with
  | nil N N' tape tape' W X => exact ⟨fun x _ => .nil N N' tape tape' x, hN⟩
  | @cons t n L A F block rest input input' mid mid' output output' tape tape' choice choice'
      words words' shrinking shrinking' later later' W X rows regions tail ih =>
    obtain ⟨hstage, hmid⟩ := choice.stageAgree_of_halo choice' hg.1 hg'.1 rows
      (fun y hy => by rw [words, words']; exact regions y hy) hN
    obtain ⟨hA, hM⟩ := ih hg.2 hg'.2 hmid
    refine ⟨fun x hx => .cons (fun y hy => hstage y ?_) (hA x hx), hM⟩
    change rest.place y ∈ X
    rw [hy]
    exact hx

/-- **The terminal tensor is local on the halo.** Two selected iterations of one placement
history on the same input network, which follow the fixed grid and agree on the halo of a
terminal position `x`, have terminal networks that agree at `x`. -/
theorem HaloAgree.agreeAt_of_input {t n : ℕ} {A : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r} {history : VertexIteration B r t A F}
    {N : A.Network K} {M M' : F.Network K} {tape tape' : B.IterationTape r t n}
    {sel : SelectedBlocks valid r history N M tape}
    {sel' : SelectedBlocks valid r history N M' tape'}
    {x : Fin (B.outputBases t n) × BitString r} (h : HaloAgree sel sel' ∅ {x})
    (hg : sel.AllFollowGrid) (hg' : sel'.AllFollowGrid) : M.AgreeAt M' x :=
  ((h.agree hg hg' fun _ _ => rfl).1 x rfl).agreeAt_of_input

end NativeOwnerSchedule.SelectedBlocks

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
