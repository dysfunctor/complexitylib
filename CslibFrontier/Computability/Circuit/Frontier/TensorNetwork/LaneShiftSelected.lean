/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftWidths

/-!
# Selections on translated tapes agree under translation

Two selections of one placement history, read from translated tapes, with input widths agreeing
under translation, agree under translation at every terminal position, and their output widths
agree under translation.

At a shrinking stage the payload of a translated motif is the translated row of the tape, so the
supply widths agree under translation. At a refresh the word of a translated region is the word of
the region, so the expander widths and templates agree under translation.

## Main results

* `NativeOwnerSchedule.SelectedShrinks.shiftAgree_of_shrinkRowsShift`: a shrinking history.
* `BlockTables.BlockSelection.shiftAgree_of_selectionShift`: a block.
* `NativeOwnerSchedule.SelectedBlocks.shiftAgree_of_tapeShift`: an iteration.
-/

public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan.PortTerm

open RotationMap

/-- **The template of a region is fixed by its old widths and its refresh word**, across two
regions of two indexed terms following the same fixed grid. -/
theorem template_heq_across {X D K : Type} [Fintype D] [Field K] {n : ℕ}
    {G : RotationMap (Fin n) D} {P P' : BundlePlan X n} {t : P.PortTerm (G := G) (K := K)}
    {t' : P'.PortTerm (G := G) (K := K)} {d₀ B s C : ℕ} {rate : ℚ}
    (ip : t.IndexedPayload d₀ B s rate C) (ip' : t'.IndexedPayload d₀ B s rate C) {i₀ : D}
    {S : (z : RefreshTie (Fin n) → Fin (B + 1)) → RefreshTable G (fun a => s * (z a).val) K}
    {dir dir' : X → RefreshTie (Fin n) → Fin (B + 1)} (fg : t.FollowsGrid i₀ S dir)
    (fg' : t'.FollowsGrid i₀ S dir') (x x' : X) (hblock : P.blockWidth x = P'.blockWidth x')
    (hdir : dir x = dir' x')
    (hidx : ∀ e, ((ip.indices x).val e).val = ((ip'.indices x').val e).val) :
    t.width x = t'.width x' ∧ HEq (t.template x) (t'.template x') := by
  refine PortTemplate.heq_of_fields hblock _ _ ((fg.anchor x).trans (fg'.anchor x').symm)
    ((ip.header_eq x).symm.trans (ip'.header_eq x')) ?_ ?_ ?_
    (funext fun e => (ip.payload_eq x e).symm.trans ((hidx e).trans (ip'.payload_eq x' e)))
  · rw [← ip.copies_eq x, ← ip'.copies_eq x', hblock]
  · rw [fg.base x, fg'.base x', hdir]
  · refine (fg.table_eq x).trans ?_
    rw [hdir]
    exact (fg'.table_eq x').symm

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan.PortTerm

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry SixPartyLayout ShrinkVertexStep

/-- Networks on equal levels that are equal up to transport have equal widths. -/
theorem Level.Network.width_eq_of_heq {K : Type} {n d r : ℕ} {F F' : Level n d r} (h : F = F')
    {M : F.Network K} {M' : F'.Network K} (hm : HEq M M') (a : Arc n d r) :
    M.width a = M'.width a := by
  subst h
  cases hm
  rfl

namespace NativeOwnerSchedule.SelectedShrinks

variable {K : Type} [Field K] {S : ShrinkGrid K} {port suffix : ℕ} (s : BitString (port + suffix))

/-- **Two selections of one shrinking history on translated tapes agree under translation**, and
their output widths agree under translation, when their input widths do. -/
theorem shiftAgree_of_shrinkRowsShift : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    {hist : ShrinkVertexHistory port suffix js A C} → {N N' : A.Network K} →
    {M M' : C.Network K} → {words words' : PayloadTape (guessRows port suffix js n)} →
    (sel : SelectedShrinks S port suffix hist N M words) →
    (sel' : SelectedShrinks S port suffix hist N' M' words') →
    words' = shrinkRowsShift port suffix js n s words →
    (∀ a, N'.width (shiftNum (historyLaneEmbed port suffix js s) a) = N.width a) →
    (∀ v, sel.ShiftAgree s sel' v) ∧ ∀ a, M'.width (shiftNum s a) = M.width a
  | [], _, _, _, _, _, _, _, _, _, _, .nil .., .nil .., _, hw => ⟨fun _ => trivial, hw⟩
  | j :: js, n, _, _, _, N, N', _, _, words, words',
      .cons (step := step) term order _ grid stored later,
      .cons term' order' _ grid' stored' later', hwords, hw => by
    let t := historyLaneEmbed port suffix js s
    have hin := step.inputWidth_shiftDart t hw
    have hchoice (mo : step.geometry.Motif) (p : Supply) :
        ((grid'.choice (step.geometry.shiftMotif t mo)).val p).val =
          ((grid.choice mo).val p).val := by
      obtain ⟨i, rfl⟩ := step.motifAt.surjective mo
      rw [← motifAt_rowShift, stored', stored, hwords]
      have h := shrinkRowsShift_castAdd port suffix j js n s words
        (rowShift n j (laneBits port suffix js) (3 * quarter (2 ^ j)) t i)
      exact congrFun (h.trans (congrArg (fun i => words (Fin.castAdd _ i))
        (rowShift_rowShift n j (laneBits port suffix js) (3 * quarter (2 ^ j)) t i))) _
    have hdemand (m : step.geometry.Motif) :
        term'.order.demandAt (WidthNetwork.width (step.inputNetwork N'))
            (step.geometry.shiftMotif t m) =
          term.order.demandAt (WidthNetwork.width (step.inputNetwork N)) m := by
      rw [order, order']
      exact demandAt_laneShift step.geometry step.commute t m fun e _ => hin e
    have hwidth (m : step.geometry.Motif) :
        term'.width (step.geometry.shiftMotif t m) = term.width m :=
      grid.width_eq_of_demand S grid' (hdemand m) (hchoice m)
    have hwords' : words' ∘ Fin.natAdd _ =
        shrinkRowsShift port suffix js _ s (words ∘ Fin.natAdd _) := by
      rw [hwords]
      exact shrinkRowsShift_comp_natAdd port suffix j js n s words
    have hrest := shiftAgree_of_shrinkRowsShift later later' hwords'
      (step.outputWidth_shift t hwidth)
    exact ⟨fun v => ⟨hrest.1 v, fun _ => ⟨fun e _ => hin e, fun mo _ _ p => hchoice mo p⟩⟩,
      hrest.2⟩

end NativeOwnerSchedule.SelectedShrinks

namespace BlockTables.BlockSelection

open NativeOwnerSchedule PortRefresh RefreshNumbering BundlePlan.PortTerm

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {n suffix : ℕ}
  {A : Level n B.degree (laneBits B.port suffix B.degrees)}
  {F : Level (B.nextBases n) B.degree suffix}
  {history : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees A F}
  {input input' : A.Network K} {output output' : F.Network K}

/-- **Two selections of one block on translated tapes agree under translation** at every
position, and their output widths agree under translation, when both follow the fixed grid and
their input widths agree under translation by the block lane. -/
theorem shiftAgree_of_selectionShift (choice : B.BlockSelection valid history input output)
    (choice' : B.BlockSelection valid history input' output')
    (shrinking : SelectedShrinks B.grid B.port suffix history.shrinking input choice.middle
      choice.tape)
    (shrinking' : SelectedShrinks B.grid B.port suffix history.shrinking input' choice'.middle
      choice'.tape)
    (t : BitString suffix) (hwords : choice'.words B = B.selectionShift t (choice.words B))
    (hg : choice.FollowsFixedGrid B) (hg' : choice'.FollowsFixedGrid B)
    (hw : ∀ a, input'.width (shiftNum (BlockVertexHistory.blockLaneEmbed B.port suffix B.degrees t)
      a) = input.width a) :
    (∀ v, choice.ShiftAgree choice' shrinking shrinking' t v) ∧
      ∀ a, output'.width (shiftNum t a) = output.width a := by
  have htape : choice'.tape = shrinkRowsShift B.port suffix B.degrees n
      (refreshLaneEmbed B.port suffix t) choice.tape := congrArg Prod.fst hwords
  have hidx (y : Fin (beforeRefresh B.degrees n) × BitString suffix) (e : Fin (2 ^ B.port) × D) :
      ((choice'.indexed.indices y).val e).val =
        ((choice.indexed.indices (shiftNum t y)).val e).val :=
    congrFun (congrFun (congrArg Prod.snd hwords) y) e
  obtain ⟨hagree, hmid⟩ := shrinking.shiftAgree_of_shrinkRowsShift _ shrinking' htape hw
  have hblock := blockWidth_shift history.middle t hmid
  have hwidth (y : Fin (beforeRefresh B.degrees n) × BitString suffix) :
      choice'.term.width (shiftNum t y) = choice.term.width y := funext fun e => by
    rw [width_eq_indexed choice'.indexed, width_eq_indexed choice.indexed, hidx,
      shiftNum_shiftNum_self, hblock y]
  obtain ⟨dir, hdir, fg⟩ := hg
  obtain ⟨dir', hdir', fg'⟩ := hg'
  have hdirs (y : Fin (beforeRefresh B.degrees n) × BitString suffix) :
      dir' (shiftNum t y) = dir y :=
    funext fun a => Fin.ext (by rw [hdir', hdir, hblock y])
  have htemplate (y : Fin (beforeRefresh B.degrees n) × BitString suffix) :=
    (template_heq_across choice'.indexed choice.indexed fg' fg (shiftNum t y) y (hblock y)
      (hdirs y) fun e => by rw [hidx, shiftNum_shiftNum_self]).2
  have hregion (y : Fin (beforeRefresh B.degrees n) × BitString suffix) (k j : Fin (2 ^ B.port)) :
      (plan history.middle choice'.middle).width ((base history.middle).symm (shiftNum t y, k)) j =
        (plan history.middle choice.middle).width ((base history.middle).symm (y, k)) j := by
    rw [base_symm_shiftNum history.middle t (y, k)]
    exact planWidth_shift history.middle t hmid _ _ _
  refine ⟨fun v => ⟨⟨fun k j => ⟨planWidth_shift history.middle t hmid _ k j, hregion _ k j⟩,
    hwidth _, htemplate _⟩, fun w _ => hagree w, fun w _ => levelRecWidth_shiftNum _ _ w _ _
      fun _ => hmid _⟩, fun a => ?_⟩
  rw [Level.Network.width_eq_of_heq history.restored.symm choice'.output,
    Level.Network.width_eq_of_heq history.restored.symm choice.output]
  exact termNetwork_width_shift history.middle t valid.portOrder valid.loopless B.slots hmid
    choice.term choice'.term hwidth a

end BlockTables.BlockSelection

namespace NativeOwnerSchedule.SelectedBlocks

open BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {r : ℕ} (s : BitString r)

/-- **Two selections of one iteration on translated tapes agree under translation** at every
terminal position, and their output widths agree under translation, when both follow the fixed
grid and their input widths agree under translation by the lane of `s`. -/
theorem shiftAgree_of_tapeShift : {depth n : ℕ} → {A : Level n B.degree (B.inputLanes r depth)} →
    {F : Level (B.outputBases depth n) B.degree r} →
    {history : VertexIteration B r depth A F} → {input input' : A.Network K} →
    {output output' : F.Network K} → {tape tape' : B.IterationTape r depth n} →
    (sel : SelectedBlocks valid r history input output tape) →
    (sel' : SelectedBlocks valid r history input' output' tape') →
    tape' = B.tapeShift s depth n tape → sel.AllFollowGrid → sel'.AllFollowGrid →
    (∀ a, input'.width (shiftNum (B.iterationLaneEmbed r depth s) a) = input.width a) →
    (∀ x, sel.ShiftAgree s sel' x) ∧ ∀ a, output'.width (shiftNum s a) = output.width a
  | 0, _, _, _, _, _, _, _, _, _, _, .nil .., .nil .., _, _, _, hw => ⟨fun _ => trivial, hw⟩
  | depth + 1, _, _, _, _, _, _, _, _, _, _, .cons choice words shrinking later,
      .cons choice' words' shrinking' later', htape, hg, hg', hw =>
    have hsel : choice'.words B = B.selectionShift (B.iterationLaneEmbed r depth s)
        (choice.words B) :=
      words'.trans ((congrArg Prod.fst htape).trans
        (congrArg (B.selectionShift (B.iterationLaneEmbed r depth s)) words.symm))
    have hblock := BlockSelection.shiftAgree_of_selectionShift choice choice' shrinking
      shrinking' _ hsel hg.1 hg'.1 hw
    have hrest := shiftAgree_of_tapeShift later later' (congrArg Prod.snd htape) hg.2 hg'.2
      hblock.2
    ⟨fun x => ⟨hrest.1 x, fun mid => hblock.1 mid.val⟩, hrest.2⟩

end NativeOwnerSchedule.SelectedBlocks

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
