/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftHistoryBundles
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftIterationAddresses
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftIterationTape
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRefreshDecoder
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshTemplateLocality

/-!
# The bundles of a selected iteration under lane translation

Translating a terminal position of an iteration by a lane `s` translates the output of each block
by the lane `t` of `s` at that block (`BlockTables.iterationLaneEmbed` of `s` through the later
blocks). Two selections of one iteration agree under translation
(`NativeOwnerSchedule.SelectedBlocks.ShiftAgree`) when, at every block:

* the shrinking selections agree under translation by `t` placed above the port bits
  (`NativeOwnerSchedule.SelectedShrinks.ShiftAgree`);
* translation by that lane preserves the widths of the network before the refresh;
* translation by `t` preserves the expander widths and the templates of the selected refresh
  terms.

Selections read from translated tapes (`BlockTables.tapeShift`) whose refreshes follow the fixed
port grid agree under translation when their input widths agree under translation, and their
output widths then agree under translation too. When two selections agree under translation, the
received widths of a terminal position `v` and of its translate agree and the order of the older
records agrees under translation, their bundles at `v` and at its translate shift-match
(`Recipe.Bundle.ShiftMatch`) in lane-invariant stage orders, for banks over one scalar list with
a left inverse. Shift-matching bundles have equal data (`Recipe.Bundle.ShiftMatch.data`); on the
original records, with `AddrOrder.original_shiftCompatible`, this equates the local data extracted
at the two positions (`NativeOwnerSchedule.SelectedBlocks.extract`).

## Main definitions

* `NativeOwnerSchedule.SelectedBlocks.ShiftAgree`: two selections of one iteration agree under
  translation.

## Main results

* `NativeOwnerSchedule.SelectedBlocks.shiftAgree_of_tapeShift`: selections on translated tapes
  agree under translation, and their output widths agree under translation.
* `NativeOwnerSchedule.SelectedBlocks.bundle_shiftMatch`: translated iteration bundles
  shift-match.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe PortRefresh RefreshNumbering

/-! ### One block -/

namespace BlockTables.BlockSelection

open NativeOwnerSchedule

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {n suffix : ℕ}
  {A : Level n (2 ^ B.degrees.headD B.port) (laneBits B.port suffix B.degrees)}
  {F : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) suffix}
  {history : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees A F}
  {input input' : A.Network K} {output output' : F.Network K}
  (choice : B.BlockSelection valid history input output)
  (choice' : B.BlockSelection valid history input' output')
  (shrinking : SelectedShrinks B.grid B.port suffix history.shrinking input choice.middle
    choice.tape)
  (shrinking' : SelectedShrinks B.grid B.port suffix history.shrinking input' choice'.middle
    choice'.tape)
  (t : BitString suffix)

/-- Two selections of one block on translated tapes, both following the fixed grid, with input
widths agreeing under translation by the block lane of `t`: their shrinking selections agree
under translation, translation preserves the widths before the refresh, the expander widths and
the templates, and the output widths agree under translation by `t`. -/
private theorem shiftAgree_of_selectionShift
    (hwords : choice'.words B = B.selectionShift t (choice.words B))
    (hg : choice.FollowsFixedGrid B) (hg' : choice'.FollowsFixedGrid B)
    (hw : ∀ a, input'.width
      (shiftNum (BlockVertexHistory.blockLaneEmbed B.port suffix B.degrees t) a) = input.width a) :
    (shrinking.ShiftAgree (refreshLaneEmbed B.port suffix t) shrinking' ∧
      (∀ a, choice'.middle.width (shiftNum (refreshLaneEmbed B.port suffix t) a) =
        choice.middle.width a) ∧
      ∀ y, choice'.term.width (shiftNum t y) = choice.term.width y ∧
        HEq (choice'.term.template (shiftNum t y)) (choice.term.template y)) ∧
    ∀ a, output'.width (shiftNum t a) = output.width a := by
  rcases history with ⟨middle, shrink, rfl⟩
  obtain ⟨agree, hmid, hout⟩ := selectionShift_widths B t valid.portOrder valid.loopless
    shrinking shrinking' choice.indexed choice'.indexed hwords hw
  have hidx (y : Fin (beforeRefresh B.degrees n) × BitString suffix) (e : Fin (2 ^ B.port) × D) :
      ((choice'.indexed.indices y).val e).val =
        ((choice.indexed.indices (shiftNum t y)).val e).val :=
    congrFun (congrFun (congrArg Prod.snd hwords) y) e
  have hblock := blockWidth_shift middle t hmid
  obtain ⟨dir, hdir, fg⟩ := hg
  obtain ⟨dir', hdir', fg'⟩ := hg'
  refine ⟨⟨agree, hmid, fun y =>
    BundlePlan.PortTerm.template_heq_of_indexed choice'.indexed choice.indexed fg' fg
    (shiftNum t y) y (hblock y) (funext fun a => Fin.ext (by rw [hdir', hdir, hblock y]))
    fun e => by rw [hidx, shiftNum_involutive]⟩, fun a => ?_⟩
  rw [eq_of_heq choice'.output, eq_of_heq choice.output]
  exact hout a

variable {k : ℕ} {scalar : Fin k → K}

/-- The bundles of two selections of one block shift-match at `v` and at its translate by `t`,
when their shrinking selections agree under translation, translation preserves the widths before
the refresh, the expander widths and the templates, and the old address order agrees under
translation. -/
private theorem bundle_shiftMatch (orders : StageOrders) (hinv : orders.LaneInvariant)
    (label : K → ℕ) (hlabel : ∀ i, label (scalar i) = i.val)
    (old : RecordFamily (NumberedPosition n (laneBits B.port suffix B.degrees)))
    (σ : ∀ u, old.Address u ≃
      old.Address (shiftNum (BlockVertexHistory.blockLaneEmbed B.port suffix B.degrees t) u))
    (ord : AddrOrder old)
    (hord : ord.ShiftCompatible (BlockVertexHistory.blockLaneEmbed B.port suffix B.degrees t) σ)
    (hshrink : shrinking.ShiftAgree (refreshLaneEmbed B.port suffix t) shrinking')
    (hmid : ∀ a, choice'.middle.width (shiftNum (refreshLaneEmbed B.port suffix t) a) =
      choice.middle.width a)
    (hterm : ∀ y, choice'.term.width (shiftNum t y) = choice.term.width y ∧
      HEq (choice'.term.template (shiftNum t y)) (choice.term.template y))
    (v : NumberedPosition (B.nextBases n) suffix)
    (bank : (choice.prepared shrinking old).ScalarBank v scalar)
    (bank' : (choice'.prepared shrinking' old).ScalarBank (shiftNum t v) scalar) :
    Bundle.ShiftMatch (choice.bundle orders shrinking old ord v bank)
      (choice'.bundle orders shrinking' old ord (shiftNum t v) bank')
      (history.addrShift t old σ v) (history.fiberShift t v) := by
  have hE := history.addrOrder_shiftCompatible t orders hinv σ hord
  rcases history with ⟨middle, shrink, rfl⟩
  dsimp only [BlockSelection.bundle]
  apply Bundle.ShiftMatch.ofHEq_left; intro bnk
  apply Bundle.ShiftMatch.ofHEq_right; intro bnk'
  obtain ⟨hwidth, htemplate⟩ := hterm
    ((RefreshNumbering.output middle B.graph valid.portOrder valid.loopless B.slots).nodes.symm v).1
  have hleaf := leafBundle_shiftMatch middle B.graph valid.portOrder valid.loopless B.slots v t
    (orders.refresh B.graph _ v) label hlabel
    (fun k j => ⟨planWidth_shift middle t hmid _ k j, by
      rw [base_symm_shiftNum middle t (_, k)]
      exact planWidth_shift middle t hmid _ _ _⟩)
    hwidth htemplate bnk.upper.unrekey bnk'.upper.unrekey
  rw [← hinv.refresh B.graph _ t v] at hleaf
  have hlower (mid : {z // vertices (beforeRefresh B.degrees n) B.port suffix z = v})
      (w : {z // vertices (beforeRefresh B.degrees n) B.port suffix z = shiftNum t v})
      (hw : shiftNum (refreshLaneEmbed B.port suffix t) mid.val = w.val) :
      Bundle.ShiftMatch (shrinking.bundle orders old ord mid.val (bnk.lower mid))
        (shrinking'.bundle orders old ord w.val (bnk'.lower w))
        ((shrink.addrShift _ old σ mid.val).trans (Equiv.cast (congrArg _ hw)))
        ((shrink.fiberShift _ mid.val).trans (Equiv.subtypeEquivRight fun _ => by rw [hw])) := by
    obtain ⟨w, hw'⟩ := w
    dsimp only at hw
    subst hw
    exact shrinking.bundle_shiftMatch _ orders hinv.shrink label hlabel shrinking' old σ ord hord
      hshrink mid.val (levelRecWidth_shiftNum _ _ _ _ _ fun _ => hmid _) _ _
  exact Bundle.ShiftMatch.congr_fiber
    (ρ := PreparedContraction.composeFiberCongr (refreshFiberShift t v) fun mid =>
      (shrink.fiberShift (refreshLaneEmbed B.port suffix t) mid.val).trans
        (Equiv.subtypeEquivRight fun _ => by rw [shiftNum_eq_refreshFiberShift t v mid]))
    (fun _ => rfl) <| Bundle.ShiftMatch.append bnk bnk'
      (Bundle.ShiftMatch.rekey _ _ _ _ _ hleaf (hE v) fun a => by cases a <;> rfl)
      (fun mid => hlower mid _ (shiftNum_eq_refreshFiberShift t v mid))
      fun x => by cases x <;> rfl

end BlockTables.BlockSelection

/-! ### A selected iteration -/

namespace NativeOwnerSchedule.SelectedBlocks

open BlockTables

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {r : ℕ} (s : BitString r)

/-- **Two selections of one iteration agree under translation by `s`**: at every block, with `t`
the lane of `s` at that block (`BlockTables.iterationLaneEmbed`), the shrinking selections agree
under translation by `t` placed above the port bits, translation by that lane preserves the
widths of the network before the refresh, and translation by `t` preserves the expander widths
and the templates of the selected refresh terms. -/
def ShiftAgree : {t n : ℕ} →
    {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r} →
    {history : VertexIteration B r t A F} → {input input' : A.Network K} →
    {output output' : F.Network K} → {tape tape' : B.IterationTape r t n} →
    SelectedBlocks valid r history input output tape →
    SelectedBlocks valid r history input' output' tape' → Prop
  | 0, _, _, _, _, _, _, _, _, _, _, .nil .., .nil .. => True
  | t + 1, _, _, _, _, _, _, _, _, _, _, .cons choice _ shrinking later,
      .cons choice' _ shrinking' later' =>
    let u := B.iterationLaneEmbed r t s
    ShiftAgree later later' ∧
      shrinking.ShiftAgree (refreshLaneEmbed B.port (B.inputLanes r t) u) shrinking' ∧
      (∀ a, choice'.middle.width (shiftNum (refreshLaneEmbed B.port (B.inputLanes r t) u) a) =
        choice.middle.width a) ∧
      ∀ y, choice'.term.width (shiftNum u y) = choice.term.width y ∧
        HEq (choice'.term.template (shiftNum u y)) (choice.term.template y)

/-- **Two selections of one iteration on translated tapes agree under translation**, and their
output widths agree under translation, when all their refreshes follow the fixed grid and their
input widths agree under translation by the input lane of `s`. -/
theorem shiftAgree_of_tapeShift : {t n : ℕ} →
    {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r} →
    {history : VertexIteration B r t A F} → {input input' : A.Network K} →
    {output output' : F.Network K} → {tape tape' : B.IterationTape r t n} →
    (sel : SelectedBlocks valid r history input output tape) →
    (sel' : SelectedBlocks valid r history input' output' tape') →
    tape' = B.tapeShift s t n tape → sel.AllFollowGrid → sel'.AllFollowGrid →
    (∀ a, input'.width (shiftNum (B.iterationLaneEmbed r t s) a) = input.width a) →
    sel.ShiftAgree s sel' ∧ ∀ a, output'.width (shiftNum s a) = output.width a
  | 0, _, _, _, _, _, _, _, _, _, _, .nil .., .nil .., _, _, _, hw => ⟨trivial, hw⟩
  | t + 1, _, _, _, _, _, _, _, _, _, _, .cons choice words shrinking later,
      .cons choice' words' shrinking' later', htape, hg, hg', hw =>
    have hsel : choice'.words B = B.selectionShift (B.iterationLaneEmbed r t s)
        (choice.words B) :=
      words'.trans ((congrArg Prod.fst htape).trans
        (congrArg (B.selectionShift (B.iterationLaneEmbed r t s)) words.symm))
    have hblock := BlockSelection.shiftAgree_of_selectionShift choice choice' shrinking
      shrinking' _ hsel hg.1 hg'.1 hw
    have hrest := shiftAgree_of_tapeShift later later' (congrArg Prod.snd htape) hg.2 hg'.2
      hblock.2
    ⟨⟨hrest.1, hblock.1⟩, hrest.2⟩

variable {k : ℕ} {scalar : Fin k → K}

/-- **The bundles of two selections of one iteration shift-match** at `v` and at its translate
by `s`, in lane-invariant stage orders, when the selections agree under translation, the
received widths of the two terminal positions agree, and the old address order agrees under
translation, for any banks over one scalar list with a left inverse `label`. -/
theorem bundle_shiftMatch (orders : StageOrders) (hinv : orders.LaneInvariant)
    (label : K → ℕ) (hlabel : ∀ i, label (scalar i) = i.val) :
    {t n : ℕ} → {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r} →
    {history : VertexIteration B r t A F} → {input input' : A.Network K} →
    {output output' : F.Network K} → {tape tape' : B.IterationTape r t n} →
    (sel : SelectedBlocks valid r history input output tape) →
    (sel' : SelectedBlocks valid r history input' output' tape') →
    (old : RecordFamily (NumberedPosition n (B.inputLanes r t))) →
    (σ : ∀ u, old.Address u ≃ old.Address (shiftNum (B.iterationLaneEmbed r t s) u)) →
    (ord : AddrOrder old) → ord.ShiftCompatible (B.iterationLaneEmbed r t s) σ →
    sel.ShiftAgree s sel' → (v : NumberedPosition (B.outputBases t n) r) →
    levelRecWidth F (shiftNum s v) output'.width = levelRecWidth F v output.width →
    (bank : (sel.prepared old).ScalarBank v scalar) →
    (bank' : (sel'.prepared old).ScalarBank (shiftNum s v) scalar) →
    Bundle.ShiftMatch (sel.bundle orders old ord v bank)
      (sel'.bundle orders old ord (shiftNum s v) bank') (history.addrShift s old σ v)
      (history.fiberShift s v)
  | 0, _, _, _, _, _, _, _, _, _, _, .nil .., .nil .., old, σ, ord, hord, _, v, hrec, _, _ =>
    Bundle.ShiftMatch.identity old.Address _ _ _ _ _ _ (σ v) _ (hord v)
      (congrArg (fun f => ∑ i, f i) hrec)
  | t + 1, _, _, _, _, _, _, _, _, _, _, .cons (block := block) (rest := rest) choice _
      shrinking later, .cons choice' _ shrinking' later', old, σ, ord, hord, hagree, v, hrec,
      bank, bank' => by
    have hE := block.addrOrder_shiftCompatible (B.iterationLaneEmbed r t s) orders hinv σ hord
    refine Bundle.ShiftMatch.congr_fiber
      (ρ := PreparedContraction.composeFiberCongr (rest.fiberShift s v)
        fun mid => block.fiberShift (B.iterationLaneEmbed r t s) mid.val) (fun _ => rfl) ?_
    exact Bundle.ShiftMatch.append bank bank'
      (bundle_shiftMatch orders hinv label hlabel later later' (block.terminalRecords old)
        (block.addrShift _ old σ) _ hE hagree.1 v hrec bank.upper bank'.upper)
      (fun mid => BlockSelection.bundle_shiftMatch choice choice' shrinking shrinking' _ orders
        hinv label hlabel old σ ord hord hagree.2.1 hagree.2.2.1 hagree.2.2.2 mid.val _ _)
      (rest.recover_addrShift s (block.terminalRecords old) (block.addrShift _ old σ) v)

end NativeOwnerSchedule.SelectedBlocks

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
