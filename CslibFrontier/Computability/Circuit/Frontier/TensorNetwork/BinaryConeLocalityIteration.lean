/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryConeLocalityBlocks
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChronologicalIteration

/-!
# Local agreement through a whole selected iteration

Two selected iterations of one placement history agree locally at a terminal position when, at
every block, every position of the cone of the terminal position has the same local data in both
selections. Then their terminal networks agree at that position whenever their input networks
agree at every original position it owns, in particular when both start from the same network.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

namespace WidthNetwork

variable {V E K : Type} {src dst : E → V}

/-- Every network agrees with itself at every vertex. -/
theorem AgreeAt.refl (M : WidthNetwork src dst K) (v : V) : M.AgreeAt M v :=
  fun _ _ h => M.local_eq v _ _ fun e he => eq_of_heq (h e he)

end WidthNetwork

namespace BinaryLane

open WidthNetwork NativeOwnerSchedule RefreshNumbering

namespace BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}

/-- The local data of one selected block at a numbered restored position `x`: the shrinking
summands agree locally at the pre-refresh position of `x`, and the pre-refresh widths, expander
widths and template of the region of its port agree. -/
def BlockSelection.StageAgree {v : B.Valid} {n r : ℕ}
    {L : Level n B.degree (laneBits B.port r B.degrees)} {F : Level (B.nextBases n) B.degree r}
    {place : BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L F}
    {N N' : L.Network K} {M M' : F.Network K}
    (c : B.BlockSelection v place N M) (c' : B.BlockSelection v place N' M')
    (sh : SelectedShrinks B.grid B.port r place.shrinking N c.middle c.tape)
    (sh' : SelectedShrinks B.grid B.port r place.shrinking N' c'.middle c'.tape)
    (x : Fin (B.nextBases n) × BitString r) : Prop :=
  sh.Agree sh' ((vertices place.middle B.graph v.portOrder v.loopless B.slots).symm x) ∧
    PortRefresh.BundlePlan.RegionWidthsAgree (plan place.middle c.middle)
      (plan place.middle c'.middle) (refreshPort place x).1 ∧
    c.term.width (refreshPort place x).1 = c'.term.width (refreshPort place x).1 ∧
    HEq (c.term.template (refreshPort place x).1) (c'.term.template (refreshPort place x).1)

/-- `BlockSelection.agreeAt` with its local data bundled. -/
theorem BlockSelection.agreeAt_of_stage {v : B.Valid} {n r : ℕ}
    {L : Level n B.degree (laneBits B.port r B.degrees)} {F : Level (B.nextBases n) B.degree r}
    {place : BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L F}
    {N N' : L.Network K} {M M' : F.Network K}
    (c : B.BlockSelection v place N M) (c' : B.BlockSelection v place N' M')
    {sh : SelectedShrinks B.grid B.port r place.shrinking N c.middle c.tape}
    {sh' : SelectedShrinks B.grid B.port r place.shrinking N' c'.middle c'.tape}
    (x : Fin (B.nextBases n) × BitString r) (h : c.StageAgree c' sh sh' x)
    (owners : ∀ u, place.place u = x → N.AgreeAt N' u) : M.AgreeAt M' x :=
  c.agreeAt c' x h.1 h.2.1 h.2.2.1 h.2.2.2 owners

end BlockTables

namespace NativeOwnerSchedule.SelectedBlocks

open BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {r : ℕ}

/-- Two selected iterations of one placement history agree locally at a terminal position: at
every block, every position of its output that the rest of the history places at the terminal
position has the same local data in both selections. -/
inductive Agree : {t n : ℕ} → {A : Level n B.degree (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) B.degree r} → {history : VertexIteration B r t A F} →
    {N N' : A.Network K} → {M M' : F.Network K} → {tape tape' : B.IterationTape r t n} →
    SelectedBlocks valid r history N M tape → SelectedBlocks valid r history N' M' tape' →
    Fin (B.outputBases t n) × BitString r → Prop
  /-- Without blocks there is nothing to compare. -/
  | nil {n : ℕ} {A : Level n B.degree r} (N N' : A.Network K) (tape tape' : B.IterationTape r 0 n)
      (x : Fin n × BitString r) : Agree (.nil N tape) (.nil N' tape') x
  /-- The first block agrees on the cone and the remaining blocks agree. -/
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
      {x : Fin (B.outputBases t (B.nextBases n)) × BitString r}
      (here : ∀ y, rest.place y = x → choice.StageAgree choice' shrinking shrinking' y)
      (tail : Agree later later' x) :
      Agree (.cons choice words shrinking later) (.cons choice' words' shrinking' later') x

/-- **A selected iteration is cone-local.** If two selected iterations of one placement
history agree locally at a terminal position, and their input networks agree at every original
position it owns, then their terminal networks agree at that position. -/
theorem Agree.agreeAt {t n : ℕ} {A : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r} {history : VertexIteration B r t A F}
    {N N' : A.Network K} {M M' : F.Network K} {tape tape' : B.IterationTape r t n}
    {sel : SelectedBlocks valid r history N M tape}
    {sel' : SelectedBlocks valid r history N' M' tape'}
    {x : Fin (B.outputBases t n) × BitString r} (agree : Agree sel sel' x)
    (owners : ∀ u, history.place u = x → N.AgreeAt N' u) : M.AgreeAt M' x := by
  induction agree with
  | nil N N' tape tape' x => exact owners x rfl
  | cons here _ ih =>
    refine ih fun y hy => BlockSelection.agreeAt_of_stage _ _ y (here y hy) fun u hu =>
      owners u ?_
    simp only [VertexIteration.place]
    exact (congrArg _ hu).trans hy

/-- **Same input, cone-local terminal tensor.** Two selected iterations of one placement history
on the same input network, agreeing locally at a terminal position, have terminal networks that
agree at that position. -/
theorem Agree.agreeAt_of_input {t n : ℕ} {A : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r} {history : VertexIteration B r t A F}
    {N : A.Network K} {M M' : F.Network K} {tape tape' : B.IterationTape r t n}
    {sel : SelectedBlocks valid r history N M tape}
    {sel' : SelectedBlocks valid r history N M' tape'}
    {x : Fin (B.outputBases t n) × BitString r} (agree : Agree sel sel' x) :
    M.AgreeAt M' x :=
  agree.agreeAt fun u _ => AgreeAt.refl N u

end NativeOwnerSchedule.SelectedBlocks

end BinaryLane

end Cslib.Circuits.Frontier.ShrinkPacking
