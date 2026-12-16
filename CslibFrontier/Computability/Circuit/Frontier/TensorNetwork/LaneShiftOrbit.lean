/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftDecision
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftSelected
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeOrders

/-!
# Decoding a terminal position from the head of its lane orbit

On a lane-invariant input network, the recipe of a decoded summand at a terminal position `x` is
the recipe of another decoded summand, with the same layout bits, at the position `(x.1, 0)` of
the orbit of `x` under lane translation: the summand read from the guess tape with its bits
translated by `x.2`. So the generic decoder computes the recipe at `x` from the head at
`(x.1, 0)`, reading the guess bits of `(x.1, 0)` translated by `x.2`.

## Main definitions

* `BlockTables.orbitHead`: the head at the base of the orbit of a terminal position.
* `BlockTables.orbitEmbedding`: the guess bits read at a terminal position: the bits of the union
  halo of the base of its orbit, translated by its lane.

## Main results

* `BlockTables.exists_shift_summand`: the translated guess tape decodes to a summand with the same
  layout bits, whose recipes are those of the original at translated positions.
* `BlockTables.extract_eq_decode_orbit`: the generic decoder on the head of the orbit computes the
  recipe of every decoded summand at every terminal position.
* `BlockTables.orbitHead_eq`: the head of the orbit depends only on the base of the position.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

namespace BinaryLane

open Recipe NativeOwnerSchedule PlacementTable.NativeBlock
open SixPartyLayout.NativeShrinkLookupBatch

namespace BlockTables

variable (base : StageOrders) {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} [IndexedTables T] (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {r : ℕ}

omit [IndexedTables T] in
/-- **Two selections of placement histories with the same layout bits on translated tapes have
the same recipes at translated positions**, when both follow the fixed grid and their common input
network is invariant under translation by the lane of `s`. -/
theorem extract_shift_of_layouts (s : BitString r) {k n : ℕ}
    {L : Level n T.degree (T.inputLanes r k)} {N : L.Network K}
    {F₁ F₂ : Level (T.outputBases k n) T.degree r} {h₁ : VertexIteration T r k L F₁}
    {h₂ : VertexIteration T r k L F₂} (hl : h₁.layouts = h₂.layouts) {M₁ : F₁.Network K}
    {M₂ : F₂.Network K} {tape₁ tape₂ : T.IterationTape r k n}
    (sel₁ : SelectedBlocks v r h₁ N M₁ tape₁) (sel₂ : SelectedBlocks v r h₂ N M₂ tape₂)
    (htape : tape₂ = T.tapeShift s k n tape₁) (hg₁ : sel₁.AllFollowGrid)
    (hg₂ : sel₂.AllFollowGrid)
    (hN : ∀ a, N.width (shiftNum (T.iterationLaneEmbed r k s) a) = N.width a)
    (x : NumberedPosition (T.outputBases k n) r)
    (bank₁ : (sel₁.prepared (RecordFamily.original _)).ScalarBank x
      (ScalarIndex.scalar (K := K)))
    (bank₂ : (sel₂.prepared (RecordFamily.original _)).ScalarBank (shiftNum s x)
      (ScalarIndex.scalar (K := K))) :
    (sel₂.extract (laneOrders base) (shiftNum s x) bank₂).recipe =
      (sel₁.extract (laneOrders base) x bank₁).recipe := by
  obtain ⟨rfl, same⟩ := VertexIteration.eq_of_layouts h₁ h₂ hl
  cases eq_of_heq same
  obtain ⟨hagree, hM⟩ := sel₁.shiftAgree_of_tapeShift s sel₂ htape hg₁ hg₂ hN
  exact SelectedBlocks.extract_shift_laneOrders s base sel₁ sel₂ x (hagree x)
    (levelRecWidth_shiftNum _ s x _ _ fun _ => hM _) bank₁ bank₂

section Family

variable {k n Wd : ℕ} {L : Level n T.degree (T.inputLanes r k)} {N : L.Network K} {I : Type}
  {F : I → Level (T.outputBases k n) T.degree r} {M : (i : I) → (F i).Network K}
  {paths : (i : I) → VertexIteration T r k L (F i)}
  {dec : SelectionDecoder (T.IterationTape r k n) I}
  (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
  (bound : ∀ i, TapeFits v e r k n Wd (dec.write i))

omit [IndexedTables T] [ScalarIndex K] in
/-- Reading a translated bit string preserves the layouts and translates the selected
structured tape back to the original one. -/
theorem IterationDecision.read_bitShift (s : BitString r)
    (hd : T.IterationDecision v r k L N I F M paths dec)
    (hN : ∀ a, N.width (shiftNum (T.iterationLaneEmbed r k s) a) = N.width a)
    {c : BitString (guessBitCharge T r k n Wd)} {j : I}
    (hj : (chargedDecoder v e dec bound).read c = some j) :
    ∃ j₀, (chargedDecoder v e dec bound).read (c ∘ bitShift v e s k n Wd) = some j₀ ∧
      (paths j₀).layouts = (paths j).layouts ∧ dec.write j = T.tapeShift s k n (dec.write j₀) := by
  obtain ⟨j₀, read, same, _⟩ := IterationDecision.read_tapeShift s hd rfl hd hN hj
  refine ⟨j₀, ?_, same, ?_⟩
  · simpa only [chargedDecoder, iterationBits_symm_bitShift] using read
  · rw [dec.write_read _ _ read, tapeShift_involutive]
    exact dec.write_read _ _ hj

omit [IndexedTables T] in
/-- **The translated guess tape decodes to a summand with the same layout bits**, whose recipes
at every position are those of the original summand at the translated position, when the input
network is invariant under translation by the lane of `s`. -/
theorem exists_shift_summand (s : BitString r)
    (hd : T.IterationDecision v r k L N I F M paths dec)
    (hN : ∀ a, N.width (shiftNum (T.iterationLaneEmbed r k s) a) = N.width a)
    {c : BitString (guessBitCharge T r k n Wd)} {j : I}
    (hj : (chargedDecoder v e dec bound).read c = some j) :
    ∃ j₀, (chargedDecoder v e dec bound).read (c ∘ bitShift v e s k n Wd) = some j₀ ∧
      (paths j₀).layouts = (paths j).layouts ∧
      ∀ (x : NumberedPosition (T.outputBases k n) r)
        (bank : ((decodedSelection v fixed j₀).prepared (RecordFamily.original _)).ScalarBank x
          (ScalarIndex.scalar (K := K)))
        (bank' : ((decodedSelection v fixed j).prepared (RecordFamily.original _)).ScalarBank
          (shiftNum s x) (ScalarIndex.scalar (K := K))),
        ((decodedSelection v fixed j).extract (laneOrders base) (shiftNum s x) bank').recipe =
          ((decodedSelection v fixed j₀).extract (laneOrders base) x bank).recipe := by
  obtain ⟨j₀, hj₀, hlay, htape⟩ := IterationDecision.read_bitShift v e bound s hd hN hj
  exact ⟨j₀, hj₀, hlay, fun x bank bank' => extract_shift_of_layouts base v s hlay
    (decodedSelection v fixed j₀) (decodedSelection v fixed j) htape
    (decodedSelection_allFollowGrid v fixed j₀) (decodedSelection_allFollowGrid v fixed j) hN x
    bank bank'⟩

/-- **The head of the orbit of a terminal position**: the head at the position of its base with
the zero lane. -/
noncomputable def orbitHead (x : Fin (T.outputBases k n) × BitString r) :
    List (List Reg × List TOp) :=
  localHeadOf (laneOrders base) v e fixed bound (x.1, 0)

/-- **The guess bits read at a terminal position**: the bits of the union halo of the base of its
orbit, translated by its lane. -/
noncomputable def orbitEmbedding (L : Level n T.degree (T.inputLanes r k)) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) :
    Fin (unionLength v e L Wd (x.1, 0)) → Fin (guessBitCharge T r k n Wd) :=
  fun i => bitShift v e x.2 k n Wd (unionEmbedding v e L Wd (x.1, 0) i)

/-- **The head of the orbit depends only on the base of the position.** -/
theorem orbitHead_eq {x y : Fin (T.outputBases k n) × BitString r} (h : x.1 = y.1) :
    orbitHead base v e fixed bound x = orbitHead base v e fixed bound y := by
  unfold orbitHead
  rw [h]

/-- **The generic decoder on the head of the orbit computes the recipe** of every decoded summand
at every terminal position, on a lane-invariant input network: at `x` it reads the guess bits of
the base of the orbit of `x`, translated by the lane of `x`. -/
theorem extract_eq_decode_orbit (hd : T.IterationDecision v r k L N I F M paths dec)
    (hN : ∀ s a, N.width (shiftNum (T.iterationLaneEmbed r k s) a) = N.width a)
    {c : BitString (guessBitCharge T r k n Wd)} {j : I}
    (hj : (chargedDecoder v e dec bound).read c = some j)
    (x : Fin (T.outputBases k n) × BitString r)
    (bank : ((decodedSelection v fixed j).prepared (RecordFamily.original _)).ScalarBank x
      (ScalarIndex.scalar (K := K))) :
    ((decodedSelection v fixed j).extract (laneOrders base) x bank).recipe =
      decodeRecipe (orbitHead base v e fixed bound x) (layoutBits (paths j).layouts)
        (List.ofFn (c ∘ orbitEmbedding v e L Wd x)) := by
  obtain ⟨j₀, hj₀, hlay, hrec⟩ := exists_shift_summand base v e fixed bound x.2 hd (hN x.2) hj
  have hx : shiftNum x.2 (x.1, 0) = x := Prod.ext rfl (zero_add x.2)
  have key : ∀ (y : Fin (T.outputBases k n) × BitString r) (_ : shiftNum x.2 (x.1, 0) = y)
      (bank : ((decodedSelection v fixed j).prepared (RecordFamily.original _)).ScalarBank y
        (ScalarIndex.scalar (K := K))),
      ((decodedSelection v fixed j).extract (laneOrders base) y bank).recipe =
        ((decodedSelection v fixed j₀).extract (laneOrders base) (x.1, 0)
          (decodedBank v fixed j₀ (x.1, 0))).recipe := by
    intro y hy bank
    subst hy
    exact hrec _ _ bank
  rw [key x hx bank, extract_eq_decode_laneOrders v e fixed bound base hj₀ (x.1, 0), hlay]
  rfl

end Family

end BlockTables

end BinaryLane

end Cslib.Circuits.Frontier.ShrinkPacking
