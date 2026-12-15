/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftOrbit

/-!
# The owners of a terminal position from the base of its lane orbit

The bundle of a selected iteration at a terminal position lists the input positions placed at it
(its owners) in owner order. Under lane translation the owners move with the position: on
translated guess tapes, the owners at the translate of `x` are the owners at `x` with their lanes
translated by the input lane of the shift (`BlockTables.VertexIteration.fiberShift`), in the same
order. Two summands with the same layout bits list the same owners in the same order.

So the owners of every decoded summand at every terminal position `x` are read off one table,
indexed by the base `x.1` of the orbit and the value of the layout bits of the summand: the owners
of a representative summand at `(x.1, 0)`, as pairs (cursor, lane), with the lanes translated by
the input lane of `x.2`.

## Main definitions

* `NativeOwnerSchedule.SelectedBlocks.ownerList`: the owners of a selected iteration at a terminal
  position, in owner order.
* `BlockTables.summandOwners`: the owners of a decoded summand, in the lane orders.
* `BlockTables.orbitOwnerRow`, `BlockTables.orbitOwnerTable`: the owners at the base of an orbit,
  as (cursor, lane) seeds, per layout bits.
* `BlockTables.orbitSeed`: the seed of an owner, read from the table.

## Main results

* `NativeOwnerSchedule.SelectedBlocks.bundle_shiftMatch_of_tapeShift`: the bundles of two
  selections of one iteration on translated tapes shift-match.
* `BlockTables.ownerList_shift_of_layouts`, `BlockTables.ownerList_eq_of_layouts`: owners under
  translation, and across histories with the same layout bits.
* `BlockTables.exists_shift_bundle`: `BlockTables.exists_shift_summand`, with the equal local data
  and the translated owners.
* `BlockTables.owner_eq_orbitSeed`: every owner of every decoded summand is its seed with the lane
  translated by the input lane of the position.
* `BlockTables.length_orbitSeeds`, `BlockTables.length_orbitOwnerRow_le`,
  `BlockTables.cursor_lt_of_mem_orbitOwnerTable`: sizes of the table.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

namespace BinaryLane

open Recipe NativeOwnerSchedule PlacementTable.NativeBlock
open SixPartyLayout.NativeShrinkLookupBatch

/-! ### The owners of a selected iteration -/

namespace NativeOwnerSchedule.SelectedBlocks

open BlockTables

variable {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  [IndexedTables B]
  {valid : B.Valid} {r : ℕ}

/-- **The owners of a selected iteration at a terminal position**, in owner order: the input
positions placed at the terminal position, numbered by the owner order of the bundle in the given
stage orders and the common bank. -/
noncomputable def ownerList (orders : StageOrders) {t n : ℕ}
    {A : Level n B.degree (B.inputLanes r t)} {F : Level (B.outputBases t n) B.degree r}
    {history : VertexIteration B r t A F} {input : A.Network K} {output : F.Network K}
    {tape : B.IterationTape r t n} (sel : SelectedBlocks valid r history input output tape)
    (hg : sel.AllFollowGrid)
    (x : NumberedPosition (B.outputBases t n) r) :
    List (NumberedPosition n (B.inputLanes r t)) :=
  List.ofFn fun i => ((sel.bundle orders _ (AddrOrder.original _) x
    (sel.indexBank _ hg x)).owners.symm i).val

section OwnerList

variable (orders : StageOrders) {t n : ℕ} {A : Level n B.degree (B.inputLanes r t)}
  {F : Level (B.outputBases t n) B.degree r} {history : VertexIteration B r t A F}
  {input input' : A.Network K} {output output' : F.Network K} {tape tape' : B.IterationTape r t n}

theorem length_ownerList (sel : SelectedBlocks valid r history input output tape)
    (hg : sel.AllFollowGrid)
    (x : NumberedPosition (B.outputBases t n) r) :
    (sel.ownerList orders hg x).length =
      (sel.extract orders x (sel.indexBank _ hg x)).recipe.oldOut.length :=
  List.length_ofFn

theorem getElem_ownerList (sel : SelectedBlocks valid r history input output tape)
    (hg : sel.AllFollowGrid)
    (x : NumberedPosition (B.outputBases t n) r) (i : ℕ)
    (hi : i < (sel.ownerList orders hg x).length) :
    (sel.ownerList orders hg x)[i] = ((sel.bundle orders _ (AddrOrder.original _) x
      (sel.indexBank _ hg x)).owners.symm
        ⟨i, (length_ownerList orders sel hg x) ▸ hi⟩).val :=
  List.getElem_ofFn ..

/-- **The owners are the input positions placed at the terminal position.** -/
theorem mem_ownerList (sel : SelectedBlocks valid r history input output tape)
    (hg : sel.AllFollowGrid)
    (x : NumberedPosition (B.outputBases t n) r) (u : NumberedPosition n (B.inputLanes r t)) :
    u ∈ sel.ownerList orders hg x ↔ history.place u = x := by
  unfold ownerList
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((sel.bundle orders _ (AddrOrder.original _) x
      (sel.indexBank _ hg x)).owners.symm i).property
  · intro h
    refine ⟨(sel.bundle orders _ (AddrOrder.original _) x
      (sel.indexBank _ hg x)).owners ⟨u, h⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]

/-- Every input position is listed at most once. -/
theorem nodup_ownerList (sel : SelectedBlocks valid r history input output tape)
    (hg : sel.AllFollowGrid)
    (x : NumberedPosition (B.outputBases t n) r) : (sel.ownerList orders hg x).Nodup :=
  List.nodup_ofFn_ofInjective (Subtype.val_injective.comp (Equiv.injective _))

/-- The number of owners is the number of input positions placed at the terminal position. -/
theorem length_ownerList_eq_card (sel : SelectedBlocks valid r history input output tape)
    (hg : sel.AllFollowGrid)
    (x : NumberedPosition (B.outputBases t n) r) :
    (sel.ownerList orders hg x).length = Nat.card {u // history.place u = x} := by
  unfold ownerList
  rw [List.length_ofFn, Nat.card_congr (sel.bundle orders _ (AddrOrder.original _) x
    (sel.indexBank _ hg x)).owners, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The number of owners is the exact block divisor to the iteration depth. -/
theorem length_ownerList_eq_divisor (sel : SelectedBlocks valid r history input output tape)
    (hg : sel.AllFollowGrid)
    (x : NumberedPosition (B.outputBases t n) r) :
    (sel.ownerList orders hg x).length = divisor B.degrees ^ t :=
  (length_ownerList_eq_card orders sel hg x).trans (history.card_fiber x)

/-- At most all input positions are owners. -/
theorem length_ownerList_le (sel : SelectedBlocks valid r history input output tape)
    (hg : sel.AllFollowGrid)
    (x : NumberedPosition (B.outputBases t n) r) :
    (sel.ownerList orders hg x).length ≤ n * 2 ^ B.inputLanes r t := by
  have h := (nodup_ownerList orders sel hg x).length_le_card
  simpa [NumberedPosition, BitString, Fintype.card_prod, Fintype.card_fun] using h

omit [IndexedTables B] in
open SixPartyLayout.NativeShrinkLookupBatch in
/-- **The bundles of two selections of one iteration on translated tapes shift-match** at every
terminal position and its translate, in stage orders invariant under lane translation, when both
selections follow the fixed grid and their input widths agree under translation by the lane of
`s`. The owners correspond by `BlockTables.VertexIteration.fiberShift`. -/
theorem bundle_shiftMatch_of_tapeShift (hinv : orders.LaneInvariant) (s : BitString r)
    (sel : SelectedBlocks valid r history input output tape)
    (sel' : SelectedBlocks valid r history input' output' tape')
    (htape : tape' = B.tapeShift s t n tape) (hg : sel.AllFollowGrid)
    (hg' : sel'.AllFollowGrid)
    (hw : ∀ a, input'.width (shiftNum (B.iterationLaneEmbed r t s) a) = input.width a)
    (x : NumberedPosition (B.outputBases t n) r)
    (bank : (sel.prepared (RecordFamily.original _)).ScalarBank x
      (ScalarIndex.scalar (K := K)))
    (bank' : (sel'.prepared (RecordFamily.original _)).ScalarBank (shiftNum s x)
      (ScalarIndex.scalar (K := K))) :
    Bundle.ShiftMatch (sel.bundle orders _ (AddrOrder.original _) x bank)
      (sel'.bundle orders _ (AddrOrder.original _) (shiftNum s x) bank')
      (history.addrShift s _ (fun _ => Equiv.refl _) x) (history.fiberShift s x) := by
  obtain ⟨hagree, hM⟩ := sel.shiftAgree_of_tapeShift s sel' htape hg hg' hw
  exact sel.bundle_shiftMatch s orders hinv sel' _ (fun _ => Equiv.refl _) _
    (AddrOrder.original_shiftCompatible _) x (hagree x)
    (levelRecWidth_shiftNum _ s x _ _ fun _ => hM _) bank bank'

omit [Field K] [ScalarIndex K] [IndexedTables B] [DecidableEq D] in
theorem iterationFiberShift_val (s : BitString r) (x : NumberedPosition (B.outputBases t n) r)
    (u : {u // history.place u = x}) :
    (history.fiberShift s x u).val = shiftNum (B.iterationLaneEmbed r t s) u.val :=
  rfl

/-- **The owners of two selections of one iteration on translated tapes correspond**: the owners
at the translate of `x` are the owners at `x`, in the same order, with their lanes translated by
the input lane of the shift. -/
theorem ownerList_tapeShift (hinv : orders.LaneInvariant) (s : BitString r)
    (sel : SelectedBlocks valid r history input output tape)
    (sel' : SelectedBlocks valid r history input' output' tape')
    (htape : tape' = B.tapeShift s t n tape) (hg : sel.AllFollowGrid)
    (hg' : sel'.AllFollowGrid)
    (hw : ∀ a, input'.width (shiftNum (B.iterationLaneEmbed r t s) a) = input.width a)
    (x : NumberedPosition (B.outputBases t n) r) :
    sel'.ownerList orders hg' (shiftNum s x) =
      (sel.ownerList orders hg x).map (shiftNum (B.iterationLaneEmbed r t s)) := by
  have h := bundle_shiftMatch_of_tapeShift orders hinv s sel sel' htape hg hg' hw x
    (sel.indexBank _ hg x) (sel'.indexBank _ hg' (shiftNum s x))
  have hlen := h.oldOut_length
  refine List.ext_getElem (by simp only [ownerList, List.length_ofFn, List.length_map, hlen])
    fun i hi hi' => ?_
  rw [List.getElem_map, getElem_ownerList, getElem_ownerList, ← iterationFiberShift_val s x]
  · exact congrArg Subtype.val (h.owners_symm i _ _)

/-- **Two selections of one iteration list the same owners** at every terminal position, when
both follow the fixed grid. -/
theorem ownerList_pair (sel : SelectedBlocks valid r history input output tape)
    (sel' : SelectedBlocks valid r history input' output' tape') (hg : sel.AllFollowGrid)
    (hg' : sel'.AllFollowGrid) (x : NumberedPosition (B.outputBases t n) r) :
    sel.ownerList orders hg x = sel'.ownerList orders hg' x := by
  have h := (bundle_pair (Fintype.equivFin D) orders sel sel' hg hg' _ (AddrOrder.original _) x
    (sel.indexBank _ hg x) (sel'.indexBank _ hg' x)).1
  have hlen := Bundle.Match.oldOut_length (b := sel.bundle orders _ (AddrOrder.original _) x
    (sel.indexBank _ hg x)) (sel'.bundle orders _ (AddrOrder.original _) x
    (sel'.indexBank _ hg' x))
  refine List.ext_getElem (by simp only [ownerList, List.length_ofFn, hlen]) fun i hi hi' => ?_
  rw [getElem_ownerList, getElem_ownerList]
  exact congrArg Subtype.val (h.owners_symm i _ _)

end OwnerList

end NativeOwnerSchedule.SelectedBlocks

namespace BlockTables

variable (base : StageOrders) {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} [IndexedTables T] (v : T.Valid) {r : ℕ}

/-! ### Owners across placement histories with the same layout bits -/

section Layouts

variable (orders : StageOrders) {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
  {F₁ F₂ : Level (T.outputBases k n) T.degree r} {h₁ : VertexIteration T r k L F₁}
  {h₂ : VertexIteration T r k L F₂} {M₁ : F₁.Network K} {M₂ : F₂.Network K}
  {tape₁ tape₂ : T.IterationTape r k n}

/-- **Two selections of placement histories with the same layout bits on translated tapes** have
equal local data at translated positions, and their owners correspond: the owners at the
translate of `x` are the owners at `x`, in the same order, with their lanes translated by the
input lane of the shift. -/
theorem shift_of_layouts (hinv : orders.LaneInvariant) (s : BitString r)
    {N N' : L.Network K} (hl : h₁.layouts = h₂.layouts)
    (sel₁ : SelectedBlocks v r h₁ N M₁ tape₁) (sel₂ : SelectedBlocks v r h₂ N' M₂ tape₂)
    (htape : tape₂ = T.tapeShift s k n tape₁) (hg₁ : sel₁.AllFollowGrid)
    (hg₂ : sel₂.AllFollowGrid)
    (hN : ∀ a, N'.width (shiftNum (T.iterationLaneEmbed r k s) a) = N.width a)
    (x : NumberedPosition (T.outputBases k n) r) :
    (∀ (bank₁ : (sel₁.prepared (RecordFamily.original _)).ScalarBank x
        (ScalarIndex.scalar (K := K)))
      (bank₂ : (sel₂.prepared (RecordFamily.original _)).ScalarBank (shiftNum s x)
        (ScalarIndex.scalar (K := K))),
      sel₂.extract orders (shiftNum s x) bank₂ = sel₁.extract orders x bank₁) ∧
    sel₂.ownerList orders hg₂ (shiftNum s x) =
      (sel₁.ownerList orders hg₁ x).map (shiftNum (T.iterationLaneEmbed r k s)) := by
  obtain ⟨rfl, same⟩ := VertexIteration.eq_of_layouts h₁ h₂ hl
  cases eq_of_heq same
  exact ⟨fun bank₁ bank₂ => (SelectedBlocks.bundle_shiftMatch_of_tapeShift orders hinv s sel₁
      sel₂ htape hg₁ hg₂ hN x bank₁ bank₂).data,
    SelectedBlocks.ownerList_tapeShift orders hinv s sel₁ sel₂ htape hg₁ hg₂ hN x⟩

/-- **The owners under lane translation**, across placement histories with the same layout
bits. -/
theorem ownerList_shift_of_layouts (hinv : orders.LaneInvariant) (s : BitString r)
    {N N' : L.Network K} (hl : h₁.layouts = h₂.layouts)
    (sel₁ : SelectedBlocks v r h₁ N M₁ tape₁) (sel₂ : SelectedBlocks v r h₂ N' M₂ tape₂)
    (htape : tape₂ = T.tapeShift s k n tape₁) (hg₁ : sel₁.AllFollowGrid)
    (hg₂ : sel₂.AllFollowGrid)
    (hN : ∀ a, N'.width (shiftNum (T.iterationLaneEmbed r k s) a) = N.width a)
    (x : NumberedPosition (T.outputBases k n) r) :
    sel₂.ownerList orders hg₂ (shiftNum s x) =
      (sel₁.ownerList orders hg₁ x).map (shiftNum (T.iterationLaneEmbed r k s)) :=
  (shift_of_layouts v orders hinv s hl sel₁ sel₂ htape hg₁ hg₂ hN x).2

/-- **Two selections of placement histories with the same layout bits list the same owners** at
every terminal position, when both follow the fixed grid. -/
theorem ownerList_eq_of_layouts {N N' : L.Network K} (hl : h₁.layouts = h₂.layouts)
    (sel₁ : SelectedBlocks v r h₁ N M₁ tape₁) (sel₂ : SelectedBlocks v r h₂ N' M₂ tape₂)
    (hg₁ : sel₁.AllFollowGrid) (hg₂ : sel₂.AllFollowGrid)
    (x : NumberedPosition (T.outputBases k n) r) :
    sel₁.ownerList orders hg₁ x = sel₂.ownerList orders hg₂ x := by
  obtain ⟨rfl, same⟩ := VertexIteration.eq_of_layouts h₁ h₂ hl
  cases eq_of_heq same
  exact SelectedBlocks.ownerList_pair orders sel₁ sel₂ hg₁ hg₂ x

end Layouts

/-! ### The owners of decoded summands -/

section Family

variable (e : D ≃ Fin (Fintype.card D))
variable {k n Wd : ℕ} {L : Level n T.degree (T.inputLanes r k)} {N : L.Network K} {I : Type}
  {F : I → Level (T.outputBases k n) T.degree r} {M : (i : I) → (F i).Network K}
  {paths : (i : I) → VertexIteration T r k L (F i)}
  {dec : SelectionDecoder (T.IterationTape r k n) I}
  (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
  (bound : ∀ i, TapeFits v e r k n Wd (dec.write i))

/-- **The owners of a decoded summand** at a terminal position, in owner order, in the lane orders
of base stage orders. -/
noncomputable def summandOwners (j : I) (x : NumberedPosition (T.outputBases k n) r) :
    List (NumberedPosition n (T.inputLanes r k)) :=
  (decodedSelection v fixed j).ownerList (laneOrders base)
    (decodedSelection_allFollowGrid v fixed j) x

include e bound in
/-- **The translated guess tape decodes to a summand with the same layout bits** whose local data
at every position is that of the original summand at the translated position, and whose owners at
every position, with the lanes translated by the input lane of `s`, are the owners of the
original summand at the translated position, in the same order. -/
theorem exists_shift_bundle (s : BitString r)
    (hd : T.IterationDecision v r k L N I F M paths dec)
    (hN : ∀ a, N.width (shiftNum (T.iterationLaneEmbed r k s) a) = N.width a)
    {c : BitString (guessBitCharge T r k n Wd)} {j : I}
    (hj : (chargedDecoder v e dec bound).read c = some j) :
    ∃ j₀, (chargedDecoder v e dec bound).read (c ∘ bitShift v e s k n Wd) = some j₀ ∧
      (paths j₀).layouts = (paths j).layouts ∧
      (∀ (x : NumberedPosition (T.outputBases k n) r)
        (bank : ((decodedSelection v fixed j₀).prepared (RecordFamily.original _)).ScalarBank x
          (ScalarIndex.scalar (K := K)))
        (bank' : ((decodedSelection v fixed j).prepared (RecordFamily.original _)).ScalarBank
          (shiftNum s x) (ScalarIndex.scalar (K := K))),
        (decodedSelection v fixed j).extract (laneOrders base) (shiftNum s x) bank' =
          (decodedSelection v fixed j₀).extract (laneOrders base) x bank) ∧
      ∀ x : NumberedPosition (T.outputBases k n) r,
        summandOwners base v fixed j (shiftNum s x) =
          (summandOwners base v fixed j₀ x).map (shiftNum (T.iterationLaneEmbed r k s)) := by
  obtain ⟨j₀, hj₀, hlay, -⟩ := IterationDecision.read_tapeShift s hd rfl hd hN hj
  have hτ : dec.write j = ((iterationBits v e r k n Wd).symm c).val := dec.write_read _ _ hj
  have hτ₀ : dec.write j₀ = T.tapeShift s k n ((iterationBits v e r k n Wd).symm c).val :=
    dec.write_read _ _ hj₀
  have htape : dec.write j = T.tapeShift s k n (dec.write j₀) := by
    rw [hτ₀, tapeShift_involutive]
    exact hτ
  have key := fun x => shift_of_layouts v (laneOrders base) (laneOrders_laneInvariant base) s
    hlay (decodedSelection v fixed j₀) (decodedSelection v fixed j) htape
    (decodedSelection_allFollowGrid v fixed j₀) (decodedSelection_allFollowGrid v fixed j) hN x
  refine ⟨j₀, ?_, hlay, fun x => (key x).1, fun x => (key x).2⟩
  change dec.read ((iterationBits v e r k n Wd).symm (c ∘ bitShift v e s k n Wd)).val = some j₀
  rw [iterationBits_symm_bitShift]
  exact hj₀

/-- **Every summand has a translate**: a summand with the same layout bits whose owners at every
position, with the lanes translated by the input lane of `s`, are the owners of the given summand
at the translated position, in the same order. -/
theorem exists_shift_owners (s : BitString r)
    (hd : T.IterationDecision v r k L N I F M paths dec)
    (hN : ∀ a, N.width (shiftNum (T.iterationLaneEmbed r k s) a) = N.width a) (j : I) :
    ∃ j₀, (paths j₀).layouts = (paths j).layouts ∧
      ∀ x : NumberedPosition (T.outputBases k n) r,
        summandOwners base v fixed j (shiftNum s x) =
          (summandOwners base v fixed j₀ x).map (shiftNum (T.iterationLaneEmbed r k s)) := by
  obtain ⟨j₀, hj₀, hlay, -⟩ := IterationDecision.read_tapeShift s hd rfl hd hN (dec.read_write j)
  have htape : dec.write j = T.tapeShift s k n (dec.write j₀) := by
    rw [dec.write_read _ _ hj₀, tapeShift_involutive]
  exact ⟨j₀, hlay, fun x => ownerList_shift_of_layouts v (laneOrders base)
    (laneOrders_laneInvariant base) s hlay (decodedSelection v fixed j₀)
    (decodedSelection v fixed j) htape (decodedSelection_allFollowGrid v fixed j₀)
    (decodedSelection_allFollowGrid v fixed j) hN x⟩

/-- Two summands with the same layout bits list the same owners. -/
theorem summandOwners_eq_of_layouts {j₁ j₂ : I} (hl : (paths j₁).layouts = (paths j₂).layouts)
    (x : NumberedPosition (T.outputBases k n) r) :
    summandOwners base v fixed j₁ x = summandOwners base v fixed j₂ x :=
  ownerList_eq_of_layouts v (laneOrders base) hl _ _ (decodedSelection_allFollowGrid v fixed j₁)
    (decodedSelection_allFollowGrid v fixed j₂) x

/-! ### The owner table of an orbit -/

/-- The seed of an input position: its cursor as a number, and its lane. -/
def ownerSeed (u : NumberedPosition n (T.inputLanes r k)) : ℕ × BitString (T.inputLanes r k) :=
  ((u.1 : ℕ), u.2)

open Classical in
/-- **The owner row of some layout bits** at the base `b` of an orbit: the seeds of the owners at
`(b, 0)` of a representative summand with these layout bits, in owner order. -/
noncomputable def orbitOwnerRow (lam : List (List Bool)) (b : Fin (T.outputBases k n)) :
    List (ℕ × BitString (T.inputLanes r k)) :=
  if h : ∃ j, (paths j).layouts = lam then
    (summandOwners base v fixed h.choose (b, 0)).map ownerSeed
  else []

/-- The owner row of the layout bits of a summand lists the seeds of its owners at the base. -/
theorem orbitOwnerRow_eq (j : I) (b : Fin (T.outputBases k n)) :
    orbitOwnerRow base v fixed (paths j).layouts b =
      (summandOwners base v fixed j (b, 0)).map ownerSeed := by
  classical
  have h : ∃ j', (paths j').layouts = (paths j).layouts := ⟨j, rfl⟩
  rw [orbitOwnerRow, dite_eq_left h, summandOwners_eq_of_layouts base v fixed h.choose_spec]

/-- **The owner table of the orbit of a base**: for every value of `k` blocks of layout bits, the
owner row of the layout bits with this value at the base, as (cursor, lane) seeds. -/
noncomputable def orbitOwnerTable (b : Fin (T.outputBases k n)) :
    List (List (ℕ × BitString (T.inputLanes r k))) :=
  layoutTable paths (fun lam => orbitOwnerRow base v fixed lam b) []

theorem length_orbitOwnerTable (b : Fin (T.outputBases k n)) :
    (orbitOwnerTable base v fixed b).length = 2 ^ (k * T.degrees.length) :=
  List.length_ofFn

theorem orbitOwnerTable_getElem? (j : I) (b : Fin (T.outputBases k n)) :
    (orbitOwnerTable base v fixed b)[BitString.lsbValue (layoutBits (paths j).layouts)]? =
      some (orbitOwnerRow base v fixed (paths j).layouts b) := by
  simpa only [orbitOwnerTable] using
    layoutTable_getElem? (paths := paths) (fun lam => orbitOwnerRow base v fixed lam b) [] j

/-- **The owner row in the table**: the entry at the value of the layout bits of a summand is the
owner row of its layout bits. -/
theorem getD_orbitOwnerTable (j : I) (b : Fin (T.outputBases k n)) :
    (orbitOwnerTable base v fixed b).getD (BitString.lsbValue (layoutBits (paths j).layouts)) [] =
      orbitOwnerRow base v fixed (paths j).layouts b := by
  rw [List.getD_eq_getElem?_getD, orbitOwnerTable_getElem?, Option.getD_some]

/-- **The seed of an owner**, read from the owner table of the base `b`: the `i`-th entry of the
row at the value `l` of the layout bits. -/
noncomputable def orbitSeed (b : Fin (T.outputBases k n)) (l i : ℕ) :
    ℕ × BitString (T.inputLanes r k) :=
  ((orbitOwnerTable base v fixed b).getD l []).getD i (0, 0)

/-- **The owners of a summand at a position, as seeds, are the owner row of its layout bits at the
base of the orbit, with the lanes translated by the input lane of the position.** -/
theorem orbitOwnerRow_shift (hd : T.IterationDecision v r k L N I F M paths dec)
    (hN : ∀ s a, N.width (shiftNum (T.iterationLaneEmbed r k s) a) = N.width a) (j : I)
    (x : Fin (T.outputBases k n) × BitString r) :
    (summandOwners base v fixed j x).map ownerSeed =
      (orbitOwnerRow base v fixed (paths j).layouts x.1).map
        fun p => (p.1, p.2 + T.iterationLaneEmbed r k x.2) := by
  obtain ⟨j₀, hlay, hown⟩ := exists_shift_owners base v fixed x.2 hd (hN x.2) j
  have hx : shiftNum x.2 (x.1, 0) = x := Prod.ext rfl (zero_add x.2)
  have h := hown (x.1, 0)
  rw [hx] at h
  rw [h, ← hlay, orbitOwnerRow_eq, List.map_map, List.map_map]
  rfl

/-- The owner row of the layout bits of a summand has one entry per owner. -/
theorem length_orbitOwnerRow (j : I) (x : Fin (T.outputBases k n) × BitString r)
    (hd : T.IterationDecision v r k L N I F M paths dec)
    (hN : ∀ s a, N.width (shiftNum (T.iterationLaneEmbed r k s) a) = N.width a) :
    (orbitOwnerRow base v fixed (paths j).layouts x.1).length =
      (summandOwners base v fixed j x).length := by
  have h := congrArg List.length (orbitOwnerRow_shift base v fixed hd hN j x)
  simpa only [List.length_map] using h.symm

/-- **The table entry has one seed per owner**: the row of the table at the value of the layout
bits of a summand has as many entries as the bundle of the summand at the position has owners. -/
theorem length_orbitSeeds (hd : T.IterationDecision v r k L N I F M paths dec)
    (hN : ∀ s a, N.width (shiftNum (T.iterationLaneEmbed r k s) a) = N.width a) (j : I)
    (x : Fin (T.outputBases k n) × BitString r) :
    ((orbitOwnerTable base v fixed x.1).getD
        (BitString.lsbValue (layoutBits (paths j).layouts)) []).length =
      ((decodedSelection v fixed j).bundle (laneOrders base) _ (AddrOrder.original _) x
        (decodedBank v fixed j x)).data.recipe.oldOut.length := by
  rw [getD_orbitOwnerTable, length_orbitOwnerRow base v fixed j x hd hN]
  exact SelectedBlocks.length_ownerList _ _ _ x

/-- **The owner of a decoded summand from its seed.** The `i`-th owner of the bundle of a decoded
summand at a terminal position `x`, in the lane orders, has the cursor of the `i`-th seed of the
owner table of `x.1` at the value of the layout bits of the summand, and the lane of the seed
translated by the input lane of `x.2`. -/
theorem owner_eq_orbitSeed (hd : T.IterationDecision v r k L N I F M paths dec)
    (hN : ∀ s a, N.width (shiftNum (T.iterationLaneEmbed r k s) a) = N.width a) (j : I)
    (x : Fin (T.outputBases k n) × BitString r)
    (i : Fin ((decodedSelection v fixed j).bundle (laneOrders base) _ (AddrOrder.original _) x
      (decodedBank v fixed j x)).data.recipe.oldOut.length) :
    let seed := orbitSeed base v fixed x.1 (BitString.lsbValue (layoutBits (paths j).layouts)) i
    ((((decodedSelection v fixed j).bundle (laneOrders base) _ (AddrOrder.original _) x
        (decodedBank v fixed j x)).owners.symm i).val.1 : ℕ) = seed.1 ∧
      (((decodedSelection v fixed j).bundle (laneOrders base) _ (AddrOrder.original _) x
        (decodedBank v fixed j x)).owners.symm i).val.2 =
        seed.2 + T.iterationLaneEmbed r k x.2 := by
  intro seed
  have hrow := orbitOwnerRow_shift base v fixed hd hN j x
  have hlen : (i : ℕ) < (summandOwners base v fixed j x).length := by
    rw [summandOwners, SelectedBlocks.length_ownerList]
    exact i.isLt
  have hlen' : (i : ℕ) < (orbitOwnerRow base v fixed (paths j).layouts x.1).length := by
    rw [length_orbitOwnerRow base v fixed j x hd hN]
    exact hlen
  have hi := congrArg (fun l => l[(i : ℕ)]?) hrow
  simp only [List.getElem?_map, List.getElem?_eq_getElem hlen,
    List.getElem?_eq_getElem hlen', Option.map_some, Option.some.injEq] at hi
  have hs : seed = (orbitOwnerRow base v fixed (paths j).layouts x.1)[(i : ℕ)] := by
    simp only [seed, orbitSeed]
    rw [getD_orbitOwnerTable, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen',
      Option.getD_some]
  have hu : (summandOwners base v fixed j x)[(i : ℕ)] =
      (((decodedSelection v fixed j).bundle (laneOrders base) _ (AddrOrder.original _) x
        (decodedBank v fixed j x)).owners.symm i).val :=
    SelectedBlocks.getElem_ownerList _ _ _ x i hlen
  rw [hs, ← hu]
  exact ⟨congrArg Prod.fst hi, congrArg Prod.snd hi⟩

/-! ### Sizes of the owner table -/

/-- **Tight fiber bound:** every owner row has at most `divisor T.degrees ^ k` entries. -/
theorem length_orbitOwnerRow_le_divisor (lam : List (List Bool)) (b : Fin (T.outputBases k n)) :
    (orbitOwnerRow base v fixed lam b).length ≤ divisor T.degrees ^ k := by
  classical
  unfold orbitOwnerRow
  split_ifs
  · rw [List.length_map]
    exact (SelectedBlocks.length_ownerList_eq_divisor _ _ _ _).le
  · exact Nat.zero_le _

/-- **Tight fiber bound:** every row of the owner table has at most `divisor T.degrees ^ k`
entries. -/
theorem length_le_divisor_of_mem_orbitOwnerTable {b : Fin (T.outputBases k n)}
    {row : List (ℕ × BitString (T.inputLanes r k))} (h : row ∈ orbitOwnerTable base v fixed b) :
    row.length ≤ divisor T.degrees ^ k := by
  classical
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  split_ifs
  · exact length_orbitOwnerRow_le_divisor base v fixed _ b
  · exact Nat.zero_le _

/-- The block divisor is bounded by `2 ^ laneBits`. -/
theorem divisor_le_two_pow_laneBits (port : ℕ) (js : List ℕ) :
    divisor js ≤ 2 ^ laneBits port 0 js := by
  have h := block_positions 1 port 0 js
  simp only [Nat.one_mul, pow_zero, Nat.mul_one] at h
  have hpos : 0 < finalBases port js 1 := by
    by_contra h0
    have h0' : finalBases port js 1 = 0 := by omega
    rw [h0', Nat.zero_mul] at h
    exact (Nat.two_pow_pos _).ne' h
  calc
    divisor js ≤ finalBases port js 1 * divisor js := Nat.le_mul_of_pos_left _ hpos
    _ = 2 ^ laneBits port 0 js := h.symm

/-- The block base multiplier `finalBases port js 1` is bounded by `2 ^ laneBits`. -/
theorem finalBases_one_le_two_pow_laneBits (port : ℕ) (js : List ℕ) :
    finalBases port js 1 ≤ 2 ^ laneBits port 0 js := by
  have h := block_positions 1 port 0 js
  simp only [Nat.one_mul, pow_zero, Nat.mul_one] at h
  have hpos : 0 < divisor js := by
    by_contra h0
    have h0' : divisor js = 0 := by omega
    rw [h0', Nat.mul_zero] at h
    exact (Nat.two_pow_pos _).ne' h
  calc
    finalBases port js 1 ≤ finalBases port js 1 * divisor js := Nat.le_mul_of_pos_right _ hpos
    _ = 2 ^ laneBits port 0 js := h.symm

/-- **Every owner row has at most all input positions**, `n * 2 ^ inputLanes`. -/
theorem length_orbitOwnerRow_le (lam : List (List Bool)) (b : Fin (T.outputBases k n)) :
    (orbitOwnerRow base v fixed lam b).length ≤ n * 2 ^ T.inputLanes r k := by
  classical
  unfold orbitOwnerRow
  split_ifs
  · rw [List.length_map]
    exact SelectedBlocks.length_ownerList_le _ _ _ _
  · exact Nat.zero_le _

/-- **Every row of the owner table has at most all input positions.** -/
theorem length_le_of_mem_orbitOwnerTable {b : Fin (T.outputBases k n)}
    {row : List (ℕ × BitString (T.inputLanes r k))} (h : row ∈ orbitOwnerTable base v fixed b) :
    row.length ≤ n * 2 ^ T.inputLanes r k := by
  rcases mem_layoutTable h with rfl | ⟨j, rfl⟩
  · exact Nat.zero_le _
  · exact length_orbitOwnerRow_le base v fixed _ b

/-- **Every seed of the owner table has a cursor below the size of the input level.** -/
theorem cursor_lt_of_mem_orbitOwnerTable {b : Fin (T.outputBases k n)}
    {row : List (ℕ × BitString (T.inputLanes r k))} (h : row ∈ orbitOwnerTable base v fixed b)
    {p : ℕ × BitString (T.inputLanes r k)} (hp : p ∈ row) : p.1 < n := by
  rcases mem_layoutTable h with rfl | ⟨j, rfl⟩
  · cases hp
  · rw [orbitOwnerRow_eq] at hp
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hp
    exact u.1.isLt

end Family

end BlockTables

end BinaryLane

end Cslib.Circuits.Frontier.ShrinkPacking
