/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeLeaves

/-!
# The leaves of a selected iteration

Two selections of one placement history, both following the fixed grid, have local data of the
same shape at every terminal position, and the same leaves wherever the halo quantities listed
as the keys of a leaf agree.

## Main definitions

* `NativeOwnerSchedule.SelectedBlocks.keysAt`: the halo quantities keying the leaf at every path
  of the local data of a selected iteration. The identity stage after the last block is keyed by
  the refresh keys of the last block, so that every key is a quantity of the width halo.

## Main results

* `NativeOwnerSchedule.SelectedBlocks.bundle_pair`: matching bundles, equal keys, and equal
  leaves under equal key values.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe Geometry SixPartyLayout PortRefresh RotationMap
open SixPartyLayout.NativeShrinkLookupBatch ShrinkVertexStep

namespace NativeOwnerSchedule.SelectedBlocks

open BlockTables PlacementTable.NativeBlock RefreshNumbering

variable {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  [IndexedGrid B.grid]
  {valid : B.Valid} (e : D ≃ Fin (Fintype.card D)) {r : ℕ}

/-- The keys of lower stage `i` of a block: the block keys at its owner, read from the bundle of
the remaining blocks in the common bank. -/
noncomputable def lowerKeys (orders : StageOrders) {k n : ℕ}
    {L : Level n B.degree (B.inputLanes r (k + 1))}
    {A : Level (B.nextBases n) B.degree (B.inputLanes r k)}
    {F : Level (B.outputBases k (B.nextBases n)) B.degree r}
    {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A}
    {rest : VertexIteration B r k A F} {input : L.Network K} {mid : A.Network K}
    {output : F.Network K} {middle : block.middle.Network K}
    {words : PayloadTape (guessRows B.port (B.inputLanes r k) B.degrees n)}
    {tape : B.IterationTape r k (B.nextBases n)}
    (shrinking : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input middle
      words)
    (later : SelectedBlocks valid r rest mid output tape)
    (old : RecordFamily (NumberedPosition n (B.inputLanes r (k + 1)))) (ord : AddrOrder old)
    (v : NumberedPosition (B.outputBases k (B.nextBases n)) r) (i : ℕ) (q : List ℕ) :
    List (B.HaloQuantity r (k + 1) n) :=
  ScalarIndex.withBank (eval := later.prepared (block.terminalRecords old)) (v := v) (fun b =>
    let ub := later.bundle orders (block.terminalRecords old) (block.addrOrder orders ord) v b
    if h : i < ub.data.recipe.oldOut.length then
      blockKeys valid e orders shrinking old ord (ub.owners.symm ⟨i, h⟩).val q
    else []) []

/-- **The keys of the leaves of a selected iteration**, by path. The identity stage at the
input is keyed by its input widths; the identity stage after the last block by the refresh keys
of the last block; a lower stage by the block keys of its owner; and the upper stage by the
lifted keys of the remaining blocks. The owner numbers are read from the bundle of the remaining
blocks in the common bank. -/
noncomputable def keysAt (orders : StageOrders) :
    {t n : ℕ} → {A : Level n B.degree (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) B.degree r} → {history : VertexIteration B r t A F} →
    {input : A.Network K} → {output : F.Network K} → {tape : B.IterationTape r t n} →
    (selection : SelectedBlocks valid r history input output tape) →
    (old : RecordFamily (NumberedPosition n (B.inputLanes r t))) → (ord : AddrOrder old) →
    (v : NumberedPosition (B.outputBases t n) r) → List ℕ → List (B.HaloQuantity r t n)
  | 0, _, A, _, _, _, _, _, .nil .., _, _, v, _ =>
    (List.finRange (B.degree + B.degree)).map fun i =>
      .width 0 0 (arcNumber _ _ _ (A.halfArc v (finSumFinEquiv.symm i)))
  | 1, _, _, _, _, _, _, _, .cons (block := block) _ _ shrinking later, old, ord, v, p =>
    match p with
    | [] => []
    | 0 :: _ => refreshKeys valid e block v
    | (i + 1) :: q => lowerKeys e orders shrinking later old ord v i q
  | _ + 2, _, _, _, _, _, _, _, .cons (block := block) _ _ shrinking later, old, ord, v, p =>
    match p with
    | [] => []
    | 0 :: q => (keysAt orders later (block.terminalRecords old) (block.addrOrder orders ord) v
        q).map HaloQuantity.lift
    | (i + 1) :: q => lowerKeys e orders shrinking later old ord v i q
termination_by structural selection => selection

section Cons

variable {k n : ℕ} {L : Level n B.degree (B.inputLanes r (k + 1))}
  {A : Level (B.nextBases n) B.degree (B.inputLanes r k)}
  {F : Level (B.outputBases k (B.nextBases n)) B.degree r}
  {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A}
  {rest : VertexIteration B r k A F}
  {input input' : L.Network K} {mid mid' : A.Network K} {output output' : F.Network K}
  {tape tape' : B.IterationTape r (k + 1) n}
  {choice : B.BlockSelection valid block input mid}
  {choice' : B.BlockSelection valid block input' mid'}
  {words : choice.words B = tape.1} {words' : choice'.words B = tape'.1}
  {shrinking : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input
    choice.middle choice.tape}
  {shrinking' : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input'
    choice'.middle choice'.tape}
  {later : SelectedBlocks valid r rest mid output tape.2}
  {later' : SelectedBlocks valid r rest mid' output' tape'.2}
  (orders : StageOrders) (old : RecordFamily (NumberedPosition n (B.inputLanes r (k + 1))))
  (ord : AddrOrder old) (v : NumberedPosition (B.outputBases (k + 1) n) r)

omit [ScalarIndex K] [IndexedGrid B.grid] in
theorem value_mid_width (a : ℕ) :
    (SelectedBlocks.cons (tape := tape) choice words shrinking later).value e
      (.width 0 B.degrees.length a) = widthNum choice.middle a :=
  shrinking.widthAt_length a

omit [ScalarIndex K] [IndexedGrid B.grid] in
theorem value_refreshWord (y : Fin (beforeRefresh B.degrees n) × BitString (B.inputLanes r k))
    (p : Fin (2 ^ B.port)) (d : D) :
    (SelectedBlocks.cons (tape := tape) choice words shrinking later).value e
      (.word (Sum.inl (refreshWord e (B.inputLanes r k) n y p d))) =
      (choice.words B).2 y (p, d) := by
  change visitOrder valid e _ n tape.1 (refreshWord e _ n y p d) = _
  rw [visitOrder_refreshWord, ← words]

theorem keysAt_cons_succ (i : ℕ) (q : List ℕ) :
    keysAt e orders (SelectedBlocks.cons (tape := tape) choice words shrinking later) old ord v
      ((i + 1) :: q) = lowerKeys e orders shrinking later old ord v i q := by
  cases k <;> rfl

/-- The keys of a lower stage are the block keys of its owner. -/
theorem lowerKeys_owner
    (b : (later.prepared (block.terminalRecords old)).ScalarBank v ScalarIndex.scalar)
    (m : {z // rest.place z = v}) (q : List ℕ) :
    lowerKeys e orders shrinking later old ord v
      ((later.bundle orders _ (block.addrOrder orders ord) v b).owners m) q =
      blockKeys valid e orders shrinking old ord m.val q := by
  unfold lowerKeys
  rw [ScalarIndex.withBank_eq b]
  dsimp only
  rw [dite_eq_left ((later.bundle orders _ (block.addrOrder orders ord) v b).owners m).isLt]
  exact congrArg (fun m' : {z // rest.place z = v} =>
    blockKeys valid e orders shrinking old ord m'.val q)
    ((later.bundle orders _ (block.addrOrder orders ord) v b).owners.symm_apply_apply m)

/-- Matching remaining blocks and shrinking summands with the same keys give the same lower
keys. -/
theorem lowerKeys_congr
    {b : (later.prepared (block.terminalRecords old)).ScalarBank v ScalarIndex.scalar}
    {b' : (later'.prepared (block.terminalRecords old)).ScalarBank v ScalarIndex.scalar}
    (h : Bundle.Match (later.bundle orders _ (block.addrOrder orders ord) v b)
      (later'.bundle orders _ (block.addrOrder orders ord) v b'))
    (hk : ∀ w, shrinking.keysAt orders old ord w = shrinking'.keysAt orders old ord w) :
    lowerKeys e orders shrinking later old ord v =
      lowerKeys e orders shrinking' later' old ord v := by
  funext i q
  unfold lowerKeys
  rw [ScalarIndex.withBank_eq b, ScalarIndex.withBank_eq b']
  dsimp only
  have hlen := Bundle.Match.oldOut_length
    (b := later.bundle orders _ (block.addrOrder orders ord) v b)
    (later'.bundle orders _ (block.addrOrder orders ord) v b')
  by_cases hi : i < (later.bundle orders _ (block.addrOrder orders ord) v
      b).data.recipe.oldOut.length
  · have hi' := hi.trans_eq hlen
    refine (dite_eq_left hi).trans (Eq.trans ?_ (dite_eq_left hi').symm)
    exact (congrArg (fun m' : {z // rest.place z = v} =>
      blockKeys valid e orders shrinking old ord m'.val q) (h.owners_symm i hi hi')).trans
      (congrFun (blockKeys_congr valid e orders shrinking shrinking' old ord _ (hk _)) q)
  · have hi' : ¬i < (later'.bundle orders _ (block.addrOrder orders ord) v
        b').data.recipe.oldOut.length :=
      fun h' => hi (h'.trans_eq hlen.symm)
    exact (dite_eq_right (e := fun _ => []) hi).trans (dite_eq_right (e := fun _ => []) hi').symm

/-- **The upper stage after the last block**: the identity stage at a restored position, keyed
by the refresh keys of the last block. -/
theorem upper_zero (hk0 : k = 0) (fc : choice.FollowsFixedGrid B)
    (fc' : choice'.FollowsFixedGrid B)
    (bank : ((SelectedBlocks.cons (tape := tape) choice words shrinking later).prepared
      old).ScalarBank v (ScalarIndex.scalar (K := K)))
    (bank' : ((SelectedBlocks.cons (tape := tape') choice' words' shrinking' later').prepared
      old).ScalarBank v (ScalarIndex.scalar (K := K))) :
    LocalData.LeafAgree (later.bundle orders _ (block.addrOrder orders ord) v bank.upper).data
        (later'.bundle orders _ (block.addrOrder orders ord) v bank'.upper).data
        (fun p => keysAt e orders (SelectedBlocks.cons (tape := tape) choice words shrinking later)
          old ord v (0 :: p))
        ((SelectedBlocks.cons (tape := tape) choice words shrinking later).value e)
        ((SelectedBlocks.cons (tape := tape') choice' words' shrinking' later').value e) ∧
      ∀ q, keysAt e orders (SelectedBlocks.cons (tape := tape) choice words shrinking later)
          old ord v (0 :: q) =
        keysAt e orders (SelectedBlocks.cons (tape := tape') choice' words' shrinking' later')
          old ord v (0 :: q) := by
  subst hk0
  have hlev := levelRecWidth_eq_of_keys valid e choice choice'
    (value_mid_width e (words := words) (shrinking := shrinking) (later := later))
    (value_mid_width e (words := words') (shrinking := shrinking') (later := later'))
    (value_refreshWord e (words := words) (shrinking := shrinking) (later := later))
    (value_refreshWord e (words := words') (shrinking := shrinking') (later := later')) fc fc' v
  cases later
  cases later'
  exact ⟨LocalData.LeafAgree.identity fun hk => Finset.sum_congr rfl fun i _ => hlev hk i,
    fun _ => rfl⟩

/-- **The upper stage before the last block**: the remaining blocks, keyed by their lifted
keys. -/
theorem upper_succ (hk0 : k ≠ 0)
    (bank : ((SelectedBlocks.cons (tape := tape) choice words shrinking later).prepared
      old).ScalarBank v (ScalarIndex.scalar (K := K)))
    (bank' : ((SelectedBlocks.cons (tape := tape') choice' words' shrinking' later').prepared
      old).ScalarBank v (ScalarIndex.scalar (K := K)))
    (hleaf : LocalData.LeafAgree
      (later.bundle orders _ (block.addrOrder orders ord) v bank.upper).data
      (later'.bundle orders _ (block.addrOrder orders ord) v bank'.upper).data
      (later.keysAt e orders _ (block.addrOrder orders ord) v) (later.value e) (later'.value e))
    (hkeys : later.keysAt e orders _ (block.addrOrder orders ord) v =
      later'.keysAt e orders _ (block.addrOrder orders ord) v) :
    LocalData.LeafAgree (later.bundle orders _ (block.addrOrder orders ord) v bank.upper).data
        (later'.bundle orders _ (block.addrOrder orders ord) v bank'.upper).data
        (fun p => keysAt e orders (SelectedBlocks.cons (tape := tape) choice words shrinking later)
          old ord v (0 :: p))
        ((SelectedBlocks.cons (tape := tape) choice words shrinking later).value e)
        ((SelectedBlocks.cons (tape := tape') choice' words' shrinking' later').value e) ∧
      ∀ q, keysAt e orders (SelectedBlocks.cons (tape := tape) choice words shrinking later)
          old ord v (0 :: q) =
        keysAt e orders (SelectedBlocks.cons (tape := tape') choice' words' shrinking' later')
          old ord v (0 :: q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  refine ⟨LocalData.LeafAgree.mono
    (keys := fun p => (later.keysAt e orders _ (block.addrOrder orders ord) v p).map
      HaloQuantity.lift) ?_ fun _ _ hq => hq, fun q => ?_⟩
  · refine (LocalData.LeafAgree.map_iff _).mpr (hleaf.congr_val fun _ q _ h => ?_)
    exact (value_lift e choice words shrinking later q).symm.trans
      (h.trans (value_lift e choice' words' shrinking' later' q))
  · exact congrArg (List.map HaloQuantity.lift) (congrFun hkeys q)

/-- **A block and the remaining blocks.** The bundles of two selections starting with one block
match, have the same keys, and the same leaves under equal key values, when the remaining blocks
match and their upper stages agree. -/
theorem cons_pair (fc : choice.FollowsFixedGrid B) (fc' : choice'.FollowsFixedGrid B)
    (bank : ((SelectedBlocks.cons (tape := tape) choice words shrinking later).prepared
      old).ScalarBank v (ScalarIndex.scalar (K := K)))
    (bank' : ((SelectedBlocks.cons (tape := tape') choice' words' shrinking' later').prepared
      old).ScalarBank v (ScalarIndex.scalar (K := K)))
    (hU : ∀ (b : (later.prepared (block.terminalRecords old)).ScalarBank v
        (ScalarIndex.scalar (K := K)))
      (b' : (later'.prepared (block.terminalRecords old)).ScalarBank v
        (ScalarIndex.scalar (K := K))),
      Bundle.Match (later.bundle orders _ (block.addrOrder orders ord) v b)
        (later'.bundle orders _ (block.addrOrder orders ord) v b'))
    (hupper : LocalData.LeafAgree
        (later.bundle orders _ (block.addrOrder orders ord) v bank.upper).data
        (later'.bundle orders _ (block.addrOrder orders ord) v bank'.upper).data
        (fun p => keysAt e orders (SelectedBlocks.cons (tape := tape) choice words shrinking later)
          old ord v (0 :: p))
        ((SelectedBlocks.cons (tape := tape) choice words shrinking later).value e)
        ((SelectedBlocks.cons (tape := tape') choice' words' shrinking' later').value e))
    (hkeys0 : ∀ q, keysAt e orders (SelectedBlocks.cons (tape := tape) choice words shrinking
        later) old ord v (0 :: q) =
      keysAt e orders (SelectedBlocks.cons (tape := tape') choice' words' shrinking' later')
        old ord v (0 :: q)) :
    Bundle.Match
        ((SelectedBlocks.cons (tape := tape) choice words shrinking later).bundle orders old ord v
          bank)
        ((SelectedBlocks.cons (tape := tape') choice' words' shrinking' later').bundle orders old
          ord v bank') ∧
      keysAt e orders (SelectedBlocks.cons (tape := tape) choice words shrinking later) old ord
          v =
        keysAt e orders (SelectedBlocks.cons (tape := tape') choice' words' shrinking' later')
          old ord v ∧
      LocalData.LeafAgree
        ((SelectedBlocks.cons (tape := tape) choice words shrinking later).bundle orders old ord v
          bank).data
        ((SelectedBlocks.cons (tape := tape') choice' words' shrinking' later').bundle orders old
          ord v bank').data
        (keysAt e orders (SelectedBlocks.cons (tape := tape) choice words shrinking later) old ord
          v)
        ((SelectedBlocks.cons (tape := tape) choice words shrinking later).value e)
        ((SelectedBlocks.cons (tape := tape') choice' words' shrinking' later').value e) := by
  have hblock := fun w b b' => BlockSelection.bundle_pair valid e choice choice'
    (value_mid_width e (words := words) (shrinking := shrinking) (later := later))
    (value_mid_width e (words := words') (shrinking := shrinking') (later := later'))
    (value_refreshWord e (words := words) (shrinking := shrinking) (later := later))
    (value_refreshWord e (words := words') (shrinking := shrinking') (later := later'))
    orders fc fc' shrinking shrinking' (value_shrinkQuantity e choice words shrinking later)
    (value_shrinkQuantity e choice' words' shrinking' later') old ord w b b'
  have hsk (w) : shrinking.keysAt orders old ord w = shrinking'.keysAt orders old ord w :=
    (SelectedShrinks.bundle_pair orders shrinking shrinking' old ord w
      (shrinking.indexBank _ w) (shrinking'.indexBank _ w)).2.1
  refine ⟨Bundle.Match.append _ _ (hU _ _) fun m => (hblock m.val _ _).1, ?_, ?_⟩
  · funext p
    rcases p with _ | ⟨_ | i, q⟩
    · cases k <;> rfl
    · exact hkeys0 q
    · exact (keysAt_cons_succ e orders old ord v i q).trans
        ((congrFun (congrFun (lowerKeys_congr e orders old ord v (hU bank.upper bank'.upper) hsk)
          i) q).trans
          (keysAt_cons_succ e orders old ord v i q).symm)
  · refine Bundle.leafAgree_append _ _ (hU _ _) hupper fun m => ?_
    refine LocalData.LeafAgree.mono (keys := blockKeys valid e orders shrinking old ord m.val)
      (hblock m.val _ _).2 fun p q hq => ?_
    exact (congrArg (q ∈ ·) ((keysAt_cons_succ e orders old ord v _ p).trans
      (lowerKeys_owner e orders old ord v bank.upper m p))).mpr hq

end Cons

variable {t n : ℕ} {A : Level n B.degree (B.inputLanes r t)}
  {F : Level (B.outputBases t n) B.degree r} {history : VertexIteration B r t A F}
  {input input' : A.Network K} {output output' : F.Network K}
  {tape tape' : B.IterationTape r t n}

/-- **Two selections of one placement history, both following the fixed grid,** have matching
bundles at every terminal position, in any banks into the common scalar list, the same keys,
and the same leaves wherever their values agree on the keys of the leaf. -/
theorem bundle_pair (orders : StageOrders)
    (sel : SelectedBlocks valid r history input output tape)
    (sel' : SelectedBlocks valid r history input' output' tape') (hg : sel.AllFollowGrid)
    (hg' : sel'.AllFollowGrid) (old : RecordFamily (NumberedPosition n (B.inputLanes r t)))
    (ord : AddrOrder old) (v : NumberedPosition (B.outputBases t n) r)
    (bank : (sel.prepared old).ScalarBank v (ScalarIndex.scalar (K := K)))
    (bank' : (sel'.prepared old).ScalarBank v (ScalarIndex.scalar (K := K))) :
    Bundle.Match (sel.bundle orders old ord v bank) (sel'.bundle orders old ord v bank') ∧
      sel.keysAt e orders old ord v = sel'.keysAt e orders old ord v ∧
      LocalData.LeafAgree (sel.bundle orders old ord v bank).data
        (sel'.bundle orders old ord v bank').data (sel.keysAt e orders old ord v)
        (sel.value e) (sel'.value e) := by
  induction sel with
  | @nil n A N tape =>
    cases sel' with
    | nil N' tape'' =>
    refine ⟨Bundle.Match.identity _ _ _ _ _ _ _, rfl, ?_⟩
    refine LocalData.LeafAgree.identity fun hk => Finset.sum_congr rfl fun i _ => ?_
    have hq := hk (.width 0 0 (arcNumber _ _ _ (A.halfArc v (finSumFinEquiv.symm i))))
      (List.mem_map_of_mem (List.mem_finRange i))
    exact (widthNum_arcNumber _ _).symm.trans (hq.trans (widthNum_arcNumber _ _))
  | @cons k n L A F block rest input mid output tape choice words shrinking later ih =>
    cases sel' with
    | cons choice' words' shrinking' later' =>
    have hU := fun b b' => (ih later' hg.2 hg'.2 (block.terminalRecords old)
      (block.addrOrder orders ord) v b b').1
    by_cases hk0 : k = 0
    · obtain ⟨h₁, h₂⟩ := upper_zero e orders old ord v hk0 hg.1 hg'.1 bank bank'
      exact cons_pair e orders old ord v hg.1 hg'.1 bank bank' hU h₁ h₂
    · have hl := ih later' hg.2 hg'.2 (block.terminalRecords old) (block.addrOrder orders ord) v
        bank.upper bank'.upper
      obtain ⟨h₁, h₂⟩ := upper_succ e orders old ord v hk0 bank bank' hl.2.2 hl.2.1
      exact cons_pair e orders old ord v hg.1 hg'.1 bank bank' hU h₁ h₂

end NativeOwnerSchedule.SelectedBlocks

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
