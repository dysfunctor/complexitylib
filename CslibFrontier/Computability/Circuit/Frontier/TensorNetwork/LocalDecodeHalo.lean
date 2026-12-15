/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodePairs

/-!
# The keys of the leaves lie in the halo

Every key of a leaf of the local data of a selected iteration at a terminal position of `X` is a
listed quantity of the halo of `W` and `X`: a word of the halo, or a width of the width halo.
The only exception is an iteration without blocks, whose keys are input widths.

## Main definitions

* `ShrinkVertexHistory.HaloListed`: a shrinking quantity listed in the halo.

## Main results

* `BlockVertexHistory.halfArc_mem_midArcs`: the half-wires of a pre-refresh position restored
  into `X` are arcs of the width halo `midArcs`.
* `NativeOwnerSchedule.SelectedShrinks.keysAt_listed`: the keys of a selected shrinking summand
  are listed.
* `NativeOwnerSchedule.SelectedBlocks.keysAt_mem_quantities`: the keys of a selected iteration
  are quantities of the halo.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe Geometry SixPartyLayout PortRefresh RotationMap
open SixPartyLayout.NativeShrinkLookupBatch ShrinkVertexStep

namespace BlockVertexHistory

variable {D : Type} {port d₀ pad suffix n : ℕ}
  {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {F : Level (beforeRefresh js n * 2 ^ port) d₀ suffix}
  (place : BlockVertexHistory ports hn nl slots js A F)

/-- **The half-wires of a restored position are read.** Every half-wire of a pre-refresh position
restored into `X` is an arc of the width halo `midArcs`. -/
theorem halfArc_mem_midArcs {W : Set (Arc (beforeRefresh js n * 2 ^ port) d₀ suffix)}
    {X : Set (Fin (beforeRefresh js n * 2 ^ port) × BitString suffix)}
    {y : Fin (beforeRefresh js n) × BitString (port + suffix)}
    (hy : y ∈ place.midPositions X) (s : Fin (2 ^ port) ⊕ Fin (2 ^ port)) :
    place.middle.halfArc y s ∈ place.midArcs W X := by
  have hreg : ((RefreshNumbering.input place.middle).nodes y).1 ∈ place.regions W X := by
    refine Or.inl ⟨_, hy, ?_⟩
    change ((RefreshNumbering.output place.middle ports hn nl slots).nodes.symm
      ((RefreshNumbering.output place.middle ports hn nl slots).nodes
        ((RefreshNumbering.input place.middle).nodes y))).1 = _
    rw [Equiv.symm_apply_apply]
  rcases s with i | i
  · have h := congrArg Prod.fst
      ((RefreshNumbering.input place.middle).source_eq (place.middle.halfArc y (.inl i)))
    exact Or.inl (h ▸ hreg)
  · have h := congrArg Prod.fst
      ((RefreshNumbering.input place.middle).target_eq (place.middle.halfArc y (.inr i)))
    have hr : site (place.middle.route (place.middle.halfArc y (.inr i))) = y := by
      change site (place.middle.route (place.middle.route.symm ((y.1, i), y.2))) = y
      rw [Equiv.apply_symm_apply]
      rfl
    change _ = ((RefreshNumbering.input place.middle).nodes
      (site (place.middle.route (place.middle.halfArc y (.inr i))))).1 at h
    rw [hr] at h
    exact Or.inr (h ▸ hreg)

end BlockVertexHistory

namespace ShrinkVertexHistory

variable {port suffix : ℕ}

/-- **A listed shrinking quantity**: a width of the width halo, or a column of a row of the row
halo, for the terminal arcs `W` and positions `X`. -/
def HaloListed {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C)
    (W : Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix)))
    (X : Set (Fin (beforeRefresh js n) × BitString (port + suffix))) :
    StageQuantity port suffix js n → Prop
  | .inl p => p ∈ hist.widthList W X
  | .inr p => p.1 ∈ hist.rows W X

section Cons

variable {n j : ℕ} {js : List ℕ}
  {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
  {C : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}
  {step : ShrinkVertexStep A B} {rest : ShrinkVertexHistory port suffix js B C}
  {W : Set (Arc (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix))}
  {X : Set (Fin (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) × BitString (port + suffix))}

/-- A listed quantity of the remaining levels lifts to a listed quantity. -/
theorem haloListed_lift {q : StageQuantity port suffix js (n * 2 ^ tagBits (2 ^ j))}
    (h : rest.HaloListed W X q) : (ShrinkVertexHistory.cons step rest).HaloListed W X q.lift := by
  rcases q with ⟨s, a⟩ | ⟨i, c⟩
  · exact List.mem_append_right _ (List.mem_map_of_mem (f := fun p => (p.1 + 1, p.2)) h)
  · exact Or.inr ⟨i, h, rfl⟩

/-- The step keys at a position placed into `X` are listed. -/
theorem haloListed_stepKeys
    {u : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString (laneBits port suffix js)}
    (hu : rest.place u ∈ X) {q : StageQuantity port suffix (j :: js) n}
    (hq : q ∈ stepKeys step u) : (ShrinkVertexHistory.cons step rest).HaloListed W X q := by
  classical
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    refine List.mem_append_left _ (List.mem_map_of_mem ?_)
    obtain ⟨a', ha', rfl⟩ := mem_arcNums.mp ha
    refine arcNumber_mem_arcNums ?_
    rcases ha' with h | ⟨m, s, hs, hd⟩
    · exact Or.inl ⟨u, hu, h⟩
    · exact Or.inr ⟨m, Or.inl ⟨u, hu, s, hs⟩, hd⟩
  · obtain ⟨i, hi, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq
    obtain ⟨s, hs⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
    exact Or.inl ⟨i, ⟨step.motifAt i, Or.inl ⟨u, hu, s, hs⟩, by simp⟩, rfl⟩

end Cons

end ShrinkVertexHistory

namespace NativeOwnerSchedule.SelectedShrinks

open ShrinkVertexHistory

variable {K : Type} [Field K] [ScalarIndex K] {S : ShrinkGrid K} [IndexedGrid S] {port suffix : ℕ}
  {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
  {hist : ShrinkVertexHistory port suffix js A C} {N : A.Network K} {M : C.Network K}
  {words : PayloadTape (guessRows port suffix js n)}

/-- **The keys of a selected shrinking summand are listed.** At a terminal position of `X`, when
the half-wires of the positions of `X` lie in `W`, every key of every leaf is a listed quantity of
the halo of `W` and `X`. -/
theorem keysAt_listed (orders : StageOrders) (sel : SelectedShrinks S port suffix hist N M words)
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) (ord : AddrOrder old)
    {W : Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix))}
    {X : Set (Fin (beforeRefresh js n) × BitString (port + suffix))}
    (hW : ∀ y ∈ X, ∀ s, C.halfArc y s ∈ W)
    {v : NumberedPosition (beforeRefresh js n) (port + suffix)}
    (hv : v ∈ X) (p : List ℕ) {q : StageQuantity port suffix js n}
    (hq : q ∈ sel.keysAt orders old ord v p) : hist.HaloListed W X q := by
  induction sel generalizing p with
  | @nil n A N words =>
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    exact List.mem_map_of_mem (arcNumber_mem_arcNums (hW v hv _))
  | @cons n j js A B C step rest N M words term order layout grid stored later ih =>
    rcases p with _ | ⟨_ | i, p⟩
    · exact absurd hq List.not_mem_nil
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      exact haloListed_lift (ih (step.terminalRecords old) _ hW hv p hq')
    · rw [keysAt_cons_succ] at hq
      split at hq
      · rename_i h
        let u := ((later.bundle orders (step.terminalRecords old)
          (step.addrOrder (orders.shrink step) ord) v
          (later.indexBank _ v)).owners.symm ⟨i, h⟩)
        exact haloListed_stepKeys ((congrArg (· ∈ X) u.property).mpr hv) hq
      · exact absurd hq List.not_mem_nil

end NativeOwnerSchedule.SelectedShrinks

namespace BlockTables

open NativeOwnerSchedule RefreshNumbering PlacementTable.NativeBlock

variable {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  [IndexedGrid B.grid]
  (valid : B.Valid) (e : D ≃ Fin (Fintype.card D)) {r k n : ℕ}
  {L : Level n B.degree (B.inputLanes r (k + 1))}
  {A : Level (B.nextBases n) B.degree (B.inputLanes r k)}

/-- **A listed quantity of a block**: a word of the block read for the arcs `W` and the positions
`X`, or a width of the width halo of its shrinking summand. -/
def BlockListed
    (block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A)
    (W : Set (Arc (B.nextBases n) B.degree (B.inputLanes r k)))
    (X : Set (Fin (B.nextBases n) × BitString (B.inputLanes r k)))
    (q : B.HaloQuantity r (k + 1) n) : Prop :=
  (∃ w ∈ blockWords valid e block W X, q = .word (Sum.inl w)) ∨
    ∃ p ∈ block.shrinking.widthList (block.midArcs W X) (block.midPositions X),
      q = .width 0 p.1 p.2

variable {valid e}

omit [ScalarIndex K] [IndexedGrid B.grid] in
/-- The refresh keys at a restored position of `X` are listed. -/
theorem refreshKeys_blockListed
    {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A}
    {W : Set (Arc (B.nextBases n) B.degree (B.inputLanes r k))}
    {X : Set (Fin (B.nextBases n) × BitString (B.inputLanes r k))}
    {u : NumberedPosition (B.nextBases n) (B.inputLanes r k)} (hu : u ∈ X)
    {q : B.HaloQuantity r (k + 1) n} (hq : q ∈ refreshKeys valid e block u) :
    BlockListed valid e block W X q := by
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    obtain ⟨a', ha', rfl⟩ := mem_arcNums.mp ha
    exact Or.inr ⟨_, block.shrinking.length_mem_widthList
      (arcNumber_mem_arcNums (block.regionArcs_subset_midArcs_of_mem hu ha')), rfl⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
    obtain ⟨⟨p, d⟩, _, rfl⟩ := List.mem_map.mp hw
    exact Or.inl ⟨_, Or.inr ⟨(_, p, d), ⟨block.mem_regions_of_mem hu, Set.mem_univ _⟩, rfl⟩,
      rfl⟩

/-- **The block keys at a restored position of `X` are listed.** -/
theorem blockKeys_blockListed (orders : StageOrders)
    {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A}
    {input : L.Network K} {middle : block.middle.Network K}
    {tape : PayloadTape (guessRows B.port (B.inputLanes r k) B.degrees n)}
    (shrinking : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input middle
      tape)
    (old : RecordFamily (NumberedPosition n (B.inputLanes r (k + 1)))) (ord : AddrOrder old)
    {W : Set (Arc (B.nextBases n) B.degree (B.inputLanes r k))}
    {X : Set (Fin (B.nextBases n) × BitString (B.inputLanes r k))}
    {u : NumberedPosition (B.nextBases n) (B.inputLanes r k)} (hu : u ∈ X) (p : List ℕ)
    {q : B.HaloQuantity r (k + 1) n} (hq : q ∈ blockKeys valid e orders shrinking old ord u p) :
    BlockListed valid e block W X q := by
  rcases p with _ | ⟨_ | i, p⟩
  · exact absurd hq List.not_mem_nil
  · exact refreshKeys_blockListed hu hq
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    have hy : (vertices block.middle B.graph valid.portOrder valid.loopless B.slots).symm u ∈
        block.midPositions X := by
      change vertices block.middle B.graph valid.portOrder valid.loopless B.slots
        ((vertices block.middle B.graph valid.portOrder valid.loopless B.slots).symm u) ∈ X
      exact (congrArg (· ∈ X) (Equiv.apply_symm_apply _ u)).mpr hu
    have h := shrinking.keysAt_listed orders old ord
      (fun y hy s => block.halfArc_mem_midArcs (W := W) hy s) hy p hq'
    rcases q' with ⟨s, a⟩ | ⟨i, c⟩
    · exact Or.inr ⟨(s, a), h, rfl⟩
    · exact Or.inl ⟨_, Or.inl ⟨(i, c), ⟨h, Set.mem_univ _⟩, rfl⟩, rfl⟩

end BlockTables

namespace NativeOwnerSchedule.SelectedBlocks

open BlockTables PlacementTable.NativeBlock RefreshNumbering

variable {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  [IndexedGrid B.grid]
  {valid : B.Valid} (e : D ≃ Fin (Fintype.card D)) {r : ℕ}

section Cons

variable {k n : ℕ} {L : Level n B.degree (B.inputLanes r (k + 1))}
  {A : Level (B.nextBases n) B.degree (B.inputLanes r k)}
  {F : Level (B.outputBases k (B.nextBases n)) B.degree r}
  {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A}
  {rest : VertexIteration B r k A F}
  {W : Set (Arc (B.outputBases k (B.nextBases n)) B.degree r)}
  {X : Set (Fin (B.outputBases k (B.nextBases n)) × BitString r)}

omit [ScalarIndex K] [IndexedGrid B.grid] in
theorem blockListed_mem_quantities {q : B.HaloQuantity r (k + 1) n}
    (h : BlockListed valid e block (rest.need W X) {y | rest.place y ∈ X} q) :
    q ∈ (VertexIteration.cons block rest).quantities valid e W X := by
  classical
  refine (VertexIteration.mem_quantities valid e (.cons block rest) W X q).mpr ?_
  rcases h with ⟨w, hw, rfl⟩ | ⟨p, hp, rfl⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem
      (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)))))
  · exact Or.inr (List.mem_append_left _ (List.mem_map_of_mem hp))

omit [ScalarIndex K] [IndexedGrid B.grid] in
theorem lift_mem_quantities {q : B.HaloQuantity r k (B.nextBases n)}
    (h : q ∈ rest.quantities valid e W X) :
    q.lift ∈ (VertexIteration.cons block rest).quantities valid e W X := by
  refine (VertexIteration.mem_quantities valid e (.cons block rest) W X _).mpr ?_
  rcases (VertexIteration.mem_quantities valid e rest W X q).mp h with h | h
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    exact Or.inl (List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem hw)))
  · exact Or.inr (List.mem_append_right _ (List.mem_map_of_mem h))

theorem lowerKeys_blockListed (orders : StageOrders) {input : L.Network K} {mid : A.Network K}
    {output : F.Network K} {middle : block.middle.Network K}
    {words : PayloadTape (guessRows B.port (B.inputLanes r k) B.degrees n)}
    {tape : B.IterationTape r k (B.nextBases n)}
    (shrinking : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input middle
      words)
    (later : SelectedBlocks valid r rest mid output tape)
    (old : RecordFamily (NumberedPosition n (B.inputLanes r (k + 1)))) (ord : AddrOrder old)
    {v : NumberedPosition (B.outputBases k (B.nextBases n)) r} (hv : v ∈ X) (i : ℕ)
    (p : List ℕ) {q : B.HaloQuantity r (k + 1) n}
    (hq : q ∈ lowerKeys e orders shrinking later old ord v i p) :
    BlockListed valid e block (rest.need W X) {y | rest.place y ∈ X} q := by
  unfold lowerKeys ScalarIndex.withBank at hq
  split at hq
  case isFalse => exact absurd hq List.not_mem_nil
  rename_i hb
  dsimp only at hq
  split at hq
  · rename_i h
    let u := (later.bundle orders (block.terminalRecords old) (block.addrOrder orders ord) v
      (Classical.choice hb)).owners.symm ⟨i, h⟩
    exact blockKeys_blockListed orders shrinking old ord
      ((congrArg (· ∈ X) u.property).mpr hv) p hq
  · exact absurd hq List.not_mem_nil

end Cons

variable {t n : ℕ} {A : Level n B.degree (B.inputLanes r t)}
  {F : Level (B.outputBases t n) B.degree r} {history : VertexIteration B r t A F}
  {input : A.Network K} {output : F.Network K} {tape : B.IterationTape r t n}

/-- **The keys of a selected iteration lie in the halo.** At a terminal position of `X`, every key
of every leaf is a quantity of the halo of `W` and `X`, unless there are no blocks: then the keys
are input widths. -/
theorem keysAt_mem_quantities (orders : StageOrders)
    (sel : SelectedBlocks valid r history input output tape)
    (old : RecordFamily (NumberedPosition n (B.inputLanes r t))) (ord : AddrOrder old)
    {W : Set (Arc (B.outputBases t n) B.degree r)}
    {X : Set (Fin (B.outputBases t n) × BitString r)} {v : NumberedPosition (B.outputBases t n) r}
    (hv : v ∈ X) (p : List ℕ) {q : B.HaloQuantity r t n}
    (hq : q ∈ sel.keysAt e orders old ord v p) :
    q ∈ history.quantities valid e W X ∨ (t = 0 ∧ ∃ a, q = .width 0 0 a) := by
  induction sel generalizing p with
  | nil N tape =>
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    exact Or.inr ⟨rfl, _, rfl⟩
  | @cons t n L A F block rest input mid output tape choice words shrinking later ih =>
    left
    rcases p with _ | ⟨_ | i, p⟩
    · cases t <;> exact absurd hq List.not_mem_nil
    · cases t with
      | zero =>
        cases later
        exact blockListed_mem_quantities e (refreshKeys_blockListed hv hq)
      | succ t =>
        obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        rcases ih _ _ hv p hq' with h | ⟨h, _⟩
        · exact lift_mem_quantities e h
        · exact absurd h (Nat.succ_ne_zero t)
    · have hq' : q ∈ lowerKeys e orders shrinking later old ord v i p := by
        cases t <;> exact hq
      exact blockListed_mem_quantities e (lowerKeys_blockListed e orders shrinking later old ord
        hv i p hq')

end NativeOwnerSchedule.SelectedBlocks

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
