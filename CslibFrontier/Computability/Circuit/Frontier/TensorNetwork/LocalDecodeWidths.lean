/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeWords

/-!
# The halo widths of a selected iteration, from earlier halo quantities

A selected iteration at a terminal position reads two kinds of numbers that depend on the guess:
the words of its halo (`BlockTables.VertexIteration.haloWords`) and the widths of the arcs of its
width halo, at every stage of every block. A stage is a pair `(b, s)`: the level after `s`
shrinking steps of block `b`; stage `(b + 1, 0)` is the level after the refresh of block `b`.
Arcs are numbered by `ShrinkVertexStep.arcNumber`.

A *halo quantity* (`BlockTables.HaloQuantity`) is a word of the guess tape or the width of a
numbered arc at a stage. Each width is a function of a few earlier quantities, its dependencies
(`BlockTables.VertexIteration.deps`), which depend only on the placement history:

* an output arc of a shrinking step: the widths of the demand darts of the motif owning its slot,
  and the eight words of the descriptor row of that motif (`outputWidth_eq_of_choice`,
  `choice_val_eq_of_row`, `demandAt_congr`);
* a restored arc of a refresh: the widths of the old darts of its region and the refresh words of
  that region (`termNetwork_width_eq`, `BlockSelection.refresh_of_words`).

The congruence `SelectedBlocks.value_congr` says that two selections of one history on one input
network, both following the fixed grid, agreeing on the dependencies of a width agree on the
width. The quantities of a halo (`BlockTables.VertexIteration.quantities`) list the halo words and
the widths of the arcs of the width halo at every stage, sorted by stage; the dependencies of each
listed width are listed before it (`BlockTables.VertexIteration.deps_mem_quantities`).

## Main definitions

* `BlockTables.HaloQuantity`, `BlockTables.HaloQuantity.rank`: halo quantities and their stages.
* `NativeOwnerSchedule.SelectedBlocks.value`: the value of a halo quantity in a selection.
* `BlockTables.refreshKeys`: the pre-refresh widths and words at a restored position.
* `BlockTables.VertexIteration.deps`: the dependencies of a halo quantity.
* `BlockTables.VertexIteration.quantities`: the halo quantities of a terminal position, sorted.

## Main results

* `NativeOwnerSchedule.SelectedBlocks.value_congr`: a width is determined by its dependencies.
* `BlockTables.VertexIteration.deps_mem_quantities`: the dependencies of a listed width are
  listed, at an earlier stage.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry WidthNetwork NativeOwnerSchedule PortRefresh ShrinkVertexStep

/-! ### Numbered arcs -/

/-- The arc with a given number, if the number is in range. -/
def decodeArc (n d r a : ℕ) : Option (Arc n d r) :=
  if h : a < n * d * 2 ^ r then some ((arcNumber n d r).symm ⟨a, h⟩) else none

@[simp] theorem decodeArc_arcNumber {n d r : ℕ} (a : Arc n d r) :
    decodeArc n d r (arcNumber n d r a) = some a := by
  simp [decodeArc]

/-- The width of the arc with a given number, `0` out of range. -/
def widthNum {K : Type} {n d r : ℕ} {A : Level n d r} (N : A.Network K) (a : ℕ) : ℕ :=
  ((decodeArc n d r a).map N.width).getD 0

@[simp] theorem widthNum_arcNumber {K : Type} {n d r : ℕ} {A : Level n d r} (N : A.Network K)
    (a : Arc n d r) : widthNum N (arcNumber n d r a) = N.width a := by
  simp [widthNum]

open Classical in
/-- The numbers of the arcs of a set. -/
noncomputable def arcNums {n d r : ℕ} (S : Set (Arc n d r)) : List ℕ :=
  (Finset.univ.filter (· ∈ S)).toList.map fun a => (arcNumber n d r a : ℕ)

theorem mem_arcNums {n d r : ℕ} {S : Set (Arc n d r)} {i : ℕ} :
    i ∈ arcNums S ↔ ∃ a ∈ S, (arcNumber n d r a : ℕ) = i := by
  simp [arcNums]

theorem arcNumber_mem_arcNums {n d r : ℕ} {S : Set (Arc n d r)} {a : Arc n d r} (h : a ∈ S) :
    (arcNumber n d r a : ℕ) ∈ arcNums S :=
  mem_arcNums.mpr ⟨a, h, rfl⟩

theorem decodeArc_of_mem_arcNums {n d r : ℕ} {S : Set (Arc n d r)} {i : ℕ}
    (h : i ∈ arcNums S) : ∃ a ∈ S, decodeArc n d r i = some a := by
  obtain ⟨a, ha, rfl⟩ := mem_arcNums.mp h
  exact ⟨a, ha, decodeArc_arcNumber a⟩

/-! ### Quantities of a shrinking history -/

namespace ShrinkVertexHistory

/-- **A quantity of a shrinking summand**: the width of a numbered arc after some steps, or a
column of a descriptor row. -/
abbrev StageQuantity (port suffix : ℕ) (js : List ℕ) (n : ℕ) : Type :=
  (ℕ × ℕ) ⊕ (Fin (guessRows port suffix js n) × Fin 8)

/-- A quantity of the remaining levels, as a quantity with one more level. -/
def StageQuantity.lift {port suffix j : ℕ} {js : List ℕ} {n : ℕ} :
    StageQuantity port suffix js (n * 2 ^ tagBits (2 ^ j)) →
      StageQuantity port suffix (j :: js) n
  | .inl p => .inl (p.1 + 1, p.2)
  | .inr p => .inr (Fin.natAdd (bundleCount n j (laneBits port suffix js) *
      (3 * quarter (2 ^ j))) p.1, p.2)

end ShrinkVertexHistory

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- The input arcs read by the width of an output arc: the demand darts of the motif owning its
slot. -/
def DemandOf (b : Arc (n * 2 ^ tagBits (2 ^ j)) out r) (a : Arc n (2 ^ j) (shrinkBits j r)) :
    Prop :=
  ∃ s m i, step.outputNumbering.edges.symm b = .inl ⟨s, m, i⟩ ∧
    (relativeBundleOrder step.geometry).DemandDart m (step.inputNumbering.edges a)

/-- The descriptor rows read by the width of an output arc: the row of the motif owning its
slot. -/
def OwnerRow (b : Arc (n * 2 ^ tagBits (2 ^ j)) out r)
    (i : Fin (bundleCount n j r * (3 * quarter (2 ^ j)))) : Prop :=
  ∃ s i', step.outputNumbering.edges.symm b = .inl ⟨s, step.motifAt i, i'⟩

end ShrinkVertexStep

namespace ShrinkVertexHistory

variable {port suffix : ℕ}

section Inputs

variable {n j : ℕ} {js : List ℕ}
  (arcs : Set (Arc n (2 ^ j) (shrinkBits j (laneBits port suffix js))))
  (includeRow : Fin (bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j))) → Prop)
  [DecidablePred includeRow]

/-- The inputs of one shrinking step, with the selected arc widths followed by all eight
columns of each selected descriptor row in the prefix of the tape. -/
noncomputable def stepInputs : List (StageQuantity port suffix (j :: js) n) :=
  (arcNums arcs).map (fun a => .inl (0, a)) ++
    (Finset.univ.filter includeRow).toList.flatMap fun i =>
      (List.finRange 8).map fun c => .inr (Fin.castAdd (guessRows port suffix js _) i, c)

variable {arcs includeRow}

/-- To check all step inputs, check the requested widths and every column of each requested
row. This applies to both a single output width and the complete data at a site. -/
theorem forall_stepInputs {P : StageQuantity port suffix (j :: js) n → Prop} :
    (∀ q ∈ stepInputs arcs includeRow, P q) ↔
      (∀ a ∈ arcs, P (.inl (0, arcNumber _ _ _ a))) ∧
      ∀ i, includeRow i → ∀ c, P (.inr (Fin.castAdd (guessRows port suffix js _) i, c)) := by
  simp only [stepInputs, arcNums, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_flatMap, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_finRange, forall_const]

end Inputs

open Classical in
/-- **The dependencies of an output width of a step**: the widths of the demand darts of the
motif owning the slot of the arc numbered `a`, and the eight columns of the row of that motif. -/
noncomputable def stepDeps {n j : ℕ} {js : List ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
    (step : ShrinkVertexStep A B) (a : ℕ) : List (StageQuantity port suffix (j :: js) n) :=
  match decodeArc _ _ _ a with
  | none => []
  | some b => stepInputs {a' | step.DemandOf b a'} (step.OwnerRow b)

/-- **The dependencies of a width** after `s` steps of a shrinking history: those of its step at
`s = 1`, lifted from the remaining levels later, and none for the input widths. -/
noncomputable def depsAt : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    ShrinkVertexHistory port suffix js A C → ℕ → ℕ → List (StageQuantity port suffix js n)
  | _, _, _, _, .nil _, _, _ => []
  | _ :: _, _, _, _, .cons _ _, 0, _ => []
  | _ :: _, _, _, _, .cons step _, 1, a => stepDeps step a
  | _ :: _, _, _, _, .cons _ rest, s + 2, a => (depsAt rest (s + 1) a).map StageQuantity.lift

/-- **The widths of the width halo** of a shrinking history, as pairs of a stage and an arc
number: the arcs of `need` at every level. -/
noncomputable def widthList : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    ShrinkVertexHistory port suffix js A C →
    Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix)) →
    Set (Fin (beforeRefresh js n) × BitString (port + suffix)) → List (ℕ × ℕ)
  | _, _, _, _, .nil _, W, _ => (arcNums W).map ((0, ·))
  | _, _, _, _, .cons step rest, W, X =>
    (arcNums ((ShrinkVertexHistory.cons step rest).need W X)).map ((0, ·)) ++
      (widthList rest W X).map fun p => (p.1 + 1, p.2)

end ShrinkVertexHistory

/-! ### Values of a shrinking summand -/

namespace NativeOwnerSchedule.SelectedShrinks

open ShrinkVertexHistory

variable {K : Type} [Field K] {S : ShrinkGrid K} {port suffix : ℕ}

/-- **The width of a numbered arc after `s` steps** of a selected shrinking summand, `0` past
the last level. -/
noncomputable def widthAt : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    {hist : ShrinkVertexHistory port suffix js A C} → {N : A.Network K} →
    {M : C.Network K} → {words : PayloadTape (guessRows port suffix js n)} →
    SelectedShrinks S port suffix hist N M words → ℕ → ℕ → ℕ
  | [], _, _, _, _, _, _, _, .nil N _, s, a => if s = 0 then widthNum N a else 0
  | _ :: _, _, _, _, _, N, _, _, .cons .., 0, a => widthNum N a
  | _ :: _, _, _, _, _, _, _, _, .cons _ _ _ _ _ later, s + 1, a => widthAt later s a

variable {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
  {hist : ShrinkVertexHistory port suffix js A C} {N : A.Network K} {M : C.Network K}
  {words : PayloadTape (guessRows port suffix js n)}

/-- The value of a quantity of a selected shrinking summand. -/
noncomputable def stageValue (sel : SelectedShrinks S port suffix hist N M words) :
    StageQuantity port suffix js n → ℕ
  | .inl p => sel.widthAt p.1 p.2
  | .inr p => words p.1 p.2

/-- Before any step, the widths are those of the input. -/
theorem widthAt_zero (sel : SelectedShrinks S port suffix hist N M words) (a : ℕ) :
    sel.widthAt 0 a = widthNum N a := by
  cases sel <;> rfl

/-- After every step, the widths are those of the output. -/
theorem widthAt_length (sel : SelectedShrinks S port suffix hist N M words) (a : ℕ) :
    sel.widthAt js.length a = widthNum M a := by
  induction sel with
  | nil N words => rfl
  | cons term order layout grid stored later ih => exact ih

/-- **An output width of a shrinking summand is determined by its dependencies.** Two selected
summands of one history agreeing on the dependencies of a width after at least one step agree
on that width. -/
theorem widthAt_succ_congr {N' : A.Network K} {M' : C.Network K}
    {words' : PayloadTape (guessRows port suffix js n)}
    (sel : SelectedShrinks S port suffix hist N M words)
    (sel' : SelectedShrinks S port suffix hist N' M' words') (s a : ℕ)
    (h : ∀ p ∈ hist.depsAt (s + 1) a, sel.stageValue p = sel'.stageValue p) :
    sel.widthAt (s + 1) a = sel'.widthAt (s + 1) a := by
  induction sel generalizing s with
  | nil N words =>
    cases sel'
    simp [widthAt]
  | @cons n j js A B C step rest N M words term order layout grid stored later ih =>
    cases sel' with
    | cons term' order' layout' grid' stored' later' =>
    rcases s with _ | s
    · change later.widthAt 0 a = later'.widthAt 0 a
      rw [widthAt_zero later, widthAt_zero later']
      unfold widthNum
      cases hb : decodeArc _ _ _ a with
      | none => rfl
      | some b =>
        simp only [Option.map_some, Option.getD_some]
        have hmem (p) (hp : p ∈ stepDeps step a) := h p hp
        simp only [stepDeps, hb, forall_stepInputs] at hmem
        obtain ⟨widths, rows⟩ := hmem
        refine step.outputWidth_eq_of_choice S grid grid' b fun s m i hs => ⟨?_, ?_⟩
        · rw [order, order']
          refine (relativeBundleOrder step.geometry).demandAt_congr m fun e he => ?_
          let a := step.inputNumbering.edges.symm e
          have hp := widths a ⟨s, m, i, hs, by rwa [Equiv.apply_symm_apply]⟩
          exact (widthNum_arcNumber N a).symm.trans (hp.trans (widthNum_arcNumber N' a))
        · refine step.choice_val_eq_of_row S grid grid' (Fin.castAdd _) words words' stored
            stored' m (funext (rows _ ⟨s, i, ?_⟩))
          rwa [Equiv.apply_symm_apply]
    · change later.widthAt (s + 1) a = later'.widthAt (s + 1) a
      refine ih later' s fun p hp => ?_
      have hq := h (StageQuantity.lift p) (List.mem_map_of_mem hp)
      rcases p with p | p <;> exact hq

end NativeOwnerSchedule.SelectedShrinks

/-! ### Halo quantities of a placement history -/

namespace BlockTables

section Quantity

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- **A halo quantity**: a word of the charged iteration tape, or the width of the arc numbered
`a` at stage `(b, s)`, the level after `s` shrinking steps of block `b`. -/
inductive HaloQuantity (r k n : ℕ) where
  /-- A word of the iteration tape. -/
  | word (q : T.IterationWord r k n)
  /-- The width of the arc numbered `a` at stage `(b, s)`. -/
  | width (b s a : ℕ)

variable {T}

/-- A halo quantity of the remaining blocks, as a quantity with one more block. -/
def HaloQuantity.lift {r k n : ℕ} :
    T.HaloQuantity r k (T.nextBases n) → T.HaloQuantity r (k + 1) n
  | .word q => .word (Sum.inr q)
  | .width b s a => .width (b + 1) s a

/-- The stage of a halo quantity: `0` for a word, `1 + ` the index of the stage for a width. -/
def HaloQuantity.rank {r k n : ℕ} : T.HaloQuantity r k n → ℕ
  | .word _ => 0
  | .width b s _ => b * (T.degrees.length + 1) + s + 1

theorem HaloQuantity.rank_lift {r k n : ℕ} {q : T.HaloQuantity r k (T.nextBases n)}
    (hq : q.rank ≠ 0) : q.lift.rank = q.rank + (T.degrees.length + 1) := by
  rcases q with q | ⟨b, s, a⟩
  · exact absurd rfl hq
  · simp only [lift, rank]
    ring

end Quantity

open PlacementTable.NativeBlock

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D}
  (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {r : ℕ}

/-- A quantity of the shrinking summand of the first block, as a halo quantity: a width at stage
`(0, s)`, or a column of a shrinking row, as a word of the first block. -/
def shrinkQuantity {k n : ℕ} :
    ShrinkVertexHistory.StageQuantity T.port (T.inputLanes r k) T.degrees n →
      T.HaloQuantity r (k + 1) n
  | .inl p => .width 0 p.1 p.2
  | .inr p => .word (Sum.inl (shrinkWord v (T.inputLanes r k) n p.1 p.2))

/-- The words of the raw refresh indices of a region. -/
noncomputable def refreshWords (r n : ℕ) (y : Fin (beforeRefresh T.degrees n) × BitString r) :
    List (Fin (headWords T r n)) :=
  (Finset.univ : Finset (Fin (2 ^ T.port) × D)).toList.map fun q => refreshWord e r n y q.1 q.2

/-- **The dependencies of a restored width** of the first block: the widths of the old darts of
the region of the arc numbered `a`, before the refresh, and the refresh words of that region. -/
noncomputable def refreshDeps {k n : ℕ} {L : Level n T.degree (T.inputLanes r (k + 1))}
    {A : Level (T.nextBases n) T.degree (T.inputLanes r k)} {hn : 2 ≤ 2 ^ T.port}
    {nl : ∀ j i, T.graph.neighbor j i ≠ j}
    (block : BlockVertexHistory T.graph hn nl T.slots T.degrees L A) (a : ℕ) :
    List (T.HaloQuantity r (k + 1) n) :=
  match decodeArc (T.nextBases n) T.degree (T.inputLanes r k) a with
  | none => []
  | some b =>
    let y := (refreshPort block (site b)).1
    (arcNums (block.regionArcs y)).map (.width 0 T.degrees.length) ++
      (refreshWords e (T.inputLanes r k) n y).map fun w => .word (Sum.inl w)

section Refresh

open RefreshNumbering

variable {B : BlockTables K D} (valid : B.Valid) (e : D ≃ Fin (Fintype.card D)) {r k n : ℕ}
  {L : Level n B.degree (B.inputLanes r (k + 1))}
  {A : Level (B.nextBases n) B.degree (B.inputLanes r k)}

/-- **The keys of the refresh stage data** of a block at a restored position: the pre-refresh
widths of the arcs of the region of its port, and the refresh words of that region. -/
noncomputable def refreshKeys
    (block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A)
    (v : NumberedPosition (B.nextBases n) (B.inputLanes r k)) :
    List (B.HaloQuantity r (k + 1) n) :=
  (arcNums (block.regionArcs (refreshPort block v).1)).map (.width 0 B.degrees.length) ++
    (refreshWords e (B.inputLanes r k) n (refreshPort block v).1).map fun w => .word (Sum.inl w)

variable {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A}
  {input input' : L.Network K} {mid mid' : A.Network K}
  (choice : B.BlockSelection valid block input mid)
  (choice' : B.BlockSelection valid block input' mid')
  {val val' : B.HaloQuantity r (k + 1) n → ℕ}

/-- The refresh inputs of a port are exactly the old widths of its region and the raw
refresh word for each port and direction. -/
theorem forall_refreshKeys
    {v : NumberedPosition (B.nextBases n) (B.inputLanes r k)}
    {P : B.HaloQuantity r (k + 1) n → Prop} :
    (∀ q ∈ refreshKeys valid e block v, P q) ↔
      (∀ a ∈ block.regionArcs (refreshPort block v).1,
        P (.width 0 B.degrees.length (arcNumber _ _ _ a))) ∧
      ∀ p d, P (.word (.inl (refreshWord e (B.inputLanes r k) n (refreshPort block v).1 p d))) := by
  simp only [refreshKeys, refreshWords, arcNums, List.forall_mem_append, List.forall_mem_map,
    Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, forall_const, Prod.forall]

theorem regionWidthsAgree_of_keys
    (hwid : ∀ a, val (.width 0 B.degrees.length a) = widthNum choice.middle a)
    (hwid' : ∀ a, val' (.width 0 B.degrees.length a) = widthNum choice'.middle a)
    (v : NumberedPosition (B.nextBases n) (B.inputLanes r k))
    (hk : ∀ q ∈ refreshKeys valid e block v, val q = val' q) :
    PortRefresh.BundlePlan.RegionWidthsAgree (plan block.middle choice.middle)
      (plan block.middle choice'.middle) (refreshPort block v).1 := by
  refine block.regionWidthsAgree_of_regionArcs fun a ha => ?_
  have hq := ((forall_refreshKeys valid e).mp hk).1 a ha
  rwa [hwid, hwid', widthNum_arcNumber, widthNum_arcNumber] at hq

theorem refreshWords_eq_of_keys
    (hword : ∀ y p d, val (.word (Sum.inl (refreshWord e (B.inputLanes r k) n y p d))) =
      (choice.words B).2 y (p, d))
    (hword' : ∀ y p d, val' (.word (Sum.inl (refreshWord e (B.inputLanes r k) n y p d))) =
      (choice'.words B).2 y (p, d))
    (v : NumberedPosition (B.nextBases n) (B.inputLanes r k))
    (hk : ∀ q ∈ refreshKeys valid e block v, val q = val' q) :
    (choice.words B).2 (refreshPort block v).1 = (choice'.words B).2 (refreshPort block v).1 := by
  funext ⟨p, d⟩
  have hq := ((forall_refreshKeys valid e).mp hk).2 p d
  rwa [hword, hword'] at hq

end Refresh

namespace VertexIteration

/-- **The dependencies of a halo quantity.** A width at stage `(0, s + 1)` depends on its
shrinking step, a width at stage `(1, 0)` on the refresh of the first block, and a width at a
later stage on the remaining blocks. Words and input widths have no dependencies. -/
noncomputable def deps : {k n : ℕ} → {L : Level n T.degree (T.inputLanes r k)} →
    {F : Level (T.outputBases k n) T.degree r} → VertexIteration T r k L F →
    T.HaloQuantity r k n → List (T.HaloQuantity r k n)
  | _, _, _, _, .nil _, _ => []
  | _ + 1, _, _, _, .cons _ _, .word _ => []
  | _ + 1, _, _, _, .cons block _, .width 0 s a =>
    (block.shrinking.depsAt s a).map (shrinkQuantity v)
  | _ + 1, _, _, _, .cons block rest, .width (b + 1) s a =>
    if b = 0 ∧ s = 0 then refreshDeps e block a
    else (deps rest (.width b s a)).map HaloQuantity.lift

end VertexIteration

end BlockTables

/-! ### Values of a selected iteration -/

namespace NativeOwnerSchedule.SelectedBlocks

open BlockTables PlacementTable.NativeBlock

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {r : ℕ}

/-- **The width of the arc numbered `a` at stage `(b, s)`** of a selected iteration, `0` past
the last stage. -/
noncomputable def widthAt : {k n : ℕ} → {A : Level n B.degree (B.inputLanes r k)} →
    {F : Level (B.outputBases k n) B.degree r} → {history : VertexIteration B r k A F} →
    {input : A.Network K} → {output : F.Network K} → {tape : B.IterationTape r k n} →
    SelectedBlocks valid r history input output tape → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _, _, _, .nil N _, b, s, a => if b = 0 ∧ s = 0 then widthNum N a else 0
  | _ + 1, _, _, _, _, _, _, _, .cons _ _ shrinking _, 0, s, a => shrinking.widthAt s a
  | _ + 1, _, _, _, _, _, _, _, .cons _ _ _ later, b + 1, s, a => widthAt later b s a

variable (e : D ≃ Fin (Fintype.card D)) {k n : ℕ} {A : Level n B.degree (B.inputLanes r k)}
  {F : Level (B.outputBases k n) B.degree r} {history : VertexIteration B r k A F}
  {input : A.Network K} {output : F.Network K} {tape : B.IterationTape r k n}

/-- **The value of a halo quantity** in a selected iteration: the word of its tape, or the width
at the stage. -/
noncomputable def value (sel : SelectedBlocks valid r history input output tape) :
    B.HaloQuantity r k n → ℕ
  | .word q => tapeWord valid e tape q
  | .width b s a => sel.widthAt b s a

@[simp] theorem value_word (sel : SelectedBlocks valid r history input output tape)
    (q : B.IterationWord r k n) : sel.value e (.word q) = tapeWord valid e tape q :=
  rfl

@[simp] theorem value_width (sel : SelectedBlocks valid r history input output tape)
    (b s a : ℕ) : sel.value e (.width b s a) = sel.widthAt b s a :=
  rfl

/-- At stage `(0, 0)`, the widths are those of the input. -/
theorem widthAt_zero_zero (sel : SelectedBlocks valid r history input output tape) (a : ℕ) :
    sel.widthAt 0 0 a = widthNum input a := by
  cases sel with
  | nil N tape => exact ite_eq_left ⟨rfl, rfl⟩
  | cons choice words shrinking later => exact shrinking.widthAt_zero a

section Cons

variable {L : Level n B.degree (B.inputLanes r (k + 1))}
  {A : Level (B.nextBases n) B.degree (B.inputLanes r k)}
  {F : Level (B.outputBases k (B.nextBases n)) B.degree r}
  {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A}
  {rest : VertexIteration B r k A F}
  {input : L.Network K} {mid : A.Network K} {output : F.Network K}
  {tape : B.IterationTape r (k + 1) n}
  (choice : B.BlockSelection valid block input mid)
  (words : choice.words B = tape.1)
  (shrinking : SelectedShrinks B.grid B.port (B.inputLanes r k)
    block.shrinking input choice.middle choice.tape)
  (later : SelectedBlocks valid r rest mid output tape.2)

/-- A lifted quantity of the remaining blocks has its value there. -/
theorem value_lift (p : B.HaloQuantity r k (B.nextBases n)) :
    (SelectedBlocks.cons (tape := tape) choice words shrinking later).value e p.lift =
      later.value e p := by
  rcases p with q | ⟨b, s, a⟩ <;> rfl

/-- A quantity of the shrinking summand of the first block has its value there. -/
theorem value_shrinkQuantity
    (p : ShrinkVertexHistory.StageQuantity B.port (B.inputLanes r k) B.degrees n) :
    (SelectedBlocks.cons (tape := tape) choice words shrinking later).value e
      (shrinkQuantity valid p) = shrinking.stageValue p := by
  rcases p with p | ⟨i, c⟩
  · rfl
  · change visitOrder valid e _ n tape.1 (shrinkWord valid _ n i c) = choice.tape i c
    rw [visitOrder_shrinkWord, ← words]
    rfl

end Cons

section Refresh

variable {r k n : ℕ} {L : Level n B.degree (B.inputLanes r (k + 1))}
  {A : Level (B.nextBases n) B.degree (B.inputLanes r k)}
  {F : Level (B.outputBases k (B.nextBases n)) B.degree r}
  {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A}
  {rest : VertexIteration B r k A F}
  {input : L.Network K} {mid : A.Network K} {output : F.Network K}
  {tape : B.IterationTape r (k + 1) n}
  {choice : B.BlockSelection valid block input mid}
  {words : choice.words B = tape.1}
  {shrinking : SelectedShrinks B.grid B.port (B.inputLanes r k)
    block.shrinking input choice.middle choice.tape}
  {later : SelectedBlocks valid r rest mid output tape.2}

theorem value_mid_width (a : ℕ) :
    (SelectedBlocks.cons (tape := tape) choice words shrinking later).value e
      (.width 0 B.degrees.length a) = widthNum choice.middle a :=
  shrinking.widthAt_length a

theorem value_refreshWord (y : Fin (beforeRefresh B.degrees n) × BitString (B.inputLanes r k))
    (p : Fin (2 ^ B.port)) (d : D) :
    (SelectedBlocks.cons (tape := tape) choice words shrinking later).value e
      (.word (Sum.inl (refreshWord e (B.inputLanes r k) n y p d))) =
      (choice.words B).2 y (p, d) := by
  change visitOrder valid e _ n tape.1 (refreshWord e _ n y p d) = _
  rw [visitOrder_refreshWord, ← words]

end Refresh

/-- **A width is determined by its dependencies**, given the input widths. Two selections of one
placement history, both following the fixed grid, agreeing on the dependencies of the width at
stage `(b, s)` (and on the input width, at stage `(0, 0)`), agree on that width. -/
theorem widthAt_congr {N N' : A.Network K} {M M' : F.Network K}
    {tape' : B.IterationTape r k n} (sel : SelectedBlocks valid r history N M tape)
    (sel' : SelectedBlocks valid r history N' M' tape') (hg : sel.AllFollowGrid)
    (hg' : sel'.AllFollowGrid) (b s a : ℕ)
    (hin : b = 0 → s = 0 → widthNum N a = widthNum N' a)
    (hd : ∀ p ∈ history.deps valid e (.width b s a), sel.value e p = sel'.value e p) :
    sel.widthAt b s a = sel'.widthAt b s a := by
  classical
  induction sel generalizing b s with
  | nil N tape =>
    cases sel'
    change (if b = 0 ∧ s = 0 then _ else 0) = if b = 0 ∧ s = 0 then _ else 0
    split_ifs with h
    · exact hin h.1 h.2
    · rfl
  | @cons k n L A F block rest input mid output tape choice words shrinking later ih =>
    cases sel' with
    | cons choice' words' shrinking' later' =>
    rcases b with _ | b
    · rcases s with _ | s
      · exact (widthAt_zero_zero _ a).trans ((hin rfl rfl).trans (widthAt_zero_zero _ a).symm)
      · change shrinking.widthAt (s + 1) a = shrinking'.widthAt (s + 1) a
        refine shrinking.widthAt_succ_congr shrinking' s a fun p hp => ?_
        have hq := hd (shrinkQuantity valid p) (List.mem_map_of_mem hp)
        rwa [value_shrinkQuantity e choice words shrinking later,
          value_shrinkQuantity e choice' words' shrinking' later'] at hq
    · by_cases hbs : b = 0 ∧ s = 0
      · obtain ⟨rfl, rfl⟩ := hbs
        have hmem (p) (hp : p ∈ refreshDeps e block a) := hd p (by
          simpa [VertexIteration.deps] using hp)
        refine (widthAt_zero_zero later a).trans
          (Eq.trans ?_ (widthAt_zero_zero later' a).symm)
        unfold widthNum
        cases hb : decodeArc _ _ _ a with
        | none => rfl
        | some b =>
          simp only [Option.map_some, Option.getD_some]
          simp only [refreshDeps, hb] at hmem
          have hreg := regionWidthsAgree_of_keys valid e choice choice'
            (value_mid_width e) (value_mid_width e) (site b) hmem
          have hwords := refreshWords_eq_of_keys valid e choice choice'
            (value_refreshWord e) (value_refreshWord e) (site b) hmem
          exact Level.width_eq_of_heq block.restored choice.output choice'.output
            (RefreshNumbering.termNetwork_width_eq block.middle _ _ _ choice.term choice'.term b
              hreg (choice.refresh_of_words choice' hg.1 hg'.1 _ hreg hwords).1)
      · change later.widthAt b s a = later'.widthAt b s a
        refine ih later' hg.2 hg'.2 b s (fun hb hs => absurd ⟨hb, hs⟩ hbs) fun p hp => ?_
        have hq := hd p.lift (by
          simp only [VertexIteration.deps, ite_eq_right hbs]
          exact List.mem_map_of_mem hp)
        rwa [value_lift e choice words shrinking later,
          value_lift e choice' words' shrinking' later'] at hq

/-- **A width is determined by its dependencies.** Two selections of one placement history on
one input network, both following the fixed grid, agreeing on the dependencies of a width agree
on that width. -/
theorem value_congr {M M' : F.Network K} {tape' : B.IterationTape r k n}
    (sel : SelectedBlocks valid r history input M tape)
    (sel' : SelectedBlocks valid r history input M' tape') (hg : sel.AllFollowGrid)
    (hg' : sel'.AllFollowGrid) (b s a : ℕ)
    (hd : ∀ p ∈ history.deps valid e (.width b s a), sel.value e p = sel'.value e p) :
    sel.value e (.width b s a) = sel'.value e (.width b s a) :=
  sel.widthAt_congr e sel' hg hg' b s a (fun _ _ => rfl) hd

end NativeOwnerSchedule.SelectedBlocks

/-! ### The listed quantities of a halo -/

namespace ShrinkVertexHistory

variable {port suffix : ℕ}

/-- The listed widths at the first level are the arcs of the width halo. -/
theorem mem_arcNums_need_of_mem_widthList : ∀ {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C)
    {W : Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix))}
    {X : Set (Fin (beforeRefresh js n) × BitString (port + suffix))} {a : ℕ},
    (0, a) ∈ hist.widthList W X → a ∈ arcNums (hist.need W X)
  | _, _, _, _, .nil _, _, _, _, h => by simpa [widthList, need] using! h
  | _ :: _, _, _, _, .cons _ _, _, _, _, h => by simpa [widthList] using h

/-- The arcs of `W` are listed at the last level. -/
theorem length_mem_widthList : ∀ {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C)
    {W : Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix))}
    {X : Set (Fin (beforeRefresh js n) × BitString (port + suffix))} {a : ℕ},
    a ∈ arcNums W → (js.length, a) ∈ hist.widthList W X
  | _, _, _, _, .nil _, _, _, _, h => List.mem_map_of_mem h
  | _ :: _, _, _, _, .cons _ rest, _, _, _, h =>
    List.mem_append_right _ (List.mem_map.mpr ⟨_, length_mem_widthList rest h, rfl⟩)

/-- **The dependencies of a listed width are listed.** A width dependency is listed at an
earlier level, and a row dependency lies in the row halo. -/
theorem depsAt_listed : ∀ {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C)
    {W : Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix))}
    {X : Set (Fin (beforeRefresh js n) × BitString (port + suffix))} {s a : ℕ},
    (s, a) ∈ hist.widthList W X → ∀ q ∈ hist.depsAt s a,
      (∀ p, q = .inl p → p ∈ hist.widthList W X ∧ p.1 < s) ∧
        ∀ p, q = .inr p → p.1 ∈ hist.rows W X
  | _, _, _, _, .nil _, _, _, _, _, _, _, hq => by simp [depsAt] at hq
  | _ :: _, _, _, _, .cons step rest, W, X, s, a, h, q, hq => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨a', _, he⟩ := List.mem_map.mp h
      cases he
      simp [depsAt] at hq
    obtain ⟨⟨s₀, a₀⟩, hp, he⟩ := List.mem_map.mp h
    cases he
    rcases s₀ with _ | s₀
    · obtain ⟨b, hb, hd⟩ :=
        decodeArc_of_mem_arcNums (rest.mem_arcNums_need_of_mem_widthList hp)
      revert q
      simp only [depsAt, stepDeps, hd, forall_stepInputs]
      constructor
      · rintro a' ⟨s', m, i, hs, hdem⟩
        refine ⟨fun p hp => ?_, fun _ hp => nomatch hp⟩
        cases hp
        refine ⟨List.mem_append_left _ (List.mem_map_of_mem ?_), Nat.zero_lt_one⟩
        exact arcNumber_mem_arcNums (Or.inr ⟨m, Or.inr ⟨b, hb, s', i, hs⟩, hdem⟩)
      · rintro i ⟨s', i', hs⟩ c
        refine ⟨fun _ hp => (nomatch hp), fun p hp => ?_⟩
        cases hp
        exact Or.inl ⟨_, ⟨step.motifAt i, Or.inr ⟨b, hb, s', i', hs⟩, by simp⟩, rfl⟩
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      obtain ⟨h₁, h₂⟩ := depsAt_listed rest hp q' hq'
      rcases q' with ⟨s', a'⟩ | ⟨i, c⟩
      · obtain ⟨hl, hlt⟩ := h₁ _ rfl
        refine ⟨fun p hp => ?_, fun _ hp => nomatch hp⟩
        cases hp
        exact ⟨List.mem_append_right _ (List.mem_map_of_mem hl), Nat.succ_lt_succ hlt⟩
      · refine ⟨fun _ hp => (nomatch hp), fun p hp => ?_⟩
        cases hp
        exact Or.inr ⟨i, h₂ _ rfl, rfl⟩

end ShrinkVertexHistory

namespace BlockTables

open PlacementTable.NativeBlock

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D}
  (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {r : ℕ}

namespace VertexIteration

open Classical in
/-- **The halo words of a placement history**, as a list. -/
noncomputable def wordList : {k n : ℕ} → {L : Level n T.degree (T.inputLanes r k)} →
    {F : Level (T.outputBases k n) T.degree r} → VertexIteration T r k L F →
    Set (Arc (T.outputBases k n) T.degree r) → Set (Fin (T.outputBases k n) × BitString r) →
    List (T.IterationWord r k n)
  | _, _, _, _, .nil _, _, _ => []
  | _ + 1, _, _, _, .cons block rest, W, X =>
    ((Finset.univ.filter (· ∈ blockWords v e block (rest.need W X)
        {y | rest.place y ∈ X})).toList.map Sum.inl : List (Fin _ ⊕ _)) ++
      (wordList rest W X).map Sum.inr

/-- **The widths of the width halo** of a placement history, as halo quantities: the arcs of the
width halo at every stage of every block. -/
noncomputable def widthList : {k n : ℕ} → {L : Level n T.degree (T.inputLanes r k)} →
    {F : Level (T.outputBases k n) T.degree r} → VertexIteration T r k L F →
    Set (Arc (T.outputBases k n) T.degree r) → Set (Fin (T.outputBases k n) × BitString r) →
    List (T.HaloQuantity r k n)
  | _, _, _, _, .nil _, W, _ => (arcNums W).map (.width 0 0)
  | _ + 1, _, _, _, .cons block rest, W, X =>
    (block.shrinking.widthList (block.midArcs (rest.need W X) {y | rest.place y ∈ X})
        (block.midPositions {y | rest.place y ∈ X})).map (fun p => .width 0 p.1 p.2) ++
      (widthList rest W X).map HaloQuantity.lift

/-- **The quantities of a halo**: its words and the widths of its width halo, sorted by stage. -/
noncomputable def quantities {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F)
    (W : Set (Arc (T.outputBases k n) T.degree r))
    (X : Set (Fin (T.outputBases k n) × BitString r)) : List (T.HaloQuantity r k n) :=
  ((history.wordList v e W X).map HaloQuantity.word ++ history.widthList W X).mergeSort
    fun p q => p.rank ≤ q.rank

variable {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
  {F : Level (T.outputBases k n) T.degree r}

/-- The listed words are the halo words. -/
theorem mem_wordList : ∀ {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F)
    (W : Set (Arc (T.outputBases k n) T.degree r))
    (X : Set (Fin (T.outputBases k n) × BitString r)) (q : T.IterationWord r k n),
    q ∈ history.wordList v e W X ↔ q ∈ history.haloWords v e W X
  | _, _, _, _, .nil _, _, _, q => (q : Empty).elim
  | _ + 1, _, _, _, .cons block rest, W, X, q => by
    refine List.mem_append.trans (or_congr (List.mem_map.trans ?_) (List.mem_map.trans ?_))
    · exact exists_congr fun _ => and_congr (by simp) Iff.rfl
    · exact exists_congr fun _ => and_congr (mem_wordList rest W X _) Iff.rfl

theorem mem_quantities (history : VertexIteration T r k L F)
    (W : Set (Arc (T.outputBases k n) T.degree r))
    (X : Set (Fin (T.outputBases k n) × BitString r)) (p : T.HaloQuantity r k n) :
    p ∈ history.quantities v e W X ↔
      p ∈ (history.wordList v e W X).map .word ∨ p ∈ history.widthList W X := by
  simp [quantities]

/-- The quantities of a halo are sorted by stage. -/
theorem pairwise_quantities (history : VertexIteration T r k L F)
    (W : Set (Arc (T.outputBases k n) T.degree r))
    (X : Set (Fin (T.outputBases k n) × BitString r)) :
    (history.quantities v e W X).Pairwise fun p q => p.rank ≤ q.rank :=
  (List.pairwise_mergeSort (fun _ _ _ h₁ h₂ => by simp at h₁ h₂ ⊢; omega)
    (fun _ _ => by simp; omega) _).imp fun h => by simpa using h

omit [Field K] [DecidableEq D] in
/-- The listed widths are widths: their stage is positive. -/
theorem rank_pos_of_mem_widthList : ∀ {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F)
    {W : Set (Arc (T.outputBases k n) T.degree r)}
    {X : Set (Fin (T.outputBases k n) × BitString r)} {q : T.HaloQuantity r k n},
    q ∈ history.widthList W X → 0 < q.rank
  | _, _, _, _, .nil _, _, _, _, h => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
    simp [HaloQuantity.rank]
  | _ + 1, _, _, _, .cons block rest, W, X, _, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
      simp [HaloQuantity.rank]
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      have hpos := rank_pos_of_mem_widthList rest hq
      rw [HaloQuantity.rank_lift hpos.ne']
      exact hpos.trans_le (Nat.le_add_right _ _)

omit [Field K] [DecidableEq D] in
/-- A listed width at stage `(0, 0)` is an arc of the width halo. -/
theorem mem_arcNums_need_of_mem_widthList (history : VertexIteration T r k L F)
    {W : Set (Arc (T.outputBases k n) T.degree r)}
    {X : Set (Fin (T.outputBases k n) × BitString r)} {a : ℕ}
    (h : .width 0 0 a ∈ history.widthList W X) : a ∈ arcNums (history.need W X) := by
  cases history with
  | nil => simpa [widthList, need] using! h
  | cons block rest =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨s, a'⟩, hp, he⟩ := List.mem_map.mp h
      cases he
      exact block.shrinking.mem_arcNums_need_of_mem_widthList hp
    · obtain ⟨q, _, he⟩ := List.mem_map.mp h
      rcases q with q | ⟨b, s, a'⟩ <;> cases he

/-- **The dependencies of a listed width are listed, at an earlier stage.** -/
theorem deps_listed : ∀ {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F)
    {W : Set (Arc (T.outputBases k n) T.degree r)}
    {X : Set (Fin (T.outputBases k n) × BitString r)} {b s a : ℕ},
    .width b s a ∈ history.widthList W X → ∀ p ∈ history.deps v e (.width b s a),
      (p ∈ (history.wordList v e W X).map .word ∨ p ∈ history.widthList W X) ∧
        p.rank < (HaloQuantity.width b s a : T.HaloQuantity r k n).rank
  | _, _, _, _, .nil _, _, _, _, _, _, _, _, hp => by simp [deps] at hp
  | k + 1, n, _, _, .cons block rest, W, X, b, s, a, h, p, hp => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨s', a'⟩, hl, he⟩ := List.mem_map.mp h
      simp only [HaloQuantity.width.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      simp only [deps] at hp
      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
      obtain ⟨h₁, h₂⟩ := block.shrinking.depsAt_listed hl p' hp'
      rcases p' with ⟨s₀, a₀⟩ | ⟨i, c⟩
      · obtain ⟨hl₀, hlt⟩ := h₁ _ rfl
        refine ⟨Or.inr (List.mem_append_left _ (List.mem_map_of_mem hl₀)), ?_⟩
        simpa [shrinkQuantity, HaloQuantity.rank] using hlt
      · refine ⟨Or.inl (List.mem_map_of_mem ((mem_wordList v e _ _ _ _).mpr ?_)),
          by simp [shrinkQuantity, HaloQuantity.rank]⟩
        exact Or.inl ⟨_, Or.inl ⟨(i, c), ⟨h₂ _ rfl, Set.mem_univ _⟩, rfl⟩, rfl⟩
    · obtain ⟨q, hq, he⟩ := List.mem_map.mp h
      rcases q with q | ⟨b', s', a'⟩
      · cases he
      simp only [HaloQuantity.lift, HaloQuantity.width.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      by_cases hbs : b' = 0 ∧ s' = 0
      · obtain ⟨rfl, rfl⟩ := hbs
        obtain ⟨c, hc, hd⟩ :=
          decodeArc_of_mem_arcNums (rest.mem_arcNums_need_of_mem_widthList hq)
        have hy : (refreshPort block (site c)).1 ∈
            block.regions (rest.need W X) {y | rest.place y ∈ X} :=
          Or.inr ⟨c, hc, rfl⟩
        simp only [deps, and_self, ite_true, refreshDeps, hd] at hp
        change p ∈ refreshKeys v e block (site c) at hp
        revert p
        rw [forall_refreshKeys]
        constructor
        · intro a₀ ha₀
          refine ⟨Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨(_, _), ?_, rfl⟩)),
            by simp [HaloQuantity.rank]⟩
          exact block.shrinking.length_mem_widthList
            (arcNumber_mem_arcNums (block.regionArcs_subset_midArcs hy ha₀))
        · intro p d
          refine ⟨Or.inl (List.mem_map_of_mem ((mem_wordList v e _ _ _ _).mpr ?_)),
            by simp [HaloQuantity.rank]⟩
          exact Or.inl ⟨_, Or.inr ⟨(_, p, d), ⟨hy, Set.mem_univ _⟩, rfl⟩, rfl⟩
      · simp only [deps, ite_eq_right hbs] at hp
        obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
        obtain ⟨hm, hlt⟩ := deps_listed rest hq p' hp'
        constructor
        · rcases hm with hm | hm
          · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
            exact Or.inl (List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem hw)))
          · exact Or.inr (List.mem_append_right _ (List.mem_map_of_mem hm))
        · change p'.lift.rank < (HaloQuantity.width b' s' a' : T.HaloQuantity r k _).lift.rank
          rw [HaloQuantity.rank_lift (rest.rank_pos_of_mem_widthList hq).ne']
          rcases p' with w | ⟨b₀, s₀, a₀⟩
          · exact hlt.trans_le (Nat.le_add_right _ _)
          · rw [HaloQuantity.rank_lift (by simp [HaloQuantity.rank])]
            exact Nat.add_lt_add_right hlt _

/-- **The dependencies of a listed width are listed before it**: they are quantities of the
halo, at an earlier stage. -/
theorem deps_mem_quantities (history : VertexIteration T r k L F)
    (W : Set (Arc (T.outputBases k n) T.degree r))
    (X : Set (Fin (T.outputBases k n) × BitString r)) {b s a : ℕ}
    (h : .width b s a ∈ history.quantities v e W X) (p : T.HaloQuantity r k n)
    (hp : p ∈ history.deps v e (.width b s a)) :
    p ∈ history.quantities v e W X ∧
      p.rank < (HaloQuantity.width b s a : T.HaloQuantity r k n).rank := by
  rcases (history.mem_quantities v e W X _).mp h with h | h
  · obtain ⟨w, _, he⟩ := List.mem_map.mp h
    cases he
  · obtain ⟨hm, hlt⟩ := history.deps_listed v e h p hp
    exact ⟨(history.mem_quantities v e W X p).mpr hm, hlt⟩

end VertexIteration

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
