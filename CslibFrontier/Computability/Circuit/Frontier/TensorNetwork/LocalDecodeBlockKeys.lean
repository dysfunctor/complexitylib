/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeLeaves
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeWords
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeDeps
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshCongr
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedGlobalMonomial
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshTemplateLocality

/-!
# The keys of the leaves of a selected block

A selected iteration at a terminal position reads two kinds of numbers that depend on the guess:
the words of the charged iteration tape, and the widths of numbered arcs at the stages of its
blocks. A *halo quantity* (`BlockTables.HaloQuantity`) is one of these numbers.

The bundle of a block selection at a restored position (`BlockTables.BlockSelection.bundle`) is
the refresh stage, followed by the bundle of the selected shrinking history at the unique
pre-refresh position below it. The refresh stage data is fixed by its *refresh keys*
(`BlockTables.refreshKeys`): the pre-refresh widths of the old darts of the region of its port,
and the raw refresh indices of that region. For two selections of one placed block, values that
read them and agree on the refresh keys give equal expander widths of the region, hence equal
output widths at the position (`BlockTables.BlockSelection.levelRecWidth_eq_of_keys`). When both
selections also follow the fixed grid, they give equal templates of the region
(`BundlePlan.PortTerm.template_heq_of_indexed`), hence, when the parameters are numbered through
banks into one injective scalar list, equal refresh stage data
(`RefreshNumbering.refreshStageData_congr`).

The keys of every leaf of the block bundle (`BlockTables.blockKeys`) are the refresh keys for
the refresh stage, and the keys of the shrinking summand (`SelectedShrinks.keysAt`) for the
leaves below it.

## Main definitions

* `BlockTables.HaloQuantity`: a word of the iteration tape, or the width of a numbered arc at a
  stage; `BlockTables.shrinkQuantity` embeds the quantities of the first shrinking summand.
* `BlockTables.refreshKeys`: the keys of the refresh stage data at a restored position.
* `BlockTables.blockKeys`: the keys of the leaves of a block bundle, by path.

## Main results

* `BlockTables.BlockSelection.levelRecWidth_eq_of_keys`: for two selections of one block, values
  that read them and agree on the refresh keys of a restored position give the same output widths
  there.
* `BlockTables.BlockSelection.bundle_match`: two selections of one block have matching bundles.
* `BlockTables.BlockSelection.bundle_leafAgree`: two selections of one block, both following the
  fixed grid, have the same leaves wherever values that read their shrinking quantities and
  refresh words agree on the block keys, in banks into an injective scalar list.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe PortRefresh RotationMap

/-- Two networks on one level with equal widths on the old darts of a region agree on the widths
of the region. -/
private theorem RefreshNumbering.regionWidthsAgree_of_incidentArcs {K : Type} {n p r : ℕ}
    {L : Level n (2 ^ p) (p + r)} {N N' : L.Network K} {y : Fin n × BitString r}
    (hw : ∀ a ∈ incidentArcs L {y}, N.width a = N'.width a) :
    BundlePlan.RegionWidthsAgree (plan L N) (plan L N') y := by
  intro k j
  constructor
  · refine hw ((input L).edges.symm ((y, k), j)) (Or.inl ?_)
    rw [Equiv.apply_symm_apply, Set.mem_singleton_iff]
  · refine hw ((input L).edges.symm ((base L).symm (y, k), j)) (Or.inr ?_)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Set.mem_singleton_iff]

namespace BlockTables

/-! ### Halo quantities -/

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
@[expose] def HaloQuantity.lift {r k n : ℕ} :
    T.HaloQuantity r k (T.nextBases n) → T.HaloQuantity r (k + 1) n
  | .word q => .word (.inr q)
  | .width b s a => .width (b + 1) s a

open PlacementTable.NativeBlock in
/-- A quantity of the shrinking summand of the first block, as a halo quantity: a width at stage
`(0, s)`, or a column of a shrinking row, as a word of the first block. -/
@[expose] def shrinkQuantity (T : BlockTables K D) {r k n : ℕ} :
    ShrinkVertexHistory.StageQuantity T.port (T.inputLanes r k) T.degrees n →
      T.HaloQuantity r (k + 1) n
  | .inl p => .width 0 p.1 p.2
  | .inr p => .word (.inl (shrinkWord T (T.inputLanes r k) n p.1 p.2))

end Quantity

/-! ### Refresh keys -/

section Refresh

open PlacementTable.NativeBlock RefreshNumbering ShrinkVertexStep

variable {K D : Type} [Fintype D] {B : BlockTables K D} (e : D ≃ Fin (Fintype.card D))
  {r k n : ℕ} {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r (k + 1))}
  {A : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) (B.inputLanes r k)}
  {hn : 2 ≤ 2 ^ B.port} {nl : ∀ j i, B.graph.neighbor j i ≠ j}
  (block : BlockVertexHistory B.graph hn nl B.slots B.degrees L A)
  (v : NumberedPosition (B.nextBases n) (B.inputLanes r k))

/-- The pre-refresh region of the port of the restored position `v`. -/
local notation "region" =>
  Prod.fst (Equiv.symm (Numbering.nodes (output (BlockVertexHistory.middle block) B.graph hn nl
    B.slots)) v)

/-- **The keys of the refresh stage data** of a block at a restored position: the pre-refresh
widths of the old darts of the region of its port, and the raw refresh indices of that region,
one word for each port and direction. -/
noncomputable def refreshKeys : List (B.HaloQuantity r (k + 1) n) :=
  (arcNums (incidentArcs block.middle {region})).map (.width 0 B.degrees.length) ++
    (Finset.univ : Finset (Fin (2 ^ B.port) × D)).toList.map fun q =>
      .word (.inl (refreshWord B e (B.inputLanes r k) n (region) q.1 q.2))

variable {block v} in
/-- A property holds on the refresh keys exactly when it holds on the pre-refresh width of each
old dart of the region and on the refresh word of the region at each port and direction. -/
theorem forall_refreshKeys {P : B.HaloQuantity r (k + 1) n → Prop} :
    (∀ q ∈ refreshKeys e block v, P q) ↔
      (∀ a ∈ incidentArcs block.middle {region},
        P (.width 0 B.degrees.length (arcNumber _ _ _ a))) ∧
      ∀ p d, P (.word (.inl (refreshWord B e (B.inputLanes r k) n (region) p d))) := by
  simp only [refreshKeys, arcNums, List.forall_mem_append, List.forall_mem_map,
    Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, forall_const, Prod.forall]

end Refresh

/-! ### Block keys -/

section Keys

open NativeOwnerSchedule RefreshNumbering

variable {K D : Type} [CommSemiring K] [Fintype D] {B : BlockTables K D}
  (e : D ≃ Fin (Fintype.card D)) {r k n m : ℕ}
  {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r (k + 1))}
  {A : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) (B.inputLanes r k)}
  {hn : 2 ≤ 2 ^ B.port} {nl : ∀ j i, B.graph.neighbor j i ≠ j}
  {block : BlockVertexHistory B.graph hn nl B.slots B.degrees L A}

/-- **The keys of the leaves of a block bundle**, by path: the refresh keys at the refresh stage,
and the keys of the shrinking summand at the unique pre-refresh position below, read in banks
into `scalar`. -/
@[expose] noncomputable def blockKeys (orders : StageOrders) (scalar : Fin m → K)
    {input : L.Network K} {middle : block.middle.Network K}
    {tape : PayloadTape (guessRows B.port (B.inputLanes r k) B.degrees n)}
    (shrinking : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input middle
      tape)
    (old : RecordFamily (NumberedPosition n (B.inputLanes r (k + 1)))) (ord : AddrOrder old)
    (v : NumberedPosition (B.nextBases n) (B.inputLanes r k)) :
    List ℕ → List (B.HaloQuantity r (k + 1) n)
  | [] => []
  | 0 :: _ => refreshKeys e block v
  | (_ + 1) :: q => (shrinking.keysAt orders scalar old ord
      ((vertices (beforeRefresh B.degrees n) B.port (B.inputLanes r k)).symm v) q).map
      (shrinkQuantity B)

omit [CommSemiring K] in
private theorem shrinkQuantity_injective :
    Function.Injective (shrinkQuantity B (r := r) (k := k) (n := n)) := by
  rintro (⟨s, a⟩ | ⟨i, c⟩) (⟨s', a'⟩ | ⟨i', c'⟩) h <;> simp only [shrinkQuantity] at h
  · cases h; rfl
  · cases h
  · cases h
  · have h1 := Fin.castAdd_injective _ _ (Sum.inl_injective (HaloQuantity.word.inj h))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective h1)
    rfl

/-- Two shrinking summands give the same block keys exactly when they have the same keys at the
pre-refresh position. -/
theorem blockKeys_eq_iff (orders : StageOrders) (scalar : Fin m → K)
    {input input' : L.Network K} {middle middle' : block.middle.Network K}
    {tape tape' : PayloadTape (guessRows B.port (B.inputLanes r k) B.degrees n)}
    (shrinking : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input middle
      tape)
    (shrinking' : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input' middle'
      tape')
    (old : RecordFamily (NumberedPosition n (B.inputLanes r (k + 1)))) (ord : AddrOrder old)
    (v : NumberedPosition (B.nextBases n) (B.inputLanes r k)) :
    blockKeys e orders scalar shrinking old ord v =
        blockKeys e orders scalar shrinking' old ord v ↔
      shrinking.keysAt orders scalar old ord
          ((vertices (beforeRefresh B.degrees n) B.port (B.inputLanes r k)).symm v) =
        shrinking'.keysAt orders scalar old ord
          ((vertices (beforeRefresh B.degrees n) B.port (B.inputLanes r k)).symm v) := by
  refine ⟨fun h => funext fun q => ?_, fun h => funext fun
    | [] => rfl
    | 0 :: _ => rfl
    | (_ + 1) :: _ => by simp only [blockKeys, h]⟩
  exact (List.map_injective_iff.mpr shrinkQuantity_injective) (congrFun h (1 :: q))

end Keys

/-! ### Two selections of one block -/

section Match

open NativeOwnerSchedule RefreshNumbering

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {n suffix m : ℕ} {scalar : Fin m → K}
  {A : Level n (2 ^ B.degrees.headD B.port) (laneBits B.port suffix B.degrees)}
  {F : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) suffix}
  {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees A F}
  {input input' : A.Network K} {output output' : F.Network K}

/-- **Two selections of one block have matching bundles** at every restored position, in any
banks. -/
theorem BlockSelection.bundle_match (orders : StageOrders)
    (choice : B.BlockSelection valid block input output)
    (choice' : B.BlockSelection valid block input' output')
    (shrinking : SelectedShrinks B.grid B.port suffix block.shrinking input choice.middle
      choice.tape)
    (shrinking' : SelectedShrinks B.grid B.port suffix block.shrinking input' choice'.middle
      choice'.tape)
    (old : RecordFamily (NumberedPosition n (laneBits B.port suffix B.degrees)))
    (ord : AddrOrder old) (v : NumberedPosition (B.nextBases n) suffix)
    (bank : (choice.prepared shrinking old).ScalarBank v scalar)
    (bank' : (choice'.prepared shrinking' old).ScalarBank v scalar) :
    Bundle.Match (choice.bundle orders shrinking old ord v bank)
      (choice'.bundle orders shrinking' old ord v bank') := by
  rcases block with ⟨middle, shrink, rfl⟩
  unfold BlockSelection.bundle
  exact Bundle.Match.ofHEq_left _ _ _ _ fun _ => Bundle.Match.ofHEq_right _ _ _ _ fun _ =>
    Bundle.Match.append _ _ (Bundle.Match.rekey _ _ _ (leafBundle_match _ _ _ _ _ _ _ _ _ _ _))
      fun w => SelectedShrinks.bundle_match orders shrinking shrinking' old ord w.val _ _

end Match

section Pair

open NativeOwnerSchedule RefreshNumbering PlacementTable.NativeBlock ShrinkVertexStep

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {n m : ℕ} {scalar : Fin m → K}
  (e : D ≃ Fin (Fintype.card D)) {r k : ℕ}
  {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r (k + 1))}
  {A : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) (B.inputLanes r k)}
  {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A}
  {input input' : L.Network K} {mid mid' : A.Network K}
  (choice : B.BlockSelection valid block input mid)
  (choice' : B.BlockSelection valid block input' mid')
  {val val' : B.HaloQuantity r (k + 1) n → ℕ}
  (v : NumberedPosition (B.nextBases n) (B.inputLanes r k))

/-- The restored position `v`, numbered before the refresh. -/
local notation "here" =>
  Equiv.symm (Numbering.nodes (output (BlockVertexHistory.middle block) B.graph valid.portOrder
    valid.loopless B.slots)) v

/-- Values that agree on the refresh keys of a restored position read the same pre-refresh
widths on the region of its port, hence the same expander widths there. -/
private theorem widths_of_keys
    (hwid : ∀ a ∈ incidentArcs block.middle {(here).1},
      val (.width 0 B.degrees.length (arcNumber _ _ _ a)) = choice.middle.width a)
    (hwid' : ∀ a ∈ incidentArcs block.middle {(here).1},
      val' (.width 0 B.degrees.length (arcNumber _ _ _ a)) = choice'.middle.width a)
    (hword : ∀ p d, val (.word (.inl (refreshWord B e (B.inputLanes r k) n (here).1 p d))) =
      (choice.words B).2 (here).1 (p, d))
    (hword' : ∀ p d, val' (.word (.inl (refreshWord B e (B.inputLanes r k) n (here).1 p d))) =
      (choice'.words B).2 (here).1 (p, d))
    (hk : ∀ q ∈ refreshKeys e block v, val q = val' q) :
    BundlePlan.RegionWidthsAgree (plan block.middle choice.middle)
        (plan block.middle choice'.middle) (here).1 ∧
      choice.term.width (here).1 = choice'.term.width (here).1 := by
  obtain ⟨widths, words⟩ := (forall_refreshKeys e).mp hk
  have hw : BundlePlan.RegionWidthsAgree (plan block.middle choice.middle)
      (plan block.middle choice'.middle) (here).1 :=
    regionWidthsAgree_of_incidentArcs fun a ha => by
      rw [← hwid a ha, ← hwid' a ha]; exact widths a ha
  refine ⟨hw, funext fun q => ?_⟩
  have hidx : ((choice.indexed.indices (here).1).val q).val =
      ((choice'.indexed.indices (here).1).val q).val :=
    (hword q.1 q.2).symm.trans ((words q.1 q.2).trans (hword' q.1 q.2))
  rw [(choice.term.template _).width_eq q, (choice'.term.template _).width_eq q,
    ← choice.indexed.copies_eq, ← choice'.indexed.copies_eq, ← choice.indexed.header_eq,
    ← choice'.indexed.header_eq, ← choice.indexed.payload_eq, ← choice'.indexed.payload_eq, hidx,
    BundlePlan.blockWidth_eq (P := plan block.middle choice.middle)
      (P' := plan block.middle choice'.middle) rfl rfl hw]

variable (fc : choice.FollowsFixedGrid B) (fc' : choice'.FollowsFixedGrid B)

include fc fc' in
/-- Values that agree on the refresh keys of a restored position read the same pre-refresh
widths on the region of its port, hence the same expander widths and template there. -/
private theorem refresh_of_keys
    (hwid : ∀ a ∈ incidentArcs block.middle {(here).1},
      val (.width 0 B.degrees.length (arcNumber _ _ _ a)) = choice.middle.width a)
    (hwid' : ∀ a ∈ incidentArcs block.middle {(here).1},
      val' (.width 0 B.degrees.length (arcNumber _ _ _ a)) = choice'.middle.width a)
    (hword : ∀ p d, val (.word (.inl (refreshWord B e (B.inputLanes r k) n (here).1 p d))) =
      (choice.words B).2 (here).1 (p, d))
    (hword' : ∀ p d, val' (.word (.inl (refreshWord B e (B.inputLanes r k) n (here).1 p d))) =
      (choice'.words B).2 (here).1 (p, d))
    (hk : ∀ q ∈ refreshKeys e block v, val q = val' q) :
    BundlePlan.RegionWidthsAgree (plan block.middle choice.middle)
        (plan block.middle choice'.middle) (here).1 ∧
      choice.term.width (here).1 = choice'.term.width (here).1 ∧
      HEq (choice.term.template (here).1) (choice'.term.template (here).1) := by
  obtain ⟨hw, hwidth⟩ := widths_of_keys e choice choice' v hwid hwid' hword hword' hk
  obtain ⟨-, words⟩ := (forall_refreshKeys e).mp hk
  obtain ⟨dir, hdir, hf⟩ := fc
  obtain ⟨dir', hdir', hf'⟩ := fc'
  have hblock := BundlePlan.blockWidth_eq (P := plan block.middle choice.middle)
    (P' := plan block.middle choice'.middle) rfl rfl hw
  refine ⟨hw, hwidth, (BundlePlan.PortTerm.template_heq_of_indexed choice.indexed choice'.indexed
    hf hf' _ _ hblock ?_ fun q =>
      (hword q.1 q.2).symm.trans ((words q.1 q.2).trans (hword' q.1 q.2))).2⟩
  funext a
  exact Fin.ext ((hdir _ a).trans ((congrArg (fun w => WireEnergyGrid.direction (w a)
    (Finset.univ.sup w) B.resolution B.power) hblock).trans (hdir' _ a).symm))

/-- **The output widths of a block at a restored position are fixed by its refresh keys.** Take
two selections of one placed block, and values that read their pre-refresh widths on the old
darts of the region of the port of `v` and their refresh words of that region. If the values agree
on the refresh keys at `v`, the two outputs have the same widths of the received words at `v`. No
fixed grid is needed: the widths do not depend on the tables. -/
theorem BlockSelection.levelRecWidth_eq_of_keys
    (hwid : ∀ a ∈ incidentArcs block.middle {(here).1},
      val (.width 0 B.degrees.length (arcNumber _ _ _ a)) = choice.middle.width a)
    (hwid' : ∀ a ∈ incidentArcs block.middle {(here).1},
      val' (.width 0 B.degrees.length (arcNumber _ _ _ a)) = choice'.middle.width a)
    (hword : ∀ p d, val (.word (.inl (refreshWord B e (B.inputLanes r k) n (here).1 p d))) =
      (choice.words B).2 (here).1 (p, d))
    (hword' : ∀ p d, val' (.word (.inl (refreshWord B e (B.inputLanes r k) n (here).1 p d))) =
      (choice'.words B).2 (here).1 (p, d))
    (hk : ∀ q ∈ refreshKeys e block v, val q = val' q) :
    levelRecWidth A v mid.width = levelRecWidth A v mid'.width := by
  obtain ⟨hw, hwidth⟩ := widths_of_keys e choice choice' v hwid hwid' hword hword' hk
  rcases block with ⟨middle, shrink, rfl⟩
  rw [congrArg (·.width) (eq_of_heq choice.output), congrArg (·.width) (eq_of_heq choice'.output)]
  exact levelRecWidth_eq_of_region _ _ _ _ _ _ hw hwidth

include fc fc' in
/-- Values that agree on the refresh keys of a restored position give the same refresh stage
data there, numbered through banks into one scalar list with a left inverse `label`. -/
private theorem refreshData_eq_of_keys
    (hwid : ∀ a ∈ incidentArcs block.middle {(here).1},
      val (.width 0 B.degrees.length (arcNumber _ _ _ a)) = choice.middle.width a)
    (hwid' : ∀ a ∈ incidentArcs block.middle {(here).1},
      val' (.width 0 B.degrees.length (arcNumber _ _ _ a)) = choice'.middle.width a)
    (hword : ∀ p d, val (.word (.inl (refreshWord B e (B.inputLanes r k) n (here).1 p d))) =
      (choice.words B).2 (here).1 (p, d))
    (hword' : ∀ p d, val' (.word (.inl (refreshWord B e (B.inputLanes r k) n (here).1 p d))) =
      (choice'.words B).2 (here).1 (p, d))
    (label : K → ℕ) (hlabel : ∀ i, label (scalar i) = i.val)
    (hk : ∀ q ∈ refreshKeys e block v, val q = val' q)
    (O : RefreshOrders B.graph (2 ^ B.degrees.headD B.port - (1 + Fintype.card D)) v)
    (bank : (preparedTerm (hn := valid.portOrder) (nl := valid.loopless) (slots := B.slots)
      choice.term).ScalarBank v scalar)
    (bank' : (preparedTerm (hn := valid.portOrder) (nl := valid.loopless) (slots := B.slots)
      choice'.term).ScalarBank v scalar) :
    refreshStageData block.middle choice.middle B.graph valid.portOrder valid.loopless B.slots v
        choice.term O.order O.inc O.ties O.dirs (fun x => (bank.number () x).val) =
      refreshStageData block.middle choice'.middle B.graph valid.portOrder valid.loopless B.slots v
        choice'.term O.order O.inc O.ties O.dirs (fun x => (bank'.number () x).val) :=
  have h := refresh_of_keys e choice choice' v fc fc' hwid hwid' hword hword' hk
  refreshStageData_congr _ _ _ _ _ _ O.order O.inc O.ties O.dirs label
    (fun x _ => bank.number_val_of_index label hlabel () x)
    (fun x _ => bank'.number_val_of_index label hlabel () x) h.1 h.2.1 h.2.2

include fc fc' in
/-- **Two selections of one block, both following the fixed grid, have the same leaves** at a
restored position wherever the values agree on the block keys, in banks into an injective scalar
list, when the values read the shrinking quantities of the two selections
and their refresh words of the region of the port of `v`. -/
theorem BlockSelection.bundle_leafAgree
    (hword : ∀ p d, val (.word (.inl (refreshWord B e (B.inputLanes r k) n (here).1 p d))) =
      (choice.words B).2 (here).1 (p, d))
    (hword' : ∀ p d, val' (.word (.inl (refreshWord B e (B.inputLanes r k) n (here).1 p d))) =
      (choice'.words B).2 (here).1 (p, d))
    (orders : StageOrders) (hinj : Function.Injective scalar)
    (shrinking : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input
      choice.middle choice.tape)
    (shrinking' : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input'
      choice'.middle choice'.tape)
    (hsh : ∀ q, val (shrinkQuantity B q) = shrinking.stageValue q)
    (hsh' : ∀ q, val' (shrinkQuantity B q) = shrinking'.stageValue q)
    (old : RecordFamily (NumberedPosition n (B.inputLanes r (k + 1)))) (ord : AddrOrder old)
    (bank : (choice.prepared shrinking old).ScalarBank v scalar)
    (bank' : (choice'.prepared shrinking' old).ScalarBank v scalar) :
    LocalData.LeafAgree (choice.bundle orders shrinking old ord v bank).data
      (choice'.bundle orders shrinking' old ord v bank').data
      (blockKeys e orders scalar shrinking old ord v) val val' := by
  classical
  let label : K → ℕ := fun x => if h : ∃ i, scalar i = x then h.choose.val else 0
  have hlabel (i : Fin m) : label (scalar i) = i.val :=
    have h : ∃ j, scalar j = scalar i := ⟨i, rfl⟩
    (dite_eq_left h).trans (congrArg Fin.val (hinj h.choose_spec))
  have hsl := fun w b b' => SelectedShrinks.bundle_leafAgree orders hinj shrinking shrinking' old
    ord w b b'
  have hre := refreshData_eq_of_keys e choice choice' v fc fc'
    (fun a _ => (hsh (.inl (_, _))).trans ((shrinking.widthAt_length _).trans
      (widthNum_arcNumber _ a)))
    (fun a _ => (hsh' (.inl (_, _))).trans ((shrinking'.widthAt_length _).trans
      (widthNum_arcNumber _ a)))
    hword hword' label hlabel
  rcases block with ⟨middle, shrink, rfl⟩
  unfold BlockSelection.bundle
  exact Bundle.leafAgree_ofHEq_left _ _ _ _ fun _ => Bundle.leafAgree_ofHEq_right _ _ _ _ fun _ =>
    Bundle.leafAgree_append _ _
      (Bundle.Match.rekey _ _ _ (leafBundle_match _ _ _ _ _ _ _ _ _ _ _)).owners
      (LocalData.LeafAgree.rekey (LocalData.LeafAgree.refresh fun hk => hre hk _ _ _))
      fun w => LocalData.LeafAgree.mono
        (keys := fun p => (shrinking.keysAt orders scalar old ord w.val p).map (shrinkQuantity B))
        ((LocalData.LeafAgree.map_iff _).mpr ((hsl w.val _ _).congr_val fun _ _ _ h => by
          rwa [Function.comp_apply, Function.comp_apply, hsh, hsh'] at h))
        fun _ _ hq => by rw [(Equiv.eq_symm_apply _).mpr w.property] at hq; exact hq

end Pair

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
