/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactTreeCompile
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalRecordCounts

/-!
# Structural bounds for the bundles of selected iterations

`Recipe.LocalData.compileWith_bounded` in `CompactTreeCompile` keeps a compiled compact head
bounded once the routes of the compiled tree are bounded (`Recipe.LocalData.RoutesBounded`), and
the registers it emits grow with the number of leaves. This file bounds the leaf count and the node
count of the bundle of a selected iteration (`NativeOwnerSchedule.SelectedBlocks.bundle`) by
quantities that depend only on the degree schedule and the depth, and bounds its routes.

The routes of a bundle number its records and its owners. If every original position has at most
`a` records, with `0 < a`, a shrinking history multiplies this bound by `prefixRecordFactor`, a
block by `BlockTables.blockRecordFactor` and `k` blocks by its `k`-th power
(`BlockTables.VertexIteration.card_terminalRecords_le`). The owner counts are the fiber sizes
`divisor`, which these factors dominate. So if `B.blockRecordFactor ^ k * a` is at most `M_bd` and
at most `L_bd`, the routes are bounded by `M_bd` and `L_bd`. Both proofs go through the bundles of
a selected shrinking history and of a block selection, which the bundle of a selected iteration
appends.

## Main definitions

* `BinaryLane.blockLeafCountBound`, `BinaryLane.blockOpsCountBound`: the leaf and node bounds of
  the bundle of one block selection.
* `BinaryLane.iterLeafCountBound`, `BinaryLane.iterOpsCountBound`: the leaf and node bounds of the
  bundle of a selected iteration of a given depth.

## Main results

* `BinaryLane.NativeOwnerSchedule.SelectedBlocks.bundle_counts_le`: the leaf and node counts of
  the bundle of a selected iteration.
* `BinaryLane.NativeOwnerSchedule.SelectedBlocks.routesBounded_bundle`: the bundle of a selected
  iteration has bounded routes.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe

/-! ### Fibers against record factors -/

-- Each shrinking stage multiplies the records by at least its fiber size.
private theorem divisor_le_prefixRecordFactor (port : ℕ) :
    ∀ js, divisor js ≤ prefixRecordFactor port js
  | [] => le_rfl
  | _ :: js => by
    rw [divisor, prefixRecordFactor, Nat.mul_comm]
    exact Nat.mul_le_mul (divisor_le_prefixRecordFactor port js) (Nat.le_add_left _ _)

/-! ### Appended bundles -/

section Append

variable {V E W F U H K : Type} [Finite V] [Finite W] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W} {src'' dst'' : H → U}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
    {T : WidthNetwork src'' dst'' K} {first : V → W} {last : W → U}
    {A : W → Type} {B : U → Type} {k : ℕ} {scalar : Fin k → K}
    {a : PreparedContraction N M first A} {b : PreparedContraction M T last B}
    {earlierKey : ∀ v (mid : {z // last z = v}), A mid.val → B v}
    {decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)} {v : U}
    {recOf : ((e : H) → BitString (T.width e)) → List Bool}
    {lowerB : {z // last z = v} → ((e : F) → BitString (M.width e)) → List Bool}
    {lowerA : ∀ mid : {z // last z = v}, {u : V // first u = mid.val} →
      ((e : E) → BitString (N.width e)) → List Bool}
    (bank : (a.append b earlierKey decode).ScalarBank v scalar)
    (ub : Bundle b v bank.upper recOf lowerB)
    (lb : ∀ mid, Bundle a mid.val (bank.lower mid) (lowerB mid) (lowerA mid))

-- With `n` owners above, the leaf and node counts of an appended bundle add up.
private theorem bundle_append_counts {n ul uo ll lo cl co : ℕ}
    (hn : Nat.card {z // last z = v} = n)
    (hu : ub.data.leafCount ≤ ul ∧ ub.data.nodeCount ≤ uo)
    (hl : ∀ mid, (lb mid).data.leafCount ≤ ll ∧ (lb mid).data.nodeCount ≤ lo)
    (hcl : n * ll + ul ≤ cl) (hco : n * lo + uo + 1 ≤ co) :
    (Bundle.append bank ub lb).data.leafCount ≤ cl ∧
      (Bundle.append bank ub lb).data.nodeCount ≤ co :=
  have own := ((Nat.card_eq_of_equiv_fin ub.owners).symm.trans hn).le
  ⟨(Bundle.leafCount_append_le bank ub lb own hu.1 fun mid => (hl mid).1).trans hcl,
    (Bundle.nodeCount_append_le bank ub lb own hu.2 fun mid => (hl mid).2).trans hco⟩

-- For uniform fibers, the same cardinality product bounds the route length, the upper
-- arity and every lower arity. The field counts come directly from the address families.
private theorem bundle_append_routes {M_bd L_bd n m : ℕ}
    (hn : Nat.card {z // last z = v} = n)
    (hm : ∀ mid : {z // last z = v}, Nat.card {u // first u = mid.val} = m)
    (hnpos : 0 < n) (hmpos : 0 < m) (htot : n * m ≤ min M_bd L_bd)
    (huF : Nat.card (B v) ≤ min M_bd L_bd)
    (hlF : ∀ mid : {z // last z = v}, Nat.card (A mid.val) ≤ M_bd)
    (hu : ub.data.RoutesBounded M_bd L_bd) (hl : ∀ mid, (lb mid).data.RoutesBounded M_bd L_bd) :
    (Bundle.append bank ub lb).data.RoutesBounded M_bd L_bd := by
  have upper := (Nat.card_eq_of_equiv_fin ub.owners).symm.trans hn
  have lower (mid) := (Nat.card_eq_of_equiv_fin (lb mid).owners).symm.trans (hm mid)
  have size := htot.trans (min_le_left ..)
  refine Bundle.routesBounded_append bank ub lb hu hl
    ((Nat.card_eq_of_equiv_fin ub.order).symm.le.trans (huF.trans (min_le_right ..)))
    (((Nat.card_eq_of_equiv_fin ub.order).symm.le.trans (huF.trans (min_le_left ..))).trans
      (Nat.le_succ _))
    (upper.le.trans ((Nat.le_mul_of_pos_right _ hmpos).trans size))
    (fun mid => ((Nat.card_eq_of_equiv_fin (lb mid).order).symm.le.trans (hlF mid)).trans
      (Nat.le_succ _))
    (fun mid => ((lower mid).le.trans ((Nat.le_mul_of_pos_left _ hnpos).trans size)).trans
      (Nat.le_succ _)) ?_
  exact (Bundle.sum_lowerCounts_le bank ub lb upper.le fun mid => (lower mid).le).trans
    (htot.trans (min_le_right ..))

end Append

/-! ### Leaf and node counts -/

/-- Upper bound on the number of leaves in a `SelectedShrinks.bundle`. -/
private def shrinkLeafCountBound : List ℕ → ℕ
  | [] => 1
  | _ :: js => divisor js + shrinkLeafCountBound js

/-- Upper bound on the number of nodes in a `SelectedShrinks.bundle`. -/
private def shrinkOpsCountBound : List ℕ → ℕ
  | [] => 1
  | _ :: js => 2 * divisor js + shrinkOpsCountBound js + 1

/-- The bundle of a selected shrinking history has at most `shrinkLeafCountBound js` leaves and
`shrinkOpsCountBound js` nodes. -/
private theorem NativeOwnerSchedule.SelectedShrinks.bundle_counts_le {K : Type} [CommSemiring K]
    {S : ShrinkGrid K} {port suffix k : ℕ} {scalar : Fin k → K} (orders : StageOrders) :
    ∀ {js : List ℕ} {n : ℕ}
      {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
      {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
      {hist : ShrinkVertexHistory port suffix js A C} {N : A.Network K} {M : C.Network K}
      {words : PayloadTape (guessRows port suffix js n)}
      (sel : NativeOwnerSchedule.SelectedShrinks S port suffix hist N M words)
      (old : RecordFamily (NumberedPosition n (laneBits port suffix js)))
      (ord : AddrOrder old)
      (v : NumberedPosition (beforeRefresh js n) (port + suffix))
      (bank : (sel.prepared old).ScalarBank v scalar),
      (sel.bundle orders old ord v bank).data.leafCount ≤ shrinkLeafCountBound js ∧
      (sel.bundle orders old ord v bank).data.nodeCount ≤ shrinkOpsCountBound js
  | [], _, _, _, _, _, _, _, .nil .., _, _, _, _ => ⟨le_rfl, le_rfl⟩
  | _ :: _, _, _, _, .cons _ rest, _, _, _, .cons _ _ _ _ _ later, _, _, v, bank =>
    bundle_append_counts bank _ _ (rest.card_fiber v) (ll := 1) (lo := 2)
      (bundle_counts_le (scalar := scalar) orders later _ _ v bank.upper)
      (fun _ => ⟨le_rfl, le_rfl⟩) (by simp [shrinkLeafCountBound])
      (by simp [shrinkOpsCountBound, Nat.mul_comm])

/-- Upper bound on the number of leaves in a `BlockSelection.bundle`: the leaves of the bundle of
its shrinking history, and the refresh leaf. -/
def blockLeafCountBound (js : List ℕ) : ℕ :=
  shrinkLeafCountBound js + 1

/-- Upper bound on the number of nodes in a `BlockSelection.bundle`: the nodes of the bundle of
its shrinking history, and the refresh leaf, its rekey node and the append node. -/
def blockOpsCountBound (js : List ℕ) : ℕ :=
  shrinkOpsCountBound js + 3

-- The restored position has exactly one owner.
private theorem RefreshNumbering.card_vertices_fiber (n p r : ℕ)
    (v : Fin (n * 2 ^ p) × BitString r) :
    Nat.card {z // RefreshNumbering.vertices n p r z = v} = 1 :=
  Nat.card_eq_one_iff_exists.mpr ⟨⟨_, Equiv.apply_symm_apply _ v⟩,
    fun z => Subtype.ext ((Equiv.symm_apply_eq _).mpr z.property.symm).symm⟩

/-- The bundle of a block selection has at most `blockLeafCountBound B.degrees` leaves and
`blockOpsCountBound B.degrees` nodes. -/
private theorem BlockTables.BlockSelection.bundle_counts_le {K D : Type} [CommSemiring K]
    [Fintype D] [DecidableEq D] {B : BlockTables K D} {valid : B.Valid} {n suffix k : ℕ}
    {scalar : Fin k → K}
    {A : Level n (2 ^ B.degrees.headD B.port) (laneBits B.port suffix B.degrees)}
    {F : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) suffix}
    {history : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees A F}
    {input : A.Network K} {output : F.Network K} (orders : StageOrders)
    (choice : B.BlockSelection valid history input output)
    (shrinking : NativeOwnerSchedule.SelectedShrinks B.grid B.port suffix history.shrinking
      input choice.middle choice.tape)
    (old : RecordFamily (NumberedPosition n (laneBits B.port suffix B.degrees)))
    (ord : AddrOrder old) (v : NumberedPosition (B.nextBases n) suffix)
    (bank : (choice.prepared shrinking old).ScalarBank v scalar) :
    (choice.bundle orders shrinking old ord v bank).data.leafCount ≤
        blockLeafCountBound B.degrees ∧
      (choice.bundle orders shrinking old ord v bank).data.nodeCount ≤
        blockOpsCountBound B.degrees := by
  cases history with
  | mk middle shrink restored =>
    cases restored
    dsimp only [BlockSelection.bundle]
    refine (Recipe.Bundle.ofHEq_spec (eq_of_heq choice.output).symm
      (BlockSelection.prepared_heq choice shrinking old) _ _).elim fun bank hd => hd.1 ▸ ?_
    exact bundle_append_counts bank _ _ (RefreshNumbering.card_vertices_fiber _ _ _ v)
      (ul := 1) (uo := 2) ⟨le_rfl, le_rfl⟩
      (fun mid => shrinking.bundle_counts_le orders old ord mid.val (bank.lower mid))
      (by simp [blockLeafCountBound, Nat.add_comm]) (by simp [blockOpsCountBound])

/-- Upper bound on the number of leaves in a depth-`k` `SelectedBlocks.bundle`. -/
@[expose] def iterLeafCountBound (js : List ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => divisor js ^ k * blockLeafCountBound js + iterLeafCountBound js k

/-- Upper bound on the number of nodes in a depth-`k` `SelectedBlocks.bundle`. -/
@[expose] def iterOpsCountBound (js : List ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => divisor js ^ k * blockOpsCountBound js + iterOpsCountBound js k + 1

/-- **Leaf and node counts of the bundle of a selected iteration.** The bundle of a depth-`k`
selection has at most `iterLeafCountBound B.degrees k` leaves and `iterOpsCountBound B.degrees k`
nodes. -/
theorem NativeOwnerSchedule.SelectedBlocks.bundle_counts_le {K D : Type} [CommSemiring K]
    [Fintype D] [DecidableEq D] {B : BlockTables K D} {valid : B.Valid} {r c : ℕ}
    {scalar : Fin c → K} (orders : StageOrders) :
    ∀ {k n : ℕ} {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r k)}
      {F : Level (B.outputBases k n) (2 ^ B.degrees.headD B.port) r}
      {history : BlockTables.VertexIteration B r k L F}
      {input : L.Network K} {output : F.Network K} {tape : B.IterationTape r k n}
      (sel : SelectedBlocks valid r history input output tape)
      (old : RecordFamily (NumberedPosition n (B.inputLanes r k)))
      (ord : AddrOrder old)
      (v : NumberedPosition (B.outputBases k n) r)
      (bank : (sel.prepared old).ScalarBank v scalar),
      (sel.bundle orders old ord v bank).data.leafCount ≤ iterLeafCountBound B.degrees k ∧
      (sel.bundle orders old ord v bank).data.nodeCount ≤ iterOpsCountBound B.degrees k
  | 0, _, _, _, _, _, _, _, .nil .., _, _, _, _ => ⟨le_rfl, le_rfl⟩
  | _ + 1, _, _, _, .cons _ rest, _, _, _, .cons choice _ shrinking later, old, ord, v, bank =>
    bundle_append_counts bank _ _ (rest.card_fiber v)
      (later.bundle_counts_le orders _ _ v bank.upper)
      (fun mid => choice.bundle_counts_le orders shrinking old ord mid.val (bank.lower mid))
      le_rfl le_rfl

/-! ### Bounded routes -/

/-- The bundle of a selected shrinking history has bounded routes, if every position of the first
level has at most `a` records, with `0 < a`, and `prefixRecordFactor port js * a` is at most both
`M_bd` and `L_bd`. -/
private theorem NativeOwnerSchedule.SelectedShrinks.routesBounded_bundle {K : Type}
    [CommSemiring K] {S : ShrinkGrid K} {port suffix k : ℕ} {scalar : Fin k → K}
    (orders : StageOrders) :
    ∀ {js : List ℕ} {n : ℕ}
      {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
      {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
      {hist : ShrinkVertexHistory port suffix js A C} {N : A.Network K} {M : C.Network K}
      {words : PayloadTape (guessRows port suffix js n)}
      (sel : NativeOwnerSchedule.SelectedShrinks S port suffix hist N M words)
      (old : RecordFamily (NumberedPosition n (laneBits port suffix js)))
      (ord : AddrOrder old)
      (v : NumberedPosition (beforeRefresh js n) (port + suffix))
      (bank : (sel.prepared old).ScalarBank v scalar)
      {a M_bd L_bd : ℕ},
      0 < a → (∀ u, old.card u ≤ a) →
      prefixRecordFactor port js * a ≤ min M_bd L_bd →
      (sel.bundle orders old ord v bank).data.RoutesBounded M_bd L_bd
  | [], _, _, _, _, _, _, _, .nil .., _, _, _, _, _, _, _, _, _, _ => trivial
  | j :: js, n, A, C, .cons step rest, N, M, words,
      .cons term horder hlay grid hst later, old, ord, v, bank, a, M_bd, L_bd, ha, hold, hrec => by
    rw [prefixRecordFactor, Nat.mul_assoc] at hrec
    have hstep : stepRecordFactor (2 ^ j) (2 ^ js.headD port) * a ≤ min M_bd L_bd :=
      (Nat.le_mul_of_pos_left _ (prefixRecordFactor_pos _ _)).trans hrec
    have hpos : 0 < stepRecordFactor (2 ^ j) (2 ^ js.headD port) * a :=
      Nat.mul_pos (by unfold stepRecordFactor; positivity) ha
    have hnext_card (u) := (step.card_terminalRecords old u).le.trans
      (step.recordCost_le old.card ha hold u)
    have htot : divisor js * (2 ^ (2 * 2 ^ j + 1) * 2 ^ j) ≤ min M_bd L_bd :=
      (Nat.mul_le_mul (divisor_le_prefixRecordFactor port js)
        ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ ha))).trans hrec
    let earlier := step.addrOrder (orders.shrink step) ord
    have ih := routesBounded_bundle (scalar := scalar) orders later
      (step.terminalRecords old) earlier v bank.upper hpos hnext_card hrec
    have hub_fld := (rest.card_terminalRecords (step.terminalRecords old) v).le.trans
      ((rest.recordCost_le _ hpos hnext_card v).trans hrec)
    let inner := fun mid : {z // rest.place z = v} =>
      step.leafBundle N term mid.val grid (orders.shrink step mid.val) (bank.lower mid).unrekey
    exact bundle_append_routes bank _ _ (rest.card_fiber v) (fun mid => step.card_fiber mid.val)
      (divisor_pos js) (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) htot hub_fld
      (fun mid => (hnext_card mid.val).trans (hstep.trans (min_le_left ..))) ih fun mid =>
      Recipe.Bundle.routesBounded_rekey _ _ _ (inner mid) trivial
        ((Nat.card_eq_of_equiv_fin (earlier.order mid.val)).symm.trans_le
          ((hnext_card mid.val).trans (hstep.trans (min_le_right ..))))
        (((Nat.card_eq_of_equiv_fin (inner mid).order).symm.trans_le
          (Nat.le_of_add_right_le ((step.recordCost_le old.card ha hold mid.val).trans
            (hstep.trans (min_le_left ..))))).trans (Nat.le_succ _))

/-- The bundle of a block selection has bounded routes, if every position before the block has at
most `a` records, with `0 < a`, and `B.blockRecordFactor * a` is at most both `M_bd` and
`L_bd`. -/
private theorem BlockTables.BlockSelection.routesBounded_bundle {K D : Type} [CommSemiring K]
    [Fintype D] [DecidableEq D] {B : BlockTables K D} {valid : B.Valid} {n suffix k : ℕ}
    {scalar : Fin k → K}
    {A : Level n (2 ^ B.degrees.headD B.port) (laneBits B.port suffix B.degrees)}
    {F : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) suffix}
    {history : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees A F}
    {input : A.Network K} {output : F.Network K} (orders : StageOrders)
    (choice : B.BlockSelection valid history input output)
    (shrinking : NativeOwnerSchedule.SelectedShrinks B.grid B.port suffix history.shrinking
      input choice.middle choice.tape)
    (old : RecordFamily (NumberedPosition n (laneBits B.port suffix B.degrees)))
    (ord : AddrOrder old) (v : NumberedPosition (B.nextBases n) suffix)
    (bank : (choice.prepared shrinking old).ScalarBank v scalar)
    {a M_bd L_bd : ℕ} (ha : 0 < a) (hold : ∀ u, old.card u ≤ a)
    (hrec : B.blockRecordFactor * a ≤ min M_bd L_bd) :
    (choice.bundle orders shrinking old ord v bank).data.RoutesBounded M_bd L_bd := by
  cases history with
  | mk middle shrink restored =>
    cases restored
    have hrec_sh : prefixRecordFactor B.port B.degrees * a ≤ min M_bd L_bd :=
      (Nat.mul_le_mul_right a (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans hrec
    dsimp only [BlockSelection.bundle]
    refine (Recipe.Bundle.ofHEq_spec (eq_of_heq choice.output).symm
      (BlockSelection.prepared_heq choice shrinking old) _ _).elim fun bank hd => hd.1 ▸ ?_
    let hist : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees A
        (middle.refresh B.graph valid.portOrder valid.loopless B.slots) := ⟨middle, shrink, rfl⟩
    let order := (hist.addrOrder orders ord).order v
    let inner := RefreshNumbering.leafBundle middle choice.middle B.graph valid.portOrder
      valid.loopless B.slots v choice.term (orders.refresh B.graph _ v) bank.upper.unrekey
    have cost := (hist.recordCost_le old.card ha hold v).trans hrec
    have hub_fld := (hist.card_terminalRecords old v).le.trans cost
    exact bundle_append_routes bank _ _ (RefreshNumbering.card_vertices_fiber _ _ _ v)
      (fun mid => shrink.card_fiber mid.val) Nat.zero_lt_one (divisor_pos B.degrees)
      ((one_mul _).trans_le ((divisor_le_prefixRecordFactor _ _).trans
        ((Nat.le_mul_of_pos_right _ ha).trans hrec_sh))) hub_fld
      (fun mid => (shrink.card_terminalRecords old mid.val).le.trans
        ((shrink.recordCost_le old.card ha hold mid.val).trans (hrec_sh.trans (min_le_left ..))))
      (Recipe.Bundle.routesBounded_rekey _ _ order inner trivial
        ((Nat.card_eq_of_equiv_fin order).symm.trans_le (hub_fld.trans (min_le_right ..)))
        (((Nat.card_eq_of_equiv_fin inner.order).symm.trans_le
          (Nat.le_of_add_right_le (cost.trans (min_le_left ..)))).trans (Nat.le_succ _)))
      fun mid => shrinking.routesBounded_bundle orders old ord mid.val (bank.lower mid) ha hold
        hrec_sh

/-- **Bounded routes of the bundle of a selected iteration.** If every original position has at
most `a` records, with `0 < a`, and `B.blockRecordFactor ^ k * a` is at most `M_bd` and at most
`L_bd`, the bundle of a depth-`k` selection has routes bounded by `M_bd` and `L_bd`. -/
theorem NativeOwnerSchedule.SelectedBlocks.routesBounded_bundle {K D : Type} [CommSemiring K]
    [Fintype D] [DecidableEq D] {B : BlockTables K D} {valid : B.Valid} {r c : ℕ}
    {scalar : Fin c → K} (orders : StageOrders) :
    ∀ {k n : ℕ} {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r k)}
      {F : Level (B.outputBases k n) (2 ^ B.degrees.headD B.port) r}
      {history : BlockTables.VertexIteration B r k L F}
      {input : L.Network K} {output : F.Network K} {tape : B.IterationTape r k n}
      (sel : SelectedBlocks valid r history input output tape)
      (old : RecordFamily (NumberedPosition n (B.inputLanes r k)))
      (ord : AddrOrder old)
      (v : NumberedPosition (B.outputBases k n) r)
      (bank : (sel.prepared old).ScalarBank v scalar)
      {a M_bd L_bd : ℕ},
      0 < a → (∀ u, old.card u ≤ a) →
      B.blockRecordFactor ^ k * a ≤ M_bd → B.blockRecordFactor ^ k * a ≤ L_bd →
      (sel.bundle orders old ord v bank).data.RoutesBounded M_bd L_bd
  | 0, _, _, _, _, _, _, _, .nil .., _, _, _, _, _, _, _, _, _, _, _ => trivial
  | k + 1, n, L, F, .cons block rest, input, output, tape,
      .cons choice hwords shrinking later, old, ord, v, bank, a, M_bd, L_bd,
      ha, hold, hM, hL => by
    rw [pow_succ, Nat.mul_assoc] at hM hL
    have hrec := le_min hM hL
    have hblk_card (u) := (block.card_terminalRecords old u).le.trans
      (block.recordCost_le old.card ha hold u)
    have hpos : 0 < B.blockRecordFactor * a := Nat.mul_pos B.blockRecordFactor_pos ha
    have hdivB : divisor B.degrees ≤ B.blockRecordFactor :=
      (divisor_le_prefixRecordFactor _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hrec_blk : B.blockRecordFactor * a ≤ min M_bd L_bd :=
      (Nat.le_mul_of_pos_left _ (pow_pos B.blockRecordFactor_pos k)).trans hrec
    exact bundle_append_routes bank _ _ (rest.card_fiber v) (fun mid => block.card_fiber mid.val)
      (pow_pos (divisor_pos B.degrees) k) (divisor_pos B.degrees)
      ((Nat.mul_le_mul (Nat.pow_le_pow_left hdivB k)
        (hdivB.trans (Nat.le_mul_of_pos_right _ ha))).trans hrec)
      ((BlockTables.VertexIteration.card_terminalRecords_le
        rest (block.terminalRecords old) hpos hblk_card v).trans hrec)
      (fun mid => (hblk_card mid.val).trans (hrec_blk.trans (min_le_left ..)))
      (later.routesBounded_bundle orders _ _ v bank.upper hpos hblk_card hM hL)
      fun mid => choice.routesBounded_bundle orders shrinking old ord mid.val (bank.lower mid) ha
        hold hrec_blk

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
