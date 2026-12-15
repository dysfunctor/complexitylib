/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedLevelGather
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedWidthScan
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedLevelInputs
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedPartyWidths
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRequests
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPartyRecordOrder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedWidthScan
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyLayout

/-!
# Canonical native widths of the selected shrinking network

The stored party ordinal connects the fixed role table and admitted physical
motif descriptor to the typed local key. The exact grid formula determines
the padded width independently of the values of the selected hidden words.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout NativeMotifInput WordRAM
open NativePreparedWidthScan

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)

local notation "D" => 2 ^ j
local notation "Nodes" => n * 2 ^ tagBits (2 ^ j)
local notation "Sites" => Nodes * 2 ^ r
local notation "Fan" => 2 ^ (2 * 2 ^ j + 1) * 2 ^ j
local notation "Motifs" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "Child" => out + out
local notation "Old" => Fan * (D + D)
local notation "PartyCount" => localPartyCount j
local notation "Prefix" => Child + Old
local notation "Count" => Prefix + PartyCount
local notation "eval" => step.preparedTerm N term S grid
local notation "child" => step.outputNumbering.network term.network

/-- The native width scan points into the actual visit tape and selected owner's party rows. -/
def preparedWidthTables (T : NativePreparedLevelVisits.Tables) (v : Fin Sites) (visits : ℕ) :
    NativePreparedWidthScan.Tables where
  visits := visits
  sortedStart := T.party.party.sorted + 2 * (v.val * PartyCount) + 1
  rom := T.party.party.rom
  descriptors := T.party.party.descriptors

variable (v : Fin ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r))

local notation "site" => Equiv.symm (positionNumber (n * 2 ^ tagBits (2 ^ j)) r) v
local notation "order" => step.allPreparedRecords v

private theorem sortedStart_add (T : NativePreparedLevelVisits.Tables) (visits i : ℕ) :
    (preparedWidthTables T v visits).sortedStart + 2 * i =
      T.party.party.sorted + 2 * (v.val * PartyCount + i) + 1 := by
  simp only [preparedWidthTables, Nat.mul_add]
  ac_rfl

private theorem padded_target (old : Demand → ℕ) (p : Party) (P R : ℕ) :
    (if (NativeScalar.partyOrder.symm p).val < 4 then
      padded R P (old .ab) (old .cd) (targetWidth old p)
    else targetWidth old p) =
      gridCopies old R P * targetWidth (fun e => P * gridDirection old R P e) p := by
  cases p
  all_goals
    first
    | rfl
    | rw [ite_eq_left (by decide)]
      simp only [padded, targetWidth, gridDirection, gridCopies, WireEnergyGrid.copies,
        WireEnergyGrid.direction, Nat.mul_assoc]

private theorem widthScan_party (T : NativePreparedLevelVisits.Tables) (visits : ℕ)
    (origin mem : ℕ → ℕ) (i : Fin PartyCount)
    (atVisit : mem (visits + 3 * (Prefix + i.val) + 2) =
      NativePreparedPartyVisits.words step T.party v origin i 2)
    (sortAt : mem (T.party.party.sorted + 2 * (v.val * PartyCount + i.val) + 1) =
      (step.partySortedOrdinal v i).val)
    (romAt : PartyRecordOrder.NativeRom.Stored step.layout T.party.party.rom mem)
    (image : NativePreparedPartyVisits.WidthImage step N term T.party mem)
    (oldImage : NativePreparedPartyVisits.WidthImage step N term T.party origin) :
    value (preparedWidthTables T v visits) Prefix S.resolution S.power mem (Prefix + i.val) =
      let ⟨p, m, k⟩ := (step.orderedPartyRows v i).val
      step.partyFieldWidth N term S grid m p k := by
  let q := step.partySortedOrdinal v i
  let m := (finProdFinEquiv.symm q).1
  let c := (finProdFinEquiv.symm q).2
  let col := PartyRecordOrder.column step.layout c
  let ts := preparedWidthTables T v visits
  have ss : mem (sortedAddress ts Prefix (Prefix + i.val)) = q.val := by
    rw [sortedAddress, Nat.add_sub_cancel_left, sortedStart_add v T visits]
    exact sortAt
  have rawEq : mem (rawAddress ts (Prefix + i.val)) =
      let ⟨p, m, k⟩ := (step.orderedPartyRows v i).val
      NativePreparedPartyVisits.typedWidth step N term m p k :=
    atVisit.trans (NativePreparedPartyVisits.words_width step N term T.party v origin i oldImage)
  have role : mem (romAddress ts q.val + 1) = PartyRecordOrder.words step.layout c 1 :=
    romAt c 1
  have kind : mem (romAddress ts q.val + 2) = PartyRecordOrder.words step.layout c 2 :=
    romAt c 2
  let old := term.order.demandAt (step.inputNetwork N).width (step.motifAt m)
  have a : mem (descriptor ts q.val + 1) = old .ab := image.ab m
  have b : mem (descriptor ts q.val + 3) = old .cd := image.cd m
  rw [← step.partySortedOrdinal_record v i] at rawEq ⊢
  change mem (rawAddress ts (Prefix + i.val)) =
    NativePreparedPartyVisits.typedWidth step N term (step.motifAt m) col.fst col.snd at rawEq
  change value ts Prefix S.resolution S.power mem (Prefix + i.val) =
    step.partyFieldWidth N term S grid (step.motifAt m) col.fst col.snd
  rw [value, ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right ..))]
  dsimp only
  rw [ss, kind, role, a, b, rawEq]
  unfold col
  rcases col : PartyRecordOrder.column step.layout c with ⟨p, k⟩
  unfold PartyRecordOrder.words
  rw [col]
  rcases k with ⟨⟩ | ⟨⟩ | e | e
  · rfl
  · change (if 1 = 1 ∧ (NativeScalar.partyOrder.symm p).val < 4 then
      padded S.resolution S.power (old .ab) (old .cd) (targetWidth old p) else targetWidth old p) =
      gridCopies old S.resolution S.power *
        targetWidth (fun e => S.power * (grid.direction (step.motifAt m) e).val) p
    simp only [eq_self, true_and]
    rw [padded_target]
    exact congrArg (fun width => gridCopies old S.resolution S.power * targetWidth width p)
      (funext (fun e => congrArg (S.power * ·) (grid.direction_eq (step.motifAt m) e).symm))
  · rfl
  · rfl

local notation "Layout(" h "," bits ")" =>
  PreparedContraction.sourceLayout (eval) site h bits (order)

/-- Generate the actual canonical padded width bank from the native selected visit output. -/
theorem preparedWidthScan_exec {w : ℕ} (h : step.PreparedHidden N term site)
    (bits : (a : Arc Nodes out r) → BitString ((child).width a))
    (T : NativePreparedLevelVisits.Tables) (visitBase widthBase : ℕ) (origin mem : ℕ → ℕ)
    (atVisit : ∀ key : step.Records site, mem (visitBase + 3 * (order key).val + 2) =
      NativePreparedLevelVisits.words step N (child) T v origin key 2)
    (sortedAt : ∀ i : Fin PartyCount,
      mem (T.party.party.sorted + 2 * (v.val * PartyCount + i.val) + 1) =
        (step.partySortedOrdinal v i).val)
    (romAt : PartyRecordOrder.NativeRom.Stored step.layout T.party.party.rom mem)
    (image : NativePreparedPartyVisits.WidthImage step N term T.party mem)
    (oldImage : NativePreparedPartyVisits.WidthImage step N term T.party origin)
    (room : Room w (preparedWidthTables T v visitBase) S.resolution S.power
      widthBase Count PartyCount Motifs)
    (apart : Apart (preparedWidthTables T v visitBase) widthBase Count PartyCount Motifs)
    (pp : 0 < S.power) (bp : 0 < S.resolution)
    (gridFits : GridFits w (preparedWidthTables T v visitBase) Prefix S.power PartyCount mem) :
    ∃ y, ExecWithin w NativePreparedWidthScan.code
      (NativePreparedWidthScan.initial (preparedWidthTables T v visitBase) Prefix S.resolution
        S.power widthBase Count mem) y (67 * Count + 2) ∧
      (∀ i, y.mem (widthBase + i.val) = (Layout(h,bits)).lengths i) ∧
      ∀ a, a < widthBase ∨ widthBase + Count ≤ a → y.mem a = mem a := by
  let ts := preparedWidthTables T v visitBase
  have keys : KeysFit ts PartyCount Motifs mem := by
    intro i hi
    rw [sortedStart_add v T visitBase, sortedAt ⟨i, hi⟩]
    exact (step.partySortedOrdinal v ⟨i, hi⟩).isLt
  obtain ⟨y, run, words, frame⟩ :=
    NativePreparedWidthScan.exec ts mem room apart pp bp keys gridFits
  refine ⟨y, run, ?_, frame⟩
  have ordinary (key : step.Records site) (pre : (order key).val < Prefix)
      (sizeEq : (step.levelVisitRequest N term S grid v h bits T origin key).padded =
        (step.levelVisitRequest N term S grid v h bits T origin key).old) :
      y.mem (widthBase + (order key).val) = (Layout(h,bits)).lengths (order key) := by
    have indexLt := (order key).isLt
    have w := words (order key).val (by omega)
    rw [value, ite_eq_left pre] at w
    have read := atVisit key
    have old := step.levelVisitRequest_old N term S grid v h bits T origin oldImage key
    have actual := step.levelVisitRequest_writes N term S grid v h bits T origin key
    exact w.trans (read.trans (old.symm.trans (sizeEq.symm.trans actual.width)))
  intro i
  obtain ⟨key, rfl⟩ := (order).surjective i
  apply NativePreparedLevelVisits.cover step v
    (fun key => y.mem (widthBase + (order key).val) = (Layout(h,bits)).lengths (order key))
    _ _ _ key
  · intro s
    cases s with
    | inl p =>
      apply ordinary _ _ rfl
      rw [show (order (.inl (.inl p))).val = p.val from
        step.preparedRecordOrder_departure v (step.orderedPartyRows v).symm p]
      have := p.isLt
      omega
    | inr p =>
      apply ordinary _ _ rfl
      rw [show (order (.inl (.inr p))).val = out + p.val from
        step.preparedRecordOrder_arrival v (step.orderedPartyRows v).symm p]
      have := p.isLt
      omega
  · intro k s
    apply ordinary _ _ rfl
    have lo := step.preparedRecordOrder_half v (step.orderedPartyRows v).symm k s
    change (order (step.halfKey site (step.sourceNumber v k) s)).val = _ at lo
    rw [lo]
    have bound := (NativePreparedOldVisits.bankIndex (k, s)).isLt
    rw [NativePreparedOldVisits.bankIndex_val] at bound
    omega
  · intro k
    have idx := step.allPreparedRecords_party v k
    rw [idx, words _ (by have := k.isLt; omega)]
    have visit := atVisit (.inr (.inr (step.orderedPartyRows v k)))
    rw [idx] at visit
    change mem (visitBase + 3 * (Prefix + k.val) + 2) =
      NativePreparedPartyVisits.words step T.party v origin
        ((step.orderedPartyRows v).symm (step.orderedPartyRows v k)) 2 at visit
    rw [Equiv.symm_apply_apply] at visit
    exact (widthScan_party step N term S grid v T visitBase origin mem k visit (sortedAt k)
      romAt image oldImage).trans (step.allPreparedRecords_partyWidth N term S grid bits v h k).symm

omit [Field K] in
/-- One public local-width bound controls all intermediate pad queries on the selected tape. -/
theorem preparedWidthGridFits {w U P : ℕ}
    (T : NativePreparedLevelVisits.Tables) (visitBase : ℕ) (origin mem : ℕ → ℕ)
    (atVisit : ∀ i : Fin PartyCount, mem (visitBase + 3 * (Prefix + i.val) + 2) =
      NativePreparedPartyVisits.words step T.party v origin i 2)
    (sortedAt : ∀ i : Fin PartyCount,
      mem (T.party.party.sorted + 2 * (v.val * PartyCount + i.val) + 1) =
        (step.partySortedOrdinal v i).val)
    (image : NativePreparedPartyVisits.WidthImage step N term T.party mem)
    (oldImage : NativePreparedPartyVisits.WidthImage step N term T.party origin)
    (oldBound : ∀ m e, term.order.demandAt (step.inputNetwork N).width m e ≤ U)
    (newBound : ∀ m e, term.width m e ≤ U)
    (fit : Fits w (U + (U + 1) * P)) :
    GridFits w (preparedWidthTables T v visitBase) Prefix P PartyCount mem := by
  intro i hi
  let k : Fin PartyCount := ⟨i, hi⟩
  let ts := preparedWidthTables T v visitBase
  let q := step.partySortedOrdinal v k
  have ss : mem (ts.sortedStart + 2 * i) = q.val := by
    rw [sortedStart_add v T visitBase]
    exact sortedAt k
  let m := (finProdFinEquiv.symm q).1
  let old := term.order.demandAt (step.inputNetwork N).width (step.motifAt m)
  have a : mem (descriptor ts q.val + 1) = old .ab := image.ab m
  have b : mem (descriptor ts q.val + 3) = old .cd := image.cd m
  have raw : mem (rawAddress ts (Prefix + i)) ≤ U := by
    have rawEq := atVisit k
    change mem (rawAddress ts (Prefix + i)) =
      NativePreparedPartyVisits.words step T.party v origin k 2 at rawEq
    rw [rawEq, NativePreparedPartyVisits.words_width step N term T.party v origin k oldImage]
    obtain ⟨⟨p, m, key⟩, _⟩ := step.orderedPartyRows v k
    rcases key with ⟨⟩ | ⟨⟩ | e | e
    · exact Nat.zero_le _
    · cases p
      · exact oldBound m .ab
      · exact oldBound m .ab
      · exact oldBound m .cd
      · exact oldBound m .cd
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    · exact newBound m e.val
    · exact newBound m e.val
  dsimp only
  rw [show preparedWidthTables T v visitBase = ts from rfl, ss, a, b]
  exact fit.of_le (Nat.add_le_add raw (Nat.mul_le_mul_right P
    (Nat.add_le_add_right (max_le (oldBound _ _) (oldBound _ _)) 1)))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
