/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeFreeDiagramEvaluator
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagOraclePolyTime
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeFreeDiagramEvaluator
import CslibFrontier.Algorithms.Lean.Query.BinarySearch.FlatMap
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.CheckerPins
import all CslibFrontier.Computability.WordRAM.Trace.ChunkParser
import all CslibFrontier.Computability.WordRAM.Trace.ChunkProcessor
import all CslibFrontier.Computability.WordRAM.Trace.CircuitDagExprPolyTime
import all CslibFrontier.Computability.WordRAM.Trace.JobChunks
import all CslibFrontier.Computability.WordRAM.Trace.PublicBuses
import all CslibFrontier.Computability.WordRAM.Trace.PublicClock
import all CslibFrontier.Computability.WordRAM.Trace.PublicStreamPipeline
import all CslibFrontier.Computability.WordRAM.Trace.RowAdjacency
import all CslibFrontier.Computability.WordRAM.Trace.SlotInstaller
import all CslibFrontier.Computability.WordRAM.Trace.StreamFinalRead
import all CslibFrontier.Computability.WordRAM.Trace.StreamTapeInput
import all CslibFrontier.Computability.WordRAM.Trace.StreamWriterBatch
import all CslibFrontier.Computability.WordRAM.Trace.VerifierDiagram
import all CslibFrontier.Computability.WordRAM.Trace.VerifierDiagramRows

/-!
# Computable exterior-site enumeration and O(1) evaluators for the augmented `FreeDiagram`

This module replaces the noncomputable `Fintype.equivFin` site ordering in `augmentedFreeDiagram`
with an explicit computable bijection `augmentedSiteEquiv`, proves that reindexing
`FreeDiagram.site` preserves all wiring-record counts modulo two, and supplies polynomial-time O(1)
evaluators for:

* `Nat.sqrt`, `Jobs.headerWidth`, `processorSlotPrefix` length and bits, `processorRowLiteral`, and
  `processorSlotAddress`;
* `clockInputPins`, `augmentedExteriorSpec.input`, `augmentedExteriorSpec.output`, and
  `Kind.mask` / `Op` truth-table masks;
* `freeInputAt`, `freeOutputAt`, `freeInputCount`, `freeOutputCount`, and `freeSiteCount`.
-/

@[expose] public section

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Turing.MultiTapeTM.ComputableInPolyTime
open RegisterTrace RegisterTrace.Jobs RegisterTrace.Jobs.Writer RegisterTrace.Jobs.CheckerPins
open RegisterTrace.Compiler RegisterTrace.Compiler.PairSweep RegisterTrace.Compiler.VerifierDiagram
open RegisterTrace.Compiler.PublicCount RegisterTrace.Compiler.RowAdjacency
open RegisterTrace.Compiler.PublicBuses RegisterTrace.Compiler.EventOutput
open RegisterTrace.Compiler.PublicClock RegisterTrace.Compiler.OutputBuses
open RegisterTrace.Compiler.PublicWiring RegisterTrace.Compiler.LinkerWords
open RegisterTrace.Compiler.DagPolyTime
open Circuits.Arithmetic.ParseTable Circuits.Arithmetic.ParseTable.RecordWords
open Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
open RegisterTrace.Compiler.Butterfly RegisterTrace.Compiler.Butterfly.Clock

/-! ### Section 1: Reindexing `FreeDiagram.site` preserves wiring-record counts -/

section Reindex

/-- Reindex the free exterior sites of a `FreeDiagram` along a bijection `σ`. -/
def reindexFreeDiagram {p n links free free' : ℕ}
    (F : FreeDiagram p n links free) (σ : Fin free' ≃ Fin free) :
    FreeDiagram p n links free' where
  diagram := F.diagram
  site := σ.toEmbedding.trans F.site
  disjoint i u := F.disjoint (σ i) u

/-- Reindexing `F.site` by `σ` permutes the joint bit assignments preserving `F.word`. -/
theorem word_reindexFreeDiagram {p n links free free' : ℕ}
    (F : FreeDiagram p n links free) (σ : Fin free' ≃ Fin free)
    (β : BitString links) (τ : BitString free) :
    (reindexFreeDiagram F σ).word (Fin.append β (τ ∘ σ)) = F.word (Fin.append β τ) := by
  rw [FreeDiagram.word_append, FreeDiagram.word_append]
  dsimp only [reindexFreeDiagram]
  rw [assignedDiagram_reindex F.diagram F.site σ τ]

/-- Any two `FreeDiagram`s with equal underlying `diagram` and reindexed `site` have the same
`wiringRecords` cardinality. -/
theorem card_wiringRecords_freeDiagram_eq_of_reindex {p n links free free' : ℕ}
    (F : FreeDiagram p n links free) (F' : FreeDiagram p n links free')
    (σ : Fin free' ≃ Fin free) (hd : F'.diagram = F.diagram)
    (hs : ∀ i, F'.site i = F.site (σ i)) (sz : ℕ) (ν : Param (n * 2) sz n →₀ ℕ) :
    (wiringRecords sz F'.word ν).card = (wiringRecords sz F.word ν).card := by
  classical
  have hsite : F'.site = σ.toEmbedding.trans F.site := Function.Embedding.ext hs
  let e1 : BitString (links + free) ≃ BitString links × BitString free :=
    (Fin.appendEquiv links free).symm
  let e2 : BitString (links + free') ≃ BitString links × BitString free' :=
    (Fin.appendEquiv links free').symm
  let ePerm : BitString (links + free) ≃ BitString (links + free') :=
    e1.trans ((Equiv.prodCongr (Equiv.refl _) (σ.symm.arrowCongr (Equiv.refl Bool))).trans e2.symm)
  have hword : ∀ b : BitString (links + free), F'.word (ePerm b) = F.word b := by
    intro b
    have hb : b = Fin.append (e1 b).1 (e1 b).2 :=
      ((Fin.appendEquiv links free).apply_symm_apply b).symm
    have he : ePerm b = Fin.append (e1 b).1 ((e1 b).2 ∘ σ) := rfl
    rw [he, FreeDiagram.word_append, hd, hsite,
      assignedDiagram_reindex F.diagram F.site σ (e1 b).2, ← FreeDiagram.word_append, ← hb]
  simp only [wiringRecords, checkedRecords]
  refine Finset.card_bij (fun w _ => (ePerm.symm w.1, w.2)) ?_ ?_ ?_
  · rintro ⟨b, c⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    have he := hword (ePerm.symm b)
    rw [ePerm.apply_symm_apply] at he
    rwa [← he]
  · rintro ⟨b₁, c₁⟩ _ ⟨b₂, c₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (ePerm.symm.injective h.1) h.2
  · rintro ⟨b, c⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    refine ⟨(ePerm b, c), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [hword b]

/-- Reindexing `F.site` along any bijection preserves every `wiringRecords` cardinality. -/
theorem card_wiringRecords_freeDiagram_reindex {p n links free free' : ℕ}
    (F : FreeDiagram p n links free) (σ : Fin free' ≃ Fin free)
    (sz : ℕ) (ν : Param (n * 2) sz n →₀ ℕ) :
    (wiringRecords sz (reindexFreeDiagram F σ).word ν).card =
      (wiringRecords sz F.word ν).card :=
  card_wiringRecords_freeDiagram_eq_of_reindex F (reindexFreeDiagram F σ) σ rfl (fun _ => rfl)
    sz ν

end Reindex

/-! ### Section 2: Computable bijection for `augmentedExteriorSpec.Site` -/

section ComputableSites

/-- Number of free input bits of one clock with `r` registers, bus width `k`, slot width `S`,
and `T ≥ 1` ticks. -/
def clockFreeInputCount (r k S T : ℕ) : ℕ :=
  (T - 1) * ((r + 2) * k) + (r * k + T * S)

/-- The `idx`-th free input index inside one clock (`1 ≤ T`). -/
def clockFreeInputAt (r k T idx : ℕ) : ℕ :=
  let rowW := (r + 2) * k
  if idx < (T - 1) * rowW then rowW + idx
  else T * rowW + 2 * k + (idx - (T - 1) * rowW)

/-- Inverse of `clockFreeInputAt`: maps a free input index `i` to its dense ordinal. -/
def clockFreeInputRank (r k T i : ℕ) : ℕ :=
  let rowW := (r + 2) * k
  if i < T * rowW then i - rowW
  else (T - 1) * rowW + (i - (T * rowW + 2 * k))

private theorem equivFin_symm_apply_testBit {k : ℕ} (v : Fin (2 ^ k)) (b : Fin k) :
    (BitString.equivFin k).symm v b = v.val.testBit b.val := by
  have h := BitString.testBit_equivFin ((BitString.equivFin k).symm v) b
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

private theorem haltRowPins_eq {r k T : ℕ} (hk : 1 ≤ k) (i : Fin (T * rowWidth r k)) :
    haltRowPins r k T i =
      let rowW := (r + 2) * k
      if i.val / rowW + 1 = T ∧ i.val % rowW / k < 2 then
        some (decide (i.val % rowW % k = 0)) else none := by
  rw [haltRowPins, BitString.blocksEquiv_symm_apply, BitString.blocksEquiv_symm_apply]
  dsimp only
  let b := (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).2
  change (if i.val / ((r + 2) * k) + 1 = T ∧ i.val % ((r + 2) * k) / k < 2 then
    some ((BitString.equivFin k).symm 1 b) else none) = _
  rw [equivFin_symm_apply_testBit]
  have hv : (1 : Fin (2 ^ k)).val = 1 :=
    Nat.mod_eq_of_lt ((by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) hk))
  rw [hv]
  have one : Nat.testBit 1 b.val = decide (b.val = 0) := by
    cases b.val with
    | zero => simp
    | succ v => simp [Nat.testBit_succ]
  rw [one]
  rfl

/-- Exact characterization of when `clockInputPins S T start i = none` (`1 ≤ T`, `1 ≤ k`). -/
theorem clockInputPins_eq_none_iff {r k S T : ℕ} (hT : 1 ≤ T) (hk : 1 ≤ k)
    (start : Row r k) (i : Fin (clockWidth (rowWidth r k) S T)) :
    clockInputPins S T start i = none ↔
      let rowW := (r + 2) * k
      (rowW ≤ i.val ∧ i.val < T * rowW) ∨ T * rowW + 2 * k ≤ i.val := by
  let rowW := (r + 2) * k
  have hrowW : rowWidth r k = rowW := rfl
  have hrowLeT : (r + 2) * k ≤ T * ((r + 2) * k) := Nat.le_mul_of_pos_left ((r + 2) * k) hT
  unfold clockInputPins
  induction i using Fin.addCases with
  | left i1 =>
    rw [Fin.append_left]
    induction i1 using Fin.addCases with
    | left i0 =>
      rw [Fin.append_left]
      have hlt : i0.val < rowW := i0.isLt
      simp only [Fin.val_castAdd, Option.some_ne_none, false_iff]
      omega
    | right i1 =>
      rw [Fin.append_right]
      rw [haltRowPins_eq hk]
      simp only [Fin.val_castAdd, Fin.val_natAdd, hrowW, Nat.div_lt_iff_lt_mul hk]
      have pos : 0 < rowW := Nat.mul_pos (by omega) hk
      have lt : i1.val / rowW < T := (Nat.div_lt_iff_lt_mul pos).mpr i1.isLt
      by_cases last : i1.val / rowW + 1 = T
      · have atEnd : rowW + i1.val = T * rowW + i1.val % rowW := by
          have mul := congrArg (· * rowW) last
          rw [Nat.succ_mul, Nat.mul_comm (i1.val / rowW)] at mul
          have := Nat.div_add_mod i1.val rowW
          omega
        rw [atEnd]
        simp only [last, true_and]
        split <;> simp <;> omega
      · have before : i1.val < (T - 1) * rowW :=
          (Nat.div_lt_iff_lt_mul pos).mp (by omega)
        have eq := congrArg (· * rowW) (Nat.sub_add_cancel hT)
        rw [Nat.add_mul, Nat.one_mul] at eq
        simp only [last, false_and, ↓reduceIte, true_iff]
        omega
  | right i2 =>
    rw [Fin.append_right]
    simp only [Fin.val_natAdd, true_iff]
    right
    rw [hrowW]
    have h2 : 2 * k ≤ rowW := Nat.mul_le_mul_right k (by omega)
    dsimp only [rowW] at *
    omega

/-- Computable bijection from `Fin (clockFreeInputCount r k S T)` to one clock's free inputs. -/
def clockFreeInputEquiv {r k S T : ℕ} (hT : 1 ≤ T) (hk : 1 ≤ k) (start : Row r k) :
    Fin (clockFreeInputCount r k S T) ≃
      {i : Fin (clockWidth (rowWidth r k) S T) // clockInputPins S T start i = none} where
  toFun idx :=
    have hmul := (Nat.succ_mul (T - 1) ((r + 2) * k)).symm.trans
      (congrArg (· * ((r + 2) * k)) (Nat.sub_add_cancel hT))
    have h2k : 2 * k + r * k = (r + 2) * k := by ring
    have hlt : clockFreeInputAt r k T idx.val < clockWidth (rowWidth r k) S T := by
      have hidx : idx.val < (T - 1) * ((r + 2) * k) + (r * k + T * S) := idx.isLt
      change clockFreeInputAt r k T idx.val < (r + 2) * k + T * ((r + 2) * k) + T * S
      dsimp only [clockFreeInputAt]
      split_ifs <;> omega
    ⟨⟨clockFreeInputAt r k T idx.val, hlt⟩, by
      rw [clockInputPins_eq_none_iff hT hk start]
      dsimp only [clockFreeInputAt]
      split_ifs
      · left; omega
      · right; omega⟩
  invFun x :=
    have hmul := (Nat.succ_mul (T - 1) ((r + 2) * k)).symm.trans
      (congrArg (· * ((r + 2) * k)) (Nat.sub_add_cancel hT))
    have h2k : 2 * k + r * k = (r + 2) * k := by ring
    have hx := (clockInputPins_eq_none_iff hT hk start x.val).mp x.property
    have hlt : clockFreeInputRank r k T x.val.val < clockFreeInputCount r k S T := by
      have hval : x.val.val < (r + 2) * k + T * ((r + 2) * k) + T * S := x.val.isLt
      dsimp only [clockFreeInputRank, clockFreeInputCount] at hx ⊢
      split_ifs <;> omega
    ⟨clockFreeInputRank r k T x.val.val, hlt⟩
  left_inv idx := by
    have hmul := (Nat.succ_mul (T - 1) ((r + 2) * k)).symm.trans
      (congrArg (· * ((r + 2) * k)) (Nat.sub_add_cancel hT))
    apply Fin.ext
    dsimp only [clockFreeInputRank, clockFreeInputAt]
    split_ifs <;> omega
  right_inv x := by
    have hmul := (Nat.succ_mul (T - 1) ((r + 2) * k)).symm.trans
      (congrArg (· * ((r + 2) * k)) (Nat.sub_add_cancel hT))
    have hx := (clockInputPins_eq_none_iff hT hk start x.val).mp x.property
    apply Subtype.ext
    apply Fin.ext
    dsimp only [clockFreeInputRank, clockFreeInputAt] at hx ⊢
    split_ifs <;> omega

/-- Number of free input cells of `augmentedExteriorSpec w n t s` (for `W = w + 1`). -/
def augFreeInputCount (r W n t pc : ℕ) : ℕ :=
  let k1 := busWidth r W pc t
  let u := writerTicks W n t
  let k2 := busWidth 40 W 0 u
  clockFreeInputCount r k1 (W + 1) t +
    clockFreeInputCount 40 k2 (W + 1) u +
    StreamPipeline.bitCount W n t

/-- The `idx`-th free input index of `augmentedExteriorSpec` (for `W = w + 1`, `1 ≤ t`). -/
def augFreeInputAt (r W n t pc idx : ℕ) : ℕ :=
  let k1 := busWidth r W pc t
  let u := writerTicks W n t
  let k2 := busWidth 40 W 0 u
  let c1 := clockFreeInputCount r k1 (W + 1) t
  let c2 := clockFreeInputCount 40 k2 (W + 1) u
  let w1 := clockWidth (rowWidth r k1) (W + 1) t
  let w2 := clockWidth (rowWidth 40 k2) (W + 1) u
  if idx < c1 then clockFreeInputAt r k1 t idx
  else if idx < c1 + c2 then w1 + clockFreeInputAt 40 k2 u (idx - c1)
  else (w1 + w2) + (idx - (c1 + c2))

/-- Number of free output cells of `augmentedExteriorSpec` (for `W = w + 1`). -/
def augFreeOutputCount (W n t : ℕ) : ℕ :=
  t * outputWidth W + writerTicks W n t * outputWidth W

/-- The `idx`-th free output index of `augmentedExteriorSpec` (for `W = w + 1`). -/
def augFreeOutputAt (r W n t idx : ℕ) : ℕ :=
  let o1 := t * ((r + 2) * 1)
  let f1 := t * outputWidth W
  let u := writerTicks W n t
  if idx < f1 then o1 + idx
  else (o1 + f1 + 1) + u * ((40 + 2) * 1) + (idx - f1)

/-- Number of inputs of `augmentedGraphCircuit` (for `W = w + 1`). -/
def augInputCount (r W n t pc : ℕ) : ℕ :=
  let k1 := busWidth r W pc t
  let u := writerTicks W n t
  let k2 := busWidth 40 W 0 u
  (clockWidth (rowWidth r k1) (W + 1) t + clockWidth (rowWidth 40 k2) (W + 1) u) +
    StreamPipeline.bitCount W n t

/-- Total number of free exterior sites of `augmentedFreeDiagram` (terminal ports + free inputs +
free outputs). -/
def augFreeSiteCount (r W n t pc Csize : ℕ) : ℕ :=
  (augInputCount r W n t pc + Csize) + augFreeInputCount r W n t pc + augFreeOutputCount W n t

/-- The auxiliary writer clock always runs for at least one tick. -/
theorem writerTicks_pos (W n t : ℕ) : 1 ≤ writerTicks W n t := by
  unfold writerTicks; omega

/-- Characterization of free input indices of `augmentedExteriorSpec`. -/
theorem augExterior_input_none_iff {r : ℕ} (w n t : ℕ) (s : Registers r)
    (x : Fin ((clockWidth (rowWidth r (busWidth r (w + 1) s.pc t)) ((w + 1) + 1) t +
      clockWidth (rowWidth 40 (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t))) ((w + 1) + 1)
        (writerTicks (w + 1) n t)) + StreamPipeline.bitCount (w + 1) n t)) :
    (augmentedExteriorSpec w n t s).input x = none ↔
      (∃ i, x = Fin.castAdd _ (Fin.castAdd _ i) ∧
        clockInputPins ((w + 1) + 1) t (initialRow (busWidth r (w + 1) s.pc t) s) i = none) ∨
      (∃ i, x = Fin.castAdd _ (Fin.natAdd _ i) ∧
        clockInputPins ((w + 1) + 1) (writerTicks (w + 1) n t)
          (initialRow (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t))
            (writerInitial r (w + 1) n t)) i = none) ∨
      (∃ i, x = Fin.natAdd _ i) := by
  unfold augmentedExteriorSpec
  dsimp only
  constructor
  · induction x using Fin.addCases with
    | left x =>
      rw [Fin.append_left]
      induction x using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        exact fun h => Or.inl ⟨i, rfl, h⟩
      | right i =>
        rw [Fin.append_right]
        exact fun h => Or.inr (Or.inl ⟨i, rfl, h⟩)
    | right i => exact fun _ => Or.inr (Or.inr ⟨i, rfl⟩)
  · rintro (⟨i, rfl, h⟩ | ⟨i, rfl, h⟩ | ⟨i, rfl⟩)
    · rwa [Fin.append_left, Fin.append_left]
    · rwa [Fin.append_left, Fin.append_right]
    · rw [Fin.append_right]

/-- Characterization of free output indices of `augmentedExteriorSpec`. -/
theorem augExterior_output_none_iff {r : ℕ} (w n t : ℕ) (s : Registers r)
    (y : Fin ((((t * ((r + 2) * 1) + t * outputWidth (w + 1) + 1) +
      (writerTicks (w + 1) n t * ((40 + 2) * 1) +
        writerTicks (w + 1) n t * outputWidth (w + 1))) +
      StreamPipeline.bitCount (w + 1) n t) + 1)) :
    let W := w + 1
    let o1 := t * ((r + 2) * 1)
    let f1 := t * outputWidth W
    let u := writerTicks W n t
    let o2 := u * ((40 + 2) * 1)
    let f2 := u * outputWidth W
    (augmentedExteriorSpec w n t s).output y = none ↔
      (o1 ≤ y.val ∧ y.val < o1 + f1) ∨
      ((o1 + f1 + 1) + o2 ≤ y.val ∧ y.val < (o1 + f1 + 1) + o2 + f2) := by
  unfold augmentedExteriorSpec
  dsimp only
  revert y
  simp only [Fin.forall_fin_add, Fin.append_left, Fin.append_right, Fin.val_castAdd,
    Fin.val_natAdd, Option.some_ne_none, false_iff, true_iff]
  repeat' apply And.intro
  all_goals intro i; omega

/-- Computable bijection from `Fin (augFreeInputCount ...)` to the free inputs of the augmented
exterior spec. -/
def augmentedFreeInputEquiv {r : ℕ} (w n t : ℕ) (s : Registers r) (ht : 1 ≤ t) :
    Fin (augFreeInputCount r (w + 1) n t s.pc) ≃ (augmentedExteriorSpec w n t s).FreeInput := by
  let W := w + 1
  let k1 := busWidth r W s.pc t
  let u := writerTicks W n t
  let k2 := busWidth 40 W 0 u
  have hk1 : 1 ≤ k1 := by dsimp only [k1]; unfold busWidth; omega
  have hu : 1 ≤ u := writerTicks_pos W n t
  have hk2 : 1 ≤ k2 := by dsimp only [k2]; unfold busWidth; omega
  let e1 := clockFreeInputEquiv ht hk1 (initialRow k1 s) (S := W + 1)
  let e2 := clockFreeInputEquiv hu hk2 (initialRow k2 (writerInitial r W n t)) (S := W + 1)
  let spec := augmentedExteriorSpec w n t s
  let w1 := clockWidth (rowWidth r k1) (W + 1) t
  let w2 := clockWidth (rowWidth 40 k2) (W + 1) u
  let b := StreamPipeline.bitCount W n t
  have hsum := augExterior_input_none_iff w n t s
  let c1 := clockFreeInputCount r k1 (W + 1) t
  let c2 := clockFreeInputCount 40 k2 (W + 1) u
  have hcnt : augFreeInputCount r W n t s.pc = c1 + c2 + b := rfl
  let toF : Fin (augFreeInputCount r W n t s.pc) → spec.FreeInput := fun idx =>
    if h1 : idx.val < c1 then
      let q := e1 ⟨idx.val, h1⟩
      ⟨Fin.castAdd b (Fin.castAdd w2 q.val), (hsum _).mpr (Or.inl ⟨q.val, rfl, q.property⟩)⟩
    else if h2 : idx.val < c1 + c2 then
      let q := e2 ⟨idx.val - c1, by omega⟩
      ⟨Fin.castAdd b (Fin.natAdd w1 q.val),
        (hsum _).mpr (Or.inr (Or.inl ⟨q.val, rfl, q.property⟩))⟩
    else
      let q : Fin b := ⟨idx.val - (c1 + c2), by have : idx.val < c1 + c2 + b := idx.isLt; omega⟩
      ⟨Fin.natAdd (w1 + w2) q, (hsum _).mpr (Or.inr (Or.inr ⟨q, rfl⟩))⟩
  let invF : spec.FreeInput → Fin (augFreeInputCount r W n t s.pc) := fun ⟨x, hx⟩ =>
    if h1 : x.val < w1 then
      let i : Fin w1 := ⟨x.val, h1⟩
      have hi : clockInputPins (W + 1) t (initialRow k1 s) i = none := by
        have hx' : x = Fin.castAdd b (Fin.castAdd w2 i) := Fin.ext rfl
        rw [hx'] at hx
        dsimp only [spec, augmentedExteriorSpec] at hx
        rw [Fin.append_left, Fin.append_left] at hx
        exact hx
      let q := e1.symm ⟨i, hi⟩
      ⟨q.val, by rw [hcnt]; have := q.isLt; omega⟩
    else if h2 : x.val < w1 + w2 then
      let i : Fin w2 := ⟨x.val - w1, by omega⟩
      have hi : clockInputPins (W + 1) u (initialRow k2 (writerInitial r W n t)) i = none := by
        have hx' : x = Fin.castAdd b (Fin.natAdd w1 i) := by
          apply Fin.ext
          change x.val = w1 + (x.val - w1)
          omega
        rw [hx'] at hx
        dsimp only [spec, augmentedExteriorSpec] at hx
        rw [Fin.append_left, Fin.append_right] at hx
        exact hx
      let q := e2.symm ⟨i, hi⟩
      ⟨c1 + q.val, by rw [hcnt]; have := q.isLt; omega⟩
    else
      ⟨c1 + c2 + (x.val - (w1 + w2)), by
        rw [hcnt]
        have hlt : x.val < (w1 + w2) + b := x.isLt
        omega⟩
  have left : Function.LeftInverse invF toF := by
    intro idx
    apply Fin.ext
    dsimp only [toF, invF]
    by_cases h1 : idx.val < c1
    · rw [dite_eq_left h1]
      have hlt : (e1 ⟨idx.val, h1⟩).val.val < w1 := (e1 ⟨idx.val, h1⟩).val.isLt
      simp only [Fin.val_castAdd, hlt, ↓reduceDIte]
      have hsub : ∀ hp, (⟨⟨(e1 ⟨idx.val, h1⟩).val.val, hlt⟩, hp⟩ :
          {i : Fin w1 // clockInputPins (W + 1) t (initialRow k1 s) i = none}) =
          e1 ⟨idx.val, h1⟩ := fun _ => Subtype.ext rfl
      rw [hsub, Equiv.symm_apply_apply]
    · rw [dite_eq_right h1]
      by_cases h2 : idx.val < c1 + c2
      · rw [dite_eq_left h2]
        have hge : ¬ (w1 + (e2 ⟨idx.val - c1, by omega⟩).val.val < w1) := by omega
        have hlt : w1 + (e2 ⟨idx.val - c1, by omega⟩).val.val < w1 + w2 := by
          have := (e2 ⟨idx.val - c1, by omega⟩).val.isLt; omega
        simp only [Fin.val_castAdd, Fin.val_natAdd, hge, ↓reduceDIte, hlt]
        have heq : (⟨w1 + (e2 ⟨idx.val - c1, by omega⟩).val.val - w1, by omega⟩ : Fin w2) =
            (e2 ⟨idx.val - c1, by omega⟩).val := by
          apply Fin.ext; dsimp only; omega
        have hsub : ∀ hp : clockInputPins (W + 1) u (initialRow k2 (writerInitial r W n t))
            ⟨w1 + (e2 ⟨idx.val - c1, by omega⟩).val.val - w1, by omega⟩ = none,
            (⟨⟨w1 + (e2 ⟨idx.val - c1, by omega⟩).val.val - w1, by omega⟩, hp⟩ :
              {i : Fin w2 //
                clockInputPins (W + 1) u (initialRow k2 (writerInitial r W n t)) i = none}) =
            e2 ⟨idx.val - c1, by omega⟩ := fun _ => Subtype.ext heq
        rw [hsub, Equiv.symm_apply_apply]; dsimp only; omega
      · rw [dite_eq_right h2]
        have hge1 : ¬ (w1 + w2 + (idx.val - (c1 + c2)) < w1) := by omega
        have hge2 : ¬ (w1 + w2 + (idx.val - (c1 + c2)) < w1 + w2) := by omega
        simp only [Fin.val_natAdd, hge1, hge2, ↓reduceDIte]
        omega
  refine ⟨toF, invF, left, left.rightInverse_of_surjective ?_⟩
  rintro ⟨x, hx⟩
  rcases (hsum x).mp hx with ⟨i, rfl, hi⟩ | ⟨i, rfl, hi⟩ | ⟨i, rfl⟩
  · let j := e1.symm ⟨i, hi⟩
    refine ⟨Fin.castAdd b (Fin.castAdd c2 j), Subtype.ext ?_⟩
    have lt : j.val < c1 := j.isLt
    simp only [toF, Fin.val_castAdd, lt, ↓reduceDIte]
    exact congrArg (fun q => Fin.castAdd b (Fin.castAdd w2 q.val)) (e1.apply_symm_apply ⟨i, hi⟩)
  · let j := e2.symm ⟨i, hi⟩
    refine ⟨Fin.castAdd b (Fin.natAdd c1 j), Subtype.ext ?_⟩
    have ge : ¬ c1 + j.val < c1 := by omega
    have lt : c1 + j.val < c1 + c2 := Nat.add_lt_add_left j.isLt _
    simp only [toF, Fin.val_castAdd, Fin.val_natAdd, ge, lt, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact congrArg (fun q => Fin.castAdd b (Fin.natAdd w1 q.val)) (e2.apply_symm_apply ⟨i, hi⟩)
  · refine ⟨Fin.natAdd (c1 + c2) i, Subtype.ext ?_⟩
    have h1 : ¬ c1 + c2 + i.val < c1 := by omega
    have h2 : ¬ c1 + c2 + i.val < c1 + c2 := by omega
    simp only [toF, Fin.val_natAdd, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
    rfl

/-- Pointwise value formula for `augmentedFreeInputEquiv`. -/
theorem augmentedFreeInputEquiv_val {r : ℕ} (w n t : ℕ) (s : Registers r) (ht : 1 ≤ t)
    (idx : Fin (augFreeInputCount r (w + 1) n t s.pc)) :
    (augmentedFreeInputEquiv w n t s ht idx).val.val =
      augFreeInputAt r (w + 1) n t s.pc idx.val := by
  unfold augmentedFreeInputEquiv augFreeInputAt
  dsimp only
  rw [Equiv.coe_fn_mk]
  split_ifs <;> rfl

/-- Computable bijection from `Fin (augFreeOutputCount ...)` to the free outputs of the augmented
exterior spec. -/
def augmentedFreeOutputEquiv {r : ℕ} (w n t : ℕ) (s : Registers r) :
    Fin (augFreeOutputCount (w + 1) n t) ≃ (augmentedExteriorSpec w n t s).FreeOutput := by
  let W := w + 1
  let o1 := t * ((r + 2) * 1)
  let f1 := t * outputWidth W
  let u := writerTicks W n t
  let o2 := u * ((40 + 2) * 1)
  let f2 := u * outputWidth W
  let b := StreamPipeline.bitCount W n t
  let tot := (((o1 + f1 + 1) + (o2 + f2)) + b) + 1
  have hiff := augExterior_output_none_iff w n t s
  refine
    { toFun := fun idx =>
        ⟨⟨augFreeOutputAt r W n t idx.val, by
            have hlt : idx.val < f1 + f2 := idx.isLt
            unfold augFreeOutputAt
            dsimp only [W, o1, f1, o2, f2, u, b, tot] at hlt ⊢
            split_ifs <;> omega⟩,
          (hiff _).mpr (by
            have hlt : idx.val < f1 + f2 := idx.isLt
            unfold augFreeOutputAt
            dsimp only [W, o1, f1, o2, f2, u, b, tot] at hlt ⊢
            split_ifs
            · left; omega
            · right; omega)⟩
      invFun := fun ⟨y, hy⟩ =>
        have h := (hiff y).mp hy
        ⟨if y.val < o1 + f1 then y.val - o1 else f1 + (y.val - ((o1 + f1 + 1) + o2)), by
          change _ < f1 + f2
          dsimp only [W, o1, f1, o2, f2, u, b, tot] at h ⊢
          split_ifs <;> omega⟩
      left_inv := fun idx => by
        apply Fin.ext
        have hlt : idx.val < f1 + f2 := idx.isLt
        unfold augFreeOutputAt
        dsimp only [W, o1, f1, o2, f2, u, b, tot] at hlt ⊢
        split_ifs <;> omega
      right_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext; apply Fin.ext
        have h := (hiff y).mp hy
        unfold augFreeOutputAt
        dsimp only [W, o1, f1, o2, f2, u, b, tot] at h ⊢
        split_ifs <;> omega }

/-- Pointwise value formula for `augmentedFreeOutputEquiv`. -/
theorem augmentedFreeOutputEquiv_val {r : ℕ} (w n t : ℕ) (s : Registers r)
    (idx : Fin (augFreeOutputCount (w + 1) n t)) :
    (augmentedFreeOutputEquiv w n t s idx).val.val = augFreeOutputAt r (w + 1) n t idx.val := rfl

/-- Computable bijection from `Fin (augFreeSiteCount ...)` to `(augmentedExteriorSpec ...).Site`. -/
def augmentedSiteEquiv {r : ℕ} (w n t : ℕ) (s : Registers r) (Csize : ℕ) (ht : 1 ≤ t) :
    let W := w + 1
    let inputs :=
      clockWidth (rowWidth r (busWidth r W s.pc t)) (W + 1) t +
      clockWidth (rowWidth 40 (busWidth 40 W 0 (writerTicks W n t))) (W + 1)
        (writerTicks W n t) +
      StreamPipeline.bitCount W n t
    Fin (augFreeSiteCount r W n t s.pc Csize) ≃
      (augmentedExteriorSpec w n t s).Site (inputs + Csize) := by
  dsimp only
  let W := w + 1
  let inputs :=
    clockWidth (rowWidth r (busWidth r W s.pc t)) (W + 1) t +
    clockWidth (rowWidth 40 (busWidth 40 W 0 (writerTicks W n t))) (W + 1)
      (writerTicks W n t) +
    StreamPipeline.bitCount W n t
  let eIn := augmentedFreeInputEquiv w n t s ht
  let eOut := augmentedFreeOutputEquiv w n t s
  exact
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))).trans
    ((Equiv.sumAssoc _ _ _).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr eIn eOut)))

/-- The cardinality of `spec.Site (inputs + Csize)` equals `augFreeSiteCount`. -/
theorem card_augmentedSite_eq {r : ℕ} (w n t : ℕ) (s : Registers r) (Csize : ℕ)
    (ht : 1 ≤ t) :
    let W := w + 1
    let inputs :=
      clockWidth (rowWidth r (busWidth r W s.pc t)) (W + 1) t +
      clockWidth (rowWidth 40 (busWidth 40 W 0 (writerTicks W n t))) (W + 1)
        (writerTicks W n t) +
      StreamPipeline.bitCount W n t
    Fintype.card ((augmentedExteriorSpec w n t s).Site (inputs + Csize)) =
      augFreeSiteCount r W n t s.pc Csize := by
  have h := Fintype.card_congr (augmentedSiteEquiv w n t s Csize ht).symm
  simpa only [Fintype.card_fin] using h

/-- The augmented verifier diagram packaged as a `FreeDiagram` with the computable site ordering
`augmentedSiteEquiv`. -/
noncomputable def augmentedFreeDiagramComputable (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r))
    (s : Registers r) (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (ht : 1 ≤ t) (h : WriterFits r (w + 1) n t) (checker processor : Desc)
    (src R : ℕ) (hn : 4096 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n) (description : ℕ → ℕ)
    (hcap : (rectangle (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h)
      checker processor src n R).checkerCount + processorCount (w + 1) n t ≤ R) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
    let N := nativeLayout C (rectangle C checker processor src n R).circuitBase
    FreeDiagram R n
      (2 * (consumerLayout C N.consumers).count + processorCount (w + 1) n t * (n / 8))
      (augFreeSiteCount r (w + 1) n t s.pc C.size) where
  diagram :=
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
    let spec := augmentedExteriorSpec w n t s
    let hR := (Nat.le_add_right ..).trans hcap
    pinnedDiagram
      (rectangleDiagram C checker processor src n R (processorCount (w + 1) n t) hn hh hp
        (augmentedReadOutputIndex r (w + 1) n t)
        (augmentedReadOutputIndex_injective r (w + 1) n t) description hcap)
      (rectanglePin spec (by omega) hh hR)
  site :=
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
    let spec := augmentedExteriorSpec w n t s
    let hR := (Nat.le_add_right ..).trans hcap
    (augmentedSiteEquiv w n t s C.size ht).toEmbedding.trans
      (rectangleExteriorSites spec (by omega) hh description hR)
  disjoint := by
    intro i u heq
    have hnot := augmentedExteriorSites_not_linked emit addr sel cmp family alu w n t p s advice
      dst h checker processor src R hn hh hp description hcap
      (augmentedSiteEquiv w n t s _ ht i)
    exact hnot ⟨u, heq.symm⟩

/-- Use exactly the exterior bits and the link bits of this diagram family. -/
noncomputable def diagramWords {K L p n : ℕ} (Dg : BitString K → Diagram p n L)
    (a : Σ _ : BitString K, BitString L) : Fin p → Fin n → Bool :=
  LinkerWords.word (Dg a.1) a.2

/-- Each wiring coefficient of the augmented verifier family equals the corresponding
coefficient clock value over any commutative ring. -/
theorem card_wiringRecords_diagramWords_eq_freeCoefficientClock {R₀ : Type} [CommRing R₀]
    (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (ht1 : 1 ≤ t) (h : WriterFits r (w + 1) n t) (checker processor : Desc)
    (src R : ℕ) (hn : 4096 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n) (description : ℕ → ℕ) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst h
    let spec := augmentedExteriorSpec w n t s
    let N := nativeLayout C (rectangle C checker processor src n R).circuitBase
    let links := 2 * (consumerLayout C N.consumers).count + processorCount (w + 1) n t * (n / 8)
    let free := augFreeSiteCount r (w + 1) n t s.pc C.size
    ∀ (hcap : (rectangle C checker processor src n R).checkerCount +
        processorCount (w + 1) n t ≤ R)
      {wc sz high low degree : ℕ} (ν : Param (n * 2) sz n →₀ ℕ)
      (hhigh : 2 ≤ high) (hdeg : 2 ≤ degree),
      Fits wc operandBound →
      Fits wc (NativeVerifier.space sz n (2 * n - 1) R + R * (2 * n - 1) + R +
        6 * ((2 * n - 1) + 1) + sz + 2 * n + 2) →
      (∀ a, Fits wc (ν a)) →
      ∀ (clock : ℕ), pathTicks wc sz n (2 * n - 1) R (links + free) ≤ clock →
      ∀ (adviceC : List (Fin (2 ^ (wc + 1)) × Fin (2 ^ wc))),
      (∀ e ∈ adviceC, e.1.val < 2 ^ wc) →
      ∀ (cap : adviceC.length + clock ≤ 2 ^ (high + low)),
      let F := augmentedFreeDiagramComputable emit addr sel cmp family alu w n t p s adviceV dst
        ht1 h checker processor src R hn hh hp description hcap
      Probe.adviceMemory adviceC =
        (start wc sz n (2 * n - 1) R (links + free) 0
          (freeDiagramInput wc (2 * n - 1) F ν)).mem →
      ∀ (cmpC : RowAdjacency.Family) (controlC : PublicControl.Family)
        (aluC : ExactArithmetic.Family),
      let Dg := verifierDiagram spec hn hh hp
        (augmentedReadOutputIndex r (w + 1) n t) (augmentedReadOutputIndex_injective r (w + 1) n t)
        description hcap
      ((wiringRecords sz (diagramWords Dg) ν).card : R₀) =
        (freeCoefficientClock (R := R₀) F ν hhigh hdeg clock adviceC cap
          cmpC controlC aluC).value := by
  intro C spec N links free hcap wc sz high low degree ν hhigh hdeg hop hf hq clock ht
    adviceC ha cap F hmem cmpC controlC aluC Dg
  let F₀ := augmentedFreeDiagram emit addr sel cmp family alu w n t p s adviceV dst h
    checker processor src R hn hh hp description hcap
  let σ : Fin free ≃ Fin (Fintype.card (spec.Site (_ + C.size))) :=
    (augmentedSiteEquiv w n t s C.size ht1).trans (Fintype.equivFin _)
  have hcard : (wiringRecords sz F.word ν).card = (wiringRecords sz F₀.word ν).card := by
    refine card_wiringRecords_freeDiagram_eq_of_reindex F₀ F σ rfl (fun i => ?_) sz ν
    change rectangleExteriorSites spec (by omega) hh description _
        (augmentedSiteEquiv w n t s C.size ht1 i) =
      rectangleExteriorSites spec (by omega) hh description _
        ((Fintype.equivFin _).symm ((Fintype.equivFin _)
          (augmentedSiteEquiv w n t s C.size ht1 i)))
    rw [Equiv.symm_apply_apply]
  have hrec0 := card_wiringRecords_freeWord F₀ ν
  rw [← free_coeff_cast_eq_coefficientClock (R := R₀) F ν (by omega) hhigh hdeg hop hf hq
    clock ht adviceC ha cap hmem cmpC controlC aluC, wiringPolynomial,
    coeff_contraction_eq_card_records, Int.cast_natCast,
    hcard, hrec0]
  rfl

end ComputableSites

/-! ### Section 3: Closed-form O(1) evaluators and polynomial-time proofs -/

section Evaluators

/-- `Nat.sqrt` is polynomial-time on binary naturals via `dagLocate` on `x ↦ x * x`. -/
theorem natSqrt_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => (f x).sqrt) encIn encNat := by
  have hloc := dagLocate_polyTime (S := fun (_ : Unit) (t : ℕ) => t * t)
    (const (encOut := encUnit) ()) (binary_add' hf (const 1)) hf
    (binary_mul' (snd encUnit encNat) (snd encUnit encNat))
  refine hloc.of_enc_eq fun x => ?_
  apply congrArg encNat
  obtain ⟨-, -, hlo, hhi⟩ := Cslib.Algorithms.Lean.lowerBound_bracket (fun t => t * t ≤ f x)
    (Nat.zero_le (f x + 1 - 1)) (Nat.zero_le _) (by rw [Nat.add_sub_cancel]; nlinarith)
  exact (Nat.eq_sqrt.mpr ⟨hlo, lt_of_not_ge hhi⟩).symm

/-- `Nat.clog 2` in binary from binary `ℕ`. -/
theorem binary_clog_two' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => Nat.clog 2 (f x)) encIn encNat :=
  unary_to_binary.comp (Turing.MultiTapeTM.ComputableInPolyTime.binary_clog_two.comp hf)

/-- `Jobs.headerWidth` is polynomial-time on binary `n`. -/
theorem headerWidth_polyTime {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ}
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => Jobs.headerWidth (n x)) encIn encNat :=
  binary_clog_two' (binary_add' (natSqrt_polyTime hn) (const 1))

/-- Exact O(1) formula for `(processorSlotPrefix program n).length`. -/
def processorSlotPrefixLen (program : Desc) (n : ℕ) : ℕ :=
  (Encoding.delimit (eDesc program)).length +
    2 * (2 * Jobs.headerWidth n + 2 * n.sqrt + 2 * (n / 8) + 3)

private theorem length_doubled (xs : List Bool) :
    (Turing.MultiTapeTM.doubled xs).length = 2 * xs.length := by
  have h := Encoding.length_delimit xs
  rw [Turing.MultiTapeTM.delimit_eq_doubled, List.length_append, List.length_singleton] at h
  exact Nat.add_right_cancel h

private theorem getElem?_doubled (xs : List Bool) (i : ℕ) :
    (Turing.MultiTapeTM.doubled xs)[i]? =
      if i / 2 < xs.length then
        if i % 2 = 0 then some true else xs[i / 2]?
      else none := by
  induction xs generalizing i with
  | nil => simp [Turing.MultiTapeTM.doubled]
  | cons a xs ih =>
    cases i with
    | zero => simp [Turing.MultiTapeTM.doubled]
    | succ i' =>
      cases i' with
      | zero => simp [Turing.MultiTapeTM.doubled]
      | succ i'' =>
        have hdiv : (i'' + 2) / 2 = i'' / 2 + 1 := by omega
        have hmod : (i'' + 2) % 2 = i'' % 2 := by omega
        change (true :: a :: Turing.MultiTapeTM.doubled xs)[i'' + 2]? = _
        simp only [List.getElem?_cons_succ, List.length_cons, hdiv, hmod,
          Nat.add_lt_add_iff_right]
        exact ih i''

private theorem getElem?_delimit_replicate (m i : ℕ) :
    (Encoding.delimit (List.replicate m true))[i]? =
      if i < 2 * m then some true
      else if i = 2 * m then some false
      else none := by
  rw [Turing.MultiTapeTM.delimit_eq_doubled]
  by_cases h : i < 2 * m
  · rw [ite_eq_left h,
      List.getElem?_append_left (by rw [length_doubled, List.length_replicate]; omega),
      getElem?_doubled, List.length_replicate, ite_eq_left (by omega)]
    split_ifs
    · rfl
    · simp [show i / 2 < m by omega]
  · rw [ite_eq_right h,
      List.getElem?_append_right (by rw [length_doubled, List.length_replicate]; omega),
      length_doubled, List.length_replicate]
    by_cases he : i = 2 * m
    · simp [he]
    · rw [ite_eq_right he]
      have hge : 1 ≤ i - 2 * m := by omega
      exact List.getElem?_eq_none hge

private theorem length_delimit_replicate (m : ℕ) :
    (Encoding.delimit (List.replicate m true)).length = 2 * m + 1 := by
  rw [Encoding.length_delimit, List.length_replicate]

theorem processorSlotPrefixLen_eq (program : Desc) (n : ℕ) :
    processorSlotPrefixLen program n = (processorSlotPrefix program n).length := by
  unfold processorSlotPrefixLen processorSlotPrefix processorChunkInput
  rw [List.length_append, length_doubled]
  simp only [eChunkInput_apply, length_encProd, encUnary_apply, List.length_replicate,
    encBits_apply, List.length_nil]
  omega

/-- Closed-form bit lookup for `eChunkInput (processorChunkInput n [])` at index `j`. -/
def chunkInputPrefixBit (n j : ℕ) : Bool :=
  let a := 2 * Jobs.headerWidth n + 1
  let b := 2 * n.sqrt + 1
  let c := 2 * (n / 8) + 1
  if j < a then decide (j + 1 < a)
  else if j < a + b then decide (j - a + 1 < b)
  else if j < a + b + c then decide (j - (a + b) + 1 < c)
  else false

theorem chunkInputPrefixBit_eq (n j : ℕ) :
    chunkInputPrefixBit n j = (eChunkInput (processorChunkInput n []))[j]?.getD false := by
  unfold chunkInputPrefixBit processorChunkInput
  have h1 : eChunkInput ⟨Jobs.headerWidth n, n.sqrt, n / 8, []⟩ =
      Encoding.delimit (List.replicate (Jobs.headerWidth n) true) ++
        (Encoding.delimit (List.replicate n.sqrt true) ++
          Encoding.delimit (List.replicate (n / 8) true)) := by
    simp [eChunkInput_apply, encProd_apply, encUnary_apply, encBits_apply]
  rw [h1]
  set a := 2 * Jobs.headerWidth n + 1
  set b := 2 * n.sqrt + 1
  set c := 2 * (n / 8) + 1
  have ha : (Encoding.delimit (List.replicate (Jobs.headerWidth n) true)).length = a :=
    length_delimit_replicate _
  have hb : (Encoding.delimit (List.replicate n.sqrt true)).length = b :=
    length_delimit_replicate _
  have hc : (Encoding.delimit (List.replicate (n / 8) true)).length = c :=
    length_delimit_replicate _
  by_cases hj1 : j < a
  · rw [ite_eq_left hj1, List.getElem?_append_left (by omega), getElem?_delimit_replicate]
    split_ifs <;> simp_all <;> omega
  · rw [ite_eq_right hj1, List.getElem?_append_right (by omega), ha]
    by_cases hj2 : j < a + b
    · rw [ite_eq_left hj2, List.getElem?_append_left (by omega), getElem?_delimit_replicate]
      split_ifs <;> simp_all <;> omega
    · rw [ite_eq_right hj2, List.getElem?_append_right (by omega), hb,
        show j - a - b = j - (a + b) by omega, getElem?_delimit_replicate]
      by_cases hj3 : j < a + b + c
      · rw [ite_eq_left hj3]
        split_ifs <;> simp_all <;> omega
      · rw [ite_eq_right hj3]
        have h1' : ¬ (j - (a + b) < 2 * (n / 8)) := by omega
        have h2' : ¬ (j - (a + b) = 2 * (n / 8)) := by omega
        rw [ite_eq_right h1', ite_eq_right h2']
        rfl

/-- Closed-form bit lookup for `(processorSlotPrefix program n)[col]?.getD false`. -/
def processorSlotPrefixBit (program : Desc) (n col : ℕ) : Bool :=
  let hdr := Encoding.delimit (eDesc program)
  let cLen := 2 * Jobs.headerWidth n + 2 * n.sqrt + 2 * (n / 8) + 3
  if col < hdr.length then hdr.getD col false
  else
    let off := col - hdr.length
    if off / 2 < cLen then
      if off % 2 = 0 then true else chunkInputPrefixBit n (off / 2)
    else false

theorem processorSlotPrefixBit_eq (program : Desc) (n col : ℕ) :
    processorSlotPrefixBit program n col =
      (processorSlotPrefix program n)[col]?.getD false := by
  unfold processorSlotPrefixBit processorSlotPrefix
  set hdr := Encoding.delimit (eDesc program)
  have hcLen : (eChunkInput (processorChunkInput n [])).length =
      2 * Jobs.headerWidth n + 2 * n.sqrt + 2 * (n / 8) + 3 := by
    simp [processorChunkInput, eChunkInput_apply, encUnary_apply, encBits_apply]
    omega
  by_cases h1 : col < hdr.length
  · rw [ite_eq_left h1, List.getElem?_append_left h1, List.getD_eq_getElem?_getD]
  · rw [ite_eq_right h1, List.getElem?_append_right (by omega), getElem?_doubled, hcLen]
    dsimp only
    split_ifs with h2 h3
    · rfl
    · exact chunkInputPrefixBit_eq n _
    · rfl

/-- Closed-form literal bit for a processor row of `rectangleDiagram` at column `col`. -/
def processorRowLiteral (program : Desc) (n col : ℕ) : Bool :=
  let preLen := processorSlotPrefixLen program n
  if col < preLen then processorSlotPrefixBit program n col
  else if col < preLen + 2 * (n / 8) then decide ((col - preLen) % 2 = 0)
  else false

private theorem getElem?_doubled_const_false (m i : ℕ) :
    (Turing.MultiTapeTM.doubled (List.replicate m false))[i]? =
      if i < 2 * m then some (decide (i % 2 = 0)) else none := by
  rw [getElem?_doubled, List.length_replicate]
  by_cases h : i < 2 * m
  · have hdiv : i / 2 < m := by omega
    rw [ite_eq_left h, ite_eq_left hdiv]
    by_cases he : i % 2 = 0
    · simp [he]
    · simp [he, hdiv]
  · have hdiv : ¬ i / 2 < m := by omega
    rw [ite_eq_right h, ite_eq_right hdiv]

theorem processorRowLiteral_eq (program : Desc) (n col : ℕ) :
    processorRowLiteral program n col =
      (((processorSlots program n).map (Sum.elim id fun _ => false))[col]?).getD false := by
  unfold processorRowLiteral
  rw [processorSlotPrefixLen_eq]
  unfold processorSlots
  set pre := processorSlotPrefix program n
  let fl : Bool ⊕ Fin (n / 8) := Sum.inl false
  have hmap : ((pre.map (Sum.inl : Bool → Bool ⊕ Fin (n / 8)) ++
      dataSlots (List.ofFn (id : Fin (n / 8) → Fin (n / 8))) ++ [fl]) ++
      List.replicate (n - (pre.map (Sum.inl : Bool → Bool ⊕ Fin (n / 8)) ++
        dataSlots (List.ofFn (id : Fin (n / 8) → Fin (n / 8))) ++ [fl]).length)
        fl).map (Sum.elim id fun _ => false) =
      pre ++ Turing.MultiTapeTM.doubled (List.replicate (n / 8) false) ++
        (false :: List.replicate (n - (pre.length + 2 * (n / 8) + 1)) false) := by
    have hds : (dataSlots (List.ofFn (id : Fin (n / 8) → Fin (n / 8)))).map
        (Sum.elim id fun _ => false) =
        Turing.MultiTapeTM.doubled (List.replicate (n / 8) false) := by
      rw [map_dataSlots, List.map_ofFn]
      congr 1
      apply List.ext_getElem (by simp)
      intro i hi _
      simp
    have hlen : (pre.map (Sum.inl : Bool → Bool ⊕ Fin (n / 8)) ++
        dataSlots (List.ofFn (id : Fin (n / 8) → Fin (n / 8))) ++ [fl]).length =
        pre.length + 2 * (n / 8) + 1 := by
      simp [dataSlots_length]; omega
    have hpre :
        (pre.map (Sum.inl : Bool → Bool ⊕ Fin (n / 8))).map (Sum.elim id fun _ => false) =
          pre := by
      simp [List.map_map, Function.comp_def]
    rw [List.map_append, List.map_append, List.map_append, hpre, hds, hlen]
    simp only [fl, List.map_cons, List.map_nil, Sum.elim_inl, id_eq, List.map_replicate,
      List.append_assoc]
    rfl
  rw [hmap]
  by_cases h1 : col < pre.length
  · rw [ite_eq_left h1, processorSlotPrefixBit_eq, List.append_assoc,
      List.getElem?_append_left h1]
  · rw [ite_eq_right h1, List.append_assoc, List.getElem?_append_right (by omega)]
    by_cases h2 : col < pre.length + 2 * (n / 8)
    · rw [ite_eq_left h2,
        List.getElem?_append_left (by rw [length_doubled, List.length_replicate]; omega),
        getElem?_doubled_const_false, ite_eq_left (by omega)]
      rfl
    · rw [ite_eq_right h2, List.getElem?_append_right
        (by rw [length_doubled, List.length_replicate]; omega)]
      cases hidx : col - pre.length -
          (Turing.MultiTapeTM.doubled (List.replicate (n / 8) false)).length with
      | zero => rfl
      | succ k =>
        simp only [List.getElem?_cons_succ, List.getElem?_replicate]
        split_ifs <;> rfl

/-- O(1) evaluator for `processorSlotAddress program n i`. -/
def processorSlotAddrFast (program : Desc) (n idx : ℕ) : ℕ :=
  processorSlotPrefixLen program n + 2 * idx + 1

theorem processorSlotAddrFast_eq (program : Desc) (n : ℕ) (i : Fin (n / 8)) :
    processorSlotAddrFast program n i.val = processorSlotAddress program n i := by
  unfold processorSlotAddrFast processorSlotAddress
  rw [processorSlotPrefixLen_eq]

theorem chunkInputPrefixBit_polyTime {γ : Type} {encIn : γ ↪ List Bool} {n j : γ → ℕ}
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (hj : Turing.MultiTapeTM.ComputableInPolyTime j encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => chunkInputPrefixBit (n x) (j x))
      encIn encBool := by
  unfold chunkInputPrefixBit
  have ha := binary_add' (binary_mul' (const 2) (headerWidth_polyTime hn)) (const 1)
  have hb := binary_add' (binary_mul' (const 2) (natSqrt_polyTime hn)) (const 1)
  have hc := binary_add' (binary_mul' (const 2) (binary_div' hn (const 8))) (const 1)
  have hab := binary_add' ha hb
  have habc := binary_add' hab hc
  exact ite_decide (binary_lt' hj ha) (binary_lt' (binary_add' hj (const 1)) ha)
    (ite_decide (binary_lt' hj hab)
      (binary_lt' (binary_add' (binary_sub' hj ha) (const 1)) hb)
      (ite_decide (binary_lt' hj habc)
        (binary_lt' (binary_add' (binary_sub' hj hab) (const 1)) hc)
        (const false)))

/-- Polynomial-time dynamic bit-list indexing `(l x).getD (idx x) d` for `encBits` lists. -/
theorem bitsGetD_polyTime (d : Bool) {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List Bool} {idx : γ → ℕ}
    (hl : Turing.MultiTapeTM.ComputableInPolyTime l encIn encBits)
    (hidx : Turing.MultiTapeTM.ComputableInPolyTime idx encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => (l x).getD (idx x) d) encIn encBool := by
  exact listGetD_binary (encA := encBool) (encL := encBits) d hl hidx

/-- Dynamic-header version of `processorSlotPrefixLen`. -/
def processorSlotPrefixLenBits (hdrLen n : ℕ) : ℕ :=
  hdrLen + 2 * (2 * Jobs.headerWidth n + 2 * n.sqrt + 2 * (n / 8) + 3)

theorem processorSlotPrefixLenBits_eq (program : Desc) (n : ℕ) :
    processorSlotPrefixLenBits (Encoding.delimit (eDesc program)).length n =
      processorSlotPrefixLen program n := by
  rfl

theorem processorSlotPrefixLenBits_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {hdrLen n : γ → ℕ}
    (hhdr : Turing.MultiTapeTM.ComputableInPolyTime hdrLen encIn encNat)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => processorSlotPrefixLenBits (hdrLen x) (n x)) encIn encNat := by
  unfold processorSlotPrefixLenBits
  exact binary_add' hhdr (binary_mul' (const 2)
    (binary_add' (binary_add' (binary_add'
      (binary_mul' (const 2) (headerWidth_polyTime hn))
      (binary_mul' (const 2) (natSqrt_polyTime hn)))
      (binary_mul' (const 2) (binary_div' hn (const 8)))) (const 3)))

theorem processorSlotPrefixLen_polyTime (program : Desc) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => processorSlotPrefixLen program (n x))
      encIn encNat :=
  processorSlotPrefixLenBits_polyTime
    (const (Encoding.delimit (eDesc program)).length) hn

/-- Dynamic-header version of `processorSlotPrefixBit`. -/
def processorSlotPrefixBitBits (hdr : List Bool) (n col : ℕ) : Bool :=
  let cLen := 2 * Jobs.headerWidth n + 2 * n.sqrt + 2 * (n / 8) + 3
  if col < hdr.length then hdr.getD col false
  else
    let off := col - hdr.length
    if off / 2 < cLen then
      if off % 2 = 0 then true else chunkInputPrefixBit n (off / 2)
    else false

theorem processorSlotPrefixBitBits_eq (program : Desc) (n col : ℕ) :
    processorSlotPrefixBitBits (Encoding.delimit (eDesc program)) n col =
      processorSlotPrefixBit program n col := by
  rfl

theorem processorSlotPrefixBitBits_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {hdr : γ → List Bool} {n col : γ → ℕ}
    (hhdr : Turing.MultiTapeTM.ComputableInPolyTime hdr encIn encBits)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (hcol : Turing.MultiTapeTM.ComputableInPolyTime col encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => processorSlotPrefixBitBits (hdr x) (n x) (col x)) encIn encBool := by
  unfold processorSlotPrefixBitBits
  have hhdrLen : Turing.MultiTapeTM.ComputableInPolyTime (fun x => (hdr x).length) encIn encNat :=
    unary_to_binary.comp (length_bits.comp hhdr)
  have hcLen := binary_add' (binary_add' (binary_add'
    (binary_mul' (const 2) (headerWidth_polyTime hn))
    (binary_mul' (const 2) (natSqrt_polyTime hn)))
    (binary_mul' (const 2) (binary_div' hn (const 8)))) (const 3)
  have hoff := binary_sub' hcol hhdrLen
  have hdiv := binary_div' hoff (const 2)
  exact ite_decide (binary_lt' hcol hhdrLen)
    (bitsGetD_polyTime false hhdr hcol)
    (ite_decide (binary_lt' hdiv hcLen)
      (ite_decide (binary_beq' (binary_mod' hoff (const 2)) (const 0)) (const true)
        (chunkInputPrefixBit_polyTime hn hdiv))
      (const false))

theorem processorSlotPrefixBit_polyTime (program : Desc) {γ : Type} {encIn : γ ↪ List Bool}
    {n col : γ → ℕ} (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (hcol : Turing.MultiTapeTM.ComputableInPolyTime col encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => processorSlotPrefixBit program (n x) (col x))
      encIn encBool :=
  processorSlotPrefixBitBits_polyTime
    (const (Encoding.delimit (eDesc program))) hn hcol

/-- Dynamic-header version of `processorRowLiteral`. -/
def processorRowLiteralBits (hdr : List Bool) (n col : ℕ) : Bool :=
  let preLen := processorSlotPrefixLenBits hdr.length n
  if col < preLen then processorSlotPrefixBitBits hdr n col
  else if col < preLen + 2 * (n / 8) then decide ((col - preLen) % 2 = 0)
  else false

theorem processorRowLiteralBits_eq (program : Desc) (n col : ℕ) :
    processorRowLiteralBits (Encoding.delimit (eDesc program)) n col =
      processorRowLiteral program n col := by
  rfl

theorem processorRowLiteralBits_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {hdr : γ → List Bool} {n col : γ → ℕ}
    (hhdr : Turing.MultiTapeTM.ComputableInPolyTime hdr encIn encBits)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (hcol : Turing.MultiTapeTM.ComputableInPolyTime col encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => processorRowLiteralBits (hdr x) (n x) (col x)) encIn encBool := by
  unfold processorRowLiteralBits
  have hhdrLen : Turing.MultiTapeTM.ComputableInPolyTime (fun x => (hdr x).length) encIn encNat :=
    unary_to_binary.comp (length_bits.comp hhdr)
  have hpre := processorSlotPrefixLenBits_polyTime hhdrLen hn
  have hlim := binary_add' hpre (binary_mul' (const 2) (binary_div' hn (const 8)))
  exact ite_decide (binary_lt' hcol hpre) (processorSlotPrefixBitBits_polyTime hhdr hn hcol)
    (ite_decide (binary_lt' hcol hlim)
      (binary_beq' (binary_mod' (binary_sub' hcol hpre) (const 2)) (const 0))
      (const false))

theorem processorRowLiteral_polyTime (program : Desc) {γ : Type} {encIn : γ ↪ List Bool}
    {n col : γ → ℕ} (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (hcol : Turing.MultiTapeTM.ComputableInPolyTime col encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => processorRowLiteral program (n x) (col x))
      encIn encBool :=
  processorRowLiteralBits_polyTime
    (const (Encoding.delimit (eDesc program))) hn hcol

/-- Dynamic-header version of `processorSlotAddrFast`. -/
def processorSlotAddrFastBits (hdrLen n idx : ℕ) : ℕ :=
  processorSlotPrefixLenBits hdrLen n + 2 * idx + 1

theorem processorSlotAddrFastBits_eq (program : Desc) (n idx : ℕ) :
    processorSlotAddrFastBits (Encoding.delimit (eDesc program)).length n idx =
      processorSlotAddrFast program n idx := by
  rfl

theorem processorSlotAddrFastBits_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {hdrLen n idx : γ → ℕ}
    (hhdr : Turing.MultiTapeTM.ComputableInPolyTime hdrLen encIn encNat)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (hidx : Turing.MultiTapeTM.ComputableInPolyTime idx encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => processorSlotAddrFastBits (hdrLen x) (n x) (idx x)) encIn encNat :=
  binary_add' (binary_add' (processorSlotPrefixLenBits_polyTime hhdr hn)
    (binary_mul' (const 2) hidx)) (const 1)

theorem processorSlotAddrFast_polyTime (program : Desc) {γ : Type} {encIn : γ ↪ List Bool}
    {n idx : γ → ℕ} (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (hidx : Turing.MultiTapeTM.ComputableInPolyTime idx encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => processorSlotAddrFast program (n x) (idx x))
      encIn encNat :=
  processorSlotAddrFastBits_polyTime
    (const (Encoding.delimit (eDesc program)).length) hn hidx

/-- The 42-word initial row `[status=0, pc=0, reg0, ..., reg39]` of the auxiliary writer clock. -/
def writerStartRow (r W n t : ℕ) : List ℕ :=
  let src := commandSource r W t 0
  let inp := writerInput r W t
  let base := writerBase r W t
  let stride := outputWidth W
  let hw := Jobs.headerWidth n
  let sq := n.sqrt
  let q := n / 8
  let bits := StreamPipeline.bitCount W n t
  [0, 0,
   src, inp, t, stride, 0, 1, 0, 0, 0, 0, 0, 0,
   base, base + q, q, 1 + hw + sq, hw, 0, 0, 0, 0, 1, 0, 0,
   0, 0, sq, 0, 0, 2, 3,
   inp, t, 1, 0,
   base, bits, 1, 0, 0]

theorem writerStartRow_length (r W n t : ℕ) : (writerStartRow r W n t).length = 42 := rfl

theorem writerStartRow_getElem (r W n t : ℕ) (c : Fin 42) :
    (writerStartRow r W n t).getD c.val 0 =
      (columnAt c).observe (some (.next (writerInitial r W n t))) := by
  rcases c with ⟨c, hc⟩
  interval_cases c <;> rfl

theorem writerStartRow_polyTime (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {W n t : γ → ℕ} (hW : Turing.MultiTapeTM.ComputableInPolyTime W encIn encNat)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (ht : Turing.MultiTapeTM.ComputableInPolyTime t encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => writerStartRow r (W x) (n x) (t x))
      encIn (encList encNat) := by
  unfold writerStartRow writerBase writerInput commandSource outputWidth probeWidth
    StreamPipeline.bitCount processorCount
  have h1 := const (α := γ) (encIn := encIn) (encOut := encNat) 1
  have h0 := const (α := γ) (encIn := encIn) (encOut := encNat) 0
  have h2 := const (α := γ) (encIn := encIn) (encOut := encNat) 2
  have h3 := const (α := γ) (encIn := encIn) (encOut := encNat) 3
  have hprobe := binary_add' (binary_add' (binary_add' hW h1) hW) h1
  have hsrc := binary_add' h0 (binary_add' (binary_mul' ht (const ((r + 2) * 1))) hprobe)
  have hstr := binary_add' hprobe h3
  have hinp := binary_add' hsrc (binary_mul' ht hstr)
  have hbase := binary_add' hinp (binary_mul' h2 ht)
  have hhw := headerWidth_polyTime hn
  have hsq := natSqrt_polyTime hn
  have hq := binary_div' hn (const 8)
  have hbq := binary_add' hbase hq
  have hrec := binary_add' (binary_add' h1 hhw) hsq
  have hbits := binary_mul' (binary_div' (binary_add' (binary_mul'
    (binary_mul' h2 (binary_add' hW h1)) ht) hq) hq) hq
  exact cons' h0 (cons' h0 (cons' hsrc (cons' hinp (cons' ht (cons' hstr
    (cons' h0 (cons' h1 (cons' h0 (cons' h0 (cons' h0 (cons' h0 (cons' h0 (cons' h0
    (cons' hbase (cons' hbq (cons' hq (cons' hrec (cons' hhw (cons' h0 (cons' h0
    (cons' h0 (cons' h0 (cons' h1 (cons' h0 (cons' h0
    (cons' h0 (cons' h0 (cons' hsq (cons' h0 (cons' h0 (cons' h2 (cons' h3
    (cons' hinp (cons' ht (cons' h1 (cons' h0
    (cons' hbase (cons' hbits (cons' h1 (cons' h0 (cons' h0
      (const (encOut := encList encNat) []))))))))))))))))))))))))))))))))))))))))))

/-- Pointwise evaluator for `clockInputPins S T (initialRow k s)` at index `i`, taking the
`r + 2`-element start row `[1, s.pc, s.regs 0, ...]`. -/
def evalClockInputPin (r k T : ℕ) (startRow : List ℕ) (i : ℕ) : Option Bool :=
  let rowW := (r + 2) * k
  if i < rowW then
    some ((startRow.getD (i / k) 0).testBit (i % k))
  else if i < (T + 1) * rowW then
    let off := i - rowW
    let j := off / rowW
    let rem := off % rowW
    let c := rem / k
    let b := rem % k
    if j + 1 = T ∧ c < 2 then some (decide (b = 0)) else none
  else none

theorem evalClockInputPin_eq {r k S T : ℕ} (hk : 1 ≤ k) (s : Registers r)
    (startRow : List ℕ) (hstart : ∀ c : Fin (r + 2),
      startRow.getD c.val 0 = (columnAt c).observe (some (.next s)))
    (i : Fin (clockWidth (rowWidth r k) S T)) :
    evalClockInputPin r k T startRow i.val =
      clockInputPins S T (initialRow k s) i := by
  let rowW := (r + 2) * k
  have hrowW : rowWidth r k = rowW := rfl
  unfold evalClockInputPin clockInputPins
  induction i using Fin.addCases with
  | left i1 =>
    rw [Fin.append_left]
    induction i1 using Fin.addCases with
    | left i0 =>
      rw [Fin.append_left]
      have hlt : i0.val < (r + 2) * k := i0.isLt
      simp only [Fin.val_castAdd, hlt, ↓reduceIte]
      rw [packedRow, BitString.blocksEquiv_symm_apply, equivFin_symm_apply_testBit]
      let c := (finProdFinEquiv.symm i0).1
      let b := (finProdFinEquiv.symm i0).2
      change some ((startRow.getD c.val 0).testBit b.val) =
        some (((initialRow k s) (columnAt c)).val.testBit b.val)
      rw [hstart c]
      simp [initialRow, Nat.testBit_mod_two_pow, b.isLt]
    | right i1 =>
      rw [Fin.append_right]
      have hi1Lt : i1.val < T * rowW := i1.isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd, hrowW]
      rw [ite_eq_right (by omega), ite_eq_left (by rw [Nat.add_mul, Nat.one_mul]; omega),
        Nat.add_sub_cancel_left, haltRowPins_eq hk]
  | right i2 =>
    rw [Fin.append_right]
    have hval :
        (Fin.natAdd (rowWidth r k + T * rowWidth r k) i2).val = (T + 1) * rowW + i2.val := by
      simp only [Fin.val_natAdd, hrowW]; ring
    rw [hval, ite_eq_right (by rw [Nat.add_mul, Nat.one_mul]; omega),
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]

/-- Pointwise evaluator for `(augmentedExteriorSpec w n t s).input`. -/
def evalAugInputPin (r W n t pc : ℕ) (origStartRow : List ℕ) (i : ℕ) : Option Bool :=
  let k1 := busWidth r W pc t
  let u := writerTicks W n t
  let k2 := busWidth 40 W 0 u
  let w1 := clockWidth (rowWidth r k1) (W + 1) t
  let w2 := clockWidth (rowWidth 40 k2) (W + 1) u
  if i < w1 then evalClockInputPin r k1 t origStartRow i
  else if i < w1 + w2 then evalClockInputPin 40 k2 u (writerStartRow r W n t) (i - w1)
  else none

theorem evalAugInputPin_eq {r : ℕ} (w n t : ℕ) (s : Registers r)
    (origStartRow : List ℕ) (hstart : ∀ c : Fin (r + 2),
      origStartRow.getD c.val 0 = (columnAt c).observe (some (.next s)))
    (i : Fin ((clockWidth (rowWidth r (busWidth r (w + 1) s.pc t)) ((w + 1) + 1) t +
      clockWidth (rowWidth 40 (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t))) ((w + 1) + 1)
        (writerTicks (w + 1) n t)) + StreamPipeline.bitCount (w + 1) n t)) :
    evalAugInputPin r (w + 1) n t s.pc origStartRow i.val =
      (augmentedExteriorSpec w n t s).input i := by
  have hk1 : 1 ≤ busWidth r (w + 1) s.pc t := by unfold busWidth; omega
  have hk2 : 1 ≤ busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t) := by unfold busWidth; omega
  unfold evalAugInputPin augmentedExteriorSpec
  dsimp only
  induction i using Fin.addCases with
  | left i1 =>
    rw [Fin.append_left]
    induction i1 using Fin.addCases with
    | left i0 =>
      rw [Fin.append_left]
      simp only [Fin.val_castAdd, i0.isLt, ↓reduceIte]
      exact evalClockInputPin_eq hk1 s origStartRow hstart i0
    | right i0 =>
      rw [Fin.append_right]
      simp only [Fin.val_castAdd, Fin.val_natAdd]
      rw [ite_eq_right (by omega), ite_eq_left (Nat.add_lt_add_left i0.isLt _),
        Nat.add_sub_cancel_left]
      exact evalClockInputPin_eq hk2 (writerInitial r (w + 1) n t)
        (writerStartRow r (w + 1) n t) (writerStartRow_getElem r (w + 1) n t) i0
  | right i0 =>
    rw [Fin.append_right]
    simp only [Fin.val_natAdd]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Pointwise evaluator for `(augmentedExteriorSpec w n t s).output`. -/
def evalAugOutputPin (r W n t j : ℕ) : Option Bool :=
  let o1 := t * ((r + 2) * 1)
  let f1 := t * outputWidth W
  let u := writerTicks W n t
  let o2 := u * ((40 + 2) * 1)
  let f2 := u * outputWidth W
  let b := StreamPipeline.bitCount W n t
  if j < o1 then some true
  else if j < o1 + f1 then none
  else if j < o1 + f1 + 1 then some true
  else if j < (o1 + f1 + 1) + o2 then some true
  else if j < (o1 + f1 + 1) + (o2 + f2) then none
  else if j < ((o1 + f1 + 1) + (o2 + f2)) + b then some false
  else some true

theorem evalAugOutputPin_eq {r : ℕ} (w n t : ℕ) (s : Registers r)
    (j : Fin ((((t * ((r + 2) * 1) + t * outputWidth (w + 1) + 1) +
      (writerTicks (w + 1) n t * ((40 + 2) * 1) +
        writerTicks (w + 1) n t * outputWidth (w + 1))) +
      StreamPipeline.bitCount (w + 1) n t) + 1)) :
    evalAugOutputPin r (w + 1) n t j.val = (augmentedExteriorSpec w n t s).output j := by
  unfold evalAugOutputPin augmentedExteriorSpec
  dsimp only
  induction j using Fin.addCases
  case' left i => induction i using Fin.addCases
  case' left.left i => induction i using Fin.addCases
  case' left.left.left i => induction i using Fin.addCases
  case' left.left.left.left i => induction i using Fin.addCases
  case' left.left.right i => induction i using Fin.addCases
  all_goals
    rename_i pos
    have := pos.isLt
    simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
    split_ifs <;> first | rfl | omega

private theorem binary_testBit_bin {γ : Type} {encIn : γ ↪ List Bool} {v i : γ → ℕ}
    (hv : Turing.MultiTapeTM.ComputableInPolyTime v encIn encNat)
    (hi : Turing.MultiTapeTM.ComputableInPolyTime i encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => (v x).testBit (i x)) encIn encBool :=
  (binary_beq' (binary_and' (binary_shiftRight' hv hi) (const 1)) (const 1)).of_enc_eq fun x => by
    apply congrArg encBool
    simp [Nat.testBit]

/-- Polynomial-time `evalClockInputPin`. -/
theorem evalClockInputPin_polyTime (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {k T i : γ → ℕ} {startRow : γ → List ℕ}
    (hk : Turing.MultiTapeTM.ComputableInPolyTime k encIn encNat)
    (hT : Turing.MultiTapeTM.ComputableInPolyTime T encIn encNat)
    (hstart : Turing.MultiTapeTM.ComputableInPolyTime startRow encIn (encList encNat))
    (hi : Turing.MultiTapeTM.ComputableInPolyTime i encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => evalClockInputPin r (k x) (T x) (startRow x) (i x))
      encIn (encOption encBool) := by
  unfold evalClockInputPin
  have hrowW := binary_mul' (const (r + 2)) hk
  have hT1 := binary_mul' (binary_add' hT (const 1)) hrowW
  have hword := listGetD_binary (encA := encNat) (encL := encList encNat) 0 hstart
    (binary_div' hi hk)
  have hbit := binary_testBit_bin hword (binary_mod' hi hk)
  have hoff := binary_sub' hi hrowW
  have hj := binary_div' hoff hrowW
  have hrem := binary_mod' hoff hrowW
  have hc := binary_div' hrem hk
  have hb := binary_mod' hrem hk
  have hcond := bool_and' (binary_beq' (binary_add' hj (const 1)) hT) (binary_lt' hc (const 2))
  have hbr2 := hcond.ite ((optionSome encBool).comp (binary_beq' hb (const 0)))
    (const (encOut := encOption encBool) none)
  exact (ite_decide (binary_lt' hi hrowW) ((optionSome encBool).comp hbit)
    (ite_decide (binary_lt' hi hT1) hbr2 (const (encOut := encOption encBool) none))).of_enc_eq
    fun x => by
      apply congrArg (encOption encBool)
      dsimp only [Function.comp_apply]
      by_cases h1 : i x < (r + 2) * k x
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i x < (T x + 1) * ((r + 2) * k x)
        · simp only [h2, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          by_cases h0 : (i x - (r + 2) * k x) % k x = 0
          · simp [h0]
          · have hbeq : ((i x - (r + 2) * k x) % k x == 0) = false := beq_false_of_ne h0
            simp [h0, hbeq]
        · simp [h2]

theorem evalAugInputPin_polyTime (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {w n t pc i : γ → ℕ} {origStartRow : γ → List ℕ}
    (hw : Turing.MultiTapeTM.ComputableInPolyTime w encIn encUnary)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (ht : Turing.MultiTapeTM.ComputableInPolyTime t encIn encNat)
    (hpc : Turing.MultiTapeTM.ComputableInPolyTime pc encIn encNat)
    (hstart : Turing.MultiTapeTM.ComputableInPolyTime origStartRow encIn (encList encNat))
    (hi : Turing.MultiTapeTM.ComputableInPolyTime i encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => evalAugInputPin r (w x + 1) (n x) (t x) (pc x) (origStartRow x) (i x))
      encIn (encOption encBool) := by
  unfold evalAugInputPin
  have hWU := unary_add' hw (const 1)
  have hW := unary_to_binary.comp hWU
  have hk1 := unary_to_binary.comp (busWidth_polyTime (const (encOut := encUnary) r) hWU hpc ht)
  have hu := writerTicks_polyTime hW hn ht
  have hk2 := unary_to_binary.comp
    (busWidth_polyTime (const (encOut := encUnary) 40) hWU (const 0) hu)
  have hS := binary_add' hW (const 1)
  have hrow1 := binary_mul' (const (r + 2)) hk1
  have hw1 := binary_add' (binary_add' hrow1 (binary_mul' ht hrow1)) (binary_mul' ht hS)
  have hrow2 := binary_mul' (const 42) hk2
  have hw2 := binary_add' (binary_add' hrow2 (binary_mul' hu hrow2)) (binary_mul' hu hS)
  exact ite_decide (binary_lt' hi hw1) (evalClockInputPin_polyTime r hk1 ht hstart hi)
    (ite_decide (binary_lt' hi (binary_add' hw1 hw2))
      (evalClockInputPin_polyTime 40 hk2 hu (writerStartRow_polyTime r hW hn ht)
        (binary_sub' hi hw1))
      (const (encOut := encOption encBool) none))

theorem evalAugOutputPin_polyTime (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {w n t j : γ → ℕ} (hw : Turing.MultiTapeTM.ComputableInPolyTime w encIn encUnary)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (ht : Turing.MultiTapeTM.ComputableInPolyTime t encIn encNat)
    (hj : Turing.MultiTapeTM.ComputableInPolyTime j encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => evalAugOutputPin r (w x + 1) (n x) (t x) (j x)) encIn (encOption encBool) := by
  unfold evalAugOutputPin outputWidth probeWidth StreamPipeline.bitCount processorCount
  have hW := unary_to_binary.comp (unary_add' hw (const 1))
  have ho1 := binary_mul' ht (const ((r + 2) * 1))
  have how := binary_add' (binary_add' (binary_add' (binary_add' hW (const 1)) hW) (const 1))
    (const 3)
  have hf1 := binary_mul' ht how
  have hu := writerTicks_polyTime hW hn ht
  have ho2 := binary_mul' hu (const ((40 + 2) * 1))
  have hf2 := binary_mul' hu how
  have hq := binary_div' hn (const 8)
  have hb := binary_mul' (binary_div' (binary_add' (binary_mul'
    (binary_mul' (const 2) (binary_add' hW (const 1))) ht) hq) hq) hq
  have ha1 := binary_add' ho1 hf1
  have ha2 := binary_add' ha1 (const 1)
  have ha3 := binary_add' ha2 ho2
  have ha4 := binary_add' ha2 (binary_add' ho2 hf2)
  have ha5 := binary_add' ha4 hb
  exact ite_decide (binary_lt' hj ho1) (const (some true))
    (ite_decide (binary_lt' hj ha1) (const none)
      (ite_decide (binary_lt' hj ha2) (const (some true))
        (ite_decide (binary_lt' hj ha3) (const (some true))
          (ite_decide (binary_lt' hj ha4) (const none)
            (ite_decide (binary_lt' hj ha5) (const (some false)) (const (some true)))))))

/-- The 8-bit truth-table mask of a Boolean gate opcode `op`. -/
def opMask (op : Circuits.Boolean.Op) : ℕ := (Kind.gate op).mask

theorem opMask_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {op : γ → Circuits.Boolean.Op}
    (hop : Turing.MultiTapeTM.ComputableInPolyTime op encIn encOp) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => opMask (op x)) encIn encNat := by
  have h : Turing.MultiTapeTM.ComputableInPolyTime opMask encOp encNat := of_finite _
  exact h.comp hop

theorem clockFreeInputCount_polyTime (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {k S T : γ → ℕ} (hk : Turing.MultiTapeTM.ComputableInPolyTime k encIn encNat)
    (hS : Turing.MultiTapeTM.ComputableInPolyTime S encIn encNat)
    (hT : Turing.MultiTapeTM.ComputableInPolyTime T encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => clockFreeInputCount r (k x) (S x) (T x))
      encIn encNat := by
  unfold clockFreeInputCount
  exact binary_add'
    (binary_mul' (binary_sub' hT (const 1)) (binary_mul' (const (r + 2)) hk))
    (binary_add' (binary_mul' (const r) hk) (binary_mul' hT hS))

theorem clockFreeInputAt_polyTime (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {k T idx : γ → ℕ} (hk : Turing.MultiTapeTM.ComputableInPolyTime k encIn encNat)
    (hT : Turing.MultiTapeTM.ComputableInPolyTime T encIn encNat)
    (hidx : Turing.MultiTapeTM.ComputableInPolyTime idx encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => clockFreeInputAt r (k x) (T x) (idx x))
      encIn encNat := by
  unfold clockFreeInputAt
  have hrowW := binary_mul' (const (r + 2)) hk
  have hbound := binary_mul' (binary_sub' hT (const 1)) hrowW
  exact ite_decide (binary_lt' hidx hbound)
    (binary_add' hrowW hidx)
    (binary_add' (binary_add' (binary_mul' hT hrowW) (binary_mul' (const 2) hk))
      (binary_sub' hidx hbound))

theorem augFreeInputCount_polyTime (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {w n t pc : γ → ℕ} (hw : Turing.MultiTapeTM.ComputableInPolyTime w encIn encUnary)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (ht : Turing.MultiTapeTM.ComputableInPolyTime t encIn encNat)
    (hpc : Turing.MultiTapeTM.ComputableInPolyTime pc encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => augFreeInputCount r (w x + 1) (n x) (t x) (pc x)) encIn encNat := by
  unfold augFreeInputCount StreamPipeline.bitCount processorCount
  have hWU := unary_add' hw (const 1)
  have hW := unary_to_binary.comp hWU
  have hS := binary_add' hW (const 1)
  have hk1 := unary_to_binary.comp (busWidth_polyTime (const (encOut := encUnary) r) hWU hpc ht)
  have hu := writerTicks_polyTime hW hn ht
  have hk2 := unary_to_binary.comp
    (busWidth_polyTime (const (encOut := encUnary) 40) hWU (const 0) hu)
  have hq := binary_div' hn (const 8)
  have hb := binary_mul' (binary_div' (binary_add' (binary_mul'
    (binary_mul' (const 2) hS) ht) hq) hq) hq
  exact binary_add' (binary_add'
    (clockFreeInputCount_polyTime r hk1 hS ht)
    (clockFreeInputCount_polyTime 40 hk2 hS hu)) hb

theorem augFreeInputAt_polyTime (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {w n t pc idx : γ → ℕ} (hw : Turing.MultiTapeTM.ComputableInPolyTime w encIn encUnary)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (ht : Turing.MultiTapeTM.ComputableInPolyTime t encIn encNat)
    (hpc : Turing.MultiTapeTM.ComputableInPolyTime pc encIn encNat)
    (hidx : Turing.MultiTapeTM.ComputableInPolyTime idx encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => augFreeInputAt r (w x + 1) (n x) (t x) (pc x) (idx x)) encIn encNat := by
  unfold augFreeInputAt
  have hWU := unary_add' hw (const 1)
  have hW := unary_to_binary.comp hWU
  have hS := binary_add' hW (const 1)
  have hk1 := unary_to_binary.comp (busWidth_polyTime (const (encOut := encUnary) r) hWU hpc ht)
  have hu := writerTicks_polyTime hW hn ht
  have hk2 := unary_to_binary.comp
    (busWidth_polyTime (const (encOut := encUnary) 40) hWU (const 0) hu)
  have hc1 := clockFreeInputCount_polyTime r hk1 hS ht
  have hc2 := clockFreeInputCount_polyTime 40 hk2 hS hu
  have hrow1 := binary_mul' (const (r + 2)) hk1
  have hw1 := binary_add' (binary_add' hrow1 (binary_mul' ht hrow1)) (binary_mul' ht hS)
  have hrow2 := binary_mul' (const 42) hk2
  have hw2 := binary_add' (binary_add' hrow2 (binary_mul' hu hrow2)) (binary_mul' hu hS)
  exact ite_decide (binary_lt' hidx hc1)
    (clockFreeInputAt_polyTime r hk1 ht hidx)
    (ite_decide (binary_lt' hidx (binary_add' hc1 hc2))
      (binary_add' hw1
        (clockFreeInputAt_polyTime 40 hk2 hu (binary_sub' hidx hc1)))
      (binary_add' (binary_add' hw1 hw2) (binary_sub' hidx (binary_add' hc1 hc2))))

theorem augFreeOutputCount_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {w n t : γ → ℕ} (hw : Turing.MultiTapeTM.ComputableInPolyTime w encIn encUnary)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (ht : Turing.MultiTapeTM.ComputableInPolyTime t encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => augFreeOutputCount (w x + 1) (n x) (t x))
      encIn encNat := by
  unfold augFreeOutputCount outputWidth probeWidth
  have hW := unary_to_binary.comp (unary_add' hw (const 1))
  have how := binary_add' (binary_add' (binary_add' (binary_add' hW (const 1)) hW) (const 1))
    (const 3)
  have hu := writerTicks_polyTime hW hn ht
  exact binary_add' (binary_mul' ht how) (binary_mul' hu how)

theorem augFreeOutputAt_polyTime (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {w n t idx : γ → ℕ} (hw : Turing.MultiTapeTM.ComputableInPolyTime w encIn encUnary)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (ht : Turing.MultiTapeTM.ComputableInPolyTime t encIn encNat)
    (hidx : Turing.MultiTapeTM.ComputableInPolyTime idx encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => augFreeOutputAt r (w x + 1) (n x) (t x) (idx x)) encIn encNat := by
  unfold augFreeOutputAt outputWidth probeWidth
  have hW := unary_to_binary.comp (unary_add' hw (const 1))
  have ho1 := binary_mul' ht (const ((r + 2) * 1))
  have how := binary_add' (binary_add' (binary_add' (binary_add' hW (const 1)) hW) (const 1))
    (const 3)
  have hf1 := binary_mul' ht how
  have hu := writerTicks_polyTime hW hn ht
  exact ite_decide (binary_lt' hidx hf1)
    (binary_add' ho1 hidx)
    (binary_add' (binary_add' (binary_add' (binary_add' ho1 hf1) (const 1))
      (binary_mul' hu (const ((40 + 2) * 1)))) (binary_sub' hidx hf1))

theorem augInputCount_polyTime (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {w n t pc : γ → ℕ}
    (hw : Turing.MultiTapeTM.ComputableInPolyTime w encIn encUnary)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (ht : Turing.MultiTapeTM.ComputableInPolyTime t encIn encNat)
    (hpc : Turing.MultiTapeTM.ComputableInPolyTime pc encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => augInputCount r (w x + 1) (n x) (t x) (pc x)) encIn encNat := by
  unfold augInputCount StreamPipeline.bitCount processorCount
  have hWU := unary_add' hw (const 1)
  have hW := unary_to_binary.comp hWU
  have hS := binary_add' hW (const 1)
  have hk1 := unary_to_binary.comp (busWidth_polyTime (const (encOut := encUnary) r) hWU hpc ht)
  have hu := writerTicks_polyTime hW hn ht
  have hk2 := unary_to_binary.comp
    (busWidth_polyTime (const (encOut := encUnary) 40) hWU (const 0) hu)
  have hrow1 := binary_mul' (const (r + 2)) hk1
  have hw1 := binary_add' (binary_add' hrow1 (binary_mul' ht hrow1)) (binary_mul' ht hS)
  have hrow2 := binary_mul' (const 42) hk2
  have hw2 := binary_add' (binary_add' hrow2 (binary_mul' hu hrow2)) (binary_mul' hu hS)
  have hq := binary_div' hn (const 8)
  have hb := binary_mul' (binary_div' (binary_add' (binary_mul'
    (binary_mul' (const 2) hS) ht) hq) hq) hq
  exact binary_add' (binary_add' hw1 hw2) hb

theorem augFreeSiteCount_polyTime (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {w n t pc Csize : γ → ℕ} (hw : Turing.MultiTapeTM.ComputableInPolyTime w encIn encUnary)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n encIn encNat)
    (ht : Turing.MultiTapeTM.ComputableInPolyTime t encIn encNat)
    (hpc : Turing.MultiTapeTM.ComputableInPolyTime pc encIn encNat)
    (hC : Turing.MultiTapeTM.ComputableInPolyTime Csize encIn encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => augFreeSiteCount r (w x + 1) (n x) (t x) (pc x) (Csize x)) encIn encNat := by
  have hinp := augInputCount_polyTime r hw hn ht hpc
  exact binary_add' (binary_add' (binary_add' hinp hC)
    (augFreeInputCount_polyTime r hw hn ht hpc))
    (augFreeOutputCount_polyTime hw hn ht)

end Evaluators

end Cslib.WordRAM.Probe.NativeTraceCheck

end
