/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorOccurrenceProduct
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeOccurrenceClaim

/-!
# A fixed private schedule over physically packed compressor occurrences

Each row contains the register image of the next occurrence. The shrinking
actor specializes the shared native replay supervisor. Its fixed loop
loads it from the schedule cursor, checks the actual motif and accumulates its
exponents in the common bank. Admission bits are combined over the entire
schedule. The prefix holding the input and the schedule is preserved.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.OccurrenceSchedule

open Cslib.WordRAM
open OccurrenceProduct

variable {N : ℕ} {width : Fin N → Supply → ℕ} {target : Demand → ℕ}

/-- One physical occurrence expanded on the shared hidden and exterior tapes. -/
structure Occurrence (width : Fin N → Supply → ℕ) (target : Demand → ℕ) where
  /-- The party of the local map. -/
  party : Party
  /-- Number of copies in this occurrence. -/
  copies : ℕ
  /-- Bit width of one selector code. -/
  selectorBits : ℕ
  /-- Actual physical arguments of the accumulator. -/
  layout : NativeLocalEntries.Layout party
  /-- Declared widths of the local supply payloads. -/
  payload : Supply → ℕ
  /-- The actual fields expanded from the descriptor references. -/
  fields : (e : Incident party) → SelectorField copies selectorBits (payload e.val)
  /-- Target coordinate words in copy order. -/
  output : Fin copies → BitString (targetWidth target party)

/-- Bind one prepared six-party descriptor to physical occurrence addresses. -/
@[expose] def Occurrence.ofDescriptor {S : NativeMotifLayout.Sizes} {v : Party} {outside hidden : ℕ}
    (E : NativeLocalEntries.Layout v) (D : NativeMotifInput.Descriptor S v outside hidden)
    (publicBits : BitString outside) (guess : BitString hidden)
    (baseWidth : Fin S.selectors → Supply → ℕ) (baseTarget : Demand → ℕ)
    (hout : S.targetBits = targetWidth baseTarget v) : Occurrence baseWidth baseTarget :=
  ⟨v, S.copies, S.selectorBits, E, D.payload, D.fields publicBits guess,
    D.demandField publicBits guess baseTarget hout⟩

/-- The canonical selected entries, independent of register packing. -/
@[expose] def Occurrence.selected (o : Occurrence width target) : Selected width target :=
  ⟨o.copies, localEntry width target o.party o.payload o.fields o.output⟩

/-- Register values depend on the occurrence metadata. All field bits are read from memory. -/
@[expose] def Occurrence.initial (o : Occurrence width target) (B k : ℕ) (mem : ℕ → ℕ) : Data 377 :=
  NativeRawLocalJob.accumulateInitial o.layout N o.copies o.selectorBits B k o.payload mem

private theorem Occurrence.initial_regs (o : Occurrence width target) (B k : ℕ) (m₁ m₂ : ℕ → ℕ) :
    (o.initial B k m₁).regs = (o.initial B k m₂).regs :=
  NativeRawLocalJob.initial_regs ⟨o.layout, 0⟩ _ _ _ _ _ _ _ _

private theorem Occurrence.initial_mem (o : Occurrence width target) (B k : ℕ) (m : ℕ → ℕ) :
    (o.initial B k m).mem = m :=
  NativeRawLocalJob.initial_mem ⟨o.layout, 0⟩ _ _ _ _ _ _ _

/-- The exact clock for the loaded occurrence body. -/
@[expose] def Occurrence.ticks (o : Occurrence width target) (B : ℕ) : ℕ :=
  NativeRawLocalJob.accumulateTicks o.copies o.selectorBits B

/-- Every input lies below `inputsEnd`; mutable occurrence scratch ends at the common bank. -/
structure Occurrence.Ready {w B k : ℕ} (o : Occurrence width target)
    (inputsEnd counters : ℕ) : Prop where
  /-- Native address bounds and separation within the occurrence. -/
  valid : NativeRawLocalJob.EntryReady o.layout w N o.copies o.selectorBits B k o.payload
    (targetWidth target o.party)
  /-- This occurrence uses the common exponent bank. -/
  common : o.layout.counters = counters
  /-- None of the occurrence's writable scratch lies in the immutable prefix. -/
  scratch_after : inputsEnd ≤ o.layout.admission.numbers
  /-- Scratch writes are below the shared exponent counters. -/
  scratch_before : o.layout.entries + o.copies ≤ counters
  /-- The source bit words remain immutable through all occurrences. -/
  sources_before : ∀ e : Incident o.party,
    o.layout.admission.header e + o.copies * o.selectorBits + o.payload e.val ≤ inputsEnd
  /-- The selector-width table stays in the immutable prefix. -/
  widths_before : o.layout.admission.table + 8 * N ≤ inputsEnd
  /-- The padded-target table and bit words stay in the immutable prefix. -/
  target_before : o.layout.targetBits + o.copies * targetWidth target o.party ≤ inputsEnd
  /-- The zero width cell is immutable. -/
  zero_before : o.layout.zeroWidth < inputsEnd
  /-- The target width cell is immutable. -/
  target_width_before : o.layout.targetWidthCell < inputsEnd
  /-- The fixed scalar lookup table is immutable. -/
  table_before : o.layout.table + NativeScalar.slots N B ≤ inputsEnd

/-- Physical input agreement for a single occurrence. -/
structure Occurrence.Image {k : ℕ} (o : Occurrence width target)
    (S : NativeScalar.Shape width target) (index : EntryIndex width target → Fin k)
    (mem : ℕ → ℕ) : Prop where
  /-- The selector width table is in supply order. -/
  widths : ∀ (i : Fin N) (j : Fin 8),
    mem (o.layout.admission.table + 8 * i.val + j.val) = width i (NativeAdmission.supplyOrder j)
  /-- The raw numeric header has the declared bits in copy order. -/
  headers : ∀ (e : Incident o.party) (i : Fin o.copies) (j : Fin o.selectorBits),
    mem (o.layout.admission.header e + i.val * o.selectorBits + j.val) =
      ((o.fields e).header i j).toNat
  /-- The raw payload follows its selector header. -/
  bits : ∀ (e : Incident o.party) (j : Fin (o.payload e.val)),
    mem (o.layout.admission.header e + o.copies * o.selectorBits + j.val) =
      ((o.fields e).bits j).toNat
  /-- Unused coordinate slots have zero width. -/
  zero : mem o.layout.zeroWidth = 0
  /-- All target coordinates have the declared width. -/
  targetWidthWord : mem o.layout.targetWidthCell = targetWidth target o.party
  /-- The padded physical target word. -/
  targetWords : ∀ (i : Fin o.copies) (j : Fin (targetWidth target o.party)),
    mem (o.layout.targetBits + i.val * targetWidth target o.party + j.val) =
      (o.output i j).toNat
  /-- The fixed lookup table assigns actual selected scalars their dense indices. -/
  table : ∀ i : Fin (NativeScalar.slots N S.bits),
    mem (o.layout.table + i.val) = NativeScalar.tableWord S index i

/-- A protected prefix supplies the same concrete row arguments after previous visits. -/
theorem Occurrence.Image.frame {w k inputsEnd counters : ℕ}
    {o : Occurrence width target} {S : NativeScalar.Shape width target}
    {index : EntryIndex width target → Fin k} {m₁ m₂ : ℕ → ℕ}
    (ready : o.Ready (w := w) (B := S.bits) (k := k) inputsEnd counters)
    (image : o.Image S index m₁) (preserves : ∀ a < inputsEnd, m₂ a = m₁ a) :
    o.Image S index m₂ := by
  constructor
  · intro i j
    rw [preserves _ (by have := ready.widths_before; have := i.isLt; have := j.isLt; omega)]
    exact image.widths i j
  · intro e i j
    have ht := ready.sources_before e
    have hIndex := Nat.mul_le_mul_right o.selectorBits i.isLt
    rw [Nat.succ_mul] at hIndex
    rw [preserves _ (by have := j.isLt; omega)]
    exact image.headers e i j
  · intro e j
    rw [preserves _ (by have := ready.sources_before e; have := j.isLt; omega)]
    exact image.bits e j
  · exact (preserves _ ready.zero_before).trans image.zero
  · exact (preserves _ ready.target_width_before).trans image.targetWidthWord
  · intro i j
    have ht := ready.target_before
    have hIndex := Nat.mul_le_mul_right (targetWidth target o.party) i.isLt
    rw [Nat.succ_mul] at hIndex
    rw [preserves _ (by have := j.isLt; omega)]
    exact image.targetWords i j
  · intro i
    rw [preserves _ (by have := ready.table_before; have := i.isLt; omega)]
    exact image.table i

/-- A scheduled row retains its own base shape, and its scalar numbers refer
to one common counter bank. -/
structure MixedOccurrence (k : ℕ) where
  /-- Number of selectors in this row. -/
  selectors : ℕ
  /-- Width table of the selected base shape. -/
  width : Fin selectors → Supply → ℕ
  /-- Target coordinates of this base shape. -/
  target : Demand → ℕ
  /-- Numeric dimensions used when reading the table. -/
  shape : NativeScalar.Shape width target
  /-- The global number of every scalar from this shape. -/
  index : EntryIndex width target → Fin k
  /-- The actual occurrence, including its fields and physical addresses. -/
  occurrence : Occurrence width target

namespace MixedOccurrence

variable {k : ℕ} (o : MixedOccurrence k)

/-- Each row has its own exact copy count. -/
@[expose] def copies : ℕ := o.occurrence.copies

/-- The admission and fixed local work of this row use its actual shape. -/
@[expose] def ticks : ℕ := o.occurrence.ticks o.shape.bits

/-- Read the actual selected global scalar list, with failure if the local entry rejects. -/
@[expose] def selected : Option (Fin o.copies → Fin k) :=
  o.occurrence.selected.labels.map (fun labels => o.index ∘ labels)

/-- The contribution to one scalar in the common bank. -/
@[expose] def count (j : Fin k) : ℕ :=
  o.selected.elim 0 (fun labels => exponent labels j)

/-- The register image uses the row's supplied shape and the common bank size. -/
@[expose] def initial (mem : ℕ → ℕ) : Data 377 :=
  o.occurrence.initial o.shape.bits k mem

/-- The row register arguments depend only on the fixed occurrence data. -/
theorem initial_regs (m₁ m₂ : ℕ → ℕ) : (o.initial m₁).regs = (o.initial m₂).regs :=
  o.occurrence.initial_regs _ _ _ _

/-- A row starts on the caller's current memory. -/
theorem initial_mem (m : ℕ → ℕ) : (o.initial m).mem = m := o.occurrence.initial_mem _ _ _

/-- Admission and separation for the actual row layout. -/
abbrev Ready (w inputsEnd counters : ℕ) :=
  o.occurrence.Ready (w := w) (B := o.shape.bits) (k := k) inputsEnd counters

/-- Actual contents of the row's selector, field, and local lookup arrays. -/
abbrev Image (mem : ℕ → ℕ) := o.occurrence.Image o.shape o.index mem

/-- A homogeneous row is the special case with one common shape and numbering. -/
def ofUniform (S : NativeScalar.Shape width target) (index : EntryIndex width target ≃ Fin k)
    (o : Occurrence width target) : MixedOccurrence k := ⟨N, width, target, S, index, o⟩

private theorem ofUniform_count (S : NativeScalar.Shape width target)
    (index : EntryIndex width target ≃ Fin k) (o : Occurrence width target)
    (e : EntryIndex width target) :
    (ofUniform S index o).count (index e) = o.selected.count e := by
  unfold count selected Selected.count ofUniform
  cases o.selected.labels with
  | none => rfl
  | some labels =>
    change exponent (index ∘ labels) (index e) = exponent labels e
    simp only [exponent, Function.comp_apply, index.injective.eq_iff]

private theorem selected_isSome : o.selected.isSome = o.occurrence.selected.labels.isSome := by
  exact Option.isSome_map

end MixedOccurrence

end Cslib.Circuits.Frontier.SixPartyLayout.OccurrenceSchedule

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeOccurrenceReplay

open Cslib.WordRAM OccurrenceSchedule

/-- One selected six-party map uses the actual shrinking accumulator. -/
def shrinkActor : Actor 377 := ⟨NativeRawLocalJob.accumulateCode, NativeRawLocalJob.verdict⟩

/-- The shrinking row stores the registers and the real selected scalar labels. -/
def shrinkRow {k : ℕ} (o : MixedOccurrence k) : Row 377 k where
  words := (o.initial (fun _ => 0)).regs
  clock := o.ticks
  copies := o.copies
  selected := o.selected

/-- Specialize the generic row invariant to a genuine physical shrinking occurrence. -/
theorem shrink_runs {w k : ℕ} (L : Layout) (o : MixedOccurrence k) (mem input : ℕ → ℕ)
    (ready : o.Ready w L.inputsEnd L.counters) (image : o.Image input)
    (preserves : ∀ a < L.inputsEnd, mem a = input a)
    (cap : ∀ j : Fin k, Fits w (mem (L.counters + j.val) + o.copies)) :
    Runs shrinkActor L w (shrinkRow o) mem := by
  let a := o.occurrence
  have fits : a.layout.entries + a.copies ≤ a.layout.counters :=
    ready.common.symm ▸ ready.scratch_before
  have capacity (j : Fin k) : Fits w (mem (a.layout.counters + j.val) + o.copies) :=
    ready.common.symm ▸ cap j
  have words := Occurrence.Image.frame ready image preserves
  obtain ⟨y, run, verdict, counts, frame⟩ := NativeRawLocalJob.accumulate_global_exec a.party
    a.layout o.width o.target a.payload o.shape ready.valid a.fields a.output mem o.index
    words.widths words.headers words.bits words.zero words.targetWidthWord words.targetWords
    words.table fits capacity
  have initial_eq : o.initial mem = (⟨(shrinkRow o).words, mem⟩ : Data 377) :=
    Data.ext (o.initial_regs _ _) (o.initial_mem _)
  refine ⟨y, initial_eq ▸ run, ?_, ?_, ?_⟩
  · exact verdict.trans (congrArg Bool.toNat o.selected_isSome).symm
  · intro j
    have same := counts j
    rw [ready.common] at same
    change _ = _ + o.count j
    unfold MixedOccurrence.count MixedOccurrence.selected
    erw [Option.elim_map]
    exact same
  · intro p hp
    have rowSep := ready.valid.entries.numbers_before
    have entrySep := ready.valid.entries.rows_before
    have lo := ready.scratch_after
    have hi := ready.scratch_before
    rw [← ready.common] at hi hp
    dsimp only [a] at frame
    rcases hp with low | high
    · exact frame p (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega))
    · exact frame p (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr high)

end Cslib.Circuits.Frontier.SixPartyLayout.NativeOccurrenceReplay

namespace Cslib.Circuits.Frontier.SixPartyLayout.OccurrenceSchedule

open Cslib.WordRAM OccurrenceProduct
open NativeOccurrenceReplay (shrinkActor shrinkRow shrink_runs)

variable {N : ℕ} {width : Fin N → Supply → ℕ} {target : Demand → ℕ}

/-- This row can add at most its own copy count to any scalar. -/
theorem MixedOccurrence.count_le {k : ℕ} (o : MixedOccurrence k) (j : Fin k) :
    o.count j ≤ o.copies := by
  exact (shrinkRow o).count_le j

/-- The complete scan clock, including the literal register loading and loop control. -/
def mixedTicks {k : ℕ} (xs : List (MixedOccurrence k)) : ℕ :=
  (xs.map fun o => o.ticks + 759).sum + 2

/-- Sum all actual row contributions to one coordinate. -/
@[expose] def mixedCount {k : ℕ} (xs : List (MixedOccurrence k)) (j : Fin k) : ℕ :=
  (xs.map fun o => o.count j).sum

/-- The private schedule and its common memory frame. -/
structure Layout where
  /-- Start of the consecutive 377-word register frames. -/
  frames : ℕ
  /-- Exclusive end of the immutable input prefix. -/
  inputsEnd : ℕ
  /-- Start of the shared exponent bank. -/
  counters : ℕ

private def Layout.replay (L : Layout) : NativeOccurrenceReplay.Layout :=
  ⟨L.frames, L.inputsEnd, L.counters⟩

/-- The running admission bit for every inspected occurrence. -/
abbrev verdict : Fin 382 := 379

/-- The same fixed supervisor reads every occurrence at runtime. -/
def code : Code .exact 382 := NativeOccurrenceReplay.code shrinkActor

/-- The complete schedule clock includes row loading, admission conjunction and loop control. -/
def ticks (xs : List (Occurrence width target)) (B : ℕ) : ℕ :=
  (xs.map fun o => o.ticks B + 759).sum + 2

/-- Initial runtime schedule registers. Occurrence registers are populated by the loop. -/
@[expose] def initial (frames count : ℕ) (mem : ℕ → ℕ) : Data 382 :=
  ⟨fun j => Fin.addCases (fun _ : Fin 377 => 0) ![frames, count, 1, 0, 1] j, mem⟩

private theorem replay_inputs {w k : ℕ} (L : Layout) (xs : List (MixedOccurrence k))
    (mem : ℕ → ℕ) (hReady : ∀ o ∈ xs, o.Ready w L.inputsEnd L.counters)
    (hImages : ∀ o ∈ xs, o.Image mem)
    (hWords : ∀ (i : Fin xs.length) (r : Fin 377),
      mem (L.frames + 377 * i.val + r.val) = (xs[i.val].initial mem).regs r) :
    (∀ row ∈ xs.map shrinkRow, ∀ m, (∀ a < L.inputsEnd, m a = mem a) →
      (∀ j : Fin k, Fits w (m (L.counters + j.val) + row.copies)) →
        NativeOccurrenceReplay.Runs shrinkActor L.replay w row m) ∧
    (∀ (i : Fin (xs.map shrinkRow).length) (j : Fin 377),
      mem (L.frames + 377 * i.val + j.val) = (xs.map shrinkRow)[i.val].words j) := by
  constructor
  · rw [List.forall_mem_map]
    intro o ho m
    exact shrink_runs L.replay o m mem (hReady o ho) (hImages o ho)
  · intro i j
    have hi : i.val < xs.length := by simpa using i.isLt
    rw [List.getElem_map]
    exact (hWords ⟨i.val, hi⟩ j).trans (congrFun (xs[i.val].initial_regs mem (fun _ => 0)) j)

/-- Run the fixed supervisor over rows with different actual table shapes.
Every row shares the common bank and the protected input prefix. -/
theorem mixed_exec {w k : ℕ} (L : Layout) (xs : List (MixedOccurrence k))
    (mem : ℕ → ℕ) (hOrder : L.inputsEnd ≤ L.counters)
    (hEnd : Fits w (L.counters + k)) (hFrames : L.frames + 377 * xs.length ≤ L.inputsEnd)
    (hReady : ∀ o ∈ xs, o.Ready w L.inputsEnd L.counters)
    (hImages : ∀ o ∈ xs, o.Image mem)
    (hWords : ∀ (i : Fin xs.length) (r : Fin 377),
      mem (L.frames + 377 * i.val + r.val) = (xs[i.val].initial mem).regs r)
    (hCap : ∀ e : Fin k, Fits w (mem (L.counters + e.val) + (xs.map MixedOccurrence.copies).sum)) :
    ∃ y, ExecWithin w code (initial L.frames xs.length mem) y (mixedTicks xs) ∧
      y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔ ∀ o ∈ xs, o.selected.isSome) ∧
      (∀ e : Fin k, y.mem (L.counters + e.val) =
        mem (L.counters + e.val) + mixedCount xs e) ∧
      ∀ a, a < L.inputsEnd ∨ L.counters + k ≤ a → y.mem a = mem a := by
  obtain ⟨ready, words⟩ := replay_inputs L xs mem hReady hImages hWords
  have hFit : Fits w (L.frames + 377 * xs.length) :=
    hEnd.of_le (hFrames.trans (hOrder.trans (Nat.le_add_right ..)))
  obtain ⟨y, run, bit, accept, counts, frame⟩ :=
    NativeOccurrenceReplay.exec shrinkActor L.replay (xs.map shrinkRow) mem
      (by rw [List.length_map]; exact hFit)
      (by rw [List.length_map]; exact hFrames) ready words
      (fun e => by rw [List.map_map]; exact hCap e)
  simp only [List.length_map, NativeOccurrenceReplay.ticks, List.map_map] at run
  rw [List.forall_mem_map] at accept
  simp only [NativeOccurrenceReplay.count, List.map_map] at counts
  exact ⟨y, run, bit, accept, counts, frame⟩

private theorem uniform_totals {k : ℕ} (S : NativeScalar.Shape width target)
    (index : EntryIndex width target ≃ Fin k) (xs : List (Occurrence width target))
    (e : EntryIndex width target) :
    mixedCount (xs.map (MixedOccurrence.ofUniform S index)) (index e) =
      total (xs.map Occurrence.selected) e := by
  simp only [mixedCount, total, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun o _ =>
    MixedOccurrence.ofUniform_count S index o e)

private theorem uniform_ticks {k : ℕ} (S : NativeScalar.Shape width target)
    (index : EntryIndex width target ≃ Fin k) (xs : List (Occurrence width target)) :
    mixedTicks (xs.map (MixedOccurrence.ofUniform S index)) = ticks xs S.bits := by
  simp only [mixedTicks, ticks, List.map_map]
  rfl

/-- Run the fixed private supervisor over the physical register tape. All the
actual occurrences read from the same protected inputs, share the same counters
and preserve memory below the cutoff and beyond the bank. -/
theorem exec {w k : ℕ} (L : Layout) (xs : List (Occurrence width target))
    (S : NativeScalar.Shape width target) (index : EntryIndex width target ≃ Fin k)
    (mem : ℕ → ℕ) (hOrder : L.inputsEnd ≤ L.counters)
    (hEnd : Fits w (L.counters + k)) (hFrames : L.frames + 377 * xs.length ≤ L.inputsEnd)
    (hReady : ∀ o ∈ xs, o.Ready (w := w) (B := S.bits) (k := k) L.inputsEnd L.counters)
    (hImages : ∀ o ∈ xs, o.Image S index mem)
    (hWords : ∀ (i : Fin xs.length) (r : Fin 377),
      mem (L.frames + 377 * i.val + r.val) = (xs[i.val].initial S.bits k mem).regs r)
    (hCap : ∀ e, Fits w (mem (L.counters + (index e).val) + (xs.map Occurrence.copies).sum)) :
    ∃ y, ExecWithin w code (initial L.frames xs.length mem) y (ticks xs S.bits) ∧
      y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔ ∀ o ∈ xs, o.selected.labels.isSome) ∧
      (∀ e, y.mem (L.counters + (index e).val) =
        mem (L.counters + (index e).val) + total (xs.map Occurrence.selected) e) ∧
      ∀ a, a < L.inputsEnd ∨ L.counters + k ≤ a → y.mem a = mem a := by
  let rows := xs.map (MixedOccurrence.ofUniform S index)
  have length : rows.length = xs.length := List.length_map _
  have cap (j : Fin k) : Fits w (mem (L.counters + j.val) +
      (rows.map MixedOccurrence.copies).sum) := by
    obtain ⟨e, rfl⟩ := index.surjective j
    simp only [rows, List.map_map]
    exact hCap e
  obtain ⟨y, run, bit, accept, counts, frame⟩ := mixed_exec L rows mem hOrder hEnd
    (by rwa [length]) (List.forall_mem_map.mpr hReady) (List.forall_mem_map.mpr hImages)
    (fun i r => by
      have hi : i.val < xs.length := length ▸ i.isLt
      simp only [rows, List.getElem_map]
      exact hWords ⟨i.val, hi⟩ r) cap
  refine ⟨y, by rwa [length, uniform_ticks] at run, bit, accept.trans ?_, ?_, frame⟩
  · simp only [rows, List.forall_mem_map, MixedOccurrence.selected_isSome]
    rfl
  · intro e
    rw [counts, uniform_totals]

namespace Checked

/-- The joint verdict of occurrence admission and the global exponent claim. -/
abbrev verdict : Fin 394 := 389

/-- Clear the shared bank once, run the fixed schedule, then compare one dense claim. -/
def code : Code .exact 394 := NativeOccurrenceReplay.Checked.code shrinkActor

/-- Initial registers for the schedule and its two surrounding fixed passes. -/
def initial (L : Layout) (claim count k : ℕ) (mem : ℕ → ℕ) : Data 394 :=
  NativeOccurrenceReplay.Checked.initial (r := 377) L.replay claim count k mem

/-- Clear, schedule and final dense comparison cost. -/
def ticks (xs : List (Occurrence width target)) (B k : ℕ) : ℕ :=
  OccurrenceSchedule.ticks xs B + 14 * k + 5

/-- The clear and comparison clocks on top of the actual mixed visit costs. -/
def mixedTicks {k : ℕ} (xs : List (MixedOccurrence k)) (bankSize : ℕ) : ℕ :=
  OccurrenceSchedule.mixedTicks xs + 14 * bankSize + 5

/-- Clear the common bank, execute mixed rows and compare the global claim
with the exact accumulated exponents. Every pass uses the existing fixed code. -/
theorem mixed_exec {w k : ℕ} (L : Layout) (claim : ℕ) (xs : List (MixedOccurrence k))
    (mem : ℕ → ℕ) (hOrder : L.inputsEnd ≤ L.counters) (hClaim : claim + k ≤ L.inputsEnd)
    (hEnd : Fits w (L.counters + k)) (hOne : Fits w 1)
    (hFrames : L.frames + 377 * xs.length ≤ L.inputsEnd)
    (hReady : ∀ o ∈ xs, o.Ready w L.inputsEnd L.counters)
    (hImages : ∀ o ∈ xs, o.Image mem)
    (hWords : ∀ (i : Fin xs.length) (r : Fin 377),
      mem (L.frames + 377 * i.val + r.val) = (xs[i.val].initial mem).regs r)
    (hCap : Fits w (xs.map MixedOccurrence.copies).sum) :
    ∃ y, ExecWithin w code (initial L claim xs.length k mem) y (mixedTicks xs k) ∧
      y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ (∀ o ∈ xs, o.selected.isSome) ∧
        ∀ e : Fin k, mem (claim + e.val) = mixedCount xs e) ∧
      (∀ e : Fin k, y.mem (L.counters + e.val) = mixedCount xs e) ∧
      ∀ a, a < L.inputsEnd ∨ L.counters + k ≤ a → y.mem a = mem a := by
  obtain ⟨ready, words⟩ := replay_inputs L xs mem hReady hImages hWords
  obtain ⟨y, run, bit, accept, counts, frame⟩ :=
    NativeOccurrenceReplay.Checked.exec shrinkActor L.replay claim (xs.map shrinkRow) mem
      hOrder hClaim hEnd hOne (by rw [List.length_map]; exact hFrames) ready words
      (by rw [List.map_map]; exact hCap)
  simp only [List.length_map, NativeOccurrenceReplay.Checked.ticks,
    NativeOccurrenceReplay.ticks, List.map_map] at run
  simp only [List.forall_mem_map, NativeOccurrenceReplay.count, List.map_map] at accept counts
  exact ⟨y, run, bit, accept, counts, frame⟩

/-- The native schedule accepts precisely when all local entries admit and the dense
public claim gives the actual summed exponents. The caller need not initialize
the counter bank. The immutable prefix and the memory beyond the bank survive. -/
theorem exec {w k : ℕ} (L : Layout) (claim : ℕ) (xs : List (Occurrence width target))
    (S : NativeScalar.Shape width target) (index : EntryIndex width target ≃ Fin k)
    (mem : ℕ → ℕ) (hOrder : L.inputsEnd ≤ L.counters) (hClaim : claim + k ≤ L.inputsEnd)
    (hEnd : Fits w (L.counters + k)) (hOne : Fits w 1)
    (hFrames : L.frames + 377 * xs.length ≤ L.inputsEnd)
    (hReady : ∀ o ∈ xs, o.Ready (w := w) (B := S.bits) (k := k) L.inputsEnd L.counters)
    (hImages : ∀ o ∈ xs, o.Image S index mem)
    (hWords : ∀ (i : Fin xs.length) (r : Fin 377),
      mem (L.frames + 377 * i.val + r.val) = (xs[i.val].initial S.bits k mem).regs r)
    (hCap : Fits w (xs.map Occurrence.copies).sum) :
    ∃ y, ExecWithin w code (initial L claim xs.length k mem) y (ticks xs S.bits k) ∧
      y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ (∀ o ∈ xs, o.selected.labels.isSome) ∧
        ∀ e, mem (claim + (index e).val) = total (xs.map Occurrence.selected) e) ∧
      (∀ e, y.mem (L.counters + (index e).val) = total (xs.map Occurrence.selected) e) ∧
      ∀ a, a < L.inputsEnd ∨ L.counters + k ≤ a → y.mem a = mem a := by
  let rows := xs.map (MixedOccurrence.ofUniform S index)
  have length : rows.length = xs.length := List.length_map _
  obtain ⟨y, run, bit, accept, counts, frame⟩ :=
    mixed_exec L claim rows mem hOrder hClaim hEnd hOne (by rwa [length])
      (List.forall_mem_map.mpr hReady) (List.forall_mem_map.mpr hImages)
      (fun i r => by
        have hi : i.val < xs.length := length ▸ i.isLt
        simp only [rows, List.getElem_map]
        exact hWords ⟨i.val, hi⟩ r)
      (by simp only [rows, List.map_map]; exact hCap)
  refine ⟨y, ?_, bit, accept.trans ?_,
    fun e => (counts (index e)).trans (uniform_totals S index xs e), frame⟩
  · rwa [length, mixedTicks, uniform_ticks] at run
  · refine and_congr ?_ ?_
    · simp only [rows, List.forall_mem_map, MixedOccurrence.selected_isSome]
      rfl
    · rw [index.surjective.forall]
      simp only [rows, uniform_totals]

end Checked

end Cslib.Circuits.Frontier.SixPartyLayout.OccurrenceSchedule

end
