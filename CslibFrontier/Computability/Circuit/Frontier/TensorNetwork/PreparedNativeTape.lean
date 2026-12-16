/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeOccurrenceFrames
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRefreshPaddingTape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedNativeReplay
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedSourceImage
public import CslibFrontier.Computability.WordRAM.RegisterBanks

/-!
# A native tape producer for one prepared contraction history

Gather the literal fields of the selected history, zero-extend each named
demand from its gathered address, and install the physical register tape
for the exact same map occurrences. The producer charges all three stages.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

open Cslib.WordRAM Cslib.RotationMap.NativeRefreshPadding
open SixPartyLayout SixPartyLayout.NativeMotifInput NativeOccurrenceReplay

variable {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
    {place : V → W} {Address : W → Type}
    (eval : PreparedContraction N M place Address) (v : W)
    (h : eval.Hidden v) (bits : (e : F) → BitString (M.width e))
    {n : ℕ} (order : Address v ≃ Fin n)

/-- A zero-extension specifies its actual typed demand and its physical destination. -/
structure PaddingDemand {A : Type} {count : ℕ} (fields : FieldTape A count) where
  /-- The actual field address in the selected history. -/
  key : A
  /-- The allocated destination of the zero-extended word. -/
  destination : ℕ
  /-- The destination width selected for this demand. -/
  width : ℕ
  /-- The gathered field may be zero-extended to the selected width. -/
  fits : fields.width key ≤ width

/-- The exclusive endpoint of the gathered field tape beginning at `base`. -/
def gatherEndAt (base : ℕ) : ℕ :=
  base + (eval.sourceLayout v h bits order).extent

/-- The exclusive endpoint of the native gathered field tape in the canonical layout. -/
def gatherEnd : ℕ := eval.gatherEndAt v h bits order (eval.outputBase v h bits order)

/-- A native padding request reading the packed field tape beginning at `base`. -/
def paddingRequestAt (base : ℕ) (d : PaddingDemand (eval.sourceLayout v h bits order)) :
    Tape.Request :=
  ⟨eval.gatheredAddressAt v h bits order base d.key, d.destination,
    (eval.sourceLayout v h bits order).width d.key, d.width, d.fits,
    eval.sourceWords v h bits order d.key⟩

/-- A native padding request reads the actual prepared demand at its gathered address. -/
def paddingRequest (d : PaddingDemand (eval.sourceLayout v h bits order)) : Tape.Request :=
  eval.paddingRequestAt v h bits order (eval.outputBase v h bits order) d

/-- Every actual field is completely contained in the gathered tape at `base`. -/
theorem gatheredAddressAt_end (base : ℕ) (key : Address v) :
    eval.gatheredAddressAt v h bits order base key + (eval.sourceLayout v h bits order).width key ≤
      eval.gatherEndAt v h bits order base := by
  let fields := eval.sourceLayout v h bits order
  have eq : fields.lengths (order key) = fields.width key := by
    change fields.width (order.symm (order key)) = fields.width key
    rw [order.symm_apply_apply]
  have ending := (fields.numberedSlice (order key)).endpoint
  change (fields.numberedSlice (order key)).start + fields.lengths (order key) ≤
    fields.extent at ending
  change base + (fields.numberedSlice (order key)).start + fields.width key ≤ base + fields.extent
  omega

/-- Every actual field is completely contained in the canonical gathered tape. -/
theorem gatheredAddress_end (key : Address v) :
    eval.gatheredAddress v h bits order key + (eval.sourceLayout v h bits order).width key ≤
      eval.gatherEnd v h bits order :=
  eval.gatheredAddressAt_end v h bits order (eval.outputBase v h bits order) key

/-- Physical allocations preceding the replay's own frame destination. -/
structure TapeSources where
  /-- The literal padding request register bank begins here. -/
  paddingFrames : ℕ
  /-- The flat source of the actual occurrence register rows begins here. -/
  replaySource : ℕ

variable {k r : ℕ} {scalar : Fin k → K} (bank : eval.ScalarBank v scalar)
    (replay : eval.NativeReplay v bank h bits r)
    (demands : List (PaddingDemand (eval.sourceLayout v h bits order)))
    (sources : TapeSources)

/-- The extent of the immutable padding descriptors. -/
def TapeSources.paddingEnd (count : ℕ) : ℕ := sources.paddingFrames + 11 * count

/-- Source memory for exactly these typed demands and occurrence frames. -/
def tapeSource (mem : ℕ → ℕ) : ℕ → ℕ :=
  let fields := fun a => if a < eval.outputBase v h bits order then
    eval.sourceMemory v h bits order a else mem a
  let pads := demands.map (eval.paddingRequest v h bits order)
  let metadata := Frames.sourceImage Tape.Request.words pads sources.paddingFrames
    fields
  Frames.sourceImage Row.words replay.rows sources.replaySource metadata

/-- The fixed producer uses disjoint register banks for the three native stages. -/
def tapeCode : Code .exact 32 :=
  Code.followedBy (Code.followedBy TerminalRecordGather.code Tape.code) ArrayCopy.exactProgram

/-- Install the initial registers for the gather, padding and frame-copy stages. -/
def tapeInitial (destination : ℕ) (mem : ℕ → ℕ) : Data 32 :=
  Data.banks (Data.banks (TerminalRecordGather.initial 0 n mem)
    (Tape.initial sources.paddingFrames demands.length mem).regs)
    (Frames.initial r replay.rows.length sources.replaySource destination mem).regs

/-- Charge each native gather, pad, and register write on the chosen replay. -/
def tapeTicks : ℕ :=
  7 * (eval.sourceLayout v h bits order).extent + 13 * n + 2 +
    Tape.ticks (demands.map (eval.paddingRequest v h bits order)) +
    (7 * (r * replay.rows.length) + 4)

/-- Bound the producer using field counts and widths on the same selected history and its rows. -/
theorem tapeTicks_le (fieldWidth paddedWidth : ℕ)
    (hFields : ∀ key, (eval.sourceLayout v h bits order).width key ≤ fieldWidth)
    (hPadded : ∀ d ∈ demands, d.width ≤ paddedWidth) :
    eval.tapeTicks v h bits order bank replay demands ≤
      7 * (n * fieldWidth) + 13 * n + (7 * paddedWidth + 32) * demands.length +
        7 * (r * replay.rows.length) + 8 := by
  have fields := (eval.sourceLayout v h bits order).extent_le fieldWidth hFields
  have pads := Tape.ticks_le (demands.map (eval.paddingRequest v h bits order)) paddedWidth
    (fun q found => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp found
      exact hPadded d hd)
  rw [List.length_map] at pads
  unfold tapeTicks
  omega

open TerminalRecordGather in
/-- The native run produces the gathered fields, padded demands, and register rows on one tape. -/
theorem tape_exec {w : ℕ} (destination : ℕ) (mem : ℕ → ℕ)
    (hGather : eval.gatherEnd v h bits order ≤ sources.paddingFrames)
    (hDescriptors : sources.paddingEnd demands.length ≤ sources.replaySource)
    (hLower : ∀ d ∈ demands, sources.paddingEnd demands.length ≤ d.destination)
    (hUpper : ∀ d ∈ demands, d.destination + d.width ≤ sources.replaySource)
    (hSeparate : demands.Pairwise (fun a b => a.destination + a.width ≤ b.destination))
    (hFrames : sources.replaySource + r * replay.rows.length ≤ destination)
    (hEnd : Fits w (destination + r * replay.rows.length)) (hOne : Fits w 1) :
    let fields := eval.sourceLayout v h bits order
    let source := eval.tapeSource v h bits order bank replay demands sources mem
    ∃ y, ExecWithin w tapeCode
        (eval.tapeInitial v h bits order bank replay demands sources destination source) y
        (eval.tapeTicks v h bits order bank replay demands) ∧
      (∀ (key : Address v) (i : Fin (fields.width key)),
        y.mem (eval.gatheredAddress v h bits order key + i.val) =
          (eval.sourceWords v h bits order key i).toNat) ∧
      (∀ d ∈ demands, ∀ i : Fin d.width, y.mem (d.destination + i.val) =
        (BitString.zeroExtend (eval.sourceWords v h bits order d.key) i).toNat) ∧
      (∀ (i : Fin replay.rows.length) (j : Fin r),
        y.mem (destination + r * i.val + j.val) = replay.rows[i.val].words j) ∧
      ∀ a, (a < eval.outputBase v h bits order ∨ eval.gatherEnd v h bits order ≤ a) →
        (∀ d ∈ demands, a < d.destination ∨ d.destination + d.width ≤ a) →
        (a < destination ∨ destination + r * replay.rows.length ≤ a) → y.mem a = source a := by
  let base := eval.outputBase v h bits order
  let ending := eval.gatherEnd v h bits order
  let fieldMemory := fun a => if a < base then eval.sourceMemory v h bits order a else mem a
  let pads := demands.map (eval.paddingRequest v h bits order)
  let cutoff := sources.paddingEnd demands.length
  let metadata := Frames.sourceImage Tape.Request.words pads sources.paddingFrames
    fieldMemory
  let source := Frames.sourceImage Row.words replay.rows sources.replaySource metadata
  have framesEnd : sources.paddingFrames + 11 * pads.length = cutoff := by
    simp only [pads, cutoff, TapeSources.paddingEnd, List.length_map]
  have hBase : base ≤ ending := Nat.le_add_right ..
  have hPadBase : sources.paddingFrames ≤ cutoff := Nat.le_add_right ..
  have sourceBefore : ending ≤ sources.replaySource :=
    hGather.trans (hPadBase.trans hDescriptors)
  have sourceAfter (a : ℕ) (before : a < base) :
      source a = eval.sourceMemory v h bits order a := by
    dsimp only [source, metadata]
    rw [Frames.sourceImage_outside _ _ _ _ (Or.inl (before.trans_le
      (hBase.trans sourceBefore))), Frames.sourceImage_outside _ _ _ _
      (Or.inl (before.trans_le (hBase.trans hGather)))]
    exact ite_eq_left before
  obtain ⟨gathered, gatherRun, gatheredRead, gatherFrame⟩ :=
    eval.preparedGather_overlay v h bits order source sourceAfter hOne
      (hEnd.of_le (by change ending ≤ _; omega))
  have padsSeparated : pads.Pairwise (fun a b => a.dst + a.padded ≤ b.dst) :=
    List.pairwise_map.mpr hSeparate
  have padLow (q : Tape.Request) (hq : q ∈ pads) : cutoff ≤ q.dst := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
    exact hLower d hd
  have padHigh (q : Tape.Request) (hq : q ∈ pads) : q.dst + q.padded ≤ sources.replaySource := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
    exact hUpper d hd
  have padSrc (q : Tape.Request) (hq : q ∈ pads) : q.src + q.old ≤ cutoff := by
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hq
    exact (eval.gatheredAddress_end v h bits order d.key).trans (hGather.trans hPadBase)
  have padWords (i : Fin pads.length) (j : Fin 11) :
      gathered.mem (sources.paddingFrames + 11 * i.val + j.val) = pads[i.val].words j := by
    have hi := i.isLt
    have hj := j.isLt
    have before : sources.paddingFrames + 11 * i.val + j.val < sources.replaySource := by omega
    rw [gatherFrame _ (Or.inr (by change ending ≤ _; omega))]
    exact (Frames.sourceImage_outside Row.words replay.rows sources.replaySource metadata
      (Or.inl before)).trans (Frames.sourceImage_read _ _ _ _ i j)
  have padRead (q : Tape.Request) (hq : q ∈ pads) (j : Fin q.old) :
      gathered.mem (q.src + j.val) = (q.bits j).toNat := by
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hq
    exact gatheredRead d.key j
  obtain ⟨padded, padRun, paddedRead, padFrame⟩ := Tape.exec sources.paddingFrames cutoff
    pads gathered.mem padsSeparated framesEnd.le padSrc padLow
    (fun q hq => hEnd.of_le ((padHigh q hq).trans (by omega))) padWords padRead
  have replayWords (i : Fin replay.rows.length) (j : Fin r) :
      padded.mem (sources.replaySource + r * i.val + j.val) = replay.rows[i.val].words j := by
    rw [padFrame _ (fun q hq => Or.inr ((padHigh q hq).trans (by omega))),
      gatherFrame _ (Or.inr (sourceBefore.trans (by omega)))]
    exact Frames.sourceImage_read Row.words replay.rows sources.replaySource metadata i j
  obtain ⟨framed, frameRun, framedRead, finalFrame⟩ :=
    Frames.exec replay.rows sources.replaySource destination padded.mem hFrames hEnd hOne
      replayWords
  obtain ⟨prepared, prepareRun, padView⟩ := ExecWithin.followedBy gatherRun padRun rfl
  obtain ⟨y, run, view⟩ :=
    ExecWithin.followedBy prepareRun frameRun (congrArg Data.mem padView).symm
  have memory : y.mem = framed.mem := congrArg Data.mem view
  refine ⟨y, ?_, ?_, ?_, fun i j => (congrFun memory _).trans (framedRead i j), ?_⟩
  · have startSame :
        Data.banks (Data.banks (TerminalRecordGather.initial 0 n source)
          (Tape.initial sources.paddingFrames pads.length gathered.mem).regs)
          (Frames.initial r replay.rows.length sources.replaySource destination padded.mem).regs =
        eval.tapeInitial v h bits order bank replay demands sources destination source := by
      simp only [tapeInitial, Data.banks, Tape.initial, Frames.initial, pads, List.length_map]
    rw [startSame] at run
    exact run
  · intro key i
    let a := eval.gatheredAddress v h bits order key + i.val
    have ha : a < ending := (Nat.add_lt_add_left i.isLt _).trans_le
      (eval.gatheredAddress_end v h bits order key)
    rw [memory, finalFrame a (Or.inl (ha.trans_le (sourceBefore.trans (by omega)))),
      padFrame a (fun q hq => Or.inl (ha.trans_le ((hGather.trans hPadBase).trans (padLow q hq))))]
    exact gatheredRead key i
  · intro d hd i
    let q := eval.paddingRequest v h bits order d
    have hq : q ∈ pads := List.mem_map.mpr ⟨d, hd, rfl⟩
    have before : q.dst + i.val < destination :=
      ((Nat.add_lt_add_left i.isLt _).trans_le (hUpper d hd)).trans_le (by omega)
    exact (congrFun memory _).trans ((finalFrame _ (Or.inl before)).trans (paddedRead q hq i))
  · intro a hOutside hPadding hDestination
    rw [memory, finalFrame _ hDestination, padFrame _ (fun q hq => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
      exact hPadding d hd), gatherFrame _ hOutside]
    rfl

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction
