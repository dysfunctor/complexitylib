/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketIterationClock
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryTerminalRecords
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketPreparedClock

/-!
# Resource bounds for the selected history bucket

The terminal address type fixes the record count before any hidden choice.
The selected words determine the physical tape extent and prefix offsets.
The public clock dimensions bound the expanded native frame and clock.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly.NativeWeightedBucket Butterfly.Layers
open SixPartyLayout.NativeMotifInput

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
  {place : V → W} {Address : W → Type}
  (eval : PreparedContraction N M place Address) (v : W)
  (hidden : eval.Hidden v) (edgeBits : (a : F) → BitString (M.width a))
  {count : ℕ} (order : Address v ≃ Fin count)
  {h low r k w : ℕ} (bucket : Butterfly.Position h)
  (bits : Butterfly.Arc h → Butterfly.Clock.Port h low r k w → Bool)
  (key : Fin 4 → Address v)
  (present : ∀ i, eval.prepare v hidden edgeBits (key i) =
    some ⟨inputPortSize h low r k w, fun j => bits (packetArc bucket i) (portIndex.symm j)⟩)

private theorem castSlice_start {extent a b : ℕ} (cut : Slice extent a) (eq : a = b) :
    (eq ▸ cut : Slice extent b).start = cut.start := by
  cases eq
  rfl

/-- A bucket reference uses exactly the prefix offset of its actual terminal key. -/
theorem bucketCuts_start (i : Fin 4) :
    let layout := eval.sourceLayout v hidden edgeBits order
    (eval.bucketCuts v hidden edgeBits order bucket bits key present i).start =
      Packing.offset layout.lengths id (order (key i)) := by
  intro layout
  unfold bucketCuts
  exact (castSlice_start _ _).trans (layout.slice_start (key i))

/-- The selected four references fit in the charged history tape even when
other records have different widths or are empty. -/
theorem bucketCuts_end_le (maximum : ℕ)
    (bound : ∀ a, (eval.sourceLayout v hidden edgeBits order).width a ≤ maximum)
    (i : Fin 4) :
    (eval.bucketCuts v hidden edgeBits order bucket bits key present i).start +
      inputPortSize h low r k w ≤ count * maximum :=
  ((eval.bucketCuts v hidden edgeBits order bucket bits key present i).endpoint).trans
    ((eval.sourceLayout v hidden edgeBits order).extent_le maximum bound)

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables.VertexIteration

open SixPartyLayout.NativeMotifInput

/-- The same terminal numbering works for every hidden choice and any
pointwise width bound for its actual prepared records. -/
theorem exists_boundedSourceLayout {K D : Type} [CommSemiring K] [Fintype D]
    {B : BlockTables K D} {suffix depth n : ℕ}
    {L : Level n B.degree (B.inputLanes suffix depth)}
    {F : Level (B.outputBases depth n) B.degree suffix}
    (history : VertexIteration B suffix depth L F) (N : L.Network K) (M : F.Network K)
    (eval : PreparedContraction N M history.place
      (history.terminalRecords (RecordFamily.original _)).Address)
    (v : NumberedPosition (B.outputBases depth n) suffix) :
    ∃ count ≤ B.contractionGrowth ^ depth,
      ∃ order : (history.terminalRecords (RecordFamily.original _)).Address v ≃ Fin count,
        ∀ (hidden : eval.Hidden v) (bits : (e : Arc _ _ _) → BitString (M.width e))
          (maximum : ℕ),
          let layout := eval.sourceLayout v hidden bits order
          (∀ key, layout.width key ≤ maximum) →
          layout.extent ≤ B.contractionGrowth ^ depth * maximum ∧
          ∀ key, (layout.slice key).start + layout.width key ≤
            B.contractionGrowth ^ depth * maximum := by
  obtain ⟨count, hCount, ⟨order⟩⟩ := history.exists_terminalRecordNumbering v
  refine ⟨count, hCount, order, ?_⟩
  intro hidden bits maximum layout bound
  have size := (layout.extent_le maximum bound).trans (Nat.mul_le_mul_right maximum hCount)
  exact ⟨size, fun key => (layout.slice key).endpoint.trans size⟩

/-- The selected kernel certificate and the actual address count give one
bound on the packed tape for all hidden choices. -/
theorem exists_kernelBoundedSourceLayout {K D : Type} [CommSemiring K] [Fintype D]
    {B : BlockTables K D} {suffix depth n : ℕ}
    {L : Level n B.degree (B.inputLanes suffix depth)}
    {F : Level (B.outputBases depth n) B.degree suffix}
    (history : VertexIteration B suffix depth L F) (N : L.Network K) (M : F.Network K)
    (eval : PreparedContraction N M history.place
      (history.terminalRecords (RecordFamily.original _)).Address)
    (bounded : eval.BoundsFieldWidths (B.kernelGrowth ^ depth))
    (v : NumberedPosition (B.outputBases depth n) suffix)
    {maximum : ℕ} (incoming : ∀ e, N.width e ≤ maximum) :
    ∃ count ≤ B.contractionGrowth ^ depth,
      ∃ order : (history.terminalRecords (RecordFamily.original _)).Address v ≃ Fin count,
        ∀ (hidden : eval.Hidden v) (bits : (e : Arc _ _ _) → BitString (M.width e)),
          let layout := eval.sourceLayout v hidden bits order
          let width := B.kernelGrowth ^ depth * (maximum + 1)
          (∀ key, layout.width key ≤ width) ∧
          layout.extent ≤ B.contractionGrowth ^ depth * width := by
  obtain ⟨count, hCount, order, sized⟩ := history.exists_boundedSourceLayout N M eval v
  refine ⟨count, hCount, order, ?_⟩
  intro hidden bits layout width
  have each (key) : layout.width key ≤ width :=
    bounded (maximum + 1) (Nat.succ_pos _) (fun e => Nat.add_le_add_right (incoming e) 1)
      v hidden bits key
  exact ⟨each, (sized hidden bits width each).1⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables.VertexIteration

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers Butterfly.NativeWeightedBucket
open Butterfly.Chronological.Fetch Turing.MultiTapeTM
open SixPartyLayout.NativeMotifInput ShrinkVertexStep

section Machine

variable {h d low t r k w : ℕ} {K W E : Type} [Field K]
  (hh : 2 ≤ h) (hd : 2 ≤ d)
  (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
  (p : List (Jobs.Instruction .exact r))
  (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
  (cover : advice.length + t ≤ 2 ^ (h + low))
  (start : RowAdjacency.Row r k)
  {src dst : E → W} {M : WidthNetwork src dst K} {place : NumberedPosition h h → W}
  {records : RecordFamily W}

local notation "sourceClock" =>
  paddedButterflyPhysicalNetwork hh hd (Clock.literals h low t advice)
    (Clock.length_literals advice cover) cmp control alu p start
    (fun a => (BucketTerminal.haltOne a : K))

/-- Invoke the fixed private machine using the numerical public dimensions and
a bound on the total packed width. All header registers and frame addresses
are fitted at the private width, and the actual four record slices lie within
the charged history tape. -/
theorem VerifiesPreparedBucket.run_of_dimensions {tapes : ℕ} {Q : Type}
    {threshold : ℕ} {tm : Turing.MultiTapeTM tapes Bool Q}
    {eval : PreparedContraction sourceClock M place records.Address}
    {ports : OriginalPortRecords eval}
    (verified : VerifiesPreparedBucket hh hd cmp control alu p advice cover start
      threshold tm eval ports)
    {n count maximum : ℕ} (v : W) (hidden : eval.Hidden v)
    (edgeBits : (a : E) → BitString (M.width a)) (u : {u // place u = v})
    (order : records.Address v ≃ Fin count)
    (hOwner : u.val.1.val = 0) (dense : ∀ q : Fin advice.length, (advice[q]).1.val = q.val)
    (hThreshold : threshold ≤ n) (h16 : 16 ≤ n)
    (hGeometry : Fits w (8 * inputPortSize h low r k w + 2 * (h + low)))
    (hDepth : h + low ≤ w + 1) (hBus : k ≤ w + 5)
    (hBase : inputBase ≤ 2 ^ w) (hArity : r + 2 ≤ 2 ^ w) (hProgram : 4 * p.length ≤ 2 ^ w)
    (hOpcodes : ∀ ins ∈ p, FitsFields (2 * w + 16) (fields (some ins)))
    (hCells : inputBase + 6 * inputPortSize h low r k w + 4 * p.length ≤ n ^ 2)
    (hTicks : 3878 + 3000 * ((r + 2) * inputPortSize h low r k w) ≤ n ^ 2)
    (hWidth : 2 * w + 17 ≤ n) (hHistory : count * maximum ≤ n ^ 2)
    (hRecords : ∀ a, (eval.sourceLayout v hidden edgeBits order).width a ≤ maximum) :
    let bucket := (numberedButterflyPosition h).symm u.val
    let words := eval.oldAssignment v hidden edgeBits u
    let bits := readPaddedButterflyBits hd words
    let slots := butterflyPortSlot hd
    let key (i : Fin 4) := ports.key v u (bucketHalfSlot slots slots i)
    let layout := eval.sourceLayout v hidden edgeBits order
    let packed := layout.pack (eval.sourceWords v hidden edgeBits order)
    let read := ports.paddedBucketRead hh hd (Clock.literals h low t advice)
      (Clock.length_literals advice cover) cmp control alu p start
      (fun a => (BucketTerminal.haltOne a : K)) v hidden edgeBits u
    let cut := eval.bucketCuts v hidden edgeBits order bucket bits key read
    let slice := Clock.bucketAdvice h low t advice bucket.2
    let fixedAt := inputFixed h low r k w
    let tape := inputClip h low r k w
    let dispatch := ProgramTape.backend (instructionArea h low r k w slice.length p.length)
    let zero q : Data q := ⟨fun _ => 0, fun _ => 0⟩
    let head := (initialWith dispatch bucket low t r k inputBase fixedAt tape advice
      (fun _ => 0) (zero 267) (zero 544) (zero 238) (zero 89)).regs
    let frame := (historyRawFrame h low head start slice p cut, List.ofFn packed)
    let T := 3878 + serializedTicks bucket low t r k w advice.length
    let last := tm.runFrom (tm.initCfg (requestEncoding (2 * w + 16, T, frame))) (n ^ 20)
    (∀ i, (cut i).start = Packing.offset layout.lengths id (order (key i)) ∧
      (cut i).start + inputPortSize h low r k w ≤ n ^ 2) ∧
    ∃ value : ℕ, value ≤ 1 ∧ last.Halted ∧ last.output = encNat value ∧
      (value : K) = (sourceClock).tensor u.val words := by
  intro bucket words bits slots key layout packed read cut slice fixedAt tape dispatch zero head
    frame T last
  have reads := eval.bucketCuts_read v hidden edgeBits order bucket bits key read
  have size : layout.extent ≤ n ^ 2 := (layout.extent_le maximum hRecords).trans hHistory
  refine ⟨fun i => ⟨eval.bucketCuts_start v hidden edgeBits order bucket bits key read i,
    (cut i).endpoint.trans size⟩, ?_⟩
  let m := 2 * w + 16
  have hWide : Fits m (32 * 2 ^ w) := calc
    _ < 64 * 2 ^ w := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
    _ = 2 ^ (w + 6) := by rw [Nat.pow_add]; ring
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by dsimp only [m]; omega)
  have hCap (a : ℕ) (ha : a ≤ w + 5) : Fits m (2 ^ a) := hWide.of_le
    ((Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans_eq (by rw [Nat.pow_add]; ring))
  have hRoom : Fits m (fixedAt + 2 * (h + low)) := hWide.of_le (by
    change inputBase + 4 * inputPortSize h low r k w + 2 * (h + low) ≤ _
    have geometry := hGeometry.le
    omega)
  have hHead : ∀ i, Fits m (head i) :=
    serialized_registers_fit bucket p.length advice (fun _ => 0) cover hGeometry hDepth hBus
      hBase hArity hProgram
  have hFrame : (frameWords frame).length + 1 ≤
      inputBase + 6 * inputPortSize h low r k w + 4 * p.length := by
    let arcs := List.ofFn (packetArc bucket)
    have covers (i : Fin 4) : packetArc bucket i ∈ arcs := List.mem_ofFn.mpr ⟨i, rfl⟩
    rw [historyRawFrame_length head bucket start slice p cut packed bits reads,
      ← programRawFrame_length head bucket arcs covers start slice p bits]
    exact programRawFrame_length_le (t := t) head bucket arcs covers start advice p bits
  have hEnd : Fits m ((frameWords frame).length + 1) := hWide.of_le (hFrame.trans (by
    have geometry := hGeometry.le
    omega))
  have hArityFit : Fits m (r + 2) :=
    hWide.of_le (hArity.trans (Nat.le_mul_of_pos_left _ (by decide)))
  have hTime : T ≤ n ^ 2 :=
    (Nat.add_le_add_left (serializedTicks_le_portSize bucket low t r k w advice.length) _).trans
      hTicks
  exact verified n v hidden edgeBits u order (zero 267) (zero 544) (zero 238) (zero 89)
    hOwner dense hThreshold h16 hRoom hEnd hHead (hCap _ (by omega)) hArityFit (by omega)
    (by omega) (arithmetic_budget_fits_privateWidth w) (hCap _ hBus)
    ((show Fits 4 13 by decide).mono (by omega)) hOpcodes
    (hFrame.trans hCells) hTime hWidth size

end Machine

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
