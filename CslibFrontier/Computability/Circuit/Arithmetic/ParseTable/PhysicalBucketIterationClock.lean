/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketPreparedClock
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketCallbackGeometry
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalButterflyNumbering
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalButterflyWidthNetwork

/-!
# The original bucket callback in the weighted iteration

The private machine reads four slices of the packed history at the exact
records carried through the selected shrinking and refresh composition.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers Butterfly.NativeWeightedBucket
open Butterfly.Chronological.Fetch Turing.MultiTapeTM
open SixPartyLayout.NativeMotifInput ShrinkVertexStep

namespace OriginalPortRecords

/-- The four covered half-ports carry precisely the words of the actual
butterfly callback on the selected original assignment. -/
theorem paddedBucketRead {h d low t r k w : ℕ} {K W E : Type} [CommSemiring K]
    (hh : 2 ≤ h) (hd : 2 ≤ d)
    (pre : List (BitString (EventOutput.outputWidth w))) (cap : pre.length + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (start : RowAdjacency.Row r k) (g : Result r → K)
    {src dst : E → W} {M : WidthNetwork src dst K} {place : NumberedPosition h h → W}
    {records : RecordFamily W}
    {eval : PreparedContraction
      (paddedButterflyPhysicalNetwork hh hd pre cap cmp control alu p start g)
      M place records.Address}
    (ports : OriginalPortRecords eval) (v : W) (hidden : eval.Hidden v)
    (edgeBits : (a : E) → BitString (M.width a)) (u : {u // place u = v}) :
    let bucket := (numberedButterflyPosition h).symm u.val
    let bits := readPaddedButterflyBits hd (eval.oldAssignment v hidden edgeBits u)
    let slots := butterflyPortSlot hd
    ∀ i : Fin 4, eval.prepare v hidden edgeBits (ports.key v u (bucketHalfSlot slots slots i)) =
      some ⟨inputPortSize h low r k w,
        fun j => bits (packetArc bucket i) (portIndex.symm j)⟩ := by
  intro bucket bits slots i
  let slot := bucketHalfSlot slots slots i
  let words := eval.oldAssignment v hidden edgeBits u
  have hSite : numberedButterflyPosition h bucket = u.val := Equiv.apply_symm_apply _ _
  have hArc : (paddedButterflyLevel hh d).halfArc u.val slot =
      numberedButterflyArc hd (packetArc bucket i) := calc
    _ = paddedButterflyHalfArc hh bucket slot := by
      rw [paddedButterflyHalfArc, hSite]
      rfl
    _ = _ := paddedButterfly_bucket_arcs hh hd bucket i
  refine (ports.read_at v hidden edgeBits u slot).trans ?_
  change some (⟨paddedButterflyWidth _ ((paddedButterflyLevel hh d).halfArc u.val slot),
    words ((paddedButterflyLevel hh d).halfArc u.val slot)⟩ : PreparedWord) = _
  rw [hArc]
  apply congrArg some
  let word := readPaddedButterflyWord hd words (packetArc bucket i)
  have hWord : (fun j => bits (packetArc bucket i) (portIndex.symm j)) = word := by
    funext j
    change word (portIndex (portIndex.symm j)) = word j
    rw [Equiv.apply_symm_apply]
  rw [hWord]
  exact (ShrinkVertexStep.transport_packedWord (fun x : ℕ => x)
    (paddedButterflyWidth_numbered hd (inputPortSize h low r k w) _) _).symm

end OriginalPortRecords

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

/-- The fixed binary machine evaluates every cursor-zero original occurrence
in this selected prepared contraction, under the stated size and clock bounds.
The input includes the shared history packed in the supplied record order. -/
@[expose] def VerifiesPreparedBucket {tapes : ℕ} {Q : Type}
    (threshold : ℕ) (tm : Turing.MultiTapeTM tapes Bool Q)
    (eval : PreparedContraction sourceClock M place records.Address)
    (ports : OriginalPortRecords eval) : Prop :=
  ∀ {m count : ℕ} (n : ℕ) (v : W) (hidden : eval.Hidden v)
    (edgeBits : (a : E) → BitString (M.width a)) (u : {u // place u = v})
    (order : records.Address v ≃ Fin count)
    (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238)
    (memoryScratch : Data 89),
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
    let L := instructionArea h low r k w slice.length p.length
    let dispatch := ProgramTape.backend L
    let head := (initialWith dispatch bucket low t r k inputBase fixedAt tape advice
      (fun _ => 0) offsetScratch columnScratch eventScratch memoryScratch).regs
    let frame := (historyRawFrame h low head start slice p cut, List.ofFn packed)
    let T := 3878 + serializedTicks bucket low t r k w advice.length
    u.val.1.val = 0 → (∀ q : Fin advice.length, (advice[q]).1.val = q.val) →
    threshold ≤ n → 16 ≤ n → Fits m (fixedAt + 2 * (h + low)) →
    Fits m ((frameWords frame).length + 1) →
    (∀ i, Fits m (head i)) →
    Fits m (2 ^ (h + low)) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
    Fits m (Chronological.Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
    (∀ ins ∈ p, FitsFields m (fields (some ins))) →
    (frameWords frame).length + 1 ≤ n ^ 2 → T ≤ n ^ 2 →
    m + 1 ≤ n → layout.extent ≤ n ^ 2 →
    let last := tm.runFrom (tm.initCfg (requestEncoding (m, T, frame))) (n ^ 20)
    ∃ value : ℕ, value ≤ 1 ∧ last.Halted ∧ last.output = encNat value ∧
      (value : K) = (sourceClock).tensor u.val words

end Machine

/-- A single machine serves every prepared contraction of the padded clock
that retains its original physical port records. -/
theorem exists_machine_verifiesPreparedBucket :
    ∃ (threshold tapes : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM tapes Bool Q),
      ∀ {h d low t r k w : ℕ} {K W E : Type} [Field K]
        (hh : 2 ≤ h) (hd : 2 ≤ d)
        (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
        (p : List (Jobs.Instruction .exact r))
        (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
        (cover : advice.length + t ≤ 2 ^ (h + low))
        (start : RowAdjacency.Row r k)
        {src dst : E → W} {M : WidthNetwork src dst K} {place : NumberedPosition h h → W}
        {records : RecordFamily W}
        (eval : PreparedContraction (paddedButterflyPhysicalNetwork hh hd
          (Clock.literals h low t advice) (Clock.length_literals advice cover) cmp control alu p
          start (fun a => (BucketTerminal.haltOne a : K))) M place records.Address)
        (ports : OriginalPortRecords eval),
          VerifiesPreparedBucket hh hd cmp control alu p advice cover start
            threshold tm eval ports := by
  obtain ⟨threshold, tapes, Q, finite, tm, machine⟩ := exists_history_private_machine
  refine ⟨threshold, tapes, Q, finite, tm, ?_⟩
  intro h d low t r k w K W E field hh hd cmp control alu p advice cover start src dst M place
    records eval ports
  unfold VerifiesPreparedBucket
  intro m count n v hidden edgeBits u order offsetScratch columnScratch eventScratch
    memoryScratch bucket words bits slots key layout packed read cut slice fixedAt tape L dispatch
    head frame T hOwner dense hThreshold h16 room endFit regs timeFit rows kFit wFit arith pow
    small fieldsFit
    cells ticks width history last
  have hv : bucket.1.val = 0 := hOwner
  have cuts := eval.bucketCuts_read v hidden edgeBits order bucket bits key read
  obtain ⟨halt, output⟩ := machine n bucket hv cmp control alu p advice cover dense start
    offsetScratch columnScratch eventScratch memoryScratch bits cut packed cuts hThreshold h16
    room endFit regs timeFit rows kFit wFit arith pow small fieldsFit cells ticks width history
  refine ⟨_, physicalBucketTensor_haltOne_le_one advice cover cmp control alu p start bucket hv
    bits, halt, output, ?_⟩
  have position : numberedButterflyPosition h bucket = u.val := Equiv.apply_symm_apply _ _
  rw [← position]
  exact (physicalBucketTensor_natCast (R := K) advice cover cmp control alu p start
    BucketTerminal.haltOne bucket hv bits).trans
      (paddedButterflyPhysicalNetwork_tensor hh hd (Clock.literals h low t advice)
        (Clock.length_literals advice cover) cmp control alu p start
        (fun a => (BucketTerminal.haltOne a : K)) bucket words).symm

namespace BlockTables

open Geometry Finset Compressor

/-- For the actual weighted iteration of the padded physical clock, every
selected evaluation retains its refresh coverage and is verified at every
cursor-zero original occurrence by one common fixed private machine. -/
theorem exists_weightedIteration_verifiedBuckets :
    ∃ (threshold tapes : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM tapes Bool Q),
      ∀ {K D : Type} [Field K] [Fintype D] [DecidableEq D] [Nonempty D]
        (B : BlockTables K D) (valid : B.Valid) (suffix depth : ℕ) (positive : 0 < depth)
        {low t r k w : ℕ}
        (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
        (p : List (Jobs.Instruction .exact r))
        (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
        (cover : advice.length + t ≤ 2 ^ (B.inputLanes suffix depth + low))
        (start : RowAdjacency.Row r k),
        let h := B.inputLanes suffix depth
        let hh := B.inputLanes_two_le valid suffix depth positive
        let hd := B.butterfly_input_degree valid
        let pre := Clock.literals h low t advice
        let cap := Clock.length_literals advice cover
        let L := paddedButterflyLevel hh B.degree
        let N := paddedButterflyPhysicalNetwork hh hd pre cap cmp control alu p start
          (fun a => (BucketTerminal.haltOne a : K))
        ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.outputBases depth h) B.degree suffix)
          (M : (i : I) → (F i).Network K)
          (placement : (i : I) → VertexIteration B suffix depth L (F i)),
          (Clock.physicalNetwork pre cap cmp control alu p start
            (fun a => (BucketTerminal.haltOne a : K))).contraction = ∑ i, (M i).value ∧
          (∀ i v, Nat.card {u // (placement i).place u = v} = divisor B.degrees ^ depth) ∧
          (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (B.kernelGrowth ^ depth))) ∧
          (∀ i, EnergyPath (divisor B.degrees) B.charge depth (h * 2 ^ h : ℕ)
            N.energy (B.outputBases depth h * 2 ^ suffix : ℕ) (M i).energy) ∧
          (∀ i e, (M i).width e + 1 ≤
            B.fieldGrowth ^ depth * (inputPortSize h low r k w + 1)) ∧
          ∀ i old, ∃ (eval : PreparedContraction N (M i) (placement i).place
                ((placement i).terminalRecords old).Address) (ports : OriginalPortRecords eval),
            Nonempty (AddressedEvaluation N (M i) (placement i).place
                ((placement i).terminalRecords old).Address ×
              RefreshNumbering.Coverage (degree := B.degree) (graph := B.graph) eval
                ((placement i).recordTransfer old) (placement i).refreshOrigins) ∧
            eval.BoundsFieldWidths (B.kernelGrowth ^ depth) ∧
            VerifiesPreparedBucket hh hd cmp control alu p advice cover start
              threshold tm eval ports := by
  obtain ⟨threshold, tapes, Q, finite, tm, verify⟩ := exists_machine_verifiesPreparedBucket
  refine ⟨threshold, tapes, Q, finite, tm, ?_⟩
  intro K D field finiteD decidable nonempty B valid suffix depth positive low t r k w
    cmp control alu p advice cover start h hh hd pre cap L N
  obtain ⟨I, finiteI, F, M, placement, total, fibers, kernel, evaluations, energy, widths⟩ :=
    B.weighted_iteration_with_ports valid suffix depth (Nat.zero_lt_two.trans_le hh) L N
  have hWidth (a) : N.width a ≤ inputPortSize h low r k w :=
    paddedButterflyWidth_le _ a
  have hTotal := paddedButterflyPhysicalNetwork_value hh hd pre cap cmp control alu p start
    (fun a => (BucketTerminal.haltOne a : K))
  refine ⟨I, finiteI, F, M, placement, hTotal.symm.trans total, fibers, kernel, energy,
    widths _ hWidth, ?_⟩
  intro i old
  obtain ⟨eval, addressed, covered, ports, fields⟩ := evaluations i old
  exact ⟨eval, ports positive, ⟨addressed, covered⟩, fields.down,
    verify hh hd cmp control alu p advice cover start eval (ports positive)⟩

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
