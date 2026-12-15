/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketPreparedCallback
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketScalar

/-!
# The private bucket machine on a selected prepared history

The machine reads the numbered record slices from the shared packed tape of
the selected contraction. Its natural output denotes the original local
tensor value in the compressor field.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly.NativeWeightedBucket Butterfly.Layers
open SixPartyLayout.NativeMotifInput

private theorem cast_internal {a b extent exterior : ℕ} (eq : a = b) (cut : Slice extent a) :
    (eq ▸ (.internal cut : FieldRef exterior extent a)) = .internal (eq ▸ cut) := by
  cases eq
  rfl

variable {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
    {place : V → W} {Address : W → Type}
    (eval : PreparedContraction N M place Address) (vertex : W)
    (hidden : eval.Hidden vertex) (edgeBits : (e : F) → BitString (M.width e))
    {count : ℕ} (order : Address vertex ≃ Fin count)
    {h low r k w : ℕ} (bucket : Butterfly.Position h)
    (bits : Butterfly.Arc h → Butterfly.Clock.Port h low r k w → Bool)
    (key : Fin 4 → Address vertex)
    (present : ∀ i, eval.prepare vertex hidden edgeBits (key i) =
      some ⟨inputPortSize h low r k w, fun j => bits (packetArc bucket i) (portIndex.symm j)⟩)

/-- The four input windows start at the actual terminal record addresses. -/
noncomputable def bucketCuts :
    Fin 4 → Slice (eval.sourceLayout vertex hidden edgeBits order).extent
      (inputPortSize h low r k w) :=
  fun i => by
    have word : eval.sourceWord vertex hidden edgeBits (key i) =
        ⟨inputPortSize h low r k w, fun j => bits (packetArc bucket i) (portIndex.symm j)⟩ := by
      rw [sourceWord, present i, Option.getD_some]
    have width : (eval.sourceLayout vertex hidden edgeBits order).width (key i) =
        inputPortSize h low r k w := congrArg Sigma.fst word
    exact width ▸ (eval.sourceLayout vertex hidden edgeBits order).slice (key i)

/-- The bit in a referenced tape cell is the corresponding selected arc bit. -/
theorem bucketCuts_read :
    ∀ i j, (eval.bucketCuts vertex hidden edgeBits order bucket bits key present i).read
      ((eval.sourceLayout vertex hidden edgeBits order).pack
        (eval.sourceWords vertex hidden edgeBits order)) j =
        bits (packetArc bucket i) (portIndex.symm j) := by
  intro i j
  let pack := (eval.sourceLayout vertex hidden edgeBits order).pack
    (eval.sourceWords vertex hidden edgeBits order)
  let arcWord : BitString (inputPortSize h low r k w) :=
    fun q => bits (packetArc bucket i) (portIndex.symm q)
  have eq := eval.read_preparedRef vertex hidden edgeBits order (Fin.elim0 : BitString 0)
    (key i) arcWord (present i)
  have reference : eval.preparedRef (outside := 0) vertex hidden edgeBits order
      (key i) arcWord (present i) =
        .internal (eval.bucketCuts vertex hidden edgeBits order bucket bits key present i) := by
    unfold preparedRef FieldTape.internalRefOfWidth FieldTape.internalRef bucketCuts
    exact cast_internal _ _
  rw [reference] at eq
  change (eval.bucketCuts vertex hidden edgeBits order bucket bits key present i).read pack j = _
  exact congrFun eq j

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers Butterfly.NativeWeightedBucket
open Butterfly.Chronological.Fetch Turing.MultiTapeTM
open SixPartyLayout.NativeMotifInput

open Geometry SixPartyLayout PortRefresh RotationMap

/-- One fixed binary machine evaluates the cursor-zero contribution of the
original clock in the selected recursive contraction. The request uses its
shared prepared history. Its slices and field values come from the original
owner and its four terminal keys. -/
theorem exists_prepared_history_bucket_machine :
    ∃ (n₀ tapes : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM tapes Bool Q),
      ∀ {j s out low t r k w m count : ℕ} {K W E : Type} [Field K]
        (n : ℕ) (hh : 2 ≤ shrinkBits j s) (hd : 2 ≤ 2 ^ j)
        {B : Level (shrinkBits j s * 2 ^ tagBits (2 ^ j)) out s}
        (step : ShrinkVertexStep (paddedButterflyLevel hh (2 ^ j)) B)
        (v : NumberedPosition (shrinkBits j s * 2 ^ tagBits (2 ^ j)) s)
        {final : RecordFamily W}
        (sourceRecords : RecordFamily (NumberedPosition (shrinkBits j s) (shrinkBits j s)))
        {place : NumberedPosition (shrinkBits j s * 2 ^ tagBits (2 ^ j)) s → W}
        (later : RecordTransfer (step.terminalRecords sourceRecords) final place)
        (terminal : W) (owner : place v = terminal) (u : {u // step.place u = v})
        (hOwner : u.val.1.val = 0)
        (order : final.Address terminal ≃ Fin count)
        (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
        (p : List (Jobs.Instruction .exact r))
        (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
        (cover : advice.length + t ≤ 2 ^ (shrinkBits j s + low))
        (dense : ∀ q : Fin advice.length, (advice[q]).1.val = q.val)
        (start : RowAdjacency.Row r k)
        (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238)
        (memoryScratch : Data 89)
        {src dst : E → W} {M : WidthNetwork src dst K},
        let h := shrinkBits j s
        let pre := Clock.literals h low t advice
        let cap := Clock.length_literals advice cover
        let source := paddedButterflyPhysicalNetwork hh hd pre cap cmp control alu p start
          (fun a => (BucketTerminal.haltOne a : K))
        ∀ (term : step.geometry.PackedTerm (step.inputNetwork source) step.layout out
              (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
          (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork source) term)
          (recent : PreparedContraction (step.outputNumbering.network term.network)
            M place final.Address)
          (recentHidden : recent.Hidden terminal)
          (initialHidden : (mid : {z // place z = terminal}) →
            step.PreparedHidden source term mid.val)
          (edgeBits : (e : E) → BitString (M.width e)),
          let first : PreparedContraction source (step.outputNumbering.network term.network)
              step.place (step.terminalRecords sourceRecords).Address :=
            (step.preparedTerm source term S grid).rekey (fun _ => Sum.inl)
              (fun _ => Sum.elim some (fun _ => none))
          let combined := first.append recent later.embedAt later.recover
          let hidden : combined.Hidden terminal := (recentHidden, initialHidden)
          let original := (PreparedContraction.composeFiber step.place place terminal).symm
            ⟨⟨v, owner⟩, u⟩
          let words := combined.oldAssignment terminal hidden edgeBits original
          let bucket := (numberedButterflyPosition h).symm u.val
          let bits := readPaddedButterflyBits hd words
          let ports := butterflyPortSlot hd
          let key := step.bucketPortKey v sourceRecords later terminal owner u ports ports
          let present := ShrinkVertexStep.prepare_paddedBucketPorts hh hd step v sourceRecords
            later terminal owner u pre cap cmp control alu p start
            (fun a => (BucketTerminal.haltOne a : K)) term S grid recent recentHidden
            initialHidden edgeBits
          let layout := combined.sourceLayout terminal hidden edgeBits order
          let packed := layout.pack (combined.sourceWords terminal hidden edgeBits order)
          let cut := combined.bucketCuts terminal hidden edgeBits order bucket bits key present
          let slice := Clock.bucketAdvice h low t advice bucket.2
          let fixedAt := inputFixed h low r k w
          let tape := inputClip h low r k w
          let L := instructionArea h low r k w slice.length p.length
          let dispatch := ProgramTape.backend L
          let head := (initialWith dispatch bucket low t r k inputBase fixedAt tape advice
            (fun _ => 0) offsetScratch columnScratch eventScratch memoryScratch).regs
          let frame := (historyRawFrame h low head start slice p cut, List.ofFn packed)
          let T := 3878 + serializedTicks bucket low t r k w advice.length
          n₀ ≤ n → 16 ≤ n → Fits m (fixedAt + 2 * (h + low)) →
          Fits m ((frameWords frame).length + 1) →
          (∀ i, Fits m (head i)) →
          Fits m (2 ^ (h + low)) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
          Fits m (Chronological.Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
          (∀ ins ∈ p, FitsFields m (fields (some ins))) →
          (frameWords frame).length + 1 ≤ n ^ 2 → T ≤ n ^ 2 →
          m + 1 ≤ n → layout.extent ≤ n ^ 2 →
          let last := tm.runFrom (tm.initCfg (requestEncoding (m, T, frame))) (n ^ 20)
          ∃ value : ℕ, value ≤ 1 ∧ last.Halted ∧ last.output = encNat value ∧
            (value : K) = source.tensor original.val words := by
  obtain ⟨n₀, tapes, Q, finite, tm, machine⟩ := exists_history_private_machine
  refine ⟨n₀, tapes, Q, finite, tm, ?_⟩
  intro j s out low t r k w m count K W E field n hh hd B step v final sourceRecords place
    later terminal owner u hOwner order cmp control alu p advice cover dense start
    offsetScratch columnScratch eventScratch memoryScratch src dst M h pre cap source
    term S grid recent recentHidden initialHidden edgeBits first combined hidden original words
    bucket bits ports key present layout packed cut slice fixedAt tape L dispatch head frame T
    threshold h16 room endFit regs timeFit rows kFit wFit arith pow small fieldsFit cells ticks
    width history last
  have hv : bucket.1.val = 0 := hOwner
  have read := combined.bucketCuts_read terminal hidden edgeBits order bucket bits key present
  obtain ⟨halt, output⟩ := machine n bucket hv cmp control alu p advice cover dense start
    offsetScratch columnScratch eventScratch memoryScratch bits cut packed read threshold h16
    room endFit regs timeFit rows kFit wFit arith pow small fieldsFit cells ticks width history
  refine ⟨_, physicalBucketTensor_haltOne_le_one advice cover cmp control alu p start bucket hv
    bits, halt, output, ?_⟩
  have position : numberedButterflyPosition h bucket = original.val := Equiv.apply_symm_apply _ _
  change (_ : K) = (paddedButterflyPhysicalNetwork hh hd pre cap cmp control alu p start
    (fun a => (BucketTerminal.haltOne a : K))).tensor original.val words
  rw [← position]
  exact (physicalBucketTensor_natCast (R := K) advice cover cmp control alu p start
    BucketTerminal.haltOne bucket hv bits).trans
      (paddedButterflyPhysicalNetwork_tensor hh hd pre cap cmp control alu p start
        (fun a => (BucketTerminal.haltOne a : K)) bucket words).symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
