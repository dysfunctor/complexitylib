/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PreparedNativeGraph
import all CslibFrontier.Computability.WordRAM.Trace.PreparedNativeGraph
import all CslibFrontier.Computability.WordRAM.Trace.PreparedProcessorFrames
import all CslibFrontier.Computability.WordRAM.Trace.NativePublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.PreparedGraphCheckers
import all CslibFrontier.Computability.WordRAM.Trace.PackedPublicCount

/-!
# The complete native checker and private input rectangle

The fixed program emits the matching and the full checker words from the
normalized public description. It then writes the private words into the
remainder of the requested rectangle, with blank payloads for the links.

The address plan has exactly the requested number of processor words. The
literal preparation time is bounded by a fixed linear function of the full bit
reservation and the two signed headers.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Jobs Jobs.CheckerPins Jobs.PinBaseline ConsumerIngress
open scoped Nat

variable {n o : ℕ} (c : Circuit signature n o)

/-- Layout of the reserved processor rectangle and its preceding source headers. -/
structure Rectangle where
  /-- Base of the compiled private header. -/
  privateHeader : ℕ
  /-- Base of the compiled public checker header. -/
  checkerHeader : ℕ
  /-- Base of the normalized circuit source rows. -/
  circuitBase : ℕ
  /-- Start of the physical checker words. -/
  checkerBase : ℕ
  /-- Start of the private words, after the last checker word. -/
  privateBase : ℕ
  /-- Number of checker words. -/
  checkerCount : ℕ
  /-- Number of all remaining words, used for the private chunks and blank padding. -/
  privateCount : ℕ

/-- The private and checker prefixes precede the normalized word tapes. The private
rectangle fills the rest of the full reservation. -/
@[expose] def rectangle (checker processor : Desc) (src width R : ℕ) : Rectangle :=
  let h := src + (processorSlotPrefix processor width).length
  let b := h + (delimit (eDesc checker)).length
  let N := nativeLayout c b
  let P := preparedCheckerLayout c h b width
  let k := Prepared.words c P
  ⟨src, h, b, N.pins, N.pins + k * width, k, R - k⟩

private abbrev graphBank : Fin 107 ↪ Fin 147 := Fin.castAddEmb 40
private abbrev privateBank : Fin 40 ↪ Fin 147 := Fin.natAddEmb 107

/-- One fixed native program prepares matching, checker words, and all reserved private words. -/
def rectangleCode (checker processor : Desc) : Code .exact 147 :=
  .seq ((preparedGraphCode checker).rename graphBank)
    ((preparePrivateFrames processor).rename privateBank)

/-- Initialize the two disjoint stages from the reservation parameters. -/
@[expose] def rectangleInitial (checker processor : Desc) (src width R : ℕ)
    (m : ℕ → ℕ) : Data 147 :=
  let L := rectangle c checker processor src width R
  ⟨Fin.append (preparedGraphInitial c checker L.checkerHeader L.circuitBase width m).regs
    (preparePrivateInitial processor width L.privateCount L.privateHeader L.privateBase m).regs, m⟩

/-- The initial register contents depend only on the layout. -/
theorem rectangleInitial_withMem (checker processor : Desc) (src width R : ℕ) (m m' : ℕ → ℕ) :
    (⟨(rectangleInitial c checker processor src width R m).regs, m'⟩ : Data 147) =
      rectangleInitial c checker processor src width R m' := by
  rfl

private theorem initial_graph (checker processor : Desc) (src width R : ℕ) (m : ℕ → ℕ) :
    let L := rectangle c checker processor src width R
    (rectangleInitial c checker processor src width R m).comap graphBank =
      preparedGraphInitial c checker L.checkerHeader L.circuitBase width m := by
  dsimp only
  ext i : 2
  · simp [rectangleInitial, Fin.castAddEmb]
  · rfl

private theorem initial_private (checker processor : Desc) (src width R : ℕ) (m : ℕ → ℕ) :
    let L := rectangle c checker processor src width R
    (rectangleInitial c checker processor src width R m).comap privateBank =
      preparePrivateInitial processor width L.privateCount L.privateHeader L.privateBase m := by
  dsimp only
  ext i : 2
  · exact Fin.append_right _ _ _
  · rfl

private theorem separated (i : Fin 107) (j : Fin 40) : graphBank i ≠ privateBank j := by
  intro he
  have hv := congrArg Fin.val he
  change i.val = 107 + j.val at hv
  omega

/-- The full physical reservation ends at precisely the requested capacity. -/
theorem rectangle_end (checker processor : Desc) (src width R : ℕ)
    (hcheck : (rectangle c checker processor src width R).checkerCount ≤ R) :
    let L := rectangle c checker processor src width R
    L.privateBase + L.privateCount * width = L.checkerBase + R * width := by
  let L := rectangle c checker processor src width R
  have h : L.checkerCount + L.privateCount = R := by
    change L.checkerCount + (R - L.checkerCount) = R
    exact Nat.add_sub_of_le hcheck
  change L.checkerBase + L.checkerCount * width + L.privateCount * width = _
  rw [Nat.add_assoc, ← Nat.add_mul, h]

/-- Time to produce the entire scratch, pair tape and rectangular processor baselines. -/
def rectangleClock (checker processor : Desc) (src width R : ℕ) : ℕ :=
  let L := rectangle c checker processor src width R
  preparedGraphClock c checker L.checkerHeader L.circuitBase width +
    ((3 * (delimit (eDesc processor)).length + 1 +
      (20 * (headerWidth width + width.sqrt + width / 8) + 30)) +
      (13 * (L.privateCount * width) + 2))

/-- The public processor budget counts precisely the checker rows and the private chunks. -/
theorem packedProcessorCount_eq_rectangle (checker processor : Desc) (src width R w t : ℕ) :
    PublicCount.packedProcessorCount c w width t =
      (rectangle c checker processor src width R).checkerCount + processorCount w width t := by
  rfl

/-- The canonical allocation leaves space for every reserved private chunk. -/
theorem rectangle_room (checker processor : Desc) (src width w t R : ℕ)
    (hbudget : PublicCount.packedProcessorCount c w width t ≤ R) :
    processorCount w width t ≤ (rectangle c checker processor src width R).privateCount := by
  rw [packedProcessorCount_eq_rectangle c checker processor src width R] at hbudget
  change processorCount w width t ≤ R - (rectangle c checker processor src width R).checkerCount
  omega

/-- Under the processor cap, the clock for all literal baselines is linear in the
whole rectangle, including the unused processor words. -/
theorem rectangleClock_le_budget (checker processor : Desc) (src width w t R : ℕ)
    (hw : 24 ≤ width) (hbudget : PublicCount.packedProcessorCount c w width t ≤ R) :
    rectangleClock c checker processor src width R ≤
      2461 * (R * width) + 611 * width +
        3 * ((delimit (eDesc checker)).length + (delimit (eDesc processor)).length) +
        20 * (headerWidth width + width.sqrt + width / 8) + 48 := by
  let L := rectangle c checker processor src width R
  have h := preparedGraphClock_le_volume c checker L.checkerHeader L.circuitBase width w t hw
  have h₁ := Nat.mul_le_mul_left 2448 (Nat.mul_le_mul_right width hbudget)
  have hcount : L.privateCount ≤ R := Nat.sub_le ..
  have h₂ := Nat.mul_le_mul_left 13 (Nat.mul_le_mul_right width hcount)
  have h₃ : 2448 * (R * width) + 13 * (R * width) = 2461 * (R * width) := by ring
  change preparedGraphClock c checker L.checkerHeader L.circuitBase width +
      ((3 * (delimit (eDesc processor)).length + 1 +
        (20 * (headerWidth width + width.sqrt + width / 8) + 30)) +
        (13 * (L.privateCount * width) + 2)) ≤ _
  omega

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open RegisterTrace.Compiler.PairSweep RegisterTrace.Jobs

/-- The writer's output consists of the upstream table, matched ports, checker
pins and padding, and private words. Consumers need only these five properties. -/
structure WrittenRectangle {n o : ℕ} (C : Circuit signature n o) (checker processor : Desc)
    (src width R : ℕ) (hn : 24 ≤ width) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width)
    (description result : ℕ → ℕ) : Prop
    extends WrittenGraph C checker (rectangle C checker processor src width R).checkerHeader
      (rectangle C checker processor src width R).circuitBase width hn hh description result where
  /-- The reserved private rows are blank processor words. -/
  privateWords :
    let L := rectangle C checker processor src width R
    let blank := (processorSlots processor width).map (Sum.elim id (fun _ => false))
    ∀ (p : Fin L.privateCount) (j : Fin width),
      result (L.privateBase + p.val * width + j.val) = (blank[j.val]?.getD false).toNat

/-- Only cells before the scratch tags and the two blocks of written words
matter. Both the tag workspace and memory above the rectangle may change. -/
theorem WrittenRectangle.congr {a o : ℕ} {C : Circuit signature a o}
    {checker processor : Desc} {src width R : ℕ} {hn : 24 ≤ width}
    {hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width}
    {description old new : ℕ → ℕ}
    (hw : WrittenRectangle C checker processor src width R hn hh description old)
    (hmem : let J := rectangle C checker processor src width R
      let N := nativeLayout C J.circuitBase
      ∀ j, j < N.tags ∨ N.pins ≤ j ∧ j < J.privateBase + J.privateCount * width → new j = old j) :
    WrittenRectangle C checker processor src width R hn hh description new := by
  let J := rectangle C checker processor src width R
  let N := nativeLayout C J.circuitBase
  have hBase : J.privateBase = N.pins + J.checkerCount * width := rfl
  refine ⟨hw.toWrittenGraph.congr ?_, ?_⟩
  · refine fun j _ hj => hmem j (hj.imp_right fun h => ⟨h.1, ?_⟩)
    have hlt : j < J.privateBase := h.2
    exact hlt.trans_le (Nat.le_add_right ..)
  · refine fun p j => ?_
    have hp : p.val < J.privateCount := p.isLt
    have hRow := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hp)
    rw [Nat.succ_mul] at hRow
    have hj := j.isLt
    change new (J.privateBase + p.val * width + j.val) = _
    have hlo : N.pins ≤ J.privateBase + p.val * width + j.val := by omega
    have hhi : J.privateBase + p.val * width + j.val < J.privateBase + J.privateCount * width :=
      by omega
    exact (hmem _ (Or.inr ⟨hlo, hhi⟩)).trans (hw.privateWords p j)

open scoped Nat in
/-- The completed rectangle depends only on original cells below the end of its
allocated rows. A later native query write can use any address above that end. -/
theorem WrittenRectangle.congr_below {a o : ℕ} {C : Circuit signature a o}
    {checker processor : Desc} {src width R : ℕ} {hn : 24 ≤ width}
    {hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width}
    {description old new : ℕ → ℕ}
    (hw : WrittenRectangle C checker processor src width R hn hh description old)
    (hcap : (rectangle C checker processor src width R).checkerCount ≤ R)
    (hmem : ∀ j < (rectangle C checker processor src width R).checkerBase + R * width,
      new j = old j) :
    WrittenRectangle C checker processor src width R hn hh description new := by
  let J := rectangle C checker processor src width R
  let N := nativeLayout C J.circuitBase
  have htag : N.tags ≤ J.checkerBase := Nat.le_add_right ..
  have hend := rectangle_end C checker processor src width R hcap
  refine hw.congr fun j hj => ?_
  apply hmem
  rcases hj with h | ⟨_, h⟩
  · exact h.trans_le (htag.trans (Nat.le_add_right ..))
  · exact h.trans_eq hend

end Cslib.WordRAM.Probe.NativeTraceCheck

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Jobs Jobs.CheckerPins Jobs.PinBaseline ConsumerIngress
open scoped Nat

variable {n o : ℕ} (c : Circuit signature n o)

open Cslib.WordRAM.Probe.NativeTraceCheck (WrittenRectangle)

/-- Both sides of the shared rectangle are prepared, including all blank processor words.
The existing matching and checker headers, padding and pins survive. -/
theorem rectangleCode_exec_terminal_frame (w src width R : ℕ) (m : ℕ → ℕ) (checker processor : Desc)
    (hn : 24 ≤ width) (hwidth : Fits w width) (hmask : Fits w 255)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width)
    (hcheck : (rectangle c checker processor src width R).checkerCount ≤ R)
    (hfit : let L := rectangle c checker processor src width R
      Fits w (max (nativeAddressBound c L.circuitBase width) (L.checkerBase + R * width)))
    (hsrc : let L := rectangle c checker processor src width R
      DescriptionImage c (nativeLayout c L.circuitBase).rows
        (nativeLayout c L.circuitBase).opcodes m) :
    ∃ result, ExecWithin w (rectangleCode checker processor)
        (rectangleInitial c checker processor src width R m) result
        (rectangleClock c checker processor src width R) ∧
      WrittenRectangle c checker processor src width R hn hh m result.mem ∧
      ∀ a < src, result.mem a = m a := by
  let L := rectangle c checker processor src width R
  let N := nativeLayout c L.circuitBase
  let x := rectangleInitial c checker processor src width R m
  have hcap : Fits w (max (nativeAddressBound c L.circuitBase width) (L.checkerBase + R * width)) :=
    hfit
  obtain ⟨g, hg, hgraph, hgFrame⟩ :=
    preparedGraphCode_exec_terminal_frame c w L.checkerHeader L.circuitBase width m checker
      hn hwidth hmask hh le_rfl (hcap.of_le (le_max_left ..)) hsrc
  let mid := g.extend graphBank x
  have h₁ : ExecWithin w ((preparedGraphCode checker).rename graphBank) x mid
      (preparedGraphClock c checker L.checkerHeader L.circuitBase width) :=
    ExecWithin.rename graphBank.injective (by rw [initial_graph]; exact hg)
  have hmid : mid.comap privateBank = preparePrivateInitial processor width L.privateCount
      L.privateHeader L.privateBase g.mem := by
    ext j : 2
    · change Function.extend graphBank g.regs x.regs (privateBank j) = _
      rw [Function.extend_apply' _ _ _ (fun ⟨i, h⟩ => separated i j h)]
      exact congrArg (fun a : Data 40 => a.regs j)
        (initial_private c checker processor src width R m)
    · rfl
  have hsep : L.privateHeader + (processorSlotPrefix processor width).length ≤ L.privateBase := by
    change L.checkerHeader ≤ L.privateBase
    have hH : L.checkerHeader ≤ L.circuitBase := Nat.le_add_right ..
    have hN : L.circuitBase ≤ N.pins := by
      simp only [N, nativeLayout, packedPairBase, consumerLayout]
      omega
    exact hH.trans (hN.trans (Nat.le_add_right ..))
  have hfP : Fits w (L.privateBase + L.privateCount * width) := by
    rw [rectangle_end c checker processor src width R hcheck]
    exact hcap.of_le (le_max_right ..)
  obtain ⟨p, hp, hprivate, hframe⟩ := preparePrivateFrames_exec w processor width L.privateCount
    L.privateHeader L.privateBase g.mem (by omega) (hmask.of_le (by decide)) hsep hfP
  have h₂ := ExecWithin.rename privateBank.injective (hmid.symm ▸ hp)
  refine ⟨p.extend privateBank mid, h₁.seq h₂, ⟨hgraph.congr ?_, hprivate⟩, ?_⟩
  · refine fun j hj h => hframe j (.inr ?_) (.inl ?_)
    · change L.checkerHeader ≤ j
      have hH : L.checkerHeader ≤ L.circuitBase := Nat.le_add_right ..
      have hN : L.circuitBase ≤ N.consumers := by
        simp only [N, nativeLayout]
        omega
      exact hH.trans (hN.trans hj)
    · rcases h with h | h
      · have ht : N.tags ≤ N.pins := Nat.le_add_right ..
        exact h.trans_le (ht.trans (Nat.le_add_right ..))
      · exact h.2
  · intro a ha
    have hh' : src ≤ L.checkerHeader := Nat.le_add_right ..
    have hp' : L.checkerHeader ≤ L.privateBase := hsep
    exact (hframe a (.inl ha) (.inl (ha.trans_le (hh'.trans hp')))).trans
      (hgFrame a (ha.trans_le hh'))

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
