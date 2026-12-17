/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.ButterflyDiagramAdvice
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagramEvaluator
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedBucketBody
public import CslibFrontier.Computability.WordRAM.Trace.VerifierDiagramRows
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedBucketBody
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleDiagram
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleTerminal
import all CslibFrontier.Computability.WordRAM.Trace.VerifierDiagramRows

/-!
# The literal window of a cursor-zero bucket, by address range

A cursor-zero bucket owner reads the literal bits of its slice of the coefficient advice,
`retainedBucketLiterals (Clock.bucketAdvice h low t advice ℓ)`. For the literal advice
`literalAdvice m hm v hb` of a value function `v` (`exists_diagram_advice` builds exactly this
advice for `v = diagramInput …`), the slice is a contiguous window of addresses and its bits are
the high-bit-first digits of `v` on that window (`retainedBucketLiterals_literalAdvice`).

The value function of a diagram, `diagramInput w k D ν`, splits into five address ranges:

* `a < 4 * links`: the endpoint coordinates of link `a / 4` (`diagramInput_of_div_lt_links`);
* `4 * links ≤ a < p * k * 6`: zero, the blank record words (`diagramInput_blank`);
* `p * k * 6 + i * n + j`: the literal bit of cell `(i, j)` (`diagramInput_literal`);
* `p * k * 6 + p * n + counterIndex x`: the query exponent `ν x` (`diagramInput_query`);
* above: zero (`diagramInput_of_cells_le`).

For the verifier diagram, every cell of a processor row (at or above the checker count) carries
the fixed processor pattern: no exterior site and no pin lies there
(`verifierDiagram_literal_processorRow`). The endpoints of the stream links are explicit
arithmetic in the vertex count and the output pin (`finalStreamLink_fields`).

## Main results

* `retainedBucketLiterals_literalAdvice`: the bucket literal bits are a window of `v`.
* `finalStreamLink_fields`: the stream endpoint coordinates.

The remaining two ranges, the gate truth tables of the checker rows and the endpoints of the
internal consumer links, encode the gates and wiring of the checked circuit itself. They are not
regenerated here.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler LinkerWords NativeVerifier
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors

section Window

/-- The literal bits of one bucket of the literal advice of `v` are the high-bit-first digits
of `v` on the bucket's clipped address window. -/
theorem retainedBucketLiterals_literalAdvice {h low t w m : ℕ} (hm : m ≤ 2 ^ w) (v : ℕ → ℕ)
    (hb : ∀ a, Fits w (v a)) (ℓ : Layers.Lane h) :
    let pad := 2 ^ (h + low) - (m + t)
    let base := ℓ.val * 2 ^ low
    retainedBucketLiterals (Clock.bucketAdvice h low t (literalAdvice m hm v hb) ℓ) =
      RegisterTrace.Jobs.WordEmitter.payload v (LiteralSlices.cut pad m base) w
        (LiteralSlices.count pad m base (2 ^ low)) := by
  intro pad base
  let advice := literalAdvice m hm v hb
  have hlen : advice.length = m := by simp [advice, literalAdvice]
  let first := LiteralSlices.cut pad m base
  let count := LiteralSlices.count pad m base (2 ^ low)
  let slice := Clock.bucketAdvice h low t advice ℓ
  have len : slice.length = count := by
    have := Clock.bucketAdvice_length h low t advice ℓ
    simpa only [hlen] using this
  have endLe : first + count ≤ m := LiteralSlices.end_le ..
  unfold retainedBucketLiterals RegisterTrace.Jobs.WordEmitter.payload
  congr 1
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using len
  · intro j hj hj'
    simp only [List.getElem_ofFn]
    have bound : first + j < advice.length := by
      simp only [List.length_ofFn] at hj'
      omega
    have get :
        (slice[j]'(by simpa only [List.length_ofFn] using hj)).2.val = v (first + j) := by
      have e : (slice[j]'(by simpa only [List.length_ofFn] using hj)) =
          advice[first + j]'bound := by
        simp only [slice, Clock.bucketAdvice, List.getElem_take, List.getElem_drop, hlen]
        rfl
      rw [e]
      simp [advice, literalAdvice]
    change List.ofFn (BitString.highBits w (slice[j]'(by
      simpa only [List.length_ofFn] using hj)).2.val) = _
    rw [get]
    exact (RegisterTrace.Jobs.WordEmitter.digits_highBits (hb (first + j))).symm

end Window

section Ranges

variable {p n links s : ℕ} (w k : ℕ) (D : Diagram p n links) (ν : Param (n * 2) s n →₀ ℕ)

end Ranges

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open RegisterTrace.Jobs RegisterTrace.Jobs.CheckerPins
open RegisterTrace.Compiler RegisterTrace.Compiler.PairSweep RegisterTrace.Compiler.VerifierDiagram

section ProcessorRows

variable {a o : ℕ} {C : Circuit signature a o} {checker processor : Desc} {src n R count : ℕ}

/-- A lifted checker cell lies in a checker row. -/
private theorem liftSlots_row_lt {q : ℕ} (hR : q ≤ R) (y : LinkerWords.Slot q n) :
    (liftSlots hR y).1.val < q :=
  y.1.isLt

/-- Pins only affect checker rows. The unassigned processor rows retain their literal pattern. -/
theorem pinnedDiagram_literal_processorRow (spec : ExteriorSpec a o) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)
    (c : LinkerWords.Slot R n)
    (hc : (rectangle C checker processor src n R).checkerCount ≤ c.1.val) :
    (pinnedDiagram (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
      description hcap) (rectanglePin spec (by omega) hh
        ((Nat.le_add_right ..).trans hcap))).literal c =
      (((processorSlots processor n).map (Sum.elim id fun _ => false))[c.2.val]?).getD false := by
  have hR := (Nat.le_add_right ..).trans hcap
  have h24 := (by decide : 24 ≤ 4096).trans hn
  have hpinNone : rectanglePin spec h24 hh hR c = none := by
    apply ExteriorSpec.pin_of_not_mem
    all_goals
      rintro ⟨x, rfl⟩
      exact hc.not_gt (liftSlots_row_lt hR _)
  rw [pinnedDiagram_literal, hpinNone, Option.getD_none]
  change rectangleLiteral checker processor (rectangle C checker processor src n R).checkerCount
    _ _ C c = _
  exact ite_eq_right (Nat.not_lt.mpr hc)

end ProcessorRows

end Cslib.WordRAM.Probe.NativeTraceCheck

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Jobs Jobs.CheckerPins
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open scoped Nat

/-- The four coordinates of a stream link are explicit arithmetic. With `V` the vertex count of
the consumer layout and `v = a + C.size + pins i` the output vertex, the source is the second
incidence of `v` in checker row `v / (n / 24)`, and the target is payload bit `(i mod (n / 8))`
of private processor `V ⌈/⌉ (n / 24) + i / (n / 8)`. -/
theorem finalStreamLink_fields {a o : ℕ} (c : Circuit signature a o) (checker processor : Desc)
    (width base count : ℕ) (hn : 24 ≤ width)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width)
    (pins : Fin (count * (width / 8)) → Fin o) (i : Fin (count * (width / 8))) :
    let V := (consumerLayout c base).wireCount + (consumerLayout c base).count
    let v := a + c.size + (pins i).val
    let e := finalStreamLink c checker processor width base count hn hh pins i
    e.sourceProcessor = v / (width / 24) ∧
      e.sourceSlot = (delimit (eDesc checker)).length + 12 * (v % (width / 24)) + 9 + 1 ∧
      e.privateProcessor = V ⌈/⌉ (width / 24) + (finProdFinEquiv.symm i).1.val ∧
      e.privateSlot = processorSlotAddress processor width (finProdFinEquiv.symm i).2 :=
  ⟨rfl, rfl, rfl, rfl⟩

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

end
