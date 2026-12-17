/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PreparedGraphCheckers
public import CslibFrontier.Computability.WordRAM.Trace.NativePublicGraph
public import CslibFrontier.Computability.WordRAM.Trace.PackedPublicCount
import all CslibFrontier.Computability.WordRAM.Trace.PackedAddress
import all CslibFrontier.Computability.WordRAM.Trace.PackedPinRecord
import all CslibFrontier.Computability.WordRAM.Trace.ConsumerIngress
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepInit
import all CslibFrontier.Computability.WordRAM.Trace.PublicWordBounds
import all CslibFrontier.Computability.WordRAM.Trace.PreparedGraphCheckers
import all CslibFrontier.Computability.WordRAM.Trace.GraphPinTags
import all CslibFrontier.Computability.WordRAM.Trace.NativePublicGraph

/-!
# Native matching and fully prepared physical checker words

From the exact normalized circuit tapes, one fixed native program writes
every matched endpoint and every physical checker word. The checker word
preparation writes the literal description, starts from a zero baseline, and
then writes each live tag and eight truth-table bits at the actual checker
record. The signed header and the matching survive the checker pin pass.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Jobs Jobs.CheckerPins ConsumerIngress
open scoped Nat

variable {n o : ℕ} (c : Circuit signature n o)

/-- The native graph layout reserves the checker tag tape and physical checker words. -/
def preparedCheckerLayout (headerSource base width : ℕ) : Prepared.Layout :=
  let N := nativeLayout c base
  ⟨headerSource, N.opcodes, N.tags, N.pins, width⟩

private theorem prepared_disjoint (i : Fin 42) (j : Fin 65) :
    (Fin.castAddEmb 65) i ≠ (Fin.natAddEmb 42) j := by
  intro he
  have hv := congrArg Fin.val he
  change i.val = 42 + j.val at hv
  omega

/-- The native graph phase, its literal signed description and its full checker rectangle. -/
def preparedGraphClock (program : Desc) (headerSource base width : ℕ) : ℕ :=
  let p := preparedCheckerLayout c headerSource base width
  nativeClock c base + 3 * (delimit (eDesc program)).length +
    13 * (Prepared.words c p * width) + 3

/-- The initialized native program is linear in circuit dimensions and the checker width. -/
theorem preparedGraphClock_le (program : Desc) (hdr base width : ℕ) (hw : 24 ≤ width) :
    preparedGraphClock c program hdr base width ≤ 2448 * (n + c.size + o) +
      611 * width + 3 * (delimit (eDesc program)).length + 15 := by
  have hc := ordered_length_le c
  have h₁ := nativeClock_le c base
  have h₂ := packed_allocation_le (n + c.size + o + (orderedConsumers c).length) width hw
  have hW : Prepared.words c (preparedCheckerLayout c hdr base width) =
      (n + c.size + o + (orderedConsumers c).length) ⌈/⌉ (width / 24) := rfl
  unfold preparedGraphClock
  dsimp only
  rw [hW]
  omega

/-- The native framed preparation is charged to the allocated public checker and private bits. -/
theorem preparedGraphClock_le_volume (program : Desc) (hdr base width w t : ℕ)
    (hw : 24 ≤ width) :
    preparedGraphClock c program hdr base width ≤
      2448 * (PublicCount.packedProcessorCount c w width t * width) +
        611 * width + 3 * (delimit (eDesc program)).length + 15 := by
  have hc := preparedGraphClock_le c program hdr base width hw
  have hd := Nat.mul_le_mul_left 2448 (PublicCount.dimensions_le_allocated c w width t hw)
  omega

/-- The pair writer's two outputs share the same consumer memory. -/
structure WrittenLinks {n o : ℕ} (C : Circuit signature n o) (checker : Desc)
    (base width : ℕ) (hn : 24 ≤ width) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width)
    (description result : ℕ → ℕ) : Prop where
  /-- The final upstream cells are still present. -/
  terminalTable :
    let N := nativeLayout C base
    let G := consumerLayout C N.consumers
    let after := (afterRows (C.size + o)
      (ConsumerIngress.initial N.rows N.consumers n
        (C.size + o) description)).mem
    TerminalTable G (circuitConsumerMemory C G (consumerOrder C) after) result
  /-- Every port pair is encoded by two consecutive words. -/
  pairs :
    let N := nativeLayout C base
    let G := consumerLayout C N.consumers
    let after := (afterRows (C.size + o)
      (ConsumerIngress.initial N.rows N.consumers n
        (C.size + o) description)).mem
    let words := circuitConsumerMemory C G (consumerOrder C) after
    let table := circuitConsumerMemory_valid C G (consumerOrder C) after le_rfl
    ∀ (i : Fin G.count) (j : Fin 4),
      let p := matchedPackedPorts G words table checker width hn hh (i, j)
      result (N.pairs + 8 * i.val + 2 * j.val) = p.1.val ∧
        result (N.pairs + 8 * i.val + 2 * j.val + 1) = p.2.val

/-- The table and the matched ports occupy cells between the consumer
address and the start of the tag workspace. -/
theorem WrittenLinks.congr {C : Circuit signature n o} {checker : Desc}
    {base width : ℕ} {hn : 24 ≤ width}
    {hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width} {m old new : ℕ → ℕ}
    (hw : WrittenLinks C checker base width hn hh m old)
    (hmem : let N := nativeLayout C base
      ∀ j, N.consumers ≤ j → j < N.tags → new j = old j) :
    WrittenLinks C checker base width hn hh m new := by
  let N := nativeLayout C base
  let G := consumerLayout C N.consumers
  have ht : N.tags = N.pairs + 8 * G.count := rfl
  have htb : N.consumers ≤ G.tableBase := Nat.le_add_right ..
  have hs : G.tableBase + G.wireCount ≤ G.pairBase :=
    (consumerLayout_separated C N.consumers).2
  have hp : G.pairBase ≤ N.pairs := Nat.le_add_right ..
  refine ⟨?_, ?_⟩ <;> dsimp only
  · intro i
    have hi : i.val < G.wireCount := i.isLt
    have htag : G.tableBase + i.val < N.tags := by omega
    exact (hmem _ (htb.trans (Nat.le_add_right ..)) htag).trans
      (hw.terminalTable i)
  · intro i j
    have hi : i.val < G.count := i.isLt
    have hj := j.isLt
    let a := N.pairs + 8 * i.val + 2 * j.val
    have h₀ : N.consumers ≤ a := by unfold a; omega
    have h₁ : a + 1 < N.tags := by unfold a; omega
    exact ⟨(hmem a h₀ (Nat.lt_of_succ_lt h₁)).trans (hw.pairs i j).1,
      (hmem (a + 1) (Nat.le_succ_of_le h₀) h₁).trans (hw.pairs i j).2⟩

/-- Every pin lies in the block of reserved checker words. -/
private theorem pinAddress_bounds {width head count : ℕ} (hn : 24 ≤ width)
    (hh : 2 * (head + 1) ≤ width) (pins : ℕ) (i : Fin count) (f : ℕ) (hf : f < 9) :
    pins ≤ pinAddress pins width head i.val f ∧
      pinAddress pins width head i.val f < pins + (count ⌈/⌉ (width / 24)) * width := by
  have hd : 0 < width / 24 := by omega
  have hi : i.val / (width / 24) < count ⌈/⌉ (width / 24) := by
    rw [Nat.div_lt_iff_lt_mul hd]
    have h := le_smul_ceilDiv hd (b := count)
    exact i.isLt.trans_le (by simpa only [Nat.nsmul_eq_mul, Nat.mul_comm] using h)
  have hrow := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at hrow
  have hslot := PackedAddress.address_slot_lt width head i.val f hn hh (by omega)
  change (PackedAddress.address width head i.val f).1 * width + width ≤ _ at hrow
  unfold pinAddress
  dsimp only
  omega

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
