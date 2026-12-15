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
import all CslibFrontier.Computability.WordRAM.Trace.PackedPinSweep
import all CslibFrontier.Computability.WordRAM.Trace.PublicWordBounds
import all CslibFrontier.Computability.WordRAM.Trace.CanonicalIngress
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

/-- Pair emission and full checker initialization use one fixed program. -/
def preparedGraphCode (program : Desc) : Code .exact 107 :=
  .seq (ingressPipeline.rename (Fin.castAddEmb 65))
    ((Prepared.code program).rename (Fin.natAddEmb 42))

/-- Reserve the disjoint register banks for both graph phases. -/
def preparedGraphInitial (program : Desc) (headerSource base width : ℕ) (m : ℕ → ℕ) : Data 107 :=
  let N := nativeLayout c base
  let head := (delimit (eDesc program)).length
  ⟨Fin.append (ingressInitial c N.rows N.consumers width head m).regs
    (Prepared.initial c program (preparedCheckerLayout c headerSource base width) m).regs, m⟩

private theorem initial_pairs (program : Desc) (headerSource base width : ℕ) (m : ℕ → ℕ) :
    let N := nativeLayout c base
    (preparedGraphInitial c program headerSource base width m).comap (Fin.castAddEmb 65) =
      ingressInitial c N.rows N.consumers width (delimit (eDesc program)).length m := by
  dsimp only
  ext i : 2
  · simp [preparedGraphInitial, Fin.castAddEmb]
  · rfl

private theorem initial_prepared (program : Desc) (headerSource base width : ℕ) (m : ℕ → ℕ) :
    (preparedGraphInitial c program headerSource base width m).comap (Fin.natAddEmb 42) =
      Prepared.initial c program (preparedCheckerLayout c headerSource base width) m := by
  ext i : 2
  · exact Fin.append_right _ _ _
  · rfl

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

/-- Adding the checker words leaves the links intact. -/
structure WrittenGraph {n o : ℕ} (C : Circuit signature n o) (checker : Desc)
    (hdr base width : ℕ) (hn : 24 ≤ width)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width)
    (description result : ℕ → ℕ) : Prop
    extends WrittenLinks C checker base width hn hh description result where
  /-- The sweep wrote the correct checker pins. -/
  pins :
    let N := nativeLayout C base
    let S := TagTape.sweepLayout C N.opcodes N.tags N.pins width (delimit (eDesc checker)).length
    ∀ i : Fin S.count, Sweep.Pinned S result i (TagTape.circuitKind C N.opcodes N.tags i)
  /-- All checker positions outside a pin retain the empty word. -/
  padding :
    let N := nativeLayout C base
    let P := preparedCheckerLayout C hdr base width
    let head := (delimit (eDesc checker)).length
    let S := TagTape.sweepLayout C N.opcodes N.tags N.pins width head
    ∀ (p : Fin (Prepared.words C P)) (j : Fin width),
      let a := N.pins + p.val * width + j.val
      (∀ i : Fin S.count, a < pinAddress N.pins width head i.val 0 ∨
        pinAddress N.pins width head i.val 0 + 9 ≤ a) →
        result a = ((vertexWord checker width [])[j.val]?.getD false).toNat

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

/-- The tag workspace is scratch. Only the links and the checker block have
to be preserved by later writes. -/
theorem WrittenGraph.congr {C : Circuit signature n o} {checker : Desc}
    {hdr base width : ℕ} {hn : 24 ≤ width}
    {hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width} {m old new : ℕ → ℕ}
    (hw : WrittenGraph C checker hdr base width hn hh m old)
    (hmem : let N := nativeLayout C base
      let P := preparedCheckerLayout C hdr base width
      ∀ j, N.consumers ≤ j → j < N.tags ∨ N.pins ≤ j ∧ j < N.pins + Prepared.words C P * width →
        new j = old j) :
    WrittenGraph C checker hdr base width hn hh m new := by
  let N := nativeLayout C base
  let P := preparedCheckerLayout C hdr base width
  let head := (delimit (eDesc checker)).length
  let S := TagTape.sweepLayout C N.opcodes N.tags N.pins width head
  have hlo : N.consumers ≤ N.pins := by
    simp only [N, nativeLayout, packedPairBase, consumerLayout]
    omega
  have keep (a : ℕ) (h : N.pins ≤ a ∧ a < N.pins + Prepared.words C P * width) :
      new a = old a := hmem a (hlo.trans h.1) (Or.inr h)
  refine ⟨hw.toWrittenLinks.congr (fun j hj h => hmem j hj (Or.inl h)), ?_, ?_⟩ <;> dsimp only
  · intro i
    have pin (f : ℕ) (hf : f < 9) := keep _ (pinAddress_bounds hn hh N.pins (i : Fin S.count) f hf)
    obtain ⟨hlive, htable⟩ := hw.pins i
    exact ⟨(pin 0 (by decide)).trans hlive, fun k =>
      (pin (1 + k.val) (by have := k.isLt; omega)).trans (htable k)⟩
  · intro p j h
    have hp : p.val < Prepared.words C P := p.isLt
    have hrow := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hp)
    rw [Nat.succ_mul] at hrow
    have hj := j.isLt
    exact (keep (N.pins + p.val * width + j.val) (by omega)).trans (hw.padding p j h)

/-- From the exact literal circuit tapes the combined native program writes the complete
checker frames, local checks and adjacent matching words in disjoint address spans. -/
theorem preparedGraphCode_exec_terminal_frame (w hdr base width : ℕ) (m : ℕ → ℕ) (program : Desc)
    (hn : 24 ≤ width) (hwidth : Fits w width) (hmask : Fits w 255)
    (hhead : 2 * ((delimit (eDesc program)).length + 1) ≤ width)
    (hspace : hdr + (delimit (eDesc program)).length ≤ base)
    (hfit : Fits w (nativeAddressBound c base width))
    (hsrc : DescriptionImage c (nativeLayout c base).rows (nativeLayout c base).opcodes m) :
    ∃ result, ExecWithin w (preparedGraphCode program)
        (preparedGraphInitial c program hdr base width m) result
        (preparedGraphClock c program hdr base width) ∧
      WrittenGraph c program hdr base width hn hhead m result.mem ∧
      ∀ a < hdr, result.mem a = m a := by
  let N := nativeLayout c base
  let P := preparedCheckerLayout c hdr base width
  let head := (delimit (eDesc program)).length
  let x := preparedGraphInitial c program hdr base width m
  have hrow : N.rows + 3 * (c.size + o) ≤ N.consumers := by
    change N.opcodes ≤ N.opcodes + c.size
    exact Nat.le_add_right ..
  have hg : N.consumers ≤ N.tags := by
    simp only [N, nativeLayout, packedPairBase, consumerLayout]
    omega
  have hs : hdr + head ≤ N.opcodes := hspace.trans (Nat.le_add_right ..)
  have ht : N.tags + Prepared.vertices c P ≤ N.pins := le_rfl
  obtain ⟨pairs, hp, hpf, hterminal, hpwords⟩ :=
    ingressPipeline_exec_terminal c w N.rows N.consumers m hsrc.padded hrow
      program width hn hwidth hhead (hfit.of_le (le_max_left ..))
  let middle := pairs.extend (Fin.castAddEmb 65) x
  have h₁ : ExecWithin w (ingressPipeline.rename (Fin.castAddEmb 65)) x middle
      (23 * (c.size + o) + 2 + (6 * (n + c.size + o) + 89 * (2 * c.size + o) + 6)) :=
    ExecWithin.rename (Fin.castAddEmb 65).injective (by rw [initial_pairs]; exact hp)
  have hmid : middle.comap (Fin.natAddEmb 42) = Prepared.initial c program P pairs.mem := by
    ext j : 2
    · change Function.extend (Fin.castAddEmb 65) pairs.regs x.regs ((Fin.natAddEmb 42) j) = _
      rw [Function.extend_apply' _ _ _ (fun ⟨i, h⟩ => prepared_disjoint i j h)]
      exact congrArg (fun a : Data 65 => a.regs j) (initial_prepared c program hdr base width m)
    · rfl
  have hgate (g : Fin c.size) :
      pairs.mem (N.opcodes + g.val) = (Kind.gate (c.program.lines g).op).tag := by
    have hu : N.opcodes + g.val < N.consumers := Nat.add_lt_add_left g.isLt N.opcodes
    exact (hpf _ hu).trans (DescriptionImage.gates c hsrc g)
  obtain ⟨result, hr, hpins, hspaces, hframe⟩ := Prepared.code_exec c w program P pairs.mem
    hn hwidth hmask hhead hs hg ht (hfit.of_le (le_max_right ..)) hgate
  have h₂ := ExecWithin.rename (Fin.natAddEmb 42).injective (hmid.symm ▸ hr)
  have hclock :
      (23 * (c.size + o) + 2 + (6 * (n + c.size + o) + 89 * (2 * c.size + o) + 6)) +
        (3 * head + 1 + (13 * (Prepared.words c P * width) + 2) +
          (136 * Prepared.vertices c P + 4)) ≤ preparedGraphClock c program hdr base width := by
    unfold preparedGraphClock nativeClock
    dsimp only
    have hverts : Prepared.vertices c P = (TagTape.circuitLayout c N.opcodes N.tags).count := rfl
    dsimp only [P, N, head] at hverts ⊢
    rw [hverts]
    omega
  have links : WrittenLinks c program base width hn hhead m pairs.mem := ⟨hterminal, hpwords⟩
  refine ⟨result.extend (Fin.natAddEmb 42 : Fin 65 ↪ Fin 107) middle,
    (h₁.seq h₂).mono hclock, ⟨links.congr ?_, hpins, hspaces⟩, ?_⟩
  · refine fun j hj hj' => hframe j (.inr ?_) hj'
    have hc : N.opcodes ≤ N.consumers := Nat.le_add_right ..
    exact hs.trans (hc.trans hj)
  · intro a ha
    have hb : hdr ≤ base := (Nat.le_add_right _ _).trans hspace
    have hc : base ≤ N.opcodes := Nat.le_add_right ..
    have hd : N.opcodes ≤ N.consumers := Nat.le_add_right ..
    have hlow : a < N.consumers := ha.trans_le (hb.trans (hc.trans hd))
    exact (hframe a (.inl ha) (hlow.trans_le hg)).trans (hpf a hlow)

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
