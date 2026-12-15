/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.GraphDescription
import all CslibFrontier.Computability.WordRAM.Trace.CanonicalIngress
import all CslibFrontier.Computability.WordRAM.Trace.GraphPinTags
import all CslibFrontier.Computability.WordRAM.Trace.PackedPinSweep
import all CslibFrontier.Computability.WordRAM.Trace.PackedPinRecord
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepCircuit

/-!
# Native packed public graph pairs and pins from the normalized circuit tapes

The fixed program emits physical pair endpoints and then writes the checker pins.
Their destination spans are consecutive and disjoint. All literal source words and
previously emitted pair coordinates survive both phases.

* `nativeGraphCode_exec`: the final memory contains both sets of physical words.
* `nativeClock_le` and `nativeAddressBound_le`: the clock is linear in the circuit
  dimensions, and the address cap is linear in the dimensions and checker width.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Jobs.CheckerPins ConsumerIngress
open scoped Nat

variable {inputs outputs : ℕ} (c : Circuit signature inputs outputs)

/-- Addresses of the source tapes and native work regions, in their allocation order. -/
structure NativeLayout where
  /-- Padded source rows, starting at the address supplied by the caller. -/
  rows : ℕ
  /-- Literal gate operations, immediately after the source rows. -/
  opcodes : ℕ
  /-- Ordered consumers and the intermediate matching work regions. -/
  consumers : ℕ
  /-- Packed endpoint tape, immediately after the raw endpoint tape. -/
  pairs : ℕ
  /-- Canonical vertex opcodes, immediately after the packed endpoint tape. -/
  tags : ℕ
  /-- Packed checker words, immediately after the vertex opcodes. -/
  pins : ℕ

/-- The fixed address plan for the graph of a standard Boolean circuit. -/
def nativeLayout (base : ℕ) : NativeLayout :=
  let opcodes := base + 3 * (c.size + outputs)
  let consumers := opcodes + c.size
  let pairs := packedPairBase c consumers
  let tags := pairs + 8 * (consumerLayout c consumers).count
  let pins := tags + (TagTape.circuitLayout c opcodes tags).count
  ⟨base, opcodes, consumers, pairs, tags, pins⟩

/-- A bound for both native matching and the allocated packed checker words. -/
def nativeAddressBound (base width : ℕ) : ℕ :=
  let N := nativeLayout c base
  let vertices := (TagTape.circuitLayout c N.opcodes N.tags).count
  max (max (N.consumers + (inputs + c.size + outputs) + 14 * (2 * c.size + outputs) + 2)
      (3 * (inputs + c.size + outputs + (2 * c.size + outputs)) + 2))
    (N.pins + (vertices ⌈/⌉ (width / 24)) * width)

/-- The whole native graph phase has a linear clock in the circuit dimensions. -/
def nativeClock (base : ℕ) : ℕ :=
  let N := nativeLayout c base
  23 * (c.size + outputs) + 2 + (6 * (inputs + c.size + outputs) +
    89 * (2 * c.size + outputs) + 6) +
    (136 * (TagTape.circuitLayout c N.opcodes N.tags).count + 4)

private theorem ordered_length_le :
    (orderedConsumers c).length ≤ 2 * c.size + outputs := by
  have hc := Fintype.card_congr (consumerOrder c)
  rw [Fintype.card_fin] at hc
  exact hc ▸ card_circuitConsumer_le c

/-- The exact native clock is bounded by a fixed linear function of the circuit dimensions. -/
theorem nativeClock_le (base : ℕ) :
    nativeClock c base ≤ 615 * (inputs + c.size + outputs) + 12 := by
  have hc := ordered_length_le c
  simp only [nativeClock, TagTape.circuitLayout, TagTape.Layout.count,
    TagTape.Layout.firstJunction, TagTape.Layout.firstOutput]
  omega

private theorem packed_allocation_le (vertices width : ℕ) (h : 24 ≤ width) :
    (vertices ⌈/⌉ (width / 24)) * width ≤ 47 * (vertices + width) := by
  let cap := width / 24
  have hcap : 0 < cap := by dsimp [cap]; omega
  have hcap' : cap ≤ width := Nat.div_le_self ..
  have hw : width ≤ 47 * cap := by
    have he := Nat.mod_add_div width 24
    have hr := Nat.mod_lt width (by decide : 0 < 24)
    change width % 24 + 24 * cap = width at he
    omega
  have hceil : vertices ⌈/⌉ cap ≤ vertices / cap + 1 := by
    apply (ceilDiv_le_iff_le_mul hcap).2
    have hr := Nat.mod_lt vertices hcap
    have he := Nat.mod_add_div vertices cap
    rw [Nat.mul_add, Nat.mul_one]
    omega
  calc
    (vertices ⌈/⌉ cap) * width ≤ (vertices ⌈/⌉ cap) * (47 * cap) :=
      Nat.mul_le_mul_left _ hw
    _ = 47 * ((vertices ⌈/⌉ cap) * cap) := by ac_rfl
    _ ≤ 47 * ((vertices / cap + 1) * cap) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hceil)
    _ ≤ 47 * (vertices + width) := by
      rw [Nat.add_mul, Nat.one_mul]
      have hd := Nat.div_mul_le_self vertices cap
      omega

/-- The complete allocation is linear in the circuit dimensions and the checker width. -/
theorem nativeAddressBound_le (base width : ℕ) (hw : 24 ≤ width) :
    nativeAddressBound c base width ≤
      base + 177 * (inputs + c.size + outputs) + 47 * width + 2 := by
  have hc := ordered_length_le c
  have hp := packed_allocation_le (inputs + c.size + outputs + (orderedConsumers c).length)
    width hw
  simp only [nativeAddressBound, nativeLayout, packedPairBase, consumerLayout,
    TagTape.circuitLayout, TagTape.Layout.count, TagTape.Layout.firstJunction,
    TagTape.Layout.firstOutput]
  exact max_le (max_le (by omega) (by omega)) (by omega)

private abbrev pairBank : Fin 42 ↪ Fin 91 := Fin.castAddEmb 49
private abbrev pinBank : Fin 49 ↪ Fin 91 := Fin.natAddEmb 42

/-- One fixed native program generates the physical pair words followed by all literal pins. -/
def nativeGraphCode : Code .exact 91 :=
  .seq (ingressPipeline.rename pairBank) (TagTape.circuitCode.rename pinBank)

/-- Initialize the separate register banks for the fixed pair and pin phases. -/
def nativeGraphInitial (base width head : ℕ) (m : ℕ → ℕ) : Data 91 :=
  let N := nativeLayout c base
  ⟨Fin.append (ingressInitial c N.rows N.consumers width head m).regs
    (TagTape.circuitInitial c N.opcodes N.tags N.pins width head m).regs, m⟩

private theorem initial_pair (base width head : ℕ) (m : ℕ → ℕ) :
    let N := nativeLayout c base
    (nativeGraphInitial c base width head m).comap pairBank =
      ingressInitial c N.rows N.consumers width head m := by
  dsimp only
  ext i : 2
  · simp [nativeGraphInitial, Fin.castAddEmb]
  · rfl

private theorem initial_pin (base width head : ℕ) (m : ℕ → ℕ) :
    let N := nativeLayout c base
    (nativeGraphInitial c base width head m).comap pinBank =
      TagTape.circuitInitial c N.opcodes N.tags N.pins width head m := by
  let N := nativeLayout c base
  change (nativeGraphInitial c base width head m).comap pinBank = _
  ext i : 2
  · exact Fin.append_right _ _ _
  · rfl

private theorem banks_disjoint (i : Fin 42) (j : Fin 49) : pairBank i ≠ pinBank j := by
  intro he
  have hv := congrArg Fin.val he
  change i.val = 42 + j.val at hv
  omega

/-- Both native outputs coexist in the final memory, and both literal source tapes remain
unchanged. Every stored endpoint is the physical packed coordinate of its ordered edge. -/
theorem nativeGraphCode_exec (w base width : ℕ) (m : ℕ → ℕ) (program : Desc)
    (hn : 24 ≤ width) (hwidth : Fits w width) (hmask : Fits w 255)
    (hhead : 2 * ((delimit (eDesc program)).length + 1) ≤ width)
    (hfit : Fits w (nativeAddressBound c base width))
    (hsrc : DescriptionImage c (nativeLayout c base).rows (nativeLayout c base).opcodes m) :
    let N := nativeLayout c base
    let head := (delimit (eDesc program)).length
    let L := consumerLayout c N.consumers
    let after := (afterRows (c.size + outputs)
      (ConsumerIngress.initial N.rows N.consumers inputs (c.size + outputs) m)).mem
    let words := circuitConsumerMemory c L (consumerOrder c) after
    let table := circuitConsumerMemory_valid c L (consumerOrder c) after le_rfl
    let P := TagTape.sweepLayout c N.opcodes N.tags N.pins width head
    ∃ result, ExecWithin w nativeGraphCode (nativeGraphInitial c base width head m) result
      (nativeClock c base) ∧
      (∀ a < N.consumers, result.mem a = m a) ∧
      (∀ (i : Fin L.count) (j : Fin 4),
        let p := matchedPackedPorts L words table program width hn hhead (i, j)
        result.mem (N.pairs + 8 * i.val + 2 * j.val) = p.1.val ∧
          result.mem (N.pairs + 8 * i.val + 2 * j.val + 1) = p.2.val) ∧
      ∀ i : Fin P.count,
        Sweep.Pinned P result.mem i (TagTape.circuitKind c N.opcodes N.tags i) := by
  let N := nativeLayout c base
  let head := (delimit (eDesc program)).length
  let x := nativeGraphInitial c base width head m
  have hrow : N.rows + 3 * (c.size + outputs) ≤ N.consumers := by
    change N.opcodes ≤ N.opcodes + c.size
    omega
  have hgate : N.opcodes + c.size ≤ N.tags := by
    simp only [N, nativeLayout, packedPairBase, consumerLayout]
    omega
  have hspace := hfit.of_le (le_max_left ..)
  obtain ⟨pairs, hpairs, hpairsFrame, hpairWords⟩ := ingressPipeline_exec c w N.rows N.consumers
    m hsrc.padded hrow program width hn hwidth hhead hspace
  let y := pairs.extend pairBank x
  have hpairs' :
      ExecWithin w (ingressPipeline.rename pairBank) x y
        (23 * (c.size + outputs) + 2 + (6 * (inputs + c.size + outputs) +
          89 * (2 * c.size + outputs) + 6)) :=
    ExecWithin.rename pairBank.injective (by rw [initial_pair]; exact hpairs)
  have hy : y.comap pinBank =
      TagTape.circuitInitial c N.opcodes N.tags N.pins width head pairs.mem := by
    ext j : 2
    · change Function.extend pairBank pairs.regs x.regs (pinBank j) = _
      rw [Function.extend_apply' _ _ _ (fun ⟨i, he⟩ => banks_disjoint i j he)]
      exact congrArg (fun d : Data 49 => d.regs j) (initial_pin c base width head m)
    · rfl
  have hg (g : Fin c.size) :
      pairs.mem (N.opcodes + g.val) = (Kind.gate (c.program.lines g).op).tag := by
    have hlt : N.opcodes + g.val < N.consumers := Nat.add_lt_add_left g.isLt N.opcodes
    exact (hpairsFrame _ hlt).trans (DescriptionImage.gates c hsrc g)
  have hpin : N.tags + (TagTape.circuitLayout c N.opcodes N.tags).count ≤ N.pins := le_rfl
  obtain ⟨pins, hpins, hpinsFrame, hpinsWords⟩ :=
    TagTape.circuitCode_exec w c N.opcodes N.tags N.pins width head pairs.mem hn hhead hwidth
      hmask hg hgate hpin (hfit.of_le (le_max_right ..))
  have hpins' : ExecWithin w (TagTape.circuitCode.rename pinBank) y (pins.extend pinBank y)
      (136 * (TagTape.sweepLayout c N.opcodes N.tags N.pins width head).count + 4) :=
    ExecWithin.rename pinBank.injective (by rwa [hy])
  have hbefore (a : ℕ) (ha : a < N.tags) : pins.mem a = pairs.mem a := by
    apply hpinsFrame a (.inl ha)
    intro i
    left
    have ht : N.tags ≤ N.pins := (Nat.le_add_right ..).trans hpin
    dsimp only [pinAddress]
    omega
  refine ⟨pins.extend pinBank y, hpairs'.seq hpins', ?_, ?_, hpinsWords⟩
  · intro a ha
    exact (hbefore a (ha.trans_le hgate)).trans (hpairsFrame a ha)
  · intro i j
    have hi : i.val < (consumerLayout c N.consumers).count := i.isLt
    have hj := j.isLt
    have ht : N.tags = N.pairs + 8 * (consumerLayout c N.consumers).count := rfl
    have hlt : N.pairs + 8 * i.val + 2 * j.val + 1 < N.tags := by omega
    obtain ⟨h1, h2⟩ := hpairWords i j
    exact ⟨(hbefore _ (Nat.lt_of_succ_lt hlt)).trans h1, (hbefore _ hlt).trans h2⟩

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
