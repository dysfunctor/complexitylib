/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BatcherScatter
import all CslibFrontier.Computability.WordRAM.Trace.BatcherScatter
import all CslibFrontier.Computability.WordRAM.Trace.DescriptorRelocation
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Native continuation of any normalized block's designated wires
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation

open Circuits Circuits.Boolean

/-- Relocate all designated outputs from a padded template into an ordinary live-wire tape. -/
def outputRelocateCode : Code .exact 17 := LiveWires.scatterRange

/-- The output columns start after the gate block and are sampled with stride three. -/
def outputRelocateInitial (L : Layout) (dst out : ℕ) (mem : ℕ → ℕ) : Data 17 :=
  LiveWires.scatterRangeInitial (L.sourceRows + 3 * L.gates + 1) dst out
    L.feed L.inputs L.frontier mem

private theorem literalOutput {m o : ℕ} (c : Circuit signature m o)
    (L : Layout) {mem : ℕ → ℕ} (h : DescriptionImage c L.sourceRows L.sourceOps mem)
    (hg : L.gates = c.size) (j : Fin o) :
    mem (L.sourceRows + 3 * L.gates + 1 + 3 * j.val) = (c.outputs j).toNat := by
  have hi : 3 * (c.size + j.val) + 1 < (graphDescription c.code).1.length := by
    rw [(graphDescription_lengths c).1]
    have := j.isLt
    omega
  rw [show L.sourceRows + 3 * L.gates + 1 + 3 * j.val =
    L.sourceRows + (3 * (c.size + j.val) + 1) by omega, h.rows _ hi]
  exact BatcherLayer.normalizedOutput c j 1

/-- The native output pass of any continuation writes its exact designated wires into
a contiguous tape, preserving the source template and the earlier circuit's feed. -/
theorem outputRelocate_exec {n m o : ℕ} (w dst : ℕ)
    (before : Circuit signature n m) (block : Circuit signature m o)
    (L : Layout) (mem : ℕ → ℕ)
    (himage : DescriptionImage block L.sourceRows L.sourceOps mem)
    (hin : L.inputs = m) (hg : L.gates = block.size)
    (hf : L.frontier = n + before.size)
    (hfeed : ∀ j : Fin m, mem (L.feed + j.val) = (before.outputs j).toNat)
    (hrows : L.sourceRows + (graphDescription block.code).1.length + 1 ≤ dst)
    (hsep : dst + o ≤ L.feed) (ha : Fits w (L.feed + L.inputs))
    (hlocal : Fits w (L.inputs + L.gates)) (hglobal : Fits w (L.frontier + L.gates)) :
    ∃ y, ExecWithin w outputRelocateCode (outputRelocateInitial L dst o mem) y (11 * o + 2) ∧
      (∀ j : Fin o, y.mem (dst + j.val) = ((block.comp before).outputs j).toNat) ∧
      ∀ addr, addr < dst ∨ dst + o ≤ addr → y.mem addr = mem addr := by
  let src := L.sourceRows + 3 * L.gates + 1
  let x := outputRelocateInitial L dst o mem
  have hs : src + 3 * o ≤ dst := by
    rw [(graphDescription_lengths block).1] at hrows
    dsimp only [src]
    omega
  have htyped (i : ℕ) (hi : i < o) : mem (src + 3 * i) < L.inputs + L.gates := by
    rw [literalOutput block L himage hg ⟨i, hi⟩, hin, hg]
    exact Wire.toNat_lt _
  obtain ⟨y, hy, hrow, hframe⟩ := LiveWires.scatterRange_exec w o L.gates x rfl rfl rfl rfl
    hlocal hglobal ha hs hsep htyped
  refine ⟨y, hy, ?_, hframe⟩
  intro j
  have h := hrow j.val j.isLt
  change y.mem (dst + j.val) =
    wire L.inputs L.frontier (fun i => mem (L.feed + i)) (mem (src + 3 * j.val)) at h
  rw [h, literalOutput block L himage hg j]
  have he : wire L.inputs L.frontier (fun i => mem (L.feed + i)) =
      Program.appendWireCode n m before.size before.outputs := by
    funext i
    rw [hin, hf]
    by_cases hi : i < m
    · rw [wire, ite_eq_left hi, Program.appendWireCode, dite_eq_left hi]
      exact hfeed ⟨i, hi⟩
    · simp [wire, Program.appendWireCode, hi]
  rw [he]
  exact (Program.appendedWire_toNat before.outputs (block.outputs j)).symm

private abbrev gateBank : Fin 17 ↪ Fin 34 := Fin.castAddEmb 17
private abbrev outputBank : Fin 17 ↪ Fin 34 := Fin.natAddEmb 17

/-- A single native stage emits the relocated gate and opcode suffix and the new output feed. -/
def continuationCode : Code .exact 34 :=
  .seq (code.rename gateBank) (outputRelocateCode.rename outputBank)

/-- The gate and output passes read the same normalized block and old feed. -/
def continuationInitial (L : Layout) (dst out : ℕ) (mem : ℕ → ℕ) : Data 34 :=
  ⟨Fin.append (initial L mem).regs (outputRelocateInitial L dst out mem).regs, mem⟩

/-- The two native passes produce the actual composition's gate and opcode suffix and the
contiguous wire feed needed by its next consumer. -/
theorem continuation_exec {n m o : ℕ} (w dst : ℕ)
    (before : Circuit signature n m) (block : Circuit signature m o)
    (L : Layout) (mem : ℕ → ℕ)
    (himage : DescriptionImage block L.sourceRows L.sourceOps mem)
    (hin : L.inputs = m) (hg : L.gates = block.size)
    (hf : L.frontier = n + before.size)
    (hfeed : ∀ j : Fin m, mem (L.feed + j.val) = (before.outputs j).toNat)
    (hrows : L.sourceRows + (graphDescription block.code).1.length + 1 ≤ dst)
    (hdst : dst + o ≤ L.feed) (hsep : Separated L) (ha : Fits w (L.targetOps + L.gates))
    (hlocal : Fits w (m + block.size)) (hglobal : Fits w (n + before.size + block.size)) :
    let c := block.comp before
    ∃ y, ExecWithin w continuationCode (continuationInitial L dst o mem) y
          (33 * block.size + 11 * o + 4) ∧
      (∀ (i : Fin block.size) (j : Fin 3), y.mem (L.targetRows + 3 * i.val + j.val) =
        (graphDescription c.code).1[3 * (before.size + i.val) + j.val]?.getD 0) ∧
      (∀ i : Fin block.size, y.mem (L.targetOps + i.val) =
        (graphDescription c.code).2[before.size + i.val]?.getD 0) ∧
      (∀ j : Fin o, y.mem (dst + j.val) = (c.outputs j).toNat) ∧
      ∀ addr, (addr < dst ∨ dst + o ≤ addr) →
        (addr < L.targetRows ∨ L.targetRows + 3 * L.gates ≤ addr) →
        (addr < L.targetOps ∨ L.targetOps + L.gates ≤ addr) → y.mem addr = mem addr := by
  intro c
  have hr := hsep.feed
  have ho := hsep.targets
  let x := continuationInitial L dst o mem
  obtain ⟨u, hu, huRows, huOp, huMem⟩ :=
    code_exec_comp_suffix w before block L mem himage hin hg hf hfeed hsep ha hlocal hglobal
  have ht : DescriptionImage block L.sourceRows L.sourceOps u.mem := by
    constructor
    · intro j hj
      exact (huMem _ (.inl (by omega)) (.inl (by omega))).trans (himage.rows _ hj)
    · intro j hj
      have hle := hsep.ops
      exact (huMem _ (.inl (by omega)) (.inl (by omega))).trans (himage.opcodes _ hj)
  have hfeed' (j : Fin m) : u.mem (L.feed + j.val) = (before.outputs j).toNat := by
    have hj := j.isLt
    exact (huMem _ (.inl (by omega)) (.inl (by omega))).trans (hfeed j)
  obtain ⟨v, hv, hvOut, hvMem⟩ :=
    outputRelocate_exec w dst before block L u.mem ht hin hg hf hfeed' hrows hdst
      (ha.of_le (by omega)) (by simpa only [hin, hg] using hlocal)
      (by simpa only [hf, hg] using hglobal)
  let z := u.extend gateBank x
  let y := v.extend outputBank z
  have hx : x.comap gateBank = initial L mem := by
    ext j : 2
    · exact Fin.append_left _ _ j
    · simp [x, continuationInitial, initial, Data.comap]
  have hz : z.comap outputBank = outputRelocateInitial L dst o u.mem := by
    ext j : 2
    · have hj : 17 ≤ (outputBank j).val := Nat.le_add_right _ _
      exact (Data.extend_castLE_regs_of_le (hrs := by decide) u x _ hj).trans
        (Fin.append_right _ _ j)
    · rfl
  have hU : ExecWithin w (code.rename gateBank) x z (33 * block.size + 2) :=
    ExecWithin.rename gateBank.injective (by rw [hx]; exact hu)
  have hV : ExecWithin w (outputRelocateCode.rename outputBank) z y (11 * o + 2) :=
    ExecWithin.rename outputBank.injective (by rw [hz]; exact hv)
  refine ⟨y, (hU.seq hV).mono (by omega), ?_, ?_, hvOut, ?_⟩
  · intro i j
    exact (hvMem _ (.inr (by omega))).trans (huRows i j)
  · intro i
    exact (hvMem _ (.inr (by omega))).trans (huOp i)
  · intro addr hd₁ hd₂ hd₃
    exact (hvMem addr hd₁).trans (huMem addr hd₂ hd₃)

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation
