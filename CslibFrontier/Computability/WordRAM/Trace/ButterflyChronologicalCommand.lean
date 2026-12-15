/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronological
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native replay of the chronological job command

A native code reads the three command bits in a physical terminal word and
compares the exact encoding with the expected job command selected by the
predecessor status and action mode. Rejected, stopped and ordinary arithmetic
states have the canonical empty command.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Command

open Layers Clock Probe

private abbrev reader : Fin 8 → Fin 16 := Fin.castAdd 8
private abbrev statusRegister : Fin 16 := 8
private abbrev modeRegister : Fin 16 := 9
private abbrev zero : Fin 16 := 10
private abbrev eight : Fin 16 := 11
private abbrev nine : Fin 16 := 12
private abbrev thirteen : Fin 16 := 13
private abbrev required : Fin 16 := 14

/-- The command comparison verdict. -/
abbrev verdict : Fin 16 := 15

private def resolve : Code .exact 16 :=
  .branch (.eq statusRegister zero)
    (.branch (.lt modeRegister nine) (.op (.const required 0)) <|
      .branch (.lt modeRegister thirteen) (.op (.exactBin .sub required modeRegister eight))
        (.op (.const required 0)))
    (.op (.const required 0))

private def compare : Code .exact 16 :=
  .branch (.eq required (reader PackedFieldScan.value))
    (.op (.const verdict 1)) (.op (.const verdict 0))

/-- Fetch and check the actual three command bits. -/
def code : Code .exact 16 := .seq (PackedFieldScan.code.rename reader) (.seq resolve compare)

/-- The terminal word gives the field address, and the evaluated datapath gives
the predecessor status and action tag. -/
def initial (atCommand status mode : ℕ) (mem : ℕ → ℕ) : Data 16 :=
  BucketLaunch.pair (PackedFieldScan.initial atCommand 3 mem)
    (⟨![status, mode, 0, 8, 9, 13, 0, 0], mem⟩ : Data 8)

/-- Register initialization preserves the input memory. -/
@[simp] theorem initial_mem (atCommand status mode : ℕ) (mem : ℕ → ℕ) :
    (initial atCommand status mode mem).mem = mem := by
  rw [initial]
  rfl

private def expected (status mode : ℕ) : ℕ :=
  if status = 0 ∧ 9 ≤ mode ∧ mode ≤ 12 then mode - 8 else 0

private theorem resolve_exec {m status mode : ℕ} (x : Data 16)
    (hst : x.regs statusRegister = status) (hmode : x.regs modeRegister = mode)
    (hz : x.regs zero = 0) (h8 : x.regs eight = 8) (h9 : x.regs nine = 9)
    (h13 : x.regs thirteen = 13) (wide : Fits m 13) :
    ExecWithin m resolve x (x.set required (expected status mode)) 10 := by
  wram_exec (disch := first | decide | omega | apply wide.of_le; omega)
    [resolve, hst, hmode, hz, h8, h9, h13, fits_zero m] <;>
    unfold expected <;> split <;> first | rfl | omega

/-- On the actual binary event cells, this fixed code checks the exact three-bit
suffix in 50 ticks and preserves all memory. -/
theorem exec {m w : ℕ} (atCommand status : ℕ) (packet : PublicControl.Packet)
    (mem : ℕ → ℕ) (command : BitString 3)
    (wide : Fits m 13) (room : Fits m (atCommand + 3))
    (image : ∀ i : Fin 3, mem (atCommand + i.val) = (command i).toNat) :
    ∃ y, ExecWithin m code (initial atCommand status packet.mode mem) y 50 ∧ y.mem = mem ∧
      y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        List.ofFn command =
          (EventOutput.format w status packet).drop (EventOutput.probeWidth w)) := by
  let x := initial atCommand status packet.mode mem
  have hj : reader.Injective := Fin.castAdd_injective _ _
  have hPacked : x.comap reader = PackedFieldScan.initial atCommand 3 mem := by
    apply Data.ext
    · funext i
      simp only [x, initial, BucketLaunch.pair, Data.comap_regs, Fin.addCases_left]
    · rfl
  obtain ⟨a, runA, hma, hva, _⟩ := PackedFieldScan.exec_encoded atCommand mem command room
    (by
      by_contra! h
      interval_cases m <;> contradiction) image
  let b := a.extend reader x
  have runB : ExecWithin m (PackedFieldScan.code.rename reader) x b 35 :=
    (hPacked.symm ▸ runA).rename hj
  have ar (i : Fin 8) : b.regs (Fin.natAdd 8 i) = x.regs (Fin.natAdd 8 i) := by
    apply Data.extend_regs_of_forall_ne
    intro j e
    have he := congrArg Fin.val e
    change j.val = 8 + i.val at he
    have := j.isLt
    omega
  have hValue : b.regs (reader PackedFieldScan.value) = (BitString.equivFin 3 command).val :=
    (Data.extend_regs_of_eq hj _ _ _ _ rfl).trans hva
  let c := b.set required (expected status packet.mode)
  have runC : ExecWithin m resolve b c 10 := by
    apply resolve_exec b <;> try exact wide
    · exact ar (0 : Fin 8)
    · exact ar (1 : Fin 8)
    · exact ar (2 : Fin 8)
    · exact ar (3 : Fin 8)
    · exact ar (4 : Fin 8)
    · exact ar (5 : Fin 8)
  have hReq : c.regs required = expected status packet.mode := by wram_simp [c]
  have hGot : c.regs (reader PackedFieldScan.value) = (BitString.equivFin 3 command).val := by
    wram_simp [c, hValue]
  let good := decide (expected status packet.mode = (BitString.equivFin 3 command).val)
  let y := c.set verdict good.toNat
  have hOne := wide.of_le (by decide : 1 ≤ 13)
  have runY : ExecWithin m compare c y 3 := by
    wram_exec [compare, hReq, hGot, hOne, fits_zero m] <;>
      wram_simp [y, good, hc, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false]
  refine ⟨y, (runB.seq (runC.seq runY)).mono (by decide), hma, ?_, ?_⟩
  · change good.toNat ≤ 1
    exact Bool.toNat_le _
  · have hExpected : expected status packet.mode < 2 ^ 3 := by unfold expected; split <;> omega
    change good.toNat = 1 ↔ _
    rw [EventOutput.format_drop_probe, ← show expected status packet.mode =
      (if status = 0 ∧ 9 ≤ packet.mode ∧ packet.mode ≤ 12 then packet.mode - 8 else 0) from rfl]
    let ref : Fin (2 ^ 3) := ⟨expected status packet.mode, hExpected⟩
    rw [show expected status packet.mode = ref.val from rfl,
      BitString.lowBits_eq_ofFn_equivFin_symm, List.ofFn_inj]
    constructor
    · intro h
      have he : expected status packet.mode = (BitString.equivFin 3 command).val := by
        simpa only [good, Bool.toNat_eq_one, decide_eq_true_eq] using h
      apply (BitString.equivFin 3).injective
      rw [Equiv.apply_symm_apply, Fin.ext_iff]
      exact he.symm
    · intro h
      apply Bool.toNat_eq_one.mpr
      apply decide_eq_true
      have hp := congrArg (fun b => (BitString.equivFin 3 b).val) h
      simpa only [Equiv.apply_symm_apply] using hp.symm

/-- The same command test reads the suffix of the actual occupied terminal bit
buffer and checks the command clause of the chronological event format. -/
theorem physical_exec {h low r k w base m : ℕ} (v : Position h) (o : Offset low)
    (fixedAt pre ticks status : ℕ) (packet : PublicControl.Packet) (mem : ℕ → ℕ)
    (out : Bool → Clock.Port h low r k w → Bool) :
    let L := Chronological.physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let mask := Neighbors.mask (physicalSchedule h low r k w)
    let exit := Butterfly.selected mask v.1 out
    let put := (r + 2) * k + (w + 1)
    let tick : BitString (tickWidth r k w) := fun b =>
      exit (.inl (Fin.last ((h + low) * (h + low)), o, Fin.castAdd (memoryWidth h low w) b))
    let commandAt := L.current o.val + (put + EventOutput.probeWidth w)
    Fits m 13 → Fits m (commandAt + 3) →
      (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
      ∃ y, ExecWithin m code (initial commandAt status packet.mode mem) y 50 ∧
        y.mem = mem ∧ y.regs verdict ≤ 1 ∧
        (y.regs verdict = 1 ↔
          (List.ofFn (eventPart tick)).drop (EventOutput.probeWidth w) =
            (EventOutput.format w status packet).drop (EventOutput.probeWidth w)) := by
  intro L P mask exit put tick commandAt wide room ho
  let command : BitString 3 := eventPart tick ∘ Fin.natAdd (EventOutput.probeWidth w)
  have read (i : Fin 3) : mem (commandAt + i.val) = (command i).toNat := by
    let b : Fin L.stride := Fin.castAdd (memoryWidth h low w)
      (Fin.natAdd put (Fin.natAdd (EventOutput.probeWidth w) i))
    have hb := Chronological.current_read (base := base) v fixedAt pre ticks mem out ho o b
    change mem (L.current o.val + (put + EventOutput.probeWidth w) + i.val) = _
    simpa only [b, L, command, eventPart, tick, exit, mask, Function.comp_apply,
      Fin.val_castAdd, Fin.val_natAdd, Nat.add_assoc] using hb
  obtain ⟨y, hy, hm, hb, hv⟩ := exec (w := w) commandAt status packet mem command wide room read
  refine ⟨y, hy, hm, hb, hv.trans ?_⟩
  let e := eventPart tick
  have he : Fin.append (e ∘ Fin.castAdd 3) command = e := by
    funext b
    refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    · simp only [Fin.append_left, Function.comp_apply]
    · simp only [Fin.append_right, command, e, Function.comp_apply]
  have hs : (List.ofFn e).drop (EventOutput.probeWidth w) = List.ofFn command := by
    conv_lhs => rw [← he]
    rw [List.ofFn_fin_append]
    simpa only [List.length_ofFn] using
      (List.drop_append_length (l₁ := List.ofFn (e ∘ Fin.castAdd 3)) (l₂ := List.ofFn command))
  rw [hs]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Command
