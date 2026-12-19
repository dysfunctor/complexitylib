/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalRelayClock
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorPrivateMachine
public import CslibFrontier.Computability.WordRAM.Realization.Program

/-!
# A fixed binary multitape machine for the physical relay

The register arguments are the first 25 ordinary RAM input words. A fixed
loader is followed by the native port scan. The framed machine reads a unary
width, binary clock allowance and binary-encoded word list. Its simulation is
cubic per native instruction, including division, and halts within the padded
private clock under explicit input-size bounds.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.RelayScan

open Turing.MultiTapeTM

private abbrev bankReg : Fin 25 → Fin 27 := Fin.castAdd 2

private def loaded : Code .exact 27 :=
  .seq (Realization.inputPrefix 25 26 bankReg) (code.rename bankReg)

/-- Fixed 27-register private program on ordinary word-list inputs, including its final halt. -/
def processor : WordRAM.Program Basis.exact 27 :=
  loaded.program (bankReg 19)

/-- Lifting a checked relay scan to the flat processor costs at most 56 additional steps. -/
theorem processor_exec {w T : ℕ} (words : List ℕ) (x y : Data 25)
    (len : 25 ≤ words.length) (endFits : Fits w (words.length + 1))
    (regs : ∀ j : Fin 25, x.regs j = words.getD j.val 0)
    (mem : x.mem = (Data.init words : Data 25).mem) (run : ExecWithin w code x y T) :
    ∃ t ≤ T + 56, Executes w processor (.init words) (y.regs 19) t := by
  obtain ⟨out, both, view⟩ := run.inputPrefix_seq_rename words len endFits regs mem
  obtain ⟨steps, ht, hr⟩ := both
  have hv : out.regs (bankReg 19) = y.regs 19 := congrFun (congrArg Data.regs view) 19
  exact ⟨steps + 1, by omega, hv ▸ hr.executes (bankReg 19)⟩

/-- Prepared private frame: unary word width, binary native clock, then binary RAM words. -/
abbrev requestEncoding := encProd encUnary (encProd encNat (encList encNat))

/-- One fixed binary machine computes the native relay output at the padded private clock
for every admitted frame. Width, step count and data are all read from the frame itself. -/
theorem exists_private_machine :
    ∃ (n₀ tapes : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM tapes Bool Q),
      ∀ n w T words value, n₀ ≤ n → InputFits w words →
        (∃ t ≤ T, Executes w processor (.init words) value t) →
        words.length ≤ n^2 → T ≤ n^2 → w+1 ≤ n →
        (requestEncoding (w, T, words)).length ≤ n^18 →
        let last := tm.runFrom (tm.initCfg (requestEncoding (w, T, words))) (n^20)
        last.Halted ∧ last.output = encNat value := by
  exact Circuits.Frontier.SixPartyLayout.NativeRawLocalJob.exists_framed_privateClock
    processor (encList encNat) id (fun _ => 0) ComputableInOWithOutput.id'

open Layers Neighbors SlotDirection

/-- The single padded multitape machine accepts precisely the physical network's routing
predicate on every prepared four-port frame of the prescribed dimensions. This includes
launch positions and the predecessor wraparound. -/
theorem exists_physical_machine :
    ∃ (n₀ tapes : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM tapes Bool Q),
      ∀ (κ : Type) [LinearOrder κ] (n w h low side width base : ℕ) (key : BitString width → κ)
        (v : Position h)
        (out inc : Bool → Neighbors.Slot h low (side + width) ((h + low) * (h + low)) → Bool)
        (words : List ℕ),
        let L := physical v.1 low (side + width) base
        let mem := (Data.init words : Data 25).mem
        let T := 55 * L.slots + 58
        let last := tm.runFrom (tm.initCfg (requestEncoding (w, T, words))) (n ^ 20)
        n₀ ≤ n → 0 < side + width → Fits w (base + 4 * L.slots + 2 * (h + low)) →
        InputFits w words → 25 ≤ words.length → Fits w (words.length + 1) →
        (∀ j : Fin 25, (initial L mem).regs j = words.getD j.val 0) →
        (∀ b s, mem (L.outBase b + ordinal s) = (out b s).toNat) →
        (∀ b s, mem (L.incBase b + ordinal s) = (inc b s).toNat) →
        words.length ≤ n ^ 2 → T ≤ n ^ 2 → w + 1 ≤ n →
        (requestEncoding (w,T,words)).length ≤ n ^ 18 →
        last.Halted ∧ (last.output = encNat 1 ↔ Butterfly.checks
          (mask (Stationary.schedule side (Batcher.schedule key h low))) (fun _ _ => true)
          v out inc) := by
  obtain ⟨n₀, k, Q, hQ, tm, machine⟩ := exists_private_machine
  refine ⟨n₀, k, Q, hQ, tm, ?_⟩
  intro κ inst n w h low side width base key v out inc words L mem T last h₀ hwidth room
    hin len endFits regs ho hi hc ht hw hsetup
  obtain ⟨y, run, _, ok⟩ := physical_exec key v mem hwidth out inc room ho hi
  have flat := processor_exec words (initial L mem) y len endFits regs rfl run
  obtain ⟨halt, eqn⟩ := machine n w T words (y.regs 19) h₀ hin flat hc ht hw hsetup
  refine ⟨halt, ?_⟩
  rw [show last.output = encNat (y.regs 19) from eqn, encNat.injective.eq_iff]
  exact ok

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.RelayScan
