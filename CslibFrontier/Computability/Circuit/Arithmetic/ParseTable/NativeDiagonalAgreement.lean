/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalOutput
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeJobColumnSingleton
-- Reuse the word bound for the memory initialized by the public counter.
import all CslibFrontier.Computability.WordRAM.Trace.PublicCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Agreement for the prime-characteristic diagonal verifier

The public register bounds depend only on the dimensions of the memory layout. In
particular, they are available when encoding the start row in the static program data.
The public count and the local coefficient identity then use the same padded diagram for
each source, giving agreement with the signed column at every target.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.SignedReplay.PrivateBatch
open Turing.MultiTapeTM Universal
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
open Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.WordRAM.Probe.NativeTraceCheck
open CartierRow

/-- The guess bank and the singleton branch fit before the static data is serialized. -/
theorem diagonalStartRegs_fits {w a H colL : ℕ} (rAdm rCartier : ℕ) (L : DiagonalLayout)
    (hCA : Fits w L.cABase) (hH : 2 * H < 2 ^ w) (ha : a ≤ 2 ^ w)
    (ha0 : 0 < a) (hL : colL < 2 ^ w) :
    ∀ j, Fits w (diagonalStartRegs rAdm rCartier w a H colL L j) := by
  have hDest := hCA.of_le L.dest_le_cABase
  have hAdv := hCA.of_le L.adviceLen_le_cABase
  have hTop := hAdv.of_le ((Nat.le_add_right L.topPtr L.W_pad).trans
    (L.topPtr_add_W_pad_le_storeLen.trans L.storeLen_le_base))
  have hSeed : Fits w (L.seedBase + (L.h + 2)) :=
    hAdv.of_le ((Nat.le_add_right _ L.graphAdvLen).trans L.storeLen_le_base)
  let x := LocalGuardTail.initialCaller rAdm rCartier L.topPtr (fun _ => 0)
  have hx : x.Bounded w :=
    LocalGuardTail.initialCaller_bounded hTop (fun _ => hCA.of_le (Nat.zero_le _))
  let high := NativeJobColumnSingleton.caller L.h L.targetBase L.seedBase x
  have hh : high.Bounded w :=
    NativeJobColumnSingleton.caller_bounded x hx (h := L.h) (targetBase := L.targetBase)
      hAdv hSeed
  exact (NativeJobColumnGuess.initial_bounded_of_layout (h := L.h) (base := L.base)
    L.copyLayout high hh (L.copyLayout_valid w hCA) hDest hH ha ha0 hL).1

/-- Every value in the encoded start row fits in a single original word. -/
theorem diagonalOrigStartRow_bits {rAdm rCartier w a H colL : ℕ} {L : DiagonalLayout}
    (hregs : ∀ j, Fits w (diagonalStartRegs rAdm rCartier w a H colL L j)) :
    ∀ x ∈ diagonalOrigStartRow rAdm rCartier w a H colL L, x.bits.length ≤ w := by
  intro x hx
  obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hx
  apply length_encNat_le_of_lt_two_pow
  cases RowAdjacency.columnAt c with
  | status | value => exact Nat.two_pow_pos _
  | reg i => exact hregs i

/-- Fix the public machines before choosing the graph. It suffices to prove the integer
slot decomposition and the per-source coefficient identity for the very same descriptions.
Use each source’s own assignment type in the signed-count identity. -/
theorem exists_diagonal_agreement (d : Desc) :
    ∃ (checker processor : Desc) (threshold : ℕ),
      Signed.valid checker ∧ Signed.valid processor ∧
      4096 ≤ threshold ∧ 2 * ((Encoding.delimit (eDesc checker)).length + 1) ≤ threshold ∧
      16 * (eDesc processor).length + 64 ≤ threshold ∧
      HasDiagonalAgreement checker processor d threshold := by
  obtain ⟨checker, processor, threshold, hc, hp, h1, h2, h3, hcount⟩ :=
    exists_verifierDiagram_publicCount d
  refine ⟨checker, processor, threshold, hc, hp, h1, h2, h3, ?_⟩
  intro emit addr sel cmp family alu q _ k _ _ _ _ n sz h a R r w t B param g u p regs dst hfit
    hT ht hn hw hfields hregs S H L J seed output
  obtain ⟨advice, inner, haddr, hdecomp, hcap, hinner⟩ := output
  let s : Registers r := ⟨0, regs⟩
  let mem := fun src => WordRAM.Probe.adviceMemory (advice src)
  let spec := augmentedExteriorSpec w n t s
  let diagrams := fun src =>
    verifierDiagram spec (h1.trans hT) (h2.trans hT) (h3.trans hT)
      (augmentedReadOutputIndex r (w + 1) n t)
      (augmentedReadOutputIndex_injective r (w + 1) n t) (mem src) (hcap src)
  let word := fun src => diagramWords (diagrams src)
  refine ⟨_, ?_, word, ?_⟩
  · infer_instance
  intro bits hH ha hL target
  -- Count the target's accepting jobs on the very diagram used to define its words.
  have hsigned := hcount emit addr sel cmp family alu w n t p s (advice target) dst hfit hT ht
    (hn.of_le (Nat.sqrt_le_self n)) hw hfields hregs (haddr target)
    (h1.trans hT) (h2.trans hT) (h3.trans hT) 0 R (mem target) (hcap target)
  have hMod : (signedContraction (word target) : ZMod q) =
      ((∑ slots : Fin t → Slot (w + 1),
        (verifyJobs (w + 1) p t slots s (mem target)).elim 0
          (fun z => (z.accepted n.sqrt).elim 0 (privateWeight n d)) : ℤ) : ZMod q) := by
    have hbounded : (s.attach (mem target)).data.Bounded (w + 1) :=
      ⟨hregs, (advice_bounds (advice target) (haddr target)).1⟩
    have hdiag : signedContraction (word target) =
        ∑ τ, signedContraction (LinkerWords.word (diagrams target τ)) :=
      signedContraction_diagramFamily (diagrams target)
    rw [hdiag, hsigned]
    rw [sum_verifyJobs (w + 1) p t s (mem target) hbounded]
    congr 1
    congr 1
    exact List.map_congr_left fun o _ => observe_bind_eq_elim n.sqrt n d o
  -- The empty job contributes the seed indicator. Each other summand uses the
  -- coefficient of the source's diagram, multiplied by its Cartier entry.
  rw [hMod, hdecomp target, privateWeight_nil,
    cast_card_binaryProcessorColumn (R := ZMod q) (s := sz) param (Equiv.refl _) word hH ha hL
      (fun m => MatrixEntryChoices B u S H (polynomialAmbient (∏ i, g i)) (ambientExponent m))
      seed target]
  rw [Int.cast_add, Int.cast_sum]
  congr 1
  · by_cases hts : target = seed <;> simp [hts]
  · refine Finset.sum_congr rfl fun pair _ => ?_
    dsimp only
    have heq := hinner pair.1 (h1.trans hT) (h2.trans hT) (h3.trans hT)
      (fun j => pair.2.val (param j))
    rw [Int.cast_mul, Int.cast_natCast, ← heq, wiringPolynomial,
      coeff_contraction_eq_card_records, Int.cast_natCast, mul_comm]

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
