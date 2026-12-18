/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplay
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.Space

/-!
# Binary storage for the local replay query machine

Only the fixed control and output tags use finite encodings. Runtime window widths, counters,
input positions and head positions use binary encodings, and every window cell is stored
explicitly. No original input word occurs in the storage encoding.

`length_encConfig_le` bounds this representation by the local window width and the logarithm of
the original input length. All five native query-machine component certificates use the same
representation, including the step that updates each explicit local tape.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.QueryReplay

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput
open MultiTapeNTM.ConfigurationGraph

variable {k : ℕ} {Q : Type}

noncomputable section

variable [Finite Q]

/-- Encoding of `Config k Q` as `(inputLength, width, remaining, inputPos, control, heads, cells,
track)`: framed binary naturals for the four scalar fields, framed finite control state, framed
fixed-size head-position and cell-list families, and trailing finite output summary. -/
enc_structure encConfig : Config k Q where
  inputLength : encNat,
  width : encNat,
  remaining : encNat,
  inputPos : encNat,
  control : (encFinite (Option Q)),
  heads : (encPi (Index := Fin k) encNat),
  cells : (encPi (Index := Fin k) (encList encNat)),
  track : (encFinite OutputSummary)

end

variable [Finite Q]

/-- Native original-input query component. -/
theorem machine_query_inSpace (M : MultiTapeTM k Bool Q) :
    ComputableInSpaceWithOutput (machine M).query encConfig encNat
      (fun s => (encConfig s).length) := by
  space [machine]

/-- Native duration-zero stopping test. -/
theorem machine_halted_inSpace (M : MultiTapeTM k Bool Q) :
    ComputableInSpaceWithOutput (machine M).halted encConfig encBool
      (fun s => (encConfig s).length) := by
  space [machine]

/-- Native silent emission component; accumulated output is never copied into storage. -/
theorem machine_emit_inSpace (M : MultiTapeTM k Bool Q) :
    ComputableInSpaceWithOutput (machine M).emit
      (encProd encConfig (encSilentOption encBool)) encBits
      (fun p => (encProd encConfig (encSilentOption encBool) p).length) :=
  budget_const []

/-- Native silent final-output component. The caller reads the returned state separately. -/
theorem machine_finish_inSpace (M : MultiTapeTM k Bool Q) :
    ComputableInSpaceWithOutput (machine M).finish encConfig encBits
      (fun s => (encConfig s).length) :=
  budget_const []

/-- Explicit replay cell families include every cell and both layers of list framing. -/
theorem length_encCells_le (cells : Fin k → List ℕ) {width : ℕ}
    (hcells : ∀ h, (cells h).length ≤ 3 * width)
    (hcodes : ∀ h n, n ∈ cells h → n ≤ 2) :
    (encPi (encList encNat) cells).length ≤ k * (30 * width + 1) := by
  have hl (h : Fin k) : (encList encNat (cells h)).length ≤ 15 * width := by
    have hl' := length_encList_le encNat (cells h)
      (fun n hn => (length_encNat_le_self n).trans (hcodes h n hn))
    nlinarith [hcells h]
  simpa only [Fintype.card_fin, ← Nat.mul_assoc] using
    length_encPi_le (encList encNat) cells hl

/-- Explicit storage bound for valid local replay data. The coefficient depends only on the
fixed tape count and finite tags; the original input contributes only its logarithm. -/
theorem length_encConfig_le (s : Config k Q)
    (hremaining : s.remaining ≤ s.width) (hinput : s.inputPos ≤ s.inputLength + 1)
    (hheads : ∀ h, s.heads h ≤ 3 * s.width)
    (hcells : ∀ h, (s.cells h).length ≤ 3 * s.width)
    (hcodes : ∀ h n, n ∈ s.cells h → n ≤ 2) :
    (encConfig s).length ≤ 1024 * (k + 1) *
      (s.width + Nat.log2 s.inputLength + Nat.card (Option Q) + Nat.card OutputSummary + 1) := by
  have hN := length_encNat_le_log2 (j := s.inputLength) le_rfl
  have hb := length_encNat_le_self s.width
  have hr := (length_encNat_le_self s.remaining).trans hremaining
  have hi := length_encNat_le_log2_add_two hinput
  have hq := (length_encFinite_lt s.control).le
  have ht := (length_encFinite_lt s.track).le
  have hh : (encPi encNat s.heads).length ≤ k * (6 * s.width + 1) := by
    simpa only [Fintype.card_fin, ← Nat.mul_assoc] using length_encPi_le encNat s.heads
      (fun h => (length_encNat_le_self (s.heads h)).trans (hheads h))
  have hw := length_encCells_le s.cells hcells hcodes
  simp only [encConfig_apply, encConfigFields, length_encProd]
  nlinarith

@[local fun_prop]
private theorem cellOfCode_inSpace : ComputableInSpaceWithOutput cellOfCode encNat
    (encFinite (Option Bool)) (fun n => (encNat n).length) := by
  space [cellOfCode]

/-- Reading the symbols uses finite tuples only for the fixed number of tapes. -/
theorem symbols_inSpace : ComputableInSpaceWithOutput (symbols (k := k) (Q := Q)) encConfig
    (encPi (encFinite (Option Bool))) (fun s => (encConfig s).length) :=
  pi_linear fun _ => by space [symbols]

private theorem fixedActionTick_inSpace (a : Option (Action k Bool Q)) :
    ComputableInSpaceWithOutput (fun s : Config k Q =>
      { a.elim s (applyAction s) with remaining := s.remaining - 1 })
      encConfig encConfig (fun s => (encConfig s).length) := by
  cases a with
  | none =>
    dsimp only [Option.elim]
    space
  | some a =>
    have : ComputableInSpaceWithOutput (fun s : Config k Q =>
        MultiTapeNTM.ConfigurationGraph.inputMove s.inputLength s.inputPos a.inputTape)
        encConfig encNat (fun s => (encConfig s).length) := by
      cases a.inputTape <;> (dsimp only [MultiTapeNTM.ConfigurationGraph.inputMove]; space)
    have : ComputableInSpaceWithOutput (fun s : Config k Q =>
        fun h => move (s.heads h) (a.workTapes h).2) encConfig (encPi encNat)
        (fun s => (encConfig s).length) :=
      pi_linear fun h => by
        cases (a.workTapes h).2 <;> (dsimp only [move]; space)
    have : ComputableInSpaceWithOutput (fun s : Config k Q => (applyAction s a).cells)
        encConfig (encPi (encList encNat)) (fun s => (encConfig s).length) :=
      pi_linear fun h => by
        dsimp only [applyAction]
        cases (a.workTapes h).1 <;> (dsimp only; space)
    have := budget_finite (encC := encFinite OutputSummary) (fun t : OutputSummary =>
      t.append a.output) (encConfig_track_budget (k := k) (Q := Q) (budget_id (.refl _)))
    dsimp only [Option.elim, applyAction]
    exact encConfig_mk_budget (by space) (by space) (by space) (by assumption)
      (budget_const a.state) (by assumption) (by assumption) (by assumption)

/-- Native step component. Transition lookup ranges only over fixed finite control, input
symbols and the fixed tuple of work symbols; the windows themselves remain explicit lists. -/
theorem machine_next_inSpace (M : MultiTapeTM k Bool Q) :
    ComputableInSpaceWithOutput (machine M).next
      (encProd encConfig (encSilentOption encBool)) encConfig
      (fun p => (encProd encConfig (encSilentOption encBool) p).length) := by
  classical
  have := symbols_inSpace (k := k) (Q := Q)
  have ha := budget_finite (encC := encFinite (Option (Action k Bool Q)))
    (fun q : Option Q × Option Bool × (Fin k → Option Bool) =>
      q.1.map fun c => M.tr c q.2.1 q.2.2)
    (by space [MultiTapeNTM.ConfigurationGraph.inputSymbol] : ComputableInSpaceWithOutput
      (fun p : Config k Q × Option Bool =>
        (p.1.control, MultiTapeNTM.ConfigurationGraph.inputSymbol p.1.inputLength p.1.inputPos p.2,
          symbols p.1))
      (encProd encConfig (encSilentOption encBool))
      (encProd (encFinite (Option Q)) (encProd (encSilentOption encBool)
        (encPi (encFinite (Option Bool)))))
      fun p => (encProd encConfig (encSilentOption encBool) p).length)
  refine (finite_cases ha fun a =>
    budget_comp_linear (fixedActionTick_inSpace a) (fst _ _)).of_enc_eq fun p => ?_
  simp only [machine, tick]
  cases p.1.control <;> rfl

end Turing.MultiTapePTM.BlockComputation.QueryReplay
