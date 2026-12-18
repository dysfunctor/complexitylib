/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SublinearPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# A universal interpreter step with an external input head

When the input head is kept on its read-only tape, a transition needs the scanned symbol and one
bit distinguishing the left endpoint from every other position. Store this bit in the existing
configuration field as `0` or `1`. After running Christian Reitwiessner's `stepWith`, the change
in this field gives the physical movement. The next state, work tapes and output symbol are exact.

`exists_stepWith_inputMarker` bounds the workspace of a fixed native machine executing this local
transition from its encoded request. The machine reads a bounded prefix of the unary input
symbol. Values beyond this cutoff miss every key in the description. Consequently every token
strictly before a reachable input head is bounded by the description length.
-/

public section

namespace Turing.MultiTapeTM.Universal

/-- Replace the input coordinate by a left-end marker: zero at the left end and one elsewhere. -/
@[expose] def SCfg.withInputMarker (c : SCfg) : SCfg :=
  {c with inputPos := min c.inputPos 1}

/-- One local transition recovers the full transition, including its emitted symbol and the new
input position. The absolute coordinate occurs only in the reconstruction of the physical head. -/
theorem stepWith_withInputMarker (d : Desc) (c : SCfg) (a : Option ℕ) :
    let next := stepWith d c.withInputMarker a
    stepWith d c a =
      ({next.1 with inputPos := c.inputPos - 1 + next.1.inputPos}, next.2) := by
  obtain ⟨q, p, ts⟩ := c
  have hp : p - 1 + min p 1 = p := by omega
  have hm (m : SignType) : moveInput p a m = p - 1 + moveInput (min p 1) a m := by
    cases p <;> cases m <;> cases a <;> simp [moveInput]
  cases q with
  | none => simp [SCfg.withInputMarker, stepWith, hp]
  | some q =>
    dsimp only [SCfg.withInputMarker, stepWith]
    split
    · next h => rw [h, hp]
    · next e h => rw [h, ← hm]

/-- The input symbol matched by a table entry is within the description length. -/
private theorem table_input_le {d : Desc} {e : Key × Act} (he : e ∈ d.table) :
    e.1.input.getD 0 ≤ descLen d :=
  (getD_le_length_eSym e.1.input).trans <| (eKey_input_length_le e.1).trans <|
    (length_le_encProd_left eKey eAct e).trans <|
    (length_le_encList_of_mem (encProd eKey eAct) he).trans (eDesc_table_length_le d)

/-- Capping an input symbol above the description length preserves the first matching table
row. Oversized symbols miss every row, including after capping. -/
theorem find?_clip (d : Desc) (q : ℕ) (work : List (Option ℕ)) (a : Option ℕ) (n : ℕ)
    (hn : descLen d < n) :
    d.table.find? (·.1 = ⟨q, a.map (min n), work⟩) = d.table.find? (·.1 = ⟨q, a, work⟩) := by
  cases a with
  | none => rfl
  | some v =>
    by_cases hv : v ≤ n
    · simp [min_eq_right hv]
    · have miss (w : ℕ) (hw : descLen d < w) :
          d.table.find? (·.1 = ⟨q, some w, work⟩) = none := by
        apply List.find?_eq_none.mpr
        intro e he
        simp only [decide_eq_true_eq]
        intro heq
        have hinput := table_input_le he
        rw [show e.1.input = some w from congrArg Key.input heq] at hinput
        exact (Nat.not_lt_of_le hinput) hw
      simp only [Option.map_some, min_eq_left (by omega : n ≤ v), miss n hn, miss v (by omega)]

/-- Truncating an observed symbol strictly above the description length preserves every
transition: both the oversized symbol and its cutoff miss every table key. -/
theorem stepWith_clip (d : Desc) (c : SCfg) (a : Option ℕ) (n : ℕ)
    (hn : descLen d < n) : stepWith d c (a.map (min n)) = stepWith d c a := by
  cases h : c.state with
  | none => simp only [stepWith, h]
  | some q =>
    simp only [stepWith, h, find?_clip d q (c.workTapes.map Tape.read) a n hn]
    cases hrow : d.table.find? (·.1 = ⟨q, a, c.workTapes.map Tape.read⟩) with
    | none => rfl
    | some row =>
      cases row.2.inputTape <;> cases a <;> rfl

/-- Every input symbol strictly before a reachable head position fits in the description.
To cross a new symbol the machine must take a transition whose key matches it. -/
theorem inputSymbol_le_of_lt_run_inputPos (d : Desc) (x : List ℕ) (j : ℕ) {p : ℕ}
    (hp : p < (run d x j).inputPos) : (inputSymbol x p).getD 0 ≤ descLen d := by
  induction j with
  | zero =>
    change p < 1 at hp
    obtain rfl : p = 0 := by omega
    simp [inputSymbol]
  | succ j ih =>
    by_cases h : p < (run d x j).inputPos
    · exact ih h
    rw [run_succ, step] at hp
    split at hp
    · exact (h hp).elim
    · split at hp
      · exact (h hp).elim
      next e he =>
        have hk := List.find?_some he
        simp only [decide_eq_true_eq] at hk
        have hs := table_input_le (List.mem_of_find?_eq_some he)
        rw [hk] at hs
        suffices p = (run d x j).inputPos by simpa only [this, SCfg.key] using hs
        change p < moveInput _ _ e.2.inputTape at hp
        refine Nat.le_antisymm (Nat.le_of_lt_succ (hp.trans_le ?_)) (by omega)
        cases e.2.inputTape <;> simp only [moveInput] <;> first | omega | split <;> omega

/-- Read only as many bits of the unary input symbol as the framed description and configuration
can distinguish. A longer symbol misses every transition key. -/
private theorem stepWith_prefix_space :
    ∃ t,
      ComputableInOWithOutput (fun c : WCtx => stepWith c.desc c.cfg c.sym) eWCtx
      (encProd eCfg eSym)
      t (fun c => (encProd eDesc eCfg c.1).length) := by
  let encDC := encProd eDesc eCfg
  let bits (c : WCtx) := (c.1, eSym c.sym)
  let width (dc : Desc × SCfg) := (encDC dc).length
  let clip (c : WCtx) : WCtx := (c.1, c.sym.map (min (width c.1 - 1)))
  have hwidth (dc : Desc × SCfg) : descLen dc.1 < width dc - 1 := by
    enc_len [width, encDC, descLen, eDesc_apply]
  have hclip (c : WCtx) : eSym (clip c).sym = (eSym c.sym).take (width c.1) := by
    have hw : width c.1 - 1 + 1 = width c.1 := by have := hwidth c.1; omega
    obtain ⟨dc, _ | a⟩ := c
    · rw [← hw]; simp [clip, WCtx.sym, eSym]
    · rw [← hw]; simp [clip, WCtx.sym, eSym, encUnary_apply]
  have hf := (ComputableInOWithOutput.fstAfterFrame encDC encBits).prod
    (ComputableInOWithOutput.takeAfterFrame (ComputableInOWithOutput.lengthUnary.comp_enc encDC))
  have hc := (hf.of_encIn_eq bits (encD := eWCtx) fun _ => rfl).of_enc_eq
    (g := clip) (encC := eWCtx) (fun c =>
      congrArg (fun tail => delimit (encDC c.1) ++ tail) (hclip c))
  have hs := (stepWith_inO.comp hc).of_enc_eq (g := fun c : WCtx => stepWith c.desc c.cfg c.sym)
    (fun c => by rw [← stepWith_clip c.desc c.cfg c.sym _ (hwidth c.1)]; rfl)
  refine ⟨fun c => 3 * width c.1 + wTime (clip c), hs.mono 9
    (fun c => by dsimp [bits, width]; omega) (fun c => ?_)⟩
  have := List.length_take_le (width c.1) (eSym c.sym)
  have hc' := congrArg List.length (hclip c)
  enc_len [Function.comp_apply, bits, eWCtx, clip, WCtx.sym, width, encDC] at *

/-- A single fixed machine executes the universal transition on a reachable configuration with
a local input marker and a supplied scanned symbol. Its work cells are linear in description
length times simulated space, independently of the unary symbol size. The bound holds for every
run prefix. -/
theorem exists_stepWith_inputMarker :
    ∃ (c k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapeTM k Bool State),
      ∀ (d : Desc) (x : List ℕ) (j : ℕ) (a : Option ℕ),
        let localCfg := (run d x j).withInputMarker
        ∃ time, machine.ComputesInTimeAndSpace (eWCtx ((d, localCfg), a))
          (encProd eCfg eSym (stepWith d localCfg a)) time
          (c * ((descLen d + 1) * (simSpace d x j + 1))) := by
  obtain ⟨_, c, ⟨k, State, hfinite, machine, hmachine⟩, _⟩ := stepWith_prefix_space
  refine ⟨c * 128, k, State, hfinite, machine, ?_⟩
  intro d x j a
  let ctx : WCtx := ((d, (run d x j).withInputMarker), a)
  have hcfg := length_eCfg_set_inputPos_le_space d x j (min (run d x j).inputPos 1) 0
    (Nat.min_le_right ..)
  change (eCfg (run d x j).withInputMarker).length ≤ _ at hcfg
  have hsize : (encProd eDesc eCfg ctx.1).length + 1 ≤
      128 * ((descLen d + 1) * (simSpace d x j + 1)) := by
    simp only [cfgSpaceBound, show (encNat (0 + 1)).length = 1 from rfl] at hcfg
    simp only [ctx, length_encProd]
    nlinarith [tapes_le d]
  have hrun := hmachine ctx
  exact ⟨_, hrun.1, hrun.2.1, hrun.2.2.mono (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left c hsize)⟩

end Turing.MultiTapeTM.Universal
