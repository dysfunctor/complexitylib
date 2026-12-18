/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.TreeReduction
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.BlockScanner
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.BalancedParameters
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.NormalizePoint
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.RawControllerNeed
import CslibFrontier.Foundations.Data.Nat.AffineBound
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.CallBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.FirstHalt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.TreeEval.Ary.Packed.AssignmentLabelsCorrect
import CslibFrontier.Computability.TreeEval.Ary.Packed.ParametersSpace
import CslibFrontier.Computability.TreeEval.Ary.Packed.QueryGateSpace
import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerOutput
import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerPoint
import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerZero
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `O(√(g log g) + log |enc|)`-space evaluation of unbounded-fan-in `{NOT, AND, OR, XOR}` circuits

This module compiles the binary Tree Evaluation reduction (`TreeReduction`) and streaming block
scanner (`BlockScanner`) following [SibgatullinWilliams2026] and [Shalunov2025] through the packed
Cook–Mertz controller (`RawController.Query`, `QueryGate`, `BalancedParameters`) into a native
deterministic multitape Turing machine (`MultiTapeTM`) evaluating any single-output
unbounded-fan-in `{NOT, AND, OR, XOR}` circuit (`Unbounded.extSignature`,
`Unbounded.extInterpretation (modGate 2)`), with **no** bound on gate fan-ins or total wire count.

## Source → Lean mapping

* **Machine & encoding model**: deterministic multitape Turing machines (`MultiTapeTM`,
  `ComputableInTimeAndSpace`, `DSPACE`) over canonical binary encodings
  `encUnboundedXorCircuitValue` (framed `Unbounded.encExtCircuit 1` paired with `encBits` input)
  and `encCircuitValue` (`Cslib.Complexity.CircuitValue`).
* **Gate basis & size parameter**: gate count `g = c.size` over `Unbounded.extSignature` under
  `Unbounded.extInterpretation (modGate 2)` (unbounded-fan-in `{NOT, AND, OR, XOR}` with arbitrary
  fan-in and wire count; constants `false`/`true` as arity-0 `OR`/`AND`), and canonical fan-in-2
  De Morgan `Boolean.signature` for `CircuitValue`.
* **Circuit-evaluation headlines**:
  - `computableInSpace_eval_unboundedXorCircuit`:
    `O(√(g · (⌊log₂ g⌋ + 1)) + ⌊log₂ |enc(c, x)|⌋ + 1)` space evaluation on `MultiTapeTM`
    following [SibgatullinWilliams2026] and [Shalunov2025].
  - `unboundedXorCircuitValue_mem_DSPACE_sqrt`: class-level
    `UnboundedXorCircuitValue ∈ DSPACE encUnboundedXorCircuitValue (fun L => √(L · (⌊log₂ L⌋ + 1)))`
    bound.
  - `computableInSpace_eval_circuitValue` and `circuitValue_mem_DSPACE_sqrt`: fan-in-2 De Morgan
    `CircuitValue` corollaries via logspace gate remapping following [Shalunov2025].
* **Scope**: block width (`BalancedParameters.blockWidth`), packed Cook–Mertz parameters
  (`RawController.Query`), and `QueryMachine` constants are formalization choices; this module
  handles `{NOT, AND, OR, XOR}` and De Morgan circuits (not arbitrary non-commutative unbounded
  gates or general RAM models).

## Main definitions

* `Cslib.Complexity.UnboundedCircuitSpace.embedDeMorganInstance`: embeds a fan-in-2 De Morgan
  `CircuitValueInstance` into `UnboundedXorCircuitValueInstance` while preserving gate count and
  output.

## Main results

* `Cslib.Complexity.UnboundedCircuitSpace.computableInSpace_eval_unboundedXorCircuit`:
  evaluates any `g`-gate `{NOT, AND, OR, XOR}` circuit on `MultiTapeTM` in deterministic space
  `O(√(g · (⌊log₂ g⌋ + 1)) + ⌊log₂ |enc(c, x)|⌋ + 1)`.
* `Cslib.Complexity.UnboundedCircuitSpace.unboundedXorCircuitValue_mem_DSPACE_sqrt`:
  `UnboundedXorCircuitValue ∈ DSPACE encUnboundedXorCircuitValue (fun L => √(L · (⌊log₂ L⌋ + 1)))`.
* `Cslib.Complexity.UnboundedCircuitSpace.computableInSpace_eval_circuitValue`,
  `Cslib.Complexity.UnboundedCircuitSpace.circuitValue_mem_DSPACE_sqrt`:
  `O(√(g log g) + log |enc|)` and `DSPACE(√(L log L))` corollaries on canonical fan-in-2 De Morgan
  `Cslib.Complexity.CircuitValue`.

## References

* [D. Sibgatullin and R. Williams, *Space-Efficient Simulations Beyond Multitape Turing Machines*,
  ECCC TR26-223, 2026][SibgatullinWilliams2026]
* [Y. Shalunov, *Improved Bounds on the Space Complexity of Circuit Evaluation*,
  arXiv:2504.20950, 2025][Shalunov2025]
-/

public section

namespace Cslib.Complexity.UnboundedCircuitSpace

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.Complexity
open Cslib.TreeEval.Ary Cslib.TreeEval.Ary.Packed
open scoped RawController RawController.Query
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
open _root_.Turing.MultiTapePTM.BlockComputation

/-! ### 1. Auxiliary `ComputableInSpaceWithOutput` lemmas and `evalBlockStep` congruence -/

private def nodeCoordsStep (ji : ℕ × ℕ) (c : ℕ) : ℕ × ℕ :=
  (if c = 0 then ji.1 else ji.2 - 1, ji.2 - 1)

private theorem nodeCoords_eq_foldl (j : ℕ) (path : List ℕ) :
    nodeCoords j path = path.foldl nodeCoordsStep (j, j) := rfl

private theorem nodeCoords_foldl_le (j : ℕ) (l : List ℕ) (a b : ℕ) (ha : a ≤ j) (hb : b ≤ j) :
    (l.foldl nodeCoordsStep (a, b)).1 ≤ j ∧
    (l.foldl nodeCoordsStep (a, b)).2 ≤ j := by
  induction l generalizing a b with
  | nil => exact ⟨ha, hb⟩
  | cons c rest ih =>
    simp only [List.foldl_cons, nodeCoordsStep]
    exact ih _ _ (by split_ifs <;> omega) (by omega)

private theorem nodeCoords_inSpace :
    ComputableInSpaceWithOutput (fun q : ℕ × List ℕ => nodeCoords q.1 q.2)
      (encProd encNat (encList encNat)) (encProd encNat encNat)
      fun q => (encProd encNat (encList encNat) q).length := by
  let encIn := encProd encNat (encList encNat)
  have hstep : ComputableInSpaceWithOutput (fun q : (ℕ × ℕ) × ℕ => nodeCoordsStep q.1 q.2)
      (encProd (encProd encNat encNat) encNat) (encProd encNat encNat)
      fun q => (encProd (encProd encNat encNat) encNat q).length := by
    space [nodeCoordsStep]
  have hstate (q : ℕ × List ℕ) (i : ℕ) (_hi : i ≤ q.2.length) :
      (encProd encNat encNat ((q.2.take i).foldl nodeCoordsStep (q.1, q.1))).length ≤
        2 * (encIn q).length + 1 := by
    obtain ⟨h1, h2⟩ := nodeCoords_foldl_le q.1 (q.2.take i) q.1 q.1 le_rfl le_rfl
    have hl1 := length_encNat_mono h1
    have hl2 := length_encNat_mono h2
    dsimp only [encIn]
    enc_len
  have hspace (q : ℕ × List ℕ) (i : ℕ) (hi : i < q.2.length) :
      (encProd (encProd encNat encNat) encNat
        ((q.2.take i).foldl nodeCoordsStep (q.1, q.1), q.2[i])).length ≤
        8 * ((encIn q).length + 1) := by
    have hs := hstate q i hi.le
    have he := length_le_encList_of_mem encNat (List.getElem_mem hi)
    dsimp only [encIn] at hs ⊢
    rw [length_encProd, length_encProd] at hs
    enc_len
  have hfold := ComputableInSpaceWithOutput.foldl (step := nodeCoordsStep)
    (Q := fun q => 8 * ((encIn q).length + 1)) (B := fun q => 2 * (encIn q).length + 1)
    (snd encNat (encList encNat))
    (budget_prod (fst encNat (encList encNat)) (fst encNat (encList encNat)))
    hstep hspace hstate
  refine (hfold.weaken (.of_le_linear 16 16 fun q => by
    dsimp only [encIn]
    simp only [length_encProd]
    omega)).of_enc_eq fun q => ?_
  rw [nodeCoords_eq_foldl]

private theorem evalBlockGate_congr_fns (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc₁ acc₂ V₁ V₂ : ℕ → Bool) (out : List Bool) (t : ℕ)
    (ht : t < b) (hacc : ∀ u < b, acc₁ u = acc₂ u) (hV : ∀ u < b, V₁ u = V₂ u) :
    evalBlockGate n gates x b j i acc₁ V₁ out t =
      evalBlockGate n gates x b j i acc₂ V₂ out t := by
  by_cases hv : j * b + t < gates.length
  · simp only [evalBlockGate, hv, ↓reduceDIte]
    have hinit : (if i = 0 then opInit (opKindOfNat gates[j * b + t].1.toNat) else acc₁ t) =
        (if i = 0 then opInit (opKindOfNat gates[j * b + t].1.toNat) else acc₂ t) := by
      split_ifs <;> simp [hacc t ht]
    rw [hinit]
    congr 1
    funext c w
    split_ifs with h1 h2
    · rfl
    · have hu : w - (n + (i - 1) * b) < b := by
        have hmul : i * b = (i - 1) * b + b := by
          cases i with
          | zero => omega
          | succ i' => simp [Nat.add_mul]
        omega
      rw [hV _ hu]
    · rfl
    · rfl
  · simp only [evalBlockGate, hv, ↓reduceDIte]

private theorem evalBlockPrefix_congr_fns (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc₁ acc₂ V₁ V₂ : ℕ → Bool)
    (hacc : ∀ u < b, acc₁ u = acc₂ u) (hV : ∀ u < b, V₁ u = V₂ u) (len : ℕ) (hlen : len ≤ b) :
    evalBlockPrefix n gates x b j i acc₁ V₁ len =
      evalBlockPrefix n gates x b j i acc₂ V₂ len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [evalBlockPrefix_succ, evalBlockPrefix_succ, ih (by omega),
      evalBlockGate_congr_fns n gates x b j i acc₁ acc₂ V₁ V₂ _ len hlen hacc hV]

private theorem evalBlockStep_congr_fns (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc₁ acc₂ V₁ V₂ : ℕ → Bool)
    (hacc : ∀ u < b, acc₁ u = acc₂ u) (hV : ∀ u < b, V₁ u = V₂ u) :
    evalBlockStep n gates x b j i acc₁ V₁ = evalBlockStep n gates x b j i acc₂ V₂ := by
  funext t
  simp only [evalBlockStep, evalBlockStepList]
  rw [evalBlockPrefix_congr_fns n gates x b j i acc₁ acc₂ V₁ V₂ hacc hV b le_rfl]

/-! ### 2. Leaf chunk-streaming machine (`leafQM`) -/

private structure LeafState where
  alphabet : ℕ
  r : ℕ
  phase : ℕ
  evalSt : BlockEvalState
  remMask : ℕ
  idx : ℕ
  chunks : List ℕ

private enc_structure encLeafState : LeafState where
  alphabet : encNat, r : encNat, phase : encNat, evalSt : encBlockEvalState,
  remMask : encNat, idx : encNat, chunks : (encList encNat)

private def leafInit (p : BlockEvalParams) (alphabet r : ℕ) : LeafState :=
  ⟨alphabet, r, 0, blockEvalInit p, 0, 0, []⟩

private def leafQM : QueryMachine LeafState where
  init := leafInit ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ 0 0
  query s := if s.phase = 0 then blockEvalQM.query s.evalSt else 0
  next q :=
    let s := q.1
    if s.phase = 0 then
      if blockEvalQM.halted s.evalSt then
        { s with phase := 1, remMask := s.evalSt.outMask, idx := 0, chunks := [] }
      else
        { s with evalSt := blockEvalQM.next (s.evalSt, q.2) }
    else if s.idx < s.r then
      let digit := if s.alphabet = 0 then 0 else s.remMask % s.alphabet
      { s with remMask := s.remMask / s.alphabet, idx := s.idx + 1, chunks := s.chunks ++ [digit] }
    else s
  emit _ := []
  halted s := decide (s.phase ≠ 0 ∧ s.r ≤ s.idx)
  finish _ := []

private def leafAnswer (s : LeafState) : RawController.Reply := ⟨1, s.chunks⟩

attribute [local fun_prop] blockEvalInit_inSpace blockEvalQM_query_inSpace
  blockEvalQM_next_inSpace blockEvalQM_halted_inSpace

private theorem leafInit_inSpace :
    ComputableInSpaceWithOutput (fun q : BlockEvalParams × ℕ × ℕ => leafInit q.1 q.2.1 q.2.2)
      (encProd encBlockEvalParams (encProd encNat encNat)) encLeafState
      fun q => (encProd encBlockEvalParams (encProd encNat encNat) q).length := by
  space [leafInit]

private theorem leafQM_query_inSpace :
    ComputableInSpaceWithOutput leafQM.query encLeafState encNat fun s => (encLeafState s).length :=
      by
  space [leafQM]

private theorem leafQM_next_inSpace :
    ComputableInSpaceWithOutput leafQM.next (QueryMachine.encStateRead encLeafState) encLeafState
      fun p => (QueryMachine.encStateRead encLeafState p).length := by
  space [leafQM]

private theorem leafQM_halted_inSpace :
    ComputableInSpaceWithOutput leafQM.halted encLeafState encBool fun s =>
      (encLeafState s).length := by
  space [leafQM]

private theorem leafAnswer_inSpace :
    ComputableInSpaceWithOutput leafAnswer encLeafState RawController.encReply
      fun s => (encLeafState s).length := by
  space [leafAnswer]

private def leafSpaceBound (paramsLen b alphabet r L : ℕ) : ℕ :=
  16 * blockEvalSpaceBound paramsLen b L + 16 * (encNat alphabet).length + 16 * (encNat r).length +
    4 * (r * (2 * (encNat alphabet).length + 1)) + 64

private theorem leafState_enc_le {alphabet r ph remMask idx paramsLen b L : ℕ}
    {evalSt : BlockEvalState} {chunks : List ℕ}
    (hph : ph ≤ 1) (heval : (encBlockEvalState evalSt).length ≤ blockEvalSpaceBound paramsLen b L)
    (hrem : (encNat remMask).length ≤ b) (hidx : idx ≤ r)
    (hch : (encList encNat chunks).length ≤ r * (2 * (encNat alphabet).length + 1)) :
    (encLeafState ⟨alphabet, r, ph, evalSt, remMask, idx, chunks⟩).length ≤
      leafSpaceBound paramsLen b alphabet r L := by
  have h1 : (encNat ph).length ≤ 1 := by
    rw [length_encNat_eq_size]; exact Nat.size_le.mpr (by omega)
  have h2 := length_encNat_mono hidx
  have hb_le : b ≤ blockEvalSpaceBound paramsLen b L := by dsimp only [blockEvalSpaceBound]; omega
  dsimp only [leafSpaceBound]
  enc_len [encLeafState_apply]

private theorem leafQM_runs {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (p : BlockEvalParams) (alphabet : ℕ) (halph : 0 < alphabet)
    (hn : p.n = n) (hg : p.g = c.size)
    (hcirc : p.circLen = (Unbounded.encExtCircuit 1 ⟨n, c⟩).length)
    (hi0 : p.i = 0) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    let B := leafSpaceBound (encBlockEvalParams p).length p.b alphabet p.r w.length
    ∃ T st,
      leafQM.runFrom w (leafInit p alphabet p.r) T = st ∧
      (∀ t < T, leafQM.halted (leafQM.runFrom w (leafInit p alphabet p.r) t) = false) ∧
      leafQM.halted st = true ∧
      (∀ t ≤ T, (encLeafState (leafQM.runFrom w (leafInit p alphabet p.r) t)).length ≤ B) ∧
      ∃ mask < 2 ^ p.b,
        (∀ t : Fin p.b, mask.testBit t.val =
          evalBlockStep n c.code.1 (List.ofFn x) p.b p.j 0 (fun _ => false) (fun _ => false) t) ∧
        st.chunks = List.ofFn fun u : Fin p.r => gridDigit alphabet mask u.val := by
  intro w B
  obtain ⟨T₀, stEnd, hrun₀, hpre₀, hbd₀, hhalt₀, -, hmask_lt, hmask_tb⟩ :=
    blockEvalQM_runs c x p hn hg hcirc
  have hph0 : ∀ t ≤ T₀,
      leafQM.runFrom w (leafInit p alphabet p.r) t =
        ⟨alphabet, p.r, 0, blockEvalQM.runFrom w (blockEvalInit p) t, 0, 0, []⟩ := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [QueryMachine.runFrom_succ, ih (by omega), QueryMachine.step]
      have hnh_ev : blockEvalQM.halted (blockEvalQM.runFrom w (blockEvalInit p) t) = false :=
        hpre₀ t (by omega)
      simp only [leafQM, ne_eq, not_true_eq_false, false_and, decide_false, Bool.false_eq_true,
        ↓reduceIte, hnh_ev]
      congr 1
      rw [QueryMachine.runFrom_succ, QueryMachine.step, hnh_ev]
      rfl
  have hst1 : leafQM.runFrom w (leafInit p alphabet p.r) (T₀ + 1) =
      ⟨alphabet, p.r, 1, stEnd, stEnd.outMask, 0, []⟩ := by
    rw [QueryMachine.runFrom_succ, hph0 T₀ le_rfl, hrun₀, QueryMachine.step]
    simp only [leafQM, ne_eq, not_true_eq_false, false_and, decide_false, Bool.false_eq_true,
      ↓reduceIte, hhalt₀]
  have hph1 : ∀ u ≤ p.r,
      leafQM.runFrom w ⟨alphabet, p.r, 1, stEnd, stEnd.outMask, 0, []⟩ u =
        ⟨alphabet, p.r, 1, stEnd, stEnd.outMask / alphabet ^ u, u,
          List.ofFn fun k : Fin u => gridDigit alphabet stEnd.outMask k.val⟩ := by
    intro u hu
    induction u with
    | zero => simp
    | succ u ih =>
      rw [QueryMachine.runFrom_succ, ih (by omega), QueryMachine.step]
      have hnh : leafQM.halted ⟨alphabet, p.r, 1, stEnd, stEnd.outMask / alphabet ^ u, u,
          List.ofFn fun k : Fin u => gridDigit alphabet stEnd.outMask k.val⟩ = false := by
        simp only [leafQM, decide_eq_false_iff_not]; omega
      have hlt : u < p.r := by omega
      rw [hnh]
      simp only [Bool.false_eq_true, ↓reduceIte, leafQM, one_ne_zero, hlt, halph.ne']
      congr 1
      · rw [pow_succ, Nat.div_div_eq_div_mul]
      · rw [List.ofFn_succ']
        simp [gridDigit, List.concat_eq_append]
  have hstEnd_bd : (encBlockEvalState stEnd).length ≤
      blockEvalSpaceBound (encBlockEvalParams p).length p.b w.length := by
    rw [← hrun₀]; exact hbd₀ T₀ le_rfl
  refine ⟨T₀ + 1 + p.r,
    ⟨alphabet, p.r, 1, stEnd, stEnd.outMask / alphabet ^ p.r, p.r,
      List.ofFn fun u : Fin p.r => gridDigit alphabet stEnd.outMask u.val⟩,
    ?_, ?_, ?_, ?_, stEnd.outMask, hmask_lt, ?_, rfl⟩
  · rw [QueryMachine.runFrom_add, hst1, hph1 p.r le_rfl]
  · intro t ht
    by_cases ht0 : t ≤ T₀
    · rw [hph0 t ht0]; rfl
    · have hu : t - (T₀ + 1) < p.r := by omega
      have heq : t = (T₀ + 1) + (t - (T₀ + 1)) := by omega
      rw [heq, QueryMachine.runFrom_add, hst1, hph1 _ hu.le]
      simp only [leafQM, decide_eq_false_iff_not]; omega
  · simp only [leafQM, decide_eq_true_eq]; omega
  · intro t ht
    by_cases ht0 : t ≤ T₀
    · rw [hph0 t ht0]
      exact leafState_enc_le (by omega) (hbd₀ t ht0) (by simp) (Nat.zero_le _) (by simp)
    · have hu : t - (T₀ + 1) ≤ p.r := by omega
      rw [show t = (T₀ + 1) + (t - (T₀ + 1)) by omega, QueryMachine.runFrom_add, hst1, hph1 _ hu]
      have hrem : (encNat (stEnd.outMask / alphabet ^ (t - (T₀ + 1)))).length ≤ p.b := by
        rw [length_encNat_eq_size]
        exact Nat.size_le.mpr ((Nat.div_le_self _ _).trans_lt hmask_lt)
      have hch : (encList encNat (List.ofFn fun k : Fin (t - (T₀ + 1)) =>
          gridDigit alphabet stEnd.outMask k.val)).length ≤
          p.r * (2 * (encNat alphabet).length + 1) := by
        have hl := length_encList_le encNat
          (List.ofFn fun k : Fin (t - (T₀ + 1)) => gridDigit alphabet stEnd.outMask k.val)
          (b := (encNat alphabet).length) fun z hz => by
            obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hz
            exact length_encNat_mono (Nat.mod_lt _ halph).le
        rw [List.length_ofFn] at hl
        exact hl.trans (Nat.mul_le_mul_right _ hu)
      exact leafState_enc_le (by omega) hstEnd_bd hrem hu hch
  · intro t
    rw [hmask_tb t, hi0]
    have hi_ign : ∀ len,
        evalBlockPrefix n c.code.1 (List.ofFn x) p.b p.j 0
          (fun u => p.k.testBit u) (fun u => p.k.testBit (p.r * p.m + u)) len =
        evalBlockPrefix n c.code.1 (List.ofFn x) p.b p.j 0
          (fun _ => false) (fun _ => false) len := by
      intro len
      induction len with
      | zero => rfl
      | succ len ih =>
        rw [evalBlockPrefix_succ, evalBlockPrefix_succ, ih]
        by_cases hv : p.j * p.b + len < c.code.1.length <;> simp [evalBlockGate, hv]
    simp only [evalBlockStep, evalBlockStepList, hi_ign p.b]

/-! ### 3. Single-coordinate interpolation (`interpQM`) and gate-vector (`gateVecQM`) -/

private structure InterpCtx where
  n : ℕ
  g : ℕ
  circLen : ℕ
  b : ℕ
  m : ℕ
  r : ℕ
  j : ℕ
  i : ℕ
  chunk : ℕ

private enc_structure encInterpCtx : InterpCtx where
  n : encNat, g : encNat, circLen : encNat, b : encNat, m : encNat,
  r : encNat, j : encNat, i : encNat, chunk : encNat

private abbrev ChunkCalleeState := (ℕ × ℕ) × BlockEvalState

private abbrev encChunkCallee : ChunkCalleeState ↪ List Bool :=
  encProd (encProd encNat encNat) encBlockEvalState

private def chunkCalleeQM : QueryMachine ChunkCalleeState where
  init := ((0, 0), blockEvalQM.init)
  query q := blockEvalQM.query q.2
  next p := (p.1.1, blockEvalQM.next (p.1.2, p.2))
  emit _ := []
  halted q := blockEvalQM.halted q.2
  finish _ := []

private def chunkCalleeAnswer (q : ChunkCalleeState) : ℕ :=
  gridDigit q.1.1 q.2.outMask q.1.2

private def chunkStart (q : QueryGate.State InterpCtx) : ChunkCalleeState :=
  let c := q.params.context
  ((q.params.grid.alphabet, c.chunk),
    blockEvalInit ⟨c.n, c.g, c.circLen, c.b, c.m, c.r, c.j, c.i, q.counter⟩)

private def interpTemplate : QueryGate.Params InterpCtx :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0⟩, [], 0⟩

private abbrev InterpState :=
  QueryGate.State InterpCtx ⊕ (QueryGate.State InterpCtx × ChunkCalleeState)

private abbrev encInterpState : InterpState ↪ List Bool :=
  QueryGate.encMachineState encInterpCtx encChunkCallee

private def interpQM : QueryMachine InterpState :=
  QueryGate.machine interpTemplate chunkCalleeQM chunkStart chunkCalleeAnswer

private def interpInitial (q : QueryGate.Params InterpCtx) : InterpState :=
  .inl (QueryGate.initial q)

private def interpAnswer : InterpState → ℕ :=
  Sum.elim (fun s => s.acc) (fun _ => 0)

private theorem chunkCalleeQM_runFrom (w : List Bool) (ac : ℕ × ℕ) (st : BlockEvalState) (t : ℕ) :
    chunkCalleeQM.runFrom w (ac, st) t = (ac, blockEvalQM.runFrom w st t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [QueryMachine.runFrom_succ, ih, QueryMachine.step, QueryMachine.runFrom_succ,
      QueryMachine.step]
    change (if blockEvalQM.halted _ then _ else _) = _
    split_ifs <;> rfl

attribute [local fun_prop] gridDigit_inSpace

private theorem chunkCalleeQM_query_inSpace :
    ComputableInSpaceWithOutput chunkCalleeQM.query encChunkCallee encNat
      fun s => (encChunkCallee s).length := by
  space [chunkCalleeQM]

private theorem chunkCalleeQM_next_inSpace :
    ComputableInSpaceWithOutput chunkCalleeQM.next
      (QueryMachine.encStateRead encChunkCallee) encChunkCallee
      fun p => (QueryMachine.encStateRead encChunkCallee p).length := by
  space [chunkCalleeQM]

private theorem chunkCalleeQM_halted_inSpace :
    ComputableInSpaceWithOutput chunkCalleeQM.halted encChunkCallee encBool
      fun s => (encChunkCallee s).length := by
  space [chunkCalleeQM]

attribute [local fun_prop]
  QueryGate.encState_params_budget QueryGate.encState_counter_budget
  QueryGate.encState_mk_budget QueryGate.encParams_context_budget
  QueryGate.encParams_grid_budget QueryGate.encParams_mk_budget
  QueryGate.encGridParams_alphabet_budget QueryGate.encGridParams_mk_budget
  NormalizePoint.encArgs_mk_budget

private theorem chunkCalleeAnswer_inSpace :
    ComputableInSpaceWithOutput chunkCalleeAnswer encChunkCallee encNat
      fun s => (encChunkCallee s).length := by
  exact (budget_comp_linear gridDigit_inSpace (f := fun s : (ℕ × ℕ) × BlockEvalState =>
    ((s.1.1, s.2.outMask), s.1.2)) (by space)).of_enc_eq fun _ => rfl

private theorem chunkStart_inSpace :
    ComputableInSpaceWithOutput chunkStart (QueryGate.encState encInterpCtx) encChunkCallee
      fun s => (QueryGate.encState encInterpCtx s).length := by
  have hinit : ComputableInSpaceWithOutput
      (fun s : QueryGate.State InterpCtx =>
        blockEvalInit ⟨s.params.context.n, s.params.context.g, s.params.context.circLen,
          s.params.context.b, s.params.context.m, s.params.context.r, s.params.context.j,
          s.params.context.i, s.counter⟩)
      (QueryGate.encState encInterpCtx) encBlockEvalState
      fun s => (QueryGate.encState encInterpCtx s).length :=
    budget_comp_linear blockEvalInit_inSpace (by space)
  space [chunkStart]

private theorem interpQM_query_inSpace :
    ComputableInSpaceWithOutput interpQM.query encInterpState encNat fun s =>
      (encInterpState s).length :=
  QueryGate.machine_query_inSpace encInterpCtx encChunkCallee interpTemplate chunkCalleeQM
    chunkStart chunkCalleeAnswer chunkCalleeQM_query_inSpace chunkStart_inSpace

private theorem interpQM_next_inSpace :
    ComputableInSpaceWithOutput interpQM.next
      (QueryMachine.encStateRead encInterpState) encInterpState
      fun p => (QueryMachine.encStateRead encInterpState p).length :=
  QueryGate.machine_next_inSpace encInterpCtx encChunkCallee interpTemplate chunkCalleeQM
    chunkStart chunkCalleeAnswer chunkCalleeQM_next_inSpace chunkCalleeQM_halted_inSpace
    chunkStart_inSpace chunkCalleeAnswer_inSpace

private theorem interpQM_halted_inSpace :
    ComputableInSpaceWithOutput interpQM.halted encInterpState encBool fun s =>
      (encInterpState s).length :=
  QueryGate.machine_halted_inSpace encInterpCtx encChunkCallee interpTemplate chunkCalleeQM
    chunkStart chunkCalleeAnswer

private theorem interpInitial_inSpace :
    ComputableInSpaceWithOutput interpInitial (QueryGate.encParams encInterpCtx) encInterpState
      fun q => (QueryGate.encParams encInterpCtx q).length := by
  space [interpInitial, QueryGate.initial]

private theorem interpAnswer_inSpace :
    ComputableInSpaceWithOutput interpAnswer encInterpState encNat fun s =>
      (encInterpState s).length :=
  sumElim (QueryGate.encState_acc_budget encInterpCtx (budget_id (.refl _)))
    (budget_const (encB := encNat) 0)

/-- One packed coordinate interpolation runs in bounded space and computes `gateExtension`. -/
private theorem interpQM_runs_bounded {n p r m b j i : ℕ} [Fact p.Prime]
    (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hb : b ≤ r * m)
    (h : Fin (2 ^ m) ↪ ZMod p) (hh : ∀ a, h a = (a.val : ZMod p))
    (xv : Fin 2 → Fin r → ZMod p) (chunk : Fin r) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    let circLen := (Unbounded.encExtCircuit 1 ⟨n, c⟩).length
    let ctx : InterpCtx := ⟨n, c.size, circLen, b, m, r, j, i, chunk.val⟩
    let params : QueryGate.Params InterpCtx := QueryGate.gateParams (s := 2 ^ m) ctx xv
    let maxP : BlockEvalParams := ⟨n, c.size, circLen, b, m, r, j, i, (2 ^ m) ^ (2 * r)⟩
    let D := 2 * (2 * (encNat (2 ^ m)).length + 1 + (encNat chunk.val).length) + 1 +
      blockEvalSpaceBound (encBlockEvalParams maxP).length b w.length
    ∃ T z,
      (∀ t < T, interpQM.halted (interpQM.runFrom w (interpInitial params) t) = false) ∧
      interpQM.halted (interpQM.runFrom w (interpInitial params) T) = true ∧
      interpAnswer (interpQM.runFrom w (interpInitial params) T) = z ∧
      (z : ZMod p) = Packed.gateExtension h (Packed.packBits hb) (Packed.unpackBits hb)
        (circuitGate n c.code.1 (List.ofFn x) b j i) xv chunk ∧
      ∀ t ≤ T, (encInterpState (interpQM.runFrom w (interpInitial params) t)).length ≤
        16 * ((QueryGate.encParams encInterpCtx params).length + 1) + D + 2 := by
  intro w circLen ctx params maxP D
  let f := circuitGate n c.code.1 (List.ofFn x) b j i
  let tbl := QueryGate.gateTable (Nat.two_pow_pos m) (Packed.packBits hb) (Packed.unpackBits hb) f
    chunk
  have hsup : ∀ k < params.limit, ∃ U,
      (∀ t < U, chunkCalleeQM.halted
        (chunkCalleeQM.runFrom w (chunkStart (QueryGate.sumState params tbl k)) t) = false) ∧
      chunkCalleeQM.halted
        (chunkCalleeQM.runFrom w (chunkStart (QueryGate.sumState params tbl k)) U) = true ∧
      chunkCalleeAnswer
        (chunkCalleeQM.runFrom w (chunkStart (QueryGate.sumState params tbl k)) U) = tbl k ∧
      ∀ t ≤ U, (encChunkCallee
        (chunkCalleeQM.runFrom w (chunkStart (QueryGate.sumState params tbl k)) t)).length ≤ D := by
    intro k hk
    have hcnt : (QueryGate.sumState params tbl k).counter = k := QueryGate.sumState_counter ..
    let bp : BlockEvalParams := ⟨n, c.size, circLen, b, m, r, j, i, k⟩
    have hstart_eq : chunkStart (QueryGate.sumState params tbl k) =
        ((2 ^ m, chunk.val), blockEvalInit bp) := by
      rw [chunkStart, hcnt]
      rfl
    obtain ⟨U, stEnd, hrun, hpre, hbd, hhalt, -, hmask_lt, hmask_tb⟩ :=
      blockEvalQM_runs c x bp rfl rfl rfl
    refine ⟨U, fun t ht => ?_, ?_, ?_, fun t ht => ?_⟩
    · rw [hstart_eq, chunkCalleeQM_runFrom]; exact hpre t ht
    · rw [hstart_eq, chunkCalleeQM_runFrom, hrun]; exact hhalt
    · rw [hstart_eq, chunkCalleeQM_runFrom, hrun]
      change gridDigit (2 ^ m) stEnd.outMask chunk.val = tbl k
      have hgate_eq : f (fun c' => unpackBits hb (blocksEquiv (fun a : Fin (2 * r) =>
          (⟨gridDigit (2 ^ m) k a, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ : Fin (2 ^ m))) c')) =
          evalBlockStep n c.code.1 (List.ofFn x) b j i
            (fun u => k.testBit u) (fun u => k.testBit (r * m + u)) := by
        dsimp only [f, circuitGate]
        refine evalBlockStep_congr_fns n c.code.1 (List.ofFn x) b j i _ _ _ _ ?_ ?_
        · intro u hu
          have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
            have := hu.trans_le hb; simp [h0] at this
          simp only [hu, ↓reduceDIte,
            AssignmentLabels.unpackBits_gridDigit hb hm_pos k 0 ⟨u, hu⟩,
            Fin.val_zero, Nat.zero_mul, Nat.zero_add]
        · intro u hu
          have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
            have := hu.trans_le hb; simp [h0] at this
          simp only [hu, ↓reduceDIte,
            AssignmentLabels.unpackBits_gridDigit hb hm_pos k 1 ⟨u, hu⟩,
            Fin.val_one, Nat.one_mul]
      rw [gridDigit_eq_packBits hb hmask_lt hmask_tb chunk]
      dsimp only [tbl, QueryGate.gateTable]
      rw [hgate_eq]
    · rw [hstart_eq, chunkCalleeQM_runFrom]
      have hbp_le : (encBlockEvalParams bp).length ≤ (encBlockEvalParams maxP).length := by
        have hk_le : k ≤ (2 ^ m) ^ (2 * r) := hk.le
        have hkn := length_encNat_mono hk_le
        enc_len [encBlockEvalParams_apply, bp, maxP]
      have hlocal := hbd t ht
      have hmono : blockEvalSpaceBound (encBlockEvalParams bp).length b w.length ≤
          blockEvalSpaceBound (encBlockEvalParams maxP).length b w.length := by
        dsimp only [blockEvalSpaceBound]; omega
      dsimp only [D, encChunkCallee, w, bp] at hlocal hmono ⊢
      enc_len
  have hrun_eq_gen : ∀ t, interpQM.runFrom w (interpInitial params) t =
      (QueryGate.machine params chunkCalleeQM chunkStart chunkCalleeAnswer).runFrom w
        (.inl (QueryGate.initial params)) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_succ, ih]
      rfl
  obtain ⟨U, hU, hUbd⟩ := QueryGate.exists_runFrom_sumState_encoding_le encInterpCtx encChunkCallee
    params chunkCalleeQM chunkStart chunkCalleeAnswer w tbl D (Fact.out : p.Prime).pos
    hsup params.limit le_rfl
  have hU_interp : interpQM.runFrom w (interpInitial params) U =
      .inl ⟨params, (2 ^ m) ^ (2 * r),
        interpolateGrid p (2 ^ m) (2 * r) tbl
          (List.ofFn fun a : Fin (2 * r) => (blocksEquiv.symm xv a).val)⟩ := by
    rw [hrun_eq_gen U, hU]
    exact congrArg Sum.inl (QueryGate.State.ext rfl (QueryGate.sumState_counter ..) rfl)
  have hhaltU : interpQM.halted (interpQM.runFrom w (interpInitial params) U) = true := by
    rw [hU_interp]
    exact decide_eq_true le_rfl
  obtain ⟨T, hTle, hThalt, hTpre, hTstate⟩ :=
    QueryMachine.exists_first_halt_le interpQM w (interpInitial params) U hhaltU
  refine ⟨T, interpolateGrid p (2 ^ m) (2 * r) tbl
    (List.ofFn fun a : Fin (2 * r) => (blocksEquiv.symm xv a).val),
    hTpre, hThalt, ?_, ?_, fun t ht => ?_⟩
  · rw [hTstate, hU_interp]; rfl
  · rw [← Packed.counterGateExtension_eq (Nat.two_pow_pos m) h hh (Packed.packBits hb)
      (Packed.unpackBits hb) f xv chunk]
    rfl
  · rw [hrun_eq_gen t]
    exact hUbd t (ht.trans hTle)

/-! ### 4. Complete gate-vector loop (`gateVecQM`) -/

private abbrev GateVecParams := QueryGate.Params InterpCtx × ℕ
private abbrev GateVecCaller := GateVecParams × ℕ × List ℕ
private abbrev GateVecState := GateVecCaller ⊕ (GateVecCaller × InterpState)

private abbrev encGateVecParams : GateVecParams ↪ List Bool :=
  encProd (QueryGate.encParams encInterpCtx) encNat

private abbrev encGateVecCaller : GateVecCaller ↪ List Bool :=
  encProd encGateVecParams (encProd encNat (encList encNat))

private abbrev encGateVecState : GateVecState ↪ List Bool :=
  encSum encGateVecCaller (encProd encGateVecCaller encInterpState)

private def setInterpChunk (q : QueryGate.Params InterpCtx) (chunk : ℕ) :
    QueryGate.Params InterpCtx :=
  { q with context := { q.context with chunk := chunk } }

private def gateVecStart (s : GateVecCaller) : InterpState :=
  interpInitial (setInterpChunk s.1.1 s.2.1)

private def gateVecResume (s : GateVecCaller) (ret : InterpState) : GateVecCaller :=
  (s.1, s.2.1 + 1, s.2.2 ++ [interpAnswer ret % s.1.1.grid.modulus])

private def gateVecRequest (s : GateVecCaller) : Option InterpState :=
  if s.2.1 < s.1.2 then some (gateVecStart s) else none

private def gateVecCaller : QueryMachine GateVecCaller where
  init := ((interpTemplate, 0), 0, [])
  query _ := 0
  next := Prod.fst
  emit _ := []
  halted s := decide (s.1.2 ≤ s.2.1)
  finish _ := []

private def gateVecQM : QueryMachine GateVecState :=
  gateVecCaller.withCalls interpQM gateVecRequest gateVecResume

private def gateVecInitial (params : GateVecParams) : GateVecState := .inl (params, 0, [])

private def gateVecAnswer : GateVecState → RawController.Reply :=
  Sum.elim (fun s => ⟨0, s.2.2⟩) (fun _ => ⟨0, []⟩)

attribute [local fun_prop] interpInitial_inSpace interpAnswer_inSpace

private theorem setInterpChunk_inSpace :
    ComputableInSpaceWithOutput (fun a : QueryGate.Params InterpCtx × ℕ => setInterpChunk a.1 a.2)
      (encProd (QueryGate.encParams encInterpCtx) encNat) (QueryGate.encParams encInterpCtx)
      fun a => (encProd (QueryGate.encParams encInterpCtx) encNat a).length := by
  have hq := fst (QueryGate.encParams encInterpCtx) encNat
  have hch := snd (QueryGate.encParams encInterpCtx) encNat
  have hc := QueryGate.encParams_context_budget encInterpCtx hq
  have hc' := encInterpCtx_mk_budget
    (encInterpCtx_n_budget hc) (encInterpCtx_g_budget hc) (encInterpCtx_circLen_budget hc)
    (encInterpCtx_b_budget hc) (encInterpCtx_m_budget hc) (encInterpCtx_r_budget hc)
    (encInterpCtx_j_budget hc) (encInterpCtx_i_budget hc) hch
  exact QueryGate.encParams_mk_budget encInterpCtx hc'
    (QueryGate.encParams_grid_budget encInterpCtx hq)
    (QueryGate.encParams_point_budget encInterpCtx hq)
    (QueryGate.encParams_limit_budget encInterpCtx hq)

attribute [local fun_prop] setInterpChunk_inSpace

private theorem gateVecStart_inSpace :
    ComputableInSpaceWithOutput gateVecStart encGateVecCaller encInterpState
      fun s => (encGateVecCaller s).length := by
  space [gateVecStart]

private theorem gateVecResume_inSpace :
    ComputableInSpaceWithOutput (fun a : GateVecCaller × InterpState => gateVecResume a.1 a.2)
      (encProd encGateVecCaller encInterpState) encGateVecCaller
      fun a => (encProd encGateVecCaller encInterpState a).length := by
  have hmod : ComputableInSpaceWithOutput
      (fun a : GateVecCaller × InterpState => a.1.1.1.grid.modulus)
      (encProd encGateVecCaller encInterpState) encNat
      fun a => (encProd encGateVecCaller encInterpState a).length :=
    QueryGate.encGridParams_modulus_budget
      (QueryGate.encParams_grid_budget encInterpCtx (fst encGateVecCaller encInterpState).fst'.fst')
  space [gateVecResume]

private theorem gateVecRequest_inSpace :
    ComputableInSpaceWithOutput gateVecRequest encGateVecCaller (encOption encInterpState)
      fun s => (encGateVecCaller s).length := by
  have hSome : ComputableInSpaceWithOutput (fun s => some (gateVecStart s)) encGateVecCaller
      (encOption encInterpState) fun s => (encGateVecCaller s).length :=
    budget_comp_linear
      (of_inO (ComputableInDegree.optionSome (enc₁ := encInterpState)).inO_one)
      gateVecStart_inSpace
  have hlt : ComputableInSpaceWithOutput (fun s : GateVecCaller => decide (s.2.1 < s.1.2))
      encGateVecCaller encBool fun s => (encGateVecCaller s).length := by space
  refine (budget_ite hlt hSome (budget_const none)).of_enc_eq fun s => ?_
  by_cases h : s.2.1 < s.1.2 <;> simp [gateVecRequest, h]

private theorem gateVecCaller_halted_inSpace :
    ComputableInSpaceWithOutput gateVecCaller.halted encGateVecCaller encBool
      fun s => (encGateVecCaller s).length := by
  space [gateVecCaller]

private theorem gateVecQM_query_inSpace :
    ComputableInSpaceWithOutput gateVecQM.query encGateVecState encNat
      fun s => (encGateVecState s).length :=
  QueryMachine.withCalls_query_inSpace _ _ _ _ _ _ (budget_const 0) interpQM_query_inSpace
    gateVecRequest_inSpace

private theorem gateVecQM_next_inSpace :
    ComputableInSpaceWithOutput gateVecQM.next
      (QueryMachine.encStateRead encGateVecState) encGateVecState
      fun p => (QueryMachine.encStateRead encGateVecState p).length :=
  QueryMachine.withCalls_next_inSpace _ _ _ _ _ _ (fst _ _) interpQM_next_inSpace
    interpQM_halted_inSpace gateVecRequest_inSpace gateVecResume_inSpace

private theorem gateVecQM_halted_inSpace :
    ComputableInSpaceWithOutput gateVecQM.halted encGateVecState encBool
      fun s => (encGateVecState s).length :=
  QueryMachine.withCalls_halted_inSpace _ _ _ _ _ _ gateVecCaller_halted_inSpace

private theorem gateVecInitial_inSpace :
    ComputableInSpaceWithOutput gateVecInitial encGateVecParams encGateVecState
      fun p => (encGateVecParams p).length := by
  space [gateVecInitial]

private theorem gateVecAnswer_inSpace :
    ComputableInSpaceWithOutput gateVecAnswer encGateVecState RawController.encReply
      fun s => (encGateVecState s).length := by
  space [gateVecAnswer]

private def gateVecCallerSpace (params : GateVecParams) : ℕ :=
  8 * ((encGateVecParams params).length + 1) +
    params.2 * (2 * (encNat params.1.grid.modulus).length + 1)

private theorem gateVecQM_runs_bounded {n p r m b j i : ℕ} [Fact p.Prime]
    (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hb : b ≤ r * m)
    (h : Fin (2 ^ m) ↪ ZMod p) (hh : ∀ a, h a = (a.val : ZMod p))
    (xv : Fin 2 → Fin r → ZMod p) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    let circLen := (Unbounded.encExtCircuit 1 ⟨n, c⟩).length
    let ctx0 : InterpCtx := ⟨n, c.size, circLen, b, m, r, j, i, 0⟩
    let ctxMax : InterpCtx := ⟨n, c.size, circLen, b, m, r, j, i, r⟩
    let params : GateVecParams := (QueryGate.gateParams (s := 2 ^ m) ctx0 xv, r)
    let maxPar := QueryGate.gateParams (s := 2 ^ m) ctxMax xv
    let maxP : BlockEvalParams := ⟨n, c.size, circLen, b, m, r, j, i, (2 ^ m) ^ (2 * r)⟩
    let D := 2 * (2 * (encNat (2 ^ m)).length + 1 + (encNat r).length) + 1 +
      blockEvalSpaceBound (encBlockEvalParams maxP).length b w.length
    let B := 2 * gateVecCallerSpace params +
      16 * ((QueryGate.encParams encInterpCtx maxPar).length + 1) + D + 4
    ∃ T values,
      (∀ t < T, gateVecQM.halted (gateVecQM.runFrom w (gateVecInitial params) t) = false) ∧
      gateVecQM.halted (gateVecQM.runFrom w (gateVecInitial params) T) = true ∧
      gateVecAnswer (gateVecQM.runFrom w (gateVecInitial params) T) = ⟨0, values⟩ ∧
      (∀ ch : Fin r, (values.getD ch.val 0 : ZMod p) =
        Packed.gateExtension h (Packed.packBits hb) (Packed.unpackBits hb)
          (circuitGate n c.code.1 (List.ofFn x) b j i) xv ch) ∧
      ∀ t ≤ T, (encGateVecState (gateVecQM.runFrom w (gateVecInitial params) t)).length ≤ B := by
  classical
  intro w circLen ctx0 ctxMax params maxPar maxP D B
  choose times scalars hpre hhalt hans hscalar hsize using fun ch : Fin r =>
    interpQM_runs_bounded (j := j) (i := i) c x hb h hh xv ch
  let vals : ℕ → ℕ := fun ch => if hch : ch < r then scalars ⟨ch, hch⟩ else 0
  let pref (k : ℕ) : GateVecCaller := (params, k, List.ofFn fun u : Fin k => vals u % p)
  have hpref_le (k : ℕ) (hk : k ≤ r) :
      (encGateVecCaller (pref k)).length ≤ gateVecCallerSpace params := by
    have hck := length_encNat_mono hk
    have hl := length_encList_le encNat (List.ofFn fun u : Fin k => vals u % p)
      (b := (encNat p).length) fun _ ha => by
        obtain ⟨u, rfl⟩ := List.mem_ofFn.mp ha
        exact length_encNat_mono (Nat.mod_lt _ (Fact.out : p.Prime).pos).le
    simp only [List.length_ofFn] at hl
    have hmul := Nat.mul_le_mul_right (2 * (encNat p).length + 1) hk
    dsimp only [pref, gateVecCallerSpace, params, QueryGate.gateParams] at *
    enc_len [encGateVecCaller, encGateVecParams]
  obtain ⟨U, hU, hUbd⟩ := QueryMachine.exists_runFrom_chain_encoding_le (M := gateVecQM) (w := w)
    encGateVecState (B := B) (fun k => .inl (pref k)) r
    (by
      have h0 := hpref_le 0 (Nat.zero_le _)
      change (encGateVecCaller (pref 0)).length + 1 ≤ B
      dsimp only [B]; omega)
    (fun k hk => by
      let ch : Fin r := ⟨k, hk⟩
      have hst : gateVecStart (pref k) =
          interpInitial (QueryGate.gateParams (s := 2 ^ m)
            ⟨n, c.size, circLen, b, m, r, j, i, k⟩ xv) := rfl
      have hres : gateVecResume (pref k)
          (interpQM.runFrom w (gateVecStart (pref k)) (times ch)) = pref (k + 1) := by
        rw [hst, gateVecResume, hans ch]
        simp only [pref, params, QueryGate.gateParams]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        simp only [List.ofFn_succ_last, Fin.val_castSucc, Fin.val_last, vals, hk, ↓reduceDIte, ch]
      refine ⟨times ch + 2, ?_, fun t ht => ?_⟩
      · rw [← hres]
        exact QueryMachine.withCalls_runFrom_call gateVecCaller interpQM gateVecRequest
          gateVecResume w (pref k) (gateVecStart (pref k)) (times ch)
          (decide_eq_false (by dsimp only [pref, params]; omega))
          (by simp [gateVecRequest, pref, params, hk])
          (hpre ch) (hhalt ch)
      · have hcall := QueryMachine.withCalls_runFrom_call_encoding_le gateVecCaller interpQM
          gateVecRequest gateVecResume w encGateVecCaller encInterpState
          (s := pref k) (start := gateVecStart (pref k)) (T := times ch)
          (C := gateVecCallerSpace params)
          (D := 16 * ((QueryGate.encParams encInterpCtx maxPar).length + 1) + D + 2)
          (decide_eq_false (by dsimp only [pref, params]; omega))
          (by simp [gateVecRequest, pref, params, hk])
          (hpre ch) (hhalt ch) (hpref_le k hk.le) (hres ▸ hpref_le (k + 1) hk)
          (fun t' ht' => by
            have hloc := hsize ch t' ht'
            have hpar_le : (QueryGate.encParams encInterpCtx
                (QueryGate.gateParams (s := 2 ^ m)
                  ⟨n, c.size, circLen, b, m, r, j, i, k⟩ xv)).length ≤
                (QueryGate.encParams encInterpCtx maxPar).length := by
              have hkn := length_encNat_mono hk.le
              enc_len [QueryGate.encParams_apply, QueryGate.encGridParams_apply,
                QueryGate.gateParams, encInterpCtx_apply, maxPar, ctxMax]
            have hkn := length_encNat_mono hk.le
            rw [hst]
            dsimp only [D, w, circLen, maxP, ch] at hloc hpar_le ⊢
            omega) t ht
        exact hcall.trans (by dsimp only [B]; omega))
  have hhaltU : gateVecQM.halted (gateVecQM.runFrom w (gateVecInitial params) U) = true := by
    change gateVecQM.halted (gateVecQM.runFrom w (.inl (pref 0)) U) = true
    rw [hU]
    exact decide_eq_true le_rfl
  obtain ⟨T, hTle, hThalt, hTpre, hTstate⟩ :=
    QueryMachine.exists_first_halt_le gateVecQM w (gateVecInitial params) U hhaltU
  refine ⟨T, List.ofFn fun u : Fin r => vals u % p, hTpre, hThalt, ?_, fun ch => ?_, fun t ht => ?_⟩
  · rw [hTstate]; change gateVecAnswer (gateVecQM.runFrom w (.inl (pref 0)) U) = _; rw [hU]; rfl
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left ch.isLt,
      Option.getD_some, ZMod.natCast_mod]
    simpa only [vals, ch.isLt, ↓reduceDIte] using hscalar ch
  · exact hUbd t (ht.trans hTle)

/-! ### 5. Unified supplier and packed Cook–Mertz evaluator (`rawEvalQM`) -/

private structure EvalContext where
  n : ℕ
  g : ℕ
  circLen : ℕ
  jOut : ℕ
  outBitIdx : ℕ
  b : ℕ
  m : ℕ
  alphabet : ℕ
  limit : ℕ

private enc_structure encEvalContext : EvalContext where
  n : encNat, g : encNat, circLen : encNat, jOut : encNat, outBitIdx : encNat,
  b : encNat, m : encNat, alphabet : encNat, limit : encNat

private abbrev SupplierState := RawController.Reply ⊕ (LeafState ⊕ GateVecState)

private abbrev encSupplierState : SupplierState ↪ List Bool :=
  encSum RawController.encReply (encSum encLeafState encGateVecState)

private def supplierStart (args : RawController.Query.RequestArgs EvalContext) : SupplierState :=
  let ctx := args.reader
  let p := args.params.modulus
  let d := args.params.fanIn
  let r := args.params.width
  if args.need.tag = 0 then
    if args.need.path.length < ctx.jOut then .inl ⟨2, []⟩
    else if args.need.path.length = ctx.jOut then
      let ji := nodeCoords ctx.jOut args.need.path
      .inr (.inl (leafInit ⟨ctx.n, ctx.g, ctx.circLen, ctx.b, ctx.m, r, ji.1, 0, 0⟩
        ctx.alphabet r))
    else .inl ⟨0, []⟩
  else if args.need.tag = 1 then
    if args.need.path.length < ctx.jOut then
      let ji := nodeCoords ctx.jOut args.need.path
      let q : QueryGate.Params InterpCtx :=
        ⟨⟨ctx.n, ctx.g, ctx.circLen, ctx.b, ctx.m, r, ji.1, ji.2, 0⟩,
          ⟨p, ctx.alphabet, d * r⟩, NormalizePoint.normalize p args.need.point, ctx.limit⟩
      .inr (.inr (gateVecInitial (q, r)))
    else .inl ⟨0, []⟩
  else .inl ⟨0, []⟩

private def supplierQM : QueryMachine SupplierState where
  init := .inl ⟨0, []⟩
  query := Sum.elim (fun _ => 0) (Sum.elim leafQM.query gateVecQM.query)
  next p := p.1.elim
    (fun rep => .inl rep)
    (fun s => s.elim
      (fun ls => .inr (.inl (leafQM.next (ls, p.2))))
      (fun gs => .inr (.inr (gateVecQM.next (gs, p.2)))))
  emit _ := []
  halted := Sum.elim (fun _ => true) (Sum.elim leafQM.halted gateVecQM.halted)
  finish _ := []

private def supplierAnswer : SupplierState → RawController.Reply :=
  Sum.elim id (Sum.elim leafAnswer gateVecAnswer)

private theorem supplierQM_runFrom_leaf (w : List Bool) (ls : LeafState) (t : ℕ) :
    supplierQM.runFrom w (.inr (.inl ls)) t = .inr (.inl (leafQM.runFrom w ls t)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [QueryMachine.runFrom_succ, ih, QueryMachine.step, QueryMachine.runFrom_succ,
      QueryMachine.step]
    change (if leafQM.halted _ then _ else _) = _
    split_ifs <;> rfl

private theorem supplierQM_runFrom_gate (w : List Bool) (gs : GateVecState) (t : ℕ) :
    supplierQM.runFrom w (.inr (.inr gs)) t = .inr (.inr (gateVecQM.runFrom w gs t)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [QueryMachine.runFrom_succ, ih, QueryMachine.step, QueryMachine.runFrom_succ,
      QueryMachine.step]
    change (if gateVecQM.halted _ then _ else _) = _
    split_ifs <;> rfl

attribute [local fun_prop] nodeCoords_inSpace leafInit_inSpace gateVecInitial_inSpace
  NormalizePoint.normalize_inSpace leafQM_next_inSpace gateVecQM_next_inSpace

private theorem supplierStart_inSpace :
    ComputableInSpaceWithOutput supplierStart (RawController.Query.encRequestArgs encEvalContext)
      encSupplierState fun a => (RawController.Query.encRequestArgs encEvalContext a).length := by
  let encA := RawController.Query.encRequestArgs encEvalContext
  have hnorm : ComputableInSpaceWithOutput
      (fun a : RawController.Query.RequestArgs EvalContext =>
        NormalizePoint.normalize a.params.modulus a.need.point)
      encA (encList encNat) fun a => (encA a).length :=
    budget_comp_linear NormalizePoint.normalize_inSpace
      (NormalizePoint.encArgs_mk_budget (by space) (by space))
  have hq : ComputableInSpaceWithOutput
      (fun a : RawController.Query.RequestArgs EvalContext =>
        let ctx := a.reader; let p := a.params.modulus; let d := a.params.fanIn
        let r := a.params.width
        let ji := nodeCoords ctx.jOut a.need.path
        (QueryGate.Params.mk ⟨ctx.n, ctx.g, ctx.circLen, ctx.b, ctx.m, r, ji.1, ji.2, 0⟩
          ⟨p, ctx.alphabet, d * r⟩ (NormalizePoint.normalize p a.need.point) ctx.limit, r))
      encA encGateVecParams fun a => (encA a).length :=
    budget_prod
      (QueryGate.encParams_mk_budget encInterpCtx (by space)
        (QueryGate.encGridParams_mk_budget (by space) (by space) (by space))
        hnorm (by space))
      (by space)
  space [supplierStart]

private theorem supplierQM_query_inSpace :
    ComputableInSpaceWithOutput supplierQM.query encSupplierState encNat
      fun s => (encSupplierState s).length :=
  sumElim (budget_const 0) (sumElim leafQM_query_inSpace gateVecQM_query_inSpace)

private theorem supplierQM_next_inSpace :
    ComputableInSpaceWithOutput supplierQM.next
      (QueryMachine.encStateRead encSupplierState) encSupplierState
      fun p => (QueryMachine.encStateRead encSupplierState p).length := by
  space [supplierQM]

private theorem supplierQM_halted_inSpace :
    ComputableInSpaceWithOutput supplierQM.halted encSupplierState encBool
      fun s => (encSupplierState s).length :=
  sumElim (budget_const true) (sumElim leafQM_halted_inSpace gateVecQM_halted_inSpace)

private theorem supplierAnswer_inSpace :
    ComputableInSpaceWithOutput supplierAnswer encSupplierState RawController.encReply
      fun s => (encSupplierState s).length :=
  sumElim (of_inO ComputableInDegree.id'.inO_one)
    (sumElim leafAnswer_inSpace gateVecAnswer_inSpace)

private def rawTemplate : RawController.Query.Context EvalContext :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨[], [], none⟩⟩

private abbrev RawEvalState :=
  RawController.Query.Context EvalContext ⊕
    (RawController.Query.Context EvalContext × SupplierState)

private abbrev encRawEvalState : RawEvalState ↪ List Bool :=
  RawController.Query.encMachineState encEvalContext encSupplierState

private def rawEvalQM : QueryMachine RawEvalState :=
  RawController.Query.machine rawTemplate supplierQM supplierStart supplierAnswer

/-! ### 6. Top-level evaluator `QueryMachine` (direct input read vs. packed TreeEval) -/

private abbrev DirectState := ℕ × Bool × Bool
private abbrev encDirectState : DirectState ↪ List Bool := encProd encNat (encProd encBool encBool)

private abbrev TopState := DirectState ⊕ RawEvalState
private abbrev encTopState : TopState ↪ List Bool := encSum encDirectState encRawEvalState

private def topQM : QueryMachine TopState where
  init := .inl (0, true, false)
  query := Sum.elim (fun s => s.1) rawEvalQM.query
  next p := p.1.elim
    (fun s => .inl (s.1, true, p.2.getD false))
    (fun s => .inr (rawEvalQM.next (s, p.2)))
  emit _ := []
  halted := Sum.elim (fun s => s.2.1) rawEvalQM.halted
  finish := Sum.elim (fun s => [s.2.2])
    (Sum.elim
      (fun q => [RawController.Output.bit
        ⟨⟨q.reader.b, q.reader.m, q.params.modulus, q.params.width, 0⟩, q.state.bank⟩
        q.reader.outBitIdx])
      (fun _ => [false]))

private theorem topQM_query_inSpace :
    ComputableInSpaceWithOutput topQM.query encTopState encNat fun s => (encTopState s).length :=
  sumElim (fst encNat (encProd encBool encBool))
    (RawController.Query.machine_query_inSpace encEvalContext encSupplierState rawTemplate
      supplierQM supplierStart supplierAnswer supplierQM_query_inSpace supplierStart_inSpace)

private theorem topQM_next_inSpace :
    ComputableInSpaceWithOutput topQM.next (QueryMachine.encStateRead encTopState) encTopState
      fun p => (QueryMachine.encStateRead encTopState p).length := by
  have hraw := RawController.Query.machine_next_inSpace encEvalContext encSupplierState rawTemplate
    supplierQM supplierStart supplierAnswer supplierQM_next_inSpace supplierQM_halted_inSpace
    supplierStart_inSpace supplierAnswer_inSpace
  have hleft_step : ComputableInSpaceWithOutput
      (fun p : DirectState × Option Bool => (p.1.1, true, p.2.getD false))
      (QueryMachine.encStateRead encDirectState) encDirectState
      fun p => (QueryMachine.encStateRead encDirectState p).length := by space
  have hleft := budget_comp_linear
    (of_inO (ComputableInOWithOutput.inl encDirectState encRawEvalState)) hleft_step
  have hright := budget_comp_linear
    (of_inO (ComputableInOWithOutput.inr encDirectState encRawEvalState)) hraw
  exact sumElimFst hleft hright

private theorem topQM_halted_inSpace :
    ComputableInSpaceWithOutput topQM.halted encTopState encBool fun s => (encTopState s).length :=
  sumElim (fst' (snd encNat (encProd encBool encBool)))
    (RawController.Query.machine_halted_inSpace encEvalContext encSupplierState rawTemplate
      supplierQM supplierStart supplierAnswer)

private theorem topQM_finish_inSpace :
    ComputableInSpaceWithOutput topQM.finish encTopState encBits fun s => (encTopState s).length :=
      by
  have hdir : ComputableInSpaceWithOutput (fun s : DirectState => [s.2.2]) encDirectState encBits
      fun s => (encDirectState s).length :=
    (snd' (snd encNat (encProd encBool encBool))).of_enc_eq fun _ => rfl
  have hbit : ComputableInSpaceWithOutput
      (fun q : RawController.Query.Context EvalContext =>
        RawController.Output.bit
          ⟨⟨q.reader.b, q.reader.m, q.params.modulus, q.params.width, 0⟩, q.state.bank⟩
          q.reader.outBitIdx)
      (RawController.Query.encContext encEvalContext) encBool
      fun q => (RawController.Query.encContext encEvalContext q).length := by
    space [RawController.Output.bit]
  exact sumElim hdir (sumElim (hbit.of_enc_eq fun _ => rfl) (budget_const [false]))

/-! ### 7. Native initializer (`startStateOfHeader`) -/

private def startStateOfHeader (h : HeaderInfo) : TopState :=
  if h.outWire < h.numInputs then
    .inl (2 * h.circLen + 1 + h.outWire, false, false)
  else
    let gOut := h.outWire - h.numInputs
    let b := BalancedParameters.blockWidth h.numGates
    let (m, r, alphabet, p) := Packed.parameters 2 b
    let limit := alphabet ^ (2 * r)
    let jOut := gOut / b
    let outBitIdx := gOut % b
    let ctx : EvalContext :=
      ⟨h.numInputs, h.numGates, h.circLen, jOut, outBitIdx, b, m, alphabet, limit⟩
    let bank := List.replicate (3 * r) p
    .inr (.inl ⟨ctx, ⟨p, 2, r⟩, ⟨bank, [], some (1, 0)⟩⟩)

private theorem startStateOfHeader_inSpace :
    ComputableInSpaceWithOutput startStateOfHeader encHeaderInfo encTopState
      fun h => BalancedParameters.blockWidth h.numGates + (encHeaderInfo h).length + 1 := by
  let B := fun h : HeaderInfo =>
    BalancedParameters.blockWidth h.numGates + (encHeaderInfo h).length + 1
  have hin : (fun h => (encHeaderInfo h).length) ≼ B :=
    .of_le fun h => by dsimp only [B]; omega
  have hself :
    ComputableInSpaceWithOutput (fun h : HeaderInfo => h) encHeaderInfo encHeaderInfo B :=
    (of_inO ComputableInDegree.id'.inO_one).weaken hin
  have hn := encHeaderInfo_numInputs_budget hself
  have hg := encHeaderInfo_numGates_budget hself
  have hout := encHeaderInfo_outWire_budget hself
  have hcl := encHeaderInfo_circLen_budget hself
  have hb :
    ComputableInSpaceWithOutput (fun h : HeaderInfo => BalancedParameters.blockWidth h.numGates)
      encHeaderInfo encNat B :=
    budget_comp_linear BalancedParameters.blockWidth_inSpace hg
  have hpar := budget_comp_linear Packed.parameters_inSpace (budget_prod (budget_const 2) hb)
  have hm := hpar.fst'
  have hr := hpar.snd'.fst'
  have halph := hpar.snd'.snd'.fst'
  have hp := hpar.snd'.snd'.snd'
  have hlimit : ComputableInSpaceWithOutput
      (fun h : HeaderInfo => (2 ^ chunkWidth 2 (BalancedParameters.blockWidth h.numGates)) ^
        (2 * chunkCount 2 (BalancedParameters.blockWidth h.numGates)))
      encHeaderInfo encNat B := by
    refine budget_natPow_variable halph (budget_natMul (budget_const 2) hr)
      (.of_le_linear 32 32 fun h => ?_)
    set b := BalancedParameters.blockWidth h.numGates
    have hbpos : 0 < b := BalancedParameters.blockWidth_pos h.numGates
    have hrm := Packed.chunkCount_mul_lt (d := 2) (by decide) hbpos
    have hrle := Packed.chunkCount_le (d := 2) (by decide) hbpos
    have hmle := Packed.chunkWidth_le 2 b
    have h2size : (2 : ℕ).size = 2 := by decide
    have halph_len : (encNat (2 ^ chunkWidth 2 b)).length = chunkWidth 2 b + 1 := by
      rw [length_encNat_eq_size, Nat.size_pow]
    have h2r_len : (encNat (2 * chunkCount 2 b)).length ≤ 2 * b := by
      have h1 := length_encNat_le_self (2 * chunkCount 2 b)
      omega
    have hprod : (2 * chunkCount 2 b + 1) * (chunkWidth 2 b + 1) =
        2 * (chunkCount 2 b * chunkWidth 2 b) + 2 * chunkCount 2 b + chunkWidth 2 b + 1 := by ring
    dsimp only [B, Packed.parameters]
    rw [halph_len]
    omega
  have hbank : ComputableInSpaceWithOutput
      (fun h : HeaderInfo =>
        List.replicate (3 * chunkCount 2 (BalancedParameters.blockWidth h.numGates))
          (fieldModulus 2 (BalancedParameters.blockWidth h.numGates)))
      encHeaderInfo (encList encNat) B := by
    refine budget_comp ComputableInSpaceWithOutput.replicate
      (budget_prod (budget_natMul (budget_const 3) hr) hp)
      (.of_le_linear 4096 4096 fun h => ?_)
    set b := BalancedParameters.blockWidth h.numGates
    have hbpos : 0 < b := BalancedParameters.blockWidth_pos h.numGates
    have hmle := Packed.chunkWidth_le 2 b
    have h2size : (2 : ℕ).size = 2 := by decide
    have hrm := Packed.chunkCount_mul_lt (d := 2) (by decide) hbpos
    have hp_sz := Packed.fieldModulus_size_le (d := 2) (by decide) hbpos
    have hrle := Packed.chunkCount_le (d := 2) (by decide) hbpos
    have h3r_len : (encNat (3 * chunkCount 2 b)).length ≤ chunkWidth 2 b + 1 := by
      rw [length_encNat_eq_size]
      exact Nat.size_le.mpr (by
        have h2b : 2 * b < 2 ^ chunkWidth 2 b := Nat.lt_size_self (2 * b)
        rw [pow_succ']
        omega)
    dsimp only [B, Packed.parameters]
    simp only [length_encProd, length_encNat_eq_size] at *
    nlinarith
  have hctx : ComputableInSpaceWithOutput
      (fun h : HeaderInfo =>
        let gOut := h.outWire - h.numInputs
        let b := BalancedParameters.blockWidth h.numGates
        let (m, r, alphabet, _) := Packed.parameters 2 b
        EvalContext.mk h.numInputs h.numGates h.circLen (gOut / b) (gOut % b) b m alphabet
          (alphabet ^ (2 * r)))
      encHeaderInfo encEvalContext B :=
    encEvalContext_mk_budget hn hg hcl (by space) (by space) hb hm halph hlimit
  have hrawState := RawController.encState_mk_budget hbank
    (budget_const (encB := encList RawController.encFrame) [])
    (budget_const (encB := encOption (encProd encNat encNat)) (some (1, 0)))
  have hrawCtx := RawController.Query.encContext_mk_budget encEvalContext hctx
    (RawController.encParams_mk_budget hp (budget_const (encB := encNat) 2) hr) hrawState
  have htree := budget_comp_linear
    (of_inO (ComputableInOWithOutput.inr encDirectState encRawEvalState))
    (budget_comp_linear
      (of_inO (ComputableInOWithOutput.inl (RawController.Query.encContext encEvalContext)
        (encProd (RawController.Query.encContext encEvalContext) encSupplierState)))
      hrawCtx)
  have hdir : ComputableInSpaceWithOutput
      (fun h : HeaderInfo =>
        (Sum.inl (2 * h.circLen + 1 + h.outWire, false, false) : TopState))
      encHeaderInfo encTopState B := by space
  refine (budget_ite
    (by space : ComputableInSpaceWithOutput (fun h : HeaderInfo => decide (h.outWire < h.numInputs))
      encHeaderInfo encBool B) hdir htree).of_enc_eq fun h => ?_
  by_cases hlt : h.outWire < h.numInputs <;> simp [startStateOfHeader, hlt, Packed.parameters]

/-! ### 8. Main space-bounded evaluation theorem for `{NOT, AND, OR, XOR}` circuits -/

private theorem topQM_runFrom_raw (w : List Bool) (s : RawEvalState) (t : ℕ) :
    topQM.runFrom w (.inr s) t = .inr (rawEvalQM.runFrom w s t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [QueryMachine.runFrom_succ, ih, QueryMachine.step, QueryMachine.runFrom_succ,
      QueryMachine.step]
    change (if rawEvalQM.halted _ then _ else _) = _
    split_ifs <;> rfl

private theorem gate_supplier_space_le {n g circLen b m r p j i L S : ℕ} [Fact p.Prime]
    (xv : Fin 2 → Fin r → ZMod p)
    (hb_S : b ≤ S) (hlog_S : Nat.log2 L + 1 ≤ S)
    (hn : (encNat n).length ≤ Nat.log2 L + 4) (hg : (encNat g).length ≤ Nat.log2 L + 4)
    (hcl : (encNat circLen).length ≤ Nat.log2 L + 4)
    (hj : (encNat j).length ≤ Nat.log2 L + 4) (hi : (encNat i).length ≤ Nat.log2 L + 4)
    (hm_le : m ≤ b + 2) (hr_le : r ≤ b)
    (hp_sz : p.size ≤ 2 * m + 2) (hr_p_sz : r * (2 * p.size + 1) ≤ 9 * (b + m))
    (halph : (encNat (2 ^ m)).length = m + 1)
    (hlim : (encNat ((2 ^ m) ^ (2 * r))).length ≤ 2 * (b + m) + 1) :
    let ctx0 : InterpCtx := ⟨n, g, circLen, b, m, r, j, i, 0⟩
    let ctxMax : InterpCtx := ⟨n, g, circLen, b, m, r, j, i, r⟩
    let params : GateVecParams := (QueryGate.gateParams (s := 2 ^ m) ctx0 xv, r)
    let maxPar := QueryGate.gateParams (s := 2 ^ m) ctxMax xv
    let maxP : BlockEvalParams := ⟨n, g, circLen, b, m, r, j, i, (2 ^ m) ^ (2 * r)⟩
    let D := 2 * (2 * (encNat (2 ^ m)).length + 1 + (encNat r).length) + 1 +
      blockEvalSpaceBound (encBlockEvalParams maxP).length b L
    2 * gateVecCallerSpace params +
      16 * ((QueryGate.encParams encInterpCtx maxPar).length + 1) + D + 6 ≤ 200000 * S := by
  intro ctx0 ctxMax params maxPar maxP D
  have hS1 : 1 ≤ S := by omega
  have hb_l : (encNat b).length ≤ b := length_encNat_le_self b
  have hm_l : (encNat m).length ≤ m := length_encNat_le_self m
  have hr_l : (encNat r).length ≤ b := (length_encNat_le_self r).trans hr_le
  have h2r_l : (encNat (2 * r)).length ≤ 2 * b := (length_encNat_le_self _).trans (by omega)
  have hp_l : (encNat p).length ≤ 2 * m + 2 := by rw [length_encNat_eq_size]; exact hp_sz
  have hpt_len : (encList encNat (List.ofFn fun a : Fin (2 * r) =>
      (blocksEquiv.symm xv a).val)).length ≤ 18 * (b + m) := by
    have hl := length_encList_le encNat
      (List.ofFn fun a : Fin (2 * r) => (blocksEquiv.symm xv a).val)
      (b := p.size) fun z hz => by
        obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hz
        rw [length_encNat_eq_size]
        exact Nat.size_le_size (ZMod.val_lt _).le
    rw [List.length_ofFn, Nat.mul_assoc] at hl
    exact hl.trans (by omega)
  have hctx_le : ∀ ch ≤ r,
      (encInterpCtx ⟨n, g, circLen, b, m, r, j, i, ch⟩).length ≤ 450 * S := by
    intro ch hch
    have hch_l : (encNat ch).length ≤ b := (length_encNat_mono hch).trans hr_l
    enc_len [encInterpCtx_apply]
  have hqpar_le : ∀ ch ≤ r,
      (QueryGate.encParams encInterpCtx
        (QueryGate.gateParams (s := 2 ^ m) ⟨n, g, circLen, b, m, r, j, i, ch⟩ xv)).length ≤
        1200 * S := by
    intro ch hch
    have hc := hctx_le ch hch
    enc_len [QueryGate.encParams_apply, QueryGate.encGridParams_apply, QueryGate.gateParams]
  have hmaxP_len : (encBlockEvalParams maxP).length ≤ 600 * S := by
    enc_len [encBlockEvalParams_apply, maxP]
  have hgvc_le : gateVecCallerSpace params ≤ 25000 * S := by
    have hq0 := hqpar_le 0 (Nat.zero_le _)
    have hr_p : r * (2 * (encNat p).length + 1) ≤ 9 * (b + m) := by
      rw [length_encNat_eq_size]; exact hr_p_sz
    dsimp only [gateVecCallerSpace, encGateVecParams, params, ctx0]
    rw [length_encProd]
    dsimp only [QueryGate.gateParams] at hq0 ⊢
    omega
  have hqmax := hqpar_le r le_rfl
  dsimp only [D, blockEvalSpaceBound, maxPar, ctxMax] at hqmax ⊢
  omega

/-- Direct input-wire branch of `topQM_runs_bounded`: reads input bit `(c.outputs 0).toNat` in one
query step. -/
private theorem topQM_runs_direct {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hlt_n : (c.outputs 0).toNat < n) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    let S := BalancedParameters.blockWidth c.size + Nat.log2 w.length + 1
    ∃ T,
      topQM.halted (topQM.runFrom w (startStateOfHeader (headerInfoOf ⟨n, c, x⟩)) T) = true ∧
      (∀ t < T, topQM.halted (topQM.runFrom w (startStateOfHeader (headerInfoOf ⟨n, c, x⟩)) t) =
        false) ∧
      encBool (c.eval (Unbounded.extInterpretation (modGate 2)) x 0) =
        topQM.outputFrom w (startStateOfHeader (headerInfoOf ⟨n, c, x⟩)) T ∧
      ∀ t ≤ T,
        (encTopState (topQM.runFrom w (startStateOfHeader (headerInfoOf ⟨n, c, x⟩)) t)).length ≤
          500000 * S := by
  intro w S
  set h := headerInfoOf ⟨n, c, x⟩
  obtain ⟨hcirc_le, -, -, hn_le⟩ := inst_length_bounds c x
  change (Unbounded.encExtCircuit 1 ⟨n, c⟩).length ≤ w.length at hcirc_le
  change n ≤ w.length at hn_le
  have hstart : startStateOfHeader h = .inl (2 * h.circLen + 1 + h.outWire, false, false) := by
    simp only [startStateOfHeader, h, headerInfoOf, hlt_n, ↓reduceIte]
  have hread : topQM.read w (.inl (2 * h.circLen + 1 + h.outWire, false, false)) =
      some (x ⟨h.outWire, hlt_n⟩) := by
    change w[2 * (Unbounded.encExtCircuit 1 ⟨n, c⟩).length + 1 + (c.outputs 0).toNat]? =
      some (x ⟨(c.outputs 0).toNat, hlt_n⟩)
    dsimp only [w]
    rw [encUnboundedXorCircuitValue_apply, encProd_apply]
    dsimp only
    rw [List.getElem?_append_right (by enc_len), length_delimit,
      Nat.add_sub_cancel_left]
    simp [encBits_apply, hlt_n]
  have hstep1 : topQM.runFrom w (startStateOfHeader h) 1 =
      .inl (2 * h.circLen + 1 + h.outWire, true, x ⟨h.outWire, hlt_n⟩) := by
    rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, hstart, QueryMachine.step]
    change topQM.next (.inl (2 * h.circLen + 1 + h.outWire, false, false),
      topQM.read w (.inl (2 * h.circLen + 1 + h.outWire, false, false))) = _
    rw [hread]
    rfl
  refine ⟨1, by rw [hstep1]; rfl, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · obtain rfl : t = 0 := by omega
    rw [QueryMachine.runFrom_zero, hstart]
    rfl
  · rw [QueryMachine.outputFrom_eq_finish_of_emit_nil _ _ (fun _ => rfl), hstep1]
    change [c.eval (Unbounded.extInterpretation (modGate 2)) x 0] = [x ⟨h.outWire, hlt_n⟩]
    congr 1
    rw [Circuit.eval_eq_getD,
      getD_evalCode_of_lt (Unbounded.extInterpretation (modGate 2)) false (List.ofFn x) c.code.1
        (by rw [List.length_ofFn]; exact hlt_n)]
    simp [h, headerInfoOf, List.getD_eq_getElem?_getD, hlt_n]
  · have hsz : (encNat (2 * h.circLen + 1 + h.outWire)).length ≤ Nat.log2 w.length + 4 :=
      length_encNat_le_of_lt_two_pow <| by
        have hlt := Nat.lt_log2_self (n := w.length)
        rw [show Nat.log2 w.length + 4 = (Nat.log2 w.length + 1) + 3 by omega, pow_add]
        dsimp only [h, headerInfoOf]
        omega
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · rw [QueryMachine.runFrom_zero, hstart]
      dsimp only [S]
      enc_len [encTopState, encDirectState]
    · obtain rfl : t = 1 := by omega
      rw [hstep1]
      dsimp only [S]
      enc_len [encTopState, encDirectState]

private theorem balancedParams_enc_bounds {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n)
    {w : List Bool} (hw : w = encUnboundedXorCircuitValue ⟨n, c, x⟩ := by rfl)
    {b : ℕ} (hb : b = BalancedParameters.blockWidth c.size := by rfl)
    {m : ℕ} (hm : m = chunkWidth 2 b := by rfl)
    {r : ℕ} (hr : r = chunkCount 2 b := by rfl) :
    r ≤ b ∧ m ≤ b + 2 ∧ r * m < b + m ∧
    (encNat (2 ^ m)).length = m + 1 ∧
    (encNat ((2 ^ m) ^ (2 * r))).length ≤ 2 * (b + m) + 1 ∧
    (encNat n).length ≤ Nat.log2 w.length + 4 ∧
    (encNat c.size).length ≤ Nat.log2 w.length + 4 ∧
    (encNat (Unbounded.encExtCircuit 1 ⟨n, c⟩).length).length ≤ Nat.log2 w.length + 4 := by
  subst hw hb hm hr
  obtain ⟨hcirc_le, -, hg_le, hn_le⟩ := inst_length_bounds c x
  have hb_pos : 0 < BalancedParameters.blockWidth c.size := BalancedParameters.blockWidth_pos c.size
  have hr_le_b : chunkCount 2 (BalancedParameters.blockWidth c.size) ≤
      BalancedParameters.blockWidth c.size := chunkCount_le (by decide) hb_pos
  have hm_le : chunkWidth 2 (BalancedParameters.blockWidth c.size) ≤
      BalancedParameters.blockWidth c.size + 2 := by
    have h1 := chunkWidth_le 2 (BalancedParameters.blockWidth c.size)
    have h2 : (2 : ℕ).size = 2 := by decide
    omega
  have hrm_lt : chunkCount 2 (BalancedParameters.blockWidth c.size) *
      chunkWidth 2 (BalancedParameters.blockWidth c.size) <
      BalancedParameters.blockWidth c.size + chunkWidth 2 (BalancedParameters.blockWidth c.size) :=
    chunkCount_mul_lt (by decide) hb_pos
  refine ⟨hr_le_b, hm_le, hrm_lt, ?_, ?_,
    (length_encNat_le_log2 hn_le).trans (by omega),
    (length_encNat_le_log2 hg_le).trans (by omega),
    (length_encNat_le_log2 hcirc_le).trans (by omega)⟩
  · rw [length_encNat_eq_size, Nat.size_pow]
  · rw [← pow_mul, length_encNat_eq_size, Nat.size_pow]
    nlinarith

/-- Tag-0 (`.call`) supplier correctness & space bound for `supplierQM` on `circuitSubtree`. -/
private theorem supplierQM_call_correct {n jOut outBitIdx : ℕ}
    (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hjOut_le_L : jOut ≤ (encUnboundedXorCircuitValue ⟨n, c, x⟩).length) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    let b := BalancedParameters.blockWidth c.size
    let m := chunkWidth 2 b
    let r := chunkCount 2 b
    let p := fieldModulus 2 b
    let : Fact p.Prime := ⟨fieldModulus_prime 2 b⟩
    let ctx : EvalContext :=
      ⟨n, c.size, (Unbounded.encExtCircuit 1 ⟨n, c⟩).length, jOut, outBitIdx,
        b, m, 2 ^ m, (2 ^ m) ^ (2 * r)⟩
    let Ttree := circuitSubtree n c.code.1 (List.ofFn x) b jOut jOut le_rfl
    let hb_pos : 0 < b := BalancedParameters.blockWidth_pos c.size
    let hb_rm : b ≤ r * m := le_chunkCount_mul (by decide) hb_pos
    let encFn : (Fin b → Bool) → Fin r → ZMod p :=
      fun bits u => ((Packed.packBits hb_rm bits u).val : ZMod p)
    let extFn := Packed.gateExtension (d := 2) (alphabetEmbedding (by decide) hb_pos)
      (Packed.packBits hb_rm) (Packed.unpackBits hb_rm)
    let S := b + Nat.log2 w.length + 1
    ∀ (regs : Cslib.TreeEval.Ary.State (ZMod p) 2 r) (stack : List (Iter.Frame (ZMod p) 2))
      (coeff : ZMod p) (target : Fin 3),
      ∃ U,
        (∀ t < U, supplierQM.halted (supplierQM.runFrom w
          (supplierStart ⟨ctx, ⟨p, 2, r⟩, ⟨0, (Iter.path stack).map Fin.val, [], 0⟩⟩) t) = false) ∧
        supplierQM.halted (supplierQM.runFrom w
          (supplierStart ⟨ctx, ⟨p, 2, r⟩, ⟨0, (Iter.path stack).map Fin.val, [], 0⟩⟩) U) = true ∧
        RawController.ReplyCorrect encFn extFn Ttree.nodeAt ⟨regs, stack, .call coeff target⟩
          (supplierAnswer (supplierQM.runFrom w
            (supplierStart ⟨ctx, ⟨p, 2, r⟩, ⟨0, (Iter.path stack).map Fin.val, [], 0⟩⟩) U)) ∧
        ∀ t ≤ U, (encSupplierState (supplierQM.runFrom w
          (supplierStart ⟨ctx, ⟨p, 2, r⟩, ⟨0, (Iter.path stack).map Fin.val, [], 0⟩⟩) t)).length ≤
            200000 * S := by
  intro w b m r p _ ctx Ttree hb_pos hb_rm encFn extFn S regs stack coeff target
  obtain ⟨hcirc_le, -, hg_le, hn_le⟩ := inst_length_bounds c x
  change (Unbounded.encExtCircuit 1 ⟨n, c⟩).length ≤ w.length at hcirc_le
  change c.size ≤ w.length at hg_le
  change n ≤ w.length at hn_le
  have hjOut_le : jOut ≤ w.length := hjOut_le_L
  set path := Iter.path stack
  have hnode := nodeAt_circuitSubtree n c.code.1 (List.ofFn x) b jOut path
  by_cases hlt_p : path.length < jOut
  · have hst : supplierStart ⟨ctx, ⟨p, 2, r⟩, ⟨0, path.map Fin.val, [], 0⟩⟩ = .inl ⟨2, []⟩ := by
      simp only [supplierStart, ctx, List.length_map, hlt_p, ↓reduceIte]
    refine ⟨0, (fun _ h => nomatch h), hst ▸ rfl, ?_, fun t ht => ?_⟩
    · rw [QueryMachine.runFrom_zero, hst]
      simp only [RawController.ReplyCorrect, supplierAnswer, Sum.elim_inl]
      dsimp only [Ttree, path] at hnode ⊢
      rw [hnode]
      simp only [path, hlt_p, ↓reduceIte]
      rfl
    · obtain rfl : t = 0 := by omega
      rw [QueryMachine.runFrom_zero, hst]
      have : (encSupplierState (.inl ⟨2, []⟩)).length ≤ 10 := by decide
      dsimp only [S]
      omega
  · by_cases heq_p : path.length = jOut
    · set ji := nodeCoords jOut (path.map Fin.val)
      have hji_le : ji.1 ≤ jOut := (nodeCoords_bounds jOut (path.map Fin.val)).2.2
      set bp : BlockEvalParams :=
        ⟨n, c.size, (Unbounded.encExtCircuit 1 ⟨n, c⟩).length, b, m, r, ji.1, 0, 0⟩
      have hst : supplierStart ⟨ctx, ⟨p, 2, r⟩, ⟨0, path.map Fin.val, [], 0⟩⟩ =
          .inr (.inl (leafInit bp (2 ^ m) r)) := by
        simp only [supplierStart, ctx, List.length_map, heq_p, lt_irrefl, ↓reduceIte, bp, ji]
      obtain ⟨U, lsEnd, hUrun, hUpre, hUhalt, hUbd, mask, hmask_lt, hmask_tb, hchunks⟩ :=
        leafQM_runs c x bp (2 ^ m) (Nat.two_pow_pos m) rfl rfl rfl rfl
      refine ⟨U, fun t ht => by rw [hst, supplierQM_runFrom_leaf]; exact hUpre t ht,
        by rw [hst, supplierQM_runFrom_leaf, hUrun]; exact hUhalt, ?_, fun t ht => ?_⟩
      · rw [hst, supplierQM_runFrom_leaf, hUrun]
        simp only [RawController.ReplyCorrect, supplierAnswer, Sum.elim_inr, Sum.elim_inl,
          leafAnswer]
        dsimp only [Ttree, path] at hnode ⊢
        rw [hnode]
        simp only [path, heq_p, lt_irrefl, ↓reduceIte]
        refine ⟨trivial, fun ch => ?_⟩
        rw [hchunks, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left ch.isLt,
          Option.getD_some, gridDigit_eq_packBits hb_rm hmask_lt hmask_tb ch]
      · rw [hst, supplierQM_runFrom_leaf]
        have hloc := hUbd t ht
        obtain ⟨hr_le_b, hm_le, hrm_lt, halph_len, _, h1, h2, h3⟩ :=
          balancedParams_enc_bounds c x (w := w) (b := b) (m := m) (r := r)
        have hbp_len : (encBlockEvalParams bp).length ≤ 400 * S := by
          have h4 : (encNat b).length ≤ b := length_encNat_le_self b
          have h5 : (encNat m).length ≤ m := length_encNat_le_self m
          have h6 : (encNat r).length ≤ b := (length_encNat_le_self r).trans hr_le_b
          have h7 : (encNat ji.1).length ≤ Nat.log2 w.length + 4 :=
            (length_encNat_le_log2 (hji_le.trans hjOut_le)).trans (by omega)
          have h0 : (encNat 0).length = 0 := rfl
          dsimp only [S]
          enc_len [encBlockEvalParams_apply, bp]
        have hrm_fr : r * (2 * (encNat (2 ^ m)).length + 1) ≤ 6 * (b + m) := by
          rw [halph_len]
          nlinarith
        have hr_len : (encNat r).length ≤ b := (length_encNat_le_self r).trans hr_le_b
        change (encLeafState (leafQM.runFrom w (leafInit bp (2 ^ m) r) t)).length + 2 ≤ 200000 * S
        dsimp only [leafSpaceBound, blockEvalSpaceBound, bp, w, S] at hloc hbp_len ⊢
        omega
    · have hst : supplierStart ⟨ctx, ⟨p, 2, r⟩, ⟨0, path.map Fin.val, [], 0⟩⟩ = .inl ⟨0, []⟩ := by
        simp only [supplierStart, ctx, List.length_map, hlt_p, heq_p, ↓reduceIte]
      refine ⟨0, (fun _ h => nomatch h), hst ▸ rfl, ?_, fun t ht => ?_⟩
      · rw [QueryMachine.runFrom_zero, hst]
        simp only [RawController.ReplyCorrect, supplierAnswer, Sum.elim_inl]
        dsimp only [Ttree, path] at hnode ⊢
        rw [hnode]
        simp only [path, hlt_p, heq_p, ↓reduceIte]
        rfl
      · obtain rfl : t = 0 := by omega
        rw [QueryMachine.runFrom_zero, hst]
        have : (encSupplierState (.inl ⟨0, []⟩)).length = 2 := rfl
        dsimp only [S]
        omega

/-- Tag-1 (`.ret`) supplier correctness & space bound for `supplierQM` on `circuitSubtree`. -/
private theorem supplierQM_ret_correct {n jOut outBitIdx : ℕ}
    (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hjOut_le_L : jOut ≤ (encUnboundedXorCircuitValue ⟨n, c, x⟩).length) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    let b := BalancedParameters.blockWidth c.size
    let m := chunkWidth 2 b
    let r := chunkCount 2 b
    let p := fieldModulus 2 b
    let : Fact p.Prime := ⟨fieldModulus_prime 2 b⟩
    let ctx : EvalContext :=
      ⟨n, c.size, (Unbounded.encExtCircuit 1 ⟨n, c⟩).length, jOut, outBitIdx,
        b, m, 2 ^ m, (2 ^ m) ^ (2 * r)⟩
    let Ttree := circuitSubtree n c.code.1 (List.ofFn x) b jOut jOut le_rfl
    let hb_pos : 0 < b := BalancedParameters.blockWidth_pos c.size
    let hb_rm : b ≤ r * m := le_chunkCount_mul (by decide) hb_pos
    let encFn : (Fin b → Bool) → Fin r → ZMod p :=
      fun bits u => ((Packed.packBits hb_rm bits u).val : ZMod p)
    let extFn := Packed.gateExtension (d := 2) (alphabetEmbedding (by decide) hb_pos)
      (Packed.packBits hb_rm) (Packed.unpackBits hb_rm)
    let S := b + Nat.log2 w.length + 1
    ∀ (regs : Cslib.TreeEval.Ary.State (ZMod p) 2 r) (fr : Iter.Frame (ZMod p) 2)
      (stack : List (Iter.Frame (ZMod p) 2)),
      fr.undo = false ∧ ¬fr.child.val + 1 < 2 →
      let req : RawController.Need :=
        ⟨1, (Iter.path stack).map Fin.val, RawController.point 2 r fr.target.val
          (RawController.ofRegs regs), 0⟩
      ∃ U,
        (∀ t < U, supplierQM.halted (supplierQM.runFrom w
          (supplierStart ⟨ctx, ⟨p, 2, r⟩, req⟩) t) = false) ∧
        supplierQM.halted (supplierQM.runFrom w
          (supplierStart ⟨ctx, ⟨p, 2, r⟩, req⟩) U) = true ∧
        RawController.ReplyCorrect encFn extFn Ttree.nodeAt ⟨regs, fr :: stack, .ret⟩
          (supplierAnswer (supplierQM.runFrom w
            (supplierStart ⟨ctx, ⟨p, 2, r⟩, req⟩) U)) ∧
        ∀ t ≤ U, (encSupplierState (supplierQM.runFrom w
          (supplierStart ⟨ctx, ⟨p, 2, r⟩, req⟩) t)).length ≤ 200000 * S := by
  intro w b m r p _ ctx Ttree hb_pos hb_rm encFn extFn S regs fr stack hguard req
  obtain ⟨hcirc_le, -, hg_le, hn_le⟩ := inst_length_bounds c x
  change (Unbounded.encExtCircuit 1 ⟨n, c⟩).length ≤ w.length at hcirc_le
  change c.size ≤ w.length at hg_le
  change n ≤ w.length at hn_le
  have hjOut_le : jOut ≤ w.length := hjOut_le_L
  set path := Iter.path stack
  have hnode := nodeAt_circuitSubtree n c.code.1 (List.ofFn x) b jOut path
  by_cases hlt_p : path.length < jOut
  · set ji := nodeCoords jOut (path.map Fin.val)
    have hji_bd := nodeCoords_bounds jOut (path.map Fin.val)
    let xv : Fin 2 → Fin r → ZMod p := fun c' => regs (reg fr.target c')
    have hnorm_pt : NormalizePoint.normalize p
        (RawController.point 2 r fr.target.val (RawController.ofRegs regs)) =
        List.ofFn fun a : Fin (2 * r) => (blocksEquiv.symm xv a).val := by
      rw [RawController.point_ofRegs]
      exact NormalizePoint.normalize_ofFn (Fact.out : p.Prime).pos (blocksEquiv.symm xv)
    let ctx0 : InterpCtx :=
      ⟨n, c.size, (Unbounded.encExtCircuit 1 ⟨n, c⟩).length, b, m, r, ji.1, ji.2, 0⟩
    let gpar : GateVecParams := (QueryGate.gateParams (s := 2 ^ m) ctx0 xv, r)
    have hst : supplierStart ⟨ctx, ⟨p, 2, r⟩, req⟩ = .inr (.inr (gateVecInitial gpar)) := by
      have hst_len : stack.length < jOut := by simpa [path] using hlt_p
      simp [supplierStart, req, ctx, path, one_ne_zero, List.length_map, hst_len, hnorm_pt, gpar,
        QueryGate.gateParams, ctx0, ji]
    obtain ⟨U, values, hUpre, hUhalt, hUans, hUvals, hUbd⟩ :=
      gateVecQM_runs_bounded (j := ji.1) (i := ji.2) c x hb_rm
        (alphabetEmbedding (by decide) hb_pos) (fun _ => rfl) xv
    refine ⟨U, fun t ht => by rw [hst, supplierQM_runFrom_gate]; exact hUpre t ht,
      by rw [hst, supplierQM_runFrom_gate]; exact hUhalt, ?_, fun t ht => ?_⟩
    · rw [hst, supplierQM_runFrom_gate]
      change if fr.undo = false ∧ ¬fr.child.val + 1 < 2 then
        ∀ ch : Fin r,
          ((gateVecAnswer (gateVecQM.runFrom w (gateVecInitial gpar) U)).values.getD ch 0 :
            ZMod p) =
          RawController.expectedGate extFn Ttree.nodeAt regs stack fr.target ch
        else True
      simp only [hguard, RawController.expectedGate]
      dsimp only [gpar, ctx0, Ttree, w] at hUans ⊢
      rw [hUans, hnode]
      simp only [hlt_p, ↓reduceIte]
      exact hUvals
    · rw [hst, supplierQM_runFrom_gate]
      have hloc := hUbd t ht
      obtain ⟨hr_le_b, hm_le, _, halph_len, hlim_le, hn_enc, hg_enc, hcirc_enc⟩ :=
        balancedParams_enc_bounds c x (w := w) (b := b) (m := m) (r := r)
      have hji1 : ji.1 ≤ jOut := hji_bd.2.2
      have hji2 : ji.2 ≤ jOut := hji_bd.2.1.trans hji1
      have hsp_g := gate_supplier_space_le (n := n) (g := c.size)
        (circLen := (Unbounded.encExtCircuit 1 ⟨n, c⟩).length)
        (b := b) (m := m) (r := r) (p := p) (j := ji.1) (i := ji.2) (L := w.length) (S := S) xv
        (by dsimp only [S]; omega) (by dsimp only [S]; omega)
        hn_enc hg_enc hcirc_enc
        ((length_encNat_le_log2 (hji1.trans hjOut_le)).trans (by omega))
        ((length_encNat_le_log2 (hji2.trans hjOut_le)).trans (by omega))
        hm_le hr_le_b (fieldModulus_size_le (by decide) hb_pos)
        (chunkCount_mul_framed_fieldModulus_size_le (by decide) hb_pos 2) halph_len hlim_le
      change (encGateVecState (gateVecQM.runFrom w (gateVecInitial gpar) t)).length + 2 ≤
        200000 * S
      dsimp only [gpar, ctx0, w, p, r, m] at hloc hsp_g ⊢
      omega
  · have hst : supplierStart ⟨ctx, ⟨p, 2, r⟩, req⟩ = .inl ⟨0, []⟩ := by
      simp only [supplierStart, req, ctx, path, one_ne_zero, List.length_map, hlt_p, ↓reduceIte]
    refine ⟨0, (fun _ h => nomatch h), hst ▸ rfl, ?_, fun t ht => ?_⟩
    · rw [QueryMachine.runFrom_zero, hst]
      change if fr.undo = false ∧ ¬fr.child.val + 1 < 2 then
        ∀ ch : Fin r, (((⟨0, []⟩ : RawController.Reply).values).getD ch 0 : ZMod p) =
          RawController.expectedGate extFn Ttree.nodeAt regs stack fr.target ch
        else True
      simp only [hguard, RawController.expectedGate]
      dsimp only [Ttree]
      rw [hnode]
      intro ch
      simp only [hlt_p, ↓reduceIte]
      split_ifs <;> simp
    · obtain rfl : t = 0 := by omega
      rw [QueryMachine.runFrom_zero, hst]
      have : (encSupplierState (.inl ⟨0, []⟩)).length = 2 := rfl
      dsimp only [S]
      omega

/-- Encoding length bound for the `EvalContext` attached to an encoded circuit instance. -/
private theorem evalContext_enc_le {n jOut outBitIdx : ℕ}
    (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hjOut_le_L : jOut ≤ (encUnboundedXorCircuitValue ⟨n, c, x⟩).length)
    (houtBit_lt : outBitIdx < BalancedParameters.blockWidth c.size) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    let b := BalancedParameters.blockWidth c.size
    let m := chunkWidth 2 b
    let r := chunkCount 2 b
    let ctx : EvalContext :=
      ⟨n, c.size, (Unbounded.encExtCircuit 1 ⟨n, c⟩).length, jOut, outBitIdx,
        b, m, 2 ^ m, (2 ^ m) ^ (2 * r)⟩
    (encEvalContext ctx).length ≤ 600 * (b + Nat.log2 w.length + 1) := by
  intro w b m r ctx
  obtain ⟨_, hm_le, _, halph, hlim, h1, h2, h3⟩ :=
    balancedParams_enc_bounds c x (w := w) (b := b) (m := m) (r := r)
  have hjOut_le : jOut ≤ w.length := hjOut_le_L
  have h4 : (encNat jOut).length ≤ Nat.log2 w.length + 4 :=
    (length_encNat_le_log2 hjOut_le).trans (by omega)
  have h5 : (encNat outBitIdx).length ≤ b := by
    rw [length_encNat_eq_size]
    exact Nat.size_le.mpr (houtBit_lt.trans Nat.lt_two_pow_self)
  have h6 : (encNat b).length ≤ b := length_encNat_le_self b
  have h7 : (encNat m).length ≤ m := length_encNat_le_self m
  enc_len [encEvalContext_apply, ctx]

/-- Unified supplier correctness dispatch for every controller step on `circuitSubtree`. -/
private theorem supplierQM_all_correct {n jOut outBitIdx : ℕ}
    (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hjOut_le_L : jOut ≤ (encUnboundedXorCircuitValue ⟨n, c, x⟩).length) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    let b := BalancedParameters.blockWidth c.size
    let m := chunkWidth 2 b
    let r := chunkCount 2 b
    let p := fieldModulus 2 b
    let : Fact p.Prime := ⟨fieldModulus_prime 2 b⟩
    let ctx : EvalContext :=
      ⟨n, c.size, (Unbounded.encExtCircuit 1 ⟨n, c⟩).length, jOut, outBitIdx,
        b, m, 2 ^ m, (2 ^ m) ^ (2 * r)⟩
    let Ttree := circuitSubtree n c.code.1 (List.ofFn x) b jOut jOut le_rfl
    let hb_pos : 0 < b := BalancedParameters.blockWidth_pos c.size
    let hb_rm : b ≤ r * m := le_chunkCount_mul (by decide) hb_pos
    let encFn : (Fin b → Bool) → Fin r → ZMod p :=
      fun bits u => ((Packed.packBits hb_rm bits u).val : ZMod p)
    let extFn := Packed.gateExtension (d := 2) (alphabetEmbedding (by decide) hb_pos)
      (Packed.packBits hb_rm) (Packed.unpackBits hb_rm)
    let S := b + Nat.log2 w.length + 1
    ∀ stepIdx req,
      RawController.need p 2 r (RawController.ofCfg
        (Iter.runFrom (by decide) encFn extFn (RawController.units p) Ttree.nodeAt
          (Iter.initialCfg 0 1 0) stepIdx)) = some req →
      ∃ U,
        (∀ t < U, supplierQM.halted (supplierQM.runFrom w
          (supplierStart ⟨ctx, ⟨p, 2, r⟩, req⟩) t) = false) ∧
        supplierQM.halted (supplierQM.runFrom w
          (supplierStart ⟨ctx, ⟨p, 2, r⟩, req⟩) U) = true ∧
        RawController.ReplyCorrect encFn extFn Ttree.nodeAt
          (Iter.runFrom (by decide) encFn extFn (RawController.units p) Ttree.nodeAt
            (Iter.initialCfg 0 1 0) stepIdx)
          (supplierAnswer (supplierQM.runFrom w
            (supplierStart ⟨ctx, ⟨p, 2, r⟩, req⟩) U)) ∧
        ∀ t ≤ U, (encSupplierState (supplierQM.runFrom w
          (supplierStart ⟨ctx, ⟨p, 2, r⟩, req⟩) t)).length ≤ 200000 * S := by
  intro w b m r p _ ctx Ttree hb_pos hb_rm encFn extFn S stepIdx req hneed
  rcases hcfg : Iter.runFrom (by decide) encFn extFn (RawController.units p) Ttree.nodeAt
    (Iter.initialCfg 0 1 0) stepIdx with ⟨regs, stack, mode⟩
  rw [hcfg] at hneed
  cases mode with
  | call coeff target =>
    rw [Turing.MultiTapePTM.BlockComputation.need_ofCfg_call] at hneed
    cases hneed
    exact supplierQM_call_correct (outBitIdx := outBitIdx) c x hjOut_le_L regs stack coeff target
  | ret =>
    cases stack with
    | nil =>
      have hv := RawController.validBank_ofRegs (Fact.out : p.Prime).two_le regs
      simp [RawController.need, RawController.ofCfg, RawController.ofMode, hv,
        RawController.needCore] at hneed
    | cons fr stack =>
      by_cases hguard : fr.undo = false ∧ ¬fr.child.val + 1 < 2
      · rw [Turing.MultiTapePTM.BlockComputation.need_ofCfg_ret regs fr stack hguard.1 hguard.2]
          at hneed
        cases hneed
        exact supplierQM_ret_correct (outBitIdx := outBitIdx) c x hjOut_le_L regs fr stack hguard
      · have hv := RawController.validBank_ofRegs (Fact.out : p.Prime).two_le regs
        simp_all [RawController.need, RawController.ofCfg, RawController.ofMode,
          RawController.needCore, RawController.ofFrame]

/-- Quantitative space bound on every state reached by `topQM` on `encUnboundedXorCircuitValue`. -/
private theorem topQM_runs_bounded (inst : UnboundedXorCircuitValueInstance) :
    let w := encUnboundedXorCircuitValue inst
    let S := BalancedParameters.blockWidth inst.circuit.size + Nat.log2 w.length + 1
    ∃ T,
      topQM.halted (topQM.runFrom w (startStateOfHeader (headerInfoOf inst)) T) = true ∧
      (∀ t < T, topQM.halted (topQM.runFrom w (startStateOfHeader (headerInfoOf inst)) t) = false) ∧
      encBool (inst.circuit.eval (Unbounded.extInterpretation (modGate 2)) inst.input 0) =
        topQM.outputFrom w (startStateOfHeader (headerInfoOf inst)) T ∧
      ∀ t ≤ T, (encTopState (topQM.runFrom w (startStateOfHeader (headerInfoOf inst)) t)).length ≤
        500000 * S := by
  classical
  rcases inst with ⟨n, c, x⟩
  by_cases hlt_n : (c.outputs 0).toNat < n
  · exact topQM_runs_direct c x hlt_n
  · set w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    set L := w.length
    set g := c.size
    set S := BalancedParameters.blockWidth g + Nat.log2 L + 1
    set h := headerInfoOf ⟨n, c, x⟩
    obtain ⟨-, -, hg_le, -⟩ := inst_length_bounds c x
    change c.size ≤ L at hg_le
    set gOut := (c.outputs 0).toNat - n
    have hout_eq : (c.outputs 0).toNat = n + gOut := by omega
    set b := BalancedParameters.blockWidth g
    have hb_pos : 0 < b := BalancedParameters.blockWidth_pos g
    set m := chunkWidth 2 b
    set r := chunkCount 2 b
    set p := fieldModulus 2 b
    set jOut := gOut / b
    set outBitIdx := gOut % b
    let : Fact p.Prime := ⟨fieldModulus_prime 2 b⟩
    have hb_rm : b ≤ r * m := le_chunkCount_mul (by decide) hb_pos
    have hjOut_le_hz : jOut ≤ BalancedParameters.horizon g :=
      Nat.div_le_of_le_mul (by nlinarith [BalancedParameters.coverage g, (c.outputs 0).toNat_lt])
    have hjOut_le_L : jOut ≤ L :=
      (Nat.div_le_self gOut b).trans (by linarith [(c.outputs 0).toNat_lt])
    have houtBit_lt : outBitIdx < b := Nat.mod_lt _ hb_pos
    set ctx : EvalContext :=
      ⟨n, g, (Unbounded.encExtCircuit 1 ⟨n, c⟩).length, jOut, outBitIdx, b, m, 2 ^ m,
        (2 ^ m) ^ (2 * r)⟩
    have hctx_len : (encEvalContext ctx).length ≤ 600 * S :=
      evalContext_enc_le c x hjOut_le_L houtBit_lt
    set Bsup := 200000 * S
    set Ttree := circuitSubtree n c.code.1 (List.ofFn x) b jOut jOut le_rfl
    let encFn : (Fin b → Bool) → Fin r → ZMod p :=
      fun bits u => ((Packed.packBits hb_rm bits u).val : ZMod p)
    let extFn := Packed.gateExtension (d := 2) (alphabetEmbedding (by decide) hb_pos)
      (Packed.packBits hb_rm) (Packed.unpackBits hb_rm)
    obtain ⟨clock, hrun, hbound⟩ := RawController.Query.exists_runFrom_root_encoded_bound
      encEvalContext encSupplierState rawTemplate supplierQM supplierStart supplierAnswer
      w ctx (by decide) encFn extFn Ttree 0 1 0 Bsup
      (supplierQM_all_correct (outBitIdx := outBitIdx) c x hjOut_le_L)
    have hstart_eq : startStateOfHeader h =
        .inr (.inl ⟨ctx, ⟨p, 2, r⟩, RawController.ofCfg
          (Iter.initialCfg (0 : Cslib.TreeEval.Ary.State (ZMod p) 2 r) 1 (0 : Fin 3))⟩) := by
      simp only [startStateOfHeader, h, headerInfoOf, hlt_n, ↓reduceIte, Packed.parameters,
        RawController.ofCfg_initial_zero, ctx, gOut, b, m, r, p, jOut, outBitIdx]
      rfl
    have hhalt_clock : topQM.halted (topQM.runFrom w (startStateOfHeader h) clock) = true := by
      rw [hstart_eq, topQM_runFrom_raw]
      dsimp only [rawEvalQM]
      rw [hrun]
      change RawController.Query.halted _ = true
      simp [RawController.Query.halted, RawController.ofCfg, RawController.ofMode]
    obtain ⟨T, hTle, hThalt, hTpre, hTstate⟩ :=
      QueryMachine.exists_first_halt_le topQM w (startStateOfHeader h) clock hhalt_clock
    refine ⟨T, hThalt, hTpre, ?_, fun t ht => ?_⟩
    · rw [QueryMachine.outputFrom_eq_finish_of_emit_nil _ _ (fun _ => rfl), hTstate, hstart_eq,
        topQM_runFrom_raw]
      dsimp only [rawEvalQM]
      rw [hrun]
      set out : RawController.Output.Args := ⟨⟨b, m, p, r, 0⟩, RawController.ofRegs
        (procWith encFn extFn (RawController.units p) Ttree 1 0 0)⟩
      change [c.eval (Unbounded.extInterpretation (modGate 2)) x 0] =
        [RawController.Output.bit out outBitIdx]
      congr 1
      have hdec : RawController.Output.decode out = List.ofFn Ttree.eval :=
        RawController.Output.decode_packed_procWith_zero_target (d := 2) (b := b) (by decide)
          hb_pos Ttree 0 0 rfl
      have hvalid : RawController.Output.valid out = true := by
        by_contra hnv
        have hlen := congrArg List.length hdec
        simp only [RawController.Output.decode, Bool.eq_false_iff.mpr hnv, Bool.false_eq_true,
          ↓reduceIte, List.length_nil, List.length_ofFn] at hlen
        omega
      rw [RawController.Output.decode_eq _ hvalid] at hdec
      have hget := congrArg (fun l : List Bool => l[outBitIdx]?) hdec
      simp only [List.getElem?_ofFn, out, dite_eq_left houtBit_lt, Option.some.injEq] at hget
      exact hget.symm ▸ (eval_circuitSubtree_output c x hb_pos hout_eq).symm
    · rw [hstart_eq, topQM_runFrom_raw]
      have hbd := hbound t (ht.trans hTle)
      have hpack := RawController.Query.queryStateBound_packed_le (encEvalContext ctx).length Bsup
        (d := 2) (b := b) (H := jOut) (by decide) hb_pos
      have h2sz : (2 : ℕ).size = 2 := by decide
      have hjOut_m : jOut * (m + 1) ≤ 45 * b := by
        have h1 : m ≤ 2 + b.size := Nat.size_mul_le 2 b
        have h2 := Nat.mul_le_mul hjOut_le_hz (show m + 1 ≤ 3 * (b.size + 1) by omega)
        have h3 := Nat.mul_le_mul_left 3 (BalancedParameters.storage_le g)
        rw [mul_left_comm] at h2
        dsimp only [b] at h2 ⊢
        omega
      change (encRawEvalState (rawEvalQM.runFrom w _ t)).length + 1 ≤ 500000 * S
      dsimp only [encRawEvalState, rawEvalQM, p, r, m, Bsup, S] at hbd hpack hjOut_m hctx_len ⊢
      omega

private theorem blockWidth_le_sqrt_log2 (g : ℕ) :
    BalancedParameters.blockWidth g ≤ 5 * Nat.sqrt (g * (Nat.log2 g + 1)) + 5 := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · decide
  · have hsq := BalancedParameters.blockWidth_sq_le hg
    have hsize : g.size ≤ Nat.log2 g + 1 := by
      simpa only [length_encNat_eq_size] using length_encNat_le_log2 (j := g) le_rfl
    have h1 : BalancedParameters.blockWidth g ^ 2 ≤ 4 * (g * (Nat.log2 g + 1) + 1) := by
      nlinarith [Nat.mul_le_mul_left g hsize]
    exact Nat.le_affine_sqrt_of_sq_le h1

/-- **Unbounded-fan-in `{NOT, AND, OR, XOR}` circuit evaluation in `O(√(g log g) + log |enc|)`
space** (following [SibgatullinWilliams2026] and [Shalunov2025]): every single-output `g`-gate
unbounded-fan-in `{NOT, AND, OR, XOR}` circuit can be evaluated deterministically on a native
`MultiTapeTM` in space `O(√(g · (⌊log₂ g⌋ + 1)) + ⌊log₂ |enc(c, x)|⌋ + 1)`, with no restriction on
gate fan-ins or total wire count. -/
theorem computableInSpace_eval_unboundedXorCircuit :
    ∃ time c, ComputableInTimeAndSpace
      (fun x : UnboundedXorCircuitValueInstance =>
        x.circuit.eval (Unbounded.extInterpretation (modGate 2)) x.input 0)
      encUnboundedXorCircuitValue encBool time
      (fun x => c * (Nat.sqrt (x.circuit.size * (Nat.log2 x.circuit.size + 1)) +
        Nat.log2 (encUnboundedXorCircuitValue x).length + 1)) := by
  classical
  let S (x : UnboundedXorCircuitValueInstance) : ℕ :=
    BalancedParameters.blockWidth x.circuit.size +
      Nat.log2 (encUnboundedXorCircuitValue x).length + 1
  have hinit : ComputableInSpaceWithOutput (fun x => startStateOfHeader (headerInfoOf x))
      encUnboundedXorCircuitValue encTopState S := by
    refine budget_comp startStateOfHeader_inSpace
      (computableInSpace_headerInfo.weaken (.of_le fun x => by dsimp only [S]; omega))
      (.of_le_linear 40 40 fun x => ?_)
    have hlen := length_encHeaderInfo_le x
    change BalancedParameters.blockWidth x.circuit.size +
        (encHeaderInfo (headerInfoOf x)).length + 1 ≤
      40 * (BalancedParameters.blockWidth x.circuit.size +
        Nat.log2 (encUnboundedXorCircuitValue x).length + 1) + 40
    omega
  choose T hhalt _ hout hsize using topQM_runs_bounded
  obtain ⟨time, c, hcomp⟩ := QueryMachine.computableInSpaceFrom topQM
    topQM_query_inSpace topQM_next_inSpace (budget_const []) topQM_halted_inSpace
    topQM_finish_inSpace T S hinit hhalt hout
    (fun x => by dsimp only [S]; omega) ⟨500000, hsize⟩
  refine ⟨time, 6 * c, hcomp.mono (fun _ => le_rfl) fun x => ?_⟩
  have hbw := blockWidth_le_sqrt_log2 x.circuit.size
  dsimp only [S]
  have : 6 * c * (Nat.sqrt (x.circuit.size * (Nat.log2 x.circuit.size + 1)) +
      Nat.log2 (encUnboundedXorCircuitValue x).length + 1) =
      c * (6 * (Nat.sqrt (x.circuit.size * (Nat.log2 x.circuit.size + 1)) +
      Nat.log2 (encUnboundedXorCircuitValue x).length + 1)) := by ring
  rw [this]
  exact Nat.mul_le_mul_left c (by omega)

private theorem mul_sqrt_add_log2_le (c : ℕ) {g L : ℕ} (hg_le : g ≤ L) :
    c * (Nat.sqrt (g * (Nat.log2 g + 1)) + Nat.log2 L + 1) ≤
      3 * c * Nat.sqrt (L * (Nat.log2 L + 1)) + 3 * c := by
  have hlog_mono : Nat.log2 g ≤ Nat.log2 L := Nat.log2_mono_le hg_le
  have hsqrt_mono : Nat.sqrt (g * (Nat.log2 g + 1)) ≤ Nat.sqrt (L * (Nat.log2 L + 1)) :=
    Nat.sqrt_le_sqrt (Nat.mul_le_mul hg_le (Nat.add_le_add_right hlog_mono 1))
  have hlog_le_sqrt : Nat.log2 L ≤ Nat.sqrt (L * (Nat.log2 L + 1)) + 1 := by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp
    · have hsq : Nat.log2 L ^ 2 ≤ L * (Nat.log2 L + 1) := by nlinarith [Nat.log2_le_self L]
      have := Nat.le_sqrt.mpr (by simpa only [sq] using hsq)
      omega
  calc c * (Nat.sqrt (g * (Nat.log2 g + 1)) + Nat.log2 L + 1)
      ≤ c * (3 * Nat.sqrt (L * (Nat.log2 L + 1)) + 3) := Nat.mul_le_mul_left c (by omega)
    _ = 3 * c * Nat.sqrt (L * (Nat.log2 L + 1)) + 3 * c := by ring

/-- **Class-level `DSPACE(√(L log L))` upper bound for unbounded-fan-in `{NOT, AND, OR, XOR}`
circuit evaluation** (following [SibgatullinWilliams2026] and [Shalunov2025]):
`UnboundedXorCircuitValue` belongs to
`DSPACE encUnboundedXorCircuitValue (fun L => Nat.sqrt (L * (Nat.log2 L + 1)))`. -/
theorem unboundedXorCircuitValue_mem_DSPACE_sqrt :
    UnboundedXorCircuitValue ∈
      DSPACE encUnboundedXorCircuitValue (fun L => Nat.sqrt (L * (Nat.log2 L + 1))) := by
  obtain ⟨time, c, k, Q, hfin, tm, htm⟩ := computableInSpace_eval_unboundedXorCircuit
  refine mem_DSPACE_iff.mpr ⟨3 * c, 3 * c, time, k, Q, hfin, tm, fun x => ?_⟩
  have hx := htm x
  have hout : indicator UnboundedXorCircuitValue x =
      x.circuit.eval (Unbounded.extInterpretation (modGate 2)) x.input 0 := by
    by_cases h : x ∈ UnboundedXorCircuitValue
    · have hv : x.circuit.eval (Unbounded.extInterpretation (modGate 2)) x.input 0 = true := h
      simp [indicator, h, hv]
    · simp only [indicator, h]
      cases hv : x.circuit.eval (Unbounded.extInterpretation (modGate 2)) x.input 0
      · rfl
      · exact absurd hv h
  refine ⟨by rw [hout]; exact hx.1, hx.2.1, hx.2.2.mono ?_⟩
  set L := (encUnboundedXorCircuitValue x).length
  have hg_le : x.circuit.size ≤ L := by
    have h1 := Circuit.size_le_length_encCircuit (σ := Unbounded.extSignature) (m := 1)
      Unbounded.encExtOp ⟨x.arity, x.circuit⟩
    dsimp only [L]
    rw [encUnboundedXorCircuitValue_apply, length_encProd]
    dsimp only [Unbounded.encExtCircuit] at h1 ⊢
    omega
  exact mul_sqrt_add_log2_le c hg_le

/-! ### 9. Fan-in-2 De Morgan `CircuitValue` corollaries

Following [Shalunov2025]. -/

/-- Mapping a De Morgan circuit instance into `UnboundedXorCircuitValueInstance` preserves output
and exact gate count. -/
@[expose] def embedDeMorganInstance (x : CircuitValueInstance) :
    UnboundedXorCircuitValueInstance where
  arity := x.arity
  circuit := x.circuit.mapOp deMorganToUnboundedXor
  input := x.input

private theorem embedDeMorganInstance_eval (x : CircuitValueInstance) :
    (x.circuit.mapOp deMorganToUnboundedXor).eval (Unbounded.extInterpretation (modGate 2))
        x.input 0 =
      x.circuit.eval Boolean.interpretation x.input 0 :=
  congrFun (Circuit.eval_mapOp (φ := deMorganToUnboundedXor)
    (I := Boolean.interpretation) (J := Unbounded.extInterpretation (modGate 2))
    x.circuit x.input) 0

private theorem computableInLogSpace_embedDeMorganInstance :
    ComputableInLogSpace embedDeMorganInstance encCircuitValue encUnboundedXorCircuitValue := by
  have hunpack : ComputableInLogSpace
      (fun x : CircuitValueInstance =>
        ((x.arity, (x.circuit.code.1, x.circuit.code.2)), List.ofFn x.input))
      encCircuitValue
      (encProd (encProd encUnary (encProd (encList Boolean.encGate) (encList encNat))) encBits) :=
    ComputableInLogSpace.of_eq fun _ => rfl
  have hop : ComputableInLogSpace (fun op => deMorganToUnboundedXor op)
      Boolean.encOp Unbounded.encExtOp := .of_finite _
  have hinner : ComputableInLogSpace
      (fun p : (ℕ × (List (Boolean.Op × List ℕ) × List ℕ)) × List Bool =>
        ((p.1.1, (p.1.2.1.map fun g => (deMorganToUnboundedXor g.1, g.2), p.1.2.2)), p.2))
      (encProd (encProd encUnary (encProd (encList Boolean.encGate) (encList encNat))) encBits)
      (encProd (encProd encUnary (Circuit.encCode Unbounded.encExtOp)) encBits) := by
    fun_prop
  refine (hinner.comp hunpack).congr fun x => ?_
  change encProd (encProd encUnary (Circuit.encCode Unbounded.encExtOp)) encBits
    ((x.arity, (x.circuit.mapOp deMorganToUnboundedXor).code), List.ofFn x.input) = _
  rw [Circuit.code_mapOp]
  rfl

private theorem length_embedDeMorganInstance_le (x : CircuitValueInstance) :
    (encUnboundedXorCircuitValue (embedDeMorganInstance x)).length ≤
      12 * (encCircuitValue x).length + 12 := by
  have hgate : ∀ g : Boolean.Op × List ℕ,
      (Circuit.encGate Unbounded.encExtOp (deMorganToUnboundedXor g.1, g.2)).length ≤
        (Boolean.encGate g).length + 16 := by
    intro g
    have hop : (deMorganToUnboundedXor g.1).toNat ≤ 8 := by
      rcases g.1 with (_ | _) | _ | _ | _ <;> decide
    enc_len [Circuit.encGate, Boolean.encGate, Unbounded.encExtOp, Boolean.encOp,
      Function.Embedding.coeFn_mk, encUnary_apply, List.length_replicate]
  have hlist : ∀ gs : List (Boolean.Op × List ℕ),
      (encList (Circuit.encGate Unbounded.encExtOp)
        (gs.map fun g => (deMorganToUnboundedXor g.1, g.2))).length ≤
        12 * (encList Boolean.encGate gs).length := by
    intro gs
    induction gs with
    | nil => simp
    | cons g rest ih =>
      have hg := hgate g
      have hpos : 1 ≤ (Boolean.encGate g).length := by
        enc_len [Boolean.encGate, Circuit.encGate]
      rw [List.map_cons, encList_cons, encList_cons]
      have h1 :
          (delimit (Circuit.encGate Unbounded.encExtOp (deMorganToUnboundedXor g.1, g.2))).length =
          2 * (Circuit.encGate Unbounded.encExtOp (deMorganToUnboundedXor g.1, g.2)).length + 1 :=
        length_delimit _
      have h2 : (delimit (Boolean.encGate g)).length = 2 * (Boolean.encGate g).length + 1 :=
        length_delimit _
      simp only [List.length_append, h1, h2]
      omega
  rcases x with ⟨n, circ, inp⟩
  have hl := hlist circ.code.1
  change (encProd (encProd encUnary (Circuit.encCode Unbounded.encExtOp)) encBits
    ((n, (circ.mapOp deMorganToUnboundedXor).code), List.ofFn inp)).length ≤ _
  rw [Circuit.code_mapOp, encCircuitValue_apply]
  simp only [Circuit.encCode, Boolean.encCode, length_encProd]
  dsimp only [Boolean.encGate] at hl
  omega

/-- **De Morgan circuit evaluation in `O(√(g log g) + log |enc|)` space** (following
[Shalunov2025]): every canonical fan-in-2 De Morgan circuit of size `g`
(`Cslib.Complexity.CircuitValue`) can be evaluated deterministically on a native `MultiTapeTM` in
space `O(√(g · (⌊log₂ g⌋ + 1)) + ⌊log₂ |enc(c, x)|⌋ + 1)`. -/
theorem computableInSpace_eval_circuitValue :
    ∃ time c, ComputableInTimeAndSpace
      (fun x : CircuitValueInstance =>
        x.circuit.eval Boolean.interpretation x.input 0)
      encCircuitValue encBool time
      (fun x => c * (Nat.sqrt (x.circuit.size * (Nat.log2 x.circuit.size + 1)) +
        Nat.log2 (encCircuitValue x).length + 1)) := by
  obtain ⟨tf, cf, hf⟩ := computableInLogSpace_embedDeMorganInstance
  obtain ⟨tg, cg, hg⟩ := computableInSpace_eval_unboundedXorCircuit
  obtain ⟨cc, hcomp⟩ := hf.comp_space hg
  have hfn : (fun x : CircuitValueInstance =>
        x.circuit.eval Boolean.interpretation x.input 0) =
      (fun x : UnboundedXorCircuitValueInstance =>
        x.circuit.eval (Unbounded.extInterpretation (modGate 2)) x.input 0) ∘
        embedDeMorganInstance :=
    funext fun x => (embedDeMorganInstance_eval x).symm
  rw [hfn]
  refine ⟨_, cc * (cf + 7 * cg + 20), hcomp.mono (fun _ => le_rfl) fun x => ?_⟩
  have hlen := length_embedDeMorganInstance_le x
  set L := (encCircuitValue x).length
  set M := (encUnboundedXorCircuitValue (embedDeMorganInstance x)).length
  have hlogM : Nat.log2 M ≤ Nat.log2 L + 6 := by
    have hL : L < 2 ^ (Nat.log2 L + 1) := Nat.lt_log2_self
    have hMlt : M < 2 ^ (Nat.log2 L + 7) := by
      have hpow : 2 ^ (Nat.log2 L + 7) = 2 ^ (Nat.log2 L + 1) * 2 ^ 6 := by
        rw [← pow_add]
      omega
    rcases Nat.eq_zero_or_pos M with hM | hM
    · simp [hM]
    · exact Nat.le_of_lt_succ ((Nat.log2_lt hM.ne').mpr hMlt)
  have hencL : (encNat (L + 1)).length ≤ Nat.log2 L + 2 :=
    length_encNat_le_log2_add_two le_rfl
  have hencM : (encNat (M + 1)).length ≤ Nat.log2 L + 8 :=
    (length_encNat_le_log2_add_two le_rfl).trans (by omega)
  have hsz : (embedDeMorganInstance x).circuit.size = x.circuit.size := rfl
  rw [hsz, Nat.mul_assoc]
  refine Nat.mul_le_mul_left cc ?_
  set R := Nat.sqrt (x.circuit.size * (Nat.log2 x.circuit.size + 1))
  nlinarith

/-- **Class-level `DSPACE(√(L log L))` upper bound on canonical De Morgan `CircuitValue`**
(following [Shalunov2025]):
`CircuitValue ∈ DSPACE encCircuitValue (fun L => Nat.sqrt (L * (Nat.log2 L + 1)))`. -/
theorem circuitValue_mem_DSPACE_sqrt :
    CircuitValue ∈ DSPACE encCircuitValue (fun L => Nat.sqrt (L * (Nat.log2 L + 1))) := by
  obtain ⟨time, c, k, Q, hfin, tm, htm⟩ := computableInSpace_eval_circuitValue
  refine mem_DSPACE_iff.mpr ⟨3 * c, 3 * c, time, k, Q, hfin, tm, fun x => ?_⟩
  have hx := htm x
  have hout : indicator CircuitValue x = x.circuit.eval Boolean.interpretation x.input 0 := by
    by_cases h : x ∈ CircuitValue
    · simp only [indicator, h, ↓reduceIte]
      exact (mem_CircuitValue.mp h).symm
    · simp only [indicator, h, ↓reduceIte]
      cases hv : x.circuit.eval Boolean.interpretation x.input 0
      · rfl
      · exact absurd (mem_CircuitValue.mpr hv) h
  refine ⟨by rw [hout]; exact hx.1, hx.2.1, hx.2.2.mono ?_⟩
  set L := (encCircuitValue x).length
  have hg_le : x.circuit.size ≤ L := by
    have h1 :
        x.circuit.size ≤ (encProd encUnary Boolean.encCode (x.arity, x.circuit.code)).length :=
      Circuit.size_le_length_encCircuit (σ := Boolean.signature) (m := 1) Boolean.encOp
        ⟨x.arity, x.circuit⟩
    dsimp only [L]
    rw [encCircuitValue_apply, length_encProd]
    dsimp only
    omega
  exact mul_sqrt_add_log2_le c hg_le

end Cslib.Complexity.UnboundedCircuitSpace
