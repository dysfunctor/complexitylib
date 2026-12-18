/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Constructible
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Problems.MissingString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Decode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Machine
public import CslibFrontier.Foundations.Data.BitString.Counter
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import Mathlib.Order.Filter.AtTopBot.Basic

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LogClock
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedComplexity
import CslibFrontier.Foundations.Data.Nat.RecursionTree
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Native `i.o.` time hierarchy theorem with `n + α(n)` advice via local `Missing-String`

This module formalizes the deterministic time hierarchy theorem with `n + α(n)` bits of advice
from [Vyas and Williams][VyasWilliams2023] (ITCS 2023, LIPIcs vol. 251, pp. 99:1–99:26) on
canonical `Turing.MultiTapeTM`, `DTIME`, and slice-inhabited `InfinitelyOften` models:

1. **Deterministic time with exact advice length (`Cslib.Complexity.DTIMEWithAdvice`)**:
   a bit language `L` lies in `DTIMEWithAdvice t length` when there exist an arbitrary advice
   family `advice : ℕ → List Bool` of exact length `length n` and a finite-state binary
   `Turing.MultiTapeTM` deciding `L` on the input-first advice-paired encoding
   `encWithAdvice advice x = encProd encBits encBits (x, advice x.length)` (`delimit x ++ advice
   x.length`) within input-length clock `c₁ * t x.length + c₂`. Placing framed `x` before `advice`
   ensures that a `t(n)`-time sequential machine (`n ≤ t n`) can read `x` in `O(n)` steps without
   scanning past the delimiter of `delimit x`, even when `length n ≫ t n`, yielding
   `DTIME encBits t ⊆ DTIMEWithAdvice t length` unconditionally for every `length : ℕ → ℕ`.
   (Compare `Classes.Advice.PWithAdvice` in `CslibFrontier.Computability.Complexity.Classes.Advice`,
   which pairs advice first as `encProd encBits encBits (advice x.length, x)` and clocks polynomial
   time in the combined pair length.)
2. **Dyadic-block local `Missing-String` diagonal (`Cslib.Complexity.adviceTimeDiagonal`)**:
   on input `x` of length `n`, with `r = dyadicBlockExp (α n) (β n) = ⌊log₂(α n + β n + 2)⌋ + 2`,
   splits `x = g ++ posBits` into block prefix `g` (length `n - r`) and block offset `posBits`
   (length `r`). All `2 ^ (r + α n + β n + 1)` candidate `(advice_tail, desc_code)` pairs assigned
   to block `g` are eliminated over the `2 ^ r` steps of block `g` by the greedy minority-bit
   halving loop of `MissingString.greedyMinorityRun`, using
   `Turing.MultiTapeTM.Universal.computableInO_universal_nlogn` for each candidate simulation.
3. **Exact geometric streaming runtime (`Cslib.Complexity.exists_computableInO_adviceTimeDiagonal`,
   `Cslib.Complexity.exists_adviceTimeDiagonal_mem_DTIME`)**:
   compiling each round as a single linear streaming map (`streamFold_pair_sum`) plus streaming
   minority count and filter, and summing over the `2 ^ r` halving rounds via
   `ComputableInTimeAndSpace.iterate_unary_stream_sum`, keeps the total number of universal
   simulations strictly linear in `2 ^ (r + α n + β n + 1) ≤ 8 * (α n + β n + 2) * 2 ^ (α n + β n)`
   and the dependence on `n` strictly linear.
4. **Infinitely-often diagonalization
   (`Cslib.Complexity.adviceTimeDiagonal_notMem_infinitelyOften_DTIMEWithAdvice`,
   `Cslib.Complexity.exists_DTIME_not_subset_infinitelyOften_DTIMEWithAdvice`)**:
   at every sufficiently large length `n`, every machine of description length `≤ β n` running in
   time `≤ J n` with any `(n + α n)`-bit advice string disagrees with `adviceTimeDiagonal J α β`
   on some `n`-bit input in its assigned dyadic block.

## Scope note

This module formalizes the **unrelativized (`A = ∅`)** case of the [Vyas and
Williams][VyasWilliams2023] advice time hierarchy on native `Turing.MultiTapeTM` (without an oracle
tape; their conference theorem is stated relativized to every oracle `A`). The input-first pairing
`encWithAdvice` matches a separate advice-tape model in the standard regime `n ≤ t n`; for sublinear
`t n = o(n)`, a sequential TM cannot scan past `delimit x` to read the appended advice string.

Like `Hierarchy.TimePolylog`, the native `MultiTapeTM` universal interpreter charges an explicit
absolute polynomial factor `(β n + 1) ^ k` in description length (and `(α n + β n + 2) ^ k` in
per-candidate bit-width `r + α n + β n + 1`), rather than the idealized RAM `O(1)`-word overhead
of the conference statement. For slowly unbounded `β` and `α(n) = O(log n)`, all polynomial factors
in `α + β` are polylogarithmic.

## Main definitions

* `Cslib.Complexity.encWithAdvice`: input encoding pairing `x` with `advice x.length`.
* `Cslib.Complexity.DTIMEWithAdvice`: deterministic time `t(n)` with `length(n)` bits of advice.
* `Cslib.Complexity.adviceTimeDiagonal`: dyadic-block local `Missing-String` diagonal function.

## Main results

* `Cslib.Complexity.DTIME_subset_DTIMEWithAdvice`,
  `Cslib.Complexity.DTIMEWithAdvice_zero_eq_DTIME`: basic `DTIMEWithAdvice` properties.
* `Cslib.Complexity.exists_adviceTimeDiagonal_mem_DTIME`: native `MultiTapeTM` upper bound.
* `Cslib.Complexity.adviceTimeDiagonal_notMem_infinitelyOften_DTIMEWithAdvice`: `i.o.` separation.
* `Cslib.Complexity.exists_DTIME_not_subset_infinitelyOften_DTIMEWithAdvice`: general `i.o.`
  time hierarchy theorem with `n + α(n)` advice ([Vyas and Williams][VyasWilliams2023]).

## References

* [N. Vyas, R. R. Williams, *On Oracles and Algorithmic Methods for Proving Lower Bounds*,
  ITCS 2023, LIPIcs vol. 251, pp. 99:1–99:26][VyasWilliams2023]
-/

public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Filter
open Cslib.Complexity.MissingString

/-! ### 1. Deterministic time with exact advice length (`DTIMEWithAdvice`) -/

/-- Input-first advice-paired binary encoding
`x ↦ encProd encBits encBits (x, advice x.length) = delimit x ++ advice x.length`.
Framing `x` first guarantees that a sequential `MultiTapeTM` clocked at `O(t |x|)` can read `x` in
`O(|x|)` steps without traversing arbitrarily long advice strings. -/
@[expose] def encWithAdvice (advice : ℕ → List Bool) : List Bool ↪ List Bool :=
  ⟨fun x => encProd encBits encBits (x, advice x.length),
    fun _ _ h => congrArg Prod.fst ((encProd encBits encBits).injective h)⟩

/-- Deterministic time `O(t n)` on bit languages with an arbitrary advice string of exact length
`length n` at input length `n`. The machine reads `encWithAdvice advice x` (framed `x` followed by
`advice x.length`) and decides `L` within input-length clock `c₁ * t x.length + c₂` and some
length-dependent workspace `s x.length`. -/
@[expose] def DTIMEWithAdvice (t : ℕ → ℕ) (length : ℕ → ℕ) : Set (Set (List Bool)) :=
  {L | ∃ advice : ℕ → List Bool, (∀ n, (advice n).length = length n) ∧
    ∃ (c₁ c₂ : ℕ) (s : ℕ → ℕ),
      DecidableInTimeAndSpace L (encWithAdvice advice)
        (fun x => c₁ * t x.length + c₂) (fun x => s x.length)}

/-- A zero-work-tape `MultiTapeTM` that extracts `x` from `delimit x ++ rest` in exactly
`2 * x.length + 1` steps and `0` work space, halting at the delimiter of `delimit x` without ever
reading `rest`. -/
private def unframePrefixTM : MultiTapeTM 0 Bool Bool :=
  MultiTapeTM.ofTr false fun q inp _ =>
    match q, inp with
    | false, some true => ⟨.pos, Fin.elim0, none, some true⟩
    | false, _ => ⟨.zero, Fin.elim0, none, none⟩
    | true, some b => ⟨.pos, Fin.elim0, some b, some false⟩
    | true, none => ⟨.zero, Fin.elim0, none, none⟩

private theorem unframePrefixTM_runFrom_loop (input : List Bool) :
    ∀ (x rest : List Bool) (p : Fin (input.length + 2)), 1 ≤ p.val →
      input.drop (p.val - 1) = delimit x ++ rest →
      ∀ (out : List Bool),
      let c := unframePrefixTM.runFrom ⟨some false, p, Fin.elim0, Fin.elim0, out⟩
        (2 * x.length + 1)
      c.Halted ∧ c.output = out ++ x := by
  intro x
  induction x with
  | nil =>
    intro rest p hp hdrop out
    have hlt : p.val - 1 < input.length := by
      have hlen := congrArg List.length hdrop
      simp only [List.length_drop, delimit_nil, List.singleton_append, List.length_cons] at hlen
      omega
    have hget : input[p.val - 1]'hlt = false := by
      have h0 : (input.drop (p.val - 1))[0]? = some false := by
        rw [hdrop]; simp [delimit_nil]
      rw [List.getElem?_drop, add_zero, List.getElem?_eq_getElem hlt] at h0
      exact Option.some.inj h0
    have hsym : (⟨some false, p, Fin.elim0, Fin.elim0, out⟩ :
        Cfg 0 Bool Bool input).inputSymbol = some false := by
      rw [inputSymbolInner (p.val - 1) (by dsimp only; omega) hlt, hget]
    have hstep : unframePrefixTM.step ⟨some false, p, Fin.elim0, Fin.elim0, out⟩ =
        ⟨none, p, Fin.elim0, Fin.elim0, out⟩ := by
      rw [MultiTapeTM.step_of_state rfl, hsym]
      refine Cfg.ext_zero_tapes (by simp [unframePrefixTM, Action.apply]) ?_ ?_
      · simp [unframePrefixTM, Action.apply]
      · simp [unframePrefixTM, Action.apply]
    change (unframePrefixTM.step^[2 * 0 + 1] ⟨some false, p, Fin.elim0, Fin.elim0, out⟩).Halted ∧
      (unframePrefixTM.step^[2 * 0 + 1] ⟨some false, p, Fin.elim0, Fin.elim0, out⟩).output =
        out ++ []
    simp only [mul_zero, zero_add, Function.iterate_one, hstep, Cfg.Halted, List.append_nil,
      and_self]
  | cons b xs ih =>
    intro rest p hp hdrop out
    have hlt0 : p.val - 1 < input.length := by
      have hlen := congrArg List.length hdrop
      simp only [List.length_drop, delimit_cons, List.cons_append, List.length_cons] at hlen; omega
    have hlt1 : p.val < input.length := by
      have hlen := congrArg List.length hdrop
      simp only [List.length_drop, delimit_cons, List.cons_append, List.length_cons] at hlen; omega
    have hget0 : input[p.val - 1]'hlt0 = true := by
      have h0 : (input.drop (p.val - 1))[0]? = some true := by rw [hdrop]; simp [delimit_cons]
      rw [List.getElem?_drop, add_zero, List.getElem?_eq_getElem hlt0] at h0
      exact Option.some.inj h0
    have hget1 : input[p.val]'hlt1 = b := by
      have h1 : (input.drop (p.val - 1))[1]? = some b := by rw [hdrop]; simp [delimit_cons]
      rw [List.getElem?_drop, show p.val - 1 + 1 = p.val by omega,
        List.getElem?_eq_getElem hlt1] at h1
      exact Option.some.inj h1
    let p1 : Fin (input.length + 2) := ⟨p.val + 1, by omega⟩
    let p2 : Fin (input.length + 2) := ⟨p.val + 2, by omega⟩
    have hsym0 : (⟨some false, p, Fin.elim0, Fin.elim0, out⟩ :
        Cfg 0 Bool Bool input).inputSymbol = some true := by
      rw [inputSymbolInner (p.val - 1) (by dsimp only; omega) hlt0, hget0]
    have hstep0 : unframePrefixTM.step ⟨some false, p, Fin.elim0, Fin.elim0, out⟩ =
        ⟨some true, p1, Fin.elim0, Fin.elim0, out⟩ := by
      rw [MultiTapeTM.step_of_state rfl, hsym0]
      refine Cfg.ext_zero_tapes (by simp [unframePrefixTM, Action.apply]) ?_ ?_
      · simp only [unframePrefixTM, MultiTapeTM.tr_ofTr, Action.apply_inputPos]
        exact moveInputPos_pos_of_ne_right p (by omega)
      · simp [unframePrefixTM, Action.apply]
    have hsym1 : (⟨some true, p1, Fin.elim0, Fin.elim0, out⟩ :
        Cfg 0 Bool Bool input).inputSymbol = some b := by
      rw [inputSymbolInner p.val (by dsimp only [p1]; omega) hlt1, hget1]
    have hstep1 : unframePrefixTM.step ⟨some true, p1, Fin.elim0, Fin.elim0, out⟩ =
        ⟨some false, p2, Fin.elim0, Fin.elim0, out ++ [b]⟩ := by
      rw [MultiTapeTM.step_of_state rfl, hsym1]
      refine Cfg.ext_zero_tapes (by simp [unframePrefixTM, Action.apply]) ?_ ?_
      · simp only [unframePrefixTM, MultiTapeTM.tr_ofTr, Action.apply_inputPos]
        exact moveInputPos_pos_of_ne_right p1 (by dsimp only [p1]; omega)
      · simp [unframePrefixTM, Action.apply]
    have hdrop2 : input.drop (p2.val - 1) = delimit xs ++ rest := by
      have h2 : p2.val - 1 = (p.val - 1) + 2 := by dsimp only [p2]; omega
      rw [h2, ← List.drop_drop, hdrop]
      simp [delimit_cons]
    have hsteps : 2 * (b :: xs).length + 1 = (2 * xs.length + 1) + 2 := by
      simp only [List.length_cons]; omega
    have hrun_eq :
        unframePrefixTM.runFrom ⟨some false, p, Fin.elim0, Fin.elim0, out⟩
          (2 * (b :: xs).length + 1) =
        unframePrefixTM.runFrom ⟨some false, p2, Fin.elim0, Fin.elim0, out ++ [b]⟩
          (2 * xs.length + 1) := by
      simp only [MultiTapeTM.runFrom, hsteps, Function.iterate_add_apply, Function.iterate_succ,
        Function.iterate_zero, Function.comp_apply, id_eq, hstep0, hstep1]
    dsimp only
    rw [hrun_eq]
    simpa only [List.append_assoc, List.singleton_append] using
      ih rest p2 (by dsimp only [p2]; omega) hdrop2 (out ++ [b])

/-- Input-first `encWithAdvice advice` allows extracting `x` in `O(|x|)` time and `0` work space,
independent of `(advice x.length).length`. -/
private theorem computableInO_unframePrefix (advice : ℕ → List Bool) :
    ComputableInOWithOutput (fun x : List Bool => x) (encWithAdvice advice) encBits
      (fun x => x.length) (fun x => x.length) := by
  have hcomp : ComputableInTimeAndSpace (fun x : List Bool => x) (encWithAdvice advice) encBits
      (fun x => 2 * x.length + 1) (fun _ => 0) := by
    refine ⟨0, Bool, inferInstance, unframePrefixTM, fun x => ?_⟩
    set input := encWithAdvice advice x
    have hp1 : ((1 : Fin (input.length + 2)) : ℕ) = 1 :=
      Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ input.length))
    have hinit : unframePrefixTM.initCfg input = ⟨some false, 1, Fin.elim0, Fin.elim0, []⟩ :=
      Cfg.ext_zero_tapes rfl rfl rfl
    have hdrop0 : input.drop (((1 : Fin (input.length + 2)) : ℕ) - 1) =
        delimit x ++ advice x.length := by
      rw [hp1]; simp [input, encWithAdvice, encProd_apply]
    have hrun :
        (unframePrefixTM.runFrom (unframePrefixTM.initCfg input) (2 * x.length + 1)).Halted ∧
        (unframePrefixTM.runFrom (unframePrefixTM.initCfg input) (2 * x.length + 1)).output =
          x := by
      rw [hinit]
      simpa only [List.nil_append] using
        unframePrefixTM_runFrom_loop input x (advice x.length) 1 (by omega) hdrop0 []
    rw [MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath]
    let path := MultiTapeNTM.RunPath.ofDeterministic unframePrefixTM (unframePrefixTM.initCfg input)
      (2 * x.length + 1)
    refine ⟨path, rfl, ?_, ?_, le_rfl, ?_⟩
    · rw [MultiTapeTM.runPath_last_eq_runFrom]
      exact hrun.1
    · change path.last.output = encBits x
      rw [MultiTapeTM.runPath_last_eq_runFrom, encBits_apply]
      exact hrun.2
    · simp [path, MultiTapeNTM.RunPath.space]
  refine .of_bounds hcomp 4 (fun x => by omega) (fun _ => by omega)
    (fun x => by enc_len)

/-- **Unconditional advice-ignoring inclusion**: any deterministic time-`t` language
(`∀ n, n ≤ t n`) lies in `DTIMEWithAdvice t length` for **every** advice length function
`length : ℕ → ℕ` (including super-time advice such as `length n = n ^ 2` or `2 ^ n`), because
input-first framing lets the machine extract `x` in `O(|x|)` steps without scanning past
`delimit x`. -/
theorem DTIME_subset_DTIMEWithAdvice {t length : ℕ → ℕ} (ht : ∀ n, n ≤ t n) :
    DTIME encBits t ⊆ DTIMEWithAdvice t length := by
  rintro L hL
  let adv : ℕ → List Bool := fun n => List.replicate (length n) false
  have hind := computableInO_indicator_of_mem_DTIME hL
  obtain ⟨C, hC, -⟩ := hind.comp (computableInO_unframePrefix adv)
  refine ⟨adv, fun _ => List.length_replicate, 2 * C, 2 * C, fun n => C * (n + t n + 1),
    decidableInTimeAndSpace_iff.mpr ⟨indicator L, hC.mono (fun x => ?_) fun _ => le_rfl,
      indicator_eq_iff.mp rfl⟩⟩
  have := ht x.length
  simp only [encBits_apply]
  nlinarith

/-- Zero advice recovers `DTIME encBits t` whenever `t` is at least linear (`∀ n, n ≤ t n`). -/
theorem DTIMEWithAdvice_zero_eq_DTIME {t : ℕ → ℕ} (ht : ∀ n, n ≤ t n) :
    DTIMEWithAdvice t (fun _ => 0) = DTIME encBits t := by
  ext L
  constructor
  · rintro ⟨advice, hlen, c₁, c₂, s, hdec⟩
    obtain ⟨g, hg, hgL⟩ := decidableInTimeAndSpace_iff.mp hdec
    have hpre : ComputableInOWithOutput (fun x : List Bool => x) encBits (encWithAdvice advice)
        (fun x => x.length) (fun x => x.length) := by
      have hp : ComputableInOWithOutput (fun x : List Bool => (x, ([] : List Bool)))
          encBits (encProd encBits encBits) (fun x => x.length) (fun x => x.length) :=
        ((ComputableInOWithOutput.id' (encMid := encBits)).prod
          (ComputableInOWithOutput.const ([] : List Bool))).mono 2
          (fun _ => by enc_len)
          (fun _ => by enc_len)
      exact hp.of_enc_eq fun x => by
        have hempty : advice x.length = [] := List.length_eq_zero_iff.mp (hlen x.length)
        simp [encWithAdvice, hempty]
    have hgO : ComputableInOWithOutput g (encWithAdvice advice) encBool
        (fun x => t x.length) (fun x => s x.length) :=
      .of_bounds hg (c₁ + c₂ + 1) (fun x => by nlinarith)
        (fun x => (Nat.le_mul_of_pos_left _ (by omega)).trans
          (Nat.mul_le_mul_left _ (Nat.le_succ _)))
        (fun x => by simp only [encBool_apply, List.length_singleton]; nlinarith)
    obtain ⟨C, hC, -⟩ := hgO.comp hpre
    refine mem_DTIME_iff_exists_space.mpr ⟨2 * C, 2 * C, fun n => C * (n + s n + 1),
      decidableInTimeAndSpace_iff.mpr ⟨g, hC.mono (fun x => ?_) fun _ => le_rfl, hgL⟩⟩
    have := ht x.length
    simp only [encBits_apply]
    nlinarith
  · exact fun hL => DTIME_subset_DTIMEWithAdvice ht hL

/-! ### 2. Fixed-width padded description encoding and shared arithmetic helpers -/

namespace AdviceTime

/-- Encode a bit string `d` of length `≤ β` as a bit string of exact length `β + 1`:
`List.replicate (β - d.length) false ++ [true] ++ d`. -/
private def encodePaddedDesc (β : ℕ) (d : List Bool) : List Bool :=
  List.replicate (β - d.length) false ++ [true] ++ d

/-- Decode a padded description by dropping all leading `false`s and the single delimiter `true`. -/
@[expose] def decodePaddedDesc (bs : List Bool) : List Bool :=
  (bs.dropWhile (! ·)).tail

private theorem length_encodePaddedDesc {β : ℕ} {d : List Bool} (hd : d.length ≤ β) :
    (encodePaddedDesc β d).length = β + 1 := by
  simp only [encodePaddedDesc, List.length_append, List.length_replicate, List.length_singleton]
  omega

private theorem decodePaddedDesc_encodePaddedDesc (β : ℕ) (d : List Bool) :
    decodePaddedDesc (encodePaddedDesc β d) = d := by
  unfold decodePaddedDesc encodePaddedDesc
  induction (β - d.length) with
  | zero => simp
  | succ k ih => simpa only [List.replicate_succ, List.cons_append, List.dropWhile_cons,
      Bool.not_false, ↓reduceIte] using ih

private theorem length_decodePaddedDesc_le (bs : List Bool) :
    (decodePaddedDesc bs).length ≤ bs.length := by
  unfold decodePaddedDesc
  have h1 : ((bs.dropWhile (! ·)).tail).length ≤ (bs.dropWhile (! ·)).length := by
    simp only [List.length_tail]; omega
  exact h1.trans (List.IsSuffix.length_le (List.dropWhile_suffix _))

private def decodePaddedDescT : Transducer Bool Bool where
  q₀ := false
  step q b := if q then (true, [b]) else (b, [])
  final _ := []
  length_step_le q b := by cases q <;> simp
  length_final_le _ := by simp

private theorem decodePaddedDescT_run_true (bs : List Bool) :
    decodePaddedDescT.run true bs = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih => rw [Transducer.run_cons]; simpa [decodePaddedDescT] using ih

private theorem decodePaddedDescT_run_false (bs : List Bool) :
    decodePaddedDescT.run false bs = decodePaddedDesc bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    rw [Transducer.run_cons]
    cases b
    · simpa [decodePaddedDescT, decodePaddedDesc] using ih
    · simpa [decodePaddedDescT, decodePaddedDesc] using decodePaddedDescT_run_true rest

/-- `decodePaddedDesc` is computable in linear time and space on `MultiTapeTM`. -/
private theorem computableInDegree_decodePaddedDesc :
    ComputableInDegree decodePaddedDesc encBits encBits 1 1 :=
  ComputableInDegree.of_transducer decodePaddedDescT fun bs => by
    rw [show decodePaddedDescT.q₀ = false from rfl, decodePaddedDescT_run_false]
    rfl

private theorem length_encList_bits_le_listMax (L : List (List Bool)) :
    (encList encBits L).length ≤ L.length * (2 * listMax List.length L + 2) := by
  induction L with
  | nil => simp [encList_nil]
  | cons u rest ih =>
    rw [encList_cons, List.length_append, length_delimit, encBits_apply, List.length_cons,
      Nat.add_mul, one_mul]
    have hu : u.length ≤ listMax List.length (u :: rest) := le_listMax (List.mem_cons_self ..)
    have hr : listMax List.length rest ≤ listMax List.length (u :: rest) :=
      listMax_le fun v hv => le_listMax (List.mem_cons_of_mem _ hv)
    have hmul : rest.length * (2 * listMax List.length rest + 2) ≤
        rest.length * (2 * listMax List.length (u :: rest) + 2) :=
      Nat.mul_le_mul_left rest.length (by omega)
    have ih' : (encList encBits rest).length ≤
        rest.length * (2 * listMax List.length (u :: rest) + 2) := ih.trans hmul
    omega

private theorem computableInO_unary_add :
    ComputableInOWithOutput (fun p : ℕ × ℕ => p.1 + p.2) (encProd encUnary encUnary) encUnary
      (fun p => p.1 + p.2) (fun p => p.1 + p.2) :=
  ((ComputableInDegree.fst encUnary encUnary).unaryAdd
    (ComputableInDegree.snd encUnary encUnary) le_rfl le_rfl).inO_one.mono 4
    (fun p => by enc_len)
    (fun p => by enc_len)

/-! ### 3. Generic linear-in-length streaming map and unary iteration -/

private theorem streamEmit_const_map {π α β : Type*} {encB : β ↪ List Bool}
    (f : π × α → β) (p : π) (L : List α) :
    streamEmit (fun q : π × α => q.1) (fun q => encList encB [f q]) p L =
      encList encB (L.map fun a => f (p, a)) := by
  induction L with
  | nil => simp [streamEmit, encList_nil]
  | cons a rest ih =>
    dsimp only [streamEmit]
    rw [ih, List.map_cons, encList_cons, encList_cons, encList_nil, List.append_nil]

private theorem streamMap_step_bound {c1 ce cn pLen aLen v X : ℕ}
    (hp : pLen + 1 ≤ X) (hv : v + aLen + pLen + 1 ≤ X) :
    cn * (2 * pLen + 1 + aLen + 1) + c1 * (ce * (v + 1) + 1) + pLen + pLen + aLen + 1 ≤
      (c1 * (ce + 1) + 4 * cn + 8) * X := by
  have h1 : c1 * (ce * (v + 1) + 1) ≤ c1 * (ce + 1) * X := by
    have hle : ce * (v + 1) + 1 ≤ (ce + 1) * X := by
      have hmul := Nat.mul_le_mul_left ce (by omega : v + 1 ≤ X)
      rw [Nat.add_mul, one_mul]; omega
    exact (Nat.mul_le_mul_left c1 hle).trans_eq (by ring)
  have h2 : cn * (2 * pLen + 1 + aLen + 1) ≤ 4 * cn * X :=
    (Nat.mul_le_mul_left cn (by omega : 2 * pLen + 1 + aLen + 1 ≤ 4 * X)).trans_eq (by ring)
  have hK : (c1 * (ce + 1) + 4 * cn + 8) * X = c1 * (ce + 1) * X + 4 * cn * X + 8 * X := by ring
  omega

private theorem length_encList_map_le {π α β : Type}
    {encP : π ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : π × α → β} {Sf : π × α → ℕ} {ce : ℕ}
    (he_len : ∀ q : π × α, (encList encB [f q]).length ≤ ce * (Sf q + 1))
    (p : π) (L : List α) :
    (encList encB (L.map fun a => f (p, a))).length ≤
      ce * (L.length + 1) * ((encP p).length +
        listMax (fun a => Sf (p, a) + (encA a).length) L + 1) := by
  have haux : ∀ L : List α,
      (encList encB (L.map fun a => f (p, a))).length ≤
        L.length * (ce * ((encP p).length +
          listMax (fun a => Sf (p, a) + (encA a).length) L + 1)) := by
    intro L
    induction L with
    | nil => simp [encList_nil]
    | cons a rest ih =>
      rw [List.map_cons, encList_cons, List.length_append]
      have ha : (delimit (encB (f (p, a)))).length ≤ ce * (Sf (p, a) + 1) := by
        simpa only [encList_cons, encList_nil, List.append_nil] using he_len (p, a)
      have hma : Sf (p, a) + (encA a).length ≤
          listMax (fun x => Sf (p, x) + (encA x).length) (a :: rest) :=
        le_listMax (f := fun x => Sf (p, x) + (encA x).length) (List.mem_cons_self ..)
      have hmr : listMax (fun x => Sf (p, x) + (encA x).length) rest ≤
          listMax (fun x => Sf (p, x) + (encA x).length) (a :: rest) :=
        listMax_le fun x hx =>
          le_listMax (f := fun x => Sf (p, x) + (encA x).length) (List.mem_cons_of_mem _ hx)
      have ha' := ha.trans (Nat.mul_le_mul_left ce (by omega : Sf (p, a) + 1 ≤
        (encP p).length + listMax (fun x => Sf (p, x) + (encA x).length) (a :: rest) + 1))
      have ih' := ih.trans (Nat.mul_le_mul_left rest.length (Nat.mul_le_mul_left ce (by omega :
        (encP p).length + listMax (fun x => Sf (p, x) + (encA x).length) rest + 1 ≤
        (encP p).length + listMax (fun x => Sf (p, x) + (encA x).length) (a :: rest) + 1)))
      rw [List.length_cons, Nat.succ_mul]; omega
  have h1 : (encList encB (L.map fun a => f (p, a))).length ≤ ce * L.length * ((encP p).length +
      listMax (fun a => Sf (p, a) + (encA a).length) L + 1) := (haux L).trans_eq (by ring)
  exact h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left ce (Nat.le_succ _)))

private theorem streamMap_outer_bound {c K cf ce E L X body : ℕ}
    (hinner : body ≤ (K + 2 * cf + 8) * (E + (L + 1) * X + 1)) :
    c * body ≤ (c * (K + 2 * cf + 8) + ce + 1) * (E + (L + 1) * X + 1) :=
  calc c * body ≤ c * ((K + 2 * cf + 8) * (E + (L + 1) * X + 1)) := Nat.mul_le_mul_left c hinner
    _ = (c * (K + 2 * cf + 8)) * (E + (L + 1) * X + 1) := by ring
    _ ≤ (c * (K + 2 * cf + 8) + ce + 1) * (E + (L + 1) * X + 1) :=
      Nat.mul_le_mul_right _ (by omega)

/-- Single-pass linear-in-length streaming `List.map` with a `ComputableInOWithOutput` callback. -/
private theorem computableInO_streamMapWith_inO {π α β : Type}
    {encP : π ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : π × α → β} {Tf Sf : π × α → ℕ}
    (hf : ComputableInOWithOutput f (encProd encP encA) encB Tf Sf) :
    ComputableInOWithOutput (fun q : π × List α => q.2.map fun a => f (q.1, a))
      (encProd encP (encList encA)) (encList encB)
      (fun q => (encProd encP (encList encA) q).length +
        (q.2.length + 1) * ((encP q.1).length +
          listMax (fun a => Tf (q.1, a) + (encA a).length) q.2 + 1))
      (fun q => (encProd encP (encList encA) q).length +
        (q.2.length + 1) * ((encP q.1).length +
          listMax (fun a => Sf (q.1, a) + (encA a).length) q.2 + 1)) := by
  have hsingle : ComputableInOWithOutput (fun q : π × α => [f q]) (encProd encP encA) (encList encB)
      Tf Sf :=
    ((ComputableInOWithOutput.of_linear
        (ComputableInDegree.of_delimit (encIn := encB) (encMid := encList encB)
          (f := fun b => [b])
          fun b => by rw [encList_cons, encList_nil, List.append_nil])).comp_linear hf).of_enc_eq
      (g := fun q => [f q]) fun _ => rfl
  obtain ⟨ce, hce_comp, he_len⟩ := hsingle
  obtain ⟨c1, -, k1, S1, hfin1, tm1, htm1⟩ := Internal.NormalForm.exactBounds hce_comp
  obtain ⟨cn, hn_tidy⟩ := Internal.NormalForm.linear (PairEncoding.fst (enc₁ := encP) (enc₂ := encA)
    (enc := encProd encP encA))
  obtain ⟨cf, hf_fin⟩ := computableInTimeAndSpace_of_const (encIn := encP) (encOut := encUnit) ()
  let lMax : π × List α → ℕ :=
    fun q => (encP q.1).length + listMax (fun a => (encA a).length) q.2
  let K : ℕ := c1 * (ce + 1) + 4 * cn + 8
  obtain ⟨c, hc⟩ := ComputableInTimeAndSpace.streamFold_pair_sum
    (g := fun q : π × List α => q.2.map fun a => f (q.1, a))
    (encIn := encProd encP (encList encA)) (encOut := encList encB)
    (encE := encList encB) (encF := encUnit)
    frameValueReader
    (fun a => delimit (encA a)) (fun a => delimit_ne_nil (encA a))
    (fun a rest => read_frameValueReader (encA a) rest)
    Prod.fst Prod.snd (fun q => by rw [encProd_apply]; rfl)
    (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace hn_tidy)
    (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace ⟨k1, S1, hfin1, tm1, htm1⟩)
    hf_fin
    (fun q => by
      simp only [encUnit_apply, List.append_nil]
      exact (streamEmit_const_map f q.1 q.2).symm)
    (roundCost := fun q _ => K * ((encP q.1).length +
      listMax (fun a => Tf (q.1, a) + (encA a).length) q.2 + 1))
    (sMax := fun q => K * ((encP q.1).length +
      listMax (fun a => Sf (q.1, a) + (encA a).length) q.2 + 1))
    (lMax := lMax)
    (fun q j hj => by
      rw [streamState_const, streamState_const]
      have hmaxT := le_listMax (f := fun a => Tf (q.1, a) + (encA a).length) (List.getElem_mem hj)
      have hpair : (encProd encP encA (q.1, q.2[j])).length =
          2 * (encP q.1).length + 1 + (encA q.2[j]).length := by simp only [length_encProd]
      rw [hpair]
      exact streamMap_step_bound (pLen := (encP q.1).length) (aLen := (encA q.2[j]).length)
        (v := Tf (q.1, q.2[j]))
        (X := (encP q.1).length + listMax (fun a => Tf (q.1, a) + (encA a).length) q.2 + 1)
        (by omega) (by omega))
    (fun q j hj => by
      rw [streamState_const]
      have hmaxS := le_listMax (f := fun a => Sf (q.1, a) + (encA a).length) (List.getElem_mem hj)
      have hpair : (encProd encP encA (q.1, q.2[j])).length =
          2 * (encP q.1).length + 1 + (encA q.2[j]).length := by simp only [length_encProd]
      rw [hpair]
      have hst := streamMap_step_bound (c1 := c1) (ce := ce) (cn := cn)
        (pLen := (encP q.1).length) (aLen := (encA q.2[j]).length) (v := Sf (q.1, q.2[j]))
        (X := (encP q.1).length + listMax (fun a => Sf (q.1, a) + (encA a).length) q.2 + 1)
        (by omega) (by omega)
      dsimp only [K]; omega)
    (fun q j _ => by rw [streamState_const]; exact Nat.le_add_right _ _)
    (fun q j hj => (le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj)).trans
      (Nat.le_add_left _ _))
  have hlmax_le (G : π × α → ℕ) (q : π × List α) :
      lMax q + 1 ≤ (q.2.length + 1) * ((encP q.1).length +
        listMax (fun a => G (q.1, a) + (encA a).length) q.2 + 1) := by
    have h1 : listMax (fun a => (encA a).length) q.2 ≤
        listMax (fun a => G (q.1, a) + (encA a).length) q.2 :=
      listMax_le fun a ha =>
        (Nat.le_add_left _ _).trans (le_listMax (f := fun a => G (q.1, a) + (encA a).length) ha)
    exact (by dsimp only [lMax]; omega : lMax q + 1 ≤ _).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  refine ComputableInOWithOutput.of_bounds hc (c * (K + 2 * cf + 8) + ce + 1)
    (fun q => ?_) (fun q => ?_) (fun q => ?_)
  · set X := (encP q.1).length + listMax (fun a => Tf (q.1, a) + (encA a).length) q.2 + 1
    have hsum : ∑ _j ∈ Finset.range q.2.length, K * X = q.2.length * (K * X) := by simp
    have hlmax : lMax q + 1 ≤ (q.2.length + 1) * X := hlmax_le Tf q
    have hqX : q.2.length * (K * X) ≤ K * ((q.2.length + 1) * X) :=
      (by ring : q.2.length * (K * X) = K * (q.2.length * X)).trans_le
        (Nat.mul_le_mul_left K (Nat.mul_le_mul_right X (Nat.le_succ _)))
    rw [hsum]
    refine streamMap_outer_bound ?_
    clear * - hlmax hqX; nlinarith
  · set X := (encP q.1).length + listMax (fun a => Sf (q.1, a) + (encA a).length) q.2 + 1
    have hlmax : lMax q + 1 ≤ (q.2.length + 1) * X := hlmax_le Sf q
    have hKX : K * X ≤ K * ((q.2.length + 1) * X) :=
      Nat.mul_le_mul_left K (Nat.le_mul_of_pos_left X (Nat.succ_pos _))
    refine streamMap_outer_bound ?_
    clear * - hlmax hKX; nlinarith
  · calc (encList encB (q.2.map fun a => f (q.1, a))).length
        ≤ ce * ((q.2.length + 1) * ((encP q.1).length +
            listMax (fun a => Sf (q.1, a) + (encA a).length) q.2 + 1)) :=
          (length_encList_map_le he_len q.1 q.2).trans_eq (by ring)
      _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)

/-- Iterating `f : σ → σ` a unary count `n` times from `s`, charging the exact sum of per-step
costs `R (s, n) i` over `i < n`. -/
private theorem computableInO_iterate_unary_sum {σ : Type} {enc : σ ↪ List Bool}
    {f : σ → σ} {tN sN : σ → ℕ}
    (hnext : ComputableInOWithOutput f enc enc tN sN)
    {R : σ × ℕ → ℕ → ℕ} {Q B : σ × ℕ → ℕ}
    (hcost : ∀ x i, i < x.2 → tN (f^[i] x.1) + (enc (f^[i] x.1)).length +
      (enc (f^[i + 1] x.1)).length + 1 ≤ R x i)
    (hspace : ∀ x i, i < x.2 → sN (f^[i] x.1) ≤ Q x)
    (hstate : ∀ x i, i ≤ x.2 → (enc (f^[i] x.1)).length ≤ B x) :
    ComputableInOWithOutput (fun x : σ × ℕ => f^[x.2] x.1) (encProd enc encUnary) enc
      (fun x => (∑ i ∈ Finset.range x.2, R x i) + B x + 1)
      (fun x => Q x + B x + 1) := by
  obtain ⟨cN, hN, -⟩ := hnext
  obtain ⟨cE, hE⟩ := computableInTimeAndSpace_of_const (encIn := enc) (encOut := encBits) []
  have hid : ComputableInOWithOutput (fun s : σ => enc s) enc encBits
      (fun s => (enc s).length) (fun s => (enc s).length) :=
    (ComputableInOWithOutput.id' (encMid := enc)).of_enc_eq fun _ => rfl
  obtain ⟨cF, hF, -⟩ := hid
  obtain ⟨c, hc⟩ := ComputableInTimeAndSpace.iterate_unary_stream_sum
    (f := f) (emit := fun _ => []) (finish := fun s => enc s) hN hE hF
    (R := fun x i => (cN + cE + 4) * R x i)
    (Q := fun x => (cN + cE + 2) * (Q x + 1)) (B := B)
    (fun x i hi => by have hr := hcost x i hi; clear * - hr; nlinarith)
    (fun x i hi => by have hs := hspace x i hi; clear * - hs; nlinarith)
    hstate
  have hfn (x : σ × ℕ) :
      ((List.range x.2).map fun _ => ([] : List Bool)).flatten ++ enc (f^[x.2] x.1) =
        enc (f^[x.2] x.1) := by
    have : ((List.range x.2).map fun _ => ([] : List Bool)).flatten = [] := by simp
    rw [this, List.nil_append]
  have hplain : ComputableInTimeAndSpace (fun x : σ × ℕ => f^[x.2] x.1)
      (encProd enc encUnary) enc
      (fun x => c * (cF * ((enc (f^[x.2] x.1)).length + 1) +
        (∑ i ∈ Finset.range x.2, (cN + cE + 4) * R x i) + B x + 1))
      (fun x => c * (cF * ((enc (f^[x.2] x.1)).length + 1) +
        (cN + cE + 2) * (Q x + 1) + B x + 1)) := by
    obtain ⟨k, State, hfin, tm, htm⟩ := hc
    refine ⟨k, State, hfin, tm, fun x => ?_⟩
    simpa only [encBits_apply, hfn x] using htm x
  refine ComputableInOWithOutput.of_bounds hplain (c * (cF + cN + cE + 8) + 2)
    (fun x => ?_) (fun x => ?_) (fun x => ?_)
  · have hB := hstate x x.2 le_rfl
    rw [← Finset.mul_sum]
    set S := ∑ i ∈ Finset.range x.2, R x i
    have hinner : cF * ((enc (f^[x.2] x.1)).length + 1) + (cN + cE + 4) * S + B x + 1 ≤
        (cF + cN + cE + 8) * (S + B x + 1 + 1) := by clear * - hB; nlinarith
    calc _ ≤ c * ((cF + cN + cE + 8) * (S + B x + 1 + 1)) := Nat.mul_le_mul_left c hinner
      _ = (c * (cF + cN + cE + 8)) * (S + B x + 1 + 1) := by ring
      _ ≤ (c * (cF + cN + cE + 8) + 2) * (S + B x + 1 + 1) := Nat.mul_le_mul_right _ (by omega)
  · have hB := hstate x x.2 le_rfl
    have hinner : cF * ((enc (f^[x.2] x.1)).length + 1) + (cN + cE + 2) * (Q x + 1) + B x + 1 ≤
        (cF + cN + cE + 8) * (Q x + B x + 1 + 1) := by clear * - hB; nlinarith
    calc _ ≤ c * ((cF + cN + cE + 8) * (Q x + B x + 1 + 1)) := Nat.mul_le_mul_left c hinner
      _ = (c * (cF + cN + cE + 8)) * (Q x + B x + 1 + 1) := by ring
      _ ≤ (c * (cF + cN + cE + 8) + 2) * (Q x + B x + 1 + 1) := Nat.mul_le_mul_right _ (by omega)
  · have hB := hstate x x.2 le_rfl
    calc (enc (f^[x.2] x.1)).length ≤ 1 * (Q x + B x + 1 + 1) := by omega
      _ ≤ (c * (cF + cN + cE + 8) + 2) * (Q x + B x + 1 + 1) := Nat.mul_le_mul_right _ (by omega)

/-! ### 4. Candidate enumeration (`allBitStrings`) -/

/-- One doubling step mapping a list of bit strings to all one-bit extensions. -/
private def allBitStringsStep (L : List (List Bool)) : List (List Bool) :=
  L.flatMap fun u => [false :: u, true :: u]

/-- All `2 ^ w` bit strings of length `w`, built by `w` doubling steps from `[[]]`. -/
private def allBitStrings (w : ℕ) : List (List Bool) :=
  allBitStringsStep^[w] [[]]

private theorem allBitStrings_eq_enumList (w : ℕ) :
    allBitStrings w = Cslib.BitString.enumList w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [allBitStrings, Function.iterate_succ_apply', ← allBitStrings, ih]
    rfl

private theorem length_allBitStringsStep (L : List (List Bool)) :
    (allBitStringsStep L).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons u rest ih =>
    simp only [allBitStringsStep, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢; omega

private theorem length_allBitStringsStep_iterate (L : List (List Bool)) (k : ℕ) :
    (allBitStringsStep^[k] L).length = 2 ^ k * L.length := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', length_allBitStringsStep, ih, pow_succ']; ring

private theorem listMax_allBitStringsStep_iterate (L : List (List Bool)) (k : ℕ) :
    listMax List.length (allBitStringsStep^[k] L) ≤ k + listMax List.length L := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine listMax_le fun u hu => ?_
    simp only [allBitStringsStep, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hu
    obtain ⟨v, hv, rfl | rfl⟩ := hu <;>
      have := (le_listMax (f := List.length) hv).trans ih <;> simp <;> omega

private theorem length_allBitStrings (w : ℕ) : (allBitStrings w).length = 2 ^ w := by
  simpa [allBitStrings] using length_allBitStringsStep_iterate [[]] w

private theorem mem_allBitStrings_iff (w : ℕ) (u : List Bool) :
    u ∈ allBitStrings w ↔ u.length = w := by
  induction w generalizing u with
  | zero => simp [allBitStrings]
  | succ w ih =>
    rw [allBitStrings, Function.iterate_succ_apply', ← allBitStrings]
    simp only [allBitStringsStep, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨v, hv, rfl | rfl⟩ <;> simp [(ih v).mp hv]
    · intro hu
      cases u with
      | nil => simp at hu
      | cons b v => refine ⟨v, (ih v).mpr (by simpa using hu), by cases b <;> simp⟩

private theorem sum_two_pow_le (w : ℕ) : ∑ i ∈ Finset.range w, 2 ^ i ≤ 2 ^ w := by
  induction w with
  | zero => simp
  | succ w ih => rw [Finset.sum_range_succ, pow_succ]; omega

private theorem length_encList_allBitStringsStep_le (L : List (List Bool)) :
    (encList encBits (allBitStringsStep L)).length ≤
      4 * (L.length + 1) * (listMax List.length L + 2) := by
  have h1 := length_encList_bits_le_listMax (allBitStringsStep L)
  rw [length_allBitStringsStep] at h1
  have h2 : listMax List.length (allBitStringsStep L) ≤ 1 + listMax List.length L :=
    listMax_allBitStringsStep_iterate L 1
  calc (encList encBits (allBitStringsStep L)).length
      ≤ 2 * L.length * (2 * (listMax List.length L + 2)) :=
        h1.trans (Nat.mul_le_mul_left _ (by omega))
    _ = 4 * L.length * (listMax List.length L + 2) := by ring
    _ ≤ 4 * (L.length + 1) * (listMax List.length L + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.le_succ _))

private theorem exists_computableInO_allBitStringsStep :
    ∃ d0 : ℕ, ComputableInOWithOutput allBitStringsStep (encList encBits) (encList encBits)
      (fun L => (encList encBits L).length +
        (L.length + 1) * (listMax List.length L + 1) ^ (d0 + 2))
      (fun L => (encList encBits L).length +
        (L.length + 1) * (listMax List.length L + 1) ^ (d0 + 2)) := by
  let encPairUnit : List (List Bool) ↪ List Bool :=
    ⟨fun L => encProd encUnit (encList encBits) ((), L), fun _ _ h =>
      congrArg Prod.snd ((encProd encUnit (encList encBits)).injective h)⟩
  have hpre : ComputableInOWithOutput (fun L : List (List Bool) => L) (encList encBits) encPairUnit
      (fun L => (encList encBits L).length) (fun L => (encList encBits L).length) :=
    (((ComputableInOWithOutput.const ()).prod
      (ComputableInOWithOutput.id' (encMid := encList encBits))).mono 2
      (fun _ => by omega) (fun _ => by omega)).of_enc_eq fun _ => rfl
  have hemit : ComputableInPolyTime (fun p : Unit × List Bool => [false :: p.2, true :: p.2])
      (encProd encUnit encBits) (encList encBits) := by
    have hcons (b : Bool) : ComputableInPolyTime (fun p : Unit × List Bool => b :: p.2)
        (encProd encUnit encBits) encBits := by
      have h : ComputableInPolyTime (fun p : Unit × List Bool => [b] ++ p.2)
          (encProd encUnit encBits) encBits := by
        polytime
      exact h
    exact (hcons false).cons' ((hcons true).cons' (ComputableInPolyTime.const []))
  obtain ⟨c0, d0, hsf⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encA := encBits) (encS := encUnit) (encB := encBits) (encIn := encPairUnit)
    (init := fun _ => ()) (elems := id) (fun _ => rfl)
    (next := fun _ => ()) (emit := fun p => [false :: p.2, true :: p.2])
    (g := allBitStringsStep) (by fun_prop) hemit
    (fun L => by
      induction L with
      | nil => simp [allBitStringsStep, streamEmit, encList_nil]
      | cons u rest ih =>
        dsimp only [allBitStringsStep, streamEmit]
        rw [List.flatMap_cons, encList_append]
        exact congrArg (_ ++ ·) ih)
    (lMax := fun L => listMax List.length L) (fun _ _ _ => by simp)
    (fun L j hj => le_listMax (List.getElem_mem hj))
  have hsfO : ComputableInOWithOutput allBitStringsStep encPairUnit (encList encBits)
      (fun L => (encList encBits L).length +
        (L.length + 1) * (listMax List.length L + 1) ^ (d0 + 2))
      (fun L => (encList encBits L).length +
        (L.length + 1) * (listMax List.length L + 1) ^ (d0 + 2)) := by
    refine .of_bounds hsf (4 * c0 + 16) (fun L => ?_) (fun L => ?_) (fun L => ?_)
    · have hp : (encPairUnit L).length = 1 + (encList encBits L).length := by
        change (encProd encUnit (encList encBits) ((), L)).length = 1 + (encList encBits L).length
        simp only [length_encProd, encUnit_apply, List.length_nil, mul_zero, zero_add]
      have hmul : (L.length + 1) * (listMax List.length L + 1) ^ d0 ≤
          (L.length + 1) * (listMax List.length L + 1) ^ (d0 + 2) :=
        Nat.mul_le_mul_left (L.length + 1) (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
      rw [hp]
      set E := (encList encBits L).length
      set M := (L.length + 1) * (listMax List.length L + 1) ^ (d0 + 2)
      calc c0 * (1 + E + (L.length + 1) * (listMax List.length L + 1) ^ d0 + 1)
          ≤ c0 * (2 * (E + M + 1)) := Nat.mul_le_mul_left c0 (by omega)
        _ = (2 * c0) * (E + M + 1) := by ring
        _ ≤ (4 * c0 + 16) * (E + M + 1) := Nat.mul_le_mul_right _ (by omega)
    · have h1 : (listMax List.length L + 1) ^ d0 ≤
          (L.length + 1) * (listMax List.length L + 1) ^ (d0 + 2) :=
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos L.length))
      exact (Nat.mul_le_mul_left c0 (by omega)).trans (Nat.mul_le_mul_right _ (by omega))
    · have hpow2 : listMax List.length L + 2 ≤ 2 * (listMax List.length L + 1) ^ (d0 + 2) := by
        have := Nat.le_self_pow (by omega : d0 + 2 ≠ 0) (listMax List.length L + 1); omega
      have hmul : 4 * (L.length + 1) * (listMax List.length L + 2) ≤
          8 * ((L.length + 1) * (listMax List.length L + 1) ^ (d0 + 2)) :=
        (Nat.mul_le_mul_left (4 * (L.length + 1)) hpow2).trans_eq (by ring)
      exact ((length_encList_allBitStringsStep_le L).trans hmul).trans
        (Nat.mul_le_mul (by omega) (by omega))
  exact ⟨d0, (hsfO.comp hpre).mono 4 (fun _ => by omega) (fun _ => by omega)⟩

private theorem length_encList_allBitStringsStep_iterate_le (L : List (List Bool)) (k : ℕ) :
    (encList encBits (allBitStringsStep^[k] L)).length ≤
      2 ^ k * L.length * (2 * (k + listMax List.length L) + 2) := by
  calc _ ≤ (allBitStringsStep^[k] L).length *
          (2 * listMax List.length (allBitStringsStep^[k] L) + 2) :=
        length_encList_bits_le_listMax _
    _ ≤ 2 ^ k * L.length * (2 * (k + listMax List.length L) + 2) := by
      rw [length_allBitStringsStep_iterate]
      exact Nat.mul_le_mul_left _ (by have := listMax_allBitStringsStep_iterate L k; omega)

private theorem allBitStringsStep_iterate_bounds (d0 : ℕ) (L : List (List Bool)) {m i : ℕ}
    (hi : i < m) :
    let W := m + listMax List.length L + 1
    let D := d0 + 3
    (encList encBits (allBitStringsStep^[i] L)).length ≤ 2 * W ^ D * (L.length + 1) * 2 ^ i ∧
    (encList encBits (allBitStringsStep^[i + 1] L)).length ≤ 4 * W ^ D * (L.length + 1) * 2 ^ i ∧
    ((allBitStringsStep^[i] L).length + 1) *
      (listMax List.length (allBitStringsStep^[i] L) + 1) ^ (d0 + 2) ≤
      W ^ D * (L.length + 1) * 2 ^ i := by
  dsimp only
  set W := m + listMax List.length L + 1
  set D := d0 + 3
  have hWpow1 : W ≤ W ^ D := Nat.le_self_pow (by omega) W
  have hWpow2 : (listMax List.length (allBitStringsStep^[i] L) + 1) ^ (d0 + 2) ≤ W ^ D :=
    (Nat.pow_le_pow_left (by have := listMax_allBitStringsStep_iterate L i; omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ (2 ^ i * (L.length + 1)) * (2 * W ^ D) :=
          (length_encList_allBitStringsStep_iterate_le L i).trans
            (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _)) (by omega))
      _ = 2 * W ^ D * (L.length + 1) * 2 ^ i := by ring
  · have h1 := length_encList_allBitStringsStep_iterate_le L (i + 1)
    rw [pow_succ'] at h1
    calc _ ≤ (2 * 2 ^ i * (L.length + 1)) * (2 * W ^ D) :=
          h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _)) (by omega))
      _ = 4 * W ^ D * (L.length + 1) * 2 ^ i := by ring
  · rw [length_allBitStringsStep_iterate]
    have hlen_le : 2 ^ i * L.length + 1 ≤ (L.length + 1) * 2 ^ i := by
      have : 1 ≤ 2 ^ i := Nat.one_le_two_pow; clear * - this; nlinarith
    calc _ ≤ ((L.length + 1) * 2 ^ i) * W ^ D := Nat.mul_le_mul hlen_le hWpow2
      _ = W ^ D * (L.length + 1) * 2 ^ i := by ring

private theorem exists_computableInO_allBitStrings :
    ∃ D : ℕ, ComputableInOWithOutput allBitStrings encUnary (encList encBits)
      (fun w => (w + 1) ^ D * 2 ^ w) (fun w => (w + 1) ^ D * 2 ^ w) := by
  obtain ⟨d0, hstep⟩ := exists_computableInO_allBitStringsStep
  let D : ℕ := d0 + 3
  have hiter := computableInO_iterate_unary_sum (enc := encList encBits) hstep
    (R := fun p i => 16 * (p.2 + listMax List.length p.1 + 1) ^ D * (p.1.length + 1) * 2 ^ i)
    (Q := fun p => 16 * (p.2 + listMax List.length p.1 + 1) ^ D * (p.1.length + 1) * 2 ^ p.2)
    (B := fun p => 8 * (p.2 + listMax List.length p.1 + 1) * (p.1.length + 1) * 2 ^ p.2)
    (fun p i hi => by
      obtain ⟨he1, he2, hterm⟩ := allBitStringsStep_iterate_bounds d0 p.1 hi
      dsimp only [D] at *
      set M := (p.2 + listMax List.length p.1 + 1) ^ (d0 + 3) * (p.1.length + 1) * 2 ^ i
      have h1le : 1 ≤ M := Nat.mul_pos
        (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.succ_pos _)) Nat.one_le_two_pow
      have hEq1 : 2 * (p.2 + listMax List.length p.1 + 1) ^ (d0 + 3) * (p.1.length + 1) * 2 ^ i =
          2 * M := by dsimp only [M]; ring
      have hEq2 : 4 * (p.2 + listMax List.length p.1 + 1) ^ (d0 + 3) * (p.1.length + 1) * 2 ^ i =
          4 * M := by dsimp only [M]; ring
      have hEq3 : 16 * (p.2 + listMax List.length p.1 + 1) ^ (d0 + 3) * (p.1.length + 1) * 2 ^ i =
          16 * M := by dsimp only [M]; ring
      omega)
    (fun p i hi => by
      obtain ⟨he1, -, hterm⟩ := allBitStringsStep_iterate_bounds d0 p.1 hi
      dsimp only [D] at *
      have hpowi : 2 ^ i ≤ 2 ^ p.2 := Nat.pow_le_pow_right (by decide) hi.le
      set W := p.2 + listMax List.length p.1 + 1
      have hstep_le : (encList encBits (allBitStringsStep^[i] p.1)).length +
          ((allBitStringsStep^[i] p.1).length + 1) *
            (listMax List.length (allBitStringsStep^[i] p.1) + 1) ^ (d0 + 2) ≤
          16 * W ^ (d0 + 3) * (p.1.length + 1) * 2 ^ i := by
        have hEq1 : 2 * W ^ (d0 + 3) * (p.1.length + 1) * 2 ^ i =
            2 * (W ^ (d0 + 3) * (p.1.length + 1) * 2 ^ i) := by ring
        have hEq3 : 16 * W ^ (d0 + 3) * (p.1.length + 1) * 2 ^ i =
            16 * (W ^ (d0 + 3) * (p.1.length + 1) * 2 ^ i) := by ring
        omega
      exact hstep_le.trans (Nat.mul_le_mul_left _ hpowi))
    (fun p i hi => by
      have h3 : 2 ^ i * p.1.length ≤ (p.1.length + 1) * 2 ^ p.2 :=
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
          (by omega : p.1.length ≤ p.1.length + 1)).trans_eq (by ring)
      calc (encList encBits (allBitStringsStep^[i] p.1)).length
          ≤ ((p.1.length + 1) * 2 ^ p.2) * (2 * (p.2 + listMax List.length p.1 + 1)) :=
            (length_encList_allBitStringsStep_iterate_le p.1 i).trans
              (Nat.mul_le_mul h3 (by omega))
        _ = 2 * ((p.2 + listMax List.length p.1 + 1) * (p.1.length + 1) * 2 ^ p.2) := by ring
        _ ≤ 8 * ((p.2 + listMax List.length p.1 + 1) * (p.1.length + 1) * 2 ^ p.2) := by omega
        _ = 8 * (p.2 + listMax List.length p.1 + 1) * (p.1.length + 1) * 2 ^ p.2 := by ring)
  have hcomp := hiter.comp ((ComputableInOWithOutput.const ([[]] : List (List Bool))).prod
    (ComputableInOWithOutput.id' (encMid := encUnary)))
  have hpowD (w : ℕ) : w + 1 ≤ (w + 1) ^ D := Nat.le_self_pow (by omega) _
  have h1 (w : ℕ) : w ≤ (w + 1) ^ D * 2 ^ w :=
    (Nat.le_succ w).trans ((hpowD w).trans (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow))
  have h2 (w : ℕ) : 8 * (w + 1) * (1 + 1) * 2 ^ w ≤ 16 * ((w + 1) ^ D * 2 ^ w) :=
    (by ring : 8 * (w + 1) * (1 + 1) * 2 ^ w = 16 * ((w + 1) * 2 ^ w)).trans_le
      (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right (2 ^ w) (hpowD w)))
  refine ⟨D, (hcomp.of_enc_eq (g := allBitStrings) fun _ => rfl).mono 128
    (fun w => ?_) fun w => ?_⟩
  · have hlistmax : listMax List.length ([[]] : List (List Bool)) = 0 := rfl
    have hlen : ([[]] : List (List Bool)).length = 1 := rfl
    simp only [encUnary_apply, List.length_replicate, hlistmax, add_zero, hlen]
    rw [← Finset.mul_sum]
    have hw1 := h1 w; have hw2 := h2 w
    have h3 : 16 * (w + 1) ^ D * (1 + 1) * ∑ i ∈ Finset.range w, 2 ^ i ≤
        32 * ((w + 1) ^ D * 2 ^ w) :=
      (Nat.mul_le_mul_left (16 * (w + 1) ^ D * (1 + 1)) (sum_two_pow_le w)).trans_eq (by ring)
    clear * - hw1 hw2 h3; omega
  · have hlistmax : listMax List.length ([[]] : List (List Bool)) = 0 := rfl
    have hlen : ([[]] : List (List Bool)).length = 1 := rfl
    simp only [encUnary_apply, List.length_replicate, hlistmax, add_zero, hlen]
    have hw1 := h1 w; have hw2 := h2 w
    have h3 : 16 * (w + 1) ^ D * (1 + 1) * 2 ^ w = 32 * ((w + 1) ^ D * 2 ^ w) := by ring
    clear * - hw1 hw2 h3; omega

/-! ### 5. Single-candidate universal simulation (`candEval`) and dyadic greedy rounds -/

/-- Candidate evaluation key: `((g, s), (ra, J))`. -/
private abbrev CandKey := (List Bool × List Bool) × (ℕ × ℕ)

/-- Binary encoding of `CandKey`. -/
private def encCandKey : CandKey ↪ List Bool :=
  encProd (encProd encBits encBits) (encProd encUnary encNat)

/-- Acceptance test on a `universal` run result. -/
@[expose] def universalAccepts (r : List ℕ × Bool) : Bool :=
  r.2 && decide (r.1 = [eBit true])

/-- Evaluate candidate `u` on input `g ++ s` with `ra`-bit advice tail `u.take ra` (forming
advice `g ++ u.take ra` and input-first pair `(g ++ s, g ++ u.take ra)`), decoded machine
description `decodeDesc (decodePaddedDesc (u.drop ra))`, and clock `J`. -/
@[expose] def candEval (g s : List Bool) (ra J : ℕ) (u : List Bool) : Bool :=
  let adv := g ++ u.take ra
  let d := decodeDesc (decodePaddedDesc (u.drop ra))
  let pairBits := encProd encBits encBits (g ++ s, adv)
  universalAccepts (universal (d, pairBits.map eBit, J))

private theorem computableInO_universalAccepts :
    ComputableInOWithOutput universalAccepts eOut encBool
      (fun r => (eOut r).length) (fun r => (eOut r).length) := by
  have heq := (ComputableInOWithOutput.eq (encList encUnary)).comp
    ((ComputableInOWithOutput.const (encMid := encList encUnary) [eBit true]).prod
      (ComputableInOWithOutput.fst (encList encUnary) encBool))
  have hfin := (ComputableInDegree.of_finite (encIn := encProd encBool encBool)
    (encMid := encBool) fun q : Bool × Bool => q.1 && q.2).inO_one
  have h := hfin.comp ((ComputableInOWithOutput.snd (encList encUnary) encBool).prod heq)
  refine (h.of_enc_eq (g := universalAccepts) fun r => by
    simp only [Function.comp_apply, universalAccepts, eq_comm]).mono 64 (fun r => ?_) fun r => ?_
  all_goals
    enc_len [Function.comp_apply, show eBit true = 1 from rfl]

private theorem exists_computableInO_candDesc :
    ∃ dd ed ce : ℕ,
      (∀ w : List Bool, descLen (decodeDesc w) ≤ ce * (w.length + 1) ^ ed) ∧
      ComputableInOWithOutput
        (fun q : CandKey × List Bool => decodeDesc (decodePaddedDesc (q.2.drop q.1.2.1)))
        (encProd encCandKey encBits) eDesc
        (fun q => (encProd encCandKey encBits q).length + ((q.2.drop q.1.2.1).length + 1) ^ dd)
        (fun q =>
          (encProd encCandKey encBits q).length + ((q.2.drop q.1.2.1).length + 1) ^ dd) := by
  obtain ⟨dd, ed, hdec⟩ := exists_computableInDegree_decodeDesc
  obtain ⟨ce, hce⟩ := hdec.2
  have hra := (ComputableInOWithOutput.fst encUnary encNat).comp_linear
    ((ComputableInOWithOutput.snd (encProd encBits encBits) (encProd encUnary encNat)).comp_linear
      (ComputableInOWithOutput.fst encCandKey encBits))
  have hpad := computableInDegree_decodePaddedDesc.inO_one.comp_linear
    (ComputableInDegree.bitsDrop.inO_one.comp_linear
      ((ComputableInOWithOutput.snd encCandKey encBits).prod hra))
  have hdesc := hdec.inO.comp hpad
  have hbd (q : CandKey × List Bool) :
      ((encProd encCandKey encBits q).length + (encProd encCandKey encBits q).length) +
        ((decodePaddedDesc (q.2.drop q.1.2.1)).length + 1) ^ dd ≤
      4 * ((encProd encCandKey encBits q).length + ((q.2.drop q.1.2.1).length + 1) ^ dd + 1) := by
    have hdb : (decodePaddedDesc (q.2.drop q.1.2.1)).length ≤ (q.2.drop q.1.2.1).length :=
      length_decodePaddedDesc_le _
    have hpow : ((decodePaddedDesc (q.2.drop q.1.2.1)).length + 1) ^ dd ≤
        ((q.2.drop q.1.2.1).length + 1) ^ dd := Nat.pow_le_pow_left (by omega) dd
    omega
  exact ⟨dd, ed, ce, fun w => by simpa only [descLen, encBits_apply] using hce w,
    hdesc.mono 4 hbd hbd⟩

private theorem computableInO_candSyms :
    ComputableInOWithOutput
      (fun q : CandKey × List Bool =>
        (encProd encBits encBits (q.1.1.1 ++ q.1.1.2, q.1.1.1 ++ q.2.take q.1.2.1)).map eBit)
      (encProd encCandKey encBits) (encList encUnary)
      (fun q => (encProd encCandKey encBits q).length)
      (fun q => (encProd encCandKey encBits q).length) := by
  have hg := (ComputableInOWithOutput.fst encBits encBits).comp_linear
    ((ComputableInOWithOutput.fst (encProd encBits encBits) (encProd encUnary encNat)).comp_linear
      (ComputableInOWithOutput.fst encCandKey encBits))
  have hs := (ComputableInOWithOutput.snd encBits encBits).comp_linear
    ((ComputableInOWithOutput.fst (encProd encBits encBits) (encProd encUnary encNat)).comp_linear
      (ComputableInOWithOutput.fst encCandKey encBits))
  have hra := (ComputableInOWithOutput.fst encUnary encNat).comp_linear
    ((ComputableInOWithOutput.snd (encProd encBits encBits) (encProd encUnary encNat)).comp_linear
      (ComputableInOWithOutput.fst encCandKey encBits))
  have htake := ComputableInDegree.bitsTake.inO_one.comp_linear
    ((ComputableInOWithOutput.snd encCandKey encBits).prod hra)
  have hgs := ComputableInOWithOutput.bitsAppend' hg hs
  have hgt := ComputableInOWithOutput.bitsAppend' hg htake
  have hpairBits :=
    (ComputableInOWithOutput.bitsAppend' (ComputableInOWithOutput.delimit' hgs) hgt).of_enc_eq
    (encC := encBits)
    (g := fun q : CandKey × List Bool =>
      encProd encBits encBits (q.1.1.1 ++ q.1.1.2, q.1.1.1 ++ q.2.take q.1.2.1))
    fun q => by simp [encProd_apply, Function.comp_apply]
  have hsym := Universal.computableInO_map_eBit.comp hpairBits
  refine hsym.mono 64 (fun q => ?_) fun q => ?_
  all_goals
    enc_len [encCandKey, List.length_take]

private theorem exists_computableInO_candInput :
    ∃ dd ed ce : ℕ,
      (∀ w : List Bool, descLen (decodeDesc w) ≤ ce * (w.length + 1) ^ ed) ∧
      ComputableInOWithOutput
        (fun q : CandKey × List Bool =>
          (decodeDesc (decodePaddedDesc (q.2.drop q.1.2.1)),
           (encProd encBits encBits (q.1.1.1 ++ q.1.1.2, q.1.1.1 ++ q.2.take q.1.2.1)).map eBit,
           q.1.2.2))
        (encProd encCandKey encBits) eIn
        (fun q => q.1.1.1.length + q.1.1.2.length + q.1.2.1 + q.2.length +
          (Nat.log 2 (q.1.2.2 + 1) + 1) + ((q.2.drop q.1.2.1).length + 1) ^ dd)
        (fun q => q.1.1.1.length + q.1.1.2.length + q.1.2.1 + q.2.length +
          (Nat.log 2 (q.1.2.2 + 1) + 1) + ((q.2.drop q.1.2.1).length + 1) ^ dd) := by
  obtain ⟨dd, ed, ce, hce, hdesc⟩ := exists_computableInO_candDesc
  have hJ := (ComputableInOWithOutput.snd encUnary encNat).comp_linear
    ((ComputableInOWithOutput.snd (encProd encBits encBits) (encProd encUnary encNat)).comp_linear
      (ComputableInOWithOutput.fst encCandKey encBits))
  have hall := hdesc.prod (computableInO_candSyms.prod hJ)
  refine ⟨dd, ed, ce, hce, hall.mono 128 (fun q => ?_) fun q => ?_⟩
  all_goals
    have hlen_J := length_encNat_le_of_lt_two_pow
      ((Nat.lt_succ_self q.1.2.2).trans (Nat.lt_pow_succ_log_self (by decide) (q.1.2.2 + 1)))
    have hsub1 : (encCandKey q.1).length ≤ (encProd encCandKey encBits q).length := by enc_len
    have hsub2 : (encProd encUnary encNat q.1.2).length ≤ (encCandKey q.1).length := by
      enc_len [encCandKey]
    have hlen_in : (encProd encCandKey encBits q).length ≤
        8 * (q.1.1.1.length + q.1.1.2.length + q.1.2.1 + q.2.length +
          (Nat.log 2 (q.1.2.2 + 1) + 1) + 4) := by
      enc_len [encCandKey]
    omega

private theorem exists_computableInO_candEval :
    ∃ D : ℕ, ComputableInOWithOutput (fun q : CandKey × List Bool =>
        candEval q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encProd encCandKey encBits) encBool
      (fun q => q.1.1.1.length + q.1.1.2.length + q.1.2.1 + q.2.length +
        ((q.2.drop q.1.2.1).length + 1) ^ D *
          ((q.1.2.2 + 1) * (Nat.log 2 (q.1.2.2 + 1) + 1)))
      (fun q => q.1.1.1.length + q.1.1.2.length + q.1.2.1 + q.2.length +
        ((q.2.drop q.1.2.1).length + 1) ^ D *
          ((q.1.2.2 + 1) * (Nat.log 2 (q.1.2.2 + 1) + 1))) := by
  obtain ⟨dd, ed, ce, hce, hin⟩ := exists_computableInO_candInput
  have hacc := computableInO_universalAccepts.comp_linear (computableInO_universal_nlogn.comp hin)
  set D := max dd (6 * ed) + 1
  have hbd (q : CandKey × List Bool) :
      (q.1.1.1.length + q.1.1.2.length + q.1.2.1 + q.2.length + (Nat.log 2 (q.1.2.2 + 1) + 1) +
        ((q.2.drop q.1.2.1).length + 1) ^ dd) +
      ((eIn (decodeDesc (decodePaddedDesc (q.2.drop q.1.2.1)),
          (encProd encBits encBits (q.1.1.1 ++ q.1.1.2, q.1.1.1 ++ q.2.take q.1.2.1)).map eBit,
          q.1.2.2)).length +
        (descLen (decodeDesc (decodePaddedDesc (q.2.drop q.1.2.1))) +
          listMax id
            ((encProd encBits encBits (q.1.1.1 ++ q.1.1.2, q.1.1.1 ++ q.2.take q.1.2.1)).map
            eBit) + 2) ^ 6 * ((q.1.2.2 + 1) * (Nat.log 2 (q.1.2.2 + 1) + 1))) ≤
      (64 * (ce + 4) ^ 6 + 64) *
        (q.1.1.1.length + q.1.1.2.length + q.1.2.1 + q.2.length +
          ((q.2.drop q.1.2.1).length + 1) ^ D *
            ((q.1.2.2 + 1) * (Nat.log 2 (q.1.2.2 + 1) + 1)) + 1) := by
    set g := q.1.1.1; set s := q.1.1.2; set ra := q.1.2.1; set J := q.1.2.2; set u := q.2
    set b := (u.drop ra).length
    set Y := (J + 1) * (Nat.log 2 (J + 1) + 1)
    set R := g.length + s.length + ra + u.length + (b + 1) ^ D * Y
    have hdb : (decodePaddedDesc (u.drop ra)).length ≤ b := length_decodePaddedDesc_le _
    have hlen_J := length_encNat_le_of_lt_two_pow
      ((Nat.lt_succ_self J).trans (Nat.lt_pow_succ_log_self (by decide) (J + 1)))
    have hY1 : 1 ≤ Y := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hlogY : Nat.log 2 (J + 1) + 1 ≤ Y := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hbY : (b + 1) ^ D ≤ (b + 1) ^ D * Y := Nat.le_mul_of_pos_right _ hY1
    have hYR : Y ≤ R :=
      (Nat.le_mul_of_pos_left Y (Nat.one_le_pow _ _ (Nat.succ_pos b))).trans (Nat.le_add_left _ _)
    have hdd : (b + 1) ^ dd ≤ R :=
      (Nat.pow_le_pow_right (Nat.succ_pos b) (by omega)).trans (hbY.trans (Nat.le_add_left _ _))
    have hlen_pair : (encProd encBits encBits (g ++ s, g ++ u.take ra)).length ≤ 3 * R + 1 := by
      enc_len [List.length_take]
    have hlen_sym := length_encList_map_eBit_le (encProd encBits encBits (g ++ s, g ++ u.take ra))
    have hdesc_len : descLen (decodeDesc (decodePaddedDesc (u.drop ra))) ≤ ce * (b + 1) ^ ed :=
      (hce _).trans (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (by omega) ed))
    have hmax_sym :
        listMax id ((encProd encBits encBits (g ++ s, g ++ u.take ra)).map eBit) ≤ 1 := by
      refine listMax_le fun a ha => ?_
      obtain ⟨bit, -, rfl⟩ := List.mem_map.mp ha; cases bit <;> decide
    have hbase6 : (descLen (decodeDesc (decodePaddedDesc (u.drop ra))) +
        listMax id ((encProd encBits encBits (g ++ s, g ++ u.take ra)).map eBit) + 2) ^ 6 * Y ≤
        (ce + 4) ^ 6 * R := by
      have h1 : descLen (decodeDesc (decodePaddedDesc (u.drop ra))) +
          listMax id ((encProd encBits encBits (g ++ s, g ++ u.take ra)).map eBit) + 2 ≤
          (ce + 4) * (b + 1) ^ ed := by
        have h1pow : 1 ≤ (b + 1) ^ ed := Nat.one_le_pow _ _ (Nat.succ_pos b)
        have : (ce + 4) * (b + 1) ^ ed = ce * (b + 1) ^ ed + 4 * (b + 1) ^ ed := by ring
        omega
      have h2 : (descLen (decodeDesc (decodePaddedDesc (u.drop ra))) +
          listMax id ((encProd encBits encBits (g ++ s, g ++ u.take ra)).map eBit) + 2) ^ 6 ≤
          (ce + 4) ^ 6 * (b + 1) ^ D := by
        calc _ ≤ ((ce + 4) * (b + 1) ^ ed) ^ 6 := Nat.pow_le_pow_left h1 6
          _ = (ce + 4) ^ 6 * (b + 1) ^ (6 * ed) := by rw [mul_pow, ← pow_mul]; ring
          _ ≤ (ce + 4) ^ 6 * (b + 1) ^ D :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos b) (by omega))
      calc _ ≤ ((ce + 4) ^ 6 * (b + 1) ^ D) * Y := Nat.mul_le_mul_right Y h2
        _ = (ce + 4) ^ 6 * ((b + 1) ^ D * Y) := by ring
        _ ≤ (ce + 4) ^ 6 * R := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have hce_le : ce ≤ (ce + 4) ^ 6 := by
      have := Nat.le_self_pow (by decide : 6 ≠ 0) (ce + 4); omega
    have hEin : (eIn (decodeDesc (decodePaddedDesc (u.drop ra)),
        (encProd encBits encBits (g ++ s, g ++ u.take ra)).map eBit, J)).length ≤
        2 * ((ce + 4) ^ 6 * R) + 20 * R + 16 := by
      have h1 : (eIn (decodeDesc (decodePaddedDesc (u.drop ra)),
          (encProd encBits encBits (g ++ s, g ++ u.take ra)).map eBit, J)).length =
          2 * descLen (decodeDesc (decodePaddedDesc (u.drop ra))) + 1 +
          2 * (encList encUnary ((encProd encBits encBits (g ++ s, g ++ u.take ra)).map
            eBit)).length + 1 + (encNat J).length := by enc_len [eIn, descLen]
      have hdR : descLen (decodeDesc (decodePaddedDesc (u.drop ra))) ≤ (ce + 4) ^ 6 * R :=
        hdesc_len.trans (Nat.mul_le_mul hce_le
          ((Nat.pow_le_pow_right (Nat.succ_pos b) (by omega)).trans
            (hbY.trans (Nat.le_add_left _ _))))
      omega
    have hbig : (64 * (ce + 4) ^ 6 + 64) * (R + 1) =
        64 * ((ce + 4) ^ 6 * R) + 64 * (ce + 4) ^ 6 + 64 * R + 64 := by ring
    omega
  exact ⟨D, (hacc.of_enc_eq (g := fun q : CandKey × List Bool =>
      candEval q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2) fun _ => rfl).mono
    (64 * (ce + 4) ^ 6 + 64) hbd hbd⟩

/-- Pass 2 minority-bit vote over a tagged list `List (Bool × List Bool)`. -/
private def minorityBit (tagged : List (Bool × List Bool)) : Bool :=
  let counts := tagged.foldl (fun (c : ℕ × ℕ) (p : Bool × List Bool) =>
    if p.1 then (c.1, c.2 + 1) else (c.1 + 1, c.2)) (0, 0)
  decide (counts.2 < counts.1)

private theorem foldl_count_eq (tagged : List (Bool × List Bool)) (z o : ℕ) :
    tagged.foldl (fun (c : ℕ × ℕ) (p : Bool × List Bool) =>
      if p.1 then (c.1, c.2 + 1) else (c.1 + 1, c.2)) (z, o) =
    (z + (tagged.filter fun p => !p.1).length, o + (tagged.filter fun p => p.1).length) := by
  induction tagged generalizing z o with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons, List.filter_cons]; cases p.1 <;> simp [ih] <;> omega

private theorem minorityBit_eq (tagged : List (Bool × List Bool)) :
    minorityBit tagged =
      decide ((tagged.filter fun p => p.1).length < (tagged.filter fun p => !p.1).length) := by
  simp only [minorityBit, foldl_count_eq, zero_add]

private theorem exists_computableInO_minorityBit :
    ∃ D : ℕ, ComputableInOWithOutput minorityBit (encList (encProd encBool encBits)) encBool
      (fun L => (encList (encProd encBool encBits) L).length +
        (L.length + 1) * (Nat.log 2 (L.length + 1) + listMax (fun p => p.2.length) L + 1) ^ D)
      (fun L => (encList (encProd encBool encBits) L).length +
        (Nat.log 2 (L.length + 1) + listMax (fun p => p.2.length) L + 1) ^ D) := by
  have hnext : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (Bool × List Bool) =>
        if q.2.1 then (q.1.1, q.1.2 + 1) else (q.1.1 + 1, q.1.2))
      (encProd (encProd encNat encNat) (encProd encBool encBits)) (encProd encNat encNat) := by
    have hcond : ComputableInPolyTime (fun q : (ℕ × ℕ) × (Bool × List Bool) => q.2.1)
        (encProd (encProd encNat encNat) (encProd encBool encBits)) encBool := by fun_prop
    have hz : ComputableInPolyTime (fun q : (ℕ × ℕ) × (Bool × List Bool) => q.1.1)
        (encProd (encProd encNat encNat) (encProd encBool encBits)) encNat := by fun_prop
    have ho : ComputableInPolyTime (fun q : (ℕ × ℕ) × (Bool × List Bool) => q.1.2)
        (encProd (encProd encNat encNat) (encProd encBool encBits)) encNat := by fun_prop
    exact hcond.ite (hz.prod (ComputableInPolyTime.binary_add' ho (ComputableInPolyTime.const 1)))
      ((ComputableInPolyTime.binary_add' hz (ComputableInPolyTime.const 1)).prod ho)
  have hfin : ComputableInPolyTime (fun c : ℕ × ℕ => decide (c.2 < c.1))
      (encProd encNat encNat) encBool :=
    ComputableInPolyTime.binary_lt' (by fun_prop) (by fun_prop)
  obtain ⟨D, hsf⟩ := ComputableInOWithOutput.streamFold_pair_final
    (encA := encProd encBool encBits) (encS := encProd encNat encNat) (encOut := encBool)
    hnext hfin
    (lMax := fun p => 4 * (Nat.log 2 (p.2.length + p.1.1 + p.1.2 + 1) +
      listMax (fun a => a.2.length) p.2 + 4))
    (fun ⟨⟨z, o⟩, L⟩ j hj => by
      change (encProd encNat encNat ((L.take j).foldl
        (fun (c : ℕ × ℕ) (a : Bool × List Bool) =>
          if a.1 then (c.1, c.2 + 1) else (c.1 + 1, c.2)) (z, o))).length ≤ _
      rw [foldl_count_eq]
      have hle1 : ((L.take j).filter fun a : Bool × List Bool => !a.1).length ≤ L.length :=
        (List.length_filter_le ..).trans ((List.length_take_le ..).trans hj)
      have hle2 : ((L.take j).filter fun a : Bool × List Bool => a.1).length ≤ L.length :=
        (List.length_filter_le ..).trans ((List.length_take_le ..).trans hj)
      have hlenNat (m : ℕ) (hm : m ≤ L.length + z + o) :
          (encNat m).length ≤ Nat.log 2 (L.length + z + o + 1) + 1 :=
        (length_encNat_le_of_lt_two_pow
          ((Nat.lt_succ_self m).trans (Nat.lt_pow_succ_log_self (by decide) (m + 1)))).trans
            (Nat.succ_le_succ (Nat.log_mono_right (by omega)))
      have h1 := hlenNat (z + ((L.take j).filter fun p => !p.1).length) (by omega)
      have h2 := hlenNat (o + ((L.take j).filter fun p => p.1).length) (by omega)
      enc_len)
    (fun p j hj => by
      have hmem := le_listMax (f := fun a : Bool × List Bool => a.2.length) (List.getElem_mem hj)
      enc_len)
  have hcomp := hsf.comp ((ComputableInOWithOutput.const ((0 : ℕ), (0 : ℕ))).prod
    (ComputableInOWithOutput.id' (encMid := encList (encProd encBool encBits))))
  have h20 : 1 ≤ 20 ^ D := Nat.one_le_pow _ _ (by decide)
  have hpow (L : List (Bool × List Bool)) :
      (4 * (Nat.log 2 (L.length + 1) +
        listMax (fun p : Bool × List Bool => p.2.length) L + 4) + 1) ^ D ≤
        20 ^ D * (Nat.log 2 (L.length + 1) +
          listMax (fun p : Bool × List Bool => p.2.length) L + 1) ^ D := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) D
  refine ⟨D, (hcomp.of_enc_eq (g := minorityBit) fun _ => rfl).mono (20 ^ D + 8)
    (fun L => ?_) fun L => ?_⟩
  · simp only [add_zero]
    set X := Nat.log 2 (L.length + 1) + listMax (fun p : Bool × List Bool => p.2.length) L + 1
    set E := (encList (encProd encBool encBits) L).length
    have hmul : (L.length + 1) * (4 * (Nat.log 2 (L.length + 1) +
        listMax (fun p : Bool × List Bool => p.2.length) L + 4) + 1) ^ D ≤
        20 ^ D * ((L.length + 1) * X ^ D) :=
      (Nat.mul_le_mul_left _ (hpow L)).trans_eq (by ring)
    have hdist : (20 ^ D + 8) * (E + (L.length + 1) * X ^ D + 1) =
        20 ^ D * E + 20 ^ D * ((L.length + 1) * X ^ D) + 20 ^ D +
        8 * E + 8 * ((L.length + 1) * X ^ D) + 8 := by ring
    omega
  · simp only [add_zero]
    set X := Nat.log 2 (L.length + 1) + listMax (fun p : Bool × List Bool => p.2.length) L + 1
    set E := (encList (encProd encBool encBits) L).length
    have hp : (4 * (Nat.log 2 (L.length + 1) +
        listMax (fun p : Bool × List Bool => p.2.length) L + 4) + 1) ^ D ≤ 20 ^ D * X ^ D := hpow L
    have hdist : (20 ^ D + 8) * (E + X ^ D + 1) =
        20 ^ D * E + 20 ^ D * X ^ D + 20 ^ D + 8 * E + 8 * X ^ D + 8 := by ring
    omega

/-- Pass 3 filter keeping all elements `u` whose tag equals `chosenBit`. -/
private def filterMatched (q : Bool × List (Bool × List Bool)) : List (List Bool) :=
  (q.2.filter fun p => p.1 == q.1).map Prod.snd

private theorem exists_computableInO_filterMatched :
    ∃ D : ℕ,
      ComputableInOWithOutput filterMatched (encProd encBool (encList (encProd encBool encBits)))
      (encList encBits)
      (fun q => (encProd encBool (encList (encProd encBool encBits)) q).length +
        (q.2.length + 1) * (listMax (fun p => p.2.length) q.2 + 1) ^ D)
      (fun q => (encProd encBool (encList (encProd encBool encBits)) q).length +
        (listMax (fun p => p.2.length) q.2 + 1) ^ D) := by
  have hemit : ComputableInPolyTime
      (fun r : Bool × (Bool × List Bool) => if r.2.1 == r.1 then [r.2.2] else [])
      (encProd encBool (encProd encBool encBits)) (encList encBits) := by
    have h1 : ComputableInPolyTime (fun r : Bool × (Bool × List Bool) => r.2.1)
        (encProd encBool (encProd encBool encBits)) encBool := by fun_prop
    have h2 : ComputableInPolyTime (fun r : Bool × (Bool × List Bool) => r.1)
        (encProd encBool (encProd encBool encBits)) encBool := by fun_prop
    have hnot : ComputableInPolyTime (fun r : Bool × (Bool × List Bool) => !r.1)
        (encProd encBool (encProd encBool encBits)) encBool :=
      (h2.ite (ComputableInPolyTime.const false) (ComputableInPolyTime.const true)).of_enc_eq
        fun r => by cases r.1 <;> rfl
    have hcond : ComputableInPolyTime (fun r : Bool × (Bool × List Bool) => r.2.1 == r.1)
        (encProd encBool (encProd encBool encBits)) encBool :=
      (h1.ite h2 hnot).of_enc_eq fun r => by cases r.2.1 <;> cases r.1 <;> rfl
    exact hcond.ite (((ComputableInPolyTime.snd encBool encBits).comp (by fun_prop)).cons'
      (ComputableInPolyTime.const [])) (ComputableInPolyTime.const [])
  obtain ⟨c0, d0, hsf⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encA := encProd encBool encBits) (encS := encBool) (encB := encBits)
    (encIn := encProd encBool (encList (encProd encBool encBits)))
    (init := Prod.fst) (elems := Prod.snd) (fun _ => rfl)
    (next := Prod.fst) (emit := fun r => if r.2.1 == r.1 then [r.2.2] else [])
    (g := filterMatched) (by fun_prop) hemit
    (fun ⟨b, L⟩ => by
      induction L with
      | nil => simp [filterMatched, streamEmit, encList_nil]
      | cons p rest ih =>
        simp only [filterMatched, List.filter_cons, streamEmit] at ih ⊢
        cases h : (p.1 == b)
        · simpa [h, encList_nil] using ih
        · simpa [h, encList_cons, encList_nil, List.append_nil] using ih)
    (lMax := fun q => listMax (fun p => p.2.length) q.2 + 4)
    (fun q j _ => by rw [streamState_const]; simp [encBool_apply])
    (fun q j hj => by
      have hmem := le_listMax (f := fun p : Bool × List Bool => p.2.length) (List.getElem_mem hj)
      enc_len)
  have hlen_out (q : Bool × List (Bool × List Bool)) :
      (encList encBits (filterMatched q)).length ≤
        (encProd encBool (encList (encProd encBool encBits)) q).length := by
    have haux : ∀ L : List (Bool × List Bool),
        (encList encBits ((L.filter fun p => p.1 == q.1).map Prod.snd)).length ≤
          (encList (encProd encBool encBits) L).length := by
      intro L
      induction L with
      | nil => simp [encList_nil]
      | cons p rest ih =>
        rw [List.filter_cons, encList_cons, List.length_append]
        split_ifs
        · enc_len [List.map_cons]
        · exact ih.trans (Nat.le_add_left _ _)
    exact (haux q.2).trans (by enc_len)
  have h5 : 1 ≤ 5 ^ d0 := Nat.one_le_pow _ _ (by decide)
  have hscale (a b : ℕ) (h : a ≤ 5 ^ d0 * b) : c0 * a ≤ (c0 * 5 ^ d0 + 4) * b :=
    (Nat.mul_le_mul_left c0 h).trans
      ((by rw [mul_assoc] : c0 * (5 ^ d0 * b) = (c0 * 5 ^ d0) * b).le.trans
        (Nat.mul_le_mul_right b (by omega)))
  have hpow (M : ℕ) : (M + 1 + 4) ^ d0 ≤ 5 ^ d0 * (M + 1) ^ d0 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d0
  refine ⟨d0, ComputableInOWithOutput.of_bounds hsf (c0 * 5 ^ d0 + 4) (fun q => ?_) (fun q => ?_)
    (fun q => ?_)⟩
  · set M := listMax (fun p : Bool × List Bool => p.2.length) q.2
    have hmul : (q.2.length + 1) * (M + 4 + 1) ^ d0 ≤ 5 ^ d0 * ((q.2.length + 1) * (M + 1) ^ d0) :=
      (Nat.mul_le_mul_left _ (by simpa only [Nat.add_right_comm] using hpow M)).trans_eq (by ring)
    exact hscale _ _ (by clear * - hmul h5; nlinarith)
  · set M := listMax (fun p : Bool × List Bool => p.2.length) q.2
    have hp : (M + 4 + 1) ^ d0 ≤ 5 ^ d0 * (M + 1) ^ d0 := by
      simpa only [Nat.add_right_comm] using hpow M
    exact hscale _ _ (by clear * - hp h5; nlinarith)
  · set M := listMax (fun p : Bool × List Bool => p.2.length) q.2 + 1
    set E := (encProd encBool (encList (encProd encBool encBits)) q).length
    calc (encList encBits (filterMatched q)).length ≤ 1 * (E + M ^ d0 + 1) := by
          have := hlen_out q; omega
      _ ≤ (c0 * 5 ^ d0 + 4) * (E + M ^ d0 + 1) := Nat.mul_le_mul_right _ (by omega)

/-- Block-level constant parameters: `((g, posBits), (ra, J))`. -/
private abbrev BlockParams := (List Bool × List Bool) × (ℕ × ℕ)

/-- Binary encoding of `BlockParams`. -/
private def encBlockParams : BlockParams ↪ List Bool :=
  encProd (encProd encBits encBits) (encProd encUnary encNat)

/-- State carried across the `2 ^ r` halving rounds of a dyadic block. -/
private structure RoundState where
  /-- Constant block parameters `((g, posBits), (ra, J))`. -/
  params : BlockParams
  /-- Current counter string `s` in the dyadic block. -/
  pos : List Bool
  /-- Remaining active candidate strings. -/
  active : List (List Bool)
  /-- Recorded output bit once `pos` reaches `posBits`. -/
  answer : Bool

/-- Binary encoding of `RoundState`, encoding `(params, pos, active, answer)` in field order as
`encProd encBlockParams (encProd encBits (encProd (encList encBits) encBool))`. -/
private enc_structure encRoundState : RoundState where
  params : encBlockParams, pos : encBits, active : (encList encBits), answer : encBool

/-- One dyadic greedy minority-bit round. -/
private def dyadicRoundStep (st : RoundState) : RoundState :=
  let params := st.params
  let tagged := st.active.map fun u => (candEval params.1.1 st.pos params.2.1 params.2.2 u, u)
  let chosenBit := minorityBit tagged
  let nextActive := filterMatched (chosenBit, tagged)
  let nextAns := if decide (st.pos = params.1.2) then chosenBit else st.answer
  ⟨params, Cslib.BitString.increment st.pos, nextActive, nextAns⟩

private theorem dyadicRoundStep_snd_eq_greedyMinorityStep (st : RoundState) :
    (minorityBit (st.active.map fun u =>
        (candEval st.params.1.1 st.pos st.params.2.1 st.params.2.2 u, u)),
      (dyadicRoundStep st).active) =
    greedyMinorityStep (fun u => candEval st.params.1.1 st.pos st.params.2.1 st.params.2.2 u)
      st.active := by
  set f : List Bool → Bool := fun u =>
    candEval st.params.1.1 st.pos st.params.2.1 st.params.2.2 u
  change (minorityBit (st.active.map fun u => (f u, u)), (dyadicRoundStep st).active) =
    greedyMinorityStep f st.active
  dsimp only [dyadicRoundStep, filterMatched, greedyMinorityStep]
  change (minorityBit (st.active.map fun u => (f u, u)),
      ((st.active.map fun u => (f u, u)).filter fun p =>
        p.1 == minorityBit (st.active.map fun u => (f u, u))).map Prod.snd) = _
  rw [minorityBit_eq]
  have hflT : ((st.active.map fun u => (f u, u)).filter fun p => p.1).length =
      (st.active.filter f).length := by rw [List.filter_map, List.length_map]; rfl
  have hflF : ((st.active.map fun u => (f u, u)).filter fun p => !p.1).length =
      (st.active.filter fun u => !f u).length := by rw [List.filter_map, List.length_map]; rfl
  rw [hflT, hflF]
  have hmap_filt (b : Bool) :
      ((st.active.map fun u => (f u, u)).filter fun p => p.1 == b).map Prod.snd =
        st.active.filter fun u => f u == b := by
    rw [List.filter_map, List.map_map]; simp [Function.comp_def]
  rw [hmap_filt]
  by_cases hlt : (st.active.filter f).length < (st.active.filter fun u => !f u).length
  · simp [hlt]
  · simp [hlt]

private theorem dyadicRoundStep_iterate_params (st : RoundState) (k : ℕ) :
    (dyadicRoundStep^[k] st).params = st.params := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih

private theorem dyadicRoundStep_iterate_s (st : RoundState) (k : ℕ) :
    (dyadicRoundStep^[k] st).pos = Cslib.BitString.increment^[k] st.pos := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg Cslib.BitString.increment ih

private theorem dyadicRoundStep_iterate_s_length (st : RoundState) (k : ℕ) :
    (dyadicRoundStep^[k] st).pos.length = st.pos.length := by
  rw [dyadicRoundStep_iterate_s]
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Cslib.BitString.length_increment, ih]

private theorem dyadicRoundStep_iterate_active_mem (st : RoundState) (k : ℕ) {u : List Bool}
    (hu : u ∈ (dyadicRoundStep^[k] st).active) : u ∈ st.active := by
  induction k generalizing u with
  | zero => exact hu
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hu
    have hstep := congrArg Prod.snd
      (dyadicRoundStep_snd_eq_greedyMinorityStep (dyadicRoundStep^[k] st))
    dsimp only at hstep
    rw [hstep, mem_greedyMinorityStep_snd_iff] at hu
    exact ih hu.1

private theorem dyadicRoundStep_iterate_active_length_le (st : RoundState) (k : ℕ) :
    (dyadicRoundStep^[k] st).active.length ≤ st.active.length / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := congrArg Prod.snd
      (dyadicRoundStep_snd_eq_greedyMinorityStep (dyadicRoundStep^[k] st))
    dsimp only at hstep
    rw [hstep]
    have h1 := greedyMinorityStep_length_le_div_two
      (fun u => candEval (dyadicRoundStep^[k] st).params.1.1 (dyadicRoundStep^[k] st).pos
        (dyadicRoundStep^[k] st).params.2.1 (dyadicRoundStep^[k] st).params.2.2 u)
      (dyadicRoundStep^[k] st).active
    have h2 : (dyadicRoundStep^[k] st).active.length / 2 ≤ (st.active.length / 2 ^ k) / 2 :=
      Nat.div_le_div_right ih
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at h2
    exact h1.trans h2

private theorem dyadicRoundStep_iterate_ans_of_ne (params : BlockParams) :
    ∀ k (s : List Bool) (act : List (List Bool)) (a : Bool),
      (∀ i < k, Cslib.BitString.increment^[i] s ≠ params.1.2) →
      (dyadicRoundStep^[k] ⟨params, s, act, a⟩).answer = a := by
  intro k
  induction k with
  | zero => intro _ _ _ _; rfl
  | succ k ihk =>
    intro s act a hne
    rw [Function.iterate_succ_apply]
    have hsne : s ≠ params.1.2 := hne 0 (Nat.zero_lt_succ _)
    have hst0 : dyadicRoundStep ⟨params, s, act, a⟩ =
        ⟨params, Cslib.BitString.increment s,
          (dyadicRoundStep ⟨params, s, act, a⟩).active, a⟩ := by
      simp [dyadicRoundStep, hsne]
    rw [hst0]
    exact ihk _ _ a fun i hi heq =>
      hne (i + 1) (Nat.succ_lt_succ hi) (by simpa [Function.iterate_succ_apply] using heq)

private theorem dyadicRoundStep_iterate_eq_greedyMinorityRun
    (params : BlockParams) (s₀ : List Bool) (active : List (List Bool)) (ans : Bool) (m : ℕ) :
    let bits : List (List Bool → Bool) :=
      (List.range m).map fun i u =>
        candEval params.1.1 (Cslib.BitString.increment^[i] s₀) params.2.1 params.2.2 u
    (dyadicRoundStep^[m] ⟨params, s₀, active, ans⟩).active =
      (greedyMinorityRun bits active).2 ∧
    ∀ j, j < m →
      (∀ i < m, Cslib.BitString.increment^[i] s₀ = params.1.2 ↔ i = j) →
      (dyadicRoundStep^[m] ⟨params, s₀, active, ans⟩).answer =
        (greedyMinorityRun bits active).1.getD j false := by
  induction m generalizing s₀ active ans with
  | zero => exact ⟨rfl, fun _ hj _ => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    let bit0 : List Bool → Bool := fun u => candEval params.1.1 s₀ params.2.1 params.2.2 u
    let bitsRest : List (List Bool → Bool) :=
      (List.range m).map fun i u =>
        candEval params.1.1 (Cslib.BitString.increment^[i] (Cslib.BitString.increment s₀))
          params.2.1 params.2.2 u
    have hbits_eq :
        ((List.range (m + 1)).map fun i u =>
          candEval params.1.1 (Cslib.BitString.increment^[i] s₀) params.2.1 params.2.2 u) =
        bit0 :: bitsRest := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg (bit0 :: ·) (List.map_congr_left fun i _ => ?_)
      funext u
      simp [Function.iterate_succ_apply]
    have hstep := dyadicRoundStep_snd_eq_greedyMinorityStep ⟨params, s₀, active, ans⟩
    have hbit0_eq :
        minorityBit (active.map fun u => (candEval params.1.1 s₀ params.2.1 params.2.2 u, u)) =
        (greedyMinorityStep bit0 active).1 := congrArg Prod.fst hstep
    have hact1_eq : (dyadicRoundStep ⟨params, s₀, active, ans⟩).active =
        (greedyMinorityStep bit0 active).2 := congrArg Prod.snd hstep
    have hstep_full :
        dyadicRoundStep ⟨params, s₀, active, ans⟩ =
        ⟨params, Cslib.BitString.increment s₀, (greedyMinorityStep bit0 active).2,
          if decide (s₀ = params.1.2) then (greedyMinorityStep bit0 active).1 else ans⟩ := by
      simp only [dyadicRoundStep, RoundState.mk.injEq, true_and]
      exact ⟨hact1_eq, by rw [hbit0_eq]⟩
    rw [Function.iterate_succ_apply, hstep_full, hbits_eq]
    have ih' := ih (Cslib.BitString.increment s₀) (greedyMinorityStep bit0 active).2
      (if decide (s₀ = params.1.2) then (greedyMinorityStep bit0 active).1 else ans)
    by_cases hempty : active.isEmpty = true
    · have hnil : active = [] := List.isEmpty_iff.mp hempty
      subst hnil
      have hgm0 : greedyMinorityStep bit0 [] = (false, []) := by simp [greedyMinorityStep]
      have hgm_run : ∀ (bs : List (List Bool → Bool)),
          (greedyMinorityRun bs []).2 = [] ∧
          ∀ t < bs.length, (greedyMinorityRun bs []).1.getD t false = false := by
        intro bs; cases bs with
        | nil => simp [greedyMinorityRun]
        | cons _ rest =>
          simp only [greedyMinorityRun, List.isEmpty_nil, ↓reduceIte, true_and]
          intro t _
          rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
          split_ifs <;> rfl
      simp only [greedyMinorityRun, List.isEmpty_nil, ↓reduceIte]
      rw [hgm0] at ih' ⊢
      refine ⟨ih'.1.trans (hgm_run bitsRest).1, fun j hj huniq => ?_⟩
      have hget_rep : (List.replicate (bitsRest.length + 1) false).getD j false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
      rw [hget_rep]
      cases j with
      | zero =>
        have h0 : s₀ = params.1.2 := (huniq 0 hj).mpr rfl
        have hite : (if decide (s₀ = params.1.2) = true then false else ans) = false := by
          simp [h0]
        rw [hite]
        exact dyadicRoundStep_iterate_ans_of_ne params m (Cslib.BitString.increment s₀) [] false
          fun i hi heq => by
            have := (huniq (i + 1) (Nat.succ_lt_succ hi)).mp (by
              simpa [Function.iterate_succ_apply] using heq); omega
      | succ j' =>
        have hres := ih'.2 j' (Nat.lt_of_succ_lt_succ hj) fun i hi => by
          simpa [Function.iterate_succ_apply] using huniq (i + 1) (Nat.succ_lt_succ hi)
        rw [hres]; exact (hgm_run bitsRest).2 j' (by simp [bitsRest]; omega)
    · simp only [greedyMinorityRun, hempty, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih'.1, fun j hj huniq => ?_⟩
      cases j with
      | zero =>
        have h0 : s₀ = params.1.2 := (huniq 0 hj).mpr rfl
        have hite : (if decide (s₀ = params.1.2) = true then (greedyMinorityStep bit0 active).1
            else ans) = (greedyMinorityStep bit0 active).1 := by simp [h0]
        rw [hite, List.getD_cons_zero]
        exact dyadicRoundStep_iterate_ans_of_ne params m (Cslib.BitString.increment s₀)
          (greedyMinorityStep bit0 active).2 (greedyMinorityStep bit0 active).1 fun i hi heq => by
            have := (huniq (i + 1) (Nat.succ_lt_succ hi)).mp (by
              simpa [Function.iterate_succ_apply] using heq); omega
      | succ j' =>
        simp only [List.getD_cons_succ]
        exact ih'.2 j' (Nat.lt_of_succ_lt_succ hj) fun i hi => by
          simpa [Function.iterate_succ_apply] using huniq (i + 1) (Nat.succ_lt_succ hi)

private theorem length_encList_tagged_le (f : List Bool → Bool) (L : List (List Bool)) :
    (encList (encProd encBool encBits) (L.map fun a => (f a, a))).length ≤
      L.length * (4 * listMax List.length L + 12) := by
  induction L with
  | nil => simp [encList_nil]
  | cons u rest ih =>
    rw [List.map_cons, encList_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hu : u.length ≤ listMax List.length (u :: rest) := le_listMax (List.mem_cons_self ..)
    have hr : listMax List.length rest ≤ listMax List.length (u :: rest) :=
      listMax_le fun v hv => le_listMax (List.mem_cons_of_mem _ hv)
    have hf : (delimit (encProd encBool encBits (f u, u))).length ≤
        4 * listMax List.length (u :: rest) + 12 := by
      enc_len
    have ih' := ih.trans (Nat.mul_le_mul_left rest.length (by omega :
      4 * listMax List.length rest + 12 ≤ 4 * listMax List.length (u :: rest) + 12))
    omega

private theorem dyadicRoundStep_sub_bounds (Dc Dm Df : ℕ) (st : RoundState) :
    let D := max Dc (max Dm Df) + 2
    let g := st.params.1.1; let posBits := st.params.1.2
    let ra := st.params.2.1; let J := st.params.2.2
    let s := st.pos; let act := st.active
    let key : CandKey := ((g, s), st.params.2)
    let tagged := act.map fun a => (candEval g s ra J a, a)
    let Y := (J + 1) * (Nat.log 2 (J + 1) + 1)
    let U := g.length + s.length + ra +
      (Nat.log 2 (act.length + 1) + listMax List.length act + 1) ^ D +
      (listMax (fun u => (u.drop ra).length) act + 1) ^ D * Y
    (encCandKey key).length ≤ 48 * U ∧
    (encList (encProd encBool encBits) tagged).length ≤ 16 * ((act.length + 1) * U) ∧
    (act.length + 1) * ((encCandKey key).length +
      listMax (fun a => (g.length + s.length + ra + a.length + ((a.drop ra).length + 1) ^ Dc * Y +
        (encProd encCandKey encBits (key, a)).length) + (encBits a).length) act + 1) ≤
      153 * ((act.length + 1) * U) ∧
    (tagged.length + 1) * (Nat.log 2 (tagged.length + 1) +
      listMax (fun p : Bool × List Bool => p.2.length) tagged + 1) ^ Dm ≤
      (act.length + 1) * U ∧
    (tagged.length + 1) * (listMax (fun p : Bool × List Bool => p.2.length) tagged + 1) ^ Df ≤
      (act.length + 1) * U ∧
    (encProd encBits encBits (s, posBits)).length ≤ 2 * (s.length + posBits.length + 1) ^ 2 ∧
    (s.length + 1) * (s.length + posBits.length + 1) ≤ (s.length + posBits.length + 1) ^ 2 ∧
    1 ≤ (act.length + 1) * U := by
  rcases st with ⟨⟨⟨g, posBits⟩, ⟨ra, J⟩⟩, s, act, _⟩
  dsimp only
  set D := max Dc (max Dm Df) + 2
  set key : CandKey := ((g, s), (ra, J))
  set tagged := act.map fun a => (candEval g s ra J a, a)
  set Y := (J + 1) * (Nat.log 2 (J + 1) + 1)
  set W := Nat.log 2 (act.length + 1) + listMax List.length act + 1
  set B := listMax (fun u => (u.drop ra).length) act + 1
  set U := g.length + s.length + ra + W ^ D + B ^ D * Y
  have hWpos : 1 ≤ W ^ D := Nat.one_le_pow _ _ (by omega)
  have hWD1 : W ≤ W ^ D := Nat.le_self_pow (by omega) W
  have hBDY : Y ≤ B ^ D * Y := Nat.le_mul_of_pos_left Y (Nat.one_le_pow _ _ (by omega))
  have hlen_J := length_encNat_le_of_lt_two_pow
    ((Nat.lt_succ_self J).trans (Nat.lt_pow_succ_log_self (by decide) (J + 1)))
  have hlogY : Nat.log 2 (J + 1) + 1 ≤ Y := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hlen_key : (encCandKey key).length ≤ 48 * U := by
    have h1 : (encCandKey key).length ≤
        8 * (g.length + s.length + ra + (Nat.log 2 (J + 1) + 1) + 4) := by
      enc_len [encCandKey, key] at hlen_J ⊢
    omega
  have htagged_len : tagged.length = act.length := List.length_map _
  have htagged_max : listMax (fun p : Bool × List Bool => p.2.length) tagged ≤
      listMax List.length act := listMax_le fun p hp => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp; exact le_listMax hu
  have htagged_le : (encList (encProd encBool encBits) tagged).length ≤
      16 * ((act.length + 1) * U) :=
    calc _ ≤ (act.length + 1) * (4 * listMax List.length act + 12) :=
          (length_encList_tagged_le _ act).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      _ ≤ (act.length + 1) * (16 * U) := Nat.mul_le_mul_left _ (by omega)
      _ = 16 * ((act.length + 1) * U) := by ring
  have hcb_max : listMax (fun a =>
      (g.length + s.length + ra + a.length + ((a.drop ra).length + 1) ^ Dc * Y +
        (encProd encCandKey encBits (key, a)).length) + (encBits a).length) act ≤ 104 * U :=
    listMax_le fun u hu => by
      have huW : u.length ≤ W := (le_listMax (f := List.length) hu).trans (by omega)
      have huB : (u.drop ra).length + 1 ≤ B :=
        Nat.succ_le_succ (le_listMax (f := fun v : List Bool => (v.drop ra).length) hu)
      have hBD : ((u.drop ra).length + 1) ^ Dc * Y ≤ B ^ D * Y :=
        Nat.mul_le_mul_right Y ((Nat.pow_le_pow_left huB Dc).trans
          (Nat.pow_le_pow_right (by omega) (by omega)))
      enc_len
  have hmap_prod : (act.length + 1) * ((encCandKey key).length +
      listMax (fun a => (g.length + s.length + ra + a.length + ((a.drop ra).length + 1) ^ Dc * Y +
        (encProd encCandKey encBits (key, a)).length) + (encBits a).length) act + 1) ≤
      153 * ((act.length + 1) * U) :=
    (Nat.mul_le_mul_left _ (by omega : _ ≤ 153 * U)).trans_eq (by ring)
  have hmul_m : (tagged.length + 1) * (Nat.log 2 (tagged.length + 1) +
      listMax (fun p : Bool × List Bool => p.2.length) tagged + 1) ^ Dm ≤
      (act.length + 1) * U := by
    have h1 : Nat.log 2 (tagged.length + 1) +
        listMax (fun p : Bool × List Bool => p.2.length) tagged + 1 ≤ W := by
      rw [htagged_len]; omega
    have hW1 : (Nat.log 2 (tagged.length + 1) +
        listMax (fun p : Bool × List Bool => p.2.length) tagged + 1) ^ Dm ≤ U :=
      ((Nat.pow_le_pow_left h1 Dm).trans
        (Nat.pow_le_pow_right (by omega : 1 ≤ W) (by omega : Dm ≤ D))).trans (by omega)
    calc (tagged.length + 1) * _ ≤ (tagged.length + 1) * U := Nat.mul_le_mul_left _ hW1
      _ = (act.length + 1) * U := by rw [htagged_len]
  have hmul_f : (tagged.length + 1) *
      (listMax (fun p : Bool × List Bool => p.2.length) tagged + 1) ^ Df ≤
      (act.length + 1) * U := by
    have h1 : listMax (fun p : Bool × List Bool => p.2.length) tagged + 1 ≤ W := by omega
    have hW1 : (listMax (fun p : Bool × List Bool => p.2.length) tagged + 1) ^ Df ≤ U :=
      ((Nat.pow_le_pow_left h1 Df).trans
        (Nat.pow_le_pow_right (by omega : 1 ≤ W) (by omega : Df ≤ D))).trans (by omega)
    calc (tagged.length + 1) * _ ≤ (tagged.length + 1) * U := Nat.mul_le_mul_left _ hW1
      _ = (act.length + 1) * U := by rw [htagged_len]
  have hsub7 : (encProd encBits encBits (s, posBits)).length ≤
      2 * (s.length + posBits.length + 1) ^ 2 := by
    have h2 : s.length + posBits.length + 1 ≤ (s.length + posBits.length + 1) ^ 2 :=
      Nat.le_self_pow (by decide : 2 ≠ 0) _
    enc_len
  have hprod_eq : (s.length + 1) * (s.length + posBits.length + 1) ≤
      (s.length + posBits.length + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨hlen_key, htagged_le, hmap_prod, hmul_m, hmul_f, hsub7, hprod_eq,
    Nat.mul_pos (Nat.succ_pos _) (by omega)⟩

private theorem exists_computableInO_dyadicRoundStep :
    ∃ D : ℕ, 2 ≤ D ∧ ComputableInOWithOutput dyadicRoundStep encRoundState encRoundState
      (fun st => (encRoundState st).length +
        (st.pos.length + st.params.1.2.length + 1) ^ 2 +
        (st.active.length + 1) *
          (st.params.1.1.length + st.pos.length + st.params.2.1 +
            (Nat.log 2 (st.active.length + 1) + listMax List.length st.active + 1) ^ D +
            (listMax (fun u => (u.drop st.params.2.1).length) st.active + 1) ^ D *
              ((st.params.2.2 + 1) * (Nat.log 2 (st.params.2.2 + 1) + 1))))
      (fun st => (encRoundState st).length +
        (st.pos.length + st.params.1.2.length + 1) ^ 2 +
        (st.active.length + 1) *
          (st.params.1.1.length + st.pos.length + st.params.2.1 +
            (Nat.log 2 (st.active.length + 1) + listMax List.length st.active + 1) ^ D +
            (listMax (fun u => (u.drop st.params.2.1).length) st.active + 1) ^ D *
              ((st.params.2.2 + 1) * (Nat.log 2 (st.params.2.2 + 1) + 1)))) := by
  obtain ⟨Dc, hcand⟩ := exists_computableInO_candEval
  obtain ⟨Dm, hmin⟩ := exists_computableInO_minorityBit
  obtain ⟨Df, hfilt⟩ := exists_computableInO_filterMatched
  have hmap :=
    computableInO_streamMapWith_inO (hcand.prod (ComputableInOWithOutput.snd encCandKey encBits))
  have hparams := encRoundState_params_inO
  have hs := encRoundState_pos_inO
  have hact := encRoundState_active_inO
  have hans := encRoundState_answer_inO
  have hg := (ComputableInOWithOutput.fst encBits encBits).comp_linear
    ((ComputableInOWithOutput.fst (encProd encBits encBits) (encProd encUnary encNat)).comp_linear
      hparams)
  have hpos := (ComputableInOWithOutput.snd encBits encBits).comp_linear
    ((ComputableInOWithOutput.fst (encProd encBits encBits) (encProd encUnary encNat)).comp_linear
      hparams)
  have hraJ :=
    (ComputableInOWithOutput.snd (encProd encBits encBits) (encProd encUnary encNat)).comp_linear
    hparams
  have htagged := hmap.comp (((hg.prod hs).prod hraJ).prod hact)
  have hchosen := hmin.comp htagged
  have hnextAct := hfilt.comp (hchosen.prod htagged)
  have hinc := ComputableInDegree.increment.inO_one.comp_linear hs
  have hnextAns := (ComputableInOWithOutput.eq' hs hpos).ite hchosen hans
  have hall := encRoundState_mk_inO hparams hinc hnextAct hnextAns
  set D := max Dc (max Dm Df) + 2
  refine ⟨D, by omega, (hall.of_enc_eq (g := dyadicRoundStep) fun _ => rfl).mono 1024
    (fun st => ?_) fun st => ?_⟩
  all_goals
    obtain ⟨hlen_key, htagged_le, hmap_prod, hmul_m, hmul_f, hsub7, hprod_eq, h1_act⟩ :=
      dyadicRoundStep_sub_bounds Dc Dm Df st
    set U := st.params.1.1.length + st.pos.length + st.params.2.1 +
      (Nat.log 2 (st.active.length + 1) + listMax List.length st.active + 1) ^ D +
      (listMax (fun u => (u.drop st.params.2.1).length) st.active + 1) ^ D *
        ((st.params.2.2 + 1) * (Nat.log 2 (st.params.2.2 + 1) + 1))
    have hU_goal : U ≤ (st.active.length + 1) * U := Nat.le_mul_of_pos_left U (Nat.succ_pos _)
    have hWDm_le := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hmul_m
    have hWDf_le := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hmul_f
    have hsub1 := encRoundState_params_length_le st
    have hsub2 : (encProd encBits encBits st.params.1).length ≤
        (encBlockParams st.params).length := by enc_len [encBlockParams]
    have hsub5 := encRoundState_active_length_le st
    have hsub6 : st.pos.length ≤ (encRoundState st).length := encRoundState_pos_length_le st
    have hpair_f : (encProd encBool (encList (encProd encBool encBits))
        (minorityBit (st.active.map fun a =>
            (candEval st.params.1.1 st.pos st.params.2.1 st.params.2.2 a, a)),
          st.active.map fun a =>
            (candEval st.params.1.1 st.pos st.params.2.1 st.params.2.2 a, a))).length ≤
        16 * ((st.active.length + 1) * U) + 4 := by enc_len
    have hpair_ka : (encProd encCandKey (encList encBits) (((st.params.1.1, st.pos), st.params.2),
        st.active)).length ≤ 96 * ((st.active.length + 1) * U) + (encRoundState st).length + 1 := by
      enc_len
    simp only [Function.comp_apply, encBits_apply] at hmap_prod ⊢
    change _ ≤ 1024 * _
    split_ifs <;> omega

private def roundStateWeight (Dr : ℕ) (st : RoundState) : ℕ :=
  st.params.1.1.length + st.params.1.2.length + st.pos.length + st.params.2.1 +
    (st.pos.length + st.params.1.2.length + 1) ^ 2 +
    (Nat.log 2 (st.active.length + 1) + listMax List.length st.active + 1) ^ Dr +
    (listMax (fun u => (u.drop st.params.2.1).length) st.active + 1) ^ Dr *
      ((st.params.2.2 + 1) * (Nat.log 2 (st.params.2.2 + 1) + 1)) + 8

private theorem length_encRoundState_iterate_le (st : RoundState) (m : ℕ) :
    (encRoundState (dyadicRoundStep^[m] st)).length ≤
      32 * (st.params.1.1.length + st.params.1.2.length + st.pos.length + st.params.2.1 +
        (Nat.log 2 (st.params.2.2 + 1) + 1) +
        (st.active.length / 2 ^ m) * (listMax List.length st.active + 1) + 8) := by
  have hp1 := dyadicRoundStep_iterate_params st m
  have hs1 := dyadicRoundStep_iterate_s_length st m
  have hact_le := dyadicRoundStep_iterate_active_length_le st m
  have hmax_le : listMax List.length (dyadicRoundStep^[m] st).active ≤
      listMax List.length st.active :=
    listMax_le fun u hu => le_listMax (dyadicRoundStep_iterate_active_mem st m hu)
  have henc_act : (encList encBits (dyadicRoundStep^[m] st).active).length ≤
      2 * ((st.active.length / 2 ^ m) * (listMax List.length st.active + 1)) := by
    have h1 : (encList encBits (dyadicRoundStep^[m] st).active).length ≤
        (st.active.length / 2 ^ m) * (2 * listMax List.length st.active + 2) :=
      (length_encList_bits_le_listMax _).trans (Nat.mul_le_mul hact_le (by omega))
    exact h1.trans_eq (by ring)
  have hlen_J := length_encNat_le_of_lt_two_pow
    ((Nat.lt_succ_self st.params.2.2).trans
      (Nat.lt_pow_succ_log_self (by decide) (st.params.2.2 + 1)))
  enc_len [encRoundState_apply, encRoundStateFields, encBlockParams, hp1, hs1]

private theorem dyadicRoundStep_iterate_bounds {Dr : ℕ} (hDr2 : 2 ≤ Dr) (st : RoundState) (i : ℕ) :
    (encRoundState (dyadicRoundStep^[i] st)).length ≤
      64 * ((st.active.length / 2 ^ i + 1) * roundStateWeight Dr st) ∧
    (encRoundState (dyadicRoundStep^[i + 1] st)).length ≤
      64 * ((st.active.length / 2 ^ i + 1) * roundStateWeight Dr st) ∧
    ((dyadicRoundStep^[i] st).pos.length + (dyadicRoundStep^[i] st).params.1.2.length + 1) ^ 2 +
      ((dyadicRoundStep^[i] st).active.length + 1) *
        ((dyadicRoundStep^[i] st).params.1.1.length + (dyadicRoundStep^[i] st).pos.length +
          (dyadicRoundStep^[i] st).params.2.1 +
          (Nat.log 2 ((dyadicRoundStep^[i] st).active.length + 1) +
            listMax List.length (dyadicRoundStep^[i] st).active + 1) ^ Dr +
          (listMax (fun u => (u.drop (dyadicRoundStep^[i] st).params.2.1).length)
            (dyadicRoundStep^[i] st).active + 1) ^ Dr *
            (((dyadicRoundStep^[i] st).params.2.2 + 1) *
              (Nat.log 2 ((dyadicRoundStep^[i] st).params.2.2 + 1) + 1))) ≤
      2 * ((st.active.length / 2 ^ i + 1) * roundStateWeight Dr st) := by
  set W0 := Nat.log 2 (st.active.length + 1) + listMax List.length st.active + 1
  set B0 := listMax (fun u => (u.drop st.params.2.1).length) st.active + 1
  set Y0 := (st.params.2.2 + 1) * (Nat.log 2 (st.params.2.2 + 1) + 1)
  set Z := roundStateWeight Dr st
  have hZ_def : Z = st.params.1.1.length + st.params.1.2.length + st.pos.length + st.params.2.1 +
      (st.pos.length + st.params.1.2.length + 1) ^ 2 + W0 ^ Dr + B0 ^ Dr * Y0 + 8 := rfl
  have hp1 := dyadicRoundStep_iterate_params st i
  have hs1 := dyadicRoundStep_iterate_s_length st i
  have hact_le := dyadicRoundStep_iterate_active_length_le st i
  have hact_orig := hact_le.trans (Nat.div_le_self _ _)
  have hmax_le : listMax List.length (dyadicRoundStep^[i] st).active ≤
      listMax List.length st.active :=
    listMax_le fun u hu => le_listMax (dyadicRoundStep_iterate_active_mem st i hu)
  have hdrop_le : listMax (fun u => (u.drop st.params.2.1).length) (dyadicRoundStep^[i] st).active ≤
      listMax (fun u => (u.drop st.params.2.1).length) st.active :=
    listMax_le fun u hu => le_listMax (f := fun v : List Bool => (v.drop st.params.2.1).length)
      (dyadicRoundStep_iterate_active_mem st i hu)
  have hW0_le : listMax List.length st.active + 1 ≤ W0 ^ Dr := by
    have := Nat.le_self_pow (by omega : Dr ≠ 0) W0; omega
  have hlogY0 : Nat.log 2 (st.params.2.2 + 1) + 1 ≤ B0 ^ Dr * Y0 :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_left Y0 (Nat.one_le_pow _ _ (by omega)))
  have hZ_le : Z ≤ (st.active.length / 2 ^ i + 1) * Z := Nat.le_mul_of_pos_left Z (Nat.succ_pos _)
  have hW_Z : (st.active.length / 2 ^ i + 1) * W0 ^ Dr ≤ (st.active.length / 2 ^ i + 1) * Z :=
    Nat.mul_le_mul_left _ (by omega)
  have hst_bound (m : ℕ) (hm : st.active.length / 2 ^ m ≤ st.active.length / 2 ^ i) :
      (encRoundState (dyadicRoundStep^[m] st)).length ≤
        64 * ((st.active.length / 2 ^ i + 1) * Z) := by
    have hmul := (Nat.mul_le_mul (hm.trans (Nat.le_succ _)) hW0_le).trans hW_Z
    exact (length_encRoundState_iterate_le st m).trans (by omega)
  have hdiv_succ : st.active.length / 2 ^ (i + 1) ≤ st.active.length / 2 ^ i :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (Nat.le_succ i)) (Nat.two_pow_pos i)
  refine ⟨hst_bound i le_rfl, hst_bound (i + 1) hdiv_succ, ?_⟩
  rw [hp1, hs1]
  have hW_i : (Nat.log 2 ((dyadicRoundStep^[i] st).active.length + 1) +
      listMax List.length (dyadicRoundStep^[i] st).active + 1) ^ Dr ≤ W0 ^ Dr :=
    Nat.pow_le_pow_left (by
      have := Nat.log_mono_right (b := 2) (Nat.add_le_add_right hact_orig 1); omega) Dr
  have hB_i :
      (listMax (fun u => (u.drop st.params.2.1).length) (dyadicRoundStep^[i] st).active + 1) ^ Dr ≤
      B0 ^ Dr := Nat.pow_le_pow_left (by omega) Dr
  have hsq_le : (st.pos.length + st.params.1.2.length + 1) ^ 2 ≤
      (st.active.length / 2 ^ i + 1) * Z :=
    (by omega : (st.pos.length + st.params.1.2.length + 1) ^ 2 ≤ Z).trans hZ_le
  have hstep_le : ((dyadicRoundStep^[i] st).active.length + 1) *
      (st.params.1.1.length + st.pos.length + st.params.2.1 +
        (Nat.log 2 ((dyadicRoundStep^[i] st).active.length + 1) +
          listMax List.length (dyadicRoundStep^[i] st).active + 1) ^ Dr +
        (listMax (fun u => (u.drop st.params.2.1).length)
          (dyadicRoundStep^[i] st).active + 1) ^ Dr * Y0) ≤
      (st.active.length / 2 ^ i + 1) * Z :=
    Nat.mul_le_mul (by omega) (by have := Nat.mul_le_mul_right Y0 hB_i; omega)
  exact (Nat.add_le_add hsq_le hstep_le).trans_eq (by rw [two_mul])

private theorem exists_computableInO_dyadicBlockRun :
    ∃ Dr : ℕ, 2 ≤ Dr ∧ ComputableInOWithOutput (fun p : RoundState × ℕ => dyadicRoundStep^[p.2] p.1)
      (encProd encRoundState encUnary) encRoundState
      (fun p =>
        (∑ i ∈ Finset.range p.2, 256 * (p.1.active.length / 2 ^ i + 1) * roundStateWeight Dr p.1) +
        32 * (p.1.params.1.1.length + p.1.params.1.2.length + p.1.pos.length + p.1.params.2.1 +
          (Nat.log 2 (p.1.params.2.2 + 1) + 1) +
          (p.1.active.length + 1) * (listMax List.length p.1.active + 1) + 8) + 1)
      (fun p =>
        256 * (p.1.active.length + 1) * roundStateWeight Dr p.1 +
        32 * (p.1.params.1.1.length + p.1.params.1.2.length + p.1.pos.length + p.1.params.2.1 +
          (Nat.log 2 (p.1.params.2.2 + 1) + 1) +
          (p.1.active.length + 1) * (listMax List.length p.1.active + 1) + 8) + 1) := by
  obtain ⟨Dr, hDr2, hround⟩ := exists_computableInO_dyadicRoundStep
  refine ⟨Dr, hDr2, computableInO_iterate_unary_sum (enc := encRoundState) hround
    (fun p i _ => ?_) (fun p i _ => ?_) (fun p i _ => ?_)⟩
  · obtain ⟨h1, h2, h3⟩ := dyadicRoundStep_iterate_bounds hDr2 p.1 i
    have hZ : 8 ≤ roundStateWeight Dr p.1 := by unfold roundStateWeight; omega
    have hpos : 1 ≤ (p.1.active.length / 2 ^ i + 1) * roundStateWeight Dr p.1 :=
      Nat.mul_pos (Nat.succ_pos _) (by omega)
    have hassoc : 256 * (p.1.active.length / 2 ^ i + 1) * roundStateWeight Dr p.1 =
        256 * ((p.1.active.length / 2 ^ i + 1) * roundStateWeight Dr p.1) := by ring
    omega
  · obtain ⟨h1, -, h3⟩ := dyadicRoundStep_iterate_bounds hDr2 p.1 i
    have hdiv := Nat.mul_le_mul_right (roundStateWeight Dr p.1)
      (Nat.add_le_add_right (Nat.div_le_self p.1.active.length (2 ^ i)) 1)
    have hassoc : 256 * (p.1.active.length + 1) * roundStateWeight Dr p.1 =
        256 * ((p.1.active.length + 1) * roundStateWeight Dr p.1) := by ring
    omega
  · have hdiv : p.1.active.length / 2 ^ i ≤ p.1.active.length + 1 :=
      (Nat.div_le_self _ _).trans (Nat.le_succ _)
    exact (length_encRoundState_iterate_le p.1 i).trans (Nat.mul_le_mul_left 32 (by
      have := Nat.mul_le_mul_right (listMax List.length p.1.active + 1) hdiv; omega))

end AdviceTime

open AdviceTime

/-! ### 6. Full dyadic-block diagonal (`adviceTimeDiagonal`) and native `MultiTapeTM` bound -/

/-- The dyadic-block local `Missing-String` diagonal function for clock `J`, advice excess `α`,
and description-length cap `β` ([Vyas and Williams][VyasWilliams2023]). -/
def adviceTimeDiagonal (J α β : ℕ → ℕ) (x : List Bool) : Bool :=
  let n := x.length
  let a := α n
  let b := β n
  let r := dyadicBlockExp a b
  if decide (r ≤ n) then
    let g := x.take (n - r)
    let posBits := x.drop (n - r)
    let ra := r + a
    let w := ra + b + 1
    let init : RoundState :=
      ⟨((g, posBits), (ra, J n)), List.replicate r false, allBitStrings w, false⟩
    (dyadicRoundStep^[2 ^ r] init).answer
  else
    false

/-- Below the dyadic-block length threshold `dyadicBlockExp (α x.length) (β x.length)`,
`adviceTimeDiagonal J α β x` evaluates to `false`. -/
theorem adviceTimeDiagonal_eq_false_of_lt {J α β : ℕ → ℕ} {x : List Bool}
    (h : x.length < dyadicBlockExp (α x.length) (β x.length)) :
    adviceTimeDiagonal J α β x = false := by
  unfold adviceTimeDiagonal
  simp only [decide_eq_true_eq, Nat.not_le.mpr h, ↓reduceIte]

/-- On the empty input `[]`, `adviceTimeDiagonal J α β []` evaluates to `false` since
`dyadicBlockExp (α 0) (β 0) ≥ 2`. -/
@[simp] theorem adviceTimeDiagonal_nil (J α β : ℕ → ℕ) :
    adviceTimeDiagonal J α β [] = false := by
  have h2 : 2 ≤ dyadicBlockExp (α 0) (β 0) := by
    unfold dyadicBlockExp
    omega
  exact adviceTimeDiagonal_eq_false_of_lt (by simp; omega)

/-- `adviceTimeDiagonal J α β x` depends on `J`, `α`, and `β` only at `x.length`. -/
theorem adviceTimeDiagonal_congr {J J' α α' β β' : ℕ → ℕ} {x : List Bool}
    (hJ : J x.length = J' x.length) (hα : α x.length = α' x.length)
    (hβ : β x.length = β' x.length) :
    adviceTimeDiagonal J α β x = adviceTimeDiagonal J' α' β' x := by
  unfold adviceTimeDiagonal
  simp only [hJ, hα, hβ]

/-- Active-branch defining equation for `adviceTimeDiagonal`: when
`r := dyadicBlockExp (α x.length) (β x.length) ≤ x.length`, `adviceTimeDiagonal J α β x` equals
bit `Cslib.BitString.lsbValue (x.drop (x.length - r))` of `greedyMinorityRun` over all
length-`(r + α x.length + β x.length + 1)` candidate bitstrings simulated for `J x.length` steps of
the universal Turing machine. -/
theorem adviceTimeDiagonal_eq_of_le {J α β : ℕ → ℕ} {x : List Bool}
    (h : dyadicBlockExp (α x.length) (β x.length) ≤ x.length) :
    adviceTimeDiagonal J α β x =
      (greedyMinorityRun
        ((List.range (2 ^ dyadicBlockExp (α x.length) (β x.length))).map fun i u =>
          AdviceTime.candEval
            (x.take (x.length - dyadicBlockExp (α x.length) (β x.length)))
            (Cslib.BitString.increment^[i]
              (List.replicate (dyadicBlockExp (α x.length) (β x.length)) false))
            (dyadicBlockExp (α x.length) (β x.length) + α x.length) (J x.length) u)
        (Cslib.BitString.enumList
          (dyadicBlockExp (α x.length) (β x.length) +
            α x.length + β x.length + 1))).1.getD
        (Cslib.BitString.lsbValue
          (x.drop (x.length - dyadicBlockExp (α x.length) (β x.length)))) false := by
  set n := x.length
  set a := α n
  set b := β n
  set r := dyadicBlockExp a b
  set posBits := x.drop (n - r)
  set j := Cslib.BitString.lsbValue posBits
  have hpos_len : posBits.length = r := by
    simp only [posBits, List.length_drop]; omega
  have hj_lt : j < 2 ^ r := by
    simpa only [hpos_len] using Cslib.BitString.lsbValue_lt posBits
  have huniq : ∀ i < 2 ^ r,
      Cslib.BitString.increment^[i] (List.replicate r false) = posBits ↔ i = j := by
    intro i hi
    constructor
    · intro heq
      have hi_v := (Cslib.BitString.iterate_increment r i hi).1
      rw [heq] at hi_v
      exact hi_v.symm
    · rintro rfl
      simpa only [j, hpos_len] using Cslib.BitString.iterate_increment_lsbValue posBits
  unfold adviceTimeDiagonal
  simp only [n, a, b, r, decide_eq_true h, ↓reduceIte]
  rw [← allBitStrings_eq_enumList]
  exact (dyadicRoundStep_iterate_eq_greedyMinorityRun
    ((x.take (n - r), posBits), (r + a, J n))
    (List.replicate r false) (allBitStrings (r + a + b + 1)) false (2 ^ r)).2
    j hj_lt huniq

private def diagInitState (J α β : ℕ → ℕ) (x : List Bool) : RoundState :=
  let n := x.length
  let a := α n
  let b := β n
  let r := dyadicBlockExp a b
  ⟨((x.take (n - r), x.drop (n - r)), (r + a, J n)),
    List.replicate r false, allBitStrings (r + a + b + 1), false⟩

private def diagInitB (J α β : ℕ → ℕ) (x : List Bool) : ℕ :=
  let n := x.length
  let a := α n
  let b := β n
  let r := dyadicBlockExp a b
  let w := r + a + b + 1
  32 * ((x.take (n - r)).length + (x.drop (n - r)).length +
    (List.replicate r false).length + (r + a) + (Nat.log 2 (J n + 1) + 1) +
    ((allBitStrings w).length + 1) * (listMax List.length (allBitStrings w) + 1) + 8)

private theorem dyadicBlock_two_pow_w_le (a b : ℕ) :
    let r := dyadicBlockExp a b
    let u := a + b + 2
    2 ^ (r + a + b + 1) ≤ 8 * u * 2 ^ (a + b) := by
  dsimp only
  have h1 : 2 ^ (dyadicBlockExp a b + a + b + 1) =
      2 * 2 ^ dyadicBlockExp a b * 2 ^ (a + b) := by
    rw [show dyadicBlockExp a b + a + b + 1 = 1 + dyadicBlockExp a b + (a + b) by omega,
      pow_add, pow_add]; ring
  have h2 : 2 * 2 ^ dyadicBlockExp a b ≤ 8 * (a + b + 2) := by
    have := dyadicBlockLen_le a b; unfold dyadicBlockLen at this; omega
  rw [h1]; exact (Nat.mul_le_mul_right (2 ^ (a + b)) h2).trans_eq (by ring)

private theorem diagInitZ_le (Da Dr Dlog : ℕ) (hDr2 : 2 ≤ Dr)
    (J α β : ℕ → ℕ) (x : List Bool) :
    let k := Da + Dr + Dlog + 3
    let n := x.length; let a := α n; let b := β n; let u := a + b + 2
    let Y := (J n + 1) * (Nat.log 2 (J n + 1) + 1)
    roundStateWeight Dr (diagInitState J α β x) ≤
      (8 ^ Dr + 2 ^ Dr + 32) * (n + u ^ k + (b + 1) ^ k * Y) := by
  intro k n a b u Y
  set r := dyadicBlockExp a b
  set w := r + a + b + 1
  have h8Dr : 1 ≤ 8 ^ Dr := Nat.one_le_pow _ _ (by decide)
  have h2Dr : 1 ≤ 2 ^ Dr := Nat.one_le_pow _ _ (by decide)
  have hr_le : r ≤ u + 1 := by
    unfold r dyadicBlockExp
    have := Nat.log_lt_self 2 (by omega : a + b + 2 ≠ 0)
    omega
  have hw_le : w ≤ 3 * u := by omega
  have hlog_all : Nat.log 2 ((allBitStrings w).length + 1) ≤ w + 1 := by
    rw [length_allBitStrings]
    have h2w_ge : 2 ≤ 2 ^ w :=
      (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hlt : 2 ^ w + 1 < 2 ^ (w + 1) := by
      have hpow : 2 ^ (w + 1) = 2 ^ w * 2 := pow_succ 2 w
      omega
    exact Nat.le_of_lt (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) hlt)
  have hmax_all : listMax List.length (allBitStrings w) ≤ w :=
    listMax_le fun v hv => ((mem_allBitStrings_iff w v).mp hv).le
  have hdrop_all : listMax (fun v => (v.drop (r + a)).length) (allBitStrings w) ≤ b + 1 :=
    listMax_le fun v hv => by
      have hvlen := (mem_allBitStrings_iff w v).mp hv
      simp only [List.length_drop, hvlen, w]
      omega
  have hW_bound : (Nat.log 2 ((allBitStrings w).length + 1) +
      listMax List.length (allBitStrings w) + 1) ^ Dr ≤ 8 ^ Dr * u ^ k :=
    ((Nat.pow_le_pow_left (by omega) Dr).trans_eq (mul_pow 8 u Dr)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hB_bound : (listMax (fun v => (v.drop (r + a)).length) (allBitStrings w) + 1) ^ Dr * Y ≤
      2 ^ Dr * ((b + 1) ^ k * Y) := by
    have hB : (listMax (fun v => (v.drop (r + a)).length) (allBitStrings w) + 1) ^ Dr ≤
        2 ^ Dr * (b + 1) ^ k :=
      ((Nat.pow_le_pow_left (by omega) Dr).trans_eq (mul_pow 2 (b + 1) Dr)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos b) (by omega)))
    exact (Nat.mul_le_mul_right Y hB).trans_eq (by ring)
  have hu_k : u ≤ u ^ k := Nat.le_self_pow (by omega) u
  have h1_uk : 1 ≤ u ^ k := Nat.one_le_pow _ _ (by omega)
  have hpos_len : (x.drop (n - r)).length ≤ r := by
    simp only [List.length_drop]
    omega
  have hg_len : (x.take (n - r)).length ≤ n := by
    simp only [List.length_take]
    omega
  have hs_len0 : (List.replicate r false).length = r := List.length_replicate
  have hr2_le : ((List.replicate r false).length + (x.drop (n - r)).length + 1) ^ 2 ≤ 16 * u ^ k :=
    calc _ ≤ (4 * u) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 16 * u ^ 2 := by ring
      _ ≤ 16 * u ^ k := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by omega) (by omega))
  have hsum : roundStateWeight Dr (diagInitState J α β x) ≤
      n + 8 ^ Dr * u ^ k + 2 ^ Dr * ((b + 1) ^ k * Y) + 32 * u ^ k := by
    dsimp only [roundStateWeight, diagInitState]
    change (x.take (n - r)).length + (x.drop (n - r)).length + (List.replicate r false).length +
        (r + a) + ((List.replicate r false).length + (x.drop (n - r)).length + 1) ^ 2 +
        (Nat.log 2 ((allBitStrings w).length + 1) +
          listMax List.length (allBitStrings w) + 1) ^ Dr +
        (listMax (fun v => (v.drop (r + a)).length) (allBitStrings w) + 1) ^ Dr * Y + 8 ≤ _
    omega
  have hdist : (8 ^ Dr + 2 ^ Dr + 32) * (n + u ^ k + (b + 1) ^ k * Y) =
      (8 ^ Dr + 2 ^ Dr + 32) * n + 8 ^ Dr * u ^ k + 2 ^ Dr * u ^ k + 32 * u ^ k +
      8 ^ Dr * ((b + 1) ^ k * Y) + 2 ^ Dr * ((b + 1) ^ k * Y) + 32 * ((b + 1) ^ k * Y) := by ring
  have hn_le : n ≤ (8 ^ Dr + 2 ^ Dr + 32) * n :=
    Nat.le_mul_of_pos_left n (by omega)
  omega

private theorem diagInitB_le (Da Dr Dlog : ℕ) (J α β : ℕ → ℕ) (x : List Bool) :
    let k := Da + Dr + Dlog + 3
    let n := x.length; let a := α n; let b := β n; let u := a + b + 2
    let Y := (J n + 1) * (Nat.log 2 (J n + 1) + 1)
    let T := u * 2 ^ (a + b) * (n + u ^ k + (b + 1) ^ k * Y)
    diagInitB J α β x ≤ 1600 * T := by
  intro k n a b u Y T
  set r := dyadicBlockExp a b
  set w := r + a + b + 1
  have h1_u2 : 1 ≤ u * 2 ^ (a + b) := Nat.mul_pos (by omega) Nat.one_le_two_pow
  have hr_le : r ≤ u + 1 := by
    unfold r dyadicBlockExp; have := Nat.log_lt_self 2 (by omega : a + b + 2 ≠ 0); omega
  have hu_k : u ≤ u ^ k := Nat.le_self_pow (by omega) u
  have h1_uk : 1 ≤ u ^ k := Nat.one_le_pow _ _ (by omega)
  have hlogY_bk : Nat.log 2 (J n + 1) + 1 ≤ (b + 1) ^ k * Y :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_left Y (Nat.one_le_pow _ _ (Nat.succ_pos b)))
  have h2w_succ : 2 ^ w + 1 ≤ 9 * (u * 2 ^ (a + b)) := by
    have h1 : 2 ^ w ≤ 8 * u * 2 ^ (a + b) := dyadicBlock_two_pow_w_le a b
    have hEq : 8 * u * 2 ^ (a + b) = 8 * (u * 2 ^ (a + b)) := by ring
    omega
  have hmax_all : listMax List.length (allBitStrings w) ≤ w :=
    listMax_le fun v hv => ((mem_allBitStrings_iff w v).mp hv).le
  have h2w_prod : ((allBitStrings w).length + 1) * (listMax List.length (allBitStrings w) + 1) ≤
      36 * T := by
    rw [length_allBitStrings]
    calc _ ≤ (9 * (u * 2 ^ (a + b))) * (4 * u ^ k) :=
          Nat.mul_le_mul h2w_succ (by clear * - hmax_all hr_le hu_k h1_uk; omega)
      _ = 36 * (u * 2 ^ (a + b) * u ^ k) := by ring
      _ ≤ 36 * T := Nat.mul_le_mul_left 36 (Nat.mul_le_mul_left _ (by omega))
  have hpos_len : (x.drop (n - r)).length ≤ r := by simp only [List.length_drop]; omega
  have hg_len : (x.take (n - r)).length ≤ n := by simp only [List.length_take]; omega
  have hs_len0 : (List.replicate r false).length = r := List.length_replicate
  have hT_ge : n + u ^ k + (b + 1) ^ k * Y ≤ T := Nat.le_mul_of_pos_left _ h1_u2
  have hsum_in : (x.take (n - r)).length + (x.drop (n - r)).length +
      (List.replicate r false).length + (r + a) + (Nat.log 2 (J n + 1) + 1) +
      ((allBitStrings w).length + 1) * (listMax List.length (allBitStrings w) + 1) + 8 ≤
      50 * T := by
    clear * - hg_len hpos_len hs_len0 hr_le hu_k h1_uk hlogY_bk hT_ge h2w_prod; omega
  unfold diagInitB
  exact (Nat.mul_le_mul_left 32 hsum_in).trans_eq (by ring)

private theorem diagBranch_combine {IH X B M C T m : ℕ}
    (hIH : IH ≤ 2 * T) (hX : X ≤ 256 * m * M * T) (hB : B ≤ 1600 * T) (hT1 : 1 ≤ T)
    (hm : m ≤ 36) (hC : 256 * 36 * M + 256 * 256 ≤ 2 * C) :
    IH + (X + B + 1) ≤ (2 * C) * (T + 1) := by
  have hmM : 256 * m * M * T ≤ 256 * 36 * M * T :=
    Nat.mul_le_mul_right T (Nat.mul_le_mul_right M (Nat.mul_le_mul_left 256 hm))
  have hCT : (256 * 36 * M + 256 * 256) * T ≤ (2 * C) * (T + 1) :=
    (Nat.mul_le_mul_right T hC).trans (Nat.mul_le_mul_left (2 * C) (Nat.le_succ T))
  have hsplit : (256 * 36 * M + 256 * 256) * T = 256 * 36 * M * T + 256 * 256 * T := by ring
  omega

private theorem adviceTimeDiagonal_branch_bounds (Da Dr Dlog : ℕ) (hDr2 : 2 ≤ Dr)
    (J α β : ℕ → ℕ) (x : List Bool) :
    let k := Da + Dr + Dlog + 3
    let C := 256 * 64 * (8 ^ Dr + 2 ^ Dr + 3 ^ Da + 32)
    let n := x.length; let a := α n; let b := β n; let r := dyadicBlockExp a b
    let u := a + b + 2; let w := r + a + b + 1
    let Y := (J n + 1) * (Nat.log 2 (J n + 1) + 1)
    let T := u * 2 ^ (a + b) * (n + u ^ k + (b + 1) ^ k * Y)
    let Z0 := roundStateWeight Dr (diagInitState J α β x)
    let B0 := diagInitB J α β x
    let I0 := u * 2 ^ (a + b) * (n + u ^ (Da + Dlog + 1) + J n)
    let H0 := n + u ^ (Dlog + 2)
    (I0 + H0) + ((∑ i ∈ Finset.range (2 ^ r),
        256 * ((allBitStrings w).length / 2 ^ i + 1) * Z0) + B0 + 1) ≤
      (2 * C) * (T + 1) ∧
    (I0 + H0) + (256 * ((allBitStrings w).length + 1) * Z0 + B0 + 1) ≤
      (2 * C) * (T + 1) := by
  intro k C n a b r u w Y T Z0 B0 I0 H0
  set M := 8 ^ Dr + 2 ^ Dr + 32
  have h8Dr : 1 ≤ 8 ^ Dr := Nat.one_le_pow _ _ (by decide)
  have h2Dr : 1 ≤ 2 ^ Dr := Nat.one_le_pow _ _ (by decide)
  have h3Da : 1 ≤ 3 ^ Da := Nat.one_le_pow _ _ (by decide)
  have h1_u2 : 1 ≤ u * 2 ^ (a + b) := Nat.mul_pos (by omega) Nat.one_le_two_pow
  have h2w_le : 2 ^ w ≤ 8 * u * 2 ^ (a + b) := dyadicBlock_two_pow_w_le a b
  have h2w_succ : 2 ^ w + 1 ≤ 9 * (u * 2 ^ (a + b)) := by
    have hEq : 8 * u * 2 ^ (a + b) = 8 * (u * 2 ^ (a + b)) := by ring
    omega
  have hprod_T : (u * 2 ^ (a + b)) * Z0 ≤ M * T :=
    (Nat.mul_le_mul_left _ (diagInitZ_le Da Dr Dlog hDr2 J α β x)).trans_eq (by
      dsimp only [T, M]
      ring)
  have hsum_T : ∑ i ∈ Finset.range (2 ^ r), 256 * ((allBitStrings w).length / 2 ^ i + 1) * Z0 ≤
      256 * 24 * M * T := by
    have hpull : ∑ i ∈ Finset.range (2 ^ r),
        256 * ((allBitStrings w).length / 2 ^ i + 1) * Z0 =
        256 * (∑ i ∈ Finset.range (2 ^ r), ((allBitStrings w).length / 2 ^ i + 1)) * Z0 := by
      rw [← Finset.sum_mul, Finset.mul_sum]
    have hinner : ∑ i ∈ Finset.range (2 ^ r), ((allBitStrings w).length / 2 ^ i + 1) ≤
        24 * (u * 2 ^ (a + b)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
        length_allBitStrings]
      have hsd := Nat.sum_div_two_pow_le (2 ^ w) (2 ^ r)
      have h2r_le_2w : 2 ^ r ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
      have h24 : 24 * (u * 2 ^ (a + b)) = 3 * (8 * u * 2 ^ (a + b)) := by ring
      omega
    rw [hpull]
    calc _ ≤ 256 * (24 * (u * 2 ^ (a + b))) * Z0 :=
          Nat.mul_le_mul_right Z0 (Nat.mul_le_mul_left 256 hinner)
      _ = 256 * 24 * ((u * 2 ^ (a + b)) * Z0) := by ring
      _ ≤ 256 * 24 * (M * T) := Nat.mul_le_mul_left _ hprod_T
      _ = 256 * 24 * M * T := by ring
  have hQ_T : 256 * ((allBitStrings w).length + 1) * Z0 ≤ 256 * 9 * M * T := by
    rw [length_allBitStrings]
    calc 256 * (2 ^ w + 1) * Z0 ≤ 256 * (9 * (u * 2 ^ (a + b))) * Z0 :=
          Nat.mul_le_mul_right Z0 (Nat.mul_le_mul_left 256 h2w_succ)
      _ = 256 * 9 * ((u * 2 ^ (a + b)) * Z0) := by ring
      _ ≤ 256 * 9 * (M * T) := Nat.mul_le_mul_left _ hprod_T
      _ = 256 * 9 * M * T := by ring
  have hJY_bk : J n ≤ (b + 1) ^ k * Y := by
    have hJY : J n + 1 ≤ Y := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact (by omega : J n ≤ Y).trans
      (Nat.le_mul_of_pos_left Y (Nat.one_le_pow _ _ (Nat.succ_pos b)))
  have hIH : I0 + H0 ≤ 2 * T := by
    have h1 : I0 ≤ T := Nat.mul_le_mul_left _ (by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ u) (by omega : Da + Dlog + 1 ≤ k)
      omega)
    have h2 : H0 ≤ T := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ u) (by omega : Dlog + 2 ≤ k)
      exact (by omega : H0 ≤ n + u ^ k + (b + 1) ^ k * Y).trans (Nat.le_mul_of_pos_left _ h1_u2)
    exact (Nat.add_le_add h1 h2).trans_eq (by rw [two_mul])
  have hT1 : 1 ≤ T := Nat.mul_pos h1_u2 (by
    have := Nat.one_le_pow k u (by omega)
    omega)
  have hC : 256 * 36 * M + 256 * 256 ≤ 2 * C := by
    have h1 : 256 * 36 * M ≤ C := Nat.mul_le_mul (by decide) (by
      dsimp only [M]
      omega)
    have h2 : 256 * 256 ≤ C := (by decide : 256 * 256 ≤ 256 * 64 * 32).trans
      (Nat.mul_le_mul_left (256 * 64) (by omega))
    exact (Nat.add_le_add h1 h2).trans_eq (by rw [two_mul])
  exact ⟨diagBranch_combine hIH hsum_T (diagInitB_le Da Dr Dlog J α β x) hT1 (by decide) hC,
    diagBranch_combine hIH hQ_T (diagInitB_le Da Dr Dlog J α β x) hT1 (by decide) hC⟩

private theorem computableInDegree_notEmpty :
    ComputableInDegree (fun w : List Bool => !w.isEmpty) encBits encBool 1 1 := by
  let notEmptyT : Transducer Bool Bool :=
    { q₀ := false,
      step := fun q _ => (true, if q then [] else [true]),
      final := fun q => if q then [] else [false],
      length_step_le := fun q _ => by cases q <;> simp,
      length_final_le := fun q => by cases q <;> simp }
  have htrue : ∀ w : List Bool, notEmptyT.run true w = [] := by
    intro w; induction w with
    | nil => rfl
    | cons _ rest ih => rw [Transducer.run_cons]; simpa [notEmptyT] using ih
  exact ComputableInDegree.of_transducer notEmptyT fun w => by
    cases w with
    | nil => rfl
    | cons _ rest =>
      rw [encBits_apply, show notEmptyT.q₀ = false from rfl, Transducer.run_cons]
      simp [notEmptyT, htrue]

private theorem computableInO_dyadicBlockExp {Dlog eDlog : ℕ}
    (hlog_deg : ComputableInDegree (Nat.log 2) encUnary encUnary Dlog eDlog)
    {α β : ℕ → ℕ}
    (hα : ComputableInOWithOutput (fun x : List Bool => α x.length) encBits encUnary
      (fun x => x.length + α x.length + β x.length)
      (fun x => x.length + α x.length + β x.length))
    (hβ : ComputableInOWithOutput (fun x : List Bool => β x.length) encBits encUnary
      (fun x => x.length + α x.length + β x.length)
      (fun x => x.length + α x.length + β x.length)) :
    ComputableInOWithOutput (fun x : List Bool => Nat.log 2 (α x.length + β x.length + 2) + 1)
      encBits encUnary
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) ∧
    ComputableInOWithOutput (fun x : List Bool => dyadicBlockExp (α x.length) (β x.length))
      encBits encUnary
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) := by
  have hab : ComputableInOWithOutput (fun x : List Bool => α x.length + β x.length) encBits encUnary
      (fun x => x.length + α x.length + β x.length)
      (fun x => x.length + α x.length + β x.length) :=
    (computableInO_unary_add.comp (hα.prod hβ)).mono 4 (fun _ => by omega) fun _ => by omega
  have hab2 :
    ComputableInOWithOutput (fun x : List Bool => α x.length + β x.length + 2) encBits encUnary
      (fun x => x.length + α x.length + β x.length)
      (fun x => x.length + α x.length + β x.length) :=
    (computableInO_unary_add.comp (hab.prod (ComputableInOWithOutput.const 2))).mono 4
      (fun _ => by enc_len) fun _ => by enc_len
  have hr1 :
    ComputableInOWithOutput (fun x : List Bool => Nat.log 2 (α x.length + β x.length + 2) + 1)
      encBits encUnary
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) := by
    have h2 := computableInO_unary_add.comp
      ((hlog_deg.inO.comp hab2).prod (ComputableInOWithOutput.const 1))
    refine (h2.of_enc_eq fun _ => rfl).mono (16 * 2 ^ Dlog + 16) (fun x => ?_) fun x => ?_
    all_goals
      set u := α x.length + β x.length + 2
      have h2D : 1 ≤ 2 ^ Dlog := Nat.one_le_pow _ _ (by decide)
      have hu1 : u ≤ u ^ (Dlog + 1) := Nat.le_self_pow (by omega) u
      have hpow : (u + 1) ^ Dlog ≤ 2 ^ Dlog * u ^ (Dlog + 1) :=
        ((Nat.pow_le_pow_left (by omega : u + 1 ≤ 2 * u) Dlog).trans_eq (mul_pow 2 u Dlog)).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
      have hlog_le : Nat.log 2 (α x.length + β x.length + 2) ≤ u := Nat.log_le_self 2 _
      have hdist : (16 * 2 ^ Dlog + 16) * (x.length + u ^ (Dlog + 1) + 1) =
          16 * (2 ^ Dlog * x.length) + 16 * (2 ^ Dlog * u ^ (Dlog + 1)) + 16 * 2 ^ Dlog +
          16 * x.length + 16 * u ^ (Dlog + 1) + 16 := by ring
      enc_len [Function.comp_apply]
  refine ⟨hr1, ?_⟩
  have h2' := (computableInO_unary_add.comp (hr1.prod (ComputableInOWithOutput.const 1))).of_enc_eq
    (g := fun x : List Bool => dyadicBlockExp (α x.length) (β x.length))
    fun x => congrArg encUnary (by simp only [Function.comp_apply, dyadicBlockExp])
  refine h2'.mono 8 (fun x => ?_) fun x => ?_
  all_goals
    have hlog_le : Nat.log 2 (α x.length + β x.length + 2) ≤ α x.length + β x.length + 2 :=
      Nat.log_le_self 2 _
    have hu1 : α x.length + β x.length + 2 ≤ (α x.length + β x.length + 2) ^ (Dlog + 1) :=
      Nat.le_self_pow (by omega) _
    enc_len

private theorem computableInO_dyadicBlock_cond_and_cuts {Dlog : ℕ} {α β : ℕ → ℕ}
    (hr1 :
      ComputableInOWithOutput (fun x : List Bool => Nat.log 2 (α x.length + β x.length + 2) + 1)
      encBits encUnary
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)))
    (hr : ComputableInOWithOutput (fun x : List Bool => dyadicBlockExp (α x.length) (β x.length))
      encBits encUnary
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))) :
    ComputableInOWithOutput
      (fun x : List Bool => decide (dyadicBlockExp (α x.length) (β x.length) ≤ x.length))
      encBits encBool
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) ∧
    ComputableInOWithOutput
      (fun x : List Bool => x.take (x.length - dyadicBlockExp (α x.length) (β x.length)))
      encBits encBits
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) ∧
    ComputableInOWithOutput
      (fun x : List Bool => x.drop (x.length - dyadicBlockExp (α x.length) (β x.length)))
      encBits encBits
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) := by
  have hcond : ComputableInOWithOutput
      (fun x : List Bool => decide (dyadicBlockExp (α x.length) (β x.length) ≤ x.length))
      encBits encBool
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) := by
    have hne := (computableInDegree_notEmpty.inO_one.comp_linear
      (ComputableInDegree.bitsDrop.inO_one.comp
        ((ComputableInOWithOutput.id' (encMid := encBits)).prod hr1))).of_enc_eq (encC := encBool)
      (g := fun x : List Bool => decide (dyadicBlockExp (α x.length) (β x.length) ≤ x.length))
      fun x => by
        refine congrArg encBool ?_
        simp only [Function.comp_apply, dyadicBlockExp]
        cases h : (x.drop (Nat.log 2 (α x.length + β x.length + 2) + 1)).isEmpty
        · have hne' := List.isEmpty_eq_false_iff.mp h
          have hlt : Nat.log 2 (α x.length + β x.length + 2) + 1 < x.length := by
            by_contra hle; exact hne' (List.drop_eq_nil_of_le (by omega))
          simp [show Nat.log 2 (α x.length + β x.length + 2) + 2 ≤ x.length by omega]
        · have hle := List.drop_eq_nil_iff.mp (List.isEmpty_iff.mp h)
          simp [show ¬ Nat.log 2 (α x.length + β x.length + 2) + 2 ≤ x.length by omega]
    refine hne.mono 32 (fun x => ?_) fun x => ?_
    all_goals
      have hlog := Nat.log_le_self 2 (α x.length + β x.length + 2)
      have hu1 : α x.length + β x.length + 2 ≤ (α x.length + β x.length + 2) ^ (Dlog + 1) :=
        Nat.le_self_pow (by omega) _
      enc_len
  have hnr : ComputableInOWithOutput
      (fun x : List Bool => x.length - dyadicBlockExp (α x.length) (β x.length))
      encBits encUnary
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) := by
    have hdrop := ComputableInDegree.bitsDrop.inO_one.comp
      ((ComputableInOWithOutput.id' (encMid := encBits)).prod hr)
    refine ((ComputableInOWithOutput.lengthUnary.comp hdrop).of_enc_eq fun x => by simp).mono 16
      (fun x => ?_) fun x => ?_
    all_goals
      have hlog : dyadicBlockExp (α x.length) (β x.length) ≤ α x.length + β x.length + 4 := by
        unfold dyadicBlockExp; have := Nat.log_le_self 2 (α x.length + β x.length + 2); omega
      have hu1 : α x.length + β x.length + 2 ≤ (α x.length + β x.length + 2) ^ (Dlog + 1) :=
        Nat.le_self_pow (by omega) _
      enc_len [Function.comp_apply, List.length_drop]
  have hcut (op : List Bool × ℕ → List Bool)
      (hop : ComputableInDegree op (encProd encBits encUnary) encBits 1 1) :
      ComputableInOWithOutput
        (fun x : List Bool => op (x, x.length - dyadicBlockExp (α x.length) (β x.length)))
        encBits encBits
        (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
        (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) :=
    (hop.inO_one.comp ((ComputableInOWithOutput.id' (encMid := encBits)).prod hnr)).mono 16
      (fun _ => by enc_len)
      fun _ => by enc_len
  exact ⟨hcond, hcut _ ComputableInDegree.bitsTake, hcut _ ComputableInDegree.bitsDrop⟩

private theorem computableInO_dyadicBlock_initState {Da Dlog : ℕ}
    (hall : ComputableInOWithOutput allBitStrings encUnary (encList encBits)
      (fun w => (w + 1) ^ Da * 2 ^ w) (fun w => (w + 1) ^ Da * 2 ^ w))
    {J α β : ℕ → ℕ} (hJ : TimeConstructible J)
    (hα : ComputableInOWithOutput (fun x : List Bool => α x.length) encBits encUnary
      (fun x => x.length + α x.length + β x.length)
      (fun x => x.length + α x.length + β x.length))
    (hβ : ComputableInOWithOutput (fun x : List Bool => β x.length) encBits encUnary
      (fun x => x.length + α x.length + β x.length)
      (fun x => x.length + α x.length + β x.length))
    (hr : ComputableInOWithOutput (fun x : List Bool => dyadicBlockExp (α x.length) (β x.length))
      encBits encUnary
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)))
    (hg : ComputableInOWithOutput
      (fun x : List Bool => x.take (x.length - dyadicBlockExp (α x.length) (β x.length)))
      encBits encBits
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)))
    (hpos : ComputableInOWithOutput
      (fun x : List Bool => x.drop (x.length - dyadicBlockExp (α x.length) (β x.length)))
      encBits encBits
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))) :
    ComputableInOWithOutput (diagInitState J α β) encBits encRoundState
      (fun x => (α x.length + β x.length + 2) * 2 ^ (α x.length + β x.length) *
        (x.length + (α x.length + β x.length + 2) ^ (Da + Dlog + 1) + J x.length))
      (fun x => (α x.length + β x.length + 2) * 2 ^ (α x.length + β x.length) *
        (x.length + (α x.length + β x.length + 2) ^ (Da + Dlog + 1) + J x.length)) := by
  have hr_bd (x : List Bool) :
      dyadicBlockExp (α x.length) (β x.length) ≤ α x.length + β x.length + 4 ∧
      α x.length + β x.length + 2 ≤ (α x.length + β x.length + 2) ^ (Dlog + 1) := by
    refine ⟨?_, Nat.le_self_pow (by omega) _⟩
    unfold dyadicBlockExp
    have := Nat.log_le_self 2 (α x.length + β x.length + 2)
    omega
  have hra :
      ComputableInOWithOutput
        (fun x : List Bool => dyadicBlockExp (α x.length) (β x.length) + α x.length)
      encBits encUnary
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) := by
    refine (computableInO_unary_add.comp (hr.prod hα)).mono 8 ?_ ?_
    all_goals
      intro x
      have := hr_bd x
      omega
  have hw : ComputableInOWithOutput
      (fun x : List Bool => dyadicBlockExp (α x.length) (β x.length) + α x.length + β x.length + 1)
      encBits encUnary
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) := by
    refine (computableInO_unary_add.comp
      ((computableInO_unary_add.comp (hra.prod hβ)).prod (ComputableInOWithOutput.const 1))).mono 16
        ?_ ?_
    all_goals
      intro x
      have := hr_bd x
      enc_len [Function.comp_apply]
  have hallBits : ComputableInOWithOutput
      (fun x : List Bool =>
        allBitStrings (dyadicBlockExp (α x.length) (β x.length) + α x.length + β x.length + 1))
      encBits (encList encBits)
      (fun x => x.length + (α x.length + β x.length + 2) * 2 ^ (α x.length + β x.length) *
        (α x.length + β x.length + 2) ^ (Da + Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) * 2 ^ (α x.length + β x.length) *
        (α x.length + β x.length + 2) ^ (Da + Dlog + 1)) := by
    refine (hall.comp hw).mono (8 * 3 ^ Da + 8) (fun x => ?_) fun x => ?_
    all_goals
      set a := α x.length
      set b := β x.length
      set r := dyadicBlockExp a b
      set u := a + b + 2
      have hr_le : r ≤ u + 1 := by
        unfold r dyadicBlockExp
        have := Nat.log_lt_self 2 (by omega : a + b + 2 ≠ 0)
        omega
      have hpow_w : (r + a + b + 1 + 1) ^ Da ≤ 3 ^ Da * u ^ Da := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left (by omega) Da
      have h3Da : 1 ≤ 3 ^ Da := Nat.one_le_pow _ _ (by decide)
      have hDlog_le : u ^ (Dlog + 1) ≤ u * 2 ^ (a + b) * u ^ (Da + Dlog + 1) :=
        (Nat.pow_le_pow_right (by omega) (by omega)).trans
          (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) Nat.one_le_two_pow))
      have hprod : (r + a + b + 1 + 1) ^ Da * 2 ^ (r + a + b + 1) ≤
          (8 * 3 ^ Da) * (u * 2 ^ (a + b) * u ^ (Da + Dlog + 1)) :=
        calc _ ≤ (3 ^ Da * u ^ Da) * (8 * u * 2 ^ (a + b)) :=
              Nat.mul_le_mul hpow_w (dyadicBlock_two_pow_w_le a b)
          _ = (8 * 3 ^ Da) * (u * 2 ^ (a + b) * u ^ Da) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (by omega) (by omega)))
      have hdist : (8 * 3 ^ Da + 8) * (x.length + u * 2 ^ (a + b) * u ^ (Da + Dlog + 1) + 1) =
          (8 * 3 ^ Da) * x.length + (8 * 3 ^ Da) * (u * 2 ^ (a + b) * u ^ (Da + Dlog + 1)) +
          8 * 3 ^ Da + 8 * x.length + 8 * (u * 2 ^ (a + b) * u ^ (Da + Dlog + 1)) + 8 := by ring
      omega
  have h1 := encRoundState_mk_inO ((hg.prod hpos).prod (hra.prod hJ.computableInO))
    ((ComputableInDegree.bitsReplicate false).inO_one.comp_linear hr) hallBits
    (ComputableInOWithOutput.const (encMid := encBool) false)
  refine (h1.of_enc_eq (g := diagInitState J α β) fun _ => rfl).mono 16 (fun x => ?_) fun x => ?_
  all_goals
    set u := α x.length + β x.length + 2
    have h1_le : 1 ≤ u * 2 ^ (α x.length + β x.length) :=
      Nat.mul_pos (by omega) Nat.one_le_two_pow
    have hx_le := Nat.le_mul_of_pos_left x.length h1_le
    have hJ_le := Nat.le_mul_of_pos_left (J x.length) h1_le
    have hu_le : u ^ (Dlog + 1) ≤ u * 2 ^ (α x.length + β x.length) * u ^ (Da + Dlog + 1) :=
      (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_mul_of_pos_left _ h1_le)
    have hdist : u * 2 ^ (α x.length + β x.length) * (x.length + u ^ (Da + Dlog + 1) + J x.length) =
        u * 2 ^ (α x.length + β x.length) * x.length +
        u * 2 ^ (α x.length + β x.length) * u ^ (Da + Dlog + 1) +
        u * 2 ^ (α x.length + β x.length) * J x.length := by ring
    enc_len

/-- **Native `MultiTapeTM` complexity of `adviceTimeDiagonal`**:
there is an absolute exponent `k` such that for any time-constructible clock `J` and any unary
bounds `α, β` computable within `O(n + α n + β n)`, `adviceTimeDiagonal J α β` runs in time and
space `O((α n + β n + 2) * 2 ^ (α n + β n) *
  (n + (α n + β n + 2) ^ k + (β n + 1) ^ k * ((J n + 1) * (log₂ (J n + 1) + 1))))`. -/
theorem exists_computableInO_adviceTimeDiagonal :
    ∃ k : ℕ, ∀ {J α β : ℕ → ℕ},
      TimeConstructible J →
      ComputableInOWithOutput (fun x : List Bool => α x.length) encBits encUnary
        (fun x => x.length + α x.length + β x.length)
        (fun x => x.length + α x.length + β x.length) →
      ComputableInOWithOutput (fun x : List Bool => β x.length) encBits encUnary
        (fun x => x.length + α x.length + β x.length)
        (fun x => x.length + α x.length + β x.length) →
      ComputableInOWithOutput (adviceTimeDiagonal J α β) encBits encBool
        (fun x => (α x.length + β x.length + 2) * 2 ^ (α x.length + β x.length) *
          (x.length + (α x.length + β x.length + 2) ^ k +
            (β x.length + 1) ^ k * ((J x.length + 1) * (Nat.log 2 (J x.length + 1) + 1))))
        (fun x => (α x.length + β x.length + 2) * 2 ^ (α x.length + β x.length) *
          (x.length + (α x.length + β x.length + 2) ^ k +
            (β x.length + 1) ^ k * ((J x.length + 1) * (Nat.log 2 (J x.length + 1) + 1)))) := by
  obtain ⟨Da, hall⟩ := exists_computableInO_allBitStrings
  obtain ⟨Dr, hDr2, hiter_gen⟩ := exists_computableInO_dyadicBlockRun
  obtain ⟨Dlog, _, hlog_deg⟩ := ComputableInPolyTime.unary_log_two.exists_degree
  let k : ℕ := Da + Dr + Dlog + 3
  refine ⟨k, fun {J α β} hJ hα hβ => ?_⟩
  obtain ⟨hr1, hr⟩ := computableInO_dyadicBlockExp hlog_deg hα hβ
  obtain ⟨hcond, hg, hpos⟩ := computableInO_dyadicBlock_cond_and_cuts hr1 hr
  have hinit := computableInO_dyadicBlock_initState hall hJ hα hβ hr hg hpos
  have h2r :
    ComputableInOWithOutput (fun x : List Bool => 2 ^ dyadicBlockExp (α x.length) (β x.length))
      encBits encUnary
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 2))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 2)) := by
    refine (ComputableInOWithOutput.unary_two_pow.comp hr).mono 16 (fun x => ?_) fun x => ?_
    all_goals
      set u := α x.length + β x.length + 2
      have hlen2r : 2 ^ dyadicBlockExp (α x.length) (β x.length) ≤ 4 * u :=
        dyadicBlockLen_le (α x.length) (β x.length)
      have hr_le : dyadicBlockExp (α x.length) (β x.length) ≤ u + 2 := by
        unfold dyadicBlockExp; have := Nat.log_le_self 2 (α x.length + β x.length + 2); omega
      have hu1 : u ^ (Dlog + 1) ≤ u ^ (Dlog + 2) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      have hu2 : u ^ 2 ≤ u ^ (Dlog + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have hprod : (dyadicBlockExp (α x.length) (β x.length) + 1) *
          2 ^ dyadicBlockExp (α x.length) (β x.length) ≤ 12 * u ^ 2 :=
        (Nat.mul_le_mul (by omega : _ ≤ 3 * u) hlen2r).trans_eq (by ring)
      have h2u : 4 * u ≤ 4 * u ^ (Dlog + 2) :=
        Nat.mul_le_mul_left 4 (Nat.le_self_pow (by omega) u)
      omega
  let C : ℕ := 256 * 64 * (8 ^ Dr + 2 ^ Dr + 3 ^ Da + 32)
  have hbranch := (encRoundState_answer_inO.comp_linear
      (hiter_gen.comp (hinit.prod h2r))).mono (2 * C)
    (fun x => (adviceTimeDiagonal_branch_bounds Da Dr Dlog hDr2 J α β x).1)
    (fun x => (adviceTimeDiagonal_branch_bounds Da Dr Dlog hDr2 J α β x).2)
  have hfull_bd (x : List Bool) :
      (x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) +
        (if decide (dyadicBlockExp (α x.length) (β x.length) ≤ x.length) = true then
          (α x.length + β x.length + 2) * 2 ^ (α x.length + β x.length) *
            (x.length + (α x.length + β x.length + 2) ^ k +
              (β x.length + 1) ^ k * ((J x.length + 1) * (Nat.log 2 (J x.length + 1) + 1)))
        else x.length) ≤
      4 * ((α x.length + β x.length + 2) * 2 ^ (α x.length + β x.length) *
        (x.length + (α x.length + β x.length + 2) ^ k +
          (β x.length + 1) ^ k * ((J x.length + 1) * (Nat.log 2 (J x.length + 1) + 1))) + 1) := by
    set u := α x.length + β x.length + 2
    have hpre_le : x.length + u ^ (Dlog + 1) ≤ u * 2 ^ (α x.length + β x.length) *
        (x.length + u ^ k +
          (β x.length + 1) ^ k * ((J x.length + 1) * (Nat.log 2 (J x.length + 1) + 1))) :=
      (by have := Nat.pow_le_pow_right (by omega : 1 ≤ u) (by omega : Dlog + 1 ≤ k); omega :
        x.length + u ^ (Dlog + 1) ≤ _).trans
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) Nat.one_le_two_pow))
    split_ifs <;> omega
  exact
    ((hcond.ite hbranch (ComputableInOWithOutput.const false)).mono 4 hfull_bd hfull_bd).of_enc_eq
    (g := adviceTimeDiagonal J α β) fun _ => rfl

/-! ### 7. Infinitely-often diagonalization (`VyasWilliams2023`) -/

/-- **Infinitely-often diagonalization of `adviceTimeDiagonal`**:
if `β` is unbounded, `dyadicBlockExp (α n) (β n) ≤ n` eventually, and `J` eventually beats every
affine multiple `c₁ * t n + c₂`, then `{x | adviceTimeDiagonal J α β x = true}` does not belong
to `InfinitelyOften encBits (DTIMEWithAdvice t (fun n => n + α n))`. -/
theorem adviceTimeDiagonal_notMem_infinitelyOften_DTIMEWithAdvice {J α β t : ℕ → ℕ}
    (hβ : Tendsto β atTop atTop)
    (hblock : ∀ᶠ n in atTop, dyadicBlockExp (α n) (β n) ≤ n)
    (htJ : ∀ c₁ c₂, ∀ᶠ n in atTop, c₁ * t n + c₂ ≤ J n) :
    {x | adviceTimeDiagonal J α β x = true} ∉
      InfinitelyOften encBits (DTIMEWithAdvice t (fun n => n + α n)) := by
  classical
  rintro ⟨B, ⟨advice, hlen, c₁, c₂, s, hdec⟩, hfreq⟩
  obtain ⟨gB, ⟨k, State, hfin, tm, htm⟩, hgB⟩ := decidableInTimeAndSpace_iff.mp hdec
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let dBits : List Bool := eDesc (desc eS eBit tm)
  have hβ_ev : ∀ᶠ n in atTop, dBits.length ≤ β n :=
    hβ.eventually (eventually_ge_atTop dBits.length)
  have hcomb : ∀ᶠ n in atTop,
      dBits.length ≤ β n ∧ dyadicBlockExp (α n) (β n) ≤ n ∧ c₁ * t n + c₂ ≤ J n :=
    hβ_ev.and (hblock.and (htJ c₁ c₂))
  obtain ⟨n, ⟨-, hagree⟩, ⟨hdlen, hrn, htime⟩⟩ := (hfreq.and_eventually hcomb).exists
  set a := α n; set b := β n; set r := dyadicBlockExp a b
  have hrn' : r ≤ n := hrn
  set g := (advice n).take (n - r)
  set advTail := (advice n).drop (n - r)
  set descCode := encodePaddedDesc b dBits
  set uM := advTail ++ descCode
  have hg_len : g.length = n - r := by simp only [g, List.length_take, hlen n]; omega
  have hadvTail_len : advTail.length = r + a := by
    have ha : (advice n).length = n + a := hlen n
    simp only [advTail, List.length_drop, ha]; omega
  have huM_len : uM.length = r + a + b + 1 := by
    have hdc : descCode.length = b + 1 := length_encodePaddedDesc hdlen
    simp only [uM, List.length_append, hadvTail_len, hdc]; omega
  have huM_mem : uM ∈ allBitStrings (r + a + b + 1) :=
    (mem_allBitStrings_iff (r + a + b + 1) uM).mpr huM_len
  let bits : List (List Bool → Bool) :=
    (List.range (2 ^ r)).map fun i u =>
      candEval g (Cslib.BitString.increment^[i] (List.replicate r false)) (r + a) (J n) u
  have hlt : (allBitStrings (r + a + b + 1)).length < 2 ^ bits.length := by
    rw [length_allBitStrings]
    simp only [bits, List.length_map, List.length_range]
    have hpow := Nat.pow_lt_pow_right (by decide : 1 < 2) (add_dyadicBlockExp_lt_dyadicBlockLen a b)
    simpa only [dyadicBlockLen, r, show r + a + b + 1 = a + b + 1 + r by omega] using hpow
  obtain ⟨j, hj, hdis⟩ := exists_disagree_greedyMinorityRun bits (allBitStrings (r + a + b + 1))
    hlt huM_mem
  have hj_lt : j < 2 ^ r := by simpa only [bits, List.length_map, List.length_range] using hj
  set s_j := Cslib.BitString.increment^[j] (List.replicate r false)
  have hsj_len : s_j.length = r := by
    have hinc_len : ∀ m (w : List Bool), (Cslib.BitString.increment^[m] w).length = w.length := by
      intro m w; induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', Cslib.BitString.length_increment, ih]
    simpa only [List.length_replicate] using hinc_len j (List.replicate r false)
  set x := g ++ s_j
  have hx_len : x.length = n := by simp only [x, List.length_append, hg_len, hsj_len]; omega
  have hx_take : x.take (n - r) = g := by simp [x, hg_len]
  have hx_drop : x.drop (n - r) = s_j := by simp [x, hg_len]
  have hdiag_x : adviceTimeDiagonal J α β x =
      (greedyMinorityRun bits (allBitStrings (r + a + b + 1))).1.getD j false := by
    have heq :=
      adviceTimeDiagonal_eq_of_le (J := J) (α := α) (β := β) (by rw [hx_len]; exact hrn')
    rw [hx_len, hx_take, hx_drop, (Cslib.BitString.iterate_increment r j hj_lt).1,
      ← allBitStrings_eq_enumList] at heq
    exact heq
  have hcand_uM : bits[j] uM = gB x := by
    have hget : bits[j] uM = candEval g s_j (r + a) (J n) uM := by simp [bits, s_j]
    rw [hget]
    unfold candEval
    have htake_uM : uM.take (r + a) = advTail := by simp [uM, hadvTail_len]
    have hdrop_uM : uM.drop (r + a) = descCode := by simp [uM, hadvTail_len]
    have hadv_eq : g ++ advTail = advice n := List.take_append_drop (n - r) (advice n)
    have hdec_eq : decodeDesc (decodePaddedDesc descCode) = desc eS eBit tm := by
      rw [show descCode = encodePaddedDesc b dBits from rfl, decodePaddedDesc_encodePaddedDesc,
        show dBits = eDesc (desc eS eBit tm) from rfl, decodeDesc_eDesc]
    simp only [htake_uM, hdrop_uM, hadv_eq, hdec_eq]
    have htime' : c₁ * t x.length + c₂ ≤ J n := by rw [hx_len]; exact htime
    have hrun := (htm x).runFrom_of_le htime'
    have harg : encWithAdvice advice x = encProd encBits encBits (x, advice n) := by
      change encProd encBits encBits (x, advice x.length) = encProd encBits encBits (x, advice n)
      rw [hx_len]
    rw [harg, encBool_apply] at hrun
    change universalAccepts
      (universal (desc eS eBit tm, (encProd encBits encBits (x, advice n)).map eBit, J n)) = gB x
    rw [universal_desc, hrun.2]
    simp only [universalAccepts, Cfg.Halted] at *
    rw [hrun.1]
    cases gB x <;> simp [eBit]
  have hagree_x : adviceTimeDiagonal J α β x = gB x :=
    Bool.eq_iff_iff.mpr ((hagree x (by simpa only [encBits_apply] using hx_len)).trans (hgB x))
  rw [hcand_uM, ← hdiag_x] at hdis
  exact hdis hagree_x.symm

/-! ### 8. Native `i.o.` time hierarchy with `n + α(n)` advice (`VyasWilliams2023`) -/

/-- Native `DTIME` membership of `adviceTimeDiagonal`. -/
theorem exists_adviceTimeDiagonal_mem_DTIME :
    ∃ k : ℕ, ∀ {J α β : ℕ → ℕ},
      TimeConstructible J →
      ComputableInOWithOutput (fun x : List Bool => α x.length) encBits encUnary
        (fun x => x.length + α x.length + β x.length)
        (fun x => x.length + α x.length + β x.length) →
      ComputableInOWithOutput (fun x : List Bool => β x.length) encBits encUnary
        (fun x => x.length + α x.length + β x.length)
        (fun x => x.length + α x.length + β x.length) →
      {x | adviceTimeDiagonal J α β x = true} ∈ DTIME encBits
        (fun n => (α n + β n + 2) * 2 ^ (α n + β n) *
          (n + (α n + β n + 2) ^ k +
            (β n + 1) ^ k * ((J n + 1) * (Nat.log 2 (J n + 1) + 1)))) := by
  obtain ⟨k, hk⟩ := exists_computableInO_adviceTimeDiagonal
  exact ⟨k, fun hJ hα hβ => setOf_mem_DTIME_of_computableInO (hk hJ hα hβ) fun _ => le_rfl⟩

/-- **Vyas–Williams `i.o.` time hierarchy theorem with `n + α(n)` advice (unrelativized `A = ∅`
case)** ([Vyas and Williams][VyasWilliams2023]):
on native `Turing.MultiTapeTM` (no oracle tape), there is an absolute exponent `k` such that
whenever `J` is time-constructible and eventually beats every `c₁ * t n + c₂`, `α, β` are
unary-computable within `O(n + α n + β n)`, `β` is unbounded, `dyadicBlockExp (α n) (β n) ≤ n`
eventually, and `T` eventually dominates the dyadic `Missing-String` diagonal runtime,
`DTIME encBits T` is not contained in
`InfinitelyOften encBits (DTIMEWithAdvice t (fun n => n + α n))`.
Note: input-first `DTIMEWithAdvice` matches a separate-advice-tape model in the standard regime
`n ≤ t n`. -/
theorem exists_DTIME_not_subset_infinitelyOften_DTIMEWithAdvice :
    ∃ k : ℕ, ∀ {t T J α β : ℕ → ℕ},
      TimeConstructible J →
      ComputableInOWithOutput (fun x : List Bool => α x.length) encBits encUnary
        (fun x => x.length + α x.length + β x.length)
        (fun x => x.length + α x.length + β x.length) →
      ComputableInOWithOutput (fun x : List Bool => β x.length) encBits encUnary
        (fun x => x.length + α x.length + β x.length)
        (fun x => x.length + α x.length + β x.length) →
      Tendsto β atTop atTop →
      (∀ᶠ n in atTop, dyadicBlockExp (α n) (β n) ≤ n) →
      (∀ c₁ c₂, ∀ᶠ n in atTop, c₁ * t n + c₂ ≤ J n) →
      (∀ᶠ n in atTop, (α n + β n + 2) * 2 ^ (α n + β n) *
        (n + (α n + β n + 2) ^ k +
          (β n + 1) ^ k * ((J n + 1) * (Nat.log 2 (J n + 1) + 1))) ≤ T n) →
      ¬ DTIME encBits T ⊆ InfinitelyOften encBits (DTIMEWithAdvice t (fun n => n + α n)) := by
  obtain ⟨k, hk⟩ := exists_adviceTimeDiagonal_mem_DTIME
  refine ⟨k, fun hJ hα hβ hβ_top hblock htJ hdom hsub => ?_⟩
  have hmem := DTIME_mono_of_eventually_le hdom (hk hJ hα hβ)
  exact adviceTimeDiagonal_notMem_infinitelyOften_DTIMEWithAdvice hβ_top hblock htJ (hsub hmem)

end Cslib.Complexity
