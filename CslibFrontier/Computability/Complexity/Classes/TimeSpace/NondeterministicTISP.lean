/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.Nondeterministic
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitList
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Midpoint
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.RadixRounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.AffineBound
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous nondeterministic time and space (`NTISP`) and time-bounded Savitch's theorem

`Cslib.Complexity.NTISP enc t s` consists of the problems decided by one finite-state binary
nondeterministic multi-tape Turing machine within time `c₁ * t n + c₂` and, simultaneously, within
space `c₁ * s n + c₂`, for constants `c₁` and `c₂`, on instances whose encoding under `enc` has
length `n` [Fortnow and van Melkebeek][FortnowVanMelkebeek2000]. Every computation path of at least
the time bound ends halted (`Turing.MultiTapeNTM.RunsInTime`), every computation prefix visits at
most the space bound in work-tape cells (`Turing.MultiTapeNTM.RunsInSpace`), the input tape is
read-only, and the output tape is write-only. `Cslib.Complexity.coNTISP enc t s` consists of the
complements of the problems in `NTISP enc t s`.

## Time-bounded Savitch's theorem

Classic Savitch's theorem (`Cslib.Complexity.NSPACE_subset_DSPACE_sq`) simulates a space-`O(s)`
nondeterministic machine at midpoint-recursion depth `O(s + log₂ n)`, using deterministic space
`O((s + log₂ n) ^ 2)` [Savitch1970]. When the simulated machine also halts within time `T = O(t)`,
every accepting run has fewer than `T` active steps, so Savitch's midpoint recursion needs depth
only `⌈log₂(T + 1)⌉ = O(log₂ t + 1)` over configurations of width `O(s + log₂ n + 1)`. This gives
the classical time-bounded refinement of Savitch's theorem [Savitch1970],
[Sipser, Theorem 8.5][Sipser2013], [Arora and Barak, Theorem 4.14][AroraBarak09]:

* `NTISP enc t s ⊆ DSPACE enc (fun n => (s n + Nat.log2 n + 1) * (Nat.log2 (t n) + 1))`
  (`Cslib.Complexity.NTISP_subset_DSPACE_mul_log`), and the same inclusion for `coNTISP` by closure
  of `DSPACE` under complement (`Cslib.Complexity.coNTISP_subset_DSPACE_mul_log`).

Neither `t` nor `s` is assumed constructible. Extending the growing-radix query machine of
`Turing.MultiTapeNTM.SquareSavitch`, the simulation pairs each `W`-bit packed configuration ID with
a `D`-bit binary active-step clock and tests three conditions at each `(B, D)`:
1. whether an overflowing vertex is reached within `< 2 ^ D` active steps (if so, advance the radix
   `B ↦ 4 * B` and reset `D ↦ 1`);
2. whether an active walk of length `2 ^ D - 1` exists (if so, increment `D ↦ D + 1`);
3. otherwise, whether an accepting halted vertex is reached within `< 2 ^ D` active steps, which
   then decides acceptance and halts.

Under `RunsInSpace w S` and `RunsInTime w T`, radix overflow cannot occur from round `4 * S + 1` on,
and no active walk of length `2 ^ D - 1` can exceed `T` (nor can `2 ^ D` exceed `vertexBound B`, by
pigeonhole cycle-pumping against `RunsInTime w T`). Thus `D ≤ min (Nat.log2 T + 2) W` throughout
the run, keeping every frame of `Turing.MultiTapeTM.ComputableInSpaceWithOutput.reach` within `O(W)`
bits and
the entire recursion stack within `O(W * (Nat.log2 T + 1))` bits.

Combining `NTISP_subset_DSPACE_mul_log` with the deterministic space hierarchy theorem
(`Cslib.Complexity.DSPACE_ssubset_DSPACE`) yields the unconditional separation
`NTISP encBits (fun n => (n + 1) ^ k) (fun n => n / (Nat.log2 n + 1) ^ 2) ⊂ DSPACE encBits id`
(`Cslib.Complexity.NTISP_poly_sublinear_ssubset_DSPACE_id`), and hence also separates deterministic
`TISP((n + 1) ^ k, n / (log₂ n + 1) ^ 2)` strictly from linear deterministic space.

## Main definitions

* `Turing.MultiTapeNTM.DecidesInTimeAndSpace`: one nondeterministic machine decides a problem
  simultaneously within a time bound and a space bound.
* `Cslib.Complexity.NTISP`: simultaneous nondeterministic time and space classes.
* `Cslib.Complexity.coNTISP`: complements of `NTISP` problems.

## Main results

* `Turing.MultiTapeNTM.exists_decidableInTimeAndSpace_mul_log`: deterministic simulation of a
  simultaneous time-`T`, space-`S` nondeterministic decider in space
  `O((S + log₂ n + 1) * (log₂ T + 1))`.
* `Cslib.Complexity.TISP_subset_NTISP`, `Cslib.Complexity.TISP_subset_coNTISP`,
  `Cslib.Complexity.NTISP_subset_NTIME`, `Cslib.Complexity.NTISP_subset_NSPACE`,
  `Cslib.Complexity.NTISP_self_eq_NTIME`: structural inclusions and equal-bound collapse.
* `Cslib.Complexity.NTISP_subset_DSPACE_mul_log`,
  `Cslib.Complexity.coNTISP_subset_DSPACE_mul_log`: time-bounded Savitch's theorem for `NTISP` and
  `coNTISP`.
* `Cslib.Complexity.NTISP_poly_sublinear_ssubset_DSPACE_id`,
  `Cslib.Complexity.coNTISP_poly_sublinear_ssubset_DSPACE_id`: unconditional strict separation from
  `DSPACE encBits id`.

## References

* [W. J. Savitch, *Relationships between nondeterministic and deterministic tape
  complexities*][Savitch1970]; journal text not inspected (paywalled), so no theorem number or page
  is cited.
* [M. Sipser, *Introduction to the Theory of Computation*, 3rd edition, Theorem 8.5 and Theorem
  9.3][Sipser2013]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Theorem 4.8, Theorem 4.14,
  and Section 5.4][AroraBarak09]
* [R. E. Stearns, J. Hartmanis, P. M. Lewis II, *Hierarchies of memory limited
  computations*][StearnsHartmanisLewis1965]
* [L. Fortnow, D. van Melkebeek, *Time-Space Tradeoffs for Nondeterministic
  Computation*][FortnowVanMelkebeek2000]
-/

public section

namespace Turing.MultiTapeNTM

section MachinePredicates

variable {k : ℕ} {State : Type*} {α : Type*}

/-- `ntm` decides `A` simultaneously within time `t` and space `s` relative to `enc`: on every
encoded instance `enc a`, every computation path of at least `t a` steps ends halted, every
computation prefix visits at most `s a` work-tape cells, and `a ∈ A` exactly when some computation
path accepts. -/
@[expose] def DecidesInTimeAndSpace (ntm : MultiTapeNTM k Bool State) (enc : α ↪ List Bool)
    (A : Set α) (t s : α → ℕ) : Prop :=
  ∀ a, ntm.RunsInTime (enc a) (t a) ∧ ntm.RunsInSpace (enc a) (s a) ∧
    (a ∈ A ↔ ntm.Accepts (enc a))

/-- Forgetting the space bound of a simultaneous time-and-space decider. -/
theorem DecidesInTimeAndSpace.decidesInTime {ntm : MultiTapeNTM k Bool State}
    {enc : α ↪ List Bool} {A : Set α} {t s : α → ℕ}
    (h : ntm.DecidesInTimeAndSpace enc A t s) : ntm.DecidesInTime enc A t :=
  fun a => ⟨(h a).1, (h a).2.2⟩

/-- Forgetting the halting time bound gives a space-bounded recognizer. -/
theorem DecidesInTimeAndSpace.recognizesInSpace {ntm : MultiTapeNTM k Bool State}
    {enc : α ↪ List Bool} {A : Set α} {t s : α → ℕ}
    (h : ntm.DecidesInTimeAndSpace enc A t s) : ntm.RecognizesInSpace enc A s :=
  fun a => (h a).2

/-- Forgetting the explicit time function gives a halting space-bounded decider. -/
theorem DecidesInTimeAndSpace.decidesInSpace {ntm : MultiTapeNTM k Bool State}
    {enc : α ↪ List Bool} {A : Set α} {t s : α → ℕ}
    (h : ntm.DecidesInTimeAndSpace enc A t s) : ntm.DecidesInSpace enc A s :=
  ⟨h.recognizesInSpace, fun a => ⟨t a, (h a).1⟩⟩

/-- Both bounds of `DecidesInTimeAndSpace` can be increased. -/
theorem DecidesInTimeAndSpace.mono {ntm : MultiTapeNTM k Bool State}
    {enc : α ↪ List Bool} {A : Set α} {t t' s s' : α → ℕ}
    (h : ntm.DecidesInTimeAndSpace enc A t s) (ht : ∀ a, t a ≤ t' a) (hs : ∀ a, s a ≤ s' a) :
    ntm.DecidesInTimeAndSpace enc A t' s' :=
  fun a => ⟨(h a).1.mono (ht a), (h a).2.1.mono (hs a), (h a).2.2⟩

/-- A deterministic machine computing a Boolean function `f` within time `t` and space `s`
decides `{a | f a = true}` as a nondeterministic machine within the same bounds. -/
theorem _root_.Turing.MultiTapeTM.ComputesFunInTimeAndSpace.decidesInTimeAndSpace
    {tm : MultiTapeTM k Bool State} {enc : α ↪ List Bool} {f : α → Bool} {t s : α → ℕ}
    {A : Set α} (htm : tm.ComputesFunInTimeAndSpace enc MultiTapeTM.encBool f t s)
    (hA : ∀ a, a ∈ A ↔ f a = true) : tm.toMultiTapeNTM.DecidesInTimeAndSpace enc A t s := by
  have hspace := htm.decidesInSpace hA
  intro a
  obtain ⟨-, htime, -⟩ := htm a
  exact ⟨htime, (hspace.1 a).1, (hspace.1 a).2⟩

end MachinePredicates

/-! ### Private clocked-Savitch query machine for time-bounded nondeterministic space -/

section TimeSpaceSavitchImpl

open MultiTapeTM ConfigurationGraph Cslib.Reachability
open Cslib.BitString (lowBits length_lowBits lsbValue_replicate_true)

/-- Some overflowing vertex is reachable in the configuration graph of radix `B`. -/
private def OverflowReachable {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) : Prop :=
  ∃ u, Relation.ReflTransGen (Edge ntm B w) (startID ntm B) u ∧ Overflow ntm B w u

/-- For a machine within space `S`, no overflowing vertex is reachable from round `4 * S + 1`
on. -/
private theorem not_overflowReachable_of_runsInSpace {k S j : ℕ} {State : Type} [Fintype State]
    {ntm : MultiTapeNTM k Bool State} {w : List Bool}
    (hs : ntm.RunsInSpace w S) (hj : 4 * S + 1 ≤ j) :
    ¬ OverflowReachable ntm (roundRadix State w.length j) w :=
  fun ⟨u, hu, ho⟩ => not_overflow_of_fits
    (fun _ hv => fits_roundRadix_of_runsInSpace hs hj hv) u hu ho

/-- Active (non-halted) edges of the compact configuration graph, excluding the halted self-loop
on `stateCode none`. -/
private noncomputable def activeEdgeWithSymbol {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B n u v : ℕ) (symbol : Option Bool) : Bool :=
  edgeWithSymbol ntm B n u v symbol &&
    !decide (readRegisters (k := k) B u .control = stateCode (none : Option State))

/-- Active edges on a concrete input word `w`. -/
private def ActiveEdge {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (u v : ℕ) : Prop :=
  activeEdgeWithSymbol ntm B w.length u v w[queryIndex (k := k) B u]? = true

private theorem edge_of_activeEdge {k : ℕ} {State : Type} [Fintype State]
    {ntm : MultiTapeNTM k Bool State} {B : ℕ} {w : List Bool} {u v : ℕ}
    (h : ActiveEdge ntm B w u v) : Edge ntm B w u v := by
  simp only [ActiveEdge, activeEdgeWithSymbol, Bool.and_eq_true] at h
  exact h.1

private theorem reflTransGen_edge_of_active {k : ℕ} {State : Type} [Fintype State]
    {ntm : MultiTapeNTM k Bool State} {B : ℕ} {w : List Bool} {u v : ℕ}
    (h : Relation.ReflTransGen (ActiveEdge ntm B w) u v) :
    Relation.ReflTransGen (Edge ntm B w) u v := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail (edge_of_activeEdge he)

private theorem lt_vertexBound_of_activeEdgeWithSymbol {k : ℕ} {State : Type} [Fintype State]
    {ntm : MultiTapeNTM k Bool State} {B n u v : ℕ} {symbol : Option Bool}
    (h : activeEdgeWithSymbol ntm B n u v symbol = true) :
    u < vertexBound (k := k) B ∧ v < vertexBound (k := k) B := by
  simp only [activeEdgeWithSymbol, Bool.and_eq_true] at h
  exact lt_vertexBound_of_edgeWithSymbol h.1

private theorem activeEdge_sound {k B : ℕ} {State : Type} [Fintype State]
    {ntm : MultiTapeNTM k Bool State} {v : FiniteCfg k Bool State} {u : ℕ}
    (hf : Fits B (registers v)) (he : ActiveEdge ntm B v.input (vertexID B v) u) :
    v.state ≠ none ∧ ∃ v', ntm.ViewStep v v' ∧ v'.input = v.input ∧ u = vertexID B v' ∧
      Fits B (registers v') := by
  have hne : v.state ≠ none := by
    simp only [ActiveEdge, activeEdgeWithSymbol, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, readRegisters_vertexID hf, registers,
      stateCode_injective.eq_iff] at he
    exact he.2
  exact ⟨hne, edge_sound hf (edge_of_activeEdge he)⟩

private theorem activeEdge_complete {k B : ℕ} {State : Type} [Fintype State]
    {ntm : MultiTapeNTM k Bool State} {v v' : FiniteCfg k Bool State}
    (hf : Fits B (registers v)) (hf' : Fits B (registers v'))
    (hrun : v.state ≠ none) (he : ntm.ViewStep v v') :
    ActiveEdge ntm B v.input (vertexID B v) (vertexID B v') := by
  have hedge : Edge ntm B v.input (vertexID B v) (vertexID B v') := edge_complete hf hf' he
  simp only [ActiveEdge, activeEdgeWithSymbol, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, readRegisters_vertexID hf, registers, stateCode_injective.eq_iff]
  exact ⟨hedge, hrun⟩

/-- Every walk of `m` active edges from `startID` lifts to a native `ComputationPath` of exact
length `m` whose final configuration is represented by a fitting view. -/
private theorem exists_computationPath_of_activeSteps {k B : ℕ} {State : Type} [Fintype State]
    {ntm : MultiTapeNTM k Bool State} {w : List Bool}
    (hstart : Fits B (registers (ntm.initView w))) {u m : ℕ}
    (h : Relation.RelatesInSteps (ActiveEdge ntm B w) (startID ntm B) u m) :
    ∃ (v : FiniteCfg k Bool State) (p : ntm.ComputationPath w),
      p.time = m ∧ ViewRep v p.last ∧ u = vertexID B v ∧ Fits B (registers v) := by
  induction h with
  | refl =>
    exact ⟨ntm.initView w, ⟨RelSeries.singleton _ (ntm.initCfg w), rfl⟩, rfl,
      viewRep_init w, (vertexID_init ntm B w).symm, hstart⟩
  | tail x y m _ hstep ih =>
    obtain ⟨v, p, htime, hrep, rfl, hf⟩ := ih
    obtain ⟨hne, v', hvstep, _, hid, hf'⟩ := activeEdge_sound hf (hrep.input ▸ hstep)
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨action, htr, rfl⟩ : ∃ a, ntm.Tr q v.inputSymbol v.workTapeSymbols a ∧
        v' = (v.step a).summarizeOutput := by simpa only [ViewStep, hq] using hvstep
    obtain ⟨hin, hwork⟩ := hrep.symbols
    have hnative : ntm.Step p.last (action.apply p.last) := by
      simp only [Step, ← hrep.state, hq]
      exact ⟨action, by rwa [← hin, ← hwork], rfl⟩
    refine ⟨(v.step action).summarizeOutput,
      ⟨p.toRunPath.snoc _ hnative, by simpa using p.head_eq⟩, ?_,
      by simpa using hrep.step action, hid, hf'⟩
    simp only [ComputationPath.time, RunPath.time] at htime ⊢
    rw [RelSeries.snoc_length, htime]

/-- Under `RunsInTime w T`, no walk in `ActiveEdge` from `startID` can exceed `T` steps. -/
private theorem activeSteps_le_of_runsInTime {k B T : ℕ} {State : Type} [Fintype State]
    {ntm : MultiTapeNTM k Bool State} {w : List Bool}
    (hstart : Fits B (registers (ntm.initView w))) (ht : ntm.RunsInTime w T)
    {u m : ℕ} (h : Relation.RelatesInSteps (ActiveEdge ntm B w) (startID ntm B) u m) :
    m ≤ T := by
  by_contra! hgt
  rw [show m = T + ((m - T - 1) + 1) by omega, Relation.RelatesInSteps.add_iff] at h
  obtain ⟨mid, h₁, h₂⟩ := h
  obtain ⟨v, p, htime, hrep, rfl, hf⟩ := exists_computationPath_of_activeSteps hstart h₁
  obtain ⟨nxt, hstep, -⟩ := Relation.RelatesInSteps.succ' h₂
  obtain ⟨hne, -⟩ := activeEdge_sound hf (hrep.input ▸ hstep)
  exact hne (hrep.state.trans (ht p htime.ge))

/-- Under `RunsInTime w T`, no walk in `ActiveEdge` from `startID` can take `vertexBound B` or
more steps: otherwise two vertices repeat along the chain and the cycle pumps past `T`. -/
private theorem activeSteps_lt_vertexBound {k B T : ℕ} {State : Type} [Fintype State]
    {ntm : MultiTapeNTM k Bool State} {w : List Bool}
    (hB : Fintype.card (Option State) + 1 < B) (ht : ntm.RunsInTime w T)
    {u m : ℕ} (h : Relation.RelatesInSteps (ActiveEdge ntm B w) (startID ntm B) u m) :
    m < vertexBound (k := k) B := by
  by_contra! hge
  have hstart := fits_init (ntm := ntm) (w := w) hB
  obtain ⟨chain, hc, hlen⟩ := h.exists_isChainFromTo
  have hmem_lt : ∀ x ∈ chain, x < vertexBound (k := k) B := by
    intro x hx
    obtain ⟨v, -, rfl, hf⟩ :=
      exists_view_of_reachable hstart (reflTransGen_edge_of_active (hc.reflTransGen_of_mem hx))
    exact vertexID_lt hf
  let f : Fin chain.length → Fin (vertexBound (k := k) B) :=
    fun idx => ⟨chain[idx], hmem_lt _ (List.getElem_mem idx.isLt)⟩
  have hcard : Fintype.card (Fin (vertexBound (k := k) B)) < Fintype.card (Fin chain.length) := by
    simp only [Fintype.card_fin, hlen]; omega
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hval_eq : chain[i.val] = chain[j.val] := congrArg Fin.val heq
  have hpump : ∀ a b : ℕ, (hab : a < b) → (hb : b < chain.length) →
      chain[a]'(Nat.lt_trans hab hb) = chain[b]'hb → False := by
    intro a b hab hb hcab
    have hpre : Relation.RelatesInSteps (ActiveEdge ntm B w) (startID ntm B) chain[a] a := by
      simpa only [Nat.zero_add, hc.getElem_zero] using
        hc.isChain.relatesInSteps_getElem 0 a (by omega)
    have hcyc : Relation.RelatesInSteps (ActiveEdge ntm B w) chain[a] chain[a] (b - a) := by
      simpa only [show a + (b - a) = b by omega, ← hcab] using
        hc.isChain.relatesInSteps_getElem a (b - a) (by omega)
    have hle := activeSteps_le_of_runsInTime hstart ht (hpre.add_mul_of_cycle hcyc (T + 1))
    have hba : 1 ≤ b - a := by omega
    nlinarith
  rcases lt_trichotomy i.val j.val with hlt | heij | hgt
  · exact hpump i.val j.val hlt j.isLt hval_eq
  · exact hij (Fin.ext heij)
  · exact hpump j.val i.val hgt i.isLt hval_eq.symm

/-- Target test on a clocked vertex `(uId, uCnt)` in the three round modes. -/
private noncomputable def clockedTarget {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (checkOverflow checkTimeout : Bool)
    (B n : ℕ) (symbol : Option Bool) (uId : ℕ) (uCnt : List Bool) : Bool :=
  if checkOverflow then overflow ntm B n uId symbol
  else if checkTimeout then valid (k := k) (State := State) B n uId && uCnt.all id
  else bad (k := k) (State := State) B n uId

/-- Edges of the clocked graph on words of width `idWidth + depth`: active steps advance the
binary clock by `+ 1`, and target vertices step to the all-ones sink. -/
private noncomputable def clockedWordEdge {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (checkOverflow checkTimeout : Bool)
    (B n W : ℕ) (symbol : Option Bool) (u v : List Bool) : Bool :=
  let uId := ofBits (u.take W)
  let uCnt := u.drop W
  let vId := ofBits (v.take W)
  let vCnt := v.drop W
  (activeEdgeWithSymbol ntm B n uId vId symbol && decide (ofBits vCnt = ofBits uCnt + 1)) ||
  (clockedTarget ntm checkOverflow checkTimeout B n symbol uId uCnt && v.all id)

private noncomputable def inputEdge {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (checkOverflow checkTimeout : Bool)
    (B : ℕ) (w : List Bool) : List Bool → List Bool → Bool :=
  fun u v => clockedWordEdge ntm checkOverflow checkTimeout B w.length (vertexWidth k B)
    w[queryIndex (k := k) B (ofBits (u.take (vertexWidth k B)))]? u v

private def ClockedTarget {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (checkOverflow checkTimeout : Bool)
    (B : ℕ) (w : List Bool) (uId : ℕ) (uCnt : List Bool) : Prop :=
  clockedTarget ntm checkOverflow checkTimeout B w.length
    w[queryIndex (k := k) B uId]? uId uCnt = true

/-- Packed clocked word of width `vertexWidth k B + D` for configuration ID `u` and step `c`. -/
private def packWord (k B D u c : ℕ) : List Bool :=
  lowBits (vertexWidth k B) u ++ lowBits D c

/-- Midpoint recursion at depth `D` on clocked words of width `vertexWidth k B + D`, from
`(startID, 0)` to the all-ones sink. -/
private noncomputable def clockedSinkReach {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (checkOverflow checkTimeout : Bool)
    (B D : ℕ) (w : List Bool) : Bool :=
  reach (inputEdge ntm checkOverflow checkTimeout B w) (vertexWidth k B + D) D
    (packWord k B D (startID ntm B) 0) (List.replicate (vertexWidth k B + D) true)

private theorem length_packWord (k B D u c : ℕ) :
    (packWord k B D u c).length = vertexWidth k B + D := by
  simp only [packWord, List.length_append, length_lowBits]

private theorem take_packWord (k B D u c : ℕ) :
    (packWord k B D u c).take (vertexWidth k B) = lowBits (vertexWidth k B) u := by
  simp only [packWord, List.take_left' (length_lowBits (vertexWidth k B) u)]

private theorem drop_packWord (k B D u c : ℕ) :
    (packWord k B D u c).drop (vertexWidth k B) = lowBits D c := by
  simp only [packWord, List.drop_left' (length_lowBits (vertexWidth k B) u)]

private theorem list_all_id_eq_replicate {l : List Bool} :
    l.all id = true ↔ l = List.replicate l.length true := by
  rw [List.all_eq_true, List.eq_replicate_iff]
  simp only [id_eq, true_and]

/-- No vertex of the configuration graph is the all-ones sink word. -/
private theorem vertexBound_le_ofBits_sink {k : ℕ} (B : ℕ) :
    vertexBound (k := k) B ≤ ofBits (List.replicate (vertexWidth k B) true) := by
  have h := lsbValue_replicate_true (vertexWidth k B)
  have := vertexBound_lt_two_pow_vertexWidth k B
  rw [ofBits_eq_lsbValue]
  omega

/-- Exact characterization of `clockedSinkReach` at depth `D`: the all-ones sink is reached within
`2 ^ D` steps iff some target configuration `(u, c)` with `c < 2 ^ D` is reached in `c` active
steps. -/
private theorem clockedSinkReach_eq_true_iff {k B D : ℕ} {State : Type} [Fintype State]
    {ntm : MultiTapeNTM k Bool State} {w : List Bool}
    {checkOverflow checkTimeout : Bool}
    (hB : Fintype.card (Option State) + 1 < B) (hD : 1 ≤ D) :
    clockedSinkReach ntm checkOverflow checkTimeout B D w = true ↔
      ∃ u c, c < 2 ^ D ∧ Relation.RelatesInSteps (ActiveEdge ntm B w) (startID ntm B) u c ∧
        ClockedTarget ntm checkOverflow checkTimeout B w u (lowBits D c) := by
  have hW := vertexBound_lt_two_pow_vertexWidth k B
  have hstart := startID_lt (ntm := ntm) (k := k) hB
  have hsink := vertexBound_le_ofBits_sink (k := k) B
  let stepRel (a b : List Bool) : Prop :=
    a.length = vertexWidth k B + D ∧ b.length = vertexWidth k B + D ∧
      inputEdge ntm checkOverflow checkTimeout B w a b = true
  rw [clockedSinkReach, reach_iff (length_packWord ..) List.length_replicate]
  constructor
  · rintro ⟨m, -, hm⟩
    have key : ∀ z, Relation.ReflTransGen stepRel (packWord k B D (startID ntm B) 0) z →
        (∃ u c, c < 2 ^ D ∧ Relation.RelatesInSteps (ActiveEdge ntm B w) (startID ntm B) u c ∧
          ClockedTarget ntm checkOverflow checkTimeout B w u (lowBits D c)) ∨
        (∃ u c, u < vertexBound (k := k) B ∧ c < 2 ^ D ∧ z = packWord k B D u c ∧
          Relation.RelatesInSteps (ActiveEdge ntm B w) (startID ntm B) u c) := by
      intro z hz
      induction hz with
      | refl => exact .inr ⟨startID ntm B, 0, hstart, Nat.two_pow_pos D, rfl, .refl _⟩
      | @tail x y _ hxy ih =>
        rcases ih with hdone | ⟨u, c, hu, hc, rfl, hsteps⟩
        · exact .inl hdone
        obtain ⟨-, hy_len, he⟩ := hxy
        dsimp only [inputEdge, clockedWordEdge] at he
        rw [take_packWord, drop_packWord, ofBits_lowBits (hu.trans hW), ofBits_lowBits hc] at he
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
        rcases he with ⟨hact, hcnt⟩ | ⟨htarg, _⟩
        · set vId := ofBits (y.take (vertexWidth k B))
          have hv_lt : vId < vertexBound (k := k) B :=
            (lt_vertexBound_of_activeEdgeWithSymbol hact).2
          have hy_take_len : (y.take (vertexWidth k B)).length = vertexWidth k B := by
            rw [List.length_take]; omega
          have hy_drop_len : (y.drop (vertexWidth k B)).length = D := by
            rw [List.length_drop]; omega
          have hc1_lt : c + 1 < 2 ^ D := by
            have := ofBits_lt_two_pow (y.drop (vertexWidth k B))
            rw [hy_drop_len, hcnt] at this; exact this
          have hy_take : y.take (vertexWidth k B) = lowBits (vertexWidth k B) vId :=
            ofBits_injective_of_length_eq
              (hy_take_len.trans (length_lowBits (vertexWidth k B) vId).symm)
              (ofBits_lowBits (hv_lt.trans hW)).symm
          have hy_drop : y.drop (vertexWidth k B) = lowBits D (c + 1) :=
            ofBits_injective_of_length_eq (hy_drop_len.trans (length_lowBits D (c + 1)).symm)
              (hcnt.trans (ofBits_lowBits hc1_lt).symm)
          have hy_eq : y = packWord k B D vId (c + 1) := by
            rw [← List.take_append_drop (vertexWidth k B) y, hy_take, hy_drop, packWord]
          exact .inr ⟨vId, c + 1, hv_lt, hc1_lt, hy_eq, .tail _ u vId c hsteps hact⟩
        · exact .inl ⟨u, c, hc, hsteps, htarg⟩
    rcases key _ hm.reflTransGen with hdone | ⟨u, c, hu, -, hsink_eq, -⟩
    · exact hdone
    · exfalso
      have htake := congrArg (List.take (vertexWidth k B)) hsink_eq
      rw [take_packWord, List.replicate_add, List.take_left' List.length_replicate] at htake
      have hval := congrArg ofBits htake.symm
      rw [ofBits_lowBits (hu.trans hW)] at hval
      omega
  · rintro ⟨u, c, hc, hsteps, htarg⟩
    have hwalk : ∀ v m, Relation.RelatesInSteps (ActiveEdge ntm B w) (startID ntm B) v m →
        m < 2 ^ D → v < vertexBound (k := k) B ∧
          Relation.RelatesInSteps stepRel (packWord k B D (startID ntm B) 0)
            (packWord k B D v m) m := by
      intro v m hvm hm_lt
      induction hvm with
      | refl => exact ⟨hstart, .refl _⟩
      | tail x y m' _ hxy ih =>
        obtain ⟨hx_lt, hprev⟩ := ih (by omega)
        have hy_lt : y < vertexBound (k := k) B := (lt_vertexBound_of_activeEdgeWithSymbol hxy).2
        refine ⟨hy_lt, .tail _ _ _ m' hprev ⟨length_packWord .., length_packWord .., ?_⟩⟩
        have hact' : activeEdgeWithSymbol ntm B w.length x y w[queryIndex (k := k) B x]? = true :=
          hxy
        dsimp only [inputEdge, clockedWordEdge]
        rw [take_packWord, take_packWord, drop_packWord, drop_packWord,
          ofBits_lowBits (hx_lt.trans hW), ofBits_lowBits (hy_lt.trans hW),
          ofBits_lowBits (show m' < 2 ^ D by omega), ofBits_lowBits hm_lt, hact']
        simp
    obtain ⟨hu_lt, hto_u⟩ := hwalk u c hsteps hc
    have hlast : stepRel (packWord k B D u c) (List.replicate (vertexWidth k B + D) true) := by
      refine ⟨length_packWord .., List.length_replicate, ?_⟩
      have htarg' : clockedTarget ntm checkOverflow checkTimeout B w.length
          w[queryIndex (k := k) B u]? u (lowBits D c) = true := htarg
      dsimp only [inputEdge, clockedWordEdge]
      rw [take_packWord, drop_packWord, ofBits_lowBits (hu_lt.trans hW), htarg']
      simp
    exact ⟨c + 1, hc, .tail _ _ _ c hto_u hlast⟩

/-- If the overflow round returns `true`, `OverflowReachable` holds. -/
private theorem overflowReachable_of_clockedSinkReach_true {k B D : ℕ}
    {State : Type} [Fintype State] {ntm : MultiTapeNTM k Bool State} {w : List Bool}
    (hB : Fintype.card (Option State) + 1 < B) (hD : 1 ≤ D)
    (h : clockedSinkReach ntm true false B D w = true) : OverflowReachable ntm B w := by
  obtain ⟨u, c, -, hsteps, htarg⟩ := (clockedSinkReach_eq_true_iff hB hD).mp h
  refine ⟨u, reflTransGen_edge_of_active hsteps.reflTransGen, ?_⟩
  simpa only [ClockedTarget, clockedTarget, ↓reduceIte, Overflow] using htarg

/-- If the timeout round returns `true`, there is an active walk of length `2 ^ D - 1`. -/
private theorem exists_activeSteps_of_timeout_true {k B D : ℕ}
    {State : Type} [Fintype State] {ntm : MultiTapeNTM k Bool State} {w : List Bool}
    (hB : Fintype.card (Option State) + 1 < B) (hD : 1 ≤ D)
    (h : clockedSinkReach ntm false true B D w = true) :
    ∃ u, Relation.RelatesInSteps (ActiveEdge ntm B w) (startID ntm B) u (2 ^ D - 1) := by
  obtain ⟨u, c, hc, hsteps, htarg⟩ := (clockedSinkReach_eq_true_iff hB hD).mp h
  simp only [ClockedTarget, clockedTarget, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true] at htarg
  have hrep : lowBits D c = List.replicate D true := by
    simpa only [length_lowBits] using list_all_id_eq_replicate.mp htarg.2
  have hval := congrArg ofBits hrep
  rw [ofBits_lowBits hc, ofBits_eq_lsbValue] at hval
  have hmax := lsbValue_replicate_true D
  exact ⟨u, (show c = 2 ^ D - 1 by omega) ▸ hsteps⟩

/-- When neither overflow nor timeout occurs at `(B, D)`, the acceptance round at `(B, D)`
decides `ntm.Accepts w`. -/
private theorem clockedSinkReach_accept_iff {k B D : ℕ}
    {State : Type} [Fintype State] {ntm : MultiTapeNTM k Bool State} {w : List Bool}
    (hB : Fintype.card (Option State) + 1 < B) (hD : 1 ≤ D)
    (hno_ov : clockedSinkReach ntm true false B D w = false)
    (hno_to : clockedSinkReach ntm false true B D w = false) :
    clockedSinkReach ntm false false B D w = true ↔ ntm.Accepts w := by
  have hstart := fits_init (ntm := ntm) (w := w) hB
  rw [clockedSinkReach_eq_true_iff hB hD]
  constructor
  · rintro ⟨u, c, -, hsteps, htarg⟩
    have hbad : bad (k := k) (State := State) B w.length u = true := by
      simpa only [ClockedTarget, clockedTarget, Bool.false_eq_true, ↓reduceIte] using htarg
    exact accepts_of_reachable_bad hstart (reflTransGen_edge_of_active hsteps.reflTransGen) hbad
  · rintro ⟨p, hhalt, hout⟩
    obtain ⟨q, hq_head, hq_last, -, -⟩ := MultiTapeNTM.RunPath.exists_running p.toRunPath hhalt
    have hq_init : q.head = ntm.initCfg w := hq_head.trans p.head_eq
    have hprefix : ∀ i (hi : i ≤ q.length), i < 2 ^ D →
        ∃ v : FiniteCfg k Bool State, ViewRep v (q ⟨i, by omega⟩) ∧ Fits B (registers v) ∧
          Relation.RelatesInSteps (ActiveEdge ntm B w) (startID ntm B) (vertexID B v) i := by
      intro i hi hi_lt
      induction i with
      | zero =>
        refine ⟨ntm.initView w, (show q ⟨0, by omega⟩ = ntm.initCfg w from hq_init) ▸
          viewRep_init w, hstart, by rw [vertexID_init]; exact .refl _⟩
      | succ i ih =>
        obtain ⟨v, hrep, hf, hsteps⟩ := ih (by omega) (by omega)
        have hstep_q : ¬ (q ⟨i, by omega⟩).Halted ∧
            ntm.Step (q ⟨i, by omega⟩) (q ⟨i + 1, by omega⟩) := q.step ⟨i, by omega⟩
        have hne_v : v.state ≠ none := fun hs => hstep_q.1 (hrep.state.symm.trans hs)
        obtain ⟨st, hst⟩ := Option.ne_none_iff_exists'.mp hne_v
        have hst_q : (q ⟨i, by omega⟩).state = some st := hrep.state.symm.trans hst
        obtain ⟨action, htr, hnext_q⟩ : ∃ a,
            ntm.Tr st (q ⟨i, by omega⟩).inputSymbol (q ⟨i, by omega⟩).workTapeSymbols a ∧
            q ⟨i + 1, by omega⟩ = a.apply (q ⟨i, by omega⟩) := by
          simpa only [Step, hst_q] using hstep_q.2
        obtain ⟨hin_s, hwk_s⟩ := hrep.symbols
        let v' := (v.step action).summarizeOutput
        have hvstep : ntm.ViewStep v v' := by
          simp only [ViewStep, hst]; exact ⟨action, by rwa [hin_s, hwk_s], rfl⟩
        have hf' : Fits B (registers v') := by
          by_contra hnf
          have hov : Overflow ntm B w (vertexID B v) := by
            rw [← hrep.input, overflow_vertexID hf]; exact ⟨v', hvstep, hnf⟩
          have hov_true : clockedSinkReach ntm true false B D w = true :=
            (clockedSinkReach_eq_true_iff hB hD).mpr ⟨vertexID B v, i, by omega, hsteps, by
              simpa only [ClockedTarget, clockedTarget, ↓reduceIte, Overflow] using hov⟩
          exact Bool.false_ne_true (hno_ov.symm.trans hov_true)
        exact ⟨v', hnext_q ▸ hrep.step action, hf',
          .tail _ _ _ i hsteps (hrep.input ▸ activeEdge_complete hf hf' hne_v hvstep)⟩
    have hq_lt : q.length < 2 ^ D - 1 := by
      by_contra! hge
      have h2D : 1 ≤ 2 ^ D := Nat.one_le_two_pow
      obtain ⟨v, hrep, hf, hsteps⟩ := hprefix (2 ^ D - 1) (by omega) (by omega)
      have hvalid : valid (k := k) (State := State) B w.length (vertexID B v) = true :=
        hrep.input ▸ valid_vertexID hf
      have hall : (lowBits D (2 ^ D - 1)).all id = true := by
        rw [list_all_id_eq_replicate, length_lowBits]
        apply ofBits_injective_of_length_eq ((length_lowBits D _).trans List.length_replicate.symm)
        rw [ofBits_lowBits (by omega), ofBits_eq_lsbValue]
        have := lsbValue_replicate_true D; omega
      have hto_true : clockedSinkReach ntm false true B D w = true :=
        (clockedSinkReach_eq_true_iff hB hD).mpr ⟨vertexID B v, 2 ^ D - 1, by omega, hsteps, by
          simp only [ClockedTarget, clockedTarget, Bool.false_eq_true, ↓reduceIte,
            hvalid, hall, Bool.and_self]⟩
      exact Bool.false_ne_true (hno_to.symm.trans hto_true)
    have hq_lt' : q.length < 2 ^ D := by omega
    obtain ⟨v_end, hrep_end, hf_end, hsteps_end⟩ := hprefix q.length le_rfl hq_lt'
    rw [show q ⟨q.length, by omega⟩ = p.last from hq_last] at hrep_end
    have hbad : bad (k := k) (State := State) B w.length (vertexID B v_end) = true := by
      rw [← hrep_end.input, bad_vertexID hf_end]
      exact ⟨hrep_end.state.trans hhalt, hrep_end.output.trans (by rw [hout]; rfl)⟩
    exact ⟨vertexID B v_end, q.length, hq_lt', hsteps_end, by
      simpa only [ClockedTarget, clockedTarget, Bool.false_eq_true, ↓reduceIte] using hbad⟩

/-- Upper bounds on `(D, vertexWidth)` from `RunsInTime w T`: `D ≤ Nat.log2 T + 2` and
`D ≤ vertexWidth k B`. -/
private theorem depth_bounds_of_runsInTime {k B D T : ℕ} {State : Type} [Fintype State]
    {ntm : MultiTapeNTM k Bool State} (w : List Bool)
    (hB : Fintype.card (Option State) + 1 < B) (ht : ntm.RunsInTime w T) (hD : 1 ≤ D)
    (hact : 1 < D → ∃ u, Relation.RelatesInSteps (ActiveEdge ntm B w) (startID ntm B) u
      (2 ^ (D - 1) - 1)) :
    D ≤ Nat.log2 T + 2 ∧ D ≤ vertexWidth k B := by
  have hstart := fits_init (ntm := ntm) (w := w) hB
  have hW_pos : 1 ≤ vertexWidth k B := by
    have hcard_pos : 0 < Fintype.card (Register k) := Fintype.card_pos_iff.mpr ⟨.inputPos⟩
    have hlt : 1 < 2 ^ vertexWidth k B :=
      lt_of_lt_of_le (by omega : 1 < B) (Nat.le_self_pow hcard_pos.ne' B) |>.trans
        (vertexBound_lt_two_pow_vertexWidth k B)
    by_contra! h0
    rw [show vertexWidth k B = 0 by omega, pow_zero] at hlt; omega
  rcases eq_or_lt_of_le hD with rfl | hD_gt
  · exact ⟨by omega, hW_pos⟩
  · obtain ⟨u, hu⟩ := hact hD_gt
    have hle_T := activeSteps_le_of_runsInTime hstart ht hu
    have hlt_VB := activeSteps_lt_vertexBound hB ht hu
    have hpow_pos : 2 ≤ 2 ^ (D - 1) :=
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (D - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsplit : 2 ^ (D - 1) = 2 * 2 ^ (D - 2) := by
      rw [show D - 1 = (D - 2) + 1 by omega, pow_succ']
    have h1 : 1 ≤ 2 ^ (D - 2) := Nat.one_le_two_pow
    have h2Dm2_le_T : 2 ^ (D - 2) ≤ T := by omega
    have hT_pos : T ≠ 0 := by omega
    have hD2_log : D - 2 ≤ Nat.log2 T := (Nat.le_log2 hT_pos).mpr h2Dm2_le_T
    have hvb := vertexBound_lt_two_pow_vertexWidth k B
    have hpow_lt : 2 ^ (D - 1) < 2 ^ vertexWidth k B := by omega
    have hDm1_lt_W : D - 1 < vertexWidth k B :=
      (Nat.pow_lt_pow_iff_right (by norm_num)).mp hpow_lt
    exact ⟨by omega, by omega⟩

/-! #### Search over `(radix, depth)` pairs within the space of Savitch frames -/

/-- The registers of the search over `(radix, depth)` pairs. -/
private structure SearchState where
  radix : ℕ
  depth : ℕ
  answer : Option Bool

private enc_structure encSearch : SearchState where
  radix : encNat, depth : encUnary, answer : (encOption encBool)

section Round

open ComputableInSpaceWithOutput

private theorem budget_bitsTakeUnary {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {u : α → List Bool} {w : α → ℕ}
    (hu : ComputableInSpaceWithOutput u enc encBits S)
      (hw : ComputableInSpaceWithOutput w enc encUnary S) :
    ComputableInSpaceWithOutput (fun a => (u a).take (w a)) enc encBits S :=
  budget_comp_linear (of_inO ComputableInDegree.bitsTake.inO_one) (budget_prod hu hw)

private theorem budget_bitsDropUnary {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {u : α → List Bool} {w : α → ℕ}
    (hu : ComputableInSpaceWithOutput u enc encBits S)
      (hw : ComputableInSpaceWithOutput w enc encUnary S) :
    ComputableInSpaceWithOutput (fun a => (u a).drop (w a)) enc encBits S :=
  budget_comp_linear (of_inO ComputableInDegree.bitsDrop.inO_one) (budget_prod hu hw)

private theorem budget_unaryAdd {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {x y : α → ℕ}
    (hx : ComputableInSpaceWithOutput x enc encUnary S)
      (hy : ComputableInSpaceWithOutput y enc encUnary S) :
    ComputableInSpaceWithOutput (fun a => x a + y a) enc encUnary S :=
  (budget_bitsAppend
    (hx.of_enc_eq (encC := encBits) (g := fun a => List.replicate (x a) true) fun _ => rfl)
    (hy.of_enc_eq (encC := encBits) (g := fun a => List.replicate (y a) true) fun _ => rfl)
  ).of_enc_eq fun a => by
    simp only [encUnary_apply, encBits_apply, List.replicate_append_replicate]

private theorem lowBits_zero (D : ℕ) : lowBits D 0 = List.replicate D false :=
  ofBits_injective_of_length_eq ((length_lowBits D 0).trans List.length_replicate.symm)
    ((ofBits_lowBits (Nat.two_pow_pos D)).trans (ofBits_replicate_false D).symm)

variable {k : ℕ} {State : Type} [Fintype State] (ntm : MultiTapeNTM k Bool State)
variable {α : Type} (enc : α ↪ List Bool)

private abbrev encEdgeRegisters : (List Bool × List Bool) × SearchState ↪ List Bool :=
  encProd (encProd encBits encBits) encSearch

private theorem inputEdge_inSpace (checkOv checkTo : Bool) :
    ComputableInSpaceWithOutput
      (fun q : ((List Bool × List Bool) × SearchState) × α =>
        inputEdge ntm checkOv checkTo q.1.2.radix (enc q.2) q.1.1.1 q.1.1.2)
      (encProd encEdgeRegisters enc) encBool
      fun q => (encEdgeRegisters q.1).length + Nat.log2 (enc q.2).length := by
  have hreg := budget_registers (encR := encEdgeRegisters) (encA := enc) (.refl _)
  have hn := budget_inputLength (encR := encEdgeRegisters) (encA := enc) (.refl _)
  have hB := encSearch_radix_budget hreg.snd'
  have hWu : ComputableInSpaceWithOutput
      (fun q : ((List Bool × List Bool) × SearchState) × α => vertexWidth k q.1.2.radix)
      (encProd encEdgeRegisters enc) encUnary
      fun q => (encEdgeRegisters q.1).length + Nat.log2 (enc q.2).length :=
    (budget_comp_linear natSizeUnary (vertexBound_budget (k := k) hB)).of_enc_eq fun _ => rfl
  have huTake := budget_bitsTakeUnary hreg.fst'.fst' hWu
  have huDrop := budget_bitsDropUnary hreg.fst'.fst' hWu
  have hvTake := budget_bitsTakeUnary hreg.fst'.snd' hWu
  have hvDrop := budget_bitsDropUnary hreg.fst'.snd' hWu
  have huId := budget_ofBits huTake
  have hvId := budget_ofBits hvTake
  have hbit := budget_inputBit (queryIndex_budget (k := k) hB huId) (.refl _)
  have hact := budget_boolAnd (edgeWithSymbol_budget ntm hB hn huId hvId hbit)
    (budget_boolNot (budget_natEq (readRegisters_budget (k := k) hB huId .control)
      (budget_const (stateCode (none : Option State)))))
  have hcnt := budget_natEq (budget_ofBits hvDrop) (budget_natSucc (budget_ofBits huDrop))
  have htarg : ComputableInSpaceWithOutput
      (fun q : ((List Bool × List Bool) × SearchState) × α =>
        clockedTarget ntm checkOv checkTo q.1.2.radix (enc q.2).length
          (enc q.2)[queryIndex (k := k) q.1.2.radix
            (ofBits (q.1.1.1.take (vertexWidth k q.1.2.radix)))]?
          (ofBits (q.1.1.1.take (vertexWidth k q.1.2.radix)))
          (q.1.1.1.drop (vertexWidth k q.1.2.radix)))
      (encProd encEdgeRegisters enc) encBool
      fun q => (encEdgeRegisters q.1).length + Nat.log2 (enc q.2).length := by
    cases checkOv
    · cases checkTo
      · exact (bad_budget (k := k) (State := State) hB hn huId).of_enc_eq fun _ => rfl
      · exact (budget_boolAnd (valid_budget (k := k) (State := State) hB hn huId)
          (budget_bitsAll id huDrop)).of_enc_eq fun _ => rfl
    · exact (overflow_budget ntm hB hn huId hbit).of_enc_eq fun _ => rfl
  exact (budget_boolOr (budget_boolAnd hact hcnt)
    (budget_boolAnd htarg (budget_bitsAll id hreg.fst'.snd'))).of_enc_eq fun _ => rfl

private abbrev roundBudget (p : SearchState × α) : ℕ :=
  (p.1.depth + 1) *
    (vertexWidth k p.1.radix + p.1.depth + (encSearch p.1).length + Nat.log2 (enc p.2).length + 1)

private theorem clockedSinkReach_inSpace (checkOv checkTo : Bool) :
    ComputableInSpaceWithOutput
      (fun p : SearchState × α =>
        clockedSinkReach ntm checkOv checkTo p.1.radix p.1.depth (enc p.2))
      (encProd encSearch enc) encBool (roundBudget (k := k) enc) := by
  let S (p : SearchState × α) : ℕ :=
    vertexWidth k p.1.radix + p.1.depth + (encSearch p.1).length + Nat.log2 (enc p.2).length
  have hctx : CoversContext encSearch enc S := .of_le fun p => by dsimp only [S]; omega
  have hB := encSearch_radix_budget (budget_registers hctx)
  have hDu := encSearch_depth_budget (budget_registers hctx)
  have hDb := budget_unaryToNat hDu
  have hN := vertexBound_budget (k := k) hB
  have hWDu := budget_unaryAdd
    ((budget_comp_linear natSizeUnary hN).of_enc_eq
      (g := fun p : SearchState × α => vertexWidth k p.1.radix) fun _ => rfl) hDu
  have hpair := budget_prod
    ((budget_comp_linear natSize hN).of_enc_eq
      (g := fun p : SearchState × α => vertexWidth k p.1.radix) fun _ => rfl)
    (startID_budget ntm hB)
  have hsrc : ComputableInSpaceWithOutput
      (fun p : SearchState × α => packWord k p.1.radix p.1.depth (startID ntm p.1.radix) 0)
      (encProd encSearch enc) encBits S :=
    (budget_bitsAppend
      (budget_comp_linear listToBits ((lowBits_inSpace.comp hpair).weaken
        (.add (.refl _) (.add (.of_le fun p => by dsimp only [S]; omega) hpair.length_le))))
      ((budget_bitsReplicate false hDu).of_enc_eq fun p =>
        congrArg encBits (lowBits_zero p.1.depth))
    ).of_enc_eq fun _ => rfl
  have hreach := reach (S := S)
    (edge := fun p => inputEdge ntm checkOv checkTo p.1.radix (enc p.2))
    (E := fun p => 9 * (vertexWidth k p.1.radix + p.1.depth) + 2 * (encSearch p.1).length +
      2 * Nat.log2 (enc p.2).length + 8)
    hWDu hDb hsrc (budget_bitsReplicate true hWDu)
    (assoc_context (inputEdge_inSpace ntm enc checkOv checkTo))
    (fun p x y hx hy => by
      simp only [length_encProd, encBits_apply, hx, hy]
      omega)
    fun p => ⟨length_packWord .., List.length_replicate⟩
  refine (hreach.of_enc_eq fun _ => rfl).weaken ⟨16, fun p => ?_⟩
  have h₁ := log2_length_encProd_le encSearch enc p
  have h₂ := Nat.log2_le_self p.1.depth
  dsimp only [S, roundBudget]
  nlinarith

private noncomputable def search (p : SearchState × α) : Option SearchState :=
  if p.1.answer.isSome then none
  else if clockedSinkReach ntm true false p.1.radix p.1.depth (enc p.2) then
    some ⟨4 * p.1.radix, 1, none⟩
  else if clockedSinkReach ntm false true p.1.radix p.1.depth (enc p.2) then
    some ⟨p.1.radix, p.1.depth + 1, none⟩
  else
    some ⟨p.1.radix, p.1.depth,
      some (clockedSinkReach ntm false false p.1.radix p.1.depth (enc p.2))⟩

private theorem search_inSpace :
    ComputableInSpaceWithOutput (search ntm enc) (encProd encSearch enc)
      (encOption encSearch) (roundBudget (k := k) enc) := by
  have hreg := budget_registers (encR := encSearch) (encA := enc) (Bs := roundBudget (k := k) enc)
    (.of_le fun p => by dsimp only [roundBudget]; nlinarith)
  have hB := encSearch_radix_budget hreg
  have hD := encSearch_depth_budget hreg
  have hover := clockedSinkReach_inSpace ntm enc true false
  have htimeout := clockedSinkReach_inSpace ntm enc false true
  have haccept := clockedSinkReach_inSpace ntm enc false false
  have hbr1 := budget_optionSome (encSearch_mk_budget
    (budget_natMul (budget_const 4) hB) (budget_const (encB := encUnary) 1) (budget_const none))
  have hbr2 := budget_optionSome (encSearch_mk_budget
    hB (budget_unaryAdd hD (budget_const (encB := encUnary) 1)) (budget_const none))
  have hbr3 := budget_optionSome (encSearch_mk_budget hB hD (budget_optionSome haccept))
  exact (budget_ite (budget_optionIsSome (encSearch_answer_budget hreg)) (budget_const none)
    (budget_ite hover hbr1 (budget_ite htimeout hbr2 hbr3))).of_enc_eq fun _ => rfl

private noncomputable def searchInit (a : α) : SearchState :=
  ⟨roundRadix State (enc a).length 0, 1, none⟩

private noncomputable def searchStep (a : α) (s : SearchState) : SearchState :=
  (search ntm enc (s, a)).getD s

private def SearchInv (A : Set α) (a : α) (s : SearchState) : Prop :=
  ∃ j D, 1 ≤ D ∧
    s.radix = roundRadix State (enc a).length j ∧
    s.depth = D ∧
    (∀ j' < j, OverflowReachable ntm (roundRadix State (enc a).length j') (enc a)) ∧
    (1 < D → ∃ u, Relation.RelatesInSteps
      (ActiveEdge ntm (roundRadix State (enc a).length j) (enc a))
      (startID ntm (roundRadix State (enc a).length j)) u (2 ^ (D - 1) - 1)) ∧
    (∀ b, s.answer = some b → (b = true ↔ a ∈ A))

private theorem searchInv_iterate {A : Set α} {T S : α → ℕ}
    (hA : ntm.DecidesInTimeAndSpace enc A T S) (a : α) :
    ∀ m, SearchInv ntm enc A a ((searchStep ntm enc a)^[m] (searchInit (State := State) enc a))
  | 0 => ⟨0, 1, le_rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun h => absurd h (lt_irrefl 1), fun _ h => by cases h⟩
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    rcases searchInv_iterate hA a m with ⟨j, D, hD, hrad, hdep, hov, hact, hans⟩
    dsimp only [searchStep, search]
    by_cases hdone : ((searchStep ntm enc a)^[m] (searchInit (State := State) enc a)).answer.isSome
    · simp only [hdone, ↓reduceIte, Option.getD_none]
      exact ⟨j, D, hD, hrad, hdep, hov, hact, hans⟩
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte, hrad, hdep]
      have hB := card_lt_roundRadix (State := State) (enc a).length j
      cases h1 : clockedSinkReach ntm true false (roundRadix State (enc a).length j) D (enc a)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h2 : clockedSinkReach ntm false true (roundRadix State (enc a).length j) D (enc a)
        · simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_some]
          refine ⟨j, D, hD, rfl, rfl, hov, hact, fun b hb => ?_⟩
          obtain rfl := Option.some.inj hb
          exact (clockedSinkReach_accept_iff hB hD h1 h2).trans (hA a).2.2.symm
        · simp only [↓reduceIte, Option.getD_some]
          have hact' := exists_activeSteps_of_timeout_true hB hD h2
          exact ⟨j, D + 1, by omega, rfl, rfl, hov, fun _ => by simpa using hact',
            fun _ hb => by cases hb⟩
      · simp only [↓reduceIte, Option.getD_some]
        have hov' := overflowReachable_of_clockedSinkReach_true hB hD h1
        refine ⟨j + 1, 1, le_rfl, (roundRadix_succ _ _).symm, rfl, fun j' hj' => ?_,
          fun h => absurd h (lt_irrefl 1), fun _ hb => by cases hb⟩
        rcases (Nat.lt_succ_iff.mp hj').lt_or_eq with hj' | rfl
        · exact hov j' hj'
        · exact hov'

private theorem searchInv_bounds {A : Set α} {T S : α → ℕ}
    (hA : ntm.DecidesInTimeAndSpace enc A T S) {a : α} {s : SearchState}
    (h : SearchInv ntm enc A a s) :
    ∃ j D, 1 ≤ D ∧ s.radix = roundRadix State (enc a).length j ∧ s.depth = D ∧
      j ≤ 4 * S a + 1 ∧ D ≤ Nat.log2 (T a) + 2 ∧
      D ≤ vertexWidth k (roundRadix State (enc a).length j) := by
  rcases h with ⟨j, D, hD, hrad, hdep, hov, hact, -⟩
  have hj : j ≤ 4 * S a + 1 := by
    by_contra hlt
    exact not_overflowReachable_of_runsInSpace (hA a).2.1 le_rfl (hov (4 * S a + 1) (by omega))
  obtain ⟨hD_log, hD_W⟩ := depth_bounds_of_runsInTime (enc a)
    (card_lt_roundRadix (State := State) (enc a).length j) (hA a).1 hD hact
  exact ⟨j, D, hD, hrad, hdep, hj, hD_log, hD_W⟩

private theorem roundRadix_injective (n : ℕ) {j₁ j₂ : ℕ}
    (h : roundRadix State n j₁ = roundRadix State n j₂) : j₁ = j₂ := by
  have hs : 0 < startRadix State n := by have := le_startRadix (State := State) n; omega
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 4) (Nat.eq_of_mul_eq_mul_right hs h)

private theorem exists_search_halts {A : Set α} {T S : α → ℕ}
    (hA : ntm.DecidesInTimeAndSpace enc A T S) (a : α) :
    ∃ m, ((searchStep ntm enc a)^[m] (searchInit (State := State) enc a)).answer.isSome = true := by
  let r (m : ℕ) := (searchStep ntm enc a)^[m] (searchInit (State := State) enc a)
  set M := Nat.log2 (T a) + 3
  have hprog : ∀ m, (∃ t ≤ m, (r t).answer.isSome = true) ∨
      ∃ j D, (r m).radix = roundRadix State (enc a).length j ∧ (r m).depth = D ∧
        j ≤ 4 * S a + 1 ∧ D ≤ Nat.log2 (T a) + 2 ∧ m ≤ j * (M + 1) + D := by
    intro m
    induction m with
    | zero => exact .inr ⟨0, 1, rfl, rfl, Nat.zero_le _, by omega, by omega⟩
    | succ m ih =>
      rcases ih with ⟨t, ht, hdone⟩ | ⟨j, D, hrad, hdep, hj, hD_le, hm_le⟩
      · exact .inl ⟨t, by omega, hdone⟩
      · by_cases hdone : (r m).answer.isSome
        · exact .inl ⟨m, by omega, hdone⟩
        · obtain ⟨j', D', -, hrad', hdep', hj', hD'_le, -⟩ :=
            searchInv_bounds ntm enc hA (searchInv_iterate ntm enc hA a (m + 1))
          have hstep : r (m + 1) = searchStep ntm enc a (r m) :=
            Function.iterate_succ_apply' (searchStep ntm enc a) m _
          change (r (m + 1)).radix = _ at hrad'
          change (r (m + 1)).depth = _ at hdep'
          rw [hstep] at hrad' hdep' ⊢
          dsimp only [searchStep, search] at hrad' hdep' ⊢
          simp only [hdone, Bool.false_eq_true, ↓reduceIte, hrad, hdep] at hrad' hdep' ⊢
          cases h1 : clockedSinkReach ntm true false (roundRadix State (enc a).length j) D (enc a)
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hrad' hdep' ⊢
            cases h2 : clockedSinkReach ntm false true (roundRadix State (enc a).length j) D (enc a)
            · exact .inl ⟨m + 1, le_rfl, by
                rw [hstep]; dsimp only [searchStep, search]
                simp [hdone, hrad, hdep, h1, h2]⟩
            · simp only [h2, ↓reduceIte, Option.getD_some] at hrad' hdep' ⊢
              obtain rfl := roundRadix_injective (State := State) _ hrad'
              exact .inr ⟨j, D + 1, rfl, rfl, hj', hdep' ▸ hD'_le, by omega⟩
          · simp only [h1, ↓reduceIte, Option.getD_some] at hrad' hdep' ⊢
            rw [← roundRadix_succ] at hrad'
            obtain rfl := roundRadix_injective (State := State) _ hrad'
            have hstep_le : j * (M + 1) + D + 1 ≤ (j + 1) * (M + 1) + 1 := by
              dsimp only [M]
              nlinarith
            exact .inr ⟨j + 1, 1, (roundRadix_succ _ _).symm, rfl, hj', by omega, by omega⟩
  rcases hprog ((4 * S a + 1) * (M + 1) + M + 1) with ⟨t, -, ht⟩ | ⟨j, D, -, -, hj, hD_le, hle⟩
  · exact ⟨t, ht⟩
  · exfalso
    have hmul : j * (M + 1) ≤ (4 * S a + 1) * (M + 1) := Nat.mul_le_mul_right _ hj
    dsimp only [M] at hmul hle
    omega

private theorem roundBudget_searchInv_le {A : Set α} {T S : α → ℕ}
    (hA : ntm.DecidesInTimeAndSpace enc A T S) {a : α} {s : SearchState}
    (h : SearchInv ntm enc A a s) :
    let Wc : ℕ := Fintype.card (Register k) * (Fintype.card (Option State) + 8) + 1
    let C : ℕ := 3 * (4 * Wc + 2 * (Fintype.card (Option State) + 9) + 6)
    roundBudget (k := k) enc (s, a) ≤
      C * ((S a + Nat.log2 (enc a).length + 1) * (Nat.log2 (T a) + 1)) := by
  intro Wc C
  obtain ⟨j, D, -, hrad, hdep, hj, hD_log, hD_W⟩ := searchInv_bounds ntm enc hA h
  have hBl : (encNat (roundRadix State (enc a).length j)).length ≤
      2 * j + Nat.log2 (enc a).length + Fintype.card (Option State) + 5 :=
    length_encNat_eq_size _ ▸ Nat.size_le.mpr <|
      (roundRadix_le_two_pow (State := State) (enc a).length j).trans_lt
        (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hW := vertexWidth_roundRadix_le k State (enc a).length j
  have ho : (encOption encBool s.answer).length ≤ 2 := by
    cases s.answer <;> simp
  simp only [roundBudget, encSearch_apply, encSearchFields, length_encProd,
    encUnary_apply, List.length_replicate, hrad, hdep]
  set R := Fintype.card (Register k)
  set q := Fintype.card (Option State)
  set W := vertexWidth k (roundRadix State (enc a).length j)
  set Bl := (encNat (roundRadix State (enc a).length j)).length
  set ol := (encOption encBool s.answer).length
  set ℓ := Nat.log2 (enc a).length
  set LS := S a + ℓ + 1 with hLS
  set LT := Nat.log2 (T a) + 1 with hLT
  have hW' : W ≤ Wc * LS := by
    have hlin : 2 * j + ℓ + q + 4 ≤ (q + 8) * LS := by nlinarith [hLS]
    have hmul : R * (2 * j + ℓ + q + 4) ≤ R * ((q + 8) * LS) := Nat.mul_le_mul_left R hlin
    dsimp only [Wc]
    nlinarith [hLS]
  have hBl' : Bl ≤ (q + 9) * LS := by nlinarith [hLS]
  have h₁ : D + 1 ≤ 3 * LT := by omega
  have h₂ : W + D + (2 * Bl + 1 + (2 * D + 1 + ol)) + ℓ + 1 ≤ (4 * Wc + 2 * (q + 9) + 6) * LS := by
    nlinarith [hLS]
  calc (D + 1) * (W + D + (2 * Bl + 1 + (2 * D + 1 + ol)) + ℓ + 1)
      ≤ (3 * LT) * ((4 * Wc + 2 * (q + 9) + 6) * LS) := Nat.mul_le_mul h₁ h₂
    _ = C * (LS * LT) := by
      dsimp only [C]
      ring

end Round

end TimeSpaceSavitchImpl

/-- **Time-bounded Savitch's theorem on machines** [Savitch1970]: a problem decided by a
finite-state binary nondeterministic machine within time `T` and space `S` simultaneously is
decided by a deterministic machine within space
`O((S a + log₂ |enc a| + 1) * (log₂ (T a) + 1))`. Neither `T` nor `S` is assumed constructible. -/
theorem exists_decidableInTimeAndSpace_mul_log {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {k : ℕ} {State : Type} [Finite State] {ntm : MultiTapeNTM k Bool State} {T S : α → ℕ}
    (hA : ntm.DecidesInTimeAndSpace enc A T S) :
    ∃ t c, MultiTapeTM.DecidableInTimeAndSpace A enc t
      fun a => c * ((S a + Nat.log2 (enc a).length + 1) * (Nat.log2 (T a) + 1)) := by
  classical
  let : Fintype State := Fintype.ofFinite State
  open MultiTapeTM ConfigurationGraph ComputableInSpaceWithOutput in
  let r (a : α) (m : ℕ) : SearchState :=
    (searchStep ntm enc a)^[m] (searchInit (State := State) enc a)
  have hex_halt := exists_search_halts ntm enc hA
  let stop (a : α) : ℕ := Nat.find (hex_halt a)
  have hinit : ComputableInSpaceWithOutput (searchInit (State := State) enc) enc encSearch
      fun a => Nat.log2 (enc a).length :=
    (encSearch_mk_budget
      (budget_natMul (budget_natAdd (inputLength enc) (budget_const 2)) (budget_const _))
      (budget_const (encB := encUnary) 1) (budget_const none)).of_enc_eq fun a => by
        dsimp only [searchInit]
        rw [roundRadix_zero]
        rfl
  let Wc : ℕ := Fintype.card (Register k) * (Fintype.card (Option State) + 8) + 1
  let C : ℕ := 3 * (4 * Wc + 2 * (Fintype.card (Option State) + 9) + 6)
  have hloop := loopWith (step := search ntm enc)
    (B := fun a => C * ((S a + Nat.log2 (enc a).length + 1) * (Nat.log2 (T a) + 1)))
    r stop hinit (search_inSpace ntm enc) (fun _ => rfl)
    (fun a m hm => by
      have hnot : (r a m).answer.isSome = false :=
        Bool.eq_false_iff.mpr (Nat.find_min (hex_halt a) hm)
      rw [show r a (m + 1) = searchStep ntm enc a (r a m) from
        Function.iterate_succ_apply' (searchStep ntm enc a) m _]
      dsimp only [searchStep, search]
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> rfl)
    (fun a => by
      have hdone : (r a (stop a)).answer.isSome = true := Nat.find_spec (hex_halt a)
      simp only [search, hdone, ↓reduceIte])
    (fun a m _ => roundBudget_searchInv_le ntm enc hA (searchInv_iterate ntm enc hA a m))
  have hans_eq (a : α) : (r a (stop a)).answer.getD false = decide (a ∈ A) := by
    have hdone : (r a (stop a)).answer.isSome = true := Nat.find_spec (hex_halt a)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hdone
    obtain ⟨-, -, -, -, -, -, -, hans⟩ := searchInv_iterate ntm enc hA a (stop a)
    rw [hb, Option.getD_some, Bool.eq_iff_iff, decide_eq_true_iff]
    exact hans b hb
  obtain ⟨t, c, h, -⟩ := ((budget_optionGetD false (encSearch_answer_budget hloop)).of_enc_eq
    (encC := encBool) (g := fun a => decide (a ∈ A))
    fun a => congrArg encBool (hans_eq a).symm).weaken
      (S₁ := fun a => (S a + Nat.log2 (enc a).length + 1) * (Nat.log2 (T a) + 1))
      ⟨C + 2, fun a => by
        have h1 : 1 ≤ (S a + Nat.log2 (enc a).length + 1) * (Nat.log2 (T a) + 1) :=
          Nat.mul_pos (by omega) (by omega)
        have h2 : Nat.log2 (enc a).length ≤
            (S a + Nat.log2 (enc a).length + 1) * (Nat.log2 (T a) + 1) :=
          (show Nat.log2 (enc a).length ≤ S a + Nat.log2 (enc a).length + 1 by omega).trans
            (Nat.le_mul_of_pos_right _ (by omega))
        nlinarith⟩
  exact ⟨t, 2 * c, decidableInTimeAndSpace_iff.mpr ⟨_, h.mono (fun _ => le_rfl) fun a => by
    have h1 : 1 ≤ (S a + Nat.log2 (enc a).length + 1) * (Nat.log2 (T a) + 1) :=
      Nat.mul_pos (by omega) (by omega)
    nlinarith, fun a => by simp⟩⟩

end Turing.MultiTapeNTM

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM Filter

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

/-! ### Simultaneous nondeterministic time and space (`NTISP` and `coNTISP`) -/

/-- The problems decidable by one finite-state binary nondeterministic machine within time `O(t n)`
and space `O(s n)` simultaneously, that is within time `c₁ * t n + c₂` and space `c₁ * s n + c₂`
for constants `c₁` and `c₂`, on instances whose encoding under `enc` has length `n`
[Fortnow and van Melkebeek][FortnowVanMelkebeek2000]. Every computation path of at least the time
bound ends halted, and every computation prefix visits at most the space bound in work-tape
cells. -/
def NTISP (enc : α ↪ List Bool) (t s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (ntm : MultiTapeNTM k Bool State)
    (c₁ c₂ : ℕ), ntm.DecidesInTimeAndSpace enc A
      (fun a => c₁ * t (enc a).length + c₂) (fun a => c₁ * s (enc a).length + c₂)}

/-- The complements of the problems in `NTISP enc t s`, under the same encoding. -/
def coNTISP (enc : α ↪ List Bool) (t s : ℕ → ℕ) : Set (Set α) :=
  {A | Aᶜ ∈ NTISP enc t s}

/-- Membership in `NTISP` unfolded to one nondeterministic machine and linear constants. -/
theorem mem_NTISP_iff {t s : ℕ → ℕ} : A ∈ NTISP enc t s ↔
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (ntm : MultiTapeNTM k Bool State)
      (c₁ c₂ : ℕ), ntm.DecidesInTimeAndSpace enc A
        (fun a => c₁ * t (enc a).length + c₂) (fun a => c₁ * s (enc a).length + c₂) :=
  Iff.rfl

/-- A problem belongs to `coNTISP` exactly when its complement belongs to `NTISP`. -/
theorem mem_coNTISP_iff {t s : ℕ → ℕ} : A ∈ coNTISP enc t s ↔ Aᶜ ∈ NTISP enc t s :=
  Iff.rfl

/-- Complement duality between `coNTISP` and `NTISP`: `Aᶜ ∈ coNTISP enc t s ↔ A ∈ NTISP enc t s`. -/
theorem compl_mem_coNTISP_iff {t s : ℕ → ℕ} : Aᶜ ∈ coNTISP enc t s ↔ A ∈ NTISP enc t s := by
  rw [mem_coNTISP_iff, compl_compl]

/-- `NTISP` depends on both bounds only up to a constant factor and an additive constant. -/
theorem NTISP_mono_of_le_mul_add {t₁ t₂ s₁ s₂ : ℕ → ℕ} {C : ℕ}
    (ht : ∀ n, t₁ n ≤ C * t₂ n + C) (hs : ∀ n, s₁ n ≤ C * s₂ n + C) :
    NTISP enc t₁ s₁ ⊆ NTISP enc t₂ s₂ := by
  rintro A ⟨k, State, hfin, ntm, c₁, c₂, hA⟩
  exact ⟨k, State, hfin, ntm, c₁ * C, c₁ * C + c₂,
    hA.mono (fun _ => Nat.mul_add_le_mul_add_of_le_mul_add (ht _) c₁ c₂)
      fun _ => Nat.mul_add_le_mul_add_of_le_mul_add (hs _) c₁ c₂⟩

/-- `NTISP` is monotone in both bounds. -/
theorem NTISP_mono {t₁ t₂ s₁ s₂ : ℕ → ℕ} (ht : ∀ n, t₁ n ≤ t₂ n) (hs : ∀ n, s₁ n ≤ s₂ n) :
    NTISP enc t₁ s₁ ⊆ NTISP enc t₂ s₂ :=
  NTISP_mono_of_le_mul_add (C := 1) (fun n => by have := ht n; omega) fun n => by
    have := hs n; omega

/-- `NTISP` depends on both bounds only eventually. -/
theorem NTISP_mono_of_eventually_le {t₁ t₂ s₁ s₂ : ℕ → ℕ}
    (ht : ∀ᶠ n in atTop, t₁ n ≤ t₂ n) (hs : ∀ᶠ n in atTop, s₁ n ≤ s₂ n) :
    NTISP enc t₁ s₁ ⊆ NTISP enc t₂ s₂ := by
  obtain ⟨Ct, hCt⟩ := Nat.exists_le_mul_add_of_eventually_le ht
  obtain ⟨Cs, hCs⟩ := Nat.exists_le_mul_add_of_eventually_le hs
  exact NTISP_mono_of_le_mul_add (C := max Ct Cs)
    (fun n => (hCt n).trans (Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _))
      (le_max_left _ _)))
    (fun n => (hCs n).trans (Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_right _ _))
      (le_max_right _ _)))

/-- `coNTISP` absorbs constant factors and additive constants in both bounds. -/
theorem coNTISP_mono_of_le_mul_add {t₁ t₂ s₁ s₂ : ℕ → ℕ} {C : ℕ}
    (ht : ∀ n, t₁ n ≤ C * t₂ n + C) (hs : ∀ n, s₁ n ≤ C * s₂ n + C) :
    coNTISP enc t₁ s₁ ⊆ coNTISP enc t₂ s₂ :=
  fun _ hA => NTISP_mono_of_le_mul_add ht hs hA

/-- `coNTISP` is monotone in both bounds. -/
theorem coNTISP_mono {t₁ t₂ s₁ s₂ : ℕ → ℕ} (ht : ∀ n, t₁ n ≤ t₂ n) (hs : ∀ n, s₁ n ≤ s₂ n) :
    coNTISP enc t₁ s₁ ⊆ coNTISP enc t₂ s₂ :=
  fun _ hA => NTISP_mono ht hs hA

/-- Every deterministic simultaneous time-and-space decider is a nondeterministic one
(`TISP ⊆ NTISP`). -/
theorem TISP_subset_NTISP {t s : ℕ → ℕ} : TISP enc t s ⊆ NTISP enc t s := by
  intro A hA
  obtain ⟨c, hc, -⟩ := mem_TISP_iff_computableInO.mp hA
  obtain ⟨k, State, hfin, tm, htm⟩ := hc
  refine ⟨k, State, hfin, tm.toMultiTapeNTM, c, c,
    (htm.decidesInTimeAndSpace fun a => by simp [indicator]).mono
      (fun _ => (Nat.mul_succ _ _).le) fun _ => (Nat.mul_succ _ _).le⟩

/-- Since `TISP` is closed under complement, `TISP ⊆ coNTISP`. -/
theorem TISP_subset_coNTISP {t s : ℕ → ℕ} : TISP enc t s ⊆ coNTISP enc t s :=
  fun _ hA => TISP_subset_NTISP (compl_mem_TISP hA)

/-- Forgetting the space bound gives `NTISP t s ⊆ NTIME t`. -/
theorem NTISP_subset_NTIME {t s : ℕ → ℕ} : NTISP enc t s ⊆ NTIME enc t :=
  fun _ ⟨k, State, hfin, ntm, c₁, c₂, hA⟩ => ⟨c₁, c₂, k, State, hfin, ntm, hA.decidesInTime⟩

/-- Forgetting the explicit time bound gives `NTISP t s ⊆ NSPACE s`. -/
theorem NTISP_subset_NSPACE {t s : ℕ → ℕ} : NTISP enc t s ⊆ NSPACE enc s :=
  fun _ ⟨k, State, hfin, ntm, c₁, c₂, hA⟩ => ⟨k, State, hfin, ntm, c₁, c₂, hA.decidesInSpace⟩

/-- Complement counterpart of `NTISP_subset_NSPACE`: `coNTISP t s ⊆ coNSPACE s`. -/
theorem coNTISP_subset_coNSPACE {t s : ℕ → ℕ} : coNTISP enc t s ⊆ coNSPACE enc s :=
  fun _ hA => NTISP_subset_NSPACE hA

/-- A nondeterministic machine running in time `O(t)` visits at most `O(t)` work-tape cells. -/
theorem NTIME_subset_NTISP {t : ℕ → ℕ} : NTIME enc t ⊆ NTISP enc t t := by
  rintro A ⟨c₁, c₂, k, State, hfin, ntm, hA⟩
  refine ⟨k, State, hfin, ntm, (k + 1) * c₁, (k + 1) * (c₂ + 1), fun a => ?_⟩
  obtain ⟨htime, hacc⟩ := hA a
  have heq (X : ℕ) : k * (c₁ * X + c₂ + 1) + (c₁ * X + (c₂ + 1)) =
      (k + 1) * c₁ * X + (k + 1) * (c₂ + 1) := by ring
  refine ⟨htime.mono (by dsimp only; have := heq (t (enc a).length); omega),
    htime.runsInSpace.mono (by dsimp only; have := heq (t (enc a).length); omega), hacc⟩

/-- With equal bounds, simultaneous nondeterministic time and space is `NTIME`. -/
theorem NTISP_self_eq_NTIME {t : ℕ → ℕ} : NTISP enc t t = NTIME enc t :=
  Set.Subset.antisymm NTISP_subset_NTIME NTIME_subset_NTISP

/-! ### Time-bounded Savitch's theorem (`NTISP(t, s) ⊆ DSPACE((s + log₂ n + 1)(log₂ t + 1))`) -/

private theorem log2_affine_le_mul (c₁ c₂ x : ℕ) :
    Nat.log2 (c₁ * x + c₂) + 1 ≤
      (Nat.log2 (c₁ + c₂ + 1) + 3) * (Nat.log2 x + 1) := by
  by_cases hz : c₁ * x + c₂ = 0
  · simp only [hz, Nat.log2_zero, zero_add]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  · have hc_lt : c₁ + c₂ + 1 < 2 ^ (Nat.log2 (c₁ + c₂ + 1) + 1) := Nat.lt_log2_self
    have hx_lt : x + 1 ≤ 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
    have hprod_lt : c₁ * x + c₂ <
        2 ^ ((Nat.log2 (c₁ + c₂ + 1) + 2) + Nat.log2 x) := by
      have hle : c₁ * x + c₂ ≤ (c₁ + c₂ + 1) * (x + 1) := by nlinarith
      calc c₁ * x + c₂
          ≤ (c₁ + c₂ + 1) * (x + 1) := hle
        _ < 2 ^ (Nat.log2 (c₁ + c₂ + 1) + 1) * (x + 1) :=
            Nat.mul_lt_mul_of_pos_right hc_lt (Nat.succ_pos x)
        _ ≤ 2 ^ (Nat.log2 (c₁ + c₂ + 1) + 1) * 2 ^ (Nat.log2 x + 1) :=
            Nat.mul_le_mul_left _ hx_lt
        _ = 2 ^ ((Nat.log2 (c₁ + c₂ + 1) + 2) + Nat.log2 x) := by
            rw [← pow_add]; ring_nf
    have hlog := (Nat.log2_lt hz).mpr hprod_lt
    have hlin : (Nat.log2 (c₁ + c₂ + 1) + 2) + Nat.log2 x ≤
        (Nat.log2 (c₁ + c₂ + 1) + 3) * (Nat.log2 x + 1) := by nlinarith
    omega

/-- **Time-bounded Savitch's theorem** [Savitch1970]: every problem in `NTISP enc t s` lies in
`DSPACE enc (fun n => (s n + Nat.log2 n + 1) * (Nat.log2 (t n) + 1))`, with no constructibility
assumption on `t` or `s`. Whenever `s n` grows faster than `log₂ (t n)`, this strictly improves on
classic Savitch's `O((s n + log₂ n) ^ 2)` bound. -/
theorem NTISP_subset_DSPACE_mul_log {t s : ℕ → ℕ} :
    NTISP enc t s ⊆
      DSPACE enc fun n => (s n + Nat.log2 n + 1) * (Nat.log2 (t n) + 1) := by
  rintro A ⟨k, State, _, ntm, c₁, c₂, hA⟩
  obtain ⟨tmTime, c, hsim⟩ := MultiTapeNTM.exists_decidableInTimeAndSpace_mul_log hA
  set K := c * (c₁ + c₂ + 1) * (Nat.log2 (c₁ + c₂ + 1) + 3)
  refine mem_DSPACE_iff.mpr ⟨K, 0, tmTime,
    ComputableInTimeAndSpace.mono hsim (fun _ => le_rfl) fun a => ?_⟩
  set n := (enc a).length
  have hS : c₁ * s n + c₂ + Nat.log2 n + 1 ≤
      (c₁ + c₂ + 1) * (s n + Nat.log2 n + 1) := by nlinarith
  have hT : Nat.log2 (c₁ * t n + c₂) + 1 ≤
      (Nat.log2 (c₁ + c₂ + 1) + 3) * (Nat.log2 (t n) + 1) := log2_affine_le_mul c₁ c₂ (t n)
  calc c * ((c₁ * s n + c₂ + Nat.log2 n + 1) * (Nat.log2 (c₁ * t n + c₂) + 1))
      ≤ c * (((c₁ + c₂ + 1) * (s n + Nat.log2 n + 1)) *
          ((Nat.log2 (c₁ + c₂ + 1) + 3) * (Nat.log2 (t n) + 1))) :=
        Nat.mul_le_mul_left c (Nat.mul_le_mul hS hT)
    _ = K * ((s n + Nat.log2 n + 1) * (Nat.log2 (t n) + 1)) + 0 := by
        dsimp only [K]; ring

/-- **Time-bounded Savitch's theorem for `coNTISP`**: since `DSPACE` is closed under complement
(`Cslib.Complexity.compl_mem_DSPACE`), `coNTISP enc t s` satisfies the same deterministic space
bound as `NTISP enc t s`. -/
theorem coNTISP_subset_DSPACE_mul_log {t s : ℕ → ℕ} :
    coNTISP enc t s ⊆
      DSPACE enc fun n => (s n + Nat.log2 n + 1) * (Nat.log2 (t n) + 1) := by
  intro A hA
  simpa only [compl_compl] using compl_mem_DSPACE (NTISP_subset_DSPACE_mul_log hA)

/-! ### Unconditional strict separation from linear deterministic space (`DSPACE encBits id`) -/

private theorem log2_succ_pow_add_one_le (k n : ℕ) :
    Nat.log2 ((n + 1) ^ k) + 1 ≤ (k + 1) * (Nat.log2 n + 1) := by
  by_cases hz : (n + 1) ^ k = 0
  · simp only [hz, Nat.log2_zero, zero_add]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  · have hn : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    have hpow : (n + 1) ^ k < 2 ^ (k * (Nat.log2 n + 1) + 1) := by
      calc (n + 1) ^ k
          ≤ (2 ^ (Nat.log2 n + 1)) ^ k := Nat.pow_le_pow_left hn k
        _ = 2 ^ ((Nat.log2 n + 1) * k) := (pow_mul 2 _ k).symm
        _ = 2 ^ (k * (Nat.log2 n + 1)) := by rw [Nat.mul_comm]
        _ < 2 ^ (k * (Nat.log2 n + 1) + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hlog := (Nat.log2_lt hz).mpr hpow
    have hlin : k * (Nat.log2 n + 1) + 1 ≤ (k + 1) * (Nat.log2 n + 1) := by nlinarith
    omega

private theorem cube_le_const_mul_two_pow : ∀ m : ℕ, (m + 1) ^ 3 ≤ 64 * 2 ^ m
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | 5 => by decide
  | m + 6 => by
    have ih := cube_le_const_mul_two_pow (m + 5)
    have hstep : (m + 7) ^ 3 ≤ 2 * (m + 6) ^ 3 := by
      have : (m + 7) ^ 3 = (m + 6) ^ 3 + 3 * (m + 6) ^ 2 + 3 * (m + 6) + 1 := by ring
      have h1 : 3 * (m + 6) ^ 2 + 3 * (m + 6) + 1 ≤ (m + 6) ^ 3 := by nlinarith
      omega
    calc (m + 6 + 1) ^ 3 = (m + 7) ^ 3 := rfl
      _ ≤ 2 * (m + 6) ^ 3 := hstep
      _ ≤ 2 * (64 * 2 ^ (m + 5)) := Nat.mul_le_mul_left 2 ih
      _ = 64 * 2 ^ (m + 6) := by rw [pow_succ]; ring

private theorem eventually_mul_savitch_poly_sublinear_le_id (k c : ℕ) :
    ∀ᶠ n in atTop,
      c * ((n / (Nat.log2 n + 1) ^ 2 + Nat.log2 n + 1) *
        (Nat.log2 ((n + 1) ^ k) + 1)) + c ≤ n := by
  set M := 4 * (c + 1) * (k + 1) * 64 + 4
  filter_upwards [eventually_ge_atTop (2 ^ M)] with n hn
  have hn_pos : n ≠ 0 := by
    have := Nat.one_le_two_pow (n := M)
    omega
  set L := Nat.log2 n
  have hLM : M ≤ L := (Nat.le_log2 hn_pos).mpr hn
  have h2L_le_n : 2 ^ L ≤ n := Nat.log2_self_le hn_pos
  have hlog_pow := log2_succ_pow_add_one_le k n
  have hdiv_sq : (n / (L + 1) ^ 2) * (L + 1) ^ 2 ≤ n := Nat.div_mul_le_self n ((L + 1) ^ 2)
  have hterm1 : 4 * (c * (k + 1) * ((n / (L + 1) ^ 2) * (L + 1))) ≤ n := by
    have hcoeff : 4 * c * (k + 1) ≤ L + 1 := by dsimp only [M] at hLM; nlinarith
    calc 4 * (c * (k + 1) * ((n / (L + 1) ^ 2) * (L + 1)))
        = (n / (L + 1) ^ 2) * (L + 1) * (4 * c * (k + 1)) := by ring
      _ ≤ (n / (L + 1) ^ 2) * (L + 1) * (L + 1) := Nat.mul_le_mul_left _ hcoeff
      _ = (n / (L + 1) ^ 2) * (L + 1) ^ 2 := by ring
      _ ≤ n := hdiv_sq
  have hcube := cube_le_const_mul_two_pow L
  have hterm2 : 4 * (c * (k + 1) * (L + 1) ^ 2 + c) ≤ n := by
    have hcoeff2 : 4 * (c + 1) * (k + 1) * 64 ≤ L + 1 := by dsimp only [M] at hLM; omega
    have hsq_cube : 4 * (c + 1) * (k + 1) * 64 * (L + 1) ^ 2 ≤ (L + 1) ^ 3 := by
      calc 4 * (c + 1) * (k + 1) * 64 * (L + 1) ^ 2
          ≤ (L + 1) * (L + 1) ^ 2 := Nat.mul_le_mul_right _ hcoeff2
        _ = (L + 1) ^ 3 := by ring
    have h64 : 64 * (4 * (c + 1) * (k + 1) * (L + 1) ^ 2) ≤ 64 * n := by
      calc 64 * (4 * (c + 1) * (k + 1) * (L + 1) ^ 2)
          = 4 * (c + 1) * (k + 1) * 64 * (L + 1) ^ 2 := by ring
        _ ≤ (L + 1) ^ 3 := hsq_cube
        _ ≤ 64 * 2 ^ L := hcube
        _ ≤ 64 * n := Nat.mul_le_mul_left 64 h2L_le_n
    have hdiv64 : 4 * (c + 1) * (k + 1) * (L + 1) ^ 2 ≤ n := by omega
    have hc_le : 4 * (c * (k + 1) * (L + 1) ^ 2 + c) ≤
        4 * (c + 1) * (k + 1) * (L + 1) ^ 2 := by
      have h1 : 1 ≤ (k + 1) * (L + 1) ^ 2 :=
        Nat.mul_pos (Nat.succ_pos k) (Nat.pow_pos (Nat.succ_pos L))
      nlinarith
    exact hc_le.trans hdiv64
  have hprod : (n / (L + 1) ^ 2 + L + 1) * (Nat.log2 ((n + 1) ^ k) + 1) ≤
      (k + 1) * ((n / (L + 1) ^ 2) * (L + 1)) + (k + 1) * (L + 1) ^ 2 := by
    calc (n / (L + 1) ^ 2 + L + 1) * (Nat.log2 ((n + 1) ^ k) + 1)
        ≤ (n / (L + 1) ^ 2 + (L + 1)) * ((k + 1) * (L + 1)) :=
          Nat.mul_le_mul_left _ hlog_pow
      _ = (k + 1) * ((n / (L + 1) ^ 2) * (L + 1)) + (k + 1) * (L + 1) ^ 2 := by ring
  have hmul : c * ((n / (L + 1) ^ 2 + L + 1) * (Nat.log2 ((n + 1) ^ k) + 1)) ≤
      c * (k + 1) * ((n / (L + 1) ^ 2) * (L + 1)) + c * (k + 1) * (L + 1) ^ 2 :=
    (Nat.mul_le_mul_left c hprod).trans_eq (by ring)
  omega

/-- **Unconditional strict separation of polynomial-time, `O(n / log² n)`-space nondeterministic
computation from linear deterministic space**: for every degree `k : ℕ`,
`NTISP encBits (fun n => (n + 1) ^ k) (fun n => n / (Nat.log2 n + 1) ^ 2) ⊂ DSPACE encBits id`.
Follows by combining `NTISP_subset_DSPACE_mul_log` (which places the left-hand side inside
`DSPACE(O(k · n / log n))`) with the deterministic space hierarchy theorem
(`Cslib.Complexity.DSPACE_ssubset_DSPACE`). Since `TISP ⊆ NTISP`, the same strict inclusion holds
for `TISP`. -/
theorem NTISP_poly_sublinear_ssubset_DSPACE_id (k : ℕ) :
    NTISP encBits (fun n => (n + 1) ^ k) (fun n => n / (Nat.log2 n + 1) ^ 2) ⊂
      DSPACE encBits id :=
  NTISP_subset_DSPACE_mul_log.trans_ssubset <|
    DSPACE_ssubset_DSPACE spaceConstructible_id Nat.log2_le_self
      (eventually_mul_savitch_poly_sublinear_le_id k)

/-- Complement counterpart of `NTISP_poly_sublinear_ssubset_DSPACE_id`: for every `k : ℕ`,
`coNTISP encBits (fun n => (n + 1) ^ k) (fun n => n / (Nat.log2 n + 1) ^ 2) ⊂ DSPACE encBits id`. -/
theorem coNTISP_poly_sublinear_ssubset_DSPACE_id (k : ℕ) :
    coNTISP encBits (fun n => (n + 1) ^ k) (fun n => n / (Nat.log2 n + 1) ^ 2) ⊂
      DSPACE encBits id :=
  coNTISP_subset_DSPACE_mul_log.trans_ssubset <|
    DSPACE_ssubset_DSPACE spaceConstructible_id Nat.log2_le_self
      (eventually_mul_savitch_poly_sublinear_le_id k)

end Cslib.Complexity
