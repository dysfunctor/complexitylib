/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
public import CslibFrontier.Computability.Complexity.Classes.Advice
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Crypto.Primitives.PRG.Circuit

import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.Generator
import CslibFrontier.Computability.Circuit.Boolean.PPoly.Closure
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.Generator
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EasyWitnessLemma
import CslibFrontier.Computability.Complexity.Classes.MIP.Arithmetization
import CslibFrontier.Computability.Complexity.Classes.PH.Meyer
import CslibFrontier.Computability.Complexity.Problems.BoundedHalting
import CslibFrontier.Computability.MCSP.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Constructivity is unavoidable for `NEXP` lower bounds (Williams 2013/2016)

In the Razborov–Rudich natural proofs framework [RazborovRudich1997], a combinatorial property
`C : ∀ n, Set (BooleanFunction n)` is *natural* against `P/poly` when it satisfies three
conditions: **usefulness** (`NaturalProof.IsUseful PPoly C`), **constructivity** (its truth-table
language `truthTableLanguage C` is efficiently decidable in the truth-table length `N = 2 ^ n`),
and **largeness** (`NaturalProof.IsLarge C`, holding for at least a `2 ^ (-O(n))` fraction of all
`2 ^ 2 ^ n` Boolean functions on `n` inputs).

Ryan Williams [Williams2016] (Theorem 1.1; STOC 2013; arXiv:1212.1891v3, pp. 2, 11, 16) proved that
for typical nonuniform circuit classes—here instantiated at De Morgan `P/poly`—**constructivity and
usefulness are unavoidable** for `NEXP` circuit lower bounds:

$$\mathsf{NEXP} \not\subseteq \mathsf{P/poly} \iff
  \exists C,\ (\exists^\infty n,\ (C\ n).\mathrm{Nonempty}) \;\wedge\;
  \mathrm{IsUseful}\ \mathsf{PPoly}\ C \;\wedge\;
  \exists c,\ \mathrm{truthTableLanguage}\ C \in
    \mathsf{P}/(c \cdot (\lfloor \log_2 N \rfloor + 1)).$$

Here `N = 2 ^ n` is the length of a truth table on `n` variables, so `O(log N) = O(n)` bits of
advice are supplied per input length (`Cslib.Complexity.PWithAdvice`), which lies strictly inside
`P/poly` (`PWithAdvice_subset_PPoly`). Allowing `poly(N) = 2 ^ O(n)` bits of advice
(`P/poly`-constructivity without largeness) would make the right-hand side unconditionally true by
hardwiring a single Shannon-hard truth table per length.

Combined with the Razborov–Rudich natural proofs barrier (`not_isUseful_PPoly_of_isNatural`,
`not_isUseful_PPoly_of_isNatural_of_generator`), this shows that **largeness** is the property
that must be avoided under standard cryptographic assumptions: whenever exponentially secure
polynomial-size keyed function families (or subexponentially secure polynomial-size
length-doubling pseudorandom generators) exist, every `P/O(log N)`-constructive property useful
against `P/poly` fails `IsLarge` and `IsNatural PPoly`.

## Model and scope notes

* Circuit size counts all De Morgan gates (`AND`, `OR`, `NOT`, and constants), matching
  `Cslib.Circuits.Boolean.PPoly` and `Cslib.Circuits.Boolean.NaturalProof`.
* Uniform time is native binary multi-tape Turing machine polynomial time
  (`Turing.MultiTapeTM.ComputableInPolyTime`) with exact advice length
  `Cslib.Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1))`.
* **Usefulness convention (`a.e.` vs. `i.o.`):** [Williams2016, arXiv:1212.1891v3, p. 2] states
  usefulness in the infinitely-often form (`∀ k, ∃ᶠ n, (C n).Nonempty ∧ ∀ g ∈ SIZE(n^k), g ∉ C n`)
  and notes the almost-everywhere convention in Footnote 10 (p. 9). This formalization follows
  `NaturalProof.IsUseful` (`∀ L ∈ PPoly, ∀ᶠ n, L.slice n ∉ C n`, i.e., `a.e.`-exclusion) paired
  with `∃ᶠ n, (C n).Nonempty` (cf.
  `CslibFrontier.Computability.Circuit.Boolean.NaturalProof.SelfReducible`). For the existential `↔`
  characterization (`not_NEXP_subset_PPolyOn_iff_exists_useful_PWithAdvice_log`) both conventions
  are equivalent because the forward direction constructs an `a.e.`-useful property; the standalone
  converse `not_NEXP_subset_PPolyOn_of_useful_PWithAdvice_log` takes the stronger `a.e.`-exclusion
  hypothesis `IsUseful PPoly C`.
* This module formalizes the `P/poly` instantiation of [Williams2016, Theorem 1.1] together with
  shared `E`-slice `P/1`-constructivity and singleton non-largeness lemmas reused by
  `CslibFrontier.Computability.Circuit.Boolean.NaturalProof.WilliamsLowDepth`.

## Main results

* `Cslib.Circuits.Boolean.exists_useful_PWithAdvice_one_of_not_EXP_subset_PPolyOn`:
  `EXP ⊄ P/poly` implies an infinitely-often nonempty, `P/1`-constructive, non-large property
  useful against `P/poly`.
* `Cslib.Circuits.Boolean.exists_useful_PWithAdvice_log_of_not_NEXP_subset_PPolyOn`:
  `NEXP ⊄ P/poly` implies an infinitely-often nonempty, `P/O(log N)`-constructive property
  useful against `P/poly`.
* `Cslib.Circuits.Boolean.not_NEXP_subset_PPolyOn_of_useful_PWithAdvice_log`:
  conversely, any infinitely-often nonempty, `P/O(log N)`-constructive property with
  `IsUseful PPoly C` (`a.e.`-exclusion) implies `NEXP ⊄ P/poly`.
* `Cslib.Circuits.Boolean.not_NEXP_subset_PPolyOn_iff_exists_useful_PWithAdvice_log`:
  **Williams's theorem** [Williams2016, Theorem 1.1] for `P/poly`.
* `Cslib.Circuits.Boolean.not_isLarge_of_useful_PWithAdvice_log`,
  `Cslib.Circuits.Boolean.not_isLarge_of_useful_PWithAdvice_log_of_generator`:
  under exponentially secure polynomial-size keyed function families (or a subexponentially
  secure length-doubling PRG), every `P/O(log N)`-constructive property useful against `P/poly`
  fails largeness and `P/poly`-naturality.
* `Cslib.Circuits.Boolean.exists_useful_constructive_not_isLarge_of_not_NEXP_subset_PPolyOn`:
  combining Williams's theorem with Razborov–Rudich, `NEXP ⊄ P/poly` plus a subexponentially
  secure PRG yields a `P/O(log N)`-constructive (hence `P/poly`-constructive) property useful
  against `P/poly` that is not large.

## References

* [O. Goldreich, S. Goldwasser, S. Micali, *How to construct random functions*][GGM1986]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [R. M. Karp, R. J. Lipton, *Some connections between nonuniform and uniform complexity
  classes*][KarpLipton1980]
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997]
* [R. R. Williams, *Natural proofs versus derandomization*][Williams2016]
-/

public section

namespace Cslib.Circuits.Boolean

open Filter Finset MCSP NaturalProof Complexity
open _root_.Turing _root_.Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Logic.PL

/-! ### Shared truth-table, usefulness, and succinct-tableau helpers -/

/-- On truth tables of length `2 ^ m`, `MCSP.tableFunction` agrees with the inverse of
`MCSP.truthTable`. -/
private theorem tableFunction_eq_truthTable_symm {m : ℕ} {T : List Bool} (hT : T.length = 2 ^ m) :
    MCSP.tableFunction m T =
      (MCSP.truthTable m).symm (fun i => T[i.val]'(i.isLt.trans_eq hT.symm)) := by
  let f : BooleanFunction m :=
    (MCSP.truthTable m).symm (fun i => T[i.val]'(i.isLt.trans_eq hT.symm))
  have hof : List.ofFn (MCSP.truthTable m f) = T :=
    List.ext_getElem (by simp only [List.length_ofFn, hT]) fun i _ _ => by
      simp only [List.getElem_ofFn, f, Equiv.apply_symm_apply]
  exact (congrArg (MCSP.tableFunction m) hof.symm).trans (MCSP.tableFunction_ofFn_truthTable m f)

private theorem exists_le_pow_seq {s : ℕ → ℕ} (hs : PolynomiallyBounded s) (seq : ℕ → ℕ) :
    ∃ d₀ N₀ : ℕ, ∀ d, N₀ ≤ seq d → d₀ ≤ d → s (seq d) ≤ seq d ^ d := by
  obtain ⟨a, k, hsle⟩ := polynomiallyBounded_iff_le.mp hs
  refine ⟨2 * k + 2, max a 2, fun d hn hd => ?_⟩
  have hna : a ≤ seq d := (le_max_left a 2).trans hn
  have hn2 : 2 ≤ seq d := (le_max_right a 2).trans hn
  calc s (seq d) ≤ a * (seq d + 1) ^ k := hsle (seq d)
    _ ≤ seq d * (2 * seq d) ^ k := by gcongr; omega
    _ = 2 ^ k * seq d ^ (k + 1) := by rw [mul_pow, pow_succ]; ring
    _ ≤ seq d ^ k * seq d ^ (k + 1) := by gcongr
    _ = seq d ^ (2 * k + 1) := by rw [← pow_add]; congr 1; omega
    _ ≤ seq d ^ d := Nat.pow_le_pow_right (by omega) (by omega)

private theorem isUseful_PPoly_of_strictMono_pow_lt {C : ∀ n, Set (BooleanFunction n)}
    {seq : ℕ → ℕ} (hmono : StrictMono seq)
    (hsupp : ∀ n, (C n).Nonempty → ∃ d, n = seq d)
    (hhard : ∀ d, ∀ f ∈ C (seq d), seq d ^ d < complexity interpretation (single f)) :
    IsUseful PPoly C := by
  refine isUseful_PPoly_iff.2 fun s hs => ?_
  obtain ⟨d₀, N₀, hbound⟩ := exists_le_pow_seq hs seq
  refine (eventually_ge_atTop (max (seq d₀) N₀)).mono fun n hn f hf => ?_
  obtain ⟨d, rfl⟩ := hsupp n ⟨f, hf⟩
  have hd_ge : d₀ ≤ d := by
    by_contra! hlt
    exact (hmono hlt).not_ge ((le_max_left _ _).trans hn)
  exact (hbound d ((le_max_right _ _).trans hn) hd_ge).trans_lt (hhard d f hf)

/-- Any property holding for at most one Boolean function at every input length fails `IsLarge`. -/
theorem not_isLarge_of_ncard_le_one {C : ∀ n, Set (BooleanFunction n)}
    (hcard : ∀ n, (C n).ncard ≤ 1) : ¬ IsLarge C := by
  rintro ⟨c, hc⟩
  obtain ⟨n, hlarge, hlt⟩ :=
    (hc.and (show PolynomiallyBounded (fun n => c * n) by fun_prop).eventually_lt_two_pow).exists
  exact (Nat.pow_lt_pow_right one_lt_two hlt).not_ge
    (hlarge.trans ((Nat.mul_le_mul_left _ (hcard n)).trans_eq (Nat.mul_one _)))

/-- A thinned singleton property along any schedule `nSeq : ℕ → ℕ` has at most one function at
every input length, so it is not large. -/
theorem not_isLarge_singletonSchedule (L : Language Bool) (nSeq : ℕ → ℕ) :
    ¬ IsLarge (fun n => {f : BooleanFunction n | (∃ d, n = nSeq d) ∧ f = L.slice n}) :=
  not_isLarge_of_ncard_le_one fun n => by
    by_cases h : ∃ d, n = nSeq d
    · have heq : ({f : BooleanFunction n | (∃ d, n = nSeq d) ∧ f = L.slice n} :
          Set (BooleanFunction n)) = {L.slice n} := Set.ext fun f => by
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, h, true_and]
      rw [heq, Set.ncard_singleton]
    · have heq : ({f : BooleanFunction n | (∃ d, n = nSeq d) ∧ f = L.slice n} :
          Set (BooleanFunction n)) = ∅ := Set.ext fun f => by
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hd => False.elim (h hd)
      rw [heq, Set.ncard_empty]
      exact Nat.zero_le 1

/-- For any language `L ∈ E` and schedule `nSeq : ℕ → ℕ`, the thinned singleton property
`{f | (∃ d, n = nSeq d) ∧ f = L.slice n}` is decided in `P/1` (one advice bit flagging
`N = 2 ^ nSeq d`, scanning all `2 ^ m = N` inputs in time `N · 2 ^ O(m) = poly(N)`). -/
theorem truthTableLanguage_singletonSchedule_mem_PWithAdvice_one
    {L : Language Bool} (hL_E : (L : Set (List Bool)) ∈ Complexity.E encBits)
    (nSeq : ℕ → ℕ) :
    (truthTableLanguage (fun n => {f : BooleanFunction n | (∃ d, n = nSeq d) ∧ f = L.slice n}) :
      Set (List Bool)) ∈ Complexity.PWithAdvice (fun _ => 1) := by
  classical
  let C : ∀ n, Set (BooleanFunction n) := fun n => {f | (∃ d, n = nSeq d) ∧ f = L.slice n}
  obtain ⟨k_L, hk_L⟩ := mem_E_iff.mp hL_E
  obtain ⟨g, hg_iff, hgO⟩ := exists_computableInO_of_mem_DTIME hk_L
  let adv : ℕ → List Bool := fun N => [decide (∃ m, N = 2 ^ m ∧ L.slice m ∈ C m)]
  let decider : List Bool × List Bool → Bool := fun p =>
    let m := Nat.log 2 p.2.length
    decide (p.1 = [true]) && decide (p.2.length = 2 ^ m) &&
      (BitString.enumList m).all fun z => decide (MCSP.tableValue p.2 z = g (z.take m))
  have hdec_pt : ComputableInPolyTime decider (encProd encBits encBits) encBool := by
    let encP := encProd encBits encBits
    have hm : ComputableInPolyTime (fun p : List Bool × List Bool => Nat.log 2 p.2.length)
        encP encUnary := by polytime
    have hTlen (p : List Bool × List Bool) : 2 ^ Nat.log 2 p.2.length ≤ (encP p).length + 1 :=
      ((Nat.pow_le_pow_right two_pos (Nat.log_mono_right (Nat.le_succ _))).trans
        (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))).trans (by enc_len [encP])
    have hlist : ComputableInPolyTime
        (fun p : List Bool × List Bool => BitString.enumList (Nat.log 2 p.2.length))
        encP (encList encBits) :=
      bitsEnumList_of_polyBounded hm ⟨fun len => len + 1, by fun_prop, hTlen⟩
    have hg_take : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool => g (q.2.take (Nat.log 2 q.1.2.length)))
        (encProd encP encBits) encBool :=
      ComputableInOWithOutput.computableInPolyTime_take
        (fun _ _ h => Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left k_L h)) hgO hm
        ⟨fun len => (len + 1) ^ k_L, by fun_prop, fun p => by
          dsimp only; rw [Nat.mul_comm k_L, pow_mul]; exact Nat.pow_le_pow_left (hTlen p) k_L⟩
    polytime [decider]
  refine ⟨adv, fun _ => rfl, {p | decider p = true}, ⟨decider, hdec_pt, fun _ => Iff.rfl⟩,
    fun T => ?_⟩
  change T ∈ truthTableLanguage C ↔ decider (adv T.length, T) = true
  simp only [decider, adv, Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq, and_true,
    List.all_eq_true]
  refine ⟨fun ⟨m, hlen, hfC⟩ => ?_, fun ⟨⟨⟨m, hlen, hmC⟩, _⟩, hall⟩ => ?_⟩
  · have hlog : Nat.log 2 T.length = m := by rw [hlen, Nat.log_pow one_lt_two]
    refine ⟨⟨⟨m, hlen, hfC.2 ▸ hfC⟩, by rw [hlog, hlen]⟩, fun z hz => ?_⟩
    rw [hlog] at hz ⊢
    have hzlen : z.length = m := BitString.mem_enumList.mp hz
    rw [List.take_of_length_le hzlen.le, ← BitString.ofFn_ofList hzlen]
    change MCSP.tableFunction m T _ = _
    rw [tableFunction_eq_truthTable_symm hlen, hfC.2, Bool.eq_iff_iff, Language.slice_eq_true_iff]
    exact hg_iff _
  · have hlog : Nat.log 2 T.length = m := by rw [hlen, Nat.log_pow one_lt_two]
    have hfn_eq : (MCSP.truthTable m).symm (fun i => T[i.val]'(i.isLt.trans_eq hlen.symm)) =
        L.slice m := funext fun y => by
      have hy_eq := hall (List.ofFn y) (by rw [hlog, BitString.mem_enumList, List.length_ofFn])
      rw [hlog, List.take_of_length_le (by simp only [List.length_ofFn, le_rfl])] at hy_eq
      rw [← tableFunction_eq_truthTable_symm hlen]
      change MCSP.tableValue T (List.ofFn y) = L.slice m y
      rw [hy_eq, Bool.eq_iff_iff, Language.slice_eq_true_iff]
      exact (hg_iff _).symm
    exact ⟨m, hlen, hfn_eq.symm ▸ hmC⟩

private theorem polyBounded_log_advice (c : ℕ) :
    PolynomiallyBounded (fun N => c * (Nat.log 2 N + 1)) :=
  PolynomiallyBounded.mono_of_le (g := fun N => c * (N + 1)) (by fun_prop) fun N =>
    Nat.mul_le_mul_left c (Nat.add_le_add_right (Nat.log_le_self 2 N) 1)

/-- Shared uniform succinct tableau decoder builder: given a multi-tape machine `tm` and
polynomial-time prefix/length/time functions `(pref, nTab, TTab)`, constructs the decoder circuit
family `D u` with polynomial-time `clauseBits`, `labelBits`, and `code` certificates together with
the `clauseAt` decoding specification. -/
private theorem exists_succinctTableauDecoder {k : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State)
    {pref : List Bool → List Bool} {nTab TTab : List Bool → ℕ}
    (hpref_pt : ComputableInPolyTime pref encBits encBits)
    (hn_pt : ComputableInPolyTime nTab encBits encNat)
    (hT_pt : ComputableInPolyTime TTab encBits encNat)
    (hpref_le : ∀ u, (pref u).length ≤ nTab u) (hn_lt_T : ∀ u, nTab u < 2 * TTab u) :
    ∃ D : ∀ u, Circuit signature (Tableau.clauseBits k State (TTab u))
        (3 * (Tableau.labelBits k State (TTab u) + 1)),
      ComputableInPolyTime (fun u => Tableau.clauseBits k State (TTab u)) encBits encUnary ∧
      ComputableInPolyTime (fun u => Tableau.labelBits k State (TTab u)) encBits encUnary ∧
      ComputableInPolyTime (fun u => (D u).code) encBits encCode ∧
      ∀ u idx, idx < 2 ^ Tableau.clauseBits k State (TTab u) →
        List.ofFn ((D u).eval interpretation fun i => idx.testBit i) =
          (Tableau.clauseAt tm (pref u) (nTab u) (TTab u) idx).flatMap
            (Tableau.Decoder.litBits (Tableau.labelBits k State (TTab u))) := by
  have hex (u : List Bool) :=
    Tableau.Decoder.exists_decoder tm (pref u) (hn_lt_T u) (hpref_le u)
  refine ⟨fun u => Classical.choose (hex u),
    by polytime [Tableau.clauseBits, Tableau.colBits, Tableau.timeBits],
    by polytime [Tableau.labelBits, Tableau.colBits, Tableau.timeBits],
    ((MIP.computableInPolyTime_decoderCode tm).comp
      (hpref_pt.prod (hn_pt.prod hT_pt))).of_enc_eq fun u =>
        congrArg encCode (Classical.choose_spec (hex u)).1,
    fun u => (Classical.choose_spec (hex u)).2.2⟩

/-! ### 1. Forward direction, Case 1: `EXP ⊄ P/poly` yields a `P/1`-constructive property -/

section ExpBranch

private theorem exists_ge_pow_lt_complexity_slice {L : Language Bool} (hL : L ∉ PPoly)
    (d M : ℕ) : ∃ n, M ≤ n ∧ n ^ d < complexity interpretation (single (L.slice n)) := by
  by_contra! hall
  let B : ℕ := (Finset.range M).sup fun m => 2 ^ m * (2 * m + 3) + 1
  exact hL <| PolynomiallyBounded.mono_of_le (g := fun n => B + n ^ d) (by fun_prop) fun n => by
    by_cases hn : M ≤ n
    · exact (hall n hn).trans (Nat.le_add_left _ _)
    · exact ((complexity_le_two_pow_mul_add_one (L.slice n)).trans
        (Finset.le_sup (f := fun m => 2 ^ m * (2 * m + 3) + 1)
          (Finset.mem_range.2 (Nat.lt_of_not_ge hn)))).trans (Nat.le_add_right _ _)

/-- **`EXP ⊄ P/poly` yields a `P/1`-constructive, non-large property useful against `P/poly`.**
Using `BoundedHalting ∈ E` (complete for `EXP`), pick a strictly increasing sequence of hard
lengths `nSeq d` where `BoundedHalting.slice (nSeq d)` requires more than `(nSeq d) ^ d` De Morgan
gates. The singleton property `{BoundedHalting.slice n}` on `n = nSeq d` (and `∅` elsewhere) is
infinitely often nonempty, useful against `P/poly`, decided in polynomial time with a single bit of
advice, and unconditionally not large (`|C n| ≤ 1`). -/
theorem exists_useful_PWithAdvice_one_of_not_EXP_subset_PPolyOn
    (hEXP : ¬ (Complexity.EXP encBits ⊆ PPolyOn encBits)) :
    ∃ C : ∀ n, Set (BooleanFunction n),
      (∃ᶠ n in atTop, (C n).Nonempty) ∧
      IsUseful PPoly C ∧
      (truthTableLanguage C : Set (List Bool)) ∈ Complexity.PWithAdvice (fun _ => 1) ∧
      ¬ IsLarge C := by
  classical
  let L_bh : Language Bool := BoundedHalting
  have hL_not : L_bh ∉ PPoly := fun h =>
    hEXP fun _ hA => (BoundedHalting.polyTimeHard_EXP _ _ hA).mem_PPolyOn
      (mem_PPolyOn_encBits_iff.2 h)
  have hex (d M : ℕ) := exists_ge_pow_lt_complexity_slice hL_not d M
  let nSeq : ℕ → ℕ := Nat.rec
    (Classical.choose (hex 0 0))
    (fun d prev => Classical.choose (hex (d + 1) (prev + 1)))
  have hnSeq_mono : StrictMono nSeq := strictMono_nat_of_lt_succ fun d =>
    Nat.lt_of_succ_le (Classical.choose_spec (hex (d + 1) (nSeq d + 1))).1
  have hnSeq_hard (d : ℕ) :
      nSeq d ^ d < complexity interpretation (single (L_bh.slice (nSeq d))) := by
    cases d with
    | zero => exact (Classical.choose_spec (hex 0 0)).2
    | succ d => exact (Classical.choose_spec (hex (d + 1) (nSeq d + 1))).2
  let C : ∀ n, Set (BooleanFunction n) := fun n => {f | (∃ d, n = nSeq d) ∧ f = L_bh.slice n}
  exact ⟨C, frequently_atTop.2 fun N => ⟨nSeq N, hnSeq_mono.id_le N, L_bh.slice (nSeq N), ⟨N, rfl⟩,
      rfl⟩,
    isUseful_PPoly_of_strictMono_pow_lt hnSeq_mono (fun _ ⟨_, h, _⟩ => h)
      (fun d _ ⟨_, hf⟩ => hf ▸ hnSeq_hard d),
    truthTableLanguage_singletonSchedule_mem_PWithAdvice_one BoundedHalting.mem_E nSeq,
    not_isLarge_singletonSchedule L_bh nSeq⟩

end ExpBranch

/-! ### 2. Forward direction, Case 2: `EXP ⊆ P/poly ∧ NEXP ⊄ P/poly` yields `P/O(log N)` -/

section NexpBranch

/-- Restrict a Boolean function on `m` bits to `r` bits by padding trailing bits with `false`. -/
private def restrictPad (r : ℕ) {m : ℕ} (f : BooleanFunction m) : BooleanFunction r :=
  fun y => f fun i => if hi : i.val < r then y ⟨i.val, hi⟩ else false

/-- Extend a Boolean function on `r` bits to `m ≥ r` bits by reading its first `r` bits. -/
private def extendPad {r m : ℕ} (h : r ≤ m) (f : BooleanFunction r) : BooleanFunction m :=
  fun z => f fun i => z (Fin.castLE h i)

private theorem restrictPad_extendPad {r m : ℕ} (h : r ≤ m) (f : BooleanFunction r) :
    restrictPad r (extendPad h f) = f :=
  funext fun y => by simp only [restrictPad, extendPad, Fin.val_castLE, Fin.is_lt, ↓reduceDIte,
    Fin.eta]

/-- Restricting a Boolean function by padding trailing bits with `false` adds at most `2` De Morgan
gates. -/
private theorem complexity_restrictPad_le (r : ℕ) {m : ℕ} (f : BooleanFunction m) :
    complexity interpretation (single (restrictPad r f)) ≤
      complexity interpretation (single f) + 2 := by
  let ρ : Fin m → Fin r ⊕ Bool := fun i =>
    if hi : i.val < r then .inl ⟨i.val, hi⟩ else .inr false
  have heq : restrictPad r f = fun y => f (substitute ρ y) :=
    funext fun y => congrArg f <| funext fun i => by
      simp only [substitute, ρ]; split_ifs <;> rfl
  rw [heq]
  exact complexity_substitute_le ρ f

/-- Evaluate a single 3-literal clause decoded by `code` at clause address `idx` against a truth
table `T` on `m ≥ r` bits, padding each `r`-bit variable address with `m - r` trailing `false` bits
so it matches `restrictPad`. -/
private def clauseSatPad (code : CircuitCode) (r m : ℕ) (T idx : List Bool) : Bool :=
  let out := evalCircuitOutputs code idx
  let litSat (j : ℕ) : Bool :=
    let off := j * (r + 1)
    let addr := (out.drop off).take r ++ List.replicate (m - r) false
    let sign := out.getD (off + r) false
    MCSP.tableValue T addr == sign
  litSat 0 || litSat 1 || litSat 2

private theorem clauseSatPad_ofFn_iff {q r m : ℕ} (hrm : r ≤ m)
    (D : Circuit signature q (3 * (r + 1))) (T : List Bool) (idx : BitString q) :
    clauseSatPad D.code r m T (List.ofFn idx) = true ↔
      (SuccinctVerifier.clause D idx).eval (restrictPad r (MCSP.tableFunction m T)) = true := by
  rw [SuccinctVerifier.eval_clause_eq_true_iff]
  unfold clauseSatPad
  dsimp only
  rw [evalCircuitOutputs_code]
  have hlit (j : Fin 3) :
      (MCSP.tableValue T
        (((List.ofFn (D.eval interpretation idx)).drop (j.val * (r + 1))).take r ++
          List.replicate (m - r) false) ==
        (List.ofFn (D.eval interpretation idx)).getD (j.val * (r + 1) + r) false) = true ↔
      restrictPad r (MCSP.tableFunction m T)
        (fun i => D.eval interpretation idx (SuccinctVerifier.addressWire r j i)) =
        D.eval interpretation idx (SuccinctVerifier.signWire r j) := by
    rw [beq_iff_eq]
    have htake_len :
        (((List.ofFn (D.eval interpretation idx)).drop (j.val * (r + 1))).take r).length = r := by
      simp only [List.length_take, List.length_drop, List.length_ofFn]
      have := Nat.mul_le_mul_right (r + 1) j.isLt
      rw [Nat.succ_mul] at this
      omega
    have haddr :
        ((List.ofFn (D.eval interpretation idx)).drop (j.val * (r + 1))).take r ++
          List.replicate (m - r) false =
        List.ofFn fun i : Fin m =>
          if hi : i.val < r then
            D.eval interpretation idx (SuccinctVerifier.addressWire r j ⟨i.val, hi⟩)
          else false :=
      List.ext_getElem (by
        simp only [List.length_append, htake_len, List.length_replicate, List.length_ofFn]; omega)
        fun k h₁ h₂ => by
          simp only [List.length_ofFn] at h₂
          by_cases hk : k < r
          · rw [List.getElem_append_left (by omega)]
            simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, hk, ↓reduceDIte,
              SuccinctVerifier.addressWire]
          · rw [List.getElem_append_right (by omega)]
            simp only [List.getElem_replicate, List.getElem_ofFn, hk, ↓reduceDIte]
    have hsign :
        (List.ofFn (D.eval interpretation idx)).getD (j.val * (r + 1) + r) false =
          D.eval interpretation idx (SuccinctVerifier.signWire r j) := by
      have hlt : j.val * (r + 1) + r < 3 * (r + 1) := (SuccinctVerifier.signWire r j).isLt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some]
      rfl
    rw [haddr, hsign]; rfl
  rw [Bool.or_eq_true, Bool.or_eq_true, hlit ⟨0, by decide⟩, hlit ⟨1, by decide⟩,
    hlit ⟨2, by decide⟩]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · rintro ⟨j, h⟩
    match j with
    | 0 => exact Or.inl (Or.inl h)
    | 1 => exact Or.inl (Or.inr h)
    | 2 => exact Or.inr h

private theorem all_clauseSatPad_iff {q r m : ℕ} (hrm : r ≤ m)
    (D : Circuit signature q (3 * (r + 1))) (T : List Bool) :
    (BitString.enumList q).all (clauseSatPad D.code r m T) = true ↔
      (SuccinctVerifier.toCNF D).eval (restrictPad r (MCSP.tableFunction m T)) = true := by
  rw [SuccinctVerifier.eval_toCNF_eq_true_iff, List.all_eq_true]
  refine ⟨fun h idx => (clauseSatPad_ofFn_iff hrm D T idx).1
      (h _ (BitString.mem_enumList.2 List.length_ofFn)), fun h z hz => ?_⟩
  rw [← BitString.ofFn_ofList (BitString.mem_enumList.1 hz)]
  exact (clauseSatPad_ofFn_iff hrm D T _).2 (h _)

/-- Shared polynomial-time certificate for checking all clauses of a decoded succinct 3-CNF against
a padded truth table `p.2` when clause indices are capped at `Nat.log 2 p.2.length + 2`. -/
private theorem computableInPolyTime_all_clauseSatPad
    {x : List Bool × List Bool → List Bool} {q r m : List Bool → ℕ}
    {D : ∀ u, Circuit signature (q u) (3 * (r u + 1))}
    (hx : ComputableInPolyTime x (encProd encBits encBits) encBits)
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary)
    (hm : ComputableInPolyTime m encBits encUnary)
    (hD : ComputableInPolyTime (fun u => (D u).code) encBits encCode) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (BitString.enumList (min (q (x p)) (Nat.log 2 p.2.length + 2))).all
          (clauseSatPad (D (x p)).code (r (x p)) (m (x p)) p.2))
      (encProd encBits encBits) encBool := by
  let encP := encProd encBits encBits
  have hqcap : ComputableInPolyTime
      (fun p : List Bool × List Bool => min (q (x p)) (Nat.log 2 p.2.length + 2))
      encP encUnary := by polytime
  have hlist : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        BitString.enumList (min (q (x p)) (Nat.log 2 p.2.length + 2)))
      encP (encList encBits) :=
    bitsEnumList_of_polyBounded hqcap
      ⟨fun L => 4 * (L + 1), by fun_prop, fun p => by
        have hTle : p.2.length ≤ (encP p).length := by enc_len [encP]
        calc 2 ^ min (q (x p)) (Nat.log 2 p.2.length + 2)
            ≤ 2 ^ (Nat.log 2 p.2.length + 2) := Nat.pow_le_pow_right two_pos (min_le_right _ _)
          _ = 4 * 2 ^ Nat.log 2 p.2.length := by rw [pow_add]; ring
          _ ≤ 4 * ((encP p).length + 1) := by
              have hlog := (Nat.pow_le_pow_right two_pos (Nat.log_mono_right
                (Nat.le_succ p.2.length))).trans (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))
              omega⟩
  have hstep : ComputableInPolyTime
      (fun q_in : (List Bool × List Bool) × List Bool =>
        clauseSatPad (D (x q_in.1)).code (r (x q_in.1)) (m (x q_in.1)) q_in.1.2 q_in.2)
      (encProd encP encBits) encBool := by
    have _ : ComputableInPolyTime (fun q_in : (List Bool × List Bool) × List Bool =>
        (D (x q_in.1)).code) (encProd encP encBits) encCode := by polytime
    polytime [clauseSatPad]
  exact allWithInput hlist hstep

/-- **Meyer's small-witness failure for succinct 3-CNF `NEXP` verifiers**
([Williams2016, Section 3]): under `EXP ⊆ P/poly`, any language `A ∉ P/poly` with a uniform
polynomial-time succinct 3-CNF decoder `(q, r, D)` has arbitrarily large instances `x ∈ A`
whose padded satisfying witnesses `f : BooleanFunction (max (r x) x.length)` require circuit
complexity exceeding `max (r x) x.length ^ d`. -/
private theorem exists_hard_witness_of_EXP_subset_PPolyOn
    (hEXP : Complexity.EXP encBits ⊆ PPolyOn encBits)
    {A : Set (List Bool)} (hA_not : A ∉ PPolyOn encBits)
    {q r : List Bool → ℕ} (D : ∀ x, Circuit signature (q x) (3 * (r x + 1)))
    (hq_pt : ComputableInPolyTime q encBits encUnary)
    (hr_pt : ComputableInPolyTime r encBits encUnary)
    (hD_pt : ComputableInPolyTime (fun x => (D x).code) encBits encCode)
    (hA_sat : ∀ x, x ∈ A ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable)
    (d M : ℕ) :
    ∃ x ∈ A, M ≤ max (r x) x.length ∧ ∀ f : BooleanFunction (max (r x) x.length),
      (SuccinctVerifier.toCNF (D x)).eval (restrictPad (r x) f) = true →
        max (r x) x.length ^ d < complexity interpretation (single f) := by
  by_contra! hall
  have hr'_pt : ComputableInPolyTime (fun x => max (r x) x.length) encBits encUnary :=
    unary_max' hr_pt length_bits
  obtain ⟨c_r, d_r, hcr⟩ := hr'_pt.polyBounded.exists_le
  let B_M : ℕ := 2 ^ M * (2 * M + 3) + 1
  let s_poly : Polynomial ℕ :=
    (Polynomial.C c_r * (Polynomial.X + 1) ^ d_r) ^ d + Polynomial.C (B_M + 2)
  have hA_eq : A = AlgorithmsToLowerBounds.smallWitnessLanguage D
      (fun x => s_poly.eval x.length) := Set.ext fun x =>
    ⟨fun hxA => by
      have ⟨f₀, hf₀, hcomp⟩ : ∃ f₀ : BooleanFunction (r x),
          (SuccinctVerifier.toCNF (D x)).eval f₀ = true ∧
          complexity interpretation (single f₀) ≤ s_poly.eval x.length := by
        by_cases hM : M ≤ max (r x) x.length
        · obtain ⟨f, hf_sat, hf_le⟩ := hall x hxA hM
          have hsub := complexity_restrictPad_le (r x) f
          have hpow := Nat.pow_le_pow_left (by simpa only [encBits_apply] using hcr x) d
          refine ⟨restrictPad (r x) f, hf_sat, ?_⟩
          simp only [s_poly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
          omega
        · obtain ⟨f₀, hf₀⟩ := (hA_sat x).1 hxA
          have hrx_lt : r x < M := lt_of_le_of_lt (le_max_left _ _) (Nat.lt_of_not_ge hM)
          have hcomp := (complexity_le_two_pow_mul_add_one f₀).trans
            (show _ ≤ B_M by dsimp only [B_M]; gcongr)
          refine ⟨f₀, hf₀, ?_⟩
          simp only [s_poly, Polynomial.eval_add, Polynomial.eval_C]
          omega
      obtain ⟨W, hWc, hWs⟩ := complexity_le_iff.1 hcomp
      exact ⟨W, hWs, (funext (Circuit.computes_single_iff.1 hWc)).symm ▸ hf₀⟩,
    fun ⟨_, _, hW⟩ => (hA_sat x).2 ⟨_, hW⟩⟩
  have hA_sig2 : A ∈ SigmaP 2 encBits := hA_eq ▸
    smallWitnessLanguage_mem_SigmaP_two hq_pt hr_pt (by polytime) hD_pt
  rw [← EXP_eq_SigmaP_two_of_EXP_subset_PPoly fun L hL =>
    mem_PPolyOn_encBits_iff.1 (hEXP hL)] at hA_sig2
  exact hA_not (hEXP hA_sig2)

/-- **`NEXP ⊄ P/poly` yields a `P/O(log N)`-constructive property useful against `P/poly`**
(forward direction of [Williams2016, Theorem 1.1] for `P/poly`, establishing the stronger
`NaturalProof.IsUseful` `a.e.`-exclusion convention of Footnote 10).
If `EXP ⊄ P/poly`, `exists_useful_PWithAdvice_one_of_not_EXP_subset_PPolyOn` already gives a
`P/1`-constructive property. Otherwise `EXP ⊆ P/poly`, so Karp–Lipton–Meyer gives
`Σ₂^P = EXP ⊆ P/poly`; any `A ∈ NEXP \ P/poly` therefore lacks polynomial-size witness circuits
for its uniform succinct 3-CNF tableau decoder `(q, r, D)`, and hardwiring a strictly increasing
sequence of hard instances `xSeq d ∈ A` into `3 (⌊log₂ N⌋ + 1)` bits of advice produces a
`P/O(log N)`-constructive property useful against `P/poly`. -/
theorem exists_useful_PWithAdvice_log_of_not_NEXP_subset_PPolyOn
    (hNEXP : ¬ (Complexity.NEXP encBits ⊆ PPolyOn encBits)) :
    ∃ C : ∀ n, Set (BooleanFunction n),
      (∃ᶠ n in atTop, (C n).Nonempty) ∧
      IsUseful PPoly C ∧
      ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
        Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1)) := by
  classical
  by_cases hEXP : Complexity.EXP encBits ⊆ PPolyOn encBits
  · obtain ⟨A, hA_nexp, hA_not⟩ := Set.not_subset.1 hNEXP
    obtain ⟨k, State, hF, hDec, tm, n_tab, T_tab, hn_pt, hT_pt, -, hmem⟩ :=
      MIP.exists_succinctCNF_of_mem_NEXP hA_nexp
    obtain ⟨D, hq_pt, hr_pt, hD_pt, hD_spec⟩ :=
      @exists_succinctTableauDecoder k State hF hDec tm delimit n_tab T_tab
        (by polytime) hn_pt hT_pt (fun x => (hmem x).1) (fun x => (hmem x).2.1)
    let q : List Bool → ℕ := fun x => @Tableau.clauseBits k State hF (T_tab x)
    let r : List Bool → ℕ := fun x => @Tableau.labelBits k State hF (T_tab x)
    let r' : List Bool → ℕ := fun x => max (r x) x.length
    have hr'_pt : ComputableInPolyTime r' encBits encUnary := unary_max' hr_pt length_bits
    have hqr' (x : List Bool) : q x ≤ r' x + 2 := by
      have hle : r x ≤ r' x := le_max_left _ _
      simp only [q, r, Tableau.clauseBits, Tableau.labelBits] at hle ⊢
      omega
    have hA_sat (x : List Bool) : x ∈ A ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable :=
      ((hmem x).2.2).trans
        ((@MIP.satisfiable_toCNF_iff_succinctCNF k State hF hDec tm (delimit x) (n_tab x)
          (T_tab x) (hmem x).2.1 (hmem x).1 (D x) (hD_spec x)).symm)
    have hhard_exists :=
      exists_hard_witness_of_EXP_subset_PPolyOn hEXP hA_not D hq_pt hr_pt hD_pt hA_sat
    let xSeq : ℕ → List Bool := Nat.rec (Classical.choose (hhard_exists 0 0))
      fun d prev => Classical.choose (hhard_exists (d + 1) (r' prev + 1))
    have hxSeq_spec (d : ℕ) : xSeq d ∈ A ∧ ∀ f : BooleanFunction (r' (xSeq d)),
        (SuccinctVerifier.toCNF (D (xSeq d))).eval (restrictPad (r (xSeq d)) f) = true →
          r' (xSeq d) ^ d < complexity interpretation (single f) := by
      cases d <;> exact (Classical.choose_spec (hhard_exists _ _)).elim fun h1 h2 => ⟨h1, h2.2⟩
    have hxSeq_mono : StrictMono (fun d => r' (xSeq d)) := strictMono_nat_of_lt_succ fun d =>
      Nat.lt_of_succ_le (Classical.choose_spec (hhard_exists (d + 1) (r' (xSeq d) + 1))).2.1
    let C : ∀ m, Set (BooleanFunction m) := fun m =>
      {f | ∃ d, ∃ h : m = r' (xSeq d),
        (SuccinctVerifier.toCNF (D (xSeq d))).eval (restrictPad (r (xSeq d)) (h ▸ f)) = true}
    have hC_at (d : ℕ) (f : BooleanFunction (r' (xSeq d))) :
        f ∈ C (r' (xSeq d)) ↔
          (SuccinctVerifier.toCNF (D (xSeq d))).eval (restrictPad (r (xSeq d)) f) = true :=
      ⟨fun ⟨_, hd', hf⟩ => by
        obtain rfl := hxSeq_mono.injective hd'
        exact hf, fun hf => ⟨d, rfl, hf⟩⟩
    let advLen : ℕ → ℕ := fun N => 3 * (Nat.log 2 N + 1)
    let adv : ℕ → List Bool := Function.extend (fun d => 2 ^ r' (xSeq d))
      (fun d => true :: (delimit (xSeq d) ++
        List.replicate (advLen (2 ^ r' (xSeq d)) - (true :: delimit (xSeq d)).length) false))
      (fun N => List.replicate (advLen N) false)
    have hadv_at (d : ℕ) : adv (2 ^ r' (xSeq d)) = true :: (delimit (xSeq d) ++
        List.replicate (advLen (2 ^ r' (xSeq d)) - (true :: delimit (xSeq d)).length) false) :=
      ((Nat.pow_right_injective le_rfl).comp hxSeq_mono.injective).extend_apply _ _ d
    let decider : List Bool × List Bool → Bool := fun p =>
      let x := undelimit p.1.tail
      p.1.getD 0 false && decide (p.2.length = 2 ^ r' x) &&
        (BitString.enumList (min (q x) (Nat.log 2 p.2.length + 2))).all
          (clauseSatPad (D x).code (r x) (r' x) p.2)
    have hx_pt : ComputableInPolyTime (fun p : List Bool × List Bool => undelimit p.1.tail)
        (encProd encBits encBits) encBits := by polytime
    have hdec_pt : ComputableInPolyTime decider (encProd encBits encBits) encBool :=
      bool_and' (bool_and' (by polytime)
        (decide_eq' (unary_to_binary.comp (length_bits.comp (snd encBits encBits)))
          (binary_two_pow.comp (hr'_pt.comp hx_pt))))
        (computableInPolyTime_all_clauseSatPad hx_pt hq_pt hr_pt hr'_pt hD_pt)
    refine ⟨C, frequently_atTop.2 fun M => ?_,
      isUseful_PPoly_of_strictMono_pow_lt hxSeq_mono (fun _ ⟨_, d, h, _⟩ => ⟨d, h⟩)
        (fun d f hf => (hxSeq_spec d).2 f ((hC_at d f).1 hf)),
      3, adv, fun N => ?_, {p | decider p = true}, ⟨decider, hdec_pt, fun _ => Iff.rfl⟩,
      fun T => ?_⟩
    · obtain ⟨f₀, hf₀⟩ := (hA_sat (xSeq M)).1 (hxSeq_spec M).1
      exact ⟨r' (xSeq M), hxSeq_mono.id_le M, extendPad (le_max_left _ _) f₀,
        (hC_at M _).2 (by rwa [restrictPad_extendPad])⟩
    · by_cases hex : ∃ d, 2 ^ r' (xSeq d) = N
      · obtain ⟨d, rfl⟩ := hex
        have hxle : (xSeq d).length ≤ r' (xSeq d) := le_max_right _ _
        simp only [hadv_at d, List.length_cons, List.length_append, length_delimit,
          List.length_replicate, advLen, Nat.log_pow one_lt_two]
        omega
      · dsimp only [adv]
        rw [Function.extend_apply' _ _ _ hex, List.length_replicate]
    · by_cases hex : ∃ d, 2 ^ r' (xSeq d) = T.length
      · obtain ⟨d, hd⟩ := hex
        have hunf : undelimit (adv (2 ^ r' (xSeq d))).tail = xSeq d := by
          rw [hadv_at d, List.tail_cons, undelimit_delimit_append]
        simp only [Set.mem_ofPred_eq, encBits_apply, decider]
        rw [← hd, hunf, hadv_at d, List.getD_cons_zero, decide_eq_true rfl, Bool.true_and,
          Bool.true_and, Nat.log_pow one_lt_two, min_eq_left (hqr' (xSeq d)),
          all_clauseSatPad_iff (le_max_left _ _) (D (xSeq d)) T,
          tableFunction_eq_truthTable_symm hd.symm, ← hC_at d]
        exact ⟨fun ⟨m, hm, hf⟩ => Nat.pow_right_injective le_rfl (hm.symm.trans hd.symm) ▸ hf,
          fun hf => ⟨r' (xSeq d), hd.symm, hf⟩⟩
      · have hhead : (adv T.length).getD 0 false = false := by
          dsimp only [adv]
          rw [Function.extend_apply' _ _ _ hex, List.getD_eq_getElem?_getD,
            List.getElem?_replicate]
          split_ifs <;> rfl
        simp only [Set.mem_ofPred_eq, encBits_apply, decider, hhead, Bool.false_and,
          Bool.false_eq_true, iff_false]
        rintro ⟨m, hm, d, rfl, -⟩
        exact hex ⟨d, hm.symm⟩
  · obtain ⟨C, hne, huseful, hcons, -⟩ :=
      exists_useful_PWithAdvice_one_of_not_EXP_subset_PPolyOn hEXP
    exact ⟨C, hne, huseful, 1, PWithAdvice.mono (by polytime) (fun _ => by omega) hcons⟩

end NexpBranch

/-! ### 3. Converse direction: useful `P/O(log N)`-constructive property implies `NEXP ⊄ P/poly` -/

section Converse

/-- Extract an accepting input `y` directly from a satisfying assignment `σ` of a decoded
succinct tableau 3-CNF `SuccinctVerifier.toCNF c`, recovering each input bit `y[i]` as
`σ (fun j => (1 + 4 * i).testBit j)`. -/
private theorem extract_input_of_eval_toCNF {k : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) {x : List Bool} {n T : ℕ}
    (hn : n < 2 * T) (hx : x.length ≤ n)
    (c : Circuit signature (Tableau.clauseBits k State T) (3 * (Tableau.labelBits k State T + 1)))
    (hc : ∀ idx < 2 ^ Tableau.clauseBits k State T,
      List.ofFn (c.eval interpretation fun i => idx.testBit i) =
        (Tableau.clauseAt tm x n T idx).flatMap
          (Tableau.Decoder.litBits (Tableau.labelBits k State T)))
    {σ : BitString (Tableau.labelBits k State T) → Bool}
    (hσ : (SuccinctVerifier.toCNF c).eval σ = true) :
    let y : List Bool := List.ofFn fun i : Fin n => σ fun j => (1 + 4 * i.val).testBit j.val
    y.length = n ∧ x <+: y ∧
      OutView.ofList (tm.runFrom (tm.initCfg y) T).output = .one true := by
  let τ : ℕ → Bool := fun w => σ fun i => (Tableau.wireLabel k State n T w).testBit i.val
  have hτ := Tableau.eval_tseitinSatCNF_comp_wireLabel tm hn hx
    (MIP.eval_succinctCNF_of_eval_toCNF tm hn hx c hc hσ)
  obtain ⟨hτo, hτx, hτφ⟩ := (eval_tseitinSatCNF_eq_true_iff _ _ _ _ _).1 hτ
  have hy_eq : (List.ofFn fun i : Fin n => σ fun j => (1 + 4 * i.val).testBit j.val) =
      List.ofFn fun i : Fin n => τ i.val :=
    congrArg List.ofFn <| funext fun i => by
      simp only [τ, Tableau.wireLabel_of_lt i.isLt, Tableau.inputLabel]
  rw [hy_eq]
  refine ⟨List.length_ofFn, List.prefix_iff_eq_take.2
    (List.ext_getElem (by simp only [List.length_take, List.length_ofFn]; omega) fun i h₁ _ => by
      simp only [List.getElem_take, List.getElem_ofFn]; exact (hτx i h₁).symm), ?_⟩
  have hout_lt : Tableau.outWire k State n T < n + (Tableau.gates tm n T).length := by
    simpa only [Tableau.gates, List.length_map, List.length_range] using
      Tableau.outWire_lt (k := k) (State := State) n T
  have heval_out : evalOutput (List.ofFn fun i : Fin n => τ i.val) (Tableau.gates tm n T)
      (Tableau.outWire k State n T) = true := by
    rw [evalOutput, ← (eval_tseitinCNF_eq_true_iff_evalCode (Tableau.isCodeFrom_gates tm n T)
      τ).1 hτφ _ hout_lt]
    exact hτo
  have hgate_out := Tableau.evalOutput_gates tm (x := List.ofFn fun i : Fin n => τ i.val)
    (T := T) (by simp only [List.length_ofFn]; exact hn)
  simp only [List.length_ofFn] at hgate_out
  exact (decide_eq_true_iff.1 (hgate_out ▸ heval_out))

private theorem testBit_inputLabel_two_pow_add {m k : ℕ} (hk : k < 2 ^ m) (j : ℕ) :
    (1 + 4 * (2 ^ m + k)).testBit j =
      if j = 0 then true else if j = 1 then false else if j < m + 2 then k.testBit (j - 2)
      else if j = m + 2 then true else false := by
  rcases j with _ | _ | j'
  · simp [Nat.testBit_zero]
    omega
  · simp [Nat.testBit_succ, Nat.testBit_zero]
    omega
  · have hstep : (1 + 4 * (2 ^ m + k)).testBit (j' + 2) = (2 ^ m + k).testBit j' := by
      rw [Nat.testBit_succ, Nat.testBit_succ,
        show (1 + 4 * (2 ^ m + k)) / 2 / 2 = 2 ^ m + k by omega]
    rw [hstep]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_eq_right, Nat.reduceEqDiff,
      Nat.add_lt_add_iff_right]
    split_ifs with hlt heq
    · rw [Nat.testBit_two_pow_add_gt hlt]
      rfl
    · subst heq
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hk, Bool.not_false]
    · exact Nat.testBit_lt_two_pow <| (Nat.add_lt_add_left hk _).trans_le <|
        (show 2 ^ m + 2 ^ m = 2 ^ (m + 1) by omega) ▸ Nat.pow_le_pow_right two_pos (by omega)

/-- **Any non-trivial `P/O(log N)`-constructive property useful against `P/poly` implies
`NEXP ⊄ P/poly`** (converse direction of [Williams2016, Theorem 1.1] for `P/poly`, taking the
stronger `a.e.`-exclusion hypothesis `NaturalProof.IsUseful PPoly C` of Footnote 10).
Compiles the truth-table verifier `V_C` into a uniform succinct tableau 3-CNF family on inputs of
length `2 ^ (m + 1)` placing `frame (advice (2 ^ m))` in the first half and the truth table `T` in
the second half. Under `NEXP ⊆ P/poly`, the Impagliazzo–Kabanets–Wigderson Easy-Witness Lemma
(`EasyWitness.easyWitness_of_NEXP_subset_PPoly`) gives a polynomial-size circuit for some satisfying
tableau assignment `σ`, and coordinate substitution along `inputLabel (2 ^ m + k)` recovers a
polynomial-size circuit for an accepted function `f_T ∈ C m`, contradicting `IsUseful PPoly C`. -/
theorem not_NEXP_subset_PPolyOn_of_useful_PWithAdvice_log
    {C : ∀ n, Set (BooleanFunction n)}
    (hne : ∃ᶠ n in atTop, (C n).Nonempty)
    (huseful : IsUseful PPoly C)
    {c : ℕ}
    (hcons : (truthTableLanguage C : Set (List Bool)) ∈
      Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1))) :
    ¬ (Complexity.NEXP encBits ⊆ PPolyOn encBits) := by
  classical
  intro hNEXP
  obtain ⟨adv, hadv_len, A_C, ⟨V_C, hVC, hVCA⟩, hmem_C⟩ := hcons
  let checkWord : List Bool → Bool := fun y => V_C (undelimit y, y.drop (y.length / 2))
  obtain ⟨d_tm, _, hcheck_deg⟩ :=
    (by polytime [checkWord] : ComputableInPolyTime checkWord encBits encBool).exists_degree
  obtain ⟨C_tm, ⟨k_tm, State, hfin, tm, htm⟩, -⟩ := hcheck_deg.inO
  have : Fintype State := Fintype.ofFinite State
  let mOf : List Bool → ℕ := fun u => (undelimit u).length
  let prefOf : List Bool → List Bool := fun u => delimit (dropDelimited u)
  let nTab : List Bool → ℕ := fun u => max (2 ^ (mOf u + 1)) (prefOf u).length
  let TTab : List Bool → ℕ := fun u => max (C_tm * ((nTab u + 1) ^ d_tm + 1)) (nTab u + 1)
  have hm_pt : ComputableInPolyTime mOf encBits encUnary := by polytime [mOf]
  have hpref_pt : ComputableInPolyTime prefOf encBits encBits := by polytime [prefOf]
  have hn_pt : ComputableInPolyTime nTab encBits encNat :=
    binary_max' (by polytime) (by polytime)
  have hn_lt_T (u : List Bool) : nTab u < 2 * TTab u :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      ((le_max_right _ _).trans (Nat.le_mul_of_pos_left _ two_pos))
  obtain ⟨D, hq_pt, hr_pt, hD_pt, hD_spec⟩ :=
    exists_succinctTableauDecoder tm hpref_pt hn_pt
      (binary_max' (by polytime) (by polytime)) (fun _ => le_max_right _ _) hn_lt_T
  obtain ⟨cW, hs⟩ := EasyWitness.succinctDecoderWitness_of_NEXP_subset_PPoly
    (fun L hL => mem_PPolyOn_encBits_iff.1 (hNEXP hL)) D hq_pt hr_pt hD_pt
  let s_m : ℕ → ℕ := fun m => cW * (2 * m + 1 + c * (m + 1) + 1) ^ cW + 2
  obtain ⟨m, ⟨f₀, hf₀⟩, hsmall, hhard⟩ := (hne.and_eventually
    ((by fun_prop : PolynomiallyBounded fun m => 2 * (c * (m + 1)) + 1).eventually_lt_two_pow.and
      (isUseful_PPoly_iff.1 huseful s_m (by dsimp only [s_m]; fun_prop)))).exists
  let u : List Bool := delimit (List.replicate m true) ++ adv (2 ^ m)
  have hα_u : dropDelimited u = adv (2 ^ m) := dropDelimited_delimit_append _ _
  have hα_len : (adv (2 ^ m)).length = c * (m + 1) := by
    simpa only [Nat.log_pow one_lt_two] using hadv_len (2 ^ m)
  have hu_len : u.length = 2 * m + 1 + c * (m + 1) := by
    simp only [u, List.length_append, length_delimit, List.length_replicate, hα_len]
  have hpref_u_le : (prefOf u).length ≤ 2 ^ m := by
    simp only [prefOf, hα_u]
    enc_len
  have hn_u : nTab u = 2 * 2 ^ m := by
    have hm_u : mOf u = m := by simp only [mOf, u, undelimit_delimit_append, List.length_replicate]
    simp only [nTab, hm_u, pow_succ', max_eq_left_iff]
    omega
  have hrun_of_len {w : List Bool} (hw : w.length = nTab u) :
      (tm.runFrom (tm.initCfg w) (TTab u)).output = [checkWord w] :=
    ((htm w).runFrom_of_le (J := TTab u) (by
      simpa only [encBits_apply, hw] using le_max_left (C_tm * ((nTab u + 1) ^ d_tm + 1)) _)).2
  have hu_sat : (SuccinctVerifier.toCNF (D u)).Satisfiable := by
    rw [MIP.satisfiable_toCNF_iff_succinctCNF tm (hn_lt_T u) (le_max_right _ _) (D u) (hD_spec u),
      Tableau.satisfiable_succinctCNF_iff tm (hn_lt_T u) (le_max_right _ _)]
    let T₀ : List Bool := List.ofFn (MCSP.truthTable m f₀)
    let left₀ : List Bool := prefOf u ++ List.replicate (2 ^ m - (prefOf u).length) false
    have hleft_len : left₀.length = 2 ^ m := by
      simp only [left₀, List.length_append, List.length_replicate]
      omega
    have hy₀_len : (left₀ ++ T₀).length = nTab u := by
      simp only [List.length_append, hleft_len, T₀, List.length_ofFn, hn_u]
      omega
    refine ⟨left₀ ++ T₀, hy₀_len, by simp only [left₀, List.append_assoc, List.prefix_append], ?_⟩
    rw [hrun_of_len hy₀_len, OutView.ofList]
    refine congrArg OutView.one ?_
    dsimp only [checkWord]
    rw [show (left₀ ++ T₀).length / 2 = left₀.length by omega, List.drop_left]
    simp only [left₀, List.append_assoc, prefOf, hα_u, undelimit_delimit_append]
    rw [← hVCA, show 2 ^ m = (encBits T₀).length from List.length_ofFn.symm, ← hmem_C]
    exact ofFn_mem_truthTableLanguage.2 (by simpa only [Equiv.symm_apply_apply] using hf₀)
  obtain ⟨σ, hσ_sat, hσ_comp⟩ := hs u hu_sat
  obtain ⟨hy_len, hpref_y, hout_y⟩ :=
    extract_input_of_eval_toCNF tm (hn_lt_T u) (le_max_right _ _) (D u) (hD_spec u) hσ_sat
  set y : List Bool :=
    List.ofFn fun i : Fin (nTab u) => σ fun j => (1 + 4 * i.val).testBit j.val
  have hcheck_y : checkWord y = true :=
    OutView.one.inj (show OutView.ofList [checkWord y] = .one true from hrun_of_len hy_len ▸ hout_y)
  let T : List Bool := y.drop (2 ^ m)
  have hT_len : T.length = 2 ^ m := by
    simp only [T, List.length_drop]
    omega
  have hT_mem : T ∈ truthTableLanguage C := (hmem_C T).2 <| (hVCA _).2 <| by
    obtain ⟨rest, hrest⟩ := hpref_y
    have hunf : undelimit y = adv (2 ^ m) := by
      simpa only [← hrest, prefOf, hα_u] using undelimit_delimit_append (adv (2 ^ m)) rest
    rw [encBits_apply, hT_len, ← hunf]
    simpa only [checkWord, show y.length / 2 = 2 ^ m by omega, T] using hcheck_y
  obtain ⟨m', hm', hf'⟩ := hT_mem
  obtain rfl := Nat.pow_right_injective le_rfl (hT_len.symm.trans hm')
  let ρ : Fin (Tableau.labelBits k_tm State (TTab u)) → Fin m ⊕ Bool := fun j =>
    if hj0 : j.val = 0 then .inr true else if hj1 : j.val = 1 then .inr false
    else if hj : j.val < m + 2 then .inl ⟨j.val - 2, by omega⟩
    else if j.val = m + 2 then .inr true else .inr false
  have hf_eq : (MCSP.truthTable m).symm (fun i => T[i.val]'(i.isLt.trans_eq hm'.symm)) =
      fun z => σ (substitute ρ z) := funext fun z => by
    simp only [truthTable_symm_apply, T, List.getElem_drop, y, List.getElem_ofFn]
    refine congrArg σ <| funext fun j => ?_
    rw [testBit_inputLabel_two_pow_add (BitString.equivFin m z).isLt j.val]
    dsimp only [substitute, ρ]
    split_ifs <;> first | rfl | exact BitString.testBit_equivFin z ⟨j.val - 2, by omega⟩
  exact (hhard _ hf').not_ge <| hf_eq ▸ (complexity_substitute_le ρ σ).trans <| by
    simpa only [s_m, ← hu_len] using Nat.add_le_add_right hσ_comp 2

end Converse

/-! ### 4. Headline equivalence and necessity of avoiding largeness -/

/-- **Williams's characterization of `NEXP ⊄ P/poly` via constructive useful properties**
[Williams2016, Theorem 1.1] (`arXiv:1212.1891v3`, pp. 2, 11, 16; instantiated at De Morgan
`P/poly`): `NEXP` escapes `P/poly` if and only if there exists an infinitely-often nonempty
property `C : ∀ n, Set (BooleanFunction n)` that is useful against `P/poly`
(`NaturalProof.IsUseful PPoly C`, the `a.e.`-exclusion convention of Footnote 10, equivalent to
`i.o.`-usefulness inside this existential characterization) and `P/O(log N)`-constructive (decided
in polynomial time in the truth-table length `N = 2 ^ n` with `c (⌊log₂ N⌋ + 1)` bits of advice). -/
theorem not_NEXP_subset_PPolyOn_iff_exists_useful_PWithAdvice_log :
    ¬ (Complexity.NEXP encBits ⊆ PPolyOn encBits) ↔
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in atTop, (C n).Nonempty) ∧
        IsUseful PPoly C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1)) :=
  ⟨exists_useful_PWithAdvice_log_of_not_NEXP_subset_PPolyOn,
    fun ⟨_, hne, huseful, _, hcons⟩ =>
      not_NEXP_subset_PPolyOn_of_useful_PWithAdvice_log hne huseful hcons⟩

/-- **Necessity of avoiding largeness** (keyed-family form, combining [Williams2016] with
[RazborovRudich1997]): if an exponentially secure keyed family of polynomial-size Boolean functions
exists, then no `P/O(log N)`-constructive property useful against `P/poly` is large (or
`P/poly`-natural). -/
theorem not_isLarge_of_useful_PWithAdvice_log
    {Key : ℕ → Type*} [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    {F : ∀ n, Key n → BooleanFunction n} {s : ℕ → ℕ}
    (hs : PolynomiallyBounded s)
    (hF : ∀ n key, complexity interpretation (single (F n key)) ≤ s n)
    (hsecure : Crypto.PRG.IsExponentiallySecure F)
    {C : ∀ n, Set (BooleanFunction n)} (huseful : IsUseful PPoly C) {c : ℕ}
    (hcons : (truthTableLanguage C : Set (List Bool)) ∈
      Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1))) :
    ¬ IsLarge C ∧ ¬ IsNatural PPoly C := by
  have hppoly : truthTableLanguage C ∈ PPoly :=
    PWithAdvice_subset_PPoly (polyBounded_log_advice c) hcons
  exact ⟨fun hlarge => not_isUseful_PPoly_of_isNatural hs hF hsecure
      ⟨C, fun _ => le_rfl, hlarge, hppoly⟩ huseful,
    fun hnat => not_isUseful_PPoly_of_isNatural hs hF hsecure hnat huseful⟩

/-- **Necessity of avoiding largeness** (PRG form, combining [Williams2016] with
[RazborovRudich1997] and [GGM1986]): if a subexponentially secure family of length-doubling
generators of polynomial circuit size exists (`Crypto.PRG.IsSubexponentiallySecure G d`;
non-vacuous only for `2 ≤ d`, since `d ≤ 1` is unsatisfiable by
`Crypto.PRG.not_isSubexponentiallySecure_of_le_one`), then no `P/O(log N)`-constructive property
useful against `P/poly` is large (or `P/poly`-natural). -/
theorem not_isLarge_of_useful_PWithAdvice_log_of_generator
    {G : ∀ k, Crypto.PRG.Generator (BitString k) (BitString (2 * k))} {d : ℕ}
    (hsize : PolynomiallyBounded fun k => complexity interpretation ⇑(G k))
    (hG : Crypto.PRG.IsSubexponentiallySecure G d)
    {C : ∀ n, Set (BooleanFunction n)} (huseful : IsUseful PPoly C) {c : ℕ}
    (hcons : (truthTableLanguage C : Set (List Bool)) ∈
      Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1))) :
    ¬ IsLarge C ∧ ¬ IsNatural PPoly C := by
  have hppoly : truthTableLanguage C ∈ PPoly :=
    PWithAdvice_subset_PPoly (polyBounded_log_advice c) hcons
  exact ⟨fun hlarge => not_isUseful_PPoly_of_isNatural_of_generator hsize hG
      ⟨C, fun _ => le_rfl, hlarge, hppoly⟩ huseful,
    fun hnat => not_isUseful_PPoly_of_isNatural_of_generator hsize hG hnat huseful⟩

/-- **Constructivity and usefulness hold while largeness must fail**: under `NEXP ⊄ P/poly` and a
subexponentially secure polynomial-size length-doubling PRG
(`Crypto.PRG.IsSubexponentiallySecure G d`; non-vacuous only for `2 ≤ d` by
`Crypto.PRG.not_isSubexponentiallySecure_of_le_one`), there exists an infinitely-often nonempty
property `C` that is useful against `P/poly` and `P/O(log N)`-constructive (hence
`P/poly`-constructive), yet fails `IsLarge` and `IsNatural PPoly` [Williams2016],
[RazborovRudich1997]. -/
theorem exists_useful_constructive_not_isLarge_of_not_NEXP_subset_PPolyOn
    {G : ∀ k, Crypto.PRG.Generator (BitString k) (BitString (2 * k))} {d : ℕ}
    (hsize : PolynomiallyBounded fun k => complexity interpretation ⇑(G k))
    (hG : Crypto.PRG.IsSubexponentiallySecure G d)
    (hNEXP : ¬ (Complexity.NEXP encBits ⊆ PPolyOn encBits)) :
    ∃ C : ∀ n, Set (BooleanFunction n),
      (∃ᶠ n in atTop, (C n).Nonempty) ∧
      IsUseful PPoly C ∧
      (∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
        Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1))) ∧
      truthTableLanguage C ∈ PPoly ∧
      ¬ IsLarge C ∧
      ¬ IsNatural PPoly C := by
  obtain ⟨C, hne, huseful, c, hcons⟩ :=
    exists_useful_PWithAdvice_log_of_not_NEXP_subset_PPolyOn hNEXP
  obtain ⟨hnotLarge, hnotNat⟩ :=
    not_isLarge_of_useful_PWithAdvice_log_of_generator hsize hG huseful hcons
  exact ⟨C, hne, huseful, ⟨c, hcons⟩, PWithAdvice_subset_PPoly (polyBounded_log_advice c) hcons,
    hnotLarge, hnotNat⟩

end Cslib.Circuits.Boolean
