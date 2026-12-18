/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.ZPPNP
public import CslibFrontier.Computability.Complexity.Classes.Promise.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Promise.Randomized

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.NP.SelfReduction
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Complexity.Classes.RP.Closure
import CslibFrontier.Computability.Complexity.Classes.RP.Reduction
import CslibFrontier.Computability.Complexity.Classes.RepeatedTrials
import CslibFrontier.Computability.Complexity.Classes.ValiantVazirani.Collapse
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Problems.SAT.Units
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-error self-reduction from one-sided randomized reductions to promise problems

A randomized polynomial-time many-one reduction with one-sided (`coRP`) error from `SAT` to a
promise problem `Q` (`Cslib.Complexity.PromiseProblem.RPReducible`, as in metacomplexity hardness
results [Ilango][Ilango2020], [Ilango, Loff, and Oliveira][IlangoLoffOliveira2020],
[Hirahara][Hirahara2022]) maps every satisfiable
formula deterministically into `Q.yes` and every unsatisfiable formula into `Q.no` with bounded (or
inverse-polynomial) probability. Generalizing the randomized downward self-reducibility of `SAT`
[Ko][Ko1982], [Arora and Barak][AroraBarak09] uniformly across promise oracles, such a
one-sided many-one reduction upgrades to a **zero-error (`ZPP`) probabilistic Turing reduction**
from `SAT` — and hence from every language in `NP` and every language in `coNP` — to `Q`: a single
polynomial-time three-valued oracle algorithm works against every oracle language solving `Q`,
regardless of its answers outside `Q.yes ∪ Q.no`.

This module introduces `coRPWithPromiseOracle` and `ZPPWithPromiseOracle` alongside
`Cslib.Complexity.RPWithPromiseOracle`, establishing `ZPP^Q = RP^Q ∩ coRP^Q` (combining `RP^Q`
and `coRP^Q` deciders on disjoint halves of the coin tape), closure under
complement and polynomial-time many-one reductions, oracle elimination for `Q ∈ PromiseP` and
`O ∈ ZPP`, and exponential one-sided error reduction for `RP^Q`. Combining inverse-polynomial error
amplification of `RPReducibleWithError` into `coRP^Q` with adaptive downward self-reduction of
`SAT` (`SAT ∈ coRP^Q ⇒ SAT ∈ RP^Q ⇒ SAT ∈ ZPP^Q`, via the `SAT` self-reduction query trace)
yields:

1. **Uniform promise-oracle upgrade:** if `SAT` lies in `coRP^Q` — in particular, if `SAT` reduces
   to `Q` via `RPReducible` or `RPReducibleWithError` with inverse-polynomial soundness
   `1 / q(|φ|)` — then `SAT ∈ ZPP^Q`, `NP ⊆ ZPP^Q`, and `coNP ⊆ ZPP^Q` (instantiating immediately to
   language oracles `A` via `ofSet A`).
2. **Unrelativized zero-error collapse:** `SAT ∈ coRP` implies `NP = ZPP` and `coNP = ZPP`;
   consequently, if `SAT` reduces to `Q` via `RPReducible` and `Q ∈ PromiseCoRP` (or
   `Q ∈ PromiseP`), then `NP = ZPP` and `coNP = ZPP`.

## Main definitions

* `Cslib.Complexity.coRPWithPromiseOracle`: co-one-sided-error probabilistic polynomial time
  relative to a promise problem.
* `Cslib.Complexity.ZPPWithPromiseOracle`: zero-error probabilistic polynomial time relative to a
  promise problem (uniform zero-error Cook reducibility).

## Main results

* `Cslib.Complexity.ZPPWithPromiseOracle_eq_RPWithPromiseOracle_inter_coRPWithPromiseOracle`:
  `ZPP^Q = RP^Q ∩ coRP^Q`.
* `Cslib.Complexity.mem_RPWithPromiseOracle_iff_forall_decidesWithOneSidedErrorExponent`:
  exponential error reduction for `RP^Q`.
* `Cslib.Complexity.ZPPWithPromiseOracle_eq_ZPP_of_mem_PromiseP`,
  `Cslib.Complexity.ZPPWithPromiseOracle_ofSet_eq_ZPP_of_mem_ZPP`: elimination of `PromiseP` and
  `ZPP` promise oracles.
* `Cslib.Complexity.PromiseProblem.RPReducibleWithError.mem_coRPWithPromiseOracle_of_inv_poly`,
  `Cslib.Complexity.PromiseProblem.RPReducible.mem_coRPWithPromiseOracle`: one-sided randomized
  many-one reductions with inverse-polynomial or constant soundness place the source in `coRP^Q`.
* `Cslib.Complexity.SAT_mem_RPWithPromiseOracle_of_mem_coRPWithPromiseOracle`,
  `Cslib.Complexity.SAT_mem_ZPPWithPromiseOracle_of_mem_coRPWithPromiseOracle`,
  `Cslib.Complexity.NP_subset_ZPPWithPromiseOracle_of_SAT_mem_coRPWithPromiseOracle`,
  `Cslib.Complexity.coNP_subset_ZPPWithPromiseOracle_of_SAT_mem_coRPWithPromiseOracle`: downward
  self-reduction upgrading `SAT ∈ coRP^Q` to `NP ⊆ ZPP^Q` and `coNP ⊆ ZPP^Q`.
* `Cslib.Complexity.PromiseProblem.RPReducible.NP_subset_ZPPWithPromiseOracle`,
  `Cslib.Complexity.PromiseProblem.RPReducible.coNP_subset_ZPPWithPromiseOracle`: one-sided
  randomized reductions from `SAT` to `Q` yield uniform zero-error reductions for `NP` and `coNP`.
* `Cslib.Complexity.SAT_mem_ZPP_of_mem_coRP`, `Cslib.Complexity.NP_eq_ZPP_of_SAT_mem_coRP`,
  `Cslib.Complexity.coNP_eq_ZPP_of_SAT_mem_coRP`,
  `Cslib.Complexity.PromiseProblem.NP_eq_ZPP_of_rpReducible_SAT_of_mem_PromiseCoRP`,
  `Cslib.Complexity.PromiseProblem.coNP_eq_ZPP_of_rpReducible_SAT_of_mem_PromiseCoRP`:
  unrelativized zero-error collapses.

## References

* [K.-I. Ko, *Some Observations on the Probabilistic Algorithms and NP-Hard Problems*][Ko1982]
* [J. Gill, *Computational complexity of probabilistic Turing machines*][Gill1977]
* [O. Goldreich, *On promise problems: a survey*][Goldreich2006]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [R. Ilango, *Approaching MCSP from Above and Below: Hardness for a Conditional Variant and
  AC⁰[p]*][Ilango2020]
* [R. Ilango, B. Loff, I. C. Oliveira, *NP-Hardness of Circuit Minimization for Multi-Output
  Functions*][IlangoLoffOliveira2020]
* [S. Hirahara, *NP-Hardness of Learning Programs and Partial MCSP*][Hirahara2022]
-/

public section

namespace Cslib.Complexity

open Finset Cslib.Logic.PL Probability _root_.Turing.MultiTapeTM

variable {α β γ : Type}

/-! ### Part 1: Combinators on `PolyTimeOracleProgram`, `coRP^Q`, and `ZPP^Q` -/

private theorem polyTimeOracleProgram_preprocess {input : α ↪ List Bool} {middle : β ↪ List Bool}
    {output : γ ↪ List Bool} {Admissible : Set (List Bool) → Prop} {Spec : (β → γ) → Prop}
    {Spec' : (α → γ) → Prop} (hf : PolyTimeOracleProgram middle output Admissible Spec)
    {g : α → β} (hg : ComputableInPolyTime g input middle)
    (himp : ∀ f : β → γ, Spec f → Spec' (fun a => f (g a))) :
    PolyTimeOracleProgram input output Admissible Spec' :=
  let ⟨prog, hcert, hspec⟩ := hf
  ⟨fun a => prog (g a), hcert.preprocess hg, fun A hA => himp _ (hspec A hA)⟩

private theorem polyTimeOracleProgram_map {input : α ↪ List Bool} {middle : β ↪ List Bool}
    {output : γ ↪ List Bool} {Admissible : Set (List Bool) → Prop} {Spec : (α → β) → Prop}
    {Spec' : (α → γ) → Prop} (hf : PolyTimeOracleProgram input middle Admissible Spec)
    {g : β → γ} (hg : ComputableInPolyTime g middle output)
    (himp : ∀ f : α → β, Spec f → Spec' (fun a => g (f a))) :
    PolyTimeOracleProgram input output Admissible Spec' := by
  obtain ⟨prog, hcert, hspec⟩ := hf
  refine ⟨fun a => g <$> prog a, hcert.map hg, fun A hA => ?_⟩
  convert himp _ (hspec A hA) using 1
  ext a; rw [OracleComp.interpret_map]; rfl

/-- The decision problems whose complements lie in `RP` relative to a promise problem `Q` under
encoding `encQ`: `coRP^Q`. A single polynomial-time oracle algorithm witnesses membership against
every oracle language solving `Q`. -/
@[expose] def coRPWithPromiseOracle (Q : PromiseProblem β) (encQ : β ↪ List Bool)
    (enc : α ↪ List Bool) : Set (Set α) :=
  {L | Lᶜ ∈ RPWithPromiseOracle Q encQ enc}

open Classical in
/-- The decision problems decided with zero error and failure probability at most `1 / 2` by a
single polynomial-time three-valued oracle algorithm against every oracle language solving the
promise problem `Q` under encoding `encQ`: `ZPP^Q` (uniform zero-error Cook reducibility to `Q`,
[Gill][Gill1977], [Goldreich][Goldreich2006], [Arora and Barak][AroraBarak09]). The
oracle program is fixed before the oracle language, whose answers outside `Q.yes ∪ Q.no` and on
strings outside the range of `encQ` are unrestricted. -/
@[expose] def ZPPWithPromiseOracle (Q : PromiseProblem β) (encQ : β ↪ List Bool)
    (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ p : Polynomial ℕ,
    PolyTimeOracleProgram (encProd enc encBits) (encOption encBool)
      (fun A => Q.SolvedBy fun b => decide (encQ b ∈ A))
      (fun V => DecidesWithZeroError enc p V L)}

/-- Membership characterization for `coRPWithPromiseOracle`. -/
@[simp] theorem mem_coRPWithPromiseOracle {Q : PromiseProblem β} {encQ : β ↪ List Bool}
    {enc : α ↪ List Bool} {L : Set α} :
    L ∈ coRPWithPromiseOracle Q encQ enc ↔ Lᶜ ∈ RPWithPromiseOracle Q encQ enc :=
  Iff.rfl

/-- Every problem in `coRP` lies in `coRP` relative to every promise problem. -/
theorem coRP_subset_coRPWithPromiseOracle (Q : PromiseProblem β) (encQ : β ↪ List Bool)
    (enc : α ↪ List Bool) : coRP enc ⊆ coRPWithPromiseOracle Q encQ enc :=
  fun _ hL => RP_subset_RPWithPromiseOracle Q encQ enc hL

/-- Every problem in `ZPP` lies in `ZPP` relative to every promise problem. -/
theorem ZPP_subset_ZPPWithPromiseOracle (Q : PromiseProblem β) (encQ : β ↪ List Bool)
    (enc : α ↪ List Bool) : ZPP enc ⊆ ZPPWithPromiseOracle Q encQ enc :=
  fun _ ⟨p, _, hV, h⟩ => ⟨p, .of_polyTime hV fun _ _ => h⟩

open Classical in
/-- `coRP` relative to a promise problem `Q` lies in `coRP` relative to every oracle language
solving `Q`. -/
theorem coRPWithPromiseOracle_subset_coRPWithOracle {Q : PromiseProblem β} {encQ : β ↪ List Bool}
    {A : Set (List Bool)} (hA : Q.SolvedBy fun b => decide (encQ b ∈ A))
    (enc : α ↪ List Bool) :
    coRPWithPromiseOracle Q encQ enc ⊆ coRPWithOracle A enc :=
  fun _ hL => RPWithPromiseOracle_subset_RPWithOracle hA enc hL

open Classical in
/-- `ZPP` relative to a promise problem `Q` lies in `ZPP` relative to every oracle language solving
`Q`. -/
theorem ZPPWithPromiseOracle_subset_ZPPWithOracle {Q : PromiseProblem β} {encQ : β ↪ List Bool}
    {A : Set (List Bool)} (hA : Q.SolvedBy fun b => decide (encQ b ∈ A))
    (enc : α ↪ List Bool) :
    ZPPWithPromiseOracle Q encQ enc ⊆ ZPPWithOracle A enc := fun _ ⟨p, hL⟩ =>
  let ⟨V, hV, hdec⟩ := hL.exists_computableInPolyTimeWithOracle hA
  ⟨p, V, hV, hdec⟩

open Classical in
private theorem solvedBy_ofSet_encBits_iff {O A : Set (List Bool)} :
    ((PromiseProblem.ofSet O).SolvedBy fun w => decide (encBits w ∈ A)) ↔ A = O := by
  constructor
  · rintro ⟨hyes, hno⟩
    ext w
    exact ⟨fun hw => by_contra fun hnot =>
        Bool.false_ne_true ((hno w hnot).symm.trans (decide_eq_true hw)),
      fun hw => of_decide_eq_true (hyes w hw)⟩
  · rintro rfl
    exact ⟨fun _ hw => decide_eq_true hw, fun _ hw => decide_eq_false hw⟩

/-- For a total bit-string language `O`, `RPWithPromiseOracle (ofSet O) encBits` agrees with
`RPWithOracle O`. -/
theorem RPWithPromiseOracle_ofSet_eq_RPWithOracle (O : Set (List Bool)) (enc : α ↪ List Bool) :
    RPWithPromiseOracle (PromiseProblem.ofSet O) encBits enc = RPWithOracle O enc := by
  classical
  refine Set.Subset.antisymm
    (RPWithPromiseOracle_subset_RPWithOracle (solvedBy_ofSet_encBits_iff.mpr rfl) enc)
    fun L ⟨p, V, hV, h⟩ =>
      ⟨p, .of_computableInPolyTimeWithOracle hV fun _ hA =>
        ⟨solvedBy_ofSet_encBits_iff.mp hA, h⟩⟩

/-- For a total bit-string language `O`, `coRPWithPromiseOracle (ofSet O) encBits` agrees with
`coRPWithOracle O`. -/
theorem coRPWithPromiseOracle_ofSet_eq_coRPWithOracle (O : Set (List Bool)) (enc : α ↪ List Bool) :
    coRPWithPromiseOracle (PromiseProblem.ofSet O) encBits enc = coRPWithOracle O enc := by
  ext L
  exact Set.ext_iff.mp (RPWithPromiseOracle_ofSet_eq_RPWithOracle O enc) Lᶜ

/-- For a total bit-string language `O`, `ZPPWithPromiseOracle (ofSet O) encBits` agrees with
`ZPPWithOracle O`. -/
theorem ZPPWithPromiseOracle_ofSet_eq_ZPPWithOracle (O : Set (List Bool)) (enc : α ↪ List Bool) :
    ZPPWithPromiseOracle (PromiseProblem.ofSet O) encBits enc = ZPPWithOracle O enc := by
  classical
  refine Set.Subset.antisymm
    (ZPPWithPromiseOracle_subset_ZPPWithOracle (solvedBy_ofSet_encBits_iff.mpr rfl) enc)
    fun L ⟨p, V, hV, h⟩ =>
      ⟨p, .of_computableInPolyTimeWithOracle hV fun _ hA =>
        ⟨solvedBy_ofSet_encBits_iff.mp hA, h⟩⟩

/-- **`ZPP^Q` is closed under complement**: negate each definitive answer. -/
theorem compl_mem_ZPPWithPromiseOracle {Q : PromiseProblem β} {encQ : β ↪ List Bool}
    {enc : α ↪ List Bool} {L : Set α} (hL : L ∈ ZPPWithPromiseOracle Q encQ enc) :
    Lᶜ ∈ ZPPWithPromiseOracle Q encQ enc := by
  classical
  obtain ⟨p, hprog⟩ := hL
  exact ⟨p, polyTimeOracleProgram_map hprog
    (ComputableInPolyTime.of_finite fun o : Option Bool => o.map Bool.not)
    fun _ h => h.compl⟩

/-- **`ZPP^Q ⊆ RP^Q`**: accept precisely when the three-valued algorithm outputs `some true`. -/
theorem ZPPWithPromiseOracle_subset_RPWithPromiseOracle (Q : PromiseProblem β)
    (encQ : β ↪ List Bool) (enc : α ↪ List Bool) :
    ZPPWithPromiseOracle Q encQ enc ⊆ RPWithPromiseOracle Q encQ enc := by
  classical
  rintro L ⟨p, hprog⟩
  exact ⟨p, polyTimeOracleProgram_map hprog
    (ComputableInPolyTime.of_finite fun o : Option Bool => o.getD false)
    fun _ h => h.decidesWithOneSidedError⟩

/-- **`ZPP^Q ⊆ coRP^Q`**: follows from complement closure and `ZPP^Q ⊆ RP^Q`. -/
theorem ZPPWithPromiseOracle_subset_coRPWithPromiseOracle (Q : PromiseProblem β)
    (encQ : β ↪ List Bool) (enc : α ↪ List Bool) :
    ZPPWithPromiseOracle Q encQ enc ⊆ coRPWithPromiseOracle Q encQ enc :=
  fun _ hL => ZPPWithPromiseOracle_subset_RPWithPromiseOracle Q encQ enc
    (compl_mem_ZPPWithPromiseOracle hL)

/-- **`RP^Q ∩ coRP^Q ⊆ ZPP^Q`**: one combined polynomial-time oracle program runs the `RP^Q`
verifier on the first block of coins and the `coRP^Q` verifier on the second block, outputting
`some true`, `some false`, or `none`. -/
private theorem RPWithPromiseOracle_inter_coRPWithPromiseOracle_subset_ZPPWithPromiseOracle
    (Q : PromiseProblem β) (encQ : β ↪ List Bool) (enc : α ↪ List Bool) :
    RPWithPromiseOracle Q encQ enc ∩ coRPWithPromiseOracle Q encQ enc ⊆
      ZPPWithPromiseOracle Q encQ enc := by
  classical
  rintro L ⟨⟨p₁, prog₁, hcert₁, hspec₁⟩, ⟨p₂, prog₂, hcert₂, hspec₂⟩⟩
  let combine : Bool × Bool → Option Bool :=
    fun b => if b.1 then some true else if b.2 then some false else none
  let pre₁ (x : α × List Bool) : α × List Bool := (x.1, x.2.take (p₁.eval (enc x.1).length))
  let pre₂ (x : α × List Bool) : α × List Bool := (x.1, x.2.drop (p₁.eval (enc x.1).length))
  let prog (x : α × List Bool) : WordQueryComp Unit (Option Bool) :=
    combine <$> (do
      let b₁ ← prog₁ (pre₁ x)
      (fun b₂ => (b₁, b₂)) <$> prog₂ (pre₂ x))
  refine ⟨p₁ + p₂, prog, ?_, fun A hA => ?_⟩
  · refine IsOraclePPTOn.isOraclePolyTimeOn ?_
    have hcert₁' := hcert₁.isOraclePPTOn
    have hcert₂' := hcert₂.isOraclePPTOn
    simp only [prog, OracleComp.interpret_map, OracleComp.interpret_bind]
    realize_ppt [combine, pre₁, pre₂]
  · convert decidesWithZeroError_combine (hspec₁ A hA) (hspec₂ A hA) using 1
    ext x
    simp only [prog, combine, pre₁, pre₂, OracleComp.interpret_map, OracleComp.interpret_bind]
    rfl

/-- **`ZPP^Q = RP^Q ∩ coRP^Q`** relative to every promise problem `Q`. -/
theorem ZPPWithPromiseOracle_eq_RPWithPromiseOracle_inter_coRPWithPromiseOracle
    (Q : PromiseProblem β) (encQ : β ↪ List Bool) (enc : α ↪ List Bool) :
    ZPPWithPromiseOracle Q encQ enc =
      RPWithPromiseOracle Q encQ enc ∩ coRPWithPromiseOracle Q encQ enc :=
  Set.Subset.antisymm
    (Set.subset_inter (ZPPWithPromiseOracle_subset_RPWithPromiseOracle Q encQ enc)
      (ZPPWithPromiseOracle_subset_coRPWithPromiseOracle Q encQ enc))
    (RPWithPromiseOracle_inter_coRPWithPromiseOracle_subset_ZPPWithPromiseOracle Q encQ enc)

/-- **`RP^Q` is closed under polynomial-time many-one reductions.** -/
theorem PolyTimeReducible.mem_RPWithPromiseOracle {Q : PromiseProblem γ} {encQ : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {L : Set α} {M : Set β}
    (h : PolyTimeReducible encA encB L M) (hM : M ∈ RPWithPromiseOracle Q encQ encB) :
    L ∈ RPWithPromiseOracle Q encQ encA := by
  classical
  obtain ⟨g, hg, hiff⟩ := h
  obtain ⟨p, hprog⟩ := hM
  obtain ⟨c, d, hlen⟩ := hg.polyBounded_length.exists_le
  let r : Polynomial ℕ := p.comp (Polynomial.C c * (Polynomial.X + 1) ^ d)
  have hpr (a : α) : p.eval (encB (g a)).length ≤ r.eval (encA a).length := by
    simp only [r, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact Polynomial.monotone_eval p (hlen a)
  refine ⟨r, polyTimeOracleProgram_preprocess hprog
    (g := fun x : α × List Bool => (g x.1, x.2.take (p.eval (encB (g x.1)).length)))
    (by fun_prop) fun V hV a => ⟨fun ha => ?_, fun ha w => ?_⟩⟩
  · set m := p.eval (encB (g a)).length
    set K := r.eval (encA a).length
    have hmK : m ≤ K := hpr a
    have htk := BitString.card_filter_take hmK (fun u => V (g a, u) = true)
    have h1 := Nat.mul_le_mul_left (2 ^ (K - m)) ((hV (g a)).1 ((hiff a).mp ha))
    rw [← pow_add, Nat.sub_add_cancel hmK] at h1
    change 2 ^ K ≤ 2 * (univ.filter fun w : Fin K → Bool =>
      V (g a, (List.ofFn w).take m) = true).card
    rw [htk]
    exact h1.trans_eq (Nat.mul_left_comm _ _ _)
  · set m := p.eval (encB (g a)).length
    let u : Fin m → Bool := fun i => w ⟨i.val, lt_of_lt_of_le i.isLt (hpr a)⟩
    have hu : (List.ofFn w).take m = List.ofFn u :=
      List.ext_getElem (by simp only [List.length_take, List.length_ofFn, inf_eq_left]; exact hpr a)
        fun i _ _ => by simp [u]
    change V (g a, (List.ofFn w).take m) = false
    rw [hu]
    exact (hV (g a)).2 (mt (hiff a).mpr ha) u

/-- **`coRP^Q` is closed under polynomial-time many-one reductions.** -/
theorem PolyTimeReducible.mem_coRPWithPromiseOracle {Q : PromiseProblem γ} {encQ : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {L : Set α} {M : Set β}
    (h : PolyTimeReducible encA encB L M) (hM : M ∈ coRPWithPromiseOracle Q encQ encB) :
    L ∈ coRPWithPromiseOracle Q encQ encA :=
  let ⟨g, hg, hiff⟩ := h
  PolyTimeReducible.mem_RPWithPromiseOracle ⟨g, hg, fun a => not_congr (hiff a)⟩ hM

/-- **`ZPP^Q` is closed under polynomial-time many-one reductions.** -/
theorem PolyTimeReducible.mem_ZPPWithPromiseOracle {Q : PromiseProblem γ} {encQ : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {L : Set α} {M : Set β}
    (h : PolyTimeReducible encA encB L M) (hM : M ∈ ZPPWithPromiseOracle Q encQ encB) :
    L ∈ ZPPWithPromiseOracle Q encQ encA := by
  rw [ZPPWithPromiseOracle_eq_RPWithPromiseOracle_inter_coRPWithPromiseOracle] at hM ⊢
  exact ⟨h.mem_RPWithPromiseOracle hM.1, h.mem_coRPWithPromiseOracle hM.2⟩

/-- **`coRP` relative to a promise problem in `PromiseP` is `coRP`** (for any encoding with a total
polynomial-time decoder). -/
theorem coRPWithPromiseOracle_eq_coRP_of_mem_PromiseP {Q : PromiseProblem β}
    {encQ : β ↪ List Bool} (D : Decoder encQ) (hQ : Q ∈ PromiseP encQ) (enc : α ↪ List Bool) :
    coRPWithPromiseOracle Q encQ enc = coRP enc := by
  ext L
  exact Set.ext_iff.mp (RPWithPromiseOracle_eq_RP D hQ enc) Lᶜ

/-- **`ZPP` relative to a promise problem in `PromiseP` is `ZPP`** (for any encoding with a total
polynomial-time decoder). -/
theorem ZPPWithPromiseOracle_eq_ZPP_of_mem_PromiseP {Q : PromiseProblem β} {encQ : β ↪ List Bool}
    (D : Decoder encQ) (hQ : Q ∈ PromiseP encQ) (enc : α ↪ List Bool) :
    ZPPWithPromiseOracle Q encQ enc = ZPP enc := by
  classical
  refine Set.Subset.antisymm (fun _ ⟨p, hL⟩ => ?_) (ZPP_subset_ZPPWithPromiseOracle Q encQ enc)
  obtain ⟨V, hV, hdec⟩ := hL.exists_computableInPolyTime_of_mem_PromiseP D hQ
  exact ⟨p, V, hV, hdec⟩

/-- **`ZPP` relative to a decision problem in `ZPP` is `ZPP`** (via `ZPP` oracle lowness
`Cslib.Complexity.ZPPWithOracle_eq_ZPP_of_mem_ZPP`). -/
theorem ZPPWithPromiseOracle_ofSet_eq_ZPP_of_mem_ZPP {M : Set β} {encQ : β ↪ List Bool}
    (D : Decoder encQ) (hM : M ∈ ZPP encQ) (enc : α ↪ List Bool) :
    ZPPWithPromiseOracle (PromiseProblem.ofSet M) encQ enc = ZPP enc := by
  classical
  have hred : PolyTimeReducible encBits encQ {w | D.decode w ∈ M} M :=
    ⟨D.decode, D.computableInPolyTime, fun _ => Iff.rfl⟩
  have hA : {w | D.decode w ∈ M} ∈ ZPP encBits := hred.mem_ZPP hM
  have hsolve : (PromiseProblem.ofSet M).SolvedBy fun b => decide (encQ b ∈ {w | D.decode w ∈ M}) :=
    ⟨fun b hb => decide_eq_true (show D.decode (encQ b) ∈ M by rwa [D.decode_enc]),
     fun b hb => decide_eq_false (show D.decode (encQ b) ∉ M by rwa [D.decode_enc])⟩
  exact Set.Subset.antisymm
    ((ZPPWithPromiseOracle_subset_ZPPWithOracle hsolve enc).trans
      (ZPPWithOracle_eq_ZPP_of_mem_ZPP hA enc).subset)
    (ZPP_subset_ZPPWithPromiseOracle _ encQ enc)

/-! ### Part 2: Exponential error reduction for `RP^Q` and inverse-polynomial `RPReducible` -/

/-- One step of `anyRowProgram`: run `prog` on the head random block and accumulate the logical OR
of answers while dropping the head block. -/
private def anyRowStep (prog : α × List Bool → WordQueryComp Unit Bool) (a : α)
    (s : List (List Bool) × Bool) : WordQueryComp Unit (List (List Bool) × Bool) :=
  if s.1.isEmpty then pure s
  else (fun b => (s.1.tail, s.2 || b)) <$> prog (a, s.1.headD [])

/-- Run `prog (a, ·)` sequentially on each block of `rows`, returning `true` iff some block
accepts. -/
private def anyRowProgram (prog : α × List Bool → WordQueryComp Unit Bool) (a : α)
    (rows : List (List Bool)) : WordQueryComp Unit Bool :=
  Prod.snd <$> OracleComp.iterate rows.length (anyRowStep prog a) (rows, false)

private theorem interpret_anyRowProgram (prog : α × List Bool → WordQueryComp Unit Bool)
    (A : Set (List Bool)) (a : α) (rows : List (List Bool)) :
    OracleComp.interpret (m := Id) (languageOracle A) (anyRowProgram prog a rows) =
      rows.any fun row => OracleComp.interpret (m := Id) (languageOracle A) (prog (a, row)) := by
  have haux (rs : List (List Bool)) (acc : Bool) :
      OracleComp.interpret (m := Id) (languageOracle A)
        (OracleComp.iterate rs.length (anyRowStep prog a) (rs, acc)) =
        ([], acc || rs.any fun row =>
          OracleComp.interpret (m := Id) (languageOracle A) (prog (a, row))) := by
    induction rs generalizing acc with
    | nil => simp only [List.length_nil, List.any_nil, Bool.or_false]; rfl
    | cons r rs ih =>
      rw [List.length_cons, OracleComp.iterate_succ_bind, OracleComp.interpret_bind]
      change OracleComp.interpret (m := Id) (languageOracle A)
        (OracleComp.iterate rs.length (anyRowStep prog a)
          (OracleComp.interpret (m := Id) (languageOracle A) (anyRowStep prog a (r :: rs, acc)))) =
        _
      have hhd : OracleComp.interpret (m := Id) (languageOracle A)
          (anyRowStep prog a (r :: rs, acc)) =
          (rs, acc || OracleComp.interpret (m := Id) (languageOracle A) (prog (a, r))) := by
        simp only [anyRowStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
          List.headD_cons, OracleComp.interpret_map]
        rfl
      rw [hhd, ih, List.any_cons, Bool.or_assoc]
  simp only [anyRowProgram, OracleComp.interpret_map, haux, Bool.false_or]
  rfl

private theorem isOraclePPTOn_anyRowProgram {enc : α ↪ List Bool}
    {prog : α × List Bool → WordQueryComp Unit Bool}
    (hprog : IsOraclePPTOn (encProd enc encBits) encBool
      (fun x => OracleComp.interpret ProbOracleComp.query (prog x))) :
    IsOraclePPTOn (encProd enc (encList encBits)) encBool
      (fun x => OracleComp.interpret ProbOracleComp.query (anyRowProgram prog x.1 x.2)) := by
  let inEnc : (α × List (List Bool)) ↪ List Bool := encProd enc (encList encBits)
  let stEnc : (List (List Bool) × Bool) ↪ List Bool := encProd (encList encBits) encBool
  have hstep : IsOraclePPTOn (encProd inEnc stEnc) stEnc
      (fun z => OracleComp.interpret ProbOracleComp.query (anyRowStep prog z.1.1 z.2)) := by
    have hprog' : IsOraclePPTOn (encProd inEnc stEnc) stEnc
        (fun z : (α × List (List Bool)) × (List (List Bool) × Bool) =>
          if z.2.1.isEmpty then pure z.2
          else (fun b => (z.2.1.tail, z.2.2 || b)) <$>
            OracleComp.interpret ProbOracleComp.query (prog (z.1.1, z.2.1.headD []))) := by
      realize_ppt [inEnc, stEnc]
    refine hprog'.congr fun z _ _ _ => by
      unfold anyRowStep
      cases z.2.1.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_map]
      · simp only [↓reduceIte, OracleComp.interpret_pure]
  simp only [anyRowProgram, OracleComp.interpret_map, OracleComp.interpret_iterate]
  refine (IsOraclePPTOn.iterateWith_of_bounded_growth (input := inEnc) (stateEncoding := stEnc)
    (count := fun x => x.2.length) (initial := fun x => (x.2, false))
    (step := fun x s => OracleComp.interpret ProbOracleComp.query (anyRowStep prog x.1 s))
    (by dsimp only [inEnc]; fun_prop) (by dsimp only [inEnc, stEnc]; fun_prop) hstep
    (growth := fun _ => 0) (.const 0) fun x ⟨rs, acc⟩ next hnext => ?_).map
    (by dsimp only [stEnc]; fun_prop)
  cases rs with
  | nil =>
    simp only [anyRowStep, List.isEmpty_nil, ↓reduceIte, OracleComp.interpret_pure] at hnext
    rw [OracleComp.eq_of_mem_supportWith_pure hnext, Nat.add_zero]
  | cons r rs =>
    simp only [anyRowStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      OracleComp.interpret_map] at hnext
    obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
    dsimp only [stEnc]
    enc_len [List.length_singleton, List.tail_cons, length_encList, List.map_cons, List.sum_cons]

open Classical in
/-- **Exponential error reduction for `RP^Q`** [Arora and Barak][AroraBarak09]: a
decision problem lies in `RPWithPromiseOracle Q encQ enc` if and only if for every polynomial `q`
there is a single polynomial-time oracle program deciding `L` with one-sided error at most
`2 ^ (-q(|enc a|))` against every language solving `Q`. -/
theorem mem_RPWithPromiseOracle_iff_forall_decidesWithOneSidedErrorExponent
    {Q : PromiseProblem β} {encQ : β ↪ List Bool} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ RPWithPromiseOracle Q encQ enc ↔
      ∀ q : Polynomial ℕ, ∃ p : Polynomial ℕ,
        PolyTimeOracleProgram (encProd enc encBits) encBool
          (fun A => Q.SolvedBy fun b => decide (encQ b ∈ A))
          (fun V => DecidesWithOneSidedErrorExponent enc q p V L) := by
  constructor
  · rintro ⟨p, prog, hcert, hspec⟩ q
    let rows (x : α × List Bool) : α × List (List Bool) :=
      (x.1, BitString.listRows (q.eval (enc x.1).length) (p.eval (enc x.1).length) x.2)
    refine ⟨q * p, fun x => anyRowProgram prog x.1 (rows x).2,
      ((isOraclePPTOn_anyRowProgram hcert.isOraclePPTOn).preprocess
        (show ComputableInPolyTime rows (encProd enc encBits) (encProd enc (encList encBits)) by
          dsimp only [rows]; fun_prop)).isOraclePolyTimeOn,
      fun A hA => ?_⟩
    have heq : (fun x : α × List Bool =>
        OracleComp.interpret (m := Id) (languageOracle A) (anyRowProgram prog x.1 (rows x).2)) =
        repeatAny enc q p
          (fun y => OracleComp.interpret (m := Id) (languageOracle A) (prog y)) := by
      ext ⟨a, r⟩
      simp only [interpret_anyRowProgram, rows, repeatAny, repeatVotes, List.any_map,
        Function.comp_def, id_eq]
    rw [heq]
    exact (hspec A hA).repeatAny q
  · intro h
    obtain ⟨p, prog, hcert, hspec⟩ := h 1
    exact ⟨p, prog, hcert, fun A hA => (hspec A hA).solvesWithOneSidedError fun _ => by simp⟩

/-- Counting amplification for `T` independent blocks of length `B`: if at least a `1 / T` fraction
of `B`-bit blocks hit a good event, then at most half of all `(T * B)`-bit strings miss the event
on every block (as a bound on `bad1 ^ T`). -/
private theorem two_mul_bad_pow_le_two_pow {T B bad1 good1 : ℕ} (hT : 0 < T)
    (hpart : bad1 + good1 = 2 ^ B) (hhit : (1 : ℝ) / T ≤ (good1 : ℝ) / (2 : ℝ) ^ B) :
    2 * bad1 ^ T ≤ 2 ^ (T * B) := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ B)] at hhit
  have hbad1_le : (bad1 : ℝ) ≤ (1 - 1 / (T : ℝ)) * (2 : ℝ) ^ B := by cast_linarith
  have hpow_exp : (1 - 1 / (T : ℝ)) ^ T ≤ 1 / 2 :=
    (Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast hT)).trans Real.exp_neg_one_lt_half.le
  have h2 : (bad1 : ℝ) ^ T ≤ (1 - 1 / (T : ℝ)) ^ T * (2 : ℝ) ^ (T * B) := by
    calc (bad1 : ℝ) ^ T
        ≤ ((1 - 1 / (T : ℝ)) * (2 : ℝ) ^ B) ^ T := pow_le_pow_left₀ (Nat.cast_nonneg _) hbad1_le T
      _ = (1 - 1 / (T : ℝ)) ^ T * ((2 : ℝ) ^ B) ^ T := mul_pow ..
      _ = (1 - 1 / (T : ℝ)) ^ T * (2 : ℝ) ^ (T * B) := by rw [← pow_mul, mul_comm B T]
  have h4 := mul_le_mul_of_nonneg_right hpow_exp (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (T * B))
  exact_mod_cast (show 2 * ((bad1 : ℝ) ^ T) ≤ (2 : ℝ) ^ (T * B) by linarith)

/-- **Inverse-polynomial-error `RPReducibleWithError` into `coRP^Q`**: if a decision problem `L`
reduces to a promise problem `Q` via `RPReducibleWithError` with inverse-polynomial soundness
`1 / q(|enc a|)` (`0 < q(n)` for all `n`), then repeating the reduction `q(|enc a|)` times on
independent blocks and rejecting when any query is rejected places `L ∈ coRPWithPromiseOracle Q`
(soundness at least `1 - (1 - 1 / q) ^ q ≥ 1 - e⁻¹ > 1 / 2`, zero false rejections). -/
theorem PromiseProblem.RPReducibleWithError.mem_coRPWithPromiseOracle_of_inv_poly
    {Q : PromiseProblem β} {encQ : β ↪ List Bool} {enc : α ↪ List Bool} {L : Set α}
    (q : Polynomial ℕ) (hq : ∀ n, 0 < q.eval n)
    (hred : PromiseProblem.RPReducibleWithError enc encQ
      (fun a => 1 / ((q.eval (enc a).length : ℕ) : ℝ)) (PromiseProblem.ofSet L) Q) :
    L ∈ coRPWithPromiseOracle Q encQ enc := by
  classical
  obtain ⟨R, hR, hyes, hno⟩ := hred
  obtain ⟨c, d, evalR, hevalR, hsupp, hlaw⟩ := hR.exists_total_seeded_evaluator
  let p : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  have hp_eval (a : α) : p.eval (enc a).length = c * ((enc a).length + 1) ^ d := by simp [p]
  let queries (x : α × List Bool) : List (List Bool) :=
    (BitString.listRows (q.eval (enc x.1).length) (p.eval (enc x.1).length) x.2).map
      fun row => encQ (evalR x.1 row)
  let negQuery : Unit × List Bool → WordQueryComp Unit Bool :=
    fun z => Bool.not <$> queryBit z.2
  have hnegCert : IsOraclePPTOn (encProd encUnit encBits) encBool
      (fun z => OracleComp.interpret ProbOracleComp.query (negQuery z)) := by
    simpa only [negQuery, OracleComp.interpret_map] using
      (isOraclePPTOn_queryBit (ComputableInPolyTime.snd encUnit encBits)).map
        (ComputableInPolyTime.of_finite Bool.not)
  have hqueries : ComputableInPolyTime (fun x : α × List Bool => ((), queries x))
      (encProd enc encBits) (encProd encUnit (encList encBits)) := by
    have hmap : ComputableInPolyTime (fun z : α × List Bool => encQ (evalR z.1 z.2))
        (encProd enc encBits) encBits := hevalR.encoding_comp
    dsimp only [queries, p]
    fun_prop
  refine ⟨q * p, fun x => anyRowProgram negQuery () (queries x),
    ((isOraclePPTOn_anyRowProgram hnegCert).preprocess hqueries).isOraclePolyTimeOn,
    fun A hA a => ⟨fun ha => ?_, fun ha r => ?_⟩⟩
  · have ha' : a ∉ L := ha
    set T := q.eval (enc a).length
    set B := p.eval (enc a).length
    have heval : (q * p).eval (enc a).length = T * B := Polynomial.eval_mul
    rw [heval]
    have hhit : (1 : ℝ) / T ≤
        ((univ.filter fun w : Fin B → Bool => evalR a (List.ofFn w) ∈ Q.no).card : ℝ) /
          (2 : ℝ) ^ B := by
      have hprob := hno a ha'
      rw [hlaw a B (hp_eval a).ge, BitString.toOuterMeasure_map_uniformList_toReal] at hprob
      simpa only [T] using hprob
    set bad1 := (univ.filter fun w : Fin B → Bool => decide (evalR a (List.ofFn w) ∉ Q.no)).card
    have hpart : bad1 + (univ.filter fun w : Fin B → Bool => evalR a (List.ofFn w) ∈ Q.no).card =
        2 ^ B := by
      have hc := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset (Fin B → Bool))) (fun w => evalR a (List.ofFn w) ∈ Q.no)
      rw [card_univ, BitString.card, add_comm] at hc
      have hfeq : (univ.filter fun w : Fin B → Bool => decide (evalR a (List.ofFn w) ∉ Q.no)) =
          univ.filter fun w : Fin B → Bool => evalR a (List.ofFn w) ∉ Q.no := by
        ext w; simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq]
      simpa only [bad1, hfeq] using hc
    let V (x : α × List Bool) : Bool :=
      OracleComp.interpret (m := Id) (languageOracle A) (anyRowProgram negQuery () (queries x))
    have hfalse_le : (univ.filter fun r : Fin (T * B) → Bool => V (a, List.ofFn r) = false).card ≤
        bad1 ^ T := by
      have hall := BitString.card_filter_listRows_all T B
        (fun _ row => decide (evalR a row ∉ Q.no))
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hall
      rw [← hall]
      refine card_le_card fun r hr => ?_
      simp only [mem_filter, mem_univ, true_and] at hr ⊢
      have hnq (w : List Bool) :
          OracleComp.interpret (m := Id) (languageOracle A) (negQuery ((), w)) =
            !decide (w ∈ A) := by
        simp only [negQuery, OracleComp.interpret_map, interpret_queryBit]; rfl
      simp only [V, interpret_anyRowProgram, hnq, queries, List.any_map, Function.comp_def,
        List.any_eq_false, Bool.not_eq_true', Bool.not_eq_false] at hr
      rw [List.all_eq_true]
      rintro ⟨row, _⟩ hmem
      have hrow : row ∈ BitString.listRows T B (List.ofFn r) :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hmem)
      exact decide_eq_true fun hno' =>
        Bool.false_ne_true ((hA.2 _ hno').symm.trans (hr row hrow))
    have hfalse_half :
        2 * (univ.filter fun r : Fin (T * B) → Bool => V (a, List.ofFn r) = false).card ≤
          2 ^ (T * B) :=
      (Nat.mul_le_mul_left 2 hfalse_le).trans
        (two_mul_bad_pow_le_two_pow (hq (enc a).length) hpart hhit)
    have hsum := acceptCount_add_card_filter_eq_false (V := V) (a := a) (n := T * B)
    change 2 ^ (T * B) ≤ 2 * acceptCount V a (T * B)
    omega
  · have ha' : a ∈ L := not_not.mp ha
    have hnq (w : List Bool) :
        OracleComp.interpret (m := Id) (languageOracle A) (negQuery ((), w)) =
          !decide (w ∈ A) := by
      simp only [negQuery, OracleComp.interpret_map, interpret_queryBit]; rfl
    simp only [interpret_anyRowProgram, hnq, queries, List.any_map, Function.comp_def,
      List.any_eq_false, Bool.not_eq_true', Bool.not_eq_false]
    intro row _
    exact hA.1 _ (hyes a ha' _ (hsupp a row))

/-- **One-sided randomized Karp reductions place the source in `coRP^Q`**: if `ofSet L` reduces to
`Q` via `PromiseProblem.RPReducible`, then `L ∈ coRPWithPromiseOracle Q encQ enc`. -/
theorem PromiseProblem.RPReducible.mem_coRPWithPromiseOracle {Q : PromiseProblem β}
    {encQ : β ↪ List Bool} {enc : α ↪ List Bool} {L : Set α}
    (hred : PromiseProblem.RPReducible enc encQ (PromiseProblem.ofSet L) Q) :
    L ∈ coRPWithPromiseOracle Q encQ enc :=
  (hred.mono fun _ => by
    simp only [Polynomial.eval_ofNat, Nat.cast_ofNat]; norm_num
  ).mem_coRPWithPromiseOracle_of_inv_poly 2 (by simp)

/-! ### Part 3: Uniform downward self-reduction upgrading `SAT ∈ coRP^Q` to `ZPP^Q` -/

/-- One adaptive step of randomized `SAT` self-reduction using an amplified `SATᶜ` oracle program
`negProg` evaluated on a prefix of the shared coin string `x.2`. -/
private def coinSearchStep (p : Polynomial ℕ)
    (negProg : CNF ℕ × List Bool → WordQueryComp Unit Bool)
    (x : CNF ℕ × List Bool) (answers : List (Literal ℕ)) :
    WordQueryComp Unit (List (Literal ℕ)) :=
  if answers.length < x.1.vars.length then
    let v := x.1.vars.getD answers.length 0
    let ψ := x.1 ++ SAT.units answers ++ [[(v, true)]]
    (fun b => answers ++ [(v, !b)]) <$> negProg (ψ, x.2.take (p.eval (encCNF ψ).length))
  else pure answers

/-- Full randomized `SAT` self-reduction oracle program: constructs a candidate assignment using
`coinSearchStep` and checks it deterministically with `SAT.verifier`. -/
private def coinSearchVerify (p : Polynomial ℕ)
    (negProg : CNF ℕ × List Bool → WordQueryComp Unit Bool)
    (x : CNF ℕ × List Bool) : WordQueryComp Unit Bool :=
  (fun answers => SAT.verifier (x.1, answers.map Prod.snd)) <$>
    OracleComp.iterate x.1.vars.length (coinSearchStep p negProg x) []

private theorem interpret_coinSearchVerify (p : Polynomial ℕ)
    (negProg : CNF ℕ × List Bool → WordQueryComp Unit Bool)
    (A : Set (List Bool)) (x : CNF ℕ × List Bool) :
    OracleComp.interpret (m := Id) (languageOracle A) (coinSearchVerify p negProg x) =
      SAT.verifier (x.1, SAT.search
        (fun ψ => !OracleComp.interpret (m := Id) (languageOracle A)
          (negProg (ψ, x.2.take (p.eval (encCNF ψ).length)))) x.1) := by
  let D (ψ : CNF ℕ) : Bool :=
    !OracleComp.interpret (m := Id) (languageOracle A)
      (negProg (ψ, x.2.take (p.eval (encCNF ψ).length)))
  have hfold : ∀ (k : ℕ) (answers : List (Literal ℕ)),
      answers.length + k = x.1.vars.length →
      (fun ans => OracleComp.interpret (m := Id) (languageOracle A)
        (coinSearchStep p negProg x ans))^[k] answers =
        (x.1.vars.drop answers.length).foldl (SAT.selfReduceStep D x.1) answers := by
    intro k
    induction k with
    | zero =>
      intro answers hlen
      simp [List.drop_eq_nil_of_le (show x.1.vars.length ≤ answers.length by omega)]
    | succ k ih =>
      intro answers hlen
      have hlt : answers.length < x.1.vars.length := by omega
      have hst : OracleComp.interpret (m := Id) (languageOracle A)
          (coinSearchStep p negProg x answers) =
          SAT.selfReduceStep D x.1 answers (x.1.vars[answers.length]) := by
        simp only [coinSearchStep, hlt, ↓reduceIte, List.getD_eq_getElem _ _ hlt,
          OracleComp.interpret_map, SAT.selfReduceStep, D]
        rfl
      have hlen' : (SAT.selfReduceStep D x.1 answers x.1.vars[answers.length]).length + k =
          x.1.vars.length := by
        simp only [SAT.selfReduceStep, List.length_append, List.length_singleton]; omega
      rw [Function.iterate_succ_apply, hst, ih _ hlen', List.drop_eq_getElem_cons hlt,
        List.foldl_cons]
      simp only [SAT.selfReduceStep, List.length_append, List.length_singleton]
  have hmain := hfold x.1.vars.length [] (Nat.zero_add _)
  simp only [List.length_nil, List.drop_zero] at hmain
  rw [coinSearchVerify, OracleComp.interpret_map, OracleComp.interpret_id_iterate]
  change SAT.verifier (x.1,
    ((fun ans => OracleComp.interpret (m := Id) (languageOracle A)
      (coinSearchStep p negProg x ans))^[x.1.vars.length] []).map Prod.snd) = _
  rw [hmain]
  rfl

private theorem isOraclePPTOn_coinSearchVerify (p : Polynomial ℕ)
    {negProg : CNF ℕ × List Bool → WordQueryComp Unit Bool}
    (hneg : IsOraclePPTOn (encProd encCNF encBits) encBool
      (fun x => OracleComp.interpret ProbOracleComp.query (negProg x))) :
    IsOraclePPTOn (encProd encCNF encBits) encBool
      (fun x => OracleComp.interpret ProbOracleComp.query (coinSearchVerify p negProg x)) := by
  let inEnc : (CNF ℕ × List Bool) ↪ List Bool := encProd encCNF encBits
  let stEnc : List (Literal ℕ) ↪ List Bool := encList (encProd encNat encBool)
  have hstep : IsOraclePPTOn (encProd inEnc stEnc) stEnc
      (fun z => OracleComp.interpret ProbOracleComp.query
        (coinSearchStep p negProg z.1 z.2)) := by
    have hprog : IsOraclePPTOn (encProd inEnc stEnc) stEnc
        (fun z : (CNF ℕ × List Bool) × List (Literal ℕ) =>
          if z.2.length < z.1.1.vars.length then
            let v := z.1.1.vars.getD z.2.length 0
            let ψ := z.1.1 ++ SAT.units z.2 ++ [[(v, true)]]
            (fun b => z.2 ++ [(v, !b)]) <$>
              OracleComp.interpret ProbOracleComp.query
                (negProg (ψ, z.1.2.take (p.eval (encCNF ψ).length)))
          else
            pure z.2) := by
      realize_ppt [inEnc, stEnc, SAT.units, encCNF]
    exact hprog.congr fun z _ _ _ => by
      unfold coinSearchStep
      split_ifs <;> simp only [OracleComp.interpret_map, OracleComp.interpret_pure]
  have hcount : ComputableInPolyTime (fun x : CNF ℕ × List Bool => x.1.vars.length)
      inEnc encUnary := by realize_ppt [inEnc]
  have hfstLen : ComputableInPolyTime (fun x : CNF ℕ × List Bool => (encCNF x.1).length)
      inEnc encUnary := by realize_ppt [inEnc]
  have hsize : PolyBounded (fun x : CNF ℕ × List Bool => (inEnc x).length)
      (fun x => (encUnary x.1.vars.length).length * (4 * (encCNF x.1).length + 5)) := by
    growth_poly [hcount.polyBounded_length, hfstLen.polyBounded_length]
  have hit := IsOraclePPTOn.iterateWith_spec (input := inEnc) (stateEncoding := stEnc)
    (count := fun x => x.1.vars.length) (initial := fun _ => [])
    (step := fun x ans => OracleComp.interpret ProbOracleComp.query
      (coinSearchStep p negProg x ans))
    hcount (ComputableInPolyTime.const []) hstep
    (fun x i ans => ans.map Prod.fst = x.1.vars.take i) (fun _ => rfl)
    (fun x i ans hi hinv next hnext => by
      have hlen : ans.length = i := by
        rw [← List.length_map (f := Prod.fst), hinv, List.length_take]
        omega
      unfold coinSearchStep at hnext
      rw [ite_eq_left (by omega), OracleComp.interpret_map] at hnext
      obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      rw [List.map_append, hinv, hlen, List.take_add_one, List.getElem?_eq_getElem hi,
        Option.toList_some, List.getD_eq_getElem _ _ hi]
      rfl)
    hsize
    (fun x i ans _ hinv => by
      have hmem : ∀ l ∈ ans, l.1 ∈ x.1.vars := fun l hl =>
        List.mem_of_mem_take (hinv ▸ List.mem_map_of_mem hl)
      have hlen : ans.length ≤ x.1.vars.length := by
        rw [← List.length_map (f := Prod.fst), hinv, List.length_take]
        omega
      simp only [encUnary_apply, List.length_replicate]
      exact (SAT.length_encList_le_of_mem_vars hmem).trans (Nat.mul_le_mul_right _ hlen))
  have hfin : ComputableInPolyTime
      (fun z : (CNF ℕ × List Bool) × List (Literal ℕ) =>
        SAT.verifier (z.1.1, z.2.map Prod.snd))
      (encProd inEnc stEnc) encBool := by
    have _ := SAT.computableInPolyTime_verifier
    realize_ppt [inEnc, stEnc]
  simpa only [coinSearchVerify, OracleComp.interpret_map, OracleComp.interpret_iterate] using
    hit.1.map_with hfin

private noncomputable def satQueryBoundPoly : Polynomial ℕ :=
  Polynomial.X + (Polynomial.X + 1) * (8 * Polynomial.X + 11)

private theorem eval_satQueryBoundPoly (L : ℕ) :
    satQueryBoundPoly.eval L = SAT.queryBound L := by
  simp only [satQueryBoundPoly, SAT.queryBound, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]

private def satSelfReduceQueries (D : CNF ℕ → Bool) (φ : CNF ℕ) :
    List ℕ → List (Literal ℕ) → List (CNF ℕ)
  | [], _ => []
  | v :: vs, answers =>
    (φ ++ SAT.units answers ++ [[(v, true)]]) ::
      satSelfReduceQueries D φ vs (SAT.selfReduceStep D φ answers v)

private theorem length_satSelfReduceQueries (D : CNF ℕ → Bool) (φ : CNF ℕ)
    (vs : List ℕ) (answers : List (Literal ℕ)) :
    (satSelfReduceQueries D φ vs answers).length = vs.length := by
  induction vs generalizing answers with
  | nil => rfl
  | cons v vs ih => simp only [satSelfReduceQueries, List.length_cons, ih]

private theorem length_mem_satSelfReduceQueries {D : CNF ℕ → Bool} {φ : CNF ℕ}
    (vs : List ℕ) (hvs : ∀ v ∈ vs, v ∈ φ.vars) (answers : List (Literal ℕ))
    (hanswers : ∀ a ∈ answers, a.1 ∈ φ.vars) (hlen : answers.length + vs.length ≤ φ.vars.length)
    {ψ : CNF ℕ} (hψ : ψ ∈ satSelfReduceQueries D φ vs answers) :
    (encCNF φ).length ≤ (encCNF ψ).length ∧
      (encCNF ψ).length ≤ SAT.queryBound (encCNF φ).length := by
  induction vs generalizing answers with
  | nil => simp [satSelfReduceQueries] at hψ
  | cons v vs ih =>
    rw [List.length_cons] at hlen
    rcases List.mem_cons.mp hψ with rfl | hmem
    · refine ⟨?_, SAT.length_query_le hanswers (by omega) (hvs v List.mem_cons_self)⟩
      rw [SAT.length_encCNF_append, SAT.length_encCNF_append]
      omega
    · refine ih (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
        (SAT.selfReduceStep D φ answers v)
        (List.forall_mem_append.2
          ⟨hanswers, List.forall_mem_singleton.2 (hvs v List.mem_cons_self)⟩)
        (by simp only [SAT.selfReduceStep, List.length_append, List.length_singleton]; omega)
        hmem

private theorem foldl_selfReduceStep_eq_of_forall_mem {D Dstar : CNF ℕ → Bool} {φ : CNF ℕ}
    (vs : List ℕ) (answers : List (Literal ℕ))
    (hagree : ∀ ψ ∈ satSelfReduceQueries Dstar φ vs answers, D ψ = Dstar ψ) :
    vs.foldl (SAT.selfReduceStep D φ) answers = vs.foldl (SAT.selfReduceStep Dstar φ) answers := by
  induction vs generalizing answers with
  | nil => rfl
  | cons v vs ih =>
    have hhead : D (φ ++ SAT.units answers ++ [[(v, true)]]) =
        Dstar (φ ++ SAT.units answers ++ [[(v, true)]]) :=
      hagree _ List.mem_cons_self
    have hstep : SAT.selfReduceStep D φ answers v = SAT.selfReduceStep Dstar φ answers v := by
      simp only [SAT.selfReduceStep, hhead]
    rw [List.foldl_cons, List.foldl_cons, hstep]
    exact ih _ fun ψ hψ => hagree ψ (List.mem_cons_of_mem _ hψ)

open Classical in
/-- Per-query error bound for a single self-reduction formula `ψ` with
`L ≤ |encCNF ψ| ≤ SAT.queryBound L` under an amplified `SATᶜ` decider with error exponent
`|ψ| + 2`. -/
private theorem selfReduce_query_error_bound {p : Polynomial ℕ} {Vneg : CNF ℕ × List Bool → Bool}
    (hVerr : DecidesWithOneSidedErrorExponent encCNF (Polynomial.X + 2) p Vneg SATᶜ)
    {L : ℕ} {ψ : CNF ℕ} (hL_le : L ≤ (encCNF ψ).length)
    (hle_Q : (encCNF ψ).length ≤ SAT.queryBound L) :
    let K := (p.comp satQueryBoundPoly).eval L
    2 ^ (L + 2) * (univ.filter fun r : Fin K → Bool =>
      (!Vneg (ψ, (List.ofFn r).take (p.eval (encCNF ψ).length))) ≠ decide (ψ ∈ SAT)).card ≤
      2 ^ K := by
  intro K
  set k := p.eval (encCNF ψ).length
  have hkK : k ≤ K := by
    change p.eval (encCNF ψ).length ≤ (p.comp satQueryBoundPoly).eval L
    rw [Polynomial.eval_comp, eval_satQueryBoundPoly]
    exact Polynomial.monotone_eval p hle_Q
  rw [BitString.card_filter_take hkK (fun u => (!Vneg (ψ, u)) ≠ decide (ψ ∈ SAT))]
  have hsmall : 2 ^ (L + 2) *
      (univ.filter fun u : Fin k → Bool =>
        (!Vneg (ψ, List.ofFn u)) ≠ decide (ψ ∈ SAT)).card ≤ 2 ^ k := by
    by_cases hsat : ψ ∈ SAT
    · have hempty : (univ.filter fun u : Fin k → Bool =>
          (!Vneg (ψ, List.ofFn u)) ≠ decide (ψ ∈ SAT)) = ∅ := by
        rw [filter_eq_empty_iff]
        intro u _ hne
        have h0 : Vneg (ψ, List.ofFn u) = false := (hVerr ψ).2 (not_not.mpr hsat) u
        rw [h0, decide_eq_true hsat] at hne
        exact hne rfl
      rw [hempty, card_empty, mul_zero]
      exact Nat.zero_le _
    · have herr := (hVerr ψ).1 hsat
      unfold ErrorExponentAt at herr
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
        Bool.not_true] at herr
      have heq_f : (univ.filter fun u : Fin k → Bool =>
          (!Vneg (ψ, List.ofFn u)) ≠ decide (ψ ∈ SAT)) =
          univ.filter fun u : Fin k → Bool => Vneg (ψ, List.ofFn u) = false := by
        ext u
        simp only [mem_filter, mem_univ, true_and, decide_eq_false hsat]
        cases Vneg (ψ, List.ofFn u) <;> decide
      rw [heq_f]
      have hpow : 2 ^ (L + 2) ≤ 2 ^ ((encCNF ψ).length + 2) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right hL_le 2)
      exact (Nat.mul_le_mul_right _ hpow).trans herr
  calc 2 ^ (L + 2) * (2 ^ (K - k) * _)
      = 2 ^ (K - k) * (2 ^ (L + 2) * _) := by ring
    _ ≤ 2 ^ (K - k) * 2 ^ k := Nat.mul_le_mul_left _ hsmall
    _ = 2 ^ K := by rw [← pow_add, Nat.sub_add_cancel hkK]

/-- **Uniform downward self-reduction: `SAT ∈ coRP^Q ⇒ SAT ∈ RP^Q`**, generalizing [Ko][Ko1982],
[Arora and Barak][AroraBarak09] to promise oracles. Amplify the `coRP^Q` decider to
error `2 ^ (-(|ψ| + 2))`, run adaptive variable-by-variable self-reduction of `SAT`, and verify the
resulting candidate assignment with `SAT.verifier`. Unsatisfiable formulas have zero satisfying
assignments (zero false positives against every oracle), and on satisfiable formulas a union bound
over the at most `|encCNF φ|` canonical self-reduction queries bounds the rejection probability by
`1 / 4 < 1 / 2`. -/
theorem SAT_mem_RPWithPromiseOracle_of_mem_coRPWithPromiseOracle {Q : PromiseProblem β}
    {encQ : β ↪ List Bool} (hSAT : SAT ∈ coRPWithPromiseOracle Q encQ encCNF) :
    SAT ∈ RPWithPromiseOracle Q encQ encCNF := by
  classical
  obtain ⟨p, negProg, hnegCert, hnegSpec⟩ :=
    mem_RPWithPromiseOracle_iff_forall_decidesWithOneSidedErrorExponent.mp hSAT (Polynomial.X + 2)
  let P : Polynomial ℕ := p.comp satQueryBoundPoly
  refine ⟨P, coinSearchVerify p negProg,
    (isOraclePPTOn_coinSearchVerify p hnegCert.isOraclePPTOn).isOraclePolyTimeOn,
    fun A hA φ => ⟨fun hφ => ?_, fun hφ r => ?_⟩⟩
  · let Vneg (x : CNF ℕ × List Bool) : Bool :=
      OracleComp.interpret (m := Id) (languageOracle A) (negProg x)
    let Dstar (ψ : CNF ℕ) : Bool := decide (ψ ∈ SAT)
    let Qs : List (CNF ℕ) := satSelfReduceQueries Dstar φ φ.vars []
    let W (x : CNF ℕ × List Bool) : Bool :=
      OracleComp.interpret (m := Id) (languageOracle A) (coinSearchVerify p negProg x)
    set L := (encCNF φ).length
    set K := P.eval L
    have hQs_len : Qs.length ≤ L := by
      simpa only [Qs, length_satSelfReduceQueries] using SAT.length_vars_le φ
    have hbad : (univ.filter fun r : Fin K → Bool => W (φ, List.ofFn r) = false) ⊆
        univ.biUnion fun i : Fin Qs.length =>
          univ.filter fun r : Fin K → Bool =>
            (!Vneg (Qs[i], (List.ofFn r).take (p.eval (encCNF Qs[i]).length))) ≠ Dstar Qs[i] := by
      intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr
      by_contra hok
      simp only [mem_biUnion, mem_univ, mem_filter, true_and, not_exists, not_not] at hok
      have hagree : ∀ ψ ∈ Qs,
          (!Vneg (ψ, (List.ofFn r).take (p.eval (encCNF ψ).length))) = Dstar ψ := by
        intro ψ hψ
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hψ
        exact hok ⟨i, hi⟩
      have htr : W (φ, List.ofFn r) = true := by
        simp only [W, interpret_coinSearchVerify, SAT.search, SAT.selfReduce]
        change SAT.verifier (φ,
          (φ.vars.foldl (SAT.selfReduceStep
            (fun ψ => !Vneg (ψ, (List.ofFn r).take (p.eval (encCNF ψ).length))) φ) []).map
            Prod.snd) = true
        rw [foldl_selfReduceStep_eq_of_forall_mem φ.vars [] hagree]
        exact SAT.verifier_search (D := Dstar) (fun _ _ => decide_eq_true_iff) hφ
      exact Bool.false_ne_true (hr.symm.trans htr)
    have hunion : 2 ^ (L + 2) *
        (univ.filter fun r : Fin K → Bool => W (φ, List.ofFn r) = false).card ≤ 2 ^ L * 2 ^ K :=
      calc 2 ^ (L + 2) * (univ.filter fun r : Fin K → Bool => W (φ, List.ofFn r) = false).card
          ≤ 2 ^ (L + 2) * ∑ i : Fin Qs.length, (univ.filter fun r : Fin K → Bool =>
              (!Vneg (Qs[i], (List.ofFn r).take (p.eval (encCNF Qs[i]).length))) ≠
                Dstar Qs[i]).card :=
            Nat.mul_le_mul_left _ ((card_le_card hbad).trans card_biUnion_le)
        _ = ∑ i : Fin Qs.length, 2 ^ (L + 2) * _ := mul_sum ..
        _ ≤ ∑ _ : Fin Qs.length, 2 ^ K := sum_le_sum fun i _ => by
            obtain ⟨hL_le, hle_Q⟩ := length_mem_satSelfReduceQueries φ.vars (fun _ h => h) []
              (by simp) (by simp) (List.getElem_mem i.isLt)
            exact selfReduce_query_error_bound (hnegSpec A hA) hL_le hle_Q
        _ = Qs.length * 2 ^ K := by simp
        _ ≤ 2 ^ L * 2 ^ K := Nat.mul_le_mul_right _ (hQs_len.trans Nat.lt_two_pow_self.le)
    have h4 : 4 * (univ.filter fun r : Fin K → Bool => W (φ, List.ofFn r) = false).card ≤ 2 ^ K :=
      Nat.le_of_mul_le_mul_left
        (by calc 2 ^ L * (4 * _) = 2 ^ (L + 2) * _ := by rw [pow_add]; ring
              _ ≤ 2 ^ L * 2 ^ K := hunion)
        (Nat.two_pow_pos L)
    have hsum := acceptCount_add_card_filter_eq_false (V := W) (a := φ) (n := K)
    change 2 ^ K ≤ 2 * acceptCount W φ K
    omega
  · change OracleComp.interpret (m := Id) (languageOracle A) (coinSearchVerify p negProg _) = false
    rw [interpret_coinSearchVerify]
    exact Bool.eq_false_iff.mpr fun htr => hφ ⟨_, htr⟩

/-- **Uniform zero-error upgrade: `SAT ∈ coRP^Q ⇒ SAT ∈ ZPP^Q`.** -/
theorem SAT_mem_ZPPWithPromiseOracle_of_mem_coRPWithPromiseOracle {Q : PromiseProblem β}
    {encQ : β ↪ List Bool} (hSAT : SAT ∈ coRPWithPromiseOracle Q encQ encCNF) :
    SAT ∈ ZPPWithPromiseOracle Q encQ encCNF := by
  rw [ZPPWithPromiseOracle_eq_RPWithPromiseOracle_inter_coRPWithPromiseOracle]
  exact ⟨SAT_mem_RPWithPromiseOracle_of_mem_coRPWithPromiseOracle hSAT, hSAT⟩

/-- **`SAT ∈ coRP^Q ⇒ NP ⊆ ZPP^Q`**: every `NP` problem reduces to `Q` with zero error by a single
polynomial-time oracle program against every language solving `Q`. -/
theorem NP_subset_ZPPWithPromiseOracle_of_SAT_mem_coRPWithPromiseOracle {Q : PromiseProblem β}
    {encQ : β ↪ List Bool} (hSAT : SAT ∈ coRPWithPromiseOracle Q encQ encCNF)
    (enc : α ↪ List Bool) : NP enc ⊆ ZPPWithPromiseOracle Q encQ enc :=
  fun L hL => (CookLevin.SAT_npHard enc L hL).mem_ZPPWithPromiseOracle
    (SAT_mem_ZPPWithPromiseOracle_of_mem_coRPWithPromiseOracle hSAT)

/-- **`SAT ∈ coRP^Q ⇒ coNP ⊆ ZPP^Q`**: by closure of `ZPP^Q` under complement, every `coNP`
problem also reduces to `Q` with zero error. -/
theorem coNP_subset_ZPPWithPromiseOracle_of_SAT_mem_coRPWithPromiseOracle {Q : PromiseProblem β}
    {encQ : β ↪ List Bool} (hSAT : SAT ∈ coRPWithPromiseOracle Q encQ encCNF)
    (enc : α ↪ List Bool) : coNP enc ⊆ ZPPWithPromiseOracle Q encQ enc := fun L hL => by
  have hLc : Lᶜ ∈ ZPPWithPromiseOracle Q encQ enc :=
    NP_subset_ZPPWithPromiseOracle_of_SAT_mem_coRPWithPromiseOracle hSAT enc hL
  simpa only [compl_compl] using compl_mem_ZPPWithPromiseOracle hLc

/-! ### Part 4: Consequences for `RPReducible` and unrelativized `ZPP` -/

/-- If `ofSet SAT` reduces to `Q` via `PromiseProblem.RPReducible`, then every problem in `NP`
lies in `ZPPWithPromiseOracle Q encQ enc` (and hence in `ZPPWithOracle A enc` for every language
`A` solving `Q`; library generalization after [Ko][Ko1982]). -/
theorem PromiseProblem.RPReducible.NP_subset_ZPPWithPromiseOracle {Q : PromiseProblem β}
    {encQ : β ↪ List Bool}
    (hred : PromiseProblem.RPReducible encCNF encQ (PromiseProblem.ofSet SAT) Q)
    (enc : α ↪ List Bool) : NP enc ⊆ ZPPWithPromiseOracle Q encQ enc :=
  NP_subset_ZPPWithPromiseOracle_of_SAT_mem_coRPWithPromiseOracle
    hred.mem_coRPWithPromiseOracle enc

/-- If `ofSet SAT` reduces to `Q` via `PromiseProblem.RPReducible`, then every problem in `coNP`
lies in `ZPPWithPromiseOracle Q encQ enc`. -/
theorem PromiseProblem.RPReducible.coNP_subset_ZPPWithPromiseOracle {Q : PromiseProblem β}
    {encQ : β ↪ List Bool}
    (hred : PromiseProblem.RPReducible encCNF encQ (PromiseProblem.ofSet SAT) Q)
    (enc : α ↪ List Bool) : coNP enc ⊆ ZPPWithPromiseOracle Q encQ enc :=
  coNP_subset_ZPPWithPromiseOracle_of_SAT_mem_coRPWithPromiseOracle
    hred.mem_coRPWithPromiseOracle enc

/-- **Unrelativized zero-error self-reduction (`SAT ∈ coRP ⇒ SAT ∈ ZPP`)** [Ko][Ko1982],
[Arora and Barak][AroraBarak09]: specialize
`SAT_mem_ZPPWithPromiseOracle_of_mem_coRPWithPromiseOracle` to `ofSet ∅` and eliminate the `∅ ∈ ZPP`
oracle via `ZPPWithPromiseOracle_ofSet_eq_ZPPWithOracle` and `ZPPWithOracle_eq_ZPP_of_mem_ZPP`. -/
theorem SAT_mem_ZPP_of_mem_coRP (hSAT : SAT ∈ coRP encCNF) : SAT ∈ ZPP encCNF := by
  have hZPP : SAT ∈ ZPPWithPromiseOracle (PromiseProblem.ofSet (∅ : Set (List Bool)))
      encBits encCNF :=
    SAT_mem_ZPPWithPromiseOracle_of_mem_coRPWithPromiseOracle
      (coRP_subset_coRPWithPromiseOracle _ encBits encCNF hSAT)
  rw [ZPPWithPromiseOracle_ofSet_eq_ZPPWithOracle,
    ZPPWithOracle_eq_ZPP_of_mem_ZPP (P_subset_ZPP empty_mem_P) encCNF] at hZPP
  exact hZPP

/-- **`SAT ∈ coRP ⇒ NP = ZPP`.** -/
theorem NP_eq_ZPP_of_SAT_mem_coRP (hSAT : SAT ∈ coRP encCNF) (enc : α ↪ List Bool) :
    NP enc = ZPP enc :=
  Set.Subset.antisymm
    (fun L hL => (CookLevin.SAT_npHard enc L hL).mem_ZPP (SAT_mem_ZPP_of_mem_coRP hSAT))
    (ZPP_subset_RP.trans RP_subset_NP)

/-- **`SAT ∈ coRP ⇒ coNP = ZPP`.** -/
theorem coNP_eq_ZPP_of_SAT_mem_coRP (hSAT : SAT ∈ coRP encCNF) (enc : α ↪ List Bool) :
    coNP enc = ZPP enc :=
  Set.Subset.antisymm
    (fun L hL => by
      simpa only [compl_compl] using
        compl_mem_ZPP ((NP_eq_ZPP_of_SAT_mem_coRP hSAT enc).subset hL))
    (ZPP_subset_coRP.trans coRP_subset_coNP)

/-- **Zero-error collapse from a one-sided reduction of `SAT` to `PromiseCoRP`**: if `ofSet SAT`
reduces to `Q` via `PromiseProblem.RPReducible` and `Q ∈ PromiseCoRP encQ` (in particular, if
`Q ∈ PromiseP encQ`), then `NP enc = ZPP enc` (strengthening
`Cslib.Complexity.PromiseProblem.NP_subset_coRP_of_forall_rpReducible` from `NP ⊆ coRP` to
`NP = ZPP`). -/
theorem PromiseProblem.NP_eq_ZPP_of_rpReducible_SAT_of_mem_PromiseCoRP {Q : PromiseProblem β}
    {encQ : β ↪ List Bool}
    (hred : PromiseProblem.RPReducible encCNF encQ (PromiseProblem.ofSet SAT) Q)
    (hQ : Q ∈ PromiseCoRP encQ) (enc : α ↪ List Bool) : NP enc = ZPP enc :=
  NP_eq_ZPP_of_SAT_mem_coRP (hred.mem_coRP_of_ofSet hQ) enc

/-- Under the same hypotheses (`RPReducible encCNF encQ (ofSet SAT) Q` and `Q ∈ PromiseCoRP encQ`),
`coNP enc = ZPP enc`. -/
theorem PromiseProblem.coNP_eq_ZPP_of_rpReducible_SAT_of_mem_PromiseCoRP {Q : PromiseProblem β}
    {encQ : β ↪ List Bool}
    (hred : PromiseProblem.RPReducible encCNF encQ (PromiseProblem.ofSet SAT) Q)
    (hQ : Q ∈ PromiseCoRP encQ) (enc : α ↪ List Bool) : coNP enc = ZPP enc :=
  coNP_eq_ZPP_of_SAT_mem_coRP (hred.mem_coRP_of_ofSet hQ) enc

end Cslib.Complexity

