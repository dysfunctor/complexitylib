/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.PCP
public import CslibFrontier.Computability.Complexity.Classes.PCP.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Complexity.Classes.SharpP.Probability
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Adaptive PCP verifiers, logarithmic-query non-adaptive simulation, and proof-oracle embedding

Unlike a non-adaptive `Cslib.Complexity.PCPVerifier`, which determines its entire list of proof
positions from the instance and random string alone, an **adaptive** PCP verifier
(`Cslib.Complexity.AdaptivePCPVerifier`) selects each query position as a function of the instance,
the random string, and the proof bits returned by all earlier queries, and may stop querying early
by returning `none`.

## Relationship to `Cslib.Complexity.PCPPoly`

The library already provides an adaptive proof-oracle model in
`CslibFrontier/Computability/Complexity/Classes/PCP/Oracle.lean` (`Cslib.Complexity.PCPPoly`,
`Cslib.Complexity.Prover.ofProof`) and `ProofLocations.lean`, where a verifier is a
`FunctionOracleComp Unit Bool` that may interleave private coin tosses with arbitrary `List Bool`
oracle queries against an unrestricted oracle `π : List Bool → Bool`.

`AdaptivePCPVerifier` mirrors `PCPVerifier`
(`CslibFrontier/Computability/Complexity/Classes/PCP.lean`) directly: coins are sampled
upfront (`coins : α → ℕ`), proofs are finite `List Bool` strings addressed by binary `ℕ`, queries
and verdicts take `PCPVerdictInput α`, and efficiency is stated with deterministic
`ComputableInPolyTime` certificates. Keeping those exact conventions lets non-adaptive embedding
(`PCPVerifier.toAdaptive`) and the non-adaptive query-tree simulation
(`AdaptivePCPVerifier.toNonAdaptive`) work directly on `PCPVerifier` without translating
deterministic query lists through `ProbOracleComp` and `IsOraclePPTOn`.

The two adaptive models are connected explicitly by `AdaptivePCPVerifier.toOracleComp`, which
samples `V.coins a` uniform coins upfront, runs `V.queryLimit (a, ρ)` adaptive oracle queries with
`encNat`-encoded addresses, and outputs `V.verdict`. Every polynomial-time `AdaptivePCPVerifier`
realizes a strict oracle-PPT verifier (`AdaptivePCPVerifier.PolyTime.isOraclePPTOn_toOracleComp`)
with the exact same acceptance probability (`AdaptivePCPVerifier.acceptProb_toOracleComp`), giving
`AdaptivePCP r q enc ⊆ PCPPoly enc` (`Cslib.Complexity.AdaptivePCP_subset_PCPPoly`). Conversely,
`PCPPoly` allows interleaved coins and arbitrary `List Bool` queries without an upfront-coin
decomposition, so general oracle verifiers remain in
`CslibFrontier/Computability/Complexity/Classes/PCP/Oracle.lean` and
`CslibFrontier/Computability/Complexity/Classes/PCP/ProofLocations.lean`.

## Source-to-Lean mapping

In [Arora and Barak, Chapter 18, Problem §3, p. 379 (PDF p. 395), referenced p. 353
(PDF p. 369)][AroraBarak07],
an adaptive PCP verifier using `r` random bits and `q` adaptive queries is simulated non-adaptively
using the same `r` random bits and at most `2 ^ q - 1` queries by querying every internal node of
the depth-`q` binary query tree upfront (note the 2007 draft omits the `q(n) = O(log n)`
hypothesis needed for polynomial-time simulation and prints `2 ^ q` where the internal nodes of the
depth-`q` binary tree number `2 ^ q - 1`). Here:

* an adaptive verifier maps to `AdaptivePCPVerifier` with bounds `IsAdaptivePCPVerifier` and class
  `AdaptivePCP r q enc` (`c * r n` coins, `d * q n` queries);
* every non-adaptive verifier embeds via `PCPVerifier.toAdaptive`, giving
  `PCP r q enc ⊆ AdaptivePCP r q enc` (`Cslib.Complexity.PCP_subset_AdaptivePCP`);
* for any depth function `depth : α × List Bool → ℕ` (including `V.queryLimit` and constant
  depths), `AdaptivePCPVerifier.toNonAdaptive depth` queries only the reachable, proof-consistent
  binary answer prefixes of length `< depth (a, ρ)` (at most `2 ^ depth (a, ρ) - 1`, and at most
  `2 ^ k - 1` whenever `V` makes at most `k` adaptive queries on all proofs) and replays the
  adaptive path during `verdict` with identical acceptance count
  (`length_queries_toNonAdaptive_le`, `length_queries_toNonAdaptive_le_of_answers_le`,
  `acceptCount_toNonAdaptive_of_length_le`, `acceptCount_toNonAdaptive_queryLimit`). Whenever
  `depth` is polynomial-time in unary and `2 ^ depth` is polynomially bounded—in particular
  whenever `depth (a, ρ) ≤ c * Nat.log 2 (enc a).length + b` (`PolyTime.toNonAdaptive`,
  `PolyTime.toNonAdaptive_of_le_log`)—the simulated non-adaptive verifier is polynomial-time;
* at the class level, for any (not necessarily computable) `q` with
  `q n ≤ c₀ * Nat.log 2 n + b₀`, pruning inside the computable logarithmic envelope yields
  `∃ d, A ∈ PCP r (fun n => 2 ^ (d * q n) - 1) enc`
  (`exists_mem_PCP_two_pow_sub_one_of_mem_AdaptivePCP`), with polynomial-query corollaries
  `exists_mem_PCP_poly_of_mem_AdaptivePCP_of_le_log` and
  `exists_mem_PCP_poly_of_mem_AdaptivePCP_log`; at constant `q`, the `2 ^ (d * q) - 1` factor is
  absorbed into `PCP`'s multiplicative constant, giving
  `AdaptivePCP r (fun _ => q) enc = PCP r (fun _ => q) enc` (`AdaptivePCP_const_eq_PCP`).

For general `(r, q)`, effective-proof-length upper bounds compare `(2 ^ q - 1) * 2 ^ r` for adaptive
verifiers against `2 ^ r * q` for non-adaptive verifiers (see
`CslibFrontier/Computability/Complexity/Classes/PCP/ProofLocations.lean`,
[Goldreich, draft of April 2007, Exercise 9.15][Goldreich2007DraftR5]).

## Main definitions

* `Cslib.Complexity.AdaptivePCPVerifier`, with `AdaptivePCPVerifier.runAnswers`,
  `AdaptivePCPVerifier.answers`, `AdaptivePCPVerifier.accepts`, `AdaptivePCPVerifier.acceptCount`,
  and `AdaptivePCPVerifier.PolyTime`.
* `Cslib.Complexity.IsAdaptivePCPVerifier`, `Cslib.Complexity.AdaptivePCP`.
* `Cslib.Complexity.PCPVerifier.toAdaptive`: embedding a non-adaptive verifier into the adaptive
  model.
* `Cslib.Complexity.AdaptivePCPVerifier.toNonAdaptive`: dynamic-depth non-adaptive query-tree
  simulation of an adaptive verifier.
* `Cslib.Complexity.AdaptivePCPVerifier.toOracleComp`: embedding an adaptive verifier into the
  `FunctionOracleComp Unit Bool` proof-oracle model of
  `CslibFrontier/Computability/Complexity/Classes/PCP/Oracle.lean`.

## Main results

* `Cslib.Complexity.PCP_subset_AdaptivePCP`: `PCP r q enc ⊆ AdaptivePCP r q enc` for all `r, q`.
* `Cslib.Complexity.AdaptivePCPVerifier.PolyTime.toNonAdaptive`,
  `Cslib.Complexity.AdaptivePCPVerifier.PolyTime.toNonAdaptive_of_le_log`,
  `Cslib.Complexity.AdaptivePCPVerifier.acceptCount_toNonAdaptive_queryLimit`,
  `Cslib.Complexity.IsAdaptivePCPVerifier.toNonAdaptive`: verifier-level non-adaptive simulation
  for `q(n) = O(log n)` adaptive verifiers with `2 ^ depth - 1` queries and identical acceptance
  count.
* `Cslib.Complexity.exists_mem_PCP_two_pow_sub_one_of_mem_AdaptivePCP`,
  `Cslib.Complexity.exists_mem_PCP_poly_of_mem_AdaptivePCP_of_le_log`,
  `Cslib.Complexity.exists_mem_PCP_poly_of_mem_AdaptivePCP_log`,
  `Cslib.Complexity.AdaptivePCP_const_eq_PCP`: class-level adaptive-to-non-adaptive simulations
  for `q(n) = O(log n)` and constant `q` [AroraBarak07, Ch. 18, Problem §3].
* `Cslib.Complexity.AdaptivePCPVerifier.acceptProb_toOracleComp`,
  `Cslib.Complexity.AdaptivePCPVerifier.PolyTime.isOraclePPTOn_toOracleComp`,
  `Cslib.Complexity.AdaptivePCP_subset_PCPPoly`: exact bridge from `AdaptivePCP` into `PCPPoly`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach* (2007 draft),
  Chapter 18, Problem §3, p. 379 (PDF p. 395), referenced p. 353 (PDF p. 369)][AroraBarak07]
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, draft of April 2007,
  Exercise 9.15][Goldreich2007DraftR5]
-/

public section

namespace Cslib.Complexity

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-- An adaptive verifier of probabilistically checkable proofs for instances of type `α`: each
proof position queried may depend on the instance, the random string, and the proof bits read by
earlier queries, and the verifier may stop querying early by returning `none`. -/
structure AdaptivePCPVerifier (α : Type*) where
  /-- The number of random bits used on an instance. -/
  coins : α → ℕ
  /-- A cap on the number of adaptive query steps executed on an instance and random string. -/
  queryLimit : α × List Bool → ℕ
  /-- The next proof position to query, or `none` to stop querying and proceed to `verdict`, given
  the instance, random string, and proof bits read so far. -/
  nextQuery : PCPVerdictInput α → Option ℕ
  /-- The verdict on the instance, random string, and the proof bits collected across all queries
  made. -/
  verdict : PCPVerdictInput α → Bool

namespace AdaptivePCPVerifier

section Semantics

variable {α : Type*}

/-- Execute up to `k` adaptive query steps on instance `a`, proof `π`, and random string `ρ`,
returning the list of proof bits read so far. Once `nextQuery` returns `none`, further steps leave
the collected answers unchanged. -/
def runAnswers (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 =>
    let prev := V.runAnswers a π ρ k
    if prev.length = k then
      match V.nextQuery ⟨a, ρ, prev⟩ with
      | none => prev
      | some pos => prev ++ [π.getD pos false]
    else
      prev

/-- Zero query steps return no proof bits. -/
@[simp, scoped grind =]
theorem runAnswers_zero (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool) :
    V.runAnswers a π ρ 0 = [] := by rfl

/-- Unfolding one step of `runAnswers`. -/
theorem runAnswers_succ (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool) (k : ℕ) :
    V.runAnswers a π ρ (k + 1) =
      let prev := V.runAnswers a π ρ k
      if prev.length = k then
        match V.nextQuery ⟨a, ρ, prev⟩ with
        | none => prev
        | some pos => prev ++ [π.getD pos false]
      else
        prev := by rfl

/-- Executing `k` adaptive steps reads at most `k` proof bits. -/
theorem length_runAnswers_le (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool) (k : ℕ) :
    (V.runAnswers a π ρ k).length ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [runAnswers_succ]
    dsimp only
    split_ifs with hlen
    · cases V.nextQuery ⟨a, ρ, V.runAnswers a π ρ k⟩ <;> simp [hlen]
    · omega

scoped grind_pattern length_runAnswers_le => (V.runAnswers a π ρ k).length

private theorem length_runAnswers_mono (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool)
    {k m : ℕ} (h : k ≤ m) :
    (V.runAnswers a π ρ k).length ≤ (V.runAnswers a π ρ m).length := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    rw [runAnswers_succ]
    dsimp only
    split_ifs with hlen
    · cases V.nextQuery ⟨a, ρ, V.runAnswers a π ρ m⟩ <;> simp
    · exact le_rfl

private theorem runAnswers_eq_of_length_lt (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool)
    {k m : ℕ} (hlt : (V.runAnswers a π ρ k).length < k) (hkm : k ≤ m) :
    V.runAnswers a π ρ m = V.runAnswers a π ρ k := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    rw [runAnswers_succ, ih]
    have hne : (V.runAnswers a π ρ k).length ≠ m := by omega
    simp [hne]

private theorem take_runAnswers (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool)
    {k j : ℕ} (hj : j ≤ k) :
    (V.runAnswers a π ρ k).take j = V.runAnswers a π ρ j := by
  induction k, hj using Nat.le_induction with
  | base => exact List.take_of_length_le (V.length_runAnswers_le a π ρ j)
  | succ k hj ih =>
    rw [runAnswers_succ]
    dsimp only
    split_ifs with hlen
    · cases V.nextQuery ⟨a, ρ, V.runAnswers a π ρ k⟩ with
      | none => exact ih
      | some pos =>
        rw [List.take_append_of_le_length (by omega)]
        exact ih
    · exact ih

private theorem runAnswers_eq_of_length_le (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool)
    {d m : ℕ} (hle : (V.runAnswers a π ρ m).length ≤ d) :
    V.runAnswers a π ρ m = V.runAnswers a π ρ (min d m) := by
  by_cases hdm : m ≤ d
  · rw [Nat.min_eq_right hdm]
  · rw [Nat.min_eq_left (Nat.le_of_not_ge hdm)]
    rcases Nat.lt_or_eq_of_le (V.length_runAnswers_le a π ρ d) with hlt | heq
    · exact V.runAnswers_eq_of_length_lt a π ρ hlt (Nat.le_of_not_ge hdm)
    · cases hq : V.nextQuery ⟨a, ρ, V.runAnswers a π ρ d⟩ with
      | none =>
        have hstep : V.runAnswers a π ρ (d + 1) = V.runAnswers a π ρ d := by
          simp [runAnswers_succ, heq, hq]
        have hlt' : (V.runAnswers a π ρ (d + 1)).length < d + 1 := by
          rw [hstep, heq]
          exact Nat.lt_succ_self d
        rw [V.runAnswers_eq_of_length_lt a π ρ hlt' (Nat.succ_le_of_lt (Nat.lt_of_not_ge hdm)),
          hstep]
      | some pos =>
        have hstep_len : (V.runAnswers a π ρ (d + 1)).length = d + 1 := by
          simp [runAnswers_succ, heq, hq]
        have hmono : (V.runAnswers a π ρ (d + 1)).length ≤ (V.runAnswers a π ρ m).length :=
          V.length_runAnswers_mono a π ρ (Nat.succ_le_of_lt (Nat.lt_of_not_ge hdm))
        omega

/-- The list of proof bits queried by `V` on instance `a`, proof `π`, and random string `ρ`. -/
def answers (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool) : List Bool :=
  V.runAnswers a π ρ (V.queryLimit (a, ρ))

/-- Unfolding `AdaptivePCPVerifier.answers` to `runAnswers` at `V.queryLimit`. -/
theorem answers_eq (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool) :
    V.answers a π ρ = V.runAnswers a π ρ (V.queryLimit (a, ρ)) := by rfl

/-- The verdict of `V` on instance `a`, proof `π`, and random string `ρ`. -/
def accepts (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool) : Bool :=
  V.verdict ⟨a, ρ, V.answers a π ρ⟩

/-- Unfolding `AdaptivePCPVerifier.accepts` to `V.verdict` on `V.answers`. -/
theorem accepts_eq (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool) :
    V.accepts a π ρ = V.verdict ⟨a, ρ, V.answers a π ρ⟩ := by rfl

/-- The number of random strings of length `V.coins a` on which `V` accepts `(a, π)`. -/
def acceptCount (V : AdaptivePCPVerifier α) (a : α) (π : List Bool) : ℕ :=
  Cslib.Complexity.acceptCount (fun p : Unit × List Bool => V.accepts a π p.2) () (V.coins a)

/-- Unfolding `AdaptivePCPVerifier.acceptCount` to `Cslib.Complexity.acceptCount`. -/
theorem acceptCount_eq (V : AdaptivePCPVerifier α) (a : α) (π : List Bool) :
    V.acceptCount a π =
      Cslib.Complexity.acceptCount (fun p : Unit × List Bool => V.accepts a π p.2) ()
        (V.coins a) := by rfl

/-- At most all `2 ^ V.coins a` random strings are accepted. -/
theorem acceptCount_le_two_pow (V : AdaptivePCPVerifier α) (a : α) (π : List Bool) :
    V.acceptCount a π ≤ 2 ^ V.coins a :=
  Cslib.Complexity.acceptCount_le_two_pow

scoped grind_pattern acceptCount_le_two_pow => V.acceptCount a π

end Semantics

section PolyTime

variable {α : Type}

/-- An adaptive PCP verifier is polynomial-time with respect to `enc` when its coin count (unary),
step limit (unary), next-query function (optional binary address), and verdict are computable in
polynomial time. -/
structure PolyTime (enc : α ↪ List Bool) (V : AdaptivePCPVerifier α) : Prop where
  /-- The number of random bits is computable in polynomial time, in unary. -/
  coins : ComputableInPolyTime V.coins enc encUnary
  /-- The query step limit is computable in polynomial time, in unary. -/
  queryLimit : ComputableInPolyTime V.queryLimit (encProd enc encBits) encUnary
  /-- The next queried proof position (or `none` to stop) is computable in polynomial time, in
  binary. -/
  nextQuery : ComputableInPolyTime V.nextQuery (encPCPVerdictInput enc) (encSilentOption encNat)
  /-- The verdict is computable in polynomial time. -/
  verdict : ComputableInPolyTime V.verdict (encPCPVerdictInput enc) encBool

/-- Every polynomial-time adaptive PCP verifier uses at most polynomially many random bits in the
encoded instance length. -/
theorem PolyTime.exists_coins_le_poly {enc : α ↪ List Bool} {V : AdaptivePCPVerifier α}
    (hV : V.PolyTime enc) : ∃ c d : ℕ, ∀ a, V.coins a ≤ c * ((enc a).length + 1) ^ d := by
  simpa only [encUnary_apply, List.length_replicate] using hV.coins.polyBounded_length.exists_le

end PolyTime

end AdaptivePCPVerifier

section AdaptiveSpec

variable {α : Type*}

/-- `V` is an adaptive PCP verifier for `A` using at most `r n` random bits and at most `q n`
queries on instances of encoded length `n`. -/
structure IsAdaptivePCPVerifier (enc : α ↪ List Bool) (r q : ℕ → ℕ)
    (V : AdaptivePCPVerifier α) (A : Set α) : Prop where
  /-- At most `r n` random bits on an instance whose encoding has length `n`. -/
  coins_le : ∀ a, V.coins a ≤ r (enc a).length
  /-- At most `q n` queries on an instance whose encoding has length `n`, for every proof and every
  valid random string. -/
  length_answers_le :
    ∀ a (π ρ : List Bool), ρ.length = V.coins a → (V.answers a π ρ).length ≤ q (enc a).length
  /-- Completeness: every member of `A` has a proof accepted for every random string. -/
  complete :
    ∀ a ∈ A, ∃ π : List Bool, ∀ ρ : List Bool, ρ.length = V.coins a → V.accepts a π ρ = true
  /-- Soundness: on a non-member, every proof is accepted for at most half of the random
  strings. -/
  sound : ∀ a ∉ A, ∀ π : List Bool, 2 * V.acceptCount a π ≤ 2 ^ V.coins a

variable {enc : α ↪ List Bool}

/-- Weakening the randomness bound preserves `IsAdaptivePCPVerifier`. -/
theorem IsAdaptivePCPVerifier.mono_randomness {r r' q : ℕ → ℕ} {V : AdaptivePCPVerifier α}
    {A : Set α} (hr : ∀ n, r n ≤ r' n) (h : IsAdaptivePCPVerifier enc r q V A) :
    IsAdaptivePCPVerifier enc r' q V A :=
  { h with coins_le a := (h.coins_le a).trans (hr _) }

/-- Weakening the query bound preserves `IsAdaptivePCPVerifier`. -/
theorem IsAdaptivePCPVerifier.mono_queries {r q q' : ℕ → ℕ} {V : AdaptivePCPVerifier α} {A : Set α}
    (hq : ∀ n, q n ≤ q' n) (h : IsAdaptivePCPVerifier enc r q V A) :
    IsAdaptivePCPVerifier enc r q' V A :=
  { h with length_answers_le a π ρ hρ := (h.length_answers_le a π ρ hρ).trans (hq _) }

end AdaptiveSpec

section AdaptiveClass

variable {α : Type}

/-- The adaptive class `AdaptivePCP(r, q)` with respect to the encoding `enc` of instances: the
problems with a polynomial-time adaptive verifier using `O(r n)` random bits and `O(q n)` queries
on instances whose encoding has length `n`. -/
def AdaptivePCP (r q : ℕ → ℕ) (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (V : AdaptivePCPVerifier α) (c d : ℕ), V.PolyTime enc ∧
    IsAdaptivePCPVerifier enc (fun n => c * r n) (fun n => d * q n) V A}

variable {enc : α ↪ List Bool}

/-- Characterization of membership in `AdaptivePCP r q enc`. -/
theorem mem_AdaptivePCP {r q : ℕ → ℕ} {A : Set α} : A ∈ AdaptivePCP r q enc ↔
    ∃ (V : AdaptivePCPVerifier α) (c d : ℕ), V.PolyTime enc ∧
      IsAdaptivePCPVerifier enc (fun n => c * r n) (fun n => d * q n) V A :=
  Iff.rfl

/-- More randomness gives a larger adaptive PCP class. -/
theorem AdaptivePCP_mono_randomness {r r' q : ℕ → ℕ} (hr : ∀ n, r n ≤ r' n) :
    AdaptivePCP r q enc ⊆ AdaptivePCP r' q enc :=
  fun _ ⟨V, c, d, hV, h⟩ => ⟨V, c, d, hV, h.mono_randomness fun n => Nat.mul_le_mul_left c (hr n)⟩

/-- More queries give a larger adaptive PCP class. -/
theorem AdaptivePCP_mono_queries {r q q' : ℕ → ℕ} (hq : ∀ n, q n ≤ q' n) :
    AdaptivePCP r q enc ⊆ AdaptivePCP r q' enc :=
  fun _ ⟨V, c, d, hV, h⟩ => ⟨V, c, d, hV, h.mono_queries fun n => Nat.mul_le_mul_left d (hq n)⟩

end AdaptiveClass

/-! ### Embedding non-adaptive verifiers into adaptive verifiers -/

namespace PCPVerifier

section ToAdaptive

variable {α : Type*}

/-- View a non-adaptive PCP verifier as an adaptive PCP verifier that asks its precomputed queries
in order. -/
def toAdaptive (V : PCPVerifier α) : AdaptivePCPVerifier α where
  coins := V.coins
  queryLimit p := (V.queries p).length
  nextQuery x := (V.queries (x.input, x.random))[x.answers.length]?
  verdict := V.verdict

/-- `V.toAdaptive` uses the same coin count as `V`. -/
@[simp, scoped grind =]
theorem coins_toAdaptive (V : PCPVerifier α) (a : α) : V.toAdaptive.coins a = V.coins a := by rfl

/-- `V.toAdaptive` executes `(V.queries p).length` query steps. -/
@[simp, scoped grind =]
theorem queryLimit_toAdaptive (V : PCPVerifier α) (p : α × List Bool) :
    V.toAdaptive.queryLimit p = (V.queries p).length := by rfl

/-- `V.toAdaptive` asks for the next entry of `V.queries`. -/
@[simp, scoped grind =]
theorem nextQuery_toAdaptive (V : PCPVerifier α) (x : PCPVerdictInput α) :
    V.toAdaptive.nextQuery x = (V.queries (x.input, x.random))[x.answers.length]? := by rfl

/-- `V.toAdaptive` applies the same verdict function as `V`. -/
@[simp, scoped grind =]
theorem verdict_toAdaptive (V : PCPVerifier α) (x : PCPVerdictInput α) :
    V.toAdaptive.verdict x = V.verdict x := by rfl

private theorem runAnswers_toAdaptive (V : PCPVerifier α) (a : α) (π ρ : List Bool) (k : ℕ) :
    V.toAdaptive.runAnswers a π ρ k = answers π ((V.queries (a, ρ)).take k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [AdaptivePCPVerifier.runAnswers_succ, ih]
    by_cases hk : k < (V.queries (a, ρ)).length
    · have hlen : (answers π ((V.queries (a, ρ)).take k)).length = k := by simp [Nat.le_of_lt hk]
      simp only [hlen, ↓reduceIte, nextQuery_toAdaptive, List.getElem?_eq_getElem hk]
      rw [List.take_succ_eq_append_getElem hk, answers_append, answers_cons, answers_nil]
    · have hle : (V.queries (a, ρ)).length ≤ k := Nat.le_of_not_lt hk
      rw [List.take_of_length_le hle, List.take_of_length_le (hle.trans (Nat.le_succ k))]
      dsimp only
      split_ifs with hlen
      · simp [nextQuery_toAdaptive]
      · rfl

/-- `V.toAdaptive` reads the exact same answer list as `V`. -/
@[simp, scoped grind =]
theorem answers_toAdaptive (V : PCPVerifier α) (a : α) (π ρ : List Bool) :
    V.toAdaptive.answers a π ρ = answers π (V.queries (a, ρ)) := by
  rw [AdaptivePCPVerifier.answers, queryLimit_toAdaptive, V.runAnswers_toAdaptive, List.take_length]

/-- `V.toAdaptive` accepts the exact same `(a, π, ρ)` triples as `V`. -/
@[simp, scoped grind =]
theorem accepts_toAdaptive (V : PCPVerifier α) (a : α) (π ρ : List Bool) :
    V.toAdaptive.accepts a π ρ = V.accepts a π ρ := by
  simp [AdaptivePCPVerifier.accepts, PCPVerifier.accepts]

/-- `V.toAdaptive` has the exact same acceptance count as `V`. -/
@[simp, scoped grind =]
theorem acceptCount_toAdaptive (V : PCPVerifier α) (a : α) (π : List Bool) :
    V.toAdaptive.acceptCount a π = V.acceptCount a π := by
  rw [AdaptivePCPVerifier.acceptCount_eq]
  unfold PCPVerifier.acceptCount
  exact Cslib.Complexity.acceptCount_congr (fun _ => V.accepts_toAdaptive a π _) _

end ToAdaptive

/-- Embedding a polynomial-time non-adaptive verifier yields a polynomial-time adaptive verifier. -/
theorem PolyTime.toAdaptive {α : Type} {enc : α ↪ List Bool} {V : PCPVerifier α}
    (hV : V.PolyTime enc) : V.toAdaptive.PolyTime enc := by
  have _ := hV.queries
  exact ⟨hV.coins, by polytime [PCPVerifier.toAdaptive], by polytime [PCPVerifier.toAdaptive],
    hV.verdict⟩

end PCPVerifier

/-- Every non-adaptive PCP verifier specification transfers verbatim to `V.toAdaptive`. -/
theorem IsPCPVerifier.toAdaptive {α : Type*} {enc : α ↪ List Bool} {r q : ℕ → ℕ}
    {V : PCPVerifier α} {A : Set α} (h : IsPCPVerifier enc r q V A) :
    IsAdaptivePCPVerifier enc r q V.toAdaptive A where
  coins_le := h.coins_le
  length_answers_le a π ρ hρ := by simpa using h.length_queries_le a ρ hρ
  complete a ha := by simpa using h.complete a ha
  sound a ha π := by simpa using h.sound a ha π

/-- Every non-adaptive PCP language is an adaptive PCP language with the same randomness and query
bounds. -/
theorem PCP_subset_AdaptivePCP {α : Type} {enc : α ↪ List Bool} (r q : ℕ → ℕ) :
    PCP r q enc ⊆ AdaptivePCP r q enc :=
  fun _ ⟨V, c, d, hV, h⟩ => ⟨V.toAdaptive, c, d, hV.toAdaptive, h.toAdaptive⟩

/-! ### Simulating adaptive verifiers non-adaptively -/

namespace AdaptivePCPVerifier

private def queryTreePrefixes (d : ℕ) : List (List Bool) :=
  (List.range d).flatMap BitString.enumList

private theorem length_queryTreePrefixes (d : ℕ) : (queryTreePrefixes d).length = 2 ^ d - 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [queryTreePrefixes, List.range_succ, List.flatMap_append, List.length_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, BitString.length_enumList] at ih ⊢
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [ih, pow_succ]
    omega

private theorem mem_queryTreePrefixes {d : ℕ} {u : List Bool} :
    u ∈ queryTreePrefixes d ↔ u.length < d := by
  simp [queryTreePrefixes, BitString.mem_enumList]

private theorem length_filter_lt_queryTreePrefixes (d k : ℕ) :
    ((queryTreePrefixes d).filter fun u => decide (u.length < k)).length = 2 ^ min d k - 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hsplit : queryTreePrefixes (d + 1) = queryTreePrefixes d ++ BitString.enumList d := by
      simp [queryTreePrefixes, List.range_succ]
    rw [hsplit, List.filter_append, List.length_append, ih]
    by_cases hdk : d < k
    · rw [List.filter_eq_self.mpr fun u hu =>
          decide_eq_true ((BitString.mem_enumList.mp hu).trans_lt hdk),
        BitString.length_enumList, Nat.min_eq_left hdk, Nat.min_eq_left (Nat.le_of_lt hdk),
        pow_succ]
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      omega
    · rw [List.filter_eq_nil_iff.mpr fun u hu => by
          rw [BitString.mem_enumList.mp hu]
          simpa only [decide_eq_true_eq] using hdk]
      simp [Nat.min_eq_right (Nat.le_of_not_lt hdk),
        Nat.min_eq_right (Nat.le_succ_of_le (Nat.le_of_not_lt hdk))]

section ToNonAdaptive

variable {α : Type*}

private def isReachablePrefix (V : AdaptivePCPVerifier α) (a : α) (ρ u : List Bool) : Bool :=
  decide (u.length < V.queryLimit (a, ρ)) &&
  (V.nextQuery ⟨a, ρ, u⟩).isSome &&
  (List.range u.length).all fun j =>
    let qj := V.nextQuery ⟨a, ρ, u.take j⟩
    qj.isSome &&
    (List.range u.length).all fun i =>
      !decide (qj = V.nextQuery ⟨a, ρ, u.take i⟩) || decide (u.getD j false = u.getD i false)

private def reachableQueryPrefixes (V : AdaptivePCPVerifier α) (d : ℕ) (a : α) (ρ : List Bool) :
    List (List Bool) :=
  (queryTreePrefixes d).filter (V.isReachablePrefix a ρ)

private theorem isReachablePrefix_runAnswers (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool)
    {k : ℕ} (hlen : (V.runAnswers a π ρ k).length = k) (hlim : k < V.queryLimit (a, ρ))
    (hnext : (V.nextQuery ⟨a, ρ, V.runAnswers a π ρ k⟩).isSome) :
    V.isReachablePrefix a ρ (V.runAnswers a π ρ k) = true := by
  set u := V.runAnswers a π ρ k
  have hstep : ∀ j < k, ∃ pos,
      V.nextQuery ⟨a, ρ, u.take j⟩ = some pos ∧ u.getD j false = π.getD pos false := by
    intro j hj
    have htake_j : u.take j = V.runAnswers a π ρ j := V.take_runAnswers a π ρ (Nat.le_of_lt hj)
    have htake_s : u.take (j + 1) = V.runAnswers a π ρ (j + 1) := V.take_runAnswers a π ρ hj
    have hlen_j : (V.runAnswers a π ρ j).length = j := by
      rw [← htake_j, List.length_take_of_le (by omega)]
    have hlen_s : (V.runAnswers a π ρ (j + 1)).length = j + 1 := by
      rw [← htake_s, List.length_take_of_le (by omega)]
    rw [runAnswers_succ] at hlen_s
    dsimp only at hlen_s
    cases hq : V.nextQuery ⟨a, ρ, V.runAnswers a π ρ j⟩ with
    | none => simp [hq, hlen_j] at hlen_s
    | some pos =>
      refine ⟨pos, by rwa [htake_j], ?_⟩
      rw [List.getD_eq_getElem?_getD, (List.getElem?_take_of_lt (Nat.lt_succ_self j)).symm,
        htake_s, runAnswers_succ]
      simp [hlen_j, hq]
  simp only [isReachablePrefix, hlen, hlim, hnext, decide_true, Bool.and_self, Bool.true_and,
    List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  intro j hj
  obtain ⟨posj, hqj, hbj⟩ := hstep j hj
  refine ⟨by simp [hqj], fun i hi => ?_⟩
  obtain ⟨posi, hqi, hbi⟩ := hstep i hi
  by_cases heq : V.nextQuery ⟨a, ρ, u.take j⟩ = V.nextQuery ⟨a, ρ, u.take i⟩
  · right
    rw [hqj, hqi, Option.some.injEq] at heq
    rw [hbj, hbi, heq]
  · exact Or.inl heq

private theorem exists_proof_length_lt_answers_of_isReachablePrefix (V : AdaptivePCPVerifier α)
    {a : α} {ρ u : List Bool} (hreach : V.isReachablePrefix a ρ u = true) :
    ∃ π : List Bool, u.length < (V.answers a π ρ).length := by
  simp only [isReachablePrefix, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hreach
  rcases hreach with ⟨⟨hlim, hlast⟩, hall⟩
  let qPos : ℕ → ℕ := fun j => (V.nextQuery ⟨a, ρ, u.take j⟩).getD 0
  have hsome : ∀ m < u.length, V.nextQuery ⟨a, ρ, u.take m⟩ = some (qPos m) := fun m hm => by
    cases hq : V.nextQuery ⟨a, ρ, u.take m⟩ with
    | none => have := (hall m hm).1; simp [hq] at this
    | some p => simp [qPos, hq]
  let N : ℕ := ((List.range u.length).map qPos).foldl max 0 + 1
  let π : List Bool := (List.range N).map fun pos =>
    match (List.range u.length).find? (fun j => decide (qPos j = pos)) with
    | some j => u.getD j false
    | none => false
  have hbit : ∀ j < u.length, π.getD (qPos j) false = u.getD j false := by
    intro j hj
    have hlt : qPos j < N := Nat.lt_succ_of_le <|
      List.mem_le_foldl_max (List.mem_map_of_mem (List.mem_range.mpr hj))
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [π, hlt]), Option.getD_some]
    simp only [π, List.getElem_map, List.getElem_range]
    cases hf : (List.range u.length).find? (fun i => decide (qPos i = qPos j)) with
    | none =>
      exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp hf j (List.mem_range.mpr hj))
    | some i =>
      have hi : i < u.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hqi_b := List.find?_some hf
      have hqi_eq : qPos i = qPos j := of_decide_eq_true hqi_b
      have hopt : V.nextQuery ⟨a, ρ, u.take j⟩ = V.nextQuery ⟨a, ρ, u.take i⟩ := by
        rw [hsome j hj, hsome i hi, hqi_eq]
      exact ((hall j hj).2 i hi).resolve_left (not_not.mpr hopt) |>.symm
  have hrun : ∀ k ≤ u.length, V.runAnswers a π ρ k = u.take k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [runAnswers_succ, ih (Nat.le_of_lt hk)]
      simp only [List.length_take_of_le (Nat.le_of_lt hk), ↓reduceIte, hsome k hk, hbit k hk]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
        ← List.take_succ_eq_append_getElem hk]
  refine ⟨π, ?_⟩
  have hstep_len : (V.runAnswers a π ρ (u.length + 1)).length = u.length + 1 := by
    rw [runAnswers_succ, hrun u.length le_rfl, List.take_length]
    cases hq : V.nextQuery ⟨a, ρ, u⟩ with
    | none => simp [hq] at hlast
    | some pos => simp [hq]
  rw [answers]
  exact Nat.lt_of_lt_of_le (hstep_len ▸ Nat.lt_succ_self u.length)
    (V.length_runAnswers_mono a π ρ hlim)

private def traceAnswers (V : AdaptivePCPVerifier α) (d : ℕ) (a : α) (ρ ans : List Bool) :
    ℕ → List Bool
  | 0 => []
  | k + 1 =>
    let prev := V.traceAnswers d a ρ ans k
    if decide (prev.length = k) && decide (k < V.queryLimit (a, ρ)) &&
        (V.nextQuery ⟨a, ρ, prev⟩).isSome then
      prev ++ [ans.getD ((V.reachableQueryPrefixes d a ρ).idxOf prev) false]
    else
      prev

private def traceAnswersStep (V : AdaptivePCPVerifier α)
    (p : PCPVerdictInput α × List (List Bool)) (st : ℕ × List Bool) : ℕ × List Bool :=
  (st.1 + 1,
    if decide (st.2.length = st.1) && decide (st.1 < V.queryLimit (p.1.input, p.1.random)) &&
        (V.nextQuery ⟨p.1.input, p.1.random, st.2⟩).isSome then
      st.2 ++ [p.1.answers.getD (p.2.idxOf st.2) false]
    else
      st.2)

private theorem iterate_traceAnswersStep (V : AdaptivePCPVerifier α) (d : ℕ)
    (x : PCPVerdictInput α) (k : ℕ) :
    (V.traceAnswersStep (x, V.reachableQueryPrefixes d x.input x.random))^[k] (0, []) =
      (k, V.traceAnswers d x.input x.random x.answers k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

/-- Simulate an adaptive PCP verifier non-adaptively up to a computed query depth `depth (a, ρ)`
by querying the reachable, proof-consistent nodes of its depth-`depth (a, ρ)` binary query tree
upfront (at most `2 ^ depth (a, ρ) - 1`, and at most `2 ^ k - 1` whenever `V` makes at most `k`
adaptive queries across all proofs) and tracing the adaptive path during `verdict`. -/
def toNonAdaptive (V : AdaptivePCPVerifier α) (depth : α × List Bool → ℕ) : PCPVerifier α where
  coins := V.coins
  queries p :=
    (V.reachableQueryPrefixes (depth p) p.1 p.2).map fun u => (V.nextQuery ⟨p.1, p.2, u⟩).getD 0
  verdict x :=
    let d := depth (x.input, x.random)
    V.verdict ⟨x.input, x.random, V.traceAnswers d x.input x.random x.answers d⟩

/-- The non-adaptive tree simulation preserves the coin count. -/
@[simp, scoped grind =]
theorem coins_toNonAdaptive (V : AdaptivePCPVerifier α) (depth : α × List Bool → ℕ) (a : α) :
    (V.toNonAdaptive depth).coins a = V.coins a := by rfl

/-- The non-adaptive tree simulation of depth `depth p` issues at most `2 ^ depth p - 1` queries. -/
theorem length_queries_toNonAdaptive_le (V : AdaptivePCPVerifier α) (depth : α × List Bool → ℕ)
    (p : α × List Bool) :
    ((V.toNonAdaptive depth).queries p).length ≤ 2 ^ depth p - 1 := by
  simpa only [toNonAdaptive, reachableQueryPrefixes, List.length_map,
    ← length_queryTreePrefixes (depth p)] using
    List.length_filter_le (V.isReachablePrefix p.1 p.2) (queryTreePrefixes (depth p))

/-- Whenever `V` makes at most `k` adaptive queries on `(a, ρ)` across all finite proofs `π`, the
pruned non-adaptive simulation `V.toNonAdaptive depth` issues at most `2 ^ k - 1` queries, even if
`depth (a, ρ) > k`. -/
theorem length_queries_toNonAdaptive_le_of_answers_le (V : AdaptivePCPVerifier α)
    (depth : α × List Bool → ℕ) (a : α) (ρ : List Bool) {k : ℕ}
    (hk : ∀ π : List Bool, (V.answers a π ρ).length ≤ k) :
    ((V.toNonAdaptive depth).queries (a, ρ)).length ≤ 2 ^ k - 1 := by
  have himp : ∀ u ∈ queryTreePrefixes (depth (a, ρ)),
      V.isReachablePrefix a ρ u = true → decide (u.length < k) = true := by
    intro u _ hu
    obtain ⟨π, hπ⟩ := V.exists_proof_length_lt_answers_of_isReachablePrefix hu
    exact decide_eq_true (lt_of_lt_of_le hπ (hk π))
  have hle : (V.reachableQueryPrefixes (depth (a, ρ)) a ρ).length ≤
      ((queryTreePrefixes (depth (a, ρ))).filter fun u => decide (u.length < k)).length := by
    simpa only [reachableQueryPrefixes, List.countP_eq_length_filter] using
      List.countP_mono_left himp
  simpa only [toNonAdaptive, List.length_map] using
    hle.trans <| (length_filter_lt_queryTreePrefixes (depth (a, ρ)) k).le.trans <|
      Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.min_le_right _ _)) 1

private theorem traceAnswers_answers_toNonAdaptive (V : AdaptivePCPVerifier α)
    (depth : α × List Bool → ℕ) (a : α) (π ρ : List Bool) {k : ℕ} (hk : k ≤ depth (a, ρ)) :
    V.traceAnswers (depth (a, ρ)) a ρ
        (PCPVerifier.answers π ((V.toNonAdaptive depth).queries (a, ρ))) k =
      V.runAnswers a π ρ (min k (V.queryLimit (a, ρ))) := by
  induction k with
  | zero => simp [traceAnswers]
  | succ k ih =>
    have hkd : k < depth (a, ρ) := Nat.lt_of_succ_le hk
    rw [traceAnswers, ih (Nat.le_of_lt hkd)]
    by_cases hlim : k < V.queryLimit (a, ρ)
    · have hmink : min k (V.queryLimit (a, ρ)) = k := Nat.min_eq_left (Nat.le_of_lt hlim)
      have hminS : min (k + 1) (V.queryLimit (a, ρ)) = k + 1 := Nat.min_eq_left hlim
      rw [hmink, hminS, runAnswers_succ]
      by_cases hlen : (V.runAnswers a π ρ k).length = k
      · cases hq : V.nextQuery ⟨a, ρ, V.runAnswers a π ρ k⟩ with
        | none => simp [hlen, hlim, hq]
        | some pos =>
          have hmem : V.runAnswers a π ρ k ∈ V.reachableQueryPrefixes (depth (a, ρ)) a ρ :=
            List.mem_filter.mpr ⟨mem_queryTreePrefixes.mpr (by omega),
              V.isReachablePrefix_runAnswers a π ρ hlen hlim (by simp [hq])⟩
          have hidx_lt : (V.reachableQueryPrefixes (depth (a, ρ)) a ρ).idxOf
              (V.runAnswers a π ρ k) < (V.reachableQueryPrefixes (depth (a, ρ)) a ρ).length :=
            List.idxOf_lt_length_iff.mpr hmem
          have hget := List.getElem_idxOf hidx_lt
          have hq_len : (V.reachableQueryPrefixes (depth (a, ρ)) a ρ).idxOf
              (V.runAnswers a π ρ k) < ((V.toNonAdaptive depth).queries (a, ρ)).length := by
            simpa [toNonAdaptive] using hidx_lt
          have hans :
              (PCPVerifier.answers π ((V.toNonAdaptive depth).queries (a, ρ))).getD
                  ((V.reachableQueryPrefixes (depth (a, ρ)) a ρ).idxOf (V.runAnswers a π ρ k))
                  false =
                π.getD pos false := by
            rw [PCPVerifier.getD_answers π _ hq_len]
            simp [toNonAdaptive, hget, hq]
          simp only [hlen, hlim, hq, decide_true, Bool.and_self, Option.isSome_some, ↓reduceIte,
            hans]
      · simp [hlen]
    · have hmink : min k (V.queryLimit (a, ρ)) = V.queryLimit (a, ρ) :=
        Nat.min_eq_right (Nat.le_of_not_lt hlim)
      have hminS : min (k + 1) (V.queryLimit (a, ρ)) = V.queryLimit (a, ρ) :=
        Nat.min_eq_right (Nat.le_succ_of_le (Nat.le_of_not_lt hlim))
      simp [hlim, hmink, hminS]

/-- Whenever `V` makes at most `depth (a, ρ)` queries on `(a, π, ρ)`, the non-adaptive tree
simulation `V.toNonAdaptive depth` computes the exact same verdict. -/
theorem accepts_toNonAdaptive_of_length_le (V : AdaptivePCPVerifier α)
    (depth : α × List Bool → ℕ) (a : α) (π ρ : List Bool)
    (h : (V.answers a π ρ).length ≤ depth (a, ρ)) :
    (V.toNonAdaptive depth).accepts a π ρ = V.accepts a π ρ := by
  change V.verdict ⟨a, ρ,
      V.traceAnswers (depth (a, ρ)) a ρ
        (PCPVerifier.answers π ((V.toNonAdaptive depth).queries (a, ρ))) (depth (a, ρ))⟩ =
    V.verdict ⟨a, ρ, V.answers a π ρ⟩
  rw [V.traceAnswers_answers_toNonAdaptive depth a π ρ le_rfl,
    ← V.runAnswers_eq_of_length_le a π ρ h, answers]

/-- Whenever `V` makes at most `depth (a, ρ)` queries on every random string `ρ` of length
`V.coins a`, `V.toNonAdaptive depth` has the exact same acceptance count as `V`. -/
theorem acceptCount_toNonAdaptive_of_length_le (V : AdaptivePCPVerifier α)
    (depth : α × List Bool → ℕ) (a : α) (π : List Bool)
    (h : ∀ ρ : List Bool, ρ.length = V.coins a → (V.answers a π ρ).length ≤ depth (a, ρ)) :
    (V.toNonAdaptive depth).acceptCount a π = V.acceptCount a π := by
  unfold PCPVerifier.acceptCount AdaptivePCPVerifier.acceptCount Cslib.Complexity.acceptCount
  rw [coins_toNonAdaptive]
  exact congrArg Finset.card (Finset.filter_congr fun ρ _ => by
    dsimp only
    rw [V.accepts_toNonAdaptive_of_length_le depth a π (List.ofFn ρ)
      (h (List.ofFn ρ) List.length_ofFn)])

/-- Simulating up to `V.queryLimit` preserves `accepts` unconditionally on every `(a, π, ρ)`. -/
@[simp, scoped grind =]
theorem accepts_toNonAdaptive_queryLimit (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool) :
    (V.toNonAdaptive V.queryLimit).accepts a π ρ = V.accepts a π ρ :=
  V.accepts_toNonAdaptive_of_length_le V.queryLimit a π ρ
    (V.length_runAnswers_le a π ρ (V.queryLimit (a, ρ)))

/-- Simulating up to `V.queryLimit` preserves `acceptCount` unconditionally on every `(a, π)`. -/
@[simp, scoped grind =]
theorem acceptCount_toNonAdaptive_queryLimit (V : AdaptivePCPVerifier α) (a : α) (π : List Bool) :
    (V.toNonAdaptive V.queryLimit).acceptCount a π = V.acceptCount a π :=
  V.acceptCount_toNonAdaptive_of_length_le V.queryLimit a π fun ρ _ =>
    V.length_runAnswers_le a π ρ (V.queryLimit (a, ρ))

end ToNonAdaptive

section ToNonAdaptivePolyTime

variable {α : Type}

private theorem two_pow_mul_log_add_le (c b n : ℕ) :
    2 ^ (c * Nat.log 2 n + b) ≤ 2 ^ b * (n + 1) ^ c :=
  calc 2 ^ (c * Nat.log 2 n + b)
      = 2 ^ b * (2 ^ Nat.log 2 n) ^ c := by rw [pow_add, mul_comm c, pow_mul, mul_comm]
    _ ≤ 2 ^ b * (n + 1) ^ c :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_add_one 2 n) c)

private theorem polyTime_queryTreePrefixes {γ : Type} {encIn : γ ↪ List Bool}
    {depth : γ → ℕ} (hdepth : ComputableInPolyTime depth encIn encUnary)
    (hbudget : PolyBounded (fun x => (encIn x).length) fun x => 2 ^ depth x) :
    ComputableInPolyTime (fun x => queryTreePrefixes (depth x)) encIn (encList encBits) := by
  have heq : (fun x => queryTreePrefixes (depth x)) =
      fun x => (List.range (depth x)).flatMap fun k => BitString.enumList (min k (depth x)) := by
    funext x
    unfold queryTreePrefixes
    refine List.flatMap_congr fun k hk => ?_
    rw [Nat.min_eq_left (Nat.le_of_lt (List.mem_range.mp hk))]
  rw [heq]
  have _ := hdepth
  obtain ⟨c, d, hbd⟩ := hbudget.exists_le
  refine ComputableInPolyTime.flatMapWithInput (by polytime)
    (ComputableInPolyTime.bitsEnumList_of_polyBounded (by polytime)
      (PolyBounded.of_forall_le c d fun q => ?_))
  have hlen : (encIn q.1).length ≤ (encProd encIn encUnary q).length := by enc_len
  exact (Nat.pow_le_pow_right two_pos (Nat.min_le_right _ _)).trans <|
    (hbd q.1).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d))

private theorem polyTime_isReachablePrefix {enc : α ↪ List Bool} {V : AdaptivePCPVerifier α}
    (hV : V.PolyTime enc) :
    ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool => V.isReachablePrefix q.1.1 q.1.2 q.2)
      (encProd (encProd enc encBits) encBits) encBool := by
  have _ := hV.queryLimit
  have _ := hV.nextQuery
  let encI := encProd (encProd enc encBits) encBits
  let encJ := encProd encI encUnary
  let consTest (p : ((α × List Bool) × List Bool) × ℕ) (i : ℕ) : Bool :=
    !decide (V.nextQuery ⟨p.1.1.1, p.1.1.2, p.1.2.take p.2⟩ =
      V.nextQuery ⟨p.1.1.1, p.1.1.2, p.1.2.take i⟩) ||
      decide (p.1.2.getD p.2 false = p.1.2.getD i false)
  let outerTest (p : (α × List Bool) × List Bool) (j : ℕ) : Bool :=
    (V.nextQuery ⟨p.1.1, p.1.2, p.2.take j⟩).isSome &&
      (List.range p.2.length).all (consTest (p, j))
  have hcons : ComputableInPolyTime (fun q => consTest q.1 q.2)
      (encProd encJ encUnary) encBool := by
    have _ : ComputableInPolyTime (fun q : (((α × List Bool) × List Bool) × ℕ) × ℕ =>
        decide (V.nextQuery ⟨q.1.1.1.1, q.1.1.1.2, q.1.1.2.take q.1.2⟩ =
          V.nextQuery ⟨q.1.1.1.1, q.1.1.1.2, q.1.1.2.take q.2⟩)) (encProd encJ encUnary) encBool :=
      ComputableInPolyTime.decide_eq' (encB := encOption encNat) (by polytime) (by polytime)
    have _ : ComputableInPolyTime (fun q : (((α × List Bool) × List Bool) × ℕ) × ℕ =>
        decide (q.1.1.2.getD q.1.2 false = q.1.1.2.getD q.2 false))
        (encProd encJ encUnary) encBool :=
      ComputableInPolyTime.decide_eq' (encB := encBool) (by polytime) (by polytime)
    polytime [consTest]
  have hall : ComputableInPolyTime (fun q => outerTest q.1 q.2)
      (encProd encI encUnary) encBool := by
    have _ := ComputableInPolyTime.allWithInput (encIn := encJ) (encA := encUnary)
      (list := fun q => List.range q.1.2.length) (by polytime) hcons
    polytime [outerTest]
  have houter := ComputableInPolyTime.allWithInput (encIn := encI) (encA := encUnary)
    (list := fun q => List.range q.2.length) (by polytime) hall
  dsimp only [outerTest, consTest] at houter
  polytime [isReachablePrefix]

private theorem polyTime_reachableQueryPrefixes {enc : α ↪ List Bool} {V : AdaptivePCPVerifier α}
    (hV : V.PolyTime enc) {depth : α × List Bool → ℕ}
    (hdepth : ComputableInPolyTime depth (encProd enc encBits) encUnary)
    (hbudget : PolyBounded (fun p : α × List Bool => (encProd enc encBits p).length)
      fun p => 2 ^ depth p) :
    ComputableInPolyTime
      (fun p : α × List Bool => V.reachableQueryPrefixes (depth p) p.1 p.2)
      (encProd enc encBits) (encList encBits) := by
  have _ := polyTime_queryTreePrefixes hdepth hbudget
  have _ := polyTime_isReachablePrefix hV
  exact ComputableInPolyTime.filterWithInput (by polytime) (by polytime)

private theorem polyTime_traceAnswers {enc : α ↪ List Bool} {V : AdaptivePCPVerifier α}
    (hV : V.PolyTime enc) {depth : α × List Bool → ℕ}
    (hdepth : ComputableInPolyTime depth (encProd enc encBits) encUnary)
    (hbudget : PolyBounded (fun p : α × List Bool => (encProd enc encBits p).length)
      fun p => 2 ^ depth p) :
    ComputableInPolyTime
      (fun x : PCPVerdictInput α =>
        V.traceAnswers (depth (x.input, x.random)) x.input x.random x.answers
          (depth (x.input, x.random)))
      (encPCPVerdictInput enc) encBits := by
  have _ := hV.queryLimit
  have _ := hV.nextQuery
  have _ := hdepth
  have _ := polyTime_reachableQueryPrefixes hV hdepth hbudget
  let encPar := encProd (encPCPVerdictInput enc) (encList encBits)
  let encSt := encProd encUnary encBits
  have hstep : ComputableInPolyTime
      (fun q : (PCPVerdictInput α × List (List Bool)) × (ℕ × List Bool) =>
        V.traceAnswersStep q.1 q.2)
      (encProd encPar encSt) encSt := by
    have _ : ComputableInPolyTime
        (fun q : (PCPVerdictInput α × List (List Bool)) × (ℕ × List Bool) =>
          q.1.2.idxOf q.2.2)
        (encProd encPar encSt) encUnary :=
      (ComputableInPolyTime.idxOfWithInput
        ((ComputableInPolyTime.snd _ _).comp (.fst encPar encSt))
        ((ComputableInPolyTime.snd _ _).comp (.snd encPar encSt))).of_enc_eq fun q => by
        congr 1
        simp only [List.idxOf]
        congr 1
        funext y
        simp
    polytime [traceAnswersStep]
  have hloop : ComputableInPolyTime
      (fun x : PCPVerdictInput α =>
        (V.traceAnswersStep (x, V.reachableQueryPrefixes (depth (x.input, x.random))
          x.input x.random))^[depth (x.input, x.random)] (0, []))
      (encPCPVerdictInput enc) encSt := by
    refine ComputableInPolyTime.iterateWith_of_bounded_growth (encPar := encPar) (by polytime)
      (by polytime) (ComputableInPolyTime.const (0, [])) hstep (.const 3) fun x st => ?_
    unfold traceAnswersStep
    split_ifs <;> enc_len [encSt, encUnary_apply]
  have hres := (ComputableInPolyTime.snd encUnary encBits).comp hloop
  simpa only [Function.comp_def, iterate_traceAnswersStep] using hres

/-- Whenever `depth` is computable in unary polynomial time and `2 ^ depth` is polynomially bounded
in the encoded `(input, random)` length, the non-adaptive tree simulation `V.toNonAdaptive depth`
preserves polynomial-time computability. -/
theorem PolyTime.toNonAdaptive {enc : α ↪ List Bool} {V : AdaptivePCPVerifier α}
    (hV : V.PolyTime enc) {depth : α × List Bool → ℕ}
    (hdepth : ComputableInPolyTime depth (encProd enc encBits) encUnary)
    (hbudget : PolyBounded (fun p : α × List Bool => (encProd enc encBits p).length)
      fun p => 2 ^ depth p) :
    (V.toNonAdaptive depth).PolyTime enc := by
  have _ := hV.nextQuery
  have _ := hV.verdict
  have _ := polyTime_reachableQueryPrefixes hV hdepth hbudget
  have _ := polyTime_traceAnswers hV hdepth hbudget
  exact ⟨hV.coins, by polytime [AdaptivePCPVerifier.toNonAdaptive],
    by polytime [AdaptivePCPVerifier.toNonAdaptive]⟩

/-- Whenever `depth` is computable in unary polynomial time and logarithmically bounded in the
encoded instance length (`depth (a, ρ) ≤ c * Nat.log 2 (enc a).length + b`), the non-adaptive
query-tree simulation `V.toNonAdaptive depth` is polynomial-time. Instantiating `depth :=
V.queryLimit` gives the verifier-level `q(n) = O(log n)` simulation of
[Arora and Barak, Chapter 18, Problem §3, p. 379 (PDF p. 395)][AroraBarak07]. -/
theorem PolyTime.toNonAdaptive_of_le_log {enc : α ↪ List Bool} {V : AdaptivePCPVerifier α}
    (hV : V.PolyTime enc) {depth : α × List Bool → ℕ} {c b : ℕ}
    (hdepth : ComputableInPolyTime depth (encProd enc encBits) encUnary)
    (hlog : ∀ p : α × List Bool, depth p ≤ c * Nat.log 2 (enc p.1).length + b) :
    (V.toNonAdaptive depth).PolyTime enc := by
  refine hV.toNonAdaptive hdepth (PolyBounded.of_forall_le (2 ^ b) c fun p => ?_)
  have hlen : (enc p.1).length ≤ (encProd enc encBits p).length := by enc_len
  exact (Nat.pow_le_pow_right two_pos (hlog p)).trans <|
    (two_pow_mul_log_add_le c b _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) c))

end ToNonAdaptivePolyTime

end AdaptivePCPVerifier

/-- Every adaptive PCP verifier specification transfers to `V.toNonAdaptive depth` whenever `depth`
covers `min (V.queryLimit (a, ρ)) (q (enc a).length)` on valid random strings, yielding a
non-adaptive verifier with the same randomness bound and at most `2 ^ q n - 1` queries (pruning
unreachable and proof-inconsistent branches automatically enforces the `2 ^ q n - 1` bound even
when `depth (a, ρ) > q (enc a).length`). -/
theorem IsAdaptivePCPVerifier.toNonAdaptive {α : Type*} {enc : α ↪ List Bool}
    {r q : ℕ → ℕ} {V : AdaptivePCPVerifier α} {A : Set α}
    (depth : α × List Bool → ℕ) (h : IsAdaptivePCPVerifier enc r q V A)
    (hlo : ∀ a (ρ : List Bool), ρ.length = V.coins a →
      min (V.queryLimit (a, ρ)) (q (enc a).length) ≤ depth (a, ρ)) :
    IsPCPVerifier enc r (fun n => 2 ^ q n - 1) (V.toNonAdaptive depth) A where
  coins_le := h.coins_le
  length_queries_le a ρ hρ :=
    V.length_queries_toNonAdaptive_le_of_answers_le depth a ρ fun π =>
      h.length_answers_le a π ρ hρ
  complete a ha := by
    obtain ⟨π, hπ⟩ := h.complete a ha
    refine ⟨π, fun ρ hρ => ?_⟩
    rw [V.accepts_toNonAdaptive_of_length_le depth a π ρ
      ((le_min (V.length_runAnswers_le a π ρ _) (h.length_answers_le a π ρ hρ)).trans
        (hlo a ρ hρ))]
    exact hπ ρ hρ
  sound a ha π := by
    rw [V.acceptCount_toNonAdaptive_of_length_le depth a π fun ρ hρ =>
      (le_min (V.length_runAnswers_le a π ρ _) (h.length_answers_le a π ρ hρ)).trans (hlo a ρ hρ),
      AdaptivePCPVerifier.coins_toNonAdaptive]
    exact h.sound a ha π

/-- **Adaptive-to-non-adaptive PCP simulation for logarithmic query bounds**
[Arora and Barak, Chapter 18, Problem §3, p. 379 (PDF p. 395)][AroraBarak07]: for any (not
necessarily computable) `q` satisfying `q n ≤ c₀ * Nat.log 2 n + b₀`, every language in
`AdaptivePCP r q enc` lies in `PCP r (fun n => 2 ^ (d * q n) - 1) enc` for some `d : ℕ`
(accounting for the multiplicative query constant `d` in `AdaptivePCP`). -/
theorem exists_mem_PCP_two_pow_sub_one_of_mem_AdaptivePCP {α : Type} {enc : α ↪ List Bool}
    {r q : ℕ → ℕ} {c₀ b₀ : ℕ}
    (hq_log : ∀ n, q n ≤ c₀ * Nat.log 2 n + b₀)
    {A : Set α} (hA : A ∈ AdaptivePCP r q enc) :
    ∃ d : ℕ, A ∈ PCP r (fun n => 2 ^ (d * q n) - 1) enc := by
  obtain ⟨V, c, d, hV, hpcp⟩ := hA
  let depth : α × List Bool → ℕ := fun p => (d * c₀) * Nat.log 2 (enc p.1).length + d * b₀
  have _ := ComputableInPolyTime.encoding_length enc
  have hdepth : ComputableInPolyTime depth (encProd enc encBits) encUnary := by polytime [depth]
  refine ⟨d, V.toNonAdaptive depth, c, 1, hV.toNonAdaptive_of_le_log hdepth (fun _ => le_rfl), ?_⟩
  simpa only [one_mul] using hpcp.toNonAdaptive depth fun a _ _ =>
    (Nat.min_le_right _ _).trans <| by
      dsimp only [depth]
      calc d * q (enc a).length
          ≤ d * (c₀ * Nat.log 2 (enc a).length + b₀) := Nat.mul_le_mul_left d (hq_log _)
        _ = (d * c₀) * Nat.log 2 (enc a).length + d * b₀ := by ring

/-- **Polynomial-query non-adaptive simulation for arbitrary logarithmic query bounds**
[Arora and Barak, Chapter 18, Problem §3, p. 379 (PDF p. 395)][AroraBarak07]: for any
(not necessarily computable) `q` with `q n ≤ c₀ * Nat.log 2 n + b₀`, every language in
`AdaptivePCP r q enc` lies in `PCP r (fun n => (n + 1) ^ k) enc` for some `k : ℕ`. -/
theorem exists_mem_PCP_poly_of_mem_AdaptivePCP_of_le_log {α : Type} {enc : α ↪ List Bool}
    {r q : ℕ → ℕ} {c₀ b₀ : ℕ}
    (hq_log : ∀ n, q n ≤ c₀ * Nat.log 2 n + b₀)
    {A : Set α} (hA : A ∈ AdaptivePCP r q enc) :
    ∃ k : ℕ, A ∈ PCP r (fun n => (n + 1) ^ k) enc := by
  obtain ⟨d, V, c, e, hV, hpcp⟩ := exists_mem_PCP_two_pow_sub_one_of_mem_AdaptivePCP hq_log hA
  refine ⟨d * c₀, V, c, e * 2 ^ (d * b₀), hV, hpcp.mono_queries fun n => ?_⟩
  calc e * (2 ^ (d * q n) - 1)
      ≤ e * 2 ^ (d * q n) := Nat.mul_le_mul_left e (Nat.sub_le _ _)
    _ ≤ e * 2 ^ ((d * c₀) * Nat.log 2 n + d * b₀) := Nat.mul_le_mul_left e <|
        Nat.pow_le_pow_right two_pos <| by
          calc d * q n ≤ d * (c₀ * Nat.log 2 n + b₀) := Nat.mul_le_mul_left d (hq_log n)
            _ = (d * c₀) * Nat.log 2 n + d * b₀ := by ring
    _ ≤ e * (2 ^ (d * b₀) * (n + 1) ^ (d * c₀)) :=
        Nat.mul_le_mul_left e (AdaptivePCPVerifier.two_pow_mul_log_add_le _ _ _)
    _ = e * 2 ^ (d * b₀) * (n + 1) ^ (d * c₀) := by ring

/-- Every language in `AdaptivePCP r (fun n => Nat.log 2 n + 1) enc` has a non-adaptive PCP
verifier with the same randomness bound and polynomially many queries
[Arora and Barak, Chapter 18, Problem §3, p. 379 (PDF p. 395)][AroraBarak07]. -/
theorem exists_mem_PCP_poly_of_mem_AdaptivePCP_log {α : Type} {enc : α ↪ List Bool}
    {r : ℕ → ℕ} {A : Set α}
    (hA : A ∈ AdaptivePCP r (fun n => Nat.log 2 n + 1) enc) :
    ∃ k : ℕ, A ∈ PCP r (fun n => (n + 1) ^ k) enc :=
  exists_mem_PCP_poly_of_mem_AdaptivePCP_of_le_log (c₀ := 1) (b₀ := 1) (fun _ => by simp) hA

/-- Constant-query corollary of [Arora and Barak, Chapter 18, Problem §3, p. 379 (PDF p. 395)]
[AroraBarak07]: for every randomness bound `r` and every constant query bound `q`,
`AdaptivePCP r (fun _ => q) enc = PCP r (fun _ => q) enc`, absorbing `2 ^ (d * q) - 1` into `PCP`'s
multiplicative query constant. -/
theorem AdaptivePCP_const_eq_PCP {α : Type} {enc : α ↪ List Bool} (r : ℕ → ℕ) (q : ℕ) :
    AdaptivePCP r (fun _ => q) enc = PCP r (fun _ => q) enc := by
  refine Set.Subset.antisymm ?_ (PCP_subset_AdaptivePCP r (fun _ => q))
  intro A hA
  obtain ⟨d, V, c, k, hV, hpcp⟩ := exists_mem_PCP_two_pow_sub_one_of_mem_AdaptivePCP
    (c₀ := 0) (b₀ := q) (fun _ => by simp) hA
  refine ⟨V, c, k * (2 ^ (d * q) - 1), hV, hpcp.mono_queries fun _ => ?_⟩
  cases q with
  | zero => simp
  | succ q =>
    simpa only [mul_assoc] using Nat.mul_le_mul_left k
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))

/-! ### Bridge to the `FunctionOracleComp` proof-oracle model (`PCPPoly`) -/

namespace AdaptivePCPVerifier

section OracleBridge

variable {α : Type}

private def oracleStep (V : AdaptivePCPVerifier α) (a : α) (ρ : List Bool)
    (st : ℕ × List Bool) : FunctionOracleComp Unit (ℕ × List Bool) :=
  if st.2.length = st.1 ∧ (V.nextQuery ⟨a, ρ, st.2⟩).isSome then
    (fun reply => (st.1 + 1, st.2 ++ [reply.getD 0 false])) <$>
      (List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encNat ((V.nextQuery ⟨a, ρ, st.2⟩).getD 0)))
  else
    pure (st.1 + 1, st.2)

/-- Realize an `AdaptivePCPVerifier` as a `FunctionOracleComp Unit Bool` proof-oracle verifier
(in the model of `CslibFrontier/Computability/Complexity/Classes/PCP/Oracle.lean`): sample
`V.coins a` uniform coins upfront, execute `V.queryLimit (a, ρ)` adaptive oracle steps querying
binary-encoded positions `encNat pos`, and return `V.verdict`. -/
noncomputable def toOracleComp (V : AdaptivePCPVerifier α) (a : α) :
    FunctionOracleComp Unit Bool := do
  let ρ ← ProbOracleComp.sample (BitString.sampleList (V.coins a))
  (fun final => V.verdict ⟨a, ρ, final.2⟩) <$>
    OracleComp.iterate (V.queryLimit (a, ρ)) (V.oracleStep a ρ) (0, [])

private def runAnswersOracle (V : AdaptivePCPVerifier α) (a : α) (π : List Bool → Bool)
    (ρ : List Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 =>
    let prev := V.runAnswersOracle a π ρ k
    if prev.length = k then
      match V.nextQuery ⟨a, ρ, prev⟩ with
      | none => prev
      | some pos => prev ++ [π (encNat pos)]
    else
      prev

private def queriedPositionsOracle (V : AdaptivePCPVerifier α) (a : α) (π : List Bool → Bool)
    (ρ : List Bool) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let prev := V.runAnswersOracle a π ρ k
    let rest := V.queriedPositionsOracle a π ρ k
    if prev.length = k then
      match V.nextQuery ⟨a, ρ, prev⟩ with
      | none => rest
      | some pos => pos :: rest
    else
      rest

private theorem runAnswers_eq_runAnswersOracle (V : AdaptivePCPVerifier α) (a : α)
    (π_o : List Bool → Bool) (π ρ : List Bool) (k : ℕ)
    (hagree : ∀ pos ∈ V.queriedPositionsOracle a π_o ρ k, π.getD pos false = π_o (encNat pos)) :
    V.runAnswers a π ρ k = V.runAnswersOracle a π_o ρ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hrest : ∀ pos ∈ V.queriedPositionsOracle a π_o ρ k,
        π.getD pos false = π_o (encNat pos) := by
      intro pos hpos
      apply hagree
      unfold queriedPositionsOracle
      dsimp only
      split_ifs
      · cases V.nextQuery ⟨a, ρ, V.runAnswersOracle a π_o ρ k⟩ <;> simp [hpos]
      · exact hpos
    rw [runAnswers_succ, runAnswersOracle, ih hrest]
    dsimp only
    split_ifs with hlen
    · cases hq : V.nextQuery ⟨a, ρ, V.runAnswersOracle a π_o ρ k⟩ with
      | none => rfl
      | some pos =>
        have hmem : pos ∈ V.queriedPositionsOracle a π_o ρ (k + 1) := by
          simp [queriedPositionsOracle, hlen, hq]
        dsimp only
        rw [hagree pos hmem]
    · rfl

private theorem run_iterate_oracleStep (V : AdaptivePCPVerifier α) (a : α)
    (π_o : List Bool → Bool) (ρ : List Bool) (k : ℕ) :
    (Prover.ofProof π_o).run (OracleComp.iterate k (V.oracleStep a ρ) (0, [])) () =
      PMF.pure ((k, V.runAnswersOracle a π_o ρ k), ()) := by
  induction k with
  | zero => simp [runAnswersOracle, Prover.run_pure]
  | succ k ih =>
    rw [OracleComp.iterate_succ, Prover.run_bind, ih, PMF.pure_bind]
    conv_rhs => rw [runAnswersOracle]
    dsimp only [oracleStep]
    by_cases hlen : (V.runAnswersOracle a π_o ρ k).length = k
    · cases hq : V.nextQuery ⟨a, ρ, V.runAnswersOracle a π_o ρ k⟩ with
      | none => simp [hlen, Prover.run_pure]
      | some pos =>
        simp [hlen, Prover.run_map, Prover.run_query, Prover.ofProof, StateT.run]
    · simp [hlen, Prover.run_pure]

private theorem acceptProb_toOracleComp_eq_uniform (V : AdaptivePCPVerifier α) (a : α)
    (π_o : List Bool → Bool) :
    acceptProb (V.toOracleComp a) (Prover.ofProof π_o) =
      ((BitString.uniformList (V.coins a)).map fun ρ =>
        V.verdict ⟨a, ρ, V.runAnswersOracle a π_o ρ (V.queryLimit (a, ρ))⟩) true := by
  have hsample :
      (Prover.ofProof (Operation := Unit) π_o).run
          (ProbOracleComp.sample (spec := fun _ : Unit × List Bool => List Bool)
            (BitString.sampleList (V.coins a))) () =
        (BitString.uniformList (V.coins a)).map (·, ()) := by
    rw [Prover.run_eq_runWith, ProbOracleComp.runWith_sample, BitString.eval_sampleList]
  simp only [acceptProb, toOracleComp, Prover.run_bind, hsample, PMF.map_bind, PMF.bind_map,
    Prover.run_map, run_iterate_oracleStep, PMF.pure_map, Prod.map_apply, id_eq, Function.comp_def]
  rfl

/-- Against any proof oracle `π_o` agreeing with a finite proof `π` on binary-encoded positions
`encNat pos`, `V.toOracleComp a` has exact acceptance probability
`(V.acceptCount a π : ℝ≥0∞) / 2 ^ V.coins a`. -/
theorem acceptProb_toOracleComp (V : AdaptivePCPVerifier α) (a : α) (π : List Bool)
    (π_o : List Bool → Bool) (hagree : ∀ pos, π_o (encNat pos) = π.getD pos false) :
    acceptProb (V.toOracleComp a) (Prover.ofProof π_o) =
      (V.acceptCount a π : ℝ≥0∞) / 2 ^ V.coins a := by
  rw [acceptProb_toOracleComp_eq_uniform]
  have hcongr : (fun ρ => V.verdict ⟨a, ρ, V.runAnswersOracle a π_o ρ (V.queryLimit (a, ρ))⟩) =
      fun ρ => V.accepts a π ρ := by
    funext ρ
    rw [accepts_eq, answers_eq,
      V.runAnswers_eq_runAnswersOracle a π_o π ρ _ fun pos _ => (hagree pos).symm]
  rw [hcongr]
  exact uniformList_acceptCount (fun p : Unit × List Bool => V.accepts a π p.2) () (V.coins a)

/-- For every proof oracle `π_o` and fixed instance `a`, `V.toOracleComp a` queries only finitely
many positions, so some finite proof `π` achieves the exact same acceptance probability. -/
private theorem exists_finite_proof_acceptProb_toOracleComp (V : AdaptivePCPVerifier α) (a : α)
    (π_o : List Bool → Bool) :
    ∃ π : List Bool,
      acceptProb (V.toOracleComp a) (Prover.ofProof π_o) =
        (V.acceptCount a π : ℝ≥0∞) / 2 ^ V.coins a := by
  let queried := (BitString.enumList (V.coins a)).flatMap fun ρ =>
    V.queriedPositionsOracle a π_o ρ (V.queryLimit (a, ρ))
  let M := queried.foldl max 0
  let π : List Bool := (List.range (M + 1)).map fun i => π_o (encNat i)
  refine ⟨π, ?_⟩
  rw [acceptProb_toOracleComp_eq_uniform]
  have hmap_eq : (BitString.uniformList (V.coins a)).map
      (fun ρ => V.verdict ⟨a, ρ, V.runAnswersOracle a π_o ρ (V.queryLimit (a, ρ))⟩) =
      (BitString.uniformList (V.coins a)).map (fun ρ => V.accepts a π ρ) := by
    refine PMF.map_congr_on_support _ _ _ fun ρ hρ => ?_
    have hρ_mem : ρ ∈ BitString.enumList (V.coins a) :=
      BitString.mem_enumList.mpr (BitString.mem_support_uniformList_iff.mp hρ)
    rw [accepts_eq, answers_eq, V.runAnswers_eq_runAnswersOracle a π_o π ρ _]
    intro pos hpos
    have hlt : pos < M + 1 :=
      Nat.lt_succ_of_le (List.mem_le_foldl_max (List.mem_flatMap.mpr ⟨ρ, hρ_mem, hpos⟩))
    simp [π, List.getD_eq_getElem?_getD, hlt]
  rw [hmap_eq]
  exact uniformList_acceptCount (fun p : Unit × List Bool => V.accepts a π p.2) () (V.coins a)

/-- Every polynomial-time `AdaptivePCPVerifier` realizes a strict oracle-PPT verifier in the
`FunctionOracleComp Unit Bool` model of
`CslibFrontier/Computability/Complexity/Classes/PCP/Oracle.lean`. -/
theorem PolyTime.isOraclePPTOn_toOracleComp {enc : α ↪ List Bool} {V : AdaptivePCPVerifier α}
    (hV : V.PolyTime enc) :
    IsOraclePPTOn enc encBool V.toOracleComp := by
  have _ := hV.nextQuery
  have _ := hV.verdict
  let E_in := encProd enc encBits
  let E_st := encProd encUnary encBits
  have hstep : IsOraclePPTOn (encProd E_in E_st) E_st
      (fun pair : (α × List Bool) × (ℕ × List Bool) =>
        V.oracleStep pair.1.1 pair.1.2 pair.2) := by
    have hcond : ComputableInPolyTime
        (fun q : (α × List Bool) × (ℕ × List Bool) =>
          decide (q.2.2.length = q.2.1 ∧ (V.nextQuery ⟨q.1.1, q.1.2, q.2.2⟩).isSome))
        (encProd E_in E_st) encBool := by
      polytime
    have hreq : ComputableInPolyTime
        (fun q : (α × List Bool) × (ℕ × List Bool) =>
          encNat ((V.nextQuery ⟨q.1.1, q.1.2, q.2.2⟩).getD 0))
        (encProd E_in E_st) encBits :=
      (by polytime : ComputableInPolyTime
        (fun q : (α × List Bool) × (ℕ × List Bool) =>
          (V.nextQuery ⟨q.1.1, q.1.2, q.2.2⟩).getD 0)
        (encProd E_in E_st) encNat).of_enc_eq fun _ => rfl
    have hthen : IsOraclePPTOn (encProd E_in E_st) E_st
        (fun q : (α × List Bool) × (ℕ × List Bool) =>
          (fun reply => (q.2.1 + 1, q.2.2 ++ [reply.getD 0 false])) <$>
            (List.take 1 <$>
              ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
                ((), encNat ((V.nextQuery ⟨q.1.1, q.1.2, q.2.2⟩).getD 0)))) :=
      (IsOraclePPTOn.query_take () hreq (.const 1)).map_with (by polytime)
    have helse : IsOraclePPTOn (encProd E_in E_st) E_st
        (fun q : (α × List Bool) × (ℕ × List Bool) => pure (q.2.1 + 1, q.2.2)) :=
      (by polytime : ComputableInPolyTime
        (fun q : (α × List Bool) × (ℕ × List Bool) => (q.2.1 + 1, q.2.2))
        (encProd E_in E_st) E_st).isOraclePPTOn (Operation := Unit)
    exact IsOraclePPTOn.ite hcond hthen helse
  have hloop : IsOraclePPTOn E_in E_st
      (fun p : α × List Bool =>
        OracleComp.iterate (V.queryLimit p) (V.oracleStep p.1 p.2) (0, [])) := by
    refine IsOraclePPTOn.iterateWith_of_bounded_growth hV.queryLimit (by polytime) hstep
      (.const 3) fun p st next hnext => ?_
    unfold oracleStep at hnext
    split_ifs at hnext with hc
    · obtain ⟨reply, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      enc_len [E_st, encUnary_apply]
    · have heq := OracleComp.eq_of_mem_supportWith_pure hnext
      subst heq
      enc_len [E_st, encUnary_apply]
  unfold toOracleComp
  exact hV.coins.sampleList.isOraclePPTOn.bind_with
    (hloop.map_with (f := fun (p : α × List Bool) (final : ℕ × List Bool) =>
      V.verdict ⟨p.1, p.2, final.2⟩) (by polytime))

end OracleBridge

end AdaptivePCPVerifier

/-- Every language in `AdaptivePCP r q enc` lies in `PCPPoly enc` (since unary `coins` and
`queryLimit` force polynomial randomness and polynomial query count in `|enc a|`). -/
theorem AdaptivePCP_subset_PCPPoly {α : Type} {enc : α ↪ List Bool} (r q : ℕ → ℕ) :
    AdaptivePCP r q enc ⊆ PCPPoly enc := by
  classical
  rintro A ⟨V, c, d, hV, hpcp⟩
  refine ⟨V.toOracleComp, hV.isOraclePPTOn_toOracleComp, ?_, ?_⟩
  · intro a ha
    obtain ⟨π, hπ⟩ := hpcp.complete a ha
    let π_o : List Bool → Bool :=
      Function.extend encNat (fun pos => π.getD pos false) fun _ => false
    refine ⟨π_o, ?_⟩
    rw [V.acceptProb_toOracleComp a π π_o fun pos => encNat.injective.extend_apply _ _ pos]
    have hcnt : V.acceptCount a π = 2 ^ V.coins a := by
      unfold AdaptivePCPVerifier.acceptCount Cslib.Complexity.acceptCount
      rw [Finset.filter_true_of_mem fun ρ _ => hπ (List.ofFn ρ) List.length_ofFn]
      simp
    rw [hcnt, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.div_self (by positivity) (by finiteness)
  · intro a ha π_o
    obtain ⟨π, hπ⟩ := V.exists_finite_proof_acceptProb_toOracleComp a π_o
    rw [hπ, ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (by finiteness))]
    calc (V.acceptCount a π : ℝ≥0∞)
        = 1 / 2 * (2 * (V.acceptCount a π : ℝ≥0∞)) := by
          rw [← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ 1 / 2 * (2 : ℝ≥0∞) ^ V.coins a := by
          gcongr
          exact_mod_cast hpcp.sound a ha π

/-! ### Concrete boundary check for adaptive branching and early stopping -/

private def adaptiveBranchVerifier : AdaptivePCPVerifier Bool where
  coins _ := 0
  queryLimit _ := 2
  nextQuery x :=
    match x.answers with
    | [] => some 0
    | [true] => some 1
    | _ => none
  verdict x := x.input && x.answers.getD 0 false && x.answers.getD 1 false

-- Early stopping (`[false, true] ↦ [false]`), adaptive second query
-- (`[true, true] ↦ [true, true]`), and pruning of the halted `[false]` branch (even when
-- `depth = 4 > 2`), plus the `depth = 0` (`2 ^ 0 - 1 = 0`) boundary.
private example :
    adaptiveBranchVerifier.answers true [false, true] [] = [false] ∧
    adaptiveBranchVerifier.answers true [true, true] [] = [true, true] ∧
    (adaptiveBranchVerifier.toNonAdaptive adaptiveBranchVerifier.queryLimit).queries (true, []) =
      [0, 1] ∧
    (adaptiveBranchVerifier.toNonAdaptive fun _ => 4).queries (true, []) = [0, 1] ∧
    (adaptiveBranchVerifier.toNonAdaptive fun _ => 0).queries (true, []) = [] ∧
    (adaptiveBranchVerifier.toNonAdaptive adaptiveBranchVerifier.queryLimit).accepts true
      [false, true] [] = adaptiveBranchVerifier.accepts true [false, true] [] ∧
    (adaptiveBranchVerifier.toNonAdaptive adaptiveBranchVerifier.queryLimit).accepts true
      [true, true] [] = adaptiveBranchVerifier.accepts true [true, true] [] := by
  decide

-- Verifier querying position `0` twice: proof-inconsistent paths `[false, true]` and
-- `[true, false]` are pruned at `depth = 3`, leaving the `5` consistent nodes (`[0, 0, 0, 1, 2]`).
private def repeatedQueryVerifier : AdaptivePCPVerifier Unit where
  coins _ := 0
  queryLimit _ := 3
  nextQuery x :=
    match x.answers with
    | [] => some 0
    | [_] => some 0
    | [false, false] => some 1
    | [true, true] => some 2
    | _ => some 3
  verdict x := x.answers.getD 0 false && x.answers.getD 2 false

-- Super-constant `O(log n)`-query adaptive verifier exercising `depth = 0` (`n = 0, 1`,
-- `queries = []`), dynamic depths `1, 2, 3`, adaptive address selection, and early stopping.
private def logAdaptiveBranchVerifier : AdaptivePCPVerifier (List Bool) where
  coins _ := 0
  queryLimit p := Nat.log 2 p.1.length
  nextQuery x :=
    if x.answers.length = 0 then some 0
    else if x.answers.getD 0 false then
      if x.answers.getD 1 false then some (x.answers.length + 1) else some x.answers.length
    else none
  verdict x := x.input.getD 0 false && x.answers.all id

private example :
    (repeatedQueryVerifier.toNonAdaptive repeatedQueryVerifier.queryLimit).queries ((), []) =
      [0, 0, 0, 1, 2] ∧
    (logAdaptiveBranchVerifier.toNonAdaptive logAdaptiveBranchVerifier.queryLimit).queries
      ([], []) = [] ∧
    (logAdaptiveBranchVerifier.toNonAdaptive logAdaptiveBranchVerifier.queryLimit).accepts
      [] [true] [] = logAdaptiveBranchVerifier.accepts [] [true] [] ∧
    ((logAdaptiveBranchVerifier.toNonAdaptive logAdaptiveBranchVerifier.queryLimit).queries
      ([true, false], [])).length = 1 ∧
    ((logAdaptiveBranchVerifier.toNonAdaptive logAdaptiveBranchVerifier.queryLimit).queries
      ([true, false, true, false], [])).length = 2 ∧
    ((logAdaptiveBranchVerifier.toNonAdaptive logAdaptiveBranchVerifier.queryLimit).queries
      (List.replicate 8 true, [])).length = 4 ∧
    logAdaptiveBranchVerifier.answers (List.replicate 8 true) [false, true, true, true] [] =
      [false] ∧
    logAdaptiveBranchVerifier.answers (List.replicate 8 true) [true, true, false, true] [] =
      [true, true, true] ∧
    (logAdaptiveBranchVerifier.toNonAdaptive logAdaptiveBranchVerifier.queryLimit).accepts
      (List.replicate 8 true) [false, true, true, true] [] = false ∧
    (logAdaptiveBranchVerifier.toNonAdaptive logAdaptiveBranchVerifier.queryLimit).accepts
      (List.replicate 8 true) [true, true, false, true] [] = true := by
  decide

end Cslib.Complexity
