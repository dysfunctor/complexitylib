/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.AcceptCount
public import CslibFrontier.Computability.Complexity.Classes.Constructible
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Complexity.Classes.Constructible.Space
import CslibFrontier.Computability.Complexity.Classes.Space.Quantitative
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WilliamsSeparation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputPrefix
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LogSpace
import CslibFrontier.Tactic.Space
import Mathlib.Data.Set.Finite.List

/-!
# Time–space separations for bounded-guess alternating and bounded-randomness time

Combining Williams's square-root-space simulation of deterministic time
(`Turing.MultiTapePTM.BlockComputation.Driver.computableInSpace_decision`, [Williams2025]) with
space-reusing block enumeration (`Turing.MultiTapeTM.ComputableInSpaceWithOutput.anyWith` and
`.majorityWith`) collapses both bounded-guess alternating time
(`Cslib.Complexity.SigmaKTIMEGUESS`) and bounded-randomness probabilistic time
(`Cslib.Complexity.BPTIMERAND`) into deterministic space, and separates both strictly from
deterministic space via `Cslib.Complexity.DSPACE_ssubset_DSPACE`.

For a deterministic verifier `V` on encoded instance–witness pairs `(a, w)` clocked at time
`O(t n)` in the **instance length** `n = |enc a|` (not the combined pair length
`2 * n + 1 + |w|`):
* `SigmaKTIMEGUESS k enc t g`: `k` alternating quantifiers (`Cslib.Complexity.Alternation`) over
  witness blocks of length `g n` (`NTIMEGUESS(t, g)` at `k = 1`).
* `BPTIMERAND enc t r`: two-sided bounded error `≥ 2/3` over uniform `r n`-bit strings
  (`Cslib.Complexity.acceptCount`).

For space-constructible `g` (resp. `r`), simulating `V` via Williams's driver and absorbing the
encoded pair length `2 * n + 1 + k * g n` into `g n` places these classes in
`DSPACE(g n + √(n' log₂ n'))` (resp. `DSPACE(r n + √(n' log₂ n'))`) where `n' = max n (t n)`,
yielding strict separations from `DSPACE(n)` whenever `g, r = o(n)` and `t(n) = ⌊n ^ (2 - ε)⌋₊`
(`ε > 0`) or `t(n) = n ^ 2 / (⌊log₂ n⌋ + 1) ^ 2`. Moreover, because `V` is clocked at `O(t n)` on
the instance length `n`, linear-time `SigmaKTIMEGUESS 1` and `BPTIMERAND` cannot exploit more than
`O(n)` guess or random bits even when `g, r` grow arbitrarily fast (`2 ^ (2 ^ n)`), so both remain
inside `DSPACE(n)`.

## Main definitions

* `Cslib.Complexity.SigmaKTIMEGUESS`: `k`-alternation bounded-guess time `ΣₖTIMEGUESS(t, g)`.
* `Cslib.Complexity.BPTIMERAND`: bounded-randomness two-sided-error time `BPTIMERAND(t, r)`.

## Main results

* `Cslib.Complexity.SigmaKTIMEGUESS_subset_DSPACE`: space collapse for `ΣₖTIMEGUESS(t, g)`.
* `Cslib.Complexity.BPTIMERAND_subset_DSPACE`: space collapse for `BPTIMERAND(t, r)`.
* `Cslib.Complexity.SigmaKTIMEGUESS_one_id_subset_DSPACE_id_of_eventually_le`,
  `Cslib.Complexity.BPTIMERAND_id_subset_DSPACE_id_of_eventually_le`: linear-time verifiers cannot
  smuggle extra time via superlinear guess/randomness bounds (e.g. `g(n) = r(n) = 2 ^ (2 ^ n)`).
* `Cslib.Complexity.SigmaKTIMEGUESS_ssubset_DSPACE`, `Cslib.Complexity.BPTIMERAND_ssubset_DSPACE`:
  general strict separations from constructible deterministic space.
* `Cslib.Complexity.SigmaKTIMEGUESS_rpow_sub_ssubset_DSPACE_id`,
  `Cslib.Complexity.BPTIMERAND_rpow_sub_ssubset_DSPACE_id`: strict containment in `DSPACE(n)` at
  time `⌊n ^ (2 - ε)⌋₊` with `o(n)` guesses or random bits.
* `Cslib.Complexity.SigmaKTIMEGUESS_sq_div_log2_sq_ssubset_DSPACE_id`,
  `Cslib.Complexity.BPTIMERAND_sq_div_log2_sq_ssubset_DSPACE_id`: `n ^ 2 / (⌊log₂ n⌋ + 1) ^ 2`
  linear-space separations with `o(n)` guesses or random bits.

## References

* [R. E. Stearns, J. Hartmanis, P. M. Lewis II, *Hierarchies of memory limited
  computations*][StearnsHartmanisLewis1965]
* [R. Williams, *Simulating Time With Square-Root Space*, Theorem 1.1][Williams2025]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Filter

/-! ### Bounded-guess alternating and bounded-randomness time classes -/

/-- **Bounded-guess alternating time** `ΣₖTIMEGUESS(t, g)`: problems decided by a deterministic
verifier `V` running in time `O(t |enc a|)` on encoded instance–witness pairs `(a, w)` under `k`
alternating witness blocks of length `g |enc a|` (`NTIMEGUESS(t, g)` at `k = 1`, see
`Cslib.Complexity.mem_SigmaKTIMEGUESS_one_iff`).

The verifier clock is evaluated at the instance length `n = |enc a|` rather than the encoded pair
length `2 * n + 1 + |w|`. -/
def SigmaKTIMEGUESS {α : Type} (k : ℕ) (enc : α ↪ List Bool) (t g : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ V : α × List Bool → Bool,
    (∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
      DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
        (fun p => c₁ * t (enc p.1).length + c₂)
        (fun p => s (encProd enc encBits p).length)) ∧
    ∀ a, a ∈ A ↔ Alternation true (List.replicate k (g (enc a).length)) fun w => V (a, w) = true}

/-- **Bounded-randomness probabilistic time** `BPTIMERAND(t, r)`: problems decided by a
deterministic verifier `V` running in time `O(t |enc a|)` on encoded pairs `(a, w)` with
two-sided error `≤ 1/3` over uniform `r |enc a|`-bit strings.

The verifier clock is evaluated at the instance length `n = |enc a|` rather than the encoded pair
length `2 * n + 1 + |w|`. -/
def BPTIMERAND {α : Type} (enc : α ↪ List Bool) (t r : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ V : α × List Bool → Bool,
    (∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
      DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
        (fun p => c₁ * t (enc p.1).length + c₂)
        (fun p => s (encProd enc encBits p).length)) ∧
    ∀ a, (a ∈ A → 2 * 2 ^ r (enc a).length ≤ 3 * acceptCount V a (r (enc a).length)) ∧
      (a ∉ A → 3 * acceptCount V a (r (enc a).length) ≤ 2 ^ r (enc a).length)}

/-- Unfold membership in `SigmaKTIMEGUESS k enc t g`. -/
theorem mem_SigmaKTIMEGUESS_iff {α : Type} {k : ℕ} {enc : α ↪ List Bool} {t g : ℕ → ℕ}
    {A : Set α} :
    A ∈ SigmaKTIMEGUESS k enc t g ↔
      ∃ V : α × List Bool → Bool,
        (∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
          DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
            (fun p => c₁ * t (enc p.1).length + c₂)
            (fun p => s (encProd enc encBits p).length)) ∧
        ∀ a, a ∈ A ↔
          Alternation true (List.replicate k (g (enc a).length)) fun w => V (a, w) = true :=
  Iff.rfl

/-- `SigmaKTIMEGUESS 1 enc t g` is bounded-nondeterminism time `NTIMEGUESS(t, g)`. -/
theorem mem_SigmaKTIMEGUESS_one_iff {α : Type} {enc : α ↪ List Bool} {t g : ℕ → ℕ} {A : Set α} :
    A ∈ SigmaKTIMEGUESS 1 enc t g ↔
      ∃ V : α × List Bool → Bool,
        (∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
          DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
            (fun p => c₁ * t (enc p.1).length + c₂)
            (fun p => s (encProd enc encBits p).length)) ∧
        ∀ a, a ∈ A ↔ ∃ w : List Bool, w.length = g (enc a).length ∧ V (a, w) = true := by
  simp only [mem_SigmaKTIMEGUESS_iff, List.replicate_one, alternation_singleton_true]

/-- Unfold membership in `BPTIMERAND enc t r`. -/
theorem mem_BPTIMERAND_iff {α : Type} {enc : α ↪ List Bool} {t r : ℕ → ℕ} {A : Set α} :
    A ∈ BPTIMERAND enc t r ↔
      ∃ V : α × List Bool → Bool,
        (∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
          DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
            (fun p => c₁ * t (enc p.1).length + c₂)
            (fun p => s (encProd enc encBits p).length)) ∧
        ∀ a, (a ∈ A → 2 * 2 ^ r (enc a).length ≤ 3 * acceptCount V a (r (enc a).length)) ∧
          (a ∉ A → 3 * acceptCount V a (r (enc a).length) ≤ 2 ^ r (enc a).length) :=
  Iff.rfl

/-! ### Bit-string enumeration and space-simulation helpers -/

/-- Space budget for `g n`-bit block enumeration plus Williams's `DTIME(t)` simulation clocked at
the instance length `n`. -/
private abbrev collapseBudget (t g : ℕ → ℕ) (n : ℕ) : ℕ :=
  g n + Nat.sqrt (max n (t n) * (Nat.log2 (max n (t n)) + 1)) + Nat.log2 n

/-- Since `n ≤ max n t`, `⌊log₂ n⌋ ≤ √(max n t · (⌊log₂ (max n t)⌋ + 1))`. -/
private theorem log2_le_sqrt_max_mul_log2_succ (n t : ℕ) :
    Nat.log2 n ≤ Nat.sqrt (max n t * (Nat.log2 (max n t) + 1)) := by
  simp only [Nat.log2_eq_log_two]
  exact Nat.le_sqrt.mpr (Nat.mul_le_mul ((Nat.log_le_self 2 n).trans (le_max_left n t))
    ((Nat.log_mono_right (le_max_left n t)).trans (Nat.le_succ _)))

/-- A space-constructible `g` evaluated at `|enc a|` runs in space `g |enc a|`. -/
private theorem computableInSpace_of_spaceConstructible {α : Type} (enc : α ↪ List Bool)
    {g : ℕ → ℕ} (hg : SpaceConstructible g) :
    ComputableInSpaceWithOutput (fun a : α => g (enc a).length) enc encNat fun a =>
      g (enc a).length :=
  let ⟨_, hO⟩ := hg.computableInO
  (ComputableInSpaceWithOutput.of_inO hO).of_encIn_eq enc fun _ => rfl

/-- Form a fixed-width little-endian bit word in raw `encBits` encoding within a budget covering
its width. -/
@[local fun_prop]
private theorem budget_lowBits_bits {α : Type} {enc : α ↪ List Bool} {width value budget : α → ℕ}
    (hw : ComputableInSpaceWithOutput width enc encNat budget)
    (hv : ComputableInSpaceWithOutput value enc encNat budget) (hWidth : width ≼ budget) :
    ComputableInSpaceWithOutput
      (fun x => Cslib.BitString.lowBits (width x) (value x)) enc encBits budget :=
  ComputableInSpaceWithOutput.budget_comp_linear ComputableInSpaceWithOutput.listToBits
    (ComputableInSpaceWithOutput.budget_lowBits hw hv hWidth)

/-- Williams's square-root-space simulation for a verifier `V` clocked by the instance length
`|enc p.1|` rather than the pair length `|encProd enc encBits p|`. -/
private theorem verifier_inSpace {α : Type} (enc : α ↪ List Bool) {t : ℕ → ℕ}
    {V : α × List Bool → Bool}
    (hV : ∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
      DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
        (fun p => c₁ * t (enc p.1).length + c₂)
        (fun p => s (encProd enc encBits p).length)) :
    ComputableInSpaceWithOutput V (encProd enc encBits) encBool fun p =>
      let x := max (encProd enc encBits p).length (t (enc p.1).length)
      Nat.sqrt (x * (Nat.log2 x + 1)) := by
  classical
  obtain ⟨c₁, c₂, _, k_m, Q, hfinite, M, hM⟩ := hV
  let : Finite Q := hfinite
  let : Fintype Q := Fintype.ofFinite Q
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let x (p : α × List Bool) : ℕ := max (encProd enc encBits p).length (t (enc p.1).length)
  let clock (p : α × List Bool) : ℕ := c₁ * x p + c₂
  have hle (p : α × List Bool) : c₁ * t (enc p.1).length + c₂ ≤ clock p :=
    Nat.add_le_add_right (Nat.mul_le_mul_left c₁ (le_max_right _ _)) c₂
  have hclock (p : α × List Bool) :
      (M.runFrom (Turing.Cfg.init M.q₀ (encProd enc encBits p)) (clock p)).Halted := by
    simpa only [Turing.MultiTapeNTM.initCfg] using ((hM p).runFrom_of_le (hle p)).1
  obtain ⟨simTime, simFactor, k', Q', hfinite', simulator, hsim⟩ :=
    Turing.MultiTapePTM.BlockComputation.Driver.computableInSpace_decision
      (Turing.MultiTapePTM.BlockComputation.InitializedEvaluator.scheduleEvaluator_correct M e)
      Turing.MultiTapePTM.BlockComputation.BalancedParameters.parameters
      (encProd enc encBits) clock hclock
  obtain ⟨C, hC⟩ := williams_driver_space_le k_m (Fintype.card Q) Q c₁ c₂
  refine ⟨simTime, simFactor * C + 1, ⟨k', Q', hfinite', simulator, fun p => ?_⟩, fun p => ?_⟩
  · have h := hsim p
    have hsource := (hM p).runFrom_of_le (hle p)
    simp only [Turing.MultiTapeNTM.initCfg] at hsource
    have hout : decide ((M.runFrom (Turing.Cfg.init M.q₀ (encProd enc encBits p))
        (clock p)).output = [true]) = V p := by
      rw [hsource.2]
      cases hVp : V p <;> simp [indicator, hVp]
    refine ⟨by simpa only [hout] using h.1, h.2.1, h.2.2.mono ?_⟩
    have hmul := Nat.mul_le_mul_left simFactor
      (hC (encProd enc encBits p).length (x p) (le_max_left _ _))
    simp only [clock, x, Nat.mul_add, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc] at hmul ⊢
    omega
  · simp only [encBool_apply, List.length_singleton]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

/-- Elementary upper bound `√(m · (⌊log₂ m⌋ + 1)) ≤ m + 1`. -/
private theorem sqrt_mul_log2_succ_le (m : ℕ) : Nat.sqrt (m * (Nat.log2 m + 1)) ≤ m + 1 := by
  have hlog : Nat.log2 m ≤ m := Nat.log2_eq_log_two ▸ Nat.log_le_self 2 m
  simpa only [Nat.sqrt_eq] using
    Nat.sqrt_le_sqrt (Nat.mul_le_mul (Nat.le_succ m) (Nat.add_le_add_right hlog 1))

/-- On pairs of encoded length `m = 2 * n + 1 + k * gn`, `√(max m tn · (⌊log₂ (max m tn)⌋ + 1))`
is bounded linearly by `gn + √(max n tn · (⌊log₂ (max n tn)⌋ + 1))`. -/
private theorem sqrt_max_pairLen_le (k n tn gn : ℕ) :
    Nat.sqrt (max (2 * n + 1 + k * gn) tn *
      (Nat.log2 (max (2 * n + 1 + k * gn) tn) + 1)) ≤
      (2 * k + 5) * (gn + Nat.sqrt (max n tn * (Nat.log2 (max n tn) + 1))) + 5 := by
  set m := 2 * n + 1 + k * gn
  set x := max m tn
  set u := max n tn
  by_cases htm : m ≤ tn
  · rw [show x = u from (max_eq_right htm).trans (max_eq_right (by omega)).symm]
    exact (Nat.le_add_left _ gn).trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _))
  · rw [show x = m from max_eq_left (by omega)]
    by_cases hg : k * gn ≤ 2 * n + 1
    · have hnu : n ≤ u := le_max_left n tn
      rcases Nat.eq_zero_or_pos u with hu0 | hupos
      · have := sqrt_mul_log2_succ_le m
        omega
      · have hm6 : m ≤ 6 * u := by omega
        have hlog6 : Nat.log2 m ≤ Nat.log2 u + 3 :=
          Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr <| by
            have := Nat.lt_log2_self (n := u)
            rw [show (Nat.log2 u + 3).succ = (Nat.log2 u + 1) + 3 by omega, pow_add]
            omega)
        have hsqrt : Nat.sqrt (m * (Nat.log2 m + 1)) ≤
            5 * (Nat.sqrt (u * (Nat.log2 u + 1)) + 1) := by
          rw [← Nat.sqrt_eq (5 * _)]
          refine Nat.sqrt_le_sqrt ?_
          have hlt : u * (Nat.log2 u + 1) ≤ (Nat.sqrt (u * (Nat.log2 u + 1)) + 1) ^ 2 :=
            Nat.le_of_lt (by simpa only [sq] using Nat.lt_succ_sqrt _)
          calc m * (Nat.log2 m + 1)
              ≤ (6 * u) * (4 * (Nat.log2 u + 1)) := Nat.mul_le_mul hm6 (by omega)
            _ = 24 * (u * (Nat.log2 u + 1)) := by ring
            _ ≤ 25 * (Nat.sqrt (u * (Nat.log2 u + 1)) + 1) ^ 2 := by omega
            _ = _ := by ring
        have := Nat.mul_le_mul (show 5 ≤ 2 * k + 5 by omega)
          (Nat.le_add_left (Nat.sqrt (u * (Nat.log2 u + 1))) gn)
        omega
    · have hsqrt := sqrt_mul_log2_succ_le m
      have hm_le : m ≤ (2 * k) * gn := by rw [Nat.mul_assoc]; omega
      have := Nat.mul_le_mul (show 2 * k ≤ 2 * k + 5 by omega)
        (Nat.le_add_right gn (Nat.sqrt (u * (Nat.log2 u + 1))))
      omega

/-- Guard an instance-clocked verifier by `w.length = k * g |enc a|` in context space
`|encBits w| + collapseBudget t g |enc a|`. -/
private theorem guardedVerifier_inSpace {α : Type} (enc : α ↪ List Bool) (k : ℕ) {t g : ℕ → ℕ}
    (hg : SpaceConstructible g) {V : α × List Bool → Bool}
    (hV : ∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
      DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
        (fun p => c₁ * t (enc p.1).length + c₂)
        (fun p => s (encProd enc encBits p).length)) :
    ComputableInSpaceWithOutput
      (fun p : List Bool × α =>
        if p.1.length = k * g (enc p.2).length then V (p.2, p.1) else false)
      (encProd encBits enc) encBool
      fun p => (encBits p.1).length + collapseBudget t g (enc p.2).length := by
  let B (p : List Bool × α) : ℕ := (encBits p.1).length + collapseBudget t g (enc p.2).length
  have hctx : ComputableInSpaceWithOutput.CoversContext encBits enc B :=
    .of_le fun _ => by dsimp only [B, collapseBudget]; omega
  have hV_flip := (verifier_inSpace enc hV).comp_logSpace
    (encIn := encProd encBits enc) (f := fun p : List Bool × α => (p.2, p.1)) (by logspace)
  have _ : ComputableInSpaceWithOutput (fun p : List Bool × α => p.1.length)
      (encProd encBits enc) encNat B :=
    ComputableInSpaceWithOutput.budget_comp_linear
      ((ComputableInSpaceWithOutput.inputLength encBits).mono_le fun w => Nat.log2_le_self _)
      (ComputableInSpaceWithOutput.budget_registers hctx)
  have _ :=
    ComputableInSpaceWithOutput.budget_ofInput (computableInSpace_of_spaceConstructible enc hg) hctx
    (.of_le fun _ => by dsimp only [B, collapseBudget]; omega)
  have hcond : ComputableInSpaceWithOutput
      (fun p : List Bool × α => decide (p.1.length = k * g (enc p.2).length))
      (encProd encBits enc) encBool B := by space
  refine ((hcond.ite hV_flip (ComputableInSpaceWithOutput.constZero false)).of_enc_eq fun p => by
    by_cases h : p.1.length = k * g (enc p.2).length <;> simp [h]).weaken
    ⟨2 * k + 12, fun p => ?_⟩
  have hlogp := log2_length_encProd_le encBits enc p
  dsimp only [B, collapseBudget] at hlogp ⊢
  set u := g (enc p.2).length + Nat.sqrt (max (enc p.2).length (t (enc p.2).length) *
    (Nat.log2 (max (enc p.2).length (t (enc p.2).length)) + 1))
  by_cases h : p.1.length = k * g (enc p.2).length
  · have hpL : (encProd enc encBits (p.2, p.1)).length =
        2 * (enc p.2).length + 1 + k * g (enc p.2).length := by enc_len [h]
    have hsq := sqrt_max_pairLen_le k (enc p.2).length (t (enc p.2).length) (g (enc p.2).length)
    have hmul := Nat.mul_le_mul_left (2 * k + 5)
      (show u ≤ (encBits p.1).length + (u + Nat.log2 (enc p.2).length) + 1 by omega)
    simp only [h, decide_true, ↓reduceIte, hpL, u] at hmul ⊢
    rw [show 2 * k + 12 = (2 * k + 5) + 7 by omega, Nat.add_mul]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero, Nat.add_mul]
    omega

/-- Executable `j`-block width-`L` alternating quantifier evaluation from prefix `pre`. -/
private def evalAlt (pol : Bool) : ℕ → (List Bool → Bool) → ℕ → List Bool → Bool
  | 0, f, _, pre => f pre
  | j + 1, f, L, pre =>
    if pol then
      (List.range (2 ^ L)).any fun i => evalAlt false j f L (pre ++ Cslib.BitString.lowBits L i)
    else
      !((List.range (2 ^ L)).any fun i =>
        !evalAlt true j f L (pre ++ Cslib.BitString.lowBits L i))

/-- `evalAlt` decides `Alternation` over `j` blocks of width `L`. -/
private theorem evalAlt_eq_true_iff (pol : Bool) (j : ℕ) (f : List Bool → Bool) (L : ℕ)
    (pre : List Bool) :
    evalAlt pol j f L pre = true ↔
      Alternation pol (List.replicate j L) fun v => f (pre ++ v) = true := by
  induction j generalizing pol pre with
  | zero => simp [evalAlt]
  | succ j ih =>
    cases pol
    · simp only [evalAlt, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', List.any_eq_false,
        List.mem_range, Bool.not_eq_false, List.replicate_succ, alternation_false_cons]
      refine ⟨fun hall w hw => ?_, fun hall i _ => (ih true _).mpr ?_⟩
      · have h := (ih true _).mp (hall (Cslib.BitString.lsbValue w)
          (hw ▸ Cslib.BitString.lsbValue_lt w))
        simpa only [hw ▸ Cslib.BitString.lowBits_lsbValue w, List.append_assoc] using h
      · simpa only [List.append_assoc] using
          hall (Cslib.BitString.lowBits L i) (Cslib.BitString.length_lowBits L i)
    · simp only [evalAlt, ↓reduceIte, List.any_eq_true, List.mem_range, List.replicate_succ,
        alternation_true_cons]
      refine ⟨fun ⟨i, _, h⟩ => ⟨_, Cslib.BitString.length_lowBits L i,
        by simpa only [List.append_assoc] using (ih false _).mp h⟩, fun ⟨w, hw, h⟩ => ?_⟩
      refine ⟨Cslib.BitString.lsbValue w, hw ▸ Cslib.BitString.lsbValue_lt w, (ih false _).mpr ?_⟩
      simpa only [hw ▸ Cslib.BitString.lowBits_lsbValue w, List.append_assoc] using h

/-- `evalAlt` evaluates `f` only on strings of length `pre.length + j * L`. -/
private theorem evalAlt_congr {pol : Bool} {j L : ℕ} {f₁ f₂ : List Bool → Bool}
    (pre : List Bool) (h : ∀ w, w.length = pre.length + j * L → f₁ w = f₂ w) :
    evalAlt pol j f₁ L pre = evalAlt pol j f₂ L pre := by
  induction j generalizing pol pre with
  | zero => exact h pre (by omega)
  | succ j ih =>
    have hstep (pol' : Bool) (i : ℕ) :=
      ih (pol := pol') (pre ++ Cslib.BitString.lowBits L i) fun w hw => h w (by
        simp only [List.length_append, Cslib.BitString.length_lowBits] at hw
        rw [Nat.succ_mul]
        omega)
    cases pol <;> simp only [evalAlt, Bool.false_eq_true, ↓reduceIte, hstep]

/-- Context-form space simulation of `evalAlt` by induction on the alternation depth `j`. -/
private theorem evalAlt_inSpace {α : Type} (enc : α ↪ List Bool) {g : ℕ → ℕ}
    (hg : SpaceConstructible g) {S : α → ℕ}
    (hS : ∀ a, g (enc a).length + Nat.log2 (enc a).length ≤ S a)
    {F : List Bool × α → Bool}
    (hF : ComputableInSpaceWithOutput F (encProd encBits enc) encBool
      fun p => (encBits p.1).length + S p.2) :
    ∀ (j : ℕ) (pol : Bool),
      ComputableInSpaceWithOutput
        (fun p : List Bool × α =>
          evalAlt pol j (fun w => F (w, p.2)) (g (enc p.2).length) p.1)
        (encProd encBits enc) encBool
        fun p => (encBits p.1).length + S p.2
  | 0, _ => hF
  | j + 1, pol => by
    let encCtx := encProd encBits enc
    let SCtx (p : List Bool × α) : ℕ := (encBits p.1).length + S p.2
    let SQ (q : ℕ × (List Bool × α)) : ℕ := (encNat q.1).length + SCtx q.2
    have hlogCtx (p : List Bool × α) : Nat.log2 (encCtx p).length ≤ 3 * (SCtx p + 1) := by
      have := log2_length_encProd_le encBits enc p; have := hS p.2
      dsimp only [encCtx, SCtx]; omega
    have hctx : ComputableInSpaceWithOutput.CoversContext encBits enc SCtx :=
      .of_le fun p => by have := hS p.2; dsimp only [SCtx]; omega
    have hctxQ : ComputableInSpaceWithOutput.CoversContext encNat encCtx SQ :=
      ⟨3, fun q => by have := hlogCtx q.2; dsimp only [SQ]; omega⟩
    have hg_le : (fun p : List Bool × α => g (enc p.2).length) ≼ SCtx :=
      .of_le fun p => by have := hS p.2; dsimp only [SCtx]; omega
    have hg_ctx := ComputableInSpaceWithOutput.budget_ofInput
      (computableInSpace_of_spaceConstructible enc hg) hctx hg_le
    have hm := ComputableInSpaceWithOutput.budget_twoPow hg_ctx hg_le
    have _ :=
      ComputableInSpaceWithOutput.budget_ofInput
      (ComputableInSpaceWithOutput.budget_registers hctx) hctxQ
      (.of_le fun _ => Nat.le_add_left _ _)
    have _ :=
      ComputableInSpaceWithOutput.budget_ofInput hg_ctx hctxQ (.of_le fun _ => Nat.le_add_left _ _)
    have _ : (fun q : ℕ × (List Bool × α) => g (enc q.2.2).length) ≼ SQ :=
      .of_le fun q => by have := hS q.2.2; dsimp only [SQ, SCtx]; omega
    have hconcat : ComputableInSpaceWithOutput
        (fun q : ℕ × (List Bool × α) =>
          q.2.1 ++ Cslib.BitString.lowBits (g (enc q.2.2).length) q.1)
        (encProd encNat encCtx) encBits SQ := by space
    have hinner := (evalAlt_inSpace enc hg hS hF j (!pol)).comp_logSpace_context
      (f := fun r : List Bool × (List Bool × α) => (r.1, r.2.2))
      (S := fun p => 3 * (SCtx p + 1)) (by logspace)
      (.of_le fun _ => by dsimp only [SCtx]; omega) hlogCtx
    have hbody :=
      ComputableInSpaceWithOutput.budget_let (S := fun p => 3 * (SCtx p + 1)) hconcat hinner hctxQ
      ⟨3, fun _ => by dsimp only [SQ]; omega⟩
    have hwk : (fun p : List Bool × α => SCtx p + Nat.log2 (encCtx p).length) ≼ SCtx :=
      ⟨4, fun p => by have := hlogCtx p; dsimp only; omega⟩
    cases pol
    · exact ((ComputableInSpaceWithOutput.budget_boolNot
        (hm.anyWith (ComputableInSpaceWithOutput.budget_boolNot hbody))).of_enc_eq
        fun p => by simp [evalAlt]).weaken hwk
    · exact ((hm.anyWith hbody).of_enc_eq fun p => by simp [evalAlt]).weaken hwk

/-! ### Unconditional space collapses -/

/-- **Space collapse for `ΣₖTIMEGUESS(t, g)`**: `k` alternating `g n`-bit blocks with an
instance-clocked `O(t n)` verifier run in space `O(g n + √(n' log₂ n'))` (`n' = max n (t n)`). -/
theorem SigmaKTIMEGUESS_subset_DSPACE {α : Type} (enc : α ↪ List Bool) (k : ℕ)
    {t g : ℕ → ℕ} (hg : SpaceConstructible g) :
    SigmaKTIMEGUESS k enc t g ⊆
      DSPACE enc (fun n =>
        g n + Nat.sqrt (max n (t n) * (Nat.log2 (max n (t n)) + 1))) := by
  rintro A ⟨V, hV, hA⟩
  let S (a : α) : ℕ := collapseBudget t g (enc a).length
  let F (p : List Bool × α) : Bool :=
    if p.1.length = k * g (enc p.2).length then V (p.2, p.1) else false
  have heval := evalAlt_inSpace enc hg (S := S) (fun _ => by dsimp only [S, collapseBudget]; omega)
    (guardedVerifier_inSpace enc k hg hV) k true
  have hdec : ComputableInSpaceWithOutput
      (fun a : α => evalAlt true k (fun w => F (w, a)) (g (enc a).length) []) enc encBool S :=
    (heval.comp_logSpace (f := fun a : α => ([], a)) (by logspace)).weaken
      ⟨2, fun _ => by dsimp only [S, collapseBudget]; enc_len⟩
  have hset : A = {a | evalAlt true k (fun w => F (w, a)) (g (enc a).length) [] = true} := by
    ext a
    change a ∈ A ↔ evalAlt true k (fun w => F (w, a)) (g (enc a).length) [] = true
    rw [hA a, evalAlt_congr [] (f₂ := fun w => V (a, w)) fun w hw => by
      simp only [List.length_nil, zero_add] at hw; simp [F, hw], evalAlt_eq_true_iff]
    simp only [List.nil_append]
  rw [hset]
  exact DSPACE_mono_of_le_mul_add (C := 2) (fun n => by
    have hlog := log2_le_sqrt_max_mul_log2_succ n (t n)
    dsimp only [collapseBudget] at hlog ⊢; omega)
    (setOf_mem_DSPACE_of_computableInSpace (s := collapseBudget t g) hdec fun _ => le_rfl)

/-- Majority-acceptance decider over `r |enc a|`-bit strings for any instance-clocked verifier `V`,
without requiring a promise gap. -/
private theorem majorityAcceptCount_inSpace {α : Type} (enc : α ↪ List Bool)
    {t r : ℕ → ℕ} (hr : SpaceConstructible r) {V : α × List Bool → Bool}
    (hV : ∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
      DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
        (fun p => c₁ * t (enc p.1).length + c₂)
        (fun p => s (encProd enc encBits p).length)) :
    ComputableInSpaceWithOutput
      (fun a : α => decide (2 ^ r (enc a).length < 2 * acceptCount V a (r (enc a).length)))
      enc encBool (fun a => collapseBudget t r (enc a).length) := by
  let S (a : α) : ℕ := collapseBudget t r (enc a).length
  let SQ (q : ℕ × α) : ℕ := (encNat q.1).length + S q.2
  have hS (a : α) : r (enc a).length + Nat.log2 (enc a).length ≤ S a := by
    dsimp only [S, collapseBudget]; omega
  have hctx : ComputableInSpaceWithOutput.CoversContext encNat enc SQ :=
    .of_le fun q => by have := hS q.2; dsimp only [SQ]; omega
  have hr_le : (fun a : α => r (enc a).length) ≼ S := .of_le fun a => by have := hS a; omega
  have hm := ComputableInSpaceWithOutput.budget_twoPow
    ((computableInSpace_of_spaceConstructible enc hr).weaken hr_le) hr_le
  have hrQ : (fun q : ℕ × α => r (enc q.2).length) ≼ SQ :=
    .of_le fun q => by have := hS q.2; dsimp only [SQ]; omega
  have _ := ComputableInSpaceWithOutput.budget_ofInput
    (computableInSpace_of_spaceConstructible enc hr) hctx hrQ
  have hlow : ComputableInSpaceWithOutput
      (fun q : ℕ × α => Cslib.BitString.lowBits (r (enc q.2).length) q.1)
      (encProd encNat enc) encBits SQ := by space
  have hp := ComputableInSpaceWithOutput.budget_let hlow (guardedVerifier_inSpace enc 1 hr hV) hctx
    (.of_le fun _ => Nat.le_add_left _ _)
  refine ((hm.majorityWith hp).weaken
    ⟨2, fun a => by have := hS a; dsimp only [S] at this ⊢; omega⟩).of_enc_eq fun a => ?_
  refine congrArg (fun m => encBool (decide (2 ^ r (enc a).length < 2 * m))) ?_
  set L := r (enc a).length
  rw [List.countP_congr (q := fun i => V (a, Cslib.BitString.lowBits L i)) fun i _ => by simp [L],
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    show ((List.range (2 ^ L)).filter fun i => V (a, Cslib.BitString.lowBits L i)).toFinset =
      (Finset.range (2 ^ L)).filter fun i => V (a, Cslib.BitString.lowBits L i) = true by
      ext; simp, Finset.card_filter, ← Fin.sum_univ_eq_sum_range, acceptCount, Finset.card_filter]
  rw [← (Cslib.BitString.equivFin L).symm.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [Cslib.BitString.lowBits_eq_ofFn_equivFin_symm]

/-- **Space collapse for `BPTIMERAND(t, r)`**: two-sided bounded-error instance-clocked `O(t n)`
verifiers over `r n`-bit random strings run in space `O(r n + √(n' log₂ n'))`
(`n' = max n (t n)`). -/
theorem BPTIMERAND_subset_DSPACE {α : Type} (enc : α ↪ List Bool)
    {t r : ℕ → ℕ} (hr : SpaceConstructible r) :
    BPTIMERAND enc t r ⊆
      DSPACE enc (fun n =>
        r n + Nat.sqrt (max n (t n) * (Nat.log2 (max n (t n)) + 1))) := by
  rintro A ⟨V, hV, hA⟩
  have hmaj := majorityAcceptCount_inSpace enc hr hV
  have hset : A = {a | decide (2 ^ r (enc a).length < 2 * acceptCount V a (r (enc a).length)) =
      true} := by
    ext a
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq]
    have := Nat.two_pow_pos (r (enc a).length)
    exact ⟨fun ha => by have := (hA a).1 ha; omega,
      fun hlt => by by_contra hna; have := (hA a).2 hna; omega⟩
  rw [hset]
  exact DSPACE_mono_of_le_mul_add (C := 2) (fun n => by
    have := log2_le_sqrt_max_mul_log2_succ n (t n)
    dsimp only [collapseBudget] at this ⊢; omega)
    (setOf_mem_DSPACE_of_computableInSpace (s := collapseBudget t r) hmaj fun _ => le_rfl)

/-! ### Prefix-locality bounds ruling out superlinear witness/randomness smuggling -/

/-- A verifier halting in `c₁ * t |x| + c₂` steps on `frame x ++ w` depends only on the first
`c₁ * t |x| + c₂` bits of `w`. -/
private theorem verifier_eq_take_of_time {t : ℕ → ℕ} {V : List Bool × List Bool → Bool}
    {c₁ c₂ : ℕ} {s : ℕ → ℕ}
    (hV : DecidableInTimeAndSpace {p : List Bool × List Bool | V p = true}
      (encProd encBits encBits) (fun p => c₁ * t (encBits p.1).length + c₂)
      (fun p => s (encProd encBits encBits p).length))
    (x w : List Bool) :
    V (x, w) = V (x, w.take (c₁ * t x.length + c₂)) := by
  obtain ⟨k_m, Q, _, M, hM⟩ := hV
  set T := c₁ * t x.length + c₂
  have h1 := (hM (x, w)).runFrom_of_le le_rfl
  have h2 := (hM (x, w.take T)).runFrom_of_le le_rfl
  have hsplit : encProd encBits encBits (x, w) =
      encProd encBits encBits (x, w.take T) ++ w.drop T := by
    simp only [encProd_apply, encBits_apply, List.append_assoc, List.take_append_drop]
  rcases le_or_gt w.length T with hle | hlt
  · rw [List.take_of_length_le hle]
  · have hlen : T ≤ (encProd encBits encBits (x, w.take T)).length := by
      enc_len [List.length_take, Nat.min_eq_left hlt.le]
    have hmatch := Turing.MultiTapeTM.matches_runFrom_append M
      (encProd encBits encBits (x, w.take T)) (w.drop T) hlen
    rw [← hsplit] at hmatch
    have hind := List.singleton_injective (h2.2.symm.trans (hmatch.output.trans h1.2))
    cases hVw : V (x, w) <;> cases hVt : V (x, w.take T) <;>
      simp [indicator, hVw, hVt] at hind ⊢

/-- `DSPACE encBits (fun n => n)` is closed under modifying finitely many inputs (all strings below
a fixed length `N₀`). -/
private theorem mem_DSPACE_id_of_eq_of_length_ge {A B : Set (List Bool)} {N₀ : ℕ}
    (hB : B ∈ DSPACE encBits (fun n => n))
    (heq : ∀ x : List Bool, N₀ ≤ x.length → (x ∈ A ↔ x ∈ B)) :
    A ∈ DSPACE encBits (fun n => n) := by
  classical
  have hfin : {x : List Bool | x.length < N₀ ∧ x ∈ A}.Finite :=
    (Set.finite_iUnion fun m : Fin N₀ => List.finite_length_eq Bool m.val).subset
      fun x hx => Set.mem_iUnion.mpr ⟨⟨x.length, hx.1⟩, rfl⟩
  let L : List (List Bool) := hfin.toFinset.toList
  have hL_inSpace : ∀ M : List (List Bool),
      ComputableInSpaceWithOutput (fun x : List Bool => decide (x ∈ M)) encBits encBool
        (fun x => x.length) := by
    intro M
    have _ : (fun x : List Bool => (encBits x).length) ≼ fun x => x.length := .of_le fun _ => le_rfl
    induction M with
    | nil =>
      change ComputableInSpaceWithOutput (fun _ : List Bool => false) encBits encBool
        (fun x => x.length)
      space
    | cons w ws ih =>
      have : ComputableInSpaceWithOutput (fun x : List Bool => decide (x = w) || decide (x ∈ ws))
          encBits encBool (fun x => x.length) := by space
      exact this.of_enc_eq fun x => by simp only [List.mem_cons, Bool.decide_or]
  have _ :
    ComputableInSpaceWithOutput (fun x : List Bool => x.length) encBits encNat
    (fun x => x.length) :=
    (ComputableInSpaceWithOutput.inputLength encBits).mono_le fun x => Nat.log2_le_self x.length
  have _ := hL_inSpace L
  have _ : ComputableInSpaceWithOutput (indicator B) encBits encBool (fun x => x.length) :=
    let ⟨_, hO⟩ := computableInO_indicator_of_mem_DSPACE hB
    ComputableInSpaceWithOutput.of_inO hO
  have hdecA : ComputableInSpaceWithOutput
      (fun x : List Bool => if x.length < N₀ then decide (x ∈ L) else indicator B x)
      encBits encBool (fun x => x.length) := by space
  have hset : A = {x | (if x.length < N₀ then decide (x ∈ L) else indicator B x) = true} := by
    ext x
    by_cases hx : x.length < N₀
    · simp [L, hx]
    · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, heq x (by omega), indicator]
      split_ifs with h <;> simp [h]
  rw [hset]
  exact setOf_mem_DSPACE_of_computableInSpace hdecA fun _ => le_rfl

/-- **No time smuggling in `SigmaKTIMEGUESS 1` (`NTIMEGUESS`):** a linear-time verifier clocked at
instance length `n` cannot exploit superlinear guess lengths `g` (such as `g n = 2 ^ (2 ^ n)`),
so `SigmaKTIMEGUESS 1 encBits id g ⊆ DSPACE encBits (fun n => n)`. -/
theorem SigmaKTIMEGUESS_one_id_subset_DSPACE_id_of_eventually_le {g : ℕ → ℕ}
    (hg : ∀ c₁ c₂, ∀ᶠ n in atTop, c₁ * n + c₂ ≤ g n) :
    SigmaKTIMEGUESS 1 encBits id g ⊆ DSPACE encBits (fun n => n) := by
  rintro A hA
  obtain ⟨V, ⟨c₁, c₂, s, hV⟩, hmem⟩ := mem_SigmaKTIMEGUESS_one_iff.mp hA
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hg c₁ c₂)
  let g' (n : ℕ) : ℕ := c₁ * n + c₂
  let B : Set (List Bool) := {x | ∃ w : List Bool, w.length = g' x.length ∧ V (x, w) = true}
  have hB_mem : B ∈ SigmaKTIMEGUESS 1 encBits id g' :=
    mem_SigmaKTIMEGUESS_one_iff.mpr ⟨V, ⟨c₁, c₂, s, hV⟩, fun _ => Iff.rfl⟩
  have hg'_sc : SpaceConstructible g' :=
    (spaceConstructible_id.const_mul c₁).add (spaceConstructible_const c₂)
  have hB_sp : B ∈ DSPACE encBits (fun n => n) := by
    refine DSPACE_mono_of_le_mul_add (C := c₁ + c₂ + 2) (fun n => ?_)
      (SigmaKTIMEGUESS_subset_DSPACE encBits 1 hg'_sc hB_mem)
    have hsqrt := sqrt_mul_log2_succ_le n
    simp only [id_eq, max_self, g', Nat.add_mul]
    omega
  refine mem_DSPACE_id_of_eq_of_length_ge (N₀ := N₀) hB_sp fun x hx => ?_
  rw [hmem x]
  have hle : g' x.length ≤ g x.length := hN₀ x.length hx
  constructor
  · rintro ⟨w, hw, hVw⟩
    refine ⟨w.take (g' x.length),
      by simp only [List.length_take, hw, encBits_apply, Nat.min_eq_left hle], ?_⟩
    simpa [g', id_eq] using (verifier_eq_take_of_time hV x w).symm.trans hVw
  · rintro ⟨w', hw', hVw'⟩
    let w := w' ++ List.replicate (g x.length - g' x.length) false
    have htake : w.take (g' x.length) = w' := by simp only [w, ← hw', List.take_left]
    refine ⟨w, by enc_len [w, hw'], ?_⟩
    exact (show V (x, w) = V (x, w') by
      simpa only [g', id_eq, htake] using verifier_eq_take_of_time hV x w).trans hVw'

/-- **No time smuggling in `BPTIMERAND`:** a linear-time verifier clocked at instance length `n`
cannot exploit superlinear randomness lengths `r` (such as `r n = 2 ^ (2 ^ n)`), so
`BPTIMERAND encBits id r ⊆ DSPACE encBits (fun n => n)`. -/
theorem BPTIMERAND_id_subset_DSPACE_id_of_eventually_le {r : ℕ → ℕ}
    (hr : ∀ c₁ c₂, ∀ᶠ n in atTop, c₁ * n + c₂ ≤ r n) :
    BPTIMERAND encBits id r ⊆ DSPACE encBits (fun n => n) := by
  rintro A ⟨V, ⟨c₁, c₂, s, hV⟩, hmem⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hr c₁ c₂)
  let r' (n : ℕ) : ℕ := c₁ * n + c₂
  have hr'_sc : SpaceConstructible r' :=
    (spaceConstructible_id.const_mul c₁).add (spaceConstructible_const c₂)
  have hmaj := majorityAcceptCount_inSpace encBits hr'_sc ⟨c₁, c₂, s, hV⟩
  let B : Set (List Bool) := {x | decide (2 ^ r' x.length < 2 * acceptCount V x (r' x.length)) =
      true}
  have hB_sp : B ∈ DSPACE encBits (fun n => n) := by
    refine DSPACE_mono_of_le_mul_add (C := c₁ + c₂ + 3) (fun n => ?_)
      (setOf_mem_DSPACE_of_computableInSpace (s := collapseBudget id r') hmaj fun _ => le_rfl)
    have hlog := Nat.log2_le_self n
    have hsqrt := sqrt_mul_log2_succ_le n
    simp only [collapseBudget, id_eq, max_self, r', Nat.add_mul]
    omega
  refine mem_DSPACE_id_of_eq_of_length_ge (N₀ := N₀) hB_sp fun x hx => ?_
  have hle : r' x.length ≤ r x.length := hN₀ x.length hx
  have hcnt : acceptCount V x (r x.length) =
      2 ^ (r x.length - r' x.length) * acceptCount V x (r' x.length) := by
    rw [acceptCount, acceptCount, ← Cslib.BitString.card_filter_take hle fun w => V (x, w) = true]
    congr 1; ext w
    simpa [r', id_eq] using verifier_eq_take_of_time hV x (List.ofFn w)
  have hpow : 2 ^ r x.length = 2 ^ (r x.length - r' x.length) * 2 ^ r' x.length := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hpos : 0 < 2 ^ (r x.length - r' x.length) := Nat.two_pow_pos _
  have hpos' : 0 < 2 ^ r' x.length := Nat.two_pow_pos _
  simp only [B, Set.mem_ofPred_eq, decide_eq_true_eq]
  refine ⟨fun ha => ?_, fun hlt => ?_⟩
  · have h1 := (hmem x).1 ha
    rw [encBits_apply, hpow, hcnt, Nat.mul_left_comm 2, Nat.mul_left_comm 3] at h1
    have := Nat.le_of_mul_le_mul_left h1 hpos
    omega
  · by_contra hna
    have h1 := (hmem x).2 hna
    rw [encBits_apply, hpow, hcnt, Nat.mul_left_comm 3] at h1
    have := Nat.le_of_mul_le_mul_left h1 hpos
    omega

/-! ### General and linear-space strict separations -/

/-- Shared space-hierarchy step separating
`DSPACE (g + √(max n (t n) · (⌊log₂ (max n (t n))⌋ + 1)))` from `DSPACE s`. -/
private theorem DSPACE_add_sqrt_ssubset_DSPACE {t g s : ℕ → ℕ}
    (hs : SpaceConstructible s)
    (hg_dom : ∀ c, ∀ᶠ n in atTop, c * g n + c ≤ s n)
    (ht_dom : ∀ c, ∀ᶠ n in atTop,
      c * (max n (t n) * (Nat.log2 (max n (t n)) + 1)) + c ≤ s n ^ 2) :
    DSPACE encBits (fun n => g n + Nat.sqrt (max n (t n) * (Nat.log2 (max n (t n)) + 1))) ⊂
      DSPACE encBits s := by
  have hsqrt := eventually_mul_sqrt_add_le_of_mul_add_le_sq ht_dom
  obtain ⟨c₀, hs', hlog', hEq⟩ := exists_shift_of_eventually_log2_le hs
    ((hsqrt 1).mono fun n _ => (log2_le_sqrt_max_mul_log2_succ n (t n)).trans (by omega))
  refine lt_of_lt_of_eq (DSPACE_ssubset_DSPACE hs' hlog' fun c => ?_) hEq
  filter_upwards [hg_dom (2 * c), hsqrt (2 * c)] with n hng hns
  rw [Nat.mul_add]
  rw [Nat.two_mul, Nat.add_mul] at hng hns
  omega

/-- **General strict separation for `ΣₖTIMEGUESS(t, g)`**: holds whenever `g, s` are
space-constructible, `g = o(s)`, and `max n (t n) · (⌊log₂ (max n (t n))⌋ + 1) = o(s ^ 2)`. -/
theorem SigmaKTIMEGUESS_ssubset_DSPACE {k : ℕ} {t g s : ℕ → ℕ}
    (hg : SpaceConstructible g) (hs : SpaceConstructible s)
    (hg_dom : ∀ c, ∀ᶠ n in atTop, c * g n + c ≤ s n)
    (ht_dom : ∀ c, ∀ᶠ n in atTop,
      c * (max n (t n) * (Nat.log2 (max n (t n)) + 1)) + c ≤ s n ^ 2) :
    SigmaKTIMEGUESS k encBits t g ⊂ DSPACE encBits s :=
  (SigmaKTIMEGUESS_subset_DSPACE encBits k hg).trans_ssubset
    (DSPACE_add_sqrt_ssubset_DSPACE hs hg_dom ht_dom)

/-- **General strict separation for `BPTIMERAND(t, r)`**: holds whenever `r, s` are
space-constructible, `r = o(s)`, and `max n (t n) · (⌊log₂ (max n (t n))⌋ + 1) = o(s ^ 2)`. -/
theorem BPTIMERAND_ssubset_DSPACE {t r s : ℕ → ℕ}
    (hr : SpaceConstructible r) (hs : SpaceConstructible s)
    (hr_dom : ∀ c, ∀ᶠ n in atTop, c * r n + c ≤ s n)
    (ht_dom : ∀ c, ∀ᶠ n in atTop,
      c * (max n (t n) * (Nat.log2 (max n (t n)) + 1)) + c ≤ s n ^ 2) :
    BPTIMERAND encBits t r ⊂ DSPACE encBits s :=
  (BPTIMERAND_subset_DSPACE encBits hr).trans_ssubset
    (DSPACE_add_sqrt_ssubset_DSPACE hs hr_dom ht_dom)

/-- **Linear-space separation for `ΣₖTIMEGUESS(⌊n ^ (2 - ε)⌋₊, g)`** (`ε > 0`,
space-constructible `g = o(n)`). -/
theorem SigmaKTIMEGUESS_rpow_sub_ssubset_DSPACE_id (k : ℕ) {g : ℕ → ℕ}
    (hg : SpaceConstructible g) (hg_dom : ∀ c, ∀ᶠ n in atTop, c * g n + c ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    SigmaKTIMEGUESS k encBits (fun n => ⌊(n : ℝ) ^ (2 - ε)⌋₊) g ⊂ DSPACE encBits (fun n => n) :=
  SigmaKTIMEGUESS_ssubset_DSPACE hg spaceConstructible_id hg_dom
    (eventually_rpow_lt_two_mul_log2_le_sq (s := id) (Eventually.of_forall fun _ => le_rfl)
      (sub_lt_self 2 hε))

/-- **Linear-space separation for `BPTIMERAND(⌊n ^ (2 - ε)⌋₊, r)`** (`ε > 0`,
space-constructible `r = o(n)`). -/
theorem BPTIMERAND_rpow_sub_ssubset_DSPACE_id {r : ℕ → ℕ}
    (hr : SpaceConstructible r) (hr_dom : ∀ c, ∀ᶠ n in atTop, c * r n + c ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    BPTIMERAND encBits (fun n => ⌊(n : ℝ) ^ (2 - ε)⌋₊) r ⊂ DSPACE encBits (fun n => n) :=
  BPTIMERAND_ssubset_DSPACE hr spaceConstructible_id hr_dom
    (eventually_rpow_lt_two_mul_log2_le_sq (s := id) (Eventually.of_forall fun _ => le_rfl)
      (sub_lt_self 2 hε))

/-- **Linear-space separation for `ΣₖTIMEGUESS(n ^ 2 / (⌊log₂ n⌋ + 1) ^ 2, g)`**
(space-constructible `g = o(n)`). -/
theorem SigmaKTIMEGUESS_sq_div_log2_sq_ssubset_DSPACE_id (k : ℕ) {g : ℕ → ℕ}
    (hg : SpaceConstructible g) (hg_dom : ∀ c, ∀ᶠ n in atTop, c * g n + c ≤ n) :
    SigmaKTIMEGUESS k encBits (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2) g ⊂
      DSPACE encBits (fun n => n) :=
  SigmaKTIMEGUESS_ssubset_DSPACE hg spaceConstructible_id hg_dom
    (eventually_sq_div_log2_sq_mul_log2_le_sq (s := id) (Eventually.of_forall fun _ => le_rfl))

/-- **Linear-space separation for `BPTIMERAND(n ^ 2 / (⌊log₂ n⌋ + 1) ^ 2, r)`**
(space-constructible `r = o(n)`). -/
theorem BPTIMERAND_sq_div_log2_sq_ssubset_DSPACE_id {r : ℕ → ℕ}
    (hr : SpaceConstructible r) (hr_dom : ∀ c, ∀ᶠ n in atTop, c * r n + c ≤ n) :
    BPTIMERAND encBits (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2) r ⊂
      DSPACE encBits (fun n => n) :=
  BPTIMERAND_ssubset_DSPACE hr spaceConstructible_id hr_dom
    (eventually_sq_div_log2_sq_mul_log2_le_sq (s := id) (Eventually.of_forall fun _ => le_rfl))

end Cslib.Complexity
