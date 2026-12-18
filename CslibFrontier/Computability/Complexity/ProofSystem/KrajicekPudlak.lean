/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.ProofSystem
public import CslibFrontier.Computability.Complexity.ProofSystem.Optimal
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.ProofSystem.Automatability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked

/-!
# Krajíček–Pudlák (1989): optimal and p-optimal proof systems from exponential collapses

This module proves the sufficiency theorems of Krajíček and Pudlák [KrajicekPudlak1989] for
propositional proof systems of `UNSAT` (matching
`CslibFrontier/Computability/Complexity/ProofSystem/Optimal.lean`; whereas [KrajicekPudlak1989]
states the results for propositional tautologies `TAUT`, the formalization works with unsatisfiable
CNF formulas `UNSAT` encoded via `encCNF`):

* If `NE` is closed under complement (`NE = coNE`), then `UNSAT` has an **optimal** Cook–Reckhow
  proof system (`Cslib.Complexity.ProofSystem.exists_isOptimal_UNSAT_of_NE_eq_coNE`).
* If `E = NE`, then `UNSAT` has a **p-optimal** Cook–Reckhow proof system
  (`Cslib.Complexity.ProofSystem.exists_isPOptimal_UNSAT_of_E_eq_NE`).

## Construction overview

Internally, we define a binary-budget soundness language `GoodDesc := BadDescᶜ` over pairs
`⟨d : Universal.Desc, b : ℕ⟩` encoded with binary `b : encNat` (`encDescBudget`). A word `z`
decoding to `(d, b)` belongs to `BadDesc` when some certificate `w` of length `3 * b + 1` encodes
a proof `π = unframe w` (`|π| ≤ b`) and satisfying assignment `α = dropFrame w` such that
`Universal.runWord d π b = some o` for a canonical `encCNF` string `o` with
`SAT.verifier (cnfDecoder.decode o, α) = true`.

Because `b < 2 ^ |z|`, the certificate length `3 * b + 1` is computable in unary in time
`2 ^ O(|z|)`, and capping `b` by `|w|` inside `badCheck` makes the verifier polynomial-time on
`(z, w)` via `Universal.computableInPolyTime_runWord`, placing `BadDesc ∈ NE encBits` via
`setOf_exists_mem_NTIME`.

* Under `NE = coNE`, `GoodDesc ∈ NE encBits` admits a linear-time verifier `V` with certificates
  of length `L = c * 2 ^ (k * |z|) + c`. For any fixed proof system `Q`, its description `d_Q` has
  constant length and `|encNat b| ≤ log₂ b + 1`, so `L` is polynomial in `b` (hence in `|π|`).
  The universal proof system takes unary-budget tuples `(d, π, b, w)`, verifies
  `L ≤ |w|` in binary and `V (z, w) = true`, and runs `Universal.runWord d π b`.
* Under `E = NE`, `GoodDesc ∈ E encBits` has a deterministic decider `d_Good` running in time
  `C_g * (2 ^ (k * |z|) + 1)`. The universal p-optimal proof system takes unary-clock tuples
  `(d, π, b, clock)` and checks `Universal.runBool d_Good z clock = some true`. For
  any fixed `Q`, the required unary `clock` is bounded by a fixed polynomial in `|π|`, yielding a
  polynomial-time translation `t_Q`.

## Main results

* `Cslib.Complexity.ProofSystem.exists_isOptimal_UNSAT_of_NE_eq_coNE`:
  `NE = coNE → ∃ P : ProofSystem encCNF UNSAT, P.IsOptimal` [KrajicekPudlak1989].
* `Cslib.Complexity.ProofSystem.exists_isPOptimal_UNSAT_of_E_eq_NE`:
  `E = NE → ∃ P : ProofSystem encCNF UNSAT, P.IsPOptimal` [KrajicekPudlak1989].

## References

* [J. Krajíček, P. Pudlák, *Propositional proof systems, the consistency of first order theories
  and the complexity of computations*][KrajicekPudlak1989].
* [J. Krajíček, *The Cook-Reckhow definition*][Krajicek2019].
-/

public section

namespace Cslib.Complexity.ProofSystem

open Cslib.Logic.PL _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal


/-! ### Part 1: Structured encodings and decoders -/

/-- A machine description paired with a step and proof-length budget (encoded in binary). -/
private structure DescBudget where
  /-- Universal description of a deterministic multi-tape machine. -/
  desc : Desc
  /-- Upper bound on both proof length and simulation steps (binary encoded). -/
  budget : ℕ

/-- Framed `eDesc` followed by binary `encNat`, encoding `DescBudget`. -/
private enc_structure encDescBudget : DescBudget where
  desc : eDesc,
  budget : encNat

/-- Total polynomial-time decoder for `encDescBudget`. -/
private def descBudgetDecoder : Decoder encDescBudget :=
  (Decoder.pair descDecoder Decoder.nat).map
    (fun p => ⟨p.1, p.2⟩) (fun x => (x.desc, x.budget))
    (fun ⟨_, _⟩ => rfl) (fun ⟨_, _⟩ => rfl)

/-- Proof format for the universal optimal proof system: a machine description, an inner proof,
a unary step/length budget, and a soundness certificate for `GoodDesc`. -/
private structure OptProof where
  /-- Universal description of a candidate proof system. -/
  desc : Desc
  /-- Proof string fed to `desc`. -/
  proof : List Bool
  /-- Step and length budget (unary encoded). -/
  budget : ℕ
  /-- Certificate witnessing `encDescBudget ⟨desc, budget⟩ ∈ GoodDesc`. -/
  witness : List Bool

/-- Framed encoding of `OptProof`, with `budget` in unary. -/
private enc_structure encOptProof : OptProof where
  desc : eDesc,
  proof : encBits,
  budget : encUnary,
  witness : encBits

/-- Total polynomial-time decoder for `encOptProof`. -/
private def optProofDecoder : Decoder encOptProof :=
  (Decoder.pair descDecoder
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.unary Decoder.bits))).map
    (fun ⟨d, p, b, w⟩ => ⟨d, p, b, w⟩)
    (fun x => (x.desc, x.proof, x.budget, x.witness))
    (fun ⟨_, _, _, _⟩ => rfl) (fun ⟨_, _, _, _⟩ => rfl)

/-- Proof format for the universal p-optimal proof system: a machine description, an inner proof,
a unary step/length budget, and a unary clock for the deterministic `GoodDesc` decider. -/
private structure POptProof where
  /-- Universal description of a candidate proof system. -/
  desc : Desc
  /-- Proof string fed to `desc`. -/
  proof : List Bool
  /-- Step and length budget (unary encoded). -/
  budget : ℕ
  /-- Step budget for the deterministic `GoodDesc` decider (unary encoded). -/
  clock : ℕ

/-- Framed encoding of `POptProof`, with both `budget` and `clock` in unary. -/
private enc_structure encPOptProof : POptProof where
  desc : eDesc,
  proof : encBits,
  budget : encUnary,
  clock : encUnary

/-- Total polynomial-time decoder for `encPOptProof`. -/
private def pOptProofDecoder : Decoder encPOptProof :=
  (Decoder.pair descDecoder
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.unary Decoder.unary))).map
    (fun ⟨d, p, b, c⟩ => ⟨d, p, b, c⟩)
    (fun x => (x.desc, x.proof, x.budget, x.clock))
    (fun ⟨_, _, _, _⟩ => rfl) (fun ⟨_, _, _, _⟩ => rfl)

/-! ### Part 2: Length bounds and the bounded-budget soundness language `GoodDesc` -/

private theorem decoded_budget_lt_two_pow (z : List Bool) :
    (descBudgetDecoder.decode z).budget < 2 ^ z.length := by
  change ofBits (dropDelimited z) < 2 ^ z.length
  exact (ofBits_lt_two_pow (dropDelimited z)).trans_le
    (Nat.pow_le_pow_right (by norm_num) (length_dropDelimited_le z))

private theorem two_pow_length_encNat_le (b : ℕ) : 2 ^ (encNat b).length ≤ 2 * b + 1 := by
  by_cases hb : b = 0
  · subst hb; simp [encNat_apply]
  · have hlog : (encNat b).length ≤ Nat.log2 b + 1 := length_encNat_le_log2 le_rfl
    have hpow : 2 ^ Nat.log2 b ≤ b := Nat.log2_self_le hb
    calc 2 ^ (encNat b).length
        ≤ 2 ^ (Nat.log2 b + 1) := Nat.pow_le_pow_right (by norm_num) hlog
      _ = 2 * 2 ^ Nat.log2 b := by rw [pow_succ']
      _ ≤ 2 * b := Nat.mul_le_mul_left 2 hpow
      _ ≤ 2 * b + 1 := Nat.le_succ _

private theorem two_pow_mul_length_encDescBudget_le (k : ℕ) (d : Desc) (b : ℕ) :
    2 ^ (k * (encDescBudget ⟨d, b⟩).length) ≤
      2 ^ (k * (2 * (eDesc d).length + 1)) * (2 * b + 1) ^ k := by
  have hlen : (encDescBudget ⟨d, b⟩).length = 2 * (eDesc d).length + 1 + (encNat b).length := by
    change (encProd eDesc encNat (d, b)).length = _
    exact length_encProd eDesc encNat (d, b)
  rw [hlen, Nat.mul_add, pow_add]
  refine Nat.mul_le_mul_left _ ?_
  calc 2 ^ (k * (encNat b).length)
      = (2 ^ (encNat b).length) ^ k := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ (2 * b + 1) ^ k := Nat.pow_le_pow_left (two_pow_length_encNat_le b) k

/-- Polynomial-time check on `(z, w)` testing whether `w` witnesses that `(d, b)` decoded from `z`
outputs a satisfiable canonical CNF formula within `min |w| b` steps. -/
private def badCheck (p : List Bool × List Bool) : Bool :=
  let db := descBudgetDecoder.decode p.1
  let bu := min p.2.length db.budget
  let π := undelimit p.2
  let α := dropDelimited p.2
  let res := runWord db.desc π bu
  decide (π.length ≤ bu) && res.isSome &&
    decide (encCNF (cnfDecoder.decode (res.getD [])) = res.getD []) &&
    SAT.verifier (cnfDecoder.decode (res.getD []), α)

/-- Bounded-budget unsoundness language: words `z` decoding to `(d, b)` admitting a certificate
`w` of length `3 * b + 1` accepted by `badCheck`. -/
private def BadDesc : Set (List Bool) :=
  {z | ∃ w : List Bool, w.length = 3 * (descBudgetDecoder.decode z).budget + 1 ∧
    badCheck (z, w) = true}

/-- Bounded-budget soundness language `BadDescᶜ`. -/
private def GoodDesc : Set (List Bool) := BadDescᶜ

private theorem computableInPolyTime_badCheck :
    ComputableInPolyTime badCheck (encProd encBits encBits) encBool := by
  let encIn := encProd encBits encBits
  have hz : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) encIn encBits := .fst _ _
  have hw : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) encIn encBits := .snd _ _
  have hdb : ComputableInPolyTime (fun p : List Bool × List Bool => descBudgetDecoder.decode p.1)
      encIn encDescBudget := descBudgetDecoder.computableInPolyTime.comp hz
  have hd : ComputableInPolyTime
      (fun p : List Bool × List Bool => (descBudgetDecoder.decode p.1).desc) encIn eDesc :=
    encDescBudget_desc_polyTime hdb
  have hb : ComputableInPolyTime
      (fun p : List Bool × List Bool => (descBudgetDecoder.decode p.1).budget) encIn encNat :=
    encDescBudget_budget_polyTime hdb
  have hbu : ComputableInPolyTime
      (fun p : List Bool × List Bool => min p.2.length (descBudgetDecoder.decode p.1).budget)
      encIn encUnary :=
    ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.length_bits.comp hw) hb
  have hπ : ComputableInPolyTime (fun p : List Bool × List Bool => undelimit p.2) encIn encBits :=
    ComputableInPolyTime.undelimit.comp hw
  have hα :
      ComputableInPolyTime (fun p : List Bool × List Bool => dropDelimited p.2) encIn encBits :=
    ComputableInPolyTime.dropDelimited.comp hw
  have hres : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        runWord (descBudgetDecoder.decode p.1).desc (undelimit p.2)
          (min p.2.length (descBudgetDecoder.decode p.1).budget))
      encIn (encOption encBits) :=
    computableInPolyTime_runWord hd hπ hbu
  have hout : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (runWord (descBudgetDecoder.decode p.1).desc (undelimit p.2)
          (min p.2.length (descBudgetDecoder.decode p.1).budget)).getD [])
      encIn encBits :=
    (ComputableInPolyTime.optionGetD encBits).comp (hres.prod (ComputableInPolyTime.const []))
  have hcnf : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        cnfDecoder.decode ((runWord (descBudgetDecoder.decode p.1).desc (undelimit p.2)
          (min p.2.length (descBudgetDecoder.decode p.1).budget)).getD []))
      encIn encCNF :=
    cnfDecoder.computableInPolyTime.comp hout
  have h1 := ComputableInPolyTime.unary_le' (ComputableInPolyTime.length_bits.comp hπ) hbu
  have h2 := ComputableInPolyTime.optionIsSome hres
  have h3 := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.encoding_comp hcnf) hout
  have h4 := SAT.computableInPolyTime_verifier.comp (hcnf.prod hα)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3) h4

private theorem exists_computableInO_certLen :
    ∃ (K : ℕ) (S : List Bool → ℕ),
      ComputableInOWithOutput (fun z : List Bool => 3 * (descBudgetDecoder.decode z).budget + 1)
        encBits encUnary (fun z => 2 ^ (K * z.length)) S := by
  let Ψ : List Bool × ℕ → ℕ := fun p =>
    min p.2 (3 * (descBudgetDecoder.decode p.1).budget + 1)
  have hΨ : ComputableInPolyTime Ψ (encProd encBits encUnary) encUnary := by
    let encIn := encProd encBits encUnary
    have hb : ComputableInPolyTime
        (fun p : List Bool × ℕ => (descBudgetDecoder.decode p.1).budget) encIn encNat :=
      encDescBudget_budget_polyTime (descBudgetDecoder.computableInPolyTime.comp (.fst _ _))
    have hval : ComputableInPolyTime
        (fun p : List Bool × ℕ => 3 * (descBudgetDecoder.decode p.1).budget + 1) encIn encNat := by
      have h3b := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 3).prod hb)
      exact ComputableInPolyTime.binary_add.comp (h3b.prod (ComputableInPolyTime.const 1))
    exact ComputableInPolyTime.binary_min_unary' (.snd _ _) hval
  have hL : ComputableInPolyTime (fun z : List Bool => z.length + 3) encBits encUnary := by
    fun_prop
  obtain ⟨C, D, hO⟩ := hΨ.exists_computableInO_pad hL
  have hEq : (fun z : List Bool => Ψ (z, 2 ^ (z.length + 3))) =
      fun z : List Bool => 3 * (descBudgetDecoder.decode z).budget + 1 := by
    funext z
    dsimp only [Ψ]
    have hlt := decoded_budget_lt_two_pow z
    have hcap : 3 * (descBudgetDecoder.decode z).budget + 1 ≤ 2 ^ (z.length + 3) := by
      rw [pow_add]
      have : 2 ^ 3 = 8 := by norm_num
      omega
    exact Nat.min_eq_right hcap
  rw [hEq] at hO
  refine ⟨2 * D, _, hO.mono_time (C * 2 ^ (3 * D) + 1) fun z => ?_⟩
  simp only [encBits_apply]
  have h1 : (z.length + 1) ^ D ≤ (2 ^ z.length) ^ D :=
    Nat.pow_le_pow_left Nat.lt_two_pow_self D
  have h2 : C * 2 ^ (D * (z.length + 3)) * (z.length + 1) ^ D ≤
      C * 2 ^ (3 * D) * 2 ^ (2 * D * z.length) := by
    calc C * 2 ^ (D * (z.length + 3)) * (z.length + 1) ^ D
        ≤ C * 2 ^ (D * (z.length + 3)) * (2 ^ z.length) ^ D := by gcongr
      _ = C * 2 ^ (3 * D) * 2 ^ (2 * D * z.length) := by
          rw [Nat.mul_add, pow_add, ← pow_mul]
          have hpow1 : 2 ^ (D * 3) = 2 ^ (3 * D) := by rw [Nat.mul_comm]
          have hpow2 : 2 ^ (D * z.length) * 2 ^ (z.length * D) = 2 ^ (2 * D * z.length) := by
            rw [← pow_add]; congr 1; ring
          calc C * (2 ^ (D * z.length) * 2 ^ (D * 3)) * 2 ^ (z.length * D)
              = C * 2 ^ (3 * D) * (2 ^ (D * z.length) * 2 ^ (z.length * D)) := by
                  rw [hpow1]; ring
            _ = C * 2 ^ (3 * D) * 2 ^ (2 * D * z.length) := by rw [hpow2]
  exact h2.trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))

/-- The bounded-budget unsoundness language lies in `NE`. -/
private theorem BadDesc_mem_NE : BadDesc ∈ NE encBits := by
  obtain ⟨K₁, S₁, hℓ⟩ := exists_computableInO_certLen
  obtain ⟨T_v, S_v, hT_v, -, hV⟩ := computableInPolyTime_badCheck.exists_computableInO
  obtain ⟨c_v, d_v, hle_v⟩ := hT_v.exists_le
  set K := max (max K₁ d_v) 1
  refine mem_NE_iff.mpr ⟨K, setOf_exists_mem_NTIME
    (ℓ := fun z => 3 * (descBudgetDecoder.decode z).budget + 1)
    (t := fun n => 2 ^ (K * n))
    (C := 2 + c_v * 8 ^ d_v) hℓ hV fun z w hw => ?_⟩
  simp only [encBits_apply]
  have h1 : z.length ≤ 2 ^ (K * z.length) :=
    Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (by omega)))
  have h2 : 2 ^ (K₁ * z.length) ≤ 2 ^ (K * z.length) :=
    Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_left _ _)))
  have hb := decoded_budget_lt_two_pow z
  have hpair_len : (encProd encBits encBits (z, w)).length + 1 ≤ 8 * 2 ^ z.length := by
    simp only [length_encProd, encBits_apply, hw]
    have hzn : z.length < 2 ^ z.length := Nat.lt_two_pow_self
    omega
  have h3 : T_v (z, w) ≤ c_v * 8 ^ d_v * 2 ^ (K * z.length) := by
    calc T_v (z, w)
        ≤ c_v * ((encProd encBits encBits (z, w)).length + 1) ^ d_v := hle_v (z, w)
      _ ≤ c_v * (8 * 2 ^ z.length) ^ d_v := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair_len _)
      _ = c_v * 8 ^ d_v * 2 ^ (d_v * z.length) := by
          rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm z.length d_v, Nat.mul_assoc]
      _ ≤ c_v * 8 ^ d_v * 2 ^ (K * z.length) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
            (Nat.mul_le_mul_right _ ((le_max_right _ _).trans (le_max_left _ _))))
  calc z.length + 2 ^ (K₁ * z.length) + T_v (z, w)
      ≤ 2 ^ (K * z.length) + 2 ^ (K * z.length) + c_v * 8 ^ d_v * 2 ^ (K * z.length) := by omega
    _ = (2 + c_v * 8 ^ d_v) * 2 ^ (K * z.length) := by ring
    _ ≤ (2 + c_v * 8 ^ d_v) * 2 ^ (K * z.length) + (2 + c_v * 8 ^ d_v) := Nat.le_add_right _ _

/-- Soundness of `GoodDesc`: any canonical CNF emitted within budget `b` on a proof of length at
most `b` by a description with `z ∈ GoodDesc` is unsatisfiable. -/
private theorem unsat_of_mem_GoodDesc {z : List Bool} (hz : z ∈ GoodDesc) {π o : List Bool}
    (hπ : π.length ≤ (descBudgetDecoder.decode z).budget)
    (hrun : runWord (descBudgetDecoder.decode z).desc π (descBudgetDecoder.decode z).budget =
      some o)
    (hcan : encCNF (cnfDecoder.decode o) = o) :
    cnfDecoder.decode o ∈ UNSAT := by
  intro ⟨τ, hτ⟩
  apply hz
  set b := (descBudgetDecoder.decode z).budget
  set φ := cnfDecoder.decode o
  have holen : o.length ≤ b := length_le_of_runWord_eq_some hrun
  have hvars : φ.vars.length ≤ b :=
    (SAT.length_vars_le φ).trans (by rw [hcan]; exact holen)
  let pad := 3 * b + 1 - (2 * π.length + 1 + φ.vars.length)
  let w := delimit π ++ (φ.vars.map τ ++ List.replicate pad false)
  have hwlen : w.length = 3 * b + 1 := by
    simp only [w, List.length_append, length_delimit, List.length_map, List.length_replicate, pad]
    omega
  refine ⟨w, hwlen, ?_⟩
  have hmin : min w.length b = b := Nat.min_eq_right (by omega)
  have hsat : SAT.verifier (φ, φ.vars.map τ ++ List.replicate pad false) = true := by
    unfold SAT.verifier
    exact (CNF.eval_congr fun _ hv => SAT.assignment_vars_map_append φ τ _ hv).trans hτ
  dsimp only [badCheck]
  rw [hmin]
  dsimp only [φ] at hcan hsat
  simp only [w, undelimit_delimit_append, dropDelimited_delimit_append, hπ, decide_true, hrun,
    Option.isSome_some, Option.getD_some, hcan, φ, hsat, Bool.and_self]

/-- Any Cook–Reckhow proof system for `UNSAT` has a universal description that is sound at every
clock, complete past a polynomial clock, and belongs to `GoodDesc` at every budget. -/
private theorem exists_desc_of_proofSystem (Q : ProofSystem encCNF UNSAT) :
    ∃ (d : Desc) (c e : ℕ),
      (∀ π t, c * (π.length + 1) ^ e ≤ t → runWord d π t = some (encCNF (Q π))) ∧
      (∀ b : ℕ, encDescBudget ⟨d, b⟩ ∈ GoodDesc) := by
  obtain ⟨T, S, hT, -, hO⟩ := Q.computable.exists_computableInO
  obtain ⟨cT, eT, hleT⟩ := hT.exists_le
  obtain ⟨cO, ⟨k, State, hfin, tm, htm⟩, -⟩ := hO
  let _ : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let d : Desc := desc eS eBit tm
  refine ⟨d, cO * (cT + 1), eT, fun π t ht => ?_, fun b hbad => ?_⟩
  · obtain ⟨⟨u, hhalt, hout⟩, hrun, -⟩ := htm π
    simp only [encBits_apply] at hhalt hout hrun
    have hT_bound : cO * (T π + 1) ≤ cO * (cT + 1) * (π.length + 1) ^ eT := by
      have hle := hleT π
      have hpos : 1 ≤ (π.length + 1) ^ eT := Nat.one_le_pow _ _ (Nat.succ_pos _)
      simp only [encBits_apply] at hle
      nlinarith
    have hhalt_T : (tm.runFrom (tm.initCfg π) (cO * (T π + 1))).Halted :=
      tm.runsInTime_iff_halted.mp hrun
    have hcfg : tm.runFrom (tm.initCfg π) (cO * (T π + 1)) = tm.runFrom (tm.initCfg π) u := by
      rcases le_total (cO * (T π + 1)) u with hle | hle
      · exact (tm.runFrom_eq_of_halt _ hle hhalt_T).symm
      · exact tm.runFrom_eq_of_halt _ hle hhalt
    rw [runWord_desc_of_halted eS tm hhalt_T (hT_bound.trans ht), hcfg, hout]
  · obtain ⟨w, hwlen, hchk⟩ := hbad
    have hdec : descBudgetDecoder.decode (encDescBudget ⟨d, b⟩) = ⟨d, b⟩ :=
      descBudgetDecoder.decode_enc ⟨d, b⟩
    simp only [badCheck, hdec, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨-, hsome⟩, hcan⟩, hsat⟩ := hchk
    rcases hrun : runWord d (undelimit w) (min w.length b) with _ | o
    · rw [hrun] at hsome; simp at hsome
    · rw [hrun, Option.getD_some] at hcan hsat
      rw [runWord_desc] at hrun
      split_ifs at hrun with hhalt
      obtain rfl := Option.some.inj hrun
      obtain ⟨⟨u, hu_halt, hu_out⟩, -, -⟩ := htm (undelimit w)
      simp only [encBits_apply] at hu_halt hu_out
      have hcfg : tm.runFrom (tm.initCfg (undelimit w)) (min w.length b) =
          tm.runFrom (tm.initCfg (undelimit w)) u := by
        rcases le_total (min w.length b) u with hle | hle
        · exact (tm.runFrom_eq_of_halt _ hle hhalt).symm
        · exact tm.runFrom_eq_of_halt _ hle hu_halt
      have ho_eq : (tm.runFrom (tm.initCfg (undelimit w)) (min w.length b)).output =
          encCNF (Q (undelimit w)) := by
        rw [hcfg, hu_out]
      rw [ho_eq, cnfDecoder.decode_enc] at hsat
      exact Q.mem (undelimit w) ⟨SAT.assignment (Q (undelimit w)) (dropDelimited w), hsat⟩

/-! ### Part 3: Optimal proof system for `UNSAT` from `NE = coNE` -/

private def optEval (V : List Bool × List Bool → Bool) (c k : ℕ) (y : List Bool) : CNF ℕ :=
  let p := optProofDecoder.decode y
  let z := encDescBudget ⟨p.desc, p.budget⟩
  let res := runWord p.desc p.proof p.budget
  if decide (p.proof.length ≤ p.budget) &&
      !decide (p.witness.length < c * 2 ^ (k * z.length) + c) &&
      V (z, p.witness) &&
      res.isSome &&
      decide (encCNF (cnfDecoder.decode (res.getD [])) = res.getD []) then
    cnfDecoder.decode (res.getD [])
  else [[]]

private theorem computableInPolyTime_optEval {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd encBits encBits) encBool) (c k : ℕ) :
    ComputableInPolyTime (optEval V c k) encBits encCNF := by
  have hp : ComputableInPolyTime optProofDecoder.decode encBits encOptProof :=
    optProofDecoder.computableInPolyTime
  have hd : ComputableInPolyTime (fun y => (optProofDecoder.decode y).desc) encBits eDesc :=
    encOptProof_desc_polyTime hp
  have hπ : ComputableInPolyTime (fun y => (optProofDecoder.decode y).proof) encBits encBits :=
    encOptProof_proof_polyTime hp
  have hb : ComputableInPolyTime (fun y => (optProofDecoder.decode y).budget) encBits encUnary :=
    encOptProof_budget_polyTime hp
  have hw : ComputableInPolyTime (fun y => (optProofDecoder.decode y).witness) encBits encBits :=
    encOptProof_witness_polyTime hp
  have hz : ComputableInPolyTime
      (fun y => encDescBudget ⟨(optProofDecoder.decode y).desc, (optProofDecoder.decode y).budget⟩)
      encBits encBits :=
    ComputableInPolyTime.encoding_comp
      (encDescBudget_mk_polyTime hd (ComputableInPolyTime.unary_to_binary.comp hb))
  have hres : ComputableInPolyTime
      (fun y => runWord (optProofDecoder.decode y).desc (optProofDecoder.decode y).proof
        (optProofDecoder.decode y).budget)
      encBits (encOption encBits) :=
    computableInPolyTime_runWord hd hπ hb
  have hout : ComputableInPolyTime
      (fun y => (runWord (optProofDecoder.decode y).desc (optProofDecoder.decode y).proof
        (optProofDecoder.decode y).budget).getD [])
      encBits encBits :=
    (ComputableInPolyTime.optionGetD encBits).comp (hres.prod (ComputableInPolyTime.const []))
  have hcnf : ComputableInPolyTime
      (fun y => cnfDecoder.decode ((runWord (optProofDecoder.decode y).desc
        (optProofDecoder.decode y).proof (optProofDecoder.decode y).budget).getD []))
      encBits encCNF :=
    cnfDecoder.computableInPolyTime.comp hout
  have hpow : ComputableInPolyTime
      (fun y => 2 ^ (k * (encDescBudget ⟨(optProofDecoder.decode y).desc,
        (optProofDecoder.decode y).budget⟩).length))
      encBits encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const k).prod (ComputableInPolyTime.length_bits.comp hz)))
  have hbound : ComputableInPolyTime
      (fun y => c * 2 ^ (k * (encDescBudget ⟨(optProofDecoder.decode y).desc,
        (optProofDecoder.decode y).budget⟩).length) + c)
      encBits encNat :=
    ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const c).prod hpow)).prod
        (ComputableInPolyTime.const c))
  have hwlen_bin : ComputableInPolyTime
      (fun y => (optProofDecoder.decode y).witness.length) encBits encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_bits.comp hw)
  have h1 := ComputableInPolyTime.unary_le' (ComputableInPolyTime.length_bits.comp hπ) hb
  have h2 := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.binary_lt' hwlen_bin hbound)
  have h3 := hV.comp (hz.prod hw)
  have h4 := ComputableInPolyTime.optionIsSome hres
  have h5 := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.encoding_comp hcnf) hout
  have hcond := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' h1 h2) h3) h4) h5
  exact hcond.ite' hcnf (ComputableInPolyTime.const [[]])

private theorem unsat_of_runWord_goodDesc {d : Desc} {π : List Bool} {b : ℕ}
    (hzGood : encDescBudget ⟨d, b⟩ ∈ GoodDesc) (hπ : π.length ≤ b)
    (hsome : (runWord d π b).isSome = true)
    (hcan : encCNF (cnfDecoder.decode ((runWord d π b).getD [])) = (runWord d π b).getD []) :
    cnfDecoder.decode ((runWord d π b).getD []) ∈ UNSAT := by
  rcases hrun : runWord d π b with _ | o
  · rw [hrun] at hsome
    simp at hsome
  · rw [hrun, Option.getD_some] at hcan
    rw [Option.getD_some]
    have hdec : descBudgetDecoder.decode (encDescBudget ⟨d, b⟩) = ⟨d, b⟩ :=
      descBudgetDecoder.decode_enc _
    exact unsat_of_mem_GoodDesc hzGood (by rw [hdec]; exact hπ) (by rw [hdec]; exact hrun) hcan

private theorem exp_length_encDescBudget_le_eval (c₁ c₂ k : ℕ) (d : Desc) (bp : Polynomial ℕ)
    (n : ℕ) :
    c₁ * 2 ^ (k * (encDescBudget ⟨d, bp.eval n⟩).length) + c₂ ≤
      (Polynomial.C (c₁ * 2 ^ (k * (2 * (eDesc d).length + 1))) * (2 * bp + 1) ^ k +
        Polynomial.C c₂).eval n := by
  have hpow := two_pow_mul_length_encDescBudget_le k d (bp.eval n)
  have hmul : c₁ * 2 ^ (k * (encDescBudget ⟨d, bp.eval n⟩).length) ≤
      c₁ * 2 ^ (k * (2 * (eDesc d).length + 1)) * (2 * bp.eval n + 1) ^ k :=
    (Nat.mul_le_mul_left c₁ hpow).trans_eq (Nat.mul_assoc _ _ _).symm
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one]
  omega

private theorem range_eq_UNSAT_of_sound_of_sim {f : List Bool → CNF ℕ}
    (hsound : ∀ y, f y ∈ UNSAT)
    (hsim : ∀ π : List Bool, ∃ y : List Bool, f y = unsatExhaustive π) :
    Set.range f = UNSAT := by
  refine Set.Subset.antisymm (fun _ ⟨y, hy⟩ => hy ▸ hsound y) fun φ hφ => ?_
  obtain ⟨π, hπ⟩ := unsatExhaustive.exists_eq hφ
  obtain ⟨y, hy⟩ := hsim π
  exact ⟨y, hy.trans hπ⟩

/-- **Krajíček–Pudlák (1989) optimal proof system sufficiency** [KrajicekPudlak1989]: if `NE` is
closed under complement (`NE = coNE`), then there exists an optimal Cook–Reckhow proof system for
`UNSAT` (formalized for unsatisfiable CNF formulas `UNSAT` matching
`CslibFrontier/Computability/Complexity/ProofSystem/Optimal.lean`, rather than `TAUT` as in
[KrajicekPudlak1989]). -/
theorem exists_isOptimal_UNSAT_of_NE_eq_coNE
    (h : ∀ A : Set (List Bool), A ∈ NE encBits → Aᶜ ∈ NE encBits) :
    ∃ P : ProofSystem encCNF UNSAT, P.IsOptimal := by
  have hGood_NE : GoodDesc ∈ NE encBits := h BadDesc BadDesc_mem_NE
  obtain ⟨k, hk⟩ := mem_NE_iff.mp hGood_NE
  obtain ⟨V, c, hVO, hVspec⟩ := exists_verifier_of_mem_NTIME hk
  have hV : ComputableInPolyTime V (encProd encBits encBits) encBool :=
    hVO.computableInPolyTime (PolyBounded.of_forall_le 1 1 fun _ => by simp)
      (PolyBounded.of_forall_le 1 1 fun _ => by simp)
  have hsound : ∀ y : List Bool, optEval V c k y ∈ UNSAT := by
    intro y
    dsimp only [optEval]
    split_ifs with hcond
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, not_lt] at hcond
      obtain ⟨⟨⟨⟨hπ, hlen⟩, hVw⟩, hsome⟩, hcan⟩ := hcond
      set p := optProofDecoder.decode y
      exact unsat_of_runWord_goodDesc
        ((hVspec (encDescBudget ⟨p.desc, p.budget⟩) p.witness.length hlen).mpr
          ⟨p.witness, rfl, hVw⟩)
        hπ hsome hcan
    · exact empty_clause_mem_UNSAT
  have hsim : ∀ Q : ProofSystem encCNF UNSAT,
      ∃ p : Polynomial ℕ, ∀ π : List Bool,
        ∃ y : List Bool, optEval V c k y = Q π ∧ y.length ≤ p.eval π.length := by
    intro Q
    obtain ⟨d, cQ, eQ, hrunQ, hGoodQ⟩ := exists_desc_of_proofSystem Q
    let D0 := (eDesc d).length
    let bp : Polynomial ℕ := Polynomial.X + Polynomial.C cQ * (Polynomial.X + 1) ^ eQ
    let wp : Polynomial ℕ :=
      Polynomial.C (c * 2 ^ (k * (2 * D0 + 1))) * (2 * bp + 1) ^ k + Polynomial.C c
    let totalP : Polynomial ℕ :=
      Polynomial.C (2 * D0 + 1) + (2 * Polynomial.X + 1) + (2 * bp + 1) + wp
    refine ⟨totalP, fun π => ?_⟩
    set b := bp.eval π.length
    have hπ_le : π.length ≤ b := by simp [b, bp]
    have hclk_le : cQ * (π.length + 1) ^ eQ ≤ b := by simp [b, bp]
    set z := encDescBudget ⟨d, b⟩
    set L := c * 2 ^ (k * z.length) + c
    obtain ⟨w, hwlen, hVw⟩ := (hVspec z L le_rfl).mp (hGoodQ b)
    let opt : OptProof := ⟨d, π, b, w⟩
    refine ⟨encOptProof opt, ?_, ?_⟩
    · have hdec : optProofDecoder.decode (encOptProof opt) = opt := optProofDecoder.decode_enc opt
      have hrun : runWord d π b = some (encCNF (Q π)) := hrunQ π b hclk_le
      have hnotlt : ¬ w.length < c * 2 ^ (k * z.length) + c := by omega
      dsimp only [optEval]
      rw [hdec]
      change (if decide (π.length ≤ b) && !decide (w.length < c * 2 ^ (k * z.length) + c) &&
          V (z, w) && (runWord d π b).isSome &&
          decide (encCNF (cnfDecoder.decode ((runWord d π b).getD [])) =
            (runWord d π b).getD []) then
        cnfDecoder.decode ((runWord d π b).getD []) else [[]]) = Q π
      simp only [hπ_le, decide_true, hnotlt, decide_false, Bool.not_false, hVw, hrun,
        Option.isSome_some, Option.getD_some, cnfDecoder.decode_enc, Bool.and_self, ↓reduceIte]
    · have hL_le : L ≤ wp.eval π.length := exp_length_encDescBudget_le_eval c c k d bp π.length
      have hylen : (encOptProof opt).length =
          2 * D0 + 1 + (2 * π.length + 1 + (2 * b + 1 + w.length)) := by
        change (encProd eDesc (encProd encBits (encProd encUnary encBits)) (d, π, b, w)).length = _
        simp only [length_encProd, encBits_apply, encUnary_apply, List.length_replicate, D0]
      simp only [totalP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
      omega
  refine ⟨⟨optEval V c k, computableInPolyTime_optEval hV c k,
    range_eq_UNSAT_of_sound_of_sim hsound fun π => ?_⟩, hsim⟩
  obtain ⟨_, hsim_ex⟩ := hsim unsatExhaustive
  obtain ⟨y, hy, -⟩ := hsim_ex π
  exact ⟨y, hy⟩

/-! ### Part 4: p-Optimal proof system for `UNSAT` from `E = NE` -/

private def pOptEval (dGood : Desc) (y : List Bool) : CNF ℕ :=
  let p := pOptProofDecoder.decode y
  let z := encDescBudget ⟨p.desc, p.budget⟩
  let res := runWord p.desc p.proof p.budget
  if decide (p.proof.length ≤ p.budget) &&
      decide (runBool dGood z p.clock = some true) &&
      res.isSome &&
      decide (encCNF (cnfDecoder.decode (res.getD [])) = res.getD []) then
    cnfDecoder.decode (res.getD [])
  else [[]]

private theorem computableInPolyTime_pOptEval (dGood : Desc) :
    ComputableInPolyTime (pOptEval dGood) encBits encCNF := by
  have hp : ComputableInPolyTime pOptProofDecoder.decode encBits encPOptProof :=
    pOptProofDecoder.computableInPolyTime
  have hd : ComputableInPolyTime (fun y => (pOptProofDecoder.decode y).desc) encBits eDesc :=
    encPOptProof_desc_polyTime hp
  have hπ : ComputableInPolyTime (fun y => (pOptProofDecoder.decode y).proof) encBits encBits :=
    encPOptProof_proof_polyTime hp
  have hb : ComputableInPolyTime (fun y => (pOptProofDecoder.decode y).budget) encBits encUnary :=
    encPOptProof_budget_polyTime hp
  have hc : ComputableInPolyTime (fun y => (pOptProofDecoder.decode y).clock) encBits encUnary :=
    encPOptProof_clock_polyTime hp
  have hz : ComputableInPolyTime
      (fun y => encDescBudget ⟨(pOptProofDecoder.decode y).desc,
        (pOptProofDecoder.decode y).budget⟩)
      encBits encBits :=
    ComputableInPolyTime.encoding_comp
      (encDescBudget_mk_polyTime hd (ComputableInPolyTime.unary_to_binary.comp hb))
  have hres : ComputableInPolyTime
      (fun y => runWord (pOptProofDecoder.decode y).desc (pOptProofDecoder.decode y).proof
        (pOptProofDecoder.decode y).budget)
      encBits (encOption encBits) :=
    computableInPolyTime_runWord hd hπ hb
  have hout : ComputableInPolyTime
      (fun y => (runWord (pOptProofDecoder.decode y).desc (pOptProofDecoder.decode y).proof
        (pOptProofDecoder.decode y).budget).getD [])
      encBits encBits :=
    (ComputableInPolyTime.optionGetD encBits).comp (hres.prod (ComputableInPolyTime.const []))
  have hcnf : ComputableInPolyTime
      (fun y => cnfDecoder.decode ((runWord (pOptProofDecoder.decode y).desc
        (pOptProofDecoder.decode y).proof (pOptProofDecoder.decode y).budget).getD []))
      encBits encCNF :=
    cnfDecoder.computableInPolyTime.comp hout
  have hgood : ComputableInPolyTime
      (fun y => runBool dGood
        (encDescBudget ⟨(pOptProofDecoder.decode y).desc, (pOptProofDecoder.decode y).budget⟩)
        (pOptProofDecoder.decode y).clock)
      encBits (encOption encBool) :=
    computableInPolyTime_runBool (ComputableInPolyTime.const dGood) hz hc
  have h1 := ComputableInPolyTime.unary_le' (ComputableInPolyTime.length_bits.comp hπ) hb
  have h2 := ComputableInPolyTime.decide_eq' hgood (ComputableInPolyTime.const (some true))
  have h3 := ComputableInPolyTime.optionIsSome hres
  have h4 := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.encoding_comp hcnf) hout
  have hcond := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3) h4
  exact hcond.ite' hcnf (ComputableInPolyTime.const [[]])

private theorem exists_desc_decider_of_mem_E {A : Set (List Bool)} (hA : A ∈ E encBits) :
    ∃ (d : Desc) (c₁ c₂ k : ℕ),
      (∀ z t, runBool d z t = some true → z ∈ A) ∧
      (∀ z ∈ A, ∀ t, c₁ * 2 ^ (k * z.length) + c₂ ≤ t → runBool d z t = some true) := by
  obtain ⟨k, c₁, c₂, hdec⟩ := mem_E_iff.mp hA
  obtain ⟨f, ⟨m, State, hfin, tm, htm⟩, hf⟩ := decidableInTimeAndSpace_iff.mp hdec
  let _ : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let d : Desc := desc eS eBit tm
  refine ⟨d, c₁, c₂, k, fun z t ht => ?_, fun z hz t ht => ?_⟩
  · rw [runBool_eq_some_iff, universal_desc, Prod.mk.injEq, Option.isNone_iff_eq_none] at ht
    obtain ⟨hout_t, hhalt_t⟩ := ht
    obtain ⟨⟨u, hhalt_u, hout_u⟩, -, -⟩ := htm z
    simp only [encBits_apply] at hhalt_u hout_u
    have hcfg : tm.runFrom (tm.initCfg z) t = tm.runFrom (tm.initCfg z) u :=
      (le_total t u).elim (fun hle => (tm.runFrom_eq_of_halt _ hle hhalt_t).symm)
        (fun hle => tm.runFrom_eq_of_halt _ hle hhalt_u)
    rw [hcfg, hout_u] at hout_t
    exact (hf z).mpr (eBit.injective (List.singleton_injective hout_t))
  · obtain ⟨⟨u, hhalt_u, hout_u⟩, hrun_u, -⟩ := htm z
    simp only [encBits_apply] at hhalt_u hout_u hrun_u
    have hhalt_T := tm.runsInTime_iff_halted.mp hrun_u
    have hhalt_t : (tm.runFrom (tm.initCfg z) t).Halted := by
      rw [tm.runFrom_eq_of_halt _ ht hhalt_T]
      exact hhalt_T
    have hcfg : tm.runFrom (tm.initCfg z) t = tm.runFrom (tm.initCfg z) u :=
      (le_total t u).elim (fun hle => (tm.runFrom_eq_of_halt _ hle hhalt_t).symm)
        (fun hle => tm.runFrom_eq_of_halt _ hle hhalt_u)
    rw [runBool_eq_some_iff, universal_desc, hcfg, hout_u, hhalt_u, (hf z).mp hz]
    rfl

/-- **Krajíček–Pudlák (1989) p-optimal proof system sufficiency** [KrajicekPudlak1989]: if
`E = NE`, then there exists a p-optimal Cook–Reckhow proof system for `UNSAT` (formalized for
unsatisfiable CNF formulas `UNSAT` matching
`CslibFrontier/Computability/Complexity/ProofSystem/Optimal.lean`, rather than `TAUT` as in
[KrajicekPudlak1989]). -/
theorem exists_isPOptimal_UNSAT_of_E_eq_NE (h : E encBits = NE encBits) :
    ∃ P : ProofSystem encCNF UNSAT, P.IsPOptimal := by
  have hGood_E : GoodDesc ∈ E encBits := compl_mem_E (h.symm ▸ BadDesc_mem_NE)
  obtain ⟨dGood, c₁, c₂, k, hGood_sound, hGood_complete⟩ := exists_desc_decider_of_mem_E hGood_E
  have hsound : ∀ y : List Bool, pOptEval dGood y ∈ UNSAT := by
    intro y
    dsimp only [pOptEval]
    split_ifs with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨hπ, hgood⟩, hsome⟩, hcan⟩ := hcond
      set p := pOptProofDecoder.decode y
      exact unsat_of_runWord_goodDesc (hGood_sound _ p.clock hgood) hπ hsome hcan
    · exact empty_clause_mem_UNSAT
  have hpsim : ∀ Q : ProofSystem encCNF UNSAT,
      ∃ t : List Bool → List Bool, ComputableInPolyTime t encBits encBits ∧
        ∀ π : List Bool, pOptEval dGood (t π) = Q π := by
    intro Q
    obtain ⟨d, cQ, eQ, hrunQ, hGoodQ⟩ := exists_desc_of_proofSystem Q
    let bp : Polynomial ℕ := Polynomial.X + Polynomial.C cQ * (Polynomial.X + 1) ^ eQ
    let cp : Polynomial ℕ :=
      Polynomial.C (c₁ * 2 ^ (k * (2 * (eDesc d).length + 1))) * (2 * bp + 1) ^ k + Polynomial.C c₂
    let trans : List Bool → List Bool := fun π =>
      encPOptProof ⟨d, π, bp.eval π.length, cp.eval π.length⟩
    have htrans : ComputableInPolyTime trans encBits encBits :=
      ComputableInPolyTime.encoding_comp <|
        encPOptProof_mk_polyTime
          (ComputableInPolyTime.const d)
          .id'
          ((ComputableInPolyTime.unary_eval bp).comp ComputableInPolyTime.length_bits)
          ((ComputableInPolyTime.unary_eval cp).comp ComputableInPolyTime.length_bits)
    refine ⟨trans, htrans, fun π => ?_⟩
    set b := bp.eval π.length
    set clk := cp.eval π.length
    have hπ_le : π.length ≤ b := by simp [b, bp]
    have hrun : runWord d π b = some (encCNF (Q π)) := hrunQ π b (by simp [b, bp])
    have hgood : runBool dGood (encDescBudget ⟨d, b⟩) clk = some true :=
      hGood_complete _ (hGoodQ b) clk (exp_length_encDescBudget_le_eval c₁ c₂ k d bp π.length)
    have hdec' : pOptProofDecoder.decode (trans π) = ⟨d, π, b, clk⟩ :=
      pOptProofDecoder.decode_enc _
    dsimp only [pOptEval]
    rw [hdec']
    simp only [hπ_le, decide_true, hgood, hrun, Option.isSome_some, Option.getD_some,
      cnfDecoder.decode_enc, Bool.and_self, ↓reduceIte]
  refine ⟨⟨pOptEval dGood, computableInPolyTime_pOptEval dGood,
    range_eq_UNSAT_of_sound_of_sim hsound fun π => ?_⟩, hpsim⟩
  obtain ⟨t, -, ht⟩ := hpsim unsatExhaustive
  exact ⟨t π, ht π⟩

end Cslib.Complexity.ProofSystem
