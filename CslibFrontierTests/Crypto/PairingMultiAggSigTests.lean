/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.BBGHIBE.Concrete
import CslibFrontier.Crypto.Computational.BonehFranklinIBE
import CslibFrontier.Crypto.Computational.Pairing.BDN.Concrete
import CslibFrontier.Crypto.Computational.Pairing.BDN.ForkingSecurity
import CslibFrontier.Crypto.Computational.Pairing.BGLS.Concrete
import CslibFrontier.Crypto.Computational.Pairing.BGLS.Distinct
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontierTests.Crypto.Pairing
import Mathlib.Tactic.NormNum.Prime

/-!
# Pairing-based multi-signature, aggregate-signature, and IBE tests

Consolidated finite-group checks for BDN forking & multi-signatures, BGLS aggregate &
distinct-message signatures, BBG HIBE, and Boneh–Franklin IBE.
-/

set_option linter.privateModule false

/-! ## BDNForking -/

section BDNForkingSection

namespace CslibFrontierTests.Crypto.BDNForking

open Cslib Cslib.Crypto Cslib.Crypto.BDN Cslib.Crypto.Protocols Cslib.Probability
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing

private abbrev d19 : PrimeDesc := ⟨19, by decide⟩

local instance (d : PrimeDesc) : Fact d.val.Prime := ⟨d.property⟩
local instance : Fact d19.val.Prime := ⟨d19.property⟩

/-- `Wins` boundary witnesses on `primePairing` at `d7`:
1. Rejects a duplicate key list `[3, 3]` (`¬ Nodup`).
2. Rejects a duplicate-free list `[2, 4]` missing `pk = 3`.
3. Rejects an already-signed message `[true] ∈ [[true]]`.
4. Accepts a duplicate-free list `[3, 4]` containing `pk = 3`, fresh message `[false]`, and valid
   weighted multi-signature. -/
example :
    let w : primePairing.G₁.Carrier d7 → ZMod (primePairing.G₀.order d7) := fun pk => pk + 1
    let h : primePairing.G₀.Carrier d7 := (5 : ZMod 7)
    let σDup : primePairing.G₀.Carrier d7 := (w 3 * 3 + w 3 * 3) • h
    let σMiss : primePairing.G₀.Carrier d7 := (w 2 * 2 + w 4 * 4) • h
    let σGood : primePairing.G₀.Carrier d7 := (w 3 * 3 + w 4 * 4) • h
    ¬ Wins (P := primePairing) (d := d7) (3 : ZMod 7)
        ⟨⟨[(3 : ZMod 7), 3], [false], σDup⟩, h, w⟩ [[true]] ∧
      ¬ Wins (P := primePairing) (d := d7) (3 : ZMod 7)
        ⟨⟨[(2 : ZMod 7), 4], [false], σMiss⟩, h, w⟩ [[true]] ∧
      ¬ Wins (P := primePairing) (d := d7) (3 : ZMod 7)
        ⟨⟨[(3 : ZMod 7), 4], [true], σGood⟩, h, w⟩ [[true]] ∧
      Wins (P := primePairing) (d := d7) (3 : ZMod 7)
        ⟨⟨[(3 : ZMod 7), 4], [false], σGood⟩, h, w⟩ [[true]] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨_, _, _, hnd, _⟩
    exact (by decide : ¬ ([(3 : ZMod 7), 3]).Nodup) hnd
  · intro ⟨hmem, _, _⟩
    exact (by decide : (3 : ZMod 7) ∉ [(2 : ZMod 7), 4]) hmem
  · intro ⟨_, hfresh, _⟩
    exact hfresh List.mem_cons_self
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change primePairing.pair d7 _ (1 : ZMod 7) = primePairing.pair d7 _ _
    simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply,
      keyAgg]
    decide

/-- Concrete `(1, 1, 1)`-query plain-public-key `Forger` exercising all three oracle channels
(`Sign`, `H₀`, and `H₁`) and outputting a replayed signed message `[true]`. -/
private noncomputable def replayBdnForger (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Forger P d where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let s ← OracleComp.query (spec := Spec P d) (.inl [true])
    let _ ← OracleComp.query (spec := Spec P d) (.inr (.inl [false]))
    let w ← OracleComp.query (spec := Spec P d) (.inr (.inr [pk]))
    return ⟨[pk], [true], w pk • s⟩

private theorem replayBdnForger_spec (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] :
    let A := replayBdnForger P d
    A.CallBounded 1 1 1 ∧ eufCmaGame P d A true = 0 := by
  intro A
  have hcb : A.CallBounded 1 1 1 := fun pk _ =>
    ⟨((OracleComp.IsCostBounded.query (spec := Spec P d) (.inl [true])).bind fun _ =>
      (OracleComp.IsCostBounded.query (spec := Spec P d) (.inr (.inl [false]))).bind fun _ =>
      (OracleComp.IsCostBounded.query (spec := Spec P d) (.inr (.inr [pk]))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp [signCost]),
     ((OracleComp.IsCostBounded.query (spec := Spec P d) (.inl [true])).bind fun _ =>
      (OracleComp.IsCostBounded.query (spec := Spec P d) (.inr (.inl [false]))).bind fun _ =>
      (OracleComp.IsCostBounded.query (spec := Spec P d) (.inr (.inr [pk]))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp [hash₀Cost]),
     ((OracleComp.IsCostBounded.query (spec := Spec P d) (.inl [true])).bind fun _ =>
      (OracleComp.IsCostBounded.query (spec := Spec P d) (.inr (.inl [false]))).bind fun _ =>
      (OracleComp.IsCostBounded.query (spec := Spec P d) (.inr (.inr [pk]))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp [hash₁Cost])⟩
  have hzero : eufCmaGame P d A true = 0 := by
    by_contra hne
    have hmem : true ∈ (eufCmaGame P d A).support := (PMF.mem_support_iff _ _).mpr hne
    rw [eufCmaGame_eq] at hmem
    simp only [A, replayBdnForger, bdnRun, interp_norm, gameHandler, StateT.run] at hmem
    simp [Bind.bind, Pure.pure, StateT.bind, StateT.pure, Wins] at hmem
  exact ⟨hcb, hzero⟩

/-- Exercising all three oracle channels (`CallBounded 1 1 1`) and signing-query logging
(`eufCmaGame = 0` on a replayed message) on `primePairing` at `d7`. -/
example :
    let A := replayBdnForger primePairing d7
    A.CallBounded 1 1 1 ∧ eufCmaGame primePairing d7 A true = 0 := by
  have ⟨hcb, hzero⟩ := replayBdnForger_spec primePairing d7
  have hdec : ∀ (a b : ZMod d7.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d7 a b) =
        @decide (a = b) (ZMod.decidableEq d7.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  exact ⟨hcb, by simpa only [hdec] using hzero⟩

/-- Concrete `(1, 1, 1)`-query `pk`-reading winning `Forger` on `primePairing` at `d19`: signs
`[true]`, hashes `H₀([false])`, queries `H₁([pk, pk + 1])`, and outputs a valid 2-signer BDN
multi-signature on the fresh message `[false]` with duplicate-free key list `[pk, pk + 1]`. -/
private noncomputable def winBdnForger : Forger primePairing d19 where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let _ ← OracleComp.query (spec := Spec primePairing d19) (.inl [true])
    let h₁ ← OracleComp.query (spec := Spec primePairing d19) (.inr (.inl [false]))
    let pk' : primePairing.G₁.Carrier d19 := (pk : ZMod 19) + 1
    let w ← OracleComp.query (spec := Spec primePairing d19) (.inr (.inr [pk, pk']))
    return ⟨[pk, pk'], [false], (w pk * (pk : ZMod 19) + w pk' * (pk' : ZMod 19)) • h₁⟩

private theorem winBdnForger_callBounded : winBdnForger.CallBounded 1 1 1 := fun pk _ =>
  let pk' : primePairing.G₁.Carrier d19 := (pk : ZMod 19) + 1
  ⟨((OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inl [true])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inr (.inl [false]))).bind
      fun _ =>
    (OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inr (.inr [pk, pk']))).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simp [signCost]),
   ((OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inl [true])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inr (.inl [false]))).bind
      fun _ =>
    (OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inr (.inr [pk, pk']))).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simp [hash₀Cost]),
   ((OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inl [true])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inr (.inl [false]))).bind
      fun _ =>
    (OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inr (.inr [pk, pk']))).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simp [hash₁Cost])⟩

private theorem eufCmaGame_winBdnForger_true :
    eufCmaGame primePairing d19 winBdnForger true = 1 := by
  have hfalse : eufCmaGame primePairing d19 winBdnForger false = 0 := by
    by_contra hne
    have hmem : false ∈ (eufCmaGame primePairing d19 winBdnForger).support :=
      (PMF.mem_support_iff _ _).mpr hne
    have hpair : ∀ (x y : ZMod 19), primePairing.pair d19 x y = x * y := fun x y => by
      simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
    have hne01 : ([false] : List Bool) ≠ [true] := by decide
    have ho₀ : ROMSignature.oracle (ZMod 19) [true] [] =
        (PMF.uniformOfFintype (ZMod 19)).map fun h₀ => (h₀, [([true], h₀)]) := by
      change (ROMSignature.oracle (ZMod 19) [true]).run [] = _
      rw [ROMSignature.run_oracle_of_lookup_eq_none rfl]
      rfl
    have ho₁ : ∀ h₀ : ZMod 19,
        ROMSignature.oracle (ZMod 19) [false] [([true], h₀)] =
          (PMF.uniformOfFintype (ZMod 19)).map fun h₁ =>
            (h₁, [([false], h₁), ([true], h₀)]) := fun h₀ => by
      change (ROMSignature.oracle (ZMod 19) [false]).run [([true], h₀)] = _
      rw [ROMSignature.run_oracle_of_lookup_eq_none (by simp [hne01])]
      rfl
    rw [eufCmaGame_eq] at hmem
    simp only [winBdnForger, bdnRun, interp_norm, gameHandler] at hmem
    simp only [StateT.run, Bind.bind, Pure.pure, pmf_norm, ho₀, ho₁] at hmem
    supp_cases hmem with ⟨α, h₀, h₁, w, hw, hfin⟩
    have hw_eq : w.2 = [([α • (1 : ZMod 19), α • 1 + 1], w.1)] := by
      simp only [ROMSignature.oracle, memoize, List.lookup_nil, pmf_norm] at hw
      supp_cases hw with ⟨w₀, hpair_w⟩
      rw [hpair_w]
    have hr₁ : ROMSignature.oracle (ZMod 19) [false] [([false], h₁), ([true], h₀)] =
        PMF.pure (h₁, [([false], h₁), ([true], h₀)]) :=
      ROMSignature.run_oracle_of_lookup_eq_some (by simp [List.lookup, BEq.beq])
    rw [hw_eq] at hfin
    obtain ⟨_, h1eq, a₁, ha₁, hfin⟩ := hfin
    rw [hr₁, PMF.support_pure, Set.mem_singleton_iff] at h1eq
    subst h1eq
    simp only [ROMSignature.oracle, memoize, List.lookup, beq_self_eq_true,
      PMF.monad_pure_eq_pure, PMF.support_pure, Set.mem_singleton_iff] at ha₁
    subst ha₁
    have hα : (α : ZMod 19) ≠ α + 1 := fun h => by
      have : (1 : ZMod 19) = 0 := by linear_combination -h
      exact absurd this (by decide)
    have hwin : Wins (P := primePairing) (d := d19) (α • (1 : ZMod 19))
        ⟨⟨[α • (1 : ZMod 19), α • 1 + 1], [false],
          (w.1 (α • (1 : ZMod 19)) * (α • (1 : ZMod 19)) +
            w.1 (α • (1 : ZMod 19) + 1) * (α • (1 : ZMod 19) + 1)) • h₁⟩, h₁, w.1⟩ [[true]] := by
      refine ⟨List.mem_cons_self, by simp [hne01], List.cons_ne_nil _ _,
        by simp [List.nodup_cons, smul_eq_mul, mul_one, hα], ?_⟩
      change primePairing.pair d19 _ (1 : ZMod 19) = primePairing.pair d19 h₁ (keyAgg _ _)
      simp only [hpair, keyAgg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        smul_eq_mul, mul_one, add_zero]
      ring
    simp only [hwin, decide_true, Bool.false_eq_true] at hfin
  have hsum := (eufCmaGame primePairing d19 winBdnForger).tsum_coe
  rw [tsum_bool] at hsum
  simpa [hfalse] using hsum

/-- Concrete `< 1` error-regime winning witness on `primePairing` at `d19` (`q = 19`):
`winBdnForger` wins `eufCmaGame` with probability `1` while the additive error terms in
`succProbability_eufCmaGame_le_coCdh` sum to `15.88 / 19 < 1`, forcing strictly positive co-CDH
success probability. -/
example :
    let coCdhGame := do
      let α ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d19))
      let β ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d19))
      let z ← forkCoCDHReduction winBdnForger (1 + 1 + 1 + 2) (1 + 1)
        ((PMF.uniformOfFintype (Fin (1 + 1))).map fun i => decide (i.val = 0))
        (α • primePairing.G₀.generator d19) (α • primePairing.G₁.generator d19)
        (β • primePairing.G₀.generator d19)
      return decide (z = (α * β) • primePairing.G₀.generator d19)
    winBdnForger.CallBounded 1 1 1 ∧
      eufCmaGame primePairing d19 winBdnForger true = 1 ∧
      2.72 * ((1 : ℕ) + 1 : ℝ) * ((1 + 1 : ℝ) / primePairing.G₀.order d19) +
        ((1 + 1 + 1 + 2 : ℝ) / primePairing.G₀.order d19) < 1 ∧
      (1 : ℝ) ≤ 2.72 * ((1 : ℕ) + 1 : ℝ) * (((1 + 1 : ℝ) / primePairing.G₀.order d19) +
        Real.sqrt ((1 + 1 : ℝ) * Game.succProbability coCdhGame)) +
        ((1 + 1 + 1 + 2 : ℝ) / primePairing.G₀.order d19) ∧
      (0 : ℝ) < Game.succProbability coCdhGame := by
  intro coCdhGame
  have h1 := eufCmaGame_winBdnForger_true
  have hsucc : Game.succProbability (eufCmaGame primePairing d19 winBdnForger) = 1 := by
    simp [Game.succProbability, h1]
  have hdec : ∀ (a b : ZMod d19.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d19 a b) =
        @decide (a = b) (ZMod.decidableEq d19.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  have hcdh : (1 : ℝ) ≤ 2.72 * ((1 : ℕ) + 1 : ℝ) * (((1 + 1 : ℝ) / primePairing.G₀.order d19) +
      Real.sqrt ((1 + 1 : ℝ) * Game.succProbability coCdhGame)) +
      ((1 + 1 + 1 + 2 : ℝ) / primePairing.G₀.order d19) := by
    have h := succProbability_eufCmaGame_le_coCdh winBdnForger winBdnForger_callBounded
    rw [hsucc] at h
    simpa only [coCdhGame, hdec, NNReal.coe_one, Nat.cast_one] using h
  have herr : 2.72 * ((1 : ℕ) + 1 : ℝ) * ((1 + 1 : ℝ) / primePairing.G₀.order d19) +
      ((1 + 1 + 1 + 2 : ℝ) / primePairing.G₀.order d19) < 1 := by
    have hq : (primePairing.G₀.order d19 : ℝ) = 19 := by norm_num [primePairing, d19]
    rw [hq]
    norm_num
  have hpos : (0 : ℝ) < Game.succProbability coCdhGame := by
    by_contra hle
    have hzero : (Game.succProbability coCdhGame : ℝ) = 0 :=
      le_antisymm (not_lt.mp hle) (NNReal.coe_nonneg _)
    rw [hzero, mul_zero, Real.sqrt_zero, add_zero] at hcdh
    linarith
  exact ⟨winBdnForger_callBounded, h1, herr, hcdh, hpos⟩

end CslibFrontierTests.Crypto.BDNForking

end BDNForkingSection

/-! ## BDNMultiSig -/

section BDNMultiSigSection

namespace CslibFrontierTests.Crypto.BDNMultiSig

open Cslib Cslib.Crypto Cslib.Crypto.BDN Cslib.Probability
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing
open scoped ENNReal NNReal

/-- Self-pairing `e(x, y) = x * y` on `ZMod 11`. -/
private abbrev e11 : ZMod 11 →ₗ[ZMod 11] ZMod 11 →ₗ[ZMod 11] ZMod 11 :=
  LinearMap.mul (ZMod 11) (ZMod 11)

local instance (d : PrimeDesc) : Fact d.val.Prime := ⟨d.property⟩

/-- Honest 3-signer share aggregation and weighted aggregation of plain BLS signatures both verify
over `ZMod 11`, yield a nonzero aggregate key, remain invariant under permutation, and reject a
tampered signature. -/
example :
    let a : ZMod 11 → List (ZMod 11) → ZMod 11 := fun pk _ => pk + 2
    let sks : List (ZMod 11) := [3, 5, 7]
    let L := sks.map (· • (1 : ZMod 11))
    let σ := (sks.map fun sk => sign a sk (sk • 1) L 4).sum
    multiVerify e11 1 a L 4 σ ∧
      multiVerify e11 1 a L 4 (aggregateWeighted a L (sks.map (· • (4 : ZMod 11)))) ∧
      multiVerify e11 1 a [7, 3, 5] 4 σ ∧
      ¬ multiVerify e11 1 a L 4 (σ + 1) ∧
      keyAgg a L ≠ 0 := by
  intro a sks L σ
  have hhon : multiVerify e11 1 a L 4 σ := multiVerify_honest e11 1 a sks 4
  have hperm : L.Perm [7, 3, 5] := by decide
  refine ⟨hhon, ?_, (multiVerify_perm e11 1 hperm (fun _ _ => rfl) 4 σ).mp hhon,
    by decide, by decide⟩
  exact multiVerify_weighted_of_verify e11 1 a L 4 _ (by decide) (by decide)

/-- Standalone `plainMultiVerify` positive and negative boundary witnesses over `ZMod 11`:
1. Accepts honest `[3, 5, 7]`, weighted aggregation, and permutation `[7, 3, 5]`.
2. Rejects empty `[]`, duplicate `[3, 3]`, and `List.replicate 11 3` with `σ = 0`, even though
   the raw pairing equation `multiVerify` accepts all three. -/
example :
    let a : ZMod 11 → List (ZMod 11) → ZMod 11 := fun pk _ => pk + 2
    let sks : List (ZMod 11) := [3, 5, 7]
    let L := sks.map (· • (1 : ZMod 11))
    let σ := (sks.map fun sk => sign a sk (sk • 1) L 4).sum
    plainMultiVerify e11 1 a L 4 σ ∧
      plainMultiVerify e11 1 a L 4 (aggregateWeighted a L (sks.map (· • (4 : ZMod 11)))) ∧
      plainMultiVerify e11 1 a [7, 3, 5] 4 σ ∧
      multiVerify e11 1 a [] 4 0 ∧ ¬ plainMultiVerify e11 1 a [] 4 0 ∧
      multiVerify e11 1 a [(3 : ZMod 11), 3] 4 ((a 3 [3, 3] * 3 + a 3 [3, 3] * 3) • (4 : ZMod 11)) ∧
      ¬ plainMultiVerify e11 1 a [(3 : ZMod 11), 3] 4
        ((a 3 [3, 3] * 3 + a 3 [3, 3] * 3) • (4 : ZMod 11)) ∧
      multiVerify e11 1 a (List.replicate 11 (3 : ZMod 11)) 4 0 ∧
      ¬ plainMultiVerify e11 1 a (List.replicate 11 (3 : ZMod 11)) 4 0 := by
  intro a sks L σ
  have hhon : plainMultiVerify e11 1 a L 4 σ :=
    plainMultiVerify_honest e11 1 a sks 4 (by decide) (by decide)
  have hperm : L.Perm [7, 3, 5] := by decide
  refine ⟨hhon,
    plainMultiVerify_weighted_of_verify e11 1 a L 4 _ (by decide) (by decide) (by decide)
      (by decide),
    (plainMultiVerify_perm e11 1 hperm (fun _ _ => rfl) 4 σ).mp hhon,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Non-degenerate unweighted rogue-key forgery over `ZMod 11` (`pk₁ = 3`, `β = 5`, `pk₂ = 2 ≠ 3`,
`h = 4`, `σ = 9`) and `β = 0` key cancellation (`pk₂ = 8 = -3`, `keyAgg = 0`), contrasted with
exact uniformity on `ZMod 11` for both 2-key and 3-key duplicate-free lists under a uniform weight
for `pk₁ = 3`. -/
example :
    multiVerify e11 1 (fun _ _ => 1) [3, 2] 4 9 ∧
      keyAgg (fun _ _ => (1 : ZMod 11)) [(3 : ZMod 11), -3] = 0 ∧
      ((PMF.uniformOfFintype (ZMod 11)).map fun a₁ =>
        keyAgg (fun pk _ => Function.update (fun _ => (6 : ZMod 11)) (3 : ZMod 11) a₁ pk)
          [(3 : ZMod 11), 2]) = PMF.uniformOfFintype (ZMod 11) ∧
      ((PMF.uniformOfFintype (ZMod 11)).map fun a₁ =>
        keyAgg (fun pk _ => Function.update (fun pk : ZMod 11 => pk + 1) (3 : ZMod 11) a₁ pk)
          [(3 : ZMod 11), 2, 7]) = PMF.uniformOfFintype (ZMod 11) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine ⟨by decide, by decide, ?_, ?_⟩
  · exact uniform_keyAgg (by simp) (by decide) (by decide) (by decide +revert) _
  · exact uniform_keyAgg (by simp) (by decide) (by decide) (by decide +revert) _

/-- Necessity of `pk₁ ≠ 0` in `uniform_keyAgg`: when `pk₁ = 0` and all other weights are `0`, the
aggregate key hits `0` with probability `1 ≠ 1 / 11`. -/
example :
    ((PMF.uniformOfFintype (ZMod 11)).map fun a₁ =>
      keyAgg (fun pk _ => Function.update (fun _ => (0 : ZMod 11)) (0 : ZMod 11) a₁ pk)
        [(0 : ZMod 11), 2]) 0 = 1 := by
  have h20 : (2 : ZMod 11) ≠ 0 := by decide
  have hconst : (fun a₁ : ZMod 11 =>
      keyAgg (fun pk _ => Function.update (fun _ => (0 : ZMod 11)) (0 : ZMod 11) a₁ pk)
        [(0 : ZMod 11), 2]) = fun _ => 0 :=
    funext fun a₁ => by simp [keyAgg, Function.update, h20]
  rw [hconst]
  simp only [PMF.map, Function.comp_def, PMF.bind_const, PMF.pure_apply, ↓reduceIte]

/-- KOSK extraction with multiplicity `c = 2` and two co-signers (`sks = [4, 7]`) over `ZMod 11`,
recovering a valid plain BLS signature for `pk = 3`. -/
example :
    let pk : ZMod 11 := 3
    let sks : List (ZMod 11) := [4, 7]
    let h : ZMod 11 := 5
    let σ : ZMod 11 := (2 * 3 + 4 + 7) • h
    e11 ((2 : ZMod 11)⁻¹ • (σ - (sks.map (· • h)).sum)) 1 = e11 h pk := by
  intro pk sks h σ
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hperm : [4, 3, 7, 3].Perm (List.replicate 2 pk ++ sks.map (· • (1 : ZMod 11))) := by
    decide +revert
  exact koskExtract_verify e11 1 hperm (by decide +revert) (by decide +revert)

/-- `forkExtract_coCdh` on `primePairing` at `d7` (`p = 7`, `α = 3`, `β = 5`, co-signer `2`, weights
`2` vs `6` at `pk* = 3`). -/
example :
    let a₁ : primePairing.G₁.Carrier d7 → List (primePairing.G₁.Carrier d7) →
        ZMod (primePairing.G₀.order d7) := fun pk _ => if pk = (3 : ZMod 7) then 2 else 4
    let a₂ : primePairing.G₁.Carrier d7 → List (primePairing.G₁.Carrier d7) →
        ZMod (primePairing.G₀.order d7) := fun pk _ => if pk = (3 : ZMod 7) then 6 else 4
    let L : List (primePairing.G₁.Carrier d7) := [(3 : ZMod 7), (2 : ZMod 7)]
    let σ₁ : primePairing.G₀.Carrier d7 := (1 : ZMod 7) • (5 : ZMod 7) • keyAgg a₁ L
    let σ₂ : primePairing.G₀.Carrier d7 := (2 : ZMod 7) • (5 : ZMod 7) • keyAgg a₂ L
    (a₁ (3 : ZMod 7) L - a₂ (3 : ZMod 7) L)⁻¹ •
      ((1 : ZMod 7)⁻¹ • σ₁ - (2 : ZMod 7)⁻¹ • σ₂) =
        ((3 : ZMod 7) * (5 : ZMod 7)) • primePairing.G₀.generator d7 := by
  intro a₁ a₂ L σ₁ σ₂
  have hpair : ∀ (x y : ZMod 7), primePairing.pair d7 x y = x * y := fun x y => by
    simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
  have h3 : (3 : ZMod 7) • primePairing.G₁.generator d7 = (3 : ZMod 7) := mul_one _
  have hLnd : L.Nodup := by decide
  have hLmem : (3 : ZMod 7) • primePairing.G₁.generator d7 ∈ L := by rw [h3]; simp [L]
  have hdiff : a₁ ((3 : ZMod 7) • primePairing.G₁.generator d7) L ≠
      a₂ ((3 : ZMod 7) • primePairing.G₁.generator d7) L := by
    rw [h3]; simp only [a₁, a₂, ↓reduceIte]; decide
  refine forkExtract_coCdh primePairing d7 (α := 3) (β := 5) (r₁ := 1) (r₂ := 2)
    hLnd hLmem (fun x _ hx => by rw [h3] at hx; simp [a₁, a₂, hx]) hdiff
    (by decide) (by decide) ?_ ?_
  · change primePairing.pair d7 σ₁ (1 : ZMod 7) =
      primePairing.pair d7 ((1 : ZMod 7) * ((5 : ZMod 7) * 1)) (keyAgg a₁ L)
    rw [hpair, hpair]
    change (1 : ZMod 7) * (5 * keyAgg a₁ L) * 1 = 1 * (5 * 1) * keyAgg a₁ L
    ring
  · change primePairing.pair d7 σ₂ (1 : ZMod 7) =
      primePairing.pair d7 ((2 : ZMod 7) * ((5 : ZMod 7) * 1)) (keyAgg a₂ L)
    rw [hpair, hpair]
    change (2 : ZMod 7) * (5 * keyAgg a₂ L) * 1 = 2 * (5 * 1) * keyAgg a₂ L
    ring

/-- `KoskWins` boundary checks on `primePairing` at `d7`: rejects a replayed signed message and
multiplicity `7 ≡ 0 (mod 7)`, and accepts a fresh message with a valid unweighted multi-signature
for multiplicity `2` and one known co-signer `sk = 4`. -/
example :
    ¬ KoskWins (P := primePairing) (d := d7) (3 : ZMod 7)
        ⟨2, [4], [true], (2 * 3 + 4 : ZMod 7) • (5 : ZMod 7)⟩ (5 : ZMod 7) [[true]] ∧
      ¬ KoskWins (P := primePairing) (d := d7) (3 : ZMod 7)
        ⟨7, [4], [false], (4 : ZMod 7) • (5 : ZMod 7)⟩ (5 : ZMod 7) [[true]] ∧
      KoskWins (P := primePairing) (d := d7) (3 : ZMod 7)
        ⟨2, [4], [false], (2 * 3 + 4 : ZMod 7) • (5 : ZMod 7)⟩ (5 : ZMod 7) [[true]] := by
  refine ⟨by simp [KoskWins], ?_, ?_⟩
  · intro ⟨h7, _, _⟩
    exact h7 (by decide)
  · refine ⟨by decide, by decide, ?_⟩
    change primePairing.pair d7 ((2 * 3 + 4 : ZMod 7) * 5) (1 : ZMod 7) =
      primePairing.pair d7 5 ((1 : ZMod 7) * 3 + ((1 : ZMod 7) * 3 + ((1 : ZMod 7) * (4 * 1) + 0)))
    simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
    ring

/-- Concrete `(1, 2)`-query `KoskForger` that hashes `[false]`, signs `[true]`, hashes `[true]`,
and replays the signed message `[true]` with multiplicity `2` and one known co-signer `sk = 4`. -/
private noncomputable def replayForger (P : PairingGroupFamily) (d : P.G₀.Desc) :
    KoskForger P d where
  Coins := Unit
  coins := PMF.pure ()
  forge _ _ := do
    let _ ← OracleComp.query (.inr [false])
    let s ← OracleComp.query (.inl [true])
    let h ← OracleComp.query (.inr [true])
    return ⟨2, [4], [true],
      (2 : ZMod (P.G₀.order d)) • s + (4 : ZMod (P.G₀.order d)) • h⟩

private theorem replayForger_spec (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] :
    let A := replayForger P d
    A.CallBounded 1 2 ∧ (koskToBls A).CallBounded 1 3 ∧ koskGame P d A true = 0 := by
  intro A
  have hcb : A.CallBounded 1 2 := fun _ _ =>
    ⟨((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [false])).bind
      fun _ => (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [true])).bind
      fun _ => (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide),
     ((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [false])).bind
      fun _ => (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [true])).bind
      fun _ => (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)⟩
  have hzero : koskGame P d A true = 0 := by
    by_contra hne
    have hmem : true ∈ (koskGame P d A).support := (PMF.mem_support_iff _ _).mpr hne
    rw [koskGame_eq] at hmem
    simp only [A, replayForger, interp_norm, handler, StateT.run] at hmem
    simp [Bind.bind, Pure.pure, StateT.bind, StateT.pure, KoskWins] at hmem
  exact ⟨hcb, hcb.koskToBls, hzero⟩

/-- Exercising signing-query logging, hash querying, `koskToBls` query overhead, and `koskGame = 0`
on a replayed signature on `primePairing` at `d7`. -/
example :
    let A := replayForger primePairing d7
    A.CallBounded 1 2 ∧ (koskToBls A).CallBounded 1 3 ∧ koskGame primePairing d7 A true = 0 := by
  have ⟨hcb, hto, hzero⟩ := replayForger_spec primePairing d7
  have hdec : ∀ (a b : ZMod d7.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d7 a b) =
        @decide (a = b) (ZMod.decidableEq d7.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  exact ⟨hcb, hto, by simpa only [hdec] using hzero⟩

/-- Concrete `(1, 1)`-query `pk`-reading winning `KoskForger` on `primePairing` at `d7`: signs
`[false]`, hashes `[true]`, and outputs a valid unweighted multi-signature on `[true]` for
multiplicity `2` and known co-signer `sk = 4` using `pk = α • 1 = α` in `ZMod 7`. -/
private noncomputable def winKoskForger : KoskForger primePairing d7 where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let _ ← OracleComp.query (.inl [false])
    let h ← OracleComp.query (.inr [true])
    return ⟨2, [4], [true], (2 * (pk : ZMod 7) + 4) • h⟩

private theorem winKoskForger_callBounded : winKoskForger.CallBounded 1 1 := fun _ _ =>
  ⟨((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by decide),
   ((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by decide)⟩

private theorem koskGame_winKoskForger_true :
    koskGame primePairing d7 winKoskForger true = 1 := by
  have hfalse : koskGame primePairing d7 winKoskForger false = 0 := by
    by_contra hne
    have hmem : false ∈ (koskGame primePairing d7 winKoskForger).support :=
      (PMF.mem_support_iff _ _).mpr hne
    have hne01 : ([true] : List Bool) ≠ [false] := by decide
    have ho₀ : oracle (ZMod 7) [false] [] =
        (PMF.uniformOfFintype (ZMod 7)).map fun h₀ => (h₀, [([false], h₀)]) := by
      change (oracle (ZMod 7) [false]).run [] = _
      rw [run_oracle_of_lookup_eq_none rfl]
      rfl
    have ho₁ : ∀ h₀ : ZMod 7,
        oracle (ZMod 7) [true] [([false], h₀)] =
          (PMF.uniformOfFintype (ZMod 7)).map fun h₁ =>
            (h₁, [([true], h₁), ([false], h₀)]) := fun h₀ => by
      change (oracle (ZMod 7) [true]).run [([false], h₀)] = _
      rw [run_oracle_of_lookup_eq_none (by simp [hne01])]
      rfl
    rw [koskGame_eq] at hmem
    simp only [winKoskForger, interp_norm, handler, PairingGroupFamily.blsTypedROMScheme] at hmem
    simp only [StateT.run, Functor.map, Bind.bind, Pure.pure, pmf_norm, ho₀, ho₁] at hmem
    supp_cases hmem with ⟨α, h₀, h₁, hfin⟩
    have hr₁ : oracle (ZMod 7) [true] [([true], h₁), ([false], h₀)] =
        PMF.pure (h₁, [([true], h₁), ([false], h₀)]) :=
      run_oracle_of_lookup_eq_some (by simp [List.lookup, BEq.beq])
    have hwin : KoskWins (P := primePairing) (d := d7) α
        ⟨2, [4], [true], (2 * α + 4) * h₁⟩ h₁ [[false]] := by
      refine ⟨?_, ?_, ?_⟩
      · change (2 : ZMod 7) ≠ 0
        decide
      · change ([true] : List Bool) ∉ [[false]]
        decide
      · change primePairing.pair d7 ((2 * α + 4) * h₁) (1 : ZMod 7) =
          primePairing.pair d7 h₁ ((1 : ZMod 7) * α +
            ((1 : ZMod 7) * α + ((1 : ZMod 7) * (4 * 1) + 0)))
        simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
        ring
    simp only [hr₁, pmf_norm, PMF.support_pure, Set.mem_singleton_iff] at hfin
    obtain ⟨_, rfl, hfin⟩ := hfin
    simp only [smul_eq_mul, mul_one, decide_eq_false_iff_not, Bool.false_eq] at hfin
    exact hfin hwin
  have hsum := (koskGame primePairing d7 winKoskForger).tsum_coe
  rw [tsum_bool] at hsum
  simpa [hfalse] using hsum

/-- Concrete `pk`-reading winning witness on `primePairing` at `d7`: `winKoskForger` calls both
`Sign` and `H₀`, satisfies `KoskForger.CallBounded 1 1` (and `(koskToBls winKoskForger)` satisfies
`CallBounded 1 2`), wins `koskGame` with probability `1`, and gives positive LHS `1` in both
`succProbability_koskGame_le_single` and `succProbability_koskGame_le_coCdh`. -/
example :
    winKoskForger.CallBounded 1 1 ∧
      (koskToBls winKoskForger).CallBounded 1 2 ∧
      koskGame primePairing d7 winKoskForger true = 1 ∧
      (1 : NNReal) ≤ Game.succProbability
        (eufCmaGame (primePairing.blsTypedROMScheme d7) (koskToBls winKoskForger)) ∧
      (1 : ℝ) ≤ 2.72 * ((1 : ℕ) + 1 : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d7))
        let β ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d7))
        let z ← primePairing.blsBankedReduction d7 (koskToBls winKoskForger) (1 + (1 + 1) + 1)
          ((PMF.uniformOfFintype (Fin (1 + 1))).map fun i => decide (i.val = 0))
          (α • primePairing.G₀.generator d7) (α • primePairing.G₁.generator d7)
          (β • primePairing.G₀.generator d7)
        return decide (z = (α * β) • primePairing.G₀.generator d7)) : ℝ) := by
  have h1 := koskGame_winKoskForger_true
  have hsucc : Game.succProbability (koskGame primePairing d7 winKoskForger) = 1 := by
    simp [Game.succProbability, h1]
  have hsingle := succProbability_koskGame_le_single winKoskForger
  have hcdh := succProbability_koskGame_le_coCdh winKoskForger winKoskForger_callBounded
  rw [hsucc] at hsingle hcdh
  have hdec : ∀ (a b : ZMod d7.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d7 a b) =
        @decide (a = b) (ZMod.decidableEq d7.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  exact ⟨winKoskForger_callBounded, winKoskForger_callBounded.koskToBls, h1, hsingle,
    by simpa only [hdec, NNReal.coe_one] using hcdh⟩

/-- Word-level `koskWordVerify` boundary witnesses on `biDecodablePrimePairing` at `d7`, exercising
honest acceptance and killing every single-guard omission (non-canonical `G₁` key, identity `G₁`
key, non-canonical `G₀` digest, identity `G₀` digest, non-canonical `G₀` signature, zero
multiplicity, non-canonical multiplicity `7` and shifted `9 = 2 + 7`, zero co-signer scalar `0`,
shifted co-signer scalar `11 = 4 + 7`, cancelling zero aggregate key `[1]`, and wrong signature). -/
example :
    let pk := biDecodablePrimePairing.G₁.encode d7
      ((3 : ZMod 7) • biDecodablePrimePairing.G₁.generator d7)
    let pkZero := biDecodablePrimePairing.G₁.encode d7 (0 : ZMod 7)
    let hWord := biDecodablePrimePairing.G₀.encode d7 (5 : ZMod 7)
    let hZero := biDecodablePrimePairing.G₀.encode d7 (0 : ZMod 7)
    let σGood := biDecodablePrimePairing.G₀.encode d7 (((2 : ZMod 7) * 3 + 4) • (5 : ZMod 7))
    let σCoOnly := biDecodablePrimePairing.G₀.encode d7 ((4 : ZMod 7) • (5 : ZMod 7))
    koskWordVerify biDecodablePrimePairing d7 pk hWord ⟨2, [4], [false], σGood⟩ = true ∧
      koskWordVerify biDecodablePrimePairing d7 (10 : ℕ).bits hWord
        ⟨2, [4], [false], σGood⟩ = false ∧
      koskWordVerify biDecodablePrimePairing d7 pkZero hWord
        ⟨2, [4], [false], σCoOnly⟩ = false ∧
      koskWordVerify biDecodablePrimePairing d7 pk (12 : ℕ).bits
        ⟨2, [4], [false], σGood⟩ = false ∧
      koskWordVerify biDecodablePrimePairing d7 pk hZero
        ⟨1, [], [false], hZero⟩ = false ∧
      koskWordVerify biDecodablePrimePairing d7 pk hWord
        ⟨2, [4], [false], (8 : ℕ).bits⟩ = false ∧
      koskWordVerify biDecodablePrimePairing d7 pk hWord
        ⟨0, [4], [false], σCoOnly⟩ = false ∧
      koskWordVerify biDecodablePrimePairing d7 pk hWord
        ⟨7, [4], [false], σCoOnly⟩ = false ∧
      koskWordVerify biDecodablePrimePairing d7 pk hWord
        ⟨9, [4], [false], σGood⟩ = false ∧
      koskWordVerify biDecodablePrimePairing d7 pk hWord
        ⟨2, [4, 0], [false], σGood⟩ = false ∧
      koskWordVerify biDecodablePrimePairing d7 pk hWord
        ⟨2, [11], [false], σGood⟩ = false ∧
      koskWordVerify biDecodablePrimePairing d7 pk hWord
        ⟨2, [1], [false], hZero⟩ = false ∧
      koskWordVerify biDecodablePrimePairing d7 pk hWord
        ⟨2, [4], [false], hZero⟩ = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using koskWordVerify_honest biDecodablePrimePairing d7 (3 : ZMod 7) (by decide) 2 [4]
      [false] (5 : ZMod 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact koskWordVerify_eq_false_of_not_isElem₁ biDecodablePrimePairing d7 _ _ _ (by decide)
  · exact koskWordVerify_eq_false_of_pk_zero biDecodablePrimePairing d7 _ _
  · exact koskWordVerify_eq_false_of_not_isElem₀_digest biDecodablePrimePairing d7 _ _ _
      (by decide)
  · exact koskWordVerify_eq_false_of_digest_zero biDecodablePrimePairing d7 _ _
  · exact koskWordVerify_eq_false_of_not_isElem₀_sig biDecodablePrimePairing d7 _ _ _ (by decide)
  · exact koskWordVerify_eq_false_of_mult_eq_zero biDecodablePrimePairing d7 _ _ _ rfl
  · exact koskWordVerify_eq_false_of_order_le_mult biDecodablePrimePairing d7 _ _ _ (by decide)
  · exact koskWordVerify_eq_false_of_order_le_mult biDecodablePrimePairing d7 _ _ _ (by decide)
  · exact koskWordVerify_eq_false_of_coSignerSk_eq_zero biDecodablePrimePairing d7 _ _ _
      (by decide)
  · exact koskWordVerify_eq_false_of_coSignerSk_ge biDecodablePrimePairing d7 _ _ _
      ⟨11, List.mem_singleton_self _, by decide⟩
  · exact koskWordVerify_eq_false_of_aggKey_zero biDecodablePrimePairing d7 _ _ _ (by
      have hsmul (k : ℕ) (x : ZMod 7) :
          primeSMul (d7, k, x.val.bits) = ((k : ZMod 7) • x).val.bits :=
        biDecodablePrimePairing.G₁.smul_encode d7 k x
      have hadd (x y : ZMod 7) :
          primeAdd (d7, x.val.bits, y.val.bits) = (x + y).val.bits :=
        biDecodablePrimePairing.G₁.add_encode d7 x y
      simp only [koskAggKeyWord, List.sum_cons, List.sum_nil, add_zero, hsmul, hadd]
      decide)
  · refine Bool.eq_false_iff.mpr fun h => ?_
    obtain ⟨u, hh, σ, hdecPk, _, hdecH, _, hdecSig, _, _, _, _, hver⟩ :=
      (koskWordVerify_eq_true_iff biDecodablePrimePairing d7 _ _ _).mp h
    rw [biDecodablePrimePairing.decode₁_encode, Option.some.injEq] at hdecPk
    rw [biDecodablePrimePairing.decode₀_encode, Option.some.injEq] at hdecH hdecSig
    subst hdecPk hdecH hdecSig
    have hfalse : (0 : ZMod 7) = 5 * (3 + (3 + 4)) := by
      simpa [multiVerify, keyAgg, koskKeys, biDecodablePrimePairing, primeDecodablePairing,
        DecodablePairingGroupFamily.ofDecodable, primeDecodableFields, primeFields,
        PrimeOrderGroupFamily.self, d7] using hver
    exact (by decide : (0 : ZMod 7) ≠ 5 * (3 + (3 + 4))) hfalse

/-- Universal `< q` scalar-shift, zero-digest, identity co-signer, and zero-aggregate-key
regression checks across every `BiDecodablePairingGroupFamily`: an honest output verifies, while
shifting `mult` or `s₀` by `+ q`, forging at `hWord = encode₀ 0`, appending identity co-signer `0`,
or cancelling `aggKey` to `encode₁ 0` are all rejected by `koskWordVerify`. -/
example (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) (hα : α ≠ 0) (mult s₀ : ℕ) (rest : List ℕ) (msg : List Bool)
    (h : P.G₀.Carrier d) (hh : h ≠ 0) (hmultPos : 0 < mult) (hmultLt : mult < P.G₀.order d)
    (hsks : ∀ s ∈ s₀ :: rest, 0 < s ∧ s < P.G₀.order d)
    (hagg : ((mult : ZMod (P.G₀.order d)) * α + ((s₀ :: rest).sum : ZMod (P.G₀.order d))) ≠ 0) :
    let q := P.G₀.order d
    let pk := P.G₁.encode d (α • P.G₁.generator d)
    let hWord := P.G₀.encode d h
    let sig := P.G₀.encode d
      (((mult : ZMod q) * α + ((s₀ :: rest).sum : ZMod q)) • h)
    let out : KoskWordOutput := ⟨mult, s₀ :: rest, msg, sig⟩
    let outShiftMult : KoskWordOutput := { out with mult := out.mult + q }
    let outShiftSk : KoskWordOutput := ⟨mult, (s₀ + q) :: rest, msg, sig⟩
    let outZeroCo : KoskWordOutput := { out with coSignerSks := out.coSignerSks ++ [0] }
    let cancelSk := (-((mult : ZMod q) * α)).val
    let outCancel : KoskWordOutput := ⟨mult, [cancelSk], msg, P.G₀.encode d 0⟩
    koskWordVerify P d pk hWord out = true ∧
      outShiftMult ≠ out ∧ koskWordVerify P d pk hWord outShiftMult = false ∧
      outShiftSk ≠ out ∧ koskWordVerify P d pk hWord outShiftSk = false ∧
      koskWordVerify P d pk (P.G₀.encode d 0) ⟨1, [], msg, P.G₀.encode d 0⟩ = false ∧
      outZeroCo ≠ out ∧ koskWordVerify P d pk hWord outZeroCo = false ∧
      koskWordVerify P d pk hWord outCancel = false := by
  have hpos : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have : NeZero (P.G₀.order d) := ⟨hpos.ne'⟩
  refine ⟨koskWordVerify_honest P d α hα mult (s₀ :: rest) msg h hh hmultPos hmultLt hsks hagg,
    fun heq => by have hm := congrArg KoskWordOutput.mult heq; dsimp only at hm; omega,
    koskWordVerify_eq_false_of_order_le_mult P d _ _ _ (Nat.le_add_left _ _),
    fun heq => by
      have hs := congrArg KoskWordOutput.coSignerSks heq
      dsimp only at hs; injection hs with hhead _; omega,
    koskWordVerify_eq_false_of_coSignerSk_ge P d _ _ _
      ⟨s₀ + P.G₀.order d, List.mem_cons_self, Nat.le_add_left _ _⟩,
    koskWordVerify_eq_false_of_digest_zero P d _ _,
    fun heq => by
      have hl := congrArg (List.length ∘ KoskWordOutput.coSignerSks) heq
      simp only [Function.comp_apply, List.length_append, List.length_singleton] at hl; omega,
    koskWordVerify_eq_false_of_coSignerSk_eq_zero P d _ _ _ (by simp),
    koskWordVerify_eq_false_of_aggKey_zero P d _ _ _ (by
      simp only [koskAggKeyWord, List.sum_cons, List.sum_nil, add_zero, P.G₁.smul_encode,
        P.G₁.add_encode, ZMod.natCast_zmod_val, neg_smul, mul_smul, add_neg_cancel])⟩

/-- Universal `PrimeOrderGroupFamily.nonzeroSigKeyGen` efficiency, completeness, and
`koskWordGame` / `koskWordVerify` alignment checks across every `BiDecodablePairingGroupFamily`:
1. `P.G₁.toFamily.nonzeroSigKeyGen` is uniform strict PPT (`isPPTOn_nonzeroSigKeyGen`).
2. `(P.G₁.encode d 0, [])` never lies in the support of `P.G₁.toFamily.nonzeroSigKeyGen`.
3. Every `(pk, sk)` in `P.G₁.toFamily.nonzeroSigKeyGen` support has `pk ≠ P.G₁.encode d 0` and
   signs every nonzero digest `h` into a signature accepted by `koskWordVerify`.
4. Both the 0-query non-canonical output `⟨q + 1, [q], msg, encode₀ 0⟩` and the 0-query zero
   signature `⟨1, [], msg, encode₀ 0⟩` achieve `Game.succProbability = 0` in `koskWordGame`. -/
example (P : BiDecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    [∀ n, Fintype (P.G₀.Carrier (description n))] (n : ℕ) (msg : List Bool)
    (h : P.G₀.Carrier (description n)) (hh : h ≠ 0) :
    let d := description n
    IsPPTOn (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary P.G₀.encDesc)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        (fun x => P.G₁.toFamily.nonzeroSigKeyGen x.1 x.2) ∧
      (P.G₁.encode d 0, []) ∉ (ProbComp.eval (P.G₁.toFamily.nonzeroSigKeyGen n d)).support ∧
      (∀ pk sk, (pk, sk) ∈ (ProbComp.eval (P.G₁.toFamily.nonzeroSigKeyGen n d)).support →
        pk ≠ P.G₁.encode d 0 ∧
        koskWordVerify P d pk (P.G₀.encode d h)
          ⟨1, [], msg, P.G₀.smul (d, Turing.MultiTapeTM.ofBits sk, P.G₀.encode d h)⟩ = true) ∧
      Game.succProbability (koskWordGame P description
        (fun _ d' _ => pure ⟨P.G₀.order d' + 1, [P.G₀.order d'], msg, P.G₀.encode d' 0⟩) n) = 0 ∧
      Game.succProbability (koskWordGame P description
        (fun _ d' _ => pure ⟨1, [], msg, P.G₀.encode d' 0⟩) n) = 0 := by
  intro d
  refine ⟨P.G₁.toFamily.isPPTOn_nonzeroSigKeyGen, fun hmem => ?_, fun pk sk hmem => ?_, ?_, ?_⟩
  · obtain ⟨α, hα, hpk, _⟩ := P.G₁.toFamily.mem_support_eval_nonzeroSigKeyGen n d hmem
    exact hα (P.G₁.toFamily.smul_generator_injective d
      (by simpa only [zero_smul] using P.G₁.encode_injective d hpk.symm))
  · obtain ⟨α, hα, rfl, rfl⟩ := P.G₁.toFamily.mem_support_eval_nonzeroSigKeyGen n d hmem
    have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    have hof : (Turing.MultiTapeTM.ofBits (P.G₁.toFamily.encScalar d α) :
        ZMod (P.G₀.order d)) = α := by
      simp only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk,
        Turing.MultiTapeTM.encNat_apply, Turing.MultiTapeTM.ofBits_bits, ZMod.natCast_zmod_val]
    refine ⟨fun heq => hα (P.G₁.toFamily.smul_generator_injective d
        (by simpa only [zero_smul] using P.G₁.encode_injective d heq)), ?_⟩
    simpa only [P.G₀.smul_encode, hof, Nat.cast_one, one_mul, List.sum_nil, Nat.cast_zero,
      add_zero] using koskWordVerify_honest P d α hα 1 [] msg h hh Nat.zero_lt_one
        (P.G₀.prime_order d).one_lt (by simp) (by simpa using hα)
  · rw [Game.succProbability_eq_zero_iff]
    simp only [koskWordGame, ProbOracleComp.runWith_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.pure_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    rw [koskWordVerify_eq_false_of_order_le_mult P d _ _ _ (Nat.le_succ _), Bool.false_and]
  · rw [Game.succProbability_eq_zero_iff]
    simp only [koskWordGame, ProbOracleComp.runWith_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.pure_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun hStar _ => ?_
    obtain ⟨(α : ZMod (P.G₀.order d)), (hα : α ≠ 0), hpk, _⟩ :=
      P.G₁.toFamily.mem_support_eval_nonzeroSigKeyGen n d hkeys
    rw [hpk]
    have hf : koskWordVerify P d (P.G₁.encode d (α • P.G₁.generator d)) (P.G₀.encode d hStar.1)
        ⟨1, [], msg, P.G₀.encode d 0⟩ = false := Bool.eq_false_iff.mpr fun ht => by
      obtain ⟨u, h', σ, hdecPk, _, hdecH, hh', hdecSig, _, _, _, _, hmv⟩ :=
        (koskWordVerify_eq_true_iff P d _ _ _).mp ht
      rw [P.decode₁_encode, Option.some.injEq] at hdecPk
      rw [P.decode₀_encode, Option.some.injEq] at hdecH hdecSig
      subst hdecPk hdecH hdecSig
      have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      simp only [multiVerify, keyAgg, koskKeys, List.replicate_one, List.map_nil, List.append_nil,
        List.map_cons, one_smul, List.sum_cons, List.sum_nil, add_zero, map_zero,
        LinearMap.zero_apply, map_smul] at hmv
      have h0 : α • hStar.1 = 0 := P.pair_right_generator_injective d (by
        dsimp only
        rw [map_smul, LinearMap.smul_apply, map_zero, LinearMap.zero_apply]
        exact hmv.symm)
      exact hh' (by rw [← inv_smul_smul₀ hα hStar.1, h0, smul_zero])
    rw [hf, Bool.false_and]

/-- Polytime-certified cofactor-2 `BiDecodablePairingGroupFamily` regression checks for
`koskWordVerify` over every odd prime `q > 2`:
1. Honest nonzero `α`, nonzero `h`, canonical `0 < mult < q`, `0 < s < q`, and nonzero aggregate
   scalar verify.
2. Non-identity torsion public key `cofactor2TorsionWord d` (`≠ encode₁ d 0`, `isElem₁ = false`)
   is rejected on the zero-key forgery `⟨mult, coSignerSks, msg, encode₀ d (coSignerSks.sum • h)⟩`.
3. Non-subgroup digest `cofactor2TorsionWord d` (`isElem₀ = false`) is rejected against every
   honest `pk` on `⟨1, [], msg, encode₀ d 0⟩`.
4. Non-subgroup shifted public key `cofactor2ShiftedWord d (α • g₁)` (`≠ encode₁ d (α • g₁)`,
   `isElem₁ = false`) is rejected on `(hHonest, outHonest)`, separating it from honest
   verification. -/
example (d : Cofactor2OddPrime) (α : ZMod d.val) (h : cofactor2PairingFamily.G₀.Carrier d)
    (hα : α ≠ 0) (hh : h ≠ 0) (mult : ℕ) (coSignerSks : List ℕ) (msg : List Bool)
    (hmultPos : 0 < mult) (hmultLt : mult < cofactor2PairingFamily.G₀.order d)
    (hsks : ∀ s ∈ coSignerSks, 0 < s ∧ s < cofactor2PairingFamily.G₀.order d)
    (hagg : ((mult : ZMod d.val) * α + (coSignerSks.sum : ZMod d.val)) ≠ 0) :
    let P := cofactor2PairingFamily
    let torsion := cofactor2TorsionWord d
    let u : P.G₁.Carrier d := α • P.G₁.generator d
    let pkHonest := P.G₁.encode d u
    let pkShifted := cofactor2ShiftedWord d u
    let hHonest := P.G₀.encode d h
    let outHonest : KoskWordOutput :=
      ⟨mult, coSignerSks, msg,
        P.G₀.encode d (((mult : ZMod d.val) * α + (coSignerSks.sum : ZMod d.val)) • h)⟩
    let outTorsion : KoskWordOutput :=
      ⟨mult, coSignerSks, msg, P.G₀.encode d ((coSignerSks.sum : ZMod d.val) • h)⟩
    let outZero : KoskWordOutput :=
      ⟨1, [], msg, P.G₀.encode d (0 : P.G₀.Carrier d)⟩
    koskWordVerify P d pkHonest hHonest outHonest = true ∧
      torsion ≠ P.G₁.encode d (0 : P.G₁.Carrier d) ∧
      P.isElem₁ (d, torsion) = false ∧
      koskWordVerify P d torsion hHonest outTorsion = false ∧
      P.isElem₀ (d, torsion) = false ∧
      koskWordVerify P d pkHonest torsion outZero = false ∧
      pkShifted ≠ pkHonest ∧
      P.isElem₁ (d, pkShifted) = false ∧
      koskWordVerify P d pkShifted hHonest outHonest = false := by
  have htor := cofactor2TorsionWord_spec d
  have hshift := cofactor2ShiftedWord_spec d (α • cofactor2PairingFamily.G₁.generator d)
  exact ⟨koskWordVerify_honest cofactor2PairingFamily d α hα mult coSignerSks msg h hh
      hmultPos hmultLt hsks hagg,
    htor.1, htor.2,
    koskWordVerify_eq_false_of_not_isElem₁ cofactor2PairingFamily d _ _ _ htor.2,
    htor.2,
    koskWordVerify_eq_false_of_not_isElem₀_digest cofactor2PairingFamily d _ _ _ htor.2,
    hshift.1, hshift.2,
    koskWordVerify_eq_false_of_not_isElem₁ cofactor2PairingFamily d _ _ _ hshift.2⟩

/-- Nonvacuity of `KoskWordUnforgeable`: fails on `biDecodablePrimePairing` at constant `d7`,
because `koskGenSigWordForger` wins with exact probability `1 / 7`. -/
example : ¬ KoskWordUnforgeable biDecodablePrimePairing (fun _ => d7) := by
  intro hunf
  have hneg := hunf (koskGenSigWordForger biDecodablePrimePairing.toPairingGroupFamily)
    (isOraclePPT_koskGenSigWordForger biDecodablePrimePairing.toPairingGroupFamily)
  have hlb : ∀ n : ℕ, (7 : NNReal)⁻¹ ≤
      Game.succProbability (koskWordGame biDecodablePrimePairing (fun _ => d7)
        (koskGenSigWordForger biDecodablePrimePairing.toPairingGroupFamily) n) := fun n => by
    rw [succProbability_koskWordGame_genSig_eq]
    exact le_rfl
  exact not_negligible_of_eventually_ge (by norm_num) (Filter.Eventually.of_forall hlb) hneg

/-- Concrete `0`-query guessing bounds and `Game.SuccWithin` refutations on `d7`:
`koskGenSigWordForger` (`0`-query, exact `= 1 / 7`, refuting `< 1 / 8`), `koskZeroSigForger`
(`= 13 / 49`, refuting `< 12 / 49`), and plain-PK `bdnZeroSigForger` (`= 127 / 343 > 13 / 49`,
strictly larger due to `H₁([pk])(pk) = 0`, refuting `< 126 / 343`). -/
example :
    (∀ k d pk,
      (koskGenSigWordForger biDecodablePrimePairing.toPairingGroupFamily k d pk).IsQueryBounded 0) ∧
      Game.succProbability (koskWordGame biDecodablePrimePairing (fun _ => d7)
        (koskGenSigWordForger biDecodablePrimePairing.toPairingGroupFamily) 0) = (7 : NNReal)⁻¹ ∧
      ¬ Game.SuccWithin (fun A k => koskWordGame biDecodablePrimePairing (fun _ => d7) A k)
        (fun (_ : ℕ) (_ : Unit) A => ∀ k d pk, (A k d pk).IsQueryBounded 0)
        (fun _ _ => (8 : NNReal)⁻¹) ∧
      (koskZeroSigForger primePairing d7).CallBounded 0 0 ∧
      Game.succProbability (koskGame primePairing d7 (koskZeroSigForger primePairing d7)) =
        (13 : NNReal) / 49 ∧
      ¬ Game.SuccWithin (fun A _ => koskGame primePairing d7 A)
        (fun (_ : ℕ) (_ : Unit) A => A.CallBounded 0 0) (fun _ _ => (12 : NNReal) / 49) ∧
      (bdnZeroSigForger primePairing d7).CallBounded 0 0 0 ∧
      Game.succProbability (eufCmaGame primePairing d7 (bdnZeroSigForger primePairing d7)) =
        (127 : NNReal) / 343 ∧
      ((13 : NNReal) / 49 < 127 / 343) ∧
      ¬ Game.SuccWithin (fun A _ => eufCmaGame primePairing d7 A)
        (fun (_ : ℕ) (_ : Unit) A => A.CallBounded 0 0 0) (fun _ _ => (126 : NNReal) / 343) := by
  have hord : primePairing.G₀.order d7 = 7 := rfl
  have hordB : biDecodablePrimePairing.G₀.order d7 = 7 := rfl
  refine ⟨fun k d pk => isQueryBounded_koskGenSigWordForger _ k d pk, ?_, ?_,
    callBounded_koskZeroSigForger _ _, ?_, ?_, callBounded_bdnZeroSigForger _ _, ?_, by norm_num,
    ?_⟩
  · rw [succProbability_koskWordGame_genSig_eq, hordB]; norm_num
  · refine not_succWithin_koskWordGame_of_genSig biDecodablePrimePairing (fun _ => d7)
      (Resource := Unit)
      (Within := fun _ _ A => ∀ k d pk, (A k d pk).IsQueryBounded 0)
      (n := 0) (r := ())
      (fun k d pk => isQueryBounded_koskGenSigWordForger _ k d pk) ?_
    rw [hordB]; norm_num
  · rw [succProbability_koskGame_zeroSig_eq, hord]; norm_num
  · refine not_succWithin_koskGame_of_zeroSig primePairing d7
      (Resource := Unit) (Within := fun _ _ A => A.CallBounded 0 0)
      (n := 0) (r := ()) (callBounded_koskZeroSigForger _ _) ?_
    rw [hord]; norm_num
  · rw [succProbability_bdnEufCmaGame_zeroSig_eq, hord]; norm_num
  · refine not_succWithin_bdnEufCmaGame_of_zeroSig primePairing d7
      (Resource := Unit) (Within := fun _ _ A => A.CallBounded 0 0 0)
      (n := 0) (r := ()) (callBounded_bdnZeroSigForger _ _) ?_
    rw [hord]; norm_num

/-- Non-degenerate `< 1` RHS arithmetic check (`c = e = keyC = keyD = 1`, `n = 20`,
`ε = 1 / 2 ^ 12`, `q = 7`) for the Coron formula appearing in
`exists_koskWordGame_savedCoin_le_coCdh_of_isOraclePPT` (checks only the RHS expression at chosen
parameters, not a fixed-`n` bound extracted from an adversary), paired with a positive invocation
of `exists_koskWordGame_savedCoin_le_coCdh_of_isOraclePPT` on `koskGenSigWordForger` (alongside
the `not_succWithin_koskWordGame_of_genSig` negative witness above). -/
example :
    (let budget := savedCoinBudget 1 1 1 1 20
     5.44 * ((budget + 1 : ℕ) : ℝ) *
         ((1 / 2 ^ 12 : ℝ) + ((budget + budget + 1 : ℕ) : ℝ) / 2 ^ 20) +
       (7 : ℝ)⁻¹ + 3 / 2 ^ 20 < 1) ∧
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
      (B : Probability.ControlTime.ControlProfile),
      PolynomiallyBounded B.profile ∧
      (∀ n : ℕ,
        PairingGroupFamily.WithinCoCDHControl biDecodablePrimePairing.toPairingGroupFamily n B
          (biDecodablePrimePairing.toDecodablePairingGroupFamily.blsBankedCoCDHAdversary
            machine c e keyC keyD)) ∧
      ∀ n : ℕ,
        let budget := savedCoinBudget c e keyC keyD n
        (Game.succProbability (koskWordGame biDecodablePrimePairing (fun _ => d7)
          (koskGenSigWordForger biDecodablePrimePairing.toPairingGroupFamily) n) : ℝ) ≤
          5.44 * ((budget + 1 : ℕ) : ℝ) *
            ((Game.succProbability
              (biDecodablePrimePairing.G₀.coCdhGame biDecodablePrimePairing.G₁
                (fun _ => PMF.pure d7)
                (biDecodablePrimePairing.toDecodablePairingGroupFamily.blsBankedCoCDHAdversary
                  machine c e keyC keyD) n) : ℝ) +
              ((budget + budget + 1 : ℕ) : ℝ) / 2 ^ n) +
            (biDecodablePrimePairing.G₀.order d7 : ℝ)⁻¹ + 3 / 2 ^ n := by
  refine ⟨by simp only [savedCoinBudget]; norm_num, ?_⟩
  exact exists_koskWordGame_savedCoin_le_coCdh_of_isOraclePPT biDecodablePrimePairing
    (description := fun _ => d7)
    (Turing.MultiTapeTM.ComputableInPolyTime.const (encOut := encPrime) d7)
    (isOraclePPT_koskGenSigWordForger biDecodablePrimePairing.toPairingGroupFamily)

/-! ### Word-level plain-PK BDN verifier and `PlainWordEUFCMA` witnesses -/

/-- Word-level `plainWordVerify` positive and negative boundary witnesses on
`biDecodablePrimePairing` at `d7`:
1. Accepts an honest 2-signer multi-signature on `[3, 4]` via `plainWordVerify_honest`.
2. Rejects empty `[]`, duplicate `[3, 3]`, and `List.replicate 7 (encode 3)` with `encode 0`.
3. Rejects a non-canonical `G₁` key word `(7 : ℕ).bits`, identity key `[encode₁ 0]`, non-canonical
   `G₀` digest `(7 : ℕ).bits`, zero digest `encode₀ 0`, zero aggregate key (`w := 0`), non-canonical
   `G₀` signature word `(7 : ℕ).bits`, and wrong signature word `encode 0`. -/
example :
    let w : biDecodablePrimePairing.G₁.Carrier d7 → ZMod (biDecodablePrimePairing.G₀.order d7) :=
      fun pk => pk + 1
    let h : biDecodablePrimePairing.G₀.Carrier d7 := (5 : ZMod 7)
    let hWord := biDecodablePrimePairing.G₀.encode d7 h
    let pkZero := biDecodablePrimePairing.G₁.encode d7 (0 : ZMod 7)
    let pk3 := biDecodablePrimePairing.G₁.encode d7 (3 : ZMod 7)
    let pk4 := biDecodablePrimePairing.G₁.encode d7 (4 : ZMod 7)
    let σGood := biDecodablePrimePairing.G₀.encode d7 ((w 3 * 3 + w 4 * 4) • h)
    let σDup := biDecodablePrimePairing.G₀.encode d7 ((w 3 * 3 + w 3 * 3) • h)
    let σZero := biDecodablePrimePairing.G₀.encode d7 (0 : ZMod 7)
    plainWordVerify biDecodablePrimePairing d7 w hWord ⟨[pk3, pk4], [false], σGood⟩ = true ∧
      plainWordVerify biDecodablePrimePairing d7 w hWord ⟨[], [false], σZero⟩ = false ∧
      plainWordVerify biDecodablePrimePairing d7 w hWord ⟨[pk3, pk3], [false], σDup⟩ = false ∧
      plainWordVerify biDecodablePrimePairing d7 w hWord
        ⟨List.replicate 7 pk3, [false], σZero⟩ = false ∧
      plainWordVerify biDecodablePrimePairing d7 w hWord
        ⟨[(7 : ℕ).bits, pk4], [false], σGood⟩ = false ∧
      plainWordVerify biDecodablePrimePairing d7 w hWord ⟨[pkZero], [false], σZero⟩ = false ∧
      plainWordVerify biDecodablePrimePairing d7 w (7 : ℕ).bits
        ⟨[pk3, pk4], [false], σZero⟩ = false ∧
      plainWordVerify biDecodablePrimePairing d7 w σZero ⟨[pk3, pk4], [false], σZero⟩ = false ∧
      plainWordVerify biDecodablePrimePairing d7 (fun _ => 0) hWord
        ⟨[pk3, pk4], [false], σZero⟩ = false ∧
      plainWordVerify biDecodablePrimePairing d7 w hWord
        ⟨[pk3, pk4], [false], (7 : ℕ).bits⟩ = false ∧
      plainWordVerify biDecodablePrimePairing d7 w hWord ⟨[pk3, pk4], [false], σZero⟩ = false := by
  intro w h hWord pkZero pk3 pk4 σGood σDup σZero
  have hGood : plainWordVerify biDecodablePrimePairing d7 w hWord ⟨[pk3, pk4], [false], σGood⟩ =
      true := by
    have hsig : σGood = biDecodablePrimePairing.G₀.encode d7
        ([(3 : ZMod 7), 4].map fun sk =>
          sign (fun pk' _ => w pk') sk (sk • biDecodablePrimePairing.G₁.generator d7)
            ([(3 : ZMod 7), 4].map (· • biDecodablePrimePairing.G₁.generator d7)) h).sum := rfl
    simpa [pk3, pk4, hWord, hsig, biDecodablePrimePairing, primeDecodablePairing,
      primeDecodableFields, primeFields, PrimeOrderGroupFamily.self] using
      plainWordVerify_honest biDecodablePrimePairing d7 w [(3 : ZMod 7), 4] [false] h
        (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨hGood, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    plainWordVerify_eq_false_of_aggKey_zero biDecodablePrimePairing d7 (fun _ => 0) hWord _ (by
      have hsmul (k : ℕ) (x : ZMod 7) :
          primeSMul (d7, k, x.val.bits) = ((k : ZMod 7) • x).val.bits :=
        biDecodablePrimePairing.G₁.smul_encode d7 k x
      have hadd (x y : ZMod 7) :
          primeAdd (d7, x.val.bits, y.val.bits) = (x + y).val.bits :=
        biDecodablePrimePairing.G₁.add_encode d7 x y
      have hadd0 (x : ZMod 7) :
          primeAdd (d7, x.val.bits, Nat.bits 0) = (x + 0).val.bits :=
        biDecodablePrimePairing.G₁.add_encode d7 x 0
      simp only [plainWordAggKey, pk3, pk4, ZMod.val_zero, hsmul, hadd0, hadd]
      decide),
    plainWordVerify_eq_false_of_not_isElem₀_sig biDecodablePrimePairing d7 w hWord _ (by decide),
    ?_⟩
  refine Bool.eq_false_iff.mpr fun hver => ?_
  obtain ⟨L, h', σ, hpks, _, hdecH, _, hdecSig, _, _, _, hmv⟩ :=
    (plainWordVerify_eq_true_iff biDecodablePrimePairing d7 w hWord _).mp hver
  have hL : L = [(3 : ZMod 7), 4] :=
    (List.map_injective_iff.mpr (biDecodablePrimePairing.G₁.encode_injective d7)) hpks.symm
  rw [biDecodablePrimePairing.decode₀_encode, Option.some.injEq] at hdecH hdecSig
  subst hL hdecH hdecSig
  have hfalse : (0 : ZMod 7) = 5 * ((3 + 1) * 3 + (4 + 1) * 4) := by
    simpa [w, h, multiVerify, keyAgg, biDecodablePrimePairing, primeDecodablePairing,
      primeDecodableFields, primeFields, PrimeOrderGroupFamily.self, d7] using hmv
  exact (by decide : (0 : ZMod 7) ≠ 5 * ((3 + 1) * 3 + (4 + 1) * 4)) hfalse

/-- Polytime-certified cofactor-2 regression checks for `plainWordVerify` and `plainWordQuery`
over every odd prime `q > 2`: honest nonzero `α, h` with `w (α • g₁) ≠ 0` verifies, while torsion
digest `cofactor2TorsionWord d` and shifted digest `cofactor2ShiftedWord d h` are rejected, and
`plainWordQuery` rejects torsion `pkWord` as `pure []` without colliding with `encode₁ d 0`. -/
example (d : Cofactor2OddPrime) (α : ZMod d.val) (h : cofactor2PairingFamily.G₀.Carrier d)
    (w : cofactor2PairingFamily.G₁.Carrier d → ZMod d.val) (msg : List Bool)
    (hα : α ≠ 0) (hh : h ≠ 0) (hw : w (α • cofactor2PairingFamily.G₁.generator d) ≠ 0) :
    let P := cofactor2PairingFamily
    let u : P.G₁.Carrier d := α • P.G₁.generator d
    let pkHonest := P.G₁.encode d u
    let hHonest := P.G₀.encode d h
    let torsion := cofactor2TorsionWord d
    let hShifted := cofactor2ShiftedWord d h
    let fHonest : WordPlainForgery := ⟨[pkHonest], msg, P.G₀.encode d ((w u * α) • h)⟩
    let reqTor := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) (torsion, [pkHonest])
    let reqZero := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) (P.G₁.encode d 0, [pkHonest])
    plainWordVerify P d w hHonest fHonest = true ∧
      plainWordVerify P d w torsion ⟨[pkHonest], msg, P.G₀.encode d 0⟩ = false ∧
      hShifted ≠ hHonest ∧
      plainWordVerify P d w hShifted fHonest = false ∧
      plainWordQuery P d true (true :: reqTor) = pure [] ∧
      plainWordQuery P d true (true :: reqTor) ≠ plainWordQuery P d true (true :: reqZero) := by
  have htor := cofactor2TorsionWord_spec d
  have hshift := cofactor2ShiftedWord_spec d h
  have hdecReq : ∀ p, (Turing.MultiTapeTM.Decoder.bits.pair
      Turing.MultiTapeTM.Decoder.bits.list).decode
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) p) = p :=
    (Turing.MultiTapeTM.Decoder.bits.pair Turing.MultiTapeTM.Decoder.bits.list).decode_enc
  have hagg : keyAgg (fun pk' _ => w pk')
      ([α].map (· • cofactor2PairingFamily.G₁.generator d)) ≠ 0 := by
    have : Fact d.val.Prime := ⟨d.property.1⟩
    simp only [keyAgg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      smul_smul]
    exact fun h0 => mul_ne_zero hw hα (cofactor2PairingFamily.G₁.toFamily.smul_generator_injective d
      (by simpa only [zero_smul] using h0))
  have hhon : plainWordVerify cofactor2PairingFamily d w (cofactor2PairingFamily.G₀.encode d h)
      ⟨[cofactor2PairingFamily.G₁.encode d (α • cofactor2PairingFamily.G₁.generator d)], msg,
        cofactor2PairingFamily.G₀.encode d
          ((w (α • cofactor2PairingFamily.G₁.generator d) * α) • h)⟩ = true := by
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sign] using
      plainWordVerify_honest cofactor2PairingFamily d w [α] msg h (List.cons_ne_nil _ _)
        (List.nodup_singleton _) (by simp [hα]) hh hagg
  have hqTor : plainWordQuery cofactor2PairingFamily d true
      (true :: Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
        (cofactor2TorsionWord d,
          [cofactor2PairingFamily.G₁.encode d (α • cofactor2PairingFamily.G₁.generator d)])) =
      pure [] :=
    plainWordQuery_eq_pure_nil_of_not_isElem₁ cofactor2PairingFamily d _ (by
      simp only [hdecReq]; exact Or.inl htor.2)
  refine ⟨hhon,
    plainWordVerify_eq_false_of_not_isElem₀_digest cofactor2PairingFamily d _ _ _ htor.2,
    hshift.1,
    plainWordVerify_eq_false_of_not_isElem₀_digest cofactor2PairingFamily d _ _ _ hshift.2,
    hqTor, fun heq => ?_⟩
  have hret := congrArg (OracleComp.interpret (fun
    | .inl _ => PMF.pure (0 : cofactor2PairingFamily.G₀.Carrier d)
    | .inr (.inl _) => PMF.pure (0 : cofactor2PairingFamily.G₀.Carrier d)
    | .inr (.inr _) => PMF.pure (fun _ => (1 : ZMod d.val)))) heq
  rw [hqTor, OracleComp.interpret_pure] at hret
  have hdec0 : cofactor2Decode d (2 * (0 : ZMod d.val).val).bits = some 0 :=
    cofactor2PairingFamily.decode₁_encode d 0
  have hdecU : cofactor2Decode d (2 * (α • (1 : ZMod d.val)).val).bits = some (α • 1) :=
    cofactor2PairingFamily.decode₁_encode d (α • 1)
  have : Fact (1 < d.val) := ⟨d.property.1.one_lt⟩
  dsimp only [plainWordQuery] at hret
  rw [hdecReq] at hret
  dsimp only at hret
  rw [hdec0, List.mapM_cons, hdecU, List.mapM_nil] at hret
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, interp_norm, pmf_norm,
    ZMod.val_one, Turing.MultiTapeTM.encNat_apply] at hret
  have h0 := congrArg (· ([] : List Bool)) hret
  simp only [PMF.pure_apply, ↓reduceIte, show ([] : List Bool) ≠ (1 : ℕ).bits by decide,
    one_ne_zero] at h0

/-- Universal rejection of zero public key, zero digest, and zero aggregate key in `plainWordVerify`
across every `BiDecodablePairingGroupFamily`. -/
example (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w : P.G₁.Carrier d → ZMod (P.G₀.order d)) (hWord pk msg : List Bool) :
    plainWordVerify P d w hWord ⟨[P.G₁.encode d 0], msg, P.G₀.encode d 0⟩ = false ∧
      plainWordVerify P d w (P.G₀.encode d 0) ⟨[pk], msg, P.G₀.encode d 0⟩ = false ∧
      plainWordVerify P d (fun _ => 0) hWord ⟨[pk], msg, P.G₀.encode d 0⟩ = false := by
  refine ⟨plainWordVerify_eq_false_of_mem_pk_zero P d w hWord _ List.mem_cons_self,
    plainWordVerify_eq_false_of_digest_zero P d w _, ?_⟩
  by_cases his : P.isElem₁ (d, pk) = true
  · obtain ⟨u, _, henc⟩ := P.G₁Dec.exists_decode_eq_some_of_isElem his
    change P.G₁.Carrier d at u
    change P.G₁.encode d u = pk at henc
    refine plainWordVerify_eq_false_of_aggKey_zero P d (fun _ => 0) hWord _ ?_
    rw [← henc]
    simp only [plainWordAggKey, ZMod.val_zero, P.G₁.smul_encode, Nat.cast_zero, zero_smul,
      P.G₁.add_encode, add_zero]
  · exact plainWordVerify_eq_false_of_not_isElem₁ P d (fun _ => 0) hWord _
      ⟨pk, List.mem_cons_self, Bool.eq_false_iff.mpr his⟩

/-- Explicit `0`-query `d`-reading uniform strict oracle-PPT plain-PK BDN word forger outputting
`pks = [pk]`, `msg = []`, and `sig = encode d (P.G₀.generator d)`. -/
private def plainGenSigWordForger (P : PairingGroupFamily) : PlainWordForger P :=
  fun _ d pk => pure ⟨[pk], [], P.G₀.encode d (P.G₀.generator d)⟩

private theorem isOraclePPT_plainGenSigWordForger (P : PairingGroupFamily) :
    (plainGenSigWordForger P).IsOraclePPT := by
  realize_ppt [PlainWordForger.IsOraclePPT, plainGenSigWordForger]

private theorem inv_order_sq_le_succProbability_plainWordEufCmaGame_genSig
    (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] :
    ((P.G₀.order d : ℝ≥0)⁻¹ ^ 2) ≤
      Game.succProbability
        (plainWordEufCmaGame P n d (plainGenSigWordForger P.toPairingGroupFamily n)) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hcard : Fintype.card (P.G₀.Carrier d) = P.G₀.order d := by
    simpa only [Nat.card_eq_fintype_card] using P.G₀.card_carrier d
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  rw [ENNReal.coe_pow, ENNReal.coe_inv (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero),
    ENNReal.coe_natCast, sq]
  simp only [plainWordEufCmaGame, plainGenSigWordForger, ProbOracleComp.runWith_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
  refine Probability.PMF.le_bind_apply_on_support _ fun keys hkeys => ?_
  obtain ⟨(α : ZMod (P.G₀.order d)), hα, hpk, _⟩ :=
    P.G₁.toFamily.mem_support_eval_nonzeroSigKeyGen n d hkeys
  rw [hpk, run_oracle_of_lookup_eq_none (q := ([] : List Bool)) (cache := []) rfl]
  simp only [List.map_cons, List.map_nil, P.decode₁_encode, Option.getD_some,
    run_oracle_of_lookup_eq_none (q := [α • P.G₁.generator d]) (cache := []) rfl,
    List.mem_singleton, decide_true, List.not_mem_nil, not_false_eq_true, Bool.and_true,
    Bool.true_and, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ (α⁻¹ • P.G₀.generator d))
  rw [PMF.uniformOfFintype_apply, hcard]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have hhNe : α⁻¹ • P.G₀.generator d ≠ 0 := fun h0 =>
    inv_ne_zero hα (P.G₀.smul_generator_injective d (by simpa only [zero_smul] using h0))
  have hw1 (w : P.G₁.Carrier d → ZMod (P.G₀.order d)) (hw : w (α • P.G₁.generator d) = 1) :
      plainWordVerify P d w (P.G₀.encode d (α⁻¹ • P.G₀.generator d))
        ⟨[P.G₁.encode d (α • P.G₁.generator d)], [], P.G₀.encode d (P.G₀.generator d)⟩ = true := by
    have hagg : keyAgg (fun pk' _ => w pk') ([α].map (· • P.G₁.generator d)) ≠ 0 := by
      simp only [keyAgg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw,
        one_smul]
      exact fun h0 => hα (P.G₁.toFamily.smul_generator_injective d
        (by simpa only [zero_smul] using h0))
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sign, hw,
      one_mul, smul_inv_smul₀ hα] using
      plainWordVerify_honest P d w [α] [] (α⁻¹ • P.G₀.generator d) (List.cons_ne_nil _ _)
        (List.nodup_singleton _) (by simp [hα]) hhNe hagg
  have hpi :
      ((PMF.uniformOfFintype (P.G₁.Carrier d → ZMod (P.G₀.order d))).bind fun w =>
          PMF.pure (decide (w (α • P.G₁.generator d) = 1))) true ≤
        ((PMF.uniformOfFintype (P.G₁.Carrier d → ZMod (P.G₀.order d))).bind fun w =>
          PMF.pure (plainWordVerify P d w (P.G₀.encode d (α⁻¹ • P.G₀.generator d))
            ⟨[P.G₁.encode d (α • P.G₁.generator d)], [],
              P.G₀.encode d (P.G₀.generator d)⟩)) true :=
    PMF.bind_apply_mono_on_support _ true fun w _ => by
      by_cases hw : w (α • P.G₁.generator d) = 1
      · simp only [hw, decide_true, hw1 w hw, le_rfl]
      · simp only [hw, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  refine le_trans ?_ hpi
  have hev := congrArg (fun μ => (μ.bind fun v : ZMod (P.G₀.order d) =>
      PMF.pure (decide (v = 1))) true)
    (PMF.uniformOfFintype_pi_map_eval (π := fun _ : P.G₁.Carrier d => ZMod (P.G₀.order d))
      (α • P.G₁.generator d))
  simp only [PMF.bind_map, Function.comp_def] at hev
  rw [hev, PMF.bind_apply, tsum_eq_single (1 : ZMod (P.G₀.order d))]
  · simp [PMF.uniformOfFintype_apply, ZMod.card]
  · intro b hb; simp [hb]

/-- Explicit `d`-reading uniform strict oracle-PPT plain-PK BDN word forger breaking
`biDecodablePrimePairing` with probability at least `1 / 4` for every prime `d` by querying
`H₀([])` and `H₁([pk])(pk)` and computing `((w * α * h) % d.val).bits`. -/
private def breakPlainWordForger : PlainWordForger biDecodablePrimePairing.toPairingGroupFamily :=
  fun _ d pk => do
    let lim := (Turing.MultiTapeTM.encNat (biDecodablePrimePairing.G₀.order d)).length
    let hWord ← List.take lim <$> ProbOracleComp.query (true, false :: [])
    let req := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) (pk, [pk])
    let wWord ← List.take lim <$> ProbOracleComp.query (true, true :: req)
    let αh := biDecodablePrimePairing.G₀.smul (d, Turing.MultiTapeTM.ofBits pk, hWord)
    let sig := biDecodablePrimePairing.G₀.smul (d, Turing.MultiTapeTM.ofBits wWord, αh)
    return ⟨[pk], [], sig⟩

private theorem isOraclePPT_breakPlainWordForger : breakPlainWordForger.IsOraclePPT := by
  have _ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : KoskWordInput biDecodablePrimePairing.toPairingGroupFamily =>
        Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) (x.signerPK, [x.signerPK]))
      (encKoskWordInput biDecodablePrimePairing.toPairingGroupFamily)
      Turing.MultiTapeTM.encBits :=
    (show Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : KoskWordInput biDecodablePrimePairing.toPairingGroupFamily =>
        (x.signerPK, [x.signerPK]))
      (encKoskWordInput biDecodablePrimePairing.toPairingGroupFamily)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)) by
      realize_ppt).encoding_comp
  realize_ppt [PlainWordForger.IsOraclePPT, breakPlainWordForger]

private theorem uniform_zmod_ne_zero_ge_half (d : PrimeDesc) :
    (2 : ℝ≥0∞)⁻¹ ≤ ((PMF.uniformOfFintype (ZMod d.val)).bind fun x =>
      PMF.pure (decide (x ≠ 0))) true := by
  have hq : 2 ≤ d.val := d.property.two_le
  rw [PMF.bind_apply, tsum_fintype,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod d.val))]
  have hrest : ∑ x ∈ Finset.univ.erase (0 : ZMod d.val),
      PMF.uniformOfFintype (ZMod d.val) x * PMF.pure (decide (x ≠ 0)) true =
      ((d.val - 1 : ℕ) : ℝ≥0∞) * (d.val : ℝ≥0∞)⁻¹ := by
    calc ∑ x ∈ Finset.univ.erase (0 : ZMod d.val),
          PMF.uniformOfFintype (ZMod d.val) x * PMF.pure (decide (x ≠ 0)) true
        = ∑ _ ∈ Finset.univ.erase (0 : ZMod d.val), (d.val : ℝ≥0∞)⁻¹ :=
          Finset.sum_congr rfl fun x hx => by
            simp only [PMF.uniformOfFintype_apply, ZMod.card, (Finset.mem_erase.mp hx).1, ne_eq,
              not_false_eq_true, decide_true, PMF.pure_apply, ↓reduceIte, mul_one]
      _ = ((d.val - 1 : ℕ) : ℝ≥0∞) * (d.val : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            ZMod.card, nsmul_eq_mul]
  rw [hrest]
  simp only [ne_eq, not_true_eq_false, decide_false, PMF.pure_apply, Bool.true_eq_false,
    ↓reduceIte, mul_zero, zero_add]
  rw [ENNReal.inv_le_iff_le_mul (by norm_num) (by norm_num), mul_comm ((2 : ℝ≥0∞)),
    mul_assoc, mul_comm ((d.val : ℝ≥0∞)⁻¹), ← mul_assoc, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr d.property.ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast (by omega : d.val ≤ (d.val - 1) * 2)

private theorem breakPlainWordForger_verify_true (d : PrimeDesc) (α h : ZMod d.val)
    (w : biDecodablePrimePairing.G₁.Carrier d → ZMod (biDecodablePrimePairing.G₀.order d))
    (hα : α ≠ 0) (hh : h ≠ 0) (hw : w (α • biDecodablePrimePairing.G₁.generator d) ≠ 0) :
    let lim := (Turing.MultiTapeTM.encNat (biDecodablePrimePairing.G₀.order d)).length
    let pk := biDecodablePrimePairing.G₁.encode d (α • biDecodablePrimePairing.G₁.generator d)
    let hWord := List.take lim (biDecodablePrimePairing.G₀.encode d h)
    let wWord := List.take lim
      (Turing.MultiTapeTM.encNat (w (α • biDecodablePrimePairing.G₁.generator d)).val)
    let sig := biDecodablePrimePairing.G₀.smul (d, Turing.MultiTapeTM.ofBits wWord,
      biDecodablePrimePairing.G₀.smul (d, Turing.MultiTapeTM.ofBits pk, hWord))
    plainWordVerify biDecodablePrimePairing d w (biDecodablePrimePairing.G₀.encode d h)
      ⟨[pk], [], sig⟩ = true := by
  have htakeH : List.take (Encoding.encNat d.val).length h.val.bits = h.val.bits :=
    List.take_of_length_le (Turing.MultiTapeTM.length_encNat_mono (Nat.le_of_lt (ZMod.val_lt h)))
  have htakeW : List.take (Encoding.encNat d.val).length
      (Encoding.encNat (w (α • (1 : ZMod d.val))).val) =
      Encoding.encNat (w (α • (1 : ZMod d.val))).val :=
    List.take_of_length_le (Turing.MultiTapeTM.length_encNat_mono (Nat.le_of_lt (ZMod.val_lt _)))
  have hsig : primeSMul (d,
      Turing.MultiTapeTM.ofBits (Encoding.encNat (w (α • (1 : ZMod d.val))).val),
      primeSMul (d, Turing.MultiTapeTM.ofBits (α • (1 : ZMod d.val)).val.bits, h.val.bits)) =
      (sign (fun pk' _ => w pk') α (α • (1 : ZMod d.val)) [α • 1] h).val.bits := by
    have hsmul : ∀ (k : ℕ) (x : ZMod d.val),
        primeSMul (d, k, x.val.bits) = ((k : ZMod d.val) • x).val.bits :=
      fun k x => biDecodablePrimePairing.G₀.smul_encode d k x
    rw [show Turing.MultiTapeTM.ofBits (α • (1 : ZMod d.val)).val.bits = α.val by
        simp [Turing.MultiTapeTM.ofBits_bits],
      show Turing.MultiTapeTM.ofBits (Encoding.encNat (w (α • (1 : ZMod d.val))).val) =
        (w (α • (1 : ZMod d.val))).val from Turing.MultiTapeTM.ofBits_bits _,
      hsmul, hsmul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, smul_smul, sign]
  have hagg : keyAgg (fun pk' _ => w pk') ([α].map (· • (1 : ZMod d.val))) ≠ 0 := by
    simp only [keyAgg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      smul_eq_mul, mul_one]
    exact mul_ne_zero (by simpa using hw) hα
  have hver := plainWordVerify_honest biDecodablePrimePairing d w [α] [] h
    (List.cons_ne_nil _ _) (List.nodup_singleton _) (by simp [hα]) hh hagg
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hver
  simpa only [htakeH, htakeW, hsig] using hver

private theorem quarter_le_succProbability_plainWordEufCmaGame_break (n : ℕ) (d : PrimeDesc) :
    (1 / 4 : ℝ≥0) ≤ Game.succProbability
      (plainWordEufCmaGame biDecodablePrimePairing n d (breakPlainWordForger n)) := by
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  rw [show ((1 / 4 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ by
    rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat,
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_div]; norm_num]
  simp only [plainWordEufCmaGame, breakPlainWordForger, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine Probability.PMF.le_bind_apply_on_support _ fun keys hkeys => ?_
  obtain ⟨α, hα, hpk, _⟩ :=
    biDecodablePrimePairing.G₁.toFamily.mem_support_eval_nonzeroSigKeyGen n d hkeys
  rw [hpk]
  have hdecReq : ∀ p, (Turing.MultiTapeTM.Decoder.bits.pair
      Turing.MultiTapeTM.Decoder.bits.list).decode
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) p) = p :=
    (Turing.MultiTapeTM.Decoder.bits.pair Turing.MultiTapeTM.Decoder.bits.list).decode_enc
  have hO0 : (ROMSignature.oracle (biDecodablePrimePairing.G₀.Carrier d) []).run [] = _ :=
    run_oracle_of_lookup_eq_none (q := ([] : List Bool)) (cache := []) rfl
  have hdecPk : primeDecode d (α • (1 : ZMod d.val)).val.bits = some (α • 1) :=
    biDecodablePrimePairing.decode₁_encode d (α • 1)
  simp only [plainWordHandler, hO0, hdecReq, hdecPk, List.mapM_cons, List.mapM_nil,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def, Prod.map, id_eq, PMF.bind_bind,
    PMF.pure_bind]
  refine le_trans (mul_le_mul_of_nonneg_right (uniform_zmod_ne_zero_ge_half d) zero_le) ?_
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun h => ?_
  by_cases hh : h = 0
  · subst hh; simp
  · simp only [ne_eq, hh, not_false_eq_true, decide_true, PMF.pure_apply, ↓reduceIte, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    simp only [ROMSignature.oracle, memoize, StateT.run, List.lookup_nil, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    have hev := congrArg (fun μ => (μ.bind fun v : ZMod (biDecodablePrimePairing.G₀.order d) =>
        PMF.pure (decide (v ≠ 0))) true)
      (@PMF.uniformOfFintype_pi_map_eval (biDecodablePrimePairing.G₁.Carrier d)
        _ (PrimeOrderGroupFamily.instDecidableEqCarrier_1 biDecodablePrimePairing.G₁ d)
        (fun _ => ZMod (biDecodablePrimePairing.G₀.order d)) _ _
        (α • biDecodablePrimePairing.G₁.generator d))
    simp only [PMF.bind_map, Function.comp_def] at hev
    refine (uniform_zmod_ne_zero_ge_half d).trans
      ((le_of_eq hev.symm).trans (PMF.bind_apply_mono_on_support _ true fun w _ => ?_))
    by_cases hw : w (α • biDecodablePrimePairing.G₁.generator d) = 0
    · simp only [hw, ne_eq, not_true_eq_false, decide_false, PMF.pure_apply, Bool.true_eq_false,
        ↓reduceIte, zero_le]
    · simp only [List.map_cons, List.map_nil, hdecPk, Option.getD_some, List.lookup_cons,
        beq_self_eq_true, PMF.pure_bind, List.mem_singleton, decide_true, List.not_mem_nil,
        not_false_eq_true, Bool.and_true, Bool.true_and, hw, ne_eq]
      rw [breakPlainWordForger_verify_true d α h w hα hh hw]

/-- Explicit `0`-query duplicate-key plain-PK BDN word forger outputting `pks = [pk, pk]`,
`msg = []`, and `sig = encode d 0`. -/
private def dupKeyPlainWordForger (P : PairingGroupFamily) : PlainWordForger P :=
  fun _ d pk => pure ⟨[pk, pk], [], P.G₀.encode d 0⟩

/-- Negative security witnesses for `PlainWordEUFCMA` and rejecting forgery boundary witness for
`plainWordEufCmaGame`:
1. The `0`-query `d`-reading `IsOraclePPTOn` forger `plainGenSigWordForger` wins with probability
   at least `1 / 49` on `d7`, refuting `PlainWordEUFCMA` without `ComputableInPolyTime description`.
2. The `d`-reading `IsOraclePPTOn` forger `breakPlainWordForger` breaks `plainWordEufCmaGame` on
   `biDecodablePrimePairing` with probability at least `1 / 4` for every prime schedule
   `description`, refuting `PlainWordEUFCMA biDecodablePrimePairing description`.
3. At `q = 2` (`d2`), `[pk, pk]` satisfies `multiVerify` with `σ = 0` for every `pk, h, w`, yet
   `plainWordEufCmaGame` rejects `dupKeyPlainWordForger` (`succProbability = 0`) because
   `plainWordVerify` enforces `forged.pks.Nodup`. -/
example (description : ℕ → PrimeDesc) :
    (plainGenSigWordForger biDecodablePrimePairing.toPairingGroupFamily).IsOraclePPT ∧
      ¬ PlainWordEUFCMA biDecodablePrimePairing (fun _ => d7) ∧
      breakPlainWordForger.IsOraclePPT ∧
      (1 / 4 : ℝ≥0) ≤ Game.succProbability
        (plainWordEufCmaGame biDecodablePrimePairing 0 d7 (breakPlainWordForger 0)) ∧
      ¬ PlainWordEUFCMA biDecodablePrimePairing description ∧
      (let d2 : PrimeDesc := ⟨2, by decide⟩
       Game.succProbability
         (plainWordEufCmaGame biDecodablePrimePairing 0 d2
           (dupKeyPlainWordForger biDecodablePrimePairing.toPairingGroupFamily 0)) = 0) := by
  refine ⟨isOraclePPT_plainGenSigWordForger _, ?_, isOraclePPT_breakPlainWordForger,
    quarter_le_succProbability_plainWordEufCmaGame_break 0 d7, ?_, ?_⟩
  · intro hsec
    have hneg := hsec (plainGenSigWordForger _) (isOraclePPT_plainGenSigWordForger _)
    refine not_negligible_of_eventually_ge (by norm_num : ((7 : ℝ≥0)⁻¹ ^ 2) ≠ 0)
      (Filter.Eventually.of_forall fun n => ?_) hneg
    simpa [Game.advantage_pure_false, biDecodablePrimePairing, primeDecodablePairing,
      primeDecodableFields, primeFields, PrimeOrderGroupFamily.self, d7] using
      inv_order_sq_le_succProbability_plainWordEufCmaGame_genSig biDecodablePrimePairing n d7
  · intro hsec
    have hneg := hsec breakPlainWordForger isOraclePPT_breakPlainWordForger
    refine not_negligible_of_eventually_ge (by norm_num : (1 / 4 : ℝ≥0) ≠ 0)
      (Filter.Eventually.of_forall fun n => ?_) hneg
    simpa [Game.advantage_pure_false] using
      quarter_le_succProbability_plainWordEufCmaGame_break n (description n)
  · intro d2
    rw [Game.succProbability_eq_zero_iff]
    simp only [plainWordEufCmaGame, dupKeyPlainWordForger, ProbOracleComp.runWith_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    have hnd : ¬ ([keys.1, keys.1] : List (List Bool)).Nodup := by simp
    simp [plainWordVerify, hnd]

end CslibFrontierTests.Crypto.BDNMultiSig

end BDNMultiSigSection

/-! ## BGLSAggregate -/

section BGLSAggregateSection

namespace CslibFrontierTests.Crypto.BGLSAggregate

open Cslib Cslib.Crypto Cslib.Crypto.BGLS Cslib.Probability
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing

/-- Self-pairing `e(x, y) = x * y` on `ZMod 11`. -/
private abbrev e11 : ZMod 11 →ₗ[ZMod 11] ZMod 11 →ₗ[ZMod 11] ZMod 11 :=
  LinearMap.mul (ZMod 11) (ZMod 11)

local instance (d : PrimeDesc) : Fact d.val.Prime := ⟨d.property⟩

/-- Honest 3-signer aggregation, incremental append, permutation invariance, and tampered-signature
and unequal-length rejection over `ZMod 11`. -/
example :
    let sks : List (ZMod 11) := [2, 3, 7]
    let pks := sks.map (· • (1 : ZMod 11))
    let hs : List (ZMod 11) := [4, 5, 6]
    let σ := (List.zipWith (· • ·) sks hs).sum
    verify e11 1 pks hs σ ∧
      verify e11 1 (pks ++ [5]) (hs ++ [8]) (σ + (5 : ZMod 11) • 8) ∧
      verify e11 1 [7, 2, 3] [6, 4, 5] σ ∧
      ¬ verify e11 1 pks hs (σ + 1) ∧
      ¬ verify e11 1 pks [4, 5] σ := by
  intro sks pks hs σ
  have hhon : verify e11 1 pks hs σ := verify_sum_honest e11 1 rfl
  have hsingle : verify e11 1 [5] [8] ((5 : ZMod 11) • 8) := by decide
  have hperm : (pks.zip hs).Perm ([7, 2, 3].zip [6, 4, 5]) := by decide
  refine ⟨hhon, verify_append hhon hsingle,
    (verify_perm e11 1 (pks₁ := pks) (hs₁ := hs) (pks₂ := [7, 2, 3]) (hs₂ := [6, 4, 5]) σ
      rfl rfl hperm).mp hhon, by decide, by decide⟩

/-- Non-degenerate algebraic rogue-key forgery (`pk₁ = 3`, `β = 5`, `pk₂ = 2 ≠ 0`, `pk₂ ≠ 3`,
`h = 4`, `σ = 9 ≠ 0`) and `β = 0` cancellation (`pk₂ = -3`, `σ = 0`), plus the probability-one
zero-query typed-ROM rogue-key attack on `primePairing` at `d7`. -/
example :
    let pk₂ : ZMod 11 := (5 : ZMod 11) • 1 - 3
    pk₂ ≠ 0 ∧ pk₂ ≠ 3 ∧ verify e11 1 [3, pk₂] [4, 4] ((5 : ZMod 11) • 4) ∧
      verify e11 1 [3, -3] [4, 4] 0 ∧
      (rogueKeyForger primePairing d7).CallBounded 0 0 ∧
      Game.succProbability (unrestrictedGame primePairing d7 (rogueKeyForger primePairing d7)) =
        1 := by
  exact ⟨by decide, by decide, rogueKey_attack e11 1 3 4 5,
    by simpa using rogueKey_attack e11 1 3 4 0,
    callBounded_rogueKeyForger primePairing d7,
    succProbability_unrestrictedGame_rogueKeyForger_eq_one primePairing d7⟩

/-- Boundary witnesses for `koskAdmissible` on `primePairing` at `d7`:
1. Strictness over single-occurrence KOSK: `pk = 3` repeats on signed `[false]` and fresh `[true]`,
   so `pks.count pk = 2 ≠ 1` yet `koskAdmissible = true` (and `asigFresh = true`).
2. Rejects an uncertified non-challenge key (`sk = none` for `pk' = 4 ≠ 3`).
3. Rejects two fresh occurrences of `pk = 3` (`countP = 2 ≠ 1`).
4. Accepts a single-occurrence certified fresh forgery via `koskAdmissible_of_count_one`. -/
example :
    let pk : primePairing.G₁.Carrier d7 := (3 : ZMod 7)
    let pks : List (primePairing.G₁.Carrier d7) := [(3 : ZMod 7), 3, 4]
    let ms : List (List Bool) := [[false], [true], [false, true]]
    let sks : List (Option (ZMod (primePairing.G₀.order d7))) := [none, none, some 4]
    let signed : List (List Bool) := [[false]]
    koskAdmissible primePairing d7 pk pks ms sks signed = true ∧
      pks.count pk = 2 ∧
      AggregateSignature.asigFresh pk pks ms signed = true ∧
      koskAdmissible primePairing d7 pk pks ms [none, none, none] signed = false ∧
      koskAdmissible primePairing d7 pk pks ms sks [] = false ∧
      koskAdmissible primePairing d7 pk [(3 : ZMod 7), 4] [[true], [false]] [none, some 4]
        signed = true := by
  intro pk pks ms sks signed
  have hadm : koskAdmissible primePairing d7 pk pks ms sks signed = true := by
    simp only [koskAdmissible, pk, pks, ms, sks, signed]
    decide
  have hfr : AggregateSignature.asigFresh pk pks ms signed = true := by
    convert asigFresh_of_koskAdmissible primePairing d7 hadm
  refine ⟨hadm, by decide, hfr, ?_, ?_, ?_⟩
  · simp only [koskAdmissible, pk, pks, ms, signed]
    decide
  · simp only [koskAdmissible, pk, pks, ms, sks]
    decide
  · exact koskAdmissible_of_count_one primePairing d7 rfl (by decide)
      (by simp only [pk]; decide) (by decide)

/-- Concrete `(1, 1)`-query `KoskForger` that signs `[false]`, hashes `[true]`, and replays the
already-signed message `[false]` on both entries alongside a certified co-signer `sk = 2` (so
`countP = 0` for every challenge key `pk`). -/
private noncomputable def replayKoskForger (P : PairingGroupFamily) (d : P.G₀.Desc) :
    KoskForger P d where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let s ← OracleComp.query (.inl [false])
    let _ ← OracleComp.query (.inr [true])
    return ⟨[pk, (2 : ZMod (P.G₀.order d)) • P.G₁.generator d], [[false], [false]],
      [none, some 2], s + (2 : ZMod (P.G₀.order d)) • s⟩

private theorem replayKoskForger_spec (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] :
    let A := replayKoskForger P d
    A.CallBounded 1 1 ∧
      (koskToSingleForger P d 3 A).CallBounded 1 (1 + 3) ∧
      koskGame P d 3 A true = 0 := by
  intro A
  have hcb : A.CallBounded 1 1 := fun _ _ =>
    ⟨((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind
      fun _ => (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide),
     ((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind
      fun _ => (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)⟩
  have hzero : koskGame P d 3 A true = 0 := by
    by_contra hne
    have hmem : true ∈ (koskGame P d 3 A).support := (PMF.mem_support_iff _ _).mpr hne
    rw [koskGame_eq] at hmem
    simp only [A, replayKoskForger, interp_norm, handler, StateT.run] at hmem
    simp [Bind.bind, Pure.pure, StateT.bind, StateT.pure, koskAdmissible] at hmem
  exact ⟨hcb, callBounded_koskToSingleForger P d 3 hcb, hzero⟩

/-- Exercising signing-query logging (`koskGame = 0` on a replayed message) and `koskToSingleForger`
query overhead `(1, 1) → (1, 1 + 3)` on `primePairing` at `d7` with `N = 3`. -/
example :
    let A := replayKoskForger primePairing d7
    A.CallBounded 1 1 ∧
      (koskToSingleForger primePairing d7 3 A).CallBounded 1 (1 + 3) ∧
      koskGame primePairing d7 3 A true = 0 := by
  have ⟨hcb, hto, hzero⟩ := replayKoskForger_spec primePairing d7
  have hdec : ∀ (a b : ZMod d7.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d7 a b) =
        @decide (a = b) (ZMod.decidableEq d7.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  exact ⟨hcb, hto, by simpa only [hdec] using hzero⟩

/-- Concrete `(1, 2)`-query winning `KoskForger` on `primePairing` at `d7`: since `pk = α • 1 = α`
in `ZMod 7`, it signs `[false]`, hashes `[true]` and `[false, true]`, and outputs a 3-signer
aggregate repeating `pk` on the already-signed `[false]`, adding a fresh `(pk, [true])`, and
certifying co-signer `pk + 1`. -/
private noncomputable def winKoskForger : KoskForger primePairing d7 where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let s ← OracleComp.query (.inl [false])
    let h₁ ← OracleComp.query (.inr [true])
    let h₂ ← OracleComp.query (.inr [false, true])
    let pk' : primePairing.G₁.Carrier d7 := (pk : ZMod 7) + 1
    let sk' : ZMod (primePairing.G₀.order d7) := pk'
    return ⟨[pk, pk, pk'], [[false], [true], [false, true]], [none, none, some sk'],
      s + (pk : ZMod 7) • h₁ + sk' • h₂⟩

private theorem winKoskForger_callBounded : winKoskForger.CallBounded 1 2 := fun _ _ =>
  ⟨((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [false, true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide),
   ((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [false, true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)⟩

private theorem koskGame_winKoskForger_true :
    koskGame primePairing d7 3 winKoskForger true = 1 := by
  have hfalse : koskGame primePairing d7 3 winKoskForger false = 0 := by
    by_contra hne
    have hmem : false ∈ (koskGame primePairing d7 3 winKoskForger).support :=
      (PMF.mem_support_iff _ _).mpr hne
    have hpair : ∀ (x y : ZMod 7), primePairing.pair d7 x y = x * y := fun x y => by
      simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
    have hne01 : ([true] : List Bool) ≠ [false] := by decide
    have hne02 : ([false, true] : List Bool) ≠ [false] := by decide
    have hne12 : ([false, true] : List Bool) ≠ [true] := by decide
    have ho₀ : oracle (ZMod 7) [false] [] =
        (PMF.uniformOfFintype (ZMod 7)).map fun h₀ => (h₀, [([false], h₀)]) := by
      change (oracle (ZMod 7) [false]).run [] = _
      rw [run_oracle_of_lookup_eq_none rfl]
      rfl
    have ho₁ : ∀ h₀ : ZMod 7,
        oracle (ZMod 7) [true] [([false], h₀)] =
          (PMF.uniformOfFintype (ZMod 7)).map fun h₁ =>
            (h₁, [([true], h₁), ([false], h₀)]) := fun h₀ => by
      change (oracle (ZMod 7) [true]).run [([false], h₀)] = _
      rw [run_oracle_of_lookup_eq_none (by simp [hne01])]
      rfl
    have ho₂ : ∀ h₀ h₁ : ZMod 7,
        oracle (ZMod 7) [false, true] [([true], h₁), ([false], h₀)] =
          (PMF.uniformOfFintype (ZMod 7)).map fun h₂ =>
            (h₂, [([false, true], h₂), ([true], h₁), ([false], h₀)]) := fun h₀ h₁ => by
      change (oracle (ZMod 7) [false, true]).run [([true], h₁), ([false], h₀)] = _
      rw [run_oracle_of_lookup_eq_none (by simp [hne02, hne12])]
      rfl
    rw [koskGame_eq] at hmem
    simp only [winKoskForger, hashAll, interp_norm, handler,
      PairingGroupFamily.blsTypedROMScheme] at hmem
    simp only [StateT.run, Functor.map, Bind.bind, Pure.pure, pmf_norm, ho₀, ho₁, ho₂] at hmem
    supp_cases hmem with ⟨α, h₀, h₁, h₂, hfin⟩
    have hr₀ : oracle (ZMod 7) [false]
        [([false, true], h₂), ([true], h₁), ([false], h₀)] =
        PMF.pure (h₀, [([false, true], h₂), ([true], h₁), ([false], h₀)]) :=
      run_oracle_of_lookup_eq_some (by simp [List.lookup, BEq.beq, hne02.symm, hne01.symm])
    have hr₁ : oracle (ZMod 7) [true]
        [([false, true], h₂), ([true], h₁), ([false], h₀)] =
        PMF.pure (h₁, [([false, true], h₂), ([true], h₁), ([false], h₀)]) :=
      run_oracle_of_lookup_eq_some (by simp [List.lookup, BEq.beq, hne12.symm])
    have hr₂ : oracle (ZMod 7) [false, true]
        [([false, true], h₂), ([true], h₁), ([false], h₀)] =
        PMF.pure (h₂, [([false, true], h₂), ([true], h₁), ([false], h₀)]) :=
      run_oracle_of_lookup_eq_some (by simp [List.lookup, BEq.beq])
    have hα : (α : ZMod 7) + 1 ≠ α := fun h => by
      have : (1 : ZMod 7) = 0 := by linear_combination h
      exact absurd this (by decide)
    have hver : verify (primePairing.pair d7) (1 : ZMod 7) [α, α, α + 1] [h₀, h₁, h₂]
        (α * h₀ + α * h₁ + (α + 1) * h₂) := by
      refine ⟨rfl, ?_⟩
      change primePairing.pair d7 _ (1 : ZMod 7) =
        primePairing.pair d7 h₀ α +
          (primePairing.pair d7 h₁ α + (primePairing.pair d7 h₂ (α + 1) + 0))
      simp only [hpair]
      ring
    simp only [List.mapM_cons, List.mapM_nil, interp_norm] at hfin
    simp only [Bind.bind, Pure.pure, StateT.bind, StateT.pure, hr₀, hr₁, hr₂, pmf_norm,
      PMF.support_pure, Set.mem_singleton_iff] at hfin
    obtain ⟨_, rfl, hfin⟩ := hfin
    simp only [smul_eq_mul, mul_one, koskAdmissible, koskCertified, hα, hne01, hver,
      decide_true, decide_false, Bool.and_true, Bool.true_or, Bool.false_or, Option.any_some,
      List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right, List.countP_cons,
      List.countP_nil, List.all_cons, List.all_nil, List.mem_singleton, not_true_eq_false,
      not_false_eq_true, false_and, and_false, and_true, Nat.le_refl, ↓reduceIte,
      Bool.false_eq_true, zero_add, add_zero] at hfin
  have hsum := (koskGame primePairing d7 3 winKoskForger).tsum_coe
  rw [tsum_bool] at hsum
  simpa [hfalse] using hsum

/-- Concrete winning witness on `primePairing` at `d7`: `winKoskForger` wins `koskGame` with
probability `1` (exercising repeated-`pk` signed entries, certified co-signers, and a fresh
`(pk, [true])`), giving positive LHS `1` in both `succProbability_koskGame_le_single` and
`succProbability_koskGame_le_coCdh`. -/
example :
    winKoskForger.CallBounded 1 2 ∧
      koskGame primePairing d7 3 winKoskForger true = 1 ∧
      (1 : NNReal) ≤ Game.succProbability
        (eufCmaGame (primePairing.blsTypedROMScheme d7)
          (koskToSingleForger primePairing d7 3 winKoskForger)) ∧
      (1 : ℝ) ≤ 2.72 * ((1 : ℕ) + 1 : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d7))
        let β ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d7))
        let z ← primePairing.blsBankedReduction d7
          (koskToSingleForger primePairing d7 3 winKoskForger) (1 + (2 + 3) + 1)
          ((PMF.uniformOfFintype (Fin (1 + 1))).map fun i => decide (i.val = 0))
          (α • primePairing.G₀.generator d7) (α • primePairing.G₁.generator d7)
          (β • primePairing.G₀.generator d7)
        return decide (z = (α * β) • primePairing.G₀.generator d7)) : ℝ) := by
  have h1 := koskGame_winKoskForger_true
  have hsucc : Game.succProbability (koskGame primePairing d7 3 winKoskForger) = 1 := by
    simp [Game.succProbability, h1]
  have hsingle := succProbability_koskGame_le_single primePairing d7 3 winKoskForger
  have hcdh := succProbability_koskGame_le_coCdh primePairing d7 3 winKoskForger
    winKoskForger_callBounded
  rw [hsucc] at hsingle hcdh
  have hdec : ∀ (a b : ZMod d7.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d7 a b) =
        @decide (a = b) (ZMod.decidableEq d7.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  exact ⟨winKoskForger_callBounded, h1, hsingle, by simpa only [hdec, NNReal.coe_one] using hcdh⟩

end CslibFrontierTests.Crypto.BGLSAggregate

end BGLSAggregateSection

/-! ## BGLSDistinct -/

section BGLSDistinctSection

namespace CslibFrontierTests.Crypto.BGLSDistinct

open Cslib Cslib.Crypto Cslib.Crypto.BGLS Cslib.Probability
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing

local instance (d : PrimeDesc) : Fact d.val.Prime := ⟨d.property⟩

/-- Distinct-message `distinctGame` rejects the zero-query `rogueKeyForger` (which wins
`unrestrictedGame` with probability `1`) because `ms = [[], []]` is not `Nodup`. -/
example :
    Game.succProbability (unrestrictedGame primePairing d7 (rogueKeyForger primePairing d7)) = 1 ∧
      distinctGame primePairing d7 3 (rogueKeyForger primePairing d7) true = 0 := by
  refine ⟨succProbability_unrestrictedGame_rogueKeyForger_eq_one primePairing d7, ?_⟩
  by_contra hne
  have hmem : true ∈ (distinctGame primePairing d7 3 (rogueKeyForger primePairing d7)).support :=
    (PMF.mem_support_iff _ _).mpr hne
  rw [distinctGame_eq] at hmem
  simp only [rogueKeyForger, interp_norm] at hmem
  simp [StateT.run, Bind.bind, Pure.pure, pmf_norm] at hmem

/-- Concrete `(1, 1)`-query `Forger` with distinct messages `[[false], [true]]` that replays the
already-signed message `[false]` under `pk` alongside uncertified co-signer `pk + 1 ≠ pk` on
`[true]`. -/
private noncomputable def replayDistinctForger : Forger primePairing d7 where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let s ← OracleComp.query (.inl [false])
    let h₁ ← OracleComp.query (.inr [true])
    let pk' : primePairing.G₁.Carrier d7 := (pk : ZMod 7) + 1
    return ⟨[pk, pk'], [[false], [true]], s + (pk' : ZMod 7) • h₁⟩

/-- Concrete `(1, 2)`-query `pk`-reading winning `Forger` on `primePairing` at `d7`: signs
`[false]`, hashes `[true]` and `[false, true]`, and outputs a 2-signer distinct-message aggregate
`([pk, 4], [[true], [false, true]], pk • h₁ + 4 • h₂)` with no KOSK certificate. -/
private noncomputable def winDistinctForger : Forger primePairing d7 where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let _ ← OracleComp.query (.inl [false])
    let h₁ ← OracleComp.query (.inr [true])
    let h₂ ← OracleComp.query (.inr [false, true])
    return ⟨[pk, (4 : ZMod 7)], [[true], [false, true]],
      (pk : ZMod 7) • h₁ + (4 : ZMod 7) • h₂⟩

private theorem winDistinctForger_callBounded : winDistinctForger.CallBounded 1 2 := fun _ _ =>
  ⟨((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [false, true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide),
   ((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [false, true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)⟩

/-- Boundary rejections: `replayDistinctForger` loses `distinctGame` (replayed `[false]` fails
`asigFresh`), and `winDistinctForger` loses when `N = 1 < 2 = pks.length`. -/
example :
    distinctGame primePairing d7 3 replayDistinctForger true = 0 ∧
      distinctGame primePairing d7 1 winDistinctForger true = 0 := by
  constructor
  · by_contra hne
    have hmem : true ∈ (distinctGame primePairing d7 3 replayDistinctForger).support :=
      (PMF.mem_support_iff _ _).mpr hne
    rw [distinctGame_eq] at hmem
    simp only [replayDistinctForger, interp_norm, handler,
      PairingGroupFamily.blsTypedROMScheme] at hmem
    simp only [StateT.run, Functor.map, Bind.bind, Pure.pure, pmf_norm] at hmem
    supp_cases hmem with ⟨α, _, _, _, hfin⟩
    have hα : (α : ZMod 7) + 1 ≠ α := fun h => by
      have : (1 : ZMod 7) = 0 := by linear_combination h
      exact absurd this (by decide)
    simp [AggregateSignature.asigFresh, hα] at hfin
  · by_contra hne
    have hmem : true ∈ (distinctGame primePairing d7 1 winDistinctForger).support :=
      (PMF.mem_support_iff _ _).mpr hne
    rw [distinctGame_eq] at hmem
    simp only [winDistinctForger, interp_norm, handler,
      PairingGroupFamily.blsTypedROMScheme] at hmem
    simp [StateT.run, Functor.map, Bind.bind, Pure.pure, pmf_norm] at hmem

private theorem distinctGame_winDistinctForger_true :
    distinctGame primePairing d7 3 winDistinctForger true = 1 := by
  have hfalse : distinctGame primePairing d7 3 winDistinctForger false = 0 := by
    by_contra hne
    have hmem : false ∈ (distinctGame primePairing d7 3 winDistinctForger).support :=
      (PMF.mem_support_iff _ _).mpr hne
    have hpair : ∀ (x y : ZMod 7), primePairing.pair d7 x y = x * y := fun x y => by
      simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
    have hne01 : ([true] : List Bool) ≠ [false] := by decide
    have hne02 : ([false, true] : List Bool) ≠ [false] := by decide
    have hne12 : ([false, true] : List Bool) ≠ [true] := by decide
    have ho₀ : oracle (ZMod 7) [false] [] =
        (PMF.uniformOfFintype (ZMod 7)).map fun h₀ => (h₀, [([false], h₀)]) := by
      change (oracle (ZMod 7) [false]).run [] = _
      rw [run_oracle_of_lookup_eq_none rfl]
      rfl
    have ho₁ : ∀ h₀ : ZMod 7,
        oracle (ZMod 7) [true] [([false], h₀)] =
          (PMF.uniformOfFintype (ZMod 7)).map fun h₁ =>
            (h₁, [([true], h₁), ([false], h₀)]) := fun h₀ => by
      change (oracle (ZMod 7) [true]).run [([false], h₀)] = _
      rw [run_oracle_of_lookup_eq_none (by simp [hne01])]
      rfl
    have ho₂ : ∀ h₀ h₁ : ZMod 7,
        oracle (ZMod 7) [false, true] [([true], h₁), ([false], h₀)] =
          (PMF.uniformOfFintype (ZMod 7)).map fun h₂ =>
            (h₂, [([false, true], h₂), ([true], h₁), ([false], h₀)]) := fun h₀ h₁ => by
      change (oracle (ZMod 7) [false, true]).run [([true], h₁), ([false], h₀)] = _
      rw [run_oracle_of_lookup_eq_none (by simp [hne02, hne12])]
      rfl
    rw [distinctGame_eq] at hmem
    simp only [winDistinctForger, hashAll, interp_norm, handler,
      PairingGroupFamily.blsTypedROMScheme] at hmem
    simp only [StateT.run, Functor.map, Bind.bind, Pure.pure, pmf_norm, ho₀, ho₁, ho₂] at hmem
    supp_cases hmem with ⟨α, h₀, h₁, h₂, hfin⟩
    have hr₁ : oracle (ZMod 7) [true]
        [([false, true], h₂), ([true], h₁), ([false], h₀)] =
        PMF.pure (h₁, [([false, true], h₂), ([true], h₁), ([false], h₀)]) :=
      run_oracle_of_lookup_eq_some (by simp [List.lookup, BEq.beq, hne12.symm])
    have hr₂ : oracle (ZMod 7) [false, true]
        [([false, true], h₂), ([true], h₁), ([false], h₀)] =
        PMF.pure (h₂, [([false, true], h₂), ([true], h₁), ([false], h₀)]) :=
      run_oracle_of_lookup_eq_some (by simp [List.lookup, BEq.beq])
    have hver : verify (primePairing.pair d7) (1 : ZMod 7) [α, 4] [h₁, h₂]
        (α * h₁ + 4 * h₂) := by
      refine ⟨rfl, ?_⟩
      change primePairing.pair d7 _ (1 : ZMod 7) =
        primePairing.pair d7 h₁ α + (primePairing.pair d7 h₂ 4 + 0)
      simp only [hpair]
      ring
    simp only [List.mapM_cons, List.mapM_nil, interp_norm] at hfin
    simp only [Bind.bind, Pure.pure, StateT.bind, StateT.pure, hr₁, hr₂, pmf_norm,
      PMF.support_pure, Set.mem_singleton_iff] at hfin
    obtain ⟨_, rfl, hfin⟩ := hfin
    simp only [smul_eq_mul, mul_one, AggregateSignature.asigFresh, hne01, hne12.symm, hver,
      List.nodup_cons, List.nodup_nil, List.mem_singleton, List.not_mem_nil,
      List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right,
      List.any_cons, List.any_nil, not_false_eq_true, and_true, decide_true,
      Bool.and_true, Bool.true_or] at hfin
    exact absurd hfin (by decide)
  have hsum := (distinctGame primePairing d7 3 winDistinctForger).tsum_coe
  rw [tsum_bool] at hsum
  simpa [hfalse] using hsum

/-- Concrete winning witness on `primePairing` at `d7` with `ψ = LinearMap.id`: `winDistinctForger`
wins `distinctGame` with probability `1` (using distinct messages and an uncertified co-signer, no
KOSK), giving positive LHS `1` in `succProbability_distinctGame_le_coCdh`. -/
example :
    let ψ : primePairing.G₁.Carrier d7 →ₗ[ZMod (primePairing.G₀.order d7)]
      primePairing.G₀.Carrier d7 := LinearMap.id
    winDistinctForger.CallBounded 1 2 ∧
      distinctGame primePairing d7 3 winDistinctForger true = 1 ∧
      (1 : ℝ) ≤ 2.72 * ((1 : ℕ) + (3 : ℕ) : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d7))
        let β ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d7))
        let z ← bankedReduction primePairing d7 ψ 3 winDistinctForger (1 + 2 + 3)
          ((PMF.uniformOfFintype (Fin (1 + 3))).map fun i => decide (i.val = 0))
          (α • primePairing.G₀.generator d7) (α • primePairing.G₁.generator d7)
          (β • primePairing.G₀.generator d7)
        return decide (z = (α * β) • primePairing.G₀.generator d7)) : ℝ) := by
  intro ψ
  have h1 := distinctGame_winDistinctForger_true
  have hsucc : Game.succProbability (distinctGame primePairing d7 3 winDistinctForger) = 1 := by
    simp [Game.succProbability, h1]
  have hcdh := succProbability_distinctGame_le_coCdh primePairing d7 ψ rfl (N := 3)
    winDistinctForger winDistinctForger_callBounded
  rw [hsucc] at hcdh
  have hdec : ∀ (a b : ZMod d7.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d7 a b) =
        @decide (a = b) (ZMod.decidableEq d7.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  exact ⟨winDistinctForger_callBounded, h1, by simpa only [hdec, NNReal.coe_one] using hcdh⟩

end CslibFrontierTests.Crypto.BGLSDistinct

end BGLSDistinctSection

/-! ## BGLSWordSecurity -/

section BGLSWordSecuritySection

namespace CslibFrontierTests.Crypto.BGLSWordSecurity

open Cslib Cslib.Crypto Cslib.Crypto.BGLS Cslib.Crypto.Protocols Cslib.OracleComp Cslib.Probability
open _root_.Turing.MultiTapeTM
open CslibFrontierTests.Crypto.Pairing CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal

/-- Concrete adaptive `d`-reading word-level KOSK adversary querying the signing oracle and
returning a candidate `WordKoskForgery` across the `module` boundary. -/
private def sampleKoskWordForger (P : PairingGroupFamily) : WordKoskForger P :=
  fun _ d pk => do
    let sig ← List.take 1 <$> ProbOracleComp.query (false, [true])
    return ⟨[pk], [[false]], [none], P.G₀.add (d, sig, P.G₀.encode d 0)⟩

/-- Concrete adaptive `d`-reading word-level distinct-message adversary querying the signing oracle
and returning a candidate `WordForgery` across the `module` boundary. -/
private def sampleDistinctWordForger (P : PairingGroupFamily) : WordAggForger P :=
  fun _ d pk => do
    let sig ← List.take 1 <$> ProbOracleComp.query (false, [true])
    return ⟨[pk], [[false]], P.G₀.add (d, sig, P.G₀.encode d 0)⟩

private theorem isOraclePPT_sampleKoskWordForger (P : PairingGroupFamily) :
    (sampleKoskWordForger P).IsOraclePPT := by
  unfold WordKoskForger.IsOraclePPT sampleKoskWordForger
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  · have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero (F := P.G₀)
      (by realize_ppt : ComputableInPolyTime (fun p : WordInput P × List Bool =>
        p.1.groupParameters) (encProd (encWordInput P) encBits) P.G₀.encDesc)
    realize_ppt

private theorem isOraclePPT_sampleDistinctWordForger (P : PairingGroupFamily) :
    (sampleDistinctWordForger P).IsOraclePPT := by
  unfold WordAggForger.IsOraclePPT sampleDistinctWordForger
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  · have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero (F := P.G₀)
      (by realize_ppt : ComputableInPolyTime (fun p : WordInput P × List Bool =>
        p.1.groupParameters) (encProd (encWordInput P) encBits) P.G₀.encDesc)
    realize_ppt

/-- Both concrete adaptive `d`-reading word adversaries satisfy `IsOraclePPT` across the `module`
boundary, and `wordKoskToSingleForger` preserves `IsOraclePPTOn` without requiring
`ComputableInPolyTime description`. -/
example :
    (sampleKoskWordForger primeDecodablePairing.toPairingGroupFamily).IsOraclePPT ∧
      (sampleDistinctWordForger biDecodablePrimePairing.toPairingGroupFamily).IsOraclePPT ∧
      IsOraclePPTOn primeDecodablePairing.G₀.encDiscreteLogInput (encProd encBits encBits)
        (fun inp => wordKoskToSingleForger primeDecodablePairing
          (sampleKoskWordForger primeDecodablePairing.toPairingGroupFamily) inp.1 inp.2) :=
  ⟨isOraclePPT_sampleKoskWordForger _, isOraclePPT_sampleDistinctWordForger _,
    isOraclePPT_wordKoskToSingleForger primeDecodablePairing (isOraclePPT_sampleKoskWordForger _)⟩

/-- External `module`-boundary instantiation of both asymptotic BGLS steps
`CoCDH.wordKoskEufCma_bgls` and `CoCDH.wordDistinctEufCma_bgls` over an arbitrary
`BiDecodablePairingGroupFamily`, computable homomorphism `ψ : G₁ →ₗ[ZMod q] G₀`, and arbitrary
polynomially bounded schedule `description` (no `ComputableInPolyTime description` required),
applied to the `d`-reading adaptive `IsOraclePPT` forgers. -/
example (P : BiDecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (ψ : (d : P.G₀.Desc) → P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ∀ d, ψ d (P.G₁.generator d) = P.G₀.generator d)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (hψEncoded : ∀ d (u : P.G₁.Carrier d),
      ψEncoded (d, P.G₁.encode d u) = P.G₀.encode d (ψ d u))
    (hψPoly : ComputableInPolyTime ψEncoded (encProd P.G₀.encDesc encBits) encBits)
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length) :
    Negligible (fun n => Game.succProbability (wordKoskGame
        P.toDecodablePairingGroupFamily n (description n)
        (sampleKoskWordForger P.toPairingGroupFamily n))) ∧
      Negligible (fun n => Game.succProbability (wordDistinctGame
        P n (description n) (sampleDistinctWordForger P.toPairingGroupFamily n))) := by
  have hKosk := CoCDH.wordKoskEufCma_bgls P.toDecodablePairingGroupFamily hCoCDH hdescription
  have hDist := CoCDH.wordDistinctEufCma_bgls P ψ hψ ψEncoded hψEncoded hψPoly hCoCDH hdescription
  exact ⟨Game.Indistinguishable.negligible_succProbability hKosk
      (sampleKoskWordForger P.toPairingGroupFamily) (isOraclePPT_sampleKoskWordForger _),
    Game.Indistinguishable.negligible_succProbability hDist
      (sampleDistinctWordForger P.toPairingGroupFamily) (isOraclePPT_sampleDistinctWordForger _)⟩

/-- External `module`-boundary check for `decWordKoskForgery` and `decWordForgery`: round-trip on
valid forgeries and total fallback on the malformed empty word `[]`. -/
example :
    let fK : WordKoskForgery :=
      ⟨[[true], [false]], [[true], [false, true]], [none, some 3], [true]⟩
    let fD : WordForgery := ⟨[[true], [false]], [[true], [false, true]], [true]⟩
    decWordKoskForgery.decode (encWordKoskForgery fK) = fK ∧
      decWordKoskForgery.decode [] = ⟨[], [], [], []⟩ ∧
      decWordForgery.decode (encWordForgery fD) = fD ∧
      decWordForgery.decode [] = ⟨[], [], []⟩ := by
  refine ⟨decWordKoskForgery.decode_enc _, ?_, decWordForgery.decode_enc _, ?_⟩
  · simp [decWordKoskForgery, Decoder.map, Decoder.pair, Decoder.list, Decoder.bits]
  · simp [decWordForgery, Decoder.map, Decoder.pair, Decoder.list, Decoder.bits]

/-- `wordAggregateVerify` accepts an honest encoded 2-signer aggregate signature (for nonzero
secret scalars and pairwise distinct nonzero digests) and rejects mismatched key/hash lengths,
empty key lists, zero digests, duplicate-digest rogue-key cancellation `[pk, (q-1) • pk]`,
identity keys, non-subgroup keys, and non-canonical signatures across the `module` boundary. -/
example (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (α β : ZMod (P.G₀.order d)) (hα : α ≠ 0) (hβ : β ≠ 0) (h₁ h₂ : P.G₀.Carrier d)
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hnd : h₁ ≠ h₂) :
    let pk₁ := P.G₁.encode d (α • P.G₁.generator d)
    let pk₂ := P.G₁.encode d (β • P.G₁.generator d)
    let pkNeg := P.G₁.smul (d, P.G₀.order d - 1, pk₁)
    wordAggregateVerify P d [pk₁, pk₂] [h₁, h₂] (P.G₀.encode d (α • h₁ + β • h₂)) = true ∧
      wordAggregateVerify P d [pk₁] [h₁, h₂] (P.G₀.encode d (α • h₁)) = false ∧
      wordAggregateVerify P d [pk₁] [0] (P.G₀.encode d 0) = false ∧
      wordAggregateVerify P d [pk₁, pkNeg] [h₁, h₁] (P.G₀.encode d 0) = false ∧
      wordAggregateVerify P d [] [] (P.G₀.encode d 0) = false := by
  have hhon := wordAggregateVerify_honest P d [α, β] [h₁, h₂] (by simp) rfl
    (by simp [hnd])
    (fun s hs => by
      rcases List.mem_cons.mp hs with rfl | h2
      · exact hα
      · exact (List.mem_singleton.mp h2) ▸ hβ)
    (fun h hh => by
      rcases List.mem_cons.mp hh with rfl | h2
      · exact hh₁
      · exact (List.mem_singleton.mp h2) ▸ hh₂)
  refine ⟨by simpa only [List.map_cons, List.map_nil, List.zipWith_cons_cons,
      List.zipWith_nil_left, List.sum_cons, List.sum_nil, add_zero] using hhon,
    by simp [wordAggregateVerify],
    wordAggregateVerify_eq_false_of_mem_zero_digest P d _ List.mem_cons_self _,
    wordAggregateVerify_eq_false_of_not_nodup P d _ (by simp) _,
    wordAggregateVerify_nil P d [] _⟩

/-- Universal rejection of identity-key injection and universal zero-key forgery on any
`BiDecodablePairingGroupFamily`: appending `P.G₁.encode d 0` onto any honest signature fails,
replicating `P.G₁.encode d 0` fails on every digest list `hs` (including `[]`), any non-canonical
`G₁` key fails, and any non-canonical `G₀` signature fails. -/
example (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pk₀ badPk sig₀ badSig : List Bool) (h₀ : P.G₀.Carrier d)
    (hs hsExtra : List (P.G₀.Carrier d)) (hne : hsExtra ≠ [])
    (hbadPk : P.isElem₁ (d, badPk) = false) (hbadSig : P.isElem₀ (d, badSig) = false) :
    wordAggregateVerify P d
        (pk₀ :: List.replicate hsExtra.length (P.G₁.encode d 0)) (h₀ :: hsExtra) sig₀ = false ∧
      wordAggregateVerify P d (List.replicate hs.length (P.G₁.encode d 0)) hs
        (P.G₀.encode d 0) = false ∧
      wordAggregateVerify P d (pk₀ :: List.replicate hsExtra.length badPk) (h₀ :: hsExtra) sig₀ =
        false ∧
      wordAggregateVerify P d [pk₀] [h₀] badSig = false := by
  have hpos : 0 < hsExtra.length := List.length_pos_iff.mpr hne
  have hmem0 : P.G₁.encode d 0 ∈ pk₀ :: List.replicate hsExtra.length (P.G₁.encode d 0) :=
    List.mem_cons_of_mem pk₀ (List.mem_replicate.mpr ⟨Nat.ne_of_gt hpos, rfl⟩)
  have hmemBad : badPk ∈ pk₀ :: List.replicate hsExtra.length badPk :=
    List.mem_cons_of_mem pk₀ (List.mem_replicate.mpr ⟨Nat.ne_of_gt hpos, rfl⟩)
  refine ⟨wordAggregateVerify_eq_false_of_mem_zero P d hmem0 _ _, ?_,
    wordAggregateVerify_eq_false_of_not_isElem₁ P d hmemBad hbadPk _ _,
    wordAggregateVerify_eq_false_of_not_isElem₀ P d [pk₀] [h₀] hbadSig⟩
  cases hs with
  | nil => exact wordAggregateVerify_nil P d [] _
  | cons h rest =>
    exact wordAggregateVerify_eq_false_of_mem_zero P d
      (List.mem_replicate.mpr ⟨Nat.succ_ne_zero _, rfl⟩) _ _

/-- Concrete `biDecodablePrimePairing` (`d7`) positive and negative regression checks for
`wordAggregateVerify`: accepts an honest 2-signer aggregate, and rejects a tampered canonical
signature, unreduced zero-pairing key injection (`Nat.bits 7`), universal zero-key forgery,
shifted non-subgroup key substitution (`Nat.bits 9` for `2 : ZMod 7`), identity key injection
(`encode d7 0`), non-canonical signature (`Nat.bits 8`), and empty key/hash lists. -/
example :
    let P := biDecodablePrimePairing
    let pk2 := P.G₁.encode d7 (2 : ZMod 7)
    let pk3 := P.G₁.encode d7 (3 : ZMod 7)
    let pk0 := P.G₁.encode d7 (0 : ZMod 7)
    let h1 : P.G₀.Carrier d7 := (4 : ZMod 7)
    let h2 : P.G₀.Carrier d7 := (5 : ZMod 7)
    let sig1 := P.G₀.encode d7 ((2 : ZMod 7) • h1)
    let sig12 := P.G₀.encode d7 ((2 : ZMod 7) • h1 + (3 : ZMod 7) • h2)
    let sigBad := P.G₀.encode d7 ((2 : ZMod 7) • h1 + 1)
    wordAggregateVerify P d7 [pk2, pk3] [h1, h2] sig12 = true ∧
      wordAggregateVerify P d7 [pk2] [h1] sig1 = true ∧
      wordAggregateVerify P d7 [pk2] [h1] sigBad = false ∧
      wordAggregateVerify P d7 [pk2, Nat.bits 7] [h1, h2] sig1 = false ∧
      wordAggregateVerify P d7 [Nat.bits 7, Nat.bits 7] [h1, h2] (P.G₀.encode d7 0) = false ∧
      wordAggregateVerify P d7 [Nat.bits 9, pk3] [h1, h2] sig12 = false ∧
      wordAggregateVerify P d7 [pk2, pk0] [h1, h2] sig1 = false ∧
      wordAggregateVerify P d7 [pk2] [h1] (Nat.bits 8) = false ∧
      wordAggregateVerify P d7 [] [] (P.G₀.encode d7 0) = false := by
  let P := biDecodablePrimePairing
  have h12 : wordAggregateVerify P d7 [P.G₁.encode d7 (2 : ZMod 7), P.G₁.encode d7 (3 : ZMod 7)]
      [(4 : ZMod 7), (5 : ZMod 7)]
      (P.G₀.encode d7 ((2 : ZMod 7) • (4 : ZMod 7) + (3 : ZMod 7) • (5 : ZMod 7))) = true := by
    have h := wordAggregateVerify_honest P d7 [(2 : ZMod 7), (3 : ZMod 7)]
      [(4 : ZMod 7), (5 : ZMod 7)] (by decide) rfl (by decide) (by decide) (by decide)
    simpa [P, biDecodablePrimePairing, primeDecodablePairing, primeDecodableFields,
      primeFields, PrimeOrderGroupFamily.self] using h
  have h1 : wordAggregateVerify P d7 [P.G₁.encode d7 (2 : ZMod 7)] [(4 : ZMod 7)]
      (P.G₀.encode d7 ((2 : ZMod 7) • (4 : ZMod 7))) = true := by
    have h := wordAggregateVerify_honest P d7 [(2 : ZMod 7)] [(4 : ZMod 7)]
      (by decide) rfl (by decide) (by decide) (by decide)
    simpa [P, biDecodablePrimePairing, primeDecodablePairing, primeDecodableFields,
      primeFields, PrimeOrderGroupFamily.self] using h
  have hbadSigEq : wordAggregateVerify P d7 [P.G₁.encode d7 (2 : ZMod 7)] [(4 : ZMod 7)]
      (P.G₀.encode d7 ((2 : ZMod 7) • (4 : ZMod 7) + 1)) = false := by
    rw [Bool.eq_false_iff]
    intro ht
    obtain ⟨typedPks, σ, _, _, _, _, hpks, hdec, _, hpair⟩ :=
      (wordAggregateVerify_eq_true_iff P d7 _ _ _).mp ht
    have hσ : σ = (2 : ZMod 7) • (4 : ZMod 7) + 1 := by
      have := hdec.symm.trans (P.decode₀_encode d7 ((2 : ZMod 7) • (4 : ZMod 7) + 1))
      exact Option.some.inj this
    have htp : typedPks = [(2 : ZMod 7)] := by
      have hmap : typedPks.map (P.G₁.encode d7) = ([(2 : ZMod 7)] : List (ZMod 7)).map
          (P.G₁.encode d7) := hpks.symm
      exact List.map_injective_iff.mpr (P.G₁.encode_injective d7) hmap
    subst hσ htp
    revert hpair
    decide
  have hb7 : P.isElem₁ (d7, Nat.bits 7) = false := by decide
  have hb9 : P.isElem₁ (d7, Nat.bits 9) = false := by decide
  have hb8 : P.isElem₀ (d7, Nat.bits 8) = false := by decide
  exact ⟨h12, h1, hbadSigEq,
    wordAggregateVerify_eq_false_of_not_isElem₁ P d7 (by simp) hb7 _ _,
    wordAggregateVerify_eq_false_of_not_isElem₁ P d7 (by simp) hb7 _ _,
    wordAggregateVerify_eq_false_of_not_isElem₁ P d7 (by simp) hb9 _ _,
    wordAggregateVerify_eq_false_of_mem_zero P d7 (List.mem_cons_of_mem _ List.mem_cons_self) _ _,
    wordAggregateVerify_eq_false_of_not_isElem₀ P d7 _ _ hb8,
    wordAggregateVerify_nil P d7 [] _⟩

/-- Regression check on the polytime-certified cofactor-2 `BiDecodablePairingGroupFamily` over
every odd prime `q > 2`: honest non-empty nonzero aggregate signatures verify, while all three
cofactor-2 attack vectors (rogue-cosigner torsion injection onto any honest signature, universal
zero-key forgery under `cofactor2TorsionWord`, and non-subgroup `cofactor2ShiftedWord` key
substitution) are universally rejected by `wordAggregateVerify`. -/
example (d : Cofactor2OddPrime) (u : ZMod d.val) (hu : u ≠ 0)
    (h₀ : ZMod d.val) (hh₀ : h₀ ≠ 0) (sig₀ : List Bool)
    (hs hsExtra : List (cofactor2PairingFamily.G₀.Carrier d)) (hne : hsExtra ≠ [])
    (us : List (ZMod d.val)) :
    let P := cofactor2PairingFamily
    let pk₀ := P.G₁.encode d u
    let pkTwist := cofactor2TorsionWord d
    wordAggregateVerify P d [pk₀] [h₀] (P.G₀.encode d (u * h₀)) = true ∧
      wordAggregateVerify P d (pk₀ :: List.replicate hsExtra.length pkTwist)
        (h₀ :: hsExtra) sig₀ = false ∧
      wordAggregateVerify P d (List.replicate hs.length pkTwist) hs
        (P.G₀.encode d (0 : ZMod d.val)) = false ∧
      wordAggregateVerify P d (us.map (cofactor2ShiftedWord d)) hs sig₀ = false := by
  have hnotTwist := (cofactor2TorsionWord_spec d).2
  have hhon := wordAggregateVerify_honest cofactor2PairingFamily d [u] [h₀] (by simp) rfl
    (List.nodup_singleton h₀) (fun s hs => (List.mem_singleton.mp hs) ▸ hu)
    (fun x hx => (List.mem_singleton.mp hx) ▸ hh₀)
  have hmemTwist :
      cofactor2TorsionWord d ∈
        cofactor2PairingFamily.G₁.encode d u ::
          List.replicate hsExtra.length (cofactor2TorsionWord d) :=
    List.mem_cons_of_mem _
      (List.mem_replicate.mpr ⟨Nat.ne_of_gt (List.length_pos_iff.mpr hne), rfl⟩)
  have hhon' : wordAggregateVerify cofactor2PairingFamily d
      [cofactor2PairingFamily.G₁.encode d u] [h₀]
      (cofactor2PairingFamily.G₀.encode d (u * h₀)) = true := by
    change wordAggregateVerify cofactor2PairingFamily d
      [cofactor2PairingFamily.G₁.encode d (u * (1 : ZMod d.val))] [h₀]
      (cofactor2PairingFamily.G₀.encode d (u * h₀ + (0 : ZMod d.val))) = true at hhon
    simpa only [mul_one, add_zero] using hhon
  refine ⟨hhon',
    wordAggregateVerify_eq_false_of_not_isElem₁ cofactor2PairingFamily d hmemTwist hnotTwist _ _,
    ?_, ?_⟩
  · cases hs with
    | nil => exact wordAggregateVerify_nil cofactor2PairingFamily d [] _
    | cons h rest =>
      exact wordAggregateVerify_eq_false_of_not_isElem₁ cofactor2PairingFamily d
        (List.mem_replicate.mpr ⟨Nat.succ_ne_zero _, rfl⟩) hnotTwist _ _
  · cases us with
    | nil => exact wordAggregateVerify_nil cofactor2PairingFamily d hs sig₀
    | cons x xs =>
      exact wordAggregateVerify_eq_false_of_not_isElem₁ cofactor2PairingFamily d
        List.mem_cons_self (cofactor2ShiftedWord_spec d x).2 hs sig₀

/-- `wordKoskCertified` and `wordKoskAdmissible` check non-identity keys, challenge-key freshness
(`asigFresh`, allowing multiple fresh challenge entries `countP ≥ 1`), and co-signer secret-key
certification across the `module` boundary, while unconditionally rejecting `encode₁ d 0`. -/
example (P : PairingGroupFamily) (d : P.G₀.Desc) (pk : List Bool)
    (hpk : pk ≠ P.G₁.encode d 0) (sk : ℕ)
    (hsk : (sk : ZMod (P.G₀.order d)) ≠ 0) :
    let pk' := P.G₁.smul (d, sk, P.G₁.encode d (P.G₁.generator d))
    wordKoskCertified P d pk (pk, none) = true ∧
      wordKoskCertified P d pk (pk', some sk) = true ∧
      wordKoskCertified P d pk (P.G₁.encode d 0, some 0) = false ∧
      wordKoskAdmissible P d pk [pk, pk'] [[false], [true]] [none, some sk] [[true]] = true ∧
      wordKoskAdmissible P d pk [pk, pk] [[false], [true]] [none, none] [] = true ∧
      wordKoskAdmissible P d (P.G₁.encode d 0) [P.G₁.encode d 0] [[false]] [none] [] = false ∧
      wordKoskAdmissible P d pk [pk, pk'] [[true], [false]] [none, some sk]
        [[true], [false]] = false := by
  intro pk'
  have hpk'Ne : pk' ≠ P.G₁.encode d 0 := by
    dsimp only [pk']
    rw [P.G₁.smul_encode]
    exact fun heq => hsk (P.G₁.toFamily.smul_generator_injective d
      (by simpa only [zero_smul] using P.G₁.encode_injective d heq))
  by_cases heq : pk' = pk <;>
    simp [wordKoskCertified, wordKoskAdmissible, AggregateSignature.asigFresh,
      heq, hpk, hpk'Ne, pk']

/-- Multi-fresh (`countP = 2`) KOSK boundary witness on `biDecodablePrimePairing` at `d7`:
`[pk, pk]` on two distinct unqueried messages `[[false], [true]]` is accepted by BOTH
`wordAggregateVerify` AND `wordKoskAdmissible` (while fixed-group `koskAdmissible` rejects it). -/
example :
    let P := biDecodablePrimePairing
    let pk := P.G₁.encode d7 (3 : ZMod 7)
    let h1 : P.G₀.Carrier d7 := (4 : ZMod 7)
    let h2 : P.G₀.Carrier d7 := (5 : ZMod 7)
    let sig := P.G₀.encode d7 ((3 : ZMod 7) • (h1 + h2))
    wordAggregateVerify P d7 [pk, pk] [h1, h2] sig = true ∧
      wordKoskAdmissible P.toPairingGroupFamily d7 pk [pk, pk] [[false], [true]] [none, none] [] =
        true ∧
      koskAdmissible P.toPairingGroupFamily d7 (3 : ZMod 7) [(3 : ZMod 7), 3]
        [[false], [true]] [none, none] [] = false := by
  intro P pk h1 h2 sig
  have hhon := wordAggregateVerify_honest P d7 [(3 : ZMod 7), 3] [(4 : ZMod 7), 5]
    (by decide) rfl (by decide) (by decide) (by decide)
  have h3 : (3 : ZMod 7) * P.G₁.generator d7 = 3 := by decide
  have hsig : (3 : ZMod 7) * 4 + 3 * 5 = 3 * (4 + 5) := by decide
  have hpkNe : pk ≠ P.toPairingGroupFamily.G₁.encode d7 0 := by decide
  refine ⟨by simpa [pk, h1, h2, sig, h3, hsig] using hhon,
    by simp [wordKoskAdmissible, AggregateSignature.asigFresh, wordKoskCertified, hpkNe],
    by simp [koskAdmissible]⟩

/-- Universal completeness and soundness regression checks across every
`BiDecodablePairingGroupFamily`:
1. Every `(pk, sk)` in `nonzeroSigKeyGen` support has `pk ≠ encode₁ d 0`, produces single-signer
   signatures accepted by `wordAggregateVerify` on every nonzero digest `h`, and passes
   `wordKoskAdmissible`.
2. `wordAggregateVerify` rejects `0`-digest forgery `List.replicate us.length 0` and duplicate-
   digest rogue-key cancellation `[pk, (q-1) • pk]` on `[h, h]`.
3. `0`-query zero-signature forgeries `sig = encode₀ d 0` and identity-key injections have win
   probability `0` in both `wordKoskGame` and `wordDistinctGame`. -/
example (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (us : List (P.G₁.Carrier d)) (u : P.G₁.Carrier d) (h : P.G₀.Carrier d) (hh : h ≠ 0)
    (msg : List Bool) (sig : List Bool) :
    let pkU := P.G₁.encode d u
    let pkNeg := P.G₁.smul (d, P.G₀.order d - 1, pkU)
    ((P.G₁.encode d 0, []) ∉ (ProbComp.eval (P.G₁.toFamily.nonzeroSigKeyGen n d)).support) ∧
      (∀ pk sk, (pk, sk) ∈ (ProbComp.eval (P.G₁.toFamily.nonzeroSigKeyGen n d)).support →
        pk ≠ P.G₁.encode d 0 ∧
        wordAggregateVerify P d [pk] [h] (P.G₀.smul (d, ofBits sk, P.G₀.encode d h)) = true ∧
        wordKoskAdmissible P.toPairingGroupFamily d pk [pk] [msg] [none] [] = true) ∧
      wordAggregateVerify P d (us.map (P.G₁.encode d)) (List.replicate us.length 0)
        (P.G₀.encode d 0) = false ∧
      wordAggregateVerify P d [pkU, pkNeg] [h, h] (P.G₀.encode d 0) = false ∧
      Game.succProbability (wordKoskGame P.toDecodablePairingGroupFamily n d
        (wordKoskZeroSigForger P.toPairingGroupFamily n)) = 0 ∧
      Game.succProbability (wordDistinctGame P n d
        (wordDistinctZeroSigForger P.toPairingGroupFamily n)) = 0 ∧
      Game.succProbability (wordDistinctGame P n d
        (fun _ pk => pure ⟨[pk, P.G₁.encode d 0], [[false], [true]], sig⟩)) = 0 := by
  refine ⟨fun hmem => ?_, fun pk sk hmem => ?_, ?_,
    wordAggregateVerify_eq_false_of_not_nodup P d _ (by simp) _,
    by rw [wordKoskGame_zeroSig_eq_pure_false]; simp [Game.succProbability],
    by rw [wordDistinctGame_zeroSig_eq_pure_false]; simp [Game.succProbability], ?_⟩
  · obtain ⟨α, hα, hpk, -⟩ := P.G₁.toFamily.mem_support_eval_nonzeroSigKeyGen n d hmem
    exact hα (P.G₁.toFamily.smul_generator_injective d
      (by simpa only [zero_smul] using P.G₁.encode_injective d hpk.symm))
  · obtain ⟨α0, hα0, hpk, hsk⟩ := P.G₁.toFamily.mem_support_eval_nonzeroSigKeyGen n d hmem
    let α : ZMod (P.G₀.order d) := α0
    have hα : α ≠ 0 := hα0
    have hpk' : pk = P.G₁.encode d (α • P.G₁.generator d) := hpk
    have hsk' : sk = P.G₁.toFamily.encScalar d α0 := hsk
    subst hpk' hsk'
    have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    have hpkNe : P.G₁.encode d (α • P.G₁.generator d) ≠ P.G₁.encode d 0 := fun heq =>
      hα (P.G₁.toFamily.smul_generator_injective d
        (by simpa only [zero_smul] using P.G₁.encode_injective d heq))
    have hhon := wordAggregateVerify_honest P d [α] [h] (by simp) rfl (List.nodup_singleton h)
      (fun s hs => (List.mem_singleton.mp hs) ▸ hα)
      (fun x hx => (List.mem_singleton.mp hx) ▸ hh)
    have hof : (ofBits (P.G₁.toFamily.encScalar d α0) : ZMod (P.G₀.order d)) = α := by
      simp only [α, PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk,
        encNat_apply, ofBits_bits, ZMod.natCast_zmod_val]
    refine ⟨hpkNe, ?_,
      by simp [wordKoskAdmissible, AggregateSignature.asigFresh, wordKoskCertified, hpkNe]⟩
    simpa only [P.G₀.smul_encode, hof, List.map_cons, List.map_nil, List.zipWith_cons_cons,
      List.zipWith_nil_left, List.sum_cons, List.sum_nil, add_zero] using hhon
  · cases us with
    | nil => exact wordAggregateVerify_nil P d _ _
    | cons _ _ =>
      exact wordAggregateVerify_eq_false_of_mem_zero_digest P d _ List.mem_cons_self _
  · rw [Game.succProbability_eq_zero_iff]
    unfold wordDistinctGame
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    simp only [ROMSignature.routeWordProgram, OracleComp.interpret_pure,
      ProbOracleComp.runWith_pure, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    rw [wordAggregateVerify_eq_false_of_mem_zero P d (List.mem_cons_of_mem _ List.mem_cons_self),
      Bool.and_false]

/-- Both native word games unfold across the `module` boundary and reject empty outputs with
probability `0`; `wordDistinctGame` also rejects duplicate messages and non-canonical `G₁` keys
(`Nat.bits 8` modulo `7`) with probability `0`. -/
example (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] :
    wordKoskGame P.toDecodablePairingGroupFamily n d (fun _ _ => pure ⟨[], [], [], []⟩) true = 0 ∧
      wordDistinctGame P n d (fun _ _ => pure ⟨[], [], []⟩) true = 0 ∧
      wordDistinctGame P n d (fun _ pk => pure ⟨[pk, pk], [[false], [false]], P.G₀.encode d 0⟩)
        true = 0 ∧
      wordDistinctGame biDecodablePrimePairing n d7
        (fun _ pk => pure ⟨[pk, Nat.bits 8], [[false], [true]],
          biDecodablePrimePairing.G₀.encode d7 0⟩) true = 0 := by
  have hbad : biDecodablePrimePairing.isElem₁ (d7, Nat.bits 8) = false := by
    decide
  have hbadV : ∀ pk hs sig,
      wordAggregateVerify biDecodablePrimePairing d7 [pk, Nat.bits 8] hs sig = false :=
    fun pk hs sig =>
      wordAggregateVerify_eq_false_of_not_isElem₁ biDecodablePrimePairing d7
        (List.mem_cons_of_mem pk List.mem_cons_self) hbad hs sig
  simp [wordKoskGame, wordDistinctGame, ROMSignature.routeWordProgram, hashAll, wordKoskAdmissible,
    AggregateSignature.asigFresh, ProbOracleComp.runWith_pure, interp_norm, pmf_norm, hbadV]

/-- Explicit 1-query `d`-reading uniform strict oracle-PPT forger breaking `wordDistinctGame` on
`biDecodablePrimePairing` for every prime `d` by querying `H([])` and computing `pk * H([])`. -/
private def breakBglsDistinctForger :
    WordAggForger biDecodablePrimePairing.toPairingGroupFamily :=
  fun _ d pk => do
    let lim := (encNat (biDecodablePrimePairing.G₀.order d)).length
    let hWord ← List.take lim <$> ProbOracleComp.query (true, [])
    let sig := biDecodablePrimePairing.G₀.smul (d, ofBits pk, hWord)
    return ⟨[pk], [[]], sig⟩

/-- Explicit 1-query `d`-reading uniform strict oracle-PPT forger breaking `wordKoskGame` on
`biDecodablePrimePairing` for every prime `d` by querying `H([])` and computing `pk * H([])`. -/
private def breakBglsKoskForger :
    WordKoskForger biDecodablePrimePairing.toPairingGroupFamily :=
  fun _ d pk => do
    let lim := (encNat (biDecodablePrimePairing.G₀.order d)).length
    let hWord ← List.take lim <$> ProbOracleComp.query (true, [])
    let sig := biDecodablePrimePairing.G₀.smul (d, ofBits pk, hWord)
    return ⟨[pk], [[]], [none], sig⟩

private theorem isOraclePPT_breakBglsDistinctForger : breakBglsDistinctForger.IsOraclePPT := by
  realize_ppt [WordAggForger.IsOraclePPT, breakBglsDistinctForger]

private theorem isOraclePPT_breakBglsKoskForger : breakBglsKoskForger.IsOraclePPT := by
  realize_ppt [WordKoskForger.IsOraclePPT, breakBglsKoskForger]

private local instance instFintypeCarrierPrime (d : PrimeDesc) :
    Fintype (biDecodablePrimePairing.G₀.Carrier d) := by
  haveI : NeZero d.val := ⟨d.property.ne_zero⟩
  exact inferInstanceAs (Fintype (ZMod d.val))

private theorem runWith_routeWord_breakQuery (n : ℕ) (d : PrimeDesc) (sk : List Bool)
    {α : Type} (f : List Bool → α) :
    ProbOracleComp.runWith
      (ROMSignature.handler (biDecodablePrimePairing.blsNativeROMScheme n d) sk)
      (ROMSignature.routeWordProgram
        ⟨biDecodablePrimePairing.G₀.encode d, biDecodablePrimePairing.G₀.encode_injective d⟩
        (do
          let lim := (encNat (biDecodablePrimePairing.G₀.order d)).length
          let hWord ← List.take lim <$> ProbOracleComp.query (true, [])
          return f hWord))
      ([], []) =
    (PMF.uniformOfFintype (biDecodablePrimePairing.G₀.Carrier d)).bind fun h =>
      PMF.pure (f (biDecodablePrimePairing.G₀.encode d h), ([([], h)], [])) := by
  have : NeZero d.val := ⟨d.property.ne_zero⟩
  have hO0 : ROMSignature.oracle (biDecodablePrimePairing.G₀.Carrier d) ([] : List Bool) [] =
      (PMF.uniformOfFintype (biDecodablePrimePairing.G₀.Carrier d)).bind fun h =>
        PMF.pure (h, [([], h)]) := ROMSignature.run_oracle_of_lookup_eq_none rfl
  simp only [ROMSignature.run_interpret_routeWordProgram, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_query,
    ROMSignature.wordQuery, OracleComp.interpret_map, OracleComp.interpret_query, pmf_norm]
  simp only [ROMSignature.handler, Functor.map, StateT.map, hO0, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun h _ => ?_
  have htake : List.take (encNat d.val).length h.val.bits = h.val.bits :=
    List.take_of_length_le (length_encNat_mono (Nat.le_of_lt (ZMod.val_lt h)))
  simp only [Prod.map, id_eq, Function.Embedding.coeFn_mk, htake]

private theorem primeSMul_val_bits_eq (d : PrimeDesc) (α h : ZMod d.val) :
    primeSMul (d, α.val, h.val.bits) = (α * h).val.bits := by
  have : NeZero d.val := ⟨d.property.ne_zero⟩
  simpa only [ZMod.natCast_zmod_val, smul_eq_mul] using
    biDecodablePrimePairing.G₀.smul_encode d α.val h

private theorem half_le_succProbability_wordDistinctGame_break (n : ℕ) (d : PrimeDesc) :
    (1 / 2 : ℝ≥0) ≤ Game.succProbability
      (wordDistinctGame biDecodablePrimePairing n d (breakBglsDistinctForger n)) := by
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat, one_div]
  unfold wordDistinctGame
  refine Probability.PMF.le_bind_apply_on_support _ fun ⟨pk, sk⟩ hkeys => ?_
  obtain ⟨α0, hα0, hpk, _⟩ :=
    biDecodablePrimePairing.G₁.toFamily.mem_support_eval_nonzeroSigKeyGen n d hkeys
  let α : ZMod d.val := α0
  have hα : α ≠ 0 := hα0
  have hpk' : pk = α.val.bits := by simpa [α] using hpk
  rw [hpk']
  dsimp only [breakBglsDistinctForger]
  rw [runWith_routeWord_breakQuery]
  simp only [pmf_norm, hashAll]
  refine (CslibFrontierTests.Crypto.BDNMultiSig.uniform_zmod_ne_zero_ge_half d).trans
    (PMF.bind_apply_mono_on_support _ true fun h _ => ?_)
  by_cases hh : h = 0
  · subst hh; simp
  · have hlook : (ROMSignature.oracle (ZMod d.val) ([] : List Bool)).run [([], h)] =
        PMF.pure (h, [([], h)]) := ROMSignature.run_oracle_of_lookup_eq_some (by simp)
    have hhon := wordAggregateVerify_honest biDecodablePrimePairing d [α] [h] (by simp) rfl
      (List.nodup_singleton h) (fun s hs => (List.mem_singleton.mp hs) ▸ hα)
      (fun x hx => (List.mem_singleton.mp hx) ▸ hh)
    simp only [List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left,
      List.sum_cons, List.sum_nil, add_zero, smul_eq_mul, mul_one] at hhon
    have hhon' : wordAggregateVerify biDecodablePrimePairing d [α.val.bits] [h]
        (α * h).val.bits = true := hhon
    simp [hlook, interp_norm, pmf_norm, primeSMul_val_bits_eq, AggregateSignature.asigFresh,
      hh, hhon']

private theorem half_le_succProbability_wordKoskGame_break (n : ℕ) (d : PrimeDesc) :
    (1 / 2 : ℝ≥0) ≤ Game.succProbability
      (wordKoskGame biDecodablePrimePairing.toDecodablePairingGroupFamily n d
        (breakBglsKoskForger n)) := by
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat, one_div]
  unfold wordKoskGame
  refine Probability.PMF.le_bind_apply_on_support _ fun ⟨pk, sk⟩ hkeys => ?_
  obtain ⟨α0, hα0, hpk, _⟩ :=
    biDecodablePrimePairing.G₁.toFamily.mem_support_eval_nonzeroSigKeyGen n d hkeys
  let α : ZMod d.val := α0
  have hα : α ≠ 0 := hα0
  have hpk' : pk = α.val.bits := by simpa [α] using hpk
  rw [hpk']
  dsimp only [breakBglsKoskForger]
  rw [runWith_routeWord_breakQuery]
  simp only [pmf_norm, hashAll]
  refine (CslibFrontierTests.Crypto.BDNMultiSig.uniform_zmod_ne_zero_ge_half d).trans
    (PMF.bind_apply_mono_on_support _ true fun h _ => ?_)
  by_cases hh : h = 0
  · subst hh; simp
  · have hlook : (ROMSignature.oracle (ZMod d.val) ([] : List Bool)).run [([], h)] =
        PMF.pure (h, [([], h)]) := ROMSignature.run_oracle_of_lookup_eq_some (by simp)
    have he₀ : primeDecodablePairing.isElem₀ (d, (α * h).val.bits) = true :=
      biDecodablePrimePairing.toDecodableG₀.isElem_encode d (α * h)
    have hpair : ∀ (a b : ZMod d.val),
        primePairEncoded (d, a.val.bits, b.val.bits) = (a * b).val.bits :=
      fun a b => biDecodablePrimePairing.pairEncoded_encode d a b
    have hadd0 : ∀ b : ZMod d.val, primeAdd (d, [], b.val.bits) = b.val.bits :=
      fun b => by simpa using biDecodablePrimePairing.GT.add_encode d 0 b
    simp [hlook, interp_norm, pmf_norm, primeSMul_val_bits_eq, wordKoskAdmissible,
      wordKoskCertified, AggregateSignature.asigFresh, he₀, hα, hh, hpair, hadd0, mul_comm]

/-- Checked negative witness for `wordKoskMultiFreshGame` (and hence full-`asigFresh`
`wordKoskGame`): `List.replicate 7 pk` on `d7` has multiplicity `7 ≥ 2` and wins with `0` queries
whenever `H([]) ≠ 0` (probability `6 / 7 ≥ 1 / 2`, showing sharpness of the `(budget + 1) / order`
small-order term). -/
example :
    (1 / 2 : ℝ≥0) ≤ Game.succProbability
      (wordKoskMultiFreshGame biDecodablePrimePairing.toDecodablePairingGroupFamily 0 d7
        (fun d pk => pure ⟨List.replicate 7 pk, List.replicate 7 [], List.replicate 7 none,
          biDecodablePrimePairing.G₀.encode d 0⟩)) := by
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat, one_div]
  unfold wordKoskMultiFreshGame
  refine Probability.PMF.le_bind_apply_on_support _ fun ⟨pk, sk⟩ hkeys => ?_
  obtain ⟨α0, hα0, hpk, _⟩ :=
    biDecodablePrimePairing.G₁.toFamily.mem_support_eval_nonzeroSigKeyGen 0 d7 hkeys
  let α : ZMod 7 := α0
  have hα : α ≠ 0 := hα0
  have hpk' : pk = α.val.bits := by simpa [α] using hpk
  rw [hpk']
  have hO0 :
      (ROMSignature.oracle (biDecodablePrimePairing.G₀.Carrier d7) ([] : List Bool)).run [] =
      (PMF.uniformOfFintype (biDecodablePrimePairing.G₀.Carrier d7)).bind fun h =>
        PMF.pure (h, [([], h)]) := ROMSignature.run_oracle_of_lookup_eq_none rfl
  have hlook : ∀ h : ZMod 7,
      (ROMSignature.oracle (biDecodablePrimePairing.G₀.Carrier d7) ([] : List Bool)).run
        [([], h)] = PMF.pure (h, [([], h)]) :=
    fun h => ROMSignature.run_oracle_of_lookup_eq_some (by simp)
  simp only [ROMSignature.routeWordProgram, OracleComp.interpret_pure,
    ProbOracleComp.runWith_pure, hashAll, List.replicate, List.mapM_cons, List.mapM_nil,
    interp_norm, StateT.run_bind, StateT.run_pure, hO0, hlook, pmf_norm]
  refine (CslibFrontierTests.Crypto.BDNMultiSig.uniform_zmod_ne_zero_ge_half d7).trans
    (PMF.bind_apply_mono_on_support _ true fun h _ => ?_)
  by_cases hh : h = 0
  · subst hh; simp
  · have he₀ : biDecodablePrimePairing.isElem₀ (d7, biDecodablePrimePairing.G₀.encode d7 0) =
        true := biDecodablePrimePairing.toDecodableG₀.isElem_encode d7 (0 : ZMod 7)
    have hpair : ∀ (a b : ZMod 7),
        primePairEncoded (d7, a.val.bits, b.val.bits) = (a * b).val.bits :=
      fun a b => biDecodablePrimePairing.pairEncoded_encode d7 a b
    have hpair0 : ∀ b : ZMod 7, primePairEncoded (d7, [], b.val.bits) = [] :=
      fun b => by simpa using biDecodablePrimePairing.pairEncoded_encode d7 0 b
    have hadd : ∀ (a b : ZMod 7),
        primeAdd (d7, a.val.bits, b.val.bits) = (a + b).val.bits :=
      fun a b => biDecodablePrimePairing.GT.add_encode d7 a b
    have hadd0 : ∀ b : ZMod 7, primeAdd (d7, [], b.val.bits) = b.val.bits :=
      fun b => by simpa using biDecodablePrimePairing.GT.add_encode d7 0 b
    have h7 : ((h * α + h * α + h * α + h * α + h * α + h * α + h * α : ZMod 7)).val.bits = [] :=
      (by decide : ∀ x : ZMod 7, (x + x + x + x + x + x + x).val.bits = []) (h * α)
    simp only [wordKoskAdmissible, wordKoskCertified, AggregateSignature.asigFresh, he₀,
      List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right,
      List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons, List.foldl_nil,
      List.all_cons, List.all_nil, List.any_cons, List.any_nil, List.countP_cons, List.countP_nil,
      List.not_mem_nil, not_false_eq_true, and_self, decide_true, Bool.and_true, Bool.true_and,
      Bool.or_false, Bool.true_or, beq_self_eq_true]
    simp [hpair, hpair0, hadd, hadd0, h7, hα, hh]

/-- Negative security witnesses for `WordDistinctEUFCMA` and `WordKoskEUFCMA` on an arbitrary
(possibly non-computable) prime schedule `description : ℕ → PrimeDesc`: the `d`-reading 1-query
uniform strict oracle-PPT forgers break both games with probability at least `1 / 2` with zero
computability assumption on `description`. -/
example (description : ℕ → PrimeDesc) :
    ¬ WordDistinctEUFCMA biDecodablePrimePairing description ∧
      ¬ WordKoskEUFCMA biDecodablePrimePairing.toDecodablePairingGroupFamily description := by
  refine ⟨?_, ?_⟩
  · intro hsec
    have hneg := hsec breakBglsDistinctForger isOraclePPT_breakBglsDistinctForger
    refine not_negligible_of_eventually_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
      (Filter.Eventually.of_forall fun n => ?_) hneg
    simpa only [Game.advantage_pure_false] using
      half_le_succProbability_wordDistinctGame_break n (description n)
  · intro hsec
    have hneg := hsec breakBglsKoskForger isOraclePPT_breakBglsKoskForger
    refine not_negligible_of_eventually_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
      (Filter.Eventually.of_forall fun n => ?_) hneg
    simpa only [Game.advantage_pure_false] using
      half_le_succProbability_wordKoskGame_break n (description n)

end CslibFrontierTests.Crypto.BGLSWordSecurity

end BGLSWordSecuritySection

/-! ## BGLSConcrete -/

section BGLSConcreteSection

namespace CslibFrontierTests.Crypto.BGLSConcrete

open Cslib Cslib.Crypto Cslib.Crypto.BGLS Cslib.Crypto.PairingGroupFamily
  Cslib.Crypto.Protocols Cslib.Probability Cslib.Probability.ControlTime
open _root_.Turing.MultiTapeTM
open CslibFrontierTests.Crypto.Pairing CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal

local instance (d : PrimeDesc) : Fact d.val.Prime := ⟨d.property⟩

private local instance instFintypeCarrierPrimeConcrete (d : PrimeDesc) :
    Fintype (biDecodablePrimePairing.G₀.Carrier d) := by
  haveI : NeZero d.val := ⟨d.property.ne_zero⟩
  exact inferInstanceAs (Fintype (ZMod d.val))

private abbrev d19 : PrimeDesc := ⟨19, by decide⟩

private abbrev d2003 : PrimeDesc := ⟨2003, by norm_num⟩

/-- Finite-control co-CDH zero-solver exact `(2*q - 1)/q^2` win probability on `primePairing` at
`d7`, `(19)⁻¹` lower bound at `d19`, and `WithinCoCDHControl` refutation below `7⁻¹`. -/
example :
    (coCdhZeroSolver primePairing).IsPPT ∧
      Game.succProbability
          (primePairing.G₀.coCdhGame primePairing.G₁ (fun _ => PMF.pure d7)
            (coCdhZeroSolver primePairing) 0) = (13 : ℝ≥0) / 49 ∧
      (19 : ℝ≥0)⁻¹ ≤
        Game.succProbability
          (primePairing.G₀.coCdhGame primePairing.G₁ (fun _ => PMF.pure d19)
            (coCdhZeroSolver primePairing) 0) ∧
      ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
        (∀ n, WithinCoCDHControl primePairing n B (coCdhZeroSolver primePairing)) ∧
        ¬ Game.SuccWithin (primePairing.G₀.coCdhGame primePairing.G₁ fun _ => PMF.pure d7)
            (WithinCoCDHControl primePairing) (fun _ _ => (8 : ℝ≥0)⁻¹) := by
  obtain ⟨B, hB, hwB⟩ := exists_withinCoCDHControl_coCdhZeroSolver primePairing
  have h7 : Game.succProbability (primePairing.G₀.coCdhGame primePairing.G₁
      (fun _ => PMF.pure d7) (coCdhZeroSolver primePairing) 0) = (13 : ℝ≥0) / 49 := by
    rw [succProbability_coCdhGame_zeroSolver_eq]
    norm_num [primePairing, d7]
  have h19 : (19 : ℝ≥0)⁻¹ ≤ Game.succProbability (primePairing.G₀.coCdhGame primePairing.G₁
      (fun _ => PMF.pure d19) (coCdhZeroSolver primePairing) 0) :=
    inv_le_succProbability_coCdhGame_zeroSolver primePairing (fun _ => PMF.pure d19)
      fun d hd => by
        rw [PMF.mem_support_pure_iff] at hd
        subst hd
        rfl
  refine ⟨isPPT_coCdhZeroSolver primePairing, h7, h19, B, hB, hwB,
    not_cocdh_succWithin_of_zeroSolver primePairing (fun _ => PMF.pure d7) (hwB 0)
      (fun d hd => by rw [PMF.mem_support_pure_iff] at hd; subst hd; rfl) (by norm_num)⟩

/-- Inline `< 1` regime checks for `bglsKoskConcreteError` and `bglsDistinctConcreteError` at
concrete clocks and with `savedCoinBudget` for `e ≥ 1` (`c = 1, e = 1, keyC = 1, keyD = 1`) at
`n = 20`, plus a negative `wordUnrestrictedGame` check on the empty forgery `⟨[], [], []⟩`. -/
example :
    bglsKoskConcreteError 2 1000 16 (1 / 1000) < 1 ∧
      bglsDistinctConcreteError 2 1000 16 (1 / 1000) < 1 ∧
      bglsKoskConcreteError (savedCoinBudget 1 1 1 1 20) (2 ^ 16) 20 (1 / 2 ^ 16) < 1 ∧
      bglsDistinctConcreteError (savedCoinBudget 1 1 1 1 20) (2 ^ 16) 20 (1 / 2 ^ 16) < 1 ∧
      wordUnrestrictedGame biDecodablePrimePairing 0 d7 (fun _ _ => pure ⟨[], [], []⟩) =
        PMF.pure false := by
  have hneg : wordUnrestrictedGame biDecodablePrimePairing 0 d7
      (fun _ _ => pure ⟨[], [], []⟩) = PMF.pure false := by
    simp [wordUnrestrictedGame, ROMSignature.routeWordProgram, ProbOracleComp.runWith_pure,
      interp_norm, pmf_norm, hashAll, AggregateSignature.asigFresh, PMF.bind_const]
  refine ⟨?_, ?_, ?_, ?_, hneg⟩ <;>
    · simp only [bglsKoskConcreteError, bglsDistinctConcreteError, savedCoinBudget]
      norm_num

/-- Deterministic `0`-work-tape machine emitting `m + 1` `false` bits and halting in `m + 1` steps:
`m = 1` emits `encWordForgery ⟨[], [], []⟩` (`clock = 2`) and `m = 2` emits
`encWordKoskForgery ⟨[], [], [], []⟩` (`clock = 3`). -/
private def emitFalseTr (m : ℕ) (q : Fin (m + 1)) (_ : Option Bool) (_ : Fin 0 → Option Bool) :
    Turing.Action 0 Bool (Fin (m + 1)) :=
  if h : q.val < m then ⟨0, Fin.elim0, some false, some ⟨q.val + 1, by omega⟩⟩
  else ⟨0, Fin.elim0, some false, none⟩

private def emitFalseTM (m : ℕ) : Turing.MultiTapeTM 0 Bool (Fin (m + 1)) :=
  Turing.MultiTapeTM.ofTr ⟨0, Nat.zero_lt_succ m⟩ (emitFalseTr m)

private theorem emitFalseTM_run (m : ℕ) (w : List Bool) :
    ((emitFalseTM m).runFrom ((emitFalseTM m).initCfg w) (m + 1)).output =
      List.replicate (m + 1) false := by
  have hstep (q : Fin (m + 1)) (c : Turing.Cfg 0 Bool (Fin (m + 1)) w) (hq : c.state = some q) :
      (emitFalseTM m).step c =
        ⟨(emitFalseTr m q c.inputSymbol c.workTapeSymbols).state, c.inputPos, c.workTapes,
          c.workTapePos, c.output ++ [false]⟩ := by
    rw [Turing.MultiTapeTM.step_of_state hq, emitFalseTM, Turing.MultiTapeTM.tr_ofTr]
    have h0 : (emitFalseTr m q c.inputSymbol c.workTapeSymbols).inputTape = 0 := by
      dsimp only [emitFalseTr]; split_ifs <;> rfl
    have hout : (emitFalseTr m q c.inputSymbol c.workTapeSymbols).output = some false := by
      dsimp only [emitFalseTr]; split_ifs <;> rfl
    refine Turing.Cfg.ext rfl ?_ (Subsingleton.elim _ _) (Subsingleton.elim _ _) ?_
    · simp [Turing.Action.apply, h0]
    · simp [Turing.Action.apply, hout]
  have hrun : ∀ k (hk : k ≤ m),
      (emitFalseTM m).runFrom ((emitFalseTM m).initCfg w) k =
        ⟨some ⟨k, by omega⟩, ((emitFalseTM m).initCfg w).inputPos,
          ((emitFalseTM m).initCfg w).workTapes, ((emitFalseTM m).initCfg w).workTapePos,
          List.replicate k false⟩ := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply', ← Turing.MultiTapeTM.runFrom,
        ih (by omega), hstep ⟨k, by omega⟩ _ rfl]
      simp [emitFalseTr, show k < m by omega, List.replicate_succ']
  rw [Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply', ← Turing.MultiTapeTM.runFrom,
    hrun m le_rfl, hstep ⟨m, Nat.lt_succ_self m⟩ _ rfl]
  simp [List.replicate_succ']

/-- Concrete `< 1` regime instantiation of `succProbability_wordKoskGame_le_of_runOracle` and
`succProbability_wordDistinctGame_le_of_runOracle` on `biDecodablePrimePairing` at prime order
`d2003` (`2003 ≥ 1000`, where even `coCdhZeroSolver` has win probability `4005 / 4012009 < 1/1000`),
`n = 16`, `keyLen = 35`, and explicit halting PTMs (`emitFalseTM 2` at `clock = 3` and
`emitFalseTM 1` at `clock = 2`): given concrete co-CDH bounds `≤ 1 / 1000` on the two banked
reductions, both theorems produce explicit `< 1` bounds on `wordKoskGame` and
`wordDistinctGame`. -/
example :
    let mK := Turing.MultiTapePTM.ofDeterministic (Oracle := Bool) (emitFalseTM 2)
    let mD := Turing.MultiTapePTM.ofDeterministic (Oracle := Bool) (emitFalseTM 1)
    let εK : ℝ := Game.succProbability (biDecodablePrimePairing.G₀.coCdhGame
      biDecodablePrimePairing.G₁ (fun _ => PMF.pure d2003)
      (bglsKoskBankedCoCDHAdversary biDecodablePrimePairing.toDecodablePairingGroupFamily
        mK 3 0 35 0) 16)
    let εD : ℝ := Game.succProbability (biDecodablePrimePairing.G₀.coCdhGame
      biDecodablePrimePairing.G₁ (fun _ => PMF.pure d2003)
      (bglsDistinctBankedCoCDHAdversary biDecodablePrimePairing (fun p => p.2)
        mD 2 0 35 0) 16)
    εK ≤ 1 / 1000 → εD ≤ 1 / 1000 →
      (Game.succProbability (wordKoskGame biDecodablePrimePairing.toDecodablePairingGroupFamily
          16 d2003 (fun _ _ => pure ⟨[], [], [], []⟩)) : ℝ) ≤
          bglsKoskConcreteError 3 (biDecodablePrimePairing.G₀.order d2003) 16 εK ∧
        bglsKoskConcreteError 3 (biDecodablePrimePairing.G₀.order d2003) 16 εK < 1 ∧
        (Game.succProbability (wordDistinctGame biDecodablePrimePairing 16 d2003
          (fun _ _ => pure ⟨[], [], []⟩)) : ℝ) ≤
          bglsDistinctConcreteError 2 (biDecodablePrimePairing.G₀.order d2003) 16 εD ∧
        bglsDistinctConcreteError 2 (biDecodablePrimePairing.G₀.order d2003) 16 εD < 1 := by
  intro mK mD εK εD hεK hεD
  have hkey : ∀ u : biDecodablePrimePairing.G₁.Carrier d2003,
      (encProd biDecodablePrimePairing.G₀.encDesc encBits
        (d2003, biDecodablePrimePairing.G₁.encode d2003 u)).length ≤ 35 := fun (u : ZMod 2003) => by
    have hu : u.val.bits.length ≤ (encNat (2003 : ℕ)).length :=
      length_encNat_mono (Nat.le_of_lt (ZMod.val_lt u))
    have h1 : (encProd encPrime encBits (d2003, u.val.bits)).length =
        2 * (encNat 2003).length + 1 + u.val.bits.length := by
      simp [encProd, length_delimit, encPrime]
    have h2 : (encNat 2003).length = 11 := by decide
    change (encProd encPrime encBits (d2003, u.val.bits)).length ≤ 35
    omega
  have hrun {α : Type} (m : ℕ) (enc : α → List Bool) (a : α)
      (ha : enc a = List.replicate (m + 1) false) (w : List Bool) (Store : Type)
      (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store) :
      ProbOracleComp.runWith oracle (enc <$> (pure a : FunctionOracleComp Bool α)) s =
        ProbOracleComp.runWith oracle
          ((Turing.MultiTapePTM.ofDeterministic (Oracle := Bool) (emitFalseTM m)).runOracle
            (m + 1) w) s := by
    rw [Turing.MultiTapePTM.run_interpret_runOracle_ofDeterministic, emitFalseTM_run,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map_apply,
      id_eq, ha]
  refine ⟨succProbability_wordKoskGame_le_of_runOracle
      biDecodablePrimePairing.toDecodablePairingGroupFamily (fun _ => d2003) mK 16 3 35 hkey
      (fun _ _ _ => pure ⟨[], [], [], []⟩)
      (fun _ _ => hrun 2 encWordKoskForgery ⟨[], [], [], []⟩ rfl _),
    ?_, succProbability_wordDistinctGame_le_of_runOracle biDecodablePrimePairing
      (fun _ => d2003) (fun _ => LinearMap.id) (fun _ => rfl) (fun p => p.2) (fun _ _ => rfl)
      mD 16 2 35 hkey (fun _ _ _ => pure ⟨[], [], []⟩)
      (fun _ _ => hrun 1 encWordForgery ⟨[], [], []⟩ rfl _), ?_⟩
  · change bglsKoskConcreteError 3 2003 16 εK < 1
    unfold bglsKoskConcreteError
    norm_num
    linarith
  · change bglsDistinctConcreteError 2 2003 16 εD < 1
    unfold bglsDistinctConcreteError
    norm_num
    linarith

/-- Positive invocation of the existential intermediate steps
`exists_wordKoskGame_le_of_cocdhControlWithin` and
`exists_wordDistinctGame_le_of_cocdhControlWithin` (hoisting `∃` ahead of `εCoCDH`, with no
`ComputableInPolyTime description`). -/
example :
    (∃ (c e keyC keyD : ℕ) (B : ControlProfile),
      PolynomiallyBounded B.profile ∧
      ∀ {εCoCDH : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin
          (biDecodablePrimePairing.G₀.coCdhGame biDecodablePrimePairing.G₁ fun _ => PMF.pure d7)
          (WithinCoCDHControl biDecodablePrimePairing.toPairingGroupFamily) εCoCDH →
        ∀ n : ℕ,
          (Game.succProbability (wordKoskGame biDecodablePrimePairing.toDecodablePairingGroupFamily
            n d7 (wordKoskZeroSigForger biDecodablePrimePairing.toPairingGroupFamily n)) : ℝ) ≤
            bglsKoskConcreteError (savedCoinBudget c e keyC keyD n)
              (biDecodablePrimePairing.G₀.order d7) n (εCoCDH n B)) ∧
    (∃ (c e keyC keyD : ℕ) (B : ControlProfile),
      PolynomiallyBounded B.profile ∧
      ∀ {εCoCDH : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin
          (biDecodablePrimePairing.G₀.coCdhGame biDecodablePrimePairing.G₁ fun _ => PMF.pure d7)
          (WithinCoCDHControl biDecodablePrimePairing.toPairingGroupFamily) εCoCDH →
        ∀ n : ℕ,
          (Game.succProbability (wordDistinctGame biDecodablePrimePairing n d7
            (wordDistinctZeroSigForger biDecodablePrimePairing.toPairingGroupFamily n)) : ℝ) ≤
            bglsDistinctConcreteError (savedCoinBudget c e keyC keyD n)
              (biDecodablePrimePairing.G₀.order d7) n (εCoCDH n B)) := by
  have hpb : PolynomiallyBounded
      (fun _ : ℕ => (biDecodablePrimePairing.G₀.encDesc d7).length) :=
    PolynomiallyBounded.const _
  refine ⟨exists_wordKoskGame_le_of_cocdhControlWithin
      biDecodablePrimePairing.toDecodablePairingGroupFamily hpb
      (isOraclePPT_wordKoskZeroSigForger _),
    exists_wordDistinctGame_le_of_cocdhControlWithin biDecodablePrimePairing
      (fun _ => LinearMap.id) (fun _ => rfl) (fun p => p.2) (fun _ _ => rfl)
      (by realize_ppt) hpb (isOraclePPT_wordDistinctZeroSigForger _)⟩

/-- Concrete `1` vs `0` rogue-key separation (`wordUnrestrictedGame` vs `wordDistinctGame`),
exact `0` rejection of `0`-query zero-signature forgers (`wordKoskZeroSigForger`,
`wordDistinctZeroSigForger`), and `0`-query small-order refutations (`wordKoskGenSigForger`,
`wordDistinctGenSigForger`) on `biDecodablePrimePairing` for an arbitrary (possibly
non-computable) prime schedule `description` (no `ComputableInPolyTime description` required). -/
example (description : ℕ → PrimeDesc) :
    (∀ m d pk,
        (wordRogueKeyForger biDecodablePrimePairing.toPairingGroupFamily m d pk).IsQueryBounded 0) ∧
      (wordRogueKeyForger biDecodablePrimePairing.toPairingGroupFamily).IsOraclePPT ∧
      wordUnrestrictedGame biDecodablePrimePairing 0 d7
          (wordRogueKeyForger biDecodablePrimePairing.toPairingGroupFamily 0) = PMF.pure true ∧
      wordDistinctGame biDecodablePrimePairing 0 d7
          (wordRogueKeyForger biDecodablePrimePairing.toPairingGroupFamily 0) = PMF.pure false ∧
      wordKoskGame biDecodablePrimePairing.toDecodablePairingGroupFamily 0 d7
          (wordKoskZeroSigForger biDecodablePrimePairing.toPairingGroupFamily 0) =
          PMF.pure false ∧
      wordDistinctGame biDecodablePrimePairing 0 d7
          (wordDistinctZeroSigForger biDecodablePrimePairing.toPairingGroupFamily 0) =
          PMF.pure false ∧
      ¬ Game.SuccWithin
          (fun (forger : WordAggForger biDecodablePrimePairing.toPairingGroupFamily) m =>
            wordUnrestrictedGame biDecodablePrimePairing m d7 (forger m))
          (fun (_ : ℕ) (_ : Unit) A => ∀ k d pk, (A k d pk).IsQueryBounded 0)
          (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.Indistinguishable
          (fun (forger : WordAggForger biDecodablePrimePairing.toPairingGroupFamily) m =>
            wordUnrestrictedGame biDecodablePrimePairing m (description m) (forger m))
          (fun _ _ => PMF.pure false) WordAggForger.IsOraclePPT ∧
      ¬ Game.SuccWithin
          (fun (forger : WordKoskForger biDecodablePrimePairing.toPairingGroupFamily) m =>
            wordKoskGame biDecodablePrimePairing.toDecodablePairingGroupFamily m d7 (forger m))
          (fun (_ : ℕ) (_ : Unit) A => ∀ k d pk, (A k d pk).IsQueryBounded 0)
          (fun _ _ => (1 / 8 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
          (fun (forger : WordAggForger biDecodablePrimePairing.toPairingGroupFamily) m =>
            wordDistinctGame biDecodablePrimePairing m d7 (forger m))
          (fun (_ : ℕ) (_ : Unit) A => ∀ k d pk, (A k d pk).IsQueryBounded 0)
          (fun _ _ => (1 / 8 : ℝ≥0)) ∧
      (wordKoskZeroSigForger biDecodablePrimePairing.toPairingGroupFamily).IsOraclePPT ∧
      (wordDistinctZeroSigForger biDecodablePrimePairing.toPairingGroupFamily).IsOraclePPT ∧
      (wordKoskGenSigForger biDecodablePrimePairing.toPairingGroupFamily).IsOraclePPT ∧
      (wordDistinctGenSigForger biDecodablePrimePairing.toPairingGroupFamily).IsOraclePPT := by
  refine ⟨fun m d pk => isQueryBounded_wordRogueKeyForger _ m d pk,
    isOraclePPT_wordRogueKeyForger _,
    wordUnrestrictedGame_rogueKeyForger_eq_pure_true biDecodablePrimePairing d7 0,
    wordDistinctGame_wordRogueKeyForger_eq_pure_false biDecodablePrimePairing d7 0,
    wordKoskGame_zeroSig_eq_pure_false biDecodablePrimePairing.toDecodablePairingGroupFamily d7 0,
    wordDistinctGame_zeroSig_eq_pure_false biDecodablePrimePairing d7 0,
    not_wordUnrestrictedGame_succWithin_of_lt_one biDecodablePrimePairing (fun _ => d7)
      (Resource := Unit) (Within := fun _ _ A => ∀ k d pk, (A k d pk).IsQueryBounded 0)
      (n := 0) (r := ()) (fun k d pk => isQueryBounded_wordRogueKeyForger _ k d pk) (by norm_num),
    not_wordUnrestrictedEUFCMA biDecodablePrimePairing description,
    not_wordKoskGame_succWithin_of_inv_order biDecodablePrimePairing.toDecodablePairingGroupFamily
      (fun _ => d7) (Resource := Unit)
      (Within := fun _ _ A => ∀ k d pk, (A k d pk).IsQueryBounded 0)
      (n := 0) (r := ()) (fun k d pk => isQueryBounded_wordKoskGenSigForger _ k d pk)
      (by norm_num [biDecodablePrimePairing, d7]),
    not_wordDistinctGame_succWithin_of_inv_order biDecodablePrimePairing (fun _ => d7)
      (Resource := Unit) (Within := fun _ _ A => ∀ k d pk, (A k d pk).IsQueryBounded 0)
      (n := 0) (r := ()) (fun k d pk => isQueryBounded_wordDistinctGenSigForger _ k d pk)
      (by norm_num [biDecodablePrimePairing, d7]),
    isOraclePPT_wordKoskZeroSigForger _,
    isOraclePPT_wordDistinctZeroSigForger _,
    isOraclePPT_wordKoskGenSigForger _,
    isOraclePPT_wordDistinctGenSigForger _⟩

end CslibFrontierTests.Crypto.BGLSConcrete

end BGLSConcreteSection

/-! ## BBGHIBE -/

section BBGHIBESection

namespace CslibFrontierTests.Crypto.BBGHIBE

open Cslib Cslib.Crypto Cslib.Crypto.BBGHIBE Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.Pairing CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal Encryption

private abbrev d11 : PrimeDesc := ⟨11, by norm_num⟩

private noncomputable def sampleMSK11 : BBGMSK primePairing d11 3 :=
  ⟨2, 5, 9, ![3, 4, 6]⟩

/-- Witness for the nonzero-component soundness guard: `[2, 3, 0]` is rejected by `BBGValidID`,
is not a prefix of `[2, 3]`, and still decrypts `[2, 3]` ciphertexts if permitted. -/
example (r s m : ZMod 11) :
    ¬ BBGValidID (q := 11) 3 [2, 3, 0] ∧
      ¬ (([2, 3, 0] : List (ZMod 11)) <+: [2, 3]) ∧
      bbgDecrypt primePairing (bbgSecretKey primePairing sampleMSK11 [2, 3, 0] r)
        (bbgCiphertext primePairing (bbgMPKOf primePairing sampleMSK11) [2, 3] s m) = m :=
  ⟨fun h => h.2 0 (by simp) rfl,
    bbg_zero_component_collision primePairing sampleMSK11 [2, 3] r s m⟩

/-- Boundary witnesses for `decodeValidBBGID` at `q = 11`, `ℓ = 3`: accepts the empty root ID and
valid `[2, 3]`, and rejects zero component `[2, 3, 0]`, out-of-range component `[2, 11]`, and
over-depth `[2, 3, 4, 5]`. -/
example :
    decodeValidBBGID 11 3 (encList encNat []) = some [] ∧
      decodeValidBBGID 11 3 (encList encNat [2, 3]) = some [2, 3] ∧
      decodeValidBBGID 11 3 (encList encNat [2, 3, 0]) = none ∧
      decodeValidBBGID 11 3 (encList encNat [2, 11]) = none ∧
      decodeValidBBGID 11 3 (encList encNat [2, 3, 4, 5]) = none := by
  refine ⟨decodeValidBBGID_eq_some_iff.mpr ⟨rfl, by decide, by simp⟩,
    decodeValidBBGID_eq_some_iff.mpr ⟨rfl, by decide, by decide⟩, ?_, ?_, ?_⟩
  · refine Option.eq_none_iff_forall_ne_some.mpr fun ids h => ?_
    obtain ⟨heq, _, hall⟩ := decodeValidBBGID_eq_some_iff.mp h
    have hid := (encList encNat).injective heq
    subst hid
    exact (hall 0 (by simp)).1.ne rfl
  · refine Option.eq_none_iff_forall_ne_some.mpr fun ids h => ?_
    obtain ⟨heq, _, hall⟩ := decodeValidBBGID_eq_some_iff.mp h
    have hid := (encList encNat).injective heq
    subst hid
    exact (hall 11 (by simp)).2.ne rfl
  · refine Option.eq_none_iff_forall_ne_some.mpr fun ids h => ?_
    obtain ⟨heq, hlen, _⟩ := decodeValidBBGID_eq_some_iff.mp h
    have hid := (encList encNat).injective heq
    subst hid
    simp at hlen

/-- Word-level setup PPT and `BiDecodablePairingGroupFamily` decryption poly-time certificates on
`biDecodablePrimePairing` (`d11`, `ℓ = 3`). -/
example :
    IsPPTOn encUnary (encProd (encBBGWordMPK primePairing) (encBBGWordMSK primePairing))
        (bbgWordSetup primePairing (fun _ => 3) (fun _ => pure d11)) ∧
      ComputableInPolyTime
        (fun p : PrimeDesc × BBGWordSK × BBGWordCT =>
          bbgWordDecrypt biDecodablePrimePairing p.1 p.2.1 p.2.2)
        (encProd biDecodablePrimePairing.G₀.encDesc (encProd encBBGWordSK encBBGWordCT))
        (encSilentOption encBits) :=
  ⟨isPPTOn_bbgWordSetup primePairing (ComputableInPolyTime.const 3) (by realize_ppt),
   computableInPolyTime_bbgWordDecrypt biDecodablePrimePairing⟩

/-- Canonical `G_T` membership test on `primePairing`. -/
private def primeIsElemT (p : PrimeDesc × List Bool) : Bool :=
  (primeDecode p.1 p.2).isSome

private theorem primeIsElemT_sound (d : PrimeDesc) (w : List Bool)
    (h : primeIsElemT (d, w) = true) : w ∈ Set.range (primePairing.GT.encode d) := by
  cases hdec : primeDecode d w with
  | none => simp [primeIsElemT, hdec] at h
  | some x => exact ⟨x, (primeEncode_eq_of_decode_eq_some hdec).symm⟩

/-- Non-trivial uniform strict-PPT selective adversary targeting `[2, 3]` and querying the key
oracle on non-prefix `[2, 5]`. -/
private noncomputable def wordQueryAdv : Encryption.SelectiveIBEAdversaryOf (List Bool) where
  target _ := pure (encList encNat [2, 3], [])
  choose _ _ _ :=
    (fun sk => ⟨⟨primePairing.GT.encode d11 1, primePairing.GT.encode d11 2⟩, sk⟩) <$>
      (List.take 64 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encList encNat [2, 5]))
  guess _ st ct := ProbOracleComp.sample (pure (st == ct))

private theorem wordQueryAdv_isPPT : wordQueryAdv.IsPPT encBits where
  target := by realize_ppt [wordQueryAdv]
  choose :=
    (IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)).map (by realize_ppt)
  guess := IsPPTOn.isOraclePPTOn (by realize_ppt)

/-- External `module` client instantiation of `isPPT_bbgWordSelectiveToBDHE`,
`bdheRandomGame_bbgWordSelectiveToBDHE_false_eq_true`, and `exists_advantage_bbgWordHIBE_le` on
`primePairing` with the 1-query PPT adversary `wordQueryAdv` (no hardness premise assumed). -/
example (bit : Bool) :
    (bbgWordSelectiveToBDHE primePairing primeIsElemT wordQueryAdv bit).IsPPT ∧
      BGWBroadcastEnc.bdheRandomGame primePairing (fun _ => 3) (fun _ => PMF.pure d11)
          (bbgWordSelectiveToBDHE primePairing primeIsElemT wordQueryAdv false) 0 =
        BGWBroadcastEnc.bdheRandomGame primePairing (fun _ => 3) (fun _ => PMF.pure d11)
          (bbgWordSelectiveToBDHE primePairing primeIsElemT wordQueryAdv true) 0 ∧
      ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n,
        Game.advantage
          (ProbComp.eval (bbgWordSelectiveExperiment primePairing (fun _ => 3) (fun _ => pure d11)
            primeIsElemT wordQueryAdv false n))
          (ProbComp.eval (bbgWordSelectiveExperiment primePairing (fun _ => 3) (fun _ => pure d11)
            primeIsElemT wordQueryAdv true n)) ≤
        Game.advantage
            (BGWBroadcastEnc.bdheRealGame primePairing (fun _ => 3) (fun _ => PMF.pure d11)
              (bbgWordSelectiveToBDHE primePairing primeIsElemT wordQueryAdv false) n)
            (BGWBroadcastEnc.bdheRandomGame primePairing (fun _ => 3) (fun _ => PMF.pure d11)
              (bbgWordSelectiveToBDHE primePairing primeIsElemT wordQueryAdv false) n) +
          Game.advantage
            (BGWBroadcastEnc.bdheRealGame primePairing (fun _ => 3) (fun _ => PMF.pure d11)
              (bbgWordSelectiveToBDHE primePairing primeIsElemT wordQueryAdv true) n)
            (BGWBroadcastEnc.bdheRandomGame primePairing (fun _ => 3) (fun _ => PMF.pure d11)
              (bbgWordSelectiveToBDHE primePairing primeIsElemT wordQueryAdv true) n) +
          (((p n : ℝ≥0) / 2 ^ n +
              (p n : ℝ≥0) *
                (∑' d, ProbComp.eval (pure d11) d * (primePairing.G₀.order d : ℝ≥0∞)⁻¹).toNNReal) +
            ((p n : ℝ≥0) / 2 ^ n +
              (p n : ℝ≥0) * (∑' d, ProbComp.eval (pure d11) d *
                (primePairing.G₀.order d : ℝ≥0∞)⁻¹).toNNReal)) :=
  ⟨isPPT_bbgWordSelectiveToBDHE primePairing computableInPolyTime_primeIsElem
     wordQueryAdv_isPPT bit,
   bdheRandomGame_bbgWordSelectiveToBDHE_false_eq_true primePairing
     primeIsElemT primeIsElemT_sound wordQueryAdv (fun _ => PMF.pure d11) 0,
   exists_advantage_bbgWordHIBE_le primePairing (fun _ => by omega) (PolynomiallyBounded.const 3)
     ⟨(primePairing.G₀.encDesc d11).length, 0, fun _ d hd => by
       simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
       subst hd
       simp⟩
     primeIsElemT_sound wordQueryAdv_isPPT⟩

/-- External `module` specialization of `bbgWordHIBE_selective_of_decisionBDHEHard` at fixed depth
`3` applied to the concrete 1-query PPT adversary `wordQueryAdv`. -/
example (P : PairingGroupFamily) (gen : ℕ → ProbComp P.G₀.Desc)
    (hgen : ∃ c k, ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k)
    (hBDHE : BGWBroadcastEnc.DecisionBDHEHard P fun n => ProbComp.eval (gen n))
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d)) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval (bbgWordSelectiveExperiment P (fun _ => 3) gen isElemT
          wordQueryAdv false n))
        (ProbComp.eval (bbgWordSelectiveExperiment P (fun _ => 3) gen isElemT
          wordQueryAdv true n)) :=
  bbgWordHIBE_selective_of_decisionBDHEHard P (fun _ => by omega) (PolynomiallyBounded.const 3)
    hgen hBDHE hT hTsound wordQueryAdv wordQueryAdv_isPPT

private theorem bbg11_validMSK :
    bbgValidMSK biDecodablePrimePairing.toPairingGroupFamily ⟨d11, 2, 5, 9, [3, 4, 6]⟩ = true :=
  (bbgValidMSK_eq_true_iff _).mpr ⟨by decide, by decide, by decide, by decide⟩

private theorem bbg11_idSum_ne_zero_2 :
    bbgIdSum (9 : ZMod 11) (fun i : Fin ([3, 4, 6] : List ℕ).length => ([3, 4, 6][i] : ZMod 11))
      (([2] : List ℕ).map Nat.cast) ≠ 0 := by
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.cast_ofNat, Fin.getElem_fin,
    List.map_cons, List.map_nil, ne_eq]
  decide

private theorem bbg11_idSum_ne_zero_23 :
    bbgIdSum (9 : ZMod 11) (fun i : Fin ([3, 4, 6] : List ℕ).length => ([3, 4, 6][i] : ZMod 11))
      (([2, 3] : List ℕ).map Nat.cast) ≠ 0 := by
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.cast_ofNat, Fin.getElem_fin,
    List.map_cons, List.map_nil, ne_eq]
  decide

private theorem bbg11_a0_ne_zero (ids : List ℕ) (r : ℕ)
    (h : (ids = [2] ∧ r = 1) ∨ (ids = [2, 3] ∧ r = 1) ∨ (ids = [2, 3] ∧ r = 3)) :
    (bbgSecretKey biDecodablePrimePairing.toPairingGroupFamily
      (bbgTypedMSKOf biDecodablePrimePairing.toPairingGroupFamily ⟨d11, 2, 5, 9, [3, 4, 6]⟩)
      (ids.map Nat.cast) (r : ZMod 11)).a₀ ≠ 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.map_cons, List.map_nil,
      Nat.cast_ofNat, Nat.cast_one, ne_eq]; decide)

/-- External `module` behavioral & boundary witness for `bbgWordRealKeyOracle` (prefix query
rejected), `bbgWordSelectiveExperiment` (invalid zero-component target rejected), and
`bbgWordEncrypt` support decryption correctness over `biDecodablePrimePairing`. -/
example (bit : Bool) (m : ZMod 11) :
    let mpk := bbgWordMPKOf biDecodablePrimePairing.toPairingGroupFamily d11 2 5 9 [3, 4, 6]
    let msk : BBGWordMSK biDecodablePrimePairing.toPairingGroupFamily := ⟨d11, 2, 5, 9, [3, 4, 6]⟩
    let badAdv : Encryption.SelectiveIBEAdversaryOf (List Bool) :=
      { target := fun _ => pure (encList encNat [0], [])
        choose := fun _ _ _ => ProbOracleComp.sample (pure ⟨⟨[], []⟩, []⟩)
        guess := fun _ _ _ => ProbOracleComp.sample (pure true) }
    bbgWordRealKeyOracle biDecodablePrimePairing.toPairingGroupFamily 0 msk [2, 3]
        ((), encList encNat [2]) = pure [] ∧
      ProbComp.eval
        (bbgWordSelectiveExperiment primePairing (fun _ => 3) (fun _ => pure d11)
          primeIsElemT badAdv bit 0) = PMF.pure false ∧
      ∀ ctOpt ∈ (ProbComp.eval
          (bbgWordEncrypt biDecodablePrimePairing.toPairingGroupFamily 0 mpk [2, 3]
            (biDecodablePrimePairing.GT.encode d11 m))).support,
        (bbgWordSecretKey biDecodablePrimePairing.toPairingGroupFamily msk [2, 3] 1).bind
          (fun sk => ctOpt.bind (bbgWordDecrypt biDecodablePrimePairing d11 sk)) =
          some (biDecodablePrimePairing.GT.encode d11 m) := by
  intro mpk msk badAdv
  have h2 : decodeValidBBGID 11 3 (encList encNat [2]) = some [2] :=
    decodeValidBBGID_eq_some_iff.mpr ⟨rfl, by decide, by decide⟩
  have h0 : decodeValidBBGID 11 3 (encList encNat [0]) = none := by
    refine Option.eq_none_iff_forall_ne_some.mpr fun ids h => ?_
    obtain ⟨heq, _, hall⟩ := decodeValidBBGID_eq_some_iff.mp h
    have hid := (encList encNat).injective heq
    subst hid
    exact (hall 0 (by simp)).1.ne rfl
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [bbgWordRealKeyOracle, msk]
    rw [show ([3, 4, 6] : List ℕ).length = 3 from rfl, h2]
    rfl
  · simp only [bbgWordSelectiveExperiment, bbgWordSetup, bbgWordMPKOf, badAdv,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, h0, Option.elim_none,
      PMF.bind_const]
  · intro ctOpt hct
    simp only [bbgWordEncrypt, ProbComp.eval_map, PMF.mem_support_map_iff] at hct
    obtain ⟨s, hs, rfl⟩ := hct
    have hs' := biDecodablePrimePairing.G₀.mem_support_sampleNonzeroExp 0 d11
      (by simpa only [mpk, bbgWordMPKOf] using hs)
    exact bbgWordDecrypt_encryptDet biDecodablePrimePairing d11 2 5 9 [3, 4, 6] [2, 3]
      bbg11_validMSK (bbgValidIDNat_eq_true_iff.mpr ⟨by decide, by decide⟩) 1 s (by decide) hs'
      bbg11_idSum_ne_zero_23 (bbg11_a0_ne_zero [2, 3] 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))) m

/-! ### Subgroup, depth-bounds, and canonical-ID regression tests -/

/-- Regression 1: on the shared `cofactor2PairingFamily`, `bbgWordDecrypt` rejects non-identity
order-2 torsion ciphertexts (both components or a single component) and non-subgroup secret-key
components under every key and plaintext. -/
example (d : Cofactor2OddPrime) (sk : BBGWordSK) (c₀ c₁ m : ZMod d.val) :
    let ctBoth : BBGWordCT :=
      ⟨cofactor2TorsionWord d, cofactor2TorsionWord d, cofactor2PairingFamily.GT.encode d m⟩
    let ctLeft : BBGWordCT :=
      ⟨cofactor2TorsionWord d, cofactor2PairingFamily.G₁.encode d c₁,
        cofactor2PairingFamily.GT.encode d m⟩
    let ctRight : BBGWordCT :=
      ⟨cofactor2PairingFamily.G₁.encode d c₀, cofactor2TorsionWord d,
        cofactor2PairingFamily.GT.encode d m⟩
    let ctHonest : BBGWordCT :=
      ⟨cofactor2PairingFamily.G₁.encode d c₀, cofactor2PairingFamily.G₁.encode d c₁,
        cofactor2PairingFamily.GT.encode d m⟩
    let skBadA0 : BBGWordSK := ⟨cofactor2TorsionWord d, sk.a₁, sk.bs⟩
    let skBadA1 : BBGWordSK := ⟨sk.a₀, cofactor2TorsionWord d, sk.bs⟩
    cofactor2TorsionWord d ≠ cofactor2PairingFamily.G₁.encode d (0 : ZMod d.val) ∧
      cofactor2PairingFamily.isElem₁ (d, cofactor2TorsionWord d) = false ∧
      bbgWordDecrypt cofactor2PairingFamily d sk ctBoth = none ∧
      bbgWordDecrypt cofactor2PairingFamily d sk ctLeft = none ∧
      bbgWordDecrypt cofactor2PairingFamily d sk ctRight = none ∧
      bbgWordDecrypt cofactor2PairingFamily d skBadA0 ctHonest = none ∧
      bbgWordDecrypt cofactor2PairingFamily d skBadA1 ctHonest = none := by
  have hspec := cofactor2TorsionWord_spec d
  have hnot0 : cofactor2PairingFamily.isElem₀ (d, cofactor2TorsionWord d) = false := hspec.2
  exact ⟨hspec.1, hspec.2,
    bbgWordDecrypt_eq_none_of_invalid cofactor2PairingFamily d sk _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hspec.2))))),
    bbgWordDecrypt_eq_none_of_invalid cofactor2PairingFamily d sk _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hspec.2))))),
    bbgWordDecrypt_eq_none_of_invalid cofactor2PairingFamily d sk _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hspec.2))))))),
    bbgWordDecrypt_eq_none_of_invalid cofactor2PairingFamily d _ _ (Or.inl hnot0),
    bbgWordDecrypt_eq_none_of_invalid cofactor2PairingFamily d _ _
      (Or.inr (Or.inr (Or.inl hnot0)))⟩

/-- Regression 2: on the shared `cofactor2PairingFamily`, honest encryption for a valid canonical
identity decrypts to `some (GT.encode d m)`, whereas replacing `(c₀, c₁)` with strictly distinct
non-subgroup `cofactor2ShiftedWord` elements is rejected (`= none`). -/
example (d : Cofactor2OddPrime) (skAny : BBGWordSK) (c₀ c₁ m : ZMod d.val) (c₂ : List Bool) :
    let P2 := cofactor2PairingFamily.toPairingGroupFamily
    let ctHonest : BBGWordCT :=
      ⟨cofactor2PairingFamily.G₁.encode d c₀, cofactor2PairingFamily.G₁.encode d c₁, c₂⟩
    let ctShift : BBGWordCT :=
      ⟨cofactor2ShiftedWord d c₀, cofactor2ShiftedWord d c₁, c₂⟩
    (bbgWordSecretKey P2 ⟨d, 1, 1, 1, [1]⟩ [] 1).bind (fun sk =>
        (bbgWordEncryptDet P2 (bbgWordMPKOf P2 d 1 1 1 [1]) [] 1
          (cofactor2PairingFamily.GT.encode d m)).bind
          (bbgWordDecrypt cofactor2PairingFamily d sk)) =
        some (cofactor2PairingFamily.GT.encode d m) ∧
      ctShift ≠ ctHonest ∧
      cofactor2PairingFamily.isElem₁ (d, ctShift.c₀) = false ∧
      cofactor2PairingFamily.isElem₁ (d, ctShift.c₁) = false ∧
      bbgWordDecrypt cofactor2PairingFamily d skAny ctShift = none := by
  have : Fact d.val.Prime := ⟨d.property.1⟩
  have h2 : 2 < d.val := d.property.2
  have h1lt : 1 < d.val := by omega
  have h2ne : (2 : ZMod d.val) ≠ 0 := fun h0 =>
    absurd (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 d.val).mp h0))
      (Nat.not_le.mpr h2)
  have h0 := cofactor2ShiftedWord_spec d c₀
  have h1 := cofactor2ShiftedWord_spec d c₁
  refine ⟨bbgWordDecrypt_encryptDet cofactor2PairingFamily d 1 1 1 [1] []
      ((bbgValidMSK_eq_true_iff _).mpr ⟨⟨Nat.one_pos, h1lt⟩, ⟨Nat.one_pos, h1lt⟩,
        ⟨Nat.one_pos, h1lt⟩, by simp [h1lt]⟩)
      (bbgValidIDNat_eq_true_iff.mpr ⟨by simp, by simp⟩) 1 1 ⟨Nat.one_pos, h1lt⟩ ⟨Nat.one_pos, h1lt⟩
      (by simp [bbgIdSum]) (by
        have ha : (bbgSecretKey cofactor2PairingFamily.toPairingGroupFamily
            (bbgTypedMSKOf cofactor2PairingFamily.toPairingGroupFamily ⟨d, 1, 1, 1, [1]⟩)
            (([] : List ℕ).map Nat.cast) ((1 : ℕ) : ZMod d.val)).a₀ =
            (2 : ZMod d.val) • cofactor2PairingFamily.G₀.generator d := by
          simp only [bbgSecretKey, bbgTypedMSKOf, bbgIdSum, List.map_nil, Nat.cast_one, mul_one]
          rw [Finset.sum_eq_zero fun i _ => absurd i.isLt (Nat.not_lt_zero _), add_zero,
            show (1 : ZMod d.val) + 1 * 1 = 2 by ring]
        rw [ha]
        exact smul_ne_zero h2ne (cofactor2PairingFamily.G₀.generator_ne_zero d)) m,
    fun h => h0.1 (congrArg BBGWordCT.c₀ h), h0.2, h1.2,
    bbgWordDecrypt_eq_none_of_invalid cofactor2PairingFamily d _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0.2)))))⟩

/-- Regression 3: valid `bbgWordDelegateDet` produces `some` of the delegated key whose decryption
recovers messages encrypted to `ids ++ [idNext]`, while over-depth delegation, empty/mismatched
`sk.bs`, zero or non-canonical `idNext` or `t`, identity parent key components, and inner
non-vanishing guards (`r + t = q` and vanishing `hashNext` on `d11`) all return `none`. -/
example (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (mpk : BBGWordMPK P.toPairingGroupFamily)
    (α β δ h₀ h₁ : ℕ) (hs idsOverflow : List ℕ)
    (hlen : mpk.hsZero.length ≤ idsOverflow.length) (skAny : BBGWordSK)
    (id₁ id₂ t : ℕ) (m : ZMod 11) :
    let P0 := P.toPairingGroupFamily
    let P11 := biDecodablePrimePairing.toPairingGroupFamily
    let mpk11 := bbgWordMPKOf P11 d11 2 5 9 [3, 4, 6]
    let msk11 : BBGWordMSK P11 := ⟨d11, 2, 5, 9, [3, 4, 6]⟩
    let mpk2 := bbgWordMPKOf P0 d α β δ (h₀ :: h₁ :: hs)
    let skTrunc : BBGWordSK := ⟨skAny.a₀, skAny.a₁, []⟩
    ((bbgWordSecretKey P11 msk11 [2] 1).bind fun sk1 =>
        bbgWordDelegateDet P11 mpk11 [2] sk1 3 2) = bbgWordSecretKey P11 msk11 [2, 3] 3 ∧
      ((bbgWordSecretKey P11 msk11 [2] 1).bind fun sk1 =>
        (bbgWordDelegateDet P11 mpk11 [2] sk1 3 2).bind fun sk2 =>
          (bbgWordEncryptDet P11 mpk11 [2, 3] 4 (biDecodablePrimePairing.GT.encode d11 m)).bind
            (bbgWordDecrypt biDecodablePrimePairing d11 sk2)) =
        some (biDecodablePrimePairing.GT.encode d11 m) ∧
      (bbgWordSecretKey P11 msk11 [2] 1).isSome = true ∧
      ((bbgWordSecretKey P11 msk11 [2] 1).bind fun sk1 =>
        bbgWordDelegateDet P11 mpk11 [2] sk1 3 10) = none ∧
      ((bbgWordSecretKey P11 msk11 [2] 1).bind fun sk1 =>
        bbgWordDelegateDet P11 mpk11 [2] sk1 10 2) = none ∧
      bbgWordDelegateDet P0 mpk idsOverflow skAny id₂ t = none ∧
      bbgWordDelegateDet P0 (bbgWordMPKOf P0 d α β δ [h₀]) [id₁] skAny id₂ t = none ∧
      bbgWordDelegateDet P0 mpk2 [id₁] skTrunc id₂ t = none ∧
      bbgWordDelegateDet P0 mpk2 [id₁] skAny 0 t = none ∧
      bbgWordDelegateDet P0 mpk2 [id₁] skAny (id₂ + P.G₀.order d) t = none ∧
      bbgWordDelegateDet P0 mpk2 [id₁] skAny id₂ 0 = none ∧
      bbgWordDelegateDet P0 mpk2 [id₁] ⟨P.G₀.encode d 0, skAny.a₁, skAny.bs⟩ id₂ t = none ∧
      bbgWordDelegateDet P0 mpk2 [id₁] ⟨skAny.a₀, P.G₀.encode d 0, skAny.bs⟩ id₂ t = none := by
  have hdel := bbgWordDelegateDet_eq biDecodablePrimePairing.toPairingGroupFamily d11 2 5 9
    [3, 4, 6] [2] 1 3 2 (by decide) (by decide) bbg11_idSum_ne_zero_2
    (bbg11_a0_ne_zero [2] 1 (Or.inl ⟨rfl, rfl⟩))
  have hdel_rt := bbgWordDelegateDet_eq biDecodablePrimePairing.toPairingGroupFamily d11 2 5 9
    [3, 4, 6] [2] 1 3 10 (by decide) (by decide) bbg11_idSum_ne_zero_2
    (bbg11_a0_ne_zero [2] 1 (Or.inl ⟨rfl, rfl⟩))
  have hdel_hash := bbgWordDelegateDet_eq biDecodablePrimePairing.toPairingGroupFamily d11 2 5 9
    [3, 4, 6] [2] 1 10 2 (by decide) (by decide) bbg11_idSum_ne_zero_2
    (bbg11_a0_ne_zero [2] 1 (Or.inl ⟨rfl, rfl⟩))
  refine ⟨hdel, ?_, ?_,
    hdel_rt.trans (bbgWordSecretKey_eq_none_of_invalid _ _ _ _
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    hdel_hash.trans (bbgWordSecretKey_eq_none_of_invalid _ _ _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))),
    bbgWordDelegateDet_eq_none_of_invalid P.toPairingGroupFamily mpk idsOverflow skAny id₂ t
      (Or.inl hlen),
    bbgWordDelegateDet_eq_none_of_invalid P.toPairingGroupFamily _ [id₁] skAny id₂ t
      (Or.inl (by simp [bbgWordMPKOf])),
    bbgWordDelegateDet_eq_none_of_invalid P.toPairingGroupFamily _ [id₁] _ id₂ t
      (Or.inr (Or.inl (by simp [bbgWordMPKOf]))),
    bbgWordDelegateDet_eq_none_of_invalid P.toPairingGroupFamily _ [id₁] skAny 0 t
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    bbgWordDelegateDet_eq_none_of_invalid P.toPairingGroupFamily _ [id₁] skAny
      (id₂ + P.G₀.order d) t
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [bbgWordMPKOf])))))),
    bbgWordDelegateDet_eq_none_of_invalid P.toPairingGroupFamily _ [id₁] skAny id₂ 0
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
    bbgWordDelegateDet_eq_none_of_invalid P.toPairingGroupFamily _ [id₁] _ id₂ t
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))),
    bbgWordDelegateDet_eq_none_of_invalid P.toPairingGroupFamily _ [id₁] _ id₂ t
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))⟩
  · rw [← Option.bind_assoc, hdel]
    exact bbgWordDecrypt_encryptDet biDecodablePrimePairing d11 2 5 9 [3, 4, 6] [2, 3]
      bbg11_validMSK (bbgValidIDNat_eq_true_iff.mpr ⟨by decide, by decide⟩) 3 4 (by decide)
      (by decide) bbg11_idSum_ne_zero_23 (bbg11_a0_ne_zero [2, 3] 3 (Or.inr (Or.inr ⟨rfl, rfl⟩))) m
  · rw [bbgWordSecretKey_eq_of_valid _ _ _ _ bbg11_validMSK
        (bbgValidIDNat_eq_true_iff.mpr ⟨by decide, by decide⟩) (by decide),
      ite_eq_left ⟨bbg11_idSum_ne_zero_2, bbg11_a0_ne_zero [2] 1 (Or.inl ⟨rfl, rfl⟩)⟩]
    rfl

/-- Regression 4: `bbgWordEncryptDet` rejects over-depth identities (`ids ++ [x]` past
`mpk.hsOne.length`), zero components (`[0]`), non-canonical shifted components (`[id + q]`), zero
or non-canonical randomness `s`, zero `mpk` components, and vanishing `hash₁` (`[2, 10]` on `d11`),
while accepting valid inputs. -/
example (P : PairingGroupFamily) (d : P.G₀.Desc) (mpk : BBGWordMPK P) (ids : List ℕ)
    (hlen : mpk.hsOne.length ≤ ids.length) (x α β δ h₀ : ℕ) (hs : List ℕ)
    (id s : ℕ) (m : List Bool) :
    let mpk1 := bbgWordMPKOf P d α β δ (h₀ :: hs)
    let mpk11 := bbgWordMPKOf primePairing d11 2 5 9 [3, 4, 6]
    bbgWordEncryptDet P mpk (ids ++ [x]) s m = none ∧
      bbgWordEncryptDet P mpk1 [0] s m = none ∧
      bbgWordEncryptDet P mpk1 [id + P.G₀.order d] s m = none ∧
      bbgWordEncryptDet P mpk1 [id] 0 m = none ∧
      bbgWordEncryptDet P mpk1 [id] (s + P.G₀.order d) m = none ∧
      bbgWordEncryptDet P (bbgWordMPKOf P d 0 β δ (h₀ :: hs)) [id] s m = none ∧
      bbgWordEncryptDet P (bbgWordMPKOf P d α β δ [1, 0]) [id] s m = none ∧
      bbgWordEncryptDet primePairing mpk11 [2, 10] 4 m = none ∧
      (bbgWordEncryptDet primePairing mpk11 [2, 3] 4 m).isSome = true := by
  refine ⟨
    bbgWordEncryptDet_eq_none_of_invalid P mpk (ids ++ [x]) s m (Or.inl (by simp; omega)),
    bbgWordEncryptDet_eq_none_of_invalid P _ [0] s m
      (Or.inr (Or.inl ⟨0, List.mem_singleton_self 0, Or.inl rfl⟩)),
    bbgWordEncryptDet_eq_none_of_invalid P _ [id + P.G₀.order d] s m
      (Or.inr (Or.inl ⟨id + P.G₀.order d, List.mem_singleton_self _,
        Or.inr (by simp [bbgWordMPKOf])⟩)),
    bbgWordEncryptDet_eq_none_of_invalid P _ [id] 0 m (Or.inr (Or.inr (Or.inl rfl))),
    bbgWordEncryptDet_eq_none_of_invalid P _ [id] (s + P.G₀.order d) m
      (Or.inr (Or.inr (Or.inr (Or.inl (by simp [bbgWordMPKOf]))))),
    bbgWordEncryptDet_eq_none_of_invalid P _ [id] s m
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by simp only [bbgWordMPKOf, P.G₁.smul_encode, Nat.cast_zero, zero_smul]; rfl)))))),
    bbgWordEncryptDet_eq_none_of_invalid P _ [id] s m
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨P.G₁.encode d 0, by
          dsimp only [bbgWordMPKOf]
          exact List.mem_map.mpr ⟨0, by simp, by
            rw [P.G₁.smul_encode, Nat.cast_zero, zero_smul]⟩, rfl⟩))))))),
    ?_, ?_⟩
  · rw [bbgWordEncryptDet_eq_of_valid primePairing ⟨d11, 2, 5, 9, [3, 4, 6]⟩ [2, 10] 4 m
      bbg11_validMSK (bbgValidIDNat_eq_true_iff.mpr ⟨by decide, by decide⟩) (by decide)]
    exact ite_eq_right fun h => absurd (by
      simp only [bbgTypedMSKOf, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.cast_ofNat,
        Fin.getElem_fin, List.map_cons, List.map_nil]
      decide) h
  · have heq := bbgWordEncryptDet_eq_of_valid primePairing ⟨d11, 2, 5, 9, [3, 4, 6]⟩ [2, 3] 4 m
      bbg11_validMSK (bbgValidIDNat_eq_true_iff.mpr ⟨by decide, by decide⟩) (by decide)
    rw [heq]
    split_ifs with h
    · rfl
    · exact absurd bbg11_idSum_ne_zero_23 h

/-- Regression 5: `bbgWordSetup` support universally enforces `bbgValidMSK`, ruling out `α = 0`
cleartext setups and `hs = [1, 0]` hierarchy-collapse setups across every `PairingGroupFamily`,
and is inhabited on `primePairing` at `d11`. -/
example (P : PairingGroupFamily) (depth : ℕ → ℕ) (gen : ℕ → ProbComp P.G₀.Desc) (n : ℕ) :
    (∀ p ∈ (ProbComp.eval (bbgWordSetup P depth gen n)).support,
      bbgValidMSK P p.2 = true ∧ p.2.αNat ≠ 0 ∧ p.2.βNat ≠ 0 ∧ p.2.δNat ≠ 0 ∧
        (∀ h ∈ p.2.hNats, h ≠ 0) ∧ p.2.hNats ≠ [1, 0]) ∧
      ∃ p ∈ (ProbComp.eval (bbgWordSetup primePairing (fun _ => 2) (fun _ => pure d11) 0)).support,
        p.2.αNat ≠ 0 ∧ p.2.hNats ≠ [1, 0] := by
  refine ⟨fun ⟨mpk, msk⟩ hp => ?_, ?_⟩
  · obtain ⟨-, -, -, hv⟩ := mem_support_bbgWordSetup P hp
    obtain ⟨hα, hβ, hδ, hh⟩ := (bbgValidMSK_eq_true_iff P).mp hv
    exact ⟨hv, Nat.ne_of_gt hα.1, Nat.ne_of_gt hβ.1, Nat.ne_of_gt hδ.1,
      fun h hmem => Nat.ne_of_gt (hh h hmem).1,
      fun h10 => Nat.ne_of_gt (hh 0 (h10 ▸ by simp)).1 rfl⟩
  · obtain ⟨p, hp⟩ := (ProbComp.eval (bbgWordSetup primePairing (fun _ => 2)
      (fun _ => pure d11) 0)).support_nonempty
    obtain ⟨-, -, -, hv⟩ := mem_support_bbgWordSetup primePairing hp
    obtain ⟨hα, -, -, hh⟩ := (bbgValidMSK_eq_true_iff primePairing).mp hv
    exact ⟨p, hp, Nat.ne_of_gt hα.1, fun h10 => Nat.ne_of_gt (hh 0 (h10 ▸ by simp)).1 rfl⟩

/-- Regression 6: `bbgWordRealKeyOracle` never leaks an `r = 0` master secret key (every nonempty
oracle reply has non-identity `a₀` and `a₁`), and `bbgWordEncrypt` never places the `s = 0`
cleartext `⟨encode₁ 0, encode₁ 0, m⟩` in honest support. -/
example (P : PairingGroupFamily) (n : ℕ) (msk : BBGWordMSK P) (mpk : BBGWordMPK P)
    (targetID ids : List ℕ) (req : Unit × List Bool) (m : List Bool) :
    (∀ w ∈ (ProbComp.eval (bbgWordRealKeyOracle P n msk targetID req)).support,
      w ≠ [] → ∃ sk : BBGWordSK, w = encBBGWordSK sk ∧
        sk.a₀ ≠ P.G₀.encode msk.desc 0 ∧ sk.a₁ ≠ P.G₀.encode msk.desc 0) ∧
      ∀ ct : BBGWordCT,
        some ct ∈ (ProbComp.eval (bbgWordEncrypt P n mpk ids m)).support →
          ct.c₀ ≠ P.G₁.encode mpk.desc 0 ∧
            ct ≠ ⟨P.G₁.encode mpk.desc 0, P.G₁.encode mpk.desc 0, m⟩ := by
  refine ⟨fun w hw hne => ?_, fun ct hct => ?_⟩
  · dsimp only [bbgWordRealKeyOracle] at hw
    cases hdec : decodeValidBBGID (P.G₀.order msk.desc) msk.hNats.length req.2 with
    | none =>
      simp only [hdec, Option.elim_none, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hw
      exact absurd hw hne
    | some qids =>
      simp only [hdec, Option.elim_some] at hw
      split_ifs at hw with hnp
      · simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hw
        obtain ⟨r, hr, rfl⟩ := hw
        have hr' := P.G₀.mem_support_sampleNonzeroExp n msk.desc hr
        cases hsk : bbgWordSecretKey P msk qids r with
        | none => simp [hsk] at hne
        | some sk =>
          have : Fact (P.G₀.order msk.desc).Prime := ⟨P.G₀.prime_order msk.desc⟩
          dsimp only [bbgWordSecretKey] at hsk
          split_ifs at hsk with hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨rfl⟩ := Option.some.inj hsk
          have hneZ (x : ℕ) (hx0 : 0 < x) (hxlt : x < P.G₀.order msk.desc) :
              P.G₀.smul (msk.desc, x, P.G₀.encode msk.desc (P.G₀.generator msk.desc)) ≠
                P.G₀.encode msk.desc 0 := by
            rw [P.G₀.smul_encode, (P.G₀.encode_injective msk.desc).ne_iff]
            exact smul_ne_zero (fun h0 => absurd
              (Nat.le_of_dvd hx0 ((ZMod.natCast_eq_zero_iff x _).mp h0)) (Nat.not_le.mpr hxlt))
              (P.G₀.generator_ne_zero msk.desc)
          exact ⟨_, rfl,
            hneZ _ (Nat.pos_of_ne_zero hcond.2) (Nat.mod_lt _ (P.G₀.prime_order msk.desc).pos),
            hneZ _ hr'.1 hr'.2⟩
      · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hw
        exact absurd hw hne
  · simp only [bbgWordEncrypt, ProbComp.eval_map, PMF.mem_support_map_iff] at hct
    obtain ⟨s, hs, hct⟩ := hct
    have hs' := P.G₀.mem_support_sampleNonzeroExp n mpk.desc hs
    have : Fact (P.G₀.order mpk.desc).Prime := ⟨P.G₀.prime_order mpk.desc⟩
    dsimp only [bbgWordEncryptDet] at hct
    split_ifs at hct with hcond hhash
    obtain ⟨rfl⟩ := Option.some.inj hct
    have hc0 : P.G₁.toFamily.smul (mpk.desc, s, P.G₁.encode mpk.desc (P.G₁.generator mpk.desc)) ≠
        P.G₁.encode mpk.desc 0 := by
      dsimp only [PrimeOrderGroupFamily.Companion.toFamily]
      rw [P.G₁.smul_encode, (P.G₁.encode_injective mpk.desc).ne_iff]
      exact smul_ne_zero (fun h0 => absurd
        (Nat.le_of_dvd hs'.1 ((ZMod.natCast_eq_zero_iff s _).mp h0)) (Nat.not_le.mpr hs'.2))
        (P.G₁.generator_ne_zero mpk.desc)
    exact ⟨hc0, fun h => hc0 (congrArg BBGWordCT.c₀ h)⟩

/-- Regression 7: `bbgWordSecretKey` enforces depth bounds, nonzero master/randomness exponents
(rejecting over-depth `[1, id₂]` at depth 1, `r = 0`, `α = 0`, and `hs = [1, 0]`), and
non-vanishing identity hash (`idSum = 0`) and primary key exponent (`a₀Exp = 0`) on valid `d11`
inputs; `bbgWordDecrypt` universally rejects all four identity-element inputs across every
`BiDecodablePairingGroupFamily`. -/
example (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (α β δ h₀ r id₂ : ℕ)
    (sk : BBGWordSK) (ct : BBGWordCT) (m : List Bool) :
    let P0 := P.toPairingGroupFamily
    let mskZeroHash : BBGWordMSK primePairing := ⟨d11, 2, 5, 8, [3]⟩
    let mskZeroA0 : BBGWordMSK primePairing := ⟨d11, 2, 5, 1, [3]⟩
    bbgWordSecretKey P0 ⟨d, α, β, δ, [h₀]⟩ [1, id₂] r = none ∧
      bbgWordSecretKey P0 ⟨d, α, β, δ, [h₀]⟩ [1] 0 = none ∧
      bbgWordSecretKey P0 ⟨d, 0, β, δ, [h₀]⟩ [1] r = none ∧
      bbgWordSecretKey P0 ⟨d, α, β, δ, [1, 0]⟩ [1, 1] r = none ∧
      bbgValidMSK primePairing mskZeroHash = true ∧
      bbgValidIDNat (primePairing.G₀.order d11) 1 [1] = true ∧
      bbgWordSecretKey primePairing mskZeroHash [1] 1 = none ∧
      bbgValidMSK primePairing mskZeroA0 = true ∧
      (1 + PrimeOrderGroupFamily.dotProductNat (primePairing.G₀.order d11) [1] [3]) %
        primePairing.G₀.order d11 ≠ 0 ∧
      bbgWordSecretKey primePairing mskZeroA0 [1] 3 = none ∧
      bbgWordDecrypt P d ⟨P.G₀.encode d 0, sk.a₁, sk.bs⟩ ct = none ∧
      bbgWordDecrypt P d ⟨sk.a₀, P.G₀.encode d 0, sk.bs⟩ ct = none ∧
      bbgWordDecrypt P d sk ⟨P.G₁.encode d 0, ct.c₁, ct.c₂⟩ = none ∧
      bbgWordDecrypt P d sk ⟨ct.c₀, P.G₁.encode d 0, ct.c₂⟩ = none ∧
      bbgWordDecrypt P d sk ⟨P.G₁.encode d 0, P.G₁.encode d 0, m⟩ = none := by
  refine ⟨
    bbgWordSecretKey_eq_none_of_invalid P.toPairingGroupFamily ⟨d, α, β, δ, [h₀]⟩ [1, id₂] r
      (Or.inr (Or.inl (by simp))),
    bbgWordSecretKey_eq_none_of_invalid P.toPairingGroupFamily ⟨d, α, β, δ, [h₀]⟩ [1] 0
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    bbgWordSecretKey_eq_none_of_invalid P.toPairingGroupFamily ⟨d, 0, β, δ, [h₀]⟩ [1] r
      (Or.inl (by simp [bbgValidMSK])),
    bbgWordSecretKey_eq_none_of_invalid P.toPairingGroupFamily ⟨d, α, β, δ, [1, 0]⟩ [1, 1] r
      (Or.inl (by simp [bbgValidMSK])),
    (bbgValidMSK_eq_true_iff _).mpr ⟨by decide, by decide, by decide, by decide⟩,
    bbgValidIDNat_eq_true_iff.mpr ⟨by decide, by decide⟩,
    bbgWordSecretKey_eq_none_of_invalid primePairing ⟨d11, 2, 5, 8, [3]⟩ [1] 1
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))),
    (bbgValidMSK_eq_true_iff _).mpr ⟨by decide, by decide, by decide, by decide⟩,
    by decide,
    bbgWordSecretKey_eq_none_of_invalid primePairing ⟨d11, 2, 5, 1, [3]⟩ [1] 3
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))),
    bbgWordDecrypt_eq_none_of_invalid P d _ ct (Or.inr (Or.inl rfl)),
    bbgWordDecrypt_eq_none_of_invalid P d _ ct (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    bbgWordDecrypt_eq_none_of_invalid P d sk _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
    bbgWordDecrypt_eq_none_of_invalid P d sk _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))),
    bbgWordDecrypt_eq_none_of_invalid P d sk _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩

example : bbgConcreteSlack 2 1 1 (1 / 100) 6 < 1 := by
  norm_num [bbgConcreteSlack]

example : bbgChooseInputLen 2 4 8 3 5 < 250 ∧ bbgGuessInputLen 8 10 5 < 100 := by
  decide

example (bit : Bool) :
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, BGWBroadcastEnc.WithinBDHEControl primePairing n B
        (bbgWordSelectiveToBDHE primePairing primeIsElemT wordQueryAdv bit) :=
  exists_withinBDHEControl_bbgWordSelectiveToBDHE primePairing computableInPolyTime_primeIsElem
    wordQueryAdv_isPPT bit

example :
    ¬ BBGWordSelectiveSecure primePairing (fun _ => 2) (fun _ => pure d11) primeIsElemT := by
  have hm0 : primeIsElemT (d11, primePairing.GT.encode d11 0) = true := by
    simp only [primeIsElemT, primePairing, primeFields, primeDecode, d11]
    decide
  have hm1 : primeIsElemT (d11, primePairing.GT.encode d11 (primePairing.GT.generator d11)) =
      true := by
    simp only [primeIsElemT, primePairing, primeFields, primeDecode, d11]
    decide
  exact not_bbgWordSelective_const primePairing (fun _ => 2) (fun _ => pure d11) primeIsElemT d11
    (Filter.Eventually.of_forall fun _ => by simp [ProbComp.eval_pure]).frequently hm0 hm1

private def unsoundGTAdd : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) =>
    if y == [false] then [false]
    else if y == [true, false] then [true]
    else primeAdd (p, x, y)

private lemma primeEncode_ne_nonCanonical {p : PrimeDesc} (y : ZMod p.val) :
    primeFields.encode p y ≠ [false] ∧ primeFields.encode p y ≠ [true, false] := by
  constructor <;> intro h <;>
    have hval := congrArg ofBits h <;>
    simp only [ofBits_bits] at hval <;>
    dsimp only [primeFields] at h hval <;>
    rw [hval] at h <;>
    exact absurd h (by decide)

private abbrev unsoundAddGT : primeFields.Companion :=
  { primeFields.self with
    add := unsoundGTAdd
    add_encode := fun p x y => by
      have ⟨hne0, hne1⟩ := primeEncode_ne_nonCanonical y
      have hb0 : (primeFields.encode p y == [false]) = false := beq_eq_false_iff_ne.mpr hne0
      have hb1 : (primeFields.encode p y == [true, false]) = false := beq_eq_false_iff_ne.mpr hne1
      simpa [unsoundGTAdd, hb0, hb1] using primeFields.add_encode p x y
    computableInPolyTime_add := by
      have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
      have hy : ComputableInPolyTime (fun q : PrimeDesc × List Bool × List Bool => q.2.2)
          (encDescBitsPair encPrime) encBits := hp.snd'.snd'
      have hprime : ComputableInPolyTime (fun q => primeAdd (q.1, q.2.1, q.2.2))
          (encDescBitsPair encPrime) encBits := primeFields.computableInPolyTime_add
      exact (hy.beq (.const [false])).ite (.const [false])
        ((hy.beq (.const [true, false])).ite (.const [true]) hprime) }

private abbrev unsoundAddPairing : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator primeFields primeFields.self unsoundAddGT
    (fun _ u v => u * v) (fun _ α β => by simp [primeFields, PrimeOrderGroupFamily.self])
    primePairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp only [primePairEncoded, primeFields, PrimeOrderGroupFamily.self, ofBits_bits,
        ZMod.val_mul])
    primePairing.computableInPolyTime_pairEncoded

example :
    let isElemT : PrimeDesc × List Bool → Bool :=
      fun (_, w) => (w == [false]) || (w == [true, false])
    ¬ BBGWordSelectiveSecure unsoundAddPairing (fun _ => 2) (fun _ => pure d11) isElemT := by
  intro isElemT
  exact not_bbgWordSelective_of_unsoundElem unsoundAddPairing (fun _ => 2) (fun _ => pure d11)
    isElemT (.const d11) (.const [false]) (.const [true, false])
    ((ComputableInPolyTime.id'.snd').beq (.const [true]))
    (Filter.Eventually.of_forall fun _ =>
      ⟨fun d hd => by
        simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
        exact hd.symm,
       fun _ _ => by simp [isElemT],
       fun _ _ z => by simp [unsoundGTAdd],
       fun _ _ z => by simp [unsoundGTAdd]⟩).frequently

example (n : ℕ) (hn : 1 ≤ id n) :
    Game.advantage
      (ProbComp.eval (bbgWordSelectiveExperiment primePairing id (fun _ => pure d11)
        primeIsElemT (bbgFixedDescAdversary primePairing d11) false n))
      (ProbComp.eval (bbgWordSelectiveExperiment primePairing id (fun _ => pure d11)
        primeIsElemT (bbgFixedDescAdversary primePairing d11) true n)) ≤
      Game.advantage
          (BGWBroadcastEnc.bdheRealGame primePairing id (fun _ => PMF.pure d11)
            (bbgWordSelectiveToBDHE primePairing primeIsElemT
              (bbgFixedDescAdversary primePairing d11) false) n)
          (BGWBroadcastEnc.bdheRandomGame primePairing id (fun _ => PMF.pure d11)
            (bbgWordSelectiveToBDHE primePairing primeIsElemT
              (bbgFixedDescAdversary primePairing d11) false) n) +
        Game.advantage
          (BGWBroadcastEnc.bdheRealGame primePairing id (fun _ => PMF.pure d11)
            (bbgWordSelectiveToBDHE primePairing primeIsElemT
              (bbgFixedDescAdversary primePairing d11) true) n)
          (BGWBroadcastEnc.bdheRandomGame primePairing id (fun _ => PMF.pure d11)
            (bbgWordSelectiveToBDHE primePairing primeIsElemT
              (bbgFixedDescAdversary primePairing d11) true) n) +
        bbgConcreteSlack (id n) 0 0
          (∑' d, ProbComp.eval (pure d11) d * (primePairing.G₀.order d : ℝ≥0∞)⁻¹).toNNReal n :=
  advantage_bbgWordHIBE_le_of_queryBounds primePairing primeIsElemT_sound
    (bbgFixedDescAdversary primePairing d11) n 0 0 hn
    (fun _ _ _ _ _ => (isQueryBounded_bbgFixedDescAdversary primePairing d11 n _ _ []).1)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      (isQueryBounded_bbgFixedDescAdversary primePairing d11 n _ [] _).2)

end CslibFrontierTests.Crypto.BBGHIBE

end BBGHIBESection

/-! ## BonehFranklinIBE -/

section BonehFranklinIBESection

namespace CslibFrontierTests.Crypto.BonehFranklinIBE

open Cslib.Crypto.BonehFranklinIBE

/-- Nondegenerate `ZMod 7` pairing parameters with `g₁ = 3` and multiplication pairing. -/
private def bf7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  ⟨3, LinearMap.mul (ZMod 7) (ZMod 7)⟩

/-- Degenerate `ZMod 7` pairing parameters with `pair = 0`. -/
private def bfZero7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  ⟨3, 0⟩

/-- Injective mask function `H7 z = z + 2` on `ZMod 7`. -/
private def H7 (z : ZMod 7) : ZMod 7 :=
  z + 2

/-- Sample `BasicIdent` ciphertext for `s = 2`, `qid = 4`, `r = 5`, `m = 3`. -/
private def ct7 : Ciphertext (ZMod 7) (ZMod 7) :=
  bf7.encrypt H7 (bf7.mpk 2) 4 5 3

/-- Executable completeness, `Ciphertext` decidable equality, pairing check, and key
uniqueness over `ZMod 7`. -/
example :
    bf7.mpk 2 = 6 ∧
      extractKey (2 : ZMod 7) (4 : ZMod 7) = 1 ∧
      ct7 ≠ ⟨ct7.u, ct7.v + 1⟩ ∧
      (∀ r m : ZMod 7,
        bf7.decrypt H7 (extractKey (2 : ZMod 7) 4)
          (bf7.encrypt H7 (bf7.mpk 2) 4 r m) = m) ∧
      bf7.pair bf7.g₁ (extractKey (2 : ZMod 7) 4) = bf7.pair (bf7.mpk 2) 4 ∧
      (∀ sk : ZMod 7,
        bf7.pair bf7.g₁ sk = bf7.pair (bf7.mpk 2) 4 →
          sk = extractKey (2 : ZMod 7) 4) := by
  decide

/-- Executable wrong-identity, wrong-master-secret, general mismatched-key, and tampered-`u`
decryption failures, plus ephemeral `ct.u` surjectivity over `ZMod 7`. -/
example :
    bf7.decrypt H7 (extractKey (2 : ZMod 7) 5) ct7 ≠ 3 ∧
      bf7.decrypt H7 (extractKey (3 : ZMod 7) 4) ct7 ≠ 3 ∧
      (∀ sk : ZMod 7,
        bf7.pair bf7.g₁ sk ≠ bf7.pair (bf7.mpk 2) 4 → bf7.decrypt H7 sk ct7 ≠ 3) ∧
      bf7.decrypt H7 (extractKey (2 : ZMod 7) 4) ⟨ct7.u + 1, ct7.v⟩ ≠ 3 ∧
      Finset.univ.image (fun r : ZMod 7 => (bf7.encrypt H7 (bf7.mpk 2) 4 r 3).u) =
        Finset.univ := by
  decide

/-- Zero-randomness boundary: `r = 0` collapses `ct.u` to `0`, so every `sk` recovers `m`. -/
example :
    (bf7.encrypt H7 (bf7.mpk 2) 4 0 3).u = 0 ∧
      (∀ sk : ZMod 7, bf7.decrypt H7 sk (bf7.encrypt H7 (bf7.mpk 2) 4 0 3) = 3) := by
  decide

/-- Degenerate `pair = 0` boundary: nondegeneracy and key uniqueness fail, and a wrong-identity
key decrypts `bfZero7` ciphertexts. -/
example :
    (∃ y : ZMod 7, bfZero7.pair bfZero7.g₁ y = 0 ∧ y ≠ 0) ∧
      (∀ sk : ZMod 7, bfZero7.pair bfZero7.g₁ sk = bfZero7.pair (bfZero7.mpk 2) 4) ∧
      (extractKey (2 : ZMod 7) (5 : ZMod 7) ≠ extractKey (2 : ZMod 7) 4) ∧
      bfZero7.decrypt H7 (extractKey (2 : ZMod 7) 5)
          (bfZero7.encrypt H7 (bfZero7.mpk 2) 4 5 3) =
        3 := by
  decide

end CslibFrontierTests.Crypto.BonehFranklinIBE

end BonehFranklinIBESection
