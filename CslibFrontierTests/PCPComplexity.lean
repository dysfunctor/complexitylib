/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.MIP.SumcheckVerifier.Tableau
import CslibFrontier.Computability.Complexity.Classes.PCP.Adaptive
import CslibFrontier.Computability.Complexity.Classes.PCP.Robustness
import CslibFrontier.Computability.Complexity.Classes.PCP.ZeroRandomness
import CslibFrontier.Computability.Complexity.Classes.SharpP.Probability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Walk
import CslibFrontier.Probability.BitString.List.All
import CslibFrontier.Tactic.PolyTime

/-!
# PCP complexity, robustness, and proof-word tests

Concrete verifiers and boundary checks for sparse proof tables, soundness amplification,
imperfect completeness, zero-randomness deciders, repetition probabilities, and static sumcheck
proof words.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PCPComplexity

open Cslib Cslib.BitString Cslib.Complexity Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal

/-! ### Sparse proof tables and PCP(log, 1) ⊆ NP -/

private def requireBit : PCPVerifier (Bool × ℕ) where
  coins := fun _ => 1
  queries := fun p => [p.1.2, p.1.2]
  verdict := fun p => p.input.1 && p.answers.getD 0 false && p.answers.getD 1 false

private theorem requireBit_polyTime : requireBit.PolyTime (encProd encBool encNat) := by
  constructor <;> unfold requireBit <;> fun_prop

private theorem requireBit_coins (a : Bool × ℕ) :
    requireBit.coins a ≤ 1 * (Nat.log 2 (encProd encBool encNat a).length + 1) := by
  simp only [requireBit, one_mul]
  lia

-- Large binary addresses produce four table entries, never an address-sized certificate.
example : requireBit.queryTable (true, 2 ^ 100) = [2 ^ 100, 2 ^ 100, 2 ^ 100, 2 ^ 100] := by
  decide

example : requireBit.tableVerifier ((true, 2 ^ 100), [true]) = true := by decide

-- Every duplicate consults the first occurrence; later contradictory bits are ignored.
example : requireBit.tableVerifier ((true, 2 ^ 100), [true, false, false, false]) = true := by
  decide

example : requireBit.tableVerifier ((true, 2 ^ 100), [false, true, true, true]) = false := by
  decide

example : requireBit.tableVerifier ((true, 2 ^ 100), []) = false := by decide

example : requireBit.tableVerifier ((false, 2 ^ 100), [true, true, true, true]) = false := by
  decide

-- An honest queried-bit table can be padded to an exact certificate length.
example :
    let table := PCPVerifier.answers [false, true] (requireBit.queryTable (true, 1)) ++
      List.replicate 7 false
    table.length = 11 ∧ requireBit.tableVerifier ((true, 1), table) = true := by
  decide

example : ComputableInPolyTime (fun p : (Bool × ℕ) × List Bool =>
      let input := p.1
      requireBit.tableVerifier (input, p.2))
    (encProd (encProd encBool encNat) encBits) encBool := by
  have h := PCPVerifier.isPolyTime_tableVerifier requireBit_polyTime requireBit_coins
  polytime

-- The table is the restriction of an actual finite PCP proof even for enormous addresses.
example : ∃ proof, ∀ word, word.length = 1 → requireBit.accepts (true, 2 ^ 100) proof word = true :=
  PCPVerifier.tableVerifier_sound (V := requireBit) _ [true] (by decide)

private theorem requireBit_isPCPVerifier :
    IsPCPVerifier (encProd encBool encNat) (fun n => Nat.log 2 n + 1) (fun _ => 2)
      requireBit {a | a.1 = true} where
  coins_le := by simpa only [one_mul] using requireBit_coins
  length_queries_le a word _ := by simp [requireBit]
  complete := by
    rintro ⟨bit, address⟩ hbit
    refine ⟨List.replicate (address + 1) true, fun word _ => ?_⟩
    simp only [Set.mem_ofPred_eq] at hbit
    simp [PCPVerifier.accepts, PCPVerifier.answers, requireBit, hbit]
  sound := by
    rintro ⟨bit, address⟩ hbit proof
    have hb : bit = false := Bool.eq_false_iff.mpr hbit
    subst bit
    change 2 * (Finset.univ.filter fun _ : Fin 1 → Bool => false = true).card ≤ 2 ^ 1
    decide

-- Both accepted and rejected instances occur, so the verifier hypotheses are nonvacuous.
example : {a : Bool × ℕ | a.1 = true} ∈ NP (encProd encBool encNat) := by
  apply PCP_log_subset_NP (fun _ => 1)
  refine ⟨requireBit, 1, 2, requireBit_polyTime, ?_⟩
  simpa only [one_mul, mul_one] using requireBit_isPCPVerifier

private def conflictingCoins : PCPVerifier ℕ where
  coins := fun _ => 1
  queries := fun p => [p.1]
  verdict := fun p => p.answers.getD 0 false == p.random.getD 0 false

-- Across different random words a shared address cannot receive two answers.
example : conflictingCoins.tableVerifier (2 ^ 100, [false, true]) = false ∧
    conflictingCoins.tableVerifier (2 ^ 100, [true, false]) = false := by decide

private def noQueries : PCPVerifier Unit where
  coins := fun _ => 0
  queries := fun _ => []
  verdict := fun _ => true

example : noQueries.queryTable () = [] ∧ noQueries.tableVerifier ((), []) = true := by decide

example (enc : Unit ↪ List Bool) : ComputableInPolyTime noQueries.tableVerifier
    (encProd enc encBits) encBool := by
  apply PCPVerifier.isPolyTime_tableVerifier (c := 0)
  · constructor <;> unfold noQueries <;> fun_prop
  · simp [noQueries]

-- The bounded decoder saturates on arbitrary noncanonical binary words as well.
example : BitString.boundedBinaryValue 0 [true, false, true] = 0 ∧
    BitString.boundedBinaryValue 5 [false, false, true, true, false] = 5 := by decide

example : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary := by
  apply ComputableInPolyTime.binary_to_unary_bounded (bound := fun n => n + 2)
  · exact ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  · fun_prop
  · intro n
    lia

-- Arbitrary binary-to-unary expansion is deliberately unavailable.
example : True := by
  fail_if_success
    have : ComputableInPolyTime (fun n : ℕ => n) encNat encUnary := by fun_prop
  trivial

-- A randomness bound alone does not provide the verifier's computation certificates.
example {α : Type} (enc : α ↪ List Bool) (V : PCPVerifier α) (c : ℕ)
    (_hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1)) : True := by
  fail_if_success
    have : ComputableInPolyTime V.tableVerifier (encProd enc encBits) encBool := by fun_prop
  trivial

private def superPolyCoins : PCPVerifier ℕ where
  coins n := (n + 2) ^ (n + 1)
  queries _ := []
  verdict _ := true

-- Unary `coins` in `PCPVerifier.PolyTime` prevents superpolynomial coin counts.
example : ¬ superPolyCoins.PolyTime encUnary := by
  intro hV
  obtain ⟨c, d, hle⟩ := hV.exists_coins_le_poly
  have h := hle (c + d + 1)
  simp only [superPolyCoins, encUnary_apply, List.length_replicate] at h
  have hc : c < (c + d + 3) ^ (c + 2) :=
    c.lt_two_pow_self.trans_le <| (Nat.pow_le_pow_right (by omega) (by omega : c ≤ c + 2)).trans
      (Nat.pow_le_pow_left (by omega) _)
  have hd : (c + d + 2) ^ d ≤ (c + d + 3) ^ d := Nat.pow_le_pow_left (by omega) d
  have hlt : c * (c + d + 2) ^ d < (c + d + 3) ^ (c + 2) * (c + d + 3) ^ d :=
    Nat.mul_lt_mul_of_lt_of_le hc hd (by positivity)
  rw [← pow_add, show c + 2 + d = c + d + 1 + 1 by omega] at hlt
  exact hlt.not_ge h

/-! ### PCP robustness, imperfect completeness, and zero-randomness deciders -/

private def halfSoundVerifier : PCPVerifier Bool where
  coins _ := 1
  queries p := if p.2.getD 0 false then [0, 1] else [0]
  verdict p :=
    if p.random.getD 0 false then
      p.answers.getD 0 false && p.answers.getD 1 false
    else
      p.input && p.answers.getD 0 false

-- Variable-length per-round query lists are resolved consistently via first-occurrence lookup.
example : halfSoundVerifier.repeatQueries 2 (false, [false, true]) = [0, 0, 1] ∧
    (halfSoundVerifier.repeatAll 2).accepts false [true, true] [false, true] = false ∧
    (halfSoundVerifier.repeatAll 2).accepts false [true, true] [true, true] = true ∧
    (halfSoundVerifier.repeatAll 2).accepts true [true, true] [false, true] = true ∧
    halfSoundVerifier.acceptCount false [true, true] = 1 ∧
    (halfSoundVerifier.repeatAll 3).acceptCount false [true, true] = 1 := by decide

example : (halfSoundVerifier.repeatAll 3).acceptProb false [true, true] = 1 / 8 := by
  rw [halfSoundVerifier.acceptProb_repeatAll 3 false [true, true], PCPVerifier.acceptProb]
  have hcnt : halfSoundVerifier.acceptCount false [true, true] = 1 := by decide
  rw [hcnt]
  simp only [halfSoundVerifier, Nat.cast_one]
  norm_num

example : halfSoundVerifier.tableAcceptCount (false, [true, true, true]) = 1 ∧
    halfSoundVerifier.majorityTableVerifier (false, [true, true, true]) = false ∧
    halfSoundVerifier.tableAcceptCount (true, [true, true, true]) = 2 ∧
    halfSoundVerifier.majorityTableVerifier (true, [true, true, true]) = true := by decide

private def threeQuarterVerifier : PCPVerifier Bool where
  coins _ := 2
  queries _ := [0]
  verdict p :=
    if p.input then
      !(p.random.getD 0 false && p.random.getD 1 false) && p.answers.getD 0 false
    else
      !p.random.getD 0 false

private theorem threeQuarterVerifier_polyTime : threeQuarterVerifier.PolyTime encBool := by
  constructor <;> unfold threeQuarterVerifier <;> fun_prop

private theorem threeQuarterVerifier_isPCPVerifierWith :
    IsPCPVerifierWith encBool (3 / 4) (1 / 2)
      (fun n => 2 * (Nat.log 2 n + 1)) (fun _ => 1 * 1)
      threeQuarterVerifier {a : Bool | a = true} where
  coins_le a := by
    simp only [threeQuarterVerifier]
    omega
  length_queries_le a _ _ := by simp [threeQuarterVerifier]
  complete a ha := by
    subst ha
    refine ⟨[true], ?_⟩
    rw [PCPVerifier.acceptProb]
    have hcnt : threeQuarterVerifier.acceptCount true [true] = 3 := by decide
    rw [hcnt]
    simp only [threeQuarterVerifier, Nat.cast_ofNat]
    norm_num
  sound a ha π := by
    have hfalse : a = false := Bool.eq_false_iff.mpr ha
    subst hfalse
    rw [PCPVerifier.acceptProb]
    have hcnt : threeQuarterVerifier.acceptCount false π = 2 :=
      show threeQuarterVerifier.acceptCount false [] = 2 by decide
    rw [hcnt]
    simp only [threeQuarterVerifier, Nat.cast_ofNat]
    norm_num

example : {a : Bool | a = true} ∈ NP encBool :=
  PCPWith_log_subset_NP (c := 3 / 4) (by norm_num) (fun _ => 1)
    ⟨threeQuarterVerifier, 2, 1, threeQuarterVerifier_polyTime,
      threeQuarterVerifier_isPCPVerifierWith⟩

private def contradictoryZeroVerifier : PCPVerifier Bool where
  coins _ := 0
  queries _ := [0, 0]
  verdict p := !p.answers.getD 0 false && p.answers.getD 1 false

example : contradictoryZeroVerifier.exhaustiveTableDecider true = false := by decide

example : ∀ π : List Bool, contradictoryZeroVerifier.accepts true π [] = false := by
  intro π
  simp [PCPVerifier.accepts, PCPVerifier.answers, contradictoryZeroVerifier]

/-! ### Repetition probabilities and counted-verifier bridge -/

-- Empty repetition accepts; zero-width rows retain every block.
example (width : ℕ) :
    ((uniformList (0 * width)).map
      (fun word => (List.range 0).all fun i => (fun _ => false) (listRow width i word)))
      true = 1 := by
  rw [uniformList_all_listRow_true 0 width (fun _ => false)]
  simp

example : ((uniformList (3 * 0)).map
    (fun word => (List.range 3).all fun i => (listRow 0 i word).isEmpty)) true = 1 ∧
    ((uniformList (3 * 0)).map
      (fun word => (List.range 3).all fun i => (fun _ => false) (listRow 0 i word)))
      true = 0 := by
  rw [uniformList_all_listRow_true 3 0 List.isEmpty,
    uniformList_all_listRow_true 3 0 (fun _ => false)]
  simp

private def firstBit (p : Unit × List Bool) : Bool := p.2.headD false

private theorem firstBit_count : acceptCount firstBit () 1 = 1 := by decide

example : (((uniformList (3 * 1)).map
    (fun word => (List.range 3).all fun i => (listRow 1 i word).headD false)) true).toReal =
      1 / 8 := by
  rw [uniformList_all_listRow_true 3 1 (fun word => word.headD false), ENNReal.toReal_pow]
  change (((uniformList 1).map (fun word => firstBit ((), word))) true).toReal ^ 3 = _
  rw [uniformList_acceptCount_toReal, firstBit_count]
  norm_num

private def parityTwo (p : Unit × List Bool) : Bool :=
  p.2.getD 0 false ^^ p.2.getD 1 false

private theorem parityTwo_count : acceptCount parityTwo () 2 = 2 := by decide

example : (((uniformList (4 * 2)).map
    (fun word => (List.range 4).all fun i => parityTwo ((), listRow 2 i word))) true).toReal =
      1 / 16 := by
  rw [uniformList_all_listRow_true 4 2 (fun word => parityTwo ((), word)),
    ENNReal.toReal_pow, uniformList_acceptCount_toReal, parityTwo_count]
  norm_num

/-! ### Static proof words and sumcheck transcripts -/

private def staticProof (q : List Bool) : Bool := q == encProd encBits encNat ([], 1)

example :
    (Prover.ofProof staticProof).run (ProofWord.readValue [] 3) () = PMF.pure (2, ()) ∧
    (Prover.ofProof staticProof).run (ProofWord.readValue [false] 3) () = PMF.pure (0, ()) ∧
    (Prover.ofProof staticProof).run (ProofWord.readValue [] 0) () = PMF.pure (0, ()) := by
  simp only [ProofWord.run_readValue, show ProofWord.value staticProof [] 3 = 2 by decide,
    show ProofWord.value staticProof [false] 3 = 0 by decide,
    show ProofWord.value staticProof [] 0 = 0 by decide, and_self]

example : MIP.SumcheckProof.coefficientKey ⟨[1], [2], 0⟩ ≠
    MIP.SumcheckProof.coefficientKey ⟨[1, 2], [], 0⟩ := by decide

example : MIP.SumcheckProof.rowPolynomial (fun _ => true) 5 [] [] 0 3 =
    Polynomial.C (2 : ZMod 5) := by
  change Polynomial.ofCoeffList ([((7 : ℕ) : ZMod 5)]) = _
  simp [Polynomial.ofCoeffList_cons, show (7 : ZMod 5) = 2 by decide]

example :
    (Prover.ofProof (fun _ => true)).run
        (MIP.SumcheckProof.advance 5 [] 0 3 1 ⟨[], 4, true⟩) () =
      PMF.pure (⟨[1], 2, true⟩, ()) ∧
    (Prover.ofProof (fun _ => true)).run
        (MIP.SumcheckProof.advance 5 [] 0 3 1 ⟨[], 3, true⟩) () =
      PMF.pure (⟨[1], 2, false⟩, ()) := by
  simp only [MIP.SumcheckProof.run_advance]
  exact ⟨rfl, rfl⟩

private def prefixBit (q : List Bool) : Bool :=
  q == encProd encBits encNat (MIP.SumcheckProof.coefficientKey ⟨[], [1], 0⟩, 0)

example :
    (Prover.ofProof prefixBit).run (MIP.SumcheckProof.verifyRounds 5 [] 0 1 [0, 1]) () =
      PMF.pure (⟨[0, 1], 0, true⟩, ()) ∧
    (Prover.ofProof prefixBit).run (MIP.SumcheckProof.verifyRounds 5 [] 0 1 [1, 0]) () =
      PMF.pure (⟨[1, 0], 1, false⟩, ()) := by
  simp only [MIP.SumcheckProof.run_verifyRounds]
  exact ⟨rfl, rfl⟩

/-! ### Killed-walk edge-label encoding layout -/

-- `encKilledLabel` reproduces the pre-migration right-nested `encProd` tuple layout verbatim.
example {V D : Type} {T q : ℕ} (vertex : V ↪ List Bool) (label : D ↪ List Bool)
    (signal : Fin q ↪ List Bool) (v : V) (lbl : KilledLabel D T q) :
    encProd vertex (encKilledLabel label signal) (v, lbl) =
      encProd vertex (encProd (encPi label) (encPi signal)) (v, lbl.labels, lbl.signals) :=
  rfl

/-! ### Verdict inputs, universe polymorphism, and adaptive PCP public API -/

-- Encoded words unchanged: `encPCPVerdictInput` reproduces the former left-nested tuple layout.
example {α : Type} (enc : α ↪ List Bool) (x : PCPVerdictInput α) :
    encPCPVerdictInput enc x =
      encProd (encProd enc encBits) encBits ((x.input, x.random), x.answers) :=
  rfl

-- `PCPVerdictInput`, `PCPVerifier`, `IsPCPVerifier`, `AdaptivePCPVerifier`, and
-- `IsAdaptivePCPVerifier` are universe polymorphic in `α : Type*`.
example : ∃ (V : PCPVerifier (ULift.{1} Bool)),
    IsPCPVerifier (Function.Embedding.trans ⟨ULift.down, ULift.down_injective⟩ encBool)
      (fun _ => 0) (fun _ => 0) V {x | x.down = true} ∧
    IsAdaptivePCPVerifier (Function.Embedding.trans ⟨ULift.down, ULift.down_injective⟩ encBool)
      (fun _ => 0) (fun _ => 0) V.toAdaptive {x | x.down = true} := by
  refine ⟨⟨fun _ => 0, fun _ => [], fun x => x.input.down⟩, ?_⟩
  have h : IsPCPVerifier (Function.Embedding.trans ⟨ULift.down, ULift.down_injective⟩ encBool)
      (fun _ => 0) (fun _ => 0) ⟨fun _ => 0, fun _ => [], fun x => x.input.down⟩
      {x | x.down = true} := by
    refine ⟨fun _ => le_rfl, fun _ _ _ => le_rfl, fun a ha => ⟨[], fun _ _ => ha⟩, ?_⟩
    intro a ha π
    have hf : a.down = false := Bool.eq_false_iff.mpr ha
    rw [PCPVerifier.acceptCount_of_coins_eq_zero rfl]
    simp [PCPVerifier.accepts, hf]
  exact ⟨h, h.toAdaptive⟩

-- Downstream client exercising the opaque `AdaptivePCPVerifier` public API (`PolyTime`,
-- `acceptCount_eq`, `toNonAdaptive`, `toOracleComp`) on an input-reading verifier.
private def adaptiveInputVerifier : AdaptivePCPVerifier Bool where
  coins _ := 0
  queryLimit _ := 2
  nextQuery x :=
    if x.answers.length = 0 then some 0
    else if x.answers.length = 1 && x.answers.getD 0 false then some 1
    else none
  verdict x := x.input && x.answers.getD 0 false && x.answers.getD 1 false

example :
    IsOraclePPTOn encBool encBool adaptiveInputVerifier.toOracleComp ∧
    ((adaptiveInputVerifier.toNonAdaptive adaptiveInputVerifier.queryLimit).queries
      (true, [])).length ≤ 3 ∧
    (adaptiveInputVerifier.toNonAdaptive adaptiveInputVerifier.queryLimit).accepts true
      [true, true] [] = adaptiveInputVerifier.accepts true [true, true] [] ∧
    adaptiveInputVerifier.acceptCount true [true, true] = 1 ∧
    acceptProb (adaptiveInputVerifier.toOracleComp true)
      (Prover.ofProof fun w => decide (w = encNat 0 ∨ w = encNat 1)) =
        (adaptiveInputVerifier.acceptCount true [true, true] : ℝ≥0∞) / 2 ^ 0 := by
  have hPT : adaptiveInputVerifier.PolyTime encBool := by
    constructor <;> unfold adaptiveInputVerifier <;> polytime
  refine ⟨hPT.isOraclePPTOn_toOracleComp,
    (adaptiveInputVerifier.length_queries_toNonAdaptive_le _ _).trans (by decide), ?_, ?_, ?_⟩
  · exact adaptiveInputVerifier.accepts_toNonAdaptive_queryLimit true [true, true] []
  · rw [AdaptivePCPVerifier.acceptCount_eq]
    rw [show adaptiveInputVerifier.coins true = 0 from rfl, Cslib.Complexity.acceptCount_zero]
    simp [AdaptivePCPVerifier.accepts_eq, AdaptivePCPVerifier.answers_eq,
      AdaptivePCPVerifier.runAnswers_succ, adaptiveInputVerifier]
  · refine adaptiveInputVerifier.acceptProb_toOracleComp true [true, true] _ fun pos => ?_
    simp only [encNat.injective.eq_iff]
    rcases pos with _ | _ | pos <;> simp

-- Super-constant `O(log n)`-query adaptive verifier with 1 coin, exercising `depth = 0` (`n = 0`),
-- dynamic query-tree depth, adaptive branching, tight `1/2` soundness, and polynomial-time
-- non-adaptive simulation (#17502).
private def logAdaptiveVerifier : AdaptivePCPVerifier (List Bool) where
  coins _ := 1
  queryLimit p := Nat.log 2 p.1.length
  nextQuery x :=
    if x.answers.getD 0 false then some (x.answers.length + 1) else some x.answers.length
  verdict x := (x.input.getD 0 false || x.random.getD 0 false) && x.answers.all id

private theorem polyTime_logAdaptiveVerifier : logAdaptiveVerifier.PolyTime encBits := by
  refine ⟨by unfold logAdaptiveVerifier; polytime, by unfold logAdaptiveVerifier; polytime, ?_,
    by unfold logAdaptiveVerifier; polytime⟩
  unfold logAdaptiveVerifier
  have hlen : ComputableInPolyTime (fun x : PCPVerdictInput (List Bool) => x.answers.length)
      (encPCPVerdictInput encBits) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have hlen1 : ComputableInPolyTime (fun x : PCPVerdictInput (List Bool) => x.answers.length + 1)
      (encPCPVerdictInput encBits) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  polytime

example :
    (logAdaptiveVerifier.toNonAdaptive logAdaptiveVerifier.queryLimit).PolyTime encBits ∧
    ((logAdaptiveVerifier.toNonAdaptive logAdaptiveVerifier.queryLimit).queries
      ([], [false])).length = 0 ∧
    ((logAdaptiveVerifier.toNonAdaptive logAdaptiveVerifier.queryLimit).queries
      ([true, false], [false])).length ≤ 1 ∧
    ((logAdaptiveVerifier.toNonAdaptive logAdaptiveVerifier.queryLimit).queries
      (List.replicate 8 true, [false])).length ≤ 7 ∧
    (logAdaptiveVerifier.toNonAdaptive logAdaptiveVerifier.queryLimit).accepts
      (List.replicate 8 true) [false, true, true, true] [false] =
      logAdaptiveVerifier.accepts (List.replicate 8 true) [false, true, true, true] [false] ∧
    (logAdaptiveVerifier.toNonAdaptive logAdaptiveVerifier.queryLimit).acceptCount
      (List.replicate 8 true) [true, true, true, true, true] =
      logAdaptiveVerifier.acceptCount (List.replicate 8 true) [true, true, true, true, true] :=
  ⟨polyTime_logAdaptiveVerifier.toNonAdaptive_of_le_log (c := 1) (b := 0)
      polyTime_logAdaptiveVerifier.queryLimit fun p => by simp [logAdaptiveVerifier],
    Nat.eq_zero_of_le_zero <|
      (logAdaptiveVerifier.length_queries_toNonAdaptive_le _ _).trans (by decide),
    (logAdaptiveVerifier.length_queries_toNonAdaptive_le _ _).trans (by decide),
    (logAdaptiveVerifier.length_queries_toNonAdaptive_le _ _).trans (by decide),
    logAdaptiveVerifier.accepts_toNonAdaptive_queryLimit _ _ _,
    logAdaptiveVerifier.acceptCount_toNonAdaptive_queryLimit _ _⟩

-- Concrete non-vacuity client: `logAdaptiveVerifier` places `{w | w.getD 0 false = true}` in
-- `AdaptivePCP (fun _ => 1) (fun n => Nat.log 2 n) encBits` (with tight 1-coin soundness `≤ 1/2`),
-- and the pruned non-adaptive simulation transfers `IsAdaptivePCPVerifier` and `AdaptivePCP`
-- membership without requiring computability of `q`.
example :
    let A : Set (List Bool) := {w | w.getD 0 false = true}
    IsPCPVerifier encBits (fun _ => 1) (fun n => 2 ^ Nat.log 2 n - 1)
      (logAdaptiveVerifier.toNonAdaptive logAdaptiveVerifier.queryLimit) A ∧
    (∃ d : ℕ, A ∈ PCP (fun _ => 1) (fun n => 2 ^ (d * Nat.log 2 n) - 1) encBits) ∧
    (∃ k : ℕ, A ∈ PCP (fun _ => 1) (fun n => (n + 1) ^ k) encBits) := by
  have his : IsAdaptivePCPVerifier encBits (fun _ => 1) (fun n => Nat.log 2 n)
      logAdaptiveVerifier {w | w.getD 0 false = true} := by
    refine ⟨fun _ => le_rfl, fun a π ρ _ => by
        rw [AdaptivePCPVerifier.answers_eq]
        exact logAdaptiveVerifier.length_runAnswers_le a π ρ _,
      fun a ha => ?_, fun a ha π => ?_⟩
    · let π := List.replicate (Nat.log 2 a.length + 2) true
      refine ⟨π, fun ρ _ => ?_⟩
      have hall : ∀ k ≤ Nat.log 2 a.length,
          (logAdaptiveVerifier.runAnswers a π ρ k).all id = true := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [AdaptivePCPVerifier.runAnswers_succ]
          dsimp only
          split_ifs with hlen
          · set r := logAdaptiveVerifier.runAnswers a π ρ k
            change (match (if r.getD 0 false then some (r.length + 1) else some r.length) with
              | none => r | some pos => r ++ [π.getD pos false]).all id = true
            rw [hlen]
            split_ifs <;>
              simp [ih (by omega), π, List.getD_eq_getElem?_getD,
                show k < Nat.log 2 a.length + 2 by omega,
                show k + 1 < Nat.log 2 a.length + 2 by omega]
          · exact ih (by omega)
      rw [AdaptivePCPVerifier.accepts_eq, AdaptivePCPVerifier.answers_eq]
      change ((a.getD 0 false || ρ.getD 0 false) &&
        (logAdaptiveVerifier.runAnswers a π ρ (Nat.log 2 a.length)).all id) = true
      rw [show a.getD 0 false = true from ha, hall _ le_rfl]
      rfl
    · rw [AdaptivePCPVerifier.acceptCount_eq, show logAdaptiveVerifier.coins a = 1 from rfl,
        Cslib.Complexity.acceptCount]
      have hle : (Finset.filter (fun w : Fin 1 → Bool =>
          logAdaptiveVerifier.accepts a π (List.ofFn w) = true) Finset.univ).card ≤
          ({fun _ => true} : Finset (Fin 1 → Bool)).card :=
        Finset.card_le_card fun ρ hρ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hρ ⊢
          funext i
          fin_cases i
          rw [AdaptivePCPVerifier.accepts_eq] at hρ
          change ((a.getD 0 false || (List.ofFn ρ).getD 0 false) && _) = true at hρ
          rw [Bool.eq_false_iff.mpr ha, List.ofFn_succ] at hρ
          simp only [Bool.false_or, List.getD_cons_zero, Bool.and_eq_true] at hρ
          exact hρ.1
      simp only [Finset.card_singleton] at hle
      dsimp only
      omega
  have hmem : {w : List Bool | w.getD 0 false = true} ∈
      AdaptivePCP (fun _ => 1) (fun n => Nat.log 2 n) encBits :=
    mem_AdaptivePCP.mpr
      ⟨logAdaptiveVerifier, 1, 1, polyTime_logAdaptiveVerifier, by simpa using his⟩
  refine ⟨his.toNonAdaptive logAdaptiveVerifier.queryLimit fun _ _ _ => Nat.min_le_left _ _,
    exists_mem_PCP_two_pow_sub_one_of_mem_AdaptivePCP (c₀ := 1) (b₀ := 0) (fun _ => by simp) hmem,
    exists_mem_PCP_poly_of_mem_AdaptivePCP_of_le_log (c₀ := 1) (b₀ := 0) (fun _ => by simp) hmem⟩

end CslibFrontierTests.PCPComplexity
