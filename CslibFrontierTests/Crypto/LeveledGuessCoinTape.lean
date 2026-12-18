/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.CoinTape
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Tactic.PPT
import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Crypto.Computational.Homomorphic.BitEncryption.Time
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape
import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.FlatSecurity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Reduction.Game
import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Reduction.PolyTime
import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Concrete

/-!
# Leveled Coin-Tape, Tape Partition, and Acyclic Key-Chain Security Tests

Consolidated concrete coin-tape, tape-partition, splicing, and key-chain reduction tests.
-/

section

namespace CslibFrontierTests.Crypto.LeveledCoinTape

open Cslib Cslib.Crypto.Homomorphic Cslib.Probability Turing.MultiTapeTM

private def evaluateKey (_ : ℕ) (tape : List Bool) : List Bool × List Bool :=
  (tape, tape)

private noncomputable def fixture : Scheme where
  keyGen n := evaluateKey n <$> BitString.sampleList 1
  encrypt _ _ bit := pure [bit]
  decrypt _ _ ciphertext := ciphertext.headD false
  evaluate _ _ _ _ := pure []
  permitted _ _ := False

private theorem key_law (n : ℕ) : ProbComp.eval (fixture.keyGen n) =
    (BitString.uniformList 1).map (evaluateKey n) := by
  simp [fixture, ProbComp.eval_map, BitString.eval_sampleList]

-- `LinkState` retains its former right-nested 6-tuple encoding bit-for-bit.
example (active : Bool) (before : List (List Bool × List Bool))
    (pred : List Bool × List Bool) (pk : List Bool)
    (after : List (List Bool × List Bool)) (idx : ℕ) :
    Scheme.encLinkState ⟨active, before, pred, pk, after, idx⟩ =
      encProd encBool (encProd (encList (encProd encBits encBits))
        (encProd (encProd encBits encBits)
          (encProd encBits (encProd (encList (encProd encBits encBits)) encUnary))))
        (active, before, pred, pk, after, idx) := rfl

-- Before, predecessor, and after keys read distinct seed blocks.
example : Scheme.chooseLinkAtCoins evaluateKey 0 1 1 1 0 [true, false]
    [false, true, false] =
      { msg₀ := true, msg₁ := false,
        state := Scheme.activeLinkState [([false], [false])] ([true], [true])
          [true, false] [([false], [false])] 0 } := by decide

-- Changing the predecessor seed changes the selected challenge message.
example :
    let c := Scheme.chooseLinkAtCoins evaluateKey 0 1 1 1 0 [] [false, false, false]
    c.msg₀ = false ∧ c.msg₁ = false := by decide

-- A bit index outside the generated secret rejects rather than reading a default bit.
example : Scheme.chooseLinkAtCoins evaluateKey 0 1 1 1 1 [] [false, true, false] =
    Scheme.rejectLinkChoice := by decide

-- Two-bit selection modulo three retains its bias: indices 0 and 3 share the first link.
-- The saved context has respectively 2, 1, 0, 2 keys before its predecessor.
example : ([[false, false], [false, true], [true, false], [true, true]].map fun selector =>
    let choice := Scheme.chooseModLinkCoins evaluateKey 0 2 1 3 1 []
      (selector ++ [false, false] ++ [true, false, true])
    (Scheme.linkStateDecoder.decode choice.state).before.length) = [2, 1, 0, 2] := by
  simp [Scheme.chooseModLinkCoins, Scheme.chooseLinkAtCoins, evaluateKey,
    BitString.binaryValue, BitString.listRows, BitString.listRow]

example (tape : List Bool) : Scheme.chooseModLinkCoins evaluateKey 0 2 1 0 1 [] tape =
    Scheme.rejectLinkChoice := by simp [Scheme.chooseModLinkCoins]

example (tape : List Bool) : Scheme.chooseModLinkCoins evaluateKey 0 2 1 3 0 [] tape =
    Scheme.rejectLinkChoice := by simp [Scheme.chooseModLinkCoins]

-- The key generator inhabits the native efficiency premise, and its replay has a native
-- certificate jointly in the supplied parameter, public key, and tape.
private theorem fixture_keyGen_ppt : IsPPTOn encUnary (encProd encBits encBits) fixture.keyGen := by
  unfold fixture evaluateKey
  ppt

end CslibFrontierTests.Crypto.LeveledCoinTape

end

section

namespace CslibFrontierTests.Crypto.LeveledTapePartition

open Turing.MultiTapeTM Cslib.Crypto.Homomorphic

private abbrev inputEncoding := encProd encBits (encProd encUnary encUnary)

private def partition (p : List Bool × ℕ × ℕ) : List Bool × List Bool × List Bool :=
  (p.1.take p.2.1, (p.1.drop p.2.1).take p.2.2, (p.1.drop p.2.1).drop p.2.2)

private theorem partition_linear : ComputableInDegree partition inputEncoding
    (encProd encBits (encProd encBits encBits)) 1 1 := by
  have hw := ComputableInDegree.fst encBits (encProd encUnary encUnary)
  have hc := (ComputableInDegree.fst encUnary encUnary).comp
    (ComputableInDegree.snd encBits (encProd encUnary encUnary))
  have he := (ComputableInDegree.snd encUnary encUnary).comp
    (ComputableInDegree.snd encBits (encProd encUnary encUnary))
  have hrest := ComputableInDegree.bitsDrop.comp (hw.prod hc)
  exact (ComputableInDegree.bitsTake.comp (hw.prod hc)).prod
    ((ComputableInDegree.bitsTake.comp (hrest.prod he)).prod
      (ComputableInDegree.bitsDrop.comp (hrest.prod he)))

-- No fixed cutoff or tape-length bound: every unary count and raw word is charged linearly.
example :
    ComputableInOWithOutput partition inputEncoding (encProd encBits (encProd encBits encBits))
    (fun p => p.1.length + p.2.1 + p.2.2 + 1)
    (fun p => p.1.length + p.2.1 + p.2.2 + 1) := by
  apply (ComputableInOWithOutput.of_linear partition_linear).mono 2 <;>
    intro p <;>
    simp only [inputEncoding, length_encProd, encBits_apply, encUnary_apply,
      List.length_replicate] <;> omega

-- This equality checks the real consumer, including the selected message and false tag.
example (choose : (ℕ × List Bool) → List Bool → Cslib.Crypto.Encryption.ChoiceOut Bool)
    (encrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (guess : (ℕ × List Bool × List Bool) → List Bool → Bool)
    (bit : Bool) (n chooseCoins encCoins : ℕ)
    (artifact : List (List Bool) × List (List (List Bool))) (tape : List Bool) :
    Leveled.publicKeyGameCoins choose encrypt guess bit chooseCoins encCoins (n, artifact) tape =
      let blocks := partition (tape, chooseCoins, encCoins)
      let choice := choose (n, Leveled.encPublicKey artifact) blocks.1
      let ct := encrypt (n, artifact.1.getD 0 [], if bit then choice.msg₁ else choice.msg₀)
        blocks.2.1
      guess (n, choice.state, false :: ct) blocks.2.2 := rfl

example (tape : List Bool) (chooseCoins encCoins : ℕ) :
    let blocks := partition (tape, chooseCoins, encCoins)
    blocks.1 ++ blocks.2.1 ++ blocks.2.2 = tape := by
  simp [partition, List.append_assoc]

example : partition ([true, false, true], 1, 1) = ([true], [false], [true]) := rfl
example : partition ([true, false], 0, 0) = ([], [], [true, false]) := rfl
example : partition ([true, false], 100, 100) = ([true, false], [], []) := by decide
example : partition ([], 100, 100) = ([], [], []) := by decide

-- The first row encrypts two different messages under the same destination key.
-- The second row leaves its last allocated seed unused.
example : Cslib.Crypto.Homomorphic.Leveled.keyLinkEncryptionCalls 7 1 2 false
    [([true], [true, false]), ([false], [false]), ([true, true], [])] [true, false, false, true] =
      [((7, [false], true), [true]), ((7, [false], false), [false]),
        ((7, [true, true], false), [false])] := by decide

-- The splice inserts the challenge between these calls without encrypting it.
example : Cslib.Crypto.Homomorphic.Leveled.spliceEncryptionCalls 7 1 3 []
    ([false], [true, false, true]) ([true], []) [] 1 [true, false] =
      [((7, [true], false), [true]), ((7, [true], true), [false])] := by decide

end CslibFrontierTests.Crypto.LeveledTapePartition

end

section

namespace CslibFrontierTests.Crypto.LeveledGuessCoinTape

open Cslib Cslib.Crypto Cslib.Crypto.Homomorphic Cslib.Probability Turing.MultiTapeTM
open scoped Encryption

private def key : List Bool × List Bool := ([false], [true, false])

private def evaluateEncrypt (input : ℕ × List Bool × Bool) (tape : List Bool) : List Bool :=
  input.2.2 :: tape

private def evaluateChoose (_ : ℕ × List Bool) (tape : List Bool) : Encryption.ChoiceOut Bool :=
  { msg₀ := tape.headD false, msg₁ := false, state := tape }

private def evaluateGuess (input : ℕ × List Bool × List Bool) (tape : List Bool) : Bool :=
  input.2.1.headD false ^^ input.2.2.getD 2 false ^^ tape.headD false

private noncomputable def fixture : Scheme where
  keyGen _ := pure key
  encrypt n pk bit := evaluateEncrypt (n, pk, bit) <$> BitString.sampleList 1
  decrypt _ _ ciphertext := ciphertext.headD false
  evaluate _ _ _ _ := pure []
  permitted _ _ := False

private noncomputable def adversary : Encryption.Adversary where
  choose n pk := evaluateChoose (n, pk) <$> BitString.sampleList 1
  guess n state ciphertext := evaluateGuess (n, state, ciphertext) <$> BitString.sampleList 1

private theorem encrypt_law (n : ℕ) (pk : List Bool) (bit : Bool) :
    ProbComp.eval (fixture.encrypt n pk bit) =
      (BitString.uniformList 1).map (evaluateEncrypt (n, pk, bit)) := by
  simp [fixture, ProbComp.eval_map, BitString.eval_sampleList]

private theorem choose_law (n : ℕ) (artifact) :
    ProbComp.eval (adversary.choose n (Leveled.encPublicKey artifact)) =
      (BitString.uniformList 1).map (evaluateChoose (n, Leveled.encPublicKey artifact)) := by
  simp [adversary, ProbComp.eval_map, BitString.eval_sampleList]

private theorem guess_law (n : ℕ) (state ciphertext : List Bool) :
    ProbComp.eval (adversary.guess n state (false :: ciphertext)) =
      (BitString.uniformList 1).map (evaluateGuess (n, state, false :: ciphertext)) := by
  simp [adversary, ProbComp.eval_map, BitString.eval_sampleList]

-- Repeated plaintexts at the same key consume different seeds.
example : Scheme.encryptBitsCoins evaluateEncrypt 0 1 [] [false, false] [false, true] =
    [[false, false], [false, true]] := by decide

-- The first cut retains the whole supplied challenge as the first middle ciphertext.
example : Scheme.spliceEncryptedKeyLinkCoins evaluateEncrypt 0 1 2 [key] key
    ([false], [false, false]) [] 0 [true, true, true] [false, true, false] =
      [[[true, false], [false, true]], [[true, true, true], [false, false]]] := by decide

-- The last cut puts the challenge after the encrypted zero prefix.
example : Scheme.spliceEncryptedKeyLinkCoins evaluateEncrypt 0 1 2 [key] key
    ([false], [false, false]) [] 1 [true, true, true] [false, true, false] =
      [[[true, false], [false, true]], [[false, false], [true, true, true]]] := by decide

-- A later link encrypts the synthetic target secret as zeros, with fresh row seeds.
example : Scheme.spliceEncryptedKeyLinkCoins evaluateEncrypt 0 1 2 [] key
    ([true], [false, false]) [key] 0 [true, true, true] [false, true, false] =
      [[[true, true, true], [false, false]], [[false, true], [false, false]]] := by decide

-- Padding in the first row is ignored; it does not become the middle link's nonce.
example : Scheme.spliceEncryptedKeyLinkCoins evaluateEncrypt 0 1 2 [([false], [true])] key
    ([false], [false, false]) [] 1 [true, true, true] [false, true, false] =
      [[[true, false]], [[false, false], [true, true, true]]] := by decide

-- An invalid cut cannot satisfy the small-budget law's premise.
example : ¬ 2 < key.2.length := by decide

example (tape challenge : List Bool) : Scheme.guessLinkCoins evaluateEncrypt
    (Leveled.publicKeyGameCoins evaluateChoose evaluateEncrypt evaluateGuess false 1 1)
    0 1 0 Scheme.rejectLinkState challenge tape = false := by simp

-- The three game seeds independently influence the result through saved state, encryption,
-- and guessing. The ciphertext tag makes the encryption nonce the third received bit.
example : ([ [false, false, false], [true, false, false], [false, true, false],
    [false, false, true] ].map (Leveled.publicKeyGameCoins evaluateChoose evaluateEncrypt
      evaluateGuess false 1 1 (0, [key.1], []))) = [false, true, true, true] := by decide

private def selected : Encryption.ChoiceOut Bool :=
  Scheme.chooseModLinkCoins (fun _ _ => key) 0 1 0 2 2 [] [false, false]

-- This particular context actually occurs in the original modular choice distribution.
private theorem selected_supported : selected ∈ (ProbComp.eval
    ((fixture.modLinkAdversary (fun _ => 1) (fun _ => 2) (fun _ => 2)
      (Leveled.publicKeyGame fixture adversary false)).choose 0 [])).support := by
  have hkey : ProbComp.eval (fixture.keyGen 0) =
      (BitString.uniformList 0).map (fun _ => key) := by
    simp [fixture, ProbComp.eval_pure, PMF.map]
  rw [fixture.eval_modLinkAdversary_choose_eq_map_coins (fun _ _ => key)
    (fun _ => 1) (fun _ => 2) (fun _ => 2) _ 0 0 [] hkey]
  apply (PMF.mem_support_map_iff _ _ _).mpr
  exact ⟨[false, false], BitString.mem_support_uniformList_iff.mpr rfl, rfl⟩

example : selected.state = Scheme.activeLinkState [key] key [] [] 0 := by decide

-- All hypotheses of the complete six-bit budget theorem are instantiated by this fixture.
example (challenge : List Bool) : ProbComp.eval
    ((fixture.modLinkAdversary (fun _ => 1) (fun _ => 2) (fun _ => 2)
      (Leveled.publicKeyGame fixture adversary false)).guess 0 selected.state challenge) =
      (BitString.uniformList 6).map (Scheme.guessLinkCoins evaluateEncrypt
        (Leveled.publicKeyGameCoins evaluateChoose evaluateEncrypt evaluateGuess false 1 1)
        0 1 2 selected.state challenge) := by
  apply fixture.eval_modLinkAdversary_guess_eq_map_coins adversary
    (fun _ => 1) (fun _ => 2) (fun _ => 2) evaluateChoose evaluateEncrypt evaluateGuess
      false 0 1 1 1 [] challenge selected selected_supported
  · intro generated hgenerated
    simp only [fixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hgenerated
    subst generated
    decide
  · exact choose_law 0
  · exact encrypt_law 0
  · exact guess_law 0

-- The combined concrete evaluator is uniformly native polynomial time in n, state,
-- challenge and tape. All three probabilistic components have explicit native replays.
example : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List Bool =>
    Scheme.guessLinkCoins evaluateEncrypt
      (fun input tape => Leveled.publicKeyGameCoins evaluateChoose evaluateEncrypt evaluateGuess
        false 1 1 input tape) p.1 1 2 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd encBits (encProd encBits encBits))) encBool := by
  apply Scheme.computableInPolyTime_modLinkGuessCoins
    (chooseCoins := fun _ => 1) (encCoins := fun _ => 1) (capacity := fun _ => 2)
  · unfold evaluateChoose
    fun_prop
  · unfold evaluateEncrypt
    fun_prop
  · unfold evaluateGuess
    fun_prop
  all_goals fun_prop

-- The common encryption envelope covers both its one sampled bit and its two-bit output.
private def paddedEncrypt (input : ℕ × List Bool × Bool) (tape : List Bool) : List Bool :=
  evaluateEncrypt input (tape.take 1)

private def zeroReplay (input : ℕ × List Bool) (tape : List Bool) :
    Encryption.ChoiceOut Bool :=
  Leveled.zeroLinkChooseCoins (fun _ _ => key) paddedEncrypt evaluateChoose input.1
    2 2 0 2 input.2 tape

-- All three branches retain their tags, and selectors zero and three share the first branch.
example : ([[false, false], [false, true], [true, false], [true, true]].map fun selector =>
    (Leveled.modLeveledChooseCoins (fun _ _ => key) zeroReplay 0 2 2 2 0 key.1
      (selector ++ List.replicate 13 false)).state.take 2) =
    [[false, false], [false, true], [true, false], [false, false]] := by decide

-- The true-world link branch swaps the predecessor's true message with false.
example :
    let c := Leveled.modLeveledChooseCoins (fun _ _ => key) zeroReplay 0 2 2 2 0 key.1
      ([false, true] ++ List.replicate 13 false)
    c.msg₀ = false ∧ c.msg₁ = true := by decide

-- A zero-link hop with a nonzero thinning index rejects, rather than running the payload.
example : Leveled.modLeveledChooseCoins (fun _ _ => key) zeroReplay 0 2 2 2 0 key.1
    ([true, false, false, true] ++ List.replicate 11 false) = Leveled.rejectLeveledChoice := by
  decide

-- The link branch ignores the encryption/choice padding after its selector and key blocks.
example : Leveled.modLeveledChooseCoins (fun _ _ => key) zeroReplay 0 2 2 2 0 key.1
    (List.replicate 6 false ++ List.replicate 9 true) =
    Leveled.modLeveledChooseCoins (fun _ _ => key) zeroReplay 0 2 2 2 0 key.1
      (List.replicate 15 false) := by decide

-- The complete game law has no supplied-context support premise. Both challenge worlds use
-- the same 24-bit allocation: 12 choice bits, two challenge bits and ten guessing bits.
example (bit : Bool) (n : ℕ) : ProbComp.eval (Encryption.game fixture.keyGen fixture.encrypt
    (Leveled.modLeveledAdversary fixture (fun _ => 1) (fun _ => 2) (fun _ => 2) adversary)
      bit n) =
    (BitString.uniformList 24).map (Leveled.modLeveledGameCoins (fun _ _ => key) paddedEncrypt
      evaluateChoose evaluateGuess (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => 0)
      (fun _ => 2) (fun _ => 1) (fun _ => 1) bit n) := by
  apply Leveled.eval_game_modLeveledAdversary_eq_map_coins (ctBound := 2) (stateBound := 1)
    fixture adversary
    (fun _ _ => key) paddedEncrypt evaluateChoose evaluateGuess
    (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => 0) (fun _ => 2)
    (fun _ => 1) (fun _ => 1) bit n 1
  · simp [fixture, ProbComp.eval_pure, PMF.map]
  · intro generated hgenerated
    simp only [fixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hgenerated
    subst generated
    decide
  · intro pk _ message
    refine ⟨?_, ?_⟩
    · rw [encrypt_law, ← BitString.uniformList_take (n := 2) (k := 1) (by decide), PMF.map_comp]
      rfl
    · intro ciphertext hct
      simp only [fixture, ProbComp.eval_map, BitString.eval_sampleList,
        PMF.mem_support_map_iff] at hct
      obtain ⟨seed, hseed, rfl⟩ := hct
      simp [evaluateEncrypt, BitString.length_of_mem_support_uniformList hseed]
  · intro artifact _
    refine ⟨choose_law n artifact, ?_⟩
    intro chosen hchosen
    simp only [adversary, ProbComp.eval_map, BitString.eval_sampleList,
      PMF.mem_support_map_iff] at hchosen
    obtain ⟨seed, hseed, rfl⟩ := hchosen
    exact (BitString.length_of_mem_support_uniformList hseed).le
  · intro state ciphertext _ _
    simp [adversary, ProbComp.eval_map, BitString.eval_sampleList]

example (bit : Bool) : ComputableInPolyTime (fun p : ℕ × List Bool =>
    Leveled.modLeveledGameCoins (fun _ _ => key) paddedEncrypt evaluateChoose evaluateGuess
      (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => 0)
      (fun _ => 2) (fun _ => 1) (fun _ => 1) bit p.1 p.2)
      (encProd encUnary encBits) encBool := by
  apply Leveled.computableInPolyTime_modLeveledGameCoins
  · exact .const _
  · unfold paddedEncrypt evaluateEncrypt
    fun_prop
  · unfold evaluateChoose
    fun_prop
  · unfold evaluateGuess
    fun_prop
  all_goals fun_prop

-- A probe that reads the plaintext behind the false ciphertext tag detects accidental
-- rejection of the unified zero-range fallback. It must return the challenge world itself.
private def fallbackProbe : Encryption.Adversary where
  choose _ _ := pure { msg₀ := false, msg₁ := true, state := [] }
  guess _ _ ciphertext := pure (ciphertext.getD 1 false)

example (bit : Bool) (n : ℕ) : ProbComp.eval (Encryption.game fixture.keyGen fixture.encrypt
    (Leveled.modLeveledAdversary fixture (fun _ => 7) (fun _ => 0) (fun _ => 2) fallbackProbe)
      bit n) = PMF.pure bit := by
  cases bit <;> simp [Encryption.game, Encryption.gameOn, fixture, key, fallbackProbe,
    Leveled.modLeveledAdversary, Leveled.leveledAdversary, Leveled.zeroLinkAdversary,
    Leveled.tagLeveledChoice, Scheme.encryptZeroKeyLinks, evaluateEncrypt,
    ProbComp.eval_map, BitString.eval_sampleList, PMF.map, Function.comp_def]

example (bit : Bool) (n : ℕ) : ProbComp.eval (Encryption.game fixture.keyGen fixture.encrypt
    (Leveled.modLeveledAdversary fixture (fun _ => 7) (fun _ => 2) (fun _ => 0) fallbackProbe)
      bit n) = PMF.pure bit := by
  cases bit <;> simp [Encryption.game, Encryption.gameOn, fixture, key, fallbackProbe,
    Leveled.modLeveledAdversary, Leveled.leveledAdversary, Leveled.zeroLinkAdversary,
    Leveled.tagLeveledChoice, evaluateEncrypt, ProbComp.eval_bind,
    ProbComp.eval_map, BitString.eval_sampleList, PMF.map, Function.comp_def]

-- The same nonconstant callback has a native linear time and workspace certificate.
private theorem evaluateEncrypt_native : ComputableInOWithOutput
    (fun p : (ℕ × List Bool × Bool) × List Bool => evaluateEncrypt p.1 p.2)
    (encProd (encProd encUnary (encProd encBits encBool)) encBits) encBits
    (fun p => (encProd (encProd encUnary (encProd encBits encBool)) encBits p).length)
    (fun p => (encProd (encProd encUnary (encProd encBits encBool)) encBits p).length) := by
  have hinput := ComputableInOWithOutput.fst (encProd encUnary (encProd encBits encBool)) encBits
  have hseed := ComputableInOWithOutput.snd (encProd encUnary (encProd encBits encBool)) encBits
  exact (hinput.snd'.snd'.append hseed (fun _ => rfl)).mono 2
    (fun _ => by omega) (fun _ => by omega)

-- The nonce width is part of the actual program family, including width zero.
private noncomputable def widthFixture : Scheme :=
  { fixture with
    encrypt n pk bit := evaluateEncrypt (n, pk, bit) <$> BitString.sampleList n }

-- Every raw tuple is covered: no hypothesis about tape length is imposed. The callback's
-- explicit clock is linear in the row width; retained output uses its separate support size.
example : ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧ ComputableInOWithOutput
    (fun p : ℕ × List Bool × List Bool =>
      Scheme.encryptBitsCoins evaluateEncrypt p.1 p.1 [] p.2.1 p.2.2)
    (encProd encUnary (encProd encBits encBits)) (encList encBits)
    (fun p => P (encProd encUnary (encProd encBits encBits) p).length +
      (p.2.1.length + 1) * (5 * p.1 + 7 + p.2.1.length * (p.1 + 2)))
    (fun p => P (encProd encUnary (encProd encBits encBits) p).length +
      (5 * p.1 + 7) + p.2.1.length * (p.1 + 2)) := by
  obtain ⟨P, hP, h⟩ := Scheme.exists_encryptBitsCoins_time_bound
    (n := fun p : ℕ × List Bool × List Bool => p.1) (encCoins := fun p => p.1)
    (pk := fun _ => []) (bits := fun p => p.2.1) (tape := fun p => p.2.2)
    (input := encProd encUnary (encProd encBits encBits))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  refine ⟨P, hP, ?_⟩
  have law (p : ℕ × List Bool × List Bool) (bit : Bool) (_ : bit ∈ p.2.1) :
      ProbComp.eval (widthFixture.encrypt p.1 [] bit) =
        (BitString.uniformList p.1).map (evaluateEncrypt (p.1, [], bit)) := by
    simp [widthFixture, ProbComp.eval_map, BitString.eval_sampleList]
  have hrow (p : ℕ × List Bool × List Bool) (row : Bool × List Bool)
      (hr : row ∈ p.2.1.zip (BitString.listRows p.2.1.length p.1 p.2.2)) :
      (encProd (encProd encUnary (encProd encBits encBool)) encBits
        ((p.1, [], row.1), row.2)).length ≤ 5 * p.1 + 7 := by
    have hs := BitString.length_of_mem_listRows (List.of_mem_zip hr).2
    simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply,
      encBool_apply, List.length_singleton, List.length_nil]
    omega
  have hc (p : ℕ × List Bool × List Bool) (bit : Bool) (hb : bit ∈ p.2.1)
      (ciphertext : List Bool)
      (hc : ciphertext ∈ (ProbComp.eval (widthFixture.encrypt p.1 [] bit)).support) :
      ciphertext.length ≤ p.1 + 1 := by
    rw [law p bit hb] at hc
    obtain ⟨seed, hseed, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
    have := BitString.length_of_mem_support_uniformList hseed
    simp only [evaluateEncrypt, List.length_cons]
    omega
  simpa only [Nat.add_assoc] using h widthFixture evaluateEncrypt _ _ evaluateEncrypt_native
    law (fun p => 5 * p.1 + 7) (fun p => 5 * p.1 + 7) (fun p => p.1 + 1) hrow hrow hc

-- The ciphertext-size premise has content: this supported ciphertext does not fit one bit.
example : [false, true] ∈ (ProbComp.eval (fixture.encrypt 0 [] false)).support ∧
    ¬ [false, true].length ≤ 1 := by
  constructor
  · rw [encrypt_law]
    apply (PMF.mem_support_map_iff _ _ _).mpr
    exact ⟨[true], BitString.mem_support_uniformList_iff.mpr rfl, rfl⟩
  · decide

-- Short tapes supply false padding independently to every missing row.
example : Scheme.encryptBitsCoins evaluateEncrypt 0 2 [] [true, false] [true] =
    [[true, true, false], [false, false, false]] := by decide

-- Extra raw bits after the allocated rows are ignored.
example : Scheme.encryptBitsCoins evaluateEncrypt 0 1 [] [false, false] [false, true, true] =
    [[false, false], [false, true]] := by decide

-- Width zero retains every plaintext bit, while an empty plaintext list returns no ciphertexts.
example : Scheme.encryptBitsCoins evaluateEncrypt 0 0 [] [true, false] [true] =
    [[true], [false]] := by decide

example (width : ℕ) (tape : List Bool) :
    Scheme.encryptBitsCoins evaluateEncrypt 0 width [] [] tape = [] := by
  simp [Scheme.encryptBitsCoins]

-- At DC=1, all three successful indices select real callbacks; there is no zero-hop thinning.
example (n : ℕ) (pk : List Bool) :
    ((ProbComp.eval (Leveled.flatLeveledChoice fixture (fun _ => 1) (fun _ => 1)
      fallbackProbe n pk 0)).map (fun choice => choice.state.take 2)) = PMF.pure [false, false] ∧
    ((ProbComp.eval (Leveled.flatLeveledChoice fixture (fun _ => 1) (fun _ => 1)
      fallbackProbe n pk 1)).map (fun choice => choice.state.take 2)) = PMF.pure [false, true] ∧
    ((ProbComp.eval (Leveled.flatLeveledChoice fixture (fun _ => 1) (fun _ => 1)
      fallbackProbe n pk 2)).map (fun choice => choice.state.take 2)) = PMF.pure [true, false] := by
  simp [Leveled.flatLeveledChoice, Leveled.tagLeveledChoice, Leveled.swapLeveledChoice,
    ProbComp.eval_map, PMF.map, Function.comp_def]

-- At DC=0, the successful singleton index executes the actual zero-link choice.
example (n : ℕ) (pk : List Bool) :
    Leveled.flatLeveledChoice fixture (fun _ => 0) (fun _ => 2) fallbackProbe n pk 0 =
      Leveled.tagLeveledChoice true false <$>
        (Leveled.zeroLinkAdversary fixture (fun _ => 0) fallbackProbe).choose n pk := by
  simp [Leveled.flatLeveledChoice]

example (bit : Bool) (n : ℕ) (tape : List Bool) (htape : tape.length = 24) :
    let choice := Leveled.modLeveledChooseCoins (fun _ _ => key)
      (fun input seed => Leveled.zeroLinkChooseCoins (fun _ _ => key) paddedEncrypt
        evaluateChoose input.1 2 2 0 2 input.2 seed)
      n 1 2 2 0 key.1 (tape.take 12)
    let message := if bit then choice.msg₁ else choice.msg₀
    key ∈ (ProbComp.eval (fixture.keyGen n)).support ∧
      choice ∈ (ProbComp.eval ((Leveled.modLeveledAdversary fixture (fun _ => 1)
        (fun _ => 2) (fun _ => 2) adversary).choose n key.1)).support ∧
      paddedEncrypt (n, key.1, message) ((tape.drop 12).take 2) ∈
        (ProbComp.eval (fixture.encrypt n key.1 message)).support := by
  refine Leveled.modLeveledGameCoins_intermediate_support (ctBound := 2)
    fixture adversary
    (fun _ _ => key) paddedEncrypt evaluateChoose (fun _ => 1) (fun _ => 2) (fun _ => 2)
    (fun _ => 0) (fun _ => 2) (fun _ => 1) (fun _ => 1) bit n 1 ?_ ?_ ?_ ?_ tape htape
  · simp [fixture, ProbComp.eval_pure, PMF.map]
  · intro generated hgenerated
    simp only [fixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hgenerated
    subst generated
    decide
  · intro pk _ message
    refine ⟨?_, ?_⟩
    · rw [encrypt_law, ← BitString.uniformList_take (n := 2) (k := 1) (by decide), PMF.map_comp]
      rfl
    · intro ciphertext hct
      simp only [fixture, ProbComp.eval_map, BitString.eval_sampleList,
        PMF.mem_support_map_iff] at hct
      obtain ⟨seed, hseed, rfl⟩ := hct
      simp [evaluateEncrypt, BitString.length_of_mem_support_uniformList hseed]
  · exact fun artifact _ => choose_law n artifact

example : (List.take 0 ([] : List Bool)).length = 0 ∧
    (List.take 0 ([] : List Bool)).length = 0 ∧
    (List.take 0 ([] : List Bool)).length = 0 ∧ ([] : List Bool).length = 0 :=
  Leveled.modLeveledGameCoins_slice_lengths 0 0 0 0 0 0 0 [] rfl

example : ¬ ([] : List Bool).length = Leveled.modLeveledGameCoinBudget 1 2 2 0 2 1 1 := by decide

private noncomputable def emptyFixture : Scheme :=
  { fixture with keyGen := fun _ => pure ([], []) }

-- Arbitrary depth and capacity include zero-range fallback with nonconstant choice and encryption.
example (D C : ℕ) (bit : Bool) (n : ℕ) (tape : List Bool)
    (htape : tape.length = Leveled.modLeveledGameCoinBudget 1 D C 0 2 1 1) :
    let q := Leveled.modLeveledChooseCoinBudget 1 D C 0 2 1
    let choice := Leveled.modLeveledChooseCoins (fun _ _ => ([], []))
      (fun input seed => Leveled.zeroLinkChooseCoins (fun _ _ => ([], [])) paddedEncrypt
        evaluateChoose input.1 D C 0 2 input.2 seed)
      n 1 D C 0 [] (tape.take q)
    let message := if bit then choice.msg₁ else choice.msg₀
    ([], []) ∈ (ProbComp.eval (emptyFixture.keyGen n)).support ∧
      choice ∈ (ProbComp.eval ((Leveled.modLeveledAdversary emptyFixture (fun _ => 1)
        (fun _ => D) (fun _ => C) adversary).choose n [])).support ∧
      paddedEncrypt (n, [], message) ((tape.drop q).take 2) ∈
        (ProbComp.eval (emptyFixture.encrypt n [] message)).support := by
  refine Leveled.modLeveledGameCoins_intermediate_support (ctBound := 2)
    emptyFixture adversary
    (fun _ _ => ([], [])) paddedEncrypt evaluateChoose (fun _ => 1) (fun _ => D) (fun _ => C)
    (fun _ => 0) (fun _ => 2) (fun _ => 1) (fun _ => 1) bit n 0 ?_ ?_ ?_ ?_ tape htape
  · simp [emptyFixture, fixture, ProbComp.eval_pure, PMF.map]
  · intro generated hgenerated
    simp only [emptyFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hgenerated
    subst generated
    simp
  · intro pk _ message
    refine ⟨?_, ?_⟩
    · change ProbComp.eval (fixture.encrypt n pk message) = _
      rw [encrypt_law, ← BitString.uniformList_take (n := 2) (k := 1) (by decide), PMF.map_comp]
      rfl
    · intro ciphertext hct
      simp only [emptyFixture, fixture, ProbComp.eval_map, BitString.eval_sampleList,
        PMF.mem_support_map_iff] at hct
      obtain ⟨seed, hseed, rfl⟩ := hct
      simp [evaluateEncrypt, BitString.length_of_mem_support_uniformList hseed]
  · exact fun artifact _ => choose_law n artifact

-- The fallback consumes the first guess bit after the challenge; the final bit is padding.
example (world : Bool) :
    ([[false, false, false, false, false], [true, false, false, false, false],
      [false, true, false, false, false], [false, false, false, true, false],
      [false, false, false, false, true]].map <|
      Leveled.modLeveledGameCoins (fun _ _ => key) paddedEncrypt evaluateChoose evaluateGuess
        (fun _ => 0) (fun _ => 0) (fun _ => 2) (fun _ => 0) (fun _ => 2) (fun _ => 1)
        (fun _ => 1) world 0) = [false, true, true, true, false] := by
  cases world <;> decide

end CslibFrontierTests.Crypto.LeveledGuessCoinTape

end

section

namespace CslibFrontierTests.Crypto.KeyChainSecurity

open Cslib Cslib.Crypto Cslib.Crypto.Homomorphic Cslib.Probability Turing.MultiTapeTM

/-- Two independent secret bits and a visible first bit; encryption retains a fresh nonce. -/
private noncomputable def fixture : Scheme where
  keyGen _ := do
    let first ← ProbComp.uniform Bool
    let second ← ProbComp.uniform Bool
    pure ([first], [first, second])
  encrypt _ pk bit := do
    let nonce ← ProbComp.uniform Bool
    pure [pk.headD false, bit, nonce]
  decrypt _ _ ciphertext := ciphertext.getD 1 false
  evaluate _ _ _ _ := pure []
  permitted _ _ := False

private theorem keys_supported (n : ℕ) (key : List Bool × List Bool) :
    key ∈ (ProbComp.eval (fixture.keyGen n)).support ↔
      ∃ first second : Bool, key = ([first], [first, second]) := by
  simp only [fixture, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.uniformOfFintype,
    PMF.mem_support_uniformOfFinset_iff, Finset.mem_univ, true_and]

private theorem secret_width (n : ℕ) (key : List Bool × List Bool)
    (hkey : key ∈ (ProbComp.eval (fixture.keyGen n)).support) : key.2.length = 2 := by
  obtain ⟨first, second, rfl⟩ := (keys_supported n key).1 hkey
  rfl

private def keys : List (List Bool × List Bool) :=
  [([false], [false, true]), ([true], [true, false]), ([false], [false, true])]

private def links (a b c d : Bool) : List (List (List Bool)) :=
  [[[true, false, a], [true, true, b]], [[false, true, c], [false, false, d]]]

-- Every combination of four encryption nonces is supported in this repeated-key chain.
private theorem chain_supported (a b c d : Bool) :
    (keys, links a b c d) ∈ (ProbComp.eval (fixture.generateKeyChain 0 2)).support := by
  rw [Scheme.mem_support_generateKeyChain_iff]
  refine ⟨rfl, ?_, ?_⟩
  · intro key hkey
    simp only [keys, List.mem_cons, List.not_mem_nil, or_false] at hkey
    rcases hkey with rfl | rfl | rfl
    all_goals exact (keys_supported 0 _).2 ⟨_, _, rfl⟩
  · simp [Scheme.ValidLinks, Scheme.FreshInputs, keys, links, fixture]

-- Projecting the retained encryption nonce recovers the original uniform distribution.
example (n : ℕ) (pk : List Bool) (bit : Bool) :
    (ProbComp.eval (fixture.encrypt n pk bit)).map (fun ct => ct.getD 2 false) =
      PMF.uniformOfFintype Bool := by
  simp [fixture, PMF.map, Function.comp_def]

/-- Observe the second secret bit of the first encrypted link. -/
private def observe (_ : ℕ)
    (artifact : List (List Bool) × List (List (List Bool))) : ProbComp Bool :=
  pure (((artifact.2.getD 0 []).getD 1 []).getD 1 false)

-- The active context has a nonempty outgoing zeroed suffix. The unknown secret differs from
-- its zero replacement, while the original challenge bit is true and the replacement false.
private theorem eval_active_bit (bit : Bool) :
    ProbComp.eval (do
      let challenge ← fixture.encrypt 0 [true] (if bit then false else true)
      fixture.guessLink observe 0
        (Scheme.activeLinkState [] ([false], [false, true]) [true]
          [([false], [false, true])] 1) challenge) = PMF.pure (!bit) := by
  have h := fixture.eval_guessLink_active observe 0 [] ([false], [false, true])
    ([true], [true, false]) [([false], [false, true])] 1 bit (by decide) rfl
  simp only [List.getD_cons_succ, List.getD_cons_zero] at h
  rw [h]
  cases bit <;>
    simp [Scheme.encryptKeyLinkHybrid, Scheme.encryptBitsHybrid, Scheme.encryptBits,
      Scheme.encryptKeyLinks, Scheme.encryptZeroKeyLinks, fixture, observe, List.mapM_cons,
      PMF.map, Function.comp_def]

-- The complete base game, including independently sampled keys, realizes each bit hybrid.
example (n : ℕ) (bit : Bool) :
    ProbComp.eval (Encryption.game fixture.keyGen fixture.encrypt
      (fixture.linkAdversaryAt (fun _ => 0) (fun _ => 1) (fun _ => 1) observe) bit n) =
      ProbComp.eval (fixture.publicKeyLinkHybrid n 0 1 (1 + if bit then 1 else 0) >>=
        observe n) := by
  simpa using fixture.eval_linkAdversaryAt (fun _ => 0) (fun _ => 1) (fun _ => 1)
    observe n 2 bit (secret_width n)

-- A selected bit outside the supported secret word rejects in both worlds.
example (n : ℕ) (bit : Bool) :
    ProbComp.eval (Encryption.game fixture.keyGen fixture.encrypt
      (fixture.linkAdversaryAt (fun _ => 0) (fun _ => 1) (fun _ => 2) observe) bit n) =
      PMF.pure false := by
  simpa using fixture.eval_linkAdversaryAt (fun _ => 0) (fun _ => 1) (fun _ => 2)
    observe n 2 bit (secret_width n)

-- Both sampling ranges have padding: only two links and two bits out of four are active.
example : dyadicSize 2 = 4 ∧ dyadicSize 3 = 4 := by decide

example (n : ℕ) (bit : Bool) :
    ProbComp.eval (Encryption.game fixture.keyGen fixture.encrypt
      (fixture.linkAdversary (fun _ => 2) (fun _ => 3) observe) bit n) =
      fixture.keyChainHybridGame n 2 2 3 (observe n) bit :=
  fixture.eval_linkAdversary (fun _ => 2) (fun _ => 3) observe n 2 bit (secret_width n)

example (n : ℕ) :
    (Game.succProbability (ProbComp.eval
      (fixture.publicKeyChainHybrid n 2 2 >>= observe n)) : ℝ) -
      Game.succProbability (ProbComp.eval
        (fixture.publicKeyChainHybrid n 2 0 >>= observe n)) =
      16 * (Game.succProbability (ProbComp.eval (Encryption.game fixture.keyGen fixture.encrypt
        (fixture.linkAdversary (fun _ => 2) (fun _ => 3) observe) false n)) -
        Game.succProbability (ProbComp.eval (Encryption.game fixture.keyGen fixture.encrypt
          (fixture.linkAdversary (fun _ => 2) (fun _ => 3) observe) true n))) := by
  have h := fixture.publicKeyChainHybrid_gap_linkAdversary (fun _ => 2) (fun _ => 3)
    observe n 2 (secret_width n) (by decide)
  simpa only [show dyadicSize 2 = 4 from by decide, show dyadicSize 3 = 4 from by decide,
    Nat.cast_ofNat, show (4 : ℝ) * 4 = 16 by norm_num] using h

-- Zero links reject even though the base scheme still generates nonempty random secrets.
example (n : ℕ) (bit : Bool) :
    ProbComp.eval (Encryption.game fixture.keyGen fixture.encrypt
      (fixture.linkAdversary (fun _ => 0) (fun _ => 3) observe) bit n) = PMF.pure false := by
  rw [fixture.eval_linkAdversary (fun _ => 0) (fun _ => 3) observe n 2 bit (secret_width n)]
  simp [Scheme.keyChainHybridGame]

private noncomputable def emptySecrets : Scheme :=
  { fixture with keyGen := fun _ => pure ([], []) }

private theorem empty_secret_width (n : ℕ) (key : List Bool × List Bool)
    (hkey : key ∈ (ProbComp.eval (emptySecrets.keyGen n)).support) : key.2.length = 0 := by
  simpa [emptySecrets] using congrArg (fun p : List Bool × List Bool => p.2.length)
    (PMF.mem_support_pure_iff _ _ |>.1 hkey)

-- Empty secrets retain the two link positions, each with an empty ciphertext list.
example (n : ℕ) : ProbComp.eval (emptySecrets.publicKeyChainHybrid n 2 2) =
    PMF.pure ([[], [], []], [[], []]) := by
  simp [Scheme.publicKeyChainHybrid, Scheme.generateKeys, OracleComp.replicate,
    Scheme.encryptKeyLinksHybrid, Scheme.encryptKeyLinks, Scheme.encryptZeroKeyLinks,
    Scheme.encryptBits, emptySecrets]

example (n : ℕ) (bit : Bool) :
    ProbComp.eval (Encryption.game emptySecrets.keyGen emptySecrets.encrypt
      (emptySecrets.linkAdversary (fun _ => 2) (fun _ => 0) observe) bit n) = PMF.pure false := by
  rw [emptySecrets.eval_linkAdversary (fun _ => 2) (fun _ => 0) observe n 0 bit
    (empty_secret_width n)]
  simp [Scheme.keyChainHybridGame]

private theorem keyGen_ppt : IsPPTOn encUnary (encProd encBits encBits) fixture.keyGen := by
  dsimp only [fixture]
  ppt

private theorem encrypt_ppt : IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
    (fun p => fixture.encrypt p.1 p.2.1 p.2.2) := by
  dsimp only [fixture]
  ppt

private theorem observe_ppt : IsPPTOn
    (encProd encUnary (encProd (encList encBits) (encList (encList encBits)))) encBool
    (fun p => observe p.1 p.2) := by
  unfold observe
  apply ComputableInPolyTime.isPPTOn
  apply ComputableInPolyTime.bitsGetDWithInput
  · apply (ComputableInPolyTime.listGetD
      (encA := encBits) (encL := encList encBits) []).comp
      (g := fun p : ℕ × (List (List Bool) × List (List (List Bool))) =>
        (p.2.2.getD 0 [], 1))
    apply ComputableInPolyTime.prod
    · apply (ComputableInPolyTime.listGetD
        (encA := encList encBits) (encL := encList (encList encBits)) []).comp
        (g := fun p : ℕ × (List (List Bool) × List (List (List Bool))) => (p.2.2, 0))
      fun_prop
    · fun_prop
  · fun_prop

-- A nonconstant depth family is one uniform native adversary, not separately chosen advice.
example : (fixture.linkAdversary (fun n => n + 2) (fun _ => 3) observe).IsPPT :=
  fixture.isPPT_linkAdversary keyGen_ppt encrypt_ppt observe_ppt (by fun_prop) (by fun_prop)

section KeyChainConcreteSecurity

open scoped NNReal

private def zeroCipherScheme : Scheme where
  keyGen _ := pure ([], [true])
  encrypt _ _ _ := pure []
  decrypt _ _ _ := false
  evaluate _ _ _ _ := pure []
  permitted _ _ := False

private theorem zeroCipher_indcpa_within :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (Encryption.game zeroCipherScheme.keyGen zeroCipherScheme.encrypt A false n))
      (fun A n => ProbComp.eval
        (Encryption.game zeroCipherScheme.keyGen zeroCipherScheme.encrypt A true n))
      (Encryption.WithinStageControl encBool) fun _ _ => 0 := by
  intro n _ A _
  have hcongr :
      ProbComp.eval (Encryption.game zeroCipherScheme.keyGen zeroCipherScheme.encrypt A false n) =
        ProbComp.eval
          (Encryption.game zeroCipherScheme.keyGen zeroCipherScheme.encrypt A true n) := by
    simp only [Encryption.game, Encryption.eval_gameOn, zeroCipherScheme, ↓reduceIte]
  dsimp only
  rw [hcongr]
  simp

-- Exhibit a single finite-control profile for `observe` and lift it through `guessLink`,
-- `linkAdversary`, and `linkAdversaryAt` with uniform parameter-independent overheads.
example :
    ∃ (B : Probability.ControlTime.ControlProfile)
      (kG sG cG dG kC₁ sC₁ cC₁ dC₁ kG₁ sG₁ cG₁ dG₁ kC₂ sC₂ cC₂ dC₂ kG₂ sG₂ cG₂ dG₂ : ℕ),
      1 ≤ cG ∧ 1 ≤ dG ∧ 1 ≤ cC₁ ∧ 1 ≤ dC₁ ∧ 1 ≤ cG₁ ∧ 1 ≤ dG₁ ∧
      1 ≤ cC₂ ∧ 1 ≤ dC₂ ∧ 1 ≤ cG₂ ∧ 1 ≤ dG₂ ∧
      PolynomiallyBounded
        (Scheme.linkAdversaryControlProfile kC₁ sC₁ cC₁ dC₁ kG₁ sG₁ cG₁ dG₁ B).guess.profile ∧
      ∀ n : ℕ,
        Scheme.WithinKeyChainTestControl n B observe ∧
        Probability.ControlTime.WithinControlProfile Encryption.encGuessInput encBool n
          ⟨B.tapes + kG, B.states + sG, Scheme.keyChainGuessSteps cG dG B.profile⟩
          (fun x => fixture.guessLink observe x.1 x.2.1 x.2.2) ∧
        Encryption.WithinStageControl encBool n
          (Scheme.linkAdversaryControlProfile kC₁ sC₁ cC₁ dC₁ kG₁ sG₁ cG₁ dG₁ B)
          (fixture.linkAdversary (fun _ => 2) (fun _ => 3) observe) ∧
        Encryption.WithinStageControl encBool n
          (Scheme.linkAdversaryControlProfile kC₂ sC₂ cC₂ dC₂ kG₂ sG₂ cG₂ dG₂ B)
          (fixture.linkAdversaryAt (fun _ => 0) (fun _ => 1) (fun _ => 1) observe) := by
  have hobs : IsPPTOn encKeyChainTestInput encBool (fun p => observe p.1 p.2) := observe_ppt
  obtain ⟨B, hBpoly, hB⟩ :=
    Probability.ControlTime.exists_withinControlProfile_of_isPPTOn hobs
  obtain ⟨kG, sG, cG, dG, hcG, hdG, hguess⟩ :=
    Scheme.exists_withinControlProfile_guessLink (E := fixture) encrypt_ppt
  obtain ⟨kC₁, sC₁, cC₁, dC₁, kG₁, sG₁, cG₁, dG₁, hcC₁, hdC₁, hcG₁, hdG₁, hadv⟩ :=
    Scheme.exists_withinStageControl_linkAdversary (E := fixture) keyGen_ppt encrypt_ppt
      (depth := fun _ => 2) (capacity := fun _ => 3) (by fun_prop) (by fun_prop)
  obtain ⟨kC₂, sC₂, cC₂, dC₂, kG₂, sG₂, cG₂, dG₂, hcC₂, hdC₂, hcG₂, hdG₂, hadvAt⟩ :=
    Scheme.exists_withinStageControl_linkAdversaryAt (E := fixture) keyGen_ppt encrypt_ppt
      (beforeCount := fun _ => 0) (afterCount := fun _ => 1) (bitIndex := fun _ => 1)
      (by fun_prop) (by fun_prop) (by fun_prop)
  exact ⟨B, kG, sG, cG, dG, kC₁, sC₁, cC₁, dC₁, kG₁, sG₁, cG₁, dG₁,
    kC₂, sC₂, cC₂, dC₂, kG₂, sG₂, cG₂, dG₂,
    hcG, hdG, hcC₁, hdC₁, hcG₁, hdG₁, hcC₂, hdC₂, hcG₂, hdG₂,
    Scheme.polynomiallyBounded_keyChainGuessSteps hBpoly,
    fun n => ⟨hB n, hguess n B observe (hB n), hadv n B observe (hB n),
      hadvAt n B observe (hB n)⟩⟩

-- Concrete key-chain transfer, tight 1x bit-hybrid transfer (both inside and beyond `width`),
-- and asymptotic recovery on `zeroCipherScheme`.
example :
    (∃ kC sC cC dC kG sG cG dG : ℕ,
      Game.IndistinguishableWithin
        (fun test n =>
          ProbComp.eval (zeroCipherScheme.publicKeyChainHybrid n (n + 1) (n + 1) >>= test n))
        (fun test n =>
          ProbComp.eval (zeroCipherScheme.publicKeyChainHybrid n (n + 1) 0 >>= test n))
        Scheme.WithinKeyChainTestControl
        fun n B =>
          (dyadicSize (n + 1) : ℝ≥0) * dyadicSize 1 *
            ((fun _ _ => (0 : ℝ≥0)) n
              (Scheme.linkAdversaryControlProfile kC sC cC dC kG sG cG dG B))) ∧
    (∃ kC sC cC dC kG sG cG dG : ℕ,
      Game.IndistinguishableWithin
        (fun test n =>
          ProbComp.eval (zeroCipherScheme.publicKeyLinkHybrid n 0 n 1 >>= test n))
        (fun test n =>
          ProbComp.eval (zeroCipherScheme.publicKeyLinkHybrid n 0 n 2 >>= test n))
        Scheme.WithinKeyChainTestControl
        fun n B =>
          (fun _ _ => (0 : ℝ≥0)) n
            (Scheme.linkAdversaryControlProfile kC sC cC dC kG sG cG dG B)) ∧
    Negligible (fun n => Game.advantage
      (ProbComp.eval (zeroCipherScheme.publicKeyChainHybrid n (n + 1) (n + 1) >>= observe n))
      (ProbComp.eval (zeroCipherScheme.publicKeyChainHybrid n (n + 1) 0 >>= observe n))) := by
  have hkg : IsPPTOn encUnary (encProd encBits encBits) zeroCipherScheme.keyGen := by
    dsimp only [zeroCipherScheme]; ppt
  have henc : IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
      (fun p => zeroCipherScheme.encrypt p.1 p.2.1 p.2.2) := by
    dsimp only [zeroCipherScheme]; ppt
  have hw : ∀ n keys, keys ∈ (ProbComp.eval (zeroCipherScheme.keyGen n)).support →
      keys.2.length = 1 := by
    intro n keys hkeys
    simp only [zeroCipherScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys
    subst hkeys; rfl
  refine ⟨?_, ?_, ?_⟩
  · exact Scheme.publicKeyChainHybrid_indistinguishableWithin zeroCipher_indcpa_within hkg henc
      hw (fun _ => le_rfl) (by fun_prop) (by fun_prop)
  · exact Scheme.publicKeyLinkHybrid_indistinguishableWithin zeroCipher_indcpa_within hkg henc
      hw (by fun_prop) (by fun_prop) (by fun_prop)
  · exact Scheme.negligible_publicKeyChainHybrid_of_controlWithin zeroCipher_indcpa_within
      (fun _ _ _ => negligible_zero) hkg henc hw (by fun_prop) observe_ppt

-- Empty supported secrets yield zero distinguishing advantage against `observe` at every depth.
example (depth : ℕ → ℕ) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (emptySecrets.publicKeyChainHybrid n (depth n) (depth n) >>= observe n))
      (ProbComp.eval (emptySecrets.publicKeyChainHybrid n (depth n) 0 >>= observe n)) = 0 := by
  have hempty : ∀ m keys, keys ∈ (ProbComp.eval (emptySecrets.keyGen m)).support →
      keys.2 = [] :=
    fun m keys hk => List.length_eq_zero_iff.mp (empty_secret_width m keys hk)
  obtain ⟨B, _, hB⟩ := Probability.ControlTime.exists_withinControlProfile_of_isPPTOn observe_ppt
  exact le_antisymm
    (emptySecrets.publicKeyChainHybrid_zero_width_indistinguishableWithin depth hempty
      n B observe (hB n))
    zero_le

-- Plaintext-revealing refutation (fixed control profile refutes all `< 1` bounds) vs.
-- `leakyChainScheme`: at `k = 4, depth = 3, capacity = 1` the lifted upper bound is `1 / 2 < 1`,
-- while at `k = 2, D = 3` `anyTrueLinkTest` achieves exact advantage `37 / 64 > 1 / 2`.
example (n : ℕ) :
    (∃ B : Probability.ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0, ε n B < 1 →
        ¬ Game.IndistinguishableWithin
          (fun test m =>
            ProbComp.eval (Scheme.plaintextChainScheme.publicKeyChainHybrid m 2 2 >>= test m))
          (fun test m =>
            ProbComp.eval (Scheme.plaintextChainScheme.publicKeyChainHybrid m 2 0 >>= test m))
          Scheme.WithinKeyChainTestControl ε) ∧
    (∃ kC sC cC dC kG sG cG dG : ℕ,
      (Game.IndistinguishableWithin
        (fun test m =>
          ProbComp.eval ((Scheme.leakyChainScheme 4).publicKeyChainHybrid m 3 3 >>= test m))
        (fun test m =>
          ProbComp.eval ((Scheme.leakyChainScheme 4).publicKeyChainHybrid m 3 0 >>= test m))
        Scheme.WithinKeyChainTestControl
        fun m B =>
          (dyadicSize 3 : ℝ≥0) * (dyadicSize 1 : ℝ≥0) *
            ((fun _ _ => ((2 : ℝ≥0) ^ 4)⁻¹) m
              (Scheme.linkAdversaryControlProfile kC sC cC dC kG sG cG dG B))) ∧
        (dyadicSize 3 : ℝ≥0) * (dyadicSize 1 : ℝ≥0) * ((2 : ℝ≥0) ^ 4)⁻¹ = 1 / 2) ∧
    Game.advantage
      (ProbComp.eval
        ((Scheme.leakyChainScheme 2).publicKeyChainHybrid n 3 3 >>= Scheme.anyTrueLinkTest n))
      (ProbComp.eval
        ((Scheme.leakyChainScheme 2).publicKeyChainHybrid n 3 0 >>= Scheme.anyTrueLinkTest n)) =
      (37 / 64 : ℝ≥0) ∧
    (∃ B : Probability.ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ¬ Game.IndistinguishableWithin
        (fun test m =>
          ProbComp.eval ((Scheme.leakyChainScheme 2).publicKeyChainHybrid m 3 3 >>= test m))
        (fun test m =>
          ProbComp.eval ((Scheme.leakyChainScheme 2).publicKeyChainHybrid m 3 0 >>= test m))
        Scheme.WithinKeyChainTestControl (fun _ _ => 1 / 2)) := by
  have hencLeaky : IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
      (fun p => (Scheme.leakyChainScheme 4).encrypt p.1 p.2.1 p.2.2) :=
    Encryption.isPPTOn_leakyBitEncrypt 4
  have hwLeaky : ∀ m keys, keys ∈ (ProbComp.eval ((Scheme.leakyChainScheme 4).keyGen m)).support →
      keys.2.length = 1 := by
    intro m keys hk
    simp only [Scheme.leakyChainScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
    subst hk; rfl
  have hbound : (dyadicSize 3 : ℝ≥0) * (dyadicSize 1 : ℝ≥0) * ((2 : ℝ≥0) ^ 4)⁻¹ = 1 / 2 := by
    rw [show dyadicSize 3 = 4 from by decide, show dyadicSize 1 = 2 from by decide]
    norm_num
  have h1 : (1 : ℝ≥0) - ((2 : ℝ≥0) ^ 2)⁻¹ = 3 / 4 := tsub_eq_of_eq_add (by norm_num)
  have hexact : 1 - (1 - ((2 : ℝ≥0) ^ 2)⁻¹) ^ 3 = (37 / 64 : ℝ≥0) := by
    rw [h1]; exact tsub_eq_of_eq_add (by norm_num)
  have hlt : (1 / 2 : ℝ≥0) < 1 - (1 - ((2 : ℝ≥0) ^ 2)⁻¹) ^ 3 := by
    rw [hexact]; norm_num
  obtain ⟨Bp, hBp, hp⟩ := Scheme.not_publicKeyChainHybrid_indistinguishableWithin_plaintext
  obtain ⟨Bl, hBl, hl⟩ := Scheme.not_publicKeyChainHybrid_indistinguishableWithin_leaky
  obtain ⟨kC, sC, cC, dC, kG, sG, cG, dG, hconc⟩ :=
    Scheme.publicKeyChainHybrid_indistinguishableWithin
      (depth := fun _ => 3) (capacity := fun _ => 1)
      (Scheme.leakyChainScheme_indcpa_indistinguishableWithin 4)
      (Scheme.isPPTOn_leakyChainKeyGen 4) hencLeaky hwLeaky (fun _ => le_rfl)
      (by fun_prop) (by fun_prop)
  exact ⟨⟨Bp, hBp, fun ε hε => hp (depth := fun _ => 2) n (by decide) hε⟩,
    ⟨kC, sC, cC, dC, kG, sG, cG, dG, by simpa using hconc, hbound⟩,
    (Scheme.advantage_publicKeyChainHybrid_leaky_eq 2 n 3).trans hexact,
    ⟨Bl, hBl, hl 2 (depth := fun _ => 3) n hlt⟩⟩

end KeyChainConcreteSecurity

end CslibFrontierTests.Crypto.KeyChainSecurity

end
