/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.AggregateMAC.Concrete
import CslibFrontier.Crypto.Computational.Encryption.OFBMode.Concrete
import CslibFrontier.Crypto.Primitives.BlockCipher.LengthPrependedCBCMAC

/-!
# Tests for OFB Mode CPA Security and Length-Prepended CBC-MAC

Concrete evaluations, non-vacuity witnesses, and choice-free axiom audits for OFB mode
(block-level and uniform word-level) and length-prepended CBC-MAC.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.OFBAndLengthCBCMAC
open Cslib Cslib.Probability Cslib.Crypto

/-! ### OFB queries, block costs, and word-level keystream -/

/-- A valid left-or-right query: two messages of two 8-bit blocks each. -/
private def ofbQueryLR : BlockModeQuery 8 := ([0, 1], [1, 1])

/-- A query whose two messages differ in length. -/
private def ofbQueryUnequal : BlockModeQuery 8 := ([0], [1, 1])

/-- A valid query encrypts the selected message and costs its number of blocks. -/
example : blockModeSelect 2 true ofbQueryLR = [1, 1] ∧
    blockModeSelect 2 false ofbQueryLR = [0, 1] ∧ blockModeBlocks 2 ofbQueryLR = 2 := by
  decide

/-- Messages of different lengths, or longer than the per-query limit, encrypt the empty message
and cost nothing. -/
example : blockModeSelect 2 true ofbQueryUnequal = [] ∧ blockModeBlocks 2 ofbQueryUnequal = 0 ∧
    blockModeSelect 1 false ofbQueryLR = [] ∧ blockModeBlocks 1 ofbQueryLR = 0 := by
  decide

/-- Toy XOR family on bit lists for checking `ofbWordKeystream`. -/
private def xorWordFamily (key query : List Bool) : List Bool := List.zipWith xor key query

/-- The chain from `[false, false]` under key `[true, false]` alternates between
`[true, false]` and `[false, false]`. -/
example : ofbWordKeystream xorWordFamily 2 [true, false] [false, false] 3 =
    [true, false, false, false, true, false] := by
  decide

/-! ### A concrete adversary for the OFB bounds -/

/-- A one-query adversary: it asks `ofbQueryLR` and outputs `true` when the first ciphertext
block is zero. -/
private def ofbOneQueryAdversary : BlockModeAdversary 8 := do
  let r ← ProbOracleComp.query (spec := BlockModeSpec 8) ofbQueryLR
  return decide (r.2.head? = some 0)

/-- The adversary asks for two blocks in total, with at most two blocks per query. -/
private theorem isCostBounded_ofbOneQueryAdversary :
    OracleComp.IsCostBounded (blockModeCost 2) ofbOneQueryAdversary 2 := by
  unfold ofbOneQueryAdversary ProbOracleComp.query
  exact OracleComp.IsCostBounded.mono
    (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query (Sum.inr ofbQueryLR)) fun _ =>
      OracleComp.IsCostBounded.pure _ 0)
    (by decide)

/-- The keyed function `F k x = k + x` on 8-bit blocks. -/
private def xorKeyed (k x : BitString 8) : BitString 8 := k + x

/-- With a uniform random function on 8-bit blocks, the adversary's view is within
`2 · (2 + 2) / 2 ^ 8 = 1 / 32` of the ideal experiment. -/
example :
    (Game.advantage
        (ProbComp.eval (PRF.idealExperiment (ofbReduction 2 false ofbOneQueryAdversary)))
        (ProbComp.eval (blockModeIdealExperiment 2 ofbOneQueryAdversary)) : ℝ) ≤ 1 / 32 :=
  (advantage_idealExperiment_ofbReduction_le 2 false isCostBounded_ofbOneQueryAdversary).trans_eq
    (by norm_num)

/-- OFB mode with a uniform random function on 8-bit blocks: the adversary's left-or-right
advantage is at most `2 · 2 · (2 + 2) / 2 ^ 8 = 1 / 16`. -/
example :
    (Game.advantage
        (ofbCpaGame (fun f : BitString 8 → BitString 8 => f) 2 false ofbOneQueryAdversary)
        (ofbCpaGame (fun f : BitString 8 → BitString 8 => f) 2 true ofbOneQueryAdversary) :
      ℝ) ≤ 1 / 16 :=
  (advantage_ofbCpaGame_randomFunction_le 2 isCostBounded_ofbOneQueryAdversary).trans_eq
    (by norm_num)

/-- OFB mode with the keyed function `xorKeyed`: the left-or-right advantage is at most the two
PRF advantages plus `1 / 16`. -/
example :
    (Game.advantage (ofbCpaGame xorKeyed 2 false ofbOneQueryAdversary)
        (ofbCpaGame xorKeyed 2 true ofbOneQueryAdversary) : ℝ) ≤
      PRF.advantage xorKeyed (ofbReduction 2 false ofbOneQueryAdversary) +
        PRF.advantage xorKeyed (ofbReduction 2 true ofbOneQueryAdversary) + 1 / 16 :=
  (advantage_ofbCpaGame_le xorKeyed 2 isCostBounded_ofbOneQueryAdversary).trans_eq
    (by norm_num)

/-! ### Length-prepended CBC-MAC -/

/-- The length encoding used below. -/
private def encode83 : Fin (3 + 1) → BitString 8 := blockCountBlock (by norm_num)

/-- The one-block message whose block is all ones. -/
private def lpMsgOne : LengthPrependedInput 8 3 := ⟨⟨1, by decide⟩, ![1]⟩

/-- The two-block message with blocks all ones, then all zeros. It extends `lpMsgOne`. -/
private def lpMsgTwo : LengthPrependedInput 8 3 := ⟨⟨2, by decide⟩, ![1, 0]⟩

/-- The empty message. -/
private def lpMsgEmpty : LengthPrependedInput 8 3 := ⟨⟨0, by decide⟩, ![]⟩

/-- Without length prepending, the block list of `lpMsgOne` is a prefix of that of `lpMsgTwo`,
so these inputs are not prefix-free for basic CBC-MAC. -/
example : lengthPrependedBlocks lpMsgOne <+: lengthPrependedBlocks lpMsgTwo :=
  ⟨[0], by decide⟩

/-- Length prepending puts the encoded block count in front of the message blocks. -/
example : cbcInputBlocks (prependLength encode83 lpMsgTwo) = [encode83 ⟨2, by decide⟩, 1, 0] := by
  rw [cbcInputBlocks_prependLength]
  rfl

/-- With length prepending, the input for `lpMsgOne` is no longer a prefix of the input for
`lpMsgTwo`. -/
example : ¬(cbcInputBlocks (prependLength encode83 lpMsgOne)).IsPrefix
    (cbcInputBlocks (prependLength encode83 lpMsgTwo)) :=
  not_isPrefix_prependLength (blockCountBlock_injective _) (by decide)

/-- Length-prepended CBC-MAC of `lpMsgTwo` chains the blocks `1, 0` from the image of the encoded
block count. -/
example (g : BitString 8 → BitString 8) :
    lengthPrependedCbcMac g encode83 lpMsgTwo = g (g (g (encode83 ⟨2, by decide⟩) + 1) + 0) := by
  rw [lengthPrependedCbcMac_eq]
  rfl

/-- An adaptive two-query distinguisher: it asks `lpMsgOne`, then asks `lpMsgTwo` if the tag is
zero and the empty message otherwise. -/
private def lpTree : OracleComp (LengthPrependedSpec 8 3) Bool := do
  let t ← OracleComp.query lpMsgOne
  if t = 0 then
    let t' ← OracleComp.query lpMsgTwo
    return decide (t' = 0)
  else
    let t' ← OracleComp.query lpMsgEmpty
    return decide (t' = t)

/-- The distinguisher makes at most two queries on every path. -/
private theorem isQueryBounded_lpTree : OracleComp.IsQueryBounded lpTree 2 := by
  refine .liftBind (n := 1) lpMsgOne _ fun t => ?_
  split
  · exact .liftBind (n := 0) lpMsgTwo _ fun _ => .pure _ 0
  · exact .liftBind (n := 0) lpMsgEmpty _ fun _ => .pure _ 0

/-- Non-vacuous instance of the length-prepended CBC-MAC uniform-random-function step (#6046): two
queries of at most three 8-bit blocks give `2 ^ 2 · (3 + 1) ^ 2 / (2 · 2 ^ 8) = 1 / 8`. -/
example :
    |lengthPrependedUniformFunctionSuccess encode83 (PMF.pure lpTree) -
        lengthPrependedIdealSuccess 8 3 (PMF.pure lpTree)| ≤ 1 / 8 :=
  (abs_lengthPrependedUniformFunctionSuccess_sub_lengthPrependedIdealSuccess_le 8 2 3
      (blockCountBlock_injective _) (PMF.pure lpTree) fun tree htree => by
        have hEq : tree = lpTree :=
          (PMF.mem_support_pure_iff _ _).1 ((PMF.mem_support_iff _ _).2 htree)
        subst hEq
        exact isQueryBounded_lpTree).trans_eq
    (by norm_num)

/-! ### Axiom audits for the choice-free combinatorial results -/

/-- info: 'Cslib.Crypto.length_blockModeSelect' depends on axioms: [propext] -/
#guard_msgs in
#print axioms length_blockModeSelect
/-- info: 'Cslib.Crypto.run_ofbChainQueries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms run_ofbChainQueries

/-- Ordinary external `module` clients can unfold all four newly exposed definitions in
`OFBMode.Uniform` (`ofbWordEncrypt`, `ofbWordDecrypt`, `ofbKeystreamStep`, and
`ofbKeystreamQueries`) by `rfl`. -/
example (family : List Bool → List Bool → List Bool) (n blocks : ℕ)
    (state : List Bool × List Bool) (iv : List Bool) :
    ofbWordEncrypt family = ivStreamEncrypt (ofbWordKeystream family) ∧
    ofbWordDecrypt family = ivStreamDecrypt (ofbWordKeystream family) ∧
    ofbKeystreamStep n state =
      ((fun y => (y, state.2 ++ y)) <$>
        (List.take n <$> ProbOracleComp.query ((), state.1))) ∧
    ofbKeystreamQueries n iv blocks =
      (Prod.snd <$> OracleComp.iterate blocks (ofbKeystreamStep n) (iv, [])) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### Concrete OFB fixed-point witness and query-only non-vacuity -/

/-- Against a truly uniform random function on `8`-bit blocks, the `2`-block fixed-point
distinguisher achieves exact advantage `1 / 256` (`isCostBounded_ofbFixedPointAdversary`). -/
example :
    OracleComp.IsCostBounded (blockModeCost 2) (ofbFixedPointAdversary 8) 2 ∧
      Game.advantage
          (ofbCpaGame (fun f : BitString 8 → BitString 8 => f) 2 false (ofbFixedPointAdversary 8))
          (ofbCpaGame (fun f : BitString 8 → BitString 8 => f) 2 true (ofbFixedPointAdversary 8)) =
        1 / 256 := by
  refine ⟨isCostBounded_ofbFixedPointAdversary, ?_⟩
  rw [advantage_ofbCpaGame_randomFunction_fixedPoint_eq (by decide) (by decide)]
  norm_num

/-- Unconditional non-vacuity witness for `ofbWord_indistinguishableWithin_queries` without
`Negligible`: reusing `AggregateMAC.prf_aggXorFamily_indistinguishableWithin_oneQuery`, the
`1`-query-perfect XOR mask `AggregateMAC.aggXorFamily` yields CPA advantage strictly below `1` at
`(n, Q, B) = (8, 1, 1)` against `ofbWordSingleBlockAdversary`, while
`OFBWithinQueries 0 (1, 1) ofbWordSingleBlockAdversary` also holds at `n = 0`. -/
example :
    OFBWithinQueries 0 (1, 1) ofbWordSingleBlockAdversary ∧
      Game.advantage
          (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
            (ofbWordEncrypt AggregateMAC.aggXorFamily) ofbWordSingleBlockAdversary
            false 8))
          (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
            (ofbWordEncrypt AggregateMAC.aggXorFamily) ofbWordSingleBlockAdversary
            true 8)) < 1 := by
  have hPRF : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id AggregateMAC.aggXorFamily adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      Game.WithinQueries (fun _ q => if q ≤ 1 then (0 : NNReal) else 1) := by
    intro n q adversary hq
    by_cases hq1 : q ≤ 1
    · simpa only [hq1, ↓reduceIte] using
        AggregateMAC.prf_aggXorFamily_indistinguishableWithin_oneQuery n q adversary ⟨hq1, hq⟩
    · simp only [hq1, ↓reduceIte]
      exact Game.advantage_le_one _ _
  have hind :=
    ofbWord_indistinguishableWithin_queries AggregateMAC.length_aggXorFamily hPRF
  have hbound := hind 8 (1, 1) ofbWordSingleBlockAdversary
    (ofbWithinQueries_ofbWordSingleBlockAdversary 8)
  refine ⟨ofbWithinQueries_ofbWordSingleBlockAdversary 0, hbound.trans_lt ?_⟩
  simp only [Nat.mul_one, le_refl, ↓reduceIte, mul_zero, zero_add, ofbBlockCollisionError]
  exact (div_lt_one (by exact_mod_cast (by decide : 0 < 2 ^ 8))).mpr
    (by exact_mod_cast (by decide : 2 * (1 * 1) * (1 * 1 + 1) < 2 ^ 8))

end CslibFrontierTests.Crypto.OFBAndLengthCBCMAC
