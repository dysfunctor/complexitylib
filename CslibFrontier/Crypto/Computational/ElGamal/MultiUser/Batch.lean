/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.ElGamal.ProbComp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Tight Batch Multi-User, Multi-Challenge ElGamal IND-CPA Security

Original Lean formalization of batch multi-user, multi-challenge IND-CPA security for
multiplicative group-element ElGamal over any `DecodablePrimeOrderGroupFamily`, building on the
Multi-DDH (I) random self-reduction of [BonehShoup2023] (Section 10.11, Exercises 10.8, 10.9, and
10.11, pp. 425–426) and the single-user group-element ElGamal formulation of `ElGamal.Decodable`
([BonehShoup2023], Section 11.5, Exercise 11.5(a), p. 459), alongside the closest textbook
formulation in [BonehShoup2023] (Exercise 11.11, pp. 461–462, using Exercise 10.11; unlike
Exercise 11.11's adaptive multi-key oracle, this module formalizes the explicit batch-only
restriction with a total `challenges n` cap and explicit `ProbComp` sampling error), alongside
[BellareBoldyrevaMicali2000] as background motivation for tight multi-user IND-CPA security.

This module provides:
* Typed adversary interface records (`MultiUserPKInput`, `MultiUserChallengeQuery`,
  `MultiUserChoiceOut`, `MultiUserGuessInput`) with named `enc_structure` encodings.
* **Batch multi-user, multi-challenge IND-CPA (`MultiUserBatchAdversary`):** a two-stage closed
  adversary `(choose, guess)` receives `users n` independent public keys, outputs up to
  `challenges n` challenge triples `(userIdx, m₀, m₁)` validated on the fly via `F.isElem`, and
  distinguishes all resulting left/right ciphertexts. We prove an unconditional factor-`1` tight
  reduction to `MultiDDH` and `DDH` (with factor `2` on
  left-vs-right two-world `Game.advantage` and zero `users n * challenges n` hybrid loss),
  bridge via `F.sampleExp` and `F.elGamalEncryptProb` with additive loss
  `(users n + challenges n) / 2 ^ n` per world (`advantage_multiUserBatchProbGame_le_ddh`), and
  obtain uniform strict-PPT asymptotic security (`DDH.multiUserBatchProb_indcpa`).

## Scope and modeling differences

* Messages are encoded group elements (`F.Carrier d`), validated by `F.isElem` (matching
  `ElGamal.Decodable`), rather than arbitrary bit-strings via Hashed ElGamal.
* Executable `ProbComp` endpoints (`multiUserBatchProbGame`) sample user keys with `F.sampleExp`
  and encrypt with `F.elGamalEncryptProb` for a deterministic group-description schedule
  `d : ℕ → F.Desc`, incurring explicit `(users n + challenges n) / 2 ^ n` sampling error per world.
* Internally, the reduction bridges via an exact-uniform intermediate game drawing exponents from
  `PMF.uniformOfFintype (ZMod (F.order d))` before paying `(users n + challenges n) / 2 ^ n`
  sampling error.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.MultiUserPKInput`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.MultiUserChallengeQuery`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.MultiUserChoiceOut`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.MultiUserGuessInput`: typed adversary interface
  records with named `enc_structure` encodings.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.MultiUserBatchAdversary`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserBatchProbGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.batchToMultiDDH`: batch adversary interface,
  executable `ProbComp` batch IND-CPA game, and `MultiDDH` reduction.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserBatchProb_indcpa`: uniform strict-PPT
  IND-CPA security of executable `multiUserBatchProbGame` under `DDH`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_multiUserBatchProbGame_le_ddh`:
  unconditional tight concrete advantage bound from the executable `ProbComp` batch game to
  single-instance `DDH`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.11, Exercises 10.8, 10.9, and 10.11 (pp. 425–426);
  Section 11.5, Exercise 11.5(a) (p. 459); Exercise 11.11 (pp. 461–462, adaptive multi-key
  counterpart using Exercise 10.11).
* [M. Bellare, A. Boldyreva, S. Micali, *Public-Key Encryption in a Multi-User Setting: Security
  Proofs and Improvements*, EUROCRYPT 2000][BellareBoldyrevaMicali2000], background motivation for
  tight multi-user ElGamal IND-CPA security under DDH.
-/

public section

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Game PrimeOrderGroupFamily
open scoped ENNReal NNReal

section Encodings

/-- First-stage input to a batch multi-user ElGamal adversary: unary security parameter, public
group description `d`, and `users n` public keys `List (F.Carrier d)`. -/
structure MultiUserPKInput (F : PrimeOrderGroupFamily) where
  /-- The unary security parameter. -/
  secParam : ℕ
  /-- The group parameters. -/
  groupParameters : F.Desc
  /-- Public keys of all users. -/
  publicKeys : List (F.Carrier groupParameters)

/-- Encoding of `MultiUserPKInput`: unary `secParam`, group parameters `F.encDesc`, and the
framed list of encoded group-element public keys (`F.encode groupParameters`), with each
field except the last framed (`encMultiUserPKInput_apply`). -/
enc_structure encMultiUserPKInput (F : PrimeOrderGroupFamily) :
    MultiUserPKInput F where
  secParam : encUnary,
  groupParameters : F.encDesc,
  publicKeys : (encList ⟨F.encode groupParameters, F.encode_injective groupParameters⟩) using
    ((encList ⟨F.encode groupParameters, F.encode_injective groupParameters⟩).injective)

/-- A single left/right multi-user encryption challenge query `(userIdx, leftMsg, rightMsg)`. -/
structure MultiUserChallengeQuery where
  /-- Target user index `i < users n` in binary. -/
  userIdx : ℕ
  /-- Left challenge message word. -/
  leftMsg : List Bool
  /-- Right challenge message word. -/
  rightMsg : List Bool

/-- Encoding of `MultiUserChallengeQuery`: binary `userIdx` (`encNat`), `leftMsg` (`encBits`),
and `rightMsg` (`encBits`), with each field except the last framed
(`encMultiUserChallengeQuery_apply`). -/
enc_structure encMultiUserChallengeQuery : MultiUserChallengeQuery where
  userIdx : encNat,
  leftMsg : encBits,
  rightMsg : encBits

/-- Output of the batch adversary's choice phase: challenge queries and private state word. -/
structure MultiUserChoiceOut where
  /-- List of left/right challenge queries. -/
  queries : List MultiUserChallengeQuery
  /-- Opaque state forwarded to `guess`. -/
  advState : List Bool

/-- Encoding of `MultiUserChoiceOut`: framed list of `MultiUserChallengeQuery` (`encList
encMultiUserChallengeQuery`) followed by unframed `advState` (`encBits`)
(`encMultiUserChoiceOut_apply`). -/
enc_structure encMultiUserChoiceOut : MultiUserChoiceOut where
  queries : (encList encMultiUserChallengeQuery),
  advState : encBits

/-- Second-stage input to a batch multi-user ElGamal adversary: unary security parameter, saved
state, and encoded challenge ciphertexts. -/
structure MultiUserGuessInput where
  /-- The unary security parameter. -/
  secParam : ℕ
  /-- State saved from the choice phase. -/
  advState : List Bool
  /-- List of encoded challenge ciphertexts. -/
  ciphertexts : List (List Bool)

/-- Encoding of `MultiUserGuessInput`: unary `secParam`, `advState` (`encBits`), and framed list
of ciphertext words (`encList encBits`), with each field except the last framed
(`encMultiUserGuessInput_apply`). -/
enc_structure encMultiUserGuessInput : MultiUserGuessInput where
  secParam : encUnary,
  advState : encBits,
  ciphertexts : (encList encBits)

end Encodings

section SharedHelpers

private theorem elemGuard_eq_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (m : List Bool) (hm : F.isElem (d, m) = true) :
    ∃ x : ZMod (F.order d), m = F.encode d (x • F.generator d) := by
  obtain ⟨y, _, hy⟩ := F.exists_decode_eq_some_of_isElem hm
  obtain ⟨x, rfl⟩ := F.smul_generator_surjective d y
  exact ⟨x, hy.symm⟩

-- Raw-view helpers for dependent Multi-DDH inputs

/-- Decoded/raw view of a `PrimeOrderGroupFamily.MultiDDHInput` with encoded group-element
blocks. -/
structure RawMultiDDHInput (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter `n`. -/
  secParam : ℕ
  /-- Group parameters `d`. -/
  groupParameters : F.Desc
  /-- Encoded Multi-DDH user blocks `(pk, [(u_j, v_j)])`. -/
  rawBlocks : List (List Bool × List (List Bool × List Bool))

/-- Bit-for-bit encoding of `RawMultiDDHInput F` matching `encProd encUnary (encProd F.encDesc
(encList (encProd encBits (encList (encProd encBits encBits)))))`: framed unary `secParam`, framed
`F.encDesc` `groupParameters`, then `rawBlocks`. -/
enc_structure encRawMultiDDHInput (F : PrimeOrderGroupFamily) :
    RawMultiDDHInput F where
  secParam : encUnary,
  groupParameters : F.encDesc,
  rawBlocks : (encList (encProd encBits (encList (encProd encBits encBits))))

/-- Structured post-choice input for `batchPostChooseDet` carrying a `RawMultiDDHInput` and the
adversary's `MultiUserChoiceOut`. -/
structure RawBatchPostIn (F : PrimeOrderGroupFamily) where
  /-- Raw Multi-DDH input `(secParam, groupParameters, rawBlocks)`. -/
  raw : RawMultiDDHInput F
  /-- Adversary's choice-stage output `(queries, advState)`. -/
  choice : MultiUserChoiceOut

/-- Bit-for-bit encoding of `RawBatchPostIn F` matching
`encProd (encRawMultiDDHInput F) encMultiUserChoiceOut`: framed `encRawMultiDDHInput F` `raw`,
then `encMultiUserChoiceOut` `choice`. -/
enc_structure encRawBatchPostIn (F : PrimeOrderGroupFamily) : RawBatchPostIn F where
  raw : (encRawMultiDDHInput F),
  choice : encMultiUserChoiceOut

/-- Structured per-query step input `(post, query, queryIdx)` for building batch challenge
ciphertexts in `computableInPolyTime_batchPostChooseDet`. -/
private structure BatchQueryStepIn (F : PrimeOrderGroupFamily) where
  /-- Outer post-choice context carrying raw blocks and group parameters. -/
  post : RawBatchPostIn F
  /-- Current challenge query `(userIdx, leftMsg, rightMsg)`. -/
  query : MultiUserChallengeQuery
  /-- Unary position `k` of `query` in `post.choice.queries`. -/
  queryIdx : ℕ

/-- Bit-for-bit encoding of `BatchQueryStepIn F` matching `encProd (encRawBatchPostIn F)
(encProd encMultiUserChallengeQuery encUnary)`: framed `encRawBatchPostIn F` `post`, framed
`encMultiUserChallengeQuery` `query`, then unary `queryIdx`. -/
private enc_structure encBatchQueryStepIn (F : PrimeOrderGroupFamily) :
    BatchQueryStepIn F where
  post : (encRawBatchPostIn F),
  query : encMultiUserChallengeQuery,
  queryIdx : encUnary

/-- Encode every group element in a list of Multi-DDH user blocks under `F.encode d`. -/
@[expose] def encodeMultiDDHBlocks (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (blocks : List (F.Carrier d × List (F.Carrier d × F.Carrier d))) :
    List (List Bool × List (List Bool × List Bool)) :=
  blocks.map fun b =>
    (F.encode d b.1, b.2.map fun pr => (F.encode d pr.1, F.encode d pr.2))

/-- Project a `F.MultiDDHInput` to its bitstring-encoded `RawMultiDDHInput` view. -/
@[expose] def rawMultiDDHInput (F : DecodablePrimeOrderGroupFamily) (x : F.MultiDDHInput) :
    RawMultiDDHInput F.toPrimeOrderGroupFamily :=
  ⟨x.secParam, x.groupParameters, encodeMultiDDHBlocks F x.groupParameters x.blocks⟩

/-- Projecting `F.MultiDDHInput` to `RawMultiDDHInput` is bit-for-bit identical in polytime. -/
theorem computableInPolyTime_rawMultiDDHInput (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (rawMultiDDHInput F) F.encMultiDDHInput
      (encRawMultiDDHInput F.toPrimeOrderGroupFamily) :=
  ComputableInPolyTime.of_eq fun x => by
    simp [rawMultiDDHInput, encodeMultiDDHBlocks, F.encMultiDDHInput_apply,
      encRawMultiDDHInput_apply, encRawMultiDDHInputFields, encProd_apply,
      F.encList_encMultiDDHBlock]

/-- Extract the `MultiUserPKInput` view from a `F.MultiDDHInput`. -/
@[expose] def multiDDHPKInput (F : DecodablePrimeOrderGroupFamily) (x : F.MultiDDHInput) :
    MultiUserPKInput F.toPrimeOrderGroupFamily :=
  ⟨x.secParam, x.groupParameters, x.blocks.map Prod.fst⟩

/-- Extracting `multiDDHPKInput` from `F.MultiDDHInput` runs in polynomial time. -/
theorem computableInPolyTime_multiDDHPKInput (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (multiDDHPKInput F) F.encMultiDDHInput
      (encMultiUserPKInput F.toPrimeOrderGroupFamily) :=
  ((by polytime : ComputableInPolyTime
      (fun p : RawMultiDDHInput F.toPrimeOrderGroupFamily =>
        (p.secParam, p.groupParameters, p.rawBlocks.map Prod.fst))
      (encRawMultiDDHInput F.toPrimeOrderGroupFamily) _).comp
    (computableInPolyTime_rawMultiDDHInput F)).of_enc_eq fun x => by
    simp [multiDDHPKInput, rawMultiDDHInput, encodeMultiDDHBlocks,
      encMultiUserPKInput_apply, encProd_apply, encList_eq_encList_bits_map,
      List.map_map, Function.comp_def]

end SharedHelpers

section BatchDefinitions

variable (F : DecodablePrimeOrderGroupFamily)

/-- Two-stage closed adversary in the batch multi-user, multi-challenge ElGamal IND-CPA game:
`choose` sees `users n` public keys and outputs challenge triples `(userIdx, m₀, m₁)` plus saved
state `advState`; `guess` sees `advState` and all resulting ciphertexts and outputs a bit. -/
structure MultiUserBatchAdversary (F : PrimeOrderGroupFamily) where
  /-- First stage producing challenge queries and saved state. -/
  choose : ℕ → (d : F.Desc) → List (F.Carrier d) → ProbComp MultiUserChoiceOut
  /-- Second stage distinguishing the challenge ciphertexts. -/
  guess : ℕ → List Bool → List (List Bool) → ProbComp Bool

/-- Uniform strict-PPT predicate on a `MultiUserBatchAdversary`. -/
@[expose] def MultiUserBatchAdversary.IsPPT {F : PrimeOrderGroupFamily}
    (A : MultiUserBatchAdversary F) : Prop :=
  IsPPTOn (encMultiUserPKInput F) encMultiUserChoiceOut
      (fun x => A.choose x.secParam x.groupParameters x.publicKeys) ∧
    IsPPTOn encMultiUserGuessInput encBool
      (fun x => A.guess x.secParam x.advState x.ciphertexts)

/-- On-the-fly admissibility check for batch multi-user queries: at most `q` queries, each
targeting user `i < u` with valid group-element messages checked by `F.isElem`. -/
@[expose] def batchQueriesValid (u q : ℕ) (d : F.Desc)
    (queries : List MultiUserChallengeQuery) : Bool :=
  decide (queries.length ≤ q) &&
    queries.all fun qry =>
      decide (qry.userIdx < u) && F.isElem (d, qry.leftMsg) && F.isElem (d, qry.rightMsg)

/-- Checking batch challenge-query admissibility runs in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_batchQueriesValid {α : Type} {enc : α ↪ List Bool}
    {u q : α → ℕ} {d : α → F.Desc} {queries : α → List MultiUserChallengeQuery}
    (hu : ComputableInPolyTime u enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hqueries : ComputableInPolyTime queries enc (encList encMultiUserChallengeQuery)) :
    ComputableInPolyTime (fun x => F.batchQueriesValid (u x) (q x) (d x) (queries x))
      enc encBool := by
  have hlt : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × MultiUserChallengeQuery => decide (p.2.userIdx < p.1.1))
      (encProd (encProd encUnary F.encDesc) encMultiUserChallengeQuery) encBool :=
    ComputableInPolyTime.binary_lt' (by polytime)
      (ComputableInPolyTime.unary_to_binary.comp (by polytime))
  have htest : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × MultiUserChallengeQuery =>
        decide (p.2.userIdx < p.1.1) && F.isElem (p.1.2, p.2.leftMsg) &&
          F.isElem (p.1.2, p.2.rightMsg))
      (encProd (encProd encUnary F.encDesc) encMultiUserChallengeQuery) encBool := by
    polytime
  have hlen : ComputableInPolyTime (fun x => decide ((queries x).length ≤ q x)) enc encBool :=
    ComputableInPolyTime.unary_le'
      ((ComputableInPolyTime.length encMultiUserChallengeQuery).comp hqueries) hq
  exact ComputableInPolyTime.bool_and.comp
    (hlen.prod (ComputableInPolyTime.allWith htest (hu.prod hd) hqueries))

/-- Compute left (`bit = false`) or right (`bit = true`) challenge ciphertexts for `queries`
given public keys `pks` and challenge exponents `β` (returning `[]` when `queries = []`). -/
private def batchChallengeCts (bit : Bool) (d : F.Desc) (pks : List (F.Carrier d))
    (queries : List MultiUserChallengeQuery) (β : List (ZMod (F.order d))) : List (List Bool) :=
  queries.zipIdx.map fun (qry, k) =>
    let u := pks.getD qry.userIdx 0
    let b := β.getD k 0
    let msg := if bit then qry.rightMsg else qry.leftMsg
    encProd encBits encBits (F.encode d (b • F.generator d), F.add (d, F.encode d (b • u), msg))

/-- Ideal exact-uniform batch multi-user, multi-challenge ElGamal IND-CPA game. -/
private noncomputable def multiUserBatchGame (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily)
    (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (users n)
  let pks := List.ofFn fun i => α i • F.generator d
  let out ← ProbComp.eval (A.choose n d pks)
  if F.batchQueriesValid (users n) (challenges n) d out.queries then
    let β ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) out.queries.length
    let cts := F.batchChallengeCts bit d pks out.queries (List.ofFn β)
    ProbComp.eval (A.guess n out.advState cts)
  else
    PMF.pure false

/-- Concrete `ProbComp` batch multi-user, multi-challenge ElGamal IND-CPA game using `sampleExp`
keys and `F.elGamalEncryptProb` for every challenge query. -/
@[expose] noncomputable def multiUserBatchProbGame (d : ℕ → F.Desc)
    (users challenges : ℕ → ℕ) (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily)
    (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let α ← OracleComp.replicate (users n) (F.sampleExp n (d n))
  let pks := α.map fun a => (a : ZMod (F.order (d n))) • F.generator (d n)
  let out ← A.choose n (d n) pks
  if F.batchQueriesValid (users n) (challenges n) (d n) out.queries then
    let cts ← out.queries.mapM fun qry =>
      let pk := encProd F.encDesc encBits (d n, F.encode (d n) (pks.getD qry.userIdx 0))
      let msg := if bit then qry.rightMsg else qry.leftMsg
      F.elGamalEncryptProb (fun _ m => m) d n pk msg
    A.guess n out.advState cts
  else
    return false

/-- Deterministic post-choice validation and ciphertext computation for `batchToMultiDDH`. -/
def batchPostChooseDet (users challenges : ℕ → ℕ) (bit : Bool)
    (p : RawBatchPostIn F.toPrimeOrderGroupFamily) : Bool × MultiUserGuessInput :=
  let n := p.raw.secParam
  let d := p.raw.groupParameters
  let rawBlocks := p.raw.rawBlocks
  let out := p.choice
  let ok := rawBlocks.length == users n &&
    rawBlocks.all (fun b => b.2.length == challenges n) &&
    F.batchQueriesValid (users n) (challenges n) d out.queries
  let cts := if ok then
    out.queries.zipIdx.map fun (qry, k) =>
      let pair := (rawBlocks.getD qry.userIdx ([], [])).2.getD k ([], [])
      let msg := if bit then qry.rightMsg else qry.leftMsg
      encProd encBits encBits (pair.1, F.add (d, pair.2, msg))
  else []
  (ok, ⟨n, if ok then out.advState else [], cts⟩)

/-- Multi-DDH distinguisher realizing the tight factor-`1` batch multi-user reduction (after
[BonehShoup2023], Exercises 10.11 and 11.11, and [BellareBoldyrevaMicali2000]). -/
@[expose] noncomputable def batchToMultiDDH (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (bit : Bool) :
    F.toPrimeOrderGroupFamily.MultiDDHDistinguisher :=
  fun n d blocks => do
    let pks := blocks.map Prod.fst
    let out ← A.choose n d pks
    let q := F.batchPostChooseDet users challenges bit
      ⟨⟨n, d, encodeMultiDDHBlocks F d blocks⟩, out⟩
    let ans ← A.guess q.2.secParam q.2.advState q.2.ciphertexts
    return q.1 && ans

end BatchDefinitions

section BatchReductions

variable {F : DecodablePrimeOrderGroupFamily}

attribute [local fun_prop]
  encRawBatchPostIn_raw_polyTime encRawBatchPostIn_choice_polyTime encRawBatchPostIn_mk_polyTime
  encBatchQueryStepIn_post_polyTime encBatchQueryStepIn_query_polyTime
  encBatchQueryStepIn_queryIdx_polyTime

/-- `F.batchPostChooseDet` runs in deterministic polynomial time when `users` and `challenges`
are polynomial-time computable in unary. -/
theorem computableInPolyTime_batchPostChooseDet (F : DecodablePrimeOrderGroupFamily)
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) (bit : Bool) :
    ComputableInPolyTime (F.batchPostChooseDet users challenges bit)
      (encRawBatchPostIn F.toPrimeOrderGroupFamily) (encProd encBool encMultiUserGuessInput) := by
  let encIn := encRawBatchPostIn F.toPrimeOrderGroupFamily
  let encStep := encBatchQueryStepIn F.toPrimeOrderGroupFamily
  have hraw := encRawBatchPostIn_raw_polyTime F.toPrimeOrderGroupFamily .id'
  have hsec := encRawMultiDDHInput_secParam_polyTime F.toPrimeOrderGroupFamily hraw
  have hrb := encRawMultiDDHInput_rawBlocks_polyTime F.toPrimeOrderGroupFamily hraw
  have hlen1 := ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length_list _).comp hrb)
    (husers.comp hsec)
  have htest : ComputableInPolyTime
      (fun q : ℕ × (List Bool × List (List Bool × List Bool)) => q.2.2.length == q.1)
      (encProd encUnary (encProd encBits (encList (encProd encBits encBits)))) encBool :=
    ComputableInPolyTime.unary_beq (by polytime) (by polytime)
  have hlen2 := ComputableInPolyTime.allWith htest (hchallenges.comp hsec) hrb
  have hok : ComputableInPolyTime
      (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily =>
        p.raw.rawBlocks.length == users p.raw.secParam &&
          p.raw.rawBlocks.all (fun b => b.2.length == challenges p.raw.secParam) &&
          F.batchQueriesValid (users p.raw.secParam) (challenges p.raw.secParam)
            p.raw.groupParameters p.choice.queries)
      encIn encBool := by polytime
  have hblk : ComputableInPolyTime
      (fun q : BatchQueryStepIn F.toPrimeOrderGroupFamily =>
        q.post.raw.rawBlocks.getD q.query.userIdx ([], []))
      encStep (encProd encBits (encList (encProd encBits encBits))) :=
    ComputableInPolyTime.listGetD_binary ([], []) (by fun_prop) (by polytime)
  have hpr := ComputableInPolyTime.listGetDWithInput hblk.snd'
    (encBatchQueryStepIn_queryIdx_polyTime F.toPrimeOrderGroupFamily .id') ([], [])
  have hmsg : ComputableInPolyTime
      (fun q : BatchQueryStepIn F.toPrimeOrderGroupFamily =>
        if bit then q.query.rightMsg else q.query.leftMsg)
      encStep encBits := by cases bit <;> polytime
  have hstepStruct := ComputableInPolyTime.encoding_comp
    (hpr.fst'.prod (F.computableInPolyTime_add_comp
      (encRawMultiDDHInput_groupParameters_polyTime F.toPrimeOrderGroupFamily
        (encRawBatchPostIn_raw_polyTime F.toPrimeOrderGroupFamily
          (encBatchQueryStepIn_post_polyTime F.toPrimeOrderGroupFamily .id')))
      hpr.snd' hmsg))
  have hstep := hstepStruct.comp
    (ComputableInPolyTime.of_eq
      (encIn := encProd encIn (encProd encMultiUserChallengeQuery encUnary))
      (f := fun (post, (qry, k)) => (⟨post, qry, k⟩ : BatchQueryStepIn F.toPrimeOrderGroupFamily))
      fun (_, (_, _)) => by
        simp only [encStep, encIn, encBatchQueryStepIn_apply, encBatchQueryStepInFields,
          encProd_apply])
  have hcts := ComputableInPolyTime.mapWithInput
    (f := fun (p : RawBatchPostIn F.toPrimeOrderGroupFamily)
        (qk : MultiUserChallengeQuery × ℕ) =>
      let pair := (p.raw.rawBlocks.getD qk.1.userIdx ([], [])).2.getD qk.2 ([], [])
      encProd encBits encBits (pair.1, F.add (p.raw.groupParameters, pair.2,
        if bit then qk.1.rightMsg else qk.1.leftMsg)))
    (by fun_prop : ComputableInPolyTime
      (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.choice.queries.zipIdx) encIn _)
    (hstep.of_enc_eq fun ⟨_, _, _⟩ => rfl)
  have hadv := hok.ite
    (by polytime : ComputableInPolyTime
      (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.choice.advState) encIn encBits)
    (ComputableInPolyTime.const [])
  have hctsOut := hok.ite hcts (ComputableInPolyTime.const [])
  exact (hok.prod (encMultiUserGuessInput_mk_polyTime hsec hadv hctsOut)).of_enc_eq
    fun _ => rfl

/-- `F.batchToMultiDDH` preserves strict uniform polynomial time (`IsPPT`). -/
theorem MultiUserBatchAdversary.isPPT_batchToMultiDDH
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary)
    {A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) (bit : Bool) :
    (F.batchToMultiDDH users challenges A bit).IsPPT := by
  rw [MultiDDHDistinguisher.isPPT_iff]
  have hchoose : IsPPTOn F.encMultiDDHInput encMultiUserChoiceOut
      (fun x => A.choose x.secParam x.groupParameters (x.blocks.map Prod.fst)) :=
    hA.1.preprocess (computableInPolyTime_multiDDHPKInput F)
  have hguess : IsPPTOn (encProd encBool encMultiUserGuessInput) encBool
      (fun q => (fun ans => q.1 && ans) <$>
        A.guess q.2.secParam q.2.advState q.2.ciphertexts) := by
    have _ : IsPPTOn (encProd encBool encMultiUserGuessInput) encBool
        (fun q => A.guess q.2.secParam q.2.advState q.2.ciphertexts) :=
      hA.2.preprocess (ComputableInPolyTime.snd encBool encMultiUserGuessInput)
    realize_ppt
  have hpost := hguess.preprocess
    ((computableInPolyTime_batchPostChooseDet F husers hchallenges bit).comp
      (encRawBatchPostIn_mk_polyTime F.toPrimeOrderGroupFamily
        ((computableInPolyTime_rawMultiDDHInput F).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)))
  exact (hchoose.bind_with (second := fun x out =>
    let q := batchPostChooseDet F users challenges bit ⟨rawMultiDDHInput F x, out⟩
    (fun ans => q.1 && ans) <$> A.guess q.2.secParam q.2.advState q.2.ciphertexts) hpost).congr
    fun x => by simp [batchToMultiDDH, rawMultiDDHInput, bind_pure_comp]

/-- Decompose `u` i.i.d. real Multi-DDH user blocks into uniform secret keys `α` and a uniform
2D table `β : Fin u × Fin q → ZMod (F.order d)` of challenge exponents. -/
theorem iid_multiDDHRealBlockLaw_eq (d : F.Desc) (u q : ℕ) :
    PMF.iid (F.multiDDHRealBlockLaw d q) u =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) u).bind fun α =>
        (PMF.uniformOfFintype (Fin u × Fin q → ZMod (F.order d))).map fun β i =>
          (α i • F.generator d,
            List.ofFn fun j => (β (i, j) • F.generator d, (α i * β (i, j)) • F.generator d)) := by
  let pairLaw : PMF (ZMod (F.order d) × (Fin q → ZMod (F.order d))) :=
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (PMF.uniformOfFintype (Fin q → ZMod (F.order d))).map (a, ·)
  have hlaw : F.multiDDHRealBlockLaw d q = pairLaw.map fun p =>
      (p.1 • F.generator d,
        List.ofFn fun j => (p.2 j • F.generator d, (p.1 * p.2 j) • F.generator d)) := by
    unfold multiDDHRealBlockLaw multiDDHRealTupleLaw
    simp only [pairLaw, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ← PMF.bind_pure_comp,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rw [hlaw, PMF.iid_map, PMF.iid_bind, PMF.map_bind]
  simp only [PMF.pi_map, PMF.pi_uniformOfFintype, PMF.map_comp]
  congr 1; funext α
  relabel_uniform (Equiv.curry (Fin u) (Fin q) (ZMod (F.order d))).symm

/-- Decompose `u` i.i.d. random Multi-DDH user blocks into uniform public keys `α` and an
independent uniform table `B : Fin u → Fin q → ZMod (F.order d) × ZMod (F.order d)` of exponent
pairs. -/
theorem iid_multiDDHRandomBlockLaw_eq (d : F.Desc) (u q : ℕ) :
    PMF.iid (F.multiDDHRandomBlockLaw d q) u =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) u).bind fun α =>
        (PMF.uniformOfFintype (Fin u → Fin q → ZMod (F.order d) × ZMod (F.order d))).map fun B i =>
          (α i • F.generator d,
            List.ofFn fun j => ((B i j).1 • F.generator d, (B i j).2 • F.generator d)) := by
  let pairLaw : PMF (ZMod (F.order d) × (Fin q → ZMod (F.order d) × ZMod (F.order d))) :=
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (PMF.uniformOfFintype (Fin q → ZMod (F.order d) × ZMod (F.order d))).map (a, ·)
  have hlaw : F.multiDDHRandomBlockLaw d q = pairLaw.map fun p =>
      (p.1 • F.generator d,
        List.ofFn fun j => ((p.2 j).1 • F.generator d, (p.2 j).2 • F.generator d)) := by
    unfold multiDDHRandomBlockLaw multiDDHRandomTupleLaw
    simp only [pairLaw, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ← PMF.bind_pure_comp,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rw [hlaw, PMF.iid_map, PMF.iid_bind, PMF.map_bind]
  simp only [PMF.pi_map, PMF.pi_uniformOfFintype, PMF.map_comp]
  rfl

private theorem batchBlockCts_real_eq (F : DecodablePrimeOrderGroupFamily)
    (u q : ℕ) (d : F.Desc) (α : Fin u → ZMod (F.order d))
    (β : Fin u × Fin q → ZMod (F.order d)) (out : MultiUserChoiceOut) (bit : Bool)
    (hvalid : F.batchQueriesValid u q d out.queries = true) :
    let blocks : List (F.Carrier d × List (F.Carrier d × F.Carrier d)) :=
      List.ofFn fun i => (α i • F.generator d,
        List.ofFn fun j => (β (i, j) • F.generator d, (α i * β (i, j)) • F.generator d))
    let pks := List.ofFn fun i => α i • F.generator d
    (out.queries.zipIdx.map fun (qry, k) =>
      let pair := ((encodeMultiDDHBlocks F d blocks).getD qry.userIdx ([], [])).2.getD k ([], [])
      let msg := if bit then qry.rightMsg else qry.leftMsg
      encProd encBits encBits (pair.1, F.add (d, pair.2, msg))) =
    F.batchChallengeCts bit d pks out.queries
      (List.ofFn fun k : Fin out.queries.length =>
        let qry := out.queries[k.val]
        have hu : qry.userIdx < u := by
          have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hvalid).2 qry
            (List.getElem_mem k.isLt)
          exact decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
        have hk : k.val < q := Nat.lt_of_lt_of_le k.isLt
          (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hvalid).1)
        β (⟨qry.userIdx, hu⟩, ⟨k.val, hk⟩)) := by
  dsimp only [batchChallengeCts, encodeMultiDDHBlocks]
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map, List.length_zipIdx] at hi
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  have hval := Bool.and_eq_true_iff.mp hvalid
  have hu : out.queries[i].userIdx < u :=
    decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp hval.2 _ (List.getElem_mem hi))).1).1
  have hk : i < q := Nat.lt_of_lt_of_le hi (decide_eq_true_eq.mp hval.1)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, List.length_map,
    List.length_ofFn, hi, hu, hk, Option.getD_some, List.getElem_map, List.getElem_ofFn, smul_smul]
  simp only [mul_comm (α ⟨out.queries[i].userIdx, hu⟩)]

private theorem multiDDHRealGame_batchToMultiDDH (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (bit : Bool) (n : ℕ) :
    F.multiDDHRealGame setup users challenges (F.batchToMultiDDH users challenges A bit) n =
      F.multiUserBatchGame setup users challenges A bit n := by
  unfold multiDDHRealGame multiUserBatchGame
  simp only [PMF.monad_bind_eq_bind]
  congr 1; funext d
  rw [iid_multiDDHRealBlockLaw_eq]
  simp only [pmf_norm, batchToMultiDDH, batchPostChooseDet, List.map_ofFn, Function.comp_def]
  pmf_swap with α out
  by_cases hvalid : F.batchQueriesValid (users n) (challenges n) d out.queries = true
  · let idx : Fin out.queries.length ↪ Fin (users n) × Fin (challenges n) :=
      ⟨fun k =>
        have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hvalid).2 _
          (List.getElem_mem k.isLt)
        have hu := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp h).1).1
        have hk := Nat.lt_of_lt_of_le k.isLt
          (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hvalid).1)
        (⟨out.queries[k.val].userIdx, hu⟩, ⟨k.val, hk⟩),
       fun _ _ hk => Fin.ext (Fin.mk.inj (Prod.ext_iff.mp hk).2)⟩
    have hcts (β : Fin (users n) × Fin (challenges n) → ZMod (F.order d)) :=
      batchBlockCts_real_eq F (users n) (challenges n) d α β out bit hvalid
    have hall : ∀ β : Fin (users n) × Fin (challenges n) → ZMod (F.order d),
        ((encodeMultiDDHBlocks F d (List.ofFn fun i : Fin (users n) => (α i • F.generator d,
          List.ofFn fun j : Fin (challenges n) =>
            (β (i, j) • F.generator d, (α i * β (i, j)) • F.generator d)))).length == users n &&
         (encodeMultiDDHBlocks F d (List.ofFn fun i : Fin (users n) => (α i • F.generator d,
           List.ofFn fun j : Fin (challenges n) =>
             (β (i, j) • F.generator d, (α i * β (i, j)) • F.generator d)))).all
           (fun b => b.2.length == challenges n)) = true := fun _ => by
      simp [encodeMultiDDHBlocks, List.all_eq_true]
    simp only [hall, hvalid, Bool.true_and, ite_true, hcts, PMF.bind_pure]
    rw [PMF.iid_uniformOfFintype (α := ZMod (F.order d)) out.queries.length,
      ← PMF.uniformOfFintype_pi_map_comp_embedding (α := ZMod (F.order d)) idx, PMF.bind_map]
    rfl
  · have hfalse : F.batchQueriesValid (users n) (challenges n) d out.queries = false :=
      Bool.eq_false_iff.mpr hvalid
    simp [encodeMultiDDHBlocks, hfalse]

private theorem multiDDHRandomGame_batchToMultiDDH_valid_eq (u q : ℕ) (d : F.Desc)
    (α : Fin u → ZMod (F.order d))
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (n : ℕ) (out : MultiUserChoiceOut)
    (hvalid : F.batchQueriesValid u q d out.queries = true) :
    (PMF.uniformOfFintype (Fin u → Fin q → ZMod (F.order d) × ZMod (F.order d))).bind (fun B =>
      (ProbComp.eval (A.guess n out.advState (out.queries.zipIdx.map fun (qry, k) =>
        let pair := ((encodeMultiDDHBlocks F d (List.ofFn fun i : Fin u => (α i • F.generator d,
          List.ofFn fun j : Fin q =>
            ((B i j).1 • F.generator d, (B i j).2 • F.generator d)))).getD
            qry.userIdx ([], [])).2.getD k ([], [])
        encProd encBits encBits (pair.1, F.add (d, pair.2, qry.leftMsg))))).bind PMF.pure) =
    (PMF.uniformOfFintype (Fin u → Fin q → ZMod (F.order d) × ZMod (F.order d))).bind (fun B =>
      (ProbComp.eval (A.guess n out.advState (out.queries.zipIdx.map fun (qry, k) =>
        let pair := ((encodeMultiDDHBlocks F d (List.ofFn fun i : Fin u => (α i • F.generator d,
          List.ofFn fun j : Fin q =>
            ((B i j).1 • F.generator d, (B i j).2 • F.generator d)))).getD
            qry.userIdx ([], [])).2.getD k ([], [])
        encProd encBits encBits (pair.1, F.add (d, pair.2, qry.rightMsg))))).bind PMF.pure) := by
  have hval := Bool.and_eq_true_iff.mp hvalid
  have hx0 : ∀ k : Fin out.queries.length, ∃ x : ZMod (F.order d),
      out.queries[k.val].leftMsg = F.encode d (x • F.generator d) := fun k =>
    elemGuard_eq_encode F d _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp hval.2 _ (List.getElem_mem k.isLt))).1).2
  have hx1 : ∀ k : Fin out.queries.length, ∃ x : ZMod (F.order d),
      out.queries[k.val].rightMsg = F.encode d (x • F.generator d) := fun k =>
    elemGuard_eq_encode F d _ (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp hval.2 _ (List.getElem_mem k.isLt))).2
  choose x0 hx0_eq using hx0
  choose x1 hx1_eq using hx1
  let shift (i : Fin u) (j : Fin q) : ZMod (F.order d) :=
    if h1 : j.val < out.queries.length then
      if i.val = out.queries[j.val].userIdx then x0 ⟨j.val, h1⟩ - x1 ⟨j.val, h1⟩ else 0
    else 0
  let σ : (Fin u → Fin q → ZMod (F.order d) × ZMod (F.order d)) ≃
      (Fin u → Fin q → ZMod (F.order d) × ZMod (F.order d)) :=
    { toFun := fun B i j => ((B i j).1, (B i j).2 + shift i j)
      invFun := fun B i j => ((B i j).1, (B i j).2 - shift i j)
      left_inv := fun B => funext fun i => funext fun j => Prod.ext rfl (add_sub_cancel_right _ _)
      right_inv := fun B => funext fun i => funext fun j => Prod.ext rfl (sub_add_cancel _ _) }
  relabel_uniform σ with B
  congr 2; congr 1
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map, List.length_zipIdx] at hi
  have hu : out.queries[i].userIdx < u := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hval.2 _ (List.getElem_mem hi))).1).1
  have hk : i < q := Nat.lt_of_lt_of_le hi (decide_eq_true_eq.mp hval.1)
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, encodeMultiDDHBlocks,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, List.length_map, List.length_ofFn,
    hu, hk, Option.getD_some, List.getElem_ofFn, Equiv.coe_fn_mk, σ, shift, hi, dite_true,
    ite_true]
  rw [hx0_eq ⟨i, hi⟩, hx1_eq ⟨i, hi⟩, F.add_encode, F.add_encode]
  congr 2; apply congrArg (F.encode d)
  rw [← add_smul, ← add_smul]
  exact congrArg (· • F.generator d) (by ring)

private theorem multiDDHRandomGame_batchToMultiDDH_false_eq_true (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (n : ℕ) :
    F.multiDDHRandomGame setup users challenges
        (F.batchToMultiDDH users challenges A false) n =
      F.multiDDHRandomGame setup users challenges
        (F.batchToMultiDDH users challenges A true) n := by
  unfold multiDDHRandomGame
  simp only [PMF.monad_bind_eq_bind]
  congr 1; funext d
  rw [iid_multiDDHRandomBlockLaw_eq]
  simp only [pmf_norm, batchToMultiDDH, batchPostChooseDet, List.map_ofFn, Function.comp_def]
  congr 1; funext α
  pmf_hoist (ProbComp.eval (A.choose n d (List.ofFn fun i => α i • F.generator d)))
  congr 1; funext out
  by_cases hvalid : F.batchQueriesValid (users n) (challenges n) d out.queries = true
  · have hall : ∀ B : Fin (users n) → Fin (challenges n) → ZMod (F.order d) × ZMod (F.order d),
        ((encodeMultiDDHBlocks F d (List.ofFn fun i : Fin (users n) => (α i • F.generator d,
          List.ofFn fun j : Fin (challenges n) =>
            ((B i j).1 • F.generator d, (B i j).2 • F.generator d)))).length == users n &&
         (encodeMultiDDHBlocks F d (List.ofFn fun i : Fin (users n) => (α i • F.generator d,
           List.ofFn fun j : Fin (challenges n) =>
             ((B i j).1 • F.generator d, (B i j).2 • F.generator d)))).all
           (fun b => b.2.length == challenges n)) = true := fun _ => by
      simp [encodeMultiDDHBlocks, List.all_eq_true]
    simp only [hall, hvalid, Bool.true_and, ite_true]
    exact multiDDHRandomGame_batchToMultiDDH_valid_eq (users n) (challenges n) d α A n out hvalid
  · have hfalse : F.batchQueriesValid (users n) (challenges n) d out.queries = false :=
      Bool.eq_false_iff.mpr hvalid
    simp [encodeMultiDDHBlocks, hfalse]

private theorem advantage_multiUserBatchGame_le_multiDDH (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.advantage
        (F.multiUserBatchGame setup users challenges A false n)
        (F.multiUserBatchGame setup users challenges A true n) ≤
      Game.advantage
        (F.multiDDHRealGame setup users challenges (F.batchToMultiDDH users challenges A false) n)
        (F.multiDDHRandomGame setup users challenges
          (F.batchToMultiDDH users challenges A false) n) +
      Game.advantage
        (F.multiDDHRealGame setup users challenges (F.batchToMultiDDH users challenges A true) n)
        (F.multiDDHRandomGame setup users challenges
          (F.batchToMultiDDH users challenges A true) n) := by
  rw [← F.multiDDHRealGame_batchToMultiDDH, ← F.multiDDHRealGame_batchToMultiDDH]
  game_trans [F.multiDDHRandomGame setup users challenges
      (F.batchToMultiDDH users challenges A false) n]
    using [le_rfl, le_of_eq (congrArg
      (Game.advantage (F.multiDDHRealGame setup users challenges
        (F.batchToMultiDDH users challenges A true) n))
      (F.multiDDHRandomGame_batchToMultiDDH_false_eq_true setup users challenges A n))]

/-- Unconditional tight concrete reduction from ideal-sampling `multiUserBatchGame` to
single-instance `DDH`, with zero `users n * challenges n` hybrid loss. -/
private theorem advantage_multiUserBatchGame_le_ddh (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.advantage
        (F.multiUserBatchGame setup users challenges A false n)
        (F.multiUserBatchGame setup users challenges A true n) ≤
      Game.advantage
        (F.ddhRealGame setup (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A false)) n)
        (F.ddhRandomGame setup (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A false)) n) +
      Game.advantage
        (F.ddhRealGame setup (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A true)) n)
        (F.ddhRandomGame setup (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A true)) n) +
      2 * ((∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n) := by
  have h0 := F.advantage_multiDDHGame_le setup users challenges
    (F.batchToMultiDDH users challenges A false) n
  have h1 := F.advantage_multiDDHGame_le setup users challenges
    (F.batchToMultiDDH users challenges A true) n
  refine (F.advantage_multiUserBatchGame_le_multiDDH setup users challenges A n).trans ?_
  calc _ ≤ _ := add_le_add h0 h1
    _ = _ := by ring

private theorem advantage_mapM_elGamalEncryptProb_le (d : ℕ → F.Desc) (n : ℕ)
    (pks : List (F.Carrier (d n))) (bit : Bool) (queries : List MultiUserChallengeQuery)
    (hval : queries.all
      (fun qry => F.isElem (d n, qry.leftMsg) && F.isElem (d n, qry.rightMsg)) = true)
    (k : List (List Bool) → Game) :
    Game.advantage
      ((ProbComp.eval (queries.mapM fun qry =>
        F.elGamalEncryptProb (fun _ m => m) d n
          (encProd F.encDesc encBits (d n, F.encode (d n) (pks.getD qry.userIdx 0)))
          (if bit then qry.rightMsg else qry.leftMsg))).bind k)
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order (d n)))) queries.length).bind fun β =>
        k (F.batchChallengeCts bit (d n) pks queries (List.ofFn β))) ≤
      (queries.length : ℝ≥0) / 2 ^ n := by
  let q0 : MultiUserChallengeQuery := ⟨0, [], []⟩
  let encQry : MultiUserChallengeQuery → ProbComp (List Bool) := fun qry =>
    F.elGamalEncryptProb (fun _ m => m) d n
      (encProd F.encDesc encBits (d n, F.encode (d n) (pks.getD qry.userIdx 0)))
      (if bit then qry.rightMsg else qry.leftMsg)
  let idealCt (j : Fin queries.length) (b : ZMod (F.order (d n))) : List Bool :=
    let qry := queries[j.val]
    encProd encBits encBits (F.encode (d n) (b • F.generator (d n)),
      F.add (d n, F.encode (d n) (b • pks.getD qry.userIdx 0),
        if bit then qry.rightMsg else qry.leftMsg))
  have hone (j : Fin queries.length) :
      CloseTo (ProbComp.eval (encQry (queries.getD j.val q0)))
        ((PMF.uniformOfFintype (ZMod (F.order (d n)))).map (idealCt j)) (1 / 2 ^ n : ℝ≥0∞) := by
    have hm : F.isElem (d n, if bit then queries[j.val].rightMsg else queries[j.val].leftMsg) =
        true := by
      have hmem := List.all_eq_true.mp hval queries[j.val] (List.getElem_mem j.isLt)
      cases bit <;> simp_all
    obtain ⟨mx, _, hmx⟩ := F.exists_decode_eq_some_of_isElem hm
    have hct : ProbComp.eval (encQry (queries.getD j.val q0)) = ProbComp.eval
        ((idealCt j) <$> ((Nat.cast : ℕ → ZMod (F.order (d n))) <$> F.sampleExp n (d n))) := by
      simp only [encQry, idealCt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt,
        Option.getD_some, ← hmx, F.eval_elGamalEncryptProb_encode, elGamalExplicitCoinPKEWith,
        Protocols.ExplicitCoinPKE.encrypt, F.add_encode, pmf_norm, PMF.map_comp,
        Function.comp_def]
      rfl
    exact hct ▸ (F.closeTo_map_uniform_sampleExp n (d n) (idealCt j)).symm
  have heval : (List.range queries.length).mapM (fun j => encQry (queries.getD j q0)) =
      queries.mapM encQry := by
    conv_rhs =>
      rw [show queries = (List.range queries.length).map (fun j => queries.getD j q0) from
        List.ext_getElem (by simp) fun i hi _ => by simp [List.getD_eq_getElem?_getD, hi],
        List.mapM_map]
    simp only [Function.comp_def]
  have hclose : CloseTo (ProbComp.eval (queries.mapM encQry))
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order (d n)))) queries.length).map fun β =>
        F.batchChallengeCts bit (d n) pks queries (List.ofFn β))
      (((queries.length : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    have hpi := (CloseTo.piFin hone).map List.ofFn
    rw [← ProbComp.eval_mapM_range queries.length (fun j => encQry (queries.getD j q0)),
      heval, PMF.piFin_map, PMF.map_comp, PMF.piFin_const] at hpi
    have heq_list (β : Fin queries.length → ZMod (F.order (d n))) :
        (List.ofFn fun j => idealCt j (β j)) =
          F.batchChallengeCts bit (d n) pks queries (List.ofFn β) :=
      List.ext_getElem (by simp [batchChallengeCts]) fun i hi _ => by
        simp only [List.length_ofFn] at hi
        simp [batchChallengeCts, idealCt, hi, List.getD_eq_getElem?_getD]
    simpa only [Function.comp_def, heq_list] using hpi.mono (le_of_eq (by
      rw [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
        ENNReal.coe_ofNat, mul_one_div]))
  simpa only [encQry, PMF.bind_map, Function.comp_def] using
    Game.advantage_bind_le_of_closeTo hclose k

/-- Sampling `u` user exponents via `F.sampleExp` and mapping to public keys is within `u / 2 ^ n`
of drawing `u` independent exact-uniform exponents under any game continuation `k`. -/
theorem advantage_bind_replicate_sampleExp_pks_le (n : ℕ) (d : F.Desc) (u : ℕ)
    (k : List (F.Carrier d) → Game) :
    Game.advantage
      ((ProbComp.eval (OracleComp.replicate u (F.sampleExp n d))).bind fun α =>
        k (α.map fun a => (a : ZMod (F.order d)) • F.generator d))
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) u).bind fun α =>
        k (List.ofFn fun i => α i • F.generator d)) ≤
      (u : ℝ≥0) / 2 ^ n := by
  refine le_of_eq_of_le (congrArg (Game.advantage · _) ?_)
    (F.advantage_bind_iid_sampleExp_le n d u fun α =>
      k (List.ofFn fun i => α i • F.generator d))
  simp only [ProbComp.eval_replicate_iid, PMF.bind_map, Function.comp_def]
  congr 1; funext x
  have hdo : (do let a ← List.ofFn x; pure (↑a : ZMod (F.order d))) =
      List.ofFn fun i => (x i : ZMod (F.order d)) := by
    simpa [List.map_eq_flatMap] using (show List.map (Nat.cast : ℕ → ZMod (F.order d))
      (List.ofFn x) = List.ofFn fun i => (x i : ZMod (F.order d)) from List.map_ofFn)
  simp only [hdo, List.map_ofFn, Function.comp_def]

private theorem advantage_multiUserBatchProbGame_multiUserBatchGame_le (d : ℕ → F.Desc)
    (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (bit : Bool) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A bit n))
        (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A bit n) ≤
      (users n + challenges n : ℝ≥0) / 2 ^ n := by
  let k_pks : List (F.Carrier (d n)) → Game := fun pks =>
    (ProbComp.eval (A.choose n (d n) pks)).bind fun out =>
      if F.batchQueriesValid (users n) (challenges n) (d n) out.queries then
        (ProbComp.eval (out.queries.mapM fun qry =>
          F.elGamalEncryptProb (fun _ m => m) d n
            (encProd F.encDesc encBits (d n, F.encode (d n) (pks.getD qry.userIdx 0)))
            (if bit then qry.rightMsg else qry.leftMsg))).bind fun cts =>
          ProbComp.eval (A.guess n out.advState cts)
      else PMF.pure false
  have hrep : Game.advantage (ProbComp.eval (F.multiUserBatchProbGame d users challenges A bit n))
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order (d n)))) (users n)).bind fun α =>
        k_pks (List.ofFn fun i => α i • F.generator (d n))) ≤ (users n : ℝ≥0) / 2 ^ n := by
    simpa only [multiUserBatchProbGame, k_pks, ProbComp.eval_bind, apply_ite ProbComp.eval,
      ProbComp.eval_pure] using
      F.advantage_bind_replicate_sampleExp_pks_le n (d n) (users n) k_pks
  have hq : Game.advantage
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order (d n)))) (users n)).bind fun α =>
        k_pks (List.ofFn fun i => α i • F.generator (d n)))
      (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A bit n) ≤
      (challenges n : ℝ≥0) / 2 ^ n := by
    unfold multiUserBatchGame
    simp only [Function.comp_def, PMF.monad_bind_eq_bind, PMF.pure_bind]
    peel_binds α
    dsimp only [k_pks]
    peel_binds out
    by_cases hval : F.batchQueriesValid (users n) (challenges n) (d n) out.queries = true
    · have hval' := Bool.and_eq_true_iff.mp hval
      have helem : out.queries.all (fun qry =>
          F.isElem (d n, qry.leftMsg) && F.isElem (d n, qry.rightMsg)) = true := by
        simpa [Bool.and_eq_true] using fun q hq =>
          let h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hval'.2 q hq)
          ⟨(Bool.and_eq_true_iff.mp h.1).2, h.2⟩
      simp only [hval, ite_true]
      exact (advantage_mapM_elGamalEncryptProb_le d n _ bit out.queries helem _).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (decide_eq_true_eq.mp hval'.1))
          (pow_nonneg zero_le _))
    · simp [Bool.eq_false_iff.mpr hval]
  exact (Game.advantage_triangle _ _ _).trans ((add_le_add hrep hq).trans_eq (by ring))

section ConcreteAndAsymptotic

private theorem advantage_multiUserBatchProbGame_le_ideal (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n)) ≤
      Game.advantage
        (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A false n)
        (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A true n) +
      2 * ((users n + challenges n : ℝ≥0) / 2 ^ n) := by
  exact (Game.advantage_four_hop_le
    (F.advantage_multiUserBatchProbGame_multiUserBatchGame_le d users challenges A false n)
    (F.advantage_multiUserBatchProbGame_multiUserBatchGame_le d users challenges A true n)).trans_eq
    (by ring)

/-- Unconditional tight concrete reduction from executable `ProbComp` batch multi-user ElGamal
(`multiUserBatchProbGame`, using `F.sampleExp` and `F.elGamalEncryptProb`) to single-instance
`DDH`, with factor `2` on left-vs-right `advantage`, inverse-order loss, and explicit fair-coin
sampling error (zero `users n * challenges n` hybrid loss). -/
theorem advantage_multiUserBatchProbGame_le_ddh (d : ℕ → F.Desc) (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n)) ≤
      Game.advantage
        (F.ddhRealGame (PMF.pure ∘ d) (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A false)) n)
        (F.ddhRandomGame (PMF.pure ∘ d) (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A false)) n) +
      Game.advantage
        (F.ddhRealGame (PMF.pure ∘ d) (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A true)) n)
        (F.ddhRandomGame (PMF.pure ∘ d) (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A true)) n) +
      2 * ((F.order (d n) : ℝ≥0)⁻¹ +
        (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n) +
      2 * ((users n + challenges n : ℝ≥0) / 2 ^ n) := by
  have hid := F.advantage_multiUserBatchGame_le_ddh (PMF.pure ∘ d) users challenges A n
  simp only [Function.comp_apply, PMF.pure_apply, ite_mul, one_mul, zero_mul,
    tsum_ite_eq, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] at hid
  exact (F.advantage_multiUserBatchProbGame_le_ideal d users challenges A n).trans
    (add_le_add hid le_rfl)

/-- Unconditional tight concrete reduction from executable `ProbComp` batch multi-user ElGamal
(`multiUserBatchProbGame`) to `MultiDDH`, incurring the sum of the `false` and `true` `MultiDDH`
advantages and additive fair-coin sampling error `2 * ((users n + challenges n : ℝ≥0) / 2 ^ n)`. -/
theorem advantage_multiUserBatchProbGame_le_multiDDH (d : ℕ → F.Desc) (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n)) ≤
      Game.advantage
        (F.multiDDHRealGame (PMF.pure ∘ d) users challenges
          (F.batchToMultiDDH users challenges A false) n)
        (F.multiDDHRandomGame (PMF.pure ∘ d) users challenges
          (F.batchToMultiDDH users challenges A false) n) +
      Game.advantage
        (F.multiDDHRealGame (PMF.pure ∘ d) users challenges
          (F.batchToMultiDDH users challenges A true) n)
        (F.multiDDHRandomGame (PMF.pure ∘ d) users challenges
          (F.batchToMultiDDH users challenges A true) n) +
      2 * ((users n + challenges n : ℝ≥0) / 2 ^ n) :=
  (F.advantage_multiUserBatchProbGame_le_ideal d users challenges A n).trans
    (add_le_add (F.advantage_multiUserBatchGame_le_multiDDH (PMF.pure ∘ d) users challenges A n)
      le_rfl)

/-- Ideal-sampling step toward `DDH.multiUserBatchProb_indcpa`, **not** an executable-scheme
endpoint: `multiUserBatchGame` draws user keys and encryption exponents exactly uniformly from
`PMF.uniformOfFintype (ZMod (F.order d))` for an arbitrary `setup : ℕ → PMF F.Desc`. -/
private theorem DDH.multiUserBatch_indcpa_ideal {setup : ℕ → PMF F.Desc} {users challenges : ℕ → ℕ}
    (hDDH : F.DDH setup)
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ∀ A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily, A.IsPPT →
      Negligible (fun n => Game.advantage
        (F.multiUserBatchGame setup users challenges A false n)
        (F.multiUserBatchGame setup users challenges A true n)) := by
  intro A hA
  have h0 := hDDH _ (F.isPPT_multiDDHToDDHDistinguisher husers hchallenges
    (MultiUserBatchAdversary.isPPT_batchToMultiDDH husers hchallenges hA false))
  have h1 := hDDH _ (F.isPPT_multiDDHToDDHDistinguisher husers hchallenges
    (MultiUserBatchAdversary.isPPT_batchToMultiDDH husers hchallenges hA true))
  have hord := hDDH.negligible_expected_inv_order
  have husers_poly : PolynomiallyBounded users := husers.polynomiallyBounded
  have hchall_poly : PolynomiallyBounded challenges := hchallenges.polynomiallyBounded
  negligible using F.advantage_multiUserBatchGame_le_ddh setup users challenges A

/-- Uniform strict-PPT IND-CPA security for executable `ProbComp` batch multi-user,
multi-challenge group-element ElGamal (`multiUserBatchProbGame`, sampling keys with `F.sampleExp`
and encrypting with `F.elGamalEncryptProb`) under `F.DDH (PMF.pure ∘ d)`. -/
theorem DDH.multiUserBatchProb_indcpa {d : ℕ → F.Desc} {users challenges : ℕ → ℕ}
    (hDDH : F.DDH (PMF.pure ∘ d))
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ∀ A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily, A.IsPPT →
      Negligible (fun n => Game.advantage
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n))) := by
  intro A hA
  have hideal := DDH.multiUserBatch_indcpa_ideal hDDH husers hchallenges A hA
  have husers_poly : PolynomiallyBounded users := husers.polynomiallyBounded
  have hchall_poly : PolynomiallyBounded challenges := hchallenges.polynomiallyBounded
  negligible using F.advantage_multiUserBatchProbGame_le_ideal d users challenges A

end ConcreteAndAsymptotic

end BatchReductions

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
