/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Fin
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.Codec
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.Oracle.Guard
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.PolyTime

/-!
# Binary word presentation of typed UC interfaces

Library infrastructure toward #6043 and #8377 (no cited result): typed UC machines and environments
communicate over indexed query-reply specifications `E : ι → Type` (`partySpec`, `netSpec`,
`protocolSpec`, `execSpec`), whereas `FunctionOracleComp` and `IsOraclePPTOn` execute on finite
channel tags carrying `List Bool` payloads. This module supplies the lowering from typed
`ProbOracleComp` programs to `FunctionOracleComp` programs over finitely many channels, together
with the dual encoded oracle, canonical-request normalizer, and strict oracle PPT preservation
certificates.

## Modelling decisions and restrictions

* **Named structures.** `WordPort` packages total polynomial-time decoders for queries and replies
  on a single `netSpec Q R` port, and `WordInterface` packages channel routing, total query/reply
  decoding, and per-channel normalization cost certificates (`replyNormalize`, `requestNormalize`).
* **Relation to `Cslib.OracleCodec` and off-image requests.** `WordInterface.toOracleCodec` builds
  a partial `OracleCodec I.Channel ι E` whose `decodeQuery` recognizes valid
  `(I.channel q, I.request q)` requests. `WordInterface.encodeOracle` normalizes each incoming word
  with `I.requestNormalize` and delegates to `I.toOracleCodec.functionOracle`; by
  `I.request_decodeQuery`, the normalized pair is the encoded query of `I.decodeQuery cw.1 cw.2`,
  so off-image requests still call `oracle` once (`WordInterface.encodeOracle_apply`), while
  canonical requests agree directly with `I.toOracleCodec.functionOracle`
  (`WordInterface.encodeOracle_eq_functionOracle`). Conversely, `WordInterface.normalizeRequests`
  rewrites every query `(c, w)` of an arbitrary word program to `(c, I.requestNormalize c w)`, so
  interacting with `I.encodeOracle oracle` has the exact same joint output and oracle-state law as
  running the canonicalized program against `I.toOracleCodec.functionOracle` (which leaves oracle
  state unchanged on off-image requests)
  (`WordInterface.runWith_encodeOracle_eq_functionOracle_normalizeRequests`), while preserving
  strict oracle PPT (`WordInterface.isOraclePPTOn_normalizeRequests`) without extra reply-length
  bounds. Total request/reply decoders and the finite `Channel` normalization certificates
  (`replyNormalize`, `requestNormalize`) are needed so a word machine can normalize arbitrary
  incoming or outgoing words in polynomial time.
* **Nonempty party rank (`n ≥ 1`, `[NeZero n]`).** `n ≥ 1` is intrinsic to any total party
  `WordPort (Fin n × In) (Option Out)`, not merely the standard constructor `WordPort.party`,
  since `party.queryDecoder.decode []` must inhabit `Fin n × In`. (`WordPort.party` encodes party
  indices in unary and decodes arbitrary words modulo `n` under `[NeZero n]`.) An empty corruption
  set `C = ∅` at positive `n` is distinct and covered.
* **Interface coverage.** The constructors `WordInterface.empty`, `WordInterface.net`, and
  `WordInterface.sum` cover `OracleSpec.empty`, `netSpec`, and `⊕ₒ`, which suffices for
  `Execution`, `Composition`, and `DummyAdversary`. Dependent-reply interfaces such as
  `SSP.sessionSpec` (`MultiSession`) are not covered here.
* **Explicit reply truncation (`limit`).** `ProbOracleComp.lowerWith I limit` is
  `ProbOracleComp.simulate (I.lowerQuery limit)`: it truncates each word reply to `limit` bits via
  `List.take limit` before decoding, matching the strict clock contract of
  `IsOraclePPTOn.query_take`. Structural equations come directly from `ProbOracleComp.simulate_*`.
  When every reply of a typed stateful oracle encodes within `limit` bits,
  `ProbOracleComp.runWith_lowerWith` equates the lowered word run against
  `I.encodeOracle oracle` with the original typed run.

## Main definitions

* `Cslib.Crypto.Protocols.UC.WordPort`: total query and reply decoders for a `netSpec` port.
* `Cslib.Crypto.Protocols.UC.WordInterface`: finite-channel word presentation of a typed interface.
* `Cslib.Crypto.Protocols.UC.WordInterface.empty`, `.net`, `.sum`, `.protocol`, `.exec`,
  `WordPort.sum`, `WordPort.party`: constructors and UC interface abbreviations.
* `Cslib.Crypto.Protocols.UC.WordInterface.toOracleCodec`, `.encodeOracle`, `.lowerQuery`,
  `.normalizeRequests`: `OracleCodec` view, total channel-encoded oracle, single-query lowering
  handler, and canonical-request normalizer.
* `Cslib.ProbOracleComp.lowerWith`: lower a typed `ProbOracleComp` via
  `ProbOracleComp.simulate (I.lowerQuery limit)`.

## Main results

* `Cslib.Crypto.Protocols.UC.WordInterface.computable_sum_channel_word`: polynomial-time closure of
  disjoint-sum channel-tagged word maps.
* `Cslib.Crypto.Protocols.UC.WordInterface.encodeOracle_apply`: stateful evaluation of
  `encodeOracle` via `toOracleCodec.functionOracle` at the normalized request.
* `Cslib.Crypto.Protocols.UC.WordInterface.encodeOracle_eq_functionOracle`: agreement with
  `toOracleCodec.functionOracle` on encoded requests.
* `Cslib.Crypto.Protocols.UC.WordInterface.encodeOracle_sum`: encoded sum-interface routing.
* `Cslib.Crypto.Protocols.UC.WordInterface.runWith_lowerQuery`,
  `Cslib.ProbOracleComp.runWith_lowerWith_of_inv`, `Cslib.ProbOracleComp.runWith_lowerWith`, and
  `Cslib.ProbOracleComp.lowerWith_*`: lowered execution agrees with typed execution when every
  supported reply preserves an invariant and fits within `limit` bits, and structural `lowerWith`
  distribution equations over `pure`, `sample`, `bind`, `Option.elim`, and `ite`.
* `Cslib.ProbOracleComp.support_lowerWith_subset`,
  `Cslib.ProbOracleComp.runWith_lowerWith_eq_map_closeEval_runFrom`: lowering does not enlarge the
  set of possible results, and a lowered program run against a function oracle agrees with the typed
  program run against a closed machine once every single lowered query does.
* `Cslib.Crypto.Protocols.UC.WordPort.finDecoder`, `.party`, `.computable_partyIndex`: total
  modulo-`n` decoder for `Fin n`, party-port presentation, and polynomial-time party-index decoding.
* `Cslib.Crypto.Protocols.UC.WordInterface.isOraclePPTOn_lowerWith_query` and
  `Cslib.Crypto.Protocols.UC.WordInterface.isOraclePPTOn_lowerWith_decodeQuery`: lowered, re-encoded
  queries (and decoded `(channel, word)` queries) are uniform strict oracle PPT when their channel,
  request/word, and reply bound are polynomial time.
* `Cslib.Crypto.Protocols.UC.WordInterface.runWith_encodeOracle_eq_functionOracle_normalizeRequests`
  says that running any word program against `I.encodeOracle oracle` has the same joint output and
  state law as running `I.normalizeRequests program` against `I.toOracleCodec.functionOracle oracle`
  (which leaves oracle state unchanged on off-image requests).
* `Cslib.Crypto.Protocols.UC.WordInterface.queriesSatisfy_normalizeRequests`,
  `Cslib.Crypto.Protocols.UC.WordInterface.normalizeRequests_idempotent`, and
  `Cslib.Crypto.Protocols.UC.WordInterface.normalizeRequests_lowerWith`: normalized programs issue
  only canonical requests, normalization is idempotent, and lowered programs are fixed points.
* `Cslib.Crypto.Protocols.UC.WordInterface.isOraclePPTOn_normalizeRequests`: canonical-request
  normalization preserves uniform strict oracle PPT for arbitrary word adversaries.
-/

@[expose] public section

namespace Cslib

namespace Crypto.Protocols.UC

open Turing.MultiTapeTM
open Cslib.Probability

/-- Library construction (no cited definition): a binary presentation of one typed port
`netSpec Q R` packaging total decoders for its queries and replies. Because `queryDecoder.decode []`
must inhabit `Q`, any total party port `WordPort (Fin n × In) (Option Out)` intrinsically requires
`n ≥ 1` (not merely the `WordPort.party` constructor), whereas an empty corruption set `C = ∅` at
positive `n` is distinct and covered. -/
structure WordPort (Q R : Type) : Type where
  /-- Injection from typed queries to bit words. -/
  query : Q ↪ List Bool
  /-- Total polynomial-time decoder for queries. -/
  queryDecoder : Decoder query
  /-- Injection from typed replies to bit words. -/
  reply : R ↪ List Bool
  /-- Total polynomial-time decoder for replies. -/
  replyDecoder : Decoder reply

/-- Library construction (no cited definition): a typed interface presented over finitely many
word channels. -/
structure WordInterface {ι : Type} (E : ι → Type) : Type 1 where
  /-- Finite tag type identifying the interface's word channels. -/
  Channel : Type
  [decEq : DecidableEq Channel]
  [finite : Finite Channel]
  /-- Channel carrying each typed query. -/
  channel : ι → Channel
  /-- Encoded request word for each typed query. -/
  request : ι → List Bool
  /-- Total decoder recovering a typed query from a channel and request word. -/
  decodeQuery : Channel → List Bool → ι
  decodeQuery_request : ∀ q, decodeQuery (channel q) (request q) = q
  /-- Query-dependent injection from typed replies to bit words. -/
  reply : (q : ι) → E q ↪ List Bool
  /-- Total decoder recovering a typed reply from a word. -/
  decodeReply : (q : ι) → List Bool → E q
  decodeReply_reply : ∀ q r, decodeReply q (reply q r) = r
  /-- Decoding a reply word and re-encoding it is one polynomial-time word map per channel.
  Because `replyNormalize : Channel → List Bool → List Bool` is indexed only by `Channel` (via
  `reply_decodeReply`), queries mapped to the same `Channel` must share the same reply-word image
  (and hence equinumerous reply types `E q`); otherwise distinct reply types should use distinct
  `Channel` tags. -/
  replyNormalize : Channel → List Bool → List Bool
  reply_decodeReply : ∀ q w, reply q (decodeReply q w) = replyNormalize (channel q) w
  computable_replyNormalize :
    ComputableInPolyTime (fun c : Channel × List Bool => replyNormalize c.1 c.2)
      (encProd (encFinite Channel) encBits) encBits
  /-- The same normalization cost certificate for requests. -/
  requestNormalize : Channel → List Bool → List Bool
  request_decodeQuery : ∀ c w,
    channel (decodeQuery c w) = c ∧ request (decodeQuery c w) = requestNormalize c w
  computable_requestNormalize :
    ComputableInPolyTime (fun c : Channel × List Bool => requestNormalize c.1 c.2)
      (encProd (encFinite Channel) encBits) encBits

attribute [instance] WordInterface.decEq WordInterface.finite

namespace WordInterface

/-- Library infrastructure: word presentation of the empty interface `OracleSpec.empty`. -/
def empty : WordInterface OracleSpec.empty where
  Channel := Empty
  channel q := q.elim
  request q := q.elim
  decodeQuery c _ := c.elim
  decodeQuery_request q := q.elim
  reply q := q.elim
  decodeReply q := q.elim
  decodeReply_reply q := q.elim
  replyNormalize c _ := c.elim
  reply_decodeReply q _ := q.elim
  computable_replyNormalize := by
    have : IsEmpty (Empty × List Bool) := ⟨fun c => c.1.elim⟩
    exact ComputableInPolyTime.of_finite _
  requestNormalize c _ := c.elim
  request_decodeQuery c _ := c.elim
  computable_requestNormalize := by
    have : IsEmpty (Empty × List Bool) := ⟨fun c => c.1.elim⟩
    exact ComputableInPolyTime.of_finite _

/-- Library infrastructure: word presentation of a single typed port `netSpec Q R`. -/
def net {Q R : Type} (port : WordPort Q R) : WordInterface (netSpec Q R) where
  Channel := Unit
  channel _ := ()
  request q := port.query q
  decodeQuery _ w := port.queryDecoder.decode w
  decodeQuery_request q := port.queryDecoder.decode_enc q
  reply _ := port.reply
  decodeReply _ := port.replyDecoder.decode
  decodeReply_reply _ r := port.replyDecoder.decode_enc r
  replyNormalize _ w := port.reply (port.replyDecoder.decode w)
  reply_decodeReply _ _ := rfl
  computable_replyNormalize := by
    have _ := port.replyDecoder.computableInPolyTime
    polytime
  requestNormalize _ w := port.query (port.queryDecoder.decode w)
  request_decodeQuery _ _ := ⟨rfl, rfl⟩
  computable_requestNormalize := by
    have _ := port.queryDecoder.computableInPolyTime
    polytime

/-- Library infrastructure (no cited result): a channel-tagged word map `Sum.elim f₁ f₂` over a
disjoint sum of finite channel types `C₁ ⊕ C₂` is computable in polynomial time when each branch
is. -/
theorem computable_sum_channel_word
    {C₁ C₂ : Type} [Finite C₁] [Finite C₂]
    {f₁ : C₁ → List Bool → List Bool} {f₂ : C₂ → List Bool → List Bool}
    (hf₁ : ComputableInPolyTime (fun p : C₁ × List Bool => f₁ p.1 p.2)
      (encProd (encFinite C₁) encBits) encBits)
    (hf₂ : ComputableInPolyTime (fun p : C₂ × List Bool => f₂ p.1 p.2)
      (encProd (encFinite C₂) encBits) encBits) :
    ComputableInPolyTime
      (fun p : (C₁ ⊕ C₂) × List Bool => Sum.elim f₁ f₂ p.1 p.2)
      (encProd (encFinite (C₁ ⊕ C₂)) encBits) encBits := by
  refine ComputableInPolyTime.finite_cases (tagEncoding := encFinite (C₁ ⊕ C₂))
    (tag := Prod.fst) (branch := fun choice p => Sum.elim f₁ f₂ choice p.2) (by polytime) ?_
  rintro (c₁ | c₂) <;> polytime

/-- Library infrastructure: disjoint sum of two typed word interfaces. -/
def sum {ι₁ ι₂ : Type} {E₁ : ι₁ → Type} {E₂ : ι₂ → Type}
    (left : WordInterface E₁) (right : WordInterface E₂) :
    WordInterface (E₁ ⊕ₒ E₂) where
  Channel := left.Channel ⊕ right.Channel
  channel := Sum.map left.channel right.channel
  request := Sum.elim left.request right.request
  decodeQuery
    | Sum.inl c, w => Sum.inl (left.decodeQuery c w)
    | Sum.inr c, w => Sum.inr (right.decodeQuery c w)
  decodeQuery_request
    | Sum.inl q => by simp [left.decodeQuery_request]
    | Sum.inr q => by simp [right.decodeQuery_request]
  reply
    | Sum.inl q => left.reply q
    | Sum.inr q => right.reply q
  decodeReply
    | Sum.inl q => left.decodeReply q
    | Sum.inr q => right.decodeReply q
  decodeReply_reply
    | Sum.inl q, r => left.decodeReply_reply q r
    | Sum.inr q, r => right.decodeReply_reply q r
  replyNormalize := Sum.elim left.replyNormalize right.replyNormalize
  reply_decodeReply
    | Sum.inl q, w => left.reply_decodeReply q w
    | Sum.inr q, w => right.reply_decodeReply q w
  computable_replyNormalize := by
    exact computable_sum_channel_word left.computable_replyNormalize right.computable_replyNormalize
  requestNormalize := Sum.elim left.requestNormalize right.requestNormalize
  request_decodeQuery
    | Sum.inl c, w => by
      simpa using left.request_decodeQuery c w
    | Sum.inr c, w => by
      simpa using right.request_decodeQuery c w
  computable_requestNormalize := by
    exact computable_sum_channel_word
      left.computable_requestNormalize right.computable_requestNormalize

/-- Library construction (no cited definition): word interface for a UC protocol
`protocolSpec n In Out NetQ NetR`. -/
abbrev protocol {n : ℕ} {In Out NetQ NetR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (netPort : WordPort NetQ NetR) :
    WordInterface (protocolSpec n In Out NetQ NetR) :=
  sum (net party) (net netPort)

/-- Library construction (no cited definition): word interface for a UC execution environment
`execSpec n In Out AdvQ AdvR`. -/
abbrev exec {n : ℕ} {In Out AdvQ AdvR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR) :
    WordInterface (execSpec n In Out AdvQ AdvR) :=
  sum (net party) (net adv)

/-- Library infrastructure (no cited result): view a `WordInterface` as a partial `OracleCodec`
that accepts exactly canonical `(I.channel q, I.request q)` pairs. -/
def toOracleCodec {ι : Type} {E : ι → Type} (I : WordInterface E) :
    OracleCodec I.Channel ι E where
  encodeQuery q := (I.channel q, I.request q)
  decodeQuery cw :=
    let q := I.decodeQuery cw.1 cw.2
    if (I.channel q, I.request q) = cw then some q else none
  decodeQuery_eq_some_iff request q := by
    constructor
    · intro h
      dsimp only at h
      split_ifs at h with heq
      cases h
      exact heq
    · intro h
      subst h
      dsimp only
      rw [I.decodeQuery_request]
      simp
  encodeReply := I.reply

/-- Library infrastructure (no cited result): present a typed stateful oracle on `I.Channel` by
routing through `I.toOracleCodec.functionOracle` at the `I.requestNormalize`-normalized request.
Unlike calling `I.toOracleCodec.functionOracle` directly (which answers off-image requests with `[]`
without querying `oracle`), `encodeOracle` normalizes every request to
`I.toOracleCodec.encodeQuery (I.decodeQuery cw.1 cw.2)` via `I.request_decodeQuery` and calls
`oracle` once (`encodeOracle_apply`); both agree on encoded requests
(`encodeOracle_eq_functionOracle`).
-/
noncomputable def encodeOracle {ι : Type} {E : ι → Type} {σ : Type}
    (I : WordInterface E) (oracle : (q : ι) → StateT σ PMF (E q)) :
    I.Channel × List Bool → StateT σ PMF (List Bool) :=
  fun cw => I.toOracleCodec.functionOracle oracle (cw.1, I.requestNormalize cw.1 cw.2)

/-- Library infrastructure (no cited result): stateful equation for `I.encodeOracle oracle` on any
`(c, w)` and state `s`, obtained by normalizing `(c, w)` via `I.request_decodeQuery` and applying
`OracleCodec.functionOracle_encodeQuery`. -/
theorem encodeOracle_apply {ι : Type} {E : ι → Type} {σ : Type}
    (I : WordInterface E) (oracle : (q : ι) → StateT σ PMF (E q))
    (c : I.Channel) (w : List Bool) (s : σ) :
    I.encodeOracle oracle (c, w) s =
      (oracle (I.decodeQuery c w) s).map fun x => (I.reply (I.decodeQuery c w) x.1, x.2) := by
  have hreq : (c, I.requestNormalize c w) = I.toOracleCodec.encodeQuery (I.decodeQuery c w) :=
    Prod.ext (I.request_decodeQuery c w).1.symm (I.request_decodeQuery c w).2.symm
  dsimp only [encodeOracle]
  rw [hreq, OracleCodec.functionOracle_encodeQuery]
  rfl

/-- Library infrastructure (no cited result): `I.requestNormalize` fixes every canonical request
word `I.request q` on its channel `I.channel q`. -/
@[simp] theorem requestNormalize_request {ι : Type} {E : ι → Type}
    (I : WordInterface E) (q : ι) :
    I.requestNormalize (I.channel q) (I.request q) = I.request q := by
  rw [← (I.request_decodeQuery (I.channel q) (I.request q)).2, I.decodeQuery_request]

/-- Library infrastructure (no cited result): `I.requestNormalize` is idempotent on every channel
and word. -/
@[simp] theorem requestNormalize_idem {ι : Type} {E : ι → Type}
    (I : WordInterface E) (c : I.Channel) (w : List Bool) :
    I.requestNormalize c (I.requestNormalize c w) = I.requestNormalize c w := by
  have ⟨hch, hreq⟩ := I.request_decodeQuery c w
  calc I.requestNormalize c (I.requestNormalize c w)
      = I.requestNormalize (I.channel (I.decodeQuery c w)) (I.request (I.decodeQuery c w)) := by
        rw [hch, hreq]
    _ = I.request (I.decodeQuery c w) := I.requestNormalize_request _
    _ = I.requestNormalize c w := hreq

/-- Library infrastructure (no cited result): on every canonical query request
`(I.channel q, I.request q)`, the total channel-encoded oracle agrees with
`I.toOracleCodec.functionOracle`. Off-image requests differ: `encodeOracle` normalizes the request
via `I.requestNormalize` before delegating to `I.toOracleCodec.functionOracle` and therefore still
calls `oracle` on `I.decodeQuery`, whereas `OracleCodec.functionOracle` directly returns `[]`. -/
theorem encodeOracle_eq_functionOracle {ι : Type} {E : ι → Type} {σ : Type}
    (I : WordInterface E) (oracle : (q : ι) → StateT σ PMF (E q)) (q : ι) :
    I.encodeOracle oracle (I.channel q, I.request q) =
      I.toOracleCodec.functionOracle oracle (I.channel q, I.request q) := by
  dsimp only [encodeOracle]
  rw [I.requestNormalize_request]

/-- Library infrastructure (no cited result): the encoded oracle of a sum interface routes left and
right channel requests to the respective component encoded oracles. -/
theorem encodeOracle_sum {ι₁ ι₂ : Type} {E₁ : ι₁ → Type} {E₂ : ι₂ → Type} {σ : Type}
    (I₁ : WordInterface E₁) (I₂ : WordInterface E₂)
    (o₁ : (q : ι₁) → StateT σ PMF (E₁ q)) (o₂ : (q : ι₂) → StateT σ PMF (E₂ q)) :
    (I₁.sum I₂).encodeOracle (OracleComp.sumHandler o₁ o₂) =
      fun cw => Sum.elim (fun c₁ => I₁.encodeOracle o₁ (c₁, cw.2))
        (fun c₂ => I₂.encodeOracle o₂ (c₂, cw.2)) cw.1 := by
  funext cw s
  rcases cw with ⟨c | c, w⟩
  · rw [(I₁.sum I₂).encodeOracle_apply _ (.inl c), Sum.elim_inl, I₁.encodeOracle_apply]; rfl
  · rw [(I₁.sum I₂).encodeOracle_apply _ (.inr c), Sum.elim_inr, I₂.encodeOracle_apply]; rfl

/-- Library infrastructure: lower a single typed query to its channel request with reply
truncation to `limit` bits and decoding. -/
def lowerQuery {ι : Type} {E : ι → Type} (I : WordInterface E) (limit : ℕ) (q : ι) :
    FunctionOracleComp I.Channel (E q) :=
  I.decodeReply q <$> (List.take limit <$> ProbOracleComp.query (I.channel q, I.request q))

/-- The function oracle can supply the encoding of any reply that fits the prefix.
This applies to both ordinary requests and requests that carry lent wire positions. -/
theorem mem_support_decodeReply_query {ι Ch : Type} {E : ι → Type} (I : WordInterface E)
    (q : ι) (r : E q) {limit : ℕ} (hr : (I.reply q r).length ≤ limit) (req : Ch × List Bool) :
    r ∈ OracleComp.support (I.decodeReply q <$> (List.take limit <$>
      ProbOracleComp.query (spec := fun _ : Ch × List Bool => List Bool) req)) := by
  refine OracleComp.mem_supportWith_map_iff.mpr ⟨I.reply q r,
    OracleComp.mem_supportWith_map_iff.mpr ⟨I.reply q r, ?_, List.take_of_length_le hr⟩,
    I.decodeReply_reply q r⟩
  simp [ProbOracleComp.query]

private theorem runWith_lowerQuery_at {ι : Type} {E : ι → Type} {σ : Type}
    (I : WordInterface E) {limit : ℕ}
    (oracle : (q : ι) → StateT σ PMF (E q)) (q : ι) (s : σ)
    (hfit : ∀ x ∈ (oracle q s).support, (I.reply q x.1).length ≤ limit) :
    ProbOracleComp.runWith (I.encodeOracle oracle) (I.lowerQuery limit q) s =
      oracle q s := by
  rw [lowerQuery, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, encodeOracle_apply]
  generalize hq : I.decodeQuery (I.channel q) (I.request q) = q'
  rw [I.decodeQuery_request] at hq
  subst hq
  simp only [PMF.map_comp, Function.comp_def]
  exact (Probability.PMF.map_congr_on_support (oracle q s)
    (fun x : E q × σ => (I.decodeReply q (List.take limit (I.reply q x.1)), x.2)) id fun x hx => by
      rw [List.take_of_length_le (hfit x hx), I.decodeReply_reply]; rfl).trans (PMF.map_id _)

/-- Library infrastructure: running a single lowered query against `I.encodeOracle oracle` agrees
with running `oracle` when every supported reply fits in `limit` bits. -/
theorem runWith_lowerQuery {ι : Type} {E : ι → Type} {σ : Type}
    (I : WordInterface E) {limit : ℕ}
    (oracle : (q : ι) → StateT σ PMF (E q))
    (hfit : ∀ q s, ∀ x ∈ (oracle q s).support, (I.reply q x.1).length ≤ limit)
    (q : ι) (s : σ) :
    ProbOracleComp.runWith (I.encodeOracle oracle) (I.lowerQuery limit q) s =
      oracle q s :=
  I.runWith_lowerQuery_at oracle q s (hfit q s)

end WordInterface

namespace WordPort

/-- Library construction (no cited definition): disjoint sum of two typed word ports, e.g. for
`RoutedNetQ` / `RoutedNetR`. -/
def sum {Q₁ R₁ Q₂ R₂ : Type} (p₁ : WordPort Q₁ R₁) (p₂ : WordPort Q₂ R₂) :
    WordPort (Q₁ ⊕ Q₂) (R₁ ⊕ R₂) where
  query := encSum p₁.query p₂.query
  queryDecoder := Decoder.sum p₁.queryDecoder p₂.queryDecoder
  reply := encSum p₁.reply p₂.reply
  replyDecoder := Decoder.sum p₁.replyDecoder p₂.replyDecoder

/-- Library construction (no cited definition): total polynomial-time decoder for unary-encoded
party indices `Fin n` (`n ≥ 1`), reducing arbitrary words modulo `n`. -/
def finDecoder (n : ℕ) [NeZero n] : Decoder (encFinEnum (Fin n)) where
  decode w := ⟨Decoder.unary.decode w % n, Nat.mod_lt _ (NeZero.pos n)⟩
  decode_enc i := Fin.ext (by
    change Decoder.unary.decode (encFinEnum (Fin n) i) % n = i.val
    rw [encFinEnum_fin_apply, Decoder.unary.decode_enc i.val]
    exact Nat.mod_eq_of_lt i.isLt)
  computable :=
    ((ComputableInPolyTime.unary_finMod (NeZero.pos n) (encFinEnum (Fin n))).comp
      Decoder.unary.computableInPolyTime).exists_degree

/-- Library construction (no cited definition): party-port word presentation for `n ≥ 1`
(`[NeZero n]`) parties, encoding party indices in unary and decoding arbitrary words modulo `n`.
-/
def party {n : ℕ} [NeZero n] {In Out : Type} (input : WordPort In Out) :
    WordPort (Fin n × In) (Option Out) where
  query := encProd (encFinEnum (Fin n)) input.query
  queryDecoder := Decoder.pair (finDecoder n) input.queryDecoder
  reply := encSilentOption input.reply
  replyDecoder := Decoder.option input.replyDecoder

/-- Library infrastructure (no cited result): `WordPort.party input` exposes the decoded party
index `Fin n` in polynomial time. -/
theorem computable_partyIndex {n : ℕ} [NeZero n] {In Out : Type}
    (input : WordPort In Out) :
    ComputableInPolyTime (fun w => ((WordPort.party (n := n) input).queryDecoder.decode w).1)
      encBits (encFinite (Fin n)) :=
  (ComputableInPolyTime.of_finite (id : Fin n → Fin n)
    (encIn := encFinEnum (Fin n)) (encOut := encFinite (Fin n))).comp (by
      have _ := (WordPort.party (n := n) input).queryDecoder.computableInPolyTime
      polytime)

end WordPort

end Crypto.Protocols.UC

namespace ProbOracleComp

open Crypto.Protocols.UC
open Cslib.Probability

/-- Library construction (no cited definition): lower a typed program `ProbOracleComp E α` to a
word program over `I.Channel` via `ProbOracleComp.simulate (I.lowerQuery limit)`, keeping private
samples private and truncating each word reply to `limit` bits before decoding. -/
def lowerWith {ι : Type} {E : ι → Type} {α : Type}
    (I : WordInterface E) (limit : ℕ) (program : ProbOracleComp E α) :
    FunctionOracleComp I.Channel α :=
  simulate (I.lowerQuery limit) program

/-- Library infrastructure (no cited result): a typed program lowered with reply bound `limit` has
the joint law of the typed program against every typed stateful oracle whose supported replies
preserve invariant `inv` and encode within `limit` bits. -/
theorem runWith_lowerWith_of_inv {ι : Type} {E : ι → Type} {α σ : Type} (I : WordInterface E)
    {limit : ℕ} (oracle : (q : ι) → StateT σ PMF (E q)) (inv : σ → Prop)
    (hstep : ∀ q s, inv s → ∀ x ∈ (oracle q s).support, (I.reply q x.1).length ≤ limit ∧ inv x.2)
    (program : ProbOracleComp E α) (s : σ) (hs : inv s) :
    runWith (I.encodeOracle oracle) (program.lowerWith I limit) s =
      runWith oracle program s := by
  rw [lowerWith, runWith_simulate]
  have h := runWith_map_state_of_invariant oracle
    (fun q => runWith (I.encodeOracle oracle) (I.lowerQuery limit q))
    id inv (fun q s hs a s' hm => (hstep q s hs (a, s') hm).2)
    (fun q s hs => by
      dsimp only [id_eq]
      rw [I.runWith_lowerQuery_at oracle q s (fun x hx => (hstep q s hs x hx).1),
        show (fun x : E q × σ => match x with | (a, s') => (a, s')) = id by funext ⟨_, _⟩; rfl,
        PMF.map_id])
    program s hs
  simpa only [id_eq, Prod.mk.eta, show (fun x : α × σ => x) = id from rfl, PMF.map_id] using h.symm

/-- Library infrastructure (no cited result): a typed program lowered with reply bound `limit` has
the joint law of the typed program against every typed stateful oracle whose encoded replies fit in
`limit` bits. -/
theorem runWith_lowerWith {ι : Type} {E : ι → Type} {α : Type} (I : WordInterface E)
    {limit : ℕ} {σ : Type} (oracle : (q : ι) → StateT σ PMF (E q))
    (hfit : ∀ q s, ∀ x ∈ (oracle q s).support, (I.reply q x.1).length ≤ limit)
    (program : ProbOracleComp E α) (s : σ) :
    runWith (I.encodeOracle oracle) (program.lowerWith I limit) s =
      runWith oracle program s :=
  runWith_lowerWith_of_inv I oracle (fun _ => True)
    (fun q s _ x hx => ⟨hfit q s x hx, trivial⟩) program s trivial

/-- Library infrastructure (no cited result): lowering preserves deterministic `pure` outputs. -/
@[simp] theorem lowerWith_pure {ι α : Type} {E : ι → Type} (I : WordInterface E)
    (limit : ℕ) (a : α) :
    lowerWith I limit (pure a) = pure a := rfl

/-- Library infrastructure (no cited result): lowering preserves private coin draws. -/
@[simp] theorem lowerWith_sample {ι α : Type} {E : ι → Type} (I : WordInterface E)
    (limit : ℕ) (p : ProbComp α) :
    lowerWith I limit (sample p) = sample p :=
  simulate_sample _ _

/-- Library infrastructure (no cited result): lowering distributes across sequential
composition. -/
@[simp] theorem lowerWith_bind {ι α β : Type} {E : ι → Type} (I : WordInterface E)
    (limit : ℕ) (program : ProbOracleComp E α) (next : α → ProbOracleComp E β) :
    lowerWith I limit (program >>= next) =
      (lowerWith I limit program >>= fun a => lowerWith I limit (next a)) :=
  simulate_bind _ _ _

/-- Library infrastructure (no cited result): lowering commutes with functorial mapping. -/
theorem lowerWith_map {ι α β : Type} {E : ι → Type} (I : WordInterface E)
    (limit : ℕ) (f : α → β) (program : ProbOracleComp E α) :
    lowerWith I limit (f <$> program) = f <$> lowerWith I limit program :=
  simulate_map _ f program

/-- Library infrastructure (no cited result): lowering distributes over `Option.elim`. -/
@[simp] theorem lowerWith_option_elim {ι α β : Type} {E : ι → Type} (I : WordInterface E)
    (limit : ℕ) (o : Option α) (n : ProbOracleComp E β)
    (s : α → ProbOracleComp E β) :
    lowerWith I limit (o.elim n s) =
      o.elim (lowerWith I limit n) (fun a => lowerWith I limit (s a)) := by
  cases o <;> rfl

/-- Library infrastructure (no cited result): lowering distributes over `ite`. -/
@[simp] theorem lowerWith_ite {ι α : Type} {E : ι → Type} (I : WordInterface E)
    (limit : ℕ) (p : Prop) [Decidable p] (a b : ProbOracleComp E α) :
    lowerWith I limit (if p then a else b) =
      if p then lowerWith I limit a else lowerWith I limit b :=
  apply_ite _ _ _ _

/-- Library infrastructure (no cited result): lowering a typed program to words does not enlarge
its set of possible results. -/
theorem support_lowerWith_subset {ι : Type} {E : ι → Type} {α : Type}
    (I : WordInterface E) (limit : ℕ) (prog : ProbOracleComp E α) :
    OracleComp.support (ProbOracleComp.lowerWith I limit prog) ⊆ OracleComp.support prog :=
  support_simulate_subset _ prog

/-- Running a lowered program against a function oracle on `σ` agrees with running it against a
closed machine `M`, mapped through `toState : M.State → σ`, once every single lowered query
agrees. -/
theorem runWith_lowerWith_eq_map_closeEval_runFrom {ι α σ : Type} {E : ι → Type}
    (I : WordInterface E) (limit : ℕ)
    (oracle : I.Channel × List Bool → StateT σ PMF (List Bool))
    (M : Machine OracleSpec.empty E) (toState : M.State → σ)
    (hstep : ∀ q s, ProbOracleComp.runWith oracle (I.lowerQuery limit q) (toState s) =
      (Machine.closeEval ((M.handle q).run s)).map (Prod.map id toState))
    (prog : ProbOracleComp E α) (s : M.State) :
    ProbOracleComp.runWith oracle (prog.lowerWith I limit) (toState s) =
      (Machine.closeEval (M.runFrom prog s)).map (Prod.map id toState) := by
  rw [lowerWith, runWith_simulate, Machine.closeEval_runFrom]
  exact (ProbOracleComp.runWith_map_state
    (fun q t => Machine.closeEval ((M.handle q).run t))
    (fun q st => ProbOracleComp.runWith oracle (I.lowerQuery limit q) st)
    toState (fun q t => (hstep q t).symm) prog s).symm

end ProbOracleComp

namespace Crypto.Protocols.UC.WordInterface

open Turing.MultiTapeTM
open Cslib.Probability

/-- Library infrastructure (no cited result): one lowered typed query, re-encoded, is uniform
strict oracle PPT on `I.Channel` when its channel, request, and reply bound are computed in
polynomial time. This consumes the `replyNormalize` and `computable_replyNormalize` interface
certificates. -/
theorem isOraclePPTOn_lowerWith_query {ι α : Type} {E : ι → Type}
    (I : WordInterface E) {input : α ↪ List Bool}
    {query : α → ι} {limit : α → ℕ}
    (hchannel : ComputableInPolyTime (fun a => I.channel (query a)) input (encFinite I.Channel))
    (hrequest : ComputableInPolyTime (fun a => I.request (query a)) input encBits)
    (hlimit : ComputableInPolyTime limit input encUnary) :
    IsOraclePPTOn input encBits (fun a =>
      I.reply (query a) <$>
        ProbOracleComp.lowerWith I (limit a) (ProbOracleComp.query (query a))) := by
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, lowerQuery,
    Functor.map_map, I.reply_decodeReply]
  have _ := I.computable_replyNormalize
  exact (IsOraclePPTOn.query_take_with hchannel hrequest hlimit).map_with (by polytime)

/-- Library infrastructure (no cited result): a lowered, re-encoded decoded query
`I.decodeQuery (ch a) (word a)` is uniform strict oracle PPT when its channel, request word, and
reply bound are computable in polynomial time. -/
theorem isOraclePPTOn_lowerWith_decodeQuery {ι α : Type} {E : ι → Type}
    (I : WordInterface E) {input : α ↪ List Bool}
    {ch : α → I.Channel} {word : α → List Bool} {limit : α → ℕ}
    (hch : ComputableInPolyTime ch input (encFinite I.Channel))
    (hword : ComputableInPolyTime word input encBits)
    (hlimit : ComputableInPolyTime limit input encUnary) :
    IsOraclePPTOn input encBits (fun a =>
      I.reply (I.decodeQuery (ch a) (word a)) <$>
        ProbOracleComp.lowerWith I (limit a)
          (ProbOracleComp.query (I.decodeQuery (ch a) (word a)))) := by
  refine I.isOraclePPTOn_lowerWith_query ?_ ?_ hlimit
  · simpa only [fun a => (I.request_decodeQuery (ch a) (word a)).1] using hch
  · simpa only [Function.comp_def, ← fun a => (I.request_decodeQuery (ch a) (word a)).2] using
      I.computable_requestNormalize.comp (hch.prod hword)

/-! ### Canonical-request normalizer -/

/-- Rewrite every external word query `(c, w)` of a word program to its canonical representative
`(c, I.requestNormalize c w)`, preserving private coin draws and returning oracle replies
verbatim. -/
def normalizeRequests {ι α : Type} {E : ι → Type} (I : WordInterface E)
    (program : FunctionOracleComp I.Channel α) : FunctionOracleComp I.Channel α :=
  ProbOracleComp.simulate
    (fun cw => ProbOracleComp.query (cw.1, I.requestNormalize cw.1 cw.2)) program

/-- Request normalization preserves returned values. -/
@[simp] theorem normalizeRequests_pure {ι α : Type} {E : ι → Type} (I : WordInterface E)
    (a : α) : I.normalizeRequests (pure a) = pure a := rfl

/-- Request normalization distributes over bind. -/
@[simp] theorem normalizeRequests_bind {ι α β : Type} {E : ι → Type} (I : WordInterface E)
    (program : FunctionOracleComp I.Channel α) (next : α → FunctionOracleComp I.Channel β) :
    I.normalizeRequests (program >>= next) =
      (I.normalizeRequests program >>= fun a => I.normalizeRequests (next a)) :=
  ProbOracleComp.simulate_bind _ _ _

/-- Request normalization commutes with mapping. -/
@[simp] theorem normalizeRequests_map {ι α β : Type} {E : ι → Type} (I : WordInterface E)
    (f : α → β) (program : FunctionOracleComp I.Channel α) :
    I.normalizeRequests (f <$> program) = f <$> I.normalizeRequests program :=
  ProbOracleComp.simulate_map _ _ _

/-- Request normalization preserves private samples. -/
@[simp] theorem normalizeRequests_sample {ι α : Type} {E : ι → Type} (I : WordInterface E)
    (program : ProbComp α) :
    I.normalizeRequests (ProbOracleComp.sample program) = ProbOracleComp.sample program :=
  ProbOracleComp.simulate_sample _ _

/-- Request normalization rewrites a single query `(c, w)` to `(c, I.requestNormalize c w)`. -/
@[simp] theorem normalizeRequests_query {ι : Type} {E : ι → Type} (I : WordInterface E)
    (cw : I.Channel × List Bool) :
    I.normalizeRequests (ProbOracleComp.query cw) =
      ProbOracleComp.query (cw.1, I.requestNormalize cw.1 cw.2) :=
  ProbOracleComp.simulate_query _ _

/-- Interacting with the total normalized oracle `I.encodeOracle oracle` produces the exact same
joint output and oracle-state distribution as running `I.normalizeRequests program` against
`I.toOracleCodec.functionOracle oracle` (which leaves oracle state unchanged on off-image requests),
for every word program (including off-image queries). -/
theorem runWith_encodeOracle_eq_functionOracle_normalizeRequests {ι α σ : Type} {E : ι → Type}
    (I : WordInterface E) (oracle : (q : ι) → StateT σ PMF (E q))
    (program : FunctionOracleComp I.Channel α) (s : σ) :
    ProbOracleComp.runWith (I.encodeOracle oracle) program s =
      ProbOracleComp.runWith (I.toOracleCodec.functionOracle oracle)
        (I.normalizeRequests program) s := by
  rw [normalizeRequests, ProbOracleComp.runWith_simulate]
  congr 1
  funext cw t
  rw [ProbOracleComp.runWith_query]
  rfl

/-- Interacting with `I.encodeOracle oracle` produces the same joint output and oracle-state law as
running the typed adaptation `I.toOracleCodec.adapt (I.normalizeRequests program)` directly against
`oracle`. -/
theorem runWith_encodeOracle_eq_adapt_normalizeRequests {ι α σ : Type} {E : ι → Type}
    (I : WordInterface E) (oracle : (q : ι) → StateT σ PMF (E q))
    (program : FunctionOracleComp I.Channel α) (s : σ) :
    ProbOracleComp.runWith (I.encodeOracle oracle) program s =
      ProbOracleComp.runWith oracle (I.toOracleCodec.adapt (I.normalizeRequests program)) s := by
  rw [I.runWith_encodeOracle_eq_functionOracle_normalizeRequests, I.toOracleCodec.runWith_adapt]

/-- Every external query issued by `I.normalizeRequests program` is a canonical
`(I.channel q, I.request q)` pair. -/
theorem queriesSatisfy_normalizeRequests {ι α : Type} {E : ι → Type}
    (I : WordInterface E) (program : FunctionOracleComp I.Channel α) :
    (I.normalizeRequests program).QueriesSatisfy
      (fun cw => ∃ q : ι, cw = (I.channel q, I.request q)) := by
  refine ProbOracleComp.queriesSatisfy_simulate (fun cw => ?_) program
  exact ProbOracleComp.QueriesSatisfy.query
    ⟨I.decodeQuery cw.1 cw.2,
      Prod.ext (I.request_decodeQuery cw.1 cw.2).1.symm
        (I.request_decodeQuery cw.1 cw.2).2.symm⟩

/-- Any word program whose queries are already canonical is fixed identically by
`I.normalizeRequests`. -/
theorem normalizeRequests_eq_self {ι α : Type} {E : ι → Type}
    (I : WordInterface E) {program : FunctionOracleComp I.Channel α}
    (h : program.QueriesSatisfy (fun cw => ∃ q : ι, cw = (I.channel q, I.request q))) :
    I.normalizeRequests program = program := by
  rw [normalizeRequests, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine (OracleComp.QueriesSatisfy.interpret_congr h fun q hq => ?_).trans
    (OracleComp.interpret_query_eq_self program)
  cases q with
  | inl n => exact ProbOracleComp.sample_unifFin n
  | inr cw =>
    rcases hq with ⟨q, rfl⟩
    simp only [OracleComp.sumHandler, I.requestNormalize_request]
    rfl

/-- Canonical-request normalization is idempotent. -/
@[simp] theorem normalizeRequests_idempotent {ι α : Type} {E : ι → Type}
    (I : WordInterface E) (program : FunctionOracleComp I.Channel α) :
    I.normalizeRequests (I.normalizeRequests program) = I.normalizeRequests program :=
  I.normalizeRequests_eq_self (I.queriesSatisfy_normalizeRequests program)

/-- Every external query issued by a lowered typed program `program.lowerWith I limit` is
canonical. -/
theorem queriesSatisfy_lowerWith {ι α : Type} {E : ι → Type}
    (I : WordInterface E) (limit : ℕ) (program : ProbOracleComp E α) :
    (program.lowerWith I limit).QueriesSatisfy
      (fun cw => ∃ q : ι, cw = (I.channel q, I.request q)) := by
  refine ProbOracleComp.queriesSatisfy_simulate (fun q => ?_) program
  simp only [lowerQuery, OracleComp.queriesSatisfy_map_iff]
  exact ProbOracleComp.QueriesSatisfy.query ⟨q, rfl⟩

/-- Lowered typed programs are already canonical and therefore fixed by `I.normalizeRequests`. -/
@[simp] theorem normalizeRequests_lowerWith {ι α : Type} {E : ι → Type}
    (I : WordInterface E) (limit : ℕ) (program : ProbOracleComp E α) :
    I.normalizeRequests (program.lowerWith I limit) = program.lowerWith I limit :=
  I.normalizeRequests_eq_self (I.queriesSatisfy_lowerWith limit program)

/-- For any word program whose queries are all canonical, `I.encodeOracle oracle` and
`I.toOracleCodec.functionOracle oracle` induce the same joint output and oracle-state law. -/
theorem runWith_encodeOracle_eq_functionOracle_of_queriesSatisfy {ι α σ : Type} {E : ι → Type}
    (I : WordInterface E) (oracle : (q : ι) → StateT σ PMF (E q))
    {program : FunctionOracleComp I.Channel α}
    (h : program.QueriesSatisfy (fun cw => ∃ q : ι, cw = (I.channel q, I.request q)))
    (s : σ) :
    ProbOracleComp.runWith (I.encodeOracle oracle) program s =
      ProbOracleComp.runWith (I.toOracleCodec.functionOracle oracle) program s := by
  rw [I.runWith_encodeOracle_eq_functionOracle_normalizeRequests, I.normalizeRequests_eq_self h]

/-- Canonical-request normalization preserves cost budgets when every normalized request costs at
most the original request and private sample costs `coinCost` are preserved. -/
theorem isCostBounded_normalizeRequests {ι α : Type} {E : ι → Type} (I : WordInterface E)
    {coinCost : ℕ → ℕ} {cost cost' : I.Channel × List Bool → ℕ}
    (hcost : ∀ cw, cost' (cw.1, I.requestNormalize cw.1 cw.2) ≤ cost cw)
    {program : FunctionOracleComp I.Channel α} {n : ℕ}
    (h : OracleComp.IsCostBounded (Sum.elim coinCost cost) program n) :
    OracleComp.IsCostBounded (Sum.elim coinCost cost') (I.normalizeRequests program) n :=
  ProbOracleComp.isCostBounded_simulate
    (fun cw => (OracleComp.IsCostBounded.query (cost := Sum.elim coinCost cost')
      (Sum.inr (cw.1, I.requestNormalize cw.1 cw.2))).mono (hcost cw)) h

/-- Canonical-request normalization preserves external query budgets. -/
theorem isQueryBounded_normalizeRequests {ι α : Type} {E : ι → Type}
    (I : WordInterface E) {program : FunctionOracleComp I.Channel α} {n : ℕ}
    (h : program.IsQueryBounded n) :
    (I.normalizeRequests program).IsQueryBounded n :=
  I.isCostBounded_normalizeRequests (fun _ => le_rfl) h

/-- Lowering a typed program to words preserves external query budgets. -/
theorem isQueryBounded_lowerWith {ι α : Type} {E : ι → Type}
    (I : WordInterface E) (limit : ℕ) {program : ProbOracleComp E α} {n : ℕ}
    (h : program.IsQueryBounded n) :
    (program.lowerWith I limit).IsQueryBounded n := by
  refine ProbOracleComp.IsQueryBounded.simulate (fun q => ?_) h
  simp only [lowerQuery, OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

/-- Canonical-request normalization preserves uniform strict oracle PPT for arbitrary word
adversaries, with no extra reply-length assumption: a polynomial-time realizing machine running for
`T` steps cannot inspect beyond the first `T` bits of any oracle reply
(`Turing.MultiTapePTM.runOracle_eq_simulate_take`), so normalizing each request and taking `T`
reply bits realizes `I.normalizeRequests` identically against every stateful external oracle. -/
theorem isOraclePPTOn_normalizeRequests {ι α β : Type} {E : ι → Type}
    (I : WordInterface E) {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → FunctionOracleComp I.Channel β}
    (hprogram : IsOraclePPTOn input output program) :
    IsOraclePPTOn input output (fun a => I.normalizeRequests (program a)) := by
  have _ := I.computable_requestNormalize
  simpa [normalizeRequests] using hprogram.simulate_guardedQueries
    (operationEncoding := encFinite I.Channel) (valid := fun _ => true)
    (encode := fun p => (p.2.1, I.requestNormalize p.2.1 p.2.2))
    (ComputableInPolyTime.const true) (by polytime)

end Crypto.Protocols.UC.WordInterface

end Cslib
