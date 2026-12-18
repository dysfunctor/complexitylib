/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.ChameleonHash
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Security and Ideal-Sampling Reductions for Chameleon Hash Functions

Provides concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` bounds, finite-control
`ControlProfile` reductions to `PrimeOrderGroupFamily.discreteLogGame`, and boundary-separation
counterexamples on top of `CslibFrontier.Crypto.Primitives.ChameleonHash`.

Every word-level key and randomness game here samples ideally via exact mathematical
`PMF.uniformOfFintype` / `dlValidKeyDist` rather than bounded fair-coin `ProbComp` samplers; the
fair-coin key/randomness bridge lives in `CslibFrontier.Crypto.Primitives.ChameleonHash.ProbComp`
and the downstream chameleon-signature consumer lives in
`CslibFrontier.Crypto.Primitives.ChameleonSignature`. Among the two collision games,
`dlChameleonValidCollisionGameIdeal` draws
strictly nonzero trapdoor keys from `dlValidKeyDist` (matching `dlWordTrapdoorRealGameIdeal` so
every key satisfies `ValidKey`), whereas `dlChameleonCollisionGameIdeal` draws arbitrary exponents
`α : ZMod (F.order d)` (including `α = 0`, where `pk = 0` fails `ValidKey` and
`advantage_trapdoor_dlInvalidKeyDistinguisher_eq_one` breaks trapdoor indistinguishability with
advantage `1`) as an intermediate `loss = 1` step.

## Main definitions

* `Cslib.Crypto.ChameleonHash.trapdoorRealGame`, `Cslib.Crypto.ChameleonHash.trapdoorIdealGame`:
  generic two-stage trapdoor indistinguishability games over `TwoStage` and `MessagePair`.
* `Cslib.Crypto.ChameleonHash.collisionGame`, `Cslib.Crypto.ChameleonHash.trapdoorCollider`:
  generic chameleon-hash collision-finding game and computable trapdoor collision finder for any
  `ChameleonHash` instance.
* `Cslib.Crypto.PrimeOrderGroupFamily.dlValidKeyDist`: uniform distribution over valid nonzero
  `(pk, sk)` key pairs for `dlChameleonHash`.
* `Cslib.Crypto.PrimeOrderGroupFamily.dlWordTrapdoorRealGameIdeal`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlWordTrapdoorIdealGameIdeal`: ideal-sampling
  setup-parameterized word-level trapdoor indistinguishability games.
* `Cslib.Crypto.PrimeOrderGroupFamily.WordDLCollision`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encWordDLCollision`: structured word-level collision
  candidate and its `enc_structure` encoding.
* `Cslib.Crypto.PrimeOrderGroupFamily.dlWordKeyCollisionGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonCollisionGameIdeal`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonValidCollisionGameIdeal`: fixed-key and
  ideal-sampling word-level collision games over uniform `ZMod (F.order d)` exponents and
  nonzero `dlValidKeyDist` trapdoor keys.
* `Cslib.Crypto.PrimeOrderGroupFamily.dlExtractCollisionWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonToDLAdversary`: computable word-level extraction
  and reduction from `dlChameleonHash` collision finding to `discreteLogGame`.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinChameleonCollisionControl`: finite-control concrete
  resource predicate for word-level chameleon-hash collision finders.
* `Cslib.Crypto.PrimeOrderGroupFamily.dlWordTrapdoorCollider`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlInvalidKeyDistinguisher`: computable collision and
  invalid-key counterexamples.

## Main results

* `Cslib.Crypto.ChameleonHash.trapdoorIndistinguishableWithin_zero`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlWordTrapdoorIndistinguishableWithin_zero_ideal`: zero-error
  concrete trapdoor indistinguishability and asymptotic `ChameleonHash.trapdoorIndistinguishable`.
* `Cslib.Crypto.PrimeOrderGroupFamily.mem_support_dlValidKeyDist_iff`: exact support
  characterization of `dlValidKeyDist`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_dlChameleonToDLAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinControlProfile_dlChameleonToDLAdversary`:
  uniform strict-PPT and finite-control overhead preservation for `dlChameleonToDLAdversary`.
* `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonCollisionGame_ideal_controlWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonValidCollisionGame_ideal_controlWithin`:
  concrete finite-control collision-to-DLOG transfers (`loss = 1` and `loss = 2`).
* `Cslib.Crypto.ChameleonHash.succProbability_collisionGame_trapdoorCollider_eq_one`,
  `PrimeOrderGroupFamily.succProbability_dlWordKeyCollisionGame_trapdoorCollider_eq_one`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_dlWordTrapdoorCollider`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_trapdoor_dlInvalidKeyDistinguisher_eq_one`:
  probability-`1` trapdoor collision breaks and `ValidKey` boundary separations.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

namespace ChameleonHash

section TrapdoorIndistinguishability

variable {Key Trapdoor Msg Rand Out State : Type}

/-- Real trapdoor game: sample `(pk, sk) ← keygen n`, let `TwoStage` adversary `adv n` choose
`(msgPair, st)`, sample uniform `r : Rand`, and feed
`(ch.hash pk msgPair.msg₀ r, ch.forge sk msgPair.msg₀ r msgPair.msg₁)` to `(adv n).guess`. -/
@[expose] noncomputable def trapdoorRealGame [Fintype Rand] [Nonempty Rand]
    (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    (keygen : ℕ → PMF (Key × Trapdoor))
    (adv : ℕ → TwoStage Key (MessagePair Msg) (Out × Rand) Bool State) (n : ℕ) : Game := do
  let (pk, sk) ← keygen n
  let (msgPair, st) ← ProbComp.eval ((adv n).choose pk)
  let r ← PMF.uniformOfFintype Rand
  ProbComp.eval
    ((adv n).guess st (ch.hash pk msgPair.msg₀ r, ch.forge sk msgPair.msg₀ r msgPair.msg₁))

/-- Ideal trapdoor game: sample `(pk, _) ← keygen n`, let `TwoStage` adversary `adv n` choose
`(msgPair, st)`, sample uniform `r' : Rand`, and feed `(ch.hash pk msgPair.msg₁ r', r')` to
`(adv n).guess`. -/
@[expose] noncomputable def trapdoorIdealGame [Fintype Rand] [Nonempty Rand]
    (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    (keygen : ℕ → PMF (Key × Trapdoor))
    (adv : ℕ → TwoStage Key (MessagePair Msg) (Out × Rand) Bool State) (n : ℕ) : Game := do
  let (pk, _) ← keygen n
  let (msgPair, st) ← ProbComp.eval ((adv n).choose pk)
  let r' ← PMF.uniformOfFintype Rand
  ProbComp.eval ((adv n).guess st (ch.hash pk msgPair.msg₁ r', r'))

/-- Whenever every key pair in `(keygen n).support` satisfies `ch.ValidKey pk sk`, the real and
ideal trapdoor games have identical distributions at parameter `n`. -/
theorem trapdoorRealGame_eq_idealGame [Fintype Rand] [Nonempty Rand]
    (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    (keygen : ℕ → PMF (Key × Trapdoor)) (n : ℕ)
    (hvalid : ∀ pk sk, (pk, sk) ∈ (keygen n).support → ch.ValidKey pk sk)
    (adv : ℕ → TwoStage Key (MessagePair Msg) (Out × Rand) Bool State) :
    ch.trapdoorRealGame keygen adv n = ch.trapdoorIdealGame keygen adv n := by
  unfold trapdoorRealGame trapdoorIdealGame
  refine PMF.bind_congr_on_support (keygen n) _ _ fun ⟨pk, sk⟩ hkey => ?_
  refine PMF.bind_congr_on_support _ _ _ fun ⟨msgPair, st⟩ _ => ?_
  simpa [pmf_norm] using congrArg
    (·.bind fun p => ProbComp.eval ((adv n).guess st p))
    (ch.eval_forge_pair_eq (hvalid pk sk hkey) msgPair.msg₀ msgPair.msg₁)

/-- **Concrete zero-error trapdoor indistinguishability**: for every resource type and
admissibility predicate `Within`, valid key generation guarantees distinguishing advantage `0`. -/
theorem trapdoorIndistinguishableWithin_zero [Fintype Rand] [Nonempty Rand]
    (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    (keygen : ℕ → PMF (Key × Trapdoor))
    (hvalid : ∀ n pk sk, (pk, sk) ∈ (keygen n).support → ch.ValidKey pk sk)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → TwoStage Key (MessagePair Msg) (Out × Rand) Bool State) → Prop) :
    Game.IndistinguishableWithin (ch.trapdoorRealGame keygen) (ch.trapdoorIdealGame keygen)
      Within (fun _ _ => 0) :=
  fun n _ adv _ => by simp [ch.trapdoorRealGame_eq_idealGame keygen n (hvalid n) adv]

/-- **Asymptotic trapdoor indistinguishability**: unconditional indistinguishability against
every class `Admissible` of adversaries when every generated key pair is valid. -/
theorem trapdoorIndistinguishable [Fintype Rand] [Nonempty Rand]
    (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    (keygen : ℕ → PMF (Key × Trapdoor))
    (hvalid : ∀ n pk sk, (pk, sk) ∈ (keygen n).support → ch.ValidKey pk sk)
    (Admissible : (ℕ → TwoStage Key (MessagePair Msg) (Out × Rand) Bool State) → Prop) :
    Game.Indistinguishable (ch.trapdoorRealGame keygen) (ch.trapdoorIdealGame keygen)
      Admissible :=
  fun adv _ => by
    have heq (n : ℕ) := ch.trapdoorRealGame_eq_idealGame keygen n (hvalid n) adv
    simp [heq, Game.advantage]

end TrapdoorIndistinguishability

section CollisionGame

variable {Key Trapdoor Msg Rand Out : Type}

/-- Generic chameleon-hash collision-finding game: draw `pk ← keyDist n`, run `adv n pk` to
obtain two pairs `((m₀, r₀), (m₁, r₁))`, and accept iff `(m₀, r₀) ≠ (m₁, r₁)` and their hashes
under `pk` coincide. -/
@[expose] noncomputable def collisionGame
    (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    [DecidableEq Msg] [DecidableEq Rand] [DecidableEq Out]
    (keyDist : ℕ → PMF Key)
    (adv : ℕ → Key → ProbComp ((Msg × Rand) × (Msg × Rand))) (n : ℕ) : Game := do
  let pk ← keyDist n
  let ((m₀, r₀), (m₁, r₁)) ← ProbComp.eval (adv n pk)
  return decide ((m₀, r₀) ≠ (m₁, r₁) ∧ ch.hash pk m₀ r₀ = ch.hash pk m₁ r₁)

/-- Computable trapdoor collision finder: given trapdoor `sk` and distinct challenge messages
`m₀ ≠ m₁` with randomness `r₀`, outputs `((m₀, r₀), (m₁, ch.forge sk m₀ r₀ m₁))`. -/
def trapdoorCollider (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    (sk : Trapdoor) (m₀ : Msg) (r₀ : Rand) (m₁ : Msg) :
    ℕ → Key → ProbComp ((Msg × Rand) × (Msg × Rand)) :=
  fun _ _ => pure ((m₀, r₀), (m₁, ch.forge sk m₀ r₀ m₁))

/-- Knowing a valid trapdoor `sk` for `pk` yields collision probability `1` at `keyDist _ = pure pk`
whenever `m₀ ≠ m₁`. -/
theorem succProbability_collisionGame_trapdoorCollider_eq_one
    (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    [DecidableEq Msg] [DecidableEq Rand] [DecidableEq Out]
    {pk : Key} {sk : Trapdoor} (hvalid : ch.ValidKey pk sk)
    {m₀ m₁ : Msg} (hm : m₀ ≠ m₁) (r₀ : Rand) (n : ℕ) :
    Game.succProbability
      (ch.collisionGame (fun _ => PMF.pure pk) (ch.trapdoorCollider sk m₀ r₀ m₁) n) = 1 := by
  have hne : (m₀, r₀) ≠ (m₁, ch.forge sk m₀ r₀ m₁) := fun h => hm (congrArg Prod.fst h)
  simp [Game.succProbability, collisionGame, trapdoorCollider, hne, ch.hash_forge hvalid m₀ r₀ m₁]

end CollisionGame

end ChameleonHash

namespace PrimeOrderGroupFamily

variable (F : PrimeOrderGroupFamily)

/-- Uniform distribution over valid `(pk, sk)` pairs for `F.dlChameleonHash d`, drawing nonzero
`sk : ZMod (F.order d)` uniformly and setting `pk := sk • F.generator d`. -/
@[expose] noncomputable def dlValidKeyDist (d : F.Desc) :
    PMF (F.Carrier d × ZMod (F.order d)) :=
  letI : Nontrivial (ZMod (F.order d)) := ZMod.nontrivial_iff.mpr (F.prime_order d).ne_one
  have : Nonempty {sk : ZMod (F.order d) // sk ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  (PMF.uniformOfFintype {sk : ZMod (F.order d) // sk ≠ 0}).map fun sk =>
    (sk.val • F.generator d, sk.val)

private theorem nonempty_nonzero_zmod (d : F.Desc) :
    Nonempty {sk : ZMod (F.order d) // sk ≠ 0} :=
  letI : Nontrivial (ZMod (F.order d)) := ZMod.nontrivial_iff.mpr (F.prime_order d).ne_one
  ⟨⟨1, one_ne_zero⟩⟩

/-- Exact support characterization of `dlValidKeyDist d`: a pair `(pk, sk)` lies in
`(F.dlValidKeyDist d).support` iff `(F.dlChameleonHash d).ValidKey pk sk`. -/
theorem mem_support_dlValidKeyDist_iff {d : F.Desc}
    {pk : F.Carrier d} {sk : ZMod (F.order d)} :
    (pk, sk) ∈ (F.dlValidKeyDist d).support ↔ (F.dlChameleonHash d).ValidKey pk sk := by
  have := F.nonempty_nonzero_zmod d
  constructor
  · intro hmem
    rcases (PMF.mem_support_map_iff _ _ _).mp hmem with ⟨⟨s, hs⟩, -, hpair⟩
    cases hpair
    exact ⟨hs, rfl⟩
  · rintro ⟨hs, hpk⟩
    refine (PMF.mem_support_map_iff _ _ _).mpr ⟨⟨sk, hs⟩, ?_, ?_⟩
    · simp [PMF.uniformOfFintype_apply]
    · exact Prod.ext hpk rfl

/-! ### Setup-parameterized ideal word-level trapdoor indistinguishability -/

/-- Ideal-sampling word-level real trapdoor indistinguishability game for `dlChameleonHash` (not a
fair-coin `ProbComp` sampler): draws `d ← setup n`, `(pk, sk) ← F.dlValidKeyDist d`, and uniform
`r ← PMF.uniformOfFintype (ZMod (F.order d))`, giving `(d, F.encode d pk)` to `(adv n).choose`
and `(F.encode d h, r'.val.bits)` to `(adv n).guess`. -/
@[expose] noncomputable def dlWordTrapdoorRealGameIdeal (setup : ℕ → PMF F.Desc)
    (adv : ℕ → TwoStage (List Bool) (MessagePair (List Bool)) (List Bool × List Bool)
      Bool (List Bool))
    (n : ℕ) : Game := do
  let d ← setup n
  let (pk, sk) ← F.dlValidKeyDist d
  let (msgPair, st) ← ProbComp.eval ((adv n).choose (encProd F.encDesc encBits (d, F.encode d pk)))
  let r ← PMF.uniformOfFintype (ZMod (F.order d))
  let h := (F.dlChameleonHash d).hash pk (ofBits msgPair.msg₀) r
  let r' := (F.dlChameleonHash d).forge sk (ofBits msgPair.msg₀) r (ofBits msgPair.msg₁)
  ProbComp.eval ((adv n).guess st (F.encode d h, r'.val.bits))

/-- Ideal-sampling word-level ideal trapdoor indistinguishability game matching
`dlWordTrapdoorRealGameIdeal` (sampling `(pk, _) ← F.dlValidKeyDist d` and fresh
`r' ← PMF.uniformOfFintype (ZMod (F.order d))`). -/
@[expose] noncomputable def dlWordTrapdoorIdealGameIdeal (setup : ℕ → PMF F.Desc)
    (adv : ℕ → TwoStage (List Bool) (MessagePair (List Bool)) (List Bool × List Bool)
      Bool (List Bool))
    (n : ℕ) : Game := do
  let d ← setup n
  let (pk, _) ← F.dlValidKeyDist d
  let (msgPair, st) ← ProbComp.eval ((adv n).choose (encProd F.encDesc encBits (d, F.encode d pk)))
  let r' ← PMF.uniformOfFintype (ZMod (F.order d))
  let h := (F.dlChameleonHash d).hash pk (ofBits msgPair.msg₁) r'
  ProbComp.eval ((adv n).guess st (F.encode d h, r'.val.bits))

/-- Exact distribution identity between the ideal-sampling setup-parameterized real and ideal
word-level trapdoor games. -/
theorem dlWordTrapdoorRealGame_ideal_eq (setup : ℕ → PMF F.Desc)
    (adv : ℕ → TwoStage (List Bool) (MessagePair (List Bool)) (List Bool × List Bool)
      Bool (List Bool))
    (n : ℕ) :
    F.dlWordTrapdoorRealGameIdeal setup adv n = F.dlWordTrapdoorIdealGameIdeal setup adv n := by
  unfold dlWordTrapdoorRealGameIdeal dlWordTrapdoorIdealGameIdeal
  refine PMF.bind_congr_on_support (setup n) _ _ fun d _ => ?_
  refine PMF.bind_congr_on_support (F.dlValidKeyDist d) _ _ fun ⟨pk, sk⟩ hkey => ?_
  refine PMF.bind_congr_on_support _ _ _ fun ⟨msgPair, st⟩ _ => ?_
  have hv := F.mem_support_dlValidKeyDist_iff.mp hkey
  have hmap := congrArg
    (fun q => q.map (Prod.map (F.encode d) (fun r : ZMod (F.order d) => r.val.bits)))
    ((F.dlChameleonHash d).eval_forge_pair_eq hv (ofBits msgPair.msg₀) (ofBits msgPair.msg₁))
  simpa [pmf_norm, Function.comp_def] using
    congrArg (·.bind fun p => ProbComp.eval ((adv n).guess st p)) hmap

/-- **Concrete zero-error ideal-sampling word-level trapdoor indistinguishability**: across any
group setup `setup` under exact `PMF.uniformOfFintype` / `dlValidKeyDist` sampling,
`dlWordTrapdoorRealGameIdeal` and `dlWordTrapdoorIdealGameIdeal` have distinguishing advantage
`0` for any `Resource` and `Within` (see `ChameleonHash.ProbComp` for the fair-coin counterpart). -/
theorem dlWordTrapdoorIndistinguishableWithin_zero_ideal (setup : ℕ → PMF F.Desc)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → TwoStage (List Bool) (MessagePair (List Bool)) (List Bool × List Bool)
        Bool (List Bool)) → Prop) :
    Game.IndistinguishableWithin (F.dlWordTrapdoorRealGameIdeal setup)
      (F.dlWordTrapdoorIdealGameIdeal setup) Within (fun _ _ => 0) :=
  fun n _ adv _ => by simp [F.dlWordTrapdoorRealGame_ideal_eq setup adv n]

/-! ### Word-level ideal-sampling collision games and DLOG reductions -/

/-- A word-level candidate collision for `dlChameleonHash`, pairing two bit-string message-and-
randomness openings `(msg₀, rand₀)` and `(msg₁, rand₁)`. -/
@[ext]
structure WordDLCollision where
  /-- First message word. -/
  msg₀ : List Bool
  /-- First randomness word. -/
  rand₀ : List Bool
  /-- Second message word. -/
  msg₁ : List Bool
  /-- Second randomness word. -/
  rand₁ : List Bool
deriving DecidableEq

/-- Encoding of `WordDLCollision` as `(msg₀, (rand₀, (msg₁, rand₁)))` via `encProd`: `msg₀`,
`rand₀`, and `msg₁` are each framed in order, followed by unframed `rand₁`. -/
enc_structure encWordDLCollision : WordDLCollision where
  msg₀ : encBits,
  rand₀ : encBits,
  msg₁ : encBits,
  rand₁ : encBits

/-- Computable word-level check that `out : WordDLCollision` is a canonical chameleon-hash
collision under encoded group parameters `d` and encoded key `encPk`. -/
@[expose] def isWordDLChameleonCollision (d : F.Desc) (encPk : List Bool)
    (out : WordDLCollision) : Bool :=
  (decide (out.msg₀ ≠ out.msg₁) || decide (out.rand₀ ≠ out.rand₁)) &&
    F.validPedersenMessageBool d out.msg₀ && F.validPedersenMessageBool d out.rand₀ &&
    F.validPedersenMessageBool d out.msg₁ && F.validPedersenMessageBool d out.rand₁ &&
    decide (F.encodePedersenCommit (d, encPk, ofBits out.msg₀, ofBits out.rand₀) =
      F.encodePedersenCommit (d, encPk, ofBits out.msg₁, ofBits out.rand₁))

/-- `isWordDLChameleonCollision` on computed group parameters, encoded keys, and collision outputs
is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isWordDLChameleonCollision {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {encPk : α → List Bool} {out : α → WordDLCollision}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hpk : ComputableInPolyTime encPk enc encBits)
    (hout : ComputableInPolyTime out enc encWordDLCollision) :
    ComputableInPolyTime (fun a => F.isWordDLChameleonCollision (d a) (encPk a) (out a))
      enc encBool := by
  have horder := F.computableInPolyTime_order
  have hcommit := F.computableInPolyTime_encodePedersenCommit
  have hvalid := F.computableInPolyTime_validPedersenMessageBool
  unfold isWordDLChameleonCollision
  polytime

private theorem word_pair_zmod_ne_of_canonical {q : ℕ} {m₀ r₀ m₁ r₁ : List Bool}
    (hm₀ : ofBits m₀ < q ∧ (ofBits m₀).bits = m₀)
    (hr₀ : ofBits r₀ < q ∧ (ofBits r₀).bits = r₀)
    (hm₁ : ofBits m₁ < q ∧ (ofBits m₁).bits = m₁)
    (hr₁ : ofBits r₁ < q ∧ (ofBits r₁).bits = r₁)
    (hne : m₀ ≠ m₁ ∨ r₀ ≠ r₁) :
    ((ofBits m₀ : ZMod q), (ofBits r₀ : ZMod q)) ≠
      ((ofBits m₁ : ZMod q), (ofBits r₁ : ZMod q)) := by
  intro heq
  have hz₁ : (ofBits m₀ : ZMod q) = (ofBits m₁ : ZMod q) := congrArg Prod.fst heq
  have hz₂ : (ofBits r₀ : ZMod q) = (ofBits r₁ : ZMod q) := congrArg Prod.snd heq
  have hn₁ : ofBits m₀ = ofBits m₁ := by
    have := congrArg ZMod.val hz₁
    simpa [ZMod.val_natCast_of_lt hm₀.1, ZMod.val_natCast_of_lt hm₁.1] using this
  have hn₂ : ofBits r₀ = ofBits r₁ := by
    have := congrArg ZMod.val hz₂
    simpa [ZMod.val_natCast_of_lt hr₀.1, ZMod.val_natCast_of_lt hr₁.1] using this
  rcases hne with hm | hr
  · exact hm (by rw [← hm₀.2, ← hm₁.2, hn₁])
  · exact hr (by rw [← hr₀.2, ← hr₁.2, hn₂])

/-- On an encoded group element `F.encode d pk`, `isWordDLChameleonCollision` holds iff all four
words of `out` are canonical modulo `F.order d`, `(out.msg₀ ≠ out.msg₁ ∨ out.rand₀ ≠ out.rand₁)`,
and their `dlChameleonHash` values coincide. -/
theorem isWordDLChameleonCollision_encode_iff (d : F.Desc) (pk : F.Carrier d)
    (out : WordDLCollision) :
    F.isWordDLChameleonCollision d (F.encode d pk) out = true ↔
      F.ValidPedersenMessage d out.msg₀ ∧ F.ValidPedersenMessage d out.rand₀ ∧
        F.ValidPedersenMessage d out.msg₁ ∧ F.ValidPedersenMessage d out.rand₁ ∧
        (out.msg₀ ≠ out.msg₁ ∨ out.rand₀ ≠ out.rand₁) ∧
        (F.dlChameleonHash d).hash pk (ofBits out.msg₀) (ofBits out.rand₀) =
          (F.dlChameleonHash d).hash pk (ofBits out.msg₁) (ofBits out.rand₁) := by
  simp only [isWordDLChameleonCollision, validPedersenMessageBool_eq_true_iff,
    encodePedersenCommit_encode, (F.encode_injective d).eq_iff, dlChameleonHash,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  tauto

/-- Word-level collision game at fixed group parameters `d` and fixed public key `pk`. -/
@[expose] noncomputable def dlWordKeyCollisionGame (d : F.Desc) (pk : F.Carrier d)
    (adversary : ℕ → List Bool → ProbComp WordDLCollision) (n : ℕ) : Game := do
  let out ← ProbComp.eval (adversary n (encProd F.encDesc encBits (d, F.encode d pk)))
  return F.isWordDLChameleonCollision d (F.encode d pk) out

/-- Ideal-sampling setup-parameterized word-level collision game for `dlChameleonHash` drawing
uniform exponent `α ← PMF.uniformOfFintype (ZMod (F.order d))` (including `α = 0`, where `pk = 0`
fails `ValidKey`; used as the `loss = 1` intermediate game toward
`dlChameleonValidCollisionGameIdeal`). -/
@[expose] noncomputable def dlChameleonCollisionGameIdeal (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → List Bool → ProbComp WordDLCollision) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  F.dlWordKeyCollisionGame d (α • F.generator d) adversary n

/-- Ideal-sampling setup-parameterized word-level collision game for `dlChameleonHash` drawing valid
nonzero trapdoor keys `(pk, _) ← F.dlValidKeyDist d` (matching `dlWordTrapdoorRealGameIdeal`; see
`dlChameleonValidCollisionGameProb` in `ChameleonHash.ProbComp` for fair-coin key generation). -/
@[expose] noncomputable def dlChameleonValidCollisionGameIdeal (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → List Bool → ProbComp WordDLCollision) (n : ℕ) : Game := do
  let d ← setup n
  let (pk, _) ← F.dlValidKeyDist d
  F.dlWordKeyCollisionGame d pk adversary n

/-- Word-level extraction step for `dlChameleonToDLAdversary`: returns the canonical binary
encoding of the recovered secret exponent when `out` is a valid word collision under `(d, encPk)`,
and `[]` otherwise. -/
@[expose] def dlExtractCollisionWord (d : F.Desc) (encPk : List Bool)
    (out : WordDLCollision) : List Bool :=
  if F.isWordDLChameleonCollision d encPk out then
    (extractNat (F.order d) (ofBits out.rand₁) (ofBits out.msg₀) (ofBits out.rand₀)
      (ofBits out.msg₁)).bits
  else []

/-- `dlExtractCollisionWord` on computed group parameters, encoded keys, and collision outputs
is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dlExtractCollisionWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {encPk : α → List Bool} {out : α → WordDLCollision}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hpk : ComputableInPolyTime encPk enc encBits)
    (hout : ComputableInPolyTime out enc encWordDLCollision) :
    ComputableInPolyTime (fun a => F.dlExtractCollisionWord (d a) (encPk a) (out a))
      enc encBits := by
  have horder := F.computableInPolyTime_order
  unfold dlExtractCollisionWord
  realize_ppt

/-- Computable word-level reduction from a `dlChameleonHash` collision finder to a `discreteLogGame`
solver: on valid word collisions, recovers `α` via `extractNat` in canonical binary. -/
@[expose] def dlChameleonToDLAdversary
    (adversary : ℕ → List Bool → ProbComp WordDLCollision)
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let out ← adversary n (encProd F.encDesc encBits input)
  return F.dlExtractCollisionWord input.1 input.2 out

/-- `dlChameleonToDLAdversary` preserves uniform strict PPT. -/
theorem isPPTOn_dlChameleonToDLAdversary
    {adversary : ℕ → List Bool → ProbComp WordDLCollision}
    (hA : IsPPTOn (encProd encUnary encBits) encWordDLCollision
      (fun input => adversary input.1 input.2)) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun input => F.dlChameleonToDLAdversary adversary input.1 input.2) := by
  unfold dlChameleonToDLAdversary
  realize_ppt

/-- **Exact collision-to-DLOG bound (`loss = 1, err = 0`)**: every collision found in
`dlChameleonCollisionGameIdeal` solves `F.discreteLogGame setup (F.dlChameleonToDLAdversary adv)`.
-/
theorem succProbability_dlChameleonCollisionGame_ideal_le_discreteLogGame (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → List Bool → ProbComp WordDLCollision) (n : ℕ) :
    Game.succProbability (F.dlChameleonCollisionGameIdeal setup adversary n) ≤
      Game.succProbability
        (F.discreteLogGame setup (F.dlChameleonToDLAdversary adversary) n) := by
  simp only [Game.succProbability, dlChameleonCollisionGameIdeal, dlWordKeyCollisionGame,
    discreteLogGame, dlChameleonToDLAdversary, dlExtractCollisionWord, pmf_norm]
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  refine PMF.bind_apply_mono_on_support _ true fun d _ => ?_
  refine PMF.bind_apply_mono_on_support _ true fun α _ => ?_
  refine PMF.bind_apply_mono_on_support _ true fun out _ => ?_
  cases hc : F.isWordDLChameleonCollision d (F.encode d (α • F.generator d)) out
  · simp
  · obtain ⟨hm₀, hr₀, hm₁, hr₁, hne, heq⟩ :=
      (F.isWordDLChameleonCollision_encode_iff d _ out).mp hc
    have hzne := word_pair_zmod_ne_of_canonical hm₀ hr₀ hm₁ hr₁ hne
    have hex := F.extractNat_eq_of_pedersenCommit_eq d α hzne heq
    simp [ofBits_bits, hex]

open Probability.ControlTime in
/-- A word-level `dlChameleonHash` collision adversary runs within finite-control profile `B` on
`(encProd encUnary encBits)` (retaining `_F` for dot-notation parity with
`WithinDiscreteLogControl`). -/
abbrev WithinChameleonCollisionControl (_F : PrimeOrderGroupFamily) (n : ℕ) (B : ControlProfile)
    (adversary : ℕ → List Bool → ProbComp WordDLCollision) : Prop :=
  WithinControlProfile (encProd encUnary encBits) encWordDLCollision n B
    fun p => adversary p.1 p.2

-- Checked input-reading non-vacuity witness for `WithinChameleonCollisionControl`: the
-- adversary depends non-trivially on both `k` and its encoded group/key input `encPk`.
open Probability.ControlTime in
private example :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, F.WithinChameleonCollisionControl n B fun k encPk =>
        pure ⟨encPk, [], [true], if k == 0 then [] else encPk⟩ := by
  have hppt : IsPPTOn (encProd encUnary encBits) encWordDLCollision
      (fun p : ℕ × List Bool => pure ⟨p.2, [], [true], if p.1 == 0 then [] else p.2⟩) := by
    realize_ppt
  exact exists_withinControlProfile_of_isPPTOn hppt

open Probability.ControlTime in
/-- Explicit finite-control bound for `F.dlChameleonToDLAdversary`: fixed reduction overheads
`(kGlue, sGlue, c, d)` independent of the adversary and `n` lift any
`WithinChameleonCollisionControl` adversary to `WithinDiscreteLogControl`. -/
theorem exists_withinControlProfile_dlChameleonToDLAdversary :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile)
        (adv : ℕ → List Bool → ProbComp WordDLCollision),
        F.WithinChameleonCollisionControl n B adv →
        F.WithinDiscreteLogControl n (keepPrepPostControlProfile kGlue sGlue c d B)
          (F.dlChameleonToDLAdversary adv) := by
  have hprep : ComputableInPolyTime
      (fun p : ℕ × F.Desc × List Bool => (p.1, encProd F.encDesc encBits p.2))
      F.encDiscreteLogInput (encProd encUnary encBits) := by
    realize_ppt
  have hextract : ComputableInPolyTime
      (fun ((_, d, encPk), out) => F.dlExtractCollisionWord d encPk out)
      (encProd F.encDiscreteLogInput encWordDLCollision) encBits := by
    fun_prop
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hpp⟩ :=
    exists_withinControlProfile_keepPrepPost
      (ComputableInPolyTime.id' (encIn := F.encDiscreteLogInput)) hprep hextract
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adv hA => ?_⟩
  refine (hpp n B (fun p => adv p.1 p.2) hA).congr fun x => ?_
  simp only [dlChameleonToDLAdversary, ProbComp.eval_bind, ProbComp.eval_pure]

open Probability.ControlTime in
/-- **Concrete finite-control `SuccWithin` transfer (`loss = 1`)** for the uniform-exponent
ideal game `dlChameleonCollisionGameIdeal`: discrete-logarithm security under
`WithinDiscreteLogControl` implies collision resistance under `WithinChameleonCollisionControl`.
-/
theorem dlChameleonCollisionGame_ideal_controlWithin {setup : ℕ → PMF F.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.SuccWithin (F.dlChameleonCollisionGameIdeal setup) F.WithinChameleonCollisionControl
        fun n B => ε n (keepPrepPostControlProfile kGlue sGlue c dGlue B) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hmap⟩ :=
    F.exists_withinControlProfile_dlChameleonToDLAdversary
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun n B adv hA => ?_⟩
  exact (F.succProbability_dlChameleonCollisionGame_ideal_le_discreteLogGame setup adv n).trans
    (hdlog n _ (F.dlChameleonToDLAdversary adv) (hmap n B adv hA))

/-- Fixed-group comparison between nonzero `dlValidKeyDist` and uniform `ZMod (F.order d)`: for
every group `d`, conditioning away `sk = 0` incurs at most factor `2` (since `F.order d ≥ 2`). -/
theorem dlValidKeyDist_bind_true_le_two_mul (d : F.Desc)
    (p : F.Carrier d → PMF Bool) :
    ((F.dlValidKeyDist d).bind fun kv => p kv.1) true ≤
      2 * ((PMF.uniformOfFintype (ZMod (F.order d))).bind
        fun α => p (α • F.generator d)) true := by
  have := F.nonempty_nonzero_zmod d
  have hge2 : 2 ≤ F.order d := (F.prime_order d).two_le
  have hmul : (F.order d : ENNReal) ≤ 2 * ((F.order d - 1 : ℕ) : ENNReal) := by
    exact_mod_cast (by omega : F.order d ≤ 2 * (F.order d - 1))
  have hinv : ((Fintype.card {sk : ZMod (F.order d) // sk ≠ 0} : ℕ) : ENNReal)⁻¹ ≤
      2 * ((F.order d : ℕ) : ENNReal)⁻¹ := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card,
      show ((F.order d - 1 : ℕ) : ENNReal)⁻¹ = 2 * (2 * ((F.order d - 1 : ℕ) : ENNReal))⁻¹ by
        rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
          ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]]
    gcongr
  let g : ZMod (F.order d) → ENNReal :=
    fun α => ((F.order d : ℕ) : ENNReal)⁻¹ * p (α • F.generator d) true
  calc ((F.dlValidKeyDist d).bind fun kv => p kv.1) true
      = ∑' sk : {sk : ZMod (F.order d) // sk ≠ 0},
          ((Fintype.card {sk : ZMod (F.order d) // sk ≠ 0} : ℕ) : ENNReal)⁻¹ *
            p (sk.val • F.generator d) true := by
        simp [dlValidKeyDist, pmf_norm, PMF.bind_apply, PMF.uniformOfFintype_apply]
    _ ≤ ∑' sk : {sk : ZMod (F.order d) // sk ≠ 0}, 2 * g sk.val :=
        CompleteLattice.summable.tsum_le_tsum (fun sk => by
          simpa [g, mul_assoc] using mul_le_mul_of_nonneg_right hinv (by simp))
          CompleteLattice.summable
    _ = 2 * ∑' sk : {sk : ZMod (F.order d) // sk ≠ 0}, g sk.val := ENNReal.tsum_mul_left
    _ ≤ 2 * ∑' α : ZMod (F.order d), g α :=
        mul_le_mul_of_nonneg_left
          (tsum_comp_le_tsum_of_injective Subtype.val_injective g) (by simp)
    _ = 2 * ((PMF.uniformOfFintype (ZMod (F.order d))).bind
          fun α => p (α • F.generator d)) true := by
        simp [g, PMF.bind_apply, PMF.uniformOfFintype_apply, ZMod.card]

/-- **Valid-key collision-to-DLOG bound (`loss = 2, err = 0`)**: even when the key exponent `sk` is
sampled strictly nonzero (`dlValidKeyDist`), collision success is at most twice the `DiscreteLog`
success of `dlChameleonToDLAdversary`. -/
theorem succProbability_dlChameleonValidCollisionGame_ideal_le_two_mul_discreteLogGame
    (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → List Bool → ProbComp WordDLCollision)
    (n : ℕ) :
    Game.succProbability (F.dlChameleonValidCollisionGameIdeal setup adversary n) ≤
      2 * Game.succProbability
        (F.discreteLogGame setup (F.dlChameleonToDLAdversary adversary) n) := by
  have hvalid :
      (F.dlChameleonValidCollisionGameIdeal setup adversary n) true ≤
        2 * (F.dlChameleonCollisionGameIdeal setup adversary n) true := by
    calc (F.dlChameleonValidCollisionGameIdeal setup adversary n) true
        = ∑' d : F.Desc, (setup n) d *
            ((F.dlValidKeyDist d).bind fun kv =>
              F.dlWordKeyCollisionGame d kv.1 adversary n) true := by
          simp [dlChameleonValidCollisionGameIdeal, PMF.bind_apply]
      _ ≤ ∑' d : F.Desc, 2 * ((setup n) d *
            ((PMF.uniformOfFintype (ZMod (F.order d))).bind
              fun α => F.dlWordKeyCollisionGame d (α • F.generator d) adversary n) true) :=
          CompleteLattice.summable.tsum_le_tsum (fun d => by
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left
              (F.dlValidKeyDist_bind_true_le_two_mul d fun pk =>
                F.dlWordKeyCollisionGame d pk adversary n)
              (by simp))
            CompleteLattice.summable
      _ = 2 * (F.dlChameleonCollisionGameIdeal setup adversary n) true := by
          rw [ENNReal.tsum_mul_left]
          simp [dlChameleonCollisionGameIdeal, PMF.bind_apply]
  have hvalidNN :
      Game.succProbability (F.dlChameleonValidCollisionGameIdeal setup adversary n) ≤
        2 * Game.succProbability (F.dlChameleonCollisionGameIdeal setup adversary n) := by
    ennreal_to_nnreal [Game.succProbability] using hvalid
  exact hvalidNN.trans <| mul_le_mul_of_nonneg_left
    (F.succProbability_dlChameleonCollisionGame_ideal_le_discreteLogGame setup adversary n)
    (by simp)

open Probability.ControlTime in
/-- **Concrete finite-control `SuccWithin` transfer (`loss = 2`)** for nonzero-trapdoor keys
(`dlChameleonValidCollisionGameIdeal`, ideal `dlValidKeyDist` sampling). -/
theorem dlChameleonValidCollisionGame_ideal_controlWithin {setup : ℕ → PMF F.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.SuccWithin (F.dlChameleonValidCollisionGameIdeal setup)
        F.WithinChameleonCollisionControl
        fun n B => 2 * ε n (keepPrepPostControlProfile kGlue sGlue c dGlue B) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hmap⟩ :=
    F.exists_withinControlProfile_dlChameleonToDLAdversary
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun n B adv hA => ?_⟩
  refine le_trans
    (F.succProbability_dlChameleonValidCollisionGame_ideal_le_two_mul_discreteLogGame
      setup adv n) ?_
  exact mul_le_mul_of_nonneg_left (hdlog n _ (F.dlChameleonToDLAdversary adv) (hmap n B adv hA))
    (by simp)

/-! ### Trapdoor collision break and `ValidKey` boundary separations -/

/-- Computable word-level trapdoor collision finder for `dlChameleonHash` at group `d` with known
trapdoor `sk`, outputting canonical binary encodings of `((0, 0), (1, forge sk 0 0 1))`. -/
def dlWordTrapdoorCollider (d : F.Desc) (sk : ZMod (F.order d)) :
    ℕ → List Bool → ProbComp WordDLCollision :=
  fun _ _ =>
    let r' := (F.dlChameleonHash d).forge sk 0 0 1
    pure ⟨(0 : ℕ).bits, (0 : ℕ).bits, (1 : ℕ).bits, r'.val.bits⟩

/-- `dlWordTrapdoorCollider d sk` is uniform strict PPT. -/
theorem isPPTOn_dlWordTrapdoorCollider (d : F.Desc) (sk : ZMod (F.order d)) :
    IsPPTOn (encProd encUnary encBits) encWordDLCollision
      (fun input => F.dlWordTrapdoorCollider d sk input.1 input.2) := by
  unfold dlWordTrapdoorCollider
  realize_ppt

/-- Knowing a valid trapdoor `sk` for `pk` (`ValidKey pk sk`) makes `dlWordTrapdoorCollider d sk`
succeed with probability `1` in `dlWordKeyCollisionGame d pk`. -/
theorem succProbability_dlWordKeyCollisionGame_trapdoorCollider_eq_one (d : F.Desc)
    {pk : F.Carrier d} {sk : ZMod (F.order d)}
    (hvalid : (F.dlChameleonHash d).ValidKey pk sk) (n : ℕ) :
    Game.succProbability (F.dlWordKeyCollisionGame d pk (F.dlWordTrapdoorCollider d sk) n) = 1 := by
  have hlt1 : 1 < F.order d := (F.prime_order d).one_lt
  have hltr : ((F.dlChameleonHash d).forge sk 0 0 1).val < F.order d := ZMod.val_lt _
  have hhash := ((F.dlChameleonHash d).hash_forge hvalid 0 0 1).symm
  have h0 : ofBits [] = 0 := rfl
  have h1 : ofBits [true] = 1 := by decide
  have hr : ofBits (((F.dlChameleonHash d).forge sk 0 0 1).val.bits) =
      ((F.dlChameleonHash d).forge sk 0 0 1).val := ofBits_bits _
  have hcoll :
      F.isWordDLChameleonCollision d (F.encode d pk)
        ⟨[], [], [true], ((F.dlChameleonHash d).forge sk 0 0 1).val.bits⟩ = true := by
    rw [F.isWordDLChameleonCollision_encode_iff]
    dsimp only
    refine ⟨⟨by omega, by rfl⟩, ⟨by omega, by rfl⟩,
      ⟨by omega, by decide⟩, ⟨by omega, by rw [hr]⟩, Or.inl (by decide), ?_⟩
    simpa [h0, h1, hr] using hhash
  have hgame :
      F.dlWordKeyCollisionGame d pk (F.dlWordTrapdoorCollider d sk) n = PMF.pure true := by
    simp only [dlWordKeyCollisionGame, dlWordTrapdoorCollider, pmf_norm]
    exact congrArg PMF.pure hcoll
  simp [hgame, Game.succProbability]

/-- Computable distinguisher probing `ValidKey` on `dlChameleonHash`: requests messages `⟨0, 1⟩`
and tests whether the returned hash equals `(F.dlChameleonHash d).hash pk 1 r'`. -/
def dlInvalidKeyDistinguisher (d : F.Desc) :
    ℕ → TwoStage (F.Carrier d) (MessagePair (ZMod (F.order d)))
      (F.Carrier d × ZMod (F.order d)) Bool (F.Carrier d) :=
  fun _ =>
    { choose := fun pk => pure (⟨0, 1⟩, pk)
      guess := fun pk p => pure (decide (p.1 = (F.dlChameleonHash d).hash pk 1 p.2)) }

private theorem dl_hash_zero_ne_forge_one (d : F.Desc) {pk : F.Carrier d}
    {sk : ZMod (F.order d)} (hbad : ¬ (F.dlChameleonHash d).ValidKey pk sk)
    (r : ZMod (F.order d)) :
    (F.dlChameleonHash d).hash pk 0 r ≠
      (F.dlChameleonHash d).hash pk 1 ((F.dlChameleonHash d).forge sk 0 r 1) := by
  intro heq
  apply hbad
  by_cases hsk : sk = 0
  · subst hsk
    have h0 : F.generator d + r • pk = 0 + r • pk := by
      simpa [dlChameleonHash, dlChameleonForge, pedersenCommit] using heq.symm
    exact False.elim (F.generator_ne_zero d (add_right_cancel h0))
  · refine ⟨hsk, ?_⟩
    have hmul : F.generator d + (r + -sk⁻¹) • pk = r • pk := by
      simpa [dlChameleonHash, dlChameleonForge, pedersenCommit, sub_eq_add_neg] using heq.symm
    have hdiff : (F.generator d - sk⁻¹ • pk) + r • pk = 0 + r • pk := by
      calc (F.generator d - sk⁻¹ • pk) + r • pk
          = F.generator d + (r + -sk⁻¹) • pk := by
              rw [add_smul, neg_smul]
              abel
        _ = r • pk := hmul
        _ = 0 + r • pk := (zero_add _).symm
    have hinv : sk⁻¹ • pk = F.generator d := (sub_eq_zero.mp (add_right_cancel hdiff)).symm
    calc sk • F.generator d
        = sk • (sk⁻¹ • pk) := by rw [hinv]
      _ = (sk * sk⁻¹) • pk := smul_smul sk sk⁻¹ pk
      _ = pk := by rw [mul_inv_cancel₀ hsk, one_smul]

/-- **Boundary separation on `ValidKey`**: whenever `¬ (F.dlChameleonHash d).ValidKey pk sk`
(whether `sk = 0` or `sk • g ≠ pk`), `dlInvalidKeyDistinguisher d` achieves exact distinguishing
advantage `1` between `trapdoorRealGame` and `trapdoorIdealGame` at `(pk, sk)`. -/
theorem advantage_trapdoor_dlInvalidKeyDistinguisher_eq_one (d : F.Desc)
    {pk : F.Carrier d} {sk : ZMod (F.order d)}
    (hbad : ¬ (F.dlChameleonHash d).ValidKey pk sk) (n : ℕ) :
    Game.advantage
      ((F.dlChameleonHash d).trapdoorRealGame (fun _ => PMF.pure (pk, sk))
        (F.dlInvalidKeyDistinguisher d) n)
      ((F.dlChameleonHash d).trapdoorIdealGame (fun _ => PMF.pure (pk, sk))
        (F.dlInvalidKeyDistinguisher d) n) = 1 := by
  have hreal :
      (F.dlChameleonHash d).trapdoorRealGame (fun _ => PMF.pure (pk, sk))
        (F.dlInvalidKeyDistinguisher d) n = PMF.pure false := by
    simp [ChameleonHash.trapdoorRealGame, dlInvalidKeyDistinguisher,
      F.dl_hash_zero_ne_forge_one d hbad, pmf_norm]
  have hideal :
      (F.dlChameleonHash d).trapdoorIdealGame (fun _ => PMF.pure (pk, sk))
        (F.dlInvalidKeyDistinguisher d) n = PMF.pure true := by
    simp [ChameleonHash.trapdoorIdealGame, dlInvalidKeyDistinguisher, pmf_norm]
  simp [hreal, hideal, Game.advantage, Game.succProbability]

end PrimeOrderGroupFamily

end Cslib.Crypto
