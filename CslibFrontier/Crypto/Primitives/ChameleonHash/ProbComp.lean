/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Primitives.ChameleonHashConcrete
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Fair-Coin Key Generation and Computational Collision Resistance for Chameleon Hashes

Bridges the ideal-sampling discrete-log chameleon hash security results in
`CslibFrontier.Crypto.Primitives.ChameleonHashConcrete` to bounded fair-coin `ProbComp` key and
randomness sampling (`PrimeOrderGroupFamily.sampleNonzeroExp` and `PrimeOrderGroupFamily.sampleExp`)
and packages word-level collision resistance directly as `CollisionResistantForOn` (following
Krawczyk and Rabin, NDSS 2000; plain-prose reference, no section or theorem locators claimed).

1. **Computable polynomial-time forging (`dlChameleonForgeNat`):** computes the canonical
   representative `(dlChameleonForge q sk m r m').val` in deterministic polynomial time by reusing
   `extractNatOrZero` from `CslibFrontier.Crypto.Computational.DiscreteLog.Extract`.
2. **Fair-coin valid key generation (`dlChameleonKeyGenProb`, `dlChameleonWordKeyGenProb`,
   `dlChameleonPublicKeyDistProb`):** draws a strictly nonzero trapdoor exponent via
   `F.sampleNonzeroExp n d`, guaranteeing `(F.dlChameleonHash d).ValidKey pk sk` on `100%` of its
   support, uniform strict-PPT word generation (`isPPTOn_dlChameleonWordKeyGenProb`), and
   statistical distance at most `1 / 2 ^ n` from `F.dlValidKeyDist d`
   (`closeTo_dlChameleonKeyGenProb_dlValidKeyDist`).
3. **Fair-coin word-level trapdoor indistinguishability (`dlWordTrapdoorRealGameProb`,
   `dlWordTrapdoorIdealGameProb`):** replaces both ideal key and randomness draws with fair-coin
   samplers, establishing unconditional concrete distinguishing advantage at most `2 / 2 ^ n`
   (`advantage_dlWordTrapdoorGameProb_le`, `dlWordTrapdoorIndistinguishableWithin_prob`,
   `dlWordTrapdoorIndistinguishable_prob`).
4. **Fair-coin collision resistance (`dlChameleonValidCollisionGameProb`, `dlChameleonWordHash`,
   `validDLChameleonInput`):** transfers both the finite-control `ControlProfile` reduction
   (`dlChameleonValidCollisionGame_prob_controlWithin`, bound `2 * ε + 1 / 2 ^ n`) and asymptotic
   computational collision resistance (`dlChameleonValidCollisionResistant_prob_of_discreteLog`,
   `DiscreteLog.collisionResistantForOn_dlChameleonWordHash`) from `F.DiscreteLog setup` with
   certified PPT reduction witnesses (`isPPTOn_dlChameleonWordHashToDLAdversary`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonForgeNat`: polynomial-time natural-number
  implementation of `dlChameleonForge` via `extractNatOrZero`.
* `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonKeyGenProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonWordKeyGenProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonPublicKeyDistProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonPublicKeyGenProb`: bounded fair-coin valid key
  generation (typed, word-encoded, and setup-averaged public-key distributions).
* `Cslib.Crypto.PrimeOrderGroupFamily.dlWordTrapdoorRealGameProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlWordTrapdoorIdealGameProb`: fair-coin word-level trapdoor
  indistinguishability games.
* `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonValidCollisionGameProb`: fair-coin word-level
  valid-key collision game.
* `Cslib.Crypto.PrimeOrderGroupFamily.validDLChameleonInput`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonWordHash`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonWordHashToDLAdversary`: word-encoded chameleon
  hash interface for `CollisionResistantForOn` and its discrete-log reduction.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonForgeNat_cast`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonForgeNat_eq_val`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_dlChameleonForgeNat`: algebraic
  correctness and polynomial-time certificate for `dlChameleonForgeNat`.
* `Cslib.Crypto.PrimeOrderGroupFamily.validKey_of_mem_support_dlChameleonKeyGenProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.eval_dlChameleonWordKeyGenProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_dlChameleonWordKeyGenProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_dlChameleonKeyGenProb_dlValidKeyDist`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_dlChameleonKeyGenProb_le`: support validity,
  PPT word keygen, and `1 / 2 ^ n` statistical closeness to `dlValidKeyDist`.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_dlChameleon_sampleExp_forge_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_dlWordTrapdoorGameProb_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlWordTrapdoorIndistinguishableWithin_prob`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlWordTrapdoorIndistinguishable_prob`: unconditional
  `2 / 2 ^ n` fair-coin trapdoor indistinguishability.
* `PrimeOrderGroupFamily.succProbability_dlChameleonValidCollisionGameProb_le_discreteLogGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonValidCollisionGame_prob_controlWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonValidCollisionResistant_prob_of_discreteLog`:
  concrete finite-control (`2 * ε + 1 / 2 ^ n`) and asymptotic fair-coin valid-key collision
  resistance under `DiscreteLog`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_dlChameleonWordHashToDLAdversary`,
  `PrimeOrderGroupFamily.succProbability_collisionGameFor_dlChameleonWordHash_le_discreteLogGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.collisionResistantForOn_dlChameleonWordHash`:
  certified PPT reduction and `CollisionResistantForOn` for `dlChameleonWordHash` under fair-coin
  valid key generation.

## References

* H. Krawczyk, T. Rabin, *Chameleon Hashing and Signatures*, NDSS 2000.
* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991], Section 3, Theorem 3.1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 8.1.1 and Section 10.6.1.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### 1. Polynomial-time natural-number chameleon forging -/

/-- Natural-number computation of `dlChameleonForge q sk m r m'` modulo `q`, reusing
`extractNatOrZero` to compute `sk⁻¹ * (m - m')` via Fermat's little theorem in polynomial time. -/
@[expose] def dlChameleonForgeNat (q sk m r m' : ℕ) : ℕ :=
  (r % q + extractNatOrZero q sk m 0 m') % q

/-- Modulo any prime `q`, `dlChameleonForgeNat q sk m r m'` casts to
`dlChameleonForge q sk m r m'`. -/
theorem dlChameleonForgeNat_cast {q : ℕ} [Fact q.Prime] (sk m r m' : ℕ) :
    (dlChameleonForgeNat q sk m r m' : ZMod q) =
      dlChameleonForge q (sk : ZMod q) (m : ZMod q) (r : ZMod q) (m' : ZMod q) := by
  simp only [dlChameleonForgeNat, dlChameleonForge, ZMod.natCast_mod, Nat.cast_add,
    extractNatOrZero_cast, Nat.cast_zero, sub_zero, mul_comm]

/-- Modulo any prime `q`, `dlChameleonForgeNat q sk m r m'` returns the canonical representative
`(dlChameleonForge q sk m r m').val`. -/
theorem dlChameleonForgeNat_eq_val {q : ℕ} [Fact q.Prime] (sk m r m' : ℕ) :
    dlChameleonForgeNat q sk m r m' =
      (dlChameleonForge q (sk : ZMod q) (m : ZMod q) (r : ZMod q) (m' : ZMod q)).val := by
  have hlt : dlChameleonForgeNat q sk m r m' < q := Nat.mod_lt _ (Fact.out : q.Prime).pos
  rw [← dlChameleonForgeNat_cast, ZMod.val_cast_of_lt hlt]

variable {F} in
/-- `dlChameleonForgeNat` on computed group parameters and natural-number arguments is computable
in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dlChameleonForgeNat {α : Type} {input : α ↪ List Bool}
    {d : α → F.Desc} {sk m r m' : α → ℕ}
    (hd : ComputableInPolyTime d input F.encDesc)
    (hsk : ComputableInPolyTime sk input encNat)
    (hm : ComputableInPolyTime m input encNat)
    (hr : ComputableInPolyTime r input encNat)
    (hm' : ComputableInPolyTime m' input encNat) :
    ComputableInPolyTime
      (fun a => dlChameleonForgeNat (F.order (d a)) (sk a) (m a) (r a) (m' a)) input encNat := by
  unfold dlChameleonForgeNat
  realize_ppt

/-! ### 2. Bounded fair-coin valid key generation -/

/-- Bounded fair-coin valid key generator for `dlChameleonHash`: samples a strictly nonzero
exponent `sk ← F.sampleNonzeroExp n d` and returns `((sk : ZMod (F.order d)) • g, sk)`. -/
@[expose] noncomputable def dlChameleonKeyGenProb (n : ℕ) (d : F.Desc) :
    ProbComp (F.Carrier d × ZMod (F.order d)) := do
  let sk ← F.sampleNonzeroExp n d
  let skZ : ZMod (F.order d) := sk
  return (skZ • F.generator d, skZ)

/-- Word-encoded bounded fair-coin valid key generator for `dlChameleonHash`: samples a strictly
nonzero exponent `sk ← F.sampleNonzeroExp n d` and outputs the encoded public key
`encProd F.encDesc encBits (d, F.smul (d, sk, F.encode d (F.generator d)))` paired with the
canonical binary trapdoor word `sk.bits`. -/
@[expose] noncomputable def dlChameleonWordKeyGenProb (n : ℕ) (d : F.Desc) :
    ProbComp (List Bool × List Bool) := do
  let sk ← F.sampleNonzeroExp n d
  let pkWord := F.smul (d, sk, F.encode d (F.generator d))
  return (encProd F.encDesc encBits (d, pkWord), sk.bits)

/-- Setup-parameterized public-key distribution `(d, F.encode d pk)` induced by fair-coin valid key
generation `F.dlChameleonKeyGenProb`. -/
@[expose] noncomputable def dlChameleonPublicKeyDistProb (setup : ℕ → PMF F.Desc) (n : ℕ) :
    PMF (F.Desc × List Bool) := do
  let d ← setup n
  let kv ← ProbComp.eval (F.dlChameleonKeyGenProb n d)
  return (d, F.encode d kv.1)

/-- Fair-coin `ProbComp` public-key generator for `dlChameleonWordHash`: runs `d ← gen n`,
samples a strictly nonzero exponent `sk ← F.sampleNonzeroExp n d`, and returns `(d, pkWord)`. -/
@[expose] noncomputable def dlChameleonPublicKeyGenProb (gen : ℕ → ProbComp F.Desc) (n : ℕ) :
    ProbComp (F.Desc × List Bool) := do
  let d ← gen n
  let sk ← F.sampleNonzeroExp n d
  return (d, F.smul (d, sk, F.encode d (F.generator d)))

/-- `dlChameleonPublicKeyGenProb` evaluates to `dlChameleonPublicKeyDistProb` on `gen`. -/
theorem eval_dlChameleonPublicKeyGenProb (gen : ℕ → ProbComp F.Desc) (n : ℕ) :
    ProbComp.eval (F.dlChameleonPublicKeyGenProb gen n) =
      F.dlChameleonPublicKeyDistProb (fun m => ProbComp.eval (gen m)) n := by
  simp only [dlChameleonPublicKeyGenProb, dlChameleonPublicKeyDistProb, dlChameleonKeyGenProb,
    pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun d _ =>
    PMF.bind_congr_on_support _ _ _ fun sk _ => ?_
  simp [F.smul_encode]

/-- `dlChameleonPublicKeyGenProb` is uniformly strict PPT whenever `gen` is. -/
@[program_certificate]
theorem isPPTOn_dlChameleonPublicKeyGenProb {gen : ℕ → ProbComp F.Desc}
    (hgen : IsPPTOn encUnary F.encDesc gen) :
    IsPPTOn encUnary (encProd F.encDesc encBits) (F.dlChameleonPublicKeyGenProb gen) := by
  realize_ppt [dlChameleonPublicKeyGenProb]

/-- Every key-trapdoor pair in `(ProbComp.eval (F.dlChameleonKeyGenProb n d)).support` satisfies
`(F.dlChameleonHash d).ValidKey pk sk`. -/
theorem validKey_of_mem_support_dlChameleonKeyGenProb (n : ℕ) (d : F.Desc)
    {pk : F.Carrier d} {sk : ZMod (F.order d)}
    (hmem : (pk, sk) ∈ (ProbComp.eval (F.dlChameleonKeyGenProb n d)).support) :
    (F.dlChameleonHash d).ValidKey pk sk := by
  supp_cases hmem [dlChameleonKeyGenProb] with ⟨skNat, hskNat, hpair⟩
  obtain ⟨rfl, rfl⟩ := hpair
  exact ⟨F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hskNat, rfl⟩

/-- `dlChameleonWordKeyGenProb` is the encoded pushforward of `dlChameleonKeyGenProb`. -/
theorem eval_dlChameleonWordKeyGenProb (n : ℕ) (d : F.Desc) :
    ProbComp.eval (F.dlChameleonWordKeyGenProb n d) =
      (ProbComp.eval (F.dlChameleonKeyGenProb n d)).map fun kv =>
        (encProd F.encDesc encBits (d, F.encode d kv.1), kv.2.val.bits) := by
  simp only [dlChameleonWordKeyGenProb, dlChameleonKeyGenProb, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun sk hsk => ?_
  have hlt := (F.mem_support_sampleNonzeroExp n d hsk).2
  simp [F.smul_encode, ZMod.val_natCast_of_lt hlt]

/-- `dlChameleonWordKeyGenProb` is uniformly strict PPT in `(n, d)`. -/
@[program_certificate]
theorem isPPTOn_dlChameleonWordKeyGenProb :
    IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits)
      (fun p : ℕ × F.Desc => F.dlChameleonWordKeyGenProb p.1 p.2) := by
  realize_ppt [dlChameleonWordKeyGenProb]

private theorem dlValidKeyDist_eq_map_units (d : F.Desc) :
    F.dlValidKeyDist d =
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map Units.val).map
        fun sk => (sk • F.generator d, sk) := by
  have : Nontrivial (ZMod (F.order d)) := ZMod.nontrivial_iff.mpr (F.prime_order d).ne_one
  have : Nonempty {sk : ZMod (F.order d) // sk ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  simp only [dlValidKeyDist, PMF.map_comp]
  relabel_uniform unitsEquivNeZero.symm

/-- Fair-coin valid key generation `dlChameleonKeyGenProb n d` lies within statistical distance
`1 / 2 ^ n` of the ideal nonzero key law `dlValidKeyDist d`. -/
theorem closeTo_dlChameleonKeyGenProb_dlValidKeyDist (n : ℕ) (d : F.Desc) :
    CloseTo (ProbComp.eval (F.dlChameleonKeyGenProb n d)) (F.dlValidKeyDist d)
      (1 / 2 ^ n : ℝ≥0) := by
  rw [F.dlValidKeyDist_eq_map_units d]
  have hlaw : ProbComp.eval (F.dlChameleonKeyGenProb n d) =
      ((ProbComp.eval (F.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map
        fun sk => (sk • F.generator d, sk) := by
    simp only [dlChameleonKeyGenProb, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_comp]
    rfl
  rw [hlaw]
  exact (F.closeTo_sampleNonzeroExp_units n d).map _

/-- Replacing `dlChameleonKeyGenProb n d` by `dlValidKeyDist d` changes any Boolean game
continuation by at most `1 / 2 ^ n`. -/
theorem advantage_bind_dlChameleonKeyGenProb_le (n : ℕ) (d : F.Desc)
    (k : F.Carrier d × ZMod (F.order d) → Game) :
    Game.advantage ((ProbComp.eval (F.dlChameleonKeyGenProb n d)).bind k)
      ((F.dlValidKeyDist d).bind k) ≤ 1 / 2 ^ n :=
  Game.advantage_bind_le_of_closeTo (F.closeTo_dlChameleonKeyGenProb_dlValidKeyDist n d) k

/-! ### 3. Fair-coin word-level trapdoor indistinguishability -/

/-- Fair-coin word-level real trapdoor indistinguishability game for `dlChameleonHash`: samples
valid keys via `dlChameleonKeyGenProb n d` and randomness via `sampleExp n d`. -/
@[expose] noncomputable def dlWordTrapdoorRealGameProb (setup : ℕ → PMF F.Desc)
    (adv : ℕ → TwoStage (List Bool) (MessagePair (List Bool)) (List Bool × List Bool)
      Bool (List Bool))
    (n : ℕ) : Game := do
  let d ← setup n
  let (pk, sk) ← ProbComp.eval (F.dlChameleonKeyGenProb n d)
  let (msgPair, st) ← ProbComp.eval ((adv n).choose (encProd F.encDesc encBits (d, F.encode d pk)))
  let r ← ProbComp.eval (F.sampleExp n d)
  let h := (F.dlChameleonHash d).hash pk (ofBits msgPair.msg₀) r
  let r' := (F.dlChameleonHash d).forge sk (ofBits msgPair.msg₀) r (ofBits msgPair.msg₁)
  ProbComp.eval ((adv n).guess st (F.encode d h, r'.val.bits))

/-- Fair-coin word-level ideal trapdoor indistinguishability game matching
`dlWordTrapdoorRealGameProb`: samples valid keys via `dlChameleonKeyGenProb n d` and fresh
randomness via `sampleExp n d`. -/
@[expose] noncomputable def dlWordTrapdoorIdealGameProb (setup : ℕ → PMF F.Desc)
    (adv : ℕ → TwoStage (List Bool) (MessagePair (List Bool)) (List Bool × List Bool)
      Bool (List Bool))
    (n : ℕ) : Game := do
  let d ← setup n
  let (pk, _) ← ProbComp.eval (F.dlChameleonKeyGenProb n d)
  let (msgPair, st) ← ProbComp.eval ((adv n).choose (encProd F.encDesc encBits (d, F.encode d pk)))
  let r' ← ProbComp.eval (F.sampleExp n d)
  let h := (F.dlChameleonHash d).hash pk (ofBits msgPair.msg₁) r'
  ProbComp.eval ((adv n).guess st (F.encode d h, r'.bits))

/-- **Fair-coin `(hash, forge)` indistinguishability (`≤ 2 / 2 ^ n`)**: for any valid key-trapdoor
pair `(pk, sk)`, messages `m₀, m₁`, and continuation `D`, sampling `r ← F.sampleExp n d` and
passing `(hash pk m₀ r, forge sk m₀ r m₁)` is within `2 / 2 ^ n` advantage of sampling
`r' ← F.sampleExp n d` and passing `(hash pk m₁ r', r')`. -/
theorem advantage_dlChameleon_sampleExp_forge_le (n : ℕ) (d : F.Desc)
    {pk : F.Carrier d} {sk : ZMod (F.order d)}
    (hvalid : (F.dlChameleonHash d).ValidKey pk sk)
    (m₀ m₁ : ZMod (F.order d)) (D : F.Carrier d × ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleExp n d)).bind fun r =>
        D ((F.dlChameleonHash d).hash pk m₀ r, (F.dlChameleonHash d).forge sk m₀ r m₁))
      ((ProbComp.eval (F.sampleExp n d)).bind fun r' =>
        D ((F.dlChameleonHash d).hash pk m₁ r', r')) ≤ 2 / 2 ^ n := by
  let fReal : ZMod (F.order d) → Game := fun r =>
    D ((F.dlChameleonHash d).hash pk m₀ r, (F.dlChameleonHash d).forge sk m₀ r m₁)
  let fIdeal : ZMod (F.order d) → Game := fun r' =>
    D ((F.dlChameleonHash d).hash pk m₁ r', r')
  have hreal : Game.advantage ((ProbComp.eval (F.sampleExp n d)).bind fun r => fReal r)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fReal) ≤ 1 / 2 ^ n :=
    F.advantage_bind_sampleExp_le n d fReal
  have hmid :
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fReal =
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fIdeal := by
    simpa [fReal, fIdeal, pmf_norm] using
      congrArg (·.bind D) ((F.dlChameleonHash d).eval_forge_pair_eq hvalid m₀ m₁)
  have hideal : Game.advantage ((PMF.uniformOfFintype (ZMod (F.order d))).bind fIdeal)
      ((ProbComp.eval (F.sampleExp n d)).bind fun r' => fIdeal r') ≤ 1 / 2 ^ n := by
    rw [Game.advantage_comm]
    exact F.advantage_bind_sampleExp_le n d fIdeal
  calc Game.advantage ((ProbComp.eval (F.sampleExp n d)).bind fun r => fReal r)
        ((ProbComp.eval (F.sampleExp n d)).bind fun r' => fIdeal r')
      ≤ Game.advantage ((ProbComp.eval (F.sampleExp n d)).bind fun r => fReal r)
          ((PMF.uniformOfFintype (ZMod (F.order d))).bind fReal) +
        Game.advantage ((PMF.uniformOfFintype (ZMod (F.order d))).bind fReal)
          ((ProbComp.eval (F.sampleExp n d)).bind fun r' => fIdeal r') :=
        Game.advantage_triangle _ _ _
    _ ≤ 1 / 2 ^ n + 1 / 2 ^ n := add_le_add hreal (hmid ▸ hideal)
    _ = 2 / 2 ^ n := by ring

/-- **Unconditional `2 / 2 ^ n` fair-coin trapdoor indistinguishability bound**: for every setup
and every (even computationally unbounded) two-stage distinguisher, fair-coin key and randomness
sampling achieves advantage at most `2 / 2 ^ n`. -/
theorem advantage_dlWordTrapdoorGameProb_le (setup : ℕ → PMF F.Desc)
    (adv : ℕ → TwoStage (List Bool) (MessagePair (List Bool)) (List Bool × List Bool)
      Bool (List Bool))
    (n : ℕ) :
    Game.advantage (F.dlWordTrapdoorRealGameProb setup adv n)
      (F.dlWordTrapdoorIdealGameProb setup adv n) ≤ 2 / 2 ^ n := by
  unfold dlWordTrapdoorRealGameProb dlWordTrapdoorIdealGameProb
  peel_binds d
  peel_binds kv
  peel_binds choice
  rcases kv with ⟨pk, sk⟩
  rcases choice with ⟨msgPair, st⟩
  dsimp only
  have hv := F.validKey_of_mem_support_dlChameleonKeyGenProb n d kv_mem
  have heq :
      (do
        let r' ← ProbComp.eval (F.sampleExp n d)
        ProbComp.eval ((adv n).guess st
          (F.encode d ((F.dlChameleonHash d).hash pk (ofBits msgPair.msg₁) r'), r'.bits))) =
      ((ProbComp.eval (F.sampleExp n d)).bind fun r' =>
        ProbComp.eval ((adv n).guess st
          (F.encode d ((F.dlChameleonHash d).hash pk (ofBits msgPair.msg₁) r'),
            (r' : ZMod (F.order d)).val.bits))) := by
    refine PMF.bind_congr_on_support _ _ _ fun r' hr' => ?_
    rw [ZMod.val_natCast_of_lt (ProbComp.lt_of_mem_support_sampleModNat (F.prime_order d).pos hr')]
  rw [heq]
  exact F.advantage_dlChameleon_sampleExp_forge_le n d hv (ofBits msgPair.msg₀)
    (ofBits msgPair.msg₁) fun p => ProbComp.eval ((adv n).guess st (F.encode d p.1, p.2.val.bits))

/-- **Concrete `2 / 2 ^ n` fair-coin word-level trapdoor indistinguishability** across any
resource predicate `Within`. -/
theorem dlWordTrapdoorIndistinguishableWithin_prob (setup : ℕ → PMF F.Desc)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → TwoStage (List Bool) (MessagePair (List Bool)) (List Bool × List Bool)
        Bool (List Bool)) → Prop) :
    Game.IndistinguishableWithin (F.dlWordTrapdoorRealGameProb setup)
      (F.dlWordTrapdoorIdealGameProb setup) Within (fun n _ => 2 / 2 ^ n) :=
  fun n _ adv _ => F.advantage_dlWordTrapdoorGameProb_le setup adv n

/-- **Asymptotic unconditional fair-coin word-level trapdoor indistinguishability** against any
adversary class `Admissible`. -/
theorem dlWordTrapdoorIndistinguishable_prob (setup : ℕ → PMF F.Desc)
    (Admissible :
      (ℕ → TwoStage (List Bool) (MessagePair (List Bool)) (List Bool × List Bool)
        Bool (List Bool)) → Prop) :
    Game.Indistinguishable (F.dlWordTrapdoorRealGameProb setup)
      (F.dlWordTrapdoorIdealGameProb setup) Admissible :=
  fun adv _ => by
    negligible using F.advantage_dlWordTrapdoorGameProb_le setup adv

/-! ### 4. Fair-coin valid-key collision resistance (`WordDLCollision`) -/

/-- Fair-coin setup-parameterized word-level collision game for `dlChameleonHash`: samples valid
nonzero trapdoor keys via `F.dlChameleonKeyGenProb n d` and runs `F.dlWordKeyCollisionGame`. -/
@[expose] noncomputable def dlChameleonValidCollisionGameProb (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → List Bool → ProbComp WordDLCollision) (n : ℕ) : Game := do
  let d ← setup n
  let (pk, _) ← ProbComp.eval (F.dlChameleonKeyGenProb n d)
  F.dlWordKeyCollisionGame d pk adversary n

/-- Replacing fair-coin valid key generation in `dlChameleonValidCollisionGameProb` by ideal
`dlValidKeyDist` changes acceptance probability by at most `1 / 2 ^ n`. -/
private theorem advantage_dlChameleonValidCollisionGameProb_ideal_le (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → List Bool → ProbComp WordDLCollision) (n : ℕ) :
    Game.advantage (F.dlChameleonValidCollisionGameProb setup adversary n)
      (F.dlChameleonValidCollisionGameIdeal setup adversary n) ≤ 1 / 2 ^ n := by
  unfold dlChameleonValidCollisionGameProb dlChameleonValidCollisionGameIdeal
  simp only [PMF.monad_bind_eq_bind]
  peel_binds d
  exact F.advantage_bind_dlChameleonKeyGenProb_le n d fun kv =>
    F.dlWordKeyCollisionGame d kv.1 adversary n

/-- **Fair-coin valid-key collision-to-DLOG bound (`loss = 2, err = 1 / 2 ^ n`)**: collision
success under fair-coin valid key generation `dlChameleonKeyGenProb` is at most twice the
`DiscreteLog` success of `dlChameleonToDLAdversary` plus `1 / 2 ^ n`. -/
theorem succProbability_dlChameleonValidCollisionGameProb_le_discreteLogGame
    (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → List Bool → ProbComp WordDLCollision) (n : ℕ) :
    Game.succProbability (F.dlChameleonValidCollisionGameProb setup adversary n) ≤
      2 * Game.succProbability
        (F.discreteLogGame setup (F.dlChameleonToDLAdversary adversary) n) + 1 / 2 ^ n :=
  (Game.succProbability_le_add_of_advantage_le
    (F.advantage_dlChameleonValidCollisionGameProb_ideal_le setup adversary n)).trans
    (add_le_add
      (F.succProbability_dlChameleonValidCollisionGame_ideal_le_two_mul_discreteLogGame
        setup adversary n) le_rfl)

open Probability.ControlTime in
/-- **Concrete finite-control `SuccWithin` transfer (`loss = 2, err = 1 / 2 ^ n`)** for fair-coin
valid-key collision resistance (`dlChameleonValidCollisionGameProb`). -/
theorem dlChameleonValidCollisionGame_prob_controlWithin {setup : ℕ → PMF F.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.SuccWithin (F.dlChameleonValidCollisionGameProb setup)
        F.WithinChameleonCollisionControl
        fun n B =>
          2 * ε n (ControlTime.keepPrepPostControlProfile kGlue sGlue c dGlue B) +
            1 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hmap⟩ :=
    F.exists_withinControlProfile_dlChameleonToDLAdversary
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun n B adv hA => ?_⟩
  refine (F.succProbability_dlChameleonValidCollisionGameProb_le_discreteLogGame
    setup adv n).trans ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hdlog n _ (F.dlChameleonToDLAdversary adv) (hmap n B adv hA))
      (by simp)) le_rfl

/-- **Fair-coin valid-key computational collision resistance** of `dlChameleonHash`: under
`F.DiscreteLog setup`, every uniform strict-PPT collision finder succeeds in
`dlChameleonValidCollisionGameProb` only negligibly. -/
theorem dlChameleonValidCollisionResistant_prob_of_discreteLog {setup : ℕ → PMF F.Desc}
    (hdlog : F.DiscreteLog setup) :
    ∀ adversary : ℕ → List Bool → ProbComp WordDLCollision,
      IsPPTOn (encProd encUnary encBits) encWordDLCollision
        (fun input => adversary input.1 input.2) →
      Negligible fun n =>
        Game.succProbability (F.dlChameleonValidCollisionGameProb setup adversary n) :=
  fun adv hA => by
    have hd := hdlog (F.dlChameleonToDLAdversary adv) (F.isPPTOn_dlChameleonToDLAdversary hA)
    negligible using
      F.succProbability_dlChameleonValidCollisionGameProb_le_discreteLogGame setup adv

/-! ### 5. Word-encoded `CollisionResistantForOn` bridge -/

/-- Domain validity predicate for `dlChameleonWordHash`: accepts `x : List Bool` iff `x` is the
exact `encProd encBits encBits` encoding of two canonical `ZMod (F.order pk.1)` words `(m, r)`. -/
@[expose] def validDLChameleonInput (_n : ℕ) (pk : F.Desc × List Bool) (x : List Bool) : Bool :=
  let pair := (Decoder.bits.pair Decoder.bits).decode x
  decide (encProd encBits encBits pair = x) &&
    F.validPedersenMessageBool pk.1 pair.1 && F.validPedersenMessageBool pk.1 pair.2

/-- Word-encoded discrete-log chameleon hash on `encProd encBits encBits (m, r)` inputs, evaluating
`F.encodePedersenCommit (pk.1, pk.2, ofBits m, ofBits r)`. -/
@[expose] def dlChameleonWordHash (pk : F.Desc × List Bool) (x : List Bool) : List Bool :=
  let pair := (Decoder.bits.pair Decoder.bits).decode x
  F.encodePedersenCommit (pk.1, pk.2, ofBits pair.1, ofBits pair.2)

/-- Domain validity on an `encProd encBits encBits`-encoded `(m, r)` pair reduces to canonicality
of `m` and `r`. -/
theorem validDLChameleonInput_encProd (n : ℕ) (pk : F.Desc × List Bool) (m r : List Bool) :
    F.validDLChameleonInput n pk (encProd encBits encBits (m, r)) =
      (F.validPedersenMessageBool pk.1 m && F.validPedersenMessageBool pk.1 r) := by
  unfold validDLChameleonInput
  rw [(Decoder.bits.pair Decoder.bits).decode_enc]
  simp

/-- Word-hash evaluation on an `encProd encBits encBits`-encoded `(m, r)` pair computes
`F.encodePedersenCommit (pk.1, pk.2, ofBits m, ofBits r)`. -/
theorem dlChameleonWordHash_encProd (pk : F.Desc × List Bool) (m r : List Bool) :
    F.dlChameleonWordHash pk (encProd encBits encBits (m, r)) =
      F.encodePedersenCommit (pk.1, pk.2, ofBits m, ofBits r) := by
  unfold dlChameleonWordHash
  rw [(Decoder.bits.pair Decoder.bits).decode_enc]

/-- On an encoded public key `(d, F.encode d h)`, `dlChameleonWordHash` computes the encoded
`(F.dlChameleonHash d).hash h (ofBits m) (ofBits r)`. -/
theorem dlChameleonWordHash_encode (d : F.Desc) (h : F.Carrier d) (m r : List Bool) :
    F.dlChameleonWordHash (d, F.encode d h) (encProd encBits encBits (m, r)) =
      F.encode d ((F.dlChameleonHash d).hash h (ofBits m) (ofBits r)) := by
  rw [dlChameleonWordHash_encProd]
  simp [dlChameleonHash]

/-- `validDLChameleonInput` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_validDLChameleonInput :
    ComputableInPolyTime
      (fun p : ℕ × (F.Desc × List Bool) × List Bool =>
        F.validDLChameleonInput p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encProd F.encDesc encBits) encBits)) encBool := by
  have _ := F.computableInPolyTime_validPedersenMessageBool
  have hreenc : ComputableInPolyTime
      (fun p : ℕ × (F.Desc × List Bool) × List Bool =>
        encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode p.2.2))
      (encProd encUnary (encProd (encProd F.encDesc encBits) encBits)) encBits :=
    ((Decoder.bits.pair Decoder.bits).computableInPolyTime.comp (by fun_prop)).encoding_comp
  unfold validDLChameleonInput
  realize_ppt

/-- `dlChameleonWordHash` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dlChameleonWordHash :
    ComputableInPolyTime
      (fun p : (F.Desc × List Bool) × List Bool => F.dlChameleonWordHash p.1 p.2)
      (encProd (encProd F.encDesc encBits) encBits) encBits := by
  have _ := F.computableInPolyTime_encodePedersenCommit
  realize_ppt [dlChameleonWordHash]

/-- Discrete-logarithm reduction from a `CollisionFinderFor (F.Desc × List Bool)` against
`F.dlChameleonWordHash`: decodes both colliding `(msg, rand)` words and invokes
`F.dlExtractCollisionWord`. -/
@[expose] def dlChameleonWordHashToDLAdversary
    (adversary : CollisionFinderFor (F.Desc × List Bool))
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let pair ← adversary n input
  let p₀ := (Decoder.bits.pair Decoder.bits).decode pair.1
  let p₁ := (Decoder.bits.pair Decoder.bits).decode pair.2
  return F.dlExtractCollisionWord input.1 input.2 ⟨p₀.1, p₀.2, p₁.1, p₁.2⟩

/-- `dlChameleonWordHashToDLAdversary` preserves uniform strict PPT. -/
theorem isPPTOn_dlChameleonWordHashToDLAdversary
    {adversary : CollisionFinderFor (F.Desc × List Bool)}
    (hA : IsPPTOn F.encDiscreteLogInput (encProd encBits encBits)
      (fun p => adversary p.1 p.2)) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun p => F.dlChameleonWordHashToDLAdversary adversary p.1 p.2) := by
  realize_ppt [dlChameleonWordHashToDLAdversary]

private theorem isWordDLChameleonCollision_of_isCollisionFor (d : F.Desc) (pk : F.Carrier d)
    (n : ℕ) {x₀ x₁ : List Bool}
    (hcol : isCollisionFor (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
      F.dlChameleonWordHash F.validDLChameleonInput n (d, F.encode d pk) x₀ x₁ = true) :
    let p₀ := (Decoder.bits.pair Decoder.bits).decode x₀
    let p₁ := (Decoder.bits.pair Decoder.bits).decode x₁
    F.isWordDLChameleonCollision d (F.encode d pk) ⟨p₀.1, p₀.2, p₁.1, p₁.2⟩ = true := by
  dsimp only
  rw [isCollisionFor_eq_true_iff] at hcol
  obtain ⟨hv₀, hv₁, hne, hhash⟩ := hcol
  simp only [validDLChameleonInput, Bool.and_eq_true, decide_eq_true_eq,
    validPedersenMessageBool_eq_true_iff] at hv₀ hv₁
  obtain ⟨⟨henc₀, hm₀⟩, hr₀⟩ := hv₀
  obtain ⟨⟨henc₁, hm₁⟩, hr₁⟩ := hv₁
  set p₀ := (Decoder.bits.pair Decoder.bits).decode x₀
  set p₁ := (Decoder.bits.pair Decoder.bits).decode x₁
  have hpne : p₀.1 ≠ p₁.1 ∨ p₀.2 ≠ p₁.2 := by
    by_contra h
    push Not at h
    exact hne (by rw [← henc₀, ← henc₁, Prod.ext h.1 h.2])
  rw [F.isWordDLChameleonCollision_encode_iff]
  refine ⟨hm₀, hr₀, hm₁, hr₁, hpne, ?_⟩
  simp only [dlChameleonWordHash, encodePedersenCommit_encode, (F.encode_injective d).eq_iff]
    at hhash
  exact hhash

/-- **Fair-coin `CollisionResistantForOn`-to-DLOG bound (`loss = 2, err = 1 / 2 ^ n`)**: any
collision finder against `dlChameleonWordHash` under `dlChameleonPublicKeyDistProb setup` succeeds
at most `2 * DLOG + 1 / 2 ^ n` times. -/
theorem succProbability_collisionGameFor_dlChameleonWordHash_le_discreteLogGame
    (setup : ℕ → PMF F.Desc)
    (adversary : CollisionFinderFor (F.Desc × List Bool)) (n : ℕ) :
    Game.succProbability
      (collisionGameFor (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
        (F.dlChameleonPublicKeyDistProb setup) F.dlChameleonWordHash
        F.validDLChameleonInput adversary n) ≤
      2 * Game.succProbability
        (F.discreteLogGame setup (F.dlChameleonWordHashToDLAdversary adversary) n) + 1 / 2 ^ n := by
  have : Nonempty (F.Desc × List Bool) := ⟨((setup n).support_nonempty.choose, [])⟩
  have hinv (x : F.Desc × List Bool) :
      Function.invFun (encProd F.encDesc encBits) (encProd F.encDesc encBits x) = x :=
    Function.leftInverse_invFun (encProd F.encDesc encBits).injective x
  let liftedAdv : ℕ → List Bool → ProbComp WordDLCollision := fun m w => do
    let pair ← adversary m (Function.invFun (encProd F.encDesc encBits) w)
    let p₀ := (Decoder.bits.pair Decoder.bits).decode pair.1
    let p₁ := (Decoder.bits.pair Decoder.bits).decode pair.2
    return ⟨p₀.1, p₀.2, p₁.1, p₁.2⟩
  have hle :
      Game.succProbability
        (collisionGameFor (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
          (F.dlChameleonPublicKeyDistProb setup) F.dlChameleonWordHash
          F.validDLChameleonInput adversary n) ≤
        Game.succProbability (F.dlChameleonValidCollisionGameProb setup liftedAdv n) := by
    simp only [Game.succProbability, collisionGameFor, Game.withSetup, collisionExperiment,
      dlChameleonPublicKeyDistProb, dlChameleonValidCollisionGameProb, dlWordKeyCollisionGame,
      liftedAdv, hinv, pmf_norm]
    refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) <|
      PMF.bind_apply_mono_on_support _ true fun d _ =>
        PMF.bind_apply_mono_on_support _ true fun kv _ =>
          PMF.bind_apply_mono_on_support _ true fun pair _ => ?_
    cases hcol : isCollisionFor (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
        F.dlChameleonWordHash F.validDLChameleonInput n (d, F.encode d kv.1) pair.1 pair.2
    · simp
    · simp [F.isWordDLChameleonCollision_of_isCollisionFor d kv.1 n hcol]
  have hdl :
      F.discreteLogGame setup (F.dlChameleonToDLAdversary liftedAdv) n =
        F.discreteLogGame setup (F.dlChameleonWordHashToDLAdversary adversary) n := by
    simp only [discreteLogGame, dlChameleonToDLAdversary, dlChameleonWordHashToDLAdversary,
      liftedAdv, hinv, pmf_norm]
  exact hle.trans (hdl ▸ F.succProbability_dlChameleonValidCollisionGameProb_le_discreteLogGame
    setup liftedAdv n)

/-- **Computational `CollisionResistantForOn` of `dlChameleonWordHash` under fair-coin valid key
generation**: `F.DiscreteLog setup` implies `CollisionResistantForOn` for `F.dlChameleonWordHash`
on `F.validDLChameleonInput` under `F.dlChameleonPublicKeyDistProb setup`. -/
theorem DiscreteLog.collisionResistantForOn_dlChameleonWordHash
    {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDL : F.DiscreteLog setup) :
    CollisionResistantForOn (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
      (encProd F.encDesc encBits)
      (F.dlChameleonPublicKeyDistProb setup)
      F.dlChameleonWordHash
      F.validDLChameleonInput :=
  CollisionResistantForOn.of_negligible fun adversary hA => by
    have hd := hDL _ (F.isPPTOn_dlChameleonWordHashToDLAdversary hA)
    negligible using
      F.succProbability_collisionGameFor_dlChameleonWordHash_le_discreteLogGame setup adversary

end Cslib.Crypto.PrimeOrderGroupFamily
