/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GPVSignature.Security
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

import CslibFrontier.Languages.Probabilistic.Memoize.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Probability.HockeyStick
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases

/-!
# Idealized GPV '08 IBE Adaptive ROM Game Hops (Hops 0 → 3 and Target-Slot Guess 4)

This module formalizes an idealized fixed-parameter `PMF` / `OracleComp` adaptive random-oracle
IND-ID-CPA game `gpvIBEGame` toward the Dual-Regev IBE scheme customarily attributed to
[GentryPeikertVaikuntanathan2008], together with the first game hops reducing
`gpvIBEGame` to the target-slot guessing game `gpvIBEGame4`:

1. `gpvIBE_hop03_advantage_le`: replaces uniform digests by `gpvSyndromeDist D A`, `T.samplePre`
   on supported syndromes `u ∈ (gpvSyndromeDist D keys.1).support` by `gpvCondPre D keys.1 u`,
   and `T.trapGen.fst` by uniform `A`.
2. `gpvIBE_game3_eq_mul_game4`: exact `(q_1 + 1)` target-slot guessing identity.

Scope notes relative to [GentryPeikertVaikuntanathan2008]:
* Encryption uses Dual-Regev mod `2 ^ w` with centered-binomial errors (`LWE.noiseLaw w η`) rather
  than general modulus `q` and discrete-Gaussian noise.
* `gpvIBEHandler` memoizes `Extract(id)` per identity in `kCache` (in contrast to stateless
  `gpvIBE.keyGen`), which is necessary in multi-query adaptive ROM security so repeated
  `Extract(id)` queries return identical keys and do not leak independent kernel preimages.
* Concrete `gpvMPTrapdoorIdeal` instantiation (#13801 item 2) and source-checked
  `CslibFrontierResults/` registration (#13801 item 3) are deferred in #13801 alongside
  #6861, #1213, and #640. (Bibliographic metadata only was checked; the full source PDF
  for the IBE construction was not inspected locally.)

## Main definitions

* `Cslib.Crypto.GPVIBE.GPVIBEOracleSpec`, `Cslib.Crypto.GPVIBE.GPVIBEChallenge`,
  `Cslib.Crypto.GPVIBE.GPVIBEAdversary`, `Cslib.Crypto.GPVIBE.GPVIBEAdversary.QueryBounded`,
  `Cslib.Crypto.GPVIBE.GPVIBEState`: adaptive ROM IND-ID-CPA query-only adversary interface.
* `Cslib.Crypto.GPVIBE.gpvIBEHandler`, `Cslib.Crypto.GPVIBE.gpvIBEGameCore`,
  `Cslib.Crypto.GPVIBE.gpvIBEGame`, `Cslib.Crypto.GPVIBE.gpvTargetSlot`,
  `Cslib.Crypto.GPVIBE.gpvIsTargetKey`: memoized ROM IBE game and canonical target-slot indexing.
* `Cslib.Crypto.GPVIBE.gpvIBEGame3`, `Cslib.Crypto.GPVIBE.gpvIBEGame4`: syndrome-distribution and
  target-slot guessing games.

## Main results

* `Cslib.Crypto.GPVIBE.gpvSyndrome_bind_right_tsum`,
  `Cslib.Crypto.GPVIBE.gpvIBE_hop03_advantage_le`,
  `Cslib.Crypto.GPVIBE.gpvIBE_game3_eq_mul_game4`: modular game-hopping steps for
  `gpvIBE_ideal_ind_id_cpa_advantage_le`.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008]
-/

public section

namespace Cslib.Crypto.GPVIBE

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.DualRegev Cslib.Crypto.GPVSignature
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF _root_.Matrix

/-! ### Adaptive ROM IND-ID-CPA Game Definitions -/

/-- Oracle interface of an adaptive ROM IBE adversary: `.inl id` queries key extraction
`Extract(id)` returning `Fin m → ℤ`; `.inr id` queries the random oracle `H(id)`. -/
abbrev GPVIBEOracleSpec (n m w : ℕ) (ID : Type) : OracleSpec (ID ⊕ ID) :=
  (fun _ : ID => Fin m → ℤ) ⊕ₒ (fun _ : ID => Fin n → ZMod (2 ^ w))

/-- Phase 1 challenge choice of a `GPVIBEAdversary`: target identity `idStar`, challenge bits
`(m₀, m₁)`, and saved state `state`. -/
@[ext]
structure GPVIBEChallenge (ID : Type) where
  /-- Target challenge identity `id*`. -/
  idStar : ID
  /-- Challenge plaintext for `bit = false`. -/
  m₀ : Bool
  /-- Challenge plaintext for `bit = true`. -/
  m₁ : Bool
  /-- Saved adversary state passed to Phase 2. -/
  state : List Bool

/-- A two-stage adaptive ROM IND-ID-CPA adversary against `gpvIBE`. -/
structure GPVIBEAdversary (n m w : ℕ) (ID : Type) where
  /-- Phase 1: given master public key `A`, query `Extract` and `H` and choose
  `(id*, m₀, m₁, state)`. -/
  choose : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →
    ProbOracleComp (GPVIBEOracleSpec n m w ID) (GPVIBEChallenge ID)
  /-- Phase 2: given saved state and challenge ciphertext, query `Extract` and `H` and output a
  distinguishing bit. -/
  guess : List Bool → Ciphertext m w → ProbOracleComp (GPVIBEOracleSpec n m w ID) Bool

/-- Query budgets `(q_1, q_2)` on phases 1 and 2 of a `GPVIBEAdversary`. -/
@[expose] def GPVIBEAdversary.QueryBounded {n m w : ℕ} {ID : Type}
    (adv : GPVIBEAdversary n m w ID) (q_1 q_2 : ℕ) : Prop :=
  (∀ A, (adv.choose A).IsQueryBounded q_1) ∧
  (∀ st ct, (adv.guess st ct).IsQueryBounded q_2)

/-- Combined `(H, Extract)` cache state `(hCache, kCache)` for the memoized ROM IBE game. -/
@[ext]
structure GPVIBEState (n m w : ℕ) (ID : Type) where
  /-- Random-oracle digest cache mapping queried identities to `H(id)`. -/
  hCache : List (ID × (Fin n → ZMod (2 ^ w))) := []
  /-- Secret-key extraction cache mapping queried identities to `sk_id`. -/
  kCache : List (ID × (Fin m → ℤ)) := []

/-- Parameterized memoized `(Extract, H)` oracle handler: `H` draws fresh digests from `hDist`,
and `Extract` draws secret keys from `kSampler u` on first query and caches them in `kCache`
(in contrast to stateless `gpvIBE.keyGen`, so repeated `Extract(id)` calls do not leak distinct
short preimages). -/
@[expose] noncomputable def gpvIBEHandler {n m w : ℕ} {ID : Type} [DecidableEq ID]
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID) PMF (GPVIBEOracleSpec n m w ID q)
  | .inl id => fun ⟨hCache, kCache⟩ =>
    (memoize (fun _ => hDist) id hCache).bind fun (u, hCache') =>
      match kCache.lookup id with
      | some e => PMF.pure (e, ⟨hCache', kCache⟩)
      | none => (kSampler u).map fun e => (e, ⟨hCache', (id, e) :: kCache⟩)
  | .inr id => fun ⟨hCache, kCache⟩ =>
    (memoize (fun _ => hDist) id hCache).map fun (u, hCache') => (u, ⟨hCache', kCache⟩)

/-- Generic two-stage ROM IND-ID-CPA game core for a fixed public matrix `A`, digest distribution
`hDist`, and key-extraction kernel `kSampler`. -/
@[expose] noncomputable def gpvIBEGameCore {n m w : ℕ} {ID : Type} [DecidableEq ID]
    (η : ℕ) (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) : Game :=
  (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) (adv.choose A) ⟨[], []⟩).bind
    fun (⟨idStar, m₀, m₁, st⟩, ⟨hCache₁, kCache₁⟩) =>
      (memoize (fun _ => hDist) idStar hCache₁).bind fun (uStar, hCache₁') =>
        (ProbComp.eval (DualRegev.encrypt η ⟨A, uStar⟩ (if bit then m₁ else m₀))).bind fun ct =>
          (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) (adv.guess st ct)
            ⟨hCache₁', kCache₁⟩).map fun (b, st₂) =>
              if (st₂.kCache.lookup idStar).isSome then false else b

/-- The idealized fixed-parameter adaptive ROM IND-ID-CPA security game for `gpvIBE T η`
([GentryPeikertVaikuntanathan2008]), using `T.trapGen`, memoized `T.samplePre`, and
mod-`2 ^ w` centered-binomial `DualRegev.encrypt η` for query-bounded adversaries. -/
@[expose] noncomputable def gpvIBEGame {n m w : ℕ} {Trapdoor ID : Type} [DecidableEq ID]
    (T : GPVTrapdoor n m w Trapdoor) (η : ℕ) (adv : GPVIBEAdversary n m w ID) (bit : Bool) :
    Game :=
  (ProbComp.eval T.trapGen).bind fun (A, tr) =>
    gpvIBEGameCore η A (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
      (fun u => ProbComp.eval (T.samplePre tr u)) adv bit

private example (hDist : PMF (Fin 1 → ZMod (2 ^ 8)))
    (kSampler : (Fin 1 → ZMod (2 ^ 8)) → PMF (Fin 36 → ℤ)) :
    let prog : ProbOracleComp (GPVIBEOracleSpec 1 36 8 (Fin 2)) Bool := do
      let k₁ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 36 8 (Fin 2)) (Sum.inl 0)
      let k₂ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 36 8 (Fin 2)) (Sum.inl 0)
      return decide (k₁ = k₂)
    (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) prog ⟨[], []⟩).map Prod.fst =
      PMF.pure true := by
  simp [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    gpvIBEHandler, memoize, PMF.map_bind, PMF.bind_map, PMF.bind_const]

private example {Trapdoor : Type} (T : GPVTrapdoor 1 1 1 Trapdoor) :
    let adv₁ : GPVIBEAdversary 1 1 1 (Fin 2) :=
      { choose := fun _ => do
          let _ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 1 1 (Fin 2)) (Sum.inl 1)
          return ⟨1, false, true, []⟩
        guess := fun _ _ => return true }
    let adv₂ : GPVIBEAdversary 1 1 1 (Fin 2) :=
      { choose := fun _ => pure ⟨1, false, true, []⟩
        guess := fun _ _ => do
          let _ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 1 1 (Fin 2)) (Sum.inl 1)
          return true }
    Game.advantage (gpvIBEGame T 1 adv₁ false) (gpvIBEGame T 1 adv₁ true) = 0 ∧
      Game.advantage (gpvIBEGame T 1 adv₂ false) (gpvIBEGame T 1 adv₂ true) = 0 := by
  intro adv₁ adv₂
  have h1 (bit : Bool) : gpvIBEGame T 1 adv₁ bit = PMF.pure false := by
    simp [gpvIBEGame, gpvIBEGameCore, adv₁, gpvIBEHandler, memoize, Function.comp_def,
      PMF.map, PMF.bind_const]
  have h2 (bit : Bool) : gpvIBEGame T 1 adv₂ bit = PMF.pure false := by
    simp [gpvIBEGame, gpvIBEGameCore, adv₂, gpvIBEHandler, memoize, Function.comp_def,
      PMF.map, PMF.bind_const]
  exact ⟨by rw [h1 false, h1 true, Game.advantage_self],
    by rw [h2 false, h2 true, Game.advantage_self]⟩

/-- Canonical target slot in `Fin (q_1 + 1)`: if `idStar` appears in `keys`, returns its
chronological insertion index in `keys.reverse`; otherwise returns `q_1`. -/
@[expose] def gpvTargetSlot {ID : Type} [DecidableEq ID] (q_1 : ℕ) (keys : List ID)
    (idStar : ID) : Fin (q_1 + 1) :=
  let rev := keys.reverse
  if h : rev.idxOf idStar < q_1 ∧ idStar ∈ keys then
    ⟨rev.idxOf idStar, by omega⟩
  else
    ⟨q_1, Nat.lt_succ_self q_1⟩

/-- Check whether `id` is the entry at chronological slot `iStar` of `hCache`. -/
@[expose] def gpvIsTargetKey {n w q_1 : ℕ} {ID : Type} [DecidableEq ID]
    (hCache : List (ID × (Fin n → ZMod (2 ^ w)))) (iStar : Fin (q_1 + 1)) (id : ID) : Bool :=
  if h : iStar.val < hCache.length then
    decide ((hCache.reverse[iStar.val]'(by simpa using h)).1 = id)
  else false

private example :
    gpvTargetSlot 2 ([0, 1] : List (Fin 3)) 1 = ⟨0, by decide⟩ ∧
      gpvTargetSlot 2 ([0, 1] : List (Fin 3)) 0 = ⟨1, by decide⟩ ∧
      gpvTargetSlot 2 ([0, 1] : List (Fin 3)) 2 = ⟨2, by decide⟩ ∧
      gpvIsTargetKey [((1 : Fin 3), (0 : Fin 1 → ZMod (2 ^ 8))), ((0 : Fin 3), 0)]
        (⟨0, by decide⟩ : Fin 3) 0 = true ∧
      gpvIsTargetKey [((1 : Fin 3), (0 : Fin 1 → ZMod (2 ^ 8))), ((0 : Fin 3), 0)]
        (⟨1, by decide⟩ : Fin 3) 1 = true := by
  decide

/-! ### List, Memoization, and Target-Slot Lemmas -/

section SlotLemmas

variable {n w q_1 : ℕ} {ID : Type} [DecidableEq ID]

private theorem gpvReverse_cons_getElem {α : Type} (x : α) (xs : List α) {i : ℕ}
    (h : i < xs.length) :
    ((x :: xs).reverse[i]'(by simp [Nat.lt_succ_of_lt h])) = xs.reverse[i]'(by simpa using h) := by
  simp only [List.reverse_cons]
  exact List.getElem_append_left (by simpa using h)

/-- Extending a cache preserves target-key status at earlier slots. -/
theorem gpvIsTargetKey_mono_cons {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    {iStar : Fin (q_1 + 1)} {id : ID} (x : ID × (Fin n → ZMod (2 ^ w)))
    (h : gpvIsTargetKey hCache iStar id = true) :
    gpvIsTargetKey (x :: hCache) iStar id = true := by
  unfold gpvIsTargetKey at h ⊢
  split_ifs at h with hlt
  have hlt' : iStar.val < (x :: hCache).length := Nat.lt_succ_of_lt hlt
  rw [dite_eq_left hlt', gpvReverse_cons_getElem x hCache hlt]
  exact h

/-- Prepending a fresh key matches `gpvIsTargetKey` iff `hCache.length = iStar.val`. -/
theorem gpvIsTargetKey_cons_self {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    {id : ID} (hnone : hCache.lookup id = none)
    (u : Fin n → ZMod (2 ^ w)) (iStar : Fin (q_1 + 1)) :
    gpvIsTargetKey ((id, u) :: hCache) iStar id = decide (hCache.length = iStar.val) := by
  unfold gpvIsTargetKey
  by_cases hlt : iStar.val < hCache.length
  · have hlt' : iStar.val < ((id, u) :: hCache).length := Nat.lt_succ_of_lt hlt
    rw [dite_eq_left hlt', gpvReverse_cons_getElem (id, u) hCache hlt]
    have hne : (hCache.reverse[iStar.val]'(by simpa using hlt)).1 ≠ id := fun heq =>
      bne_iff_ne.mp (List.lookup_eq_none_iff.mp hnone _
        (List.mem_reverse.mp (List.getElem_mem (by simpa using hlt)))) heq.symm
    simp only [decide_eq_false hne, decide_eq_false (Nat.ne_of_gt hlt)]
  · by_cases heq : hCache.length = iStar.val
    · rw [dite_eq_left (by simp [← heq] : iStar.val < ((id, u) :: hCache).length)]
      simp [List.reverse_cons, ← heq]
    · have hnot : ¬(iStar.val < ((id, u) :: hCache).length) := by
        simp only [List.length_cons]
        omega
      rw [dite_eq_right hnot]
      simp [heq]

/-- Prepending a distinct key preserves `gpvIsTargetKey`. -/
theorem gpvIsTargetKey_cons_ne {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    {id id' : ID} (hne : id' ≠ id) (u : Fin n → ZMod (2 ^ w)) (iStar : Fin (q_1 + 1)) :
    gpvIsTargetKey ((id, u) :: hCache) iStar id' = gpvIsTargetKey hCache iStar id' := by
  unfold gpvIsTargetKey
  by_cases hlt : iStar.val < hCache.length
  · have hlt' : iStar.val < ((id, u) :: hCache).length := Nat.lt_succ_of_lt hlt
    rw [dite_eq_left hlt', dite_eq_left hlt, gpvReverse_cons_getElem (id, u) hCache hlt]
  · rw [dite_eq_right hlt]
    by_cases hlt' : iStar.val < ((id, u) :: hCache).length
    · have heq : iStar.val = hCache.length := by
        simp only [List.length_cons] at hlt'
        omega
      rw [dite_eq_left hlt']
      simp [List.reverse_cons, heq, decide_eq_false (Ne.symm hne)]
    · rw [dite_eq_right hlt']

private theorem gpvTargetSlot_eq_iff_isTargetKey_mem
    {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    (hnd : (hCache.map Prod.fst).Nodup) (hlen : hCache.length ≤ q_1)
    (iStar : Fin (q_1 + 1)) (idStar : ID) (hmem : idStar ∈ hCache.map Prod.fst) :
    gpvTargetSlot q_1 (hCache.map Prod.fst) idStar = iStar ↔
      (iStar.val < hCache.length ∧ gpvIsTargetKey hCache iStar idStar = true) ∨
      (iStar.val = q_1 ∧ hCache.lookup idStar = none) := by
  unfold gpvTargetSlot gpvIsTargetKey
  have hrev_len : (hCache.map Prod.fst).reverse.length = hCache.length := by simp
  have hrev_nd : (hCache.map Prod.fst).reverse.Nodup := List.nodup_reverse.mpr hnd
  have hidx_lt : (hCache.map Prod.fst).reverse.idxOf idStar < hCache.length := by
    rw [← hrev_len]
    exact List.idxOf_lt_length_iff.mpr (List.mem_reverse.mpr hmem)
  rw [dite_eq_left ⟨lt_of_lt_of_le hidx_lt hlen, hmem⟩]
  have hlook_ne : hCache.lookup idStar ≠ none := fun h => by
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hmem
    exact bne_iff_ne.mp (List.lookup_eq_none_iff.mp h p hp) he.symm
  constructor
  · intro heq
    have hval : (hCache.map Prod.fst).reverse.idxOf idStar = iStar.val := congrArg Fin.val heq
    left
    refine ⟨hval ▸ hidx_lt, ?_⟩
    rw [dite_eq_left (hval ▸ hidx_lt)]
    have h1 : (hCache.reverse.map Prod.fst)[iStar.val]'(by simp [hval ▸ hidx_lt]) = idStar := by
      have hidx := List.getElem_idxOf (xs := (hCache.map Prod.fst).reverse)
        (h := by simpa [hrev_len] using hidx_lt)
      simpa only [← List.map_reverse] using
        (show (hCache.map Prod.fst).reverse[iStar.val]'(by simpa using hval ▸ hidx_lt) =
          (hCache.map Prod.fst).reverse[(hCache.map Prod.fst).reverse.idxOf idStar]'(by
            simpa [hrev_len] using hidx_lt) from by
          congr 1
          exact hval.symm).trans hidx
    rw [List.getElem_map] at h1
    exact decide_eq_true h1
  · rintro (⟨hlt, htar⟩ | ⟨_, hnone⟩)
    · rw [dite_eq_left hlt] at htar
      have hget : ((hCache.map Prod.fst).reverse)[iStar.val]'(by simp [hlt]) = idStar := by
        simpa [List.map_reverse, List.getElem_map] using of_decide_eq_true htar
      exact Fin.ext (by
        have h := hrev_nd.idxOf_getElem iStar.val (by simp [hlt])
        rwa [hget] at h)
    · exact absurd hnone hlook_ne

/-- Exact characterization of `gpvTargetSlot = iStar` in terms of `gpvIsTargetKey` and cache
absence. -/
theorem gpvTargetSlot_eq_iff_isTargetKey
    {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    (hnd : (hCache.map Prod.fst).Nodup) (hlen : hCache.length ≤ q_1)
    (iStar : Fin (q_1 + 1)) (idStar : ID) :
    gpvTargetSlot q_1 (hCache.map Prod.fst) idStar = iStar ↔
      (iStar.val < hCache.length ∧ gpvIsTargetKey hCache iStar idStar = true) ∨
      (iStar.val = q_1 ∧ hCache.lookup idStar = none) := by
  by_cases hmem : idStar ∈ hCache.map Prod.fst
  · exact gpvTargetSlot_eq_iff_isTargetKey_mem hnd hlen iStar idStar hmem
  · unfold gpvTargetSlot gpvIsTargetKey
    rw [dite_eq_right (fun h => hmem h.2)]
    have hlook : hCache.lookup idStar = none := List.lookup_eq_none_iff.mpr fun p hp =>
      bne_iff_ne.mpr fun he => hmem (List.mem_map.mpr ⟨p, hp, he.symm⟩)
    constructor
    · intro heq
      right
      exact ⟨(congrArg Fin.val heq).symm, hlook⟩
    · rintro (⟨hlt, htar⟩ | ⟨hq, _⟩)
      · rw [dite_eq_left hlt] at htar
        have heq_id : (hCache.reverse[iStar.val]'(by simpa using hlt)).1 = idStar :=
          of_decide_eq_true htar
        exact absurd (heq_id ▸ List.mem_map_of_mem (f := Prod.fst)
          (List.mem_reverse.mp (List.getElem_mem (by simpa using hlt)))) hmem
      · exact Fin.ext hq.symm

end SlotLemmas

/-! ### Hops 0 → 3: Replacing `T.samplePre`, `T.trapGen`, and `H` -/

section Hops03

variable {n m w η q_1 q_2 : ℕ} {Trapdoor ID : Type} [DecidableEq ID]

private theorem gpvIBEHandler_preserve_hCache
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (k : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (q : ID ⊕ ID) (st : GPVIBEState n m w ID)
    (hst : ∀ p ∈ st.hCache, p.2 ∈ hDist.support)
    {res : GPVIBEOracleSpec n m w ID q} {st' : GPVIBEState n m w ID}
    (hmem : (res, st') ∈ (gpvIBEHandler hDist k q st).support) :
    ∀ p ∈ st'.hCache, p.2 ∈ hDist.support := by
  rcases q, st with ⟨id | id, ⟨hCache, kCache⟩⟩
  · supp_cases hmem [gpvIBEHandler] with ⟨⟨u, h'⟩, hm, hk⟩
    have hnext := (RandomOracle.memoize_invariant (fun _ => hDist)
      (fun _ v => v ∈ hDist.support) id hCache hst (fun _ hv => hv) (u, h') hm).2
    cases hlk : kCache.lookup id <;> simp only [hlk] at hk
    · supp_cases hk with ⟨e, -, -, hst'⟩
      subst hst'
      exact hnext
    · supp_cases hk with ⟨-, hst'⟩
      subst hst'
      exact hnext
  · supp_cases hmem [gpvIBEHandler] with ⟨⟨u, h'⟩, hm, _, hst'⟩
    subst hst'
    exact (RandomOracle.memoize_invariant (fun _ => hDist)
      (fun _ v => v ∈ hDist.support) id hCache hst (fun _ hv => hv) (u, h') hm).2

private theorem gpvIBEHandler_closeTo_kSampler
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (k₁ k₂ : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) {ε : ℝ≥0∞}
    (hk : ∀ u ∈ hDist.support, CloseTo (k₁ u) (k₂ u) ε)
    (q : ID ⊕ ID) (st : GPVIBEState n m w ID)
    (hst : ∀ p ∈ st.hCache, p.2 ∈ hDist.support) :
    CloseTo (gpvIBEHandler hDist k₁ q st) (gpvIBEHandler hDist k₂ q st) ε := by
  rcases q, st with ⟨id | id, hCache, kCache⟩
  · simp only [gpvIBEHandler]
    refine CloseTo.bind_right _ fun ⟨u, h'⟩ hm => ?_
    have hu := (RandomOracle.memoize_invariant (fun _ => hDist)
      (fun _ v => v ∈ hDist.support) id hCache hst (fun _ hv => hv) (u, h') hm).1
    cases kCache.lookup id with
    | some e => exact (CloseTo.refl _).mono bot_le
    | none => exact (hk u hu).map _
  · exact (CloseTo.refl _).mono bot_le

private theorem gpvIBEHandler_closeTo_hDist
    (h₁ h₂ : PMF (Fin n → ZMod (2 ^ w)))
    (k : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) {ε : ℝ≥0∞}
    (hh : CloseTo h₁ h₂ ε) (q : ID ⊕ ID) (st : GPVIBEState n m w ID) :
    CloseTo (gpvIBEHandler h₁ k q st) (gpvIBEHandler h₂ k q st) ε := by
  rcases q, st with ⟨id | id, ⟨hCache, kCache⟩⟩
  · exact (closeTo_memoize _ _ id hCache hh).bind_left _
  · exact (closeTo_memoize _ _ id hCache hh).map _

private theorem gpvIBE_runWith_closeTo_kSampler {α : Type}
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (k₁ k₂ : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) {ε : ℝ≥0∞}
    (hk : ∀ u ∈ hDist.support, CloseTo (k₁ u) (k₂ u) ε)
    {comp : ProbOracleComp (GPVIBEOracleSpec n m w ID) α} {Q : ℕ}
    (hQ : comp.IsQueryBounded Q) {st : GPVIBEState n m w ID}
    (hst : ∀ p ∈ st.hCache, p.2 ∈ hDist.support) :
    CloseTo (ProbOracleComp.runWith (gpvIBEHandler hDist k₁) comp st)
      (ProbOracleComp.runWith (gpvIBEHandler hDist k₂) comp st) (Q * ε) := by
  let cost : (ℕ ⊕ (ID ⊕ ID)) → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  let o₁ := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
    (gpvIBEHandler (ID := ID) hDist k₁)
  let o₂ := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
    (gpvIBEHandler (ID := ID) hDist k₂)
  have hpres : ∀ q s, (∀ p ∈ s.hCache, p.2 ∈ hDist.support) →
      ∀ a s', (a, s') ∈ (o₁ q s).support → ∀ p ∈ s'.hCache, p.2 ∈ hDist.support := by
    rintro (k | q) s hs a s' hmem
    · simp only [o₁, OracleComp.sumHandler] at hmem
      supp_cases hmem [StateT.lift, ProbComp.unifOracle] with ⟨_, _, _, rfl⟩
      exact hs
    · exact gpvIBEHandler_preserve_hCache hDist k₁ q s hs hmem
  have hstep : ∀ q s, (∀ p ∈ s.hCache, p.2 ∈ hDist.support) →
      CloseTo ((o₁ q s).bind fun x => (PMF.pure x.2).map (x.1, ·))
        ((PMF.pure s).bind (o₂ q)) (cost q * ε) := by
    rintro (k | q) s hs
    · simp only [cost, Sum.elim_inl, Nat.cast_zero, zero_mul, o₁, o₂,
        OracleComp.sumHandler, PMF.pure_map, PMF.pure_bind, Prod.mk.eta, PMF.bind_pure]
      exact (CloseTo.refl _).mono bot_le
    · simp only [cost, Sum.elim_inr, Nat.cast_one, one_mul, o₁, o₂,
        OracleComp.sumHandler, PMF.pure_map, PMF.pure_bind, Prod.mk.eta, PMF.bind_pure]
      exact gpvIBEHandler_closeTo_kSampler hDist k₁ k₂ hk q s hs
  have hsim := OracleComp.closeTo_run_interpret_simulation_of_invariant cost o₁ o₂
    PMF.pure (fun s => ∀ p ∈ s.hCache, p.2 ∈ hDist.support) ε hpres hstep comp hQ st hst
  simpa only [ProbOracleComp.runWith_eq_run_interpret, PMF.pure_map, PMF.pure_bind,
    Prod.mk.eta, PMF.bind_pure] using hsim

private theorem gpvRunWith_hCache_invariant {α : Type}
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (k : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (comp : ProbOracleComp (GPVIBEOracleSpec n m w ID) α)
    {st : GPVIBEState n m w ID} (hst : ∀ p ∈ st.hCache, p.2 ∈ hDist.support)
    {res : α} {st' : GPVIBEState n m w ID}
    (hmem : (res, st') ∈ (ProbOracleComp.runWith (gpvIBEHandler hDist k) comp st).support) :
    ∀ p ∈ st'.hCache, p.2 ∈ hDist.support :=
  ProbOracleComp.runWith_invariant (gpvIBEHandler hDist k)
    (fun s => ∀ p ∈ s.hCache, p.2 ∈ hDist.support)
    (fun q s hs _ _ hm => gpvIBEHandler_preserve_hCache hDist k q s hs hm)
    comp st hst res st' hmem

private theorem gpvIBEGameCore_closeTo_kSampler
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (k₁ k₂ : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q_1 q_2) (bit : Bool)
    {ε : ℝ≥0∞} (hk : ∀ u ∈ hDist.support, CloseTo (k₁ u) (k₂ u) ε) :
    CloseTo (gpvIBEGameCore η A hDist k₁ adv bit) (gpvIBEGameCore η A hDist k₂ adv bit)
      (((q_1 + q_2 : ℕ) : ℝ≥0∞) * ε) := by
  have h1 := gpvIBE_runWith_closeTo_kSampler hDist k₁ k₂ hk (hq.1 A)
    (st := (⟨[], []⟩ : GPVIBEState n m w ID)) (by simp)
  have hcomb : CloseTo (gpvIBEGameCore η A hDist k₁ adv bit) (gpvIBEGameCore η A hDist k₂ adv bit)
      ((q_1 : ℝ≥0∞) * ε + (q_2 : ℝ≥0∞) * ε) := by
    dsimp only [gpvIBEGameCore]
    refine h1.bind fun ⟨⟨idStar, m₀, m₁, st⟩, ⟨hCache₁, kCache₁⟩⟩ hm1 => ?_
    have hinv1 := gpvRunWith_hCache_invariant hDist k₂ (adv.choose A) (by simp) hm1
    refine CloseTo.bind_right _ fun ⟨uStar, hCache₁'⟩ hm2 => ?_
    have hinv2 := (RandomOracle.memoize_invariant (fun _ => hDist)
      (fun _ v => v ∈ hDist.support) idStar hCache₁ hinv1 (fun _ hv => hv) (uStar, hCache₁') hm2).2
    peel_binds
    exact (gpvIBE_runWith_closeTo_kSampler hDist k₁ k₂ hk (hq.2 _ _)
      (st := ⟨hCache₁', kCache₁⟩) hinv2).map _
  exact hcomb.mono (le_of_eq (by rw [Nat.cast_add, add_mul]))

private theorem gpvIBEGameCore_closeTo_hDist
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (h₁ h₂ : PMF (Fin n → ZMod (2 ^ w)))
    (k : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q_1 q_2) (bit : Bool)
    {ε : ℝ≥0∞} (hh : CloseTo h₁ h₂ ε) :
    CloseTo (gpvIBEGameCore η A h₁ k adv bit) (gpvIBEGameCore η A h₂ k adv bit)
      (((q_1 + q_2 + 1 : ℕ) : ℝ≥0∞) * ε) := by
  have h1 := ProbOracleComp.closeTo_runWith_of_isQueryBounded
    (gpvIBEHandler_closeTo_hDist h₁ h₂ k hh) (hq.1 A) ⟨[], []⟩
  have hcomb : CloseTo (gpvIBEGameCore η A h₁ k adv bit) (gpvIBEGameCore η A h₂ k adv bit)
      ((q_1 : ℝ≥0∞) * ε + (ε + (q_2 : ℝ≥0∞) * ε)) := by
    dsimp only [gpvIBEGameCore]
    refine h1.bind fun ⟨⟨idStar, m₀, m₁, st⟩, ⟨hCache₁, kCache₁⟩⟩ _ => ?_
    refine (closeTo_memoize _ _ idStar hCache₁ hh).bind fun ⟨uStar, hCache₁'⟩ _ => ?_
    refine CloseTo.bind_right _ fun ct _ => ?_
    exact (ProbOracleComp.closeTo_runWith_of_isQueryBounded
      (gpvIBEHandler_closeTo_hDist h₁ h₂ k hh) (hq.2 st ct) ⟨hCache₁', kCache₁⟩).map _
  refine hcomb.mono (le_of_eq ?_)
  push_cast
  ring

/-- Game 3: uniform `A`, all digests from `gpvSyndromeDist D A`, all keys from `gpvCondPre D A`. -/
noncomputable def gpvIBEGame3 (D : PMF (Fin m → ℤ)) (η : ℕ)
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) : Game :=
  (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
    gpvIBEGameCore η A (gpvSyndromeDist D A) (gpvCondPre D A) adv bit

private theorem gpvSyndrome_err_tsum_le {n m w : ℕ}
    (D : PMF (Fin m → ℤ)) {ε_syn : ℝ≥0}
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn) :
    (∑' A, PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) A *
      ENNReal.ofReal (dist (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
        (gpvSyndromeDist D A))) ≤ ε_syn := by
  classical
  let μ := PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
  let unifU := PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))
  have hdist_tsum :
      (∑' A, μ A * ENNReal.ofReal (dist unifU (gpvSyndromeDist D A))) =
        ENNReal.ofReal (∑ A, (μ A).toReal * dist unifU (gpvSyndromeDist D A)) := by
    rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun _ _ =>
      mul_nonneg ENNReal.toReal_nonneg dist_nonneg]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  rw [hdist_tsum, ← PMF.dist_bind_pair μ (fun _ => unifU) (gpvSyndromeDist D)]
  exact closeTo_iff_ofReal_dist_le.mp hsyn

/-- Averaging per-matrix syndrome closeness over uniform `A` lifts a joint closeness hypothesis
`hsyn` for `(A, Unif)` vs `(A, gpvSyndromeDist D A)` to any constant amplification `c * ε_syn`. -/
theorem gpvSyndrome_bind_right_tsum {n m w : ℕ} {α : Type}
    (D : PMF (Fin m → ℤ)) {ε_syn : ℝ≥0}
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn)
    (c : ℝ≥0∞) {f g : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) → PMF α}
    (hstep : ∀ A err,
      CloseTo (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))) (gpvSyndromeDist D A) err →
      CloseTo (f A) (g A) (c * err)) :
    CloseTo ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind f)
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind g)
      (c * ε_syn) := by
  let μ := PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
  let err : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) → ℝ≥0∞ := fun A =>
    ENNReal.ofReal (dist (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))) (gpvSyndromeDist D A))
  have hbind : CloseTo (μ.bind f) (μ.bind g) (∑' A, μ A * (c * err A)) :=
    CloseTo.bind_right_tsum μ fun A _ =>
      hstep A (err A) (closeTo_iff_ofReal_dist_le.mpr le_rfl)
  refine hbind.mono ?_
  calc ∑' A, μ A * (c * err A)
      = c * ∑' A, μ A * err A := by
          simp_rw [← mul_assoc, mul_comm _ c, mul_assoc, ENNReal.tsum_mul_left]
    _ ≤ c * ε_syn := mul_le_mul_of_nonneg_left (gpvSyndrome_err_tsum_le D hsyn) bot_le

private theorem gpvIBE_hop03_pointwise_le
    (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q_1 q_2)
    {ε_pre : ℝ≥0}
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support,
        CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (bit ev : Bool) (keys : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) × Trapdoor)
    (hkeys : keys ∈ (ProbComp.eval T.trapGen).support) :
    gpvIBEGameCore η keys.1 (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
        (fun u => ProbComp.eval (T.samplePre keys.2 u)) adv bit ev ≤
      min 1 (gpvIBEGameCore η keys.1 (gpvSyndromeDist D keys.1) (gpvCondPre D keys.1) adv bit ev +
        ((q_1 + q_2 + 1 : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (dist (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
            (gpvSyndromeDist D keys.1))) +
      ((q_1 + q_2 : ℕ) : ℝ≥0∞) * ε_pre := by
  let unifU := PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))
  let err := ENNReal.ofReal (dist unifU (gpvSyndromeDist D keys.1))
  let g0 := gpvIBEGameCore η keys.1 unifU (fun u => ProbComp.eval (T.samplePre keys.2 u)) adv bit
  let g3 := gpvIBEGameCore η keys.1 (gpvSyndromeDist D keys.1) (gpvCondPre D keys.1) adv bit
  have h01 := (gpvIBEGameCore_closeTo_hDist (η := η) keys.1 unifU (gpvSyndromeDist D keys.1)
    (fun u => ProbComp.eval (T.samplePre keys.2 u)) adv hq bit
    (closeTo_iff_ofReal_dist_le.mpr le_rfl)) {ev}
  have h12 := (gpvIBEGameCore_closeTo_kSampler (η := η) keys.1 (gpvSyndromeDist D keys.1)
    (fun u => ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1) adv hq bit
    (hpre keys hkeys)) {ev}
  simp only [PMF.toOuterMeasure_apply_singleton] at h01 h12
  rcases le_total 1 (g3 ev + ((q_1 + q_2 + 1 : ℕ) : ℝ≥0∞) * err) with h1 | h1
  · rw [min_eq_left h1]
    exact (PMF.coe_le_one g0 ev).trans le_self_add
  · rw [min_eq_right h1]
    calc g0 ev
        ≤ g3 ev + ((q_1 + q_2 : ℕ) : ℝ≥0∞) * ε_pre + ((q_1 + q_2 + 1 : ℕ) : ℝ≥0∞) * err :=
          h01.trans (add_le_add h12 le_rfl)
      _ = g3 ev + ((q_1 + q_2 + 1 : ℕ) : ℝ≥0∞) * err + ((q_1 + q_2 : ℕ) : ℝ≥0∞) * ε_pre := by
          ac_rfl

private theorem gpvIBE_hop03_apply_le
    (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q_1 q_2)
    {ε_keyGen ε_pre ε_syn : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support,
        CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn)
    (bit ev : Bool) :
    gpvIBEGame T η adv bit ev ≤ gpvIBEGame3 D η adv bit ev +
      (ε_keyGen : ℝ≥0∞) + ((q_1 + q_2 : ℕ) : ℝ≥0∞) * ε_pre +
      ((q_1 + q_2 + 1 : ℕ) : ℝ≥0∞) * ε_syn := by
  classical
  let μT := ProbComp.eval T.trapGen
  let unifA := PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
  let unifU := PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))
  let err (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) : ℝ≥0∞ :=
    ENNReal.ofReal (dist unifU (gpvSyndromeDist D A))
  let g0 (keys : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) × Trapdoor) :=
    gpvIBEGameCore η keys.1 unifU (fun u => ProbComp.eval (T.samplePre keys.2 u)) adv bit
  let g3 (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :=
    gpvIBEGameCore η A (gpvSyndromeDist D A) (gpvCondPre D A) adv bit
  let f (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) : ℝ≥0∞ :=
    min 1 (g3 A ev + ((q_1 + q_2 + 1 : ℕ) : ℝ≥0∞) * err A)
  have hpoint : ∀ keys, μT keys * g0 keys ev ≤
      μT keys * f keys.1 + μT keys * (((q_1 + q_2 : ℕ) : ℝ≥0∞) * ε_pre) := by
    intro keys
    by_cases hkeys : keys ∈ μT.support
    · have hle := gpvIBE_hop03_pointwise_le (η := η) T D adv hq hpre bit ev keys hkeys
      exact (mul_le_mul_of_nonneg_left hle bot_le).trans_eq (mul_add _ _ _)
    · have h0 : μT keys = 0 := (PMF.apply_eq_zero_iff _ _).mpr hkeys
      simp [h0]
  calc gpvIBEGame T η adv bit ev
      = ∑' keys, μT keys * g0 keys ev := PMF.bind_apply _ _ _
    _ ≤ ∑' keys, (μT keys * f keys.1 + μT keys * (((q_1 + q_2 : ℕ) : ℝ≥0∞) * ε_pre)) :=
        tsum_le_tsum hpoint
    _ = (∑' keys, μT keys * f keys.1) +
          (∑' keys, μT keys) * (((q_1 + q_2 : ℕ) : ℝ≥0∞) * ε_pre) := by
        rw [tsum_add, ENNReal.tsum_mul_right]
    _ = (∑' A, (μT.map Prod.fst) A * f A) + ((q_1 + q_2 : ℕ) : ℝ≥0∞) * ε_pre := by
        rw [PMF.tsum_map_mul, μT.tsum_coe, one_mul]
    _ ≤ ((∑' A, unifA A * f A) + ε_keyGen) + ((q_1 + q_2 : ℕ) : ℝ≥0∞) * ε_pre :=
        add_le_add (PMF.tsum_mul_le_add_of_closeTo hkey fun _ => min_le_left _ _) le_rfl
    _ ≤ (∑' A, unifA A * (g3 A ev + ((q_1 + q_2 + 1 : ℕ) : ℝ≥0∞) * err A)) + ε_keyGen +
          ((q_1 + q_2 : ℕ) : ℝ≥0∞) * ε_pre := by
        gcongr with A
        exact min_le_right _ _
    _ = gpvIBEGame3 D η adv bit ev + ε_keyGen + ((q_1 + q_2 : ℕ) : ℝ≥0∞) * ε_pre +
          ((q_1 + q_2 + 1 : ℕ) : ℝ≥0∞) * (∑' A, unifA A * err A) := by
        have hpull : (∑' A, unifA A * (((q_1 + q_2 + 1 : ℕ) : ℝ≥0∞) * err A)) =
            ((q_1 + q_2 + 1 : ℕ) : ℝ≥0∞) * ∑' A, unifA A * err A := by
          simp_rw [mul_left_comm (unifA _) _ _, ENNReal.tsum_mul_left]
        simp_rw [mul_add, tsum_add]
        rw [← PMF.bind_apply unifA g3 ev,
          show (unifA.bind g3) ev = gpvIBEGame3 D η adv bit ev from rfl, hpull]
        ac_rfl
    _ ≤ gpvIBEGame3 D η adv bit ev + ε_keyGen + ((q_1 + q_2 : ℕ) : ℝ≥0∞) * ε_pre +
          ((q_1 + q_2 + 1 : ℕ) : ℝ≥0∞) * ε_syn := by
        have herr := gpvSyndrome_err_tsum_le D hsyn
        gcongr

/-- Combined Hop 0 → 3 advantage bound replacing uniform `H`, `T.samplePre` on supported
syndromes `u ∈ (gpvSyndromeDist D keys.1).support`, and `T.trapGen`. -/
theorem gpvIBE_hop03_advantage_le
    (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q_1 q_2)
    {ε_keyGen ε_pre ε_syn : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support,
        CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn) :
    Game.advantage (gpvIBEGame T η adv false) (gpvIBEGame T η adv true) ≤
      Game.advantage (gpvIBEGame3 D η adv false) (gpvIBEGame3 D η adv true) +
        2 * ε_keyGen + 2 * ((q_1 + q_2 : ℕ) : ℝ≥0) * ε_pre +
        2 * ((q_1 + q_2 + 1 : ℕ) : ℝ≥0) * ε_syn := by
  let δ : ℝ≥0 := ε_keyGen + ((q_1 + q_2 : ℕ) : ℝ≥0) * ε_pre + ((q_1 + q_2 + 1 : ℕ) : ℝ≥0) * ε_syn
  have hadv (bit : Bool) :
      Game.advantage (gpvIBEGame T η adv bit) (gpvIBEGame3 D η adv bit) ≤ δ := by
    have ht : (gpvIBEGame T η adv bit) true ≤ (gpvIBEGame3 D η adv bit) true + (δ : ℝ≥0∞) :=
      (gpvIBE_hop03_apply_le (η := η) T D adv hq hkey hpre hsyn bit true).trans_eq
        (by
          push_cast [δ]
          ac_rfl)
    have hf : (gpvIBEGame T η adv bit) false ≤
        (gpvIBEGame3 D η adv bit) false + (δ : ℝ≥0∞) :=
      (gpvIBE_hop03_apply_le (η := η) T D adv hq hkey hpre hsyn bit false).trans_eq
        (by
          push_cast [δ]
          ac_rfl)
    have hrev : (gpvIBEGame3 D η adv bit) true ≤ (gpvIBEGame T η adv bit) true + (δ : ℝ≥0∞) := by
      have hsum0 := PMF.apply_true_add_apply_false (gpvIBEGame T η adv bit)
      have hsum3 := PMF.apply_true_add_apply_false (gpvIBEGame3 D η adv bit)
      refine (ENNReal.add_le_add_iff_right
        (PMF.apply_ne_top (gpvIBEGame3 D η adv bit) false)).mp ?_
      calc (gpvIBEGame3 D η adv bit) true + (gpvIBEGame3 D η adv bit) false
          = (gpvIBEGame T η adv bit) true + (gpvIBEGame T η adv bit) false := hsum3.trans hsum0.symm
        _ ≤ (gpvIBEGame T η adv bit) true + ((gpvIBEGame3 D η adv bit) false + δ) :=
            add_le_add le_rfl hf
        _ = ((gpvIBEGame T η adv bit) true + δ) + (gpvIBEGame3 D η adv bit) false := by ac_rfl
    simpa only [← NNReal.coe_le_coe, ENNReal.coe_toReal] using
      Game.advantage_le_of_apply_le ENNReal.coe_ne_top ht hrev
  have hchain :
      Game.advantage (gpvIBEGame T η adv false) (gpvIBEGame T η adv true) ≤
        δ + Game.advantage (gpvIBEGame3 D η adv false) (gpvIBEGame3 D η adv true) + δ := by
    game_trans [gpvIBEGame3 D η adv false, gpvIBEGame3 D η adv true] using
      [hadv false, le_rfl, hadv true]
  exact hchain.trans_eq (by ring)

end Hops03

/-! ### Game 4: Exact `(q_1 + 1)` Target-Slot Guessing -/

section Hop34

variable {n m w η q_1 : ℕ} {ID : Type} [DecidableEq ID]

/-- Game 4: Game 3 conditioned on independent uniform guess `iStar = gpvTargetSlot`. -/
@[expose] noncomputable def gpvIBEGame4 (D : PMF (Fin m → ℤ)) (η q_1 : ℕ)
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) : Game :=
  (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
    (PMF.uniformOfFintype (Fin (q_1 + 1))).bind fun iStar =>
      (ProbOracleComp.runWith (gpvIBEHandler (gpvSyndromeDist D A) (gpvCondPre D A))
        (adv.choose A) ⟨[], []⟩).bind fun (⟨idStar, m₀, m₁, st⟩, ⟨hCache₁, kCache₁⟩) =>
          (memoize (fun _ => gpvSyndromeDist D A) idStar hCache₁).bind fun (uStar, hCache₁') =>
            (ProbComp.eval (DualRegev.encrypt η ⟨A, uStar⟩ (if bit then m₁ else m₀))).bind fun ct =>
              (ProbOracleComp.runWith (gpvIBEHandler (gpvSyndromeDist D A) (gpvCondPre D A))
                (adv.guess st ct) ⟨hCache₁', kCache₁⟩).map fun (b, st₂) =>
                  decide (gpvTargetSlot q_1 (hCache₁.map Prod.fst) idStar = iStar) &&
                    if (st₂.kCache.lookup idStar).isSome then false else b

/-- Exact `(q_1 + 1)`-scaling between Game 3 and Game 4. -/
theorem gpvIBE_game3_eq_mul_game4 (D : PMF (Fin m → ℤ)) (adv : GPVIBEAdversary n m w ID) :
    Game.advantage (gpvIBEGame3 D η adv false) (gpvIBEGame3 D η adv true) =
      ((q_1 + 1 : ℕ) : ℝ≥0) *
        Game.advantage (gpvIBEGame4 D η q_1 adv false) (gpvIBEGame4 D η q_1 adv true) := by
  have hprob (bit : Bool) :
      Game.succProbability (gpvIBEGame4 D η q_1 adv bit) =
        (((q_1 + 1 : ℕ) : ℝ≥0)⁻¹) * Game.succProbability (gpvIBEGame3 D η adv bit) := by
    rw [← ENNReal.coe_inj, ENNReal.coe_mul, Game.coe_succProbability_ennreal,
      Game.coe_succProbability_ennreal, ENNReal.coe_inv (by positivity), ENNReal.coe_natCast]
    unfold gpvIBEGame4 gpvIBEGame3 gpvIBEGameCore
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun A => ?_
    rw [← mul_assoc, mul_comm ((q_1 + 1 : ℕ) : ℝ≥0∞)⁻¹, mul_assoc]
    congr 1
    rw [PMF.bind_comm, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun ⟨⟨idStar, m₀, m₁, st⟩, ⟨hCache₁, kCache₁⟩⟩ => ?_
    rw [← mul_assoc, mul_comm ((q_1 + 1 : ℕ) : ℝ≥0∞)⁻¹, mul_assoc]
    congr 1
    let slot := gpvTargetSlot q_1 (hCache₁.map Prod.fst) idStar
    let inner := (memoize (fun _ => gpvSyndromeDist D A) idStar hCache₁).bind
      fun (uStar, hCache₁') =>
        (ProbComp.eval (DualRegev.encrypt η ⟨A, uStar⟩ (if bit then m₁ else m₀))).bind fun ct =>
          (ProbOracleComp.runWith (gpvIBEHandler (gpvSyndromeDist D A) (gpvCondPre D A))
            (adv.guess st ct) ⟨hCache₁', kCache₁⟩).map fun (b, st₂) =>
              if (st₂.kCache.lookup idStar).isSome then false else b
    have hcomm :
        ((PMF.uniformOfFintype (Fin (q_1 + 1))).bind fun iStar =>
          (memoize (fun _ => gpvSyndromeDist D A) idStar hCache₁).bind fun (uStar, hCache₁') =>
            (ProbComp.eval (DualRegev.encrypt η ⟨A, uStar⟩ (if bit then m₁ else m₀))).bind fun ct =>
              (ProbOracleComp.runWith (gpvIBEHandler (gpvSyndromeDist D A) (gpvCondPre D A))
                (adv.guess st ct) ⟨hCache₁', kCache₁⟩).map fun (b, st₂) =>
                  decide (slot = iStar) &&
                    if (st₂.kCache.lookup idStar).isSome then false else b) true =
        ((PMF.uniformOfFintype (Fin (q_1 + 1))).bind fun iStar =>
          inner.map fun r => decide (slot = iStar) && r) true := by
      congr 1
      refine PMF.bind_congr_on_support _ _ _ fun iStar _ => ?_
      simp [inner, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [hcomm, PMF.bind_apply, tsum_eq_single slot]
    · simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, decide_true, Bool.true_and]
      rw [show (fun r : Bool => r) = id from rfl, PMF.map_id]
    · intro iStar hi
      simp [decide_eq_false (Ne.symm hi)]
  apply NNReal.eq
  have hpos : (0 : ℝ) < ((q_1 + 1 : ℕ) : ℝ) := by positivity
  rw [Game.coe_advantage, NNReal.coe_mul, Game.coe_advantage, hprob false, hprob true,
    NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hpos.le), ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

end Hop34

end Cslib.Crypto.GPVIBE
