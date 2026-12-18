/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GPVIBE.IBESim
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag

import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# GPV '08 IBE Active-Abort and Target-Slot Pre-Sampling Hops (Games 4 → 4a → PreSlot)

This module proves the exact game equivalences transforming the target-slot guessing game
`gpvIBEGame4` into the pre-sampled target-slot game `gpvIBEGamePreSlot` for the Dual-Regev IBE
reduction ([GentryPeikertVaikuntanathan2008]):

1. `gpvIBE_game4_eq_game4a`: replaces passive tracking of target-identity extraction with active
   abort (`gpvGame4aHandler2`).
2. `gpvIBE_game4a_eq_preSlot`: pre-samples the target-slot digest `uSlot` up front and plugs it
   into slot `iStar` via `gpvGame4bHandler1`.

Concrete `gpvMPTrapdoorIdeal` instantiation (#13801 item 2) and source-checked
`CslibFrontierResults/` registration (#13801 item 3) are deferred in #13801 alongside #6861,
#1213, and #640.
(Bibliographic metadata only was checked; the full source PDF for the IBE construction was not
inspected locally.)

## Main definitions

* `Cslib.Crypto.GPVIBE.gpvGame4aHandler2`, `Cslib.Crypto.GPVIBE.gpvGame4bHandler1`: active-abort
  and target-slot pre-sampling oracle handlers.
* `Cslib.Crypto.GPVIBE.gpvIBEGame4a`, `Cslib.Crypto.GPVIBE.gpvIBEGamePreSlot`: active-abort and
  pre-sampled target-slot games.

## Main results

* `Cslib.Crypto.GPVIBE.gpvTargetSlot_target_spec`: cache lookup spec for an active target slot.
* `Cslib.Crypto.GPVIBE.gpvIBE_game4_eq_game4a`: exact equality between `gpvIBEGame4` and
  `gpvIBEGame4a`.
* `Cslib.Crypto.GPVIBE.gpvIBE_game4a_eq_preSlot`: exact equality between `gpvIBEGame4a` and
  `gpvIBEGamePreSlot`.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008]
-/

public section

namespace Cslib.Crypto.GPVIBE

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.DualRegev Cslib.Crypto.GPVSignature
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### Identical-Until-Bad Simulation Helper -/

section AbortMask

private theorem gpvRunWith_bind_eq_of_identicalUntilBad {ι σ α β : Type} {spec : ι → Type}
    {h₁ h₂ : (q : ι) → StateT (σ × Bool) PMF (spec q)}
    (hid : ProbOracleComp.IdenticalUntilBad h₁ h₂ OracleComp.FlagBad)
    (prog : ProbOracleComp spec α) (s : σ) (post : α × (σ × Bool) → PMF β)
    (c : PMF β) (hc : ∀ a s', post (a, (s', true)) = c) :
    (ProbOracleComp.runWith h₁ prog (s, false)).bind post =
      (ProbOracleComp.runWith h₂ prog (s, false)).bind post := by
  classical
  ext y
  let μ₁ := ProbOracleComp.runWith h₁ prog (s, false)
  let μ₂ := ProbOracleComp.runWith h₂ prog (s, false)
  have hsplit (μ : PMF (α × (σ × Bool))) :
      (μ.bind post) y =
        (∑' p : α × (σ × Bool), match p with
          | (a, (s', b')) => if b' = false then μ (a, (s', b')) * post (a, (s', b')) y else 0) +
          μ.toOuterMeasure {x | OracleComp.FlagBad x.2} * c y := by
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right, ← tsum_add]
    refine tsum_congr fun ⟨a, s', b'⟩ => ?_
    cases b' with
    | false => simp [OracleComp.FlagBad]
    | true => simp [OracleComp.FlagBad, hc a s']
  rw [hsplit μ₁, hsplit μ₂, hid.bad_eq prog (s, false)]
  congr 1
  refine tsum_congr fun ⟨a, s', b'⟩ => ?_
  cases b' with
  | false =>
    simp only [μ₁, μ₂, ↓reduceIte,
      hid.run_apply prog (s, false) a (s', false) (by simp [OracleComp.FlagBad])]
  | true => simp

end AbortMask

/-! ### Active-Abort and Target-Slot Pre-Sampling Games -/

section Hops4PreSlot

variable {n m w η q_1 : ℕ} {ID : Type} [DecidableEq ID]

private noncomputable def gpvGame4PassiveStep (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (abFn : List (ID × (Fin n → ZMod (2 ^ w))) → ID → Bool) :
    (q : ID ⊕ ID) → GPVIBEState n m w ID →
      PMF (GPVIBEOracleSpec n m w ID q × (GPVIBEState n m w ID × Bool))
  | .inl id => fun ⟨hCache, kCache⟩ =>
    (memoize (fun _ => hDist) id hCache).bind fun (u, hCache') =>
      match kCache.lookup id with
      | some e => PMF.pure (e, (⟨hCache', kCache⟩, abFn hCache' id))
      | none => (kSampler u).map fun e => (e, (⟨hCache', (id, e) :: kCache⟩, abFn hCache' id))
  | .inr id => fun ⟨hCache, kCache⟩ =>
    (memoize (fun _ => hDist) id hCache).map fun (u, hCache') =>
      (u, (⟨hCache', kCache⟩, false))

private noncomputable def gpvGame4PassiveHandler (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (abFn : List (ID × (Fin n → ZMod (2 ^ w))) → ID → Bool) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q) :=
  OracleComp.withBadFlag (gpvGame4PassiveStep hDist kSampler abFn)

private noncomputable abbrev gpvGame4PassiveHandler1
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1)) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q) :=
  gpvGame4PassiveHandler hDist kSampler (fun hCache' id => gpvIsTargetKey hCache' iStar id)

private noncomputable def gpvGame4aHandler1
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1)) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q) :=
  OracleComp.withBadFlag fun
    | .inl id => fun ⟨hCache, kCache⟩ =>
      (memoize (fun _ => hDist) id hCache).bind fun (u, hCache') =>
        if gpvIsTargetKey hCache' iStar id then
          PMF.pure (0, (⟨hCache', kCache⟩, true))
        else
          match kCache.lookup id with
          | some e => PMF.pure (e, (⟨hCache', kCache⟩, false))
          | none => (kSampler u).map fun e => (e, (⟨hCache', (id, e) :: kCache⟩, false))
    | .inr id => fun ⟨hCache, kCache⟩ =>
      (memoize (fun _ => hDist) id hCache).map fun (u, hCache') =>
        (u, (⟨hCache', kCache⟩, false))

private noncomputable abbrev gpvGame4PassiveHandler2
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (idStar : ID) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q) :=
  gpvGame4PassiveHandler hDist kSampler (fun _ id => decide (id = idStar))

/-- Active-abort stage-2 handler for Game 4a / PreSlot. -/
@[expose] noncomputable def gpvGame4aHandler2
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (idStar : ID) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q) :=
  OracleComp.withBadFlag fun
    | .inl id => fun ⟨hCache, kCache⟩ =>
      if id = idStar then
        PMF.pure (0, (⟨hCache, kCache⟩, true))
      else
        (memoize (fun _ => hDist) id hCache).bind fun (u, hCache') =>
          match kCache.lookup id with
          | some e => PMF.pure (e, (⟨hCache', kCache⟩, false))
          | none => (kSampler u).map fun e => (e, (⟨hCache', (id, e) :: kCache⟩, false))
    | .inr id => fun ⟨hCache, kCache⟩ =>
      (memoize (fun _ => hDist) id hCache).map fun (u, hCache') =>
        (u, (⟨hCache', kCache⟩, false))

/-- Pre-sampled target-slot stage-1 handler plugging `uSlot` at slot `iStar`. -/
@[expose] noncomputable def gpvGame4bHandler1
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (uSlot : Fin n → ZMod (2 ^ w)) (iStar : Fin (q_1 + 1)) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q)
  | .inl id => fun (⟨hCache, kCache⟩, aborted) =>
    match hCache.lookup id with
    | some u =>
      if gpvIsTargetKey hCache iStar id then
        PMF.pure (0, (⟨hCache, kCache⟩, true))
      else
        match kCache.lookup id with
        | some e => PMF.pure (e, (⟨hCache, kCache⟩, aborted))
        | none => (kSampler u).map fun e => (e, (⟨hCache, (id, e) :: kCache⟩, aborted))
    | none =>
      if hCache.length = iStar.val then
        PMF.pure (0, (⟨(id, uSlot) :: hCache, kCache⟩, true))
      else
        hDist.bind fun u =>
          match kCache.lookup id with
          | some e => PMF.pure (e, (⟨(id, u) :: hCache, kCache⟩, aborted))
          | none =>
            (kSampler u).map fun e => (e, (⟨(id, u) :: hCache, (id, e) :: kCache⟩, aborted))
  | .inr id => fun (⟨hCache, kCache⟩, aborted) =>
    match hCache.lookup id with
    | some u => PMF.pure (u, (⟨hCache, kCache⟩, aborted))
    | none =>
      if hCache.length = iStar.val then
        PMF.pure (uSlot, (⟨(id, uSlot) :: hCache, kCache⟩, aborted))
      else
        hDist.map fun u => (u, (⟨(id, u) :: hCache, kCache⟩, aborted))

/-- Game 4a: active-abort version of Game 4. -/
noncomputable def gpvIBEGame4a (D : PMF (Fin m → ℤ)) (η q_1 : ℕ)
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) : Game :=
  (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
    (PMF.uniformOfFintype (Fin (q_1 + 1))).bind fun iStar =>
      (ProbOracleComp.runWith (gpvGame4aHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) iStar)
        (adv.choose A) (⟨[], []⟩, false)).bind
        fun (⟨idStar, m₀, m₁, st⟩, (⟨hCache₁, kCache₁⟩, ab₁)) =>
          if ab₁ || !decide (gpvTargetSlot q_1 (hCache₁.map Prod.fst) idStar = iStar) then
            PMF.pure false
          else
            (memoize (fun _ => gpvSyndromeDist D A) idStar hCache₁).bind fun (uStar, hCache₁') =>
              (ProbComp.eval (DualRegev.encrypt η ⟨A, uStar⟩ (if bit then m₁ else m₀))).bind
                fun ct =>
                  (ProbOracleComp.runWith
                    (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar)
                    (adv.guess st ct) (⟨hCache₁', kCache₁⟩, false)).map
                    fun (b, (_, ab₂)) => if ab₂ then false else b

/-- Pre-sampled target-slot game parameterized by the slot digest distribution `uDist`. -/
@[expose] noncomputable def gpvIBEGamePreSlot (D : PMF (Fin m → ℤ)) (η q_1 : ℕ)
    (uDist : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) → PMF (Fin n → ZMod (2 ^ w)))
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) : Game :=
  (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
    (uDist A).bind fun uSlot =>
      (PMF.uniformOfFintype (Fin (q_1 + 1))).bind fun iStar =>
        (ProbOracleComp.runWith
          (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar)
          (adv.choose A) (⟨[], []⟩, false)).bind
          fun (⟨idStar, m₀, m₁, st⟩, (⟨hCache₁, kCache₁⟩, ab₁)) =>
            if ab₁ || !decide (gpvTargetSlot q_1 (hCache₁.map Prod.fst) idStar = iStar) then
              PMF.pure false
            else
              let hCache₁' :=
                match hCache₁.lookup idStar with
                | some _ => hCache₁
                | none => (idStar, uSlot) :: hCache₁
              (ProbComp.eval (DualRegev.encrypt η ⟨A, uSlot⟩ (if bit then m₁ else m₀))).bind
                fun ct =>
                  (ProbOracleComp.runWith
                    (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar)
                    (adv.guess st ct) (⟨hCache₁', kCache₁⟩, false)).map
                    fun (b, (_, ab₂)) => if ab₂ then false else b

private def GPVPassiveInv1 (iStar : Fin (q_1 + 1)) (p : GPVIBEState n m w ID × Bool) : Prop :=
  (p.1.hCache.map Prod.fst).Nodup ∧
  (∀ id, (p.1.kCache.lookup id).isSome = true → (p.1.hCache.lookup id).isSome = true) ∧
  (p.2 = true ↔
    ∃ id, gpvIsTargetKey p.1.hCache iStar id = true ∧ (p.1.kCache.lookup id).isSome = true)

private theorem gpvGame4PassiveHandler_mem (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (abFn : List (ID × (Fin n → ZMod (2 ^ w))) → ID → Bool)
    {q : ID ⊕ ID} {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    {kCache : List (ID × (Fin m → ℤ))} {ab : Bool} {a h' k' ab'}
    (hm : (a, (⟨h', k'⟩, ab')) ∈
      (gpvGame4PassiveHandler hDist kSampler abFn q (⟨hCache, kCache⟩, ab)).support) :
    ∃ (id : ID) (u : Fin n → ZMod (2 ^ w)),
      (u, h') ∈ (memoize (fun _ => hDist) id hCache).support ∧
      ((k' = kCache ∧ ab' = ab) ∨
        ((k' = kCache ∧ (kCache.lookup id).isSome = true ∨ ∃ e, k' = (id, e) :: kCache) ∧
          ab' = (ab || abFn h' id))) := by
  rw [gpvGame4PassiveHandler, OracleComp.withBadFlag, PMF.mem_support_map_iff] at hm
  rcases hm with ⟨⟨a₀, s₀, b₀⟩, hm₀, heq⟩
  cases heq
  cases q with
  | inr id =>
    dsimp only [gpvGame4PassiveStep] at hm₀
    rw [PMF.mem_support_map_iff] at hm₀
    rcases hm₀ with ⟨⟨u, h0⟩, hms, h1⟩
    cases h1
    exact ⟨id, u, hms, Or.inl ⟨rfl, Bool.or_false ab⟩⟩
  | inl id =>
    dsimp only [gpvGame4PassiveStep] at hm₀
    rw [PMF.mem_support_bind_iff] at hm₀
    rcases hm₀ with ⟨⟨u, h0⟩, hms, hkstep⟩
    cases hkl : kCache.lookup id <;> rw [hkl] at hkstep
    · rw [PMF.mem_support_map_iff] at hkstep
      rcases hkstep with ⟨e, _, h1⟩
      cases h1
      exact ⟨id, u, hms, Or.inr ⟨Or.inr ⟨_, rfl⟩, rfl⟩⟩
    · rw [PMF.mem_support_pure_iff] at hkstep
      cases hkstep
      exact ⟨id, u, hms, Or.inr ⟨Or.inl ⟨rfl, by simp [hkl]⟩, rfl⟩⟩

private theorem gpvPassiveInv1_preserve (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    (q : ID ⊕ ID) (p : GPVIBEState n m w ID × Bool) (hp : GPVPassiveInv1 iStar p)
    (a : GPVIBEOracleSpec n m w ID q) (p' : GPVIBEState n m w ID × Bool)
    (hm : (a, p') ∈ (gpvGame4PassiveHandler1 hDist kSampler iStar q p).support) :
    GPVPassiveInv1 iStar p' := by
  rcases p with ⟨⟨hCache, kCache⟩, ab⟩
  rcases p' with ⟨⟨h', k'⟩, ab'⟩
  obtain ⟨hnd, hsub, hiff⟩ := hp
  obtain ⟨id, u, hstep, hk_case⟩ := gpvGame4PassiveHandler_mem hDist kSampler _ hm
  have hnd' := RandomOracle.nodup_fst_of_mem_support_memoize (fun _ => hDist) id hnd hstep
  obtain ⟨hlk_id, hmono_lk, -⟩ :=
    RandomOracle.mem_support_memoize_lookup (fun _ => hDist) id hstep
  have hg := (RandomOracle.mem_support_memoize_iff (fun _ => hDist) id hCache (u, h')).mp hstep
  dsimp only at hg
  have hsub_h {x} (hx : (hCache.lookup x).isSome = true) : (h'.lookup x).isSome = true := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hx
    simp [hmono_lk x v hv]
  have htar_m {x} (hx : gpvIsTargetKey hCache iStar x = true) :
      gpvIsTargetKey h' iStar x = true := by
    rcases hg with ⟨_, heq⟩ | ⟨_, _, heq⟩
    · exact heq ▸ hx
    · exact heq ▸ gpvIsTargetKey_mono_cons _ hx
  have htar_ne {x} (hne : x ≠ id) : gpvIsTargetKey h' iStar x = gpvIsTargetKey hCache iStar x := by
    rcases hg with ⟨_, heq⟩ | ⟨_, _, heq⟩
    · rw [heq]
    · exact heq ▸ gpvIsTargetKey_cons_ne hne u iStar
  rcases hk_case with ⟨rfl, rfl⟩ | ⟨hk_only, rfl⟩
  · refine ⟨hnd', fun x hx => hsub_h (hsub x hx), ⟨fun hab => ?_, fun ⟨x, ht, hk⟩ => ?_⟩⟩
    · obtain ⟨x, ht, hk⟩ := hiff.mp hab
      exact ⟨x, htar_m ht, hk⟩
    · by_cases hxeq : x = id
      · rcases hg with ⟨_, heq⟩ | ⟨hnone, _, heq⟩
        · exact hiff.mpr ⟨x, heq ▸ ht, hk⟩
        · exact absurd (hsub x hk) (by simp [hxeq, hnone])
      · exact hiff.mpr ⟨x, (htar_ne hxeq) ▸ ht, hk⟩
  · have hk_ne {x} (hne : x ≠ id) : k'.lookup x = kCache.lookup x := by
      rcases hk_only with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · rfl
      · simp [List.lookup_cons_eq_ite, hne]
    refine ⟨hnd', fun x hx => ?_, ⟨fun hab => ?_, fun ⟨x, ht, hk⟩ => ?_⟩⟩
    · by_cases hxeq : x = id
      · subst hxeq
        simp [hlk_id]
      · exact hsub_h (hsub x ((hk_ne hxeq) ▸ hx))
    · rcases Bool.or_eq_true_iff.mp hab with hab | htar
      · obtain ⟨x, ht, hk⟩ := hiff.mp hab
        refine ⟨x, htar_m ht, ?_⟩
        rcases hk_only with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hk
        · rw [List.lookup_cons_eq_ite]
          split_ifs <;> simp [hk]
      · rcases hk_only with ⟨rfl, hs⟩ | ⟨_, rfl⟩ <;> exact ⟨id, htar, by simp [*]⟩
    · by_cases hxeq : x = id
      · exact Bool.or_eq_true_iff.mpr (Or.inr (hxeq ▸ ht))
      · exact Bool.or_eq_true_iff.mpr
          (Or.inl (hiff.mpr ⟨x, (htar_ne hxeq) ▸ ht, (hk_ne hxeq) ▸ hk⟩))

private theorem gpvGame4a1_identicalUntilBad (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1)) :
    ProbOracleComp.IdenticalUntilBad
      (gpvGame4PassiveHandler1 (ID := ID) hDist kSampler iStar)
      (gpvGame4aHandler1 (ID := ID) hDist kSampler iStar) OracleComp.FlagBad := by
  dsimp only [gpvGame4PassiveHandler1, gpvGame4PassiveHandler, gpvGame4aHandler1]
  refine ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun q ⟨hC, kC⟩ a ⟨h', k'⟩ => ?_
  dsimp only [gpvGame4PassiveStep]
  cases q with
  | inr id => rfl
  | inl id =>
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun (u, h0) => ?_
    congr 1
    by_cases htar : gpvIsTargetKey h0 iStar id = true
    · simp only [htar, ↓reduceIte, PMF.pure_apply, Prod.mk.injEq, Bool.false_eq_true, and_false]
      cases kC.lookup id <;> simp [PMF.map_apply]
    · simp only [htar, Bool.false_eq_true, ↓reduceIte]

private theorem gpvGame4a2_identicalUntilBad (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (idStar : ID) :
    ProbOracleComp.IdenticalUntilBad
      (gpvGame4PassiveHandler2 hDist kSampler idStar)
      (gpvGame4aHandler2 hDist kSampler idStar) OracleComp.FlagBad := by
  dsimp only [gpvGame4PassiveHandler2, gpvGame4PassiveHandler, gpvGame4aHandler2]
  refine ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun q ⟨hC, kC⟩ a ⟨h', k'⟩ => ?_
  dsimp only [gpvGame4PassiveStep]
  cases q with
  | inr id => rfl
  | inl id =>
    by_cases hid : id = idStar
    · simp only [hid, ↓reduceIte, PMF.pure_apply, Prod.mk.injEq, Bool.false_eq_true, and_false]
      rw [PMF.apply_eq_zero_iff, PMF.mem_support_bind_iff]
      rintro ⟨⟨u, h0⟩, -, hk⟩
      cases hkl : kC.lookup idStar <;> rw [hkl] at hk <;> supp_cases hk [pmf_norm]
    · simp only [hid, ↓reduceIte, decide_false]
      rfl

private theorem gpvStage2_passive_inv (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (idStar : ID)
    (st₀ : GPVIBEState n m w ID) (hnot : (st₀.kCache.lookup idStar).isSome = false)
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) Bool) {b st' ab'}
    (hm : (b, (st', ab')) ∈ (ProbOracleComp.runWith
      (gpvGame4PassiveHandler2 hDist kSampler idStar) prog (st₀, false)).support) :
    ab' = (st'.kCache.lookup idStar).isSome :=
  ProbOracleComp.runWith_invariant (gpvGame4PassiveHandler2 hDist kSampler idStar)
    (fun p : GPVIBEState n m w ID × Bool => p.2 = (p.1.kCache.lookup idStar).isSome)
    (fun q ⟨⟨hC, kC⟩, ab⟩ heq a ⟨⟨h', k'⟩, ab''⟩ hstep => by
      dsimp only at heq ⊢
      obtain ⟨id, -, -, ⟨rfl, rfl⟩ | ⟨hkc, rfl⟩⟩ :=
        gpvGame4PassiveHandler_mem hDist kSampler _ hstep
      · simpa using heq
      · rcases hkc with ⟨rfl, hsome⟩ | ⟨e, rfl⟩
        · by_cases hid : id = idStar
          · subst hid
            simp only [decide_true, Bool.or_true, hsome]
          · simp only [hid, decide_false, Bool.or_false, heq]
        · by_cases hid : id = idStar
          · subst hid
            simp only [List.lookup_cons_eq_ite, ↓reduceIte, Option.isSome_some, decide_true,
              Bool.or_true]
          · simp only [hid, decide_false, Bool.or_false, heq, List.lookup_cons_eq_ite,
              Ne.symm hid, ↓reduceIte])
    prog (st₀, false) hnot.symm b (st', ab') hm

private theorem gpvGame4Passive_proj {α : Type} (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (abFn : List (ID × (Fin n → ZMod (2 ^ w))) → ID → Bool)
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) α) (st₀ : GPVIBEState n m w ID) :
    (ProbOracleComp.runWith (gpvGame4PassiveHandler hDist kSampler abFn) prog
        (st₀, false)).map (Prod.map id Prod.fst) =
      ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) prog st₀ :=
  ProbOracleComp.runWith_withBadFlag_map_fst (gpvGame4PassiveStep hDist kSampler abFn)
    (gpvIBEHandler hDist kSampler) (fun q ⟨hC, kC⟩ => by
      cases q with
      | inl id =>
        simp only [gpvGame4PassiveStep, gpvIBEHandler, PMF.map_bind]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨u, h'⟩ _ => ?_
        cases kC.lookup id <;> simp [PMF.map_comp, Function.comp_def]
      | inr id =>
        simp [gpvGame4PassiveStep, gpvIBEHandler, PMF.map_comp, Function.comp_def])
    prog st₀ false

private theorem gpvStage2_eq_abort (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (idStar : ID)
    (st₀ : GPVIBEState n m w ID) (hnot : (st₀.kCache.lookup idStar).isSome = false)
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) Bool) :
    (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) prog st₀).map
        (fun (b, st₂) => if (st₂.kCache.lookup idStar).isSome then false else b) =
      (ProbOracleComp.runWith (gpvGame4aHandler2 hDist kSampler idStar) prog (st₀, false)).map
        (fun (b, (_, ab₂)) => if ab₂ then false else b) := by
  have h1 : (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) prog st₀).map
      (fun (b, st₂) => if (st₂.kCache.lookup idStar).isSome then false else b) =
      (ProbOracleComp.runWith (gpvGame4PassiveHandler2 hDist kSampler idStar) prog
        (st₀, false)).map (fun (b, (_, ab₂)) => if ab₂ then false else b) := by
    rw [← gpvGame4Passive_proj hDist kSampler (fun _ id => decide (id = idStar)) prog st₀,
      PMF.map_comp]
    simp only [PMF.map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨b, st', ab'⟩ hm => ?_
    simp only [Prod.map_apply, id_eq, gpvStage2_passive_inv hDist kSampler idStar st₀ hnot prog hm]
  rw [h1]
  simpa only [PMF.map, Function.comp_def] using gpvRunWith_bind_eq_of_identicalUntilBad
    (gpvGame4a2_identicalUntilBad hDist kSampler idStar) prog st₀
    (fun (b, (_, ab₂)) => PMF.pure (if ab₂ then false else b)) (PMF.pure false)
    (fun _ _ => rfl)

private theorem gpvStage2_eq_false_of_extracted (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (idStar : ID)
    (st₀ : GPVIBEState n m w ID) (hk₀ : (st₀.kCache.lookup idStar).isSome = true)
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) Bool) :
    (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) prog st₀).map
        (fun (b, st₂) => if (st₂.kCache.lookup idStar).isSome then false else b) =
      PMF.pure false := by
  simp only [PMF.map, Function.comp_def]
  refine (PMF.bind_congr_on_support _ _ _ fun ⟨b, st₂⟩ hm => ?_).trans (PMF.bind_const _ _)
  simp [ProbOracleComp.runWith_invariant (gpvIBEHandler hDist kSampler)
    (fun st : GPVIBEState n m w ID => (st.kCache.lookup idStar).isSome = true)
    (fun q ⟨hC, kC⟩ hs a ⟨h', k'⟩ hst => by
      cases q with
      | inl id =>
        supp_cases hst [gpvIBEHandler] with ⟨⟨u, h1⟩, -, hk⟩
        cases hkl : kC.lookup id with
        | none =>
          rw [hkl] at hk
          supp_cases hk [pmf_norm]
          rw [List.lookup_cons_eq_ite]
          split_ifs <;> simp [hs]
        | some _ =>
          rw [hkl] at hk
          supp_cases hk [pmf_norm]
          exact hs
      | inr id =>
        supp_cases hst [gpvIBEHandler] with ⟨⟨u, h1⟩, -, -, -, -, rfl⟩
        exact hs)
    prog st₀ hk₀ b st₂ hm]

private theorem gpvGame4Passive_hCache_len_le (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    {α : Type} {prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) α}
    (hq : prog.IsQueryBounded q_1) {a hC₁ kC₁ ab₁}
    (hm : (a, (⟨hC₁, kC₁⟩, ab₁)) ∈
      (ProbOracleComp.runWith (gpvGame4PassiveHandler1 hDist kSampler iStar)
        prog (⟨[], []⟩, false)).support) :
    hC₁.length ≤ q_1 := by
  have hle := ProbOracleComp.IsCostBounded.measure_runWith_le hq
    (gpvGame4PassiveHandler1 hDist kSampler iStar) (fun p => p.1.hCache.length)
    (fun q ⟨⟨hC, kC⟩, ab⟩ a ⟨⟨h', k'⟩, ab'⟩ hs => by
      obtain ⟨id, u, hstep, -⟩ := gpvGame4PassiveHandler_mem hDist kSampler _ hs
      exact RandomOracle.length_le_of_mem_support_memoize _ id hC hstep) hm
  simpa using hle

private theorem gpvGame4_stage1_post_eq (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (iStar : Fin (q_1 + 1)) {idStar m₀ m₁ st hC₁ kC₁ ab₁}
    (hinv : GPVPassiveInv1 iStar (⟨hC₁, kC₁⟩, ab₁)) (hlen : hC₁.length ≤ q_1) :
    ((memoize (fun _ => gpvSyndromeDist D A) idStar hC₁).bind fun (uStar, hC₁') =>
        (ProbComp.eval (DualRegev.encrypt η ⟨A, uStar⟩ (if bit then m₁ else m₀))).bind fun ct =>
          (ProbOracleComp.runWith (gpvIBEHandler (gpvSyndromeDist D A) (gpvCondPre D A))
            (adv.guess st ct) ⟨hC₁', kC₁⟩).map fun (b, st₂) =>
              decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar) &&
                if (st₂.kCache.lookup idStar).isSome then false else b) =
      (if ab₁ || !decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar) then
        PMF.pure false
      else
        (memoize (fun _ => gpvSyndromeDist D A) idStar hC₁).bind fun (uStar, hC₁') =>
          (ProbComp.eval (DualRegev.encrypt η ⟨A, uStar⟩ (if bit then m₁ else m₀))).bind fun ct =>
            (ProbOracleComp.runWith
              (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar)
              (adv.guess st ct) (⟨hC₁', kC₁⟩, false)).map fun (b, (_, ab₂)) =>
                if ab₂ then false else b) := by
  let hD := gpvSyndromeDist D A
  let kS := gpvCondPre D A
  by_cases hslot : gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar
  · obtain ⟨hnd₁, hmem₁, hiff₁⟩ := hinv
    cases ab₁ with
    | true =>
      simp only [hslot, decide_true, Bool.not_true, Bool.or_false, ↓reduceIte]
      obtain ⟨id₀, htar₀, hk₀⟩ := hiff₁.mp rfl
      have hid_eq : idStar = id₀ := by
        rcases (gpvTargetSlot_eq_iff_isTargetKey hnd₁ hlen iStar idStar).mp hslot with
          ⟨hlt, htar⟩ | ⟨hq1, _⟩
        · unfold gpvIsTargetKey at htar htar₀
          rw [dite_eq_left hlt] at htar htar₀
          exact (of_decide_eq_true htar).symm.trans (of_decide_eq_true htar₀)
        · unfold gpvIsTargetKey at htar₀
          by_cases hlt : iStar.val < hC₁.length
          · omega
          · rw [dite_eq_right hlt] at htar₀
            cases htar₀
      subst hid_eq
      exact (PMF.bind_congr_on_support _ _ _ fun ⟨_, h'⟩ _ =>
        (PMF.bind_congr_on_support _ _ _ fun ct _ =>
          gpvStage2_eq_false_of_extracted hD kS idStar ⟨h', kC₁⟩ hk₀ (adv.guess st ct)).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    | false =>
      simp only [hslot, decide_true, Bool.false_or, Bool.not_true, Bool.true_and]
      have hk_none : (kC₁.lookup idStar).isSome = false := by
        rcases (gpvTargetSlot_eq_iff_isTargetKey hnd₁ hlen iStar idStar).mp hslot with
          ⟨_, htar⟩ | ⟨_, hnone⟩
        · cases hk1 : (kC₁.lookup idStar).isSome
          · rfl
          · exact absurd (hiff₁.mpr ⟨idStar, htar, hk1⟩) Bool.noConfusion
        · cases hk1 : (kC₁.lookup idStar).isSome
          · rfl
          · exact absurd (hmem₁ idStar hk1) (by simp [hnone])
      exact PMF.bind_congr_on_support _ _ _ fun ⟨_, h'⟩ _ =>
        PMF.bind_congr_on_support _ _ _ fun ct _ =>
          gpvStage2_eq_abort hD kS idStar ⟨h', kC₁⟩ hk_none (adv.guess st ct)
  · have hf : decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar) = false :=
      decide_eq_false hslot
    cases ab₁ <;>
      (simp only [hf, Bool.not_false, Bool.or_true, ↓reduceIte, Bool.false_and]
       exact (PMF.bind_congr_on_support _ _ _ fun ⟨_, h'⟩ _ =>
         (PMF.bind_congr_on_support _ _ _ fun ct _ => PMF.map_const _ false).trans
         (PMF.bind_const _ _)).trans (PMF.bind_const _ _))

/-- Exact equivalence between Game 4 and active-abort Game 4a. -/
theorem gpvIBE_game4_eq_game4a (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq₁ : ∀ A, (adv.choose A).IsQueryBounded q_1) (bit : Bool) :
    gpvIBEGame4 D η q_1 adv bit = gpvIBEGame4a D η q_1 adv bit := by
  unfold gpvIBEGame4 gpvIBEGame4a
  refine PMF.bind_congr_on_support _ _ _ fun A _ =>
    PMF.bind_congr_on_support _ _ _ fun iStar _ => ?_
  let hD := gpvSyndromeDist D A
  let kS := gpvCondPre D A
  let post : GPVIBEChallenge ID × (GPVIBEState n m w ID × Bool) → PMF Bool
    | (⟨idS, m0, m1, st⟩, (⟨h1, k1⟩, ab₁)) =>
      if ab₁ || !decide (gpvTargetSlot q_1 (h1.map Prod.fst) idS = iStar) then PMF.pure false
      else (memoize (fun _ => hD) idS h1).bind fun (uStar, h1') =>
        (ProbComp.eval (DualRegev.encrypt η ⟨A, uStar⟩ (if bit then m1 else m0))).bind fun ct =>
          (ProbOracleComp.runWith (gpvGame4aHandler2 hD kS idS)
            (adv.guess st ct) (⟨h1', k1⟩, false)).map fun (b, (_, ab₂)) =>
              if ab₂ then false else b
  have hL :
      (ProbOracleComp.runWith (gpvIBEHandler hD kS) (adv.choose A) ⟨[], []⟩).bind
        (fun (⟨idStar, m₀, m₁, st⟩, ⟨hC₁, kC₁⟩) =>
          (memoize (fun _ => hD) idStar hC₁).bind fun (uStar, hC₁') =>
            (ProbComp.eval (DualRegev.encrypt η ⟨A, uStar⟩ (if bit then m₁ else m₀))).bind fun ct =>
              (ProbOracleComp.runWith (gpvIBEHandler hD kS) (adv.guess st ct) ⟨hC₁', kC₁⟩).map
                fun (b, st₂) => decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar) &&
                  if (st₂.kCache.lookup idStar).isSome then false else b) =
      (ProbOracleComp.runWith (gpvGame4PassiveHandler1 hD kS iStar) (adv.choose A)
        (⟨[], []⟩, false)).bind post := by
    rw [← gpvGame4Passive_proj hD kS (fun h' id => gpvIsTargetKey h' iStar id)
      (adv.choose A) ⟨[], []⟩, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨idStar, m₀, m₁, st⟩, ⟨hC₁, kC₁⟩, ab₁⟩ hm => ?_
    have hinv := ProbOracleComp.runWith_invariant (gpvGame4PassiveHandler1 hD kS iStar)
      (GPVPassiveInv1 iStar) (gpvPassiveInv1_preserve hD kS iStar)
      (adv.choose A) (⟨[], []⟩, false)
      ⟨List.nodup_nil, fun _ h => by simp at h, ⟨fun h => Bool.noConfusion h, fun ⟨_, ht, _⟩ => by
        simp [gpvIsTargetKey] at ht⟩⟩ _ _ hm
    exact gpvGame4_stage1_post_eq D adv bit A iStar hinv
      (gpvGame4Passive_hCache_len_le hD kS iStar (hq₁ A) hm)
  rw [hL]
  exact gpvRunWith_bind_eq_of_identicalUntilBad (gpvGame4a1_identicalUntilBad hD kS iStar)
    (adv.choose A) ⟨[], []⟩ post (PMF.pure false) fun ⟨_, _, _, _⟩ ⟨_, _⟩ => by simp [post]

private noncomputable def gpvRelatePreSlot (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (iStar : Fin (q_1 + 1)) :
    GPVIBEState n m w ID × Bool → PMF ((Fin n → ZMod (2 ^ w)) × (GPVIBEState n m w ID × Bool))
  | (⟨hCache, kCache⟩, ab) =>
    if h : iStar.val < hCache.length then
      PMF.pure ((hCache.reverse[iStar.val]'(by simpa using h)).2, (⟨hCache, kCache⟩, ab))
    else
      hDist.map fun uSlot => (uSlot, (⟨hCache, kCache⟩, ab))

omit [DecidableEq ID] in
private theorem gpvRelatePreSlot_cons_ne (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (iStar : Fin (q_1 + 1)) (hC : List (ID × (Fin n → ZMod (2 ^ w))))
    (kC k' : List (ID × (Fin m → ℤ))) (ab ab' : Bool) (id : ID) (u : Fin n → ZMod (2 ^ w))
    (hne : hC.length ≠ iStar.val) :
    gpvRelatePreSlot hDist iStar (⟨(id, u) :: hC, k'⟩, ab') =
      (gpvRelatePreSlot hDist iStar (⟨hC, kC⟩, ab)).map
        fun (uSlot, _) => (uSlot, (⟨(id, u) :: hC, k'⟩, ab')) := by
  unfold gpvRelatePreSlot
  dsimp only
  by_cases hlt : iStar.val < hC.length
  · have hlt' : iStar.val < ((id, u) :: hC).length := Nat.lt_succ_of_lt hlt
    rw [dite_eq_left hlt', dite_eq_left hlt, PMF.pure_map]
    have hget : (((id, u) :: hC).reverse[iStar.val]'(by simpa using hlt')) =
        hC.reverse[iStar.val]'(by simpa using hlt) := by
      simp only [List.reverse_cons]
      exact List.getElem_append_left (by simpa using hlt)
    rw [hget]
  · have hnot' : ¬(iStar.val < ((id, u) :: hC).length) := by
      simp only [List.length_cons]
      omega
    rw [dite_eq_right hnot', dite_eq_right hlt, PMF.map_comp]
    rfl

private theorem gpvGame4aHandler1_hCache_step (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    {q : ID ⊕ ID} {st st' : GPVIBEState n m w ID × Bool} {a : GPVIBEOracleSpec n m w ID q}
    (hm : (a, st') ∈ (gpvGame4aHandler1 hDist kSampler iStar q st).support) :
    ∃ id u, (u, st'.1.hCache) ∈ (memoize (fun _ => hDist) id st.1.hCache).support := by
  rcases st with ⟨⟨hC, kC⟩, ab⟩
  rcases st' with ⟨⟨h', k'⟩, ab'⟩
  dsimp only [gpvGame4aHandler1, OracleComp.withBadFlag] at hm
  rw [PMF.mem_support_map_iff] at hm
  rcases hm with ⟨⟨a', ⟨h'', k''⟩, b''⟩, hm, h1⟩
  cases h1
  cases q with
  | inl id =>
    rw [PMF.mem_support_bind_iff] at hm
    rcases hm with ⟨⟨u, h0⟩, hms, hks⟩
    refine ⟨id, u, ?_⟩
    split_ifs at hks
    · rw [PMF.mem_support_pure_iff] at hks
      cases hks
      exact hms
    · cases hkl : kC.lookup id <;> rw [hkl] at hks
      · rw [PMF.mem_support_map_iff] at hks
        rcases hks with ⟨e, -, h1⟩
        cases h1
        exact hms
      · rw [PMF.mem_support_pure_iff] at hks
        cases hks
        exact hms
  | inr id =>
    rw [PMF.mem_support_map_iff] at hm
    rcases hm with ⟨⟨u, h0⟩, hms, h1⟩
    cases h1
    exact ⟨id, u, hms⟩

private theorem gpvGame4a_nodup_step (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    (q : ID ⊕ ID) (st : GPVIBEState n m w ID × Bool) (hnd : (st.1.hCache.map Prod.fst).Nodup)
    (a : GPVIBEOracleSpec n m w ID q) (st' : GPVIBEState n m w ID × Bool)
    (hm : (a, st') ∈ (gpvGame4aHandler1 hDist kSampler iStar q st).support) :
    (st'.1.hCache.map Prod.fst).Nodup := by
  obtain ⟨id, u, hms⟩ := gpvGame4aHandler1_hCache_step hDist kSampler iStar hm
  exact RandomOracle.nodup_fst_of_mem_support_memoize (fun _ => hDist) id hnd hms

/-- For an active target slot `iStar < hC₁.length`, `gpvIsTargetKey` identifies the slot key and
`hC₁.lookup` finds its corresponding value. -/
theorem gpvTargetSlot_target_spec {hC₁ : List (ID × (Fin n → ZMod (2 ^ w)))}
    (hnd : (hC₁.map Prod.fst).Nodup) {iStar : Fin (q_1 + 1)} {idStar : ID}
    (hlt : iStar.val < hC₁.length) (htar : gpvIsTargetKey hC₁ iStar idStar = true) :
    (hC₁.reverse[iStar.val]'(by simpa using hlt)).1 = idStar ∧
      hC₁.lookup idStar = some (hC₁.reverse[iStar.val]'(by simpa using hlt)).2 := by
  have hid : (hC₁.reverse[iStar.val]'(by simpa using hlt)).1 = idStar := by
    unfold gpvIsTargetKey at htar
    rw [dite_eq_left hlt] at htar
    exact of_decide_eq_true htar
  have hmem : (idStar, (hC₁.reverse[iStar.val]'(by simpa using hlt)).2) ∈ hC₁ := by
    have hm' := List.mem_reverse.mp (List.getElem_mem (by simpa using hlt))
    rwa [← hid]
  exact ⟨hid, (List.lookup_eq_some_iff_mem hnd).mpr hmem⟩

omit [DecidableEq ID] in
private theorem gpvRelatePreSlot_snd (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (iStar : Fin (q_1 + 1)) {st st' : GPVIBEState n m w ID × Bool}
    {uSlot : Fin n → ZMod (2 ^ w)}
    (hm : (uSlot, st') ∈ (gpvRelatePreSlot hDist iStar st).support) : st' = st := by
  rcases st with ⟨⟨hC, kC⟩, ab⟩
  unfold gpvRelatePreSlot at hm
  dsimp only at hm
  by_cases hlt : iStar.val < hC.length
  · rw [dite_eq_left hlt] at hm
    supp_cases hm [pmf_norm]
    rfl
  · rw [dite_eq_right hlt] at hm
    supp_cases hm [pmf_norm]
    rfl

omit [DecidableEq ID] in
private theorem gpvRelatePreSlot_set_k (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (iStar : Fin (q_1 + 1)) (hC : List (ID × (Fin n → ZMod (2 ^ w))))
    (kC k' : List (ID × (Fin m → ℤ))) (ab ab' : Bool) :
    gpvRelatePreSlot hDist iStar (⟨hC, k'⟩, ab') =
      (gpvRelatePreSlot hDist iStar (⟨hC, kC⟩, ab)).map
        fun (uSlot, _) => (uSlot, (⟨hC, k'⟩, ab')) := by
  unfold gpvRelatePreSlot
  dsimp only
  by_cases hlt : iStar.val < hC.length <;> simp [hlt, PMF.map_comp, Function.comp_def]

omit [DecidableEq ID] in
private theorem gpvRelatePreSlot_cons_eq (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (iStar : Fin (q_1 + 1)) (hC : List (ID × (Fin n → ZMod (2 ^ w))))
    (k' : List (ID × (Fin m → ℤ))) (ab' : Bool) (id : ID) (u : Fin n → ZMod (2 ^ w))
    (heq : hC.length = iStar.val) :
    gpvRelatePreSlot hDist iStar (⟨(id, u) :: hC, k'⟩, ab') =
      PMF.pure (u, (⟨(id, u) :: hC, k'⟩, ab')) := by
  unfold gpvRelatePreSlot
  dsimp only
  have hlt : iStar.val < ((id, u) :: hC).length := by simp [← heq]
  rw [dite_eq_left hlt]
  simp [List.reverse_cons, ← heq]

omit [DecidableEq ID] in
private theorem gpvRelatePreSlot_bind_eq {α : Type} (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (iStar : Fin (q_1 + 1)) (st : GPVIBEState n m w ID × Bool)
    (f g : (Fin n → ZMod (2 ^ w)) × (GPVIBEState n m w ID × Bool) → PMF α)
    (hfg : ∀ uSlot, f (uSlot, st) = g (uSlot, st)) :
    (gpvRelatePreSlot hDist iStar st).bind f = (gpvRelatePreSlot hDist iStar st).bind g :=
  PMF.bind_congr_on_support _ _ _ fun ⟨uSlot, _⟩ hm =>
    (gpvRelatePreSlot_snd hDist iStar hm) ▸ hfg uSlot

omit [DecidableEq ID] in
private theorem gpvRelatePreSlot_bind_cons_ne {α β : Type} (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (iStar : Fin (q_1 + 1)) (dist : PMF α) (f : α → β)
    (hC : List (ID × (Fin n → ZMod (2 ^ w)))) (kC : List (ID × (Fin m → ℤ)))
    (k' : α → List (ID × (Fin m → ℤ))) (ab : Bool) (id : ID)
    (u : α → Fin n → ZMod (2 ^ w)) (hne : hC.length ≠ iStar.val) :
    dist.bind (fun a => (gpvRelatePreSlot hDist iStar (⟨(id, u a) :: hC, k' a⟩, ab)).map
        (f a, ·)) =
      (gpvRelatePreSlot hDist iStar (⟨hC, kC⟩, ab)).bind fun (uSlot, _) =>
        dist.map fun a => (f a, (uSlot, (⟨(id, u a) :: hC, k' a⟩, ab))) := by
  simp_rw [gpvRelatePreSlot_cons_ne hDist iStar hC kC _ ab ab id _ hne]
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  exact PMF.bind_comm _ _ _

private theorem gpvGame4a_step_preSlot_inr (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    (id : ID) (hC : List (ID × (Fin n → ZMod (2 ^ w)))) (kC : List (ID × (Fin m → ℤ)))
    (ab : Bool) :
    (gpvGame4aHandler1 hDist kSampler iStar (.inr id) (⟨hC, kC⟩, ab)).bind
        (fun (a, st') => (gpvRelatePreSlot hDist iStar st').map (a, ·)) =
      (gpvRelatePreSlot hDist iStar (⟨hC, kC⟩, ab)).bind fun (uSlot, st) =>
        (gpvGame4bHandler1 hDist kSampler uSlot iStar (.inr id) st).map
          fun (a, st') => (a, (uSlot, st')) := by
  cases hlk : hC.lookup id with
  | some u =>
    simp only [gpvGame4aHandler1, OracleComp.withBadFlag, memoize_of_some _ _ _ _ hlk, pmf_norm,
      Prod.map_apply, id_eq, Bool.or_false, PMF.map, Function.comp_def]
    refine (gpvRelatePreSlot_bind_eq hDist iStar (⟨hC, kC⟩, ab) _ _ fun uSlot => ?_).symm
    simp [gpvGame4bHandler1, hlk]
  | none =>
    simp only [gpvGame4aHandler1, OracleComp.withBadFlag, memoize_of_none _ _ _ hlk, pmf_norm,
      Prod.map_apply, id_eq, Bool.or_false]
    by_cases heq : hC.length = iStar.val
    · have hnot : ¬(iStar.val < hC.length) := by omega
      simp_rw [gpvRelatePreSlot_cons_eq hDist iStar hC kC ab id _ heq]
      unfold gpvRelatePreSlot
      dsimp only
      rw [dite_eq_right hnot, PMF.bind_map]
      simp [gpvGame4bHandler1, hlk, heq, PMF.pure_map, Function.comp_def]
    · rw [gpvRelatePreSlot_bind_cons_ne hDist iStar hDist (fun a => a) hC kC (fun _ => kC) ab id
        (fun a => a) heq]
      refine gpvRelatePreSlot_bind_eq hDist iStar (⟨hC, kC⟩, ab) _ _ fun uSlot => ?_
      simp [gpvGame4bHandler1, hlk, heq, PMF.map, Function.comp_def]

private theorem gpvGame4a_step_preSlot_inl (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    (id : ID) (hC : List (ID × (Fin n → ZMod (2 ^ w)))) (kC : List (ID × (Fin m → ℤ)))
    (ab : Bool) :
    (gpvGame4aHandler1 hDist kSampler iStar (.inl id) (⟨hC, kC⟩, ab)).bind
        (fun (a, st') => (gpvRelatePreSlot hDist iStar st').map (a, ·)) =
      (gpvRelatePreSlot hDist iStar (⟨hC, kC⟩, ab)).bind fun (uSlot, st) =>
        (gpvGame4bHandler1 hDist kSampler uSlot iStar (.inl id) st).map
          fun (a, st') => (a, (uSlot, st')) := by
  cases hlk : hC.lookup id with
  | some u =>
    simp only [gpvGame4aHandler1, OracleComp.withBadFlag, memoize_of_some _ _ _ _ hlk, pmf_norm]
    by_cases htar : gpvIsTargetKey hC iStar id = true
    · simp only [htar, ↓reduceIte, pmf_norm, Prod.map_apply, id_eq, Bool.or_true,
        gpvRelatePreSlot_set_k hDist iStar hC kC kC ab true, PMF.map, PMF.bind_bind,
        Function.comp_def]
      refine (gpvRelatePreSlot_bind_eq hDist iStar (⟨hC, kC⟩, ab) _ _ fun uSlot => ?_).symm
      simp [gpvGame4bHandler1, hlk, htar]
    · simp only [htar, Bool.false_eq_true, ↓reduceIte]
      cases hkl : kC.lookup id with
      | some e =>
        simp only [pmf_norm, Prod.map_apply, id_eq, Bool.or_false, PMF.map, Function.comp_def]
        refine (gpvRelatePreSlot_bind_eq hDist iStar (⟨hC, kC⟩, ab) _ _ fun uSlot => ?_).symm
        simp [gpvGame4bHandler1, hlk, htar, hkl]
      | none =>
        simp only [pmf_norm, Function.comp_def, Prod.map_apply, id_eq, Bool.or_false]
        simp_rw [gpvRelatePreSlot_set_k hDist iStar hC kC ((id, _) :: kC) ab ab]
        simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
        rw [PMF.bind_comm]
        refine gpvRelatePreSlot_bind_eq hDist iStar (⟨hC, kC⟩, ab) _ _ fun uSlot => ?_
        simp [gpvGame4bHandler1, hlk, htar, hkl, PMF.map, Function.comp_def]
  | none =>
    simp only [gpvGame4aHandler1, OracleComp.withBadFlag, memoize_of_none _ _ _ hlk, pmf_norm]
    by_cases heq : hC.length = iStar.val
    · have hnot : ¬(iStar.val < hC.length) := by omega
      have htar_t (u) : gpvIsTargetKey ((id, u) :: hC) iStar id = true := by
        simp [gpvIsTargetKey_cons_self hlk u iStar, heq]
      simp_rw [htar_t]
      simp only [ite_true, pmf_norm, Prod.map_apply, id_eq, Bool.or_true,
        gpvRelatePreSlot_cons_eq hDist iStar hC kC true id _ heq]
      unfold gpvRelatePreSlot
      dsimp only
      rw [dite_eq_right hnot, PMF.bind_map]
      simp [gpvGame4bHandler1, hlk, heq, PMF.pure_map, Function.comp_def]
    · have htar_f (u) : gpvIsTargetKey ((id, u) :: hC) iStar id = false := by
        rw [gpvIsTargetKey_cons_self hlk u iStar]
        exact decide_eq_false heq
      simp_rw [htar_f]
      cases hkl : kC.lookup id with
      | some e =>
        simp only [Bool.false_eq_true, ↓reduceIte, Prod.map_apply, id_eq, Bool.or_false,
          PMF.pure_bind]
        rw [gpvRelatePreSlot_bind_cons_ne hDist iStar hDist (fun _ => e) hC kC (fun _ => kC) ab id
          (fun a => a) heq]
        refine gpvRelatePreSlot_bind_eq hDist iStar (⟨hC, kC⟩, ab) _ _ fun uSlot => ?_
        simp [gpvGame4bHandler1, hlk, heq, hkl, PMF.map, Function.comp_def]
      | none =>
        simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_map, Function.comp_def,
          Prod.map_apply, id_eq, Bool.or_false]
        simp_rw [fun u => gpvRelatePreSlot_bind_cons_ne hDist iStar (kSampler u) (fun e => e) hC kC
          (fun e => (id, e) :: kC) ab id (fun _ => u) heq]
        rw [PMF.bind_comm]
        refine gpvRelatePreSlot_bind_eq hDist iStar (⟨hC, kC⟩, ab) _ _ fun uSlot => ?_
        simp [gpvGame4bHandler1, hlk, heq, hkl, PMF.map, Function.comp_def]

private theorem gpvGame4a_simulates_preSlot (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) (GPVIBEChallenge ID)) :
    (ProbOracleComp.runWith (gpvGame4aHandler1 hDist kSampler iStar) prog (⟨[], []⟩, false)).bind
        (fun (a, st') => (gpvRelatePreSlot hDist iStar st').map (a, ·)) =
      hDist.bind fun uSlot =>
        (ProbOracleComp.runWith (gpvGame4bHandler1 hDist kSampler uSlot iStar) prog
          (⟨[], []⟩, false)).map (fun (a, st') => (a, (uSlot, st'))) := by
  let h4b : (q : ID ⊕ ID) →
      StateT ((Fin n → ZMod (2 ^ w)) × (GPVIBEState n m w ID × Bool)) PMF
        (GPVIBEOracleSpec n m w ID q) :=
    fun q (uSlot, st) => (gpvGame4bHandler1 hDist kSampler uSlot iStar q st).map
      fun (a, st') => (a, (uSlot, st'))
  have hsim := ProbOracleComp.runWith_simulation
    (gpvGame4aHandler1 hDist kSampler iStar) h4b (gpvRelatePreSlot hDist iStar)
    (fun q ⟨⟨hC, kC⟩, ab⟩ => by
      cases q with
      | inr id => exact gpvGame4a_step_preSlot_inr hDist kSampler iStar id hC kC ab
      | inl id => exact gpvGame4a_step_preSlot_inl hDist kSampler iStar id hC kC ab)
    prog (⟨[], []⟩, false)
  have hinit : gpvRelatePreSlot hDist iStar ((⟨[], []⟩ : GPVIBEState n m w ID), false) =
      hDist.map fun uSlot => (uSlot, ((⟨[], []⟩ : GPVIBEState n m w ID), false)) := by
    simp [gpvRelatePreSlot]
  have hrhs (uSlot : Fin n → ZMod (2 ^ w)) :
      ProbOracleComp.runWith h4b prog (uSlot, (⟨[], []⟩, false)) =
      (ProbOracleComp.runWith (gpvGame4bHandler1 hDist kSampler uSlot iStar) prog
        (⟨[], []⟩, false)).map (fun (a, st') => (a, (uSlot, st'))) :=
    (ProbOracleComp.runWith_map_state _ h4b (fun st => (uSlot, st)) (fun _ _ => rfl) prog _).symm
  rw [hsim, hinit, PMF.bind_map]
  exact PMF.bind_congr_on_support _ _ _ fun uSlot _ => hrhs uSlot

private theorem gpvGame4a_hCache_len_le (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    {α : Type} {prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) α}
    (hq : prog.IsQueryBounded q_1) {a hC₁ kC₁ ab₁}
    (hm : (a, (⟨hC₁, kC₁⟩, ab₁)) ∈
      (ProbOracleComp.runWith (gpvGame4aHandler1 hDist kSampler iStar)
        prog (⟨[], []⟩, false)).support) :
    hC₁.length ≤ q_1 := by
  have hle := ProbOracleComp.IsCostBounded.measure_runWith_le hq
    (gpvGame4aHandler1 hDist kSampler iStar) (fun p => p.1.hCache.length)
    (fun q st a st' hs => by
      obtain ⟨id, u, hms⟩ := gpvGame4aHandler1_hCache_step hDist kSampler iStar hs
      exact RandomOracle.length_le_of_mem_support_memoize _ id st.1.hCache hms) hm
  simpa using hle

private noncomputable def gpvPreSlotPhase2 (D : PMF (Fin m → ℤ)) (η : ℕ)
    (adv : GPVIBEAdversary n m w ID) (bit : Bool)
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (idStar : ID) (m₀ m₁ : Bool) (st : List Bool)
    (uSlot : Fin n → ZMod (2 ^ w)) (h1 : List (ID × (Fin n → ZMod (2 ^ w))))
    (k1 : List (ID × (Fin m → ℤ))) : PMF Bool :=
  let h1' := match h1.lookup idStar with | some _ => h1 | none => (idStar, uSlot) :: h1
  (ProbComp.eval (DualRegev.encrypt η ⟨A, uSlot⟩ (if bit then m₁ else m₀))).bind fun ct =>
    (ProbOracleComp.runWith
      (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar)
      (adv.guess st ct) (⟨h1', k1⟩, false)).map fun (b, (_, ab₂)) =>
        if ab₂ then false else b

private theorem gpvIBE_game4a_eq_preSlot_live (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq₁ : ∀ A, (adv.choose A).IsQueryBounded q_1) (bit : Bool)
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (iStar : Fin (q_1 + 1))
    {idStar m₀ m₁ st hC₁ kC₁ ab₁}
    (hm : (⟨idStar, m₀, m₁, st⟩, (⟨hC₁, kC₁⟩, ab₁)) ∈ (ProbOracleComp.runWith
      (gpvGame4aHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) iStar)
      (adv.choose A) (⟨[], []⟩, false)).support)
    (hab : ¬(ab₁ || !decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar)) = true) :
    ((memoize (fun _ => gpvSyndromeDist D A) idStar hC₁).bind fun (uStar, hC₁') =>
        (ProbComp.eval (DualRegev.encrypt η ⟨A, uStar⟩ (if bit then m₁ else m₀))).bind fun ct =>
          (ProbOracleComp.runWith
            (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar)
            (adv.guess st ct) (⟨hC₁', kC₁⟩, false)).map fun (b, (_, ab₂)) =>
              if ab₂ then false else b) =
      (gpvRelatePreSlot (gpvSyndromeDist D A) iStar (⟨hC₁, kC₁⟩, ab₁)).bind
        fun (uSlot, ⟨h1, k1⟩, _) =>
          gpvPreSlotPhase2 D η adv bit A idStar m₀ m₁ st uSlot h1 k1 := by
  have hnd : (hC₁.map Prod.fst).Nodup := ProbOracleComp.runWith_invariant
    (gpvGame4aHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) iStar)
    (fun st => (st.1.hCache.map Prod.fst).Nodup)
    (gpvGame4a_nodup_step (gpvSyndromeDist D A) (gpvCondPre D A) iStar)
    (adv.choose A) (⟨[], []⟩, false) List.nodup_nil _ _ hm
  have hlen := gpvGame4a_hCache_len_le (gpvSyndromeDist D A) (gpvCondPre D A) iStar (hq₁ A) hm
  have hslot : gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar := by
    cases h : decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar)
    · simp [h] at hab
    · exact of_decide_eq_true h
  rcases (gpvTargetSlot_eq_iff_isTargetKey hnd hlen iStar idStar).mp hslot with
    ⟨hlt, htar⟩ | ⟨_, hnone⟩
  · have hlook := (gpvTargetSlot_target_spec hnd hlt htar).2
    unfold gpvRelatePreSlot gpvPreSlotPhase2
    dsimp only
    rw [dite_eq_left hlt, PMF.pure_bind]
    simp only [memoize_of_some _ _ _ _ hlook, pmf_norm, hlook]
  · have hnot : ¬(iStar.val < hC₁.length) := by omega
    unfold gpvRelatePreSlot gpvPreSlotPhase2
    dsimp only
    rw [dite_eq_right hnot, PMF.bind_map]
    simp only [Function.comp_def, memoize_of_none _ _ _ hnone, pmf_norm, hnone]

/-- Exact equivalence between active-abort Game 4a and pre-sampled `gpvIBEGamePreSlot`. -/
theorem gpvIBE_game4a_eq_preSlot (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq₁ : ∀ A, (adv.choose A).IsQueryBounded q_1) (bit : Bool) :
    gpvIBEGame4a D η q_1 adv bit = gpvIBEGamePreSlot D η q_1 (gpvSyndromeDist D) adv bit := by
  unfold gpvIBEGame4a gpvIBEGamePreSlot
  refine PMF.bind_congr_on_support _ _ _ fun A _ => ?_
  rw [PMF.bind_comm (gpvSyndromeDist D A) (PMF.uniformOfFintype (Fin (q_1 + 1)))]
  refine PMF.bind_congr_on_support _ _ _ fun iStar _ => ?_
  let cont : GPVIBEChallenge ID × ((Fin n → ZMod (2 ^ w)) ×
      (GPVIBEState n m w ID × Bool)) → PMF Bool
    | (⟨idS, m0, m1, st⟩, (uSlot, (⟨h1, k1⟩, ab₁))) =>
      if ab₁ || !decide (gpvTargetSlot q_1 (h1.map Prod.fst) idS = iStar) then PMF.pure false
      else gpvPreSlotPhase2 D η adv bit A idS m0 m1 st uSlot h1 k1
  let rhsCore := (gpvSyndromeDist D A).bind fun uSlot =>
    (ProbOracleComp.runWith
      (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar)
      (adv.choose A) (⟨[], []⟩, false)).map fun (a, st') => (a, (uSlot, st'))
  refine Eq.trans ?_ (by
    simp only [rhsCore, cont, gpvPreSlotPhase2, pmf_norm] : rhsCore.bind cont = _)
  dsimp only [rhsCore]
  rw [← gpvGame4a_simulates_preSlot (gpvSyndromeDist D A) (gpvCondPre D A) iStar (adv.choose A),
    PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨idStar, m₀, m₁, st⟩, ⟨hC₁, kC₁⟩, ab₁⟩ hm => ?_
  rw [PMF.bind_map]
  by_cases hab : (ab₁ || !decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar)) = true
  · unfold gpvRelatePreSlot
    dsimp only
    by_cases hlt : iStar.val < hC₁.length
    · rw [dite_eq_left hlt]
      simp only [cont, hab, ↓reduceIte, Function.comp_def, PMF.pure_bind]
    · rw [dite_eq_right hlt]
      simp only [cont, hab, ↓reduceIte, Function.comp_def, PMF.bind_map, PMF.bind_const]
  · have hR2 : (gpvRelatePreSlot (gpvSyndromeDist D A) iStar (⟨hC₁, kC₁⟩, ab₁)).bind
        (fun p => cont (⟨idStar, m₀, m₁, st⟩, p)) =
        (gpvRelatePreSlot (gpvSyndromeDist D A) iStar (⟨hC₁, kC₁⟩, ab₁)).bind
          fun (uSlot, ⟨h1, k1⟩, _) =>
            gpvPreSlotPhase2 D η adv bit A idStar m₀ m₁ st uSlot h1 k1 :=
      PMF.bind_congr_on_support _ _ _ fun ⟨u, st'⟩ hp => by
        have hst_eq := gpvRelatePreSlot_snd (gpvSyndromeDist D A) iStar hp
        subst hst_eq
        simp only [cont, hab, Bool.false_eq_true, ↓reduceIte]
    dsimp only
    rw [ite_eq_right hab]
    simpa only [Function.comp_def, hR2] using
      gpvIBE_game4a_eq_preSlot_live D adv hq₁ bit A iStar hm hab

end Hops4PreSlot

end Cslib.Crypto.GPVIBE
