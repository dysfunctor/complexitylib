/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased
public import CslibFrontier.Crypto.Computational.GPVIBE.IBEEager

import CslibFrontier.Tactic.GameHop

/-!
# Idealized GPV '08 Dual-Regev IBE Scheme, Correctness, and Adaptive ROM Step

This module formalizes an idealized concrete `PMF` / `OracleComp` intermediate step toward the
Gentry–Peikert–Vaikuntanathan identity-based encryption scheme ([GentryPeikertVaikuntanathan2008])
built from an abstract `DualRegev.GPVTrapdoor`, proves zero-error correctness (`gpvIBE_correct`),
and completes a fixed-parameter query-bounded adaptive random-oracle IND-ID-CPA reduction
(`gpvIBE_ideal_ind_id_cpa_advantage_le`) in terms of the `noncomputable` `(m + 1)`-sample
Decision-LWE advantage `gpvIBELWEProb`.

Scope notes relative to [GentryPeikertVaikuntanathan2008]:
* Encryption uses modulus `2 ^ w` and centered-binomial error `LWE.noiseLaw w η` instead of a
  general modulus `q` and discrete-Gaussian encryption noise.
* `gpvIBE.keyGen` calls `T.samplePre` freshly per invocation, whereas `gpvIBEHandler`
  (`IBESim.lean`) memoizes `Extract(id)` in `kCache` so repeated queries return identical keys
  and do not leak distinct short preimages.
* Concrete `hkey`/`hpre`/`hsyn` instantiation on `gpvMPTrapdoorIdeal` (#13801 item 2) and
  source-checked `CslibFrontierResults/` registration (#13801 item 3) remain deferred in
  #13801 alongside #6861, #1213, and #640.
  (Bibliographic metadata only was checked; the full source PDF for the IBE construction was not
  inspected locally.)

## Main definitions

* `gpvIBE`: GPV '08 Dual-Regev `Cslib.Crypto.IBE` instantiation.

## Main results

* `gpvIBE_correct`: zero-error `IBE.Correct` under `4 * (m * (bound * η) + η) < 2 ^ w`.
* `gpvIBE_ideal_ind_id_cpa_advantage_le`: idealized fixed-parameter adaptive ROM IND-ID-CPA step
  reducing `gpvIBEGame T η adv` for `QueryBounded q_1 q_2` adversaries to `gpvIBELWEProb η q_1 D`
  `adv`, losing a `(q_1 + 1)` target-slot guessing factor plus the trapdoor, preimage, and
  syndrome statistical distances.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008].
-/

public section

namespace Cslib.Crypto.GPVIBE

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.DualRegev Cslib.Crypto.GPVSignature
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### GPV '08 Dual-Regev IBE Scheme and Zero-Error Correctness -/

/-- The GPV '08 Dual-Regev identity-based encryption scheme
([GentryPeikertVaikuntanathan2008]) built from a `DualRegev.GPVTrapdoor`.
Note that `gpvIBE.keyGen` samples via `T.samplePre` statelessly per call, whereas the adaptive ROM
game `gpvIBEGame` (`IBESim.lean`) wraps `T.samplePre` with `kCache` memoization per identity. -/
@[expose] noncomputable def gpvIBE {n m w : ℕ} {Trapdoor ID : Type}
    (T : GPVTrapdoor n m w Trapdoor) (η : ℕ) (H : ID → Fin n → ZMod (2 ^ w)) :
    IBE (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) Trapdoor ID (Fin m → ℤ) Bool
      (Ciphertext m w) where
  setup := T.trapGen
  keyGen tr id := T.samplePre tr (H id)
  encrypt A id msg := DualRegev.encrypt η ⟨A, H id⟩ msg
  decrypt e c := some (DualRegev.decrypt e c)

/-- Zero-error correctness of `gpvIBE` under `T.SamplesShortPreimages bound` and the Dual-Regev
noise margin `4 * (m * (bound * η) + η) < 2 ^ w`. -/
theorem gpvIBE_correct {n m w bound η : ℕ} {Trapdoor ID : Type}
    (T : GPVTrapdoor n m w Trapdoor) (H : ID → Fin n → ZMod (2 ^ w))
    (hw : 0 < w) (hT : T.SamplesShortPreimages bound)
    (hmargin : 4 * (m * (bound * η) + η) < 2 ^ w) :
    (gpvIBE T η H).Correct := by
  intro keys hkeys id msg sk hsk ct hct
  obtain ⟨s, x, x₀, hx, hx₀, rfl⟩ := DualRegev.mem_support_encrypt hct
  exact congrArg some
    (DualRegev.GPVTrapdoor.decrypt_encryptWithCoins_extract T hT hkeys (H id) hsk msg s x x₀ hw hx
      hx₀ hmargin)

/-! ### Main Adaptive ROM IND-ID-CPA Reduction to `(m + 1)`-Sample Decision LWE -/

private theorem gpvGame4_to_lwe_le {n m w η q_1 : ℕ} {ID : Type} [DecidableEq ID]
    (D : PMF (Fin m → ℤ)) (adv : GPVIBEAdversary n m w ID)
    (hq₁ : ∀ A, (adv.choose A).IsQueryBounded q_1)
    {ε_syn : ℝ≥0}
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn) :
    Game.advantage (gpvIBEGame4 D η q_1 adv false) (gpvIBEGame4 D η q_1 adv true) ≤
      2 * ε_syn + 2 * gpvIBELWEProb η q_1 D adv := by
  let gSlot (b : Bool) := gpvIBEGamePreSlot D η q_1 (gpvSyndromeDist D) adv b
  let gUnif (b : Bool) := gpvIBEGamePreSlot D η q_1 (fun _ => PMF.uniformOfFintype _) adv b
  have h4_eq (b : Bool) : gpvIBEGame4 D η q_1 adv b = gSlot b :=
    (gpvIBE_game4_eq_game4a D adv hq₁ b).trans (gpvIBE_game4a_eq_preSlot D adv hq₁ b)
  have hslot_close (b : Bool) : CloseTo (gSlot b) (gUnif b) ε_syn := by
    simpa [gSlot, gUnif, gpvIBEGamePreSlot, one_mul] using
      gpvSyndrome_bind_right_tsum D hsyn 1 fun _ _ hA => by
        simpa only [one_mul] using hA.symm.bind_left _
  have hf : Game.advantage (gSlot false) (gUnif false) ≤ ε_syn :=
    Game.closeTo_iff_advantage_le.mp (hslot_close false)
  have ht : Game.advantage (gSlot true) (gUnif true) ≤ ε_syn :=
    Game.closeTo_iff_advantage_le.mp (hslot_close true)
  rw [h4_eq false, h4_eq true]
  game_trans [gUnif false, gUnif true] using
    [hf, gpvIBE_preSlot_unif_to_lwe_le η D adv hq₁, ht]

/-- Idealized concrete GPV '08 Dual-Regev IBE adaptive ROM IND-ID-CPA step
([GentryPeikertVaikuntanathan2008]): NOT the cited PPT / asymptotic adaptive ROM security theorem of
[GentryPeikertVaikuntanathan2008] (`noncomputable` `gpvIBELWEAdv` and `gpvIBELWEProb` carry no
`IsPPT` or `IsOraclePPT` certificates; concrete `gpvMPTrapdoorIdeal` instantiation (#13801
item 2), source-checked `CslibFrontierResults/` registration (#13801 item 3), and stateless
`gpvIBE.keyGen` vs `kCache`-memoized `gpvIBEHandler` reconciliation remain tracked in
#13801 alongside #6861, #1213, and #640). Note that `gpvIBEGame` serves `Extract` queries
through `gpvIBEHandler` (which
memoizes returned secret keys in `kCache` on repeated queries to the same identity, whereas
`gpvIBE.keyGen` itself is stateless). This fixed-parameter `PMF` / `OracleComp` step over an
abstract `T : GPVTrapdoor` and query-bounded adversary `adv` reduces `gpvIBEGame T η adv`
directly to `(m + 1)`-sample Decision LWE, losing a `(q_1 + 1)` target-slot guessing factor plus
the trapdoor, preimage, and joint leftover-hash syndrome statistical distances. -/
theorem gpvIBE_ideal_ind_id_cpa_advantage_le {n m w η q_1 q_2 : ℕ} {Trapdoor ID : Type}
    [DecidableEq ID] (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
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
      2 * ε_keyGen +
      2 * ((q_1 + q_2 : ℕ) : ℝ≥0) * ε_pre +
      2 * ((q_1 + q_2 + 1 : ℕ) : ℝ≥0) * ε_syn +
      ((q_1 + 1 : ℕ) : ℝ≥0) * (2 * ε_syn + 2 * gpvIBELWEProb η q_1 D adv) := by
  have h03 := gpvIBE_hop03_advantage_le (η := η) T D adv hq hkey hpre hsyn
  rw [gpvIBE_game3_eq_mul_game4 (q_1 := q_1) D adv] at h03
  have hstep := h03.trans (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (gpvGame4_to_lwe_le D adv hq.1 hsyn) (Nat.cast_nonneg _))
    le_rfl) le_rfl) le_rfl)
  refine hstep.trans (le_of_eq ?_)
  ring

end Cslib.Crypto.GPVIBE
