/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.Pairing.BGLS.Security
public import CslibFrontier.Crypto.Computational.Pairing.ControlConcrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# Fixed-clock reductions, finite-control steps, and rogue-key refutations for BGLS

This module complements `CslibFrontier.Crypto.Computational.Pairing.BGLS`,
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Distinct`,
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Security`, and
`CslibFrontier.Crypto.Computational.Pairing.ControlConcrete` with fixed-clock concrete reductions,
existential finite-control intermediate steps, asymptotic recovery, and parameter-aware attack
refutations for Boneh-Gentry-Lynn-Shacham (BGLS) aggregate signatures
([BonehGentryLynnShacham2003]; [BonehShoup2023], Sections 15.5.1-15.5.2):

1. **Full `asigFresh` KOSK BGLS (`bglsKoskConcreteError`):**
   packages the parameter-aware KOSK-to-single-BLS unique-fresh reduction
   `wordKoskToSingleForger_reduction_of_isOraclePPT` (no `ComputableInPolyTime description`),
   provides the zero-existential fixed-clock concrete reduction
   `succProbability_wordKoskGame_le_of_runOracle` for caller-supplied `(machine, clock, keyLen)`,
   gives the existential post-adversary `ControlProfile` intermediate step
   `exists_wordKoskGame_le_of_cocdhControlWithin` (hoisting the existential witnesses ahead of
   `εCoCDH`), and recovers asymptotic `WordKoskEUFCMA` from `WithinCoCDHControl`.
2. **Distinct-message BGLS (`bglsDistinctConcreteError`):**
   provides the zero-existential fixed-clock concrete reduction
   `succProbability_wordDistinctGame_le_of_runOracle` for caller-supplied `(machine, clock,
   keyLen)`, gives the existential post-adversary `ControlProfile` intermediate step
   `exists_wordDistinctGame_le_of_cocdhControlWithin`, and recovers asymptotic
   `WordDistinctEUFCMA` from `WithinCoCDHControl`.
3. **Parameter-aware rogue-key and `0`-query baseline refutations (`wordUnrestrictedGame`,
   `wordRogueKeyForger`, `wordKoskZeroSigForger`, `wordDistinctZeroSigForger`,
   `wordKoskGenSigForger`, `wordDistinctGenSigForger`):**
   every word forger receives `(1ⁿ, d, pk)` via `WordInput` / `encWordInput`, so the `0`-query
   uniform strict oracle-PPT rogue-key forger wins `wordUnrestrictedGame` with exact probability `1`
   and loses `wordDistinctGame` with exact probability `0` for EVERY group-description schedule
   `description` (without requiring `ComputableInPolyTime description`), `0`-query zero-signature
   forgers lose both `wordKoskGame` and `wordDistinctGame` with exact probability `0`, and `0`-query
   generator-signature forgers give `(order d)⁻¹` lower bounds for `wordKoskGame` and
   `wordDistinctGame`.

Note on `#4088`, `#5285`, `#5293`, and `#5739`:
`exists_wordKoskGame_le_of_cocdhControlWithin` and
`exists_wordDistinctGame_le_of_cocdhControlWithin` are intermediate existential steps only and fall
short of a concrete finite-`n` or `Game.SuccWithin` transfer: their polynomial budget
`(c, e, keyC, keyD)` and `ControlProfile` `B` are chosen existentially after the asymptotic
`IsOraclePPT` forger `A` with no bound from `A`'s tapes, control states, step profile, or query
counts (explicit oracle-machine control-overhead maps remain open under `#4088` and `#5285`). For
concrete fixed-`n` reductions without post-adversary existentials, use
`succProbability_wordKoskGame_le_of_runOracle` and
`succProbability_wordDistinctGame_le_of_runOracle`.

## Main definitions

* `Cslib.Crypto.BGLS.bglsKoskConcreteError`, `Cslib.Crypto.BGLS.bglsDistinctConcreteError`:
  concrete security loss formulas for full `asigFresh` KOSK and distinct-message BGLS.
* `Cslib.Crypto.BGLS.wordUnrestrictedGame`, `Cslib.Crypto.BGLS.wordRogueKeyForger`: word-level
  unrestricted BGLS aggregate game (without `ms.Nodup` or KOSK) and `0`-query `d`-reading rogue-key
  attack.
* `Cslib.Crypto.BGLS.wordKoskZeroSigForger`, `Cslib.Crypto.BGLS.wordDistinctZeroSigForger`,
  `Cslib.Crypto.BGLS.wordKoskGenSigForger`, `Cslib.Crypto.BGLS.wordDistinctGenSigForger`:
  `0`-query `d`-reading dummy forgers outputting `(0 : G₀)` (rejected with probability `0`) and
  `(g₀ : G₀)` (achieving `(order d)⁻¹`).

## Main results

* `Cslib.Crypto.BGLS.wordKoskToSingleForger_reduction_of_isOraclePPT`,
  `Cslib.Crypto.BGLS.succProbability_wordKoskGame_le_of_runOracle`,
  `Cslib.Crypto.BGLS.exists_wordKoskGame_le_of_cocdhControlWithin`,
  `Cslib.Crypto.BGLS.wordKoskEufCma_of_cocdhControlWithin`: fixed-clock KOSK reduction,
  existential finite-control intermediate step, and asymptotic recovery.
* `Cslib.Crypto.BGLS.succProbability_wordDistinctGame_le_of_runOracle`,
  `Cslib.Crypto.BGLS.exists_wordDistinctGame_le_of_cocdhControlWithin`,
  `Cslib.Crypto.BGLS.wordDistinctEufCma_of_cocdhControlWithin`: fixed-clock distinct-message BGLS
  reduction, existential finite-control intermediate step, and asymptotic recovery.
* `Cslib.Crypto.BGLS.wordUnrestrictedGame_rogueKeyForger_eq_pure_true`,
  `Cslib.Crypto.BGLS.wordDistinctGame_wordRogueKeyForger_eq_pure_false`,
  `Cslib.Crypto.BGLS.wordKoskGame_zeroSig_eq_pure_false`,
  `Cslib.Crypto.BGLS.wordDistinctGame_zeroSig_eq_pure_false`,
  `Cslib.Crypto.BGLS.not_wordUnrestrictedGame_succWithin_of_lt_one`,
  `Cslib.Crypto.BGLS.not_wordUnrestrictedEUFCMA`,
  `Cslib.Crypto.BGLS.not_wordKoskGame_succWithin_of_inv_order`,
  `Cslib.Crypto.BGLS.not_wordDistinctGame_succWithin_of_inv_order`: concrete and asymptotic
  rogue-key, zero-signature, and small-order refutations (without
  `ComputableInPolyTime description`).

## References

* [D. Boneh, C. Gentry, B. Lynn, H. Shacham, *Aggregate and Verifiably Encrypted Signatures from
  Bilinear Maps*, EUROCRYPT 2003][BonehGentryLynnShacham2003].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 15.5.1-15.5.2 (pp. 627-633).
-/

public section

namespace Cslib.Crypto.BGLS

open Cslib.Probability Cslib.Probability.ControlTime Cslib.OracleComp Cslib.Crypto.Protocols
  Cslib.Crypto.Protocols.ROMSignature Cslib.Crypto.PairingGroupFamily
open _root_.Turing _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal

private theorem runWith_routeWordProgram_of_runOracle {WordF : Type} {encW : WordF ↪ List Bool}
    (dec : Decoder encW) (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (n clock keyLen : ℕ) (d : P.G₀.Desc) (pk : List Bool)
    (hpk : (encProd P.G₀.encDesc encBits (d, pk)).length ≤ keyLen)
    (prog : FunctionOracleComp Bool WordF)
    (hrun : ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle (encW <$> prog) s =
        ProbOracleComp.runWith oracle
          (machine.runOracle clock (encWordInput P.toPairingGroupFamily ⟨n, d, pk⟩)) s)
    (Store : Type)
    (handler : (q : List Bool ⊕ List Bool) →
      StateT Store PMF (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d) q))
    (s : Store) :
    let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    ProbOracleComp.runWith handler (routeWordProgram digestEnc prog) s =
      (BitString.uniformList (savedCoinBudget clock 0 keyLen 0 n)).bind fun coins =>
        (OracleComp.interpret handler
          (dec.decode <$>
            OracleComp.interpret (fun req => wordQuery digestEnc req.1 req.2)
              (savedRawWordReplay machine
                (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
                clock 0 keyLen 0 (n, encProd P.G₀.encDesc encBits (d, pk), coins)))).run s :=
  runWith_routeWordProgram_of_runCoins dec P.toPairingGroupFamily machine clock 0 keyLen 0 n d pk
    (by simpa only [pow_zero, mul_one] using hpk) prog
    (fun S oracle st => by
      have hbud : savedCoinBudget clock 0 keyLen 0 n = clock := by simp [savedCoinBudget]
      rw [hrun S oracle st,
        show encWordInput P.toPairingGroupFamily ⟨n, d, pk⟩ =
          encProd encUnary encBits (n, encProd P.G₀.encDesc encBits (d, pk)) from rfl,
        machine.runOracle_eq_bind_runCoins, hbud]
      refine PMF.bind_congr_on_support _ _ _ fun coins hcoins => ?_
      have hcl : coins.length = clock := BitString.length_of_mem_support_uniformList hcoins
      simp only [pow_zero, mul_one, List.take_of_length_le hcl.le])
    (P.G₀.Carrier d) ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ Store handler s

/-! ### Fixed-clock and existential finite-control KOSK BGLS reductions -/

section ConcreteKOSK

/-- Concrete Coron co-CDH loss bound for full `asigFresh` KOSK BGLS (via
`bglsKoskBankedCoCDHAdversary`, no homomorphism `ψ`), parameterized by the saved-coin clock
`budget`, group order `order`, security parameter `n`, and co-CDH success probability `εCoCDH`. -/
@[expose] noncomputable def bglsKoskConcreteError (budget order n : ℕ) (εCoCDH : ℝ) : ℝ :=
  3 * ((2 * (budget + budget + 1) : ℕ) : ℝ) *
    (εCoCDH + ((budget + budget + budget : ℕ) : ℝ) / 2 ^ n) +
    1 / 2 ^ n + ((budget + 1 : ℕ) : ℝ) / (order : ℝ)

/-- **Parameter-aware `IsOraclePPT` KOSK-to-BLS reduction certificate:** unpacking a uniform strict
oracle-PPT `(1ⁿ, d, pk)`-aware word KOSK forger once outside `∀ n` produces the uniform
`IsOraclePPTOn P.G₀.encDiscreteLogInput` reduced BLS forger `wordKoskToSingleForger` together with
the explicit unique-fresh / multi-fresh split inequality for all `n` (requiring only
`PolynomiallyBounded` description lengths, not `ComputableInPolyTime description`). -/
theorem wordKoskToSingleForger_reduction_of_isOraclePPT
    (P : DecodablePairingGroupFamily) {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length)
    {A : WordKoskForger P.toPairingGroupFamily} (hA : A.IsOraclePPT) :
    IsOraclePPTOn P.G₀.encDiscreteLogInput (encProd encBits encBits)
        (fun inp => wordKoskToSingleForger P A inp.1 inp.2) ∧
      ∀ n : ℕ,
        (Game.succProbability (wordKoskGame P n (description n) (A n)) : ℝ) ≤
          (Game.succProbability (wordEufCmaGame
            ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩
            (P.blsNativeROMScheme n (description n))
            (fun pk => wordKoskToSingleForger P A n (description n, pk))) : ℝ) +
          (Game.succProbability (wordKoskMultiFreshGame P n (description n) (A n)) : ℝ) +
          2 / 2 ^ n + 1 / (P.G₀.order (description n) : ℝ) := by
  obtain ⟨keyC, keyD, hkey⟩ :=
    DecodablePairingGroupFamily.exists_descKeyLenBound_G₁
      P.toPairingGroupFamily description hdescription
  obtain ⟨k, Control, _, machine, c, e, hreplay⟩ :=
    exists_savedRawWordReplay_wordInput decWordKoskForgery P.toPairingGroupFamily keyC keyD hA
  exact ⟨isOraclePPT_wordKoskToSingleForger P hA,
    fun n => succProbability_wordKoskGame_le_wordEufCmaGame P description A machine c e
      keyC keyD n (hkey n)
      (fun pk hpk => hreplay n (description n) pk hpk (P.G₀.Carrier (description n)) _)⟩

/-- **Concrete fixed-clock full-`asigFresh` KOSK BGLS reduction** (zero post-adversary
existentials, no homomorphism `ψ`): for any native word KOSK forger realized on `(d, pk)` words of
length at most `keyLen` by `machine.runOracle clock` at parameter `n`, bounds `wordKoskGame`
explicitly by `bglsKoskConcreteError clock (P.G₀.order (description n)) n` applied to the co-CDH
success probability of `bglsKoskBankedCoCDHAdversary P machine clock 0 keyLen 0`. -/
theorem succProbability_wordKoskGame_le_of_runOracle (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (n clock keyLen : ℕ)
    (hkey : ∀ u : P.G₁.Carrier (description n),
      (encProd P.G₀.encDesc encBits (description n, P.G₁.encode (description n) u)).length ≤
        keyLen)
    (A : WordKoskForger P.toPairingGroupFamily)
    (hA : ∀ pk : List Bool,
      (encProd P.G₀.encDesc encBits (description n, pk)).length ≤ keyLen →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith oracle (encWordKoskForgery <$> A n (description n) pk) s =
          ProbOracleComp.runWith oracle
            (machine.runOracle clock
              (encWordInput P.toPairingGroupFamily ⟨n, description n, pk⟩)) s) :
    (Game.succProbability (wordKoskGame P n (description n) (A n)) : ℝ) ≤
      bglsKoskConcreteError clock (P.G₀.order (description n)) n
        (Game.succProbability (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m))
          (bglsKoskBankedCoCDHAdversary P machine clock 0 keyLen 0) n)) := by
  have hbud : savedCoinBudget clock 0 keyLen 0 n = clock := by simp [savedCoinBudget]
  have hkey0 : ∀ u : P.G₁.Carrier (description n),
      (encProd P.G₀.encDesc encBits (description n, P.G₁.encode (description n) u)).length ≤
        keyLen * (n + 1) ^ 0 := fun u => by simpa only [pow_zero, mul_one] using hkey u
  have hle := succProbability_wordKoskGame_le_coCdh_raw P description A machine clock 0 keyLen 0 n
    hkey0 fun pk hpk Store handler s =>
      runWith_routeWordProgram_of_runOracle decWordKoskForgery P machine n clock keyLen
        (description n) pk (by simpa only [pow_zero, mul_one] using hpk) (A n (description n) pk)
        (hA pk (by simpa only [pow_zero, mul_one] using hpk)) Store handler s
  simpa only [bglsKoskConcreteError, hbud] using hle

/-- **Existential post-adversary `ControlProfile` intermediate step for `wordKoskGame`:** an
intermediate step only, falling short of a concrete finite-`n` or `Game.SuccWithin` transfer
(explicit oracle-machine control-overhead maps remain open under `#4088` and `#5285`). For every
polynomially bounded deterministic group schedule `description` and uniform strict oracle-PPT
`(1ⁿ, d, pk)`-aware word KOSK forger `A`, unpacking `A` produces post-adversary existential
witnesses `(c, e, keyC, keyD)` and a polynomially bounded `ControlProfile` `B` (depending on
`(P, description, A)`, independent of `εCoCDH` and hoisted ahead of `Game.SuccWithin`) such that
every `WithinCoCDHControl` bound `εCoCDH` bounds `wordKoskGame` at every `n` by
`bglsKoskConcreteError (savedCoinBudget c e keyC keyD n) (P.G₀.order (description n)) n
(εCoCDH n B)`. Because `(c, e, keyC, keyD)` and `B` are chosen existentially after `A`, this step
yields no concrete bound at any fixed `n` without a caller-supplied clock (compare
`succProbability_wordKoskGame_le_of_runOracle` and `wordKoskEufCma_of_cocdhControlWithin`). -/
theorem exists_wordKoskGame_le_of_cocdhControlWithin
    (P : DecodablePairingGroupFamily) {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length)
    {A : WordKoskForger P.toPairingGroupFamily} (hA : A.IsOraclePPT) :
    ∃ (c e keyC keyD : ℕ) (B : ControlProfile),
      PolynomiallyBounded B.profile ∧
      ∀ {εCoCDH : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (P.G₀.coCdhGame P.G₁ fun n => PMF.pure (description n))
          (WithinCoCDHControl P.toPairingGroupFamily) εCoCDH →
        ∀ n : ℕ,
          (Game.succProbability (wordKoskGame P n (description n) (A n)) : ℝ) ≤
            bglsKoskConcreteError (savedCoinBudget c e keyC keyD n)
              (P.G₀.order (description n)) n (εCoCDH n B) := by
  obtain ⟨keyC, keyD, hkey⟩ :=
    DecodablePairingGroupFamily.exists_descKeyLenBound_G₁
      P.toPairingGroupFamily description hdescription
  obtain ⟨k, Control, _, machine, c, e, hreplay⟩ :=
    exists_savedRawWordReplay_wordInput decWordKoskForgery P.toPairingGroupFamily keyC keyD hA
  obtain ⟨B, hB, hwB⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_bglsKoskBankedCoCDHAdversary P machine c e keyC
      keyD)
  refine ⟨c, e, keyC, keyD, B, hB, fun {εCoCDH} hCoCDH n => ?_⟩
  let adv := bglsKoskBankedCoCDHAdversary P machine c e keyC keyD
  have hle := succProbability_wordKoskGame_le_coCdh_raw P description A machine c e keyC keyD n
    (hkey n) (fun pk hpk => hreplay n (description n) pk hpk (P.G₀.Carrier (description n)) _)
  have hε : (Game.succProbability
      (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) : ℝ) ≤ (εCoCDH n B : ℝ) :=
    NNReal.coe_le_coe.mpr (hCoCDH n B adv (hwB n))
  refine hle.trans ?_
  unfold bglsKoskConcreteError
  gcongr

-- Boundary witness for why `exists_wordKoskGame_le_of_cocdhControlWithin` falls short of a
-- concrete finite-`n` transfer: inflating an unconstrained existential constant `c := 2 ^ N₀`
-- forces `1 < bglsKoskConcreteError` for every `n ≤ N₀` and every `ε ≥ 0`.
private example (N₀ n qOrd : ℕ) (hn : n ≤ N₀) (ε : ℝ) (hε : 0 ≤ ε) :
    1 < bglsKoskConcreteError (savedCoinBudget (2 ^ N₀) 0 0 0 n) qOrd n ε := by
  have hbud : savedCoinBudget (2 ^ N₀) 0 0 0 n = 2 ^ N₀ := by simp [savedCoinBudget]
  have hpow : (2 ^ n : ℝ) ≤ 2 ^ N₀ := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : (1 : ℝ) ≤ (2 ^ N₀ : ℝ) / 2 ^ n := (one_le_div hpos).mpr hpow
  have h2 : (1 : ℝ) < 3 * ((2 * (2 ^ N₀ + 2 ^ N₀ + 1) : ℕ) : ℝ) *
      (((2 ^ N₀ + 2 ^ N₀ + 2 ^ N₀ : ℕ) : ℝ) / 2 ^ n) := by
    have hfac : (6 : ℝ) ≤ 3 * ((2 * (2 ^ N₀ + 2 ^ N₀ + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 6 ≤ 3 * (2 * (2 ^ N₀ + 2 ^ N₀ + 1)))
    have hnum : (2 ^ N₀ : ℝ) / 2 ^ n ≤ ((2 ^ N₀ + 2 ^ N₀ + 2 ^ N₀ : ℕ) : ℝ) / 2 ^ n := by
      gcongr; exact_mod_cast (by omega : 2 ^ N₀ ≤ 2 ^ N₀ + 2 ^ N₀ + 2 ^ N₀)
    nlinarith
  rw [hbud, bglsKoskConcreteError]
  have hnonneg : 0 ≤ (1 : ℝ) / 2 ^ n + ((2 ^ N₀ + 1 : ℕ) : ℝ) / (qOrd : ℝ) := by positivity
  have hmul : 3 * ((2 * (2 ^ N₀ + 2 ^ N₀ + 1) : ℕ) : ℝ) *
      (((2 ^ N₀ + 2 ^ N₀ + 2 ^ N₀ : ℕ) : ℝ) / 2 ^ n) ≤
      3 * ((2 * (2 ^ N₀ + 2 ^ N₀ + 1) : ℕ) : ℝ) *
        (ε + ((2 ^ N₀ + 2 ^ N₀ + 2 ^ N₀ : ℕ) : ℝ) / 2 ^ n) := by gcongr; linarith
  linarith

/-- Recover asymptotic `WordKoskEUFCMA` from concrete `WithinCoCDHControl` bounds negligible
along every polynomially bounded step profile (random-oracle-model, deterministic-schedule,
unregistered step; requires only `PolynomiallyBounded` description lengths). -/
theorem wordKoskEufCma_of_cocdhControlWithin (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} [∀ n, Fintype (P.G₀.Carrier (description n))]
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCoCDH : Game.SuccWithin (P.G₀.coCdhGame P.G₁ fun n => PMF.pure (description n))
      (WithinCoCDHControl P.toPairingGroupFamily) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B)
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length) :
    WordKoskEUFCMA P description :=
  CoCDH.wordKoskEufCma_bgls P (cocdh_of_controlWithin P.toPairingGroupFamily hCoCDH hneg)
    hdescription

end ConcreteKOSK

/-! ### Fixed-clock and existential finite-control distinct-message BGLS reductions -/

section ConcreteDistinct

/-- Concrete Coron co-CDH loss bound for distinct-message BGLS aggregate unforgeability,
parameterized by the saved-coin clock `budget`, group order `order`, security parameter `n`, and
co-CDH success probability `εCoCDH`. -/
@[expose] noncomputable def bglsDistinctConcreteError (budget order n : ℕ) (εCoCDH : ℝ) : ℝ :=
  3 * ((2 * (budget + budget + 1) : ℕ) : ℝ) *
    (εCoCDH + ((budget + budget + budget : ℕ) : ℝ) / 2 ^ n) +
    1 / 2 ^ n + 1 / (order : ℝ)

/-- **Concrete fixed-clock distinct-message BGLS reduction** (zero post-adversary existentials):
for any native word distinct-message forger realized on `(d, pk)` words of length at most `keyLen`
by `machine.runOracle clock` at parameter `n`, bounds `wordDistinctGame` explicitly by
`bglsDistinctConcreteError clock (P.G₀.order (description n)) n` applied to the co-CDH success
probability of `bglsDistinctBankedCoCDHAdversary P ψEncoded machine clock 0 keyLen 0`. -/
theorem succProbability_wordDistinctGame_le_of_runOracle (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    (ψ : (d : P.G₀.Desc) → P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ∀ d, ψ d (P.G₁.generator d) = P.G₀.generator d)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (hψEncoded : ∀ d (u : P.G₁.Carrier d), ψEncoded (d, P.G₁.encode d u) = P.G₀.encode d (ψ d u))
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (n clock keyLen : ℕ)
    (hkey : ∀ u : P.G₁.Carrier (description n),
      (encProd P.G₀.encDesc encBits (description n, P.G₁.encode (description n) u)).length ≤
        keyLen)
    (A : WordAggForger P.toPairingGroupFamily)
    (hA : ∀ pk : List Bool,
      (encProd P.G₀.encDesc encBits (description n, pk)).length ≤ keyLen →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith oracle (encWordForgery <$> A n (description n) pk) s =
          ProbOracleComp.runWith oracle
            (machine.runOracle clock
              (encWordInput P.toPairingGroupFamily ⟨n, description n, pk⟩)) s) :
    (Game.succProbability (wordDistinctGame P n (description n) (A n)) : ℝ) ≤
      bglsDistinctConcreteError clock (P.G₀.order (description n)) n
        (Game.succProbability (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m))
          (bglsDistinctBankedCoCDHAdversary P ψEncoded machine clock 0 keyLen 0) n)) := by
  have hbud : savedCoinBudget clock 0 keyLen 0 n = clock := by simp [savedCoinBudget]
  have hkey0 : ∀ u : P.G₁.Carrier (description n),
      (encProd P.G₀.encDesc encBits (description n, P.G₁.encode (description n) u)).length ≤
        keyLen * (n + 1) ^ 0 := fun u => by simpa only [pow_zero, mul_one] using hkey u
  have hle := succProbability_wordDistinctGame_le_coCdh_raw P description ψ hψ ψEncoded hψEncoded
    A machine clock 0 keyLen 0 n hkey0 fun pk hpk Store handler s =>
      runWith_routeWordProgram_of_runOracle decWordForgery P.toDecodablePairingGroupFamily machine
        n clock keyLen (description n) pk (by simpa only [pow_zero, mul_one] using hpk)
        (A n (description n) pk) (hA pk (by simpa only [pow_zero, mul_one] using hpk)) Store
        handler s
  simpa only [bglsDistinctConcreteError, hbud] using hle

/-- **Existential post-adversary `ControlProfile` intermediate step for `wordDistinctGame`:** an
intermediate step only, falling short of a concrete finite-`n` or `Game.SuccWithin` transfer
(explicit oracle-machine control-overhead maps remain open under `#4088` and `#5285`). For every
polynomially bounded deterministic group schedule `description` and uniform strict oracle-PPT
`(1ⁿ, d, pk)`-aware word distinct-message forger `A`, unpacking `A` produces post-adversary
existential witnesses `(c, e, keyC, keyD)` and a polynomially bounded `ControlProfile` `B`
(depending on `(P, ψEncoded, description, A)`, independent of `εCoCDH` and hoisted ahead of
`Game.SuccWithin`) such that every `WithinCoCDHControl` bound `εCoCDH` bounds `wordDistinctGame`
at every `n` by `bglsDistinctConcreteError (savedCoinBudget c e keyC keyD n)
(P.G₀.order (description n)) n (εCoCDH n B)`. Because `(c, e, keyC, keyD)` and `B` are chosen
existentially after `A`, this step yields no concrete bound at any fixed `n` without a
caller-supplied clock (compare `succProbability_wordDistinctGame_le_of_runOracle` and
`wordDistinctEufCma_of_cocdhControlWithin`). -/
theorem exists_wordDistinctGame_le_of_cocdhControlWithin
    (P : BiDecodablePairingGroupFamily) {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (ψ : (d : P.G₀.Desc) → P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ∀ d, ψ d (P.G₁.generator d) = P.G₀.generator d)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (hψEncoded : ∀ d (u : P.G₁.Carrier d), ψEncoded (d, P.G₁.encode d u) = P.G₀.encode d (ψ d u))
    (hψPoly : ComputableInPolyTime ψEncoded (encProd P.G₀.encDesc encBits) encBits)
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length)
    {A : WordAggForger P.toPairingGroupFamily} (hA : A.IsOraclePPT) :
    ∃ (c e keyC keyD : ℕ) (B : ControlProfile),
      PolynomiallyBounded B.profile ∧
      ∀ {εCoCDH : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (P.G₀.coCdhGame P.G₁ fun n => PMF.pure (description n))
          (WithinCoCDHControl P.toPairingGroupFamily) εCoCDH →
        ∀ n : ℕ,
          (Game.succProbability (wordDistinctGame P n (description n) (A n)) : ℝ) ≤
            bglsDistinctConcreteError (savedCoinBudget c e keyC keyD n)
              (P.G₀.order (description n)) n (εCoCDH n B) := by
  obtain ⟨keyC, keyD, hkey⟩ :=
    DecodablePairingGroupFamily.exists_descKeyLenBound_G₁
      P.toPairingGroupFamily description hdescription
  obtain ⟨k, Control, _, machine, c, e, hreplay⟩ :=
    exists_savedRawWordReplay_wordInput decWordForgery P.toPairingGroupFamily keyC keyD hA
  obtain ⟨B, hB, hwB⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_bglsDistinctBankedCoCDHAdversary P hψPoly machine c e keyC keyD)
  refine ⟨c, e, keyC, keyD, B, hB, fun {εCoCDH} hCoCDH n => ?_⟩
  let adv := bglsDistinctBankedCoCDHAdversary P ψEncoded machine c e keyC keyD
  have hle := succProbability_wordDistinctGame_le_coCdh_raw P description ψ hψ ψEncoded
    hψEncoded A machine c e keyC keyD n (hkey n)
    (fun pk hpk => hreplay n (description n) pk hpk (P.G₀.Carrier (description n)) _)
  have hε : (Game.succProbability
      (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) : ℝ) ≤ (εCoCDH n B : ℝ) :=
    NNReal.coe_le_coe.mpr (hCoCDH n B adv (hwB n))
  refine hle.trans ?_
  unfold bglsDistinctConcreteError
  gcongr

-- Boundary witness for why `exists_wordDistinctGame_le_of_cocdhControlWithin` falls short of a
-- concrete finite-`n` transfer: inflating an unconstrained existential constant `c := 2 ^ N₀`
-- forces `1 < bglsDistinctConcreteError` for every `n ≤ N₀` and every `ε ≥ 0`.
private example (N₀ n qOrd : ℕ) (hn : n ≤ N₀) (ε : ℝ) (hε : 0 ≤ ε) :
    1 < bglsDistinctConcreteError (savedCoinBudget (2 ^ N₀) 0 0 0 n) qOrd n ε := by
  have hbud : savedCoinBudget (2 ^ N₀) 0 0 0 n = 2 ^ N₀ := by simp [savedCoinBudget]
  have hpow : (2 ^ n : ℝ) ≤ 2 ^ N₀ := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : (1 : ℝ) ≤ (2 ^ N₀ : ℝ) / 2 ^ n := (one_le_div hpos).mpr hpow
  have h2 : (1 : ℝ) < 3 * ((2 * (2 ^ N₀ + 2 ^ N₀ + 1) : ℕ) : ℝ) *
      (((2 ^ N₀ + 2 ^ N₀ + 2 ^ N₀ : ℕ) : ℝ) / 2 ^ n) := by
    have hfac : (6 : ℝ) ≤ 3 * ((2 * (2 ^ N₀ + 2 ^ N₀ + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 6 ≤ 3 * (2 * (2 ^ N₀ + 2 ^ N₀ + 1)))
    have hnum : (2 ^ N₀ : ℝ) / 2 ^ n ≤ ((2 ^ N₀ + 2 ^ N₀ + 2 ^ N₀ : ℕ) : ℝ) / 2 ^ n := by
      gcongr; exact_mod_cast (by omega : 2 ^ N₀ ≤ 2 ^ N₀ + 2 ^ N₀ + 2 ^ N₀)
    nlinarith
  rw [hbud, bglsDistinctConcreteError]
  have hnonneg : 0 ≤ (1 : ℝ) / 2 ^ n + 1 / (qOrd : ℝ) := by positivity
  have hmul : 3 * ((2 * (2 ^ N₀ + 2 ^ N₀ + 1) : ℕ) : ℝ) *
      (((2 ^ N₀ + 2 ^ N₀ + 2 ^ N₀ : ℕ) : ℝ) / 2 ^ n) ≤
      3 * ((2 * (2 ^ N₀ + 2 ^ N₀ + 1) : ℕ) : ℝ) *
        (ε + ((2 ^ N₀ + 2 ^ N₀ + 2 ^ N₀ : ℕ) : ℝ) / 2 ^ n) := by gcongr; linarith
  linarith

/-- Recover asymptotic `WordDistinctEUFCMA` from concrete `WithinCoCDHControl` bounds negligible
along every polynomially bounded step profile (random-oracle-model, deterministic-schedule,
unregistered step). -/
theorem wordDistinctEufCma_of_cocdhControlWithin (P : BiDecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} [∀ n, Fintype (P.G₀.Carrier (description n))]
    (ψ : (d : P.G₀.Desc) → P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ∀ d, ψ d (P.G₁.generator d) = P.G₀.generator d)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (hψEncoded : ∀ d (u : P.G₁.Carrier d), ψEncoded (d, P.G₁.encode d u) = P.G₀.encode d (ψ d u))
    (hψPoly : ComputableInPolyTime ψEncoded (encProd P.G₀.encDesc encBits) encBits)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCoCDH : Game.SuccWithin (P.G₀.coCdhGame P.G₁ fun n => PMF.pure (description n))
      (WithinCoCDHControl P.toPairingGroupFamily) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B)
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length) :
    WordDistinctEUFCMA P description :=
  CoCDH.wordDistinctEufCma_bgls P ψ hψ ψEncoded hψEncoded hψPoly
    (cocdh_of_controlWithin P.toPairingGroupFamily hCoCDH hneg) hdescription

end ConcreteDistinct

/-! ### Rogue-key refutations, `ms.Nodup` separation, and `0`-query baselines -/

section Refutations

/-- Native word-level unrestricted BGLS aggregate EUF-CMA game (without `ms.Nodup` or KOSK key
certification): passes `(d, pk)` to `forger`, and accepts iff `AggregateSignature.asigFresh` holds,
all public keys are canonical `G₁` encodings, the signature is a canonical `G₀` encoding, and the
aggregate pairing equation holds on the shared lazy random oracle. -/
@[expose] noncomputable def wordUnrestrictedGame (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (forger : P.G₀.Desc → List Bool → FunctionOracleComp Bool WordForgery) : Game := do
  let (pk, sk) ← ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
  let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
  let ⟨forged, cache, signed⟩ ←
    ProbOracleComp.runWith (ROMSignature.handler (P.blsNativeROMScheme n d) sk)
      (routeWordProgram digestEnc (forger d pk)) ([], [])
  let hs ← (OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
    (hashAll P.toPairingGroupFamily d forged.ms)).run cache
  return AggregateSignature.asigFresh pk forged.pks forged.ms signed &&
    forged.pks.all (fun pk' => P.isElem₁ (d, pk')) &&
    (decide (forged.pks.length = hs.1.length) && P.isElem₀ (d, forged.sig) &&
      (P.pairEncoded (d, forged.sig, P.G₁.encode d (P.G₁.generator d)) ==
        (List.zipWith (fun h pk' => P.pairEncoded (d, P.G₀.encode d h, pk')) hs.1 forged.pks).foldl
          (fun acc x => P.GT.add (d, acc, x)) (P.GT.encode d 0)))

/-- Explicit `0`-query `d`-reading word-level rogue-key forger: given `(n, d, pk)`, outputs
`pks = [pk, -pk]`, duplicate message `ms = [[], []]`, and zero signature `0 : G₀`. -/
@[expose] def wordRogueKeyForger (P : PairingGroupFamily) : WordAggForger P :=
  fun _ d pk => pure ⟨[pk, P.G₁.smul (d, P.G₀.order d - 1, pk)], [[], []], P.G₀.encode d 0⟩

/-- `wordRogueKeyForger` makes zero oracle queries on every input `(n, d, pk)`. -/
theorem isQueryBounded_wordRogueKeyForger (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (pk : List Bool) : (wordRogueKeyForger P n d pk).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `wordRogueKeyForger` is uniform strict oracle PPT on `encWordInput P` (requiring no
computability assumption on any group-description schedule). -/
theorem isOraclePPT_wordRogueKeyForger (P : PairingGroupFamily) :
    (wordRogueKeyForger P).IsOraclePPT := by
  have hcomp : ComputableInPolyTime
      (fun x : WordInput P =>
        let d := x.groupParameters
        WordForgery.mk [x.signerPK, P.G₁.smul (d, P.G₀.order d - 1, x.signerPK)] [[], []]
          (P.G₀.encode d 0))
      (encWordInput P) encWordForgery := by
    have _ := P.G₀.computableInPolyTime_order
    have _ := P.G₁.computableInPolyTime_smul
    have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero (F := P.G₀)
      (by realize_ppt :
        ComputableInPolyTime WordInput.groupParameters (encWordInput P) P.G₀.encDesc)
    realize_ppt
  exact (hcomp.isOraclePPTOn (Operation := Bool)).congr fun _ _ _ _ => rfl

/-- **Exact probability-one rogue-key attack in `wordUnrestrictedGame`:** `wordRogueKeyForger`
succeeds with exact probability `1` (`PMF.pure true`) and `0` queries for every group description
`d`. -/
theorem wordUnrestrictedGame_rogueKeyForger_eq_pure_true (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (n : ℕ) [Fintype (P.G₀.Carrier d)] :
    wordUnrestrictedGame P n d (wordRogueKeyForger P.toPairingGroupFamily n) = PMF.pure true := by
  unfold wordUnrestrictedGame
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ hkeys => ?_
  rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hkeys
  obtain ⟨α, -, hα⟩ := hkeys
  let α' : ZMod (P.G₀.order d) := α
  let pkElem : P.G₁.Carrier d := α' • P.G₁.generator d
  have hα' : P.G₁.encode d pkElem = pk := by
    simpa [pkElem, α', PrimeOrderGroupFamily.Companion.toFamily] using congrArg Prod.fst hα
  rw [← hα']
  have hneg : P.G₁.smul (d, P.G₀.order d - 1, P.G₁.encode d pkElem) = P.G₁.encode d (-pkElem) := by
    rw [P.G₁.smul_encode, ZMod.natCast_self_sub_one, neg_one_smul]
  have he₁_pk : P.isElem₁ (d, P.G₁.encode d pkElem) = true := P.G₁Dec.isElem_encode d pkElem
  have he₁_neg : P.isElem₁ (d, P.G₁.encode d (-pkElem)) = true :=
    P.G₁Dec.isElem_encode d (-pkElem)
  have he₀_zero : P.isElem₀ (d, P.G₀.encode d 0) = true :=
    P.toDecodableG₀.isElem_encode d (0 : P.G₀.Carrier d)
  have h₁ : (ROMSignature.oracle (P.G₀.Carrier d) ([] : List Bool)).run [] =
      (PMF.uniformOfFintype (P.G₀.Carrier d)).bind fun c => PMF.pure (c, [([], c)]) :=
    ROMSignature.run_oracle_of_lookup_eq_none rfl
  have h₂ : ∀ c : P.G₀.Carrier d,
      (ROMSignature.oracle (P.G₀.Carrier d) ([] : List Bool)).run [([], c)] =
        PMF.pure (c, [([], c)]) :=
    fun c => ROMSignature.run_oracle_of_lookup_eq_some (by simp)
  simp only [wordRogueKeyForger, ROMSignature.routeWordProgram, OracleComp.interpret_pure,
    ProbOracleComp.runWith_pure, hashAll, interp_norm]
  rw [hneg]
  simp [h₁, h₂, he₁_pk, he₁_neg, he₀_zero, AggregateSignature.asigFresh,
    P.pairEncoded_encode, P.GT.add_encode, PMF.bind_const]

/-- **`ms.Nodup` rogue-key separation:** the exact same `0`-query `wordRogueKeyForger` succeeds
with exact probability `0` (`PMF.pure false`) in `wordDistinctGame` because `ms = [[], []]` is not
pairwise distinct. -/
theorem wordDistinctGame_wordRogueKeyForger_eq_pure_false (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (n : ℕ) [Fintype (P.G₀.Carrier d)] :
    wordDistinctGame P n d (wordRogueKeyForger P.toPairingGroupFamily n) = PMF.pure false := by
  simp [wordDistinctGame, wordRogueKeyForger, ROMSignature.routeWordProgram,
    ProbOracleComp.runWith_pure, interp_norm, pmf_norm, hashAll]

/-- Concrete rogue-key refutation for word-level `wordUnrestrictedGame` over any resource
predicate `Within` admitting `wordRogueKeyForger` at some `(n, r)` with `ε n r < 1`. -/
theorem not_wordUnrestrictedGame_succWithin_of_lt_one (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    {Resource : Type*}
    {Within : ℕ → Resource → WordAggForger P.toPairingGroupFamily → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (wordRogueKeyForger P.toPairingGroupFamily))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun forger m => wordUnrestrictedGame P m (description m) (forger m))
      Within ε := by
  refine Game.SuccWithin.not_of_lt n r (wordRogueKeyForger P.toPairingGroupFamily) hw ?_
  rw [wordUnrestrictedGame_rogueKeyForger_eq_pure_true]
  simpa [Game.succProbability] using hε

/-- Asymptotic refutation of unrestricted plain BGLS aggregate EUF-CMA against uniform strict
oracle-PPT `(1ⁿ, d, pk)`-aware word forgers for EVERY group-description schedule `description`
(requiring no computability assumption on `description`). -/
theorem not_wordUnrestrictedEUFCMA (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))] :
    ¬ Game.Indistinguishable
      (fun (forger : WordAggForger P.toPairingGroupFamily) n =>
        wordUnrestrictedGame P n (description n) (forger n))
      (fun _ _ => PMF.pure false) WordAggForger.IsOraclePPT := by
  intro hind
  have hneg := Game.Indistinguishable.negligible_succProbability hind
    (wordRogueKeyForger P.toPairingGroupFamily)
    (isOraclePPT_wordRogueKeyForger P.toPairingGroupFamily)
  have hconst : (fun n => Game.succProbability
      (wordUnrestrictedGame P n (description n)
        (wordRogueKeyForger P.toPairingGroupFamily n))) = fun _ => 1 := by
    funext n
    rw [wordUnrestrictedGame_rogueKeyForger_eq_pure_true]
    simp [Game.succProbability]
  exact not_negligible_const one_ne_zero (hconst ▸ hneg)

/-- Trivial `0`-query `d`-reading word KOSK forger outputting `([pk], [[]], [none], 0 : G₀)`. -/
@[expose] def wordKoskZeroSigForger (P : PairingGroupFamily) : WordKoskForger P :=
  fun _ d pk => pure ⟨[pk], [[]], [none], P.G₀.encode d 0⟩

/-- Trivial `0`-query `d`-reading word distinct-message forger outputting `([pk], [[]], 0 : G₀)`. -/
@[expose] def wordDistinctZeroSigForger (P : PairingGroupFamily) : WordAggForger P :=
  fun _ d pk => pure ⟨[pk], [[]], P.G₀.encode d 0⟩

/-- `wordKoskZeroSigForger` makes zero oracle queries on every input `(n, d, pk)`. -/
theorem isQueryBounded_wordKoskZeroSigForger (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (pk : List Bool) : (wordKoskZeroSigForger P n d pk).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `wordDistinctZeroSigForger` makes zero oracle queries on every input `(n, d, pk)`. -/
theorem isQueryBounded_wordDistinctZeroSigForger (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (pk : List Bool) : (wordDistinctZeroSigForger P n d pk).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `wordKoskZeroSigForger` is uniform strict oracle PPT on `encWordInput P` (requiring no
computability assumption on any group-description schedule). -/
theorem isOraclePPT_wordKoskZeroSigForger (P : PairingGroupFamily) :
    (wordKoskZeroSigForger P).IsOraclePPT := by
  have hcomp : ComputableInPolyTime
      (fun x : WordInput P =>
        WordKoskForgery.mk [x.signerPK] [[]] [none] (P.G₀.encode x.groupParameters 0))
      (encWordInput P) encWordKoskForgery := by
    have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero (F := P.G₀)
      (by realize_ppt :
        ComputableInPolyTime WordInput.groupParameters (encWordInput P) P.G₀.encDesc)
    realize_ppt
  exact (hcomp.isOraclePPTOn (Operation := Bool)).congr fun _ _ _ _ => rfl

/-- `wordDistinctZeroSigForger` is uniform strict oracle PPT on `encWordInput P` (requiring no
computability assumption on any group-description schedule). -/
theorem isOraclePPT_wordDistinctZeroSigForger (P : PairingGroupFamily) :
    (wordDistinctZeroSigForger P).IsOraclePPT := by
  have hcomp : ComputableInPolyTime
      (fun x : WordInput P =>
        WordForgery.mk [x.signerPK] [[]] (P.G₀.encode x.groupParameters 0))
      (encWordInput P) encWordForgery := by
    have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero (F := P.G₀)
      (by realize_ppt :
        ComputableInPolyTime WordInput.groupParameters (encWordInput P) P.G₀.encDesc)
    realize_ppt
  exact (hcomp.isOraclePPTOn (Operation := Bool)).congr fun _ _ _ _ => rfl

/-- Trivial `0`-query `d`-reading word KOSK forger outputting `([pk], [[]], [none], g₀ : G₀)`. -/
@[expose] def wordKoskGenSigForger (P : PairingGroupFamily) : WordKoskForger P :=
  fun _ d pk => pure ⟨[pk], [[]], [none], P.G₀.encode d (P.G₀.generator d)⟩

/-- Trivial `0`-query `d`-reading word distinct-message forger outputting
`([pk], [[]], g₀ : G₀)`. -/
@[expose] def wordDistinctGenSigForger (P : PairingGroupFamily) : WordAggForger P :=
  fun _ d pk => pure ⟨[pk], [[]], P.G₀.encode d (P.G₀.generator d)⟩

/-- `wordKoskGenSigForger` makes zero oracle queries on every input `(n, d, pk)`. -/
theorem isQueryBounded_wordKoskGenSigForger (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (pk : List Bool) : (wordKoskGenSigForger P n d pk).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `wordDistinctGenSigForger` makes zero oracle queries on every input `(n, d, pk)`. -/
theorem isQueryBounded_wordDistinctGenSigForger (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (pk : List Bool) : (wordDistinctGenSigForger P n d pk).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `wordKoskGenSigForger` is uniform strict oracle PPT on `encWordInput P` (requiring no
computability assumption on any group-description schedule). -/
theorem isOraclePPT_wordKoskGenSigForger (P : PairingGroupFamily) :
    (wordKoskGenSigForger P).IsOraclePPT := by
  have hcomp : ComputableInPolyTime
      (fun x : WordInput P =>
        WordKoskForgery.mk [x.signerPK] [[]] [none]
          (P.G₀.encode x.groupParameters (P.G₀.generator x.groupParameters)))
      (encWordInput P) encWordKoskForgery := by
    have _ := P.G₀.computableInPolyTime_generator.comp
      (by realize_ppt :
        ComputableInPolyTime WordInput.groupParameters (encWordInput P) P.G₀.encDesc)
    realize_ppt
  exact (hcomp.isOraclePPTOn (Operation := Bool)).congr fun _ _ _ _ => rfl

/-- `wordDistinctGenSigForger` is uniform strict oracle PPT on `encWordInput P` (requiring no
computability assumption on any group-description schedule). -/
theorem isOraclePPT_wordDistinctGenSigForger (P : PairingGroupFamily) :
    (wordDistinctGenSigForger P).IsOraclePPT := by
  have hcomp : ComputableInPolyTime
      (fun x : WordInput P =>
        WordForgery.mk [x.signerPK] [[]]
          (P.G₀.encode x.groupParameters (P.G₀.generator x.groupParameters)))
      (encWordInput P) encWordForgery := by
    have _ := P.G₀.computableInPolyTime_generator.comp
      (by realize_ppt :
        ComputableInPolyTime WordInput.groupParameters (encWordInput P) P.G₀.encDesc)
    realize_ppt
  exact (hcomp.isOraclePPTOn (Operation := Bool)).congr fun _ _ _ _ => rfl

private theorem mem_support_eval_G₁_nonzeroSigKeyGen (P : PairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) {pk sk : List Bool}
    (hmem : (pk, sk) ∈ (ProbComp.eval (P.G₁.toFamily.nonzeroSigKeyGen n d)).support) :
    ∃ α : ZMod (P.G₀.order d), α ≠ 0 ∧ pk = P.G₁.encode d (α • P.G₁.generator d) := by
  obtain ⟨α, hα, hpk, -⟩ := P.G₁.toFamily.mem_support_eval_nonzeroSigKeyGen n d hmem
  exact ⟨α, hα, hpk⟩

/-- `wordKoskZeroSigForger` loses `wordKoskGame` with exact probability `0` (`PMF.pure false`)
because `nonzeroSigKeyGen` samples `pk = encode₁ (α • g₁)` with `α ≠ 0` and `wordKoskGame` rejects
zero digests `h = 0`. -/
theorem wordKoskGame_zeroSig_eq_pure_false (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (n : ℕ) [Fintype (P.G₀.Carrier d)] :
    wordKoskGame P n d (wordKoskZeroSigForger P.toPairingGroupFamily n) = PMF.pure false := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  unfold wordKoskGame
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ hkeys => ?_
  obtain ⟨α, hα, rfl⟩ :=
    mem_support_eval_G₁_nonzeroSigKeyGen P.toPairingGroupFamily n d hkeys
  simp only [wordKoskZeroSigForger, routeWordProgram, OracleComp.interpret_pure,
    ProbOracleComp.runWith_pure, hashAll, List.mapM_cons, List.mapM_nil, interp_norm,
    StateT.run_bind, StateT.run_pure, pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨h, _⟩ _ => ?_
  by_cases hh : h = 0
  · subst hh
    simp
  · have hne : P.pair d (0 : P.G₀.Carrier d) (P.G₁.generator d) ≠
        0 + P.pair d h (α • P.G₁.generator d) := by
      intro heq
      simp only [map_zero, LinearMap.zero_apply, zero_add] at heq
      have h0 : α • h = 0 := P.pair_right_generator_injective d (by
        dsimp only
        rw [map_smul, LinearMap.smul_apply, map_zero, LinearMap.zero_apply, ← map_smul, ← heq])
      exact hh (by rw [← inv_smul_smul₀ hα h, h0, smul_zero])
    have hpairF : (P.pairEncoded (d, P.G₀.encode d 0, P.G₁.encode d (P.G₁.generator d)) ==
        P.GT.add (d, P.GT.encode d 0,
          P.pairEncoded (d, P.G₀.encode d h, P.G₁.encode d (α • P.G₁.generator d)))) = false := by
      rw [P.pairEncoded_encode, P.pairEncoded_encode, P.GT.add_encode, beq_eq_false_iff_ne]
      exact fun heq => hne (P.GT.encode_injective d heq)
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons, List.foldl_nil,
      hpairF, Bool.and_false]

/-- `wordDistinctZeroSigForger` loses `wordDistinctGame` with exact probability `0`
(`PMF.pure false`) because `nonzeroSigKeyGen` samples `pk = encode₁ (α • g₁)` with `α ≠ 0` and
`wordAggregateVerify` rejects zero digests `h = 0`. -/
theorem wordDistinctGame_zeroSig_eq_pure_false (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (n : ℕ) [Fintype (P.G₀.Carrier d)] :
    wordDistinctGame P n d (wordDistinctZeroSigForger P.toPairingGroupFamily n) =
      PMF.pure false := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  unfold wordDistinctGame
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ hkeys => ?_
  obtain ⟨α, hα, rfl⟩ :=
    mem_support_eval_G₁_nonzeroSigKeyGen P.toPairingGroupFamily n d hkeys
  simp only [wordDistinctZeroSigForger, routeWordProgram, OracleComp.interpret_pure,
    ProbOracleComp.runWith_pure, hashAll, List.mapM_cons, List.mapM_nil, interp_norm,
    StateT.run_bind, StateT.run_pure, pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨h, _⟩ _ => ?_
  by_cases hh : h = 0
  · subst hh
    rw [wordAggregateVerify_eq_false_of_mem_zero_digest P d _ List.mem_cons_self _,
      Bool.and_false]
  · have hfalse : wordAggregateVerify P d [P.G₁.encode d (α • P.G₁.generator d)] [h]
        (P.G₀.encode d 0) = false := Bool.eq_false_iff.mpr fun ht => by
      obtain ⟨typedPks, σ, _, _, _, _, hpks, hdec, hv⟩ :=
        (wordAggregateVerify_eq_true_iff P d _ _ _).mp ht
      have htp : typedPks = [α • P.G₁.generator d] :=
        List.map_injective_iff.mpr (P.G₁.encode_injective d) hpks.symm
      have hσ : σ = 0 := Option.some.inj (hdec.symm.trans (P.decode₀_encode d 0))
      subst htp hσ
      have hpair := hv.2
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil,
        add_zero, map_zero, LinearMap.zero_apply] at hpair
      have h0 : α • h = 0 := P.pair_right_generator_injective d (by
        dsimp only
        rw [map_smul, LinearMap.smul_apply, map_zero, LinearMap.zero_apply, ← map_smul, ← hpair])
      exact hh (by rw [← inv_smul_smul₀ hα h, h0, smul_zero])
    rw [hfalse, Bool.and_false]

private theorem inv_le_succProbability_wordGenSig_aux (P : PairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (acc : List Bool → List (P.G₀.Carrier d) → Bool)
    (hacc : ∀ α : ZMod (P.G₀.order d), α ≠ 0 →
      acc (P.G₁.encode d (α • P.G₁.generator d)) [α⁻¹ • P.G₀.generator d] = true) :
    (P.G₀.order d : ℝ≥0)⁻¹ ≤
      Game.succProbability (do
        let (pk, _) ← ProbComp.eval (P.G₁.toFamily.nonzeroSigKeyGen n d)
        let hs ← (OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
          (hashAll P d [[]])).run []
        return acc pk hs.1) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hcard : Fintype.card (P.G₀.Carrier d) = P.G₀.order d := by
    rw [← Nat.card_eq_fintype_card]
    exact P.G₀.card_carrier d
  refine Game.le_succProbability_iff_le_apply_true.mpr (ENNReal.coe_inv_le.trans ?_)
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ENNReal.coe_natCast]
  refine PMF.le_bind_apply_on_support _ fun ⟨pk, sk⟩ hk => ?_
  obtain ⟨α, hα, rfl⟩ := mem_support_eval_G₁_nonzeroSigKeyGen P n d hk
  have horacle : (ROMSignature.oracle (P.G₀.Carrier d) ([] : List Bool)).run [] =
      (PMF.uniformOfFintype (P.G₀.Carrier d)).bind fun c => PMF.pure (c, [([], c)]) :=
    ROMSignature.run_oracle_of_lookup_eq_none rfl
  simp only [hashAll, List.mapM_cons, List.mapM_nil, interp_norm, StateT.run_bind,
    StateT.run_pure, horacle, pmf_norm, PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ (α⁻¹ • P.G₀.generator d))
  simp [hacc α hα, PMF.uniformOfFintype_apply, hcard]

/-- `wordKoskGenSigForger` succeeds in `wordKoskGame` with probability at least `(order d)⁻¹`. -/
theorem inv_le_succProbability_wordKoskGame_genSig (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (n : ℕ) [Fintype (P.G₀.Carrier d)] :
    (P.G₀.order d : ℝ≥0)⁻¹ ≤
      Game.succProbability (wordKoskGame P n d
        (wordKoskGenSigForger P.toPairingGroupFamily n)) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have he : P.isElem₀ (d, P.G₀.encode d (P.G₀.generator d)) = true :=
    P.toDecodableG₀.isElem_encode d (P.G₀.generator d)
  simpa only [wordKoskGame, wordKoskGenSigForger, routeWordProgram, ProbOracleComp.runWith_pure,
    interp_norm, pmf_norm] using
    inv_le_succProbability_wordGenSig_aux P.toPairingGroupFamily n d
      (fun pk hs => wordKoskAdmissible P.toPairingGroupFamily d pk [pk] [[]] [none] [] &&
        (decide ([pk].length = hs.length) &&
          hs.all (fun h => P.G₀.encode d h != P.G₀.encode d 0) &&
          P.isElem₀ (d, P.G₀.encode d (P.G₀.generator d)) &&
          (P.pairEncoded (d, P.G₀.encode d (P.G₀.generator d),
              P.G₁.encode d (P.G₁.generator d)) ==
            (List.zipWith (fun h pk' => P.pairEncoded (d, P.G₀.encode d h, pk')) hs [pk]).foldl
              (fun acc x => P.GT.add (d, acc, x)) (P.GT.encode d 0))))
      fun α hα => by
        have hpkNe : P.G₁.encode d (α • P.G₁.generator d) ≠ P.G₁.encode d 0 := fun heq =>
          hα (P.G₁.toFamily.smul_generator_injective d
            (by simpa only [zero_smul] using P.G₁.encode_injective d heq))
        have hhNe : P.G₀.encode d (α⁻¹ • P.G₀.generator d) ≠ P.G₀.encode d 0 := fun heq =>
          inv_ne_zero hα (P.G₀.smul_generator_injective d
            (by simpa only [zero_smul] using P.G₀.encode_injective d heq))
        simp [wordKoskAdmissible, AggregateSignature.asigFresh, wordKoskCertified, hpkNe, hhNe, he,
          P.pairEncoded_encode, P.GT.add_encode, map_smul, LinearMap.smul_apply, smul_inv_smul₀ hα]

/-- `wordDistinctGenSigForger` succeeds in `wordDistinctGame` with probability at least
`(order d)⁻¹`. -/
theorem inv_le_succProbability_wordDistinctGame_genSig (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (n : ℕ) [Fintype (P.G₀.Carrier d)] :
    (P.G₀.order d : ℝ≥0)⁻¹ ≤
      Game.succProbability (wordDistinctGame P n d
        (wordDistinctGenSigForger P.toPairingGroupFamily n)) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  simpa only [wordDistinctGame, wordDistinctGenSigForger, routeWordProgram,
    ProbOracleComp.runWith_pure, interp_norm, pmf_norm] using
    inv_le_succProbability_wordGenSig_aux P.toPairingGroupFamily n d
      (fun pk hs => decide ([[]] : List (List Bool)).Nodup &&
        AggregateSignature.asigFresh pk [pk] [[]] [] &&
        wordAggregateVerify P d [pk] hs (P.G₀.encode d (P.G₀.generator d)))
      fun α hα => by
        have hhNe : α⁻¹ • P.G₀.generator d ≠ 0 := fun h0 =>
          inv_ne_zero hα (P.G₀.smul_generator_injective d (by simpa only [zero_smul] using h0))
        have hhon := wordAggregateVerify_honest P d [α] [α⁻¹ • P.G₀.generator d] (by simp) rfl
          (List.nodup_singleton _) (fun s hs => (List.mem_singleton.mp hs) ▸ hα)
          (fun x hx => (List.mem_singleton.mp hx) ▸ hhNe)
        have hhon' : wordAggregateVerify P d [P.G₁.encode d (α • P.G₁.generator d)]
            [α⁻¹ • P.G₀.generator d] (P.G₀.encode d (P.G₀.generator d)) = true := by
          simpa only [List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left,
            List.sum_cons, List.sum_nil, add_zero, smul_inv_smul₀ hα] using hhon
        simp [AggregateSignature.asigFresh, hhon']

/-- Concrete small-order refutation for `wordKoskGame`: any `Within` predicate admitting
`wordKoskGenSigForger` at `(n, r)` fails `Game.SuccWithin` below `(order (description n))⁻¹`. -/
theorem not_wordKoskGame_succWithin_of_inv_order (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    {Resource : Type*}
    {Within : ℕ → Resource → WordKoskForger P.toPairingGroupFamily → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (wordKoskGenSigForger P.toPairingGroupFamily))
    (hε : ε n r < (P.G₀.order (description n) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
      (fun forger m => wordKoskGame P m (description m) (forger m))
      Within ε :=
  Game.SuccWithin.not_of_lt n r (wordKoskGenSigForger P.toPairingGroupFamily) hw
    (hε.trans_le (inv_le_succProbability_wordKoskGame_genSig P (description n) n))

/-- Concrete small-order refutation for `wordDistinctGame`: any `Within` predicate admitting
`wordDistinctGenSigForger` at `(n, r)` fails `Game.SuccWithin` below
`(order (description n))⁻¹`. -/
theorem not_wordDistinctGame_succWithin_of_inv_order (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    {Resource : Type*}
    {Within : ℕ → Resource → WordAggForger P.toPairingGroupFamily → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (wordDistinctGenSigForger P.toPairingGroupFamily))
    (hε : ε n r < (P.G₀.order (description n) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (fun forger m => wordDistinctGame P m (description m) (forger m))
      Within ε :=
  Game.SuccWithin.not_of_lt n r (wordDistinctGenSigForger P.toPairingGroupFamily) hw
    (hε.trans_le (inv_le_succProbability_wordDistinctGame_genSig P (description n) n))

end Refutations

end Cslib.Crypto.BGLS
