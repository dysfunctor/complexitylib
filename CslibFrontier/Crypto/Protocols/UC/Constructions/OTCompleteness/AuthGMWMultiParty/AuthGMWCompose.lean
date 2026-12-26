/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.MultiSession
public import CslibFrontier.Crypto.Protocols.UC.HetMultiSession
public import CslibFrontier.Crypto.Protocols.UC.PairEmbed
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW
public import CslibFrontier.Crypto.Protocols.UC.SFE
public import CslibFrontier.Crypto.Protocols.MPC.CircuitEval
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.Compose
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulRealize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHCom
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWProtocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Layout
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSecurity
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulation
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial

/-!
# Intermediate Synchronous-Barrier Bit-OT UC Composition Steps for Multi-Party Malicious GMW

This module records intermediate call-bounded statistical synchronous-barrier UC composition steps
for `n`-party `fMultiHCom`, `fAuthGMW`, and Boolean-circuit `MaliciousGMW` over pairwise bit OT
(`fot Bool`). These composed realizations inherit `authGMWHybrid`'s and `multiHComHybrid`'s
embedded synchronous-barrier / shared-broadcast / `C`-branching stand-ins, `hComHybrid0`'s
authenticated-channel outer-network wire guards, and call-bounded / fixed-circuit parameters (`cap`,
`C`), so they fall short of a distributed, party-local, `C`-independent, circuit-independent
strict-PPT UC realization; GitHub issues `#1212` and `#5285` remain open.

Specifically, we compose:
1. `multiHComHybrid n cap` with pairwise `hCom2ProtocolOfFot (multiHComPairCap n cap)` via
   `realizes_multiHCom_of_hCom2` and `realizes_hCom2_of_fot`, yielding `multiHComProtocolOfFot`
   realizing `fMultiHCom n cap`.
2. `authGMWHybrid n cap` with `multiHComProtocolOfFot n (authGMWMultiCap n cap)` and pairwise
   `hComMulProtocolOfFot (authGMWPairCap cap)` via `Realizes.composeHetFamily_trans`, yielding
   `authGMWProtocolOfFot` realizing `fAuthGMW n cap` (`realizes_authGMW_of_fot_syncBarrier`).
3. `maliciousGMWAuthHybrid n wIn wOut C` with `authGMWProtocol` and with `authGMWProtocolOfFot`
   via `Realizes.compose_trans`, yielding `maliciousGMWProtocolOfHComMul` and
   `maliciousGMWProtocolOfFot` realizing `fsfe (MPC.circuitFunctionality n wIn wOut C)`
   (`realizes_maliciousGMW_of_hComMul_syncBarrier`, `realizes_maliciousGMW_of_fot_syncBarrier`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiHComFotNQ`, `Cslib.Crypto.Protocols.UC.MultiHComFotNR`: network
  query/reply types of `multiHComProtocolOfFot`.
* `Cslib.Crypto.Protocols.UC.multiHComFotPoly`: explicit polynomial call-bound combinator for
  `multiHComProtocolOfFot`.
* `Cslib.Crypto.Protocols.UC.multiHComProtocolOfFot`: composed `fMultiHCom` protocol over pairwise
  bit OT (`fot Bool`).
* `Cslib.Crypto.Protocols.UC.AuthGMWFotNQ`, `Cslib.Crypto.Protocols.UC.AuthGMWFotNR`,
  `Cslib.Crypto.Protocols.UC.authGMWFotSubs`: heterogeneous sub-protocol family for composing
  `authGMWHybrid` down to pairwise bit OT (`fot Bool`).
* `Cslib.Crypto.Protocols.UC.authGMWFotPoly`: explicit polynomial call-bound combinator for
  `authGMWProtocolOfFot`.
* `Cslib.Crypto.Protocols.UC.authGMWProtocolOfFot`: composed `fAuthGMW` protocol over pairwise bit
  OT (`fot Bool`).
* `Cslib.Crypto.Protocols.UC.maliciousGMWProtocolOfHComMul`: composed `MaliciousGMW` protocol over
  `authGMWProtocol`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWProtocolOfFot`: composed `MaliciousGMW` protocol over
  pairwise bit OT (`fot Bool`).

## Main results

* `Cslib.Crypto.Protocols.UC.multiHComProtocolOfFot_polyBounded`: explicit polynomial bound for
  `multiHComProtocolOfFot`.
* `Cslib.Crypto.Protocols.UC.realizes_multiHCom_of_fot`: `multiHComProtocolOfFot n cap` UC-realizes
  `fMultiHCom n cap` within the `multiHComHybrid` / `hComHybrid0` model.
* `Cslib.Crypto.Protocols.UC.authGMWProtocolOfFot_polyBounded`: explicit polynomial bound for
  `authGMWProtocolOfFot`.
* `Cslib.Crypto.Protocols.UC.realizes_authGMW_of_fot_syncBarrier`: `authGMWProtocolOfFot n cap`
  UC-realizes `fAuthGMW n cap` within the synchronous-barrier `authGMWHybrid` model.
* `Cslib.Crypto.Protocols.UC.maliciousGMWProtocolOfHComMul_polyBounded`: explicit polynomial bound
  for `maliciousGMWProtocolOfHComMul`.
* `Cslib.Crypto.Protocols.UC.realizes_maliciousGMW_of_hComMul_syncBarrier`:
  `maliciousGMWProtocolOfHComMul` UC-realizes `fsfe (MPC.circuitFunctionality n wIn wOut C)` in
  the `authGMWHybrid` model.
* `Cslib.Crypto.Protocols.UC.maliciousGMWProtocolOfFot_polyBounded`: explicit polynomial bound for
  `maliciousGMWProtocolOfFot`.
* `Cslib.Crypto.Protocols.UC.realizes_maliciousGMW_of_fot_syncBarrier`: `maliciousGMWProtocolOfFot`
  UC-realizes `fsfe (MPC.circuitFunctionality n wIn wOut C)` within the `authGMWHybrid` model.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC realization
  and hybrid composition adapted to this library's call-bounded static-corruption port model.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  UC commitment interface.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party GMW protocol context.
-/

namespace Cslib.Crypto.Protocols.UC

section AuthGMWCompose

/-! ### Composed `fMultiHCom` over pairwise bit OT (`fot`) -/

/-- Network query type of `multiHComProtocolOfFot n`. -/
public abbrev MultiHComFotNQ (n : ℕ) :=
  MultiNetQ (pairCount n) (MultiHComNetQ n)
    (RoutedNetQ n HComInput
      (MultiNetQ 2 Empty
        (RoutedNetQ 2 HComInput
          (DynNetQ ℕ HCom.HComNetQ
            (RoutedNetQ 2 (OTInput (List Bool))
              (DynNetQ ℕ StringOTNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor)))))))

/-- Network reply type of `multiHComProtocolOfFot`. -/
public abbrev MultiHComFotNR :=
  MultiHComNetR ⊕
    RoutedNetR HComOutput
      (Empty ⊕
        RoutedNetR HComOutput
          (HCom.HComNetR ⊕
            RoutedNetR (OTOutput (List Bool))
              (StringOTNetR ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)))

/-- Polynomial call-bound combinator for `multiHComProtocolOfFot n cap` given a bound `pCap` on
`cap`. -/
@[expose] public noncomputable def multiHComFotPoly (n : ℕ) (pCap : Polynomial ℕ) : Polynomial ℕ :=
  let pPair := (Polynomial.C n * (Polynomial.X + 1) + 1) * pCap
  let pHCom2 := 6 * ((8 * Polynomial.X + 3) * (16 * pPair + 22 * Polynomial.X + 13)) + 2
  (Polynomial.C (n + 2) + 1) * (Polynomial.C (pairCount n) * pHCom2 + 1) +
    Polynomial.C (pairCount n) * pHCom2

/-- Composed `n`-party `fMultiHCom` protocol realized over pairwise bit OT (`fot`), instantiating
`multiHComHybrid` with `hCom2ProtocolOfFot`. -/
@[expose] public def multiHComProtocolOfFot (n : ℕ) (cap : ℕ → ℕ) :
    Protocol n (MultiHComInput n) (MultiHComOutput n) (MultiHComFotNQ n) MultiHComFotNR :=
  composeFamily (multiHComHybrid n cap) fun e =>
    (hCom2ProtocolOfFot (multiHComPairCap n cap)).embedPair
      (pair0 e) (pair1 e) (pair0_ne_pair1 e)

private theorem multiHComPairCap_polyLe (n : ℕ) {cap : ℕ → ℕ} {pCap : Polynomial ℕ}
    (hcap : ∀ κ, cap κ ≤ pCap.eval κ) :
    ∀ κ, multiHComPairCap n cap κ ≤
      ((Polynomial.C n * (Polynomial.X + 1) + 1) * pCap).eval κ := by
  intro κ
  simp only [multiHComPairCap, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X]
  exact Nat.mul_le_mul (Nat.le_refl _) (hcap κ)

/-- Explicit polynomial bound on `multiHComProtocolOfFot n cap` whenever `cap` is bounded by
`pCap`. -/
public theorem multiHComProtocolOfFot_polyBounded {cap : ℕ → ℕ} {pCap : Polynomial ℕ}
    (hcap : ∀ κ, cap κ ≤ pCap.eval κ) (n : ℕ) :
    (multiHComProtocolOfFot n cap).PolyBounded (multiHComFotPoly n pCap) := by
  have hpPair := multiHComPairCap_polyLe n hcap
  have hSub : ∀ e : Fin (pairCount n),
      ((hCom2ProtocolOfFot (multiHComPairCap n cap)).embedPair
        (pair0 e) (pair1 e) (pair0_ne_pair1 e)).PolyBounded
        (6 * ((8 * Polynomial.X + 3) *
          (16 * ((Polynomial.C n * (Polynomial.X + 1) + 1) * pCap) +
            22 * Polynomial.X + 13)) + 2) :=
    fun e => (hCom2ProtocolOfFot_polyBounded hpPair).embedPair
      (pair0 e) (pair1 e) (pair0_ne_pair1 e)
  exact composeFamily_polyBounded (multiHComHybrid_polyBounded n cap) hSub

/-- Intermediate step of `#1212` (call-bounded, static-corruption, pull-based UC port model only;
no `Adversary.IsPPT`, `Computational.EmulatesOn`, or interactive Turing machine UC [Canetti2020]
claim; `#1212` remains open): `multiHComProtocolOfFot n cap` UC-realizes `fMultiHCom n cap` in
the bidirectional pairwise 1-out-of-2 bit-OT (`fot Bool`) hybrid model whenever
`Cslib.PolynomiallyBounded cap`. Retains `multiHComHybrid`'s *implicit* shared-state
non-equivocating authenticated broadcast abstraction `MultiHComHybridState.pub` (not an explicit
`fbc` subroutine) and unconditional synchronous abort (`MultiHComNetQ.abort` / `setAbortAll`),
together with `hComHybrid0`'s authenticated-channel outer-network wire guards. -/
public theorem realizes_multiHCom_of_fot {n : ℕ} {cap : ℕ → ℕ}
    (hcap : Cslib.PolynomiallyBounded cap) :
    Realizes (multiHComProtocolOfFot n cap) (fMultiHCom n cap) := by
  have hPairCap : Cslib.PolynomiallyBounded (multiHComPairCap n cap) :=
    multiHComPairCap_polynomiallyBounded n hcap
  obtain ⟨pCap, hpCap⟩ := hcap.exists_polynomial_le
  exact realizes_multiHCom_of_hCom2 hcap
    (hCom2ProtocolOfFot (multiHComPairCap n cap))
    (hCom2ProtocolOfFot_polyBounded (multiHComPairCap_polyLe n fun κ => (hpCap κ).2))
    (realizes_hCom2_of_fot hPairCap)

/-! ### Composed `fAuthGMW` over pairwise bit OT (`fot`) -/

/-- Sub-protocol network query types for composing `authGMWHybrid n` down to pairwise bit OT
(`fot`). -/
@[expose] public def AuthGMWFotNQ (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (MultiHComFotNQ n)
    fun _ => HetMultiNetQ 2 MulNetQ fun j => RoutedNetQ 2 (HComMulSubIn j) (HComMulFotNQ j)

/-- Sub-protocol network reply types for composing `authGMWHybrid n` down to pairwise bit OT
(`fot`). -/
@[expose] public def AuthGMWFotNR (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases MultiHComFotNR
    fun _ => MulNetR ⊕ (j : Fin 2) × RoutedNetR (HComMulSubOut j) (HComMulFotNR j)

/-- Heterogeneous sub-protocol family instantiating `authGMWHybrid n cap`'s `fMultiHCom` and
pairwise `fHComMul` sessions with their bit-OT (`fot`) realizations. -/
@[expose] public def authGMWFotSubs (n : ℕ) (cap : ℕ → ℕ) :
    (j : Fin (pairCount n + 1)) →
      Protocol n (AuthGMWSubIn n j) (AuthGMWSubOut n j) (AuthGMWFotNQ n j) (AuthGMWFotNR n j) :=
  Fin.cases
    (multiHComProtocolOfFot n (authGMWMultiCap n cap))
    fun e =>
      (hComMulProtocolOfFot (authGMWPairCap cap)).embedPair
        (pair0 e) (pair1 e) (pair0_ne_pair1 e)

/-- Polynomial call-bound combinator for `authGMWProtocolOfFot n cap` given a bound `pCap` on
`cap`. -/
@[expose] public noncomputable def authGMWFotPoly (n : ℕ) (pCap : Polynomial ℕ) : Polynomial ℕ :=
  let pMulti :=
    ((Polynomial.C n + 2) + 3 * (Polynomial.X + 1) +
      Polynomial.C n * (Polynomial.X + 4) * (Polynomial.X + 1)) * pCap
  let pPair :=
    1 + (8 + 3 * (Polynomial.X + 1) + (Polynomial.X + 4) * (Polynomial.X + 1)) * pCap
  let pExt := pPair * (4 * Polynomial.X ^ 2 + 10 * Polynomial.X + 8)
  let pHCom2 := 6 * ((8 * Polynomial.X + 3) *
    (16 * ((2 * Polynomial.X + 1) * pExt) + 22 * Polynomial.X + 13)) + 2
  let pSub := (3 * Polynomial.X + 5) * (pHCom2 + 1) + pHCom2
  let pMul := ((4 * Polynomial.X + 8) + 1) * (Polynomial.C 2 * pSub + 1) + Polynomial.C 2 * pSub
  let pAll := multiHComFotPoly n pMulti + pMul
  (Polynomial.C (authGMWHybridBudget n) + 1) * (Polynomial.C (pairCount n + 1) * pAll + 1) +
    Polynomial.C (pairCount n + 1) * pAll

/-- Intermediate synchronous-barrier `n`-party `fAuthGMW` protocol over pairwise bit OT (`fot`),
instantiating `authGMWHybrid` with `multiHComProtocolOfFot` and `hComMulProtocolOfFot`. -/
@[expose] public def authGMWProtocolOfFot (n : ℕ) (cap : ℕ → ℕ) :
    Protocol n (AuthGMWInput n) AuthGMWOutput
      (HetMultiNetQ (pairCount n + 1) (AuthGMWNetQ n)
        fun j => RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWFotNQ n j))
      (AuthGMWNetR ⊕ (j : Fin (pairCount n + 1)) ×
        RoutedNetR (AuthGMWSubOut n j) (AuthGMWFotNR n j)) :=
  composeHetFamily (authGMWHybrid n cap) (authGMWFotSubs n cap)

private theorem authGMWMultiCap_polyLe (n : ℕ) {cap : ℕ → ℕ} {pCap : Polynomial ℕ}
    (hcap : ∀ κ, cap κ ≤ pCap.eval κ) :
    ∀ κ, authGMWMultiCap n cap κ ≤
      (((Polynomial.C n + 2) + 3 * (Polynomial.X + 1) +
        Polynomial.C n * (Polynomial.X + 4) * (Polynomial.X + 1)) * pCap).eval κ := by
  intro κ
  simp only [authGMWMultiCap, mpGMWMultiStride, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
  exact Nat.mul_le_mul (Nat.le_refl _) (hcap κ)

private theorem authGMWPairCap_polyLe {cap : ℕ → ℕ} {pCap : Polynomial ℕ}
    (hcap : ∀ κ, cap κ ≤ pCap.eval κ) :
    ∀ κ, authGMWPairCap cap κ ≤
      (1 + (8 + 3 * (Polynomial.X + 1) + (Polynomial.X + 4) * (Polynomial.X + 1)) * pCap).eval
        κ := by
  intro κ
  simp only [authGMWPairCap, mpGMWPairStride, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_ofNat]
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_refl _) (hcap κ)) 1

private theorem authGMWFotSubs_polyBounded {cap : ℕ → ℕ} {pCap : Polynomial ℕ}
    (hcap : ∀ κ, cap κ ≤ pCap.eval κ) (n : ℕ) :
    let pMulti :=
      ((Polynomial.C n + 2) + 3 * (Polynomial.X + 1) +
        Polynomial.C n * (Polynomial.X + 4) * (Polynomial.X + 1)) * pCap
    let pPair :=
      1 + (8 + 3 * (Polynomial.X + 1) + (Polynomial.X + 4) * (Polynomial.X + 1)) * pCap
    let pExt := pPair * (4 * Polynomial.X ^ 2 + 10 * Polynomial.X + 8)
    let pHCom2 := 6 * ((8 * Polynomial.X + 3) *
      (16 * ((2 * Polynomial.X + 1) * pExt) + 22 * Polynomial.X + 13)) + 2
    let pSub := (3 * Polynomial.X + 5) * (pHCom2 + 1) + pHCom2
    let pMul := ((4 * Polynomial.X + 8) + 1) * (Polynomial.C 2 * pSub + 1) + Polynomial.C 2 * pSub
    ∀ j : Fin (pairCount n + 1),
      (authGMWFotSubs n cap j).PolyBounded (multiHComFotPoly n pMulti + pMul) := by
  intro pMulti pPair pExt pHCom2 pSub pMul j
  refine Fin.cases ?_ ?_ j
  · exact (multiHComProtocolOfFot_polyBounded (authGMWMultiCap_polyLe n hcap) n).mono fun κ => by
      conv_rhs => rw [Polynomial.eval_add]
      exact Nat.le_add_right _ _
  · intro e
    exact ((hComMulProtocolOfFot_polyBounded (authGMWPairCap_polyLe hcap)).embedPair
      (pair0 e) (pair1 e) (pair0_ne_pair1 e)).mono fun κ => by
        conv_rhs => rw [Polynomial.eval_add]
        exact Nat.le_add_left _ _

/-- Explicit polynomial bound on `authGMWProtocolOfFot n cap` whenever `cap` is bounded by
`pCap`. -/
public theorem authGMWProtocolOfFot_polyBounded {cap : ℕ → ℕ} {pCap : Polynomial ℕ}
    (hcap : ∀ κ, cap κ ≤ pCap.eval κ) (n : ℕ) :
    (authGMWProtocolOfFot n cap).PolyBounded (authGMWFotPoly n pCap) :=
  composeHetFamily_polyBounded (authGMWHybrid_polyBounded n cap)
    (authGMWFotSubs_polyBounded hcap n)

private def authGMWIdealFamily (n : ℕ) (cap : ℕ → ℕ) :
    (j : Fin (pairCount n + 1)) →
      IdealFunctionality n (AuthGMWSubIn n j) (AuthGMWSubOut n j)
        (AuthGMWSubBackQ n j) (AuthGMWSubBackR n j) :=
  Fin.cases
    (fMultiHCom n (authGMWMultiCap n cap))
    fun e =>
      (fHComMul (authGMWPairCap cap)).embedPair
        (pair0 e) (pair1 e) (pair0_ne_pair1 e)

private theorem authGMWIdealFamily_toProtocol (n : ℕ) (cap : ℕ → ℕ) :
    (fun j => (authGMWIdealFamily n cap j).toProtocol) = authGMWSubFamily n cap := by
  funext j
  refine Fin.cases rfl (fun e => ?_) j
  exact IdealFunctionality.toProtocol_embedPair
    (pair0 e) (pair1 e) (pair0_ne_pair1 e) (fHComMul (authGMWPairCap cap))

private theorem authGMWFotSubs_realizes_ideal {n : ℕ} {cap : ℕ → ℕ}
    (hcap : Cslib.PolynomiallyBounded cap) :
    ∀ j : Fin (pairCount n + 1),
      Realizes (authGMWFotSubs n cap j) (authGMWIdealFamily n cap j) := by
  intro j
  refine Fin.cases ?_ ?_ j
  · exact realizes_multiHCom_of_fot (authGMWMultiCap_polynomiallyBounded n hcap)
  · intro e
    exact Realizes.embedPair (pair0_ne_pair1 e)
      (realizes_hComMul_of_fot (authGMWPairCap_polynomiallyBounded hcap))

/-- Intermediate synchronous-barrier step of `#1212` (falls short of a distributed, party-local,
`C`-independent, strict-PPT UC realization, with no `Adversary.IsPPT`, `Computational.EmulatesOn`,
or interactive Turing machine UC [Canetti2020] claim; `#1212` remains open):
`authGMWProtocolOfFot n cap` UC-realizes `fAuthGMW n cap` in the call-bounded, static-corruption,
pull-based UC port model from pairwise bit OT (`fot Bool`), composing
`realizes_authGMW_of_syncBarrier` with `realizes_multiHCom_of_fot` and `realizes_hComMul_of_fot`.
Inherits `authGMWHybrid`'s monolithic synchronous `AuthGMWNetQ.finalizeWire` and
`C.Nonempty`-gated `AuthGMWNetQ.abort` barriers, `i ∈ C` branching in `authGMWPartyCanFinalize`,
implicit `mpGMWPairLinIn` relay in `authGMWCheckPeerWire`, and shared `AuthGMWHybridState.pub`
sync/open transcript; `multiHComHybrid`'s implicit non-equivocating broadcast
`MultiHComHybridState.pub` (not an explicit `fbc` subroutine) and unconditional
`MultiHComNetQ.abort` / `setAbortAll`; and `hComHybrid0`'s authenticated-channel outer-network wire
guards. -/
public theorem realizes_authGMW_of_fot_syncBarrier {n : ℕ} {cap : ℕ → ℕ}
    (hcap : Cslib.PolynomiallyBounded cap) :
    Realizes (authGMWProtocolOfFot n cap) (fAuthGMW n cap) := by
  obtain ⟨pCap, hpCap⟩ := hcap.exists_polynomial_le
  have hρG :
      Realizes (composeHetFamily (authGMWHybrid n cap)
          fun j => (authGMWIdealFamily n cap j).toProtocol)
        (fAuthGMW n cap) := by
    rw [authGMWIdealFamily_toProtocol]
    exact realizes_authGMW_of_syncBarrier n hcap
  exact Realizes.composeHetFamily_trans
    (authGMWHybrid_polyBounded n cap)
    (authGMWFotSubs_polyBounded (fun κ => (hpCap κ).2) n)
    (fun j => congrFun (authGMWIdealFamily_toProtocol n cap) j ▸
      authGMWSubFamily_polyBounded n cap j)
    (authGMWFotSubs_realizes_ideal hcap)
    hρG

/-! ### Composed `MaliciousGMW` over `fMultiHCom` + `fHComMul` and over pairwise bit OT -/

/-- Intermediate synchronous-barrier `n`-party `MaliciousGMW` protocol over `fMultiHCom` and
pairwise `fHComMul`, instantiating `maliciousGMWAuthHybrid` with `authGMWProtocol`. -/
public abbrev maliciousGMWProtocolOfHComMul (n wIn wOut : ℕ)
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (n * wIn) (n * wOut)) :=
  compose (maliciousGMWAuthHybrid n wIn wOut C)
    (authGMWProtocol n (gmwCap n wIn wOut C))

/-- Explicit polynomial bound on `maliciousGMWProtocolOfHComMul n wIn wOut C`. -/
public theorem maliciousGMWProtocolOfHComMul_polyBounded (n wIn wOut : ℕ)
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWProtocolOfHComMul n wIn wOut C).PolyBounded
      ((Polynomial.C (gmwHybridBudget n wIn wOut C) + 1) *
          (Polynomial.C (authGMWProtocolBudget n) + 1) +
        Polynomial.C (authGMWProtocolBudget n)) :=
  compose_polyBounded
    (maliciousGMWAuthHybrid_polyBounded n wIn wOut C)
    (authGMWProtocol_polyBounded n (gmwCap n wIn wOut C))

/-- Intermediate synchronous-barrier step of `#1212` (falls short of a distributed, party-local,
`C`-independent, strict-PPT UC realization, not interactive Turing machine UC [Canetti2020], and
fixed-circuit scoped rather than uniform across growing circuit families `#5285`; `#1212` and
`#5285` remain open): `maliciousGMWProtocolOfHComMul n wIn wOut C` UC-realizes
`fsfe (MPC.circuitFunctionality n wIn wOut C)` in the call-bounded, static-corruption, pull-based
UC port model (no `Adversary.IsPPT` or `Computational.EmulatesOn` claim) from `fMultiHCom` and
pairwise `fHComMul`, composing `realizes_maliciousGMW_in_authGMW` with
`realizes_authGMW_of_syncBarrier` for every fixed `(n, wIn, wOut, C)`. Inherits `authGMWHybrid`'s
monolithic `AuthGMWNetQ.finalizeWire` and `C.Nonempty`-gated `AuthGMWNetQ.abort` barriers,
`i ∈ C` branching in `authGMWPartyCanFinalize`, implicit `mpGMWPairLinIn` relay in
`authGMWCheckPeerWire`, and shared `AuthGMWHybridState.pub` sync/open transcript (not an explicit
`fbc` subroutine). -/
public theorem realizes_maliciousGMW_of_hComMul_syncBarrier (n wIn wOut : ℕ)
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (n * wIn) (n * wOut)) :
    Realizes (maliciousGMWProtocolOfHComMul n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)) :=
  Realizes.compose_trans
    (maliciousGMWAuthHybrid_polyBounded n wIn wOut C)
    (realizes_authGMW_of_syncBarrier n
      (Cslib.PolynomiallyBounded.const (gmwCapVal n wIn wOut C)))
    (realizes_maliciousGMW_in_authGMW n wIn wOut C)

/-- Intermediate synchronous-barrier `n`-party `MaliciousGMW` protocol over pairwise bit OT
(`fot`), instantiating `maliciousGMWAuthHybrid` with `authGMWProtocolOfFot`. -/
public abbrev maliciousGMWProtocolOfFot (n wIn wOut : ℕ)
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (n * wIn) (n * wOut)) :=
  compose (maliciousGMWAuthHybrid n wIn wOut C)
    (authGMWProtocolOfFot n (gmwCap n wIn wOut C))

/-- Explicit polynomial bound on `maliciousGMWProtocolOfFot n wIn wOut C`. -/
public theorem maliciousGMWProtocolOfFot_polyBounded (n wIn wOut : ℕ)
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (n * wIn) (n * wOut)) :
    let pAuth := authGMWFotPoly n (Polynomial.C (gmwCapVal n wIn wOut C))
    (maliciousGMWProtocolOfFot n wIn wOut C).PolyBounded
      ((Polynomial.C (gmwHybridBudget n wIn wOut C) + 1) * (pAuth + 1) + pAuth) :=
  compose_polyBounded
    (maliciousGMWAuthHybrid_polyBounded n wIn wOut C)
    (authGMWProtocolOfFot_polyBounded
      (fun κ => by simp only [gmwCap, Polynomial.eval_C, le_refl]) n)

/-- Intermediate synchronous-barrier step of `#1212` (falls short of a distributed, party-local,
`C`-independent, strict-PPT UC realization, not interactive Turing machine UC [Canetti2020], and
fixed-circuit scoped rather than uniform across growing circuit families `#5285`; `#1212` and
`#5285` remain open): `maliciousGMWProtocolOfFot n wIn wOut C` UC-realizes
`fsfe (MPC.circuitFunctionality n wIn wOut C)` in the call-bounded, static-corruption, pull-based
UC port model (no `Adversary.IsPPT` or `Computational.EmulatesOn` claim) from pairwise bit OT
(`fot Bool`), composing `realizes_maliciousGMW_in_authGMW` with
`realizes_authGMW_of_fot_syncBarrier` for every fixed `(n, wIn, wOut, C)`. Inherits
`authGMWHybrid`'s monolithic `AuthGMWNetQ.finalizeWire` and `C.Nonempty`-gated `AuthGMWNetQ.abort`
barriers, `i ∈ C` branching in `authGMWPartyCanFinalize`, implicit `mpGMWPairLinIn` relay in
`authGMWCheckPeerWire`, and shared `AuthGMWHybridState.pub` transcript; `multiHComHybrid`'s implicit
non-equivocating broadcast `MultiHComHybridState.pub` (not an explicit `fbc` subroutine) and
unconditional `MultiHComNetQ.abort` / `setAbortAll`; and `hComHybrid0`'s authenticated-channel
outer-network wire guards. -/
public theorem realizes_maliciousGMW_of_fot_syncBarrier (n wIn wOut : ℕ)
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (n * wIn) (n * wOut)) :
    Realizes (maliciousGMWProtocolOfFot n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)) :=
  Realizes.compose_trans
    (maliciousGMWAuthHybrid_polyBounded n wIn wOut C)
    (realizes_authGMW_of_fot_syncBarrier
      (Cslib.PolynomiallyBounded.const (gmwCapVal n wIn wOut C)))
    (realizes_maliciousGMW_in_authGMW n wIn wOut C)

/-! ### Checked instantiation witnesses -/

/-- Concrete instantiation of `multiHComProtocolOfFot` and `authGMWProtocolOfFot` at `n = 3` and
`cap κ = κ + 4`. -/
private example :
    (multiHComProtocolOfFot 3 (fun κ => κ + 4)).PolyBounded
        (multiHComFotPoly 3 (Polynomial.X + 4)) ∧
      Realizes (multiHComProtocolOfFot 3 (fun κ => κ + 4)) (fMultiHCom 3 (fun κ => κ + 4)) ∧
      (authGMWProtocolOfFot 3 (fun κ => κ + 4)).PolyBounded (authGMWFotPoly 3 (Polynomial.X + 4)) ∧
      Realizes (authGMWProtocolOfFot 3 (fun κ => κ + 4)) (fAuthGMW 3 (fun κ => κ + 4)) := by
  have hle : ∀ κ, κ + 4 ≤ (Polynomial.X + 4 : Polynomial ℕ).eval κ := fun κ => by simp
  have hpb : Cslib.PolynomiallyBounded (fun κ => κ + 4) := by fun_prop
  exact ⟨multiHComProtocolOfFot_polyBounded hle 3, realizes_multiHCom_of_fot hpb,
    authGMWProtocolOfFot_polyBounded hle 3, realizes_authGMW_of_fot_syncBarrier hpb⟩

/-- Concrete instantiation of `maliciousGMWProtocolOfHComMul` and `maliciousGMWProtocolOfFot` on a
2-party Boolean AND circuit. -/
private example :
    let C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (2 * 1) (2 * 1) :=
      { size := 1
        program := .gate .empty ⟨.and, fun k => match k with
          | ⟨0, _⟩ => .input ⟨0, by decide⟩
          | ⟨1, _⟩ => .input ⟨1, by decide⟩⟩
        outputs := fun _ => .gate 0 }
    (∃ p, (maliciousGMWProtocolOfHComMul 2 1 1 C).PolyBounded p) ∧
      Realizes (maliciousGMWProtocolOfHComMul 2 1 1 C) (fsfe (MPC.circuitFunctionality 2 1 1 C)) ∧
      (∃ p, (maliciousGMWProtocolOfFot 2 1 1 C).PolyBounded p) ∧
      Realizes (maliciousGMWProtocolOfFot 2 1 1 C) (fsfe (MPC.circuitFunctionality 2 1 1 C)) :=
  ⟨⟨_, maliciousGMWProtocolOfHComMul_polyBounded 2 1 1 _⟩,
    realizes_maliciousGMW_of_hComMul_syncBarrier 2 1 1 _,
    ⟨_, maliciousGMWProtocolOfFot_polyBounded 2 1 1 _⟩,
    realizes_maliciousGMW_of_fot_syncBarrier 2 1 1 _⟩

/-- Simulator extraction witness for `realizes_maliciousGMW_of_fot_syncBarrier` against
`dummyAdversary` on a 3-party Boolean circuit. -/
private example
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (3 * 1) (3 * 1)) :
    let π := maliciousGMWProtocolOfFot 3 1 1 C
    let f := MPC.circuitFunctionality 3 1 1 C
    let AdvQ := RoutedNetQ 3 (SFEInput (Cslib.BitString 1))
      (Unit ⊕ RoutedNetQ 3 (AuthGMWInput 3)
        (HetMultiNetQ (pairCount 3 + 1) (AuthGMWNetQ 3)
          fun j => RoutedNetQ 3 (AuthGMWSubIn 3 j) (AuthGMWFotNQ 3 j)))
    let AdvR := RoutedNetR (SFEOutput (Cslib.BitString 1))
      (Unit ⊕ RoutedNetR AuthGMWOutput
        (AuthGMWNetR ⊕ (j : Fin (pairCount 3 + 1)) ×
          RoutedNetR (AuthGMWSubOut 3 j) (AuthGMWFotNR 3 j)))
    ∃ S pS, Adversary.PolyBounded S pS ∧
      ∀ pZ : Polynomial ℕ, ∃ ν, Cslib.Crypto.Negligible ν ∧
        ∀ (Cset : Finset (Fin 3))
          (Z : Environment 3 (SFEInput (Cslib.BitString 1)) (SFEOutput (Cslib.BitString 1))
            AdvQ AdvR),
          Z.PolyBounded pZ → ∀ κ z,
            advantage π (fsfe f).toProtocol (dummyAdversary 3 AdvQ AdvR) S Cset Z κ z ≤ ν κ :=
  realizes_maliciousGMW_of_fot_syncBarrier 3 1 1 C _ _ (dummyAdversary 3 _ _) 1
    (dummyAdversary_polyBounded 3 _ _)

end AuthGMWCompose

end Cslib.Crypto.Protocols.UC
