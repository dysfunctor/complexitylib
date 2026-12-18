/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment

import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossing
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# Committed-AND Protocol, Straight-Line Simulator, Handler Semantics, and Completeness

This module defines the `fHCom2`-hybrid committed-AND protocol `comAndProtocol cap` implementing the
unconditional 5-line zero-knowledge AND proof (parallel-repeated `κ` times per gate), its explicit
straight-line simulator `comAndSim cap`, their polynomial call-budget bounds, shared single-step
real and ideal handler equations (used by the sibling `Invariant` and `Security` modules), and
honest-run completeness `eval_exec_comAndHonestEnv`.

For each repetition `r < κ` on target triple `(idA, idB, idD)` with committed bits `(a, b, d)`:
1. Prover commits to a fresh uniform bit `r_r` in auxiliary slot `andRSlot` and product
   `u_r = r_r && b` in auxiliary slot `andUSlot` via `fHCom2`.
2. Once all user and auxiliary commitments are delivered, verifier samples challenge bit `e_r`.
3. Prover opens `[r_r] ⊕ e_r·[a]` to `t_r` and `[u_r] ⊕ e_r·[d] ⊕ t_r·[b]` to `v_r` via `openLin`.
4. Verifier accepts `.andVerified sender idA idB idD` iff `v_r = false` for all `r < κ`, and
   aborts that target slot if any `v_r = true`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.extCap`, `andRSlot`, `andUSlot`, `andLin1`, `andLin2`, `sampleBits`:
  polynomial extended capacity `cap κ + 2 * κ * cap κ` and disjoint auxiliary slot/opening layout.
* `Cslib.Crypto.Protocols.UC.ComAndNetQ`, `ComAndNetR`, `VerifyStatus`, `ProverProofState`,
  `VerifierProofState`, `ComAndHybridState`, `comAndHybrid`, `comAndProtocol`: the `fHCom2`-hybrid
  protocol.
* `Cslib.Crypto.Protocols.UC.SimProverState`, `ComAndSimState`, `comAndSim`: explicit straight-line
  `Adversary.PolyBounded` simulator (`≤ κ + 2` calls per activation).
* `Cslib.Crypto.Protocols.UC.comAndHonestEnv`: explicit honest-delivery completeness environment.

## Main results

* `Cslib.Crypto.Protocols.UC.comAndHybrid_polyBounded`, `comAndProtocol_polyBounded`,
  `comAndSim_polyBounded`: polynomial call-budget bounds.
* `Cslib.Crypto.Protocols.UC.eval_exec_comAndHonestEnv`: honest-run completeness
  (`= PMF.pure true`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Cslib.Probability
open scoped ENNReal NNReal

/-! ### Extended capacity, slot layout, and 5-line AND algebra -/

/-- Extended slot capacity of `fHCom2`: `cap κ` user slots plus `2 * κ` auxiliary slots (`[r]` and
`[u]`) for each target slot `idD < cap κ`. -/
@[expose] def extCap (cap : ℕ → ℕ) (κ : ℕ) : ℕ :=
  cap κ + 2 * κ * cap κ

/-- Auxiliary `[r]` slot index for target `idD` and repetition `r`. -/
@[expose] def andRSlot (c κ idD r : ℕ) : ℕ :=
  c + 2 * (idD * κ + r)

/-- Auxiliary `[u]` slot index for target `idD` and repetition `r`. -/
@[expose] def andUSlot (c κ idD r : ℕ) : ℕ :=
  c + 2 * (idD * κ + r) + 1

/-- Linear combination `[r] ⊕ e·[a]` opened in repetition `r`. -/
@[expose] def andLin1 (c κ idD idA r : ℕ) (e : Bool) : List ℕ :=
  if e then [andRSlot c κ idD r, idA] else [andRSlot c κ idD r]

/-- Linear combination `[u] ⊕ e·[d] ⊕ t·[b]` opened in repetition `r`. -/
@[expose] def andLin2 (c κ idD idB r : ℕ) (e t : Bool) : List ℕ :=
  andUSlot c κ idD r :: ((if e then [idD] else []) ++ (if t then [idB] else []))

/-- Sample `k` independent uniform fair bits via `OracleComp.replicate`. -/
def sampleBits (k : ℕ) : ProbComp (List Bool) :=
  OracleComp.replicate k unifBool

theorem andRSlot_lt {c κ idD r : ℕ} (hd : idD < c) (hr : r < κ) :
    andRSlot c κ idD r < c + 2 * κ * c := by
  have h1 : idD * κ + r < c * κ := by
    have hmul : (idD + 1) * κ ≤ c * κ := Nat.mul_le_mul_right κ hd
    linarith [Nat.add_mul idD 1 κ]
  unfold andRSlot
  nlinarith

theorem andUSlot_lt {c κ idD r : ℕ} (hd : idD < c) (hr : r < κ) :
    andUSlot c κ idD r < c + 2 * κ * c := by
  have h1 : idD * κ + r < c * κ := by
    have hmul : (idD + 1) * κ ≤ c * κ := Nat.mul_le_mul_right κ hd
    linarith [Nat.add_mul idD 1 κ]
  unfold andUSlot
  nlinarith

theorem andRSlot_ne_andUSlot (c κ idD₁ r₁ idD₂ r₂ : ℕ) :
    andRSlot c κ idD₁ r₁ ≠ andUSlot c κ idD₂ r₂ := by
  unfold andRSlot andUSlot
  omega

theorem andRSlot_inj {c κ idD₁ r₁ idD₂ r₂ : ℕ} (hr₁ : r₁ < κ) (hr₂ : r₂ < κ)
    (h : andRSlot c κ idD₁ r₁ = andRSlot c κ idD₂ r₂) : idD₁ = idD₂ ∧ r₁ = r₂ :=
  Nat.mul_add_inj_right hr₁ hr₂ (by unfold andRSlot at h; omega)

theorem andUSlot_inj {c κ idD₁ r₁ idD₂ r₂ : ℕ} (hr₁ : r₁ < κ) (hr₂ : r₂ < κ)
    (h : andUSlot c κ idD₁ r₁ = andUSlot c κ idD₂ r₂) : idD₁ = idD₂ ∧ r₁ = r₂ :=
  Nat.mul_add_inj_right hr₁ hr₂ (by unfold andUSlot at h; omega)

theorem andLin1_not_user (c κ idD idA r : ℕ) (e : Bool) :
    (andLin1 c κ idD idA r e).all (· < c) = false := by
  cases e <;> simp [andLin1, andRSlot]

theorem andLin2_not_user (c κ idD idB r : ℕ) (e t : Bool) :
    (andLin2 c κ idD idB r e t).all (· < c) = false := by
  simp only [andLin2, List.all_cons, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
  left
  unfold andUSlot
  omega

private theorem andLin1_ne_andLin2 (c κ idD₁ idA r₁ e₁ idD₂ idB r₂ e₂ t₂) :
    andLin1 c κ idD₁ idA r₁ e₁ ≠ andLin2 c κ idD₂ idB r₂ e₂ t₂ := by
  cases e₁ <;> intro h <;>
    simp only [andLin1, andLin2, ↓reduceIte, Bool.false_eq_true, List.cons.injEq] at h <;>
    exact andRSlot_ne_andUSlot c κ idD₁ r₁ idD₂ r₂ h.1

private theorem andLin1_inj {c κ idD₁ idA₁ r₁ e₁ idD₂ idA₂ r₂ e₂}
    (hr₁ : r₁ < κ) (hr₂ : r₂ < κ)
    (h : andLin1 c κ idD₁ idA₁ r₁ e₁ = andLin1 c κ idD₂ idA₂ r₂ e₂) :
    idD₁ = idD₂ ∧ r₁ = r₂ ∧ e₁ = e₂ := by
  cases e₁ <;> cases e₂ <;> simp only [andLin1, ↓reduceIte, Bool.false_eq_true, List.cons.injEq,
    reduceCtorEq, and_false] at h
  · exact ⟨(andRSlot_inj hr₁ hr₂ h.1).1, (andRSlot_inj hr₁ hr₂ h.1).2, rfl⟩
  · exact ⟨(andRSlot_inj hr₁ hr₂ h.1).1, (andRSlot_inj hr₁ hr₂ h.1).2, rfl⟩

private theorem andLin2_inj {c κ idD₁ idB₁ r₁ e₁ t₁ idD₂ idB₂ r₂ e₂ t₂}
    (hr₁ : r₁ < κ) (hr₂ : r₂ < κ)
    (h : andLin2 c κ idD₁ idB₁ r₁ e₁ t₁ = andLin2 c κ idD₂ idB₂ r₂ e₂ t₂) :
    idD₁ = idD₂ ∧ r₁ = r₂ := by
  simp only [andLin2, List.cons.injEq] at h
  exact andUSlot_inj hr₁ hr₂ h.1

theorem xorBits_andLin1 {bits : ℕ → Option Bool} {c κ idD idA r : ℕ} {e rBit a : Bool}
    (hr : bits (andRSlot c κ idD r) = some rBit) (ha : bits idA = some a) :
    xorBits bits (andLin1 c κ idD idA r e) = (rBit ^^ (e && a)) := by
  cases e <;> simp [andLin1, xorBits, hr, ha]

theorem xorBits_andLin2 {bits : ℕ → Option Bool} {c κ idD idB r : ℕ} {e t uBit d b : Bool}
    (hu : bits (andUSlot c κ idD r) = some uBit) (hd : bits idD = some d)
    (hb : bits idB = some b) :
    xorBits bits (andLin2 c κ idD idB r e t) = ((uBit ^^ (e && d)) ^^ (t && b)) := by
  cases e <;> cases t <;> simp [andLin2, xorBits, hu, hd, hb]

private theorem andCheck_complete (r a b e : Bool) :
    (((r && b) ^^ (e && (a && b))) ^^ ((r ^^ (e && a)) && b)) = false := by
  cases r <;> cases a <;> cases b <;> cases e <;> rfl

theorem andCheck_sound_unique {r u a b d e₁ e₂ : Bool} (hd : d ≠ (a && b))
    (h1 : ((u ^^ (e₁ && d)) ^^ ((r ^^ (e₁ && a)) && b)) = false)
    (h2 : ((u ^^ (e₂ && d)) ^^ ((r ^^ (e₂ && a)) && b)) = false) : e₁ = e₂ := by
  cases r <;> cases u <;> cases a <;> cases b <;> cases d <;> cases e₁ <;> cases e₂ <;> simp_all

theorem eval_sampleBits (k : ℕ) :
    (sampleBits k).eval = (PMF.uniformOfFintype (Fin k → Bool)).map List.ofFn := by
  rw [sampleBits, ProbComp.eval_replicate, eval_unifBool, Probability.PMF.pi_uniformOfFintype]

private theorem sampleBits_isQueryBounded : ∀ k, (sampleBits k).IsQueryBounded k
  | 0 => OracleComp.IsCostBounded.pure [] 0
  | k + 1 => by
    rw [sampleBits, OracleComp.replicate_succ, Nat.add_comm]
    exact unifBool_isQueryBounded.bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (sampleBits_isQueryBounded k)

/-! ### Hybrid protocol `comAndHybrid` and `comAndProtocol` -/

/-- Outer network queries of `comAndHybrid`: read a prover's proof announcement, trigger a
verifier's challenge vector, deliver a challenge to a prover, or trigger verification. -/
inductive ComAndNetQ : Type
  | readProof (sender : Fin 2) (idD : ℕ)
  | sendChallenge (sender : Fin 2) (idA idB idD : ℕ)
  | deliverChallenge (sender : Fin 2) (idD : ℕ) (es : List Bool)
  | finishVerify (sender : Fin 2) (idD : ℕ)
  deriving DecidableEq, Repr

/-- Outer network replies of `comAndHybrid`. -/
inductive ComAndNetR : Type
  | proofAnn (ann : Option (ℕ × ℕ))
  | challenge (es : Option (List Bool))
  | ack
  deriving DecidableEq, Repr

/-- Outcome of checking all `κ` repetitions of an AND proof in `fHCom2`. -/
inductive VerifyStatus : Type
  | waiting
  | accepted
  | rejected
  deriving DecidableEq, Repr

/-- Honest prover's per-target-slot state in `comAndHybrid`. -/
inductive ProverProofState : Type
  | idle
  | committed (idA idB : ℕ) (rBits : List Bool)
  | responded (idA idB : ℕ)
  deriving DecidableEq, Repr

/-- Honest verifier's per-target-slot state in `comAndHybrid` and `comAndSim`. -/
inductive VerifierProofState : Type
  | idle
  | challenged (idA idB : ℕ) (es : List Bool)
  | verified (idA idB : ℕ)
  | aborted
  deriving DecidableEq, Repr

/-- Local state of `comAndHybrid cap`. Honest party `0` and party `1` maintain disjoint entries. -/
structure ComAndHybridState : Type where
  /-- Honest committer `p`'s local copy of committed user bits (`id < cap κ`). -/
  proverBits : Fin 2 → ℕ → Option Bool := fun _ _ => none
  /-- Honest prover `p`'s per-target-slot AND-proof state. -/
  proverProof : Fin 2 → ℕ → ProverProofState := fun _ _ => .idle
  /-- Honest verifier `1 - sender`'s per-target-slot verification state for `sender`. -/
  verifierProof : Fin 2 → ℕ → VerifierProofState := fun _ _ => .idle

/-- Full network query type of `comAndProtocol cap`. -/
abbrev ComAndFullNetQ : Type := ComAndNetQ ⊕ RoutedNetQ 2 HComInput HCom2Backdoor

/-- Full network reply type of `comAndProtocol cap`. -/
abbrev ComAndFullNetR : Type := ComAndNetR ⊕ RoutedNetR HComOutput (Option HComOutput)

/-- Party-port interface of the `fHCom2` subroutine. -/
private abbrev HCom2PartySpec := partySpec 2 HComInput HComOutput

/-- Commit auxiliary `[r]` and `[u]` pairs for repetitions `0, ..., k - 1`. -/
private def commitAuxLoop (p : Fin 2) (c κ idD : ℕ) (b : Bool) (rBits : List Bool) :
    ℕ → ProbOracleComp HCom2PartySpec Unit
  | 0 => pure ()
  | k + 1 => do
    commitAuxLoop p c κ idD b rBits k
    let rBit := rBits.getD k false
    let _ ← ProbOracleComp.query (spec := HCom2PartySpec) (p, .commit (andRSlot c κ idD k) rBit)
    let _ ← ProbOracleComp.query (spec := HCom2PartySpec)
      (p, .commit (andUSlot c κ idD k) (rBit && b))
    return ()

/-- Open auxiliary linear combinations `andLin1` and `andLin2` for repetitions `0, ..., k - 1`. -/
private def openAuxLoop (p : Fin 2) (c κ idD idA idB : ℕ) (a : Bool) (rBits es : List Bool) :
    ℕ → ProbOracleComp HCom2PartySpec Unit
  | 0 => pure ()
  | k + 1 => do
    openAuxLoop p c κ idD idA idB a rBits es k
    let rBit := rBits.getD k false
    let e := es.getD k false
    let t := rBit ^^ (e && a)
    let _ ← ProbOracleComp.query (spec := HCom2PartySpec)
      (p, .openLin (andLin1 c κ idD idA k e))
    let _ ← ProbOracleComp.query (spec := HCom2PartySpec)
      (p, .openLin (andLin2 c κ idD idB k e t))
    return ()

/-- Check that auxiliary `[r]` and `[u]` commitments are delivered for repetitions
`0, ..., k - 1`. -/
private def checkAuxComLoop (v : Fin 2) (c κ idD : ℕ) :
    ℕ → ProbOracleComp HCom2PartySpec Bool
  | 0 => pure true
  | k + 1 => do
    let ok ← checkAuxComLoop v c κ idD k
    if !ok then return false
    else do
      let o1 ← ProbOracleComp.query (spec := HCom2PartySpec)
        (v, .queryCommit (andRSlot c κ idD k))
      let o2 ← ProbOracleComp.query (spec := HCom2PartySpec)
        (v, .queryCommit (andUSlot c κ idD k))
      return (o1 == some (.committed (andRSlot c κ idD k)) &&
        o2 == some (.committed (andUSlot c κ idD k)))

/-- Verify opened linear combinations `andLin1` and `andLin2` across repetitions
`0, ..., k - 1`. -/
private def verifyAuxLoop (v : Fin 2) (c κ idD idA idB : ℕ) (es : List Bool) :
    ℕ → ProbOracleComp HCom2PartySpec VerifyStatus
  | 0 => pure .accepted
  | k + 1 => do
    let st ← verifyAuxLoop v c κ idD idA idB es k
    if st == .rejected then return .rejected
    else do
      let e := es.getD k false
      match ← ProbOracleComp.query (spec := HCom2PartySpec)
          (v, .queryOpen (andLin1 c κ idD idA k e)) with
      | some (.openedLin _ t) =>
        match ← ProbOracleComp.query (spec := HCom2PartySpec)
            (v, .queryOpen (andLin2 c κ idD idB k e t)) with
        | some (.openedLin _ false) => return st
        | some (.openedLin _ true) => return .rejected
        | _ => return .waiting
      | _ => return .waiting

/-- Pure mirror of `checkAuxComLoop` on an `HComState` bank. -/
@[expose] def evalCheckAuxCom (bank : HComState) (c κ idD : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    evalCheckAuxCom bank c κ idD k &&
      bank.comDelivered (andRSlot c κ idD k) &&
      bank.comDelivered (andUSlot c κ idD k)

/-- Pure mirror of `verifyAuxLoop` on a non-aborted `HComState` bank. -/
@[expose] def evalVerifyAux (bank : HComState) (c κ idD idA idB : ℕ) (es : List Bool) :
    ℕ → VerifyStatus
  | 0 => .accepted
  | k + 1 =>
    let st := evalVerifyAux bank c κ idD idA idB es k
    if st == .rejected then .rejected
    else
      let e := es.getD k false
      let l1 := andLin1 c κ idD idA k e
      if bank.openDelivered l1 then
        match bank.opened l1 with
        | some t =>
          let l2 := andLin2 c κ idD idB k e t
          if bank.openDelivered l2 then
            match bank.opened l2 with
            | some false => st
            | some true => .rejected
            | none => .waiting
          else .waiting
        | none => .waiting
      else .waiting

/-- Read the announced `(idA, idB)` pair from a `ProverProofState`, if any. -/
@[expose] def ProverProofState.ann? : ProverProofState → Option (ℕ × ℕ)
  | .idle => none
  | .committed idA idB _ | .responded idA idB => some (idA, idB)

/-- Update `proverBits i id` to `some b`. -/
@[expose] def ComAndHybridState.setBit (s : ComAndHybridState) (i : Fin 2) (id : ℕ) (b : Bool) :
    ComAndHybridState :=
  { s with
    proverBits := Function.update s.proverBits i (Function.update (s.proverBits i) id (some b)) }

/-- Update `proverProof i idD` to `st`. -/
@[expose] def ComAndHybridState.setProver (s : ComAndHybridState) (i : Fin 2) (idD : ℕ)
    (st : ProverProofState) : ComAndHybridState :=
  { s with
    proverProof := Function.update s.proverProof i (Function.update (s.proverProof i) idD st) }

/-- Update `verifierProof sender idD` to `st`. -/
@[expose] def ComAndHybridState.setVerifier (s : ComAndHybridState) (sender : Fin 2) (idD : ℕ)
    (st : VerifierProofState) : ComAndHybridState :=
  { s with
    verifierProof :=
      Function.update s.verifierProof sender (Function.update (s.verifierProof sender) idD st) }

/-- Single-activation transition handler of `comAndHybrid cap`. On `sendChallenge`, `authOk`
models an authenticated proof-announcement channel from honest provers, whereas `deliverChallenge`
models an unauthenticated challenge channel. -/
def comAndHybridHandle (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × HComAndInput) ⊕ ComAndNetQ) :
    StateT ComAndHybridState (ProbOracleComp (partySpec 2 HComInput HComOutput))
      (protocolSpec 2 HComAndInput HComAndOutput ComAndNetQ ComAndNetR q) :=
  fun s =>
  let c := cap κ
  let sentinel := extCap cap κ
  let qHCom := ProbOracleComp.query (spec := HCom2PartySpec)
  match q with
  | .inl (i, x) =>
    if i ∈ C then pure (none, s)
    else match x with
      | .commit id b =>
        if id < c && (s.proverBits i id).isNone then do
          let _ ← qHCom (i, .commit id b)
          return (none, s.setBit i id b)
        else pure (none, s)
      | .openLin ids =>
        if ids.all (· < c) then do
          let _ ← qHCom (i, .openLin ids)
          return (none, s)
        else pure (none, s)
      | .queryCommit id => do
        let out ← qHCom (i, .queryCommit (if id < c then id else sentinel))
        return (out.map HComOutput.toAnd, s)
      | .queryOpen ids => do
        let out ← if ids.all (· < c) then qHCom (i, .queryOpen ids)
          else qHCom (i, .queryCommit sentinel)
        return (out.map HComOutput.toAnd, s)
      | .proveAnd idA idB idD =>
        if s.proverProof i idD = .idle then
          match s.proverBits i idA, s.proverBits i idB, s.proverBits i idD with
          | some a, some b, some d =>
            if d = (a && b) then do
              let rBits ← ProbOracleComp.sample (sampleBits κ)
              commitAuxLoop i c κ idD b rBits κ
              return (none, s.setProver i idD (.committed idA idB rBits))
            else pure (none, s)
          | _, _, _ => pure (none, s)
        else pure (none, s)
      | .queryAnd idA idB idD =>
        let sender := 1 - i
        match s.verifierProof sender idD with
        | .verified idA' idB' =>
          if idA' = idA && idB' = idB then
            pure (some (.andVerified sender idA idB idD), s)
          else do
            let out ← qHCom (i, .queryCommit sentinel)
            return (out.map HComOutput.toAnd, s)
        | .aborted => pure (some .aborted, s)
        | .idle | .challenged _ _ _ => do
          let out ← qHCom (i, .queryCommit sentinel)
          return (out.map HComOutput.toAnd, s)
  | .inr (.readProof sender idD) =>
    if sender ∈ C then pure (.proofAnn none, s)
    else pure (.proofAnn (s.proverProof sender idD).ann?, s)
  | .inr (.sendChallenge sender idA idB idD) =>
    let v := 1 - sender
    if v ∈ C then pure (.challenge none, s)
    else match s.verifierProof sender idD with
      | .challenged idA' idB' es =>
        if idA' = idA && idB' = idB then pure (.challenge (some es), s)
        else pure (.challenge none, s)
      | .idle =>
        let authOk := if sender ∈ C then true
          else (s.proverProof sender idD).ann? == some (idA, idB)
        if idA < c && idB < c && idD < c && authOk then do
          let ab ← qHCom (v, .queryCommit sentinel)
          if ab == some .aborted then return (.challenge none, s)
          else do
            let oA ← qHCom (v, .queryCommit idA)
            let oB ← qHCom (v, .queryCommit idB)
            let oD ← qHCom (v, .queryCommit idD)
            let auxOk ← checkAuxComLoop v c κ idD κ
            if oA == some (.committed idA) && oB == some (.committed idB) &&
                oD == some (.committed idD) && auxOk then do
              let es ← ProbOracleComp.sample (sampleBits κ)
              return (.challenge (some es), s.setVerifier sender idD (.challenged idA idB es))
            else return (.challenge none, s)
        else pure (.challenge none, s)
      | .verified _ _ | .aborted => pure (.challenge none, s)
  | .inr (.deliverChallenge sender idD es) =>
    if sender ∈ C then pure (.ack, s)
    else match s.proverProof sender idD with
      | .committed idA idB rBits =>
        if es.length = κ then do
          let a := (s.proverBits sender idA).getD false
          openAuxLoop sender c κ idD idA idB a rBits es κ
          return (.ack, s.setProver sender idD (.responded idA idB))
        else pure (.ack, s)
      | .idle | .responded _ _ => pure (.ack, s)
  | .inr (.finishVerify sender idD) =>
    let v := 1 - sender
    if v ∈ C then pure (.ack, s)
    else match s.verifierProof sender idD with
      | .challenged idA idB es => do
        let ab ← qHCom (v, .queryCommit sentinel)
        if ab == some .aborted then return (.ack, s)
        else do
          match ← verifyAuxLoop v c κ idD idA idB es κ with
          | .accepted => return (.ack, s.setVerifier sender idD (.verified idA idB))
          | .rejected => return (.ack, s.setVerifier sender idD .aborted)
          | .waiting => return (.ack, s)
      | .idle | .verified _ _ | .aborted => pure (.ack, s)

/-- The 5-line parallel-repeated unconditional ZK committed-AND protocol in the
`fHCom2 (extCap cap)` hybrid model. The `authOk` check in `sendChallenge` models an authenticated
proof-announcement channel from honest provers, whereas `deliverChallenge` is unauthenticated. -/
@[expose] def comAndHybrid (cap : ℕ → ℕ) :
    HybridProtocol 2 HComAndInput HComAndOutput ComAndNetQ ComAndNetR HComInput HComOutput :=
  fun κ C =>
  { State := ComAndHybridState
    init := pure {}
    handle := comAndHybridHandle cap κ C }

/-- On a corrupted party's input port, `comAndHybrid` returns `none` without changing state. -/
theorem comAndHybrid_handle_corruptParty (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∈ C) (x : HComAndInput) (s : ComAndHybridState) :
    ((comAndHybrid cap κ C).handle (.inl (i, x))).run s = pure (none, s) := by
  simp [comAndHybrid, comAndHybridHandle, StateT.run, hi]

/-- Composed committed-AND protocol `compose (comAndHybrid cap) (fHCom2 (extCap cap)).toProtocol`.
-/
@[expose] def comAndProtocol (cap : ℕ → ℕ) :
    Protocol 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR :=
  compose (comAndHybrid cap) (fHCom2 (extCap cap)).toProtocol

/-! ### Call-budget bounds for `comAndHybrid` and `comAndProtocol` -/

private theorem commitAuxLoop_isQueryBounded (p : Fin 2) (c κ idD : ℕ) (b : Bool)
    (rBits : List Bool) :
    ∀ k, OracleComp.IsQueryBounded (commitAuxLoop p c κ idD b rBits k) (2 * k)
  | 0 => .pure _ _
  | k + 1 => by
    dsimp only [commitAuxLoop]
    exact ((commitAuxLoop_isQueryBounded p c κ idD b rBits k).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)

private theorem openAuxLoop_isQueryBounded (p : Fin 2) (c κ idD idA idB : ℕ) (a : Bool)
    (rBits es : List Bool) :
    ∀ k, OracleComp.IsQueryBounded (openAuxLoop p c κ idD idA idB a rBits es k) (2 * k)
  | 0 => .pure _ _
  | k + 1 => by
    dsimp only [openAuxLoop]
    exact ((openAuxLoop_isQueryBounded p c κ idD idA idB a rBits es k).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)

private theorem checkAuxComLoop_isQueryBounded (v : Fin 2) (c κ idD : ℕ) :
    ∀ k, OracleComp.IsQueryBounded (checkAuxComLoop v c κ idD k) (2 * k)
  | 0 => .pure _ _
  | k + 1 => by
    dsimp only [checkAuxComLoop]
    refine ((checkAuxComLoop_isQueryBounded v c κ idD k).bind (m := 2) fun _ => ?_).mono (by omega)
    split_ifs
    · exact .pure _ _
    · exact (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind_pure

private theorem verifyAuxLoop_isQueryBounded (v : Fin 2) (c κ idD idA idB : ℕ) (es : List Bool) :
    ∀ k, OracleComp.IsQueryBounded (verifyAuxLoop v c κ idD idA idB es k) (2 * k)
  | 0 => .pure _ _
  | k + 1 => by
    dsimp only [verifyAuxLoop]
    refine ((verifyAuxLoop_isQueryBounded v c κ idD idA idB es k).bind (m := 2) fun _ => ?_).mono
      (by omega)
    split_ifs
    · exact .pure _ _
    · refine (OracleComp.IsCostBounded.query _).bind (m := 1) fun o1 => ?_
      rcases o1 with _ | (_ | ⟨_, _⟩ | _)
      · exact .pure _ _
      · exact .pure _ _
      · exact (OracleComp.IsCostBounded.query _).bind_zero_right fun o2 => by
          rcases o2 with _ | (_ | ⟨_, _ | _⟩ | _) <;> exact .pure _ _
      · exact .pure _ _

/-- Every activation of `comAndHybrid cap` makes at most `3 * κ + 4` calls. -/
theorem comAndHybrid_polyBounded (cap : ℕ → ℕ) :
    (comAndHybrid cap).PolyBounded (3 * Polynomial.X + 4) := fun κ C => by
  have hev : (3 * Polynomial.X + 4 : Polynomial ℕ).eval κ = 3 * κ + 4 := by
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  rw [hev]
  refine ⟨.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | nq <;> dsimp only [comAndHybrid, comAndHybridHandle, StateT.run]
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    · exact .pure _ _
    · cases x <;> dsimp only
      · split_ifs <;> try exact .pure _ _
        exact (OracleComp.IsCostBounded.query _).bind_pure.mono (by omega)
      · split_ifs <;> try exact .pure _ _
        exact (OracleComp.IsCostBounded.query _).bind_pure.mono (by omega)
      · exact (OracleComp.IsCostBounded.query _).bind_pure.mono (by omega)
      · split_ifs <;> exact (OracleComp.IsCostBounded.query _).bind_pure.mono (by omega)
      · split_ifs <;> try exact .pure _ _
        cases s.proverBits i _ <;> try exact .pure _ _
        cases s.proverBits i _ <;> try exact .pure _ _
        cases s.proverBits i _ <;> try exact .pure _ _
        dsimp only
        split_ifs <;> try exact .pure _ _
        exact ((Machine.isQueryBounded_sample (sampleBits_isQueryBounded κ)).bind fun r =>
          (commitAuxLoop_isQueryBounded i (cap κ) κ _ _ r κ).bind_pure).mono (by omega)
      · cases s.verifierProof (1 - i) _ with
        | verified _ _ =>
          dsimp only
          split_ifs <;> try exact .pure _ _
          exact (OracleComp.IsCostBounded.query _).bind_pure.mono (by omega)
        | aborted => exact .pure _ _
        | idle | challenged _ _ _ =>
          exact (OracleComp.IsCostBounded.query _).bind_pure.mono (by omega)
  · cases nq with
    | readProof _ _ =>
      dsimp only
      split_ifs <;> exact .pure _ _
    | sendChallenge sender idA idB idD =>
      dsimp only
      by_cases hv : (1 - sender) ∈ C <;> simp only [hv, ↓reduceIte]
      · exact .pure _ _
      · cases s.verifierProof sender idD with
        | challenged _ _ _ =>
          dsimp only
          split_ifs <;> exact .pure _ _
        | verified _ _ | aborted => exact .pure _ _
        | idle =>
          dsimp only
          by_cases hpre : (decide (idA < cap κ) && decide (idB < cap κ) && decide (idD < cap κ) &&
              (if sender ∈ C then true else (s.proverProof sender idD).ann? == some (idA, idB))) =
                true <;> simp only [hpre]
          · simp only [↓reduceIte]
            refine ((OracleComp.IsCostBounded.query _).bind (m := 3 * κ + 3) fun _ => ?_).mono
              (by omega)
            split_ifs <;> try exact .pure _ _
            exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
              (OracleComp.IsCostBounded.query _).bind fun _ =>
                (OracleComp.IsCostBounded.query _).bind fun _ =>
                  (checkAuxComLoop_isQueryBounded (1 - sender) (cap κ) κ idD κ).bind (m := κ)
                    fun _ => by
                      split_ifs <;> try exact .pure _ _
                      exact (Machine.isQueryBounded_sample
                        (sampleBits_isQueryBounded κ)).bind_pure).mono
              (by omega)
          · exact .pure _ _
    | deliverChallenge sender idD es =>
      dsimp only
      by_cases hm : sender ∈ C <;> simp only [hm, ↓reduceIte]
      · exact .pure _ _
      · cases s.proverProof sender idD with
        | committed idA idB rBits =>
          dsimp only
          split_ifs <;> try exact .pure _ _
          exact (openAuxLoop_isQueryBounded sender (cap κ) κ idD idA idB _ rBits es
            κ).bind_pure.mono (by omega)
        | idle | responded _ _ => exact .pure _ _
    | finishVerify sender idD =>
      dsimp only
      by_cases hv : (1 - sender) ∈ C <;> simp only [hv, ↓reduceIte]
      · exact .pure _ _
      · cases s.verifierProof sender idD with
        | challenged idA idB es =>
          dsimp only
          refine ((OracleComp.IsCostBounded.query _).bind (m := 2 * κ) fun _ => ?_).mono (by omega)
          split_ifs <;> try exact .pure _ _
          exact (verifyAuxLoop_isQueryBounded (1 - sender) (cap κ) κ idD idA idB es
            κ).bind_zero_right fun st => by cases st <;> exact .pure _ _
        | idle | verified _ _ | aborted => exact .pure _ _

/-- `comAndProtocol cap` has polynomial call budget `3 * X + 5`. -/
theorem comAndProtocol_polyBounded (cap : ℕ → ℕ) :
    (comAndProtocol cap).PolyBounded (3 * Polynomial.X + 5) :=
  (compose_polyBounded (comAndHybrid_polyBounded cap) (fHCom2_polyBounded (extCap cap))).mono
    fun κ => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_zero, Polynomial.eval_ofNat]
      omega

/-! ### Straight-line simulator `comAndSim` -/

/-- Type of a dummy-adversary simulator for `comAndProtocol` against `fHComAnd`. -/
abbrev ComAndSim : Type 1 :=
  ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
    (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR)

/-- Simulator-side prover state for an honest prover's target slot `idD`. -/
inductive SimProverState : Type
  | idle
  | committed (idA idB : ℕ)
  | responded (idA idB : ℕ) (es tBits : List Bool)
  deriving DecidableEq, Repr

/-- Read the announced `(idA, idB)` pair from a `SimProverState`, if any. -/
@[expose] def SimProverState.ann? : SimProverState → Option (ℕ × ℕ)
  | .idle => none
  | .committed idA idB | .responded idA idB _ _ => some (idA, idB)

/-- Internal state of the straight-line simulator `comAndSim cap`. -/
structure ComAndSimState : Type where
  /-- Internally simulated `fHCom2 (extCap cap)` state. -/
  simHCom : HCom2State
  /-- Simulated honest-prover AND-proof state per `(sender, idD)`. -/
  simProver : Fin 2 → ℕ → SimProverState := fun _ _ => .idle
  /-- Simulated honest-verifier AND-verification state per `(sender, idD)`. -/
  simVerifier : Fin 2 → ℕ → VerifierProofState := fun _ _ => .idle

/-- Network port specification of `fHComAnd` behind static-corruption routing. -/
private abbrev FComAndRoutedSpec :=
  netSpec (RoutedNetQ 2 HComAndInput HComAndBackdoor)
    (RoutedNetR HComAndOutput (Option HComAndOutput))

/-- Update bank `sender` of `simHCom`. -/
@[expose] def ComAndSimState.setBank (s : ComAndSimState) (sender : Fin 2) (b : HComState) :
    ComAndSimState :=
  { s with simHCom := { bank := Function.update s.simHCom.bank sender b } }

/-- Update `simProver sender idD` to `st`. -/
@[expose] def ComAndSimState.setProver (s : ComAndSimState) (sender : Fin 2) (idD : ℕ)
    (st : SimProverState) : ComAndSimState :=
  { s with
    simProver := Function.update s.simProver sender (Function.update (s.simProver sender) idD st) }

/-- Update `simVerifier sender idD` to `st`. -/
@[expose] def ComAndSimState.setVerifier (s : ComAndSimState) (sender : Fin 2) (idD : ℕ)
    (st : VerifierProofState) : ComAndSimState :=
  { s with
    simVerifier :=
      Function.update s.simVerifier sender (Function.update (s.simVerifier sender) idD st) }

/-- Mark auxiliary `[r]` and `[u]` slots committed (with placeholder `false`) for repetitions
`0, ..., k - 1`. -/
@[expose] def markAuxCommitted (bank : HComState) (c κ idD : ℕ) : ℕ → HComState
  | 0 => bank
  | k + 1 =>
    let b1 := markAuxCommitted bank c κ idD k
    let b2 := { b1 with bits := Function.update b1.bits (andRSlot c κ idD k) (some false) }
    { b2 with bits := Function.update b2.bits (andUSlot c κ idD k) (some false) }

/-- Record simulated openings `andLin1 ↦ t_r` and `andLin2 ↦ false` for repetitions
`0, ..., k - 1`. -/
@[expose] def recordAuxOpen (bank : HComState) (c κ idD idA idB : ℕ) (es tBits : List Bool) :
    ℕ → HComState
  | 0 => bank
  | k + 1 =>
    let b1 := recordAuxOpen bank c κ idD idA idB es tBits k
    let e := es.getD k false
    let t := tBits.getD k false
    let b2 := { b1 with opened := Function.update b1.opened (andLin1 c κ idD idA k e) (some t) }
    { b2 with opened := Function.update b2.opened (andLin2 c κ idD idB k e t) (some false) }

/-- Sync a user slot commitment `id < c` of honest `sender ∉ C` from `fHComAnd`. -/
private def simSyncUserCommit (sender : Fin 2) (id : ℕ) (s : ComAndSimState) :
    ProbOracleComp FComAndRoutedSpec ComAndSimState :=
  if ((s.simHCom.bank sender).bits id).isSome then pure s
  else do
    match ← queryNet (.inr (.hcom ⟨sender, .queryCommit id⟩)) with
    | .inr (some (.committed _)) =>
      let b := s.simHCom.bank sender
      return s.setBank sender { b with bits := Function.update b.bits id (some false) }
    | _ => return s

/-- Sync a user linear opening `ids` of honest `sender ∉ C` from `fHComAnd`. -/
private def simSyncUserOpen (C : Finset (Fin 2)) (c : ℕ) (sender : Fin 2) (ids : List ℕ)
    (s : ComAndSimState) : ProbOracleComp FComAndRoutedSpec ComAndSimState :=
  if sender ∈ C || !ids.all (· < c) || ((s.simHCom.bank sender).opened ids).isSome then pure s
  else do
    match ← queryNet (.inr (.hcom ⟨sender, .queryOpen ids⟩)) with
    | .inr (some (.openedLin _ v)) =>
      let b := s.simHCom.bank sender
      return s.setBank sender { b with opened := Function.update b.opened ids (some v) }
    | _ => return s

/-- Sync honest prover `sender ∉ C`'s AND proof for `idD < c` from `fHComAnd`. -/
private def simSyncProof (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (idD : ℕ)
    (s : ComAndSimState) : ProbOracleComp FComAndRoutedSpec ComAndSimState :=
  if sender ∈ C || s.simProver sender idD ≠ .idle || !(idD < c) then pure s
  else do
    match ← queryNet (.inr (.queryAnd sender idD)) with
    | .inr (some (.andVerified _ idA idB _)) =>
      let b' := markAuxCommitted (s.simHCom.bank sender) c κ idD κ
      return (s.setBank sender b').setProver sender idD (.committed idA idB)
    | _ => return s

/-- Sync slot `id` (user slot `< c` or auxiliary slot decoded to `idD`) of honest `sender ∉ C`. -/
private def simSyncSlot (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (id : ℕ)
    (s : ComAndSimState) : ProbOracleComp FComAndRoutedSpec ComAndSimState :=
  if sender ∈ C then pure s
  else if id < c then simSyncUserCommit sender id s
  else if 0 < κ && id < c + 2 * κ * c then
    simSyncProof C c κ sender (((id - c) / 2) / κ) s
  else pure s

/-- Single-activation transition handler of the straight-line simulator `comAndSim cap`. -/
def comAndSimHandle (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComAndInput ComAndFullNetQ) :
    StateT ComAndSimState (ProbOracleComp (netSpec (RoutedNetQ 2 HComAndInput HComAndBackdoor)
      (RoutedNetR HComAndOutput (Option HComAndOutput))))
      (RoutedNetR HComAndOutput ComAndFullNetR) :=
  fun s =>
  let c := cap κ
  match q with
  | .inl _ => pure (.inl none, s)
  | .inr (.inl (.readProof sender idD)) =>
    if sender ∈ C then pure (.inr (.inl (.proofAnn none)), s)
    else do
      let s1 ← simSyncProof C c κ sender idD s
      return (.inr (.inl (.proofAnn (s1.simProver sender idD).ann?)), s1)
  | .inr (.inl (.sendChallenge sender idA idB idD)) =>
    let v := 1 - sender
    if v ∈ C then pure (.inr (.inl (.challenge none)), s)
    else do
      let s1 ← simSyncProof C c κ sender idD s
      match s1.simVerifier sender idD with
      | .challenged idA' idB' es =>
        if idA' = idA && idB' = idB then return (.inr (.inl (.challenge (some es))), s1)
        else return (.inr (.inl (.challenge none)), s1)
      | .idle =>
        let authOk := if sender ∈ C then true
          else (s1.simProver sender idD).ann? == some (idA, idB)
        let b := s1.simHCom.bank sender
        if idA < c && idB < c && idD < c && authOk && !b.aborted &&
            b.comDelivered idA && b.comDelivered idB && b.comDelivered idD &&
            evalCheckAuxCom b c κ idD κ then do
          let es ← ProbOracleComp.sample (sampleBits κ)
          return (.inr (.inl (.challenge (some es))),
            s1.setVerifier sender idD (.challenged idA idB es))
        else return (.inr (.inl (.challenge none)), s1)
      | .verified _ _ | .aborted => return (.inr (.inl (.challenge none)), s1)
  | .inr (.inl (.deliverChallenge sender idD es)) =>
    if sender ∈ C then pure (.inr (.inl .ack), s)
    else do
      let s1 ← simSyncProof C c κ sender idD s
      match s1.simProver sender idD with
      | .committed idA idB =>
        if es.length = κ then do
          let tBits ← ProbOracleComp.sample (sampleBits κ)
          let b' := recordAuxOpen (s1.simHCom.bank sender) c κ idD idA idB es tBits κ
          let s2 := (s1.setBank sender b').setProver sender idD (.responded idA idB es tBits)
          return (.inr (.inl .ack), s2)
        else return (.inr (.inl .ack), s1)
      | .idle | .responded _ _ _ _ => return (.inr (.inl .ack), s1)
  | .inr (.inl (.finishVerify sender idD)) =>
    let v := 1 - sender
    if v ∈ C then pure (.inr (.inl .ack), s)
    else match s.simVerifier sender idD with
      | .challenged idA idB es =>
        let b := s.simHCom.bank sender
        if b.aborted then pure (.inr (.inl .ack), s)
        else match evalVerifyAux b c κ idD idA idB es κ with
          | .accepted => do
            if sender ∈ C then
              let _ ← queryNet (.inl (sender, .proveAnd idA idB idD))
              let _ ← queryNet (.inr (.deliverAnd sender idD))
              return (.inr (.inl .ack), s.setVerifier sender idD (.verified idA idB))
            else
              let _ ← queryNet (.inr (.deliverAnd sender idD))
              return (.inr (.inl .ack), s.setVerifier sender idD (.verified idA idB))
          | .rejected => do
            let _ ← queryNet (.inr (.abortAnd sender idD))
            return (.inr (.inl .ack), s.setVerifier sender idD .aborted)
          | .waiting => pure (.inr (.inl .ack), s)
      | .idle | .verified _ _ | .aborted => pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl (i, cmd))) =>
    if i ∉ C then pure (.inr (.inr (.inl none)), s)
    else match cmd with
      | .commit id b =>
        let res := s.simHCom.stepInput i (.commit id b)
        let s1 := { s with simHCom := res.2 }
        if id < c then do
          let _ ← queryNet (.inl (i, .commit id b))
          return (.inr (.inr (.inl res.1)), s1)
        else pure (.inr (.inr (.inl res.1)), s1)
      | .openLin ids =>
        let res := s.simHCom.stepInput i (.openLin ids)
        let s1 := { s with simHCom := res.2 }
        if ids.all (· < c) then do
          let _ ← queryNet (.inl (i, .openLin ids))
          return (.inr (.inr (.inl res.1)), s1)
        else pure (.inr (.inr (.inl res.1)), s1)
      | .queryCommit id =>
        pure (.inr (.inr (.inl (s.simHCom.stepInput i (.queryCommit id)).1)), s)
      | .queryOpen ids =>
        pure (.inr (.inr (.inl (s.simHCom.stepInput i (.queryOpen ids)).1)), s)
  | .inr (.inr (.inr ⟨sender, bq⟩)) => match bq with
      | .queryCommit id => do
        let s1 ← simSyncSlot C c κ sender id s
        let res := s1.simHCom.stepBackdoor ⟨sender, .queryCommit id⟩
        return (.inr (.inr (.inr res.1)), { s1 with simHCom := res.2 })
      | .queryOpen ids => do
        let s1 ← simSyncUserOpen C c sender ids s
        let res := s1.simHCom.stepBackdoor ⟨sender, .queryOpen ids⟩
        return (.inr (.inr (.inr res.1)), { s1 with simHCom := res.2 })
      | .deliverCommit id => do
        let s1 ← simSyncSlot C c κ sender id s
        let res := s1.simHCom.stepBackdoor ⟨sender, .deliverCommit id⟩
        let s2 := { s1 with simHCom := res.2 }
        if id < c then do
          let _ ← queryNet (.inr (.hcom ⟨sender, .deliverCommit id⟩))
          return (.inr (.inr (.inr res.1)), s2)
        else return (.inr (.inr (.inr res.1)), s2)
      | .deliverOpen ids => do
        let s1 ← simSyncUserOpen C c sender ids s
        let res := s1.simHCom.stepBackdoor ⟨sender, .deliverOpen ids⟩
        let s2 := { s1 with simHCom := res.2 }
        if ids.all (· < c) then do
          let _ ← queryNet (.inr (.hcom ⟨sender, .deliverOpen ids⟩))
          return (.inr (.inr (.inr res.1)), s2)
        else return (.inr (.inr (.inr res.1)), s2)
      | .abort => do
        let res := s.simHCom.stepBackdoor ⟨sender, .abort⟩
        let _ ← queryNet (.inr (.hcom ⟨sender, .abort⟩))
        return (.inr (.inr (.inr res.1)), { s with simHCom := res.2 })

/-- Unified straight-line simulator for the dummy adversary of `comAndProtocol cap` against
`fHComAnd cap`, covering all static corruption sets `C ⊆ Fin 2`. -/
@[expose] def comAndSim (cap : ℕ → ℕ) : ComAndSim := fun κ C =>
  { State := ComAndSimState
    init := pure { simHCom := HCom2State.init (extCap cap κ) }
    handle := comAndSimHandle cap κ C }

/-- On a routed party-input query, `comAndSim` returns `.inl none` without changing state. -/
theorem comAndSim_handle_inl (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : Fin 2 × HComAndInput) (s : ComAndSimState) :
    ((comAndSim cap κ C).handle (.inl q)).run s = pure (.inl none, s) := by
  simp [comAndSim, comAndSimHandle, StateT.run]

private theorem simSyncUserCommit_qb (sender : Fin 2) (id : ℕ) (s : ComAndSimState) :
    OracleComp.IsQueryBounded (simSyncUserCommit sender id s) 1 := by
  dsimp only [simSyncUserCommit]
  split_ifs
  · exact .pure _ _
  · exact (OracleComp.IsCostBounded.query _).bind_zero_right fun r => by
      rcases r with _ | (_ | (_ | _ | _ | _)) <;> exact .pure _ _

private theorem simSyncUserOpen_qb (C : Finset (Fin 2)) (c : ℕ) (sender : Fin 2) (ids : List ℕ)
    (s : ComAndSimState) : OracleComp.IsQueryBounded (simSyncUserOpen C c sender ids s) 1 := by
  dsimp only [simSyncUserOpen]
  split_ifs
  · exact .pure _ _
  · exact (OracleComp.IsCostBounded.query _).bind_zero_right fun r => by
      rcases r with _ | (_ | (_ | _ | _ | _)) <;> exact .pure _ _

private theorem simSyncProof_qb (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (idD : ℕ)
    (s : ComAndSimState) : OracleComp.IsQueryBounded (simSyncProof C c κ sender idD s) 1 := by
  dsimp only [simSyncProof]
  split_ifs
  · exact .pure _ _
  · exact (OracleComp.IsCostBounded.query _).bind_zero_right fun r => by
      rcases r with _ | (_ | (_ | _ | _ | _)) <;> exact .pure _ _

private theorem simSyncSlot_qb (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (id : ℕ)
    (s : ComAndSimState) : OracleComp.IsQueryBounded (simSyncSlot C c κ sender id s) 1 := by
  dsimp only [simSyncSlot]
  split_ifs
  · exact .pure _ _
  · exact simSyncUserCommit_qb sender id s
  · exact simSyncProof_qb C c κ sender _ s
  · exact .pure _ _

/-- Every activation of `comAndSim cap` makes at most `κ + 2` calls. -/
theorem comAndSim_polyBounded (cap : ℕ → ℕ) :
    (comAndSim cap).PolyBounded (Polynomial.X + 2) := fun κ C => by
  have hev : (Polynomial.X + 2 : Polynomial ℕ).eval κ = κ + 2 := by
    simp [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
  rw [hev]
  refine ⟨.pure _ _, fun q s => ?_⟩
  rcases q with _ | nq | ⟨i, cmd⟩ | ⟨sender, bq⟩ <;>
    dsimp only [comAndSim, comAndSimHandle, StateT.run]
  · exact .pure _ _
  · cases nq with
    | readProof sender idD =>
      dsimp only
      split_ifs <;> try exact .pure _ _
      exact (simSyncProof_qb C (cap κ) κ sender idD s).bind_pure.mono (by omega)
    | sendChallenge sender _ _ idD =>
      dsimp only
      by_cases hv : (1 - sender) ∈ C <;> simp only [hv, ↓reduceIte]
      · exact .pure _ _
      · refine ((simSyncProof_qb C (cap κ) κ sender idD s).bind (m := κ) fun s1 => ?_).mono
          (by omega)
        cases s1.simVerifier sender idD with
        | challenged _ _ _ =>
          dsimp only
          split_ifs <;> exact .pure _ _
        | verified _ _ | aborted => exact .pure _ _
        | idle =>
          dsimp only
          split_ifs <;> try exact .pure _ _
          all_goals exact (Machine.isQueryBounded_sample (sampleBits_isQueryBounded κ)).bind_pure
    | deliverChallenge sender idD _ =>
      dsimp only
      by_cases hm : sender ∈ C <;> simp only [hm, ↓reduceIte]
      · exact .pure _ _
      · refine ((simSyncProof_qb C (cap κ) κ sender idD s).bind (m := κ) fun s1 => ?_).mono
          (by omega)
        cases s1.simProver sender idD with
        | committed _ _ =>
          dsimp only
          split_ifs <;> try exact .pure _ _
          exact (Machine.isQueryBounded_sample (sampleBits_isQueryBounded κ)).bind_pure
        | idle | responded _ _ _ _ => exact .pure _ _
    | finishVerify sender idD =>
      dsimp only
      by_cases hv : (1 - sender) ∈ C <;> simp only [hv, ↓reduceIte]
      · exact .pure _ _
      · cases s.simVerifier sender idD with
        | challenged idA idB es =>
          dsimp only
          cases (s.simHCom.bank sender).aborted <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · cases evalVerifyAux (s.simHCom.bank sender) (cap κ) κ idD idA idB es κ with
            | accepted =>
              dsimp only
              split_ifs
              · exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
                  (OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)
              · exact (OracleComp.IsCostBounded.query _).bind_pure.mono (by omega)
            | rejected => exact (OracleComp.IsCostBounded.query _).bind_pure.mono (by omega)
            | waiting => exact .pure _ _
          · exact .pure _ _
        | idle | verified _ _ | aborted => exact .pure _ _
  · by_cases hi : i ∈ C <;> simp only [hi, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    · cases cmd <;> dsimp only <;> try exact .pure _ _
      all_goals split_ifs <;> try exact .pure _ _
      all_goals exact (OracleComp.IsCostBounded.query _).bind_pure.mono (by omega)
    · exact .pure _ _
  · cases bq with
    | queryCommit id =>
      exact (simSyncSlot_qb C (cap κ) κ sender id s).bind_pure.mono (by omega)
    | queryOpen ids =>
      exact (simSyncUserOpen_qb C (cap κ) sender ids s).bind_pure.mono (by omega)
    | deliverCommit id =>
      exact ((simSyncSlot_qb C (cap κ) κ sender id s).bind (m := 1) fun _ => by
        split_ifs <;> try exact .pure _ _
        exact (OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)
    | deliverOpen ids =>
      exact ((simSyncUserOpen_qb C (cap κ) sender ids s).bind (m := 1) fun _ => by
        split_ifs <;> try exact .pure _ _
        exact (OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)
    | abort => exact (OracleComp.IsCostBounded.query _).bind_pure.mono (by omega)


/-! ### Pure loop/sync mirrors, `midMachine`, and shared handler lemmas -/

/-- Pure mirror of `commitAuxLoop`: commits auxiliary `[r]` and `[u]` pairs for `0, ..., k - 1`
on `HComState`. -/
@[expose] def applyCommitAux (bank : HComState) (c κ idD : ℕ) (b : Bool) (rBits : List Bool) :
    ℕ → HComState
  | 0 => bank
  | k + 1 =>
    let b1 := applyCommitAux bank c κ idD b rBits k
    let rBit := rBits.getD k false
    let b2 := (b1.stepSender (.commit (andRSlot c κ idD k) rBit)).2
    (b2.stepSender (.commit (andUSlot c κ idD k) (rBit && b))).2

/-- Pure mirror of `openAuxLoop`: opens auxiliary linear combinations `andLin1` and `andLin2` for
`0, ..., k - 1` on `HComState`. -/
@[expose] def applyOpenAux (bank : HComState) (c κ idD idA idB : ℕ) (a : Bool)
    (rBits es : List Bool) : ℕ → HComState
  | 0 => bank
  | k + 1 =>
    let b1 := applyOpenAux bank c κ idD idA idB a rBits es k
    let rBit := rBits.getD k false
    let e := es.getD k false
    let t := rBit ^^ (e && a)
    let b2 := (b1.stepSender (.openLin (andLin1 c κ idD idA k e))).2
    (b2.stepSender (.openLin (andLin2 c κ idD idB k e t))).2

/-- Pure mirror of `simSyncUserCommit`: mirrors user commitment `id` of `sender` from `sF` into
`sS`. -/
@[expose] def syncUserCommitPure (sender : Fin 2) (id : ℕ) (sS : ComAndSimState)
    (sF : HComAndState) : ComAndSimState :=
  if ((sS.simHCom.bank sender).bits id).isSome then sS
  else if ((sF.hcom.bank sender).bits id).isSome then
    let b := sS.simHCom.bank sender
    sS.setBank sender { b with bits := Function.update b.bits id (some false) }
  else sS

/-- Pure mirror of `simSyncUserOpen`: mirrors user linear opening `ids` of honest `sender ∉ C` from
`sF` into `sS`. -/
@[expose] def syncUserOpenPure (C : Finset (Fin 2)) (c : ℕ) (sender : Fin 2) (ids : List ℕ)
    (sS : ComAndSimState) (sF : HComAndState) : ComAndSimState :=
  if sender ∈ C || !ids.all (· < c) || ((sS.simHCom.bank sender).opened ids).isSome then sS
  else match (sF.hcom.bank sender).opened ids with
    | some v =>
      let b := sS.simHCom.bank sender
      sS.setBank sender { b with opened := Function.update b.opened ids (some v) }
    | none => sS

/-- Pure mirror of `simSyncProof`: mirrors honest prover `sender ∉ C`'s AND proof at `idD < c`
from `sF` into `sS`. -/
@[expose] def syncProofPure (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (idD : ℕ)
    (sS : ComAndSimState) (sF : HComAndState) : ComAndSimState :=
  if sender ∈ C || sS.simProver sender idD ≠ .idle || !(idD < c) then sS
  else match sF.andSlots sender idD with
    | .pending idA idB | .verified idA idB =>
      let b' := markAuxCommitted (sS.simHCom.bank sender) c κ idD κ
      (sS.setBank sender b').setProver sender idD (.committed idA idB)
    | .idle | .aborted => sS

/-- Pure mirror of `simSyncSlot`: mirrors user slot `< c` or decoded auxiliary slot of honest
`sender ∉ C` from `sF` into `sS`. -/
@[expose] def syncSlotPure (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (id : ℕ)
    (sS : ComAndSimState) (sF : HComAndState) : ComAndSimState :=
  if sender ∈ C then sS
  else if id < c then syncUserCommitPure sender id sS sF
  else if 0 < κ && id < c + 2 * κ * c then
    syncProofPure C c κ sender (((id - c) / 2) / κ) sS sF
  else sS

theorem syncProofPure_simVerifier (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2)
    (idD : ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    (syncProofPure C c κ sender idD sS sF).simVerifier = sS.simVerifier := by
  dsimp only [syncProofPure]
  split_ifs
  · rfl
  · cases sF.andSlots sender idD <;> rfl

private theorem syncProofPure_bits_of_ne (C : Finset (Fin 2)) (c κ : ℕ) (sender s : Fin 2)
    (hne : s ≠ sender) (idD : ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    ((syncProofPure C c κ sender idD sS sF).simHCom.bank s).bits =
      (sS.simHCom.bank s).bits := by
  dsimp only [syncProofPure]
  split_ifs
  · rfl
  · cases sF.andSlots sender idD <;> simp [ComAndSimState.setProver, ComAndSimState.setBank, hne]

theorem syncProofPure_bits_of_corrupt {C : Finset (Fin 2)} (c κ : ℕ) (sender : Fin 2)
    {s : Fin 2} (hs : s ∈ C) (idD : ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    ((syncProofPure C c κ sender idD sS sF).simHCom.bank s).bits = (sS.simHCom.bank s).bits := by
  by_cases hm : sender ∈ C
  · simp [syncProofPure, hm]
  · exact syncProofPure_bits_of_ne C c κ sender s (fun e => hm (e ▸ hs)) idD sS sF

theorem syncSlotPure_simVerifier (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2)
    (id : ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    (syncSlotPure C c κ sender id sS sF).simVerifier = sS.simVerifier := by
  dsimp only [syncSlotPure]
  split_ifs
  · rfl
  · dsimp only [syncUserCommitPure]
    split_ifs <;> rfl
  · exact syncProofPure_simVerifier ..
  · rfl

theorem syncSlotPure_bits_of_corrupt {C : Finset (Fin 2)} (c κ : ℕ) (sender : Fin 2)
    {s : Fin 2} (hs : s ∈ C) (id : ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    ((syncSlotPure C c κ sender id sS sF).simHCom.bank s).bits = (sS.simHCom.bank s).bits := by
  dsimp only [syncSlotPure]
  split_ifs with h1
  · rfl
  · dsimp only [syncUserCommitPure]
    split_ifs
    · rfl
    · simp [ComAndSimState.setBank, show s ≠ sender from fun e => h1 (e ▸ hs)]
    · rfl
  · exact syncProofPure_bits_of_corrupt c κ sender hs _ sS sF
  · rfl

theorem syncUserOpenPure_simVerifier (C : Finset (Fin 2)) (c : ℕ) (sender : Fin 2)
    (ids : List ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    (syncUserOpenPure C c sender ids sS sF).simVerifier = sS.simVerifier := by
  dsimp only [syncUserOpenPure]
  split_ifs
  · rfl
  · cases (sF.hcom.bank sender).opened ids <;> rfl

theorem syncUserOpenPure_bits (C : Finset (Fin 2)) (c : ℕ) (sender s : Fin 2)
    (ids : List ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    ((syncUserOpenPure C c sender ids sS sF).simHCom.bank s).bits =
      (sS.simHCom.bank s).bits := by
  dsimp only [syncUserOpenPure]
  split_ifs
  · rfl
  · cases (sF.hcom.bank sender).opened ids with
    | none => rfl
    | some _ => by_cases e : s = sender <;> simp [ComAndSimState.setBank, e]

theorem hcom2_stepInput_openLin_bits (b : HCom2State) (i s : Fin 2) (ids : List ℕ) :
    ((b.stepInput i (.openLin ids)).2.bank s).bits = (b.bank s).bits := by
  dsimp only [HCom2State.stepInput, HComState.stepSender]
  by_cases e : s = i
  · subst e
    simp only [Function.update_self]
    split_ifs <;> rfl
  · simp [e]

private theorem runFrom_fHComAnd_qNet (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComAndInput HComAndBackdoor) (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom (liftNet (queryNet q)) sF =
      pure (routedPure C HComAndState.stepInput HComAndState.stepBackdoor q sF) := by
  dsimp only [liftNet]
  rw [Machine.liftRightProgram_query]
  erw [Machine.runFrom_query]
  exact (fHComAnd cap).corruptRouter_handle_inr_run_pure κ C (fun _ _ _ => rfl)
    (fun _ _ => rfl) q sF

private theorem runFrom_fHComAnd_backdoor (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : HComAndBackdoor) (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom (liftNet (queryNet (.inr q))) sF =
      pure (.inr (sF.stepBackdoor q).1, (sF.stepBackdoor q).2) :=
  runFrom_fHComAnd_qNet cap κ C (.inr q) sF

private theorem runFrom_fHComAnd_party (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∈ C) (x : HComAndInput) (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (queryNet (.inl (i, x)))) sF =
      pure (.inl (sF.stepInput i x).1, (sF.stepInput i x).2) :=
  (runFrom_fHComAnd_qNet cap κ C (.inl (i, x)) sF).trans
    (congrArg pure (routedPure_inl_of_mem HComAndState.stepInput HComAndState.stepBackdoor hi x sF))

private theorem runFrom_syncUserCommit (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (id : ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (simSyncUserCommit sender id sS)) sF =
      pure (syncUserCommitPure sender id sS sF, sF) := by
  dsimp only [simSyncUserCommit, syncUserCommitPure]
  cases h1 : ((sS.simHCom.bank sender).bits id).isSome with
  | true =>
    simp only [↓reduceIte]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_fHComAnd_backdoor cap κ C _ sF)]
    dsimp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
    rw [Function.update_eq_self]
    cases h2 : ((sF.hcom.bank sender).bits id).isSome with
    | true =>
      simp only [↓reduceIte, Option.map_some, HComOutput.toAnd]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases (sF.hcom.bank sender).aborted <;> rfl

private theorem runFrom_syncUserOpen (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (c : ℕ) (sender : Fin 2) (ids : List ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (simSyncUserOpen C c sender ids sS)) sF =
      pure (syncUserOpenPure C c sender ids sS sF, sF) := by
  dsimp only [simSyncUserOpen, syncUserOpenPure]
  cases h1 :
      (decide (sender ∈ C) || !ids.all (· < c) || ((sS.simHCom.bank sender).opened ids).isSome) with
  | true =>
    simp only [↓reduceIte]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_fHComAnd_backdoor cap κ C _ sF)]
    dsimp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
    rw [Function.update_eq_self]
    cases (sF.hcom.bank sender).opened ids with
    | some v => rfl
    | none => cases (sF.hcom.bank sender).aborted <;> rfl

private theorem runFrom_syncProof (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (c : ℕ) (sender : Fin 2) (idD : ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (simSyncProof C c κ sender idD sS)) sF =
      pure (syncProofPure C c κ sender idD sS sF, sF) := by
  dsimp only [simSyncProof, syncProofPure]
  cases h1 :
      (decide (sender ∈ C) || decide (sS.simProver sender idD ≠ .idle) || !decide (idD < c)) with
  | true =>
    simp only [↓reduceIte]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_fHComAnd_backdoor cap κ C _ sF)]
    dsimp only [HComAndState.stepBackdoor]
    cases sF.andSlots sender idD with
    | idle => cases (sF.hcom.bank sender).aborted <;> rfl
    | pending _ _ | verified _ _ | aborted => rfl

private theorem runFrom_syncSlot (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (c : ℕ) (sender : Fin 2) (id : ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (simSyncSlot C c κ sender id sS)) sF =
      pure (syncSlotPure C c κ sender id sS sF, sF) := by
  dsimp only [simSyncSlot, syncSlotPure]
  split_ifs
  · rfl
  · exact runFrom_syncUserCommit cap κ C sender id sS sF
  · exact runFrom_syncProof cap κ C c sender _ sS sF
  · rfl

/-- Execution oracle specification for `comAndProtocol` and `midMachine` with dummy adversary. -/
abbrev ComAndExecSpec :=
  execSpec 2 HComAndInput HComAndOutput
    (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR)

/-- Intermediate closed machine for the two-hop proof: identical to the ideal execution
`execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C` on every state transition, differing
only in that honest `queryAnd` reads `sS.simVerifier` directly. -/
@[expose] def midMachine (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty ComAndExecSpec where
  State := ComAndSimState × HComAndState
  init := (execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).init
  handle
    | .inl (i, .queryAnd idA idB idD) =>
      if i ∈ C then pure none
      else fun s =>
        let sender := 1 - i
        let r : Option HComAndOutput :=
          match s.1.simVerifier sender idD with
          | .verified idA' idB' =>
            if idA' = idA && idB' = idB then some (.andVerified sender idA idB idD)
            else if (s.2.hcom.bank sender).aborted then some .aborted else none
          | .aborted => some .aborted
          | .idle | .challenged _ _ _ =>
            if (s.2.hcom.bank sender).aborted then some .aborted else none
        pure (r, s)
    | q => (execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle q

theorem decode_aux_slot {c κ id : ℕ} (hκ : 0 < κ) (hlo : c ≤ id)
    (hhi : id < c + 2 * κ * c) :
    let idD := ((id - c) / 2) / κ
    let r := ((id - c) / 2) % κ
    idD < c ∧ r < κ ∧
      (id = andRSlot c κ idD r ∧ (id - c) % 2 = 0 ∨
        id = andUSlot c κ idD r ∧ (id - c) % 2 = 1) := by
  dsimp only
  have hsub : id - c < 2 * (κ * c) := by
    have hmul : 2 * κ * c = 2 * (κ * c) := by ring
    omega
  have h1 : (id - c) / 2 < κ * c := Nat.div_lt_of_lt_mul hsub
  have hdiv : ((id - c) / 2) / κ < c := by
    rwa [Nat.div_lt_iff_lt_mul hκ, Nat.mul_comm]
  have hmod : ((id - c) / 2) % κ < κ := Nat.mod_lt _ hκ
  have hdm : ((id - c) / 2) / κ * κ + ((id - c) / 2) % κ = (id - c) / 2 := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  refine ⟨hdiv, hmod, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one (id - c) with hpar | hpar
  · left
    exact ⟨by unfold andRSlot; omega, hpar⟩
  · right
    exact ⟨by unfold andUSlot; omega, hpar⟩

theorem markAuxCommitted_spec (bank : HComState) (c κ idD : ℕ) :
    ∀ k, (markAuxCommitted bank c κ idD k).cap = bank.cap ∧
      (markAuxCommitted bank c κ idD k).comDelivered = bank.comDelivered ∧
      (markAuxCommitted bank c κ idD k).opened = bank.opened ∧
      (markAuxCommitted bank c κ idD k).openDelivered = bank.openDelivered ∧
      (markAuxCommitted bank c κ idD k).aborted = bank.aborted ∧
      ∀ id, ((markAuxCommitted bank c κ idD k).bits id).isSome = true ↔
        (bank.bits id).isSome = true ∨
          ∃ r < k, id = andRSlot c κ idD r ∨ id = andUSlot c κ idD r
  | 0 => ⟨rfl, rfl, rfl, rfl, rfl, fun id => by simp [markAuxCommitted]⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3, h4, h5, hbits⟩ := markAuxCommitted_spec bank c κ idD k
    refine ⟨h1, h2, h3, h4, h5, fun id => ?_⟩
    dsimp only [markAuxCommitted]
    by_cases hu : id = andUSlot c κ idD k
    · subst hu
      simp only [Function.update_self, Option.isSome_some, true_iff]
      exact Or.inr ⟨k, Nat.lt_succ_self k, Or.inr rfl⟩
    · rw [Function.update_of_ne hu]
      by_cases hr : id = andRSlot c κ idD k
      · subst hr
        simp only [Function.update_self, Option.isSome_some, true_iff]
        exact Or.inr ⟨k, Nat.lt_succ_self k, Or.inl rfl⟩
      · rw [Function.update_of_ne hr, hbits]
        constructor
        · rintro (hb | ⟨r, hlt, heq⟩)
          · exact Or.inl hb
          · exact Or.inr ⟨r, Nat.lt_succ_of_lt hlt, heq⟩
        · rintro (hb | ⟨r, hlt, heq⟩)
          · exact Or.inl hb
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
            · exact Or.inr ⟨r, hlt', heq⟩
            · exact (heq.elim hr hu).elim

theorem recordAuxOpen_spec (bank : HComState) (c κ idD idA idB : ℕ)
    (es tBits : List Bool) :
    ∀ k, (recordAuxOpen bank c κ idD idA idB es tBits k).cap = bank.cap ∧
      (recordAuxOpen bank c κ idD idA idB es tBits k).bits = bank.bits ∧
      (recordAuxOpen bank c κ idD idA idB es tBits k).comDelivered = bank.comDelivered ∧
      (recordAuxOpen bank c κ idD idA idB es tBits k).openDelivered = bank.openDelivered ∧
      (recordAuxOpen bank c κ idD idA idB es tBits k).aborted = bank.aborted ∧
      (∀ ids, ids.all (· < c) = true →
        (recordAuxOpen bank c κ idD idA idB es tBits k).opened ids = bank.opened ids) ∧
      (∀ ids, (bank.opened ids).isSome = true →
        ((recordAuxOpen bank c κ idD idA idB es tBits k).opened ids).isSome = true) ∧
      (∀ idD' idB' r e t,
        bank.opened (andLin2 c κ idD' idB' r e t) ≠ some true →
        (recordAuxOpen bank c κ idD idA idB es tBits k).opened
          (andLin2 c κ idD' idB' r e t) ≠ some true)
  | 0 => ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ h => h, fun _ _ _ _ _ h => h⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3, h4, h5, huser, hmono, hno⟩ :=
      recordAuxOpen_spec bank c κ idD idA idB es tBits k
    refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
    · intro ids hu
      dsimp only [recordAuxOpen]
      have hn2 : ids ≠ andLin2 c κ idD idB k (es.getD k false) (tBits.getD k false) := fun h => by
        rw [h, andLin2_not_user] at hu
        cases hu
      have hn1 : ids ≠ andLin1 c κ idD idA k (es.getD k false) := fun h => by
        rw [h, andLin1_not_user] at hu
        cases hu
      rw [Function.update_of_ne hn2, Function.update_of_ne hn1]
      exact huser ids hu
    · intro ids hsome
      dsimp only [recordAuxOpen]
      by_cases h2' : ids = andLin2 c κ idD idB k (es.getD k false) (tBits.getD k false)
      · subst h2'
        simp
      · rw [Function.update_of_ne h2']
        by_cases h1' : ids = andLin1 c κ idD idA k (es.getD k false)
        · subst h1'
          simp
        · rw [Function.update_of_ne h1']
          exact hmono ids hsome
    · intro idD' idB' r e t hnt
      dsimp only [recordAuxOpen]
      by_cases h2' :
          andLin2 c κ idD' idB' r e t =
            andLin2 c κ idD idB k (es.getD k false) (tBits.getD k false)
      · rw [h2', Function.update_self]
        decide
      · rw [Function.update_of_ne h2']
        have h1' : andLin2 c κ idD' idB' r e t ≠ andLin1 c κ idD idA k (es.getD k false) :=
          Ne.symm (andLin1_ne_andLin2 c κ idD idA k _ idD' idB' r e t)
        rw [Function.update_of_ne h1']
        exact hno idD' idB' r e t hnt

theorem evalCheckAuxCom_iff (bank : HComState) (c κ idD : ℕ) :
    ∀ k, evalCheckAuxCom bank c κ idD k = true ↔
      ∀ r < k, bank.comDelivered (andRSlot c κ idD r) = true ∧
        bank.comDelivered (andUSlot c κ idD r) = true
  | 0 => by simp [evalCheckAuxCom]
  | k + 1 => by
    simp only [evalCheckAuxCom, Bool.and_eq_true, evalCheckAuxCom_iff bank c κ idD k]
    constructor
    · rintro ⟨⟨ih, hr⟩, hu⟩ r hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
      · exact ih r hlt'
      · exact ⟨hr, hu⟩
    · intro h
      exact ⟨⟨fun r hlt => h r (Nat.lt_succ_of_lt hlt), (h k (Nat.lt_succ_self k)).1⟩,
        (h k (Nat.lt_succ_self k)).2⟩

theorem evalVerifyAux_ne_rejected {bank : HComState} {c κ idD idB : ℕ}
    (idA : ℕ) (es : List Bool)
    (hno : ∀ r e t, bank.opened (andLin2 c κ idD idB r e t) ≠ some true) :
    ∀ k, evalVerifyAux bank c κ idD idA idB es k ≠ .rejected
  | 0 => by simp [evalVerifyAux]
  | k + 1 => by
    have ih := evalVerifyAux_ne_rejected idA es hno k
    dsimp only [evalVerifyAux]
    simp only [beq_iff_eq, ih, ↓reduceIte]
    cases bank.openDelivered (andLin1 c κ idD idA k (es.getD k false)) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      decide
    | true =>
      simp only [↓reduceIte]
      cases bank.opened (andLin1 c κ idD idA k (es.getD k false)) with
      | none =>
        dsimp only
        decide
      | some t =>
        dsimp only
        cases bank.openDelivered (andLin2 c κ idD idB k (es.getD k false) t) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          decide
        | true =>
          simp only [↓reduceIte]
          cases h2 : bank.opened (andLin2 c κ idD idB k (es.getD k false) t) with
          | none =>
            dsimp only
            decide
          | some b =>
            cases b with
            | false => exact ih
            | true => exact (hno k (es.getD k false) t h2).elim

theorem evalVerifyAux_accepted_iff (bank : HComState) (c κ idD idA idB : ℕ)
    (es : List Bool) :
    ∀ k, evalVerifyAux bank c κ idD idA idB es k = .accepted ↔
      ∀ r < k, ∃ t,
        bank.openDelivered (andLin1 c κ idD idA r (es.getD r false)) = true ∧
        bank.opened (andLin1 c κ idD idA r (es.getD r false)) = some t ∧
        bank.openDelivered (andLin2 c κ idD idB r (es.getD r false) t) = true ∧
        bank.opened (andLin2 c κ idD idB r (es.getD r false) t) = some false
  | 0 => by simp [evalVerifyAux]
  | k + 1 => by
    have ih := evalVerifyAux_accepted_iff bank c κ idD idA idB es k
    dsimp only [evalVerifyAux]
    constructor
    · intro h
      by_cases hr : evalVerifyAux bank c κ idD idA idB es k = .rejected
      · simp only [beq_iff_eq, hr, ↓reduceIte] at h
        cases h
      · simp only [beq_iff_eq, hr, ↓reduceIte] at h
        cases hd1 : bank.openDelivered (andLin1 c κ idD idA k (es.getD k false)) with
        | false =>
          simp only [hd1, Bool.false_eq_true, ↓reduceIte] at h
          cases h
        | true =>
          simp only [hd1, ↓reduceIte] at h
          cases ho1 : bank.opened (andLin1 c κ idD idA k (es.getD k false)) with
          | none =>
            rw [ho1] at h
            cases h
          | some t =>
            rw [ho1] at h
            dsimp only at h
            cases hd2 : bank.openDelivered (andLin2 c κ idD idB k (es.getD k false) t) with
            | false =>
              simp only [hd2, Bool.false_eq_true, ↓reduceIte] at h
              cases h
            | true =>
              simp only [hd2, ↓reduceIte] at h
              cases ho2 : bank.opened (andLin2 c κ idD idB k (es.getD k false) t) with
              | none =>
                rw [ho2] at h
                cases h
              | some v =>
                cases v with
                | false =>
                  rw [ho2] at h
                  intro r hlt
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
                  · exact ih.mp h r hlt'
                  · exact ⟨t, hd1, ho1, hd2, ho2⟩
                | true =>
                  rw [ho2] at h
                  cases h
    · intro h
      have hk : evalVerifyAux bank c κ idD idA idB es k = .accepted :=
        ih.mpr fun r hlt => h r (Nat.lt_succ_of_lt hlt)
      obtain ⟨t, hd1, ho1, hd2, ho2⟩ := h k (Nat.lt_succ_self k)
      rw [hk]
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
      rw [hd1]
      simp only [↓reduceIte]
      rw [ho1]
      dsimp only
      rw [hd2]
      simp only [↓reduceIte]
      rw [ho2]

theorem closeEval_ideal_inr_of_pure (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComAndInput ComAndFullNetQ) (sS sS' : ComAndSimState)
    (sF sF' : HComAndState) (r : RoutedNetR HComAndOutput ComAndFullNetR)
    (h : (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (((comAndSim cap κ C).handle q).run sS)) sF = pure ((r, sS'), sF')) :
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle (.inr q)).run
          (sS, sF)) =
      PMF.pure (r, (sS', sF')) := by
  erw [execMachine_handle_inr, h]
  uc_norm

private theorem closeEval_ideal_inr_of_sample {α : Type} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComAndInput ComAndFullNetQ) (sS : ComAndSimState) (sF : HComAndState)
    (p : ProbComp α) (f : α → RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimState)
    (h : (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (((comAndSim cap κ C).handle q).run sS)) sF =
      (ProbOracleComp.sample p >>= fun a => pure (f a, sF))) :
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle (.inr q)).run
          (sS, sF)) =
      p.eval.map fun a => ((f a).1, ((f a).2, sF)) := by
  erw [execMachine_handle_inr, h]
  uc_norm

private theorem runFrom_liftNet_sample_pure {n : ℕ} {In Out NetQ NetR α β : Type}
    (R : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (p : ProbComp α) (f : α → β) (s : R.State) :
    R.runFrom (liftNet (ProbOracleComp.sample p >>= fun a => pure (f a))) s =
      (ProbOracleComp.sample p >>= fun a => pure (f a, s)) := by
  dsimp only [liftNet]
  rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
    Machine.runFrom_sample_bind]
  rfl

theorem closeEval_ideal_readProof (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (idD : ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    let s1 := syncProofPure C (cap κ) κ sender idD sS sF
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
          (.inr (.inr (.inl (.readProof sender idD))))).run (sS, sF)) =
      PMF.pure
        (.inr (.inl (.proofAnn (if sender ∈ C then none else (s1.simProver sender idD).ann?))),
          (if sender ∈ C then sS else s1, sF)) := by
  intro s1
  refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
  dsimp only [comAndSim, comAndSimHandle, StateT.run]
  by_cases hm : sender ∈ C
  · simp only [hm, ↓reduceIte]
    rfl
  · simp only [hm, ↓reduceIte]
    rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_syncProof cap κ C (cap κ) sender idD sS sF)]
    rfl

theorem closeEval_ideal_sendChallenge (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (idA idB idD : ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    let s1 := syncProofPure C (cap κ) κ sender idD sS sF
    let b := s1.simHCom.bank sender
    let authOk := if sender ∈ C then true else (s1.simProver sender idD).ann? == some (idA, idB)
    let cond := decide (idA < cap κ) && decide (idB < cap κ) && decide (idD < cap κ) &&
      authOk && !b.aborted && b.comDelivered idA && b.comDelivered idB &&
      b.comDelivered idD && evalCheckAuxCom b (cap κ) κ idD κ
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
          (.inr (.inr (.inl (.sendChallenge sender idA idB idD))))).run (sS, sF)) =
      if (1 - sender) ∈ C then PMF.pure (.inr (.inl (.challenge none)), (sS, sF))
      else match s1.simVerifier sender idD with
        | .challenged idA' idB' es =>
          if idA' = idA && idB' = idB then
            PMF.pure (.inr (.inl (.challenge (some es))), (s1, sF))
          else PMF.pure (.inr (.inl (.challenge none)), (s1, sF))
        | .idle =>
          if cond then
            (sampleBits κ).eval.map fun es =>
              (.inr (.inl (.challenge (some es))),
                (s1.setVerifier sender idD (.challenged idA idB es), sF))
          else PMF.pure (.inr (.inl (.challenge none)), (s1, sF))
        | .verified _ _ | .aborted => PMF.pure (.inr (.inl (.challenge none)), (s1, sF)) := by
  intro s1 b authOk cond
  by_cases hv : (1 - sender) ∈ C
  · simp only [hv, ↓reduceIte]
    refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
    simp only [comAndSim, comAndSimHandle, StateT.run, hv, ↓reduceIte]
    rfl
  · simp only [hv, ↓reduceIte]
    have hsync := runFrom_syncProof cap κ C (cap κ) sender idD sS sF
    cases hvs : s1.simVerifier sender idD with
    | challenged a' b' es =>
      dsimp only
      split_ifs with heq <;>
        exact closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ (by
          dsimp only [comAndSim, comAndSimHandle, StateT.run]
          simp only [hv, ↓reduceIte]
          rw [runFrom_liftNet_bind_of_pure _ _ hsync]
          refine (congrArg (fun p =>
              (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom (liftNet p) sF)
            (by dsimp only [s1] at hvs; simp only [hvs, heq, ↓reduceIte]; rfl)).trans rfl)
    | verified _ _ | aborted =>
      refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
      dsimp only [comAndSim, comAndSimHandle, StateT.run]
      simp only [hv, ↓reduceIte]
      rw [runFrom_liftNet_bind_of_pure _ _ hsync]
      exact (congrArg (fun p =>
          (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom (liftNet p) sF)
        (by dsimp only [s1] at hvs; simp only [hvs]; rfl)).trans rfl
    | idle =>
      dsimp only
      cases hc : cond with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
        dsimp only [comAndSim, comAndSimHandle, StateT.run]
        simp only [hv, ↓reduceIte]
        rw [runFrom_liftNet_bind_of_pure _ _ hsync]
        exact (congrArg (fun p =>
            (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom (liftNet p) sF)
          (by dsimp only [s1, b, authOk, cond] at hvs hc
              simp only [hvs, hc, Bool.false_eq_true, ↓reduceIte]
              rfl)).trans rfl
      | true =>
        simp only [↓reduceIte]
        refine closeEval_ideal_inr_of_sample cap κ C _ sS sF (sampleBits κ)
          (fun es => (.inr (.inl (.challenge (some es))),
            s1.setVerifier sender idD (.challenged idA idB es))) ?_
        dsimp only [comAndSim, comAndSimHandle, StateT.run]
        simp only [hv, ↓reduceIte]
        rw [runFrom_liftNet_bind_of_pure _ _ hsync]
        refine (congrArg (fun p =>
            (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom (liftNet p) sF)
          (by dsimp only [s1, b, authOk, cond] at hvs hc
              simp only [hvs, hc, ↓reduceIte]
              rfl)).trans ?_
        exact runFrom_liftNet_sample_pure _ _ _ _

theorem closeEval_ideal_deliverChallenge (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (idD : ℕ) (es : List Bool) (sS : ComAndSimState) (sF : HComAndState) :
    let s1 := syncProofPure C (cap κ) κ sender idD sS sF
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
          (.inr (.inr (.inl (.deliverChallenge sender idD es))))).run (sS, sF)) =
      if sender ∈ C then PMF.pure (.inr (.inl .ack), (sS, sF))
      else match s1.simProver sender idD with
        | .committed idA idB =>
          if es.length = κ then
            (sampleBits κ).eval.map fun tBits =>
              (.inr (.inl .ack),
                (((s1.setBank sender
                    (recordAuxOpen (s1.simHCom.bank sender) (cap κ) κ idD idA idB es tBits
                      κ)).setProver
                  sender idD (.responded idA idB es tBits)), sF))
          else PMF.pure (.inr (.inl .ack), (s1, sF))
        | .idle | .responded _ _ _ _ => PMF.pure (.inr (.inl .ack), (s1, sF)) := by
  intro s1
  by_cases hm : sender ∈ C
  · simp only [hm, ↓reduceIte]
    exact closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ (by
      simp only [comAndSim, comAndSimHandle, StateT.run, hm, ↓reduceIte]
      rfl)
  · simp only [hm, ↓reduceIte]
    have hsync := runFrom_syncProof cap κ C (cap κ) sender idD sS sF
    cases hp : s1.simProver sender idD with
    | idle | responded _ _ _ _ =>
      refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
      dsimp only [comAndSim, comAndSimHandle, StateT.run]
      simp only [hm, ↓reduceIte]
      rw [runFrom_liftNet_bind_of_pure _ _ hsync]
      erw [hp]
      rfl
    | committed idA idB =>
      dsimp only
      by_cases hlen : es.length = κ
      · simp only [hlen, ↓reduceIte]
        refine closeEval_ideal_inr_of_sample cap κ C _ sS sF (sampleBits κ)
          (fun tBits => (.inr (.inl .ack),
            (s1.setBank sender
              (recordAuxOpen (s1.simHCom.bank sender) (cap κ) κ idD idA idB es tBits
                κ)).setProver sender idD (.responded idA idB es tBits))) ?_
        dsimp only [comAndSim, comAndSimHandle, StateT.run]
        simp only [hm, ↓reduceIte]
        rw [runFrom_liftNet_bind_of_pure _ _ hsync]
        erw [hp]
        dsimp only
        rw [ite_eq_left hlen]
        exact runFrom_liftNet_sample_pure _ _ _ _
      · simp only [hlen, ↓reduceIte]
        refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
        dsimp only [comAndSim, comAndSimHandle, StateT.run]
        simp only [hm, ↓reduceIte]
        rw [runFrom_liftNet_bind_of_pure _ _ hsync]
        erw [hp]
        dsimp only
        rw [ite_eq_right hlen]
        rfl

theorem closeEval_ideal_finishVerify (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (idD : ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
          (.inr (.inr (.inl (.finishVerify sender idD))))).run (sS, sF)) =
      if (1 - sender) ∈ C then PMF.pure (.inr (.inl .ack), (sS, sF))
      else match sS.simVerifier sender idD with
        | .challenged idA idB es =>
          if (sS.simHCom.bank sender).aborted then PMF.pure (.inr (.inl .ack), (sS, sF))
          else match evalVerifyAux (sS.simHCom.bank sender) (cap κ) κ idD idA idB es κ with
            | .accepted =>
              if sender ∈ C then
                let sF1 := (sF.stepInput sender (.proveAnd idA idB idD)).2
                let sF2 := (sF1.stepBackdoor (.deliverAnd sender idD)).2
                PMF.pure (.inr (.inl .ack), (sS.setVerifier sender idD (.verified idA idB), sF2))
              else
                let sF1 := (sF.stepBackdoor (.deliverAnd sender idD)).2
                PMF.pure (.inr (.inl .ack), (sS.setVerifier sender idD (.verified idA idB), sF1))
            | .rejected =>
              let sF1 := (sF.stepBackdoor (.abortAnd sender idD)).2
              PMF.pure (.inr (.inl .ack), (sS.setVerifier sender idD .aborted, sF1))
            | .waiting => PMF.pure (.inr (.inl .ack), (sS, sF))
        | .idle | .verified _ _ | .aborted => PMF.pure (.inr (.inl .ack), (sS, sF)) := by
  by_cases hv : (1 - sender) ∈ C
  · simp only [hv, ↓reduceIte]
    exact closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ (by
      simp only [comAndSim, comAndSimHandle, StateT.run, hv, ↓reduceIte]
      rfl)
  · simp only [hv, ↓reduceIte]
    cases hvs : sS.simVerifier sender idD with
    | idle | verified _ _ | aborted =>
      exact closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ (by
        simp only [comAndSim, comAndSimHandle, StateT.run, hv, hvs, ↓reduceIte]
        rfl)
    | challenged idA idB es =>
      dsimp only
      cases hab : (sS.simHCom.bank sender).aborted with
      | true =>
        simp only [↓reduceIte]
        exact closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ (by
          simp only [comAndSim, comAndSimHandle, StateT.run, hv, hvs, hab, ↓reduceIte]
          rfl)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hev : evalVerifyAux (sS.simHCom.bank sender) (cap κ) κ idD idA idB es κ with
        | waiting =>
          exact closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ (by
            simp only [comAndSim, comAndSimHandle, StateT.run, hv, hvs, hab, hev,
              Bool.false_eq_true, ↓reduceIte]
            rfl)
        | rejected =>
          refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
          simp only [comAndSim, comAndSimHandle, StateT.run, hv, hvs, hab, hev,
            Bool.false_eq_true, ↓reduceIte]
          rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_fHComAnd_backdoor cap κ C _ sF)]
          rfl
        | accepted =>
          by_cases hm : sender ∈ C
          · simp only [hm, ↓reduceIte]
            refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
            simp only [comAndSim, comAndSimHandle, StateT.run, hv, hvs, hab, hev, hm,
              Bool.false_eq_true, ↓reduceIte]
            rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_fHComAnd_party cap κ C hm _ sF),
              runFrom_liftNet_bind_of_pure _ _ (runFrom_fHComAnd_backdoor cap κ C _ _)]
            rfl
          · simp only [hm, ↓reduceIte]
            refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
            simp only [comAndSim, comAndSimHandle, StateT.run, hv, hvs, hab, hev, hm,
              Bool.false_eq_true, ↓reduceIte]
            rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_fHComAnd_backdoor cap κ C _ sF)]
            rfl

theorem closeEval_ideal_corruptHCom (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (cmd : HComInput) (sS : ComAndSimState) (sF : HComAndState) :
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
          (.inr (.inr (.inr (.inl (i, cmd)))))).run (sS, sF)) =
      if i ∉ C then PMF.pure (.inr (.inr (.inl none)), (sS, sF))
      else match cmd with
        | .commit id b =>
          let res := sS.simHCom.stepInput i (.commit id b)
          PMF.pure (.inr (.inr (.inl res.1)),
            ({ sS with simHCom := res.2 },
              if id < cap κ then (sF.stepInput i (.commit id b)).2 else sF))
        | .openLin ids =>
          let res := sS.simHCom.stepInput i (.openLin ids)
          PMF.pure (.inr (.inr (.inl res.1)),
            ({ sS with simHCom := res.2 },
              if ids.all (· < cap κ) then (sF.stepInput i (.openLin ids)).2 else sF))
        | .queryCommit id =>
          PMF.pure (.inr (.inr (.inl (sS.simHCom.stepInput i (.queryCommit id)).1)), (sS, sF))
        | .queryOpen ids =>
          PMF.pure (.inr (.inr (.inl (sS.simHCom.stepInput i (.queryOpen ids)).1)), (sS, sF)) := by
  by_cases hi : i ∈ C
  · simp only [hi, not_true_eq_false, ↓reduceIte]
    cases cmd with
    | commit id b =>
      dsimp only
      by_cases hlt : id < cap κ
      · simp only [hlt, ↓reduceIte]
        refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
        simp only [comAndSim, comAndSimHandle, StateT.run, hi, not_true_eq_false, hlt, ↓reduceIte]
        rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_fHComAnd_party cap κ C hi _ sF)]
        rfl
      · simp only [hlt, ↓reduceIte]
        refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
        simp only [comAndSim, comAndSimHandle, StateT.run, hi, not_true_eq_false, hlt, ↓reduceIte]
        rfl
    | openLin ids =>
      dsimp only
      cases hu : ids.all (· < cap κ) with
      | true =>
        simp only [↓reduceIte]
        refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
        simp only [comAndSim, comAndSimHandle, StateT.run, hi, not_true_eq_false, hu, ↓reduceIte]
        rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_fHComAnd_party cap κ C hi _ sF)]
        rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
        simp only [comAndSim, comAndSimHandle, StateT.run, hi, not_true_eq_false, hu,
          Bool.false_eq_true, ↓reduceIte]
        rfl
    | queryCommit _ | queryOpen _ =>
      refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
      simp only [comAndSim, comAndSimHandle, StateT.run, hi, not_true_eq_false, ↓reduceIte]
      rfl
  · simp only [hi, not_false_eq_true, ↓reduceIte]
    refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
    simp only [comAndSim, comAndSimHandle, StateT.run, hi, not_false_eq_true, ↓reduceIte]
    rfl

theorem closeEval_ideal_hcomBackdoor (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (bq : HComBackdoor) (sS : ComAndSimState) (sF : HComAndState) :
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
          (.inr (.inr (.inr (.inr ⟨sender, bq⟩))))).run (sS, sF)) =
      match bq with
      | .queryCommit id =>
        let s1 := syncSlotPure C (cap κ) κ sender id sS sF
        let res := s1.simHCom.stepBackdoor ⟨sender, .queryCommit id⟩
        PMF.pure (.inr (.inr (.inr res.1)), ({ s1 with simHCom := res.2 }, sF))
      | .queryOpen ids =>
        let s1 := syncUserOpenPure C (cap κ) sender ids sS sF
        let res := s1.simHCom.stepBackdoor ⟨sender, .queryOpen ids⟩
        PMF.pure (.inr (.inr (.inr res.1)), ({ s1 with simHCom := res.2 }, sF))
      | .deliverCommit id =>
        let s1 := syncSlotPure C (cap κ) κ sender id sS sF
        let res := s1.simHCom.stepBackdoor ⟨sender, .deliverCommit id⟩
        PMF.pure (.inr (.inr (.inr res.1)),
          ({ s1 with simHCom := res.2 },
            if id < cap κ then (sF.stepBackdoor (.hcom ⟨sender, .deliverCommit id⟩)).2 else sF))
      | .deliverOpen ids =>
        let s1 := syncUserOpenPure C (cap κ) sender ids sS sF
        let res := s1.simHCom.stepBackdoor ⟨sender, .deliverOpen ids⟩
        PMF.pure (.inr (.inr (.inr res.1)),
          ({ s1 with simHCom := res.2 },
            if ids.all (· < cap κ) then (sF.stepBackdoor (.hcom ⟨sender, .deliverOpen ids⟩)).2
            else sF))
      | .abort =>
        let res := sS.simHCom.stepBackdoor ⟨sender, .abort⟩
        PMF.pure (.inr (.inr (.inr res.1)),
          ({ sS with simHCom := res.2 }, (sF.stepBackdoor (.hcom ⟨sender, .abort⟩)).2)) := by
  cases bq with
  | queryCommit id =>
    refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
    dsimp only [comAndSim, comAndSimHandle, StateT.run]
    rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_syncSlot cap κ C (cap κ) sender id sS sF)]
    rfl
  | queryOpen ids =>
    refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
    dsimp only [comAndSim, comAndSimHandle, StateT.run]
    rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_syncUserOpen cap κ C (cap κ) sender ids sS sF)]
    rfl
  | deliverCommit id =>
    dsimp only
    by_cases hlt : id < cap κ
    · simp only [hlt, ↓reduceIte]
      refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
      dsimp only [comAndSim, comAndSimHandle, StateT.run]
      rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_syncSlot cap κ C (cap κ) sender id sS sF)]
      simp only [hlt, ↓reduceIte]
      rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_fHComAnd_backdoor cap κ C _ sF)]
      rfl
    · simp only [hlt, ↓reduceIte]
      refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
      dsimp only [comAndSim, comAndSimHandle, StateT.run]
      rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_syncSlot cap κ C (cap κ) sender id sS sF)]
      simp only [hlt, ↓reduceIte]
      rfl
  | deliverOpen ids =>
    dsimp only
    cases hu : ids.all (· < cap κ) with
    | true =>
      simp only [↓reduceIte]
      refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
      dsimp only [comAndSim, comAndSimHandle, StateT.run]
      rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_syncUserOpen cap κ C (cap κ) sender ids sS sF)]
      simp only [hu, ↓reduceIte]
      rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_fHComAnd_backdoor cap κ C _ sF)]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
      dsimp only [comAndSim, comAndSimHandle, StateT.run]
      rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_syncUserOpen cap κ C (cap κ) sender ids sS sF)]
      simp only [hu, Bool.false_eq_true, ↓reduceIte]
      rfl
  | abort =>
    refine closeEval_ideal_inr_of_pure cap κ C _ sS _ sF _ _ ?_
    dsimp only [comAndSim, comAndSimHandle, StateT.run]
    rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_fHComAnd_backdoor cap κ C _ sF)]
    rfl

theorem midMachine_handle_inl_of_ne_queryAnd (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : HComAndInput) (hne : ∀ a b d, x ≠ .queryAnd a b d) :
    (midMachine cap κ C).handle (.inl (i, x)) =
      (execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle (.inl (i, x)) := by
  cases x with
  | queryAnd a b d => exact (hne a b d rfl).elim
  | commit _ _ | openLin _ | queryCommit _ | queryOpen _ | proveAnd _ _ _ => rfl

theorem midMachine_init_eval (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (midMachine cap κ C).init.eval =
      PMF.pure ({ simHCom := HCom2State.init (extCap cap κ) }, HComAndState.init (cap κ)) := by
  change (execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).init.eval = _
  simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, comAndSim, fHComAnd,
    IdealFunctionality.toProtocol, corruptRouter, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind]

private theorem runFrom_fHCom2_party (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∉ C) (x : HComInput) (s : HCom2State) :
    (corruptRouter C ((fHCom2 (extCap cap)).toProtocol κ C)).runFrom
        (liftParty (ProbOracleComp.query (spec := HCom2PartySpec) (i, x))) s =
      pure (s.stepInput i x) := by
  rw [liftParty_query]
  exact runFrom_corruptRouter_toProtocol_queryParty_pure (fHCom2 (extCap cap)) κ C hi x s _ rfl

private theorem runFrom_fHCom2_pure {α : Type} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (a : α) (s : HCom2State) :
    (corruptRouter C ((fHCom2 (extCap cap)).toProtocol κ C)).runFrom (liftParty (pure a)) s =
      pure (a, s) := by
  rw [liftParty_pure]
  rfl

private theorem runFrom_commitAuxLoop (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {p : Fin 2} (hp : p ∉ C) (c idD : ℕ) (b : Bool) (rBits : List Bool) (s : HCom2State) :
    ∀ k, (corruptRouter C ((fHCom2 (extCap cap)).toProtocol κ C)).runFrom
        (liftParty (commitAuxLoop p c κ idD b rBits k)) s =
      pure ((), { bank := Function.update s.bank p (applyCommitAux (s.bank p) c κ idD b rBits k) })
  | 0 => by
    dsimp only [commitAuxLoop, applyCommitAux]
    rw [Function.update_eq_self]
    rfl
  | k + 1 => by
    dsimp only [commitAuxLoop, applyCommitAux]
    rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_commitAuxLoop cap κ C hp c idD b rBits s k)]
    rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_fHCom2_party cap κ C hp _ _)]
    rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_fHCom2_party cap κ C hp _ _)]
    simp only [Function.update_self, Function.update_idem]
    rfl

private theorem runFrom_openAuxLoop (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {p : Fin 2} (hp : p ∉ C) (c idD idA idB : ℕ) (a : Bool) (rBits es : List Bool)
    (s : HCom2State) :
    ∀ k, (corruptRouter C ((fHCom2 (extCap cap)).toProtocol κ C)).runFrom
        (liftParty (openAuxLoop p c κ idD idA idB a rBits es k)) s =
      pure ((),
        { bank := Function.update s.bank p (applyOpenAux (s.bank p) c κ idD idA idB a rBits es k) })
  | 0 => by
    dsimp only [openAuxLoop, applyOpenAux]
    rw [Function.update_eq_self]
    rfl
  | k + 1 => by
    dsimp only [openAuxLoop, applyOpenAux]
    rw [runFrom_liftParty_bind_of_pure _ _
      (runFrom_openAuxLoop cap κ C hp c idD idA idB a rBits es s k)]
    rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_fHCom2_party cap κ C hp _ _)]
    rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_fHCom2_party cap κ C hp _ _)]
    simp only [Function.update_self, Function.update_idem]
    rfl

private theorem runFrom_checkAuxComLoop (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {v : Fin 2} (hv : v ∉ C) (c idD : ℕ) (s : HCom2State)
    (hab : (s.bank (1 - v)).aborted = false) :
    ∀ k, (corruptRouter C ((fHCom2 (extCap cap)).toProtocol κ C)).runFrom
        (liftParty (checkAuxComLoop v c κ idD k)) s =
      pure (evalCheckAuxCom (s.bank (1 - v)) c κ idD k, s)
  | 0 => rfl
  | k + 1 => by
    dsimp only [checkAuxComLoop, evalCheckAuxCom]
    rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_checkAuxComLoop cap κ C hv c idD s hab k)]
    cases hok : evalCheckAuxCom (s.bank (1 - v)) c κ idD k with
    | false =>
      simp only [Bool.not_false, Bool.false_and, ↓reduceIte]
      rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
      rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_fHCom2_party cap κ C hv _ _)]
      rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_fHCom2_party cap κ C hv _ _)]
      dsimp only [HCom2State.stepInput, HComState.stepReceiver]
      cases (s.bank (1 - v)).comDelivered (andRSlot c κ idD k) <;>
        cases (s.bank (1 - v)).comDelivered (andUSlot c κ idD k) <;>
        simp [hab] <;> rfl

private theorem runFrom_verifyAuxLoop (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {v : Fin 2} (hv : v ∉ C) (c idD idA idB : ℕ) (es : List Bool) (s : HCom2State)
    (hab : (s.bank (1 - v)).aborted = false) :
    ∀ k, (corruptRouter C ((fHCom2 (extCap cap)).toProtocol κ C)).runFrom
        (liftParty (verifyAuxLoop v c κ idD idA idB es k)) s =
      pure (evalVerifyAux (s.bank (1 - v)) c κ idD idA idB es k, s)
  | 0 => rfl
  | k + 1 => by
    dsimp only [verifyAuxLoop, evalVerifyAux]
    rw [runFrom_liftParty_bind_of_pure _ _
      (runFrom_verifyAuxLoop cap κ C hv c idD idA idB es s hab k)]
    cases hst : evalVerifyAux (s.bank (1 - v)) c κ idD idA idB es k with
    | rejected =>
      simp only [beq_self_eq_true, ↓reduceIte]
      rfl
    | waiting | accepted =>
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
      rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_fHCom2_party cap κ C hv _ _)]
      dsimp only [HCom2State.stepInput, HComState.stepReceiver]
      cases hd1 : (s.bank (1 - v)).openDelivered (andLin1 c κ idD idA k (es.getD k false)) with
      | false =>
        simp only [Bool.false_eq_true, hab, ↓reduceIte]
        rfl
      | true =>
        simp only [↓reduceIte]
        cases ho1 : (s.bank (1 - v)).opened (andLin1 c κ idD idA k (es.getD k false)) with
        | none => rfl
        | some t =>
          dsimp only [Option.map]
          rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_fHCom2_party cap κ C hv _ _)]
          dsimp only [HCom2State.stepInput, HComState.stepReceiver]
          cases hd2 : (s.bank (1 - v)).openDelivered (andLin2 c κ idD idB k (es.getD k false) t)
            with
          | false =>
            simp only [Bool.false_eq_true, hab, ↓reduceIte]
            rfl
          | true =>
            simp only [↓reduceIte]
            cases ho2 : (s.bank (1 - v)).opened (andLin2 c κ idD idB k (es.getD k false) t) with
            | none => rfl
            | some b => cases b <;> rfl

private theorem decode_andSlot {c κ idD r off : ℕ} (hr : r < κ) (hoff : off < 2) :
    ((andRSlot c κ idD r + off - c) / 2) / κ = idD ∧
    ((andRSlot c κ idD r + off - c) / 2) % κ = r ∧
    (andRSlot c κ idD r + off - c) % 2 = off := by
  have hκ : 0 < κ := Nat.zero_lt_of_lt hr
  have h1 : (andRSlot c κ idD r + off - c) / 2 = idD * κ + r := by
    unfold andRSlot
    omega
  have h2 : (andRSlot c κ idD r + off - c) % 2 = off := by
    unfold andRSlot
    omega
  rw [h1, Nat.mul_comm idD κ, Nat.mul_add_div hκ, Nat.div_eq_of_lt hr, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  exact ⟨rfl, rfl, h2⟩

theorem decode_andRSlot {c κ idD r : ℕ} (hr : r < κ) :
    ((andRSlot c κ idD r - c) / 2) / κ = idD ∧
    ((andRSlot c κ idD r - c) / 2) % κ = r ∧
    (andRSlot c κ idD r - c) % 2 = 0 :=
  decode_andSlot (off := 0) hr (by omega)

theorem decode_andUSlot {c κ idD r : ℕ} (hr : r < κ) :
    ((andUSlot c κ idD r - c) / 2) / κ = idD ∧
    ((andUSlot c κ idD r - c) / 2) % κ = r ∧
    (andUSlot c κ idD r - c) % 2 = 1 :=
  decode_andSlot (off := 1) hr (by omega)

theorem applyCommitAux_fields (bank : HComState) (c κ idD : ℕ) (b : Bool) (rBits : List Bool) :
    ∀ k,
      (applyCommitAux bank c κ idD b rBits k).cap = bank.cap ∧
      (applyCommitAux bank c κ idD b rBits k).comDelivered = bank.comDelivered ∧
      (applyCommitAux bank c κ idD b rBits k).opened = bank.opened ∧
      (applyCommitAux bank c κ idD b rBits k).openDelivered = bank.openDelivered ∧
      (applyCommitAux bank c κ idD b rBits k).aborted = bank.aborted
  | 0 => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := applyCommitAux_fields bank c κ idD b rBits k
    dsimp only [applyCommitAux, HComState.stepSender]
    split_ifs <;> exact ⟨h1, h2, h3, h4, h5⟩

theorem applyCommitAux_bits (bank : HComState) (c κ idD : ℕ) (b : Bool)
    (rVec : Fin κ → Bool) (hcap : bank.cap = c + 2 * κ * c) (hD : idD < c)
    (hnone : ∀ r < κ, bank.bits (andRSlot c κ idD r) = none ∧
      bank.bits (andUSlot c κ idD r) = none) :
    ∀ k, k ≤ κ →
      (∀ r : Fin κ, r.val < k →
        (applyCommitAux bank c κ idD b (List.ofFn rVec) k).bits (andRSlot c κ idD r.val) =
          some (rVec r) ∧
        (applyCommitAux bank c κ idD b (List.ofFn rVec) k).bits (andUSlot c κ idD r.val) =
          some (rVec r && b)) ∧
      (∀ id, (∀ r < k, id ≠ andRSlot c κ idD r ∧ id ≠ andUSlot c κ idD r) →
        (applyCommitAux bank c κ idD b (List.ofFn rVec) k).bits id = bank.bits id)
  | 0, _ => ⟨fun _ hr => (Nat.not_lt_zero _ hr).elim, fun _ _ => rfl⟩
  | k + 1, hk => by
    have hlt : k < κ := Nat.lt_of_succ_le hk
    obtain ⟨haux, hother⟩ :=
      applyCommitAux_bits bank c κ idD b rVec hcap hD hnone k (Nat.le_of_succ_le hk)
    have hcapk : (applyCommitAux bank c κ idD b (List.ofFn rVec) k).cap = c + 2 * κ * c :=
      (applyCommitAux_fields bank c κ idD b (List.ofFn rVec) k).1.trans hcap
    have hRnone :
        (applyCommitAux bank c κ idD b (List.ofFn rVec) k).bits (andRSlot c κ idD k) = none :=
      (hother _ fun r hr =>
        ⟨fun h => Nat.ne_of_gt hr (andRSlot_inj hlt (Nat.lt_trans hr hlt) h).2,
         andRSlot_ne_andUSlot c κ idD k idD r⟩).trans (hnone k hlt).1
    have hUnone :
        (applyCommitAux bank c κ idD b (List.ofFn rVec) k).bits (andUSlot c κ idD k) = none :=
      (hother _ fun r hr =>
        ⟨fun h => andRSlot_ne_andUSlot c κ idD r idD k h.symm,
         fun h => Nat.ne_of_gt hr (andUSlot_inj hlt (Nat.lt_trans hr hlt) h).2⟩).trans
        (hnone k hlt).2
    have hget : (List.ofFn rVec).getD k false = rVec ⟨k, hlt⟩ := by
      simp [List.getD_eq_getElem?_getD, hlt]
    have hneRU : andUSlot c κ idD k ≠ andRSlot c κ idD k :=
      Ne.symm (andRSlot_ne_andUSlot c κ idD k idD k)
    dsimp only [applyCommitAux, HComState.stepSender]
    simp only [hcapk, andRSlot_lt hD hlt, andUSlot_lt hD hlt, hRnone, hUnone,
      Function.update_of_ne hneRU, hget, Option.isNone_none, decide_true, Bool.and_self, ↓reduceIte]
    refine ⟨fun r hr => ?_, fun id hid => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr' | heq
      · have hneR : andRSlot c κ idD r.val ≠ andRSlot c κ idD k := fun h =>
          Nat.ne_of_lt hr' (andRSlot_inj r.isLt hlt h).2
        have hneU : andUSlot c κ idD r.val ≠ andUSlot c κ idD k := fun h =>
          Nat.ne_of_lt hr' (andUSlot_inj r.isLt hlt h).2
        update_simp [andRSlot_ne_andUSlot] using haux r hr'
      · have hfin : r = ⟨k, hlt⟩ := Fin.ext heq
        subst hfin
        update_simp [andRSlot_ne_andUSlot]
        exact ⟨rfl, rfl⟩
    · update_simp [(hid k (Nat.lt_succ_self k)).2, (hid k (Nat.lt_succ_self k)).1]
      exact hother id fun r hr => hid r (Nat.lt_succ_of_lt hr)

theorem applyOpenAux_spec (bank : HComState) (bS : HComState) (c κ idD idA idB : ℕ)
    (a b : Bool) (rVec : Fin κ → Bool) (es : List Bool)
    (ha : bank.bits idA = some a) (hb : bank.bits idB = some b) (hd : bank.bits idD = some (a && b))
    (haux : ∀ r : Fin κ, bank.bits (andRSlot c κ idD r.val) = some (rVec r) ∧
      bank.bits (andUSlot c κ idD r.val) = some (rVec r && b))
    (hopen : ∀ ids, bank.opened ids = if ids.all (· < c) then bank.opened ids else bS.opened ids) :
    let tVec : Fin κ → Bool := fun r => rVec r ^^ (es.getD r.val false && a)
    ∀ k, k ≤ κ →
      (applyOpenAux bank c κ idD idA idB a (List.ofFn rVec) es k).cap = bank.cap ∧
      (applyOpenAux bank c κ idD idA idB a (List.ofFn rVec) es k).bits = bank.bits ∧
      (applyOpenAux bank c κ idD idA idB a (List.ofFn rVec) es k).comDelivered = bank.comDelivered ∧
      (applyOpenAux bank c κ idD idA idB a (List.ofFn rVec) es k).openDelivered =
        bank.openDelivered ∧
      (applyOpenAux bank c κ idD idA idB a (List.ofFn rVec) es k).aborted = bank.aborted ∧
      ∀ ids, (applyOpenAux bank c κ idD idA idB a (List.ofFn rVec) es k).opened ids =
        if ids.all (· < c) then bank.opened ids
        else (recordAuxOpen bS c κ idD idA idB es (List.ofFn tVec) k).opened ids
  | 0, _ => ⟨rfl, rfl, rfl, rfl, rfl, hopen⟩
  | k + 1, hk => by
    have hlt : k < κ := Nat.lt_of_succ_le hk
    obtain ⟨h1, h2, h3, h4, h5, hop⟩ :=
      applyOpenAux_spec bank bS c κ idD idA idB a b rVec es ha hb hd haux hopen k
        (Nat.le_of_succ_le hk)
    dsimp only [applyOpenAux, HComState.stepSender, recordAuxOpen]
    have hgetR : (List.ofFn rVec).getD k false = rVec ⟨k, hlt⟩ := by
      simp [List.getD_eq_getElem?_getD, hlt]
    have hgetT :
        (List.ofFn (fun r : Fin κ => rVec r ^^ (es.getD r.val false && a))).getD k false =
          (rVec ⟨k, hlt⟩ ^^ (es.getD k false && a)) := by
      simp [List.getD_eq_getElem?_getD, hlt]
    have hall1 : (applyOpenAux bank c κ idD idA idB a (List.ofFn rVec) es k).allCommitted
        (andLin1 c κ idD idA k (es.getD k false)) = true := by
      rw [HComState.allCommitted, h2]
      cases es.getD k false <;> simp [andLin1, (haux ⟨k, hlt⟩).1, ha]
    have hall2 : (applyOpenAux bank c κ idD idA idB a (List.ofFn rVec) es k).allCommitted
        (andLin2 c κ idD idB k (es.getD k false) (rVec ⟨k, hlt⟩ ^^ (es.getD k false && a))) =
        true := by
      rw [HComState.allCommitted, h2]
      cases es.getD k false <;>
        cases (rVec ⟨k, hlt⟩ ^^ (es.getD k false && a)) <;>
        simp [andLin2, (haux ⟨k, hlt⟩).2, hd, hb]
    have hxor1 :
        xorBits (applyOpenAux bank c κ idD idA idB a (List.ofFn rVec) es k).bits
          (andLin1 c κ idD idA k (es.getD k false)) =
          (rVec ⟨k, hlt⟩ ^^ (es.getD k false && a)) := by
      rw [h2, xorBits_andLin1 (haux ⟨k, hlt⟩).1 ha]
    have hxor2 :
        xorBits (applyOpenAux bank c κ idD idA idB a (List.ofFn rVec) es k).bits
          (andLin2 c κ idD idB k (es.getD k false) (rVec ⟨k, hlt⟩ ^^ (es.getD k false && a))) =
          false := by
      rw [h2, xorBits_andLin2 (haux ⟨k, hlt⟩).2 hd hb, andCheck_complete]
    simp only [hgetR, hgetT, hall1, ↓reduceIte, hxor1]
    have hall2' : HComState.allCommitted
        { applyOpenAux bank c κ idD idA idB a (List.ofFn rVec) es k with
          opened := Function.update
            (applyOpenAux bank c κ idD idA idB a (List.ofFn rVec) es k).opened
            (andLin1 c κ idD idA k (es.getD k false))
            (some (rVec ⟨k, hlt⟩ ^^ (es.getD k false && a))) }
        (andLin2 c κ idD idB k (es.getD k false) (rVec ⟨k, hlt⟩ ^^ (es.getD k false && a))) =
        true := hall2
    simp only [hall2', ↓reduceIte, hxor2]
    refine ⟨h1, h2, h3, h4, h5, fun ids => ?_⟩
    by_cases eq2 :
        ids = andLin2 c κ idD idB k (es.getD k false) (rVec ⟨k, hlt⟩ ^^ (es.getD k false && a))
    · subst eq2
      simp [andLin2_not_user]
    · by_cases eq1 : ids = andLin1 c κ idD idA k (es.getD k false)
      · subst eq1
        update_simp
        simp [andLin1_not_user]
      · update_simp using hop ids

theorem closeEval_comAndProtocol_subNet (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 HComInput HCom2Backdoor) (st : ComAndHybridState × HCom2State) :
    Machine.closeEval
        (((corruptRouter C (comAndProtocol cap κ C)).handle (.inr (.inr (.inr subQ)))).run st) =
      let res := routedPure C HCom2State.stepInput HCom2State.stepBackdoor subQ st.2
      PMF.pure (.inr (.inr res.1), (st.1, res.2)) :=
  closeEval_corruptRouter_compose_subNet_routedPure (comAndHybrid cap) (fHCom2 (extCap cap)) κ C
    HCom2State.stepInput HCom2State.stepBackdoor (fun _ _ _ => rfl) (fun _ _ => rfl) subQ
    st.1 st.2

/-! ### Single-step real protocol handler equations -/

private theorem closeEval_real_party_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : HComAndInput)
    {sρ : ComAndHybridState} {sσ : HCom2State}
    {r : Option HComAndOutput} {st' : ComAndHybridState × HCom2State}
    (hrun : (corruptRouter C ((fHCom2 (extCap cap)).toProtocol κ C)).runFrom
        (liftParty (((comAndHybrid cap κ C).handle (.inl (i, x))).run sρ)) sσ =
      pure ((r, st'.1), st'.2)) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, x))).run (sρ, sσ)) =
      PMF.pure (r, st') := by
  erw [corruptRouter_handle_inl_of_notMem C _ hi, Machine.closeEval_comp_handle,
    hybridWrap_handle_inl, hrun]
  uc_norm

private theorem closeEval_real_hybridNet_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (nq : ComAndNetQ) {sρ : ComAndHybridState} {sσ : HCom2State}
    {r : ComAndNetR} {st' : ComAndHybridState × HCom2State}
    (hrun : (corruptRouter C ((fHCom2 (extCap cap)).toProtocol κ C)).runFrom
        (liftParty (((comAndHybrid cap κ C).handle (.inr nq)).run sρ)) sσ =
      pure ((r, st'.1), st'.2)) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle (.inr (.inr (.inl nq)))).run (sρ, sσ)) =
      PMF.pure (.inr (.inl r), st') :=
  closeEval_corruptRouter_compose_hybridNet_pure (comAndHybrid cap)
    (fHCom2 (extCap cap)).toProtocol κ C nq sρ st'.1 sσ st'.2 r hrun

theorem realMachine_init_eval (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C (comAndProtocol cap κ C)).init.eval =
      PMF.pure (({} : ComAndHybridState), HCom2State.init (extCap cap κ)) := by
  simp only [corruptRouter, comAndProtocol, compose, Machine.comp, comAndHybrid, fHCom2,
    IdealFunctionality.toProtocol, hybridWrap, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind]

theorem closeEval_real_commit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (id : ℕ) (b : Bool) (sρ : ComAndHybridState) (sσ : HCom2State) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, .commit id b))).run (sρ, sσ)) =
      if id < cap κ && (sρ.proverBits i id).isNone then
        PMF.pure (none, (sρ.setBit i id b, (sσ.stepInput i (.commit id b)).2))
      else PMF.pure (none, (sρ, sσ)) := by
  cases hc : (decide (id < cap κ) && (sρ.proverBits i id).isNone) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine closeEval_real_party_pure hi _ ?_
    simp only [comAndHybrid, comAndHybridHandle, StateT.run, hi, hc, Bool.false_eq_true, ↓reduceIte,
      runFrom_fHCom2_pure]
    rfl
  | true =>
    simp only [↓reduceIte]
    refine closeEval_real_party_pure hi _ ?_
    dsimp only [comAndHybrid, comAndHybridHandle, StateT.run]
    simp only [hi, hc, ↓reduceIte]
    rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_fHCom2_party cap κ C hi _ _),
      runFrom_fHCom2_pure]
    rfl

theorem closeEval_real_openLin {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (ids : List ℕ) (sρ : ComAndHybridState) (sσ : HCom2State) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, .openLin ids))).run (sρ, sσ)) =
      if ids.all (· < cap κ) then
        PMF.pure (none, (sρ, (sσ.stepInput i (.openLin ids)).2))
      else PMF.pure (none, (sρ, sσ)) := by
  cases hu : ids.all (· < cap κ) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine closeEval_real_party_pure hi _ ?_
    simp only [comAndHybrid, comAndHybridHandle, StateT.run, hi, hu, Bool.false_eq_true, ↓reduceIte,
      runFrom_fHCom2_pure]
    rfl
  | true =>
    simp only [↓reduceIte]
    refine closeEval_real_party_pure hi _ ?_
    dsimp only [comAndHybrid, comAndHybridHandle, StateT.run]
    simp only [hi, hu, ↓reduceIte]
    rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_fHCom2_party cap κ C hi _ _),
      runFrom_fHCom2_pure]
    rfl

theorem closeEval_real_queryCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (id : ℕ) (sρ : ComAndHybridState) (sσ : HCom2State) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, .queryCommit id))).run
        (sρ, sσ)) =
      let q := HComInput.queryCommit (if id < cap κ then id else extCap cap κ)
      PMF.pure ((sσ.stepInput i q).1.map HComOutput.toAnd, (sρ, (sσ.stepInput i q).2)) := by
  refine closeEval_real_party_pure hi _ ?_
  dsimp only [comAndHybrid, comAndHybridHandle, StateT.run]
  simp only [hi, ↓reduceIte]
  rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_fHCom2_party cap κ C hi _ _), runFrom_fHCom2_pure]
  rfl

theorem closeEval_real_queryOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (ids : List ℕ) (sρ : ComAndHybridState) (sσ : HCom2State) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, .queryOpen ids))).run
        (sρ, sσ)) =
      let q := if ids.all (· < cap κ) then HComInput.queryOpen ids
        else .queryCommit (extCap cap κ)
      PMF.pure ((sσ.stepInput i q).1.map HComOutput.toAnd, (sρ, (sσ.stepInput i q).2)) := by
  refine closeEval_real_party_pure hi _ ?_
  dsimp only [comAndHybrid, comAndHybridHandle, StateT.run]
  simp only [hi, ↓reduceIte]
  cases hu : ids.all (· < cap κ) <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_fHCom2_party cap κ C hi _ _),
      runFrom_fHCom2_pure] <;> rfl

theorem closeEval_real_queryAnd {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (idA idB idD : ℕ) (sρ : ComAndHybridState) (sσ : HCom2State) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, .queryAnd idA idB idD))).run
        (sρ, sσ)) =
      let sentinelOut := (sσ.stepInput i (.queryCommit (extCap cap κ))).1.map HComOutput.toAnd
      match sρ.verifierProof (1 - i) idD with
      | .verified idA' idB' =>
        if idA' = idA && idB' = idB then
          PMF.pure (some (.andVerified (1 - i) idA idB idD), (sρ, sσ))
        else PMF.pure (sentinelOut, (sρ, sσ))
      | .aborted => PMF.pure (some .aborted, (sρ, sσ))
      | .idle | .challenged _ _ _ => PMF.pure (sentinelOut, (sρ, sσ)) := by
  cases hv : sρ.verifierProof (1 - i) idD with
  | verified idA' idB' =>
    dsimp only
    cases heq : (decide (idA' = idA) && decide (idB' = idB)) with
    | true =>
      simp only [↓reduceIte]
      refine closeEval_real_party_pure hi _ ?_
      simp only [comAndHybrid, comAndHybridHandle, StateT.run, hi, hv, heq, ↓reduceIte,
        runFrom_fHCom2_pure]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine closeEval_real_party_pure hi _ ?_
      dsimp only [comAndHybrid, comAndHybridHandle, StateT.run]
      simp only [hi, hv, heq, Bool.false_eq_true, ↓reduceIte]
      rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_fHCom2_party cap κ C hi _ _),
        runFrom_fHCom2_pure]
      rfl
  | aborted =>
    refine closeEval_real_party_pure hi _ ?_
    simp only [comAndHybrid, comAndHybridHandle, StateT.run, hi, hv, ↓reduceIte,
      runFrom_fHCom2_pure]
    rfl
  | idle | challenged _ _ _ =>
    refine closeEval_real_party_pure hi _ ?_
    dsimp only [comAndHybrid, comAndHybridHandle, StateT.run]
    simp only [hi, hv, ↓reduceIte]
    rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_fHCom2_party cap κ C hi _ _),
      runFrom_fHCom2_pure]
    rfl

theorem closeEval_real_proveAnd_go {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) {idA idB idD : ℕ} {a b : Bool}
    {sρ : ComAndHybridState} {sσ : HCom2State}
    (hidle : sρ.proverProof i idD = .idle)
    (ha : sρ.proverBits i idA = some a) (hb : sρ.proverBits i idB = some b)
    (hd : sρ.proverBits i idD = some (a && b)) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, .proveAnd idA idB idD))).run
        (sρ, sσ)) =
      (PMF.uniformOfFintype (Fin κ → Bool)).map fun rVec =>
        (none,
          (sρ.setProver i idD (.committed idA idB (List.ofFn rVec)),
           { bank := Function.update sσ.bank i
               (applyCommitAux (sσ.bank i) (cap κ) κ idD b (List.ofFn rVec) κ) })) := by
  erw [corruptRouter_handle_inl_of_notMem C _ hi, Machine.closeEval_comp_handle,
    hybridWrap_handle_inl]
  dsimp only [comAndHybrid, comAndHybridHandle, StateT.run]
  simp only [hi, hidle, ha, hb, hd, ↓reduceIte]
  erw [closeEval_runFrom_liftParty_sample_bind]
  rw [eval_sampleBits, PMF.bind_map, PMF.map_bind]
  simp only [PMF.map]
  refine congrArg _ (_root_.funext fun rVec => ?_)
  dsimp only [Function.comp_apply]
  erw [runFrom_liftParty_bind_of_pure _ _
    (runFrom_commitAuxLoop cap κ C hi (cap κ) idD b (List.ofFn rVec) sσ κ)]
  erw [runFrom_fHCom2_pure, Machine.closeEval_pure, PMF.pure_bind]
  rfl

theorem closeEval_real_proveAnd_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) {idA idB idD : ℕ}
    {sρ : ComAndHybridState} {sσ : HCom2State}
    (hno : ¬ (sρ.proverProof i idD = .idle ∧ bitsAndHolds (sρ.proverBits i) idA idB idD = true)) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, .proveAnd idA idB idD))).run
        (sρ, sσ)) =
      PMF.pure (none, (sρ, sσ)) := by
  refine closeEval_real_party_pure hi _ ?_
  dsimp only [comAndHybrid, comAndHybridHandle, StateT.run]
  simp only [hi, ↓reduceIte]
  by_cases hidle : sρ.proverProof i idD = .idle
  · simp only [hidle, ↓reduceIte]
    have hnh : bitsAndHolds (sρ.proverBits i) idA idB idD = false := by
      cases hh : bitsAndHolds (sρ.proverBits i) idA idB idD with
      | false => rfl
      | true => exact (hno ⟨hidle, hh⟩).elim
    dsimp only [bitsAndHolds] at hnh
    cases ha : sρ.proverBits i idA <;> rw [ha] at hnh <;> try rfl
    cases hb : sρ.proverBits i idB <;> rw [hb] at hnh <;> try rfl
    cases hd : sρ.proverBits i idD <;> rw [hd] at hnh <;> try rfl
    simp only [decide_eq_false_iff_not] at hnh
    simp only [hnh, ↓reduceIte, runFrom_fHCom2_pure]
    rfl
  · simp only [hidle, ↓reduceIte, runFrom_fHCom2_pure]
    rfl

theorem closeEval_real_readProof {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (sender : Fin 2) (idD : ℕ) (sρ : ComAndHybridState) (sσ : HCom2State) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle
        (.inr (.inr (.inl (.readProof sender idD))))).run (sρ, sσ)) =
      PMF.pure (.inr (.inl (.proofAnn
        (if sender ∈ C then none else (sρ.proverProof sender idD).ann?))), (sρ, sσ)) := by
  refine closeEval_real_hybridNet_pure _ ?_
  dsimp only [comAndHybrid, comAndHybridHandle, StateT.run]
  by_cases hm : sender ∈ C <;> simp only [hm, ↓reduceIte, runFrom_fHCom2_pure] <;> rfl

theorem closeEval_real_sendChallenge {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (sender : Fin 2) (idA idB idD : ℕ) (sρ : ComAndHybridState) (sσ : HCom2State)
    (hsent : (HComState.stepReceiver (.queryCommit (extCap cap κ)) (sσ.bank sender)).1 =
      if (sσ.bank sender).aborted then some .aborted else none) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle
        (.inr (.inr (.inl (.sendChallenge sender idA idB idD))))).run (sρ, sσ)) =
      if (1 - sender) ∈ C then PMF.pure (.inr (.inl (.challenge none)), (sρ, sσ))
      else match sρ.verifierProof sender idD with
        | .challenged idA' idB' es =>
          if idA' = idA && idB' = idB then PMF.pure (.inr (.inl (.challenge (some es))), (sρ, sσ))
          else PMF.pure (.inr (.inl (.challenge none)), (sρ, sσ))
        | .verified _ _ | .aborted => PMF.pure (.inr (.inl (.challenge none)), (sρ, sσ))
        | .idle =>
          let authOk := if sender ∈ C then true
            else (sρ.proverProof sender idD).ann? == some (idA, idB)
          let b := sσ.bank sender
          if idA < cap κ && idB < cap κ && idD < cap κ && authOk && !b.aborted &&
              b.comDelivered idA && b.comDelivered idB && b.comDelivered idD &&
              evalCheckAuxCom b (cap κ) κ idD κ then
            (sampleBits κ).eval.map fun es =>
              (.inr (.inl (.challenge (some es))),
                (sρ.setVerifier sender idD (.challenged idA idB es), sσ))
          else PMF.pure (.inr (.inl (.challenge none)), (sρ, sσ)) := by
  by_cases hv : (1 - sender) ∈ C
  · simp only [hv, ↓reduceIte]
    exact closeEval_real_hybridNet_pure _ (by
      simp only [comAndHybrid, comAndHybridHandle, StateT.run, hv, ↓reduceIte, runFrom_fHCom2_pure]
      rfl)
  · simp only [hv, ↓reduceIte]
    cases hvs : sρ.verifierProof sender idD with
    | verified _ _ | aborted =>
      exact closeEval_real_hybridNet_pure _ (by
        simp only [comAndHybrid, comAndHybridHandle, StateT.run, hv, hvs, ↓reduceIte,
          runFrom_fHCom2_pure]
        rfl)
    | challenged a' b' es =>
      dsimp only
      split_ifs with heq <;>
        exact closeEval_real_hybridNet_pure _ (by
          simp only [comAndHybrid, comAndHybridHandle, StateT.run, hv, hvs, heq, ↓reduceIte,
            runFrom_fHCom2_pure]
          rfl)
    | idle =>
      dsimp only
      have hsub : 1 - (1 - sender) = sender := sub_sub_cancel (1 : Fin 2) sender
      let authOk := if sender ∈ C then true
        else (sρ.proverProof sender idD).ann? == some (idA, idB)
      cases hpre : (decide (idA < cap κ) && decide (idB < cap κ) && decide (idD < cap κ) &&
          authOk) with
      | false =>
        conv_rhs => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact closeEval_real_hybridNet_pure _ (by
          simp only [comAndHybrid, comAndHybridHandle, StateT.run, hv, hvs, authOk, hpre,
            Bool.false_eq_true, ↓reduceIte, runFrom_fHCom2_pure]
          rfl)
      | true =>
        cases hab : (sσ.bank sender).aborted with
        | true =>
          conv_rhs => simp only [Bool.not_true, Bool.and_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
          refine closeEval_real_hybridNet_pure _ ?_
          dsimp only [comAndHybrid, comAndHybridHandle, StateT.run]
          simp only [hv, hvs, authOk, hpre, ↓reduceIte]
          rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_fHCom2_party cap κ C hv _ _)]
          dsimp only [HCom2State.stepInput]
          rw [hsub, hsent, hab]
          simp only [↓reduceIte, beq_self_eq_true, runFrom_fHCom2_pure]
          rfl
        | false =>
          have hite : ∀ b : Bool, ∀ id : ℕ,
              ((if b = true then some (HComOutput.committed id) else none) ==
                some (HComOutput.committed id)) = b := fun b id => by cases b <;> simp
          erw [closeEval_corruptRouter_compose_hybridNet]
          dsimp only [comAndHybrid, comAndHybridHandle, StateT.run]
          simp only [hv, hvs, authOk, hpre, ↓reduceIte]
          rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_fHCom2_party cap κ C hv _ _)]
          dsimp only [HCom2State.stepInput]
          rw [hsub, hsent, hab]
          simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq]
          rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_fHCom2_party cap κ C hv _ _),
            runFrom_liftParty_bind_of_pure _ _ (runFrom_fHCom2_party cap κ C hv _ _),
            runFrom_liftParty_bind_of_pure _ _ (runFrom_fHCom2_party cap κ C hv _ _),
            runFrom_liftParty_bind_of_pure _ _
              (runFrom_checkAuxComLoop cap κ C hv (cap κ) idD sσ (by rwa [hsub]) κ)]
          dsimp only [HCom2State.stepInput, HComState.stepReceiver]
          simp only [hsub, hab, Bool.false_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte, hite]
          cases hc : ((sσ.bank sender).comDelivered idA && (sσ.bank sender).comDelivered idB &&
              (sσ.bank sender).comDelivered idD &&
              evalCheckAuxCom (sσ.bank sender) (cap κ) κ idD κ) with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, runFrom_fHCom2_pure]
            uc_norm
          | true =>
            simp only [↓reduceIte]
            erw [closeEval_runFrom_liftParty_sample_bind]
            rw [PMF.map_bind]
            simp only [PMF.map]
            refine congrArg _ (_root_.funext fun es => ?_)
            rw [runFrom_fHCom2_pure]
            uc_norm

theorem closeEval_real_deliverChallenge {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (sender : Fin 2) (idD : ℕ) (es : List Bool) (sρ : ComAndHybridState) (sσ : HCom2State) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle
        (.inr (.inr (.inl (.deliverChallenge sender idD es))))).run (sρ, sσ)) =
      if sender ∈ C then PMF.pure (.inr (.inl .ack), (sρ, sσ))
      else match sρ.proverProof sender idD with
        | .committed idA idB rBits =>
          if es.length = κ then
            let a := (sρ.proverBits sender idA).getD false
            PMF.pure (.inr (.inl .ack),
              (sρ.setProver sender idD (.responded idA idB),
               { bank := Function.update sσ.bank sender
                   (applyOpenAux (sσ.bank sender) (cap κ) κ idD idA idB a rBits es κ) }))
          else PMF.pure (.inr (.inl .ack), (sρ, sσ))
        | .idle | .responded _ _ => PMF.pure (.inr (.inl .ack), (sρ, sσ)) := by
  by_cases hm : sender ∈ C
  · simp only [hm, ↓reduceIte]
    exact closeEval_real_hybridNet_pure _ (by
      simp only [comAndHybrid, comAndHybridHandle, StateT.run, hm, ↓reduceIte, runFrom_fHCom2_pure]
      rfl)
  · simp only [hm, ↓reduceIte]
    cases hp : sρ.proverProof sender idD with
    | idle | responded _ _ =>
      exact closeEval_real_hybridNet_pure _ (by
        simp only [comAndHybrid, comAndHybridHandle, StateT.run, hm, hp, ↓reduceIte,
          runFrom_fHCom2_pure]
        rfl)
    | committed idA idB rBits =>
      by_cases hlen : es.length = κ
      · simp only [hlen, ↓reduceIte]
        refine closeEval_real_hybridNet_pure _ ?_
        dsimp only [comAndHybrid, comAndHybridHandle, StateT.run]
        simp only [hm, hp, hlen, ↓reduceIte]
        rw [runFrom_liftParty_bind_of_pure _ _
          (runFrom_openAuxLoop cap κ C hm (cap κ) idD idA idB _ rBits es sσ κ),
          runFrom_fHCom2_pure]
      · simp only [hlen, ↓reduceIte]
        exact closeEval_real_hybridNet_pure _ (by
          simp only [comAndHybrid, comAndHybridHandle, StateT.run, hm, hp, hlen, ↓reduceIte,
            runFrom_fHCom2_pure]
          rfl)

theorem closeEval_real_finishVerify {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (sender : Fin 2) (idD : ℕ) (sρ : ComAndHybridState) (sσ : HCom2State)
    (hsent : (HComState.stepReceiver (.queryCommit (extCap cap κ)) (sσ.bank sender)).1 =
      if (sσ.bank sender).aborted then some .aborted else none) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle
        (.inr (.inr (.inl (.finishVerify sender idD))))).run (sρ, sσ)) =
      if (1 - sender) ∈ C then PMF.pure (.inr (.inl .ack), (sρ, sσ))
      else match sρ.verifierProof sender idD with
        | .challenged idA idB es =>
          if (sσ.bank sender).aborted then PMF.pure (.inr (.inl .ack), (sρ, sσ))
          else PMF.pure (.inr (.inl .ack),
            (match evalVerifyAux (sσ.bank sender) (cap κ) κ idD idA idB es κ with
              | .accepted => sρ.setVerifier sender idD (.verified idA idB)
              | .rejected => sρ.setVerifier sender idD .aborted
              | .waiting => sρ, sσ))
        | .idle | .verified _ _ | .aborted => PMF.pure (.inr (.inl .ack), (sρ, sσ)) := by
  by_cases hv : (1 - sender) ∈ C
  · simp only [hv, ↓reduceIte]
    exact closeEval_real_hybridNet_pure _ (by
      simp only [comAndHybrid, comAndHybridHandle, StateT.run, hv, ↓reduceIte, runFrom_fHCom2_pure]
      rfl)
  · simp only [hv, ↓reduceIte]
    cases hvs : sρ.verifierProof sender idD with
    | idle | verified _ _ | aborted =>
      exact closeEval_real_hybridNet_pure _ (by
        simp only [comAndHybrid, comAndHybridHandle, StateT.run, hv, hvs, ↓reduceIte,
          runFrom_fHCom2_pure]
        rfl)
    | challenged idA idB es =>
      have hsub : 1 - (1 - sender) = sender := sub_sub_cancel (1 : Fin 2) sender
      cases hab : (sσ.bank sender).aborted with
      | true =>
        simp only [↓reduceIte]
        refine closeEval_real_hybridNet_pure _ ?_
        dsimp only [comAndHybrid, comAndHybridHandle, StateT.run]
        simp only [hv, hvs, ↓reduceIte]
        rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_fHCom2_party cap κ C hv _ _)]
        dsimp only [HCom2State.stepInput]
        rw [hsub, hsent, hab]
        simp only [↓reduceIte, beq_self_eq_true, runFrom_fHCom2_pure]
        rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine closeEval_real_hybridNet_pure _ ?_
        dsimp only [comAndHybrid, comAndHybridHandle, StateT.run]
        simp only [hv, hvs, ↓reduceIte]
        rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_fHCom2_party cap κ C hv _ _)]
        dsimp only [HCom2State.stepInput]
        rw [hsub, hsent, hab]
        simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq]
        rw [runFrom_liftParty_bind_of_pure _ _
          (runFrom_verifyAuxLoop cap κ C hv (cap κ) idD idA idB es sσ (by rwa [hsub]) κ), hsub]
        cases evalVerifyAux (sσ.bank sender) (cap κ) κ idD idA idB es κ <;>
          simp only [runFrom_fHCom2_pure] <;> rfl

/-! ### Honest-run completeness -/

/-- Deliver auxiliary commitments `andRSlot c κ idD r` and `andUSlot c κ idD r` for `0 ≤ r < k`. -/
private def deliverAuxComEnv (sender : Fin 2) (c κ idD : ℕ) :
    ℕ → ProbOracleComp ComAndExecSpec Unit
  | 0 => pure ()
  | k + 1 => do
    deliverAuxComEnv sender c κ idD k
    let _ ← ProbOracleComp.query (spec := ComAndExecSpec)
      (.inr (.inr (.inr (.inr ⟨sender, .deliverCommit (andRSlot c κ idD k)⟩))))
    let _ ← ProbOracleComp.query (spec := ComAndExecSpec)
      (.inr (.inr (.inr (.inr ⟨sender, .deliverCommit (andUSlot c κ idD k)⟩))))
    pure ()

/-- Query `andLin1` opening `t_r` and deliver both `andLin1` and `andLin2` openings for
`0 ≤ r < k`. -/
private def deliverAuxOpenEnv (sender : Fin 2) (c κ idD idA idB : ℕ) (es : List Bool) :
    ℕ → ProbOracleComp ComAndExecSpec Unit
  | 0 => pure ()
  | k + 1 => do
    deliverAuxOpenEnv sender c κ idD idA idB es k
    let e := es.getD k false
    let l1 := andLin1 c κ idD idA k e
    let q1 ← ProbOracleComp.query (spec := ComAndExecSpec)
      (.inr (.inr (.inr (.inr ⟨sender, .queryOpen l1⟩))))
    let t := match q1 with
      | .inr (.inr (.inr (some (.openedLin _ v)))) => v
      | _ => false
    let _ ← ProbOracleComp.query (spec := ComAndExecSpec)
      (.inr (.inr (.inr (.inr ⟨sender, .deliverOpen l1⟩))))
    let _ ← ProbOracleComp.query (spec := ComAndExecSpec)
      (.inr (.inr (.inr (.inr ⟨sender, .deliverOpen (andLin2 c κ idD idB k e t)⟩))))
    pure ()

/-- Explicit honest-delivery completeness environment exercising a complete committed-AND proof by
`sender` for `d = a && b` on distinct slots `(idA, idB, idD)`, returning `true` iff verifier
`1 - sender` outputs `some (.andVerified sender idA idB idD)`. -/
def comAndHonestEnv (cap : ℕ → ℕ) (sender : Fin 2) (idA idB idD : ℕ) (a b : Bool) :
    Environment 2 HComAndInput HComAndOutput
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (RoutedNetR HComAndOutput ComAndFullNetR) :=
  fun κ _ => do
    let q := ProbOracleComp.query (spec := ComAndExecSpec)
    let _ ← q (.inl (sender, .commit idA a))
    let _ ← q (.inl (sender, .commit idB b))
    let _ ← q (.inl (sender, .commit idD (a && b)))
    let _ ← q (.inl (sender, .proveAnd idA idB idD))
    let _ ← q (.inr (.inr (.inl (.readProof sender idD))))
    let _ ← q (.inr (.inr (.inr (.inr ⟨sender, .deliverCommit idA⟩))))
    let _ ← q (.inr (.inr (.inr (.inr ⟨sender, .deliverCommit idB⟩))))
    let _ ← q (.inr (.inr (.inr (.inr ⟨sender, .deliverCommit idD⟩))))
    deliverAuxComEnv sender (cap κ) κ idD κ
    let rc ← q (.inr (.inr (.inl (.sendChallenge sender idA idB idD))))
    match rc with
    | .inr (.inl (.challenge (some es))) =>
      let _ ← q (.inr (.inr (.inl (.deliverChallenge sender idD es))))
      deliverAuxOpenEnv sender (cap κ) κ idD idA idB es κ
      let _ ← q (.inr (.inr (.inl (.finishVerify sender idD))))
      let out ← q (.inl (1 - sender, .queryAnd idA idB idD))
      return decide (out = some (.andVerified sender idA idB idD))
    | _ => return false

private theorem recordAuxOpen_lookup (bank : HComState) (c κ idD idA idB : ℕ)
    (es tBits : List Bool) :
    ∀ k ≤ κ, ∀ r < k,
      (recordAuxOpen bank c κ idD idA idB es tBits k).opened
        (andLin1 c κ idD idA r (es.getD r false)) = some (tBits.getD r false) ∧
      (recordAuxOpen bank c κ idD idA idB es tBits k).opened
        (andLin2 c κ idD idB r (es.getD r false) (tBits.getD r false)) = some false
  | 0, _, _, hr => (Nat.not_lt_zero _ hr).elim
  | k + 1, hk, r, hr => by
    dsimp only [recordAuxOpen]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · have ih := recordAuxOpen_lookup bank c κ idD idA idB es tBits k (Nat.le_of_succ_le hk) r hlt
      have hrκ : r < κ := Nat.lt_of_lt_of_le hr hk
      have hkκ : k < κ := Nat.lt_of_succ_le hk
      have hn12 : andLin1 c κ idD idA r (es.getD r false) ≠
          andLin2 c κ idD idB k (es.getD k false) (tBits.getD k false) :=
        andLin1_ne_andLin2 c κ _ _ _ _ _ _ _ _ _
      have hn11 : andLin1 c κ idD idA r (es.getD r false) ≠
          andLin1 c κ idD idA k (es.getD k false) := fun h =>
        Nat.ne_of_lt hlt (andLin1_inj hrκ hkκ h).2.1
      have hn22 : andLin2 c κ idD idB r (es.getD r false) (tBits.getD r false) ≠
          andLin2 c κ idD idB k (es.getD k false) (tBits.getD k false) := fun h =>
        Nat.ne_of_lt hlt (andLin2_inj hrκ hkκ h).2
      have hn21 : andLin2 c κ idD idB r (es.getD r false) (tBits.getD r false) ≠
          andLin1 c κ idD idA k (es.getD k false) :=
        (andLin1_ne_andLin2 c κ _ _ _ _ _ _ _ _ _).symm
      update_simp using ih
    · have hn12 : andLin1 c κ idD idA r (es.getD r false) ≠
          andLin2 c κ idD idB r (es.getD r false) (tBits.getD r false) :=
        andLin1_ne_andLin2 c κ _ _ _ _ _ _ _ _ _
      update_simp
      exact ⟨rfl, rfl⟩

private theorem evalCheckAuxCom_mono {b₁ b₂ : HComState} {c κ idD : ℕ}
    (hmono : ∀ j, b₁.comDelivered j = true → b₂.comDelivered j = true) :
    ∀ k, evalCheckAuxCom b₁ c κ idD k = true → evalCheckAuxCom b₂ c κ idD k = true
  | 0, _ => rfl
  | k + 1, h => by
    simp only [evalCheckAuxCom, Bool.and_eq_true] at h ⊢
    exact ⟨⟨evalCheckAuxCom_mono hmono k h.1.1, hmono _ h.1.2⟩, hmono _ h.2⟩

private theorem evalVerifyAux_mono {b₁ b₂ : HComState} {c κ idD idA idB : ℕ} {es : List Bool}
    (hop : b₂.opened = b₁.opened)
    (hmono : ∀ ids, b₁.openDelivered ids = true → b₂.openDelivered ids = true)
    (k : ℕ) (h : evalVerifyAux b₁ c κ idD idA idB es k = .accepted) :
    evalVerifyAux b₂ c κ idD idA idB es k = .accepted := by
  rw [evalVerifyAux_accepted_iff] at h ⊢
  intro r hr
  obtain ⟨t, h1, h2, h3, h4⟩ := h r hr
  exact ⟨t, hmono _ h1, hop.symm ▸ h2, hmono _ h3, hop.symm ▸ h4⟩


private noncomputable def realStep (cap : ℕ → ℕ) (κ : ℕ)
    (q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ)
    (s : ComAndHybridState × HCom2State) :
    PMF (ComAndExecSpec q × (ComAndHybridState × HCom2State)) :=
  Machine.closeEval (((corruptRouter ∅ (comAndProtocol cap κ ∅)).handle q).run s)

private theorem runWith_real_det {α : Type} (cap : ℕ → ℕ) (κ : ℕ)
    {q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ}
    {st st' : ComAndHybridState × HCom2State} {r : ComAndExecSpec q}
    {k : ComAndExecSpec q → ProbOracleComp ComAndExecSpec α}
    (hq : Machine.closeEval
        (((corruptRouter ∅ (comAndProtocol cap κ ∅)).handle q).run st) = PMF.pure (r, st')) :
    ProbOracleComp.runWith (realStep cap κ)
        (ProbOracleComp.query (spec := ComAndExecSpec) q >>= k) st =
      ProbOracleComp.runWith (realStep cap κ) (k r) st' := by
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  dsimp only [realStep]
  erw [hq, PMF.pure_bind]

private theorem runWith_real_bind_pure {α β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    {p : ProbOracleComp ComAndExecSpec α} {k : α → ProbOracleComp ComAndExecSpec β}
    {st st' : ComAndHybridState × HCom2State} {a : α}
    (hp : ProbOracleComp.runWith (realStep cap κ) p st = PMF.pure (a, st')) :
    ProbOracleComp.runWith (realStep cap κ) (p >>= k) st =
      ProbOracleComp.runWith (realStep cap κ) (k a) st' := by
  rw [ProbOracleComp.runWith_bind, hp, PMF.pure_bind]

private theorem runWith_real_map {α β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    {q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ}
    {st : ComAndHybridState × HCom2State} {μ : PMF β}
    {f : β → ComAndExecSpec q × (ComAndHybridState × HCom2State)}
    {k : ComAndExecSpec q → ProbOracleComp ComAndExecSpec α}
    (hq : Machine.closeEval
        (((corruptRouter ∅ (comAndProtocol cap κ ∅)).handle q).run st) = μ.map f) :
    (ProbOracleComp.runWith (realStep cap κ)
        (ProbOracleComp.query (spec := ComAndExecSpec) q >>= k) st).map Prod.fst =
      μ.bind fun b =>
        (ProbOracleComp.runWith (realStep cap κ) (k (f b).1) (f b).2).map Prod.fst := by
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  dsimp only [realStep]
  erw [hq, PMF.map_bind, PMF.bind_map]
  rfl

private theorem closeEval_real_hcomBackdoor {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (b : HCom2Backdoor) (sρ : ComAndHybridState) (sσ : HCom2State) :
    Machine.closeEval (((corruptRouter C (comAndProtocol cap κ C)).handle
        (.inr (.inr (.inr (.inr b))))).run (sρ, sσ)) =
      PMF.pure (.inr (.inr (.inr (sσ.stepBackdoor b).1)), (sρ, (sσ.stepBackdoor b).2)) := by
  refine (closeEval_comAndProtocol_subNet cap κ C (.inr b) (sρ, sσ)).trans ?_
  rw [routedPure_inr]

private theorem closeEval_real_deliverCommit {cap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2} {id : ℕ}
    {sρ : ComAndHybridState} {sσ : HCom2State}
    (hab : (sσ.bank sender).aborted = false) (hbi : ((sσ.bank sender).bits id).isSome = true) :
    Machine.closeEval (((corruptRouter ∅ (comAndProtocol cap κ ∅)).handle
        (.inr (.inr (.inr (.inr ⟨sender, .deliverCommit id⟩))))).run (sρ, sσ)) =
      PMF.pure (.inr (.inr (.inr none)), (sρ,
        { bank := Function.update sσ.bank sender
            { sσ.bank sender with
              comDelivered := Function.update (sσ.bank sender).comDelivered id true } })) := by
  refine (closeEval_real_hcomBackdoor ⟨sender, .deliverCommit id⟩ sρ sσ).trans ?_
  dsimp only [HCom2State.stepBackdoor, HComState.stepBackdoor]
  simp only [hab, hbi, Bool.not_false, Bool.true_and, ↓reduceIte]
  rfl

private theorem runWith_deliverAuxComEnv_real (cap : ℕ → ℕ) (κ : ℕ) (sender : Fin 2)
    {idD : ℕ} (hD : idD < cap κ) :
    ∀ k ≤ κ, ∀ (sρ : ComAndHybridState) (sσ : HCom2State),
      (sσ.bank sender).aborted = false →
      (∀ r < k, ((sσ.bank sender).bits (andRSlot (cap κ) κ idD r)).isSome = true ∧
        ((sσ.bank sender).bits (andUSlot (cap κ) κ idD r)).isSome = true) →
      ∃ sσ' : HCom2State,
        ProbOracleComp.runWith (realStep cap κ)
          (deliverAuxComEnv sender (cap κ) κ idD k) (sρ, sσ) = PMF.pure ((), (sρ, sσ')) ∧
        (sσ'.bank sender).bits = (sσ.bank sender).bits ∧
        (sσ'.bank sender).opened = (sσ.bank sender).opened ∧
        (sσ'.bank sender).openDelivered = (sσ.bank sender).openDelivered ∧
        (sσ'.bank sender).aborted = false ∧
        (sσ'.bank sender).comDelivered (extCap cap κ) =
          (sσ.bank sender).comDelivered (extCap cap κ) ∧
        (∀ j, (sσ.bank sender).comDelivered j = true → (sσ'.bank sender).comDelivered j = true) ∧
        evalCheckAuxCom (sσ'.bank sender) (cap κ) κ idD k = true
  | 0, _, sρ, sσ, hab, _ =>
    ⟨sσ, by simp [deliverAuxComEnv, ProbOracleComp.runWith_pure],
      rfl, rfl, rfl, hab, rfl, fun _ h => h, rfl⟩
  | k + 1, hk, sρ, sσ, hab, hbits => by
    have hkκ : k < κ := Nat.lt_of_succ_le hk
    obtain ⟨sσ1, hrun1, hbits1, hop1, hod1, hab1, hsent1, hmono1, hchk1⟩ :=
      runWith_deliverAuxComEnv_real cap κ sender hD k (Nat.le_of_succ_le hk) sρ sσ hab
        fun r hr => hbits r (Nat.lt_succ_of_lt hr)
    let slotR := andRSlot (cap κ) κ idD k
    let slotU := andUSlot (cap κ) κ idD k
    let sσ2 : HCom2State :=
      { bank := Function.update sσ1.bank sender
          { sσ1.bank sender with
            comDelivered := Function.update (sσ1.bank sender).comDelivered slotR true } }
    let sσ3 : HCom2State :=
      { bank := Function.update sσ2.bank sender
          { sσ2.bank sender with
            comDelivered := Function.update (sσ2.bank sender).comDelivered slotU true } }
    have hR' := closeEval_real_deliverCommit (cap := cap) (κ := κ) (sender := sender) (id := slotR)
      (sρ := sρ) (sσ := sσ1) hab1 (hbits1.symm ▸ (hbits k (Nat.lt_succ_self k)).1)
    have hU' := closeEval_real_deliverCommit (cap := cap) (κ := κ) (sender := sender) (id := slotU)
      (sρ := sρ) (sσ := sσ2) (by simp [sσ2, hab1])
      (by simp [sσ2, hbits1, slotU, (hbits k (Nat.lt_succ_self k)).2])
    have hmono13 : ∀ j, (sσ1.bank sender).comDelivered j = true →
        (sσ3.bank sender).comDelivered j = true := fun j hj => by
      simp only [sσ3, sσ2, Function.update_self]
      by_cases eU : j = slotU
      · simp [eU]
      · rw [Function.update_of_ne eU]
        by_cases eR : j = slotR <;> simp [eR, hj]
    refine ⟨sσ3, ?_, by simp [sσ3, sσ2, hbits1], by simp [sσ3, sσ2, hop1],
      by simp [sσ3, sσ2, hod1], by simp [sσ3, sσ2, hab1], ?_,
      fun j hj => hmono13 j (hmono1 j hj), ?_⟩
    · dsimp only [deliverAuxComEnv]
      rw [ProbOracleComp.runWith_bind, hrun1, PMF.pure_bind]
      dsimp only [slotR, slotU] at hR' hU'
      erw [runWith_real_det cap κ hR', runWith_real_det cap κ hU', ProbOracleComp.runWith_pure]
      rfl
    · simp only [sσ3, sσ2, Function.update_self]
      dsimp only [slotR, slotU, extCap]
      rw [Function.update_of_ne (Nat.ne_of_gt (andUSlot_lt hD hkκ)),
        Function.update_of_ne (Nat.ne_of_gt (andRSlot_lt hD hkκ))]
      exact hsent1
    · simp only [evalCheckAuxCom, Bool.and_eq_true]
      refine ⟨⟨evalCheckAuxCom_mono hmono13 k hchk1, ?_⟩, by simp [sσ3, sσ2, slotU]⟩
      simp only [sσ3, sσ2, Function.update_self]
      rw [Function.update_of_ne (andRSlot_ne_andUSlot (cap κ) κ idD k idD k), Function.update_self]

private theorem runWith_deliverAuxOpenEnv_real (cap : ℕ → ℕ) (κ : ℕ) (sender : Fin 2)
    {idD idA idB : ℕ} (es tBits : List Bool) :
    ∀ k ≤ κ, ∀ (sρ : ComAndHybridState) (sσ : HCom2State),
      (sσ.bank sender).aborted = false →
      (∀ r < k,
        (sσ.bank sender).opened (andLin1 (cap κ) κ idD idA r (es.getD r false)) =
          some (tBits.getD r false) ∧
        (sσ.bank sender).opened
          (andLin2 (cap κ) κ idD idB r (es.getD r false) (tBits.getD r false)) = some false) →
      ∃ sσ' : HCom2State,
        ProbOracleComp.runWith (realStep cap κ)
          (deliverAuxOpenEnv sender (cap κ) κ idD idA idB es k) (sρ, sσ) =
            PMF.pure ((), (sρ, sσ')) ∧
        (sσ'.bank sender).opened = (sσ.bank sender).opened ∧
        (sσ'.bank sender).comDelivered = (sσ.bank sender).comDelivered ∧
        (sσ'.bank sender).aborted = false ∧
        evalVerifyAux (sσ'.bank sender) (cap κ) κ idD idA idB es k = .accepted
  | 0, _, sρ, sσ, hab, _ =>
    ⟨sσ, by simp [deliverAuxOpenEnv, ProbOracleComp.runWith_pure], rfl, rfl, hab, rfl⟩
  | k + 1, hk, sρ, sσ, hab, hop => by
    obtain ⟨sσ1, hrun1, hop1, hcd1, hab1, hev1⟩ :=
      runWith_deliverAuxOpenEnv_real cap κ sender es tBits k (Nat.le_of_succ_le hk) sρ sσ hab
        fun r hr => hop r (Nat.lt_succ_of_lt hr)
    let e := es.getD k false
    let t := tBits.getD k false
    let l1 := andLin1 (cap κ) κ idD idA k e
    let l2 := andLin2 (cap κ) κ idD idB k e t
    have hl1 : (sσ1.bank sender).opened l1 = some t :=
      hop1.symm ▸ (hop k (Nat.lt_succ_self k)).1
    have hl2 : (sσ1.bank sender).opened l2 = some false :=
      hop1.symm ▸ (hop k (Nat.lt_succ_self k)).2
    let updOpen (s : HCom2State) (l : List ℕ) : HCom2State :=
      { bank := Function.update s.bank sender
          { s.bank sender with
            openDelivered := Function.update (s.bank sender).openDelivered l true } }
    have hDeliverOpen : ∀ (s : HCom2State) (l : List ℕ),
        (s.bank sender).aborted = false → ((s.bank sender).opened l).isSome = true →
        Machine.closeEval (((corruptRouter ∅ (comAndProtocol cap κ ∅)).handle
          (.inr (.inr (.inr (.inr ⟨sender, .deliverOpen l⟩))))).run (sρ, s)) =
          PMF.pure (.inr (.inr (.inr none)), (sρ, updOpen s l)) := fun s l hab' hop' => by
      refine (closeEval_real_hcomBackdoor ⟨sender, .deliverOpen l⟩ sρ s).trans ?_
      simp only [HCom2State.stepBackdoor, HComState.stepBackdoor, updOpen, hab', hop',
        Bool.not_false, Bool.and_self, ↓reduceIte]
      rfl
    let sσ2 := updOpen sσ1 l1
    let sσ3 := updOpen sσ2 l2
    have hq1 : Machine.closeEval (((corruptRouter ∅ (comAndProtocol cap κ ∅)).handle
        (.inr (.inr (.inr (.inr ⟨sender, .queryOpen l1⟩))))).run (sρ, sσ1)) =
        PMF.pure (.inr (.inr (.inr (some (.openedLin l1 t)))), (sρ, sσ1)) := by
      refine (closeEval_real_hcomBackdoor ⟨sender, .queryOpen l1⟩ sρ sσ1).trans ?_
      simp only [HCom2State.stepBackdoor, HComState.stepBackdoor, hl1, Function.update_eq_self]
      rfl
    have hd1 := hDeliverOpen sσ1 l1 hab1 (by simp [hl1])
    have hd2 := hDeliverOpen sσ2 l2 (by simp [sσ2, updOpen, hab1]) (by simp [sσ2, updOpen, hl2])
    have hmono13 : ∀ ids, (sσ1.bank sender).openDelivered ids = true →
        (sσ3.bank sender).openDelivered ids = true := fun ids hids => by
      simp only [sσ3, sσ2, updOpen, Function.update_self]
      by_cases e2 : ids = l2
      · simp [e2]
      · rw [Function.update_of_ne e2]
        by_cases e1 : ids = l1 <;> simp [e1, hids]
    have hop13 : (sσ3.bank sender).opened = (sσ1.bank sender).opened := by simp [sσ3, sσ2, updOpen]
    refine ⟨sσ3, ?_, hop13.trans hop1, by simp [sσ3, sσ2, updOpen, hcd1],
      by simp [sσ3, sσ2, updOpen, hab1], ?_⟩
    · dsimp only [deliverAuxOpenEnv]
      rw [ProbOracleComp.runWith_bind, hrun1, PMF.pure_bind]
      erw [runWith_real_det cap κ hq1, runWith_real_det cap κ hd1, runWith_real_det cap κ hd2,
        ProbOracleComp.runWith_pure]
    · dsimp only [evalVerifyAux]
      rw [evalVerifyAux_mono hop13 hmono13 k hev1]
      have hd1_3 : (sσ3.bank sender).openDelivered l1 = true := by
        simp only [sσ3, sσ2, updOpen, Function.update_self]
        rw [Function.update_of_ne (andLin1_ne_andLin2 (cap κ) κ _ _ _ _ _ _ _ _ _),
          Function.update_self]
      have hd2_3 : (sσ3.bank sender).openDelivered l2 = true := by
        simp only [sσ3, sσ2, updOpen, Function.update_self]
      simp only [l1, l2, e, t] at hd1_3 hd2_3 hl1 hl2
      simp only [hd1_3, hd2_3, hop13, hl1, hl2, ↓reduceIte]
      rfl

private theorem hcom2_stepInput_commit_eq (sσ : HCom2State) (sender : Fin 2) (id : ℕ) (b : Bool)
    (hlt : id < (sσ.bank sender).cap) (hnone : (sσ.bank sender).bits id = none) :
    (sσ.stepInput sender (.commit id b)).2 =
      { bank := Function.update sσ.bank sender
          { sσ.bank sender with bits := Function.update (sσ.bank sender).bits id (some b) } } := by
  simp [HCom2State.stepInput, HComState.stepSender, hlt, hnone]

/-- Honest-run completeness of `comAndProtocol cap`: under the explicit honest delivery schedule
`comAndHonestEnv cap sender idA idB idD a b` with no corrupted parties (`C = ∅`), for any valid
distinct slots `idA, idB, idD < cap κ` and any bits `a, b : Bool`, verifier `1 - sender` outputs
`some (.andVerified sender idA idB idD)` with probability `1` (`PMF.pure true`). -/
theorem eval_exec_comAndHonestEnv (cap : ℕ → ℕ) (sender : Fin 2) {idA idB idD : ℕ}
    (a b : Bool) (κ : ℕ) (z : List Bool)
    (hA : idA < cap κ) (hB : idB < cap κ) (hD : idD < cap κ)
    (hAB : idA ≠ idB) (hAD : idA ≠ idD) (hBD : idB ≠ idD) :
    (exec (comAndProtocol cap) (dummyAdversary 2 _ _) ∅
      (comAndHonestEnv cap sender idA idB idD a b) κ z).eval = PMF.pure true := by
  have h0 : ((corruptRouter ∅ (comAndProtocol cap κ ∅)).run
      (comAndHonestEnv cap sender idA idB idD a b κ z)).eval =
      (ProbOracleComp.runWith (realStep cap κ)
        (comAndHonestEnv cap sender idA idB idD a b κ z)
        ({}, HCom2State.init (extCap cap κ))).map Prod.fst := by
    rw [Machine.eval_run_eq_bind_closeEval]
    erw [realMachine_init_eval, PMF.pure_bind, Machine.closeEval_runFrom]
    rfl
  rw [exec_dummyAdversary, h0]
  have hs0 : sender ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty sender
  have hv0 : (1 - sender) ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty (1 - sender)
  have hExt : ∀ {id}, id < cap κ → id < extCap cap κ := fun h =>
    Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
  dsimp only [comAndHonestEnv]
  let updBit (s : HCom2State) (id : ℕ) (v : Bool) : HCom2State :=
    { bank := Function.update s.bank sender
        { s.bank sender with bits := Function.update (s.bank sender).bits id (some v) } }
  let updCD (s : HCom2State) (id : ℕ) : HCom2State :=
    { bank := Function.update s.bank sender
        { s.bank sender with
          comDelivered := Function.update (s.bank sender).comDelivered id true } }
  have hcommit (sρ : ComAndHybridState) (sσ : HCom2State) (id : ℕ) (v : Bool)
      (hid : id < cap κ) (hρn : (sρ.proverBits sender id).isNone = true)
      (hlt : id < (sσ.bank sender).cap) (hσn : (sσ.bank sender).bits id = none) :
      Machine.closeEval (((corruptRouter ∅ (comAndProtocol cap κ ∅)).handle
        (.inl (sender, .commit id v))).run (sρ, sσ)) =
        PMF.pure (none, (sρ.setBit sender id v, updBit sσ id v)) := by
    have h := closeEval_real_commit (cap := cap) (κ := κ) hs0 id v sρ sσ
    rw [hcom2_stepInput_commit_eq sσ sender id v hlt hσn] at h
    simpa only [hid, hρn, decide_true, Bool.and_self, ↓reduceIte] using h
  set sσ0 := HCom2State.init (extCap cap κ)
  let sρ1 := ((({} : ComAndHybridState).setBit sender idA a).setBit sender idB b).setBit
    sender idD (a && b)
  let sσ1 := updBit (updBit (updBit sσ0 idA a) idB b) idD (a && b)
  erw [runWith_real_det cap κ (hcommit {} sσ0 idA a hA rfl (hExt hA) rfl),
    runWith_real_det cap κ (hcommit _ _ idB b hB (by simp [ComAndHybridState.setBit, hAB.symm])
      (by simp [updBit, sσ0, HCom2State.init, hExt hB])
      (by simp [updBit, sσ0, HCom2State.init, hAB.symm])),
    runWith_real_det cap κ (hcommit _ _ idD (a && b) hD
      (by simp [ComAndHybridState.setBit, hBD.symm, hAD.symm])
      (by simp [updBit, sσ0, HCom2State.init, hExt hD])
      (by simp [updBit, sσ0, HCom2State.init, hAD.symm, hBD.symm]))]
  have hsρ1 : sρ1.proverProof sender idD = .idle ∧ sρ1.proverBits sender idA = some a ∧
      sρ1.proverBits sender idB = some b ∧ sρ1.proverBits sender idD = some (a && b) := by
    simp [sρ1, ComAndHybridState.setBit, hAB, hAD, hBD]
  have hauxNone : ∀ r < κ, (sσ1.bank sender).bits (andRSlot (cap κ) κ idD r) = none ∧
      (sσ1.bank sender).bits (andUSlot (cap κ) κ idD r) = none := fun r _ => by
    have hne : ∀ id < cap κ, andRSlot (cap κ) κ idD r ≠ id ∧ andUSlot (cap κ) κ idD r ≠ id :=
      fun id hid => ⟨by unfold andRSlot; omega, by unfold andUSlot; omega⟩
    simp [sσ1, updBit, sσ0, HCom2State.init,
      (hne idA hA).1, (hne idB hB).1, (hne idD hD).1,
      (hne idA hA).2, (hne idB hB).2, (hne idD hD).2]
  have hsσ1 : (sσ1.bank sender).cap = cap κ + 2 * κ * cap κ ∧
      (sσ1.bank sender).bits idA = some a ∧ (sσ1.bank sender).bits idB = some b ∧
      (sσ1.bank sender).bits idD = some (a && b) ∧ (sσ1.bank sender).aborted = false ∧
      (sσ1.bank sender).comDelivered = (fun _ => false) := by
    simp [sσ1, updBit, sσ0, HCom2State.init, extCap, hAB, hAD, hBD]
  obtain ⟨hsσ1_cap, hsσ1_A, hsσ1_B, hsσ1_D, hsσ1_ab, hsσ1_cd⟩ := hsσ1
  erw [runWith_real_map cap κ
    (closeEval_real_proveAnd_go hs0 hsρ1.1 hsρ1.2.1 hsρ1.2.2.1 hsρ1.2.2.2)]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun rVec _ => ?_
  dsimp only
  let sρ2 := sρ1.setProver sender idD (.committed idA idB (List.ofFn rVec))
  let sσ2 : HCom2State :=
    { bank := Function.update sσ1.bank sender
        (applyCommitAux (sσ1.bank sender) (cap κ) κ idD b (List.ofFn rVec) κ) }
  obtain ⟨_, hsσ2_cd, _, _, hsσ2_ab⟩ :=
    applyCommitAux_fields (sσ1.bank sender) (cap κ) κ idD b (List.ofFn rVec) κ
  obtain ⟨hbit_aux, hbit_other⟩ :=
    applyCommitAux_bits (sσ1.bank sender) (cap κ) κ idD b rVec hsσ1_cap hD hauxNone κ le_rfl
  have hbit_lt : ∀ id < cap κ, (sσ2.bank sender).bits id = (sσ1.bank sender).bits id :=
    fun id hid => by
      simp only [sσ2, Function.update_self]
      exact hbit_other id fun r _ => ⟨by unfold andRSlot; omega, by unfold andUSlot; omega⟩
  erw [runWith_real_det cap κ (closeEval_real_readProof sender idD sρ2 sσ2)]
  have hab2 : (sσ2.bank sender).aborted = false := by simp [sσ2, hsσ2_ab, hsσ1_ab]
  let sσ3 := updCD (updCD (updCD sσ2 idA) idB) idD
  erw [runWith_real_det cap κ (closeEval_real_deliverCommit (cap := cap) (κ := κ) (sender := sender)
      (id := idA) (sρ := sρ2) (sσ := sσ2) hab2 (by simp [hbit_lt idA hA, hsσ1_A])),
    runWith_real_det cap κ (closeEval_real_deliverCommit (cap := cap) (κ := κ) (sender := sender)
      (id := idB) (sρ := sρ2) (sσ := updCD sσ2 idA) (by simp [updCD, hab2])
      (by simp [updCD, hbit_lt idB hB, hsσ1_B])),
    runWith_real_det cap κ (closeEval_real_deliverCommit (cap := cap) (κ := κ) (sender := sender)
      (id := idD) (sρ := sρ2) (sσ := updCD (updCD sσ2 idA) idB) (by simp [updCD, hab2])
      (by simp [updCD, hbit_lt idD hD, hsσ1_D]))]
  obtain ⟨sσ4, hrunAuxCom, hbits4, _, _, hab4, hsent4, hmono4, hchk4⟩ :=
    runWith_deliverAuxComEnv_real cap κ sender hD κ le_rfl sρ2 sσ3 (by simp [sσ3, updCD, hab2])
      fun r hr => by
        simp only [sσ3, updCD, sσ2, Function.update_self, (hbit_aux ⟨r, hr⟩ hr).1,
          (hbit_aux ⟨r, hr⟩ hr).2, Option.isSome_some, and_self]
  erw [runWith_real_bind_pure cap κ hrunAuxCom]
  have hcd4Sent : (sσ4.bank sender).comDelivered (extCap cap κ) = false := by
    rw [hsent4]
    simp only [sσ3, updCD, sσ2, Function.update_self]
    update_simp [hsσ2_cd, hsσ1_cd, hExt hD, hExt hB, hExt hA]
  have hSend := closeEval_real_sendChallenge (cap := cap) (κ := κ) (C := ∅)
    sender idA idB idD sρ2 sσ4 (by simp [HComState.stepReceiver, hcd4Sent, hab4])
  have hsρ2 : sρ2.verifierProof sender idD = .idle ∧
      sρ2.proverProof sender idD = .committed idA idB (List.ofFn rVec) := by
    simp [sρ2, sρ1, ComAndHybridState.setProver, ComAndHybridState.setBit]
  simp only [hv0, hs0, hsρ2.1, hsρ2.2, ProverProofState.ann?, beq_self_eq_true, hA, hB, hD,
    decide_true, hab4, Bool.not_false, hchk4,
    hmono4 idA (by simp [sσ3, updCD, Function.update_of_ne hAD, Function.update_of_ne hAB]),
    hmono4 idB (by simp [sσ3, updCD, Function.update_of_ne hBD]),
    hmono4 idD (by simp [sσ3, updCD]), Bool.and_self, ↓reduceIte] at hSend
  erw [runWith_real_map cap κ hSend]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun es hes => ?_
  rw [eval_sampleBits] at hes
  supp_cases hes with ⟨v, rfl⟩
  dsimp only
  let sρ3 := sρ2.setVerifier sender idD (.challenged idA idB (List.ofFn v))
  have hDeliv := closeEval_real_deliverChallenge (cap := cap) (κ := κ) (C := ∅)
    sender idD (List.ofFn v) sρ3 sσ4
  have hsρ3 : sρ3.proverProof sender idD = .committed idA idB (List.ofFn rVec) ∧
      sρ3.proverBits sender idA = some a := by
    simp [sρ3, sρ2, ComAndHybridState.setVerifier, ComAndHybridState.setProver, hsρ1.2.1]
  simp only [hs0, hsρ3.1, List.length_ofFn, hsρ3.2, Option.getD_some, ↓reduceIte] at hDeliv
  erw [runWith_real_det cap κ hDeliv]
  let sρ4 := sρ3.setProver sender idD (.responded idA idB)
  let sσ5 : HCom2State :=
    { bank := Function.update sσ4.bank sender
        (applyOpenAux (sσ4.bank sender) (cap κ) κ idD idA idB a (List.ofFn rVec) (List.ofFn v) κ) }
  let tVec : Fin κ → Bool := fun r => rVec r ^^ ((List.ofFn v).getD r.val false && a)
  obtain ⟨_, _, hsσ5_cd, _, hsσ5_ab, hsσ5_op⟩ :=
    applyOpenAux_spec (sσ4.bank sender) (sσ4.bank sender) (cap κ) κ idD idA idB a b rVec
      (List.ofFn v) (by simp [hbits4, sσ3, updCD, hbit_lt idA hA, hsσ1_A])
      (by simp [hbits4, sσ3, updCD, hbit_lt idB hB, hsσ1_B])
      (by simp [hbits4, sσ3, updCD, hbit_lt idD hD, hsσ1_D])
      (fun r => by simp [hbits4, sσ3, updCD, sσ2, (hbit_aux r r.isLt).1, (hbit_aux r r.isLt).2])
      (fun _ => by split_ifs <;> rfl) κ le_rfl
  obtain ⟨sσ6, hrunAuxOpen, _, hcd6, hab6, hev6⟩ :=
    runWith_deliverAuxOpenEnv_real cap κ sender (List.ofFn v) (List.ofFn tVec) κ le_rfl sρ4 sσ5
      (by simp [sσ5, hsσ5_ab, hab4]) fun r hr => by
        simp only [sσ5, Function.update_self, hsσ5_op, andLin1_not_user, andLin2_not_user,
          Bool.false_eq_true, ↓reduceIte]
        exact recordAuxOpen_lookup _ (cap κ) κ idD idA idB (List.ofFn v) (List.ofFn tVec) κ
          le_rfl r hr
  erw [runWith_real_bind_pure cap κ hrunAuxOpen]
  have hFin := closeEval_real_finishVerify (cap := cap) (κ := κ) (C := ∅) sender idD sρ4 sσ6
    (by simp [HComState.stepReceiver, hcd6, sσ5, hsσ5_cd, hcd4Sent, hab6])
  have hsρ4_ver : sρ4.verifierProof sender idD = .challenged idA idB (List.ofFn v) := by
    simp [sρ4, sρ3, ComAndHybridState.setProver, ComAndHybridState.setVerifier]
  simp only [hv0, hsρ4_ver, hab6, Bool.false_eq_true, ↓reduceIte, hev6] at hFin
  erw [runWith_real_det cap κ hFin]
  let sρ5 := sρ4.setVerifier sender idD (.verified idA idB)
  have hQA := closeEval_real_queryAnd (cap := cap) (κ := κ) hv0 idA idB idD sρ5 sσ6
  have hsρ5_ver : sρ5.verifierProof sender idD = .verified idA idB := by
    simp [sρ5, ComAndHybridState.setVerifier]
  simp only [sub_sub_cancel (1 : Fin 2) sender, hsρ5_ver, decide_true, Bool.and_self,
    ↓reduceIte] at hQA
  erw [runWith_real_det cap κ hQA, ProbOracleComp.runWith_pure]
  simp

end Cslib.Crypto.Protocols.UC
