/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.IdealModel
public import CslibFrontier.Languages.Probabilistic.RandomOracle.AnswerList
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.GhostKernel
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Probability.PMF.Marginal

/-!
# Unified Flagged Execution Model & Ideal Coupling for Hashed-DH (`2HashDH`) UC OPRF

This module defines the shared flagged transition kernel
`OracleComp.withBadFlag (unifiedStep F outBits κ C d k isReal)` over `UnifiedState F d` for all
static corruption sets `C : Finset (Fin 2)` and couples the function-table ideal execution
`idealFnHandler` (`IdealModel.lean`) to its ideal (`isReal = false`) branch:

* `UnifiedState`, `unifiedROStep`, `unifiedStep`, `unifiedUnflagged`: unified state and flagged
  transition kernel parameterizing both real (`isReal = true`) and ideal (`isReal = false`)
  executions. In `unifiedROStep`, `stepBad` triggers exclusively on a fresh honest-server (`0 ∉ C`)
  query `H₂(x, u)` matching `k • H₁(d, x)` when either client `1` is honest (`1 ∉ C`) or all
  server tickets are exhausted (`s.allowed ≤ s.used`).
* `unifiedStep_eq_of_serverCorrupt`: whenever the server is corrupted (`0 ∈ C`), the real and
  ideal unified kernels coincide identically.
* `unified_identicalUntilBad`: for every `C`, `withBadFlag (unifiedStep ... true)` and
  `withBadFlag (unifiedStep ... false)` satisfy `ProbOracleComp.IdenticalUntilBad` up to
  `OracleComp.FlagBad`.
* `eval_idealFn_eq_unified`: for every `C`, `d`, and `k`, `idealFnHandler` has the exact same
  output distribution as `withBadFlag (unifiedStep F outBits κ C d k false)`.

The unified flagged kernel (`unifiedStep`) and ideal coupling (`eval_idealFn_eq_unified`) are
original proof-engineering constructions in the local typed pull model (adapted to the
[BonehShoup2023] Theorem 4.7 game-hopping framework, not results lifted verbatim from a paper).
The real-side coupling (`eval_realFn_eq_unified`), exact corrupted-server equality (`0 ∈ C`,
`eval_exec_oprf_of_serverCorrupt`), and universal until-bad advantage bound
(`advantage_oprf_le_bad`) are proved in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCOPRF/RealUnified.lean`, while downstream
honest-server Gap-CDH / one-more Gap-DH reductions (`C = ∅`, `C = {1}`) and strict
machine PPT remain tracked in `#8377`, `#5293`, and `#11047`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.UnifiedState`,
  `Cslib.Crypto.Protocols.UC.OPRF.preH1`,
  `Cslib.Crypto.Protocols.UC.OPRF.unifiedROStep`,
  `Cslib.Crypto.Protocols.UC.OPRF.unifiedStep`,
  `Cslib.Crypto.Protocols.UC.OPRF.unifiedUnflagged`.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.unifiedStep_eq_of_serverCorrupt`
* `Cslib.Crypto.Protocols.UC.OPRF.unified_identicalUntilBad`
* `Cslib.Crypto.Protocols.UC.OPRF.eval_idealFn_eq_unified`

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Theorem 4.7 (difference lemma, `IdenticalUntilBad`) and Section 11.6.3, pp. 454–456 (`OPRF1`).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: static-corruption UC execution.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Unified flagged state and transition kernel (`UnifiedState`, `unifiedStep`) -/

/-- Shared function-table state for real (`isReal = true`) and ideal (`isReal = false`) executions
of the Hashed-DH OPRF protocol across all four static corruption sets `C : Finset (Fin 2)`. -/
structure UnifiedState (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : Type where
  /-- Server-authorized tickets. -/
  allowed : ℕ := 0
  /-- Ideal OPRF ticket counter (tracks consumed client evaluations when `C = {1}`). -/
  used : ℕ := 0
  /-- Number of blinded requests answered by the honest server (`deliverToServer`). -/
  serverUsed : ℕ := 0
  /-- Pending honest-client session `(input, r_sim)`. -/
  pending : Option (List Bool × (ZMod (F.order d))ˣ) := none
  /-- Pending honest-server outgoing response. -/
  resp : Option (List Bool) := none
  /-- Ready honest-client digest. -/
  ready : Option ℕ := none
  /-- Trapdoor `H₁(d, x)` unit table (`H₁(d, x) = t • g`). -/
  h1 : List Bool → Option (ZMod (F.order d))ˣ := fun _ => none
  /-- Lazy `H₁(d', x)` table for `d' ≠ d`. -/
  h1Other : OPRFROQuery F → Option (List Bool) := fun _ => none
  /-- Direct adversary / corrupted-party `H₂(x, u)` cache. -/
  h2 : List Bool × List Bool → Option ℕ := fun _ => none
  /-- Lazy `foprf` random-function table `(keyTag?, x) ↦ digest`. -/
  table : Option (List Bool) × List Bool → Option ℕ := fun _ => none

/-- Componentwise extensionality for `UnifiedState F d`. -/
theorem UnifiedState.ext {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {s₁ s₂ : UnifiedState F d} (h₁ : s₁.allowed = s₂.allowed) (h₂ : s₁.used = s₂.used)
    (h₃ : s₁.serverUsed = s₂.serverUsed) (h₄ : s₁.pending = s₂.pending)
    (h₅ : s₁.resp = s₂.resp) (h₆ : s₁.ready = s₂.ready) (h₇ : s₁.h1 = s₂.h1)
    (h₈ : s₁.h1Other = s₂.h1Other) (h₉ : s₁.h2 = s₂.h2) (h₁₀ : s₁.table = s₂.table) :
    s₁ = s₂ := by
  cases s₁
  cases s₂
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  rfl

open Classical in
/-- Unified random-oracle transition kernel returning `(reply, (nextState, stepBad))`.
On `isReal = true` vs `isReal = false`, both branches sample identical distributions when `C` has
corrupted server (`0 ∈ C`), and diverge only with `stepBad = true` on a fresh honest-server
(`0 ∉ C`) query `H₂(x, u)` where `u = (k * t) • g` and either `1 ∉ C` or `s.allowed ≤ s.used`. -/
@[expose] noncomputable def unifiedROStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (isReal : Bool)
    (roQ : OPRFROQuery F) (s : UnifiedState F d) :
    PMF (OPRFROValue × (UnifiedState F d × Bool)) :=
  match roQ with
  | .hashGroup d' x =>
    if F.encDesc d' == F.encDesc d then
      (stepH1Fn F d x s.h1).map fun (t, h1') =>
        (.groupElem (F.encode d (t • F.generator d)), ({ s with h1 := h1' }, false))
    else
      (stepH1OtherFn F d' x s.h1Other).map fun (w, ho') =>
        (.groupElem w, ({ s with h1Other := ho' }, false))
  | .hashOut x u => match s.h2 (x, u) with
    | some y => PMF.pure (.digest y, (s, false))
    | none =>
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        if F.isElem (d, u) then
          (stepH1Fn F d x s.h1).bind fun (t, h1') =>
            (stepTableFn outBits κ (some (unblindWord F d (.ofUnit t) u), x) s.table).map
              fun (y, tab') => (.digest y, ({ s with
                h1 := h1', table := tab', h2 := Function.update s.h2 (x, u) (some y) }, false))
        else
          (dyadicSample outBits κ).eval.map fun y =>
            (.digest y, ({ s with h2 := Function.update s.h2 (x, u) (some y) }, false))
      else if (0 : Fin 2) ∉ C then
        (stepH1Fn F d x s.h1).bind fun (t, h1') =>
          if u == F.encode d ((k * t) • F.generator d) then
            if (1 : Fin 2) ∈ C ∧ s.used < s.allowed then
              (stepTableFn outBits κ (none, x) s.table).map fun (y, tab') =>
                (.digest y, ({ s with
                  used := s.used + 1, h1 := h1', table := tab',
                  h2 := Function.update s.h2 (x, u) (some y) }, false))
            else if isReal then
              (stepTableFn outBits κ (none, x) s.table).map fun (y, tab') =>
                (.digest y, ({ s with
                  h1 := h1', table := tab', h2 := Function.update s.h2 (x, u) (some y) }, true))
            else
              (dyadicSample outBits κ).eval.map fun y =>
                (.digest y, ({ s with
                  h1 := h1', h2 := Function.update s.h2 (x, u) (some y) }, true))
          else
            (dyadicSample outBits κ).eval.map fun y =>
              (.digest y, ({ s with
                h1 := h1', h2 := Function.update s.h2 (x, u) (some y) }, false))
      else
        (dyadicSample outBits κ).eval.map fun y =>
          (.digest y, ({ s with h2 := Function.update s.h2 (x, u) (some y) }, false))

/-- Unified execution transition kernel for `withBadFlag` across all corruption sets `C`. -/
@[expose] noncomputable def unifiedStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (isReal : Bool) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      UnifiedState F d → PMF (OPRFExecSpec F q × (UnifiedState F d × Bool))
  | .inl (i, x), s =>
    if i ∈ C then PMF.pure (none, (s, false))
    else if i = 0 then match x with
      | .params => PMF.pure (some (.params d), (s, false))
      | .allow => PMF.pure (none, ({ s with allowed := s.allowed + 1 }, false))
      | .serverEval inp =>
        (stepH1Fn F d inp s.h1).bind fun (_, h1') =>
          (stepTableFn outBits κ (none, inp) s.table).map fun (y, tab') =>
            (some (.value y), ({ s with h1 := h1', table := tab' }, false))
      | .eval _ | .poll => PMF.pure (none, (s, false))
    else match x with
      | .params => PMF.pure (some (.params d), (s, false))
      | .eval inp => match s.pending with
        | none =>
          (stepH1Fn F d inp s.h1).bind fun (_, h1') =>
            (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun rSim =>
              (none, ({ s with h1 := h1', pending := some (inp, rSim), ready := none }, false))
        | some _ => PMF.pure (none, (s, false))
      | .poll => PMF.pure (s.ready.map .value, (s, false))
      | .serverEval _ | .allow => PMF.pure (none, (s, false))
  | .inr (.inl _), s => PMF.pure (.inl none, (s, false))
  | .inr (.inr (.inl netQ)), s => match netQ with
    | .readParams => PMF.pure (.inr (.inl (.params d)), (s, false))
    | .readBlinded =>
      PMF.pure (.inr (.inl (.msg (s.pending.map fun p => F.encode d (p.2 • F.generator d)))),
        (s, false))
    | .readResponse => PMF.pure (.inr (.inl (.msg s.resp)), (s, false))
    | .deliverToServer a =>
      if allowDeliverToServer F C d s.serverUsed s.allowed s.resp
          (s.pending.map fun p => F.encode d (p.2 • F.generator d)) a then
        PMF.pure (.inr (.inl .ack), ({ s with
          resp := some (F.smul (d, k.val, a)), serverUsed := s.serverUsed + 1 }, false))
      else PMF.pure (.inr (.inl .ack), (s, false))
    | .deliverToClient b => match s.pending with
      | none => PMF.pure (.inr (.inl .ack), (s, false))
      | some (inp, rSim) =>
        if allowDeliverToClient F C d s.resp b then
          let resp' := if (0 : Fin 2) ∈ C then s.resp else none
          let tag := if (0 : Fin 2) ∈ C then some (unblindWord F d (.ofUnit rSim) b) else none
          (stepTableFn outBits κ (tag, inp) s.table).map fun (y, tab') =>
            (.inr (.inl .ack), ({ s with
              pending := none, resp := resp', ready := some y, table := tab' }, false))
        else PMF.pure (.inr (.inl .ack), (s, false))
  | .inr (.inr (.inr (.inl (i, roQ)))), s =>
    if i ∈ C then
      (unifiedROStep F outBits κ C d k isReal roQ s).map fun (v, sb) =>
        (.inr (.inr (.inl (some v))), sb)
    else PMF.pure (.inr (.inr (.inl none)), (s, false))
  | .inr (.inr (.inr (.inr roQ))), s =>
    (unifiedROStep F outBits κ C d k isReal roQ s).map fun (v, sb) => (.inr (.inr (.inr v)), sb)

/-- Flag-forgetting unflagged `StateT` view of `unifiedStep`. -/
@[expose] noncomputable def unifiedUnflagged (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (isReal : Bool) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT (UnifiedState F d) PMF (OPRFExecSpec F q) :=
  fun q s => (unifiedStep F outBits κ C d k isReal q s).map (Prod.map id Prod.fst)

/-- Whenever the server is corrupted (`0 ∈ C`), the real and ideal unified steps coincide
identically. -/
theorem unifiedStep_eq_of_serverCorrupt (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) (s : UnifiedState F d) :
    unifiedStep F outBits κ C d k true q s = unifiedStep F outBits κ C d k false q s := by
  have hro : ∀ roQ, unifiedROStep F outBits κ C d k true roQ s =
      unifiedROStep F outBits κ C d k false roQ s := fun roQ => by
    cases roQ with
    | hashGroup _ _ => rfl
    | hashOut x u =>
      simp only [unifiedROStep]
      cases s.h2 (x, u) with
      | some _ => rfl
      | none => simp [h0]
  rcases q with ⟨_, _⟩ | (⟨_, _⟩ | (_ | (⟨i, roQ⟩ | roQ))) <;> try rfl
  · by_cases hi : i ∈ C <;> simp [unifiedStep, hi, hro]
  · simp [unifiedStep, hro]

/-- For every corruption set `C`, the flagged real and ideal unified handlers are identical until
`OracleComp.FlagBad`. -/
theorem unified_identicalUntilBad (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) :
    ProbOracleComp.IdenticalUntilBad
      (OracleComp.withBadFlag (unifiedStep F outBits κ C d k true))
      (OracleComp.withBadFlag (unifiedStep F outBits κ C d k false)) OracleComp.FlagBad := by
  have hro : ∀ roQ s v s',
      unifiedROStep F outBits κ C d k true roQ s (v, (s', false)) =
        unifiedROStep F outBits κ C d k false roQ s (v, (s', false)) := by
    intro roQ s v s'
    cases roQ with
    | hashGroup _ _ => rfl
    | hashOut x u =>
      simp only [unifiedROStep]
      cases s.h2 (x, u) with
      | some _ => rfl
      | none =>
        by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
        · simp [h01]
        · by_cases h0 : (0 : Fin 2) ∉ C
          · simp only [h0, ↓reduceIte]
            refine tsum_congr fun ⟨t, h1'⟩ => congrArg (_ * ·) ?_
            by_cases hu : (u == F.encode d ((k * t) • F.generator d)) = true
            · by_cases hc : (1 : Fin 2) ∈ C ∧ s.used < s.allowed <;>
                simp [hu, hc, PMF.map_apply]
            · simp [hu]
          · simp [h01, h0]
  have hwrap : ∀ {R : Type} (f : OPRFROValue → R) (roQ : OPRFROQuery F) (a : R)
      (s s' : UnifiedState F d),
      ((unifiedROStep F outBits κ C d k true roQ s).map fun (v, sb) => (f v, sb))
          (a, (s', false)) =
        ((unifiedROStep F outBits κ C d k false roQ s).map fun (v, sb) => (f v, sb))
          (a, (s', false)) := by
    intro R f roQ a s s'
    simp only [PMF.map_apply]
    refine tsum_congr fun ⟨v, s₁, b₁⟩ => ?_
    by_cases heq : (a, (s', false)) = (f v, (s₁, b₁))
    · rcases Prod.mk.inj heq with ⟨rfl, hsb⟩
      rcases Prod.mk.inj hsb with ⟨rfl, rfl⟩
      simp [hro roQ s v s']
    · simp [heq]
  refine ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun q s a s' => ?_
  rcases q with ⟨_, _⟩ | (⟨_, _⟩ | (_ | (⟨i, roQ⟩ | roQ))) <;> try rfl
  · by_cases hi : i ∈ C
    · simpa only [unifiedStep, hi, ↓reduceIte] using
        hwrap (fun v => (.inr (.inr (.inl (some v))) :
          RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))) roQ a s s'
    · simp [unifiedStep, hi]
  · simpa only [unifiedStep] using
      hwrap (fun v => (.inr (.inr (.inr v)) :
        RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))) roQ a s s'

/-! ### Lifting `idealFnHandler` to `unifiedUnflagged ... false` for all `C` -/

private structure IdealGhost (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : Type where
  st : IdealFnState F d := {}
  evalXs : List (List Bool) := []

private noncomputable def idealGhostHandler (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT (IdealGhost F d) PMF (OPRFExecSpec F q) :=
  fun q g => (idealFnHandler F outBits κ C d k q g.st).map fun (r, st') =>
    let xs' := match q with
      | .inl (i, .serverEval inp) => if i = 0 ∧ i ∉ C then inp :: g.evalXs else g.evalXs
      | .inl (i, .eval inp) =>
        if i = 1 ∧ i ∉ C ∧ g.st.pending.isNone then inp :: g.evalXs else g.evalXs
      | .inr (.inr (.inr (.inr (.hashOut x u)))) =>
        if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C ∧ (g.st.h2 (x, u)).isNone then x :: g.evalXs
        else g.evalXs
      | _ => g.evalXs
    (r, { st := st', evalXs := xs' })

private structure IdealUInv (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (st : IdealFnState F d) : Prop where
  clientCorrupt_pending : (1 : Fin 2) ∈ C → st.pending = none
  honest_resp : ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C) →
    (st.simResp = none → st.used = st.serverUsed) ∧
    ∀ b, st.simResp = some b →
      st.used + 1 = st.serverUsed ∧ st.serverUsed ≤ st.allowed ∧
      st.pending.isSome = true ∧ st.simBlinded.isSome = true
  simBlinded_prop : ∀ sb, st.simBlinded = some sb →
    st.pending.isSome = true ∧ sb.blindedMsg = F.encode d (sb.blind • F.generator d)

private theorem IdealUInv.simBlinded_eq_none {F : DecodablePrimeOrderGroupFamily}
    {C : Finset (Fin 2)} {d : F.Desc} {st : IdealFnState F d}
    (hinv : IdealUInv F C d st) (hp : st.pending = none) : st.simBlinded = none := by
  cases hb : st.simBlinded with
  | none => rfl
  | some sb =>
    have := (hinv.simBlinded_prop sb hb).1
    simp [hp] at this

/-- Pre-resolve a finite list of `H₁(d, ·)` trapdoor unit queries from `Uniform (ZMod q)ˣ`. -/
noncomputable abbrev preH1 (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    List (List Bool) → (List Bool → Option (ZMod (F.order d))ˣ) →
      PMF (List Bool → Option (ZMod (F.order d))ˣ) :=
  RandomOracle.answerList fun _ => PMF.uniformOfFintype (ZMod (F.order d))ˣ

private noncomputable def pendingDist (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : IdealFnState F d) : PMF (Option (List Bool × (ZMod (F.order d))ˣ)) :=
  match st.pending with
  | none => PMF.pure none
  | some inp => match st.simBlinded with
    | some sb => PMF.pure (some (inp, sb.blind))
    | none => (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun rSim => some (inp, rSim)

private noncomputable def idealUKernel (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (g : IdealGhost F d) : PMF (UnifiedState F d) :=
  (pendingDist F d g.st).bind fun p =>
    (preH1 F d g.evalXs g.st.h1).map fun h1' => {
      allowed := g.st.allowed
      used := if (1 : Fin 2) ∈ C then g.st.used else 0
      serverUsed := g.st.serverUsed
      pending := p
      resp := g.st.simResp
      ready := g.st.ready
      h1 := h1'
      h1Other := g.st.h1Other
      h2 := g.st.h2
      table := g.st.table }

private theorem idealUKernel_sync (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (g : IdealGhost F d) :
    ((idealFnSync F C d g.st).bind fun st₁ => idealUKernel F C d { g with st := st₁ }) =
      idealUKernel F C d g := by
  unfold idealFnSync idealUKernel
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    cases hp : g.st.pending with
    | none => simp [pendingDist, hp]
    | some inp =>
      simp only [Option.isSome_some, ↓reduceIte]
      cases hb : g.st.simBlinded with
      | some _ => simp [pendingDist, hp, hb]
      | none =>
        simp only [pendingDist, hp, hb, sampleUnitElem, ProbComp.eval_uniform, pmf_norm]

private theorem idealU_sync_inv (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (st : IdealFnState F d) (hinv : IdealUInv F C d st)
    {st₁ : IdealFnState F d} (hm : st₁ ∈ (idealFnSync F C d st).support) :
    IdealUInv F C d st₁ ∧ (st₁.pending.isSome = true → st₁.simBlinded.isSome = true) ∧
      st₁.h2 = st.h2 := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · supp_cases hm [idealFnSync, h1]
    exact ⟨hinv, fun hp => by simp [hinv.clientCorrupt_pending h1] at hp, rfl⟩
  · cases hp : st.pending with
    | none =>
      supp_cases hm [idealFnSync, h1, hp, Option.isSome_none]
      refine ⟨⟨fun h => absurd h h1, fun h01 => ⟨(hinv.honest_resp h01).1, fun b hb => ?_⟩,
        fun _ h => nomatch h⟩, fun h => by simp at h, rfl⟩
      have := ((hinv.honest_resp h01).2 b hb).2.2.1
      simp [hp] at this
    | some inp =>
      cases hb : st.simBlinded with
      | some _ =>
        supp_cases hm [idealFnSync, h1, hp, hb, Option.isSome_some]
        exact ⟨hinv, fun _ => by simp [hb], rfl⟩
      | none =>
        supp_cases hm [idealFnSync, h1, hp, hb, Option.isSome_some, sampleUnitElem]
        refine ⟨⟨fun h => absurd h h1, fun h01 => ⟨(hinv.honest_resp h01).1, fun b hb' => ?_⟩,
          fun _ h => ?_⟩, fun _ => rfl, rfl⟩
        · have := ((hinv.honest_resp h01).2 b hb').2.2.2
          simp [hb] at this
        · cases h
          exact ⟨by simp, rfl⟩

private theorem pendingDist_of_synced (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : IdealFnState F d) (hsb : st.pending.isSome = true → st.simBlinded.isSome = true) :
    pendingDist F d st =
      PMF.pure (st.pending.bind fun inp => st.simBlinded.map fun sb => (inp, sb.blind)) := by
  unfold pendingDist
  cases hp : st.pending with
  | none => rfl
  | some inp =>
    have := hsb (by simp [hp])
    cases hb : st.simBlinded with
    | none => simp [hb] at this
    | some sb => rfl

private theorem idealUKernel_of_synced (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (g : IdealGhost F d)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    idealUKernel F C d g = (preH1 F d g.evalXs g.st.h1).map fun h1' => {
      allowed := g.st.allowed
      used := if (1 : Fin 2) ∈ C then g.st.used else 0
      serverUsed := g.st.serverUsed
      pending := g.st.pending.bind fun inp => g.st.simBlinded.map fun sb => (inp, sb.blind)
      resp := g.st.simResp
      ready := g.st.ready
      h1 := h1'
      h1Other := g.st.h1Other
      h2 := g.st.h2
      table := g.st.table } := by
  rw [idealUKernel, pendingDist_of_synced F d g.st hsb, PMF.pure_bind]

private theorem bind_pure_eq_idealUKernel_map {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (g : IdealGhost F d)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true)
    (v : β) (u : ℕ) (hu : u = if (1 : Fin 2) ∈ C then g.st.used else 0) :
    (preH1 F d g.evalXs g.st.h1).bind (fun h1' => PMF.pure (v, ({
      allowed := g.st.allowed, used := u, serverUsed := g.st.serverUsed,
      pending := g.st.pending.bind fun inp => g.st.simBlinded.map fun sb => (inp, sb.blind),
      resp := g.st.simResp, ready := g.st.ready, h1 := h1', h1Other := g.st.h1Other,
      h2 := g.st.h2, table := g.st.table } : UnifiedState F d))) =
      (idealUKernel F C d g).map fun e' => (v, e') := by
  rw [idealUKernel_of_synced F C d g hsb, hu, PMF.map_comp]
  exact PMF.bind_pure_comp _ _

private theorem bind_map_eq_bind_idealUKernel {γ β : Type*} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (μ : PMF γ) (v : γ → β)
    (st : γ → IdealFnState F d) (evalXs : List (List Bool))
    (h1₀ : List Bool → Option (ZMod (F.order d))ˣ) (hh1 : ∀ z, (st z).h1 = h1₀)
    (hsb : ∀ z, (st z).pending.isSome = true → (st z).simBlinded.isSome = true)
    (u : γ → ℕ) (hu : ∀ z, u z = if (1 : Fin 2) ∈ C then (st z).used else 0) :
    (preH1 F d evalXs h1₀).bind (fun h1' => μ.map fun z => (v z, ({
      allowed := (st z).allowed, used := u z, serverUsed := (st z).serverUsed,
      pending := (st z).pending.bind fun inp => (st z).simBlinded.map fun sb => (inp, sb.blind),
      resp := (st z).simResp, ready := (st z).ready, h1 := h1', h1Other := (st z).h1Other,
      h2 := (st z).h2, table := (st z).table } : UnifiedState F d))) =
      μ.bind fun z =>
        (idealUKernel F C d { st := st z, evalXs := evalXs }).map fun e' => (v z, e') := by
  conv_rhs =>
    arg 2
    ext z
    rw [idealUKernel_of_synced F C d { st := st z, evalXs := evalXs } (hsb z), hh1 z, ← hu z,
      PMF.map_comp]
  pmf_swap

private theorem idealU_step_ro_hashGroup (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d d' : F.Desc) (k : ZMod (F.order d)) (x : List Bool)
    (g : IdealGhost F d) (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    (idealUKernel F C d g).bind
        (fun e => (unifiedROStep F outBits κ C d k false (.hashGroup d' x) e).map
          (Prod.map id Prod.fst)) =
      (idealFnROStep F outBits κ C d k (.hashGroup d' x) g.st).bind fun (v, st') =>
        (idealUKernel F C d { g with st := st' }).map fun e' => (v, e') := by
  rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
  cases hdd : F.encDesc d' == F.encDesc d with
  | true =>
    have heq : d' = d := F.encDesc.injective (beq_iff_eq.mp hdd)
    subst heq
    simp only [Function.comp_def, unifiedROStep, stepH1Fn, hdd, ↓reduceIte, idealFnROStep,
      PMF.map_comp, PMF.bind_map]
    trans ((preH1 F d' g.evalXs g.st.h1).bind fun h1' =>
        RandomOracle.answer (fun _ => PMF.uniformOfFintype (ZMod (F.order d'))ˣ) x h1').map
        fun r =>
          (OPRFROValue.groupElem (F.encode d' (r.1 • F.generator d')),
            ({ allowed := g.st.allowed, used := if (1 : Fin 2) ∈ C then g.st.used else 0,
               serverUsed := g.st.serverUsed,
               pending := g.st.pending.bind fun inp =>
                 g.st.simBlinded.map fun sb => (inp, sb.blind),
               resp := g.st.simResp, ready := g.st.ready, h1 := r.2, h1Other := g.st.h1Other,
               h2 := g.st.h2, table := g.st.table } : UnifiedState F d'))
    · rw [PMF.map_bind]
      rfl
    · rw [RandomOracle.answerList_bind_answer, PMF.map_bind]
      congr 1
      funext ⟨t, h1₁⟩
      rw [idealUKernel_of_synced F C d' { g with st := { g.st with h1 := h1₁ } } hsb]
      simp only [PMF.map_comp, Function.comp_def]
  | false =>
    simp only [Function.comp_def, unifiedROStep, hdd, Bool.false_eq_true, ↓reduceIte,
      idealFnROStep, PMF.map_comp, PMF.bind_map]
    exact bind_map_eq_bind_idealUKernel F C d _
      (fun p : List Bool × _ => OPRFROValue.groupElem p.1)
      (fun p => { g.st with h1Other := p.2 })
      g.evalXs g.st.h1 (fun _ => rfl) (fun _ => hsb) _ (fun _ => rfl)

private theorem idealU_step_ro_hashOut_honest (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (g : IdealGhost F d) (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true)
    (h2 : g.st.h2 (x, u) = none) (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) :
    (idealUKernel F C d g).bind
        (fun e => (unifiedROStep F outBits κ C d k false (.hashOut x u) e).map
          (Prod.map id Prod.fst)) =
      (idealFnROStep F outBits κ C d k (.hashOut x u) g.st).bind fun (v, st') =>
        (idealUKernel F C d { st := st', evalXs := x :: g.evalXs }).map fun e' => (v, e') := by
  rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
  simp only [Function.comp_def, unifiedROStep, idealFnROStep, stepH1Fn, h2, h0, h1, false_and,
    and_false, not_false_eq_true, Bool.false_eq_true, ↓reduceIte, idealFnSampleH2, PMF.map_bind,
    PMF.bind_map]
  let mkSt (h1'' : List Bool → Option (ZMod (F.order d))ˣ)
      (h2' : List Bool × List Bool → Option ℕ) : UnifiedState F d := {
    allowed := g.st.allowed, used := 0, serverUsed := g.st.serverUsed,
    pending := g.st.pending.bind fun inp => g.st.simBlinded.map fun sb => (inp, sb.blind),
    resp := g.st.simResp, ready := g.st.ready, h1 := h1'', h1Other := g.st.h1Other,
    h2 := h2', table := g.st.table }
  have hcollapse : ∀ (t : (ZMod (F.order d))ˣ) (h1'' : List Bool → Option (ZMod (F.order d))ˣ)
      (upd : ℕ → List Bool × List Bool → Option ℕ),
      ((if u == F.encode d ((k * t) • F.generator d) then
          (dyadicSample outBits κ).eval.map fun y =>
            (OPRFROValue.digest y, mkSt h1'' (upd y), true)
        else
          (dyadicSample outBits κ).eval.map fun y =>
            (OPRFROValue.digest y, mkSt h1'' (upd y), false)).map
        (Prod.map id Prod.fst)) =
      (dyadicSample outBits κ).eval.map fun y => (.digest y, mkSt h1'' (upd y)) :=
    fun t h1'' upd => by split_ifs <;> simp [PMF.map_comp, Function.comp_def]
  trans ((preH1 F d g.evalXs g.st.h1).bind fun h1' =>
      RandomOracle.answer (fun _ => PMF.uniformOfFintype (ZMod (F.order d))ˣ) x h1').bind
      fun (_, h1'') => (dyadicSample outBits κ).eval.map fun y =>
        (.digest y, mkSt h1'' (open Classical in Function.update g.st.h2 (x, u) (some y)))
  · rw [PMF.bind_bind]
    congr 1
    funext h1'
    congr 1
    funext ⟨t, h1''⟩
    exact hcollapse t h1'' _
  · rw [RandomOracle.answerList_bind_answer]
    have hker (h2') :=
      idealUKernel_of_synced F C d { st := { g.st with h2 := h2' }, evalXs := x :: g.evalXs } hsb
    simp only [hker, h1, ↓reduceIte, RandomOracle.answerList_cons, pmf_norm]
    pmf_swap

private theorem idealU_step_ro_hashOut_c0 (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (g : IdealGhost F d) (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true)
    (h2 : g.st.h2 (x, u) = none) (h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C) :
    (idealUKernel F C d g).bind
        (fun e => (unifiedROStep F outBits κ C d k false (.hashOut x u) e).map
          (Prod.map id Prod.fst)) =
      (idealFnROStep F outBits κ C d k (.hashOut x u) g.st).bind fun (v, st') =>
        (idealUKernel F C d { g with st := st' }).map fun e' => (v, e') := by
  rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
  simp only [Function.comp_def, unifiedROStep, idealFnROStep, stepH1Fn, h2, h01.1, h01.2,
    not_false_eq_true, and_self, ↓reduceIte, idealFnSampleH2]
  by_cases he : F.isElem (d, u) = true
  · simp only [he, ↓reduceIte, pmf_norm]
    rw [← PMF.bind_bind, RandomOracle.answerList_bind_answer, PMF.bind_bind]
    congr 1
    funext ⟨t, h1₁⟩
    rw [PMF.bind_map]
    simp only [Function.comp_def]
    exact bind_map_eq_bind_idealUKernel F C d _ (fun p : ℕ × _ => OPRFROValue.digest p.1)
      (fun p => { g.st with
        h1 := h1₁, table := p.2,
        h2 := open Classical in Function.update g.st.h2 (x, u) (some p.1) })
      g.evalXs h1₁ (fun _ => rfl) (fun _ => hsb) _ (fun _ => by simp [h01.2])
  · simp only [he, Bool.false_eq_true, ↓reduceIte, PMF.map_comp, PMF.bind_map,
      Function.comp_def]
    exact bind_map_eq_bind_idealUKernel F C d _ (fun y => OPRFROValue.digest y)
      (fun y => { g.st with h2 := open Classical in Function.update g.st.h2 (x, u) (some y) })
      g.evalXs g.st.h1 (fun _ => rfl) (fun _ => hsb) _ (fun _ => by simp [h01.2])

private theorem idealU_step_ro_hashOut_c1 (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (g : IdealGhost F d) (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true)
    (h2 : g.st.h2 (x, u) = none) (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) :
    (idealUKernel F C d g).bind
        (fun e => (unifiedROStep F outBits κ C d k false (.hashOut x u) e).map
          (Prod.map id Prod.fst)) =
      (idealFnROStep F outBits κ C d k (.hashOut x u) g.st).bind fun (v, st') =>
        (idealUKernel F C d { g with st := st' }).map fun e' => (v, e') := by
  rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
  simp only [Function.comp_def, unifiedROStep, idealFnROStep, stepH1Fn, h2, h0, h1,
    not_true_eq_false, not_false_eq_true, and_false, true_and, Bool.false_eq_true, ↓reduceIte,
    idealFnSampleH2, PMF.map_bind, PMF.bind_bind]
  rw [← PMF.bind_bind, RandomOracle.answerList_bind_answer, PMF.bind_bind]
  congr 1
  funext ⟨t, h1₁⟩
  rw [PMF.bind_map]
  simp only [Function.comp_def]
  by_cases hcond : (u == F.encode d ((k * t) • F.generator d)) = true ∧ g.st.used < g.st.allowed
  · simp only [hcond.1, hcond.2, ↓reduceIte, PMF.map_comp, PMF.bind_map, Function.comp_def]
    exact bind_map_eq_bind_idealUKernel F C d _ (fun p : ℕ × _ => OPRFROValue.digest p.1)
      (fun p => { g.st with
        used := g.st.used + 1, h1 := h1₁, table := p.2,
        h2 := open Classical in Function.update g.st.h2 (x, u) (some p.1) })
      g.evalXs h1₁ (fun _ => rfl) (fun _ => hsb) _ (fun _ => by simp [h1])
  · by_cases hu : (u == F.encode d ((k * t) • F.generator d)) = true
    · simp only [hu, eq_false (fun h => hcond ⟨hu, h⟩), ↓reduceIte, PMF.map_comp, PMF.bind_map,
        Function.comp_def]
      exact bind_map_eq_bind_idealUKernel F C d _ (fun y => OPRFROValue.digest y)
        (fun y => { g.st with
          h1 := h1₁, h2 := open Classical in Function.update g.st.h2 (x, u) (some y) })
        g.evalXs h1₁ (fun _ => rfl) (fun _ => hsb) _ (fun _ => by simp [h1])
    · simp only [hu, Bool.false_eq_true, ↓reduceIte, PMF.map_comp, PMF.bind_map,
        Function.comp_def]
      exact bind_map_eq_bind_idealUKernel F C d _ (fun y => OPRFROValue.digest y)
        (fun y => { g.st with
          h1 := h1₁, h2 := open Classical in Function.update g.st.h2 (x, u) (some y) })
        g.evalXs h1₁ (fun _ => rfl) (fun _ => hsb) _ (fun _ => by simp [h1])

private theorem idealU_step_ro_corrupt (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (roQ : OPRFROQuery F)
    (g : IdealGhost F d) (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true)
    (hcor : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∈ C) :
    (idealUKernel F C d g).bind
        (fun e => (unifiedROStep F outBits κ C d k false roQ e).map (Prod.map id Prod.fst)) =
      (idealFnROStep F outBits κ C d k roQ g.st).bind fun (v, st') =>
        (idealUKernel F C d { g with st := st' }).map fun e' => (v, e') := by
  cases roQ with
  | hashGroup d' x => exact idealU_step_ro_hashGroup F outBits κ C d d' k x g hsb
  | hashOut x u =>
    cases h2 : g.st.h2 (x, u) with
    | some y =>
      rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
      simp only [Function.comp_def, unifiedROStep, idealFnROStep, h2, PMF.pure_map, PMF.pure_bind]
      exact bind_pure_eq_idealUKernel_map F C d g hsb _ _ rfl
    | none =>
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · exact idealU_step_ro_hashOut_c0 F outBits κ C d k x u g hsb h2 h01
      · by_cases h0 : (0 : Fin 2) ∉ C
        · exact idealU_step_ro_hashOut_c1 F outBits κ C d k x u g hsb h2 h0 (hcor.resolve_left h0)
        · rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
          simp only [Function.comp_def, unifiedROStep, idealFnROStep, h2, h01, h0,
            false_and, ↓reduceIte, idealFnSampleH2, PMF.map_comp, PMF.bind_map]
          exact bind_map_eq_bind_idealUKernel F C d _ (fun y => OPRFROValue.digest y)
            (fun y => { g.st with h2 := open Classical in Function.update g.st.h2 (x, u) (some y) })
            g.evalXs g.st.h1 (fun _ => rfl) (fun _ => hsb) _ (fun _ => rfl)

private theorem idealU_step_ro_backdoor (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (roQ : OPRFROQuery F)
    (g : IdealGhost F d) (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    (idealUKernel F C d g).bind
        (fun e => (unifiedROStep F outBits κ C d k false roQ e).map (Prod.map id Prod.fst)) =
      (idealFnROStep F outBits κ C d k roQ g.st).bind fun (v, st') =>
        (idealUKernel F C d {
          st := st'
          evalXs := match roQ with
            | .hashOut x u =>
              if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C ∧ (g.st.h2 (x, u)).isNone then x :: g.evalXs
              else g.evalXs
            | _ => g.evalXs }).map fun e' => (v, e') := by
  by_cases hcor : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∈ C
  · have hnot : ∀ P, ¬ ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C ∧ P) :=
      fun _ ⟨h0, h1, _⟩ => hcor.elim h0 h1
    have hres := idealU_step_ro_corrupt F outBits κ C d k roQ g hsb hcor
    cases roQ with
    | hashGroup _ _ => exact hres
    | hashOut x u => simpa only [hnot, ↓reduceIte] using hres
  · have h0 : (0 : Fin 2) ∉ C := fun h => hcor (Or.inl h)
    have h1 : (1 : Fin 2) ∉ C := fun h => hcor (Or.inr h)
    cases roQ with
    | hashGroup d' x => exact idealU_step_ro_hashGroup F outBits κ C d d' k x g hsb
    | hashOut x u =>
      cases h2 : g.st.h2 (x, u) with
      | some y =>
        rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
        simp only [Function.comp_def, unifiedROStep, idealFnROStep, h2, Option.isNone_some,
          Bool.false_eq_true, and_false, ↓reduceIte, PMF.pure_map, PMF.pure_bind]
        exact bind_pure_eq_idealUKernel_map F C d g hsb _ _ rfl
      | none =>
        simpa only [h0, h1, h2, Option.isNone_none, not_false_eq_true, and_self, ↓reduceIte] using
          idealU_step_ro_hashOut_honest F outBits κ C d k x u g hsb h2 h0 h1

private theorem idealU_step_net_deliverClient (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (b : List Bool)
    (g : IdealGhost F d) (hinv : IdealUInv F C d g.st)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    (idealUKernel F C d g).bind (fun e => unifiedUnflagged F outBits κ C d k false
        (.inr (.inr (.inl (.deliverToClient b)))) e) =
      (idealFnNetStep F outBits κ C d k (.deliverToClient b) g.st).bind fun (r, st') =>
        (idealUKernel F C d { g with st := st' }).map fun e' => (.inr (.inl r), e') := by
  rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
  cases hp : g.st.pending with
  | none =>
    simp only [Function.comp_def, unifiedUnflagged, unifiedStep, idealFnNetStep, hp,
      hinv.simBlinded_eq_none hp, Option.bind_none, PMF.pure_map, PMF.pure_bind,
      idealUKernel_of_synced F C d g hsb, PMF.map_comp]
    exact (PMF.bind_pure_comp _ _).symm
  | some inp =>
    have := hsb (by simp [hp])
    cases hb : g.st.simBlinded with
    | none => simp [hb] at this
    | some sb =>
      simp only [Function.comp_def, unifiedUnflagged, unifiedStep, idealFnNetStep, hp, hb,
        Option.bind_some, Option.map_some]
      by_cases hallow : allowDeliverToClient F C d g.st.simResp b = true
      · have hallow' := hallow
        simp only [allowDeliverToClient, Bool.and_eq_true, decide_eq_true_eq] at hallow'
        have h1 : (1 : Fin 2) ∉ C := hallow'.1.1
        by_cases h0 : (0 : Fin 2) ∈ C
        · simp only [hallow, h0, h1, ↓reduceIte, PMF.map_comp, PMF.bind_map, idealUKernel,
            pendingDist, Function.comp_def, Prod.map, id_eq]
          pmf_swap
        · have hresp : g.st.simResp = some b := by
            have hb' := hallow'.1.2
            simp only [h0, ↓reduceIte, beq_iff_eq] at hb'
            exact hb'
          have hlt : g.st.used < g.st.allowed := by
            obtain ⟨h1eq, h2le, -⟩ := (hinv.honest_resp ⟨h0, h1⟩).2 b hresp
            omega
          simp only [hallow, h0, h1, hlt, ↓reduceIte, PMF.map_comp, PMF.bind_map, idealUKernel,
            pendingDist, Function.comp_def, Prod.map, id_eq]
          pmf_swap
      · simp only [hallow, Bool.false_eq_true, ↓reduceIte, PMF.pure_map, PMF.pure_bind]
        rw [idealUKernel_of_synced _ _ _ _ hsb]
        simp only [hp, hb, Option.bind_some, Option.map_some, PMF.map_comp, Function.comp_def,
          Prod.map, id_eq]
        exact PMF.bind_pure_comp _ _

private theorem idealU_step_net (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (netQ : OPRFNetQ)
    (g : IdealGhost F d) (hinv : IdealUInv F C d g.st)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    (idealUKernel F C d g).bind (fun e => unifiedUnflagged F outBits κ C d k false
        (.inr (.inr (.inl netQ))) e) =
      (idealFnNetStep F outBits κ C d k netQ g.st).bind fun (r, st') =>
        (idealUKernel F C d { g with st := st' }).map fun e' => (.inr (.inl r), e') := by
  have hmap : Option.map
      (fun p : List Bool × (ZMod (F.order d))ˣ => F.encode d (p.2 • F.generator d))
      (g.st.pending.bind fun inp => g.st.simBlinded.map fun sb => (inp, sb.blind)) =
      Option.map (·.blindedMsg) g.st.simBlinded := by
    cases hp : g.st.pending with
    | none => simp [hinv.simBlinded_eq_none hp]
    | some inp =>
      have := hsb (by simp [hp])
      cases hb : g.st.simBlinded with
      | none => simp [hb] at this
      | some sb => simp [(hinv.simBlinded_prop sb hb).2]
  cases netQ with
  | deliverToClient b =>
    exact idealU_step_net_deliverClient F outBits κ C d k b g hinv hsb
  | readParams | readResponse =>
    rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
    simp only [Function.comp_def, unifiedUnflagged, unifiedStep, idealFnNetStep, PMF.pure_map,
      PMF.pure_bind]
    exact bind_pure_eq_idealUKernel_map F C d g hsb _ _ rfl
  | readBlinded =>
    rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
    simp only [Function.comp_def, unifiedUnflagged, unifiedStep, idealFnNetStep, hmap,
      PMF.pure_map, PMF.pure_bind]
    exact bind_pure_eq_idealUKernel_map F C d g hsb _ _ rfl
  | deliverToServer a =>
    rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
    simp only [Function.comp_def, unifiedUnflagged, unifiedStep, idealFnNetStep, hmap]
    by_cases hallow : allowDeliverToServer F C d g.st.serverUsed g.st.allowed g.st.simResp
        (Option.map (·.blindedMsg) g.st.simBlinded) a = true
    · simp only [hallow, ↓reduceIte, PMF.pure_map, PMF.pure_bind]
      exact bind_pure_eq_idealUKernel_map F C d
        { g with st := { g.st with
          simResp := some (F.smul (d, k.val, a)), serverUsed := g.st.serverUsed + 1 } }
        hsb _ _ rfl
    · simp only [hallow, Bool.false_eq_true, ↓reduceIte, PMF.pure_map, PMF.pure_bind]
      exact bind_pure_eq_idealUKernel_map F C d g hsb _ _ rfl

private theorem idealU_step_inl_serverEval (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (inp : List Bool)
    (g : IdealGhost F d) (hi : (0 : Fin 2) ∉ C) :
    (idealUKernel F C d g).bind
        (fun e => unifiedUnflagged F outBits κ C d k false (.inl (0, .serverEval inp)) e) =
      (idealGhostHandler F outBits κ C d k (.inl (0, .serverEval inp)) g).bind fun y =>
        (idealUKernel F C d y.2).map fun e' => (y.1, e') := by
  simp only [idealUKernel, pendingDist, unifiedUnflagged, unifiedStep, idealGhostHandler,
    idealFnHandler, stepH1Fn, hi, ↓reduceIte, not_false_eq_true, true_and, Prod.map, id_eq,
    pmf_norm]
  pmf_swap with y p
  rw [← PMF.bind_bind, RandomOracle.answerList_bind_answer, PMF.bind_bind]
  simp only [RandomOracle.answerList_cons, PMF.map_bind]
  pmf_swap

private theorem idealU_step_inl_client (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x : OPRFInput)
    (g : IdealGhost F d) (hinv : IdealUInv F C d g.st) (hi : (1 : Fin 2) ∉ C) :
    (idealUKernel F C d g).bind
        (fun e => unifiedUnflagged F outBits κ C d k false (.inl (1, x)) e) =
      (idealGhostHandler F outBits κ C d k (.inl (1, x)) g).bind fun y =>
        (idealUKernel F C d y.2).map fun e' => (y.1, e') := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  cases x with
  | params | serverEval _ | allow =>
    simp [unifiedUnflagged, unifiedStep, h10, idealGhostHandler, idealFnHandler, hi,
      ← PMF.bind_pure_comp, Function.comp_def]
  | poll =>
    simp [unifiedUnflagged, unifiedStep, h10, idealGhostHandler, idealFnHandler, hi, idealUKernel,
      ← PMF.bind_pure_comp, Function.comp_def]
  | eval inp =>
    cases hp : g.st.pending with
    | some _ =>
      cases hb : g.st.simBlinded <;>
        simp [unifiedUnflagged, unifiedStep, h10, hp, hb, idealGhostHandler, idealFnHandler, hi,
          idealUKernel, pendingDist, ← PMF.bind_pure_comp, pmf_norm]
    | none =>
      have hsb : g.st.simBlinded = none := hinv.simBlinded_eq_none hp
      simp only [unifiedUnflagged, unifiedStep, h10, hp, hsb, idealGhostHandler, idealFnHandler,
        stepH1Fn, hi, Option.isNone_none, not_false_eq_true, and_self, ↓reduceIte,
        idealUKernel, pendingDist, RandomOracle.answerList_cons, pmf_norm]
      rw [← PMF.bind_bind, RandomOracle.answerList_bind_answer, PMF.bind_bind]
      pmf_swap

private theorem idealU_step_inl (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (i : Fin 2) (x : OPRFInput)
    (g : IdealGhost F d) (hinv : IdealUInv F C d g.st) :
    (idealUKernel F C d g).bind
        (fun e => unifiedUnflagged F outBits κ C d k false (.inl (i, x)) e) =
      (idealGhostHandler F outBits κ C d k (.inl (i, x)) g).bind fun y =>
        (idealUKernel F C d y.2).map fun e' => (y.1, e') := by
  by_cases hi : i ∈ C
  · cases x <;>
      simp [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, hi,
        ← PMF.bind_pure_comp, Function.comp_def]
  · by_cases h0 : i = 0
    · subst h0
      cases x with
      | params | eval _ | poll =>
        simp [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, hi,
          ← PMF.bind_pure_comp, Function.comp_def]
      | allow =>
        simp [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, hi, idealUKernel,
          pendingDist, ← PMF.bind_pure_comp, Function.comp_def]
      | serverEval inp => exact idealU_step_inl_serverEval F outBits κ C d k inp g hi
    · have h1 : i = 1 := by omega
      subst h1
      exact idealU_step_inl_client F outBits κ C d k x g hinv hi

private theorem idealU_step (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (g : IdealGhost F d) (hinv : IdealUInv F C d g.st) :
    (idealUKernel F C d g).bind (fun e => unifiedUnflagged F outBits κ C d k false q e) =
      (idealGhostHandler F outBits κ C d k q g).bind fun y =>
        (idealUKernel F C d y.2).map fun e' => (y.1, e') := by
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact idealU_step_inl F outBits κ C d k i x g hinv
  · simp [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, ← PMF.bind_pure_comp,
      Function.comp_def]
  · rw [← idealUKernel_sync F C d g, PMF.bind_bind]
    simp only [idealGhostHandler, idealFnHandler, PMF.map_bind, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun st₁ hm₁ => ?_
    obtain ⟨hinv₁, hsb₁, -⟩ := idealU_sync_inv F C d g.st hinv hm₁
    simpa only [PMF.map_bind, PMF.bind_map, Function.comp_def] using
      idealU_step_net F outBits κ C d k netQ { g with st := st₁ } hinv₁ hsb₁
  · by_cases hi : i ∈ C
    · rw [← idealUKernel_sync F C d g, PMF.bind_bind]
      simp only [idealGhostHandler, idealFnHandler, hi, ↓reduceIte, unifiedUnflagged, unifiedStep,
        PMF.map_bind, PMF.bind_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun st₁ hm₁ => ?_
      obtain ⟨_, hsb₁, -⟩ := idealU_sync_inv F C d g.st hinv hm₁
      have hcor : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∈ C := by
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr hi
      have hro := idealU_step_ro_corrupt F outBits κ C d k roQ { g with st := st₁ } hsb₁ hcor
      have hwrap := congrArg (PMF.map (Prod.map (fun v => (.inr (.inr (.inl (some v))) :
        RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))) id)) hro
      simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def] at hwrap ⊢
      exact hwrap
    · simp [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, hi,
        ← PMF.bind_pure_comp, Function.comp_def]
  · rw [← idealUKernel_sync F C d g, PMF.bind_bind]
    simp only [idealGhostHandler, idealFnHandler, unifiedUnflagged, unifiedStep, PMF.map_bind,
      PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun st₁ hm₁ => ?_
    obtain ⟨_, hsb₁, hh2⟩ := idealU_sync_inv F C d g.st hinv hm₁
    have hro := idealU_step_ro_backdoor F outBits κ C d k roQ { g with st := st₁ } hsb₁
    have hwrap := congrArg (PMF.map (Prod.map (fun v => (.inr (.inr (.inr v)) :
      RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))) id)) hro
    simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def] at hwrap ⊢
    cases roQ with
    | hashGroup _ _ => exact hwrap
    | hashOut _ _ =>
      simp only [hh2] at hwrap
      exact hwrap

private theorem idealU_keep_ro (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (roQ : OPRFROQuery F)
    {st : IdealFnState F d} (hinv : IdealUInv F C d st)
    {v : OPRFROValue} {st' : IdealFnState F d}
    (hro : (v, st') ∈ (idealFnROStep F outBits κ C d k roQ st).support) :
    IdealUInv F C d st' := by
  cases roQ with
  | hashGroup d' x =>
    by_cases hd : (F.encDesc d' == F.encDesc d) = true
    · supp_cases hro [idealFnROStep, hd]
      exact ⟨hinv.clientCorrupt_pending, hinv.honest_resp, hinv.simBlinded_prop⟩
    · supp_cases hro [idealFnROStep, hd]
      exact ⟨hinv.clientCorrupt_pending, hinv.honest_resp, hinv.simBlinded_prop⟩
  | hashOut x u =>
    cases h2 : st.h2 (x, u) with
    | some _ =>
      supp_cases hro [idealFnROStep, h2]
      exact hinv
    | none =>
      dsimp only [idealFnROStep] at hro
      rw [h2] at hro
      dsimp only at hro
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · simp only [h01.1, h01.2, not_false_eq_true, and_self, ↓reduceIte] at hro
        by_cases he : F.isElem (d, u) = true
        · supp_cases hro [he]
          exact ⟨fun h => absurd h h01.2, fun h => absurd h01.1 h.1, hinv.simBlinded_prop⟩
        · supp_cases hro [he, idealFnSampleH2]
          exact ⟨fun h => absurd h h01.2, fun h => absurd h01.1 h.1, hinv.simBlinded_prop⟩
      · simp only [h01, ↓reduceIte] at hro
        by_cases h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
        · simp only [h10.1, h10.2, not_false_eq_true, and_self, ↓reduceIte] at hro
          supp_cases hro [idealFnSampleH2]
          all_goals
            exact ⟨hinv.clientCorrupt_pending, fun h => absurd h10.2 h.2, hinv.simBlinded_prop⟩
        · supp_cases hro [h10, idealFnSampleH2]
          exact ⟨hinv.clientCorrupt_pending, hinv.honest_resp, hinv.simBlinded_prop⟩

private theorem idealU_keep_net_deliverClient (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (b : List Bool)
    {st : IdealFnState F d} (hinv : IdealUInv F C d st)
    {r : OPRFNetR F.Desc} {st' : IdealFnState F d}
    (hnet : (r, st') ∈ (idealFnNetStep F outBits κ C d k (.deliverToClient b) st).support) :
    IdealUInv F C d st' := by
  cases hb : st.simBlinded with
  | none =>
    supp_cases hnet [idealFnNetStep, hb]
    exact hinv
  | some sb =>
    by_cases hallow : allowDeliverToClient F C d st.simResp b = true
    · have hallow' := hallow
      simp only [allowDeliverToClient, Bool.and_eq_true, decide_eq_true_eq] at hallow'
      have h1 : (1 : Fin 2) ∉ C := hallow'.1.1
      cases hp : st.pending with
      | none =>
        have := (hinv.simBlinded_prop sb hb).1
        simp [hp] at this
      | some inp =>
        by_cases h0 : (0 : Fin 2) ∈ C
        · supp_cases hnet [idealFnNetStep, hb, hallow, hp, h0]
          exact ⟨fun h => absurd h h1, fun h => absurd h0 h.1, fun _ h => nomatch h⟩
        · have hresp : st.simResp = some b := by
            have hb' := hallow'.1.2
            simp only [h0, ↓reduceIte, beq_iff_eq] at hb'
            exact hb'
          obtain ⟨h1eq, h2le, -⟩ := (hinv.honest_resp ⟨h0, h1⟩).2 b hresp
          have hlt : st.used < st.allowed := by omega
          supp_cases hnet [idealFnNetStep, hb, hallow, hp, h0, hlt]
          exact ⟨fun h => absurd h h1, fun _ => ⟨fun _ => h1eq, fun _ h => nomatch h⟩,
            fun _ h => nomatch h⟩
    · supp_cases hnet [idealFnNetStep, hb, hallow]
      exact hinv

private theorem idealU_keep_net (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (netQ : OPRFNetQ)
    {st : IdealFnState F d} (hinv : IdealUInv F C d st)
    {r : OPRFNetR F.Desc} {st' : IdealFnState F d}
    (hnet : (r, st') ∈ (idealFnNetStep F outBits κ C d k netQ st).support) :
    IdealUInv F C d st' := by
  cases netQ with
  | readParams | readBlinded | readResponse =>
    supp_cases hnet [idealFnNetStep]
    exact hinv
  | deliverToClient b =>
    exact idealU_keep_net_deliverClient F outBits κ C d k b hinv hnet
  | deliverToServer a =>
    by_cases hallow : allowDeliverToServer F C d st.serverUsed st.allowed st.simResp
        (st.simBlinded.map (·.blindedMsg)) a = true
    · supp_cases hnet [idealFnNetStep, hallow]
      simp only [allowDeliverToServer, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hallow
      rcases hallow with ⟨h0', hlt', hauth, -⟩
      by_cases h1 : (1 : Fin 2) ∈ C
      · exact ⟨hinv.clientCorrupt_pending, fun h => absurd h1 h.2, hinv.simBlinded_prop⟩
      · simp only [h1, ↓reduceIte, Bool.and_eq_true, Option.isNone_iff_eq_none,
          beq_iff_eq] at hauth
        cases hb : st.simBlinded with
        | none => simp [hb] at hauth
        | some sb =>
          refine ⟨hinv.clientCorrupt_pending, fun h01 => ⟨fun h => (nomatch h), fun b hb' => ?_⟩,
            fun sb' hsb' => by cases hsb'; exact hinv.simBlinded_prop sb hb⟩
          cases hb'
          exact ⟨by rw [(hinv.honest_resp h01).1 hauth.1], hlt',
            (hinv.simBlinded_prop sb hb).1, by simp⟩
    · supp_cases hnet [idealFnNetStep, hallow]
      exact hinv

private theorem idealU_keep_inl (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (i : Fin 2) (x : OPRFInput)
    {st : IdealFnState F d} (hinv : IdealUInv F C d st) {r : Option (OPRFOutput F.Desc)}
    {st' : IdealFnState F d}
    (hm : (r, st') ∈ (idealFnHandler F outBits κ C d k (.inl (i, x)) st).support) :
    IdealUInv F C d st' := by
  by_cases hi : i ∈ C
  · supp_cases hm [idealFnHandler, hi]
    exact hinv
  · by_cases h0 : i = 0
    · subst h0
      cases x with
      | params | eval _ | poll =>
        supp_cases hm [idealFnHandler, hi]
        exact hinv
      | allow =>
        supp_cases hm [idealFnHandler, hi]
        refine ⟨hinv.clientCorrupt_pending, fun h01 => ⟨(hinv.honest_resp h01).1, fun b hb => ?_⟩,
          hinv.simBlinded_prop⟩
        obtain ⟨h1, h2, rest⟩ := (hinv.honest_resp h01).2 b hb
        exact ⟨h1, Nat.le_succ_of_le h2, rest⟩
      | serverEval inp =>
        supp_cases hm [idealFnHandler, hi]
        exact ⟨hinv.clientCorrupt_pending, hinv.honest_resp, hinv.simBlinded_prop⟩
    · have h1 : i = 1 := by omega
      subst h1
      cases x with
      | params | poll | serverEval _ | allow =>
        supp_cases hm [idealFnHandler, hi, h0]
        exact hinv
      | eval inp =>
        cases hp : st.pending with
        | some _ =>
          supp_cases hm [idealFnHandler, hi, h0, hp]
          exact hinv
        | none =>
          supp_cases hm [idealFnHandler, hi, h0, hp]
          refine ⟨fun h => absurd h hi, fun h01 => ⟨(hinv.honest_resp h01).1, fun b hb => ?_⟩,
            fun sb hb => ?_⟩
          · have := ((hinv.honest_resp h01).2 b hb).2.2.1
            simp [hp] at this
          · have := (hinv.simBlinded_prop sb hb).1
            simp [hp] at this

private theorem idealU_keep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (g : IdealGhost F d) (hinv : IdealUInv F C d g.st)
    (y : OPRFExecSpec F q × IdealGhost F d)
    (hy : y ∈ (idealGhostHandler F outBits κ C d k q g).support) :
    IdealUInv F C d y.2.st := by
  supp_cases hy [idealGhostHandler] with ⟨⟨r, st'⟩, hm, rfl⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact idealU_keep_inl F outBits κ C d k i x hinv hm
  · supp_cases hm [idealFnHandler]
    exact hinv
  · supp_cases hm [idealFnHandler] with ⟨st₁, hst₁, ⟨_, st₂⟩, hnet, _, rfl⟩
    exact idealU_keep_net F outBits κ C d k netQ (idealU_sync_inv F C d g.st hinv hst₁).1 hnet
  · by_cases hi : i ∈ C
    · supp_cases hm [idealFnHandler, hi] with ⟨st₁, hst₁, ⟨_, st₂⟩, hro, _, rfl⟩
      exact idealU_keep_ro F outBits κ C d k roQ (idealU_sync_inv F C d g.st hinv hst₁).1 hro
    · supp_cases hm [idealFnHandler, hi]
      exact hinv
  · supp_cases hm [idealFnHandler] with ⟨st₁, hst₁, ⟨_, st₂⟩, hro, _, rfl⟩
    exact idealU_keep_ro F outBits κ C d k roQ (idealU_sync_inv F C d g.st hinv hst₁).1 hro

/-- **Universal flagged ideal execution:** for every `C`, `d`, and `k`, `idealFnHandler` has the
exact same output law as `withBadFlag (unifiedStep F outBits κ C d k false)`. -/
theorem eval_idealFn_eq_unified (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) {α : Type}
    (P : ProbOracleComp (OPRFExecSpec F) α) :
    (ProbOracleComp.runWith (idealFnHandler F outBits κ C d k) P {}).map Prod.fst =
      (ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ C d k false))
        P ({}, false)).map Prod.fst := by
  have hmain := ProbOracleComp.runWith_map_fst_eq_of_ghost_kernel
    (idealFnHandler F outBits κ C d k) (idealGhostHandler F outBits κ C d k)
    (unifiedUnflagged F outBits κ C d k false) (fun g : IdealGhost F d => g.st)
    (idealUKernel F C d) (fun g : IdealGhost F d => IdealUInv F C d g.st) {} {} {} rfl
    ⟨fun _ => rfl, fun _ => ⟨fun _ => rfl, fun _ h => nomatch h⟩, fun _ h => nomatch h⟩
    (fun _ _ => PMF.map_map_eq_self _ fun ⟨_, _⟩ => rfl)
    (fun q g hg r g' hy => idealU_keep F outBits κ C d k q g hg (r, g') hy)
    (fun q g hg => idealU_step F outBits κ C d k q g hg)
    (by simp only [idealUKernel, pendingDist, preH1, RandomOracle.answerList, PMF.pure_bind,
      PMF.pure_map, ite_self])
    P
  have hflag := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_withBadFlag_map_fst
    (unifiedStep F outBits κ C d k false) (unifiedUnflagged F outBits κ C d k false)
    (fun _ _ => rfl) P {} false)
  rw [PMF.map_comp] at hflag
  rw [hmain, ← hflag]
  rfl

end Cslib.Crypto.Protocols.UC.OPRF

end
