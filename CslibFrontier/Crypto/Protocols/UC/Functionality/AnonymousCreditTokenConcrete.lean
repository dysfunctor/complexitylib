/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken.Core
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.ZeroError
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete UC Security Bounds and Passive Monitor Invariants for `fact`

This module is **original library infrastructure** (no cited theorem from a paper) equipping the
ideal anonymous credit token functionality `fact`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditToken/Core.lean`) with concrete
UC security bounds in `Game.IndistinguishableWithin` and `Game.SuccWithin`:

1. **Passive invariant monitoring and conservation/range preservation:** `factMonitor` matches
   `fact` identically in closed UC execution (`eval_exec_factMonitor_eq_fact`,
   `factMonitor_indistinguishableWithin`) while recording any violation of credit conservation
   (`totalSpent ≤ totalGranted`, `totalSpent + totalOutstanding = totalGranted`), `(V4)` note range
   bounds (`< maxCredit κ`), unique note handles, issuer-acceptance `spendRefund` live-note
   consumption and conflict clearing (`spendRefundConsumed`), or backdoor `deliverSpend`
   finalization from a decided spend with a matching undelivered change note
   (`deliverSpendSettled`). Lifting `ACTState.Inv` through `execMachine`
   (`execMachine_fact_inv`) gives `0` violation probability (`factMonitor_safety_succWithin`).
2. **Concrete honest-client sequential post-finalization double-spend impossibility
   (`fact_honestClient_seqDoubleSpend_succWithin`):**
   for a stateful 3-phase adversary (`ACTDoubleSpendAdv n AdvQ AdvR St₁ St₂`) whose `prep` phase
   commits upfront to `(noteId, ctx₁, debit₁, ctx₂, debit₂)` plus state `St₁`, passes state `St₂`
   from `settle₁` to `settle₂`, and has a single honest client `c` issue the second `.spendReq`
   only after polling `sid₁` once and observing `some (.spendResult (some _))`, no execution
   against `fact` can finalize both spends with `some _` (`Game.SuccWithin` with error `0` over
   arbitrary `{Resource}`, `Within`, `A`, `C`, `c`, `z`; when `c ∈ C ∨ c = 0`, `.spendReq` returns
   `none` and the game returns `false` trivially). Concurrent live-note `.spendReq` races and
   multi-client spends are not modeled by this experiment.
3. **Honest-client zero-issuance spend impossibility
   (`fact_honestClient_zeroIssueSpend_succWithin`):** when issuer `0 ∉ C` and `adv.prep κ z` never
   queries party `0` with `.issueDecide _ true` (`ACTProgNoIssueAccept`), no stateful 2-phase
   adversary (`ACTUnauthSpendAdv n AdvQ AdvR St`) can make honest client `c` finalize an accepted
   spend against `fact` (leaving `adv.settle` unconstrained; for `c ∈ C ∨ c = 0`, the game returns
   `false` trivially).
4. **Honest-issuer-observable corrupt-client zero-issuance unforgeability
   (`fact_issuerZeroIssueSpend_succWithin`):** for any static corruption set `C` with honest issuer
   `0 ∉ C` (including when all clients `c ∈ C` are corrupted), any program satisfying
   `ACTProgNoIssueAccept` leaves `queryParty 0 .pollPendingSpend` unable to observe any pending
   spend (`Game.SuccWithin` with error `0`).
5. **Honest-issuer-observable corrupt-client credit conservation / overspend impossibility
   (`fact_issuerOverspend_succWithin`):** for any static corruption set `C` with honest issuer
   `0 ∉ C` (including arbitrary corrupted clients `c ∈ C` pooling credentials via `queryAdv`), any
   stateful multi-round adversary whose rounds do not directly query party `0`
   (`ACTProgNoIssuerQuery`) cannot cause cumulative issuer-accepted debits to exceed cumulative
   issuer-authorized grants (`Game.SuccWithin` with error `0`).

Broken-variant `succProbability = 1` separations live in
`CslibFrontierTests.Crypto.UCAnonymousCreditToken`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ACTProtocol`,
  `Cslib.Crypto.Protocols.UC.actExecSpec`: protocol and execution-oracle abbreviations for `fact`.
* `Cslib.Crypto.Protocols.UC.ACTMonitorState`,
  `Cslib.Crypto.Protocols.UC.actStateSafe`,
  `Cslib.Crypto.Protocols.UC.spendRefundConsumed`,
  `Cslib.Crypto.Protocols.UC.deliverSpendSettled`,
  `Cslib.Crypto.Protocols.UC.factMonitorOnInput`,
  `Cslib.Crypto.Protocols.UC.factMonitorOnBackdoor`,
  `Cslib.Crypto.Protocols.UC.factMonitor`,
  `Cslib.Crypto.Protocols.UC.factMonitorGame`: passive invariant monitor and execution safety game.
* `Cslib.Crypto.Protocols.UC.ACTDoubleSpendParams`,
  `Cslib.Crypto.Protocols.UC.ACTDoubleSpendAdv`,
  `Cslib.Crypto.Protocols.UC.actDoubleSpendProgram`,
  `Cslib.Crypto.Protocols.UC.actDoubleSpendGame`: stateful 3-phase honest-client sequential
  post-finalization UC double-spend experiment with `prep`-committed parameters.
* `Cslib.Crypto.Protocols.UC.ACTNoIssueAcceptQuery`,
  `Cslib.Crypto.Protocols.UC.ACTProgNoIssueAccept`,
  `Cslib.Crypto.Protocols.UC.ACTUnauthSpendParams`,
  `Cslib.Crypto.Protocols.UC.ACTUnauthSpendAdv`,
  `Cslib.Crypto.Protocols.UC.actUnauthSpendProgram`,
  `Cslib.Crypto.Protocols.UC.actUnauthSpendGame`: stateful 2-phase honest-client zero-issuance
  spend experiment.
* `Cslib.Crypto.Protocols.UC.actIssuerZeroIssueSpendProgram`,
  `Cslib.Crypto.Protocols.UC.actIssuerZeroIssueSpendGame`: honest-issuer-observable zero-issuance
  spend experiment covering corrupted clients `c ∈ C`.
* `Cslib.Crypto.Protocols.UC.ACTNoIssuerQuery`,
  `Cslib.Crypto.Protocols.UC.ACTProgNoIssuerQuery`,
  `Cslib.Crypto.Protocols.UC.ACTIssuerAction`,
  `Cslib.Crypto.Protocols.UC.ACTIssuerStepOut`,
  `Cslib.Crypto.Protocols.UC.ACTIssuerOverspendAdv`,
  `Cslib.Crypto.Protocols.UC.actIssuerOverspendLoop`,
  `Cslib.Crypto.Protocols.UC.actIssuerOverspendProgram`,
  `Cslib.Crypto.Protocols.UC.actIssuerOverspendGame`: stateful multi-round honest-issuer-observable
  corrupt-client overspend experiment.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_factMonitor_eq_fact`,
  `Cslib.Crypto.Protocols.UC.factMonitor_indistinguishableWithin`: exact passive-monitor
  execution equivalence and `0` distinguishing advantage over arbitrary `{Resource}` and `Within`.
* `Cslib.Crypto.Protocols.UC.execMachine_fact_inv`,
  `Cslib.Crypto.Protocols.UC.factMonitorGame_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.factMonitor_safety_succWithin`: `ACTState.Inv` propagation and `0`
  monitor-violation probability over arbitrary `A`, `C`, `z`, `{Resource}`, and `Within`.
* `Cslib.Crypto.Protocols.UC.fact_honestClient_seqDoubleSpend_support_false`,
  `Cslib.Crypto.Protocols.UC.fact_honestClient_seqDoubleSpend_succWithin`: unconditional `0`-error
  honest-client sequential post-finalization double-spend prevention for `fact` against stateful
  3-phase adversaries.
* `Cslib.Crypto.Protocols.UC.fact_honestClient_zeroIssueSpend_support_false`,
  `Cslib.Crypto.Protocols.UC.fact_honestClient_zeroIssueSpend_succWithin`: `0`-error honest-client
  zero-issuance spend impossibility under honest issuer `0 ∉ C` against stateful 2-phase
  adversaries.
* `Cslib.Crypto.Protocols.UC.fact_issuerZeroIssueSpend_support_false`,
  `Cslib.Crypto.Protocols.UC.fact_issuerZeroIssueSpend_succWithin`: `0`-error
  honest-issuer-observable zero-issuance spend impossibility across arbitrary `C` with `0 ∉ C`
  (including corrupted clients `c ∈ C`).
* `Cslib.Crypto.Protocols.UC.fact_issuerOverspend_support_false`,
  `Cslib.Crypto.Protocols.UC.fact_issuerOverspend_succWithin`: `0`-error honest-issuer-observable
  credit conservation (no accepted debit exceeding granted credit) across arbitrary `C` with
  `0 ∉ C` (including corrupted clients `c ∈ C`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample)
open scoped NNReal

/-! ### Common abbreviations and shared `execMachine` helpers -/

/-- Protocol signature of the `(n + 1)`-party ideal anonymous credit token functionality. -/
abbrev ACTProtocol (n : ℕ) :=
  Protocol (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)

/-- Execution oracle interface seen by environments interacting with an `ACTProtocol n`. -/
abbrev actExecSpec (n : ℕ) (AdvQ AdvR : Type) :=
  execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR

private theorem false_of_runFrom_pure_mem_support {n : ℕ}
    {In Out BackQ BackR AdvQ AdvR : Type}
    (π : Protocol n In Out BackQ BackR) (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (st : (execMachine π A κ C).State) {b : Bool} {st' : (execMachine π A κ C).State}
    (h : (b, st') ∈ (closeEval ((execMachine π A κ C).runFrom (pure false) st)).support) :
    b = false := by
  uc_norm [PMF.mem_support_pure_iff] at h
  exact (Prod.mk.inj h).1

private theorem mem_support_execMachine_bind {n : ℕ} {In Out BackQ BackR AdvQ AdvR α β : Type}
    {π : Protocol n In Out BackQ BackR} {A : ExecAdversary n In Out BackQ BackR AdvQ AdvR}
    {κ : ℕ} {C : Finset (Fin n)} {p : ProbOracleComp (execSpec n In Out AdvQ AdvR) α}
    {k : α → ProbOracleComp (execSpec n In Out AdvQ AdvR) β}
    {st stFin : (execMachine π A κ C).State} {b : β}
    (h : (b, stFin) ∈ (closeEval ((execMachine π A κ C).runFrom (p >>= k) st)).support) :
    ∃ a st', (a, st') ∈ (closeEval ((execMachine π A κ C).runFrom p st)).support ∧
      (b, stFin) ∈ (closeEval ((execMachine π A κ C).runFrom (k a) st')).support := by
  rw [Machine.runFrom_bind, closeEval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨⟨a, st'⟩, hp, hk⟩ := h
  exact ⟨a, st', hp, hk⟩

private theorem set_preserves_fin {α : Type} {P : α → Prop} {l : List α} {idx k : ℕ} {e₀ e₁ : α}
    (hget : l[idx]? = some e₀) (hfin : ∃ e, l[k]? = some e ∧ P e) (hnot : ¬ P e₀) :
    ∃ e, (l.set idx e₁)[k]? = some e ∧ P e := by
  obtain ⟨e, he, hph⟩ := hfin
  have hne : idx ≠ k := fun h => hnot ((Option.some.inj (hget.symm.trans (h ▸ he))) ▸ hph)
  exact ⟨e, by rwa [List.getElem?_set_ne hne], hph⟩

private theorem noteOf_eq_some_mem_ids {n : ℕ} {s : ACTState n} {c : Fin (n + 1)}
    {noteId : ℕ} {ctx : List Bool} {nt : ACTNote n}
    (h : s.noteOf c noteId ctx = some nt) : noteId ∈ s.notes.map ACTNote.id := by
  obtain ⟨⟨nt', idx⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hget, -, rfl, -, -⟩ := findACTNoteIdx_eq_some_spec hf
  exact List.mem_map.2 ⟨nt', List.mem_of_getElem? hget, rfl⟩

private theorem not_mem_ids_noteOf_eq_none {n : ℕ} {s : ACTState n} {c : Fin (n + 1)}
    {noteId : ℕ} {ctx : List Bool} (h : noteId ∉ s.notes.map ACTNote.id) :
    s.noteOf c noteId ctx = none := by
  cases hn : s.noteOf c noteId ctx with
  | none => rfl
  | some nt => exact False.elim (h (noteOf_eq_some_mem_ids hn))

/-! ### Passive invariant monitor for `fact` -/

/-- State of the passive invariant monitor `factMonitor` over `ACTState n`. -/
structure ACTMonitorState (n : ℕ) : Type where
  /-- Underlying `fact` state. -/
  act : ACTState n
  /-- Violation latch triggered if conservation, `(V4)` range bounds, handle uniqueness, or
  issuer-acceptance `spendRefund` consumption fail on any step. -/
  violated : Bool := false

/-- Computable boolean invariant check corresponding to the conservation, `(V4)` range, and
handle-uniqueness fields of `ACTState.Inv`. -/
@[expose] def actStateSafe {n : ℕ} (maxCredit : ℕ → ℕ) (s : ACTState n) : Bool :=
  decide (s.totalSpent + s.totalOutstanding = s.totalGranted) &&
    decide (s.totalSpent ≤ s.totalGranted) &&
    s.notes.all (fun note =>
      decide (note.credit < maxCredit s.secParam ∧ note.refund < maxCredit s.secParam)) &&
    decide (s.notes.map ACTNote.id).Nodup

/-- Computable post-step check ensuring issuer `0`'s accepted `spendRefund sid (some r)` requires
a live pre-state note `(s.noteOf client noteId ctx).isSome`, atomically consumes `noteId` from
`notes`, clears any conflicting `.pending` spend targeting `noteId`, and never jumps illegally
from `none`, `.pending`, `.decided none`, or `.finalized _` into `.decided (some _)` or
`.finalized (some _)`. -/
@[expose] def spendRefundConsumed {n : ℕ} (i : Fin (n + 1)) (x : ACTInput)
    (s s' : ACTState n) : Bool :=
  if i = 0 then
    match x with
    | .spendRefund sid (some _) =>
      match s.spendReqs[sid]?, s'.spendReqs[sid]? with
      | some { phase := .pending noteId ctx _, client },
        some { phase := .decided (some _) _ _, .. } =>
        (s.noteOf client noteId ctx).isSome &&
          decide (noteId ∉ s'.notes.map ACTNote.id) &&
          s'.spendReqs.all fun e =>
            match e.phase with
            | .pending nid _ _ => nid != noteId
            | _ => true
      | some e, some e' =>
        match e'.phase with
        | .decided (some _) _ _ | .finalized (some _) => decide (e = e')
        | _ => true
      | none, some e' =>
        match e'.phase with
        | .decided (some _) _ _ | .finalized (some _) => false
        | _ => true
      | _, none => true
    | _ => true
  else true

/-- Computable post-step check ensuring backdoor `deliverSpend sid` finalizes to
`.finalized (some res')` only from a matching `.decided (some r)` entry with a pre-state
undelivered change note `chg` (handle `2 * sid + 1`) that is marked delivered in `s'` (no
undelivered `2 * sid + 1` remaining and `{ chg with delivered := true } ∈ s'.notes`), or as an
unchanged no-op on an already-finalized entry. -/
@[expose] def deliverSpendSettled {n : ℕ} (q : ACTBackQ) (s s' : ACTState n) : Bool :=
  match q with
  | .deliverSpend sid =>
    match s.spendReqs[sid]?, s'.spendReqs[sid]? with
    | some { phase := .decided (some r) _ _, client },
      some { phase := .finalized (some res'), client := client' } =>
      match findUndeliveredACTNoteIdx s.notes (2 * sid + 1) with
      | some (chg, _) =>
        decide (res' = ⟨2 * sid + 1, r⟩ ∧ client' = client) &&
          (findUndeliveredACTNoteIdx s'.notes (2 * sid + 1)).isNone &&
          decide ({ chg with delivered := true } ∈ s'.notes)
      | none => false
    | some e, some e' =>
      match e'.phase with
      | .finalized (some _) => decide (e = e')
      | _ => true
    | none, some { phase := .finalized (some _), .. } => false
    | _, _ => true
  | _ => true

/-- Party input step of `factMonitor`, running `factOnInput` identically while checking
`actStateSafe` and atomic note consumption on `spendRefund`. -/
@[expose] def factMonitorOnInput {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (i : Fin (n + 1)) (x : ACTInput) (st : ACTMonitorState n) :
    Option (ACTOutput n) × ACTMonitorState n :=
  let (out, act') := factOnInput maxCredit ctxBound i x st.act
  (out, {
    act := act'
    violated := st.violated || !actStateSafe maxCredit act' ||
      !spendRefundConsumed i x st.act act' })

/-- Backdoor step of `factMonitor`, running `factOnBackdoor` identically while checking
`actStateSafe` and `deliverSpendSettled`. -/
@[expose] def factMonitorOnBackdoor {n : ℕ} (maxCredit : ℕ → ℕ)
    (q : ACTBackQ) (st : ACTMonitorState n) : ACTBackR n × ACTMonitorState n :=
  let (resp, act') := factOnBackdoor maxCredit q st.act
  (resp, {
    act := act'
    violated := st.violated || !actStateSafe maxCredit act' ||
      !deliverSpendSettled q st.act act' })

/-- Passive monitoring wrapper around `fact` recording any violation of conservation, `(V4)`
range bounds, handle uniqueness, or single-use `spendRefund` consumption. -/
@[expose] def factMonitor (n : ℕ) (maxCredit ctxBound : ℕ → ℕ) :
    IdealFunctionality (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) where
  State := ACTMonitorState n
  init := fun κ C => pure { act := ({ secParam := κ, corrupt := C } : ACTState n) }
  onInput := fun i x => StateT.mk fun st => pure (factMonitorOnInput maxCredit ctxBound i x st)
  onBackdoor := fun q => StateT.mk fun st => pure (factMonitorOnBackdoor maxCredit q st)

/-- Exact execution equivalence between the passive monitor `factMonitor` and `fact` for all
adversaries `A`, corruption sets `C`, environments `Z`, security parameters `κ`, and inputs `z`. -/
theorem eval_exec_factMonitor_eq_fact {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (Z : Environment (n + 1) ACTInput (ACTOutput n) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (factMonitor n maxCredit ctxBound).toProtocol A C Z κ z).eval =
      (exec (fact n maxCredit ctxBound).toProtocol A C Z κ z).eval :=
  congrArg ProbComp.eval (exec_eq_of_protocol_map_state
    (factMonitor n maxCredit ctxBound).toProtocol (fact n maxCredit ctxBound).toProtocol
    A C Z κ z ACTMonitorState.act (by simp [factMonitor, fact, IdealFunctionality.toProtocol])
    fun q s => by
      rcases q with ⟨j, x⟩ | bq <;>
        simp [factMonitor, fact, IdealFunctionality.toProtocol, factMonitorOnInput,
          factMonitorOnBackdoor, StateT.run, ProbOracleComp.sample_pure])

/-- Zero distinguishing advantage between `factMonitor` and `fact` over arbitrary `{Resource}`
and `Within` in `Game.IndistinguishableWithin`. -/
theorem factMonitor_indistinguishableWithin {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (Within : ℕ → Resource → Environment (n + 1) ACTInput (ACTOutput n) AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (factMonitor n maxCredit ctxBound).toProtocol A C Z κ z).eval)
      (fun Z κ => (exec (fact n maxCredit ctxBound).toProtocol A C Z κ z).eval)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  dsimp only
  rw [eval_exec_factMonitor_eq_fact maxCredit ctxBound A C Z κ z, Game.advantage_self]

/-- Lifting `ACTState.Inv` and `secParam = κ` through arbitrary `execMachine` executions against
`fact`. -/
theorem execMachine_fact_inv {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) {AdvQ AdvR α : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1)))
    (prog : ProbOracleComp (actExecSpec n AdvQ AdvR) α)
    {st₀ : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State}
    (hs : st₀.2.Inv maxCredit ∧ st₀.2.secParam = κ)
    {a : α} {stFin : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State}
    (hx : (a, stFin) ∈ (closeEval
      ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom prog st₀)).support) :
    stFin.2.Inv maxCredit ∧ stFin.2.secParam = κ := by
  refine execMachine_ideal_inv_of_pure (fact n maxCredit ctxBound) A κ C
    (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun s => s.Inv maxCredit ∧ s.secParam = κ)
    (fun j y s ⟨hInv, hsec⟩ => ⟨hInv.onInput j y, by
      rcases factOnInput_snd_cases maxCredit ctxBound j y s with
        h | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> simp [h, hsec]⟩)
    (fun q s ⟨hInv, hsec⟩ => ⟨hInv.onBackdoor q, by
      rcases factOnBackdoor_snd_cases maxCredit q s with
        h | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩ <;>
        simp [h, hsec]⟩)
    prog hs hx

private theorem actStateSafe_of_inv {n : ℕ} {maxCredit : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) : actStateSafe maxCredit s = true := by
  simp only [actStateSafe, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨h.conserves, h.spent_le_granted⟩, fun note hn => h.bounded note hn⟩, h.nodupIds⟩

private theorem spendRefundConsumed_of_inv {n : ℕ} {maxCredit ctxBound : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) (i : Fin (n + 1)) (x : ACTInput) :
    spendRefundConsumed i x s (factOnInput maxCredit ctxBound i x s).2 = true := by
  rcases factOnInput_snd_cases maxCredit ctxBound i x s with
    hs | ⟨_, _, _, _, _, _, rfl, _, _⟩ |
    ⟨rfl, sid, r, nid, ctx, d, cl, old, idx, rfl, hreq, hf, hcan, hr, hs⟩ |
    ⟨_, _, _, _, _, _, rfl, _, _⟩ | ⟨rfl, sid, r, _, _, _, _, rfl, hreq, hs⟩ |
    ⟨hi, _, _, _, _⟩ | ⟨hi, _, _, _, _, _⟩
  · rw [hs]
    rcases eq_or_ne i 0 with rfl | hi
    · rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨sid, _ | r⟩ <;> try rfl
      dsimp only [spendRefundConsumed]
      simp only [↓reduceIte]
      rcases s.spendReqs[sid]? with _ | ⟨⟨_, _, _⟩ | ⟨_ | _, _, _⟩ | ⟨_ | _⟩, _⟩ <;>
        simp [decide_true]
    · simp [spendRefundConsumed, hi]
  · simp [spendRefundConsumed]
  · obtain ⟨hnotMem, -, hnoPend, -⟩ :=
      h.spendRefund_consumes_note (ctxBound := ctxBound) hreq hf hcan hr
    have hdec : (resolveConflictingSpends (s.spendReqs.set sid ⟨.decided (some r) ctx d, cl⟩)
        nid)[sid]? = some ⟨.decided (some r) ctx d, cl⟩ := by
      rw [resolveConflictingSpends, List.getElem?_map,
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp hreq).1]
      rfl
    rw [hs] at hnotMem hnoPend ⊢
    simp only [spendRefundConsumed, ↓reduceIte, hreq, hdec, ACTState.noteOf, hf,
      Option.map_some, Option.isSome_some, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    refine ⟨hnotMem, fun e he => ?_⟩
    cases hpe : e.phase with
    | pending nid' c' d' =>
      simpa [bne_iff_ne] using fun (heq : nid' = nid) => hnoPend e he c' d' (heq ▸ hpe)
    | decided _ _ _ | finalized _ => rfl
  · simp [spendRefundConsumed]
  · rw [hs]
    simp only [spendRefundConsumed, ↓reduceIte, hreq,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp hreq).1]
  · simp [spendRefundConsumed, hi]
  · simp [spendRefundConsumed, hi]

private theorem findUndelivered_set_delivered_none {n : ℕ} {notes : List (ACTNote n)}
    (hnd : (notes.map ACTNote.id).Nodup) {nid idx : ℕ} {chg : ACTNote n}
    (hf : findUndeliveredACTNoteIdx notes nid = some (chg, idx)) :
    findUndeliveredACTNoteIdx (notes.set idx { chg with delivered := true }) nid = none := by
  obtain ⟨hget, -, hid⟩ := findUndeliveredACTNoteIdx_eq_some_spec hf
  obtain ⟨hlt, hchgeq⟩ := List.getElem?_eq_some_iff.mp hget
  cases h2 : findUndeliveredACTNoteIdx (notes.set idx { chg with delivered := true }) nid with
  | none => rfl
  | some p =>
    obtain ⟨hjget, hjdel, hjid⟩ := findUndeliveredACTNoteIdx_eq_some_spec h2
    obtain ⟨hjlt, hjval⟩ := List.getElem?_eq_some_iff.mp hjget
    rcases eq_or_ne p.2 idx with rfl | hne
    · exact Bool.noConfusion
        ((List.getElem_set_self (by simpa using hjlt)).symm.trans hjval ▸ hjdel)
    · rw [List.getElem_set_ne (Ne.symm hne)] at hjval
      exact (hne ((List.Nodup.getElem_inj_iff hnd).mp (show (notes.map ACTNote.id)[p.2]'(by
        simpa using hjlt) = (notes.map ACTNote.id)[idx]'(by simpa using hlt) by
        simp only [List.getElem_map, hjval, hchgeq, hjid, hid]))).elim

private theorem deliverSpendSettled_of_inv {n : ℕ} {maxCredit : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) (q : ACTBackQ) :
    deliverSpendSettled q s (factOnBackdoor maxCredit q s).2 = true := by
  rcases factOnBackdoor_snd_cases maxCredit q s with
    hs | ⟨_, _, _, _, rfl, _, _, _, _⟩ | ⟨_, _, _, _, _, rfl, _, _⟩ |
    ⟨sid, r, ctx, d, cl, chg, idx, rfl, hreq, hf, hs⟩ | ⟨sid, r?, ctx, d, cl, rfl, hreq, hs⟩ <;>
    try rfl
  · rcases q with _ | _ | sid <;> try rfl
    rw [hs]
    dsimp only [deliverSpendSettled]
    rcases s.spendReqs[sid]? with _ | ⟨⟨_, _, _⟩ | ⟨_ | _, _, _⟩ | ⟨_ | _⟩, _⟩ <;> simp
  · simp [hs, deliverSpendSettled, hreq, hf, findUndelivered_set_delivered_none h.nodupIds hf,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp hreq).1,
      List.mem_of_getElem? (List.getElem?_set_self
        (List.getElem?_eq_some_iff.mp (findUndeliveredACTNoteIdx_eq_some_spec hf).1).1)]
  · simp [hs, deliverSpendSettled, hreq,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp hreq).1]

/-- Concrete monitoring game running an arbitrary environment program against `factMonitor` and
returning whether any invariant violation occurred. -/
@[expose] noncomputable def factMonitorGame {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (prog : ℕ → List Bool → ProbOracleComp (actExecSpec n AdvQ AdvR) Unit) (κ : ℕ) : Game :=
  (closeEval (ProbOracleComp.sample
    (execMachine (factMonitor n maxCredit ctxBound).toProtocol A κ C).init >>= fun st₀ =>
    (execMachine (factMonitor n maxCredit ctxBound).toProtocol A κ C).runFrom
      (prog κ z) st₀)).map fun (_, _, st) => st.violated

/-- Passive monitoring over `fact` never observes a violation, evaluating identically to
`PMF.pure false` for every adversary `A`, corruption set `C`, and program `prog`. -/
theorem factMonitorGame_eq_pure_false {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (prog : ℕ → List Bool → ProbOracleComp (actExecSpec n AdvQ AdvR) Unit) (κ : ℕ) :
    factMonitorGame maxCredit ctxBound A C z prog κ = PMF.pure false := by
  simp only [factMonitorGame, closeEval_bind, closeEval_sample, PMF.map_bind]
  refine execMachine_ideal_obs_eq_pure_false_of_inv
    (factMonitor n maxCredit ctxBound) A κ C (prog κ z) ACTMonitorState.violated
    (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun st => st.act.Inv maxCredit ∧ st.violated = false)
    (fun st₀ hst₀ => by
      rw [mem_support_execMachine_ideal_init_of_pure
        (F := factMonitor n maxCredit ctxBound) rfl hst₀]
      exact ⟨ACTState.inv_init maxCredit κ C, rfl⟩)
    (fun j y st ⟨hInv, hv⟩ =>
      ⟨hInv.onInput j y, by
        simp [factMonitorOnInput, hv, actStateSafe_of_inv (hInv.onInput j y),
          spendRefundConsumed_of_inv hInv j y]⟩)
    (fun q st ⟨hInv, hv⟩ =>
      ⟨hInv.onBackdoor q, by
        simp [factMonitorOnBackdoor, hv, actStateSafe_of_inv (hInv.onBackdoor q),
          deliverSpendSettled_of_inv hInv q]⟩)
    fun _ h => h.2

/-- Zero invariant-violation probability for `factMonitor` over arbitrary `{Resource}`, `Within`,
`A`, `C`, and `z`. -/
theorem factMonitor_safety_succWithin {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (actExecSpec n AdvQ AdvR) Unit) → Prop) :
    Game.SuccWithin (factMonitorGame maxCredit ctxBound A C z) Within (fun _ _ => 0) := by
  intro κ _ prog _
  rw [factMonitorGame_eq_pure_false, Game.succProbability_pure_false]

/-! ### Concrete sequential post-finalization double-spend prevention -/

/-- First and second spend parameters committed upfront by `ACTDoubleSpendAdv.prep` before
sequential settlement, together with private inter-phase state carried to `settle₁`. -/
structure ACTDoubleSpendParams (St : Type) : Type where
  /-- Handle of the target note in both spend attempts. -/
  noteId : ℕ
  /-- Context byte string for the first spend request. -/
  ctx₁ : List Bool
  /-- Debit amount for the first spend request. -/
  debit₁ : ℕ
  /-- Context byte string for the second spend request. -/
  ctx₂ : List Bool
  /-- Debit amount for the second spend request. -/
  debit₂ : ℕ
  /-- Private inter-phase state carried from `prep` into `settle₁`. -/
  state : St
  deriving DecidableEq, Repr

/-- Stateful three-phase UC adversary for the honest-client sequential post-finalization
re-spending experiment around client `c`, committing `(noteId, ctx₁, debit₁, ctx₂, debit₂)` and
state `St₁` in `prep`, passing state `St₂` from `settle₁` into `settle₂` alongside the first
spend receipt `ACTSpendResult`, and driving settlement of `sid₁` and `sid₂`. -/
structure ACTDoubleSpendAdv (n : ℕ) (AdvQ AdvR St₁ St₂ : Type) : Type where
  /-- Phase 1: interact with the protocol and output spend parameters plus state `St₁`. -/
  prep : ℕ → List Bool → ProbOracleComp (actExecSpec n AdvQ AdvR) (ACTDoubleSpendParams St₁)
  /-- Phase 2: settle or manipulate the first spend request `sid₁` given `St₁`, returning `St₂`. -/
  settle₁ : ℕ → List Bool → St₁ → ℕ → ProbOracleComp (actExecSpec n AdvQ AdvR) St₂
  /-- Phase 3: settle or manipulate the second spend request `sid₂` given `St₂` and the first
  finalized spend receipt. -/
  settle₂ : ℕ → List Bool → St₂ → ACTSpendResult → ℕ →
    ProbOracleComp (actExecSpec n AdvQ AdvR) Unit

/-- Sequential post-finalization UC double-spend experiment around honest client `c`: `c` submits
the first spend request from `adv.prep`, lets `adv.settle₁` run with `params.state`, polls `sid₁`
once, checking that it finalized with `some _`, and only then issues the second `.spendReq` for the
same `noteId`, letting `adv.settle₂` run with `settle₁`'s carried state and first spend receipt,
succeeding iff both finalize with `some _`. When `c ∈ C ∨ c = 0`, `.spendReq` returns `none` and
the experiment outputs `false` trivially. Concurrent overlapping `.spendReq` calls and multi-client
spends are not modeled by this game. -/
@[expose] def actDoubleSpendProgram {n : ℕ} {AdvQ AdvR St₁ St₂ : Type} (c : Fin (n + 1)) (κ : ℕ)
    (z : List Bool) (adv : ACTDoubleSpendAdv n AdvQ AdvR St₁ St₂) :
    ProbOracleComp (actExecSpec n AdvQ AdvR) Bool := do
  let params ← adv.prep κ z
  let out₁ ← queryParty c (.spendReq params.noteId params.ctx₁ params.debit₁)
  match out₁ with
  | some (.spendId sid₁) =>
    let st₂ ← adv.settle₁ κ z params.state sid₁
    let res₁ ← queryParty c (.pollSpend sid₁)
    match res₁ with
    | some (.spendResult (some r₁)) =>
      let out₂ ← queryParty c (.spendReq params.noteId params.ctx₂ params.debit₂)
      match out₂ with
      | some (.spendId sid₂) =>
        adv.settle₂ κ z st₂ r₁ sid₂
        let res₂ ← queryParty c (.pollSpend sid₂)
        match res₂ with
        | some (.spendResult (some _)) => return true
        | _ => return false
      | _ => return false
    | _ => return false
  | _ => return false

/-- Evaluated sequential post-finalization UC double-spend game for an arbitrary ACT protocol
`π`. -/
@[expose] noncomputable def actDoubleSpendGame {n : ℕ} {AdvQ AdvR St₁ St₂ : Type}
    (π : ACTProtocol n)
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) (z : List Bool)
    (adv : ACTDoubleSpendAdv n AdvQ AdvR St₁ St₂) (κ : ℕ) : Game :=
  ((execMachine π A κ C).run (actDoubleSpendProgram c κ z adv)).eval

private def DoubleSpendSidOk {n : ℕ} (noteId : ℕ) (c : Fin (n + 1)) (s : ACTState n) :
    Option (ACTSpendEntry n) → Prop
  | some { phase := .pending nd _ _, client := c' } => nd = noteId ∧ c' = c
  | some { phase := .decided (some _) _ _, client := c' } =>
    c' = c ∧ noteId ∉ s.notes.map ACTNote.id
  | some { phase := .decided none _ _, client := c' } => c' = c
  | some { phase := .finalized none, client := c' } => c' = c
  | some { phase := .finalized (some _), client := c' } =>
    c' = c ∧ noteId ∉ s.notes.map ACTNote.id
  | none => False

private def DoubleSpendTrack {n : ℕ} (maxCredit : ℕ → ℕ) (noteId sid₁ : ℕ)
    (c : Fin (n + 1)) (s : ACTState n) : Prop :=
  s.Inv maxCredit ∧
    (∀ r, noteId = 2 * r →
      ∃ e, s.issueReqs[r]? = some e ∧ ∃ nid?, e.phase = .finalized nid?) ∧
    (∀ k, noteId = 2 * k + 1 →
      ∃ e, s.spendReqs[k]? = some e ∧ ∀ nd c d, e.phase ≠ .pending nd c d) ∧
    DoubleSpendSidOk noteId c s s.spendReqs[sid₁]?

private theorem doubleSpendSidOk_of_notes {n : ℕ} {noteId : ℕ} {c : Fin (n + 1)}
    {s s' : ACTState n} {entry? : Option (ACTSpendEntry n)}
    (hSid : DoubleSpendSidOk noteId c s entry?)
    (hnotes : noteId ∈ s'.notes.map ACTNote.id → noteId ∈ s.notes.map ACTNote.id) :
    DoubleSpendSidOk noteId c s' entry? := by
  rcases entry? with _ | ⟨_ | (_ | _) | (_ | _), _⟩ <;>
    simp only [DoubleSpendSidOk] at hSid ⊢
  · exact hSid
  · exact hSid
  · exact ⟨hSid.1, fun hm => hSid.2 (hnotes hm)⟩
  · exact hSid
  · exact ⟨hSid.1, fun hm => hSid.2 (hnotes hm)⟩

private theorem doubleSpendTrack_set_pending_nonPending {n : ℕ} {maxCredit : ℕ → ℕ}
    {noteId sid₁ sid nd db : ℕ} {ct : List Bool} {c cl : Fin (n + 1)} {ph : ACTSpendPhase}
    {s : ACTState n} (hInv : ({ s with spendReqs := s.spendReqs.set sid ⟨ph, cl⟩ }).Inv maxCredit)
    (hIssFin : ∀ r, noteId = 2 * r →
      ∃ e, s.issueReqs[r]? = some e ∧ ∃ nid?, e.phase = .finalized nid?)
    (hChgNP : ∀ k, noteId = 2 * k + 1 →
      ∃ e, s.spendReqs[k]? = some e ∧ ∀ nd c d, e.phase ≠ .pending nd c d)
    (hSid : DoubleSpendSidOk noteId c s s.spendReqs[sid₁]?)
    (he : s.spendReqs[sid]? = some ⟨.pending nd ct db, cl⟩)
    (hph : ∀ {cl'}, cl' = c → DoubleSpendSidOk noteId c s (some ⟨ph, cl'⟩)) :
    DoubleSpendTrack maxCredit noteId sid₁ c
      { s with spendReqs := s.spendReqs.set sid ⟨ph, cl⟩ } := by
  refine ⟨hInv, hIssFin,
    fun k hk => set_preserves_fin he (hChgNP k hk) (fun hnp => hnp nd ct db rfl), ?_⟩
  rcases eq_or_ne sid sid₁ with rfl | hne
  · simp only [he, DoubleSpendSidOk] at hSid
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp he).1]
    exact hph hSid.2
  · rwa [List.getElem?_set_ne hne]

private theorem doubleSpendTrack_set_finalized {n : ℕ} {maxCredit : ℕ → ℕ}
    {noteId sid₁ sid : ℕ} {c cl : Fin (n + 1)} {res? : Option ACTSpendResult}
    {old : ACTSpendEntry n} {s s' : ACTState n}
    (hInv : s'.Inv maxCredit) (hIss : s'.issueReqs = s.issueReqs)
    (hReqs : s'.spendReqs = s.spendReqs.set sid ⟨.finalized res?, cl⟩)
    (hIds : s'.notes.map ACTNote.id = s.notes.map ACTNote.id)
    (hIssFin : ∀ r, noteId = 2 * r →
      ∃ e, s.issueReqs[r]? = some e ∧ ∃ nid?, e.phase = .finalized nid?)
    (hChgNP : ∀ k, noteId = 2 * k + 1 →
      ∃ e, s.spendReqs[k]? = some e ∧ ∀ nd c d, e.phase ≠ .pending nd c d)
    (hSid : DoubleSpendSidOk noteId c s s.spendReqs[sid₁]?)
    (he : s.spendReqs[sid]? = some old)
    (hRes : sid = sid₁ → DoubleSpendSidOk noteId c s' (some ⟨.finalized res?, cl⟩)) :
    DoubleSpendTrack maxCredit noteId sid₁ c s' := by
  refine ⟨hInv, hIss ▸ hIssFin, fun k hk => ?_, ?_⟩
  · rw [hReqs]
    rcases eq_or_ne k sid with rfl | hne
    · exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.mp he).1,
        fun _ _ _ hc => nomatch hc⟩
    · obtain ⟨e, hke, hnp⟩ := hChgNP k hk
      exact ⟨e, by rwa [List.getElem?_set_ne (Ne.symm hne)], hnp⟩
  · rw [hReqs]
    rcases eq_or_ne sid sid₁ with rfl | hne
    · rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp he).1]
      exact hRes rfl
    · rw [List.getElem?_set_ne hne]
      exact doubleSpendSidOk_of_notes hSid fun hm => hIds ▸ hm

private theorem doubleSpendTrack_onInput {n : ℕ} {maxCredit ctxBound : ℕ → ℕ}
    {noteId sid₁ : ℕ} {c : Fin (n + 1)} (j : Fin (n + 1)) (x : ACTInput) (s : ACTState n)
    (hs : DoubleSpendTrack maxCredit noteId sid₁ c s) :
    DoubleSpendTrack maxCredit noteId sid₁ c (factOnInput maxCredit ctxBound j x s).2 := by
  rcases hs with ⟨hInv, hIssFin, hChgNP, hSid⟩
  rcases factOnInput_snd_cases maxCredit ctxBound j x s with
    h | ⟨_, rid, acc, ctx, amt, cl, _, he, h⟩ |
    ⟨rfl, sid, r, nd, ct, db, cl, old, idx, rfl, he, hf, hcan, hr, h⟩ |
    ⟨_, sid, nd, ct, db, cl, _, he, h⟩ | ⟨_, sid, r, nd, ct, db, cl, _, he, h⟩ |
    ⟨_, ctx, amt, _, h⟩ | ⟨_, nd, ct, db, _, h⟩
  · exact h.symm ▸ ⟨hInv, hIssFin, hChgNP, hSid⟩
  · exact ⟨hInv.onInput j x, h.symm ▸ fun r hr => set_preserves_fin he (hIssFin r hr) (by simp),
      h.symm ▸ hChgNP, h.symm ▸ hSid⟩
  · refine ⟨hInv.onInput _ _, h.symm ▸ hIssFin, h.symm ▸ fun k hk =>
      let ⟨e, hke, hnp⟩ := set_preserves_fin he (hChgNP k hk) fun hnp => hnp nd ct db rfl
      ⟨e, notPending_resolveConflictingSpends _ nd k hke hnp, hnp⟩, h.symm ▸ ?_⟩
    rcases eq_or_ne sid sid₁ with rfl | hne
    · obtain ⟨rfl, rfl⟩ := by simpa only [he, DoubleSpendSidOk] using hSid
      have hcons := (hInv.spendRefund_consumes_note (ctxBound := ctxBound) he hf hcan hr).1
      rw [h] at hcons
      simpa only [resolveConflictingSpends, List.getElem?_map,
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp he).1, Option.map_some,
        DoubleSpendSidOk, true_and] using hcons
    · let newNote : ACTNote n :=
        ⟨2 * sid + 1, actOwnerOf s.corrupt cl, old.balance - db, r, ct, false⟩
      have hnotes : noteId ∈ (s.notes.set idx newNote).map ACTNote.id →
          noteId ∈ s.notes.map ACTNote.id := fun hm =>
        (List.mem_or_eq_of_mem_set (List.map_set ▸ hm)).elim id fun hId =>
          let ⟨_, hke, hnp⟩ := hChgNP sid hId
          (hnp nd ct db (congrArg ACTSpendEntry.phase (Option.some.inj (hke.symm.trans he)))).elim
      have hOk := doubleSpendSidOk_of_notes (s' := { s with notes := s.notes.set idx newNote })
        hSid hnotes
      simp only [resolveConflictingSpends, List.getElem?_map, List.getElem?_set_ne hne]
      rcases h1 : s.spendReqs[sid₁]? with _ | ⟨⟨u, _, _⟩ | _ | _, _⟩ <;>
        simp only [h1, Option.map_some, DoubleSpendSidOk] at hOk ⊢
      · split_ifs <;> simp [hOk]
      all_goals exact hOk
  · exact h.symm ▸ doubleSpendTrack_set_pending_nonPending (h ▸ hInv.onInput j x) hIssFin hChgNP
      hSid he id
  · exact h.symm ▸ doubleSpendTrack_set_pending_nonPending (h ▸ hInv.onInput j x) hIssFin hChgNP
      hSid he id
  · exact ⟨hInv.onInput j x, h.symm ▸ fun r hr => let ⟨e, hre, hph⟩ := hIssFin r hr
      ⟨e, by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hre).1], hph⟩,
      h.symm ▸ hChgNP, h.symm ▸ hSid⟩
  · refine ⟨hInv.onInput j x, h.symm ▸ hIssFin,
      h.symm ▸ fun k hk => let ⟨e, hke, hph⟩ := hChgNP k hk
        ⟨e, by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hke).1], hph⟩,
      h.symm ▸ ?_⟩
    rcases hreq : s.spendReqs[sid₁]? with _ | _
    · simp [hreq, DoubleSpendSidOk] at hSid
    · rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hreq).1]

private theorem doubleSpendTrack_onBackdoor {n : ℕ} {maxCredit : ℕ → ℕ}
    {noteId sid₁ : ℕ} {c : Fin (n + 1)} (q : ACTBackQ) (s : ACTState n)
    (hs : DoubleSpendTrack maxCredit noteId sid₁ c s) :
    DoubleSpendTrack maxCredit noteId sid₁ c (factOnBackdoor maxCredit q s).2 := by
  rcases hs with ⟨hInv, hIssFin, hChgNP, hSid⟩
  rcases factOnBackdoor_snd_cases maxCredit q s with h | ⟨rid, _, _, _, _, he, _, _, h⟩ |
    ⟨rid, _, _, _, _, _, he, h⟩ | ⟨sid, r, _, _, cl, chg, idx, _, he, hf, h⟩ |
    ⟨sid, r?, _, _, _, _, he, h⟩
  · exact h.symm ▸ ⟨hInv, hIssFin, hChgNP, hSid⟩
  · refine ⟨hInv.onBackdoor q,
      h.symm ▸ fun r hr => set_preserves_fin he (hIssFin r hr) (by simp),
      h.symm ▸ hChgNP, h.symm ▸ doubleSpendSidOk_of_notes hSid fun hm =>
        (List.mem_cons.1 (List.map_cons ▸ hm)).elim (fun hEq => by
          obtain ⟨_, hre, _, hph⟩ := hIssFin rid hEq
          cases (congrArg ACTIssueEntry.phase (Option.some.inj (he.symm.trans hre))).trans hph) id⟩
  · exact ⟨hInv.onBackdoor q, h.symm ▸ fun r hr => set_preserves_fin he (hIssFin r hr) (by simp),
      h.symm ▸ hChgNP, h.symm ▸ hSid⟩
  · have hmapId := ACTNote.map_id_set_delivered (findUndeliveredACTNoteIdx_eq_some_spec hf).1
    exact doubleSpendTrack_set_finalized (hInv.onBackdoor q) (by rw [h]) (by rw [h])
      (by simpa only [h] using hmapId) hIssFin hChgNP hSid he fun hEq => by
        simpa only [← hEq, he, h, DoubleSpendSidOk, hmapId] using hSid
  · exact doubleSpendTrack_set_finalized (hInv.onBackdoor q) (by rw [h]) (by rw [h]) (by rw [h])
      hIssFin hChgNP hSid he fun hEq => by
        cases r? <;> simp only [← hEq, he, DoubleSpendSidOk] at hSid ⊢ <;>
          first | exact hSid | exact hSid.1

private theorem spendReq_false_of_cont {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1))) (c : Fin (n + 1))
    (noteId : ℕ) (ctx : List Bool) (debit : ℕ)
    (k : Option (ACTOutput n) → ProbOracleComp (actExecSpec n AdvQ AdvR) Bool)
    (st₁ stFin : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State)
    {b : Bool}
    (hb : (b, stFin) ∈ (closeEval
      ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom
        (queryParty c (.spendReq noteId ctx debit) >>= k) st₁)).support)
    (hkNone : ∀ st', (b, stFin) ∈ (closeEval
      ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom
        (k none) st')).support → b = false)
    (hkSome : c ∉ C → c ≠ 0 → ctx.length ≤ ctxBound st₁.2.secParam →
      ∀ nt, st₁.2.noteOf c noteId ctx = some nt →
      nt.canSpend (maxCredit st₁.2.secParam) debit = true →
      ∀ st₂ : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State,
      st₂ = (st₁.1, { st₁.2 with spendReqs := st₁.2.spendReqs ++
        [{ phase := .pending noteId ctx debit, client := c }] }) →
      (b, stFin) ∈ (closeEval ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom
        (k (some (.spendId st₁.2.spendReqs.length))) st₂)).support →
      b = false) : b = false := by
  supp_cases hb [Machine.runFrom_bind, closeEval_bind] with ⟨⟨out, st₂⟩, hsp, hafter⟩
  dsimp only at hafter
  by_cases hc : c ∈ C
  · obtain ⟨rfl, rfl⟩ := mem_support_execMachine_queryParty_of_mem hc hsp
    exact hkNone _ hafter
  · obtain ⟨rfl, hst1, hst2⟩ := mem_support_execMachine_ideal_queryParty_of_pure
      (F := fact n maxCredit ctxBound)
      (r := (factOnInput maxCredit ctxBound c (.spendReq noteId ctx debit) st₁.2).1)
      (s' := (factOnInput maxCredit ctxBound c (.spendReq noteId ctx debit) st₁.2).2)
      hc rfl hsp
    have hst : st₂ = (st₁.1, (factOnInput maxCredit ctxBound c (.spendReq noteId ctx debit)
        st₁.2).2) := Prod.ext hst1 hst2
    rw [hst] at hafter
    have hnone (heq : factOnInput maxCredit ctxBound c (.spendReq noteId ctx debit) st₁.2 =
        ((none, st₁.2) : Option (ACTOutput n) × ACTState n)) : b = false :=
      hkNone _ (by rwa [heq] at hafter)
    rcases eq_or_ne c 0 with rfl | hc0
    · exact hnone (by simp [factOnInput])
    · by_cases hctx : ctx.length ≤ ctxBound st₁.2.secParam
      · cases hnote : st₁.2.noteOf c noteId ctx with
        | none => exact hnone (by simp [factOnInput, hc0, hctx, hnote])
        | some nt =>
          by_cases hcan : nt.canSpend (maxCredit st₁.2.secParam) debit = true
          · rw [show factOnInput maxCredit ctxBound c (.spendReq noteId ctx debit) st₁.2 =
              (some (.spendId st₁.2.spendReqs.length),
                { st₁.2 with spendReqs := st₁.2.spendReqs ++
                  [{ phase := .pending noteId ctx debit, client := c }] })
              by simp [factOnInput, hc0, hctx, hnote, hcan]] at hafter
            exact hkSome hc hc0 hctx nt hnote hcan _ rfl hafter
          · exact hnone (by simp [factOnInput, hc0, hctx, hnote, hcan])
      · exact hnone (by simp [factOnInput, hc0, hctx])

/-- Every supported outcome of the honest-client sequential post-finalization
`actDoubleSpendProgram` against `fact` is `false`. -/
theorem fact_honestClient_seqDoubleSpend_support_false {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR St₁ St₂ : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) (z : List Bool)
    (adv : ACTDoubleSpendAdv n AdvQ AdvR St₁ St₂) (κ : ℕ) {b : Bool}
    (hb : b ∈ (actDoubleSpendGame (fact n maxCredit ctxBound).toProtocol A C c z adv κ).support) :
    b = false := by
  obtain ⟨st₀, stFin, hst₀, _, hprog⟩ :=
    mem_support_execMachine_run_ideal_of_init_pure (F := fact n maxCredit ctxBound) rfl hb
  obtain ⟨params, st₁, hprep, hafter₁⟩ := mem_support_execMachine_bind hprog
  have hInv₁ := execMachine_fact_inv maxCredit ctxBound A κ C (adv.prep κ z)
    ⟨hst₀ ▸ ACTState.inv_init maxCredit κ C, hst₀ ▸ rfl⟩ hprep
  refine spendReq_false_of_cont maxCredit ctxBound A κ C c params.noteId params.ctx₁ params.debit₁ _
    st₁ stFin hafter₁ (fun _ h => false_of_runFrom_pure_mem_support _ A κ C _ h)
    fun hc hc0 hctx nt hnote hcan st₂ hst₂ hcont₁ => ?_
  obtain ⟨stAdv₂, st₃, hset₁, hpoll₁⟩ := mem_support_execMachine_bind hcont₁
  have hTrack₃ : DoubleSpendTrack maxCredit params.noteId st₁.2.spendReqs.length c st₃.2 :=
    execMachine_ideal_inv_of_pure (fact n maxCredit ctxBound) A κ C
      (fun _ _ _ => rfl) (fun _ _ => rfl) _
      (doubleSpendTrack_onInput · · ·) (doubleSpendTrack_onBackdoor · ·) _ (by
        rw [hst₂]
        have hmem := noteOf_eq_some_mem_ids hnote
        exact ⟨by simpa [factOnInput, hc0, hctx, hnote, hcan] using (hInv₁.1.onInput
            (ctxBound := ctxBound) c (.spendReq params.noteId params.ctx₁ params.debit₁)),
          fun r hr => let ⟨e, nid?, he, hph⟩ := hInv₁.1.issuedFinalized r (hr ▸ hmem)
            ⟨e, he, nid?, hph⟩,
          fun k hk => let ⟨e, he, hnp⟩ := hInv₁.1.changeNotPending k (hk ▸ hmem)
            ⟨e, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1, he], hnp⟩,
          by simp [DoubleSpendSidOk]⟩) hset₁
  obtain ⟨res₁, st₄, hq₁, hafter₂⟩ := mem_support_execMachine_bind hpoll₁
  obtain ⟨rfl, -, hst4⟩ := mem_support_execMachine_ideal_queryParty_of_pure
    (F := fact n maxCredit ctxBound)
    (r := (factOnInput maxCredit ctxBound c (.pollSpend st₁.2.spendReqs.length) st₃.2).1)
    (s' := (factOnInput maxCredit ctxBound c (.pollSpend st₁.2.spendReqs.length) st₃.2).2)
    hc rfl hq₁
  obtain ⟨_, _, _, hSid⟩ := hTrack₃
  rcases hreq : st₃.2.spendReqs[st₁.2.spendReqs.length]? with _ | ⟨_ | _ | (_ | res), c'⟩ <;>
    simp only [hreq, DoubleSpendSidOk] at hSid
  case some.finalized.some =>
    obtain ⟨hc', hDead⟩ := hSid
    rw [show factOnInput maxCredit ctxBound c (.pollSpend st₁.2.spendReqs.length) st₃.2 =
        ((some (.spendResult (some res)), st₃.2) : Option (ACTOutput n) × ACTState n) by
          simp [factOnInput, hc0, hreq, hc']] at hafter₂ hst4
    exact spendReq_false_of_cont maxCredit ctxBound A κ C c params.noteId params.ctx₂
      params.debit₂ _ _ stFin hafter₂ (fun _ h => false_of_runFrom_pure_mem_support _ A κ C _ h)
      fun _ _ _ _ hnote₂ _ _ _ _ => by
        cases (not_mem_ids_noteOf_eq_none hDead).symm.trans (hst4 ▸ hnote₂)
  case some.finalized.none =>
    rw [show (factOnInput maxCredit ctxBound c (.pollSpend st₁.2.spendReqs.length) st₃.2).1 =
      some (.spendResult none) by simp [factOnInput, hc0, hreq, hSid]] at hafter₂
    exact false_of_runFrom_pure_mem_support _ A κ C _ hafter₂
  all_goals
    rw [show (factOnInput maxCredit ctxBound c (.pollSpend st₁.2.spendReqs.length) st₃.2).1 =
      none by simp [factOnInput, hc0, hreq]] at hafter₂
    exact false_of_runFrom_pure_mem_support _ A κ C _ hafter₂

/-- Unconditional zero honest-client sequential post-finalization double-spend error for `fact` in
`Game.SuccWithin` over arbitrary adversaries `A`, stateful 3-phase environments, corruption sets
`C`, clients `c`, auxiliary words `z`, and `{Resource}` / `Within` (`c ∈ C ∨ c = 0` is trivial;
concurrent `.spendReq` races are not modeled). -/
theorem fact_honestClient_seqDoubleSpend_succWithin {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR St₁ St₂ : Type} {Resource : Type*}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) (z : List Bool)
    (Within : ℕ → Resource → ACTDoubleSpendAdv n AdvQ AdvR St₁ St₂ → Prop) :
    Game.SuccWithin (actDoubleSpendGame (fact n maxCredit ctxBound).toProtocol A C c z)
      Within (fun _ _ => 0) :=
  Game.succWithin_zero_of_support_false fun _ _ adv _ _ hb =>
    fact_honestClient_seqDoubleSpend_support_false maxCredit ctxBound A C c z adv _ hb

/-! ### Honest-client zero-issuance spend impossibility -/

/-- Query predicate rejecting `.issueDecide _ true` queries on honest issuer `0`. -/
@[expose] def ACTNoIssueAcceptQuery {n : ℕ} {AdvQ : Type} :
    (Fin (n + 1) × ACTInput) ⊕ AdvQ → Prop
  | .inl (i, .issueDecide _ true) => i ≠ 0
  | _ => True

/-- Query predicate asserting a UC program never queries honest issuer `0` with
`.issueDecide _ true`. -/
@[expose] def ACTProgNoIssueAccept {n : ℕ} {AdvQ AdvR α : Type}
    (prog : ProbOracleComp (actExecSpec n AdvQ AdvR) α) : Prop :=
  OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) ACTNoIssueAcceptQuery) prog

/-- Spend target proposed by `ACTUnauthSpendAdv.prep` before settlement, together with private
inter-phase state carried to `settle`. -/
structure ACTUnauthSpendParams (St : Type) : Type where
  /-- Handle of the note to attempt spending. -/
  noteId : ℕ
  /-- Context byte string for the spend request. -/
  ctx : List Bool
  /-- Debit amount for the spend request. -/
  debit : ℕ
  /-- Private inter-phase state carried from `prep` into `settle`. -/
  state : St
  deriving DecidableEq, Repr

/-- Stateful two-phase UC adversary attempting to obtain an accepted spend against honest issuer
`0 ∉ C`; `fact_honestClient_zeroIssueSpend_succWithin` requires
`ACTProgNoIssueAccept (adv.prep κ z)` while leaving `adv.settle` unconstrained. -/
structure ACTUnauthSpendAdv (n : ℕ) (AdvQ AdvR St : Type) : Type where
  /-- Phase 1: interact with the protocol and propose `(noteId, ctx, debit)` plus state `St`. -/
  prep : ℕ → List Bool → ProbOracleComp (actExecSpec n AdvQ AdvR) (ACTUnauthSpendParams St)
  /-- Phase 2: drive settlement of spend request `sid` given `St`. -/
  settle : ℕ → List Bool → St → ℕ → ProbOracleComp (actExecSpec n AdvQ AdvR) Unit

/-- Honest-client zero-issuance spend experiment around client `c` (`c ∈ C ∨ c = 0` returns `false`
trivially). -/
@[expose] def actUnauthSpendProgram {n : ℕ} {AdvQ AdvR St : Type} (c : Fin (n + 1)) (κ : ℕ)
    (z : List Bool) (adv : ACTUnauthSpendAdv n AdvQ AdvR St) :
    ProbOracleComp (actExecSpec n AdvQ AdvR) Bool := do
  let params ← adv.prep κ z
  let out ← queryParty c (.spendReq params.noteId params.ctx params.debit)
  match out with
  | some (.spendId sid) =>
    adv.settle κ z params.state sid
    let res ← queryParty c (.pollSpend sid)
    match res with
    | some (.spendResult (some _)) => return true
    | _ => return false
  | _ => return false

/-- Evaluated honest-client zero-issuance spend game for an arbitrary ACT protocol `π`. -/
@[expose] noncomputable def actUnauthSpendGame {n : ℕ} {AdvQ AdvR St : Type}
    (π : ACTProtocol n)
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) (z : List Bool)
    (adv : ACTUnauthSpendAdv n AdvQ AdvR St) (κ : ℕ) : Game :=
  ((execMachine π A κ C).run (actUnauthSpendProgram c κ z adv)).eval

private def NoAcceptedIssue {n : ℕ} (s : ACTState n) : Prop :=
  s.notes = [] ∧ s.spendReqs = [] ∧
    ∀ e ∈ s.issueReqs, ∀ ctx amt, (e : ACTIssueEntry n).phase ≠ .decided true ctx amt

private theorem noAcceptedIssue_onInput {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (i : Fin (n + 1)) (x : ACTInput) (s : ACTState n)
    (hNo : ∀ reqId, i = 0 → x ≠ .issueDecide reqId true) (hs : NoAcceptedIssue s) :
    NoAcceptedIssue (factOnInput maxCredit ctxBound i x s).2 := by
  rcases hs with ⟨hNotes, hSpends, hReqs⟩
  rcases factOnInput_snd_cases maxCredit ctxBound i x s with
    h | ⟨hi, rid, acc, ctx, amt, cl, hx, _, h⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, hf, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, he, _⟩ | ⟨_, _, _, _, _, _, _, _, he, _⟩ |
    ⟨_, ctx, amt, _, h⟩ | ⟨hi0, nid, ctx, d, hx, _⟩
  · exact h.symm ▸ ⟨hNotes, hSpends, hReqs⟩
  · obtain rfl : acc = false := Bool.eq_false_iff.mpr fun ha => hNo rid hi (ha ▸ hx)
    rw [h]
    refine ⟨hNotes, hSpends, fun e he => ?_⟩
    rcases List.mem_or_eq_of_mem_set he with hOld | rfl
    · exact hReqs e hOld
    · exact fun _ _ hc => by cases hc
  · simp [findACTNoteIdx, hNotes] at hf
  · simp [hSpends] at he
  · simp [hSpends] at he
  · rw [h]
    refine ⟨hNotes, hSpends, fun e he => ?_⟩
    rcases List.mem_append.1 he with hOld | hNew
    · exact hReqs e hOld
    · exact List.mem_singleton.1 hNew ▸ fun _ _ hc => by cases hc
  · subst hx
    have hs' : (factOnInput maxCredit ctxBound i (.spendReq nid ctx d) s).2 = s := by
      by_cases hctx : ctx.length ≤ ctxBound s.secParam <;>
        simp [factOnInput, hi0, hctx, ACTState.noteOf, findACTNoteIdx, hNotes]
    exact hs'.symm ▸ ⟨hNotes, hSpends, hReqs⟩

private theorem noAcceptedIssue_onBackdoor {n : ℕ} (maxCredit : ℕ → ℕ)
    (q : ACTBackQ) (s : ACTState n) (hs : NoAcceptedIssue s) :
    NoAcceptedIssue (factOnBackdoor maxCredit q s).2 := by
  rcases hs with ⟨hNotes, hSpends, hReqs⟩
  rcases factOnBackdoor_snd_cases maxCredit q s with
    h | ⟨rid, ctx, amt, cl, _, he, _, _, _⟩ | ⟨rid, acc, ctx, amt, cl, _, _, h⟩ |
    ⟨_, _, _, _, _, _, _, _, _, hf, _⟩ | ⟨_, _, _, _, _, _, he, _⟩
  · exact h.symm ▸ ⟨hNotes, hSpends, hReqs⟩
  · exact False.elim (hReqs _ (List.mem_of_getElem? he) ctx amt rfl)
  · rw [h]
    refine ⟨hNotes, hSpends, fun e he => ?_⟩
    rcases List.mem_or_eq_of_mem_set he with hOld | rfl
    · exact hReqs e hOld
    · exact fun _ _ hc => by cases hc
  · simp [findUndeliveredACTNoteIdx, hNotes] at hf
  · simp [hSpends] at he

private theorem noAcceptedIssue_runFrom {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR α : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1))) (h0 : (0 : Fin (n + 1)) ∉ C)
    (prog : ProbOracleComp (actExecSpec n AdvQ AdvR) α) (hNo : ACTProgNoIssueAccept prog)
    {st₀ st₁ : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State}
    (hP : st₀.2 = { secParam := κ, corrupt := C }) {a : α}
    (hrun : (a, st₁) ∈ (closeEval
      ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom prog st₀)).support) :
    NoAcceptedIssue st₁.2 :=
  execMachine_ideal_invariant_of_mem_support_runFrom (fact n maxCredit ctxBound) A κ C
    ACTNoIssueAcceptQuery NoAcceptedIssue
    (fun i inp s hi _ hs r hr => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
      exact noAcceptedIssue_onInput maxCredit ctxBound i inp s (fun _ h0i h1 => by
        subst h0i
        subst h1
        exact hi rfl) hs)
    (fun j x s hj hs r hr => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
      exact noAcceptedIssue_onInput maxCredit ctxBound j x s
        (fun _ hj0 => False.elim (h0 (hj0 ▸ hj))) hs)
    (fun q s hs r hr => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
      exact noAcceptedIssue_onBackdoor maxCredit q s hs)
    prog hNo ⟨by rw [hP], by rw [hP], by simp [hP]⟩ hrun

/-- Every supported outcome of `actUnauthSpendProgram` against `fact` is `false` whenever
issuer `0 ∉ C` and `adv.prep κ z` satisfies `ACTProgNoIssueAccept`. -/
theorem fact_honestClient_zeroIssueSpend_support_false {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR St : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) (z : List Bool)
    (adv : ACTUnauthSpendAdv n AdvQ AdvR St) (κ : ℕ)
    (h0 : (0 : Fin (n + 1)) ∉ C) (hNo : ACTProgNoIssueAccept (adv.prep κ z)) {b : Bool}
    (hb : b ∈ (actUnauthSpendGame (fact n maxCredit ctxBound).toProtocol A C c z adv κ).support) :
    b = false := by
  obtain ⟨st₀, stFin, hP, _, hprog⟩ :=
    mem_support_execMachine_run_ideal_of_init_pure (F := fact n maxCredit ctxBound) rfl hb
  obtain ⟨params, st₁, hprep, hafter⟩ := mem_support_execMachine_bind hprog
  have hNo₁ := noAcceptedIssue_runFrom maxCredit ctxBound A κ C h0 (adv.prep κ z) hNo hP hprep
  refine spendReq_false_of_cont maxCredit ctxBound A κ C c params.noteId params.ctx params.debit _
    st₁ stFin hafter (fun _ h => false_of_runFrom_pure_mem_support _ A κ C _ h)
    fun _ _ _ _ hnote _ _ _ _ => by
      cases (not_mem_ids_noteOf_eq_none (by simp [hNo₁.1])).symm.trans hnote

/-- Zero honest-client zero-issuance spend error for `fact` in `Game.SuccWithin` over arbitrary
`{Resource}` and `Within` guaranteeing `ACTProgNoIssueAccept (adv.prep κ z)` when `0 ∉ C`
(`adv.settle` is unconstrained, and `c ∈ C ∨ c = 0` is trivial). -/
theorem fact_honestClient_zeroIssueSpend_succWithin {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR St : Type} {Resource : Type*}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) (z : List Bool)
    (Within : ℕ → Resource → ACTUnauthSpendAdv n AdvQ AdvR St → Prop)
    (h0 : (0 : Fin (n + 1)) ∉ C)
    (hWithin : ∀ κ r adv, Within κ r adv → ACTProgNoIssueAccept (adv.prep κ z)) :
    Game.SuccWithin (actUnauthSpendGame (fact n maxCredit ctxBound).toProtocol A C c z)
      Within (fun _ _ => 0) :=
  Game.succWithin_zero_of_support_false fun κ r adv hw _ hb =>
    fact_honestClient_zeroIssueSpend_support_false maxCredit ctxBound A C c z adv κ h0
      (hWithin κ r adv hw) hb

/-! ### Honest-issuer-observable corrupt-client zero-issuance unforgeability -/

/-- Honest-issuer-observable zero-issuance spend experiment: runs an arbitrary UC program `prog`
(which may drive corrupted clients `c ∈ C` via `queryAdv`) and then observes whether honest issuer
`0` sees any pending spend via `queryParty 0 .pollPendingSpend`. -/
@[expose] def actIssuerZeroIssueSpendProgram {n : ℕ} {AdvQ AdvR : Type} (κ : ℕ) (z : List Bool)
    (prog : ℕ → List Bool → ProbOracleComp (actExecSpec n AdvQ AdvR) Unit) :
    ProbOracleComp (actExecSpec n AdvQ AdvR) Bool := do
  prog κ z
  let out ← queryParty (0 : Fin (n + 1)) .pollPendingSpend
  match out with
  | some (.pendingSpend _ _ _) => return true
  | _ => return false

/-- Evaluated honest-issuer-observable zero-issuance spend game for an arbitrary ACT protocol
`π`. -/
@[expose] noncomputable def actIssuerZeroIssueSpendGame {n : ℕ} {AdvQ AdvR : Type}
    (π : ACTProtocol n)
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (prog : ℕ → List Bool → ProbOracleComp (actExecSpec n AdvQ AdvR) Unit) (κ : ℕ) : Game :=
  ((execMachine π A κ C).run (actIssuerZeroIssueSpendProgram κ z prog)).eval

/-- Every supported outcome of `actIssuerZeroIssueSpendProgram` against `fact` is `false` whenever
honest issuer `0 ∉ C` and `prog κ z` satisfies `ACTProgNoIssueAccept`, regardless of which clients
`c ∈ C` are corrupted. -/
theorem fact_issuerZeroIssueSpend_support_false {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (prog : ℕ → List Bool → ProbOracleComp (actExecSpec n AdvQ AdvR) Unit) (κ : ℕ)
    (h0 : (0 : Fin (n + 1)) ∉ C) (hNo : ACTProgNoIssueAccept (prog κ z)) {b : Bool}
    (hb : b ∈ (actIssuerZeroIssueSpendGame (fact n maxCredit ctxBound).toProtocol A C z prog
      κ).support) :
    b = false := by
  obtain ⟨st₀, stFin, hP, _, hprog⟩ :=
    mem_support_execMachine_run_ideal_of_init_pure (F := fact n maxCredit ctxBound) rfl hb
  obtain ⟨_, st₁, hrun, hafter⟩ := mem_support_execMachine_bind hprog
  have hNo₁ := noAcceptedIssue_runFrom maxCredit ctxBound A κ C h0 (prog κ z) hNo hP hrun
  obtain ⟨out, st₂, hpoll, hret⟩ := mem_support_execMachine_bind hafter
  obtain ⟨rfl, -, -⟩ := mem_support_execMachine_ideal_queryParty_of_pure
    (F := fact n maxCredit ctxBound)
    (r := (factOnInput maxCredit ctxBound 0 .pollPendingSpend st₁.2).1)
    (s' := (factOnInput maxCredit ctxBound 0 .pollPendingSpend st₁.2).2) h0 rfl hpoll
  have hnone : (factOnInput maxCredit ctxBound 0 .pollPendingSpend st₁.2).1 = none := by
    simp [factOnInput, ACTState.nextPendingSpend, hNo₁.2.1]
  rw [hnone] at hret
  exact false_of_runFrom_pure_mem_support _ A κ C _ hret

/-- Zero honest-issuer-observable zero-issuance spend error for `fact` in `Game.SuccWithin` across
arbitrary corruption sets `C` with `0 ∉ C` (including corrupted clients `c ∈ C`). -/
theorem fact_issuerZeroIssueSpend_succWithin {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (actExecSpec n AdvQ AdvR) Unit) → Prop)
    (h0 : (0 : Fin (n + 1)) ∉ C)
    (hWithin : ∀ κ r prog, Within κ r prog → ACTProgNoIssueAccept (prog κ z)) :
    Game.SuccWithin (actIssuerZeroIssueSpendGame (fact n maxCredit ctxBound).toProtocol A C z)
      Within (fun _ _ => 0) :=
  Game.succWithin_zero_of_support_false fun κ r prog hw _ hb =>
    fact_issuerZeroIssueSpend_support_false maxCredit ctxBound A C z prog κ h0
      (hWithin κ r prog hw) hb

/-! ### Honest-issuer-observable corrupt-client credit conservation / overspend game -/

/-- Query predicate excluding direct party-`0` (honest issuer) queries while allowing arbitrary
corrupt-client queries (`queryAdv (.inl (c, _))`), honest-client queries (`i ≠ 0`), and backdoor
queries. -/
@[expose] def ACTNoIssuerQuery {n : ℕ} {AdvQ : Type} :
    (Fin (n + 1) × ACTInput) ⊕ AdvQ → Prop
  | .inl (i, _) => i ≠ 0
  | .inr _ => True

/-- Query predicate asserting a UC program never queries honest issuer `0` directly. -/
@[expose] def ACTProgNoIssuerQuery {n : ℕ} {AdvQ AdvR α : Type}
    (prog : ProbOracleComp (actExecSpec n AdvQ AdvR) α) : Prop :=
  OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) ACTNoIssuerQuery) prog

/-- Issuer-`0` action requested at the end of a round in `actIssuerOverspendProgram`. -/
inductive ACTIssuerAction : Type
  /-- Poll `0` for the next pending issuance and accept it, adding its amount to `granted`. -/
  | acceptIssue
  /-- Poll `0` for the next pending spend and accept it with refund `r < maxCredit κ`, adding `r`
  to `granted` and `debit` to `spent`. -/
  | acceptSpend (refund : ℕ)
  /-- Terminate the experiment and check `granted < spent`. -/
  | stop
  deriving DecidableEq, Repr

/-- Per-round output of `ACTIssuerOverspendAdv.step`, pairing an issuer action with next state. -/
structure ACTIssuerStepOut (St : Type) : Type where
  /-- Action performed by honest issuer `0` at the end of the round. -/
  action : ACTIssuerAction
  /-- Private adversary state carried to the next round. -/
  state : St
  deriving DecidableEq, Repr

/-- Stateful multi-round UC adversary for the honest-issuer-observable overspend experiment: each
round interacts arbitrarily with corrupted clients `c ∈ C`, honest clients `i ≠ 0`, and the
backdoor (`ACTProgNoIssuerQuery`), then directs honest issuer `0` to accept the next pending issue
or spend (or stop). -/
structure ACTIssuerOverspendAdv (n : ℕ) (AdvQ AdvR St : Type) : Type where
  /-- Initial private adversary state. -/
  init : St
  /-- Maximum number of interactive rounds. -/
  rounds : ℕ
  /-- Single round executing UC queries and returning the next issuer action and updated state. -/
  step : ℕ → List Bool → St →
    ProbOracleComp (actExecSpec n AdvQ AdvR) (ACTIssuerStepOut St)

/-- Recursive round loop for `actIssuerOverspendProgram`, maintaining honest-issuer-observable
totals `(granted, spent)` purely through `queryParty 0`. -/
@[expose] def actIssuerOverspendLoop {n : ℕ} {AdvQ AdvR St : Type}
    (maxCredit : ℕ → ℕ) (κ : ℕ) (z : List Bool)
    (adv : ACTIssuerOverspendAdv n AdvQ AdvR St) :
    ℕ → St → ℕ → ℕ → ProbOracleComp (actExecSpec n AdvQ AdvR) Bool
  | 0, _, granted, spent => return decide (granted < spent)
  | k + 1, st, granted, spent => do
    let out ← adv.step κ z st
    match out.action with
    | .stop => return decide (granted < spent)
    | .acceptIssue =>
      let p ← queryParty (0 : Fin (n + 1)) .pollPendingIssue
      match p with
      | some (.pendingIssue reqId _ _ amt) =>
        let _ ← queryParty (0 : Fin (n + 1)) (.issueDecide reqId true)
        actIssuerOverspendLoop maxCredit κ z adv k out.state (granted + amt) spent
      | _ => actIssuerOverspendLoop maxCredit κ z adv k out.state granted spent
    | .acceptSpend r =>
      if r < maxCredit κ then
        let p ← queryParty (0 : Fin (n + 1)) .pollPendingSpend
        match p with
        | some (.pendingSpend sid _ debit) =>
          let _ ← queryParty (0 : Fin (n + 1)) (.spendRefund sid (some r))
          actIssuerOverspendLoop maxCredit κ z adv k out.state (granted + r) (spent + debit)
        | _ => actIssuerOverspendLoop maxCredit κ z adv k out.state granted spent
      else actIssuerOverspendLoop maxCredit κ z adv k out.state granted spent

/-- Honest-issuer-observable corrupt-client overspend experiment for an arbitrary ACT protocol
`π`: succeeds iff cumulative issuer-accepted debits strictly exceed cumulative issuer-authorized
grants (`granted < spent`). -/
@[expose] def actIssuerOverspendProgram {n : ℕ} {AdvQ AdvR St : Type}
    (maxCredit : ℕ → ℕ) (κ : ℕ) (z : List Bool)
    (adv : ACTIssuerOverspendAdv n AdvQ AdvR St) :
    ProbOracleComp (actExecSpec n AdvQ AdvR) Bool :=
  actIssuerOverspendLoop maxCredit κ z adv adv.rounds adv.init 0 0

/-- Evaluated honest-issuer-observable corrupt-client overspend game for an arbitrary ACT protocol
`π`. -/
@[expose] noncomputable def actIssuerOverspendGame {n : ℕ} {AdvQ AdvR St : Type}
    (π : ACTProtocol n) (maxCredit : ℕ → ℕ)
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (adv : ACTIssuerOverspendAdv n AdvQ AdvR St) (κ : ℕ) : Game :=
  ((execMachine π A κ C).run (actIssuerOverspendProgram maxCredit κ z adv)).eval

private def issueEntryDecidedCredit {n : ℕ} (e : ACTIssueEntry n) : ℕ :=
  match e.phase with
  | .decided true _ amt => amt
  | _ => 0

private def pendingDecidedCredit {n : ℕ} (reqs : List (ACTIssueEntry n)) : ℕ :=
  (reqs.map issueEntryDecidedCredit).sum

private def PendingSpendsLive {n : ℕ} (maxCredit : ℕ → ℕ) (s : ACTState n) : Prop :=
  ∀ (sid nid : ℕ) (ctx : List Bool) (d : ℕ) (cl : Fin (n + 1)),
    s.spendReqs[sid]? = some ({ phase := .pending nid ctx d, client := cl } : ACTSpendEntry n) →
      ∃ old idx, findACTNoteIdx s.notes nid (actOwnerOf s.corrupt cl) ctx = some (old, idx) ∧
        old.canSpend (maxCredit s.secParam) d = true

private theorem findACTNoteIdx_exists_of_mem {n : ℕ} {notes : List (ACTNote n)}
    (hnd : (notes.map ACTNote.id).Nodup) {old : ACTNote n} {idx : ℕ}
    (hget : notes[idx]? = some old) (hdel : old.delivered = true) :
    ∃ idx', findACTNoteIdx notes old.id old.owner old.ctx = some (old, idx') := by
  have hex : ∃ p ∈ notes.zipIdx,
      (p.1.delivered && p.1.id == old.id && p.1.owner == old.owner && p.1.ctx == old.ctx) =
        true := by
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hget
    exact ⟨(notes[idx], idx),
      List.mem_iff_getElem.mpr ⟨idx, by simpa using hlt, by simp⟩, by simp [hdel]⟩
  cases hf : findACTNoteIdx notes old.id old.owner old.ctx with
  | none =>
    rcases hex with ⟨p, hp, hpred⟩
    exact False.elim (by simpa [hpred] using List.find?_eq_none.mp hf p hp)
  | some p =>
    obtain ⟨hget', -, hid', -, -⟩ := findACTNoteIdx_eq_some_spec hf
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hget
    obtain ⟨hlt', hp1⟩ := List.getElem?_eq_some_iff.mp hget'
    have hmap : (notes.map ACTNote.id)[p.2]'(by simpa using hlt') =
        (notes.map ACTNote.id)[idx]'(by simpa using hlt) := by simp [hp1, hid']
    have hidx : p.2 = idx := (List.Nodup.getElem_inj_iff hnd).mp hmap
    have heq : p.1 = notes[idx] := by simpa [hidx] using hp1.symm
    rcases p with ⟨p1, p2⟩
    exact ⟨p2, congrArg some (Prod.ext heq rfl)⟩

private theorem findACTNoteIdx_set_ne {n : ℕ} {notes : List (ACTNote n)} {idx' : ℕ}
    {newNote old : ACTNote n} {nid idx : ℕ} {own : Option (Fin (n + 1))} {ctx : List Bool}
    (hnd : ((notes.set idx' newNote).map ACTNote.id).Nodup)
    (hf : findACTNoteIdx notes nid own ctx = some (old, idx)) (hne : idx ≠ idx') :
    ∃ idx'', findACTNoteIdx (notes.set idx' newNote) nid own ctx = some (old, idx'') := by
  obtain ⟨hgetN, hdel, hid, hown, hctx⟩ := findACTNoteIdx_eq_some_spec hf
  obtain ⟨idx'', hf''⟩ := findACTNoteIdx_exists_of_mem hnd (idx := idx)
    (by rwa [List.getElem?_set_ne hne.symm]) hdel
  exact ⟨idx'', by simpa [hid, hown, hctx] using hf''⟩

private theorem pendingSpendsLive_onInput_nonIssuer {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (i : Fin (n + 1)) (hi : i ≠ 0) (x : ACTInput) (s : ACTState n)
    (hlive : PendingSpendsLive maxCredit s) :
    PendingSpendsLive maxCredit (factOnInput maxCredit ctxBound i x s).2 := by
  cases x with
  | spendReq nid ctx d =>
    by_cases hctx : ctx.length ≤ ctxBound s.secParam
    · cases hf : findACTNoteIdx s.notes nid (actOwnerOf s.corrupt i) ctx with
      | none => simpa [factOnInput, hi, hctx, ACTState.noteOf, hf] using hlive
      | some p =>
        by_cases hcan : p.1.canSpend (maxCredit s.secParam) d = true
        · simp only [factOnInput, hi, ↓reduceIte, hctx, decide_true, ACTState.noteOf, hf,
            Option.map_some, hcan, PendingSpendsLive]
          intro sid nid' ctx' d' cl hget
          by_cases hlt : sid < s.spendReqs.length
          · rw [List.getElem?_append_left hlt] at hget
            exact hlive sid nid' ctx' d' cl hget
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hget
            rcases eq_or_ne (sid - s.spendReqs.length) 0 with h0 | hne
            · simp only [h0, List.getElem?_cons_zero, Option.some.injEq, ACTSpendEntry.mk.injEq,
                ACTSpendPhase.pending.injEq] at hget
              rcases hget with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
              exact ⟨p.1, p.2, hf, hcan⟩
            · have hgt : 1 ≤ sid - s.spendReqs.length := Nat.pos_of_ne_zero hne
              rw [List.getElem?_eq_none (by simpa using hgt)] at hget
              cases hget
        · simpa [factOnInput, hi, hctx, ACTState.noteOf, hf, hcan] using hlive
    · simpa [factOnInput, hi, hctx] using hlive
  | issueReq ctx amt =>
    by_cases hok : ctx.length ≤ ctxBound s.secParam ∧ 1 ≤ amt ∧ amt < maxCredit s.secParam <;>
      simpa [factOnInput, hi, hok, PendingSpendsLive] using hlive
  | pollIssue rid =>
    dsimp only [factOnInput]
    simp only [hi, ↓reduceIte]
    rcases s.issueReqs[rid]? with _ | ⟨_ | _ | _, _⟩ <;> dsimp only <;>
      (try split_ifs) <;> exact hlive
  | pollSpend sid =>
    dsimp only [factOnInput]
    simp only [hi, ↓reduceIte]
    rcases s.spendReqs[sid]? with _ | ⟨_ | _ | _, _⟩ <;> dsimp only <;>
      (try split_ifs) <;> exact hlive
  | _ => simpa [factOnInput, hi] using hlive

private theorem pendingSpendsLive_onBackdoor {n : ℕ} (maxCredit : ℕ → ℕ)
    (q : ACTBackQ) (s : ACTState n) (hInv : s.Inv maxCredit)
    (hlive : PendingSpendsLive maxCredit s) :
    PendingSpendsLive maxCredit (factOnBackdoor maxCredit q s).2 := by
  have hInv' := hInv.onBackdoor q
  rcases factOnBackdoor_snd_cases maxCredit q s with
    h | ⟨rid, ctx, amt, cl, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩ |
    ⟨sid', r, _, _, _, chg, idx', _, he, hf, h⟩ | ⟨sid', _, _, _, _, _, he, h⟩
  · exact h.symm ▸ hlive
  · rw [h] at hInv' ⊢
    intro sid nid ctx' d cl' hget
    obtain ⟨old, idx, hf', hcan⟩ := hlive sid nid ctx' d cl' hget
    obtain ⟨hgetN, hdel, hid, hown, hctx⟩ := findACTNoteIdx_eq_some_spec hf'
    obtain ⟨idx'', hf''⟩ := findACTNoteIdx_exists_of_mem hInv'.nodupIds (idx := idx + 1)
      (by simpa using hgetN) hdel
    exact ⟨old, idx'', by simpa [hid, hown, hctx] using hf'', hcan⟩
  · simpa [h, PendingSpendsLive] using hlive
  · rw [h] at hInv' ⊢
    intro sid nid ctx' d cl' hget
    obtain ⟨hgetC, hdelC, _⟩ := findUndeliveredACTNoteIdx_eq_some_spec hf
    have hne : sid ≠ sid' := fun hEq => by
      subst hEq
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp he).1] at hget
      cases hget
    obtain ⟨old, idx, hf', hcan⟩ :=
      hlive sid nid ctx' d cl' (by rwa [List.getElem?_set_ne hne.symm] at hget)
    have hidxNe : idx ≠ idx' := fun hEq => by
      subst hEq
      have hEqN := Option.some.inj ((findACTNoteIdx_eq_some_spec hf').1.symm.trans hgetC)
      exact Bool.noConfusion ((findACTNoteIdx_eq_some_spec hf').2.1.symm.trans
        ((congrArg ACTNote.delivered hEqN).trans hdelC))
    obtain ⟨idx'', hf''⟩ := findACTNoteIdx_set_ne hInv'.nodupIds hf' hidxNe
    exact ⟨old, idx'', hf'', hcan⟩
  · rw [h]
    intro sid nid ctx' d cl' hget
    have hne : sid ≠ sid' := fun hEq => by
      subst hEq
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp he).1] at hget
      cases hget
    exact hlive sid nid ctx' d cl' (by rwa [List.getElem?_set_ne hne.symm] at hget)

private def IssuerLedgerInv {n : ℕ} (maxCredit : ℕ → ℕ) (κ granted spent : ℕ)
    (s : ACTState n) : Prop :=
  s.Inv maxCredit ∧ s.secParam = κ ∧ PendingSpendsLive maxCredit s ∧
    s.totalGranted + pendingDecidedCredit s.issueReqs ≤ granted ∧ spent ≤ s.totalSpent

private theorem issuerLedgerInv_step_nonIssuer {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {κ granted spent : ℕ} (i : Fin (n + 1)) (hi : i ≠ 0) (x : ACTInput) (s : ACTState n)
    (h : IssuerLedgerInv maxCredit κ granted spent s) :
    IssuerLedgerInv maxCredit κ granted spent (factOnInput maxCredit ctxBound i x s).2 := by
  rcases h with ⟨hInv, hsec, hlive, hgr, hsp⟩
  refine ⟨hInv.onInput i x, ?_,
    pendingSpendsLive_onInput_nonIssuer maxCredit ctxBound i hi x s hlive, ?_, ?_⟩
  · rcases factOnInput_snd_cases maxCredit ctxBound i x s with
      hs | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ <;>
      first | exact absurd h0 hi | simp [hs, hsec]
  · rcases factOnInput_snd_cases maxCredit ctxBound i x s with
      hs | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, _, hs⟩
    · exact hs.symm ▸ hgr
    · exact absurd h0 hi
    · exact absurd h0 hi
    · exact absurd h0 hi
    · exact absurd h0 hi
    · simpa [hs, pendingDecidedCredit, issueEntryDecidedCredit] using hgr
    · exact hs.symm ▸ hgr
  · rcases factOnInput_snd_cases maxCredit ctxBound i x s with
      hs | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ <;>
      first | exact absurd h0 hi | exact hs.symm ▸ hsp

private theorem issuerLedgerInv_onBackdoor {n : ℕ} (maxCredit : ℕ → ℕ) {κ granted spent : ℕ}
    (q : ACTBackQ) (s : ACTState n) (h : IssuerLedgerInv maxCredit κ granted spent s) :
    IssuerLedgerInv maxCredit κ granted spent (factOnBackdoor maxCredit q s).2 := by
  rcases h with ⟨hInv, hsec, hlive, hgr, hsp⟩
  refine ⟨hInv.onBackdoor q, ?_, pendingSpendsLive_onBackdoor maxCredit q s hInv hlive, ?_, ?_⟩
  · rcases factOnBackdoor_snd_cases maxCredit q s with
      hs | ⟨_, _, _, _, _, _, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, hs⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, hs⟩ <;> simp [hs, hsec]
  · rcases factOnBackdoor_snd_cases maxCredit q s with
      hs | ⟨rid, _, amt, cl, _, he, _, _, hs⟩ | ⟨rid, acc, _, _, cl, _, he, hs⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, hs⟩
    · exact hs.symm ▸ hgr
    · have hsum := Cslib.ForMathlib.List.sum_map_set (f := issueEntryDecidedCredit)
        (new := ⟨.finalized (some (2 * rid)), cl⟩) he
      simp only [hs, pendingDecidedCredit, issueEntryDecidedCredit] at hsum hgr ⊢
      omega
    · have hsum := Cslib.ForMathlib.List.sum_map_set (f := issueEntryDecidedCredit)
        (new := ⟨.finalized none, cl⟩) he
      cases acc <;> simp only [hs, pendingDecidedCredit, issueEntryDecidedCredit] at hsum hgr ⊢ <;>
        omega
    · exact hs.symm ▸ hgr
    · exact hs.symm ▸ hgr
  · rcases factOnBackdoor_snd_cases maxCredit q s with
      hs | ⟨_, _, _, _, _, _, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, hs⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, hs⟩ <;> exact hs.symm ▸ hsp

private theorem issuerLedgerInv_acceptIssue {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {κ granted spent reqId amt : ℕ} {cl : Fin (n + 1)} {ctx : List Bool} {s : ACTState n}
    (h : IssuerLedgerInv maxCredit κ granted spent s)
    (he : s.issueReqs[reqId]? = some ⟨.pending ctx amt, cl⟩) :
    IssuerLedgerInv maxCredit κ (granted + amt) spent
      (factOnInput maxCredit ctxBound 0 (.issueDecide reqId true) s).2 := by
  rcases h with ⟨hInv, hsec, hlive, hgr, hsp⟩
  have hsum := Cslib.ForMathlib.List.sum_map_set (f := issueEntryDecidedCredit)
    (new := ⟨.decided true ctx amt, cl⟩) he
  refine ⟨hInv.onInput 0 (.issueDecide reqId true), by simp [factOnInput, he, hsec],
    by simpa [factOnInput, he, PendingSpendsLive] using hlive, ?_,
    by simpa [factOnInput, he] using hsp⟩
  simp only [factOnInput, ↓reduceIte, he, pendingDecidedCredit,
    issueEntryDecidedCredit] at hsum hgr ⊢
  omega

private theorem issuerLedgerInv_acceptSpend {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {κ granted spent sid nid debit r : ℕ} {ctx : List Bool} {cl : Fin (n + 1)} {s : ACTState n}
    (h : IssuerLedgerInv maxCredit κ granted spent s) (hr : r < maxCredit κ)
    (he : s.spendReqs[sid]? = some ⟨.pending nid ctx debit, cl⟩) :
    IssuerLedgerInv maxCredit κ (granted + r) (spent + debit)
      (factOnInput maxCredit ctxBound 0 (.spendRefund sid (some r)) s).2 := by
  rcases h with ⟨hInv, hsec, hlive, hgr, hsp⟩
  obtain ⟨old, idx, hf, hcan⟩ := hlive sid nid ctx debit cl he
  have hhr : r < maxCredit s.secParam := hsec ▸ hr
  have hsEq : (factOnInput maxCredit ctxBound 0 (.spendRefund sid (some r)) s).2 =
      { s with
        totalGranted := s.totalGranted + r, totalSpent := s.totalSpent + debit
        spendReqs := resolveConflictingSpends
          (s.spendReqs.set sid ⟨.decided (some r) ctx debit, cl⟩) nid
        notes := s.notes.set idx
          ⟨2 * sid + 1, actOwnerOf s.corrupt cl, old.balance - debit, r, ctx, false⟩ } := by
    simp [factOnInput, ACTState.acceptSpend, he, hf, hcan, hhr]
  have hInv' := hInv.onInput (ctxBound := ctxBound) 0 (.spendRefund sid (some r))
  rw [hsEq] at hInv' ⊢
  refine ⟨hInv', hsec, ?_, Nat.add_right_comm _ r _ ▸ Nat.add_le_add_right hgr r,
    Nat.add_le_add_right hsp debit⟩
  intro sid' nid' ctx' d' cl' hget
  rw [resolveConflictingSpends, List.getElem?_map] at hget
  rcases Option.map_eq_some_iff.mp hget with ⟨e, he', hmap⟩
  have hne : sid' ≠ sid := fun hEq => by
    subst hEq
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp he).1] at he'
    cases Option.some.inj he'
    cases hmap
  rw [List.getElem?_set_ne hne.symm] at he'
  rcases e with ⟨⟨u, c', db'⟩ | _ | _, c''⟩ <;> simp only at hmap
  · by_cases hu : (u == nid) = true
    · simp [hu] at hmap
    · simp only [hu, Bool.false_eq_true, ↓reduceIte, ACTSpendEntry.mk.injEq,
        ACTSpendPhase.pending.injEq] at hmap
      obtain ⟨old', idx', hf', hcan'⟩ := hlive sid' u c' db' c'' he'
      rcases hmap with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      have hidxNe : idx' ≠ idx := fun hEq => by
        subst hEq
        have hEqN := Option.some.inj
          ((findACTNoteIdx_eq_some_spec hf').1.symm.trans (findACTNoteIdx_eq_some_spec hf).1)
        exact hu (beq_iff_eq.mpr ((findACTNoteIdx_eq_some_spec hf').2.2.1.symm.trans
          ((congrArg ACTNote.id hEqN).trans (findACTNoteIdx_eq_some_spec hf).2.2.1)))
      obtain ⟨idx'', hf''⟩ := findACTNoteIdx_set_ne hInv'.nodupIds hf' hidxNe
      exact ⟨old', idx'', hf'', hcan'⟩
  · cases hmap
  · cases hmap

private theorem nextPendingIssue_eq_some_spec {n : ℕ} {s : ACTState n} {reqId amt : ℕ}
    {cl : Fin (n + 1)} {ctx : List Bool}
    (h : s.nextPendingIssue = some (.pendingIssue reqId cl ctx amt)) :
    s.issueReqs[reqId]? = some ⟨.pending ctx amt, cl⟩ := by
  obtain ⟨⟨e, idx⟩, hmem, hsome⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hmem
  rcases e with ⟨⟨c', a'⟩ | _ | _, cl'⟩
  · simp only [Option.some.injEq, ACTOutput.pendingIssue.injEq] at hsome
    rcases hsome with ⟨rfl, rfl, rfl, rfl⟩
    exact List.getElem?_eq_some_iff.mpr ⟨by simpa using hlt, by simpa using hget.symm⟩
  · cases hsome
  · cases hsome

private theorem nextPendingSpend_eq_some_spec {n : ℕ} {s : ACTState n} {sid debit : ℕ}
    {ctx : List Bool} (h : s.nextPendingSpend = some (.pendingSpend sid ctx debit)) :
    ∃ nid cl, s.spendReqs[sid]? = some ⟨.pending nid ctx debit, cl⟩ := by
  obtain ⟨⟨e, idx⟩, hmem, hsome⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hmem
  rcases e with ⟨⟨nid, c', d'⟩ | _ | _, cl'⟩
  · simp only [Option.some.injEq, ACTOutput.pendingSpend.injEq] at hsome
    rcases hsome with ⟨rfl, rfl, rfl⟩
    exact ⟨nid, cl', List.getElem?_eq_some_iff.mpr ⟨by simpa using hlt, by simpa using hget.symm⟩⟩
  · cases hsome
  · cases hsome

private theorem issuerLedgerInv_decide_lt_false {n : ℕ} {maxCredit : ℕ → ℕ}
    {κ granted spent : ℕ} {s : ACTState n} (h : IssuerLedgerInv maxCredit κ granted spent s) :
    decide (granted < spent) = false := by
  have hc := h.1.spent_le_granted
  have h1 := h.2.2.2.1
  have h2 := h.2.2.2.2
  exact decide_eq_false (by omega)

private theorem issuerLedgerInv_runFrom {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR α : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1))) (h0 : (0 : Fin (n + 1)) ∉ C) {granted spent : ℕ}
    (prog : ProbOracleComp (actExecSpec n AdvQ AdvR) α) (hNo0 : ACTProgNoIssuerQuery prog)
    {st₀ st₁ : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State} {a : α}
    (hInv : IssuerLedgerInv maxCredit κ granted spent st₀.2)
    (hrun : (a, st₁) ∈
      (closeEval ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom prog
        st₀)).support) :
    IssuerLedgerInv maxCredit κ granted spent st₁.2 :=
  execMachine_ideal_invariant_of_mem_support_runFrom (fact n maxCredit ctxBound) A κ C
    ACTNoIssuerQuery (IssuerLedgerInv maxCredit κ granted spent)
    (fun i inp s hi _ hs r hr => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
      exact issuerLedgerInv_step_nonIssuer maxCredit ctxBound i hi inp s hs)
    (fun j x s hj hs r hr => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
      exact issuerLedgerInv_step_nonIssuer maxCredit ctxBound j (fun hEq => h0 (hEq ▸ hj))
        x s hs)
    (fun q s hs r hr => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
      exact issuerLedgerInv_onBackdoor maxCredit q s hs)
    prog hNo0 hInv hrun

private theorem issuerOverspend_query0_step {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1))) (h0 : (0 : Fin (n + 1)) ∉ C) (q : ACTInput)
    {k : Option (ACTOutput n) → ProbOracleComp (actExecSpec n AdvQ AdvR) Bool}
    {st₁ stFin : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State} {b : Bool}
    (hrun : (b, stFin) ∈ (closeEval
      ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom
        (queryParty (0 : Fin (n + 1)) q >>= k) st₁)).support) :
    ∃ st₂, st₂.2 = (factOnInput maxCredit ctxBound 0 q st₁.2).2 ∧
      (b, stFin) ∈ (closeEval ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom
        (k (factOnInput maxCredit ctxBound 0 q st₁.2).1) st₂)).support := by
  obtain ⟨p, st₂, hq, hafter⟩ := mem_support_execMachine_bind hrun
  obtain ⟨rfl, -, hst2⟩ := mem_support_execMachine_ideal_queryParty_of_pure
    (F := fact n maxCredit ctxBound)
    (r := (factOnInput maxCredit ctxBound 0 q st₁.2).1)
    (s' := (factOnInput maxCredit ctxBound 0 q st₁.2).2) h0 rfl hq
  exact ⟨st₂, hst2, hafter⟩

private theorem fact_issuerOverspendLoop_support_false {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR St : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool) (adv : ACTIssuerOverspendAdv n AdvQ AdvR St)
    (κ : ℕ) (h0 : (0 : Fin (n + 1)) ∉ C)
    (hNo0 : ∀ st, ACTProgNoIssuerQuery (adv.step κ z st)) :
    ∀ k st granted spent
      (stM stFin : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State) {b : Bool},
      IssuerLedgerInv maxCredit κ granted spent stM.2 →
      (b, stFin) ∈ (closeEval ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom
        (actIssuerOverspendLoop maxCredit κ z adv k st granted spent) stM)).support →
      b = false := by
  intro k st granted spent stM stFin b hInv hrun
  induction k generalizing st granted spent stM with
  | zero =>
    rw [actIssuerOverspendLoop, issuerLedgerInv_decide_lt_false hInv] at hrun
    exact false_of_runFrom_pure_mem_support _ A κ C _ hrun
  | succ k ih =>
    obtain ⟨out, st₁, hstep, hafter⟩ := mem_support_execMachine_bind hrun
    have hInv₁ := issuerLedgerInv_runFrom maxCredit ctxBound A κ C h0 (adv.step κ z st)
      (hNo0 st) hInv hstep
    cases hact : out.action with
    | stop =>
      rw [hact, issuerLedgerInv_decide_lt_false hInv₁] at hafter
      exact false_of_runFrom_pure_mem_support _ A κ C _ hafter
    | acceptIssue =>
      rw [hact] at hafter
      obtain ⟨st₂, hst2, hafter⟩ :=
        issuerOverspend_query0_step maxCredit ctxBound A κ C h0 .pollPendingIssue hafter
      cases hp : st₁.2.nextPendingIssue <;> simp only [factOnInput, ↓reduceIte, hp] at hafter
      · exact ih out.state granted spent st₂ (hst2 ▸ hInv₁) hafter
      · rename_i o
        cases o with
        | pendingIssue reqId _ _ amt =>
          obtain ⟨st₃, hst3, hafter₃⟩ := issuerOverspend_query0_step maxCredit ctxBound A κ C h0
            (.issueDecide reqId true) hafter
          exact ih out.state (granted + amt) spent st₃
            (hst3 ▸ hst2 ▸ issuerLedgerInv_acceptIssue maxCredit ctxBound hInv₁
              (nextPendingIssue_eq_some_spec hp)) hafter₃
        | _ => exact ih out.state granted spent st₂ (hst2 ▸ hInv₁) hafter
    | acceptSpend r =>
      rw [hact] at hafter
      by_cases hr : r < maxCredit κ
      · simp only [hr, ↓reduceIte] at hafter
        obtain ⟨st₂, hst2, hafter⟩ :=
          issuerOverspend_query0_step maxCredit ctxBound A κ C h0 .pollPendingSpend hafter
        cases hp : st₁.2.nextPendingSpend <;> simp only [factOnInput, ↓reduceIte, hp] at hafter
        · exact ih out.state granted spent st₂ (hst2 ▸ hInv₁) hafter
        · rename_i o
          cases o with
          | pendingSpend sid _ debit =>
            obtain ⟨st₃, hst3, hafter₃⟩ := issuerOverspend_query0_step maxCredit ctxBound A κ C h0
              (.spendRefund sid (some r)) hafter
            obtain ⟨_, _, he⟩ := nextPendingSpend_eq_some_spec hp
            exact ih out.state (granted + r) (spent + debit) st₃
              (hst3 ▸ hst2 ▸ issuerLedgerInv_acceptSpend maxCredit ctxBound hInv₁ hr he) hafter₃
          | _ => exact ih out.state granted spent st₂ (hst2 ▸ hInv₁) hafter
      · simp only [hr, ↓reduceIte] at hafter
        exact ih out.state granted spent st₁ hInv₁ hafter

/-- Every supported outcome of `actIssuerOverspendProgram` against `fact` is `false` whenever
honest issuer `0 ∉ C` and every round satisfies `ACTProgNoIssuerQuery`, regardless of which clients
`c ∈ C` are corrupted. -/
theorem fact_issuerOverspend_support_false {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR St : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (adv : ACTIssuerOverspendAdv n AdvQ AdvR St) (κ : ℕ)
    (h0 : (0 : Fin (n + 1)) ∉ C) (hNo0 : ∀ st, ACTProgNoIssuerQuery (adv.step κ z st)) {b : Bool}
    (hb : b ∈ (actIssuerOverspendGame (fact n maxCredit ctxBound).toProtocol maxCredit A C z adv
      κ).support) :
    b = false := by
  obtain ⟨st₀, stFin, hP, _, hprog⟩ :=
    mem_support_execMachine_run_ideal_of_init_pure (F := fact n maxCredit ctxBound) rfl hb
  have hlive0 : PendingSpendsLive maxCredit st₀.2 := by
    intro _ _ _ _ _ he
    simp [hP] at he
  exact fact_issuerOverspendLoop_support_false maxCredit ctxBound A C z adv κ h0 hNo0
    adv.rounds adv.init 0 0 st₀ stFin
    ⟨hP ▸ ACTState.inv_init maxCredit κ C, hP ▸ rfl, hlive0,
      by simp [hP, pendingDecidedCredit], by simp [hP]⟩ hprog

/-- Zero honest-issuer-observable overspend error for `fact` in `Game.SuccWithin` across arbitrary
corruption sets `C` with `0 ∉ C` (including corrupted clients `c ∈ C`). -/
theorem fact_issuerOverspend_succWithin {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR St : Type} {Resource : Type*}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (Within : ℕ → Resource → ACTIssuerOverspendAdv n AdvQ AdvR St → Prop)
    (h0 : (0 : Fin (n + 1)) ∉ C)
    (hWithin : ∀ κ r adv, Within κ r adv → ∀ st, ACTProgNoIssuerQuery (adv.step κ z st)) :
    Game.SuccWithin (actIssuerOverspendGame (fact n maxCredit ctxBound).toProtocol maxCredit A C z)
      Within (fun _ _ => 0) :=
  Game.succWithin_zero_of_support_false fun κ r adv hw _ hb =>
    fact_issuerOverspend_support_false maxCredit ctxBound A C z adv κ h0 (hWithin κ r adv hw) hb

end Cslib.Crypto.Protocols.UC
