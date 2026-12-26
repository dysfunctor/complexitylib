/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.Protocol
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Shared Blind-Password and Global Offline-Check Machinery for `PAKE-to-aPAKE` Impossibilities

This module factors the common watched-password identical-until-bad simulation, stateless `C = {0}`
`fapake` reduction, and parametric global-setup offline-check bounds shared across the three
`PAKE-to-aPAKE` impossibility theorems:

* `PAKEtoAPAKE.ImpossibilityGRO` (non-programmable bitstring `UC.gRO`),
* `PAKEtoAPAKE.ImpossibilityGORO` (observable non-programmable `ObservableRO.obsResource`), and
* `PAKEtoAPAKE.StolenVerifier` (local stolen-verifier client-to-server impersonation).

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.globalOfflineCheckEnv`: parametric `5`-call global
  environment separating salted-hash `PAKE-to-aPAKE` from `fapakeUniform` under any global random
  oracle setup `G`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.runWith_bind_eq_one_of_mem`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.runWith_le_blind_with_watched`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.runWith_watched_length_le`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.bind_uniformList_blind_le`: watched-password
  identical-until-bad and union-bound lemmas.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.globalOfflineCheckEnv_polyBounded`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_globalExec_pakeToApakeGlobal_offlineCheck`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_globalExec_fapake_global_offlineCheck_le`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.gAdvantage_of_offlineCheck_le`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.not_gRealizes_of_offlineCheck_ge`: parametric real-world
  acceptance (`= 1`), ideal-world upper bound (`≤ 2 * pS(κ)/2^κ + outBound`), quantitative advantage
  lower bound, and asymptotic non-realization helper instantiated by both `ImpossibilityGRO` and
  `ImpossibilityGORO`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Polynomial Probability ForMathlib.List
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open scoped NNReal ENNReal

/-! ### 1. Shared watched-password identical-until-bad helpers -/

/-- If `blindStep` preserves `pw ∈ ws` and `contB` outputs `true` with probability `1` whenever
`pw ∈ ws`, then running any `prog` from a state already satisfying `pw ∈ ws` outputs `true` with
probability `1`. -/
theorem runWith_bind_eq_one_of_mem {ι : Type} {Spec : ι → Type} {σB α : Type}
    (pw : List Bool)
    (blindStep : (q : ι) → σB × List (List Bool) → PMF (Spec q × (σB × List (List Bool))))
    (hmono : ∀ q sB ws r sB' ws',
      (r, (sB', ws')) ∈ (blindStep q (sB, ws)).support → pw ∈ ws → pw ∈ ws')
    (contB : α × (σB × List (List Bool)) → PMF Bool)
    (hcont_one : ∀ a sB ws, pw ∈ ws → contB (a, (sB, ws)) true = 1)
    (prog : ProbOracleComp Spec α) (sB : σB) (ws : List (List Bool)) (hpw : pw ∈ ws) :
    ((ProbOracleComp.runWith blindStep prog (sB, ws)).bind contB) true = 1 := by
  rw [PMF.bind_apply]
  refine (tsum_congr fun ⟨a, sB', ws'⟩ => ?_).trans
    (PMF.tsum_coe (ProbOracleComp.runWith blindStep prog (sB, ws)))
  by_cases hx : ProbOracleComp.runWith blindStep prog (sB, ws) (a, (sB', ws')) = 0
  · simp [hx]
  · rw [hcont_one a sB' ws' (ProbOracleComp.runWith_invariant blindStep (fun st => pw ∈ st.2)
      (fun q ⟨s₁, w₁⟩ hw r ⟨s₂, w₂⟩ hm => hmono q s₁ w₁ r s₂ w₂ hm hw) prog (sB, ws) hpw
      a (sB', ws') ((PMF.mem_support_iff _ _).mpr hx)), mul_one]

/-- Composable identical-until-bad bound with a monotone watched-password list
`ws : List (List Bool)`: whenever `realStep` and `blindStep` agree on every step except queries
that deterministically place `pw` into `ws`, and `contB` outputs `true` with probability `1` once
`pw ∈ ws`, the probability that `cont` outputs `true` after `realStep` is bounded by `contB` after
`blindStep`. -/
theorem runWith_le_blind_with_watched {ι : Type} {Spec : ι → Type} {σR σB α : Type}
    (pw : List Bool)
    (realStep : (q : ι) → σR → PMF (Spec q × σR))
    (blindStep : (q : ι) → σB × List (List Bool) → PMF (Spec q × (σB × List (List Bool))))
    (Rel : σR → σB → Prop)
    (hmono : ∀ q sB ws r sB' ws',
      (r, (sB', ws')) ∈ (blindStep q (sB, ws)).support → pw ∈ ws → pw ∈ ws')
    (hstep : ∀ q sR sB ws, Rel sR sB → pw ∉ ws →
      (∀ r sB' ws', (r, (sB', ws')) ∈ (blindStep q (sB, ws)).support → pw ∈ ws') ∨
      ∃ f : σR → σB × List (List Bool),
        (∀ r sR', (r, sR') ∈ (realStep q sR).support → Rel sR' (f sR').1) ∧
        blindStep q (sB, ws) = PMF.map (fun x => (x.1, f x.2)) (realStep q sR))
    (prog : ProbOracleComp Spec α)
    (cont : α × σR → PMF Bool)
    (contB : α × (σB × List (List Bool)) → PMF Bool)
    (hcont : ∀ a sR sB ws, Rel sR sB → pw ∉ ws → cont (a, sR) true ≤ contB (a, (sB, ws)) true)
    (hcont_one : ∀ a sB ws, pw ∈ ws → contB (a, (sB, ws)) true = 1) :
    ∀ sR sB ws, Rel sR sB →
      ((ProbOracleComp.runWith realStep prog sR).bind cont) true ≤
        ((ProbOracleComp.runWith blindStep prog (sB, ws)).bind contB) true := by
  induction prog using ProbOracleComp.induction with
  | pure a =>
    intro sR sB ws hrel
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
    by_cases hpw : pw ∈ ws
    · exact (PMF.coe_le_one _ _).trans_eq (hcont_one a sB ws hpw).symm
    · exact hcont a sR sB ws hrel hpw
  | sample_bind n k ih =>
    intro sR sB ws hrel
    simp only [ProbOracleComp.runWith_sample_bind, PMF.bind_bind, PMF.bind_apply]
    exact tsum_le_tsum fun i => mul_le_mul_right (ih i sR sB ws hrel) _
  | query_bind q k ih =>
    intro sR sB ws hrel
    by_cases hpw : pw ∈ ws
    · exact (PMF.coe_le_one _ _).trans_eq
        (runWith_bind_eq_one_of_mem pw blindStep hmono contB hcont_one _ sB ws hpw).symm
    · rcases hstep q sR sB ws hrel hpw with htrig | ⟨f, hfRel, hfEq⟩
      · refine (PMF.coe_le_one _ _).trans_eq (Eq.symm ?_)
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind,
          PMF.bind_apply]
        refine (tsum_congr fun ⟨r, sB₁, ws₁⟩ => ?_).trans (PMF.tsum_coe (blindStep q (sB, ws)))
        by_cases hx : blindStep q (sB, ws) (r, (sB₁, ws₁)) = 0
        · simp [hx]
        · rw [runWith_bind_eq_one_of_mem pw blindStep hmono contB hcont_one (k r) sB₁ ws₁
            (htrig r sB₁ ws₁ ((PMF.mem_support_iff _ _).mpr hx)), mul_one]
      · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind, hfEq,
          PMF.bind_map, PMF.bind_apply]
        refine tsum_le_tsum fun ⟨r, sR₁⟩ => ?_
        by_cases hx : realStep q sR (r, sR₁) = 0
        · simp [hx]
        · exact mul_le_mul_right
            (ih r sR₁ (f sR₁).1 (f sR₁).2 (hfRel r sR₁ ((PMF.mem_support_iff _ _).mpr hx))) _

/-- Running a `b`-query-bounded program against a blind step that adds at most `1` watched password
per query increases `ws.length` by at most `b`. -/
theorem runWith_watched_length_le {ι : Type} {Spec : ι → Type} {σB α : Type}
    (blindStep : (q : ι) → σB × List (List Bool) → PMF (Spec q × (σB × List (List Bool))))
    (hlen : ∀ q sB ws r sB' ws',
      (r, (sB', ws')) ∈ (blindStep q (sB, ws)).support → ws'.length ≤ ws.length + 1)
    {b : ℕ} (prog : ProbOracleComp Spec α) (hb : OracleComp.IsQueryBounded prog b)
    (sB : σB) (ws : List (List Bool)) {a : α} {sB' : σB} {ws' : List (List Bool)}
    (h : (a, (sB', ws')) ∈ (ProbOracleComp.runWith blindStep prog (sB, ws)).support) :
    ws'.length ≤ ws.length + b :=
  ProbOracleComp.IsCostBounded.measure_runWith_le
    (hb.of_le fun q => by cases q <;> simp) blindStep (fun st => st.2.length)
    (fun q ⟨s0, w0⟩ r ⟨s1, w1⟩ hm => hlen q s0 w0 r s1 w1 hm) h

/-- Shared blind-distribution tail bound: if a password-independent distribution `p` emits outcomes
`x` whose watched list `watched x` has length at most `B` and `check pw x true ≤ outBound` whenever
`pw ∉ watched x`, then sampling `pw ← uniformList κ` first and testing `pw ∈ watched x ∨ check pw x`
succeeds with probability at most `B / 2 ^ κ + outBound`. -/
theorem bind_uniformList_blind_le {α : Type} (κ B : ℕ) (outBound : ℝ≥0∞)
    (p : PMF α) (watched : α → List (List Bool)) (check : List Bool → α → PMF Bool)
    (hlen : ∀ x, x ∈ p.support → (watched x).length ≤ B)
    (hcheck : ∀ pw x, x ∈ p.support → pw ∉ watched x → check pw x true ≤ outBound) :
    ((BitString.uniformList κ).bind fun pw =>
      p.bind fun x => if pw ∈ watched x then PMF.pure true else check pw x) true ≤
      ((B : ℝ≥0∞) / 2 ^ κ) + outBound := by
  rw [PMF.bind_comm, PMF.bind_apply]
  refine (tsum_le_tsum (g := fun x => p x * (((B : ℝ≥0∞) / 2 ^ κ) + outBound)) fun x => ?_).trans_eq
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  by_cases hx : p x = 0
  · simp [hx]
  · refine mul_le_mul_right ?_ (p x)
    have hmem : x ∈ p.support := (PMF.mem_support_iff _ _).mpr hx
    rw [PMF.bind_apply]
    calc
      _ ≤ ∑' pw, (BitString.uniformList κ pw * (if pw ∈ watched x then 1 else 0) +
            BitString.uniformList κ pw * outBound) := tsum_le_tsum fun pw => by
          by_cases hpw : pw ∈ watched x
          · simp only [hpw, ↓reduceIte, PMF.pure_apply, mul_one, le_self_add]
          · simp only [hpw, ↓reduceIte, mul_zero, zero_add]
            exact mul_le_mul_right (hcheck pw x hmem hpw) _
      _ = (BitString.uniformList κ).toOuterMeasure ((watched x).toFinset : Set (List Bool)) +
            outBound := by
          rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, PMF.toOuterMeasure_apply]
          exact congrArg (· + outBound)
            (tsum_congr fun pw => by by_cases h : pw ∈ watched x <;> simp [h])
      _ ≤ ((B : ℝ≥0∞) / 2 ^ κ) + outBound := by
          gcongr
          refine (BitString.toOuterMeasure_uniformList_finset_le κ (watched x).toFinset).trans ?_
          rw [mul_one_div]
          gcongr
          exact_mod_cast (List.toFinset_card_le (watched x)).trans (hlen x hmem)

/-! ### 2. Machine and GlobalSetup lifting helpers -/

/-- Polymorphic right-port pass-through for `shareRight`. -/
private theorem shareRight_handle_inr_run {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (i : ιI) (s : M.State) :
    ((shareRight M).handle (.inr i)).run s =
      (fun v => (v, s)) <$> ProbOracleComp.query (spec := I) i :=
  (StateT.run_lift _ s).trans (bind_pure_comp _ _)

/-- `liftPartyWithG` preserves `ProbOracleComp.sample` draws. -/
private theorem liftPartyWithG_sample_bind {n : ℕ} {In Out NetQ NetR ιG α β : Type}
    {GSpec : ιG → Type} (p : ProbComp α)
    (cont : α → ProbOracleComp (partySpec n In Out ⊕ₒ GSpec) β) :
    liftPartyWithG (n := n) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (ProbOracleComp.sample p >>= cont) =
      ProbOracleComp.sample (spec := protocolSpec n In Out NetQ NetR ⊕ₒ GSpec) p >>=
        fun i => liftPartyWithG (cont i) := by
  simp only [liftPartyWithG, OracleComp.interpret_bind, ProbOracleComp.interpret_sample]
  rw [← OracleComp.substitute_eq_interpret]
  rfl

/-! ### 3. Shared `C = {0}` `fapake` reduction -/

/-- Blind single-step answer, updated delivery flag, and optional password guess extracted from
`fapake` under `C = {0}` after honest client `1` stages registration `(⟨[]⟩, pw)`. -/
private def blindFapakeC0Step
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) (delivered : Bool) :
    (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR × Bool) × Option (List Bool) :=
  match q with
  | .inl _ => ((.inl none, delivered), none)
  | .inr .listFiles =>
    ((.inr (.fileList (if delivered then [(⟨[]⟩, true)] else [])), delivered), none)
  | .inr .listPendingRegs =>
    ((.inr (.pendingRegList [(⟨[]⟩, delivered)]), delivered), none)
  | .inr .listSessions => ((.inr (.sessionList []), delivered), none)
  | .inr (.readFile uid) =>
    ((.inr (.fileStatus (if delivered ∧ uid = ⟨[]⟩ then some true else none)), delivered), none)
  | .inr (.readPendingReg uid) =>
    ((.inr (.pendingRegStatus (if uid = ⟨[]⟩ then some delivered else none)), delivered), none)
  | .inr (.deliverRegister uid) =>
    if !delivered ∧ uid = ⟨[]⟩ then ((.inr (.regDelivered true), true), none)
    else ((.inr (.regDelivered false), delivered), none)
  | .inr (.readSession _ _) => ((.inr (.sessionView none), delivered), none)
  | .inr (.stealPwdFile uid) =>
    ((.inr (.fileStatus (if delivered ∧ uid = ⟨[]⟩ then some true else none)), delivered), none)
  | .inr (.offlineTestPwd uid pwGuess) =>
    ((.inr (.testResult false), delivered),
      if delivered ∧ uid = ⟨[]⟩ then some pwGuess else none)
  | .inr (.testPwd _ _ _) => ((.inr (.testResult false), delivered), none)
  | .inr (.impersonate _ _) => ((.inr (.testResult false), delivered), none)
  | .inr (.abort _ _) => ((.inr (.keyDelivered none), delivered), none)
  | .inr (.newKey _ _ _) => ((.inr (.keyDelivered none), delivered), none)

/-- Post-`register` `fapake` state on `C = {0}` after honest client `1` stages `(⟨[]⟩, pw)`,
indexed by whether `deliverRegister ⟨[]⟩` has installed `s.files[⟨[]⟩]`. -/
private def fapakeC0State (κ : ℕ) (pw : List Bool) (delivered : Bool) : APAKEState (List Bool) :=
  { secParam := κ
    serverCorrupt := true
    clientCorrupt := false
    files := if delivered then [(⟨[]⟩, { password := pw, compromised := true })] else []
    pendingRegs := [(⟨[]⟩, { password := pw, delivered := delivered })]
    sessions := [] }

/-- Real single-step reply and delivery flag of `fapake` under `C = {0}` after honest client `1`
stages `(⟨[]⟩, pw)`. -/
private def realFapakeC0Step (pw : List Bool)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) (delivered : Bool) :
    RoutedNetR (APAKEOutput (List Bool)) APAKEBackR × Bool :=
  match q with
  | .inr (.offlineTestPwd uid pwGuess) =>
    (.inr (.testResult (if delivered ∧ uid = ⟨[]⟩ then decide (pwGuess = pw) else false)),
      delivered)
  | _ => (blindFapakeC0Step q delivered).1

/-- On `C = {0}` from `fapakeC0State κ pw delivered`, every routed network/backdoor query to
`(fapakeUniform keyLen).toGlobalProtocol` updates solely the `delivered` flag and leaks `pw` solely
through `offlineTestPwd ⟨[]⟩ pwGuess` once `delivered = true`. -/
private theorem handle_routeCorrupt_fapake_C0_pure {ιG : Type} {GSpec : ιG → Type}
    (keyLen : ℕ → ℕ) (κ : ℕ) (pw : List Bool) (delivered : Bool)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) :
    ((routeCorrupt ({0} : Finset (Fin 2))
        ((fapakeUniform keyLen).toGlobalProtocol (GSpec := GSpec) κ {0})).handle
        (.inr q)).run (fapakeC0State κ pw delivered) =
      pure ((realFapakeC0Step pw q delivered).1,
        fapakeC0State κ pw (realFapakeC0Step pw q delivered).2) := by
  rcases q with ⟨i, x⟩ | bq
  · fin_cases i
    · dsimp only [routeCorrupt, routeNet, IdealFunctionality.toGlobalProtocol, fapakeUniform,
        fapake]
      rw [ite_eq_left (by decide), StateT.run_map]
      simp [StateT.run, fapakeOnInput, fapakeC0State, APAKEState.isCorrupt, realFapakeC0Step,
        blindFapakeC0Step, ProbOracleComp.sample_pure]
      rfl
    · dsimp only [routeCorrupt, routeNet]
      rw [ite_eq_right (by decide)]
      rfl
  · dsimp only [routeCorrupt, routeNet, IdealFunctionality.toGlobalProtocol, fapakeUniform, fapake]
    rw [StateT.run_map]
    cases bq with
    | listFiles | listPendingRegs | listSessions | readSession _ _ | testPwd _ _ _
    | impersonate _ _ | abort _ _ | newKey _ _ _ =>
      cases delivered <;>
        simp [StateT.run, fapakeOnBackdoor, fapakeC0State, APAKEState.fileViews,
          APAKEState.pendingRegViews, APAKEState.sessionViews, APAKEState.getView,
          APAKEState.getRecord, realFapakeC0Step, blindFapakeC0Step, ProbOracleComp.sample_pure]
    | readPendingReg uid | deliverRegister uid =>
      cases delivered <;> rcases eq_or_ne uid ⟨[]⟩ with rfl | h <;>
        simp [StateT.run, fapakeOnBackdoor, fapakeC0State, APAKEState.getPendingReg,
          APAKEState.setPendingReg, APAKEState.getFile, APAKEState.setFile, upsertAssoc,
          List.lookup_cons, beq_false_of_ne, realFapakeC0Step, blindFapakeC0Step,
          ProbOracleComp.sample_pure, *]
    | readFile uid | stealPwdFile uid =>
      cases delivered <;> rcases eq_or_ne uid ⟨[]⟩ with rfl | h <;>
        simp [StateT.run, fapakeOnBackdoor, fapakeC0State, APAKEState.getFile, APAKEState.setFile,
          upsertAssoc, List.lookup_cons, beq_false_of_ne, realFapakeC0Step, blindFapakeC0Step,
          ProbOracleComp.sample_pure, *]
    | offlineTestPwd uid pwGuess =>
      cases delivered
      · simp [StateT.run, fapakeOnBackdoor, fapakeC0State, APAKEState.getFile, realFapakeC0Step,
          ProbOracleComp.sample_pure]
      · rcases eq_or_ne uid ⟨[]⟩ with rfl | h
        · by_cases hp : pwGuess = pw <;>
            simp [StateT.run, fapakeOnBackdoor, fapakeC0State, APAKEState.getFile, realFapakeC0Step,
              ProbOracleComp.sample_pure, hp]
        · simp [StateT.run, fapakeOnBackdoor, fapakeC0State, APAKEState.getFile, List.lookup_cons,
            beq_false_of_ne h, realFapakeC0Step, ProbOracleComp.sample_pure, h]

/-! ### 4. Parametric global offline-check environment, real acceptance, and ideal upper bound -/

/-- Parametric `5`-call global environment separating salted-hash `PAKE-to-aPAKE` from
`fapakeUniform` under any global random-oracle setup `GSpec`: on `C = {0}`, draws `pw ← {0,1}^κ`,
stages registration `⟨[]⟩` on honest client `1`, delivers it via `deliverRegister`, reads
`(salt, rw)` via `readPwdFile`, directly queries `envHashQ (⟨[]⟩, salt, pw)` on `GSpec`, and
outputs `decide (toBits _ v = rw)`. -/
@[expose] def globalOfflineCheckEnv {ιG : Type} {GSpec : ιG → Type}
    (envHashQ : PAKEtoAPAKEHashQuery → ιG) (toBits : ∀ q, GSpec (envHashQ q) → List Bool) :
    GlobalEnvironment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) GSpec :=
  fun κ _ => do
    let pw ← ProbOracleComp.sample (BitString.uniformBits κ)
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) ⊕ₒ GSpec)
      (.inl (.inl (1, .register ⟨[]⟩ pw)))
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) ⊕ₒ GSpec)
      (.inl (.inr (.inr (.inl (.deliverRegister ⟨[]⟩)))))
    let r ← ProbOracleComp.query
      (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) ⊕ₒ GSpec)
      (.inl (.inr (.inr (.inl (.readPwdFile ⟨[]⟩)))))
    match r with
    | .inr (.inl (.pwdFile (some (salt, rw)))) =>
      let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
      let v ← ProbOracleComp.query
        (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
          (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) ⊕ₒ GSpec)
        (.inr (envHashQ hq))
      return decide (toBits hq v = rw)
    | _ => return false

/-- `globalOfflineCheckEnv` makes at most `5` calls per execution (independent of `κ`). -/
theorem globalOfflineCheckEnv_polyBounded {ιG : Type} {GSpec : ιG → Type}
    (envHashQ : PAKEtoAPAKEHashQuery → ιG) (toBits : ∀ q, GSpec (envHashQ q) → List Bool) :
    (globalOfflineCheckEnv envHashQ toBits).PolyBounded 5 := fun κ _ => by
  rw [Polynomial.eval_ofNat]
  have hq {ι} {S : ι → Type} {q m} {k : S q → ProbOracleComp S Bool}
      (hk : ∀ r, OracleComp.IsQueryBounded (k r) m) :
      OracleComp.IsQueryBounded (ProbOracleComp.query q >>= k) (1 + m) :=
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr _)).bind hk
  rw [show (5 : ℕ) = 1 + (1 + (1 + (1 + 1))) by norm_num]
  refine (Machine.isQueryBounded_sample (BitString.uniformBits_isQueryBounded κ)).bind fun _ =>
    hq fun _ => hq fun _ => hq fun r => ?_
  rcases r with _ | (((_ | ⟨_, _⟩) | _ | _ | _) | _) <;>
    try exact OracleComp.IsCostBounded.pure _ 1
  exact hq fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Real-world step 1 (`register` on honest client `1`) for any `pakeToApakeCore`-based global
hybrid protocol composed with `fpakeBundle` and a global setup `G`. -/
private theorem pakeToApakeGlobal_step1_register {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (allowEnvCompromise : Bool) (saltLen keyLen kcLen : ℕ → ℕ)
    (roCall : Fin 2 → PAKEtoAPAKEHashQuery →
      ProbOracleComp (partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (List Bool))
    (κ : ℕ) (pw : List Bool) (sG : (G κ).State) :
    let H : GlobalHybridProtocol 2 APAKEInput (APAKEOutput (List Bool))
        PAKEtoAPAKENetQ PAKEtoAPAKENetR PAKEInput (PAKEOutput PAKEKeyBundle) GSpec :=
      fun κ' C' => pakeToApakeCore allowEnvCompromise saltLen keyLen
        (fun p x => ProbOracleComp.query
          (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (.inl (p, x)))
        roCall κ' C'
    let P := gCompose H (fpakeBundle keyLen kcLen).toGlobalProtocol κ {0}
    let M := (shareRight (routeCorrupt ({0} : Finset (Fin 2)) P)).comp (G κ)
    let s0 : PAKEtoAPAKEState := { secParam := κ, serverCorrupt := true, clientCorrupt := false }
    let sReg := s0.setPendingReg ⟨[]⟩ { password := pw, delivered := false }
    let p0 : PAKEState PAKEKeyBundle := { secParam := κ, corrupt0 := true, corrupt1 := false }
    let mkM (s : PAKEtoAPAKEState) (g : (G κ).State) : M.State := ((s, p0), g)
    (M.handle (.inl (.inl (1, .register ⟨[]⟩ pw)))).run (mkM s0 sG) =
      pure ((none : Option (APAKEOutput (List Bool))), mkM sReg sG) := by
  intro H P M s0 sReg p0 mkM
  have h10 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have hP1 : ((shareRight (routeCorrupt ({0} : Finset (Fin 2)) P)).handle
      (.inl (.inl (1, .register ⟨[]⟩ pw)))).run (s0, p0) =
      pure ((none : Option (APAKEOutput (List Bool))), (sReg, p0)) := by
    dsimp only [shareRight, routeCorrupt]
    rw [ite_eq_right h10]
    change Equiv.prodAssoc _ _ _ <$> (shareRight (routeCorrupt ({0} : Finset (Fin 2))
      ((fpakeBundle keyLen kcLen).toGlobalProtocol (GSpec := GSpec) κ {0}))).runFrom
        (liftPartyWithG (((H κ {0}).handle (.inl (1, .register ⟨[]⟩ pw))).run s0)) p0 = _
    simp only [H, pakeToApakeCore, StateT.run, h10, ↓reduceIte, s0, sReg,
      PAKEtoAPAKEState.getPendingReg, List.lookup_nil]
    uc_norm
  change Equiv.prodAssoc _ _ _ <$> (G κ).runFrom
    (((shareRight (routeCorrupt ({0} : Finset (Fin 2)) P)).handle _).run (s0, p0)) sG = _
  rw [hP1]
  uc_norm

/-- Real-world step 2 (`deliverRegister`) for any `pakeToApakeCore`-based global hybrid protocol
composed with `fpakeBundle` and a global setup `G`. -/
private theorem pakeToApakeGlobal_step2_deliverRegister {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (allowEnvCompromise : Bool) (saltLen keyLen kcLen : ℕ → ℕ)
    (partyHashQ : PAKEtoAPAKEHashQuery → ιG) (partyToBits : ∀ q, GSpec (partyHashQ q) → List Bool)
    (roCall : Fin 2 → PAKEtoAPAKEHashQuery →
      ProbOracleComp (partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (List Bool))
    (hro1 : ∀ q, roCall 1 q =
      partyToBits q <$> ProbOracleComp.query
        (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (.inr (partyHashQ q)))
    (κ : ℕ) (pw : List Bool) (sG : (G κ).State) :
    let H : GlobalHybridProtocol 2 APAKEInput (APAKEOutput (List Bool))
        PAKEtoAPAKENetQ PAKEtoAPAKENetR PAKEInput (PAKEOutput PAKEKeyBundle) GSpec :=
      fun κ' C' => pakeToApakeCore allowEnvCompromise saltLen keyLen
        (fun p x => ProbOracleComp.query
          (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (.inl (p, x)))
        roCall κ' C'
    let P := gCompose H (fpakeBundle keyLen kcLen).toGlobalProtocol κ {0}
    let M := (shareRight (routeCorrupt ({0} : Finset (Fin 2)) P)).comp (G κ)
    let s0 : PAKEtoAPAKEState := { secParam := κ, serverCorrupt := true, clientCorrupt := false }
    let sReg := s0.setPendingReg ⟨[]⟩ { password := pw, delivered := false }
    let sDel := sReg.setPendingReg ⟨[]⟩ { password := pw, delivered := true }
    let p0 : PAKEState PAKEKeyBundle := { secParam := κ, corrupt0 := true, corrupt1 := false }
    let mkM (s : PAKEtoAPAKEState) (g : (G κ).State) : M.State := ((s, p0), g)
    Machine.closeEval ((M.handle (.inl (.inr (.inr (.inl (.deliverRegister ⟨[]⟩)))))).run
        (mkM sReg sG)) =
      (BitString.uniformList (saltLen κ)).bind fun salt =>
        let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
        (Machine.closeEval (((G κ).handle (partyHashQ hq)).run sG)).map fun x =>
          ((.inr (.inl (.ack true)) :
              RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR),
            mkM (sDel.setFile ⟨[]⟩ { salt := salt, rw := partyToBits hq x.1, compromised := true })
              x.2) := by
  intro H P M s0 sReg sDel p0 mkM
  have h10 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  let SR := shareRight (routeCorrupt ({0} : Finset (Fin 2)) P)
  have hH2 : ((H κ {0}).handle (.inr (.deliverRegister ⟨[]⟩))).run sReg =
      (do
        let salt ← ProbOracleComp.sample (BitString.uniformBits (saltLen κ))
        let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
        let v ← ProbOracleComp.query
          (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (.inr (partyHashQ hq))
        pure ((.ack true : PAKEtoAPAKENetR),
          sDel.setFile ⟨[]⟩ { salt := salt, rw := partyToBits hq v, compromised := true })) := by
    simp only [H, pakeToApakeCore, StateT.run, h10, ↓reduceIte, sReg,
      PAKEtoAPAKEState.getPendingReg_setPendingReg, Bool.false_eq_true,
      PAKEtoAPAKEState.getFile_setPendingReg, PAKEtoAPAKEState.serverCorrupt_setPendingReg,
      hro1, bind_map_left]
    simp only [sDel, sReg, s0, PAKEtoAPAKEState.getFile, List.lookup_nil]
  have hP2 : (P.handle (.inr (.inl (.deliverRegister ⟨[]⟩)))).run (sReg, p0) =
      (do
        let salt ← ProbOracleComp.sample (spec := GSpec) (BitString.uniformBits (saltLen κ))
        let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
        let v ← ProbOracleComp.query (spec := GSpec) (partyHashQ hq)
        pure ((.inl (.ack true) : PAKEtoAPAKEGlobalNetR),
          (sDel.setFile ⟨[]⟩ { salt := salt, rw := partyToBits hq v, compromised := true },
            p0))) := by
    change Equiv.prodAssoc _ _ _ <$> (shareRight (routeCorrupt ({0} : Finset (Fin 2))
      ((fpakeBundle keyLen kcLen).toGlobalProtocol (GSpec := GSpec) κ {0}))).runFrom
        (liftPartyWithG ((Sum.inl <$> (H κ {0}).handle (.inr (.deliverRegister ⟨[]⟩))).run sReg))
        p0 = _
    uc_norm! [hH2, liftPartyWithG_sample_bind]
  have hSR : (SR.handle (.inl (.inr (.inr (.inl (.deliverRegister ⟨[]⟩)))))).run (sReg, p0) =
      (do
        let salt ← ProbOracleComp.sample (spec := GSpec) (BitString.uniformBits (saltLen κ))
        let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
        let v ← ProbOracleComp.query (spec := GSpec) (partyHashQ hq)
        pure ((.inr (.inl (.ack true)) :
            RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR),
          (sDel.setFile ⟨[]⟩ { salt := salt, rw := partyToBits hq v, compromised := true },
            p0))) := by
    dsimp only [SR, shareRight, routeCorrupt, routeNet]
    uc_norm! [hP2]
  rw [Machine.closeEval_comp_handle SR (G κ) _ (sReg, p0) sG, hSR]
  uc_norm! [BitString.eval_uniformBits]

/-- Real-world step 3 (`readPwdFile`) for any `pakeToApakeCore`-based global hybrid protocol
composed with `fpakeBundle` and a global setup `G`. -/
private theorem pakeToApakeGlobal_step3_readPwdFile {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (allowEnvCompromise : Bool) (saltLen keyLen kcLen : ℕ → ℕ)
    (roCall : Fin 2 → PAKEtoAPAKEHashQuery →
      ProbOracleComp (partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (List Bool))
    (κ : ℕ) (pw salt rw : List Bool) (sG : (G κ).State) :
    let H : GlobalHybridProtocol 2 APAKEInput (APAKEOutput (List Bool))
        PAKEtoAPAKENetQ PAKEtoAPAKENetR PAKEInput (PAKEOutput PAKEKeyBundle) GSpec :=
      fun κ' C' => pakeToApakeCore allowEnvCompromise saltLen keyLen
        (fun p x => ProbOracleComp.query
          (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (.inl (p, x)))
        roCall κ' C'
    let P := gCompose H (fpakeBundle keyLen kcLen).toGlobalProtocol κ {0}
    let M := (shareRight (routeCorrupt ({0} : Finset (Fin 2)) P)).comp (G κ)
    let s0 : PAKEtoAPAKEState := { secParam := κ, serverCorrupt := true, clientCorrupt := false }
    let sDel := (s0.setPendingReg ⟨[]⟩ { password := pw, delivered := false }).setPendingReg
      ⟨[]⟩ { password := pw, delivered := true }
    let s1 := sDel.setFile ⟨[]⟩ { salt := salt, rw := rw, compromised := true }
    let p0 : PAKEState PAKEKeyBundle := { secParam := κ, corrupt0 := true, corrupt1 := false }
    let mkM (s : PAKEtoAPAKEState) (g : (G κ).State) : M.State := ((s, p0), g)
    (M.handle (.inl (.inr (.inr (.inl (.readPwdFile ⟨[]⟩)))))).run (mkM s1 sG) =
      pure (.inr (.inl (.pwdFile (some (salt, rw)))), mkM s1 sG) := by
  intro H P M s0 sDel s1 p0 mkM
  have hP3 : (P.handle (.inr (.inl (.readPwdFile ⟨[]⟩)))).run (s1, p0) =
      pure (.inl (.pwdFile (some (salt, rw))), (s1, p0)) := by
    change Equiv.prodAssoc _ _ _ <$> (shareRight (routeCorrupt ({0} : Finset (Fin 2))
      ((fpakeBundle keyLen kcLen).toGlobalProtocol (GSpec := GSpec) κ {0}))).runFrom
        (liftPartyWithG ((Sum.inl <$> (H κ {0}).handle (.inr (.readPwdFile ⟨[]⟩))).run s1)) p0 = _
    uc_norm! [show ((H κ {0}).handle (.inr (.readPwdFile ⟨[]⟩))).run s1 =
        pure (.pwdFile (some (salt, rw)), s1) by
      simp [H, pakeToApakeCore, StateT.run, s1, sDel, s0, PAKEtoAPAKEState.getFile_setFile]]
  change Equiv.prodAssoc _ _ _ <$> (G κ).runFrom
    (((shareRight (routeCorrupt ({0} : Finset (Fin 2)) P)).handle _).run (s1, p0)) sG = _
  dsimp only [shareRight, routeCorrupt, routeNet]
  uc_norm! [hP3]

/-- Parametric real-world offline-check acceptance (`= PMF.pure true`): whenever the global setup
`G κ` starts at pure state `sG0` and querying `envHashQ q` immediately after party `1`'s
`partyHashQ q` returns the same bitstring with probability `1`, `globalOfflineCheckEnv` accepts the
real execution on `C = {0}` with probability `1`. -/
theorem eval_globalExec_pakeToApakeGlobal_offlineCheck {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (allowEnvCompromise : Bool) (saltLen keyLen kcLen : ℕ → ℕ)
    (partyHashQ envHashQ : PAKEtoAPAKEHashQuery → ιG)
    (partyToBits : ∀ q, GSpec (partyHashQ q) → List Bool)
    (toBits : ∀ q, GSpec (envHashQ q) → List Bool)
    (roCall : Fin 2 → PAKEtoAPAKEHashQuery →
      ProbOracleComp (partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (List Bool))
    (hro1 : ∀ q, roCall 1 q =
      partyToBits q <$> ProbOracleComp.query
        (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (.inr (partyHashQ q)))
    (κ : ℕ) (z : List Bool) (sG0 : (G κ).State)
    (hGinit : (G κ).init = pure sG0)
    (hGcons : ∀ q : PAKEtoAPAKEHashQuery,
      ((Machine.closeEval (((G κ).handle (partyHashQ q)).run sG0)).bind fun x =>
        (Machine.closeEval (((G κ).handle (envHashQ q)).run x.2)).map fun y =>
          decide (toBits q y.1 = partyToBits q x.1)) = PMF.pure true) :
    let H : GlobalHybridProtocol 2 APAKEInput (APAKEOutput (List Bool))
        PAKEtoAPAKENetQ PAKEtoAPAKENetR PAKEInput (PAKEOutput PAKEKeyBundle) GSpec :=
      fun κ' C' => pakeToApakeCore allowEnvCompromise saltLen keyLen
        (fun p x => ProbOracleComp.query
          (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (.inl (p, x)))
        roCall κ' C'
    (GlobalExec G (gCompose H (fpakeBundle keyLen kcLen).toGlobalProtocol)
      (gDummyAdversary 2 _ _ _) {0} (globalOfflineCheckEnv envHashQ toBits) κ z).eval =
      PMF.pure true := by
  intro H
  rw [gExec_dummyAdversary, ← Machine.run_comp]
  let P := gCompose H (fpakeBundle keyLen kcLen).toGlobalProtocol κ {0}
  let SR := shareRight (routeCorrupt ({0} : Finset (Fin 2)) P)
  let M := SR.comp (G κ)
  let s0 : PAKEtoAPAKEState := { secParam := κ, serverCorrupt := true, clientCorrupt := false }
  let p0 : PAKEState PAKEKeyBundle := { secParam := κ, corrupt0 := true, corrupt1 := false }
  let mkM (s : PAKEtoAPAKEState) (g : (G κ).State) : M.State := ((s, p0), g)
  change (M.run _).eval = _
  rw [Machine.eval_run_of_init_pure M (globalOfflineCheckEnv envHashQ toBits κ z) (s₀ := mkM s0 sG0)
    (by simp [M, SR, P, H, mkM, s0, p0, Machine.comp, shareRight, routeCorrupt, gCompose,
      gHybridWrap, hybridWrapWith, pakeToApakeCore, fpakeBundle, fpake,
      IdealFunctionality.toGlobalProtocol, hGinit])]
  dsimp only [globalOfflineCheckEnv]
  uc_norm! [BitString.eval_uniformBits]
  drop_uniform with pw
  rw [pakeToApakeGlobal_step1_register G allowEnvCompromise saltLen keyLen kcLen roCall κ pw sG0]
  uc_norm
  rw [pakeToApakeGlobal_step2_deliverRegister G allowEnvCompromise saltLen keyLen kcLen partyHashQ
    partyToBits roCall hro1 κ pw sG0, PMF.bind_bind]
  drop_uniform with salt
  let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
  rw [PMF.bind_map]
  refine (congrArg ((Machine.closeEval (((G κ).handle (partyHashQ hq)).run sG0)).bind ·)
    (funext fun ⟨v1, sG1⟩ => ?_)).trans (hGcons hq)
  dsimp only [Function.comp_def]
  rw [pakeToApakeGlobal_step3_readPwdFile G allowEnvCompromise saltLen keyLen kcLen roCall κ pw
    salt (partyToBits hq v1) sG1]
  uc_norm! [M, SR, Machine.closeEval_comp_handle, shareRight_handle_inr_run]

/-- Single-step real oracle transition on `C = {0}` combining `realFapakeC0Step pw` with `G`. -/
private noncomputable def fapakeC0RealStep {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (κ : ℕ) (pw : List Bool)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)) ⊕ ιG) (st : Bool × (G κ).State) :
    PMF ((netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
      (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) ⊕ₒ GSpec) q × (Bool × (G κ).State)) :=
  match q with
  | .inl nq =>
    let (r, d') := realFapakeC0Step pw nq st.1
    PMF.pure (r, (d', st.2))
  | .inr gq =>
    (Machine.closeEval (((G κ).handle gq).run st.2)).map fun x => (x.1, (st.1, x.2))

private noncomputable def fapakeC0BlindStep {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (queryPw : ιG → Option (List Bool)) (κ : ℕ)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)) ⊕ ιG)
    (st : (Bool × (G κ).State) × List (List Bool)) :
    PMF ((netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
      (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) ⊕ₒ GSpec) q ×
      ((Bool × (G κ).State) × List (List Bool))) :=
  match q with
  | .inl nq =>
    let ((r, d'), mw) := blindFapakeC0Step nq st.1.1
    PMF.pure (r, ((d', st.1.2), match mw with | some w => w :: st.2 | none => st.2))
  | .inr gq =>
    let ws' := match queryPw gq with | some w => w :: st.2 | none => st.2
    (Machine.closeEval (((G κ).handle gq).run st.1.2)).map fun x => (x.1, ((st.1.1, x.2), ws'))

/-- Offline digest check performed by `globalOfflineCheckEnv` after the simulator replies. -/
private noncomputable def fapakeC0CheckStep {ιG : Type} {GSpec : ιG → Type} {σS : Type}
    (G : GlobalSetup GSpec) (envHashQ : PAKEtoAPAKEHashQuery → ιG)
    (toBits : ∀ q, GSpec (envHashQ q) → List Bool) (κ : ℕ) (pw : List Bool) :
    (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR × σS) × (Bool × (G κ).State) →
      PMF Bool
  | ((.inr (.inl (.pwdFile (some (salt, rw)))), _), (_, sG)) =>
    let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
    (Machine.closeEval (((G κ).handle (envHashQ hq)).run sG)).map fun y =>
      decide (toBits hq y.1 = rw)
  | _ => PMF.pure false

/-- Runs of `liftNetWithG prog` against `fapakeUniform` on `C = {0}` composed with any global
setup `G` evaluate via `ProbOracleComp.runWith` on `(realFapakeC0Step pw, G.handle)`. -/
private theorem closeEval_fapake_C0_liftNetWithG {ιG α : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (keyLen : ℕ → ℕ) (κ : ℕ) (pw : List Bool)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
        (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) ⊕ₒ GSpec) α)
    (st : Bool × (G κ).State) :
    let F := shareRight (routeCorrupt ({0} : Finset (Fin 2))
      ((fapakeUniform keyLen).toGlobalProtocol (GSpec := GSpec) κ {0}))
    let stC0 (d : Bool) : F.State := fapakeC0State κ pw d
    let mkI (p : Bool × (G κ).State) : (F.comp (G κ)).State := (stC0 p.1, p.2)
    Machine.closeEval ((F.comp (G κ)).runFrom (liftNetWithG prog) (mkI st)) =
      (ProbOracleComp.runWith (fapakeC0RealStep G κ pw) prog st).map fun x =>
        (x.1, mkI x.2) := by
  intro F stC0 mkI
  rw [liftNetWithG, closeEval_runFrom_interpret_sumHandler]
  refine (ProbOracleComp.runWith_map_state (fapakeC0RealStep G κ pw) _ mkI (fun q ⟨d, g⟩ => ?_)
    prog st).symm
  cases q with
  | inl nq =>
    dsimp only [fapakeC0RealStep]
    rw [Machine.runFrom_query, Machine.closeEval_comp_handle F (G κ) (.inl (.inr nq)) (stC0 d) g,
      show (F.handle (.inl (.inr nq))).run (stC0 d) =
        pure ((realFapakeC0Step pw nq d).1, stC0 (realFapakeC0Step pw nq d).2) from
        handle_routeCorrupt_fapake_C0_pure keyLen κ pw d nq]
    uc_norm
  | inr gq =>
    dsimp only [fapakeC0RealStep]
    rw [Machine.runFrom_query, Machine.closeEval_comp_handle F (G κ) (.inr gq) (stC0 d) g]
    uc_norm! [F, shareRight_handle_inr_run]

/-- Ideal-world execution unfolding of `globalOfflineCheckEnv` against
`(fapakeUniform keyLen).toGlobalProtocol` and any pure-init global setup `G`. -/
private theorem eval_globalExec_fapake_C0_offlineCheck {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (keyLen : ℕ → ℕ)
    (envHashQ : PAKEtoAPAKEHashQuery → ιG) (toBits : ∀ q, GSpec (envHashQ q) → List Bool)
    (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) GSpec)
    (κ : ℕ) (z : List Bool) (sG0 : (G κ).State) (hGinit : (G κ).init = pure sG0) :
    let qDeliv : RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ :=
      .inr (.inl (.deliverRegister ⟨[]⟩))
    let qRead : RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ := .inr (.inl (.readPwdFile ⟨[]⟩))
    let simProg (sS : (S κ {0}).State) := do
      let (_, sS₁) ← ((S κ {0}).handle qDeliv).run sS
      ((S κ {0}).handle qRead).run sS₁
    (GlobalExec G (fapakeUniform keyLen).toGlobalProtocol S {0}
        (globalOfflineCheckEnv envHashQ toBits) κ z).eval =
      (S κ {0}).init.eval.bind fun sS =>
        (BitString.uniformList κ).bind fun pw =>
          (ProbOracleComp.runWith (fapakeC0RealStep G κ pw)
            (simProg sS) (false, sG0)).bind
            (fapakeC0CheckStep G envHashQ toBits κ pw) := by
  intro qDeliv qRead simProg
  let F := shareRight (routeCorrupt ({0} : Finset (Fin 2))
    ((fapakeUniform keyLen).toGlobalProtocol (GSpec := GSpec) κ {0}))
  let LAF := (gLiftAdversary (n := 2) (In := APAKEInput) (Out := APAKEOutput (List Bool))
    (S κ {0})).comp F
  let M := LAF.comp (G κ)
  let stInit : F.State := { secParam := κ, serverCorrupt := true, clientCorrupt := false }
  let mkM (sS : (S κ {0}).State) (sF : F.State) (g : (G κ).State) : M.State := ((sS, sF), g)
  rw [GlobalExec, Machine.eval_run_eq_bind_closeEval]
  change M.init.eval.bind (fun st => PMF.map Prod.fst (Machine.closeEval
    (M.runFrom (globalOfflineCheckEnv envHashQ toBits κ z) st))) = _
  rw [show M.init.eval = (S κ {0}).init.eval.map fun sS => mkM sS stInit sG0 by
      simp [M, LAF, F, mkM, stInit, Machine.comp, gLiftAdversary, shareRight,
        routeCorrupt, IdealFunctionality.toGlobalProtocol, fapakeUniform, fapake, hGinit, PMF.map],
    PMF.bind_map]
  refine congrArg ((S κ {0}).init.eval.bind ·) (funext fun sS => ?_)
  dsimp only [Function.comp_def, globalOfflineCheckEnv]
  uc_norm! [BitString.eval_uniformBits]
  refine congrArg ((BitString.uniformList κ).bind ·) (funext fun pw => ?_)
  have hstep2 : (M.handle (.inl (.inl (1, .register ⟨[]⟩ pw)))).run (mkM sS stInit sG0) =
      pure ((none : Option (APAKEOutput (List Bool))), mkM sS (fapakeC0State κ pw false) sG0) := by
    change Equiv.prodAssoc _ _ _ <$> (G κ).runFrom (Equiv.prodAssoc _ _ _ <$> F.runFrom
      ((StateT.lift (ProbOracleComp.query (.inl (.inl (1, .register ⟨[]⟩ pw))))).run sS)
        stInit) sG0 = _
    uc_norm
  have hsimStep (q : RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (sSi : (S κ {0}).State) (d : Bool) (g : (G κ).State) :
      Machine.closeEval ((M.handle (.inl (.inr q))).run (mkM sSi (fapakeC0State κ pw d) g)) =
        (ProbOracleComp.runWith (fapakeC0RealStep G κ pw) (((S κ {0}).handle q).run sSi)
            (d, g)).map fun x => (x.1.1, mkM x.1.2 (fapakeC0State κ pw x.2.1) x.2.2) := by
    rw [Machine.closeEval_comp_handle LAF (G κ) (.inl (.inr q)) (sSi, fapakeC0State κ pw d) g]
    have hrun := closeEval_fapake_C0_liftNetWithG G keyLen κ pw
      (((S κ {0}).handle q).run sSi) (d, g)
    dsimp only at hrun
    uc_norm! [Machine.runFrom_comp] at hrun
    have hproj := congrArg (PMF.map fun y => (y.1.1, ((y.1.2, y.2.1), y.2.2))) hrun
    uc_norm at hproj
    have hLAF : (LAF.handle (.inl (.inr q))).run (sSi, fapakeC0State κ pw d) =
        (fun y => (y.1.1, (y.1.2, y.2))) <$>
          F.runFrom (liftNetWithG (((S κ {0}).handle q).run sSi)) (fapakeC0State κ pw d) := rfl
    rw [hLAF]
    uc_norm
    exact hproj
  rw [hstep2]
  uc_norm
  rw [hsimStep qDeliv sS false sG0]
  uc_norm
  simp only [simProg, ProbOracleComp.runWith_bind, PMF.bind_bind]
  refine congrArg ((ProbOracleComp.runWith _ _ _).bind ·) (funext fun ⟨⟨_, sS₁⟩, d₁, g₁⟩ => ?_)
  dsimp only [Function.comp_def]
  rw [hsimStep qRead sS₁ d₁ g₁]
  uc_norm
  refine congrArg ((ProbOracleComp.runWith _ _ _).bind ·) (funext fun ⟨⟨r, sS'⟩, d₂, g₂⟩ => ?_)
  dsimp only [Function.comp_def]
  rcases r with _ | (((_ | ⟨salt, rw⟩) | _ | _ | _) | _) <;>
    try solve | simp [fapakeC0CheckStep, Machine.runFrom_pure, Machine.closeEval_pure]
  let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
  have hstep4 : Machine.closeEval
        ((M.handle (.inr (envHashQ hq))).run (mkM sS' (fapakeC0State κ pw d₂) g₂)) =
      (Machine.closeEval (((G κ).handle (envHashQ hq)).run g₂)).map fun x =>
        (x.1, mkM sS' (fapakeC0State κ pw d₂) x.2) := by
    rw [Machine.closeEval_comp_handle LAF (G κ) (.inr (envHashQ hq))
        (sS', fapakeC0State κ pw d₂) g₂,
      show (LAF.handle (.inr (envHashQ hq))).run (sS', fapakeC0State κ pw d₂) =
          (fun v => (v, (sS', fapakeC0State κ pw d₂))) <$> ProbOracleComp.query (envHashQ hq) by
        change Equiv.prodAssoc _ _ _ <$> F.runFrom
          ((StateT.lift (ProbOracleComp.query (.inr (envHashQ hq)))).run sS')
            (fapakeC0State κ pw d₂) = _
        uc_norm]
    uc_norm
  dsimp only [fapakeC0CheckStep]
  uc_norm
  rw [hstep4]
  uc_norm

/-- Parametric ideal-world offline-check upper bound: against `(fapakeUniform, G)` on `C = {0}`,
every `pS`-bounded simulator passes `globalOfflineCheckEnv` with probability at most
`2 * pS.eval κ / 2 ^ κ + outBound` whenever `G` admits a password-tracking invariant whose fresh
queries match any fixed digest `rw` with probability at most `outBound`. -/
theorem eval_globalExec_fapake_global_offlineCheck_le {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (keyLen : ℕ → ℕ)
    (envHashQ : PAKEtoAPAKEHashQuery → ιG) (toBits : ∀ q, GSpec (envHashQ q) → List Bool)
    (queryPw : ιG → Option (List Bool))
    (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) GSpec)
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) (κ : ℕ) (z : List Bool)
    (sG0 : (G κ).State) (hGinit : (G κ).init = pure sG0)
    (Inv : (G κ).State → List (List Bool) → Prop) (hInv0 : Inv sG0 [])
    (hInvStep : ∀ gq sG ws r sG', Inv sG ws →
      (r, sG') ∈ (Machine.closeEval (((G κ).handle gq).run sG)).support →
      Inv sG' (match queryPw gq with | some w => w :: ws | none => ws))
    (hInvMono : ∀ sG ws w, Inv sG ws → Inv sG (w :: ws))
    (outBound : ℝ≥0∞)
    (hInvFresh : ∀ sG ws pw salt rw, Inv sG ws → pw ∉ ws →
      let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
      ((Machine.closeEval (((G κ).handle (envHashQ hq)).run sG)).map fun x =>
        decide (toBits hq x.1 = rw)) true ≤ outBound) :
    (GlobalExec G (fapakeUniform keyLen).toGlobalProtocol S {0}
        (globalOfflineCheckEnv envHashQ toBits) κ z).eval true ≤
      (((2 * pS.eval κ : ℕ) : ℝ≥0∞) / 2 ^ κ) + outBound := by
  let qDeliv : RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ := .inr (.inl (.deliverRegister ⟨[]⟩))
  let qRead : RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ := .inr (.inl (.readPwdFile ⟨[]⟩))
  let simProg (sS : (S κ {0}).State) := do
    let (_, sS₁) ← ((S κ {0}).handle qDeliv).run sS
    ((S κ {0}).handle qRead).run sS₁
  rw [eval_globalExec_fapake_C0_offlineCheck G keyLen envHashQ toBits S κ z sG0 hGinit,
    PMF.bind_apply]
  refine (tsum_le_tsum
      (g := fun sS => (S κ {0}).init.eval sS *
        ((((2 * pS.eval κ : ℕ) : ℝ≥0∞) / 2 ^ κ) + outBound))
      fun sS => mul_le_mul_right ?_ _).trans_eq
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  have hsimBd : OracleComp.IsQueryBounded (simProg sS) (2 * pS.eval κ) :=
    (((hS κ {0}).2 qDeliv sS).bind fun x => (hS κ {0}).2 qRead x.2).mono (by omega)
  let runB := ProbOracleComp.runWith (fapakeC0BlindStep G queryPw κ)
    (simProg sS) ((false, sG0), [])
  have hstepSupp (q st ws r st' ws')
      (hm : (r, (st', ws')) ∈ (fapakeC0BlindStep G queryPw κ q (st, ws)).support) :
      ws'.length ≤ ws.length + 1 ∧ (∀ pw, pw ∈ ws → pw ∈ ws') ∧
        (Inv st.2 ws → Inv st'.2 ws') := by
    cases q with
    | inl nq =>
      supp_cases hm [fapakeC0BlindStep]
      cases (blindFapakeC0Step nq st.1).2 with
      | none => exact ⟨Nat.le_succ _, fun _ h => h, id⟩
      | some w => exact ⟨le_rfl, fun _ h => List.mem_cons_of_mem w h, hInvMono st.2 ws w⟩
    | inr gq =>
      supp_cases hm [fapakeC0BlindStep] with ⟨⟨v, g2⟩, hm2, rfl, rfl, rfl⟩
      exact ⟨by cases queryPw gq <;> simp, fun _ h => by cases queryPw gq <;> simp [h],
        fun h0 => hInvStep gq st.2 ws v g2 h0 hm2⟩
  refine ((by
      rw [PMF.bind_apply, PMF.bind_apply]
      exact tsum_le_tsum fun pw => mul_le_mul_right (runWith_le_blind_with_watched pw
        (fapakeC0RealStep G κ pw) (fapakeC0BlindStep G queryPw κ) Eq
        (fun q st ws r st' ws' hm hmem => (hstepSupp q st ws r st' ws' hm).2.1 pw hmem)
        (fun q st stB ws heq _ => by
          subst heq
          cases q with
          | inl nq =>
            by_cases hhit : st.1 = true ∧ nq = .inr (.offlineTestPwd ⟨[]⟩ pw)
            · rcases hhit with ⟨hd, rfl⟩
              exact .inl fun r st' ws' hm => by
                supp_cases hm [fapakeC0BlindStep, blindFapakeC0Step]
                simp [hd]
            · refine .inr ⟨fun st' => (st', match (blindFapakeC0Step nq st.1).2 with
                  | some w => w :: ws | none => ws), fun _ _ _ => rfl, ?_⟩
              have hrep : realFapakeC0Step pw nq st.1 = (blindFapakeC0Step nq st.1).1 := by
                rcases nq with _ | (_ | _ | _ | _ | _ | _ | _ | _ | ⟨uid, pwGuess⟩ | _ | _ | _ | _)
                all_goals try rfl
                cases hd : st.1
                · simp [realFapakeC0Step, blindFapakeC0Step]
                · rcases eq_or_ne uid ⟨[]⟩ with rfl | hu
                  · simp [realFapakeC0Step, blindFapakeC0Step,
                      show pwGuess ≠ pw from fun h => hhit ⟨hd, by rw [h]⟩]
                  · simp [realFapakeC0Step, blindFapakeC0Step, hu]
              simp [fapakeC0BlindStep, fapakeC0RealStep, hrep]
          | inr gq =>
            exact .inr ⟨fun st' => (st', match queryPw gq with | some w => w :: ws | none => ws),
              fun _ _ _ => rfl, by
                simp only [fapakeC0BlindStep, fapakeC0RealStep, PMF.map_comp]
                rfl⟩)
        (simProg sS) (fapakeC0CheckStep G envHashQ toBits κ pw)
        (fun x => if pw ∈ x.2.2 then PMF.pure true
          else fapakeC0CheckStep G envHashQ toBits κ pw (x.1, x.2.1))
        (fun | _, _, _, _, rfl, hnot => by simp [hnot])
        (fun _ _ _ hmem => by simp [hmem]) (false, sG0) (false, sG0) [] rfl) _ : _ ≤ _)).trans
    (bind_uniformList_blind_le κ (2 * pS.eval κ) outBound runB (fun x => x.2.2)
      (fun pw x => fapakeC0CheckStep G envHashQ toBits κ pw (x.1, x.2.1))
      (fun ⟨_, _, _⟩ hm' => by
        simpa using runWith_watched_length_le (fapakeC0BlindStep G queryPw κ)
          (fun q st0 w0 r st1 w1 hs => (hstepSupp q st0 w0 r st1 w1 hs).1)
          (simProg sS) hsimBd (false, sG0) [] hm')
      fun pw ⟨⟨r, sS'⟩, ⟨d', g'⟩, ws'⟩ hm' hpw => by
        have hInv := ProbOracleComp.runWith_invariant (fapakeC0BlindStep G queryPw κ)
          (fun st => Inv st.1.2 st.2)
          (fun q ⟨st0, w0⟩ h0 r ⟨st1, w1⟩ hs => (hstepSupp q st0 w0 r st1 w1 hs).2.2 h0)
          (simProg sS) ((false, sG0), []) hInv0 (r, sS') ((d', g'), ws') hm'
        rcases r with _ | (((_ | ⟨salt, rw⟩) | _ | _ | _) | _) <;>
          try solve | simp [fapakeC0CheckStep]
        exact hInvFresh g' ws' pw salt rw hInv hpw)

/-- Turns real-world acceptance `= PMF.pure true` and ideal-world upper bound
`≤ 2 * pS.eval κ / 2 ^ κ + c` (in `ℝ≥0∞`) for `globalOfflineCheckEnv` into the quantitative `ℝ≥0`
lower bound `1 ≤ gAdvantage + 2 * pS.eval κ / 2 ^ κ + c`. -/
theorem gAdvantage_of_offlineCheck_le {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec)
    (proto : GlobalProtocol 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKEGlobalNetQ PAKEtoAPAKEGlobalNetR GSpec)
    (keyLen : ℕ → ℕ)
    (envHashQ : PAKEtoAPAKEHashQuery → ιG) (toBits : ∀ q, GSpec (envHashQ q) → List Bool)
    (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) GSpec)
    {pS : Polynomial ℕ} {κ : ℕ} {z : List Bool} {c : ℝ≥0}
    (hreal : (GlobalExec G proto (gDummyAdversary 2 _ _ _) {0}
      (globalOfflineCheckEnv envHashQ toBits) κ z).eval = PMF.pure true)
    (hideal : (GlobalExec G (fapakeUniform keyLen).toGlobalProtocol S {0}
      (globalOfflineCheckEnv envHashQ toBits) κ z).eval true ≤
      (((2 * pS.eval κ : ℕ) : ℝ≥0∞) / 2 ^ κ) + (c : ℝ≥0∞)) :
    (1 : ℝ≥0) ≤
      gAdvantage G proto (fapakeUniform keyLen).toGlobalProtocol (gDummyAdversary 2 _ _ _) S {0}
        (globalOfflineCheckEnv envHashQ toBits) κ z +
      ((2 * pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ + c := by
  have hsucc : Game.succProbability (GlobalExec G (fapakeUniform keyLen).toGlobalProtocol S {0}
      (globalOfflineCheckEnv envHashQ toBits) κ z).eval ≤
      ((2 * pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ + c := by
    ennreal_to_nnreal [Game.succProbability] using hideal
  rw [gAdvantage, hreal, Game.advantage_pure_true_left, add_assoc]
  exact ((Game.succProbability_add_failProbability _).symm.trans (add_comm _ _)).trans_le
    (add_le_add_right hsucc _)

/-- If `1 ≤ ν κ + 2 * pS(κ) / 2 ^ κ + 1 / 2 ^ bits κ` with `1 ≤ bits κ` eventually, then `ν` is not
negligible. -/
theorem not_negligible_of_offlineCheck_ge {bits : ℕ → ℕ} {pS : Polynomial ℕ} {ν : ℕ → ℝ≥0}
    (hbits : ∀ᶠ κ in Filter.atTop, 1 ≤ bits κ)
    (hge : ∀ κ, (1 : ℝ≥0) ≤ ν κ + ((2 * pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ +
      (1 : ℝ≥0) / (2 : ℝ≥0) ^ (bits κ)) :
    ¬ Negligible ν := by
  intro hν
  have hpoly : Negligible (fun κ => ((2 * pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    negligible
  refine not_negligible_of_eventually_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) ?_ (hν.add hpoly)
  filter_upwards [hbits] with κ hκ
  have hinv : (1 : ℝ≥0) / (2 : ℝ≥0) ^ (bits κ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num)
      ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by norm_num) hκ))
  exact (NNReal.eq (by norm_num) : (1 / 2 : ℝ≥0) = 1 - 1 / 2).trans_le
    (tsub_le_iff_right.mpr ((hge κ).trans (add_le_add_right hinv _)))

/-- Turns an eventual `1 ≤ gAdvantage + 2 * pS(κ) / 2 ^ κ + 1 / 2 ^ bits κ` lower bound for the
`5`-call offline-check environment (with `1 ≤ bits κ` eventually) into `¬ GRealizes`. -/
theorem not_gRealizes_of_offlineCheck_ge {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec)
    (proto : GlobalProtocol 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKEGlobalNetQ PAKEtoAPAKEGlobalNetR GSpec)
    (keyLen bits : ℕ → ℕ)
    (envHashQ : PAKEtoAPAKEHashQuery → ιG) (toBits : ∀ q, GSpec (envHashQ q) → List Bool)
    (hbits : ∀ᶠ κ in Filter.atTop, 1 ≤ bits κ)
    (hge : ∀ (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
        (APAKEBackQ (List Bool)) APAKEBackR
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) GSpec)
        (pS : Polynomial ℕ), S.PolyBounded pS → ∀ κ,
        (1 : ℝ≥0) ≤
          gAdvantage G proto (fapakeUniform keyLen).toGlobalProtocol
            (gDummyAdversary 2 _ _ _) S {0} (globalOfflineCheckEnv envHashQ toBits) κ [] +
          ((2 * pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ + (1 : ℝ≥0) / (2 : ℝ≥0) ^ (bits κ)) :
    ¬ GRealizes G proto (fapakeUniform keyLen) := by
  intro hreal
  obtain ⟨S, pS, hS, hsim⟩ := hreal _ _ (gDummyAdversary 2 _ _ _) 1
    (gDummyAdversary_polyBounded 2 _ _ _)
  obtain ⟨ν, hν, hadv⟩ := hsim 5
  exact not_negligible_of_offlineCheck_ge hbits (fun κ =>
    (hge S pS hS κ).trans (by
      gcongr
      exact hadv {0} (globalOfflineCheckEnv envHashQ toBits)
        (globalOfflineCheckEnv_polyBounded _ _) κ [])) hν

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
