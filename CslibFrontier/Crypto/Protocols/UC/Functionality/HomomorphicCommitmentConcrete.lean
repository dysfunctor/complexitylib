/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Concrete security, monotonicity, and sharpness for `fHCom`, `fHCom2`, and `fHComAnd`

This module provides **original library infrastructure** establishing concrete bounds, capacity
monotonicity, ideal security invariants, and sharpness witnesses for the ideal homomorphic
bit-commitment functionalities `fHCom`, `fHCom2`, and `fHComAnd` in
`CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment`:

1. **Capacity monotonicity (`exec_fHCom_cap_mono_eq`, `exec_fHCom2_cap_mono_eq`,
   `exec_fHComAnd_cap_mono_eq`):** exact dummy-adversary execution invariance and `0`-error concrete
   indistinguishability (`fHCom_cap_mono_indistinguishableWithin`,
   `fHCom2_cap_mono_indistinguishableWithin`, `fHComAnd_cap_mono_indistinguishableWithin`) whenever
   all committed slot indices stay below `cap₁ κ`.
2. **Write-once slots and post-commit linear-opening binding:** reachable-state invariants
   (`execMachine_fHCom_inv`, `execMachine_fHCom2_inv`) holding for every adversary and corruption
   set `C`, implying out-of-capacity slot emptiness (`cap ≤ id`), write-once slot persistence,
   opening consistency, and `0`-error concrete equivocation and XOR-homomorphism binding
   (`fHCom_openEquiv_succWithin`, `fHCom_linHom_succWithin`, `fHCom2_linHom_succWithin`).
3. **Pre-open and XOR-even linear-opening hiding:** `0`-error hiding both for unopened challenge
   slots (`fHCom_hiding_indistinguishableWithin`) and for paired challenge slots `(id₀, id₁)` when
   `openLin ids` is restricted to even parity `(ids.count id₀ + ids.count id₁) % 2 = 0`
   (`fHCom_xorOpen_indistinguishableWithin`).
4. **Committed-AND integrity and soundness (`fHComAnd`):** reachable-state invariant
   (`execMachine_fHComAnd_inv`) and `0`-error concrete AND soundness
   (`fHComAnd_andSound_succWithin`) ensuring any verified AND triple satisfies `d = a && b`.
5. **Sharpness and separation witnesses:** explicit low-query `dummyAdversary` witnesses achieving
   advantage or success probability `1` (refuting any `< 1` bound) at the capacity boundary
   (`hcomCapBoundaryEnv`), on odd-parity openings (`hcomOddOpenAttack`), and against an unchecked
   AND functionality (`brokenAndHCom`, `hcomBrokenAndAttack`).

## Scope and model conventions

All bounds hold in the static-corruption, pull-port typed UC execution model of
`CslibFrontier.Crypto.Protocols.UC.Execution`. Zero-error theorems proven universally over
`{Within}` hold without runtime or query-budget preconditions of their own.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### 1. Shared ideal-functionality simulation helper & capacity monotonicity -/

private theorem ideal_dummy_exec_eq_of_pure_rel {n : ℕ} {I O BackQ BackR : Type}
    (f₁ f₂ : IdealFunctionality n I O BackQ BackR) (C : Finset (Fin n))
    (env : Environment n I O (RoutedNetQ n I BackQ) (RoutedNetR O BackR)) (κ : ℕ) (z : List Bool)
    {init₁ : f₁.State} {init₂ : f₂.State}
    {in₁ : Fin n → I → f₁.State → Option O × f₁.State}
    {in₂ : Fin n → I → f₂.State → Option O × f₂.State}
    {bk₁ : BackQ → f₁.State → BackR × f₁.State}
    {bk₂ : BackQ → f₂.State → BackR × f₂.State}
    (hinit : f₁.init κ C = pure init₁ ∧ f₂.init κ C = pure init₂)
    (hin_eq : (∀ i x s, (f₁.onInput i x).run s = pure (in₁ i x s)) ∧
      (∀ i x s, (f₂.onInput i x).run s = pure (in₂ i x s)))
    (hbk_eq : (∀ q s, (f₁.onBackdoor q).run s = pure (bk₁ q s)) ∧
      (∀ q s, (f₂.onBackdoor q).run s = pure (bk₂ q s)))
    (R : f₁.State → f₂.State → Prop)
    (QAllow : (Fin n × I) ⊕ RoutedNetQ n I BackQ → Prop) (IAllow : I → Prop)
    (hQ : ∀ i x, QAllow (.inl (i, x)) ∨ QAllow (.inr (.inl (i, x))) → IAllow x)
    (hR₀ : R init₁ init₂)
    (hinput : ∀ i x s₁ s₂, R s₁ s₂ → IAllow x →
      (in₁ i x s₁).1 = (in₂ i x s₂).1 ∧ R (in₁ i x s₁).2 (in₂ i x s₂).2)
    (hback : ∀ bq s₁ s₂, R s₁ s₂ →
      (bk₁ bq s₁).1 = (bk₂ bq s₂).1 ∧ R (bk₁ bq s₁).2 (bk₂ bq s₂).2)
    (hprog : (env κ z).QueriesSatisfy QAllow) :
    exec f₁.toProtocol (dummyAdversary n _ _) C env κ z =
      exec f₂.toProtocol (dummyAdversary n _ _) C env κ z := by
  rw [exec_dummyAdversary, exec_dummyAdversary]
  let M₁ := corruptRouter C (f₁.toProtocol κ C)
  let M₂ := corruptRouter C (f₂.toProtocol κ C)
  have hrun : M₁.runFrom (env κ z) init₁ >>= (fun p => pure p.1) =
      M₂.runFrom (env κ z) init₂ >>= (fun p => pure p.1) := by
    refine Machine.runFrom_intertwine M₁ M₂ QAllow R (env κ z) hprog init₁ init₂
      hR₀ (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl) ?_
    intro q s₁' s₂' k₁ k₂ hq hR' hcont
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
    · by_cases hi : i ∈ C
      · simp only [M₁, M₂, corruptRouter_handle_inl_of_mem, hi, StateT.run_pure, pure_bind]
        exact hcont none s₁' s₂' hR'
      · rcases hinput i x s₁' s₂' hR' (hQ i x (.inl hq)) with ⟨hout, hs'⟩
        simp only [M₁, M₂, corruptRouter_handle_inl_of_notMem _ _ hi,
          IdealFunctionality.toProtocol]
        change ProbOracleComp.sample ((f₁.onInput i x).run s₁') >>= k₁ =
          ProbOracleComp.sample ((f₂.onInput i x).run s₂') >>= k₂
        rw [hin_eq.1 i x s₁', hin_eq.2 i x s₂',
          show in₂ i x s₂' = ((in₁ i x s₁').1, (in₂ i x s₂').2) from Prod.ext hout.symm rfl]
        erw [ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, pure_bind, pure_bind]
        exact hcont (in₁ i x s₁').1 (in₁ i x s₁').2 (in₂ i x s₂').2 hs'
    · by_cases hi : i ∈ C
      · rcases hinput i x s₁' s₂' hR' (hQ i x (.inr hq)) with ⟨hout, hs'⟩
        simp only [M₁, M₂, corruptRouter_handle_inr_inl_of_mem _ _ hi,
          IdealFunctionality.toProtocol]
        erw [StateT.run_map, StateT.run_map]
        change (Prod.map Sum.inl id <$> ProbOracleComp.sample ((f₁.onInput i x).run s₁')) >>= k₁ =
          (Prod.map Sum.inl id <$> ProbOracleComp.sample ((f₂.onInput i x).run s₂')) >>= k₂
        rw [hin_eq.1 i x s₁', hin_eq.2 i x s₂',
          show in₂ i x s₂' = ((in₁ i x s₁').1, (in₂ i x s₂').2) from Prod.ext hout.symm rfl]
        erw [ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, map_pure, map_pure,
          pure_bind, pure_bind]
        exact hcont (.inl (in₁ i x s₁').1) (in₁ i x s₁').2 (in₂ i x s₂').2 hs'
      · simp only [M₁, M₂, corruptRouter_handle_inr_inl_of_notMem _ _ hi, StateT.run_pure,
          pure_bind]
        exact hcont (.inl none) s₁' s₂' hR'
    · rcases hback bq s₁' s₂' hR' with ⟨hout, hs'⟩
      simp only [M₁, M₂, corruptRouter_handle_inr_inr, IdealFunctionality.toProtocol]
      erw [StateT.run_map, StateT.run_map]
      change (Prod.map Sum.inr id <$> ProbOracleComp.sample ((f₁.onBackdoor bq).run s₁')) >>= k₁ =
        (Prod.map Sum.inr id <$> ProbOracleComp.sample ((f₂.onBackdoor bq).run s₂')) >>= k₂
      rw [hbk_eq.1 bq s₁', hbk_eq.2 bq s₂',
        show bk₂ bq s₂' = ((bk₁ bq s₁').1, (bk₂ bq s₂').2) from Prod.ext hout.symm rfl]
      erw [ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, map_pure, map_pure,
        pure_bind, pure_bind]
      exact hcont (.inr (bk₁ bq s₁').1) (bk₁ bq s₁').2 (bk₂ bq s₂').2 hs'
  have hi₁ : M₁.init = pure init₁ := by
    simpa [M₁, corruptRouter, IdealFunctionality.toProtocol] using hinit.1
  have hi₂ : M₂.init = pure init₂ := by
    simpa [M₂, corruptRouter, IdealFunctionality.toProtocol] using hinit.2
  dsimp only [Machine.run, Machine.link]
  rw [hi₁, hi₂]
  erw [ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, pure_bind, pure_bind]
  exact congrArg _ (by simpa [bind_pure_comp] using hrun)

/-- A query on an `HComInput` routed execution port (`fHCom` or `fHCom2`) commits only to slots
`< limit`. -/
@[expose] def HComQueryWithinCap {BackQ : Type} (limit : ℕ) :
    (Fin 2 × HComInput) ⊕ RoutedNetQ 2 HComInput BackQ → Prop
  | .inl (_, .commit id _) => id < limit
  | .inr (.inl (_, .commit id _)) => id < limit
  | _ => True

/-- Every `HComInput` commit query issued by `test.env κ test.aux` targets a slot `< cap κ`. -/
@[expose] def HComWithinCap {BackQ : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (test : UCTest 2 HComInput HComOutput (RoutedNetQ 2 HComInput BackQ)
      (RoutedNetR HComOutput (Option HComOutput))) : Prop :=
  (test.env κ test.aux).QueriesSatisfy (HComQueryWithinCap (cap κ))

/-- A query on the `fHComAnd` routed execution port commits only to slots `< limit`. -/
@[expose] def HComAndQueryWithinCap (limit : ℕ) :
    (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput HComAndBackdoor → Prop
  | .inl (_, .commit id _) => id < limit
  | .inr (.inl (_, .commit id _)) => id < limit
  | _ => True

/-- Every `fHComAnd` commit query issued by `test.env κ test.aux` targets a slot `< cap κ`. -/
@[expose] def HComAndWithinCap (cap : ℕ → ℕ) (κ : ℕ)
    (test : UCTest 2 HComAndInput HComAndOutput (RoutedNetQ 2 HComAndInput HComAndBackdoor)
      (RoutedNetR HComAndOutput (Option HComAndOutput))) : Prop :=
  (test.env κ test.aux).QueriesSatisfy (HComAndQueryWithinCap (cap κ))

private def HComCapRel (cap₁ cap₂ : ℕ) (s₁ s₂ : HComState) : Prop :=
  s₁.cap = cap₁ ∧ s₂.cap = cap₂ ∧
  s₁.bits = s₂.bits ∧ s₁.comDelivered = s₂.comDelivered ∧
  s₁.opened = s₂.opened ∧ s₁.openDelivered = s₂.openDelivered ∧
  s₁.aborted = s₂.aborted

private def HComInputCap (cap : ℕ) : HComInput → Prop
  | .commit id _ => id < cap
  | _ => True

private def HComAndInputCap (cap : ℕ) : HComAndInput → Prop
  | .commit id _ => id < cap
  | _ => True

private theorem hcomStepSender_capRel {cap₁ cap₂ : ℕ} (hle : cap₁ ≤ cap₂)
    {s₁ s₂ : HComState} (hrel : HComCapRel cap₁ cap₂ s₁ s₂) {x : HComInput}
    (hx : HComInputCap cap₁ x) :
    (s₁.stepSender x).1 = (s₂.stepSender x).1 ∧
      HComCapRel cap₁ cap₂ (s₁.stepSender x).2 (s₂.stepSender x).2 := by
  rcases s₁ with ⟨c₁, b₁, cd₁, o₁, od₁, a₁⟩
  rcases s₂ with ⟨c₂, b₂, cd₂, o₂, od₂, a₂⟩
  rcases hrel with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases x with
  | commit id b =>
    have hid₁ : id < c₁ := hx
    have hid₂ : id < c₂ := Nat.lt_of_lt_of_le hx hle
    simp only [HComState.stepSender, hid₁, hid₂, decide_true, Bool.true_and]
    cases b₁ id <;> simp [HComCapRel]
  | openLin ids =>
    simp only [HComState.stepSender, HComState.allCommitted, HComCapRel]
    by_cases hall : (ids.all fun id => (b₁ id).isSome) = true <;> simp [hall]
  | queryCommit id => simp [HComState.stepSender, HComCapRel]
  | queryOpen ids => simp [HComState.stepSender, HComCapRel]

private theorem hcomStepInput_capRel {sender : Fin 2} {cap₁ cap₂ : ℕ} (hle : cap₁ ≤ cap₂)
    {s₁ s₂ : HComState} (hrel : HComCapRel cap₁ cap₂ s₁ s₂) {i : Fin 2} {x : HComInput}
    (hx : HComInputCap cap₁ x) :
    (s₁.stepInput sender i x).1 = (s₂.stepInput sender i x).1 ∧
      HComCapRel cap₁ cap₂ (s₁.stepInput sender i x).2 (s₂.stepInput sender i x).2 := by
  by_cases hi : i = sender
  · simpa [HComState.stepInput, hi] using hcomStepSender_capRel hle hrel hx
  · rcases s₁ with ⟨c₁, b₁, cd₁, o₁, od₁, a₁⟩
    rcases s₂ with ⟨c₂, b₂, cd₂, o₂, od₂, a₂⟩
    rcases hrel with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases x <;> simp [HComState.stepInput, hi, HComState.stepReceiver, HComCapRel]

private theorem hcomStepBackdoor_capRel {cap₁ cap₂ : ℕ}
    {s₁ s₂ : HComState} (hrel : HComCapRel cap₁ cap₂ s₁ s₂) (q : HComBackdoor) :
    (s₁.stepBackdoor q).1 = (s₂.stepBackdoor q).1 ∧
      HComCapRel cap₁ cap₂ (s₁.stepBackdoor q).2 (s₂.stepBackdoor q).2 := by
  rcases s₁ with ⟨c₁, b₁, cd₁, o₁, od₁, a₁⟩
  rcases s₂ with ⟨c₂, b₂, cd₂, o₂, od₂, a₂⟩
  rcases hrel with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases q with
  | queryCommit id => simp [HComState.stepBackdoor, HComCapRel]
  | queryOpen ids => simp [HComState.stepBackdoor, HComCapRel]
  | deliverCommit id =>
    simp only [HComState.stepBackdoor]
    split_ifs <;> simp [HComCapRel]
  | deliverOpen ids =>
    simp only [HComState.stepBackdoor]
    split_ifs <;> simp [HComCapRel]
  | abort => simp [HComState.stepBackdoor, HComCapRel]

/-- Increasing capacity `cap₁ κ ≤ cap₂ κ` preserves the exact execution of `fHCom sender` whenever
all commit queries target slots `< cap₁ κ`. -/
theorem exec_fHCom_cap_mono_eq {sender : Fin 2} {cap₁ cap₂ : ℕ → ℕ} {κ : ℕ}
    (hle : cap₁ κ ≤ cap₂ κ) (C : Finset (Fin 2))
    (env : Environment 2 HComInput HComOutput (RoutedNetQ 2 HComInput HComBackdoor)
      (RoutedNetR HComOutput (Option HComOutput)))
    (z : List Bool) (hcap : (env κ z).QueriesSatisfy (HComQueryWithinCap (cap₁ κ))) :
    exec (fHCom sender cap₁).toProtocol (dummyAdversary 2 _ _) C env κ z =
      exec (fHCom sender cap₂).toProtocol (dummyAdversary 2 _ _) C env κ z :=
  ideal_dummy_exec_eq_of_pure_rel (fHCom sender cap₁) (fHCom sender cap₂) C env κ z
    ⟨rfl, rfl⟩ ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    (HComCapRel (cap₁ κ) (cap₂ κ)) (HComQueryWithinCap (cap₁ κ)) (HComInputCap (cap₁ κ))
    (fun _ x hx => by cases x <;> rcases hx with h | h <;> exact h)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun _ _ _ _ hs hx => hcomStepInput_capRel hle hs hx)
    (fun bq _ _ hs => hcomStepBackdoor_capRel hs bq) hcap

/-- Concrete capacity monotonicity for `fHCom`: `0`-error indistinguishability under any
admissibility predicate `Within` enforcing `HComWithinCap cap₁`. -/
theorem fHCom_cap_mono_indistinguishableWithin {sender : Fin 2} {cap₁ cap₂ : ℕ → ℕ}
    (hle : ∀ κ, cap₁ κ ≤ cap₂ κ) {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 HComInput HComOutput (RoutedNetQ 2 HComInput HComBackdoor)
      (RoutedNetR HComOutput (Option HComOutput)) → Prop} :
    Game.IndistinguishableWithin
      (ucDummyGame (fHCom sender cap₁).toProtocol)
      (ucDummyGame (fHCom sender cap₂).toProtocol)
      (fun κ r test => Within κ r test ∧ HComWithinCap cap₁ κ test) (fun _ _ => 0) := by
  intro κ _ test ⟨_, hcap⟩
  rw [ucDummyGame, ucGame, ucDummyGame, ucGame,
    exec_fHCom_cap_mono_eq (hle κ) test.corrupted test.env test.aux hcap]
  exact (Game.advantage_self _).le

/-- Increasing capacity `cap₁ κ ≤ cap₂ κ` preserves the exact execution of `fHCom2` whenever
all commit queries target slots `< cap₁ κ`. -/
theorem exec_fHCom2_cap_mono_eq {cap₁ cap₂ : ℕ → ℕ} {κ : ℕ}
    (hle : cap₁ κ ≤ cap₂ κ) (C : Finset (Fin 2))
    (env : Environment 2 HComInput HComOutput (RoutedNetQ 2 HComInput HCom2Backdoor)
      (RoutedNetR HComOutput (Option HComOutput)))
    (z : List Bool) (hcap : (env κ z).QueriesSatisfy (HComQueryWithinCap (cap₁ κ))) :
    exec (fHCom2 cap₁).toProtocol (dummyAdversary 2 _ _) C env κ z =
      exec (fHCom2 cap₂).toProtocol (dummyAdversary 2 _ _) C env κ z := by
  refine ideal_dummy_exec_eq_of_pure_rel (fHCom2 cap₁) (fHCom2 cap₂) C env κ z
    ⟨rfl, rfl⟩ ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    (fun s₁ s₂ => ∀ j, HComCapRel (cap₁ κ) (cap₂ κ) (s₁.bank j) (s₂.bank j))
    (HComQueryWithinCap (cap₁ κ)) (HComInputCap (cap₁ κ))
    (fun _ x hx => by cases x <;> rcases hx with h | h <;> exact h)
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ?_ ?_ hcap
  · intro i x s₁ s₂ hs hx
    cases x with
    | commit id b =>
      rcases hcomStepSender_capRel (x := .commit id b) hle (hs i) hx with ⟨hout, hrel⟩
      exact ⟨hout, fun j => by by_cases hj : j = i <;> simp [HCom2State.stepInput, hj, hrel, hs j]⟩
    | openLin ids =>
      rcases hcomStepSender_capRel (x := .openLin ids) hle (hs i) trivial with ⟨hout, hrel⟩
      exact ⟨hout, fun j => by by_cases hj : j = i <;> simp [HCom2State.stepInput, hj, hrel, hs j]⟩
    | queryCommit _ | queryOpen _ =>
      rcases hs (1 - i) with ⟨_, _, _, hcd, ho, hod, ha⟩
      exact ⟨by simp [HCom2State.stepInput, HComState.stepReceiver, hcd, ho, hod, ha], hs⟩
  · intro bq s₁ s₂ hs
    rcases hcomStepBackdoor_capRel (hs bq.sender) bq.cmd with ⟨hout, hrel⟩
    exact ⟨hout, fun j => by
      by_cases hj : j = bq.sender <;> simp [HCom2State.stepBackdoor, hj, hrel, hs j]⟩

/-- Concrete capacity monotonicity for `fHCom2` (`0`-error indistinguishability within
`HComWithinCap cap₁`). -/
theorem fHCom2_cap_mono_indistinguishableWithin {cap₁ cap₂ : ℕ → ℕ}
    (hle : ∀ κ, cap₁ κ ≤ cap₂ κ) {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 HComInput HComOutput (RoutedNetQ 2 HComInput HCom2Backdoor)
      (RoutedNetR HComOutput (Option HComOutput)) → Prop} :
    Game.IndistinguishableWithin
      (ucDummyGame (fHCom2 cap₁).toProtocol)
      (ucDummyGame (fHCom2 cap₂).toProtocol)
      (fun κ r test => Within κ r test ∧ HComWithinCap cap₁ κ test) (fun _ _ => 0) := by
  intro κ _ test ⟨_, hcap⟩
  rw [ucDummyGame, ucGame, ucDummyGame, ucGame,
    exec_fHCom2_cap_mono_eq (hle κ) test.corrupted test.env test.aux hcap]
  exact (Game.advantage_self _).le

private def HComAndCapRel (cap₁ cap₂ : ℕ) (s₁ s₂ : HComAndState) : Prop :=
  (∀ j, HComCapRel cap₁ cap₂ (s₁.hcom.bank j) (s₂.hcom.bank j)) ∧ s₁.andSlots = s₂.andSlots

private theorem hcomAndStepInput_capRel {cap₁ cap₂ : ℕ} (hle : cap₁ ≤ cap₂)
    {s₁ s₂ : HComAndState} (hrel : HComAndCapRel cap₁ cap₂ s₁ s₂) {i : Fin 2} {x : HComAndInput}
    (hx : HComAndInputCap cap₁ x) :
    (s₁.stepInput i x).1 = (s₂.stepInput i x).1 ∧
      HComAndCapRel cap₁ cap₂ (s₁.stepInput i x).2 (s₂.stepInput i x).2 := by
  rcases hrel with ⟨hb, ha⟩
  cases x with
  | commit id b =>
    rcases hcomStepSender_capRel (x := .commit id b) hle (hb i) hx with ⟨hout, hrel⟩
    refine ⟨by simp [HComAndState.stepInput, HCom2State.stepInput, hout], ⟨fun j => ?_, ha⟩⟩
    by_cases hj : j = i <;> simp [HComAndState.stepInput, HCom2State.stepInput, hj, hrel, hb j]
  | openLin ids =>
    rcases hcomStepSender_capRel (x := .openLin ids) hle (hb i) trivial with ⟨hout, hrel⟩
    refine ⟨by simp [HComAndState.stepInput, HCom2State.stepInput, hout], ⟨fun j => ?_, ha⟩⟩
    by_cases hj : j = i <;> simp [HComAndState.stepInput, HCom2State.stepInput, hj, hrel, hb j]
  | queryCommit id =>
    rcases (hb (1 - i)) with ⟨_, _, _, hcd, _, _, hab⟩
    exact ⟨by simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
      hcd, hab], hb, ha⟩
  | queryOpen ids =>
    rcases (hb (1 - i)) with ⟨_, _, _, _, ho, hod, hab⟩
    exact ⟨by simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
      ho, hod, hab], hb, ha⟩
  | proveAnd idA idB idD =>
    have hbEq : (s₁.hcom.bank i).bits = (s₂.hcom.bank i).bits := (hb i).2.2.1
    simp only [HComAndState.stepInput, HComAndState.setAnd, HComAndState.andHolds, bitsAndHolds,
      hbEq, ha, Bool.and_eq_true, decide_eq_true_eq, HComAndCapRel]
    split_ifs <;> exact ⟨rfl, hb, by simp [ha]⟩
  | queryAnd idA idB idD =>
    have hab : (s₁.hcom.bank (1 - i)).aborted = (s₂.hcom.bank (1 - i)).aborted :=
      (hb (1 - i)).2.2.2.2.2.2
    simp only [HComAndState.stepInput, ha, hab]
    cases s₂.andSlots (1 - i) idD with
    | verified idA' idB' =>
      dsimp only
      split_ifs <;> exact ⟨rfl, hb, ha⟩
    | _ => exact ⟨rfl, hb, ha⟩

private theorem hcomAndStepBackdoor_capRel {cap₁ cap₂ : ℕ}
    {s₁ s₂ : HComAndState} (hrel : HComAndCapRel cap₁ cap₂ s₁ s₂) (q : HComAndBackdoor) :
    (s₁.stepBackdoor q).1 = (s₂.stepBackdoor q).1 ∧
      HComAndCapRel cap₁ cap₂ (s₁.stepBackdoor q).2 (s₂.stepBackdoor q).2 := by
  rcases hrel with ⟨hb, ha⟩
  cases q with
  | hcom q' =>
    rcases hcomStepBackdoor_capRel (hb q'.sender) q'.cmd with ⟨hout, hrel⟩
    refine ⟨by simp [HComAndState.stepBackdoor, HCom2State.stepBackdoor, hout], ⟨fun j => ?_, ha⟩⟩
    by_cases hj : j = q'.sender
    · subst hj; simpa [HComAndState.stepBackdoor, HCom2State.stepBackdoor] using hrel
    · simp [HComAndState.stepBackdoor, HCom2State.stepBackdoor, hj, hb j]
  | queryAnd sender idD =>
    have hab : (s₁.hcom.bank sender).aborted = (s₂.hcom.bank sender).aborted :=
      (hb sender).2.2.2.2.2.2
    simp only [HComAndState.stepBackdoor, ha, hab]
    cases s₂.andSlots sender idD <;> exact ⟨rfl, hb, ha⟩
  | deliverAnd sender idD =>
    have hab : (s₁.hcom.bank sender).aborted = (s₂.hcom.bank sender).aborted :=
      (hb sender).2.2.2.2.2.2
    simp only [HComAndState.stepBackdoor, ha, hab]
    cases s₂.andSlots sender idD with
    | pending idA₀ idB₀ =>
      dsimp only
      split_ifs <;> exact ⟨rfl, fun j => by simpa [HComAndState.setAnd] using hb j,
        by simp [HComAndState.setAnd, ha]⟩
    | _ =>
      dsimp only
      split_ifs <;> exact ⟨rfl, hb, ha⟩
  | abortAnd sender idD =>
    simp only [HComAndState.stepBackdoor, ha]
    cases s₂.andSlots sender idD <;> exact ⟨rfl, fun j => by simpa [HComAndState.setAnd] using hb j,
      by simp [HComAndState.setAnd, ha]⟩

/-- Increasing capacity `cap₁ κ ≤ cap₂ κ` preserves the exact execution of `fHComAnd` whenever
all commit queries target slots `< cap₁ κ`. -/
theorem exec_fHComAnd_cap_mono_eq {cap₁ cap₂ : ℕ → ℕ} {κ : ℕ}
    (hle : cap₁ κ ≤ cap₂ κ) (C : Finset (Fin 2))
    (env : Environment 2 HComAndInput HComAndOutput (RoutedNetQ 2 HComAndInput HComAndBackdoor)
      (RoutedNetR HComAndOutput (Option HComAndOutput)))
    (z : List Bool) (hcap : (env κ z).QueriesSatisfy (HComAndQueryWithinCap (cap₁ κ))) :
    exec (fHComAnd cap₁).toProtocol (dummyAdversary 2 _ _) C env κ z =
      exec (fHComAnd cap₂).toProtocol (dummyAdversary 2 _ _) C env κ z :=
  ideal_dummy_exec_eq_of_pure_rel (fHComAnd cap₁) (fHComAnd cap₂) C env κ z
    ⟨rfl, rfl⟩ ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    (HComAndCapRel (cap₁ κ) (cap₂ κ)) (HComAndQueryWithinCap (cap₁ κ)) (HComAndInputCap (cap₁ κ))
    (fun _ x hx => by cases x <;> rcases hx with h | h <;> exact h)
    ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    (fun _ _ _ _ hs hx => hcomAndStepInput_capRel hle hs hx)
    (fun bq _ _ hs => hcomAndStepBackdoor_capRel hs bq) hcap

/-- Concrete capacity monotonicity for `fHComAnd` (`0`-error indistinguishability within
`HComAndWithinCap cap₁`). -/
theorem fHComAnd_cap_mono_indistinguishableWithin {cap₁ cap₂ : ℕ → ℕ}
    (hle : ∀ κ, cap₁ κ ≤ cap₂ κ) {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 HComAndInput HComAndOutput
      (RoutedNetQ 2 HComAndInput HComAndBackdoor)
      (RoutedNetR HComAndOutput (Option HComAndOutput)) → Prop} :
    Game.IndistinguishableWithin
      (ucDummyGame (fHComAnd cap₁).toProtocol)
      (ucDummyGame (fHComAnd cap₂).toProtocol)
      (fun κ r test => Within κ r test ∧ HComAndWithinCap cap₁ κ test) (fun _ _ => 0) := by
  intro κ _ test ⟨_, hcap⟩
  rw [ucDummyGame, ucGame, ucDummyGame, ucGame,
    exec_fHComAnd_cap_mono_eq (hle κ) test.corrupted test.env test.aux hcap]
  exact (Game.advantage_self _).le

/-! ### 2. Write-once slots, out-of-capacity invariants, and linear-opening binding -/

/-- Unary state invariant for `HComState` at capacity `cap`:
1. `s.cap = cap`;
2. out-of-capacity slots `cap ≤ id` remain `none`;
3. every recorded linear opening `s.opened ids = some v` satisfies `s.allCommitted ids = true`
   and `v = xorBits s.bits ids`;
4. delivered commitments and openings correspond to committed slots and recorded openings. -/
structure HComInv (cap : ℕ) (s : HComState) : Prop where
  /-- Capacity matches `cap`. -/
  cap_eq : s.cap = cap
  /-- Out-of-capacity slots stay uncommitted. -/
  bits_none_of_le : ∀ id, cap ≤ id → s.bits id = none
  /-- Recorded linear openings match `xorBits s.bits ids` and require all slots committed. -/
  opened_spec : ∀ ids v, s.opened ids = some v →
    s.allCommitted ids = true ∧ v = xorBits s.bits ids
  /-- Delivered commit receipts correspond to committed slots. -/
  comDelivered_spec : ∀ id, s.comDelivered id = true → (s.bits id).isSome = true
  /-- Delivered opening receipts correspond to recorded openings. -/
  openDelivered_spec : ∀ ids, s.openDelivered ids = true → (s.opened ids).isSome = true

private def HComStepRel (cap : ℕ) (s₁ s₂ : HComState) : Prop :=
  HComInv cap s₁ →
    HComInv cap s₂ ∧
      (∀ id b, s₁.bits id = some b → s₂.bits id = some b) ∧
      (∀ ids v, s₁.opened ids = some v → s₂.opened ids = some v)

private theorem hcomStepRel_refl (cap : ℕ) (s : HComState) : HComStepRel cap s s :=
  fun h => ⟨h, fun _ _ hx => hx, fun _ _ hx => hx⟩

private theorem hcomStepRel_trans {cap : ℕ} {s₁ s₂ s₃ : HComState}
    (h₁₂ : HComStepRel cap s₁ s₂) (h₂₃ : HComStepRel cap s₂ s₃) : HComStepRel cap s₁ s₃ := by
  intro hinv₁
  rcases h₁₂ hinv₁ with ⟨hinv₂, hb₁₂, ho₁₂⟩
  rcases h₂₃ hinv₂ with ⟨hinv₃, hb₂₃, ho₂₃⟩
  exact ⟨hinv₃, fun id b hx => hb₂₃ id b (hb₁₂ id b hx), fun ids v hx => ho₂₃ ids v (ho₁₂ ids v hx)⟩

private theorem hcomInv_init (cap : ℕ) : HComInv cap { cap := cap } where
  cap_eq := rfl
  bits_none_of_le _ _ := rfl
  opened_spec _ _ h := by simp at h
  comDelivered_spec _ h := by simp at h
  openDelivered_spec _ h := by simp at h

private theorem hcomStepSender_stepRel {cap : ℕ} (s : HComState) (x : HComInput) :
    HComStepRel cap s (s.stepSender x).2 := by
  intro hinv
  cases x with
  | commit id b =>
    dsimp only [HComState.stepSender]
    split_ifs with hcond
    · have hlt : id < cap := by
        simpa [hinv.cap_eq] using (Bool.and_eq_true _ _ |>.mp hcond).1
      have hnoneB : (s.bits id).isNone = true := (Bool.and_eq_true _ _ |>.mp hcond).2
      have hnone : s.bits id = none := Option.isNone_iff_eq_none.mp hnoneB
      refine ⟨⟨hinv.cap_eq, ?_, ?_, ?_, hinv.openDelivered_spec⟩, ?_, fun _ _ hx => hx⟩
      · intro j hj
        have hne : j ≠ id := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hj)
        simp [Function.update, hne, hinv.bits_none_of_le j hj]
      · intro ids v hv
        rcases hinv.opened_spec ids v hv with ⟨hall, hval⟩
        exact ⟨allCommitted_update_of_allCommitted hall,
          hval.trans (xorBits_update_of_allCommitted hall hnoneB).symm⟩
      · intro j hj
        by_cases hji : j = id <;> simp [Function.update, hji, hinv.comDelivered_spec j hj]
      · intro j bj hbj
        have hne : j ≠ id := fun h => by subst h; simp [hnone] at hbj
        simp [Function.update, hne, hbj]
    · exact hcomStepRel_refl cap s hinv
  | openLin ids =>
    dsimp only [HComState.stepSender]
    split_ifs with hall
    · refine ⟨⟨hinv.cap_eq, hinv.bits_none_of_le, ?_, hinv.comDelivered_spec, ?_⟩,
        fun _ _ hx => hx, ?_⟩
      · intro ids' v hv
        by_cases heq : ids' = ids
        · subst heq
          simp only [Function.update_self, Option.some.injEq] at hv
          exact ⟨hall, hv.symm⟩
        · dsimp only at hv
          rw [Function.update_of_ne heq] at hv
          exact hinv.opened_spec ids' v hv
      · intro ids' hdel
        by_cases heq : ids' = ids
        · subst heq; simp
        · dsimp only
          rw [Function.update_of_ne heq]
          exact hinv.openDelivered_spec ids' hdel
      · intro ids' v hv
        by_cases heq : ids' = ids
        · subst heq
          have heqv := (hinv.opened_spec ids' v hv).2
          simp [Function.update_self, heqv]
        · simp [Function.update_of_ne heq, hv]
    · exact hcomStepRel_refl cap s hinv
  | queryCommit _ => exact hcomStepRel_refl cap s hinv
  | queryOpen _ => exact hcomStepRel_refl cap s hinv

private theorem hcomStepBackdoor_stepRel {cap : ℕ} (s : HComState) (q : HComBackdoor) :
    HComStepRel cap s (s.stepBackdoor q).2 := by
  intro hinv
  cases q with
  | queryCommit _ => exact hcomStepRel_refl cap s hinv
  | queryOpen _ => exact hcomStepRel_refl cap s hinv
  | deliverCommit id =>
    dsimp only [HComState.stepBackdoor]
    split_ifs with hcond
    · have hsome : (s.bits id).isSome = true := (Bool.and_eq_true _ _ |>.mp hcond).2
      refine ⟨⟨hinv.cap_eq, hinv.bits_none_of_le, hinv.opened_spec, ?_, hinv.openDelivered_spec⟩,
        fun _ _ hx => hx, fun _ _ hx => hx⟩
      intro j hj
      by_cases hji : j = id
      · subst hji; simp [hsome]
      · dsimp only at hj
        rw [Function.update_of_ne hji] at hj
        exact hinv.comDelivered_spec j hj
    · exact hcomStepRel_refl cap s hinv
  | deliverOpen ids =>
    dsimp only [HComState.stepBackdoor]
    split_ifs with hcond
    · have hsome : (s.opened ids).isSome = true := (Bool.and_eq_true _ _ |>.mp hcond).2
      refine ⟨⟨hinv.cap_eq, hinv.bits_none_of_le, hinv.opened_spec, hinv.comDelivered_spec, ?_⟩,
        fun _ _ hx => hx, fun _ _ hx => hx⟩
      intro ids' hj
      by_cases heq : ids' = ids
      · subst heq; simp [hsome]
      · dsimp only at hj
        rw [Function.update_of_ne heq] at hj
        exact hinv.openDelivered_spec ids' hj
    · exact hcomStepRel_refl cap s hinv
  | abort =>
    refine ⟨⟨hinv.cap_eq, hinv.bits_none_of_le, hinv.opened_spec, hinv.comDelivered_spec,
      hinv.openDelivered_spec⟩, fun _ _ hx => hx, fun _ _ hx => hx⟩

/-- Every reachable execution state of `fHCom sender cap` satisfies `HComStepRel (cap κ)` along
arbitrary multi-step adversary/environment runs. -/
private theorem execMachine_fHCom_stepRel {AdvQ AdvR α : Type}
    (sender : Fin 2) (cap : ℕ → ℕ)
    (A : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 HComInput HComOutput AdvQ AdvR) α)
    (st₀ st₁ : (execMachine (fHCom sender cap).toProtocol A κ C).State) {a : α}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fHCom sender cap).toProtocol A κ C).runFrom prog st₀)).support) :
    HComStepRel (cap κ) st₀.2 st₁.2 := by
  refine execMachine_invariant_of_mem_support_runFrom (fHCom sender cap).toProtocol A κ C
    (HComStepRel (cap κ)) (hcomStepRel_refl (cap κ)) hcomStepRel_trans (fun q₀ s r hr => ?_)
    prog st₀ hx
  rcases q₀ with ⟨i, x⟩ | bq
  · simp only [IdealFunctionality.toProtocol, fHCom, StateT.run, Machine.closeEval_sample,
      ProbComp.eval_pure] at hr
    erw [PMF.mem_support_pure_iff] at hr
    subst r
    by_cases hi : i = sender
    · simpa [HComState.stepInput, hi] using hcomStepSender_stepRel s x
    · cases x <;> simp only [HComState.stepInput, hi, ↓reduceIte, HComState.stepReceiver] <;>
        exact hcomStepRel_refl (cap κ) s
  · simp only [IdealFunctionality.toProtocol, fHCom, StateT.run, Machine.closeEval_sample,
      ProbComp.eval_pure] at hr
    erw [PMF.mem_support_pure_iff] at hr
    subst r
    exact hcomStepBackdoor_stepRel s bq

/-- Starting from the initial state of `execMachine (fHCom sender cap).toProtocol A κ C`, any
reachable state satisfies `HComInv (cap κ)`. -/
theorem execMachine_fHCom_inv {AdvQ AdvR α : Type}
    (sender : Fin 2) (cap : ℕ → ℕ)
    (A : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 HComInput HComOutput AdvQ AdvR) α)
    {st₀ st₁ : (execMachine (fHCom sender cap).toProtocol A κ C).State} {a : α}
    (hst₀ : st₀ ∈ (execMachine (fHCom sender cap).toProtocol A κ C).init.eval.support)
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fHCom sender cap).toProtocol A κ C).runFrom prog st₀)).support) :
    HComInv (cap κ) st₁.2 := by
  have hs₀ : st₀.2 = { cap := cap κ } := by
    have h := (mem_support_execMachine_init hst₀).2
    simp only [IdealFunctionality.toProtocol, fHCom, ProbComp.eval_pure] at h
    erw [PMF.mem_support_pure_iff] at h
    exact h
  exact (execMachine_fHCom_stepRel sender cap A κ C prog st₀ st₁ hx (hs₀ ▸ hcomInv_init (cap κ))).1

/-- Every reachable state of `fHCom2 cap` satisfies `HComInv (cap κ)` on both sender banks. -/
theorem execMachine_fHCom2_inv {AdvQ AdvR α : Type}
    (cap : ℕ → ℕ)
    (A : ExecAdversary 2 HComInput HComOutput HCom2Backdoor (Option HComOutput) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 HComInput HComOutput AdvQ AdvR) α)
    {st₀ st₁ : (execMachine (fHCom2 cap).toProtocol A κ C).State} {a : α}
    (hst₀ : st₀ ∈ (execMachine (fHCom2 cap).toProtocol A κ C).init.eval.support)
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fHCom2 cap).toProtocol A κ C).runFrom prog st₀)).support) :
    ∀ j : Fin 2, HComInv (cap κ) (st₁.2.bank j) := by
  have hrel : (∀ j, HComInv (cap κ) (st₀.2.bank j)) →
      ∀ j, HComInv (cap κ) (st₁.2.bank j) := by
    refine execMachine_invariant_of_mem_support_runFrom (fHCom2 cap).toProtocol A κ C
      (fun s₁ s₂ => (∀ j, HComInv (cap κ) (s₁.bank j)) → ∀ j, HComInv (cap κ) (s₂.bank j))
      (fun _ h => h) (fun h₁₂ h₂₃ h => h₂₃ (h₁₂ h)) (fun q₀ s r hr => ?_) prog st₀ hx
    rcases q₀ with ⟨i, x⟩ | bq
    · simp only [IdealFunctionality.toProtocol, fHCom2, StateT.run, Machine.closeEval_sample,
        ProbComp.eval_pure] at hr
      erw [PMF.mem_support_pure_iff] at hr
      subst r
      intro hinv j
      cases x with
      | commit _ _ =>
        by_cases hj : j = i
        · rw [hj]; simpa [HCom2State.stepInput] using (hcomStepSender_stepRel _ _ (hinv i)).1
        · simpa [HCom2State.stepInput, hj] using hinv j
      | openLin _ =>
        by_cases hj : j = i
        · rw [hj]; simpa [HCom2State.stepInput] using (hcomStepSender_stepRel _ _ (hinv i)).1
        · simpa [HCom2State.stepInput, hj] using hinv j
      | queryCommit _ => simpa [HCom2State.stepInput] using hinv j
      | queryOpen _ => simpa [HCom2State.stepInput] using hinv j
    · simp only [IdealFunctionality.toProtocol, fHCom2, StateT.run, Machine.closeEval_sample,
        ProbComp.eval_pure] at hr
      erw [PMF.mem_support_pure_iff] at hr
      subst r
      intro hinv j
      by_cases hj : j = bq.sender
      · rw [hj]
        simpa [HCom2State.stepBackdoor] using (hcomStepBackdoor_stepRel _ _ (hinv bq.sender)).1
      · simpa [HCom2State.stepBackdoor, hj] using hinv j
  have hs₀ : st₀.2 = { bank := fun _ => { cap := cap κ } } := by
    have h := (mem_support_execMachine_init hst₀).2
    simp only [IdealFunctionality.toProtocol, fHCom2, ProbComp.eval_pure] at h
    erw [PMF.mem_support_pure_iff] at h
    exact h
  exact hrel (fun _ => hs₀ ▸ hcomInv_init (cap κ))

private theorem stepReceiver_queryOpen_eq_openedLin {s : HComState} {ids ids' : List ℕ} {v : Bool}
    (h : (s.stepReceiver (.queryOpen ids)).1 = some (.openedLin ids' v)) :
    s.openDelivered ids = true ∧ s.opened ids = some v ∧ ids' = ids := by
  dsimp only [HComState.stepReceiver] at h
  split_ifs at h with hdel hab
  · cases ho : s.opened ids with
    | none => simp [ho] at h
    | some v' =>
      simp only [ho, Option.map_some, Option.some.injEq, HComOutput.openedLin.injEq] at h
      rcases h with ⟨hids, hv⟩
      exact ⟨hdel, by simp [hv], hids.symm⟩
  · simp at h

private theorem linHom_match_eq_true {r₁ r₂ r₁₂ : Option HComOutput}
    (h : (match r₁, r₂, r₁₂ with
      | some (.openedLin _ v₁), some (.openedLin _ v₂), some (.openedLin _ v₁₂) =>
        decide (v₁₂ ≠ (v₁ ^^ v₂))
      | _, _, _ => false) = true) :
    ∃ ids₁ ids₂ ids₁₂ v₁ v₂ v₁₂,
      r₁ = some (.openedLin ids₁ v₁) ∧ r₂ = some (.openedLin ids₂ v₂) ∧
      r₁₂ = some (.openedLin ids₁₂ v₁₂) ∧ v₁₂ ≠ (v₁ ^^ v₂) := by
  split at h
  · exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, of_decide_eq_true h⟩
  · cases h

private theorem andSound_match_eq_true {rAnd rA rB rD : Option HComAndOutput}
    {sender : Fin 2} {idA idB idD : ℕ}
    (h : (match rAnd, rA, rB, rD with
      | some (.andVerified s idA' idB' idD'),
        some (.openedLin _ a),
        some (.openedLin _ b),
        some (.openedLin _ d) =>
        decide (s = sender ∧ idA' = idA ∧ idB' = idB ∧ idD' = idD ∧ d ≠ (a && b))
      | _, _, _, _ => false) = true) :
    ∃ a b d idsA idsB idsD,
      rAnd = some (.andVerified sender idA idB idD) ∧
      rA = some (.openedLin idsA a) ∧ rB = some (.openedLin idsB b) ∧
      rD = some (.openedLin idsD d) ∧ d ≠ (a && b) := by
  split at h
  · rcases of_decide_eq_true h with ⟨rfl, rfl, rfl, rfl, hne⟩
    exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, hne⟩
  · cases h

/-- Two-phase environment attacking post-commit opening equivocation in `fHCom`: `phase1` selects a
slot list `ids` (and may interact with `fHCom`), then the receiver reads `ids`, then `phase2` runs
and the receiver reads `ids` again. -/
structure HComOpenEquivEnv (AdvQ AdvR : Type) where
  /-- First phase returning the target slot list `ids`. -/
  phase1 : ℕ → ProbOracleComp (execSpec 2 HComInput HComOutput AdvQ AdvR) (List ℕ)
  /-- Second phase running after the first receiver opening read. -/
  phase2 : List ℕ → Option HComOutput →
    ℕ → ProbOracleComp (execSpec 2 HComInput HComOutput AdvQ AdvR) Unit

/-- Concrete opening-equivocation game against `fHCom sender cap`: the adversary/environment wins
iff the receiver (`sender + 1`) observes two distinct `.openedLin ids v₁` and `.openedLin ids v₂`
replies on the same `ids` across two phases. The nontrivial regime is an honest receiver
`sender + 1 ∉ C` (including `C = {sender}`); when `sender + 1 ∈ C`, `corruptRouter` answers
`queryParty` with `none` so the game trivially evaluates to `PMF.pure false`. -/
@[expose] noncomputable def hcomOpenEquivGame {AdvQ AdvR : Type} (sender : Fin 2)
    (cap : ℕ → ℕ)
    (A : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) AdvQ AdvR)
    (C : Finset (Fin 2)) (env : HComOpenEquivEnv AdvQ AdvR) (κ : ℕ) : Game :=
  ((execMachine (fHCom sender cap).toProtocol A κ C).run do
    let ids ← env.phase1 κ
    let r₁ ← queryParty (sender + 1) (.queryOpen ids)
    env.phase2 ids r₁ κ
    let r₂ ← queryParty (sender + 1) (.queryOpen ids)
    pure <| match r₁, r₂ with
      | some (.openedLin ids₁ v₁), some (.openedLin ids₂ v₂) =>
        decide (ids₁ = ids ∧ ids₂ = ids ∧ v₁ ≠ v₂)
      | _, _ => false).eval

private theorem runFrom_queryParty_of_mem {n : ℕ} {In Out BackQ BackR AdvQ AdvR : Type}
    {f : IdealFunctionality n In Out BackQ BackR}
    {A : ExecAdversary n In Out BackQ BackR AdvQ AdvR} {κ : ℕ} {C : Finset (Fin n)}
    {p : Fin n} (hpC : p ∈ C) {x : In}
    {st st' : (execMachine f.toProtocol A κ C).State} {r : Option Out}
    (hsup : (r, st') ∈ (Machine.closeEval
      ((execMachine f.toProtocol A κ C).runFrom (queryParty p x) st)).support) :
    r = none := by
  erw [Machine.runFrom_query, execMachine_handle_inl_of_mem _ _ _ _ hpC, StateT.run_pure,
    Machine.mem_support_closeEval_pure] at hsup
  exact congrArg Prod.fst hsup

private theorem runFrom_queryParty_pure_of_notMem {n : ℕ} {In Out BackQ BackR AdvQ AdvR : Type}
    {f : IdealFunctionality n In Out BackQ BackR}
    {A : ExecAdversary n In Out BackQ BackR AdvQ AdvR} {κ : ℕ} {C : Finset (Fin n)}
    {p : Fin n} (hpC : p ∉ C) {x : In} {r : Option Out} {s' : f.State}
    {st st' : (execMachine f.toProtocol A κ C).State}
    (hpure : f.onInput p x st.2 = pure (r, s')) {r' : Option Out}
    (hsup : (r', st') ∈ (Machine.closeEval
      ((execMachine f.toProtocol A κ C).runFrom (queryParty p x) st)).support) :
    r' = r ∧ st'.2 = s' := by
  erw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ _ _ _ hpC,
    Machine.mem_support_closeEval_map] at hsup
  rcases hsup with ⟨q, hq, hq'⟩
  simp only [IdealFunctionality.toProtocol, StateT.run, Machine.closeEval_sample] at hq
  change q ∈ (f.onInput p x st.2).eval.support at hq
  rw [hpure, ProbComp.eval_pure] at hq
  erw [PMF.mem_support_pure_iff] at hq
  cases hq
  cases hq'
  exact ⟨rfl, rfl⟩

/-- Zero-error concrete post-commit opening equivocation binding for `fHCom`: even when
`sender ∈ C` and under an arbitrary adversary `A` and resource predicate `Within`,
`hcomOpenEquivGame` has success probability `0`. -/
theorem fHCom_openEquiv_succWithin {AdvQ AdvR : Type} {Resource : Type*}
    (sender : Fin 2) (cap : ℕ → ℕ)
    (A : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) AdvQ AdvR)
    (C : Finset (Fin 2)) (Within : ℕ → Resource → HComOpenEquivEnv AdvQ AdvR → Prop) :
    Game.SuccWithin (hcomOpenEquivGame sender cap A C) Within (fun _ _ => 0) := by
  intro κ _ env _
  have hzero : hcomOpenEquivGame sender cap A C env κ true = 0 := by
    rw [PMF.apply_eq_zero_iff]
    intro hmem
    rw [hcomOpenEquivGame, Machine.eval_run_eq_bind_closeEval, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨st₀, hst₀, hmem⟩
    rw [PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨⟨b, stEnd⟩, hsup, htrue⟩
    simp only [Machine.runFrom_bind] at hsup
    rcases (Machine.mem_support_closeEval_bind.mp hsup) with ⟨⟨ids, st₁⟩, h₁, hsup⟩
    rcases (Machine.mem_support_closeEval_bind.mp hsup) with ⟨⟨r₁, st₂⟩, hr₁, hsup⟩
    rcases (Machine.mem_support_closeEval_bind.mp hsup) with ⟨⟨u, st₃⟩, h₂, hsup⟩
    rcases (Machine.mem_support_closeEval_bind.mp hsup) with ⟨⟨r₂, st₄⟩, hr₂, hsup⟩
    simp only [Machine.runFrom_pure, Machine.mem_support_closeEval_pure, Prod.mk.injEq] at hsup
    rcases hsup with ⟨rfl, _⟩
    have hinv₁ : HComInv (cap κ) st₁.2 := execMachine_fHCom_inv sender cap A κ C _ hst₀ h₁
    have hstep₂ : HComStepRel (cap κ) st₂.2 st₃.2 :=
      execMachine_fHCom_stepRel sender cap A κ C _ st₂ st₃ h₂
    by_cases hrc : sender + 1 ∈ C
    · rw [runFrom_queryParty_of_mem hrc hr₁] at htrue; simp at htrue
    · have hne : sender + 1 ≠ sender := by omega
      have hr₁_eq : r₁ = (st₁.2.stepReceiver (.queryOpen ids)).1 ∧ st₂.2 = st₁.2 :=
        runFrom_queryParty_pure_of_notMem hrc
          (by
            dsimp only [fHCom, HComState.stepInput]
            simp only [hne, ↓reduceIte]
            exact congrArg pure (Prod.ext rfl rfl)) hr₁
      have hr₂_eq : r₂ = (st₃.2.stepReceiver (.queryOpen ids)).1 :=
        (runFrom_queryParty_pure_of_notMem hrc
          (by
            dsimp only [fHCom, HComState.stepInput]
            simp only [hne, ↓reduceIte]
            exact congrArg pure (Prod.ext rfl rfl)) hr₂).1
      have hinv₂ : HComInv (cap κ) st₂.2 := hr₁_eq.2 ▸ hinv₁
      have hopened_mono := (hstep₂ hinv₂).2.2
      rw [hr₁_eq.1, hr₂_eq] at htrue
      split at htrue
      · next _ v₁ _ v₂ hq₁ hq₂ =>
        rcases of_decide_eq_true htrue with ⟨_, _, hneq⟩
        have ho₁ := (stepReceiver_queryOpen_eq_openedLin hq₁).2.1
        have ho₃ := hopened_mono ids v₁ (hr₁_eq.2 ▸ ho₁)
        have ho₃' := (stepReceiver_queryOpen_eq_openedLin hq₂).2.1
        exact hneq (Option.some.inj (ho₃.symm.trans ho₃'))
      · cases htrue
  simp [Game.succProbability, hzero]

private theorem linHom_game_eq_zero {BackQ AdvQ AdvR : Type}
    (f : IdealFunctionality 2 HComInput HComOutput BackQ (Option HComOutput))
    (sender : Fin 2) (c : ℕ) (bankOf : f.State → HComState)
    (A : ExecAdversary 2 HComInput HComOutput BackQ (Option HComOutput) AdvQ AdvR)
    (C : Finset (Fin 2)) (κ : ℕ)
    (prog : ProbOracleComp (execSpec 2 HComInput HComOutput AdvQ AdvR) (List ℕ × List ℕ))
    (hinv : ∀ {st₀ st₁ : (execMachine f.toProtocol A κ C).State} {p : List ℕ × List ℕ},
      st₀ ∈ (execMachine f.toProtocol A κ C).init.eval.support →
      (p, st₁) ∈ (Machine.closeEval
        ((execMachine f.toProtocol A κ C).runFrom prog st₀)).support →
      HComInv c (bankOf st₁.2))
    (hquery : ∀ (s : f.State) (ids : List ℕ),
      f.onInput (sender + 1) (.queryOpen ids) s =
        pure (((bankOf s).stepReceiver (.queryOpen ids)).1, s)) :
    ((execMachine f.toProtocol A κ C).run do
      let (ids₁, ids₂) ← prog
      let r₁ ← queryParty (sender + 1) (.queryOpen ids₁)
      let r₂ ← queryParty (sender + 1) (.queryOpen ids₂)
      let r₁₂ ← queryParty (sender + 1) (.queryOpen (ids₁ ++ ids₂))
      pure <| match r₁, r₂, r₁₂ with
        | some (.openedLin _ v₁), some (.openedLin _ v₂), some (.openedLin _ v₁₂) =>
          decide (v₁₂ ≠ (v₁ ^^ v₂))
        | _, _, _ => false).eval true = 0 := by
  rw [PMF.apply_eq_zero_iff]
  intro hmem
  rw [Machine.eval_run_eq_bind_closeEval, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨st₀, hst₀, hmem⟩
  rw [PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨⟨b, _⟩, hsup, htrue⟩
  simp only [Machine.runFrom_bind] at hsup
  rcases Machine.mem_support_closeEval_bind.mp hsup with ⟨⟨⟨ids₁, ids₂⟩, st₁⟩, h₁, hsup⟩
  rcases Machine.mem_support_closeEval_bind.mp hsup with ⟨⟨r₁, st₂⟩, hr₁, hsup⟩
  rcases Machine.mem_support_closeEval_bind.mp hsup with ⟨⟨r₂, st₃⟩, hr₂, hsup⟩
  rcases Machine.mem_support_closeEval_bind.mp hsup with ⟨⟨r₁₂, _⟩, hr₁₂, hsup⟩
  simp only [Machine.runFrom_pure, Machine.mem_support_closeEval_pure, Prod.mk.injEq] at hsup
  rcases hsup with ⟨rfl, _⟩
  by_cases hrc : sender + 1 ∈ C
  · rw [runFrom_queryParty_of_mem hrc hr₁] at htrue; simp at htrue
  · rcases runFrom_queryParty_pure_of_notMem hrc (hquery _ _) hr₁ with ⟨hr₁_eq, hs₂⟩
    rcases runFrom_queryParty_pure_of_notMem hrc (hquery _ _) hr₂ with ⟨hr₂_eq, hs₃⟩
    rcases runFrom_queryParty_pure_of_notMem hrc (hquery _ _) hr₁₂ with ⟨hr₁₂_eq, _⟩
    rcases linHom_match_eq_true htrue with ⟨_, _, _, v₁, v₂, v₁₂, hq₁, hq₂, hq₁₂, hneq⟩
    rw [hr₁_eq] at hq₁; rw [hr₂_eq, hs₂] at hq₂; rw [hr₁₂_eq, hs₃, hs₂] at hq₁₂
    have hi := hinv hst₀ h₁
    have hv₁ := (hi.opened_spec ids₁ v₁ (stepReceiver_queryOpen_eq_openedLin hq₁).2.1).2
    have hv₂ := (hi.opened_spec ids₂ v₂ (stepReceiver_queryOpen_eq_openedLin hq₂).2.1).2
    have hv₁₂ :=
      (hi.opened_spec (ids₁ ++ ids₂) v₁₂ (stepReceiver_queryOpen_eq_openedLin hq₁₂).2.1).2
    exact hneq (by simp [hv₁, hv₂, hv₁₂, xorBits_append])

/-- Concrete XOR-homomorphism consistency game against `fHCom sender cap`: the environment selects
`(ids₁, ids₂)` and wins iff the receiver (`sender + 1`) observes `.openedLin ids₁ v₁`,
`.openedLin ids₂ v₂`, and `.openedLin (ids₁ ++ ids₂) v₁₂` with `v₁₂ ≠ (v₁ ^^ v₂)`. The nontrivial
regime is an honest receiver `sender + 1 ∉ C` (including `C = {sender}`); when `sender + 1 ∈ C`,
`corruptRouter` returns `none` and the game trivially evaluates to `PMF.pure false`. -/
@[expose] noncomputable def hcomLinHomGame {AdvQ AdvR : Type} (sender : Fin 2) (cap : ℕ → ℕ)
    (A : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) AdvQ AdvR)
    (C : Finset (Fin 2))
    (env : ℕ → ProbOracleComp (execSpec 2 HComInput HComOutput AdvQ AdvR) (List ℕ × List ℕ))
    (κ : ℕ) : Game :=
  ((execMachine (fHCom sender cap).toProtocol A κ C).run do
    let (ids₁, ids₂) ← env κ
    let r₁ ← queryParty (sender + 1) (.queryOpen ids₁)
    let r₂ ← queryParty (sender + 1) (.queryOpen ids₂)
    let r₁₂ ← queryParty (sender + 1) (.queryOpen (ids₁ ++ ids₂))
    pure <| match r₁, r₂, r₁₂ with
      | some (.openedLin _ v₁), some (.openedLin _ v₂), some (.openedLin _ v₁₂) =>
        decide (v₁₂ ≠ (v₁ ^^ v₂))
      | _, _, _ => false).eval

/-- Zero-error concrete linear-homomorphism consistency for `fHCom`: `hcomLinHomGame` has success
probability `0` for every adversary `A`, corruption set `C`, and resource predicate `Within`. -/
theorem fHCom_linHom_succWithin {AdvQ AdvR : Type} {Resource : Type*}
    (sender : Fin 2) (cap : ℕ → ℕ)
    (A : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) AdvQ AdvR)
    (C : Finset (Fin 2))
    (Within : ℕ → Resource →
      (ℕ → ProbOracleComp (execSpec 2 HComInput HComOutput AdvQ AdvR) (List ℕ × List ℕ)) → Prop) :
    Game.SuccWithin (hcomLinHomGame sender cap A C) Within (fun _ _ => 0) := by
  intro κ _ env _
  have hzero : hcomLinHomGame sender cap A C env κ true = 0 :=
    linHom_game_eq_zero (fHCom sender cap) sender (cap κ) id A C κ (env κ)
      (fun hst₀ h₁ => execMachine_fHCom_inv sender cap A κ C _ hst₀ h₁)
      (fun s ids => by
        have hne : sender + 1 ≠ sender := by omega
        simp only [fHCom, HComState.stepInput, hne, ↓reduceIte]
        rfl)
  simp [Game.succProbability, hzero]

/-- Concrete XOR-homomorphism consistency game against `fHCom2 cap` on receiver `sender + 1`
reading sender `sender`'s bank (`1 - (sender + 1) = sender`). The nontrivial regime is an honest
receiver `sender + 1 ∉ C` (including `C = {sender}`); when `sender + 1 ∈ C`, `corruptRouter`
returns `none` and the game trivially evaluates to `PMF.pure false`. -/
@[expose] noncomputable def hcom2LinHomGame {AdvQ AdvR : Type} (sender : Fin 2) (cap : ℕ → ℕ)
    (A : ExecAdversary 2 HComInput HComOutput HCom2Backdoor (Option HComOutput) AdvQ AdvR)
    (C : Finset (Fin 2))
    (env : ℕ → ProbOracleComp (execSpec 2 HComInput HComOutput AdvQ AdvR) (List ℕ × List ℕ))
    (κ : ℕ) : Game :=
  ((execMachine (fHCom2 cap).toProtocol A κ C).run do
    let (ids₁, ids₂) ← env κ
    let r₁ ← queryParty (sender + 1) (.queryOpen ids₁)
    let r₂ ← queryParty (sender + 1) (.queryOpen ids₂)
    let r₁₂ ← queryParty (sender + 1) (.queryOpen (ids₁ ++ ids₂))
    pure <| match r₁, r₂, r₁₂ with
      | some (.openedLin _ v₁), some (.openedLin _ v₂), some (.openedLin _ v₁₂) =>
        decide (v₁₂ ≠ (v₁ ^^ v₂))
      | _, _, _ => false).eval

/-- Zero-error concrete linear-homomorphism consistency for `fHCom2`. -/
theorem fHCom2_linHom_succWithin {AdvQ AdvR : Type} {Resource : Type*}
    (sender : Fin 2) (cap : ℕ → ℕ)
    (A : ExecAdversary 2 HComInput HComOutput HCom2Backdoor (Option HComOutput) AdvQ AdvR)
    (C : Finset (Fin 2))
    (Within : ℕ → Resource →
      (ℕ → ProbOracleComp (execSpec 2 HComInput HComOutput AdvQ AdvR) (List ℕ × List ℕ)) → Prop) :
    Game.SuccWithin (hcom2LinHomGame sender cap A C) Within (fun _ _ => 0) := by
  intro κ _ env _
  have hzero : hcom2LinHomGame sender cap A C env κ true = 0 :=
    linHom_game_eq_zero (fHCom2 cap) sender (cap κ) (fun s => s.bank (1 - (sender + 1)))
      A C κ (env κ)
      (fun hst₀ h₁ => execMachine_fHCom2_inv cap A κ C _ hst₀ h₁ (1 - (sender + 1)))
      (fun _ _ => rfl)
  simp [Game.succProbability, hzero]

/-! ### 3. Pre-open hiding and XOR-homomorphic parity hiding (`fHCom`) -/

/-- Challenge-wrapper party inputs for pre-open slot hiding of `fHCom`. -/
inductive HComHidingInput : Type
  /-- Sender commits `if b then b₁ else b₀` on `challengeId`, or `b₀` on any other slot. -/
  | commitPair (id : ℕ) (b₀ b₁ : Bool)
  /-- Sender opens `ids` only when `challengeId ∉ ids`. -/
  | openLin (ids : List ℕ)
  /-- Receiver polls commitment receipt for `id`. -/
  | queryCommit (id : ℕ)
  /-- Receiver polls linear opening for `ids`. -/
  | queryOpen (ids : List ℕ)
  deriving DecidableEq, Repr

/-- Left-or-right pre-open hiding wrapper around `fHCom`: replaces the committed bit on
`challengeId` with `if b then b₁ else b₀` and blocks `openLin ids` whenever `challengeId ∈ ids`. -/
@[expose] def fHComHiding (sender : Fin 2) (cap : ℕ → ℕ) (challengeId : ℕ) (b : Bool) :
    IdealFunctionality 2 HComHidingInput HComOutput HComBackdoor (Option HComOutput) where
  State := HComState
  init κ _ := pure { cap := cap κ }
  onInput i x := fun s => pure <|
    match x with
    | .commitPair id b₀ b₁ =>
      if i = sender then s.stepSender (.commit id (if id = challengeId ∧ b then b₁ else b₀))
      else (none, s)
    | .openLin ids =>
      if i = sender ∧ challengeId ∉ ids then s.stepSender (.openLin ids) else (none, s)
    | .queryCommit id =>
      if i = sender then (none, s) else s.stepReceiver (.queryCommit id)
    | .queryOpen ids =>
      if i = sender then (none, s) else s.stepReceiver (.queryOpen ids)
  onBackdoor q := fun s => pure (s.stepBackdoor q)

private def HComHidingBits (challengeId : ℕ) (b₀ b₁ : ℕ → Option Bool) : Prop :=
  (b₀ challengeId).isSome = (b₁ challengeId).isSome ∧
    ∀ id, id ≠ challengeId → b₀ id = b₁ id

private theorem hcomHidingBits_isSome {challengeId : ℕ} {b₀ b₁ : ℕ → Option Bool}
    (h : HComHidingBits challengeId b₀ b₁) (id : ℕ) : (b₀ id).isSome = (b₁ id).isSome := by
  by_cases hid : id = challengeId
  · exact hid ▸ h.1
  · exact congrArg Option.isSome (h.2 id hid)

/-- Pre-open hiding equality for `fHComHiding` against `dummyAdversary`, holding for every
corruption set `C`, capacity schedule `cap`, and environment `env`. -/
theorem exec_fHComHiding_dummy_eq (sender : Fin 2) (cap : ℕ → ℕ) (challengeId : ℕ)
    (C : Finset (Fin 2))
    (env : Environment 2 HComHidingInput HComOutput
      (RoutedNetQ 2 HComHidingInput HComBackdoor)
      (RoutedNetR HComOutput (Option HComOutput)))
    (κ : ℕ) (z : List Bool) :
    exec (fHComHiding sender cap challengeId false).toProtocol (dummyAdversary 2 _ _) C env κ z =
      exec (fHComHiding sender cap challengeId true).toProtocol (dummyAdversary 2 _ _) C env
        κ z := by
  refine ideal_dummy_exec_eq_of_pure_rel (fHComHiding sender cap challengeId false)
    (fHComHiding sender cap challengeId true) C env κ z
    ⟨rfl, rfl⟩ ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    (HComState.BitsRel (HComHidingBits challengeId)) (fun _ => True) (fun _ => True)
    (fun _ _ _ => trivial) ⟨rfl, ⟨rfl, fun _ _ => rfl⟩, rfl, rfl, rfl, rfl⟩ ?_
    (fun bq _ _ hs => hs.stepBackdoor hcomHidingBits_isSome bq)
    (OracleComp.QueriesSatisfy.of_forall (fun q => by rcases q <;> trivial) _)
  intro i x ⟨c₀, b₀, cd₀, o₀, od₀, a₀⟩ ⟨c₁, b₁, cd₁, o₁, od₁, a₁⟩ hs _
  rcases hs with ⟨rfl, hP, rfl, rfl, rfl, rfl⟩
  dsimp only at hP
  cases x with
  | commitPair id bit₀ bit₁ =>
    by_cases hi : i = sender
    · have hnone : (b₀ id).isNone = (b₁ id).isNone := by
        have hs' := hcomHidingBits_isSome hP id
        cases hb₀ : b₀ id <;> cases hb₁ : b₁ id <;> simp [hb₀, hb₁] at hs' ⊢
      simp only [hi, ↓reduceIte, Bool.false_eq_true, and_false, and_true,
        HComState.stepSender, hnone]
      by_cases hc : (decide (id < c₀) && (b₁ id).isNone) = true
      · simp only [hc, ↓reduceIte]
        refine ⟨trivial, ⟨rfl, ⟨?_, fun j hj => ?_⟩, rfl, rfl, rfl, rfl⟩⟩
        · by_cases hid : id = challengeId
          · subst hid; simp
          · simp [Ne.symm hid, hP.1]
        · by_cases hji : j = id
          · subst hji; simp [hj]
          · simp [hji, hP.2 j hj]
      · simp only [hc]
        exact ⟨rfl, ⟨rfl, hP, rfl, rfl, rfl, rfl⟩⟩
    · simp only [hi, ↓reduceIte]
      exact ⟨trivial, ⟨rfl, hP, rfl, rfl, rfl, rfl⟩⟩
  | openLin ids =>
    dsimp only
    by_cases hcond : i = sender ∧ challengeId ∉ ids
    · have hallEq := allCommitted_congr (ids := ids) fun j _ => hcomHidingBits_isSome hP j
      have hxorEq := xorBits_congr (ids := ids) fun j hj =>
        hP.2 j (fun heq => hcond.2 (heq ▸ hj))
      simp only [hcond, HComState.stepSender, HComState.allCommitted, hallEq, hxorEq]
      by_cases hall : (ids.all fun id => (b₁ id).isSome) = true <;>
        simp only [hall, Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨rfl, ⟨rfl, hP, rfl, rfl, rfl, rfl⟩⟩
    · simp only [hcond, ↓reduceIte]
      exact ⟨trivial, ⟨rfl, hP, rfl, rfl, rfl, rfl⟩⟩
  | queryCommit _ | queryOpen _ =>
    dsimp only
    split_ifs <;> exact ⟨rfl, ⟨rfl, hP, rfl, rfl, rfl, rfl⟩⟩

/-- Concrete `0`-error pre-open slot hiding for `fHComHiding`, valid against every adversary `A`
and every resource predicate `Within`. -/
theorem fHCom_hiding_indistinguishableWithin {AdvQ AdvR : Type} {Resource : Type*}
    (sender : Fin 2) (cap : ℕ → ℕ) (challengeId : ℕ)
    (A : ExecAdversary 2 HComHidingInput HComOutput HComBackdoor (Option HComOutput) AdvQ AdvR)
    (Within : ℕ → Resource → UCTest 2 HComHidingInput HComOutput AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (ucGame (fHComHiding sender cap challengeId false).toProtocol A)
      (ucGame (fHComHiding sender cap challengeId true).toProtocol A)
      Within (fun _ _ => 0) := by
  intro κ _ test _
  rw [ucGame, ucGame, exec_eq_exec_dummy _ A, exec_eq_exec_dummy _ A, exec_fHComHiding_dummy_eq]
  exact (Game.advantage_self _).le

/-- Party inputs for the XOR-homomorphic parity-hiding experiment on paired slots `(id₀, id₁)`. -/
inductive HComXorInput : Type
  /-- Commit `(b₀ ^^ b, b₁ ^^ b)` atomically to `(id₀, id₁)` when uncommitted and `< cap`. -/
  | commitPair (b₀ b₁ : Bool)
  /-- Commit an ordinary non-challenge slot `id ∉ {id₀, id₁}`. -/
  | commit (id : ℕ) (b : Bool)
  /-- Request linear opening of `ids`. -/
  | openLin (ids : List ℕ)
  /-- Receiver polls commitment receipt for `id`. -/
  | queryCommit (id : ℕ)
  /-- Receiver polls linear opening for `ids`. -/
  | queryOpen (ids : List ℕ)
  deriving DecidableEq, Repr

/-- Left-or-right XOR-parity hiding wrapper around `fHCom` on distinct challenge slots `(id₀, id₁)`:
world `b : Bool` commits `(b₀ ^^ b, b₁ ^^ b)` to `(id₀, id₁)`. When `allowOdd = false`,
`openLin ids` is restricted to even parity `(ids.count id₀ + ids.count id₁) % 2 = 0`; when
`allowOdd = true`, all openings are permitted. -/
@[expose] def fHComXorChallenge (sender : Fin 2) (cap : ℕ → ℕ) (id₀ id₁ : ℕ)
    (allowOdd : Bool) (b : Bool) :
    IdealFunctionality 2 HComXorInput HComOutput HComBackdoor (Option HComOutput) where
  State := HComState
  init κ _ := pure { cap := cap κ }
  onInput i x := fun s => pure <|
    match x with
    | .commitPair b₀ b₁ =>
      if i = sender ∧ id₀ ≠ id₁ ∧ id₀ < s.cap ∧ id₁ < s.cap ∧
          (s.bits id₀).isNone ∧ (s.bits id₁).isNone then
        let s₁ := (s.stepSender (.commit id₀ (xor b₀ b))).2
        let s₂ := (s₁.stepSender (.commit id₁ (xor b₁ b))).2
        (none, s₂)
      else (none, s)
    | .commit id bit =>
      if i = sender ∧ id ≠ id₀ ∧ id ≠ id₁ then s.stepSender (.commit id bit) else (none, s)
    | .openLin ids =>
      if i = sender ∧ (allowOdd ∨ (ids.count id₀ + ids.count id₁) % 2 = 0) then
        s.stepSender (.openLin ids)
      else (none, s)
    | .queryCommit id =>
      if i = sender then (none, s) else s.stepReceiver (.queryCommit id)
    | .queryOpen ids =>
      if i = sender then (none, s) else s.stepReceiver (.queryOpen ids)
  onBackdoor q := fun s => pure (s.stepBackdoor q)

private def flipPair (id₀ id₁ : ℕ) (bits : ℕ → Option Bool) : ℕ → Option Bool :=
  fun j => if j = id₀ ∨ j = id₁ then (bits j).map (!·) else bits j

private theorem flipPair_isSome (id₀ id₁ : ℕ) (bits : ℕ → Option Bool) (id : ℕ) :
    (flipPair id₀ id₁ bits id).isSome = (bits id).isSome := by
  by_cases h : id = id₀ ∨ id = id₁ <;> simp [flipPair, h]

private theorem flipPair_isNone (id₀ id₁ : ℕ) (bits : ℕ → Option Bool) (id : ℕ) :
    (flipPair id₀ id₁ bits id).isNone = (bits id).isNone := by
  by_cases h : id = id₀ ∨ id = id₁ <;> simp [flipPair, h]

private theorem xorBits_flipPair {id₀ id₁ : ℕ} (hne : id₀ ≠ id₁)
    (bits : ℕ → Option Bool) (ids : List ℕ) (hall : ∀ j ∈ ids, (bits j).isSome = true) :
    xorBits (flipPair id₀ id₁ bits) ids =
      xor (xorBits bits ids) (decide ((ids.count id₀ + ids.count id₁) % 2 = 1)) := by
  induction ids with
  | nil => simp [xorBits]
  | cons hd tl ih =>
    rcases Option.isSome_iff_exists.mp (hall hd List.mem_cons_self) with ⟨v, hv⟩
    have htl : ∀ j ∈ tl, (bits j).isSome = true := fun j hj => hall j (List.mem_cons_of_mem hd hj)
    rw [← List.singleton_append, xorBits_append, xorBits_append, ih htl, List.singleton_append]
    by_cases h : hd = id₀ ∨ hd = id₁
    · have hcnt : (hd :: tl).count id₀ + (hd :: tl).count id₁ =
          tl.count id₀ + tl.count id₁ + 1 := by
        rcases h with rfl | rfl <;> simp [hne, hne.symm, Nat.add_right_comm, Nat.add_assoc]
      have hmod : decide ((tl.count id₀ + tl.count id₁ + 1) % 2 = 1) =
          !decide ((tl.count id₀ + tl.count id₁) % 2 = 1) := by
        rcases Nat.mod_two_eq_zero_or_one (tl.count id₀ + tl.count id₁) with hm | hm <;>
          simp [Nat.add_mod, hm]
      rw [hcnt, hmod]
      generalize decide ((tl.count id₀ + tl.count id₁) % 2 = 1) = d
      cases v <;> cases xorBits bits tl <;> cases d <;> simp [xorBits, flipPair, h, hv]
    · rcases not_or.mp h with ⟨h0, h1⟩
      simp [xorBits, flipPair, hv, h0, h1]

/-- Even-parity XOR-homomorphic hiding equality for `fHComXorChallenge` (`allowOdd = false`)
against `dummyAdversary`. When `id₀ = id₁`, `.commitPair` is a no-op so both worlds coincide
identically. -/
theorem exec_fHComXorChallenge_dummy_eq (sender : Fin 2) (cap : ℕ → ℕ) (id₀ id₁ : ℕ)
    (C : Finset (Fin 2))
    (env : Environment 2 HComXorInput HComOutput (RoutedNetQ 2 HComXorInput HComBackdoor)
      (RoutedNetR HComOutput (Option HComOutput)))
    (κ : ℕ) (z : List Bool) :
    exec (fHComXorChallenge sender cap id₀ id₁ false false).toProtocol
        (dummyAdversary 2 _ _) C env κ z =
      exec (fHComXorChallenge sender cap id₀ id₁ false true).toProtocol
        (dummyAdversary 2 _ _) C env κ z := by
  by_cases hne : id₀ ≠ id₁
  · refine ideal_dummy_exec_eq_of_pure_rel (fHComXorChallenge sender cap id₀ id₁ false false)
      (fHComXorChallenge sender cap id₀ id₁ false true) C env κ z
      ⟨rfl, rfl⟩ ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      (HComState.BitsRel fun b₀ b₁ => b₁ = flipPair id₀ id₁ b₀) (fun _ => True) (fun _ => True)
      (fun _ _ _ => trivial)
      ⟨rfl, funext fun j => by simp [flipPair], rfl, rfl, rfl, rfl⟩ ?_
      (fun bq _ _ hs => hs.stepBackdoor
        (fun {b₀ b₁} (h : b₁ = flipPair id₀ id₁ b₀) id =>
          h ▸ (flipPair_isSome id₀ id₁ b₀ id).symm) bq)
      (OracleComp.QueriesSatisfy.of_forall (fun q => by rcases q <;> trivial) _)
    intro i x ⟨c₀, b₀, cd₀, o₀, od₀, a₀⟩ ⟨c₁, b₁, cd₁, o₁, od₁, a₁⟩ hs _
    rcases hs with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases x with
    | commitPair bit₀ bit₁ =>
      simp only [flipPair_isNone]
      split_ifs with hcond
      · rcases hcond with ⟨-, -, h0, h1, hb0, hb1⟩
        simp only [HComState.stepSender, h0, h1, hb0, flipPair_isNone, decide_true, Bool.and_self,
          ↓reduceIte, Function.update_of_ne hne.symm, hb1, Bool.xor_false, Bool.xor_true]
        refine ⟨trivial, ⟨rfl, funext fun j => ?_, rfl, rfl, rfl, rfl⟩⟩
        by_cases hj₁ : j = id₁ <;> by_cases hj₀ : j = id₀ <;> simp [flipPair, hj₀, hj₁, hne]
      · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    | commit id bit =>
      dsimp only
      split_ifs with hcond
      · rcases hcond with ⟨-, hne0, hne1⟩
        simp only [HComState.stepSender, flipPair_isNone]
        split_ifs
        · refine ⟨rfl, ⟨rfl, funext fun j => ?_, rfl, rfl, rfl, rfl⟩⟩
          by_cases hji : j = id <;> simp [flipPair, hji, hne0, hne1]
        · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    | openLin ids =>
      simp only [Bool.false_eq_true, false_or]
      split_ifs with hcond
      · have hallEq := allCommitted_congr (ids := ids) fun j _ => flipPair_isSome id₀ id₁ b₀ j
        simp only [HComState.stepSender, HComState.allCommitted, hallEq]
        by_cases hall : (ids.all fun id => (b₀ id).isSome) = true
        · have hmod : (ids.count id₀ + ids.count id₁) % 2 ≠ 1 := by omega
          simp only [hall, ↓reduceIte,
            xorBits_flipPair hne b₀ ids (List.all_eq_true.mp hall), decide_eq_false hmod,
            Bool.xor_false]
          exact ⟨trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
        · simp only [hall, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    | queryCommit _ | queryOpen _ =>
      dsimp only
      split_ifs <;> exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · have hfeq : fHComXorChallenge sender cap id₀ id₁ false false =
        fHComXorChallenge sender cap id₀ id₁ false true := by
      simp only [fHComXorChallenge, hne, false_and, and_false, ↓reduceIte]
    rw [hfeq]

/-- Concrete `0`-error XOR-homomorphic linear-opening parity hiding (`allowOdd = false`) for every
adversary `A` and resource predicate `Within`. -/
theorem fHCom_xorOpen_indistinguishableWithin {AdvQ AdvR : Type} {Resource : Type*}
    (sender : Fin 2) (cap : ℕ → ℕ) (id₀ id₁ : ℕ)
    (A : ExecAdversary 2 HComXorInput HComOutput HComBackdoor (Option HComOutput) AdvQ AdvR)
    (Within : ℕ → Resource → UCTest 2 HComXorInput HComOutput AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (ucGame (fHComXorChallenge sender cap id₀ id₁ false false).toProtocol A)
      (ucGame (fHComXorChallenge sender cap id₀ id₁ false true).toProtocol A)
      Within (fun _ _ => 0) := by
  intro κ _ test _
  rw [ucGame, ucGame, exec_eq_exec_dummy _ A, exec_eq_exec_dummy _ A,
    exec_fHComXorChallenge_dummy_eq sender cap id₀ id₁]
  exact (Game.advantage_self _).le

/-! ### 4. Committed-AND integrity and soundness (`fHComAnd`) -/

/-- Unary state invariant for `HComAndState`: every bank satisfies `HComInv`, and every `.pending`
or `.verified` AND slot satisfies `s.andHolds sender idA idB idD = true`. -/
structure HComAndInv (cap : ℕ) (s : HComAndState) : Prop where
  /-- Each sender bank satisfies `HComInv cap`. -/
  bank_inv : ∀ j : Fin 2, HComInv cap (s.hcom.bank j)
  /-- Every non-idle, non-aborted AND slot records a valid committed-AND relation. -/
  andSlots_spec : ∀ sender idD idA idB,
    (s.andSlots sender idD = .pending idA idB ∨ s.andSlots sender idD = .verified idA idB) →
    s.andHolds sender idA idB idD = true

private def HComAndStepRel (cap : ℕ) (s₁ s₂ : HComAndState) : Prop :=
  HComAndInv cap s₁ → HComAndInv cap s₂

private theorem hcomAndStepRel_refl (cap : ℕ) (s : HComAndState) : HComAndStepRel cap s s :=
  fun h => h

private theorem hcomAndStepRel_trans {cap : ℕ} {s₁ s₂ s₃ : HComAndState}
    (h₁₂ : HComAndStepRel cap s₁ s₂) (h₂₃ : HComAndStepRel cap s₂ s₃) :
    HComAndStepRel cap s₁ s₃ :=
  fun h => h₂₃ (h₁₂ h)

private theorem hcomAndInv_init (cap : ℕ) :
    HComAndInv cap { hcom := { bank := fun _ => { cap := cap } } } where
  bank_inv _ := hcomInv_init cap
  andSlots_spec _ _ _ _ h := by rcases h with h | h <;> simp at h

private theorem HComAndInv.update_bank {cap : ℕ} {s : HComAndState} {i : Fin 2}
    {b' : HComState} (hinv : HComAndInv cap s)
    (hstep : HComStepRel cap (s.hcom.bank i) b') :
    HComAndInv cap { s with hcom := { bank := Function.update s.hcom.bank i b' } } := by
  rcases hstep (hinv.bank_inv i) with ⟨hb', hmono, _⟩
  refine ⟨fun j => by by_cases hj : j = i <;> simp [hj, hb', hinv.bank_inv j],
    fun sender idD idA idB hslot => ?_⟩
  have hh := hinv.andSlots_spec sender idD idA idB hslot
  by_cases hs : sender = i
  · subst hs; simpa [HComAndState.andHolds] using bitsAndHolds_mono hmono hh
  · simpa [HComAndState.andHolds, hs] using hh

private theorem HComAndInv.setAnd {cap : ℕ} {s : HComAndState} {i : Fin 2} {idD : ℕ}
    {st : AndSlotState} (hinv : HComAndInv cap s)
    (hst : ∀ idA idB, st = .pending idA idB ∨ st = .verified idA idB →
      s.andHolds i idA idB idD = true) :
    HComAndInv cap (s.setAnd i idD st) := by
  refine ⟨hinv.bank_inv, fun sender idD' idA idB hslot => ?_⟩
  simp only [HComAndState.setAnd, Function.update_apply] at hslot
  by_cases hs : sender = i
  · subst hs
    by_cases hd : idD' = idD
    · subst hd; simp only [↓reduceIte, Function.update_self] at hslot; exact hst idA idB hslot
    · simp only [↓reduceIte, Function.update_of_ne hd] at hslot
      exact hinv.andSlots_spec _ _ _ _ hslot
  · simp only [hs, ↓reduceIte] at hslot; exact hinv.andSlots_spec _ _ _ _ hslot

private theorem hcomAndStepInput_stepRel {cap : ℕ} (s : HComAndState) (i : Fin 2)
    (x : HComAndInput) : HComAndStepRel cap s (s.stepInput i x).2 := by
  intro hinv
  cases x with
  | commit id b => exact hinv.update_bank (hcomStepSender_stepRel _ (.commit id b))
  | openLin ids => exact hinv.update_bank (hcomStepSender_stepRel _ (.openLin ids))
  | queryCommit _ | queryOpen _ => exact hinv
  | proveAnd idA idB idD =>
    dsimp only [HComAndState.stepInput]
    split_ifs with hcond
    · exact hinv.setAnd fun _ _ h => by
        rcases h with ⟨rfl, rfl⟩ | h
        · exact (Bool.and_eq_true _ _ |>.mp hcond).2
        · cases h
    · exact hinv
  | queryAnd _ _ _ =>
    dsimp only [HComAndState.stepInput]
    cases s.andSlots (1 - i) _ <;> dsimp only <;> first | exact hinv | (split_ifs <;> exact hinv)

private theorem hcomAndStepBackdoor_stepRel {cap : ℕ} (s : HComAndState) (q : HComAndBackdoor) :
    HComAndStepRel cap s (s.stepBackdoor q).2 := by
  intro hinv
  cases q with
  | hcom q' => exact hinv.update_bank (hcomStepBackdoor_stepRel _ q'.cmd)
  | queryAnd _ _ =>
    dsimp only [HComAndState.stepBackdoor]
    cases s.andSlots _ _ <;> exact hinv
  | deliverAnd sender idD =>
    dsimp only [HComAndState.stepBackdoor]
    split_ifs
    · cases hcur : s.andSlots sender idD with
      | pending _ _ =>
        exact hinv.setAnd fun _ _ h => by
          rcases h with h | ⟨rfl, rfl⟩ <;>
            first | cases h | exact hinv.andSlots_spec _ _ _ _ (Or.inl hcur)
      | _ => exact hinv
    · exact hinv
  | abortAnd sender idD =>
    dsimp only [HComAndState.stepBackdoor]
    cases s.andSlots sender idD with
    | verified _ _ => exact hinv
    | _ => exact hinv.setAnd fun _ _ h => by rcases h with h | h <;> cases h

/-- Every reachable state of `fHComAnd cap` preserves `HComAndInv (cap κ)` along arbitrary
adversary/environment runs. -/
theorem execMachine_fHComAnd_inv {AdvQ AdvR α : Type}
    (cap : ℕ → ℕ)
    (A : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor
      (Option HComAndOutput) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 HComAndInput HComAndOutput AdvQ AdvR) α)
    {st₀ st₁ : (execMachine (fHComAnd cap).toProtocol A κ C).State} {a : α}
    (hst₀ : st₀ ∈ (execMachine (fHComAnd cap).toProtocol A κ C).init.eval.support)
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fHComAnd cap).toProtocol A κ C).runFrom prog st₀)).support) :
    HComAndInv (cap κ) st₁.2 := by
  have hrel : HComAndStepRel (cap κ) st₀.2 st₁.2 := by
    refine execMachine_invariant_of_mem_support_runFrom (fHComAnd cap).toProtocol A κ C
      (HComAndStepRel (cap κ)) (hcomAndStepRel_refl (cap κ)) hcomAndStepRel_trans
      (fun q₀ s r hr => ?_) prog st₀ hx
    rcases q₀ with ⟨i, x⟩ | bq
    · simp only [IdealFunctionality.toProtocol, fHComAnd, StateT.run, Machine.closeEval_sample,
        ProbComp.eval_pure] at hr
      erw [PMF.mem_support_pure_iff] at hr
      subst r
      exact hcomAndStepInput_stepRel s i x
    · simp only [IdealFunctionality.toProtocol, fHComAnd, StateT.run, Machine.closeEval_sample,
        ProbComp.eval_pure] at hr
      erw [PMF.mem_support_pure_iff] at hr
      subst r
      exact hcomAndStepBackdoor_stepRel s bq
  have hs₀ : st₀.2 = { hcom := { bank := fun _ => { cap := cap κ } } } := by
    have h := (mem_support_execMachine_init hst₀).2
    simp only [IdealFunctionality.toProtocol, fHComAnd, ProbComp.eval_pure] at h
    erw [PMF.mem_support_pure_iff] at h
    exact h
  exact hrel (hs₀ ▸ hcomAndInv_init (cap κ))

/-- Concrete AND-soundness game parameterized by an arbitrary `HComAnd` functionality `f`: the
environment picks `(idA, idB, idD)`, then the receiver `sender + 1` queries `queryAnd idA idB idD`
together with `[idA]`, `[idB]`, `[idD]`, winning iff the AND receipt is verified while
`d ≠ (a && b)`. The nontrivial regime is an honest receiver `sender + 1 ∉ C` (including
`C = {sender}`); when `sender + 1 ∈ C`, `corruptRouter` returns `none` and the game trivially
evaluates to `PMF.pure false`. -/
@[expose] noncomputable def hcomAndSoundGame {AdvQ AdvR : Type} (sender : Fin 2)
    (f : IdealFunctionality 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput))
    (A : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
      AdvQ AdvR)
    (C : Finset (Fin 2))
    (env : ℕ → ProbOracleComp (execSpec 2 HComAndInput HComAndOutput AdvQ AdvR) (ℕ × ℕ × ℕ))
    (κ : ℕ) : Game :=
  ((execMachine f.toProtocol A κ C).run do
    let (idA, idB, idD) ← env κ
    let rAnd ← queryParty (sender + 1) (.queryAnd idA idB idD)
    let rA ← queryParty (sender + 1) (.queryOpen [idA])
    let rB ← queryParty (sender + 1) (.queryOpen [idB])
    let rD ← queryParty (sender + 1) (.queryOpen [idD])
    pure <| match rAnd, rA, rB, rD with
      | some (.andVerified s idA' idB' idD'),
        some (.openedLin _ a),
        some (.openedLin _ b),
        some (.openedLin _ d) =>
        decide (s = sender ∧ idA' = idA ∧ idB' = idB ∧ idD' = idD ∧ d ≠ (a && b))
      | _, _, _, _ => false).eval

private theorem map_toAnd_eq_openedLin {o : Option HComOutput} {ids : List ℕ} {v : Bool}
    (h : o.map HComOutput.toAnd = some (.openedLin ids v)) :
    o = some (.openedLin ids v) := by
  cases o with
  | none => simp at h
  | some x =>
    cases x with
    | committed _ | aborted => simp [HComOutput.toAnd] at h
    | openedLin ids' v' =>
      simp only [Option.map_some, HComOutput.toAnd, Option.some.injEq,
        HComAndOutput.openedLin.injEq] at h
      exact congrArg some (congrArg₂ HComOutput.openedLin h.1 h.2)

/-- Zero-error concrete committed-AND soundness for `fHComAnd cap`: even when `sender ∈ C`,
`hcomAndSoundGame` succeeds with probability `0` for every adversary `A` and predicate `Within`. -/
theorem fHComAnd_andSound_succWithin {AdvQ AdvR : Type} {Resource : Type*}
    (sender : Fin 2) (cap : ℕ → ℕ)
    (A : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor
      (Option HComAndOutput) AdvQ AdvR)
    (C : Finset (Fin 2))
    (Within : ℕ → Resource →
      (ℕ → ProbOracleComp (execSpec 2 HComAndInput HComAndOutput AdvQ AdvR) (ℕ × ℕ × ℕ)) → Prop) :
    Game.SuccWithin (hcomAndSoundGame sender (fHComAnd cap) A C) Within (fun _ _ => 0) := by
  intro κ _ env _
  suffices hzero : hcomAndSoundGame sender (fHComAnd cap) A C env κ true = 0 by
    simp [Game.succProbability, hzero]
  rw [PMF.apply_eq_zero_iff]
  intro hmem
  rw [hcomAndSoundGame, Machine.eval_run_eq_bind_closeEval, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨st₀, hst₀, hmem⟩
  rw [PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨⟨b, stEnd⟩, hsup, htrue⟩
  simp only [Machine.runFrom_bind] at hsup
  rcases (Machine.mem_support_closeEval_bind.mp hsup) with ⟨⟨⟨idA, idB, idD⟩, st₁⟩, h₁, hsup⟩
  rcases (Machine.mem_support_closeEval_bind.mp hsup) with ⟨⟨rAnd, st₂⟩, hrAnd, hsup⟩
  rcases (Machine.mem_support_closeEval_bind.mp hsup) with ⟨⟨rA, st₃⟩, hrA, hsup⟩
  rcases (Machine.mem_support_closeEval_bind.mp hsup) with ⟨⟨rB, st₄⟩, hrB, hsup⟩
  rcases (Machine.mem_support_closeEval_bind.mp hsup) with ⟨⟨rD, st₅⟩, hrD, hsup⟩
  simp only [Machine.runFrom_pure, Machine.mem_support_closeEval_pure, Prod.mk.injEq] at hsup
  rcases hsup with ⟨rfl, _⟩
  have hinv₁ : HComAndInv (cap κ) st₁.2 := execMachine_fHComAnd_inv cap A κ C _ hst₀ h₁
  by_cases hrc : sender + 1 ∈ C
  · rw [runFrom_queryParty_of_mem hrc hrAnd] at htrue; simp at htrue
  · rcases runFrom_queryParty_pure_of_notMem hrc rfl hrAnd with ⟨hrAnd_eq, hs₂'⟩
    have hs₂ : st₂.2 = st₁.2 := hs₂'.trans (by
      dsimp only [fHComAnd, HComAndState.stepInput]
      cases st₁.2.andSlots (1 - (sender + 1)) idD <;> dsimp only
      split_ifs <;> rfl)
    rcases runFrom_queryParty_pure_of_notMem hrc rfl hrA with ⟨hrA_eq, hs₃⟩
    rcases runFrom_queryParty_pure_of_notMem hrc rfl hrB with ⟨hrB_eq, hs₄⟩
    rcases runFrom_queryParty_pure_of_notMem hrc rfl hrD with ⟨hrD_eq, _⟩
    rcases andSound_match_eq_true htrue with ⟨a, b, d, _, _, _, heqAnd, heqA, heqB, heqD, hneq⟩
    have hsnd : 1 - (sender + 1) = sender := by fin_cases sender <;> rfl
    rw [hrAnd_eq] at heqAnd
    rw [hrA_eq, hs₂] at heqA
    rw [hrB_eq, hs₃, hs₂] at heqB
    rw [hrD_eq, hs₄, hs₃, hs₂] at heqD
    dsimp only [HComAndState.stepInput, HCom2State.stepInput] at heqAnd heqA heqB heqD
    rw [hsnd] at heqAnd heqA heqB heqD
    cases hslot : st₁.2.andSlots sender idD with
    | idle | pending _ _ | aborted => simp [hslot] at heqAnd
    | verified idA'' idB'' =>
      simp only [hslot] at heqAnd
      split_ifs at heqAnd with hmatch
      · rcases by simpa [Bool.and_eq_true, decide_eq_true_eq] using hmatch with ⟨rfl, rfl⟩
        obtain ⟨bitA, bitB, hA, hB, hD⟩ :=
          exists_bits_of_bitsAndHolds (hinv₁.andSlots_spec sender idD _ _ (Or.inr hslot))
        have hbank := hinv₁.bank_inv sender
        have hvA := (hbank.opened_spec [idA''] a
          (stepReceiver_queryOpen_eq_openedLin (map_toAnd_eq_openedLin heqA)).2.1).2
        have hvB := (hbank.opened_spec [idB''] b
          (stepReceiver_queryOpen_eq_openedLin (map_toAnd_eq_openedLin heqB)).2.1).2
        have hvD := (hbank.opened_spec [idD] d
          (stepReceiver_queryOpen_eq_openedLin (map_toAnd_eq_openedLin heqD)).2.1).2
        simp [hvA, hvB, hvD, xorBits, hA, hB, hD] at hneq
      · simp at heqAnd

/-! ### 5. Concrete sharpness and separation witnesses (`= 1` advantage / win) -/

/-- Three-query dummy-adversary distinguisher targeting the capacity boundary slot `id = cap₁ κ`:
commits `true` at `cap₁ κ` as `sender`, delivers the commitment receipt via backdoor, and polls
receiver `sender + 1`. -/
@[expose] def hcomCapBoundaryEnv (sender : Fin 2) (cap₁ : ℕ → ℕ) :
    Environment 2 HComInput HComOutput (RoutedNetQ 2 HComInput HComBackdoor)
      (RoutedNetR HComOutput (Option HComOutput)) :=
  fun κ _ => do
    let _ ← queryParty sender (.commit (cap₁ κ) true)
    let _ ← queryAdv (.inr (.deliverCommit (cap₁ κ)))
    let r ← queryParty (sender + 1) (.queryCommit (cap₁ κ))
    pure <| decide (r = some (.committed (cap₁ κ)))

/-- `hcomCapBoundaryEnv` issues `3` queries (`OracleComp.IsQueryBounded _ 3`). -/
theorem hcomCapBoundaryEnv_isQueryBounded (sender : Fin 2) (cap₁ : ℕ → ℕ) (κ : ℕ)
    (z : List Bool) :
    OracleComp.IsQueryBounded (hcomCapBoundaryEnv sender cap₁ κ z) 3 :=
  (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

/-- If `cap₁ κ < cap₂ κ`, `hcomCapBoundaryEnv` distinguishes `fHCom sender cap₁` from
`fHCom sender cap₂` (`C = ∅`) with exact advantage `1`. -/
theorem advantage_hcomCapBoundaryEnv_eq_one (sender : Fin 2) {cap₁ cap₂ : ℕ → ℕ} {κ : ℕ}
    (hlt : cap₁ κ < cap₂ κ) (z : List Bool) :
    advantage (fHCom sender cap₁).toProtocol (fHCom sender cap₂).toProtocol
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) ∅ (hcomCapBoundaryEnv sender cap₁) κ z = 1 := by
  have heq₁ : (exec (fHCom sender cap₁).toProtocol (dummyAdversary 2 _ _) ∅
      (hcomCapBoundaryEnv sender cap₁) κ z).eval = PMF.pure false := by
    rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    fin_cases sender <;>
      uc_norm [hcomCapBoundaryEnv, queryParty, queryAdv, corruptRouter, routeNet,
        IdealFunctionality.toProtocol, fHCom, HComState.stepInput, HComState.stepSender,
        HComState.stepReceiver, HComState.stepBackdoor, Finset.notMem_empty, ↓reduceIte,
        StateT.run, Nat.lt_irrefl]
  have hns : sender + 1 ≠ sender := by fin_cases sender <;> decide
  have heq₂ : (exec (fHCom sender cap₂).toProtocol (dummyAdversary 2 _ _) ∅
      (hcomCapBoundaryEnv sender cap₁) κ z).eval = PMF.pure true := by
    rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [hcomCapBoundaryEnv, queryParty, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fHCom, HComState.stepInput, HComState.stepSender,
      HComState.stepReceiver, HComState.stepBackdoor, Finset.notMem_empty, ↓reduceIte,
      StateT.run, hns, decide_eq_true hlt]
    simp
  rw [advantage, heq₁, heq₂]
  simp [Game.advantage, Game.succProbability]

/-- Refutation: dropping `HComWithinCap cap₁` allows advantage `1` at `3` queries (`ucWithinCalls`),
refuting any concrete bound `ε κ 3 < 1` whenever `cap₁ κ < cap₂ κ`. -/
theorem not_fHCom_cap_indistinguishableWithin_of_lt (sender : Fin 2) {cap₁ cap₂ : ℕ → ℕ}
    {κ : ℕ} (hlt : cap₁ κ < cap₂ κ) {ε : ℕ → ℕ → ℝ≥0} (hε : ε κ 3 < 1) :
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (fHCom sender cap₁).toProtocol)
        (ucDummyGame (fHCom sender cap₂).toProtocol)
        ucWithinCalls ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ 3
    ⟨∅, hcomCapBoundaryEnv sender cap₁, []⟩
    (hcomCapBoundaryEnv_isQueryBounded sender cap₁ κ [])
    ?_
  dsimp only [ucDummyGame, ucGame, Game.advantage]
  have hadv := advantage_hcomCapBoundaryEnv_eq_one sender hlt []
  dsimp only [advantage, Game.advantage] at hadv
  rw [hadv]
  exact hε

/-- Four-query dummy-adversary distinguisher exploiting an unchecked odd-parity opening `[id₀]`
against `fHComXorChallenge ... (allowOdd := true)`. -/
@[expose] def hcomOddOpenAttack (sender : Fin 2) (id₀ : ℕ) :
    Environment 2 HComXorInput HComOutput (RoutedNetQ 2 HComXorInput HComBackdoor)
      (RoutedNetR HComOutput (Option HComOutput)) :=
  fun _ _ => do
    let _ ← queryParty sender (.commitPair false false)
    let _ ← queryParty sender (.openLin [id₀])
    let _ ← queryAdv (.inr (.deliverOpen [id₀]))
    let r ← queryParty (sender + 1) (.queryOpen [id₀])
    pure <| match r with
      | some (.openedLin _ v) => v
      | none => false
      | some _ => false

/-- `hcomOddOpenAttack` issues `4` queries (`OracleComp.IsQueryBounded _ 4`). -/
theorem hcomOddOpenAttack_isQueryBounded (sender : Fin 2) (id₀ : ℕ) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (hcomOddOpenAttack sender id₀ κ z) 4 :=
  (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

/-- Against `fHComXorChallenge ... (allowOdd := true)` with `id₀ ≠ id₁` and `id₀, id₁ < cap κ`,
`hcomOddOpenAttack` achieves exact advantage `1`, proving the even-parity condition in
`fHCom_xorOpen_indistinguishableWithin` is sharp. -/
theorem advantage_hcomOddOpenAttack_eq_one (sender : Fin 2) {cap : ℕ → ℕ} {id₀ id₁ κ : ℕ}
    (hne : id₀ ≠ id₁) (h0 : id₀ < cap κ) (h1 : id₁ < cap κ) (z : List Bool) :
    advantage (fHComXorChallenge sender cap id₀ id₁ true false).toProtocol
      (fHComXorChallenge sender cap id₀ id₁ true true).toProtocol
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) ∅ (hcomOddOpenAttack sender id₀) κ z = 1 := by
  have hns : sender + 1 ≠ sender := by fin_cases sender <;> decide
  have heq (b : Bool) : (exec (fHComXorChallenge sender cap id₀ id₁ true b).toProtocol
      (dummyAdversary 2 _ _) ∅ (hcomOddOpenAttack sender id₀) κ z).eval = PMF.pure b := by
    rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [hcomOddOpenAttack, queryParty, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fHComXorChallenge, Finset.notMem_empty, ↓reduceIte,
      StateT.run, hns, hne, h0, h1, HComState.stepSender, HComState.stepReceiver,
      HComState.stepBackdoor, HComState.allCommitted, xorBits,
      Function.update_of_ne, Function.update_self]
    simp [h1, hne, hne.symm]
  rw [advantage, heq false, heq true]
  simp [Game.advantage, Game.succProbability]

/-- Refutation: allowing odd-parity openings (`allowOdd = true`) yields advantage `1` at `4`
queries (`ucWithinCalls`), refuting any concrete bound `ε κ 4 < 1` whenever `id₀ ≠ id₁` and
`id₀, id₁ < cap κ`. -/
theorem not_fHCom_xorOpen_indistinguishableWithin_of_lt (sender : Fin 2) {cap : ℕ → ℕ}
    {id₀ id₁ κ : ℕ} (hne : id₀ ≠ id₁) (h0 : id₀ < cap κ) (h1 : id₁ < cap κ)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ε κ 4 < 1) :
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (fHComXorChallenge sender cap id₀ id₁ true false).toProtocol)
        (ucDummyGame (fHComXorChallenge sender cap id₀ id₁ true true).toProtocol)
        ucWithinCalls ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ 4
    ⟨∅, hcomOddOpenAttack sender id₀, []⟩
    (hcomOddOpenAttack_isQueryBounded sender id₀ κ []) ?_
  have hadv := advantage_hcomOddOpenAttack_eq_one sender hne h0 h1 []
  dsimp only [ucDummyGame, ucGame, advantage, Game.advantage] at hadv ⊢
  rwa [hadv]

/-- Unchecked-AND variant of `fHComAnd` that accepts `proveAnd` without checking `andHolds`. -/
@[expose] def brokenAndHCom (cap : ℕ → ℕ) :
    IdealFunctionality 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput) where
  State := HComAndState
  init := (fHComAnd cap).init
  onInput := fun i x s => pure <|
    match x with
    | .proveAnd idA idB idD =>
      if s.andSlots i idD == .idle then
        (none, s.setAnd i idD (.pending idA idB))
      else (none, s)
    | _ => s.stepInput i x
  onBackdoor := (fHComAnd cap).onBackdoor

/-- Dummy-adversary attack breaking `brokenAndHCom` in `hcomAndSoundGame` by committing
`(0 ↦ false, 1 ↦ false, 2 ↦ true)`, proving `(0, 1, 2)`, and delivering the receipts. -/
@[expose] def hcomBrokenAndAttack (sender : Fin 2) :
    ℕ → ProbOracleComp (execSpec 2 HComAndInput HComAndOutput
      (RoutedNetQ 2 HComAndInput HComAndBackdoor)
      (RoutedNetR HComAndOutput (Option HComAndOutput))) (ℕ × ℕ × ℕ) :=
  fun _ => do
    let _ ← queryParty sender (.commit 0 false)
    let _ ← queryParty sender (.commit 1 false)
    let _ ← queryParty sender (.commit 2 true)
    let _ ← queryParty sender (.openLin [0])
    let _ ← queryParty sender (.openLin [1])
    let _ ← queryParty sender (.openLin [2])
    let _ ← queryParty sender (.proveAnd 0 1 2)
    let _ ← queryAdv (.inr (.hcom ⟨sender, .deliverOpen [0]⟩))
    let _ ← queryAdv (.inr (.hcom ⟨sender, .deliverOpen [1]⟩))
    let _ ← queryAdv (.inr (.hcom ⟨sender, .deliverOpen [2]⟩))
    let _ ← queryAdv (.inr (.deliverAnd sender 2))
    pure (0, 1, 2)

/-- `hcomBrokenAndAttack` issues `11` queries (`ProbOracleComp.IsQueryBounded _ 11`). -/
theorem hcomBrokenAndAttack_isQueryBounded (sender : Fin 2) (κ : ℕ) :
    ProbOracleComp.IsQueryBounded (hcomBrokenAndAttack sender κ) 11 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
            (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
              (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
                (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
                  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
                    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
                      (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- Against `brokenAndHCom` with `2 < cap κ`, `hcomBrokenAndAttack` wins `hcomAndSoundGame` with
probability `1`, refuting any soundness bound `< 1`. -/
theorem succProbability_hcomBrokenAndAttack_eq_one (sender : Fin 2) {cap : ℕ → ℕ} {κ : ℕ}
    (hcap : 2 < cap κ) :
    Game.succProbability
      (hcomAndSoundGame sender (brokenAndHCom cap) (dummyAdversary 2 _ _) ∅
        (hcomBrokenAndAttack sender) κ) = 1 := by
  have hgame : (hcomAndSoundGame sender (brokenAndHCom cap) (dummyAdversary 2 _ _) ∅
      (hcomBrokenAndAttack sender) κ) = PMF.pure true := by
    have h0 : 0 < cap κ := by omega
    have h1 : 1 < cap κ := by omega
    change (exec (brokenAndHCom cap).toProtocol (dummyAdversary 2 _ _) ∅ (fun κ _ => do
      let (idA, idB, idD) ← hcomBrokenAndAttack sender κ
      let rAnd ← queryParty (sender + 1) (.queryAnd idA idB idD)
      let rA ← queryParty (sender + 1) (.queryOpen [idA])
      let rB ← queryParty (sender + 1) (.queryOpen [idB])
      let rD ← queryParty (sender + 1) (.queryOpen [idD])
      pure <| match rAnd, rA, rB, rD with
        | some (.andVerified s idA' idB' idD'),
          some (.openedLin _ a),
          some (.openedLin _ b),
          some (.openedLin _ d) =>
          decide (s = sender ∧ idA' = idA ∧ idB' = idB ∧ idD' = idD ∧ d ≠ (a && b))
        | _, _, _, _ => false) κ []).eval = PMF.pure true
    have hns : sender + 1 ≠ sender := by fin_cases sender <;> decide
    have hsnd : 1 - (sender + 1) = sender := by fin_cases sender <;> rfl
    rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [hcomBrokenAndAttack, queryParty, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, brokenAndHCom, fHComAnd, HComAndState.stepInput,
      HComAndState.stepBackdoor, HComAndState.setAnd, HComAndState.andHolds, bitsAndHolds,
      HCom2State.stepInput, HCom2State.stepBackdoor, HComState.stepSender,
      HComState.stepReceiver, HComState.stepBackdoor, HComState.allCommitted, xorBits,
      HComOutput.toAnd, Finset.notMem_empty, ↓reduceIte, StateT.run, hns, hsnd,
      decide_eq_true h0, decide_eq_true h1, decide_eq_true hcap,
      Function.update_of_ne, Function.update_self]
    simp [HComOutput.toAnd, HComAndState.init, HCom2State.init, h0, h1, hcap]
  rw [Game.succProbability, hgame]
  simp

/-- Refutation: `brokenAndHCom` fails concrete `Game.SuccWithin` for any bound `< 1` at `11`
queries when `2 < cap κ`. -/
theorem not_brokenAndHCom_andSound_succWithin_of_lt (sender : Fin 2) {cap : ℕ → ℕ} {κ : ℕ}
    (hcap : 2 < cap κ) {ε : ℕ → ℕ → ℝ≥0} (hε : ε κ 11 < 1) :
    ¬ Game.SuccWithin (hcomAndSoundGame sender (brokenAndHCom cap) (dummyAdversary 2 _ _) ∅)
        (fun κ q env => ProbOracleComp.IsQueryBounded (env κ) q) ε := by
  refine Game.SuccWithin.not_of_lt κ 11 (hcomBrokenAndAttack sender)
    (hcomBrokenAndAttack_isQueryBounded sender κ) ?_
  rw [succProbability_hcomBrokenAndAttack_eq_one sender hcap]
  exact hε

end Cslib.Crypto.Protocols.UC
