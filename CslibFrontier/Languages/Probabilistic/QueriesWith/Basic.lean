/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.OracleComp

/-!
# The requests of a deterministic run (pure core)

Answering every call `q` of an oracle program by `answer q` runs it deterministically:
`OracleComp.interpret (m := Id) answer program`. `OracleComp.queriesWith answer program` lists the
requests made along that run, in order. Only their answers matter
(`OracleComp.interpret_id_congr`): this locality underlies oracle constructions and adversary
arguments, which fix the answers to the requests a program makes and leave every other answer
free.

This base module depends only on the `PMF`-free `OracleComp` syntax; query-budget and
`supportWith` bridges live in `CslibFrontier.Languages.Probabilistic.QueriesWith`. It also proves
tree extensionality from deterministic stateful semantics
(`OracleComp.eq_of_interpret_stateM_eq`): two oracle programs with inhabited reply types that agree
under every deterministic stateful handler `StateM σ` are equal as `OracleComp` trees.

## Main definitions

* `Cslib.OracleComp.queriesWith`: the requests a deterministic run makes.

## Main results

* `Cslib.OracleComp.interpret_id_congr`: answers to requests that are not made do not matter.
* `Cslib.OracleComp.eq_of_interpret_stateM_eq`: agreement under every deterministic stateful
  oracle implies equality of `OracleComp` programs.
-/

@[expose] public section

namespace Cslib

namespace OracleComp

variable {ι α β : Type} {spec : OracleSpec.{0, 0} ι}

/-- The requests made by `program`, in order, when every call `q` is answered by `answer q`. -/
def queriesWith (answer : (q : ι) → spec q) : OracleComp spec α → List ι
  | .pure _ => []
  | .liftBind q next => q :: queriesWith answer (next (answer q))

@[simp, scoped grind =] theorem queriesWith_pure (answer : (q : ι) → spec q) (a : α) :
    queriesWith answer (pure a : OracleComp spec α) = [] := rfl

@[simp, scoped grind =] theorem queriesWith_query (answer : (q : ι) → spec q) (q : ι) :
    queriesWith answer (query q) = [q] := rfl

@[simp, scoped grind =] theorem queriesWith_query_bind (answer : (q : ι) → spec q) (q : ι)
    (next : spec q → OracleComp spec α) :
    queriesWith answer (query q >>= next) = q :: queriesWith answer (next (answer q)) := rfl

/-- Answering the first call and continuing. -/
@[simp, scoped grind =] theorem interpret_id_query_bind (answer : (q : ι) → spec q) (q : ι)
    (next : spec q → OracleComp spec α) :
    interpret (m := Id) answer (query q >>= next) = interpret (m := Id) answer (next (answer q)) :=
  rfl

/-- A sequence makes the requests of its first part, then those of the continuation selected by
the first result. -/
theorem queriesWith_bind (answer : (q : ι) → spec q) (program : OracleComp spec α)
    (next : α → OracleComp spec β) :
    queriesWith answer (program >>= next) = queriesWith answer program ++
      queriesWith answer (next (interpret (m := Id) answer program)) := by
  induction program using PFunctor.FreeM.induction with
  | pure a => rfl
  | lift_bind q cont ih =>
    exact congrArg (q :: ·) (ih (answer q))

/-- Postprocessing the result makes no request. -/
@[simp, scoped grind =] theorem queriesWith_map (answer : (q : ι) → spec q) (f : α → β)
    (program : OracleComp spec α) :
    queriesWith answer (f <$> program) = queriesWith answer program := by
  rw [← bind_pure_comp, queriesWith_bind, queriesWith_pure, List.append_nil]

/-- **Locality.** Answer functions that agree on the requests made under one of them give the
same result and the same requests. -/
theorem interpret_id_congr (answer answer' : (q : ι) → spec q) (program : OracleComp spec α)
    (h : ∀ q ∈ queriesWith answer program, answer' q = answer q) :
    interpret (m := Id) answer' program = interpret (m := Id) answer program ∧
      queriesWith answer' program = queriesWith answer program := by
  induction program using PFunctor.FreeM.induction with
  | pure a => exact ⟨rfl, rfl⟩
  | lift_bind q cont ih =>
    have hrest := ih (answer q) fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    change interpret (m := Id) answer' (cont (answer' q)) =
        interpret (m := Id) answer (cont (answer q)) ∧
      q :: queriesWith answer' (cont (answer' q)) = q :: queriesWith answer (cont (answer q))
    rw [h q (List.mem_cons_self ..)]
    exact ⟨hrest.1, congrArg (q :: ·) hrest.2⟩

/-! ### Extensionality from deterministic stateful semantics -/

/-- Stateful handler that records the first query made and answers every call with `default`. -/
private def firstQueryStep [∀ q, Inhabited (spec q)] (q : ι) (s : Option ι) :
    spec q × Option ι :=
  (default, s.or (some q))

/-- A handler recording the first query keeps an already-recorded query unchanged. -/
private theorem snd_run_interpret_firstQuery_some [∀ q, Inhabited (spec q)]
    (p : OracleComp spec α) (q₀ : ι) :
    ((interpret (m := StateM (Option ι))
      (fun q => (firstQueryStep q : StateM (Option ι) (spec q)))
      p).run (some q₀)).2 = some q₀ := by
  induction p using PFunctor.FreeM.induction with
  | pure _ => rfl
  | lift_bind q cont ih => exact ih default

open Classical in
/-- Stateful handler that answers the first query `q₁` with `r` and transitions to `some s₀`, and
delegates all subsequent queries to `step'`. -/
private noncomputable def stepAfterFirst [∀ q, Inhabited (spec q)] {σ' : Type}
    (q₁ : ι) (r : spec q₁) (s₀ : σ') (step' : (q : ι) → σ' → spec q × σ')
    (q : ι) : Option σ' → spec q × Option σ'
  | none => if hq : q = q₁ then (hq ▸ r, some s₀) else (default, some s₀)
  | some st => let res := step' q st; (res.1, some res.2)

/-- Once the first query has been answered, `stepAfterFirst` runs `step'` verbatim under `some`. -/
private theorem run_interpret_stepAfterFirst_some [∀ q, Inhabited (spec q)] {σ' : Type}
    (q₁ : ι) (r : spec q₁) (s₀ : σ') (step' : (q : ι) → σ' → spec q × σ')
    (p : OracleComp spec α) (st : σ') :
    (interpret (m := StateM (Option σ'))
      (fun q => (stepAfterFirst q₁ r s₀ step' q : StateM (Option σ') (spec q))) p).run (some st) =
      Prod.map id some
        ((interpret (m := StateM σ') (fun q => (step' q : StateM σ' (spec q))) p).run st) := by
  induction p using PFunctor.FreeM.induction generalizing st with
  | pure _ => rfl
  | lift_bind q cont ih => exact ih (step' q st).1 (step' q st).2

/-- **Tree extensionality from stateful semantics.** Two oracle programs with inhabited reply types
that agree under every deterministic stateful handler `StateM σ` are identical as `OracleComp`
trees. -/
theorem eq_of_interpret_stateM_eq [∀ q, Inhabited (spec q)] {p₁ p₂ : OracleComp spec α}
    (h : ∀ (σ : Type) (step : (q : ι) → σ → spec q × σ) (s : σ),
      (interpret (m := StateM σ) (fun q => (step q : StateM σ (spec q))) p₁).run s =
      (interpret (m := StateM σ) (fun q => (step q : StateM σ (spec q))) p₂).run s) :
    p₁ = p₂ := by
  induction p₁ using PFunctor.FreeM.induction generalizing p₂ with
  | pure a =>
    cases p₂ with
    | pure b =>
      have h0 := congrArg Prod.fst (h Unit (fun _ _ => (default, ())) ())
      exact congrArg PFunctor.FreeM.pure h0
    | liftBind q cont =>
      have h0 := congrArg Prod.snd (h (Option ι) firstQueryStep none)
      change none = ((interpret (m := StateM (Option ι))
        (fun q => (firstQueryStep q : StateM (Option ι) (spec q))) (cont default)).run
        (some q)).2 at h0
      rw [snd_run_interpret_firstQuery_some] at h0
      cases h0
  | lift_bind q₁ cont₁ ih =>
    cases p₂ with
    | pure b =>
      have h0 := congrArg Prod.snd (h (Option ι) firstQueryStep none)
      change ((interpret (m := StateM (Option ι))
        (fun q => (firstQueryStep q : StateM (Option ι) (spec q))) (cont₁ default)).run
        (some q₁)).2 = none at h0
      rw [snd_run_interpret_firstQuery_some] at h0
      cases h0
    | liftBind q₂ cont₂ =>
      have hq : q₁ = q₂ := by
        have h0 := congrArg Prod.snd (h (Option ι) firstQueryStep none)
        change ((interpret (m := StateM (Option ι))
            (fun q => (firstQueryStep q : StateM (Option ι) (spec q))) (cont₁ default)).run
            (some q₁)).2 =
          ((interpret (m := StateM (Option ι))
            (fun q => (firstQueryStep q : StateM (Option ι) (spec q))) (cont₂ default)).run
            (some q₂)).2 at h0
        rw [snd_run_interpret_firstQuery_some, snd_run_interpret_firstQuery_some] at h0
        exact Option.some.inj h0
      subst hq
      change PFunctor.FreeM.liftBind q₁ cont₁ = PFunctor.FreeM.liftBind q₁ cont₂
      congr 1
      funext r
      refine ih r (p₂ := cont₂ r) fun σ' step' s' => ?_
      have h0 := h (Option σ') (stepAfterFirst q₁ r s' step') none
      change (interpret (m := StateM (Option σ'))
          (fun q => (stepAfterFirst q₁ r s' step' q : StateM (Option σ') (spec q)))
          (cont₁ (stepAfterFirst q₁ r s' step' q₁ none).1)).run
          (stepAfterFirst q₁ r s' step' q₁ none).2 =
        (interpret (m := StateM (Option σ'))
          (fun q => (stepAfterFirst q₁ r s' step' q : StateM (Option σ') (spec q)))
          (cont₂ (stepAfterFirst q₁ r s' step' q₁ none).1)).run
          (stepAfterFirst q₁ r s' step' q₁ none).2 at h0
      simp only [stepAfterFirst, ↓reduceDIte] at h0
      rw [run_interpret_stepAfterFirst_some, run_interpret_stepAfterFirst_some] at h0
      simp only [Prod.map_def, id_eq] at h0
      exact Prod.ext (Prod.mk.inj h0).1 (Option.some.inj (Prod.mk.inj h0).2)

end OracleComp

end Cslib
