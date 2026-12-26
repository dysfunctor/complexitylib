/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Tactic.PolyTime.Init
public meta import CslibFrontier.Tactic.PolyTime
public meta import CslibFrontier.Tactic.PolyTime.PlainBoundary

/-!
# Control-flow, constructor, fold, and iteration Aesop rules for `polytime`

Registers the structural `PolyTime` Aesop tactics for conditionals (`polytimeConditional`,
`polytimeConditionalFast`), constructors (`polytimeConstruct`), list folds (`polytimeFold`),
bounded iterations (`polytimeIterate`), list-interface synthesis (`polytimeListInstance`), and
compositional `fun_prop` dispatch, together with their complementary safe/unsafe local-call guards.

## Main definitions

* `Cslib.Tactic.PolyTime.Internal.plain_foldl_bits_rule`: raw bit-list fold helper exposing the
  two Boolean growth cases.
-/

public section

namespace Cslib.Tactic.PolyTime

open Turing.MultiTapeTM Lean Meta Elab Tactic

/-- Synthesize list interfaces after recovering the element encoding from a known representation. -/
@[aesop safe tactic (rule_sets := [PolyTime])
  (index := [target ListEncoding _ _, target SizedListEncoding _ _])]
private meta def polytimeListInstance : TacticM Unit := withMainContext do
  Internal.synthListInterface (← getMainGoal)
  replaceMainGoal []

/-- Choose only the order of existing plain conditional recipes. Boolean guards retain their
arbitrary encoding and keep `ite_decide` as a fallback; non-Boolean concrete proposition guards
skip `ite` so unification never unfolds program bodies against `(_ = true)`. Inspection does not
retain metavariable assignments. -/
private meta def Internal.plainConditionalRules? (target : Expr) : MetaM (Option (Array Name)) := do
  let saved ← saveState
  try
    let target := (← instantiateMVars target).consumeMData
    let some stmt := Internal.parsePolyTimeStatement? target | return none
    Internal.withProgramBody stmt.program fun body => do
      let body ← if body.isAppOfArity ``ite 5 then pure body else whnfR body
      unless body.isAppOfArity ``ite 5 do return none
      let condition ← whnfR body.getAppArgs[1]!
      let boolean := condition.isAppOfArity ``Eq 3 &&
        condition.getAppArgs[0]!.isConstOf ``Bool &&
        condition.getAppArgs[2]!.isConstOf ``Bool.true
      if boolean then
        return some #[``ComputableInPolyTime.ite, ``ComputableInPolyTime.ite_decide]
      else if condition.hasExprMVar then
        return some #[``ComputableInPolyTime.ite_decide, ``ComputableInPolyTime.ite]
      else
        return some #[``ComputableInPolyTime.ite_decide]
  finally saved.restore

/-- Decompose constructors before generic composition can guess intermediate encodings. -/
private meta def Internal.polytimeConstruct (guard : TacticM Unit → TacticM Unit) : TacticM Unit :=
  withMainContext do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData
    let some stmt := Internal.parsePolyTimeStatement? target
      | throwError "expected a polynomial-time goal"
    let rawBits := stmt.outputEncoding.isConstOf ``encBits
    let rule ← Internal.withProgramBody stmt.program fun body => do
      if body.isAppOf ``HAppend.hAppend || body.isAppOf ``List.append then
        return if rawBits then ``ComputableInPolyTime.bitsAppend
          else ``ComputableInPolyTime.listAppend'
      if body.isAppOf ``List.cons then
        return if rawBits then ``ComputableInPolyTime.bitsCons
          else ``ComputableInPolyTime.cons'
      if body.isAppOf ``Prod.mk then return ``ComputableInPolyTime.prod
      throwError "expected a constructor"
    guard <| liftMetaTactic fun goal => do
      goal.applyConst rule

/-- Keep conditional guards and branches in joint search. Complete supplied guard evidence may
fix an encoding without an unsafe child-step penalty. The unprepared application is retained,
so that evidence and encoding alternatives remain available if later premises fail. -/
@[aesop unsafe 98% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeConditional : Aesop.RuleTac := fun input => input.goal.withContext do
  let some rules ← Internal.plainConditionalRules? (← input.goal.getType)
    | throwError "expected a plain conditional program"
  let capture (goals : List MVarId) (probability : Float) : Aesop.BaseM Aesop.RuleApplication := do
    let goals ← goals.toArray.mapM (Aesop.mvarIdToSubgoal input.goal)
    return {
      goals
      postState := ← saveState
      scriptSteps? := none
      successProbability? := some ⟨probability⟩ }
  let initial ← saveState
  let mut applications := #[]
  for i in [:rules.size] do
    try
      let goals ← withReducible <| input.goal.applyConst rules[i]!
      let applied ← saveState
      let probability := if i == 0 then 0.98 else 0.97
      try
        let name := if rules[i]! == ``ComputableInPolyTime.ite then `hc else `hcondition
        if let some guard ← goals.findM? fun goal => return name.isSuffixOf (← goal.getTag) then
          let proof? ← guard.withContext do Internal.knownLocalCertificate (← guard.getType)
          if let some proof := proof? then
            guard.assign proof
            let remaining ← goals.filterM fun goal => return !(← goal.isAssignedOrDelayedAssigned)
            applications := applications.push (← capture remaining probability)
      catch _ => pure ()
      finally applied.restore
      applications := applications.push (← capture goals probability)
    catch _ => pure ()
    finally initial.restore
  if applications.isEmpty then throwError "no conditional recipe applies"
  return ⟨applications⟩

/-- Finish a supplied-guard conditional before a generic unsafe rule can close its parent.
Only supplied local evidence and conditional recipes run in this optional attempt; complete
proofs alone commit. Unresolved targets and competing local/named calls retain the
ordinary joint alternatives, including every unprepared application. -/
@[aesop safe -21 tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeConditionalFast : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if target.hasExprMVar then throwError "conditional target is not yet determined"
  let some rules ← Internal.plainConditionalRules? target
    | throwError "expected a plain conditional program"
  if ← Internal.hasLocalCall goal then
    throwError "a local certificate precedes conditional decomposition"
  let key ← Cslib.Tactic.efficiencyKey target
  unless ((Cslib.Tactic.certificateExt.getState (← getEnv)).getD key #[]).isEmpty do
    throwError "a named certificate precedes conditional decomposition"
  for rule in rules do
    let before ← saveState
    try
      let goals ← withReducible <| goal.applyConst rule
      let guardName := if rule == ``ComputableInPolyTime.ite then `hc else `hcondition
      let some guard ← goals.findM? fun g => return guardName.isSuffixOf (← g.getTag)
        | throwError "conditional rule produced no guard premise"
      let some proof ← guard.withContext do Internal.knownLocalCertificate (← guard.getType)
        | throwError "conditional guard needs joint search"
      guard.assign proof
      let remaining ← goals.filterM fun g => return !(← g.isAssignedOrDelayedAssigned)
      setGoals remaining
      unless remaining.isEmpty do
        let known := mkIdent ``Internal.applyLocalCertificates
        -- Reuse the registered descriptor: resolving its private declaration by syntax
        -- would depend on whether the caller is elaborating an exported theorem.
        let env ← getEnv
        let (ext, _, _, _, _) ← Aesop.Frontend.getGlobalRuleSetData `PolyTime
        let index := (ext.getState env).unsafeRules.fold (init := {}) fun index rule =>
          if rule.name.name == ``polytimeConditional then index.add rule rule.indexingMode
          else index
        let env := Cslib.Tactic.modifyLocalScopedState ext env fun _ =>
          { Aesop.BaseRuleSet.empty with unsafeRules := index }
        withEnv env do
          evalTactic (← `(tactic| solve | all_goals
            aesop
              (config :=
                { terminal := true
                  enableSimp := false
                  assumptionTransparency := .reducible
                  applyHypsTransparency := .reducible })
              (rule_sets := [-builtin, -default, PolyTime])
              (add unsafe 100% tactic $known:ident)))
      if ← Aesop.hasSorry (mkMVar goal) then throwError "conditional premise was admitted"
      return
    catch _ => before.restore
  throwError "no supplied-guard conditional proof closed all premises"

/-- Let composition finish before trying loop specifications. -/
private meta def polytimeFunProp : TacticM Unit := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  discard <| Internal.polytimePredicate target
  if let some stmt := Internal.parsePolyTimeStatement? target then
    let env ← getEnv
    if ← Internal.withProgramInputAndBody stmt.program fun inputs body =>
        pure (Internal.isUncertifiedProjOfCondOrCtor env inputs body) then
      throwError "unreduced structure projection needs simplification first"
  if ← Cslib.Tactic.isFailedFastPath then
    throwError "root goal already failed compositional fast path"
  discard <| Internal.funPropWithPlainBoundaryCore 256

namespace Internal

/-- Fix a raw bit list's encoding and expose the two growth cases before proof search. -/
theorem plain_foldl_bits_rule {γ β : Type} {encIn : γ ↪ List Bool} {encB : β ↪ List Bool}
    {list : γ → List Bool} {init : γ → β} {step : β → Bool → β}
    (hlist : ComputableInPolyTime list encIn encBits)
    (hinit : ComputableInPolyTime init encIn encB)
    (hstep : ComputableInPolyTime (fun pair : β × Bool => step pair.1 pair.2)
      (encProd encB encBool) encB) {growth : ℕ}
    (hgrowth : ∀ state, (encB (step state false)).length ≤ (encB state).length + growth ∧
      (encB (step state true)).length ≤ (encB state).length + growth) :
    ComputableInPolyTime (fun x => (list x).foldl step (init x)) encIn encB :=
  ComputableInPolyTime.foldl_of_bounded_growth hlist hinit hstep
    (fun state bit => by cases bit; exacts [(hgrowth state).1, (hgrowth state).2])

end Internal

/-- Try discharging a list-fold goal after applying one fold rule: resolve `hlist`, match or solve
`hstep`, synthesize list interfaces, discharge `hgrowth` (preferring `growth := 0`), and close any
remaining premises. -/
private meta def dischargeFoldRule (applyRule : TacticM Unit) : TacticM Unit := do
  applyRule
  evalTactic (← `(tactic| case hlist => solve |
    aesop
      (config :=
        { terminal := true
          enableSimp := false
          assumptionTransparency := .reducible })
      (rule_sets := [PolyTime])))
  -- A supplied callback may require a noncanonical element interface for this list.
  -- Match that evidence before recovering an unknown encoding from the representation.
  let some stepGoal ← (← getGoals).findM? fun goal =>
      return (`hstep).isSuffixOf (← goal.getTag)
    | throwError "fold has no callback premise"
  if let some proof ← stepGoal.withContext do
      Internal.knownLocalCertificate (← stepGoal.getType) then
    stepGoal.assign proof
  -- A callback which ignores its element cannot recover that element's encoding.
  -- The traversed list's representation supplies it before checking the callback.
  for goal in ← getGoals do
    try Internal.synthListInterface goal catch _ => pure ()
  setGoals (← (← getGoals).filterM fun goal => return !(← goal.isAssigned))
  -- Growth and the initializer must use the callback's accumulator representation.
  unless ← stepGoal.isAssigned do Cslib.Tactic.solveTagged `hstep
  let afterList ← saveState
  try
    evalTactic (← `(tactic| case growth => exact 0))
    Cslib.Tactic.solveTagged `hgrowth
  catch _ =>
    afterList.restore
    Cslib.Tactic.solveTagged `hgrowth
  -- Commit only after all callback and growth obligations close.
  evalTactic (← `(tactic| all_goals solve |
    aesop
      (config :=
        { terminal := true
          enableSimp := false
          assumptionTransparency := .reducible })
      (rule_sets := [PolyTime])))

/-- Resolve the traversed list's encoding before certifying the step. Try a nonincreasing state
bound first, committing to it only after its growth obligation has been proved. -/
private meta def polytimeFold (guard : TacticM Unit → TacticM Unit) : TacticM Unit :=
  withMainContext <| Term.withoutErrToSorry <| withoutRecover do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData
    let some stmt := Internal.parsePolyTimeStatement? target
      | throwError "expected a polynomial-time goal"
    let isFold ← Internal.withProgramBody stmt.program fun body => pure (body.isAppOf ``List.foldl)
    unless isFold do throwError "expected a list fold"
    guard do
      let rules : Array (TacticM Unit) := #[
        liftMetaTactic fun goal => goal.applyConst ``Internal.plain_foldl_bits_rule,
        -- List interfaces depend on the encoding established by hlist. Retain their goals
        -- until that computation and its callback have fixed the encoding parameters.
        liftMetaTactic fun goal => goal.applyConst
          ``ComputableInPolyTime.foldl_of_bounded_growth { allowSynthFailures := true }]
      for applyRule in rules do
        let saved ← saveState
        try
          dischargeFoldRule applyRule
          return
        catch _ => saved.restore
      throwError "no supported list encoding"

/-- Apply the bounded-growth iteration rule once the goal is seen to be an iteration. -/
private meta def polytimeIterate (guard : TacticM Unit → TacticM Unit) : TacticM Unit :=
  withMainContext do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData
    let some stmt := Internal.parsePolyTimeStatement? target
      | throwError "expected a polynomial-time goal"
    let isIter ← Internal.withProgramBody stmt.program fun body => pure (body.isAppOf ``Nat.iterate)
    unless isIter do throwError "expected an iteration"
    guard <| liftMetaTactic fun goal => do
      goal.applyConst ``ComputableInPolyTime.iterate_of_bounded_growth

-- Keep inexpensive structural successes and failures when no local certificate competes.
-- Aesop postpones safe rules that assign encoding metavariables. Complementary guards avoid
-- duplicating those alternatives while retaining decomposition if a local certificate fails.
@[aesop safe -25 tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeConstructFast : TacticM Unit :=
  withMainContext do
    Internal.polytimeConstruct Internal.withoutLocalCall

@[aesop safe -20 tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeFunPropFast : TacticM Unit :=
  withMainContext do
    if (← Internal.plainConditionalRules? (← getMainTarget)).isSome then
      throwError "conditional alternatives precede generic composition"
    Internal.withoutLocalCall polytimeFunProp

@[aesop safe 50 tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeFoldFast : TacticM Unit :=
  polytimeFold Internal.withoutLocalCall

@[aesop safe tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeIterateFast : TacticM Unit :=
  polytimeIterate Internal.withoutLocalCall

@[aesop unsafe 95% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeConstructAlternative : TacticM Unit :=
  withMainContext do
    Internal.polytimeConstruct Internal.withLocalCall

@[aesop unsafe 90% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeFunPropAlternative : TacticM Unit :=
  withMainContext do
    if (← Internal.plainConditionalRules? (← getMainTarget)).isSome then
      polytimeFunProp
    else
      Internal.withLocalCall polytimeFunProp

@[aesop unsafe 85% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeFoldAlternative : TacticM Unit :=
  polytimeFold Internal.withLocalCall

@[aesop unsafe 85% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeIterateAlternative : TacticM Unit :=
  polytimeIterate Internal.withLocalCall

end Cslib.Tactic.PolyTime
