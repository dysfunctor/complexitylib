/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

meta import CslibFrontier.Tactic.PolyTime.PlainBoundary
import CslibFrontier.Tactic.PolyTime

/-! # Failure-hint scope and exceptional exits

These internal controls seed real backend failures inside the invocation wrapper, including
nested invocations, and drive direct failures and resource-limit exits through `polytime` and
`Internal.proveMainGoal`.
-/

set_option linter.privateModule false

open Lean Meta Elab Tactic Turing.MultiTapeTM Cslib.Tactic.PolyTime

namespace CslibFrontierTests.PolyTimeFailureHintScope

/-- Exercise a failed backend attempt and retain only the invocation's diagnostic state. -/
private meta def seedHint (type : Expr) : TacticM Unit := do
  let saved ← saveState
  try
    let goal ← mkFreshExprSyntheticOpaqueMVar type
    setGoals [goal.mvarId!]
    let result ← observing <| Internal.funPropWithPlainBoundary 256
    unless result matches .error _ do throwError "expected the backend to fail"
  finally
    saved.restore

private meta def failureMessage (action : TacticM Unit) : TacticM String := do
  let .error ex ← observing action | throwError "expected failure"
  ex.toMessageData.toString

private meta def checkHint (message expected unexpected : String) : TacticM Unit := do
  unless message.contains "polytime could not certify a subterm" && message.contains expected &&
      !message.contains unexpected do
    throwError "incorrect invocation hint\n{message}"

/-- Only this test observer catches all exceptions; the production wrapper uses normal catch. -/
private meta def observeAll (action : TacticM Unit) : TacticM (Except Exception Unit) :=
  (inferInstance : MonadAlwaysExcept Exception TacticM).except.tryCatch
    (do action; pure (.ok ())) (fun ex => pure (.error ex))

private meta def checkFailureScope (outer inner : Expr) : TacticM Unit := do
  let message ← failureMessage <| Internal.withFailureHint "polytime" do
    let nested ← failureMessage <| Internal.withFailureHint "polytime" do
      seedHint inner
      throwError "nested failure"
    checkHint nested "innerMissing" "outerMissing"
    -- The first nested invocation must restore the outer collector before it is populated.
    seedHint outer
    let nested ← failureMessage <| Internal.withFailureHint "polytime" do
      seedHint inner
      throwError "nested failure"
    checkHint nested "innerMissing" "outerMissing"
    throwError "outer failure"
  checkHint message "outerMissing" "innerMissing"
  -- A successful invocation can have failed routes; neither exit may leave a collector behind.
  Internal.withFailureHint "polytime" (seedHint outer)
  unless (failureHint.getState (← getEnv)).isNone do
    throwError "failure hint escaped its invocation"
  let message ← failureMessage <|
    Internal.withFailureHint "polytime" (throwError "unseeded failure")
  unless message == "unseeded failure" do throwError "unexpected unseeded hint\n{message}"
  let raises : Array (TacticM Unit × (Exception → Bool)) := #[
    ((do Core.throwMaxHeartbeat `polytimeFailureHint `maxHeartbeats 1000),
      Exception.isMaxHeartbeat),
    (throwMaxRecDepthAt (← getRef), Exception.isMaxRecDepth),
    (throwInterruptException, Exception.isInterrupt)]
  for (raise, isExpected) in raises do
    let .error original ← observeAll raise | throwError "expected a resource or interrupt exception"
    let .error wrapped ← observeAll <| Internal.withFailureHint "polytime" do
      seedHint outer
      raise
      | throwError "expected the wrapped exception"
    unless isExpected wrapped &&
        (← wrapped.toMessageData.toString) == (← original.toMessageData.toString) do
      throwError "the failure wrapper changed a resource or interrupt exception"
    unless (failureHint.getState (← getEnv)).isNone do
      throwError "failure hint escaped an exceptional exit"

#guard_msgs in
example (outerMissing innerMissing : List Bool → Bool) :
    (outerMissing, innerMissing) = (outerMissing, innerMissing) := by
  run_tac do
    let outerId := mkIdent `outerMissing
    let innerId := mkIdent `innerMissing
    checkFailureScope
      (← Term.elabType (← `(ComputableInPolyTime $outerId encBits encBool)))
      (← Term.elabType (← `(ComputableInPolyTime $innerId encBits encBool)))
    evalTactic (← `(tactic| rfl))

private meta def runPolytimeFail (ty : Expr) : TacticM String := do
  let saved ← saveState
  try
    let g ← mkFreshExprSyntheticOpaqueMVar ty
    setGoals [g.mvarId!]
    failureMessage <| evalTactic (← `(tactic| polytime))
  finally
    saved.restore

private meta def checkDirectPolytimeScope (outerGoalTy innerGoalTy : Expr) : TacticM Unit := do
  -- Direct `polytime` failure reports the deepest uncertifiable subterm without leaking across
  -- consecutive invocations.
  checkHint (← runPolytimeFail innerGoalTy) "innerMissing" "outerMissing"
  checkHint (← runPolytimeFail outerGoalTy) "outerMissing" "innerMissing"
  -- `polytime` rejects non-`ComputableInPolyTime` targets rather than discharging them as side
  -- goals (preserving overload disambiguation such as `exact ite (by polytime) ...`).
  let propMsg ← runPolytimeFail (mkConst ``True)
  unless propMsg.contains "expected a polynomial-time goal" do
    throwError "expected non-polytime target rejection, got:\n{propMsg}"
  -- Genuine resource-limit exceptions triggered inside `polytime` and `Internal.proveMainGoal`
  -- must traverse the engine's `catch` handlers and propagate unchanged rather than being caught
  -- or rewritten into subterm hints.
  let polyStx ← `(tactic| polytime)
  let hbBudget (act : TacticM Unit) : TacticM Unit :=
    Core.withCurrHeartbeats <|
      withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 3 }) act
  let recBudget (act : TacticM Unit) : TacticM Unit :=
    withTheReader Core.Context (fun ctx => { ctx with maxRecDepth := ctx.currRecDepth + 3 }) act
  let runOnFreshGoal (withBudget : TacticM Unit → TacticM Unit)
      (act : MVarId → TacticM Unit) : TacticM (Except Exception Unit) := do
    let saved ← saveState
    try
      let g ← mkFreshExprSyntheticOpaqueMVar outerGoalTy
      setGoals [g.mvarId!]
      observeAll (withBudget (act g.mvarId!))
    finally
      saved.restore
  for (label, withBudget, isExpected) in #[
      ("maxHeartbeats", hbBudget, Exception.isMaxHeartbeat),
      ("maxRecDepth", recBudget, Exception.isMaxRecDepth)] do
    let .ok () ← runOnFreshGoal withBudget (fun _ => pure ())
      | throwError "{label} budget fired before entering tactic"
    let .error caughtTac ← runOnFreshGoal withBudget (fun _ => evalTactic polyStx)
      | throwError "expected {label} exception from polytime"
    let tacMsg ← caughtTac.toMessageData.toString
    unless isExpected caughtTac && !tacMsg.contains "polytime could not certify a subterm" do
      throwError "polytime altered {label} exception:\n{tacMsg}"
    let .error caughtMain ← runOnFreshGoal withBudget (fun g => Internal.proveMainGoal g)
      | throwError "expected {label} exception from Internal.proveMainGoal"
    unless isExpected caughtMain do
      throwError "Internal.proveMainGoal altered {label} exception"

#guard_msgs in
example (outerMissing innerMissing : List Bool → Bool) :
    (outerMissing, innerMissing) = (outerMissing, innerMissing) := by
  run_tac do
    let outerId := mkIdent `outerMissing
    let innerId := mkIdent `innerMissing
    let outerGoalTy ← Term.elabType
      (← `(ComputableInPolyTime (fun x : List Bool => (x, $outerId x)) encBits
        (encProd encBits encBool)))
    let innerGoalTy ← Term.elabType
      (← `(ComputableInPolyTime (fun x : List Bool => (x, $innerId x)) encBits
        (encProd encBits encBool)))
    checkDirectPolytimeScope outerGoalTy innerGoalTy
    evalTactic (← `(tactic| rfl))

end CslibFrontierTests.PolyTimeFailureHintScope
