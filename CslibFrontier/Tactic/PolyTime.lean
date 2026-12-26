/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
public meta import CslibFrontier.Tactic.CertificatePreparation
public meta import CslibFrontier.Tactic.PolyTime.Init
public meta import CslibFrontier.Tactic.Realize.PPTCommon

/-!
# Synthesizing polynomial-time certificates

Syntax-directed polynomial-time certificate lowering (`polytime`), built on the shared lowering
utilities in `CslibFrontier.Tactic.Realize.PPTCommon`. Preserves `let` bindings for linear
`comp'`/`prod` sharing, matches local certificates and quantified implications, dispatches
`@[program_certificate]` rules with eager-premise ordering (backtracking across competing local
encodings on open eager premises such as `List.any`), discharges bounded-growth `List.foldl` and
`Nat.iterate` loops, applies single-step `@[fun_prop]` and applicable pure
`[aesop ... apply (rule_sets := [PolyTime])]` rules (including `index := [unindexed]` rules) under
the plain raw-tidy boundary, reduces constant-record projections, handles encoding coercions and
finite-subterm factoring, and uses a bounded leaf `fun_prop` fallback.

## Main definitions

* `polytime`: prove a polynomial-time certificate using syntax-directed lowering.
* `Cslib.Tactic.PolyTime.Internal.synthListInterface`: recover canonical element encodings from
  `encList`/`encBits` and synthesize `ListEncoding`/`SizedListEncoding`.
* `Cslib.Tactic.PolyTime.Internal.proveMainGoal`: top-level `ComputableInPolyTime` entry point
  with certified-program folding, completeness retry, and raw-tidy boundary enforcement.
* `Cslib.Tactic.PolyTime.Internal.plain_unary_to_binary` / `plain_getElem?_list`: plain
  unary-to-binary coercion helper and list-lookup helper certificate (with only
  `plain_getElem?_list` registered in `certificateExt` for search).
* `Cslib.Tactic.prepareCertificateGoal`: the preparation shared by efficiency tactics.

## References

Adapted from Cslib/Tactic/PolyTime.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`; deterministic search consumes the canonical
plain calculus.
-/

public meta section

namespace Cslib.Tactic.PolyTime

open Lean Meta Elab Tactic Turing.MultiTapeTM Cslib.Tactic.Realize.PPTCommon

/-- Recover an unknown element encoding from `encList`/`encBits` or by unifying against a
registered global `ListEncoding`/`SizedListEncoding` instance when the list representation has no
metavariables, then synthesize the target interface. -/
def Internal.synthListInterface (goal : MVarId) : MetaM Unit := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOfArity ``ListEncoding 3 || target.isAppOfArity ``SizedListEncoding 3 do
    throwError "expected a list interface"
  let element := target.getAppArgs[1]!
  let list ← whnfR target.getAppArgs[2]!
  if element.isMVar then
    if list.isAppOfArity ``encList 2 then
      unless ← isDefEq element list.getAppArgs[1]! do throwError "incompatible element encoding"
    else if list.isConstOf ``encBits then
      unless ← isDefEq element (mkConst ``encBool) do throwError "incompatible bit encoding"
    else if !list.hasExprMVar then
      let insts ← Meta.getGlobalInstancesIndex
      for entry in ← insts.getUnify target do
        let some nm := entry.globalName? | continue
        let saved ← saveState
        try
          let sgs ← goal.applyConst nm
          for sg in sgs do
            if !(← sg.isAssigned) then
              sg.assign (← synthInstance (← instantiateMVars (← sg.getType)))
          if !(← instantiateMVars target).hasExprMVar then return
          saved.restore
        catch ex =>
          if ex.isInterrupt || ex.isRuntime then throw ex
          saved.restore
  let target ← instantiateMVars target
  if target.hasExprMVar then throwError "encoding is not yet determined"
  goal.assign (← synthInstance target)

/-- Inspect the syntactic head constant (or projected structure field) of `body` together with its
reducible-WHNF head constant, without unfolding non-reducible definitions. -/
private def programHeadName? (body : Expr) : MetaM (Option (Name × Option Name)) := do
  let hn? ← headConstName? body
  let rn? := (← whnfR body.consumeMData).consumeMData.getAppFn.constName?
  return hn?.map (·, rn?)

/-- Reduce a head structure projection applied either to a constant (`x`-independent) record
expression (such as `(fieldBasisOps (ZMod p)).mul a b` to `a * b`) or, when `allowUncertified` is
`true`, to an input-dependent non-class, non-`Prod` structure expression whose projection function
has no registered `ComputableInPolyTime` `@[fun_prop]` or `@[program_certificate]` rule, keeping
primitive encodings and certified definitions folded under `withEncodingGuard`. -/
private def reduceConstRecordProj? (xFVar? : Option FVarId) (body : Expr)
    (allowUncertified : Bool := false) : MetaM (Option Expr) := do
  let body := body.consumeMData
  let env ← getEnv
  let isUncertifiedProj (structName projFn : Name) : Bool :=
    structName != ``Prod &&
    (((Mathlib.Meta.FunProp.functionTheoremsExt.getState env).theorems.getD projFn {}).getD
      ``ComputableInPolyTime #[]).isEmpty &&
    ((Cslib.Tactic.certificateExt.getState env).getD
      { predicate := ``ComputableInPolyTime, program := projFn, encoded := false } #[]).isEmpty
  let headAndRest? : Option (Expr × Array Expr) :=
    match body.getAppFn.consumeMData with
    | .proj structName idx s =>
      if isClass env structName then none
      else if xFVar?.any (s.containsFVar ·) then
        let ok := allowUncertified &&
          ((getStructureInfo? env structName).bind (·.getProjFn? idx)).any
            (isUncertifiedProj structName)
        if ok then some (body.getAppFn.consumeMData, body.getAppArgs) else none
      else some (body.getAppFn.consumeMData, body.getAppArgs)
    | .const fnName _ =>
      match env.getProjectionFnInfo? fnName with
      | some info =>
        if info.fromClass then none
        else
          let args := body.getAppArgs
          if h : info.numParams < args.size then
            let s := args[info.numParams]
            let ok := !(xFVar?.any (s.containsFVar ·)) ||
              (allowUncertified && match env.find? info.ctorName with
                | some (.ctorInfo ci) => isUncertifiedProj ci.induct fnName
                | _ => false)
            if ok then
              some (mkAppN body.getAppFn args[:info.numParams + 1],
                args[info.numParams + 1:].toArray)
            else none
          else none
      | none => none
    | _ => none
  let some (projHead, rest) := headAndRest? | return none
  let reducedHead ← whnf projHead
  if reducedHead == projHead then return none
  let reduced := (mkAppN reducedHead rest).headBeta
  if reduced == body then return none
  return some reduced

/-- Allocate and prove a fresh `ComputableInPolyTime` subgoal using `recSolve`. -/
private def proveCompGoal (recSolve : MVarId → MetaM Unit)
    (dom outTy prog encIn encOut : Expr) : MetaM Expr := do
  solveMVar recSolve (← mkAppOptM ``ComputableInPolyTime #[dom, outTy, prog, encIn, encOut])

/-- Try resolving a `.natural` unassigned metavariable dropped from a goal's local context or
target (e.g. `Fin ?m`), skipping delayed-assigned, read-only, synthetic-opaque, or sibling-goal
metavariables. For `Prop` types, any matching local hypothesis suffices; for non-`Prop` data types,
require a unique compatible local candidate (up to definitional equality) so distinct values are
never silently guessed, and assign via `isDefEq`. -/
private def tryResolveDroppedMVar (mv : MVarId)
    (restMVars : Std.HashSet MVarId := {}) : MetaM Bool := do
  if (← mv.isAssignedOrDelayedAssigned) || (← mv.isReadOnlyOrSyntheticOpaque) ||
      restMVars.contains mv then
    return false
  mv.withContext do
    let target ← instantiateMVars (← mv.getType)
    if ← isProp target then
      let mut decls : Array LocalDecl := #[]
      for decl in ← getLCtx do
        if !decl.isImplementationDetail then decls := decls.push decl
      for decl in decls.reverse do
        if ← tryMeta do
            unless ← isDefEq (mkMVar mv) decl.toExpr do throwError ""
            unless ← mv.isAssignedOrDelayedAssigned do throwError ""
        then return true
      return false
    let mut matched? : Option Expr := none
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if ← withoutModifyingState (isDefEq decl.type target) then
        if let some prev := matched? then
          if !(← withoutModifyingState (isDefEq prev decl.toExpr)) then
            return false
        else
          matched? := some decl.toExpr
    let some cand := matched? | return false
    tryMeta do
      unless ← isDefEq (mkMVar mv) cand do throwError ""
      unless ← mv.isAssignedOrDelayedAssigned do throwError ""

/-- Try closing a quantified side goal (including conjunctions of growth bounds with an open
`?growth` metavariable) by directly applying a local hypothesis before or after `simp`. -/
private def tryApplyLocalBound (goal : MVarId) : MetaM Bool :=
  tryMeta <| Cslib.Tactic.withoutEncodingGuard do
    let tryApplyOn (sg : MVarId) : MetaM Bool := sg.withContext do
      if ← tryMeta sg.assumption then return true
      let mut decls : Array LocalDecl := #[]
      for decl in ← getLCtx do
        if !decl.isImplementationDetail then decls := decls.push decl
      for decl in decls.reverse do
        if ← tryMeta do
            unless (← sg.apply decl.toExpr).isEmpty do throwError ""
        then return true
      return false
    let tryClose (g : MVarId) : MetaM Bool := do
      if ← tryApplyOn g then return true
      tryMeta do
        for sg in ← g.applyConst ``And.intro do
          unless ← tryApplyOn sg do throwError "unsolved conjunct"
    let (_, g) ← goal.intros
    if ← tryClose g then return
    let (res?, _) ← Lean.Meta.simpTarget g (← Simp.mkContext)
    let some g := res? | return
    unless ← tryClose g do throwError "no matching local bound"

/-- Discharge a non-`ComputableInPolyTime` side goal (growth bounds, `PolyBounded`, `≤`, `P`),
avoiding `mkAuxTheorem` wrappers so proof terms survive nested `withEnv` scopes inside `ppt` and
remain fully visible to `proofUsesGlobalRawTidy`. -/
private def dischargeSideGoal (goal : MVarId) : MetaM Unit := goal.withContext do
  if ← goal.isAssigned then return
  let ty ← instantiateMVars (← goal.getType)
  if ty.isAppOf ``ListEncoding || ty.isAppOf ``SizedListEncoding then
    Internal.synthListInterface goal; return
  if (← isClass? ty).isSome then
    if let some inst ← synthInstance? ty then goal.assign inst; return
  if ← tryMeta goal.assumption then return
  for r in #[``Nat.le_refl, ``Eq.refl] do
    if ← tryMeta (do unless (← goal.applyConst r).isEmpty do throwError "") then return
  if ← tryApplyLocalBound goal then return
  if ← tryMeta (do let (_, g) ← goal.intros; g.assumption) then return
  unless ← rawTransitionPremise ty do
    let preMVars ← collectGoalMVars goal
    let checkSideProof : MetaM Unit := do
      if ← hasFreshUnassignedMVars preMVars (mkMVar goal) then
        throwError "side-goal tactic leaked unassigned metavariables"
      if ← proofUsesGlobalRawTidy (mkMVar goal) then
        throwError "side-goal tactic used global raw tidy rule"
    let closeOmega (g : MVarId) : MetaM Unit := g.withContext do
      if ← tryMeta (withReducibleAndInstances g.assumption) then return
      let some g ← g.falseOrByContra | return
      g.withContext do
        let g' ← mkFreshExprSyntheticOpaqueMVar (← g.getType)
        Lean.Elab.Tactic.Omega.omega (← getLocalHyps).toList g'.mvarId!
        g.assign (← instantiateMVars g')
    let runSide (tac : TacticM Unit) : MetaM Bool :=
      tryMeta do
        let rem ← (Lean.Elab.Tactic.run goal <| Term.withoutErrToSorry <| withoutRecover <|
          Cslib.Tactic.withoutEncodingGuard tac).run'
        unless rem.isEmpty do throwError "side goal remained"
        checkSideProof
    if ← runSide (do evalTactic (← `(tactic| fun_prop (config := { maxSteps := 64 })))) then return
    if ← tryMeta (Cslib.Tactic.withoutEncodingGuard do
        let (_, g) ← goal.intros
        closeOmega g
        checkSideProof) then
      return
    if ← runSide (do
        evalTactic (← `(tactic| (intros; simp_all)))
        for g in ← getGoals do
          if ← g.isAssignedOrDelayedAssigned then continue
          let ok ←
            if ← tryMeta (withReducibleAndInstances g.assumption) then pure true
            else if ← tryMeta (closeOmega g) then pure true
            else do
              let s ← saveState
              try
                let rem ← evalTacticAt (← `(tactic| trivial)) g
                if rem.isEmpty then pure true else s.restore; pure false
              catch ex =>
                if ex.isInterrupt || ex.isRuntime then throw ex
                s.restore
                pure false
          unless ok do throwError "unsolved after simp_all"
        setGoals []) then
      return
    if ← runSide (do
        evalTactic (← `(tactic| (intros; simp_all; constructor)))
        for g in ← getGoals do
          unless ← g.isAssignedOrDelayedAssigned do closeOmega g
        setGoals []) then
      return
    if ← runSide (do
        evalTactic (← `(tactic| (intro _ b; cases b <;> simp_all)))
        for g in ← getGoals do
          unless ← g.isAssignedOrDelayedAssigned do closeOmega g
        setGoals []) then
      return
    if !(← instantiateMVars (← goal.getType)).hasExprMVar then
      if ← runSide (do
          Lean.Elab.Tactic.grind (← getMainGoal) { abstractProof := false } false #[] none) then
        return
  throwError "polytime: could not discharge side goal{indentExpr ty}"

/-- Try each compatible local `ComputableInPolyTime` certificate for `goal` before falling back to
`recSolve`, running `cont` inside each candidate's `MetaM` state so competing encodings backtrack
cleanly without committing to the first local certificate prematurely. -/
private def tryCertCandidatesThen (goal : MVarId) (recSolve : MVarId → MetaM Unit)
    (cont : MetaM Unit) : MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let mut localCands : Array Expr := #[]
  let mut isFVarProg := false
  if target.isAppOfArity ``ComputableInPolyTime 5 then
    let prog ← unwrapProgram target.getAppArgs[2]!
    let (head, headName?) ← lambdaBoundedTelescope prog 1 fun _ b => do
      let b := b.consumeMData
      pure (b.getAppFn, (← programHeadName? b).map Prod.fst)
    isFVarProg := head.isFVar
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let dty := (← whnfR (← instantiateMVars decl.type).consumeMData).consumeMData
      if dty.isAppOfArity ``ComputableInPolyTime 5 then
        let (certHead, certHeadName?) ←
          lambdaBoundedTelescope (← normCertProg dty.getAppArgs[2]!) 1 fun _ b => do
            let b := b.consumeMData
            pure (b.getAppFn, (← programHeadName? b).map Prod.fst)
        if certHead == head || (headName?.isSome && certHeadName? == headName?) ||
            (certHead.isLambda && head.isLambda) || !isFVarProg then
          localCands := localCands.push decl.toExpr
  let preMVars ← collectGoalMVars goal
  let matchedLocalRef ← IO.mkRef false
  for h in localCands.reverse do
    if ← tryMeta do
        if ← withReducible (isDefEq (← inferType h) target) then goal.assign h
        else applyCertWithArg goal h polyTimeSpec recSolve
        matchedLocalRef.set true
        cont
        if ← hasFreshUnassignedMVars preMVars (mkMVar goal) then
          throwError "fresh unassigned metavariable"
    then return true
  if isFVarProg && (← matchedLocalRef.get) then
    return false
  tryMeta do recSolve goal; cont

/-- Solve non-eager subgoals, deferring metavariable-output constants, list interfaces, and
typeclasses/parameters until sibling subgoals fix encodings. -/
private def solveNonEagerSubgoals (recSolve : MVarId → MetaM Unit) (sgs : Array MVarId)
    (parentMVars : Array MVarId := #[]) : MetaM Unit := do
  let mut constDeferred := #[]
  let mut listDeferred := #[]
  let mut deferred := #[]
  for sg in sgs do
    if ← sg.isAssigned then continue
    let ty ← instantiateMVars (← sg.getType)
    if ty.isAppOf ``ListEncoding || ty.isAppOf ``SizedListEncoding then
      listDeferred := listDeferred.push sg
    else if (← isClass? ty).isSome || !(← isProp ty) then
      deferred := deferred.push sg
    else if ← sg.withContext (isConstCompWithMVarOut ty) then
      constDeferred := constDeferred.push sg
    else
      recSolve sg
  for sg in listDeferred do
    if !(← sg.isAssigned) then Internal.synthListInterface sg
  for sg in constDeferred do
    if !(← sg.isAssigned) then recSolve sg
  for dg in deferred do
    if ← dg.isAssigned then continue
    dg.withContext do
      let ty ← instantiateMVars (← dg.getType)
      if (← isClass? ty).isSome then
        if let some inst ← synthInstance? ty then dg.assign inst
        else throwError "polytime: undetermined instance{indentExpr ty}"
      else if (← whnfR ty).isAppOfArity ``Function.Embedding 2 then
        let domTy := (← whnfR ty).getAppArgs[0]!
        let escapesToParent ← parentMVars.anyM fun pm => do
          if pm == dg then return true
          let v ← instantiateMVars (mkMVar pm)
          return v.hasExprMVar && (← getMVars v).contains dg
        if escapesToParent then
          pure ()
        else if (← getEnv).contains `Turing.MultiTapeTM.encFinite then
          if let some finInst ← synthInstance? (← mkAppM ``Finite #[domTy]) then
            let enc ← mkAppOptM `Turing.MultiTapeTM.encFinite #[domTy, finInst]
            unless ← isDefEq (mkMVar dg) enc do
              throwError "polytime: incompatible finite encoding{indentExpr ty}"
          else throwError "polytime: undetermined encoding{indentExpr ty}"
        else throwError "polytime: undetermined encoding{indentExpr ty}"
      else throwError "polytime: undetermined parameter{indentExpr ty}"

/-- Solve eager subgoals before `rest`, backtracking across competing local certificates (and
supplied scan callbacks `htest`) whenever an eager `ComputableInPolyTime` premise leaves an open
encoding metavariable in its output encoding. -/
private partial def solveEagerThenRest (recSolve : MVarId → MetaM Unit)
    (eager : List MVarId) (rest : Array MVarId) (parentMVars : Array MVarId) : MetaM Unit := do
  match eager with
  | [] => solveNonEagerSubgoals recSolve rest parentMVars
  | eg :: more =>
    if ← eg.isAssigned then
      solveEagerThenRest recSolve more rest parentMVars
    else
      let ty := (← instantiateMVars (← eg.getType)).consumeMData
      if ty.isAppOf ``ListEncoding || ty.isAppOf ``SizedListEncoding ||
          (← isClass? ty).isSome || !(← isProp ty) ||
          (← eg.withContext (isConstCompWithMVarOut ty)) then
        solveEagerThenRest recSolve more (#[eg] ++ rest) parentMVars
      else
        let hasOpenEncOut ←
          if ty.isAppOfArity ``ComputableInPolyTime 5 then
            pure (← instantiateMVars ty.getAppArgs[4]!).hasExprMVar
          else pure false
        if hasOpenEncOut then
          if ← tryCertCandidatesThen eg recSolve
              (solveEagerThenRest recSolve more rest parentMVars) then
            return
          if let some htestG ← rest.findM? fun g => do
              if ← g.isAssigned then return false
              let t ← g.getTag
              return t == `htest || (`htest).isSuffixOf t then
            let okCbFirst ← htestG.withContext do
              let cbPreMVars ← collectGoalMVars htestG
              let egPreMVars ← collectGoalMVars eg
              let cbTy := (← instantiateMVars (← htestG.getType)).consumeMData
              unless cbTy.isAppOfArity ``ComputableInPolyTime 5 do return false
              let mut cbCands : Array Expr := #[]
              for decl in ← getLCtx do
                if decl.isImplementationDetail then continue
                let dty := (← whnfR (← instantiateMVars decl.type).consumeMData).consumeMData
                if dty.isAppOfArity ``ComputableInPolyTime 5 then
                  cbCands := cbCands.push decl.toExpr
              for h in cbCands.reverse do
                if ← tryMeta do
                    if ← withReducible (isDefEq (← inferType h) cbTy) then htestG.assign h
                    else applyCertWithArg htestG h polyTimeSpec recSolve
                    recSolve eg
                    solveEagerThenRest recSolve more rest parentMVars
                    if (← hasFreshUnassignedMVars cbPreMVars (mkMVar htestG)) ||
                        (← hasFreshUnassignedMVars egPreMVars (mkMVar eg)) then
                      throwError "fresh unassigned metavariable"
                then return true
              return false
            if okCbFirst then return
          throwError "polytime: could not solve eager premise and remaining obligations"
        else
          recSolve eg
          solveEagerThenRest recSolve more rest parentMVars

/-- Solve subgoals produced by rule application, ordering eager premises first (with backtracking
over competing local certificates when an eager premise determines an open output encoding),
deferring metavariable-output constants and typeclasses until siblings fix encodings, and rejecting
fresh unassigned encoding metavariables. -/
private def solveSubgoals (recSolve : MVarId → MetaM Unit) (sgs : List MVarId)
    (eagerNames : Array Name := #[]) (parentMVars : Array MVarId := #[]) : MetaM Unit := do
  let mut eager := #[]
  let mut rest := #[]
  for sg in sgs do
    if ← sg.isAssigned then continue
    let tag ← sg.getTag
    if eagerNames.any (fun nm => tag == nm || nm.isSuffixOf tag) then
      eager := eager.push sg
    else
      rest := rest.push sg
  solveEagerThenRest recSolve eager.toList rest parentMVars

/-- Apply a rule action, optionally mark that application succeeded, check reducible no-progress
against `target`, and discharge all resulting subgoals. -/
private def applyAndSolve (target : Expr) (recSolve : MVarId → MetaM Unit)
    (applyFn : MetaM (List MVarId)) (eager : Array Name := #[])
    (parentMVars : Array MVarId := #[]) (appliedRef? : Option (IO.Ref Bool) := none)
    (checkProgress : Bool := true) : MetaM Unit := do
  let sgs ← applyFn
  if let some ref := appliedRef? then ref.set true
  if checkProgress then
    for sg in sgs do
      let sgTy ← instantiateMVars (← sg.getType)
      if ← withNewMCtxDepth (withReducible (isDefEq sgTy target)) then
        throwError "no progress"
  solveSubgoals recSolve sgs eager parentMVars

/-- `PolyTime`-specific local certificate matcher (extends `PPTCommon.tryLocalCall` with
4-bucket newest-first dispatch, quantified local implications at `.instances` transparency, and a
guarded default-transparency fallback for uncertified wrapper definitions, while reusing
`PPTCommon.applyCertWithArg`, `normCertProg`, and `isEncDefEq`). -/
private def tryPolyLocalCall (goal : MVarId) (target prog : Expr)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool :=
  goal.withContext do
  unless target.isAppOfArity ``ComputableInPolyTime 5 do return false
  if ← tryMeta (withReducible goal.assumption) then return true
  let progHead (p : Expr) : MetaM (Expr × Option Name) :=
    lambdaBoundedTelescope p 1 fun _ b => do
      let b := b.consumeMData
      pure (b.getAppFn, (← programHeadName? b).map Prod.fst)
  let (head, headName?) ← progHead prog
  let mut exactCandidates : Array Expr := #[]
  let mut headCandidates : Array Expr := #[]
  let mut impCandidates : Array Expr := #[]
  let mut fallbackCandidates : Array Expr := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let dty := (← whnfR (← instantiateMVars decl.type).consumeMData).consumeMData
    if dty.isAppOfArity ``ComputableInPolyTime 5 then
      if ← withNewMCtxDepth (withReducible (isDefEq dty target)) then
        exactCandidates := exactCandidates.push decl.toExpr
      else
        let (certHead, certHeadName?) ← progHead (← normCertProg dty.getAppArgs[2]!)
        if certHead == head || (headName?.isSome && certHeadName? == headName?) ||
            (certHead.isLambda && head.isLambda) then
          headCandidates := headCandidates.push decl.toExpr
        else
          fallbackCandidates := fallbackCandidates.push decl.toExpr
    else if dty.isForall then
      let headCompat ← withoutModifyingState do
        let (_, _, concl) ← forallMetaTelescope dty
        let conclW := (← whnfR concl).consumeMData
        unless conclW.isAppOfArity ``ComputableInPolyTime 5 do return false
        let impProg ← unwrapProgram conclW.getAppArgs[2]!
        let impHeadName? ← lambdaBoundedTelescope impProg 1 fun _ b => do
          let b := b.consumeMData
          if b.getAppFn.isMVar then return none
          return (← programHeadName? b).map Prod.fst
        return match impHeadName?, headName? with
          | some ih, some th => ih == th
          | _, _ => true
      if headCompat then impCandidates := impCandidates.push decl.toExpr
  let parentMVars ← getMVars target
  let preMVars ← collectGoalMVars goal
  for h in exactCandidates.reverse do
    if ← tryMeta (do
        if ← withReducible (isDefEq (← inferType h) target) then goal.assign h
        else throwError "") then
      return true
  for h in impCandidates.reverse do
    if ← tryMeta do
        let sgs ← withTransparency .instances (goal.apply h)
        for sg in sgs do
          if !(← sg.isAssigned) then discard <| tryMeta (withReducible sg.assumption)
        solveSubgoals recSolve sgs #[] parentMVars
        if ← hasFreshUnassignedMVars preMVars (mkMVar goal) then
          throwError "fresh unassigned metavariable"
    then return true
  for h in headCandidates.reverse do
    if ← tryMeta do
        applyCertWithArg goal h polyTimeSpec recSolve
        if ← hasFreshUnassignedMVars preMVars (mkMVar goal) then
          throwError "fresh unassigned metavariable"
    then return true
  let env ← getEnv
  let isProdHead := head.isConstOf ``Prod.fst || head.isConstOf ``Prod.snd ||
    (match head with | .proj ``Prod _ _ => true | _ => false)
  let isBlockedHead ← match headName? with
    | some nm => pure ((← getReducibilityStatus nm) == .irreducible)
    | none => pure false
  let isClassOrCoreHead := match headName? with
    | some nm =>
      (env.getProjectionFnInfo? nm).any (·.fromClass) ||
        #[``List.getD, ``List.map, ``List.foldl, ``List.take, ``List.drop, ``List.cons,
          ``List.append, ``List.range, ``Option.getD, ``Option.elim, ``Option.map,
          ``Nat.iterate, ``ite, ``decide].contains nm
    | none => false
  let allowDefaultFallback := !isProdHead && !isBlockedHead && !head.isFVar && !isClassOrCoreHead
  for h in fallbackCandidates.reverse do
    if ← tryMeta do
        let hty ← inferType h
        let htyW := (← whnfR (← instantiateMVars hty)).consumeMData
        unless htyW.isAppOfArity ``ComputableInPolyTime 5 do throwError ""
        unless ← isEncDefEq htyW.getAppArgs[4]! target.getAppArgs[4]! do throwError ""
        unless ← isEncDefEq htyW.getAppArgs[3]! target.getAppArgs[3]! do throwError ""
        let eqOk ← if allowDefaultFallback then isDefEq hty target
          else withTransparency .instances (isDefEq hty target)
        unless eqOk do throwError ""
        goal.assign h
    then return true
  return false

private def isNatArithOrCmpRule (r : Name) : Bool :=
  #[``ComputableInPolyTime.unary_add', `Turing.MultiTapeTM.ComputableInPolyTime.binary_add',
    ``ComputableInPolyTime.unary_sub', `Turing.MultiTapeTM.ComputableInPolyTime.binary_sub',
    ``ComputableInPolyTime.unary_mul', ``ComputableInPolyTime.binary_mul',
    ``ComputableInPolyTime.unary_div', `Turing.MultiTapeTM.ComputableInPolyTime.binary_div',
    ``ComputableInPolyTime.unary_mod', `Turing.MultiTapeTM.ComputableInPolyTime.binary_mod',
    ``ComputableInPolyTime.unary_lt', `Turing.MultiTapeTM.ComputableInPolyTime.binary_lt',
    ``ComputableInPolyTime.unary_le', ``ComputableInPolyTime.binary_le'].contains r

private def tryRuleOn (recSolve : MVarId → MetaM Unit) (g : MVarId) (r : Name)
    (eager : Array Name := #[]) : MetaM Bool := do
  unless (← getEnv).contains r do return false
  let target ← g.withContext do instantiateMVars (← g.getType)
  let parentMVars ← g.withContext do getMVars target
  let appliedInstRef ← IO.mkRef false
  if ← tryMeta <| applyAndSolve target recSolve
      (withTransparency .instances (g.applyConst r { allowSynthFailures := true }))
      eager parentMVars (some appliedInstRef) (checkProgress := false) then
    return true
  if ← appliedInstRef.get then return false
  if isNatArithOrCmpRule r then
    let hasAlias ← g.withContext do
      let ty := target.consumeMData
      unless ty.isAppOfArity ``ComputableInPolyTime 5 do return false
      let env ← getEnv
      return (← hasUnfoldableEncAlias env ty.getAppArgs[3]!) ||
        (← hasUnfoldableEncAlias env ty.getAppArgs[4]!)
    unless hasAlias do return false
  tryMeta <| applyAndSolve target recSolve
    (g.applyConst r { allowSynthFailures := true }) eager parentMVars none (checkProgress := false)

private def tryRulesOn (recSolve : MVarId → MetaM Unit) (g : MVarId) (rs : Array Name)
    (eager : Array Name := #[]) : MetaM Bool :=
  rs.anyM fun r => tryRuleOn recSolve g r eager

/-- Apply registered `@[program_certificate]` rules for the goal's efficiency key, respecting
eager-premise ordering, and return `(solved, triedRules)`. -/
private def tryProgramCertificates (goal : MVarId) (recSolve : MVarId → MetaM Unit)
    (tried : NameSet) : MetaM (Bool × NameSet) := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let some key ← observing? (Cslib.Tactic.efficiencyKey target) | return (false, tried)
  let env ← getEnv
  let rawModules := (rawImportClosureExt.getState env).get
  let certs := (Cslib.Tactic.certificateExt.getState env).getD key #[]
  let mut tried := tried
  let parentMVars ← getMVars target
  let targetEncOutMVar ←
    if target.isAppOfArity ``ComputableInPolyTime 5 then
      pure (← instantiateMVars target.getAppArgs[4]!).hasExprMVar
    else pure false
  for (certName, eager) in certs.reverse do
    if certName == ``ComputableInPolyTime.foldlWithInput_of_bounded_growth ||
        certName == ``ComputableInPolyTime.iterateWithInput_of_bounded_growth then
      continue
    if targetEncOutMVar &&
        #[`Turing.MultiTapeTM.ComputableInPolyTime.binary_add',
          `Turing.MultiTapeTM.ComputableInPolyTime.binary_sub',
          `Turing.MultiTapeTM.ComputableInPolyTime.binary_div',
          `Turing.MultiTapeTM.ComputableInPolyTime.binary_mod'].contains certName then
      continue
    if tried.contains certName then continue
    let some info := env.find? certName | continue
    if mayUseRaw env rawModules certName then
      if ← typeHasRawPremise info.type then continue
    let appliedInstRef ← IO.mkRef false
    if ← tryMeta <| applyAndSolve target recSolve
        (withTransparency .instances (goal.applyConst certName { allowSynthFailures := true }))
        eager parentMVars (some appliedInstRef) then
      return (true, tried)
    if ← appliedInstRef.get then
      tried := tried.insert certName
    else if !isNatArithOrCmpRule certName then
      let allowDefault ←
        if target.isAppOfArity ``ComputableInPolyTime 5 then
          let headName? ← lambdaTelescope (← unwrapProgram target.getAppArgs[2]!) fun _ b =>
            return (← programHeadName? b).map Prod.fst
          match headName? with
          | some hn =>
            pure (!((env.getProjectionFnInfo? hn).any (·.fromClass)) && !isUpstreamConst env hn)
          | none => pure true
        else pure true
      if allowDefault then
        let appliedRef ← IO.mkRef false
        if ← tryMeta <| applyAndSolve target recSolve
            (goal.applyConst certName { allowSynthFailures := true })
            eager parentMVars (some appliedRef) then
          return (true, tried)
        if ← appliedRef.get then tried := tried.insert certName
  return (false, tried)

/-- `PolyTime`-specific `@[fun_prop]` head-constant dispatcher (extends `PPTCommon.tryFunPropHead`
with the plain raw-tidy boundary, `tried`-rule deduplication, priority sorting with `List.range`
unary preference, composition-rule filtering before `applyCertWithArg`, and a guarded pass-2
default-transparency fallback for non-upstream, non-class heads). -/
private def tryPolyFunPropHead (goal : MVarId) (recSolve : MVarId → MetaM Unit)
    (tried : NameSet) (allowFallback : Bool := true) : MetaM (Bool × NameSet) :=
  goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity ``ComputableInPolyTime 5 do return (false, tried)
  let headInfo? ← lambdaTelescope (← unwrapProgram target.getAppArgs[2]!) fun _ b =>
    programHeadName? b
  let some (headName, reducedName?) := headInfo? | return (false, tried)
  if #[``Prod.mk, ``Prod.fst, ``Prod.snd, ``ite].contains headName then return (false, tried)
  let env ← getEnv
  let rawModules := (rawImportClosureExt.getState env).get
  let mut thms ← Mathlib.Meta.FunProp.getTheoremsForFunction headName ``ComputableInPolyTime
  if thms.isEmpty then
    if let some reducedName := reducedName? then
      if reducedName != headName then
        thms ← Mathlib.Meta.FunProp.getTheoremsForFunction reducedName ``ComputableInPolyTime
  let encOutExpr ← instantiateMVars target.getAppArgs[4]!
  let orderedThms :=
    let base := thms.reverse.toList.mergeSort fun a b => a.priority ≥ b.priority
    if headName == ``List.range && !encOutExpr.isMVar && encOutExpr.hasExprMVar then
      let (uRange, other) :=
        base.partition fun t => t.thmOrigin.name == ``ComputableInPolyTime.range
      (uRange ++ other).toArray
    else base.toArray
  let mut filtered : Array Mathlib.Meta.FunProp.FunctionTheorem := #[]
  let mut tried := tried
  for thm in orderedThms do
    let thmName := thm.thmOrigin.name
    if tried.contains thmName then continue
    let some info := env.find? thmName | continue
    if mayUseRaw env rawModules thmName then
      if ← typeHasRawPremise info.type then continue
    filtered := filtered.push thm
  let parentMVars ← getMVars target
  let preMVars ← collectGoalMVars goal
  let mut appliedInPass1 : NameSet := {}
  for thm in filtered do
    let appliedRef ← IO.mkRef false
    let applyInst : MetaM (List MVarId) := do
      withTransparency .instances (goal.apply (← thm.getProof) { allowSynthFailures := true })
    if ← tryMeta <| applyAndSolve target recSolve applyInst #[] parentMVars (some appliedRef) then
      return (true, tried)
    if ← appliedRef.get then
      appliedInPass1 := appliedInPass1.insert thm.thmOrigin.name
    if ← tryMeta do
        let proof ← thm.getProof
        let (mvars, _, concl) ← forallMetaTelescope (← instantiateMVars (← inferType proof))
        unless (← whnfR concl).consumeMData.isAppOfArity ``ComputableInPolyTime 5 do
          throwError "pred mismatch"
        let hasPolyPremise ← mvars.anyM fun mv => do
          pure ((← whnfR (← inferType mv)).consumeMData.isAppOf ``ComputableInPolyTime)
        if hasPolyPremise then throwError "composition rule"
        applyCertWithArg goal (mkAppN proof mvars) polyTimeSpec recSolve
        solveSubgoals recSolve (mvars.toList.map (·.mvarId!)) #[] parentMVars
        if ← hasFreshUnassignedMVars preMVars (mkMVar goal) then
          throwError "fresh unassigned metavariable"
    then return (true, tried)
  let isClassProj := (env.getProjectionFnInfo? headName).any (·.fromClass)
  if allowFallback && filtered.size ≤ 4 && !isClassProj && !isUpstreamConst env headName then
    for thm in filtered do
      if appliedInPass1.contains thm.thmOrigin.name then continue
      if ← tryMeta <| applyAndSolve target recSolve
          (do goal.apply (← thm.getProof) { allowSynthFailures := true })
          #[] parentMVars then
        return (true, tried)
  for thm in filtered do tried := tried.insert thm.thmOrigin.name
  return (false, tried)

/-- Apply applicable pure `apply` rules registered in the `PolyTime` Aesop rule set (combining
target-indexed and `index := [unindexed]` rules via `Aesop.Index.applicableRules`) directly in
`MetaM`, without invoking Aesop search and while enforcing the plain raw-tidy boundary. -/
private def tryAesopApplyRules (goal : MVarId) (recSolve : MVarId → MetaM Unit)
    (tried : NameSet) : MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let env ← getEnv
  let rawModules := (rawImportClosureExt.getState env).get
  let (ext, _, _, _, _) ← Aesop.Frontend.getGlobalRuleSetData `PolyTime
  let st := ext.getState env
  let isApplyRule {α} (r : Aesop.Rule α) : Bool :=
    r.name.builder == .apply && !st.erased.contains r.name
  let mut cands : Array Name := #[]
  let mut seen := tried
  for m in (← st.safeRules.applicableRules goal ∅ #[] isApplyRule) do
    let nm := m.rule.name.name
    if !seen.contains nm then
      seen := seen.insert nm
      cands := cands.push nm
  for m in (← st.unsafeRules.applicableRules goal ∅ #[] isApplyRule) do
    let nm := m.rule.name.name
    if !seen.contains nm then
      seen := seen.insert nm
      cands := cands.push nm
  let goalHeadInfo? ←
    if target.isAppOfArity ``ComputableInPolyTime 5 then
      lambdaTelescope (← unwrapProgram target.getAppArgs[2]!) fun _ b => programHeadName? b
    else pure none
  let parentMVars ← getMVars target
  for nm in cands do
    let some info := env.find? nm | continue
    if mayUseRaw env rawModules nm then
      if ← typeHasRawPremise info.type then continue
    let ctorMismatch ← forallTelescopeReducing info.type fun _ concl => do
      let concl := (← whnfR concl).consumeMData
      unless concl.isAppOfArity ``ComputableInPolyTime 5 do return false
      let some (rHead, _) ←
        lambdaTelescope (← unwrapProgram concl.getAppArgs[2]!) fun _ b => programHeadName? b
        | return false
      unless env.isConstructor rHead do return false
      return match goalHeadInfo? with
        | some (gh, gr?) => gh != rHead && gr? != some rHead
        | none => true
    if ctorMismatch then continue
    if ← tryMeta <| applyAndSolve target recSolve
        (withTransparency .instances (goal.applyConst nm { allowSynthFailures := true }))
        #[] parentMVars then
      return true
  return false

/-- Unprimed pair-form `@[fun_prop]` twin of a primed combinator rule, skipped in
`tryPolyFunPropHead` after its primed counterpart runs to avoid exponential backtracking. -/
private def unprimedTwin? (r : Name) : Option Name :=
  if r == ``ComputableInPolyTime.listGetDWithInput then some ``ComputableInPolyTime.listGetD
  else if r == ``ComputableInPolyTime.bitsGetDWithInput then some ``ComputableInPolyTime.bitsGetD
  else if isNatArithOrCmpRule r || #[``ComputableInPolyTime.bool_and',
      ``ComputableInPolyTime.bool_or', ``ComputableInPolyTime.listAppend',
      ``ComputableInPolyTime.cons'].contains r then
    match r with
    | .str p s => if s.endsWith "'" then some (.str p (s.dropEnd 1).toString) else none
    | _ => none
  else none

/-- Split a right-nested conjunction goal `P₁ ∧ P₂ ∧ ...` into its leaf conjuncts. -/
private partial def splitConjGoal (goal : MVarId) : MetaM (Array MVarId) := do
  if (← instantiateMVars (← goal.getType)).isAppOfArity ``And 2 then
    let [g1, g2] ← goal.applyConst ``And.intro | return #[goal]
    return (← splitConjGoal g1) ++ (← splitConjGoal g2)
  return #[goal]

/-- Jointly discharge a `PolyBounded ... ?growth ∧ ∀ ..., ... + ?growth x` conjunction,
backtracking across competing local `PolyBounded` hypotheses. -/
private def solveBoundConj (goal : MVarId) : MetaM Unit := goal.withContext do
  let parts ← splitConjGoal goal
  if parts.size == 2 then
    let (hpolyG, hgrowthG) := (parts[0]!, parts[1]!)
    let mut polyDecls : Array LocalDecl := #[]
    for decl in ← hpolyG.withContext getLCtx do
      if !decl.isImplementationDetail then polyDecls := polyDecls.push decl
    for decl in polyDecls.reverse do
      if ← tryMeta do
          unless (← hpolyG.apply decl.toExpr).isEmpty do throwError ""
          dischargeSideGoal hgrowthG
      then return
    if ← tryMeta do
        for r in ← hpolyG.applyConst ``PolyBounded.const do
          if !(← r.isAssigned) && (← r.getType).isConstOf ``Nat then r.assign (mkNatLit 0)
        dischargeSideGoal hgrowthG
    then return
    if ← tryMeta (do dischargeSideGoal hpolyG; dischargeSideGoal hgrowthG) then return
    throwError "polytime: could not discharge loop growth bound"
  else
    for p in parts do dischargeSideGoal p

/-- Jointly discharge `hlist ∧ hstep ∧ ListEncoding ?encA ?encL ∧ SizedListEncoding ?encA ?encL`,
trying callback-first before list-interface-first while backtracking across list certificates. -/
private def solveFoldComputeConj (goal : MVarId) (recSolve : MVarId → MetaM Unit) :
    MetaM Unit := do
  let parts ← splitConjGoal goal
  if parts.size == 4 then
    let (hlistG, hstepG, hleG, hsleG) := (parts[0]!, parts[1]!, parts[2]!, parts[3]!)
    let finishAfterList : MetaM Unit := do
      if ← tryCertCandidatesThen hstepG recSolve (do
          Internal.synthListInterface hleG
          Internal.synthListInterface hsleG) then return
      Internal.synthListInterface hleG
      Internal.synthListInterface hsleG
      recSolve hstepG
    unless ← tryCertCandidatesThen hlistG recSolve finishAfterList do
      throwError "polytime: could not discharge captured fold computation"
  else
    for p in parts do recSolve p

/-- Discharge optional `growth` / `hgrowth` loop subgoals, trying zero growth first. -/
private def dischargeGrowthSubgoals (findTag : Name → MetaM (Option MVarId)) : MetaM Unit := do
  let growthG? ← findTag `growth
  if let some hg ← findTag `hgrowth then
    if !(← hg.isAssigned) then
      let ok0 ← match growthG? with
        | some gvar =>
          tryMeta do
            if !(← gvar.isAssigned) then gvar.assign (mkNatLit 0)
            dischargeSideGoal hg
        | none => pure false
      unless ok0 do dischargeSideGoal hg

/-- Discharge `List.foldl` using `foldl_of_bounded_growth` or `foldlWithInput_of_bounded_growth`,
backtracking cleanly across competing list/callback encodings and polynomial growth bounds. -/
private def tryFoldl (goal : MVarId) (body : Expr) (xFVar? : Option FVarId)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := do
  let stepUsesX := body.getAppNumArgs ≥ 3 && xFVar?.any (body.getAppArgs[2]!.containsFVar ·)
  let rule := if stepUsesX then ``ComputableInPolyTime.foldlWithInput_of_bounded_growth
    else ``ComputableInPolyTime.foldl_of_bounded_growth
  tryMeta do
    let sgs ← goal.applyConst rule { allowSynthFailures := true }
    let findTag (nm : Name) := sgs.findM? fun g => do
      let t ← g.getTag; return t == nm || nm.isSuffixOf t
    if let some hcomp ← findTag `hcompute then
      if !(← hcomp.isAssigned) then solveFoldComputeConj hcomp recSolve
    if let some hbound ← findTag `hbound then
      if !(← hbound.isAssigned) then solveBoundConj hbound
    if let some hlist ← findTag `hlist then
      if !(← hlist.isAssigned) then
        let hstep? ← findTag `hstep
        let listIfaces ← sgs.filterM fun sg => do
          if ← sg.isAssigned then return false
          let ty ← instantiateMVars (← sg.getType)
          return ty.isAppOf ``ListEncoding || ty.isAppOf ``SizedListEncoding
        let afterList : MetaM Unit := do
          let okStepFirst ← match hstep? with
            | some hs =>
              tryCertCandidatesThen hs recSolve do
                for li in listIfaces do
                  if !(← li.isAssigned) then Internal.synthListInterface li
            | none => pure false
          unless okStepFirst do
            for li in listIfaces do
              if !(← li.isAssigned) then Internal.synthListInterface li
            if let some hs := hstep? then
              if !(← hs.isAssigned) then recSolve hs
        unless ← tryCertCandidatesThen hlist recSolve afterList do
          throwError "foldl list/step mismatch"
    if let some hinit ← findTag `hinit then
      if !(← hinit.isAssigned) then recSolve hinit
    dischargeGrowthSubgoals findTag
    solveSubgoals recSolve sgs

/-- Discharge `Nat.iterate` via `iterate_of_bounded_growth` or
`iterateWithInput_of_bounded_growth`. -/
private def tryIterate (goal : MVarId) (body : Expr) (xFVar? : Option FVarId)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := do
  let stepUsesX := body.getAppNumArgs ≥ 2 && xFVar?.any (body.getAppArgs[1]!.containsFVar ·)
  let rule := if stepUsesX then ``ComputableInPolyTime.iterateWithInput_of_bounded_growth
    else ``ComputableInPolyTime.iterate_of_bounded_growth
  tryMeta do
    let sgs ← goal.applyConst rule { allowSynthFailures := true }
    let findTag (nm : Name) := sgs.findM? fun g => do
      let t ← g.getTag; return t == nm || nm.isSuffixOf t
    for nm in #[`hcount, `hstep, `hinit] do
      if let some sg ← findTag nm then
        if !(← sg.isAssigned) then recSolve sg
    if let some hbound ← findTag `hbound then
      if !(← hbound.isAssigned) then solveBoundConj hbound
    dischargeGrowthSubgoals findTag
    solveSubgoals recSolve sgs

/-- Compound syntactic heads exhaustively dispatched by syntax-directed rules, so leaf `fun_prop`
is skipped on them. -/
private def isCompoundSyntaxHead (body : Expr) : Bool :=
  #[``List.foldl, ``Nat.iterate, ``List.map, ``List.flatMap, ``List.filter, ``List.find?,
    ``List.all, ``List.any, ``List.countP, ``ite, ``Prod.mk,
    ``Cslib.BitString.listStrictMajority].any body.isAppOf

/-- Close a constant leaf via `ComputableInPolyTime.const`, fixing `encBool` or `encFinite` on
open output encodings. -/
private def tryConstLeaf (goal : MVarId) (outTy encOut : Expr)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := do
  if !encOut.hasExprMVar then
    return ← tryRuleOn recSolve goal ``ComputableInPolyTime.const
  if outTy.isConstOf ``Bool then
    return ← tryMeta do
      unless ← isDefEq encOut (mkConst ``encBool) do throwError ""
      solveSubgoals recSolve (← goal.applyConst ``ComputableInPolyTime.const)
  if encOut.isMVar && (← getEnv).contains `Turing.MultiTapeTM.encFinite then
    if let some finInst ← synthInstance? (← mkAppM ``Finite #[outTy]) then
      return ← tryMeta do
        let enc ← mkAppOptM `Turing.MultiTapeTM.encFinite #[outTy, finInst]
        unless ← isDefEq encOut enc do throwError ""
        solveSubgoals recSolve (← goal.applyConst ``ComputableInPolyTime.const)
  return false

/-- Resolve `Prod.fst`/`Prod.snd` projection chains directly along `extractProjPath`,
falling back to `fst'`/`snd'` and guarded `fstWithEncoding`/`sndWithEncoding`. -/
private def tryProjResolution (goal : MVarId) (target dom outTy encIn encOut body : Expr)
    (xFVar? : Option FVarId) (recSolve : MVarId → MetaM Unit) : MetaM Bool := do
  if let some xFv := xFVar? then
    if let some steps := extractProjPath xFv body then
      if !steps.isEmpty then
        let mut curPrf ← mkAppOptM ``ComputableInPolyTime.id' #[dom, encIn]
        let mut curEnc := encIn
        let mut walked := true
        for isSnd in steps do
          let curEncW := (← whnfR (← instantiateMVars curEnc)).consumeMData
          if curEncW.isAppOfArity ``encProd 4 then
            curPrf ← mkAppM
              (if isSnd then ``ComputableInPolyTime.snd' else ``ComputableInPolyTime.fst')
              #[curPrf]
            curEnc := if isSnd then curEncW.getAppArgs[3]! else curEncW.getAppArgs[2]!
          else
            walked := false; break
        if walked then
          if ← tryMeta do
              unless ← isEncDefEq curEnc encOut do throwError ""
              unless ← isDefEq (← inferType curPrf) target do throwError ""
              goal.assign curPrf
          then return true
          let curEncW := (← whnfR (← instantiateMVars curEnc)).consumeMData
          if curEncW.isConstOf ``encNat && encOut.isConstOf ``encUnary then
            throwError "polytime: binary-to-unary projection requires an explicit bound"
          if ← tryMeta do
              let idFn ← withLocalDeclD `z outTy fun z => mkLambdaFVars #[z] z
              let hConv ← proveCompGoal recSolve outTy outTy idFn curEnc encOut
              let prf ← mkAppM ``ComputableInPolyTime.comp' #[hConv, curPrf]
              unless ← isDefEq (← inferType prf) target do throwError ""
              goal.assign prf
          then return true
          throwError "polytime: projection encoding mismatch{indentExpr target}"
  let allowConvProj := !encOut.hasExprMVar && !encOut.isAppOf ``encProd
  for (projFn, idx, rule, convRule) in #[
      (``Prod.fst, 0, ``ComputableInPolyTime.fst', ``ComputableInPolyTime.fstWithEncoding),
      (``Prod.snd, 1, ``ComputableInPolyTime.snd', ``ComputableInPolyTime.sndWithEncoding)] do
    let isRawProj := match body with | .proj ``Prod i _ => i == idx | _ => false
    if body.isAppOf projFn || isRawProj then
      if ← tryRuleOn recSolve goal rule then return true
      if allowConvProj then
        if ← tryRuleOn recSolve goal convRule then return true
  return false

/-- Dispatch `ite`, committing to `ComputableInPolyTime.ite` once its guard premise `hc` solves on
a Boolean guard (`b = true`) to prevent exponential backtracking across nested conditionals. -/
private def tryIteStep (goal : MVarId) (iteIsBoolEq iteCondHasMVar : Bool)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := do
  if iteIsBoolEq then
    let condSolvedRef ← IO.mkRef false
    if ← tryMeta do
        let parentMVars ← getMVars (← instantiateMVars (← goal.getType))
        let sgs ← withTransparency .instances
          (goal.applyConst ``ComputableInPolyTime.ite { allowSynthFailures := true })
        let (condG, rest) := sgs.partition fun sg => sgs.head?.any (· == sg)
        for cg in condG do
          if !(← cg.isAssigned) then recSolve cg
        condSolvedRef.set true
        solveSubgoals recSolve rest #[] parentMVars
    then return true
    if !(← condSolvedRef.get) then
      return ← tryRuleOn recSolve goal ``ComputableInPolyTime.ite_decide
    return false
  let iteRules := if iteCondHasMVar then
      #[``ComputableInPolyTime.ite_decide, ``ComputableInPolyTime.ite]
    else #[``ComputableInPolyTime.ite_decide]
  tryRulesOn recSolve goal iteRules

/-- Reduce literal `Function.Embedding.mk` / constant-record encoding projections on `DFunLike.coe`
before delegating to `PPTCommon.tryPolyTimeEncodingComp`. -/
private def tryEncodingReadout (goal : MVarId) (target dom prog encIn encOut body : Expr)
    (recSolve : MVarId → MetaM Unit) (recCont : MVarId → MetaM Unit) : MetaM Bool := do
  if body.isAppOfArity ``DFunLike.coe 6 then
    let reducedCoe? ← lambdaBoundedTelescope prog 1 fun xs b => do
      let b := b.consumeMData
      unless xs.size == 1 && b.isAppOfArity ``DFunLike.coe 6 do return none
      let e := b.getAppArgs[4]!.consumeMData
      let arg := b.getAppArgs[5]!
      if e.isAppOfArity ``Function.Embedding.mk 4 then
        return some (← mkLambdaFVars xs (mkApp e.getAppArgs[2]! arg).headBeta)
      if let some e' ← reduceConstRecordProj? (xs[0]?.map (·.fvarId!)) e then
        return some (← mkLambdaFVars xs (mkAppN b.getAppFn (b.getAppArgs.set! 4 e')))
      return none
    if let some reducedProg := reducedCoe? then
      let newTarget := mkAppN target.getAppFn (target.getAppArgs.set! 2 reducedProg)
      if ← tryMeta do
          unless ← withNewMCtxDepth (isDefEq target newTarget) do throwError ""
          recCont (← goal.replaceTargetDefEq newTarget)
      then return true
  tryPolyTimeEncodingComp goal target dom prog encIn encOut recSolve (allowMVarOut := true)

/-- Reduce constant-record field projections, constructor projections, or guarded `List.getD`
definitions and continue with `recCont`. -/
private def tryReduceHeadStep (goal : MVarId) (target prog : Expr)
    (recCont : MVarId → MetaM Unit) : MetaM Bool := do
  let reducedProg? ← lambdaBoundedTelescope prog 1 fun xs b => do
    let b := b.consumeMData
    let xFv? := xs[0]?.map (·.fvarId!)
    if let some b' ← reduceConstRecordProj? xFv? b true then
      return some (← mkLambdaFVars xs b')
    if let some b' ← reduceProj? b then
      let b' := b'.headBeta
      if b' != b then return some (← mkLambdaFVars xs b')
    if b.isAppOf ``List.getD then
      let optThms ← Mathlib.Meta.FunProp.getTheoremsForFunction ``Option.getD ``ComputableInPolyTime
      let hasExtraOpt := optThms.any fun t =>
        t.thmOrigin.name != ``ComputableInPolyTime.optionGetD &&
        t.thmOrigin.name != ``ComputableInPolyTime.optionGetDWithInput
      let getElemKey : Cslib.Tactic.EfficiencyKey :=
        { predicate := ``ComputableInPolyTime, program := ``getElem?, encoded := false }
      let getElemCerts := (Cslib.Tactic.certificateExt.getState (← getEnv)).getD getElemKey #[]
      let hasGetElemCert := getElemCerts.any fun (n, _) =>
        n != `Cslib.Tactic.PolyTime.Internal.plain_getElem?_list &&
        n != ``ComputableInPolyTime.getElem? &&
        n != ``ComputableInPolyTime.bitsGetElem?
      let hasDynDefault := b.getAppNumArgs ≥ 4 && (xFv?.any (b.getAppArgs[3]!.containsFVar ·))
      if hasExtraOpt || hasGetElemCert || hasDynDefault then
        if let some b' ← unfoldDefinition? b then
          let b' := b'.headBeta
          if b' != b then return some (← mkLambdaFVars xs b')
    return none
  let some reducedProg := reducedProg? | return false
  let newTarget := mkAppN target.getAppFn (target.getAppArgs.set! 2 reducedProg)
  tryMeta do
    unless ← withNewMCtxDepth (isDefEq target newTarget) do throwError ""
    recCont (← goal.replaceTargetDefEq newTarget)

/-- Dispatch finite-table application `f x (i x)` via `pi_apply`, `dpi_apply`, or `pi_apply'`. -/
private def tryPiApplyStep (goal : MVarId) (prog encOut body : Expr) (xFVar? : Option FVarId)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := do
  if !(xFVar?.any (body.appArg!.containsFVar ·)) then
    let preMVars ← collectGoalMVars goal
    if ← tryMeta do
        let argExpr ← lambdaTelescope prog fun xs b => do
          let b := b.consumeMData
          unless xs.size == 1 && b.isApp && !b.appArg!.containsFVar xs[0]!.fvarId! do throwError ""
          pure b.appArg!
        applyCertWithArg goal (← mkAppM ``ComputableInPolyTime.pi_apply #[encOut, argExpr])
          polyTimeSpec recSolve
        if ← hasFreshUnassignedMVars preMVars (mkMVar goal) then
          throwError "fresh unassigned metavariable"
    then return true
    let dpiNm := `Turing.MultiTapeTM.ComputableInPolyTime.dpi_apply
    if (← getEnv).contains dpiNm then
      if ← tryRuleOn recSolve goal dpiNm then return true
      if ← tryMeta do
          let e ← mkConstWithFreshMVarLevels dpiNm
          let (mvs, _, _) ← forallMetaTelescope (← inferType e)
          applyCertWithArg goal (mkAppN e mvs) polyTimeSpec recSolve
          solveSubgoals recSolve (mvs.toList.map (·.mvarId!))
          if ← hasFreshUnassignedMVars preMVars (mkMVar goal) then
            throwError "fresh unassigned metavariable"
      then return true
  tryRuleOn recSolve goal ``ComputableInPolyTime.pi_apply'

/-- Bounded leaf `fun_prop` fallback plus controlled one-shot non-zeta `dsimp` / guarded
`simpTarget` normalization. -/
private def tryLeafAndNormFallback (goal : MVarId) (target body : Expr)
    (isFVarHead allowSimp : Bool) (recAfterNorm recAfterSimp : MVarId → MetaM Unit) :
    MetaM Bool := do
  let fvarHasLocalHyp ← match body.getAppFn with
    | .fvar fv => do
      let mut found := false
      for d in ← getLCtx do
        if !d.isImplementationDetail && d.fvarId != fv && d.type.containsFVar fv then
          found := true; break
      pure found
    | _ => pure false
  if (!isFVarHead || fvarHasLocalHyp) && !(isCompoundSyntaxHead body) then
    if ← tryMeta do
        let rem ← (Lean.Elab.Tactic.run goal <| Term.withoutErrToSorry <| withoutRecover do
          evalTactic (← `(tactic| fun_prop (config := { maxSteps := 256 })))).run'
        unless rem.isEmpty do throwError "fun_prop left open goals"
        if ← proofUsesGlobalRawTidy (mkMVar goal) then
          throwError "fun_prop proof referenced global raw tidy calculus"
    then return true
  if !isFVarHead then
    let normCfg : Simp.Config :=
      { zeta := false, zetaDelta := false, zetaHave := false,
        letToHave := true, decide := false, proj := false }
    if ← tryMeta do
        let (normRes, _) ← Simp.main target (← Simp.mkContext (config := normCfg))
        unless normRes.expr != target do throwError ""
        unless ← withNewMCtxDepth (isDefEq target normRes.expr) do throwError ""
        recAfterNorm (← goal.replaceTargetDefEq normRes.expr)
    then return true
  if allowSimp then
    if !(← instantiateMVars target.getAppArgs[2]!).hasExprMVar then
      return ← tryMeta do
        let goalMVars ← getMVars target
        let erased := #[`List.headD_eq_head?_getD, `List.all_eq_true, `List.isEmpty_iff] ++
          (← Cslib.Tactic.foldedEncodingSimpLemmas goal)
        let rem ← (Lean.Elab.Tactic.run goal <| Term.withoutErrToSorry <| withoutRecover do
          let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
            (congrTheorems := ← getSimpCongrTheorems)
          let mut thms := ctx.simpTheorems
          for nm in erased do thms := thms.map (·.eraseCore (.decl nm))
          let (res?, _) ←
            Lean.Meta.simpTarget goal (ctx.setSimpTheorems thms) #[← Simp.getSimprocs]
          match res? with
          | none =>
            if ← goalMVars.anyM fun m => not <$> m.isAssignedOrDelayedAssigned then
              throwError "simp dropped goal metavariables"
            setGoals []
          | some g' =>
            if (← g'.getType) == target then throwError "unchanged"
            setGoals [g']).run'
        for g' in rem do recAfterSimp g'
  return false

/-- Main syntax-directed `ComputableInPolyTime` prover. -/
private partial def proveGoal (hintRef? : Option (IO.Ref (Option (Nat × String)))) (depth : Nat)
    (allowSimp : Bool) (goal : MVarId) (shareLets : Bool := true) (noListConv : Bool := false)
    (allowFallback : Bool := true) : MetaM Unit :=
  goal.withContext do
  if depth == 0 then throwError "polytime: recursion depth exceeded"
  if ← goal.isAssigned then return
  let target0 := (← Core.betaReduce (← instantiateMVars (← goal.getType))).consumeMData
  if !(target0.isAppOf ``ComputableInPolyTime) then
    if !(← whnfR target0).consumeMData.isAppOf ``ComputableInPolyTime then
      dischargeSideGoal goal; return
  let goal ← replaceTargetIfDefEq goal target0 (← flattenStructMatches target0)
  goal.withContext do
    let target := (← whnfR (← Core.betaReduce (← instantiateMVars (← goal.getType)))).consumeMData
    unless target.isAppOfArity ``ComputableInPolyTime 5 do
      dischargeSideGoal goal; return
    let recSolve (sg : MVarId) :=
      proveGoal hintRef? (depth - 1) false sg shareLets false allowFallback
    let recShareSolve (sg : MVarId) :=
      proveGoal hintRef? (depth - 1) false sg shareLets false false
    let recSolveNoShare (sg : MVarId) :=
      proveGoal hintRef? (depth - 1) allowSimp sg false false allowFallback
    let recCont (sg : MVarId) :=
      proveGoal hintRef? (depth - 1) allowSimp sg shareLets noListConv allowFallback
    -- 1. Peel / share `let` bindings via `PPTCommon.peelOrShareLet`
    let some goal ← peelOrShareLet goal polyTimeSpec recShareSolve shareLets
        (recSpec? := some recShareSolve)
        (recSolveNoShare? := if allowFallback then some recSolveNoShare else none)
        (unwindOnShareFail := true) | return
    goal.withContext do
      let target0' :=
        (← whnfR (← Core.betaReduce (← instantiateMVars (← goal.getType)))).consumeMData
      let origProg := target0'.getAppArgs[2]!
      let prog ← unwrapProgram origProg
      let goal ←
        if prog != origProg &&
            (origProg.containsConst (· == ``Function.comp) ||
              origProg.containsConst (· == ``id)) then
          replaceTargetIfDefEq goal target0'
            (mkAppN target0'.getAppFn (target0'.getAppArgs.set! 2 prog))
        else pure goal
      let target :=
        (← whnfR (← Core.betaReduce (← instantiateMVars (← goal.getType)))).consumeMData
      let dom := target.getAppArgs[0]!
      let outTy ← whnfR (← instantiateMVars target.getAppArgs[1]!)
      let encIn := target.getAppArgs[3]!
      let encOut := (← whnfR (← instantiateMVars target.getAppArgs[4]!)).consumeMData
      let (isId, isConst, xFVar?, body, iteIsBoolEq, iteCondHasMVar, piApplyArgFinite) ←
        lambdaBoundedTelescope prog 1 fun xs b => do
          let b := b.consumeMData
          let xFv? := if xs.size == 1 then some xs[0]!.fvarId! else none
          let (boolEq, condMVar) ←
            if b.isAppOfArity ``ite 5 then
              let cond ← whnfR b.getAppArgs[1]!
              let isBEq := cond.isAppOfArity ``Eq 3 &&
                cond.getAppArgs[0]!.isConstOf ``Bool && cond.getAppArgs[2]!.isConstOf ``Bool.true
              pure (isBEq, cond.hasExprMVar)
            else pure (false, false)
          let piFin ←
            if b.isApp && (xFv?.any (b.appFn!.containsFVar ·)) then
              match ← observing? (inferType b.appArg!) with
              | some argTy => pure (← synthInstance? (← mkAppM ``Finite #[argTy])).isSome
              | none => pure false
            else pure false
          pure (xs.size == 1 && b == xs[0]!, xs.size == 1 && !b.containsFVar xs[0]!.fvarId!,
            xFv?, b, boolEq, condMVar, piFin)
      -- 2. Local calls, phantom program metavariables, and local-context `let` programs
      if ← tryPolyLocalCall goal target prog recSolve then return
      if body.getAppFn.isMVar then
        if let some inh ← synthInstance? (← mkAppM ``Inhabited #[outTy]) then
          if ← tryMeta do
              let defVal ← mkAppOptM ``default #[outTy, inh]
              let prf ← mkAppOptM ``ComputableInPolyTime.const #[dom, outTy, encIn, encOut, defVal]
              unless ← isDefEq (← inferType prf) target do throwError ""
              goal.assign prf
          then return
      if let .fvar fv := body.getAppFn then
        if let some decl := (← getLCtx).find? fv then
          if decl.isLet then
            let expanded ← zetaDeltaFVars target #[fv]
            if expanded != target then
              if ← tryMeta (do recCont (← goal.replaceTargetDefEq expanded)) then return
      -- 3. Identity & constant leaves
      if isId then
        if ← tryPolyTimeIdentity goal encIn encOut (tryRuleOn recSolve goal) recSolve then return
      if isConst then
        if ← tryConstLeaf goal outTy encOut recSolve then return
      let isFVarHead := body.getAppFn.isFVar
      let mut triedRules : NameSet := {}
      -- 4. Registered `@[program_certificate]` rules
      unless isFVarHead do
        let (certOk, tried') ← tryProgramCertificates goal recSolve triedRules
        if certOk then return
        triedRules := tried'
      -- 5. Projections, 6. Conditionals, 7. Loops, 8. Raw encoding readout
      if ← tryProjResolution goal target dom outTy encIn encOut body xFVar? recSolve then return
      if body.isAppOfArity ``ite 5 then
        if ← tryIteStep goal iteIsBoolEq iteCondHasMVar recSolve then return
      if body.isAppOf ``List.foldl then
        if ← tryFoldl goal body xFVar? recSolve then return
      if body.isAppOf ``Nat.iterate then
        if ← tryIterate goal body xFVar? recSolve then return
      if ← tryEncodingReadout goal target dom prog encIn encOut body recSolve recCont then
        return
      -- 9. Primitive heads, 10. `@[fun_prop]` / `[aesop apply]` / head projection reduction
      unless isFVarHead do
        let triedRef ← IO.mkRef triedRules
        let tryTracked (r : Name) (eager : Array Name) : MetaM Bool := do
          let seen ← triedRef.get
          if seen.contains r && eager != #[`hright] then return false
          let mut seen' := seen.insert r
          if let some twin := unprimedTwin? r then seen' := seen'.insert twin
          triedRef.set seen'
          tryRuleOn recSolve goal r eager
        if ← tryPolyTimePrimHead goal outTy encOut body xFVar? recSolve
            (fun r => tryTracked r #[]) (solveSubgoals recSolve)
            (tryRuleEager? := some tryTracked) (includeFlatMapToBits := false) then return
        triedRules ← triedRef.get
        let (fpOk, tried'') ← tryPolyFunPropHead goal recSolve triedRules allowFallback
        if fpOk then return
        triedRules := tried''
        if ← tryAesopApplyRules goal recSolve triedRules then return
        if ← tryReduceHeadStep goal target prog recCont then return
      -- 11. Finite-table application, 12. Encoding coercions, 13. Finite domain/subterm factoring
      if piApplyArgFinite then
        if ← tryPiApplyStep goal prog encOut body xFVar? recSolve then return
      let recNoConv (sg : MVarId) :=
        proveGoal hintRef? (depth - 1) false sg shareLets true allowFallback
      let hasNativeBitsHead := isCompoundSyntaxHead body ||
        body.isAppOf ``Prod.fst || body.isAppOf ``Prod.snd ||
        (match body with | .proj ``Prod _ _ => true | _ => false) ||
        #[``HAppend.hAppend, ``List.append, ``List.cons, ``List.take, ``List.drop,
          ``List.reverse, ``List.replicate].any body.isAppOf
      if ← tryPolyTimeCoercions goal target dom outTy encIn encOut (!noListConv) true recSolve
          (allowListToBits := !noListConv && !hasNativeBitsHead)
          (recNoConv? := some recNoConv) then
        return
      if (← synthInstance? (← mkAppM ``Finite #[dom])).isSome then
        if ← tryRuleOn recSolve goal ``ComputableInPolyTime.of_finite then return
      if ← tryPolyTimeFiniteFactor goal target dom prog recSolve (solveSubgoals recSolve) then
        return
      -- 14 & 15. Bounded leaf `fun_prop` and controlled normalization fallback
      if allowFallback then
        let recAfterNorm (sg : MVarId) :=
          proveGoal hintRef? (depth - 1) false sg shareLets false allowFallback
        let recAfterSimp (sg : MVarId) :=
          proveGoal hintRef? (depth - 1) false sg shareLets noListConv allowFallback
        if ← tryLeafAndNormFallback goal target body isFVarHead allowSimp
            recAfterNorm recAfterSimp then
          return
      if let some ref := hintRef? then
        let prev ← ref.get
        if prev.isNone || prev.any (fun (d, _) => depth < d) then
          ref.set (some (depth, (← ppExpr (← instantiateMVars target)).pretty))
      throwError "polytime: could not certify{indentExpr target}"

/-- Top-level `ComputableInPolyTime` entry point: verify the goal is a `ComputableInPolyTime`
statement (never discharging arbitrary `Prop` goals at top level), fold certified non-upstream
semireducible program definitions alongside primitive encodings during search, retry once without
program folding for completeness if folding took effect and search failed, and enforce the global
raw-tidy boundary on the resulting proof term. -/
def Internal.proveMainGoal (goal : MVarId)
    (hintRef? : Option (IO.Ref (Option (Nat × String))) := none) : TacticM Unit :=
  goal.withContext do
  let target := (← whnfR (← instantiateMVars (← goal.getType))).consumeMData
  unless target.isAppOfArity ``ComputableInPolyTime 5 do
    throwError "expected a polynomial-time goal"
  let rec isEncOrProp : Expr → Bool
    | .mdata _ b => isEncOrProp b
    | .forallE _ _ b _ => isEncOrProp b
    | e => e.isProp || Cslib.Tactic.returnsEncoding e
  let env ← getEnv
  let fnThms := (Mathlib.Meta.FunProp.functionTheoremsExt.getState env).theorems
  let mut localHeads : Std.HashSet Name := {}
  let mut candidates : Std.HashSet Name := {}
  let addNonUpstream (e : Expr) (acc : Std.HashSet Name) : Std.HashSet Name :=
    e.foldConsts acc fun n s => if isUpstreamConst env n then s else s.insert n
  candidates := addNonUpstream target candidates
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let dty := (← whnfR (← instantiateMVars decl.type).consumeMData).consumeMData
    if dty.isAppOfArity ``ComputableInPolyTime 5 then
      candidates := addNonUpstream dty candidates
      if let some h ← lambdaBoundedTelescope (← unwrapProgram dty.getAppArgs[2]!) 1 fun _ b =>
          pure b.consumeMData.getAppFn.constName? then
        localHeads := localHeads.insert h
  let mut expandedCands := candidates
  for n in candidates do
    if (← getReducibilityStatus n) == .reducible then
      if let some (.defnInfo info) := env.find? n then
        expandedCands := addNonUpstream info.value expandedCands
  let mut blocked : Array Name := #[]
  for n in expandedCands do
    if n == ``ComputableInPolyTime then continue
    let some (.defnInfo info) := env.find? n | continue
    if (← getReducibilityStatus n) != .semireducible then continue
    if isEncOrProp info.type then
      if Cslib.Tactic.returnsEncoding info.type && isOpaqueEncDef info then
        blocked := blocked.push n
      continue
    if localHeads.contains n || !((fnThms.getD n {}).getD ``ComputableInPolyTime #[]).isEmpty then
      blocked := blocked.push n
  let preMVars ← collectGoalMVars goal
  let validateProof : MetaM Unit := do
    if ← hasFreshUnassignedMVars preMVars (mkMVar goal) then
      if let some ref := hintRef? then ref.set none
      throwError "polytime: proof contains fresh unassigned metavariables"
    if ← proofUsesGlobalRawTidy (mkMVar goal) then
      if let some ref := hintRef? then ref.set none
      throwError "polytime: proof referenced global raw tidy calculus"
  let saved ← saveState
  try
    Cslib.Tactic.withEncodingGuard (extraBlocked := blocked) do
      proveGoal hintRef? 64 true goal
    validateProof
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    saved.restore
    if !blocked.isEmpty then
      if let some ref := hintRef? then ref.set none
      try
        Cslib.Tactic.withEncodingGuard do
          proveGoal hintRef? 64 true goal
        validateProof
      catch ex2 =>
        if ex2.isInterrupt || ex2.isRuntime then throw ex2
        saved.restore
        throw ex2
    else
      throw ex

end Cslib.Tactic.PolyTime

end

public section

namespace Cslib.Tactic.PolyTime

open Turing.MultiTapeTM

attribute [program_certificate hlist]
  ComputableInPolyTime.anyWithInput ComputableInPolyTime.allWithInput
  ComputableInPolyTime.findWithInput
  ComputableInPolyTime.filterWithInput
  ComputableInPolyTime.mapWithInput ComputableInPolyTime.flatMapWithInput
  ComputableInPolyTime.countPWithInput
  ComputableInPolyTime.bitsGetElem?
  ComputableInPolyTime.mapToBitsWithInput
  ComputableInPolyTime.bitsFoldlWithInput
attribute [program_certificate] ComputableInPolyTime.bitsStrictMajorityWithInput

attribute [program_certificate hvalue]
  ComputableInPolyTime.optionElimWithInput
  ComputableInPolyTime.optionGetDWithInput
  ComputableInPolyTime.optionMapWithInput

attribute [program_certificate hvalues] ComputableInPolyTime.pi_update'
attribute [program_certificate]
  ComputableInPolyTime.bitsReverseWithInput ComputableInPolyTime.listReverseWithInput

attribute [program_certificate hcompute hbound]
  ComputableInPolyTime.foldlWithInput_of_bounded_growth
attribute [program_certificate hbound]
  ComputableInPolyTime.iterateWithInput_of_bounded_growth

namespace Internal

/-- Convert a unary natural certificate into a binary `encNat` certificate via `unary_to_binary`. -/
theorem plain_unary_to_binary {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime f encIn encNat :=
  ComputableInPolyTime.unary_to_binary.comp hf

/-- Unary lookup on a framed list, registered in `certificateExt` without adding a duplicate
`fun_prop` rule (`fun_prop` already has polymorphic `ComputableInPolyTime.getElem?` and
`bitsGetElem?`), so search resolves `hlist` (and therefore `encA`) before certifying option
eliminators without shadowing `bitsGetElem?` in `fun_prop`. -/
theorem plain_getElem?_list {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {list : γ → List α} {index : γ → ℕ}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hindex : ComputableInPolyTime index encIn encUnary) :
    ComputableInPolyTime (fun x => (list x)[index x]?) encIn (encSilentOption encA) :=
  ComputableInPolyTime.getElem? hlist hindex

open Lean Meta Elab Command in
local elab "register_plain_getElem?_list" : command => do
  let key ← liftTermElabM do
    forallTelescope (← getConstInfo ``plain_getElem?_list).type fun _ conclusion =>
      Cslib.Tactic.efficiencyKey conclusion
  Cslib.Tactic.certificateExt.add (key, ``plain_getElem?_list, #[`hlist]) .global

register_plain_getElem?_list

end Internal

/-- Prove a polynomial-time certificate via syntax-directed lowering.

`polytime [f, g]` first unfolds the definitions `f` and `g` in the goal. Before searching, every
form also replaces local encoding `let`s (`let E := encProd encUnary encBits`) by their values
and adds the certificates stored in fields of local structures, such as `S.encrypt_ppt` for a
scheme `S` or `h.guess` for an admissibility hypothesis `h`, as local facts. -/
syntax (name := polytimeTactic) "polytime" (" [" ident,* "]")? : tactic

open Lean Meta Elab Tactic in
/-- Elaborate `polytime`: prepare the goal without eager `let`-inlining, run syntax-directed
lowering under the encoding guard and raw-tidy boundary, and resolve dropped local-context or
encoding metavariables. -/
@[tactic polytimeTactic] meta def evalPolytime : Tactic := fun stx => do
  let hints := match stx with
    | `(tactic| polytime [$hints,*]) => hints.getElems
    | _ => #[]
  withMainContext do prepareCertificateGoal hints (zetaReduceGoal := false)
  let goals ← getGoals
  let some main := goals.head? | return
  let rest := goals.tail!
  let lctxMVars ← main.withContext do
    let mut mvs : Array MVarId := #[]
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        mvs := mvs ++ (← getMVarsNoDelayed decl.type)
        if let some val := decl.value? then
          mvs := mvs ++ (← getMVarsNoDelayed val)
    return mvs
  let hintRef ← IO.mkRef (none : Option (Nat × String))
  try
    Internal.proveMainGoal main (some hintRef)
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    if let some (_, hint) ← hintRef.get then
      throwError "polytime could not certify a subterm:\n  {hint}"
    else
      throw ex
  let openRest ← rest.filterM fun g => return !(← g.isAssignedOrDelayedAssigned)
  let mut restMVars : Std.HashSet MVarId := {}
  for g in openRest do
    restMVars := restMVars.insert g
    for dep in ← g.getMVarDependencies do
      restMVars := restMVars.insert dep
  let targetMVars ← main.withContext do getMVarsNoDelayed (← main.getType)
  for mv in lctxMVars ++ targetMVars do
    if !(← mv.isAssignedOrDelayedAssigned) && !(← mv.isReadOnlyOrSyntheticOpaque) &&
        !restMVars.contains mv then
      discard <| tryResolveDroppedMVar mv restMVars
  setGoals openRest

end Cslib.Tactic.PolyTime
