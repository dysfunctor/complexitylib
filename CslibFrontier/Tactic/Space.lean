/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
public meta import CslibFrontier.Tactic.CertificatePreparation
public meta import CslibFrontier.Tactic.FailureNote
public meta import Lean.Elab.Tactic

/-!
# Composing explicit workspace certificates

`space` proves a `ComputableInSpaceWithOutput` goal by the existing budget-preserving `fun_prop`
rules.
`space [f, g]` first unfolds `f` and then `g` in the goal, as `unfold f g` and `polytime [f, g]`
do: every occurrence in the goal is unfolded before the search, and a name that does not occur
at its turn is an error. Every form then runs the preparation shared with `polytime`, `ppt`,
`logspace` and `degree` (`Cslib.Tactic.prepareCertificateGoal`): it inlines literal `let`s in the
goal and local encoding `let`s, and adds the certificates stored in local structures as local facts.
The discharger handles reflexive bounds and sums of terms covered by the given budget. Supply
other size inequalities and iteration invariants explicitly.

A local certificate is also reused when its function is not a routine applied to the argument,
for example `h : ComputableInSpaceWithOutput (fun p => edge p.2 p.1.1) …` or the bit of the input at
a
computed position. When the first search fails, `space` abstracts certified expressions occurring
in the goal function (never the identity or expressions appearing in the budget), and searches
again with the same budget. For goals whose budget is linear in the encoded input, `space` also
splits `encSum` and paired `encSilentOption` inputs and body-level `ite`, `Option.elim`, and
`Option.casesOn` (unfolding auxiliary matchers) up to depth 5.

This tactic does not assert logarithmic space in the original input: the goal specifies the
encoding and budget. In particular, a Savitch callback is linear-space in the stored state,
while a separate invariant bounds that state's length by a quadratic logarithm.

During the search, `space` does not unfold a primitive encoding, a definition whose body is an
embedding `⟨fun a => …, _⟩` into `List Bool` such as `encProd`, `encList` or `encFinEnum`.
Definitions that merely name an encoding, such as `encTuple := encProd …` or
`encLab := encFinEnum Label`, still unfold. Two different primitive encodings are therefore never
unified by unfolding both: without this, matching `encProd ?e₁ ?e₂` against `encFinEnum (A × B)`
evaluates the enumeration of `A × B` until `maximum recursion depth`, and nested pair encodings
fail exponentially slowly. Nor does it unfold `decide`, which would evaluate the decision
procedure of a condition that a rule does not match. Side conditions are first tried with
reducible unfolding and then with default unfolding while keeping primitive encodings folded (and
skipping comparisons between a word length and an arithmetic expression), so comparing an encoded
input's length against a named budget never evaluates the encodings.

Conditions built from `∧`, `∨` and `≤`, and equalities through the canonical finite encoding
(`budget_decideAnd`, `budget_decideOr`, `budget_natLe`, `budget_decideEq_encFinite`), are tried
only when a first search without them fails: registered globally, each would be tried, and fail,
on every decidable condition. A certificate that needs them pays for the failed first search,
which on a long condition chain can cost several times a hand-written proof.

## Main definitions

* `space`: compose certificates within the goal's explicit workspace budget.
-/

public meta section

open Lean Meta Elab Tactic Turing.MultiTapeTM

/-- Whether `e`, the value of a budget at a point, is visibly arithmetic: a sum, a product, a
power, a logarithm or a numeral, after unfolding reducible definitions and local `let`s. -/
private def isArithmetic (e : Expr) : MetaM Bool := do
  let e ← withConfig (fun c => { c with zetaDelta := true }) (whnfR (← instantiateMVars e))
  return e.isAppOf ``HAdd.hAdd || e.isAppOf ``HMul.hMul || e.isAppOf ``HPow.hPow ||
    e.isAppOf ``Nat.log2 || e.isAppOf ``OfNat.ofNat || e.isRawNatLit

/-- Whether `e` is visibly the length of a word. -/
private def isLength (e : Expr) : MetaM Bool := do
  return (← whnfR (← instantiateMVars e)).isAppOf ``List.length

/-- Whether one of `x` and `y` is visibly a length and the other visibly arithmetic. Comparing
them with the usual unfolding can spend the heartbeat budget evaluating the encoded word. -/
private def clash (x y : Expr) : MetaM Bool := do
  return ((← isLength x) && (← isArithmetic y)) || ((← isArithmetic x) && (← isLength y))

/-- The two sides of a bound `u ≼ v`, applied to `a`. -/
private def bigOSides? (type a : Expr) : MetaM (Option (Expr × Expr)) := do
  let type ← whnfR (← instantiateMVars type)
  unless type.isAppOfArity ``Turing.MultiTapeTM.BigOLe 3 do return none
  return some ((mkApp (type.getArg! 1) a).headBeta, (mkApp (type.getArg! 2) a).headBeta)

/-- Typed view of a `ComputableInSpaceWithOutput f encIn encOut S` statement, confining positional
argument
extraction to one place. -/
private structure SpaceGoal where
  /-- Head application (`ComputableInSpaceWithOutput` with universe levels). -/
  fn : Expr
  /-- Full argument array (length 6). -/
  args : Array Expr
  /-- The function being certified. -/
  func : Expr
  /-- The input encoding `α ↪ List Bool`. -/
  encIn : Expr
  /-- The output encoding `β ↪ List Bool`. -/
  encOut : Expr
  /-- The workspace budget `S : α → ℕ`. -/
  budget : Expr

/-- Rebuild a `ComputableInSpaceWithOutput` goal with a replacement function `g`. -/
private def SpaceGoal.withFunc (sg : SpaceGoal) (g : Expr) : Expr :=
  mkAppN sg.fn (sg.args.set! 2 g)

/-- Parse a fully applied `ComputableInSpaceWithOutput` expression into its named fields. -/
private def parseSpaceGoal? (target : Expr) : Option SpaceGoal := do
  let target := target.consumeMData
  guard (target.isAppOfArity ``Turing.MultiTapeTM.ComputableInSpaceWithOutput 6)
  let args := target.getAppArgs
  return {
    fn := target.getAppFn
    args
    func := args[2]!
    encIn := args[3]!
    encOut := args[4]!
    budget := args[5]!
  }

/-- Try closing a `BigOLe` side-condition goal by reflexivity or a local hypothesis under default
unfolding while keeping primitive encodings folded and skipping comparisons between a word length
and an arithmetic expression. -/
private def tryDischargeWithGuard (goal : MVarId) : MetaM Bool :=
  goal.withContext do
    let s' ← saveState
    let target ← goal.getType
    let some α := (← whnfR (← instantiateMVars target)).getAppArgs[0]? |
      throwError "space_discharge: no side condition"
    withLocalDeclD `a α fun a => do
      let sides ← bigOSides? target a
      let reflOk ← match sides with
        | some (u, v) => pure !(← clash u v)
        | none => pure true
      if reflOk then
        try
          let type ← whnfR (← instantiateMVars target)
          goal.assignIfDefEq (← mkAppOptM ``Turing.MultiTapeTM.BigOLe.refl
            #[none, type.getAppArgs[1]?])
          return true
        catch _ => s'.restore
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let ok ← match sides, ← bigOSides? decl.type a with
          | some (u, v), some (u', v') => pure !((← clash u u') || (← clash v v'))
          | _, _ => pure true
        if ok then
          try
            goal.assignIfDefEq decl.toExpr
            return true
          catch _ => s'.restore
      return false

/-- The side-condition discharger of `space`: a hypothesis, a reflexive bound, or a bound of a
sum of terms by a sum that contains them. Internal to `space`.

The first attempts unfold reducible definitions only. A hypothesis or reflexivity is then tried
with default unfolding while keeping primitive encodings folded (and skipping comparisons between
a length and an arithmetic expression): a budget in context form, such as
`fun p => (encR p.1).length + S p.2`, or a non-reducible named budget is not structurally the
length of the encoded input, and deciding that by unfolding primitive encodings can blow up. -/
syntax (name := spaceDischarge) "space_discharge" : tactic

elab_rules : tactic
  | `(tactic| space_discharge) => do
    let cheap ← `(tactic| first
      | with_reducible assumption
      | with_reducible exact BigOLe.refl _
      | (refine BigOLe.of_le fun _ => ?_; (try dsimp only); omega))
    let s ← saveState
    try
      evalTactic cheap
    catch _ =>
      s.restore
      let done ← tryDischargeWithGuard (← getMainGoal)
      unless done do throwError "space_discharge: no hypothesis proves the side condition"
      replaceMainGoal []

/-- Rules that `space` adds as local hypotheses, which `fun_prop` tries after the registered rules,
when a first search without them fails. Registered, each would be tried, and fail, on every
decidable condition. -/
private def spaceFallbacks : Array Name := #[
  ``ComputableInSpaceWithOutput.budget_decideEq_encFinite,
    ``ComputableInSpaceWithOutput.budget_decideAnd,
  ``ComputableInSpaceWithOutput.budget_decideOr, ``ComputableInSpaceWithOutput.budget_natLe]

/-- Replace in `e` every instance `body[x := v]` of the body of the function `f`, for a bound
variable `v` in scope, by the application `f v`. -/
private partial def foldInstances (f body : Expr) (e : Expr) (depth : Nat) : Expr :=
  match (List.range depth).find? fun j => e == body.instantiate1 (.bvar j) with
  | some j => mkApp f (.bvar j)
  | none =>
    match e with
    | .app a b => .app (foldInstances f body a depth) (foldInstances f body b depth)
    | .lam n t b bi =>
      .lam n (foldInstances f body t depth) (foldInstances f body b (depth + 1)) bi
    | .forallE n t b bi =>
      .forallE n (foldInstances f body t depth) (foldInstances f body b (depth + 1)) bi
    | .letE n t v b nd =>
      .letE n (foldInstances f body t depth) (foldInstances f body v depth)
        (foldInstances f body b (depth + 1)) nd
    | .mdata d b => .mdata d (foldInstances f body b depth)
    | .proj n i b => .proj n i (foldInstances f body b depth)
    | e => e

/-- A local certificate `h : ComputableInSpaceWithOutput (fun x => t) …` whose function is not the
identity
or a single constant applied to `x`, such as `fun p => edge p.2 p.1.1`. `fun_prop` uses a local
certificate of a variable only when the variable is applied to the argument. -/
private def compositeCertificate? (decl : LocalDecl) : MetaM (Option Expr) := do
  if decl.isImplementationDetail || decl.isLet then return none
  let some sg := parseSpaceGoal? (← instantiateMVars decl.type) | return none
  let .lam _ _ body _ := sg.func | return none
  unless body.hasLooseBVars do return none
  if body == .bvar 0 then return none
  if body.isApp && body.appArg! == .bvar 0 && !body.appFn!.hasLooseBVars then return none
  return some sg.func

/-- Beta-reduce the functions of the local certificates and reduce projections of tuples in
them, so that a certificate obtained by substitution states the expression it certifies. -/
private def normalizeCertificates : TacticM Unit := withMainContext do
  let ctx ← Simp.mkContext (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  for decl in ← getLCtx do
    if decl.isImplementationDetail || decl.isLet then continue
    let some sg := parseSpaceGoal? (← instantiateMVars decl.type) | continue
    unless sg.func.isLambda do continue
    let (f', _) ← Meta.dsimp sg.func ctx
    if f' != sg.func then
      try
        liftMetaTactic1 fun goal =>
          goal.replaceLocalDeclDefEq decl.fvarId (sg.withFunc f')
      catch _ => pure ()

/-- Rewrite the function `g` of a goal `ComputableInSpaceWithOutput g encIn encOut S`, and nothing
else:
the budget `S` has to stay the budget of the local certificates. -/
private def rewriteFunction (k : Expr → MetaM Expr) : TacticM Unit :=
  liftMetaTactic1 fun goal => do
    let some sg := parseSpaceGoal? (← instantiateMVars (← goal.getType)) | return some goal
    let g' ← k sg.func
    if g' == sg.func then return some goal
    return some (← goal.replaceTargetDefEq (sg.withFunc g'))

/-- Abstract certified expressions in the goal's function so that `fun_prop` can use their
certificates. Only abstracts certificates that occur in the goal's function and not in its budget,
skipping any whose generalization is not type-correct. Run after `normalizeCertificates`. -/
private def abstractCertificates : TacticM Unit := do
  let mut skipped : Array Expr := #[]
  repeat
    let goal ← getMainGoal
    let found ← goal.withContext do
      let some sg := parseSpaceGoal? (← instantiateMVars (← goal.getType)) | return none
      let mut best : Option Expr := none
      for decl in ← getLCtx do
        let some f ← compositeCertificate? decl | continue
        if skipped.contains f then continue
        let .lam _ _ body _ := f | continue
        -- Never abstract an expression appearing in the budget or absent from the goal function.
        if (sg.budget.find? (· == f)).isSome then continue
        if foldInstances f body sg.func 0 == sg.func then continue
        if best.all (·.sizeWithoutSharing < f.sizeWithoutSharing) then best := some f
      return best
    let some f := found | break
    let .lam _ _ body _ := f | break
    let s ← saveState
    try
      rewriteFunction fun g => pure (foldInstances f body g 0)
      let goal ← getMainGoal
      let hyps ← goal.withContext do
        (← getLCtx).foldlM (init := #[]) fun acc decl => do
          if !decl.isImplementationDetail && !decl.isLet &&
              ((← instantiateMVars decl.type).find? (· == f)).isSome then
            return acc.push decl.fvarId
          return acc
      if hyps.isEmpty then
        s.restore
        skipped := skipped.push f
        continue
      let (_, _, goal) ← goal.generalizeHyp #[{ expr := f, xName? := some `certified }] hyps
      replaceMainGoal [goal]
    catch _ =>
      s.restore
      skipped := skipped.push f

/-- Whether `S` is definitionally the linear budget `fun x => (encIn x).length`, probed inside a
fresh metavariable context so outer metavariables are never mutated. -/
private def isLinearBudget (encIn S : Expr) : MetaM Bool := withNewMCtxDepth do
  let encIn ← instantiateMVars encIn
  let S ← instantiateMVars S
  let encTy ← whnfR (← inferType encIn)
  unless encTy.isAppOfArity ``Function.Embedding 2 do return false
  let α := encTy.getAppArgs[0]!
  let linS ← withLocalDeclD `x α fun x => do
    let word ← mkAppM ``DFunLike.coe #[encIn, x]
    mkLambdaFVars #[x] (← mkAppM ``List.length #[word])
  isDefEq S linS

/-- Run `fun_prop` with certificate normalization, abstraction, and fallback rules on the current
goal. -/
private def spaceCore : TacticM Unit := withMainContext do
  let funProp ← `(tactic| fun_prop (config := { maxSteps := 256 }) (disch := space_discharge))
  let s ← saveState
  try
    evalTactic funProp
  catch _ =>
    s.restore
    normalizeCertificates
    let composite ← withMainContext do
      (← getLCtx).anyM fun decl => return (← compositeCertificate? decl).isSome
    if composite then
      abstractCertificates
      let s' ← saveState
      try
        evalTactic funProp
        return
      catch _ => s'.restore
    for n in spaceFallbacks do
      evalTactic (← `(tactic| have := @$(mkCIdent n)))
    evalTactic funProp

/-- Unfold a projection on a structure literal or an auxiliary matcher (`match_1`, etc.) at the
head of the goal's function so case-analysis dispatch sees `Sum.casesOn` / `Option.casesOn`. -/
private def normalizeGoalHead (goal : MVarId) : MetaM MVarId := goal.withContext do
  let some sg := parseSpaceGoal? (← instantiateMVars (← goal.getType)) | return goal
  let g0 := sg.func
  let mut g ← if g0.isLambda then pure g0 else whnfR g0
  for _ in [:4] do
    let gNext ← match g with
      | .lam n dom body _ =>
        withLocalDeclD n dom fun x => do
          let b0 := body.instantiate1 x
          if b0.getAppFn.constName? matches some ``ite | some ``Option.elim |
              some ``Option.casesOn | some ``Sum.elim | some ``Sum.casesOn then
            return ← mkLambdaFVars #[x] b0
          let b ← whnfR b0
          if (← Meta.matchMatcherApp? b).isSome then
            if let some headName := b.getAppFn.constName? then
              let b' ← Core.betaReduce (← Meta.deltaExpand b (· == headName))
              return ← mkLambdaFVars #[x] b'
          return ← mkLambdaFVars #[x] b
      | _ => pure g
    if gNext == g then break
    g := gNext
  if g == g0 then return goal
  goal.replaceTargetDefEq (sg.withFunc g)

/-- Branching rules applicable to a linear-space input encoding (`encSum` bare/paired or
`encSilentOption` in the second pair component). -/
private def inputEncodingBranchRules (goal : MVarId) (encIn : Expr) : MetaM (Array Name) :=
  goal.withContext do
    let e ← whnf (← instantiateMVars encIn)
    if e.isAppOf ``Turing.MultiTapeTM.encSum then
      return #[``ComputableInSpaceWithOutput.sumElim_of_branches]
    if e.isAppOf ``Turing.MultiTapeTM.encProd && e.getAppNumArgs >= 4 then
      let mut rs : Array Name := #[]
      let e1 ← whnf (← instantiateMVars e.getAppArgs[2]!)
      let e2 ← whnf (← instantiateMVars e.getAppArgs[3]!)
      if e1.isAppOf ``Turing.MultiTapeTM.encSum then
        rs := rs.push ``ComputableInSpaceWithOutput.sumElimFst_of_branches
      if e2.isAppOf ``Turing.MultiTapeTM.encSum then
        rs := rs.push ``ComputableInSpaceWithOutput.sumElimSnd_of_branches
      else if e2.isAppOf ``Turing.MultiTapeTM.encSilentOption then
        rs := rs.push ``ComputableInSpaceWithOutput.optionElimSnd_of_branches
      return rs
    return #[]

/-- Simplify and solve each remaining branch subgoal with `solveSubgoal`. -/
private def finishBranches (solveSubgoal : TacticM Unit) (goals : List MVarId) : TacticM Unit := do
  for subgoal in goals do
    if ← subgoal.isAssigned then continue
    setGoals [subgoal]
    try evalTactic (← `(tactic| dsimp only [Sum.elim, Sum.map, Option.elim, Option.map]))
    catch _ => pure ()
    solveSubgoal
  setGoals []

/-- Try applying a branch-splitting rule and solving all resulting branches. -/
private def tryBranchRule (solveSubgoal : TacticM Unit) (rule : Name) : TacticM Bool := do
  let s ← saveState
  try
    Term.withoutErrToSorry <| withoutRecover do
      let goals ← (← getMainGoal).applyConst rule (cfg := { newGoals := .nonDependentOnly })
      finishBranches solveSubgoal goals
    return true
  catch _ =>
    s.restore
    return false

/-- Try applying an eliminator rule whose first premise is the scrutinee, requiring the scrutinee
to resolve its output encoding before discharging the remaining branch premises. -/
private def tryElimRule (solveSubgoal : TacticM Unit) (rule : Name) : TacticM Bool := do
  let s ← saveState
  try
    Term.withoutErrToSorry <| withoutRecover do
      let goals ← (← getMainGoal).applyConst rule (cfg := { newGoals := .nonDependentOnly })
      match goals with
      | scrut :: rest =>
        let encOut? : Option Expr ← scrut.withContext do
          return (parseSpaceGoal? (← instantiateMVars (← scrut.getType))).map (·.encOut)
        setGoals [scrut]
        solveSubgoal
        let encResolved ← match encOut? with
          | some encOut => scrut.withContext do
            return !(← instantiateMVars encOut).hasExprMVar
          | none => pure true
        if encResolved then
          finishBranches solveSubgoal rest
        else
          throwError "unresolved output encoding metavariable"
      | [] => setGoals []
    return true
  catch _ =>
    s.restore
    return false

/-- Head constant of the lambda body of a `ComputableInSpaceWithOutput` goal, if any. -/
private def bodyHeadConst? (goal : MVarId) : MetaM (Option Name) := goal.withContext do
  let some sg := parseSpaceGoal? (← instantiateMVars (← goal.getType)) | return none
  let .lam _ _ body _ := sg.func | return none
  return body.getAppFn.constName?

/-- Bounded recursive solver: tries `spaceCore`, then splits linear-space `Sum`/`Option` input
encodings or body-level `ite`/`Option` eliminators up to `depth`. -/
private partial def spaceSolve (depth : Nat) : TacticM Unit := focus <| withMainContext do
  let s0 ← saveState
  try
    Term.withoutErrToSorry <| withoutRecover spaceCore
    return
  catch coreErr =>
    if depth == 0 then throw coreErr
    s0.restore
    let recurse := spaceSolve (depth - 1)
    let goal ← getMainGoal
    let encInAndLin : Option (Expr × Bool) ← goal.withContext do
      let some sg := parseSpaceGoal? (← instantiateMVars (← goal.getType)) | return none
      return some (sg.encIn, ← isLinearBudget sg.encIn sg.budget)
    let lin := (encInAndLin.map Prod.snd).getD false
    -- 1. Linear-space input-encoding dispatch (`encSum` bare/paired, `encSilentOption` snd).
    if let some (encIn, true) := encInAndLin then
      for r in ← inputEncodingBranchRules goal encIn do
        if ← tryBranchRule recurse r then return
    -- 2. Normalize goal head (projections, matchers), then split `ite`/`Option`.
    let goalBefore ← getMainGoal
    let goal' ← try normalizeGoalHead goalBefore catch _ => pure goalBefore
    if goal' != goalBefore then
      replaceMainGoal [goal']
      let sNorm ← saveState
      try
        Term.withoutErrToSorry <| withoutRecover spaceCore
        return
      catch _ => sNorm.restore
    match ← bodyHeadConst? (← getMainGoal) with
    | some ``ite =>
      if ← tryElimRule recurse ``ComputableInSpaceWithOutput.budget_ite then return
    | some ``Option.elim =>
      if lin then if ← tryElimRule recurse ``ComputableInSpaceWithOutput.linear_optionElim then
        return
    | some ``Option.casesOn =>
      if lin then if ← tryElimRule recurse ``ComputableInSpaceWithOutput.linear_optionCasesOn then
        return
    | _ => pure ()
    s0.restore
    throw coreErr

/-- Compose explicit space certificates within the goal's budget.

`space [f, g]` first unfolds the definitions `f` and then `g` in the goal, as `unfold f g` does;
a name that does not occur at its turn is an error. Before searching, every form also inlines
literal `let`s in the goal, replaces local encoding `let`s by their values and adds the
certificates stored in fields of local structures as local facts, as `polytime` does. -/
syntax (name := spaceTac) "space" (" [" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| space $[[$defs,*]]?) => withMainContext do
    let target := Cslib.Tactic.stripLets (← instantiateMVars (← getMainTarget))
    unless target.isAppOf ``Turing.MultiTapeTM.ComputableInSpaceWithOutput do
      throwError "space expects a ComputableInSpaceWithOutput goal with an explicit budget"
    let defs := (defs.map (·.getElems)).getD #[]
    Cslib.Tactic.prepareCertificateGoal defs
    Cslib.Tactic.withFailureNote
      m!"space composes `@[fun_prop]` rules for `ComputableInSpaceWithOutput` \
        within the goal's budget. Supply a certificate for each local routine, unfold a program \
        definition with `space [f]`, and supply a nontrivial input-length allowance \
        `(fun a => (encIn a).length) ≼ S` as a hypothesis." do
      Cslib.Tactic.withEncodingGuard (extraBlocked := #[``Decidable.decide]) do
        focus <| spaceSolve 5

end
