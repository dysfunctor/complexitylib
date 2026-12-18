/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.Basic

/-!
# Local party output post-composition for MPC protocols

Generic local output mapping combinators `Steps.mapOutput` and `Protocol.mapOutput`, dual to
`Protocol.mapInput` in `CslibFrontier.Crypto.Protocols.MPC.Basic`: each party locally transforms
its own final output without altering messages, oracle queries, coin sampling, or party views.

This is original infrastructure, not a cited result.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Steps.mapOutput`: post-compose each party's `.done` output function
  in a `Steps` tree without changing messages or oracle queries.
* `Cslib.Crypto.Protocols.MPC.Protocol.mapOutput`: post-compose each party's output in a
  `Protocol` without changing coin sampling or communication.

## Main results

* `Cslib.Crypto.Protocols.MPC.Steps.outputAt_mapOutput`: extracting a party's output after
  `Steps.mapOutput` applies `post i` to the original output.
* `Cslib.Crypto.Protocols.MPC.Steps.run_mapOutput`,
  `Cslib.Crypto.Protocols.MPC.Steps.evalWith_mapOutput`: `Steps.mapOutput` leaves transcript
  execution unchanged.
* `Cslib.Crypto.Protocols.MPC.Protocol.evalWith_mapOutput`,
  `Cslib.Crypto.Protocols.MPC.Protocol.realJoint_mapOutput`: evaluating `Protocol.mapOutput` maps
  only the output tuple while preserving all party views.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

/-- Post-compose each party's final output map in `Steps` without changing messages or oracle
queries. -/
@[expose] def Steps.mapOutput {m : ℕ} {spec : MultiOracleSpec} {State Out Out' : Fin m → Type}
    (post : (i : Fin m) → Out i → Out' i) :
    ∀ {sc : Schedule m spec}, Steps State Out sc → Steps State Out' sc
  | [], .done out => .done fun i st => post i (out i st)
  | .message _ _ _ :: _, .message send rest => .message send (rest.mapOutput post)
  | .oracle _ _ :: _, .oracle query rest => .oracle query (rest.mapOutput post)

/-- Extracting party `i`'s output after `Steps.mapOutput post` applies `post i` to the original
output. -/
@[simp] theorem Steps.outputAt_mapOutput {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {State Out Out' : Fin m → Type} (post : (i : Fin m) → Out i → Out' i)
    (steps : Steps State Out sc) (i : Fin m) (st_i : State i) (recv_i : sc.Received i) :
    (steps.mapOutput post).outputAt i st_i recv_i = post i (steps.outputAt i st_i recv_i) :=
  match steps, recv_i with
  | .done _, () => rfl
  | .message _ next, (r_head, r_tail) => next.outputAt_mapOutput post i (st_i, r_head) r_tail
  | .oracle _ next, (r_head, r_tail) => next.outputAt_mapOutput post i (st_i, r_head) r_tail

/-- `Steps.mapOutput` leaves the interactive transcript computation `Steps.run` unchanged. -/
@[simp] theorem Steps.run_mapOutput {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {State Out Out' : Fin m → Type} (post : (i : Fin m) → Out i → Out' i)
    (steps : Steps State Out sc) (st : (i : Fin m) → State i) :
    (steps.mapOutput post).run st = steps.run st := by
  induction steps with
  | done _ => rfl
  | message _ _ ih | oracle _ _ ih => simp [Steps.mapOutput, Steps.run, ih]

/-- `Steps.mapOutput` leaves `Steps.evalWith` unchanged. -/
@[simp] theorem Steps.evalWith_mapOutput {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {State Out Out' : Fin m → Type} (post : (i : Fin m) → Out i → Out' i)
    (steps : Steps State Out sc) (W : MultiOracleWorld spec) (st : (i : Fin m) → State i) :
    (steps.mapOutput post).evalWith W st = steps.evalWith W st := by
  simp [Steps.evalWith]

/-- Post-compose an `m`-party protocol `proto` with local party output maps
`post : (i : Fin m) → Out i → Out' i`. -/
@[expose] def Protocol.mapOutput {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out Out' : Fin m → Type}
    (post : (i : Fin m) → Out i → Out' i)
    (proto : Protocol m spec sc In Coins Out) :
    Protocol m spec sc In Coins Out' where
  sampleCoins := proto.sampleCoins
  steps := proto.steps.mapOutput post

/-- Evaluating `proto.mapOutput post` maps each party's output via `post i` while preserving every
party's view. -/
theorem Protocol.evalWith_mapOutput {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out Out' : Fin m → Type}
    (post : (i : Fin m) → Out i → Out' i)
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (x : (i : Fin m) → In i) :
    (proto.mapOutput post).evalWith W x =
      (proto.evalWith W x).map fun res => (res.1, fun i => post i (res.2 i)) := by
  simp only [Protocol.evalWith_eq, Protocol.outputOfView, Protocol.mapOutput,
    Steps.evalWith_mapOutput, Steps.outputAt_mapOutput, PMF.map_bind, PMF.map_comp]
  rfl

/-- `Protocol.realJoint` of `proto.mapOutput post` maps each party's output via `post i` while
preserving the coalition's views. -/
theorem Protocol.realJoint_mapOutput {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out Out' : Fin m → Type}
    (post : (i : Fin m) → Out i → Out' i)
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec) (I : Finset (Fin m))
    (x : (i : Fin m) → In i) :
    (proto.mapOutput post).realJoint W I x =
      (proto.realJoint W I x).map fun res => (res.1, fun i => post i (res.2 i)) := by
  simp only [Protocol.realJoint, Protocol.evalWith_mapOutput, PMF.map_comp]
  rfl

end Cslib.Crypto.Protocols.MPC
