/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time guarded function-oracle substitution

A uniform oracle program can use a stateless handler that answers rejected requests locally.
The accepted handler may call the external oracle. Its oracle-PPT certificate supplies the
reply-length bound for open substitution.

## Main results

* `Cslib.Probability.IsOraclePPT.interpret_wordGuard`: strict oracle-PPT composition through a
  word guard.
* `Cslib.Probability.IsOraclePPTOn.simulate_guardedQueriesTo` permits a different finite
  alphabet for the outgoing requests and forwards accepted replies unchanged.
* `Cslib.Probability.IsOraclePPTOn.simulate_guardedQueries` keeps the original alphabet.
* `Cslib.Probability.renameQuery_ppt` preserves strict oracle PPT under channel relabeling.
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM

/-- Guarded stateless substitution preserves uniform oracle PPT. The accepted branch uses
its own oracle-PPT handler, and the rejected branch answers locally with the empty word. -/
theorem IsOraclePPT.interpret_wordGuard {External result : Type} [DecidableEq External]
    {output : result ↪ List Bool} {program : ℕ → List Bool → FunctionOracleComp Unit result}
    (hprogram : IsOraclePPT output program) {valid : ℕ → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun a : ℕ × List Bool => valid a.1 a.2)
      (encProd encUnary encBits) encBool)
    {call : ℕ × List Bool → FunctionOracleComp External (List Bool)}
    (hcall : IsOraclePPTOn (encProd encUnary encBits) encBits call)
    {handler : ℕ → Unit × List Bool → FunctionOracleComp External (List Bool)}
    (hdef : ∀ n req, handler n req = if valid n req.2 then call (n, req.2) else pure []) :
    IsOraclePPT output (fun n aux => OracleComp.interpret
      (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k)) (handler n))
      (program n aux)) := by
  let EIn := encProd (encProd encUnary encBits) (encProd encUnit encBits)
  have hinput : ComputableInPolyTime
      (fun c : (ℕ × List Bool) × (Unit × List Bool) => (c.1.1, c.2.2))
      EIn (encProd encUnary encBits) := by
    dsimp only [EIn]
    fun_prop
  have hhandler : IsOraclePPTOn EIn encBits
      (fun c : (ℕ × List Bool) × (Unit × List Bool) => handler c.1.1 c.2) := by
    have : Finite External := hcall.finite_operations
    simp only [hdef]
    exact IsOraclePPTOn.cond (hvalid.comp hinput) (hcall.preprocess hinput) (by fun_prop)
  exact (hprogram.interpret_preprocess_open (operationEncoding := encUnit)
    (handler := fun caller => handler caller.1) (prepare := id) .id' hhandler).isOraclePPT

/-- Filtering requests and translating them to another finite alphabet preserves strict
oracle PPT when both word operations take polynomial time.
The wrapper forwards the full accepted reply. Its realizing machine needs only the prefix that
the original machine can inspect within its clock. -/
theorem IsOraclePPTOn.simulate_guardedQueriesTo {Operation External α β : Type}
    [DecidableEq Operation] [DecidableEq External] [Finite External]
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {operationEncoding : Operation ↪ List Bool} {externalEncoding : External ↪ List Bool}
    {program : α → FunctionOracleComp Operation β} (hprogram : IsOraclePPTOn input output program)
    {valid : α × (Operation × List Bool) → Bool}
    {encode : α × (Operation × List Bool) → External × List Bool}
    (hvalid : ComputableInPolyTime valid (encProd input (encProd operationEncoding encBits))
      encBool)
    (hencode : ComputableInPolyTime encode (encProd input (encProd operationEncoding encBits))
      (encProd externalEncoding encBits)) :
    IsOraclePPTOn input output (fun a => ProbOracleComp.simulate
      (fun req => if valid (a, req) then ProbOracleComp.query (encode (a, req)) else pure [])
      (program a)) := by
  have hfinite : Finite Operation := hprogram.finite_operations
  obtain ⟨k, Control, hfiniteC, machine, c, d, hrealize⟩ := hprogram.exists_halting_polyClock
  let _ := hfinite
  let _ := hfiniteC
  let requestEncoding := encProd operationEncoding encBits
  let fuel (a : α) : ℕ := c * ((input a).length + 1) ^ d
  let handler (a : α) (req : Operation × List Bool) : FunctionOracleComp External (List Bool) :=
    if valid (a, req) then ProbOracleComp.query (encode (a, req)) else pure []
  let capped (a : α) (req : Operation × List Bool) : FunctionOracleComp External (List Bool) :=
    if valid (a, req) then List.take (fuel a) <$> ProbOracleComp.query (encode (a, req))
    else pure []
  have hfuel : ComputableInPolyTime fuel input encUnary := by polytime [fuel]
  have hhandler : IsOraclePPTOn (encProd input requestEncoding) encBits
      (fun p => capped p.1 p.2) := by
    exact IsOraclePPTOn.cond hvalid
      (IsOraclePPTOn.query_take_with
        ((ComputableInPolyTime.fst externalEncoding encBits).comp hencode)
        ((ComputableInPolyTime.snd externalEncoding encBits).comp hencode)
        (hfuel.comp (ComputableInPolyTime.fst input requestEncoding))) (by fun_prop)
  have hsim := (IsOraclePPTOn.of_machine (input := input) machine c d).isOraclePPTOn_simulate
    (operationEncoding := operationEncoding) (handler := capped) (prepare := id)
    ComputableInPolyTime.id' hhandler
  refine IsOraclePPTOn.iff_encoded.mpr (hsim.congr fun a State oracle s => ?_)
  change ProbOracleComp.runWith oracle
    (ProbOracleComp.simulate (capped a) (machine.runOracle (fuel a) (input a))) s =
    ProbOracleComp.runWith oracle (output <$> ProbOracleComp.simulate (handler a) (program a)) s
  have hstep : ProbOracleComp.simulate (capped a) (machine.runOracle (fuel a) (input a)) =
      ProbOracleComp.simulate (handler a) (machine.runOracle (fuel a) (input a)) := by
    conv_rhs => rw [machine.runOracle_eq_simulate_take (fuel a) (input a)]
    rw [ProbOracleComp.simulate_simulate]
    congr 1
    funext req
    by_cases h : valid (a, req) <;> simp [capped, handler, h]
  rw [hstep, ProbOracleComp.runWith_simulate, ← (hrealize a State _ s).1,
    ← ProbOracleComp.runWith_map, ← ProbOracleComp.runWith_simulate, ProbOracleComp.simulate_map]

/-- Polynomial-time filtering and rewriting of individual requests preserves strict oracle PPT.
The wrapper forwards the full accepted reply. Its realizing machine needs only the prefix that
the original machine can inspect within its clock. -/
theorem IsOraclePPTOn.simulate_guardedQueries {Operation α β : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {operationEncoding : Operation ↪ List Bool}
    {program : α → FunctionOracleComp Operation β} (hprogram : IsOraclePPTOn input output program)
    {valid : α × (Operation × List Bool) → Bool}
    {encode : α × (Operation × List Bool) → Operation × List Bool}
    (hvalid : ComputableInPolyTime valid (encProd input (encProd operationEncoding encBits))
      encBool)
    (hencode : ComputableInPolyTime encode (encProd input (encProd operationEncoding encBits))
      (encProd operationEncoding encBits)) :
    IsOraclePPTOn input output (fun a => ProbOracleComp.simulate
      (fun req => if valid (a, req) then ProbOracleComp.query (encode (a, req)) else pure [])
      (program a)) := by
  let _ := hprogram.finite_operations
  exact hprogram.simulate_guardedQueriesTo hvalid hencode

/-- Change the operation of a word request and forward the payload and reply unchanged. -/
@[expose] noncomputable def renameQuery {Op Op' : Type} (f : Op → Op') (q : Op × List Bool) :
    FunctionOracleComp Op' (List Bool) :=
  ProbOracleComp.query (f q.1, q.2)

/-- Channel relabeling is strict oracle PPT. The original clock bounds inspected reply prefixes. -/
theorem renameQuery_ppt {Op Op' α β : Type} [DecidableEq Op] [DecidableEq Op'] [Finite Op']
    {input : α ↪ List Bool} {output : β ↪ List Bool} {prog : α → FunctionOracleComp Op β}
    (h : IsOraclePPTOn input output prog) (f : Op → Op') :
    IsOraclePPTOn input output (fun a => ProbOracleComp.simulate (renameQuery f) (prog a)) := by
  let _ := h.finite_operations
  have hf : ComputableInPolyTime f (encFinite Op) (encFinite Op') := .of_finite _
  exact h.simulate_guardedQueriesTo (valid := fun _ => true)
    (operationEncoding := encFinite Op) (externalEncoding := encFinite Op')
    (encode := fun x => (f x.2.1, x.2.2)) (.const true)
    (by polytime)

end Cslib.Probability
