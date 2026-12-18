/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerNative
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.CallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.CallBounds
import CslibFrontier.Computability.TreeEval.Ary.IterativeCorrect
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Same-input subroutines for the uniform raw evaluator

The raw controller keeps its context and runtime parameter header while a node or gate-vector
subroutine runs on the same original input. Requests contain only context, parameters, path,
point and chunk information. Initializing the subroutine and extracting its returned reply are
explicitly charged native computations. No input word, tree or truth table is copied into a
request.

The `initial` argument is a fixed query-machine template state. The simulation theorems start
from arbitrary states with `runFrom`; computing an input-dependent initial state is a separate
operation and is not supplied by fixing that argument.

## Main results

* `machine_query_inSpace` through `machine_finish_inSpace`: all five native components.
* `exists_runFrom_root`: execution from actual requested node/gate subroutines.
* `exists_runFrom_root_bounded`: correctness and a bound at every physical clock, including
  all supplier execution states.
-/

public section

namespace Cslib.TreeEval.Ary.Packed.RawController.Query

open Turing MultiTapeTM ComputableInSpaceWithOutput

/-- Reader and packing context, with one runtime raw configuration. -/
structure Context (γ : Type) where
  /-- The reader and packing context. -/
  reader : γ
  /-- The runtime modulus, fan-in and register width. -/
  params : Params
  /-- The raw controller state. -/
  state : State
  deriving @[expose] DecidableEq

/-- The raw controller's request at the context's runtime parameters and state. -/
abbrev Context.need {γ : Type} (q : Context γ) : Option Need :=
  RawController.need q.params.modulus q.params.fanIn q.params.width q.state

/-- Context and parameters accompany one concrete node or gate request. -/
structure RequestArgs (γ : Type) where
  /-- The reader and packing context. -/
  reader : γ
  /-- The runtime modulus, fan-in and register width. -/
  params : Params
  /-- The external node or gate-extension request. -/
  need : Need
  deriving @[expose] DecidableEq

variable {γ τ : Type}

/-- Encode the reader context beside the runtime parameters and raw controller state,
framing `reader` and `params`. -/
enc_structure encContext (encG : γ ↪ List Bool) : Context γ where
  reader : encG, params : encParams, state : encState

/-- Encode a concrete reader request without the suspended register bank, framing `reader`
and `params`. -/
enc_structure encRequestArgs (encG : γ ↪ List Bool) : RequestArgs γ where
  reader : encG, params : encParams, need : encNeed

/-- Apply a returned node or gate-vector reply, retaining context and parameters. -/
@[expose] def advance (q : Context γ) (reply : Reply) : Context γ :=
  ⟨q.reader, q.params,
    step q.params.modulus q.params.fanIn q.params.width reply q.state⟩

/-- Halt at a completed return or reject malformed bank storage. -/
@[expose] def halted (q : Context γ) : Bool :=
  !validBank q.params.modulus q.params.fanIn q.params.width q.state.bank ||
    (q.state.mode.isNone && q.state.stack.isEmpty)

/-- Ordinary steps consume no input bit; required external data is obtained by subroutine calls. -/
@[expose] def caller (initial : Context γ) : QueryMachine (Context γ) where
  init := initial
  query _ := 0
  next p := advance p.1 ⟨0, []⟩
  emit _ := []
  halted := halted
  finish _ := []

/-- Construct a callee state only when the raw controller actually requests external data. -/
@[expose] def request (start : RequestArgs γ → τ) (q : Context γ) : Option τ :=
  q.need.map fun req => start ⟨q.reader, q.params, req⟩

/-- The reply is read from the callee's final state, with no stored output stream. -/
@[expose] def resume (answer : τ → Reply) (q : Context γ) (t : τ) : Context γ :=
  advance q (answer t)

/-- The actual raw evaluator caller and its original-input node/gate subroutine. -/
@[expose] def machine (initial : Context γ) (N : QueryMachine τ) (start : RequestArgs γ → τ)
    (answer : τ → Reply) : QueryMachine (Context γ ⊕ (Context γ × τ)) :=
  (caller initial).withCalls N (request start) (resume answer)

/-- Encode an active caller or a suspended caller paired with its callee state. -/
abbrev encMachineState (encG : γ ↪ List Bool) (encT : τ ↪ List Bool) :
    Context γ ⊕ (Context γ × τ) ↪ List Bool :=
  encSum (encContext encG) (encProd (encContext encG) encT)

/-- A non-requesting raw transition is independent of the default reply supplied to it. -/
theorem step_reply_independent {p d r : ℕ} (q : State) (hneed : need p d r q = none)
    (a b : Reply) : step p d r a q = step p d r b q := by
  by_cases hv : validBank p d r q.bank = true
  · simp only [need, hv, ↓reduceIte] at hneed
    rcases q with ⟨bank, st, mode⟩
    cases mode with
    | some ct => simp [needCore] at hneed
    | none =>
      cases st with
      | nil => rfl
      | cons fr st =>
        rcases fr with ⟨round, child, undo, coeff, target⟩
        cases undo with
        | true => simp [step, hv, stepCore]
        | false =>
          by_cases hj : child + 1 < d
          · simp [step, hv, stepCore, hj]
          · simp [needCore, hj] at hneed
  · simp [step, hv]

/-- A halted raw controller is stationary for every possible returned reply. -/
theorem advance_of_halted (q : Context γ) (reply : Reply) (hh : halted q = true) :
    advance q reply = q := by
  rcases q with ⟨ctx, ⟨p, d, r⟩, ⟨bank, st, mode⟩⟩
  by_cases hv : validBank p d r bank = true
  · simp only [halted, hv, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      Option.isNone_iff_eq_none, List.isEmpty_iff] at hh
    rcases hh with ⟨rfl, rfl⟩
    simp [advance, step, hv, stepCore]
  · simp [advance, step, hv]

/-- A pending request always belongs to a live caller. -/
theorem halted_of_need_some (q : Context γ) (req : Need)
    (hneed : q.need = some req) : halted q = false := by
  rcases q with ⟨ctx, ⟨p, d, r⟩, ⟨bank, st, mode⟩⟩
  by_cases hv : validBank p d r bank = true
  · simp only [halted, hv, Bool.not_true, Bool.false_or]
    cases mode with
    | some ct => rfl
    | none =>
      cases st with
      | nil => simp [need, hv, needCore] at hneed
      | cons fr st => rfl
  · simp [need, hv] at hneed

/-- An ordinary controller transition consumes one physical step, including stationary halts. -/
theorem runFrom_normal (initial : Context γ) (N : QueryMachine τ)
    (start : RequestArgs γ → τ) (answer : τ → Reply) (w : List Bool) (q : Context γ)
    (hneed : q.need = none) :
    (machine initial N start answer).runFrom w (.inl q) 1 =
      .inl (advance q ⟨0, []⟩) := by
  have hreq : request start q = none := by simp [request, hneed]
  have hnormal := QueryMachine.withCalls_step_normal (caller initial) N
    (request start) (resume answer) w q hreq
  change ((caller initial).withCalls N (request start) (resume answer)).step w (.inl q) = _
  rw [hnormal]
  by_cases hh : halted q = true
  · simp only [QueryMachine.step, caller, hh, ↓reduceIte]
    rw [advance_of_halted q ⟨0, []⟩ hh]
  · simp [QueryMachine.step, caller, hh]

/-- An actual requested subroutine runs against the original input and returns its reply. -/
theorem runFrom_requested (initial : Context γ) (N : QueryMachine τ)
    (start : RequestArgs γ → τ) (answer : τ → Reply) (w : List Bool) (q : Context γ)
    (req : Need) (hneed : q.need = some req) (T : ℕ)
    (hpre : ∀ i < T, N.halted (N.runFrom w (start ⟨q.reader, q.params, req⟩) i) = false)
    (hhalt : N.halted (N.runFrom w (start ⟨q.reader, q.params, req⟩) T) = true) :
    (machine initial N start answer).runFrom w (.inl q) (T + 2) =
      .inl (advance q (answer (N.runFrom w (start ⟨q.reader, q.params, req⟩) T))) :=
  QueryMachine.withCalls_runFrom_call _ _ _ _ _ _ _ _
    (halted_of_need_some q req hneed) (by simp [request, hneed]) hpre hhalt

private theorem request_inSpace (encG : γ ↪ List Bool) (encT : τ ↪ List Bool)
    (start : RequestArgs γ → τ)
    (hstart : ComputableInSpaceWithOutput start (encRequestArgs encG) encT
      (fun q => (encRequestArgs encG q).length)) :
    ComputableInSpaceWithOutput (request start) (encContext encG) (encSilentOption encT)
      (fun q => (encContext encG q).length) := by
  have := budget_comp_linear need_inSpace (by space : ComputableInSpaceWithOutput
    (fun q : Context γ => (q.params, q.state)) (encContext encG) encFullState
    fun q => (encContext encG q).length)
  space [request, Option.map]

private theorem advance_inSpace (encG : γ ↪ List Bool) :
    ComputableInSpaceWithOutput (fun a : Context γ × Reply => advance a.1 a.2)
      (encProd (encContext encG) encReply) (encContext encG)
      (fun a => (encProd (encContext encG) encReply a).length) := by
  have := budget_comp_linear stepState_inSpace (by space : ComputableInSpaceWithOutput
    (fun a : Context γ × Reply => ((a.1.params, a.1.state), a.2))
    (encProd (encContext encG) encReply) encStepArgs
    fun a => (encProd (encContext encG) encReply a).length)
  space [advance]

private theorem resume_inSpace (encG : γ ↪ List Bool) (encT : τ ↪ List Bool)
    (answer : τ → Reply)
    (hanswer : ComputableInSpaceWithOutput answer encT encReply (fun t => (encT t).length)) :
    ComputableInSpaceWithOutput (fun a : Context γ × τ => resume answer a.1 a.2)
      (encProd (encContext encG) encT) (encContext encG)
      (fun a => (encProd (encContext encG) encT a).length) := by
  have := advance_inSpace encG
  space [resume]

private theorem caller_next_inSpace (encG : γ ↪ List Bool) (initial : Context γ) :
    ComputableInSpaceWithOutput (caller initial).next
      (encProd (encContext encG) (encSilentOption encBool))
      (encContext encG)
      (fun a => (encProd (encContext encG) (encSilentOption encBool) a).length) := by
  have := advance_inSpace encG
  space [caller]

private theorem caller_halted_inSpace (encG : γ ↪ List Bool) (initial : Context γ) :
    ComputableInSpaceWithOutput (caller initial).halted (encContext encG) encBool
      (fun q => (encContext encG q).length) :=
  (budget_comp_linear halted_inSpace (by space : ComputableInSpaceWithOutput
    (fun q : Context γ => (q.params, q.state)) (encContext encG) encFullState
    fun q => (encContext encG q).length)).of_enc_eq fun _ => rfl

/-- The concrete same-input evaluator's native query component. -/
theorem machine_query_inSpace (encG : γ ↪ List Bool) (encT : τ ↪ List Bool)
    (initial : Context γ) (N : QueryMachine τ)
    (start : RequestArgs γ → τ) (answer : τ → Reply)
    (hquery : ComputableInSpaceWithOutput N.query encT encNat (fun t => (encT t).length))
    (hstart : ComputableInSpaceWithOutput start (encRequestArgs encG) encT
      (fun q => (encRequestArgs encG q).length)) :
    ComputableInSpaceWithOutput (machine initial N start answer).query
      (encMachineState encG encT) encNat
      (fun q => (encMachineState encG encT q).length) :=
  QueryMachine.withCalls_query_inSpace _ _ _ _ _ _
    (budget_const 0) hquery (request_inSpace encG encT start hstart)

/-- The concrete evaluator charges caller computation, supplier execution and reply extraction. -/
theorem machine_next_inSpace (encG : γ ↪ List Bool) (encT : τ ↪ List Bool)
    (initial : Context γ) (N : QueryMachine τ)
    (start : RequestArgs γ → τ) (answer : τ → Reply)
    (hnext : ComputableInSpaceWithOutput N.next (encProd encT (encSilentOption encBool)) encT
      (fun q => (encProd encT (encSilentOption encBool) q).length))
    (hhalt : ComputableInSpaceWithOutput N.halted encT encBool (fun t => (encT t).length))
    (hstart : ComputableInSpaceWithOutput start (encRequestArgs encG) encT
      (fun q => (encRequestArgs encG q).length))
    (hanswer : ComputableInSpaceWithOutput answer encT encReply (fun t => (encT t).length)) :
    ComputableInSpaceWithOutput (machine initial N start answer).next
      (encProd (encMachineState encG encT) (encSilentOption encBool)) (encMachineState encG encT)
      (fun q => (encProd (encMachineState encG encT) (encSilentOption encBool) q).length) :=
  QueryMachine.withCalls_next_inSpace _ _ _ _ _ _ (caller_next_inSpace encG initial)
    hnext hhalt (request_inSpace encG encT start hstart) (resume_inSpace encG encT answer hanswer)

/-- State-returning evaluation emits neither the supplier stream nor an intermediate result. -/
theorem machine_emit_inSpace (encG : γ ↪ List Bool) (encT : τ ↪ List Bool)
    (initial : Context γ) (N : QueryMachine τ)
    (start : RequestArgs γ → τ) (answer : τ → Reply)
    (hstart : ComputableInSpaceWithOutput start (encRequestArgs encG) encT
      (fun q => (encRequestArgs encG q).length)) :
    ComputableInSpaceWithOutput (machine initial N start answer).emit
      (encProd (encMachineState encG encT) (encSilentOption encBool)) encBits
      (fun q => (encProd (encMachineState encG encT) (encSilentOption encBool) q).length) :=
  QueryMachine.withCalls_emit_inSpace _ _ _ _ _ _ (budget_const [])
    (request_inSpace encG encT start hstart)

/-- The composite halting test uses the actual native raw-controller guard. -/
theorem machine_halted_inSpace (encG : γ ↪ List Bool) (encT : τ ↪ List Bool)
    (initial : Context γ) (N : QueryMachine τ)
    (start : RequestArgs γ → τ) (answer : τ → Reply) :
    ComputableInSpaceWithOutput (machine initial N start answer).halted
      (encMachineState encG encT) encBool
      (fun q => (encMachineState encG encT q).length) :=
  QueryMachine.withCalls_halted_inSpace _ _ _ _ _ _ (caller_halted_inSpace encG initial)

/-- The result remains in the returned raw state, with no implicit captured output word. -/
theorem machine_finish_inSpace (encG : γ ↪ List Bool) (encT : τ ↪ List Bool)
    (initial : Context γ) (N : QueryMachine τ)
    (start : RequestArgs γ → τ) (answer : τ → Reply) :
    ComputableInSpaceWithOutput (machine initial N start answer).finish
      (encMachineState encG encT) encBits
      (fun q => (encMachineState encG encT q).length) :=
  QueryMachine.withCalls_finish_inSpace _ _ _ _ _ _ (budget_const [])

/-- A suspended call stores exactly one caller and one callee. Every physical clock, including
entry, the callee run and return, has the stated bound when both boundary callers fit `R`. -/
theorem runFrom_requested_encoding_le (encG : γ ↪ List Bool) (encT : τ ↪ List Bool)
    (initial : Context γ) (N : QueryMachine τ) (start : RequestArgs γ → τ)
    (answer : τ → Reply) (w : List Bool) (q : Context γ) (req : Need)
    (hneed : q.need = some req) (T R B : ℕ)
    (hpre : ∀ i < T, N.halted (N.runFrom w (start ⟨q.reader, q.params, req⟩) i) = false)
    (hhalt : N.halted (N.runFrom w (start ⟨q.reader, q.params, req⟩) T) = true)
    (hcaller : (encContext encG q).length ≤ R)
    (hreturn : (encContext encG
      (advance q (answer (N.runFrom w (start ⟨q.reader, q.params, req⟩) T)))).length ≤ R)
    (hcallee : ∀ i ≤ T, (encT (N.runFrom w (start ⟨q.reader, q.params, req⟩) i)).length ≤ B)
    (i : ℕ) (hi : i ≤ T + 2) :
    (encMachineState encG encT ((machine initial N start answer).runFrom w (.inl q) i)).length ≤
      2 * R + B + 2 :=
  QueryMachine.withCalls_runFrom_call_encoding_le (caller initial) N (request start)
    (resume answer) w (encContext encG) encT (halted_of_need_some q req hneed)
    (by simp [request, hneed]) hpre hhalt hcaller hreturn hcallee i hi

/-- Reader context, one packed caller and the peak supplier state, including call framing. -/
@[expose] def queryStateBound (contextBits p d r height supplierBits : ℕ) : ℕ :=
  4 * contextBits + 2 * fullSpaceBound p d r height + supplierBits + 4

/-- The selected field parameters give one linear bank plus logarithmic control per level. -/
theorem queryStateBound_packed_le (contextBits supplierBits : ℕ) {d b H : ℕ}
    (hd : 0 < d) (hb : 0 < b) :
    queryStateBound contextBits (fieldModulus d b) d (chunkCount d b) H supplierBits ≤
      4 * contextBits +
        200 * (d + 1) * (b + H * (chunkWidth d b + 1) + d.size + 1) + supplierBits + 4 := by
  have h := fullSpaceBound_packed_le_linear (H := H) hd hb
  unfold queryStateBound
  calc
    _ ≤ 4 * contextBits +
        2 * (100 * (d + 1) * (b + H * (chunkWidth d b + 1) + d.size + 1)) +
          supplierBits + 4 := by omega
    _ = _ := by ring

section Correctness

variable {p d r b : ℕ} [Fact p.Prime]

/-- A canonical state with no request needs no information from an external supplier. -/
theorem replyCorrect_of_need_none
    (e : (Fin b → Bool) → Fin r → ZMod p)
    (E : Gate d b → (Fin d → Fin r → ZMod p) → Fin r → ZMod p)
    (read : List (Fin d) → Tree.Node d b) (q : Ary.Iter.Cfg (ZMod p) d r)
    (hneed : need p d r (ofCfg q) = none) (reply : Reply) :
    ReplyCorrect e E read q reply := by
  rcases q with ⟨S, stack, mode⟩
  have hvalid := validBank_ofRegs (Fact.out : p.Prime).two_le S
  cases mode with
  | call c t => simp [need, ofCfg, ofMode, hvalid, needCore] at hneed
  | ret =>
    cases stack with
    | nil => trivial
    | cons fr st =>
      by_cases hu : fr.undo = false ∧ ¬fr.child.val + 1 < d
      · obtain ⟨hundo, hchild⟩ := hu
        simp [need, ofCfg, ofMode, hvalid, needCore, ofFrame, hundo, hchild] at hneed
      · simp only [ReplyCorrect, hu, ↓reduceIte]

private theorem advance_ofCfg (hd : 0 < d)
    (e : (Fin b → Bool) → Fin r → ZMod p)
    (E : Gate d b → (Fin d → Fin r → ZMod p) → Fin r → ZMod p)
    (read : List (Fin d) → Tree.Node d b) (ctx : γ) (q : Ary.Iter.Cfg (ZMod p) d r)
    (reply : Reply) (hreply : ReplyCorrect e E read q reply)
    (hround : ∀ fr ∈ q.stack, fr.round < p - 1) :
    advance ⟨ctx, ⟨p, d, r⟩, ofCfg q⟩ reply =
      ⟨ctx, ⟨p, d, r⟩, ofCfg (Ary.Iter.step hd e E (units p) read q)⟩ := by
  rw [advance, step_ofCfg hd e E read q reply hreply hround]

/-- Every typed configuration reached from an initial one keeps its stack within the tree height
and its round counters below the field's `p - 1` units. -/
private theorem controlBounds_runFrom_units (hd : 0 < d) (e : (Fin b → Bool) → Fin r → ZMod p)
    (E : Gate d b → (Fin d → Fin r → ZMod p) → Fin r → ZMod p) {H : ℕ} (T : Tree d b H)
    (S : Ary.State (ZMod p) d r) (c : ZMod p) (t : Fin (d + 1)) (n : ℕ) :
    Ary.Iter.ControlBounds H (p - 1)
      (Ary.Iter.runFrom hd e E (units p) T.nodeAt (Ary.Iter.initialCfg S c t) n) := by
  simpa only [units, List.length_map, List.length_range] using
    Ary.Iter.runFrom_initial_bounds T hd e E (units p) S c t n

/-- Only actual requested states require the supplier contract. Non-requesting control steps
use a proved reply-independent transition. Each callee run uses the very same original `w`. -/
theorem exists_runFrom_typedPrefix (initial : Context γ) (N : QueryMachine τ)
    (start : RequestArgs γ → τ) (answer : τ → Reply) (w : List Bool) (ctx : γ)
    (hd : 0 < d) (e : (Fin b → Bool) → Fin r → ZMod p)
    (E : Gate d b → (Fin d → Fin r → ZMod p) → Fin r → ZMod p)
    {H : ℕ} (T : Tree d b H) (S : Ary.State (ZMod p) d r) (c : ZMod p) (t : Fin (d + 1))
    (hsupplier : ∀ n req,
      need p d r (ofCfg
        (Ary.Iter.runFrom hd e E (units p) T.nodeAt (Ary.Iter.initialCfg S c t) n)) = some req →
      ∃ U,
        (∀ i < U, N.halted (N.runFrom w (start ⟨ctx, ⟨p, d, r⟩, req⟩) i) = false) ∧
        N.halted (N.runFrom w (start ⟨ctx, ⟨p, d, r⟩, req⟩) U) = true ∧
        ReplyCorrect e E T.nodeAt
          (Ary.Iter.runFrom hd e E (units p) T.nodeAt (Ary.Iter.initialCfg S c t) n)
          (answer (N.runFrom w (start ⟨ctx, ⟨p, d, r⟩, req⟩) U))) (n : ℕ) :
    ∃ clock, (machine initial N start answer).runFrom w
        (.inl ⟨ctx, ⟨p, d, r⟩, ofCfg (Ary.Iter.initialCfg S c t)⟩) clock =
      .inl ⟨ctx, ⟨p, d, r⟩,
        ofCfg (Ary.Iter.runFrom hd e E (units p) T.nodeAt (Ary.Iter.initialCfg S c t) n)⟩ := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨clock, hclock⟩ := ih
    let typed := Ary.Iter.runFrom hd e E (units p) T.nodeAt (Ary.Iter.initialCfg S c t) n
    let q : Context γ := ⟨ctx, ⟨p, d, r⟩, ofCfg typed⟩
    have hround : ∀ fr ∈ typed.stack, fr.round < p - 1 :=
      (controlBounds_runFrom_units hd e E T S c t n).2
    cases hn : need p d r (ofCfg typed) with
    | none =>
      refine ⟨clock + 1, ?_⟩
      rw [QueryMachine.runFrom_add, hclock, runFrom_normal initial N start answer w q hn,
        advance_ofCfg hd e E T.nodeAt ctx typed ⟨0, []⟩
          (replyCorrect_of_need_none e E T.nodeAt typed hn ⟨0, []⟩) hround,
        Ary.Iter.runFrom_succ]
    | some req =>
      obtain ⟨U, hpre, hhalt, hreply⟩ := hsupplier n req hn
      refine ⟨clock + (U + 2), ?_⟩
      rw [QueryMachine.runFrom_add, hclock,
        runFrom_requested initial N start answer w q req hn U hpre hhalt,
        advance_ofCfg hd e E T.nodeAt ctx typed _ hreply hround,
        Ary.Iter.runFrom_succ]

/-- The actual same-input query machine realizes the existing complete masking procedure.
This is an execution theorem for a certified supplier contract, not a standalone class bound
obtained by capturing the input-dependent initial parameters in the machine's fixed `init`. -/
theorem exists_runFrom_root (initial : Context γ) (N : QueryMachine τ)
    (start : RequestArgs γ → τ) (answer : τ → Reply) (w : List Bool) (ctx : γ)
    (hd : 0 < d) (e : (Fin b → Bool) → Fin r → ZMod p)
    (E : Gate d b → (Fin d → Fin r → ZMod p) → Fin r → ZMod p)
    {H : ℕ} (T : Tree d b H) (S : Ary.State (ZMod p) d r) (c : ZMod p) (t : Fin (d + 1))
    (hsupplier : ∀ n req,
      need p d r (ofCfg
        (Ary.Iter.runFrom hd e E (units p) T.nodeAt (Ary.Iter.initialCfg S c t) n)) = some req →
      ∃ U,
        (∀ i < U, N.halted (N.runFrom w (start ⟨ctx, ⟨p, d, r⟩, req⟩) i) = false) ∧
        N.halted (N.runFrom w (start ⟨ctx, ⟨p, d, r⟩, req⟩) U) = true ∧
        ReplyCorrect e E T.nodeAt
          (Ary.Iter.runFrom hd e E (units p) T.nodeAt (Ary.Iter.initialCfg S c t) n)
          (answer (N.runFrom w (start ⟨ctx, ⟨p, d, r⟩, req⟩) U))) :
    ∃ clock, (machine initial N start answer).runFrom w
        (.inl ⟨ctx, ⟨p, d, r⟩, ofCfg (Ary.Iter.initialCfg S c t)⟩) clock =
      .inl ⟨ctx, ⟨p, d, r⟩,
        ofCfg (⟨Ary.procWith e E (units p) T c t S, [], .ret⟩ :
          Ary.Iter.Cfg (ZMod p) d r)⟩ := by
  obtain ⟨n, hn⟩ := Ary.Iter.exists_runFrom_root hd e E (units p) T S c t
  obtain ⟨clock, hclock⟩ := exists_runFrom_typedPrefix initial N start answer w ctx
    hd e E T S c t hsupplier n
  exact ⟨clock, hclock.trans (congrArg
    (fun typed => Sum.inl (Context.mk ctx ⟨p, d, r⟩ (ofCfg typed))) hn)⟩

/-- The complete physical prefix bound includes ordinary controller steps, call entry, every
supplier step and return. The context and header are charged in `R`; actual callee states are
charged in `B` only for the requests that occur. -/
theorem exists_runFrom_typedPrefix_bounded (encG : γ ↪ List Bool) (encT : τ ↪ List Bool)
    (initial : Context γ) (N : QueryMachine τ)
    (start : RequestArgs γ → τ) (answer : τ → Reply) (w : List Bool) (ctx : γ)
    (hd : 0 < d) (e : (Fin b → Bool) → Fin r → ZMod p)
    (E : Gate d b → (Fin d → Fin r → ZMod p) → Fin r → ZMod p)
    {H : ℕ} (T : Tree d b H) (S : Ary.State (ZMod p) d r) (c : ZMod p) (t : Fin (d + 1))
    (R B : ℕ)
    (hcaller : ∀ n, (encContext encG ⟨ctx, ⟨p, d, r⟩, ofCfg
      (Ary.Iter.runFrom hd e E (units p) T.nodeAt (Ary.Iter.initialCfg S c t) n)⟩).length ≤ R)
    (hsupplier : ∀ n req,
      need p d r (ofCfg
        (Ary.Iter.runFrom hd e E (units p) T.nodeAt (Ary.Iter.initialCfg S c t) n)) = some req →
      ∃ U,
        (∀ i < U, N.halted (N.runFrom w (start ⟨ctx, ⟨p, d, r⟩, req⟩) i) = false) ∧
        N.halted (N.runFrom w (start ⟨ctx, ⟨p, d, r⟩, req⟩) U) = true ∧
        ReplyCorrect e E T.nodeAt
          (Ary.Iter.runFrom hd e E (units p) T.nodeAt (Ary.Iter.initialCfg S c t) n)
          (answer (N.runFrom w (start ⟨ctx, ⟨p, d, r⟩, req⟩) U)) ∧
        (∀ i ≤ U,
          (encT (N.runFrom w (start ⟨ctx, ⟨p, d, r⟩, req⟩) i)).length ≤ B)) (n : ℕ) :
    ∃ clock, (machine initial N start answer).runFrom w
        (.inl ⟨ctx, ⟨p, d, r⟩, ofCfg (Ary.Iter.initialCfg S c t)⟩) clock =
      .inl ⟨ctx, ⟨p, d, r⟩,
        ofCfg (Ary.Iter.runFrom hd e E (units p) T.nodeAt (Ary.Iter.initialCfg S c t) n)⟩ ∧
      ∀ i ≤ clock, (encMachineState encG encT
        ((machine initial N start answer).runFrom w
          (.inl ⟨ctx, ⟨p, d, r⟩, ofCfg (Ary.Iter.initialCfg S c t)⟩) i)).length ≤
          2 * R + B + 2 := by
  refine QueryMachine.exists_runFrom_chain_encoding_le (encMachineState encG encT)
    (fun n => .inl ⟨ctx, ⟨p, d, r⟩,
      ofCfg (Ary.Iter.runFrom hd e E (units p) T.nodeAt (Ary.Iter.initialCfg S c t) n)⟩) n
    (by have hq := hcaller 0; enc_len [encMachineState] at hq ⊢)
    fun n _ => ?_
  let typed := Ary.Iter.runFrom hd e E (units p) T.nodeAt (Ary.Iter.initialCfg S c t) n
  let typedNext :=
    Ary.Iter.runFrom hd e E (units p) T.nodeAt (Ary.Iter.initialCfg S c t) (n + 1)
  let q : Context γ := ⟨ctx, ⟨p, d, r⟩, ofCfg typed⟩
  let qnext : Context γ := ⟨ctx, ⟨p, d, r⟩, ofCfg typedNext⟩
  have hq : (encContext encG q).length ≤ R := hcaller n
  have hqnext : (encContext encG qnext).length ≤ R := hcaller (n + 1)
  have hround : ∀ fr ∈ typed.stack, fr.round < p - 1 :=
    (controlBounds_runFrom_units hd e E T S c t n).2
  change ∃ U, (machine initial N start answer).runFrom w (.inl q) U = .inl qnext ∧
      ∀ i ≤ U, (encMachineState encG encT
        ((machine initial N start answer).runFrom w (.inl q) i)).length ≤ 2 * R + B + 2
  cases hn : need p d r (ofCfg typed) with
  | none =>
    have hadvance : advance q ⟨0, []⟩ = qnext :=
      (advance_ofCfg hd e E T.nodeAt ctx typed ⟨0, []⟩
        (replyCorrect_of_need_none e E T.nodeAt typed hn ⟨0, []⟩) hround).trans
        (congrArg (fun typed => Context.mk ctx ⟨p, d, r⟩ (ofCfg typed))
          (Ary.Iter.runFrom_succ hd e E (units p) T.nodeAt
            (Ary.Iter.initialCfg S c t) n).symm)
    have hnormal := hadvance ▸ runFrom_normal initial N start answer w q hn
    refine ⟨1, hnormal, fun i hi => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | _
    · enc_len [QueryMachine.runFrom_zero, encMachineState] at hq ⊢
    · obtain rfl : i = 1 := by omega
      enc_len [hnormal, encMachineState] at hqnext ⊢
  | some req =>
    obtain ⟨U, hpre, hhalt, hreply, hcallee⟩ := hsupplier n req hn
    have hadvance : advance q
        (answer (N.runFrom w (start ⟨ctx, ⟨p, d, r⟩, req⟩) U)) = qnext :=
      (advance_ofCfg hd e E T.nodeAt ctx typed _ hreply hround).trans
        (congrArg (fun typed => Context.mk ctx ⟨p, d, r⟩ (ofCfg typed))
          (Ary.Iter.runFrom_succ hd e E (units p) T.nodeAt
            (Ary.Iter.initialCfg S c t) n).symm)
    refine ⟨U + 2, ?_, fun i hi => runFrom_requested_encoding_le encG encT initial N start answer
      w q req hn U R B hpre hhalt hq (hadvance.symm ▸ hqnext) hcallee i hi⟩
    rw [runFrom_requested initial N start answer w q req hn U hpre hhalt, hadvance]

/-- The actual same-input evaluator reaches the masking result with a bound on every physical
state, under native-supplier state bounds and the separately charged caller representation. -/
theorem exists_runFrom_root_bounded (encG : γ ↪ List Bool) (encT : τ ↪ List Bool)
    (initial : Context γ) (N : QueryMachine τ)
    (start : RequestArgs γ → τ) (answer : τ → Reply) (w : List Bool) (ctx : γ)
    (hd : 0 < d) (e : (Fin b → Bool) → Fin r → ZMod p)
    (E : Gate d b → (Fin d → Fin r → ZMod p) → Fin r → ZMod p)
    {H : ℕ} (T : Tree d b H) (S : Ary.State (ZMod p) d r) (c : ZMod p) (t : Fin (d + 1))
    (R B : ℕ)
    (hcaller : ∀ n, (encContext encG ⟨ctx, ⟨p, d, r⟩, ofCfg
      (Ary.Iter.runFrom hd e E (units p) T.nodeAt (Ary.Iter.initialCfg S c t) n)⟩).length ≤ R)
    (hsupplier : ∀ n req,
      need p d r (ofCfg
        (Ary.Iter.runFrom hd e E (units p) T.nodeAt (Ary.Iter.initialCfg S c t) n)) = some req →
      ∃ U,
        (∀ i < U, N.halted (N.runFrom w (start ⟨ctx, ⟨p, d, r⟩, req⟩) i) = false) ∧
        N.halted (N.runFrom w (start ⟨ctx, ⟨p, d, r⟩, req⟩) U) = true ∧
        ReplyCorrect e E T.nodeAt
          (Ary.Iter.runFrom hd e E (units p) T.nodeAt (Ary.Iter.initialCfg S c t) n)
          (answer (N.runFrom w (start ⟨ctx, ⟨p, d, r⟩, req⟩) U)) ∧
        (∀ i ≤ U, (encT (N.runFrom w (start ⟨ctx, ⟨p, d, r⟩, req⟩) i)).length ≤ B)) :
    ∃ clock, (machine initial N start answer).runFrom w
        (.inl ⟨ctx, ⟨p, d, r⟩, ofCfg (Ary.Iter.initialCfg S c t)⟩) clock =
      .inl ⟨ctx, ⟨p, d, r⟩, ofCfg
        (⟨Ary.procWith e E (units p) T c t S, [], .ret⟩ : Ary.Iter.Cfg (ZMod p) d r)⟩ ∧
      ∀ i ≤ clock, (encMachineState encG encT
        ((machine initial N start answer).runFrom w
          (.inl ⟨ctx, ⟨p, d, r⟩, ofCfg (Ary.Iter.initialCfg S c t)⟩) i)).length ≤
          2 * R + B + 2 := by
  obtain ⟨n, hn⟩ := Ary.Iter.exists_runFrom_root hd e E (units p) T S c t
  obtain ⟨clock, hclock, hbound⟩ := exists_runFrom_typedPrefix_bounded encG encT initial N
    start answer w ctx hd e E T S c t R B hcaller hsupplier n
  exact ⟨clock, hclock.trans
    (congrArg (fun typed => Sum.inl (Context.mk ctx ⟨p, d, r⟩ (ofCfg typed))) hn),
    hbound⟩

/-- The concrete evaluator's physical-state bound, with caller storage discharged by the
actual padded representation theorem rather than assumed separately. Only the actual requested
supplier computations and their peak states remain in the contract. -/
theorem exists_runFrom_root_encoded_bound (encG : γ ↪ List Bool) (encT : τ ↪ List Bool)
    (initial : Context γ) (N : QueryMachine τ)
    (start : RequestArgs γ → τ) (answer : τ → Reply) (w : List Bool) (ctx : γ)
    (hd : 0 < d) (e : (Fin b → Bool) → Fin r → ZMod p)
    (E : Gate d b → (Fin d → Fin r → ZMod p) → Fin r → ZMod p)
    {H : ℕ} (T : Tree d b H) (S : Ary.State (ZMod p) d r) (c : ZMod p) (t : Fin (d + 1))
    (B : ℕ)
    (hsupplier : ∀ n req,
      need p d r (ofCfg
        (Ary.Iter.runFrom hd e E (units p) T.nodeAt (Ary.Iter.initialCfg S c t) n)) = some req →
      ∃ U,
        (∀ i < U, N.halted (N.runFrom w (start ⟨ctx, ⟨p, d, r⟩, req⟩) i) = false) ∧
        N.halted (N.runFrom w (start ⟨ctx, ⟨p, d, r⟩, req⟩) U) = true ∧
        ReplyCorrect e E T.nodeAt
          (Ary.Iter.runFrom hd e E (units p) T.nodeAt (Ary.Iter.initialCfg S c t) n)
          (answer (N.runFrom w (start ⟨ctx, ⟨p, d, r⟩, req⟩) U)) ∧
        (∀ i ≤ U, (encT (N.runFrom w (start ⟨ctx, ⟨p, d, r⟩, req⟩) i)).length ≤ B)) :
    ∃ clock, (machine initial N start answer).runFrom w
        (.inl ⟨ctx, ⟨p, d, r⟩, ofCfg (Ary.Iter.initialCfg S c t)⟩) clock =
      .inl ⟨ctx, ⟨p, d, r⟩, ofCfg
        (⟨Ary.procWith e E (units p) T c t S, [], .ret⟩ : Ary.Iter.Cfg (ZMod p) d r)⟩ ∧
      ∀ i ≤ clock, (encMachineState encG encT
        ((machine initial N start answer).runFrom w
          (.inl ⟨ctx, ⟨p, d, r⟩, ofCfg (Ary.Iter.initialCfg S c t)⟩) i)).length ≤
            queryStateBound (encG ctx).length p d r H B := by
  have hcaller (n : ℕ) :
      (encContext encG ⟨ctx, ⟨p, d, r⟩, ofCfg
        (Ary.Iter.runFrom hd e E (units p) T.nodeAt (Ary.Iter.initialCfg S c t) n)⟩).length ≤
          2 * (encG ctx).length + 1 + fullSpaceBound p d r H := by
    have hr := length_encFullState_ofCfg_le _ (controlBounds_runFrom_units hd e E T S c t n)
    enc_len [encContext_apply, encContextFields, encFullState] at hr ⊢
  obtain ⟨clock, hresult, hbound⟩ := exists_runFrom_root_bounded encG encT initial N start
    answer w ctx hd e E T S c t (2 * (encG ctx).length + 1 + fullSpaceBound p d r H)
      B hcaller hsupplier
  refine ⟨clock, hresult, ?_⟩
  intro i hi
  have h := hbound i hi
  unfold queryStateBound
  omega

end Correctness

end Cslib.TreeEval.Ary.Packed.RawController.Query
