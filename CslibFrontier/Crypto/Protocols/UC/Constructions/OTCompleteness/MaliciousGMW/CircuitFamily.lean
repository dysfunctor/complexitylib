/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Boolean Circuit-Family Ideal SFE with Abort

Original library infrastructure (no cited theorem) defining the `n`-party ideal functionality
`fsfeCircuitFamily n wIn wOut C` for secure function evaluation with abort of a `κ`-indexed family
of De Morgan Boolean circuits `C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)`
over `κ`-independent `List Bool` party ports, together with its exact fixed-`κ` bridge to
`fsfe (MPC.circuitFunctionality n (wIn κ) (wOut κ) (C κ))`, explicit computable binary state codecs,
a uniform strict-PPT certificate (`fsfeCircuitFamily_isPPT`), and reachable/global reply-length
bounds. This adapts `fsfe` (`CslibFrontier/Crypto/Protocols/UC/SFE.lean`, itself adapting
[BonehShoup2023], v0.6, §23.5.3, printed pp. 1043–1044) to growing circuit families without the
fixed-circuit `ComputableInPolyTime.of_finite` / `Decoder.finite` state and circuit witnesses of
`MaliciousGMW.Certificates`.

## Functionality box (textbook style)

```text
+---------------------------------------------------------------------------------+
| Ideal Functionality fsfeCircuitFamily n wIn wOut C                              |
| Parties: i : Fin n. Static Cset routed externally via corruptRouter Cset.       |
| Init:    secParam := kappa, sfe := {} (inputs := none, delivered := false,      |
|          aborted := false).                                                     |
+---------------------------------------------------------------------------------+
| Party i -- SFEInput.input val / query  (val : List Bool):                       |
|   input val: if val.length = wIn secParam and sfe.inputs i = none,              |
|                set sfe.inputs i := some val; else no-op. Return none.           |
|              (Wrong-length inputs are ignored without locking party i's slot.)  |
|   query:     return sfe.partyOutput (circuitFamilyEval n (wIn secParam)         |
|                (wOut secParam) (C secParam)) i.                                 |
|              (Delivered outputs persist after a later selective abort.)         |
| Backdoor -- SFEBackdoor.query / deliver i / abort:                              |
|   Delegates directly to SFEState.backdoor on sfe; secParam is immutable.        |
+---------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Model boundary and design notes

* **Scope (`#1212` / `#5285`).** Every word-level certificate holds for a *fixed* constant party
  count `n ≥ 1` (`[NeZero n]`, intrinsically required for a total `WordPort (Fin n × _) _`), static
  corruption, and this library's pull-based, uniform strict-PPT word-port UC model
  (`CslibFrontier/Crypto/Protocols/UC/PPT.lean`); no equivalence with interactive Turing machine UC
  ([Canetti2020]) is claimed. Only the ideal functionality `fsfeCircuitFamily` is certified here;
  uniform circuit-family protocol and simulator realization (lifting `maliciousGMWAuthHybrid` and
  `maliciousGMWAuthSim`) and OT-hybrid realization are unresolved scope under `#1212` and `#5285`.
* **Malformed-input handling.** A party's `SFEInput.input val` with `val.length ≠ wIn s.secParam`
  is rejected as a pure no-op returning `(none, s)` (rather than `fotFixedLen`'s truncate-or-pad
  convention), so it does not consume party `i`'s write-once slot.
  A subsequent input of exact length `wIn s.secParam` is accepted; later inputs are ignored.
* **No `of_finite` or `Decoder.finite` on states, circuits, or status replies.** `encSFEFamilyState`
  and `sfeFamilyStateDecoder` are computable, encoding `secParam` in unary (so `onInput` runs in
  time polynomial in `κ`), `inputs` via `encFinFn n (encSilentOption encBits)`, `delivered` via
  `encBitString n`, and `aborted` via `encBool`. Every `SFEFamilyState.Valid wIn κ` state encodes to
  at most `2 * κ + 4 * n * wIn κ + 8 * n + 4` bits, and circuit evaluation reuses
  `Cslib.Complexity.computableInPolyTime_evalCircuitOutputs` (backed by
  `Cslib.Circuits.computableInPolyTime_evalOutputs`). Because `n` is fixed, table indexing and
  updates in `encFinFn` still dispatch over `Fin n` (and `encPPTParam` / `init` use the framework's
  `encFinite (Finset (Fin n))`).
* **Minimal uniformity premises.** `fsfeCircuitFamily_isPPT` assumes only
  `ComputableInPolyTime wIn encUnary encNat` and
  `ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode`. No polynomial bound on
  `wIn` is needed because wrong-length inputs are rejected rather than padded (so accepted inputs
  are already paid for by the request word; any `encUnary → encUnary` schedule yields the premise
  via `ComputableInPolyTime.unary_to_binary`). No separate premise on `wOut` is needed because
  `(C κ).code.2.length = n * wOut κ` and `n ≥ 1`, so `wOut` is automatically computable from
  `encUnary` to `encUnary` by unary division.
* **Reachable vs. global reply bounds.** Because `IdealFunctionality.State` is independent of `κ`
  and `IdealFunctionality.onInput` reads `s.secParam` rather than `PPTParam.secParam`, global
  `Machine.IsReplyBounded` (which quantifies over *all* states `s`, including unreachable states
  with `s.secParam ≠ p.secParam`) holds for `(fsfeCircuitFamily n wIn wOut C).toProtocol` if and
  only if `wOut` is bounded by a constant (`fsfeCircuitFamily_isReplyBounded_iff`). For growing
  polynomially bounded `wOut`, `fsfeCircuitFamily_repliesFitOn` and `fsfeCircuitFamily_replyCap`
  certify the reachable-state `RepliesFitOn` bound `max (wOut s0.secParam + 2) (4 * n + 8) + 1` and
  `Computational.ReplyCap` (directly discharging `Computational.ProtocolCap` and
  `isPPT_exec_of_reachable`) for every corruption set and environment.

## Main definitions

* `Cslib.Crypto.Protocols.UC.circuitFamilyEval`: raw `List Bool` evaluation of a typed De Morgan
  circuit via `Cslib.Complexity.evalCircuitOutputs` and `Cslib.BitString.listBlock`.
* `Cslib.Crypto.Protocols.UC.SFEFamilyState`, `Cslib.Crypto.Protocols.UC.SFEFamilyState.Valid`,
  `Cslib.Crypto.Protocols.UC.SFEFamilyState.input`,
  `Cslib.Crypto.Protocols.UC.SFEFamilyState.backdoor`,
  `Cslib.Crypto.Protocols.UC.fsfeCircuitFamily`: state, reachable validity invariant, transitions,
  and ideal functionality for `κ`-indexed Boolean circuit families.
* `Cslib.Crypto.Protocols.UC.sfeInputOfBitString`,
  `Cslib.Crypto.Protocols.UC.sfeOutputOfBitString`,
  `Cslib.Crypto.Protocols.UC.SFEFamilyState.ofTyped`,
  `Cslib.Crypto.Protocols.UC.sfeToTypedEnv`, `Cslib.Crypto.Protocols.UC.sfeOfTypedEnv`: exact
  fixed-`κ` adapters between `List Bool` and `BitString` SFE interfaces.
* `Cslib.Crypto.Protocols.UC.sfeFamilyInputPort`, `Cslib.Crypto.Protocols.UC.sfeFamilyPartyPort`,
  `Cslib.Crypto.Protocols.UC.sfeFamilyIdealNetPort`: binary word ports reusing `sfeBackPort`.
* `Cslib.Crypto.Protocols.UC.encSFEBitsState`, `Cslib.Crypto.Protocols.UC.sfeBitsStateDecoder`,
  `Cslib.Crypto.Protocols.UC.encSFEFamilyState`, `Cslib.Crypto.Protocols.UC.sfeFamilyStateDecoder`:
  computable binary encodings and total polynomial-time decoders for `SFEState n (List Bool)` and
  `SFEFamilyState n`.

## Main results

* `Cslib.Crypto.Protocols.UC.length_circuitFamilyEval`,
  `Cslib.Crypto.Protocols.UC.circuitFamilyEval_ofFn`,
  `Cslib.Crypto.Protocols.UC.circuitFamilyEval_eq_of_length`: exact output width and agreement with
  `MPC.circuitFunctionality` on typed and length-valid inputs.
* `Cslib.Crypto.Protocols.UC.fsfeCircuitFamily_polyBounded`: zero oracle-call budget.
* `Cslib.Crypto.Protocols.UC.SFEFamilyState.input_of_length_ne`,
  `Cslib.Crypto.Protocols.UC.SFEFamilyState.input_query_of_not_allSubmitted`,
  `Cslib.Crypto.Protocols.UC.SFEFamilyState.backdoor_deliver_of_not_allSubmitted`,
  `Cslib.Crypto.Protocols.UC.SFEFamilyState.input_query_of_aborted`,
  `Cslib.Crypto.Protocols.UC.SFEFamilyState.valid_of_mem_support_execMachine`: wrong-length
  rejection, pre-submission silence, abort readout, and reachable validity/monotonicity.
* `Cslib.Crypto.Protocols.UC.SFEFamilyState.input_ofTyped`,
  `Cslib.Crypto.Protocols.UC.SFEFamilyState.backdoor_ofTyped`,
  `Cslib.Crypto.Protocols.UC.eval_exec_fsfeCircuitFamily_eq_fsfe`,
  `Cslib.Crypto.Protocols.UC.eval_exec_fsfeCircuitFamily_ofTyped`: exact step-level and
  execution-level fixed-`κ` bridges to `fsfe (MPC.circuitFunctionality n (wIn κ) (wOut κ) (C κ))`.
* `Cslib.Crypto.Protocols.UC.length_sfeFamilyPartyPort_reply`,
  `Cslib.Crypto.Protocols.UC.length_encSFEFamilyState_le_of_valid`: exact party reply length and
  `O(κ + n * wIn κ)` encoded-state bound on valid states.
* `Cslib.Crypto.Protocols.UC.fsfeCircuitFamily_isPPT`: uniform strict-PPT certificate over
  `(sfeFamilyPartyPort n, sfeBackPort n)`.
* `Cslib.Crypto.Protocols.UC.fsfeCircuitFamily_repliesFitOn`,
  `Cslib.Crypto.Protocols.UC.fsfeCircuitFamily_replyCap`,
  `Cslib.Crypto.Protocols.UC.fsfeCircuitFamily_isReplyBounded_iff`: reachable reply-length bounds,
  `Computational.ReplyCap` for polynomially bounded `wOut`, and exact characterization of global
  `Machine.IsReplyBounded`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC execution and
  emulation framework context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party Boolean circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM

/-! ### Raw-word circuit evaluation and `fsfeCircuitFamily` -/

/-- Evaluate a typed `n`-party De Morgan circuit `C` on raw per-party bit lists `x` by flattening
`List.ofFn x`, running `Cslib.Complexity.evalCircuitOutputs` (i.e.
`Cslib.Circuits.evalOutputs Boolean.interpretation false`) on `C.code`, and slicing party `i`'s
`wOut`-bit block via `BitString.listBlock`. -/
@[expose] def circuitFamilyEval (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → List Bool) (i : Fin n) : List Bool :=
  BitString.listBlock wOut
    (Cslib.Complexity.evalCircuitOutputs C.code (List.ofFn x).flatten) i.val

/-- Every party slice produced by `circuitFamilyEval` has exact length `wOut`, regardless of the
lengths of the input lists `x`. -/
@[simp] theorem length_circuitFamilyEval (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → List Bool) (i : Fin n) :
    (circuitFamilyEval n wIn wOut C x i).length = wOut := by
  have hi : (i.val + 1) * wOut ≤ n * wOut := Nat.mul_le_mul_right wOut i.isLt
  simp only [circuitFamilyEval, BitString.listBlock, Cslib.Complexity.evalCircuitOutputs,
    evalOutputs, Circuit.code, List.length_take, List.length_drop, List.length_map,
    List.length_ofFn]
  rw [Nat.add_mul, Nat.one_mul] at hi
  omega

/-- On `List.ofFn`-encoded typed inputs, `circuitFamilyEval` agrees exactly with
`MPC.circuitFunctionality`. -/
theorem circuitFamilyEval_ofFn (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (i : Fin n) :
    circuitFamilyEval n wIn wOut C (fun j => List.ofFn (x j)) i =
      List.ofFn (MPC.circuitFunctionality n wIn wOut C x i) := by
  rw [circuitFamilyEval, ← BitString.ofFn_blocksEquiv_symm x,
    Cslib.Complexity.evalCircuitOutputs_code, BitString.listBlock_ofFn]
  rfl

/-- On any per-party bit lists of exact length `wIn`, `circuitFamilyEval` agrees with
`MPC.circuitFunctionality` applied to `BitString.ofList wIn`. -/
theorem circuitFamilyEval_eq_of_length (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {x : Fin n → List Bool} (hx : ∀ j, (x j).length = wIn) (i : Fin n) :
    circuitFamilyEval n wIn wOut C x i =
      List.ofFn (MPC.circuitFunctionality n wIn wOut C
        (fun j => BitString.ofList wIn (x j)) i) := by
  have hof : (fun j => List.ofFn (BitString.ofList wIn (x j))) = x :=
    funext fun j => BitString.ofFn_ofList (hx j)
  rw [← circuitFamilyEval_ofFn, hof]

/-- Private state of `fsfeCircuitFamily`: captures `secParam := κ` at initialization alongside the
underlying `SFEState n (List Bool)`. -/
structure SFEFamilyState (n : ℕ) : Type where
  /-- Security parameter captured at `init κ _`; preserved by every transition. -/
  secParam : ℕ := 0
  /-- Underlying `fsfe` state storing write-once `List Bool` inputs, delivery flags, and abort. -/
  sfe : SFEState n (List Bool) := {}

/-- Reachable validity invariant for `SFEFamilyState n` at security parameter `κ` and input-width
schedule `wIn`: `secParam = κ` and every recorded party input has exact length `wIn κ`. -/
structure SFEFamilyState.Valid {n : ℕ} (wIn : ℕ → ℕ) (κ : ℕ) (s : SFEFamilyState n) : Prop where
  /-- The stored security parameter equals `κ`. -/
  secParam_eq : s.secParam = κ
  /-- Every stored party input has exact length `wIn κ`. -/
  inputs_length : ∀ i v, s.sfe.inputs i = some v → v.length = wIn κ

/-- Pure party-port step of `fsfeCircuitFamily`. On `.input val`, accepts `val` via
`SFEState.input` only when `val.length = wIn s.secParam`; wrong-length inputs are ignored as
`(none, s)` without locking party `i`'s slot. On `.query`, returns `SFEState.partyOutput` for
`circuitFamilyEval` at `s.secParam`. -/
@[expose] def SFEFamilyState.input {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (i : Fin n) (x : SFEInput (List Bool)) (s : SFEFamilyState n) :
    Option (SFEOutput (List Bool)) × SFEFamilyState n :=
  let f := circuitFamilyEval n (wIn s.secParam) (wOut s.secParam) (C s.secParam)
  match x with
  | .input val =>
    if val.length = wIn s.secParam then
      let r := SFEState.input f i (.input val) s.sfe
      (r.1, { s with sfe := r.2 })
    else (none, s)
  | .query => (s.sfe.partyOutput f i, s)

/-- Pure backdoor step of `fsfeCircuitFamily`, delegating to `SFEState.backdoor` on `s.sfe` and
leaving `s.secParam` unchanged. -/
@[expose] def SFEFamilyState.backdoor {n : ℕ} (q : SFEBackdoor n) (s : SFEFamilyState n) :
    SFEBackdoorReply n × SFEFamilyState n :=
  let r := SFEState.backdoor q s.sfe
  (r.1, { s with sfe := r.2 })

/-- Ideal `n`-party secure function evaluation with abort for a `κ`-indexed family of De Morgan
Boolean circuits `C`, using `κ`-independent `List Bool` party ports. Captures `κ` at `init`,
rejects wrong-length `.input val` (`val.length ≠ wIn κ`) as a no-op without locking the party's
slot, and otherwise follows `fsfe` (write-once inputs, selective per-party delivery, explicit
abort with persistent already-delivered outputs). -/
@[expose] def fsfeCircuitFamily (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) :
    IdealFunctionality n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) where
  State := SFEFamilyState n
  init κ _ := pure { secParam := κ }
  onInput i x s := pure (SFEFamilyState.input wIn wOut C i x s)
  onBackdoor q s := pure (SFEFamilyState.backdoor q s)

/-! ### Call budget, step properties, and reachable invariants -/

/-- `fsfeCircuitFamily` is deterministic and has polynomial oracle-call budget `0`. -/
theorem fsfeCircuitFamily_polyBounded (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) :
    (fsfeCircuitFamily n wIn wOut C).toProtocol.PolyBounded 0 := fun _ _ => by
  rw [Polynomial.eval_zero]
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q _ => ?_⟩
  rcases q with ⟨_, _⟩ | _ <;> exact OracleComp.IsCostBounded.pure _ 0

/-- Wrong-length party inputs are rejected as a strict no-op, returning `none` and leaving `s`
(including an empty write-once slot) unchanged. -/
theorem SFEFamilyState.input_of_length_ne {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (i : Fin n) {val : List Bool} {s : SFEFamilyState n} (hne : val.length ≠ wIn s.secParam) :
    SFEFamilyState.input wIn wOut C i (.input val) s = (none, s) := by
  simp only [SFEFamilyState.input, hne, ↓reduceIte]

/-- Pre-submission silence: while some party has not submitted and no abort has occurred, polling
any party returns `none` without changing state. -/
theorem SFEFamilyState.input_query_of_not_allSubmitted {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (i : Fin n) {s : SFEFamilyState n} {j : Fin n} (hj : s.sfe.inputs j = none)
    (hab : s.sfe.aborted = false) :
    SFEFamilyState.input wIn wOut C i .query s = (none, s) := by
  have hnot : ¬ ∀ k : Fin n, (s.sfe.inputs k).isSome := fun h => by
    have := h j
    simp [hj] at this
  simp only [SFEFamilyState.input, SFEState.partyOutput, SFEState.eval?, hnot, ↓reduceDIte,
    Option.map_none, hab, Bool.false_eq_true, ↓reduceIte, ite_self]

/-- Early delivery rejection: while some party has not submitted, `SFEBackdoor.deliver i` returns
`.ack` without modifying the state. -/
theorem SFEFamilyState.backdoor_deliver_of_not_allSubmitted {n : ℕ}
    (i : Fin n) {s : SFEFamilyState n} {j : Fin n} (hj : s.sfe.inputs j = none) :
    SFEFamilyState.backdoor (.deliver i) s = (.ack, s) := by
  have hall : s.sfe.allSubmitted = false := by
    rw [Bool.eq_false_iff, ne_eq, SFEState.allSubmitted_eq_true]
    intro h
    have := h j
    simp [hj] at this
  simp only [SFEFamilyState.backdoor, SFEState.backdoor, hall, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]

/-- Abort readout: an undelivered party polling after `aborted = true` observes `some .aborted`
without changing state. -/
theorem SFEFamilyState.input_query_of_aborted {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (i : Fin n) {s : SFEFamilyState n} (hdel : s.sfe.delivered i = false)
    (hab : s.sfe.aborted = true) :
    SFEFamilyState.input wIn wOut C i .query s = (some .aborted, s) := by
  simp only [SFEFamilyState.input, SFEState.partyOutput, hdel, hab, Bool.false_eq_true, ↓reduceIte]

private theorem input_secParam {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (i : Fin n) (x : SFEInput (List Bool)) (s : SFEFamilyState n) :
    (SFEFamilyState.input wIn wOut C i x s).2.secParam = s.secParam := by
  cases x with
  | query => rfl
  | input val =>
    dsimp only [SFEFamilyState.input]
    split_ifs <;> rfl

private theorem backdoor_secParam {n : ℕ} (q : SFEBackdoor n) (s : SFEFamilyState n) :
    (SFEFamilyState.backdoor q s).2.secParam = s.secParam := rfl

private def stepRel {n : ℕ} (wIn : ℕ → ℕ) (κ : ℕ) (s s' : SFEFamilyState n) : Prop :=
  (s.Valid wIn κ → s'.Valid wIn κ) ∧ SFEState.Monotone s.sfe s'.sfe

private theorem stepRel_input {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (i : Fin n) (x : SFEInput (List Bool)) (s : SFEFamilyState n) :
    stepRel wIn κ s (SFEFamilyState.input wIn wOut C i x s).2 := by
  cases x with
  | query => exact ⟨id, SFEState.Monotone.refl _⟩
  | input val =>
    dsimp only [SFEFamilyState.input, SFEState.input]
    split_ifs with hlen hnone
    · refine ⟨fun hv => ⟨hv.secParam_eq, fun j v hj => ?_⟩,
        ⟨fun j v hj => ?_, fun _ h => h, fun h => h⟩⟩
      · dsimp only at hj
        by_cases hji : j = i
        · subst hji
          rw [Function.update_self, Option.some.injEq] at hj
          exact hj ▸ hv.secParam_eq ▸ hlen
        · rw [Function.update_of_ne hji] at hj
          exact hv.inputs_length j v hj
      · by_cases hji : j = i
        · subst hji
          simp [hj] at hnone
        · simpa only [Function.update_of_ne hji] using hj
    · exact ⟨id, SFEState.Monotone.refl _⟩
    · exact ⟨id, SFEState.Monotone.refl _⟩

private theorem stepRel_backdoor {n : ℕ} (wIn : ℕ → ℕ) (κ : ℕ)
    (q : SFEBackdoor n) (s : SFEFamilyState n) :
    stepRel wIn κ s (SFEFamilyState.backdoor q s).2 := by
  cases q with
  | query => exact ⟨id, SFEState.Monotone.refl _⟩
  | deliver i =>
    dsimp only [SFEFamilyState.backdoor, SFEState.backdoor]
    split_ifs
    · refine ⟨fun hv => ⟨hv.secParam_eq, hv.inputs_length⟩,
        ⟨fun _ _ h => h, fun j hj => ?_, fun h => h⟩⟩
      by_cases hji : j = i
      · simp [hji]
      · simpa only [Function.update_of_ne hji] using hj
    · exact ⟨id, SFEState.Monotone.refl _⟩
  | abort =>
    exact ⟨fun hv => ⟨hv.secParam_eq, hv.inputs_length⟩,
      ⟨fun _ _ h => h, fun _ h => h, fun _ => rfl⟩⟩

/-- Reachable validity and write-once monotonicity: across any program run against
`execMachine (fsfeCircuitFamily n wIn wOut C).toProtocol S κ Cset` from a `Valid wIn κ` state
`sP₀`, every supported final functionality state `sP₁` remains `Valid wIn κ` and satisfies
`SFEState.Monotone sP₀.sfe sP₁.sfe`. -/
theorem SFEFamilyState.valid_of_mem_support_execMachine {n : ℕ} {AdvQ AdvR α : Type}
    (wIn wOut : ℕ → ℕ) (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR)
    (κ : ℕ) (Cset : Finset (Fin n))
    (prog : ProbOracleComp (execSpec n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR) α)
    {sA₀ : (liftAdversary (S κ Cset)).State} {sP₀ : SFEFamilyState n}
    {a : α} {sA₁ : (liftAdversary (S κ Cset)).State} {sP₁ : SFEFamilyState n}
    (hv₀ : sP₀.Valid wIn κ)
    (hx : (a, sA₁, sP₁) ∈ (Machine.closeEval
      ((execMachine (fsfeCircuitFamily n wIn wOut C).toProtocol S κ Cset).runFrom
        prog (sA₀, sP₀))).support) :
    sP₁.Valid wIn κ ∧ SFEState.Monotone sP₀.sfe sP₁.sfe := by
  have hrel : stepRel wIn κ sP₀ sP₁ :=
    execMachine_invariant_of_mem_support_runFrom
      (fsfeCircuitFamily n wIn wOut C).toProtocol S κ Cset
      (stepRel wIn κ) (fun _ => ⟨id, SFEState.Monotone.refl _⟩)
      (fun hab hbc => ⟨hbc.1 ∘ hab.1, hab.2.trans hbc.2⟩)
      (fun q₀ s r hr => by
        rcases q₀ with ⟨i, x⟩ | bq
        · let s' : SFEFamilyState n := s
          let r' : Option (SFEOutput (List Bool)) × SFEFamilyState n := r
          have hr' : r' = SFEFamilyState.input wIn wOut C i x s' :=
            Machine.mem_support_closeEval_pure.mp (show r' ∈ (Machine.closeEval
              (pure (SFEFamilyState.input wIn wOut C i x s'))).support from hr)
          exact show stepRel wIn κ s' r'.2 from hr' ▸ stepRel_input wIn wOut C κ i x s'
        · let s' : SFEFamilyState n := s
          let r' : SFEBackdoorReply n × SFEFamilyState n := r
          have hr' : r' = SFEFamilyState.backdoor bq s' :=
            Machine.mem_support_closeEval_pure.mp (show r' ∈ (Machine.closeEval
              (pure (SFEFamilyState.backdoor bq s'))).support from hr)
          exact show stepRel wIn κ s' r'.2 from hr' ▸ stepRel_backdoor wIn κ bq s')
      prog (sA₀, sP₀) hx
  exact ⟨hrel.1 hv₀, hrel.2⟩

/-! ### Exact fixed-`κ` bridge to `fsfe (MPC.circuitFunctionality ...)` -/

/-- Embed a typed `BitString w` SFE input as a `List Bool` SFE input via `List.ofFn`. -/
@[expose] def sfeInputOfBitString {w : ℕ} : SFEInput (BitString w) → SFEInput (List Bool)
  | .input v => .input (List.ofFn v)
  | .query => .query

/-- Embed a typed `BitString w` SFE output as a `List Bool` SFE output via `List.ofFn`. -/
@[expose] def sfeOutputOfBitString {w : ℕ} : SFEOutput (BitString w) → SFEOutput (List Bool)
  | .output v => .output (List.ofFn v)
  | .aborted => .aborted

/-- Embed a typed `SFEState n (BitString w)` into `SFEFamilyState n` at security parameter `κ` by
converting each recorded input with `List.ofFn`. -/
@[expose] def SFEFamilyState.ofTyped {n w : ℕ} (κ : ℕ) (s : SFEState n (BitString w)) :
    SFEFamilyState n where
  secParam := κ
  sfe :=
    { inputs := fun i => (s.inputs i).map List.ofFn
      delivered := s.delivered
      aborted := s.aborted }

/-- Exact party-step agreement with `fsfe (MPC.circuitFunctionality n (wIn κ) (wOut κ) (C κ))` on
`List.ofFn`-embedded inputs and states. -/
theorem SFEFamilyState.input_ofTyped {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (i : Fin n) (x : SFEInput (BitString (wIn κ))) (s : SFEState n (BitString (wIn κ))) :
    SFEFamilyState.input wIn wOut C i (sfeInputOfBitString x) (SFEFamilyState.ofTyped κ s) =
      let r := SFEState.input (MPC.circuitFunctionality n (wIn κ) (wOut κ) (C κ)) i x s
      (r.1.map sfeOutputOfBitString, SFEFamilyState.ofTyped κ r.2) := by
  cases x with
  | input v =>
    dsimp only [sfeInputOfBitString, SFEFamilyState.input, SFEFamilyState.ofTyped, SFEState.input]
    simp only [List.length_ofFn, ↓reduceIte, Option.isNone_map]
    split_ifs
    · refine Prod.ext rfl (congrArg (SFEFamilyState.mk κ) ?_)
      dsimp only
      congr 1
      funext j
      by_cases hji : j = i <;> simp [hji]
    · rfl
  | query =>
    refine Prod.ext ?_ rfl
    dsimp only [sfeInputOfBitString, SFEFamilyState.input, SFEFamilyState.ofTyped,
      SFEState.input, SFEState.partyOutput]
    split_ifs with hdel hab
    · by_cases hall : ∀ j : Fin n, (s.inputs j).isSome
      · have hall' : ∀ j : Fin n, ((s.inputs j).map List.ofFn).isSome := fun j => by
          simpa only [Option.isSome_map] using hall j
        have hget : (fun j => ((s.inputs j).map List.ofFn).get (hall' j)) =
            fun j => List.ofFn ((s.inputs j).get (hall j)) := funext fun j => by
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hall j)
          simp [hv]
        dsimp only [SFEState.eval?]
        rw [dite_eq_left hall', dite_eq_left hall, hget, Option.map_some, Option.map_some,
          Option.map_some, circuitFamilyEval_ofFn]
        rfl
      · have hall' : ¬ ∀ j : Fin n, ((s.inputs j).map List.ofFn).isSome := fun h =>
          hall fun j => by simpa only [Option.isSome_map] using h j
        dsimp only [SFEState.eval?]
        rw [dite_eq_right hall', dite_eq_right hall]
        rfl
    · rfl
    · rfl

/-- Exact backdoor-step agreement with `fsfe` on `SFEFamilyState.ofTyped`. -/
theorem SFEFamilyState.backdoor_ofTyped {n w : ℕ} (κ : ℕ) (q : SFEBackdoor n)
    (s : SFEState n (BitString w)) :
    SFEFamilyState.backdoor q (SFEFamilyState.ofTyped κ s) =
      let r := SFEState.backdoor q s
      (r.1, SFEFamilyState.ofTyped κ r.2) := by
  cases q with
  | query =>
    simp only [SFEFamilyState.backdoor, SFEState.backdoor, SFEFamilyState.ofTyped,
      SFEState.status, Option.isSome_map]
  | deliver i =>
    have hall : (SFEFamilyState.ofTyped κ s).sfe.allSubmitted = s.allSubmitted := by
      simp only [SFEState.allSubmitted, SFEFamilyState.ofTyped, Option.isSome_map]
    dsimp only [SFEFamilyState.backdoor, SFEState.backdoor]
    rw [hall]
    dsimp only [SFEFamilyState.ofTyped]
    by_cases hc : (s.allSubmitted && !s.aborted) = true <;> simp [hc]
  | abort => rfl

/-- Lower a `List Bool` dummy-adversary SFE environment to the fixed-width `BitString` SFE
interface `(wIn, wOut)`: `.input v` queries with `v.length = wIn` are forwarded via
`BitString.ofList wIn`, wrong-length `.input v` queries return `none` (or `.inl none` on the routed
network port) without querying the typed functionality, and typed outputs are embedded via
`sfeOutputOfBitString`. -/
@[expose] def sfeToTypedEnv {n : ℕ} (wIn wOut : ℕ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n))) :
    Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (RoutedNetQ n (SFEInput (BitString wIn)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (BitString wOut)) (SFEBackdoorReply n)) :=
  fun κ z =>
    let toIn : SFEInput (List Bool) → Option (SFEInput (BitString wIn))
      | .input v => if v.length = wIn then some (.input (BitString.ofList wIn v)) else none
      | .query => some .query
    let mapR : RoutedNetR (SFEOutput (BitString wOut)) (SFEBackdoorReply n) →
        RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n) :=
      Sum.map (Option.map sfeOutputOfBitString) _root_.id
    ProbOracleComp.simulate (fun q =>
      match q with
      | .inl (i, x) =>
        match toIn x with
        | some x' => Option.map sfeOutputOfBitString <$> ProbOracleComp.query (Sum.inl (i, x'))
        | none => pure none
      | .inr (.inl (i, x)) =>
        match toIn x with
        | some x' => mapR <$> ProbOracleComp.query (Sum.inr (.inl (i, x')))
        | none => pure (.inl none)
      | .inr (.inr bq) =>
        mapR <$> ProbOracleComp.query (Sum.inr (.inr bq))) (Z κ z)

/-- Lift a fixed-width `BitString` dummy-adversary SFE environment to the `List Bool` SFE interface:
inputs are embedded via `sfeInputOfBitString`, and `.output v` replies are decoded via
`BitString.ofList wOut` only when `v.length = wOut` (mapping any wrong-length output to `none` so
no length mismatch is masked). -/
@[expose] def sfeOfTypedEnv {n wIn wOut : ℕ}
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (RoutedNetQ n (SFEInput (BitString wIn)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (BitString wOut)) (SFEBackdoorReply n))) :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) :=
  fun κ z =>
    let decO : Option (SFEOutput (List Bool)) → Option (SFEOutput (BitString wOut))
      | none => none
      | some .aborted => some .aborted
      | some (.output v) =>
        if v.length = wOut then some (.output (BitString.ofList wOut v)) else none
    let decR : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n) →
        RoutedNetR (SFEOutput (BitString wOut)) (SFEBackdoorReply n) :=
      Sum.map decO _root_.id
    ProbOracleComp.simulate (fun q =>
      match q with
      | .inl (i, x) => decO <$> ProbOracleComp.query (Sum.inl (i, sfeInputOfBitString x))
      | .inr (.inl (i, x)) =>
        decR <$> ProbOracleComp.query (Sum.inr (.inl (i, sfeInputOfBitString x)))
      | .inr (.inr bq) => decR <$> ProbOracleComp.query (Sum.inr (.inr bq))) (Z κ z)

private theorem link_simulate_right_closed {ι₁ ι₂ α : Type} {E₁ : ι₁ → Type} {E₂ : ι₂ → Type}
    (M₁ : Machine OracleSpec.empty E₁) (M₂ : Machine OracleSpec.empty E₂)
    (φ : M₂.State → M₁.State) (σ : (q : ι₁) → ProbOracleComp E₂ (E₁ q))
    (hinit : M₁.init = φ <$> M₂.init)
    (hstep : ∀ q s, (M₁.handle q).run (φ s) = Prod.map _root_.id φ <$> M₂.runFrom (σ q) s)
    (prog : ProbOracleComp E₁ α) :
    M₁.link prog = M₂.link (ProbOracleComp.simulate σ prog) := by
  have hrun (s : M₂.State) := Machine.runFrom_simulate M₁ M₂ φ ProbOracleComp.query σ
    ProbOracleComp.query (fun q s' => by
      rw [Machine.runFrom_query, ProbOracleComp.simulate_query_self]
      exact hstep q s') prog s
  simp only [ProbOracleComp.simulate_query_self] at hrun
  simp only [Machine.link, hinit, ProbOracleComp.sample_map, bind_map_left, hrun, Functor.map_map]
  rfl

private def sfeInputToTyped (w : ℕ) : SFEInput (List Bool) → Option (SFEInput (BitString w))
  | .input v => if v.length = w then some (.input (BitString.ofList w v)) else none
  | .query => some .query

private theorem input_ofTyped_toTyped {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (i : Fin n) (x : SFEInput (List Bool)) (s : SFEState n (BitString (wIn κ))) :
    SFEFamilyState.input wIn wOut C i x (SFEFamilyState.ofTyped κ s) =
      match sfeInputToTyped (wIn κ) x with
      | none => (none, SFEFamilyState.ofTyped κ s)
      | some x' =>
        let r := SFEState.input (MPC.circuitFunctionality n (wIn κ) (wOut κ) (C κ)) i x' s
        (r.1.map sfeOutputOfBitString, SFEFamilyState.ofTyped κ r.2) := by
  cases x with
  | query => exact SFEFamilyState.input_ofTyped wIn wOut C κ i .query s
  | input v =>
    dsimp only [sfeInputToTyped]
    split_ifs with hlen
    · simpa only [sfeInputOfBitString, BitString.ofFn_ofList hlen] using
        SFEFamilyState.input_ofTyped wIn wOut C κ i (.input (BitString.ofList (wIn κ) v)) s
    · exact SFEFamilyState.input_of_length_ne wIn wOut C i hlen

/-- **Exact fixed-`κ` execution bridge (arbitrary `List Bool` environments):** for every `κ`,
corruption set `Cset`, and `List Bool` environment `Z` (including environments submitting
wrong-length inputs), executing `fsfeCircuitFamily` against `dummyAdversary` equals executing
`fsfe (MPC.circuitFunctionality n (wIn κ) (wOut κ) (C κ))` against `sfeToTypedEnv (wIn κ) (wOut κ)
Z`. General adversaries reduce to this via `exec_eq_exec_dummy` and `absorbAdversary`. -/
theorem eval_exec_fsfeCircuitFamily_eq_fsfe (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)))
    (κ : ℕ) (z : List Bool) :
    (exec (fsfeCircuitFamily n wIn wOut C).toProtocol (dummyAdversary n _ _) Cset Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality n (wIn κ) (wOut κ) (C κ))).toProtocol
        (dummyAdversary n _ _) Cset (sfeToTypedEnv (wIn κ) (wOut κ) Z) κ z).eval := by
  rw [exec_dummyAdversary, exec_dummyAdversary]
  refine congrArg (fun p => (Machine.closeProgram p).eval) ?_
  dsimp only [sfeToTypedEnv]
  let mFam := corruptRouter Cset ((fsfeCircuitFamily n wIn wOut C).toProtocol κ Cset)
  let mTyp := corruptRouter Cset
    ((fsfe (MPC.circuitFunctionality n (wIn κ) (wOut κ) (C κ))).toProtocol κ Cset)
  refine link_simulate_right_closed mFam mTyp (SFEFamilyState.ofTyped κ) _ rfl
    (fun q s => ?_) (Z κ z)
  let s' : SFEState n (BitString (wIn κ)) := s
  let pureR : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n) × SFEFamilyState n →
      ProbOracleComp OracleSpec.empty _ := pure
  have hfold (x : SFEInput (List Bool)) :
      (match x with
        | .input v => if v.length = wIn κ then some (.input (BitString.ofList (wIn κ) v)) else none
        | .query => some .query) = sfeInputToTyped (wIn κ) x := rfl
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · have h := input_ofTyped_toTyped wIn wOut C κ i x s'
    simp only [hfold]
    cases hx : sfeInputToTyped (wIn κ) x with
    | none =>
      rw [hx] at h
      by_cases hi : i ∈ Cset
      · simp only [mFam, corruptRouter_handle_inl_of_mem Cset _ hi]
        rfl
      · simp only [mFam, corruptRouter_handle_inl_of_notMem Cset _ hi]
        exact congrArg pure h
    | some x' =>
      rw [hx] at h
      rw [Machine.runFrom_map, Machine.runFrom_query]
      by_cases hi : i ∈ Cset
      · simp only [mFam, mTyp, corruptRouter_handle_inl_of_mem Cset _ hi]
        rfl
      · simp only [mFam, mTyp, corruptRouter_handle_inl_of_notMem Cset _ hi]
        exact congrArg pure h
  · have h := input_ofTyped_toTyped wIn wOut C κ i x s'
    simp only [hfold]
    cases hx : sfeInputToTyped (wIn κ) x with
    | none =>
      rw [hx] at h
      by_cases hi : i ∈ Cset
      · simp only [mFam, corruptRouter_handle_inr_inl_of_mem Cset _ hi]
        exact congrArg (fun p => pureR (.inl p.1, p.2)) h
      · simp only [mFam, corruptRouter_handle_inr_inl_of_notMem Cset _ hi]
        rfl
    | some x' =>
      rw [hx] at h
      rw [Machine.runFrom_map, Machine.runFrom_query]
      by_cases hi : i ∈ Cset
      · simp only [mFam, mTyp, corruptRouter_handle_inr_inl_of_mem Cset _ hi]
        exact congrArg (fun p => pureR (.inl p.1, p.2)) h
      · simp only [mFam, mTyp, corruptRouter_handle_inr_inl_of_notMem Cset _ hi]
        rfl
  · dsimp only
    rw [Machine.runFrom_map, Machine.runFrom_query]
    simp only [mFam, mTyp, corruptRouter_handle_inr_inr]
    exact congrArg (fun p => pureR (.inr p.1, p.2)) (SFEFamilyState.backdoor_ofTyped κ bq s')

private theorem sfeToTypedEnv_ofTypedEnv {n wIn wOut : ℕ}
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (RoutedNetQ n (SFEInput (BitString wIn)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (BitString wOut)) (SFEBackdoorReply n))) :
    sfeToTypedEnv wIn wOut (sfeOfTypedEnv Z) = Z := by
  let decO : Option (SFEOutput (List Bool)) → Option (SFEOutput (BitString wOut))
    | none => none
    | some .aborted => some .aborted
    | some (.output v) => if v.length = wOut then some (.output (BitString.ofList wOut v)) else none
  have hdecO : ∀ o : Option (SFEOutput (BitString wOut)),
      decO (o.map sfeOutputOfBitString) = o := by
    rintro (_ | (_ | v))
    · rfl
    · simp [decO, sfeOutputOfBitString, BitString.ofList_ofFn]
    · rfl
  have hdecR : ∀ r : RoutedNetR (SFEOutput (BitString wOut)) (SFEBackdoorReply n),
      Sum.map decO _root_.id (Sum.map (Option.map sfeOutputOfBitString) _root_.id r) = r := by
    rintro (o | b)
    · exact congrArg Sum.inl (hdecO o)
    · rfl
  have hto : ∀ x : SFEInput (BitString wIn),
      (match sfeInputOfBitString x with
        | .input v => if v.length = wIn then some (.input (BitString.ofList wIn v)) else none
        | .query => some .query) = some x := by
    rintro (v | _) <;> simp [sfeInputOfBitString, BitString.ofList_ofFn]
  funext κ z
  dsimp only [sfeToTypedEnv, sfeOfTypedEnv]
  rw [ProbOracleComp.simulate_simulate]
  refine Eq.trans (congrArg (ProbOracleComp.simulate · (Z κ z)) (funext fun q => ?_))
    (ProbOracleComp.simulate_query_self (Z κ z))
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq) <;>
    simp only [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, hto, Functor.map_map] <;>
    exact Eq.trans (congrArg (· <$> _) (funext fun r =>
      by first | exact hdecO r | exact hdecR r)) (id_map _)

/-- **Exact fixed-`κ` execution bridge (lifted typed environments):** every fixed-width `BitString`
environment `Z` (such as `honestSFEEnv` or `abortSFEEnv`) achieves the exact same execution
distribution against `fsfeCircuitFamily` via `sfeOfTypedEnv Z` as against
`fsfe (MPC.circuitFunctionality n (wIn κ) (wOut κ) (C κ))`. -/
theorem eval_exec_fsfeCircuitFamily_ofTyped (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (Cset : Finset (Fin n)) (κ : ℕ)
    (Z : Environment n (SFEInput (BitString (wIn κ))) (SFEOutput (BitString (wOut κ)))
      (RoutedNetQ n (SFEInput (BitString (wIn κ))) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (BitString (wOut κ))) (SFEBackdoorReply n)))
    (z : List Bool) :
    (exec (fsfeCircuitFamily n wIn wOut C).toProtocol (dummyAdversary n _ _) Cset
        (sfeOfTypedEnv Z) κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality n (wIn κ) (wOut κ) (C κ))).toProtocol
        (dummyAdversary n _ _) Cset Z κ z).eval := by
  rw [eval_exec_fsfeCircuitFamily_eq_fsfe, sfeToTypedEnv_ofTypedEnv]

/-! ### Explicit binary word ports and computable state codec -/

/-- Total binary word port for single-party `SFEInput (List Bool)` / `SFEOutput (List Bool)`
messages, encoding both as `Option (List Bool)` under `encSilentOption encBits` (`.query` and
`.aborted` as `[]`, `.input v` and `.output v` as `true :: v`). -/
@[expose] def sfeFamilyInputPort :
    WordPort (SFEInput (List Bool)) (SFEOutput (List Bool)) :=
  WordPort.ofEquiv (sfeInputEquiv (List Bool)) (Decoder.option Decoder.bits)
    (sfeOutputEquiv (List Bool)) (Decoder.option Decoder.bits)

/-- Total binary party word port for `fsfeCircuitFamily` over `n ≥ 1` parties (`[NeZero n]`),
wrapping `sfeFamilyInputPort` with `WordPort.party` (unary `Fin n` party index). -/
abbrev sfeFamilyPartyPort (n : ℕ) [NeZero n] :
    WordPort (Fin n × SFEInput (List Bool)) (Option (SFEOutput (List Bool))) :=
  WordPort.party sfeFamilyInputPort

/-- Total binary routed ideal-network word port for `fsfeCircuitFamily` over `n ≥ 1` parties,
combining `sfeFamilyPartyPort n` with the existing `sfeBackPort n`. -/
abbrev sfeFamilyIdealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) :=
  WordPort.sum (sfeFamilyPartyPort n) (sfeBackPort n)

/-- Exact encoded bit length of a `sfeFamilyPartyPort n` reply: `0` on `none`, `1` on
`some .aborted`, and `v.length + 2` on `some (.output v)`. -/
theorem length_sfeFamilyPartyPort_reply (n : ℕ) [NeZero n]
    (r : Option (SFEOutput (List Bool))) :
    ((sfeFamilyPartyPort n).reply r).length =
      match r with
      | none => 0
      | some .aborted => 1
      | some (.output v) => v.length + 2 := by
  rcases r with _ | (_ | _) <;>
    simp [sfeFamilyPartyPort, WordPort.party, sfeFamilyInputPort, WordPort.ofEquiv,
      WordPort.ofDecoder, sfeOutputEquiv]

/-- Computable binary encoding and total polynomial-time decoder for `SFEState n (List Bool)` in
field order `(inputs, delivered, aborted)`: canonical-order framed `encFinFn n
(encSilentOption encBits)` for `inputs`, raw `n`-bit `encBitString n` for `delivered`, and
`encBool` for `aborted`. -/
dec_structure encSFEBitsState sfeBitsStateDecoder (n : ℕ) : SFEState n (List Bool) where
  inputs : (Decoder.finFn n (Decoder.option Decoder.bits)),
  delivered : (Decoder.bitString n),
  aborted : Decoder.bool

/-- Computable binary encoding and total polynomial-time decoder for `SFEFamilyState n` in field
order `(secParam, sfe)`: framed unary `encUnary` for `secParam` followed by `encSFEBitsState n`
for `sfe`. -/
dec_structure encSFEFamilyState sfeFamilyStateDecoder (n : ℕ) : SFEFamilyState n where
  secParam : Decoder.unary,
  sfe : (sfeBitsStateDecoder n)

private theorem length_encSFEFamilyState (n : ℕ) (s : SFEFamilyState n) :
    (encSFEFamilyState n s).length =
      2 * s.secParam + 2 * (encFinFn n (encSilentOption encBits) s.sfe.inputs).length +
        2 * n + 4 := by
  simp only [encSFEFamilyState_apply, encSFEFamilyStateFields, encSFEBitsState_apply,
    encSFEBitsStateFields, length_encProd, encUnary_apply, List.length_replicate,
    encBitString_apply, List.length_ofFn, encBool_apply, List.length_singleton]
  omega

/-- Every `SFEFamilyState.Valid wIn κ` state encodes under `encSFEFamilyState n` in at most
`2 * κ + 4 * n * wIn κ + 8 * n + 4` bits (in particular, `O(κ + n * wIn κ)` and polynomial in `κ`
whenever `wIn` is polynomially bounded). -/
theorem length_encSFEFamilyState_le_of_valid {n : ℕ} {wIn : ℕ → ℕ} {κ : ℕ}
    {s : SFEFamilyState n} (hs : s.Valid wIn κ) :
    (encSFEFamilyState n s).length ≤ 2 * κ + 4 * n * wIn κ + 8 * n + 4 := by
  have hin : (encFinFn n (encSilentOption encBits) s.sfe.inputs).length ≤
      n * (2 * (wIn κ + 1) + 1) :=
    length_encFinFn_le n (encSilentOption encBits) s.sfe.inputs fun i => by
      cases hi : s.sfe.inputs i with
      | none => simp
      | some v => simp [hs.inputs_length i v hi]
  rw [length_encSFEFamilyState, hs.secParam_eq]
  have hmul : 2 * (n * (2 * (wIn κ + 1) + 1)) = 4 * n * wIn κ + 6 * n := by
    ring
  omega

private theorem length_encSFEFamilyState_input_le {n : ℕ} [NeZero n] (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (q : Fin n × SFEInput (List Bool)) (s : SFEFamilyState n) :
    (encSFEFamilyState n (SFEFamilyState.input wIn wOut C q.1 q.2 s).2).length ≤
      (encSFEFamilyState n s).length + 4 * ((sfeFamilyPartyPort n).query q).length := by
  rcases q with ⟨i, (v | _)⟩
  · dsimp only [SFEFamilyState.input, SFEState.input]
    split_ifs
    · have hupd := length_encFinFn_update_le (encSilentOption encBits) s.sfe.inputs i (some v)
        (growth := v.length + 1) (by simp)
      have hv : (sfeFamilyInputPort.query (.input v)).length = v.length + 1 := rfl
      have hq : v.length + 1 ≤ ((sfeFamilyPartyPort n).query (i, .input v)).length := by
        change _ ≤ (encProd (encFinEnum (Fin n)) sfeFamilyInputPort.query (i, .input v)).length
        enc_len [hv]
      simp only [length_encSFEFamilyState]
      omega
    all_goals exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _

private theorem length_encSFEFamilyState_backdoor {n : ℕ} (q : SFEBackdoor n)
    (s : SFEFamilyState n) :
    (encSFEFamilyState n (SFEFamilyState.backdoor q s).2).length =
      (encSFEFamilyState n s).length := by
  cases q with
  | query => rfl
  | deliver _ =>
    dsimp only [SFEFamilyState.backdoor, SFEState.backdoor]
    split_ifs <;> simp only [length_encSFEFamilyState]
  | abort => simp only [SFEFamilyState.backdoor, SFEState.backdoor, length_encSFEFamilyState]

/-! ### Uniform strict-PPT certificate (no `of_finite` on states, circuits, or status replies) -/

section PolyTime

open ComputableInPolyTime

private theorem computable_wOut_of_code (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    ComputableInPolyTime wOut encUnary encUnary := by
  have hlen : ComputableInPolyTime (fun κ => (C κ).code.2.length) encUnary encUnary := by
    have houts := hC.snd'
    realize_ppt
  refine ((unary_div_const n).comp hlen).of_enc_eq fun κ => congrArg encUnary ?_
  simp only [Function.comp_apply, Circuit.code, List.length_ofFn,
    Nat.mul_div_right _ (NeZero.pos n)]

private theorem computable_bitString_apply {n : ℕ} {α : Type} {encIn : α ↪ List Bool}
    {f : α → Fin n → Bool} {idx : α → Fin n}
    (hf : ComputableInPolyTime f encIn (encBitString n))
    (hidx : ComputableInPolyTime idx encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => f a (idx a)) encIn encBool := by
  have hraw : ComputableInPolyTime (fun a => List.ofFn (f a)) encIn encBits :=
    hf.of_enc_eq fun _ => rfl
  exact (listGetDWithInput (bitsToList.comp hraw) (finVal hidx) false).of_enc_eq fun a =>
    congrArg encBool (by simp [List.getD_eq_getElem?_getD])

private theorem computable_bitString_update_true {n : ℕ} {α : Type} {encIn : α ↪ List Bool}
    {f : α → Fin n → Bool} {idx : α → Fin n}
    (hf : ComputableInPolyTime f encIn (encBitString n))
    (hidx : ComputableInPolyTime idx encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => Function.update (f a) (idx a) true) encIn (encBitString n) := by
  have hlist := ofFn fun j : Fin n =>
    ((const j).decide_eq' hidx).ite' (const true) (computable_bitString_apply hf (const j))
  refine (listToBits.comp hlist).of_enc_eq fun a => ?_
  change List.ofFn _ = List.ofFn _
  congr 1
  funext j
  by_cases h : j = idx a <;> simp [h]

private theorem computable_sfe_submitted {n : ℕ} {α : Type} {encIn : α ↪ List Bool}
    {ins : α → Fin n → Option (List Bool)}
    (hins : ComputableInPolyTime ins encIn (encFinFn n (encSilentOption encBits))) :
    ComputableInPolyTime (fun a i => (ins a i).isSome) encIn (encBitString n) := by
  have hmap : ComputableInPolyTime (fun a => (List.ofFn (ins a)).map Option.isSome)
      encIn encBits :=
    mapToBitsWithInput (ofFn_finFn hins) (snd encIn (encSilentOption encBits)).optionIsSome
  refine hmap.of_enc_eq fun a => ?_
  change List.ofFn (fun i => (ins a i).isSome) = (List.ofFn (ins a)).map Option.isSome
  rw [List.map_ofFn]
  rfl

private theorem computable_sfeFamily_mk {n : ℕ} {α : Type} {encIn : α ↪ List Bool}
    {s : α → SFEFamilyState n} {ins : α → Fin n → Option (List Bool)}
    {del : α → Fin n → Bool} {ab : α → Bool}
    (hs : ComputableInPolyTime s encIn (encSFEFamilyState n))
    (hins : ComputableInPolyTime ins encIn (encFinFn n (encSilentOption encBits)))
    (hdel : ComputableInPolyTime del encIn (encBitString n))
    (hab : ComputableInPolyTime ab encIn encBool) :
    ComputableInPolyTime (fun a => SFEFamilyState.mk (s a).secParam ⟨ins a, del a, ab a⟩)
      encIn (encSFEFamilyState n) :=
  encSFEFamilyState_mk_polyTime n (encSFEFamilyState_secParam_polyTime n hs)
    (encSFEBitsState_mk_polyTime n hins hdel hab)

private theorem computable_sfe_allSubmitted {n : ℕ} {α : Type} {encIn : α ↪ List Bool}
    {t : α → SFEState n (List Bool)}
    (ht : ComputableInPolyTime t encIn (encSFEBitsState n)) :
    ComputableInPolyTime (fun a => (t a).allSubmitted) encIn encBool := by
  have hins := encSFEBitsState_inputs_polyTime n ht
  have hall : ComputableInPolyTime (fun a => (List.ofFn (t a).inputs).all Option.isSome)
      encIn encBool :=
    allWithInput (ofFn_finFn hins) (snd encIn (encSilentOption encBits)).optionIsSome
  refine hall.of_enc_eq fun a => congrArg encBool ?_
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true, List.mem_ofFn, SFEState.allSubmitted]

private theorem computable_circuitFamilyEval {n : ℕ} {α : Type} {encIn : α ↪ List Bool}
    {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {s : α → SFEFamilyState n} {idx : α → Fin n}
    (hs : ComputableInPolyTime s encIn (encSFEFamilyState n))
    (hidx : ComputableInPolyTime idx encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime
      (fun a => circuitFamilyEval n (wIn (s a).secParam) (wOut (s a).secParam) (C (s a).secParam)
        (fun j => ((s a).sfe.inputs j).getD []) (idx a))
      encIn encBits := by
  have hκ := encSFEFamilyState_secParam_polyTime n hs
  have hins := ofFn_finFn (encSFEBitsState_inputs_polyTime n (encSFEFamilyState_sfe_polyTime n hs))
  have hwords : ComputableInPolyTime
      (fun a => (List.ofFn (s a).sfe.inputs).map fun o => o.getD [])
      encIn (encList encBits) := by realize_ppt
  have hflat : ComputableInPolyTime
      (fun a => (List.ofFn fun j => ((s a).sfe.inputs j).getD []).flatten) encIn encBits :=
    (bitsFlatten hwords).of_enc_eq fun a => by
      simp only [encBits_apply, List.map_ofFn, Function.comp_def]
  have heval := Cslib.Complexity.computableInPolyTime_evalCircuitOutputs (hC.comp hκ) hflat
  have hi := finVal hidx
  have hw : ComputableInPolyTime (fun a => wOut (s a).secParam) encIn encUnary := hwOut.comp hκ
  exact bitsTakeWithInput (bitsDropWithInput heval (by realize_ppt)) hw

private theorem computable_sfeFamily_query {n : ℕ} [NeZero n] {α : Type} {encIn : α ↪ List Bool}
    {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {s : α → SFEFamilyState n} {idx : α → Fin n}
    (hs : ComputableInPolyTime s encIn (encSFEFamilyState n))
    (hidx : ComputableInPolyTime idx encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime
      (fun a => (SFEFamilyState.input wIn wOut C (idx a) .query (s a)).1)
      encIn (sfeFamilyPartyPort n).reply := by
  have ht := encSFEFamilyState_sfe_polyTime n hs
  have hdel := computable_bitString_apply (encSFEBitsState_delivered_polyTime n ht) hidx
  have hout := (optionSome (encSilentOption encBits)).comp
    ((optionSome encBits).comp (computable_circuitFamilyEval hwOut hC hs hidx))
  refine (hdel.ite' ((computable_sfe_allSubmitted ht).ite' hout (const none))
    ((encSFEBitsState_aborted_polyTime n ht).ite' (const (some none)) (const none))).of_enc_eq
    fun a => ?_
  dsimp only [SFEFamilyState.input, SFEState.partyOutput, SFEState.eval?]
  cases (s a).sfe.delivered (idx a)
  · cases (s a).sfe.aborted <;> rfl
  · by_cases hsome : ∀ j : Fin n, ((s a).sfe.inputs j).isSome
    · have hget : (fun j => ((s a).sfe.inputs j).getD []) =
          fun j => ((s a).sfe.inputs j).get (hsome j) := funext fun j => by
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsome j)
        simp [hv]
      rw [dite_eq_left hsome, (SFEState.allSubmitted_eq_true _).mpr hsome]
      simp only [↓reduceIte, Option.map_some, Function.comp_apply, hget]
      rfl
    · have ha := Bool.eq_false_iff.mpr fun h => hsome ((SFEState.allSubmitted_eq_true _).mp h)
      rw [dite_eq_right hsome, ha]
      rfl

private theorem computable_sfeFamily_submit {n : ℕ} {α : Type} {encIn : α ↪ List Bool}
    {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hwIn : ComputableInPolyTime wIn encUnary encNat)
    {s : α → SFEFamilyState n} {idx : α → Fin n} {val : α → List Bool}
    (hs : ComputableInPolyTime s encIn (encSFEFamilyState n))
    (hidx : ComputableInPolyTime idx encIn (encFinEnum (Fin n)))
    (hval : ComputableInPolyTime val encIn encBits) :
    ComputableInPolyTime
      (fun a => (SFEFamilyState.input wIn wOut C (idx a) (.input (val a)) (s a)).2)
      encIn (encSFEFamilyState n) := by
  have ht := encSFEFamilyState_sfe_polyTime n hs
  have hins := encSFEBitsState_inputs_polyTime n ht
  have hlen : ComputableInPolyTime (fun a => decide ((val a).length = wIn (s a).secParam))
      encIn encBool := by realize_ppt
  have hsome : ComputableInPolyTime (fun a => some (val a)) encIn (encSilentOption encBits) := by
    realize_ppt
  have hupd := computable_sfeFamily_mk hs (finFn_update hins hidx hsome)
    (encSFEBitsState_delivered_polyTime n ht) (encSFEBitsState_aborted_polyTime n ht)
  refine (hlen.ite' ((finFn_apply' hins hidx).optionIsNone.ite' hupd hs) hs).of_enc_eq fun a =>
    congrArg (encSFEFamilyState n) ?_
  dsimp only [SFEFamilyState.input, SFEState.input]
  by_cases h : (val a).length = wIn (s a).secParam <;>
    cases ((s a).sfe.inputs (idx a)).isNone <;> simp [h]

private theorem computable_sfeFamily_deliver {n : ℕ} {α : Type} {encIn : α ↪ List Bool}
    {s : α → SFEFamilyState n} {idx : α → Fin n}
    (hs : ComputableInPolyTime s encIn (encSFEFamilyState n))
    (hidx : ComputableInPolyTime idx encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => (SFEFamilyState.backdoor (.deliver (idx a)) (s a)).2)
      encIn (encSFEFamilyState n) := by
  have ht := encSFEFamilyState_sfe_polyTime n hs
  have hdel := computable_sfeFamily_mk hs (encSFEBitsState_inputs_polyTime n ht)
    (computable_bitString_update_true (encSFEBitsState_delivered_polyTime n ht) hidx)
    (encSFEBitsState_aborted_polyTime n ht)
  refine ((computable_sfe_allSubmitted ht).ite'
    ((encSFEBitsState_aborted_polyTime n ht).ite' hs hdel) hs).of_enc_eq fun a =>
    congrArg (encSFEFamilyState n) ?_
  dsimp only [SFEFamilyState.backdoor, SFEState.backdoor]
  by_cases h1 : (s a).sfe.allSubmitted = true <;> by_cases h2 : (s a).sfe.aborted = true <;>
    simp [h1, h2]

private theorem computable_sfeFamilyState_input (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hwIn : ComputableInPolyTime wIn encUnary encNat)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    ComputableInPolyTime
      (fun p : (Fin n × SFEInput (List Bool)) × SFEFamilyState n =>
        Function.uncurry (SFEFamilyState.input wIn wOut C) p.1 p.2)
      (encProd (sfeFamilyPartyPort n).query (encSFEFamilyState n))
      (encProd (sfeFamilyPartyPort n).reply (encSFEFamilyState n)) := by
  let encIn := encProd (sfeFamilyPartyPort n).query (encSFEFamilyState n)
  have hq : ComputableInPolyTime Prod.fst encIn
      (encProd (encFinEnum (Fin n)) sfeFamilyInputPort.query) := by realize_ppt
  have hs : ComputableInPolyTime Prod.snd encIn (encSFEFamilyState n) := by realize_ppt
  have hopt : ComputableInPolyTime (fun ((_, x), _) => sfeInputEquiv (List Bool) x)
      encIn (encSilentOption encBits) := hq.snd'.of_enc_eq fun _ => rfl
  have hquery := (computable_sfeFamily_query (computable_wOut_of_code n hC) hC hs hq.fst').prod hs
  have hsub := computable_sfeFamily_submit (wOut := wOut) (C := C) hwIn
    (hs.comp (fst encIn encBits)) (hq.fst'.comp (fst encIn encBits)) (snd encIn encBits)
  refine (optionElimWithInput
    (body := fun ((i, _), s) v => (none, (SFEFamilyState.input wIn wOut C i (.input v) s).2))
    hopt hquery ((const (encOut := (sfeFamilyPartyPort n).reply) none).prod hsub)).of_enc_eq
    fun ⟨⟨_, x⟩, _⟩ => congrArg _ ?_
  cases x with
  | query => rfl
  | input _ =>
    simp only [Function.uncurry, sfeInputEquiv, Equiv.coe_fn_mk, Option.elim_some,
      SFEFamilyState.input, SFEState.input]
    split_ifs <;> rfl

private theorem computable_sfeFamilyState_backdoor (n : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun p : SFEBackdoor n × SFEFamilyState n => SFEFamilyState.backdoor p.1 p.2)
      (encProd (sfeBackPort n).query (encSFEFamilyState n))
      (encProd (sfeBackPort n).reply (encSFEFamilyState n)) := by
  let encIn := encProd (sfeBackPort n).query (encSFEFamilyState n)
  let encR := (sfeBackPort n).reply
  have hs : ComputableInPolyTime Prod.snd encIn (encSFEFamilyState n) := by realize_ppt
  have ht := encSFEFamilyState_sfe_polyTime n hs
  have hopt : ComputableInPolyTime (fun p => sfeBackdoorEquiv n p.1) encIn
      (encSilentOption (encSilentOption (encFinEnum (Fin n)))) :=
    (fst _ _).of_enc_eq fun p => (sfeBackPort_query_apply n p.1).symm
  have hstat : ComputableInPolyTime (fun p => SFEBackdoorReply.status p.2.sfe.status) encIn encR :=
    ((optionSome _).comp ((computable_sfe_submitted (encSFEBitsState_inputs_polyTime n ht)).prod
      ((encSFEBitsState_delivered_polyTime n ht).prod
        (encSFEBitsState_aborted_polyTime n ht)))).of_enc_eq fun p =>
      sfeBackPort_reply_status n p.2.sfe.status
  have hsM := hs.comp (fst encIn (encSilentOption (encFinEnum (Fin n))))
  have habort : ComputableInPolyTime (fun ((_, s), _) =>
      ({ secParam := s.secParam, sfe := { s.sfe with aborted := true } } : SFEFamilyState n))
      (encProd encIn (encSilentOption (encFinEnum (Fin n)))) (encSFEFamilyState n) := by realize_ppt
  have hdel := computable_sfeFamily_deliver (hsM.comp (fst _ (encFinEnum (Fin n)))) (snd _ _)
  have hinner := optionElimWithInput
    (body := fun ((_, s), _) i => (SFEFamilyState.backdoor (.deliver i) s).2)
    (snd _ _) habort hdel
  refine (optionElimWithInput
    (body := fun (_, s) o => (SFEBackdoorReply.ack,
      o.elim (SFEFamilyState.backdoor .abort s).2
        fun i => (SFEFamilyState.backdoor (.deliver i) s).2))
    hopt (hstat.prod hs) ((const (encOut := encR) .ack).prod hinner)).of_enc_eq
    fun ⟨q, s⟩ => congrArg _ ?_
  cases q with
  | query | abort => rfl
  | deliver _ =>
    simp only [sfeBackdoorEquiv, Equiv.coe_fn_mk, Option.elim_some, SFEFamilyState.backdoor,
      SFEState.backdoor]
    split_ifs <;> rfl

end PolyTime

/-- **Uniform strict-PPT certificate for `fsfeCircuitFamily`:** for every fixed `n ≥ 1`
(`[NeZero n]`), whenever `wIn` is polynomial-time computable from unary `κ` to binary `encNat` and
`κ ↦ (C κ).code` is polynomial-time computable from unary `κ` to `Boolean.encCode`,
`fsfeCircuitFamily n wIn wOut C` is uniform strict PPT over `(sfeFamilyPartyPort n, sfeBackPort n)`
in the static-corruption, pull-based word-port UC model (no `of_finite` or `Decoder.finite` on
states, circuits, or status replies; not ITM UC [Canetti2020]). Unary polynomial-time computability
of `wOut` is derived automatically from `hC` and `n ≥ 1` via `(C κ).code.2.length = n * wOut κ`. -/
theorem fsfeCircuitFamily_isPPT (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encNat)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (fsfeCircuitFamily n wIn wOut C).IsPPT (sfeFamilyPartyPort n) (sfeBackPort n) := by
  let party := sfeFamilyPartyPort n
  refine ⟨{
    stateCodec := WordCodec.ofDecoder (sfeFamilyStateDecoder n)
    init := isPPTOn_iff_encoded.mp (encSFEFamilyState_mk_polyTime n
      (ComputableInPolyTime.fst encUnary (encFinite (Finset (Fin n))))
      (ComputableInPolyTime.const ({} : SFEState n (List Bool)))).isPPTOn
    onInput := IdealFunctionality.wordStep_isPPTOn (sfeFamilyStateDecoder n)
      (fun p : (Fin n × SFEInput (List Bool)) × SFEFamilyState n =>
        Function.uncurry (SFEFamilyState.input wIn wOut C) p.1 p.2)
      (Function.uncurry (fsfeCircuitFamily n wIn wOut C).onInput)
      (fun _ _ => rfl) (computable_sfeFamilyState_input n hwIn hC)
    onBackdoor := IdealFunctionality.wordStep_isPPTOn (sfeFamilyStateDecoder n)
      (fun p : SFEBackdoor n × SFEFamilyState n => SFEFamilyState.backdoor p.1 p.2)
      (fsfeCircuitFamily n wIn wOut C).onBackdoor (fun _ _ => rfl)
      (computable_sfeFamilyState_backdoor n)
    normalize := (sfeFamilyStateDecoder n).computableInPolyTime.encoding_comp
    growth := fun req => 4 * (party.query (party.queryDecoder.decode req)).length
    growth_poly := (PolyBounded.const 4).mul
      party.queryDecoder.computableInPolyTime.polyBounded_length
    preserve_onInput := fun _ (s : SFEFamilyState n) result hres => by
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
      exact length_encSFEFamilyState_input_le wIn wOut C _ s
    preserve_onBackdoor := fun _ (s : SFEFamilyState n) result hres => by
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
      exact (length_encSFEFamilyState_backdoor _ s).le.trans (Nat.le_add_right _ _) }⟩

/-! ### Reachable reply-length bounds and global `Machine.IsReplyBounded` boundary -/

private theorem length_party_reply_input_le {n : ℕ} [NeZero n] (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (i : Fin n) (x : SFEInput (List Bool)) (s : SFEFamilyState n) :
    ((sfeFamilyPartyPort n).reply (SFEFamilyState.input wIn wOut C i x s).1).length ≤
      wOut s.secParam + 2 := by
  rw [length_sfeFamilyPartyPort_reply]
  cases x with
  | input v =>
    dsimp only [SFEFamilyState.input, SFEState.input]
    split_ifs <;> simp
  | query =>
    dsimp only [SFEFamilyState.input, SFEState.partyOutput, SFEState.eval?]
    split_ifs <;> simp [length_circuitFamilyEval]

/-- Reachable reply-length bound for statically routed `fsfeCircuitFamily`: starting from any state
`s0` (in particular `{ secParam := κ }` from `init κ Cset`), every supported reply along any caller
program fits in `max (wOut s0.secParam + 2) (4 * n + 8) + 1` bits. -/
theorem fsfeCircuitFamily_repliesFitOn (n : ℕ) [NeZero n] (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ b : ℕ) (Cset : Finset (Fin n)) {α State : Type}
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp
      (protocolSpec n (SFEInput (List Bool)) (SFEOutput (List Bool))
        (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
        (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n))) α)
    (s0 : SFEFamilyState n) (sO : State) :
    RepliesFitOn (corruptRouter Cset ((fsfeCircuitFamily n wIn wOut C).toProtocol κ Cset))
      WordInterface.empty
      (WordInterface.protocol (sfeFamilyPartyPort n) (sfeFamilyIdealNetPort n))
      b (max (wOut s0.secParam + 2) (4 * n + 8) + 1) oracle prog s0 sO := by
  let m := corruptRouter Cset ((fsfeCircuitFamily n wIn wOut C).toProtocol κ Cset)
  refine RepliesFitOn.of_inv m WordInterface.empty
    (WordInterface.protocol (sfeFamilyPartyPort n) (sfeFamilyIdealNetPort n))
    b (max (wOut s0.secParam + 2) (4 * n + 8) + 1)
    (fun s : SFEFamilyState n => s.secParam = s0.secParam)
    (fun q s y hs hy => ?_) oracle prog s0 rfl sO
  dsimp only [m] at hy
  let s' : SFEFamilyState n := s
  have hs' : s'.secParam = s0.secParam := hs
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · by_cases hi : i ∈ Cset
    · rw [corruptRouter_handle_inl_of_mem Cset _ hi] at hy
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      exact ⟨by simp [WordInterface.protocol, WordInterface.sum, WordInterface.net,
        length_sfeFamilyPartyPort_reply], hs'⟩
    · rw [corruptRouter_handle_inl_of_notMem Cset _ hi] at hy
      change y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
        (ProbOracleComp.sample (pure (SFEFamilyState.input wIn wOut C i x s')))) at hy
      rw [ProbOracleComp.sample_pure] at hy
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      have hr := length_party_reply_input_le wIn wOut C i x s'
      rw [hs'] at hr
      refine ⟨?_, (input_secParam wIn wOut C i x s').trans hs'⟩
      dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net]
      omega
  · by_cases hi : i ∈ Cset
    · rw [corruptRouter_handle_inr_inl_of_mem Cset _ hi] at hy
      change y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
        (pure (Sum.inl (SFEFamilyState.input wIn wOut C i x s').1,
          (SFEFamilyState.input wIn wOut C i x s').2))) at hy
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      have hr := length_party_reply_input_le wIn wOut C i x s'
      rw [hs'] at hr
      refine ⟨?_, (input_secParam wIn wOut C i x s').trans hs'⟩
      change (encSum (sfeFamilyPartyPort n).reply (sfeBackPort n).reply (Sum.inl _)).length ≤ _
      enc_len
    · rw [corruptRouter_handle_inr_inl_of_notMem Cset _ hi] at hy
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      refine ⟨?_, hs'⟩
      change (encSum (sfeFamilyPartyPort n).reply (sfeBackPort n).reply (Sum.inl none)).length ≤ _
      enc_len [length_sfeFamilyPartyPort_reply]
  · rw [corruptRouter_handle_inr_inr] at hy
    change y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (pure (Sum.inr (SFEFamilyState.backdoor bq s').1,
        (SFEFamilyState.backdoor bq s').2))) at hy
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    have hr := length_sfeBackPort_reply_le n (SFEFamilyState.backdoor bq s').1
    refine ⟨?_, (backdoor_secParam bq s').trans hs'⟩
    change (encSum (sfeFamilyPartyPort n).reply (sfeBackPort n).reply (Sum.inr _)).length ≤ _
    enc_len

/-- Uniform `Computational.ReplyCap` for statically routed `fsfeCircuitFamily` whenever `wOut` is
polynomially bounded, for every corruption set `Cset` and every environment `Z` (directly
discharging `Computational.ProtocolCap` and `isPPT_exec_of_reachable`). -/
theorem fsfeCircuitFamily_replyCap (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwOut : PolynomiallyBounded wOut) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n))) :
    Computational.ReplyCap
      (fun κ set => corruptRouter set ((fsfeCircuitFamily n wIn wOut C).toProtocol κ set))
      WordInterface.empty (sfeFamilyPartyPort n) (sfeFamilyIdealNetPort n) Cset Z := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hwOut
  let cap : EnvParam → ℕ := fun e => max (c * (e.secParam + 1) ^ d + 2) (4 * n + 8) + 1
  refine ⟨cap, by realize_ppt [cap], fun e _ oracle sO s0 hs0 => ?_⟩
  have hs0' : s0 = ({ secParam := e.secParam } : SFEFamilyState n) :=
    (PMF.mem_support_pure_iff _ _).mp hs0
  subst hs0'
  refine (fsfeCircuitFamily_repliesFitOn n wIn wOut C e.secParam e.replyBound Cset oracle
    (Z e.secParam e.aux) { secParam := e.secParam } sO).mono_cap ?_
  have hle := hcd e.secParam
  dsimp only [cap]
  omega

/-- Exact characterization of global (all-state) `Machine.IsReplyBounded` for
`(fsfeCircuitFamily n wIn wOut C).toProtocol`: because `IdealFunctionality.State` is shared across
all `κ` and `onInput` reads `s.secParam` rather than `PPTParam.secParam`, global
`Machine.IsReplyBounded` holds iff `wOut` is uniformly bounded by a constant. For unbounded
polynomially bounded `wOut`, use `fsfeCircuitFamily_replyCap` / `fsfeCircuitFamily_repliesFitOn`. -/
theorem fsfeCircuitFamily_isReplyBounded_iff (n : ℕ) [NeZero n] (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) :
    Machine.IsReplyBounded (fsfeCircuitFamily n wIn wOut C).toProtocol
      WordInterface.empty
      (WordInterface.protocol (sfeFamilyPartyPort n) (sfeBackPort n)) ↔
      ∃ B, ∀ κ, wOut κ ≤ B := by
  constructor
  · rintro ⟨bound, -, hle⟩
    let p : PPTParam n := ⟨0, 0, ∅⟩
    refine ⟨bound p, fun κ => ?_⟩
    let s : SFEFamilyState n :=
      { secParam := κ
        sfe :=
          { inputs := fun _ => some (List.replicate (wIn κ) false)
            delivered := fun _ => true } }
    let out := circuitFamilyEval n (wIn κ) (wOut κ) (C κ)
      (fun _ => List.replicate (wIn κ) false) 0
    have hstep : SFEFamilyState.input wIn wOut C 0 .query s = (some (.output out), s) := by
      simp [SFEFamilyState.input, SFEState.partyOutput, SFEState.eval?, s, out]
    have hmem : (some (.output out), s) ∈
        OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
          ((((fsfeCircuitFamily n wIn wOut C).toProtocol p.secParam p.corrupted).handle
            (.inl (0, .query))).run s)) := by
      change (some (.output out), s) ∈ OracleComp.support
        (ProbOracleComp.lowerWith WordInterface.empty 0
          (ProbOracleComp.sample (pure (SFEFamilyState.input wIn wOut C 0 .query s))))
      rw [hstep, ProbOracleComp.sample_pure, ProbOracleComp.lowerWith_pure]
      simp [OracleComp.support]
    have hlen := hle p (.inl (0, .query)) s (some (.output out), s) hmem
    dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net] at hlen
    rw [length_sfeFamilyPartyPort_reply] at hlen
    dsimp only [out] at hlen
    rw [length_circuitFamilyEval] at hlen
    omega
  · rintro ⟨B, hB⟩
    refine ⟨fun _ => max (B + 2) (4 * n + 8), PolyBounded.const _, fun p q s y hy => ?_⟩
    rcases q with ⟨i, x⟩ | bq
    · change y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        (ProbOracleComp.sample (pure (SFEFamilyState.input wIn wOut C i x s)))) at hy
      rw [ProbOracleComp.sample_pure] at hy
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      have hr := length_party_reply_input_le wIn wOut C i x s
      have hκ := hB s.secParam
      dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net]
      omega
    · change y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        (ProbOracleComp.sample (pure (SFEFamilyState.backdoor bq s)))) at hy
      rw [ProbOracleComp.sample_pure] at hy
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      exact (length_sfeBackPort_reply_le n _).trans (le_max_right _ _)

end Cslib.Crypto.Protocols.UC

end
