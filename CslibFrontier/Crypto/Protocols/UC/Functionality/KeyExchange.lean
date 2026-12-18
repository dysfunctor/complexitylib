/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution

/-!
# Ideal key exchange

This module defines a two-party ideal key exchange functionality `fke` for the execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean`. If no party is corrupted, the functionality
draws the key from the law `keyGen κ` when it starts. If some party is corrupted, the adversary
chooses the key, once, in the key domain `dom κ`. In both cases the adversary decides when each
party may obtain the key, and a party obtains it at its next activation after that.

## Functionality box (textbook style)

```text
+-----------------------------------------------------------------------------------------+
| Ideal Functionality fke (keyGen : N -> ProbComp (List Bool),                            |
|                          dom : N -> List Bool -> Bool)                                  |
| Parties: 0, 1 : Fin 2. Static corruption C inspected once at init kappa C.              |
| Init:    If C = empty: draw k <- keyGen kappa;                                          |
|            state := { secParam := kappa, external := false, key := some k,              |
|                       req0/req1/out0/out1 := false }.                                   |
|          If C != empty:                                                                 |
|            state := { secParam := kappa, external := true, key := none,                 |
|                       req0/req1/out0/out1 := false }.                                   |
+-----------------------------------------------------------------------------------------+
| Party i -- () (KeState.input i):                                                        |
|   Set req_i := true.  Return key if out_i = true, else none.  (Non-consuming poll.)     |
| Backdoor -- KeBackdoor.status / deliver i / setKey k:                                   |
|   status:    no state change.                                                           |
|   deliver i: if key is some _, set out_i := true; else no-op. (Does not require req_i.) |
|   setKey k:  if external = true, key = none, and dom kappa k = true,                    |
|                set key := some k; else no-op.  (Write-once; ignored when C = empty.)    |
|   Every backdoor query returns post-step request flags (req0, req1).                    |
+-----------------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Model-specific mechanics (pull vs. textbook push)

The functionality is a construction of this library after the key exchange functionality of
Canetti and Krawczyk (*Universally Composable Notions of Key Exchange and Secure Channels*, 2002),
not that definition. The differences are conventions of this library:

* *Eager key sampling at `init`.* When `C = ∅`, `key` is sampled once during `init κ ∅` rather
  than during the exchange, so every post-initialization activation is deterministic.
* *Queried backdoor and non-consuming polling.* Messages are pulled in this execution model. The
  functionality does not notify the adversary; every backdoor query (`status`, `deliver i`,
  `setKey k`) returns the post-step request flags `(req0, req1)`. Each party activation `()` sets
  `req_i := true` and non-consumingly reads `key` once `out_i = true`. Note that `deliver i`
  checks only `key.isSome`, not `req_i`, so the adversary may authorize `out_i := true` before
  party `i` polls.
* *Static corruption.* `C` is read once at `init κ C` to set `external := (C ≠ ∅)`: when any
  party is corrupted, the adversary may set `key` once in `dom κ` via `setKey`.
* *One session, two parties, word keys.* There are no session identifiers and no party identities
  beyond `0 : Fin 2` and `1 : Fin 2`. The key law `keyGen` and key domain `dom` are indexed by
  `secParam`, stored at initialization. Delivery is adversary-scheduled (no built-in liveness).

Multi-session and adaptive-corruption key exchange and push-based extensions are tracked in #8377;
computational key-exchange realizations and polynomial-time certificates are tracked in #11047.

Nothing is proved about the functionality here. It is given by its two step functions on the
state, and it is the ideal key source of the one-time-pad secure channel of
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTPSecureChannel.lean`.

## How to audit this file

See `manual/workflows/uc-tcb-audit.md` for the full UC TCB checklist. The security meaning of any
theorem targeting or consuming `fke` depends on `fke`, `KeState.input`, and `KeState.backdoor`
below (note that `DHKeyExchange` uses its own group-valued `fkeGroup`), together with any
realizing theorem's `Profile` and any companion completeness check (e.g., the honest-run tests in
`CslibFrontierTests.Crypto.UCDHKeyExchange`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.KeState`: the state, with the flag operations `KeState.setReq`,
  `KeState.out` and `KeState.setOut`.
* `Cslib.Crypto.Protocols.UC.fke`: the key exchange functionality, with the steps
  `KeState.input` and `KeState.backdoor`.

## References

* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002: the key exchange functionality.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: the framework.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-- Backdoor queries of `fke`: read the request flags (`status`), let party `i` obtain the key
(`deliver i`), or choose the key (`setKey k`). Every query is answered with the request flags
after it. -/
inductive KeBackdoor : Type
  | status
  | deliver (i : Fin 2)
  | setKey (k : List Bool)
  deriving DecidableEq, Repr

/-- The state of `fke`. -/
structure KeState : Type where
  /-- The security parameter, stored at initialization; it fixes the key domain. -/
  secParam : ℕ
  /-- Whether some party is corrupted, in which case the adversary chooses the key. -/
  external : Bool
  /-- The key, once it is fixed. -/
  key : Option (List Bool)
  /-- Whether party `0` has asked for the key. -/
  req0 : Bool := false
  /-- Whether party `1` has asked for the key. -/
  req1 : Bool := false
  /-- Whether party `0` may obtain the key. -/
  out0 : Bool := false
  /-- Whether party `1` may obtain the key. -/
  out1 : Bool := false
  deriving DecidableEq, Repr

/-- Record that party `i` has asked for the key. -/
def KeState.setReq (s : KeState) (i : Fin 2) : KeState :=
  if i = 0 then { s with req0 := true } else { s with req1 := true }

/-- Whether party `i` may obtain the key. -/
def KeState.out (s : KeState) (i : Fin 2) : Bool :=
  if i = 0 then s.out0 else s.out1

/-- Let party `i` obtain the key. -/
def KeState.setOut (s : KeState) (i : Fin 2) : KeState :=
  if i = 0 then { s with out0 := true } else { s with out1 := true }

/-- The step of `fke` on an activation of party `i`, as a function of the state: the party's
output and the next state. The request is recorded, and the key is returned once the adversary has
let party `i` obtain it. -/
def KeState.input (i : Fin 2) (s : KeState) : Option (List Bool) × KeState :=
  let s₁ : KeState := s.setReq i
  (if s₁.out i then s₁.key else none, s₁)

/-- The step of `fke` on the backdoor query `q`, as a function of the state, for the key domain
`dom`: the request flags after the query and the next state. -/
def KeState.backdoor (dom : ℕ → List Bool → Bool) (q : KeBackdoor) (s : KeState) :
    (Bool × Bool) × KeState :=
  let s₁ : KeState := match q with
    | .status => s
    | .deliver i => if s.key.isSome then s.setOut i else s
    | .setKey k =>
      if s.external && s.key.isNone && dom s.secParam k then { s with key := some k } else s
  ((s₁.req0, s₁.req1), s₁)

/-- Two-party key exchange for the key law `keyGen` and the key domain `dom`: two parties, static
corruption, one key, queried backdoor. If no party is corrupted the key is drawn from `keyGen κ`
at initialization; otherwise the adversary chooses it with `setKey`, once, in `dom κ`. An
activation of party `i` records its request and returns the key if the adversary has issued
`deliver i`, which has an effect only once the key is fixed. Every backdoor reply is the pair of
request flags.

This is a construction of this library after the key exchange functionality of Canetti and
Krawczyk (2002), not that definition: the adversary queries instead of being notified, corruption
is static, and there is a single session between two fixed parties. -/
def fke (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool) :
    IdealFunctionality 2 Unit (List Bool) KeBackdoor (Bool × Bool) where
  State := KeState
  init κ C :=
    if C = ∅ then
      (fun k => ({ secParam := κ, external := false, key := some k } : KeState)) <$> keyGen κ
    else pure { secParam := κ, external := true, key := none }
  onInput i _ s := pure (KeState.input i s)
  onBackdoor q s := pure (KeState.backdoor dom q s)

end Cslib.Crypto.Protocols.UC
