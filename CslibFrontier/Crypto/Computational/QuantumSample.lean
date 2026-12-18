/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentInterface
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Execution

/-!
# Quantum tests of classical samples with classical advice

The sample is drawn once. A deterministic polynomial-time function of its encoding
and advice prepares the encoded reply to every read. The bridge theorem requires
the tester to start in the all-zero state and run a single strict oracle-PPT
program. Both its auxiliary input and the preprocessing advice may be arbitrary
polynomial-length strings, fixed independently of the sample. No oracle for either
distribution is supplied.

This definition uses the quantum UC word-machine model. On every well-formed
input the preprocessing equation must hold for every request, including requests
made after earlier observations. Thus reading repeatedly gives no fresh samples.
The clock is polynomial in the total encoded input length. A bound polynomial
in the security parameter alone also requires a polynomial bound on sample lengths.

## Main definitions

* `readOnlyInput` replies to every request with the same typed value.
* `readOnlyTest` evaluates the reader on a single view.
* `HasPolyTimeView` specifies the preprocessing and its classical advice.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto

open Protocols.UC Protocols.UC.Quantum Turing.MultiTapeTM

/-- A classical read-only input to a uniform quantum test. All requests give
the same typed value. No wires cross the input port. -/
def readOnlyInput {ι Y : Type} (y : Y) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty
      (fun _ : ι => Empty) (fun _ => Y) where
  State := Y
  init := pure y
  handle := fun _ s => pure (s, s)

/-- Run a test on a fixed sample. The caller supplies its auxiliary input. -/
def readOnlyTest {ι Y : Type}
    (D : QEnvironmentOn (fun _ (_ : ι) => Empty) (fun _ => Y))
    (k : ℕ) (z : List Bool) (y : Y) : Game :=
  (readOnlyInput y).run (D k z) (D.init k z)

/-- One uniform classical algorithm computes the same reply word for all requests.
It receives the unary security parameter, the advice in its specified encoding,
and the encoded sample. The advice has polynomial length in the parameter but
need not be computable. The encoding need not be injective. Samples with the
same encoding must produce the same encoded reply. -/
def HasPolyTimeView {X Y : ℕ → Type} {ι : Type} (enc : ∀ k, X k → List Bool)
    (port : DepWordInterface (fun k (_ : ι) => Y k)) (view : ∀ k, X k → Y k) : Prop :=
  ∃ (A : Type) (code : A ↪ List Bool) (a : ℕ → A)
    (f : ℕ × A × List Bool → List Bool),
    PolynomiallyBounded (fun k => (code (a k)).length) ∧
    ComputableInPolyTime f (encProd encUnary (encProd code encBits)) encBits ∧
    ∀ k i x, port.reply k i (view k x) = f (k, a k, enc k x)

end Cslib.Crypto
