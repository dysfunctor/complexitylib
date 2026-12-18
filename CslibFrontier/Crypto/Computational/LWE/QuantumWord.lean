/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Crypto.Computational.QuantumSample
public import CslibFrontier.Crypto.Computational.QuantumWord
import CslibFrontier.Crypto.Computational.QuantumSampleBridge

/-!
# Decision LWE against strict-QPT word tests with classical advice

## Main definitions

`NonuniformQPTDecisionLWE` concerns one draw of an encoded augmented matrix.
The `m k` rows share one uniform secret.
The strict clock charges the entire encoded matrix and the advice. A clock polynomial
in the security parameter alone also requires polynomially bounded sample length.

## Main results

* `NonuniformQPTDecisionLWE.readOnly` bounds the advantage of a strict-QPT reader of
  a fixed efficient view of the sampled matrix.
* `NonuniformQPTDecisionLWE.toDecisionLWE` recovers uniform classical security.

Neither implication selects parameters or derives hardness from a worst-case
lattice problem.
-/

public section

namespace Cslib.Crypto

open Protocols.UC Protocols.UC.Quantum Cslib.Probability

/-- Decision LWE for closed strict-QPT word tests with polynomial-length classical
advice and no quantum advice. This assumption is novel to this library. It strengthens
`DecisionLWE` by admitting these tests. It implies `DecisionLWE` by
`NonuniformQPTDecisionLWE.toDecisionLWE`. No converse is claimed.

As in `DecisionLWE`, a draw encodes exactly `m k` equations in row-major order over
the ring of residues modulo `2 ^ w k`, with a uniform secret and independent errors
from the supplied law. The clock charges the whole encoded input including advice.
With no rows or modulus one the laws coincide, as they do for uniform errors.

A heuristic for suitable parameters in growing dimension with polynomially many
rows is that a linear combination cancelling the secret also combines the errors.
Even for small errors, a combination using many independent terms may leave little
detectable bias. Finding a relation that retains bias may be difficult for a fresh
random matrix, which the advice cannot depend on. This motivates the conjecture
but does not address all quantum tests. No worst-case reduction is claimed.
The noise law is unrestricted and each proposed instantiation needs justification. -/
@[expose] def NonuniformQPTDecisionLWE (n m w : ℕ → ℕ)
    (noise : ∀ k, PMF (ZMod (2 ^ w k))) : Prop :=
  NonuniformQPTIndistinguishable (LWE.realEnsemble n m w noise) (LWE.uniformEnsemble n m w)

variable {n m w : ℕ → ℕ} {noise : ∀ k, PMF (ZMod (2 ^ w k))}

/-- Reading an efficiently prepared view of one matrix, even repeatedly, gives
negligible advantage. The uniform strict-QPT reader starts with zeroed wires.
Deterministic preprocessing supplies the same encoded reply to every request.
Both the reader and preprocessing use polynomial-length classical advice fixed
independently of the draw. -/
theorem NonuniformQPTDecisionLWE.readOnly (h : NonuniformQPTDecisionLWE n m w noise)
    {ι : Type} {Y : ℕ → Type} {port : DepWordInterface (fun k (_ : ι) => Y k)}
    {lend : ∀ _ : ℕ, ι → Empty ≃ Fin 0}
    {D : ∀ k, QEnvironmentOn (fun _ (_ : ι) => Empty) (fun _ => Y k)}
    {view : ∀ k, Matrix (Fin (m k)) (Fin (n k + 1)) (ZMod (2 ^ w k)) → Y k}
    {z : ℕ → List Bool}
    (hD : (DepQEnvironmentOn.diagonal D).IsQPT (cardS := fun _ _ => 0) port lend)
    (hz : PolynomiallyBounded (fun k => (z k).length))
    (hv : HasPolyTimeView (fun _ => Matrix.toBinary) port view) :
    Negligible fun k =>
      Game.advantage
        ((LWE.publicMatrixLaw (n k) (m k) (noise k)).bind fun M =>
          readOnlyTest (D k) k (z k) (view k M))
        ((PMF.uniformOfFintype _).bind fun M => readOnlyTest (D k) k (z k) (view k M)) :=
  NonuniformQPTIndistinguishable.readOnly (enc := fun _ => Matrix.toBinary)
    (p := fun k => LWE.publicMatrixLaw (n k) (m k) (noise k))
    (q := fun k => PMF.uniformOfFintype (Matrix (Fin (m k)) (Fin (n k + 1)) (ZMod (2 ^ w k))))
    h hD hz hv

/-- Word-input security also covers every uniform classical strict-PPT test. -/
theorem NonuniformQPTDecisionLWE.toDecisionLWE (h : NonuniformQPTDecisionLWE n m w noise) :
    DecisionLWE n m w noise :=
  (decisionLWE_iff_encoded n m w noise).mpr
    (NonuniformQPTIndistinguishable.toComputationallyIndistinguishable h)

end Cslib.Crypto
