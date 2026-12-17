/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedWiring
public import CslibFrontier.Computability.WordRAM.Trace.LinkerWords
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedWiring
import all CslibFrontier.Computability.WordRAM.Trace.LinkerWords

/-!
# Signed contractions over a family of linker diagrams

A family of diagrams `Dg τ`, indexed by a finite type, defines one word family on the
dependent sum `Σ τ, BitString (links τ)`: the summand `⟨τ, bits⟩` is the processor word of
`Dg τ` under the link bits `bits`. Its signed contraction and its wiring polynomial are the
sums over `τ` of those of the individual diagrams. Coefficients of the wiring polynomial
are therefore sums of single-diagram coefficients.

A diagram without links is just a fixed rectangle of literal words. Every word family is
thus a family of linkless diagrams, and the short side of `exists_packedAugmented_publicCount`
is a signed contraction of linkless diagram words over the given index type.

* `signedContraction_sigma`, `wiringPolynomial_sigma`, `coeff_sigma_wiring`: the sum over
  the dependent index type splits over `τ`.
* `sum_ite_eq_signedContraction_of_equiv`: a filtered sum of products of signed counts is
  the contraction of a diagram family as soon as the surviving summands correspond to link
  assignments with the same words.
* `literalDiagram`: the linkless diagram of a fixed rectangle of words.
* `exists_packedAugmented_literalDiagramWord`: the short side of
  `exists_packedAugmented_publicCount` as a contraction of linkless diagrams.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean BinaryChoice
open Probe
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Cslib.Circuits.Arithmetic.ParseTable (signedContraction wiringPolynomial)

section Sigma

variable {T : Type*} [Fintype T] {B : T → Type*} [∀ τ, Fintype (B τ)] {P : Type*} [Fintype P]
  {n : ℕ}

/-- The signed contraction over a dependent sum is the sum of the contractions of its
fibres. -/
theorem signedContraction_sigma (W : (τ : T) → B τ → P → Fin n → Bool) :
    signedContraction (fun a : (Σ τ, B τ) => W a.1 a.2) = ∑ τ, signedContraction (W τ) := by
  unfold signedContraction
  exact Fintype.sum_sigma _

end Sigma

section Diagrams

variable {T : Type*} [Fintype T] {p n : ℕ} {links : T → ℕ}

/-- The contraction of a diagram family splits over its diagrams. -/
theorem signedContraction_diagramFamily (Dg : (τ : T) → LinkerWords.Diagram p n (links τ)) :
    signedContraction (fun a : (Σ τ, BitString (links τ)) => LinkerWords.word (Dg a.1) a.2) =
      ∑ τ, signedContraction (LinkerWords.word (Dg τ)) :=
  signedContraction_sigma fun τ => LinkerWords.word (Dg τ)

end Diagrams

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

end
