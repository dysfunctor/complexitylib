/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PackedAugmentedSignedContraction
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

open Circuits Circuits.Boolean Jobs Jobs.Writer Jobs.CheckerPins BinaryChoice PublicControl
open RowAdjacency OutputBuses PublicBuses PublicWiring PublicClock EventOutput Probe PairSweep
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

/-- The wiring polynomial over a dependent sum is the sum of the wiring polynomials of its
fibres. -/
theorem wiringPolynomial_sigma (s : ℕ) (W : (τ : T) → B τ → P → Fin n → Bool) :
    wiringPolynomial s (fun a : (Σ τ, B τ) => W a.1 a.2) =
      ∑ τ, wiringPolynomial s (W τ) := by
  unfold wiringPolynomial
  exact Fintype.sum_sigma _

/-- Each coefficient of the wiring polynomial over a dependent sum is the sum of the
coefficients of its fibres. -/
theorem coeff_sigma_wiring (s : ℕ) (W : (τ : T) → B τ → P → Fin n → Bool)
    (ν : Cslib.Circuits.Arithmetic.ParseTable.Param (n * 2) s n →₀ ℕ) :
    (wiringPolynomial s (fun a : (Σ τ, B τ) => W a.1 a.2)).coeff ν =
      ∑ τ, (wiringPolynomial s (W τ)).coeff ν := by
  rw [wiringPolynomial_sigma, MvPolynomial.coeff_sum]

end Sigma

section Diagrams

variable {T : Type*} [Fintype T] {p n : ℕ} {links : T → ℕ}

/-- The contraction of a diagram family splits over its diagrams. -/
theorem signedContraction_diagramFamily (Dg : (τ : T) → LinkerWords.Diagram p n (links τ)) :
    signedContraction (fun a : (Σ τ, BitString (links τ)) => LinkerWords.word (Dg a.1) a.2) =
      ∑ τ, signedContraction (LinkerWords.word (Dg τ)) :=
  signedContraction_sigma fun τ => LinkerWords.word (Dg τ)

/-- Each wiring coefficient of a diagram family is the sum of the single-diagram
coefficients. -/
theorem coeff_diagramFamily_wiring (s : ℕ) (Dg : (τ : T) → LinkerWords.Diagram p n (links τ))
    (ν : Cslib.Circuits.Arithmetic.ParseTable.Param (n * 2) s n →₀ ℕ) :
    (wiringPolynomial s
        (fun a : (Σ τ, BitString (links τ)) => LinkerWords.word (Dg a.1) a.2)).coeff ν =
      ∑ τ, (wiringPolynomial s (LinkerWords.word (Dg τ))).coeff ν :=
  coeff_sigma_wiring s (fun τ => LinkerWords.word (Dg τ)) ν

/-- A sum of products of signed counts, restricted to the summands satisfying `good`, is the
contraction of a diagram family when the surviving summands correspond bijectively to the
link assignments of the family with the same processor words. -/
theorem sum_ite_eq_signedContraction_of_equiv {X : Type*} [Fintype X] (good : X → Prop)
    [DecidablePred good] (rows : X → Fin p → Fin n → Bool)
    (Dg : (τ : T) → LinkerWords.Diagram p n (links τ))
    (e : {x // good x} ≃ Σ τ, BitString (links τ))
    (he : ∀ x : {x // good x}, rows x = LinkerWords.word (Dg (e x).1) (e x).2) :
    (∑ x, if good x then ∏ i, Signed.universalCount (List.ofFn (rows x i)) else 0) =
      signedContraction
        (fun a : (Σ τ, BitString (links τ)) => LinkerWords.word (Dg a.1) a.2) := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_subtype (F := inferInstance) (Finset.univ.filter good) (p := good)
    (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _).trans ?_
  unfold signedContraction
  exact Fintype.sum_equiv e _ _ fun x => by rw [he x]

/-- The diagram without links whose words are a fixed rectangle. -/
def literalDiagram (rows : Fin p → Fin n → Bool) : LinkerWords.Diagram p n 0 where
  endpoint := ⟨fun u : Fin 0 × Fin 2 => u.1.elim0, fun u _ _ => u.1.elim0⟩
  literal s := rows s.1 s.2

/-- A linkless diagram has its literal rectangle as its only processor word. -/
theorem word_literalDiagram (rows : Fin p → Fin n → Bool) (bits : BitString 0) :
    LinkerWords.word (literalDiagram rows) bits = rows := by
  funext i j
  exact Function.extend_apply' _ _ _ fun ⟨u, _⟩ => u.1.elim0

/-- Every word family is the family of its linkless diagrams. -/
theorem signedContraction_literalDiagram {A : Type*} [Fintype A]
    (word : A → Fin p → Fin n → Bool) :
    signedContraction
        (fun a : (Σ _ : A, BitString 0) => LinkerWords.word (literalDiagram (word a.1)) a.2) =
      signedContraction word := by
  rw [signedContraction_sigma (fun a b => LinkerWords.word (literalDiagram (word a)) b)]
  unfold signedContraction
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_unique]
  simp only [word_literalDiagram]

end Diagrams

/-- The left side of `exists_packedAugmented_publicCount` is the signed contraction of a
family of diagrams indexed by any type `A` with room for `ShortSideIndex`. Each diagram has
no links: its literal rectangle is one padded row of `exists_packedAugmented_signedContraction`.
The index type and the link counts are fixed by the public sizes and the vertex bound `V`. -/
theorem exists_packedAugmented_literalDiagramWord :
    ∃ N₀ : ℕ, ∀ (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
      (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
      {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
      (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
      (dst : Fin 23) (h : WriterFits r (w + 1) n t) (checker processor : Desc)
      (base gateSource tagBase : ℕ) (rest : ℕ → ℕ) (V R : ℕ) (A : Type) [Fintype A],
      N₀ ≤ n → 2 * ((delimit (eDesc checker)).length + 1) ≤ n →
      16 * (eDesc processor).length + 64 ≤ n →
      graphVertexCount
        (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h) ≤ V →
      V ⌈/⌉ (n / 24) + processorCount (w + 1) n t ≤ R →
      Fintype.card (ShortSideIndex r w n t s.pc V) ≤ Fintype.card A →
      ∃ Dg : A → LinkerWords.Diagram R n 0,
        (∑ xs : Fin t → Slot (w + 1),
          ∑ y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)),
            packedAugmentedOutputCount emit addr sel cmp family alu w n t p s advice dst h
              checker n base gateSource tagBase rest xs y
              (streamProcessorWeight processor (w + 1) n t)) =
          signedContraction
            (fun a : (Σ _ : A, BitString 0) => LinkerWords.word (Dg a.1) a.2) := by
  obtain ⟨N₀, hN⟩ := exists_packedAugmented_signedContraction
  refine ⟨N₀, ?_⟩
  intro emit addr sel cmp family alu r w n t p s advice dst h checker processor base gateSource
    tagBase rest V R A _ hn hc hp hV hR hA
  obtain ⟨word, hword⟩ := hN emit addr sel cmp family alu w n t p s advice dst h checker
    processor base gateSource tagBase rest V R A hn hc hp hV hR hA
  exact ⟨fun a => literalDiagram (word a),
    hword.trans (signedContraction_literalDiagram word).symm⟩

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

end
