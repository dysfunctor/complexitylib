/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalDiagram
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalVerifierLayout

/-! # The two identities required of a diagonal verifier -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.SignedReplay.PrivateBatch
open Turing.MultiTapeTM.Universal
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace
open Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
open Cslib.WordRAM.RegisterTrace.Compiler.PublicWiring
open Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.WordRAM.Probe.NativeTraceCheck
open NativeBoundary CartierRow RecordWords

/-- The same family of local integer weights gives the verifier decomposition and the
coefficients of the exact diagram families, with a single memory initialization for each source. -/
@[expose] def DiagonalOutput (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {q : ℕ} [Fact q.Prime] {k : Type} [Field k] [Finite k] [CharP k q] [Algebra (ZMod q) k]
    {n sz h a r w t : ℕ}
    (B : Module.Basis (Fin a) (ZMod q) k) (param : Param (n * 2) sz n ≃ Fin h)
    (g : Param (n * 2) sz n → MvPolynomial (Option (Param (n * 2) sz n)) k) (u : ℕ)
    (p : List (Instruction .exact r)) (regs : Fin r → ℕ) (dst : Fin 23)
    (hfit : WriterFits r (w + 1) n t)
    (checker processor d : Desc) (R S L H : ℕ)
    (seed : Index (Param (n * 2) sz n) (Fin a) H) : Prop :=
  let J := Index (Param (n * 2) sz n) (Fin a) H
  let s : Registers r := ⟨0, regs⟩
  ∃ (advice : J → List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (inner : J → (Param (n * 2) sz n → Fin (L + 1)) → ℤ),
    let mem := fun src => WordRAM.Probe.adviceMemory (advice src)
    let C := fun src =>
      augmentedGraphCircuit emit addr sel cmp family alu w n t p s (advice src) dst hfit
    let spec := augmentedExteriorSpec w n t s
    (∀ src, ∀ e ∈ advice src, Fits (w + 1) e.1.val) ∧
    (∀ target,
      (∑ slots : Fin t → Slot (w + 1),
        (verifyJobs (w + 1) p t slots s (mem target)).elim 0
          (fun z => (z.accepted n.sqrt).elim 0 (privateWeight n d))) =
        (if target = seed then privateWeight n d [] else 0) +
          ∑ pair : J × {m : Fin h → Fin (L + 1) // InDegree m},
            let m := fun j => pair.2.val (param j)
            (Nat.card (MatrixEntryChoices B u S H (polynomialAmbient (∏ i, g i))
              (ambientExponent m) pair.1 target) : ℤ) * inner pair.1 m) ∧
    ∃ (hcap : ∀ src, (rectangle (C src) checker processor 0 n R).checkerCount +
        processorCount (w + 1) n t ≤ R),
      (∀ src (hn : 4096 ≤ n)
        (hh : 2 * ((Encoding.delimit (eDesc checker)).length + 1) ≤ n)
        (hp : 16 * (eDesc processor).length + 64 ≤ n),
        let Dg := verifierDiagram spec hn hh hp (augmentedReadOutputIndex r (w + 1) n t)
          (augmentedReadOutputIndex_injective r (w + 1) n t) (mem src) (hcap src)
        ∀ m, ((wiringRecords sz (diagramWords Dg)
          (codedExponent m)).card : ZMod q) = (inner src m : ZMod q))

/-- The two identities give a single family of words whose signed counts equal the
binary column at every target. The family is independent of the column's encoding width. -/
@[expose] def HasDiagonalAgreement (checker processor d : Desc) (threshold : ℕ) : Prop :=
  ∀ (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {q : ℕ} [Fact q.Prime] {k : Type} [Field k] [Finite k] [CharP k q] [Algebra (ZMod q) k]
    {n sz h a R r w t : ℕ}
    (B : Module.Basis (Fin a) (ZMod q) k) (param : Param (n * 2) sz n ≃ Fin h)
    (g : Param (n * 2) sz n → MvPolynomial (Option (Param (n * 2) sz n)) k) (u : ℕ)
    (p : List (Instruction .exact r)) (regs : Fin r → ℕ) (dst : Fin 23)
    (hfit : WriterFits r (w + 1) n t),
    threshold ≤ n → 0 < t → Fits (w + 1) n → Fits (w + 1) writerOperandBound →
    (∀ pc : ℕ, let f := fields p[pc]?
      Fits (w + 1) f.first ∧ Fits (w + 1) f.second ∧ Fits (w + 1) f.third) →
    (∀ i, Fits (w + 1) (regs i)) →
    ∀ {S H : ℕ},
    let L := Fintype.card (Fin R) * (2 * n - 1)
    let J := Index (Param (n * 2) sz n) (Fin a) H
    ∀ seed : J,
      DiagonalOutput emit addr sel cmp family alu B param g u p regs dst hfit
        checker processor d R S L H seed →
      ∃ (A : J → Type) (_ : ∀ i, Fintype (A i)) (word : (i : J) → A i → Fin R → Fin n → Bool),
        ∀ {bits : ℕ} (hH : 2 * H < 2 ^ bits) (ha : a ≤ 2 ^ bits) (hL : L < 2 ^ bits)
          (target : J),
          (signedContraction (word target) : ZMod q) =
            (Nat.card (BinaryProcessorColumn param (Equiv.refl _) bits hH ha hL word
              (fun m => MatrixEntryChoices B u S H (polynomialAmbient (∏ i, g i))
                (ambientExponent m)) seed target) : ZMod q)

/-- All descriptions can be installed in order by bounded writes, including when the
static tables are chosen after the graph advice and the seed. -/
@[expose] def DiagonalWrites {r V n R sz a H : ℕ} {F : Type} [Field F]
    {p₀ : ℕ} [Fact p₀.Prime] [Algebra (ZMod p₀) F]
    (p : List (Instruction .exact r)) (colL pad : ℕ)
    (B : Module.Basis (Fin a) (ZMod p₀) F)
    (e : GraphEvaluatorAdvice (Param (n * 2) sz n) F)
    (seed : Index (Param (n * 2) sz n) (Fin a) H) : Prop :=
  ∀ words : List (Fin (2 ^ V)), words.length = pad →
    let param := counterIndex (n * 2) sz n
    let D := diagonalStore n R sz colL p words param seed B e
    ∀ target : Index (Param (n * 2) sz n) (Fin a) H,
      let input := description D param target
      ∃ advice : List (Fin (2 ^ (V + 1)) × Fin (2 ^ V)),
        advice.length = input.length ∧
        (∀ i ∈ advice, Fits V i.1.val) ∧
        advice.map (·.1.val) = List.range advice.length ∧
        advice.map (·.2.val) = input ∧
        Probe.adviceMemory advice = fun i => input[i]?.getD 0

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
