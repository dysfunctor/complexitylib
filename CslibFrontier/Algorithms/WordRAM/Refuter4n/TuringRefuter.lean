/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.RefuterCode
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Complexity.AffineDisperser.Li.ShoupIrreducible
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Foundations.Combinatorics.AffineDisperser.Explicit
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Algorithms.WordRAM.Refuter4n.PolyTimeEvaluator
import CslibFrontier.Algorithms.WordRAM.Refuter4n.RefuterBound
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Complexity.AffineDisperser.Li.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Envelope
import CslibFrontier.Computability.WordRAM.Turing
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Deterministic multi-tape Turing-machine `poly(n, 2^d)` refuter for `4n - 9d`

This module lifts the uniform packed Word-RAM refuter of `RefuterBound` to a single deterministic
multi-tape Turing machine running in time and space `poly(n, 2 ^ d)` for every polynomial-time
Boolean function family `f : ∀ n, BooleanFunction n`, removing the linear word-width model
assumption of the Word-RAM statement and completing Milestone 4 of issue `#4322`
([MishraSanthanam2026Revision1], Theorem 4.1, p. 21, with the local `4n - 9d` tightening).

## Encoding and machine interface

An instance `a = ⟨n, d, C⟩ : RefuterInstance` is encoded by `encRefuterInput`: the dimension `d` in
unary paired with the standard circuit encoding `Circuit.encCircuit encFullB2Op 1 ⟨n, C⟩` (which
likewise encodes the arity `n` in unary), where each `B₂` gate operation `.fn op` is encoded via
`encNat` of its truth-table tag `ttOf` (`0..15`, `0..4` bits) and each constant `.con c` via
`encNat (16 + c.toNat)` (`5` bits, `encFullB2Op`). Note that `C.program.cost binaryB2Cost` counts
only non-constant binary gates (matching the free-constants/unary-gates convention of `#4322`),
while `C.size` counts all lines of `C`.

Given any polynomial-time evaluator `ComputableInPolyTime (fun x => f x.length (BitString.ofList
x.length x)) encBits encBool`, `exists_framedEvaluator_of_computableInPolyTime` produces one uniform
framed Word-RAM evaluator `ev` with polynomially bounded `space` and `cost`, and `refuterCode ev`
gives one fixed standard-basis Word-RAM program running in `O(poly(n + C.size) * 2 ^ d)`
instructions at a polynomial-time unary word width `width`. Simulating this fixed program on a
multi-tape Turing machine via `Program.ComputesInTime.exists_computableInO_pow_of_width` with
`Basis.standard.nativePrimitives`, and unpacking the Word-RAM result word `2 * pointWord x + 1` into
`List Bool`, yields one deterministic multi-tape Turing machine that:

* computes the witness string in `ComputableInOWithOutput` time and space
  `O((|encRefuterInput a| + 2 ^ a.dim) ^ E)` on every input `a : RefuterInstance`, refuting every
  circuit `C` with `C.program.cost binaryB2Cost + 9 * d < 4 * n` whenever `f n` is a `d`-affine
  disperser (`exists_turing_refuter_of_computableInPolyTime`);
* on every `n`, `d` for which `f n` is a `d`-affine disperser and every circuit `C` with
  `C.size + 9 * d < 4 * n`, halts in time and space at most `K * (n + 2 ^ d) ^ E` with an
  `n`-bit input `x` on which `C(x) ≠ f n x`
  (`exists_poly_turing_refuter_of_computableInPolyTime`).

Instantiating at `Cslib.AffineDisperser.explicitDisperser` and
`Cslib.AffineDisperser.Li.primeDisperser` gives unconditional explicit Turing-machine refuters
(`exists_poly_turing_refuter_explicitDisperser`, `exists_poly_turing_refuter_primeDisperser`).

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.fullB2OpTag`, `encFullB2Op`: canonical binary encoding of
  `(fullSignature 2 Bool).Op`.
* `Cslib.Algorithms.WordRAM.Refuter4n.encRefuterInput`: binary encoding of `RefuterInstance`.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exists_turing_refuter_of_computableInPolyTime`: uniform
  `ComputableInOWithOutput` multi-tape Turing-machine refuter for any polynomial-time family `f`.
* `Cslib.Algorithms.WordRAM.Refuter4n.exists_poly_turing_refuter_of_computableInPolyTime`:
  deterministic multi-tape Turing-machine refuter in explicit `K * (n + 2 ^ d) ^ E` time and space.
* `Cslib.Algorithms.WordRAM.Refuter4n.exists_poly_turing_refuter_explicitDisperser`,
  `Cslib.Algorithms.WordRAM.Refuter4n.exists_poly_turing_refuter_primeDisperser`: unconditional
  explicit instantiations at `explicitDisperser` and `Li.primeDisperser`.

## References

* [O. S. Mishra and R. Santhanam, *An Explicit 4n - O(log n) Size Lower Bound against General
  Boolean Circuits*][MishraSanthanam2026Revision1], ECCC TR26-260 revision 1, Theorem 4.1 (p. 21).
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib Cslib.WordRAM Cslib.Circuits Cslib.BitString
open Cslib.Circuits.Boolean.AffineDisperser4n Cslib.Circuits.Boolean.AffineDisperserCore
open Cslib.Circuits.Boolean.SemiCircuit
open Turing.MultiTapeTM

/-! ### Encoding `RefuterInstance` for Turing-machine refutation -/

/-- Canonical numeric tag for operations of `fullSignature 2 Bool`: binary operations use their
4-bit truth table `ttOf` (`0..15`), and constants `c` use `16 + c.toNat` (`16, 17`). -/
@[expose] def fullB2OpTag : (fullSignature 2 Bool).Op → ℕ
  | .fn op => ttOf fun a b => op ![a, b]
  | .con c => 16 + c.toNat

private theorem ttOf_injective : Function.Injective (ttOf : (Bool → Bool → Bool) → ℕ) := by
  intro f g h
  funext a b
  have hbit := congrArg (fun k => k.testBit (idx a b)) h
  rwa [testBit_ttOf f a b, testBit_ttOf g a b] at hbit

/-- Distinct operations of `fullSignature 2 Bool` receive distinct tags under `fullB2OpTag`. -/
theorem fullB2OpTag_injective : Function.Injective fullB2OpTag := by
  intro op₁ op₂ h
  cases op₁ with
  | fn f₁ =>
    cases op₂ with
    | fn f₂ =>
      simp only [fullB2OpTag] at h
      have hff := ttOf_injective h
      congr 1
      funext v
      have hv : v = ![v 0, v 1] := by
        funext i
        fin_cases i <;> rfl
      rw [hv]
      exact congrFun (congrFun hff (v 0)) (v 1)
    | con c₂ =>
      have hlt : ttOf (fun a b => f₁ ![a, b]) < 16 := ttOf_lt _
      simp only [fullB2OpTag] at h
      omega
  | con c₁ =>
    cases op₂ with
    | fn f₂ =>
      have hlt : ttOf (fun a b => f₂ ![a, b]) < 16 := ttOf_lt _
      simp only [fullB2OpTag] at h
      omega
    | con c₂ =>
      simp only [fullB2OpTag] at h
      cases c₁ <;> cases c₂ <;> first | rfl | (simp at h)

private theorem fullB2OpTag_lt (op : (fullSignature 2 Bool).Op) : fullB2OpTag op < 18 := by
  cases op with
  | fn f =>
    simp only [fullB2OpTag]
    exact (ttOf_lt _).trans (by decide : 16 < 18)
  | con c => cases c <;> decide

/-- Variable-length binary encoding (`0..5` bits via `encNat`) of `(fullSignature 2 Bool).Op` from
its canonical tag `fullB2OpTag` (`0..17`). -/
@[expose] def encFullB2Op : (fullSignature 2 Bool).Op ↪ List Bool :=
  ⟨fun op => encNat (fullB2OpTag op), encNat.injective.comp fullB2OpTag_injective⟩

/-- Standard binary encoding of a `RefuterInstance`: the affine dimension `dim` in unary paired
with `Circuit.encCircuit encFullB2Op 1 ⟨arity, circuit⟩` (which encodes `arity` in unary). -/
@[expose] def encRefuterInput : RefuterInstance ↪ List Bool :=
  (⟨fun a => (a.dim, ⟨a.arity, a.circuit⟩), by
    rintro ⟨n₁, d₁, C₁⟩ ⟨n₂, d₂, C₂⟩ h
    cases h
    rfl⟩ : RefuterInstance ↪ ℕ × (Σ n, Circuit (fullSignature 2 Bool) n 1)).trans
    (encProd encUnary (Circuit.encCircuit encFullB2Op 1))

private theorem encRefuterInput_apply (a : RefuterInstance) :
    encRefuterInput a =
      encProd encUnary (Circuit.encCircuit encFullB2Op 1) (a.dim, ⟨a.arity, a.circuit⟩) := rfl

private theorem dim_le_length_encRefuterInput (a : RefuterInstance) :
    a.dim ≤ (encRefuterInput a).length := by
  rw [encRefuterInput_apply, length_encProd]
  enc_len

private theorem arity_le_length_encRefuterInput (a : RefuterInstance) :
    a.arity ≤ (encRefuterInput a).length := by
  have h := Circuit.le_length_encCircuit encFullB2Op ⟨a.arity, a.circuit⟩
  rw [encRefuterInput_apply, length_encProd]
  dsimp only at h ⊢
  omega

private theorem size_le_length_encRefuterInput (a : RefuterInstance) :
    a.circuit.size ≤ (encRefuterInput a).length := by
  have h := Circuit.size_le_length_encCircuit encFullB2Op ⟨a.arity, a.circuit⟩
  rw [encRefuterInput_apply, length_encProd]
  dsimp only at h ⊢
  omega

private theorem length_encRefuterInput_le {n : ℕ} (d : ℕ)
    (C : Circuit (fullSignature 2 Bool) n 1) :
    (encRefuterInput ⟨n, d, C⟩).length ≤ 82 * (n + C.size + d + 1) ^ 2 := by
  have hwire (w : ℕ) (hw : w < n + C.size) : (encNat w).length ≤ n + C.size :=
    length_encNat_le_of_lt_two_pow (lt_trans hw Nat.lt_two_pow_self)
  have hop (op : (fullSignature 2 Bool).Op) : (encFullB2Op op).length ≤ 5 :=
    length_encNat_le_of_lt_two_pow ((fullB2OpTag_lt op).trans (by decide))
  have hgate (g : (fullSignature 2 Bool).Op × List ℕ) (hg : g ∈ C.code.1) :
      (Circuit.encGate encFullB2Op g).length ≤ 4 * (n + C.size) + 13 := by
    have hmem : g ∈ (List.ofFn fun j : Fin C.size => (C.program.lines j).code) := by
      rwa [← Program.code_eq_ofFn_lines C.program]
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hmem
    have hlen : (C.program.lines j).code.2.length ≤ 2 := by
      rw [Line.length_code_snd]
      cases (C.program.lines j).op <;> simp [fullSignature]
    have hws : (encList encNat (C.program.lines j).code.2).length ≤ 4 * (n + C.size) + 2 := by
      have h1 := length_encList_le encNat (C.program.lines j).code.2 (b := n + C.size)
        fun w hw => by
        simp only [Line.code, List.mem_ofFn] at hw
        obtain ⟨a, rfl⟩ := hw
        have hwj := Wire.toNat_lt ((C.program.lines j).wires a)
        exact hwire _ (by omega)
      exact h1.trans ((Nat.mul_le_mul_right _ hlen).trans_eq (by ring))
    rw [Circuit.encGate, length_encProd]
    have := hop (C.program.lines j).code.1
    omega
  have hgates : (encList (Circuit.encGate encFullB2Op) C.code.1).length ≤
      C.size * (8 * (n + C.size) + 27) := by
    have h1 := length_encList_le (Circuit.encGate encFullB2Op) C.code.1
      (b := 4 * (n + C.size) + 13) hgate
    rw [Circuit.length_code_fst] at h1
    exact h1.trans_eq (by ring)
  have hout : (encList encNat C.code.2).length ≤ 2 * (n + C.size) + 1 := by
    have hc2 : C.code.2 = [(C.outputs 0).toNat] := by simp [Circuit.code]
    rw [hc2, length_encList]
    have := hwire _ (Wire.toNat_lt (C.outputs 0))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  rw [encRefuterInput_apply, length_encProd, Circuit.encCircuit_apply, length_encProd,
    Circuit.encCode, length_encProd]
  simp only [encUnary_apply, List.length_replicate]
  set M := n + C.size + d + 1
  have hM1 : n + C.size ≤ M := by omega
  have hM2 : C.size ≤ M := by omega
  have hM3 : n ≤ M := by omega
  have hM4 : d ≤ M := by omega
  have hM5 : 1 ≤ M := by omega
  nlinarith

/-! ### Polynomial-time Word-RAM input construction and witness decoding -/

private def lineTriples (g : (fullSignature 2 Bool).Op × List ℕ) : List ℕ :=
  let w := codeWords g
  [w.tag, w.left, w.right]

private theorem lineTriples_eq (g : (fullSignature 2 Bool).Op × List ℕ) :
    lineTriples g =
      if decide (fullB2OpTag g.1 < 16) then
        [fullB2OpTag g.1, g.2.getD 0 0, g.2.getD 1 0]
      else [fullB2OpTag g.1, 0, 0] := by
  rcases g with ⟨op, ws⟩
  cases op with
  | fn f =>
    simp [lineTriples, codeWords, fullB2OpTag, ttOf_lt]
  | con c =>
    have hnot : ¬ (16 + c.toNat < 16) := by omega
    simp [lineTriples, codeWords, fullB2OpTag, hnot]

private theorem computableInPolyTime_lineTriples :
    ComputableInPolyTime lineTriples (Circuit.encGate encFullB2Op) (encList encNat) := by
  have htag : ComputableInPolyTime fullB2OpTag encFullB2Op encNat :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h : ComputableInPolyTime
      (fun g : (fullSignature 2 Bool).Op × List ℕ =>
        if decide (fullB2OpTag g.1 < 16) then
          [fullB2OpTag g.1, g.2.getD 0 0, g.2.getD 1 0]
        else [fullB2OpTag g.1, 0, 0])
      (Circuit.encGate encFullB2Op) (encList encNat) := by
    polytime [Circuit.encGate]
  exact h.of_enc_eq fun g => congrArg (encList encNat) (lineTriples_eq g)

private theorem computableInPolyTime_toProd :
    ComputableInPolyTime
      (fun a : RefuterInstance =>
        (a.dim, (⟨a.arity, a.circuit⟩ : Σ n, Circuit (fullSignature 2 Bool) n 1)))
      encRefuterInput (encProd encUnary (Circuit.encCircuit encFullB2Op 1)) :=
  (ComputableInPolyTime.id' (encIn := encRefuterInput)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_arity_code :
    ComputableInPolyTime
      (fun a : RefuterInstance => (a.arity, a.circuit.code))
      encRefuterInput (encProd encUnary (Circuit.encCode encFullB2Op)) :=
  (Circuit.computableInPolyTime_arity_code encFullB2Op 1).comp computableInPolyTime_toProd.snd'

private theorem computableInPolyTime_encodeInput :
    ComputableInPolyTime
      (fun a : RefuterInstance => encodeInput a.dim a.circuit)
      encRefuterInput (encList encNat) := by
  have hd : ComputableInPolyTime (fun a : RefuterInstance => a.dim) encRefuterInput encNat :=
    ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_toProd.fst'
  have hn : ComputableInPolyTime (fun a : RefuterInstance => a.arity) encRefuterInput encNat :=
    ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_arity_code.fst'
  have hgates : ComputableInPolyTime (fun a : RefuterInstance => a.circuit.code.1)
      encRefuterInput (encList (Circuit.encGate encFullB2Op)) :=
    computableInPolyTime_arity_code.snd'.fst'
  have houts : ComputableInPolyTime (fun a : RefuterInstance => a.circuit.code.2)
      encRefuterInput (encList encNat) := computableInPolyTime_arity_code.snd'.snd'
  have hsize : ComputableInPolyTime (fun a : RefuterInstance => a.circuit.size)
      encRefuterInput encNat := by
    simpa only [Circuit.length_code_fst] using
      (by polytime : ComputableInPolyTime (fun a : RefuterInstance => a.circuit.code.1.length)
        encRefuterInput encNat)
  have hline := computableInPolyTime_lineTriples
  have hbody : ComputableInPolyTime
      (fun a : RefuterInstance =>
        a.arity :: a.circuit.size ::
          (a.circuit.code.1.flatMap lineTriples ++ a.circuit.code.2) ++ [a.dim])
      encRefuterInput (encList encNat) := by
    polytime
  exact hbody.of_enc_eq fun a => congrArg (encList encNat) <| by
    simp only [encodeInput, encode, List.flatMap_map]
    rfl

/-! ### Auxiliary domination bounds -/

private theorem runEnd_le_linear {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) :
    runEnd C ≤ 24 * (n + C.size + 1) := by
  simp only [runEnd, layout, Layout.top, nameBound, eqnBound]
  omega

private theorem refuter_wordRAM_transport_inO {r : ℕ} {f : ∀ n, BooleanFunction n}
    (ev : FramedEvaluator f r) (hspace : PolynomiallyBounded ev.space)
    (hcost : PolynomiallyBounded ev.cost) :
    ∃ E₁, ComputableInOWithOutput
      (fun a : RefuterInstance => resultWord (refuteSearch a.circuit (f a.arity) a.dim))
      encRefuterInput encNat
      (fun a => ((encRefuterInput a).length + 2 ^ a.dim) ^ E₁)
      (fun a => ((encRefuterInput a).length + 2 ^ a.dim) ^ E₁) := by
  let M : RefuterInstance → ℕ := fun a => (encRefuterInput a).length + 2 ^ a.dim
  obtain ⟨width, hwidth, hwidth_ge⟩ := WordRAM.exists_unary_majorant (by
    growth_poly [dim_le_length_encRefuterInput, arity_le_length_encRefuterInput,
      size_le_length_encRefuterInput, runEnd_le_linear] :
    PolyBounded (fun a => (encRefuterInput a).length)
      (fun a : RefuterInstance =>
        a.arity + a.circuit.size + 7 + a.dim + (runEnd a.circuit + ev.space a.arity)))
  obtain ⟨K₀, e₀, hK₀⟩ := (by
    growth_poly [arity_le_length_encRefuterInput, size_le_length_encRefuterInput] :
    PolyBounded (fun a => (encRefuterInput a).length)
      (fun a : RefuterInstance =>
        43970 * (a.arity + a.circuit.size + 1) ^ 5 + 1 +
          (ev.cost a.arity + 149 * (a.arity + a.circuit.size + 1) ^ 2))).exists_le
  let steps (a : RefuterInstance) : ℕ := K₀ * ((encRefuterInput a).length + 1) ^ e₀ * 2 ^ a.dim
  have hdPoly := computableInPolyTime_toProd.fst'
  have hsteps : ComputableInPolyTime steps encRefuterInput encNat := by
    polytime [steps]
  have hRefFits (a : RefuterInstance) : RefuterFits a.dim ev a.circuit (width a) := by
    have := hwidth_ge a
    have : nameBound a.circuit = a.arity + a.circuit.size := rfl
    exact ⟨⟨by omega, by omega⟩, by omega, Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self⟩
  have htime (a : RefuterInstance) : refuterTime a.dim ev a.circuit + 1 ≤ steps a := by
    have hrt := refuterTime_le a.dim ev a.circuit
    have h1 := Nat.le_mul_of_pos_right (43970 * (a.arity + a.circuit.size + 1) ^ 5 + 1)
      (Nat.one_le_pow a.dim 2 Nat.zero_lt_two)
    have h2 := Nat.mul_le_mul_right (2 ^ a.dim) (hK₀ a)
    rw [Nat.mul_comm (2 ^ a.dim)] at hrt
    rw [Nat.add_mul] at h2
    dsimp only [steps]
    omega
  have hLM : PolyBounded M (fun a => (encRefuterInput a).length) :=
    PolyBounded.self.mono fun _ => Nat.le_add_right _ _
  have h2M : PolyBounded M (fun a => 2 ^ a.dim) :=
    PolyBounded.self.mono fun _ => Nat.le_add_left _ _
  exact (computesInTime_refuter ev).exists_computableInO_pow_of_width
    Basis.standard.nativePrimitives_isPolynomial hwidth hRefFits
    (fun a => inputFits_encodeInput a.dim a.circuit (hRefFits a).1 (hRefFits a).2.1)
    computableInPolyTime_encodeInput hsteps htime hLM (by growth_poly [steps])

/-! ### Headline Turing-machine refuter theorems -/

/-- **Uniform deterministic multi-tape Turing-machine refuter (`ComputableInOWithOutput`).**
For any polynomial-time Boolean function family `f : ∀ n, BooleanFunction n`, there exist an
exponent `E` and a function `w : RefuterInstance → List Bool` computable by a single deterministic
multi-tape Turing machine in time and space `O((|encRefuterInput a| + 2 ^ a.dim) ^ E)` on every
input `a : RefuterInstance` such that whenever `f n` is a `d`-affine disperser and
`C.program.cost binaryB2Cost + 9 * d < 4 * n`, `w ⟨n, d, C⟩` has length `n` and disagrees with
`f n` on `C`. -/
theorem exists_turing_refuter_of_computableInPolyTime
    {f : ∀ n, BooleanFunction n}
    (hf : ComputableInPolyTime
      (fun x : List Bool => f x.length (BitString.ofList x.length x)) encBits encBool) :
    ∃ (E : ℕ) (w : RefuterInstance → List Bool),
      ComputableInOWithOutput w encRefuterInput encBits
        (fun a => ((encRefuterInput a).length + 2 ^ a.dim) ^ E)
        (fun a => ((encRefuterInput a).length + 2 ^ a.dim) ^ E) ∧
      ∀ {n d : ℕ}, IsAffineDisperser (f n) d → ∀ (C : Circuit (fullSignature 2 Bool) n 1),
        C.program.cost binaryB2Cost + 9 * d < 4 * n →
        (w ⟨n, d, C⟩).length = n ∧
          C.eval fullInterpretation (BitString.ofList n (w ⟨n, d, C⟩)) 0 ≠
            f n (BitString.ofList n (w ⟨n, d, C⟩)) := by
  obtain ⟨r, ev, hspace, hcost⟩ := exists_framedEvaluator_of_computableInPolyTime hf
  obtain ⟨E₁, hRefO⟩ := refuter_wordRAM_transport_inO ev hspace hcost
  obtain ⟨Tn, Sn, hTn, hSn, hnO⟩ := computableInPolyTime_arity_code.fst'.exists_computableInO
  have hPair := hnO.prod hRefO
  obtain ⟨Td, Sd, hTd, hSd, hDecO⟩ := (by polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ => BitString.lowBits p.1 (p.2 >>> 1))
      (encProd encUnary encNat) encBits).exists_computableInO
  obtain ⟨cL, hcL⟩ := hPair.length_le
  let M : RefuterInstance → ℕ := fun a => (encRefuterInput a).length + 2 ^ a.dim
  have hLM : PolyBounded M (fun a => (encRefuterInput a).length) :=
    PolyBounded.self.mono fun _ => Nat.le_add_right _ _
  have hLenM : PolyBounded M (fun a =>
      (encProd encUnary encNat
        (a.arity, resultWord (refuteSearch a.circuit (f a.arity) a.dim))).length) := by
    growth_poly [hcL]
  have hComp : PolyBounded M (fun a =>
      ((Tn a + M a ^ E₁) +
        Td (a.arity, resultWord (refuteSearch a.circuit (f a.arity) a.dim))) +
      ((Sn a + M a ^ E₁) +
        Sd (a.arity, resultWord (refuteSearch a.circuit (f a.arity) a.dim)))) := by
    growth_poly
  obtain ⟨K, hK⟩ := hComp.exists_le_self_pow
  have hBound (a : RefuterInstance) :=
    (hK a (le_trans (Nat.one_le_pow _ _ Nat.zero_lt_two) (Nat.le_add_left _ _))).trans
      (Nat.mul_le_mul_left K (Nat.le_succ _))
  refine ⟨K, fun a =>
      BitString.lowBits a.arity (resultWord (refuteSearch a.circuit (f a.arity) a.dim) >>> 1),
    (hDecO.comp hPair).mono K (fun a => (Nat.le_add_right _ _).trans (hBound a))
      (fun a => (Nat.le_add_left _ _).trans (hBound a)),
    fun {n d} hdisp C hC => ?_⟩
  obtain ⟨x, hx, hne⟩ := refuter_result_of_flag C
    ((testBit_zero_resultWord _).trans (refuteSearch_isSome_of_cost_lt C (f n) hdisp hC))
  dsimp only
  rw [hx, show 2 * pointWord x + 1 = resultWord (some x) from rfl, resultWord_shiftRight_one]
  change (BitString.lowBits n ((equivFin n x : Fin (2 ^ n)) : ℕ)).length = n ∧ _
  rw [BitString.lowBits_eq_ofFn_equivFin_symm, Equiv.symm_apply_apply]
  exact ⟨by simp, by simpa only [BitString.ofList_ofFn] using hne⟩

/-- **Deterministic multi-tape Turing-machine `poly(n, 2 ^ d)` refuter**
([MishraSanthanam2026Revision1], Theorem 4.1, p. 21, with the local `4n - 9d` tightening).
For any polynomial-time Boolean function
family `f : ∀ n, BooleanFunction n`, there exist constants `K, E`, a single function `w`, and
time/space bounds `t, s` realized by one deterministic multi-tape Turing machine such that for
every `n, d` where `f n` is a `d`-affine disperser and every circuit `C` with
`C.size + 9 * d < 4 * n`:

* the machine halts on `encRefuterInput ⟨n, d, C⟩` in time `t ≤ K * (n + 2 ^ d) ^ E` and
  space `s ≤ K * (n + 2 ^ d) ^ E`;
* the output `w ⟨n, d, C⟩` is an `n`-bit witness on which `C` and `f n` disagree. -/
theorem exists_poly_turing_refuter_of_computableInPolyTime
    {f : ∀ n, BooleanFunction n}
    (hf : ComputableInPolyTime
      (fun x : List Bool => f x.length (BitString.ofList x.length x)) encBits encBool) :
    ∃ (K E : ℕ) (w : RefuterInstance → List Bool) (t s : RefuterInstance → ℕ),
      ComputableInTimeAndSpace w encRefuterInput encBits t s ∧
      ∀ {n d : ℕ}, IsAffineDisperser (f n) d → ∀ (C : Circuit (fullSignature 2 Bool) n 1),
        C.size + 9 * d < 4 * n →
        t ⟨n, d, C⟩ ≤ K * (n + 2 ^ d) ^ E ∧
        s ⟨n, d, C⟩ ≤ K * (n + 2 ^ d) ^ E ∧
        (w ⟨n, d, C⟩).length = n ∧
        C.eval fullInterpretation (BitString.ofList n (w ⟨n, d, C⟩)) 0 ≠
          f n (BitString.ofList n (w ⟨n, d, C⟩)) := by
  obtain ⟨E, w, ⟨c, hts, -⟩, hcorr⟩ := exists_turing_refuter_of_computableInPolyTime hf
  refine ⟨c * (2953 ^ E + 1), 2 * E, w, _, _, hts, fun {n d} hdisp C hC => ?_⟩
  obtain ⟨hlen, hne⟩ := hcorr hdisp C
    ((Nat.add_le_add_right (cost_binaryB2Cost_le_size C) _).trans_lt hC)
  have h2pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 Nat.zero_lt_two
  have hN1 : 1 ≤ n + 2 ^ d := by omega
  have hsum : n + C.size + d + 1 ≤ 6 * (n + 2 ^ d) := by omega
  have hL : (encRefuterInput ⟨n, d, C⟩).length ≤ 2952 * (n + 2 ^ d) ^ 2 := calc
    (encRefuterInput ⟨n, d, C⟩).length
      ≤ 82 * (n + C.size + d + 1) ^ 2 := length_encRefuterInput_le d C
    _ ≤ 82 * (6 * (n + 2 ^ d)) ^ 2 := Nat.mul_le_mul_left 82 (Nat.pow_le_pow_left hsum 2)
    _ = 2952 * (n + 2 ^ d) ^ 2 := by ring
  have h2sq : 2 ^ d ≤ (n + 2 ^ d) ^ 2 :=
    le_trans (Nat.le_add_left _ _) (Nat.le_self_pow (by decide) _)
  have hM : (encRefuterInput ⟨n, d, C⟩).length + 2 ^ d ≤ 2953 * (n + 2 ^ d) ^ 2 := by omega
  have hpow : ((encRefuterInput ⟨n, d, C⟩).length + 2 ^ d) ^ E ≤
      2953 ^ E * (n + 2 ^ d) ^ (2 * E) := calc
    _ ≤ (2953 * (n + 2 ^ d) ^ 2) ^ E := Nat.pow_le_pow_left hM E
    _ = 2953 ^ E * (n + 2 ^ d) ^ (2 * E) := by rw [mul_pow, ← pow_mul]
  have h1p : 1 ≤ (n + 2 ^ d) ^ (2 * E) := Nat.one_le_pow _ _ hN1
  have hbound : c * (((encRefuterInput ⟨n, d, C⟩).length + 2 ^ d) ^ E + 1) ≤
      c * (2953 ^ E + 1) * (n + 2 ^ d) ^ (2 * E) := by
    rw [mul_assoc]
    refine Nat.mul_le_mul_left c ?_
    rw [Nat.add_mul, one_mul]
    omega
  exact ⟨hbound, hbound, hlen, hne⟩

/-! ### Unconditional explicit instantiations -/

/-- Unconditional deterministic multi-tape Turing-machine refuter for
`Cslib.AffineDisperser.explicitDisperser`: refutes every circuit with
`C.size + 9 * (explicitThreshold n + 1) < 4 * n` in time and space
`K * (n + 2 ^ (explicitThreshold n + 1)) ^ E`. -/
theorem exists_poly_turing_refuter_explicitDisperser :
    ∃ (K E : ℕ) (w : RefuterInstance → List Bool) (t s : RefuterInstance → ℕ),
      ComputableInTimeAndSpace w encRefuterInput encBits t s ∧
      ∀ {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1),
        C.size + 9 * (Cslib.AffineDisperser.explicitThreshold n + 1) < 4 * n →
        t ⟨n, Cslib.AffineDisperser.explicitThreshold n + 1, C⟩ ≤
          K * (n + 2 ^ (Cslib.AffineDisperser.explicitThreshold n + 1)) ^ E ∧
        s ⟨n, Cslib.AffineDisperser.explicitThreshold n + 1, C⟩ ≤
          K * (n + 2 ^ (Cslib.AffineDisperser.explicitThreshold n + 1)) ^ E ∧
        (w ⟨n, Cslib.AffineDisperser.explicitThreshold n + 1, C⟩).length = n ∧
        C.eval fullInterpretation
            (BitString.ofList n (w ⟨n, Cslib.AffineDisperser.explicitThreshold n + 1, C⟩)) 0 ≠
          Cslib.AffineDisperser.explicitDisperser n
            (BitString.ofList n (w ⟨n, Cslib.AffineDisperser.explicitThreshold n + 1, C⟩)) := by
  obtain ⟨K, E, w, t, s, hts, hcorr⟩ :=
    exists_poly_turing_refuter_of_computableInPolyTime
      Cslib.AffineDisperser.computableInPolyTime_explicitDisperser
  exact ⟨K, E, w, t, s, hts, fun C hC =>
    hcorr (Cslib.AffineDisperser.isAffineDisperser_explicitDisperser _) C hC⟩

/-- Unconditional deterministic multi-tape Turing-machine refuter for
`Cslib.AffineDisperser.Li.primeDisperser`: refutes every circuit with
`C.size + 9 * (Li.primeThreshold n + 1) < 4 * n` in time and space
`K * (n + 2 ^ (Li.primeThreshold n + 1)) ^ E`. -/
theorem exists_poly_turing_refuter_primeDisperser :
    ∃ (K E : ℕ) (w : RefuterInstance → List Bool) (t s : RefuterInstance → ℕ),
      ComputableInTimeAndSpace w encRefuterInput encBits t s ∧
      ∀ {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1),
        C.size + 9 * (Cslib.AffineDisperser.Li.primeThreshold n + 1) < 4 * n →
        t ⟨n, Cslib.AffineDisperser.Li.primeThreshold n + 1, C⟩ ≤
          K * (n + 2 ^ (Cslib.AffineDisperser.Li.primeThreshold n + 1)) ^ E ∧
        s ⟨n, Cslib.AffineDisperser.Li.primeThreshold n + 1, C⟩ ≤
          K * (n + 2 ^ (Cslib.AffineDisperser.Li.primeThreshold n + 1)) ^ E ∧
        (w ⟨n, Cslib.AffineDisperser.Li.primeThreshold n + 1, C⟩).length = n ∧
        C.eval fullInterpretation
            (BitString.ofList n (w ⟨n, Cslib.AffineDisperser.Li.primeThreshold n + 1, C⟩)) 0 ≠
          Cslib.AffineDisperser.Li.primeDisperser n
            (BitString.ofList n (w ⟨n, Cslib.AffineDisperser.Li.primeThreshold n + 1, C⟩)) := by
  obtain ⟨K, E, w, t, s, hts, hcorr⟩ :=
    exists_poly_turing_refuter_of_computableInPolyTime
      Cslib.AffineDisperser.Li.computableInPolyTime_primeDisperser
  exact ⟨K, E, w, t, s, hts, fun C hC =>
    hcorr (Cslib.AffineDisperser.Li.isAffineDisperser_primeDisperser _) C hC⟩

end Cslib.Algorithms.WordRAM.Refuter4n
