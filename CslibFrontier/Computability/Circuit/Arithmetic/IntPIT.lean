/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Arithmetic.ModularEvaluation
public import CslibFrontier.Computability.Circuit.Arithmetic.PIT
public import CslibFrontier.Computability.Circuit.Encoding.PartialDecoder
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Circuit.Arithmetic.Encoding.MapOp
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial identity testing for encoded integer arithmetic circuits

*Integer polynomial identity testing* (`Cslib.Circuits.Arithmetic.IntPIT`) asks whether a
single-output arithmetic circuit over `ℤ` computes the zero polynomial. Instances are encoded by
`Cslib.Circuits.encIntArithCircuit 1`: the input count in unary, wire numbers in binary and every
integer constant in sign-magnitude binary, so a constant is charged its bit length. This is the
identity-testing problem for integer arithmetic circuits studied by
[Kabanets and Impagliazzo][KabanetsImpagliazzo2004]; the library's `PIT` is its rational
counterpart, and the two are related by reading integer constants as rationals
(`polyTimeReducible_IntPIT_PIT`).

The module also provides what a machine needs to handle such a circuit given as a word:

* a strict decoder from words to raw codes (`partialDecoderIntCode`); validity of a raw code is
  decided by `Cslib.Circuits.Arithmetic.computableInPolyTime_isSome_ofCode`;
* evaluation modulo a modulus supplied at run time (`intModularOutputs`), in time polynomial in the
  bit lengths of the modulus, the inputs and the code. Values of an integer circuit can have
  exponentially many bits, since a circuit can square repeatedly, so its outputs are computed as
  residues: for `M ≠ 0` the evaluator returns the outputs of the circuit reduced modulo `M`
  (`intModularOutputs_code`).

All results are original library infrastructure; no cited theorem is formalized here.

## Main definitions

* `Cslib.Circuits.Arithmetic.IntPIT`: single-output integer arithmetic circuits computing the zero
  polynomial.
* `Cslib.Circuits.Arithmetic.partialDecoderIntCode`: strict polynomial-time decoder for raw
  integer circuit codes.
* `Cslib.Circuits.Arithmetic.intCodeDecoder`: total polynomial-time decoder for raw integer
  circuit codes, backed by `partialDecoderIntCode`.
* `Cslib.Circuits.Arithmetic.intModularOutputs`: outputs of a raw integer circuit code modulo a
  runtime modulus.

## Main results

* `Cslib.Circuits.Arithmetic.mem_IntPIT_iff_forall_eval_zero`: an integer circuit lies in `IntPIT`
  if and only if it evaluates to `0` at every integer point.
* `Cslib.Circuits.Arithmetic.polyTimeReducible_IntPIT_PIT`: `IntPIT` reduces to `PIT` in
  polynomial time.
* `Cslib.Circuits.Arithmetic.computableInPolyTime_intModularOutputs`: the modular evaluator runs
  in polynomial time.
* `Cslib.Circuits.Arithmetic.intModularOutputs_code`: on the code of a circuit it returns the
  residues of the circuit's integer outputs.
* `Cslib.Circuits.Arithmetic.intCast_eval_eq_eval_map`: casting an integer circuit's output into a
  commutative ring `R` agrees with evaluating its `Int.castRingHom R`-mapped formal polynomial.

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits Cslib.Complexity MvPolynomial Turing.MultiTapeTM ComputableInPolyTime

/-- **Integer polynomial identity testing (`IntPIT`)**: single-output integer arithmetic circuits
whose formal output polynomial in `MvPolynomial (Fin n) ℤ` is `0`. -/
@[expose] def IntPIT : Set (Σ n, Circuit (arithSignature ℤ) n 1) :=
  {p | p.2.polynomial 0 = 0}

/-- Membership in `IntPIT` means the formal output polynomial `c.polynomial 0` vanishes. -/
@[simp] theorem mem_IntPIT {n : ℕ} (c : Circuit (arithSignature ℤ) n 1) :
    (⟨n, c⟩ : Σ m, Circuit (arithSignature ℤ) m 1) ∈ IntPIT ↔ c.polynomial 0 = 0 :=
  Iff.rfl

/-- Over the infinite domain `ℤ`, an integer arithmetic circuit computes the formal zero polynomial
if and only if it evaluates to `0` at every integer input vector. -/
theorem mem_IntPIT_iff_forall_eval_zero {n : ℕ} (c : Circuit (arithSignature ℤ) n 1) :
    (⟨n, c⟩ : Σ m, Circuit (arithSignature ℤ) m 1) ∈ IntPIT ↔
      ∀ x : Fin n → ℤ, c.eval (arithInterpretation ℤ) x 0 = 0 :=
  c.polynomial_eq_zero_iff_forall_eval_eq_zero 0

/-- Reading the integer constants of a circuit as rationals keeps its identity-testing answer:
the rational circuit computes the zero polynomial exactly when the integer circuit does. -/
theorem mapOp_intCast_mem_PIT_iff {n : ℕ} (c : Circuit (arithSignature ℤ) n 1) :
    (⟨n, c.mapOp (ArithOp.map (Int.cast : ℤ → ℚ))⟩ : Σ m, Circuit (arithSignature ℚ) m 1) ∈ PIT ↔
      (⟨n, c⟩ : Σ m, Circuit (arithSignature ℤ) m 1) ∈ IntPIT := by
  change (c.mapOp (ArithOp.map (Int.castRingHom ℚ))).polynomial 0 = 0 ↔ c.polynomial 0 = 0
  rw [Circuit.polynomial_mapOp_ringHom]
  exact map_eq_zero_iff _ (map_injective _ Int.cast_injective)

/-- **`IntPIT` reduces to `PIT` in polynomial time.** The reduction keeps the gates and wires of
an encoded integer circuit and rewrites each constant from sign-magnitude binary
(`encIntArithCircuit 1`) to a rational with denominator `1` (`encRatArithCircuit 1`). -/
theorem polyTimeReducible_IntPIT_PIT :
    PolyTimeReducible (encIntArithCircuit 1) (encRatArithCircuit 1) IntPIT PIT := by
  refine ⟨fun p => ⟨p.1, p.2.mapOp (ArithOp.map (Int.cast : ℤ → ℚ))⟩, ?_,
    fun p => (mapOp_intCast_mem_PIT_iff p.2).symm⟩
  have hview := Circuit.computableInPolyTime_arity_code (σ := arithSignature ℤ)
    (ArithOp.encoding encIntBin) 1
  have hcast : ComputableInPolyTime
      (fun p : (Σ n, Circuit (arithSignature ℤ) n 1) × ℤ => (p.2 : ℚ))
      (encProd (encIntArithCircuit 1) encIntBin) encRat := by polytime
  have hmap := computableInPolyTime_code_arithOp_map (f := fun _ (z : ℤ) => (z : ℚ))
    hview.snd' hcast
  exact (hview.fst'.prod hmap).of_enc_eq fun p => by
    rw [Circuit.encCircuit_apply, Circuit.code_mapOp]

/-! ### Decoding raw integer circuit codes -/

/-- Strict polynomial-time partial decoder for tagged arithmetic operations, from one for their
constants. -/
private def partialDecoderArithOp {F : Type} {eF : F ↪ List Bool} (D : PartialDecoder eF) :
    PartialDecoder (ArithOp.encoding eF) where
  decode word :=
    ((PartialDecoder.sum (.ofDecoder Decoder.bool) D).decode word).map ArithOp.equivSum.symm
  decode_eq_some_iff word op := by
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨tag, htag, rfl⟩
      simpa [ArithOp.encoding] using (PartialDecoder.decode_eq_some_iff _ _ _).mp htag
    · intro h
      exact ⟨ArithOp.equivSum op, (PartialDecoder.decode_eq_some_iff _ _ _).mpr h, by simp⟩
  computable :=
    (PartialDecoder.sum (.ofDecoder Decoder.bool) D).computable.of_enc_eq fun word => by
      cases (PartialDecoder.sum (.ofDecoder Decoder.bool) D).decode word <;>
        simp [ArithOp.encoding]

/-- Strict polynomial-time partial decoder for raw integer arithmetic circuit codes
(`encIntArithCode`): a word decodes exactly when it is the encoding of a gate list and an output
list, to that pair. Whether the pair is the code of a circuit is a separate check
(`computableInPolyTime_isSome_ofCode`). -/
def partialDecoderIntCode : PartialDecoder encIntArithCode :=
  Circuit.partialDecoderCode (partialDecoderArithOp (.ofDecoder Decoder.intBin))

/-- A total decoder for raw integer circuit codes, backed by `partialDecoderIntCode`. -/
def intCodeDecoder : Decoder encIntArithCode where
  decode w := (partialDecoderIntCode.decode w).getD ([], [])
  decode_enc c := by rw [partialDecoderIntCode.decode_enc]; rfl
  computable :=
    (ComputableInPolyTime.optionGetDWithInput partialDecoderIntCode.computable
      (ComputableInPolyTime.const ([], []))).exists_degree

/-! ### Evaluation with a runtime modulus -/

/-- The framed binary modulus and the framed list of binary inputs, then the raw integer circuit
code (`encIntArithCode`). -/
abbrev encIntModularEvalArgs :
    (ℕ × List ℕ × (List (ArithOp ℤ × List ℕ) × List ℕ)) ↪ List Bool :=
  encProd encNat (encProd (encList encNat) encIntArithCode)

/-- Evaluate the designated outputs of a raw integer circuit code modulo a runtime modulus `M`:
every integer constant `z` is replaced by its residue `(z % M).toNat`, and the resulting code with
natural constants is evaluated by `modularOutputs`. As there, invalid wire references read zero
and modulus zero uses modulus one. -/
@[expose] def intModularOutputs (M : ℕ) (xs : List ℕ)
    (code : List (ArithOp ℤ × List ℕ) × List ℕ) : List ℕ :=
  modularOutputs M xs
    (code.1.map fun g => (ArithOp.map (fun z : ℤ => (z % (M : ℤ)).toNat) g.1, g.2), code.2)

/-- One multi-tape machine evaluates encoded integer arithmetic circuit codes in polynomial time
with the modulus supplied in binary. The runtime charges the whole input, including the bit
lengths of the modulus, the inputs and every integer constant. -/
theorem computableInPolyTime_intModularOutputs :
    ComputableInPolyTime (fun q => intModularOutputs q.1 q.2.1 q.2.2) encIntModularEvalArgs
      (encList encNat) := by
  have hres : ComputableInPolyTime
      (fun p : (ℕ × List ℕ × (List (ArithOp ℤ × List ℕ) × List ℕ)) × ℤ =>
        (p.2 % (p.1.1 : ℤ)).toNat) (encProd encIntModularEvalArgs encIntBin) encNat := by
    polytime
  have hcode := computableInPolyTime_code_arithOp_map
    (f := fun (q : ℕ × List ℕ × (List (ArithOp ℤ × List ℕ) × List ℕ)) (z : ℤ) =>
      (z % (q.1 : ℤ)).toNat)
    (code := fun q => q.2.2) (encIn := encIntModularEvalArgs) (by polytime) hres
  exact computableInPolyTime_modularOutputs.comp
    ((by polytime : ComputableInPolyTime (fun q => q.1) encIntModularEvalArgs encNat).prod
      ((by polytime : ComputableInPolyTime (fun q => q.2.1) encIntModularEvalArgs
        (encList encNat)).prod hcode))

/-- **Modular evaluation of an integer circuit.** For a nonzero modulus `M`, running the
runtime-modulus evaluator on the code of an integer circuit `c` and the residues of an integer
point `x` returns the residues modulo `M` of the integer outputs of `c` at `x`. -/
theorem intModularOutputs_code {M N K : ℕ} [NeZero M] (c : Circuit (arithSignature ℤ) N K)
    (x : Fin N → ℤ) :
    intModularOutputs M (List.ofFn fun i => ((x i : ℤ) : ZMod M).val) c.code =
      List.ofFn fun j => ((c.eval (arithInterpretation ℤ) x j : ℤ) : ZMod M).val := by
  let φ := Int.castRingHom (ZMod M)
  have hval : ∀ op : ArithOp ℤ, ArithOp.map (fun z : ℤ => (z % (M : ℤ)).toNat) op =
      ArithOp.map ZMod.val (ArithOp.map φ op) := by
    rintro (_ | _ | z)
    · rfl
    · rfl
    · change ArithOp.const (z % (M : ℤ)).toNat = ArithOp.const (z : ZMod M).val
      rw [← ZMod.val_intCast, Int.toNat_natCast]
  have hcode : (c.code.1.map fun g => (ArithOp.map (fun z : ℤ => (z % (M : ℤ)).toNat) g.1, g.2),
      c.code.2) = ((c.mapOp (ArithOp.map φ)).mapOp (ArithOp.map ZMod.val)).code := by
    simp only [Circuit.code_mapOp, List.map_map, Function.comp_def, hval]
  have heval : (c.mapOp (ArithOp.map φ)).eval (arithInterpretationWith (ZMod M) id) (φ ∘ x) =
      φ ∘ c.eval (arithInterpretationWith ℤ id) x := by
    funext j
    rw [Circuit.eval_mapOp (I := arithInterpretationWith ℤ (id ∘ φ))]
    exact (Circuit.map_eval_arith φ c id x j).symm
  rw [intModularOutputs, hcode]
  refine (modularOutputs_code (c.mapOp (ArithOp.map φ)) (φ ∘ x)).trans ?_
  change List.ofFn (ZMod.val ∘
    (c.mapOp (ArithOp.map φ)).eval (arithInterpretationWith (ZMod M) id) (φ ∘ x)) = _
  rw [heval]
  rfl

/-- Integer casting into a commutative ring `R` commutes with evaluating an integer arithmetic
circuit and mapping its formal polynomial via `Int.castRingHom R`. -/
theorem intCast_eval_eq_eval_map {R : Type*} [CommRing R] {n : ℕ}
    (c : Circuit (arithSignature ℤ) n 1) (x : Fin n → ℤ) :
    ((c.eval (arithInterpretation ℤ) x 0 : ℤ) : R) =
      MvPolynomial.eval (fun i => ((x i : ℤ) : R))
        (MvPolynomial.map (Int.castRingHom R) (c.polynomial 0)) := by
  rw [← Circuit.eval_polynomial]
  exact MvPolynomial.map_eval (Int.castRingHom R) x (c.polynomial 0)

end Cslib.Circuits.Arithmetic
