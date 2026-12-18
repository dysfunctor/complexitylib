/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.Ary.Packed.Interpolation
public import CslibFrontier.Computability.TreeEval.Reader.Cert.Residue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Modular Lagrange basis evaluation within binary argument space

The counter in `basisWeight p s a x` is stored in binary. Every modular accumulator is bounded
by `p+1`, including malformed zero-modulus inputs. Thus the alphabet cardinality `s` contributes
its binary encoding length, rather than `s` cells of work space. The native arithmetic
certificates and bounded-counter iteration implement every multiplication, inverse and factor.

## Main definitions

* `Cslib.TreeEval.Ary.Packed.encBasisArgs`: encode `(p,s,a,x)` in binary.

## Main results

* `Cslib.TreeEval.Ary.Packed.basisWeight_inSpace`: the full scalar basis weight is computable
  in native work space linear in the encoded arguments.

This certifies one interpolation weight, not the full grid sum or a Tree Evaluation machine.
-/

public section

namespace Cslib.TreeEval.Ary.Packed

open Reader Turing MultiTapeTM ComputableInSpaceWithOutput

/-- Binary encoding of four natural parameters, in the order `(p,s,a,x)` for `basisWeight`. -/
abbrev encBasisArgs : ℕ × ℕ × ℕ × ℕ ↪ List Bool :=
  encProd encNat (encProd encNat (encProd encNat encNat))

attribute [local fun_prop] addMod_inSpace mulMod_inSpace negMod_inSpace unitInv_inSpace

/-- A single factor uses only linear space in its four binary arguments `(p,a,j,x)`. -/
theorem basisFactor_inSpace :
    ComputableInSpaceWithOutput (fun q : ℕ × ℕ × ℕ × ℕ => basisFactor q.1 q.2.1 q.2.2.1 q.2.2.2)
      encBasisArgs encNat fun q => (encBasisArgs q).length := by
  space [basisFactor]

attribute [local fun_prop] basisFactor_inSpace

private enc_structure encBasisState : BasisState where
  modulus : encNat, symbol : encNat, point : encNat, counter : encNat, acc : encNat

private theorem basisStep_inSpace :
    ComputableInSpaceWithOutput basisStep encBasisState encBasisState fun q =>
      (encBasisState q).length := by
  space [basisStep]

/-- Input bundle `(modulus, alphabet, symbol, point)` for univariate basis-weight evaluation. -/
private structure BasisArgs where
  /-- Field prime modulus `p`. -/
  modulus : ℕ
  /-- Alphabet size `s`. -/
  alphabet : ℕ
  /-- Target interpolation node `a`. -/
  symbol : ℕ
  /-- Evaluation point `x`. -/
  point : ℕ

/-- Private right-nested `encProd` framing for `BasisArgs`: binary `modulus`, `alphabet`,
`symbol`, and `point` (`encNat`) in field order, matching `encBasisArgs` bit-for-bit. -/
private enc_structure encBasisArgsStruct : BasisArgs where
  modulus : encNat, alphabet : encNat, symbol : encNat, point : encNat

/-- The complete basis weight, including its binary counter, is computed in native work space
linear in the binary encodings of `(p,s,a,x)`. The statement is total: no prime or positivity
hypothesis is needed for the resource certificate. -/
theorem basisWeight_inSpace :
    ComputableInSpaceWithOutput (fun q : ℕ × ℕ × ℕ × ℕ => basisWeight q.1 q.2.1 q.2.2.1 q.2.2.2)
      encBasisArgs encNat fun q => (encBasisArgs q).length := by
  have hstates (q : BasisArgs) (j : ℕ) (hj : j ≤ q.alphabet) :
      (encBasisState (basisStep^[j] ⟨q.modulus, q.symbol, q.point, 0, 1 % q.modulus⟩)).length ≤
        16 * ((encBasisArgsStruct q).length + 1) := by
    have hc := iterate_basisStep_counter q.modulus q.symbol q.point j
    have hacc := length_encNat_mono (basisWeight_le q.modulus j q.symbol q.point)
    have hs := length_encNat_mono hj
    have hsucc := length_encNat_add_le_add q.modulus 1
    have h1 : (encNat 1).length = 1 := rfl
    have heq : basisStep^[j] ⟨q.modulus, q.symbol, q.point, 0, 1 % q.modulus⟩ =
        ⟨q.modulus, q.symbol, q.point, j, basisWeight q.modulus j q.symbol q.point⟩ :=
      BasisState.ext hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 rfl
    rw [heq]
    enc_len [encBasisState_apply, encBasisStateFields, encBasisArgsStruct_apply,
      encBasisArgsStructFields] at hacc hs hsucc ⊢
  have hrun : ComputableInSpaceWithOutput
      (fun q : BasisArgs =>
        basisStep^[q.alphabet] ⟨q.modulus, q.symbol, q.point, 0, 1 % q.modulus⟩)
      encBasisArgsStruct encBasisState (fun q => (encBasisArgsStruct q).length) :=
    budget_iterate (by space) (by space) basisStep_inSpace hstates
      (.of_le_linear 16 16 fun _ => le_rfl)
  exact (encBasisState_acc_budget hrun).of_encIn_eq (encIn' := encBasisArgs)
    (fun q : ℕ × ℕ × ℕ × ℕ => (⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩ : BasisArgs)) fun _ => rfl

end Cslib.TreeEval.Ary.Packed
