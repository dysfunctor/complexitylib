/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.Ary.Packed.GateInterpolation
public import CslibFrontier.Computability.TreeEval.Ary.Packed.InterpolationSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Packed grid weights in native work space

A grid assignment is consumed by repeated division by the alphabet cardinality. The coordinate
counter, remaining assignment and modular accumulator are all stored in binary. Their sizes are
bounded by the encoded inputs even if the requested coordinate count exceeds the supplied point's
length, or the modulus or alphabet cardinality is zero.

## Main definitions

* `Cslib.TreeEval.Ary.Packed.encGridWeightArgs`: encode `((p,s,n,k),x)`.

## Main results

* `Cslib.TreeEval.Ary.Packed.gridWeight_inSpace`: the complete product of coordinate weights is
  computed in native work space linear in the encoded arguments, without a unary charge for
  the coordinate count or alphabet cardinality.

The table-query sum and the full Tree Evaluation machine remain separate obligations.
-/

public section

namespace Cslib.TreeEval.Ary.Packed

open Reader Turing MultiTapeTM ComputableInSpaceWithOutput

/-- Encode the modulus, alphabet size, coordinate count, assignment index and point in binary. -/
abbrev encGridWeightArgs : (ℕ × ℕ × ℕ × ℕ) × List ℕ ↪ List Bool :=
  encProd encBasisArgs (encList encNat)

/-- All intermediate products fit within the modulus plus one, including malformed zero
moduli and the empty product. -/
theorem gridWeight_le (p s n k : ℕ) (x : List ℕ) : gridWeight p s n k x ≤ p + 1 := by
  cases n with
  | zero => exact (Nat.mod_le _ _).trans (by omega)
  | succ n =>
    rw [gridWeight, Function.iterate_succ_apply']
    simp only [gridWeightStep]
    split_ifs with hz
    · omega
    · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hz)).le.trans (by omega)

private enc_structure encGridWeightState : GridWeightState where
  coord : encNat, rem : encNat, acc : encNat

private structure GridWeightLoopState where
  modulus : ℕ
  alphabet : ℕ
  point : List ℕ
  state : GridWeightState

private instance : Inhabited GridWeightLoopState := ⟨⟨0, 0, [], default⟩⟩

private enc_structure encGridWeightLoopState : GridWeightLoopState where
  modulus : encNat, alphabet : encNat, point : (encList encNat), state : encGridWeightState

private def gridWeightStateStep (q : GridWeightLoopState) : GridWeightLoopState :=
  { q with state := gridWeightStep q.modulus q.alphabet q.point q.state }

attribute [local fun_prop] basisWeight_inSpace mulMod_inSpace

private theorem gridWeightStateStep_inSpace :
    ComputableInSpaceWithOutput gridWeightStateStep encGridWeightLoopState encGridWeightLoopState
      fun q => (encGridWeightLoopState q).length := by
  space [gridWeightStateStep, gridWeightStep]

private theorem iterate_gridWeightStateStep (p s k : ℕ) (x : List ℕ) (n : ℕ) :
    gridWeightStateStep^[n] ⟨p, s, x, ⟨0, k, 1 % p⟩⟩ =
      ⟨p, s, x, (gridWeightStep p s x)^[n] ⟨0, k, 1 % p⟩⟩ := by
  have h : Function.Semiconj (GridWeightLoopState.mk p s x) (gridWeightStep p s x)
      gridWeightStateStep := fun _ => rfl
  exact (h.iterate_right n ⟨0, k, 1 % p⟩).symm

/-- Input bundle `(modulus, alphabet, coordCount, assignIdx)` for packed grid-basis evaluation. -/
private structure GridBasisArgs where
  /-- Field prime modulus `p`. -/
  modulus : ℕ
  /-- Alphabet size `s`. -/
  alphabet : ℕ
  /-- Number of input coordinates `n`. -/
  coordCount : ℕ
  /-- Flattened assignment index `k`. -/
  assignIdx : ℕ

/-- Private right-nested `encProd` framing for `GridBasisArgs`: binary `modulus`, `alphabet`,
`coordCount`, and `assignIdx` (`encNat`) in field order, matching `encBasisArgs` bit-for-bit. -/
private enc_structure encGridBasisArgs : GridBasisArgs where
  modulus : encNat, alphabet : encNat, coordCount : encNat, assignIdx : encNat

/-- All coordinates of one interpolation weight are evaluated in native work space linear in
`encGridWeightArgs ((p,s,n,k),x)`. No correctness or primality assumptions are needed for this
total resource bound. -/
theorem gridWeight_inSpace :
    ComputableInSpaceWithOutput (fun q : (ℕ × ℕ × ℕ × ℕ) × List ℕ =>
      gridWeight q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
      encGridWeightArgs encNat fun q => (encGridWeightArgs q).length := by
  let encArgs := encProd encGridBasisArgs (encList encNat)
  have hstates (q : GridBasisArgs × List ℕ) (j : ℕ) (hj : j ≤ q.1.coordCount) :
      (encGridWeightLoopState (gridWeightStateStep^[j]
        ⟨q.1.modulus, q.1.alphabet, q.2, ⟨0, q.1.assignIdx, 1 % q.1.modulus⟩⟩)).length ≤
        32 * ((encArgs q).length + 1) := by
    rw [iterate_gridWeightStateStep]
    have hc := gridWeightStep_counters q.1.modulus q.1.alphabet q.1.assignIdx q.2 j
    have hquot := length_encNat_mono (Nat.div_le_self q.1.assignIdx (q.1.alphabet ^ j))
    have hcounter := length_encNat_mono hj
    have hacc := length_encNat_mono (gridWeight_le q.1.modulus q.1.alphabet j q.1.assignIdx q.2)
    have hsucc := length_encNat_add_le_add q.1.modulus 1
    have h1 : (encNat 1).length = 1 := rfl
    have heq : (gridWeightStep q.1.modulus q.1.alphabet q.2)^[j]
          ⟨0, q.1.assignIdx, 1 % q.1.modulus⟩ =
        ⟨j, q.1.assignIdx / q.1.alphabet ^ j,
          gridWeight q.1.modulus q.1.alphabet j q.1.assignIdx q.2⟩ :=
      GridWeightState.ext hc.1 hc.2 rfl
    rw [heq]
    enc_len [encGridWeightLoopState_apply, encGridWeightLoopStateFields,
      encGridWeightState_apply, encGridWeightStateFields, encArgs,
      encGridBasisArgs_apply, encGridBasisArgsFields] at hquot hcounter hacc hsucc ⊢
  have hrun : ComputableInSpaceWithOutput
      (fun q : GridBasisArgs × List ℕ => gridWeightStateStep^[q.1.coordCount]
        ⟨q.1.modulus, q.1.alphabet, q.2, ⟨0, q.1.assignIdx, 1 % q.1.modulus⟩⟩)
      encArgs encGridWeightLoopState (fun q => (encArgs q).length) :=
    budget_iterate (by space) (by space) gridWeightStateStep_inSpace hstates
      (.of_le_linear 32 32 fun _ => le_rfl)
  have hstruct : ComputableInSpaceWithOutput
      (fun q : GridBasisArgs × List ℕ =>
        gridWeight q.1.modulus q.1.alphabet q.1.coordCount q.1.assignIdx q.2)
      encArgs encNat (fun q => (encArgs q).length) :=
    (encGridWeightState_acc_budget (encGridWeightLoopState_state_budget hrun)).of_enc_eq fun q => by
      rw [iterate_gridWeightStateStep]
      rfl
  exact hstruct.of_encIn_eq (encIn' := encGridWeightArgs)
    (fun q : (ℕ × ℕ × ℕ × ℕ) × List ℕ =>
      ((⟨q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2⟩ : GridBasisArgs), q.2))
    fun _ => rfl

end Cslib.TreeEval.Ary.Packed
