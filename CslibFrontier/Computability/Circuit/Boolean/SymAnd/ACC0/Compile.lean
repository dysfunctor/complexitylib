/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.Evaluate
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Choose
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.Finset.DecodeFinEquiv
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Nat.ResidueSum
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Algorithmic compilation of ACC⁰ circuits into `SYM ∘ AND` circuits

This module formalizes the algorithmic clause of Williams's translation from constant-depth `ACC⁰`
circuits to quasi-polynomial `SYM ∘ AND` circuits ([Williams2014], Lemma 4.1, Section 4, p. 14 and
Appendix A in the author's full version of 31 July 2012): given an encoded single-output circuit `C`
over `Unbounded.extSignature` with `MOD_m` gates (`m > 0`) of depth at most `d`, on `n` inputs with
`s = C.size` gates, a native multi-tape Turing machine computes an encoding of the canonical
`SYM ∘ AND` circuit `ACC0ToSymAnd.compile` (and in particular `C.toSymAnd m`) together with the
parameters `SymOutParam` of its symmetric output gate in time and space
`O((|enc C| + 1) ^ C₀ * 2 ^ (C₀ * (⌊log₂ (n + s)⌋ + 2) ^ K))` where `K = 5 ^ (d * (m + 2)) + 1`.

## Construction

The symmetric gate produced by `SymAnd.collapseRun` over `top ℓ` has the closed form
`SymOutParam.eval p z = decide (p.thresh < 2 * p.mods.foldr (fun M acc => acc % M) z)`, which is
polynomial-time in the binary encodings of `p` and `z` (`SymOutParam.computableInPolyTime_eval`).

To certify the `2 ^ polylog(n + s)` multi-tape Turing machine cleanly without hand-assembling
nested streaming loops, the compiler separates:

1. **Unary budget materialization (`computableInO_pow2_unary`)**: `k ↦ 2 ^ k` from binary `encNat`
   to unary `encUnary` by `k` doubling steps using `ComputableInOWithOutput.iterate`.
2. **Budget-capped polynomial-time compilation**: given `(c, U)` with unary budget `U`, build the
   binary-field power table over `𝔽_{2^(2ℓ+2)}`, represent each collapsed layer as a weighted list
   of strictly increasing slot-index subsets `(S, mult)` capped at length `U`, evaluate
   `amplifiedCount` and the subset Möbius transform modulo `M_j = p_j ^ (B_j + 1)` in pure `ℕ`
   arithmetic, and finally restrict to input slots and expand multiplicities into a
   `SymAndInstance`. When `U = 2 ^ E_budget(c)` for `E_budget(c) = (B₀ + 2) * (2 * B₀) ^ (5 ^ L)`,
   every cap is inactive and the output equals `ACC0ToSymAnd.compile` identically.

## Main definitions

* `Cslib.Circuits.Boolean.SymAnd.SymOutParam`, `.encSymOutParam`, `.SymOutParam.eval`:
  the nested-modulus majority output gate of a collapsed `ACC⁰ → SYM ∘ AND` circuit.
* `Cslib.Circuits.Boolean.SymAnd.compileSymAndFixed`: executable `SYM ∘ AND` compiler for a fixed
  tower depth `d` and modulus `m`.
* `Cslib.Circuits.Boolean.SymAnd.compileToSymAnd`: executable compiler matching `Circuit.toSymAnd`
  for all circuits of depth at most `d`.
* `Cslib.Circuits.Boolean.SymAnd.SymCountParam`, `.encSymCountParam`,
  `.SymCountParam.decodeCount`: seed-averaged rounding decoder for multi-output `ACC⁰` sum
  compilation.
* `Cslib.Circuits.Boolean.SymAnd.MultiOutACC0`, `.encMultiOutACC0`, `.MultiOutACC0.sumEval`:
  multi-output `Unbounded.extSignature` circuits and their exact output sum.
* `Cslib.Circuits.Boolean.SymAnd.compileMultiSumFixed`: executable seed-averaged Beigel–Tarui
  multi-output sum compiler.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.length_encSymOutParam_le`: encoding length bound for
  `SymOutParam` in terms of `thresh`, `mods.length`, and max modulus bit-length.
* `Cslib.Circuits.Boolean.SymAnd.SymOutParam.computableInPolyTime_eval`: evaluating the collapsed
  symmetric output gate is polynomial-time in binary.
* `Cslib.Circuits.Boolean.SymAnd.SymCountParam.computableInPolyTime_decodeCount`: evaluating the
  seed-averaged rounding decoder is polynomial-time in binary.
* `Cslib.Circuits.Boolean.SymAnd.computableInO_pow2_unary`: `2 ^ k` in unary from binary `k`.
* `Cslib.Circuits.Boolean.SymAnd.compileSymAndFixed_eq_compile`,
  `Cslib.Circuits.Boolean.SymAnd.eval_compileSymAndFixed`,
  `Cslib.Circuits.Boolean.SymAnd.compileToSymAnd_eq_toSymAnd`: exact agreement with
  `ACC0ToSymAnd.compile` and `Circuit.toSymAnd`.
* `Cslib.Circuits.Boolean.SymAnd.computableInO_compileSymAndFixed`,
  `Cslib.Circuits.Boolean.SymAnd.computableInO_compileToSymAnd`: Williams's Lemma 4.1 on native
  multi-tape Turing machines.
* `Cslib.Circuits.Boolean.SymAnd.decodeCount_compileMultiSumFixed`,
  `Cslib.Circuits.Boolean.SymAnd.compileMultiSumFixed_bounds`,
  `Cslib.Circuits.Boolean.SymAnd.computableInO_compileMultiSumFixed`: exactness, shape/size
  bounds, and native multi-tape Turing machine complexity for `compileMultiSumFixed`.

## References

* [R. Beigel, J. Tarui, *On ACC*][BeigelTarui1994]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open Finset BitString Polynomial Turing.MultiTapeTM
open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.ACC0ToSymAnd
open Cslib.BinaryField

/-! ### 1. Nested-modulus majority output gate (`SymOutParam`) -/

/-- Parameters of the symmetric output gate of a collapsed `ACC⁰ → SYM ∘ AND` circuit:
a majority threshold `thresh` (specifically `2 ^ (2 * ℓ + 2)`) and the list `mods` of
collapse-step moduli `[M₀, …, M_{L-1}]` applied right-to-left (`z ↦ (((z % M_{L-1}) …) % M₀)`). -/
structure SymOutParam where
  /-- Majority threshold (`thresh < 2 * reducedCount`). -/
  thresh : ℕ
  /-- Moduli applied right-to-left to the satisfied-AND count. -/
  mods : List ℕ
  deriving DecidableEq

/-- Binary-tape encoding of `SymOutParam`: binary threshold `thresh` (`encNat`) paired with
the framed list of binary moduli (`encList encNat`). -/
enc_structure encSymOutParam : SymOutParam where
  thresh : encNat, mods : (encList encNat)

/-- Encoding length bound for `SymOutParam` in terms of `thresh`, `mods.length`, and max modulus
bit-length. -/
theorem length_encSymOutParam_le (p : SymOutParam) {B : ℕ}
    (hB : ∀ M ∈ p.mods, M.size ≤ B) :
    (encSymOutParam p).length ≤ 2 * p.thresh.size + p.mods.length * (2 * B + 1) + 1 := by
  have hth : (encNat p.thresh).length = p.thresh.size := Nat.size_eq_bits_len p.thresh
  have hmods := length_encList_le encNat p.mods (b := B) fun M hM => by
    rw [encNat_apply]
    simpa only [← Nat.size_eq_bits_len] using hB M hM
  enc_len [encSymOutParam_apply]

/-- Apply a list of moduli right-to-left:
`nestedMod [M₀, …, M_{r-1}] z = (((z % M_{r-1}) …) % M₀)`. -/
@[expose] def SymOutParam.nestedMod (mods : List ℕ) (z : ℕ) : ℕ :=
  mods.foldr (fun M acc => acc % M) z

/-- Evaluate the collapsed symmetric output gate at satisfied-AND count `z`. -/
@[expose] def SymOutParam.eval (p : SymOutParam) (z : ℕ) : Bool :=
  decide (p.thresh < 2 * SymOutParam.nestedMod p.mods z)

private theorem nestedMod_eq_foldl_reverse (mods : List ℕ) (z : ℕ) :
    SymOutParam.nestedMod mods z = mods.reverse.foldl (fun acc M => acc % M) z := by
  simp only [SymOutParam.nestedMod, List.foldl_reverse]

private theorem computableInPolyTime_nestedMod {α : Type} {encA : α ↪ List Bool}
    {f : α → List ℕ} (hf : ComputableInPolyTime f encA (encList encNat)) :
    ComputableInPolyTime (fun q : α × ℕ => SymOutParam.nestedMod (f q.1) q.2)
      (encProd encA encNat) encNat :=
  (ComputableInPolyTime.foldl_inv (by polytime) (by fun_prop) ComputableInPolyTime.binary_mod
    (fun q acc => acc ≤ q.2) (fun _ => le_rfl)
    (fun _ _ _ _ h => (Nat.mod_le _ _).trans h)
    (ComputableInPolyTime.snd encA encNat).polyBounded_length
    (fun _ _ h => length_encNat_mono h)).of_enc_eq fun q =>
      congrArg encNat (nestedMod_eq_foldl_reverse (f q.1) q.2)

/-- Evaluating `SymOutParam.eval` is polynomial-time in the binary encodings of `p` and `z`. -/
theorem SymOutParam.computableInPolyTime_eval :
    ComputableInPolyTime (fun q : SymOutParam × ℕ => q.1.eval q.2)
      (encProd encSymOutParam encNat) encBool := by
  have hred := computableInPolyTime_nestedMod (f := SymOutParam.mods) (by fun_prop)
  unfold SymOutParam.eval
  fun_prop

/-- Parameters decoding the exact integer count `∑ j : Fin M, (C.eval x j).toNat` from the
satisfied-AND count `z` of a seed-averaged collapsed `SymAnd` circuit via right-to-left nested
modular reduction followed by nearest-multiple-of-`2 ^ seedBits` rounding:
`(SymOutParam.nestedMod mods z + 2 ^ (seedBits - 1)) / 2 ^ seedBits`. -/
structure SymCountParam where
  /-- Binary field degree `κ ≥ 1` (number of seeds is `2 ^ seedBits`, encoded in unary). -/
  seedBits : ℕ
  /-- Prime-power collapse moduli `[M₀, …, M_{L - 1}]` applied right-to-left. -/
  mods : List ℕ
  deriving DecidableEq

/-- Binary-tape encoding of `SymCountParam`: unary `seedBits` (`encUnary`) paired with the framed
list of binary moduli (`encList encNat`). -/
enc_structure encSymCountParam : SymCountParam where
  seedBits : encUnary, mods : (encList encNat)

/-- Decode the exact number of `true` outputs in `{0, …, M}` from a collapsed satisfied-AND
count `z`. -/
@[expose] def SymCountParam.decodeCount (p : SymCountParam) (z : ℕ) : ℕ :=
  (SymOutParam.nestedMod p.mods z + 2 ^ (p.seedBits - 1)) / 2 ^ p.seedBits

/-- Evaluating `SymCountParam.decodeCount` is polynomial-time in `encSymCountParam` and binary
`z`. -/
theorem SymCountParam.computableInPolyTime_decodeCount :
    ComputableInPolyTime (fun q : SymCountParam × ℕ => q.1.decodeCount q.2)
      (encProd encSymCountParam encNat) encNat := by
  have hred := computableInPolyTime_nestedMod (f := SymCountParam.mods) (by fun_prop)
  have hhalf : ComputableInPolyTime (fun q : SymCountParam × ℕ => 2 ^ (q.1.seedBits - 1))
      (encProd encSymCountParam encNat) encNat :=
    ComputableInPolyTime.binary_two_pow.comp (by polytime)
  have hfull : ComputableInPolyTime (fun q : SymCountParam × ℕ => 2 ^ q.1.seedBits)
      (encProd encSymCountParam encNat) encNat :=
    ComputableInPolyTime.binary_two_pow.comp (by fun_prop)
  exact (ComputableInPolyTime.binary_div' (ComputableInPolyTime.binary_add' hred hhalf)
    hfull).of_enc_eq fun _ => rfl

/-- A multi-output circuit over `Unbounded.extSignature` with `numInputs` Boolean inputs and
`numOutputs` Boolean outputs. -/
structure MultiOutACC0 where
  /-- Number of Boolean inputs `n` (encoded in unary). -/
  numInputs : ℕ
  /-- Number of Boolean outputs `M` (encoded in unary). -/
  numOutputs : ℕ
  /-- Underlying multi-output circuit over `Unbounded.extSignature`. -/
  circuit : Circuit Unbounded.extSignature numInputs numOutputs

/-- Binary-tape encoding of `MultiOutACC0`: unary `numInputs`, unary `numOutputs`, and
`Circuit.encCode Unbounded.encExtOp c.circuit.code` (framed gates and framed binary output wire
indices). -/
def encMultiOutACC0 : MultiOutACC0 ↪ List Bool :=
  ⟨fun c => encProd encUnary (encProd encUnary (Circuit.encCode Unbounded.encExtOp))
      (c.numInputs, (c.numOutputs, c.circuit.code)), by
    rintro ⟨n₁, M₁, C₁⟩ ⟨n₂, M₂, C₂⟩ h
    have hp := (encProd encUnary
      (encProd encUnary (Circuit.encCode Unbounded.encExtOp))).injective h
    have hn : n₁ = n₂ := (Prod.mk.inj hp).1
    have hp2 := Prod.mk.inj (Prod.mk.inj hp).2
    have hM : M₁ = M₂ := hp2.1
    subst hn hM
    congr 1
    exact Circuit.code_injective hp2.2⟩

/-- Unfolding formula for `encMultiOutACC0`. -/
theorem encMultiOutACC0_apply (c : MultiOutACC0) :
    encMultiOutACC0 c = encProd encUnary (encProd encUnary (Circuit.encCode Unbounded.encExtOp))
      (c.numInputs, (c.numOutputs, c.circuit.code)) := by
  rfl

/-- Exact integer sum of the `c.numOutputs` Boolean outputs of `c` under `modGate m` on input `x`.
-/
@[expose] def MultiOutACC0.sumEval (c : MultiOutACC0) (m : ℕ) (x : BitString c.numInputs) : ℕ :=
  ∑ j : Fin c.numOutputs, (c.circuit.eval (Unbounded.extInterpretation (modGate m)) x j).toNat

/-! ### 2. Materializing `2 ^ k` in unary from binary `k` -/

private theorem iterate_double (k : ℕ) : (fun u : ℕ => u + u)^[k] 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ']; omega

/-- Materializing `2 ^ k` in unary (`encUnary`) from `k` in binary (`encNat`) runs in time
`O((k + 1) * (2 ^ k + (k + 1) ^ 2))` and space `O(2 ^ k + k)` via `k` doubling passes. -/
theorem computableInO_pow2_unary :
    ComputableInOWithOutput (fun k : ℕ => 2 ^ k) encNat encUnary
      (fun k => (k + 1) * (2 ^ k + (k + 1) ^ 2))
      (fun k => 2 ^ k + k) := by
  have hstep : ComputableInOWithOutput (fun u : ℕ => u + u) encUnary encUnary
      (fun u => u + u) (fun u => u + u) := by
    have h0 : ComputableInOWithOutput (fun u : ℕ => u + u) encUnary encUnary
        (fun u => (encUnary u).length + (encUnary u).length)
        (fun u => (encUnary u).length + (encUnary u).length) :=
      (ComputableInOWithOutput.id' (encMid := encUnary)).append (g := fun u => u + u)
        (enc₂ := encUnary)
        (ComputableInOWithOutput.id' (encMid := encUnary))
        fun u => by simp only [encUnary_apply, List.replicate_append_replicate]
    simpa only [encUnary_apply, List.length_replicate] using h0
  have hpow_le : ∀ k j, j ≤ k → 2 ^ j + 2 ^ j ≤ 2 * 2 ^ k := fun k j hj => by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hj; omega
  have hit := ComputableInOWithOutput.iterate
    (hn := ComputableInOWithOutput.id' (encMid := encNat))
    (hinit := ComputableInOWithOutput.const (encIn := encNat) (encMid := encUnary) 1)
    (hstep := hstep)
    (R := fun k => 2 * 2 ^ k) (Q := fun k => 2 * 2 ^ k) (B := fun k => 2 ^ k)
    (fun k j hj => by rw [iterate_double]; exact hpow_le k j hj)
    (fun k j hj => by rw [iterate_double]; exact hpow_le k j hj)
    (fun k j hj => by
      rw [iterate_double, encUnary_apply, List.length_replicate]
      exact Nat.pow_le_pow_right (by decide) hj)
  have hfun : (fun k : ℕ => (fun u : ℕ => u + u)^[k] 1) = fun k : ℕ => 2 ^ k :=
    funext iterate_double
  rw [hfun] at hit
  have hlen : ∀ k : ℕ, (encNat k).length ≤ k := fun k => by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_self k
  refine hit.mono 6 (fun k => ?_) (fun k => by have := hlen k; omega)
  have hlk := hlen k
  have hsq : ((encNat k).length + 1) ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : k ≤ (k + 1) ^ 2 := (Nat.le_succ k).trans (Nat.le_self_pow two_ne_zero _)
  have h4 : (k + 1) * (2 * 2 ^ k + 2 ^ k + ((encNat k).length + 1) ^ 2) ≤
      3 * ((k + 1) * (2 ^ k + (k + 1) ^ 2)) := by
    calc _ ≤ (k + 1) * (3 * (2 ^ k + (k + 1) ^ 2)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hk_le : k ≤ (k + 1) * (2 ^ k + (k + 1) ^ 2) :=
    h2.trans ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  omega

/-! ### 3. Polynomial-time circuit depth over `Unbounded.extSignature` -/

/-- `min` of a computed binary natural (left) and a computed unary natural (right), output in unary.
Kept explicit so `Min.min` search on `encUnary` does not branch against `binary_min_unary'`. -/
theorem binary_min_unary_left' {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableInPolyTime left input encNat)
    (hright : ComputableInPolyTime right input encUnary) :
    ComputableInPolyTime (fun a => min (left a) (right a)) input encUnary :=
  (ComputableInPolyTime.binary_min_unary' hright hleft).of_enc_eq fun a =>
    congrArg encUnary (Nat.min_comm (left a) (right a))

/-- Positive modulus helper: returns `1` when `M = 0`, and `M` otherwise. -/
private def posMod (M : ℕ) : ℕ := if M = 0 then 1 else M

private theorem posMod_pos (M : ℕ) : 0 < posMod M := by
  unfold posMod; split_ifs <;> omega

private theorem posMod_eq_of_pos {M : ℕ} (hM : 0 < M) : posMod M = M := by
  unfold posMod; simp [hM.ne']

attribute [local fun_prop] computableInPolyTime_powMod

@[local fun_prop]
private theorem computableInPolyTime_posMod {α : Type} {input : α ↪ List Bool} {fM : α → ℕ}
    (hM : ComputableInPolyTime fM input encNat) :
    ComputableInPolyTime (fun a => posMod (fM a)) input encNat := by
  unfold posMod
  polytime

private theorem computableInPolyTime_subMod {α : Type} {encIn : α ↪ List Bool}
    {fM fa : α → ℕ} (hfM : ComputableInPolyTime fM encIn encNat)
    (hfa : ComputableInPolyTime fa encIn encNat) :
    ComputableInPolyTime (fun x => (fM x + 1 - fa x % fM x) % fM x) encIn encNat :=
  ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_sub' (by fun_prop) (ComputableInPolyTime.binary_mod' hfa hfM))
    hfM

@[local fun_prop]
private theorem computableInPolyTime_extCircuit_arity :
    ComputableInPolyTime (fun c : Σ n, Circuit Unbounded.extSignature n 1 => c.1)
      (Unbounded.encExtCircuit 1) encUnary :=
  (Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature)
    Unbounded.encExtOp 1).fst'

@[local fun_prop]
private theorem computableInPolyTime_extCircuit_gates :
    ComputableInPolyTime (fun c : Σ n, Circuit Unbounded.extSignature n 1 => c.2.code.1)
      (Unbounded.encExtCircuit 1) (encList (Circuit.encGate Unbounded.encExtOp)) :=
  (Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature)
    Unbounded.encExtOp 1).snd'.fst'

@[local fun_prop]
private theorem computableInPolyTime_extCircuit_outputs :
    ComputableInPolyTime (fun c : Σ n, Circuit Unbounded.extSignature n 1 => c.2.code.2)
      (Unbounded.encExtCircuit 1) (encList encNat) :=
  (Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature)
    Unbounded.encExtOp 1).snd'.snd'

/-! ### 4. Budget-capped polynomial-time compiler internals -/

section Internals

/-- Op tag of an extended operation: `0` = NOT, `1` = AND, `2` = OR, `3` = `MOD_m` gate. -/
private def extOpTag : Unbounded.ExtOp → ℕ
  | .ac .not => 0
  | .ac (.and _) => 1
  | .ac (.or _) => 2
  | .gate _ => 3

private theorem extOpTag_eq (op : Unbounded.ExtOp) :
    extOpTag op = if op.toNat = 0 then 0 else (op.toNat - 1) % 3 + 1 := by
  rcases op with ((_ | k | k) | k) <;> simp [extOpTag, Unbounded.ExtOp.toNat]

@[local fun_prop]
private theorem computableInPolyTime_extOpTag :
    ComputableInPolyTime extOpTag Unbounded.encExtOp encUnary := by
  have h : ComputableInPolyTime
      (fun op : Unbounded.ExtOp => if op.toNat = 0 then 0 else (op.toNat - 1) % 3 + 1)
      Unbounded.encExtOp encUnary := by
    have ht := Unbounded.computableInPolyTime_extOp_toNat
    fun_prop
  exact h.of_enc_eq fun op => congrArg encUnary (extOpTag_eq op)

/-- Precomputed context for compiling an encoded `ACC⁰[m]` circuit. All indices and counters are
polynomial in `|enc c|` and stored in unary (`encUnary`). -/
private structure CompileCtx where
  n : ℕ
  g : ℕ
  m : ℕ
  w : ℕ
  nSeed : ℕ
  nSlot : ℕ
  nTotal : ℕ
  /-- `(extOpTag op, wires_in_unary)` for each gate of the circuit. -/
  gates : List (ℕ × List ℕ)
  /-- Deduplicated wire lists (in unary) for each gate of the circuit. -/
  gatesDedup : List (List ℕ)
  /-- `seedPows[r][i]` = `w`-bit power-basis coordinates of `(equivFin.symm r) ^ i` in `𝔽_{2^w}`. -/
  seedPows : List (List (List Bool))
  deriving DecidableEq

private enc_structure encCompileCtx : CompileCtx where
  n : encUnary,
  g : encUnary,
  m : encUnary,
  w : encUnary,
  nSeed : encUnary,
  nSlot : encUnary,
  nTotal : encUnary,
  gates : (encList (encProd encUnary (encList encUnary))),
  gatesDedup : (encList (encList encUnary)),
  seedPows : (encList (encList encBits))

attribute [local irreducible] encCompileCtx

/-- Weighted gate list: each entry `(S, mult)` stores a strictly increasing list of slot indices
`S` (encoded in unary) and a binary multiplicity `mult`. -/
private abbrev WGate := List ℕ × ℕ

private abbrev encWGate : WGate ↪ List Bool := encProd (encList encUnary) encNat

private abbrev encWList : List WGate ↪ List Bool := encList encWGate

/-- The pairs `(p, i)` with `p ≤ m`, `i ≤ m`, `p` prime and `p ^ (i + 1) ∣ m`. -/
private def relList (m : ℕ) : List (ℕ × ℕ) :=
  ((List.range (m + 1)).flatMap fun p => (List.range (m + 1)).map fun i => (p, i)).filter
    fun pi => decide (pi.1.Prime ∧ pi.1 ^ (pi.2 + 1) ∣ m)

private theorem mem_relList_iff {m p i : ℕ} :
    (p, i) ∈ relList m ↔ p < m + 1 ∧ i < m + 1 ∧ p.Prime ∧ p ^ (i + 1) ∣ m := by
  simp only [relList, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p', hp', i', hi', hpi⟩, hcond⟩
    cases hpi
    exact ⟨hp', hi', hcond⟩
  · rintro ⟨hp, hi, hprime, hdvd⟩
    exact ⟨⟨p, hp, i, hi, rfl⟩, hprime, hdvd⟩

/-- The layer schedule for `d` macro rounds and modulus `m`: each round runs `combineQ` (`none`)
after all `digitQ p₀` (`some p₀`) for primes `p₀ ≤ m`. -/
private def layerSpec (d m : ℕ) : List (Option ℕ) :=
  match d with
  | 0 => []
  | d + 1 => (none :: (primes m).map some) ++ layerSpec d m

private theorem length_layerSpec (d m : ℕ) :
    (layerSpec d m).length = d * ((primes m).length + 1) := by
  induction d with
  | zero => simp [layerSpec]
  | succ d ih =>
    simp only [layerSpec, List.length_append, List.length_cons, List.length_map, ih]
    ring

/-! #### Precomputing `seedPows` and `CompileCtx` -/

private def seedPowStep (par : List (List (List Bool)) × List Bool)
    (st : List Bool × List (List Bool)) (_ : ℕ) : List Bool × List (List Bool) :=
  (fieldMul par.1 st.1 par.2, st.1 :: st.2)

private def seedPowsForSeed (tab : List (List (List Bool))) (w nWire r : ℕ) : List (List Bool) :=
  let rBits := (List.range w).map fun j => r.testBit j
  let oneBits := true :: List.replicate (w - 1) false
  ((List.range nWire).foldl (seedPowStep (tab, rBits)) (oneBits, [])).2.reverse

private theorem length_seedPowsForSeed (tab : List (List (List Bool))) (w nWire r : ℕ) :
    (seedPowsForSeed tab w nWire r).length = nWire := by
  have haux : ∀ (l : List ℕ) (st : List Bool × List (List Bool)),
      (l.foldl (seedPowStep (tab, (List.range w).map fun j => r.testBit j)) st).2.length =
        st.2.length + l.length := by
    intro l
    induction l with
    | nil => intro st; simp
    | cons _ ls ih =>
      intro st
      simp only [List.foldl_cons, ih, seedPowStep, List.length_cons]
      omega
  simpa only [seedPowsForSeed, List.length_reverse, List.length_nil, List.length_range, zero_add]
    using haux (List.range nWire) (true :: List.replicate (w - 1) false, [])

private theorem seedPowsForSeed_spec {w : ℕ} (hw : w ≠ 0) (nWire : ℕ) {r : ℕ} (hr : r < 2 ^ w) :
    (seedPowsForSeed (fieldTable w) w nWire r).length = nWire ∧
    ∀ i (hi : i < nWire),
      fieldOfBits (BinaryField.basis hw)
        ((seedPowsForSeed (fieldTable w) w nWire r)[i]'(by
          rw [length_seedPowsForSeed]; exact hi)) =
        ((BinaryField.equivFin hw).symm ⟨r, hr⟩) ^ i := by
  set tab := fieldTable w
  set rBits := (List.range w).map fun j => r.testBit j
  set oneBits := true :: List.replicate (w - 1) false
  have htab : IsMulTable (BinaryField.basis hw) tab := isMulTable_fieldTable hw
  have hone : fieldOfBits (BinaryField.basis hw) oneBits = 1 := by
    have heq : fieldOfBits (BinaryField.basis hw) oneBits =
        fieldOfBits (BinaryField.basis hw) [true] := by
      simp only [fieldOfBits, BinaryField.ofBits]
      refine Finset.sum_congr rfl fun u _ => ?_
      rcases u with ⟨v, _⟩
      cases v <;> simp [oneBits]
    exact heq.trans (fieldOfBits_one hw)
  have hrBits : fieldOfBits (BinaryField.basis hw) rBits =
      (BinaryField.equivFin hw).symm ⟨r, hr⟩ := by
    apply (BinaryField.equivBits hw).injective
    ext j
    rw [equivBits_fieldOfBits hw rBits j, List.getD_eq_getElem _ _ (by simp [rBits])]
    simp [rBits, BinaryField.equivFin, BitString.equivFin_symm_apply]
  have hfold : ∀ k : ℕ,
      let st := (List.range k).foldl (seedPowStep (tab, rBits)) (oneBits, [])
      fieldOfBits (BinaryField.basis hw) st.1 = ((BinaryField.equivFin hw).symm ⟨r, hr⟩) ^ k ∧
      st.2.length = k ∧
      ∀ i, i < k →
        fieldOfBits (BinaryField.basis hw) (st.2.reverse.getD i []) =
          ((BinaryField.equivFin hw).symm ⟨r, hr⟩) ^ i := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using hone, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨hcur, hlen, hrev⟩ := ih
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by simp only [seedPowStep, fieldOfBits_fieldMul htab, hcur, hrBits, pow_succ],
        by simp [seedPowStep, hlen], fun i hi => ?_⟩
      simp only [seedPowStep, List.reverse_cons]
      set st := (List.range k).foldl (seedPowStep (tab, rBits)) (oneBits, [])
      have hrev_len : st.2.reverse.length = k := by simp [hlen]
      rw [List.getD_eq_getElem _ _ (by simp [hrev_len]; omega)]
      by_cases hik : i < k
      · rw [List.getElem_append_left (by omega),
          ← List.getD_eq_getElem st.2.reverse [] (by omega)]
        exact hrev i hik
      · have hi_eq : i = k := by omega
        subst hi_eq
        rw [List.getElem_append_right (by omega)]
        simpa only [hrev_len, Nat.sub_self, List.getElem_singleton] using hcur
  obtain ⟨_, hlen, hrev⟩ := hfold nWire
  refine ⟨by simpa [seedPowsForSeed] using hlen, fun i hi => ?_⟩
  rw [← List.getD_eq_getElem _ [] (by rw [length_seedPowsForSeed]; exact hi)]
  exact hrev i hi

@[local fun_prop]
private theorem computableInPolyTime_seedPowsForSeed {α : Type} {encIn : α ↪ List Bool}
    {ftab : α → List (List (List Bool))} {fw fnW fr : α → ℕ}
    (htab : ComputableInPolyTime ftab encIn encTable)
    (hw : ComputableInPolyTime fw encIn encUnary)
    (hnW : ComputableInPolyTime fnW encIn encUnary)
    (hr : ComputableInPolyTime fr encIn encUnary) :
    ComputableInPolyTime (fun a => seedPowsForSeed (ftab a) (fw a) (fnW a) (fr a))
      encIn (encList encBits) := by
  let encQ := encProd encTable (encProd encUnary (encProd encUnary encUnary))
  have hcore : ComputableInPolyTime
      (fun q : List (List (List Bool)) × ℕ × ℕ × ℕ =>
        seedPowsForSeed q.1 q.2.1 q.2.2.1 q.2.2.2)
      encQ (encList encBits) := by
    unfold seedPowsForSeed
    have hbit : ComputableInPolyTime
        (fun p : (List (List (List Bool)) × ℕ × ℕ × ℕ) × ℕ => p.1.2.2.2.testBit p.2)
        (encProd encQ encUnary) encBool :=
      (ComputableInPolyTime.bitsGetDWithInput (by fun_prop) (by fun_prop) false).of_enc_eq
        fun p => congrArg encBool (BinarySub.bits_getD _ _).symm
    have hrBits : ComputableInPolyTime
        (fun q : List (List (List Bool)) × ℕ × ℕ × ℕ =>
          (List.range q.2.1).map fun j => q.2.2.2.testBit j)
        encQ encBits :=
      ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.mapWithInput (by polytime) hbit)
    have hstep : ComputableInPolyTime
        (fun p : ((List (List (List Bool)) × List Bool) × (List Bool × List (List Bool))) × ℕ =>
          seedPowStep p.1.1 p.1.2 p.2)
        (encProd (encProd (encProd encTable encBits) (encProd encBits (encList encBits))) encUnary)
        (encProd encBits (encList encBits)) := by
      unfold seedPowStep
      fun_prop
    have hfold : ComputableInPolyTime
        (fun q : List (List (List Bool)) × ℕ × ℕ × ℕ =>
          (List.range q.2.2.1).foldl
            (seedPowStep (q.1, (List.range q.2.1).map fun j => q.2.2.2.testBit j))
            (true :: List.replicate (q.2.1 - 1) false, []))
        encQ (encProd encBits (encList encBits)) :=
      (ComputableInPolyTime.foldlWith_spec (by fun_prop) (by polytime) (by polytime) hstep
        (fun q consumed st =>
          st.1.length ≤ max q.1.length q.2.1 + 1 ∧
          st.2.length = consumed.length ∧
          ∀ v ∈ st.2, v.length ≤ max q.1.length q.2.1 + 1)
        (fun q => ⟨by simp; omega, rfl, fun _ h => absurd h List.not_mem_nil⟩)
        (fun q consumed st _ _ ⟨h1, h2, h3⟩ => by
          refine ⟨?_, by simp [seedPowStep, h2], fun v hv => ?_⟩
          · simp only [seedPowStep, BinaryField.length_fieldMul]; omega
          · simp only [seedPowStep, List.mem_cons] at hv
            rcases hv with rfl | hv
            · exact h1
            · exact h3 v hv)
        (size := fun q => 2 * (max q.1.length q.2.1 + 1) + 1 +
            q.2.2.1 * (2 * (max q.1.length q.2.1 + 1) + 1))
        (by growth_poly)
        (fun q consumed st hpre ⟨h1, h2, h3⟩ => by
          have hc : consumed.length ≤ q.2.2.1 := by simpa using hpre.length_le
          have hl2 := length_encList_le_mul encBits (h2.le.trans hc) fun v hv => by
            simpa only [encBits_apply] using h3 v hv
          enc_len)).1
    exact ComputableInPolyTime.listReverseWithInput hfold.snd'
  exact (hcore.comp (htab.prod (hw.prod (hnW.prod hr)))).of_enc_eq fun _ =>
    congrArg (encList encBits) (by simp only [Function.comp_apply])

private def buildCtxWithLog (m : ℕ) (n : ℕ) (gatesRaw : List (Unbounded.ExtOp × List ℕ))
    (ℓ cap : ℕ) : CompileCtx :=
  let g := gatesRaw.length
  let nWire := n + g
  let w := 2 * ℓ + 2
  let nSeed := min (2 ^ w) cap
  let modBound := min (2 ^ (w + 1)) (2 * cap)
  let modBits := (leastIrreducibleCode modBound w).bits
  let tab := powerMulTable modBits
  let m1 := m + 1
  let nSlot := nWire + g * (m1 * m1)
  let nTotal := nSeed * nSlot
  let gatesU := gatesRaw.map fun line => (extOpTag line.1, line.2.map fun wire => min wire nWire)
  let gatesDedup := gatesU.map fun line => line.2.eraseDupsBy fun a b => decide (a = b)
  let seedPows := (List.range nSeed).map fun r => seedPowsForSeed tab w nWire r
  ⟨n, g, m, w, nSeed, nSlot, nTotal, gatesU, gatesDedup, seedPows⟩

private def buildCtx (m : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) : CompileCtx :=
  let nWire := c.1 + c.2.code.1.length
  buildCtxWithLog m c.1 c.2.code.1 (Nat.log 2 nWire + 1) (16 * (nWire + 1) ^ 2)

private theorem two_pow_w_le (nWire : ℕ) :
    2 ^ (2 * (Nat.log 2 nWire + 1) + 2) ≤ 16 * (nWire + 1) ^ 2 ∧
    2 ^ (2 * (Nat.log 2 nWire + 1) + 2 + 1) ≤ 32 * (nWire + 1) ^ 2 := by
  have hlog : 2 ^ Nat.log 2 nWire ≤ nWire + 1 := by
    rcases Nat.eq_zero_or_pos nWire with rfl | hpos
    · simp
    · exact (Nat.pow_log_le_self 2 hpos.ne').trans (Nat.le_succ _)
  have hsq : (2 ^ Nat.log 2 nWire) ^ 2 ≤ (nWire + 1) ^ 2 := Nat.pow_le_pow_left hlog 2
  have h1 : 2 ^ (2 * (Nat.log 2 nWire + 1) + 2) = 16 * (2 ^ Nat.log 2 nWire) ^ 2 := by ring
  have h2 : 2 ^ (2 * (Nat.log 2 nWire + 1) + 2 + 1) = 32 * (2 ^ Nat.log 2 nWire) ^ 2 := by ring
  rw [h1, h2]
  exact ⟨Nat.mul_le_mul_left 16 hsq, Nat.mul_le_mul_left 32 hsq⟩

private structure CtxValid {n g : ℕ} (P : Program Unbounded.extSignature n g) (m ℓ : ℕ)
    (ctx : CompileCtx) : Prop where
  hn : ctx.n = n
  hg : ctx.g = g
  hw : ctx.w = 2 * ℓ + 2
  hnSeed : ctx.nSeed = 2 ^ (2 * ℓ + 2)
  hnSlot : ctx.nSlot = n + g + g * ((m + 1) * (m + 1))
  hnTotal : ctx.nTotal = 2 ^ (2 * ℓ + 2) * (n + g + g * ((m + 1) * (m + 1)))
  hgates : ∀ k : Fin g, ctx.gates.getD k.val (0, []) =
    (extOpTag (P.lines k).op, List.ofFn fun a => ((P.lines k).wires a).toNat)
  hdedup : ∀ k : Fin g, ctx.gatesDedup.getD k.val [] =
    (List.ofFn fun a => ((P.lines k).wires a).toNat).eraseDupsBy fun a b => decide (a = b)
  hseedPows : ∀ r, r < 2 ^ (2 * ℓ + 2) →
    ctx.seedPows.getD r [] = seedPowsForSeed (fieldTable (2 * ℓ + 2)) (2 * ℓ + 2) (n + g) r

private theorem ctxValid_buildCtxWithLog {n k m ℓ cap : ℕ}
    (C : Circuit Unbounded.extSignature n k)
    (hcap1 : 2 ^ (2 * ℓ + 2) ≤ cap) (hcap2 : 2 ^ (2 * ℓ + 2 + 1) ≤ 2 * cap) :
    CtxValid C.program m ℓ (buildCtxWithLog m n C.code.1 ℓ cap) := by
  set ctx := buildCtxWithLog m n C.code.1 ℓ cap
  have hlen : C.code.1.length = C.size := Circuit.length_code_fst C
  have hnSeed : ctx.nSeed = 2 ^ (2 * ℓ + 2) := Nat.min_eq_left hcap1
  have hnSlot : ctx.nSlot = n + C.size + C.size * ((m + 1) * (m + 1)) := by
    dsimp only [ctx, buildCtxWithLog]; rw [hlen]
  have hgates : ∀ j : Fin C.size, ctx.gates.getD j.val (0, []) =
      (extOpTag (C.program.lines j).op,
        List.ofFn fun a => ((C.program.lines j).wires a).toNat) := by
    intro j
    have hjlt : j.val < ctx.gates.length := by
      simp only [ctx, buildCtxWithLog, List.length_map]; rw [hlen]; exact j.isLt
    rw [List.getD_eq_getElem _ _ hjlt]
    simp only [ctx, buildCtxWithLog, Circuit.code, Program.code_eq_ofFn_lines, List.getElem_ofFn,
      Line.code, List.map_ofFn, Function.comp_def, List.length_ofFn]
    refine Prod.ext rfl (List.ext_getElem (by simp only [List.length_ofFn]) fun a ha1 ha2 => ?_)
    simp only [List.getElem_ofFn]
    exact Nat.min_eq_left (Wire.toNat_lt _).le
  refine ⟨rfl, hlen, rfl, hnSeed, hnSlot, by change ctx.nSeed * ctx.nSlot = _; rw [hnSeed, hnSlot],
    hgates, fun j => ?_, fun r hr => ?_⟩
  · exact (List.getD_map (l := ctx.gates) (d := (0, [])) (n := j.val)
      fun line : ℕ × List ℕ => line.2.eraseDupsBy fun a b => decide (a = b)).trans
      (congrArg (fun x => x.2.eraseDupsBy fun a b => decide (a = b)) (hgates j))
  · have hrlt : r < ctx.seedPows.length := by
      have hsp : ctx.seedPows.length = ctx.nSeed := by
        simp only [ctx, buildCtxWithLog, List.length_map, List.length_range]
      rw [hsp, hnSeed]; exact hr
    rw [List.getD_eq_getElem _ _ hrlt]
    simp only [ctx, buildCtxWithLog, List.getElem_map, List.getElem_range]
    rw [hlen, Nat.min_eq_left hcap2]
    rfl

private theorem ctxValid_buildCtx (m : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    CtxValid c.2.program m (Nat.log 2 (c.1 + c.2.size) + 1) (buildCtx m c) := by
  have htw := two_pow_w_le (c.1 + c.2.size)
  dsimp only [buildCtx]
  rw [Circuit.length_code_fst]
  exact ctxValid_buildCtxWithLog (m := m) c.2 htw.1 (by have := htw.2; omega)

private theorem computableInPolyTime_buildCtxWithLog (m : ℕ)
    {α : Type} {encIn : α ↪ List Bool}
    {fn fℓ fcap : α → ℕ} {fgates : α → List (Unbounded.ExtOp × List ℕ)}
    (hn : ComputableInPolyTime fn encIn encUnary)
    (hgates : ComputableInPolyTime fgates encIn (encList (Circuit.encGate Unbounded.encExtOp)))
    (hℓ : ComputableInPolyTime fℓ encIn encUnary)
    (hcap : ComputableInPolyTime fcap encIn encUnary) :
    ComputableInPolyTime (fun a => buildCtxWithLog m (fn a) (fgates a) (fℓ a) (fcap a))
      encIn encCompileCtx := by
  unfold buildCtxWithLog
  dsimp only
  let fg (a : α) := (fgates a).length
  let nWire (a : α) := fn a + fg a
  let w (a : α) := 2 * fℓ a + 2
  let nSeed (a : α) := min (2 ^ w a) (fcap a)
  let modBound (a : α) := min (2 ^ (w a + 1)) (2 * fcap a)
  have hg : ComputableInPolyTime fg encIn encUnary := by polytime
  have hnWire : ComputableInPolyTime nWire encIn encUnary := by polytime
  have hw : ComputableInPolyTime w encIn encUnary := by polytime
  have hnSeed : ComputableInPolyTime nSeed encIn encUnary :=
    binary_min_unary_left' (by polytime) hcap
  have hmodBound : ComputableInPolyTime modBound encIn encUnary :=
    binary_min_unary_left' (by polytime) (by polytime)
  have htab : ComputableInPolyTime
      (fun a => powerMulTable (leastIrreducibleCode (modBound a) (w a)).bits)
      encIn encTable :=
    (BinaryField.computableInPolyTime_powerMulTable.comp
      (BinaryField.computableInPolyTime_bits_unary.comp
        (BinaryField.computableInPolyTime_leastIrreducibleCode.comp (hmodBound.prod hw)))).of_enc_eq
      fun _ => rfl
  have hgatesU : ComputableInPolyTime
      (fun a => (fgates a).map fun line =>
        (extOpTag line.1, line.2.map fun wire => min wire (nWire a)))
      encIn (encList (encProd encUnary (encList encUnary))) := by
    have _ := @binary_min_unary_left'
    polytime
  have htab' : ComputableInPolyTime
      (fun p : α × ℕ => powerMulTable (leastIrreducibleCode (modBound p.1) (w p.1)).bits)
      (encProd encIn encUnary) encTable :=
    (htab.comp (ComputableInPolyTime.fst encIn encUnary)).of_enc_eq fun _ => rfl
  have hrng : ComputableInPolyTime (fun a => List.range (nSeed a)) encIn (encList encUnary) := by
    polytime
  have hseedPows := ComputableInPolyTime.mapWithInput
    (f := fun a r => seedPowsForSeed (powerMulTable (leastIrreducibleCode (modBound a) (w a)).bits)
      (w a) (nWire a) r)
    hrng (computableInPolyTime_seedPowsForSeed htab'
      (hw.comp (ComputableInPolyTime.fst encIn encUnary))
      (hnWire.comp (ComputableInPolyTime.fst encIn encUnary))
      (ComputableInPolyTime.snd encIn encUnary))
  have hnSlot : ComputableInPolyTime (fun a => nWire a + fg a * ((m + 1) * (m + 1)))
      encIn encUnary := by polytime
  have hprod : ComputableInPolyTime (fun a => nSeed a * (nWire a + fg a * ((m + 1) * (m + 1))))
      encIn encUnary := by polytime
  exact encCompileCtx_mk_polyTime hn hg (ComputableInPolyTime.const m) hw hnSeed
    hnSlot hprod hgatesU (ComputableInPolyTime.mapWithInput hgatesU (by fun_prop)) hseedPows

@[local fun_prop]
private theorem computableInPolyTime_buildCtx (m : ℕ) :
    ComputableInPolyTime (buildCtx m) (Unbounded.encExtCircuit 1) encCompileCtx := by
  unfold buildCtx
  have hnWire : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 => c.1 + c.2.code.1.length)
      (Unbounded.encExtCircuit 1) encUnary := by fun_prop
  exact computableInPolyTime_buildCtxWithLog m (by fun_prop) computableInPolyTime_extCircuit_gates
    (by polytime) (by polytime)

/-! #### Budget-capped subset enumeration -/

private def extendSubsetsStep (par : ℕ × ℕ) (st : List (List ℕ) × List (List ℕ)) (_ : ℕ) :
    List (List ℕ) × List (List ℕ) :=
  let next := (st.2.flatMap fun s =>
    (List.range (min (s.headD par.1) par.1)).map fun a => a :: s).take par.2
  ((st.1 ++ next).take par.2, next)

private def subsetsUpToCapped (N D U : ℕ) : List (List ℕ) :=
  ((List.range D).foldl (extendSubsetsStep (N, U)) ([[]], [[]])).1

@[local fun_prop]
private theorem computableInPolyTime_subsetsUpToCapped {α : Type} {encIn : α ↪ List Bool}
    {fN fD fU : α → ℕ} (hN : ComputableInPolyTime fN encIn encUnary)
    (hD : ComputableInPolyTime fD encIn encUnary)
    (hU : ComputableInPolyTime fU encIn encUnary) :
    ComputableInPolyTime (fun a => subsetsUpToCapped (fN a) (fD a) (fU a))
      encIn (encList (encList encUnary)) := by
  let encP := encProd encUnary (encProd encUnary encUnary)
  let encS := encProd (encList (encList encUnary)) (encList (encList encUnary))
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List (List ℕ) × List (List ℕ))) × ℕ =>
        extendSubsetsStep q.1.1 q.1.2 q.2)
      (encProd (encProd (encProd encUnary encUnary) encS) encUnary) encS := by
    unfold extendSubsetsStep
    polytime
  have hfold : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ =>
        (List.range p.2.1).foldl (extendSubsetsStep (p.1, p.2.2)) ([[]], [[]]))
      encP encS :=
    (ComputableInPolyTime.foldlWith_spec
      (par := fun p : ℕ × ℕ × ℕ => (p.1, p.2.2)) (encIn := encP)
      (list := fun p => List.range p.2.1) (init := fun _ => ([[]], [[]]))
      (by fun_prop) (by polytime) (by fun_prop) hstep
      (fun p consumed st =>
        st.1.length ≤ p.2.2 + 1 ∧ st.2.length ≤ p.2.2 + 1 ∧
        (∀ s ∈ st.1, s.length ≤ consumed.length ∧ ∀ a ∈ s, a < p.1) ∧
        (∀ s ∈ st.2, s.length ≤ consumed.length ∧ ∀ a ∈ s, a < p.1))
      (fun _ => ⟨by simp, by simp, fun s hs => by simp [List.mem_singleton.1 hs],
        fun s hs => by simp [List.mem_singleton.1 hs]⟩)
      (fun p consumed st _ _ ⟨h1, h2, h3, h4⟩ => by
        have hnext_mem : ∀ s ∈ (st.2.flatMap fun s =>
            (List.range (min (s.headD p.1) p.1)).map fun a => a :: s).take p.2.2,
            s.length ≤ consumed.length + 1 ∧ ∀ a ∈ s, a < p.1 := by
          intro s hs
          obtain ⟨t, ht, hts⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hs)
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hts
          have ha' : a < p.1 := lt_of_lt_of_le (List.mem_range.1 ha) (Nat.min_le_right _ _)
          obtain ⟨htl, hta⟩ := h4 t ht
          exact ⟨by simp; omega, fun x hx => (List.mem_cons.1 hx).elim (· ▸ ha') (hta x)⟩
        refine ⟨(List.length_take_le _ _).trans (Nat.le_succ _),
          (List.length_take_le _ _).trans (Nat.le_succ _), fun s hs => ?_, fun s hs => by
            simpa only [List.length_append, List.length_singleton] using hnext_mem s hs⟩
        rcases List.mem_append.1 (List.mem_of_mem_take hs) with hs' | hs'
        · exact ⟨by
              have := (h3 s hs').1
              simp only [List.length_append, List.length_singleton]; omega,
            (h3 s hs').2⟩
        · simpa only [List.length_append, List.length_singleton] using hnext_mem s hs')
      (size := fun p =>
        3 * ((p.2.2 + 1) * (2 * (p.2.1 * (2 * p.1 + 1)) + 1)) + 1)
      (by growth_poly)
      (fun p consumed st hpre ⟨h1, h2, h3, h4⟩ => by
        have hc : consumed.length ≤ p.2.1 := by simpa using hpre.length_le
        have hb1 := length_encList_le_mul (encList encUnary) h1 fun s hs =>
          length_encList_unary_le ((h3 s hs).1.trans hc) fun a ha => ((h3 s hs).2 a ha).le
        have hb2 := length_encList_le_mul (encList encUnary) h2 fun s hs =>
          length_encList_unary_le ((h4 s hs).1.trans hc) fun a ha => ((h4 s hs).2 a ha).le
        enc_len [encS])).1
  exact hfold.fst'.comp (hN.prod (hD.prod hU))

private def allSubsetsStep (U : ℕ) (acc : List (List ℕ)) (a : ℕ) : List (List ℕ) :=
  (acc ++ acc.map (a :: ·)).take U

private def allSubsetsCapped (S : List ℕ) (U : ℕ) : List (List ℕ) :=
  S.foldl (allSubsetsStep U) [[]]

@[local fun_prop]
private theorem computableInPolyTime_allSubsetsCapped {α : Type} {encIn : α ↪ List Bool}
    {fS : α → List ℕ} {fU : α → ℕ}
    (hS : ComputableInPolyTime fS encIn (encList encUnary))
    (hU : ComputableInPolyTime fU encIn encUnary) :
    ComputableInPolyTime (fun a => allSubsetsCapped (fS a) (fU a))
      encIn (encList (encList encUnary)) := by
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List (List ℕ)) × ℕ => allSubsetsStep q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encList (encList encUnary))) encUnary)
      (encList (encList encUnary)) := by
    unfold allSubsetsStep
    polytime
  have hcore : ComputableInPolyTime (fun p : List ℕ × ℕ => allSubsetsCapped p.1 p.2)
      (encProd (encList encUnary) encUnary) (encList (encList encUnary)) :=
    (ComputableInPolyTime.foldlWith_spec (by fun_prop) (by fun_prop) (by fun_prop) hstep
      (fun p consumed acc =>
        acc.length ≤ p.2 + 1 ∧
        ∀ t ∈ acc, t.length ≤ consumed.length ∧ ∀ x ∈ t, x ∈ p.1)
      (fun _ => ⟨by simp, fun t ht => by simp [List.mem_singleton.1 ht]⟩)
      (fun p consumed acc a hpre ⟨hl, hmem⟩ => by
        have ha : a ∈ p.1 := hpre.subset (by simp)
        refine ⟨(List.length_take_le _ _).trans (Nat.le_succ _), fun t ht => ?_⟩
        rcases List.mem_append.1 (List.mem_of_mem_take ht) with ht | ht
        · obtain ⟨htl, htx⟩ := hmem t ht
          exact ⟨by simp only [List.length_append, List.length_singleton]; omega, htx⟩
        · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
          obtain ⟨htl, htx⟩ := hmem t' ht'
          exact ⟨by simp; omega, fun x hx => (List.mem_cons.1 hx).elim (· ▸ ha) (htx x)⟩)
      (size := fun p =>
        (p.2 + 1) * (2 * (p.1.length * (2 * (encList encUnary p.1).length + 1)) + 1))
      (by growth_poly)
      (fun p consumed acc hpre ⟨hl, hmem⟩ =>
        length_encList_le_mul (encList encUnary) hl fun t ht =>
          length_encList_le_mul encUnary ((hmem t ht).1.trans hpre.length_le) fun x hx =>
            SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary) p.1 x
              ((hmem t ht).2 x hx))).1
  exact hcore.comp (hS.prod hU)

/-! #### Evaluating layer polynomials, parity amplifier, and amplified count modulo `M` -/

/-- `(1 - (parityAmplifier k).eval y) mod M` in pure `ℕ` arithmetic, for `k` in unary and
`M, y` in binary. -/
private def evalOneSubParityAmpMod (k M y : ℕ) : ℕ :=
  let oneSubY := (M + 1 - y % M) % M
  let fac := powMod M oneSubY k
  let kern := ((List.range k).map fun j =>
    ((k - 1 + j).choose j % M) * powMod M y j % M).sum % M
  (M + 1 - fac * kern % M) % M

private theorem sub_modEq_of_pos {M : ℕ} (hM : 0 < M) (b a : ℕ) :
    (((M + b - a % M) % M : ℕ) : ℤ) ≡ (b : ℤ) - (a : ℤ) [ZMOD (M : ℤ)] := by
  have hlt := Nat.mod_lt a hM
  rw [Int.natCast_emod, Int.natCast_sub (by omega : a % M ≤ M + b), Nat.cast_add, Int.natCast_emod]
  have hzero : (M : ℤ) ≡ 0 [ZMOD (M : ℤ)] := Int.modEq_zero_iff_dvd.2 dvd_rfl
  simpa only [zero_add] using
    (Int.mod_modEq _ _).trans ((hzero.add_right (b : ℤ)).sub (Int.mod_modEq a M))

private theorem evalOneSubParityAmpMod_modEq {k M y : ℕ} (hM : 0 < M) :
    ((evalOneSubParityAmpMod k M y : ℕ) : ℤ) ≡
      1 - (parityAmplifier k).eval (y : ℤ) [ZMOD (M : ℤ)] := by
  have hsub := sub_modEq_of_pos hM 1
  have hpow : ∀ a e : ℕ, ((powMod M a e : ℕ) : ℤ) ≡ (a : ℤ) ^ e [ZMOD (M : ℤ)] := fun a e => by
    rw [powMod_of_ne_zero hM.ne', Int.natCast_emod, Int.natCast_pow]
    exact Int.mod_modEq _ _
  set fac := powMod M ((M + 1 - y % M) % M) k
  set kern := ((List.range k).map fun j =>
    ((k - 1 + j).choose j % M) * powMod M y j % M).sum % M
  have hfac : (fac : ℤ) ≡ (1 - (y : ℤ)) ^ k [ZMOD (M : ℤ)] :=
    (hpow _ k).trans ((hsub y).pow k)
  have hkern : (kern : ℤ) ≡ (parityKernel k).eval (y : ℤ) [ZMOD (M : ℤ)] := by
    rw [Int.natCast_emod]
    refine (Int.mod_modEq _ _).trans ?_
    rw [parityKernel, paritySeriesAux, ← Polynomial.coe_evalRingHom, map_sum,
      Nat.cast_list_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range]
    refine Int.ModEq.sum fun j _ => ?_
    simp only [Function.comp_apply, Polynomial.coe_evalRingHom, eval_mul, eval_natCast, eval_pow,
      eval_X, Int.natCast_emod, Nat.cast_mul]
    exact (Int.mod_modEq _ _).trans ((Int.mod_modEq _ _).mul (hpow y j))
  have hamp : ((fac * kern % M : ℕ) : ℤ) ≡ (parityAmplifier k).eval (y : ℤ) [ZMOD (M : ℤ)] := by
    rw [Int.natCast_emod, Nat.cast_mul, parityAmplifier, eval_mul, eval_pow, eval_sub, eval_one,
      eval_X]
    exact (Int.mod_modEq _ _).trans (hfac.mul hkern)
  have h1 := hsub (fac * kern % M)
  rw [Nat.mod_mod] at h1
  exact h1.trans (Int.ModEq.sub_left 1 hamp)

@[local fun_prop]
private theorem computableInPolyTime_evalOneSubParityAmpMod {α : Type} {encIn : α ↪ List Bool}
    {fk fM fy : α → ℕ}
    (hk : ComputableInPolyTime fk encIn encUnary)
    (hM : ComputableInPolyTime fM encIn encNat)
    (hy : ComputableInPolyTime fy encIn encNat) :
    ComputableInPolyTime (fun a => evalOneSubParityAmpMod (fk a) (fM a) (fy a))
      encIn encNat := by
  unfold evalOneSubParityAmpMod
  have honeSubY := computableInPolyTime_subMod hM hy
  have hfac :=
    computableInPolyTime_powMod hM honeSubY (ComputableInPolyTime.unary_to_binary.comp hk)
  have hterm : ComputableInPolyTime
      (fun p : α × ℕ =>
        ((fk p.1 - 1 + p.2).choose p.2 % fM p.1) * powMod (fM p.1) (fy p.1) p.2 % fM p.1)
      (encProd encIn encUnary) encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_mod' (by fun_prop) (by fun_prop))
        (by fun_prop))
      (by fun_prop)
  have hkern : ComputableInPolyTime
      (fun a => ((List.range (fk a)).map fun j =>
        ((fk a - 1 + j).choose j % fM a) * powMod (fM a) (fy a) j % fM a).sum % fM a)
      encIn encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_sum.comp
        (ComputableInPolyTime.mapWithInput (by polytime) hterm))
      hM
  exact computableInPolyTime_subMod hM (ComputableInPolyTime.binary_mul' hfac hkern)

/-- Product `∏_{j < w} (1 - ∑_{wire ∈ ws} [r^wire]_j * (xor negate u(r, wire))) mod posMod M`. -/
private def orTestProdMod (w M : ℕ) (pows : List (List Bool)) (ws : List ℕ)
    (rOff : ℕ) (uSub : List ℕ) (negate : Bool) : ℕ :=
  let M' := posMod M
  (List.range w).foldl (fun acc j =>
    let cnt := ws.countP fun wire =>
      ((pows.getD wire []).getD j false) &&
        xor negate (uSub.any fun x => decide (x = rOff + wire))
    acc * ((M' + 1 - cnt % M') % M') % M') (1 % M')

@[local fun_prop]
private theorem computableInPolyTime_orTestProdMod {α : Type} {encIn : α ↪ List Bool}
    {fw fM : α → ℕ} {fpows : α → List (List Bool)} {fws : α → List ℕ}
    {frOff : α → ℕ} {fuSub : α → List ℕ} {fneg : α → Bool}
    (hw : ComputableInPolyTime fw encIn encUnary)
    (hM : ComputableInPolyTime fM encIn encNat)
    (hpows : ComputableInPolyTime fpows encIn (encList encBits))
    (hws : ComputableInPolyTime fws encIn (encList encUnary))
    (hrOff : ComputableInPolyTime frOff encIn encUnary)
    (huSub : ComputableInPolyTime fuSub encIn (encList encUnary))
    (hneg : ComputableInPolyTime fneg encIn encBool) :
    ComputableInPolyTime
      (fun a => orTestProdMod (fw a) (fM a) (fpows a) (fws a) (frOff a) (fuSub a) (fneg a))
      encIn encNat := by
  unfold orTestProdMod
  refine ComputableInPolyTime.foldlWith_nat_le (encA := encUnary) ComputableInPolyTime.id'
    (by polytime) (ComputableInPolyTime.binary_mod' (by fun_prop) (by fun_prop)) (by fun_prop)
    ?_ (fun a => (Nat.mod_lt 1 (posMod_pos (fM a))).le)
    (fun a _ _ _ _ => (Nat.mod_lt _ (posMod_pos (fM a))).le)
  exact ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul' (by fun_prop)
      (computableInPolyTime_subMod (by fun_prop)
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.countPWithInput (by fun_prop)
            (ComputableInPolyTime.bool_and' (by polytime)
              (ComputableInPolyTime.bool_xor.comp
                (ComputableInPolyTime.prod (by fun_prop) (by polytime))))))))
    (by fun_prop)

/-- Evaluate `L.lift.q t (1_{uSub}) mod M` in pure `ℕ` arithmetic, for a fixed layer
(`none` = `combineQ`, `some p₀` = `digitQ p₀`) and modulus `m`. -/
private def evalLayerQMod (m : ℕ) (layer : Option ℕ) (ctx : CompileCtx)
    (M : ℕ) (uSub : List ℕ) (t : ℕ) : ℕ :=
  let r := t / ctx.nSlot
  let s := t % ctx.nSlot
  let rOff := r * ctx.nSlot
  let nWire := ctx.n + ctx.g
  let m1 := m + 1
  match layer with
  | none =>
    if s < ctx.n then
      if uSub.any fun x => decide (x = t) then 1 % M else 0
    else if s < nWire then
      let k := s - ctx.n
      let gate := ctx.gates.getD k (0, [])
      let wsDedup := ctx.gatesDedup.getD k []
      let pows := ctx.seedPows.getD r []
      if gate.1 = 0 then
        let w0 := gate.2.getD 0 0
        if uSub.any fun x => decide (x = rOff + w0) then 0 else 1 % M
      else if gate.1 = 1 then
        orTestProdMod ctx.w M pows wsDedup rOff uSub true
      else if gate.1 = 2 then
        let pMod := orTestProdMod ctx.w M pows wsDedup rOff uSub false
        (M + 1 - pMod % M) % M
      else
        if (relList m).any fun pi =>
          uSub.any fun x => decide (x = rOff + nWire + (k * (m1 * m1) + pi.1 * m1 + pi.2)) then
          1 % M
        else 0
    else
      if uSub.any fun x => decide (x = t) then 1 % M else 0
  | some p₀ =>
    if s < nWire then
      if uSub.any fun x => decide (x = t) then 1 % M else 0
    else
      let off := s - nWire
      let k := off / (m1 * m1)
      let rem := off % (m1 * m1)
      let p := rem / m1
      let i := rem % m1
      if decide (p = p₀) && (relList m).any (fun pi => decide (pi.1 = p) && decide (pi.2 = i)) then
        let ws := (ctx.gates.getD k (0, [])).2
        let cnt := ws.countP fun wire => uSub.any fun x => decide (x = rOff + wire)
        let e := min (p₀ ^ i) m
        cnt.choose e % M
      else
        if uSub.any fun x => decide (x = t) then 1 % M else 0

@[local fun_prop]
private theorem computableInPolyTime_evalLayerQMod (m : ℕ) (layer : Option ℕ)
    {α : Type} {encIn : α ↪ List Bool}
    {fctx : α → CompileCtx} {fM : α → ℕ} {fuSub : α → List ℕ} {ft : α → ℕ}
    (hctx : ComputableInPolyTime fctx encIn encCompileCtx)
    (hM : ComputableInPolyTime fM encIn encNat)
    (huSub : ComputableInPolyTime fuSub encIn (encList encUnary))
    (ht : ComputableInPolyTime ft encIn encUnary) :
    ComputableInPolyTime (fun a => evalLayerQMod m layer (fctx a) (fM a) (fuSub a) (ft a))
      encIn encNat := by
  have honeM : ComputableInPolyTime (fun a => 1 % fM a) encIn encNat :=
    ComputableInPolyTime.binary_mod' (by fun_prop) hM
  have hbitT : ComputableInPolyTime
      (fun a => if (fuSub a).any fun x => decide (x = ft a) then 1 % fM a else 0)
      encIn encNat :=
    ComputableInPolyTime.ite (encC := encBool) (by polytime) honeM (by fun_prop)
  cases layer with
  | none =>
    unfold evalLayerQMod
    dsimp only
    exact ComputableInPolyTime.ite_decide (by fun_prop) hbitT
      (ComputableInPolyTime.ite_decide (by fun_prop)
        (ComputableInPolyTime.ite_decide (by fun_prop)
          (ComputableInPolyTime.ite (encC := encBool) (by polytime) (by fun_prop) honeM)
          (ComputableInPolyTime.ite_decide (by fun_prop) (by fun_prop)
            (ComputableInPolyTime.ite_decide (by fun_prop)
              (computableInPolyTime_subMod hM (by fun_prop))
              (ComputableInPolyTime.ite (encC := encBool)
                (ComputableInPolyTime.anyWithInput
                  (encA := encProd encUnary encUnary) (by fun_prop) (by polytime))
                honeM (by fun_prop)))))
        hbitT)
  | some p₀ =>
    unfold evalLayerQMod
    dsimp only
    have he := binary_min_unary_left'
      (ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const p₀)
        (by fun_prop : ComputableInPolyTime
          (fun a => (ft a % (fctx a).nSlot - ((fctx a).n + (fctx a).g)) %
            ((m + 1) * (m + 1)) % (m + 1)) encIn encUnary))
      (ComputableInPolyTime.const m)
    have hch : ComputableInPolyTime
        (fun a => (((fctx a).gates.getD
            ((ft a % (fctx a).nSlot - ((fctx a).n + (fctx a).g)) / ((m + 1) * (m + 1)))
            (0, [])).2.countP fun wire =>
              (fuSub a).any fun x =>
                decide (x = ft a / (fctx a).nSlot * (fctx a).nSlot + wire)).choose
            (min (p₀ ^ ((ft a % (fctx a).nSlot - ((fctx a).n + (fctx a).g)) %
              ((m + 1) * (m + 1)) % (m + 1))) m) % fM a)
        encIn encNat :=
      ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_choose' (by polytime) he) hM
    exact ComputableInPolyTime.ite_decide (by fun_prop) hbitT
      (ComputableInPolyTime.ite (encC := encBool)
        (ComputableInPolyTime.bool_and' (by fun_prop)
          (ComputableInPolyTime.anyWithInput
            (encA := encProd encUnary encUnary) (by fun_prop) (by fun_prop)))
        hch hbitT)

private def ampGateProdMod (m : ℕ) (layer : Option ℕ) (ctx : CompileCtx)
    (k M : ℕ) (uSub : List ℕ) (S : List ℕ) : ℕ :=
  let M' := posMod M
  let p := layer.getD 2
  S.foldl (fun pacc t =>
    let qMod := evalLayerQMod m layer ctx M' uSub t
    let qPow := powMod M' qMod (p - 1)
    let amp := evalOneSubParityAmpMod k M' qPow
    pacc * amp % M') (1 % M')

/-- Evaluate `amplifiedCount` of a weighted gate list `W` at indicator `1_{uSub}`,
modulo `posMod M`. -/
private def amplifiedCountMod (m : ℕ) (layer : Option ℕ) (ctx : CompileCtx)
    (k M : ℕ) (W : List WGate) (uSub : List ℕ) : ℕ :=
  let M' := posMod M
  W.foldl (fun acc entry =>
    let prod := ampGateProdMod m layer ctx k M' uSub entry.1
    (acc + entry.2 % M' * prod % M') % M') 0

@[local fun_prop]
private theorem computableInPolyTime_ampGateProdMod (m : ℕ) (layer : Option ℕ)
    {α : Type} {encIn : α ↪ List Bool}
    {fctx : α → CompileCtx} {fk fM : α → ℕ} {fuSub fS : α → List ℕ}
    (hctx : ComputableInPolyTime fctx encIn encCompileCtx)
    (hk : ComputableInPolyTime fk encIn encUnary)
    (hM : ComputableInPolyTime fM encIn encNat)
    (huSub : ComputableInPolyTime fuSub encIn (encList encUnary))
    (hS : ComputableInPolyTime fS encIn (encList encUnary)) :
    ComputableInPolyTime
      (fun a => ampGateProdMod m layer (fctx a) (fk a) (fM a) (fuSub a) (fS a))
      encIn encNat := by
  unfold ampGateProdMod
  refine ComputableInPolyTime.foldlWith_nat_le (encA := encUnary) ComputableInPolyTime.id'
    hS (ComputableInPolyTime.binary_mod' (by fun_prop) (by fun_prop)) (by fun_prop)
    ?_ (fun a => (Nat.mod_lt 1 (posMod_pos (fM a))).le)
    (fun a _ _ _ _ => (Nat.mod_lt _ (posMod_pos (fM a))).le)
  exact ComputableInPolyTime.binary_mod' (by fun_prop) (by fun_prop)

@[local fun_prop]
private theorem computableInPolyTime_amplifiedCountMod (m : ℕ) (layer : Option ℕ)
    {α : Type} {encIn : α ↪ List Bool}
    {fctx : α → CompileCtx} {fk fM : α → ℕ} {fW : α → List WGate} {fuSub : α → List ℕ}
    (hctx : ComputableInPolyTime fctx encIn encCompileCtx)
    (hk : ComputableInPolyTime fk encIn encUnary)
    (hM : ComputableInPolyTime fM encIn encNat)
    (hW : ComputableInPolyTime fW encIn encWList)
    (huSub : ComputableInPolyTime fuSub encIn (encList encUnary)) :
    ComputableInPolyTime
      (fun a => amplifiedCountMod m layer (fctx a) (fk a) (fM a) (fW a) (fuSub a))
      encIn encNat := by
  unfold amplifiedCountMod
  refine ComputableInPolyTime.foldlWith_nat_le (encA := encWGate) ComputableInPolyTime.id'
    hW (by fun_prop) (by fun_prop) ?_ (fun _ => Nat.zero_le _)
    (fun a _ _ _ _ => (Nat.mod_lt _ (posMod_pos (fM a))).le)
  exact ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add' (by fun_prop)
      (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul'
          (ComputableInPolyTime.binary_mod' (by fun_prop) (by fun_prop))
          (by fun_prop))
        (by fun_prop)))
    (by fun_prop)

/-! #### One executable collapse step and tower collapse -/

private def mobiusCoeffMod (m : ℕ) (layer : Option ℕ) (ctx : CompileCtx)
    (k M U : ℕ) (W : List WGate) (S : List ℕ) : ℕ :=
  let M' := posMod M
  (allSubsetsCapped S U).foldl (fun acc uSub =>
    let val := amplifiedCountMod m layer ctx k M' W uSub
    let term := if (S.length - uSub.length) % 2 = 0 then val % M' else (M' - val % M') % M'
    (acc + term) % M') 0

@[local fun_prop]
private theorem computableInPolyTime_mobiusCoeffMod (m : ℕ) (layer : Option ℕ)
    {α : Type} {encIn : α ↪ List Bool}
    {fctx : α → CompileCtx} {fk fM fU : α → ℕ} {fW : α → List WGate} {fS : α → List ℕ}
    (hctx : ComputableInPolyTime fctx encIn encCompileCtx)
    (hk : ComputableInPolyTime fk encIn encUnary)
    (hM : ComputableInPolyTime fM encIn encNat)
    (hU : ComputableInPolyTime fU encIn encUnary)
    (hW : ComputableInPolyTime fW encIn encWList)
    (hS : ComputableInPolyTime fS encIn (encList encUnary)) :
    ComputableInPolyTime
      (fun a => mobiusCoeffMod m layer (fctx a) (fk a) (fM a) (fU a) (fW a) (fS a))
      encIn encNat := by
  unfold mobiusCoeffMod
  refine ComputableInPolyTime.foldlWith_nat_le (encA := encList encUnary) ComputableInPolyTime.id'
    (by fun_prop) (by fun_prop) (by fun_prop) ?_
    (fun _ => Nat.zero_le _)
    (fun a _ _ _ _ => (Nat.mod_lt _ (posMod_pos (fM a))).le)
  have hval : ComputableInPolyTime
      (fun p : (α × ℕ) × List ℕ =>
        amplifiedCountMod m layer (fctx p.1.1) (fk p.1.1) (posMod (fM p.1.1)) (fW p.1.1) p.2 %
          posMod (fM p.1.1))
      (encProd (encProd encIn encNat) (encList encUnary)) encNat :=
    ComputableInPolyTime.binary_mod' (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add' (by fun_prop)
      (ComputableInPolyTime.ite_decide (by fun_prop) hval
        (ComputableInPolyTime.binary_mod' (by fun_prop) (by fun_prop))))
    (by fun_prop)

/-- One executable collapse step on a weighted gate list `W`, with unary budget `U` and current
unary parameter `B`. Drops zero-multiplicity entries so `fanIn` matches `SymAnd.collapseStep`. -/
private def collapseStepExec (m : ℕ) (layer : Option ℕ) (ctx : CompileCtx) (U B : ℕ)
    (W : List WGate) : List WGate :=
  let p := layer.getD 2
  let k := B + 1
  let M := p ^ k
  let fanInCur := (W.map fun e => e.1.length).foldl max 0
  let D := min (fanInCur * ((2 * k - 1) * ((p - 1) * B))) U
  let cand := subsetsUpToCapped ctx.nTotal D U
  (cand.map fun S => (S, mobiusCoeffMod m layer ctx k M U W S)).filter fun e => decide (0 < e.2)

@[local fun_prop]
private theorem computableInPolyTime_collapseStepExec (m : ℕ) (layer : Option ℕ)
    {α : Type} {encIn : α ↪ List Bool}
    {fctx : α → CompileCtx} {fU fB : α → ℕ} {fW : α → List WGate}
    (hctx : ComputableInPolyTime fctx encIn encCompileCtx)
    (hU : ComputableInPolyTime fU encIn encUnary)
    (hB : ComputableInPolyTime fB encIn encUnary)
    (hW : ComputableInPolyTime fW encIn encWList) :
    ComputableInPolyTime
      (fun a => collapseStepExec m layer (fctx a) (fU a) (fB a) (fW a))
      encIn encWList := by
  unfold collapseStepExec
  dsimp only
  have hfanIn : ComputableInPolyTime
      (fun a => ((fW a).map fun e => e.1.length).foldl max 0) encIn encUnary :=
    (ComputableInPolyTime.unary_foldl_max 0).comp (by fun_prop)
  have hD : ComputableInPolyTime
      (fun a => min (((fW a).map fun e => e.1.length).foldl max 0 *
        ((2 * (fB a + 1) - 1) * ((layer.getD 2 - 1) * fB a))) (fU a))
      encIn encUnary :=
    ComputableInPolyTime.unary_min' (by fun_prop) hU
  have hcand : ComputableInPolyTime
      (fun a => subsetsUpToCapped (fctx a).nTotal
        (min (((fW a).map fun e => e.1.length).foldl max 0 *
          ((2 * (fB a + 1) - 1) * ((layer.getD 2 - 1) * fB a))) (fU a)) (fU a))
      encIn (encList (encList encUnary)) :=
    computableInPolyTime_subsetsUpToCapped (by fun_prop) hD hU
  exact (ComputableInPolyTime.filter (by fun_prop)).comp
    (ComputableInPolyTime.mapWithInput hcand (by fun_prop))

/-- Executable collapse of a fixed list of layers `Ls`, threading `B ↦ min (5 * B ^ 5) U` in unary
and recording the list of collapse moduli `M_j = p_j ^ (B_j + 1)` in binary. -/
private def collapseRunExec (m : ℕ) (ctx : CompileCtx) (U : ℕ) :
    List (Option ℕ) → ℕ → List WGate → List WGate × List ℕ
  | [], _, W => (W, [])
  | layer :: rest, B, W =>
    let p := layer.getD 2
    let M := p ^ (B + 1)
    let W' := collapseStepExec m layer ctx U B W
    let B' := min (5 * B ^ 5) U
    let res := collapseRunExec m ctx U rest B' W'
    (res.1, M :: res.2)

@[local fun_prop]
private theorem computableInPolyTime_collapseRunExec (m : ℕ) (Ls : List (Option ℕ))
    {α : Type} {encIn : α ↪ List Bool}
    {fctx : α → CompileCtx} {fU fB : α → ℕ} {fW : α → List WGate}
    (hctx : ComputableInPolyTime fctx encIn encCompileCtx)
    (hU : ComputableInPolyTime fU encIn encUnary)
    (hB : ComputableInPolyTime fB encIn encUnary)
    (hW : ComputableInPolyTime fW encIn encWList) :
    ComputableInPolyTime
      (fun a => collapseRunExec m (fctx a) (fU a) Ls (fB a) (fW a))
      encIn (encProd encWList (encList encNat)) := by
  induction Ls generalizing fB fW with
  | nil => unfold collapseRunExec; fun_prop
  | cons layer rest ih =>
    unfold collapseRunExec
    dsimp only
    have hB' : ComputableInPolyTime (fun a => min (5 * fB a ^ 5) (fU a)) encIn encUnary :=
      binary_min_unary_left'
        (ComputableInPolyTime.binary_mul' (by fun_prop)
          (ComputableInPolyTime.binary_pow' (ComputableInPolyTime.unary_to_binary.comp hB)
            (by fun_prop)))
        hU
    have hW' : ComputableInPolyTime
        (fun a => collapseStepExec m layer (fctx a) (fU a) (fB a) (fW a)) encIn encWList := by
      fun_prop
    have hrec := ih hB' hW'
    fun_prop

/-- Restrict a weighted gate list `W` on `T` to input slots (`t % nSlot < n`), convert each
surviving gate to its `n`-bit characteristic mask, and expand multiplicities (capped at `U`). -/
private def restrictAndExpand (ctx : CompileCtx) (U : ℕ) (W : List WGate) : SymAndInstance :=
  let kept := W.filter fun e => e.1.all fun t => decide (t % ctx.nSlot < ctx.n)
  let gates := kept.flatMap fun e =>
    let mask := (List.range ctx.n).map fun i => e.1.any fun t => decide (t % ctx.nSlot = i)
    List.replicate (min e.2 U) mask
  ⟨ctx.n, gates⟩

@[local fun_prop]
private theorem computableInPolyTime_restrictAndExpand {α : Type} {encIn : α ↪ List Bool}
    {fctx : α → CompileCtx} {fU : α → ℕ} {fW : α → List WGate}
    (hctx : ComputableInPolyTime fctx encIn encCompileCtx)
    (hU : ComputableInPolyTime fU encIn encUnary)
    (hW : ComputableInPolyTime fW encIn encWList) :
    ComputableInPolyTime (fun a => restrictAndExpand (fctx a) (fU a) (fW a))
      encIn encSymAndInstance := by
  unfold restrictAndExpand
  have hrep : ComputableInPolyTime
      (fun p : α × WGate =>
        List.replicate (min p.2.2 (fU p.1))
          ((List.range (fctx p.1).n).map fun i =>
            p.2.1.any fun t => decide (t % (fctx p.1).nSlot = i)))
      (encProd encIn encWGate) (encList encBits) :=
    ComputableInPolyTime.replicate (binary_min_unary_left' (by fun_prop) (by fun_prop))
      (by polytime)
  polytime

/-- Budget-capped polynomial-time compiler for fixed tower depth `d` and modulus `m`. -/
private def compileWithBudget (d m : ℕ)
    (p : (Σ n, Circuit Unbounded.extSignature n 1) × ℕ) : SymAndInstance × SymOutParam :=
  let c := p.1
  let U := p.2
  let ctx := buildCtx m c
  let ℓ := Nat.log 2 (ctx.n + ctx.g) + 1
  let B₀ := min (3 * ((m + 1) ^ 2 + ℓ + 1)) U
  let outWire := min (c.2.code.2.getD 0 0) (ctx.n + ctx.g)
  let W₀ : List WGate := (List.range ctx.nSeed).map fun r => ([r * ctx.nSlot + outWire], 1)
  let res := collapseRunExec m ctx U (layerSpec d m) B₀ W₀
  (restrictAndExpand ctx U res.1, ⟨2 ^ ctx.w, res.2⟩)

private theorem computableInPolyTime_compileWithBudget (d m : ℕ) :
    ComputableInPolyTime (compileWithBudget d m)
      (encProd (Unbounded.encExtCircuit 1) encUnary)
      (encProd encSymAndInstance encSymOutParam) := by
  let encP := encProd (Unbounded.encExtCircuit 1) encUnary
  unfold compileWithBudget
  dsimp only
  have hctx : ComputableInPolyTime
      (fun p : (Σ n, Circuit Unbounded.extSignature n 1) × ℕ => buildCtx m p.1)
      encP encCompileCtx := by fun_prop
  have hU := ComputableInPolyTime.snd (Unbounded.encExtCircuit 1) encUnary
  have houtWire : ComputableInPolyTime
      (fun p : (Σ n, Circuit Unbounded.extSignature n 1) × ℕ =>
        min (p.1.2.code.2.getD 0 0) ((buildCtx m p.1).n + (buildCtx m p.1).g)) encP encUnary :=
    binary_min_unary_left'
      (ComputableInPolyTime.listGetDWithInput
        (computableInPolyTime_extCircuit_outputs.comp (ComputableInPolyTime.fst _ _)) (.const 0) 0)
      (by fun_prop)
  have hB₀ : ComputableInPolyTime
      (fun p : (Σ n, Circuit Unbounded.extSignature n 1) × ℕ =>
        min (3 * ((m + 1) ^ 2 +
          (Nat.log 2 ((buildCtx m p.1).n + (buildCtx m p.1).g) + 1) + 1)) p.2) encP encUnary :=
    ComputableInPolyTime.unary_min' (by polytime) hU
  have hW₀ : ComputableInPolyTime
      (fun p : (Σ n, Circuit Unbounded.extSignature n 1) × ℕ =>
        (List.range (buildCtx m p.1).nSeed).map fun r =>
          ([r * (buildCtx m p.1).nSlot +
            min (p.1.2.code.2.getD 0 0) ((buildCtx m p.1).n + (buildCtx m p.1).g)], 1))
      encP encWList :=
    ComputableInPolyTime.mapWithInput (by fun_prop)
      (ComputableInPolyTime.prod
        ((ComputableInPolyTime.cons encUnary).comp
          (ComputableInPolyTime.prod
            (ComputableInPolyTime.unary_add' (by fun_prop)
              (houtWire.comp (ComputableInPolyTime.fst encP encUnary)))
            (ComputableInPolyTime.const [])))
        (ComputableInPolyTime.const 1))
  have hres := computableInPolyTime_collapseRunExec m (layerSpec d m) hctx hU hB₀ hW₀
  have hinst := computableInPolyTime_restrictAndExpand hctx hU hres.fst'
  have hout := encSymOutParam_mk_polyTime
    (ComputableInPolyTime.binary_two_pow.comp (encCompileCtx_w_polyTime hctx)) hres.snd'
  exact (hinst.prod hout).of_enc_eq fun _ =>
    congrArg (encProd encSymAndInstance encSymOutParam) (by simp only [Function.comp_apply])

/-- The binary budget exponent `E_budget = (B₀ + 2) * (2 * B₀) ^ (5 ^ L)` whose unary power
`2 ^ E_budget` makes every cap in `compileWithBudget d m` inactive. -/
private def budgetExp (d m : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) : ℕ :=
  let ℓ := Nat.log 2 (c.1 + c.2.size) + 1
  let B₀ := 3 * ((m + 1) ^ 2 + ℓ + 1)
  (B₀ + 2) * (2 * B₀) ^ 5 ^ (d * (m + 2))

private theorem computableInPolyTime_budgetExp (d m : ℕ) :
    ComputableInPolyTime (budgetExp d m) (Unbounded.encExtCircuit 1) encNat := by
  unfold budgetExp
  have hg : ComputableInPolyTime (fun c : Σ n, Circuit Unbounded.extSignature n 1 => c.2.size)
      (Unbounded.encExtCircuit 1) encUnary :=
    ((ComputableInPolyTime.length_list _).comp computableInPolyTime_extCircuit_gates).of_enc_eq
      fun c => congrArg encUnary (Circuit.length_code_fst c.2).symm
  have hB₀B : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
        3 * ((m + 1) ^ 2 + (Nat.log 2 (c.1 + c.2.size) + 1) + 1))
      (Unbounded.encExtCircuit 1) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  fun_prop

/-! ### 5. Mathematical equivalence with `ACC0ToSymAnd.compile` -/

section Equivalence

variable {n g m ℓ : ℕ}

private def slotOffset (s : Slot n g m) : ℕ :=
  match s with
  | .inl (.input i) => i.val
  | .inl (.gate k) => n + k.val
  | .inr (k, pi) => n + g + (k.val * ((m + 1) * (m + 1)) + pi.1.val * (m + 1) + pi.2.val)

private theorem slotOffset_inl (w : Wire n g) : slotOffset (m := m) (.inl w) = w.toNat := by
  cases w <;> rfl

private theorem inrOffset_div_mod {g m : ℕ} (k : Fin g) (p i : Fin (m + 1)) :
    let off := k.val * ((m + 1) * (m + 1)) + p.val * (m + 1) + i.val
    off / ((m + 1) * (m + 1)) = k.val ∧
    off % ((m + 1) * (m + 1)) / (m + 1) = p.val ∧
    off % ((m + 1) * (m + 1)) % (m + 1) = i.val := by
  have hrem : p.val * (m + 1) + i.val < (m + 1) * (m + 1) :=
    Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt p.isLt i.isLt
  have hk := (Nat.div_mod_unique (by positivity : 0 < (m + 1) * (m + 1))).2
    ⟨show p.val * (m + 1) + i.val + (m + 1) * (m + 1) * k.val =
        k.val * ((m + 1) * (m + 1)) + p.val * (m + 1) + i.val by ring, hrem⟩
  have hpi := (Nat.div_mod_unique (Nat.succ_pos m)).2
    ⟨show i.val + (m + 1) * p.val = p.val * (m + 1) + i.val by ring, i.isLt⟩
  exact ⟨hk.1, hk.2.symm ▸ hpi.1, hk.2.symm ▸ hpi.2⟩

private theorem slotOffset_lt (s : Slot n g m) :
    slotOffset s < n + g + g * ((m + 1) * (m + 1)) := by
  rcases s with w | ⟨k, p, i⟩
  · rw [slotOffset_inl]; have := Wire.toNat_lt w; omega
  · have hrem : p.val * (m + 1) + i.val < (m + 1) * (m + 1) :=
      Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt p.isLt i.isLt
    have hoff : k.val * ((m + 1) * (m + 1)) + (p.val * (m + 1) + i.val) <
        g * ((m + 1) * (m + 1)) :=
      Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt k.isLt hrem
    simp only [slotOffset]; omega

/-- Slot bijection between `Seed ℓ × Slot n g m` and
`Fin (2 ^ (2 * ℓ + 2) * (n + g + g * (m + 1) ^ 2))`. -/
private noncomputable def slotToNat (t : Seed ℓ × Slot n g m) : ℕ :=
  let w := 2 * ℓ + 2
  let hw : w ≠ 0 := by omega
  let r := (BinaryField.equivFin hw t.1).val
  let nSlot := n + g + g * ((m + 1) * (m + 1))
  r * nSlot + slotOffset t.2

private theorem slotToNat_lt (t : Seed ℓ × Slot n g m) :
    slotToNat t < 2 ^ (2 * ℓ + 2) * (n + g + g * ((m + 1) * (m + 1))) := by
  simpa only [slotToNat, Nat.mul_comm (n + g + g * ((m + 1) * (m + 1)))] using
    Nat.mul_add_lt_mul_of_lt_of_lt
      (BinaryField.equivFin (show 2 * ℓ + 2 ≠ 0 by omega) t.1).isLt (slotOffset_lt t.2)

private theorem slotToNat_div (t : Seed ℓ × Slot n g m) :
    slotToNat t / (n + g + g * ((m + 1) * (m + 1))) =
      (BinaryField.equivFin (show 2 * ℓ + 2 ≠ 0 by omega) t.1).val := by
  have hs := slotOffset_lt t.2
  dsimp only [slotToNat]
  rw [Nat.mul_comm _ (n + g + g * ((m + 1) * (m + 1))),
    Nat.mul_add_div ((Nat.zero_le _).trans_lt hs), Nat.div_eq_of_lt hs, Nat.add_zero]

private theorem slotToNat_mod (t : Seed ℓ × Slot n g m) :
    slotToNat t % (n + g + g * ((m + 1) * (m + 1))) = slotOffset t.2 := by
  dsimp only [slotToNat]
  rw [Nat.mul_comm _ (n + g + g * ((m + 1) * (m + 1))), Nat.mul_add_mod,
    Nat.mod_eq_of_lt (slotOffset_lt t.2)]

private theorem slotToNat_inl (r : Seed ℓ) (w : Wire n g) :
    slotToNat (m := m) (r, (.inl w : Slot n g m)) =
      (BinaryField.equivFin (show 2 * ℓ + 2 ≠ 0 by omega) r).val *
        (n + g + g * ((m + 1) * (m + 1))) + w.toNat := by
  simp only [slotToNat, slotOffset_inl]

private theorem slotToNat_injective :
    Function.Injective (slotToNat (n := n) (g := g) (m := m) (ℓ := ℓ)) := by
  rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
  have hdiv := congrArg (· / (n + g + g * ((m + 1) * (m + 1)))) h
  rw [slotToNat_div, slotToNat_div] at hdiv
  have hmod := congrArg (· % (n + g + g * ((m + 1) * (m + 1)))) h
  rw [slotToNat_mod, slotToNat_mod] at hmod
  refine Prod.ext
    ((BinaryField.equivFin (show 2 * ℓ + 2 ≠ 0 by omega)).injective (Fin.ext hdiv)) ?_
  rcases s₁ with w₁ | ⟨k₁, p₁, j₁⟩ <;> rcases s₂ with w₂ | ⟨k₂, p₂, j₂⟩
  · rw [slotOffset_inl, slotOffset_inl] at hmod
    exact congrArg Sum.inl (Wire.toNat_injective hmod)
  · rw [slotOffset_inl] at hmod; have := Wire.toNat_lt w₁; simp only [slotOffset] at hmod; omega
  · rw [slotOffset_inl] at hmod; have := Wire.toNat_lt w₂; simp only [slotOffset] at hmod; omega
  · simp only [slotOffset, Nat.add_left_cancel_iff] at hmod
    have h1 := inrOffset_div_mod k₁ p₁ j₁
    have h2 := inrOffset_div_mod k₂ p₂ j₂
    exact congrArg Sum.inr (Prod.ext (Fin.ext (by rw [← h1.1, ← h2.1, hmod]))
      (Prod.ext (Fin.ext (by rw [← h1.2.1, ← h2.2.1, hmod]))
        (Fin.ext (by rw [← h1.2.2, ← h2.2.2, hmod]))))

private noncomputable def slotEquiv (n g m ℓ : ℕ) :
    Seed ℓ × Slot n g m ≃ Fin (2 ^ (2 * ℓ + 2) * (n + g + g * ((m + 1) * (m + 1)))) :=
  Equiv.ofBijective (fun t => ⟨slotToNat t, slotToNat_lt t⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun a b h => slotToNat_injective (congrArg Fin.val h), by
        have hhw : 2 * ℓ + 2 ≠ 0 := by omega
        simp only [Fintype.card_prod, Seed, BinaryField.card hhw, Fintype.card_sum, Wire.card,
          Fintype.card_fin]⟩)

private theorem slotToNat_slotEquiv_symm {a : ℕ}
    (ha : a < 2 ^ (2 * ℓ + 2) * (n + g + g * ((m + 1) * (m + 1)))) :
    slotToNat ((slotEquiv n g m ℓ).symm ⟨a, ha⟩) = a :=
  congrArg Fin.val ((slotEquiv n g m ℓ).apply_symm_apply ⟨a, ha⟩)

private theorem card_seed_slot_eq (n g m ℓ : ℕ) :
    Fintype.card (Seed ℓ × Slot n g m) = 2 ^ (2 * ℓ + 2) * (n + g + g * ((m + 1) * (m + 1))) := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (slotEquiv n g m ℓ)

/-- Decode a list of slot indices `< nTotal` into a `Finset (Seed ℓ × Slot n g m)`. -/
private noncomputable abbrev decodeIdxSet (n g m ℓ : ℕ) (S : List ℕ) :
    Finset (Seed ℓ × Slot n g m) :=
  Finset.decodeFinEquiv (slotEquiv n g m ℓ) S

private theorem mem_decodeIdxSet {S : List ℕ} {t : Seed ℓ × Slot n g m} :
    t ∈ decodeIdxSet n g m ℓ S ↔ slotToNat t ∈ S :=
  Finset.mem_decodeFinEquiv

private theorem image_slotToNat_decodeIdxSet {S : List ℕ}
    (hlt : ∀ a ∈ S, a < 2 ^ (2 * ℓ + 2) * (n + g + g * ((m + 1) * (m + 1)))) :
    (decodeIdxSet n g m ℓ S).image slotToNat = S.toFinset :=
  Finset.image_decodeFinEquiv (e := slotEquiv n g m ℓ) hlt

/-- Decode a weighted gate list `W` into a `Multiset (Finset (Seed ℓ × Slot n g m))`. -/
private noncomputable def decodeWList (n g m ℓ : ℕ) (W : List WGate) :
    Multiset (Finset (Seed ℓ × Slot n g m)) :=
  (W : Multiset WGate).bind fun e => Multiset.replicate e.2 (decodeIdxSet n g m ℓ e.1)

/-- Well-formedness invariant for a weighted gate list `W` representing `C.gates`. -/
private def WListRep (n g m ℓ : ℕ) (W : List WGate) (C : SymAnd (Seed ℓ × Slot n g m)) : Prop :=
  decodeWList n g m ℓ W = C.gates ∧
  ∀ e ∈ W, e.1.Nodup ∧ (∀ a ∈ e.1, a < 2 ^ (2 * ℓ + 2) * (n + g + g * ((m + 1) * (m + 1)))) ∧
    0 < e.2

private theorem fanIn_eq_of_wListRep {W : List WGate} {C : SymAnd (Seed ℓ × Slot n g m)}
    (hW : WListRep n g m ℓ W C) :
    (W.map fun e => e.1.length).foldl max 0 = C.fanIn := by
  have hfold_eq : ∀ (l : List ℕ) (init : ℕ),
      l.foldl max init = max init ((l : Multiset ℕ).sup) := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      rw [List.foldl_cons, ih]
      exact (Multiset.sup_cons x xs ▸ max_assoc init x (xs : Multiset ℕ).sup)
  rw [hfold_eq, Nat.zero_max, SymAnd.fanIn, ← hW.1]
  apply le_antisymm
  · rw [Multiset.sup_le]
    intro d hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
    obtain ⟨hnd, hlt, hpos⟩ := hW.2 e he
    have hmem : decodeIdxSet n g m ℓ e.1 ∈ decodeWList n g m ℓ W := by
      rw [decodeWList, Multiset.mem_bind]
      exact ⟨e, he, Multiset.mem_replicate.2 ⟨hpos.ne', rfl⟩⟩
    rw [← Finset.card_decodeFinEquiv (e := slotEquiv _ _ _ _) hnd hlt]
    exact Multiset.le_sup (Multiset.mem_map_of_mem _ hmem)
  · rw [Multiset.sup_le]
    intro d hd
    obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.1 hd
    rw [decodeWList, Multiset.mem_bind] at hS
    obtain ⟨e, he, hSe⟩ := hS
    rw [Multiset.eq_of_mem_replicate hSe]
    obtain ⟨hnd, hlt, _⟩ := hW.2 e he
    rw [Finset.card_decodeFinEquiv (e := slotEquiv _ _ _ _) hnd hlt]
    exact Multiset.le_sup (Multiset.mem_coe.2 (List.mem_map_of_mem he))

/-! #### Uncapped subset-enumeration correctness -/

private theorem subsetsUpToCapped_uncapped {N D U : ℕ} (hU : (N + 1) ^ D ≤ U) :
    (subsetsUpToCapped N D U).Nodup ∧
    ∀ s : List ℕ, s ∈ subsetsUpToCapped N D U ↔
      s.Pairwise (· < ·) ∧ s.length ≤ D ∧ ∀ a ∈ s, a < N := by
  have hcard_all : ∀ k ≤ D, #{S : Finset (Fin N) | #S ≤ k} ≤ U := fun k hk => by
    have h1 := card_filter_card_le_le_pow (ι := Fin N) k
    rw [Fintype.card_fin] at h1
    exact h1.trans ((Nat.pow_le_pow_right (Nat.succ_pos N) hk).trans hU)
  have hbij_len : ∀ (L : List (List ℕ)) (k : ℕ), L.Nodup →
      (∀ s ∈ L, s.Pairwise (· < ·) ∧ s.length ≤ k ∧ ∀ a ∈ s, a < N) →
      L.length ≤ #{S : Finset (Fin N) | #S ≤ k} := fun L k hnd hL => by
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_le_card_of_injOn (Finset.decodeFinEquiv (Equiv.refl (Fin N)))
      (fun s hs => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        obtain ⟨hp, hl, hlt⟩ := hL s (List.mem_toFinset.1 hs)
        rw [Finset.card_decodeFinEquiv hp.nodup hlt]; exact hl⟩)
      (fun s₁ hs₁ s₂ hs₂ heq => by
        obtain ⟨hp₁, -, hlt₁⟩ := hL s₁ (List.mem_toFinset.1 hs₁)
        obtain ⟨hp₂, -, hlt₂⟩ := hL s₂ (List.mem_toFinset.1 hs₂)
        exact hp₁.eq_of_mem_iff hp₂ (Finset.mem_iff_of_decodeFinEquiv_eq hlt₁ hlt₂ heq))
  have hind : ∀ k ≤ D,
      let st := (List.range k).foldl (extendSubsetsStep (N, U)) ([[]], [[]])
      st.1.Nodup ∧ st.2.Nodup ∧
      (∀ s, s ∈ st.1 ↔ s.Pairwise (· < ·) ∧ s.length ≤ k ∧ ∀ a ∈ s, a < N) ∧
      (∀ s, s ∈ st.2 ↔ s.Pairwise (· < ·) ∧ s.length = k ∧ ∀ a ∈ s, a < N) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by simp, by simp, fun s => ?_, fun s => ?_⟩
      · simp only [List.range_zero, List.foldl_nil, List.mem_singleton, Nat.le_zero,
          List.length_eq_zero_iff]
        exact ⟨by rintro rfl; simp, fun h => h.2.1⟩
      · simp only [List.range_zero, List.foldl_nil, List.mem_singleton, List.length_eq_zero_iff]
        exact ⟨by rintro rfl; simp, fun h => h.2.1⟩
    | succ k ih =>
      obtain ⟨hnd1, hnd2, hmem1, hmem2⟩ := ih (Nat.le_of_succ_le hk)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range k).foldl (extendSubsetsStep (N, U)) ([[]], [[]])
      set rawNext := prev.2.flatMap fun s => (List.range (min (s.headD N) N)).map fun a => a :: s
      have hraw_mem : ∀ s, s ∈ rawNext ↔
          s.Pairwise (· < ·) ∧ s.length = k + 1 ∧ ∀ a ∈ s, a < N := by
        intro s
        simp only [rawNext, List.mem_flatMap, List.mem_map, List.mem_range]
        constructor
        · rintro ⟨t, ht, a, ha, rfl⟩
          obtain ⟨htp, htl, hta⟩ := (hmem2 t).1 ht
          have haN : a < N := lt_of_lt_of_le ha (Nat.min_le_right _ _)
          have haHead : ∀ x ∈ t, a < x := by
            cases t with
            | nil => intro _ hx; exact absurd hx List.not_mem_nil
            | cons y ys =>
              have haY : a < y := lt_of_lt_of_le ha (by simp)
              exact fun x hx => (List.mem_cons.1 hx).elim (· ▸ haY)
                (fun h => haY.trans ((List.pairwise_cons.1 htp).1 x h))
          exact ⟨List.pairwise_cons.2 ⟨haHead, htp⟩, by simp [htl], fun x hx =>
            (List.mem_cons.1 hx).elim (· ▸ haN) (hta x)⟩
        · rintro ⟨hp, hl, hlt⟩
          cases s with
          | nil => simp at hl
          | cons a t =>
            obtain ⟨haHead, htp⟩ := List.pairwise_cons.1 hp
            have haN : a < N := hlt a List.mem_cons_self
            refine ⟨t, (hmem2 t).2 ⟨htp, by simpa using hl, fun x hx =>
              hlt x (List.mem_cons_of_mem a hx)⟩, a, ?_, rfl⟩
            cases t with
            | nil => simpa using haN
            | cons y ys => exact lt_min (haHead y List.mem_cons_self) haN
      have hraw_nd : rawNext.Nodup :=
        List.nodup_flatMap.2 ⟨fun _ _ => List.nodup_range.map fun _ _ h => (List.cons.inj h).1,
          hnd2.pairwise_of_forall_ne fun _ _ _ _ hne _ hx₁ hx₂ => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx₁
            obtain ⟨_, _, h⟩ := List.mem_map.1 hx₂
            exact hne (List.cons.inj h).2.symm⟩
      have hall_nd : (prev.1 ++ rawNext).Nodup :=
        List.nodup_append.2 ⟨hnd1, hraw_nd, fun x hx y hy hxy => by
          have := ((hmem1 x).1 hx).2.1; have := ((hraw_mem y).1 hy).2.1; subst hxy; omega⟩
      have hall_mem : ∀ s, s ∈ prev.1 ++ rawNext ↔
          s.Pairwise (· < ·) ∧ s.length ≤ k + 1 ∧ ∀ a ∈ s, a < N := fun s => by
        rw [List.mem_append, hmem1, hraw_mem]
        exact ⟨fun h => h.elim (fun ⟨hp, hl, hlt⟩ => ⟨hp, by omega, hlt⟩)
            (fun ⟨hp, hl, hlt⟩ => ⟨hp, by omega, hlt⟩),
          fun ⟨hp, hl, hlt⟩ => (Nat.lt_or_eq_of_le hl).elim
            (fun h => Or.inl ⟨hp, by omega, hlt⟩) (fun h => Or.inr ⟨hp, h, hlt⟩)⟩
      have hlen_all : (prev.1 ++ rawNext).length ≤ U :=
        (hbij_len _ (k + 1) hall_nd fun s hs => (hall_mem s).1 hs).trans (hcard_all (k + 1) hk)
      have hlen_raw : rawNext.length ≤ U := by
        have := List.length_append (as := prev.1) (bs := rawNext); omega
      simp only [extendSubsetsStep]
      rw [List.take_of_length_le hlen_raw, List.take_of_length_le hlen_all]
      exact ⟨hall_nd, hraw_nd, hall_mem, hraw_mem⟩
  obtain ⟨hnd, _, hmem, _⟩ := hind D le_rfl
  exact ⟨hnd, hmem⟩

private theorem allSubsetsCapped_uncapped {S : List ℕ} {U : ℕ} (hnd : S.Nodup)
    (hU : 2 ^ S.length ≤ U) :
    (allSubsetsCapped S U).Nodup ∧
    (∀ t ∈ allSubsetsCapped S U, t.Nodup ∧ t ⊆ S) ∧
    (∀ T : Finset ℕ, T ⊆ S.toFinset → ∃! t, t ∈ allSubsetsCapped S U ∧ t.toFinset = T) := by
  have haux : ∀ (L : List ℕ), L.Nodup → 2 ^ L.length ≤ U →
      (L.foldl (allSubsetsStep U) [[]]).Nodup ∧
      (L.foldl (allSubsetsStep U) [[]]).length = 2 ^ L.length ∧
      (∀ t ∈ L.foldl (allSubsetsStep U) [[]], t.Nodup ∧ t ⊆ L) ∧
      (∀ T : Finset ℕ, T ⊆ L.toFinset →
        ∃! t, t ∈ L.foldl (allSubsetsStep U) [[]] ∧ t.toFinset = T) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _ _
      refine ⟨by simp, by simp, fun t ht => by simp [List.mem_singleton.1 ht], fun T hT => ?_⟩
      obtain rfl : T = ∅ := Finset.subset_empty.1 (by simpa using hT)
      exact ⟨[], ⟨by simp, by simp⟩, fun t ⟨ht, _⟩ => by simpa using ht⟩
    | append_singleton L a ih =>
      intro hndL hUL
      rw [List.nodup_append] at hndL
      have haL : a ∉ L := fun h => hndL.2.2 a h a List.mem_cons_self rfl
      obtain ⟨hndA, hlenA, hsubA, hbijA⟩ := ih hndL.1
        ((Nat.pow_le_pow_right (by decide) (by simp)).trans hUL)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, allSubsetsStep]
      set acc := L.foldl (allSubsetsStep U) [[]]
      have hlen_new : (acc ++ acc.map (a :: ·)).length = 2 ^ (L ++ [a]).length := by
        simp [hlenA, pow_succ]; omega
      rw [List.take_of_length_le (hlen_new.le.trans hUL)]
      refine ⟨List.nodup_append.2 ⟨hndA, hndA.map fun _ _ h => (List.cons.inj h).2,
          fun x hx y hy hxy => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
            exact haL ((hsubA _ hx).2 (hxy ▸ List.mem_cons_self))⟩,
        hlen_new, fun t ht => ?_, fun T hT => ?_⟩
      · rcases List.mem_append.1 ht with ht | ht
        · exact ⟨(hsubA t ht).1, fun x hx => List.mem_append_left _ ((hsubA t ht).2 hx)⟩
        · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
          exact ⟨List.nodup_cons.2 ⟨fun h => haL ((hsubA t' ht').2 h), (hsubA t' ht').1⟩,
            fun x hx => (List.mem_cons.1 hx).elim
              (fun h => h ▸ List.mem_append_right _ List.mem_cons_self)
              (fun h => List.mem_append_left _ ((hsubA t' ht').2 h))⟩
      · have hT' : T.erase a ⊆ L.toFinset := fun x hx => by
          have hmem := hT (Finset.mem_of_mem_erase hx)
          simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hmem
          exact hmem.resolve_right (Finset.ne_of_mem_erase hx)
        obtain ⟨t₀, ⟨ht₀mem, ht₀eq⟩, ht₀uniq⟩ := hbijA (T.erase a) hT'
        by_cases haT : a ∈ T
        · refine ⟨a :: t₀, ⟨List.mem_append_right _ (List.mem_map_of_mem ht₀mem),
            by rw [List.toFinset_cons, ht₀eq, Finset.insert_erase haT]⟩, fun t ⟨htmem, hteq⟩ => ?_⟩
          rcases List.mem_append.1 htmem with htmem | htmem
          · exact absurd ((hsubA t htmem).2 (List.mem_toFinset.1 (hteq.symm ▸ haT))) haL
          · obtain ⟨t', ht'mem, rfl⟩ := List.mem_map.1 htmem
            have ha_not : a ∉ t'.toFinset :=
              fun h => haL ((hsubA t' ht'mem).2 (List.mem_toFinset.1 h))
            rw [ht₀uniq t' ⟨ht'mem, by rw [← hteq, List.toFinset_cons, Finset.erase_insert ha_not]⟩]
        · have hTe : T.erase a = T := Finset.erase_eq_of_notMem haT
          refine ⟨t₀, ⟨List.mem_append_left _ ht₀mem, ht₀eq.trans hTe⟩, fun t ⟨htmem, hteq⟩ => ?_⟩
          rcases List.mem_append.1 htmem with htmem | htmem
          · exact ht₀uniq t ⟨htmem, hteq.trans hTe.symm⟩
          · obtain ⟨_, _, rfl⟩ := List.mem_map.1 htmem
            exact absurd (hteq ▸ List.mem_toFinset.2 List.mem_cons_self) haT
  obtain ⟨h1, _, h2, h3⟩ := haux S hnd hU
  exact ⟨h1, h2, h3⟩

/-! #### Layer polynomial and Möbius step equivalence -/

private noncomputable def layerOfOpt (P : Program Unbounded.extSignature n g) (m ℓ : ℕ) :
    Option ℕ → SLayer (Seed ℓ) (Slot n g m)
  | none => ⟨2, fun r => combineQ P r⟩
  | some p₀ => ⟨p₀, fun _ => digitQ P p₀⟩

private theorem bitMod_modEq {M : ℕ} (b : Bool) :
    ((if b then 1 % M else 0 : ℕ) : ℤ) ≡ bitVal ℤ b [ZMOD (M : ℤ)] := by
  cases b
  · simp [bitVal]
  · simp only [↓reduceIte, bitVal, Int.natCast_emod, Nat.cast_one]
    exact Int.mod_modEq 1 M

private theorem orTestProdMod_modEq {n g m ℓ M ar : ℕ} (hM : 0 < M) (r : Seed ℓ)
    (ws : Fin ar → Wire n g) (uSub : List ℕ) (neg : Bool) :
    let w := 2 * ℓ + 2
    let rIdx := (BinaryField.equivFin (show w ≠ 0 by omega) r).val
    let nSlot := n + g + g * ((m + 1) * (m + 1))
    ((orTestProdMod w M (seedPowsForSeed (fieldTable w) w (n + g) rIdx)
      ((List.ofFn fun a => (ws a).toNat).eraseDupsBy fun a b => decide (a = b))
      (rIdx * nSlot) uSub neg : ℕ) : ℤ) ≡
    ∏ j : Fin w, (1 - ∑ wire ∈ Finset.univ.image ws,
      (((seedBasis ℓ).repr (r ^ widx wire) j).val : ℤ) *
        bitVal ℤ (xor neg (decide ((r, Sum.inl wire) ∈ decodeIdxSet n g m ℓ uSub))))
      [ZMOD (M : ℤ)] := by
  set w := 2 * ℓ + 2
  have hw : w ≠ 0 := by omega
  set rIdx := (BinaryField.equivFin hw r).val
  have hrLt : rIdx < 2 ^ w := (BinaryField.equivFin hw r).isLt
  set nSlot := n + g + g * ((m + 1) * (m + 1))
  set wsD := (List.ofFn fun a => (ws a).toNat).eraseDupsBy fun a b => decide (a = b)
  set sp := seedPowsForSeed (fieldTable w) w (n + g) rIdx
  obtain ⟨hsp_len, hsp_val⟩ := seedPowsForSeed_spec hw (n + g) hrLt
  have hwsD : wsD.toFinset = (Finset.univ.image ws).image Wire.toNat := by
    ext x; rw [List.mem_toFinset, List.mem_eraseDupsBy_eq, List.mem_ofFn, Finset.image_image]; simp
  have hcnt_eq : ∀ j : Fin w,
      (wsD.countP fun wire =>
        ((sp.getD wire []).getD j.val false) &&
          xor neg (uSub.any fun x => decide (x = rIdx * nSlot + wire)) : ℤ) =
      ∑ wire ∈ Finset.univ.image ws,
        (((seedBasis ℓ).repr (r ^ widx wire) j).val : ℤ) *
          bitVal ℤ (xor neg (decide ((r, Sum.inl wire) ∈ decodeIdxSet n g m ℓ uSub))) := by
    intro j
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_eraseDupsBy_eq _).filter _),
      List.toFinset_filter, hwsD, Finset.filter_image,
      Finset.card_image_of_injective _ Wire.toNat_injective, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun wire _ => ?_
    have hwlt : wire.toNat < n + g := Wire.toNat_lt wire
    have hsp_lt : wire.toNat < sp.length := hsp_len ▸ hwlt
    have hrepr : ((seedBasis ℓ).repr (r ^ widx wire) j).val =
        ((sp.getD wire.toNat []).getD j.val false).toNat := by
      have hwidx : widx wire = wire.toNat := by cases wire <;> rfl
      have hfv := hsp_val wire.toNat hwlt
      rw [(BinaryField.equivFin hw).symm_apply_apply r] at hfv
      rw [hwidx, List.getD_eq_getElem sp [] hsp_lt, ← hfv, seedBasis, repr_fieldOfBits]
      cases (sp[wire.toNat]'hsp_lt).getD j.val false <;> rfl
    simp only [hrepr, mem_decodeIdxSet, slotToNat_inl, ← List.decide_mem_eq_any]
    cases (sp.getD wire.toNat []).getD j.val false <;>
      cases xor neg (decide (rIdx * nSlot + wire.toNat ∈ uSub)) <;> simp [bitVal]
  unfold orTestProdMod
  simp only [posMod_eq_of_pos hM, Nat.foldl_mul_mod, Nat.one_mul, Int.natCast_emod,
    List.prod_map_range, Nat.cast_prod]
  exact (Int.mod_modEq _ _).trans (Int.ModEq.prod fun j _ =>
    (sub_modEq_of_pos hM 1 _).trans (by rw [hcnt_eq j, Nat.cast_one]))

private theorem evalCombineQMod_modEq {n g m ℓ M : ℕ} (hM : 0 < M)
    (P : Program Unbounded.extSignature n g) {ctx : CompileCtx} (hctx : CtxValid P m ℓ ctx)
    (uSub : List ℕ) (t : Seed ℓ × Slot n g m) :
    ((evalLayerQMod m none ctx M uSub (slotToNat t) : ℕ) : ℤ) ≡
      combineQ P t.1 t.2
        (fun s' => decide ((t.1, s') ∈ decodeIdxSet n g m ℓ uSub)) [ZMOD (M : ℤ)] := by
  rcases t with ⟨r, s⟩
  let w := 2 * ℓ + 2
  have hw : w ≠ 0 := by omega
  let nSlot := n + g + g * ((m + 1) * (m + 1))
  let rIdx := (BinaryField.equivFin hw r).val
  simp only [evalLayerQMod, hctx.hn, hctx.hg, hctx.hnSlot, hctx.hw, slotToNat_div, slotToNat_mod]
  rcases s with (i | k) | ⟨k, p, i⟩
  · simp only [slotOffset, i.isLt, ↓reduceIte, combineQ, ← List.decide_mem_eq_any, mem_decodeIdxSet]
    exact bitMod_modEq _
  · have hnotlt : ¬ n + k.val < n := by omega
    have hltWire : n + k.val < n + g := by have := k.isLt; omega
    simp only [slotOffset, hnotlt, hltWire, ↓reduceIte, Nat.add_sub_cancel_left, combineQ]
    rw [hctx.hgates k, hctx.hdedup k, hctx.hseedPows _ (BinaryField.equivFin hw r).isLt]
    cases hop : P.lines k with
    | mk op ws =>
      rcases op with ((_ | ar | ar) | ar)
      · have hlen1 : 0 < (List.ofFn fun a => (ws a).toNat).length := by
          simp [Unbounded.extSignature]
        simp only [extOpTag, ↓reduceIte, linePoly, List.getD_eq_getElem _ _ hlen1,
          List.getElem_ofFn, ← List.decide_mem_eq_any, mem_decodeIdxSet, ← slotToNat_inl]
        by_cases hmem : slotToNat (m := m) (r, Sum.inl (ws 0)) ∈ uSub
        · simp [hmem, bitVal]
        · simpa [hmem, bitVal] using bitMod_modEq (M := M) true
      · simp only [extOpTag, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, linePoly, orTest,
          sub_sub_cancel]
        simpa only [Bool.true_xor] using orTestProdMod_modEq (m := m) (ℓ := ℓ) hM r ws uSub true
      · simp only [extOpTag, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
          linePoly, orTest]
        have h := orTestProdMod_modEq (m := m) (ℓ := ℓ) hM r ws uSub false
        simp only [Bool.false_xor] at h
        exact (sub_modEq_of_pos hM 1 _).trans (Int.ModEq.sub_left 1 h)
      · simp only [extOpTag, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, linePoly]
        have hany_iff : ((relList m).any fun pi =>
            uSub.any fun x =>
              decide (x = rIdx * nSlot + (n + g) +
                (k.val * ((m + 1) * (m + 1)) + pi.1 * (m + 1) + pi.2))) = true ↔
            ∃ pi ∈ rel m, (r, Sum.inr (k, pi)) ∈ decodeIdxSet n g m ℓ uSub := by
          simp only [List.any_eq_true, ← List.decide_mem_eq_any, decide_eq_true_eq,
            mem_decodeIdxSet, mem_rel]
          refine ⟨fun ⟨⟨p, i⟩, hpi, hmem⟩ => ?_, fun ⟨⟨p, i⟩, ⟨hpr, hdvd⟩, hmem⟩ =>
            ⟨(p.val, i.val), mem_relList_iff.2 ⟨p.isLt, i.isLt, hpr, hdvd⟩, by
              simpa only [slotToNat, slotOffset, rIdx, nSlot, Nat.add_assoc] using hmem⟩⟩
          obtain ⟨hp, hi, hpr, hdvd⟩ := mem_relList_iff.1 hpi
          exact ⟨(⟨p, hp⟩, ⟨i, hi⟩), ⟨hpr, hdvd⟩, by
            simpa only [slotToNat, slotOffset, rIdx, nSlot, Nat.add_assoc] using hmem⟩
        rw [← bitVal_decide_exists_mem,
          Bool.eq_iff_iff.2 (hany_iff.trans decide_eq_true_iff.symm)]
        exact bitMod_modEq _
  · simp only [slotOffset,
      show ¬ n + g + (k.val * ((m + 1) * (m + 1)) + p.val * (m + 1) + i.val) < n by omega,
      show ¬ n + g + (k.val * ((m + 1) * (m + 1)) + p.val * (m + 1) + i.val) < n + g by omega,
      ↓reduceIte, combineQ, ← List.decide_mem_eq_any, mem_decodeIdxSet]
    exact bitMod_modEq _

private theorem evalDigitQMod_modEq {n g m ℓ M : ℕ} (hm : 0 < m)
    (P : Program Unbounded.extSignature n g) {ctx : CompileCtx} (hctx : CtxValid P m ℓ ctx)
    (p₀ : ℕ) (uSub : List ℕ) (t : Seed ℓ × Slot n g m) :
    ((evalLayerQMod m (some p₀) ctx M uSub (slotToNat t) : ℕ) : ℤ) ≡
      digitQ P p₀ t.2
        (fun s' => decide ((t.1, s') ∈ decodeIdxSet n g m ℓ uSub)) [ZMOD (M : ℤ)] := by
  rcases t with ⟨r, wire | ⟨k, p, i⟩⟩
  · simp only [evalLayerQMod, hctx.hn, hctx.hg, hctx.hnSlot, slotToNat_mod,
      slotOffset_inl, Wire.toNat_lt wire, ↓reduceIte, digitQ, ← List.decide_mem_eq_any,
      mem_decodeIdxSet]
    exact bitMod_modEq _
  · simp only [evalLayerQMod, hctx.hn, hctx.hg, hctx.hnSlot, slotToNat_div, slotToNat_mod,
      slotOffset]
    have hnotlt : ¬ n + g + (k.val * ((m + 1) * (m + 1)) + p.val * (m + 1) + i.val) < n + g := by
      omega
    obtain ⟨hk, hp, hi⟩ := inrOffset_div_mod k p i
    simp only [hnotlt, ↓reduceIte, Nat.add_sub_cancel_left, hk, hp, hi, digitQ]
    have hcond_iff : (decide (p.val = p₀) && (relList m).any
        (fun pi => decide (pi.1 = p.val) && decide (pi.2 = i.val))) = true ↔
        (p.val = p₀ ∧ (p, i) ∈ rel m) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, mem_rel]
      exact ⟨fun ⟨hp0, ⟨_, _⟩, hpi, rfl, rfl⟩ => ⟨hp0, (mem_relList_iff.1 hpi).2.2⟩,
        fun ⟨hp0, hpr, hdvd⟩ => ⟨hp0, (p.val, i.val),
          mem_relList_iff.2 ⟨p.isLt, i.isLt, hpr, hdvd⟩, rfl, rfl⟩⟩
    by_cases hcond : p.val = p₀ ∧ (p, i) ∈ rel m
    · rw [ite_eq_left (hcond_iff.2 hcond), ite_eq_left hcond]
      have he_le : p₀ ^ i.val ≤ m := by
        obtain ⟨rfl, hpi⟩ := hcond
        exact (Nat.pow_le_pow_right (mem_rel.1 hpi).1.pos (Nat.le_succ _)).trans
          (Nat.le_of_dvd hm (mem_rel.1 hpi).2)
      rw [Nat.min_eq_left he_le, hctx.hgates k, digitPoly, sum_powersetCard_monomial]
      have hcnt_eq : ((List.ofFn fun a => ((P.lines k).wires a).toNat).countP
          fun wire => uSub.any fun x =>
            decide (x = (BinaryField.equivFin (show 2 * ℓ + 2 ≠ 0 by omega) r).val *
              (n + g + g * ((m + 1) * (m + 1))) + wire)) =
          #{a | decide ((r, Sum.inl ((P.lines k).wires a)) ∈
            decodeIdxSet n g m ℓ uSub) = true} := by
        rw [List.countP_ofFn, Finset.card_filter, Finset.card_filter]
        exact Finset.sum_congr rfl fun a _ => by
          simp only [← List.decide_mem_eq_any, mem_decodeIdxSet, slotToNat_inl]
      rw [hcnt_eq, Int.natCast_emod]
      exact Int.mod_modEq _ _
    · rw [ite_eq_right (fun h => hcond (hcond_iff.1 h)), ite_eq_right hcond]
      simp only [← List.decide_mem_eq_any, mem_decodeIdxSet]
      exact bitMod_modEq _

private theorem evalLayerQMod_modEq {n g m ℓ M : ℕ} (hm : 0 < m) (hM : 0 < M)
    (P : Program Unbounded.extSignature n g) {ctx : CompileCtx} (hctx : CtxValid P m ℓ ctx)
    (layer : Option ℕ) (uSub : List ℕ) (t : Seed ℓ × Slot n g m) :
    ((evalLayerQMod m layer ctx M uSub (slotToNat t) : ℕ) : ℤ) ≡
      (layerOfOpt P m ℓ layer).lift.q t
        (fun t' => decide (t' ∈ decodeIdxSet n g m ℓ uSub)) [ZMOD (M : ℤ)] := by
  cases layer with
  | none => exact evalCombineQMod_modEq hM P hctx uSub t
  | some p₀ => exact evalDigitQMod_modEq hm P hctx p₀ uSub t

private theorem amplifiedCountMod_modEq {n g m ℓ M k : ℕ} (hm : 0 < m) (hM : 0 < M)
    (P : Program Unbounded.extSignature n g) {ctx : CompileCtx} (hctx : CtxValid P m ℓ ctx)
    (layer : Option ℕ) (W : List WGate)
    (C : SymAnd (Seed ℓ × Slot n g m)) (hW : WListRep n g m ℓ W C) (uSub : List ℕ) :
    let L := layerOfOpt P m ℓ layer
    ((amplifiedCountMod m layer ctx k M W uSub : ℕ) : ℤ) ≡
      SymAnd.amplifiedCount C L.lift k
        (fun t' => decide (t' ∈ decodeIdxSet n g m ℓ uSub)) [ZMOD (M : ℤ)] := by
  let L := layerOfOpt P m ℓ layer
  let v : Seed ℓ × Slot n g m → Bool :=
    fun t' => decide (t' ∈ decodeIdxSet n g m ℓ uSub)
  have hL_p : L.lift.p = layer.getD 2 := by cases layer <;> rfl
  have hslot_mod : ∀ t : Seed ℓ × Slot n g m,
      ((evalOneSubParityAmpMod k M
        (powMod M (evalLayerQMod m layer ctx M uSub (slotToNat t))
          (layer.getD 2 - 1)) : ℕ) : ℤ) ≡
      1 - (parityAmplifier k).eval (L.lift.q t v ^ (L.lift.p - 1)) [ZMOD (M : ℤ)] := by
    intro t
    set q := evalLayerQMod m layer ctx M uSub (slotToNat t)
    have hpow : ((powMod M q (layer.getD 2 - 1) : ℕ) : ℤ) ≡
        L.lift.q t v ^ (L.lift.p - 1) [ZMOD (M : ℤ)] := by
      rw [powMod_of_ne_zero hM.ne', Int.natCast_emod, Int.natCast_pow, hL_p]
      exact (Int.mod_modEq _ _).trans ((evalLayerQMod_modEq hm hM P hctx layer uSub t).pow _)
    refine (evalOneSubParityAmpMod_modEq hM).trans (Int.ModEq.sub_left 1 ?_)
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    exact Int.ModEq.sum fun i _ => Int.ModEq.mul_left _ (hpow.pow i)
  have hprod_mod : ∀ (S : List ℕ), S.Nodup →
      (∀ a ∈ S, a < 2 ^ (2 * ℓ + 2) * (n + g + g * ((m + 1) * (m + 1)))) →
      ((ampGateProdMod m layer ctx k M uSub S : ℕ) : ℤ) ≡
      ∏ t ∈ decodeIdxSet n g m ℓ S,
        (1 - (parityAmplifier k).eval (L.lift.q t v ^ (L.lift.p - 1))) [ZMOD (M : ℤ)] := by
    intro S hnd hlt
    simp only [ampGateProdMod, posMod_eq_of_pos hM, Nat.foldl_mul_mod, Nat.one_mul,
      Int.natCast_emod, Nat.cast_list_prod, List.map_map]
    refine (Int.mod_modEq _ _).trans ?_
    rw [← List.prod_toFinset _ hnd, ← image_slotToNat_decodeIdxSet hlt,
      Finset.prod_image slotToNat_injective.injOn]
    exact Int.ModEq.prod fun t _ => hslot_mod t
  have hsum_eq : SymAnd.amplifiedCount C L.lift k v =
      (W.map fun e => (e.2 : ℤ) * ∏ t ∈ decodeIdxSet n g m ℓ e.1,
        (1 - (parityAmplifier k).eval (L.lift.q t v ^ (L.lift.p - 1)))).sum := by
    rw [SymAnd.amplifiedCount, ← hW.1, decodeWList, Multiset.map_bind, Multiset.sum_bind]
    simp only [Multiset.map_replicate, Multiset.sum_replicate, ← Multiset.sum_coe, Multiset.map_coe]
    rfl
  dsimp only
  rw [hsum_eq, amplifiedCountMod]
  simp only [posMod_eq_of_pos hM]
  let weight (e : WGate) := e.2 % M * ampGateProdMod m layer ctx k M uSub e.1 % M
  have hsum := Nat.foldl_add_mod weight M W 0
  simp only [Nat.zero_mod, Nat.zero_add] at hsum
  change ((W.foldl (fun acc e => (acc + weight e) % M) 0 : ℕ) : ℤ) ≡ _ [ZMOD (M : ℤ)]
  rw [hsum, Int.natCast_emod, Nat.cast_list_sum, List.map_map]
  refine (Int.mod_modEq _ _).trans (Int.ModEq.listSum_map fun e he => ?_)
  dsimp only [weight, Function.comp_apply]
  rw [Int.natCast_emod, Nat.cast_mul, Int.natCast_emod]
  exact (Int.mod_modEq _ _).trans
    ((Int.mod_modEq _ _).mul (hprod_mod e.1 (hW.2 e he).1 (hW.2 e he).2.1))

private theorem mobiusCoeffMod_eq {n g m ℓ k M U : ℕ} (hm : 0 < m) (hM : 0 < M)
    (P : Program Unbounded.extSignature n g) {ctx : CompileCtx} (hctx : CtxValid P m ℓ ctx)
    (layer : Option ℕ) (W : List WGate)
    (C : SymAnd (Seed ℓ × Slot n g m)) (hW : WListRep n g m ℓ W C)
    {S : List ℕ} (hSnd : S.Nodup)
    (hSlt : ∀ a ∈ S, a < 2 ^ (2 * ℓ + 2) * (n + g + g * ((m + 1) * (m + 1))))
    (h2S : 2 ^ S.length ≤ U) :
    let L := layerOfOpt P m ℓ layer
    mobiusCoeffMod m layer ctx k M U W S =
      (subsetMobius (fun U' => SymAnd.amplifiedCount C L.lift k fun t => decide (t ∈ U'))
        (decodeIdxSet n g m ℓ S) % (M : ℤ)).toNat := by
  let L := layerOfOpt P m ℓ layer
  obtain ⟨hsubs_nd, hsubs_sub, hsubs_bij⟩ := allSubsetsCapped_uncapped hSnd h2S
  let term (uSub : List ℕ) :=
    let val := amplifiedCountMod m layer ctx k M W uSub
    if (S.length - uSub.length) % 2 = 0 then val % M else (M - val % M) % M
  have hresidue : mobiusCoeffMod m layer ctx k M U W S =
      ((allSubsetsCapped S U).map term).sum % M := by
    simpa only [mobiusCoeffMod, posMod_eq_of_pos hM, Nat.zero_mod, Nat.zero_add] using
      Nat.foldl_add_mod term M (allSubsetsCapped S U) 0
  have hterm (uSub : List ℕ) : (term uSub : ℤ) ≡
      (-1 : ℤ) ^ (S.length - uSub.length) *
        (amplifiedCountMod m layer ctx k M W uSub : ℤ) [ZMOD (M : ℤ)] := by
    dsimp only [term]
    by_cases hpar : (S.length - uSub.length) % 2 = 0
    · rw [ite_eq_left hpar, Int.natCast_emod, (Nat.even_iff.2 hpar).neg_one_pow, one_mul]
      exact Int.mod_modEq _ _
    · rw [ite_eq_right hpar, (Nat.odd_iff.2 (by omega)).neg_one_pow, neg_one_mul]
      simpa only [Nat.add_zero, Nat.cast_zero, zero_sub] using sub_modEq_of_pos hM 0 _
  have hsum : (((allSubsetsCapped S U).map term).sum : ℤ) ≡
      subsetMobius (fun U' => SymAnd.amplifiedCount C L.lift k fun t => decide (t ∈ U'))
        (decodeIdxSet n g m ℓ S) [ZMOD (M : ℤ)] := by
    rw [Nat.cast_list_sum, List.map_map]
    refine (Int.ModEq.listSum_map fun u _ => hterm u).trans ?_
    rw [subsetMobius, ← List.sum_toFinset _ hsubs_nd]
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    refine (Int.ModEq.sum fun uSub _ =>
      Int.ModEq.mul_left _ (amplifiedCountMod_modEq hm hM P hctx layer W C hW uSub)).trans ?_
    exact congrArg (· % (M : ℤ)) (Finset.sum_bij (fun uSub _ => decodeIdxSet n g m ℓ uSub)
      (fun uSub hu => Finset.mem_powerset.2 fun t ht =>
        mem_decodeIdxSet.2 ((hsubs_sub uSub (List.mem_toFinset.1 hu)).2 (mem_decodeIdxSet.1 ht)))
      (fun u₁ hu₁ u₂ hu₂ heq => by
        have h1 := hsubs_sub u₁ (List.mem_toFinset.1 hu₁)
        have h2 := hsubs_sub u₂ (List.mem_toFinset.1 hu₂)
        have hset : u₁.toFinset = u₂.toFinset := Finset.ext fun a => by
          simpa only [List.mem_toFinset] using Finset.mem_iff_of_decodeFinEquiv_eq
            (fun a ha => hSlt a (h1.2 ha)) (fun a ha => hSlt a (h2.2 ha)) heq a
        obtain ⟨_, _, huniq⟩ := hsubs_bij u₁.toFinset fun x hx =>
          List.mem_toFinset.2 (h1.2 (List.mem_toFinset.1 hx))
        exact (huniq u₁ ⟨List.mem_toFinset.1 hu₁, rfl⟩).trans
          (huniq u₂ ⟨List.mem_toFinset.1 hu₂, hset.symm⟩).symm)
      (fun U' hU' => by
        have hsubT : U'.image slotToNat ⊆ S.toFinset := by
          rw [← image_slotToNat_decodeIdxSet hSlt]
          exact Finset.image_mono slotToNat (Finset.mem_powerset.1 hU')
        obtain ⟨uSub, ⟨huMem, huEq⟩, _⟩ := hsubs_bij (U'.image slotToNat) hsubT
        exact ⟨uSub, List.mem_toFinset.2 huMem, by
          ext t; rw [mem_decodeIdxSet, ← List.mem_toFinset, huEq,
            slotToNat_injective.mem_finset_image]⟩)
      (fun uSub hu => by
        have hsub := hsubs_sub uSub (List.mem_toFinset.1 hu)
        rw [Finset.card_decodeFinEquiv (e := slotEquiv _ _ _ _) hSnd hSlt,
          Finset.card_decodeFinEquiv (e := slotEquiv _ _ _ _) hsub.1
            fun a ha => hSlt a (hsub.2 ha)]))
  rw [hresidue]
  exact (Int.toNat_natCast _).symm.trans (congrArg Int.toNat (by rw [Int.natCast_emod]; exact hsum))

private theorem collapseStepExec_rep {n g m ℓ B U : ℕ} (hm : 0 < m)
    (P : Program Unbounded.extSignature n g) {ctx : CompileCtx} (hctx : CtxValid P m ℓ ctx)
    (layer : Option ℕ) (hp : (layer.getD 2).Prime)
    (W : List WGate) (C : SymAnd (Seed ℓ × Slot n g m)) (hW : WListRep n g m ℓ W C)
    (hD_U : C.fanIn * ((2 * (B + 1) - 1) * ((layer.getD 2 - 1) * B)) ≤ U)
    (hSub_U : (Fintype.card (Seed ℓ × Slot n g m) + 1) ^
        (C.fanIn * ((2 * (B + 1) - 1) * ((layer.getD 2 - 1) * B))) ≤ U)
    (hPow_U : 2 ^ (C.fanIn * ((2 * (B + 1) - 1) * ((layer.getD 2 - 1) * B))) ≤ U) :
    let L := layerOfOpt P m ℓ layer
    WListRep n g m ℓ
      (collapseStepExec m layer ctx U B W)
      (SymAnd.collapseStep C L.lift (B + 1) B) := by
  let p := layer.getD 2
  let L := layerOfOpt P m ℓ layer
  let M := p ^ (B + 1)
  have hM : 0 < M := pow_pos hp.pos _
  have hLp : L.lift.p = p := by cases layer <;> rfl
  let D := C.fanIn * ((2 * (B + 1) - 1) * ((p - 1) * B))
  let N := 2 ^ (2 * ℓ + 2) * (n + g + g * ((m + 1) * (m + 1)))
  have hD_min : min ((W.map fun e => e.1.length).foldl max 0 *
      ((2 * (B + 1) - 1) * ((layer.getD 2 - 1) * B))) U = D := by
    rw [fanIn_eq_of_wListRep hW]; exact Nat.min_eq_left hD_U
  obtain ⟨hcand_nd, hcand_mem⟩ :=
    subsetsUpToCapped_uncapped (N := N) (D := D) (U := U)
      (by dsimp only [N]; rwa [← card_seed_slot_eq n g m ℓ])
  refine ⟨?_, fun e he => ?_⟩
  · rw [collapseStepExec]
    dsimp only
    rw [hctx.hnTotal, hD_min, SymAnd.collapseStep, SymAnd.ofLowDegree, SymAnd.mobiusGates, hLp]
    have hbind_filt : decodeWList n g m ℓ
        (((subsetsUpToCapped N D U).map fun S =>
            (S, mobiusCoeffMod m layer ctx (B + 1) M U W S)).filter
          fun e => decide (0 < e.2)) =
        ((subsetsUpToCapped N D U : Multiset (List ℕ)).bind fun S =>
          Multiset.replicate (mobiusCoeffMod m layer ctx (B + 1) M U W S)
            (decodeIdxSet n g m ℓ S)) := by
      simp only [decodeWList, ← Multiset.filter_coe, ← Multiset.map_coe, Multiset.bind_filter,
        Multiset.bind_map]
      refine Multiset.bind_congr fun S _ => ?_
      split_ifs with h
      · rfl
      · rw [Nat.eq_zero_of_not_pos h, Multiset.replicate_zero]
    have hmap_sets : (subsetsUpToCapped N D U : Multiset (List ℕ)).map
        (decodeIdxSet n g m ℓ) =
        (Finset.univ.filter fun S : Finset (Seed ℓ × Slot n g m) => #S ≤ D).val := by
      rw [Multiset.map_coe]
      refine (Multiset.Nodup.ext (Multiset.coe_nodup.2 (hcand_nd.map_on fun s₁ hs₁ s₂ hs₂ heq => by
          obtain ⟨hp₁, _, hlt₁⟩ := (hcand_mem s₁).1 hs₁
          obtain ⟨hp₂, _, hlt₂⟩ := (hcand_mem s₂).1 hs₂
          exact hp₁.eq_of_mem_iff hp₂ (Finset.mem_iff_of_decodeFinEquiv_eq hlt₁ hlt₂ heq)))
        (Finset.nodup _)).2 fun S => ?_
      simp only [Multiset.mem_coe, List.mem_map, Finset.mem_val, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun ⟨s, hs, h⟩ => by
          obtain ⟨hp, hl, hlt⟩ := (hcand_mem s).1 hs
          rw [← h, Finset.card_decodeFinEquiv (e := slotEquiv _ _ _ _) hp.nodup hlt]; exact hl,
        fun hScard => by
          obtain ⟨s, hsp, hsl, hlt, heq⟩ :=
            Finset.exists_pairwise_decodeFinEquiv (slotEquiv _ _ _ _) S
          exact ⟨s, (hcand_mem s).2 ⟨hsp, hsl.le.trans hScard, hlt⟩, heq⟩⟩
    rw [hbind_filt, ← hmap_sets, Multiset.bind_map]
    refine Multiset.bind_congr fun S hS => ?_
    obtain ⟨hSp, hSl, hSlt⟩ := (hcand_mem S).1 hS
    rw [mobiusCoeffMod_eq hm hM P hctx layer W C hW hSp.nodup hSlt
      ((Nat.pow_le_pow_right (by decide) hSl).trans hPow_U)]
  · rw [collapseStepExec] at he
    dsimp only at he
    rw [hctx.hnTotal, hD_min] at he
    simp only [List.mem_filter, List.mem_map, decide_eq_true_eq] at he
    obtain ⟨⟨S, hS, rfl⟩, hpos⟩ := he
    obtain ⟨hp, _, hlt⟩ := (hcand_mem S).1 hS
    exact ⟨hp.nodup, hlt, hpos⟩

/-! #### Tower collapse and restriction equivalence -/

private noncomputable def layersOfSpec (P : Program Unbounded.extSignature n g) (m ℓ : ℕ)
    (Ls : List (Option ℕ)) : List (SLayer (Seed ℓ) (Slot n g m)) :=
  Ls.map (layerOfOpt P m ℓ)

private theorem layersOfSpec_layerSpec (P : Program Unbounded.extSignature n g) (m ℓ d : ℕ) :
    layersOfSpec P m ℓ (layerSpec d m) = towerS P m ℓ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [layersOfSpec] at ih ⊢
    simp only [layerSpec, towerS, macroS, List.map_append, List.map_cons, List.map_map,
      Function.comp_def, layerOfOpt, ih]

private theorem collapseRunExec_spec {n g m ℓ B_init B U : ℕ} (hm : 0 < m)
    (P : Program Unbounded.extSignature n g) {ctx : CompileCtx} (hctx : CtxValid P m ℓ ctx)
    (Ls : List (Option ℕ))
    (W : List WGate) (C : SymAnd (Seed ℓ × Slot n g m)) (hW : WListRep n g m ℓ W C)
    (hB_ge : B_init ≤ B)
    (hLs_ok : ∀ layer ∈ Ls, (layer.getD 2).Prime ∧ layer.getD 2 ≤ B_init)
    (hLs_deg : ∀ L ∈ (layersOfSpec P m ℓ Ls).map SLayer.lift,
      L.p.Prime ∧ L.p ≤ B ∧ ∀ t, L.q t ∈ lowDegree ℤ (Seed ℓ × Slot n g m) B)
    (hT : Fintype.card (Seed ℓ × Slot n g m) + 1 ≤ 2 ^ B_init)
    (hf : C.fanIn ≤ B) (hs : C.size ≤ 2 ^ B)
    (hU : 2 ^ ((B_init + 2) * (2 * B) ^ 5 ^ Ls.length) ≤ U) :
    let Ls' := (layersOfSpec P m ℓ Ls).map SLayer.lift
    let res := collapseRunExec m ctx U Ls B W
    WListRep n g m ℓ res.1 (SymAnd.collapseRun C Ls' B) ∧
    (∀ (C' : SymAnd (Seed ℓ × Slot n g m)) z,
      (SymAnd.collapseRun C' Ls' B).out z = C'.out (SymOutParam.nestedMod res.2 z)) ∧
    res.2.length = Ls.length ∧
    (∀ M ∈ res.2, M ≤ 2 ^ ((B_init + 2) * (2 * B) ^ 5 ^ Ls.length)) ∧
    (∀ e ∈ res.1, e.2 ≤ U) := by
  induction Ls generalizing W C B with
  | nil =>
    refine ⟨hW, fun _ _ => rfl, rfl, fun _ h => absurd h List.not_mem_nil, fun e he => ?_⟩
    simp only [collapseRunExec] at he
    have hcard_le : e.2 ≤ C.size := by
      rw [SymAnd.size, ← hW.1, decodeWList, Multiset.card_bind]
      simp only [Function.comp_def, Multiset.card_replicate]
      exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ (Multiset.mem_coe.2 he))
    have hB0 : B ≤ (B_init + 2) * (2 * B) ^ 5 ^ 0 := by
      simp only [pow_zero, pow_one]
      exact (show B ≤ 1 * (2 * B) by omega).trans (Nat.mul_le_mul_right _ (by omega))
    exact hcard_le.trans (hs.trans ((Nat.pow_le_pow_right (by decide) hB0).trans hU))
  | cons layer rest ih =>
    let p := layer.getD 2
    let D := C.fanIn * ((2 * (B + 1) - 1) * ((p - 1) * B))
    let B₁ := 5 * B ^ 5
    let E := (B_init + 2) * (2 * B) ^ 5 ^ (layer :: rest).length
    obtain ⟨hp, hpBi⟩ := hLs_ok layer List.mem_cons_self
    have hpB : p ≤ B := hpBi.trans hB_ge
    have hB1 : 1 ≤ B := le_trans hp.one_lt.le hpB
    have hD_le : D ≤ 3 * B ^ 4 := by
      dsimp only [D]
      calc C.fanIn * ((2 * (B + 1) - 1) * ((p - 1) * B)) ≤ B * (3 * B * (B * B)) :=
            Nat.mul_le_mul hf (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right B (by omega)))
        _ = 3 * B ^ 4 := by ring
    have hB_le_B1 : B ≤ B₁ :=
      (Nat.le_self_pow (by norm_num) B).trans (Nat.le_mul_of_pos_left _ (by norm_num))
    have hD_le_B1 : D ≤ B₁ := hD_le.trans <|
      (Nat.mul_le_mul_right _ (by decide : 3 ≤ 5)).trans
        (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right hB1 (by decide : 4 ≤ 5)))
    have h5pow : (2 * B₁) ^ 5 ^ rest.length ≤ (2 * B) ^ 5 ^ (layer :: rest).length := by
      rw [List.length_cons, pow_succ', pow_mul]
      refine Nat.pow_le_pow_left ?_ _
      dsimp only [B₁]; rw [← mul_assoc, mul_pow]; exact Nat.mul_le_mul_right _ (by norm_num)
    have hB1_le_pow : B₁ ≤ (2 * B) ^ 5 ^ (layer :: rest).length :=
      (show B₁ ≤ 2 * B₁ by omega).trans
        ((Nat.le_self_pow (pow_ne_zero _ (by decide)) (2 * B₁)).trans h5pow)
    have hExp_step : (B_init + 2) * (2 * B₁) ^ 5 ^ rest.length ≤ E := Nat.mul_le_mul_left _ h5pow
    have hD_pow : D ≤ (2 * B) ^ 5 ^ (layer :: rest).length := hD_le_B1.trans hB1_le_pow
    have hPow_U : 2 ^ D ≤ U :=
      (Nat.pow_le_pow_right (by decide)
        (hD_pow.trans (Nat.le_mul_of_pos_left _ (by omega)))).trans hU
    have hD_U : D ≤ U := Nat.lt_two_pow_self.le.trans hPow_U
    have hSub_U : (Fintype.card (Seed ℓ × Slot n g m) + 1) ^ D ≤ U := by
      calc _ ≤ (2 ^ B_init) ^ D := Nat.pow_le_pow_left hT _
        _ = 2 ^ (B_init * D) := (pow_mul 2 B_init D).symm
        _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) hD_pow)
        _ ≤ U := hU
    have hB1_U : B₁ ≤ U :=
      ((hB1_le_pow.trans (Nat.le_mul_of_pos_left _ (by omega))).trans
        Nat.lt_two_pow_self.le).trans hU
    have hStep := collapseStepExec_rep hm P hctx layer hp W C hW hD_U hSub_U hPow_U
    let L₀ : SLayer (Seed ℓ) (Slot n g m) := layerOfOpt P m ℓ layer
    have hL₀_p : L₀.lift.p = p := by cases layer <;> rfl
    have hf1 : (SymAnd.collapseStep C L₀.lift (B + 1) B).fanIn ≤ B₁ := by
      have h1 := SymAnd.fanIn_collapseStep_le C L₀.lift (B + 1) B
      rw [hL₀_p] at h1; exact h1.trans hD_le_B1
    have hs1 : (SymAnd.collapseStep C L₀.lift (B + 1) B).size ≤ 2 ^ B₁ := by
      have h1 := SymAnd.size_collapseStep_le C L₀.lift (hL₀_p ▸ hp.pos) (B + 1) B
      rw [hL₀_p] at h1
      have hlog : B * (B + 1) + B * D ≤ B₁ := by
        have h1' : B ^ 1 ≤ B ^ 5 := Nat.pow_le_pow_right hB1 (by norm_num)
        have h2' : B ^ 2 ≤ B ^ 5 := Nat.pow_le_pow_right hB1 (by norm_num)
        have h3' : B * D ≤ 3 * B ^ 5 :=
          (Nat.mul_le_mul_left B hD_le).trans_eq (by ring)
        have h5' : B * (B + 1) = B ^ 2 + B ^ 1 := by ring
        dsimp only [B₁]; omega
      calc _ ≤ (2 ^ B) ^ (B + 1) * (2 ^ B) ^ D :=
            h1.trans (Nat.mul_le_mul
              (Nat.pow_le_pow_left (hpB.trans Nat.lt_two_pow_self.le) _)
              (Nat.pow_le_pow_left (hT.trans (Nat.pow_le_pow_right (by decide) hB_ge)) _))
        _ = 2 ^ (B * (B + 1) + B * D) := by rw [← pow_mul, ← pow_mul, ← pow_add]
        _ ≤ 2 ^ B₁ := Nat.pow_le_pow_right (by decide) hlog
    have hIH := ih (collapseStepExec m layer ctx U B W)
      (SymAnd.collapseStep C L₀.lift (B + 1) B) hStep (hB_ge.trans hB_le_B1)
      (fun l hl => hLs_ok l (List.mem_cons_of_mem layer hl))
      (fun L' hL' => by
        have h := hLs_deg L' (List.mem_cons_of_mem _ hL')
        exact ⟨h.1, h.2.1.trans hB_le_B1, fun t => lowDegree_mono hB_le_B1 (h.2.2 t)⟩)
      hf1 hs1 ((Nat.pow_le_pow_right (by decide) hExp_step).trans hU)
    have hM_le : p ^ (B + 1) ≤ 2 ^ E := by
      have hBsucc : B + 1 ≤ (2 * B) ^ 5 ^ (layer :: rest).length :=
        (show B + 1 ≤ 2 * B by omega).trans (Nat.le_self_pow (pow_ne_zero _ (by decide)) (2 * B))
      calc p ^ (B + 1) ≤ (2 ^ B_init) ^ (B + 1) :=
            Nat.pow_le_pow_left (hpBi.trans Nat.lt_two_pow_self.le) _
        _ = 2 ^ (B_init * (B + 1)) := (pow_mul 2 B_init (B + 1)).symm
        _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) hBsucc)
    obtain ⟨hRep, hOut, hLen, hMods, hE⟩ := hIH
    have hminB1 : min (5 * B ^ 5) U = B₁ := Nat.min_eq_left hB1_U
    dsimp only
    rw [show layersOfSpec P m ℓ (layer :: rest) =
        L₀ :: layersOfSpec P m ℓ rest from rfl, List.map_cons, SymAnd.collapseRun]
    simp only [collapseRunExec, hminB1]
    refine ⟨hRep, fun C' z => by
      rw [SymAnd.collapseRun, hOut _ z, SymAnd.collapseStep, SymAnd.ofLowDegree, hL₀_p]; rfl,
      by simp [hLen], fun M' hM' => (List.mem_cons.1 hM').elim (· ▸ hM_le)
        fun h => (hMods M' h).trans (Nat.pow_le_pow_right (by decide) hExp_step), hE⟩

private theorem restrictAndExpand_spec {n g m ℓ U : ℕ} {ctx : CompileCtx}
    (hn : ctx.n = n) (hnSlot : ctx.nSlot = n + g + g * ((m + 1) * (m + 1)))
    (W : List WGate) (C : SymAnd (Seed ℓ × Slot n g m)) (hW : WListRep n g m ℓ W C)
    (hU : ∀ e ∈ W, e.2 ≤ U) :
    let inst := restrictAndExpand ctx U W
    inst.n = n ∧
    (∀ g' ∈ inst.gates, g'.length = n) ∧
    (inst.gates.map (gateSet n) : Multiset (Finset (Fin n))) =
      (C.restrict slotInput).gates := by
  let nSlot := n + g + g * ((m + 1) * (m + 1))
  refine ⟨hn, fun g' hg' => ?_, ?_⟩
  · simp only [restrictAndExpand, List.mem_flatMap, List.mem_filter, List.mem_replicate] at hg'
    obtain ⟨_, _, _, rfl⟩ := hg'
    simp only [List.length_map, List.length_range, hn]
  · dsimp only [restrictAndExpand]
    rw [hn, hnSlot, SymAnd.restrict, ← hW.1, decodeWList]
    have hSlot_mod : ∀ t : Seed ℓ × Slot n g m,
        (slotToNat t % nSlot < n ↔ (slotInput t).isSome) ∧
        ∀ i : Fin n, (slotToNat t % nSlot = i.val ↔ slotInput t = some i) := by
      rintro ⟨r, (i | k) | ⟨k, p, i⟩⟩ <;> rw [slotToNat_mod]
      · exact ⟨by simp [slotOffset, slotInput, i.isLt],
          fun j => by simp [slotOffset, slotInput, Fin.ext_iff]⟩
      · exact ⟨by simp [slotOffset, slotInput],
          fun j => by have := j.isLt; simp [slotOffset, slotInput]; omega⟩
      · exact ⟨by simp [slotOffset, slotInput]; omega,
          fun j => by have := j.isLt; simp [slotOffset, slotInput]; omega⟩
    have hEntry_eq : ∀ e ∈ W,
        (e.1.all fun a => decide (a % nSlot < n)) = true ↔
          ∀ t ∈ decodeIdxSet n g m ℓ e.1, (slotInput t).isSome := by
      intro e he
      have hlt := (hW.2 e he).2.1
      simp only [List.all_eq_true, decide_eq_true_eq, mem_decodeIdxSet]
      refine ⟨fun h t ht => (hSlot_mod t).1.1 (h (slotToNat t) ht), fun h a ha => ?_⟩
      have ht_val := slotToNat_slotEquiv_symm (hlt a ha)
      rw [← ht_val]
      exact (hSlot_mod _).1.2 (h _ (ht_val.symm ▸ ha))
    have hGateSet_eq : ∀ e ∈ W,
        gateSet n ((List.range n).map fun i => e.1.any fun a => decide (a % nSlot = i)) =
          (decodeIdxSet n g m ℓ e.1).biUnion fun t => (slotInput t).toFinset := by
      intro e he
      have hlt := (hW.2 e he).2.1
      ext i
      simp only [gateSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Option.mem_toFinset, mem_decodeIdxSet]
      rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range,
        List.any_eq_true]
      simp only [decide_eq_true_eq]
      refine ⟨fun ⟨a, ha, hmod⟩ => ?_,
        fun ⟨t, ht, hopt⟩ => ⟨slotToNat t, ht, ((hSlot_mod t).2 i).2 hopt⟩⟩
      have ht_val := slotToNat_slotEquiv_symm (hlt a ha)
      exact ⟨_, ht_val.symm ▸ ha, ((hSlot_mod _).2 i).1 (ht_val.symm ▸ hmod)⟩
    have hfilt :
        ((W.filter fun e => e.1.all fun a => decide (a % nSlot < n)) : Multiset WGate) =
        (W : Multiset WGate).filter fun e =>
          (e.1.all fun a => decide (a % nSlot < n)) = true := by
      rw [Multiset.filter_coe]; simp only [Bool.decide_eq_true]
    rw [← Multiset.map_coe, ← Multiset.coe_bind, hfilt, Multiset.map_bind, Multiset.bind_filter,
      Multiset.filter_bind, Multiset.map_bind]
    refine Multiset.bind_congr fun e he => ?_
    have he' : e ∈ W := Multiset.mem_coe.1 he
    by_cases hkeep : ∀ t ∈ decodeIdxSet n g m ℓ e.1, (slotInput t).isSome = true
    · rw [ite_eq_left ((hEntry_eq e he').2 hkeep), Multiset.coe_replicate, Multiset.map_replicate,
        Multiset.filter_eq_self.2 (fun _ hs => Multiset.eq_of_mem_replicate hs ▸ hkeep),
        Multiset.map_replicate, Nat.min_eq_left (hU e he'), hGateSet_eq e he']
    · rw [ite_eq_right (fun h => hkeep ((hEntry_eq e he').1 h)),
        Multiset.filter_eq_nil.2 (fun _ hs => Multiset.eq_of_mem_replicate hs ▸ hkeep),
        Multiset.map_zero]

end Equivalence

end Internals

/-! ### 6. Public compiler and Williams's Lemma 4.1 -/

/-- **Executable `ACC⁰ → SYM ∘ AND` compiler** for fixed tower depth `d` and modulus `m`:
computes `(inst, outParam)` representing `ACC0ToSymAnd.compile c.2.program m ℓ d (c.2.outputs 0)`,
where `ℓ = ⌊log₂ (c.1 + c.2.size)⌋ + 1`. -/
def compileSymAndFixed (d m : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    SymAndInstance × SymOutParam :=
  compileWithBudget d m (c, 2 ^ budgetExp d m c)

/-- The compiled `SymAndInstance` preserves the input arity `c.1`. -/
theorem compileSymAndFixed_n (d m : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    (compileSymAndFixed d m c).1.n = c.1 := by
  unfold compileSymAndFixed compileWithBudget restrictAndExpand buildCtx buildCtxWithLog
  rfl

private theorem towerS_lift_bounds_core {n g : ℕ} (P : Program Unbounded.extSignature n g)
    (d : ℕ) {m ℓ : ℕ} (hm : 0 < m) (hN : n + g < 2 ^ ℓ) :
    let B₀ := 3 * ((m + 1) ^ 2 + ℓ + 1)
    (∀ L ∈ (towerS P m ℓ d).map SLayer.lift,
      L.p.Prime ∧ L.p ≤ B₀ ∧ ∀ t, L.q t ∈ lowDegree ℤ (Seed ℓ × Slot n g m) B₀) ∧
    Fintype.card (Seed ℓ × Slot n g m) + 1 ≤ 2 ^ B₀ := by
  set B₀ := 3 * ((m + 1) ^ 2 + ℓ + 1)
  refine ⟨fun L hL => ?_,
    (card_seed_slot_lt (m := m) hN).trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩
  obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.1 hL
  obtain ⟨hp, hpB, hq⟩ := layer_ok P hm (mem_macroS_of_mem_towerS P hL₀)
  have hm1 : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  exact ⟨hp, by change L₀.p ≤ B₀; omega, SLayer.lift_mem_lowDegree L₀ fun r s =>
    lowDegree_mono (by omega) (hq r s)⟩

private theorem seedFin_range_multiset (ℓ : ℕ) :
    (List.range (2 ^ (2 * ℓ + 2)) : Multiset ℕ) =
      (Finset.univ : Finset (Seed ℓ)).val.map fun r =>
        (BinaryField.equivFin (show 2 * ℓ + 2 ≠ 0 by omega) r).val := by
  have hhw : 2 * ℓ + 2 ≠ 0 := by omega
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.2 List.nodup_range)
    ((Finset.nodup _).map fun _ _ h => (BinaryField.equivFin hhw).injective (Fin.ext h))).2
    fun a => by
      simp only [Multiset.mem_coe, List.mem_range, Multiset.mem_map, Finset.mem_val,
        Finset.mem_univ, true_and]
      exact ⟨fun ha => ⟨(BinaryField.equivFin hhw).symm ⟨a, ha⟩, by simp⟩,
        fun ⟨r, hr⟩ => hr ▸ (BinaryField.equivFin hhw r).isLt⟩

private theorem towerS_lift_bounds (d : ℕ) {m : ℕ} (hm : 0 < m)
    (c : Σ n, Circuit Unbounded.extSignature n 1) :
    let ℓ := Nat.log 2 (c.1 + c.2.size) + 1
    let B₀ := 3 * ((m + 1) ^ 2 + ℓ + 1)
    (∀ L ∈ (towerS c.2.program m ℓ d).map SLayer.lift,
      L.p.Prime ∧ L.p ≤ B₀ ∧ ∀ t, L.q t ∈ lowDegree ℤ (Seed ℓ × Slot c.1 c.2.size m) B₀) ∧
    Fintype.card (Seed ℓ × Slot c.1 c.2.size m) + 1 ≤ 2 ^ B₀ ∧
    (top ℓ (Sum.inl (c.2.outputs 0) : Slot c.1 c.2.size m)).fanIn ≤ B₀ ∧
    (top ℓ (Sum.inl (c.2.outputs 0) : Slot c.1 c.2.size m)).size ≤ 2 ^ B₀ := by
  set ℓ := Nat.log 2 (c.1 + c.2.size) + 1
  set B₀ := 3 * ((m + 1) ^ 2 + ℓ + 1)
  have hN : c.1 + c.2.size < 2 ^ ℓ := Nat.lt_pow_succ_log_self one_lt_two _
  obtain ⟨hLs, hT⟩ := towerS_lift_bounds_core c.2.program d hm hN
  refine ⟨hLs, hT, (fanIn_top_le _).trans (by omega), ?_⟩
  rw [size_top, BinaryField.card (by omega)]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Shared collapse-and-restrict specification backing both `compileSymAndFixed_spec` and
`compileMultiSumFixed_spec`. -/
private theorem collapseRun_restrict_spec (d : ℕ) {m n g ℓ U : ℕ} (hm : 0 < m)
    (P : Program Unbounded.extSignature n g) {ctx : CompileCtx} (hctx : CtxValid P m ℓ ctx)
    (W₀ : List WGate) (C₀ : SymAnd (Seed ℓ × Slot n g m)) (hW₀ : WListRep n g m ℓ W₀ C₀)
    (hLs_tower : ∀ L ∈ (towerS P m ℓ d).map SLayer.lift,
      L.p.Prime ∧ L.p ≤ 3 * ((m + 1) ^ 2 + ℓ + 1) ∧
        ∀ t, L.q t ∈ lowDegree ℤ (Seed ℓ × Slot n g m) (3 * ((m + 1) ^ 2 + ℓ + 1)))
    (hT : Fintype.card (Seed ℓ × Slot n g m) + 1 ≤ 2 ^ (3 * ((m + 1) ^ 2 + ℓ + 1)))
    (hf : C₀.fanIn ≤ 3 * ((m + 1) ^ 2 + ℓ + 1)) (hs : C₀.size ≤ 2 ^ (3 * ((m + 1) ^ 2 + ℓ + 1)))
    (hU : 2 ^ ((3 * ((m + 1) ^ 2 + ℓ + 1) + 2) *
      (2 * (3 * ((m + 1) ^ 2 + ℓ + 1))) ^ 5 ^ (d * (m + 2))) ≤ U) :
    let B₀ := 3 * ((m + 1) ^ 2 + ℓ + 1)
    let resExec := collapseRunExec m ctx U (layerSpec d m) B₀ W₀
    let inst := restrictAndExpand ctx U resExec.1
    B₀ ≤ U ∧
    (∀ g' ∈ inst.gates, g'.length = n) ∧
    (inst.gates.map (gateSet n) : Multiset (Finset (Fin n))) =
      ((SymAnd.collapseRun C₀ ((towerS P m ℓ d).map SLayer.lift) B₀).restrict slotInput).gates ∧
    inst.gates.length ≤ 2 ^ (2 * B₀) ^ 5 ^ (d * (m + 2)) ∧
    (∀ g' ∈ inst.gates, #(gateSet n g') ≤ (2 * B₀) ^ 5 ^ (d * (m + 2))) ∧
    (∀ C' z, (SymAnd.collapseRun C' ((towerS P m ℓ d).map SLayer.lift) B₀).out z =
      C'.out (SymOutParam.nestedMod resExec.2 z)) ∧
    resExec.2.length ≤ d * (m + 2) ∧
    ∀ M ∈ resExec.2, M ≤ 2 ^ ((B₀ + 2) * (2 * B₀) ^ 5 ^ (d * (m + 2))) := by
  intro B₀ resExec inst
  have hLs_len : (layerSpec d m).length ≤ d * (m + 2) := by
    rw [length_layerSpec]
    exact Nat.mul_le_mul_left d (by have := length_primes_le m; omega)
  have hPow_len : (2 * B₀) ^ 5 ^ (layerSpec d m).length ≤ (2 * B₀) ^ 5 ^ (d * (m + 2)) :=
    Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) hLs_len)
  have hU_ge : 2 ^ ((B₀ + 2) * (2 * B₀) ^ 5 ^ (layerSpec d m).length) ≤ U :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hPow_len)).trans hU
  have hB₀_U : B₀ ≤ U :=
    (((show B₀ ≤ B₀ + 2 by omega).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero
      (pow_ne_zero _ (by omega))))).trans Nat.lt_two_pow_self.le).trans hU_ge
  have hLs_ok : ∀ layer ∈ layerSpec d m, (layer.getD 2).Prime ∧ layer.getD 2 ≤ B₀ := fun l hl => by
    have h := hLs_tower _ (List.mem_map_of_mem
      (by rw [← layersOfSpec_layerSpec]; exact List.mem_map_of_mem hl))
    cases l <;> exact ⟨h.1, h.2.1⟩
  obtain ⟨hRep, hOut, hLen, hMods, hE⟩ := collapseRunExec_spec hm P hctx
    (layerSpec d m) W₀ C₀ hW₀ le_rfl hLs_ok (by rwa [layersOfSpec_layerSpec]) hT hf hs hU_ge
  rw [layersOfSpec_layerSpec] at hRep hOut
  obtain ⟨_, hinst_len, hinst_gates⟩ := restrictAndExpand_spec hctx.hn hctx.hnSlot resExec.1
    (SymAnd.collapseRun C₀ ((towerS P m ℓ d).map SLayer.lift) B₀) hRep hE
  have hlen_t : ((towerS P m ℓ d).map SLayer.lift).length ≤ d * (m + 2) := by
    rwa [List.length_map, length_towerS, ← length_layerSpec]
  have hPow_t : (2 * B₀) ^ 5 ^ ((towerS P m ℓ d).map SLayer.lift).length ≤
      (2 * B₀) ^ 5 ^ (d * (m + 2)) :=
    Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) hlen_t)
  have hcard : inst.gates.length ≤ 2 ^ (2 * B₀) ^ 5 ^ (d * (m + 2)) := by
    have h1 := congrArg Multiset.card hinst_gates
    simp only [Multiset.coe_card, List.length_map] at h1
    rw [h1]
    exact (SymAnd.size_restrict_le _ _).trans
      ((SymAnd.size_collapseRun_le _ _ hLs_tower hT hf hs).trans
        (Nat.pow_le_pow_right (by decide) hPow_t))
  have hfan : ∀ g' ∈ inst.gates, #(gateSet n g') ≤ (2 * B₀) ^ 5 ^ (d * (m + 2)) := fun g' hg' => by
    have hmem : gateSet n g' ∈
        ((SymAnd.collapseRun C₀ ((towerS P m ℓ d).map SLayer.lift) B₀).restrict slotInput).gates :=
      hinst_gates ▸ Multiset.mem_map_of_mem _ (Multiset.mem_coe.2 hg')
    exact (SymAnd.card_le_fanIn hmem).trans
      ((SymAnd.fanIn_restrict_le _ _).trans
        ((SymAnd.fanIn_collapseRun_le _ _ hLs_tower hT hf hs).trans hPow_t))
  exact ⟨hB₀_U, hinst_len, hinst_gates, hcard, hfan, hOut, hLen.le.trans hLs_len, fun M hM =>
    (hMods M hM).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hPow_len))⟩

/-- Bundled internal specification of `compileSymAndFixed d m c`, backing
`compileSymAndFixed_eq_compile` and `compileSymAndFixed_bounds`. -/
private structure CompileSymAndSpec (d m : ℕ)
    (c : Σ n, Circuit Unbounded.extSignature n 1) : Prop where
  arity_eq : (compileSymAndFixed d m c).1.n = c.1
  gate_length : ∀ g ∈ (compileSymAndFixed d m c).1.gates, g.length = c.1
  toSymAnd_eq :
    (compileSymAndFixed_n d m c ▸
      (compileSymAndFixed d m c).1.toSymAnd (compileSymAndFixed d m c).2.eval) =
    ACC0ToSymAnd.compile c.2.program m (Nat.log 2 (c.1 + c.2.size) + 1) d (c.2.outputs 0)
  gates_length_le :
    (compileSymAndFixed d m c).1.gates.length ≤
      2 ^ (2 * (3 * ((m + 1) ^ 2 + (Nat.log 2 (c.1 + c.2.size) + 1) + 1))) ^ 5 ^ (d * (m + 2))
  thresh_eq : (compileSymAndFixed d m c).2.thresh = 2 ^ (2 * (Nat.log 2 (c.1 + c.2.size) + 1) + 2)
  mods_length_le : (compileSymAndFixed d m c).2.mods.length ≤ d * (m + 2)
  mods_le : ∀ M ∈ (compileSymAndFixed d m c).2.mods,
    M ≤ 2 ^ (((3 * ((m + 1) ^ 2 + (Nat.log 2 (c.1 + c.2.size) + 1) + 1)) + 2) *
      (2 * (3 * ((m + 1) ^ 2 + (Nat.log 2 (c.1 + c.2.size) + 1) + 1))) ^ 5 ^ (d * (m + 2)))

private theorem compileSymAndFixed_spec (d : ℕ) {m : ℕ} (hm : 0 < m)
    (c : Σ n, Circuit Unbounded.extSignature n 1) : CompileSymAndSpec d m c := by
  let ℓ := Nat.log 2 (c.1 + c.2.size) + 1
  let B₀ := 3 * ((m + 1) ^ 2 + ℓ + 1)
  let U := 2 ^ budgetExp d m c
  have hhw : 2 * ℓ + 2 ≠ 0 := by omega
  set ctx := buildCtx m c
  have hctx : CtxValid c.2.program m ℓ ctx := ctxValid_buildCtx m c
  have hout_eq : min (c.2.code.2.getD 0 0) (ctx.n + ctx.g) = (c.2.outputs 0).toNat := by
    rw [hctx.hn, hctx.hg, Circuit.code,
      show (List.ofFn fun j : Fin 1 => (c.2.outputs j).toNat).getD 0 0 =
        (c.2.outputs 0).toNat by simp]
    exact Nat.min_eq_left (Wire.toNat_lt _).le
  set W₀ : List WGate := (List.range ctx.nSeed).map fun r =>
    ([r * ctx.nSlot + min (c.2.code.2.getD 0 0) (ctx.n + ctx.g)], 1)
  have hW₀_rep : WListRep c.1 c.2.size m ℓ W₀
      (top ℓ (Sum.inl (c.2.outputs 0) : Slot c.1 c.2.size m)) := by
    refine ⟨?_, fun e he => ?_⟩
    · rw [decodeWList, top]
      simp only [W₀, hout_eq, hctx.hnSeed, hctx.hnSlot, ← Multiset.map_coe,
        Multiset.bind_map, Multiset.replicate_one, Multiset.bind_singleton]
      rw [seedFin_range_multiset ℓ, Multiset.map_map]
      exact Multiset.map_congr rfl fun r _ => by
        simp only [Function.comp_apply, ← slotToNat_inl]
        exact Finset.decodeFinEquiv_singleton (slotEquiv c.1 c.2.size m ℓ)
          (r, Sum.inl (c.2.outputs 0))
    · simp only [W₀, hout_eq, hctx.hnSeed, hctx.hnSlot, List.mem_map, List.mem_range] at he
      obtain ⟨r, hr, rfl⟩ := he
      refine ⟨List.nodup_singleton _, fun a ha => ?_, Nat.one_pos⟩
      have hslot := slotToNat_inl (m := m) (ℓ := ℓ) ((BinaryField.equivFin hhw).symm ⟨r, hr⟩)
        (c.2.outputs 0)
      simp only [Equiv.apply_symm_apply] at hslot
      exact List.mem_singleton.1 ha ▸ hslot ▸ slotToNat_lt _
  obtain ⟨hLs_tower, hT, hf, hs⟩ := towerS_lift_bounds d hm c
  obtain ⟨hB₀_U, hinst_len, hinst_gates, hcard, -, hOut, hLen, hMods⟩ :=
    collapseRun_restrict_spec d hm c.2.program hctx W₀ _ hW₀_rep hLs_tower hT hf hs
      (U := U) le_rfl
  set resExec := collapseRunExec m ctx U (layerSpec d m) B₀ W₀
  have hcompile_eq : compileSymAndFixed d m c =
      (restrictAndExpand ctx U resExec.1, ⟨2 ^ (2 * ℓ + 2), resExec.2⟩) := by
    dsimp only [compileSymAndFixed, compileWithBudget, resExec, W₀, U, ctx]
    rw [hctx.hn, hctx.hg, hctx.hw, Nat.min_eq_left hB₀_U]
  have hcast : ∀ (inst : SymAndInstance) (out : ℕ → Bool) (hn : inst.n = c.1),
      (hn ▸ inst.toSymAnd out : SymAnd (Fin c.1)) =
        { out := out, gates := inst.gates.map (gateSet c.1) } := by
    rintro ⟨n', gates'⟩ out hn
    dsimp only at hn ⊢
    subst hn
    rfl
  refine ⟨rfl, by rw [hcompile_eq]; exact hinst_len, ?_, by rw [hcompile_eq]; exact hcard,
    congrArg (fun p => p.2.thresh) hcompile_eq,
    (congrArg (fun p => p.2.mods) hcompile_eq) ▸ hLen, fun M hM => ?_⟩
  · rw [hcast (compileSymAndFixed d m c).1 (compileSymAndFixed d m c).2.eval
      (compileSymAndFixed_n d m c), hcompile_eq]
    have hg_eq : ((restrictAndExpand ctx U resExec.1).gates.map (gateSet c.1) : Multiset _) =
        (ACC0ToSymAnd.compile c.2.program m ℓ d (c.2.outputs 0)).gates := hinst_gates
    have ho_eq : (SymOutParam.mk (2 ^ (2 * ℓ + 2)) resExec.2).eval =
        (ACC0ToSymAnd.compile c.2.program m ℓ d (c.2.outputs 0)).out := funext fun z => by
      rw [ACC0ToSymAnd.compile, SymAnd.restrict, hOut _ z]
      simp only [top, SymOutParam.eval, Seed, BinaryField.card hhw]
    cases hC : ACC0ToSymAnd.compile c.2.program m ℓ d (c.2.outputs 0)
    rw [hC] at hg_eq ho_eq
    exact congrArg₂ SymAnd.mk hg_eq ho_eq
  · rw [hcompile_eq] at hM
    exact hMods M hM

/-- **Exact agreement with `ACC0ToSymAnd.compile`**: for `m > 0`, `compileSymAndFixed d m c`
produces the exact `SYM ∘ AND` circuit `ACC0ToSymAnd.compile c.2.program m ℓ d (c.2.outputs 0)`. -/
theorem compileSymAndFixed_eq_compile (d : ℕ) {m : ℕ} (hm : 0 < m)
    (c : Σ n, Circuit Unbounded.extSignature n 1) :
    (compileSymAndFixed_n d m c ▸
      (compileSymAndFixed d m c).1.toSymAnd (compileSymAndFixed d m c).2.eval) =
      ACC0ToSymAnd.compile c.2.program m (Nat.log 2 (c.1 + c.2.size) + 1) d (c.2.outputs 0) :=
  (compileSymAndFixed_spec d hm c).toSymAnd_eq

/-- **Correctness of `compileSymAndFixed`**: for `m > 0` and any circuit `c` of depth at most `d`,
the compiled `SYM ∘ AND` circuit computes `c.2.eval (Unbounded.extInterpretation (modGate m)) · 0`.
-/
theorem eval_compileSymAndFixed (d : ℕ) {m : ℕ} (hm : 0 < m)
    (c : Σ n, Circuit Unbounded.extSignature n 1) (hd : c.2.depth ≤ d) :
    (compileSymAndFixed_n d m c ▸
      (compileSymAndFixed d m c).1.toSymAnd (compileSymAndFixed d m c).2.eval).eval =
      fun x => c.2.eval (Unbounded.extInterpretation (modGate m)) x 0 := by
  rw [compileSymAndFixed_eq_compile d hm c]
  let ℓ := Nat.log 2 (c.1 + c.2.size) + 1
  have hN : c.1 + c.2.size < 2 ^ ℓ := Nat.lt_pow_succ_log_self one_lt_two _
  obtain ⟨hLs, hT, hf, hs⟩ := towerS_lift_bounds d hm c
  funext x
  rw [ACC0ToSymAnd.compile, SymAnd.eval_restrict, SymAnd.eval_collapseRun _ _ hLs hT hf hs,
    eval_top]
  refine decide_majority (fun r => Good c.2.program m x r) _ _ (fun r hr => ?_) ?_
  · rw [SLayer.run_lift]
    simp only [slotInput_elim]
    exact wiresOK_run_towerS c.2.program hm x hr d _ ((c.2.outputDepths_le_depth 0).trans hd)
  · have h1 := card_not_good_le (ℓ := ℓ) c.2.program m x
    have h2 := four_mul_lt_card_seed (ℓ := ℓ) (g := c.2.size) hN
    have h3 : c.2.size * (2 * (c.1 + c.2.size)) = 2 * (c.2.size * (c.1 + c.2.size)) := by ring
    dsimp only [ℓ] at h1 h2
    omega

/-- Explicit shape and size bounds on the output of `compileSymAndFixed d m c`. -/
theorem compileSymAndFixed_bounds (d : ℕ) {m : ℕ} (hm : 0 < m)
    (c : Σ n, Circuit Unbounded.extSignature n 1) :
    let ℓ := Nat.log 2 (c.1 + c.2.size) + 1
    let B₀ := 3 * ((m + 1) ^ 2 + ℓ + 1)
    let res := compileSymAndFixed d m c
    res.1.n = c.1 ∧
    (∀ g ∈ res.1.gates, g.length = c.1) ∧
    res.1.gates.length ≤ 2 ^ (2 * B₀) ^ 5 ^ (d * (m + 2)) ∧
    res.2.thresh = 2 ^ (2 * ℓ + 2) ∧
    res.2.mods.length ≤ d * (m + 2) ∧
    ∀ M ∈ res.2.mods, M ≤ 2 ^ ((B₀ + 2) * (2 * B₀) ^ 5 ^ (d * (m + 2))) := by
  have h := compileSymAndFixed_spec d hm c
  exact ⟨h.arity_eq, h.gate_length, h.gates_length_le, h.thresh_eq, h.mods_length_le, h.mods_le⟩

/-- Shared `ComputableInOWithOutput` envelope for budget-padded Beigel–Tarui compilers
(`compileSymAndFixed` and `compileMultiSumFixed`). -/
private theorem computableInO_compileFixed_core {α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {compileWithBudgetFn : α × ℕ → β} {budgetFn Lfn : α → ℕ} {K A : ℕ}
    (hbud : ComputableInPolyTime budgetFn encIn encNat)
    (hcomp : ComputableInPolyTime compileWithBudgetFn (encProd encIn encUnary) encOut)
    (hbud_ge : ∀ c, 4 ≤ budgetFn c)
    (hbud_le : ∀ c, budgetFn c ≤ A * (Lfn c) ^ (K + 1)) :
    ∃ C, ComputableInOWithOutput (fun c => compileWithBudgetFn (c, 2 ^ budgetFn c)) encIn encOut
      (fun c => ((encIn c).length + 1) ^ C * 2 ^ (C * (Lfn c) ^ (K + 1)))
      (fun c => ((encIn c).length + 1) ^ C * 2 ^ (C * (Lfn c) ^ (K + 1))) := by
  obtain ⟨db, _, hbudDeg⟩ := hbud.exists_degree
  obtain ⟨dc, _, hcompDeg⟩ := hcomp.exists_degree
  have hfull :
    ComputableInOWithOutput (fun c => compileWithBudgetFn (c, 2 ^ budgetFn c)) encIn encOut _ _ :=
    (hcompDeg.inO.comp ((ComputableInOWithOutput.id' (encMid := encIn)).prod
      (computableInO_pow2_unary.comp hbudDeg.inO))).of_enc_eq fun _ => rfl
  let C := max db 1 + (dc + 4) * A + dc
  have hdom : ∀ (c : α) (pad : ℕ),
      pad ≤ (budgetFn c + 1) * (2 ^ budgetFn c + (budgetFn c + 1) ^ 2) →
      (encIn c).length + (((encIn c).length + 1) ^ db + pad) +
        ((encProd encIn encUnary (c, 2 ^ budgetFn c)).length + 1) ^ dc ≤
      (4 ^ dc + 3) *
        (((encIn c).length + 1) ^ C * 2 ^ (C * (Lfn c) ^ (K + 1)) + 1) := fun c pad hpad_le => by
    set E := (encIn c).length + 1
    set b := budgetFn c
    set L := Lfn c
    set target := E ^ C * 2 ^ (C * L ^ (K + 1))
    have hE1 : 1 ≤ E := Nat.succ_pos _
    have h2kb : ∀ k ≤ dc + 4, 2 ^ (k * b) ≤ 2 ^ (C * L ^ (K + 1)) := fun k hk =>
      Nat.pow_le_pow_right (by decide) <|
        calc k * b ≤ k * (A * L ^ (K + 1)) := Nat.mul_le_mul_left k (hbud_le c)
          _ = (k * A) * L ^ (K + 1) := by ring
          _ ≤ C * L ^ (K + 1) :=
              Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right A hk).trans (by dsimp only [C]; omega))
    have hE_pow : ∀ k ≤ C, E ^ k ≤ target := fun k hk =>
      (Nat.pow_le_pow_right hE1 hk).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    have hpair_len : (encProd encIn encUnary (c, 2 ^ b)).length + 1 ≤ 4 * (E * 2 ^ b) := by
      rw [length_encProd, encUnary_apply, List.length_replicate]
      have h1 : E ≤ E * 2 ^ b := Nat.le_mul_of_pos_right E (Nat.two_pow_pos b)
      have h2 : 2 ^ b ≤ E * 2 ^ b := Nat.le_mul_of_pos_left (2 ^ b) hE1
      dsimp only [E] at h1 h2 ⊢; omega
    have hpair_pow : ((encProd encIn encUnary (c, 2 ^ b)).length + 1) ^ dc ≤ 4 ^ dc * target :=
      calc _ ≤ (4 * (E * 2 ^ b)) ^ dc := Nat.pow_le_pow_left hpair_len dc
        _ = 4 ^ dc * (E ^ dc * 2 ^ (dc * b)) := by
              rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, mul_comm b dc]
        _ ≤ 4 ^ dc * target := Nat.mul_le_mul_left _ (Nat.mul_le_mul
              (Nat.pow_le_pow_right hE1 (by dsimp only [C]; omega)) (h2kb dc (by omega)))
    have hb4 : 4 ≤ b := hbud_ge c
    have hb_pow : (b + 1) * (2 ^ b + (b + 1) ^ 2) ≤ target := by
      have hb2 : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
      calc (b + 1) * (2 ^ b + (b + 1) ^ 2) ≤ 2 ^ b * (2 ^ b + (2 ^ b) ^ 2) := by gcongr
        _ ≤ 2 ^ b * ((2 ^ b) ^ 2 + (2 ^ b) ^ 2) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_self_pow two_ne_zero _) _)
        _ = 2 ^ (3 * b + 1) := by ring
        _ ≤ 2 ^ (4 * b) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ target := (h2kb 4 (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hE1))
    have hE_t : (encIn c).length ≤ target :=
      (Nat.le_succ _).trans (by simpa only [pow_one] using hE_pow 1 (by dsimp only [C]; omega))
    have hEdb : E ^ db ≤ target := hE_pow db (by dsimp only [C]; omega)
    have hpad_t : pad ≤ target := hpad_le.trans hb_pow
    calc (encIn c).length + (E ^ db + pad) +
          ((encProd encIn encUnary (c, 2 ^ b)).length + 1) ^ dc
        ≤ target + (target + target) + 4 ^ dc * target := by omega
      _ = (4 ^ dc + 3) * target := by ring
      _ ≤ (4 ^ dc + 3) * (target + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  exact ⟨C, hfull.mono (4 ^ dc + 3) (fun c => hdom c _ le_rfl) fun c => hdom c _ <|
    (Nat.add_le_add_left ((Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _)) _).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩

/-- **Williams's Lemma 4.1 on multi-tape Turing machines** ([Williams2014], Lemma 4.1, author full
version of 31 July 2012, Section 4, p. 14 and Appendix A): for every fixed depth bound `d` and
modulus `m`, `compileSymAndFixed d m` computes an encoding of the equivalent `SYM ∘ AND`
circuit and its symmetric output gate parameters in time and space
`O((|enc c| + 1) ^ C * 2 ^ (C * (⌊log₂ (c.1 + c.2.size)⌋ + 2) ^ (5 ^ (d * (m + 2)) + 1)))`. -/
theorem computableInO_compileSymAndFixed (d m : ℕ) :
    ∃ C, ComputableInOWithOutput (compileSymAndFixed d m) (Unbounded.encExtCircuit 1)
      (encProd encSymAndInstance encSymOutParam)
      (fun c => ((Unbounded.encExtCircuit 1 c).length + 1) ^ C *
        2 ^ (C * (Nat.log 2 (c.1 + c.2.size) + 2) ^ (5 ^ (d * (m + 2)) + 1)))
      (fun c => ((Unbounded.encExtCircuit 1 c).length + 1) ^ C *
        2 ^ (C * (Nat.log 2 (c.1 + c.2.size) + 2) ^ (5 ^ (d * (m + 2)) + 1))) :=
  computableInO_compileFixed_core (K := 5 ^ (d * (m + 2)))
    (A := (6 * ((m + 1) ^ 2 + 2)) ^ (5 ^ (d * (m + 2)) + 1))
    (computableInPolyTime_budgetExp d m) (computableInPolyTime_compileWithBudget d m)
    (fun c => (show 4 ≤ 3 * ((m + 1) ^ 2 + (Nat.log 2 (c.1 + c.2.size) + 1) + 1) + 2 by omega).trans
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))))
    fun c => by
      set K := 5 ^ (d * (m + 2))
      set A₀ := 6 * ((m + 1) ^ 2 + 2)
      set L := Nat.log 2 (c.1 + c.2.size) + 2
      set B₀ := 3 * ((m + 1) ^ 2 + (Nat.log 2 (c.1 + c.2.size) + 1) + 1)
      have h2B0 : 2 * B₀ ≤ A₀ * L := by
        have hmul : A₀ * L = 6 * (m + 1) ^ 2 * L + 12 * L := by dsimp only [A₀]; ring
        have h1 : 6 * (m + 1) ^ 2 ≤ 6 * (m + 1) ^ 2 * L :=
          Nat.le_mul_of_pos_right _ (by dsimp only [L]; omega)
        dsimp only [B₀]; dsimp only [L] at hmul h1 ⊢; omega
      calc budgetExp d m c = (B₀ + 2) * (2 * B₀) ^ K := rfl
        _ ≤ (A₀ * L) * (A₀ * L) ^ K :=
              Nat.mul_le_mul ((show B₀ + 2 ≤ 2 * B₀ by dsimp only [B₀]; omega).trans h2B0)
                (Nat.pow_le_pow_left h2B0 K)
        _ = A₀ ^ (K + 1) * L ^ (K + 1) := by rw [← pow_succ', Nat.mul_pow]

/-- **Executable compiler matching `Circuit.toSymAnd`** for all circuits of depth at most `d`:
runs `compileSymAndFixed (min c.2.depth d) m c`. -/
def compileToSymAnd (d m : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    SymAndInstance × SymOutParam :=
  compileSymAndFixed (min c.2.depth d) m c

/-- `compileToSymAnd` preserves the input arity `c.1`. -/
theorem compileToSymAnd_n (d m : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    (compileToSymAnd d m c).1.n = c.1 :=
  compileSymAndFixed_n (min c.2.depth d) m c

/-- For `m > 0` and `c.2.depth ≤ d`, `compileToSymAnd d m c` equals `c.2.toSymAnd m` identically. -/
theorem compileToSymAnd_eq_toSymAnd (d : ℕ) {m : ℕ} (hm : 0 < m)
    (c : Σ n, Circuit Unbounded.extSignature n 1) (hd : c.2.depth ≤ d) :
    (compileToSymAnd_n d m c ▸
      (compileToSymAnd d m c).1.toSymAnd (compileToSymAnd d m c).2.eval) = c.2.toSymAnd m := by
  have hmin : min c.2.depth d = c.2.depth := Nat.min_eq_left hd
  have haux : ∀ d' (hd' : d' = c.2.depth),
      (compileSymAndFixed_n d' m c ▸
        (compileSymAndFixed d' m c).1.toSymAnd (compileSymAndFixed d' m c).2.eval) =
        c.2.toSymAnd m := by
    rintro _ rfl
    exact compileSymAndFixed_eq_compile c.2.depth hm c
  exact haux (min c.2.depth d) hmin

/-- **Williams's Lemma 4.1 for `Circuit.toSymAnd` on multi-tape Turing machines** ([Williams2014],
Lemma 4.1): for every fixed depth bound `d` and modulus `m`, `compileToSymAnd d m` computes an
encoding of `c.2.toSymAnd m` (for all `c` with `c.2.depth ≤ d`) in time and space
`O((|enc c| + 1) ^ C * 2 ^ (C * (⌊log₂ (c.1 + c.2.size)⌋ + 2) ^ (5 ^ (d * (m + 2)) + 1)))`. -/
theorem computableInO_compileToSymAnd (d m : ℕ) :
    ∃ C, ComputableInOWithOutput (compileToSymAnd d m) (Unbounded.encExtCircuit 1)
      (encProd encSymAndInstance encSymOutParam)
      (fun c => ((Unbounded.encExtCircuit 1 c).length + 1) ^ C *
        2 ^ (C * (Nat.log 2 (c.1 + c.2.size) + 2) ^ (5 ^ (d * (m + 2)) + 1)))
      (fun c => ((Unbounded.encExtCircuit 1 c).length + 1) ^ C *
        2 ^ (C * (Nat.log 2 (c.1 + c.2.size) + 2) ^ (5 ^ (d * (m + 2)) + 1))) := by
  induction d with
  | zero =>
    obtain ⟨C, hC⟩ := computableInO_compileSymAndFixed 0 m
    exact ⟨C, hC.of_enc_eq fun c => by simp [compileToSymAnd]⟩
  | succ d ih =>
    obtain ⟨C₁, h₁⟩ := ih
    obtain ⟨C₂, h₂⟩ := computableInO_compileSymAndFixed (d + 1) m
    obtain ⟨dc, _, hcondDeg⟩ :=
      (ComputableInPolyTime.unary_le'
        (Circuit.computableInPolyTime_circuitDepth (σ := Unbounded.extSignature)
          Unbounded.encExtOp 1)
        (ComputableInPolyTime.const d)).exists_degree
    have hite := hcondDeg.inO.ite h₁ h₂
    have heq : (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
        if decide (c.2.depth ≤ d) then compileToSymAnd d m c else compileSymAndFixed (d + 1) m c) =
        compileToSymAnd (d + 1) m := funext fun c => by
      simp only [compileToSymAnd]
      by_cases hd : c.2.depth ≤ d
      · simp only [hd, decide_true, ↓reduceIte, Nat.min_eq_left hd,
          Nat.min_eq_left (hd.trans (Nat.le_succ d))]
      · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte,
          Nat.min_eq_right (show d + 1 ≤ c.2.depth by omega)]
    rw [heq] at hite
    let C := max (max C₁ C₂) dc
    have hbound : ∀ c : Σ n, Circuit Unbounded.extSignature n 1,
        let E := (Unbounded.encExtCircuit 1 c).length + 1
        let L := Nat.log 2 (c.1 + c.2.size) + 2
        E ^ dc + (if decide (c.2.depth ≤ d) = true then
            E ^ C₁ * 2 ^ (C₁ * L ^ (5 ^ (d * (m + 2)) + 1))
          else E ^ C₂ * 2 ^ (C₂ * L ^ (5 ^ ((d + 1) * (m + 2)) + 1))) ≤
        4 * (E ^ C * 2 ^ (C * L ^ (5 ^ ((d + 1) * (m + 2)) + 1)) + 1) := fun c => by
      set E := (Unbounded.encExtCircuit 1 c).length + 1
      set L := Nat.log 2 (c.1 + c.2.size) + 2
      have hE1 : 1 ≤ E := Nat.succ_pos _
      have hL_le : L ^ (5 ^ (d * (m + 2)) + 1) ≤ L ^ (5 ^ ((d + 1) * (m + 2)) + 1) :=
        Nat.pow_le_pow_right (by dsimp only [L]; omega) (Nat.add_le_add_right
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ d))) 1)
      have hTarget_dc : E ^ dc ≤ E ^ C * 2 ^ (C * L ^ (5 ^ ((d + 1) * (m + 2)) + 1)) :=
        (Nat.pow_le_pow_right hE1 (le_max_right _ _)).trans
          (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      have hmono : ∀ C' k', C' ≤ C → k' ≤ L ^ (5 ^ ((d + 1) * (m + 2)) + 1) →
          E ^ C' * 2 ^ (C' * k') ≤ E ^ C * 2 ^ (C * L ^ (5 ^ ((d + 1) * (m + 2)) + 1)) :=
        fun C' k' hC' hk' => Nat.mul_le_mul (Nat.pow_le_pow_right hE1 hC')
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hC' hk'))
      have hTarget_1 := hmono C₁ _ ((le_max_left _ _).trans (le_max_left _ _)) hL_le
      have hTarget_2 := hmono C₂ _ ((le_max_right _ _).trans (le_max_left _ _)) le_rfl
      split_ifs <;> omega
    exact ⟨C, hite.mono 4 hbound hbound⟩

/-! ### 7. Multi-output seed-averaged Beigel–Tarui sum compiler (`compileMultiSumFixed`) -/

section MultiSum

attribute [local irreducible] encCompileCtx

private noncomputable def topMulti (ℓ : ℕ) {n g m M : ℕ} (outs : Fin M → Wire n g) :
    SymAnd (Seed ℓ × Slot n g m) where
  gates := (Finset.univ : Finset (Seed ℓ)).val.bind fun r =>
    (Finset.univ : Finset (Fin M)).val.map fun j => {(r, (Sum.inl (outs j) : Slot n g m))}
  out _ := false

private theorem size_topMulti (ℓ : ℕ) {n g m M : ℕ} (outs : Fin M → Wire n g) :
    (topMulti (m := m) ℓ outs).size = Fintype.card (Seed ℓ) * M := by
  rw [SymAnd.size, topMulti, Multiset.card_bind]
  simp only [Function.comp_def, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_fin, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul]

private theorem fanIn_topMulti_le (ℓ : ℕ) {n g m M : ℕ} (outs : Fin M → Wire n g) :
    (topMulti (m := m) ℓ outs).fanIn ≤ 1 := by
  rw [SymAnd.fanIn_le_iff]
  intro S hS
  simp only [topMulti, Multiset.mem_bind, Multiset.mem_map] at hS
  obtain ⟨_, _, _, _, rfl⟩ := hS
  simp

private theorem count_topMulti (ℓ : ℕ) {n g m M : ℕ} (outs : Fin M → Wire n g)
    (v : Seed ℓ × Slot n g m → Bool) :
    (topMulti (m := m) ℓ outs).count v =
      ∑ r : Seed ℓ, ∑ j : Fin M, (v (r, Sum.inl (outs j))).toNat := by
  rw [SymAnd.count, topMulti, Multiset.countP_eq_card_filter, Multiset.filter_bind,
    Multiset.card_bind]
  change ∑ r : Seed ℓ, Multiset.card (Multiset.filter (fun S => ∀ i ∈ S, v i = true)
    ((Finset.univ : Finset (Fin M)).val.map fun j =>
      {(r, (Sum.inl (outs j) : Slot n g m))})) = _
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val,
    Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, Finset.mem_singleton, forall_eq]
  cases v (r, Sum.inl (outs j)) <;> rfl

private theorem count_restrict {T ι : Type*} [DecidableEq ι] (C : SymAnd T)
    (ρ : T → Option ι) (x : ι → Bool) :
    (C.restrict ρ).count x = C.count fun t => (ρ t).elim false x := by
  let C' : SymAnd T := ⟨C.gates, fun z => decide (z = C.count fun t => (ρ t).elim false x)⟩
  have h := SymAnd.eval_restrict C' ρ x
  exact of_decide_eq_true (by simpa only [C', SymAnd.eval, SymAnd.restrict, SymAnd.count,
    decide_true] using h)

private theorem collapseRun_gates_congr {T : Type*} [Fintype T] [DecidableEq T]
    (Ls : List (ModPolyLayer T)) (B : ℕ) {A₁ A₂ : SymAnd T} (h : A₁.gates = A₂.gates) :
    (SymAnd.collapseRun A₁ Ls B).gates = (SymAnd.collapseRun A₂ Ls B).gates := by
  induction Ls generalizing B A₁ A₂ with
  | nil => exact h
  | cons L rest ih =>
    refine ih (5 * B ^ 5) ?_
    have hfan : A₁.fanIn = A₂.fanIn := by simp only [SymAnd.fanIn, h]
    have hamp : SymAnd.amplifiedCount A₁ L (B + 1) = SymAnd.amplifiedCount A₂ L (B + 1) :=
      funext fun _ => by simp only [SymAnd.amplifiedCount, h]
    simp only [SymAnd.collapseStep, SymAnd.ofLowDegree, hfan, hamp]

private theorem nestedMod_count_collapseRun {T : Type*} [Fintype T] [DecidableEq T]
    (C : SymAnd T) (Ls : List (ModPolyLayer T)) {B : ℕ} (mods : List ℕ)
    (hOut : ∀ (C' : SymAnd T) z,
      (SymAnd.collapseRun C' Ls B).out z = C'.out (SymOutParam.nestedMod mods z))
    (hLs : ∀ L ∈ Ls, L.p.Prime ∧ L.p ≤ B ∧ ∀ t, L.q t ∈ lowDegree ℤ T B)
    (hT : Fintype.card T + 1 ≤ 2 ^ B) (hf : C.fanIn ≤ B) (hs : C.size ≤ 2 ^ B)
    (v : T → Bool) :
    SymOutParam.nestedMod mods ((SymAnd.collapseRun C Ls B).count v) =
      C.count (ModPolyLayer.run Ls v) := by
  let C' : SymAnd T := ⟨C.gates, fun z => decide (z = C.count (ModPolyLayer.run Ls v))⟩
  have hev := SymAnd.eval_collapseRun C' Ls hLs hT hf hs v
  have hcount_eq : (SymAnd.collapseRun C' Ls B).count v = (SymAnd.collapseRun C Ls B).count v := by
    rw [SymAnd.count, SymAnd.count, collapseRun_gates_congr Ls B (A₁ := C') (A₂ := C) rfl]
  rw [SymAnd.eval, hOut C', hcount_eq] at hev
  exact of_decide_eq_true (by simpa only [C', SymAnd.eval, SymAnd.count, decide_true] using hev)

private theorem decodeCount_seedAvg_eq {F : Type*} [Fintype F] {w M W : ℕ}
    (hw : 1 ≤ w) (hcard : Fintype.card F = 2 ^ w)
    (G : F → Prop) [DecidablePred G] (f : F → ℕ)
    (hG : ∀ r, G r → f r = W) (hbound : ∀ r, f r ≤ M) (hWM : W ≤ M)
    (hbad : #{r : F | ¬ G r} * M < 2 ^ (w - 1)) :
    ((∑ r : F, f r) + 2 ^ (w - 1)) / 2 ^ w = W := by
  have h2w : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hw]
  have hsplit_card : #{r : F | G r} + #{r : F | ¬ G r} = 2 ^ w :=
    hcard ▸ card_univ (α := F) ▸ card_filter_add_card_filter_not G
  have hsplit_sum := (Finset.sum_filter_add_sum_filter_not univ G f).symm
  have hgood_sum : (∑ r ∈ univ.filter G, f r) = #{r : F | G r} * W := by
    rw [Finset.sum_congr rfl fun r hr => hG r (Finset.mem_filter.1 hr).2, Finset.sum_const,
      smul_eq_mul]
  have hbad_sum : (∑ r ∈ univ.filter fun r => ¬ G r, f r) ≤ #{r : F | ¬ G r} * M :=
    (Finset.sum_le_sum fun r _ => hbound r).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  have hbadW : #{r : F | ¬ G r} * W ≤ #{r : F | ¬ G r} * M := Nat.mul_le_mul_left _ hWM
  have hgood_le : #{r : F | G r} * W ≤ 2 ^ w * W := Nat.mul_le_mul_right W (by omega)
  refine Nat.div_eq_of_lt_le ?_ ?_
  · rw [mul_comm, hsplit_sum, hgood_sum, ← hsplit_card, Nat.add_mul]
    omega
  · rw [hsplit_sum, hgood_sum, Nat.succ_mul, mul_comm W]
    omega

private def multiSeedLog (c : MultiOutACC0) : ℕ :=
  Nat.log 2 (c.numInputs + c.circuit.size) + Nat.log 2 (c.numOutputs + 1) + 3

private theorem two_pow_multiW_le (nWire M : ℕ) :
    2 ^ (2 * (Nat.log 2 nWire + Nat.log 2 (M + 1) + 3) + 2) ≤
      256 * (nWire + 1) ^ 2 * (M + 1) ^ 2 ∧
    2 ^ (2 * (Nat.log 2 nWire + Nat.log 2 (M + 1) + 3) + 2 + 1) ≤
      512 * (nWire + 1) ^ 2 * (M + 1) ^ 2 := by
  have h1 : 2 ^ (2 * (Nat.log 2 nWire + Nat.log 2 (M + 1) + 3) + 2) ≤
      256 * (nWire + 1) ^ 2 * (M + 1) ^ 2 := by
    have hsq := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero M)) 2
    calc 2 ^ (2 * (Nat.log 2 nWire + Nat.log 2 (M + 1) + 3) + 2)
        = 16 * 2 ^ (2 * (Nat.log 2 nWire + 1) + 2) * (2 ^ Nat.log 2 (M + 1)) ^ 2 := by ring
      _ ≤ 16 * (16 * (nWire + 1) ^ 2) * (M + 1) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 16 (two_pow_w_le nWire).1) hsq
      _ = 256 * (nWire + 1) ^ 2 * (M + 1) ^ 2 := by ring
  exact ⟨h1, by rw [pow_succ']; exact (Nat.mul_le_mul_left 2 h1).trans_eq (by ring)⟩

private def buildMultiCtx (m : ℕ) (c : MultiOutACC0) : CompileCtx :=
  let nWire := c.numInputs + c.circuit.code.1.length
  buildCtxWithLog m c.numInputs c.circuit.code.1
    (Nat.log 2 nWire + Nat.log 2 (c.numOutputs + 1) + 3)
    (256 * (nWire + 1) ^ 2 * (c.numOutputs + 1) ^ 2)

private theorem computableInPolyTime_multiView :
    ComputableInPolyTime
      (fun c : MultiOutACC0 => (c.numInputs, (c.numOutputs, c.circuit.code)))
      encMultiOutACC0
      (encProd encUnary (encProd encUnary (Circuit.encCode Unbounded.encExtOp))) :=
  ComputableInPolyTime.of_enc_eq (f := id) (encMid := encMultiOutACC0)
    (ComputableInPolyTime.id' (encIn := encMultiOutACC0)) fun _ => rfl

private theorem computableInPolyTime_multiNumInputs :
    ComputableInPolyTime (fun c : MultiOutACC0 => c.numInputs) encMultiOutACC0 encUnary :=
  (ComputableInPolyTime.fst encUnary _).comp computableInPolyTime_multiView

private theorem computableInPolyTime_multiNumOutputs :
    ComputableInPolyTime (fun c : MultiOutACC0 => c.numOutputs) encMultiOutACC0 encUnary :=
  computableInPolyTime_multiView.snd'.fst'

private theorem computableInPolyTime_multiCode :
    ComputableInPolyTime (fun c : MultiOutACC0 => c.circuit.code) encMultiOutACC0
      (Circuit.encCode Unbounded.encExtOp) :=
  computableInPolyTime_multiView.snd'.snd'

private theorem computableInPolyTime_multiGates :
    ComputableInPolyTime (fun c : MultiOutACC0 => c.circuit.code.1) encMultiOutACC0
      (encList (Circuit.encGate Unbounded.encExtOp)) :=
  (ComputableInPolyTime.fst _ _).comp computableInPolyTime_multiCode

private theorem computableInPolyTime_multiOutputs :
    ComputableInPolyTime (fun c : MultiOutACC0 => c.circuit.code.2) encMultiOutACC0
      (encList encNat) :=
  (ComputableInPolyTime.snd _ _).comp computableInPolyTime_multiCode

private theorem computableInPolyTime_buildMultiCtx (m : ℕ) :
    ComputableInPolyTime (buildMultiCtx m) encMultiOutACC0 encCompileCtx := by
  unfold buildMultiCtx
  have hn := computableInPolyTime_multiNumInputs
  have hM := computableInPolyTime_multiNumOutputs
  have hgates := computableInPolyTime_multiGates
  have hg : ComputableInPolyTime (fun c : MultiOutACC0 => c.circuit.code.1.length)
      encMultiOutACC0 encUnary :=
    (ComputableInPolyTime.length_list (Circuit.encGate Unbounded.encExtOp)).comp hgates
  have hnWire : ComputableInPolyTime (fun c : MultiOutACC0 => c.numInputs + c.circuit.code.1.length)
      encMultiOutACC0 encUnary :=
    ComputableInPolyTime.unary_add' hn hg
  exact computableInPolyTime_buildCtxWithLog m hn hgates (by polytime) (by polytime)

private def multiInitW0 (nSeed nSlot : ℕ) (outs : List ℕ) : List WGate :=
  (List.range nSeed).flatMap fun r => outs.map fun o => ([r * nSlot + o], 1)

private theorem computableInPolyTime_multiInitW0 {α : Type} {encIn : α ↪ List Bool}
    {fnSeed fnSlot : α → ℕ} {fouts : α → List ℕ}
    (hnSeed : ComputableInPolyTime fnSeed encIn encUnary)
    (hnSlot : ComputableInPolyTime fnSlot encIn encUnary)
    (houts : ComputableInPolyTime fouts encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => multiInitW0 (fnSeed a) (fnSlot a) (fouts a)) encIn encWList := by
  polytime [multiInitW0]

private def compileMultiWithBudget (d m : ℕ) (p : MultiOutACC0 × ℕ) :
    SymAndInstance × SymCountParam :=
  let c := p.1
  let U := p.2
  let ctx := buildMultiCtx m c
  let ℓ := Nat.log 2 (ctx.n + ctx.g) + Nat.log 2 (c.numOutputs + 1) + 3
  let B₀ := min (3 * ((m + 1) ^ 2 + ℓ + 1)) U
  let outsU := c.circuit.code.2.map fun o => min o (ctx.n + ctx.g)
  let W₀ : List WGate := multiInitW0 ctx.nSeed ctx.nSlot outsU
  let res := collapseRunExec m ctx U (layerSpec d m) B₀ W₀
  (restrictAndExpand ctx U res.1, ⟨ctx.w, res.2⟩)

private theorem computableInPolyTime_compileMultiWithBudget (d m : ℕ) :
    ComputableInPolyTime (compileMultiWithBudget d m)
      (encProd encMultiOutACC0 encUnary) (encProd encSymAndInstance encSymCountParam) := by
  let encP := encProd encMultiOutACC0 encUnary
  unfold compileMultiWithBudget
  have hc := ComputableInPolyTime.fst encMultiOutACC0 encUnary
  have hU := ComputableInPolyTime.snd encMultiOutACC0 encUnary
  have hctx : ComputableInPolyTime (fun p : MultiOutACC0 × ℕ => buildMultiCtx m p.1)
      encP encCompileCtx := (computableInPolyTime_buildMultiCtx m).comp hc
  have hM := computableInPolyTime_multiNumOutputs.comp hc
  have houts := computableInPolyTime_multiOutputs.comp hc
  have hnWire : ComputableInPolyTime
      (fun p : MultiOutACC0 × ℕ => (buildMultiCtx m p.1).n + (buildMultiCtx m p.1).g)
      encP encUnary :=
    ComputableInPolyTime.unary_add' (encCompileCtx_n_polyTime hctx) (encCompileCtx_g_polyTime hctx)
  have hB₀ : ComputableInPolyTime
      (fun p : MultiOutACC0 × ℕ =>
        min (3 * ((m + 1) ^ 2 +
          (Nat.log 2 ((buildMultiCtx m p.1).n + (buildMultiCtx m p.1).g) +
            Nat.log 2 (p.1.numOutputs + 1) + 3) + 1)) p.2)
      encP encUnary :=
    ComputableInPolyTime.unary_min' (by polytime) hU
  have houtsU : ComputableInPolyTime
      (fun p : MultiOutACC0 × ℕ =>
        p.1.circuit.code.2.map fun o => min o ((buildMultiCtx m p.1).n + (buildMultiCtx m p.1).g))
      encP (encList encUnary) :=
    ComputableInPolyTime.mapWithInput houts
      (binary_min_unary_left' (ComputableInPolyTime.snd _ _)
        (hnWire.comp (ComputableInPolyTime.fst _ _)))
  have hW₀ := computableInPolyTime_multiInitW0 (encCompileCtx_nSeed_polyTime hctx)
    (encCompileCtx_nSlot_polyTime hctx) houtsU
  have hres := computableInPolyTime_collapseRunExec m (layerSpec d m) hctx hU hB₀ hW₀
  have hinst := computableInPolyTime_restrictAndExpand hctx hU hres.fst'
  have hparam := encSymCountParam_mk_polyTime (encCompileCtx_w_polyTime hctx) hres.snd'
  exact (hinst.prod hparam).of_enc_eq fun _ => rfl

private def budgetExpMulti (d m : ℕ) (c : MultiOutACC0) : ℕ :=
  let ℓ := multiSeedLog c
  let B₀ := 3 * ((m + 1) ^ 2 + ℓ + 1)
  (B₀ + 2) * (2 * B₀) ^ 5 ^ (d * (m + 2))

private theorem computableInPolyTime_budgetExpMulti (d m : ℕ) :
    ComputableInPolyTime (budgetExpMulti d m) encMultiOutACC0 encNat := by
  unfold budgetExpMulti multiSeedLog
  have hn := computableInPolyTime_multiNumInputs
  have hM := computableInPolyTime_multiNumOutputs
  have hg : ComputableInPolyTime (fun c : MultiOutACC0 => c.circuit.size)
      encMultiOutACC0 encUnary :=
    ((ComputableInPolyTime.length_list (Circuit.encGate Unbounded.encExtOp)).comp
      computableInPolyTime_multiGates).of_enc_eq fun c =>
      congrArg encUnary (Circuit.length_code_fst c.circuit).symm
  have hB₀B : ComputableInPolyTime
      (fun c : MultiOutACC0 =>
        3 * ((m + 1) ^ 2 +
          (Nat.log 2 (c.numInputs + c.circuit.size) + Nat.log 2 (c.numOutputs + 1) + 3) + 1))
      encMultiOutACC0 encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  fun_prop

/-- **Seed-averaged Beigel–Tarui multi-output sum compiler**: compiles any depth-`≤ d` multi-output
`AC⁰[m]` circuit `c : MultiOutACC0` into `(S : SymAndInstance, p : SymCountParam)` with
`S.n = c.numInputs` such that `p.decodeCount ((S.toSymAnd (fun _ => false)).count x) =
c.sumEval m x` for every input `x : BitString c.numInputs`. -/
def compileMultiSumFixed (d m : ℕ) (c : MultiOutACC0) : SymAndInstance × SymCountParam :=
  compileMultiWithBudget d m (c, 2 ^ budgetExpMulti d m c)

private theorem towerS_lift_bounds_multi (d : ℕ) {m : ℕ} (hm : 0 < m) (c : MultiOutACC0) :
    let ℓ := multiSeedLog c
    let B₀ := 3 * ((m + 1) ^ 2 + ℓ + 1)
    (∀ L ∈ (towerS c.circuit.program m ℓ d).map SLayer.lift,
      L.p.Prime ∧ L.p ≤ B₀ ∧
        ∀ t, L.q t ∈ lowDegree ℤ (Seed ℓ × Slot c.numInputs c.circuit.size m) B₀) ∧
    Fintype.card (Seed ℓ × Slot c.numInputs c.circuit.size m) + 1 ≤ 2 ^ B₀ ∧
    (topMulti (m := m) ℓ c.circuit.outputs).fanIn ≤ B₀ ∧
    (topMulti (m := m) ℓ c.circuit.outputs).size ≤ 2 ^ B₀ := by
  set ℓ := multiSeedLog c
  set B₀ := 3 * ((m + 1) ^ 2 + ℓ + 1)
  have hN : c.numInputs + c.circuit.size < 2 ^ ℓ :=
    (Nat.lt_pow_succ_log_self one_lt_two _).trans_le
      (Nat.pow_le_pow_right (by decide) (by dsimp only [ℓ, multiSeedLog]; omega))
  have hM : c.numOutputs < 2 ^ ℓ :=
    (Nat.lt_succ_self _).trans ((Nat.lt_pow_succ_log_self one_lt_two (c.numOutputs + 1)).trans_le
      (Nat.pow_le_pow_right (by decide) (by dsimp only [ℓ, multiSeedLog]; omega)))
  obtain ⟨hLs, hT⟩ := towerS_lift_bounds_core c.circuit.program d hm hN
  refine ⟨hLs, hT, (fanIn_topMulti_le ℓ _).trans (by omega), ?_⟩
  rw [size_topMulti, BinaryField.card (by omega)]
  calc 2 ^ (2 * ℓ + 2) * c.numOutputs
      ≤ 2 ^ (2 * ℓ + 2) * 2 ^ ℓ := Nat.mul_le_mul_left _ hM.le
    _ = 2 ^ (3 * ℓ + 2) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ B₀ := Nat.pow_le_pow_right (by decide) (by dsimp only [B₀]; omega)

private structure CompileMultiSpec (d m : ℕ) (c : MultiOutACC0)
    (res : SymAndInstance × SymCountParam) : Prop where
  arity_eq : res.1.n = c.numInputs
  gate_length : ∀ g ∈ res.1.gates, g.length = c.numInputs
  gates_eq :
    (res.1.gates.map (gateSet c.numInputs) :
      Multiset (Finset (Fin c.numInputs))) =
    ((SymAnd.collapseRun (topMulti (m := m) (multiSeedLog c) c.circuit.outputs)
      ((towerS c.circuit.program m (multiSeedLog c) d).map SLayer.lift)
      (3 * ((m + 1) ^ 2 + multiSeedLog c + 1))).restrict slotInput).gates
  gates_length_le :
    res.1.gates.length ≤
      2 ^ (2 * (3 * ((m + 1) ^ 2 + multiSeedLog c + 1))) ^ 5 ^ (d * (m + 2))
  gate_fanIn_le :
    ∀ g ∈ res.1.gates,
      #(gateSet c.numInputs g) ≤
        (2 * (3 * ((m + 1) ^ 2 + multiSeedLog c + 1))) ^ 5 ^ (d * (m + 2))
  seedBits_eq : res.2.seedBits = 2 * multiSeedLog c + 2
  out_eq : ∀ (C' : SymAnd (Seed (multiSeedLog c) × Slot c.numInputs c.circuit.size m)) z,
    (SymAnd.collapseRun C'
      ((towerS c.circuit.program m (multiSeedLog c) d).map SLayer.lift)
      (3 * ((m + 1) ^ 2 + multiSeedLog c + 1))).out z =
    C'.out (SymOutParam.nestedMod res.2.mods z)
  mods_length_le : res.2.mods.length ≤ d * (m + 2)
  mods_le : ∀ M ∈ res.2.mods,
    M ≤ 2 ^ (((3 * ((m + 1) ^ 2 + multiSeedLog c + 1)) + 2) *
      (2 * (3 * ((m + 1) ^ 2 + multiSeedLog c + 1))) ^ 5 ^ (d * (m + 2)))

private theorem compileMultiSumFixed_spec (d : ℕ) {m : ℕ} (hm : 0 < m) (c : MultiOutACC0) :
    CompileMultiSpec d m c (compileMultiSumFixed d m c) := by
  let ℓ := multiSeedLog c
  let B₀ := 3 * ((m + 1) ^ 2 + ℓ + 1)
  let U := 2 ^ budgetExpMulti d m c
  have hhw : 2 * ℓ + 2 ≠ 0 := by omega
  set ctx := buildMultiCtx m c
  have hctx : CtxValid c.circuit.program m ℓ ctx := by
    have hlen : c.circuit.code.1.length = c.circuit.size := Circuit.length_code_fst c.circuit
    have htw := two_pow_multiW_le (c.numInputs + c.circuit.size) c.numOutputs
    simpa only [ctx, buildMultiCtx, ℓ, multiSeedLog, hlen] using
      ctxValid_buildCtxWithLog (m := m) c.circuit htw.1 (by have := htw.2; omega)
  have houtsU_eq : (c.circuit.code.2.map fun o => min o (ctx.n + ctx.g)) =
      List.ofFn fun j : Fin c.numOutputs => (c.circuit.outputs j).toNat := by
    rw [hctx.hn, hctx.hg]
    simp only [Circuit.code, List.map_ofFn, Function.comp_def]
    refine List.ext_getElem (by simp) fun j hj1 _ => ?_
    simp only [List.getElem_ofFn]
    exact Nat.min_eq_left (Wire.toNat_lt _).le
  set W₀ : List WGate :=
    multiInitW0 ctx.nSeed ctx.nSlot (c.circuit.code.2.map fun o => min o (ctx.n + ctx.g))
  have hW₀_eq : W₀ = (List.range (2 ^ (2 * ℓ + 2))).flatMap fun r =>
      (List.ofFn fun j : Fin c.numOutputs => (c.circuit.outputs j).toNat).map fun o =>
        ([r * (c.numInputs + c.circuit.size + c.circuit.size * ((m + 1) * (m + 1))) + o], 1) := by
    dsimp only [W₀, multiInitW0]
    rw [hctx.hnSeed, hctx.hnSlot, houtsU_eq]
  have hW₀_rep : WListRep c.numInputs c.circuit.size m ℓ W₀
      (topMulti (m := m) ℓ c.circuit.outputs) := by
    refine ⟨?_, fun e he => ?_⟩
    · rw [decodeWList, topMulti, hW₀_eq, ← Multiset.coe_bind, Multiset.bind_assoc,
        seedFin_range_multiset ℓ, Multiset.bind_map]
      have hout_ms : ((List.ofFn fun j : Fin c.numOutputs => (c.circuit.outputs j).toNat) :
          Multiset ℕ) = (Finset.univ : Finset (Fin c.numOutputs)).val.map
            fun j => (c.circuit.outputs j).toNat := by
        rw [List.ofFn_eq_map, ← Multiset.map_coe]
        rfl
      refine Multiset.bind_congr fun r _ => ?_
      simp only [← Multiset.map_coe, Multiset.bind_map, Multiset.replicate_one,
        Multiset.bind_singleton]
      rw [hout_ms, Multiset.map_map]
      refine Multiset.map_congr rfl fun j _ => ?_
      simp only [Function.comp_apply, ← slotToNat_inl]
      exact Finset.decodeFinEquiv_singleton (slotEquiv c.numInputs c.circuit.size m ℓ)
        (r, Sum.inl (c.circuit.outputs j))
    · rw [hW₀_eq] at he
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_ofFn] at he
      obtain ⟨r, hr, _, ⟨j, rfl⟩, rfl⟩ := he
      refine ⟨List.nodup_singleton _, fun a ha => ?_, Nat.one_pos⟩
      have hslot := slotToNat_inl (m := m) (ℓ := ℓ) ((BinaryField.equivFin hhw).symm ⟨r, hr⟩)
        (c.circuit.outputs j)
      simp only [Equiv.apply_symm_apply] at hslot
      exact List.mem_singleton.1 ha ▸ hslot ▸ slotToNat_lt _
  obtain ⟨hLs_tower, hT, hf, hs⟩ := towerS_lift_bounds_multi d hm c
  obtain ⟨hB₀_U, hinst_len, hinst_gates, hcard, hfan, hOut, hLen, hMods⟩ :=
    collapseRun_restrict_spec d hm c.circuit.program hctx W₀ _ hW₀_rep hLs_tower hT hf hs
      (U := U) le_rfl
  set resExec := collapseRunExec m ctx U (layerSpec d m) B₀ W₀
  have hcompile_eq : compileMultiSumFixed d m c =
      (restrictAndExpand ctx U resExec.1, ⟨2 * ℓ + 2, resExec.2⟩) := by
    have hB0_eq : min (3 * ((m + 1) ^ 2 +
        (Nat.log 2 (ctx.n + ctx.g) + Nat.log 2 (c.numOutputs + 1) + 3) + 1)) U = B₀ := by
      rw [hctx.hn, hctx.hg]
      exact Nat.min_eq_left hB₀_U
    dsimp only [compileMultiSumFixed, compileMultiWithBudget, resExec, W₀, U, ctx]
    rw [hB0_eq, hctx.hw]
  rw [hcompile_eq]
  exact ⟨hctx.hn, hinst_len, hinst_gates, hcard, hfan, rfl, hOut, hLen, hMods⟩

/-- Explicit shape, size, and AND-gate fan-in bounds on the output of `compileMultiSumFixed d m c`.
-/
theorem compileMultiSumFixed_bounds (d : ℕ) {m : ℕ} (hm : 0 < m) (c : MultiOutACC0) :
    let ℓ := Nat.log 2 (c.numInputs + c.circuit.size) + Nat.log 2 (c.numOutputs + 1) + 3
    let B₀ := 3 * ((m + 1) ^ 2 + ℓ + 1)
    let res := compileMultiSumFixed d m c
    res.1.n = c.numInputs ∧
    (∀ g ∈ res.1.gates, g.length = c.numInputs) ∧
    res.1.gates.length ≤ 2 ^ (2 * B₀) ^ 5 ^ (d * (m + 2)) ∧
    (∀ g ∈ res.1.gates, #(gateSet c.numInputs g) ≤ (2 * B₀) ^ 5 ^ (d * (m + 2))) ∧
    res.2.seedBits = 2 * ℓ + 2 ∧
    res.2.mods.length ≤ d * (m + 2) ∧
    ∀ M ∈ res.2.mods, M ≤ 2 ^ ((B₀ + 2) * (2 * B₀) ^ 5 ^ (d * (m + 2))) := by
  have h := compileMultiSumFixed_spec d hm c
  exact ⟨h.arity_eq, h.gate_length, h.gates_length_le, h.gate_fanIn_le, h.seedBits_eq,
    h.mods_length_le, h.mods_le⟩

/-- **Exactness of `compileMultiSumFixed`**: for `m > 0` and any `c : MultiOutACC0` of depth at
most `d`, decoding the satisfied-AND count of `(compileMultiSumFixed d m c).1` with
`(compileMultiSumFixed d m c).2` recovers the exact integer output sum `c.sumEval m x` at every
input `x : BitString c.numInputs`. -/
theorem decodeCount_compileMultiSumFixed (d : ℕ) {m : ℕ} (hm : 0 < m) (c : MultiOutACC0)
    (hd : c.circuit.depth ≤ d) (x : BitString c.numInputs) :
    (compileMultiSumFixed d m c).2.decodeCount
      (((compileMultiSumFixed d m c).1.toSymAnd (fun _ => false)).count
        ((compileMultiSumFixed_bounds d hm c).1.symm ▸ x)) =
      c.sumEval m x := by
  let ℓ := multiSeedLog c
  let B₀ := 3 * ((m + 1) ^ 2 + ℓ + 1)
  have hspec := compileMultiSumFixed_spec d hm c
  obtain ⟨hLs, hT, hf, hs⟩ := towerS_lift_bounds_multi d hm c
  have hcast : ∀ (inst : SymAndInstance) (hn : inst.n = c.numInputs),
      (inst.toSymAnd (fun _ => false)).count (hn.symm ▸ x) =
        ({ gates := inst.gates.map (gateSet c.numInputs), out := fun _ => false } :
          SymAnd (Fin c.numInputs)).count x := by
    rintro ⟨n', gates'⟩ hn
    dsimp only at hn ⊢
    subst hn
    rfl
  have hcnt_eq : ((compileMultiSumFixed d m c).1.toSymAnd (fun _ => false)).count
        ((compileMultiSumFixed_bounds d hm c).1.symm ▸ x) =
      ((SymAnd.collapseRun (topMulti (m := m) ℓ c.circuit.outputs)
        ((towerS c.circuit.program m ℓ d).map SLayer.lift) B₀).restrict slotInput).count x := by
    rw [hcast _ (compileMultiSumFixed_bounds d hm c).1, SymAnd.count, SymAnd.count, hspec.gates_eq]
  rw [SymCountParam.decodeCount, hcnt_eq, hspec.seedBits_eq, count_restrict,
    nestedMod_count_collapseRun _ _ _ hspec.out_eq hLs hT hf hs _, count_topMulti]
  refine decodeCount_seedAvg_eq (hw := by omega) (hcard := BinaryField.card (by omega))
    (G := fun r : Seed ℓ => Good c.circuit.program m x r)
    (f := fun r : Seed ℓ => ∑ j : Fin c.numOutputs,
      (ModPolyLayer.run ((towerS c.circuit.program m ℓ d).map SLayer.lift)
        (fun t => (slotInput t).elim false x) (r, Sum.inl (c.circuit.outputs j))).toNat)
    (W := c.sumEval m x) (M := c.numOutputs)
    (fun r hr => Finset.sum_congr rfl fun j _ => congrArg Bool.toNat <| by
      rw [SLayer.run_lift]
      simp only [slotInput_elim]
      exact wiresOK_run_towerS c.circuit.program hm x hr d _
        ((c.circuit.outputDepths_le_depth j).trans hd))
    (fun _ => (Finset.sum_le_sum fun _ _ => Bool.toNat_le _).trans_eq (by simp))
    ((Finset.sum_le_sum fun _ _ => Bool.toNat_le _).trans_eq (by simp)) ?_
  have hA : (c.numInputs + c.circuit.size) ^ 2 <
      (2 ^ (Nat.log 2 (c.numInputs + c.circuit.size) + 1)) ^ 2 :=
    Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self one_lt_two _) two_ne_zero
  have hB : c.numOutputs < (2 ^ (Nat.log 2 (c.numOutputs + 1) + 1)) ^ 2 :=
    (Nat.lt_succ_self _).trans <|
      (Nat.lt_pow_succ_log_self one_lt_two _).trans_le (Nat.le_self_pow two_ne_zero _)
  have hbad := (card_not_good_le (ℓ := ℓ) c.circuit.program m x).trans
    (show c.circuit.size * (2 * (c.numInputs + c.circuit.size)) ≤
      2 * (c.numInputs + c.circuit.size) ^ 2 by nlinarith)
  have hpow : 2 ^ (2 * ℓ + 2 - 1) =
      8 * (2 ^ (Nat.log 2 (c.numInputs + c.circuit.size) + 1)) ^ 2 *
        (2 ^ (Nat.log 2 (c.numOutputs + 1) + 1)) ^ 2 := by
    rw [show 2 * ℓ + 2 - 1 = 2 * (Nat.log 2 (c.numInputs + c.circuit.size) + 1) +
        2 * (Nat.log 2 (c.numOutputs + 1) + 1) + 3 by dsimp only [ℓ, multiSeedLog]; omega]
    ring
  rw [hpow]
  nlinarith [Nat.mul_le_mul_right c.numOutputs hbad]

/-- **Multi-output Beigel–Tarui sum compilation on native `MultiTapeTM`**: for every fixed depth
`d` and modulus `m`, `compileMultiSumFixed d m` runs in time and space
`O((|enc c| + 1) ^ C₀ * 2 ^ (C₀ * (⌊log₂(n + M + g + 2)⌋ + 2) ^ (5 ^ (d * (m + 2)) + 1)))`. -/
theorem computableInO_compileMultiSumFixed (d m : ℕ) :
    ∃ C₀ : ℕ, ComputableInOWithOutput (compileMultiSumFixed d m) encMultiOutACC0
      (encProd encSymAndInstance encSymCountParam)
      (fun c => ((encMultiOutACC0 c).length + 1) ^ C₀ *
        2 ^ (C₀ * (Nat.log 2 (c.numInputs + c.numOutputs + c.circuit.size + 2) + 2) ^
          (5 ^ (d * (m + 2)) + 1)))
      (fun c => ((encMultiOutACC0 c).length + 1) ^ C₀ *
        2 ^ (C₀ * (Nat.log 2 (c.numInputs + c.numOutputs + c.circuit.size + 2) + 2) ^
          (5 ^ (d * (m + 2)) + 1))) :=
  computableInO_compileFixed_core (K := 5 ^ (d * (m + 2)))
    (A := (12 * ((m + 1) ^ 2 + 4)) ^ (5 ^ (d * (m + 2)) + 1))
    (computableInPolyTime_budgetExpMulti d m) (computableInPolyTime_compileMultiWithBudget d m)
    (fun c => (show 4 ≤ 3 * ((m + 1) ^ 2 + multiSeedLog c + 1) + 2 by omega).trans
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))))
    fun c => by
      set K := 5 ^ (d * (m + 2))
      set A₀ := 12 * ((m + 1) ^ 2 + 4)
      set L := Nat.log 2 (c.numInputs + c.numOutputs + c.circuit.size + 2) + 2
      set B₀ := 3 * ((m + 1) ^ 2 + multiSeedLog c + 1)
      have hL2 : 2 ≤ L := by dsimp only [L]; omega
      have hlog1 : Nat.log 2 (c.numInputs + c.circuit.size) ≤ L - 2 := Nat.log_mono_right (by omega)
      have hlog2 : Nat.log 2 (c.numOutputs + 1) ≤ L - 2 := Nat.log_mono_right (by omega)
      have hℓ_le : multiSeedLog c + 1 ≤ 2 * L := by dsimp only [multiSeedLog]; omega
      have h2B0 : 2 * B₀ ≤ A₀ * L := by
        have hmul : A₀ * L = 12 * (m + 1) ^ 2 * L + 48 * L := by dsimp only [A₀]; ring
        have h1 : 6 * (m + 1) ^ 2 ≤ 12 * (m + 1) ^ 2 * L := by nlinarith
        dsimp only [B₀]; omega
      have hB02 : B₀ + 2 ≤ A₀ * L :=
        (show B₀ + 2 ≤ 2 * B₀ by dsimp only [B₀]; omega).trans h2B0
      calc budgetExpMulti d m c = (B₀ + 2) * (2 * B₀) ^ K := rfl
        _ ≤ (A₀ * L) * (A₀ * L) ^ K := Nat.mul_le_mul hB02 (Nat.pow_le_pow_left h2B0 K)
        _ = A₀ ^ (K + 1) * L ^ (K + 1) := by rw [← pow_succ', Nat.mul_pow]

end MultiSum

end Cslib.Circuits.Boolean.SymAnd
