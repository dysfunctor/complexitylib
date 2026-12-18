/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.BinaryWeightedCounting
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Logics.Propositional.CSP.SignWire
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Logics.Propositional.CSP.Vars
import Mathlib.Data.Set.Finite.List

/-!
# Native signed weighted counting with polynomially many weight bits

For fixed arity bound `k` and polynomial weight-bit degree `d`, one native machine computes the
integer partition function `F.partitionFunction wt : ℤ` of a Boolean CSP with integer weights
`wt : Rel → List Bool → ℤ`. The reduction compiles `F` via `CSP.signWireCSP` into two
natural-weight Boolean CSPs of arity at most `k + 2` (one for the even/positive sign channel and
one for the odd/negative sign channel), evaluates both with `BinaryWeightedCounting.certificate`,
and subtracts their outputs in `ℤ` under `Turing.MultiTapeTM.encIntBin`.

The outer guard checks the arity promise (`1 ≤ c.scope.length ≤ k`) and answers the empty instance
directly with `1` (and other rejected inputs with `0`), so the resource certificate holds on every
encoded input while ensuring `(signWireCSP F b).vars.length ≤ 3 * (F.vars.length + 1)` on the
contracted branch. On promised inputs with local weight magnitudes of at most
`(F.vars.length + 1) ^ d` bits, the machine computes `F.partitionFunction wt` in polynomial space
and time `2 ^ (A * (N + 1) / √⌊log₂ (N + 2)⌋) * poly(L)`, where `N = F.vars.length` and `L` is the
encoded input length. Bounded variable occurrences convert the numerator to `F.numVars + 1`, and a
finite relation alphabet discharges the weight-computability and bit-length premises automatically.

## Main definitions

* `SignedWeightedCounting.count`: total signed counting function.
* `SignedWeightedCounting.certificate`: native machine certificate into `encIntBin`.

## Main results

* `SignedWeightedCounting.count_eq`: exact correctness on arity- and bit-bounded inputs.
* `SignedWeightedCounting.certificate_bound`: uniform subexponential time and polynomial space
  bound for `certificate`.
* `SignedWeightedCounting.exists_signedPartitionFunctionCounter_of_weightBits`: uniform
  occurrence-rate signed weighted `#CSP` counter with polynomial weight bits.
* `SignedWeightedCounting.exists_signedPartitionFunctionCounter_boundedDegree_of_weightBits`:
  bounded-occurrence variable-rate signed weighted `#CSP` counter.
* `SignedWeightedCounting.exists_signedPartitionFunctionCounter_of_finite`: signed weighted `#CSP`
  counter over any finite relation alphabet.
-/

public section

namespace Cslib.Complexity.SignedWeightedCounting

open Cslib.Logic.PL Cslib.Circuits.Frontier Cslib.Circuits.Frontier.ClauseNetwork
  Turing.MultiTapeTM Cslib.GenericRAM ComputableInPolyTime

variable {Rel : Type}

/-- Total signed weighted counting function: on arity-valid nonempty instances, evaluate the even
and odd sign-wire channels with `BinaryWeightedCounting.count` and subtract in `ℤ`; otherwise
return `1` on the empty instance and `0` on rejected inputs. -/
@[expose] def count (k d : ℕ) (wt : Rel → List Bool → ℤ) (F : CSP Rel ℕ) : ℤ :=
  if ContractionPartitionFunction.guard k F then
    (BinaryWeightedCounting.count (k + 2) (3 * 2 ^ (max (k + 2) 4) + 1) (d + 1)
      (CSP.signWireWeight wt) (CSP.signWireCSP F false) : ℤ) -
    (BinaryWeightedCounting.count (k + 2) (3 * 2 ^ (max (k + 2) 4) + 1) (d + 1)
      (CSP.signWireWeight wt) (CSP.signWireCSP F true) : ℤ)
  else
    (ContractionPartitionFunction.fallback F : ℤ)

/-- On arity-valid instances whose local integer weight magnitudes have at most
`(F.vars.length + 1) ^ d` bits, `count` equals the exact integer partition function. -/
theorem count_eq {k d : ℕ} {wt : Rel → List Bool → ℤ} {F : CSP Rel ℕ}
    (hk : ∀ c ∈ F, 1 ≤ c.scope.length ∧ c.scope.length ≤ k)
    (hw : ∀ c ∈ F, ∀ w : List Bool, w.length = c.scope.length →
      (wt c.rel w).natAbs.size ≤ (F.vars.length + 1) ^ d) :
    count k d wt F = F.partitionFunction wt := by
  by_cases hF : F = []
  · subst F
    simp only [count, ContractionPartitionFunction.guard, ContractionPartitionFunction.fallback,
      List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Nat.cast_one, CSP.partitionFunction, CSP.weight, List.map_nil, List.prod_nil,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact (congrArg (Nat.cast (R := ℤ)) (show Fintype.card _ = 1 by simp [CSP.vars])).symm
  · have hg : ContractionPartitionFunction.guard k F = true :=
      ContractionPartitionFunction.guard_eq_true_iff.mpr ⟨hF, hk⟩
    have hch (b : Bool) :
        BinaryWeightedCounting.count (k + 2) (3 * 2 ^ (max (k + 2) 4) + 1) (d + 1)
          (CSP.signWireWeight wt) (CSP.signWireCSP F b) =
        (CSP.signWireCSP F b).partitionFunction (CSP.signWireWeight wt) := by
      have hk' := CSP.scope_length_signWireCSP (fun c hc => (hk c hc).2) b
      have hlen : F.vars.length ≤ (CSP.signWireCSP F b).vars.length := by
        rw [CSP.length_vars_signWireCSP]; omega
      have hpow : (F.vars.length + 1) ^ d ≤ ((CSP.signWireCSP F b).vars.length + 1) ^ d :=
        Nat.pow_le_pow_left (by omega) d
      have hB1 : 1 ≤ ((CSP.signWireCSP F b).vars.length + 1) ^ d :=
        Nat.one_le_pow _ _ (by omega)
      have hw' := CSP.size_signWireWeight_le (wt := wt) hB1
        (fun c hc w hwlen => (hw c hc w hwlen).trans hpow) b
      exact BinaryWeightedCounting.count_eq hk' (binaryTableBound_cspNetwork_le d hk' hw')
    rw [count, ite_eq_left hg, hch false, hch true, CSP.partitionFunction_eq_signWire_sub]

private theorem signWireWeight_polyTime (encRel : Rel ↪ List Bool) (k : ℕ)
    (wt : Rel → List Bool → ℤ)
    (hwt : ∀ w : List Bool, w.length ≤ k →
      ComputableInPolyTime (fun R : Rel => wt R w) encRel encIntBin)
    (w : List Bool) (hw : w.length ≤ k + 2) :
    ComputableInPolyTime (fun R : Bool ⊕ Rel => CSP.signWireWeight wt R w)
      (encSum encBool encRel) encNat := by
  have hfun : (fun R : Bool ⊕ Rel => CSP.signWireWeight wt R w) =
      Sum.elim (fun b : Bool => CSP.signWireWeight wt (Sum.inl b) w)
        (fun r : Rel => CSP.signWireWeight wt (Sum.inr r) w) := by
    funext R; cases R <;> rfl
  rw [hfun]
  refine sumElim (of_finite _) ?_
  rcases w with _ | ⟨pIn, _ | ⟨pOut, u⟩⟩
  · exact const 0
  · exact const 0
  · have hu : u.length ≤ k := by simp only [List.length_cons] at hw; omega
    have hval := hwt u hu
    have hneg : ComputableInPolyTime (fun r : Rel => decide (wt r u < 0)) encRel encBool :=
      intBin_isNeg.comp hval
    have htest : ComputableInPolyTime
        (fun r : Rel => decide (pOut = (pIn ^^ decide (wt r u < 0)))) encRel encBool := by
      have hxor : ComputableInPolyTime (fun r : Rel => pIn ^^ decide (wt r u < 0)) encRel encBool :=
        bool_xor.comp ((const pIn).prod hneg)
      exact ((const pOut).beq hxor).of_enc_eq fun r => by
        congr 1
    have habs : ComputableInPolyTime (fun r : Rel => (wt r u).natAbs) encRel encNat :=
      intBin_natAbs.comp hval
    refine (htest.ite' habs (const 0)).of_enc_eq fun r => ?_
    simp only [CSP.signWireWeight, decide_eq_true_eq]

private theorem signWireCSP_polyTime (encRel : Rel ↪ List Bool) (target : Bool) :
    ComputableInPolyTime (fun F : CSP Rel ℕ => CSP.signWireCSP F target)
      (encCSP encRel encNat) (encCSP (encSum encBool encRel) encNat) := by
  let encC := encConstraint encRel encNat
  let encC' := encConstraint (encSum encBool encRel) encNat
  have hdouble : ComputableInPolyTime (fun v : ℕ => 2 * v) encNat encNat :=
    binary_mul.comp ((const 2).prod id')
  have hstep : ComputableInPolyTime
      (fun p : Constraint Rel ℕ × ℕ =>
        (⟨Sum.inr p.1.rel,
          (2 * p.2 + 1) :: (2 * (p.2 + 1) + 1) :: p.1.scope.map (2 * ·)⟩ :
            Constraint (Bool ⊕ Rel) ℕ))
      (encProd encC encUnary) encC' := by
    have hi := unary_to_binary.comp (snd encC encUnary)
    have hin := binary_add' (binary_mul.comp ((const 2).prod hi)) (const 1)
    have hout := binary_add' (binary_mul.comp ((const 2).prod (binary_add' hi (const 1)))) (const 1)
    have hsc := mapWith (hdouble.comp (snd encBool encNat)) (const true)
      (encConstraint_scope_polyTime (fst encC encUnary))
    exact encConstraint_mk_polyTime
      ((sumInr encBool encRel).comp (encConstraint_rel_polyTime (fst encC encUnary)))
      ((ComputableInPolyTime.cons encNat).comp
        (hin.prod ((ComputableInPolyTime.cons encNat).comp (hout.prod hsc))))
  have hsteps :=
    mapWith (hstep.comp (snd encBool (encProd encC encUnary))) (const true) (zipIdx encC)
  have hlastIdx :=
    binary_add' (binary_mul.comp ((const 2).prod (length_list_binary encC))) (const 1)
  have hlastCon := encConstraint_mk_polyTime
    (const (encOut := encSum encBool encRel) (Sum.inl target))
    ((ComputableInPolyTime.cons encNat).comp (hlastIdx.prod (const [])))
  have happ := (listAppend encC').comp
    (hsteps.prod ((ComputableInPolyTime.cons encC').comp (hlastCon.prod (const []))))
  exact (ComputableInPolyTime.cons encC').comp ((const ⟨Sum.inl false, [1]⟩).prod happ)

private theorem natSubToInt_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
      (encProd encNat encNat) encIntBin :=
  intBin_sub' (intBin_natCast.comp (fst encNat encNat)) (intBin_natCast.comp (snd encNat encNat))

private theorem exp_div_le {A c N N' : ℕ} (hlo : N ≤ N') (hhi : N' + 1 ≤ c * (N + 1)) :
    A * (N' + 1) / Nat.sqrt (Nat.log 2 (N' + 2)) ≤
      c * A * (N + 1) / Nat.sqrt (Nat.log 2 (N + 2)) := by
  refine Nat.div_le_div ?_ (Nat.sqrt_le_sqrt (Nat.log_mono_right (by omega)))
    (Nat.sqrt_eq_zero.not.mpr (Nat.log_pos (by decide) (by omega)).ne')
  calc A * (N' + 1) ≤ A * (c * (N + 1)) := Nat.mul_le_mul_left _ hhi
    _ = c * A * (N + 1) := by ring

variable (encRel : Rel ↪ List Bool) (k d : ℕ) (wt : Rel → List Bool → ℤ)
  (hwt : ∀ w : List Bool, w.length ≤ k →
    ComputableInPolyTime (fun R : Rel => wt R w) encRel encIntBin)

include hwt

private noncomputable def channelCertificate (b : Bool) :
    NativeCertificate
      (fun F : CSP Rel ℕ =>
        BinaryWeightedCounting.count (k + 2) (3 * 2 ^ (max (k + 2) 4) + 1) (d + 1)
          (CSP.signWireWeight wt) (CSP.signWireCSP F b))
      (encCSP encRel encNat) encNat :=
  (NativeCertificate.ofPolyTime (id' (encIn := encNat))).comp
    ((BinaryWeightedCounting.certificate (encSum encBool encRel) (k + 2)
        (3 * 2 ^ (max (k + 2) 4) + 1) (d + 1) (CSP.signWireWeight wt)
        (signWireWeight_polyTime encRel k wt hwt)).comp
      (NativeCertificate.ofPolyTime (signWireCSP_polyTime encRel b)))

private noncomputable def coreCertificate :
    NativeCertificate
      (fun F : CSP Rel ℕ =>
        (BinaryWeightedCounting.count (k + 2) (3 * 2 ^ (max (k + 2) 4) + 1) (d + 1)
          (CSP.signWireWeight wt) (CSP.signWireCSP F false) : ℤ) -
        (BinaryWeightedCounting.count (k + 2) (3 * 2 ^ (max (k + 2) 4) + 1) (d + 1)
          (CSP.signWireWeight wt) (CSP.signWireCSP F true) : ℤ))
      (encCSP encRel encNat) encIntBin :=
  (NativeCertificate.ofPolyTime natSubToInt_polyTime).comp
    (((channelCertificate encRel k d wt hwt false).prod
        (channelCertificate encRel k d wt hwt true)).comp
      (NativeCertificate.ofPolyTime (id' (encIn := encCSP encRel encNat))))

/-- Guarded native machine certificate computing `count k d wt` into `encIntBin`. -/
noncomputable def certificate :
    NativeCertificate (count k d wt) (encCSP encRel encNat) encIntBin :=
  (NativeCertificate.branch
    (NativeCertificate.ofPolyTime
      (ContractionPartitionFunction.computableInPolyTime_guard encRel k))
    (coreCertificate encRel k d wt hwt)
    (NativeCertificate.ofPolyTime
      (intBin_natCast.comp
        (ContractionPartitionFunction.computableInPolyTime_fallback encRel)))).congr
    fun _ => rfl

private theorem channelCertificate_bound (b : Bool) :
    ∃ A K : ℕ, ∀ F : CSP Rel ℕ, ContractionPartitionFunction.guard k F = true →
      (channelCertificate encRel k d wt hwt b).time F ≤
          K * ((encCSP encRel encNat F).length + 1) ^ K *
            2 ^ (A * (F.vars.length + 1) / Nat.sqrt (Nat.log 2 (F.vars.length + 2))) ∧
        (channelCertificate encRel k d wt hwt b).space F ≤
          K * ((encCSP encRel encNat F).length + 1) ^ K := by
  obtain ⟨A₀, C₀, e₀, hB⟩ := BinaryWeightedCounting.certificate_bound (encSum encBool encRel)
    (k + 2) (3 * 2 ^ (max (k + 2) 4) + 1) (d + 1) (CSP.signWireWeight wt)
    (signWireWeight_polyTime encRel k wt hwt)
  let K₀ := max C₀ e₀
  obtain ⟨K, hK⟩ := NativeCertificate.exists_polynomial_overhead
    (BinaryWeightedCounting.certificate (encSum encBool encRel) (k + 2)
      (3 * 2 ^ (max (k + 2) 4) + 1) (d + 1) (CSP.signWireWeight wt)
      (signWireWeight_polyTime encRel k wt hwt))
    (signWireCSP_polyTime encRel b) (id' (encIn := encNat)) K₀
  refine ⟨3 * A₀, K, fun F hg => ?_⟩
  obtain ⟨-, hcl⟩ := ContractionPartitionFunction.guard_eq_true_iff.mp hg
  have hm := CSP.length_le_length_vars fun c hc => (hcl c hc).1
  set F' := CSP.signWireCSP F b
  have hN' : F'.vars.length = F.vars.length + 2 * F.length + 2 := CSP.length_vars_signWireCSP F b
  have hexp := exp_div_le (A := A₀) (c := 3) (by omega : F.vars.length ≤ F'.vars.length)
    (by omega : F'.vars.length + 1 ≤ 3 * (F.vars.length + 1))
  have hpoly : C₀ * ((encCSP (encSum encBool encRel) encNat F').length + 1) ^ e₀ ≤
      K₀ * ((encCSP (encSum encBool encRel) encNat F').length + 1) ^ K₀ :=
    Nat.mul_le_mul (le_max_left _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
  have ht : (BinaryWeightedCounting.certificate (encSum encBool encRel) (k + 2)
      (3 * 2 ^ (max (k + 2) 4) + 1) (d + 1) (CSP.signWireWeight wt)
      (signWireWeight_polyTime encRel k wt hwt)).time F' ≤
      K₀ * ((encCSP (encSum encBool encRel) encNat F').length + 1) ^ K₀ *
        2 ^ (3 * A₀ * (F.vars.length + 1) / Nat.sqrt (Nat.log 2 (F.vars.length + 2))) :=
    (hB F').1.trans (Nat.mul_le_mul hpoly (Nat.pow_le_pow_right (by decide) hexp))
  have hs : (BinaryWeightedCounting.certificate (encSum encBool encRel) (k + 2)
      (3 * 2 ^ (max (k + 2) 4) + 1) (d + 1) (CSP.signWireWeight wt)
      (signWireWeight_polyTime encRel k wt hwt)).space F' ≤
      K₀ * ((encCSP (encSum encBool encRel) encNat F').length + 1) ^ K₀ :=
    (hB F').2.trans hpoly
  exact hK F _ Nat.one_le_two_pow ht hs

private theorem coreCertificate_bound :
    ∃ A H : ℕ, ∀ F : CSP Rel ℕ, ContractionPartitionFunction.guard k F = true →
      (coreCertificate encRel k d wt hwt).time F ≤
          H * ((encCSP encRel encNat F).length + 1) ^ H *
            2 ^ (A * (F.vars.length + 1) / Nat.sqrt (Nat.log 2 (F.vars.length + 2))) ∧
        (coreCertificate encRel k d wt hwt).space F ≤
          H * ((encCSP encRel encNat F).length + 1) ^ H := by
  obtain ⟨A₀, K₀, h0⟩ := channelCertificate_bound encRel k d wt hwt false
  obtain ⟨A₁, K₁, h1⟩ := channelCertificate_bound encRel k d wt hwt true
  let A := max A₀ A₁
  let K := K₀ + K₁
  obtain ⟨H, hH⟩ := NativeCertificate.exists_polynomial_overhead
    ((channelCertificate encRel k d wt hwt false).prod
      (channelCertificate encRel k d wt hwt true))
    (id' (encIn := encCSP encRel encNat)) natSubToInt_polyTime K
  refine ⟨A, H, fun F hg => ?_⟩
  let n := (encCSP encRel encNat F).length
  let X := 2 ^ (A * (F.vars.length + 1) / Nat.sqrt (Nat.log 2 (F.vars.length + 2)))
  have hX0 : 2 ^ (A₀ * (F.vars.length + 1) / Nat.sqrt (Nat.log 2 (F.vars.length + 2))) ≤ X :=
    Nat.pow_le_pow_right (by decide)
      (Nat.div_le_div_right (Nat.mul_le_mul_right _ (le_max_left _ _)))
  have hX1 : 2 ^ (A₁ * (F.vars.length + 1) / Nat.sqrt (Nat.log 2 (F.vars.length + 2))) ≤ X :=
    Nat.pow_le_pow_right (by decide)
      (Nat.div_le_div_right (Nat.mul_le_mul_right _ (le_max_right _ _)))
  have hp0 : (n + 1) ^ K₀ ≤ (n + 1) ^ K :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _)
  have hp1 : (n + 1) ^ K₁ ≤ (n + 1) ^ K :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _)
  have hpairT :
      ((channelCertificate encRel k d wt hwt false).prod
        (channelCertificate encRel k d wt hwt true)).time F ≤ K * (n + 1) ^ K * X := by
    rw [NativeCertificate.prod_time]
    calc _ ≤ K₀ * (n + 1) ^ K * X + K₁ * (n + 1) ^ K * X :=
          Nat.add_le_add
            ((h0 F hg).1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp0) hX0))
            ((h1 F hg).1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1) hX1))
      _ = K * (n + 1) ^ K * X := by dsimp only [K]; ring
  have hpairS :
      ((channelCertificate encRel k d wt hwt false).prod
        (channelCertificate encRel k d wt hwt true)).space F ≤ K * (n + 1) ^ K := by
    rw [NativeCertificate.prod_space]
    calc _ ≤ K₀ * (n + 1) ^ K + K₁ * (n + 1) ^ K :=
          Nat.add_le_add
            ((h0 F hg).2.trans (Nat.mul_le_mul_left _ hp0))
            ((h1 F hg).2.trans (Nat.mul_le_mul_left _ hp1))
      _ = K * (n + 1) ^ K := by dsimp only [K]; ring
  exact hH F X Nat.one_le_two_pow hpairT hpairS

/-- One fixed occurrence exponent and polynomial bound control the total guarded signed counter,
including rejected inputs. -/
theorem certificate_bound :
    ∃ A C e : ℕ, ∀ F : CSP Rel ℕ,
      (certificate encRel k d wt hwt).time F ≤
          C * ((encCSP encRel encNat F).length + 1) ^ e *
            2 ^ (A * (F.vars.length + 1) / Nat.sqrt (Nat.log 2 (F.vars.length + 2))) ∧
        (certificate encRel k d wt hwt).space F ≤
          C * ((encCSP encRel encNat F).length + 1) ^ e := by
  obtain ⟨A, H, hcore⟩ := coreCertificate_bound encRel k d wt hwt
  obtain ⟨p, hp, -, hguard⟩ := exists_mono_poly_cert
    (ContractionPartitionFunction.computableInPolyTime_guard encRel k)
  obtain ⟨q, hq, -, hfallback⟩ := exists_mono_poly_cert
    (intBin_natCast.comp (ContractionPartitionFunction.computableInPolyTime_fallback encRel))
  obtain ⟨C, e, hCe⟩ := (by growth_poly :
    PolyBounded id (fun n => p n + q n + H * (n + 1) ^ H)).exists_le
  refine ⟨A, C, e, fun F => ?_⟩
  set n := (encCSP encRel encNat F).length
  set X := 2 ^ (A * (F.vars.length + 1) / Nat.sqrt (Nat.log 2 (F.vars.length + 2)))
  have hX : 1 ≤ X := Nat.one_le_two_pow
  have hbound : p n + q n + H * (n + 1) ^ H ≤ C * (n + 1) ^ e := hCe n
  have hgt : _ ≤ p n := (hguard F).1
  have hgs : _ ≤ p n := (hguard F).2
  have hft : _ ≤ q n := (hfallback F).1
  have hfs : _ ≤ q n := (hfallback F).2
  constructor
  · dsimp only [certificate, NativeCertificate.congr, NativeCertificate.branch]
    split
    · next hg =>
      have hc : _ ≤ H * (n + 1) ^ H * X := (hcore F hg).1
      nlinarith
    · exact (Nat.add_le_add hgt hft).trans
        ((by omega : p n + q n ≤ C * (n + 1) ^ e).trans (Nat.le_mul_of_pos_right _ hX))
  · dsimp only [certificate, NativeCertificate.congr, NativeCertificate.branch]
    split
    · next hg =>
      have hc : _ ≤ H * (n + 1) ^ H := (hcore F hg).2
      omega
    · omega

/-- **Exact signed weighted `#CSP` with polynomial weight bits.** For fixed arity `k` and bit-length
degree `d`, one native machine computes `F.partitionFunction wt : ℤ` (into `encIntBin`) on every
instance whose constraints have between `1` and `k` variables and whose local weight magnitudes
have at most `(F.vars.length + 1) ^ d` bits, in time
`2 ^ (A * (N + 1) / √⌊log₂ (N + 2)⌋) * poly(L)` and polynomial space. -/
theorem exists_signedPartitionFunctionCounter_of_weightBits :
    ∃ (counter : CSP Rel ℕ → ℤ) (A e b : ℕ),
      (∀ F : CSP Rel ℕ, (∀ c ∈ F, 1 ≤ c.scope.length ∧ c.scope.length ≤ k) →
        (∀ c ∈ F, ∀ w : List Bool, w.length = c.scope.length →
          (wt c.rel w).natAbs.size ≤ (F.vars.length + 1) ^ d) →
        counter F = F.partitionFunction wt) ∧
      ComputableInOWithOutput counter (encCSP encRel encNat) encIntBin
        (fun F => 2 ^ (A * (F.vars.length + 1) / Nat.sqrt (Nat.log 2 (F.vars.length + 2))) *
          ((encCSP encRel encNat F).length + 1) ^ e)
        (fun F => ((encCSP encRel encNat F).length + 1) ^ b) := by
  obtain ⟨A, C, e, h⟩ := certificate_bound encRel k d wt hwt
  refine ⟨count k d wt, A, e, e, fun F hk hw => count_eq hk hw,
    (certificate encRel k d wt hwt).computes.mono C (fun F => ?_)
      fun F => (h F).2.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  calc _ ≤ C * (2 ^ (A * (F.vars.length + 1) / Nat.sqrt (Nat.log 2 (F.vars.length + 2))) *
      ((encCSP encRel encNat F).length + 1) ^ e) := by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using (h F).1
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- **Bounded-occurrence signed weighted `#CSP` with polynomial weight bits**: one fixed machine
(chosen before `Δ`) runs in polynomial space and time
`2 ^ (A(Δ) * (n + 1) / √⌊log₂ (n + 2)⌋) * poly(L)` on instances in which every variable occurs at
most `Δ` times. -/
theorem exists_signedPartitionFunctionCounter_boundedDegree_of_weightBits :
    ∃ (counter : CSP Rel ℕ → ℤ) (T S : CSP Rel ℕ → ℕ) (e b : ℕ),
      (∀ F : CSP Rel ℕ, (∀ c ∈ F, 1 ≤ c.scope.length ∧ c.scope.length ≤ k) →
        (∀ c ∈ F, ∀ w : List Bool, w.length = c.scope.length →
          (wt c.rel w).natAbs.size ≤ (F.vars.length + 1) ^ d) →
        counter F = F.partitionFunction wt) ∧
      ComputableInOWithOutput counter (encCSP encRel encNat) encIntBin T S ∧
      (∀ F, S F = ((encCSP encRel encNat F).length + 1) ^ b) ∧
      ∀ Δ : ℕ, ∃ A : ℕ, ∀ F : CSP Rel ℕ, (∀ v, F.vars.count v ≤ Δ) →
        T F ≤ 2 ^ (A * (F.numVars + 1) / Nat.sqrt (Nat.log 2 (F.numVars + 2))) *
          ((encCSP encRel encNat F).length + 1) ^ e := by
  obtain ⟨counter, A, e, b, hcorrect, hc⟩ :=
    exists_signedPartitionFunctionCounter_of_weightBits encRel k d wt hwt
  refine ⟨counter, _, _, e, b, hcorrect, hc, fun _ => rfl,
    fun Δ => ⟨(Δ + 1) * A, fun F hF => ?_⟩⟩
  have h := CSP.length_vars_le_mul_numVars hF
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (exp_div_le (List.toFinset_card_le _) (by nlinarith)))

omit hwt

/-- **Signed weighted `#CSP` over a finite relation alphabet**: every integer weighting on a finite
relation alphabet is polynomial-time and bounded on patterns of length at most `k`, giving a native
bounded-degree signed counter without weight-size premises. -/
theorem exists_signedPartitionFunctionCounter_of_finite [Finite Rel]
    (encRel : Rel ↪ List Bool) (k : ℕ) (wt : Rel → List Bool → ℤ) :
    ∃ (counter : CSP Rel ℕ → ℤ) (T S : CSP Rel ℕ → ℕ) (e b : ℕ),
      (∀ F : CSP Rel ℕ, (∀ c ∈ F, 1 ≤ c.scope.length ∧ c.scope.length ≤ k) →
        counter F = F.partitionFunction wt) ∧
      ComputableInOWithOutput counter (encCSP encRel encNat) encIntBin T S ∧
      (∀ F, S F = ((encCSP encRel encNat F).length + 1) ^ b) ∧
      ∀ Δ : ℕ, ∃ A : ℕ, ∀ F : CSP Rel ℕ, (∀ v, F.vars.count v ≤ Δ) →
        T F ≤ 2 ^ (A * (F.numVars + 1) / Nat.sqrt (Nat.log 2 (F.numVars + 2))) *
          ((encCSP encRel encNat F).length + 1) ^ e := by
  have hfin : ((fun p : Rel × List Bool => (wt p.1 p.2).natAbs.size) ''
      (Set.univ ×ˢ {w : List Bool | w.length ≤ k})).Finite :=
    (Set.finite_univ.prod (List.finite_length_le Bool k)).image _
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨counter, T, S, e, b, hcorrect, hc, hS, hT⟩ :=
    exists_signedPartitionFunctionCounter_boundedDegree_of_weightBits encRel k B wt
      (fun _ _ => of_finite _)
  refine ⟨counter, T, S, e, b, fun F hk => hcorrect F hk fun c hc w hw => ?_, hc, hS, hT⟩
  have hle : (wt c.rel w).natAbs.size ≤ B :=
    hB ⟨(c.rel, w), ⟨Set.mem_univ _, show w.length ≤ k from hw.le.trans (hk c hc).2⟩, rfl⟩
  have h1 : 1 ≤ F.vars.length :=
    (List.length_pos_iff.mpr (List.ne_nil_of_mem hc)).trans_le
      (CSP.length_le_length_vars fun c' hc' => (hk c' hc').1)
  exact hle.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) B))

end Cslib.Complexity.SignedWeightedCounting
