/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.IntBitSize
public import CslibFrontier.Computability.Circuit.Arithmetic.PIT.ModPIT
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.EncodingSize
import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.ChainCode
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.NP.Projection
import CslibFrontier.Computability.Complexity.Classes.NP.TruthTable
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.Time.Subexp
import CslibFrontier.Computability.Complexity.Reduction.BitHard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Rpow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.NumberTheory.Bertrand

/-!
# Restricted-model Kabanets–Impagliazzo steps for unrestricted-constant `ℤ`-circuits

This module provides restricted-model intermediate steps, after [KabanetsImpagliazzo2004] and the
2007-01-08 web draft [AroraBarak07], and not the full cited theorems (#16470 and #891 remain open;
these declarations are not yet registered in `CslibFrontierResults`). They extend the
division-free bounded-bit-size results of
`CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo` to unrestricted-constant
division-free integer arithmetic circuits—Valiant's class `VP ℤ` and its subexponential-gate-count
counterpart `PolynomialFamily.HasSubexpSizeCircuits`—via large-prime modular identity testing
(`ModPIT`).

## Proof idea

A circuit `c` in `VP ℤ` (or with subexponential gate count) may contain arbitrarily large integer
constants whose binary encodings are far larger than `c.size`. However, for any prime `p`, the
canonical reduction `ℤ →+* ZMod p` is a total ring homomorphism, so replacing every constant `z`
by `z % p` (`reduceIntCircuitMod`) preserves the gate count and the formal polynomial modulo `p`
while capping every constant's magnitude below `p`
(`length_encIntArithCode_reduceIntCircuitMod_le`).

To certify bit `i` of `ZeroOnePermanent A` for an `m`-row Boolean table `A`, given a chain
`c 0, …, c m` of integer circuits of size at most `S` computing the generic permanents:

1. By Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`), choose a prime `p` in
   `(2 ^ E, 2 ^ (E + 1)]` with `E = m * m + (S + (m + 1) * (S + 2) + 4) + 1`. Then `p` exceeds
   `2 ^ (m * m + 1) > ZeroOnePermanent A`, exceeds `2 ^ (s_k + 1)` for every Laplace-check circuit
   of the reduced chain, and has only `O((m + S + 1) ^ 2)` bits.
2. Guess `p` together with the raw codes of `reduceIntCircuitMod p (c k)` for `k ≤ m`; the entire
   witness has encoded length at most `512 * (m + S + 1) ^ 4`, independent of the original
   constants' bit lengths.
3. Verify `2 ^ (m * m + 1) ≤ p`, well-formedness of all `m + 1` codes, and bit `i` of candidate
   `m` evaluated on `A` modulo `p` (`ChainCode.chainBit`), and query `ModPIT` conjunctively on all
   `m + 1` Laplace-expansion checks (`laplaceBaseCode`, `laplaceStepCode`). Because
   `forall_polynomial_laplaceCheck_eq_zero_iff` holds over every commutative ring (in particular
   `ZMod p`), membership of all `m + 1` checks in `ModPIT` certifies both primality of `p` and
   `C k ≡ perm_k (mod p)` for every `k ≤ m`, recovering `ZeroOnePermanent A` exactly.
4. The resulting `NP ∩ coNP` bound for `bitGraph encBoolTable ZeroOnePermanent` feeds
   `PWithOracle_bitGraph_zeroOnePermanent_subset_of_ModPIT`, while plugging the two
   `NSUBEXP ∩ coNSUBEXP` bounds into `exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP` (and
   combining with `image_ModPIT_mem_coRP` and `polyTimeReducible_image`) yields the
   restricted-model unrestricted-constant disjunction steps under `ModPIT ∈ NSUBEXP`,
   `ModPIT ∈ NP`, `coRP ⊆ NSUBEXP`, `coRP ⊆ NP`, and `BPP = P`.

## Scope and limitations

* **Exact identity-testing hypothesis (`ModPIT`, not `IntPIT`).** The direct identity-testing
  hypotheses here are on large-prime modular PIT (`ModPIT` over `ZMod p`, `2 ^ (c.size + 1) ≤ p`).
  This module does **not** claim that `IntPIT ∈ P` (or `PITInP`) over `ℤ`/`ℚ` alone implies
  `NEXP ⊄ P/poly ∨ permFamily ℤ ∉ VP ℤ`; rather, `ModPIT ∈ coRP` (`image_ModPIT_mem_coRP`) yields
  the `coRP ⊆ NSUBEXP`, `coRP ⊆ NP`, and `BPP = P` consequences unconditionally from those
  derandomization assumptions.
* **Division-free `ℤ`-circuits and 0/1 permanent oracle.** Constants are arbitrary integers (not
  arbitrary rationals with unboundedly large denominators, which could be divisible by every small
  prime), circuits are division-free (`arithSignature ℤ`), and the verification theorems target
  `bitGraph encBoolTable ZeroOnePermanent`. While
  `CslibFrontier.Computability.Circuit.Arithmetic.Permanent.IntVerification` covers the
  length-delimited signed `IntPermanent` bit graph under `IntPIT` and bounded bit size, the
  unrestricted-`VP ℤ` `IntPermanent` bridge, word-returning `PWithFunctionOracle` permanent
  oracles, unrestricted `VP ℤ` from `IntPIT`/`PIT` alone, and unrestricted-constant circuits
  with division (`VPDiv ℚ` / `AlgP/poly`; encoded-bit-size rational circuits with division live in
  `CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Division`) remain open under
  #16470 and #891.
* **Independence from `Separation/*`.** This module does not import any
  `Circuit/Arithmetic/Separation/*` module (directly or transitively).

## Main definitions

* `Cslib.Circuits.Arithmetic.PolynomialFamily.HasSubexpSizeCircuits`: division-free arithmetic
  circuits of gate count `2 ^ n ^ o(1)` with unrestricted scalar constants.
* `Cslib.Circuits.Arithmetic.reduceIntCircuitMod`: replace every integer constant gate `z` by
  `z % p`.

## Main results

* `Cslib.Circuits.Arithmetic.VP.hasSubexpSizeCircuits`,
  `Cslib.Circuits.Arithmetic.PolynomialFamily.HasSubexpBitSizeIntCircuits.hasSubexpSizeCircuits`:
  `VP K` and `HasSubexpBitSizeIntCircuits` both imply `HasSubexpSizeCircuits`.
* `Cslib.Circuits.Arithmetic.map_polynomial_reduceIntCircuitMod`,
  `Cslib.Circuits.Arithmetic.length_encIntArithCode_reduceIntCircuitMod_le`: modular constant
  reduction preserves the formal polynomial modulo `p` and bounds encoded code length solely in
  terms of `n`, `m`, `c.size`, and the bit width of `p`.
* `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NP_of_ModPIT`,
  `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_coNP_of_ModPIT`,
  `Cslib.Circuits.Arithmetic.PWithOracle_bitGraph_zeroOnePermanent_subset_of_ModPIT`: under
  `ModPIT ∈ NP encModPIT` and `permFamily ℤ ∈ VP ℤ`, the 0/1 permanent bit graph lies in
  `NP ∩ coNP` and `P` with that oracle lies in `NP ∩ coNP`.
* `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP`,
  `Cslib.Circuits.Arithmetic.compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP`:
  under `ModPIT ∈ NSUBEXP encModPIT` and `permFamily ℤ ∈ VP ℤ`, the 0/1 permanent bit graph and its
  complement lie in `NSUBEXP`.
* `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits`,
  `Cslib.Circuits.Arithmetic.compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits`:
  under `ModPIT ∈ NP encModPIT` and `(permFamily ℤ).HasSubexpSizeCircuits`, the 0/1 permanent bit
  graph and its complement lie in `NSUBEXP`.
* `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_VP_of_ModPIT_mem_NSUBEXP`,
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_VP_of_coRP_subset_NSUBEXP`,
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_VP_of_BPP_eq_P`: restricted-model intermediate
  steps (division-free `ℤ`-circuits) yielding `NEXP ⊄ P/poly ∨ permFamily ℤ ∉ VP ℤ`.
* `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_subexp_of_ModPIT_mem_NP`,
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_subexp_of_coRP_subset_NP`,
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_subexp_of_BPP_eq_P`: restricted-model
  intermediate steps (division-free `ℤ`-circuits) yielding
  `NEXP ⊄ P/poly ∨ ¬ (permFamily ℤ).HasSubexpSizeCircuits`.

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving Circuit
  Lower Bounds*][KabanetsImpagliazzo2004]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, draft of
  2007-01-08][AroraBarak07]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Complexity Cslib.Circuits.Boolean MvPolynomial Filter _root_.Turing.MultiTapeTM ChainCode

universe u

/-! ### Subexponential-size arithmetic circuits with unrestricted constants -/

/-- The polynomials of `f` are computed by division-free arithmetic circuits over `K` of gate
count `2 ^ n ^ o(1)`, with no bound on the bit length or size of the scalar constants: for every
`ε > 0`, `(c n).size` is eventually at most `2 ^ ⌈n ^ ε⌉`. One nonuniform choice of circuits
serves every `ε`. -/
@[expose] def PolynomialFamily.HasSubexpSizeCircuits {K : Type u} [CommSemiring K]
    (f : PolynomialFamily K) : Prop :=
  ∃ c : ∀ n, Circuit (arithSignature K) (f.vars n) 1,
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (c n).size ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊) ∧
      ∀ n, (c n).polynomial 0 = f.poly n

/-- Every family in `VP K` has subexponential-size division-free arithmetic circuits over `K`. -/
theorem VP.hasSubexpSizeCircuits {K : Type u} [CommSemiring K] {f : PolynomialFamily K}
    (hf : f ∈ VP K) : f.HasSubexpSizeCircuits :=
  let ⟨_, c, hc, hpoly⟩ := hf
  ⟨c, fun _ hε => hc.eventually_le_two_pow_ceil_rpow hε, hpoly⟩

/-- Subexponential encoded bit size implies subexponential gate count, since `encIntArithCircuit`
charges at least one bit per gate. -/
theorem PolynomialFamily.HasSubexpBitSizeIntCircuits.hasSubexpSizeCircuits
    {f : PolynomialFamily ℤ} (hf : f.HasSubexpBitSizeIntCircuits) : f.HasSubexpSizeCircuits :=
  let ⟨c, hc, hpoly⟩ := hf
  ⟨c, fun ε hε => (hc ε hε).mono fun n hn =>
    (Circuit.size_le_length_encCircuit (σ := arithSignature ℤ) (ArithOp.encoding encIntBin)
      (⟨f.vars n, c n⟩ : Σ m, Circuit (arithSignature ℤ) m 1)).trans hn,
    hpoly⟩

/-! ### Reducing integer circuit constants modulo `p` -/

/-- Replace every constant gate `z : ℤ` of an integer arithmetic circuit by its canonical residue
`z % p`, leaving all addition and multiplication gates and wires unchanged. -/
@[expose] def reduceIntCircuitMod (p : ℕ) {n m : ℕ} (c : Circuit (arithSignature ℤ) n m) :
    Circuit (arithSignature ℤ) n m :=
  c.mapOp (ArithOp.map fun z : ℤ => z % (p : ℤ))

/-- Reducing constants modulo `p` preserves the number of gates. -/
@[simp] theorem size_reduceIntCircuitMod (p : ℕ) {n m : ℕ}
    (c : Circuit (arithSignature ℤ) n m) :
    (reduceIntCircuitMod p c).size = c.size :=
  Circuit.size_mapOp _

/-- Reducing constants modulo `p` preserves every output polynomial after reducing coefficients into
`ZMod p`. -/
theorem map_polynomial_reduceIntCircuitMod (p : ℕ) {n m : ℕ}
    (c : Circuit (arithSignature ℤ) n m) (j : Fin m) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) ((reduceIntCircuitMod p c).polynomial j) =
      MvPolynomial.map (Int.castRingHom (ZMod p)) (c.polynomial j) := by
  rw [← Circuit.polynomial_mapOp_ringHom, reduceIntCircuitMod, ← Circuit.mapOp_comp,
    ArithOp.map_comp, ← Circuit.polynomial_mapOp_ringHom]
  have hfn : (Int.castRingHom (ZMod p) ∘ fun z : ℤ => z % (p : ℤ)) =
      (Int.castRingHom (ZMod p) : ℤ → ZMod p) :=
    funext fun z => ZMod.intCast_mod z p
  rw [hfn]

/-- For `0 < p ≤ 2 ^ W`, the raw binary encoding of `reduceIntCircuitMod p c` is bounded solely in
terms of `n`, `m`, `c.size`, and `W`, with no dependence on the original constants of `c`. -/
theorem length_encIntArithCode_reduceIntCircuitMod_le {p n m W : ℕ} (hp : 0 < p) (hpW : p ≤ 2 ^ W)
    (c : Circuit (arithSignature ℤ) n m) :
    (encIntArithCode (reduceIntCircuitMod p c).code).length ≤
      2 * (c.size * (2 * (2 * (W + 2) + 1 + 2 * (2 * (n + c.size) + 1)) + 1)) + 1 +
        m * (2 * (n + c.size) + 1) := by
  have hop : ∀ g ∈ (reduceIntCircuitMod p c).code.1,
      (ArithOp.encoding encIntBin g.1).length ≤ W + 2 := by
    intro g hg
    rw [reduceIntCircuitMod, Circuit.code_mapOp] at hg
    obtain ⟨⟨op, _⟩, -, rfl⟩ := List.mem_map.mp hg
    cases op with
    | add => change (encSum encBool encIntBin (.inl false)).length ≤ W + 2; simp
    | mul => change (encSum encBool encIntBin (.inl true)).length ≤ W + 2; simp
    | const z =>
      change (encSum encBool encIntBin (.inr (z % (p : ℤ)))).length ≤ W + 2
      have h0 : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z (by omega)
      have hlt : z % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos z (by omega)
      have hsz : (z % (p : ℤ)).natAbs.size ≤ W := Nat.size_le.mpr (by omega)
      enc_len [length_encIntBin]
  have hwire : ∀ w : Wire n (reduceIntCircuitMod p c).size,
      (encNat w.toNat).length ≤ n + c.size := fun w =>
    (length_encNat_le_self _).trans (by simpa only [size_reduceIntCircuitMod] using w.toNat_lt.le)
  simpa only [size_reduceIntCircuitMod] using
    length_encCode_le encIntBin (reduceIntCircuitMod p c) hop hwire

/-! ### Modular Laplace-expansion check and 0/1-table evaluation -/

/-- Witness for modular permanent verification: a prime modulus `modulus` together with raw
integer circuit codes `codes` for dimensions `0, …, m`. -/
private structure ModWitness where
  modulus : ℕ
  codes : List IntArithCode

/-- Binary encoding of `ModWitness`; its encoded words match
`encProd encNat (encList encIntArithCode)`. -/
private enc_structure encModWitness : ModWitness where
  modulus : encNat,
  codes : (encList encIntArithCode)

private abbrev encPermInst : (List (List Bool) × ℕ) ↪ List Bool :=
  encProd encBoolTable encNat

/-- Mapping coefficients of a Laplace check circuit along a ring homomorphism agrees with forming
the Laplace check of the coefficient-mapped chain. -/
private theorem map_polynomial_laplaceCheck {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m : ℕ} (C : (k : Fin (m + 1)) → Circuit (arithSignature R) (k * k) 1) (k : Fin (m + 1)) :
    MvPolynomial.map φ ((laplaceCheck C k).polynomial 0) =
      (laplaceCheck (fun j => (C j).mapOp (ArithOp.map φ)) k).polynomial 0 := by
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [laplaceCheck_zero, polynomial_laplaceBaseCircuit, map_sub, map_one,
      Circuit.polynomial_mapOp_ringHom]
  · simp only [laplaceCheck_succ, polynomial_laplaceStepCircuit, map_sub, map_sum, map_mul,
      Circuit.polynomial_mapOp_ringHom]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.map_rename]
    simp [genericMatrix]

/-- Every Laplace check of an integer chain vanishes modulo `p` iff every circuit in the chain
computes the generic permanent modulo `p`. -/
private theorem forall_map_laplaceCheck_eq_zero_iff (p : ℕ) {m : ℕ}
    (C : (k : Fin (m + 1)) → Circuit (arithSignature ℤ) (k * k) 1) :
    (∀ k, MvPolynomial.map (Int.castRingHom (ZMod p)) ((laplaceCheck C k).polynomial 0) = 0) ↔
      ∀ k, MvPolynomial.map (Int.castRingHom (ZMod p)) ((C k).polynomial 0) =
        (genericMatrix (ZMod p) k).permanent := by
  simp_rw [map_polynomial_laplaceCheck (Int.castRingHom (ZMod p)) C]
  rw [forall_polynomial_laplaceCheck_eq_zero_iff]
  simp_rw [Circuit.polynomial_mapOp_ringHom]

/-- Uniform gate-count bound on every Laplace-check circuit of a chain of circuits of size `≤ S`. -/
private theorem size_laplaceCheck_le {m S : ℕ}
    {C : (k : Fin (m + 1)) → Circuit (arithSignature ℤ) (k * k) 1}
    (hS : ∀ k, (C k).size ≤ S) (k : Fin (m + 1)) :
    (laplaceCheck C k).size ≤ S + (m + 1) * (S + 2) + 4 := by
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [laplaceCheck_zero, size_laplaceBaseCircuit]
    have h0 := hS 0
    omega
  · rw [laplaceCheck_succ, size_laplaceStepCircuit]
    have h1 := hS j.castSucc
    have h2 := hS j.succ
    have hj : j.val + 1 ≤ m + 1 := by omega
    have hmul : (j.val + 1) * ((C j.castSucc).size + 2) ≤ (m + 1) * (S + 2) :=
      Nat.mul_le_mul hj (by omega)
    omega

/-! ### Polynomial-time modular verification -/

private def modGuard (b : Bool) : (List (List Bool) × ℕ) × ModWitness → Bool
  | (x, w) =>
    decide (2 ^ (x.1.length * x.1.length + 1) ≤ w.modulus) &&
      (chainValid x.1.length w.codes && (chainBit w.modulus x w.codes == b))

private def modChecksHold : Set ((List (List Bool) × ℕ) × ModWitness) :=
  {y | ∀ k < y.1.1.length + 1,
    ({ modulus := y.2.modulus, circuit := laplaceQuery y.2.codes k } : ModPITInstance) ∈ ModPIT}

private def modCertified (b : Bool) : Set ((List (List Bool) × ℕ) × ModWitness) :=
  {y | modGuard b y = true ∧ y ∈ modChecksHold}

section PolyTime

open ComputableInPolyTime

private theorem computableInPolyTime_modGuard (b : Bool) :
    ComputableInPolyTime (modGuard b) (encProd encPermInst encModWitness) encBool := by
  let encIn := encProd encPermInst encModWitness
  have _ := computableInPolyTime_tableMod (encγ := encIn)
    (A := fun y : (List (List Bool) × ℕ) × ModWitness => y.1.1) (by polytime)
  have _ := computableInPolyTime_chainValid (encγ := encIn)
    (m := fun y : (List (List Bool) × ℕ) × ModWitness => y.1.1.length)
    (codes := fun y => y.2.codes) (by polytime) (by polytime)
  have _ := computableInPolyTime_chainBit (encγ := encIn)
    (p := fun y : (List (List Bool) × ℕ) × ModWitness => y.2.modulus)
    (x := fun y : (List (List Bool) × ℕ) × ModWitness => y.1)
    (codes := fun y => y.2.codes) (by polytime) (by polytime) (by polytime)
  polytime [modGuard]

private theorem modChecksHold_ctt :
    PolyTimeCTTReducible (encProd encPermInst encModWitness) encModPIT modChecksHold ModPIT := by
  let encQ := encProd (encProd encPermInst encModWitness) encUnary
  refine ⟨fun y => y.1.1.length + 1,
    fun q => { modulus := q.1.2.modulus, circuit := laplaceQuery q.1.2.codes q.2 },
    ⟨by polytime, ?_⟩, fun _ => Iff.rfl⟩
  have _ := computableInPolyTime_laplaceQuery (encγ := encQ)
    (k := fun q : ((List (List Bool) × ℕ) × ModWitness) × ℕ => q.2)
    (codes := fun q => q.1.2.codes) (by polytime) (by polytime)
  polytime

private def decoderModWitness : Decoder encModWitness where
  decode w :=
    let p := (Decoder.nat.pair (Decoder.list intCodeDecoder)).decode w
    { modulus := p.1, codes := p.2 }
  decode_enc mw := by
    rw [encModWitness_apply, encModWitnessFields,
      (Decoder.nat.pair (Decoder.list intCodeDecoder)).decode_enc]
  computable := by
    obtain ⟨_, _, hd⟩ := (Decoder.nat.pair (Decoder.list intCodeDecoder)).computable
    exact (hd.computableInPolyTime.of_enc_eq fun _ => rfl).exists_degree

end PolyTime

/-! ### Soundness, completeness, and constant-independent witness-length bound -/

private theorem modCertified_sound {b : Bool} {x : List (List Bool) × ℕ} {w : ModWitness}
    (h : (x, w) ∈ modCertified b) : (ZeroOnePermanent x.1).testBit x.2 = b := by
  rcases x with ⟨A, i⟩
  rcases w with ⟨p, codes⟩
  obtain ⟨hguard, hchecks⟩ := h
  simp only [modGuard, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hguard
  obtain ⟨hp, hvalid, hbit⟩ := hguard
  let C := validatedChainCircuit codes hvalid
  have hzero (k : Fin (A.length + 1)) :
      MvPolynomial.map (Int.castRingHom (ZMod p)) ((laplaceCheck C k).polynomial 0) = 0 := by
    have hk := hchecks k k.isLt
    rw [laplaceQuery_eq_laplaceCheck hvalid k, mem_ModPIT] at hk
    exact hk.2.2
  have hlast := (forall_map_laplaceCheck_eq_zero_iff p C).mp hzero (Fin.last A.length)
  rw [chainBit_eq_testBit_of_map_eq p (A, i) codes (C (Fin.last A.length))
    (chainCircuit_eq_some_validated hvalid (Fin.last A.length)) hp
    (hlast.trans (map_permanent_genericMatrix (Int.castRingHom (ZMod p)) _).symm)] at hbit
  exact hbit

/-- Encoded length of `(p, [reduceIntCircuitMod p (c 0), …, reduceIntCircuitMod p (c m)])` for
`0 < p ≤ 2 ^ (E + 1)` with `E = m * m + (S + (m + 1) * (S + 2) + 4) + 1` and `(c k).size ≤ S`. -/
private theorem length_encModWitness_le {m S p : ℕ}
    {c : ∀ k, Circuit (arithSignature ℤ) (k * k) 1}
    (hS : ∀ k ≤ m, (c k).size ≤ S) (hp0 : 0 < p)
    (hp_le : p ≤ 2 ^ (m * m + (S + (m + 1) * (S + 2) + 4) + 1 + 1)) :
    (encModWitness
      ⟨p, (List.range (m + 1)).map fun k => (reduceIntCircuitMod p (c k)).code⟩).length ≤
      512 * (m + S + 1) ^ 4 := by
  set T := m + S + 1
  set E := m * m + (S + (m + 1) * (S + 2) + 4) + 1
  have hT1 : 1 ≤ T := by omega
  have hT2 : T ≤ T ^ 2 := by nlinarith
  have hT3 : T ^ 2 ≤ T ^ 3 := by nlinarith
  have hT4 : T ^ 3 ≤ T ^ 4 := by nlinarith
  have hE : E ≤ 9 * T ^ 2 := by dsimp only [E, T]; nlinarith
  have helem : ∀ e ∈ (List.range (m + 1)).map (fun k => (reduceIntCircuitMod p (c k)).code),
      (encIntArithCode e).length ≤ 148 * T ^ 3 := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
    have hck : (c k).size ≤ S := hS k hkm
    have hraw := length_encIntArithCode_reduceIntCircuitMod_le hp0 hp_le (c k)
    have hkT : k ≤ T := by omega
    have hcT : (c k).size ≤ T := by omega
    have hkk : k * k + (c k).size ≤ 2 * T ^ 2 := by nlinarith
    have hinner : 2 * (2 * (E + 1 + 2) + 1 + 2 * (2 * (k * k + (c k).size) + 1)) + 1 ≤
        71 * T ^ 2 := by nlinarith
    have hprod : (c k).size * (2 * (2 * (E + 1 + 2) + 1 +
        2 * (2 * (k * k + (c k).size) + 1)) + 1) ≤ T * (71 * T ^ 2) :=
      Nat.mul_le_mul (by omega) hinner
    have hT3eq : T * (71 * T ^ 2) = 71 * T ^ 3 := by ring
    nlinarith
  have hlist := length_encList_le_mul encIntArithCode (n := m + 1) (by simp) helem
  have hlist' : (m + 1) * (2 * (148 * T ^ 3) + 1) ≤ 297 * T ^ 4 := by
    have h1 : 2 * (148 * T ^ 3) + 1 ≤ 297 * T ^ 3 := by nlinarith
    calc (m + 1) * (2 * (148 * T ^ 3) + 1) ≤ T * (297 * T ^ 3) :=
          Nat.mul_le_mul (by omega) h1
      _ = 297 * T ^ 4 := by ring
  have hp_len : (encNat p).length ≤ E + 2 :=
    length_encNat_le_of_lt_two_pow
      (hp_le.trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two (by omega)))
  rw [encModWitness_apply, encModWitnessFields, length_encProd]
  nlinarith

/-- Completeness with a constant-independent witness-length bound: any chain of integer circuits
computing the generic permanents of size at most `S` up to dimension `A.length` yields a modular
certificate of encoded length at most `512 * (A.length + S + 1) ^ 4`. -/
private theorem exists_modWitness {b : Bool} {c : ∀ k, Circuit (arithSignature ℤ) (k * k) 1}
    (hc : ∀ k, (c k).polynomial 0 = (genericMatrix ℤ k).permanent)
    {x : List (List Bool) × ℕ} {S : ℕ} (hS : ∀ k ≤ x.1.length, (c k).size ≤ S)
    (hx : (ZeroOnePermanent x.1).testBit x.2 = b) :
    ∃ w : ModWitness, (x, w) ∈ modCertified b ∧
      (encModWitness w).length ≤ 512 * (x.1.length + S + 1) ^ 4 := by
  rcases x with ⟨A, i⟩
  let m := A.length
  set Schk := S + (m + 1) * (S + 2) + 4
  set E := m * m + Schk + 1
  obtain ⟨p, hp, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ E) (by positivity)
  have hp_le' : p ≤ 2 ^ (E + 1) := by rwa [pow_succ']
  let rC : (k : Fin (m + 1)) → Circuit (arithSignature ℤ) (k * k) 1 :=
    fun k => reduceIntCircuitMod p (c k)
  let codes := (List.range (m + 1)).map fun k => (reduceIntCircuitMod p (c k)).code
  have hcand (k : Fin (m + 1)) : chainCircuit codes k = some (rC k) := by
    have hklt : k.val < codes.length := by simpa [codes] using k.isLt
    have hget : codes[k.val]'hklt = (rC k).code := by
      simp only [codes, List.getElem_map]
      exact congrArg (fun j => (reduceIntCircuitMod p (c j)).code) (List.getElem_range _)
    rw [chainCircuit, List.getD_eq_getElem _ _ hklt, hget, Circuit.ofCode_code]
  have hvalid : chainValid m codes = true :=
    chainValid_eq_true_iff.mpr fun k hk => by rw [hcand ⟨k, hk⟩]; rfl
  have hval : validatedChainCircuit codes hvalid = rC :=
    funext fun k => Option.some.inj
      ((chainCircuit_eq_some_validated hvalid k).symm.trans (hcand k))
  have hrC_poly (k : Fin (m + 1)) :
      MvPolynomial.map (Int.castRingHom (ZMod p)) ((rC k).polynomial 0) =
        (genericMatrix (ZMod p) k).permanent := by
    rw [map_polynomial_reduceIntCircuitMod, hc k, map_permanent_genericMatrix]
  have hpm : 2 ^ (m * m + 1) ≤ p :=
    (Nat.pow_le_pow_right two_pos (by omega)).trans hp_gt.le
  refine ⟨{ modulus := p, codes := codes }, ⟨?_, ?_⟩, length_encModWitness_le hS hp.pos hp_le'⟩
  · simp only [modGuard, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨hpm, hvalid, ?_⟩
    rw [chainBit_eq_testBit_of_map_eq p (A, i) codes (rC (Fin.last m)) (hcand (Fin.last m)) hpm
      ((hrC_poly (Fin.last m)).trans
        (map_permanent_genericMatrix (Int.castRingHom (ZMod p)) _).symm)]
    exact hx
  · intro k hk
    rw [laplaceQuery_eq_laplaceCheck hvalid ⟨k, hk⟩, hval, mem_ModPIT]
    have hsz : (laplaceCheck rC ⟨k, hk⟩).size ≤ Schk :=
      size_laplaceCheck_le (fun j => by
        simpa only [rC, size_reduceIntCircuitMod] using hS j (Nat.lt_succ_iff.mp j.isLt)) ⟨k, hk⟩
    exact ⟨hp, (Nat.pow_le_pow_right two_pos (by omega)).trans hp_gt.le,
      (forall_map_laplaceCheck_eq_zero_iff p rC).mpr hrC_poly ⟨k, hk⟩⟩

private theorem length_fst_le_encPermInst (x : List (List Bool) × ℕ) :
    x.1.length ≤ (encPermInst x).length :=
  (length_le_length_encList (encList encBool) x.1).trans
    (by enc_len [encPermInst, encBoolTable])

private theorem setOf_testBit_eq_exists_modCertified
    {c : ∀ k, Circuit (arithSignature ℤ) (k * k) 1} {B d : ℕ}
    (hB : ∀ k, (c k).size ≤ B * (k + 1) ^ d)
    (hc : ∀ k, (c k).polynomial 0 = (genericMatrix ℤ k).permanent) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} =
      {x | ∃ w : ModWitness, (encModWitness w).length ≤
        (512 * (Polynomial.X + Polynomial.C B * (Polynomial.X + 1) ^ d + 1) ^ 4).eval
          (encPermInst x).length ∧ (x, w) ∈ modCertified b} := by
  ext x
  refine ⟨fun hx => ?_, fun ⟨_, _, hw⟩ => modCertified_sound hw⟩
  have hS : ∀ k ≤ x.1.length, (c k).size ≤ B * (x.1.length + 1) ^ d := fun k hk =>
    (hB k).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right hk 1) d))
  obtain ⟨w, hw, hlen⟩ := exists_modWitness hc hS hx
  refine ⟨w, hlen.trans ?_, hw⟩
  have hm := length_fst_le_encPermInst x
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  gcongr

/-! ### Permanent verification from `ModPIT` and unrestricted-constant `ℤ`-circuits -/

private theorem setOf_testBit_mem_NP_of_ModPIT (hPIT : ModPIT ∈ NP encModPIT)
    (hperm : permFamily ℤ ∈ VP ℤ) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} ∈ NP encPermInst := by
  obtain ⟨-, c, hbound, hc⟩ := hperm
  obtain ⟨B, d, hB⟩ := polynomiallyBounded_iff_le.mp hbound
  have hcert : modCertified b ∈ NP (encProd encPermInst encModWitness) :=
    mem_NP_of_guard (computableInPolyTime_modGuard b) (modChecksHold_ctt.mem_NP hPIT)
      fun _ => Iff.rfl
  rw [setOf_testBit_eq_exists_modCertified hB hc b]
  exact mem_NP_setOf_exists_mem decoderModWitness hcert _

/-- Restricted-model intermediate step (a step of [KabanetsImpagliazzo2004] and [AroraBarak07], not
the full cited result; #16470 and #891 remain open): if large-prime `ModPIT ∈ NP encModPIT` (not
`IntPIT`) and `permFamily ℤ ∈ VP ℤ` (division-free `ℤ`-circuits with unrestricted integer
constants), then the 0/1 permanent bit graph lies in `NP encBits`. -/
theorem bitGraph_zeroOnePermanent_mem_NP_of_ModPIT (hPIT : ModPIT ∈ NP encModPIT)
    (hperm : permFamily ℤ ∈ VP ℤ) :
    bitGraph encBoolTable ZeroOnePermanent ∈ NP encBits :=
  mem_NP_image decoderBoolTableNat (setOf_testBit_mem_NP_of_ModPIT hPIT hperm true)

/-- Restricted-model intermediate step (a step of [KabanetsImpagliazzo2004] and [AroraBarak07], not
the full cited result; #16470 and #891 remain open): under large-prime `ModPIT ∈ NP encModPIT` (not
`IntPIT`) and `permFamily ℤ ∈ VP ℤ` (division-free `ℤ`-circuits with unrestricted integer
constants), the 0/1 permanent bit graph lies in `coNP encBits`. -/
theorem bitGraph_zeroOnePermanent_mem_coNP_of_ModPIT (hPIT : ModPIT ∈ NP encModPIT)
    (hperm : permFamily ℤ ∈ VP ℤ) :
    bitGraph encBoolTable ZeroOnePermanent ∈ coNP encBits :=
  bitGraph_zeroOnePermanent_mem_coNP_of_false_mem_NP
    (setOf_testBit_mem_NP_of_ModPIT hPIT hperm false)

/-- Restricted-model intermediate step (a step of [KabanetsImpagliazzo2004] and [AroraBarak07], not
the full cited result; #16470 and #891 remain open): if large-prime `ModPIT ∈ NP encModPIT` (not
`IntPIT`) and `permFamily ℤ ∈ VP ℤ` (division-free `ℤ`-circuits with unrestricted integer
constants), then every problem decided in polynomial time with oracle
`bitGraph encBoolTable ZeroOnePermanent` lies in `NP ∩ coNP`. Unlike `Permanent.IntVerification`
(which covers the delimited signed `IntPermanent` bit graph under `IntPIT` and bounded bit size),
this targets the 0/1 permanent bit graph; unrestricted-`VP ℤ` `IntPermanent`, word-returning
`PWithFunctionOracle`, and division gates remain open. -/
theorem PWithOracle_bitGraph_zeroOnePermanent_subset_of_ModPIT (hPIT : ModPIT ∈ NP encModPIT)
    (hperm : permFamily ℤ ∈ VP ℤ) {α : Type} (enc : α ↪ List Bool) :
    PWithOracle (bitGraph encBoolTable ZeroOnePermanent) enc ⊆ NP enc ∩ coNP enc :=
  PWithOracle_subset_NP_inter_coNP (bitGraph_zeroOnePermanent_mem_NP_of_ModPIT hPIT hperm)
    (bitGraph_zeroOnePermanent_mem_coNP_of_ModPIT hPIT hperm)

private theorem setOf_testBit_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP
    (hPIT : ModPIT ∈ NSUBEXP encModPIT) (hperm : permFamily ℤ ∈ VP ℤ) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} ∈ NSUBEXP encPermInst := by
  obtain ⟨-, c, hbound, hc⟩ := hperm
  obtain ⟨B, d, hB⟩ := polynomiallyBounded_iff_le.mp hbound
  have hcert : modCertified b ∈ NSUBEXP (encProd encPermInst encModWitness) :=
    mem_NSUBEXP_of_guard (computableInPolyTime_modGuard b) (modChecksHold_ctt.mem_NSUBEXP hPIT)
      fun _ => Iff.rfl
  rw [setOf_testBit_eq_exists_modCertified hB hc b]
  exact mem_NSUBEXP_setOf_exists_mem decoderModWitness hcert _

/-- Restricted-model intermediate step (a step of [KabanetsImpagliazzo2004] and [AroraBarak07], not
the full cited result; #16470 and #891 remain open): if large-prime `ModPIT ∈ NSUBEXP encModPIT`
(not `IntPIT`) and `permFamily ℤ ∈ VP ℤ` (division-free `ℤ`-circuits with unrestricted integer
constants), then the 0/1 permanent bit graph lies in `NSUBEXP encBits`. -/
theorem bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP
    (hPIT : ModPIT ∈ NSUBEXP encModPIT) (hperm : permFamily ℤ ∈ VP ℤ) :
    bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits :=
  mem_NSUBEXP_image decoderBoolTableNat
    (setOf_testBit_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP hPIT hperm true)

/-- Restricted-model intermediate step (a step of [KabanetsImpagliazzo2004] and [AroraBarak07], not
the full cited result; #16470 and #891 remain open): under large-prime `ModPIT ∈ NSUBEXP encModPIT`
(not `IntPIT`) and `permFamily ℤ ∈ VP ℤ` (division-free `ℤ`-circuits with unrestricted integer
constants), the complement of the 0/1 permanent bit graph lies in `NSUBEXP encBits`. -/
theorem compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP
    (hPIT : ModPIT ∈ NSUBEXP encModPIT) (hperm : permFamily ℤ ∈ VP ℤ) :
    (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits := by
  refine compl_image_mem_NSUBEXP decoderBoolTableNat ?_
  convert setOf_testBit_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP hPIT hperm false using 1
  ext x; simp

private theorem setOf_testBit_mem_NSUBEXP_of_hasSubexpSizeCircuits
    (hPIT : ModPIT ∈ NP encModPIT) (hperm : (permFamily ℤ).HasSubexpSizeCircuits) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} ∈ NSUBEXP encPermInst := by
  obtain ⟨c, hsubexp, hc⟩ := hperm
  have hcert : modCertified b ∈ NP (encProd encPermInst encModWitness) :=
    mem_NP_of_guard (computableInPolyTime_modGuard b) (modChecksHold_ctt.mem_NP hPIT)
      fun _ => Iff.rfl
  refine mem_NSUBEXP_of_NP_subexp_witness decoderModWitness hcert
    (fun _ _ => modCertified_sound) fun δ hδ => ?_
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hsubexp (δ / 2) (half_pos hδ))
  let B₀ : ℕ := (Finset.range K₀).sup fun k => (c k).size
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (((show PolynomiallyBounded fun n => n + B₀ + 1 by
        fun_prop).eventually_le_two_pow_ceil_rpow (half_pos hδ)).and
      (eventually_mul_ceil_rpow_add_le_ceil_rpow (half_lt_self hδ) hδ 4 13))
  refine ⟨N₀, fun x hx hbig => ?_⟩
  set n := (encPermInst x).length
  set E := ⌈(n : ℝ) ^ (δ / 2)⌉₊
  obtain ⟨hdom, hexp⟩ := hN₀ n hbig
  have hm : x.1.length ≤ n := length_fst_le_encPermInst x
  have hS : ∀ k ≤ x.1.length, (c k).size ≤ B₀ + 2 ^ E := fun k hk => by
    by_cases hkl : K₀ ≤ k
    · have hmono : ⌈(k : ℝ) ^ (δ / 2)⌉₊ ≤ E :=
        Nat.ceil_mono (Real.rpow_le_rpow k.cast_nonneg
          (by exact_mod_cast hk.trans hm) (half_pos hδ).le)
      exact ((hK₀ k hkl).trans (Nat.pow_le_pow_right two_pos hmono)).trans (Nat.le_add_left _ _)
    · exact (Finset.le_sup (f := fun k => (c k).size) (Finset.mem_range.mpr (by omega))).trans
        (Nat.le_add_right _ _)
  obtain ⟨w, hw, hlen⟩ := exists_modWitness hc hS hx
  have hbase : x.1.length + (B₀ + 2 ^ E) + 1 ≤ 2 ^ (E + 1) := by
    change n + B₀ + 1 ≤ 2 ^ E at hdom
    rw [pow_succ]; omega
  have hpow : 512 * (x.1.length + (B₀ + 2 ^ E) + 1) ^ 4 ≤ 2 ^ (4 * E + 13) := by
    calc 512 * (x.1.length + (B₀ + 2 ^ E) + 1) ^ 4
        ≤ 2 ^ 9 * (2 ^ (E + 1)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hbase 4)
      _ = 2 ^ (4 * E + 13) := by rw [← pow_mul, ← pow_add]; congr 1; omega
  exact ⟨w, hw, hlen.trans (hpow.trans (Nat.pow_le_pow_right two_pos hexp))⟩

/-- Restricted-model intermediate step (a step of [KabanetsImpagliazzo2004] and [AroraBarak07], not
the full cited result; #16470 and #891 remain open): if large-prime `ModPIT ∈ NP encModPIT` (not
`IntPIT`) and `permFamily ℤ` has subexponential-size division-free `ℤ`-circuits with unrestricted
integer constants, then the 0/1 permanent bit graph lies in `NSUBEXP encBits`. -/
theorem bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits
    (hPIT : ModPIT ∈ NP encModPIT) (hperm : (permFamily ℤ).HasSubexpSizeCircuits) :
    bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits :=
  mem_NSUBEXP_image decoderBoolTableNat
    (setOf_testBit_mem_NSUBEXP_of_hasSubexpSizeCircuits hPIT hperm true)

/-- Restricted-model intermediate step (a step of [KabanetsImpagliazzo2004] and [AroraBarak07], not
the full cited result; #16470 and #891 remain open): under large-prime `ModPIT ∈ NP encModPIT` (not
`IntPIT`) and `(permFamily ℤ).HasSubexpSizeCircuits` (division-free `ℤ`-circuits with unrestricted
integer constants), the complement of the 0/1 permanent bit graph lies in `NSUBEXP encBits`. -/
theorem compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits
    (hPIT : ModPIT ∈ NP encModPIT) (hperm : (permFamily ℤ).HasSubexpSizeCircuits) :
    (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits := by
  refine compl_image_mem_NSUBEXP decoderBoolTableNat ?_
  convert setOf_testBit_mem_NSUBEXP_of_hasSubexpSizeCircuits hPIT hperm false using 1
  ext x; simp

/-! ### Restricted-model Kabanets–Impagliazzo steps for unrestricted-constant `ℤ`-circuits -/

/-- Restricted-model intermediate step after [KabanetsImpagliazzo2004] and [AroraBarak07], and not
the full cited theorem (#16470 and #891 remain open): for division-free `ℤ`-circuits with
unrestricted integer constants, if large-prime `ModPIT` (not `IntPIT`) lies in
`NSUBEXP encModPIT`, then either `NEXP ⊄ P/poly` or `permFamily ℤ ∉ VP ℤ`. The `IntPIT`/`PIT`-only
premise, division gates (AlgP/poly and arbitrary-denominator `ℚ`), unrestricted-`VP ℤ`
`IntPermanent` (beyond `Permanent.IntVerification`'s bounded-bit-size `IntPIT` delimited bit
graph), and word-returning `PWithFunctionOracle` bridges remain open. -/
theorem kabanets_impagliazzo_VP_of_ModPIT_mem_NSUBEXP (hPIT : ModPIT ∈ NSUBEXP encModPIT) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      permFamily ℤ ∉ VP ℤ := by
  by_cases hperm : permFamily ℤ ∈ VP ℤ
  · exact Or.inl (exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP
      (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP hPIT hperm)
      (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP hPIT hperm))
  · exact Or.inr hperm

/-- Restricted-model intermediate step after [KabanetsImpagliazzo2004] and [AroraBarak07], and not
the full cited theorem (#16470 and #891 remain open): for division-free `ℤ`-circuits with
unrestricted integer constants, if large-prime `ModPIT` (not `IntPIT`) lies in `NP encModPIT`, then
either `NEXP ⊄ P/poly` or `permFamily ℤ` has no subexponential-gate-count division-free
`ℤ`-circuits. The `IntPIT`/`PIT`-only premise, division gates (AlgP/poly and arbitrary-denominator
`ℚ`), unrestricted-`VP ℤ` `IntPermanent` (beyond `Permanent.IntVerification`'s bounded-bit-size
`IntPIT` delimited bit graph), and word-returning `PWithFunctionOracle` bridges remain open. -/
theorem kabanets_impagliazzo_subexp_of_ModPIT_mem_NP (hPIT : ModPIT ∈ NP encModPIT) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℤ).HasSubexpSizeCircuits := by
  by_cases hperm : (permFamily ℤ).HasSubexpSizeCircuits
  · exact Or.inl (exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP
      (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits hPIT hperm)
      (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits hPIT hperm))
  · exact Or.inr hperm

/-- Restricted-model intermediate step after [KabanetsImpagliazzo2004] and [AroraBarak07], and not
the full cited theorem (#16470 and #891 remain open): for division-free `ℤ`-circuits with
unrestricted integer constants (via large-prime `ModPIT`), if `coRP encBits ⊆ NSUBEXP encBits`,
then either `NEXP ⊄ P/poly` or `permFamily ℤ ∉ VP ℤ`. Division gates (AlgP/poly and
arbitrary-denominator `ℚ`), unrestricted-`VP ℤ` `IntPermanent` (beyond
`Permanent.IntVerification`'s bounded-bit-size `IntPIT` delimited bit graph), and word-returning
`PWithFunctionOracle` bridges remain open. -/
theorem kabanets_impagliazzo_VP_of_coRP_subset_NSUBEXP (h : coRP encBits ⊆ NSUBEXP encBits) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      permFamily ℤ ∉ VP ℤ :=
  kabanets_impagliazzo_VP_of_ModPIT_mem_NSUBEXP
    ((polyTimeReducible_image encModPIT ModPIT).mem_NSUBEXP (h image_ModPIT_mem_coRP))

/-- Restricted-model intermediate step after [KabanetsImpagliazzo2004] and [AroraBarak07], and not
the full cited theorem (#16470 and #891 remain open): for division-free `ℤ`-circuits with
unrestricted integer constants (via large-prime `ModPIT`), if `coRP encBits ⊆ NP encBits`, then
either `NEXP ⊄ P/poly` or `permFamily ℤ` has no subexponential-gate-count division-free
`ℤ`-circuits. Division gates (AlgP/poly and arbitrary-denominator `ℚ`), unrestricted-`VP ℤ`
`IntPermanent` (beyond `Permanent.IntVerification`'s bounded-bit-size `IntPIT` delimited bit
graph), and word-returning `PWithFunctionOracle` bridges remain open. -/
theorem kabanets_impagliazzo_subexp_of_coRP_subset_NP (h : coRP encBits ⊆ NP encBits) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℤ).HasSubexpSizeCircuits :=
  kabanets_impagliazzo_subexp_of_ModPIT_mem_NP
    ((polyTimeReducible_image encModPIT ModPIT).mem_NP (h image_ModPIT_mem_coRP))

/-- Restricted-model intermediate step after [KabanetsImpagliazzo2004] and [AroraBarak07], and not
the full cited theorem (#16470 and #891 remain open): for division-free `ℤ`-circuits with
unrestricted integer constants (via large-prime `ModPIT`), if `BPP encBits = P encBits`, then
either `NEXP ⊄ P/poly` or `permFamily ℤ` has no subexponential-gate-count division-free
`ℤ`-circuits. Division gates (AlgP/poly and arbitrary-denominator `ℚ`), unrestricted-`VP ℤ`
`IntPermanent` (beyond `Permanent.IntVerification`'s bounded-bit-size `IntPIT` delimited bit
graph), and word-returning `PWithFunctionOracle` bridges remain open. -/
theorem kabanets_impagliazzo_subexp_of_BPP_eq_P (h : BPP encBits = P encBits) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℤ).HasSubexpSizeCircuits :=
  kabanets_impagliazzo_subexp_of_coRP_subset_NP
    (coRP_subset_BPP.trans (h.subset.trans P_subset_NP))

/-- Restricted-model intermediate step after [KabanetsImpagliazzo2004] and [AroraBarak07], and not
the full cited theorem (#16470 and #891 remain open): for division-free `ℤ`-circuits with
unrestricted integer constants (via large-prime `ModPIT`), if `BPP encBits = P encBits`, then
either `NEXP ⊄ P/poly` or `permFamily ℤ ∉ VP ℤ`. Division gates (AlgP/poly and
arbitrary-denominator `ℚ`), unrestricted-`VP ℤ` `IntPermanent` (beyond
`Permanent.IntVerification`'s bounded-bit-size `IntPIT` delimited bit graph), and word-returning
`PWithFunctionOracle` bridges remain open. -/
theorem kabanets_impagliazzo_VP_of_BPP_eq_P (h : BPP encBits = P encBits) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      permFamily ℤ ∉ VP ℤ :=
  (kabanets_impagliazzo_subexp_of_BPP_eq_P h).imp_right fun hnot hvp =>
    hnot (VP.hasSubexpSizeCircuits hvp)

end Cslib.Circuits.Arithmetic
