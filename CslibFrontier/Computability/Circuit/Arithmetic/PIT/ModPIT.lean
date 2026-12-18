/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Encoding
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Encoding.Check
import CslibFrontier.Computability.Circuit.Arithmetic.PIT.CoRP
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Complexity.Classes.RP.Reduction
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Computability.Complexity.Problems.Primes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Field.ZMod

/-!
# Large-prime modular polynomial identity testing in `coRP` (intermediate step)

This module provides a restricted-model intermediate step, after [Schwartz1980], [Zippel1979],
[AKS2004], and [KabanetsImpagliazzo2004], and not a full cited theorem endpoint (#16470 and #891
remain open). It defines encoded *large-prime modular polynomial identity testing*
(`Cslib.Circuits.Arithmetic.ModPIT`) for single-output division-free integer arithmetic circuits
with prime modulus `p ≥ 2 ^ (c.size + 1)`, and proves that both `ModPIT` and its raw bit-string
image `encModPIT '' ModPIT` lie in `coRP`.

An instance is a `ModPITInstance` pairing a modulus `p : ℕ` (encoded in binary by `encNat`) with
a single-output division-free integer arithmetic circuit `c` on `n` inputs (encoded by
`encIntArithCircuit 1`), via `encModPIT` (whose encoded words match
`encProd encNat (encIntArithCircuit 1)`). It belongs to `ModPIT` when:

1. `p` is prime (`p.Prime`),
2. `2 ^ (c.size + 1) ≤ p` (the large-prime threshold), and
3. the formal output polynomial `c.polynomial 0` vanishes after reducing coefficients modulo `p`,
   i.e., `MvPolynomial.map (Int.castRingHom (ZMod p)) (c.polynomial 0) = 0`.

## Algorithm and scope

Because a circuit of `s = c.size` gates has formal total degree at most `2 ^ s`
(`Circuit.totalDegree_polynomial_le_two_pow`), the threshold `2 ^ (s + 1) ≤ p` ensures that the
first `2 ^ (s + 1)` natural numbers embed injectively into the prime field `ZMod p` as a grid of
size at least twice the degree. A single randomized trial decides `ModPITᶜ` with one-sided error
and no repetition or field-extension arithmetic:

* Check `p.Prime` deterministically in polynomial time using `Cslib.Complexity.primes_mem_P`
  ([AKS2004]) and check `2 ^ (s + 1) ≤ p` in binary; if either fails, accept (`true`, witnessing
  non-membership in `ModPIT`).
* Otherwise parse `n` blocks of `s + 1` random bits as `x ∈ {0, …, 2 ^ (s + 1) - 1} ^ n`, evaluate
  `c` modulo `p` via `intModularOutputs`, and accept when the output residue is nonzero.

On every member of `ModPIT`, every random string yields residue `0` and is rejected. On a
non-member passing the prime and size checks, Schwartz–Zippel
(`MvPolynomial.card_le_two_mul_card_filter_eval_ne_zero`) shows that at most half of the grid
points are zeros, so at least half of all random strings are accepted.

**Scope note.** `ModPIT` is distinct from `IntPIT` (for instance, the constant-`5` circuit lies in
`ModPIT` at `p = 5` while lying outside `IntPIT`), and it excludes small primes
`p < 2 ^ (c.size + 1)` (where formal and functional vanishing over `ZMod p` can diverge and direct
sampling in `ZMod p` would require an extension field). No reduction from `ModPIT` to `IntPIT` is
claimed here. This module does not import any `Circuit/Arithmetic/Separation/*` module.

## Main definitions

* `Cslib.Circuits.Arithmetic.ModPITInstance`: modular identity-testing instance pairing `modulus`
  and `circuit`.
* `Cslib.Circuits.Arithmetic.encModPIT`: binary encoding of `ModPITInstance`.
* `Cslib.Circuits.Arithmetic.ModPIT`: large-prime modular polynomial identity testing over `ZMod p`.

## Main results

* `Cslib.Circuits.Arithmetic.mem_ModPIT_iff_forall_eval_zero`: for a prime `p ≥ 2 ^ (c.size + 1)`,
  `{ modulus := p, circuit := ⟨n, c⟩ } ∈ ModPIT` iff `c` evaluates to `0` modulo `p` at every
  integer point.
* `Cslib.Circuits.Arithmetic.ModPIT_mem_coRP`: restricted-model intermediate step showing
  `ModPIT ∈ coRP encModPIT` (large primes, single-output division-free `ℤ`-circuits).
* `Cslib.Circuits.Arithmetic.image_ModPIT_mem_coRP`: restricted-model intermediate step showing
  `encModPIT '' ModPIT ∈ coRP encBits`.

## References

* [J. T. Schwartz, *Fast Probabilistic Algorithms for Verification of Polynomial
  Identities*][Schwartz1980]
* [R. Zippel, *Probabilistic Algorithms for Sparse Polynomials*][Zippel1979]
* [M. Agrawal, N. Kayal, N. Saxena, *PRIMES is in P*][AKS2004]
* [V. Kabanets, R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving Circuit
  Lower Bounds*][KabanetsImpagliazzo2004]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits Cslib.Complexity MvPolynomial Turing.MultiTapeTM ComputableInPolyTime

/-- An instance of large-prime modular polynomial identity testing (`ModPIT`), pairing a modulus
`modulus : ℕ` with a single-output division-free integer arithmetic circuit `circuit`. -/
@[ext] structure ModPITInstance where
  /-- The candidate prime modulus. -/
  modulus : ℕ
  /-- The input arity and single-output integer arithmetic circuit. -/
  circuit : Σ n, Circuit (arithSignature ℤ) n 1

/-- Binary encoding of a `ModPITInstance`: `modulus` in binary (`encNat`), framed before `circuit`
(`encIntArithCircuit 1`). Its encoded words match `encProd encNat (encIntArithCircuit 1)`. -/
enc_structure encModPIT : ModPITInstance where
  modulus : encNat,
  circuit : (encIntArithCircuit 1)

/-- **Large-prime modular polynomial identity testing (`ModPIT`)**: instances whose modulus
`q.modulus` is prime and satisfies `2 ^ (q.circuit.2.size + 1) ≤ q.modulus`, and whose formal
output polynomial reduces to `0` in `MvPolynomial (Fin q.circuit.1) (ZMod q.modulus)`. The
threshold `2 ^ (c.size + 1) ≤ p` is part of the language so that Schwartz–Zippel samples directly
in `ZMod p` without passing to a field extension. -/
@[expose] def ModPIT : Set ModPITInstance :=
  {q | q.modulus.Prime ∧ 2 ^ (q.circuit.2.size + 1) ≤ q.modulus ∧
    MvPolynomial.map (Int.castRingHom (ZMod q.modulus)) (q.circuit.2.polynomial 0) = 0}

/-- Membership in `ModPIT` unpacks to primality of `p`, the threshold `2 ^ (c.size + 1) ≤ p`, and
vanishing of `c.polynomial 0` after mapping coefficients to `ZMod p`. -/
@[simp] theorem mem_ModPIT (p : ℕ) {n : ℕ} (c : Circuit (arithSignature ℤ) n 1) :
    ({ modulus := p, circuit := ⟨n, c⟩ } : ModPITInstance) ∈ ModPIT ↔
      p.Prime ∧ 2 ^ (c.size + 1) ≤ p ∧
        MvPolynomial.map (Int.castRingHom (ZMod p)) (c.polynomial 0) = 0 :=
  Iff.rfl

/-- The reduced output polynomial of an integer circuit of `s` gates has total degree at most
`2 ^ s`. -/
private theorem totalDegree_map_polynomial_le (p : ℕ) {n : ℕ}
    (c : Circuit (arithSignature ℤ) n 1) :
    (MvPolynomial.map (Int.castRingHom (ZMod p)) (c.polynomial 0)).totalDegree ≤ 2 ^ c.size := by
  rw [← Circuit.polynomial_mapOp_ringHom]
  simpa only [Circuit.size_mapOp] using
    (c.mapOp (ArithOp.map (Int.castRingHom (ZMod p)))).totalDegree_polynomial_le_two_pow 0

/-- For a prime `p` with `2 ^ (c.size + 1) ≤ p`, `{ modulus := p, circuit := ⟨n, c⟩ }` lies in
`ModPIT` if and only if `c` evaluates to `0` modulo `p` at every integer input vector. -/
theorem mem_ModPIT_iff_forall_eval_zero {p n : ℕ} (hp : p.Prime)
    (c : Circuit (arithSignature ℤ) n 1) (hs : 2 ^ (c.size + 1) ≤ p) :
    ({ modulus := p, circuit := ⟨n, c⟩ } : ModPITInstance) ∈ ModPIT ↔
      ∀ x : Fin n → ℤ, ((c.eval (arithInterpretation ℤ) x 0 : ℤ) : ZMod p) = 0 := by
  have hfact : Fact p.Prime := ⟨hp⟩
  rw [mem_ModPIT, and_iff_right hp, and_iff_right hs]
  refine ⟨fun h x => by rw [intCast_eval_eq_eval_map, h, map_zero], fun h => ?_⟩
  by_contra hne
  have hdeg : (MvPolynomial.map (Int.castRingHom (ZMod p)) (c.polynomial 0)).totalDegree <
      (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    have hlt : 2 ^ c.size < 2 ^ (c.size + 1) :=
      Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
    exact (totalDegree_map_polynomial_le p c).trans_lt (hlt.trans_le hs)
  obtain ⟨y, -, hy⟩ :=
    Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hne hdeg
  have h0 := h fun i => ((y i).val : ℤ)
  rw [intCast_eval_eq_eval_map] at h0
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h0
  exact hy h0

/-! ### One-sided-error verifier for `ModPITᶜ` -/

/-- Single-trial verifier for `ModPITᶜ`, parameterized by a primality decider `isPrime`. It accepts
whenever `p` fails primality or `2 ^ (c.size + 1) ≤ p`, and otherwise samples `n` blocks of
`c.size + 1` bits and accepts when `c` evaluates to a nonzero residue modulo `p`. -/
private def modPITVerifier (isPrime : ℕ → Bool) :
    ModPITInstance × List Bool → Bool
  | ({ modulus := p, circuit := ⟨n, c⟩ }, r) =>
    let w := c.code.1.length + 1
    !(isPrime p && decide (2 ^ w ≤ p)) ||
      decide (1 ≤ (intModularOutputs p ((BitString.listRows n w r).map ofBits) c.code).headD 0)

private theorem computableInPolyTime_modPITVerifier {isPrime : ℕ → Bool}
    (hPrime : ComputableInPolyTime isPrime encNat encBool) :
    ComputableInPolyTime (modPITVerifier isPrime) (encProd encModPIT encBits) encBool := by
  let encIn := encProd encModPIT encBits
  have hp : ComputableInPolyTime (fun x : ModPITInstance × List Bool => x.1.modulus)
      encIn encNat := by polytime
  have hview := (Circuit.computableInPolyTime_arity_code (σ := arithSignature ℤ)
    (ArithOp.encoding encIntBin) 1).comp (by polytime :
      ComputableInPolyTime (fun x : ModPITInstance × List Bool => x.1.circuit) encIn _)
  have hw := unary_add' (length_list' hview.snd'.fst') (.const 1)
  have hguard := bool_and' (hPrime.comp hp) (binary_le' (binary_pow' (.const 2) hw) hp)
  have hxs := (ComputableInPolyTime.map bitsToNat).comp (bitsRowsWithInput hview.fst' hw (.snd _ _))
  have hout := listHeadDWithInput
    (computableInPolyTime_intModularOutputs.comp (hp.prod (hxs.prod hview.snd'))) (.const 0)
  exact (bool_or' (bool_not.comp hguard) (binary_le' (.const 1) hout)).of_enc_eq
    fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ => rfl

/-- The `i`-th sampled grid coordinate in `Fin (2 ^ w)` read from a random bit list `r`. -/
private def sampleCoord (n w : ℕ) (r : List Bool) (i : Fin n) : Fin (2 ^ w) :=
  BitString.equivFin w (BitString.block (BitString.ofList (n * w) r) i)

/-- When `p` is prime and `2 ^ (c.size + 1) ≤ p`, the verifier accepts `r` exactly when the reduced
polynomial of `c` is nonzero at the sampled grid point. -/
private theorem modPITVerifier_eq_true_iff {isPrime : ℕ → Bool}
    {p n : ℕ} (hp : p.Prime) (hpt : isPrime p = true) (c : Circuit (arithSignature ℤ) n 1)
    (hs : 2 ^ (c.size + 1) ≤ p) (r : List Bool) :
    modPITVerifier isPrime ({ modulus := p, circuit := ⟨n, c⟩ }, r) = true ↔
      MvPolynomial.eval (fun i => ((sampleCoord n (c.size + 1) r i).val : ZMod p))
        (MvPolynomial.map (Int.castRingHom (ZMod p)) (c.polynomial 0)) ≠ 0 := by
  have hne0 : NeZero p := ⟨hp.ne_zero⟩
  set w := c.size + 1
  have hrows : (BitString.listRows n w r).map ofBits =
      List.ofFn fun i => (((sampleCoord n w r i).val : ℤ) : ZMod p).val := by
    rw [BitString.listRows_eq_ofFn, List.map_ofFn]
    congr 1; funext i
    rw [Function.comp_apply, ofBits_ofFn, Int.cast_natCast,
      ZMod.val_natCast_of_lt ((sampleCoord n w r i).isLt.trans_le hs)]
    rfl
  unfold modPITVerifier
  dsimp only
  rw [Circuit.length_code_fst, show c.size + 1 = w from rfl]
  simp only [hpt, hs, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, decide_eq_true_eq]
  change 1 ≤ (intModularOutputs p ((BitString.listRows n w r).map ofBits) c.code).headD 0 ↔ _
  rw [hrows, intModularOutputs_code, List.ofFn_succ, List.ofFn_zero, List.headD_cons,
    intCast_eval_eq_eval_map]
  simp only [Int.cast_natCast, Nat.one_le_iff_ne_zero, ne_eq, ZMod.val_eq_zero]

/-- At least half of the `n * (s + 1)`-bit strings hit a non-root of a nonzero polynomial of total
degree at most `2 ^ s` over a prime field `ZMod p` with `2 ^ (s + 1) ≤ p`. -/
private theorem two_pow_le_two_mul_card_nonzeros {p n s : ℕ} (hp : p.Prime)
    (hs : 2 ^ (s + 1) ≤ p) {P : MvPolynomial (Fin n) (ZMod p)} (hP : P ≠ 0)
    (hdeg : P.totalDegree ≤ 2 ^ s) :
    2 ^ (n * (s + 1)) ≤ 2 * (Finset.univ.filter fun u : BitString (n * (s + 1)) =>
      MvPolynomial.eval (fun i => ((sampleCoord n (s + 1) (List.ofFn u) i).val : ZMod p))
        P ≠ 0).card := by
  have hfact : Fact p.Prime := ⟨hp⟩
  let g : Fin (2 ^ (s + 1)) → ZMod p := fun a => (a.val : ZMod p)
  have hg : Function.Injective g := fun a b hab => Fin.ext <| by
    simpa only [g, ZMod.val_natCast_of_lt (a.isLt.trans_le hs),
      ZMod.val_natCast_of_lt (b.isLt.trans_le hs)] using congrArg ZMod.val hab
  have hsz := MvPolynomial.card_le_two_mul_card_filter_eval_ne_zero hP hg
    (by rw [Fintype.card_fin, pow_succ']; omega)
  rw [Fintype.card_fin, ← pow_mul, mul_comm (s + 1) n] at hsz
  let ex : BitString (n * (s + 1)) ≃ (Fin n → Fin (2 ^ (s + 1))) :=
    BitString.blocksEquiv.trans (Equiv.piCongrRight fun _ => BitString.equivFin (s + 1))
  refine hsz.trans_eq (congrArg (2 * ·) (Finset.card_equiv ex.symm fun v => ?_))
  simp [sampleCoord, g, ex, BitString.ofList_ofFn]

/-- Coin-length bound for `modPITVerifier`: `L * (L + 1)` bits on an encoded instance of length
`L`. -/
private noncomputable def modPITCoinPoly : Polynomial ℕ :=
  Polynomial.X * (Polynomial.X + 1)

private theorem modPITVerifier_acceptCount_ge {isPrime : ℕ → Bool}
    (hPrime : ∀ m, m.Prime ↔ isPrime m = true)
    {q : ModPITInstance} (hq : q ∉ ModPIT) :
    2 ^ modPITCoinPoly.eval (encModPIT q).length ≤
      2 * acceptCount (modPITVerifier isPrime) q (modPITCoinPoly.eval (encModPIT q).length) := by
  rcases q with ⟨p, ⟨n, c⟩⟩
  set L := (encModPIT { modulus := p, circuit := ⟨n, c⟩ }).length
  set M := modPITCoinPoly.eval L
  by_cases hok : p.Prime ∧ 2 ^ (c.size + 1) ≤ p
  · obtain ⟨hp, hs⟩ := hok
    have hP : MvPolynomial.map (Int.castRingHom (ZMod p)) (c.polynomial 0) ≠ 0 :=
      fun h0 => hq ⟨hp, hs, h0⟩
    set w := c.size + 1
    have hcL : (encIntArithCircuit 1 ⟨n, c⟩).length ≤ L :=
      encModPIT_circuit_length_le { modulus := p, circuit := ⟨n, c⟩ }
    have hk : n * w ≤ M := by
      have hM : M = L * (L + 1) := by simp [M, modPITCoinPoly]
      rw [hM]
      exact Nat.mul_le_mul
        ((Circuit.le_length_encCircuit (σ := arithSignature ℤ) (ArithOp.encoding encIntBin)
          (⟨n, c⟩ : Σ m, Circuit (arithSignature ℤ) m 1)).trans hcL)
        (Nat.add_le_add_right ((Circuit.size_le_length_encCircuit (σ := arithSignature ℤ)
          (ArithOp.encoding encIntBin) (⟨n, c⟩ : Σ m, Circuit (arithSignature ℤ) m 1)).trans hcL)
          1)
    have htake (r : List Bool) :
        modPITVerifier isPrime ({ modulus := p, circuit := ⟨n, c⟩ }, r.take (n * w)) =
          modPITVerifier isPrime ({ modulus := p, circuit := ⟨n, c⟩ }, r) := by
      unfold modPITVerifier; dsimp only
      rw [Circuit.length_code_fst, show c.size + 1 = w from rfl, BitString.listRows_eq_ofFn,
        BitString.listRows_eq_ofFn, BitString.ofList_take]
    have hcore : 2 ^ (n * w) ≤ 2 * (Finset.univ.filter fun u : BitString (n * w) =>
        modPITVerifier isPrime ({ modulus := p, circuit := ⟨n, c⟩ }, List.ofFn u) = true).card := by
      have hnz := two_pow_le_two_mul_card_nonzeros hp hs hP (totalDegree_map_polynomial_le p c)
      rwa [Finset.filter_congr fun u _ =>
        (modPITVerifier_eq_true_iff hp ((hPrime p).mp hp) c hs (List.ofFn u)).symm] at hnz
    simpa only [one_mul, acceptCount, htake] using
      BitString.mul_two_pow_le_mul_card_filter_take (c := 1) (d := 2) hk
        (fun r => modPITVerifier isPrime ({ modulus := p, circuit := ⟨n, c⟩ }, r) = true)
        (by simpa only [one_mul] using hcore)
  · have hfalse : (isPrime p && decide (2 ^ (c.size + 1) ≤ p)) = false := by
      rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, decide_eq_true_eq, ← hPrime p]
      exact hok
    have hacc : acceptCount (modPITVerifier isPrime)
        { modulus := p, circuit := ⟨n, c⟩ } M = 2 ^ M := by
      have hall (r : List Bool) :
          modPITVerifier isPrime ({ modulus := p, circuit := ⟨n, c⟩ }, r) = true := by
        unfold modPITVerifier
        dsimp only
        rw [Circuit.length_code_fst, hfalse]
        rfl
      simp [acceptCount, hall]
    rw [hacc]
    omega

/-- Restricted-model intermediate step, after [Schwartz1980], [Zippel1979], [AKS2004], and
[KabanetsImpagliazzo2004], and not a full cited endpoint (#16470 and #891 remain open): large-prime
modular polynomial identity testing (`ModPIT`, restricted to single-output division-free
`ℤ`-circuits and prime moduli `p ≥ 2 ^ (c.size + 1)`) lies in `coRP encModPIT`. A single
Schwartz–Zippel trial in `ZMod p`, guarded by deterministic polynomial-time primality testing
(`primes_mem_P`) and the threshold `2 ^ (c.size + 1) ≤ p`, decides `ModPITᶜ` with one-sided error;
small primes, division gates, and `IntPIT` are outside this statement. -/
theorem ModPIT_mem_coRP : ModPIT ∈ coRP encModPIT := by
  obtain ⟨isPrime, hIsPrime, hPrimeIff⟩ := mem_P.mp primes_mem_P
  rw [mem_coRP]
  refine ⟨modPITCoinPoly, modPITVerifier isPrime,
    computableInPolyTime_modPITVerifier hIsPrime,
    fun q => ⟨fun hq => modPITVerifier_acceptCount_ge hPrimeIff hq, fun hq r => ?_⟩⟩
  rcases q with ⟨p, ⟨n, c⟩⟩
  have hmem : ({ modulus := p, circuit := ⟨n, c⟩ } : ModPITInstance) ∈ ModPIT := by
    simpa using hq
  obtain ⟨hp, hs, h0⟩ := hmem
  rw [← Bool.not_eq_true, modPITVerifier_eq_true_iff hp ((hPrimeIff p).mp hp) c hs, h0, map_zero,
    not_not]

/-! ### Raw bit-string image and `coRP` transfer -/

/-- A fixed non-member of `ModPIT` (modulus `0` is not prime), used as the fallback when decoding
malformed bit strings. -/
private def badModPIT : ModPITInstance :=
  { modulus := 0
    circuit := ⟨0, Circuit.oneGate (σ := arithSignature ℤ) (ArithOp.const 0) Fin.elim0⟩ }

private theorem badModPIT_notMem : badModPIT ∉ ModPIT :=
  fun h => Nat.not_prime_zero h.1

/-- Strict partial decoder for the underlying raw tuple `(p, (n, code))` of `encModPIT`. -/
private def rawModPITDecoder :
    PartialDecoder (encProd encNat (encProd encUnary encIntArithCode)) :=
  PartialDecoder.pair (.ofDecoder Decoder.nat)
    (PartialDecoder.pair (.ofDecoder Decoder.unary) partialDecoderIntCode)

/-- Decode a canonical `encModPIT` word, returning `badModPIT` on any malformed word or invalid
circuit code. -/
private def decodeModPITOrBad (w : List Bool) : ModPITInstance :=
  match rawModPITDecoder.decode w with
  | none => badModPIT
  | some (p, (n, code)) =>
    match Circuit.ofCode (σ := arithSignature ℤ) n 1 code with
    | some c => { modulus := p, circuit := ⟨n, c⟩ }
    | none => badModPIT

private abbrev RawModPITTuple : Type :=
  ℕ × (ℕ × (List (ArithOp ℤ × List ℕ) × List ℕ))

private def badRawModPIT : RawModPITTuple :=
  (0, (0, (Circuit.oneGate (σ := arithSignature ℤ) (n := 0) (ArithOp.const 0) Fin.elim0).code))

private theorem computableInPolyTime_decodeModPITOrBad :
    ComputableInPolyTime decodeModPITOrBad encBits encModPIT := by
  let encRaw := encProd encNat (encProd encUnary encIntArithCode)
  let decodeRaw (w : List Bool) : RawModPITTuple :=
    let r := (rawModPITDecoder.decode w).getD badRawModPIT
    if (Circuit.ofCode (σ := arithSignature ℤ) r.2.1 1 r.2.2).isSome then r else badRawModPIT
  have hget :
      ComputableInPolyTime (fun w => (rawModPITDecoder.decode w).getD badRawModPIT)
        encBits encRaw :=
    optionGetDWithInput rawModPITDecoder.computable (.const badRawModPIT)
  have _ :
      ComputableInPolyTime
        (fun w => (Circuit.ofCode (σ := arithSignature ℤ)
          ((rawModPITDecoder.decode w).getD badRawModPIT).2.1 1
          ((rawModPITDecoder.decode w).getD badRawModPIT).2.2).isSome)
        encBits encBool :=
    (computableInPolyTime_isSome_ofCode (eF := encIntBin)
      (n := fun r : RawModPITTuple => r.2.1)
      (m := fun _ => 1)
      (code := fun r : RawModPITTuple => r.2.2)
      (by polytime) (by polytime) (by polytime)).comp hget
  have hstep : ComputableInPolyTime decodeRaw encBits encRaw := by polytime [decodeRaw]
  refine hstep.of_enc_eq fun w => ?_
  rw [encModPIT_apply, encModPITFields]
  dsimp only [decodeModPITOrBad, decodeRaw, encRaw]
  cases hd : rawModPITDecoder.decode w with
  | none => simp [badModPIT, badRawModPIT, Circuit.encCircuit_apply]
  | some r =>
    rcases r with ⟨p, n, code⟩
    cases hof : Circuit.ofCode (σ := arithSignature ℤ) n 1 code with
    | none => simp [hof, badModPIT, badRawModPIT, Circuit.encCircuit_apply]
    | some c => simp [hof, Circuit.encCircuit_apply, Circuit.code_of_ofCode_eq_some hof]

private theorem polyTimeReducible_image_ModPIT :
    PolyTimeReducible encBits encModPIT (encModPIT '' ModPIT) ModPIT := by
  refine ⟨decodeModPITOrBad, computableInPolyTime_decodeModPITOrBad, fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨p, ⟨n, c⟩⟩, hmem, rfl⟩
    have hd :
        rawModPITDecoder.decode (encModPIT { modulus := p, circuit := ⟨n, c⟩ }) =
          some (p, (n, c.code)) := by
      rw [encModPIT_apply, encModPITFields]
      exact (rawModPITDecoder.decode_eq_some_iff _ _).mpr (by simp [Circuit.encCircuit_apply])
    simpa only [decodeModPITOrBad, hd, Circuit.ofCode_code] using hmem
  · intro hmem
    cases hd : rawModPITDecoder.decode w with
    | none =>
      simp only [decodeModPITOrBad, hd] at hmem
      exact (badModPIT_notMem hmem).elim
    | some r =>
      rcases r with ⟨p, n, code⟩
      cases hof : Circuit.ofCode (σ := arithSignature ℤ) n 1 code with
      | none =>
        simp only [decodeModPITOrBad, hd, hof] at hmem
        exact (badModPIT_notMem hmem).elim
      | some c =>
        simp only [decodeModPITOrBad, hd, hof] at hmem
        refine ⟨{ modulus := p, circuit := ⟨n, c⟩ }, hmem, ?_⟩
        have hw := (rawModPITDecoder.decode_eq_some_iff w (p, (n, code))).mp hd
        rw [encModPIT_apply, encModPITFields]
        simpa [Circuit.encCircuit_apply, Circuit.code_of_ofCode_eq_some hof] using hw

/-- Restricted-model intermediate step, after [Schwartz1980], [Zippel1979], [AKS2004], and
[KabanetsImpagliazzo2004], and not a full cited endpoint (#16470 and #891 remain open): the raw
bit-string image `encModPIT '' ModPIT` of large-prime modular PIT (single-output division-free
`ℤ`-circuits, prime `p ≥ 2 ^ (c.size + 1)`) lies in `coRP encBits`, by reducing malformed words to
a fixed non-member with modulus `0` and applying `ModPIT_mem_coRP`. -/
theorem image_ModPIT_mem_coRP : encModPIT '' ModPIT ∈ coRP encBits :=
  polyTimeReducible_image_ModPIT.mem_coRP ModPIT_mem_coRP

end Cslib.Circuits.Arithmetic
