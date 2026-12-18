/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.PolyTime.Int.ZPowMod
public import CslibFrontier.Crypto.Computational.RSACommonRoot
public import CslibFrontier.Crypto.Computational.RSAUnitInversion
public import CslibFrontier.Crypto.Computational.StrongRSA
public import CslibFrontier.Crypto.Protocols.CatalanoFioreVC
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Algebra.Group.ZPowCoprime
import CslibFrontier.Foundations.Data.Nat.ResidueSum
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Catalano–Fiore vector commitments: RSA-group instantiation, position binding, and efficiency

This module instantiates the fixed-group algebraic core of
`CslibFrontier/Crypto/Protocols/CatalanoFioreVC.lean` in `(ZMod N)ˣ` over an RSA modulus family,
certifies uniform strict polynomial-time efficiency for every scheme operation and both binding
reductions, and proves computational position binding under both standard RSA (`RSAOneWay` /
`RSAUnitOneWay`) and Strong RSA (`StrongRSA`).

## Scheme and `(ZMod N)ˣ` instantiation

Public parameters (`PublicParams`) bundle the modulus `N`, unit base `a`, prime exponents
`e₀, …, e_{q-1}`, and precomputed position generators `S_i = a ^ ∏_{j ≠ i} e_j mod N`
(`derivePublicParams`). Group elements are represented as natural numbers modulo `N` with signed
modular exponentiation `zpowMod` (computing inverses via `BinaryGcd.modInv` for negative
exponents):

* `commitMod`, `openAtMod`, `verifyMod`, `updateCommitMod`, `updateOpenMod`: executable
  natural-number implementations of commitment, opening, verification, and incremental updates.
  Every operation matches its counterpart in `Cslib.Crypto.Protocols.CatalanoFioreVC` over
  `(ZMod N)ˣ` (`natCast_commitMod`, `natCast_openAtMod`, `verifyMod_eq_true_iff_verify`), lifting
  completeness (`verifyMod_openAtMod`) and incremental update preservation
  (`updateCommitMod_commitMod`, `updateOpenMod_openAtMod`, `verifyMod_update`).
* `extractRootMod`: polynomial-time root extraction via Shamir's trick (`Cslib.Crypto.commonRoot`),
  recovering an `e_i`-th root of `a` modulo `N` from any valid equivocation at a prime position `i`
  (`extractRootMod_pow_modEq_of_prime`) and coinciding unconditionally in `(ZMod N)ˣ` with
  `CatalanoFioreVC.extractRoot` (including in the `StrongRSA` setting where `e_i` is not assumed
  coprime to `φ(N)`) (`extractRootMod_eq_extractRoot_zmod`).

## Efficiency certificates

Every deterministic scheme algorithm is certified `ComputableInPolyTime` on binary encodings
(`encNat`, `encIntBin`, `encList`, `encPublicParams`): `computableInPolyTime_derivePublicParams`,
`computableInPolyTime_commitMod`, `computableInPolyTime_openAtMod`,
`computableInPolyTime_verifyMod`, `computableInPolyTime_updateCommitMod`,
`computableInPolyTime_updateOpenMod`, and `computableInPolyTime_extractRootMod`. Both binding
reductions carry uniform strict PPT certificates (`isPPT_positionBindingToRSA` and
`isPPT_positionBindingToStrongRSA`).

## Position binding

In `positionBindingGame`, an adversary receives `(1ⁿ, pp)` drawn from `setup n` and outputs an
`Equivocation` `(C, i, m₁, m₂, Λ₁, Λ₂)`; it wins (`Equivocation.isValid`) when `i < q`, `m₁ ≠ m₂`,
`0 ≤ m₁, m₂ < e_i`, and both openings pass `verifyMod` (which requires `C` and `Λ₁, Λ₂` to be units
modulo `N`, preventing trivial zero-factor collisions).

* **Standard RSA (`RSAOneWay` / `RSAUnitOneWay`)**: for a key generator `gen : RSAGen` and a
  polynomial-time schedule `primes : ℕ → List ℕ` of distinct primes coprime to `φ(N)`,
  `rsaGenWithExponents gen primes` pairs a modulus from `gen n` with a uniform exponent from
  `primes n`. Because the reduction `positionBindingToRSA` receives `(N, e*, y)` with `y = x^{e*}`
  uniform in `(ZMod N)ˣ` independently of `e*` and runs `A` on `derivePublicParams N y (primes n)`
  without inspecting `e*`, any valid equivocation at position `i` matches `e* = (primes n)[i]` with
  probability `1 / (primes n).length`
  (`succProbability_positionBindingGame_le_rsaUnitInversionGame`,
  `succProbability_positionBindingGame_le_rsaInversionGame`). Since `(primes n).length` is
  polynomially bounded by the polynomial-time computability of `primes`, both `RSAUnitOneWay` and
  `RSAOneWay` for `rsaGenWithExponents gen primes` imply `PositionBinding (rsaVCSetup gen primes)`
  (`positionBinding_of_rsaUnitOneWay`, `positionBinding_of_rsaOneWay`).
* **Strong RSA (`StrongRSA`)**: for any `setup : ℕ → PMF GUOParams` (in particular
  `rsaGUOSetup gen`), `positionBindingToStrongRSA` gives a tight loss-`1` reduction
  (`succProbability_positionBindingGame_le_strongRSAGame`), so `StrongRSA setup` implies
  `PositionBinding (guoVCSetup setup primes)` (`positionBinding_of_strongRSA`).
* **Non-vacuity / known-order attack**: `knownOrderEquivocator` breaks `positionBindingGame` with
  probability `1` whenever a positive multiple `u` of the order of `a` modulo `N` coprime to `e₀`
  is computable in polynomial time (`not_positionBinding_of_knownOrder`).

## Scope

* Plain-prose reference only: no section, page, or theorem locators of Catalano and Fiore (PKC 2013)
  were verified against the primary paper.
* `PublicParams` includes the base `a` alongside the precomputed generators `S_i`, matching the
  `(a, e)` opening and update API of `CslibFrontier/Crypto/Protocols/CatalanoFioreVC.lean` and
  giving the binding adversary strictly more information than `(N, e, S, {S_{i,j}})`.
* RSA modulus generation is parameterized by an abstract `gen : RSAGen` (`ℕ → PMF RSADesc`), as in
  `RSATrapdoor.lean` and `StrongRSA.lean`; only the deterministic generator derivation
  `derivePublicParams` and the exponent schedule `primes` are certified polynomial-time.

## Main definitions

* `Cslib.Crypto.Protocols.CatalanoFioreVC.PublicParams`, `encPublicParams`, `derivePublicParams`:
  RSA-group public parameters, their binary encoding, and deterministic generator derivation.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.commitMod`, `openAtMod`, `verifyMod`,
  `updateCommitMod`, `updateOpenMod`, `extractRootMod`: executable modular scheme operations.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.Equivocation`, `encEquivocation`,
  `Equivocation.isValid`, `PositionBindingAdversary`, `positionBindingGame`, `PositionBinding`:
  computational position-binding experiment and definition.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.guoVCSetup`, `rsaVCSetup`, `withExponent`,
  `rsaGenWithExponents`: unknown-order and RSA-group setup laws.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.positionBindingToRSA`,
  `Cslib.Crypto.Protocols.CatalanoFioreVC.positionBindingToStrongRSA`: explicit PPT reductions.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.knownOrderEquivocator`: explicit PPT attack given a
  multiple of the base's order.

## Main results

* `Cslib.Crypto.Protocols.CatalanoFioreVC.verifyMod_openAtMod`,
  `updateCommitMod_commitMod`, `updateOpenMod_openAtMod`, `verifyMod_update`: completeness and
  incremental update correctness in `(ZMod N)ˣ`.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.extractRootMod_pow_modEq_of_prime`,
  `extractRootMod_eq_extractRoot_zmod`: root extraction correctness and bridge to
  `CatalanoFioreVC.extractRoot`.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.computableInPolyTime_derivePublicParams`,
  `computableInPolyTime_commitMod`, `computableInPolyTime_openAtMod`,
  `computableInPolyTime_verifyMod`, `computableInPolyTime_updateCommitMod`,
  `computableInPolyTime_updateOpenMod`, `computableInPolyTime_extractRootMod`: uniform
  polynomial-time certificates for all scheme operations.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.isPPT_positionBindingToRSA`,
  `succProbability_positionBindingGame_le_rsaUnitInversionGame`,
  `succProbability_positionBindingGame_le_rsaInversionGame`,
  `positionBinding_of_rsaUnitOneWay`, `positionBinding_of_rsaOneWay`: position binding from
  standard RSA.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.isPPT_positionBindingToStrongRSA`,
  `succProbability_positionBindingGame_le_strongRSAGame`, `positionBinding_of_strongRSA`: tight
  position binding from Strong RSA.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.not_positionBinding_of_knownOrder`: known-order attack
  and non-vacuity of `PositionBinding`.

## References

* D. Catalano and D. Fiore, *Vector Commitments and Their Applications*, PKC 2013.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §10.3, §10.6.2, and §10.9 (for the RSA, unit-preimage RSA, Shamir's trick, and Strong RSA
  foundations reused here).
-/

public section

namespace Cslib.Crypto.Protocols.CatalanoFioreVC

open Cslib.Crypto Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### List exponent products -/

/-- The product of all entries in `es` except index `i`. -/
@[expose] def prodExceptList (es : List ℕ) (i : ℕ) : ℕ :=
  ((es.zipIdx.filter fun p => p.2 != i).map Prod.fst).prod

/-- The product of all entries in `es` except indices `i` and `j`. -/
@[expose] def prodExceptTwoList (es : List ℕ) (i j : ℕ) : ℕ :=
  ((es.zipIdx.filter fun p => p.2 != i && p.2 != j).map Prod.fst).prod

private theorem prod_map_fst_filter_zipIdx (es : List ℕ) (p : ℕ → Bool) :
    ((es.zipIdx.filter fun x => p x.2).map Prod.fst).prod =
      ∏ k ∈ Finset.univ.filter (fun k : Fin es.length => p k.val), es[k.val] := by
  have hzip : es.zipIdx = (List.finRange es.length).map fun k => (es[k.val], k.val) :=
    List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hzip, List.filter_map, List.map_map]
  have hnd : ((List.finRange es.length).filter fun k : Fin es.length => p k.val).Nodup :=
    (List.nodup_finRange es.length).filter _
  have hset : ((List.finRange es.length).filter fun k : Fin es.length => p k.val).toFinset =
      Finset.univ.filter fun k : Fin es.length => p k.val := by
    ext k; simp
  rw [← hset]
  exact (List.prod_toFinset (fun k : Fin es.length => es[k.val]) hnd).symm

/-- `prodExceptList es i` agrees with `prodExcept` on `Fin es.length`. -/
theorem prodExceptList_eq (es : List ℕ) (i : Fin es.length) :
    prodExceptList es i.val = prodExcept (fun k : Fin es.length => es[k.val]) i := by
  rw [prodExceptList, prod_map_fst_filter_zipIdx es (fun k => k != i.val), prodExcept]
  congr 1
  ext k
  simp [Fin.ext_iff]

/-- `prodExceptTwoList es i j` agrees with `prodExceptTwo` on `Fin es.length`. -/
theorem prodExceptTwoList_eq (es : List ℕ) (i j : Fin es.length) :
    prodExceptTwoList es i.val j.val = prodExceptTwo (fun k : Fin es.length => es[k.val]) i j := by
  rw [prodExceptTwoList, prod_map_fst_filter_zipIdx es (fun k => k != i.val && k != j.val),
    prodExceptTwo]
  congr 1
  ext k
  simp [Fin.ext_iff, and_comm]

/-! ### Public parameters and modular scheme operations -/

/-- Public parameters of the RSA-group Catalano–Fiore vector commitment: modulus `N`, base unit
`a`, exponent list `e₀, …, e_{q-1}`, and precomputed generators `S_i = a ^ ∏_{j ≠ i} e_j mod N`. -/
structure PublicParams where
  /-- The RSA modulus `N`. -/
  modulus : ℕ
  /-- The base `a`, a unit modulo `N`. -/
  base : ℕ
  /-- The vector of position exponents `e₀, …, e_{q-1}`. -/
  exponents : List ℕ
  /-- The precomputed position generators `S_i = a ^ ∏_{j ≠ i} e_j mod N`. -/
  generators : List ℕ

/-- Encoding of `PublicParams`: `modulus`, `base`, `exponents`, and `generators` in binary. -/
enc_structure encPublicParams : PublicParams where
  modulus : encNat, base : encNat, exponents : (encList encNat), generators : (encList encNat)

/-- The `i`-th generator `S_i = a ^ ∏_{j ≠ i} e_j mod N`. -/
@[expose] def genMod (N a : ℕ) (es : List ℕ) (i : ℕ) : ℕ :=
  powMod N a (prodExceptList es i)

/-- Deterministic key-generation derivation of `PublicParams` from modulus `N`, base `a`, and
exponents `es`, precomputing `S_i = genMod N a es i` for each `i < es.length`. -/
@[expose] def derivePublicParams (N a : ℕ) (es : List ℕ) : PublicParams :=
  ⟨N, a, es, (List.range es.length).map (genMod N a es)⟩

/-- `genMod` casts to `CatalanoFioreVC.gen` in `(ZMod N)ˣ`. -/
theorem natCast_genMod {N a : ℕ} (ha : Nat.Coprime a N) (es : List ℕ) (i : Fin es.length) :
    ((genMod N a es i.val : ℕ) : ZMod N) =
      ((gen (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val]) i :
        (ZMod N)ˣ) : ZMod N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have ha1 : a = 1 := (Nat.coprime_zero_right a).mp ha
    subst ha1
    have hu1 : ZMod.unitOfCoprime 1 ha = (1 : (ZMod 0)ˣ) :=
      Units.ext (by simp [ZMod.coe_unitOfCoprime])
    simp [genMod, powMod, gen, hu1]
  · rw [genMod, natCast_powMod hN.ne', prodExceptList_eq, gen, Units.val_pow_eq_pow_val,
      ZMod.coe_unitOfCoprime]

/-- Modular commitment `∏_j S_j ^ m_j mod N` from precomputed generators `pp.generators`. -/
@[expose] def commitMod (pp : PublicParams) (ms : List ℤ) : ℕ :=
  if pp.modulus = 0 then 1
  else (pp.generators.zip ms).foldl
    (fun acc p => acc * zpowMod pp.modulus p.1 p.2 % pp.modulus) (1 % pp.modulus)

/-- Modular opening `∏_{j ≠ i} (a ^ ∏_{k ≠ i, j} e_k) ^ m_j mod N` at position `i`. -/
@[expose] def openAtMod (pp : PublicParams) (ms : List ℤ) (i : ℕ) : ℕ :=
  if pp.modulus = 0 then 1
  else (pp.exponents.zip ms).zipIdx.foldl (fun acc ((_, m), j) =>
    acc * (if j = i then 1
      else zpowMod pp.modulus
        (powMod pp.modulus pp.base (prodExceptTwoList pp.exponents i j)) m) %
      pp.modulus) (1 % pp.modulus)

/-- Executable verifier for RSA-group Catalano–Fiore commitments: checks `0 < N`, `i` in bounds for
both `exponents` and `generators`, unit membership of `C` and `Λ` modulo `N`, and
`Λ ^ e_i * S_i ^ mi ≡ C [MOD N]`. -/
@[expose] def verifyMod (pp : PublicParams) (C Λ i : ℕ) (mi : ℤ) : Bool :=
  decide (0 < pp.modulus) && decide (i < pp.exponents.length) &&
    decide (i < pp.generators.length) &&
    decide (Nat.Coprime C pp.modulus) && decide (Nat.Coprime Λ pp.modulus) &&
    (powMod pp.modulus Λ (pp.exponents.getD i 0) *
      zpowMod pp.modulus (pp.generators.getD i 0) mi % pp.modulus == C % pp.modulus)

/-- Incremental commitment update `C * S_j ^ δ mod N` when position `j` changes by `δ`. -/
@[expose] def updateCommitMod (pp : PublicParams) (C j : ℕ) (δ : ℤ) : ℕ :=
  if pp.modulus = 0 then 1
  else C * zpowMod pp.modulus (pp.generators.getD j 1) δ % pp.modulus

/-- Incremental opening update at position `i` when position `j` changes by `δ`. -/
@[expose] def updateOpenMod (pp : PublicParams) (Λ i j : ℕ) (δ : ℤ) : ℕ :=
  if pp.modulus = 0 then 1
  else if i = j then Λ % pp.modulus
  else Λ * zpowMod pp.modulus
    (powMod pp.modulus pp.base (prodExceptTwoList pp.exponents i j)) δ % pp.modulus

/-- Polynomial-time `e_i`-th root extraction from two openings `Λ₁`, `Λ₂` at position `i` to
messages `m₁`, `m₂`, via Shamir's trick (`Cslib.Crypto.commonRoot`). -/
@[expose] def extractRootMod (N a : ℕ) (es : List ℕ) (i : ℕ) (m₁ m₂ : ℤ) (Λ₁ Λ₂ : ℕ) : ℕ :=
  if m₁ < m₂ then
    commonRoot N (es.getD i 0) (prodExceptList es i * (m₂ - m₁).natAbs)
      (Λ₁ * BinaryGcd.modInv Λ₂ N % N) a
  else
    commonRoot N (es.getD i 0) (prodExceptList es i * (m₁ - m₂).natAbs)
      (Λ₂ * BinaryGcd.modInv Λ₁ N % N) a

/-! ### `(ZMod N)ˣ` bridge, completeness, updates, and root extraction -/

private theorem unitOfCoprime_genMod {N a : ℕ} (ha : Nat.Coprime a N) (es : List ℕ)
    (i : Fin es.length) (hcop : Nat.Coprime (genMod N a es i.val) N := coprime_powMod ha _) :
    ZMod.unitOfCoprime (genMod N a es i.val) hcop =
      gen (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val]) i :=
  Units.ext (by rw [ZMod.coe_unitOfCoprime]; exact natCast_genMod ha es i)

private theorem unitOfCoprime_powMod_prodExceptTwoList {N a : ℕ}
    (ha : Nat.Coprime a N) (es : List ℕ) (i j : Fin es.length) :
    ZMod.unitOfCoprime (powMod N a (prodExceptTwoList es i.val j.val)) (coprime_powMod ha _) =
      ZMod.unitOfCoprime a ha ^ prodExceptTwo (fun k : Fin es.length => es[k.val]) i j := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have ha1 : a = 1 := (Nat.coprime_zero_right a).mp ha
    subst ha1
    exact Units.ext (by simp [powMod, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime])
  · exact Units.ext (by
      rw [ZMod.coe_unitOfCoprime, natCast_powMod hN.ne', prodExceptTwoList_eq es i j,
        Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime])

private theorem pos_modulus_of_verifyMod {pp : PublicParams} {C Λ i : ℕ} {mi : ℤ}
    (h : verifyMod pp C Λ i mi = true) : 0 < pp.modulus := by
  simp only [verifyMod, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1

/-- For `0 < N`, `commitMod pp ms < N`. -/
theorem commitMod_lt {pp : PublicParams} (hN : 0 < pp.modulus) (ms : List ℤ) :
    commitMod pp ms < pp.modulus := by
  rw [commitMod, ite_eq_right hN.ne',
    Nat.foldl_mul_mod (fun p : ℕ × ℤ => zpowMod pp.modulus p.1 p.2)]
  exact Nat.mod_lt _ hN

/-- For `0 < N`, `openAtMod pp ms i < N`. -/
theorem openAtMod_lt {pp : PublicParams} (hN : 0 < pp.modulus) (ms : List ℤ) (i : ℕ) :
    openAtMod pp ms i < pp.modulus := by
  rw [openAtMod, ite_eq_right hN.ne',
    Nat.foldl_mul_mod (fun p : (ℕ × ℤ) × ℕ =>
      if p.2 = i then 1
      else zpowMod pp.modulus
        (powMod pp.modulus pp.base (prodExceptTwoList pp.exponents i p.2)) p.1.2)]
  exact Nat.mod_lt _ hN

/-- For `0 < N`, `updateCommitMod pp C j δ < N`. -/
theorem updateCommitMod_lt {pp : PublicParams} (hN : 0 < pp.modulus) (C j : ℕ) (δ : ℤ) :
    updateCommitMod pp C j δ < pp.modulus := by
  rw [updateCommitMod, ite_eq_right hN.ne']
  exact Nat.mod_lt _ hN

/-- For `0 < N`, `updateOpenMod pp Λ i j δ < N`. -/
theorem updateOpenMod_lt {pp : PublicParams} (hN : 0 < pp.modulus) (Λ i j : ℕ) (δ : ℤ) :
    updateOpenMod pp Λ i j δ < pp.modulus := by
  rw [updateOpenMod, ite_eq_right hN.ne']
  split_ifs <;> exact Nat.mod_lt _ hN

/-- For `0 < N`, `extractRootMod N a es i m₁ m₂ Λ₁ Λ₂ < N`. -/
theorem extractRootMod_lt {N : ℕ} (hN : 0 < N) (a : ℕ) (es : List ℕ) (i : ℕ) (m₁ m₂ : ℤ)
    (Λ₁ Λ₂ : ℕ) : extractRootMod N a es i m₁ m₂ Λ₁ Λ₂ < N := by
  unfold extractRootMod
  split_ifs <;> exact commonRoot_lt hN _ _ _ _

/-- `commitMod` produces a unit modulo `N` on derived parameters with a unit base. -/
theorem coprime_commitMod {N a : ℕ} (ha : Nat.Coprime a N) (es : List ℕ) (ms : List ℤ) :
    Nat.Coprime (commitMod (derivePublicParams N a es) ms) N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [commitMod, derivePublicParams]
  · rw [commitMod, derivePublicParams, ite_eq_right hN.ne',
      Nat.foldl_mul_mod (fun p : ℕ × ℤ => zpowMod N p.1 p.2), one_mul,
      ZMod.coprime_mod_iff_coprime, Nat.coprime_list_prod_left_iff]
    intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    have hp1 := (List.of_mem_zip hp).1
    simp only [List.mem_map, List.mem_range] at hp1
    obtain ⟨k, -, hk⟩ := hp1
    rw [← hk]
    exact coprime_zpowMod (coprime_powMod ha _) _

/-- `openAtMod` produces a unit modulo `N` on derived parameters with a unit base. -/
theorem coprime_openAtMod {N a : ℕ} (ha : Nat.Coprime a N) (es : List ℕ) (ms : List ℤ) (i : ℕ) :
    Nat.Coprime (openAtMod (derivePublicParams N a es) ms i) N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [openAtMod, derivePublicParams]
  · rw [openAtMod, derivePublicParams, ite_eq_right hN.ne',
      Nat.foldl_mul_mod (fun p : (ℕ × ℤ) × ℕ =>
        if p.2 = i then 1 else zpowMod N (powMod N a (prodExceptTwoList es i p.2)) p.1.2),
      one_mul, ZMod.coprime_mod_iff_coprime, Nat.coprime_list_prod_left_iff]
    intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨p, -, rfl⟩ := hy
    split_ifs
    · exact Nat.coprime_one_left N
    · exact coprime_zpowMod (coprime_powMod ha _) _

/-- `commitMod` casts to `CatalanoFioreVC.commit` in `(ZMod N)ˣ`. -/
theorem natCast_commitMod {N a : ℕ} (ha : Nat.Coprime a N) (es : List ℕ)
    {ms : List ℤ} (hms : ms.length = es.length) :
    ((commitMod (derivePublicParams N a es) ms : ℕ) : ZMod N) =
      ((commit (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val])
        (fun k : Fin es.length => ms[k.val]'(hms.symm ▸ k.isLt)) : (ZMod N)ˣ) : ZMod N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have ha1 : a = 1 := (Nat.coprime_zero_right a).mp ha
    subst ha1
    have hu1 : ZMod.unitOfCoprime 1 ha = (1 : (ZMod 0)ˣ) :=
      Units.ext (by simp [ZMod.coe_unitOfCoprime])
    simp [commitMod, derivePublicParams, commit, gen, hu1]
  · rw [commitMod, derivePublicParams, ite_eq_right hN.ne',
      Nat.foldl_mul_mod (fun p : ℕ × ℤ => zpowMod N p.1 p.2), one_mul,
      ZMod.natCast_mod, Nat.cast_list_prod, List.map_map]
    have hzip : ((List.range es.length).map (genMod N a es)).zip ms =
        (List.finRange es.length).map
          fun (k : Fin es.length) => (genMod N a es k.val, ms[k.val]'(hms.symm ▸ k.isLt)) :=
      List.ext_getElem (by simp [hms]) fun i hi _ => by simp
    rw [hzip, List.map_map, ← List.prod_toFinset _ (List.nodup_finRange es.length)]
    simp only [List.toFinset_finRange, Function.comp_def, commit]
    rw [show ((∏ j : Fin es.length, gen (ZMod.unitOfCoprime a ha) (fun k => es[k.val]) j ^
        ms[j.val]'(hms.symm ▸ j.isLt) : (ZMod N)ˣ) : ZMod N) =
        ∏ j : Fin es.length, ((gen (ZMod.unitOfCoprime a ha) (fun k => es[k.val]) j ^
          ms[j.val]'(hms.symm ▸ j.isLt) : (ZMod N)ˣ) : ZMod N) from
      map_prod (Units.coeHom (ZMod N)) _ _]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hgk : Nat.Coprime (genMod N a es k.val) N := coprime_powMod ha _
    rw [natCast_zpowMod hgk, unitOfCoprime_genMod ha es k hgk]

/-- `openAtMod` casts to `CatalanoFioreVC.openAt` in `(ZMod N)ˣ`. -/
theorem natCast_openAtMod {N a : ℕ} (ha : Nat.Coprime a N) (es : List ℕ)
    {ms : List ℤ} (hms : ms.length = es.length) (i : Fin es.length) :
    ((openAtMod (derivePublicParams N a es) ms i.val : ℕ) : ZMod N) =
      ((openAt (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val])
        (fun k : Fin es.length => ms[k.val]'(hms.symm ▸ k.isLt)) i : (ZMod N)ˣ) : ZMod N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have ha1 : a = 1 := (Nat.coprime_zero_right a).mp ha
    subst ha1
    have hu1 : ZMod.unitOfCoprime 1 ha = (1 : (ZMod 0)ˣ) :=
      Units.ext (by simp [ZMod.coe_unitOfCoprime])
    simp [openAtMod, derivePublicParams, openAt, hu1]
  · rw [openAtMod, derivePublicParams, ite_eq_right hN.ne',
      Nat.foldl_mul_mod (fun p : (ℕ × ℤ) × ℕ =>
        if p.2 = i.val then 1 else zpowMod N (powMod N a (prodExceptTwoList es i.val p.2)) p.1.2),
      one_mul, ZMod.natCast_mod, Nat.cast_list_prod, List.map_map]
    have hzip : (es.zip ms).zipIdx =
        (List.finRange es.length).map
          fun (k : Fin es.length) => ((es[k.val], ms[k.val]'(hms.symm ▸ k.isLt)), k.val) :=
      List.ext_getElem (by simp [hms]) fun j hj _ => by simp
    rw [hzip, List.map_map, ← List.prod_toFinset _ (List.nodup_finRange es.length)]
    simp only [List.toFinset_finRange, Function.comp_def, openAt]
    rw [show ((∏ j ∈ Finset.univ.erase i, (ZMod.unitOfCoprime a ha ^
        prodExceptTwo (fun k : Fin es.length => es[k.val]) i j) ^
          ms[j.val]'(hms.symm ▸ j.isLt) : (ZMod N)ˣ) : ZMod N) =
        ∏ j ∈ Finset.univ.erase i, (((ZMod.unitOfCoprime a ha ^
          prodExceptTwo (fun k : Fin es.length => es[k.val]) i j) ^
            ms[j.val]'(hms.symm ▸ j.isLt) : (ZMod N)ˣ) : ZMod N) from
      map_prod (Units.coeHom (ZMod N)) _ _]
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, Nat.cast_one, mul_one]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j.val ≠ i.val := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
    rw [ite_eq_right hji, natCast_zpowMod (coprime_powMod ha _),
      unitOfCoprime_powMod_prodExceptTwoList ha es i j]

/-- On derived public parameters with `0 < N` and unit base `a`, `verifyMod` holds if and only if
`i < es.length`, `C` and `Λ` are units modulo `N`, and `CatalanoFioreVC.Verify` holds in
`(ZMod N)ˣ`. -/
theorem verifyMod_eq_true_iff_verify {N a : ℕ} (hN : 0 < N) (ha : Nat.Coprime a N) (es : List ℕ)
    (C Λ i : ℕ) (mi : ℤ) :
    verifyMod (derivePublicParams N a es) C Λ i mi = true ↔
      ∃ (hi : i < es.length) (hC : Nat.Coprime C N) (hΛ : Nat.Coprime Λ N),
        Verify (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val])
          (ZMod.unitOfCoprime C hC) (ZMod.unitOfCoprime Λ hΛ) ⟨i, hi⟩ mi := by
  simp only [verifyMod, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  simp only [derivePublicParams, List.length_map, List.length_range, hN, true_and, and_self]
  have hcast_eq (hi : i < es.length) (hC : Nat.Coprime C N) (hΛ : Nat.Coprime Λ N) :
      (powMod N Λ (es.getD i 0) *
          zpowMod N (((List.range es.length).map (genMod N a es)).getD i 0) mi % N = C % N) ↔
        Verify (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val])
          (ZMod.unitOfCoprime C hC) (ZMod.unitOfCoprime Λ hΛ) ⟨i, hi⟩ mi := by
    have hgi : ((List.range es.length).map (genMod N a es)).getD i 0 = genMod N a es i := by
      rw [List.getD_eq_getElem _ _ (by simp [hi])]
      simp
    have hcop_g : Nat.Coprime (genMod N a es i) N := coprime_powMod ha _
    rw [List.getD_eq_getElem es 0 hi, hgi, ← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul,
      natCast_powMod hN.ne', natCast_zpowMod hcop_g,
      unitOfCoprime_genMod ha es ⟨i, hi⟩ hcop_g, Verify, Units.ext_iff]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
  exact ⟨fun ⟨⟨⟨hi, hC⟩, hΛ⟩, heq⟩ => ⟨hi, hC, hΛ, (hcast_eq hi hC hΛ).mp heq⟩,
    fun ⟨hi, hC, hΛ, hv⟩ => ⟨⟨⟨hi, hC⟩, hΛ⟩, (hcast_eq hi hC hΛ).mpr hv⟩⟩

/-- **Completeness in `(ZMod N)ˣ`**: honest modular openings verify against honest modular
commitments. -/
theorem verifyMod_openAtMod {N a : ℕ} (hN : 0 < N) (ha : Nat.Coprime a N) (es : List ℕ)
    {ms : List ℤ} (hms : ms.length = es.length) {i : ℕ} (hi : i < es.length) :
    verifyMod (derivePublicParams N a es) (commitMod (derivePublicParams N a es) ms)
      (openAtMod (derivePublicParams N a es) ms i) i (ms[i]'(hms.symm ▸ hi)) = true := by
  rw [verifyMod_eq_true_iff_verify hN ha]
  refine ⟨hi, coprime_commitMod ha es ms, coprime_openAtMod ha es ms i, ?_⟩
  have hC : ZMod.unitOfCoprime (commitMod (derivePublicParams N a es) ms)
      (coprime_commitMod ha es ms) =
      commit (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val])
        (fun k : Fin es.length => ms[k.val]'(hms.symm ▸ k.isLt)) :=
    Units.ext (by simpa only [ZMod.coe_unitOfCoprime] using natCast_commitMod ha es hms)
  have hΛ : ZMod.unitOfCoprime (openAtMod (derivePublicParams N a es) ms i)
      (coprime_openAtMod ha es ms i) =
      openAt (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val])
        (fun k : Fin es.length => ms[k.val]'(hms.symm ▸ k.isLt)) ⟨i, hi⟩ :=
    Units.ext (by
      simpa only [ZMod.coe_unitOfCoprime] using natCast_openAtMod ha es hms ⟨i, hi⟩)
  rw [hC, hΛ]
  exact verify_openAt _ _ _ ⟨i, hi⟩

/-- Helper: `ms.set j m'` as a `Fin` function equals `Function.update`. -/
private theorem getElem_set_eq_update {es : List ℕ} {ms : List ℤ} (hms : ms.length = es.length)
    (j : Fin es.length) (m' : ℤ) :
    (fun k : Fin es.length => (ms.set j.val m')[k.val]'(by simp [hms])) =
      Function.update (fun k : Fin es.length => ms[k.val]'(hms.symm ▸ k.isLt)) j m' := by
  funext k
  by_cases hkj : k = j
  · subst hkj
    simp [List.getElem_set_self]
  · simp [List.getElem_set_ne (Fin.val_ne_of_ne hkj).symm, Function.update_of_ne hkj]

/-- **Modular commitment update**: updating position `j` from `ms[j]` to `m'` agrees with
committing to `ms.set j m'`. -/
theorem updateCommitMod_commitMod {N a : ℕ} (ha : Nat.Coprime a N) (es : List ℕ)
    {ms : List ℤ} (hms : ms.length = es.length) {j : ℕ} (hj : j < es.length) (m' : ℤ) :
    updateCommitMod (derivePublicParams N a es) (commitMod (derivePublicParams N a es) ms)
      j (m' - ms[j]'(hms.symm ▸ hj)) = commitMod (derivePublicParams N a es) (ms.set j m') := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [updateCommitMod, commitMod, derivePublicParams]
  · have hlt₁ : updateCommitMod (derivePublicParams N a es)
        (commitMod (derivePublicParams N a es) ms) j (m' - ms[j]'(hms.symm ▸ hj)) < N :=
      updateCommitMod_lt (pp := derivePublicParams N a es) hN _ _ _
    have hlt₂ : commitMod (derivePublicParams N a es) (ms.set j m') < N :=
      commitMod_lt (pp := derivePublicParams N a es) hN _
    have hz : ((updateCommitMod (derivePublicParams N a es)
        (commitMod (derivePublicParams N a es) ms) j (m' - ms[j]'(hms.symm ▸ hj)) : ℕ) : ZMod N) =
        ((commitMod (derivePublicParams N a es) (ms.set j m') : ℕ) : ZMod N) := by
      have hgj : (derivePublicParams N a es).generators.getD j 1 = genMod N a es j := by
        dsimp only [derivePublicParams]
        rw [List.getD_eq_getElem _ _ (by simp [hj])]
        simp
      have hcop_g : Nat.Coprime (genMod N a es j) N := coprime_powMod ha _
      rw [updateCommitMod, show (derivePublicParams N a es).modulus = N from rfl,
        ite_eq_right hN.ne', hgj, ZMod.natCast_mod, Nat.cast_mul, natCast_commitMod ha es hms,
        natCast_zpowMod hcop_g, unitOfCoprime_genMod ha es ⟨j, hj⟩ hcop_g,
        natCast_commitMod ha es (by simp [hms]), getElem_set_eq_update hms ⟨j, hj⟩ m']
      simpa only [updateCommit, Units.val_mul] using
        congrArg Units.val (updateCommit_commit (ZMod.unitOfCoprime a ha)
          (fun k : Fin es.length => es[k.val])
          (fun k : Fin es.length => ms[k.val]'(hms.symm ▸ k.isLt)) ⟨j, hj⟩ m')
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod

/-- **Modular opening update**: updating position `j` from `ms[j]` to `m'` turns the opening at `i`
into the opening of `ms.set j m'` at `i`. -/
theorem updateOpenMod_openAtMod {N a : ℕ} (ha : Nat.Coprime a N) (es : List ℕ)
    {ms : List ℤ} (hms : ms.length = es.length) (i : ℕ) {j : ℕ}
    (hj : j < es.length) (m' : ℤ) :
    updateOpenMod (derivePublicParams N a es) (openAtMod (derivePublicParams N a es) ms i)
      i j (m' - ms[j]'(hms.symm ▸ hj)) = openAtMod (derivePublicParams N a es) (ms.set j m') i := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [updateOpenMod, openAtMod, derivePublicParams]
  · by_cases hi : i < es.length
    · have hlt₁ : updateOpenMod (derivePublicParams N a es)
          (openAtMod (derivePublicParams N a es) ms i) i j (m' - ms[j]'(hms.symm ▸ hj)) < N :=
        updateOpenMod_lt (pp := derivePublicParams N a es) hN _ _ _ _
      have hlt₂ : openAtMod (derivePublicParams N a es) (ms.set j m') i < N :=
        openAtMod_lt (pp := derivePublicParams N a es) hN _ _
      have hz : ((updateOpenMod (derivePublicParams N a es)
          (openAtMod (derivePublicParams N a es) ms i) i j (m' - ms[j]'(hms.symm ▸ hj)) : ℕ) :
            ZMod N) =
          ((openAtMod (derivePublicParams N a es) (ms.set j m') i : ℕ) : ZMod N) := by
        rw [natCast_openAtMod ha es (by simp [hms]) ⟨i, hi⟩, getElem_set_eq_update hms ⟨j, hj⟩ m',
          ← updateOpen_openAt (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val])
            (fun k : Fin es.length => ms[k.val]'(hms.symm ▸ k.isLt)) ⟨i, hi⟩ ⟨j, hj⟩ m']
        rw [updateOpenMod, show (derivePublicParams N a es).modulus = N from rfl,
          show (derivePublicParams N a es).base = a from rfl,
          show (derivePublicParams N a es).exponents = es from rfl, ite_eq_right hN.ne']
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, ZMod.natCast_mod, updateOpen]
          exact natCast_openAtMod ha es hms ⟨i, hi⟩
        · have hne : (⟨i, hi⟩ : Fin es.length) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Fin.val h)
          simp only [ite_eq_right hij, ZMod.natCast_mod, Nat.cast_mul,
            natCast_openAtMod ha es hms ⟨i, hi⟩, natCast_zpowMod (coprime_powMod ha _),
            unitOfCoprime_powMod_prodExceptTwoList ha es ⟨i, hi⟩ ⟨j, hj⟩, updateOpen,
            ite_eq_right hne, Units.val_mul]
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
    · have hpe (k : ℕ) : prodExceptTwoList es i k = prodExceptList es k := by
        rw [prodExceptTwoList, prod_map_fst_filter_zipIdx es (fun m => m != i && m != k),
          prodExceptList, prod_map_fst_filter_zipIdx es (fun m => m != k)]
        congr 1
        ext m
        simp [Nat.ne_of_lt (lt_of_lt_of_le m.isLt (Nat.le_of_not_lt hi))]
      have hopen (ms' : List ℤ) (hms' : ms'.length = es.length) :
          openAtMod (derivePublicParams N a es) ms' i =
            commitMod (derivePublicParams N a es) ms' := by
        rw [openAtMod, commitMod, derivePublicParams, ite_eq_right hN.ne', ite_eq_right hN.ne',
          Nat.foldl_mul_mod (fun p : (ℕ × ℤ) × ℕ =>
            if p.2 = i then 1 else zpowMod N (powMod N a (prodExceptTwoList es i p.2)) p.1.2),
          Nat.foldl_mul_mod (fun p : ℕ × ℤ => zpowMod N p.1 p.2), one_mul, one_mul]
        congr 2
        refine List.ext_getElem (by simp [hms']) fun k hk _ => ?_
        simp only [List.length_map, List.length_zipIdx, List.length_zip, hms', min_self] at hk
        have hki : k ≠ i := Nat.ne_of_lt (lt_of_lt_of_le hk (Nat.le_of_not_lt hi))
        simp [hki, hpe, genMod]
      have hij : i ≠ j := Nat.ne_of_gt (lt_of_lt_of_le hj (Nat.le_of_not_lt hi))
      have hupd (Λ : ℕ) (δ : ℤ) :
          updateOpenMod (derivePublicParams N a es) Λ i j δ =
            updateCommitMod (derivePublicParams N a es) Λ j δ := by
        rw [updateOpenMod, updateCommitMod, derivePublicParams, ite_eq_right hN.ne',
          ite_eq_right hN.ne', ite_eq_right hij, List.getD_eq_getElem _ _ (by simp [hj])]
        simp [hpe, genMod]
      rw [hopen ms hms, hopen (ms.set j m') (by simp [hms]), hupd]
      exact updateCommitMod_commitMod ha es hms hj m'

/-- **Modular updates preserve verification** without knowledge of the rest of the vector. -/
theorem verifyMod_update {N a : ℕ} (ha : Nat.Coprime a N) (es : List ℕ)
    {C Λ i j : ℕ} {mi : ℤ} (h : verifyMod (derivePublicParams N a es) C Λ i mi = true)
    (hj : j < es.length) (δ : ℤ) :
    verifyMod (derivePublicParams N a es) (updateCommitMod (derivePublicParams N a es) C j δ)
      (updateOpenMod (derivePublicParams N a es) Λ i j δ) i (if i = j then mi + δ else mi) =
      true := by
  have hN : 0 < N := pos_modulus_of_verifyMod h
  obtain ⟨hi, hC, hΛ, hv⟩ := (verifyMod_eq_true_iff_verify hN ha es C Λ i mi).mp h
  rw [verifyMod_eq_true_iff_verify hN ha]
  have hgj : ((List.range es.length).map (genMod N a es)).getD j 1 = genMod N a es j := by
    rw [List.getD_eq_getElem _ _ (by simp [hj])]
    simp
  have hcop_g : Nat.Coprime (genMod N a es j) N := coprime_powMod ha _
  have hC' : Nat.Coprime (updateCommitMod (derivePublicParams N a es) C j δ) N := by
    rw [updateCommitMod, derivePublicParams, ite_eq_right hN.ne', hgj]
    exact (ZMod.coprime_mod_iff_coprime _ _).mpr (hC.mul_left (coprime_zpowMod hcop_g δ))
  have hΛ' : Nat.Coprime (updateOpenMod (derivePublicParams N a es) Λ i j δ) N := by
    rw [updateOpenMod, derivePublicParams, ite_eq_right hN.ne']
    split_ifs
    · exact (ZMod.coprime_mod_iff_coprime _ _).mpr hΛ
    · exact (ZMod.coprime_mod_iff_coprime _ _).mpr
        (hΛ.mul_left (coprime_zpowMod (coprime_powMod ha _) δ))
  refine ⟨hi, hC', hΛ', ?_⟩
  have huC : ZMod.unitOfCoprime (updateCommitMod (derivePublicParams N a es) C j δ) hC' =
      updateCommit (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val])
        (ZMod.unitOfCoprime C hC) ⟨j, hj⟩ δ :=
    Units.ext (by
      rw [ZMod.coe_unitOfCoprime, updateCommitMod, derivePublicParams, ite_eq_right hN.ne', hgj,
        ZMod.natCast_mod, Nat.cast_mul, natCast_zpowMod hcop_g,
        unitOfCoprime_genMod ha es ⟨j, hj⟩ hcop_g, updateCommit,
        Units.val_mul, ZMod.coe_unitOfCoprime])
  have huΛ : ZMod.unitOfCoprime (updateOpenMod (derivePublicParams N a es) Λ i j δ) hΛ' =
      updateOpen (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val])
        (ZMod.unitOfCoprime Λ hΛ) ⟨i, hi⟩ ⟨j, hj⟩ δ := by
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime, updateOpenMod, derivePublicParams, ite_eq_right hN.ne']
    by_cases hij : i = j
    · subst hij
      simp [updateOpen]
    · have hne : (⟨i, hi⟩ : Fin es.length) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Fin.val h)
      simp only [ite_eq_right hij, ZMod.natCast_mod, Nat.cast_mul,
        natCast_zpowMod (coprime_powMod ha _),
        unitOfCoprime_powMod_prodExceptTwoList ha es ⟨i, hi⟩ ⟨j, hj⟩, updateOpen,
        ite_eq_right hne, Units.val_mul, ZMod.coe_unitOfCoprime]
  have hif : (if i = j then mi + δ else mi) =
      if (⟨i, hi⟩ : Fin es.length) = ⟨j, hj⟩ then mi + δ else mi := by
    by_cases hij : i = j <;> simp [hij, Fin.ext_iff]
  rw [huC, huΛ, hif]
  exact Verify.update _ _ hv ⟨j, hj⟩ δ

/-- One ordered branch of `extractRootMod`: from `Verify` equations in `(ZMod N)ˣ` with `m₁ < m₂`,
Shamir's trick (`commonRoot`) yields a unit whose `e_i`-th power is `a` and whose
`(∏_{j ≠ i} e_j) * (m₂ - m₁)`-th power is `Λ₁ / Λ₂`. -/
private theorem commonRoot_zmod_powers_of_verify {N a : ℕ} (hN : 0 < N) (ha : Nat.Coprime a N)
    {es : List ℕ} {i : Fin es.length} (hP : (es[i.val]).Coprime (prodExceptList es i.val))
    {C Λ₁ Λ₂ : ℕ} {hC : Nat.Coprime C N} {hΛ₁ : Nat.Coprime Λ₁ N} {hΛ₂ : Nat.Coprime Λ₂ N}
    {m₁ m₂ : ℤ}
    (h₁ : Verify (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val])
      (ZMod.unitOfCoprime C hC) (ZMod.unitOfCoprime Λ₁ hΛ₁) i m₁)
    (h₂ : Verify (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val])
      (ZMod.unitOfCoprime C hC) (ZMod.unitOfCoprime Λ₂ hΛ₂) i m₂)
    (hlt : m₁ < m₂) (hm : (es[i.val]).Coprime (m₂ - m₁).natAbs) :
    ∃ hr : Nat.Coprime (commonRoot N (es[i.val]) (prodExceptList es i.val * (m₂ - m₁).natAbs)
        (Λ₁ * BinaryGcd.modInv Λ₂ N % N) a) N,
      ZMod.unitOfCoprime _ hr ^ (es[i.val] : ℤ) = ZMod.unitOfCoprime a ha ∧
      ZMod.unitOfCoprime _ hr ^ ((prodExceptList es i.val : ℤ) * (m₂ - m₁)) =
        ZMod.unitOfCoprime Λ₁ hΛ₁ / ZMod.unitOfCoprime Λ₂ hΛ₂ := by
  set uA := ZMod.unitOfCoprime a ha
  set uΛ₁ := ZMod.unitOfCoprime Λ₁ hΛ₁
  set uΛ₂ := ZMod.unitOfCoprime Λ₂ hΛ₂
  set d := (m₂ - m₁).natAbs
  set w := Λ₁ * BinaryGcd.modInv Λ₂ N % N
  have hd : (d : ℤ) = m₂ - m₁ := by omega
  have hinv : ((uΛ₂⁻¹ : (ZMod N)ˣ) : ZMod N) = (BinaryGcd.modInv Λ₂ N : ZMod N) :=
    Units.inv_eq_of_mul_eq_one_right (by
      rw [ZMod.coe_unitOfCoprime, ← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
      exact BinaryGcd.mul_modInv_modEq_one hN hΛ₂)
  have hw_cop : Nat.Coprime w N :=
    (ZMod.coprime_mod_iff_coprime _ _).mpr
      (hΛ₁.mul_left (Nat.coprime_of_mul_modEq_one Λ₂
        (by rw [mul_comm]; exact BinaryGcd.mul_modInv_modEq_one hN hΛ₂)))
  have hw_cast : (w : ZMod N) = ((uΛ₁ / uΛ₂ : (ZMod N)ˣ) : ZMod N) := by
    rw [ZMod.natCast_mod, Nat.cast_mul, ← hinv, div_eq_mul_inv, Units.val_mul,
      ZMod.coe_unitOfCoprime]
  have hq : (uΛ₁ / uΛ₂) ^ (es[i.val]) = uA ^ (prodExceptList es i.val * d) := by
    rw [Verify, gen] at h₁ h₂
    rw [div_pow, div_eq_iff_eq_mul]
    apply mul_right_cancel (b := (uA ^ prodExcept (fun k : Fin es.length => es[k.val]) i) ^ m₁)
    rw [h₁, mul_right_comm, prodExceptList_eq, pow_mul, ← zpow_natCast (_ ^ _), hd, ← zpow_add,
      sub_add_cancel, mul_comm, h₂]
  have hwe : w ^ (es[i.val]) ≡ a ^ (prodExceptList es i.val * d) [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, hw_cast,
      ← Units.val_pow_eq_pow_val, hq, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
  have hcop : (es[i.val]).Coprime (prodExceptList es i.val * d) := hP.mul_right hm
  refine ⟨commonRoot_coprime hN hcop hw_cop ha hwe, Units.ext ?_, Units.ext ?_⟩
  · rw [zpow_natCast, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
      ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    exact commonRoot_pow_modEq_right hN hcop hw_cop hwe
  · rw [← hd, ← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime,
      ← hw_cast, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    exact commonRoot_pow_modEq_left hN hcop hw_cop hwe

/-- `extractRootMod` coincides unconditionally in `(ZMod N)ˣ` with the group-level
`CatalanoFioreVC.extractRoot` (including in the `StrongRSA` setting where `e_i` is not assumed
coprime to `N.totient`), proved via both congruences of Shamir's trick (`commonRoot`) and
`eq_zpow_mul_zpow_of_zpow_eq`. -/
theorem extractRootMod_eq_extractRoot_zmod {N a : ℕ} (ha : Nat.Coprime a N)
    {es : List ℕ} (hnd : es.Nodup) (hprimes : ∀ e ∈ es, e.Prime)
    {C Λ₁ Λ₂ i : ℕ} (hi : i < es.length) {m₁ m₂ : ℤ}
    (h₁ : verifyMod (derivePublicParams N a es) C Λ₁ i m₁ = true)
    (h₂ : verifyMod (derivePublicParams N a es) C Λ₂ i m₂ = true)
    (hne : m₁ ≠ m₂) (hm₁ : 0 ≤ m₁) (hm₁' : m₁ < es[i]'hi) (hm₂ : 0 ≤ m₂)
    (hm₂' : m₂ < es[i]'hi) :
    ∃ (hΛ₁ : Nat.Coprime Λ₁ N) (hΛ₂ : Nat.Coprime Λ₂ N),
      ((extractRootMod N a es i m₁ m₂ Λ₁ Λ₂ : ℕ) : ZMod N) =
        ((extractRoot (ZMod.unitOfCoprime a ha) (fun k : Fin es.length => es[k.val]) ⟨i, hi⟩ m₁ m₂
          (ZMod.unitOfCoprime Λ₁ hΛ₁) (ZMod.unitOfCoprime Λ₂ hΛ₂) : (ZMod N)ˣ) : ZMod N) := by
  have hN : 0 < N := pos_modulus_of_verifyMod h₁
  obtain ⟨_, hC, hΛ₁, hv₁⟩ := (verifyMod_eq_true_iff_verify hN ha es C Λ₁ i m₁).mp h₁
  obtain ⟨_, _, hΛ₂, hv₂⟩ := (verifyMod_eq_true_iff_verify hN ha es C Λ₂ i m₂).mp h₂
  refine ⟨hΛ₁, hΛ₂, ?_⟩
  have hp : (es[i]'hi).Prime := hprimes _ (List.getElem_mem hi)
  have hP : (es[i]'hi).Coprime (prodExceptList es i) := by
    rw [prodExceptList_eq es ⟨i, hi⟩, prodExcept]
    refine Nat.coprime_prod_right_iff.mpr fun j hj => ?_
    have hne_idx : (⟨i, hi⟩ : Fin es.length) ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hne_val : es[i]'hi ≠ es[j.val] := fun heq =>
      hne_idx (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq))
    exact (Nat.coprime_primes hp (hprimes _ (List.getElem_mem j.isLt))).mpr hne_val
  have hm : (es[i]'hi).Coprime (m₂ - m₁).natAbs :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hpow : ∃ hr : Nat.Coprime (extractRootMod N a es i m₁ m₂ Λ₁ Λ₂) N,
      ZMod.unitOfCoprime _ hr ^ (es[i]'hi : ℤ) = ZMod.unitOfCoprime a ha ∧
      ZMod.unitOfCoprime _ hr ^ ((prodExceptList es i : ℤ) * (m₂ - m₁)) =
        ZMod.unitOfCoprime Λ₁ hΛ₁ / ZMod.unitOfCoprime Λ₂ hΛ₂ := by
    unfold extractRootMod
    rw [List.getD_eq_getElem es 0 hi]
    split_ifs with hlt
    · exact commonRoot_zmod_powers_of_verify hN ha (i := ⟨i, hi⟩) hP hv₁ hv₂ hlt hm
    · obtain ⟨hr, hre, hrd⟩ := commonRoot_zmod_powers_of_verify hN ha (i := ⟨i, hi⟩) hP hv₂ hv₁
        (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
        ((by omega : (m₁ - m₂).natAbs = (m₂ - m₁).natAbs) ▸ hm)
      refine ⟨hr, hre, ?_⟩
      rw [show (prodExceptList es i : ℤ) * (m₂ - m₁) =
          -((prodExceptList es i : ℤ) * (m₁ - m₂)) by ring, zpow_neg, hrd, inv_div]
  obtain ⟨hr, hre, hrd⟩ := hpow
  have hcop : IsCoprime (es[i]'hi : ℤ)
      ((prodExcept (fun k : Fin es.length => es[k.val]) ⟨i, hi⟩ : ℤ) * (m₂ - m₁)) := by
    rw [← prodExceptList_eq es ⟨i, hi⟩]
    exact (Nat.isCoprime_iff_coprime.mpr hP).mul_right (Int.isCoprime_iff_gcd_eq_one.mpr hm)
  have hbez := Int.gcd_eq_gcd_ab (es[i]'hi : ℤ)
    ((prodExcept (fun k : Fin es.length => es[k.val]) ⟨i, hi⟩ : ℤ) * (m₂ - m₁))
  rw [Int.isCoprime_iff_gcd_eq_one.mp hcop, Nat.cast_one] at hbez
  rw [prodExceptList_eq es ⟨i, hi⟩] at hrd
  simpa only [ZMod.coe_unitOfCoprime, extractRoot] using
    congrArg Units.val (eq_zpow_mul_zpow_of_zpow_eq hbez.symm hre hrd)

/-- **Modular root extraction for prime exponents**: from two valid modular openings of the same
commitment at a prime position `i` to distinct messages in `[0, e_i)` under distinct prime
exponents, `extractRootMod` yields an `e_i`-th root of `a` modulo `N`. -/
theorem extractRootMod_pow_modEq_of_prime {N a : ℕ}
    {es : List ℕ} (hnd : es.Nodup) (hprimes : ∀ e ∈ es, e.Prime)
    {C Λ₁ Λ₂ i : ℕ} (hi : i < es.length) {m₁ m₂ : ℤ}
    (h₁ : verifyMod (derivePublicParams N a es) C Λ₁ i m₁ = true)
    (h₂ : verifyMod (derivePublicParams N a es) C Λ₂ i m₂ = true)
    (hne : m₁ ≠ m₂) (hm₁ : 0 ≤ m₁) (hm₁' : m₁ < es[i]'hi) (hm₂ : 0 ≤ m₂)
    (hm₂' : m₂ < es[i]'hi) :
    extractRootMod N a es i m₁ m₂ Λ₁ Λ₂ ^ (es[i]'hi) ≡ a [MOD N] := by
  have hN : 0 < N := pos_modulus_of_verifyMod h₁
  have ha_of_pos {Λ : ℕ} {m : ℤ} (hm : 0 < m)
      (hv : verifyMod (derivePublicParams N a es) C Λ i m = true) : Nat.Coprime a N := by
    simp only [verifyMod, derivePublicParams, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hC⟩, _⟩, heq⟩ := hv
    have hgi : ((List.range es.length).map (genMod N a es)).getD i 0 = genMod N a es i := by
      rw [List.getD_eq_getElem _ _ (by simp [hi])]
      simp
    rw [hgi, zpowMod, ite_eq_right (by omega : ¬ m < 0), genMod, powMod_powMod] at heq
    have hcop_prod : Nat.Coprime (powMod N Λ (es.getD i 0) *
        powMod N a (prodExceptList es i * m.natAbs)) N := by
      rw [← ZMod.coprime_mod_iff_coprime, heq, ZMod.coprime_mod_iff_coprime]
      exact of_decide_eq_true hC
    have hcop_pow : Nat.Coprime (a ^ (prodExceptList es i * m.natAbs)) N := by
      have h := (Nat.coprime_mul_iff_left.mp hcop_prod).2
      rwa [powMod_of_ne_zero hN.ne', ZMod.coprime_mod_iff_coprime] at h
    have hpe_pos : 0 < prodExceptList es i := by
      rw [prodExceptList_eq es ⟨i, hi⟩, prodExcept]
      exact Finset.prod_pos fun j _ => (hprimes _ (List.getElem_mem j.isLt)).pos
    exact (Nat.coprime_pow_left_iff (Nat.mul_pos hpe_pos (by omega)) a N).mp hcop_pow
  have ha : Nat.Coprime a N := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ha_of_pos (by omega) h₂
    · exact ha_of_pos (by omega) h₁
  obtain ⟨_, hC, hΛ₁, hv₁⟩ := (verifyMod_eq_true_iff_verify hN ha es C Λ₁ i m₁).mp h₁
  obtain ⟨_, _, hΛ₂, hv₂⟩ := (verifyMod_eq_true_iff_verify hN ha es C Λ₂ i m₂).mp h₂
  obtain ⟨_, _, heq⟩ :=
    extractRootMod_eq_extractRoot_zmod ha hnd hprimes hi h₁ h₂ hne hm₁ hm₁' hm₂ hm₂'
  have hpair : Pairwise fun j k : Fin es.length => (es[j.val]).Coprime (es[k.val]) := fun j k hjk =>
    (Nat.coprime_primes (hprimes _ (List.getElem_mem j.isLt))
      (hprimes _ (List.getElem_mem k.isLt))).mpr
      (fun heq => hjk (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)))
  have hcore := extractRoot_pow_of_prime (ZMod.unitOfCoprime a ha)
    (fun k : Fin es.length => es[k.val]) hpair (i := ⟨i, hi⟩) (hprimes _ (List.getElem_mem hi))
    hv₁ hv₂ hne hm₁ hm₁' hm₂ hm₂'
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, heq, ← Units.val_pow_eq_pow_val, hcore,
    ZMod.coe_unitOfCoprime]

/-! ### Uniform polynomial-time certificates for scheme operations -/

section PolyTime

variable {α : Type} {enc : α ↪ List Bool}

attribute [local fun_prop]
  computableInPolyTime_powMod computableInPolyTime_commonRoot ComputableInPolyTime.binary_modInv'

/-- `prodExceptList` is computable in polynomial time for a binary index `i`. -/
@[local fun_prop]
private theorem computableInPolyTime_prodExceptList {es : α → List ℕ} {i : α → ℕ}
    (hes : ComputableInPolyTime es enc (encList encNat))
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun a => prodExceptList (es a) (i a)) enc encNat := by
  have hzip : ComputableInPolyTime (fun a => (es a).zipIdx) enc
      (encList (encProd encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hes
  have hfilt : ComputableInPolyTime
      (fun a => (es a).zipIdx.filter fun p => p.2 != i a) enc
      (encList (encProd encNat encUnary)) :=
    ComputableInPolyTime.filterWithInput hzip (by
      have hidx : ComputableInPolyTime (fun q : α × (ℕ × ℕ) => q.2.2)
          (encProd enc (encProd encNat encUnary)) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      have hi' : ComputableInPolyTime (fun q : α × (ℕ × ℕ) => i q.1)
          (encProd enc (encProd encNat encUnary)) encNat :=
        hi.comp (ComputableInPolyTime.fst enc _)
      realize_ppt)
  have hmap : ComputableInPolyTime
      (fun a => ((es a).zipIdx.filter fun p => p.2 != i a).map Prod.fst) enc (encList encNat) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat encUnary)).comp hfilt
  exact ComputableInPolyTime.binary_prod.comp hmap

/-- `prodExceptTwoList` is computable in polynomial time for binary indices `i`, `j`. -/
@[local fun_prop]
private theorem computableInPolyTime_prodExceptTwoList {es : α → List ℕ} {i j : α → ℕ}
    (hes : ComputableInPolyTime es enc (encList encNat))
    (hi : ComputableInPolyTime i enc encNat) (hj : ComputableInPolyTime j enc encNat) :
    ComputableInPolyTime (fun a => prodExceptTwoList (es a) (i a) (j a)) enc encNat := by
  have hzip : ComputableInPolyTime (fun a => (es a).zipIdx) enc
      (encList (encProd encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hes
  have hfilt : ComputableInPolyTime
      (fun a => (es a).zipIdx.filter fun p => p.2 != i a && p.2 != j a) enc
      (encList (encProd encNat encUnary)) :=
    ComputableInPolyTime.filterWithInput hzip (by
      have hidx : ComputableInPolyTime (fun q : α × (ℕ × ℕ) => q.2.2)
          (encProd enc (encProd encNat encUnary)) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      have hi' : ComputableInPolyTime (fun q : α × (ℕ × ℕ) => i q.1)
          (encProd enc (encProd encNat encUnary)) encNat :=
        hi.comp (ComputableInPolyTime.fst enc _)
      have hj' : ComputableInPolyTime (fun q : α × (ℕ × ℕ) => j q.1)
          (encProd enc (encProd encNat encUnary)) encNat :=
        hj.comp (ComputableInPolyTime.fst enc _)
      realize_ppt)
  have hmap : ComputableInPolyTime
      (fun a => ((es a).zipIdx.filter fun p => p.2 != i a && p.2 != j a).map Prod.fst) enc
      (encList encNat) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat encUnary)).comp hfilt
  exact ComputableInPolyTime.binary_prod.comp hmap

/-- `genMod` is computable in polynomial time for a binary index `i`. -/
@[local fun_prop]
private theorem computableInPolyTime_genMod {N a : α → ℕ} {es : α → List ℕ} {i : α → ℕ}
    (hN : ComputableInPolyTime N enc encNat) (ha : ComputableInPolyTime a enc encNat)
    (hes : ComputableInPolyTime es enc (encList encNat))
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => genMod (N x) (a x) (es x) (i x)) enc encNat := by
  realize_ppt [genMod]

/-- **Key-generation efficiency**: deriving `PublicParams` (including all position generators
`S_i = a ^ ∏_{j ≠ i} e_j mod N`) from `(N, a, es)` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_derivePublicParams {N a : α → ℕ} {es : α → List ℕ}
    (hN : ComputableInPolyTime N enc encNat) (ha : ComputableInPolyTime a enc encNat)
    (hes : ComputableInPolyTime es enc (encList encNat)) :
    ComputableInPolyTime (fun x => derivePublicParams (N x) (a x) (es x)) enc encPublicParams := by
  have hrange : ComputableInPolyTime (fun x => List.range (es x).length) enc (encList encUnary) :=
    ComputableInPolyTime.range.comp ((ComputableInPolyTime.length encNat).comp hes)
  have hgens : ComputableInPolyTime
      (fun x => (List.range (es x).length).map (genMod (N x) (a x) (es x)))
      enc (encList encNat) :=
    ComputableInPolyTime.mapWithInput hrange (by
      have hidx : ComputableInPolyTime (fun q : α × ℕ => q.2) (encProd enc encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc encUnary)
      exact computableInPolyTime_genMod
        (hN.comp (ComputableInPolyTime.fst enc encUnary))
        (ha.comp (ComputableInPolyTime.fst enc encUnary))
        (hes.comp (ComputableInPolyTime.fst enc encUnary)) hidx)
  exact encPublicParams_mk_polyTime hN ha hes hgens

/-- **Commitment efficiency**: `commitMod` is computable in polynomial time. -/
theorem computableInPolyTime_commitMod {pp : α → PublicParams} {ms : α → List ℤ}
    (hpp : ComputableInPolyTime pp enc encPublicParams)
    (hms : ComputableInPolyTime ms enc (encList encIntBin)) :
    ComputableInPolyTime (fun x => commitMod (pp x) (ms x)) enc encNat := by
  have hM : ComputableInPolyTime (fun x => (pp x).modulus - 1 + 1) enc encNat := by
    realize_ppt
  have hlist : ComputableInPolyTime (fun x => (pp x).generators.zip (ms x)) enc
      (encList (encProd encNat encIntBin)) :=
    (ComputableInPolyTime.zip encNat encIntBin).comp
      ((encPublicParams_generators_polyTime hpp).prod hms)
  have hfold : ComputableInPolyTime
      (fun x => ((pp x).generators.zip (ms x)).foldl
        (fun acc p => acc * zpowMod ((pp x).modulus - 1 + 1) p.1 p.2 % ((pp x).modulus - 1 + 1))
        (1 % ((pp x).modulus - 1 + 1))) enc encNat :=
    ComputableInPolyTime.foldlWith_nat_le (encP := encNat) (encA := encProd encNat encIntBin)
      (encL := encList (encProd encNat encIntBin))
      (par := fun x => (pp x).modulus - 1 + 1)
      (list := fun x => (pp x).generators.zip (ms x))
      (init := fun x => 1 % ((pp x).modulus - 1 + 1))
      (bound := fun x => (pp x).modulus - 1 + 1)
      (step := fun M acc p => acc * zpowMod M p.1 p.2 % M)
      hM hlist (by realize_ppt) hM (by realize_ppt)
      (fun x => (Nat.mod_lt _ (Nat.succ_pos ((pp x).modulus - 1))).le)
      (fun x _ _ _ _ => (Nat.mod_lt _ (Nat.succ_pos ((pp x).modulus - 1))).le)
  refine (by realize_ppt : ComputableInPolyTime
      (fun x => if (pp x).modulus = 0 then 1
        else ((pp x).generators.zip (ms x)).foldl
          (fun acc p => acc * zpowMod ((pp x).modulus - 1 + 1) p.1 p.2 % ((pp x).modulus - 1 + 1))
          (1 % ((pp x).modulus - 1 + 1))) enc encNat).of_enc_eq fun x => congrArg encNat ?_
  unfold commitMod
  split_ifs with h0
  · rfl
  · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]

/-- **Opening efficiency**: `openAtMod` is computable in polynomial time. -/
theorem computableInPolyTime_openAtMod {pp : α → PublicParams} {ms : α → List ℤ} {i : α → ℕ}
    (hpp : ComputableInPolyTime pp enc encPublicParams)
    (hms : ComputableInPolyTime ms enc (encList encIntBin))
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => openAtMod (pp x) (ms x) (i x)) enc encNat := by
  let ppPos : α → PublicParams := fun x => { pp x with modulus := (pp x).modulus - 1 + 1 }
  have hM : ComputableInPolyTime (fun x => (pp x).modulus - 1 + 1) enc encNat := by
    realize_ppt
  have hppPos : ComputableInPolyTime ppPos enc encPublicParams :=
    encPublicParams_mk_polyTime hM (encPublicParams_base_polyTime hpp)
      (encPublicParams_exponents_polyTime hpp) (encPublicParams_generators_polyTime hpp)
  have hpar : ComputableInPolyTime (fun x => (ppPos x, i x)) enc
      (encProd encPublicParams encNat) :=
    hppPos.prod hi
  have hlist : ComputableInPolyTime (fun x => ((pp x).exponents.zip (ms x)).zipIdx) enc
      (encList (encProd (encProd encNat encIntBin) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encProd encNat encIntBin)).comp
      ((ComputableInPolyTime.zip encNat encIntBin).comp
        ((encPublicParams_exponents_polyTime hpp).prod hms))
  let step : (PublicParams × ℕ) → ℕ → ((ℕ × ℤ) × ℕ) → ℕ := fun (p, idx) acc ((_, m), j) =>
    acc * (if j = idx then 1
      else zpowMod p.modulus (powMod p.modulus p.base (prodExceptTwoList p.exponents idx j)) m) %
      p.modulus
  have hstep : ComputableInPolyTime
      (fun q : ((PublicParams × ℕ) × ℕ) × ((ℕ × ℤ) × ℕ) => step q.1.1 q.1.2 q.2)
      (encProd (encProd (encProd encPublicParams encNat) encNat)
        (encProd (encProd encNat encIntBin) encUnary)) encNat := by
    have hj : ComputableInPolyTime
        (fun q : ((PublicParams × ℕ) × ℕ) × ((ℕ × ℤ) × ℕ) => q.2.2)
        (encProd (encProd (encProd encPublicParams encNat) encNat)
          (encProd (encProd encNat encIntBin) encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    realize_ppt [step]
  have hfold : ComputableInPolyTime
      (fun x => (((pp x).exponents.zip (ms x)).zipIdx).foldl
        (step (ppPos x, i x)) (1 % ((pp x).modulus - 1 + 1))) enc encNat :=
    ComputableInPolyTime.foldlWith_nat_le hpar hlist (by realize_ppt) hM hstep
      (fun x => (Nat.mod_lt _ (Nat.succ_pos ((pp x).modulus - 1))).le)
      (fun x _ _ _ _ => (Nat.mod_lt _ (Nat.succ_pos ((pp x).modulus - 1))).le)
  refine (by realize_ppt : ComputableInPolyTime
      (fun x => if (pp x).modulus = 0 then 1
        else (((pp x).exponents.zip (ms x)).zipIdx).foldl
          (step (ppPos x, i x)) (1 % ((pp x).modulus - 1 + 1))) enc encNat).of_enc_eq
    fun x => congrArg encNat ?_
  unfold openAtMod
  split_ifs with h0
  · rfl
  · simp only [step, ppPos, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]

/-- **Verification efficiency**: `verifyMod` is computable in polynomial time. -/
theorem computableInPolyTime_verifyMod {pp : α → PublicParams} {C Λ i : α → ℕ} {mi : α → ℤ}
    (hpp : ComputableInPolyTime pp enc encPublicParams)
    (hC : ComputableInPolyTime C enc encNat) (hΛ : ComputableInPolyTime Λ enc encNat)
    (hi : ComputableInPolyTime i enc encNat) (hmi : ComputableInPolyTime mi enc encIntBin) :
    ComputableInPolyTime (fun x => verifyMod (pp x) (C x) (Λ x) (i x) (mi x)) enc encBool := by
  have helen : ComputableInPolyTime (fun x => (pp x).exponents.length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length encNat).comp (encPublicParams_exponents_polyTime hpp))
  have hglen : ComputableInPolyTime (fun x => (pp x).generators.length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length encNat).comp (encPublicParams_generators_polyTime hpp))
  have hei : ComputableInPolyTime (fun x => (pp x).exponents.getD (i x) 0) enc encNat :=
    ComputableInPolyTime.listGetD_binary 0 (encPublicParams_exponents_polyTime hpp) hi
  have hgi : ComputableInPolyTime (fun x => (pp x).generators.getD (i x) 0) enc encNat :=
    ComputableInPolyTime.listGetD_binary 0 (encPublicParams_generators_polyTime hpp) hi
  realize_ppt [verifyMod, Nat.Coprime]

/-- **Incremental commitment-update efficiency**: `updateCommitMod` is computable in polynomial
time. -/
theorem computableInPolyTime_updateCommitMod {pp : α → PublicParams} {C j : α → ℕ} {δ : α → ℤ}
    (hpp : ComputableInPolyTime pp enc encPublicParams)
    (hC : ComputableInPolyTime C enc encNat) (hj : ComputableInPolyTime j enc encNat)
    (hδ : ComputableInPolyTime δ enc encIntBin) :
    ComputableInPolyTime (fun x => updateCommitMod (pp x) (C x) (j x) (δ x)) enc encNat := by
  have hgj : ComputableInPolyTime (fun x => (pp x).generators.getD (j x) 1) enc encNat :=
    ComputableInPolyTime.listGetD_binary 1 (encPublicParams_generators_polyTime hpp) hj
  realize_ppt [updateCommitMod]

/-- **Incremental opening-update efficiency**: `updateOpenMod` is computable in polynomial time. -/
theorem computableInPolyTime_updateOpenMod {pp : α → PublicParams} {Λ i j : α → ℕ} {δ : α → ℤ}
    (hpp : ComputableInPolyTime pp enc encPublicParams)
    (hΛ : ComputableInPolyTime Λ enc encNat) (hi : ComputableInPolyTime i enc encNat)
    (hj : ComputableInPolyTime j enc encNat) (hδ : ComputableInPolyTime δ enc encIntBin) :
    ComputableInPolyTime (fun x => updateOpenMod (pp x) (Λ x) (i x) (j x) (δ x)) enc encNat := by
  realize_ppt [updateOpenMod]

/-- **Root-extraction efficiency**: `extractRootMod` is computable in polynomial time. -/
@[local fun_prop]
theorem computableInPolyTime_extractRootMod {N a : α → ℕ} {es : α → List ℕ} {i : α → ℕ}
    {m₁ m₂ : α → ℤ} {Λ₁ Λ₂ : α → ℕ}
    (hN : ComputableInPolyTime N enc encNat) (ha : ComputableInPolyTime a enc encNat)
    (hes : ComputableInPolyTime es enc (encList encNat))
    (hi : ComputableInPolyTime i enc encNat)
    (hm₁ : ComputableInPolyTime m₁ enc encIntBin) (hm₂ : ComputableInPolyTime m₂ enc encIntBin)
    (hΛ₁ : ComputableInPolyTime Λ₁ enc encNat) (hΛ₂ : ComputableInPolyTime Λ₂ enc encNat) :
    ComputableInPolyTime
      (fun x => extractRootMod (N x) (a x) (es x) (i x) (m₁ x) (m₂ x) (Λ₁ x) (Λ₂ x))
      enc encNat := by
  have hei : ComputableInPolyTime (fun x => (es x).getD (i x) 0) enc encNat :=
    ComputableInPolyTime.listGetD_binary 0 hes hi
  realize_ppt [extractRootMod]

end PolyTime

/-! ### Position-binding game and setup distributions -/

/-- An adversary's output in the Catalano–Fiore position-binding game: a commitment `C`, a position
`i`, two messages `m₁` and `m₂`, and two openings `Λ₁` and `Λ₂`. -/
structure Equivocation where
  /-- The commitment `C`. -/
  commitment : ℕ
  /-- The target position `i`. -/
  pos : ℕ
  /-- The first message `m₁`. -/
  msg₁ : ℤ
  /-- The second message `m₂`. -/
  msg₂ : ℤ
  /-- The opening `Λ₁` to `m₁`. -/
  open₁ : ℕ
  /-- The opening `Λ₂` to `m₂`. -/
  open₂ : ℕ

/-- Encoding of an equivocation: `C`, `i`, `m₁`, `m₂`, `Λ₁`, and `Λ₂` in binary. -/
enc_structure encEquivocation : Equivocation where
  commitment : encNat, pos : encNat, msg₁ : encIntBin, msg₂ : encIntBin,
  open₁ : encNat, open₂ : encNat

/-- An equivocation is valid for `pp` when `pos < pp.exponents.length`, `msg₁ ≠ msg₂`, both messages
lie in `[0, e_pos)`, and both openings pass `verifyMod` against `commitment`. -/
@[expose] def Equivocation.isValid (pp : PublicParams) (eqv : Equivocation) : Bool :=
  decide (eqv.pos < pp.exponents.length) &&
    decide (eqv.msg₁ ≠ eqv.msg₂) &&
    decide (0 ≤ eqv.msg₁) && decide (eqv.msg₁ < pp.exponents.getD eqv.pos 0) &&
    decide (0 ≤ eqv.msg₂) && decide (eqv.msg₂ < pp.exponents.getD eqv.pos 0) &&
    verifyMod pp eqv.commitment eqv.open₁ eqv.pos eqv.msg₁ &&
    verifyMod pp eqv.commitment eqv.open₂ eqv.pos eqv.msg₂

/-- An adversary of the Catalano–Fiore position-binding game: given the security parameter and
`PublicParams`, outputs a candidate `Equivocation`. -/
abbrev PositionBindingAdversary : Type := ℕ → PublicParams → ProbComp Equivocation

/-- A position-binding adversary is uniform strict PPT when one machine reads `(1ⁿ, pp)` on
`encProd encUnary encPublicParams` and writes its equivocation on `encEquivocation`. -/
@[expose] def PositionBindingAdversary.IsPPT (A : PositionBindingAdversary) : Prop :=
  IsPPTOn (encProd encUnary encPublicParams) encEquivocation fun p => A p.1 p.2

/-- The computational position-binding game: sample `pp ← setup n`, run `A n pp`, and accept when
`A` outputs a valid equivocation for `pp`. -/
@[expose] noncomputable def positionBindingGame (setup : ℕ → PMF PublicParams)
    (A : PositionBindingAdversary) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun pp => do
    let eqv ← A n pp
    return eqv.isValid pp

/-- Computational position binding for a parameter setup law `setup`: every uniform strict PPT
adversary wins `positionBindingGame` with negligible probability. -/
@[expose] def PositionBinding (setup : ℕ → PMF PublicParams) : Prop :=
  ∀ A : PositionBindingAdversary, A.IsPPT →
    Negligible fun n => Game.succProbability (positionBindingGame setup A n)

/-- Unknown-order group VC setup: sample `(N, a) ← setup n` and attach `primes n` and their
precomputed generators. -/
@[expose] noncomputable def guoVCSetup (setup : ℕ → PMF GUOParams) (primes : ℕ → List ℕ)
    (n : ℕ) : PMF PublicParams :=
  (setup n).map fun p => derivePublicParams p.modulus p.base (primes n)

/-- RSA-group VC setup: sample an RSA modulus `N` from `gen n` and a uniform unit base
`a ∈ (ZMod N)ˣ` via `rsaGUOSetup gen`, then attach `primes n` and their precomputed generators. -/
@[expose] noncomputable def rsaVCSetup (gen : RSAGen) (primes : ℕ → List ℕ)
    (n : ℕ) : PMF PublicParams :=
  guoVCSetup (rsaGUOSetup gen) primes n

/-- Replace the public/private exponents of an `RSADesc` with `e'` and its modular inverse modulo
`desc.totient` whenever `Nat.Coprime e' desc.totient`, keeping `desc` unchanged otherwise. -/
@[expose] def withExponent (desc : RSADesc) (e' : ℕ) : RSADesc where
  p := desc.p
  q := desc.q
  e := if Nat.Coprime e' desc.totient then e' else desc.e
  d := if Nat.Coprime e' desc.totient then BinaryGcd.modInv e' desc.totient else desc.d
  hp := desc.hp
  hq := desc.hq
  hpq := desc.hpq
  he := by
    split_ifs with h
    · exact h
    · exact desc.he
  hed := by
    split_ifs with h
    · exact BinaryGcd.mul_modInv_modEq_one (Nat.zero_lt_of_lt desc.totient_gt_one) h
    · exact desc.hed

/-- RSA key generator pairing a modulus from `gen n` with a uniformly chosen exponent from
`primes n` (falling back to `gen n` when `primes n` is empty). -/
@[expose] noncomputable def rsaGenWithExponents (gen : RSAGen) (primes : ℕ → List ℕ)
    (n : ℕ) : PMF RSADesc :=
  if h : 0 < (primes n).length then
    haveI : Nonempty (Fin (primes n).length) := ⟨⟨0, h⟩⟩
    do
      let desc ← gen n
      let i ← PMF.uniformOfFintype (Fin (primes n).length)
      return withExponent desc ((primes n)[i.val]'i.isLt)
  else gen n

/-! ### Reduction from position binding to standard RSA (`RSAOneWay` / `RSAUnitOneWay`) -/

/-- Explicit PPT reduction from Catalano–Fiore position binding to RSA inversion: given `(n, (N, e),
y)`, derive `pp = derivePublicParams N y (primes n)`, run `A n pp`, and return `extractRootMod` on
the adversary's output. The reduction does not inspect `e`, so `pp` is independent of the target
exponent index. -/
@[expose] def positionBindingToRSA (primes : ℕ → List ℕ) (A : PositionBindingAdversary) :
    RSAInverter :=
  fun n pk y =>
    (fun eqv => ⟨extractRootMod pk.N y (primes n) eqv.pos eqv.msg₁ eqv.msg₂ eqv.open₁ eqv.open₂,
      extractRootMod_lt y.pos _ _ _ _ _ _ _⟩) <$> A n (derivePublicParams pk.N y (primes n))

/-- `positionBindingToRSA primes A` is a uniform strict PPT `RSAInverter` whenever `primes` is
computable in polynomial time from the unary security parameter and `A` is PPT. -/
theorem isPPT_positionBindingToRSA {primes : ℕ → List ℕ}
    (hprimes : ComputableInPolyTime primes encUnary (encList encNat))
    {A : PositionBindingAdversary} (hA : A.IsPPT) :
    (positionBindingToRSA primes A).IsPPT := by
  have hprep : ComputableInPolyTime
      (fun x : RSAInput =>
        (x.secParam, derivePublicParams x.publicKey.N x.challenge (primes x.secParam)))
      encRSAInput (encProd encUnary encPublicParams) := by
    have hp : ComputableInPolyTime (fun x : RSAInput => primes x.secParam)
        encRSAInput (encList encNat) :=
      hprimes.comp (by fun_prop)
    have hpp : ComputableInPolyTime
        (fun x : RSAInput => derivePublicParams x.publicKey.N (x.challenge : ℕ) (primes x.secParam))
        encRSAInput encPublicParams :=
      computableInPolyTime_derivePublicParams (by fun_prop) (by fun_prop) hp
    exact (by fun_prop : ComputableInPolyTime (fun x : RSAInput => x.secParam)
      encRSAInput encUnary).prod hpp
  have hout : ComputableInPolyTime
      (fun q : RSAInput × Equivocation =>
        extractRootMod q.1.publicKey.N q.1.challenge (primes q.1.secParam)
          q.2.pos q.2.msg₁ q.2.msg₂ q.2.open₁ q.2.open₂)
      (encProd encRSAInput encEquivocation) encNat := by
    have hp : ComputableInPolyTime (fun q : RSAInput × Equivocation => primes q.1.secParam)
        (encProd encRSAInput encEquivocation) (encList encNat) :=
      hprimes.comp (by fun_prop)
    exact computableInPolyTime_extractRootMod (by fun_prop) (by fun_prop) hp
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  exact ((hA.preprocess hprep).map_with
    (f := fun x eqv =>
      extractRootMod x.publicKey.N x.challenge (primes x.secParam)
        eqv.pos eqv.msg₁ eqv.msg₂ eqv.open₁ eqv.open₂) hout).congr fun x => by
    simp only [positionBindingToRSA, Functor.map_map]

/-- Helper: extracting the validity facts from `Equivocation.isValid`. -/
private theorem extractRootMod_pow_modEq_of_isValid {N a : ℕ}
    {es : List ℕ} (hnd : es.Nodup) (hprimes : ∀ e ∈ es, e.Prime) {eqv : Equivocation}
    (hvalid : eqv.isValid (derivePublicParams N a es) = true) :
    ∃ (hi : eqv.pos < es.length), 0 < N ∧
      extractRootMod N a es eqv.pos eqv.msg₁ eqv.msg₂ eqv.open₁ eqv.open₂ ^ (es[eqv.pos]'hi) ≡
        a [MOD N] := by
  simp only [Equivocation.isValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨⟨⟨⟨⟨⟨⟨hi, hne⟩, hm₁⟩, hm₁'⟩, hm₂⟩, hm₂'⟩, h₁⟩, h₂⟩ := hvalid
  dsimp only [derivePublicParams] at hi hm₁' hm₂'
  rw [List.getD_eq_getElem es 0 hi] at hm₁' hm₂'
  exact ⟨hi, pos_modulus_of_verifyMod h₁,
    extractRootMod_pow_modEq_of_prime hnd hprimes hi h₁ h₂ hne hm₁ hm₁' hm₂ hm₂'⟩

/-- **Per-parameter reduction bound to unit-preimage RSA**: at every security parameter `n` where
`primes n` consists of distinct primes coprime to `φ(N)` on the support of `gen n`, the
position-binding success probability of `A` is at most `(primes n).length` times the success
probability of `positionBindingToRSA primes A` in `rsaUnitInversionGame`. -/
theorem succProbability_positionBindingGame_le_rsaUnitInversionGame (gen : RSAGen)
    (primes : ℕ → List ℕ) (A : PositionBindingAdversary) (n : ℕ)
    (hnd : (primes n).Nodup) (hprimes : ∀ e ∈ primes n, e.Prime)
    (hcop : ∀ desc ∈ (gen n).support, ∀ e ∈ primes n, Nat.Coprime e desc.totient) :
    Game.succProbability (positionBindingGame (rsaVCSetup gen primes) A n) ≤
      ((primes n).length : ℝ≥0) *
        Game.succProbability (rsaUnitInversionGame (rsaGenWithExponents gen primes)
          (positionBindingToRSA primes A) n) := by
  by_cases hlen : 0 < (primes n).length
  · have : Nonempty (Fin (primes n).length) := ⟨⟨0, hlen⟩⟩
    rw [← ENNReal.coe_le_coe, ENNReal.coe_mul, ENNReal.coe_natCast,
      Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal,
      ← ENNReal.inv_mul_le_iff (Nat.cast_ne_zero.mpr hlen.ne') (ENNReal.natCast_ne_top _),
      rsaUnitInversionGame_eq_uniform_challenge, rsaGenWithExponents, dite_eq_left hlen]
    dsimp only [positionBindingGame, rsaVCSetup, guoVCSetup, rsaGUOSetup, Game.withSetup,
      positionBindingToRSA]
    simp only [pmf_norm, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun desc => ?_
    by_cases hdesc : desc ∈ (gen n).support
    · rw [← mul_assoc, mul_comm ((primes n).length : ℝ≥0∞)⁻¹, mul_assoc,
        PMF.uniformOfFintype_bind_apply (α := Fin (primes n).length), Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le
      change _ ≤ ∑ i : Fin (primes n).length,
          ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun y =>
            (ProbComp.eval (A n (derivePublicParams desc.modulus
              (y : ZMod desc.modulus).val (primes n)))).bind fun eqv =>
            PMF.pure (decide (rsaEval desc.modulus
              (withExponent desc ((primes n)[i.val]'i.isLt)).e
              (extractRootMod desc.modulus (y : ZMod desc.modulus).val (primes n)
                eqv.pos eqv.msg₁ eqv.msg₂ eqv.open₁ eqv.open₂) =
              (y : ZMod desc.modulus).val))) true
      simp_rw [PMF.uniformOfFintype_bind_apply, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      gcongr with y
      simp_rw [PMF.bind_apply]
      rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
      refine tsum_le_tsum fun eqv => ?_
      rw [← Finset.mul_sum]
      by_cases hvalid : eqv.isValid (derivePublicParams desc.modulus
          (y : ZMod desc.modulus).val (primes n)) = true
      · obtain ⟨hi, -, hpow⟩ := extractRootMod_pow_modEq_of_isValid hnd hprimes hvalid
        have hterm : rsaEval desc.modulus ((primes n)[eqv.pos]'hi)
            (extractRootMod desc.modulus (y : ZMod desc.modulus).val (primes n)
              eqv.pos eqv.msg₁ eqv.msg₂ eqv.open₁ eqv.open₂) =
            (y : ZMod desc.modulus).val :=
          Eq.trans hpow (Nat.mod_eq_of_lt (ZMod.val_lt _))
        rw [hvalid, PMF.pure_apply_self, mul_one]
        refine le_mul_of_one_le_right zero_le (le_trans ?_
          (Finset.single_le_sum (fun _ _ => zero_le)
            (Finset.mem_univ (⟨eqv.pos, hi⟩ : Fin (primes n).length))))
        simp [withExponent, ite_eq_left (hcop desc hdesc _ (List.getElem_mem hi)), hterm]
      · rw [Bool.eq_false_iff.mpr hvalid]
        simp
    · rw [PMF.mem_support_iff, not_not] at hdesc
      simp [hdesc]
  · have hzero : positionBindingGame (rsaVCSetup gen primes) A n = PMF.pure false := by
      dsimp only [positionBindingGame, rsaVCSetup, guoVCSetup, Game.withSetup]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun pp hpp => ?_
      obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff ..).mp hpp
      simp only [ProbComp.eval_bind, ProbComp.eval_pure]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun eqv _ => ?_
      simp [Equivocation.isValid, derivePublicParams, Nat.eq_zero_of_not_pos hlen]
    simp [Game.succProbability, hzero]

/-- **Per-parameter reduction bound to standard RSA (`rsaInversionGame`)**: combining
`succProbability_positionBindingGame_le_rsaUnitInversionGame` with Theorem 10.5
(`succProbability_rsaUnitInversionGame_le`). -/
theorem succProbability_positionBindingGame_le_rsaInversionGame (gen : RSAGen)
    (primes : ℕ → List ℕ) (A : PositionBindingAdversary) (n : ℕ)
    (hnd : (primes n).Nodup) (hprimes : ∀ e ∈ primes n, e.Prime)
    (hcop : ∀ desc ∈ (gen n).support, ∀ e ∈ primes n, Nat.Coprime e desc.totient) :
    Game.succProbability (positionBindingGame (rsaVCSetup gen primes) A n) ≤
      ((primes n).length : ℝ≥0) *
        Game.succProbability (rsaInversionGame (rsaGenWithExponents gen primes)
          (unitRSAToRSA (positionBindingToRSA primes A)) n) :=
  (succProbability_positionBindingGame_le_rsaUnitInversionGame gen primes A n hnd hprimes
    hcop).trans (mul_le_mul_of_nonneg_left (succProbability_rsaUnitInversionGame_le _ _ n)
      zero_le)

/-- The list length of a polynomial-time function `primes : ℕ → List ℕ` from unary `n` is
polynomially bounded. -/
private theorem polynomiallyBounded_length_of_computableInPolyTime {primes : ℕ → List ℕ}
    (hprimes : ComputableInPolyTime primes encUnary (encList encNat)) :
    PolynomiallyBounded fun n => (primes n).length := by
  have hb : PolyBounded id (fun n => (encList encNat (primes n)).length) :=
    show PolyBounded (fun n : ℕ => n) (fun n => (encList encNat (primes n)).length) from by
      simpa only [encUnary_apply, List.length_replicate] using hprimes.polyBounded_length
  exact (hb.mono fun n =>
    SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) (primes n))
    |>.polynomiallyBounded

/-- **Position binding from unit-preimage RSA (`RSAUnitOneWay`)**: if `RSAUnitOneWay` holds for
`rsaGenWithExponents gen primes`, `primes` is computable in polynomial time from the unary security
parameter, and eventually `primes n` consists of distinct primes coprime to `φ(N)` on the support of
`gen n`, then `rsaVCSetup gen primes` satisfies `PositionBinding`. -/
theorem positionBinding_of_rsaUnitOneWay {gen : RSAGen} {primes : ℕ → List ℕ}
    (h : RSAUnitOneWay (rsaGenWithExponents gen primes))
    (hprimes_pt : ComputableInPolyTime primes encUnary (encList encNat))
    (hvalid : ∀ᶠ n in Filter.atTop,
      (primes n).Nodup ∧ (∀ e ∈ primes n, e.Prime) ∧
        (∀ desc ∈ (gen n).support, ∀ e ∈ primes n, Nat.Coprime e desc.totient)) :
    PositionBinding (rsaVCSetup gen primes) := by
  intro A hA
  have hneg : Negligible fun n => ((primes n).length : ℝ≥0) *
      Game.succProbability (rsaUnitInversionGame (rsaGenWithExponents gen primes)
        (positionBindingToRSA primes A) n) :=
    (h _ (isPPT_positionBindingToRSA hprimes_pt hA)).polynomiallyBounded_mul
      (polynomiallyBounded_length_of_computableInPolyTime hprimes_pt)
  refine negligible_of_eventually_le hneg ?_
  filter_upwards [hvalid] with n ⟨hnd, hpr, hcop⟩
  exact succProbability_positionBindingGame_le_rsaUnitInversionGame gen primes A n hnd hpr hcop

/-- **Position binding from standard RSA (`RSAOneWay`)**: if `RSAOneWay` holds for
`rsaGenWithExponents gen primes`, `primes` is computable in polynomial time from the unary security
parameter, and eventually `primes n` consists of distinct primes coprime to `φ(N)` on the support of
`gen n`, then `rsaVCSetup gen primes` satisfies `PositionBinding`. -/
theorem positionBinding_of_rsaOneWay {gen : RSAGen} {primes : ℕ → List ℕ}
    (h : RSAOneWay (rsaGenWithExponents gen primes))
    (hprimes_pt : ComputableInPolyTime primes encUnary (encList encNat))
    (hvalid : ∀ᶠ n in Filter.atTop,
      (primes n).Nodup ∧ (∀ e ∈ primes n, e.Prime) ∧
        (∀ desc ∈ (gen n).support, ∀ e ∈ primes n, Nat.Coprime e desc.totient)) :
    PositionBinding (rsaVCSetup gen primes) :=
  positionBinding_of_rsaUnitOneWay h.rsaUnitOneWay hprimes_pt hvalid

/-! ### Tight reduction from position binding to Strong RSA (`StrongRSA`) -/

/-- Explicit PPT reduction from Catalano–Fiore position binding to Strong RSA: given `(n, (N, a))`,
derive `pp = derivePublicParams N a (primes n)`, run `A n pp`, and output the extracted root paired
with the prime exponent `(primes n).getD eqv.pos 0`. -/
@[expose] def positionBindingToStrongRSA (primes : ℕ → List ℕ) (A : PositionBindingAdversary) :
    StrongRSAAdversary := fun n p =>
  (fun eqv => (extractRootMod p.modulus p.base (primes n) eqv.pos eqv.msg₁ eqv.msg₂
      eqv.open₁ eqv.open₂, (primes n).getD eqv.pos 0)) <$>
    A n (derivePublicParams p.modulus p.base (primes n))

/-- `positionBindingToStrongRSA primes A` is a uniform strict PPT `StrongRSAAdversary` whenever
`primes` is computable in polynomial time and `A` is PPT. -/
theorem isPPT_positionBindingToStrongRSA {primes : ℕ → List ℕ}
    (hprimes : ComputableInPolyTime primes encUnary (encList encNat))
    {A : PositionBindingAdversary} (hA : A.IsPPT) :
    (positionBindingToStrongRSA primes A).IsPPT := by
  have hprep : ComputableInPolyTime
      (fun x : ℕ × GUOParams => (x.1, derivePublicParams x.2.modulus x.2.base (primes x.1)))
      (encProd encUnary encGUOParams) (encProd encUnary encPublicParams) := by
    have hp : ComputableInPolyTime (fun x : ℕ × GUOParams => primes x.1)
        (encProd encUnary encGUOParams) (encList encNat) :=
      hprimes.comp (by fun_prop)
    have hpp : ComputableInPolyTime
        (fun x : ℕ × GUOParams => derivePublicParams x.2.modulus x.2.base (primes x.1))
        (encProd encUnary encGUOParams) encPublicParams :=
      computableInPolyTime_derivePublicParams (by fun_prop) (by fun_prop) hp
    exact (by fun_prop : ComputableInPolyTime (fun x : ℕ × GUOParams => x.1)
      (encProd encUnary encGUOParams) encUnary).prod hpp
  have hout : ComputableInPolyTime
      (fun q : (ℕ × GUOParams) × Equivocation =>
        (extractRootMod q.1.2.modulus q.1.2.base (primes q.1.1)
            q.2.pos q.2.msg₁ q.2.msg₂ q.2.open₁ q.2.open₂,
          (primes q.1.1).getD q.2.pos 0))
      (encProd (encProd encUnary encGUOParams) encEquivocation) (encProd encNat encNat) := by
    have hp : ComputableInPolyTime (fun q : (ℕ × GUOParams) × Equivocation => primes q.1.1)
        (encProd (encProd encUnary encGUOParams) encEquivocation) (encList encNat) :=
      hprimes.comp (by fun_prop)
    have hroot : ComputableInPolyTime
        (fun q : (ℕ × GUOParams) × Equivocation =>
          extractRootMod q.1.2.modulus q.1.2.base (primes q.1.1)
            q.2.pos q.2.msg₁ q.2.msg₂ q.2.open₁ q.2.open₂)
        (encProd (encProd encUnary encGUOParams) encEquivocation) encNat :=
      computableInPolyTime_extractRootMod (by fun_prop) (by fun_prop) hp
        (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    have hexp : ComputableInPolyTime
        (fun q : (ℕ × GUOParams) × Equivocation => (primes q.1.1).getD q.2.pos 0)
        (encProd (encProd encUnary encGUOParams) encEquivocation) encNat :=
      ComputableInPolyTime.listGetD_binary 0 hp (by fun_prop)
    exact hroot.prod hexp
  exact ((hA.preprocess hprep).map_with
    (f := fun x eqv =>
      (extractRootMod x.2.modulus x.2.base (primes x.1) eqv.pos eqv.msg₁ eqv.msg₂
        eqv.open₁ eqv.open₂, (primes x.1).getD eqv.pos 0)) hout).congr fun x => by
    simp only [positionBindingToStrongRSA]

/-- **Tight per-parameter reduction bound to Strong RSA**: at every security parameter `n` where
`primes n` consists of distinct primes, the position-binding success probability of `A` is at most
that of `positionBindingToStrongRSA primes A` in `strongRSAGame`. -/
theorem succProbability_positionBindingGame_le_strongRSAGame (setup : ℕ → PMF GUOParams)
    (primes : ℕ → List ℕ) (A : PositionBindingAdversary) (n : ℕ)
    (hnd : (primes n).Nodup) (hprimes : ∀ e ∈ primes n, e.Prime) :
    Game.succProbability (positionBindingGame (guoVCSetup setup primes) A n) ≤
      Game.succProbability (strongRSAGame setup (positionBindingToStrongRSA primes A) n) := by
  dsimp only [positionBindingGame, guoVCSetup, strongRSAGame, Game.withSetup,
    positionBindingToStrongRSA]
  simp only [pmf_norm]
  refine Game.succProbability_bind_mono_on_support (setup n) fun p _ =>
    Game.succProbability_bind_mono_on_support _ fun eqv _ => ?_
  by_cases hvalid : eqv.isValid (derivePublicParams p.modulus p.base (primes n)) = true
  · obtain ⟨hi, hN, hpow⟩ := extractRootMod_pow_modEq_of_isValid hnd hprimes hvalid
    have hei : (primes n).getD eqv.pos 0 = (primes n)[eqv.pos]'hi := List.getD_eq_getElem _ 0 hi
    have hne1 : (primes n)[eqv.pos]'hi ≠ 1 := (hprimes _ (List.getElem_mem hi)).ne_one
    have hsol : isStrongRSASolution p
        (extractRootMod p.modulus p.base (primes n) eqv.pos eqv.msg₁ eqv.msg₂ eqv.open₁ eqv.open₂,
          (primes n).getD eqv.pos 0) = true := by
      rw [isStrongRSASolution_eq_true_iff hN, hei]
      exact ⟨hpow, hne1⟩
    rw [hvalid, hsol]
  · simp [Game.succProbability, Bool.eq_false_iff.mpr hvalid]

/-- **Position binding from Strong RSA**: if `StrongRSA setup` holds, `primes` is computable in
polynomial time, and eventually `primes n` consists of distinct primes, then
`guoVCSetup setup primes` satisfies `PositionBinding`. -/
theorem positionBinding_of_strongRSA {setup : ℕ → PMF GUOParams} {primes : ℕ → List ℕ}
    (h : StrongRSA setup)
    (hprimes_pt : ComputableInPolyTime primes encUnary (encList encNat))
    (hvalid : ∀ᶠ n in Filter.atTop, (primes n).Nodup ∧ ∀ e ∈ primes n, e.Prime) :
    PositionBinding (guoVCSetup setup primes) := by
  intro A hA
  refine negligible_of_eventually_le (h _ (isPPT_positionBindingToStrongRSA hprimes_pt hA)) ?_
  filter_upwards [hvalid] with n ⟨hnd, hpr⟩
  exact succProbability_positionBindingGame_le_strongRSAGame setup primes A n hnd hpr

/-! ### Known-order trapdoor attack and non-vacuity of `PositionBinding` -/

/-- Explicit equivocator given a positive multiple `u n pp` of the order of `pp.base` modulo
`pp.modulus`: commits to `C = 1 % N` with opening `Λ₁ = 1 % N` to `m₁ = 0` at position `0`, and
forges opening `Λ₂ = (a ^ (e₀⁻¹ mod u))⁻¹ ^ ∏_{j ≠ 0} e_j mod N` to `m₂ = 1`. -/
@[expose] def knownOrderEquivocator (u : ℕ → PublicParams → ℕ) : PositionBindingAdversary :=
  fun n pp =>
    let r := knownOrderRoot pp.modulus (u n pp) (pp.exponents.getD 0 0) pp.base
    let Λ₂ := powMod pp.modulus (BinaryGcd.modInv r pp.modulus) (prodExceptList pp.exponents 0)
    pure ⟨1 % pp.modulus, 0, 0, 1, 1 % pp.modulus, Λ₂⟩

/-- `knownOrderEquivocator u` is uniform strict PPT whenever `u` is computable in polynomial
time. -/
theorem isPPT_knownOrderEquivocator {u : ℕ → PublicParams → ℕ}
    (hu : ComputableInPolyTime (fun p : ℕ × PublicParams => u p.1 p.2)
      (encProd encUnary encPublicParams) encNat) :
    (knownOrderEquivocator u).IsPPT := by
  have he0 : ComputableInPolyTime (fun p : ℕ × PublicParams => p.2.exponents.getD 0 0)
      (encProd encUnary encPublicParams) encNat :=
    ComputableInPolyTime.listGetD_binary 0
      (encPublicParams_exponents_polyTime (by fun_prop)) (ComputableInPolyTime.const 0)
  have hpe0 : ComputableInPolyTime (fun p : ℕ × PublicParams => prodExceptList p.2.exponents 0)
      (encProd encUnary encPublicParams) encNat :=
    computableInPolyTime_prodExceptList
      (encPublicParams_exponents_polyTime (by fun_prop)) (ComputableInPolyTime.const 0)
  have hr : ComputableInPolyTime
      (fun p : ℕ × PublicParams =>
        knownOrderRoot p.2.modulus (u p.1 p.2) (p.2.exponents.getD 0 0) p.2.base)
      (encProd encUnary encPublicParams) encNat :=
    computableInPolyTime_powMod (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.binary_modInv' he0 hu)
  have hΛ₂ : ComputableInPolyTime
      (fun p : ℕ × PublicParams =>
        powMod p.2.modulus
          (BinaryGcd.modInv
            (knownOrderRoot p.2.modulus (u p.1 p.2) (p.2.exponents.getD 0 0) p.2.base) p.2.modulus)
          (prodExceptList p.2.exponents 0))
      (encProd encUnary encPublicParams) encNat :=
    computableInPolyTime_powMod (by fun_prop)
      (ComputableInPolyTime.binary_modInv' hr (by fun_prop)) hpe0
  have hfn : ComputableInPolyTime
      (fun p : ℕ × PublicParams =>
        Equivocation.mk (1 % p.2.modulus) 0 0 1 (1 % p.2.modulus)
          (powMod p.2.modulus
            (BinaryGcd.modInv
              (knownOrderRoot p.2.modulus (u p.1 p.2) (p.2.exponents.getD 0 0) p.2.base)
              p.2.modulus)
            (prodExceptList p.2.exponents 0)))
      (encProd encUnary encPublicParams) encEquivocation :=
    encEquivocation_mk_polyTime (by realize_ppt) (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 1) (by realize_ppt) hΛ₂
  exact hfn.isPPTOn

/-- Correctness of `knownOrderEquivocator` on derived parameters when `0 < N`, `es` is nonempty
with `1 < es[0]`, `a ^ u ≡ 1 [MOD N]`, and `Nat.Coprime es[0] u`. -/
theorem isValid_knownOrderEquivocator {N a u : ℕ} {es : List ℕ}
    (hN : 0 < N) (hpos : 0 < es.length) (he1 : 1 < es[0]'hpos)
    (hag : a ^ u ≡ 1 [MOD N]) (hcop : Nat.Coprime (es[0]'hpos) u) :
    Equivocation.isValid (derivePublicParams N a es)
      ⟨1 % N, 0, 0, 1, 1 % N,
        powMod N (BinaryGcd.modInv (knownOrderRoot N u (es.getD 0 0) a) N)
          (prodExceptList es 0)⟩ = true := by
  have hu : 0 < u := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.coprime_zero_right] at hcop
    omega
  have ha : Nat.Coprime a N :=
    (Nat.coprime_pow_left_iff hu a N).mp (by rw [Nat.Coprime, hag.gcd_eq, Nat.gcd_one_left])
  have he0 : es.getD 0 0 = es[0]'hpos := List.getD_eq_getElem es 0 hpos
  have hr_pow : knownOrderRoot N u (es[0]'hpos) a ^ (es[0]'hpos) ≡ a [MOD N] := by
    have h := powMod_knownOrderRoot hu hag hcop
    rwa [powMod_of_ne_zero hN.ne'] at h
  have hr_cop : Nat.Coprime (knownOrderRoot N u (es[0]'hpos) a) N :=
    (Nat.coprime_pow_left_iff (by omega : 0 < es[0]'hpos) _ _).mp (hr_pow.gcd_eq.trans ha)
  have h1_cop : Nat.Coprime (1 % N) N :=
    (ZMod.coprime_mod_iff_coprime 1 N).mpr (Nat.coprime_one_left N)
  have hinv_cop : Nat.Coprime (BinaryGcd.modInv (knownOrderRoot N u (es[0]'hpos) a) N) N :=
    Nat.coprime_of_mul_modEq_one (knownOrderRoot N u (es[0]'hpos) a)
      (by rw [mul_comm]; exact BinaryGcd.mul_modInv_modEq_one hN hr_cop)
  have hΛ₂_cop : Nat.Coprime
      (powMod N (BinaryGcd.modInv (knownOrderRoot N u (es[0]'hpos) a) N) (prodExceptList es 0))
      N := coprime_powMod hinv_cop _
  have hv₁ : verifyMod (derivePublicParams N a es) (1 % N) (1 % N) 0 0 = true := by
    rw [verifyMod_eq_true_iff_verify hN ha]
    refine ⟨hpos, h1_cop, h1_cop, Units.ext ?_⟩
    simp [ZMod.coe_unitOfCoprime]
  have hv₂ : verifyMod (derivePublicParams N a es) (1 % N)
      (powMod N (BinaryGcd.modInv (knownOrderRoot N u (es.getD 0 0) a) N) (prodExceptList es 0))
      0 1 = true := by
    rw [he0, verifyMod_eq_true_iff_verify hN ha]
    refine ⟨hpos, h1_cop, hΛ₂_cop, Units.ext ?_⟩
    have hinv : ((BinaryGcd.modInv (knownOrderRoot N u (es[0]'hpos) a) N : ℕ) : ZMod N) *
        (knownOrderRoot N u (es[0]'hpos) a : ZMod N) = 1 := by
      rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff, mul_comm]
      exact BinaryGcd.mul_modInv_modEq_one hN hr_cop
    have hr_zmod : (knownOrderRoot N u (es[0]'hpos) a : ZMod N) ^ (es[0]'hpos) = (a : ZMod N) := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
      exact hr_pow
    simp only [gen, zpow_one, Units.val_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime,
      natCast_powMod hN.ne', prodExceptList_eq es ⟨0, hpos⟩, ZMod.natCast_mod, Nat.cast_one]
    rw [← pow_mul, mul_comm (prodExcept _ _), pow_mul, ← mul_pow, ← hr_zmod, ← mul_pow,
      hinv, one_pow, one_pow]
  simp only [Equivocation.isValid, Bool.and_eq_true, decide_eq_true_eq]
  dsimp only [derivePublicParams]
  rw [he0] at hv₂ ⊢
  exact ⟨⟨⟨⟨⟨⟨⟨hpos, by omega⟩, le_rfl⟩, by omega⟩, by omega⟩, by omega⟩, hv₁⟩, hv₂⟩

/-- **Non-vacuity / known-order refutation of `PositionBinding`**: if a polynomial-time function
`u` computes a multiple of the order of `a` modulo `N` coprime to `e₀` on the support of
`guoVCSetup setup primes n` infinitely often, then `PositionBinding` fails. -/
theorem not_positionBinding_of_knownOrder {setup : ℕ → PMF GUOParams} {primes : ℕ → List ℕ}
    {u : ℕ → PublicParams → ℕ}
    (hu : ComputableInPolyTime (fun p : ℕ × PublicParams => u p.1 p.2)
      (encProd encUnary encPublicParams) encNat)
    (h : ∃ᶠ n in Filter.atTop, ∃ hpos : 0 < (primes n).length,
      1 < (primes n)[0]'hpos ∧ ∀ p ∈ (setup n).support,
        0 < p.modulus ∧
          p.base ^ u n (derivePublicParams p.modulus p.base (primes n)) ≡ 1 [MOD p.modulus] ∧
          Nat.Coprime ((primes n)[0]'hpos) (u n (derivePublicParams p.modulus p.base (primes n)))) :
    ¬ PositionBinding (guoVCSetup setup primes) := by
  intro hpb
  have hneg := hpb (knownOrderEquivocator u) (isPPT_knownOrderEquivocator hu)
  refine not_negligible_of_frequently_ge one_ne_zero (h.mono fun n hn => ?_) hneg
  obtain ⟨hpos, he1, hsupp⟩ := hn
  have heq : positionBindingGame (guoVCSetup setup primes) (knownOrderEquivocator u) n =
      PMF.pure true := by
    dsimp only [positionBindingGame, guoVCSetup, Game.withSetup]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun pp hpp => ?_
    simp only [PMF.mem_support_map_iff] at hpp
    obtain ⟨p, hp, rfl⟩ := hpp
    obtain ⟨hN, hag, hcop⟩ := hsupp p hp
    rw [knownOrderEquivocator, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    exact congrArg PMF.pure (isValid_knownOrderEquivocator hN hpos he1 hag hcop)
  simp [Game.succProbability, heq]

end Cslib.Crypto.Protocols.CatalanoFioreVC
