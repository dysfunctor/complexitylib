/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ConstantDepth
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Circuit.Arithmetic.CircuitLowerBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BaseDigits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.AffineBound
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import CslibFrontier.Tactic.PolyTime

/-!
# Certified subexponential-time constant-depth hitting-set generator

This module turns `Cslib.Circuits.Arithmetic.constantDepthHittingSet`
(`CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ConstantDepth`) into an explicit,
uniform, machine-certified hitting-set generator with native multi-tape Turing-machine runtime
bounds:

1. **Natural-number generator (`evalConstantDepthPoint`,
   `constantDepthHittingList`):** evaluates `IMM_{ν, δ}` (with `ν = dim t n`, `δ = depth t n`)
   via `δ` vector-matrix multiplications on each Reed–Solomon design block
   `ConstantDepthHittingSet.block t n i` (using `Cslib.bertrandPrime` and explicit base-`q`
   digit coefficients). Enumerating grid seeds in `{0, …, n ^ c * δ} ^ (m * q)` via little-endian
   base-`(n ^ c * δ + 1)` digit expansion (`Cslib.Radix.baseDigits`) produces a
   computable list `constantDepthHittingList c t n : List (List ℕ)` of natural-number points whose
   coordinatewise cast into **every** field `K` coincides exactly with
   `constantDepthHittingSet K c t n` (`mem_constantDepthHittingSet_iff`).
2. **Per-seed polynomial-time certificate (`computableInPolyTime_evalConstantDepthPoint`):**
   evaluating `evalConstantDepthPoint t n seed` from unary `n` and binary-encoded `seed : List ℕ`
   runs in deterministic polynomial time on a multi-tape Turing machine.
3. **Full hitting-set subexponential-time enumeration (`computableInO_constantDepthHittingList`,
   `computableInO_constantDepthHittingList_rpow`):** enumerating the full hitting-set list
   `constantDepthHittingList c t n` from unary `n` runs in native multi-tape time and charged
   space `O(2 ^ 2 ^ (⌊log₂ n⌋ / t))` for every `t ≥ 1`, and `O(2 ^ ⌈n ^ ε⌉₊)` for every real
   `ε > 0` at `t = ⌈ε⁻¹⌉₊`.

## Relation to the literature

This certifies the explicit subexponential-time hitting-set generator underlying the low-depth
black-box PIT pipeline of [LimayeSrinivasanTavenas2021], [ChouKumarSolomon2019], and
[BhattacharjeeEtAl2025] over fields of characteristic zero (with natural-number hitting points
casting uniformly into every `CharZero` field). The companion module
`CslibFrontier.Computability.Circuit.Arithmetic.PIT.ConstantDepth` combines this generator with
certified rational evaluation to place constant-depth formula and simple-circuit PIT over `ℚ` in
`SUBEXP`. Primary-source locator verification and `CslibFrontierResults` registration remain open
under #891.

## Main definitions

* `Cslib.Circuits.Arithmetic.evalConstantDepthPoint`: single-seed point generator.
* `Cslib.Circuits.Arithmetic.constantDepthHittingList`: full hitting-set enumeration.

## Main results

* `Cslib.Circuits.Arithmetic.evalConstantDepthPoint_getD_cast`: `evalConstantDepthPoint` agrees
  with `nwGenerator` on `ConstantDepthHittingSet.block` over every commutative semiring.
* `Cslib.Circuits.Arithmetic.mem_constantDepthHittingSet_iff`: `constantDepthHittingList c t n`
  casts to `constantDepthHittingSet K c t n` over every field `K`.
* `Cslib.Circuits.Arithmetic.eventually_hits_constantDepthHittingList_formula`: over every
  `CharZero` field, `constantDepthHittingList c t n` eventually hits every nonzero polynomial
  computed by a constant-depth `SPFormula` of polynomial node count.
* `Cslib.Circuits.Arithmetic.eventually_hits_constantDepthHittingList_circuit`: over every
  `CharZero` field, `constantDepthHittingList ((c + 2) * (2 * Δ + 1)) t n` eventually hits every
  nonzero polynomial computed by a simple constant-depth `SPCircuit` of polynomial size.
* `Cslib.Circuits.Arithmetic.computableInPolyTime_evalConstantDepthPoint`: polynomial-time
  per-seed point generation.
* `Cslib.Circuits.Arithmetic.computableInO_constantDepthHittingList`,
  `Cslib.Circuits.Arithmetic.computableInO_constantDepthHittingList_rpow`: certified
  subexponential-time full hitting-set enumeration.

## References

* [N. Limaye, S. Srinivasan, S. Tavenas, *Superpolynomial lower bounds against low-depth algebraic
  circuits*][LimayeSrinivasanTavenas2021]
* [C.-N. Chou, M. Kumar, N. Solomon, *Closure results for polynomial
  factorization*][ChouKumarSolomon2019]
* [S. Bhattacharjee, M. Kumar, S. Rai, V. Ramanathan, R. Saptharishi, S. Saraf, *Closure under
  factorization from a result of Furstenberg*][BhattacharjeeEtAl2025] (unrefereed preprint)
-/

public section

namespace Cslib.Circuits.Arithmetic

open Filter Finset MvPolynomial Turing.MultiTapeTM ConstantDepthHittingSet Cslib.Radix

/-! ### Vector-matrix evaluation of `IMM_{ν, δ}` -/

/-- One vector-matrix multiplication step for `IMM_{ν, δ}`: given the current `ν`-entry row
vector `v` and flattened matrix entries `entries` starting at block `k`, produce the next row
vector of length `ν`. -/
private def immRowStep (ν : ℕ) (entries : List ℕ) (v : List ℕ) (k : ℕ) : List ℕ :=
  (List.range ν).map fun b =>
    ((List.range ν).map fun a =>
      v.getD a 0 * entries.getD (k * (ν * ν) + a * ν + b) 0).sum

/-- Natural-number evaluation of `IMM_{ν, δ}` on flattened entries indexed by
`k * (ν * ν) + a * ν + b`, computing entry `(0, 0)` of the matrix product via `δ` vector-matrix
multiplications starting from `e₀`. -/
private def evalIMMNat (ν δ : ℕ) (entries : List ℕ) : ℕ :=
  ((List.range δ).foldl (immRowStep ν entries)
    ((List.range ν).map fun a => if a = 0 then 1 else 0)).getD 0 0

private theorem immVarEquiv_symm_val {ν δ : ℕ} (k : Fin δ) (a b : Fin ν) :
    ((immVarEquiv ν δ).symm (k, a, b)).val = k.val * (ν * ν) + a.val * ν + b.val := by
  simp only [immVarEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodCongr_symm,
    Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    finProdFinEquiv, Equiv.coe_fn_mk]
  ring

private theorem sum_range_map_cast {K : Type*} [CommSemiring K] (ν : ℕ) (f : ℕ → ℕ) :
    ((((List.range ν).map f).sum : ℕ) : K) = ∑ a : Fin ν, (f a.val : K) := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Nat.cast_sum,
    Finset.sum_range]

private theorem foldl_immRowStep_spec {K : Type*} [CommSemiring K] (ν : ℕ) [NeZero ν]
    (entries : List ℕ) :
    ∀ r : ℕ,
      let v := (List.range r).foldl (immRowStep ν entries)
        ((List.range ν).map fun a => if a = 0 then 1 else 0)
      v.length = ν ∧ ∀ b : Fin ν,
        ((v.getD b.val 0 : ℕ) : K) =
          (List.ofFn fun k : Fin r =>
            Matrix.of fun a c : Fin ν =>
              (entries.getD (k.val * (ν * ν) + a.val * ν + c.val) 0 : K)).prod 0 b
  | 0 => by
    refine ⟨by simp, fun b => ?_⟩
    simp only [List.range_zero, List.foldl_nil, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range b.isLt, Option.map_some, Option.getD_some,
      List.ofFn_zero, List.prod_nil, Matrix.one_apply]
    by_cases hb : (0 : Fin ν) = b
    · subst hb; simp
    · have hne : b.val ≠ 0 := fun h => hb (Fin.ext h.symm)
      simp [hb, hne]
  | r + 1 => by
    obtain ⟨hlen, hvec⟩ := foldl_immRowStep_spec (K := K) ν entries r
    set v := (List.range r).foldl (immRowStep ν entries)
      ((List.range ν).map fun a => if a = 0 then 1 else 0)
    refine ⟨by simp [List.range_succ, immRowStep], fun b => ?_⟩
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [List.ofFn_succ' (f := fun k : Fin (r + 1) =>
      Matrix.of fun a c : Fin ν => (entries.getD (k.val * (ν * ν) + a.val * ν + c.val) 0 : K)),
      List.concat_eq_append, List.prod_append, List.prod_singleton, Matrix.mul_apply]
    simp only [immRowStep, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range b.isLt, Option.map_some, Option.getD_some, sum_range_map_cast,
      Nat.cast_mul, Matrix.of_apply, Fin.val_last]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← List.getD_eq_getElem?_getD, hvec a]
    rfl

/-- `evalIMMNat ν δ entries` cast into any commutative semiring `K` equals the evaluation of
`(immFormula K ν δ).polynomial` at `v ↦ entries.getD v 0`. -/
private theorem evalIMMNat_eq_eval_immFormula (K : Type*) [CommSemiring K] (ν δ : ℕ) [NeZero ν]
    (entries : List ℕ) :
    ((evalIMMNat ν δ entries : ℕ) : K) =
      MvPolynomial.eval (fun v : Fin (δ * (ν * ν)) => (entries.getD v.val 0 : K))
        (immFormula K ν δ).polynomial := by
  have h0 := (foldl_immRowStep_spec (K := K) ν entries δ).2 0
  rw [show (0 : Fin ν).val = 0 from rfl] at h0
  rw [evalIMMNat, h0]
  have hren : MvPolynomial.eval (fun v : Fin (δ * (ν * ν)) => (entries.getD v.val 0 : K))
      (immFormula K ν δ).polynomial =
      MvPolynomial.eval
        (fun x : Fin δ × Fin ν × Fin ν => (entries.getD ((immVarEquiv ν δ).symm x).val 0 : K))
        (imm K ν δ) := by
    rw [← rename_polynomial_immFormula (K := K) ν, MvPolynomial.eval_rename]
    refine congrArg (fun f => MvPolynomial.eval f _) (funext fun v => ?_)
    simp
  rw [hren, imm]
  change _ = ((MvPolynomial.eval _).mapMatrix (List.ofFn (immMatrix K ν δ)).prod) 0 0
  rw [map_list_prod, List.map_ofFn]
  suffices hlists :
      (List.ofFn fun k : Fin δ =>
        Matrix.of fun a c : Fin ν => (entries.getD (k.val * (ν * ν) + a.val * ν + c.val) 0 : K)) =
      List.ofFn ((MvPolynomial.eval
        (fun x : Fin δ × Fin ν × Fin ν =>
          (entries.getD ((immVarEquiv ν δ).symm x).val 0 : K))).mapMatrix ∘ immMatrix K ν δ) by
    rw [hlists]
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  simp only [List.getElem_ofFn, Function.comp_apply, RingHom.mapMatrix_apply]
  ext a b
  simp only [Matrix.map_apply, immMatrix, Matrix.of_apply, MvPolynomial.eval_X,
    immVarEquiv_symm_val]

/-! ### Explicit constant-depth hitting-set generator -/

/-- The `m = numVars t n` seed entries selected by Reed–Solomon design block `i` from a flattened
seed list of length `m * prime t n`. -/
private def blockEntries (t n i : ℕ) (seed : List ℕ) : List ℕ :=
  (List.range (numVars t n)).map fun v =>
    seed.getD (v * prime t n + blockY t n i v) 0

/-- Evaluates the constant-depth Nisan–Wigderson hitting-set generator on a flattened seed list
`seed : List ℕ`, returning the `n`-coordinate hitting point in `ℕ ^ n`. -/
def evalConstantDepthPoint (t n : ℕ) (seed : List ℕ) : List ℕ :=
  (List.range n).map fun i => evalIMMNat (dim t n) (depth t n) (blockEntries t n i seed)

/-- The `idx`-th grid seed in `{0, …, n ^ c * δ} ^ (m * q)`. -/
private def constantDepthSeed (c t n idx : ℕ) : List ℕ :=
  baseDigits (n ^ c * depth t n + 1) (numVars t n * prime t n) idx

/-- Full computable hitting-set list for `constantDepthHittingSet`: enumerates every grid seed
in `{0, …, n ^ c * δ} ^ (m * q)` and applies `evalConstantDepthPoint`. -/
def constantDepthHittingList (c t n : ℕ) : List (List ℕ) :=
  (List.range ((n ^ c * depth t n + 1) ^ (numVars t n * prime t n))).map fun idx =>
    evalConstantDepthPoint t n (constantDepthSeed c t n idx)

/-- `evalConstantDepthPoint t n seed` has length `n`. -/
@[simp] theorem evalConstantDepthPoint_length (t n : ℕ) (seed : List ℕ) :
    (evalConstantDepthPoint t n seed).length = n := by
  simp [evalConstantDepthPoint]

/-- Coordinate `i < n` of `evalConstantDepthPoint t n seed`, cast into any commutative semiring
`K`, equals the `i`-th coordinate of the Nisan–Wigderson generator evaluated at the corresponding
seed. -/
theorem evalConstantDepthPoint_getD_cast (K : Type*) [CommSemiring K] (t n : ℕ) (seed : List ℕ)
    (i : Fin n) :
    (((evalConstantDepthPoint t n seed).getD i.val 0 : ℕ) : K) =
      MvPolynomial.eval
        (fun p : Fin (numVars t n) × ZMod (prime t n) =>
          (seed.getD (p.1.val * prime t n + p.2.val) 0 : K))
        (nwGenerator (immFormula K (dim t n) (depth t n)).polynomial (block t n) i) := by
  have hget : (evalConstantDepthPoint t n seed).getD i.val 0 =
      evalIMMNat (dim t n) (depth t n) (blockEntries t n i.val seed) := by
    simp [evalConstantDepthPoint, List.getD_eq_getElem?_getD, i.isLt]
  rw [hget, evalIMMNat_eq_eval_immFormula K, nwGenerator_apply, MvPolynomial.eval_rename]
  refine congrArg (fun f => MvPolynomial.eval f _) (funext fun v => ?_)
  simp only [Function.comp_apply, blockEntries, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range v.isLt, Option.map_some, Option.getD_some, block_snd_val]
  rfl

/-- Over **every** field `K`, the points of `constantDepthHittingSet K c t n` are precisely the
coordinatewise casts of `constantDepthHittingList c t n`. -/
theorem mem_constantDepthHittingSet_iff (K : Type*) [Field K] (c t n : ℕ) (x : Fin n → K) :
    x ∈ constantDepthHittingSet K c t n ↔
      ∃ pt ∈ constantDepthHittingList c t n, ∀ i : Fin n, x i = (pt.getD i.val 0 : K) := by
  classical
  set m := numVars t n
  set q := prime t n
  set D := n ^ c * depth t n
  have hqpos : 0 < q := (prime_spec t n).1.pos
  constructor
  · intro hx
    rw [constantDepthHittingSet, generatorHittingSet, mem_image] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hzk : ∀ p : Fin m × ZMod q, ∃ k ≤ D, (k : K) = z p := fun p => by
      obtain ⟨k, hk, hkz⟩ := mem_image.1 (Fintype.mem_piFinset.1 hz p)
      exact ⟨k, Nat.lt_succ_iff.1 (mem_range.1 hk), hkz⟩
    choose k hk_le hk_eq using hzk
    let zFlat : Fin (m * q) → ℕ := fun r =>
      let ab := finProdFinEquiv.symm r
      k (ab.1, (ab.2.val : ZMod q))
    obtain ⟨idx, hidx, hdig⟩ := exists_baseDigits_eq (B := D + 1) zFlat fun r =>
      Nat.lt_succ_of_le (hk_le _)
    refine ⟨evalConstantDepthPoint t n (constantDepthSeed c t n idx),
      List.mem_map.2 ⟨idx, List.mem_range.2 hidx, rfl⟩, fun i => ?_⟩
    rw [evalConstantDepthPoint_getD_cast K t n _ i]
    refine congrArg (fun f => MvPolynomial.eval f _) (funext fun ⟨a, b⟩ => ?_)
    have hr : a.val * q + b.val < m * q := by
      have ha : a.val + 1 ≤ m := a.isLt
      have hb : b.val < q := b.val_lt
      nlinarith
    have hflat := hdig ⟨a.val * q + b.val, hr⟩
    have hsymm : finProdFinEquiv.symm (⟨a.val * q + b.val, hr⟩ : Fin (m * q)) =
        (a, ⟨b.val, b.val_lt⟩) := by
      apply finProdFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      ext
      simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
    simp only [zFlat, hsymm, ZMod.natCast_zmod_val] at hflat
    change z (a, b) = ((baseDigits (D + 1) (m * q) idx).getD (a.val * q + b.val) 0 : K)
    rw [hflat, hk_eq]
  · rintro ⟨pt, hpt, hx⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.1 hpt
    rw [constantDepthHittingSet, generatorHittingSet, mem_image]
    refine ⟨fun p => ((constantDepthSeed c t n idx).getD (p.1.val * q + p.2.val) 0 : K),
      Fintype.mem_piFinset.2 fun ⟨a, b⟩ =>
        mem_image.2 ⟨_, mem_range.2 (getD_baseDigits_lt (Nat.succ_pos D)), rfl⟩,
      funext fun i => ?_⟩
    rw [hx i, evalConstantDepthPoint_getD_cast K t n _ i]

/-- Over every field of characteristic zero, for fixed product-depth `Δ`, exponent `c`, and
`t ≥ 1`, eventually every nonzero polynomial computed by an `SPFormula` of product-depth `≤ Δ`
and `≤ n ^ c` nodes is nonzero on some cast point of `constantDepthHittingList c t n`. -/
theorem eventually_hits_constantDepthHittingList_formula (K : Type*) [Field K] [CharZero K]
    (Δ c t : ℕ) (ht : 1 ≤ t) :
    ∀ᶠ n in atTop, ∀ C : SPFormula K n,
      C.productDepth ≤ Δ → C.nodeCount ≤ n ^ c → C.polynomial ≠ 0 →
      ∃ pt ∈ constantDepthHittingList c t n,
        MvPolynomial.eval (fun i : Fin n => (pt.getD i.val 0 : K)) C.polynomial ≠ 0 := by
  filter_upwards [eventually_isHittingSet_constantDepthHittingSet K Δ c t ht] with n hH C hΔ hs h0
  obtain ⟨x, hx, hne⟩ := hH C.polynomial ⟨C, rfl, hΔ, hs⟩ h0
  obtain ⟨pt, hpt, hxeq⟩ := (mem_constantDepthHittingSet_iff K c t n x).1 hx
  refine ⟨pt, hpt, ?_⟩
  have hfun : (fun i : Fin n => (pt.getD i.val 0 : K)) = x := funext fun i => (hxeq i).symm
  rwa [hfun]

/-- Over every field of characteristic zero, for fixed product-depth `Δ`, exponent `c`, and
`t ≥ 1`, eventually every nonzero polynomial computed by a simple `SPCircuit` of product-depth
`≤ Δ` and `≤ n ^ c` gates is nonzero on some cast point of
`constantDepthHittingList ((c + 2) * (2 * Δ + 1)) t n`. -/
theorem eventually_hits_constantDepthHittingList_circuit (K : Type*) [Field K] [CharZero K]
    (Δ c t : ℕ) (ht : 1 ≤ t) :
    ∀ᶠ n in atTop, ∀ C : SPCircuit K n,
      C.IsSimple → C.productDepth ≤ Δ → C.size ≤ n ^ c → C.polynomial ≠ 0 →
      ∃ pt ∈ constantDepthHittingList ((c + 2) * (2 * Δ + 1)) t n,
        MvPolynomial.eval (fun i : Fin n => (pt.getD i.val 0 : K)) C.polynomial ≠ 0 := by
  filter_upwards [eventually_isHittingSet_constantDepthHittingSet_circuit K Δ c t ht] with
    n hH C hsimp hΔ hs h0
  obtain ⟨x, hx, hne⟩ := hH C.polynomial ⟨C, hsimp, rfl, hΔ, hs⟩ h0
  obtain ⟨pt, hpt, hxeq⟩ :=
    (mem_constantDepthHittingSet_iff K ((c + 2) * (2 * Δ + 1)) t n x).1 hx
  refine ⟨pt, hpt, ?_⟩
  have hfun : (fun i : Fin n => (pt.getD i.val 0 : K)) = x := funext fun i => (hxeq i).symm
  rwa [hfun]

/-! ### Certified polynomial-time per-seed generation -/

section PolyTimeCerts

open ComputableInPolyTime

attribute [local fun_prop] binary_mod'

@[local fun_prop]
private theorem computableInPolyTime_dim (t : ℕ) :
    ComputableInPolyTime (dim t) encUnary encUnary := by
  have hpow : ComputableInPolyTime (fun n : ℕ => 2 ^ (Nat.log 2 n / (8 * t)))
      encUnary encNat := by
    polytime
  have hmin : ComputableInPolyTime (fun n : ℕ => min (n + 1) (2 ^ (Nat.log 2 n / (8 * t))))
      encUnary encUnary := by
    polytime
  refine hmin.of_enc_eq fun n => congrArg encUnary ?_
  have hle : dim t n ≤ n + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [dim]
    · calc dim t n = 2 ^ (Nat.log 2 n / (8 * t)) := rfl
        _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right two_pos (Nat.div_le_self _ _)
        _ ≤ n := Nat.pow_log_le_self 2 hn.ne'
        _ ≤ n + 1 := Nat.le_succ n
  exact (Nat.min_eq_right hle).symm

@[local fun_prop]
private theorem computableInPolyTime_depth (t : ℕ) :
    ComputableInPolyTime (depth t) encUnary encUnary := by
  unfold depth; polytime

@[local fun_prop]
private theorem computableInPolyTime_numVars (t : ℕ) :
    ComputableInPolyTime (numVars t) encUnary encUnary := by
  unfold numVars; polytime

@[local fun_prop]
private theorem computableInPolyTime_prime (t : ℕ) :
    ComputableInPolyTime (prime t) encUnary encUnary := by
  change ComputableInPolyTime (fun n => Cslib.bertrandPrime (max (numVars t n) 2)) encUnary encUnary
  polytime

@[local fun_prop]
private theorem computableInPolyTime_coeffNat {α : Type} {enc : α ↪ List Bool} (t : ℕ)
    {n i j : α → ℕ} (hn : ComputableInPolyTime n enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => coeffNat t (n a) (i a) (j a)) enc encNat := by
  unfold coeffNat; polytime

@[local fun_prop]
private theorem computableInPolyTime_blockY {α : Type} {enc : α ↪ List Bool} (t : ℕ)
    {n i x : α → ℕ} (hn : ComputableInPolyTime n enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a => blockY t (n a) (i a) (x a)) enc encNat := by
  unfold blockY
  have hterms : ComputableInPolyTime
      (fun a => (List.range (8 * t + 2)).map fun j => coeffNat t (n a) (i a) j * x a ^ j)
      enc (encList encNat) := by
    polytime
  polytime

@[local fun_prop]
private theorem computableInPolyTime_blockEntries {α : Type} {enc : α ↪ List Bool} (t : ℕ)
    {n i : α → ℕ} {seed : α → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (hseed : ComputableInPolyTime seed enc (encList encNat)) :
    ComputableInPolyTime (fun a => blockEntries t (n a) (i a) (seed a)) enc (encList encNat) := by
  unfold blockEntries
  refine mapWithInput (encA := encUnary) (by polytime) ?_
  exact listGetD_binary 0 (encL := encList encNat) (by polytime) (by polytime)

private theorem immRowStep_entry_bound {ν B k : ℕ} {entries v : List ℕ}
    (hent : ∀ e ∈ entries, e < 2 ^ B) {M : ℕ} (hv : ∀ a ∈ v, a ≤ M)
    {x : ℕ} (hx : x ∈ immRowStep ν entries v k) :
    x ≤ ν * (M * 2 ^ B) := by
  unfold immRowStep at hx
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
  have hterm : ∀ a ∈ List.range ν,
      v.getD a 0 * entries.getD (k * (ν * ν) + a * ν + b) 0 ≤ M * 2 ^ B := by
    intro a _
    have h1 : v.getD a 0 ≤ M := List.getD_le_of_forall_le hv a
    have h2 : entries.getD (k * (ν * ν) + a * ν + b) 0 ≤ 2 ^ B :=
      List.getD_le_of_forall_le (fun _ he => (hent _ he).le) _
    exact Nat.mul_le_mul h1 h2
  calc ((List.range ν).map fun a => v.getD a 0 * entries.getD (k * (ν * ν) + a * ν + b) 0).sum
      ≤ ((List.range ν).map fun a => v.getD a 0 * entries.getD (k * (ν * ν) + a * ν + b) 0).length
          * (M * 2 ^ B) := by
        simpa only [smul_eq_mul] using List.sum_le_length_nsmul _ (M * 2 ^ B) fun y hy => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
          exact hterm a ha
    _ = ν * (M * 2 ^ B) := by simp

private theorem computableInPolyTime_immRowStep :
    ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × List ℕ) × ℕ => immRowStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary (encList encNat)) (encList encNat)) encUnary)
      (encList encNat) := by
  let enc2 := encProd (encProd (encProd (encProd (encProd encUnary (encList encNat))
    (encList encNat)) encUnary) encUnary) encUnary
  unfold immRowStep
  refine mapWithInput (encA := encUnary) (by polytime) ?_
  refine binary_sum.comp (mapWithInput (encA := encUnary) (by polytime) ?_)
  have _ : ComputableInPolyTime
      (fun r : (((((ℕ × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) =>
        r.1.1.1.1.2.getD (r.1.1.2 * (r.1.1.1.1.1 * r.1.1.1.1.1) + r.2 * r.1.1.1.1.1 + r.1.2) 0)
      enc2 encNat :=
    listGetD_binary 0 (encA := encNat) (encL := encList encNat) (by polytime) (by polytime)
  polytime

private theorem length_encList_imm_bound {ν δ lenE m : ℕ} {v : List ℕ}
    (hlenv : v.length = ν) (hm : m ≤ δ)
    (hv : ∀ x ∈ v, x ≤ (max ν 1 * 2 ^ lenE) ^ m) :
    (encList encNat v).length ≤ ν * (2 * (δ * (ν + 1 + lenE) + 1) + 1) := by
  refine length_encList_le_mul encNat hlenv.le fun x hx => length_encNat_le_of_lt_two_pow ?_
  have hbase : max ν 1 * 2 ^ lenE ≤ 2 ^ (ν + 1 + lenE) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (max_le
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))) Nat.one_le_two_pow)
  have hpow : (max ν 1 * 2 ^ lenE) ^ m ≤ 2 ^ (δ * (ν + 1 + lenE)) :=
    (Nat.pow_le_pow_left hbase m).trans <| by
      rw [← pow_mul, Nat.mul_comm]
      exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ hm)
  exact (hv x hx).trans_lt (hpow.trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega)))

@[local fun_prop]
private theorem computableInPolyTime_evalIMMNat {α : Type} {enc : α ↪ List Bool}
    {ν δ : α → ℕ} {entries : α → List ℕ}
    (hν : ComputableInPolyTime ν enc encUnary) (hδ : ComputableInPolyTime δ enc encUnary)
    (hent : ComputableInPolyTime entries enc (encList encNat)) :
    ComputableInPolyTime (fun a => evalIMMNat (ν a) (δ a) (entries a)) enc encNat := by
  let encIn := encProd (encProd encUnary encUnary) (encList encNat)
  let encPar := encProd encUnary (encList encNat)
  have hfold := (foldlWith_spec (encIn := encIn) (encA := encUnary) (encB := encList encNat)
    (encL := encList encUnary) (encP := encPar)
    (par := fun q => (q.1.1, q.2)) (list := fun q => List.range q.1.2)
    (init := fun q => (List.range q.1.1).map fun a => if a = 0 then 1 else 0)
    (step := fun par v k => immRowStep par.1 par.2 v k)
    (by polytime) (by polytime) (by polytime) computableInPolyTime_immRowStep
    (invariant := fun q consumed v =>
      v.length = q.1.1 ∧
        ∀ x ∈ v, x ≤ (max q.1.1 1 * 2 ^ (encList encNat q.2).length) ^ consumed.length)
    (fun q => ⟨by simp, fun x hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      simp only [List.length_nil, pow_zero]
      split_ifs <;> omega⟩)
    (fun q consumed v k _ hinv => by
      have hent' : ∀ e ∈ q.2, e < 2 ^ (encList encNat q.2).length := fun e he =>
        (Nat.lt_size_self e).trans_le (Nat.pow_le_pow_right two_pos (by
          have h := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
            q.2 e he
          rwa [encNat_apply, Nat.size_eq_bits_len] at h))
      refine ⟨by simp [immRowStep], fun x hx => ?_⟩
      simp only [List.length_append, List.length_singleton, pow_succ]
      calc x ≤ q.1.1 * ((max q.1.1 1 * 2 ^ (encList encNat q.2).length) ^ consumed.length *
              2 ^ (encList encNat q.2).length) := immRowStep_entry_bound hent' hinv.2 hx
        _ ≤ max q.1.1 1 * ((max q.1.1 1 * 2 ^ (encList encNat q.2).length) ^ consumed.length *
              2 ^ (encList encNat q.2).length) := by gcongr; exact le_max_left _ _
        _ = (max q.1.1 1 * 2 ^ (encList encNat q.2).length) ^ consumed.length *
              (max q.1.1 1 * 2 ^ (encList encNat q.2).length) := by ring)
    (size := fun q =>
      q.1.1 * (2 * (q.1.2 * (q.1.1 + 1 + (encList encNat q.2).length) + 1) + 1))
    (by growth_poly)
    (fun q consumed v hpre hinv =>
      length_encList_imm_bound hinv.1 (by simpa only [List.length_range] using hpre.length_le)
        hinv.2)).1
  exact (listGetDWithInput (encA := encNat) hfold (const 0) 0).comp
    (show ComputableInPolyTime (fun a => ((ν a, δ a), entries a)) enc encIn by polytime)

/-- Evaluating the constant-depth hitting-set generator on a single seed list runs in polynomial
time in unary `n` and the binary-encoded seed `seed : List ℕ`. -/
theorem computableInPolyTime_evalConstantDepthPoint (t : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List ℕ => evalConstantDepthPoint t p.1 p.2)
      (encProd encUnary (encList encNat)) (encList encNat) := by
  unfold evalConstantDepthPoint
  polytime

/-! ### Certified subexponential-time full hitting-set enumeration -/

/-- Unary exponent bound `E(c, t, n) = (⌊log₂ (n ^ c * δ + 1)⌋ + 1) * (m * q)` such that the
total grid size `(n ^ c * δ + 1) ^ (m * q)` is at most `2 ^ E(c, t, n)` for every `n`. -/
private def constantDepthExponent (c t n : ℕ) : ℕ :=
  (Nat.log 2 (n ^ c * depth t n + 1) + 1) * (numVars t n * prime t n)

private theorem gridSize_le_two_pow_exponent (c t n : ℕ) :
    (n ^ c * depth t n + 1) ^ (numVars t n * prime t n) ≤
      2 ^ constantDepthExponent c t n := by
  rw [constantDepthExponent, pow_mul (2 : ℕ)]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two _).le _

@[local fun_prop]
private theorem computableInPolyTime_gridSide (c t : ℕ) :
    ComputableInPolyTime (fun n : ℕ => n ^ c * depth t n + 1) encUnary encNat := by
  polytime

private theorem computableInPolyTime_constantDepthExponent (c t : ℕ) :
    ComputableInPolyTime (constantDepthExponent c t) encUnary encUnary := by
  unfold constantDepthExponent
  polytime

private def constantDepthHittingListCapped (c t n cap : ℕ) : List (List ℕ) :=
  (List.range (min cap ((n ^ c * depth t n + 1) ^ (numVars t n * prime t n)))).map fun idx =>
    evalConstantDepthPoint t n (constantDepthSeed c t n idx)

private theorem computableInPolyTime_constantDepthHittingListCapped (c t : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => constantDepthHittingListCapped c t p.1 p.2)
      (encProd encUnary encUnary) encNatPointList := by
  unfold constantDepthHittingListCapped constantDepthSeed
  refine mapWithInput (encA := encUnary) (by polytime) ?_
  have harg : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ =>
        (q.1.1, baseDigits (q.1.1 ^ c * depth t q.1.1 + 1) (numVars t q.1.1 * prime t q.1.1) q.2))
      (encProd (encProd encUnary encUnary) encUnary) (encProd encUnary (encList encNat)) := by
    polytime
  exact ((computableInPolyTime_evalConstantDepthPoint t).comp harg).of_enc_eq fun _ => rfl

private theorem constantDepthExponent_le {c t n : ℕ} (ht : 1 ≤ t) :
    constantDepthExponent c t n ≤
      96 * t * (c + 1) * (Nat.log 2 n / (8 * t) + 1) * 2 ^ (6 * (Nat.log 2 n / (8 * t))) := by
  set L := Nat.log 2 n
  set r := L / (8 * t)
  have hνr : dim t n = 2 ^ r := rfl
  have hlogD : Nat.log 2 (n ^ c * depth t n + 1) + 1 ≤ 2 * (L + 1) * (c + 1) := by
    have hlog := Nat.log_mono_right (b := 2) (gridSize_le_two_pow c t n)
    rw [Nat.log_pow one_lt_two] at hlog
    have h1 : 1 ≤ (L + 1) * (c + 1) := Nat.mul_pos (Nat.succ_pos L) (Nat.succ_pos c)
    nlinarith
  have hmq : numVars t n * prime t n ≤ 6 * dim t n ^ 6 := numVars_mul_prime_le t n
  have hL1 : L + 1 ≤ 8 * t * (r + 1) := Nat.lt_mul_div_succ L (by omega)
  calc constantDepthExponent c t n
      = (Nat.log 2 (n ^ c * depth t n + 1) + 1) * (numVars t n * prime t n) := rfl
    _ ≤ (2 * (L + 1) * (c + 1)) * (6 * dim t n ^ 6) := Nat.mul_le_mul hlogD hmq
    _ ≤ (2 * (8 * t * (r + 1)) * (c + 1)) * (6 * dim t n ^ 6) := by gcongr
    _ = 96 * t * (c + 1) * (r + 1) * 2 ^ (6 * r) := by rw [hνr, ← pow_mul]; ring

private theorem eventually_pad_cost_le_two_pow_two_pow (C D c t : ℕ) (ht : 1 ≤ t) :
    ∀ᶠ n in atTop,
      C * 2 ^ (D * constantDepthExponent c t n) * (n + 1) ^ D ≤
        2 ^ 2 ^ (Nat.log 2 n / t) := by
  let K := C + D * (8 * t + 96 * t * (c + 1)) + 1
  filter_upwards [(tendsto_log_div ht).eventually (eventually_mul_sq_le_two_pow K)] with n hr
  set L := Nat.log 2 n with hL
  set r := L / (8 * t)
  have hpow : (n + 1) ^ D ≤ 2 ^ (D * (L + 1)) :=
    (Nat.pow_le_pow_left (Nat.succ_le_of_lt (hL ▸ Nat.lt_pow_succ_log_self one_lt_two n)) D).trans
      (by rw [← pow_mul, Nat.mul_comm])
  have hr1 : r + 1 ≤ (r + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  have h8r : 8 * r ≤ L / t := (Nat.le_div_iff_mul_le (by omega)).2 <|
    (by ring : 8 * r * t = r * (8 * t)).trans_le (Nat.div_mul_le_self L (8 * t))
  have hexp : C + D * constantDepthExponent c t n + D * (L + 1) ≤ 2 ^ (L / t) := by
    have hC1 : C ≤ C * (r + 1) * 2 ^ (6 * r) := by
      nlinarith [Nat.mul_pos (Nat.succ_pos r) (Nat.two_pow_pos (6 * r))]
    have hD1 : D * constantDepthExponent c t n ≤
        D * (96 * t * (c + 1) * (r + 1) * 2 ^ (6 * r)) :=
      Nat.mul_le_mul_left D (constantDepthExponent_le ht)
    have hD2 : D * (L + 1) ≤ D * (8 * t * (r + 1)) * 2 ^ (6 * r) :=
      (Nat.mul_le_mul_left D (Nat.lt_mul_div_succ L (by omega))).trans
        (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    have hK : C + D * (8 * t + 96 * t * (c + 1)) ≤ K := Nat.le_succ _
    calc C + D * constantDepthExponent c t n + D * (L + 1)
        ≤ (C + D * (8 * t + 96 * t * (c + 1))) * (r + 1) * 2 ^ (6 * r) := by linarith
      _ ≤ K * (r + 1) ^ 2 * 2 ^ (6 * r) := by gcongr
      _ ≤ 2 ^ r * 2 ^ (6 * r) := Nat.mul_le_mul_right _ hr
      _ = 2 ^ (7 * r) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (L / t) := Nat.pow_le_pow_right two_pos (by omega)
  calc C * 2 ^ (D * constantDepthExponent c t n) * (n + 1) ^ D
      ≤ 2 ^ C * 2 ^ (D * constantDepthExponent c t n) * 2 ^ (D * (L + 1)) := by
        gcongr; exact Nat.lt_two_pow_self.le
    _ = 2 ^ (C + D * constantDepthExponent c t n + D * (L + 1)) := by rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ 2 ^ (L / t) := Nat.pow_le_pow_right two_pos hexp

/-- **Certified subexponential-time full hitting-set enumeration (`t ≥ 1`).** For fixed `c` and
`t ≥ 1`, enumerating the entire natural-number hitting-set list `constantDepthHittingList c t n`
from unary `n` runs in native multi-tape Turing-machine time and charged space
`O(2 ^ 2 ^ (⌊log₂ n⌋ / t))`. -/
theorem computableInO_constantDepthHittingList (c t : ℕ) (ht : 1 ≤ t) :
    ComputableInOWithOutput (constantDepthHittingList c t) encUnary encNatPointList
      (fun n => 2 ^ 2 ^ (Nat.log 2 n / t))
      (fun n => 2 ^ 2 ^ (Nat.log 2 n / t)) := by
  obtain ⟨C, D, hpad⟩ := ComputableInPolyTime.exists_computableInO_pad
    (computableInPolyTime_constantDepthHittingListCapped c t)
    (computableInPolyTime_constantDepthExponent c t)
  have heq : (fun n => constantDepthHittingListCapped c t n (2 ^ constantDepthExponent c t n)) =
      constantDepthHittingList c t := by
    funext n
    simp only [constantDepthHittingListCapped, constantDepthHittingList,
      Nat.min_eq_right (gridSize_le_two_pow_exponent c t n)]
  rw [heq] at hpad
  obtain ⟨K, hK⟩ := Nat.exists_le_mul_add_of_eventually_le
    (eventually_pad_cost_le_two_pow_two_pow C D c t ht)
  have hbound : ∀ n, C * 2 ^ (D * constantDepthExponent c t n) * ((encUnary n).length + 1) ^ D ≤
      K * (2 ^ 2 ^ (Nat.log 2 n / t) + 1) := fun n => by
    simpa only [encUnary_apply, List.length_replicate, Nat.mul_add, Nat.mul_one] using hK n
  exact hpad.mono K hbound hbound

/-- **Certified subexponential-time full hitting-set enumeration (`ε > 0`).** For every exponent
`c` and real `ε > 0`, enumerating `constantDepthHittingList c ⌈ε⁻¹⌉₊ n` from unary `n` runs in
native multi-tape Turing-machine time and charged space `O(2 ^ ⌈n ^ ε⌉₊)`. -/
theorem computableInO_constantDepthHittingList_rpow (c : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ComputableInOWithOutput (constantDepthHittingList c ⌈ε⁻¹⌉₊) encUnary encNatPointList
      (fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊)
      (fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊) := by
  obtain ⟨ht, htε⟩ := Nat.one_le_ceil_inv_and hε
  have hle : ∀ n : ℕ, 1 ≤ n → 2 ^ (Nat.log 2 n / ⌈ε⁻¹⌉₊) ≤ ⌈(n : ℝ) ^ ε⌉₊ := fun n hn => by
    have hreal := Nat.two_pow_log_div_le_rpow_of_le (a := n) (b := n) (by omega) le_rfl htε
    exact_mod_cast hreal.trans (Nat.le_ceil _)
  have hbound : ∀ n, 2 ^ 2 ^ (Nat.log 2 n / ⌈ε⁻¹⌉₊) ≤ 2 * (2 ^ ⌈(n : ℝ) ^ ε⌉₊ + 1) := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · exact (Nat.pow_le_pow_right two_pos (hle n hn)).trans (by omega)
  exact (computableInO_constantDepthHittingList c ⌈ε⁻¹⌉₊ ht).mono 2 hbound hbound

end PolyTimeCerts

/-! ### Checked boundary examples -/

private example : evalIMMNat 2 2 [1, 2, 3, 4, 5, 6, 7, 8] = 19 := by decide

private example : (constantDepthHittingList 1 1 2).length = 1 := by decide

end Cslib.Circuits.Arithmetic
