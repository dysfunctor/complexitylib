/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Crypto.Computational.LWE.Module.Native
public import CslibFrontier.Crypto.Computational.RLWE.Automorphism.Native
public import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT
import Mathlib.FieldTheory.Finite.Basic

/-!
# Native Residue Arithmetic for PPT RLWE Search-to-Decision

Provides polynomial-time native residue arithmetic on `List ℕ` polynomials, CRT slot evaluation,
negacyclic inverse evaluation, deterministic root search, ciphertext rerandomization, single-slot
hybrid shifts, batch re-encoding, and `ComputableInPolyTime` witnesses used by
`CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Encoding` and
`CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Efficient`. This is original supporting
representation arithmetic; it makes no new hardness assumption or security claim.

## Main definitions

* `Cslib.Crypto.RLWE.rotMatrixResidues`, `Cslib.Crypto.RLWE.encodeRLWEBatchResidues`,
  `Cslib.Crypto.RLWE.decodeRLWEBatchResidues`: native residue-matrix encoding and decoding for
  `encodeRLWEBatch`.
* `Cslib.Crypto.RLWE.crtEvalSlot`, `Cslib.Crypto.RLWE.negacyclicInvEvalResidues`,
  `Cslib.Crypto.RLWE.findNegacyclicRoot`: native CRT slot evaluation, inverse NTT, and
  primitive `2 * 2 ^ m`-th root search.
* `Cslib.Crypto.RLWE.rlweRerandomizeResidues`, `Cslib.Crypto.RLWE.rlweSlotShiftDetResidues`,
  `Cslib.Crypto.RLWE.rlweTrialTransformResidues`: native residue realizations of ciphertext
  rerandomization, single-slot hybrid shifts, and `rlweS2DTrial`.

## Main results

* `Cslib.Crypto.RLWE.natCast_crtEvalSlot`, `Cslib.Crypto.RLWE.negacyclicInvEvalResidues_eq`,
  `Cslib.Crypto.RLWE.findNegacyclicRoot_spec`: correctness of native CRT evaluation, inverse NTT
  (for any prime `q ≠ 2`), and primitive root search (for prime `q` with `2 * 2 ^ m ∣ q - 1`).
* `Cslib.Crypto.RLWE.rlweRerandomizeResidues_eq`, `Cslib.Crypto.RLWE.rlweSlotShiftDetResidues_eq`:
  exact residue bridges to `rlweRerandomize` and `rlweSlotShiftDet`.
* `Cslib.Crypto.RLWE.computableInPolyTime_rotMatrixResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_encodeRLWEBatchResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_decodeRLWEBatchResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_crtEvalSlot`,
  `Cslib.Crypto.RLWE.computableInPolyTime_negacyclicInvEvalResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_findNegacyclicRoot`,
  `Cslib.Crypto.RLWE.computableInPolyTime_findGaloisK`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rlweRerandomizeResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rlweSlotShiftDetResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rlweTrialTransformResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_maxCountGuess`: polynomial-time Turing machine
  certificates (`realize_ppt`).
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Turing.MultiTapeTM

attribute [local fun_prop] Turing.MultiTapeTM.computableInPolyTime_powMod

/-- Native `d × d` negacyclic rotation matrix `rotMatrix a` modulo `q` as a list of `d` residue
rows of length `d`. -/
@[expose] def rotMatrixResidues (d q : ℕ) (a : List ℕ) : List (List ℕ) :=
  (List.range d).map fun i =>
    (List.range d).map fun j =>
      if j ≤ i then a.getD (i - j) 0 % q
      else (q - a.getD (d + i - j) 0 % q) % q

/-- Re-encode `n_samp` polynomial mask/body residue lists into the canonical
`ModuleLWE.encodeSample` word format of `encodeRLWEBatch`. -/
@[expose] def encodeRLWEBatchResidues (d q : ℕ) (aRes bRes : List (List ℕ)) : List Bool :=
  (encProd encBits (encList encNat))
    (encList (encList encNat) (aRes.map (rotMatrixResidues d q)).flatten, bRes.flatten)

/-- Decode an `encodeRLWEBatch` word into the `n_samp` mask residue lists and `n_samp` body
residue lists of degree `d`. -/
@[expose] def decodeRLWEBatchResidues (n_samp d : ℕ) (word : List Bool) :
    List (List ℕ) × List (List ℕ) :=
  let decoded := ModuleLWE.sampleDecoder.decode word
  let rows := (Decoder.list (Decoder.list Decoder.nat)).decode decoded.1
  ((ModuleLWE.entryResidues n_samp 1 d rows).map (fun l => l.headD []),
    ModuleLWE.chunkResidues n_samp d decoded.2)

/-- `rotMatrixResidues` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rotMatrixResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {a : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime a enc (encList encNat)) :
    ComputableInPolyTime (fun x => rotMatrixResidues (d x) (q x) (a x)) enc encPolyVecResidues := by
  unfold rotMatrixResidues
  realize_ppt

/-- `encodeRLWEBatchResidues` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_encodeRLWEBatchResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {aRes bRes : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime aRes enc encPolyVecResidues)
    (hb : ComputableInPolyTime bRes enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => encodeRLWEBatchResidues (d x) (q x) (aRes x) (bRes x))
      enc encBits := by
  unfold encodeRLWEBatchResidues
  realize_ppt

/-- `decodeRLWEBatchResidues` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_decodeRLWEBatchResidues {α : Type} {enc : α ↪ List Bool}
    {n_samp d : α → ℕ} {word : α → List Bool}
    (hn : ComputableInPolyTime n_samp enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary)
    (hw : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun x => decodeRLWEBatchResidues (n_samp x) (d x) (word x))
      enc (encProd encPolyVecResidues encPolyVecResidues) := by
  unfold decodeRLWEBatchResidues
  realize_ppt

private def scalarMulResidues (q c : ℕ) (a : List ℕ) : List ℕ :=
  a.map fun x => c * x % q

private theorem scalarMulResidues_polyResidues {d q : ℕ} (c : ZMod q) (a : Fin d → ZMod q) :
    scalarMulResidues q c.val (polyResidues a) = polyResidues (c • a) := by
  apply List.ext_getElem (by simp [scalarMulResidues, polyResidues]) fun i hi _ => ?_
  simp [scalarMulResidues, polyResidues, ZMod.val_mul]

@[local fun_prop]
private theorem computableInPolyTime_scalarMulResidues {α : Type} {enc : α ↪ List Bool}
    {q c : α → ℕ} {a : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hc : ComputableInPolyTime c enc encNat)
    (ha : ComputableInPolyTime a enc (encList encNat)) :
    ComputableInPolyTime (fun x => scalarMulResidues (q x) (c x) (a x)) enc (encList encNat) := by
  unfold scalarMulResidues
  realize_ppt

/-- CRT slot evaluation of a degree-`< d` polynomial `a` at root `ζ` and slot `j` modulo `q`. -/
def crtEvalSlot (d q ζ j : ℕ) (a : List ℕ) : ℕ :=
  ((List.range d).map fun i => a.getD i 0 * powMod q ζ ((2 * j + 1) * i)).sum % q

/-- `crtEvalSlot` evaluates `negacyclicCRTEquiv ζ hprim a j` when `a` is encoded as
`polyResidues a.coeffs`. -/
theorem natCast_crtEvalSlot {m q : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (a : Negacyclic (ZMod q) (2 ^ m))
    (j : Fin (2 ^ m)) :
    ((crtEvalSlot (2 ^ m) q ζ.val j.val (polyResidues a.coeffs) : ℕ) : ZMod q) =
      negacyclicCRTEquiv ζ hprim a j := by
  have hq : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  rw [crtEvalSlot, ZMod.natCast_mod, List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum,
    negacyclicCRTEquiv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
    Option.getD_some, Nat.cast_mul, ZMod.natCast_zmod_val, natCast_powMod hq, ← pow_mul]

/-- `crtEvalSlot` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_crtEvalSlot {α : Type} {enc : α ↪ List Bool}
    {d q ζ j : α → ℕ} {a : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hj : ComputableInPolyTime j enc encUnary)
    (ha : ComputableInPolyTime a enc (encList encNat)) :
    ComputableInPolyTime (fun x => crtEvalSlot (d x) (q x) (ζ x) (j x) (a x)) enc encNat := by
  unfold crtEvalSlot
  realize_ppt

/-- Inverse CRT transformation `negacyclicInvEval` on residue lists of length `d` modulo prime
`q ≠ 2`. -/
def negacyclicInvEvalResidues (d q ζ : ℕ) (y : List ℕ) : List ℕ :=
  let invD := powMod q d (q - 2)
  let invZ := powMod q ζ (q - 2)
  let zSq := ζ * ζ % q
  (List.range d).map fun i =>
    let negI := if i = 0 then 0 else d - i
    let dftVal := ((List.range d).map fun j => y.getD j 0 * powMod q zSq (j * negI)).sum % q
    (invD * powMod q invZ i % q * dftVal) % q

/-- For every prime `q ≠ 2` and every `ζ : ZMod q`, `negacyclicInvEvalResidues` agrees with
`polyResidues (negacyclicInvEval ζ y).coeffs`. -/
theorem negacyclicInvEvalResidues_eq {m q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (ζ : ZMod q)
    (y : Fin (2 ^ m) → ZMod q) :
    negacyclicInvEvalResidues (2 ^ m) q ζ.val (List.ofFn fun j => (y j).val) =
      polyResidues (negacyclicInvEval ζ y).coeffs := by
  have hq : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  have hq_ge3 : 3 ≤ q := by
    have := (Fact.out : q.Prime).two_le
    omega
  have hd_ne : ((2 ^ m : ℕ) : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ 2 ^ m := (ZMod.natCast_eq_zero_iff (2 ^ m) q).mp h
    have h2 : q ∣ 2 := (Fact.out : q.Prime).dvd_of_dvd_pow hdvd
    exact hq2 (((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left (Fact.out : q.Prime).ne_one)
  have hinvD : (powMod q (2 ^ m) (q - 2) : ZMod q) = ((2 ^ m : ℕ) : ZMod q)⁻¹ := by
    rw [natCast_powMod hq]
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← pow_succ', show q - 2 + 1 = q - 1 from by omega]
    exact ZMod.pow_card_sub_one_eq_one hd_ne
  have hinvZ : (powMod q ζ.val (q - 2) : ZMod q) = ζ⁻¹ := by
    by_cases hζ0 : ζ = 0
    · subst hζ0
      simp [natCast_powMod hq, zero_pow (by omega : q - 2 ≠ 0)]
    · exact powMod_sub_two_zmod ζ hζ0
  apply List.ext_getElem (by simp [negacyclicInvEvalResidues, polyResidues]) fun i hi _ => ?_
  have him : i < 2 ^ m := by simpa [negacyclicInvEvalResidues] using hi
  let fi : Fin (2 ^ m) := ⟨i, him⟩
  have hneg : (-fi).val = if i = 0 then 0 else 2 ^ m - i := by
    rw [Fin.val_neg]
    by_cases hi0 : i = 0 <;> simp [fi, hi0]
  simp only [negacyclicInvEvalResidues, List.getElem_map, List.getElem_range, polyResidues,
    List.getElem_ofFn, negacyclicInvEval]
  rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q)), ZMod.natCast_mod]
  congr 1
  rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, hinvD, natCast_powMod hq,
    hinvZ, List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum]
  have hdft :
      (∑ j : Fin (2 ^ m),
          (((List.ofFn fun j => (y j).val).getD j.val 0 *
            powMod q (ζ.val * ζ.val % q) (j.val * if i = 0 then 0 else 2 ^ m - i) : ℕ) :
              ZMod q)) =
        dft (ζ ^ 2) y (-fi) := by
    rw [dft]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.cast_mul, List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
      Option.getD_some, ZMod.natCast_zmod_val, natCast_powMod hq, ZMod.natCast_mod, hneg, sq]
  rw [hdft]
  norm_cast

/-- `negacyclicInvEvalResidues` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_negacyclicInvEvalResidues {α : Type} {enc : α ↪ List Bool}
    {d q ζ : α → ℕ} {y : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hy : ComputableInPolyTime y enc (encList encNat)) :
    ComputableInPolyTime (fun x => negacyclicInvEvalResidues (d x) (q x) (ζ x) (y x))
      enc (encList encNat) := by
  unfold negacyclicInvEvalResidues
  realize_ppt

/-- Deterministically find the smallest `x < q` satisfying `powMod q x d = q - 1` (defaulting to
`0` if none exists). When `d = 2 ^ m`, `q` is prime, and `2 * d ∣ q - 1`, this returns the smallest
primitive `(2 * d)`-th root of unity in `ZMod q` (`findNegacyclicRoot_spec`). -/
@[expose] def findNegacyclicRoot (d q : ℕ) : ℕ :=
  ((List.range q).filter fun x => decide (powMod q x d = q - 1)).headD 0

/-- For prime `q` with `2 * 2 ^ m ∣ q - 1`, `findNegacyclicRoot (2 ^ m) q` is `< q` and casts to a
primitive `(2 * 2 ^ m)`-th root of unity in `ZMod q`. -/
theorem findNegacyclicRoot_spec {m q : ℕ} [Fact q.Prime] (hsplit : 2 * 2 ^ m ∣ q - 1) :
    findNegacyclicRoot (2 ^ m) q < q ∧
      IsPrimitiveRoot ((findNegacyclicRoot (2 ^ m) q : ℕ) : ZMod q) (2 * 2 ^ m) := by
  have hq : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hqne2 : q ≠ 2 := by
    intro h
    subst h
    have hdvd : 2 * 2 ^ m ∣ 1 := hsplit
    have := Nat.le_of_dvd Nat.one_pos hdvd
    have := Nat.one_le_pow m 2 (by norm_num)
    omega
  obtain ⟨ζ, _, hζpow⟩ := exists_negacyclic_root (m := m) (q := q) hsplit
  have hζ_mem : ζ.val ∈ (List.range q).filter fun x => decide (powMod q x (2 ^ m) = q - 1) := by
    rw [List.mem_filter, List.mem_range]
    refine ⟨ZMod.val_lt ζ, ?_⟩
    rw [decide_eq_true_eq]
    have heq : ((powMod q ζ.val (2 ^ m) : ℕ) : ZMod q) = ((q - 1 : ℕ) : ZMod q) := by
      rw [natCast_powMod hq, ZMod.natCast_zmod_val, hζpow, Nat.cast_sub (by omega),
        ZMod.natCast_self, zero_sub, Nat.cast_one]
    have hlt1 : powMod q ζ.val (2 ^ m) < q := by
      rw [powMod_of_ne_zero hq]
      exact Nat.mod_lt _ (NeZero.pos q)
    have hlt2 : q - 1 < q := Nat.sub_lt (NeZero.pos q) Nat.one_pos
    simpa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] using congrArg ZMod.val heq
  have hhead_mem : findNegacyclicRoot (2 ^ m) q ∈
      (List.range q).filter fun x => decide (powMod q x (2 ^ m) = q - 1) := by
    have hne := List.ne_nil_of_mem hζ_mem
    unfold findNegacyclicRoot
    rw [List.headD_eq_head?_getD]
    cases hl : (List.range q).filter fun x => decide (powMod q x (2 ^ m) = q - 1) with
    | nil => exact absurd hl hne
    | cons a as => simp
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hhead_mem
  refine ⟨hhead_mem.1, negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one hqne2 ?_⟩
  rw [← natCast_powMod hq, hhead_mem.2, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub,
    Nat.cast_one]

/-- `findNegacyclicRoot` is computable in polynomial time with unary inputs `d` and `q`. -/
@[fun_prop]
theorem computableInPolyTime_findNegacyclicRoot {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x => findNegacyclicRoot (d x) (q x)) enc encNat := by
  unfold findNegacyclicRoot
  realize_ppt

/-- `findGaloisK` is computable in polynomial time with unary inputs `d`, `i`, `j`. -/
@[fun_prop]
theorem computableInPolyTime_findGaloisK {α : Type} {enc : α ↪ List Bool}
    {d i j : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => findGaloisK (d x) (i x) (j x)) enc encUnary := by
  unfold findGaloisK
  realize_ppt

/-- Native residue-list computation of `rlweRerandomize`. -/
def rlweRerandomizeResidues (d q : ℕ) (s' a b : List ℕ) : List ℕ × List ℕ :=
  (a.map (· % q), addResidues q b (negacyclicMulResidues d q a s'))

/-- `rlweRerandomizeResidues` matches `rlweRerandomize s' ct` under `polyResidues`. -/
theorem rlweRerandomizeResidues_eq {d q : ℕ} [NeZero q]
    (s' : Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    rlweRerandomizeResidues d q (polyResidues s'.coeffs)
        (polyResidues ct.mask.coeffs) (polyResidues ct.body.coeffs) =
      (polyResidues (rlweRerandomize s' ct).mask.coeffs,
        polyResidues (rlweRerandomize s' ct).body.coeffs) := by
  have hmask : (polyResidues ct.mask.coeffs).map (· % q) = polyResidues ct.mask.coeffs := by
    apply List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
    simp [polyResidues, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have hmul : negacyclicMulResidues d q (polyResidues ct.mask.coeffs) (polyResidues s'.coeffs) =
      polyResidues (ct.mask * s').coeffs := by
    simpa only [polyResidues, Negacyclic.coeffs_mul] using
      negacyclicMulResidues_ofFn (NeZero.pos q) ct.mask.coeffs s'.coeffs
  rw [rlweRerandomizeResidues, hmask, hmul, addResidues_polyResidues]
  rfl

/-- `rlweRerandomizeResidues` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rlweRerandomizeResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {s' a b : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hs : ComputableInPolyTime s' enc (encList encNat))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hb : ComputableInPolyTime b enc (encList encNat)) :
    ComputableInPolyTime (fun x => rlweRerandomizeResidues (d x) (q x) (s' x) (a x) (b x))
      enc (encProd (encList encNat) (encList encNat)) := by
  unfold rlweRerandomizeResidues
  realize_ppt

/-- Native residue-list computation of `rlweSlotShiftDet`. -/
def rlweSlotShiftDetResidues (d q ζ i₀ g r : ℕ) (u a b : List ℕ) : List ℕ × List ℕ :=
  let rVec := (List.range d).map fun j => if j = i₀ then r % q else 0
  let uVec := (List.range d).map fun j => if j < i₀ then u.getD j 0 % q else 0
  let rPoly := negacyclicInvEvalResidues d q ζ rVec
  let uPoly := negacyclicInvEvalResidues d q ζ uVec
  (addResidues q a rPoly,
    addResidues q (addResidues q b (scalarMulResidues q (g % q) rPoly)) uPoly)

/-- `rlweSlotShiftDetResidues` matches `rlweSlotShiftDet` under `polyResidues`. -/
theorem rlweSlotShiftDetResidues_eq {m q : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (i₀ : Fin (2 ^ m)) (g r : ZMod q)
    (u : Fin (2 ^ m) → ZMod q) (ct : Ciphertext (2 ^ m) q) :
    rlweSlotShiftDetResidues (2 ^ m) q ζ.val i₀.val g.val r.val
        (polyResidues u) (polyResidues ct.mask.coeffs) (polyResidues ct.body.coeffs) =
      (polyResidues (rlweSlotShiftDet ζ hprim i₀ g r u ct).mask.coeffs,
        polyResidues (rlweSlotShiftDet ζ hprim i₀ g r u ct).body.coeffs) := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hpow := hprim.pow_eq_one
    have hne := hprim.pow_ne_one_of_pos_of_lt (by norm_num) (by
      have := Nat.one_le_two_pow (n := m)
      omega : 1 < 2 * 2 ^ m)
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · rw [zero_pow (by positivity)] at hpow
      exact zero_ne_one hpow
    · exact hne (by simpa using ZMod.pow_card_sub_one_eq_one hζ0)
  have hrVec : ((List.range (2 ^ m)).map fun j => if j = i₀.val then r.val % q else 0) =
      List.ofFn fun j : Fin (2 ^ m) => (Pi.single (M := fun _ => ZMod q) i₀ r j).val := by
    apply List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      Nat.mod_eq_of_lt (ZMod.val_lt r)]
    by_cases hij : j = i₀.val
    · simp only [hij, ↓reduceIte, Pi.single_eq_same]
    · have hjne : (⟨j, by simpa using hj⟩ : Fin (2 ^ m)) ≠ i₀ :=
        fun h => hij (congrArg Fin.val h)
      simp only [hij, ↓reduceIte, Pi.single_eq_of_ne hjne, ZMod.val_zero]
  have huVec : ((List.range (2 ^ m)).map fun j =>
        if j < i₀.val then (polyResidues u).getD j 0 % q else 0) =
      List.ofFn fun j : Fin (2 ^ m) => (if j.val < i₀.castSucc.val then u j else 0).val := by
    apply List.ext_getElem (by simp) fun j hj _ => ?_
    have hjm : j < 2 ^ m := by simpa using hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, polyResidues,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, hjm, ↓reduceDIte, Option.getD_some,
      Nat.mod_eq_of_lt (ZMod.val_lt _), Fin.val_castSucc]
    split_ifs <;> simp
  have hrPoly : negacyclicInvEvalResidues (2 ^ m) q ζ.val
      ((List.range (2 ^ m)).map fun j => if j = i₀.val then r.val % q else 0) =
      polyResidues ((negacyclicCRTEquiv ζ hprim).symm (Pi.single i₀ r)).coeffs := by
    rw [hrVec, negacyclicInvEvalResidues_eq hq2, negacyclicCRTEquiv_symm_apply]
  have huPoly : negacyclicInvEvalResidues (2 ^ m) q ζ.val
      ((List.range (2 ^ m)).map fun j =>
        if j < i₀.val then (polyResidues u).getD j 0 % q else 0) =
      polyResidues ((negacyclicCRTEquiv ζ hprim).symm fun j =>
        if j.val < i₀.castSucc.val then u j else 0).coeffs := by
    rw [huVec, negacyclicInvEvalResidues_eq hq2, negacyclicCRTEquiv_symm_apply]
  simp only [rlweSlotShiftDetResidues, rlweSlotShiftDet, hrPoly, huPoly,
    Nat.mod_eq_of_lt (ZMod.val_lt g)]
  refine Prod.ext (addResidues_polyResidues _ _) ?_
  dsimp only
  have h1 : addResidues q (polyResidues ct.body.coeffs)
      (scalarMulResidues q g.val
        (polyResidues ((negacyclicCRTEquiv ζ hprim).symm (Pi.single i₀ r)).coeffs)) =
      polyResidues (ct.body + g • (negacyclicCRTEquiv ζ hprim).symm (Pi.single i₀ r)).coeffs := by
    rw [scalarMulResidues_polyResidues, ← Negacyclic.coeffs_smul, addResidues_polyResidues,
      ← Negacyclic.coeffs_add]
  rw [h1, addResidues_polyResidues, ← Negacyclic.coeffs_add]

/-- `rlweSlotShiftDetResidues` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rlweSlotShiftDetResidues {α : Type} {enc : α ↪ List Bool}
    {d q ζ i₀ g r : α → ℕ} {u a b : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hi₀ : ComputableInPolyTime i₀ enc encUnary)
    (hg : ComputableInPolyTime g enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hu : ComputableInPolyTime u enc (encList encNat))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hb : ComputableInPolyTime b enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => rlweSlotShiftDetResidues (d x) (q x) (ζ x) (i₀ x) (g x) (r x) (u x) (a x) (b x))
      enc (encProd (encList encNat) (encList encNat)) := by
  unfold rlweSlotShiftDetResidues
  realize_ppt

/-- Deterministic batch transformation of an `n_samp`-sample residue batch `(aRes, bRes)` in
`rlweS2DTrial`, given sampled `s' : List ℕ` (len `d`), `r : List ℕ` (len `n_samp`), and
`u : List ℕ` (len `n_samp * d`). -/
@[expose] def rlweTrialTransformResidues (d q ζ i₀ k g : ℕ) (s' r u : List ℕ)
    (aRes bRes : List (List ℕ)) : List Bool :=
  let g' := (g + crtEvalSlot d q ζ i₀ s') % q
  let cts := (List.range aRes.length).map fun t =>
    let a₁ := galoisAutomorphResidues d q k (aRes.getD t [])
    let b₁ := galoisAutomorphResidues d q k (bRes.getD t [])
    let ab₂ := rlweRerandomizeResidues d q s' a₁ b₁
    let u_t := (u.drop (t * d)).take d
    rlweSlotShiftDetResidues d q ζ i₀ g' (r.getD t 0) u_t ab₂.1 ab₂.2
  encodeRLWEBatchResidues d q (cts.map Prod.fst) (cts.map Prod.snd)

/-- `rlweTrialTransformResidues` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rlweTrialTransformResidues {α : Type} {enc : α ↪ List Bool}
    {d q ζ i₀ k g : α → ℕ} {s' r u : α → List ℕ} {aRes bRes : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hi₀ : ComputableInPolyTime i₀ enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary)
    (hs' : ComputableInPolyTime s' enc (encList encNat))
    (hr : ComputableInPolyTime r enc (encList encNat))
    (hu : ComputableInPolyTime u enc (encList encNat))
    (ha : ComputableInPolyTime aRes enc encPolyVecResidues)
    (hb : ComputableInPolyTime bRes enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => rlweTrialTransformResidues (d x) (q x) (ζ x) (i₀ x) (k x) (g x)
        (s' x) (r x) (u x) (aRes x) (bRes x))
      enc encBits := by
  unfold rlweTrialTransformResidues
  realize_ppt

/-- `maxCountGuess` is computable in polynomial time with unary modulus `q` and unary count list
`counts`. -/
@[fun_prop]
theorem computableInPolyTime_maxCountGuess {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {counts : α → List ℕ}
    (hq : ComputableInPolyTime q enc encUnary)
    (hcounts : ComputableInPolyTime counts enc (encList encUnary)) :
    ComputableInPolyTime (fun x => maxCountGuess (q x) (counts x)) enc encUnary := by
  unfold maxCountGuess
  realize_ppt

end Cslib.Crypto.RLWE
