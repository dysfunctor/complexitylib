/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision
public import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Native
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Word Encodings, Search Game, and Residue Bridges for RLWE Search-to-Decision

Defines the canonical bitstring batch encoding `encodeRLWEBatch`, the word-level `rlweSearchGame`
and novel asymptotic `SearchRLWE` assumption, correctness bridges from the native residue arithmetic
in `CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Native` to `Negacyclic`,
`Ciphertext`, and `rlweSlotShiftDet`, and block slicing along `rlweBlockEquiv` used by
`CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Efficient`.

## Main definitions

* `Cslib.Crypto.RLWE.encodeRLWEBatch`: canonical word encoding of an `n_samp`-sample RLWE batch
  reusing `ModuleLWE.encodeSample`.
* `Cslib.Crypto.RLWE.rlweSearchGame`, `Cslib.Crypto.RLWE.SearchRLWE`: word-level Search-RLWE
  game and asymptotic assumption (novel to this library).

## Main results

* `Cslib.Crypto.RLWE.encodeRLWEBatch_injective`: injectivity of `encodeRLWEBatch` for `q ≠ 0`.
* `Cslib.Crypto.RLWE.encodeRLWEBatchResidues_polyResidues`,
  `Cslib.Crypto.RLWE.decodeRLWEBatchResidues_encodeRLWEBatch`,
  `Cslib.Crypto.RLWE.rlweTrialTransformResidues_eq`: residue-to-ring correctness bridges.
* `Cslib.Crypto.RLWE.slice_list_ofFn_rlweBlock`: block slicing along `rlweBlockEquiv`.

## References

Background references (metadata verified; primary PDFs were not inspected locally):

* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2013], Journal of the ACM 60(6), 2013.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Cslib.Probability Probability Turing.MultiTapeTM
open scoped BigOperators NNReal _root_.Matrix

/-! ### Encoded RLWE Batches and Search-RLWE Game -/

/-- Canonical word-level encoding of an `n_samp`-sample RLWE ciphertext batch via
`ModuleLWE.encodeSample` and `rlweBatchEquivModuleLWE`. -/
@[expose] def encodeRLWEBatch {d q n_samp : ℕ} (B : Fin n_samp → Ciphertext d q) : List Bool :=
  ModuleLWE.encodeSample (rlweBatchEquivModuleLWE.symm B)

/-- `encodeRLWEBatch` is injective on fixed-shape RLWE batches when `q ≠ 0`. -/
theorem encodeRLWEBatch_injective {d q n_samp : ℕ} [NeZero q] :
    Function.Injective (encodeRLWEBatch (d := d) (q := q) (n_samp := n_samp)) :=
  ModuleLWE.encodeSample_injective.comp rlweBatchEquivModuleLWE.symm.injective

/-- Word-level Search-RLWE game with uniform secret `s : Negacyclic (ZMod q) d` and `n_samp`
encoded samples `encodeRLWEBatch P` from `rlweBatchLaw n_samp χ s`. -/
@[expose] noncomputable def rlweSearchGame (d n_samp q : ℕ) [NeZero q]
    (χ : PMF (Negacyclic (ZMod q) d))
    (adversary : List Bool → ProbComp (List Bool)) : Game := do
  let s ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let P ← rlweBatchLaw n_samp χ s
  let guessWord ← ProbComp.eval (adversary (encodeRLWEBatch P))
  return guessWord = PrimeLWE.encZModVec d q s.coeffs

/-- Asymptotic word-level Search-RLWE assumption at sample schedule `n_samp`, **novel to this
library** relative to `[LyubashevskyPeikertRegev2010]` and `[LyubashevskyPeikertRegev2013]`
(metadata-only references; primary PDFs were not inspected for internal locators).

Deviations from textbook Ring-LWE formulations:
1. Draws the secret `s` uniformly at random from `Negacyclic (ZMod (q κ)) (d κ)` instead of
   quantifying over worst-case secrets or structured non-power-of-two cyclotomics;
2. Requires every solver's success probability to be `Negligible` rather than ruling out algorithms
   succeeding with constant or inverse-polynomial probability;
3. Fixes arbitrary `[NeZero (q κ)]`, arbitrary degree `d κ`, fixed batch size `n_samp κ` encoded
   via `encodeRLWEBatch`, arbitrary noise law `χ κ`, and uniform classical strict PPT word solvers
   (`IsPPT encBits`).

Relation and plausibility: at a single schedule `n_samp`, `SearchRLWE d n_samp q χ` constrains only
uniform strict PPT solvers receiving `n_samp κ` samples, and is meaningful only when
`(d κ, n_samp κ, q κ, χ κ)` grow nondegenerately (for instance, `n_samp κ = 0` holds trivially
whenever `(q κ) ^ (d κ)` is superpolynomial even for zero noise, since an adversary sees an empty
batch and guesses `s` with probability at most `(q κ) ^ (-d κ)`; conversely, constant small
`(d, q)` falsifies `SearchRLWE` via `not_searchRLWE_const`). Quantified over all unary
polynomial-time sample schedules `M` in growing power-of-two prime-splitting regimes with
Galois-invariant noise `χ`, `SearchRLWE` implies rank-`1` `DecisionModuleLWE`
(`decisionModuleLWE_of_searchRLWE`), analogous in shape to `PrimeLWE.PrimeSearchLWE` (converses
such as worst-to-average-case or decision-to-search are not proved in this library). It is plausible
for standard nondegenerate cyclotomic RLWE parameter families with discrete Gaussian or small
bounded error distributions, where no polynomial-time recovery algorithm is known. -/
@[expose] def SearchRLWE (d n_samp q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (χ : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ))) : Prop :=
  ∀ adversary : ℕ → List Bool → ProbComp (List Bool),
    IsPPT encBits adversary →
      Negligible fun κ =>
        Game.succProbability (rlweSearchGame (d κ) (n_samp κ) (q κ) (χ κ) (adversary κ))

/-! ### Native Polynomial, Batch Encoding, and Block-Slicing Bridges -/

private theorem rotMatrixResidues_polyResidues {d q : ℕ} [NeZero q] (a : Fin d → ZMod q) :
    rotMatrixResidues d q (polyResidues a) =
      List.ofFn fun i : Fin d => List.ofFn fun j : Fin d => (Cslib.rotMatrix a i j).val := by
  apply List.ext_getElem (by simp [rotMatrixResidues]) fun i hi _ => ?_
  have hid : i < d := by simpa [rotMatrixResidues] using hi
  apply List.ext_getElem (by simp [rotMatrixResidues]) fun j hj _ => ?_
  have hjd : j < d := by simpa [rotMatrixResidues] using hj
  simp only [rotMatrixResidues, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    Cslib.rotMatrix, Matrix.of_apply, polyResidues, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn]
  by_cases hij : j ≤ i
  · have hlt : i - j < d := by omega
    simp [hij, hlt, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  · have hlt : d + i - j < d := by omega
    simp only [hij, ↓reduceIte, ↓reduceDIte, hlt, Option.getD_some,
      Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.neg_val]
    split_ifs with hz
    · simp [hz]
    · exact Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos q) (ZMod.val_pos.mpr hz))

private theorem flatten_map_rotMatrixResidues {d q n_samp : ℕ} [NeZero q]
    (B : Fin n_samp → Ciphertext d q) :
    ((List.ofFn fun t : Fin n_samp => polyResidues (B t).mask.coeffs).map
        (rotMatrixResidues d q)).flatten =
      List.ofFn fun p : Fin (n_samp * d) =>
        List.ofFn fun c : Fin (1 * d) =>
          (expandModuleMatrix (rlweBatchEquivModuleLWE.symm B).1 p c).val := by
  have hmap : ((List.ofFn fun t : Fin n_samp => polyResidues (B t).mask.coeffs).map
        (rotMatrixResidues d q)).flatten =
      (List.finRange n_samp).flatMap fun t =>
        List.ofFn fun r : Fin d =>
          List.ofFn fun c : Fin (1 * d) =>
            (Cslib.rotMatrix (B t).mask.coeffs r ⟨c.val, by omega⟩).val := by
    rw [List.map_ofFn, List.ofFn_eq_map, ← List.flatMap_def]
    refine List.flatMap_congr fun t _ => ?_
    simp only [Function.comp_def, rotMatrixResidues_polyResidues]
    congr 1
    funext r
    refine List.ext_getElem (by simp) fun c hc _ => ?_
    simp
  rw [hmap, List.flatMap_ofFn_prod]
  refine List.ext_getElem (by simp) fun p hp _ => ?_
  have hpd : p < n_samp * d := by simpa using hp
  simp only [List.getElem_ofFn]
  refine List.ext_getElem (by simp) fun c hc _ => ?_
  have hcd : c < 1 * d := by simpa using hc
  simp only [List.getElem_ofFn]
  let pt := finProdFinEquiv.symm (⟨p, hpd⟩ : Fin (n_samp * d))
  have hp_eq : (⟨p, hpd⟩ : Fin (n_samp * d)) = finProdFinEquiv (pt.1, pt.2) :=
    (finProdFinEquiv.apply_symm_apply _).symm
  have hc_eq : (⟨c, hcd⟩ : Fin (1 * d)) = finProdFinEquiv ((0 : Fin 1), ⟨c, by omega⟩) :=
    Fin.ext (by simp [finProdFinEquiv_apply_val])
  have hexp : expandModuleMatrix (rlweBatchEquivModuleLWE.symm B).1 ⟨p, hpd⟩ ⟨c, hcd⟩ =
      Cslib.rotMatrix (B pt.1).mask.coeffs pt.2 ⟨c, by omega⟩ := by
    rw [hp_eq, hc_eq, expandModuleMatrix_apply]
    rfl
  exact congrArg ZMod.val hexp.symm

private theorem flatten_polyVecResidues_body {d q n_samp : ℕ}
    (B : Fin n_samp → Ciphertext d q) :
    (List.ofFn fun t : Fin n_samp => polyResidues (B t).body.coeffs).flatten =
      List.ofFn fun c : Fin (n_samp * d) =>
        (flattenPolyVec (rlweBatchEquivModuleLWE.symm B).2 c).val := by
  rw [List.ofFn_eq_map, ← List.flatMap_def]
  change (List.finRange n_samp).flatMap (fun t => List.ofFn fun r : Fin d =>
      ((B t).body.coeffs r).val) = _
  rw [List.flatMap_ofFn_prod]
  refine List.ext_getElem (by simp) fun c hc _ => ?_
  have hcd : c < n_samp * d := by simpa using hc
  simp only [List.getElem_ofFn]
  let pt := finProdFinEquiv.symm (⟨c, hcd⟩ : Fin (n_samp * d))
  have hc_eq : (⟨c, hcd⟩ : Fin (n_samp * d)) = finProdFinEquiv (pt.1, pt.2) :=
    (finProdFinEquiv.apply_symm_apply _).symm
  have hfl : flattenPolyVec (rlweBatchEquivModuleLWE.symm B).2 ⟨c, hcd⟩ =
      (B pt.1).body.coeffs pt.2 := by
    rw [hc_eq, flattenPolyVec_apply]
    rfl
  exact congrArg ZMod.val hfl.symm

/-- `encodeRLWEBatchResidues` on canonical coefficient residue lists produces `encodeRLWEBatch`. -/
theorem encodeRLWEBatchResidues_polyResidues {d q n_samp : ℕ} [NeZero q]
    (B : Fin n_samp → Ciphertext d q) :
    encodeRLWEBatchResidues d q
      (List.ofFn fun t : Fin n_samp => polyResidues (B t).mask.coeffs)
      (List.ofFn fun t : Fin n_samp => polyResidues (B t).body.coeffs) = encodeRLWEBatch B := by
  simp only [encodeRLWEBatchResidues, encodeRLWEBatch, ModuleLWE.encodeSample,
    ModuleSIS.encodeMatrix, SIS.encodeMatrix, flatten_map_rotMatrixResidues,
    flatten_polyVecResidues_body]

/-- `decodeRLWEBatchResidues` recovers the canonical mask and body residue lists of an encoded
RLWE batch. -/
theorem decodeRLWEBatchResidues_encodeRLWEBatch {d q n_samp : ℕ}
    (B : Fin n_samp → Ciphertext d q) :
    decodeRLWEBatchResidues n_samp d (encodeRLWEBatch B) =
      (List.ofFn fun t : Fin n_samp => polyResidues (B t).mask.coeffs,
        List.ofFn fun t : Fin n_samp => polyResidues (B t).body.coeffs) := by
  dsimp only [decodeRLWEBatchResidues, encodeRLWEBatch, ModuleLWE.encodeSample]
  rw [Decoder.decode_enc]
  have hA := ModuleLWE.entryResidues_encodeMatrix (rlweBatchEquivModuleLWE.symm B).1
  have hb := ModuleLWE.chunkResidues_flattenPolyVec (rlweBatchEquivModuleLWE.symm B).2
  ext1
  · rw [hA, List.map_ofFn]
    apply List.ext_getElem (by simp) fun t ht _ => ?_
    simp [polyVecResidues, rlweBatchEquivModuleLWE]
  · rw [hb]
    apply List.ext_getElem (by simp [polyVecResidues]) fun t ht _ => ?_
    simp [polyVecResidues, rlweBatchEquivModuleLWE]

/-- `rlweTrialTransformResidues` computes the `encodeRLWEBatch` word of one `rlweS2DTrial`
transformed batch. -/
theorem rlweTrialTransformResidues_eq {m q n_samp : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (i₀ : Fin (2 ^ m)) {k : ℕ} (hk : Odd k) (g : ZMod q)
    (s' : Negacyclic (ZMod q) (2 ^ m)) (r : Fin n_samp → ZMod q)
    (u : Fin n_samp → Fin (2 ^ m) → ZMod q) (B : Fin n_samp → Ciphertext (2 ^ m) q) :
    rlweTrialTransformResidues (2 ^ m) q ζ.val i₀.val k g.val
        (polyResidues s'.coeffs) (List.ofFn fun t => (r t).val)
        (List.ofFn fun t => polyResidues (u t)).flatten
        (List.ofFn fun t => polyResidues (B t).mask.coeffs)
        (List.ofFn fun t => polyResidues (B t).body.coeffs) =
      encodeRLWEBatch fun t =>
        rlweSlotShiftDet ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀) (r t) (u t)
          (rlweRerandomize s' (Ciphertext.mapAut k hk (B t))) := by
  let d := 2 ^ m
  have hg' : ((g.val + crtEvalSlot d q ζ.val i₀.val (polyResidues s'.coeffs)) % q : ℕ) =
      (g + negacyclicCRTEquiv ζ hprim s' i₀).val := by
    have heq :
        (((g.val + crtEvalSlot d q ζ.val i₀.val (polyResidues s'.coeffs)) % q : ℕ) : ZMod q) =
        g + negacyclicCRTEquiv ζ hprim s' i₀ := by
      rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, natCast_crtEvalSlot ζ hprim s' i₀]
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q))] at hval
  have huSlice : ∀ t : Fin n_samp,
      (((List.ofFn fun t' : Fin n_samp => polyResidues (u t')).flatten.drop (t.val * d)).take d) =
        polyResidues (u t) := by
    refine (List.sliceBlocks_iff_eq_flatten (fun t' => polyResidues (u t'))
      (fun _ => by simp [d, polyResidues]) ?_).mpr rfl
    simp [List.length_flatten, List.map_ofFn, Function.comp_def, d, polyResidues]
  have hslot (ft : Fin n_samp) :
      rlweSlotShiftDetResidues d q ζ.val i₀.val
          ((g.val + crtEvalSlot d q ζ.val i₀.val (polyResidues s'.coeffs)) % q) (r ft).val
          (((List.ofFn fun t' => polyResidues (u t')).flatten.drop (ft.val * d)).take d)
          (rlweRerandomizeResidues d q (polyResidues s'.coeffs)
            (galoisAutomorphResidues d q k (polyResidues (B ft).mask.coeffs))
            (galoisAutomorphResidues d q k (polyResidues (B ft).body.coeffs))).1
          (rlweRerandomizeResidues d q (polyResidues s'.coeffs)
            (galoisAutomorphResidues d q k (polyResidues (B ft).mask.coeffs))
            (galoisAutomorphResidues d q k (polyResidues (B ft).body.coeffs))).2 =
        (polyResidues (rlweSlotShiftDet ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀)
            (r ft) (u ft) (rlweRerandomize s' (Ciphertext.mapAut k hk (B ft)))).mask.coeffs,
          polyResidues (rlweSlotShiftDet ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀)
            (r ft) (u ft) (rlweRerandomize s' (Ciphertext.mapAut k hk (B ft)))).body.coeffs) := by
    rw [hg', huSlice ft, galoisAutomorphResidues_polyResidues k hk,
      galoisAutomorphResidues_polyResidues k hk]
    change rlweSlotShiftDetResidues d q ζ.val i₀.val
        (g + negacyclicCRTEquiv ζ hprim s' i₀).val (r ft).val (polyResidues (u ft))
        (rlweRerandomizeResidues d q (polyResidues s'.coeffs)
          (polyResidues (Ciphertext.mapAut k hk (B ft)).mask.coeffs)
          (polyResidues (Ciphertext.mapAut k hk (B ft)).body.coeffs)).1
        (rlweRerandomizeResidues d q (polyResidues s'.coeffs)
          (polyResidues (Ciphertext.mapAut k hk (B ft)).mask.coeffs)
          (polyResidues (Ciphertext.mapAut k hk (B ft)).body.coeffs)).2 = _
    rw [rlweRerandomizeResidues_eq, rlweSlotShiftDetResidues_eq]
  rw [rlweTrialTransformResidues]
  simp only [List.length_ofFn, ← encodeRLWEBatchResidues_polyResidues]
  congr 1 <;> apply List.ext_getElem (by simp) fun t ht _ => by
    have htn : t < n_samp := by simpa using ht
    first
    | simpa [List.getElem_map, List.getElem_range, List.getElem_ofFn,
        List.getD_eq_getElem?_getD, List.getElem?_ofFn, htn, Option.getD_some] using
        congrArg Prod.fst (hslot ⟨t, htn⟩)
    | simpa [List.getElem_map, List.getElem_range, List.getElem_ofFn,
        List.getD_eq_getElem?_getD, List.getElem?_ofFn, htn, Option.getD_some] using
        congrArg Prod.snd (hslot ⟨t, htn⟩)

/-- Slice of `List.ofFn f` corresponding to block `(j, g, rep)` under `rlweBlockEquiv`. -/
theorem slice_list_ofFn_rlweBlock {α : Type*} {d q N n_samp : ℕ}
    (f : Fin (rlweS2DSamples d q N n_samp) → α)
    (j : Fin d) (g : Fin q) (rep : Fin N) :
    ((List.ofFn f).drop (((j.val * q + g.val) * N + rep.val) * n_samp)).take n_samp =
      List.ofFn fun t : Fin n_samp => f (rlweBlockEquiv d q N n_samp (j, g, rep, t)) := by
  let idx : ℕ := (j.val * q + g.val) * N + rep.val
  have hidx_lt : idx < d * q * N := by
    have hlt := (finProdFinEquiv (finProdFinEquiv (j, g), rep)).isLt
    change rep.val + N * (g.val + q * j.val) < d * q * N at hlt
    have heq : idx = rep.val + N * (g.val + q * j.val) := by
      dsimp only [idx]
      ring
    omega
  have hbound : idx * n_samp + n_samp ≤ rlweS2DSamples d q N n_samp := by
    calc idx * n_samp + n_samp = (idx + 1) * n_samp := by ring
      _ ≤ (d * q * N) * n_samp := Nat.mul_le_mul_right n_samp hidx_lt
      _ = rlweS2DSamples d q N n_samp := rfl
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le' hbound)
  · intro t ht _
    simp only [List.length_take, List.length_drop, List.length_ofFn] at ht
    have ht_lt : t < n_samp := lt_of_lt_of_le ht (Nat.min_le_left _ _)
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    congr 1
    exact Fin.ext (rlweBlockEquiv_val d q N n_samp j g rep ⟨t, ht_lt⟩).symm

end Cslib.Crypto.RLWE
