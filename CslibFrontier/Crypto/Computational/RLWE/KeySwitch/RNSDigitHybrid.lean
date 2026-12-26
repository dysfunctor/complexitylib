/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.Automorphism
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Hybrid
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.RNSHybrid
public import CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic
public import CslibFrontier.Crypto.Computational.RLWE.Tensor
public import CslibFrontier.Init

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Multi-Digit `dnum`-Partitioned RNS-CRT Hybrid Key-Switching

Generalizes single-limb RNS-CRT hybrid key-switching
(`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/RNSHybrid.lean`) and single-digit hybrid
key-switching (`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Hybrid.lean`) to arbitrary
`dnum`-block partitions of an `RNSBasis k` `B` over `Negacyclic (ZMod B.Q) d` (background:
[BajardEynardHasanZucca2017], [BrakerskiGentryVaikuntanathan2014], [CheonHanKimKimSong2018],
[CheonKimKimSong2017], [FanVercauteren2012], [GentryHaleviSmart2012], [GentryHaleviSmart2012b],
[HaleviPolyakovShoup2019]):

1. **Block partitions and coarsened RNS basis (`RNSBlockPartition`, `RNSBlockPartition.blockMod`,
   `RNSBlockPartition.one_lt_blockMod`, `RNSBlockPartition.pairwise_coprime_blockMod`,
   `RNSBlockPartition.toBlockBasis`, `RNSBlockPartition.toBlockBasis_Q`):** represents a partition
   of `Fin k` into `dnum` nonempty disjoint digit blocks by a surjective map
   `assign : Fin k → Fin dnum`, proves `1 < blockMod j`, pairwise coprimality, and
   `∏ j, blockMod j = B.Q`, and constructs a coarsened `RNSBasis dnum` with the same composite
   modulus `B.Q`.
2. **Per-block pure-RNS decomposition (`RNSBlockPartition.blockList`,
   `RNSBlockPartition.blockSubBasis`, `RNSBlockPartition.blockSubBasis_Q`,
   `rnsBlockDecompOfLimbs`, `rnsBlockDecompOfLimbs_eq_rnsDigitDecomp`):** computes each centered
   block digit directly from the RNS limbs belonging to block `j` via `rnsRingEquiv` on the
   block's sub-basis (without reconstructing modulo the full `B.Q`), and proves exact agreement with
   `rnsDigitDecomp (π.toBlockBasis B)`.
3. **`dnum`-entry hybrid key-switching, relinearization, and rotation (`IsRNSBlockHybridKSK`,
   `rnsBlockHybridKSKEncrypt`, `isRNSBlockHybridKSK_rnsBlockHybridKSKEncrypt`,
   `rnsBlockHybridKeySwitch`, `phase_rnsBlockHybridKeySwitch_noise_le`, `rnsBlockHybridRelin`,
   `phase_rnsBlockHybridRelin_noise_le`, `rnsBlockHybridAutomorphKeySwitch`,
   `phase_rnsBlockHybridAutomorphKeySwitch_noise_le`):** operates directly over `ZMod B.Q` and
   `ZMod (B.Q * P)` using only `dnum` key-switching entries, reusing `hybridKeySwitchWith` and
   `rnsHybridKSNoiseBound (π.toBlockBasis B)`.
4. **Boundary specializations and refinement tradeoff (`RNSBlockPartition.fine`,
   `RNSBlockPartition.single`, `RNSBlockPartition.coarsen`, `rnsBlockHybridKeySwitch_fine`,
   `rnsBlockHybridKeySwitch_single`, `rnsHybridKSNoiseBound_fine`, `rnsHybridKSNoiseBound_single`,
   `sum_blockMod_div_two_le_coarsen`, `sum_blockMod_div_two_lt_coarsen`,
   `sum_blockMod_div_two_lt`, `rnsHybridKSNoiseBound_le_coarsen`):** proves exact equality with
   `rnsHybridKeySwitch` at `dnum = k` (`fine`) and `hybridKeySwitchSingle` at `dnum = 1`
   (`single`), plus weak and strict digit-sum monotonicity under coarsening/splitting (exploiting
   pairwise coprimality to rule out the equality case `2 / 2 + 2 / 2 = (2 * 2) / 2`).

## Scope

* All definitions are `100%` computable (`0` `noncomputable` definitions) and `@[expose]`d so
  ordinary `module` clients can evaluate concrete parameters.
* `RNSBlockPartition` requires `hsurj : Function.Surjective assign` (every block nonempty) so that
  every block modulus satisfies `1 < blockMod j`, matching `RNSBasis.hq` in
  `CslibFrontier/Crypto/Computational/RLWE/RNSArithmetic.lean`. At `k = 0`, `fine 0` gives the
  unique `dnum = 0` partition; `single` requires `0 < k`.
* Setting `t = 1` specializes `phase_rnsBlockHybridKeySwitch_noise_le` to unscaled BFV/CKKS keys via
  `Nat.coprime_one_left P`. Pure-RNS `ModUp` base extension onto an auxiliary RNS basis,
  probabilistic noise bounds, and computational security reductions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.RNSBlockPartition`: surjective assignment `Fin k → Fin dnum` partitioning `k`
  RNS limbs into `dnum` nonempty digit blocks, with `fine`, `single`, `coarsen`, `blockMod`,
  `toBlockBasis`, `blockList`, and `blockSubBasis`.
* `Cslib.Crypto.RLWE.rnsBlockDecompOfLimbs`: centered block-CRT digit decomposition computed
  directly from per-limb RNS residues via each block's sub-basis.
* `Cslib.Crypto.RLWE.IsRNSBlockHybridKSK`, `Cslib.Crypto.RLWE.rnsBlockHybridKSKEncrypt`: validity
  predicate and constructor for a `dnum`-entry `t`-scaled block-hybrid key over `ZMod (B.Q * P)`.
* `Cslib.Crypto.RLWE.rnsBlockHybridKeySwitch`, `Cslib.Crypto.RLWE.rnsBlockHybridRelin`,
  `Cslib.Crypto.RLWE.rnsBlockHybridAutomorphKeySwitch`: `dnum`-entry hybrid key-switching,
  quadratic relinearization, and odd Galois substitution over `ZMod B.Q`.

## Main results

* `Cslib.Crypto.RLWE.RNSBlockPartition.toBlockBasis_Q`: `(π.toBlockBasis B).Q = B.Q`.
* `Cslib.Crypto.RLWE.rnsBlockDecompOfLimbs_eq_rnsDigitDecomp`: exact equivalence of pure-RNS
  per-block decomposition with `rnsDigitDecomp (π.toBlockBasis B)`.
* `Cslib.Crypto.RLWE.phase_rnsBlockHybridKeySwitch_noise_le`,
  `Cslib.Crypto.RLWE.phase_rnsBlockHybridRelin_noise_le`,
  `Cslib.Crypto.RLWE.phase_rnsBlockHybridAutomorphKeySwitch_noise_le`: exact phase identities and
  `rnsHybridKSNoiseBound (π.toBlockBasis B)` bounds.
* `Cslib.Crypto.RLWE.rnsBlockHybridKeySwitch_fine`,
  `Cslib.Crypto.RLWE.rnsBlockHybridKeySwitch_single`: exact agreement with `rnsHybridKeySwitch`
  (`dnum = k`) and `hybridKeySwitchSingle` (`dnum = 1`).
* `Cslib.Crypto.RLWE.sum_blockMod_div_two_lt_coarsen`,
  `Cslib.Crypto.RLWE.sum_blockMod_div_two_lt`,
  `Cslib.Crypto.RLWE.rnsHybridKSNoiseBound_le_coarsen`: strict digit-sum increase under non-trivial
  coarsening (and monotonicity of `rnsHybridKSNoiseBound`).

## References

Background references only.

* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], Selected Areas in Cryptography --
  SAC 2016, LNCS, Springer, 2017, pp. 423--442.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  2014, pp. 1--36.
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology -- EUROCRYPT 2018, LNCS, Springer,
  2018, pp. 360--384.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology -- ASIACRYPT 2017, LNCS 10624, Springer,
  2017, pp. 409--437.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology -- EUROCRYPT 2012, LNCS 7237, Springer,
  2012, pp. 465--482.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology -- CRYPTO 2012, LNCS 7417, Springer,
  2012, pp. 850--867.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], Topics in Cryptology -- CT-RSA 2019, LNCS, Springer, 2019,
  pp. 83--105.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Finset

/-! ### 1. Block Partitions and Coarsened RNS Basis -/

/-- Partition of `k` RNS limbs (with pairwise-coprime moduli) into `dnum` nonempty disjoint digit
blocks, represented by a surjective assignment `assign : Fin k → Fin dnum`. -/
structure RNSBlockPartition (k dnum : ℕ) where
  /-- Digit block index assigned to each RNS limb `i : Fin k`. -/
  assign : Fin k → Fin dnum
  /-- Every digit block contains at least one limb, ensuring `1 < blockMod`. -/
  hsurj : Function.Surjective assign

namespace RNSBlockPartition

/-- Finest partition (`dnum = k`), placing each RNS limb in its own digit block. -/
@[expose] def fine (k : ℕ) : RNSBlockPartition k k where
  assign := id
  hsurj := Function.surjective_id

/-- Coarsest partition (`dnum = 1`), merging all `k > 0` limbs into a single digit block. -/
@[expose] def single {k : ℕ} (hk : 0 < k) : RNSBlockPartition k 1 where
  assign _ := ⟨0, Nat.one_pos⟩
  hsurj j := ⟨⟨0, hk⟩, Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp j.isLt)).symm⟩

/-- Coarsens `π` by merging blocks along a surjection `f : Fin dnum₁ → Fin dnum₂`. -/
@[expose] def coarsen {k dnum₁ dnum₂ : ℕ} (π : RNSBlockPartition k dnum₁)
    (f : Fin dnum₁ → Fin dnum₂) (hf : Function.Surjective f) : RNSBlockPartition k dnum₂ where
  assign := f ∘ π.assign
  hsurj := hf.comp π.hsurj

/-- Product of the moduli in digit block `j : Fin dnum`. -/
@[expose] def blockMod {k dnum : ℕ} (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (j : Fin dnum) : ℕ :=
  ∏ i ∈ univ.filter (fun i => π.assign i = j), B.q i

/-- Every digit block modulus is strictly greater than `1`. -/
theorem one_lt_blockMod {k dnum : ℕ} (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (j : Fin dnum) : 1 < π.blockMod B j := by
  obtain ⟨i, hi⟩ := π.hsurj j
  have hmem : i ∈ univ.filter (fun i => π.assign i = j) := mem_filter.mpr ⟨mem_univ i, hi⟩
  exact (B.hq i).trans_le (single_le_prod (fun l _ => B.q_pos l) hmem)

/-- Distinct digit block moduli are pairwise coprime. -/
theorem pairwise_coprime_blockMod {k dnum : ℕ} (π : RNSBlockPartition k dnum) (B : RNSBasis k) :
    Pairwise fun j₁ j₂ => Nat.Coprime (π.blockMod B j₁) (π.blockMod B j₂) := by
  intro j₁ j₂ hne
  refine Nat.Coprime.prod_left fun i₁ hi₁ => Nat.Coprime.prod_right fun i₂ hi₂ => B.hcop fun h => ?_
  have h1 := (mem_filter.mp hi₁).2
  rw [h, (mem_filter.mp hi₂).2] at h1
  exact hne h1.symm

/-- Coarsened `RNSBasis dnum` whose moduli are the block products `π.blockMod B j`. -/
@[expose] def toBlockBasis {k dnum : ℕ} (π : RNSBlockPartition k dnum) (B : RNSBasis k) :
    RNSBasis dnum where
  q := π.blockMod B
  hq := π.one_lt_blockMod B
  hcop := π.pairwise_coprime_blockMod B

/-- The coarsened basis has the exact same composite modulus `B.Q`. -/
theorem toBlockBasis_Q {k dnum : ℕ} (π : RNSBlockPartition k dnum) (B : RNSBasis k) :
    (π.toBlockBasis B).Q = B.Q :=
  prod_fiberwise_of_maps_to (s := univ) (g := π.assign) (fun _ _ => mem_univ _) B.q

/-- Under the finest partition, each block modulus is the original limb modulus `B.q j`. -/
@[simp] theorem blockMod_fine {k : ℕ} (B : RNSBasis k) (j : Fin k) :
    (fine k).blockMod B j = B.q j := by
  rw [blockMod, fine]
  change ∏ i ∈ univ.filter (fun i => i = j), B.q i = B.q j
  rw [prod_filter]
  simp only [prod_ite_eq', mem_univ, ↓reduceIte]

/-- Under the single-block partition, the sole block modulus is the composite modulus `B.Q`. -/
@[simp] theorem blockMod_single {k : ℕ} (hk : 0 < k) (B : RNSBasis k) (j : Fin 1) :
    (single hk).blockMod B j = B.Q := by
  have hj : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp j.isLt))
  subst hj
  simp only [blockMod, single, filter_true, RNSBasis.Q]

/-- Each coarsened block modulus is the product of the merged fine block moduli. -/
theorem blockMod_coarsen {k dnum₁ dnum₂ : ℕ} (π : RNSBlockPartition k dnum₁) (B : RNSBasis k)
    (f : Fin dnum₁ → Fin dnum₂) (hf : Function.Surjective f) (j₂ : Fin dnum₂) :
    (π.coarsen f hf).blockMod B j₂ = ∏ j₁ ∈ univ.filter (fun j₁ => f j₁ = j₂), π.blockMod B j₁
    := by
  have h := prod_fiberwise_of_maps_to (s := univ.filter (fun i => f (π.assign i) = j₂))
    (t := univ.filter (fun j₁ => f j₁ = j₂)) (g := π.assign) (f := B.q)
    (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
  dsimp only [blockMod, coarsen, Function.comp_apply]
  rw [← h]
  refine prod_congr rfl fun j₁ hj₁ => prod_congr (ext fun i => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  intro hi
  rw [hi, (mem_filter.mp hj₁).2]

/-- Ordered computable list of RNS limb indices belonging to digit block `j`. -/
@[expose] def blockList {k dnum : ℕ} (π : RNSBlockPartition k dnum) (j : Fin dnum) : List (Fin k) :=
  (List.finRange k).filter (fun i => decide (π.assign i = j))

/-- Sub-basis of `B` restricted to the limbs in digit block `j`. -/
@[expose] def blockSubBasis {k dnum : ℕ} (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (j : Fin dnum) : RNSBasis (π.blockList j).length where
  q l := B.q (π.blockList j)[l]
  hq l := B.hq _
  hcop _ _ h := B.hcop fun heq =>
    h (List.nodup_iff_injective_getElem.mp ((List.nodup_finRange k).filter _) heq)

/-- The composite modulus of `blockSubBasis π B j` equals `π.blockMod B j`. -/
theorem blockSubBasis_Q {k dnum : ℕ} (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (j : Fin dnum) : (π.blockSubBasis B j).Q = π.blockMod B j := by
  have hto : (π.blockList j).toFinset = univ.filter (fun i => π.assign i = j) := by
    ext i
    simp [blockList]
  have hnd : (π.blockList j).Nodup := (List.nodup_finRange k).filter _
  rw [RNSBasis.Q, blockMod, ← hto, List.prod_toFinset _ hnd]
  dsimp only [blockSubBasis]
  rw [← List.prod_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun n hn _ => by simp [Fin.getElem_fin]

end RNSBlockPartition

/-! ### 2. Pure-RNS Per-Block Digit Decomposition -/

/-- Centered block-CRT digit decomposition computed directly from the `k` RNS residue limbs via
each block's `blockSubBasis` CRT reconstruction and `rnsCoeffCentered`, avoiding reconstruction
modulo the full `B.Q`. -/
@[expose] def rnsBlockDecompOfLimbs {k dnum d : ℕ} (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (limbs : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) : Fin dnum → Negacyclic ℤ d :=
  fun j => Negacyclic.ofCoeffs fun r =>
    rnsCoeffCentered (π.toBlockBasis B) (fun j' =>
      ZMod.castHom (π.blockSubBasis_Q B j').symm.dvd (ZMod ((π.toBlockBasis B).q j'))
        ((rnsRingEquiv (π.blockSubBasis B j')).symm fun l => (limbs (π.blockList j')[l]).coeffs r))
      j

/-- Pure-RNS per-block decomposition of `rnsPolyEquiv B d a` equals
`rnsDigitDecomp (π.toBlockBasis B)` applied to `a` cast along `(π.toBlockBasis B).Q = B.Q`. -/
theorem rnsBlockDecompOfLimbs_eq_rnsDigitDecomp {k dnum d : ℕ} (π : RNSBlockPartition k dnum)
    (B : RNSBasis k) (a : Negacyclic (ZMod B.Q) d) :
    rnsBlockDecompOfLimbs π B (rnsPolyEquiv B d a) =
      rnsDigitDecomp (π.toBlockBasis B)
        (mapPoly (ZMod.castHom (π.toBlockBasis_Q B).dvd (ZMod (π.toBlockBasis B).Q)) a) := by
  funext j
  ext r
  have : NeZero (π.blockMod B j) := ⟨(Nat.zero_lt_of_lt (π.one_lt_blockMod B j)).ne'⟩
  simp only [rnsBlockDecompOfLimbs, coeffs_rnsDigitDecomp, rnsCoeffCentered, rnsRingEquiv_apply,
    coeffs_mapPoly]
  congr 2
  have hQ := π.toBlockBasis_Q B
  have hS := π.blockSubBasis_Q B j
  have hsub_dvd : (π.blockSubBasis B j).Q ∣ (π.toBlockBasis B).Q :=
    hS ▸ (π.toBlockBasis B).q_dvd_Q j
  have hsub_eq :
      (rnsRingEquiv (π.blockSubBasis B j)).symm
        (fun l => (rnsPolyEquiv B d a (π.blockList j)[l]).coeffs r) =
      ZMod.castHom hsub_dvd (ZMod (π.blockSubBasis B j).Q)
        (ZMod.castHom hQ.dvd (ZMod (π.toBlockBasis B).Q) (a.coeffs r)) := by
    apply (rnsRingEquiv (π.blockSubBasis B j)).injective
    have hinv := (rnsRingEquiv (π.blockSubBasis B j)).apply_symm_apply
      (fun l : Fin (π.blockList j).length =>
        ((rnsPolyEquiv B d a (π.blockList j)[l]).coeffs r : ZMod ((π.blockSubBasis B j).q l)))
    rw [hinv]
    funext l
    rw [rnsRingEquiv_apply, rnsPolyEquiv_coeffs, rnsRingEquiv_apply, ← RingHom.comp_apply,
      ZMod.castHom_comp ((π.blockSubBasis B j).q_dvd_Q l) hsub_dvd, ← RingHom.comp_apply,
      ZMod.castHom_comp (((π.blockSubBasis B j).q_dvd_Q l).trans hsub_dvd) hQ.dvd]
    rfl
  rw [hsub_eq]
  have hS' : (π.toBlockBasis B).q j ∣ (π.blockSubBasis B j).Q := hS.symm.dvd
  exact RingHom.congr_fun (ZMod.castHom_comp hS' hsub_dvd)
    (ZMod.castHom hQ.dvd (ZMod (π.toBlockBasis B).Q) (a.coeffs r))

/-! ### 3. `dnum`-Partitioned Hybrid Key-Switching, Relinearization, and Rotation -/

/-- Validity predicate for a `dnum`-entry `t`-scaled block-hybrid key-switching key over
`ZMod (B.Q * P)` from `s₁` to `s₂`, delegating to `IsRNSHybridKSK (π.toBlockBasis B)` via
`π.toBlockBasis_Q B`. -/
@[expose] def IsRNSBlockHybridKSK {k dnum d : ℕ} (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (t P : ℕ) (s₁ s₂ : Negacyclic ℤ d) (ksk : KeySwitchKey d (B.Q * P) dnum)
    (e_ksk : Fin dnum → Negacyclic ℤ d) : Prop :=
  IsRNSHybridKSK (π.toBlockBasis B) t P s₁ s₂
    (congrArg (· * P) (π.toBlockBasis_Q B).symm ▸ ksk) e_ksk

/-- Computable constructor for a `dnum`-entry `t`-scaled block-hybrid key over `ZMod (B.Q * P)`,
delegating to `rnsHybridKSKEncrypt (π.toBlockBasis B)` via `π.toBlockBasis_Q B`. -/
@[expose] def rnsBlockHybridKSKEncrypt {k dnum d : ℕ} (π : RNSBlockPartition k dnum)
    (B : RNSBasis k) (t P : ℕ) (s₁ s₂ : Negacyclic ℤ d)
    (a_ksk : Fin dnum → Negacyclic (ZMod (B.Q * P)) d) (e_ksk : Fin dnum → Negacyclic ℤ d) :
    KeySwitchKey d (B.Q * P) dnum :=
  congrArg (· * P) (π.toBlockBasis_Q B) ▸
    rnsHybridKSKEncrypt (π.toBlockBasis B) t P s₁ s₂
      (congrArg (· * P) (π.toBlockBasis_Q B).symm ▸ a_ksk) e_ksk

/-- `rnsBlockHybridKSKEncrypt` satisfies `IsRNSBlockHybridKSK`. -/
@[simp] theorem isRNSBlockHybridKSK_rnsBlockHybridKSKEncrypt {k dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (t P : ℕ) (s₁ s₂ : Negacyclic ℤ d)
    (a_ksk : Fin dnum → Negacyclic (ZMod (B.Q * P)) d) (e_ksk : Fin dnum → Negacyclic ℤ d) :
    IsRNSBlockHybridKSK π B t P s₁ s₂ (rnsBlockHybridKSKEncrypt π B t P s₁ s₂ a_ksk e_ksk) e_ksk :=
  (π.toBlockBasis_Q B).rec
    (motive := fun q h => ∀ a : Fin dnum → Negacyclic (ZMod (q * P)) d,
      IsRNSHybridKSK (π.toBlockBasis B) t P s₁ s₂
        (congrArg (· * P) h.symm ▸
          (congrArg (· * P) h ▸ rnsHybridKSKEncrypt (π.toBlockBasis B) t P s₁ s₂
            (congrArg (· * P) h.symm ▸ a) e_ksk : KeySwitchKey d (q * P) dnum)) e_ksk)
    (fun a => isRNSHybridKSK_rnsHybridKSKEncrypt _ _ _ _ _ a e_ksk) a_ksk

/-- Multi-digit `dnum`-partitioned RNS-CRT hybrid key-switching over `ZMod (B.Q * P)`: delegates to
`rnsHybridKeySwitch (π.toBlockBasis B)` along `π.toBlockBasis_Q B` so callers stay on `ZMod B.Q`. -/
@[expose] def rnsBlockHybridKeySwitch {k dnum d : ℕ} (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (t P : ℕ) (ksk : KeySwitchKey d (B.Q * P) dnum) (ct : Ciphertext d B.Q) : Ciphertext d B.Q :=
  π.toBlockBasis_Q B ▸
    rnsHybridKeySwitch (π.toBlockBasis B) t P
      (congrArg (· * P) (π.toBlockBasis_Q B).symm ▸ ksk) ((π.toBlockBasis_Q B).symm ▸ ct)

/-- Exact phase identity and block-level noise bound
`rnsHybridKSNoiseBound (π.toBlockBasis B) d P B_ksk (∑ l, (s₂.coeffs l).natAbs)` for
`rnsBlockHybridKeySwitch` (`t = 1` specializes to unscaled BFV/CKKS). -/
theorem phase_rnsBlockHybridKeySwitch_noise_le {k dnum d B_ksk : ℕ} (π : RNSBlockPartition k dnum)
    (B : RNSBasis k) (t P : ℕ) (hP : 0 < P) (hcop : Nat.Coprime t P)
    (ksk : KeySwitchKey d (B.Q * P) dnum) (ct : Ciphertext d B.Q) (s₁ s₂ : Negacyclic ℤ d)
    (e_ksk : Fin dnum → Negacyclic ℤ d) (hksk : IsRNSBlockHybridKSK π B t P s₁ s₂ ksk e_ksk)
    (he_bd : ∀ j i, |(e_ksk j).coeffs i| ≤ (B_ksk : ℤ)) :
    ∃ q_err : Negacyclic ℤ d,
      (rnsBlockHybridKeySwitch π B t P ksk ct).phase (castPoly s₂) =
        ct.phase (castPoly s₁) - (t : ZMod B.Q) • castPoly q_err ∧
      ∀ i : Fin d, |q_err.coeffs i| ≤
        (rnsHybridKSNoiseBound (π.toBlockBasis B) d P B_ksk
          (∑ l : Fin d, (s₂.coeffs l).natAbs) : ℕ) :=
  (π.toBlockBasis_Q B).rec
    (motive := fun q h => ∀ (ksk' : KeySwitchKey d (q * P) dnum) (ct' : Ciphertext d q),
      IsRNSHybridKSK (π.toBlockBasis B) t P s₁ s₂ (congrArg (· * P) h.symm ▸ ksk') e_ksk →
      ∃ q_err : Negacyclic ℤ d,
        (h ▸ rnsHybridKeySwitch (π.toBlockBasis B) t P
          (congrArg (· * P) h.symm ▸ ksk') (h.symm ▸ ct') : Ciphertext d q).phase (castPoly s₂) =
          ct'.phase (castPoly s₁) - (t : ZMod q) • castPoly q_err ∧
        ∀ i : Fin d, |q_err.coeffs i| ≤
          (rnsHybridKSNoiseBound (π.toBlockBasis B) d P B_ksk
            (∑ l : Fin d, (s₂.coeffs l).natAbs) : ℕ))
    (fun ksk' ct' hk => phase_rnsHybridKeySwitch_noise_le _ _ _ hP hcop ksk' ct' s₁ s₂ e_ksk hk
      he_bd)
    ksk ct hksk

/-- `dnum`-partitioned RNS-CRT hybrid relinearization of a `QuadCiphertext (ZMod B.Q) d`,
delegating to `rnsHybridRelin (π.toBlockBasis B)` along `π.toBlockBasis_Q B`. -/
@[expose] def rnsBlockHybridRelin {k dnum d : ℕ} (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (t P : ℕ) (rlk : KeySwitchKey d (B.Q * P) dnum) (qct : QuadCiphertext (ZMod B.Q) d) :
    Ciphertext d B.Q :=
  π.toBlockBasis_Q B ▸
    rnsHybridRelin (π.toBlockBasis B) t P
      (congrArg (· * P) (π.toBlockBasis_Q B).symm ▸ rlk) ((π.toBlockBasis_Q B).symm ▸ qct)

/-- Exact phase identity and `rnsHybridKSNoiseBound (π.toBlockBasis B)` bound for
`rnsBlockHybridRelin`. -/
theorem phase_rnsBlockHybridRelin_noise_le {k dnum d B_ksk : ℕ} (π : RNSBlockPartition k dnum)
    (B : RNSBasis k) (t P : ℕ) (hP : 0 < P) (hcop : Nat.Coprime t P)
    (rlk : KeySwitchKey d (B.Q * P) dnum) (qct : QuadCiphertext (ZMod B.Q) d)
    (s : Negacyclic ℤ d) (e_rlk : Fin dnum → Negacyclic ℤ d)
    (hrlk : IsRNSBlockHybridKSK π B t P (s ^ 2) s rlk e_rlk)
    (he_bd : ∀ j i, |(e_rlk j).coeffs i| ≤ (B_ksk : ℤ)) :
    ∃ q_err : Negacyclic ℤ d,
      (rnsBlockHybridRelin π B t P rlk qct).phase (castPoly s) =
        qct.phase (castPoly s) - (t : ZMod B.Q) • castPoly q_err ∧
      ∀ i : Fin d, |q_err.coeffs i| ≤
        (rnsHybridKSNoiseBound (π.toBlockBasis B) d P B_ksk
          (∑ l : Fin d, (s.coeffs l).natAbs) : ℕ) :=
  (π.toBlockBasis_Q B).rec
    (motive := fun q h => ∀ (rlk' : KeySwitchKey d (q * P) dnum) (qct' : QuadCiphertext (ZMod q) d),
      IsRNSHybridKSK (π.toBlockBasis B) t P (s ^ 2) s (congrArg (· * P) h.symm ▸ rlk') e_rlk →
      ∃ q_err : Negacyclic ℤ d,
        (h ▸ rnsHybridRelin (π.toBlockBasis B) t P
          (congrArg (· * P) h.symm ▸ rlk') (h.symm ▸ qct') : Ciphertext d q).phase (castPoly s) =
          qct'.phase (castPoly s) - (t : ZMod q) • castPoly q_err ∧
        ∀ i : Fin d, |q_err.coeffs i| ≤
          (rnsHybridKSNoiseBound (π.toBlockBasis B) d P B_ksk
            (∑ l : Fin d, (s.coeffs l).natAbs) : ℕ))
    (fun rlk' qct' hr => phase_rnsHybridRelin_noise_le _ _ _ hP hcop rlk' qct' s e_rlk hr he_bd)
    rlk qct hrlk

/-- `dnum`-partitioned RNS-CRT hybrid Galois substitution key-switching (`τ_g` followed by switching
from `τ_g(s)` back to `s`; an automorphism / slot rotation when `Nat.Coprime g d`), delegating to
`rnsHybridAutomorphKeySwitch (π.toBlockBasis B)` along `π.toBlockBasis_Q B`. -/
@[expose] def rnsBlockHybridAutomorphKeySwitch {k dnum d : ℕ} (π : RNSBlockPartition k dnum)
    (B : RNSBasis k) (t P g : ℕ) (hg : Odd g) (autk : KeySwitchKey d (B.Q * P) dnum)
    (ct : Ciphertext d B.Q) : Ciphertext d B.Q :=
  π.toBlockBasis_Q B ▸
    rnsHybridAutomorphKeySwitch (π.toBlockBasis B) t P g hg
      (congrArg (· * P) (π.toBlockBasis_Q B).symm ▸ autk) ((π.toBlockBasis_Q B).symm ▸ ct)

/-- Exact phase identity and `rnsHybridKSNoiseBound (π.toBlockBasis B)` bound for
`rnsBlockHybridAutomorphKeySwitch`. -/
theorem phase_rnsBlockHybridAutomorphKeySwitch_noise_le {k dnum d B_ksk : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (t P g : ℕ) (hP : 0 < P)
    (hcop : Nat.Coprime t P) (hg : Odd g) (autk : KeySwitchKey d (B.Q * P) dnum)
    (ct : Ciphertext d B.Q) (s : Negacyclic ℤ d) (e_autk : Fin dnum → Negacyclic ℤ d)
    (hautk : IsRNSBlockHybridKSK π B t P (galoisAutomorph g hg s) s autk e_autk)
    (he_bd : ∀ j i, |(e_autk j).coeffs i| ≤ (B_ksk : ℤ)) :
    ∃ q_err : Negacyclic ℤ d,
      (rnsBlockHybridAutomorphKeySwitch π B t P g hg autk ct).phase (castPoly s) =
        galoisAutomorph g hg (ct.phase (castPoly s)) - (t : ZMod B.Q) • castPoly q_err ∧
      ∀ i : Fin d, |q_err.coeffs i| ≤
        (rnsHybridKSNoiseBound (π.toBlockBasis B) d P B_ksk
          (∑ l : Fin d, (s.coeffs l).natAbs) : ℕ) :=
  (π.toBlockBasis_Q B).rec
    (motive := fun q h => ∀ (autk' : KeySwitchKey d (q * P) dnum) (ct' : Ciphertext d q),
      IsRNSHybridKSK (π.toBlockBasis B) t P (galoisAutomorph g hg s) s
        (congrArg (· * P) h.symm ▸ autk') e_autk →
      ∃ q_err : Negacyclic ℤ d,
        (h ▸ rnsHybridAutomorphKeySwitch (π.toBlockBasis B) t P g hg
          (congrArg (· * P) h.symm ▸ autk') (h.symm ▸ ct') : Ciphertext d q).phase (castPoly s) =
          galoisAutomorph g hg (ct'.phase (castPoly s)) - (t : ZMod q) • castPoly q_err ∧
        ∀ i : Fin d, |q_err.coeffs i| ≤
          (rnsHybridKSNoiseBound (π.toBlockBasis B) d P B_ksk
            (∑ l : Fin d, (s.coeffs l).natAbs) : ℕ))
    (fun autk' ct' ha => phase_rnsHybridAutomorphKeySwitch_noise_le _ _ _ g hP hcop hg autk' ct' s
      e_autk ha he_bd)
    autk ct hautk

/-! ### 4. Boundary Specializations and Key-Size vs. Noise Tradeoff -/

private theorem rnsBlockHybridKeySwitch_eq_castHom {k dnum d : ℕ} (π : RNSBlockPartition k dnum)
    (B : RNSBasis k) (t P : ℕ) (ksk : KeySwitchKey d (B.Q * P) dnum) (ct : Ciphertext d B.Q) :
    rnsBlockHybridKeySwitch π B t P ksk ct =
      hybridKeySwitchWith t P (rnsDigitDecomp (π.toBlockBasis B)
        (mapPoly (ZMod.castHom (π.toBlockBasis_Q B).dvd (ZMod (π.toBlockBasis B).Q)) ct.mask))
        ksk ct :=
  (π.toBlockBasis_Q B).rec
    (motive := fun q h => ∀ (ksk' : KeySwitchKey d (q * P) dnum) (ct' : Ciphertext d q),
      (h ▸ rnsHybridKeySwitch (π.toBlockBasis B) t P
        (congrArg (· * P) h.symm ▸ ksk') (h.symm ▸ ct') : Ciphertext d q) =
      hybridKeySwitchWith t P (rnsDigitDecomp (π.toBlockBasis B)
        (mapPoly (ZMod.castHom h.dvd (ZMod (π.toBlockBasis B).Q)) ct'.mask)) ksk' ct')
    (fun ksk' ct' => by
      simp only [rnsHybridKeySwitch, ZMod.castHom_self]
      congr 2)
    ksk ct

private theorem zmod_valMinAbs_castHom {m n : ℕ} (h : m = n) (x : ZMod m) :
    (ZMod.castHom h.symm.dvd (ZMod n) x).valMinAbs = x.valMinAbs := by
  subst h
  simp only [ZMod.castHom_self, RingHom.id_apply]

/-- At `dnum = k` (`RNSBlockPartition.fine k`), `rnsHybridKSNoiseBound` recovers the `k`-limb noise
bound `rnsHybridKSNoiseBound B`. -/
theorem rnsHybridKSNoiseBound_fine {k : ℕ} (B : RNSBasis k) (d P B_ksk sNorm : ℕ) :
    rnsHybridKSNoiseBound ((RNSBlockPartition.fine k).toBlockBasis B) d P B_ksk sNorm =
      rnsHybridKSNoiseBound B d P B_ksk sNorm := by
  simp only [rnsHybridKSNoiseBound, RNSBlockPartition.toBlockBasis, RNSBlockPartition.blockMod_fine]

/-- At `dnum = k` (`RNSBlockPartition.fine k`), `rnsBlockHybridKeySwitch` equals
`rnsHybridKeySwitch`. -/
theorem rnsBlockHybridKeySwitch_fine {k d : ℕ} (B : RNSBasis k) (t P : ℕ)
    (ksk : KeySwitchKey d (B.Q * P) k) (ct : Ciphertext d B.Q) :
    rnsBlockHybridKeySwitch (RNSBlockPartition.fine k) B t P ksk ct =
      rnsHybridKeySwitch B t P ksk ct := by
  simp only [rnsBlockHybridKeySwitch_eq_castHom, rnsHybridKeySwitch]
  congr 1
  funext j
  ext r
  let B' := (RNSBlockPartition.fine k).toBlockBasis B
  have hQ : B'.Q = B.Q := (RNSBlockPartition.fine k).toBlockBasis_Q B
  have hqj : B'.q j = B.q j := RNSBlockPartition.blockMod_fine B j
  have hcof : B'.cofactorNat j = B.cofactorNat j :=
    prod_congr rfl fun i _ => RNSBlockPartition.blockMod_fine B i
  simp only [coeffs_rnsDigitDecomp, rnsCoeffCentered, rnsRingEquiv_apply, coeffs_mapPoly]
  rw [← zmod_valMinAbs_castHom hqj, map_mul, ← RingHom.comp_apply,
    ZMod.castHom_comp hqj.symm.dvd (B'.q_dvd_Q j), ← RingHom.comp_apply,
    ZMod.castHom_comp (hqj.symm.dvd.trans (B'.q_dvd_Q j)) hQ.dvd]
  congr 2
  have h1 : (B.cofactorNat j : ZMod (B.q j)) *
      ZMod.castHom hqj.symm.dvd (ZMod (B.q j)) (B'.invZMod j) = 1 := by
    rw [← hcof, ← map_natCast (ZMod.castHom hqj.symm.dvd (ZMod (B.q j))) (B'.cofactorNat j),
      ← map_mul, B'.cofactorNat_mul_invZMod j, map_one]
  linear_combination B.invZMod j * h1 -
    ZMod.castHom hqj.symm.dvd (ZMod (B.q j)) (B'.invZMod j) * B.cofactorNat_mul_invZMod j

/-- At `dnum = 1` (`RNSBlockPartition.single hk`), `rnsHybridKSNoiseBound` recovers the single-digit
bound `(d * (B.Q / 2) * B_ksk + (P / 2) * (1 + sNorm)) / P`. -/
theorem rnsHybridKSNoiseBound_single {k : ℕ} (hk : 0 < k) (B : RNSBasis k) (d P B_ksk sNorm : ℕ) :
    rnsHybridKSNoiseBound ((RNSBlockPartition.single hk).toBlockBasis B) d P B_ksk sNorm =
      (d * (B.Q / 2) * B_ksk + (P / 2) * (1 + sNorm)) / P := by
  simp only [rnsHybridKSNoiseBound, Fin.sum_univ_one, RNSBlockPartition.toBlockBasis,
    RNSBlockPartition.blockMod_single]

/-- At `dnum = 1` (`RNSBlockPartition.single hk`), `rnsBlockHybridKeySwitch` equals single-digit
`hybridKeySwitchSingle` from `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Hybrid.lean`. -/
theorem rnsBlockHybridKeySwitch_single {k d : ℕ} (hk : 0 < k) (B : RNSBasis k) (t P : ℕ)
    (ksk : Ciphertext d (B.Q * P)) (ct : Ciphertext d B.Q) :
    rnsBlockHybridKeySwitch (RNSBlockPartition.single hk) B t P ⟨fun _ => ksk⟩ ct =
      hybridKeySwitchSingle t P ksk ct := by
  simp only [rnsBlockHybridKeySwitch_eq_castHom, hybridKeySwitchSingle]
  congr 1
  funext j
  ext r
  let B' := (RNSBlockPartition.single hk).toBlockBasis B
  have hQ : B'.Q = B.Q := (RNSBlockPartition.single hk).toBlockBasis_Q B
  have hqj : B'.q j = B.Q := RNSBlockPartition.blockMod_single hk B j
  have hinv : B'.invZMod j = 1 := by
    have hcof : B'.cofactorNat j = 1 := by simp [RNSBasis.cofactorNat, Fin.eq_zero j]
    simpa only [hcof, Nat.cast_one, one_mul] using B'.cofactorNat_mul_invZMod j
  change (ZMod.castHom (B'.q_dvd_Q j) (ZMod (B'.q j))
    (ZMod.castHom hQ.dvd (ZMod B'.Q) (ct.mask.coeffs r)) * B'.invZMod j).valMinAbs =
    (ct.mask.coeffs r).valMinAbs
  rw [hinv, mul_one, ← zmod_valMinAbs_castHom hqj, ← RingHom.comp_apply,
    ZMod.castHom_comp hqj.symm.dvd (B'.q_dvd_Q j), ← RingHom.comp_apply,
    ZMod.castHom_comp (hqj.symm.dvd.trans (B'.q_dvd_Q j)) hQ.dvd, ZMod.castHom_self,
    RingHom.id_apply]

private theorem sum_div_two_le_prod_div_two {ι : Type*} (s : Finset ι)
    (g : ι → ℕ) (hg : ∀ i ∈ s, 1 ≤ g i) : ∑ i ∈ s, g i / 2 ≤ (∏ i ∈ s, g i) / 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hga := hg a (mem_insert_self a s)
    have hgs := fun i hi => hg i (mem_insert_of_mem hi)
    have hp := one_le_prod hgs
    have hstep : g a / 2 + (∏ i ∈ s, g i) / 2 ≤ g a * (∏ i ∈ s, g i) / 2 := by
      have hmul : (g a / 2 + (∏ i ∈ s, g i) / 2) * 2 ≤ g a * ∏ i ∈ s, g i := by
        by_cases ha1 : g a = 1
        · rw [ha1, one_mul]
          omega
        · by_cases hp1 : (∏ i ∈ s, g i) = 1
          · rw [hp1, mul_one]
            omega
          · have : 2 ≤ g a := by omega
            have : 2 ≤ ∏ i ∈ s, g i := by omega
            nlinarith [Nat.div_mul_le_self (g a) 2, Nat.div_mul_le_self (∏ i ∈ s, g i) 2]
      exact (Nat.le_div_iff_mul_le Nat.two_pos).mpr hmul
    exact (Nat.add_le_add_left (ih hgs) _).trans hstep

/-- Weak monotonicity of the block-modulus half-sum under coarsening. -/
theorem sum_blockMod_div_two_le_coarsen {k dnum₁ dnum₂ : ℕ} (π : RNSBlockPartition k dnum₁)
    (B : RNSBasis k) (f : Fin dnum₁ → Fin dnum₂) (hf : Function.Surjective f) :
    ∑ j₁ : Fin dnum₁, π.blockMod B j₁ / 2 ≤
      ∑ j₂ : Fin dnum₂, (π.coarsen f hf).blockMod B j₂ / 2 := by
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := f) (fun _ _ => mem_univ _)]
  refine sum_le_sum fun j₂ _ => ?_
  rw [π.blockMod_coarsen B f hf j₂]
  exact sum_div_two_le_prod_div_two _ _ fun j₁ _ => (π.one_lt_blockMod B j₁).le

/-- Strict monotonicity of the block-modulus half-sum under any nontrivial coarsening
(`dnum₂ < dnum₁`). -/
theorem sum_blockMod_div_two_lt_coarsen {k dnum₁ dnum₂ : ℕ} (π : RNSBlockPartition k dnum₁)
    (B : RNSBasis k) (f : Fin dnum₁ → Fin dnum₂) (hf : Function.Surjective f)
    (hlt : dnum₂ < dnum₁) :
    ∑ j₁ : Fin dnum₁, π.blockMod B j₁ / 2 <
      ∑ j₂ : Fin dnum₂, (π.coarsen f hf).blockMod B j₂ / 2 := by
  have hninj : ¬ Function.Injective f := fun hinj => by
    have := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hninj
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := f) (fun _ _ => mem_univ _)]
  refine sum_lt_sum (fun j₂ _ => ?_) ⟨f a, mem_univ _, ?_⟩
  · rw [π.blockMod_coarsen B f hf j₂]
    exact sum_div_two_le_prod_div_two _ _ fun j₁ _ => (π.one_lt_blockMod B j₁).le
  · rw [π.blockMod_coarsen B f hf (f a)]
    let s := univ.filter fun j₁ => f j₁ = f a
    have ha : a ∈ s := mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hbt : b ∈ s.erase a := mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨mem_univ _, hab.symm⟩⟩
    have hga : 2 ≤ π.blockMod B a := π.one_lt_blockMod B a
    have hgt : ∀ i ∈ s.erase a, 1 ≤ π.blockMod B i := fun i _ => (π.one_lt_blockMod B i).le
    have hprod_ge : 2 ≤ ∏ i ∈ s.erase a, π.blockMod B i :=
      (π.one_lt_blockMod B b).trans_le (single_le_prod hgt hbt)
    have hcop_t : Nat.Coprime (π.blockMod B a) (∏ i ∈ s.erase a, π.blockMod B i) :=
      Nat.Coprime.prod_right fun i hi => π.pairwise_coprime_blockMod B (mem_erase.mp hi).1.symm
    have hstrict : π.blockMod B a / 2 + (∏ i ∈ s.erase a, π.blockMod B i) / 2 <
        π.blockMod B a * (∏ i ∈ s.erase a, π.blockMod B i) / 2 := by
      set x := π.blockMod B a
      set y := ∏ i ∈ s.erase a, π.blockMod B i
      have hmul : (x / 2 + y / 2 + 1) * 2 ≤ x * y := by
        by_cases hx2 : x = 2
        · obtain ⟨m, hm⟩ := Nat.coprime_two_left.mp (hx2 ▸ hcop_t)
          rw [hx2, hm]
          omega
        · by_cases hy2 : y = 2
          · obtain ⟨m, hm⟩ := Nat.coprime_two_right.mp (hy2 ▸ hcop_t)
            rw [hy2, hm]
            omega
          · have : 3 ≤ x := by omega
            have : 3 ≤ y := by omega
            nlinarith [Nat.div_mul_le_self x 2, Nat.div_mul_le_self y 2]
      exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le Nat.two_pos).mpr hmul)
    rw [← add_sum_erase s _ ha, ← mul_prod_erase s _ ha]
    exact (Nat.add_le_add_left (sum_div_two_le_prod_div_two (s.erase a) _ hgt) _).trans_lt hstrict

/-- Any partition with `2 ≤ dnum` strictly lowers the digit-sum `∑ j, blockMod j / 2` below the
single-digit bound `B.Q / 2`. -/
theorem sum_blockMod_div_two_lt {k dnum : ℕ} (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (hd : 2 ≤ dnum) : ∑ j : Fin dnum, π.blockMod B j / 2 < B.Q / 2 := by
  let f : Fin dnum → Fin 1 := fun _ => ⟨0, Nat.one_pos⟩
  have hf : Function.Surjective f := fun j =>
    ⟨⟨0, by omega⟩, Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp j.isLt)).symm⟩
  have hlt := sum_blockMod_div_two_lt_coarsen π B f hf (by omega)
  have hQ : ∏ j : Fin dnum, π.blockMod B j = B.Q := π.toBlockBasis_Q B
  simpa only [Fin.sum_univ_one, RNSBlockPartition.blockMod_coarsen, f, Fin.mk_zero, filter_true,
    hQ] using hlt

/-- Monotonicity of `rnsHybridKSNoiseBound` under coarsening. -/
theorem rnsHybridKSNoiseBound_le_coarsen {k dnum₁ dnum₂ : ℕ} (π : RNSBlockPartition k dnum₁)
    (B : RNSBasis k) (f : Fin dnum₁ → Fin dnum₂) (hf : Function.Surjective f)
    (d P B_ksk sNorm : ℕ) :
    rnsHybridKSNoiseBound (π.toBlockBasis B) d P B_ksk sNorm ≤
      rnsHybridKSNoiseBound ((π.coarsen f hf).toBlockBasis B) d P B_ksk sNorm :=
  Nat.div_le_div_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (sum_blockMod_div_two_le_coarsen π B f hf))) _)

/-! ### 5. Concrete Non-Degenerate and Boundary Witnesses -/

private def witBasis4 : RNSBasis 4 where
  q := ![3, 5, 7, 11]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private def witPart4to2 : RNSBlockPartition 4 2 where
  assign := ![0, 0, 1, 1]
  hsurj j := by
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩

-- Concrete `k = 4` basis `[3, 5, 7, 11]` (`Q = 1155`, `Q / 2 = 577`) grouped into `dnum = 2`
-- blocks `[15, 77]`, `d = 4`, `P = 13`, `B_ksk = 1`, ternary secrets (`‖s₂‖₁ = 3`): verifies
-- strict digit-sum and noise-bound ordering (`11 < 45 < 577` and `5 < 15 < 179 < 577`), pure-RNS
-- per-block decomposition agreement, single-digit agreement with `hybridKeySwitchSingle`, and
-- BGV (`t = 2`), CKKS/BFV (`t = 1`), relinearization, and Galois rotation (`g = 5`) all with
-- noise bound `15 < Q / 2`.
private example :
    let B := witBasis4
    let π := witPart4to2
    let B' := π.toBlockBasis B
    let hk : 0 < 4 := by decide
    let hg : Odd 5 := by decide
    let s₁ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let s₂ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 0, 1]
    let e : Fin 2 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![1, -1, 1, 0]
    let ak : Fin 2 → Negacyclic (ZMod (B.Q * 13)) 4 :=
      ![Negacyclic.ofCoeffs ![3, 5, 7, 11], Negacyclic.ofCoeffs ![2, 4, 6, 8]]
    let mkKSK (t : ℕ) (s_in : Negacyclic ℤ 4) : KeySwitchKey 4 (B.Q * 13) 2 :=
      rnsBlockHybridKSKEncrypt π B t 13 s_in s₂ ak e
    let ct₁ : Ciphertext 4 B.Q :=
      ⟨Negacyclic.ofCoeffs ![13, 29, 41, 53], Negacyclic.ofCoeffs ![7, 19, 31, 61]⟩
    let ct₂ : Ciphertext 4 B.Q :=
      ⟨Negacyclic.ofCoeffs ![5, 17, 23, 37], Negacyclic.ofCoeffs ![11, 21, 43, 59]⟩
    B.Q = 1155 ∧ B'.Q = 1155 ∧ π.blockMod B 0 = 15 ∧ π.blockMod B 1 = 77 ∧
      (∑ i : Fin 4, B.q i / 2) < (∑ j : Fin 2, π.blockMod B j / 2) ∧
      (∑ j : Fin 2, π.blockMod B j / 2) < B.Q / 2 ∧
      rnsHybridKSNoiseBound B 4 13 1 3 = 5 ∧
      rnsHybridKSNoiseBound B' 4 13 1 3 = 15 ∧
      rnsHybridKSNoiseBound ((RNSBlockPartition.single hk).toBlockBasis B) 4 13 1 3 = 179 ∧
      15 < B.Q / 2 ∧
      rnsBlockDecompOfLimbs π B (rnsPolyEquiv B 4 ct₁.mask) =
        rnsDigitDecomp B'
          (mapPoly (ZMod.castHom (π.toBlockBasis_Q B).dvd (ZMod B'.Q)) ct₁.mask) ∧
      rnsBlockHybridKeySwitch (RNSBlockPartition.single hk) B 2 13
          ⟨fun _ => (mkKSK 2 s₁).entries 0⟩ ct₁ =
        hybridKeySwitchSingle 2 13 ((mkKSK 2 s₁).entries 0) ct₁ ∧
      (∃ q_err : Negacyclic ℤ 4,
        (rnsBlockHybridKeySwitch π B 2 13 (mkKSK 2 s₁) ct₁).phase (castPoly s₂) =
          ct₁.phase (castPoly s₁) - (2 : ZMod B.Q) • castPoly q_err ∧
        ∀ i : Fin 4, |q_err.coeffs i| ≤ 15) ∧
      (∃ q_err : Negacyclic ℤ 4,
        (rnsBlockHybridKeySwitch π B 1 13 (mkKSK 1 s₁) ct₁).phase (castPoly s₂) =
          ct₁.phase (castPoly s₁) - castPoly q_err ∧
        ∀ i : Fin 4, |q_err.coeffs i| ≤ 15) ∧
      (∃ q_err : Negacyclic ℤ 4,
        (rnsBlockHybridRelin π B 2 13 (mkKSK 2 (s₂ ^ 2)) (tensorMul ct₁ ct₂)).phase (castPoly s₂) =
          (tensorMul ct₁ ct₂).phase (castPoly s₂) - (2 : ZMod B.Q) • castPoly q_err ∧
        ∀ i : Fin 4, |q_err.coeffs i| ≤ 15) ∧
      galoisAutomorph 5 hg s₂ ≠ s₂ ∧
      (∃ q_err : Negacyclic ℤ 4,
        (rnsBlockHybridAutomorphKeySwitch π B 2 13 5 hg (mkKSK 2 (galoisAutomorph 5 hg s₂)) ct₁
          ).phase (castPoly s₂) =
          galoisAutomorph 5 hg (ct₁.phase (castPoly s₂)) - (2 : ZMod B.Q) • castPoly q_err ∧
        ∀ i : Fin 4, |q_err.coeffs i| ≤ 15) := by
  intro B π B' hk hg s₁ s₂ e ak mkKSK ct₁ ct₂
  have hQ : B.Q = 1155 := by decide
  have hm0 : π.blockMod B 0 = 15 := by decide
  have hm1 : π.blockMod B 1 = 77 := by decide
  have hs4 : (∑ i : Fin 4, B.q i / 2) = 11 := by decide
  have hs2 : (∑ j : Fin 2, π.blockMod B j / 2) = 45 := by decide
  have hsn : (∑ l : Fin 4, (s₂.coeffs l).natAbs) = 3 := by decide
  have hbd4 : rnsHybridKSNoiseBound B 4 13 1 3 = 5 := by simp [rnsHybridKSNoiseBound, hs4]
  have hbd2 : rnsHybridKSNoiseBound (π.toBlockBasis B) 4 13 1 3 = 15 := by
    simp [rnsHybridKSNoiseBound, RNSBlockPartition.toBlockBasis, hs2]
  have hbd1 : rnsHybridKSNoiseBound ((RNSBlockPartition.single hk).toBlockBasis B) 4 13 1 3 = 179
      := by simp [rnsHybridKSNoiseBound_single, hQ]
  have he : ∀ j i, |(e j).coeffs i| ≤ (1 : ℤ) := fun _ i => by fin_cases i <;> decide
  have hksk (t : ℕ) (s_in : Negacyclic ℤ 4) :=
    isRNSBlockHybridKSK_rnsBlockHybridKSKEncrypt π B t 13 s_in s₂ ak e
  have hne : galoisAutomorph 5 hg s₂ ≠ s₂ := fun h => by
    have h1 := congrArg (fun p : Negacyclic ℤ 4 => p.coeffs 1) h
    have hv : (galoisAutomorph 5 hg s₂).coeffs 1 = 1 := by decide
    have hs1 : s₂.coeffs 1 = -1 := by decide
    omega
  have hlt_fine : (∑ i : Fin 4, B.q i / 2) < (∑ j : Fin 2, π.blockMod B j / 2) := by
    have h := sum_blockMod_div_two_lt_coarsen (RNSBlockPartition.fine 4) B π.assign π.hsurj
      (by decide)
    rw [show (RNSBlockPartition.fine 4).coarsen π.assign π.hsurj = π from rfl] at h
    simpa only [RNSBlockPartition.blockMod_fine] using h
  refine ⟨hQ, (π.toBlockBasis_Q B).trans hQ, hm0, hm1, hlt_fine,
    sum_blockMod_div_two_lt π B (by decide), hbd4, hbd2, hbd1, by omega,
    rnsBlockDecompOfLimbs_eq_rnsDigitDecomp π B ct₁.mask,
    rnsBlockHybridKeySwitch_single hk B 2 13 _ ct₁, ?_, ?_, ?_, hne, ?_⟩
  · obtain ⟨q_err, hph, hbd⟩ := phase_rnsBlockHybridKeySwitch_noise_le π B 2 13
      (by decide) (by decide) (mkKSK 2 s₁) ct₁ s₁ s₂ e (hksk 2 s₁) he
    exact ⟨q_err, hph.trans (by rw [Nat.cast_ofNat]),
      fun i => by simpa only [hsn, hbd2, Nat.cast_ofNat] using hbd i⟩
  · obtain ⟨q_err, hph, hbd⟩ := phase_rnsBlockHybridKeySwitch_noise_le π B 1 13
      (by decide) (Nat.coprime_one_left 13) (mkKSK 1 s₁) ct₁ s₁ s₂ e (hksk 1 s₁) he
    exact ⟨q_err, hph.trans (by rw [Nat.cast_one, one_smul]),
      fun i => by simpa only [hsn, hbd2, Nat.cast_ofNat] using hbd i⟩
  · obtain ⟨q_err, hph, hbd⟩ := phase_rnsBlockHybridRelin_noise_le π B 2 13
      (by decide) (by decide) (mkKSK 2 (s₂ ^ 2)) (tensorMul ct₁ ct₂) s₂ e (hksk 2 (s₂ ^ 2)) he
    exact ⟨q_err, hph.trans (by rw [Nat.cast_ofNat]),
      fun i => by simpa only [hsn, hbd2, Nat.cast_ofNat] using hbd i⟩
  · obtain ⟨q_err, hph, hbd⟩ := phase_rnsBlockHybridAutomorphKeySwitch_noise_le π B
      2 13 5 (by decide) (by decide) hg (mkKSK 2 (galoisAutomorph 5 hg s₂)) ct₁ s₂ e
      (hksk 2 (galoisAutomorph 5 hg s₂)) he
    exact ⟨q_err, hph.trans (by rw [Nat.cast_ofNat]),
      fun i => by simpa only [hsn, hbd2, Nat.cast_ofNat] using hbd i⟩

-- Empty `k = 0` (`dnum = 0`) and single-limb `k = 1` (`dnum = 1`, `B = [7]`, `P = 3`, `d = 2`,
-- noise `2 < 7 / 2 = 3`) boundary witnesses.
private example (B₀ : RNSBasis 0) :
    let B₁ : RNSBasis 1 := ⟨![7], fun i => by
        rw [Fin.eq_zero i]
        decide,
      fun i j h => absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) h⟩
    ((RNSBlockPartition.fine 0).toBlockBasis B₀).Q = 1 ∧
      rnsHybridKSNoiseBound ((RNSBlockPartition.fine 0).toBlockBasis B₀) 4 1 1 3 = 0 ∧
      rnsHybridKSNoiseBound ((RNSBlockPartition.single (k := 1) (by decide)).toBlockBasis B₁)
        2 3 1 1 = 2 ∧
      2 < B₁.Q / 2 ∧
      ∀ (ksk : KeySwitchKey 2 (B₁.Q * 3) 1) (ct : Ciphertext 2 B₁.Q),
        rnsBlockHybridKeySwitch (RNSBlockPartition.fine 1) B₁ 1 3 ksk ct =
          rnsHybridKeySwitch B₁ 1 3 ksk ct := by
  intro B₁
  refine ⟨((RNSBlockPartition.fine 0).toBlockBasis_Q B₀).trans rfl,
    (rnsHybridKSNoiseBound_fine B₀ 4 1 1 3).trans (by simp [rnsHybridKSNoiseBound]),
    (rnsHybridKSNoiseBound_single (by decide) B₁ 2 3 1 1).trans (by decide),
    by decide, fun ksk ct => rnsBlockHybridKeySwitch_fine B₁ 1 3 ksk ct⟩

end Cslib.Crypto.RLWE
