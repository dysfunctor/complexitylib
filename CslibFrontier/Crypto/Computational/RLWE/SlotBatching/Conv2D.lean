/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BSGS
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Packed Homomorphic 2D Zero-Padded Cross-Correlation for BFV and BGV

Defines row-major `H × W` 2D grid packing over the `2 × (2 ^ m / 2)` CRT slots of
`SlotBatching.batchEquiv`, depth-0 plaintext-kernel one-sided (bottom/right) zero-padded 2D
cross-correlation (standard ML "convolution", without kernel reversal) on both packed rows
simultaneously (with independent per-row kernels), a unified `η`-scaled phase and worst-case `ℓ_∞`
noise theorem reusing `RLWE.rotStep` and `RLWE.rotStep_phase_and_noise_le`, and exact SIMD
decryption theorems for both BFV (`η = 1`) and BGV (`η = t`) via `BFV.decrypt_scaled` and
`BGV.decrypt_scaled` (background: [BrakerskiGentryVaikuntanathan2014], [FanVercauteren2012],
[GentryHaleviSmart2012], [GentryHaleviSmart2012b], [SmartVercauteren2014]).

For an `H × W` grid with kernel dimensions `kH × kW`, `RLWE.bsgsDiag` uses `(W - 1) + (H - 1)`
rotations for a general dense linear map, whereas `slotConv2D` uses `min kH H * min kW W - 1`
nonzero rotations (fewer in the sparse small-kernel regime, e.g., `3` vs. `6` for a `2 × 2` kernel
on a `4 × 4` grid, while a full `4 × 4` kernel uses `15` vs. `6`). It follows the same
masked-rotation summation pattern as `CKKS.sparseDiagLinear`, while skipping key-switching at
shift `0` via `RLWE.rotStep`:

1. **Row-major 2D packing & cross-correlation (`pack2D`, `conv2DZeroPad`, `conv2DMaskSlots`,
   `conv2DMask`, `conv2DPlainPoly`, `batchEquiv_conv2DPlainPoly`)**: packs two `H × W` grids into
   `2 × (2 ^ m / 2)` slots via `finProdFinEquiv` (`hHW : H * W = 2 ^ m / 2`) and expresses
   one-sided (bottom/right) zero-padded 2D cross-correlation as a masked sum over active offsets
   `(dr, dc)` with `dr.val < H ∧ dc.val < W` using `min kH H * min kW W - 1` nonzero rotations
   (skipping key-switching at shift `0` via `RLWE.rotStep`).
2. **Unified homomorphic 2D cross-correlation (`slotConv2D`, `slotConv2DNoise`,
   `slotConv2DActiveCount`, `slotConv2D_phase_and_noise_le`)**: multiplies each rotated ciphertext
   by the integer plaintext mask `mask dr dc` via `Ciphertext.mulConst`, materializes every
   summand via `RLWE.materializeCiphertext`, and bounds the accumulated `η`-scaled key-switching
   noise with the closed-form noise bound `slotConv2DNoise` (multiplicative depth `0`, zero
   relinearization keys). Key-switching and mask hypotheses quantify directly over active nonzero
   shifts (`dr.val * W + dc.val ≠ 0`), modulus-coverage hypotheses are guarded by
   `1 < slotConv2DActiveCount H W kH kW →`, and input phase/noise hypotheses are guarded by
   `slotConv2DActiveCount H W kH kW ≠ 0 →`.
3. **BFV & BGV SIMD decryption (`bfv_batchEquiv_decrypt_slotConv2D`,
   `bgv_batchEquiv_decrypt_slotConv2D`)**: instantiates the unified bound at `η = 1` (BFV) and
   `η = t` (BGV) to certify exact slotwise `conv2DZeroPad` across both packed channels.

## Scope

All results are deterministic algebraic identities and worst-case base-`2 ^ b` gadget `ℓ_∞` noise
bounds over `Negacyclic (ZMod q) (2 ^ m)`. Probabilistic/sub-Gaussian noise bounds, circular 2D
convolution, multi-channel strided layers, RNS variants, and security reductions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.pack2D`: row-major packing of two `H × W` grids into
  `Fin 2 → Fin h → R`.
* `Cslib.Crypto.RLWE.SlotBatching.conv2DZeroPad`: per-row zero-padded 2D cross-correlation /
  convolution over a semiring `R`.
* `Cslib.Crypto.RLWE.SlotBatching.conv2DMaskSlots`,
  `Cslib.Crypto.RLWE.SlotBatching.conv2DMask`: masked per-offset kernel slot vector and its
  centered integer polynomial lift.
* `Cslib.Crypto.RLWE.SlotBatching.conv2DPlainPoly`: plaintext polynomial action of masked 2D
  rotations.
* `Cslib.Crypto.RLWE.SlotBatching.slotConv2DActiveCount`,
  `Cslib.Crypto.RLWE.SlotBatching.slotConv2DNoise`,
  `Cslib.Crypto.RLWE.SlotBatching.slotConv2D`: active-offset count, computable worst-case `ℕ`
  key-switching noise bound, and depth-0 homomorphic 2D convolution.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.batchEquiv_conv2DPlainPoly`: exact slotwise agreement between
  `conv2DPlainPoly` and `conv2DZeroPad` across both packed rows.
* `Cslib.Crypto.RLWE.SlotBatching.slotConv2D_phase_and_noise_le`: unified `η`-scaled phase and
  worst-case `ℓ_∞` noise bound for `slotConv2D` with sharp empty-kernel and `1 × 1` guards.
* `Cslib.Crypto.RLWE.SlotBatching.bfv_batchEquiv_decrypt_slotConv2D`: exact packed BFV decryption
  to `conv2DZeroPad` across both rows.
* `Cslib.Crypto.RLWE.SlotBatching.bgv_batchEquiv_decrypt_slotConv2D`: exact packed BGV decryption
  to `conv2DZeroPad` across both rows.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1--36, 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology -- EUROCRYPT 2012, LNCS 7237, Springer,
  2012, pp. 465--482.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology -- CRYPTO 2012, LNCS 7417, Springer,
  2012, pp. 850--867.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57--81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.Crypto.RLWE

/-! ### 1. Row-Major 2D Packing and Algebraic Convolution Identity -/

/-- Row-major packing of two `H × W` grids into `Fin 2 → Fin h → R` along `hHW : H * W = h`. -/
@[expose] def pack2D {R : Type*} {H W h : ℕ} (hHW : H * W = h)
    (img : Fin 2 → Fin H → Fin W → R) : Fin 2 → Fin h → R :=
  fun row col =>
    let p := finProdFinEquiv.symm (finCongr hHW.symm col)
    img row p.1 p.2

/-- Row-major indexing evaluation of `pack2D` at coordinates `(r, c)`. -/
@[simp] theorem pack2D_apply {R : Type*} {H W h : ℕ} (hHW : H * W = h)
    (img : Fin 2 → Fin H → Fin W → R) (row : Fin 2) (r : Fin H) (c : Fin W) :
    pack2D hHW img row (Fin.cast hHW (finProdFinEquiv (r, c))) = img row r c := by
  simp [pack2D]

/-- Per-row zero-padded 2D convolution (cross-correlation) of `img` with kernel `K`. -/
@[expose] def conv2DZeroPad {R : Type*} [NonUnitalNonAssocSemiring R] {H W kH kW : ℕ}
    (K : Fin 2 → Fin kH → Fin kW → R) (img : Fin 2 → Fin H → Fin W → R) :
    Fin 2 → Fin H → Fin W → R :=
  fun row r c =>
    ∑ dr : Fin kH, ∑ dc : Fin kW,
      if h : r.val + dr.val < H ∧ c.val + dc.val < W then
        K row dr dc * img row ⟨r.val + dr.val, h.1⟩ ⟨c.val + dc.val, h.2⟩
      else 0

/-- Masked kernel slot vector for offset `(dr, dc)`: equals `K row dr dc` at in-bounds coordinates
`(r, c)` with `r + dr < H ∧ c + dc < W`, and `0` elsewhere. -/
@[expose] def conv2DMaskSlots {R : Type*} [Zero R] {H W h kH kW : ℕ} (hHW : H * W = h)
    (K : Fin 2 → Fin kH → Fin kW → R) (dr : Fin kH) (dc : Fin kW) : Fin 2 → Fin h → R :=
  pack2D hHW fun row r c =>
    if r.val + dr.val < H ∧ c.val + dc.val < W then K row dr dc else 0

/-- Row-major indexing evaluation of `conv2DMaskSlots` at coordinates `(r, c)`. -/
@[simp] theorem conv2DMaskSlots_apply {R : Type*} [Zero R] {H W h kH kW : ℕ} (hHW : H * W = h)
    (K : Fin 2 → Fin kH → Fin kW → R) (dr : Fin kH) (dc : Fin kW)
    (row : Fin 2) (r : Fin H) (c : Fin W) :
    conv2DMaskSlots hHW K dr dc row (Fin.cast hHW (finProdFinEquiv (r, c))) =
      if r.val + dr.val < H ∧ c.val + dc.val < W then K row dr dc else 0 := by
  simp [conv2DMaskSlots]

/-- Centered integer polynomial lift of `conv2DMaskSlots` for offset `(dr, dc)`. -/
@[expose] def conv2DMask {m t H W kH kW : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hHW : H * W = 2 ^ m / 2)
    (K : Fin 2 → Fin kH → Fin kW → ZMod t) (dr : Fin kH) (dc : Fin kW) :
    Negacyclic ℤ (2 ^ m) :=
  centerLiftPoly ((batchEquiv hm ζ hprim).symm (conv2DMaskSlots hHW K dr dc))

/-- Plaintext polynomial action of masked 2D rotations over active offsets `dr < H ∧ dc < W`. -/
@[expose] def conv2DPlainPoly {R : Type*} [CommRing R] {m kH kW : ℕ} (H W : ℕ)
    (mask : Fin kH → Fin kW → Negacyclic R (2 ^ m)) (w : Negacyclic R (2 ^ m)) :
    Negacyclic R (2 ^ m) :=
  ∑ dr : Fin kH, ∑ dc : Fin kW,
    if dr.val < H ∧ dc.val < W then
      mask dr dc * galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) w
    else 0

private theorem conv2DPlainPoly_map {R S : Type*} [CommRing R] [CommRing S] {m kH kW : ℕ}
    (φ : R →+* S) (H W : ℕ) (mask : Fin kH → Fin kW → Negacyclic R (2 ^ m))
    (w : Negacyclic R (2 ^ m)) :
    mapPoly φ (conv2DPlainPoly H W mask w) =
      conv2DPlainPoly H W (fun dr dc => mapPoly φ (mask dr dc)) (mapPoly φ w) := by
  simp only [conv2DPlainPoly, map_sum]
  refine Finset.sum_congr rfl fun dr _ => Finset.sum_congr rfl fun dc _ => ?_
  split_ifs
  · rw [map_mul, mapPoly_galoisAutomorph]
  · simp

private theorem conv2DPlainPoly_add {R : Type*} [CommRing R] {m kH kW : ℕ} (H W : ℕ)
    (mask : Fin kH → Fin kW → Negacyclic R (2 ^ m)) (w₁ w₂ : Negacyclic R (2 ^ m)) :
    conv2DPlainPoly H W mask (w₁ + w₂) =
      conv2DPlainPoly H W mask w₁ + conv2DPlainPoly H W mask w₂ := by
  simp only [conv2DPlainPoly, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun dr _ => Finset.sum_congr rfl fun dc _ => ?_
  split_ifs
  · rw [map_add, mul_add]
  · simp

private theorem conv2DPlainPoly_zsmul {R : Type*} [CommRing R] {m kH kW : ℕ} (H W : ℕ)
    (mask : Fin kH → Fin kW → Negacyclic R (2 ^ m)) (c : ℤ) (w : Negacyclic R (2 ^ m)) :
    conv2DPlainPoly H W mask (c • w) = c • conv2DPlainPoly H W mask w := by
  simp only [conv2DPlainPoly, Finset.smul_sum]
  refine Finset.sum_congr rfl fun dr _ => Finset.sum_congr rfl fun dc _ => ?_
  split_ifs
  · rw [map_zsmul, mul_smul_comm]
  · simp

private theorem rotCol_finProd {m H W : ℕ} (hHW : H * W = 2 ^ m / 2)
    (r : Fin H) (c : Fin W) (dr dc : ℕ) (h1 : r.val + dr < H) (h2 : c.val + dc < W) :
    rotCol (dr * W + dc) (Fin.cast hHW (finProdFinEquiv (r, c))) =
      Fin.cast hHW (finProdFinEquiv (⟨r.val + dr, h1⟩, ⟨c.val + dc, h2⟩)) := by
  apply Fin.ext
  have hlt : c.val + dc + W * (r.val + dr) < H * W := by
    calc c.val + dc + W * (r.val + dr)
        < W + W * (r.val + dr) := by omega
      _ = W * (r.val + dr + 1) := by ring
      _ ≤ W * H := Nat.mul_le_mul_left W h1
      _ = H * W := Nat.mul_comm W H
  rw [rotCol_val]
  have hfp : ∀ (a : Fin H) (b : Fin W), (finProdFinEquiv (a, b)).val = b.val + W * a.val :=
    fun _ _ => rfl
  simp only [Fin.val_cast, hfp]
  have heq : c.val + W * r.val + (dr * W + dc) = c.val + dc + W * (r.val + dr) := by ring
  rw [heq]
  exact Nat.mod_eq_of_lt (by omega)

/-- Exact algebraic 2D convolution identity: evaluating `conv2DPlainPoly` on the row-major packing
of `img` recovers `conv2DZeroPad K img` across both packed CRT rows simultaneously. -/
theorem batchEquiv_conv2DPlainPoly {m t H W kH kW : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hHW : H * W = 2 ^ m / 2)
    (K : Fin 2 → Fin kH → Fin kW → ZMod t) (img : Fin 2 → Fin H → Fin W → ZMod t)
    (row : Fin 2) (r : Fin H) (c : Fin W) :
    batchEquiv hm ζ hprim
      (conv2DPlainPoly H W
        (fun dr dc => castPoly (q := t) (conv2DMask hm ζ hprim hHW K dr dc))
        ((batchEquiv hm ζ hprim).symm (pack2D hHW img)))
      row (Fin.cast hHW (finProdFinEquiv (r, c))) =
      conv2DZeroPad K img row r c := by
  simp only [conv2DPlainPoly, conv2DZeroPad, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun dr _ => Finset.sum_congr rfl fun dc _ => ?_
  by_cases hact : dr.val < H ∧ dc.val < W
  · rw [ite_eq_left hact, map_mul, Pi.mul_apply, Pi.mul_apply,
      conv2DMask, castPoly_centerLiftPoly, RingEquiv.apply_symm_apply,
      conv2DMaskSlots_apply, batchEquiv_galois_five_pow, RingEquiv.apply_symm_apply]
    by_cases h : r.val + dr.val < H ∧ c.val + dc.val < W
    · rw [dite_eq_left h, ite_eq_left h,
        rotCol_finProd hHW r c dr.val dc.val h.1 h.2, pack2D_apply]
    · rw [dite_eq_right h, ite_eq_right h, zero_mul]
  · rw [ite_eq_right hact, map_zero, Pi.zero_apply, Pi.zero_apply]
    have hnot : ¬ (r.val + dr.val < H ∧ c.val + dc.val < W) := fun ⟨h1, h2⟩ =>
      hact ⟨by omega, by omega⟩
    rw [dite_eq_right hnot]

/-! ### 2. Homomorphic Depth-0 Packed 2D Convolution -/

/-- Number of active offsets `(dr, dc) : Fin kH × Fin kW` with `dr < H ∧ dc < W`. -/
@[expose] def slotConv2DActiveCount (H W kH kW : ℕ) : ℕ := min kH H * min kW W

/-- Closed-form worst-case `ℕ` key-switching noise multiplier for `slotConv2D` (zero when
`slotConv2DActiveCount H W kH kW ≤ 1`). -/
@[expose] def slotConv2DNoise (d b ℓ B_ksk B_mask H W kH kW : ℕ) : ℕ :=
  (slotConv2DActiveCount H W kH kW - 1) * (d * B_mask * (ℓ * d * (2 ^ b - 1) * B_ksk))

/-- Depth-0 homomorphic 2D zero-padded cross-correlation on packed ciphertexts using `RLWE.rotStep`
(skipping key-switching at shift `0`), `Ciphertext.mulConst`, and materializing every active
summand. -/
@[expose] def slotConv2D {m q kH kW : ℕ} (b ℓ H W : ℕ)
    (rotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  (List.finRange kH).foldr
    (fun dr accR =>
      materializeCiphertext
        ((List.finRange kW).foldr
          (fun dc accC =>
            if dr.val < H ∧ dc.val < W then
              let p : Negacyclic (ZMod q) (2 ^ m) := castPoly (mask dr dc)
              let c := rotStep b ℓ (dr.val * W + dc.val) (rotKeys dr dc) ct
              materializeCiphertext (materializeCiphertext (Ciphertext.mulConst p c) + accC)
            else accC)
          0 + accR))
    0

private theorem phase_foldr_ite_ct {α : Type*} {d q : ℕ} (s : Negacyclic (ZMod q) d)
    (xs : List α) (P : α → Prop) [DecidablePred P] (f : α → Ciphertext d q) :
    (xs.foldr (fun a acc => if P a then materializeCiphertext (f a + acc) else acc) 0).phase s =
      (xs.map fun a => if P a then (f a).phase s else 0).sum := by
  induction xs with
  | nil => simp [Ciphertext.phase]
  | cons a xs ih =>
    by_cases h : P a
    · rw [List.foldr_cons, ite_eq_left h, materializeCiphertext_eq, Ciphertext.phase_add, ih,
        List.map_cons, List.sum_cons, ite_eq_left h]
    · simp only [List.foldr_cons, h, ↓reduceIte, ih, List.map_cons, List.sum_cons, zero_add]

private theorem foldr_ite_ct_eq_zero {α : Type*} {d q : ℕ} (xs : List α) (P : α → Prop)
    [DecidablePred P] (f : α → Ciphertext d q) (h : ∀ a ∈ xs, ¬ P a) :
    xs.foldr (fun a acc => if P a then materializeCiphertext (f a + acc) else acc) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldr_cons, h a (by simp), ↓reduceIte]
    exact ih fun b hb => h b (by simp [hb])

private theorem sum_active_const (H W kH kW c : ℕ) :
    (∑ dr : Fin kH, ∑ dc : Fin kW, if dr.val < H ∧ dc.val < W then c else 0) =
      slotConv2DActiveCount H W kH kW * c := by
  have hrow (dr : Fin kH) : (∑ dc : Fin kW, if dr.val < H ∧ dc.val < W then c else 0) =
      if dr.val < H then min kW W * c else 0 := by
    by_cases hdr : dr.val < H
    · simp only [hdr, true_and, ↓reduceIte, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul, Fin.card_filter_val_lt]
    · simp [hdr]
  simp only [hrow, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    smul_eq_mul, Fin.card_filter_val_lt]
  unfold slotConv2DActiveCount
  ring

private theorem sum_active_nz_const (H W kH kW c : ℕ) :
    (∑ dr : Fin kH, ∑ dc : Fin kW,
      if dr.val < H ∧ dc.val < W then if dr.val * W + dc.val = 0 then 0 else c else 0) =
      (slotConv2DActiveCount H W kH kW - 1) * c := by
  by_cases h0 : slotConv2DActiveCount H W kH kW = 0
  · exact (Finset.sum_eq_zero fun (_ : Fin kH) _ => Finset.sum_eq_zero fun (_ : Fin kW) _ =>
      ite_eq_right fun ⟨h1, h2⟩ => Nat.mul_ne_zero (by omega) (by omega) h0).trans (by simp [h0])
  simp only [slotConv2DActiveCount, Nat.mul_eq_zero, not_or] at h0
  rw [Nat.sub_mul, one_mul, ← sum_active_const]
  apply Nat.eq_sub_of_add_eq
  refine (congrArg (_ + ·) (show c = ∑ dr : Fin kH, ∑ dc : Fin kW,
      if dr = ⟨0, by omega⟩ then if dc = ⟨0, by omega⟩ then c else 0 else 0 by simp)).trans
    (Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun dr _ =>
      Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun dc _ => ?_)))
  by_cases hdr : dr.val = 0 <;> by_cases hdc : dc.val = 0 <;>
    simp [Fin.ext_iff, hdr, hdc, show 0 < H by omega, show 0 < W by omega, show W ≠ 0 by omega]

private theorem active_count_gt_one {H W kH kW : ℕ} (dr : Fin kH) (dc : Fin kW)
    (h1 : dr.val < H) (h2 : dc.val < W) (hnz : dr.val * W + dc.val ≠ 0) :
    1 < slotConv2DActiveCount H W kH kW := by
  have hH : 1 ≤ min kH H := by omega
  have hW : 1 ≤ min kW W := by omega
  unfold slotConv2DActiveCount
  by_cases hdr : dr.val = 0
  · rw [hdr, zero_mul, zero_add] at hnz
    nlinarith [show 2 ≤ min kW W by omega]
  · nlinarith [show 2 ≤ min kH H by omega]

/-- Unified `η`-scaled phase and worst-case `ℓ_∞` noise bound for `slotConv2D`: quantifies `hksk`,
`he_ksk`, and `hmask` directly over active nonzero shifts, guards `hq_pos` and `hq` by
`1 < slotConv2DActiveCount H W kH kW →`, and guards `hph` by
`slotConv2DActiveCount H W kH kW ≠ 0 →`. -/
theorem slotConv2D_phase_and_noise_le {m q b ℓ η B_ksk B_mask H W kH kW : ℕ}
    (hq_pos : 1 < slotConv2DActiveCount H W kH kW → 0 < q)
    (hq : 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ)
    (e_ksk : Fin kH → Fin kW → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) s)
        (rotKeys dr dc) (fun k => (η : ℤ) • e_ksk dr dc k))
    (he_ksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ k l, |(e_ksk dr dc k).coeffs l| ≤ B_ksk)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (ct : Ciphertext (2 ^ m) q) (w : Negacyclic ℤ (2 ^ m))
    (hph : slotConv2DActiveCount H W kH kW ≠ 0 → ct.phase s = castPoly w) :
    ∃ e_ks : Negacyclic ℤ (2 ^ m),
      (slotConv2D b ℓ H W rotKeys mask ct).phase s =
        castPoly (conv2DPlainPoly H W mask w + (η : ℤ) • e_ks) ∧
      ∀ i : Fin (2 ^ m), |e_ks.coeffs i| ≤ slotConv2DNoise (2 ^ m) b ℓ B_ksk B_mask H W kH kW := by
  set c_term := 2 ^ m * B_mask * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)
  have hterm : ∀ (dr : Fin kH) (dc : Fin kW), ∃ e : Negacyclic ℤ (2 ^ m),
      (if dr.val < H ∧ dc.val < W then
        (materializeCiphertext (Ciphertext.mulConst (castPoly (mask dr dc))
          (rotStep b ℓ (dr.val * W + dc.val) (rotKeys dr dc) ct))).phase s
      else 0) =
        castPoly ((if dr.val < H ∧ dc.val < W then
            mask dr dc * galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) w
          else 0) + (η : ℤ) • e) ∧
      ∀ i : Fin (2 ^ m), |e.coeffs i| ≤
        ((if dr.val < H ∧ dc.val < W then
            if dr.val * W + dc.val = 0 then 0 else c_term else 0 : ℕ) : ℤ) := fun dr dc => by
    by_cases hact : dr.val < H ∧ dc.val < W
    · have hne0 : slotConv2DActiveCount H W kH kW ≠ 0 := by
        unfold slotConv2DActiveCount
        exact Nat.mul_ne_zero (by omega) (by omega)
      obtain ⟨er, hpr, her⟩ := rotStep_phase_and_noise_le (η := η) (B_ksk := B_ksk)
        (dr.val * W + dc.val)
        (fun hnz => hq_pos (active_count_gt_one dr dc hact.1 hact.2 hnz))
        (fun hnz => hq (active_count_gt_one dr dc hact.1 hact.2 hnz))
        s (rotKeys dr dc) ct w (hph hne0) fun hnz =>
          ⟨e_ksk dr dc, hksk dr dc hact hnz, he_ksk dr dc hact hnz⟩
      refine ⟨mask dr dc * er, ?_, fun i => ?_⟩
      · simp only [hact, and_self, ↓reduceIte, materializeCiphertext_eq,
          Ciphertext.phase_mulConst, hpr, ← map_mul, mul_add, mul_smul_comm]
      · by_cases hnz : dr.val * W + dc.val = 0
        · have her0 : er = 0 := Negacyclic.ext (funext fun l => by
            rw [Negacyclic.coeffs_zero, Pi.zero_apply]
            simpa only [hnz, ↓reduceIte, Nat.cast_zero, abs_nonpos_iff] using her l)
          simp [hact, hnz, her0]
        · simp only [hact, hnz, ↓reduceIte]
          exact Negacyclic.abs_mul_coeffs_le (hmask dr dc hact hnz)
            (fun l => by simpa only [hnz, ↓reduceIte] using her l) i
    · exact ⟨0, by simp [hact], fun _ => by simp [hact]⟩
  choose e he_ph he_bd using hterm
  refine ⟨∑ dr : Fin kH, ∑ dc : Fin kW, e dr dc, ?_, fun i => ?_⟩
  · have hsum_list {n : ℕ} (g : Fin n → Negacyclic (ZMod q) (2 ^ m)) :
        ((List.finRange n).map g).sum = ∑ i : Fin n, g i := (Fin.sum_univ_def g).symm
    have houter := phase_foldr_ite_ct s (List.finRange kH) (fun _ => True)
      (fun dr => (List.finRange kW).foldr (fun dc accC => if dr.val < H ∧ dc.val < W then
        materializeCiphertext (materializeCiphertext (Ciphertext.mulConst
          (castPoly (mask dr dc)) (rotStep b ℓ (dr.val * W + dc.val) (rotKeys dr dc) ct)) + accC)
        else accC) 0)
    simp only [↓reduceIte] at houter
    simp only [slotConv2D, conv2DPlainPoly, houter, phase_foldr_ite_ct, hsum_list,
      he_ph, map_add, map_sum, Finset.smul_sum, Finset.sum_add_distrib]
  · rw [slotConv2DNoise, ← sum_active_nz_const H W kH kW c_term, Nat.cast_sum]
    exact Negacyclic.abs_sum_coeffs_le Finset.univ (fun dr => ∑ dc : Fin kW, e dr dc) i fun dr _ =>
      by simpa only [Nat.cast_sum] using
        Negacyclic.abs_sum_coeffs_le Finset.univ (fun dc => e dr dc) i fun dc _ => he_bd dr dc i

private theorem abs_conv2DPlainPoly_le {m kH kW B_mask B_w : ℕ} (H W : ℕ)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ i, |(mask dr dc).coeffs i| ≤ B_mask)
    (w : Negacyclic ℤ (2 ^ m)) (hw : ∀ i, |w.coeffs i| ≤ B_w) (i : Fin (2 ^ m)) :
    |(conv2DPlainPoly H W mask w).coeffs i| ≤
      (slotConv2DActiveCount H W kH kW * (2 ^ m * B_mask * B_w) : ℕ) := by
  rw [conv2DPlainPoly, ← sum_active_const, Nat.cast_sum]
  refine Negacyclic.abs_sum_coeffs_le Finset.univ _ i fun dr _ => ?_
  rw [Nat.cast_sum]
  refine Negacyclic.abs_sum_coeffs_le Finset.univ _ i fun dc _ => ?_
  by_cases hact : dr.val < H ∧ dc.val < W
  · simp only [hact, and_self, ↓reduceIte]
    have hcop : Nat.Coprime (5 ^ (dr.val * W + dc.val)) (2 ^ m) :=
      (Nat.coprime_two_right.mpr (Odd.pow odd_five)).pow_right m
    exact Negacyclic.abs_mul_coeffs_le (hmask dr dc hact)
      (fun k => abs_galoisAutomorph_le (Odd.pow odd_five) hcop hw k) i
  · simp [hact]

private theorem slotConv2D_eq_zero_of_active_zero {m q b ℓ H W kH kW : ℕ}
    (rotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) q)
    (hact0 : slotConv2DActiveCount H W kH kW = 0) :
    slotConv2D b ℓ H W rotKeys mask ct = 0 := by
  have hnot (dr : Fin kH) (dc : Fin kW) : ¬ (dr.val < H ∧ dc.val < W) := fun ⟨h1, h2⟩ =>
    Nat.mul_ne_zero (by omega) (by omega) hact0
  have hinner (dr : Fin kH) : (List.finRange kW).foldr
      (fun dc accC =>
        if dr.val < H ∧ dc.val < W then
          let p : Negacyclic (ZMod q) (2 ^ m) := castPoly (mask dr dc)
          let c := rotStep b ℓ (dr.val * W + dc.val) (rotKeys dr dc) ct
          materializeCiphertext (materializeCiphertext (Ciphertext.mulConst p c) + accC)
        else accC) 0 = 0 :=
    foldr_ite_ct_eq_zero _ _ _ fun dc _ => hnot dr dc
  unfold slotConv2D
  simp only [hinner]
  induction List.finRange kH with
  | nil => rfl
  | cons dr xs ih =>
    rw [List.foldr_cons, materializeCiphertext_eq, ih]
    exact Ciphertext.ext (add_zero 0) (add_zero 0)

private theorem conv2DZeroPad_eq_zero_of_active_zero {R : Type*} [Semiring R] {H W kH kW : ℕ}
    (K : Fin 2 → Fin kH → Fin kW → R) (img : Fin 2 → Fin H → Fin W → R)
    (hact0 : slotConv2DActiveCount H W kH kW = 0) (row : Fin 2) (r : Fin H) (c : Fin W) :
    conv2DZeroPad K img row r c = 0 :=
  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    dite_eq_right fun ⟨h1, h2⟩ => Nat.mul_ne_zero (by omega) (by omega) hact0

/-! ### 3. Exact Packed BFV and BGV Decryption Correctness -/

/-- Exact packed BFV decryption correctness for `slotConv2D` across both CRT rows: evaluates
`conv2DZeroPad K img` with `η = 1` rotation keys, zero relinearization, and sharp guards. -/
theorem bfv_batchEquiv_decrypt_slotConv2D {m t q b ℓ B_ksk B_v H W kH kW : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hHW : H * W = 2 ^ m / 2)
    (hq_decomp : 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ)
    (e_ksk : Fin kH → Fin kW → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) s)
        (rotKeys dr dc) (e_ksk dr dc))
    (he_ksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ k l, |(e_ksk dr dc k).coeffs l| ≤ B_ksk)
    (K : Fin 2 → Fin kH → Fin kW → ZMod t) (img : Fin 2 → Fin H → Fin W → ZMod t)
    (ct : Ciphertext (2 ^ m) q) (v_in : Negacyclic ℤ (2 ^ m))
    (hph : slotConv2DActiveCount H W kH kW ≠ 0 →
      ct.phase s = castPoly ((BFV.delta q t : ℤ) •
        BFV.plainLift ((batchEquiv hm ζ hprim).symm (pack2D hHW img)) + v_in))
    (hv : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v)
    (hdec : slotConv2DActiveCount H W kH kW ≠ 0 →
      let c_act := slotConv2DActiveCount H W kH kW
      let B_m := c_act * (2 ^ m * (t / 2) * (t - 1))
      let B_noise := c_act * (2 ^ m * (t / 2) * B_v) +
        slotConv2DNoise (2 ^ m) b ℓ B_ksk (t / 2) H W kH kW
      2 * (t * B_noise + (q % t) * B_m) < q)
    (row : Fin 2) (r : Fin H) (c : Fin W) :
    batchEquiv hm ζ hprim
      (BFV.decrypt t s (slotConv2D b ℓ H W rotKeys (conv2DMask hm ζ hprim hHW K) ct))
      row (Fin.cast hHW (finProdFinEquiv (r, c))) =
      conv2DZeroPad K img row r c := by
  by_cases hact0 : slotConv2DActiveCount H W kH kW = 0
  · rw [slotConv2D_eq_zero_of_active_zero (b := b) rotKeys _ ct hact0,
      conv2DZeroPad_eq_zero_of_active_zero K img hact0,
      show BFV.decrypt t s 0 = 0 by
        ext i
        simp [BFV.decrypt, Ciphertext.phase, ZMod.modulusSwitch],
      map_zero, Pi.zero_apply, Pi.zero_apply]
  have hd := hdec hact0
  have hmask : ∀ dr dc, dr.val < H ∧ dc.val < W →
      ∀ l, |(conv2DMask hm ζ hprim hHW K dr dc).coeffs l| ≤ t / 2 :=
    fun _ _ _ l => abs_centerLiftPoly_le _ l
  obtain ⟨e_ks, hph_out, he_out⟩ := slotConv2D_phase_and_noise_le (η := 1)
    (fun _ => by omega) hq_decomp s rotKeys e_ksk
    (fun dr dc h1 h2 => by simpa only [Nat.cast_one, one_zsmul] using hksk dr dc h1 h2)
    he_ksk (conv2DMask hm ζ hprim hHW K) (fun dr dc h1 _ => hmask dr dc h1) ct
    ((BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm (pack2D hHW img)) + v_in)
    hph
  set mOut := conv2DPlainPoly H W (conv2DMask hm ζ hprim hHW K)
    (BFV.plainLift ((batchEquiv hm ζ hprim).symm (pack2D hHW img)))
  have hph' : (slotConv2D b ℓ H W rotKeys (conv2DMask hm ζ hprim hHW K) ct).phase s =
      castPoly ((BFV.delta q t : ℤ) • mOut +
        (conv2DPlainPoly H W (conv2DMask hm ζ hprim hHW K) v_in + e_ks)) := by
    rw [hph_out, conv2DPlainPoly_add, conv2DPlainPoly_zsmul, Nat.cast_one, one_zsmul, add_assoc]
  have hm_bd : ∀ i, |mOut.coeffs i| ≤
      (slotConv2DActiveCount H W kH kW * (2 ^ m * (t / 2) * (t - 1)) : ℕ) :=
    abs_conv2DPlainPoly_le H W _ hmask _ fun i => by
      have hlt : (((batchEquiv hm ζ hprim).symm (pack2D hHW img)).coeffs i).val < t :=
        ZMod.val_lt _
      rw [BFV.coeffs_plainLift, abs_of_nonneg (Int.natCast_nonneg _)]
      exact Int.ofNat_le.mpr (by omega)
  rw [BFV.decrypt_scaled s _ mOut _ e_ks hph' hm_bd
      (abs_conv2DPlainPoly_le H W _ hmask v_in (hv hact0)) he_out hd,
    show castPoly (q := t) mOut = conv2DPlainPoly H W
      (fun dr dc => castPoly (q := t) (conv2DMask hm ζ hprim hHW K dr dc))
      ((batchEquiv hm ζ hprim).symm (pack2D hHW img)) by
    dsimp only [mOut]
    rw [show castPoly (q := t) = mapPoly (Int.castRingHom (ZMod t)) from rfl,
      conv2DPlainPoly_map, ← show castPoly (q := t) = mapPoly (Int.castRingHom (ZMod t)) from rfl,
      BFV.castPoly_plainLift]]
  exact batchEquiv_conv2DPlainPoly hm ζ hprim hHW K img row r c

/-- Exact packed BGV decryption correctness for `slotConv2D` across both CRT rows: evaluates
`conv2DZeroPad K img` with `η = t` rotation keys, zero relinearization, and sharp guards. -/
theorem bgv_batchEquiv_decrypt_slotConv2D {m t q b ℓ B_ksk B_in H W kH kW : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hHW : H * W = 2 ^ m / 2)
    (hq_decomp : 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ)
    (e_ksk : Fin kH → Fin kW → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) s)
        (rotKeys dr dc) (fun k => (t : ℤ) • e_ksk dr dc k))
    (he_ksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ k l, |(e_ksk dr dc k).coeffs l| ≤ B_ksk)
    (K : Fin 2 → Fin kH → Fin kW → ZMod t) (img : Fin 2 → Fin H → Fin W → ZMod t)
    (ct : Ciphertext (2 ^ m) q) (v_in : Negacyclic ℤ (2 ^ m))
    (hph : slotConv2DActiveCount H W kH kW ≠ 0 → ct.phase s = castPoly v_in)
    (hm_in : slotConv2DActiveCount H W kH kW ≠ 0 →
      castPoly (q := t) v_in = (batchEquiv hm ζ hprim).symm (pack2D hHW img))
    (hv : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_in)
    (hdec : slotConv2DActiveCount H W kH kW ≠ 0 →
      2 * (slotConv2DActiveCount H W kH kW * (2 ^ m * (t / 2) * B_in) +
        slotConv2DNoise (2 ^ m) b ℓ B_ksk (t / 2) H W kH kW * t) < q)
    (row : Fin 2) (r : Fin H) (c : Fin W) :
    batchEquiv hm ζ hprim
      (BGV.decrypt t s (slotConv2D b ℓ H W rotKeys (conv2DMask hm ζ hprim hHW K) ct))
      row (Fin.cast hHW (finProdFinEquiv (r, c))) =
      conv2DZeroPad K img row r c := by
  by_cases hact0 : slotConv2DActiveCount H W kH kW = 0
  · rw [slotConv2D_eq_zero_of_active_zero (b := b) rotKeys _ ct hact0,
      conv2DZeroPad_eq_zero_of_active_zero K img hact0,
      show BGV.decrypt t s 0 = 0 by
        ext i
        simp [BGV.decrypt, Ciphertext.phase, coeffs_mapPoly, coeffs_centerLiftPoly],
      map_zero, Pi.zero_apply, Pi.zero_apply]
  have hd := hdec hact0
  have hmask : ∀ dr dc, dr.val < H ∧ dc.val < W →
      ∀ l, |(conv2DMask hm ζ hprim hHW K dr dc).coeffs l| ≤ t / 2 :=
    fun _ _ _ l => abs_centerLiftPoly_le _ l
  obtain ⟨e_ks, hph_out, he_out⟩ := slotConv2D_phase_and_noise_le (η := t)
    (fun _ => by omega) hq_decomp s rotKeys e_ksk hksk he_ksk
    (conv2DMask hm ζ hprim hHW K) (fun dr dc h1 _ => hmask dr dc h1) ct v_in hph
  rw [BGV.decrypt_scaled s _ _ e_ks hph_out
      (abs_conv2DPlainPoly_le H W _ hmask v_in (hv hact0)) he_out hd,
    show castPoly (q := t) (conv2DPlainPoly H W (conv2DMask hm ζ hprim hHW K) v_in) =
      conv2DPlainPoly H W (fun dr dc => castPoly (q := t) (conv2DMask hm ζ hprim hHW K dr dc))
        ((batchEquiv hm ζ hprim).symm (pack2D hHW img)) by
      simpa only [Int.coe_castRingHom, hm_in hact0] using
        conv2DPlainPoly_map (Int.castRingHom (ZMod t)) H W (conv2DMask hm ζ hprim hHW K) v_in]
  exact batchEquiv_conv2DPlainPoly hm ζ hprim hHW K img row r c

/-! ### 4. Concrete Non-Degenerate and Boundary Witnesses -/

private def witImg : Fin 2 → Fin 2 → Fin 2 → ZMod 17
  | 0, 0, 0 => 1 | 0, 0, 1 => 2 | 0, 1, 0 => 3 | 0, 1, 1 => 4
  | 1, 0, 0 => 2 | 1, 0, 1 => 0 | 1, 1, 0 => 1 | 1, 1, 1 => 5

private def witKernel : Fin 2 → Fin 2 → Fin 2 → ZMod 17
  | 0, 0, 0 => 1 | 0, 0, 1 => 3 | 0, 1, 0 => 2 | 0, 1, 1 => 1
  | 1, 0, 0 => 2 | 1, 0, 1 => 1 | 1, 1, 0 => 0 | 1, 1, 1 => 3

private def witExp : Fin 2 → Fin 2 → Fin 2 → ZMod 17
  | 0, 0, 0 => 0 | 0, 0, 1 => 10 | 0, 1, 0 => 15 | 0, 1, 1 => 4
  | 1, 0, 0 => 2 | 1, 0, 1 => 0 | 1, 1, 0 => 7 | 1, 1, 1 => 10

-- W1: Non-degenerate `2 × 2` zero-padded 2D cross-correlation on BOTH CRT rows simultaneously
-- (`m = 3`, `d = 8`, `h = 4 = 2 × 2`, `kH = 2, kW = 2`, prime `t = 17`, `ζ = 3`, `q = 2 ^ 25`,
-- `b = 1, ℓ = 25`, nonzero input error `1`, nonzero rotation-key error `1`), certifying all 8
-- slots (`[[0, 10], [15, 4]]` and `[[2, 0], [7, 10]]`) for BOTH BFV and BGV.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
    let s : Negacyclic (ZMod (2 ^ 25)) (2 ^ 3) := Negacyclic.ofCoeffs ![0, 1, 0, 0, 0, 0, 0, 0]
    let a : Negacyclic (ZMod (2 ^ 25)) (2 ^ 3) := Negacyclic.ofCoeffs ![3, 5, 7, 11, 2, 1, 4, 6]
    let rotKeysBfv (dr dc : Fin 2) :=
      kskEncrypt (d := 2 ^ 3) (q := 2 ^ 25) (ℓ := 25) 1 s
        (galoisAutomorph (5 ^ (dr.val * 2 + dc.val)) (Odd.pow odd_five) s)
        (fun _ => Negacyclic.ofCoeffs ![1, 2, 3, 4, 5, 6, 7, 8]) (fun _ => 1)
    let rotKeysBgv (dr dc : Fin 2) :=
      kskEncrypt (d := 2 ^ 3) (q := 2 ^ 25) (ℓ := 25) 1 s
        (galoisAutomorph (5 ^ (dr.val * 2 + dc.val)) (Odd.pow odd_five) s)
        (fun _ => Negacyclic.ofCoeffs ![1, 2, 3, 4, 5, 6, 7, 8])
        (fun _ => (17 : ℤ) • (1 : Negacyclic ℤ (2 ^ 3)))
    let hHW : 2 * 2 = 2 ^ 3 / 2 := by decide
    let mPt := (batchEquiv (m := 3) (by decide) (3 : ZMod 17) hprim).symm (pack2D hHW witImg)
    let mask := conv2DMask (m := 3) (by decide) (3 : ZMod 17) hprim hHW witKernel
    let outBfv := batchEquiv (m := 3) (by decide) (3 : ZMod 17) hprim
      (BFV.decrypt 17 s (slotConv2D 1 25 2 2 rotKeysBfv mask (BFV.encrypt 17 s a 1 mPt)))
    let outBgv := batchEquiv (m := 3) (by decide) (3 : ZMod 17) hprim
      (BGV.decrypt 17 s (slotConv2D 1 25 2 2 rotKeysBgv mask (BGV.encrypt 17 s a 1 mPt)))
    (∀ row r c, outBfv row (Fin.cast hHW (finProdFinEquiv (r, c))) = witExp row r c) ∧
    (∀ row r c, outBgv row (Fin.cast hHW (finProdFinEquiv (r, c))) = witExp row r c) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hdecBfv : 2 * (17 * (slotConv2DActiveCount 2 2 2 2 * (2 ^ 3 * (17 / 2) * 1) +
        slotConv2DNoise (2 ^ 3) 1 25 1 (17 / 2) 2 2 2 2) +
      (2 ^ 25 % 17) * (slotConv2DActiveCount 2 2 2 2 * (2 ^ 3 * (17 / 2) * (17 - 1)))) <
      2 ^ 25 := by decide
  have hdecBgv : 2 * (slotConv2DActiveCount 2 2 2 2 * (2 ^ 3 * (17 / 2) * (17 / 2 + 17 * 1)) +
      slotConv2DNoise (2 ^ 3) 1 25 1 (17 / 2) 2 2 2 2 * 17) < 2 ^ 25 := by decide
  intro hprim s a rotKeysBfv rotKeysBgv hHW mPt mask outBfv outBgv
  have hbfv row r c := bfv_batchEquiv_decrypt_slotConv2D (m := 3) (t := 17) (q := 2 ^ 25)
    (b := 1) (ℓ := 25) (B_ksk := 1) (B_v := 1) (H := 2) (W := 2) (kH := 2) (kW := 2)
    (by decide) 3 hprim hHW (fun _ => by norm_num) s rotKeysBfv
    (fun _ _ _ => 1) (fun _ _ _ _ => isKSK_kskEncrypt 1 _ _ _ _)
    (fun _ _ _ _ _ i => Negacyclic.abs_one_coeffs_le i) witKernel witImg
    (BFV.encrypt 17 s a 1 mPt) 1 (fun _ => BFV.phase_encrypt 17 s a 1 mPt)
    (fun _ => Negacyclic.abs_one_coeffs_le) (fun _ => hdecBfv) row r c
  have hbgv row r c := bgv_batchEquiv_decrypt_slotConv2D (m := 3) (t := 17) (q := 2 ^ 25)
    (b := 1) (ℓ := 25) (B_ksk := 1) (B_in := 17 / 2 + 17 * 1)
    (H := 2) (W := 2) (kH := 2) (kW := 2)
    (by decide) 3 hprim hHW (fun _ => by norm_num) s rotKeysBgv
    (fun _ _ _ => 1) (fun _ _ _ _ => isKSK_kskEncrypt 1 _ _ _ _)
    (fun _ _ _ _ _ i => Negacyclic.abs_one_coeffs_le i) witKernel witImg
    (BGV.encrypt 17 s a 1 mPt) _ (fun _ => BGV.phase_encrypt 17 s a 1 mPt)
    (fun _ => by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (fun _ => BGV.abs_encrypt_phase_le _ Negacyclic.abs_one_coeffs_le) (fun _ => hdecBgv) row r c
  refine ⟨fun row r c => ?_, fun row r c => ?_⟩
  · dsimp only [outBfv, mask]
    rw [hbfv row r c]
    fin_cases row <;> fin_cases r <;> fin_cases c <;> decide
  · dsimp only [outBgv, mask]
    rw [hbgv row r c]
    fin_cases row <;> fin_cases r <;> fin_cases c <;> decide

-- W2: Boundary witnesses — `1 × 1` kernel (`shift = 0` only, universal `rotKeys` with zero
-- key-switching) and `kH = 0, q = 0` empty kernel (universal `v_in`, `ct0`, `s0`, `rotK0`, `K0`,
-- `img` exercising the guarded `hv` premises directly).
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
    ∀ (rotK1 : Fin 1 → Fin 1 → KeySwitchKey (2 ^ 3) 4099 0)
      (rotK0 : Fin 0 → Fin 2 → KeySwitchKey (2 ^ 3) 0 0)
      (ct0 : Ciphertext (2 ^ 3) 0) (s0 : Negacyclic (ZMod 0) (2 ^ 3))
      (_ : Negacyclic ℤ (2 ^ 3))
      (K1 : Fin 2 → Fin 1 → Fin 1 → ZMod 17)
      (K0 : Fin 2 → Fin 0 → Fin 2 → ZMod 17)
      (img : Fin 2 → Fin 2 → Fin 2 → ZMod 17)
      (s : Negacyclic (ZMod 4099) (2 ^ 3)) (a : Negacyclic (ZMod 4099) (2 ^ 3)),
      let hHW : 2 * 2 = 2 ^ 3 / 2 := by decide
      let mPt := (batchEquiv (m := 3) (by decide) (3 : ZMod 17) hprim).symm (pack2D hHW witImg)
      let mask1 := conv2DMask (m := 3) (by decide) (3 : ZMod 17) hprim hHW K1
      let mask0 := conv2DMask (m := 3) (by decide) (3 : ZMod 17) hprim hHW K0
      batchEquiv (m := 3) (by decide) (3 : ZMod 17) hprim
        (BGV.decrypt 17 s (slotConv2D 0 0 2 2 rotK1 mask1 (BGV.encrypt 17 s a 1 mPt)))
        0 (Fin.cast hHW (finProdFinEquiv (1, 1))) = conv2DZeroPad K1 witImg 0 1 1 ∧
      (∀ row r c, batchEquiv (m := 3) (by decide) (3 : ZMod 17) hprim
        (BGV.decrypt 17 s0 (slotConv2D 0 0 2 2 rotK0 mask0 ct0))
        row (Fin.cast hHW (finProdFinEquiv (r, c))) = conv2DZeroPad K0 img row r c) ∧
      (∀ row r c, batchEquiv (m := 3) (by decide) (3 : ZMod 17) hprim
        (BFV.decrypt 17 s0 (slotConv2D 0 0 2 2 rotK0 mask0 ct0))
        row (Fin.cast hHW (finProdFinEquiv (r, c))) = conv2DZeroPad K0 img row r c) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro hprim rotK1 rotK0 ct0 s0 v_in K1 K0 img s a hHW mPt mask1 mask0
  refine ⟨?_, ?_, ?_⟩
  · exact bgv_batchEquiv_decrypt_slotConv2D (m := 3) (t := 17) (q := 4099)
      (b := 0) (ℓ := 0) (B_ksk := 0) (B_in := 17 / 2 + 17 * 1)
      (H := 2) (W := 2) (kH := 1) (kW := 1)
      (by decide) 3 hprim hHW (fun h => by simp [slotConv2DActiveCount] at h) s rotK1
      (fun _ _ => Fin.elim0) (fun dr dc _ hnz => by omega) (fun dr dc _ hnz => by omega)
      K1 witImg (BGV.encrypt 17 s a 1 mPt) _
      (fun _ => BGV.phase_encrypt 17 s a 1 mPt)
      (fun _ => by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
      (fun _ => BGV.abs_encrypt_phase_le _ Negacyclic.abs_one_coeffs_le) (fun _ => by decide) 0 1 1
  · exact fun row r c => bgv_batchEquiv_decrypt_slotConv2D (m := 3) (t := 17) (q := 0)
      (b := 0) (ℓ := 0) (B_ksk := 0) (B_in := 0) (H := 2) (W := 2) (kH := 0) (kW := 2)
      (by decide) 3 hprim hHW (fun h => by simp [slotConv2DActiveCount] at h) s0 rotK0
      (fun dr => dr.elim0) (fun dr => dr.elim0) (fun dr => dr.elim0) K0 img ct0 v_in
      (fun h => absurd (by simp [slotConv2DActiveCount]) h)
      (fun h => absurd (by simp [slotConv2DActiveCount]) h)
      (fun h => absurd (by simp [slotConv2DActiveCount]) h)
      (fun h => absurd (by simp [slotConv2DActiveCount]) h) row r c
  · exact fun row r c => bfv_batchEquiv_decrypt_slotConv2D (m := 3) (t := 17) (q := 0)
      (b := 0) (ℓ := 0) (B_ksk := 0) (B_v := 0) (H := 2) (W := 2) (kH := 0) (kW := 2)
      (by decide) 3 hprim hHW (fun h => by simp [slotConv2DActiveCount] at h) s0 rotK0
      (fun dr => dr.elim0) (fun dr => dr.elim0) (fun dr => dr.elim0) K0 img ct0 v_in
      (fun h => absurd (by simp [slotConv2DActiveCount]) h)
      (fun h => absurd (by simp [slotConv2DActiveCount]) h)
      (fun h => absurd (by simp [slotConv2DActiveCount]) h) row r c

end Cslib.Crypto.RLWE.SlotBatching
