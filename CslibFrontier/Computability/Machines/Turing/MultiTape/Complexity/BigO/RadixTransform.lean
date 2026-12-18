/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.DenseRect
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.ZipSum
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Composable `linearPolyBox` combinators and streaming cyclic-radix transforms

Provides reusable `Turing.MultiTapeTM.ComputableInOWithOutput` building blocks parameterized by the
`linearPolyBox` time/space envelope from `BigO.RadixSort`:
* Composable wrappers for `List.range`, `streamMapWith`, `streamFlatMapWith`, `streamFilterWith`,
  `streamSum`, iterated `flatMap` (`computableInO_iterFlatMap_box`), `listMap_getD`, `listZipWith`,
  parameterized `zipWith`, `gatherByKey`, and `streamFold` (`computableInO_streamFold_box`,
  `computableInO_streamFold_emit_box`), plus polynomial width-collapse
  (`BigOLe.linearPolyBox_of_pow_width`) and binary-size scaling (`BigOLe.size_of_le_mul_two_pow`).
* Streaming `L`-pass cyclic-radix transform (`computableInO_radixTransform_box`) realizing
  `Schonhage.DenseRect.radixTransform` in `O((bOut ^ L * T + 1) * poly(W))` native multi-tape TM
  time and space.
* Streaming fixed-chunk integer summation (`computableInO_chunkSum_box`) realizing
  `DenseRect.radixLinearPass (DFn x) (fun _ => 1)` in a single linear pass.

## Main results

* `Turing.MultiTapeTM.computableInO_radixTransform_box`: `linearPolyBox` native `MultiTapeTM`
  realization of `DenseRect.radixTransform`.
* `Turing.MultiTapeTM.computableInO_chunkSum_box`: `linearPolyBox` native `MultiTapeTM`
  realization of fixed-chunk summation `DenseRect.radixLinearPass (DFn x) (fun _ => 1)`.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect
open ComputableInPolyTime

/-! ### 1. Bit-size, list, and finite-table helpers -/

private theorem int_abs_le_two_pow_size (z : ℤ) : |z| ≤ (2 : ℤ) ^ z.natAbs.size := by
  have h : (z.natAbs : ℤ) < (2 : ℤ) ^ z.natAbs.size := by exact_mod_cast Nat.lt_size_self z.natAbs
  exact (Int.natCast_natAbs z).symm ▸ h.le

private theorem abs_le_two_pow_listMax_encIntBin {xs : List ℤ} {x : ℤ} (hx : x ∈ xs) :
    |x| ≤ (2 : ℤ) ^ listMax (fun z => (encIntBin z).length) xs :=
  (int_abs_le_two_pow_size x).trans (pow_le_pow_right₀ (by decide)
    ((Nat.le_succ _).trans ((length_encIntBin x).symm.le.trans
      (le_listMax (f := fun z => (encIntBin z).length) hx))))

private theorem int_size_of_abs_le_mul_two_pow {z : ℤ} {c b : ℕ} (h : |z| ≤ (c : ℤ) * 2 ^ b) :
    z.natAbs.size ≤ c.size + b := by
  have hnat : z.natAbs ≤ c * 2 ^ b := by
    have h' : (z.natAbs : ℤ) ≤ ((c * 2 ^ b : ℕ) : ℤ) := by
      simpa only [Int.natCast_natAbs, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
    exact_mod_cast h'
  refine Nat.size_le.mpr (lt_of_le_of_lt hnat ?_)
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self c) (Nat.two_pow_pos b)

/-- Uniform encoded-element length bound for a batch `List.getD` gather. -/
theorem mem_map_getD_len_le {ι β : Type} (encB : β ↪ List Bool) (dflt : β)
    {tabFn : ι → List β} {qFn : ι → List ℕ} {W : ι → ℕ}
    (htab : ∃ c, ∀ x, ∀ y ∈ tabFn x, (encB y).length ≤ c * (W x + 1)) :
    ∃ c, ∀ x, ∀ y ∈ (qFn x).map (fun i => (tabFn x).getD i dflt),
      (encB y).length ≤ c * (W x + 1) := by
  obtain ⟨cT, hcT⟩ := htab
  refine ⟨max cT (encB dflt).length, fun x y hy => ?_⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  rcases List.getD_mem_or (tabFn x) i dflt with hmem | hdef
  · exact (hcT x _ hmem).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · rw [hdef]
    exact (le_max_right cT _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

/-- Uniform encoded-pair length bound for `List.zipWith Prod.mk`. -/
theorem mem_zipWith_mk_len_le {ι α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    {L1 : ι → List α} {L2 : ι → List β} {W : ι → ℕ}
    (h1 : ∃ c, ∀ x, ∀ a ∈ L1 x, (encA a).length ≤ c * (W x + 1))
    (h2 : ∃ c, ∀ x, ∀ b ∈ L2 x, (encB b).length ≤ c * (W x + 1)) :
    ∃ c, ∀ x, ∀ p ∈ List.zipWith Prod.mk (L1 x) (L2 x),
      (encProd encA encB p).length ≤ c * (W x + 1) := by
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  refine ⟨2 * c1 + c2 + 1, fun x ⟨a, b⟩ hmem => ?_⟩
  obtain ⟨a', ha, b', hb, heq⟩ := List.exists_of_mem_zipWith hmem
  cases heq
  have ha' := hc1 x a ha
  have hb' := hc2 x b hb
  rw [length_encProd]
  nlinarith

/-- Any periodic integer table `f s = f (s % b)` with `0 < b` is polynomial-time computable. -/
theorem polyTime_mod_table {b : ℕ} (hb : 0 < b) (f : ℕ → ℤ)
    (hmod : ∀ s, f s = f (s % b)) : ComputableInPolyTime f encNat encIntBin := by
  let encFinB : Fin b ↪ List Bool :=
    ⟨fun i => encNat i.val, fun _ _ h => Fin.ext (encNat.injective h)⟩
  have hrem : ComputableInPolyTime (fun s : ℕ => (⟨s % b, Nat.mod_lt s hb⟩ : Fin b))
      encNat encFinB :=
    (binary_mod' (id' (encIn := encNat)) (const b)).of_enc_eq fun _ => rfl
  exact ((of_finite (encIn := encFinB) (encOut := encIntBin) fun i : Fin b => f i.val).comp hrem
    ).of_enc_eq fun s => congrArg encIntBin (hmod s)

/-! ### 2. Composable `linearPolyBox` combinators -/

/-- If `M ≼ N` and `N.size ≼ W`, then `M.size ≼ W`. -/
theorem BigOLe.size_of_le_bound {ι : Type*} {M N W : ι → ℕ}
    (hM : M ≼ N) (hNsz : (fun x => (N x).size) ≼ W) :
    (fun x => (M x).size) ≼ W := by
  obtain ⟨c1, hc1⟩ := hM
  obtain ⟨c2, hc2⟩ := hNsz
  refine ⟨c1.size + c2 + 3, fun x => ?_⟩
  have h1s : (1 : ℕ).size = 1 := by decide
  have h1 : (M x).size ≤ c1.size + (N x).size + 2 :=
    (Nat.size_le_size (hc1 x)).trans ((Nat.size_mul_le _ _).trans
      (by have := Nat.size_add_le (N x) 1; omega))
  have := hc2 x
  nlinarith

/-- If `M x ≤ B x * 2 ^ k x` with `(B x).size ≼ W` and `k ≼ W`, then `(M x).size ≼ W`. -/
theorem BigOLe.size_of_le_mul_two_pow {ι : Type*} {M B k W : ι → ℕ}
    (hM : ∀ x, M x ≤ B x * 2 ^ k x) (hB : (fun x => (B x).size) ≼ W) (hk : k ≼ W) :
    (fun x => (M x).size) ≼ W :=
  (BigOLe.of_le fun x => Nat.size_le.2 <| (hM x).trans_lt <| by
    rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (Nat.two_pow_pos _)).trans
    (hB.add hk)

/-- Collapse a `linearPolyBox` whose width satisfies `W₁ ≼ (W₂ + 1) ^ k` into
`linearPolyBox E₂ N₂ W₂ D` for any `k * d ≤ D`. -/
theorem BigOLe.linearPolyBox_of_pow_width {ι : Type*} {E₁ E₂ N₁ N₂ W₁ W₂ : ι → ℕ}
    {k d D : ℕ}
    (hE : E₁ ≼ fun x => linearPolyBox (E₂ x) (N₂ x) (W₂ x) D)
    (hN : N₁ ≼ N₂) (hW : W₁ ≼ fun x => (W₂ x + 1) ^ k) (hd : k * d ≤ D) :
    (fun x => linearPolyBox (E₁ x) (N₁ x) (W₁ x) d) ≼
      fun x => linearPolyBox (E₂ x) (N₂ x) (W₂ x) D := by
  obtain ⟨cN, hcN⟩ := hN
  obtain ⟨cW, hcW⟩ := hW
  refine hE.add ⟨(cN + 1) * (2 * cW + 1) ^ d, fun x => ?_⟩
  have h1 : 1 ≤ (W₂ x + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hw : W₁ x + 1 ≤ (2 * cW + 1) * (W₂ x + 1) ^ k := by have := hcW x; nlinarith
  have hwp : (W₁ x + 1) ^ d ≤ (2 * cW + 1) ^ d * (W₂ x + 1) ^ D :=
    ((Nat.pow_le_pow_left hw d).trans_eq (by rw [Nat.mul_pow, ← pow_mul])).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hd))
  have hn : N₁ x + 1 ≤ (cN + 1) * (N₂ x + 1) := by have := hcN x; nlinarith
  calc (N₁ x + 1) * (W₁ x + 1) ^ d
      ≤ ((cN + 1) * (N₂ x + 1)) * ((2 * cW + 1) ^ d * (W₂ x + 1) ^ D) := Nat.mul_le_mul hn hwp
    _ = (cN + 1) * (2 * cW + 1) ^ d * ((N₂ x + 1) * (W₂ x + 1) ^ D) := by ring
    _ ≤ (cN + 1) * (2 * cW + 1) ^ d * (linearPolyBox (E₂ x) (N₂ x) (W₂ x) D + 1) :=
        Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans (Nat.le_succ _))

/-- Post-compose a `linearPolyBox` certificate with a `ComputableInPolyTime` function on a
width-bounded intermediate output. -/
theorem computableInO_comp_polyTime_box {ι α γ : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encOut : γ ↪ List Bool}
    {ET ES N W : ι → ℕ} {d₁ : ℕ} {g : ι → α} {h : α → γ}
    (hg : ComputableInOWithOutput g encIn encA
      (fun q => linearPolyBox (ET q) (N q) (W q) d₁)
      (fun q => linearPolyBox (ES q) (N q) (W q) d₁))
    (hh : ComputableInPolyTime h encA encOut)
    (hbound : (fun q => (encA (g q)).length) ≼ W) :
    ∃ d, ComputableInOWithOutput (fun q => h (g q)) encIn encOut
      (fun q => linearPolyBox (ET q) (N q) (W q) d)
      (fun q => linearPolyBox (ES q) (N q) (W q) d) := by
  obtain ⟨d₂, hh'⟩ := hh.exists_computableInO_pow
  exact ⟨_, computableInO_comp_polyBox hg hh' (hbound.add (BigOLe.const 1 W))⟩

private theorem BigOLe.log2_linear_of_size {ι : Type*} {N W M : ι → ℕ}
    (hM : M ≼ N) (hNsz : (fun x => (N x).size) ≼ W) :
    (fun x => Nat.log2 (M x + 1)) ≼ W :=
  (BigOLe.of_le fun x => Nat.log2_le_size (M x + 1)).trans
    (BigOLe.size_of_le_bound (hM.add (BigOLe.const 1 N)) hNsz)

/-- Any constant function fits in any `linearPolyBox` envelope. -/
theorem computableInO_const_box {ι α : Type} {encIn : ι ↪ List Bool} {encA : α ↪ List Bool}
    {N W : ι → ℕ} (d : ℕ) (a : α) :
    ComputableInOWithOutput (fun _ : ι => a) encIn encA
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d) :=
  (ComputableInOWithOutput.constZero a).weaken BigOLe.linearPolyBox_base
    (BigOLe.of_le fun _ => Nat.zero_le _)

/-- Lift `List.range` into a `linearPolyBox` `MultiTapeTM` certificate. -/
theorem computableInO_listRange_box {ι : Type} {encIn : ι ↪ List Bool}
    {E N W : ι → ℕ} {dN : ℕ} {nFn : ι → ℕ}
    (hn : ComputableInOWithOutput nFn encIn encNat
      (fun x => linearPolyBox (E x) (N x) (W x) dN)
      (fun x => linearPolyBox (E x) (N x) (W x) dN))
    (hn_len : nFn ≼ N) (hn_sz : (fun x => (encNat (nFn x)).length) ≼ W) :
    ∃ d, ComputableInOWithOutput (fun x => List.range (nFn x)) encIn (encList encNat)
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨dr, hr⟩ := computableInO_listRange
  let D := max dN dr
  have hstep : (fun x => linearPolyBox (E x) (N x) (W x) dN +
      (nFn x + 1) * ((encNat (nFn x)).length + 1) ^ dr) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (le_max_left _ _)).add
      (BigOLe.mul_pow_linearPolyBox (hn_len.add (BigOLe.const 1 N))
        (hn_sz.add (BigOLe.const 1 W)) (le_max_right _ _))
  exact ⟨D, (hr.comp hn).weaken hstep hstep⟩

private theorem streamWith_box_cost {ι σ α : Type}
    {encS : σ ↪ List Bool} {encA : α ↪ List Bool} {E N W : ι → ℕ} {dP dL dm : ℕ}
    {pFn : ι → σ} {LFn : ι → List α}
    (hP_sz : (fun x => (encS (pFn x)).length) ≼ W)
    (hL_len : (fun x => (LFn x).length) ≼ N)
    (hL_mem : ∃ c, ∀ x, ∀ a ∈ LFn x, (encA a).length ≤ c * (W x + 1)) :
    (fun x => linearPolyBox (E x) (N x) (W x) (max dP dL) +
      ((encProd encS (encList encA) (pFn x, LFn x)).length +
        ((LFn x).length + 1) *
          ((encS (pFn x)).length + listMax (fun a => (encA a).length) (LFn x) + 1) ^ dm)) ≼
      fun x => linearPolyBox (E x) (N x) (W x) (max (max (max dP dL) dm) 1) := by
  obtain ⟨c, hc⟩ := hL_mem
  let D := max (max (max dP dL) dm) 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hpair : (fun x => (encProd encS (encList encA) (pFn x, LFn x)).length) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    (BigOLe.of_le fun x => by enc_len).trans
      (((BigOLe.width_linearPolyBox hP_sz hD1).const_mul 2).add
        ((BigOLe.encList_linearPolyBox encA hL_len ⟨c, hc⟩ hD1).add (BigOLe.const 1 _)))
  exact (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)).add
    (hpair.add (BigOLe.mul_pow_linearPolyBox (hL_len.add (BigOLe.const 1 N))
      ((hP_sz.add (BigOLe.listMax_of_mem_le hc)).add (BigOLe.const 1 W)) (by omega)))

/-- Lift `computableInO_streamMapWith` into a `linearPolyBox` `MultiTapeTM` certificate. -/
theorem computableInO_streamMapWith_box {ι σ α β : Type}
    {encIn : ι ↪ List Bool} {encS : σ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {E N W : ι → ℕ} {dP dL : ℕ} {pFn : ι → σ} {LFn : ι → List α} {f : σ × α → β}
    (hP : ComputableInOWithOutput pFn encIn encS
      (fun x => linearPolyBox (E x) (N x) (W x) dP)
      (fun x => linearPolyBox (E x) (N x) (W x) dP))
    (hL : ComputableInOWithOutput LFn encIn (encList encA)
      (fun x => linearPolyBox (E x) (N x) (W x) dL)
      (fun x => linearPolyBox (E x) (N x) (W x) dL))
    (hf : ComputableInPolyTime f (encProd encS encA) encB)
    (hP_sz : (fun x => (encS (pFn x)).length) ≼ W)
    (hL_len : (fun x => (LFn x).length) ≼ N)
    (hL_mem : ∃ c, ∀ x, ∀ a ∈ LFn x, (encA a).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput (fun x => (LFn x).map fun a => f (pFn x, a)) encIn (encList encB)
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨dm, hm⟩ := computableInO_streamMapWith f hf
  have hstep := streamWith_box_cost (E := E) (dP := dP) (dL := dL) (dm := dm) hP_sz hL_len hL_mem
  exact ⟨_, (hm.comp (computableInO_prod_box hP hL)).weaken hstep hstep⟩

/-- Lift `computableInO_streamFlatMapWith` into a `linearPolyBox` `MultiTapeTM` certificate. -/
theorem computableInO_streamFlatMapWith_box {ι σ α β : Type}
    {encIn : ι ↪ List Bool} {encS : σ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {E N W : ι → ℕ} {dP dL : ℕ} {pFn : ι → σ} {LFn : ι → List α} {f : σ × α → List β}
    (hP : ComputableInOWithOutput pFn encIn encS
      (fun x => linearPolyBox (E x) (N x) (W x) dP)
      (fun x => linearPolyBox (E x) (N x) (W x) dP))
    (hL : ComputableInOWithOutput LFn encIn (encList encA)
      (fun x => linearPolyBox (E x) (N x) (W x) dL)
      (fun x => linearPolyBox (E x) (N x) (W x) dL))
    (hf : ComputableInPolyTime f (encProd encS encA) (encList encB))
    (hP_sz : (fun x => (encS (pFn x)).length) ≼ W)
    (hL_len : (fun x => (LFn x).length) ≼ N)
    (hL_mem : ∃ c, ∀ x, ∀ a ∈ LFn x, (encA a).length ≤ c * (W x + 1)) :
    ∃ d,
      ComputableInOWithOutput (fun x => (LFn x).flatMap fun a => f (pFn x, a)) encIn (encList encB)
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨dm, hm⟩ := computableInO_streamFlatMapWith f hf
  have hstep := streamWith_box_cost (E := E) (dP := dP) (dL := dL) (dm := dm) hP_sz hL_len hL_mem
  exact ⟨_, (hm.comp (computableInO_prod_box hP hL)).weaken hstep hstep⟩

/-- Lift `ComputableInOWithOutput.streamFilterWith` into a `linearPolyBox` `MultiTapeTM`
certificate. -/
theorem computableInO_streamFilterWith_box {ι σ α : Type}
    {encIn : ι ↪ List Bool} {encS : σ ↪ List Bool} {encA : α ↪ List Bool}
    {E N W : ι → ℕ} {dP dL : ℕ} {pFn : ι → σ} {LFn : ι → List α} {p : σ × α → Bool}
    (hP : ComputableInOWithOutput pFn encIn encS
      (fun x => linearPolyBox (E x) (N x) (W x) dP)
      (fun x => linearPolyBox (E x) (N x) (W x) dP))
    (hL : ComputableInOWithOutput LFn encIn (encList encA)
      (fun x => linearPolyBox (E x) (N x) (W x) dL)
      (fun x => linearPolyBox (E x) (N x) (W x) dL))
    (hp : ComputableInPolyTime p (encProd encS encA) encBool)
    (hP_sz : (fun x => (encS (pFn x)).length) ≼ W)
    (hL_len : (fun x => (LFn x).length) ≼ N)
    (hL_mem : ∃ c, ∀ x, ∀ a ∈ LFn x, (encA a).length ≤ c * (W x + 1)) :
    ∃ d,
      ComputableInOWithOutput (fun x => (LFn x).filter fun a => p (pFn x, a)) encIn (encList encA)
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨dm, hm⟩ := ComputableInOWithOutput.streamFilterWith hp
  have hstep := streamWith_box_cost (E := E) (dP := dP) (dL := dL) (dm := dm) hP_sz hL_len hL_mem
  have hle (x : ι) : (encList encA (LFn x)).length ≤
      (encProd encS (encList encA) (pFn x, LFn x)).length := by enc_len
  refine ⟨_, (hm.comp (computableInO_prod_box hP hL)).weaken
    ((BigOLe.of_le fun x => Nat.add_le_add_left (Nat.add_le_add_right (hle x) _) _).trans hstep)
    ((BigOLe.of_le fun x => Nat.add_le_add_left (Nat.add_le_add (hle x)
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) _).trans hstep)⟩

/-- Lift `ComputableInOWithOutput.streamSum` into a `linearPolyBox` `MultiTapeTM` certificate. -/
theorem computableInO_streamSum_box {ι : Type}
    {encIn : ι ↪ List Bool} {E N W : ι → ℕ} {dL : ℕ} {LFn : ι → List ℕ}
    (hL : ComputableInOWithOutput LFn encIn (encList encNat)
      (fun x => linearPolyBox (E x) (N x) (W x) dL)
      (fun x => linearPolyBox (E x) (N x) (W x) dL))
    (hL_len : (fun x => (LFn x).length) ≼ N)
    (hL_sz : (fun x => (LFn x).length.size) ≼ W)
    (hL_mem : ∃ c, ∀ x, ∀ a ∈ LFn x, (encNat a).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput (fun x => (LFn x).sum) encIn encNat
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨ds, hsum⟩ := ComputableInOWithOutput.streamSum
  obtain ⟨c, hc⟩ := hL_mem
  let D := max (max dL ds) 1
  have hW : (fun x => (LFn x).length.size + listMax (fun a => (encNat a).length) (LFn x) + 1) ≼ W :=
    (hL_sz.add (BigOLe.listMax_of_mem_le hc)).add (BigOLe.const 1 W)
  have hT : (fun x => linearPolyBox (E x) (N x) (W x) dL +
      ((encList encNat (LFn x)).length +
        ((LFn x).length + 1) *
          ((LFn x).length.size + listMax (fun a => (encNat a).length) (LFn x) + 1) ^ ds)) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)).add
      ((BigOLe.encList_linearPolyBox encNat hL_len ⟨c, hc⟩ (by omega)).add
        (BigOLe.mul_pow_linearPolyBox (hL_len.add (BigOLe.const 1 N)) hW (by omega)))
  exact ⟨D, (hsum.comp hL).weaken hT
    ((BigOLe.of_le fun x => Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _) _).trans hT)⟩

/-- Iterate a polynomial-time `List.flatMap` pass `cnt x` times inside a `linearPolyBox` envelope
when `cnt ≼ W` and every intermediate list has length `O(N + 1)` and elements of encoded length
`O(W + 1)`. -/
theorem computableInO_iterFlatMap_box {ι α : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool}
    {E N W : ι → ℕ} {dC dI : ℕ}
    {cnt : ι → ℕ} {init : ι → List α} {step : α → List α}
    (hcnt : ComputableInOWithOutput cnt encIn encNat
      (fun x => linearPolyBox (E x) (N x) (W x) dC)
      (fun x => linearPolyBox (E x) (N x) (W x) dC))
    (hinit : ComputableInOWithOutput init encIn (encList encA)
      (fun x => linearPolyBox (E x) (N x) (W x) dI)
      (fun x => linearPolyBox (E x) (N x) (W x) dI))
    (hstep : ComputableInPolyTime step encA (encList encA))
    (hcnt_le : cnt ≼ W)
    (hinv : ∃ c, ∀ x k, k ≤ cnt x →
      ((fun L : List α => L.flatMap step)^[k] (init x)).length ≤ c * (N x + 1) ∧
      ∀ a ∈ (fun L : List α => L.flatMap step)^[k] (init x), (encA a).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput (fun x => (fun L : List α => L.flatMap step)^[cnt x] (init x))
      encIn (encList encA)
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨dp, hpass_raw⟩ := computableInO_streamFlatMapWith (encP := encUnit) (encA := encA)
    (encB := encA) (fun q : Unit × α => step q.2) (hstep.comp (ComputableInPolyTime.snd _ _))
  have hpass :
    ComputableInOWithOutput (fun L : List α => L.flatMap step) (encList encA) (encList encA)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun a => (encA a).length) L + 1) ^ dp)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun a => (encA a).length) L + 1) ^ dp) :=
    ((hpass_raw.comp (computableInO_pair_const_id ())).of_enc_eq fun _ => rfl).weaken
      ⟨4, fun L => by dsimp only [encStateStream]; rw [length_encProd, encUnit_apply]; simp; omega⟩
      ⟨4, fun L => by dsimp only [encStateStream]; rw [length_encProd, encUnit_apply]; simp; omega⟩
  obtain ⟨c, hinv⟩ := hinv
  let N' (x : ι) := c * (N x + 1)
  let B (x : ι) := c * (W x + 1)
  let Bnd (x : ι) := N' x * (2 * B x + 1)
  let R (x : ι) := Bnd x + (N' x + 1) * (B x + 1) ^ dp
  have hR (x : ι) (k : ℕ) (hk : k ≤ cnt x) :
      (encList encA ((fun L => L.flatMap step)^[k] (init x))).length +
        (((fun L => L.flatMap step)^[k] (init x)).length + 1) *
          (listMax (fun a => (encA a).length) ((fun L => L.flatMap step)^[k] (init x)) + 1) ^ dp ≤
        R x := by
    obtain ⟨hl, hm⟩ := hinv x k hk
    exact Nat.add_le_add (length_encList_le_mul encA hl hm)
      (Nat.mul_le_mul (Nat.add_le_add_right hl 1)
        (Nat.pow_le_pow_left (Nat.add_le_add_right (listMax_le hm) 1) dp))
  have hit := ComputableInOWithOutput.iterate hcnt hinit hpass hR hR fun x k hk =>
    length_encList_le_mul encA (hinv x k hk).1 (hinv x k hk).2
  let D := max (max dC dI) (max (dp + 1) 3)
  have hcnt1 : (fun x => cnt x + 1) ≼ W := hcnt_le.add (BigOLe.const 1 W)
  have hN1 : (fun x => N' x + 1) ≼ N := ⟨c + 1, fun x => by dsimp only [N']; nlinarith⟩
  have hB1 : (fun x => B x + 1) ≼ W := ⟨c + 1, fun x => by dsimp only [B]; nlinarith⟩
  have h2B1 : (fun x => 2 * B x + 1) ≼ W := ⟨2 * c + 1, fun x => by dsimp only [B]; nlinarith⟩
  have hEncCnt : (fun x => (encNat (cnt x)).length + 1) ≼ W :=
    ((BigOLe.of_le fun x => length_encNat_le_self (cnt x)).trans hcnt_le).add (BigOLe.const 1 W)
  have hmul_pow (m v : ι → ℕ) {p : ℕ} (hm : m ≼ N) (hv : v ≼ W) (hp : p + 1 ≤ D) :
      (fun x => (cnt x + 1) * (m x * v x ^ p)) ≼ fun x => linearPolyBox (E x) (N x) (W x) D := by
    have hle : (fun x => (cnt x + 1) * (m x * v x ^ p)) ≼
        fun x => m x * ((cnt x + 1) + v x) ^ (p + 1) :=
      BigOLe.of_le fun x => by
        rw [pow_succ', ← Nat.mul_assoc, Nat.mul_comm (cnt x + 1), Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_add_right _ _)
          (Nat.pow_le_pow_left (Nat.le_add_left _ _) p))
    exact hle.trans (BigOLe.mul_pow_linearPolyBox hm (hcnt1.add hv) hp)
  have hBase (d : ℕ) (hd : d ≤ D) :
      (fun x => linearPolyBox (E x) (N x) (W x) d) ≼
        fun x => linearPolyBox (E x) (N x) (W x) D :=
    BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl hd
  have hT_loop : (fun x => (cnt x + 1) *
      (R x + Bnd x + ((encNat (cnt x)).length + 1) ^ 2)) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D := by
    have h1 := hmul_pow N' (fun x => 2 * B x + 1) (p := 1) ⟨c, fun _ => le_rfl⟩ h2B1 (by omega)
    have h2 := hmul_pow (fun x => N' x + 1) (fun x => B x + 1) (p := dp) hN1 hB1 (by omega)
    have h3 := hmul_pow (fun _ => 1) (fun x => (encNat (cnt x)).length + 1) (p := 2)
      (BigOLe.const 1 N) hEncCnt (by omega)
    simp only [pow_one, Nat.one_mul] at h1 h3
    exact (BigOLe.of_le fun x => by
      dsimp only [R, Bnd]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]).trans
      (((h1.add h2).add h1).add h3)
  have hS_loop : (fun x => R x + Bnd x + (encNat (cnt x)).length) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    (((BigOLe.mul_linearPolyBox ⟨c, fun _ => le_rfl⟩ h2B1 (by omega)).add
      (BigOLe.mul_pow_linearPolyBox hN1 hB1 (by omega))).add
      (BigOLe.mul_linearPolyBox ⟨c, fun _ => le_rfl⟩ h2B1 (by omega))).add
      (BigOLe.width_linearPolyBox
        ((BigOLe.of_le fun x => length_encNat_le_self (cnt x)).trans hcnt_le) (by omega))
  exact ⟨D, hit.weaken
    (((hBase dC (by omega)).add (hBase dI (by omega))).add hT_loop)
    ((BigOLe.of_le fun x => by dsimp only [Bnd, N', B]; omega).trans
      (((hBase dC (by omega)).add (hBase dI (by omega))).add hS_loop))⟩

/-- Lift batch `List.getD` table lookup into a `linearPolyBox` `MultiTapeTM` certificate. -/
theorem computableInO_listMap_getD_box {ι β : Type}
    {encIn : ι ↪ List Bool} {encB : β ↪ List Bool}
    {N W : ι → ℕ} {dT dQ : ℕ} (dflt : β) {tabFn : ι → List β} {qFn : ι → List ℕ}
    (hT : ComputableInOWithOutput tabFn encIn (encList encB)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dT)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dT))
    (hQ : ComputableInOWithOutput qFn encIn (encList encNat)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dQ)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dQ))
    (hNsz : (fun x => (N x).size) ≼ W)
    (hT_len : (fun x => (tabFn x).length) ≼ N)
    (hT_mem : ∃ c, ∀ x, ∀ b ∈ tabFn x, (encB b).length ≤ c * (W x + 1))
    (hQ_len : (fun x => (qFn x).length) ≼ N)
    (hQ_mem : ∃ c, ∀ x, ∀ i ∈ qFn x, (encNat i).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput (fun x => (qFn x).map fun idx => (tabFn x).getD idx dflt)
      encIn (encList encB)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d) := by
  obtain ⟨dg, hg⟩ := computableInO_listMap_getD encB
  obtain ⟨cT, hcT⟩ := hT_mem
  obtain ⟨cQ, hcQ⟩ := hQ_mem
  have hd0 := computableInO_const_box (encIn := encIn) (encA := encB) (N := N) (W := W) 0 dflt
  let D := max (max (max (max 0 dT) dQ) dg) 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hlen : (fun x => (tabFn x).length + (qFn x).length) ≼ N := hT_len.add hQ_len
  have hpair : (fun x => (encProd (encProd encB (encList encB)) (encList encNat)
      ((dflt, tabFn x), qFn x)).length) ≼
      fun x => linearPolyBox (encIn x).length (N x) (W x) D :=
    (BigOLe.of_le fun x => by enc_len).trans
      (((BigOLe.const (4 * (encB dflt).length + 3) _).add
        ((BigOLe.encList_linearPolyBox encB hT_len ⟨cT, hcT⟩ hD1).const_mul 2)).add
        (BigOLe.encList_linearPolyBox encNat hQ_len ⟨cQ, hcQ⟩ hD1))
  have hW : (fun x => Nat.log2 ((tabFn x).length + (qFn x).length + 1) + (encB dflt).length +
      listMax (fun b => (encB b).length) (tabFn x) +
      listMax (fun i => (encNat i).length) (qFn x) + 1) ≼ W :=
    ((((BigOLe.log2_linear_of_size hlen hNsz).add (BigOLe.const (encB dflt).length W)).add
      (BigOLe.listMax_of_mem_le hcT)).add (BigOLe.listMax_of_mem_le hcQ)).add (BigOLe.const 1 W)
  have hstep : (fun x => linearPolyBox (encIn x).length (N x) (W x) (max (max 0 dT) dQ) +
      ((encProd (encProd encB (encList encB)) (encList encNat) ((dflt, tabFn x), qFn x)).length +
        ((tabFn x).length + (qFn x).length + 1) *
          (Nat.log2 ((tabFn x).length + (qFn x).length + 1) + (encB dflt).length +
            listMax (fun b => (encB b).length) (tabFn x) +
            listMax (fun i => (encNat i).length) (qFn x) + 1) ^ dg)) ≼
      fun x => linearPolyBox (encIn x).length (N x) (W x) D :=
    (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)).add
      (hpair.add (BigOLe.mul_pow_linearPolyBox (hlen.add (BigOLe.const 1 N)) hW (by omega)))
  exact ⟨D, (hg.comp (computableInO_prod_box (computableInO_prod_box hd0 hT) hQ)).weaken
    hstep hstep⟩

/-- Lift pointwise `List.zipWith` into a `linearPolyBox` `MultiTapeTM` certificate. -/
theorem computableInO_listZipWith_box {ι α β γ : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {E N W : ι → ℕ} {d1 d2 : ℕ} {L1 : ι → List α} {L2 : ι → List β} {f : α × β → γ}
    (h1 : ComputableInOWithOutput L1 encIn (encList encA)
      (fun x => linearPolyBox (E x) (N x) (W x) d1)
      (fun x => linearPolyBox (E x) (N x) (W x) d1))
    (h2 : ComputableInOWithOutput L2 encIn (encList encB)
      (fun x => linearPolyBox (E x) (N x) (W x) d2)
      (fun x => linearPolyBox (E x) (N x) (W x) d2))
    (hf : ComputableInPolyTime f (encProd encA encB) encC)
    (hNsz : (fun x => (N x).size) ≼ W)
    (h1_len : (fun x => (L1 x).length) ≼ N)
    (h1_mem : ∃ c, ∀ x, ∀ a ∈ L1 x, (encA a).length ≤ c * (W x + 1))
    (h2_len : (fun x => (L2 x).length) ≼ N)
    (h2_mem : ∃ c, ∀ x, ∀ b ∈ L2 x, (encB b).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput (fun x => List.zipWith (Function.curry f) (L1 x) (L2 x))
      encIn (encList encC)
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨dz, hz⟩ := computableInO_listZipWith f hf
  obtain ⟨c1, hc1⟩ := h1_mem
  obtain ⟨c2, hc2⟩ := h2_mem
  let D := max (max (max d1 d2) dz) 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hlen : (fun x => (L1 x).length + (L2 x).length) ≼ N := h1_len.add h2_len
  have hpair : (fun x => (encProd (encList encA) (encList encB) (L1 x, L2 x)).length) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    (BigOLe.of_le fun x => by enc_len).trans
      (((BigOLe.encList_linearPolyBox encA h1_len ⟨c1, hc1⟩ hD1).const_mul 2).add
        ((BigOLe.encList_linearPolyBox encB h2_len ⟨c2, hc2⟩ hD1).add (BigOLe.const 1 _)))
  have hW : (fun x => Nat.log2 ((L1 x).length + (L2 x).length + 1) +
      listMax (fun a => (encA a).length) (L1 x) +
      listMax (fun b => (encB b).length) (L2 x) + 1) ≼ W :=
    (((BigOLe.log2_linear_of_size hlen hNsz).add (BigOLe.listMax_of_mem_le hc1)).add
      (BigOLe.listMax_of_mem_le hc2)).add (BigOLe.const 1 W)
  have hstep : (fun x => linearPolyBox (E x) (N x) (W x) (max d1 d2) +
      ((encProd (encList encA) (encList encB) (L1 x, L2 x)).length +
        ((L1 x).length + (L2 x).length + 1) *
          (Nat.log2 ((L1 x).length + (L2 x).length + 1) +
            listMax (fun a => (encA a).length) (L1 x) +
            listMax (fun b => (encB b).length) (L2 x) + 1) ^ dz)) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)).add
      (hpair.add (BigOLe.mul_pow_linearPolyBox (hlen.add (BigOLe.const 1 N)) hW (by omega)))
  exact ⟨D, (hz.comp (computableInO_prod_box h1 h2)).weaken hstep hstep⟩

/-- Lift parameterized pointwise `List.zipWith` with a shared parameter `pFn` into a
`linearPolyBox` `MultiTapeTM` certificate. -/
theorem computableInO_zipWithPar_box {ι σ α β γ : Type}
    {encIn : ι ↪ List Bool} {encS : σ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {E N W : ι → ℕ} {dP d1 d2 : ℕ} {pFn : ι → σ}
    {L1 : ι → List α} {L2 : ι → List β} {f : σ × (α × β) → γ}
    (hP : ComputableInOWithOutput pFn encIn encS
      (fun x => linearPolyBox (E x) (N x) (W x) dP)
      (fun x => linearPolyBox (E x) (N x) (W x) dP))
    (h1 : ComputableInOWithOutput L1 encIn (encList encA)
      (fun x => linearPolyBox (E x) (N x) (W x) d1)
      (fun x => linearPolyBox (E x) (N x) (W x) d1))
    (h2 : ComputableInOWithOutput L2 encIn (encList encB)
      (fun x => linearPolyBox (E x) (N x) (W x) d2)
      (fun x => linearPolyBox (E x) (N x) (W x) d2))
    (hf : ComputableInPolyTime f (encProd encS (encProd encA encB)) encC)
    (hNsz : (fun x => (N x).size) ≼ W)
    (hP_sz : (fun x => (encS (pFn x)).length) ≼ W)
    (h1_len : (fun x => (L1 x).length) ≼ N)
    (h1_mem : ∃ c, ∀ x, ∀ a ∈ L1 x, (encA a).length ≤ c * (W x + 1))
    (h2_len : (fun x => (L2 x).length) ≼ N)
    (h2_mem : ∃ c, ∀ x, ∀ b ∈ L2 x, (encB b).length ≤ c * (W x + 1)) :
    ∃ d,
      ComputableInOWithOutput (fun x => List.zipWith (fun a b => f (pFn x, (a, b))) (L1 x) (L2 x))
      encIn (encList encC)
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨dz, hz⟩ := computableInO_listZipWith_box h1 h2 (id' (encIn := encProd encA encB))
    hNsz h1_len h1_mem h2_len h2_mem
  obtain ⟨dm, hm⟩ := computableInO_streamMapWith_box hP hz hf hP_sz
    ((BigOLe.of_le fun x => by simp only [List.length_zipWith]; exact Nat.min_le_left _ _).trans
      h1_len)
    (mem_zipWith_mk_len_le encA encB h1_mem h2_mem)
  exact ⟨dm, hm.of_enc_eq fun x => congrArg (encList encC)
    (List.ext_getElem (by simp) fun i _ _ => by simp)⟩

/-- Lift `gatherByKey` into a `linearPolyBox` `MultiTapeTM` certificate. -/
theorem computableInO_gatherByKey_box {ι α : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool}
    {N W : ι → ℕ} {db dD dQ : ℕ} (dflt : α) {bFn : ι → ℕ}
    {dFn : ι → List (ℕ × α)} {qFn : ι → List ℕ}
    (hb : ComputableInOWithOutput bFn encIn encNat
      (fun x => linearPolyBox (encIn x).length (N x) (W x) db)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) db))
    (hD : ComputableInOWithOutput dFn encIn (encList (encProd encNat encA))
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dD)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dD))
    (hQ : ComputableInOWithOutput qFn encIn (encList encNat)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dQ)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dQ))
    (hNsz : (fun x => (N x).size) ≼ W)
    (hb_le : bFn ≼ W)
    (hD_len : (fun x => (dFn x).length) ≼ N) (hQ_len : (fun x => (qFn x).length) ≼ N)
    (hMD : ∃ c, ∀ x, ∀ p ∈ dFn x,
      (encNat p.1).length ≤ c * (W x + 1) ∧ (encA p.2).length ≤ c * (W x + 1))
    (hMQ : ∃ c, ∀ x, ∀ q ∈ qFn x, (encNat q).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput (fun x => gatherByKey (bFn x) dflt (dFn x) (qFn x))
      encIn (encList encA)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d) := by
  obtain ⟨c1, hc1⟩ := hMD; obtain ⟨c2, hc2⟩ := hMQ
  let cM := max c1 c2
  obtain ⟨dg, hg⟩ := computableInO_gatherByKey dflt hb hD hQ (M := fun x => cM * (W x + 1))
    (fun x p hp => ⟨(hc1 x p hp).1.trans (Nat.mul_le_mul_right _ (le_max_left _ _)),
      (hc1 x p hp).2.trans (Nat.mul_le_mul_right _ (le_max_left _ _))⟩)
    (fun x q hq => (hc2 x q hq).trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
  let D := max (max (max db dD) dQ) (dg + 1)
  have hqsz : (fun x => (qFn x).length.size) ≼ W := BigOLe.size_of_le_bound hQ_len hNsz
  have hK : (fun x => bFn x + (qFn x).length.size + 1) ≼ W :=
    (hb_le.add hqsz).add (BigOLe.const 1 W)
  have hW : (fun x => (encNat (bFn x)).length + (qFn x).length.size + cM * (W x + 1) + 1) ≼ W :=
    ((((BigOLe.of_le fun x =>
        length_encNat_eq_size (bFn x) ▸ Nat.size_le_self (bFn x)).trans hb_le).add hqsz).add
      ⟨cM, fun _ => le_rfl⟩).add (BigOLe.const 1 W)
  have hN : (fun x => (dFn x).length + (qFn x).length + 1) ≼ N :=
    (hD_len.add hQ_len).add (BigOLe.const 1 N)
  have hbox (d : ℕ) (hd : d ≤ D) : (fun x => linearPolyBox (encIn x).length (N x) (W x) d) ≼
      fun x => linearPolyBox (encIn x).length (N x) (W x) D :=
    BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl hd
  have hmul : (fun x => (bFn x + (qFn x).length.size + 1) *
      (((dFn x).length + (qFn x).length + 1) *
        ((encNat (bFn x)).length + (qFn x).length.size + cM * (W x + 1) + 1) ^ dg + 1)) ≼
      fun x => linearPolyBox (encIn x).length (N x) (W x) D := by
    have h1 : (fun x => (bFn x + (qFn x).length.size + 1) *
        (((dFn x).length + (qFn x).length + 1) *
          ((encNat (bFn x)).length + (qFn x).length.size + cM * (W x + 1) + 1) ^ dg)) ≼
        fun x => linearPolyBox (encIn x).length (N x) (W x) D :=
      (BigOLe.of_le fun x => by
        have hp : (bFn x + (qFn x).length.size + 1) *
            ((encNat (bFn x)).length + (qFn x).length.size + cM * (W x + 1) + 1) ^ dg ≤
            ((bFn x + (qFn x).length.size + 1) +
              ((encNat (bFn x)).length + (qFn x).length.size + cM * (W x + 1) + 1)) ^
                (dg + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_left (Nat.le_add_left _ _) dg)
        calc _ = ((dFn x).length + (qFn x).length + 1) * ((bFn x + (qFn x).length.size + 1) *
              ((encNat (bFn x)).length + (qFn x).length.size + cM * (W x + 1) + 1) ^ dg) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hp).trans
        (BigOLe.mul_pow_linearPolyBox hN (hK.add hW) (by omega))
    exact (BigOLe.of_le fun x => by rw [Nat.mul_add, Nat.mul_one]).trans
      (h1.add (BigOLe.width_linearPolyBox hK (by omega)))
  refine ⟨D, hg.weaken ?_ ?_⟩
  · exact (((BigOLe.linearPolyBox_base.add (hbox db (by omega))).add
      (hbox dD (by omega))).add (hbox dQ (by omega))).add hmul
  · exact (((BigOLe.linearPolyBox_base.add (hbox db (by omega))).add
      (hbox dD (by omega))).add (hbox dQ (by omega))).add
      (BigOLe.mul_pow_linearPolyBox hN hW (by omega))

private theorem streamFold_box_of_enc {ι δ σ α γ : Type}
    {encIn : ι ↪ List Bool} {encSt : δ ↪ List Bool}
    {encS : σ ↪ List Bool} {encA : α ↪ List Bool} {encOut : γ ↪ List Bool}
    {E N W : ι → ℕ} {dI dX dsf : ℕ} {argFn : ι → δ} {initFn : ι → σ} {xsFn : ι → List α}
    {elems : δ → List α} {f : δ → γ} {Wst : δ → ℕ}
    (hf : ComputableInOWithOutput f encSt encOut
      (fun q => (encSt q).length + ((elems q).length + 1) * (Wst q + 1) ^ dsf)
      (fun q => (Wst q + 1) ^ dsf + ((elems q).length + 1) * (Wst q + 1)))
    (hinit : ComputableInOWithOutput initFn encIn encS
      (fun x => linearPolyBox (E x) (N x) (W x) dI)
      (fun x => linearPolyBox (E x) (N x) (W x) dI))
    (hxs : ComputableInOWithOutput xsFn encIn (encList encA)
      (fun x => linearPolyBox (E x) (N x) (W x) dX)
      (fun x => linearPolyBox (E x) (N x) (W x) dX))
    (harg : ∀ x, encSt (argFn x) = encStreamInput encS encA (initFn x, xsFn x))
    (helems : ∀ x, elems (argFn x) = xsFn x)
    (hinit_len : (fun x => (encS (initFn x)).length) ≼ W)
    (hxs_len : (fun x => (xsFn x).length) ≼ N)
    (hxs_mem : ∃ c, ∀ x, ∀ a ∈ xsFn x, (encA a).length ≤ c * (W x + 1))
    (hWst : (fun x => Wst (argFn x)) ≼ W) :
    ∃ d, ComputableInOWithOutput (fun x => f (argFn x)) encIn encOut
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨cX, hcX⟩ := hxs_mem
  let D := max (max dI dX) (max dsf 1)
  have hD1 : 1 ≤ D := (le_max_right dsf 1).trans (le_max_right _ _)
  have hpair := (computableInO_prod_box hinit hxs).of_enc_eq (encC := encSt) (g := argFn) harg
  have hstream_len : (fun x => (encSt (argFn x)).length) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    (BigOLe.of_le fun x => by
      rw [harg x]; exact (length_encProd encS (encList encA) (initFn x, xsFn x)).le).trans
      ((((BigOLe.width_linearPolyBox hinit_len hD1).const_mul 2).add (BigOLe.const 1 _)).add
        (BigOLe.encList_linearPolyBox encA hxs_len ⟨cX, hcX⟩ hD1))
  have hlen' : (fun x => (elems (argFn x)).length + 1) ≼ N := by
    simpa only [helems] using hxs_len.add (BigOLe.const 1 N)
  exact ⟨D, (hf.comp hpair).weaken
    ((BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)).add
      (hstream_len.add (BigOLe.mul_pow_linearPolyBox hlen' (hWst.add (BigOLe.const 1 W))
        (by omega))))
    ((BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)).add
      ((BigOLe.pow_linearPolyBox (hWst.add (BigOLe.const 1 W)) (by omega)).add
        (BigOLe.mul_linearPolyBox hlen' (hWst.add (BigOLe.const 1 W)) hD1)))⟩

/-- Lift a `ComputableInOWithOutput.streamFold` certificate into a `linearPolyBox` certificate. -/
theorem computableInO_streamFold_box {ι σ α γ : Type}
    {encIn : ι ↪ List Bool} {encS : σ ↪ List Bool} {encA : α ↪ List Bool} {encOut : γ ↪ List Bool}
    {E N W : ι → ℕ} {dI dX dsf : ℕ} {initFn : ι → σ} {xsFn : ι → List α}
    {f : σ × List α → γ} {Wst : σ × List α → ℕ}
    (hf : ComputableInOWithOutput f (encStreamInput encS encA) encOut
      (fun q => (encStreamInput encS encA q).length + (q.2.length + 1) * (Wst q + 1) ^ dsf)
      (fun q => (Wst q + 1) ^ dsf + (q.2.length + 1) * (Wst q + 1)))
    (hinit : ComputableInOWithOutput initFn encIn encS
      (fun x => linearPolyBox (E x) (N x) (W x) dI)
      (fun x => linearPolyBox (E x) (N x) (W x) dI))
    (hxs : ComputableInOWithOutput xsFn encIn (encList encA)
      (fun x => linearPolyBox (E x) (N x) (W x) dX)
      (fun x => linearPolyBox (E x) (N x) (W x) dX))
    (hinit_len : (fun x => (encS (initFn x)).length) ≼ W)
    (hxs_len : (fun x => (xsFn x).length) ≼ N)
    (hxs_mem : ∃ c, ∀ x, ∀ a ∈ xsFn x, (encA a).length ≤ c * (W x + 1))
    (hWst : (fun x => Wst (initFn x, xsFn x)) ≼ W) :
    ∃ d, ComputableInOWithOutput (fun x => f (initFn x, xsFn x)) encIn encOut
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) :=
  streamFold_box_of_enc (argFn := fun x => (initFn x, xsFn x)) (elems := Prod.snd)
    hf hinit hxs (fun _ => rfl) (fun _ => rfl) hinit_len hxs_len hxs_mem hWst

private def foldEmit {σ α β : Type*} (next : σ × α → σ) (emit : σ × α → List β) :
    σ → List α → List β
  | _, [] => []
  | s, a :: t => emit (s, a) ++ foldEmit next emit (next (s, a)) t

private theorem foldEmit_streamEmit {σ α β : Type} (encB : β ↪ List Bool)
    (next : σ × α → σ) (emit : σ × α → List β) (s : σ) (L : List α) :
    encList encB (foldEmit next emit s L) =
      streamEmit next (fun p => encList encB (emit p)) s L := by
  induction L generalizing s with
  | nil => rfl
  | cons a t ih => simp only [foldEmit, encList_append, streamEmit, ih]

/-- Direct `linearPolyBox` streaming fold-emit combinator from polynomial-time `next`/`emit`
functions and uniform state, element, and output bounds. -/
theorem computableInO_streamFold_emit_box {ι σ α β : Type}
    {encIn : ι ↪ List Bool} {encS : σ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {E N W : ι → ℕ} {dI dL : ℕ} {init : ι → σ} {elems : ι → List α}
    {next : σ × α → σ} {emit : σ × α → List β} {g : ι → List β}
    (hI : ComputableInOWithOutput init encIn encS
      (fun x => linearPolyBox (E x) (N x) (W x) dI)
      (fun x => linearPolyBox (E x) (N x) (W x) dI))
    (hL : ComputableInOWithOutput elems encIn (encList encA)
      (fun x => linearPolyBox (E x) (N x) (W x) dL)
      (fun x => linearPolyBox (E x) (N x) (W x) dL))
    (hnext : ComputableInPolyTime next (encProd encS encA) encS)
    (hemit : ComputableInPolyTime emit (encProd encS encA) (encList encB))
    (hg : ∀ x, encList encB (g x) =
      streamEmit next (fun p => encList encB (emit p)) (init x) (elems x))
    (hL_len : (fun x => (elems x).length) ≼ N)
    (hS : ∃ c, ∀ x j, j ≤ (elems x).length →
      (encS (streamState (init x) next (elems x) j)).length ≤ c * (W x + 1))
    (hA : ∃ c, ∀ x, ∀ a ∈ elems x, (encA a).length ≤ c * (W x + 1))
    (hOut_len : (fun x => (g x).length) ≼ N)
    (hOut_mem : ∃ c, ∀ x, ∀ b ∈ g x, (encB b).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput g encIn (encList encB)
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨cS, hcS⟩ := hS; obtain ⟨cA, hcA⟩ := hA; obtain ⟨cO, hcO⟩ := hOut_mem
  let lMax (q : σ × List α) : ℕ :=
    listMax (fun j => (encS (streamState q.1 next q.2 j)).length) (List.range (q.2.length + 1)) +
    listMax (fun a => (encA a).length) q.2
  obtain ⟨ds, hsf⟩ :=
    ComputableInOWithOutput.streamFold (encA := encA) (encS := encS) (encB := encB)
    (encIn := encStreamInput encS encA) Prod.fst Prod.snd (fun _ => rfl) hnext hemit
    (g := fun q : σ × List α => foldEmit next emit q.1 q.2)
    (fun q => foldEmit_streamEmit encB next emit q.1 q.2)
    (lMax := lMax) (B := fun q => (encList encB (foldEmit next emit q.1 q.2)).length) 1
    (fun q j hj => by
      have h1 := le_listMax (f := fun j => (encS (streamState q.1 next q.2 j)).length)
        (List.mem_range.mpr (Nat.lt_add_one_of_le hj))
      dsimp only [lMax]; omega)
    (fun q j hj => by
      have h1 := le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj)
      dsimp only [lMax]; omega)
    (BigOLe.refl _)
  have hg_eq (x : ι) : foldEmit next emit (init x) (elems x) = g x :=
    (encList encB).injective ((foldEmit_streamEmit encB next emit _ _).trans (hg x).symm)
  let D := max (max (max dI dL) ds) 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hlMax : (fun x => lMax (init x, elems x) + 1) ≼ W :=
    ⟨cS + cA + 1, fun x => by
      have h1 : listMax (fun j => (encS (streamState (init x) next (elems x) j)).length)
          (List.range ((elems x).length + 1)) ≤ cS * (W x + 1) :=
        listMax_le fun j hj => hcS x j (Nat.lt_succ_iff.mp (List.mem_range.mp hj))
      have h2 := listMax_le (hcA x)
      dsimp only [lMax]; nlinarith⟩
  have hI0 : (fun x => (encS (init x)).length) ≼ W :=
    ⟨cS, fun x => by simpa [streamState] using hcS x 0 (Nat.zero_le _)⟩
  have hpair : (fun x => (encStreamInput encS encA (init x, elems x)).length) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    (BigOLe.of_le fun x => by dsimp only [encStreamInput]; enc_len).trans
      (((BigOLe.width_linearPolyBox hI0 hD1).const_mul 2).add
        ((BigOLe.encList_linearPolyBox encA hL_len ⟨cA, hcA⟩ hD1).add (BigOLe.const 1 _)))
  have hout : (fun x => (encList encB (foldEmit next emit (init x) (elems x))).length) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D := by
    simp_rw [hg_eq]
    exact BigOLe.encList_linearPolyBox encB hOut_len ⟨cO, hcO⟩ hD1
  have hbox : (fun x => linearPolyBox (E x) (N x) (W x) (max dI dL)) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)
  refine ⟨D, ((hsf.comp (computableInO_prod_box hI hL)).of_enc_eq
    fun x => congrArg (encList encB) (hg_eq x).symm).weaken ?_ ?_⟩
  · exact hbox.add (hpair.add (BigOLe.mul_pow_linearPolyBox
      (hL_len.add (BigOLe.const 1 N)) hlMax (by omega)))
  · exact hbox.add ((BigOLe.pow_linearPolyBox hlMax (by omega)).add hout)

/-! ### 3. Streaming cyclic-radix transform (`DenseRect.radixTransform`) -/

private structure RadixPassState where
  rem : ℕ
  acc : ℤ

private enc_structure encRadixPassState : RadixPassState where
  rem : encNat, acc : encIntBin

private def radixPassNext (bIn : ℕ) (w : ℕ → ℤ) (q : RadixPassState × ℤ) : RadixPassState :=
  let (st, x) := q
  if st.rem + 1 = bIn then ⟨0, 0⟩ else ⟨st.rem + 1, st.acc + w st.rem * x⟩

private def radixPassEmit (bIn : ℕ) (w : ℕ → ℤ) (q : RadixPassState × ℤ) : List ℤ :=
  let (st, x) := q
  if st.rem + 1 = bIn then [st.acc + w st.rem * x] else []

private theorem radixPassLoop_eq_streamEmit (bIn : ℕ) (w : ℕ → ℤ)
    (r : ℕ) (acc : ℤ) (xs : List ℤ) :
    encList encIntBin (radixPassLoop bIn w r acc xs) =
      streamEmit (radixPassNext bIn w) (fun q => encList encIntBin (radixPassEmit bIn w q))
        ⟨r, acc⟩ xs := by
  induction xs generalizing r acc with
  | nil => rfl
  | cons x t ih =>
    rw [radixPassLoop, streamEmit]
    by_cases h : r + 1 = bIn
    · rw [ite_eq_left h, show radixPassNext bIn w _ = ⟨0, 0⟩ by simp [radixPassNext, h],
        show radixPassEmit bIn w _ = [acc + w r * x] by simp [radixPassEmit, h], ← ih,
        ← encList_append]
      rfl
    · rw [ite_eq_right h,
        show radixPassNext bIn w _ = ⟨r + 1, acc + w r * x⟩ by simp [radixPassNext, h],
        show radixPassEmit bIn w _ = [] by simp [radixPassEmit, h], ← ih, ← encList_append]
      rfl

private theorem radixPass_streamState_inv {bIn : ℕ} (hb : 0 < bIn) (w : ℕ → ℤ)
    (hw_abs : ∀ s < bIn, |w s| ≤ 1) (xs : List ℤ) :
    ∀ j ≤ xs.length,
      let st := streamState ⟨0, 0⟩ (radixPassNext bIn w) xs j
      st.rem < bIn ∧ |st.acc| ≤ (st.rem : ℤ) * 2 ^ listMax (fun z => (encIntBin z).length) xs := by
  intro j hj
  induction j with
  | zero => simp [hb]
  | succ j ih =>
    obtain ⟨hr, hacc_le⟩ := ih (by omega)
    rw [streamState_succ (hj := hj)]
    set st := streamState ⟨0, 0⟩ (radixPassNext bIn w) xs j
    have hmul : |w st.rem * xs[j]| ≤ (2 : ℤ) ^ listMax (fun z => (encIntBin z).length) xs :=
      (abs_mul _ _).le.trans ((mul_le_mul (hw_abs st.rem hr)
        (abs_le_two_pow_listMax_encIntBin (List.getElem_mem hj)) (abs_nonneg _)
        zero_le_one).trans (by simp))
    dsimp only [radixPassNext]
    split_ifs
    · simp [hb]
    · exact ⟨by dsimp only; omega, (abs_add_le _ _).trans ((add_le_add hacc_le hmul).trans_eq
        (by push_cast; ring))⟩

private theorem computableInO_radixLinearPass {bIn : ℕ} (hb : 0 < bIn) (w : ℕ → ℤ)
    (hw_poly : ComputableInPolyTime w encNat encIntBin) (hw_abs : ∀ s < bIn, |w s| ≤ 1) :
    ∃ d, ComputableInOWithOutput (radixLinearPass bIn w) (encList encIntBin) (encList encIntBin)
      (fun xs => (encList encIntBin xs).length +
        (xs.length + 1) * (listMax (fun z => (encIntBin z).length) xs + 1) ^ d)
      (fun xs => (encList encIntBin xs).length +
        (xs.length + 1) * (listMax (fun z => (encIntBin z).length) xs + 1) ^ d) := by
  have hnext : ComputableInPolyTime (radixPassNext bIn w) (encProd encRadixPassState encIntBin)
      encRadixPassState := by polytime [radixPassNext]
  have hemit : ComputableInPolyTime (radixPassEmit bIn w)
      (encProd encRadixPassState encIntBin) (encList encIntBin) := by polytime [radixPassEmit]
  let W (xs : List ℤ) := listMax (fun z => (encIntBin z).length) xs
  obtain ⟨d, hsf⟩ :=
    ComputableInOWithOutput.streamFold_const (encA := encIntBin) (encS := encRadixPassState)
    (encB := encIntBin) ⟨0, 0⟩ hnext hemit (g := radixLinearPass bIn w)
    (radixPassLoop_eq_streamEmit bIn w 0 0) (lMax := W)
    (B := fun xs => (xs.length + 1) * (W xs + 1)) (3 * bIn.size + 4)
    (fun xs j hj => by
      obtain ⟨hr, ha⟩ := radixPass_streamState_inv hb w hw_abs xs j hj
      have hr' : (streamState ⟨0, 0⟩ (radixPassNext bIn w) xs j).rem.size ≤ bIn.size :=
        Nat.size_le_size hr.le
      have ha' : (streamState ⟨0, 0⟩ (radixPassNext bIn w) xs j).acc.natAbs.size ≤
          bIn.size + W xs :=
        int_size_of_abs_le_mul_two_pow
          (ha.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) (by positivity)))
      have hlen_st : (encRadixPassState (streamState ⟨0, 0⟩ (radixPassNext bIn w) xs j)).length ≤
          3 * bIn.size + W xs + 2 := by
        enc_len [encRadixPassState_apply, encRadixPassStateFields, length_encNat_eq_size,
          length_encIntBin]
      nlinarith)
    (fun xs j hj => by
      have := le_listMax (f := fun z => (encIntBin z).length) (List.getElem_mem hj)
      dsimp only [W]; nlinarith)
    ⟨2 * bIn.size + 5, fun xs => by
      have hmem : ∀ z ∈ radixLinearPass bIn w xs, (encIntBin z).length ≤ bIn.size + W xs + 1 :=
        fun z hz => by
          have ha := abs_mem_radixLinearPass_le hw_abs (A := (2 : ℤ) ^ W xs)
            (fun _ hx => abs_le_two_pow_listMax_encIntBin hx) hz
          exact (length_encIntBin z).le.trans
            (Nat.add_le_add_right (int_size_of_abs_le_mul_two_pow ha) 1)
      have hl := length_encList_le_mul encIntBin (length_radixLinearPass_le bIn w xs) hmem
      have hw : 2 * (bIn.size + W xs + 1) + 1 ≤ (2 * bIn.size + 5) * (W xs + 1) := by nlinarith
      exact hl.trans ((Nat.mul_le_mul_left _ hw).trans (by
        rw [← mul_assoc, mul_comm xs.length, mul_assoc]
        exact Nat.mul_le_mul_left _ (by nlinarith)))⟩
  refine ⟨max d 1, hsf.weaken
    (BigOLe.of_le fun xs => linearPolyBox_mono le_rfl le_rfl le_rfl (le_max_left d 1))
    (((BigOLe.linearPolyBox_base (N := List.length) (W := W) (d := max d 1)).add
      (BigOLe.pow_linearPolyBox ⟨1, fun _ => by omega⟩ (le_max_left d 1))).add
      (BigOLe.mul_linearPolyBox ⟨1, fun _ => by dsimp only; omega⟩
        ⟨1, fun _ => by dsimp only; omega⟩ (le_max_right d 1)))⟩

private theorem computableInO_radixStep {bIn bOut : ℕ} (hb : 0 < bIn) (c : ℕ → ℕ → ℤ)
    (hc_poly : ∀ t < bOut, ComputableInPolyTime (c t) encNat encIntBin)
    (hc_abs : ∀ t < bOut, ∀ s < bIn, |c t s| ≤ 1) :
    ∃ d,
      ComputableInOWithOutput (DenseRect.radixStep bIn bOut c) (encList encIntBin)
      (encList encIntBin)
      (fun xs => (encList encIntBin xs).length +
        (xs.length + 1) * (listMax (fun z => (encIntBin z).length) xs + 1) ^ d)
      (fun xs => (encList encIntBin xs).length +
        (xs.length + 1) * (listMax (fun z => (encIntBin z).length) xs + 1) ^ d) := by
  suffices ∀ k ≤ bOut, ∃ d,
      ComputableInOWithOutput
        (fun xs => (List.range k).flatMap fun t => radixLinearPass bIn (c t) xs)
        (encList encIntBin) (encList encIntBin)
        (fun xs => (encList encIntBin xs).length +
          (xs.length + 1) * (listMax (fun z => (encIntBin z).length) xs + 1) ^ d)
        (fun xs => (encList encIntBin xs).length +
          (xs.length + 1) * (listMax (fun z => (encIntBin z).length) xs + 1) ^ d) from
    this bOut le_rfl
  intro k
  induction k with
  | zero =>
    exact fun _ => ⟨0, (ComputableInOWithOutput.constZero ([] : List ℤ)).weaken
      BigOLe.linearPolyBox_base (BigOLe.of_le fun _ => Nat.zero_le _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨d1, h1⟩ := ih (by omega)
    obtain ⟨d2, h2⟩ := computableInO_radixLinearPass hb (c k) (hc_poly k hk) (hc_abs k hk)
    have hle :=
      (BigOLe.of_le fun xs : List ℤ => linearPolyBox_mono (e₁ := (encList encIntBin xs).length)
        (n₁ := xs.length) (w₁ := listMax (fun z => (encIntBin z).length) xs)
        le_rfl le_rfl le_rfl (le_max_left d1 d2)).add
      (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (le_max_right d1 d2))
    exact ⟨max d1 d2, ((h1.append h2 fun _ => by rw [encList_append]).of_enc_eq fun xs =>
      congrArg (encList encIntBin)
        (by rw [List.range_succ, List.flatMap_append, List.flatMap_singleton])).weaken hle hle⟩

/-- Encoded integer bit-width bound after `k ≤ L` iterates of `DenseRect.radixStep`. -/
theorem radixStep_iter_mem_len_le {bIn bOut L k M : ℕ}
    {c : ℕ → ℕ → ℤ} (hc : ∀ t < bOut, ∀ s < bIn, |c t s| ≤ 1)
    {xs : List ℤ} (hxs : ∀ y ∈ xs, y.natAbs.size ≤ M) (hk : k ≤ L) :
    ∀ z ∈ (DenseRect.radixStep bIn bOut c)^[k] xs,
      (encIntBin z).length ≤ bIn.size * L + M + 2 := fun z hz => by
  have habs := abs_mem_iterate_radixStep_le (bIn := bIn) (bOut := bOut) hc (A := (2 : ℤ) ^ M)
    (fun y hy => (int_abs_le_two_pow_size y).trans (pow_le_pow_right₀ (by decide) (hxs y hy)))
    k z hz
  have hpow : (bIn : ℤ) ^ k ≤ (2 : ℤ) ^ (bIn.size * L) := by
    have h1 : (bIn : ℤ) ≤ (2 : ℤ) ^ bIn.size := by exact_mod_cast (Nat.lt_size_self bIn).le
    calc (bIn : ℤ) ^ k ≤ ((2 : ℤ) ^ bIn.size) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = (2 : ℤ) ^ (bIn.size * k) := (pow_mul _ _ _).symm
      _ ≤ (2 : ℤ) ^ (bIn.size * L) := pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left _ hk)
  have h2 : |z| ≤ (1 : ℤ) * 2 ^ (bIn.size * L + M) := by
    rw [one_mul, pow_add]
    exact habs.trans (mul_le_mul_of_nonneg_right hpow (by positivity))
  rw [length_encIntBin]
  have hsz := int_size_of_abs_le_mul_two_pow h2
  have h1s : (1 : ℕ).size = 1 := by decide
  rw [h1s] at hsz
  omega

private theorem radixTransform_iter_time_le {ι : Type*} {E N W Lfn Lmax Bmax : ι → ℕ}
    {ds D : ℕ} (hN_le : Lmax ≼ N) (hL_W : Lfn ≼ W) (hB_W : Bmax ≼ W)
    (hLenc_W : (fun x => (encNat (Lfn x)).length) ≼ W) (hD : max (ds + 1) 3 ≤ D) :
    (fun x => (Lfn x + 1) * (Lmax x * (2 * Bmax x + 1) + (Lmax x + 1) * (Bmax x + 1) ^ ds +
      Lmax x * (2 * Bmax x + 1) + ((encNat (Lfn x)).length + 1) ^ 2)) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D := by
  have h1 := BigOLe.mul_pow_linearPolyBox (e := E) (hN_le.add (BigOLe.const 1 N))
    (by bigO : (fun x => Lfn x + Bmax x + 1) ≼ W) (by omega : max ds 1 + 1 ≤ D)
  have h2 := BigOLe.pow_linearPolyBox (e := E) (N := N)
    (by bigO : (fun x => Lfn x + (encNat (Lfn x)).length + 1) ≼ W) (by omega : 3 ≤ D)
  refine (BigOLe.of_le fun x => ?_).trans ((h1.const_mul 5).add h2)
  have hp1 : 2 * Bmax x + 1 ≤ 2 * (Bmax x + 1) ^ max ds 1 :=
    (by omega : 2 * Bmax x + 1 ≤ 2 * (Bmax x + 1)).trans
      (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by omega) _))
  have hp2 : (Bmax x + 1) ^ ds ≤ (Bmax x + 1) ^ max ds 1 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
  have hinner : 2 * (Lmax x * (2 * Bmax x + 1)) + (Lmax x + 1) * (Bmax x + 1) ^ ds ≤
      5 * ((Lmax x + 1) * (Bmax x + 1) ^ max ds 1) := by nlinarith
  have hpow : (Lfn x + 1) * (Bmax x + 1) ^ max ds 1 ≤ (Lfn x + Bmax x + 1) ^ (max ds 1 + 1) := by
    rw [pow_succ']; exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  have hcnt : (Lfn x + 1) * ((encNat (Lfn x)).length + 1) ^ 2 ≤
      (Lfn x + (encNat (Lfn x)).length + 1) ^ 3 := by
    rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
  nlinarith [Nat.mul_le_mul_left (Lfn x + 1) hinner, Nat.mul_le_mul_left (5 * (Lmax x + 1)) hpow]

/-- Realizes `L` passes of `DenseRect.radixTransform` in `linearPolyBox` native `MultiTapeTM`
time and space. -/
theorem computableInO_radixTransform_box {ι : Type} {encIn : ι ↪ List Bool}
    {E N W Lfn Tfn : ι → ℕ} {dL dX bIn bOut : ℕ} {c : ℕ → ℕ → ℤ} {xsFn : ι → List ℤ}
    (hb : 0 < bIn) (hble : bIn ≤ bOut)
    (hc_poly : ∀ t < bOut, ComputableInPolyTime (c t) encNat encIntBin)
    (hc_abs : ∀ t < bOut, ∀ s < bIn, |c t s| ≤ 1)
    (hL : ComputableInOWithOutput Lfn encIn encNat
      (fun x => linearPolyBox (E x) (N x) (W x) dL)
      (fun x => linearPolyBox (E x) (N x) (W x) dL))
    (hX : ComputableInOWithOutput xsFn encIn (encList encIntBin)
      (fun x => linearPolyBox (E x) (N x) (W x) dX)
      (fun x => linearPolyBox (E x) (N x) (W x) dX))
    (hxlen : ∀ x, (xsFn x).length = bIn ^ Lfn x * Tfn x)
    (hN_le : (fun x => bOut ^ Lfn x * Tfn x) ≼ N)
    (hL_W : Lfn ≼ W)
    (hX_mem : ∃ cM, ∀ x, ∀ z ∈ xsFn x, z.natAbs.size ≤ cM * (W x + 1)) :
    ∃ d, ComputableInOWithOutput (fun x => radixTransform bIn bOut c (Lfn x) (xsFn x))
      encIn (encList encIntBin)
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨ds, hs⟩ := computableInO_radixStep hb c hc_poly hc_abs
  obtain ⟨cL, hcL⟩ := hL_W
  obtain ⟨cM, hcM⟩ := hX_mem
  let Bmax (x : ι) := bIn.size * Lfn x + cM * (W x + 1) + 2
  let Lmax (x : ι) := bOut ^ Lfn x * Tfn x
  have hlen_k (x : ι) (k : ℕ) (hk : k ≤ Lfn x) :
      ((DenseRect.radixStep bIn bOut c)^[k] (xsFn x)).length ≤ Lmax x := by
    rw [length_iterate_radixStep (bIn := bIn) (bOut := bOut) hb c (xsFn x) (hxlen x) hk]
    calc bIn ^ (Lfn x - k) * (Tfn x * bOut ^ k)
        ≤ bOut ^ (Lfn x - k) * (Tfn x * bOut ^ k) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hble _)
      _ = bOut ^ (Lfn x - k + k) * Tfn x := by rw [pow_add]; ring
      _ = bOut ^ Lfn x * Tfn x := by rw [Nat.sub_add_cancel hk]
  have hmem_k (x : ι) (k : ℕ) (hk : k ≤ Lfn x) :=
    radixStep_iter_mem_len_le (bIn := bIn) (bOut := bOut) hc_abs (hcM x) hk
  let Bnd (x : ι) := Lmax x * (2 * Bmax x + 1)
  let Rnd (x : ι) := Bnd x + (Lmax x + 1) * (Bmax x + 1) ^ ds
  have hstep_le (x : ι) (k : ℕ) (hk : k ≤ Lfn x) :=
    Nat.add_le_add (length_encList_le_mul encIntBin (hlen_k x k hk) (hmem_k x k hk))
      (Nat.mul_le_mul (Nat.add_le_add_right (hlen_k x k hk) 1)
        (Nat.pow_le_pow_left (Nat.add_le_add_right (listMax_le (hmem_k x k hk)) 1) ds))
  have hit := ComputableInOWithOutput.iterate hL hX hs (R := Rnd) (Q := Rnd) (B := Bnd)
    hstep_le hstep_le fun x k hk => length_encList_le_mul encIntBin (hlen_k x k hk) (hmem_k x k hk)
  have hBmax_W : Bmax ≼ W := ⟨bIn.size * cL + cM + 2, fun x => by
    have := hcL x; dsimp only [Bmax]; nlinarith⟩
  have hLenc_W : (fun x => (encNat (Lfn x)).length) ≼ W :=
    ⟨cL, fun x => (length_encNat_eq_size (Lfn x) ▸ Nat.size_le_self (Lfn x)).trans (hcL x)⟩
  let D := max (max dL dX) (max (ds + 1) 3)
  have hbox_d (d0 : ℕ) (hd0 : d0 ≤ D) : (fun x => linearPolyBox (E x) (N x) (W x) d0) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl hd0
  have hBnd_box := BigOLe.mul_linearPolyBox (e := E) hN_le
    ((hBmax_W.const_mul 2).add (BigOLe.const 1 W)) (by omega : 1 ≤ D)
  have hRnd_box := hBnd_box.add (BigOLe.mul_pow_linearPolyBox (e := E)
    (hN_le.add (BigOLe.const 1 N)) (hBmax_W.add (BigOLe.const 1 W)) (by omega : ds ≤ D))
  exact ⟨D, hit.weaken
    (((hbox_d dL (by omega)).add (hbox_d dX (by omega))).add
      (radixTransform_iter_time_le hN_le ⟨cL, hcL⟩ hBmax_W hLenc_W (le_max_right _ _)))
    ((((hbox_d dL (by omega)).add (hbox_d dX (by omega))).add hRnd_box).add
      hBnd_box |>.add (BigOLe.width_linearPolyBox hLenc_W (by omega)))⟩

/-! ### 4. Streaming fixed-chunk integer summation (`radixLinearPass _ (fun _ => 1)`) -/

private structure ChunkSumState where
  chunkLen : ℕ
  rem : ℕ
  acc : ℤ

private enc_structure encChunkSumState : ChunkSumState where
  chunkLen : encNat, rem : encNat, acc : encIntBin

private def encChunkSumIn : (ℕ × List ℤ) ↪ List Bool :=
  ⟨fun q => encStreamInput encChunkSumState encIntBin (⟨q.1, 0, 0⟩, q.2),
    fun _ _ h => by
      have h' := (encStreamInput encChunkSumState encIntBin).injective h
      exact Prod.ext (congrArg (fun p => p.1.chunkLen) h')
        (congrArg (fun p : ChunkSumState × List ℤ => p.2) h')⟩

private def chunkSumNext (q : ChunkSumState × ℤ) : ChunkSumState :=
  let (st, x) := q
  if st.rem + 1 = st.chunkLen then ⟨st.chunkLen, 0, 0⟩
  else ⟨st.chunkLen, st.rem + 1, st.acc + x⟩

private def chunkSumEmit (q : ChunkSumState × ℤ) : List ℤ :=
  let (st, x) := q
  if st.rem + 1 = st.chunkLen then [st.acc + x] else []

private theorem chunkSum_streamState_inv (D : ℕ) (xs : List ℤ) (j : ℕ) (hj : j ≤ xs.length) :
    let st := streamState ⟨D, 0, 0⟩ chunkSumNext xs j
    st.chunkLen = D ∧ st.rem ≤ j ∧
      |st.acc| ≤ (j : ℤ) * 2 ^ listMax (fun z => (encIntBin z).length) xs := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨hD, hr, ha⟩ := ih (by omega)
    rw [streamState_succ (hj := hj)]
    revert hD hr ha
    generalize streamState ⟨D, 0, 0⟩ chunkSumNext xs j = st
    intro hD hr ha
    have hx := abs_le_two_pow_listMax_encIntBin (List.getElem_mem hj)
    dsimp only [chunkSumNext]
    split_ifs
    · exact ⟨hD, Nat.zero_le _, by positivity⟩
    · exact ⟨hD, Nat.succ_le_succ hr, (abs_add_le _ _).trans ((add_le_add ha hx).trans_eq
        (by push_cast; ring))⟩

private theorem radixPassLoop_one_eq_streamEmit (D r : ℕ) (acc : ℤ) (xs : List ℤ) :
    encList encIntBin (radixPassLoop D (fun _ => 1) r acc xs) =
      streamEmit chunkSumNext (fun q => encList encIntBin (chunkSumEmit q)) ⟨D, r, acc⟩ xs := by
  induction xs generalizing r acc with
  | nil => rfl
  | cons x t ih =>
    rw [radixPassLoop, streamEmit]
    by_cases h : r + 1 = D
    · rw [ite_eq_left h, show chunkSumNext _ = ⟨D, 0, 0⟩ by simp [chunkSumNext, h],
        show chunkSumEmit _ = [acc + x] by simp [chunkSumEmit, h], ← ih, ← encList_append]
      simp
    · rw [ite_eq_right h, show chunkSumNext _ = ⟨D, r + 1, acc + x⟩ by simp [chunkSumNext, h],
        show chunkSumEmit _ = [] by simp [chunkSumEmit, h], ← ih, ← encList_append]
      simp

private theorem computableInO_chunkSum_raw :
    let Wst (q : ℕ × List ℤ) :=
      q.1.size + q.2.length.size + listMax (fun z => (encIntBin z).length) q.2
    ∃ d, ComputableInOWithOutput (fun q : ℕ × List ℤ => radixLinearPass q.1 (fun _ => 1) q.2)
      encChunkSumIn (encList encIntBin)
      (fun q => (encChunkSumIn q).length + (q.2.length + 1) * (Wst q + 1) ^ d)
      (fun q => (Wst q + 1) ^ d + (q.2.length + 1) * (Wst q + 1)) := by
  have hnext : ComputableInPolyTime chunkSumNext (encProd encChunkSumState encIntBin)
      encChunkSumState := by polytime [chunkSumNext]
  have hemit : ComputableInPolyTime chunkSumEmit (encProd encChunkSumState encIntBin)
      (encList encIntBin) := by polytime [chunkSumEmit]
  let Wst (q : ℕ × List ℤ) :=
    q.1.size + q.2.length.size + listMax (fun z => (encIntBin z).length) q.2
  exact ComputableInOWithOutput.streamFold (encIn := encChunkSumIn) (init := fun q => ⟨q.1, 0, 0⟩)
    (elems := Prod.snd) (fun _ => rfl) hnext hemit
    (fun ⟨D, xs⟩ => radixPassLoop_one_eq_streamEmit D 0 0 xs) (lMax := Wst)
    (B := fun q => (q.2.length + 1) * (Wst q + 1)) 12
    (fun q j hj => by
      obtain ⟨hD, hr, ha⟩ := chunkSum_streamState_inv q.1 q.2 j hj
      have hr' : (streamState ⟨q.1, 0, 0⟩ chunkSumNext q.2 j).rem.size ≤ q.2.length.size :=
        Nat.size_le_size (hr.trans hj)
      have ha' : (streamState ⟨q.1, 0, 0⟩ chunkSumNext q.2 j).acc.natAbs.size ≤
          q.2.length.size + listMax (fun z => (encIntBin z).length) q.2 :=
        int_size_of_abs_le_mul_two_pow
          (ha.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)))
      have hst_len : (encChunkSumState (streamState ⟨q.1, 0, 0⟩ chunkSumNext q.2 j)).length ≤
          2 * q.1.size + 2 * (streamState ⟨q.1, 0, 0⟩ chunkSumNext q.2 j).rem.size +
            (streamState ⟨q.1, 0, 0⟩ chunkSumNext q.2 j).acc.natAbs.size + 3 := by
        enc_len [encChunkSumState_apply, encChunkSumStateFields, hD, length_encNat_eq_size,
          length_encIntBin]
      dsimp only [Wst]
      omega)
    (fun q j hj => by
      have := le_listMax (f := fun z => (encIntBin z).length) (List.getElem_mem hj)
      dsimp only [Wst]; omega)
    ⟨4, fun q => by
      have hmem : ∀ y ∈ radixLinearPass q.1 (fun _ => 1) q.2,
          (encIntBin y).length ≤ Wst q + 1 := fun y hy => by
        have ha := abs_mem_radixLinearPass_le (w := fun _ => 1) (fun _ _ => by simp)
          (fun _ hx => abs_le_two_pow_listMax_encIntBin hx) hy
        rw [length_encIntBin]
        have := int_size_of_abs_le_mul_two_pow ha
        dsimp only [Wst]; omega
      have hl := length_encList_le_mul encIntBin (length_radixLinearPass_le q.1 _ q.2) hmem
      nlinarith⟩

/-- Realizes fixed-chunk summation `radixLinearPass (DFn x) (fun _ => 1) (xsFn x)` in
`linearPolyBox` native `MultiTapeTM` time and space. -/
theorem computableInO_chunkSum_box {ι : Type} {encIn : ι ↪ List Bool}
    {N W DFn : ι → ℕ} {dD dX : ℕ} {xsFn : ι → List ℤ}
    (hD : ComputableInOWithOutput DFn encIn encNat
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dD)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dD))
    (hxs : ComputableInOWithOutput xsFn encIn (encList encIntBin)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dX)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dX))
    (hNsz : (fun x => (N x).size) ≼ W)
    (hD_sz : (fun x => (encNat (DFn x)).length) ≼ W)
    (hxs_len : (fun x => (xsFn x).length) ≼ N)
    (hxs_mem : ∃ c, ∀ x, ∀ z ∈ xsFn x, (encIntBin z).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput (fun x => radixLinearPass (DFn x) (fun _ => 1) (xsFn x))
      encIn (encList encIntBin)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d) := by
  obtain ⟨dcs, hcs⟩ := computableInO_chunkSum_raw
  obtain ⟨cX, hcX⟩ := hxs_mem
  have hzeroN := computableInO_const_box (encIn := encIn) (encA := encNat) (N := N) (W := W) dD 0
  have hzeroZ := computableInO_const_box (encIn := encIn) (encA := encIntBin) (N := N) (W := W) dD
    (0 : ℤ)
  have hinit_box :
    ComputableInOWithOutput (fun x => (⟨DFn x, 0, 0⟩ : ChunkSumState)) encIn encChunkSumState
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dD)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dD) :=
    (encChunkSumState_mk_inO hD hzeroN hzeroZ).weaken
      ⟨3, fun _ => by dsimp only; omega⟩ ⟨3, fun _ => by dsimp only; omega⟩
  have hinit_len : (fun x => (encChunkSumState ⟨DFn x, 0, 0⟩).length) ≼ W :=
    (BigOLe.of_le (v := fun x => 4 * (encNat (DFn x)).length + 10) fun x => by
      enc_len [encChunkSumState_apply, encChunkSumStateFields, length_encNat_eq_size,
        length_encIntBin, Nat.size_zero, Int.natAbs_zero]).trans (by bigO)
  have hD_sz' : (fun x => (DFn x).size) ≼ W := by simpa only [length_encNat_eq_size] using hD_sz
  have hlen_sz := BigOLe.size_of_le_bound hxs_len hNsz
  have hmax := BigOLe.listMax_of_mem_le hcX
  have hWst : (fun x => (DFn x).size + (xsFn x).length.size +
      listMax (fun z => (encIntBin z).length) (xsFn x)) ≼ W := by bigO
  exact streamFold_box_of_enc (argFn := fun x => (DFn x, xsFn x)) (elems := Prod.snd)
    hcs hinit_box hxs (fun _ => rfl) (fun _ => rfl) hinit_len hxs_len ⟨cX, hcX⟩ hWst

end Turing.MultiTapeTM
