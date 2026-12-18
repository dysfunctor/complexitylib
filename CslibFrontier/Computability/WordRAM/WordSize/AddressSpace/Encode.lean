/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace
public import CslibFrontier.Computability.WordRAM.WordSize.BitStream

/-!
# Canonical packed encodings for address-space word-size simulations

This module defines computable canonical packed target `AddressSpace` encodings and unpacking for
address-space word-size simulations, together with packing, recovery, and uniqueness theorems.

A target bank zeroed at and above its frontier and tightly packing `src` above `base` with a
prescribed header on `[0, base)` is uniquely equal to `packAddressSpace base w₁ w₂ hdr src`, because
`PackedMem.unique` pins the active region `[base, base + packedWords src.frontier w₁ w₂)`
(including zero trailing bits) and `AddressSpace.ext_of_zero_above` handles cells at or above the
frontier.

## Main definitions

* `Cslib.WordRAM.WordSize.AddressSpace.packAddressSpace`: canonical `w₂`-wide address space storing
  a `base`-word header `hdr` followed by the tightly packed `w₁`-bit prefix of a source bank.
* `Cslib.WordRAM.WordSize.AddressSpace.unpackAddressSpace`: `w₁`-wide address space reading `len`
  logical words starting at `base` from a packed `w₂`-wide bank, zero-filled above `len`.

## Main results

* `Cslib.WordRAM.WordSize.AddressSpace.packAddressSpace_packed`,
  `Cslib.WordRAM.WordSize.AddressSpace.packAddressSpace_bounded`,
  `Cslib.WordRAM.WordSize.AddressSpace.packAddressSpace_mem_lt`: packing, boundedness, and
  below-`base` header preservation for `packAddressSpace`.
* `Cslib.WordRAM.WordSize.AddressSpace.eq_packAddressSpace_of_packed`: uniqueness of a packed target
  address space (zeroed at and above its frontier) given its width, frontier, and header below
  `base`.
* `Cslib.WordRAM.WordSize.AddressSpace.unpackAddressSpace_of_packed`: exact recovery of a `w₁`-wide
  source address space (zeroed at and above its frontier) from any `PackedMem` image.
-/

public section

namespace Cslib.WordRAM.WordSize.AddressSpace

/-! ## Canonical packed address spaces and unpacking -/

/-- Canonical `w₂`-wide address space placing `hdr` on `[0, base)`, tightly packing the first
`b.frontier` `w₁`-bit words of `b` into `[base, base + packedWords b.frontier w₁ w₂)`, and zeroing
all cells at or above the resulting frontier. -/
@[expose] def packAddressSpace (base w₁ w₂ : ℕ) (hdr : ℕ → ℕ) (b : WordRAM.AddressSpace) :
    WordRAM.AddressSpace where
  width := w₂
  frontier := base + packedWords b.frontier w₁ w₂
  mem a :=
    if a < base + packedWords b.frontier w₁ w₂ then
      packMemPrefix base b.frontier w₁ w₂ b.mem (fun k => if k < base then hdr k else 0)
        b.frontier a
    else 0

/-- Unpack `len` consecutive `w₁`-bit logical words starting at `base` from `b`, returning a
`w₁`-wide address space of frontier `len` zero-filled at and above `len`. -/
@[expose] def unpackAddressSpace (base w₁ w₂ len : ℕ) (b : WordRAM.AddressSpace) :
    WordRAM.AddressSpace :=
  ⟨w₁, len, fun i => if i < len then readWord base w₁ w₂ b.mem i else 0⟩

private theorem packAddressSpace_spec {base w₁ w₂ : ℕ} {hdr : ℕ → ℕ} {b : WordRAM.AddressSpace}
    (hw₂ : 0 < w₂) :
    ((∀ i < b.frontier, Fits w₁ (b.mem i)) →
      PackedMem base b.frontier w₁ w₂ b.mem (packAddressSpace base w₁ w₂ hdr b).mem) ∧
      ((∀ a < base, Fits w₂ (hdr a)) → (packAddressSpace base w₁ w₂ hdr b).Bounded) ∧
      ∀ a < base, (packAddressSpace base w₁ w₂ hdr b).mem a = hdr a := by
  let bg : ℕ → ℕ := fun k => if k < base then hdr k else 0
  obtain ⟨hp, hf, hout⟩ :=
    packMemPrefix_spec (base := base) (w₁ := w₁) (srcMem := b.mem) (bgMem := bg)
      hw₂ b.frontier le_rfl
  refine ⟨fun hsrc => ?_,
    fun hhdr => ⟨fun a ha => ?_, fun a ha => ite_eq_right (Nat.not_lt.mpr ha)⟩,
    fun a ha => ?_⟩
  · have hp' := (hp hsrc).congr (mem₂ := (packAddressSpace base w₁ w₂ hdr b).mem) hw₂
      fun a _ hhi => (ite_eq_left hhi).symm
    exact ⟨fun i hi => (hp'.read_eq i hi).trans (ite_eq_left hi), hp'.mem_lt, hp'.trailing⟩
  · have hbg : ∀ k, k < base ∨ base + packedWords b.frontier w₁ w₂ ≤ k → Fits w₂ (bg k) := by
      intro k _
      dsimp only [bg]
      split_ifs with hk
      · exact hhdr k hk
      · exact fits_zero w₂
    dsimp only [packAddressSpace] at ha ⊢
    rw [ite_eq_left ha]
    exact hf hbg a
  · have hlt : a < base + packedWords b.frontier w₁ w₂ :=
      Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)
    dsimp only [packAddressSpace]
    rw [ite_eq_left hlt, hout a (.inl ha)]
    exact ite_eq_left ha

/-- `packAddressSpace` tightly packs the live `w₁`-bit words of `b` above `base`. -/
theorem packAddressSpace_packed {base w₁ w₂ : ℕ} (hdr : ℕ → ℕ) {b : WordRAM.AddressSpace}
    (hw₂ : 0 < w₂) (hsrc : ∀ i < b.frontier, Fits w₁ (b.mem i)) :
    PackedMem base b.frontier w₁ w₂ b.mem (packAddressSpace base w₁ w₂ hdr b).mem :=
  (packAddressSpace_spec hw₂).1 hsrc

/-- `packAddressSpace` is bounded whenever `0 < w₂` and every header cell below `base` fits in
`w₂` bits. -/
theorem packAddressSpace_bounded {base w₁ w₂ : ℕ} {hdr : ℕ → ℕ} {b : WordRAM.AddressSpace}
    (hw₂ : 0 < w₂) (hhdr : ∀ a < base, Fits w₂ (hdr a)) :
    (packAddressSpace base w₁ w₂ hdr b).Bounded :=
  (packAddressSpace_spec hw₂).2.1 hhdr

/-- `packAddressSpace` retains `hdr` strictly below `base`. -/
theorem packAddressSpace_mem_lt {base w₁ w₂ : ℕ} (hdr : ℕ → ℕ) {b : WordRAM.AddressSpace}
    (hw₂ : 0 < w₂) {a : ℕ} (ha : a < base) :
    (packAddressSpace base w₁ w₂ hdr b).mem a = hdr a :=
  (packAddressSpace_spec hw₂).2.2 a ha

/-- A `w₂`-wide address space of frontier `base + packedWords src.frontier w₁ w₂`, zeroed at and
above its frontier, that tightly packs `src` above `base` and matches `hdr` below `base` equals
`packAddressSpace base w₁ w₂ hdr src`. -/
theorem eq_packAddressSpace_of_packed {base w₁ w₂ : ℕ} {hdr : ℕ → ℕ}
    {src tgt : WordRAM.AddressSpace} (hw₂ : 0 < w₂)
    (htz : ∀ a, tgt.frontier ≤ a → tgt.mem a = 0)
    (htw : tgt.width = w₂) (htf : tgt.frontier = base + packedWords src.frontier w₁ w₂)
    (hpack : PackedMem base src.frontier w₁ w₂ src.mem tgt.mem)
    (hhdr : ∀ a < base, tgt.mem a = hdr a) :
    tgt = packAddressSpace base w₁ w₂ hdr src := by
  have hsrc : ∀ i < src.frontier, Fits w₁ (src.mem i) := fun i hi =>
    hpack.read_eq i hi ▸ readWord_lt base w₁ w₂ tgt.mem i
  refine WordRAM.AddressSpace.ext_of_zero_above htz
    (fun _ ha => ite_eq_right (Nat.not_lt.mpr ha)) htw htf fun a ha => ?_
  by_cases hlt : a < base
  · exact (hhdr a hlt).trans (packAddressSpace_mem_lt hdr hw₂ hlt).symm
  · exact hpack.unique (packAddressSpace_packed hdr hw₂ hsrc) (Nat.not_lt.mp hlt) (htf ▸ ha)

/-- Unpacking `src.frontier` words from any `PackedMem` image of a `w₁`-wide `src` zeroed at and
above its frontier recovers `src` exactly. -/
theorem unpackAddressSpace_of_packed {base w₁ w₂ : ℕ} {src tgt : WordRAM.AddressSpace}
    (hsz : ∀ a, src.frontier ≤ a → src.mem a = 0) (hsw : src.width = w₁)
    (hpack : PackedMem base src.frontier w₁ w₂ src.mem tgt.mem) :
    unpackAddressSpace base w₁ w₂ src.frontier tgt = src :=
  WordRAM.AddressSpace.ext_of_zero_above
    (fun _ ha => ite_eq_right (Nat.not_lt.mpr ha)) hsz hsw.symm rfl
    fun i hi => (ite_eq_left hi).trans (hpack.read_eq i hi)

end Cslib.WordRAM.WordSize.AddressSpace

end
