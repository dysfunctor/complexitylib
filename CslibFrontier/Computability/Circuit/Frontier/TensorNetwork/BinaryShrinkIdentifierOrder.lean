/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkNextBase

/-!
# Compact canonical order on binary shrinking identifiers

Number the source dart by its actual finite coordinates, using the binary
ordinal for each word. The supply and subdivision surround that source dart
in the real identifier. Padding uses its own disjoint range above the real
identifiers. No address depends on a recursively paired list encoding.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout Finset

variable {n d k r : ℕ}

/-- Combine the low coordinate with the rest, in the public little-endian lane order. -/
def lowCoordinate (a b : ℕ) : Fin a × Fin b ≃ Fin (b * a) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

/-- Number the CD source dart by its actual base, mask, slot, tag and suffix. -/
def compactDart : Dart (Fin n) (Fin k → ZMod 2) (BitString r) d ≃
    Fin ((n * d) * (((2 ^ r * 2 ^ k) * d) * 2 ^ (2 * d + 1))) :=
  (finProdFinEquiv.prodCongr
    (((BitString.equivFin (2 * d + 1)).prodCongr
      (((Equiv.refl (Fin d)).prodCongr
        (((tagNumbers k).prodCongr (BitString.equivFin r)).trans (lowCoordinate _ _))).trans
          (lowCoordinate _ _))).trans (lowCoordinate _ _))).trans finProdFinEquiv

/-- The dart key agrees with the public little-endian mask, slot, tag and suffix layout. -/
theorem compactDart_val (a : Fin n × Fin d) (mask : BitString (2 * d + 1))
    (slot : Fin d) (tag : Fin k → ZMod 2) (lane : BitString r) :
    (compactDart (a, mask, slot, tag, lane)).val =
      (BitString.equivFin _ mask).val + 2 ^ (2 * d + 1) *
        (slot.val + d * ((tagNumbers _ tag).val + 2 ^ k * (BitString.equivFin _ lane).val)) +
      (((2 ^ r * 2 ^ k) * d) * 2 ^ (2 * d + 1)) * (finProdFinEquiv a).val := rfl

/-- Number the source position of a padding arc by its actual base, tag and suffix. -/
def compactPosition : Position (Fin n) (Fin k → ZMod 2) (BitString r) ≃
    Fin (n * (2 ^ k * 2 ^ r)) :=
  ((Equiv.refl (Fin n)).prodCongr
    (((tagNumbers k).prodCongr (BitString.equivFin r)).trans finProdFinEquiv)).trans
      finProdFinEquiv

/-- The old CD source ordinal's full radix capacity. -/
abbrev compactDartCapacity (n d k r : ℕ) :=
  (n * d) * (((2 ^ r * 2 ^ k) * d) * 2 ^ (2 * d + 1))

/-- The tagged identifier range accounts for both actual and padded slots. -/
abbrev compactCapacity (n d k r out : ℕ) :=
  (8 * compactDartCapacity n d k r) * out + (n * (2 ^ k * 2 ^ r)) * out

/-- The retained subdivisions of a motif fit together in the output degree. -/
theorem sum_keptCount_le_out (hd : 0 < d) (out : ℕ) (first : Bool) :
    ∑ e, keptCount d out first e ≤ out := by
  have four : 4 ≤ 2 ^ (2 * d + 1) := by
    have exp : 2 ≤ 2 * d + 1 := by omega
    exact Nat.pow_le_pow_right (by decide : 0 < 2) exp
  have fourD : 4 ≤ 2 ^ (2 * d + 1) * d :=
    four.trans (Nat.le_mul_of_pos_right _ hd)
  have divPos : 0 < 2 ^ (2 * d + 1) * d / 4 := Nat.div_pos fourD (by decide)
  have factor : 0 < d * (3 * (2 ^ (2 * d + 1) * d / 4)) := by positivity
  exact (Nat.le_mul_of_pos_left _ factor).trans (slotDegree_le (d := d) first out)

/-- Every individual subdivision fits the output degree that budgets all retained slots. -/
theorem keptCount_le_out (hd : 0 < d) (out : ℕ) (first : Bool) (e : Supply) :
    keptCount d out first e ≤ out := by
  have one : keptCount d out first e ≤ ∑ j, keptCount d out first j :=
    single_le_sum (fun a _ => Nat.zero_le (keptCount d out first a)) (mem_univ e)
  exact one.trans (sum_keptCount_le_out hd out first)

variable (G : Geometry (Fin n) (Fin k → ZMod 2) (BitString r) d)
  (supply : Fin 8 ≃ Supply) (first : Bool) (out : ℕ) (hd : 0 < d)

/-- A real identifier retains its supply, original CD source and subdivision. -/
def compactReal : G.PhysicalSlot first out ↪
    Fin ((8 * compactDartCapacity n d k r) * out) where
  toFun
    | ⟨e, source, index⟩ => finProdFinEquiv
      (finProdFinEquiv (supply.symm e, compactDart source.val),
        Fin.castLE (keptCount_le_out hd out first e) index)
  inj' := by
    rintro ⟨e, a, i⟩ ⟨f, b, j⟩ equal
    have outer := finProdFinEquiv.injective equal
    have firstPair := finProdFinEquiv.injective (congrArg Prod.fst outer)
    have sameSupply : e = f := supply.symm.injective (congrArg Prod.fst firstPair)
    have sameSource : a = b := Subtype.ext (compactDart.injective (congrArg Prod.snd firstPair))
    subst f
    subst b
    have sameIndex : i = j := Fin.ext (congrArg (fun z => z.2.val) outer)
    subst j
    rfl

/-- A padding identifier retains its actual source and its position within the padding. -/
def compactPadding :
    (Position (Fin n) (Fin k → ZMod 2) (BitString r) × Fin (out - physicalDegree d out first)) ↪
      Fin ((n * (2 ^ k * 2 ^ r)) * out) where
  toFun q := finProdFinEquiv (compactPosition q.1, Fin.castLE (Nat.sub_le _ _) q.2)
  inj' := by
    intro a b equal
    have both := finProdFinEquiv.injective equal
    exact Prod.ext (compactPosition.injective (congrArg Prod.fst both))
      (Fin.ext (congrArg (fun z => z.2.val) both))

/-- The compact physical key of a retained or padded child identifier. -/
def compactIdentifierKey : G.PaddedSlot first out ↪ Fin (compactCapacity n d k r out) :=
  Function.Embedding.trans ((compactReal G supply first out hd).sumMap
    (compactPadding (n := n) (k := k) (r := r) first out)) finSumFinEquiv.toEmbedding

/-- The binary routing tree uses the same numeric key later compared by the native rank scan. -/
@[instance_reducible] def compactIdentifierOrder : LinearOrder (G.PaddedSlot first out) :=
  LinearOrder.lift' (compactIdentifierKey G supply first out hd)
    (compactIdentifierKey G supply first out hd).injective

/-- The numeric real key uses one already-packed CD dart and the actual subdivision ordinal. -/
theorem compactIdentifierKey_real (e : Supply) (a : G.Motif) (i : Fin (keptCount d out first e)) :
    (compactIdentifierKey G supply first out hd (.inl ⟨e, a, i⟩)).val =
      ((supply.symm e).val * compactDartCapacity n d k r + (compactDart a.val).val) * out +
        i.val := by
  change i.val + out * ((compactDart a.val).val +
    compactDartCapacity n d k r * (supply.symm e).val) = _
  ac_rfl

/-- A padding key lies in its own range and uses the padding arc's actual source position. -/
theorem compactIdentifierKey_padding (a : Position (Fin n) (Fin k → ZMod 2) (BitString r))
    (i : Fin (out - physicalDegree d out first)) :
    (compactIdentifierKey G supply first out hd (.inr (a, i))).val =
      (8 * compactDartCapacity n d k r) * out + (compactPosition a).val * out + i.val := by
  change (8 * compactDartCapacity n d k r) * out + (i.val + out * (compactPosition a).val) = _
  ac_rfl

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
