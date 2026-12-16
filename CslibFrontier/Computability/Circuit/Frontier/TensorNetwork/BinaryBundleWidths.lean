/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOrderedBundleTable
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnedShrinking

/-!
# Reading the physical widths in a weighted shrinking bundle

The first quarter of the ordered arc list supplies the concatenated AB wires.
The remaining three quarters give the CD wires in their paired piece order.
The addressed widths come from the actual input network at numbered arcs.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {K : Type} {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "Q" => quarter (2 ^ j)
local notation "Bundles" => Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)

/-- Numbered source arc of a split dart, before taking its bundle-relative coordinate. -/
def dartOrdinal {n j r : ℕ}
    (dart : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)) :
    Fin (arcCount n j r) :=
  arcNumber n _ _ (dart.1, (readShrinkLane j r).symm dart.2)

private theorem ordinal_width (N : A.Network K) (e) :
    N.width ((arcNumber n _ _).symm (dartOrdinal e)) = (step.inputNetwork N).width e := by
  unfold dartOrdinal
  rw [Equiv.symm_apply_apply]
  rfl

private theorem orderedAt_val (b : Bundles) (i : Fin (Q + 3 * Q)) :
    ((step.orderedAt (bundleNumber n j r b))
      ⟨i.val, by have := i.isLt; unfold bundleStride; omega⟩).val =
      (step.orderedBundle b i).val :=
  congrArg (fun b' => (step.orderedBundle b' i).val) ((bundleNumber n j r).symm_apply_apply b)

/-- Reading either part of the physical bundle gives the original arc ordinal. -/
theorem orderedAt_ordinal (b : Bundles) (x : Fin Q ⊕ Fin (3 * Q)) :
    let O := relativeBundleOrder step.geometry
    (step.orderedAt (bundleNumber n j r b)
      ⟨(finSumFinEquiv x).val, by
        have := (finSumFinEquiv x).isLt
        unfold bundleStride
        omega⟩).val = dartOrdinal (Sum.elim (O.abArc b) (O.cdArc b) x) := by
  dsimp only
  rw [step.orderedAt_val b (finSumFinEquiv x), step.orderedBundle_val]
  generalize relativeBundleOrder step.geometry = O
  cases x <;> rfl

/-- A two-read width lookup follows the original ordinal stored in the bundle list. -/
def widthAt (mem : ℕ → ℕ) (widths list i : ℕ) := mem (widths + mem (list + i))

/-- The two halves of the physical list give exactly the input widths in the selected
bundle order, including arbitrary lane-dependent widths. -/
theorem widthAt_spec (N : A.Network K) (b : Bundles) (mem : ℕ → ℕ) (table widths : ℕ)
    (stored : ∀ i : Fin (bundleStride j),
      mem (table + ((bundleNumber n j r b).val * bundleStride j + i.val)) =
        (step.orderedAt (bundleNumber n j r b) i).val.val)
    (inputs : ∀ u : Fin (arcCount n j r),
      mem (widths + u.val) = N.width ((arcNumber n _ _).symm u)) :
    let start := table + (bundleNumber n j r b).val * bundleStride j
    let O := relativeBundleOrder step.geometry
    (∀ i : Fin Q, widthAt mem widths start i.val = (step.inputNetwork N).width (O.abArc b i)) ∧
      ∀ i : Fin (3 * Q), widthAt mem widths start (Q + i.val) =
        (step.inputNetwork N).width (O.cdArc b i) := by
  intro start O
  have read (x : Fin Q ⊕ Fin (3 * Q)) :
      widthAt mem widths start (finSumFinEquiv x).val =
        (step.inputNetwork N).width (Sum.elim (O.abArc b) (O.cdArc b) x) := by
    let a : Fin (bundleStride j) := ⟨(finSumFinEquiv x).val, by
      have := (finSumFinEquiv x).isLt
      unfold bundleStride
      omega⟩
    rw [widthAt, show start + (finSumFinEquiv x).val =
      table + ((bundleNumber n j r b).val * bundleStride j + a.val) from Nat.add_assoc ..,
      stored a, inputs, step.orderedAt_ordinal b x, step.ordinal_width]
  exact ⟨fun i => read (.inl i), fun i => read (.inr i)⟩

/-- Total heavy width as read from the physical list. -/
def heavyWidth (mem : ℕ → ℕ) (widths list q : ℕ) :=
  ∑ i : Fin q, widthAt mem widths list i.val

/-- First bit of balanced piece number i in a concatenation of length total. -/
def pieceStart (total pieces i : ℕ) := i * (total / pieces) + min i (total % pieces)

/-- The first bit of a balanced piece is the sum of all preceding piece widths. -/
theorem pieceStart_eq_sum (total pieces : ℕ) (i : Fin pieces) :
    pieceStart total pieces i.val = ∑ t : Fin i.val,
      Fin.balancedBlockSize total pieces ⟨t.val, t.isLt.trans i.isLt⟩ := by
  unfold pieceStart Fin.balancedBlockSize
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Finset.sum_boole, Nat.cast_id, Fin.card_filter_val_lt]

/-- Each balanced piece starts at the packed offset of its first bit. -/
theorem pieceStart_eq_offset (total pieces : ℕ) (i : Fin pieces) :
    pieceStart total pieces i.val = Packing.offset (Fin.balancedBlockSize total pieces) id i := by
  rw [pieceStart_eq_sum, Packing.offset_id_eq_sum]
  rfl

/-- The end of a balanced piece fits in the original bundle. -/
theorem pieceOffset_add_le (total : ℕ) {pieces : ℕ} (i : Fin pieces) :
    Packing.offset (Fin.balancedBlockSize total pieces) id i +
      Fin.balancedBlockSize total pieces i ≤ total :=
  (Packing.offset_add_le_sum _ id i).trans_eq (Fin.sum_balancedBlockSize total i.pos)

/-- Number the bits in all balanced pieces by their original position. -/
def pieceBitEquiv (total : ℕ) {pieces : ℕ} (hp : 0 < pieces) :
    ((i : Fin pieces) × Fin (Fin.balancedBlockSize total pieces i)) ≃ Fin total :=
  finSigmaFinEquiv.trans (finCongr (Fin.sum_balancedBlockSize total hp))

theorem pieceBitEquiv_val (total : ℕ) {pieces : ℕ} (hp : 0 < pieces)
    (i : Fin pieces) (b : Fin (Fin.balancedBlockSize total pieces i)) :
    (pieceBitEquiv total hp ⟨i, b⟩).val = pieceStart total pieces i.val + b.val := by
  rw [pieceStart_eq_sum]
  exact finSigmaFinEquiv_apply (n := Fin.balancedBlockSize total pieces) ⟨i, b⟩

/-- Reading a bit after transporting the word amounts to transporting its index back. -/
theorem castBit {a b : ℕ} (eq : a = b) (word : BitString a) (i : Fin b) :
    (cast (congrArg BitString eq) word) i = word (Fin.cast eq.symm i) := by
  subst b
  rfl

/-- The computed interval addresses the same literal bit in either endpoint's concatenated
old tape. The address depends only on the widths, so both endpoints share every slice. -/
theorem bundlePieces_bit {n q : ℕ} (width : Fin n → ℕ) (hq : 0 < q) (i : Fin q)
    (k : Fin (Fin.balancedBlockSize (∑ j, width j) q i)) :
    ∃ addr : Fin (∑ j, width j), addr.val = pieceStart (∑ j, width j) q i.val + k.val ∧
      ∀ fields : (j : Fin n) → BitString (width j),
        bundlePieces width hq fields i k = (sliceFields width).symm fields addr := by
  refine ⟨pieceBitEquiv _ hq ⟨i, k⟩, pieceBitEquiv_val _ hq i k, fun fields => ?_⟩
  exact castBit (Fin.sum_balancedBlockSize _ hq).symm ((sliceFields width).symm fields)
    (finSigmaFinEquiv (n := Fin.balancedBlockSize (∑ j, width j) q) ⟨i, k⟩)

/-- Both physical demand widths of the actual paired motif, computed from the ordered tape. -/
theorem demandWidths_read (N : A.Network K) (b : Bundles) (mem : ℕ → ℕ) (table widths : ℕ)
    (stored : ∀ i : Fin (bundleStride j),
      mem (table + ((bundleNumber n j r b).val * bundleStride j + i.val)) =
        (step.orderedAt (bundleNumber n j r b) i).val.val)
    (inputs : ∀ u : Fin (arcCount n j r),
      mem (widths + u.val) = N.width ((arcNumber n _ _).symm u))
    (i : Fin (3 * Q)) :
    let start := table + (bundleNumber n j r b).val * bundleStride j
    let mass := heavyWidth mem widths start Q
    let O := relativeBundleOrder step.geometry
    let m := O.motifOrder (b, i)
    O.demandAt (step.inputNetwork N).width m .ab = Fin.balancedBlockSize mass (3 * Q) i ∧
      O.demandAt (step.inputNetwork N).width m .cd = widthAt mem widths start (Q + i.val) := by
  intro start mass O m
  obtain ⟨thick, cd⟩ := step.widthAt_spec N b mem table widths stored inputs
  have sum : mass = ∑ k : Fin Q, (step.inputNetwork N).width (O.abArc b k) :=
    Finset.sum_congr rfl (fun k _ => thick k)
  simp only [m, BundleOrder.demandAt, Equiv.symm_apply_apply]
  exact ⟨congrArg (fun a => Fin.balancedBlockSize a (3 * Q) i) sum.symm, (cd i).symm⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
