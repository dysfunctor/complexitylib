/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkNextBase
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshRouting
public import CslibFrontier.Foundations.Data.BitString.ZModTwo

/-!
# Splitting the actual binary lane at shrinking and refresh steps

Read a flat XOR displacement as a color mask, a numbered slot displacement, a
binary tag displacement, and the unused suffix. The resulting physical routing
commutes with the original arc permutation. The port refresh uses the same
numbered translation on the consumed port bits.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open BitString

/-- Split the low segment into a numbered port and keep all higher bits in order. -/
def portSplit (j r : ℕ) : BitString (j + r) ≃ Fin (2 ^ j) × BitString r :=
  (Fin.appendEquiv j r).symm.trans ((equivFin j).prodCongr (Equiv.refl _))

/-- The permutation induced by binary translation on a numbered slot. -/
def numberedTranslation {j : ℕ} (v : BitString j) : Equiv.Perm (Fin (2 ^ j)) :=
  (equivFin j).symm.trans ((Equiv.addRight v).trans (equivFin j))

private theorem numberedTranslation_apply {j : ℕ} (a b : BitString j) :
    numberedTranslation b (equivFin j a) = equivFin j (a + b) := by
  simp [numberedTranslation]

/-- The two port coordinates of a translated full lane. -/
theorem portSplit_add {j r : ℕ} (a b : BitString (j + r)) :
    portSplit j r (a + b) =
      let (port, rest) := portSplit j r a
      (numberedTranslation (fstBits b) port, rest + sndBits b) := by
  refine Prod.ext ?_ rfl
  change equivFin j (fstBits (a + b)) = numberedTranslation (fstBits b) (equivFin j (fstBits a))
  exact (numberedTranslation_apply _ _).symm

/-- Read the binary tag as a vector over the two-element field. -/
def tagVector (k : ℕ) : BitString k ≃ (Fin k → ZMod 2) :=
  Equiv.piCongrRight fun _ => bitEquiv.symm.toEquiv

/-- Four consecutive segments in the public order expected by the shrinking geometry. -/
def split (c j k r : ℕ) : BitString (c + (j + (k + r))) ≃
    BitString c × (Fin (2 ^ j) × ((Fin k → ZMod 2) × BitString r)) :=
  (Fin.appendEquiv c _).symm.trans ((Equiv.refl _).prodCongr
    ((portSplit j _).trans ((Equiv.refl _).prodCongr
      ((Fin.appendEquiv k r).symm.trans ((tagVector k).prodCongr (Equiv.refl _))))))

/-- The tag conversion preserves addition on the lane bits. -/
private theorem tag_add {k : ℕ} (a b : BitString k) :
    tagVector k (a + b) = tagVector k a + tagVector k b :=
  funext fun i => bitEquiv.symm.map_add (a i) (b i)

/-- The old physical rotation is the original flat XOR rotation in the split coordinates.
No invariance of the wire widths with respect to the lane is required. -/
theorem shrink_route {X : Type} {j k r : ℕ} (base : Equiv.Perm (X × Fin (2 ^ j)))
    (shift : X × Fin (2 ^ j) → BitString ((2 * 2 ^ j + 1) + (j + (k + r))))
    (a : X × Fin (2 ^ j)) (g : BitString ((2 * 2 ^ j + 1) + (j + (k + r)))) :
    let read := split (2 * 2 ^ j + 1) j k r
    (base a, read (g + shift a)) =
      oldDartRoute base (fun e => fstBits (shift e))
        (fun e => numberedTranslation (fstBits (sndBits (shift e))))
        (fun e => Equiv.addRight (tagVector k (fstBits (sndBits (sndBits (shift e))))))
        (fun e => Equiv.addRight (sndBits (sndBits (sndBits (shift e)))))
        (a, read g) := by
  dsimp only
  refine Prod.ext ?_ ?_
  · rfl
  change (_, _, _, _) = (_, _, _, _)
  refine Prod.ext ?_ ?_
  · rfl
  apply Prod.ext
  · change equivFin j _ = numberedTranslation _ (equivFin j _)
    exact (numberedTranslation_apply _ _).symm
  · refine Prod.ext ?_ rfl
    exact tag_add _ _

/-- Splitting just the port bits gives the old lane route required by degree refresh. -/
theorem refresh_route {X : Type} {j r : ℕ} (base : Equiv.Perm (X × Fin (2 ^ j)))
    (shift : X × Fin (2 ^ j) → BitString (j + r)) (a : X × Fin (2 ^ j))
    (g : BitString (j + r)) :
    (base a, portSplit j r (g + shift a)) =
      (base a, numberedTranslation (fstBits (shift a)) (portSplit j r g).1,
        (portSplit j r g).2 + sndBits (shift a)) :=
  Prod.ext rfl (portSplit_add g (shift a))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
