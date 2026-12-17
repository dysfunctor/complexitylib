/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordWords
public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords.Checked
import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Probability.PMF.Uniform

/-!
# Raw certificate words from native binary choices

A processor rectangle has six words per record. The fixed native generator samples all
word bits and packs them directly into the physical certificate rectangle.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.WordRAM.GuessFrame Cslib.Probability

/-- One literal bit string per processor, record and record field. -/
abbrev RawCertificate (p k w : ℕ) := Fin p → Fin k → Fin 6 → BitString w

/-- Row-major order for the consecutive words of the certificate. -/
def certificateIndex (p k : ℕ) : Fin p × Fin k × Fin 6 ≃ Fin (p * k * 6) :=
  (Equiv.prodAssoc (Fin p) (Fin k) (Fin 6)).symm.trans
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin 6))).trans finProdFinEquiv)

/-- The offset agrees with the native rectangular record readers. -/
theorem certificateIndex_val {p k : ℕ} (i : Fin p) (j : Fin k) (f : Fin 6) :
    (certificateIndex p k (i, j, f)).val = i.val * (6 * k) + 6 * j.val + f.val := by
  simp only [certificateIndex, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply, finProdFinEquiv, Equiv.coe_fn_mk]
  ring

/-- The rectangle and the flat packer's word array carry precisely the same raw certificates. -/
def certificateEquiv (p k w : ℕ) : (Fin (p * k * 6) → BitString w) ≃ RawCertificate p k w :=
  ((certificateIndex p k).symm.arrowCongr (Equiv.refl (BitString w))).trans
    ((Equiv.curry _ _ _).trans ((Equiv.refl (Fin p)).arrowCongr (Equiv.curry _ _ _)))

/-- The packed physical memory of a particular rectangular bit certificate. -/
@[expose] def installCertificate {p k w : ℕ} (mem : ℕ → ℕ) (base : ℕ)
    (z : RawCertificate p k w) : ℕ → ℕ :=
  PackedWords.install mem base ((certificateEquiv p k w).symm z)

/-- Each six-word field is read by `RecordWords.decode` in `BitString.equivFin` order. -/
theorem installCertificate_read {p k w : ℕ} (mem : ℕ → ℕ) (base : ℕ) (z : RawCertificate p k w)
    (i : Fin p) (j : Fin k) (f : Fin 6) :
    installCertificate mem base z (base + i.val * (6 * k) + 6 * j.val + f.val) =
      (BitString.equivFin w (z i j f)).val := by
  let t := certificateIndex p k (i, j, f)
  have h : base + i.val * (6 * k) + 6 * j.val + f.val = base + t.val := by
    rw [show t.val = _ from certificateIndex_val i j f]
    omega
  rw [h, installCertificate, PackedWords.install_read]
  change (BitString.equivFin w (certificateEquiv p k w ((certificateEquiv p k w).symm z)
    i j f)).val = _
  rw [Equiv.apply_symm_apply]

/-- The packed certificate writer preserves every caller cell outside its certificate interval. -/
theorem installCertificate_outside {p k w : ℕ} (mem : ℕ → ℕ) (base : ℕ)
    (z : RawCertificate p k w) {a : ℕ} (h : a < base ∨ base + p * k * 6 ≤ a) :
    installCertificate mem base z a = mem a :=
  PackedWords.install_outside _ _ _ h

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords

end
