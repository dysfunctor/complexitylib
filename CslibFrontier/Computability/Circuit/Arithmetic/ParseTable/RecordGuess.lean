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
def certificateEquiv (p k w : ℕ) : (Fin (p * k * 6) → BitString w) ≃ RawCertificate p k w where
  toFun b i j f := b (certificateIndex p k (i, j, f))
  invFun z t :=
    let ijf := (certificateIndex p k).symm t
    z ijf.1 ijf.2.1 ijf.2.2
  left_inv b := by
    funext t
    change b (certificateIndex p k ((certificateIndex p k).symm t)) = b t
    rw [Equiv.apply_symm_apply]
  right_inv z := by
    funext i j f
    simp only [Equiv.symm_apply_apply]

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

/-- The native writer covers all literal rectangles at the same exact binary depth. -/
theorem certificate_exec (p k w base : ℕ) (mem : ℕ → ℕ) (hfit : Fits w (base + p * k * 6)) :
    ExecRandLaw w PackedWords.code (PackedWords.initial w base (p * k * 6) mem)
      (fun y => ∀ j, j < base ∨ base + p * k * 6 ≤ j → y.mem j = mem j)
      (PackedWords.ticks w (p * k * 6)) (w * (p * k * 6)) (·.mem)
      ((PMF.uniformOfFintype (RawCertificate p k w)).map (installCertificate mem base)) ∧
    AtDepth (w * (p * k * 6)) (codeComp w PackedWords.code
      (PackedWords.initial w base (p * k * 6) mem)) := by
  obtain ⟨h, hd⟩ := PackedWords.exec w base (p * k * 6) mem hfit
  refine ⟨h.congr_law ?_, hd⟩
  rw [← PMF.uniformOfFintype_map_equiv (certificateEquiv p k w), PMF.map_comp]
  apply congrArg ((PMF.uniformOfFintype (Fin (p * k * 6) → BitString w)).map)
  funext bits
  simp only [Function.comp_apply, installCertificate, Equiv.symm_apply_apply]

/-- Rectangular certificate reindexing also preserves every Boolean verifier fiber. -/
def certificateFiberEquiv (p k w : ℕ) (accept : RawCertificate p k w → Bool) (wanted : Bool) :
    {bits : Fin (p * k * 6) → BitString w // accept (certificateEquiv p k w bits) = wanted} ≃
      {z : RawCertificate p k w // accept z = wanted} :=
  (certificateEquiv p k w).subtypeEquiv (fun _ => Iff.rfl)

/-- At any adequate clock the fully checked public-slot count equals the number of literal raw
certificates with the specified verifier result, including the completed rejections. -/
theorem completed_certificate_count {r p k : ℕ} (verify : Code .exact r) (out : Fin r)
    (w base T clock : ℕ) (x : Data r) (accept : RawCertificate p k w → Bool)
    (hfit : Fits w (base + p * k * 6)) (h₁ : Fits w 1) (hx : x.Bounded w)
    (hclock : PackedWords.ticks w (p * k * 6) + T + 1 ≤ clock)
    (hcheck : ∀ z, ∃ y, ExecWithin w verify ⟨x.regs, installCertificate x.mem base z⟩ y T ∧
      y.regs out = (accept z).toNat) (wanted : Bool) :
    (∑ slots : Fin clock → Slot w,
      (replay w ((PackedWords.checked verify).program (PackedWords.checkedOut out)) clock slots
        (.running ⟨0, PackedWords.checkedInput w base (p * k * 6) x⟩)).elim 0
        (fun c => (decide (c.accepts = wanted)).toNat)) =
      Nat.card {z // accept z = wanted} := by
  have hh (bits : Fin (p * k * 6) → BitString w) :
      installCertificate x.mem base (certificateEquiv p k w bits) =
        PackedWords.install x.mem base bits := by
    rw [installCertificate, Equiv.symm_apply_apply]
  have hc := PackedWords.checked_completed_count verify out w base (p * k * 6) T clock x
    (fun bits => accept (certificateEquiv p k w bits)) hfit h₁ hx hclock
    (fun bits => by rw [← hh]; exact hcheck (certificateEquiv p k w bits)) wanted
  exact hc.trans (Nat.card_congr (certificateFiberEquiv p k w accept wanted))

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords

end
