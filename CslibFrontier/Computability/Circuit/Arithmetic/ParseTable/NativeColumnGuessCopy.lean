/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeColumnGuess
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# The validated guess and copy path

The fixed binary program guesses the actual native words, rejects malformed
indices or degree overflow, and copies the description only on a valid guess.
The old target row is outside the guessed and copied intervals.
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeColumnGuessCopy

open Cslib.WordRAM Cslib.WordRAM.GuessFrame Cslib.Probability CartierRow
open Cslib.WordRAM.RegisterTrace.BinaryChoice
open NativeBoundary
open NativeColumnGuess (Raw RawValid rawIndex rawExponents words choicesEquiv)

/-- The checker and copy occupy disjoint register banks. -/
abbrev checkBank : Fin 32 → Fin 53 := Fin.castAdd 21

/-- The 21-register native description copier. -/
abbrev copyBank : Fin 21 → Fin 53 := Fin.natAdd 32

/-- Result at the caller boundary, also the branch condition for the copy. -/
abbrev verdict : Fin 53 := checkBank NativeColumnGuess.verdict

/-- A zero held in the copy bank until the conditional copy begins. -/
abbrev zero : Fin 53 := copyBank 3

/-- A rejected guess exits without performing any copy. -/
def copyIfValid : Code .exact 53 :=
  .branch (.eq verdict zero) (.op (.copy verdict verdict))
    (DescriptionCopy.Append.code.rename copyBank)

/-- Validate the materialized raw words, followed by the conditional description copy. -/
def code : Code .exact 53 := .seq (NativeColumnGuess.code.rename checkBank) copyIfValid

/-- The copy arguments for adjacent index and exponent intervals at the guess base. -/
def layout {r w : ℕ} (D : Stored r w) (h source base dest : ℕ) :
    DescriptionCopy.Append.Layout :=
  NativeBoundary.layout D h source base (base + (h + 2)) dest

/-- The copy and checker registers are initialized from the same physical layout. -/
def initial (h b H L base : ℕ) (P : DescriptionCopy.Append.Layout) (mem : ℕ → ℕ) : Data 53 :=
  ⟨fun j => Fin.addCases (NativeColumnGuess.initial h b H L base mem).regs
    (DescriptionCopy.Append.initial P mem).regs j, mem⟩

/-- Deterministic continuation cost after writing the guesses. -/
def ticks (h : ℕ) (P : DescriptionCopy.Append.Layout) : ℕ :=
  NativeColumnGuess.ticks h + DescriptionCopy.Append.ticks P + 3

private theorem separate (i : Fin 32) (j : Fin 21) : checkBank i ≠ copyBank j :=
  Fin.ne_of_val_ne (by dsimp [checkBank, copyBank]; omega)

private theorem initial_check (h b H L base : ℕ) (P : DescriptionCopy.Append.Layout)
    (mem : ℕ → ℕ) :
    (initial h b H L base P mem).comap checkBank =
      NativeColumnGuess.initial h b H L base mem :=
  Data.ext (funext fun _ => by simp only [Data.comap_regs, initial, Fin.addCases_left]) rfl

private theorem initial_copy (h b H L base : ℕ) (P : DescriptionCopy.Append.Layout)
    (mem : ℕ → ℕ) :
    (initial h b H L base P mem).comap copyBank = DescriptionCopy.Append.initial P mem :=
  Data.ext (funext fun _ => by simp only [Data.comap_regs, initial, Fin.addCases_right]) rfl

/-- Installing guesses does not change the verifier or copier registers. -/
theorem initial_replace_mem (h b H L base : ℕ) (P : DescriptionCopy.Append.Layout)
    (mem new : ℕ → ℕ) :
    (⟨(initial h b H L base P mem).regs, new⟩ : Data 53) = initial h b H L base P new := by
  have h := congrArg Data.regs (NativeColumnGuess.initial_replace_mem h b H L base mem new)
  exact Data.ext (by simp only [initial]; rw [h]; rfl) rfl

/-- The verifier and copy layout initialize a bounded native register file. -/
theorem initial_bounded {w h b H L base reserved : ℕ} (P : DescriptionCopy.Append.Layout)
    (mem : ℕ → ℕ) (hm : ∀ j, Fits w (mem j)) (valid : P.Valid w reserved)
    (hfit : Fits w (base + words h)) (hH : Fits w (2 * H)) (hb : b ≤ 2 ^ w)
    (hbpos : 0 < b) (hL : Fits w L) :
    (initial h b H L base P mem).Bounded w :=
  ⟨Fin.addCases (m := 32) (n := 21)
      (motive := fun t => Fits w ((initial h b H L base P mem).regs t))
      (fun i => by simpa only [initial, Fin.addCases_left] using
        (NativeColumnGuess.initial_bounded mem hfit hH hb hbpos hL hm).1 i)
      (fun i => by simpa only [initial, Fin.addCases_right] using
        (DescriptionCopy.Append.initial_bounded valid mem hm).1 i), hm⟩

/-- Writing the finite-width raw frame preserves the word bound in every cell. -/
theorem loaded_bounded {w h : ℕ} (mem : ℕ → ℕ) (base : ℕ) (raw : Raw w h)
    (hmem : ∀ j, Fits w (mem j)) : ∀ j, Fits w (PackedWords.install mem base raw j) :=
  PackedWords.install_fits le_rfl mem base raw hmem

section Source

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r w dw h b H L : ℕ}

private theorem source_image (D : Stored r dw) (param : ι ≃ Fin h) (target : Index ι (Fin b) H)
    (src base : ℕ) (mem : ℕ → ℕ) (raw : Raw w h)
    (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w) (hr : RawValid b H L raw)
    (hOld : src + D.serialize.length + (h + 2) ≤ base)
    (hDesc : ∀ j < (description D param target).length,
      mem (src + j) = (description D param target)[j]?.getD 0) :
    let chosen := choicesEquiv param hH hb hL ⟨raw, hr⟩
    let dense := chosen.2.val
    SourceImage D param target chosen.1 (fun j => dense (param j)) src base (base + (h + 2))
      (PackedWords.install mem base raw) := by
  intro chosen dense
  refine ⟨fun j hj => by
      rw [PackedWords.install_outside _ _ _ (.inl (by
        rw [description, List.length_append, List.length_ofFn] at hj; omega))]
      exact hDesc j hj,
    fun j => by
      have eq : PackedWords.install mem base raw (base + j.val) =
          (Cslib.BitString.equivFin w (rawIndex raw j)).val :=
        PackedWords.install_read mem base raw (Fin.castAdd h j)
      have hh : (indexBitsEquiv param (Equiv.refl _) w hH hb chosen.1).val = rawIndex raw :=
        congrArg Subtype.val ((indexBitsEquiv param (Equiv.refl _) w hH hb).apply_symm_apply
          ⟨rawIndex raw, hr.1⟩)
      rw [← hh] at eq
      simpa only [indexBitsEquiv_apply] using eq,
    fun j => by
      have eq : PackedWords.install mem base raw (base + (h + 2) + j.val) =
          (Cslib.BitString.equivFin w (rawExponents raw j)).val := by
        simpa only [Fin.val_natAdd, Nat.add_assoc, rawExponents] using
          PackedWords.install_read mem base raw (Fin.natAdd (h + 2) j)
      have hh : (exponentBitsEquiv L w hL chosen.2).val = rawExponents raw :=
        congrArg Subtype.val ((exponentBitsEquiv L w hL).apply_symm_apply ⟨rawExponents raw, hr.2⟩)
      rw [← hh] at eq
      simpa only [dense, Equiv.apply_symm_apply, exponentBitsEquiv, Equiv.coe_fn_mk] using eq⟩

/-- Invalid arrays complete with zero. Valid arrays complete with the precise native
description for their uniquely decoded source index and exponent. -/
theorem verify {reserved : ℕ} (D : Stored r dw) (param : ι ≃ Fin h)
    (target : Index ι (Fin b) H) (src base dest : ℕ) (mem : ℕ → ℕ) (raw : Raw w h)
    (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w)
    (valid : (layout D h src base dest).Valid w reserved) (hm : ∀ j, Fits w (mem j))
    (hOld : src + D.serialize.length + (h + 2) ≤ base)
    (hDesc : ∀ j < (description D param target).length,
      mem (src + j) = (description D param target)[j]?.getD 0) :
    let P := layout D h src base dest
    let loaded := PackedWords.install mem base raw
    ∃ y, ExecWithin w code (initial h b H L base P loaded) y (ticks h P) ∧
      y.regs verdict = (decide (RawValid b H L raw)).toNat ∧
      ((¬ RawValid b H L raw) → y.mem = loaded) ∧
      ∀ hr : RawValid b H L raw,
        let chosen := choicesEquiv param hH hb hL ⟨raw, hr⟩
        let dense := chosen.2.val
        Prepared D param target chosen.1 (fun j => dense (param j)) P loaded y.mem := by
  intro P loaded
  have hEnd : base + words h ≤ dest := by
    have := valid.exponentBefore
    change base + (h + 2) + h ≤ dest at this
    unfold words
    omega
  have hDst : Fits w (dest + reserved) := valid.end_fits
  have hfit : Fits w (base + words h) := hDst.of_le (by omega)
  let x := initial h b H L base P loaded
  obtain ⟨c, hc, hcmem, hcv⟩ := NativeColumnGuess.exec (h := h) (b := b) (H := H) loaded hfit
    (Nat.zero_lt_of_lt target.2.isLt) hL (hfit.of_le (by unfold words; omega)) hH hb
    (loaded_bounded mem base raw hm)
  let u := c.extend checkBank x
  have hcheck : ExecWithin w (NativeColumnGuess.code.rename checkBank) x u
      (NativeColumnGuess.ticks h) :=
    ExecWithin.rename (Fin.castAdd_injective 32 21) (initial_check h b H L base P loaded ▸ hc)
  have hz : u.regs zero = 0 :=
    (Data.extend_regs_of_notMem c x (by rintro ⟨j, hj⟩; exact separate j 3 hj)).trans rfl
  have hv : u.regs verdict = (decide (RawValid b H L raw)).toNat := by
    rw [Data.extend_regs_of_eq (Fin.castAdd_injective 32 21) c x _ _ rfl, hcv,
      NativeColumnGuess.valid_install]
    by_cases hr : RawValid b H L raw <;> simp [hr]
  by_cases hr : RawValid b H L raw
  · have hView : u.comap copyBank = DescriptionCopy.Append.initial P loaded :=
      Data.ext (funext fun j => (Data.extend_regs_of_notMem c x
        (by rintro ⟨i, hi⟩; exact separate i j hi)).trans
        (congrFun (congrArg Data.regs (initial_copy h b H L base P loaded)) j)) hcmem
    obtain ⟨y, hy, _, hp⟩ := NativeBoundary.exec D param target _ _ src base (base + (h + 2))
      dest loaded (source_image D param target src base mem raw hH hb hL hr hOld hDesc)
      valid (by omega) (loaded_bounded mem base raw hm)
    let z := y.extend copyBank u
    exact ⟨z, (hcheck.seq (ExecWithin.branch_neg
        (by change ¬ u.regs verdict = u.regs zero; simp [hv, hr, hz])
        (ExecWithin.rename (Fin.natAdd_injective 21 32) (hView ▸ hy)))).mono
        (by dsimp only [P, layout, ticks]; omega),
      (Data.extend_regs_of_notMem y u (by rintro ⟨j, hj⟩; exact separate _ j hj.symm)).trans hv,
      fun hn => (hn hr).elim, fun _ => hp⟩
  · exact ⟨u, (hcheck.seq (ExecWithin.branch_pos
        (by change u.regs verdict = u.regs zero; simp [hv, hr, hz])
        (ExecWithin.copy_self (B := .exact) (w := w) (d := verdict) (x := u)))).mono
        (by unfold ticks; omega),
      hv, fun _ => hcmem, fun hr' => (hr hr').elim⟩

end Source

end Cslib.Circuits.Arithmetic.ParseTable.NativeColumnGuessCopy

end
