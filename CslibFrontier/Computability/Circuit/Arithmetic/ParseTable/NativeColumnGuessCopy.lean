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

private theorem separate (i : Fin 32) (j : Fin 21) : checkBank i ≠ copyBank j := by
  intro h
  have hv : i.val = 32 + j.val := congrArg Fin.val h
  omega

private theorem initial_check (h b H L base : ℕ) (P : DescriptionCopy.Append.Layout)
    (mem : ℕ → ℕ) :
    (initial h b H L base P mem).comap checkBank =
      NativeColumnGuess.initial h b H L base mem := by
  apply Data.ext
  · funext i
    simp only [Data.comap_regs, initial, Fin.addCases_left]
  · rfl

private theorem initial_copy (h b H L base : ℕ) (P : DescriptionCopy.Append.Layout)
    (mem : ℕ → ℕ) :
    (initial h b H L base P mem).comap copyBank = DescriptionCopy.Append.initial P mem := by
  apply Data.ext
  · funext i
    simp only [Data.comap_regs, initial, Fin.addCases_right]
  · rfl

/-- Installing guesses does not change the verifier or copier registers. -/
theorem initial_replace_mem (h b H L base : ℕ) (P : DescriptionCopy.Append.Layout)
    (mem new : ℕ → ℕ) :
    (⟨(initial h b H L base P mem).regs, new⟩ : Data 53) = initial h b H L base P new := by
  have h := congrArg Data.regs (NativeColumnGuess.initial_replace_mem h b H L base mem new)
  apply Data.ext
  · simp only [initial]
    have hc : (DescriptionCopy.Append.initial P mem).regs =
        (DescriptionCopy.Append.initial P new).regs := rfl
    rw [h, hc]
  · rfl

/-- The verifier and copy layout initialize a bounded native register file. -/
theorem initial_bounded {w h b H L base reserved : ℕ} (P : DescriptionCopy.Append.Layout)
    (mem : ℕ → ℕ) (hm : ∀ j, Fits w (mem j)) (valid : P.Valid w reserved)
    (hfit : Fits w (base + words h)) (hH : Fits w (2 * H)) (hb : b ≤ 2 ^ w)
    (hbpos : 0 < b) (hL : Fits w L) :
    (initial h b H L base P mem).Bounded w := by
  have hs := NativeColumnGuess.initial_bounded mem hfit hH hb hbpos hL hm
  have hc := DescriptionCopy.Append.initial_bounded valid mem hm
  refine ⟨fun j => ?_, hm⟩
  refine Fin.addCases (m := 32) (n := 21)
    (motive := fun t => Fits w ((initial h b H L base P mem).regs t)) ?_ ?_ j
  · intro i
    simpa only [initial, Fin.addCases_left] using hs.1 i
  · intro i
    simpa only [initial, Fin.addCases_right] using hc.1 i

/-- Writing the finite-width raw frame preserves the word bound in every cell. -/
theorem loaded_bounded {w h : ℕ} (mem : ℕ → ℕ) (base : ℕ) (raw : Raw w h)
    (hmem : ∀ j, Fits w (mem j)) : ∀ j, Fits w (PackedWords.install mem base raw j) :=
  PackedWords.install_fits le_rfl mem base raw hmem

/-- One actual native program guesses, validates and copies the active input. -/
def program : WordRAM.Program .exact 61 :=
  (PackedWords.checked code).program (PackedWords.checkedOut verdict)

/-- Unweighted accepting count of completed canonical public slots. -/
noncomputable def traceCount (w h b H L base clock : ℕ) (P : DescriptionCopy.Append.Layout)
    (mem : ℕ → ℕ) : ℕ :=
  ∑ slots : Fin clock → Cslib.WordRAM.RegisterTrace.BinaryChoice.Slot w,
    (Cslib.WordRAM.RegisterTrace.BinaryChoice.replay w program clock slots
      (.running ⟨0, PackedWords.checkedInput w base (words h) (initial h b H L base P mem)⟩)).elim
        0 (fun c => c.accepts.toNat)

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
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [PackedWords.install_outside _ _ _ (Or.inl (by
      rw [description, List.length_append, List.length_ofFn] at hj
      omega))]
    exact hDesc j hj
  · intro j
    have eq := PackedWords.install_read mem base raw (Fin.castAdd h j)
    have hh : (indexBitsEquiv param (Equiv.refl _) w hH hb chosen.1).val = rawIndex raw := by
      exact congrArg Subtype.val ((indexBitsEquiv param (Equiv.refl _) w hH hb).apply_symm_apply
        ⟨rawIndex raw, hr.1⟩)
    change PackedWords.install mem base raw (base + j.val) =
      (Cslib.BitString.equivFin w (rawIndex raw j)).val at eq
    rw [← hh] at eq
    simpa only [indexBitsEquiv_apply] using eq
  · intro j
    have eq := PackedWords.install_read mem base raw (Fin.natAdd (h + 2) j)
    have hh : (exponentBitsEquiv L w hL chosen.2).val = rawExponents raw :=
      congrArg Subtype.val ((exponentBitsEquiv L w hL).apply_symm_apply ⟨rawExponents raw, hr.2⟩)
    change PackedWords.install mem base raw (base + (h + 2 + j.val)) =
      (Cslib.BitString.equivFin w (rawExponents raw j)).val at eq
    have eq' : PackedWords.install mem base raw (base + (h + 2) + j.val) =
        (Cslib.BitString.equivFin w (rawExponents raw j)).val := by
      simpa only [Nat.add_assoc] using eq
    rw [← hh] at eq'
    simpa only [dense, Equiv.apply_symm_apply, exponentBitsEquiv, Equiv.coe_fn_mk] using eq'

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
    have hp := valid.exponentBefore
    change base + (h + 2) + h ≤ dest at hp
    simpa only [words, Nat.add_assoc] using hp
  have hDst : Fits w (dest + reserved) := valid.end_fits
  have hfit : Fits w (base + words h) := hDst.of_le (by omega)
  have h1 : Fits w 1 := hfit.of_le (by unfold words; omega)
  have hbpos : 0 < b := Nat.zero_lt_of_lt target.2.isLt
  let x := initial h b H L base P loaded
  obtain ⟨c, hc, hcmem, hcv⟩ := NativeColumnGuess.exec (h := h) (b := b) (H := H)
    loaded hfit hbpos hL h1 hH hb (loaded_bounded mem base raw hm)
  let u := c.extend checkBank x
  have hcheck : ExecWithin w (NativeColumnGuess.code.rename checkBank) x u
      (NativeColumnGuess.ticks h) := by
    apply ExecWithin.rename (Fin.castAdd_injective 32 21)
    rw [initial_check]
    exact hc
  have hUmem : u.mem = loaded := hcmem
  have hz : u.regs zero = 0 :=
    (Data.extend_regs_of_notMem c x (by rintro ⟨j, hj⟩; exact separate j 3 hj)).trans rfl
  have hv₀ : u.regs verdict = c.regs NativeColumnGuess.verdict :=
    Data.extend_regs_of_eq (Fin.castAdd_injective 32 21) c x _ _ rfl
  have hv : u.regs verdict = (decide (RawValid b H L raw)).toNat := by
    rw [hv₀, hcv, NativeColumnGuess.valid_install]
    by_cases hr : RawValid b H L raw <;> simp [hr]
  by_cases hr : RawValid b H L raw
  · have hOne : u.regs verdict = 1 := by simpa only [hr, decide_true, Bool.toNat_true] using hv
    have hView : u.comap copyBank = DescriptionCopy.Append.initial P loaded := by
      apply Data.ext
      · funext j
        exact (Data.extend_regs_of_notMem c x (by
          rintro ⟨i, hi⟩
          exact separate i j hi)).trans (congrFun (congrArg Data.regs
            (initial_copy h b H L base P loaded)) j)
      · exact hUmem
    have input := source_image D param target src base mem raw hH hb hL hr hOld hDesc
    obtain ⟨y, hy, _, hp⟩ := NativeBoundary.exec D param target _ _ src base (base + (h + 2))
      dest loaded input valid (by omega) (loaded_bounded mem base raw hm)
    let z := y.extend copyBank u
    have hCopy : ExecWithin w (DescriptionCopy.Append.code.rename copyBank) u z
        (DescriptionCopy.Append.ticks P) :=
      ExecWithin.rename (Fin.natAdd_injective 21 32) (hView ▸ hy)
    have hCond : ¬(Cond.eq verdict zero).Holds u := by
      change ¬ u.regs verdict = u.regs zero
      rw [hOne, hz]
      decide
    have hStep := ExecWithin.branch_neg (pos := .op (.copy verdict verdict)) hCond hCopy
    have hRun : ExecWithin w code x z (ticks h P) :=
      (hcheck.seq hStep).mono (by unfold ticks; omega)
    have hR : z.regs verdict = u.regs verdict :=
      Data.extend_regs_of_notMem y u (by
        rintro ⟨j, hj⟩
        exact separate NativeColumnGuess.verdict j hj.symm)
    exact ⟨z, hRun, hR.trans hv, fun hn => (hn hr).elim, fun _ => hp⟩
  · have hZero : u.regs verdict = 0 := by simpa only [hr, decide_false, Bool.toNat_false] using hv
    have hCond : (Cond.eq verdict zero).Holds u := hZero.trans hz.symm
    have hStep := ExecWithin.branch_pos
      (neg := DescriptionCopy.Append.code.rename copyBank) hCond
      (ExecWithin.copy_self (B := .exact) (w := w) (d := verdict) (x := u))
    have hRun : ExecWithin w code x u (ticks h P) :=
      (hcheck.seq hStep).mono (by unfold ticks; omega)
    exact ⟨u, hRun, hv, fun _ => hUmem, fun hr' => (hr hr').elim⟩

/-- The native guessed-and-copied execution law retains its exact binary depth, so it
can run as one branch of a larger public dispatcher. -/
theorem law {reserved : ℕ} (D : Stored r dw) (param : ι ≃ Fin h)
    (target : Index ι (Fin b) H) (src base dest : ℕ) (mem : ℕ → ℕ)
    (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w)
    (valid : (layout D h src base dest).Valid w reserved) (hm : ∀ j, Fits w (mem j))
    (hOld : src + D.serialize.length + (h + 2) ≤ base)
    (hDesc : ∀ j < (description D param target).length,
      mem (src + j) = (description D param target)[j]?.getD 0) :
    let P := layout D h src base dest
    let setup := PackedWords.checkedInput w base (words h) (initial h b H L base P mem)
    let c := PackedWords.checked code
    let out := PackedWords.checkedOut verdict
    ExecRandLaw w c setup (fun y => y.regs out ≤ 1)
      (PackedWords.ticks w (words h) + ticks h P) (w * words h)
      (fun y => decide (y.regs out = 1))
      ((PMF.uniformOfFintype (Raw w h)).map fun raw => decide (RawValid b H L raw)) ∧
    AtDepth (w * words h) (codeComp w c setup) := by
  intro P setup c out
  have hEnd : base + words h ≤ dest := by
    have hp := valid.exponentBefore
    change base + (h + 2) + h ≤ dest at hp
    simpa only [words, Nat.add_assoc] using hp
  have hDst : Fits w (dest + reserved) := valid.end_fits
  have hfit : Fits w (base + words h) := hDst.of_le (by omega)
  let accept (raw : Raw w h) : Bool := decide (RawValid b H L raw)
  obtain ⟨he, hd⟩ := PackedWords.checked_exec code verdict w base (words h) (ticks h P)
    (initial h b H L base P mem) accept (fun _ => False) hfit (fun _ h => h.elim) (fun raw => by
      obtain ⟨y, hy, hv, _, _⟩ := verify D param target src base dest mem raw hH hb hL
        valid hm hOld hDesc
      refine ⟨y, ?_, hv, fun _ hFalse => hFalse.elim⟩
      change ExecWithin w code
        ⟨(initial h b H L base P mem).regs, PackedWords.install mem base raw⟩ y (ticks h P)
      rw [initial_replace_mem]
      exact hy)
  exact ⟨he.mono (fun _ h => h.1) le_rfl le_rfl, hd⟩

/-- At any sufficient clock the guessed-and-copied native description has exactly one
completed accepting path per valid boundary index and dense exponent. -/
theorem traceCount_eq {reserved clock : ℕ} (D : Stored r dw) (param : ι ≃ Fin h)
    (target : Index ι (Fin b) H) (src base dest : ℕ) (mem : ℕ → ℕ)
    (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w)
    (valid : (layout D h src base dest).Valid w reserved) (hm : ∀ j, Fits w (mem j))
    (hOld : src + D.serialize.length + (h + 2) ≤ base)
    (hDesc : ∀ j < (description D param target).length,
      mem (src + j) = (description D param target)[j]?.getD 0)
    (hclock : PackedWords.ticks w (words h) + ticks h (layout D h src base dest) + 1 ≤ clock) :
    traceCount w h b H L base clock (layout D h src base dest) mem =
      Nat.card (Index ι (Fin b) H × {m : Fin h → Fin (L + 1) // InDegree m}) := by
  let P := layout D h src base dest
  have hEnd : base + words h ≤ dest := by
    have hp := valid.exponentBefore
    change base + (h + 2) + h ≤ dest at hp
    simpa only [words, Nat.add_assoc] using hp
  have hDst : Fits w (dest + reserved) := valid.end_fits
  have hfit : Fits w (base + words h) := hDst.of_le (by omega)
  have h1 : Fits w 1 := hfit.of_le (by unfold words; omega)
  have hbpos : 0 < b := Nat.zero_lt_of_lt target.2.isLt
  let accept (raw : Raw w h) : Bool := decide (RawValid b H L raw)
  have hc := PackedWords.checked_completed_count code verdict w base (words h) (ticks h P) clock
    (initial h b H L base P mem) accept hfit h1
    (initial_bounded P mem hm valid hfit hH hb hbpos hL) hclock (fun raw => by
      obtain ⟨y, hy, hv, _, _⟩ := verify D param target src base dest mem raw hH hb hL
        valid hm hOld hDesc
      refine ⟨y, ?_, hv⟩
      change ExecWithin w code
        ⟨(initial h b H L base P mem).regs, PackedWords.install mem base raw⟩ y (ticks h P)
      rw [initial_replace_mem]
      exact hy) true
  unfold traceCount program
  refine hc.trans (Nat.card_congr ?_)
  apply Equiv.trans (e₂ := choicesEquiv param hH hb hL)
  exact Equiv.subtypeEquivRight fun _ => decide_eq_true_iff

end Source

end Cslib.Circuits.Arithmetic.ParseTable.NativeColumnGuessCopy

end
