/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalDirectoryFits

/-! # Static header fields and Cartier pin addresses -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM
open NativeBoundary

/-- The first four tiers of the diagonal layout are disjoint in address order. -/
theorem diagonal_layout_order (L : DiagonalLayout) :
    L.topPtr + L.W_pad ≤ L.adviceLen ∧ L.adviceLen ≤ L.mBase ∧ L.mBase ≤ L.tier3Base ∧
    L.tier3Base + 8 ≤ L.arenaBase ∧
    max L.entrySrc.source (max L.entrySrc.target L.entrySrc.exponent) + L.h + 3 ≤
      L.tier3Base + 8 := by
  simp only [DiagonalLayout.arenaBase, DiagonalLayout.recsBase, DiagonalLayout.laneBuf,
    DiagonalLayout.winBuf, DiagonalLayout.tier3Base, DiagonalLayout.startBase,
    DiagonalLayout.widthBase, DiagonalLayout.cBBase, DiagonalLayout.cABase, DiagonalLayout.mBase,
    DiagonalLayout.entrySrc, entrySources, DiagonalLayout.copyLayout,
    DescriptionCopy.Append.Layout.indexOutput, DescriptionCopy.Append.Layout.exponentOutput,
    DescriptionCopy.Append.Layout.descriptionWords, DiagonalLayout.dest, DiagonalLayout.base,
    DiagonalLayout.adviceLen, DiagonalLayout.storeLen, DiagonalLayout.seedBase]
  omega

/-- All fields of the packed verifier header are bounded by the arena and Cartier limits. -/
theorem diagonal_header_fits (L : DiagonalLayout)
    (w depth h digits oneCode q bits guesses sd u se : ℕ)
    (ho : 0 < L.outB) (hr : L.r ≤ h) (hd : digits ≤ w)
    (hOne : oneCode < L.Kcard) (hqcard : q ≤ L.Kcard)
    (hq : Fits w (2 ^ L.qDir)) (hh : Fits w (2 ^ h))
    (hsrc : Fits w (shiftedSource L.tier3Base depth + L.G))
    (ha : Fits w L.arenaBase)
    (hc : Fits w (L.tier3Base + bits + entryReservation guesses sd u se)) :
    Fits w L.cABase ∧ Fits w (L.Kcard * L.J) ∧ Fits w digits ∧ Fits w L.cBBase ∧
    Fits w L.guardBits ∧ Fits w (shiftedSource L.tier3Base depth) ∧ Fits w L.G ∧
    Fits w L.dirBase ∧ Fits w L.payBase ∧ Fits w L.widthBase ∧ Fits w L.startBase ∧
    Fits w L.E ∧ Fits w L.qDir ∧ Fits w L.Rc ∧ Fits w L.dest ∧
    Fits w L.tier3Base ∧ Fits w L.winBuf ∧ Fits w L.laneBuf ∧
    Fits w (L.recsBase + 12 * L.J) ∧ Fits w L.arenaBase ∧
    Fits w L.outB ∧ Fits w (2 ^ L.r) ∧ Fits w L.r ∧ Fits w (h - L.r) ∧
    Fits w (2 * L.deg) ∧ Fits w (L.Kcard * L.J) ∧ Fits w L.J ∧ Fits w L.Kcard ∧
    Fits w oneCode ∧ Fits w q ∧
    Fits w (L.tier3Base + bits) ∧
    Fits w (entryDecodeBase (L.tier3Base + bits) guesses) ∧
    Fits w sd ∧
    Fits w (entryRawBase (L.tier3Base + bits) guesses sd) ∧
    Fits w (entryEvalBase (L.tier3Base + bits) guesses
        sd u) ∧
    Fits w se := by
  have hj : 0 < L.J := Nat.mul_pos ho (Nat.two_pow_pos _)
  have hb : L.outB ≤ L.J := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have ht : 2 ^ L.r ≤ L.J := Nat.le_mul_of_pos_left _ ho
  have he : L.deg ≤ L.E :=
    (Nat.le_mul_of_pos_left L.deg ho).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have hk : L.Kcard ≤ L.Kcard * L.J := Nat.le_mul_of_pos_right _ hj
  have hq' : Fits w L.qDir := hq.of_le Nat.lt_two_pow_self.le
  have hh' : Fits w h := hh.of_le Nat.lt_two_pow_self.le
  have hd' : Fits w digits := hd.trans_lt Nat.lt_two_pow_self
  have hg : L.guardBits = L.G + L.E * L.qDir + L.Rc := rfl
  simp only [Fits, DiagonalLayout.arenaBase, DiagonalLayout.recsBase, DiagonalLayout.laneBuf,
    DiagonalLayout.winBuf, DiagonalLayout.tier3Base, DiagonalLayout.startBase,
    DiagonalLayout.widthBase, DiagonalLayout.payBase, DiagonalLayout.dirBase,
    DiagonalLayout.cBBase, DiagonalLayout.cABase, DiagonalLayout.mBase, hg,
    entryReservation, entryEvalBase, entryRawBase, entryDecodeBase] at ha hc hsrc hh' hq' hd' ⊢
  omega

/-- The bit pins read only the three column fields. The guessed pins address the packed bits. -/
theorem diagonal_pin_fits {ι : Type} {h c I M a b k w budget : ℕ}
    (L : DiagonalLayout) (param : ι ≃ Fin h) (axes : Option ι ≃ Fin c)
    (axis : Fin c → PublicTorusAxis) (fixed : PublicTorusEntry)
    (heq : L.h = h)
    (hi : I ≤ budget) (hm : M ≤ budget) (ha : a ≤ budget) (hf : Fits w (budget + 1))
    (har : Fits w L.arenaBase)
    (haddr : Fits w (L.tier3Base + TorusEntryInput.span c I M (Nat.clog 2 a))) :
    (∀ p ∈ TorusEntryInput.pins I M (Nat.clog 2 a)
        (TorusEntryInput.addresses param axes L.entrySrc),
      Fits w (BitFrame.Loop.entryTag p) ∧ Fits w (BitFrame.Loop.entryArg p)) ∧
    (∀ p ∈ ((TorusEntryAddresses.packed c I M (Nat.clog 2 a)
        L.tier3Base).layout axis b k).nativePins
        fixed torusReadOrDraw,
      Fits w (GuessFrame.Loop.pinTag p) ∧ Fits w (GuessFrame.Loop.pinArg p)) := by
  obtain ⟨_, _, _, hbuf, hsrc⟩ := diagonal_layout_order L
  rw [heq] at hsrc
  have hc : Nat.clog 2 a ≤ a := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  constructor
  · intro p hp
    obtain ⟨ht, hv⟩ := torusInputPins_bounds param axes L.entrySrc p hp
    exact ⟨har.of_le (ht.trans (hsrc.trans hbuf)), hf.of_le (hv.trans (by omega))⟩
  · intro p hp
    obtain ⟨ht, hv⟩ := nativePins_bounds L.tier3Base axis fixed p hp
    exact ⟨har.of_le (ht.trans (by omega)), haddr.of_le hv⟩

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
