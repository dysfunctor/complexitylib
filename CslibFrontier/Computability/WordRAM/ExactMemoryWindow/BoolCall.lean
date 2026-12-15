/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Cslib.Computability.Encoding.Basic
public import CslibFrontier.Computability.WordRAM.ExactMemoryWindow
import CslibFrontier.Computability.WordRAM.AdditiveExact
import CslibFrontier.Computability.WordRAM.Multiword.Exact.Core
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.Log

/-!
# Calling a polynomial-time Boolean evaluator in a scratch window

Place the framed binary input in a window at a runtime base address. The evaluator
first zeroes its own registers, so a caller may invoke it repeatedly without
clearing them; only the base register must hold the window's address. The address
temporary is unrestricted. The evaluator uses only this block of memory. The caller
can keep arbitrary data on either side, even when the physical word width exceeds
the simulated width.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.exists_exactWordRAM_bool_window` gives
  one callable exact-basis program with polynomial clock and window length.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

open Cslib Cslib.WordRAM

/-- A Boolean evaluator can operate inside a relocated memory window. Its answer is in
one register, and every memory cell outside the reserved block remains unchanged. -/
theorem exists_exactWordRAM_bool_window {α : Type*} {f : α → Bool} {enc : α ↪ List Bool}
    (h : ComputableInPolyTime f enc Cslib.Encoding.encBool) :
    ∃ (r : ℕ) (c : Code .exact (r + 2)) (out : Fin (r + 2)) (T L : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded L ∧
      ∀ a W b (x : Data (r + 2)),
        let n := (enc a).length
        let input := (enc a).map Bool.toNat
        b + L n ≤ 2 ^ W → x.regs ExactMemoryWindow.base = b →
        (∀ j < L n, x.mem (b + j) = (Data.init input : Data r).mem j) →
        ∃ y, ExecWithin W c x y (T n) ∧ y.regs out = (f a).toNat ∧
          ∀ j, j < b ∨ b + L n ≤ j → y.mem j = x.mem j := by
  obtain ⟨r, c, out, T, D, hc, hT, hD, hlen, run⟩ := h.exists_exactWordRAM_bool_code
  let width (n : ℕ) := Nat.clog 2 (D n + 2)
  let span (n : ℕ) := 2 ^ width n
  let scratch := (List.finRange r).map (Fin.castAdd 2)
  refine ⟨r, .seq (Multiword.Exact.clearCode scratch) (ExactMemoryWindow.compile c), out.castAdd 2,
    fun n => r + 2 * T n, span, (PolynomiallyBounded.const r).add
      ((PolynomiallyBounded.const 2).mul hT), ?_, ?_⟩
  · exact ((PolynomiallyBounded.const 2).mul (hD.add (.const 2))).mono_of_le fun n =>
      Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero _)
  · intro a W b x n input room base mem
    have capacity : D n + 2 ≤ span n := Nat.le_pow_clog Nat.one_lt_two _
    have big : Fits (width n) (D n) := show D n < span n by omega
    have init : InputFits (width n) input := by
      refine ⟨big.of_le ((List.length_map Bool.toNat).le.trans (hlen n)), ?_⟩
      intro v hv
      obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hv
      exact (Bool.toNat_le bit).trans_lt (show 1 < span n by omega)
    obtain ⟨z, hz, value⟩ := run a (width n) big
    obtain ⟨x', hclear, zero, sameMem, other⟩ := Multiword.Exact.exec_clearCode (w := W) scratch x
    have notBase : ExactMemoryWindow.base ∉ scratch := by
      simp only [scratch, List.mem_map, List.mem_finRange, true_and, not_exists]
      intro i h
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd] at this
      omega
    have matchInput : ExactMemoryWindow.Matches (width n) b (Data.init input) x' :=
      ⟨fun i => zero _ (List.mem_map_of_mem (List.mem_finRange i)),
        (other _ notBase).trans base, fun j hj => sameMem ▸ mem j hj⟩
    obtain ⟨y, hy, final, frame⟩ :=
      ExactMemoryWindow.execWithin hz hc (Data.Bounded.init init) matchInput room
    refine ⟨y, by simpa [scratch] using hclear.seq hy, (final.regs out).trans value, fun j hj => ?_⟩
    rw [frame j hj, sameMem]

end Turing.MultiTapeTM.ComputableInPolyTime
