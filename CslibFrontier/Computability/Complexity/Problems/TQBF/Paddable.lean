/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.TQBF
public import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.Paddable
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Paddability of `TQBF`

`TQBF` is paddable: conjoin on the left the closed tautology
`∀ v, v ∨ ¬v` (`Cslib.Complexity.TQBF.padGadget`), where `v` is the natural number whose
little-endian binary digits are `y ++ [true]`. The padding `y` is recovered in polynomial time from
the second token of the prefix token list (`Cslib.Complexity.TQBF.unpad`).

## Main definitions

* `Cslib.Complexity.TQBF.padGadget`: closed tautology carrying a bit string in its bound variable.
* `Cslib.Complexity.TQBF.pad`, `Cslib.Complexity.TQBF.unpad`: padding a quantified Boolean
  formula with a bit string, and reading the padding back.

## Main results

* `Cslib.Complexity.TQBF.unpad_pad`, `Cslib.Complexity.TQBF.pad_mem_TQBF_iff`: `unpad` inverts
  `pad` and padding preserves `TQBF` membership.
* `Cslib.Complexity.TQBF_paddable`: `TQBF` is paddable.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

namespace TQBF

/-- Closed tautology encoding the bit string `y` in its bound variable `ofBits (y ++ [true])`. -/
@[expose] def padGadget (y : List Bool) : QBF ℕ :=
  QBF.all (ofBits (y ++ [true]))
    (QBF.or (QBF.var (ofBits (y ++ [true]))) (QBF.not (QBF.var (ofBits (y ++ [true])))))

/-- Pad a quantified Boolean formula with `y` by conjoining a closed tautology on the left. -/
@[expose] def pad (φ : QBF ℕ) (y : List Bool) : QBF ℕ := QBF.and (padGadget y) φ

/-- Recover `y` from the second token (the universally quantified variable) of a padded formula. -/
@[expose] def unpad (φ : QBF ℕ) : List Bool := (φ.tokens.getD 1 (.top, 0)).2.bits.dropLast

/-- `unpad` inverts `pad` in the padding argument. -/
theorem unpad_pad (φ : QBF ℕ) (y : List Bool) : unpad (pad φ y) = y := by
  simp only [unpad, pad, padGadget, QBF.tokens, List.cons_append, List.getD_cons_succ,
    List.getD_cons_zero, bits_ofBits]
  rw [List.rdropWhile_concat_neg _ _ _ (by decide), List.dropLast_concat]

/-- Padding preserves membership in `TQBF`. -/
theorem pad_mem_TQBF_iff (φ : QBF ℕ) (y : List Bool) : pad φ y ∈ TQBF ↔ φ ∈ TQBF := by
  have hg_closed : (padGadget y).freeVars = ∅ := by simp [padGadget, QBF.freeVars]
  have hg_eval (σ : ℕ → Bool) : (padGadget y).eval σ = true := by
    simp [padGadget, QBF.eval]
  simp only [mem_TQBF, pad, QBF.Closed, QBF.freeVars, hg_closed, Finset.empty_union,
    QBF.eval, hg_eval, Bool.true_and]

private theorem computableInPolyTime_pad :
    ComputableInPolyTime (fun p : QBF ℕ × List Bool => pad p.1 p.2)
      (encProd encQBF encBits) encQBF := by
  have hv : ComputableInPolyTime (fun p : QBF ℕ × List Bool => ofBits (p.2 ++ [true]))
      (encProd encQBF encBits) encNat := by fun_prop
  have hg : ComputableInPolyTime (fun p : QBF ℕ × List Bool => padGadget p.2)
      (encProd encQBF encBits) encQBF :=
    computableInPolyTime_of_tokens
      (l := fun p => [(.all, ofBits (p.2 ++ [true])), (.or, 0),
        (.var, ofBits (p.2 ++ [true])), (.not, 0), (.var, ofBits (p.2 ++ [true]))])
      (by fun_prop) fun _ => rfl
  have h1 : ComputableInPolyTime (fun p : QBF ℕ × List Bool => p.1)
      (encProd encQBF encBits) encQBF := ComputableInPolyTime.fst encQBF encBits
  exact (computableInPolyTime_and hg h1).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_unpad :
    ComputableInPolyTime unpad encQBF encBits := by
  have htok : ComputableInPolyTime (fun φ : QBF ℕ => (φ.tokens.getD 1 (.top, 0)).2)
      encQBF encNat := by
    have h1 : ComputableInPolyTime (fun φ : QBF ℕ => φ.tokens.getD 1 (.top, 0))
        encQBF encToken := by fun_prop
    exact (ComputableInPolyTime.snd encKind encNat).comp h1
  have hbits : ComputableInPolyTime (fun φ : QBF ℕ => (φ.tokens.getD 1 (.top, 0)).2.bits)
      encQBF encBits := htok.of_enc_eq fun _ => rfl
  refine (ComputableInPolyTime.bitsTakeWithInput hbits
    (count := fun φ : QBF ℕ => (φ.tokens.getD 1 (.top, 0)).2.bits.length - 1)
    (by fun_prop)).of_enc_eq fun φ => ?_
  simp only [unpad, encBits_apply, List.dropLast_eq_take]

private example :
    unpad (pad QBF.top []) = [] ∧
    unpad (pad QBF.bot [true, false, true]) = [true, false, true] ∧
    pad QBF.top [false, true] ∈ TQBF ∧
    pad QBF.bot [false, true] ∉ TQBF := by
  simp only [mem_TQBF]
  decide

end TQBF

/-- **`TQBF` is paddable.** -/
theorem TQBF_paddable : Paddable encQBF TQBF :=
  ⟨TQBF.pad, TQBF.unpad, TQBF.computableInPolyTime_pad, TQBF.computableInPolyTime_unpad,
    TQBF.unpad_pad, TQBF.pad_mem_TQBF_iff⟩

end Cslib.Complexity
