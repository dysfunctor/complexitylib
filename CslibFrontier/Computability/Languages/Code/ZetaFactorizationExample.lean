/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.OmegaCodes
import CslibFrontier.Foundations.Data.OmegaSequence.Flatten

/-!
# A bi-infinite word with infinitely many factorizations

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §2, Example 2.1 and Fig. 2.3,
p. 521] take `w = 010` and the bi-infinite word `v = [φ] = ⋯010010010⋯`, the concatenation of
the constant factorization `φ(j) = w` over `Y = {w}`. Over `Y' = {w, ww}` the word `v` has
infinitely many non-equivalent factorizations; for example `φ'` with `φ'(2i) = ww` and
`φ'(2i + 1) = w`.

This module formalizes the claim with `Cslib.Language.zetaFactorizations`, whose members are
factorizations up to a shift of positions, and with equivalence of factorizations read as a
shift of the indices, as in `Cslib.Language.IsZetaCode`. The factorization placing `ww` at the
indices divisible by `n + 1` and `w` elsewhere is a factorization of `v` for every `n`, and
no two of them are equivalent (`exists_pairwise_inequiv_zetaFactorizations_zeroOneZero`); the
case `n = 1` is the source's `φ'`.

## Main results

* `Cslib.Language.exists_pairwise_inequiv_zetaFactorizations_zeroOneZero`: Example 2.1. The
  factorizations are sequences of powers of `w`, and the concatenation of any bi-infinite
  sequence of nonempty powers of one word `v` is `⋯vvv⋯`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open Cslib.ωSequence

variable {α : Type*} [Inhabited α]

/-- A bi-infinite sequence of nonempty powers `v^{c i}` of one word `v` has the same
concatenation as the constant sequence `⋯vvv⋯`, with `φ 0` and `v` both starting at
position `0`. -/
private theorem zetaFlatten_eq_of_forall_eq_flatten_replicate {v : List α} {φ : ℤ → List α}
    {c : ℤ → ℕ} (hc : ∀ i, c i ≠ 0)
    (hφ : ∀ i, φ i = (List.replicate (c i) v).flatten) :
    zetaFlatten φ = zetaFlatten fun _ => v := by
  funext i
  cases i with
  | ofNat n =>
    change (⟨fun k => φ k⟩ : ωSequence (List α)).flatten n =
      (⟨fun _ => v⟩ : ωSequence (List α)).flatten n
    rw [flatten_eq_flatten_const_of_forall_eq_flatten_replicate (fun k => hc k) (fun k => hφ k)]
    rfl
  | negSucc n =>
    change (⟨fun k => (φ (.negSucc k)).reverse⟩ : ωSequence (List α)).flatten n =
      (⟨fun _ => v.reverse⟩ : ωSequence (List α)).flatten n
    rw [flatten_eq_flatten_const_of_forall_eq_flatten_replicate (fun k => hc (.negSucc k))
      (fun k => ?_)]
    · rfl
    · change (φ (.negSucc k)).reverse = _
      simp [hφ, List.reverse_flatten, List.map_replicate, List.reverse_replicate]

/-- **[JurgensenKonstantinidis1997, Example 2.1 and Fig. 2.3, p. 521]** With `w = 010`, the
bi-infinite word `v = ⋯010010010⋯` has infinitely many non-equivalent factorizations over
`{w, ww}`: for each `n`, the sequence with `ww` at the indices divisible by `n + 1` and `w`
elsewhere is a factorization of `v`, and no two of these sequences differ by a shift of the
indices. For `n = 1` this is the source's `φ'`. -/
theorem exists_pairwise_inequiv_zetaFactorizations_zeroOneZero :
    ∃ f : ℕ → ℤ → List Bool,
      (∀ n, f n ∈ zetaFactorizations
        {[false, true, false], [false, true, false, false, true, false]}
        (zetaFlatten fun _ => [false, true, false])) ∧
      ∀ n m, (∃ k : ℤ, ∀ i, f n i = f m (k + i)) → n = m := by
  set w : List Bool := [false, true, false]
  set ww : List Bool := [false, true, false, false, true, false]
  let f : ℕ → ℤ → List Bool := fun n i => if ((n : ℤ) + 1) ∣ i then ww else w
  have hf : ∀ n i, f n i = ww ↔ ((n : ℤ) + 1) ∣ i := fun n i => by
    simp only [f]
    split_ifs with h <;> simp [h, w, ww]
  refine ⟨f, fun n => ⟨fun i => ?_, 0, fun i => ?_⟩, fun n m ⟨k, hk⟩ => ?_⟩
  · simp only [f]
    split_ifs <;> simp [w, ww]
  · rw [zero_add, zetaFlatten_eq_of_forall_eq_flatten_replicate (v := w)
      (c := fun i => if ((n : ℤ) + 1) ∣ i then 2 else 1) (fun i => by split_ifs <;> simp)
      (fun i => by simp only [f]; split_ifs <;> simp [w, ww])]
  · have hk0 : ((m : ℤ) + 1) ∣ k := by
      rw [← hf, ← add_zero k, ← hk, hf]
      exact Int.dvd_zero _
    have h₁ : ((n : ℤ) + 1) ∣ (m + 1) := by
      rw [← hf, hk, hf]
      exact Int.dvd_add hk0 (Int.dvd_refl _)
    have h₂ : ((m : ℤ) + 1) ∣ (n + 1) := by
      have := (hf m _).mp ((hk (n + 1)).symm.trans ((hf n _).mpr (Int.dvd_refl _)))
      exact (Int.dvd_add_right hk0).mp this
    exact_mod_cast add_right_cancel (Int.dvd_antisymm (by omega) (by omega) h₁ h₂)

end Cslib.Language
