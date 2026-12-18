/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Decode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Machine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime

/-!
# Framed self-simulation and universal decider extraction for `E` and `EXP`

Shared helpers for diagonal constructions in `E` and `EXP`
(`CslibFrontier.Computability.Complexity.Classes.Immune.Complete`,
`CslibFrontier.Computability.Complexity.Classes.EXP.Berman`):

* `Cslib.Complexity.simFramedSelf` simulates the machine whose description is delimited at the start
  of a bit word `w` on `w` itself for `N` steps, in polynomial time in `(|w|, N)`
  (`Cslib.Complexity.computableInPolyTime_simFramedSelf`).
* `Cslib.Complexity.exists_desc_of_mem_E` and `Cslib.Complexity.exists_desc_of_mem_EXP` extract a
  universal machine description and padded step bound for any language in `E enc` or `EXP enc`.

## Main definitions

* `Cslib.Complexity.simFramedSelf`: simulate the machine delimited at the start of `w` on `w` itself
  for `N` steps.

## Main results

* `Cslib.Complexity.computableInPolyTime_simFramedSelf`: polynomial-time computability of
  `simFramedSelf` in `(w, N)` with unary `N`.
* `Cslib.Complexity.exists_desc_of_mem_E`, `Cslib.Complexity.exists_desc_of_mem_EXP`: universal
  machine descriptions with padded step bounds for problems in `E enc` and `EXP enc`.
-/

public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- The run of the machine whose description is delimited at the start of `w` on `w` itself, for
`N` steps. -/
@[expose] noncomputable def simFramedSelf (w : List Bool) (N : ℕ) : List ℕ × Bool :=
  universal (decodeDesc (undelimit w), w.map eBit, N)

/-- `simFramedSelf` is computable in polynomial time when the step budget `N` is given in unary. -/
theorem computableInPolyTime_simFramedSelf :
    ComputableInPolyTime (fun p : List Bool × ℕ => simFramedSelf p.1 p.2)
      (encProd encBits encUnary) eOut := by
  unfold simFramedSelf
  have hunf : ComputableInPolyTime (fun p : List Bool × ℕ => undelimit p.1)
      (encProd encBits encUnary) encBits :=
    ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.fst encBits encUnary)
  fun_prop

/-- Extract a universal machine description `d`, characteristic function `g`, and polynomial
unary-clock parameters `k, c₁, c₂` for a problem `A ∈ E enc`: on every instance `a` whose encoding
has length at most `n`, running `d` for `c₁ * (2 ^ n) ^ k + c₂` steps halts with `[eBit (g a)]`. -/
theorem exists_desc_of_mem_E {α : Type} {enc : α ↪ List Bool} {A : Set α} (hA : A ∈ E enc) :
    ∃ (g : α → Bool) (d : Desc) (k c₁ c₂ : ℕ),
      (∀ a, a ∈ A ↔ g a = true) ∧
      ∀ n (a : α), (enc a).length ≤ n →
        universal (d, (enc a).map eBit, c₁ * (2 ^ n) ^ k + c₂) = ([eBit (g a)], true) := by
  obtain ⟨k, c₁, c₂, hdec⟩ := mem_E_iff.mp hA
  obtain ⟨g, ⟨_, State, _, tm, htm⟩, hg⟩ := decidableInTimeAndSpace_iff.mp hdec
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  refine ⟨g, desc eS eBit tm, k, c₁, c₂, hg, fun n a ha => ?_⟩
  have hle : c₁ * 2 ^ (k * (enc a).length) + c₂ ≤ c₁ * (2 ^ n) ^ k + c₂ := by
    rw [← pow_mul, mul_comm n k]
    gcongr
  obtain ⟨hhalt, hout⟩ := (htm a).runFrom_of_le hle
  simp only [Cfg.Halted] at hhalt
  rw [universal_desc, hout, hhalt]
  rfl

/-- Extract a universal machine description `d`, characteristic function `g`, and exponent/clock
parameters `k, c₁, c₂` for a problem `A ∈ EXP enc`: for every `K ≥ k`, every `n ≥ 1`, and every
instance `a` whose encoding has length at most `n`, running `d` for `c₁ * 2 ^ n ^ K + c₂` steps
halts with `[eBit (g a)]`. -/
theorem exists_desc_of_mem_EXP {α : Type} {enc : α ↪ List Bool} {A : Set α} (hA : A ∈ EXP enc) :
    ∃ (g : α → Bool) (d : Desc) (k c₁ c₂ : ℕ),
      (∀ a, a ∈ A ↔ g a = true) ∧
      ∀ {K : ℕ}, k ≤ K → ∀ n ≥ 1, ∀ (a : α), (enc a).length ≤ n →
        universal (d, (enc a).map eBit, c₁ * 2 ^ n ^ K + c₂) = ([eBit (g a)], true) := by
  obtain ⟨k, c₁, c₂, hdec⟩ := mem_EXP_iff.mp hA
  obtain ⟨g, ⟨_, State, _, tm, htm⟩, hg⟩ := decidableInTimeAndSpace_iff.mp hdec
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  refine ⟨g, desc eS eBit tm, k, c₁, c₂, hg, fun {K} hK n hn a ha => ?_⟩
  have hexp : (enc a).length ^ k ≤ n ^ K :=
    (Nat.pow_le_pow_left ha k).trans (Nat.pow_le_pow_right hn hK)
  have hle : c₁ * 2 ^ (enc a).length ^ k + c₂ ≤ c₁ * 2 ^ n ^ K + c₂ :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hexp)) _
  obtain ⟨hhalt, hout⟩ := (htm a).runFrom_of_le hle
  simp only [Cfg.Halted] at hhalt
  rw [universal_desc, hout, hhalt]
  rfl

end Cslib.Complexity
