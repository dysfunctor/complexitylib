/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGridExpansion
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyLayoutScore
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PayloadWidthCheck
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMapAdmission
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyEnergy

/-!
# Legal physical payload words for shrinking

A motif guess consists of eight payload lengths in supply order. Its legality uses a bounded
rectangle and one integer inequality. The signed slope is represented by a difference of two
natural numerators over a positive denominator. Every admitted summand has exactly one such row.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open SixPartyLayout

/-- Integer form of the demand energy. -/
def demandScore (old : Demand → ℕ) : ℕ := 3 * (old .ab) ^ 2 + (old .cd) ^ 2

/-- Cross-multiplied energy test with a signed rational slope and a natural allowance. -/
def energyCheck (pos neg den A : ℕ) (old : Demand → ℕ) (w : Supply → ℕ) : Bool :=
  decide (31 * den * (layoutScore true w + layoutScore false w) + 80 * neg * demandScore old ≤
    80 * pos * demandScore old + 80 * den * A)

private theorem supplyScore_eq (w : Supply → ℕ) :
    (∑ e, (w e : ℚ) ^ 2 / supplyMass e) =
      (31 / 80 : ℚ) * (layoutScore true w + layoutScore false w : ℕ) := by
  rw [sum_supply]
  norm_num [layoutScore, groupScore, supplyMass]
  ring

/-- The integer comparison is exactly the original admission predicate, for every slope
represented by the supplied signed numerator and positive denominator. -/
theorem energyCheck_eq (pos neg den A : ℕ) (hd : 0 < den) (old : Demand → ℕ) (w : Supply → ℕ) :
    energyCheck pos neg den A old w = admitsWidths (((pos : ℚ) - neg) / den) A old w := by
  unfold energyCheck admitsWidths
  rw [supplyScore_eq]
  congr 1
  apply propext
  let s := layoutScore true w + layoutScore false w
  let d := demandScore old
  have hd' : (0 : ℚ) < den := by exact_mod_cast hd
  change (31 * den * s + 80 * neg * d ≤ 80 * pos * d + 80 * den * A) ↔ _
  have castD : (d : ℚ) = 3 * (old .ab : ℚ) ^ 2 + (old .cd : ℚ) ^ 2 := by simp [d, demandScore]
  rw [← castD]
  change _ ↔ (31 / 80 : ℚ) * s ≤ ((pos : ℚ) - neg) / den * d + A
  calc
    _ ↔ (31 * (den : ℚ) * s + 80 * neg * d ≤ 80 * pos * d + 80 * den * A) := by
      exact_mod_cast Iff.rfl
    _ ↔ _ := by
      have normalize : ((pos : ℚ) - neg) / den * d + A =
          (((pos : ℚ) - neg) * d + A * den) / den := by field_simp
      rw [normalize, le_div_iff₀ hd']
      constructor <;> intro h <;> linarith only [h]

/-- The supply width represented by an eight-word payload row, including its selector header. -/
def announcedWidth (u power : ℕ) (words : Fin 8 → ℕ) (e : Supply) : ℕ :=
  u * power + words (NativeAdmission.supplyOrder.symm e)

/-- Legality of the physical eight-word representation of a guessed payload. -/
def LegalPayload (pos neg den A u power bound : ℕ) (old : Demand → ℕ) (words : Fin 8 → ℕ) : Prop :=
  (∀ j, words j ≤ u * bound) ∧ energyCheck pos neg den A old (announcedWidth u power words) = true

/-- Physical row guesses and the actual admitted payloads are in bijection. This includes
the all-zero guess whenever it passes admission, with no nonvanishing assumption on its entry. -/
def payloadWordsEquiv (pos neg den A u power bound : ℕ) (hd : 0 < den) (old : Demand → ℕ) :
    AdmittedPayload old (((pos : ℚ) - neg) / den) A u power bound ≃
      {words : Fin 8 → ℕ // LegalPayload pos neg den A u power bound old words} where
  toFun p := ⟨fun j => (p.val (NativeAdmission.supplyOrder j)).val, fun j =>
    Nat.le_of_lt_succ (p.val (NativeAdmission.supplyOrder j)).isLt, by
      rw [energyCheck_eq _ _ _ _ hd]
      have eq : announcedWidth u power (fun j => (p.val (NativeAdmission.supplyOrder j)).val) =
          fun e => u * power + (p.val e).val := by
        funext e
        simp [announcedWidth]
      rw [eq]
      exact p.property⟩
  invFun s := ⟨fun e => ⟨s.val (NativeAdmission.supplyOrder.symm e),
    Nat.lt_succ_of_le (s.property.1 _)⟩, by
    rw [← energyCheck_eq _ _ _ _ hd]; exact s.property.2⟩
  left_inv p := by
    apply Subtype.ext
    funext e
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
  right_inv s := by
    apply Subtype.ext
    change (fun j => s.val
      (NativeAdmission.supplyOrder.symm (NativeAdmission.supplyOrder j))) = s.val
    funext j
    rw [Equiv.symm_apply_apply]

end Cslib.Circuits.Frontier.ShrinkPacking
