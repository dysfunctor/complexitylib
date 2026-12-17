/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WidthOnlyShrinkHistory

/-!
# Composing the weighted shrinking levels of one compressor block

A history chooses an actual joint expansion term at every shrinking node. Its
terminal graph still has the port bits reserved for refresh. The original
contraction is the sum of the terminal contractions. Every history satisfies
the iterated physical energy and maximum-width estimates.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry SixPartyLayout RotationMap PortRefresh Finset Compressor

/-- The default at the end of the list makes the first required degree uniform even
for a zero-length shrinking prefix. -/
theorem head_degree_list (f : ℕ → ℕ) (s : ℕ) :
    ((List.range s).map f).headD (f s) = f 0 := by
  cases s with
  | zero => rfl
  | succ s => rw [List.range_succ_eq_map]; rfl

/-- Successive physical degree estimates give the exact recursive degree list. -/
theorem admissible_degree_list {K : Type} (S : ShrinkGrid K) (ρ C : ℝ) (f : ℕ → ℕ) (s : ℕ)
    (step : ∀ i < s, let d := 2 ^ f i
                     let j := f (i + 1)
                     (∀ e, 0 < slotCount (2 ^ (2 * d + 1) * d) d (2 ^ j) e) ∧
                       BundleOrder.PhysicalBound S.rate S.allowance ρ C d j) :
    AdmissibleDegrees S ρ C (f s) ((List.range s).map f) := by
  induction s generalizing f with
  | zero => trivial
  | succ s ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    let tail := f ∘ Nat.succ
    change _ ∧ _ ∧ AdmissibleDegrees S ρ C (tail s) ((List.range s).map tail)
    have head : ((List.range s).map (f ∘ Nat.succ)).headD (f (s + 1)) = f (0 + 1) :=
      head_degree_list tail s
    have h := step 0 (Nat.zero_lt_succ s)
    refine ⟨?_, ?_, ih tail (fun i hi => step (i + 1) (by omega))⟩
    · rw [head]; exact h.1
    · rw [head]; exact h.2

/-- Refresh absorbs the sole remaining port coordinate after the shrinking prefix. -/
theorem finalBases_eq (p : ℕ) (js : List ℕ) (n : ℕ) :
    finalBases p js n = beforeRefresh js n * 2 ^ p := by
  induction js generalizing n with
  | nil => rfl
  | cons j js ih => exact ih _

variable {K D : Type} [Field K] {port d₀ pad suffix : ℕ}
    {ports : RotationMap (Fin (2 ^ port)) D} {slots : Slot D pad ≃ Fin d₀}

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
