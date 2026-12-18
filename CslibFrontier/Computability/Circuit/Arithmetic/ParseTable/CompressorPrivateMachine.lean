/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Turing.Overhead
public import CslibFrontier.Computability.WordRAM.NativeDegree
public import CslibFrontier.Computability.WordRAM.Realization.Program
public import CslibFrontier.Computability.WordRAM.Turing.ExactOverhead

/-!
# Fixed processor for the physical six-party local job

The fixed simulation of an exact private processor, read at the padded clock `n ^ 20` under the
quadratic dimensions and degree-eighteen preparation of the physical local job.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeRawLocalJob

open Cslib.WordRAM Turing.MultiTapeTM

/-- Admission preparation up to degree eighteen and private RAM dimensions at most
quadratic are enough for the prescribed private clock after a fixed threshold. -/
theorem privateClock_bound {C n cells w steps setup : ℕ}
    (hn : 1 ≤ n) (hC : 56 * C ≤ n)
    (hCells : cells ≤ n ^ 2) (hSteps : steps ≤ n ^ 2)
    (hWidth : w + 1 ≤ n) (hSetup : setup ≤ n ^ 18) :
    C * (setup + (steps + 1) * (((cells + steps + 1) * (w + 1)) ^ 3) + 1) ≤ n ^ 20 := by
  have hOne : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hSides : cells + steps + 1 ≤ 3 * n ^ 2 := by omega
  have hR : (cells + steps + 1) * (w + 1) ≤ 3 * n ^ 3 := by
    calc
      _ ≤ (3 * n ^ 2) * n := Nat.mul_le_mul hSides hWidth
      _ = _ := by ring
  have hCost : (steps + 1) * (((cells + steps + 1) * (w + 1)) ^ 3) ≤
      54 * n ^ 11 := by
    calc
      _ ≤ (2 * n ^ 2) * (3 * n ^ 3) ^ 3 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hR _)
      _ = _ := by ring
  have hPower : n ^ 11 ≤ n ^ 18 := Nat.pow_le_pow_right (by omega) (by decide)
  have hOne' : 1 ≤ n ^ 18 := Nat.one_le_pow _ _ (by omega)
  have hTotal : setup + (steps + 1) * (((cells + steps + 1) * (w + 1)) ^ 3) + 1 ≤
      56 * n ^ 18 := by omega
  calc
    _ ≤ C * (56 * n ^ 18) := Nat.mul_le_mul_left _ hTotal
    _ = (56 * C) * n ^ 18 := by ring
    _ ≤ n * n ^ 18 := Nat.mul_le_mul_right _ hC
    _ = n ^ 19 := by ring
    _ ≤ n ^ 20 := Nat.pow_le_pow_right (by omega) (by decide)

/-- Simulate an exact private processor whose request contains a unary width, a binary time
allowance, and a frame. The frame's words are computed within time `O(|f| + cost f)`. -/
theorem exists_framed_privateClock {r : ℕ} (program : WordRAM.Program .exact r)
    {Frame : Type} (encFrame : Frame ↪ List Bool) (words : Frame → List ℕ) (cost : Frame → ℕ)
    {space : Frame → ℕ} (hwords : ComputableInOWithOutput words encFrame (encList encNat)
      (fun f => (encFrame f).length + cost f) space) :
    let request := encProd encUnary (encProd encNat encFrame)
    ∃ (n₀ tapes : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM tapes Bool Q),
      ∀ n w T f value, n₀ ≤ n → InputFits w (words f) →
        (∃ t ≤ T, Executes w program (.init (words f)) value t) →
        (words f).length ≤ n ^ 2 → T ≤ n ^ 2 → w + 1 ≤ n →
        4 * (request (w, T, f)).length + cost f ≤ n ^ 18 →
        let last := tm.runFrom (tm.initCfg (request (w, T, f))) (n ^ 20)
        last.Halted ∧ last.output = encNat value := by
  obtain ⟨C, k, Q, hQ, tm, run⟩ :=
    WordRAM.Program.exists_clocked_tm_of_executes_exact program encFrame words cost hwords
  exact ⟨56 * C + 1, k, Q, hQ, tm, fun n w T f value hn hfits hrun hc ht hw hsetup =>
    run w T f value _ hfits hrun (privateClock_bound (by omega) (by omega) hc ht hw (by omega))⟩

end Cslib.Circuits.Frontier.SixPartyLayout.NativeRawLocalJob

end
