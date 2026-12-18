/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Monotone.Clique.DepthLowerBound

set_option linter.privateModule false

/-!
# Ordinary-Import Tests for Monotone Clique Depth Lower Bounds

Exercises the randomized Karchmer–Wigderson reduction at the smallest nontrivial boundary
`(n, k) = (4, 3)`, monotone circuit depth bounds in both the lower (`k = n / 2`) and upper
(`k > n / 2`) regimes, and paired non-vacuity of the exponential monotone formula size lower bound
for `clique n k`.
-/

open Cslib Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Monotone Cslib.Communication

namespace CslibFrontierTests.CliqueMonotoneDepth

/-- One-sided `1 / 3`-error Set Disjointness reduction at the smallest nontrivial case
`(n, k) = (4, 3)` (`2 * 3 ≤ 4 + 2`, reducing `1`-bit `disjointness` with factor `1`). -/
example :
    PublicCoin.ecomplexityFun (1 / 3)
        (disjointness : BitString 1 → BitString 1 → Bool) ≤
      Protocol.ecomplexity ExceedsAt {x | clique 4 3 x = true} {y | clique 4 3 y = false} := by
  simpa using ecomplexityFun_disjointness_le_mul_ecomplexity_of_separates (n := 4) (k := 3)
    (by decide) (Clique.separates_clique (by decide)) 1

/-- Explicit nontrivial monotone circuit depth lower bound for half-size clique: on `n = 2 ^ 16`
vertices, every monotone circuit computing `clique (2 ^ 16) (2 ^ 15)` has depth at least `14`. -/
example (C : Circuit signature (edgeCount (2 ^ 16)) 1)
    (hC : C.Computes interpretation (single (clique (2 ^ 16) (2 ^ 15)))) :
    14 ≤ C.depth := by
  have h := le_mul_depth_circuit_clique_half_add (2 ^ 16) C (by simpa using hC)
  omega

/-- Explicit upper-regime (`k > n / 2`) monotone circuit depth bound via apex projection: on
`n = 3 * 2 ^ 15` vertices with `k = 2 ^ 16`, every monotone circuit computing `clique n k` has
depth at least `14`. -/
example (C : Circuit signature (edgeCount (3 * 2 ^ 15)) 1)
    (hC : C.Computes interpretation (single (clique (3 * 2 ^ 15) (2 ^ 16)))) :
    14 ≤ C.depth := by
  have h := min_le_mul_depth_circuit_clique_add (n := 3 * 2 ^ 15) (k := 2 ^ 16) (by decide) C hC
  omega

/-- Paired non-vacuity and exponential monotone formula size lower bound for half-size clique:
on `n = 2 ^ 17` vertices, there exists a monotone formula computing `clique (2 ^ 17) (2 ^ 16)`, and
every such formula has strictly more than `2 ^ 7` leaves and at least `2 ^ 7` gates. -/
example :
    (∃ F : Formula signature (edgeCount (2 ^ 17)),
      F.Computes interpretation (clique (2 ^ 17) (2 ^ 16))) ∧
    ∀ F : Formula signature (edgeCount (2 ^ 17)),
      F.Computes interpretation (clique (2 ^ 17) (2 ^ 16)) →
      2 ^ 7 < F.leafSize ∧ 2 ^ 7 ≤ F.size := by
  have hk1 : 2 ^ 16 ≤ 2 ^ 17 := by decide
  have hk2 : 2 ^ 12 + 2 < min (2 ^ 16) (2 ^ 17 - 2 ^ 16 + 2) := by decide
  obtain ⟨F, hF⟩ := exists_computes_of_monotone (f := clique (2 ^ 17) (2 ^ 16))
    (fun _ _ h => clique_le_clique h)
  refine ⟨⟨F, hF⟩, fun G hG => ?_⟩
  have h1 := two_pow_lt_leafSize_clique hk1 hk2 hG
  have h2 := two_pow_le_size_clique hk1 hk2 hG
  have heq : (min (2 ^ 16) (2 ^ 17 - 2 ^ 16 + 2) - (2 ^ 12 + 3)) / 2 ^ 13 = 7 := by decide
  rw [heq] at h1 h2
  exact ⟨h1, h2⟩

end CslibFrontierTests.CliqueMonotoneDepth
