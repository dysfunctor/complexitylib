/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Preliminaries
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.ZeroTriangle
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Conv3Sum

/-!
# Subcubic Zero-Weight Triangle and Subquadratic Convolution-3SUM

Umbrella module re-exporting the deterministic (`IsRandFree`, `¬ReadsWidth`), standard-basis
(`Cslib.WordRAM.Basis.standard`) Word-RAM solvers for integer Zero-Weight Triangle and
Convolution-3SUM.

Every integer input admits a sufficiently wide word. At **fixed** width `W`, the certificates
reserve space for intermediate arithmetic and addresses. Triangle requires
`W ≥ 6 * ⌈log₂(t + 2)⌉` and all weight magnitudes below `2 ^ (W - 4)`. Convolution requires
`W ≥ max 8 (6 * ⌈log₂(n + 2)⌉)` and all magnitudes below `2 ^ (W - 6)`.
Fitting the encoded input alone does not guarantee these conditions.

The algorithms scan the actual maximum magnitude `M` and use shifted signed arithmetic
(`shiftSigned M z = z + M`). The geometric dominance divide-and-conquer of [Chan2008] operates
on middle-vertex slabs of width `chanSlabSize t = max 1 (b / (3 * Nat.log 2 (b + 2)))`, where
`b = Nat.log 2 (t + 2)`. Both logarithms and the division round down.

## Sub-module architecture

* `Preliminaries`: problem instances (`ZeroTriangleInstance`), flat `Signed.encode` encodings,
  unrestricted admissibility (`ZeroTriangleInstance.Admissible`, `conv3SumAdmissible`), slab width
  `chanSlabSize`, shifted signed arithmetic, and pure Fisher–Yates permutation decoding.
* `Primitives`: reusable Word-RAM building blocks (`decodeShiftCode`, `scanMaxMagCode`),
  the 44-register bank `ChanDomReg`, `computeChanSlabSizeCode`, `fillRangeLoop`, and `fyDecodeCode`.
* `BaseCaseBSearch`: matrix memory invariant (`MatrixMem`, `MatrixBasesBefore`) and `O(log ds)`
  monotone shifted-sum binary search (`baseCaseBSearchCode`).
* `CoordSort`: scratch-memory layout offsets (`chanKeyBase`..`chanStackBase`), unsigned
  dominance coordinate key `domCoordKey`, and `MergeSort`-backed coordinate sorting
  (`buildCoordKeysAndSortCode`).
* `DomDfsCode`, `DomDfsInvariant`, `DomDfsStep`: dominance recursion potential `domPot`,
  explicit-stack DFS instructions, ghost-stack invariants and midpoint-split algebra, and full
  potential-amortized DFS loop verification.
* `SlabLoop`: naive `O(t^2)` slab-1 fallback, `ds!`-permutation loop, unique-permutation
  partition bound, and per-slab `O(t^2 log d)` verification (`exec_chanDomSlabStep`).
* `ZeroTriangle`: real-analytic logarithmic bounds, reusable 44-register Zero-Weight Triangle
  subroutine (`chanDomZeroTriangleSub`), and headline `O(t^3 (log log t)^2 / log t)` / `o(t^3)`
  theorems (`chanDomZeroTriangleProgram_decidesInTime`, `chanDomZeroTriangleSteps_le_div_log`,
  `tendsto_chanDomZeroTriangleSteps_div_cube_zero`, `uniformDecidableInO_chanDomZeroTriangle`).
* `Conv3Sum`: 52-register reduction from one-array Convolution-3SUM to `2 * (⌊√N⌋ + 1)`
  Zero-Weight Triangle calls and headline `O(n^2 (log log n)^2 / log n)` / `o(n^2)` theorems
  (`unrestrictedConv3SumProgram_decidesInTime`, `unrestrictedConv3SumSteps_le_div_log`,
  `tendsto_unrestrictedConv3SumSteps_div_sq_zero`, `uniformDecidableInO_unrestrictedConv3Sum`).

## Implementation notes

This umbrella exposes the full public API of `Preliminaries`, `ZeroTriangle`, and `Conv3Sum`
under the original `Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad` namespace so existing
entry points and tests require no import changes, while internal Word-RAM building blocks remain
organized in focused sub-modules.

## References

* [T. M. Chan, *All-Pairs Shortest Paths with Real Weights in O(n³ / log n) Time*][Chan2008]
* [V. Vassilevska Williams and R. Williams, *Finding, Minimizing, and Counting Weighted
  Subgraphs*][VassilevskaWilliamsWilliams2013]
-/
