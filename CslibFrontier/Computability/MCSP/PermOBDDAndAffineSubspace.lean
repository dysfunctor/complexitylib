/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.Basic
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.Bitmask
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.OBDDCharacterization
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.OBDDProgram
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.OBDDCanonicalize
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.OBDDWidthDP
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.OBDDNodeDP
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.AffineCharacterization
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.AffineDecider
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.LinearJuntaCharacterization
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.LinearJuntaDecider
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.ComplexityAndKt

/-!
# Polynomial-Time Word-RAM Algorithms for Unknown-Order OBDD, Affine-Subspace, and Linear-Junta MCSP

Umbrella module re-exporting deterministic polynomial-time (in truth-table length `N = 2 ^ n`)
Word-RAM decision procedures, `Complexity.P MCSP.encInstance` memberships, and constructive
`Cslib.Kolmogorov.levinKt` upper bounds for four restricted MCSP variants on total truth tables:

1. **Unknown-order 1-pass layered OBDD width MCSP (`PermOBDDWidthMCSP`)**: decided in
   `O((n + 1) * 3 ^ n)` Word-RAM instructions via bottom-up canonical subfunction hashing across
   all `3 ^ n` subcubes and subset dynamic programming (after Friedman–Supowit 1990 and
   Sieling–Wegener 1993).
2. **Unknown-order 1-pass reduced OBDD node-count MCSP (`PermOBDDReducedNodeMCSP`)**: decided in
   `O((n + 1) * 3 ^ n)` instructions over the same canonical subcube table, counting non-redundant
   Bryant decision nodes at each level without conflating layered width and reduced node count.
3. **Affine-subspace indicator MCSP (`AffineSubspaceMCSP`)**: decided in `O(2 ^ n) = O(N)`
   instructions (`UniformLinearTime`) via incremental coset doubling over `𝔽₂ⁿ`.
4. **Linear-junta dimension MCSP (`LinearJuntaDimMCSP`)**: decided in `O((n + 1) * 2 ^ n)`
   instructions via offset-unsigned in-place Fast Walsh–Hadamard Transform (`FWHT`) and incremental
   `𝔽₂` pivot elimination on the Walsh support, using the Fourier duality identity
   `invarianceSubspace f = orthogonal (span {γ | wht f γ ≠ 0})` [ODonnell2014].

## Submodules

* `PermOBDDAndAffineSubspace.Basic`: problem sets, Word-RAM input word encoding, and output
  register.
* `PermOBDDAndAffineSubspace.Bitmask`: Word-RAM input layout and bitmask / submask arithmetic.
* `PermOBDDAndAffineSubspace.OBDDCharacterization`: Myhill–Nerode characterization and subset-DP
  recurrences (`widthDP`, `nodeDP`).
* `PermOBDDAndAffineSubspace.OBDDProgram`: subcube semantics, 28-register OBDD Word-RAM programs,
  memory layout, `setupCode`, `dpDecisionCode`, and `initU0Code`.
* `PermOBDDAndAffineSubspace.OBDDCanonicalize`: Phase 1 bottom-up canonicalizer proof over all
  `3 ^ n` subcubes.
* `PermOBDDAndAffineSubspace.OBDDWidthDP`: Phase 2 layered-width DP proof and
  `permOBDDWidthCode_exec`.
* `PermOBDDAndAffineSubspace.OBDDNodeDP`: Phase 2 Bryant reduced-node DP proof and
  `permOBDDReducedNodeCode_exec`.
* `PermOBDDAndAffineSubspace.AffineCharacterization`: `𝔽₂` XOR bridge and affine-subspace rank
  characterizations.
* `PermOBDDAndAffineSubspace.AffineDecider`: `O(2 ^ n)` coset-doubling Word-RAM decider and
  `affineSubspaceCosetCode_exec`.
* `PermOBDDAndAffineSubspace.LinearJuntaCharacterization`: Walsh–Hadamard Fourier duality and
  lowest-bit `𝔽₂` pivot linear independence.
* `PermOBDDAndAffineSubspace.LinearJuntaDecider`: `O((n + 1) * 2 ^ n)` in-place FWHT + `𝔽₂`
  pivot Word-RAM decider (`linearJuntaFWHTCode_exec`).
* `PermOBDDAndAffineSubspace.ComplexityAndKt`: assembled Word-RAM decider theorems
  (`*_decidesInTime`,
  `affineSubspaceMCSP_uniformLinearTime`), Cook–Reckhow `Complexity.P` transfers, and constructive
  `levinKt` upper bounds.

## Implementation notes

Each pure characterization submodule (`Basic`, `OBDDCharacterization`, `AffineCharacterization`,
`LinearJuntaCharacterization`) is kept independent of Word-RAM execution proofs, and all loop
invariants and witness encodings are expressed via documented structures with named fields.

## References

* [S. A. Cook and R. A. Reckhow, *Time bounded random access machines*][CookReckhow1973]
* [V. Kabanets, J.-Y. Cai, *Circuit minimization problem*][KabanetsCai2000]
* [L. A. Levin, *Universal sequential search problems*][Levin1973]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [I. Wegener, *The Complexity of Boolean Functions*][Wegener1987]
-/
