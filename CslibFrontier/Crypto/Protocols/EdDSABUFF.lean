/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.EdDSABUFF.Taxonomy
public import CslibFrontier.Crypto.Protocols.EdDSABUFF.Security
public import CslibFrontier.Crypto.Protocols.EdDSABUFF.Strong

/-!
# RFC 8032 Ed25519 Cofactor Taxonomy and Prime-Order Key-Prefixed Schnorr BUFF / ROM Security

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Protocols.EdDSABUFF.Taxonomy`: RFC 8032 Ed25519 cofactored vs. cofactorless
  verification taxonomy, canonical vs. non-canonical `S` and small-order key checks, and explicit
  defensive counterexamples (torsion-`R` and torsion-`A` verification divergence, `S + L`
  malleability, and small-order key MBS and malicious-key CEO/DEO collapse, distinct from
  honest-key CEO/DEO).
* `CslibFrontier.Crypto.Protocols.EdDSABUFF.Security`: asymptotic uniform strict-PPT EUF-CMA for
  randomized prime-order key-prefixed Schnorr (`eddsaNativeROMScheme` over any
  `DecodablePrimeOrderGroupFamily`, with nonzero key and nonce generation, canonical nonzero
  secret-key validation `eddsaSecretKeyValid`, subgroup-validated non-identity key and commitment
  canonical verifier `eddsaVerifyBits`, framed hash `encEdDSAHashQuery (R, pk, msg)`, and no
  `2 ^ width n ≤ q` cap) under `PrimeOrderGroupFamily.DiscreteLog`, completeness
  (`eddsaNativeROMScheme_correct`, `eddsaTypedROMScheme_correct`), algebraic verification bridge
  from `Taxonomy.verifyStrict` to `(ed25519SubgroupROMScheme _).verify`, concrete BUFF ROM bounds
  (`MBS`, `CEO`, `DEO`, `NR`) invoking `eddsaTypedROMScheme.verify` directly, and the
  missing-`pk`-in-hash plain-Schnorr DEO counterexample.
* `CslibFrontier.Crypto.Protocols.EdDSABUFF.Strong`: asymptotic uniform strict-PPT `SUF-CMA`
  security of `eddsaNativeROMScheme` (`sufCma_eddsaNativeROMScheme`, without a `2 ^ width n ≤ q`
  cap) under `PrimeOrderGroupFamily.DiscreteLog` via `schnorrSufForkingAdversary`.

## Scope

While `Taxonomy` formalizes the concrete RFC 8032 Ed25519 byte-level verification policies over
`Ed25519`, the computational `EUF-CMA` and `SUF-CMA` theorems in `Security` and `Strong` apply to
randomized prime-order key-prefixed Schnorr over an asymptotically growing
`DecodablePrimeOrderGroupFamily` (randomized nonzero nonces `sampleNonzeroExp`, nonzero prime-order
`eddsaKeyGen` without SHA-512/`clampScalar`, subgroup-validated non-identity canonical verification
without a cofactor-8 curve equation, framed `encEdDSAHashQuery`, and fixed per-`n`
`PMF.pure (description n)`). Full RFC 8032 deterministic Ed25519 computational security and
concrete fixed-curve computational bounds remain open.
-/
