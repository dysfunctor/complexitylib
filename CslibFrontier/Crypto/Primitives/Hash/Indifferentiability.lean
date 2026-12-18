/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.Basic
public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PlainMD
public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMD
public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.Sponge

/-!
# Hash-Function Indifferentiability Hub

This hub module re-exports the four user-facing parts of the `Cslib.Crypto` indifferentiability
development:

1. **Framework**
   (`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.Basic`):
   `IndiffSpec`, `IndiffOracle`, `IndiffConstruction`, `IndiffSimulator`, `IndiffDistinguisher`,
   `indiffRealGame`, `indiffIdealGame`, and `indiffAdvantage` (after [MaurerRennerHolenstein2004];
   single-stage composition is tracked separately in `#3673`).
2. **Plain Merkle–Damgård Length-Extension Separation**
   (`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PlainMD`):
   `mdIndiffLenExtDistinguisher` and `le_indiffAdvantage_mdIter` (`1 - qS / |B| - 1 / |H|`
   against every `qS`-query simulator, after [CoronDodisMalinaudPuniya2005]).
3. **Prefix-Free Merkle–Damgård Indifferentiability**
   (`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMD`):
   `simPrefixFreeMD`, `indiffAdvantage_prefixFreeMD_le` (`Q² / |H|`), and
   `indiffAdvantage_prefixFreeMD_stopBitEncode_le` (after [CoronDodisMalinaudPuniya2005]).
4. **Sponge Indifferentiability**
   (`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.Sponge`):
   `simSpongeRF`, `simSpongeRP`, `simSpongeRF_queryBounded`, `simSpongeRP_queryBounded`,
   `spongeRF_indifferentiable` (`Q² / |C|`),
   `spongeRP_indifferentiable` (`Q² / |C| + Q (Q - 1) / (2 |R| |C|)`), and instantiations with
   `Cslib.BitString.pad10star` (after [BertoniDaemenPeetersVanAssche2008]).

## Scope

* **Information-theoretic / query-bounded model:** `le_indiffAdvantage_mdIter`,
  `indiffAdvantage_prefixFreeMD_le`, `indiffAdvantage_prefixFreeMD_stopBitEncode_le`,
  `spongeRF_indifferentiable`, and `spongeRP_indifferentiable` are unregistered query-bounded steps
  (`IndiffDistinguisher.CostBounded` and `IndiffSimulator.QueryBounded`) with no computational
  runtime bounds on `D`, `mdIndiffLenExtDistinguisher`, or the `noncomputable` simulators
  `simPrefixFreeMD`, `simSpongeRF`, and `simSpongeRP`; `QueryBounded 1` bounds ideal-functionality
  `F`-queries **per `P`-call**.
* **Citation status (unregistered hub):** `[MaurerRennerHolenstein2004]`,
  `[CoronDodisMalinaudPuniya2005]`, and `[BertoniDaemenPeetersVanAssche2008]` are cited as
  background from bibliographic metadata only; primary PDFs were not inspected locally, so internal
  section, theorem, and page locators or `CslibFrontierResults/` entries are omitted.

## References

* [U. Maurer, R. Renner, and C. Holenstein, *Indifferentiability, Impossibility Results on
  Reductions, and Applications to the Random Oracle
  Methodology*][MaurerRennerHolenstein2004].
* [J.-S. Coron, Y. Dodis, C. Malinaud, and P. Puniya, *Merkle-Damgård Revisited: How to Construct
  a Hash Function*][CoronDodisMalinaudPuniya2005].
* [G. Bertoni, J. Daemen, M. Peeters, and G. Van Assche, *On the Indifferentiability of the Sponge
  Construction*][BertoniDaemenPeetersVanAssche2008].
-/
