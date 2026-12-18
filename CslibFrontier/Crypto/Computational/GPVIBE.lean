/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GPVIBE.IBE

/-!
# Idealized GPV '08 Dual-Regev Identity-Based Encryption Steps

Root module re-exporting the idealized fixed-parameter `PMF` / `OracleComp` intermediate steps
toward the adaptive random-oracle security proof and `IBE` scheme for the
Gentry–Peikert–Vaikuntanathan Dual-Regev IBE construction ([GentryPeikertVaikuntanathan2008]):

* `CslibFrontier.Crypto.Computational.GPVIBE.IBESim`: adaptive ROM game `gpvIBEGame`, preimage
  and syndrome hops `gpvIBE_hop03_advantage_le`, and target-slot guess identity
  `gpvIBE_game3_eq_mul_game4`.
* `CslibFrontier.Crypto.Computational.GPVIBE.IBESlot`: active-abort and target-slot pre-sampling
  equivalences (`gpvIBE_game4_eq_game4a`, `gpvIBE_game4a_eq_preSlot`).
* `CslibFrontier.Crypto.Computational.GPVIBE.IBEEager`: `noncomputable` trapdoor-free simulator
  `gpvIBELWEAdv` / `gpvIBELWEProb` and `(m + 1)`-sample Decision-LWE reduction
  `gpvIBE_preSlot_unif_to_lwe_le`.
* `CslibFrontier.Crypto.Computational.GPVIBE.IBE`: `gpvIBE`, zero-error `IBE.Correct`
  (`gpvIBE_correct`), and idealized concrete adaptive ROM IND-ID-CPA step
  (`gpvIBE_ideal_ind_id_cpa_advantage_le`).

Concrete `gpvMPTrapdoorIdeal` instantiation (#13801 item 2) and primary-source verification /
`CslibFrontierResults/` registration (#13801 item 3) remain tracked in #13801 alongside
#6861, #1213, and #640.
-/
