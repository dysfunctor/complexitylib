/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DesignatedVerifierSig.ForkPass
public import CslibFrontier.Crypto.Computational.DesignatedVerifierSig.Scheme
public import CslibFrontier.Crypto.Computational.DesignatedVerifierSig.Security

/-!
# Computational security of designated-verifier signatures

Umbrella module re-exporting the native word-level designated-verifier signature scheme (`Scheme`),
the uniform strict-PPT two-pass native forking machinery (`ForkPass`), and the discrete-log
EUF-CMA reduction and adaptive interactive non-transferability bound (`Security`).
-/
