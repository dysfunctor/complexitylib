/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimCore
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.Ports
public import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT.WordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionWrap

/-!
# Routed Network Word Ports for `hComProtocol0` and `hComSim0Word`

Defines the routed ideal (`hComIdealNetPort`), dynamic-SID composed (`hComCompNetPort`), and
routed real (`hComRealNetPort`) binary `WordPort` presentations matching `hComNetPort`
(`HCom.Ports`), `fHComWord`, and `hComSim0Word` (#1212), so downstream PPT certificates can
`public import` only the ports while keeping `PolyTimeSub` and `PolyTime` private.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hComIdealNetPort`: routed ideal network `WordPort` combining
  `hcomPartyPort` and `hcomBackPort`.
* `Cslib.Crypto.Protocols.UC.hComCompNetPort`: dynamic-SID composed network `WordPort` combining
  `hComNetPort` and `fotFixedLenIdealNetPort` via `WordPort.dynNet Decoder.nat`.
* `Cslib.Crypto.Protocols.UC.hComRealNetPort`: routed real network `WordPort` for `hComProtocol0`
  and `hComSim0Word`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM HCom

/-- Certified routed ideal network word port for `fHCom`, formed by combining `hcomPartyPort` and
`hcomBackPort`. -/
@[reducible, expose] def hComIdealNetPort :
    WordPort (RoutedNetQ 2 HComInput HComBackdoor) (RoutedNetR HComOutput (Option HComOutput)) :=
  WordPort.sum hcomPartyPort hcomBackPort

/-- Certified dynamic-SID composed network word port for `hComProtocol0`, combining `hComNetPort`
with `fotFixedLenIdealNetPort` via `WordPort.dynNet Decoder.nat`. -/
@[reducible, expose] noncomputable def hComCompNetPort : WordPort HComCompNetQ HComCompNetR :=
  WordPort.dynNet Decoder.nat hComNetPort fotFixedLenIdealNetPort

/-- Certified routed real network word port for `hComProtocol0` and `hComSim0Word`. -/
@[reducible, expose] noncomputable def hComRealNetPort :
    WordPort (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR) :=
  WordPort.sum hcomPartyPort hComCompNetPort

end Cslib.Crypto.Protocols.UC

end
