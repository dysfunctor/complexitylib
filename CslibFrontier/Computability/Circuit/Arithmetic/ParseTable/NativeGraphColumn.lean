/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RawColumn
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusEntryCount

/-!
# The fixed native entry factor of the graph column

The common raw field circuit is compiled before choosing any row, destination,
or monomial. For a caller that has installed the boxed indices and monomial
in the packed interval, the completed public slot traces are the entry factor
of the signed graph column.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open FiniteField.Laurent

open Cslib.BitString Cslib.WordRAM CartierRow Turing.MultiTapeTM Turing.MultiTapeTM.Universal.Signed

/-- The boxed words supplied by a caller of the packed native entry routine. -/
@[expose] def TorusEntryAddresses.Ready {c I M A r : ℕ} (addr : TorusEntryAddresses c I M A)
    (axis : Fin c → PublicTorusAxis) (fixed : PublicTorusEntry) (b k : ℕ) (x : Data r) : Prop :=
  ∃ read : ℕ → Bool, addr.Reads axis fixed read ∧
    ∀ z, GuessFrame.Pin.read z ∈ (addr.layout axis b k).nativePins fixed torusReadOrDraw →
      x.mem z = (read z).toNat

end Cslib.Circuits.Arithmetic.ParseTable

end
