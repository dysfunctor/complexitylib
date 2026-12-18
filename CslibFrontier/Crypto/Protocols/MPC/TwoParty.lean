/-
Copyright (c) 2026 Abdulrahman Diaa, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Shared two-party family and tuple helpers

Provides lightweight two-party indexing helpers (`TwoPartyFamily`, `twoPartyTuple`) shared by
two-party MPC protocols such as `CslibFrontier.Crypto.Protocols.MPC.PSM`,
`CslibFrontier.Crypto.Protocols.MPC.DDHOT`, `CslibFrontier.Crypto.Protocols.MPC.ABY.Basic`, and
`CslibFrontier.Crypto.Protocols.MPC.RandomOracle`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.TwoPartyFamily`, `Cslib.Crypto.Protocols.MPC.twoPartyTuple`:
  dependent two-party type family and tuple constructor indexed by `Fin 2`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

/-- Dependent two-party family assigning `A` to party `0` and `B` to party `1`. -/
@[expose, reducible] def TwoPartyFamily.{u} (A B : Type u) : Fin 2 → Type u :=
  fun i => Fin.cases (motive := fun _ => Type u) A (fun _ => B) i

/-- Dependent two-party tuple indexed by `Fin 2`. -/
@[expose] def twoPartyTuple.{u} {A B : Type u} (a : A) (b : B) :
    ∀ i : Fin 2, TwoPartyFamily A B i :=
  fun i => Fin.cases (motive := fun i => TwoPartyFamily A B i) a (fun _ => b) i

@[simp]
theorem twoPartyTuple_zero.{u} {A B : Type u} (a : A) (b : B) :
    twoPartyTuple a b 0 = a := rfl

@[simp]
theorem twoPartyTuple_one.{u} {A B : Type u} (a : A) (b : B) :
    twoPartyTuple a b 1 = b := rfl

end Cslib.Crypto.Protocols.MPC
