/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshNativeJob

/-!
# Read the selected refresh arguments from a produced history tape

The refresh record keys select the original tie word and the original
incident arc. The same definitions also work when these keys have been
embedded into the address family of a later terminal position.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open PartyTensor PortRefresh RotationMap Cslib.WordRAM
open SixPartyLayout

variable {K D : Type} [Field K] {n p r d₀ pad : ℕ}
  {L : Level n (2 ^ p) (p + r)} {N : L.Network K}
  {ports : RotationMap (Fin (2 ^ p)) D} {hn : 2 ≤ 2 ^ p}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀}
  (term : (plan L N).PortTerm (G := ports) (K := K))
  (v : Fin (n * 2 ^ p) × BitString r)

local notation "node" => physicalNode (L := L) (ports := ports) (hn := hn)
  (nl := nl) (slots := slots) v
local notation "T" => nativeTemplate (hn := hn) (nl := nl) (slots := slots) term v
local notation "RecordsAt" => Records (ports := ports) (pad := pad) v

/-- The actual prepared record key of one numbered incident arc. -/
def nativeArcKey (e : ports.PortArcs (finProdFinEquiv.symm v.1).2) : RecordsAt :=
  .arc e

variable (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)
  (bits : (e : Arc (n * 2 ^ p) d₀ r) → BitString ((termNetwork L N hn nl slots term).width e))

local notation "demand" => nativeDemand (hn := hn) (nl := nl) (slots := slots) term v h bits
local notation "supply" => nativeArcBits (hn := hn) (nl := nl) (slots := slots) term v bits

/-- The arc record contains the exact admitted-width argument of the selected native template. -/
theorem prepareWord_nativeArc (e : ports.PortArcs (node).2) :
    prepareWord term v h bits (nativeArcKey v e) = some ⟨_, supply e⟩ := rfl

variable {V E W F : Type} [Finite V] {src dst : E → V} {src' dst' : F → W}
  {original : WidthNetwork src dst K} {terminal : WidthNetwork src' dst' K}
  {place : V → W} {Address : W → Type}
  (eval : PreparedContraction original terminal place Address) (host : W)
  (choice : eval.Hidden host) (external : (e : F) → BitString (terminal.width e))
  {count : ℕ} (order : Address host ≃ Fin count)

/-- A refresh port is read from the actual lifted record keys of the same selected history. -/
structure TapePort where
  /-- The inclusion of this port's records in the complete prepared history. -/
  key : RecordsAt → Address host
  /-- Each lifted key reads this port's actual prepared value. -/
  prepare : ∀ a, eval.prepare host choice external (key a) = prepareWord term v h bits a

/-- The immediate numbered refresh evaluator keeps its own record addresses. -/
def TapePort.localPort : TapePort term v h bits
    (preparedTerm (hn := hn) (nl := nl) (slots := slots) term) v h bits :=
  ⟨id, fun _ => rfl⟩

variable (port : TapePort term v h bits eval host choice external)

local notation "tiePadding" => TapePort.padding term v h bits eval host choice external order port

private theorem transport_bit {a b : ℕ} (eq : a = b) (word : BitString a) (j : Fin b) :
    (eq ▸ word) j = word (Fin.cast eq.symm j) := by
  subst b
  rfl

variable (gatherBase : ℕ)

local notation "arcBase" => TapePort.arcBaseAt term v h bits eval host choice external order port
  gatherBase

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
