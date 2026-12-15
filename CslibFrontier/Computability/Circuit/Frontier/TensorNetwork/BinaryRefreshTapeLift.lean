/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshProducedTape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRecordAddresses

/-!
# Keep a refresh port's tape reads through recursive prepared contraction

An appended prepared contraction puts each earlier port under its actual
intermediate owner. The prepared hidden assignment supplies the same local
port values found at that owner. Rekeying and subsequently appending preserve
these reads by the actual address decoder equations.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open PartyTensor PortRefresh RotationMap

variable {K D : Type} [Field K] {n p r d₀ pad : ℕ}
  {L : Level n (2 ^ p) (p + r)} {N : L.Network K}
  {ports : RotationMap (Fin (2 ^ p)) D} {hn : 2 ≤ 2 ^ p}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀}
  (term : (plan L N).PortTerm (G := ports) (K := K))
  (v : Fin (n * 2 ^ p) × BitString r)
  (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)
  (bits : (e : Arc (n * 2 ^ p) d₀ r) → BitString ((termNetwork L N hn nl slots term).width e))

variable {V E W F : Type} [Finite V] {src dst : E → V} {src' dst' : F → W}
  {original : WidthNetwork src dst K} {terminal : WidthNetwork src' dst' K}
  {place : V → W} {Address : W → Type}
  (eval : PreparedContraction original terminal place Address) (host : W)
  (choice : eval.Hidden host) (external : (e : F) → BitString (terminal.width e))
  (port : TapePort term v h bits eval host choice external)

/-- A decodable renaming of the record family preserves the port's literal reads. -/
def TapePort.rekey {NewAddress : W → Type} (key : ∀ w, Address w → NewAddress w)
    (decode : ∀ w, NewAddress w → Option (Address w))
    (inverse : ∀ a, decode host (key host a) = some a) :
    TapePort term v h bits (eval.rekey key decode) host choice external where
  key := key host ∘ port.key
  prepare a := by
    change (decode host (key host (port.key a))).bind (eval.prepare host choice external) = _
    rw [inverse]
    exact port.prepare a

/-- A later refresh keeps its same values when earlier owned records are added beside it. -/
def TapePort.appendLater {U J : Type} [Finite U] {src₀ dst₀ : J → U}
    {older : WidthNetwork src₀ dst₀ K} {previous : U → V} {OldAddress : V → Type}
    (first : PreparedContraction older original previous OldAddress)
    (earlierKey : ∀ w (mid : {u : V // place u = w}), OldAddress mid.val → Address w)
    (decode : ∀ w, Address w → Option ((mid : {u : V // place u = w}) × OldAddress mid.val))
    (firstChoice : (mid : {u : V // place u = host}) → first.Hidden mid.val)
    (stay : ∀ a, decode host (port.key a) = none) :
    TapePort term v h bits (first.append eval earlierKey decode) host
      (choice, firstChoice) external where
  key := port.key
  prepare a := by
    simpa only [PreparedContraction.append, stay] using port.prepare a

/-- An earlier refresh reads at its actual intermediate position inside the later history. -/
def TapePort.appendEarlier [Finite W] {Z J : Type} {src₀ dst₀ : J → Z}
    {newer : WidthNetwork src₀ dst₀ K} {next : W → Z} {NewAddress : Z → Type}
    (later : PreparedContraction terminal newer next NewAddress)
    (endpoint : Z) (mid : {u : W // next u = endpoint})
    (laterChoice : later.Hidden endpoint) (newExternal : (e : J) → BitString (newer.width e))
    (firstChoice : (u : {w : W // next w = endpoint}) → eval.Hidden u.val)
    (earlierKey : ∀ z (u : {w : W // next w = z}), Address u.val → NewAddress z)
    (decode : ∀ z, NewAddress z → Option ((u : {w : W // next w = z}) × Address u.val))
    (atMid : TapePort term v h bits eval mid.val (firstChoice mid)
      (later.oldAssignment endpoint laterChoice newExternal mid))
    (roundtrip : ∀ a, decode endpoint (earlierKey endpoint mid a) = some ⟨mid, a⟩) :
    TapePort term v h bits (eval.append later earlierKey decode) endpoint
      (laterChoice, firstChoice) newExternal where
  key a := earlierKey endpoint mid (atMid.key a)
  prepare a := by
    simpa only [PreparedContraction.append, roundtrip] using atMid.prepare a

/-- Preserve a refresh read through the exact record transfer used by an iterated block. -/
def TapePort.appendTransfer [Finite W] {Z J : Type} {src₀ dst₀ : J → Z}
    {newer : WidthNetwork src₀ dst₀ K} {next : W → Z} {result : RecordFamily Z}
    (later : PreparedContraction terminal newer next result.Address)
    (endpoint : Z) (mid : {u : W // next u = endpoint})
    (laterChoice : later.Hidden endpoint) (newExternal : (e : J) → BitString (newer.width e))
    (firstChoice : (u : {w : W // next w = endpoint}) → eval.Hidden u.val)
    (finite : ∀ w, Finite (Address w)) (transfer : RecordTransfer ⟨Address, finite⟩ result next)
    (atMid : TapePort term v h bits eval mid.val (firstChoice mid)
      (later.oldAssignment endpoint laterChoice newExternal mid)) :
    TapePort term v h bits (eval.append later transfer.embedAt transfer.recover) endpoint
      (laterChoice, firstChoice) newExternal :=
  TapePort.appendEarlier term v h bits eval later endpoint mid laterChoice newExternal firstChoice
    transfer.embedAt transfer.recover atMid (transfer.recover_embedAt endpoint mid)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
