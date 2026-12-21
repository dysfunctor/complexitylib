/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshCoverage

/-!
# The exact refresh term of a weighted physical block

The final expansion term installs one refresh map at every restored
position. Its fresh port keys precede the records inherited from the
unique pre-refresh position.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockVertexHistory

open PartyTensor PortRefresh RotationMap RefreshNumbering

variable {K D : Type} [Field K] [Fintype D] {port d₀ pad suffix n : ℕ}
  {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {F : Level (beforeRefresh js n * 2 ^ port) d₀ suffix}
  (history : BlockVertexHistory ports hn nl slots js A F)
  (old : RecordFamily (NumberedPosition n (laneBits port suffix js)))
  (N : history.middle.Network K) (term : (plan history.middle N).PortTerm (G := ports) (K := K))

/-- Install the exact same selected refresh evaluator under the block's fresh record tag. -/
noncomputable def refreshEvaluator :
    PreparedContraction N (termNetwork history.middle N hn nl slots term)
      (vertices (beforeRefresh js n) port suffix) (history.terminalRecords old).Address :=
  (preparedTerm (hn := hn) (nl := nl) (slots := slots) term).rekey
    (fun _ => Sum.inl) (fun _ => fun | .inl e => some e | .inr _ => none)

/-- One actual refresh map is installed at each restored position of the selected term. -/
noncomputable def refreshCoverage :
    Coverage (degree := d₀) (graph := ports) (history.refreshEvaluator old N term)
      (history.refreshTransfer old) (fun _ => Unit) where
  map _ := Function.Embedding.refl Unit
  occurrence v h bits _ := by
    let site : NativeSite (K := K) (degree := d₀) ports :=
      ⟨beforeRefresh js n, suffix, pad, history.middle, N, hn, nl, slots, term, v⟩
    let literal := TapePort.localPort term v h bits
    let cover := TapePort.rekey (NewAddress := (history.terminalRecords old).Address) term v h bits
      (preparedTerm (hn := hn) (nl := nl) (slots := slots) term) v h bits literal
      (fun _ => Sum.inl) (fun _ => fun | .inl e => some e | .inr _ => none) (fun _ => rfl)
    refine ⟨site, h, bits, cover, rfl, rfl, ?_⟩
    exact (nativeTemplate_select_eq term v h bits).symm
  fresh _ _ _ _ _ := rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockVertexHistory
