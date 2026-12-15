/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryTerminalRecords

/-!
# Address an original factor through the actual terminal record hierarchy

An original address follows its chosen shrinking fiber at every stage and the
unique predecessor through each refresh. The resulting terminal key can be
decoded to the original position and its original record.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Finset PortRefresh RotationMap

namespace BlockTables.VertexIteration

variable {K D : Type} [Fintype D] {B : BlockTables K D}

variable {r t n : ℕ} {L : Level n B.degree (B.inputLanes r t)}
  {F : Level (B.outputBases t n) B.degree r} (history : VertexIteration B r t L F)

/-- The terminal address of one original factor in its actual ownership fiber. -/
def originalAddress (v : NumberedPosition (B.outputBases t n) r)
    (u : {u // history.place u = v}) :
    (history.terminalRecords (RecordFamily.original _)).Address v :=
  (history.recordTransfer (RecordFamily.original _)).embedAt v u ()

/-- Two original factors at the same terminal position retain distinct addresses. -/
theorem originalAddress_injective (v : NumberedPosition (B.outputBases t n) r) :
    Function.Injective (history.originalAddress v) := by
  intro a b h
  let transfer := history.recordTransfer (RecordFamily.original _)
  have same := congrArg (transfer.recover v) h
  change transfer.recover v (transfer.embedAt v a ()) =
    transfer.recover v (transfer.embedAt v b ()) at same
  have decoded := (transfer.recover_embedAt v a ()).symm.trans
    (same.trans (transfer.recover_embedAt v b ()))
  exact congrArg Sigma.fst (Option.some.inj decoded)

/-- Read the original factor referenced by one terminal record key. -/
def readOriginal (N : L.Network K) (v : NumberedPosition (B.outputBases t n) r)
    (e : (history.terminalRecords (RecordFamily.original _)).Address v)
    (bits : (a : Arc n B.degree (B.inputLanes r t)) → BitString (N.width a)) : Option K :=
  ((history.recordTransfer (RecordFamily.original _)).recover v e).map
    (fun original => N.tensor original.1.val bits)

/-- The complete terminal key reads the original tensor at the specified owner. -/
theorem readOriginal_originalAddress (N : L.Network K)
    (v : NumberedPosition (B.outputBases t n) r) (u : {u // history.place u = v})
    (bits : (a : Arc n B.degree (B.inputLanes r t)) → BitString (N.width a)) :
    history.readOriginal N v (history.originalAddress v u) bits = some (N.tensor u.val bits) :=
  congrArg (fun x => x.map (fun origin => N.tensor origin.1.val bits))
    ((history.recordTransfer (RecordFamily.original _)).recover_embedAt v u ())

variable (N : L.Network K) {M : F.Network K} (eval : OwnedEvaluation N M history.place)

/-- Evaluate a terminal coefficient through the recursive original-factor addresses. -/
def readCoefficient [Zero K] (v : NumberedPosition (B.outputBases t n) r)
    (bits : (a : Arc (B.outputBases t n) B.degree r) → BitString (M.width a)) : K :=
  eval.read v (fun u localBits =>
    (history.readOriginal N v (history.originalAddress v u) localBits).getD 0) bits

/-- Addressed factor reads agree pointwise with the tensor of the actual terminal term. -/
theorem tensor_eq_terminalRecordReads [Zero K] (v : NumberedPosition (B.outputBases t n) r)
    (bits : (a : Arc (B.outputBases t n) B.degree r) → BitString (M.width a)) :
    M.tensor v bits = history.readCoefficient N eval v bits := by
  refine (eval.correct v bits).symm.trans ?_
  apply congrArg (fun read => eval.read v read bits)
  funext u localBits
  exact congrArg (fun x : Option K => x.getD 0)
    (history.readOriginal_originalAddress N v u localBits).symm

/-- Evaluate the exact terminal contraction with the original factor callback
addressed through the full hierarchy of local records. -/
theorem value_eq_terminalRecordReads [CommSemiring K] :
    M.value = ∑ bits : (a : Arc (B.outputBases t n) B.degree r) → BitString (M.width a),
      ∏ v, history.readCoefficient N eval v bits := by
  rw [WidthNetwork.value_eq_evaluate, WidthNetwork.evaluate]
  exact sum_congr rfl fun bits _ => prod_congr rfl fun v _ =>
    history.tensor_eq_terminalRecordReads N eval v bits

variable (addressed : AddressedEvaluation N M history.place
  (history.terminalRecords (RecordFamily.original _)).Address)

/-- Evaluate a terminal coefficient with an original-factor decoder and the typed
read interface on the same terminal keys. -/
def readAddressedCoefficient [Zero K] (v : NumberedPosition (B.outputBases t n) r)
    (reads : ContractionReads ((history.terminalRecords (RecordFamily.original _)).Address v) K)
    (bits : (a : Arc (B.outputBases t n) B.degree r) → BitString (M.width a)) : K :=
  addressed.read v (fun u localBits =>
    (history.readOriginal N v (history.originalAddress v u) localBits).getD 0) reads bits

/-- Supplying the actual reads at all keys recovers the actual terminal coefficient. -/
theorem tensor_eq_addressedReads [Zero K] (v : NumberedPosition (B.outputBases t n) r)
    (bits : (a : Arc (B.outputBases t n) B.degree r) → BitString (M.width a)) :
    M.tensor v bits = history.readAddressedCoefficient N addressed v
      (ContractionReads.actual _ _) bits :=
  history.tensor_eq_terminalRecordReads N addressed.toOwned v bits

/-- Numbering the complete terminal records gives a finite reader for one fixed
job frame, with the same bound on the number of its local keys. -/
theorem exists_numberedAddressedReads [Zero K] (v : NumberedPosition (B.outputBases t n) r) :
    ∃ m ≤ B.contractionGrowth ^ t,
      ∃ key : (history.terminalRecords (RecordFamily.original _)).Address v ≃ Fin m,
        ∀ bits, M.tensor v bits = history.readAddressedCoefficient N addressed v
          ((ContractionReads.actual (Fin m) K).rekey key) bits := by
  obtain ⟨m, bound, ⟨key⟩⟩ := history.exists_terminalRecordNumbering v
  exact ⟨m, bound, key, history.tensor_eq_addressedReads N addressed v⟩

end BlockTables.VertexIteration

namespace BlockTables

open Compressor

/-- Read the original tensors in the entire weighted expansion through their
terminal record keys, retaining the physical owners and resources term by term. -/
theorem BoundsOwnedLocalContractions.weighted_record_reads {K D : Type}
    [Field K] [Fintype D] {B : BlockTables K D} {C : ℝ}
    (bound : B.BoundsOwnedLocalContractions C) (r t n : ℕ) (hn : 0 < n)
    (L : Level n B.degree (B.inputLanes r t)) (N : L.Network K) :
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.outputBases t n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (paths : (i : I) → VertexIteration B r t L (F i))
      (eval : (i : I) → OwnedEvaluation N (M i) (paths i).place),
      N.value = (∑ i, ∑ bits : (e : Arc (B.outputBases t n) B.degree r) →
        BitString ((M i).width e), ∏ v, (paths i).readCoefficient N (eval i) v bits) ∧
      (∀ i v, Nat.card {u // (paths i).place u = v} = divisor B.degrees ^ t) ∧
      (∀ i v, (paths i).recordCost (fun _ => 1) v ≤ B.contractionGrowth ^ t) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (B.contractionGrowth ^ t))) ∧
      ∀ i, (2 : ℝ) ^ t * (∑ a, ((M i).width a : ℝ)) ≤
        √N.energy + C * (n * 2 ^ B.inputLanes r t : ℕ) := by
  obtain ⟨I, fi, F, M, paths, eval, value, owners, records, kernels, wire⟩ := bound r t n hn L N
  refine ⟨I, fi, F, M, paths, eval, value.trans ?_, owners, records, kernels, wire⟩
  exact sum_congr rfl fun i _ => (eval i).value_eq_reads.symm.trans
    ((paths i).value_eq_terminalRecordReads N (eval i))

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
