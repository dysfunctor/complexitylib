/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIterationRecords

/-!
# Joint bounds for the local contractions of binary compression

The same weighted summands carry their physical vertex owners, intermediate
fields, symbolic map entries, and recursive record counts. A single block
amplification controls all the local resources.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.Compressor.KernelWidthHistory

/-- Enlarge the width envelope without changing any record, argument, or polynomial. -/
def enlarge {E F : Type} {w : E → ℕ} {x : F → ℕ} {a b : ℕ}
    (history : KernelWidthHistory w x a) (h : a ≤ b) : KernelWidthHistory w x b where
  growth_pos := history.growth_pos.trans_le h
  FieldLabel := history.FieldLabel
  width := history.width
  MapLabel := history.MapLabel
  copies := history.copies
  Parameters := history.Parameters
  Arguments := history.Arguments
  polynomial := history.polynomial
  monomial := history.monomial
  bounds W hW hw := by
    obtain ⟨output, fields, maps⟩ := history.bounds W hW hw
    have scale := Nat.mul_le_mul_right W h
    exact ⟨fun e => (output e).trans scale, fun l => (fields l).trans scale,
      fun l => (maps l).trans scale⟩

end Cslib.Circuits.Frontier.Compressor.KernelWidthHistory

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

open Compressor Finset

variable {K D : Type} [Fintype D] (B : BlockTables K D)

/-- Common block amplification for vertex records, widths and parameter degrees. -/
def contractionGrowth := max B.recordGrowth B.kernelGrowth

variable [Field K]

/-- Resource bounds on the exact same summands and their physical owners at every
depth. The width history bounds every intermediate field and map degree by the
common amplification to the depth times the initial width plus one. -/
def BoundsLocalContractions (C : ℝ) : Prop :=
  ∀ (r t n : ℕ) (_ : 0 < n)
    (L : Level n B.degree (B.inputLanes r t)) (N : L.Network K),
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.outputBases t n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (paths : (i : I) → VertexIteration B r t L (F i)),
      N.value = ∑ i, (M i).value ∧
      (∀ i v, Nat.card {u // (paths i).place u = v} = divisor B.degrees ^ t) ∧
      (∀ i v, (paths i).recordCost (fun _ => 1) v ≤ B.contractionGrowth ^ t) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (B.contractionGrowth ^ t))) ∧
      ∀ i, (2 : ℝ) ^ t * (∑ a, ((M i).width a : ℝ)) ≤
        √N.energy + C * (n * 2 ^ B.inputLanes r t : ℕ)

/-- The recursively evaluated weighted contraction, with the owners and all local
resource bounds on the same terminal networks. -/
def BoundsOwnedLocalContractions (C : ℝ) : Prop :=
  ∀ (r t n : ℕ) (_ : 0 < n)
    (L : Level n B.degree (B.inputLanes r t)) (N : L.Network K),
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.outputBases t n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (paths : (i : I) → VertexIteration B r t L (F i))
      (eval : (i : I) → OwnedEvaluation N (M i) (paths i).place),
      N.value = (∑ i, ∑ bits : (e : Arc (B.outputBases t n) B.degree r) →
        BitString ((M i).width e), ∏ v, (eval i).read v (fun u => N.tensor u.val) bits) ∧
      (∀ i v, Nat.card {u // (paths i).place u = v} = divisor B.degrees ^ t) ∧
      (∀ i v, (paths i).recordCost (fun _ => 1) v ≤ B.contractionGrowth ^ t) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (B.contractionGrowth ^ t))) ∧
      ∀ i, (2 : ℝ) ^ t * (∑ a, ((M i).width a : ℝ)) ≤
        √N.energy + C * (n * 2 ^ B.inputLanes r t : ℕ)

/-- The evaluated expansion gives the usual weighted-sum contraction and its bounds. -/
theorem BoundsOwnedLocalContractions.toBoundsLocalContractions {C : ℝ}
    (h : B.BoundsOwnedLocalContractions C) : B.BoundsLocalContractions C := by
  intro r t n hn L N
  obtain ⟨I, fi, F, M, paths, eval, value, sizes, records, kernels, wire⟩ := h r t n hn L N
  refine ⟨I, fi, F, M, paths, value.trans ?_, sizes, records, kernels, wire⟩
  exact sum_congr rfl fun i _ => (eval i).value_eq_reads.symm

/-- All typed reads share the actual terminal keys and the same kernel, record,
and physical bounds of their weighted term. -/
def BoundsAddressedLocalContractions (C : ℝ) : Prop :=
  ∀ (r t n : ℕ) (_ : 0 < n)
    (L : Level n B.degree (B.inputLanes r t)) (N : L.Network K),
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.outputBases t n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (paths : (i : I) → VertexIteration B r t L (F i))
      (eval : (i : I) → AddressedEvaluation N (M i) (paths i).place
        ((paths i).terminalRecords (RecordFamily.original _)).Address),
      N.value = (∑ i, ∑ bits : (e : Arc (B.outputBases t n) B.degree r) →
        BitString ((M i).width e), ∏ v,
          (eval i).read v (fun u => N.tensor u.val) (ContractionReads.actual _ _) bits) ∧
      (∀ i v, Nat.card {u // (paths i).place u = v} = divisor B.degrees ^ t) ∧
      (∀ i v, (paths i).recordCost (fun _ => 1) v ≤ B.contractionGrowth ^ t) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (B.contractionGrowth ^ t))) ∧
      ∀ i, (2 : ℝ) ^ t * (∑ a, ((M i).width a : ℝ)) ≤
        √N.energy + C * (n * 2 ^ B.inputLanes r t : ℕ)

/-- Interpret the full read interface by the actual map values and bit fields. -/
theorem BoundsAddressedLocalContractions.toOwned {C : ℝ}
    (h : B.BoundsAddressedLocalContractions C) : B.BoundsOwnedLocalContractions C := by
  intro r t n hn L N
  obtain ⟨I, fi, F, M, paths, eval, value, sizes, records, kernels, wire⟩ := h r t n hn L N
  exact ⟨I, fi, F, M, paths, fun i => (eval i).toOwned, value, sizes, records, kernels, wire⟩

variable [DecidableEq D]

/-- The actual recursive reads and resources use the same finite weighted terms. -/
theorem exists_addressed_local_contraction_bounds (v : B.Valid) :
    ∃ C : ℝ, 0 ≤ C ∧ 2 ≤ B.contractionGrowth ∧ B.BoundsAddressedLocalContractions C := by
  obtain ⟨C, hC, bounds⟩ := B.exists_addressed_iteration_width_bound v
  have hr : B.recordGrowth ≤ B.contractionGrowth := le_max_left _ _
  have hk : B.kernelGrowth ≤ B.contractionGrowth := le_max_right _ _
  have htwo : 2 ≤ B.recordGrowth := le_max_left _ _
  refine ⟨C, hC, htwo.trans hr, fun r t n hn L N => ?_⟩
  obtain ⟨I, fi, F, M, paths, value, sizes, kernels, evaluations, wire, _⟩ := bounds r t n hn L N
  let eval (i : I) := Classical.choice (evaluations i (RecordFamily.original _))
  refine ⟨I, fi, F, M, paths, eval, value.trans ?_, sizes, ?_, ?_, wire⟩
  · exact sum_congr rfl fun i _ => (eval i).toOwned.value_eq_reads
  · intro i v'
    have h := (paths i).recordCost_le (fun _ => 1) Nat.zero_lt_one (fun _ => le_rfl) v'
    exact (by simpa only [Nat.mul_one] using h : _ ≤ B.recordGrowth ^ t).trans
      (Nat.pow_le_pow_left hr t)
  · intro i
    obtain ⟨h⟩ := kernels i
    exact ⟨h.enlarge (Nat.pow_le_pow_left hk t)⟩

/-- The recursive evaluator and the resources come from the same choice of weighted terms. -/
theorem exists_owned_local_contraction_bounds (v : B.Valid) :
    ∃ C : ℝ, 0 ≤ C ∧ 2 ≤ B.contractionGrowth ∧ B.BoundsOwnedLocalContractions C := by
  obtain ⟨C, hC, htwo, bounds⟩ := B.exists_addressed_local_contraction_bounds v
  exact ⟨C, hC, htwo, BoundsAddressedLocalContractions.toOwned B bounds⟩

/-- Binary ports supply one full addressed evaluator and uniform resources at every depth. -/
theorem exists_binary_addressed_local_contraction_bounds
    (h : PartyTensor.HasPorts (AlgebraicClosure (ZMod 2))) :
    ∃ (e : ℕ) (_ : 0 < e) (D : Type) (_ : Fintype D) (_ : DecidableEq D)
      (B : BlockTables (GaloisField 2 e) D) (_ : B.Valid) (C : ℝ),
      0 ≤ C ∧ 2 ≤ B.contractionGrowth ∧ B.BoundsAddressedLocalContractions C := by
  obtain ⟨e, he, D, fi, de, B, v⟩ := exists_binary h
  obtain ⟨C, hC, htwo, bounds⟩ := B.exists_addressed_local_contraction_bounds v
  exact ⟨e, he, D, fi, de, B, v, C, hC, htwo, bounds⟩

/-- The kernel and record estimates are compatible term by term for valid block tables. -/
theorem exists_local_contraction_bounds (v : B.Valid) :
    ∃ C : ℝ, 0 ≤ C ∧ 2 ≤ B.contractionGrowth ∧ B.BoundsLocalContractions C := by
  obtain ⟨C, hC, htwo, bounds⟩ := B.exists_owned_local_contraction_bounds v
  exact ⟨C, hC, htwo, BoundsOwnedLocalContractions.toBoundsLocalContractions B bounds⟩

/-- Binary ports give one evaluated expansion over fixed common-field tables at every depth. -/
theorem exists_binary_owned_local_contraction_bounds
    (h : PartyTensor.HasPorts (AlgebraicClosure (ZMod 2))) :
    ∃ (e : ℕ) (_ : 0 < e) (D : Type) (_ : Fintype D) (_ : DecidableEq D)
      (B : BlockTables (GaloisField 2 e) D) (_ : B.Valid) (C : ℝ),
      0 ≤ C ∧ 2 ≤ B.contractionGrowth ∧ B.BoundsOwnedLocalContractions C := by
  obtain ⟨e, he, D, fi, de, B, v⟩ := exists_binary h
  obtain ⟨C, hC, htwo, bounds⟩ := B.exists_owned_local_contraction_bounds v
  exact ⟨e, he, D, fi, de, B, v, C, hC, htwo, bounds⟩

/-- Binary ports give fixed common-field tables, exact owners, and one uniform
amplification for all intermediate fields, map degrees, and terminal record counts. -/
theorem exists_binary_local_contraction_bounds
    (h : PartyTensor.HasPorts (AlgebraicClosure (ZMod 2))) :
    ∃ (e : ℕ) (_ : 0 < e) (D : Type) (_ : Fintype D) (_ : DecidableEq D)
      (B : BlockTables (GaloisField 2 e) D) (_ : B.Valid) (C : ℝ),
      0 ≤ C ∧ 2 ≤ B.contractionGrowth ∧ B.BoundsLocalContractions C := by
  obtain ⟨e, he, D, fi, de, B, v⟩ := exists_binary h
  obtain ⟨C, hC, htwo, bounds⟩ := B.exists_local_contraction_bounds v
  exact ⟨e, he, D, fi, de, B, v, C, hC, htwo, bounds⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
