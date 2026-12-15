/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedSequence

/-!
# The native program for the weighted family

One fixed code works for all depths and for every summand in the actual weighted tensor
identity. At each physical selection it returns all stage images and has a uniform linear
clock. The same terms still have the prepared evaluations, field bounds and energy estimates.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry ShrinkVertexStep BlockTables Finset Compressor

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

/-- Bound the machine clock for this actual weighted summand. -/
theorem Encodes.driver_bound {n depth suffix : ℕ}
    {L : Level n T.degree (T.inputLanes suffix depth)}
    {F : Level (T.outputBases depth n) T.degree suffix}
    {h : VertexIteration T suffix depth L F} {N : L.Network K} {M : F.Network K}
    {xs : List (Stage T v)} (hxs : Encodes v suffix h N M xs)
    (i t : Params) (hn : 0 < n) (links : Adjacent xs) :
    stageTime i t xs + (2 * rowSize i t T + 5) * xs.length + 2 ≤
      (n * 2 ^ T.inputLanes suffix depth) *
        (iterationUnit T i t + (2 * rowSize i t T + 5) + 2) := by
  cases hxs with
  | nil =>
    have pos := Nat.mul_pos hn (Nat.two_pow_pos suffix)
    change 0 + _ * 0 + 2 ≤ (n * 2 ^ suffix) * _
    simp only [Nat.mul_zero, Nat.zero_add]
    exact (by omega : 2 ≤ iterationUnit T i t + (2 * rowSize i t T + 5) + 2).trans
      (Nat.le_mul_of_pos_left _ pos)
  | cons choice first rest =>
    apply (driverTime_le _ _ _ _ links (first.nodes ▸ hn)).trans
    rw [positions, first.nodes, first.suffix]
    exact le_refl _

-- Transport the fixed-register execution along the selected iteration depth.
/-- At every depth, the actual weighted sum has native realizations of all its terms.
The row, input-word and root graph conditions refer to the initial machine memory. -/
theorem weighted_native_family (T : BlockTables K D) (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) :
    ∃ (i t : Params) (program : Code .exact (rowSize i t T + 3)),
      ∀ (r depth n : ℕ) (_ : 0 < n) (L : Level n T.degree (T.inputLanes r depth))
        (N : L.Network K),
      ∃ (I : Type) (_ : Fintype I) (F : I → Level (T.outputBases depth n) T.degree r)
        (M : (k : I) → (F k).Network K) (h : (k : I) → VertexIteration T r depth L (F k)),
        N.value = ∑ k, (M k).value ∧
        (∀ k old, Nonempty ((eval : PreparedContraction N (M k) (h k).place
          ((h k).terminalRecords old).Address) ×
          AddressedEvaluation N (M k) (h k).place ((h k).terminalRecords old).Address ×
          RefreshNumbering.Coverage (degree := T.degree) (graph := T.graph) eval
            ((h k).recordTransfer old) (h k).refreshOrigins ×
          (0 < depth → OriginalPortRecords eval) ×
          PLift (eval.BoundsFieldWidths (T.kernelGrowth ^ depth)))) ∧
        (∀ k, EnergyPath (divisor T.degrees) T.charge depth (n * 2 ^ T.inputLanes r depth : ℕ)
          N.energy (T.outputBases depth n * 2 ^ r : ℕ) (M k).energy) ∧
        (∀ W, (∀ a, N.width a ≤ W) → ∀ k a, (M k).width a + 1 ≤ T.fieldGrowth ^ depth * (W + 1)) ∧
        ∀ (k : I) (c : Cursor) (raw shapes : ℕ), ∃ xs : List (Stage T v),
          Encodes v r (h k) N (M k) xs ∧ PackedInputs xs ∧
          (∀ s ss, xs = s :: ss → s.cursor = c ∧ s.raw = raw ∧ s.shapes = shapes) ∧
          ∀ (w low base : ℕ) (mem : ℕ → ℕ),
            RowsAt i t mem base xs → base + rowSize i t T * depth ≤ low → Fits w low →
            (∀ a, Fits w (mem a)) → (∀ b ∈ xs, b.Prepared i t e w low mem) → Begins mem xs →
            ∃ y, ExecWithin w program (Loop.initial base depth mem) y
              ((n * 2 ^ T.inputLanes r depth) *
                (iterationUnit T i t + (2 * rowSize i t T + 5) + 2)) ∧
              Images e xs mem y.mem := by
  obtain ⟨i, t, prog, run⟩ := exists_iteration T v e
  refine ⟨i, t, prog, ?_⟩
  intro r depth n hn L N
  obtain ⟨I, fi, F, M, h, chosen, identity, _, _, prepared, energy, widths⟩ :=
    T.weighted_iteration_selected v r depth hn L N
  refine ⟨I, fi, F, M, h, identity, prepared, energy, widths, ?_⟩
  intro k c raw shapes
  obtain ⟨xs, enc, links, packed, addr⟩ := encode_iteration (h k) N (M k) (chosen k) c raw shapes
  refine ⟨xs, enc, packed, addr, ?_⟩
  intro w low base mem rows range fit bounded inputs start
  obtain ⟨y, exec, images⟩ := run w low base xs mem rows (enc.length.symm ▸ range)
    fit bounded inputs links start
  have final := exec.mono (enc.driver_bound i t hn links)
  rw [enc.length] at final
  exact ⟨y, final, images⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
