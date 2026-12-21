/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalBorder
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedBorderColumn
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeFixedTallyCartier
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalCoefficient
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalOwnersPorts
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedOldFactors
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockTables
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingBlock
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionPreparation

/-!
# The ports case of the signed diagonal bound

The common argument builds the fixed verifier from a supply of graph columns and
tallies. In positive characteristic the prime field is known in advance. The
characteristic-zero instance in AlgebraicColumn chooses its prime by descent.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Filter Turing.MultiTapeTM.Universal
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
open NativeFixedTallyCartier

/-- Choose the machines before the input length. The column hypothesis then supplies the
appropriate tally at the prime and word width of each particular approximation. -/
theorem signed_diagonal_of_columns {K D : Type} [Field K] [ScalarIndex K]
    [Fintype D] [DecidableEq D] (T : BlockTables K D) [IndexedTables T]
    (v : T.Valid) (encT : T.Encoding) {F : Type} [Field F]
    {branch : ∀ rA rC, LocalGuardTail.TallyCode rA rC} {N : ℕ} {extra : ℕ → ℕ}
    (hx : PolynomiallyBounded extra) (columns : DiagonalColumns K branch F N extra) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n : ℕ in atTop,
      ¬ ApproximatedWithinDegree (MvPolynomial.map (Int.castRingHom F) (Signed.polynomial n)) n
        ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊ := by
  obtain ⟨bucketThreshold, bucketTapes, BQ, bucketStates, eBucket, bucketMachine, hBucket⟩ :=
    exists_verifiesHistoryBucket
  obtain ⟨relayThreshold, relayTapes, RQ, _, relayMachine, hRelay⟩ := exists_relayChecksOld
  let relayStates := Fintype.ofFinite RQ
  let eRelay := (Fintype.equivFin RQ).toEmbedding.trans Fin.valEmbedding
  obtain ⟨iDec, tDec, shrink, machine⟩ := NativeDecidingGraph.Block.exists_program
  obtain ⟨extraDec, perDec, prep, generate⟩ :=
    NativeDecidingGraph.Block.prepare_program T v iDec tDec
  obtain ⟨rCartier, cartierCode, cartierCfgReg, cartierOut, T_entry, sd, se, U,
      ht, hd, he, hu, hentry⟩ := FixedCartierEntry.exists_fixed_cartier_entry
  let P : DiagonalMachines T := {
    v, encT, eD := Fintype.equivFin D, branch
    BQ, bucketStates, eBucket, bucketTapes, bucketThreshold, bucketMachine, hBucket
    RQ, relayStates, eRelay, relayTapes, relayThreshold, relayMachine, hRelay
    emit := Classical.choice EventOutput.exists_family
    addr := Classical.choice PublicWiring.exists_address
    sel := Classical.choice PublicWiring.exists_select
    cmp := Classical.choice RowAdjacency.exists_family
    family := Classical.choice PublicControl.exists_family
    alu := Classical.choice ExactArithmetic.exists_family
    dst := 0
    iDec, tDec, extraDec, perDec, prep, generate, shrink, machine
    rCartier, cartierCode, cartierCfgReg, cartierOut, T_entry, sd, se, U, hCartier := @hentry }
  exact diagonal_border_of_machines T P ht hd he hu F hx columns

/-- Under ports in positive characteristic, the signed polynomial eventually has no degree-bounded
approximation at the diagonal size over the algebraic closure of the prime field. -/
theorem signed_diagonal_of_prime_ports {p₀ : ℕ} [Fact p₀.Prime]
    (hp : PartyTensor.HasPorts (AlgebraicClosure (ZMod p₀))) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n : ℕ in atTop,
      ¬ ApproximatedWithinDegree
        (MvPolynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p₀))) (Signed.polynomial n)) n
        ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊ := by
  obtain ⟨deg, _, D, _, _, T, v, encT⟩ := BlockTables.exists_binary_encoded hp
  let K := GaloisField p₀ deg
  let _ := Fintype.ofFinite K
  obtain ⟨φ, hφ1⟩ := exists_zmod_linear_one p₀ K
  refine signed_diagonal_of_columns T v encT (N := Nat.clog 2 p₀)
    (branch := LocalGuardTail.fieldCode) (PolynomiallyBounded.const 0) ?_
  intro n R sz wc budget hn hN _ _ happrox
  refine ⟨p₀, Fact.out, ?_, effective_column_of_signed_border_charP hn _ happrox,
    TallyData.field_supplied (Fintype.equivFin K) φ hφ1 _ _⟩
  exact hN.trans ((show n ≤ sz + n + wc by omega).trans (le_columnPrimeBits _))

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
