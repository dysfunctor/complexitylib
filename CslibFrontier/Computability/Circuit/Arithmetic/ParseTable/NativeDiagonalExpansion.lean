/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalRoom
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalGuardColumn
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeFreeDiagramEvaluator
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChargedContraction


/-!
# Uniform expansion of diagonal coefficient networks

The width plan is common to every source and exponent. The component tensors may vary.
The same energy constant bounds all the terminal tapes, so it can be chosen before the
border exponents and the directory reservation.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
open RecordWords.NativeLinked
open Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords

open Real Cslib.Circuits.Frontier.Compressor Cslib.Circuits.Frontier.ShrinkPacking

/-- The extent of `NativeChildSiteTape.tape M` equals `∑ e, M.width e`. -/
theorem extent_childSiteTape_eq_sum {n d r : ℕ} {K : Type} {L : Level n d r} (M : L.Network K) :
    (ShrinkVertexStep.NativeChildSiteTape.tape M).extent = ∑ e, M.width e := by
  change ∑ i : Fin (n * d * 2 ^ r), M.width ((ShrinkVertexStep.arcNumber n d r).symm i) = _
  exact Equiv.sum_comp (ShrinkVertexStep.arcNumber n d r).symm M.width

/-- **Energy-path bound on terminal tape extent**: from `EnergyPath` on a network whose initial
widths are at most `W0`, the terminal packed tape extent is at most
`((n * 2 ^ h : ℕ) : ℝ) * (T.degree * W0 + C_energy) / 2 ^ depth`. -/
theorem terminal_extent_le_of_energyPath {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (v : T.Valid) :
    ∃ C_energy : ℝ, 0 ≤ C_energy ∧
      ∀ {r depth n W0 : ℕ} {L : Level n T.degree (T.inputLanes r depth)}
        {F : Level (T.outputBases depth n) T.degree r}
        (N : L.Network K) (M : F.Network K),
        (∀ a, N.width a ≤ W0) →
        EnergyPath (divisor T.degrees) T.charge depth (n * 2 ^ T.inputLanes r depth : ℕ)
          N.energy (T.outputBases depth n * 2 ^ r : ℕ) M.energy →
        ((ShrinkVertexStep.NativeChildSiteTape.tape M).extent : ℝ) ≤
          (((n * 2 ^ T.inputLanes r depth : ℕ) : ℝ) * ((T.degree : ℝ) * W0 + C_energy)) /
            (2 : ℝ) ^ depth := by
  have hdiv : (2 : ℝ) < (divisor T.degrees : ℝ) := by exact_mod_cast v.positions
  obtain ⟨C, hC, hPath⟩ := exists_path_sqrt_bound (c := T.charge) hdiv
  refine ⟨C, hC, fun {r depth n W0} {L} {F} N M hW hE => ?_⟩
  have h1 := hPath hE
  have hM : ((ShrinkVertexStep.NativeChildSiteTape.tape M).extent : ℝ) ≤ √M.energy := by
    rw [extent_childSiteTape_eq_sum]
    push_cast
    exact M.sum_width_le_sqrt_energy
  have hN_card : Fintype.card (BinaryLane.Arc n T.degree (T.inputLanes r depth)) =
      n * T.degree * 2 ^ T.inputLanes r depth := by
    simp [BinaryLane.Arc, Fintype.card_prod, BitString]
  have hN_en : √N.energy ≤ ((n * 2 ^ T.inputLanes r depth : ℕ) : ℝ) * ((T.degree : ℝ) * W0) := by
    have hsq : N.energy ≤
        (((n * 2 ^ T.inputLanes r depth : ℕ) : ℝ) * ((T.degree : ℝ) * W0)) ^ 2 := by
      unfold WidthNetwork.energy
      rw [hN_card]
      have hsum : ∑ a : BinaryLane.Arc n T.degree (T.inputLanes r depth), (N.width a : ℝ) ^ 2 ≤
          (Fintype.card (BinaryLane.Arc n T.degree (T.inputLanes r depth)) : ℝ) * (W0 : ℝ) ^ 2 := by
        calc _ ≤ ∑ _a : BinaryLane.Arc n T.degree (T.inputLanes r depth), (W0 : ℝ) ^ 2 :=
              Finset.sum_le_sum fun a _ =>
                pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hW a) 2
          _ = _ := by simp
      rw [hN_card] at hsum
      calc ((n * T.degree * 2 ^ T.inputLanes r depth : ℕ) : ℝ) *
              ∑ a, (N.width a : ℝ) ^ 2
          ≤ ((n * T.degree * 2 ^ T.inputLanes r depth : ℕ) : ℝ) *
              (((n * T.degree * 2 ^ T.inputLanes r depth : ℕ) : ℝ) * (W0 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
        _ = _ := by push_cast; ring
    have hpos : 0 ≤ ((n * 2 ^ T.inputLanes r depth : ℕ) : ℝ) * ((T.degree : ℝ) * W0) := by
      positivity
    rw [← Real.sqrt_sq hpos]
    exact Real.sqrt_le_sqrt hsq
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ depth := by positivity
  rw [le_div_iff₀ h2pos, mul_comm]
  calc (2 : ℝ) ^ depth * ((ShrinkVertexStep.NativeChildSiteTape.tape M).extent : ℝ)
      ≤ (2 : ℝ) ^ depth * √M.energy := mul_le_mul_of_nonneg_left hM h2pos.le
    _ ≤ √N.energy + C * ((n * 2 ^ T.inputLanes r depth : ℕ) : ℝ) := h1
    _ ≤ ((n * 2 ^ T.inputLanes r depth : ℕ) : ℝ) * ((T.degree : ℝ) * W0) +
          C * ((n * 2 ^ T.inputLanes r depth : ℕ) : ℝ) := add_le_add hN_en le_rfl
    _ = ((n * 2 ^ T.inputLanes r depth : ℕ) : ℝ) * ((T.degree : ℝ) * W0 + C) := by ring

/-- A decomposition of a single coefficient network with the bounds needed by the
local guard sum. The concrete terminal networks are indexed by the common width plan. -/
structure DiagonalExpansion {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} [IndexedTables T] (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    {r depth : ℕ} (hhigh : 2 ≤ T.inputLanes r depth)
    (W0 Rc digits : ℕ) (N : (paddedButterflyLevel hhigh T.degree).Network K) where
  /-- Networks selected by the fixed decision tree. -/
  terminal :
    let plan := T.widthIteration v r depth (by omega)
      (paddedButterflyLevel hhigh T.degree) N.width
    (i : plan.Index) → (plan.final i).Network K
  /-- Widths agree with the plan, independently of the query. -/
  widths :
    let plan := T.widthIteration v r depth (by omega)
      (paddedButterflyLevel hhigh T.degree) N.width
    ∀ i, (terminal i).width = plan.finalWidth i
  /-- The charged decoder implements the iteration. -/
  decision :
    let plan := T.widthIteration v r depth (by omega)
      (paddedButterflyLevel hhigh T.degree) N.width
    T.IterationDecision v r depth (paddedButterflyLevel hhigh T.degree) N plan.Index plan.final
      terminal plan.paths plan.decoder
  /-- Grid words select the same expansion. -/
  fixed :
    let plan := T.widthIteration v r depth (by omega)
      (paddedButterflyLevel hhigh T.degree) N.width
    ∀ i, (plan.paths i).MatchesGridWords T v N (terminal i) (plan.decoder.write i)
  /-- The sum of the components is the value of the original network. -/
  value : N.value = ∑ i, (terminal i).value
  /-- Every selected tape fits the decoder. -/
  bound :
    let plan := T.widthIteration v r depth (by omega)
      (paddedButterflyLevel hhigh T.degree) N.width
    ∀ i, TapeFits v e r depth (T.inputLanes r depth) W0 (plan.decoder.write i)
  /-- Arc widths fit in the directory fields. -/
  width : ∀ i a, (terminal i).width a <
    2 ^ Nat.clog 2 (T.fieldGrowth ^ depth * (W0 + 1) + 1)
  /-- The terminal payload fits the reserved space. -/
  extent : ∀ i, (ShrinkVertexStep.NativeChildSiteTape.tape (terminal i)).extent ≤ Rc
  /-- Hidden input bits fit in the local padding. -/
  hidden : ∀ i x, ((decodedSelection v fixed i).extract (laneOrders canonicalOrders) x
    (decodedBank v fixed i x)).recipe.hidden ≤ localPadded T depth W0
  /-- Each claim fits in the allotted digits. -/
  claim : ∀ i x z bits c',
    ((decodedSelection v fixed i).prepared (RecordFamily.original _)).claim x
      (decodedBank v fixed i x) z bits c' < 2 ^ digits

/-- Choose the energy constant once and expand all coefficient queries at the
resulting directory and claim widths. -/
theorem exists_diagonal_expansion {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) [IndexedTables T] (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r depth W0 digits : ℕ} (hhigh : 2 ≤ T.inputLanes r depth)
      (N : (paddedButterflyLevel hhigh T.degree).Network K),
      (∀ a, N.width a = paddedButterflyWidth W0 a) →
      localCopyBound T depth W0 < 2 ^ digits →
      let h := T.inputLanes r depth
      let Rc := ⌈(((h * 2 ^ h : ℕ) : ℝ) * ((T.degree : ℝ) * W0 + C)) / (2 : ℝ) ^ depth⌉₊
      Nonempty (DiagonalExpansion v e hhigh W0 Rc digits N) := by
  obtain ⟨C, hC, energy⟩ := terminal_extent_le_of_energyPath T v
  refine ⟨C, hC, ?_⟩
  intro r depth W0 digits hhigh N hwidth hcopy h Rc
  let L := paddedButterflyLevel hhigh T.degree
  let plan := T.widthIteration v r depth (by omega) L N.width
  obtain ⟨M, hd, fixed, hval, _, _, _, he, hw, _, hfinal⟩ :=
    T.weighted_iteration_decision_of_widths v r depth (by omega) L N
  have hW : ∀ a, N.width a ≤ W0 := fun a => (hwidth a).trans_le (paddedButterflyWidth_le _ a)
  have hshift : ∀ s a, N.width (shiftNum (T.iterationLaneEmbed r depth s) a) = N.width a := by
    intro s a
    rw [hwidth, hwidth]
    rfl
  have bound : ∀ i, TapeFits v e r depth h W0 (plan.decoder.write i) := fun i =>
    matches_fits T v e (plan.paths i) N (M i)
      (VertexIteration.MatchesAnnotatedWords.matchesWords T (fixed i)) hW
  refine ⟨⟨M, hfinal, hd, fixed, hval, bound, ?_, ?_, ?_, ?_⟩⟩
  · intro i a
    exact (show (M i).width a < T.fieldGrowth ^ depth * (W0 + 1) from hw W0 hW i a).trans_le
      ((Nat.le_succ _).trans (Nat.le_pow_clog Nat.one_lt_two _))
  · intro i
    exact (Nat.cast_le (α := ℝ)).mp ((energy N (M i) hW (he i)).trans (Nat.le_ceil _))
  · exact selected_recipe_hidden_le v e fixed bound hd hshift hW
  · exact fun i x z bits c' => (selected_claim_le v fixed hW i x z bits c').trans_lt hcopy

/-- A zero-tensor network with the physical widths fixes the plan before any advice
or query exists. Only its widths and grid selection are used in the static data. -/
@[expose] def diagonalTemplateNetwork (K : Type) [Field K] {h : ℕ}
    (hh : 2 ≤ h) (degree W0 : ℕ) : (paddedButterflyLevel hh degree).Network K where
  width := paddedButterflyWidth W0
  tensor _ _ := 0
  local_eq := by intros; rfl

/-- Each actual coefficient program has exactly the width function of the template.
In particular their width iterations have the same dependent index type. -/
theorem freeCoefficientClock_width (K : Type) [Field K]
    {w s n p links free high low degree : ℕ}
    (F : FreeDiagram p n links free) (ν : Param (n * 2) s n →₀ ℕ)
    (hh : 2 ≤ high) (hd : 2 ≤ degree) (clock : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (cap : advice.length + clock ≤ 2 ^ (high + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family) :
    (freeCoefficientClock (R := K) F ν hh hd clock advice cap cmp control alu).width =
      (diagonalTemplateNetwork K hh degree
        (inputPortSize high low 115 (RowAdjacency.busWidth 115 w 0 clock) w)).width := by
  rfl

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
