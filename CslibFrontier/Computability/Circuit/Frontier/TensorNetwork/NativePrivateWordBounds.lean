/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeScheduleCapacity
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkGuessTape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationStage
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshGraphWords
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedStage
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryWeightedBlock

/-!
# Bound the actual private shrinking guesses and raw refresh indices

Each eight-word entry is an admitted payload length. Each raw refresh index is a summand
of the restored width of a specific internal dart.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep RefreshNumbering BitString

theorem guessWord_le {K : Type} [Field K] (S : ShrinkGrid K) {port suffix : ℕ}
    {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {Z : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A Z) (N : A.Network K) (M : Z.Network K)
    (tape : PayloadTape (guessRows port suffix js n)) (matched : MatchesGuessTape S hist N M tape)
    (R : ℕ) (bounded : ∀ e, N.width e ≤ R) :
    ∀ a c, tape a c ≤ (S.fieldFactor + 1) ^ js.length * (R + 1) := by
  induction hist generalizing R with
  | nil => exact fun a => Fin.elim0 a
  | @cons n j js _ _ _ step after ih =>
    obtain ⟨term, _, _, grid, head, tail⟩ := matched
    let W := (R + 1) * S.fieldFactor
    have fields (e) : (step.outputNumbering.network term.network).width e ≤ W := by
      change step.geometry.paddedWidth term.width (step.outputNumbering.edges.symm e) ≤ _
      rw [show term.width = fun m => (grid.choice m).width from funext grid.width_eq]
      exact S.paddedField_le term.order (step.inputNetwork N).width (fun _ => bounded _)
        step.layout grid.direction grid.choice (step.outputNumbering.edges.symm e)
    have grow : W + 1 ≤ (S.fieldFactor + 1) * (R + 1) := by
      dsimp only [W]
      nlinarith
    intro a
    refine Fin.addCases (fun b c => ?_) (fun b c => ?_) a
    · let e := NativeAdmission.supplyOrder c
      let choice := grid.choice (step.motifAt b)
      have eq := head b e
      rw [show NativeAdmission.supplyOrder.symm e = c from
        NativeAdmission.supplyOrder.symm_apply_apply c] at eq
      have payload : (choice.val e).val ≤ choice.width e := Nat.le_add_left ..
      have cap := S.supplyField_le term.order (step.inputNetwork N).width (fun _ => bounded _)
        (step.motifAt b) (grid.direction _) e choice
      have one : 0 < (S.fieldFactor + 1) ^ js.length := by positivity
      have rest : W ≤ (S.fieldFactor + 1) ^ (j :: js).length * (R + 1) := by
        simp only [List.length_cons, pow_succ, Nat.mul_assoc]
        exact ((Nat.le_succ W).trans grow).trans (Nat.le_mul_of_pos_left _ one)
      exact eq.symm.le.trans (payload.trans (cap.trans rest))
    · have cap := ih _ M _ tail W fields b c
      refine cap.trans ?_
      rw [List.length_cons, pow_succ, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ grow

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

theorem Stage.guesses_le (s : Stage T v) (bounded : ∀ a, s.N.width a ≤ s.cursor.widthBound) :
    ∀ j, s.guesses.get j ≤ T.fieldGrowth * (s.cursor.widthBound + 1) := by
  intro j
  let pair := finProdFinEquiv.symm j
  have h := guessWord_le T.grid (.cons s.step s.after) s.N s.M s.tape s.matched
    s.cursor.widthBound bounded pair.1 pair.2
  have len := congrArg List.length (degrees_cons v)
  change s.tape pair.1 pair.2 ≤ _
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  rw [← len]
  exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ T.portFieldFactor)

theorem Stage.indices_le (s : Stage T v) (e : D ≃ Fin (Fintype.card D)) {cap : ℕ}
    (bounded : ∀ a, s.network.width a ≤ cap) : ∀ j, (s.indices e).get j ≤ cap := by
  intro j
  let halves := finProdFinEquiv.symm j
  let vg := finProdFinEquiv.symm halves.1
  let cd := finProdFinEquiv.symm halves.2
  let g := (equivFin s.suffix).symm vg.2
  let d := e.symm cd.2
  change ((s.indexed.indices (vg.1, g)).val (cd.1, d)).val ≤ cap
  rw [s.indexed.payload_eq]
  have hi := bounded (restoredDart T.slots (vg.1, cd.1) g (.inr (.inl d)))
  change (termNetwork s.Z s.M v.portOrder v.loopless T.slots s.term).width _ ≤ cap at hi
  have eq := restoredWidth_internal s.Z T.graph v.portOrder v.loopless T.slots s.M s.term
    vg.1 cd.1 g d
  exact (Nat.le_add_left ..).trans (eq.symm.le.trans hi)

theorem stageWords_fits (xs : List (Stage T v)) (f : Stage T v → InputWords) {w : ℕ}
    (fit : ∀ s ∈ xs, ∀ a, Fits w ((f s).get a)) : ∀ j, Fits w ((stageWords f xs).get j) := by
  induction xs with
  | nil => exact fun j => Fin.elim0 j
  | cons s ss ih =>
    refine Fin.addCases (fun a => ?_) (fun b => ?_)
    · simpa only [stageWords, InputWords.append, Fin.append_left] using fit s (.head _) a
    · simpa only [stageWords, InputWords.append, Fin.append_right] using
        ih (fun t ht => fit t (List.mem_cons_of_mem s ht)) b

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
