/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalJobRoom
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalDiagram

/-! # The integer inner sum of a diagonal coefficient query -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.SignedReplay.PrivateBatch
open Turing.MultiTapeTM.Universal
open Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Jobs Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open CompressorClaims

open Classical in
/-- Common integer sum on the machine and coefficient sides, before modular reduction. -/
@[expose] noncomputable def diagonalInner
    {K D : Type} [Field K] [ScalarIndex K]
    [Fintype D] [DecidableEq D]
    (eval : (Fin (ScalarIndex.size K) → ℕ) → ℕ)
    {T : BlockTables K D} [IndexedTables T] (v : T.Valid)
    (e : D ≃ Fin (Fintype.card D)) {r depth : ℕ} {hhigh : 2 ≤ T.inputLanes r depth}
    {Wd Rc digits : ℕ} {N : (paddedButterflyLevel hhigh T.degree).Network K}
    (expansion : DiagonalExpansion v e hhigh Wd Rc digits N)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (checker innerProcessor P_loc : Desc)
    (root m padded qDir R wc sz low clock kBus m_lit : ℕ)
    (startRow : PublicWiring.Row 115 kBus) (ν : Param (n * 2) sz n →₀ ℕ) : ℤ :=
  let plan := T.widthIteration v r depth (by omega)
    (paddedButterflyLevel hhigh T.degree) N.width
  let fixed := expansion.fixed
  let bound := expansion.bound
  let G := guessBitCharge T r depth (T.inputLanes r depth) Wd
  let outB := T.outputBases depth (T.inputLanes r depth)
  let J := outB * 2 ^ r
  let pos := positionNumber outB r
  let decode := (chargedDecoder v e plan.decoder bound).read
  let admit : BitString G → Prop := fun c => (decode c).isSome
  let lam : BitString G → List (List Bool) :=
    fun c => (decode c).elim [] fun j => (plan.paths j).layouts
  let finalAt := fun c => decodedLevel T v hhigh N.width (decode c)
  let segs : (Fin (ScalarIndex.size K * J) → BitString digits) →
      (Fin (guardBitCount G outB T.degree r qDir Rc) → BitString 1) → List Segments :=
    fun cA cB =>
      let c := flatAdmitBits G outB T.degree r qDir Rc cB
      let dir := flatDirectoryRec G outB T.degree r qDir Rc cB
      List.ofFn fun idx : Fin J =>
        let u := pos.symm idx
        orbitLocalJobSegments v e fixed emit addr sel cmp family alu w n t p pc
          origStartRow adviceV dst checker innerProcessor Wd root m padded qDir R wc sz low
          clock kBus m_lit startRow ν (lam c) c u (DirectoryTape.recvList (finalAt c) u dir)
          (guessedClaims cA idx)
  ∑ cA : Fin (ScalarIndex.size K * J) → BitString digits,
    ∑ cB : Fin (guardBitCount G outB T.degree r qDir Rc) → BitString 1,
      if admit (flatAdmitBits G outB T.degree r qDir Rc cB) ∧
          DirectoryTape.PubOK (flatDirectoryRec G outB T.degree r qDir Rc cB) then
        (eval (totals (guessedClaims cA)) : ℤ) *
          privateWeight n P_loc ((segs cA cB).map Segments.bits)
      else 0

/-- The fixed signed processor counts exactly the accepting guesses for each job
that fits its time allowance. -/
@[expose] def DiagonalLocalProcessor (cat : CompactCatalog) (degree : ℕ) (bucket relay : Desc)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23) (c d : ℕ) (processor : Desc) : Prop :=
  ∀ (j : LocalJob) (n : ℕ), c * ((eLocalJob j).length + localJobLen j + 1) ^ d ≤ n ^ 20 →
    privateWeight n processor [eLocalJob j] =
      (Nat.card {g : BitString (localJobLen j) //
        localJobVerdict cat degree bucket relay emit addr sel cmp family alu p dst
          (j, List.ofFn g) = true} : ℤ)

/-- The integer sum depends on the network through its widths. The advice and exponent
stay fixed when the coefficient expansion is replaced by the template. -/
theorem diagonalInner_eq_of_width
    {K D : Type} [Field K] [ScalarIndex K]
    [Fintype D] [DecidableEq D]
    (eval : (Fin (ScalarIndex.size K) → ℕ) → ℕ)
    {T : BlockTables K D} [IndexedTables T] (v : T.Valid)
    (e : D ≃ Fin (Fintype.card D)) {r depth : ℕ} {hh : 2 ≤ T.inputLanes r depth}
    {Wd Rc digits : ℕ} {N N' : (paddedButterflyLevel hh T.degree).Network K}
    (ex : DiagonalExpansion v e hh Wd Rc digits N)
    (ex' : DiagonalExpansion v e hh Wd Rc digits N') (hw : N.width = N'.width) :
    @diagonalInner K D _ _ _ _ eval T _ v e r depth hh Wd Rc digits N ex =
      @diagonalInner K D _ _ _ _ eval T _ v e r depth hh Wd Rc digits N' ex' := by
  rcases N with ⟨w, f, hf⟩
  rcases N' with ⟨w', g, hg⟩
  change w = w' at hw
  subst w'
  obtain ⟨hhead, hseed⟩ := orbitCompactHead_and_seedBits_eq_of_width_eq v e
    (N₁ := ⟨w, f, hf⟩) (N₂ := ⟨w, g, hg⟩) (fun _ => rfl) ex.fixed ex'.fixed Wd
  funext emit addr sel cmp family alu rV wV n t p pc row adv dst checker inner processor root m
    padded qDir R wc sz low clock kBus mLit startRow ν
  simp only [diagonalInner, orbitLocalJobSegments, orbitLocalJobBase, orbitLocalJobLane,
    hhead, hseed]

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
