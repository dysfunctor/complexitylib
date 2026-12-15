/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedMapPieces
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedMixedGather
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalRecordGather
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedSourceImage
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedMixedGather

/-!
# Write a complete retained map supply from its actual child fields

A native gather collects the original subdivisions in order. The entire
physical supply is copied into the original map's canonical argument field.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open WordRAM Geometry SixPartyLayout NativeMotifInput TerminalRecordGather PlacementTable

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  (h : step.PreparedHidden N term v)
  (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
    BitString ((step.outputNumbering.network term.network).width a))
  (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
  (e : Incident m.party)

local notation "next" => cyclicTag (tagNumbers (tagBits (2 ^ j)))
local notation "site" => step.outputNumbering.nodes.symm v
local notation "pieces" => keptCount (2 ^ j) out step.layout (Subtype.val e)
local notation "width" => term.width m.motif (Subtype.val e)
local notation "sizes" => Fin.balancedBlockSize width pieces
local notation "eval" => step.preparedTerm N term S grid
local notation "key" => step.partyKey v m (Sum.inr (Sum.inr (Sum.inl e)))

/-- The original supply width and value, with the grid width cast removed. -/
theorem sourceWord_supply :
    (eval).sourceWord v h bits key = ⟨width, step.preparedMapSupply N term v h bits m e⟩ := by
  unfold PreparedContraction.sourceWord
  change (step.prepareWord N term v S grid h bits key).getD _ = _
  rw [step.prepareWord_mapSupply N term v S grid h bits m e, Option.getD_some]
  have transport {w w' : Supply → ℕ} (eq : w = w') (words : SourceFields w m.party) :
      (⟨w' e.val, cast (congrArg (fun w => SourceFields w m.party) eq) words e⟩ :
        PreparedWord) = ⟨w e.val, words e⟩ := by
    cases eq
    rfl
  exact transport (grid.width_eq m.motif) (step.preparedMapSupply N term v h bits m)

/-- Layout of a retained supply, in the actual child subdivision order. -/
abbrev retainedSupplyTape : FieldTape (Fin pieces) pieces := ⟨Equiv.refl _, sizes⟩

/-- The exact departure or arrival providing each retained subdivision. -/
def retainedSupplyKey (i : Fin pieces) : step.Records v :=
  step.incidentSlotKey v (step.geometry.mapPiece next site m e i)

local notation "tape" => step.retainedSupplyTape N term v m e
local notation "child" => step.retainedSupplyKey v m e

/-- A prepared child source word is the actual retained subdivision at its proper width. -/
theorem sourceWord_retainedPiece (i : Fin pieces) :
    (eval).sourceWord v h bits ((child) i) =
      ⟨sizes i, step.packedArguments term v bits (step.geometry.mapPiece next site m e i)⟩ := by
  unfold PreparedContraction.sourceWord
  have present := step.prepare_mapPieceChild N term S grid v h bits m e i
  change (eval).prepare v h bits ((child) i) = _ at present
  rw [present, Option.getD_some]

variable {count : ℕ} (order : step.Records v ≃ Fin count)

local notation "src" =>
  fun i => PreparedContraction.sourceAddress (eval) v h bits order (order ((child) i))
local notation "layout" => PreparedContraction.sourceLayout (eval) v h bits order

/-- Gather the full retained argument and copy it to the actual prepared map input. -/
theorem retainedSupply_exec {w rows scratch : ℕ} (kept : firstGroup e.val ≠ step.layout)
    (mem : ℕ → ℕ) (rowsHold : RowImage (tape) rows scratch mem (src))
    (prior : ∀ i : Fin pieces, (eval).ReadsKey v h bits order mem ((child) i))
    (one : Fits w 1) (fit : Fits w (scratch + width)) :
    let dst := (eval).sourceAddress v h bits order (order key)
    dst + width ≤ scratch →
    ∃ y, ExecWithin w (NativeOrdered.followedBy TerminalRecordGather.code ArrayCopy.exactProgram)
      (NativeOrdered.banks (TerminalRecordGather.initial rows pieces mem)
        (![scratch, dst, width, 0, 0, 0, 0] : Fin 7 → ℕ)) y
        (7 * width + 13 * pieces + 2 + (7 * width + 4)) ∧
      (eval).ReadsKey v h bits order y.mem key ∧
      ∀ a, (a < dst ∨ dst + width ≤ a) → (a < scratch ∨ scratch + width ≤ a) →
        y.mem a = mem a := by
  intro dst before
  let P : 0 < pieces := term.kept_pos ⟨e.val, kept⟩
  have extent : (tape).extent = width := Fin.sum_balancedBlockSize width P
  have fitScratch : Fits w (scratch + (tape).extent) := extent.symm ▸ fit
  obtain ⟨g, runGather, read, gatherFrame⟩ :=
    gather_exec (tape) mem (src) rowsHold one fitScratch
  let arg := step.preparedMapSupply N term v h bits m e
  have packed (j : Fin width) : g.mem (scratch + j.val) = (arg j).toNat := by
    let atBit := Fin.cast extent.symm j
    let cut := (finSigmaFinEquiv (n := (tape).lengths)).symm atBit
    let i := cut.fst
    let b := cut.snd
    have location := congrArg Fin.val ((finSigmaFinEquiv (n := (tape).lengths)).apply_symm_apply
      atBit)
    change (finSigmaFinEquiv (n := (tape).lengths) cut).val = j.val at location
    rw [← Packing.pack_id_eq_finSigmaFinEquiv, Packing.val_pack_apply] at location
    change Packing.offset sizes id i + b.val = j.val at location
    let word := step.packedArguments term v bits (step.geometry.mapPiece next site m e i)
    obtain ⟨widthEq, value⟩ := (eval).sourceMemory_word v h bits order ((child) i) word
      (step.sourceWord_retainedPiece N term S grid v h bits m e i)
    have memory := prior i (Fin.cast widthEq.symm b)
    have piece := step.preparedMapSupply_pieceBit N term v h bits m e i b
    change arg ⟨Packing.offset sizes id i + b.val, _⟩ = word b at piece
    rw [show (⟨Packing.offset sizes id i + b.val, by rw [location]; exact j.isLt⟩ : Fin width) =
      j from Fin.ext location] at piece
    rw [← location, ← Nat.add_assoc]
    exact (read i b).trans (memory.trans ((value b).trans (congrArg Bool.toNat piece).symm))
  let x : Data 7 := ⟨![scratch, dst, width, 0, 0, 0, 0], g.mem⟩
  obtain ⟨p, runCopy, copy, _⟩ := ArrayCopy.exec_exact_with_registers x one fit
    (fit.of_le (before.trans (Nat.le_add_right ..))) (Or.inr (Or.inl before))
  change p.mem = ArrayCopy.copyPrefix g.mem scratch dst width at copy
  have gather' : ExecWithin w TerminalRecordGather.code (TerminalRecordGather.initial rows
      pieces mem) g (7 * width + 13 * pieces + 2) := by
    simpa only [extent] using runGather
  obtain ⟨y, total, output⟩ := NativeOrdered.followedBy_exec gather' runCopy
  obtain ⟨hasWidth, readBack⟩ := (eval).sourceMemory_word v h bits order key arg
    (step.sourceWord_supply N term S grid v h bits m e)
  refine ⟨y, total, ?_, ?_⟩
  · unfold PreparedContraction.ReadsKey
    intro bit
    let j := Fin.cast hasWidth bit
    change y.mem (dst + j.val) = (eval).sourceMemory v h bits order (dst + j.val)
    rw [output, copy, ArrayCopy.copyPrefix_read j.isLt]
    exact (packed j).trans (readBack j).symm
  · intro a outside scratchFrame
    rw [output, copy, ArrayCopy.copyPrefix_outside (by omega)]
    exact gatherFrame a (extent.symm ▸ scratchFrame)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
