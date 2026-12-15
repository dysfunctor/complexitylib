/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDartForms
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkTransition
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalTransition
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildDartTable
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildRankProducer
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildScatter
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNumberedChild
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRoutedBase
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLabeledChild
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextShrinkLabels
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRoutedIncidences
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseColors
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseOffsets
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Native expressions for the two child branches of a shrinking level
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM Geometry ShrinkVertexStep ForbiddenRows LayoutExpression

variable {α : Type} {A : Subsemiring (α → ℕ)}

private theorem dartBaseForm {base positions arcs : α → ℕ} (hb : Word A base)
    (hp : Word A positions) (ha : Word A arcs) :
    Word A (fun x => NativeChildDartTable.dartBase (base x) (positions x) (arcs x)) := by
  dsimp only [NativeChildDartTable.dartBase, NativeChildRankProducer.rankBase]
  layout_arithmetic

private theorem twoDarts (k₁ k₂ j out : ℕ) (flag : Bool) {G : α → Tables}
    {n r slots desc base : α → ℕ} (hg : Graph (A := A) G) (hn : Word A n)
    (hr : Dimension A r) (hs : Word A slots) (hd : Word A desc) (hb : Word A base) :
    Columns A (fun x =>
      let nodes := n x * 2 ^ tagBits (2 ^ j)
      let positions := nodes * 2 ^ r x
      let arcs := nodes * out * 2 ^ r x
      let src := NativeChildDartTable.dartBase (base x) positions arcs
      let bank := fun k b => (NativeChildDartTable.initial k (n x) j (r x) out positions arcs
        (slots x) (desc x) b (G x) flag (fun _ => 0)).regs
      Fin.append (bank k₁ (base x)) (bank k₂ (src + arcs))) := by
  apply Columns.append
  · apply dartBank k₁ j out flag hg hn hr <;> layout_arithmetic
  · apply dartBank k₂ j out flag hg hn hr
    all_goals first | layout_arithmetic | apply Word.add
    · apply dartBaseForm <;> layout_arithmetic
    · layout_arithmetic

private theorem labelBank (j : ℕ) {nodes base bd : α → ℕ}
    (hn : Word A nodes) (hb : Word A base) (hd : Word A bd) :
    Columns A (fun x =>
      let G := NativeChildGraph.rawGraph (base x) (bd x)
      (NativeNextLabels.initial G (nodes x) j (G.inverse + bd x) (fun _ => 0)).regs) := by
  dsimp only [NativeNextLabels.initial, NativeIncidences.initial, NativeBaseColors.initial,
    NativeOffsets.initial, NativeNextLabels.coloring, NativeNextLabels.scratchBase,
    NativeNextLabels.output, NativeNextLabels.labelBase, NativeChildGraph.rawGraph]
  layout_arithmetic

private theorem numberedBank (j : ℕ) {nodes r src dst slots wb rb base bd : α → ℕ}
    (hn : Word A nodes) (hr : Dimension A r) (hs : Word A src) (hd : Word A dst)
    (ht : Word A slots) (hw : Word A wb) (hb : Word A rb) (hbase : Word A base)
    (hbd : Word A bd) :
    Columns A (fun x => (NativeNumberedChild.initial (nodes x) j (r x) (src x) (dst x) (slots x)
      (wb x) (rb x) (NativeChildGraph.rawGraph (base x) (bd x)) (fun _ => 0)).regs) := by
  have expanded := shrinkDimension j hr
  dsimp only [NativeNumberedChild.initial, NativeChildScatter.initial, NativeRoutedBase.initial,
    NativeChildGraph.rawGraph, NativeOrdered.banks]
  layout_arithmetic

/-- Represent every register in an interior child transition, including its graph label banks. -/
theorem interiorChild (k₁ k₂ j next : ℕ) (flag : Bool) {G : α → Tables}
    {n tail slots desc base : α → ℕ} (hg : Graph (A := A) G) (hn : Word A n)
    (hr : Dimension A tail) (hs : Word A slots) (hd : Word A desc) (hb : Word A base) :
    Columns A (fun x => (NativeShrinkTransition.childInitial k₁ k₂ (n x) j next (tail x)
      (slots x) (desc x) (base x) (G x) flag (fun _ => 0)).regs) := by
  let r := fun x => shrinkBits next (tail x)
  let nodes := fun x => n x * 2 ^ tagBits (2 ^ j)
  let bd := fun x => nodes x * 2 ^ next
  let arcs := fun x => bd x * 2 ^ r x
  let positions := fun x => nodes x * 2 ^ r x
  have hR : Dimension A r := shrinkDimension next hr
  have hn' : Word A nodes := hn.mul (Word.literal _)
  have hbd : Word A bd := hn'.mul (Word.literal _)
  have ha : Word A arcs := hbd.mul hR.span
  have hp : Word A positions := hn'.mul hR.span
  have src := dartBaseForm hb hp ha
  have dst := dartBaseForm (src.add ha) hp ha
  have wb := dst.add ha
  have rb := wb.add ha
  have child := rb.add ha
  dsimp only [NativeShrinkTransition.childInitial, NativeOrdered.banks]
  apply Columns.append _ (labelBank next hn' child hbd)
  exact Columns.append (twoDarts k₁ k₂ j (2 ^ next) flag hg hn hR hs hd hb)
    (numberedBank next hn' hr src dst hs wb rb child hbd)

/-- The terminal child uses the same two rank passes and emits the width and routing banks. -/
theorem terminalChild (k₁ k₂ j out : ℕ) (flag : Bool) {G : α → Tables}
    {n r slots desc base : α → ℕ} (hg : Graph (A := A) G) (hn : Word A n)
    (hr : Dimension A r) (hs : Word A slots) (hd : Word A desc) (hb : Word A base) :
    Columns A (fun x => (NativeTerminalTransition.childInitial k₁ k₂ (n x) j (r x) out
      (slots x) (desc x) (base x) (G x) flag (fun _ => 0)).regs) := by
  let nodes := fun x => n x * 2 ^ tagBits (2 ^ j)
  have hn' : Word A nodes := hn.mul (Word.literal _)
  have hp := hn'.mul hr.span
  have ha := (hn'.mul (Word.literal out)).mul hr.span
  have src := dartBaseForm hb hp ha
  have dst := dartBaseForm (src.add ha) hp ha
  have wb := dst.add ha
  have rb := wb.add ha
  dsimp only [NativeTerminalTransition.childInitial, NativeOrdered.banks]
  apply Columns.append (twoDarts k₁ k₂ j out flag hg hn hr hs hd hb)
  dsimp only [NativeChildScatter.initial]
  layout_arithmetic

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.LayoutForms

open WordRAM Geometry ShrinkVertexStep ForbiddenRows LayoutExpression

variable {α : Type} {d : ℕ} {env : α → Fin d → ℕ}

theorem interiorChild (k₁ k₂ j next : ℕ) (flag : Bool) {G : α → Tables}
    {n tail slots desc base : α → ℕ} (hg : Graph (env := env) G) (hn : Scalar env n)
    (hr : Scalar env tail) (hs : Scalar env slots) (hd : Scalar env desc) (hb : Scalar env base) :
    Bank env (fun x => (NativeShrinkTransition.childInitial k₁ k₂ (n x) j next (tail x)
      (slots x) (desc x) (base x) (G x) flag (fun _ => 0)).regs) :=
  RegisterForms.interiorChild (A := scalars env) k₁ k₂ j next flag hg hn
    (Scalar.dimension hr) hs hd hb

theorem terminalChild (k₁ k₂ j out : ℕ) (flag : Bool) {G : α → Tables}
    {n r slots desc base : α → ℕ} (hg : Graph (env := env) G) (hn : Scalar env n)
    (hr : Scalar env r) (hs : Scalar env slots) (hd : Scalar env desc) (hb : Scalar env base) :
    Bank env (fun x => (NativeTerminalTransition.childInitial k₁ k₂ (n x) j (r x) out
      (slots x) (desc x) (base x) (G x) flag (fun _ => 0)).regs) :=
  RegisterForms.terminalChild (A := scalars env) k₁ k₂ j out flag hg hn
    (Scalar.dimension hr) hs hd hb

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.LayoutForms
