/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDPointer
public import CslibFrontier.Computability.WordRAM.Trace.NativeClockOutputTape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDPointer
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDRawLookup
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Produce both live CD pointers at every native motif

The descriptor tape is scanned in motif order. For each actual motif,
the loop records the D pointer and C pointer in two consecutive cells.
These point to existing hidden words and preserve the old assignment.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedCDCompact

open WordRAM Geometry SixPartyLayout PlacementTable
open WordRAM.RegisterTrace.Compiler.PublicClock.NativeAux

private abbrev worker : Fin 53 → Fin 58 := Fin.castAdd 5
private abbrev index : Fin 58 := 53
private abbrev descriptors : Fin 58 := 54
private abbrev two : Fin 58 := 55
private abbrev four : Fin 58 := 56
private abbrev tmp : Fin 58 := 57
private abbrev atDesc : Fin 58 := worker (Fin.castAdd 20 (18 : Fin 33))
private abbrev atSide : Fin 58 := worker (Fin.castAdd 20 (19 : Fin 33))
private abbrev atWire : Fin 58 := worker (Fin.natAdd 33 (19 : Fin 20))
private abbrev answer : Fin 58 := worker NativePreparedCDPointer.result

private def address : Code .exact 58 := ram_exact[
  tmp ← index / two; tmp ← tmp * four; atDesc ← descriptors + tmp;
  atWire ← atDesc + two; atSide ← index % two]

private def read : Code .exact 58 := .seq address (NativePreparedCDPointer.code.rename worker)

private def initialRead (G : PlacementTable.Tables) (T : NativePreparedCDRawLookup.Arrays)
    (j r desc i : ℕ) (layout : Bool) (mem : ℕ → ℕ) : Data 58 :=
  NativeOrdered.banks (NativePreparedCDPointer.initial G T j r 0 layout false mem)
    ![i, desc, 2, 4, 0]

/-- The fixed read-only query is executed once per oriented motif argument. -/
def code : Code .exact 120 := OutputTape.loop read index answer

/-- Runtime graph tapes, descriptors and output-bank base initialize the fixed scan. -/
def initial (G : PlacementTable.Tables) (T : NativePreparedCDRawLookup.Arrays)
    (j r desc dst motifs : ℕ) (layout : Bool) (mem : ℕ → ℕ) : Data 120 :=
  OutputTape.initial (initialRead G T j r desc 0 layout mem).regs index dst (motifs * 2) mem

variable {K : Type} {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "Motifs" => bundleCount n j r * (3 * quarter (2 ^ j))

/-- All native inputs fit below the newly produced compact bank. -/
structure Below (G : PlacementTable.Tables) (T : NativePreparedCDRawLookup.Arrays)
    (n j r desc dst : ℕ) : Prop where
  graph : G.Allocated n (2 ^ j) dst
  routes : T.routes + n * 2 ^ j * 2 ^ shrinkBits j r ≤ dst
  widths : T.widths + n * 2 ^ j * 2 ^ shrinkBits j r ≤ dst
  hidden : T.hidden + n * 2 ^ shrinkBits j r * (2 ^ j + 2 ^ j) ≤ dst
  desc : desc + (bundleCount n j r * (3 * quarter (2 ^ j))) * 4 ≤ dst

private theorem read_exec {w base dst : ℕ} (G : PlacementTable.Tables)
    (T : NativePreparedCDRawLookup.Arrays) (i : Fin (Motifs * 2)) (mem : ℕ → ℕ)
    (below : Below G T n j r base dst) (room : Fits w dst) (oldFit : Fits w (n * H))
    (arcFit : Fits w (arcCount n j r)) (graph : G.Holds step mem)
    (descAt : ∀ m : Fin Motifs, mem (base + m.val * 4 + 2) =
      (arcNumber n _ _ (step.motifArc (step.motifAt m))).val)
    (routes : ∀ a, mem (T.routes + (arcNumber n _ _ a).val) =
      (arcNumber n _ _ (A.route a)).val)
    (widths : ∀ a, mem (T.widths + (arcNumber n _ _ a).val) = N.width a) :
    let m : Fin Motifs := ⟨i.val / 2, (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 i.isLt⟩
    let atC := decide (i.val % 2 = 1)
    ∃ y, ExecWithin w read (initialRead G T j r base i.val step.layout mem) y 46 ∧
      y.mem = mem ∧ y.regs answer =
        mem (T.hidden + NativePreparedCDPointer.hiddenIndex step (step.motifAt m) atC) := by
  intro m atC
  let desc := base + m.val * 4
  let x := initialRead G T j r base i.val step.layout mem
  have sideEq : atC.toNat = i.val % 2 := by
    by_cases h : i.val % 2 = 1
    · simp [atC, h]
    · simp [atC, h]
      omega
  have descFit : Fits w (desc + 2) := room.of_le (by
    have := below.desc
    have := m.isLt
    unfold desc
    omega)
  have dFit : Fits w desc := descFit.of_le (Nat.le_add_right ..)
  have offFit : Fits w (m.val * 4) := dFit.of_le (Nat.le_add_left ..)
  have mFit : Fits w m.val := offFit.of_le (Nat.le_mul_of_pos_right _ (by decide))
  have sFit : Fits w (i.val % 2) := descFit.of_le (by omega)
  let z := ((((x.set tmp m.val).set tmp (m.val * 4)).set atDesc desc).set atWire (desc + 2)).set
    atSide atC.toNat
  have pre : ExecWithin w address x z 5 := by
    have ix : x.regs index = i.val := rfl
    have bs : x.regs descriptors = base := rfl
    have tw : x.regs two = 2 := rfl
    have fo : x.regs four = 4 := rfl
    wram_exec [address, ix, bs, tw, fo, mFit, offFit, dFit, descFit, sFit, desc, z, sideEq, m]
    rw [← sideEq]
  have view : z.comap worker =
      NativePreparedCDPointer.initial G T j r desc step.layout atC mem := by
    apply Data.ext
    · funext k
      fin_cases k <;> rfl
    · rfl
  let a := step.motifArc (step.motifAt m)
  obtain ⟨y, native, same, out⟩ := NativePreparedCDPointer.exec step N G T (step.motifAt m) atC
    desc mem (descAt m) (routes a) (widths a) below.graph graph room descFit oldFit arcFit
    (room.of_le below.routes) (room.of_le below.widths) (room.of_le below.hidden)
  let result := y.extend worker z
  have inj : Function.Injective worker := Fin.castAdd_injective 53 5
  have run := (view.symm ▸ native).rename inj
  have resultView : result.comap worker = y := Data.comap_extend inj y z
  exact ⟨result, pre.seq run, (congrArg Data.mem resultView).trans same,
    (congrFun (congrArg Data.regs resultView) _).trans out⟩

/-- Produce the two live CD pointers for every actual motif, with the chosen hidden tape intact. -/
theorem exec {w base dst : ℕ} (G : PlacementTable.Tables) (T : NativePreparedCDRawLookup.Arrays)
    (mem : ℕ → ℕ) (below : Below G T n j r base dst)
    (fits : Fits w (dst + Motifs * 2)) (oldFit : Fits w (n * H)) (arcFit : Fits w (arcCount n j r))
    (graph : G.Holds step mem)
    (descAt : ∀ m : Fin Motifs, mem (base + m.val * 4 + 2) =
      (arcNumber n _ _ (step.motifArc (step.motifAt m))).val)
    (routes : ∀ a, mem (T.routes + (arcNumber n _ _ a).val) =
      (arcNumber n _ _ (A.route a)).val)
    (widths : ∀ a, mem (T.widths + (arcNumber n _ _ a).val) = N.width a) :
    ∃ y, ExecWithin w code (initial G T j r base dst Motifs step.layout mem) y
        (110 * (Motifs * 2) + 2) ∧
      (∀ (m : Fin Motifs) (atC : Bool), y.mem (dst + (m.val * 2 + atC.toNat)) =
        mem (T.hidden + NativePreparedCDPointer.hiddenIndex step (step.motifAt m) atC)) ∧
      ∀ a, a < dst ∨ dst + Motifs * 2 ≤ a → y.mem a = mem a := by
  let start := initialRead G T j r base 0 step.layout mem
  refine OutputTape.loop_pairs_exec (ticks := 46) read start.regs index answer dst Motifs mem
    (fun m atC => mem (T.hidden + NativePreparedCDPointer.hiddenIndex step (step.motifAt m) atC))
    ?_ fits
  intro m i keep
  let k := i.val
  let a : Fin Motifs := ⟨k / 2, by unfold k; omega⟩
  let atC := decide (k % 2 = 1)
  have startEq : (⟨Function.update start.regs index k, m⟩ : Data 58) =
      initialRead G T j r base k step.layout m := by
    apply Data.ext
    · funext z
      fin_cases z <;> rfl
    · rfl
  rw [startEq]
  have descriptors' (i : Fin Motifs) : m (base + i.val * 4 + 2) =
      (arcNumber n _ _ (step.motifArc (step.motifAt i))).val :=
    (keep _ (by have := below.desc; have := i.isLt; omega)).trans (descAt i)
  have routes' (a : Arc n D (shrinkBits j r)) :
      m (T.routes + (arcNumber n _ _ a).val) = (arcNumber n _ _ (A.route a)).val :=
    (keep _ ((Nat.add_lt_add_left (arcNumber n _ _ a).isLt _).trans_le
      below.routes)).trans (routes a)
  have widths' (a : Arc n D (shrinkBits j r)) :
      m (T.widths + (arcNumber n _ _ a).val) = N.width a :=
    (keep _ ((Nat.add_lt_add_left (arcNumber n _ _ a).isLt _).trans_le
      below.widths)).trans (widths a)
  obtain ⟨y, stepRun, mr, outAt⟩ := read_exec step N G T i m below
    (fits.of_le (Nat.le_add_right ..)) oldFit arcFit
    (G.holds_of_agree step below.graph graph keep) descriptors' routes' widths'
  let inward := step.geometry.cdIncoming (step.motifAt a) atC
  let arc := step.motifArc (step.motifAt a)
  let endpoint := if inward then A.route arc else arc
  have hidden := NativePreparedCDRawLookup.halfWire_lt endpoint inward
  refine ⟨y, stepRun, mr, outAt.trans (keep _ ?_)⟩
  change T.hidden + halfWireOrdinal D H (arcNumber n _ _ endpoint).val inward < dst
  exact (Nat.add_lt_add_left hidden _).trans_le below.hidden

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedCDCompact
