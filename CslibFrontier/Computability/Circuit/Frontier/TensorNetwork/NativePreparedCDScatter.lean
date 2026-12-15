/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDCompact
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPartyRecordOrder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDSource
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.PreservesMask

/-!
# Place the live CD pointers at their actual party-record ordinals

The fixed scatter writes the two demand columns in each motif row.
Every other party field and every original hidden word is retained.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedCDScatter

open WordRAM Geometry SixPartyLayout PlacementTable

/-- The demand column used by the actual selected C or D party. -/
def column (layout atC : Bool) : Fin 32 :=
  (PartyRecordOrder.column layout).symm ⟨cdParty atC, .inr (.inl ())⟩

/-- The two party columns occupy distinct cells of the native record row. -/
theorem column_injective (layout : Bool) : Function.Injective (column layout) := by
  intro a b h
  have keys := (PartyRecordOrder.column layout).symm.injective h
  have parties := congrArg Sigma.fst keys
  cases a <;> cases b <;> simp [cdParty] at parties ⊢

/-- Exact old-ordinal address of the selected party demand's raw pointer. -/
def location (base : ℕ) (layout : Bool) (i : ℕ) (atC : Bool) : ℕ :=
  base + i * 32 + (column layout atC).val

/-- Numeric occurrence address for either member of a pair of distinct columns. -/
def locationFor (base : ℕ) (columns : Bool → Fin 32) (i : ℕ) (side : Bool) : ℕ :=
  base + i * 32 + (columns side).val

/-- The within-motif column and motif ordinal are both recovered from the address. -/
theorem locationFor_injective (base : ℕ) (columns : Bool → Fin 32)
    (columnsDistinct : Function.Injective columns) :
    Function.Injective (fun row : ℕ × Bool => locationFor base columns row.fst row.snd) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have ha := (columns a).isLt
  have hb := (columns b).isLt
  change base + i * 32 + (columns a).val = base + j * 32 + (columns b).val at h
  have ij : i = j := by omega
  have eq : a = b := columnsDistinct (Fin.ext (by omega))
  rw [ij, eq]

/-- CD demand addresses are distinct for distinct original motif and side pairs. -/
theorem location_injective (base : ℕ) (layout : Bool) :
    Function.Injective (fun row : ℕ × Bool => location base layout row.fst row.snd) :=
  locationFor_injective base (column layout) (column_injective layout)

private abbrev cursor : Fin 14 := 0
private abbrev stop : Fin 14 := 1
private abbrev source : Fin 14 := 2
private abbrev dest : Fin 14 := 3
private abbrev dColumn : Fin 14 := 4
private abbrev cColumn : Fin 14 := 5
private abbrev one : Fin 14 := 6
private abbrev two : Fin 14 := 7
private abbrev stride : Fin 14 := 8
private abbrev input : Fin 14 := 9
private abbrev motifRow : Fin 14 := 10
private abbrev addr : Fin 14 := 11
private abbrev pointer : Fin 14 := 12

private def visit : Code .exact 14 := ram_exact[
  input ← cursor * two; input ← source + input; pointer ← *input;
  motifRow ← cursor * stride; motifRow ← dest + motifRow;
  addr ← motifRow + dColumn; *addr ← pointer;
  input ← input + one; pointer ← *input;
  addr ← motifRow + cColumn; *addr ← pointer; cursor ← cursor + one]

/-- Fixed native loop writing the C and D demand slots of each actual motif. -/
def code : Code .exact 14 := .loop (.lt cursor stop) visit

/-- The two supplied columns are fixed for the duration of the scatter. -/
def initialColumns (columns : Bool → Fin 32) (n src dst : ℕ) (mem : ℕ → ℕ) : Data 14 :=
  ⟨![0, n, src, dst, (columns false).val, (columns true).val, 1, 2, 32, 0, 0, 0, 0, 0], mem⟩

/-- The two CD column registers depend on the public layout word. -/
def initial (layout : Bool) (n src dst : ℕ) (mem : ℕ → ℕ) : Data 14 :=
  initialColumns (column layout) n src dst mem

/-- Scatter both supplied columns while preserving every other address. -/
theorem execColumns {w motifs src dst : ℕ} (columns : Bool → Fin 32)
    (columnsDistinct : Function.Injective columns) (f : Fin motifs → Bool → ℕ) (mem : ℕ → ℕ)
    (table : ∀ (i : Fin motifs) (atC : Bool), mem (src + (i.val * 2 + atC.toNat)) = f i atC)
    (before : src + motifs * 2 ≤ dst) (room : Fits w (dst + motifs * 32)) :
    ∃ y, ExecWithin w code (initialColumns columns motifs src dst mem) y (14 * motifs + 2) ∧
      (∀ (i : Fin motifs) (atC : Bool), y.mem (locationFor dst columns i.val atC) = f i atC) ∧
      ∀ a, (∀ (i : Fin motifs) (atC : Bool), a ≠ locationFor dst columns i.val atC) →
        y.mem a = mem a := by
  let x := initialColumns columns motifs src dst mem
  let stable (z : Data 14) := ∀ k : Fin 14, 0 < k.val ∧ k.val < 9 → z.regs k = x.regs k
  let I (n : ℕ) (z : Data 14) : Prop :=
    stable z ∧
    (∀ (i : Fin motifs) (side : Bool), i.val < n →
      z.mem (locationFor dst columns i.val side) = f i side) ∧
    ∀ a, (∀ (i : Fin motifs) (side : Bool), a ≠ locationFor dst columns i.val side) →
      z.mem a = mem a
  have start : I 0 x := ⟨fun _ _ => rfl, fun _ _ h => (Nat.not_lt_zero _ h).elim,
    fun _ _ => rfl⟩
  have stepRun (z : Data 14) (hz : I (z.regs cursor) z) (go : z.regs cursor < motifs) :
      ∃ next, ExecWithin w visit z next 12 ∧ I (z.regs cursor + 1) next ∧
        next.regs cursor = z.regs cursor + 1 := by
    obtain ⟨keep, past, frame⟩ := hz
    have arg (k : Fin 14) (hk : 0 < k.val ∧ k.val < 9 := by decide) := keep k hk
    let i : Fin motifs := ⟨z.regs cursor, go⟩
    let row := dst + i.val * 32
    let sourceRow := src + i.val * 2
    let atD := locationFor dst columns i.val false
    let atC := locationFor dst columns i.val true
    have smaller (a : ℕ) (h : a < dst) : z.mem a = mem a :=
      frame a (fun _ _ eq => by unfold locationFor at eq; omega)
    have iLt := i.isLt
    have hmD := (columns false).isLt
    have hmC := (columns true).isLt
    have earlier : sourceRow + 1 < dst := by unfold sourceRow; omega
    have src2 : Fits w (i.val * 2) := room.of_le (by unfold sourceRow at earlier; omega)
    have src1 : Fits w sourceRow := room.of_le (by omega)
    have srcEnd : Fits w (sourceRow + 1) := room.of_le (by omega)
    have dst32 : Fits w (i.val * 32) := room.of_le (by omega)
    have dstRow : Fits w row := room.of_le (by unfold row; omega)
    have dFit : Fits w atD := room.of_le (by unfold atD locationFor; omega)
    have cFit : Fits w atC := room.of_le (by unfold atC locationFor; omega)
    have nextFit : Fits w (i.val + 1) := room.of_le (by omega)
    have aD : z.mem sourceRow = f i false := (smaller _ (by omega)).trans (table i false)
    have aC : z.mem (sourceRow + 1) = f i true := (smaller _ earlier).trans (by
      simpa only [sourceRow, Bool.toNat_true, Nat.add_assoc] using table i true)
    have srcAt : z.regs source = src := arg source
    have dstAt : z.regs dest = dst := arg dest
    have dCol : z.regs dColumn = (columns false).val := arg dColumn
    have cCol : z.regs cColumn = (columns true).val := arg cColumn
    have unit : z.regs one = 1 := arg one
    have pair : z.regs two = 2 := arg two
    have strideAt : z.regs stride = 32 := arg stride
    have zI : z.regs cursor = i.val := rfl
    have ds : sourceRow + 1 ≠ atD := by unfold atD locationFor; omega
    obtain ⟨y, run, next, cells⟩ : ∃ y, ExecWithin w visit z y 12 ∧
        y.regs cursor = i.val + 1 ∧
        y.mem = Function.update (Function.update z.mem atD (f i false)) atC (f i true) := by
      wram_exec [visit, zI, srcAt, dstAt, dCol, cCol, unit, pair, strideAt, src2, src1,
        srcEnd, dst32, dstRow, dFit, cFit, nextFit, aD, aC, row, sourceRow, atD, atC,
        locationFor, ds]
      exact ⟨rfl, rfl⟩
    have unchanged (a : ℕ) (hd : a ≠ atD) (hc : a ≠ atC) : y.mem a = z.mem a := by
      rw [cells, Function.update_of_ne hc, Function.update_of_ne hd]
    have mask := Code.preserves_of_preservesAllPred
      (P := fun k : Fin 14 => 0 < k.val ∧ k.val < 9) (c := visit) (by decide)
    refine ⟨y, run, ⟨fun k hk => (run.regs_eq (mask k hk)).trans (keep k hk),
      ?_, ?_⟩, next⟩
    · intro j side hj
      by_cases eq : j = i
      · subst j
        cases side
        · rw [cells]
          have ne : atD ≠ atC := fun h => by
            have eq := locationFor_injective dst columns columnsDistinct
              (a₁ := (i.val, false)) (a₂ := (i.val, true)) h
            cases eq
          exact (Function.update_of_ne ne ..).trans (Function.update_self ..)
        · rw [cells, Function.update_self]
      · have lt : j.val < i.val := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj)
          (fun h => eq (Fin.ext h))
        have sep (b : Bool) :
            locationFor dst columns j.val side ≠ locationFor dst columns i.val b := by
          intro h
          have same := locationFor_injective dst columns columnsDistinct
            (a₁ := (j.val, side)) (a₂ := (i.val, b)) h
          exact eq (Fin.ext (congrArg Prod.fst same))
        exact (unchanged _ (sep false) (sep true)).trans (past j side lt)
    · intro a safe
      exact (unchanged a (safe i false) (safe i true)).trans (frame a safe)
  obtain ⟨y, run, ⟨_, finish, frame⟩, _⟩ := ExecWithin.loop_count
    (index := cursor) (limit := stop) (N := motifs) (x := x) I (fun _ h => h.1 stop (by decide))
    stepRun (Nat.zero_le _) start
  refine ⟨y, ?_, fun i side => finish i side i.isLt, frame⟩
  change ExecWithin w (.loop (.lt cursor stop) visit) x y _
  simpa only [show x.regs cursor = 0 from rfl, Nat.sub_zero, Nat.mul_comm motifs] using run

/-- Scatter all live CD pointers while preserving every other address. -/
theorem exec {w motifs src dst : ℕ} (layout : Bool) (f : Fin motifs → Bool → ℕ) (mem : ℕ → ℕ)
    (table : ∀ (i : Fin motifs) (atC : Bool), mem (src + (i.val * 2 + atC.toNat)) = f i atC)
    (before : src + motifs * 2 ≤ dst) (room : Fits w (dst + motifs * 32)) :
    ∃ y, ExecWithin w code (initial layout motifs src dst mem) y (14 * motifs + 2) ∧
      (∀ (i : Fin motifs) (atC : Bool), y.mem (location dst layout i.val atC) = f i atC) ∧
      ∀ a, (∀ (i : Fin motifs) (atC : Bool), a ≠ location dst layout i.val atC) →
        y.mem a = mem a :=
  execColumns (column layout) (column_injective layout) f mem table before room

variable {K : Type} {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "Motifs" => bundleCount n j r * (3 * quarter (2 ^ j))

/-- Both CD columns across the complete physical shrinking level. -/
def rawBankCode : Code .exact 134 :=
  NativeOrdered.followedBy NativePreparedCDCompact.code code

/-- The compact scratch band precedes the original-index pointer bank. -/
def rawBankInitial (G : PlacementTable.Tables) (T : NativePreparedCDRawLookup.Arrays)
    (j r desc compact raw motifs : ℕ) (layout : Bool) (mem : ℕ → ℕ) : Data 134 :=
  NativeOrdered.banks (NativePreparedCDCompact.initial G T j r desc compact motifs layout mem)
    (initial layout motifs compact raw mem).regs

/-- Populate every C and D entry of the actual unsorted party raw pointer bank. -/
theorem rawBank_exec {w desc compact raw : ℕ} (G : PlacementTable.Tables)
    (T : NativePreparedCDRawLookup.Arrays) (mem : ℕ → ℕ)
    (below : NativePreparedCDCompact.Below G T n j r desc compact)
    (before : compact + Motifs * 2 ≤ raw) (fits : Fits w (raw + Motifs * 32))
    (oldFit : Fits w (n * H)) (arcFit : Fits w (arcCount n j r)) (graph : G.Holds step mem)
    (descAt : ∀ m : Fin Motifs, mem (desc + m.val * 4 + 2) =
      (arcNumber n _ _ (step.motifArc (step.motifAt m))).val)
    (routes : ∀ a, mem (T.routes + (arcNumber n _ _ a).val) =
      (arcNumber n _ _ (A.route a)).val)
    (widths : ∀ a, mem (T.widths + (arcNumber n _ _ a).val) = N.width a) :
    ∃ y, ExecWithin w rawBankCode
      (rawBankInitial G T j r desc compact raw Motifs step.layout mem) y (234 * Motifs + 4) ∧
      (∀ (m : Fin Motifs) (atC : Bool), y.mem (location raw step.layout m.val atC) =
        mem (T.hidden + NativePreparedCDPointer.hiddenIndex step (step.motifAt m) atC)) ∧
      ∀ a, (a < compact ∨ compact + Motifs * 2 ≤ a) →
        (∀ (i : Fin Motifs) (atC : Bool), a ≠ location raw step.layout i.val atC) →
        y.mem a = mem a := by
  obtain ⟨x, compute, values, beforeFrame⟩ := NativePreparedCDCompact.exec step N G T mem below
    (fits.of_le (before.trans (Nat.le_add_right ..))) oldFit arcFit graph descAt routes widths
  obtain ⟨y, scatter, out, afterFrame⟩ := exec step.layout _ x.mem values before fits
  obtain ⟨z, combined, final⟩ := NativeOrdered.followedBy_exec compute scatter
  refine ⟨z, ?_, fun i atC => (congrFun final _).trans (out i atC), ?_⟩
  · exact combined.mono (by omega)
  · intro a outside noCollision
    rw [final, afterFrame a noCollision, beforeFrame a outside]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedCDScatter
