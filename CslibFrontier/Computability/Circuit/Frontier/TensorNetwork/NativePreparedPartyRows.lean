/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyRom
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPartyRecordOrder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyRom
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePlacementOwner
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRoleAddress
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Native party-record rows for exact stable grouping

Scan motif rows and the 32 fixed local columns in their physical order.
For each row, read its role from the installed ROM and compute the actual
owner from the CD descriptor and selected layout. Emit owner and ordinal
for the stable grouping of the prepared party records.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePreparedPartyRows

open WordRAM WordRAM.Realization Geometry SixPartyLayout ShrinkVertexStep

private abbrev low : Fin 33 → Fin 50 := Fin.castAdd 17
private abbrev src : Fin 50 := low 0
private abbrev first : Fin 50 := low 6
private abbrev desc : Fin 50 := low 18
private abbrev role : Fin 50 := low 19
private abbrev result : Fin 50 := low NativeRoleAddress.result
private abbrev cursor : Fin 50 := 33
private abbrev stop : Fin 50 := 34
private abbrev descriptors : Fin 50 := 35
private abbrev rom : Fin 50 := 36
private abbrev rows : Fin 50 := 37
private abbrev cols : Fin 50 := 38
private abbrev four : Fin 50 := 39
private abbrev one : Fin 50 := 40
private abbrev picked : Fin 50 := 41
private abbrev ptr : Fin 50 := 42

private abbrev arg1 : Fin 50 := low 1
private abbrev arg2 : Fin 50 := low 2
private abbrev arg3 : Fin 50 := low 3
private abbrev arg4 : Fin 50 := low 4
private abbrev arg5 : Fin 50 := low 5
private abbrev arg13 : Fin 50 := low 13
private abbrev arg14 : Fin 50 := low 14
private abbrev saved1 : Fin 50 := 43
private abbrev saved2 : Fin 50 := 44
private abbrev saved3 : Fin 50 := 45
private abbrev saved4 : Fin 50 := 46
private abbrev saved5 : Fin 50 := 47
private abbrev saved13 : Fin 50 := 48
private abbrev saved14 : Fin 50 := 49

private def select : Code .exact 50 := ram_exact[
  ptr ← cursor / cols; ptr ← ptr * four; desc ← descriptors + ptr;
  ptr ← cursor % cols; ptr ← ptr * four; ptr ← rom + ptr; role ← *ptr;
  first ← picked; src ← #0;
  arg1 ← saved1; arg2 ← saved2; arg3 ← saved3; arg4 ← saved4; arg5 ← saved5;
  arg13 ← saved13; arg14 ← saved14]

private def store : Code .exact 50 := ram_exact[
  ptr ← cursor + cursor; ptr ← rows + ptr; *ptr ← result;
  ptr ← ptr + one; *ptr ← cursor; cursor ← cursor + one]

private def visit : Code .exact 50 :=
  .seq select (.seq (NativeRoleAddress.code.rename low) store)

/-- The fixed row loop executes the actual role lookup once per emitted party record. -/
def code : Code .exact 50 := .loop (.lt cursor stop) visit

/-- Set the public graph, tape and dimension registers before scanning the full record order. -/
@[expose] def initial (T : Tables) (j r count descBase romBase base : ℕ)
    (flag : Bool) (mem : ℕ → ℕ) : Data 50 :=
  let q := NativeOwner.queryInitial T j r flag 0 mem
  NativeOrdered.banks (NativeOrdered.banks q (fun _ : Fin 15 => 0))
    ![0, count, descBase, romBase, base, 32, 4, 1, flag.toNat, 0,
      q.regs 1, q.regs 2, q.regs 3, q.regs 4, q.regs 5, q.regs 13, q.regs 14]

/-- The complete loop has 89 ticks per fixed-width record and two exit ticks. -/
@[expose] def time (count : ℕ) : ℕ := 89 * count + 2

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "M" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "V" => (n * 2 ^ tagBits (2 ^ j)) * 2 ^ r

/-- From the actual old graph, numbered motif descriptors and fixed column ROM, write the
exact rows consumed by the stable party-record grouping. -/
theorem exec {w : ℕ} (T : Tables) (descBase romBase base : ℕ) (mem : ℕ → ℕ)
    (allocated : T.Allocated n (2 ^ j) base) (graph : T.Holds step mem)
    (descEnd : descBase + M * 4 ≤ base) (romEnd : romBase + 128 ≤ base)
    (descriptor : ∀ i : Fin M, mem (descBase + i.val * 4 + 2) =
      (arcNumber n _ _ (step.motifArc (step.motifAt i))).val)
    (roles : PartyRecordOrder.NativeRom.Stored step.layout romBase mem)
    (sourceFit : Fits w (arcCount n j r)) (oldFit : Fits w (n * 2 ^ shrinkBits j r))
    (childFit : Fits w V) (room : Fits w (base + 2 * (M * 32))) :
    ∃ y, ExecWithin w code (initial T j r (M * 32) descBase romBase base step.layout mem) y
        (time (M * 32)) ∧
      (∀ a : Fin (M * 32), y.mem (base + 2 * a.val) = (step.partyRowOwner a).val ∧
        y.mem (base + 2 * a.val + 1) = a.val) ∧
      ∀ a, a < base ∨ base + 2 * (M * 32) ≤ a → y.mem a = mem a := by
  let count := M * 32
  let x := initial T j r count descBase romBase base step.layout mem
  let steady (k : Fin 50) := (7 ≤ k.val ∧ k.val ≤ 12) ∨
    (34 ≤ k.val ∧ k.val ≤ 41) ∨ 43 ≤ k.val
  let Stable (z : Data 50) := ∀ k : Fin 50, steady k → z.regs k = x.regs k
  have baseFit := room.of_le (Nat.le_add_right ..)
  have zeroFit : Fits w 0 := fits_zero w
  have advance (z : Data 50) (i : Fin count) (atI : z.regs cursor = i.val)
      (stable : Stable z) (frame : ∀ a < base, z.mem a = mem a) :
      ∃ y, ExecWithin w visit z y 87 ∧ y.regs cursor = i.val + 1 ∧ Stable y ∧
        y.mem = Function.update (Function.update z.mem (base + 2 * i.val)
          (step.partyRowOwner i).val) (base + 2 * i.val + 1) i.val := by
    have arg (k : Fin 50) (hk : steady k := by decide) := stable k hk
    let split : Fin M × Fin 32 := finProdFinEquiv.symm i
    let a := split.fst
    let c := split.snd
    have i_eq : finProdFinEquiv (a, c) = i := finProdFinEquiv.apply_symm_apply i
    obtain ⟨isRow, typedRow⟩ := step.partyRow_word a c
    rw [show finProdFinEquiv (a, c) = i from i_eq] at isRow typedRow
    let p := (PartyRecordOrder.column step.layout c).fst
    let label := SixPartyLayout.site step.layout p
    let owner := (step.partyRowOwner i).val
    have ownerEq :
        (step.slotPositionNumber (step.geometry.roleSite step.layout (step.motifAt a) label)).val =
          owner := by
      unfold owner partyRowOwner
      rw [typedRow]
      rfl
    have quotient : i.val / 32 = a.val := by
      rw [isRow, Nat.mul_comm a.val, Nat.mul_add_div (by decide : 0 < 32),
        Nat.div_eq_of_lt c.isLt, Nat.add_zero]
    have remainder : i.val % 32 = c.val := by
      rw [isRow, Nat.mul_comm a.val, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt c.isLt]
    have descLt : a.val * 4 + 2 < M * 4 := by
      have le := Nat.mul_le_mul_right 4 a.isLt
      omega
    have romLt : c.val * 4 < 128 := by have := c.isLt; omega
    have descFit := baseFit.of_le ((Nat.add_lt_add_left descLt _).le.trans descEnd)
    have fitDescAt : Fits w (descBase + a.val * 4) := descFit.of_le (by omega)
    have fitDescOff : Fits w (a.val * 4) := fitDescAt.of_le (Nat.le_add_left ..)
    have fitMotif : Fits w a.val := fitDescOff.of_le (by omega)
    have fitRomAt := baseFit.of_le ((Nat.add_lt_add_left romLt _).le.trans romEnd)
    have fitColOff : Fits w (c.val * 4) := fitRomAt.of_le (Nat.le_add_left ..)
    have fitCol : Fits w c.val := fitColOff.of_le (by omega)
    have atCols : z.regs cols = 32 := arg cols
    have atFour : z.regs four = 4 := arg four
    have atDesc : z.regs descriptors = descBase := arg descriptors
    have atRom : z.regs rom = romBase := arg rom
    have atFlag : z.regs picked = step.layout.toNat := arg picked
    have readRole : z.mem (romBase + c.val * 4) = NativeRoleAddress.roleWord label := by
      rw [frame _ ((Nat.add_lt_add_left romLt _).trans_le romEnd)]
      have hit := (roles c 0).trans (PartyRecordOrder.words_role step.layout c)
      simpa only [Fin.val_zero, Nat.add_zero] using hit
    let q := NativeOwner.queryInitial T j r step.layout 0 mem
    have s1 : z.regs saved1 = q.regs 1 := arg saved1
    have s2 : z.regs saved2 = q.regs 2 := arg saved2
    have s3 : z.regs saved3 = q.regs 3 := arg saved3
    have s4 : z.regs saved4 = q.regs 4 := arg saved4
    have s5 : z.regs saved5 = q.regs 5 := arg saved5
    have s13 : z.regs saved13 = q.regs 13 := arg saved13
    have s14 : z.regs saved14 = q.regs 14 := arg saved14
    obtain ⟨a', choose, amem, aDesc, aRole, ready⟩ :
        ∃ a', ExecWithin w select z a' 16 ∧ a'.mem = z.mem ∧
          a'.regs desc = descBase + a.val * 4 ∧ a'.regs role = NativeRoleAddress.roleWord label ∧
          NativeOwner.QueryReady T j r step.layout 0 ((a'.comap low).comap (Fin.castAdd 15)) := by
      wram_exec [select, atI, atCols, atFour, atDesc, atRom, atFlag, quotient, remainder,
        fitMotif, fitCol, fitDescOff, fitDescAt, fitColOff, fitRomAt, readRole, zeroFit,
        s1, s2, s3, s4, s5, s13, s14]
      refine ⟨rfl, rfl, rfl, ?_⟩
      intro k hk
      fin_cases k <;> first
      | rfl
      | exact arg _ (by decide)
      | exact ((by decide : ¬ (15 : ℕ) < 15) hk).elim
      | exact ((by decide : ¬ (16 : ℕ) < 15) hk).elim
      | exact ((by decide : ¬ (17 : ℕ) < 15) hk).elim
    have readDesc : a'.mem (descBase + a.val * 4 + 2) =
        (arcNumber n _ _ (step.motifArc (step.motifAt a))).val := by
      have below : descBase + a.val * 4 + 2 < base := by
        simpa only [Nat.add_assoc] using
          (Nat.add_lt_add_left descLt descBase).trans_le descEnd
      rw [amem, frame _ below]
      exact descriptor a
    let inner := a'.comap low
    have graphAt : T.Holds step inner.mem := by
      change T.Holds step a'.mem
      rw [amem]
      exact T.holds_of_agree step allocated graph frame
    have native := NativeRoleAddress.exec T step inner (step.motifAt a) label
      aDesc aRole readDesc ready allocated graphAt baseFit descFit sourceFit oldFit childFit
    obtain ⟨b, compute, ⟨bmem, bRole⟩, _⟩ :=
      ExecWithin.rename_post (Fin.castAdd_injective 33 17) native
    have bStable (k : Fin 50) (hk : steady k) : b.regs k = x.regs k :=
      ((choose.seq compute).regs_eq
        (Code.preserves_of_preservesAllPred (P := steady) (by decide) k hk)).trans (stable k hk)
    have bSame : b.mem = z.mem := bmem.trans amem
    have bOwner : b.regs result = owner := bRole.trans ownerEq
    have bOutput : b.regs rows = base := bStable rows (by decide)
    have bOne : b.regs one = 1 := bStable one (by decide)
    have bRow : b.regs cursor = i.val := ((choose.seq compute).regs_eq
      (Code.preserves_of_preservesAllPred (P := fun k => k = cursor) (by decide) _ rfl)).trans atI
    have isLt := i.isLt
    have doubleFit := room.of_le (by omega : i.val + i.val ≤ base + 2 * count)
    have addrFit := room.of_le (by omega : base + (i.val + i.val) ≤ base + 2 * count)
    have plusFit := room.of_le (by omega : base + (i.val + i.val) + 1 ≤ base + 2 * count)
    have incrFit := room.of_le (by omega : i.val + 1 ≤ base + 2 * count)
    let addr := base + 2 * i.val
    let written := Function.update (Function.update z.mem addr owner) (addr + 1) i.val
    obtain ⟨y, put, yRow, yMem⟩ : ∃ y, ExecWithin w store b y 6 ∧
        y.regs cursor = i.val + 1 ∧ y.mem = written := by
      wram_exec [store, bRow, bOne, bOutput, bOwner, doubleFit, addrFit, plusFit, incrFit]
      exact ⟨rfl, by
        simp only [written, addr, Data.write_mem, Data.set_mem, bSame, Nat.two_mul]⟩
    have total : ExecWithin w visit z y 87 := choose.seq (compute.seq put)
    refine ⟨y, total, yRow, ?_, yMem⟩
    intro k hk
    exact (put.regs_eq (Code.preserves_of_preservesAllPred (P := steady)
      (by decide) k hk)).trans (bStable k hk)
  obtain ⟨y, run, _, entries, frame⟩ := scanPairs (base := base)
    cursor stop visit (fun i => (step.partyRowOwner i).val) Fin.val Stable x rfl
    (fun _ _ => rfl) (fun _ stable => stable stop (by decide)) advance
  exact ⟨y, run, entries, frame⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePreparedPartyRows
