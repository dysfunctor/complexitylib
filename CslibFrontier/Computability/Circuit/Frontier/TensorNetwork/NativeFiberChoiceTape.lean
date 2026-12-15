/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPrivateShrinkVisits
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChoiceInputs
public import CslibFrontier.Computability.WordRAM.Copy
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPrivateShrinkVisits
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedFiberGuess
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalFieldTape

/-!
# The compact private choice tape of the selected shrinking visits

An occurrence in the actual forward list gets one contiguous literal word-per-bit slice.
All sites of that occurrence read the same compact tape for the selected terminal owner.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule
namespace NativeFiberChoiceTape

open SixPartyLayout NativeMotifInput WordRAM ShrinkVertexStep

variable {K : Type} [Field K] {S : ShrinkGrid K} {final : ℕ}
  (visits : List (ShrinkVisit S final)) (terminal : Fin final)

/-- One hidden assignment per actual visit occurrence and contributing child owner. -/
abbrev Choices :=
  (i : Fin visits.length) →
    let visit := visits.get i
    visit.step.FiberChoice visit.network visit.term (visit.after.owns terminal)

/-- Visit order is the physical order of the compact old and absorbed choice slices. -/
noncomputable def tape : FieldTape (Fin visits.length) visits.length :=
  ⟨Equiv.refl _, fun i => (visits.get i).privateBits terminal⟩

/-- The real compact tape assigned by one member of the private guess family. -/
noncomputable def bits (h : Choices visits terminal) : BitString (tape visits terminal).extent :=
  (tape visits terminal).pack fun i =>
    let visit := visits.get i
    visit.step.fiberChoiceBits visit.network visit.term (visit.after.owns terminal) (h i)

/-- Copying the compact representation preserves every contributing hidden assignment. -/
theorem bits_injective : Function.Injective (bits visits terminal) := by
  intro h k eq
  have words := (tape visits terminal).pack_injective eq
  funext i
  let visit := visits.get i
  apply visit.step.fiberChoiceBits_injective visit.network visit.term (visit.after.owns terminal)
  exact congrFun words i

/-- No site-wise duplication is charged in the compact physical tape. -/
theorem extent_eq :
    (tape visits terminal).extent = (visits.map (·.privateBits terminal)).sum := by
  let f (visit : ShrinkVisit S final) := visit.privateBits terminal
  change (∑ i : Fin visits.length, f (visits.get i)) = (visits.map f).sum
  simp only [← List.sum_ofFn, List.get_eq_getElem, List.ofFn_getElem_eq_map]

/-- Physical pointer into this occurrence's original compact hidden guess. -/
noncomputable def address (base : ℕ) (i : Fin visits.length) : ℕ :=
  base + ((tape visits terminal).slice i).start

/-- Every compact visit slice fits in the same charged arena. -/
theorem address_room (base : ℕ) (i : Fin visits.length) :
    base ≤ address visits terminal base i ∧
      address visits terminal base i + (visits.get i).privateBits terminal ≤
        base + (tape visits terminal).extent := by
  have before := ((tape visits terminal).slice i).endpoint
  exact ⟨Nat.le_add_right .., (Nat.add_assoc ..).le.trans (Nat.add_le_add_left before _)⟩

/-- A physical packed tape supplies the exact native compact argument of every visit. -/
theorem read (h : Choices visits terminal) {base : ℕ} {mem : ℕ → ℕ}
    (image : ChoiceTapeAt (bits visits terminal h) base mem) (i : Fin visits.length) :
    let visit := visits.get i
    ChoiceTapeAt
      (visit.step.fiberChoiceBits visit.network visit.term (visit.after.owns terminal) (h i))
      (address visits terminal base i) mem := by
  intro visit j
  exact image.read (tape visits terminal)
    (fun k => let u := visits.get k
      u.step.fiberChoiceBits u.network u.term (u.after.owns terminal) (h k)) i j

/-- Public copy registers, using one address pair and the charged ambient size. -/
noncomputable def initial (src dst : ℕ) (mem : ℕ → ℕ) : Data 7 :=
  ⟨![src, dst, (tape visits terminal).extent, 0, 0, 0, 0], mem⟩

/-- Materialize the compact shrinking choice bank in one native pass. Every visit sees its
own typed packed word, and the total number of written words is the exact shrinking charge. -/
theorem copy_exec (h : Choices visits terminal) {w src dst : ℕ} (mem : ℕ → ℕ)
    (image : ChoiceTapeAt (bits visits terminal h) src mem) (one : Fits w 1)
    (sep : src + (tape visits terminal).extent ≤ dst)
    (room : Fits w (dst + (tape visits terminal).extent)) :
    ∃ y, ExecWithin w ArrayCopy.exactProgram (initial visits terminal src dst mem) y
        (7 * (visits.map (·.privateBits terminal)).sum + 4) ∧
      ChoiceTapeAt (bits visits terminal h) dst y.mem ∧
      (∀ i : Fin visits.length, let visit := visits.get i
        ChoiceTapeAt
          (visit.step.fiberChoiceBits visit.network visit.term (visit.after.owns terminal) (h i))
          (address visits terminal dst i) y.mem) ∧
      ∀ a, a < dst ∨ dst + (tape visits terminal).extent ≤ a → y.mem a = mem a := by
  let x := initial visits terminal src dst mem
  have sourceRoom : Fits w (src + (tape visits terminal).extent) :=
    room.of_le (sep.trans (Nat.le_add_right ..))
  obtain ⟨y, run, output, _⟩ :=
    ArrayCopy.exec_exact_with_registers x one sourceRoom room (Or.inl sep)
  have packed : ChoiceTapeAt (bits visits terminal h) dst y.mem := by
    intro i
    rw [output]
    exact (ArrayCopy.copyPrefix_read i.isLt).trans (image i)
  have clock : x.regs ArrayCopy.len = (visits.map (·.privateBits terminal)).sum :=
    extent_eq visits terminal
  refine ⟨y, clock ▸ run, packed, read visits terminal h packed, ?_⟩
  intro a outside
  rw [output]
  exact ArrayCopy.copyPrefix_outside
    (show ¬(dst ≤ a ∧ a < dst + (tape visits terminal).extent) by omega)

end NativeFiberChoiceTape
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule
