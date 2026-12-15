/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOwnerScheduleStep
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLoop
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOwnerScheduleStep
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedOwnerMasks

/-!
# Complete native schedule for backward numbered owner masks

The one-word terminal ordinal seeds the mask arena. A fixed register bank
then walks the public step rows in reverse chronological order. Each output
mask is preserved for the later private gather at that numbered level.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule

open WordRAM PlacementTable PlacementTable.NativeBlock
open ShrinkVertexStep.NativePreparedOwnerMasks

/-- A physical path from the original numbered graph to the selected terminal graph. -/
inductive Path : ℕ → ℕ → Type 1
  | nil (size : ℕ) : Path size size
  | cons {old next final : ℕ} (step : Step old next) (tail : Path next final) : Path old final

namespace Path

variable {old final : ℕ}

/-- The actual terminal ordinal of an old numbered vertex. -/
def owner : {old final : ℕ} → Path old final → Fin old → Fin final
  | _, _, .nil _ => id
  | _, _, .cons step tail => tail.owner ∘ step.owner

/-- At the end of a path every position is its own owner. -/
theorem owner_nil (size : ℕ) : (nil size).owner = id := by
  rw [owner]

/-- Ownership along a path composes the first transition with the remaining path. -/
theorem owner_cons {next : ℕ} (step : Step old next) (tail : Path next final) :
    (cons step tail).owner = tail.owner ∘ step.owner := by
  rw [owner]

/-- Number of public argument rows after the terminal seed. -/
def length : {old final : ℕ} → Path old final → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ tail => tail.length + 1

/-- Arena occupied by every mask, beginning at the terminal layer. -/
def space : {old final : ℕ} → Path old final → ℕ
  | _, _, .nil n => n
  | _, _, @cons n _ _ _ tail => tail.space + n

/-- Start of the mask at the path's first level. -/
def beginMask (path : Path old final) (base : ℕ) : ℕ :=
  match path with
  | .nil _ => base
  | .cons _ tail => base + tail.space

/-- Deterministic time of the backwards steps, apart from the terminal initialization. -/
def work : {old final : ℕ} → Path old final → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons step tail => tail.work + step.ticks

/-- The selected path's ordinal test evaluated at the initial numbered vertices. -/
def active (path : Path old final) (v : Fin final) (i : Fin old) : Bool :=
  decide (path.owner i = v)

/-- The original graph data and public numerical radices, without any supplied mask. -/
def Inputs : {old final : ℕ} → Path old final → ℕ → ℕ → (ℕ → ℕ) → Prop
  | _, _, .nil _, _, _, _ => True
  | _, _, .cons step tail, w, base, mem =>
    step.Inputs base mem ∧ step.FitsRadices w ∧ tail.Inputs w base mem

/-- Store the public register rows in the order the backwards execution reads them. -/
def Rows : {old final : ℕ} → Path old final → ℕ → ℕ → (ℕ → ℕ) → Prop
  | _, _, .nil _, _, _, _ => True
  | _, _, .cons step tail, rowBase, base, mem =>
    tail.Rows rowBase base mem ∧
      ∀ i : Fin 34, mem (rowBase + 34 * tail.length + i.val) =
        step.registers (tail.beginMask base) (base + tail.space) i

/-- The physical mask at every level is the pullback of the one terminal choice. -/
def Masks : {old final : ℕ} → (path : Path old final) → Fin final → ℕ → (ℕ → ℕ) → Prop
  | _, _, .nil n, v, base, mem => Step.Mask ((Path.nil n).active v) base mem
  | _, _, path@(.cons _ tail), v, base, mem =>
    Step.Mask (path.active v) (path.beginMask base) mem ∧ tail.Masks v base mem

/-- Each suffix of a verified mask schedule provides the mask at its initial level. -/
theorem Masks.head {path : Path old final} {v : Fin final} {base : ℕ} {mem : ℕ → ℕ}
    (masks : path.Masks v base mem) : Step.Mask (path.active v) (path.beginMask base) mem := by
  cases path with
  | nil => exact masks
  | cons => exact masks.1

/-- A suffix points into the actual forward order of one numbered path. -/
inductive Suffix (rest : Path old final) : {n : ℕ} → Path n final → Prop
  | here : Suffix rest rest
  | earlier {n m : ℕ} (step : Step n m) {tail : Path m final} :
      Suffix rest tail → Suffix rest (.cons step tail)

theorem Suffix.trans {middle start : ℕ} {rest : Path old final}
    {tail : Path middle final} {path : Path start final} (h : rest.Suffix tail)
    (k : tail.Suffix path) : rest.Suffix path := by
  induction k with
  | here => exact h
  | earlier step _ ih => exact .earlier step ih

/-- A computed arena keeps the masks for each actual suffix. -/
theorem Masks.suffix {path : Path old final} {next : ℕ} {rest : Path next final}
    {v : Fin final} {base : ℕ} {mem : ℕ → ℕ} (masks : path.Masks v base mem)
    (s : rest.Suffix path) : rest.Masks v base mem := by
  induction s with
  | here => exact masks
  | earlier _ _ ih => exact ih masks.2

private theorem maskEnd (path : Path old final) (base : ℕ) :
    path.beginMask base + old = base + path.space := by
  cases path with
  | nil => rfl
  | cons step tail => simp only [beginMask, space, Nat.add_assoc]

private theorem maskBase (path : Path old final) (base : ℕ) : base ≤ path.beginMask base := by
  cases path with
  | nil => exact le_rfl
  | cons step tail => exact Nat.le_add_right ..

/-- Change memory outside all occupied mask cells without changing any readback. -/
theorem Masks.congr {path : Path old final} {v : Fin final}
    {base : ℕ} {mem next : ℕ → ℕ} (masks : path.Masks v base mem)
    (frame : ∀ a, base ≤ a → a < base + path.space → next a = mem a) :
    path.Masks v base next := by
  induction path with
  | nil size =>
    exact fun i => (frame _ (Nat.le_add_right ..) (Nat.add_lt_add_left i.isLt _)).trans
      (masks i)
  | @cons n m t step tail ih =>
    obtain ⟨mask, later⟩ := masks
    have extent : base + tail.space ≤ base + (Path.cons step tail).space := by
      simp only [space, ← Nat.add_assoc]
      exact Nat.le_add_right ..
    refine ⟨fun i => ?_, ih later (fun a lo hi => frame a lo (hi.trans_le extent))⟩
    have p := (Nat.add_lt_add_left i.isLt (base + tail.space))
    change next (base + tail.space + i.val) = _
    exact (frame _ (by omega) (by simpa only [space, Nat.add_assoc] using p)).trans (mask i)

/-- Read the starting mask as a typed predicate on numbered positions. -/
theorem Masks.childMask {nodes lanes : ℕ} {path : Path (nodes * 2 ^ lanes) final} {v : Fin final}
    {base : ℕ} {mem : ℕ → ℕ} (masks : path.Masks v base mem) :
    ChildMask nodes lanes (fun u => path.owner (positionNumber nodes lanes u) = v)
      (path.beginMask base) mem := by
  unfold ChildMask
  intro i
  simpa only [active, Equiv.apply_symm_apply] using masks.head i

private theorem inputFrame {path : Path old final} {w base : ℕ} {mem next : ℕ → ℕ}
    (input : path.Inputs w base mem) (frame : ∀ a < base, next a = mem a) :
    path.Inputs w base next := by
  induction path with
  | nil => trivial
  | cons step tail ih =>
    obtain ⟨words, radices, rest⟩ := input
    exact ⟨words.congr_prefix frame, radices, ih rest⟩

private theorem rowFrame {path : Path old final} {rowBase base : ℕ} {mem next : ℕ → ℕ}
    (input : path.Rows rowBase base mem)
    (frame : ∀ a < rowBase + 34 * path.length, next a = mem a) :
    path.Rows rowBase base next := by
  induction path with
  | nil => trivial
  | cons step tail ih =>
    obtain ⟨later, row⟩ := input
    have len : (Path.cons step tail).length = tail.length + 1 := rfl
    have low : rowBase + 34 * tail.length ≤ rowBase + 34 * (tail.length + 1) := by omega
    refine ⟨ih later (fun a ha => frame a (ha.trans_le (len.symm ▸ low))), fun i => ?_⟩
    exact (frame _ (by rw [len]; have := i.isLt; omega)).trans (row i)

private theorem snoc {w row n t S : ℕ} {mem mid : ℕ → ℕ} {last : Data 34}
    (head : Loop.Chain w Step.code Step.code row n t mem mid)
    (next : ExecWithin w Step.code ⟨fun i => mid (row + 34 * n + i.val), mid⟩ last S) :
    Loop.Chain w Step.code Step.code row (n + 1) (t + S) mem last.mem := by
  induction head with
  | nil base mem =>
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at next ⊢
    exact .cons (by simpa only [ite_self] using next) (.nil _ _)
  | @cons base more cost tail mem final y run rest ih =>
    have h : base + 34 * (more + 1) = base + 34 + 34 * more := by omega
    have next' : ExecWithin w Step.code
        ⟨fun i => final (base + 34 + 34 * more + i.val), final⟩ last S := by
      simpa only [h] using next
    have rest' := ih next'
    have whole : Loop.Chain w Step.code Step.code base (more + 1 + 1)
        (cost + (tail + S)) mem last.mem :=
      .cons (by simpa only [ite_self] using run) rest'
    simpa only [Nat.add_assoc] using whole

private theorem chain {w rowBase base : ℕ}
    (path : Path old final) (v : Fin final) (mem : ℕ → ℕ)
    (rows : path.Rows rowBase base mem) (rowEnd : rowBase + 34 * path.length ≤ base)
    (inputs : path.Inputs w base mem)
    (initial : Step.Mask (fun i => decide (i = v)) base mem)
    (room : Fits w (base + path.space)) :
    ∃ next, Loop.Chain w Step.code Step.code rowBase path.length path.work mem next ∧
      path.Masks v base next ∧
      ∀ a, a < base ∨ base + path.space ≤ a → next a = mem a := by
  induction path with
  | nil =>
    exact ⟨mem, .nil _ _, initial, fun _ _ => rfl⟩
  | @cons n m t step tail ih =>
    obtain ⟨tailRows, row⟩ := rows
    obtain ⟨stepInput, radices, tailInput⟩ := inputs
    have tailEnd : rowBase + 34 * tail.length ≤ base := by
      have hlen : (Path.cons step tail).length = tail.length + 1 := rfl
      omega
    have tailRoom := room.of_le (show base + tail.space ≤ base + (Path.cons step tail).space by
      simp only [space, ← Nat.add_assoc]; exact Nat.le_add_right ..)
    obtain ⟨mid, earlier, masks, frame⟩ := ih v tailRows tailEnd tailInput initial tailRoom
    have readOnly := fun a ha => frame a (.inl ha)
    change rowBase + 34 * (tail.length + 1) ≤ base at rowEnd
    have recorded (i : Fin 34) : mid (rowBase + 34 * tail.length + i.val) =
        step.registers (tail.beginMask base) (base + tail.space) i := by
      have ilt := i.isLt
      exact (readOnly _ (by omega)).trans (row i)
    obtain ⟨z, run, bits, keep⟩ := step.exec (tail.active v) mid
      (stepInput.congr_prefix readOnly) (Nat.le_add_right ..)
      ((maskEnd tail base).le) (by simpa only [space, ← Nat.add_assoc] using room)
      radices masks.head
    have stepRun : ExecWithin w Step.code
        ⟨fun i => mid (rowBase + 34 * tail.length + i.val), mid⟩ z step.ticks := by
      have args : (fun i : Fin 34 => mid (rowBase + 34 * tail.length + i.val)) =
          step.registers (tail.beginMask base) (base + tail.space) := funext recorded
      rwa [args]
    refine ⟨z.mem, snoc earlier stepRun, ⟨bits, ?_⟩, ?_⟩
    · exact masks.congr (fun a lo hi => keep a (.inl hi))
    · intro a ha
      rcases ha with low | high
      · exact (keep a (.inl (low.trans_le (Nat.le_add_right ..)))).trans (frame a (.inl low))
      · have hh : base + tail.space + n ≤ a := by simpa only [space, Nat.add_assoc] using high
        exact (keep a (.inr hh)).trans (frame a (.inr ((Nat.le_add_right ..).trans hh)))

/-- Fixed code for the terminal seed and all backwards steps. -/
def code : Code .exact 47 :=
  NativeOrdered.followedBy seedCode (Loop.code Step.code Step.code)

/-- Only public arena and row bounds and the selected scalar terminal ordinal are initialized. -/
def initial (path : Path old final) (v : Fin final) (rowBase base : ℕ) (mem : ℕ → ℕ) :
    Data 47 :=
  NativeOrdered.banks (seedInitial v.val base final mem)
    (Loop.initial (r := 34) rowBase path.length mem).regs

/-- Terminal seeding, the exact sum of step clocks, row loads and the final loop exit. -/
def ticks (path : Path old final) : ℕ :=
  (12 * final + 2) + (path.work + 73 * path.length + 2)

/-- Every stored mask position costs at most 32 ticks. Each step needs at most four more
ticks and 73 ticks to load its row, besides the four initialization and exit ticks. -/
theorem ticks_le (path : Path old final) :
    path.ticks ≤ 32 * path.space + 77 * path.length + 4 := by
  induction path with
  | nil =>
    simp only [ticks, work, space, length]
    omega
  | @cons n m t step tail ih =>
    have head : step.ticks ≤ 32 * n + 4 := by
      cases step with
      | shrink => exact le_rfl
      | refresh => exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide : 25 ≤ 32)) 4
    unfold ticks at ih ⊢
    simp only [work, space, length, Nat.mul_add]
    omega

private theorem terminal_space (path : Path old final) : final ≤ path.space := by
  induction path with
  | nil => exact le_rfl
  | cons step tail ih => exact ih.trans (Nat.le_add_right ..)

/-- One native run produces every owner mask from one terminal vertex and the actual numbered
graph data. All masks remain available in the shared physical memory. -/
theorem exec {w rowBase base : ℕ} (path : Path old final) (v : Fin final)
    (mem : ℕ → ℕ) (rows : path.Rows rowBase base mem)
    (rowEnd : rowBase + 34 * path.length ≤ base) (inputs : path.Inputs w base mem)
    (room : Fits w (base + path.space)) (one : Fits w 1) :
    ∃ y, ExecWithin w code (path.initial v rowBase base mem) y (path.ticks) ∧
      path.Masks v base y.mem ∧
      ∀ a, a < base ∨ base + path.space ≤ a → y.mem a = mem a := by
  have terminalEnd := Nat.add_le_add_left (terminal_space path) base
  obtain ⟨seed, seedRun, mask, seedFrame⟩ := seed_exec v mem one (room.of_le terminalEnd)
  have pre :=  fun a ha => seedFrame a (.inl ha)
  obtain ⟨next, earlier, allMasks, laterFrame⟩ := chain path v seed.mem
    (rowFrame rows (fun a ha => pre a (ha.trans_le rowEnd))) rowEnd
    (inputFrame inputs pre) mask room
  obtain ⟨z, later, read⟩ := Loop.exec Step.code Step.code (by decide) earlier
    (room.of_le (rowEnd.trans (Nat.le_add_right ..)))
  let regs := (Loop.initial (r := 34) rowBase path.length mem).regs
  have step : ExecWithin w (Loop.code Step.code Step.code) ⟨regs, seed.mem⟩ z
      (path.work + 73 * path.length + 2) := later
  obtain ⟨y, run, returned⟩ := NativeOrdered.followedBy_exec seedRun step
  have image := returned.trans read
  refine ⟨y, run, image.symm ▸ allMasks, fun a ha => ?_⟩
  rw [image, laterFrame a ha, seedFrame a (ha.imp id (terminalEnd.trans ·))]

end Path

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule
