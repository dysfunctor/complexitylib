/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitPhase
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Common registers and counter for the native visit driver
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit.Control

open WordRAM Geometry ShrinkVertexStep

variable {K D : Type} [Fintype D]

abbrev regs (e : ℕ) := (14 + e) + 2

def low (e : ℕ) : Fin 14 ↪ Fin (regs e) := (Fin.castAddEmb e).trans (Fin.castAddEmb 2)
def flag (e : ℕ) (i : Fin 2) : Fin (regs e) := i.natAdd (14 + e)

structure Live {e : ℕ} (s : State) (x : Data (regs e)) : Prop where
  words : ∀ i, x.regs (low e i) = inputs s i
  zero : x.regs (flag e 0) = 0
  one : x.regs (flag e 1) = 1

def counted (s : State) (k : ℕ) : State := { s with remaining := k }

def positive (e : ℕ) : Cond (regs e) := .lt (flag e 0) (low e 1)

theorem positive_iff {e : ℕ} {s : State} {x : Data (regs e)} (h : Live s x) :
    (positive e).Holds x ↔ 0 < s.remaining := by
  change x.regs (flag e 0) < x.regs (low e 1) ↔ _
  rw [h.zero, h.words]
  rfl

private theorem apart {e : ℕ} (a : Fin (14 + e)) (i : Fin 2) : a.castAdd 2 ≠ flag e i := by
  intro eq
  have v := congrArg Fin.val eq
  change a.val = 14 + e + i.val at v
  omega

def decrement (e : ℕ) : Code .exact (regs e) :=
  .op (.exactBin .sub (low e 1) (low e 1) (flag e 1))

theorem decrement_exec {e w k : ℕ} (s : State) (x : Data (regs e))
    (h : Live (counted s (k + 1)) x) (fit : Fits w k) :
    ∃ z, ExecWithin w (decrement e) x z 1 ∧ z.mem = x.mem ∧ Live (counted s k) z := by
  let z := x.set (low e 1) k
  have counter : x.regs (low e 1) = k + 1 := h.words 1
  refine ⟨z, ?_, rfl, ?_⟩
  · change ExecWithin w (.op (.exactBin .sub _ _ _)) x z 1
    apply WP.execWithin
    wram_exec [counter, h.one, fit]
    rfl
  · constructor
    · intro i
      by_cases hi : i = 1
      · subst i
        change Function.update x.regs (low e 1) k (low e 1) = k
        exact Function.update_self ..
      · have same : inputs (counted s (k + 1)) i = inputs (counted s k) i := by
          fin_cases i <;> first | rfl | contradiction
        exact (Function.update_of_ne (fun eq => hi ((low e).injective eq)) ..).trans
          ((h.words i).trans same)
    · exact (Function.update_of_ne (apart ((1 : Fin 14).castAdd e) 0).symm ..).trans h.zero
    · exact (Function.update_of_ne (apart ((1 : Fin 14).castAdd e) 1).symm ..).trans h.one

/-- A phase embedded in the shared register file leaves both loop controls untouched. -/
def Phase (T : BlockTables K D) (i t : Params) (b : Bool) (e ticks : ℕ)
    (p : Code .exact (regs e)) (bound : State → ℕ) : Prop :=
  ∀ s x w, Live s x → Fits w (bound s) →
    ∃ y, ExecWithin w p x y ticks ∧ (row T i t b s).At s.address y.mem ∧
      (∀ a, a < s.address ∨ s.address + rowSize i t T ≤ a → y.mem a = x.mem a) ∧
      Live (successor T i t b s) y

/-- Embed any memory-producing compact-state phase in a larger bank with the two loop controls. -/
theorem embed_phase {need ticks : ℕ} {body : Code .exact (14 + need)} {bound : State → ℕ}
    {next : State → State} {image : State → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
    (run : ∀ s (x : Data (14 + need)) w, (∀ a, x.regs (a.castAdd need) = inputs s a) →
      Fits w (bound s) → ∃ y, ExecWithin w body x y ticks ∧ image s x.mem y.mem ∧
        ∀ a, y.regs (a.castAdd need) = inputs (next s) a)
    (e : ℕ) (room : need ≤ e) :
    ∃ p : Code .exact (regs e), ∀ s x w, Live s x → Fits w (bound s) →
      ∃ y, ExecWithin w p x y ticks ∧ image s x.mem y.mem ∧ Live (next s) y := by
  let inc := (Fin.castLEEmb (Nat.add_le_add_left room 14)).trans (Fin.castAddEmb 2)
  refine ⟨body.rename inc, ?_⟩
  intro s x w live fit
  have eq (a : Fin 14) : inc (a.castAdd need) = low e a := Fin.ext rfl
  obtain ⟨y, go, image, state⟩ := run s (x.comap inc) w
    (fun a => (congrArg x.regs (eq a)).trans (live.words a)) fit
  let out := y.extend inc x
  have view := Data.comap_extend inc.injective y x
  have keep (j : Fin 2) : out.regs (flag e j) = x.regs (flag e j) :=
    Data.extend_regs_of_forall_ne y x _ (fun _ => apart _ j)
  refine ⟨out, go.rename inc.injective, image, ?_⟩
  constructor
  · intro a
    rw [← eq a]
    exact (congrFun (congrArg Data.regs view) (a.castAdd need)).trans (state a)
  · exact (keep 0).trans live.zero
  · exact (keep 1).trans live.one

private theorem embed (T : BlockTables K D) (i t : Params) (b : Bool) :
    ∃ (need ticks : ℕ), ∀ e, need ≤ e →
      ∃ p, Phase T i t b e ticks p (phaseBound T i t 0 b) := by
  obtain ⟨need, ticks, body, run⟩ := phase_with_capacity T i t b
  refine ⟨need, ticks, ?_⟩
  intro e room
  obtain ⟨p, work⟩ := embed_phase (image := fun s before after =>
    (row T i t b s).At s.address after ∧
      ∀ a, a < s.address ∨ s.address + rowSize i t T ≤ a → after a = before a)
    (next := successor T i t b) (body := body) (bound := phaseBound T i t 0 b)
    (fun s x w reads fit => by
      obtain ⟨y, exec, words, frame, state⟩ := run s x w reads fit
      exact ⟨y, exec, ⟨words, frame⟩, state⟩) e room
  refine ⟨p, ?_⟩
  intro s x w live cap
  obtain ⟨y, exec, ⟨words, frame⟩, state⟩ := work s x w live cap
  exact ⟨y, exec, words, frame, state⟩

/-- The linked and terminal phases use one register file at every depth. -/
theorem common_with_capacity (T : BlockTables K D) (i t : Params) :
    ∃ (e l f : ℕ) (link last : Code .exact (regs e)),
      Phase T i t true e l link (phaseBound T i t 0 true) ∧
        Phase T i t false e f last (phaseBound T i t 0 false) := by
  obtain ⟨a, l, h⟩ := embed T i t true
  obtain ⟨b, f, h'⟩ := embed T i t false
  obtain ⟨link, hl⟩ := h (max a b) (le_max_left ..)
  obtain ⟨last, hf⟩ := h' (max a b) (le_max_right ..)
  exact ⟨_, l, f, link, last, hl, hf⟩

/-- Package the fixed capacity for the two embedded phases. -/
theorem common (T : BlockTables K D) (i t : Params) :
    ∃ (e l f : ℕ) (link last : Code .exact (regs e)) (lb fb : State → ℕ),
      Phase T i t true e l link lb ∧ Phase T i t false e f last fb := by
  obtain ⟨e, l, f, link, last, hl, hf⟩ := common_with_capacity T i t
  exact ⟨e, l, f, link, last, _, _, hl, hf⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit.Control
