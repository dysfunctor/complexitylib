/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedSequence
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedRefreshPayload

/-!
# Contiguous native argument, guess and port-index images

The public argument rows, selected eight-word shrinking guesses and raw port indices have
separate contiguous images. Each image below uses the ordinals read by the block program.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry ShrinkVertexStep RefreshNumbering BitString

/-- A fixed finite string of machine words. -/
structure InputWords where
  size : ℕ
  get : Fin size → ℕ

namespace InputWords

def empty : InputWords := ⟨0, Fin.elim0⟩

def append (x y : InputWords) : InputWords := ⟨x.size + y.size, Fin.append x.get y.get⟩

def At (x : InputWords) (base : ℕ) (mem : ℕ → ℕ) := ∀ a, mem (base + a.val) = x.get a

theorem append_at {x y : InputWords} {base : ℕ} {mem : ℕ → ℕ} (h : (x.append y).At base mem) :
    x.At base mem ∧ y.At (base + x.size) mem := by
  constructor
  · intro a
    exact (h (Fin.castAdd y.size a)).trans (Fin.append_left ..)
  · intro a
    rw [Nat.add_assoc]
    exact (h (Fin.natAdd x.size a)).trans (Fin.append_right ..)

theorem append_of_at {x y : InputWords} {base : ℕ} {mem : ℕ → ℕ}
    (left : x.At base mem) (right : y.At (base + x.size) mem) : (x.append y).At base mem := by
  intro a
  refine Fin.addCases (motive := fun j => mem (base + j.val) = Fin.append x.get y.get j)
    (fun j => (left j).trans (Fin.append_left ..).symm) (fun j => ?_) a
  have value := right j
  rw [Nat.add_assoc] at value
  exact value.trans (Fin.append_right ..).symm

/-- Place a finite image in an otherwise arbitrary initial memory. -/
def install (x : InputWords) (base : ℕ) (mem : ℕ → ℕ) (a : ℕ) :=
  if h : base ≤ a ∧ a - base < x.size then x.get ⟨a - base, h.2⟩ else mem a

theorem installed (x : InputWords) (base : ℕ) (mem : ℕ → ℕ) : x.At base (x.install base mem) := by
  intro a
  simp [install, a.isLt]

theorem outside (x : InputWords) (base : ℕ) (mem : ℕ → ℕ) {a : ℕ}
    (h : a < base ∨ base + x.size ≤ a) : x.install base mem a = mem a := by
  simp only [install]
  split
  · omega
  · rfl

end InputWords

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

namespace Stage

/-- Flatten the selected eight-word rows in the order used by shrinking admission. -/
def guesses (s : Stage T v) : InputWords :=
  ⟨s.guessWords, fun i => let row := finProdFinEquiv.symm i; s.tape row.1 row.2⟩

private def flatten {n m p q : ℕ} (f : Fin n → Fin m → Fin p → Fin q → ℕ)
    (i : Fin ((n * m) * (p * q))) : ℕ :=
  let pair := (finProdFinEquiv (m := n * m) (n := p * q)).symm i
  let left := (finProdFinEquiv (m := n) (n := m)).symm pair.1
  let right := (finProdFinEquiv (m := p) (n := q)).symm pair.2
  f left.1 left.2 right.1 right.2

private theorem flatten_apply {n m p q : ℕ} (f : Fin n → Fin m → Fin p → Fin q → ℕ)
    (v : Fin n) (g : Fin m) (a : Fin p) (d : Fin q) :
    flatten f (finProdFinEquiv (finProdFinEquiv (v, g), finProdFinEquiv (a, d))) = f v g a d := by
  simp only [flatten, Equiv.symm_apply_apply]

/-- Flatten region, port and edge coordinates using the same public edge numbering as refresh. -/
def indices (s : Stage T v) (e : D ≃ Fin (Fintype.card D)) : InputWords :=
  ⟨s.indexWords, flatten (n := s.nodes) fun v g a d =>
    ((s.indexed.indices (v, (equivFin s.suffix).symm g)).val (a, e.symm d)).val⟩

theorem guessImage_of_at (s : Stage T v) (mem : ℕ → ℕ)
    (h : s.guesses.At s.cursor.guesses mem) : s.GuessImage mem := by
  intro i col
  have got := h (finProdFinEquiv (i, col))
  simpa only [guesses, guessWords, Equiv.symm_apply_apply, finProdFinEquiv_apply_val,
      Nat.add_comm col.val, Nat.mul_comm 8, Nat.add_assoc] using got

theorem reads_guesses (s : Stage T v) (mem : ℕ → ℕ)
    (h : s.guesses.At s.cursor.guesses mem) : MatchesGuessTape T.grid (.cons s.step s.after) s.N s.M
      (fun i col => mem (s.cursor.guesses + i.val * 8 + col.val)) := by
  have eq : (fun i col => mem (s.cursor.guesses + i.val * 8 + col.val)) = s.tape :=
    funext fun i => funext ((s.guessImage_of_at mem h) i)
  exact eq.symm ▸ s.matched

private theorem flat_val {n m : ℕ} (x : Fin n) (y : Fin m) :
    (finProdFinEquiv (x, y)).val = x.val * m + y.val := by
  rw [finProdFinEquiv_apply_val]
  ac_rfl

theorem reads_indices (s : Stage T v) (e : D ≃ Fin (Fintype.card D)) (mem : ℕ → ℕ)
    (h : (s.indices e).At s.raw mem) (v : Fin s.nodes) (g : BitString s.suffix)
    (a : Fin (2 ^ T.port)) (d : D) :
    mem (s.raw + (NativeIndexedPayload.regionNumber v g * (2 ^ T.port * Fintype.card D) +
      (a.val * Fintype.card D + (e d).val))) = ((s.indexed.indices (v, g)).val (a, d)).val := by
  let vg := finProdFinEquiv (v, equivFin s.suffix g)
  let portEdge := finProdFinEquiv (a, e d)
  have got := h (finProdFinEquiv (vg, portEdge))
  change mem (s.raw + (finProdFinEquiv (vg, portEdge)).val) = _ at got
  have value : (s.indices e).get (finProdFinEquiv (vg, portEdge)) =
      ((s.indexed.indices (v, g)).val (a, d)).val := by
    simp only [indices, vg, portEdge, flatten_apply, Equiv.symm_apply_apply]
    exact congrArg (fun lane => ((s.indexed.indices (v, lane)).val (a, d)).val)
      ((equivFin s.suffix).symm_apply_apply g)
  refine (Eq.trans ?_ got).trans value
  exact congrArg mem (by simp only [vg, portEdge, flat_val, NativeIndexedPayload.regionNumber])


end Stage

/-- Concatenate one region per selected stage in program order. -/
def stageWords (f : Stage T v → InputWords) : List (Stage T v) → InputWords
  | [] => .empty
  | s :: ss => (f s).append (stageWords f ss)

/-- Concatenate public argument banks, selecting the final bank at the end of the schedule. -/
def frameWords (i t : Params) : List (Stage T v) → InputWords
  | [] => .empty
  | s :: ss =>
    let words := match ss with | [] => s.lastWords i t | u :: _ => s.linkWords u i t
    (InputWords.mk (rowSize i t T) words).append (frameWords i t ss)

theorem frameWords_size (i t : Params) (ss : List (Stage T v)) :
    (frameWords i t ss).size = rowSize i t T * ss.length := by
  induction ss with
  | nil => simp [frameWords, InputWords.empty]
  | cons s ss ih =>
    change rowSize i t T + (frameWords i t ss).size = _
    rw [ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem frameWords_rows (i t : Params) (ss : List (Stage T v)) (base : ℕ) (mem : ℕ → ℕ)
    (h : (frameWords i t ss).At base mem) : RowsAt i t mem base ss := by
  induction ss generalizing base with
  | nil => trivial
  | cons s ss ih =>
    obtain ⟨head, tail⟩ := InputWords.append_at h
    exact ⟨head, ih _ tail⟩

/-- The row relation also recovers the concatenated image, including its exact layout. -/
theorem frameWords_at_iff (i t : Params) (xs : List (Stage T v)) (base : ℕ) (mem : ℕ → ℕ) :
    (frameWords i t xs).At base mem ↔ RowsAt i t mem base xs := by
  refine ⟨frameWords_rows i t xs base mem, ?_⟩
  induction xs generalizing base with
  | nil => intro _ a; exact a.elim0
  | cons s ss ih =>
    rintro ⟨head, tail⟩
    exact InputWords.append_of_at head (ih _ tail)

/-- All public rows precede the two private source intervals in the initial tape. -/
def selectionWords (i t : Params) (e : D ≃ Fin (Fintype.card D)) (xs : List (Stage T v)) :=
  (frameWords i t xs).append ((stageWords Stage.guesses xs).append
    (stageWords (fun s => s.indices e) xs))

/-- A single contiguous range for each kind of private word suffices across all stages. -/
private theorem reads_regions (e : D ≃ Fin (Fintype.card D)) (xs : List (Stage T v))
    (mem : ℕ → ℕ) (g r : ℕ) (packed : PackedInputs xs)
    (start : ∀ s ss, xs = s :: ss → s.cursor.guesses = g ∧ s.raw = r)
    (hg : (stageWords Stage.guesses xs).At g mem)
    (hr : (stageWords (fun s => s.indices e) xs).At r mem) :
    ∀ s ∈ xs, s.guesses.At s.cursor.guesses mem ∧ (s.indices e).At s.raw mem := by
  induction xs generalizing g r with
  | nil => simp
  | cons s ss ih =>
    obtain ⟨gs, gp⟩ := InputWords.append_at hg
    obtain ⟨rs, rp⟩ := InputWords.append_at hr
    obtain ⟨sg, sr⟩ := start s ss rfl
    intro u hu
    rcases List.mem_cons.mp hu with eq | tail
    · subst u
      exact ⟨sg ▸ gs, sr ▸ rs⟩
    · cases ss with
      | nil => simp at tail
      | cons b bs =>
        obtain ⟨bc, br, _, rest⟩ := packed
        apply ih _ _ rest _ gp rp u tail
        intro a as eq
        cases eq
        refine ⟨?_, sr ▸ br⟩
        change b.cursor.guesses = g + s.guessWords
        rw [bc]
        exact congrArg (· + s.guessWords) sg

/-- Install the initial image and recover every concrete machine input at its physical address. -/
theorem selectionWords_inputs (i t : Params) (e : D ≃ Fin (Fintype.card D)) (xs : List (Stage T v))
    (base : ℕ) (old : ℕ → ℕ) (packed : PackedInputs xs) :
    let frames := frameWords i t xs
    let guesses := stageWords Stage.guesses xs
    let image := selectionWords i t e xs
    let mem := image.install base old
    (∀ s ss, xs = s :: ss → s.cursor.guesses = base + frames.size ∧
      s.raw = base + frames.size + guesses.size) →
    RowsAt i t mem base xs ∧
      (∀ s ∈ xs, s.guesses.At s.cursor.guesses mem ∧ (s.indices e).At s.raw mem) ∧
      ∀ a, a < base ∨ base + image.size ≤ a → mem a = old a := by
  intro frames guesses words mem start
  obtain ⟨rows, rest⟩ := InputWords.append_at (words.installed base old)
  obtain ⟨gs, rs⟩ := InputWords.append_at rest
  exact ⟨frameWords_rows i t xs base mem rows, reads_regions e xs mem _ _ packed start gs rs,
    fun _ ha => words.outside base old ha⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
