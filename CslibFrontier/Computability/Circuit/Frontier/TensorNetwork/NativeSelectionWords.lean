/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedSequence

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

section

variable {D : Type} [Fintype D]

/-- Flatten two independently numbered axes into one row-major word tape. -/
@[expose] def matrixWords {X Y : Type} {n m : ℕ} (rows : X ≃ Fin n) (cols : Y ≃ Fin m) :
    (X → Y → ℕ) ≃ (Fin (n * m) → ℕ) :=
  (Equiv.curry X Y ℕ).symm.trans
    (Equiv.arrowCongr ((rows.prodCongr cols).trans finProdFinEquiv) (Equiv.refl ℕ))

/-- Reading at the numbered row and column recovers the original entry. -/
theorem matrixWords_read {X Y : Type} {n m : ℕ} (rows : X ≃ Fin n) (cols : Y ≃ Fin m)
    (w : X → Y → ℕ) (x : X) (y : Y) :
    matrixWords rows cols w (finProdFinEquiv (rows x, cols y)) = w x y := by
  simp [matrixWords]

/-- Bijection in the same region, lane, port and edge order used by the physical refresh. -/
def rawIndexWords (e : D ≃ Fin (Fintype.card D)) (n r p : ℕ) :
    ((Fin n × BitString r) → (Fin (2 ^ p) × D) → ℕ) ≃
      (Fin (n * 2 ^ r * (2 ^ p * Fintype.card D)) → ℕ) :=
  matrixWords (regionIndex n r)
    (((Equiv.refl (Fin (2 ^ p))).prodCongr e).trans finProdFinEquiv)

theorem rawIndexWords_read (e : D ≃ Fin (Fintype.card D)) (n r p : ℕ) (w)
    (v : Fin n) (g : BitString r) (a : Fin (2 ^ p)) (d : D) :
    rawIndexWords e n r p w (finProdFinEquiv
      (finProdFinEquiv (v, BitString.equivFin r g), finProdFinEquiv (a, e d))) =
        w (v, g) (a, d) := by
  exact matrixWords_read _ _ w (v, g) (a, d)

end

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

namespace Stage

/-- Flatten the selected eight-word rows in the order used by shrinking admission. -/
def guesses (s : Stage T v) : InputWords :=
  ⟨s.guessWords, matrixWords (Equiv.refl _) (Equiv.refl _) s.tape⟩

/-- Flatten region, port and edge coordinates using the same public edge numbering as refresh. -/
def indices (s : Stage T v) (e : D ≃ Fin (Fintype.card D)) : InputWords :=
  ⟨s.indexWords, rawIndexWords e s.nodes s.suffix T.port s.rawWords⟩

private theorem flat_val {n m : ℕ} (x : Fin n) (y : Fin m) :
    (finProdFinEquiv (x, y)).val = x.val * m + y.val := by
  rw [finProdFinEquiv_apply_val]
  ac_rfl

theorem guessImage_of_at (s : Stage T v) (mem : ℕ → ℕ)
    (h : s.guesses.At s.cursor.guesses mem) : s.GuessImage mem := by
  intro i col
  have got := (h (finProdFinEquiv (i, col))).trans
    (matrixWords_read (Equiv.refl _) (Equiv.refl _) s.tape i col)
  simpa only [flat_val, Nat.add_assoc] using got

theorem reads_guesses (s : Stage T v) (mem : ℕ → ℕ)
    (h : s.guesses.At s.cursor.guesses mem) : MatchesGuessTape T.grid (.cons s.step s.after) s.N s.M
      (fun i col => mem (s.cursor.guesses + i.val * 8 + col.val)) := by
  have eq : (fun i col => mem (s.cursor.guesses + i.val * 8 + col.val)) = s.tape :=
    funext fun i => funext ((s.guessImage_of_at mem h) i)
  exact eq.symm ▸ s.matched

theorem reads_indices (s : Stage T v) (e : D ≃ Fin (Fintype.card D)) (mem : ℕ → ℕ)
    (h : (s.indices e).At s.raw mem) (v : Fin s.nodes) (g : BitString s.suffix)
    (a : Fin (2 ^ T.port)) (d : D) :
    mem (s.raw + (NativeIndexedPayload.regionNumber v g * (2 ^ T.port * Fintype.card D) +
      (a.val * Fintype.card D + (e d).val))) = ((s.indexed.indices (v, g)).val (a, d)).val := by
  let row := regionIndex _ _ (v, g)
  let col := finProdFinEquiv (a, e d)
  refine (Eq.trans ?_ (h (finProdFinEquiv (row, col)))).trans
    (rawIndexWords_read e _ _ _ s.rawWords v g a d)
  exact congrArg mem (by simp only [row, col, flat_val, regionIndex_val])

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
    obtain ⟨rfl, rfl⟩ := start s ss rfl
    intro u hu
    rcases List.mem_cons.mp hu with eq | tail
    · subst u
      exact ⟨gs, rs⟩
    · obtain ⟨next, more⟩ := PackedInputs.cons_iff.mp packed
      apply ih _ _ more _ gp rp u tail
      intro a as eq
      obtain ⟨cursor, raw, _⟩ := next a as eq
      rw [cursor]
      exact ⟨rfl, raw⟩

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
