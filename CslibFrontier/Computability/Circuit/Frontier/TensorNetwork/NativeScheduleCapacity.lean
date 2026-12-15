/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitSchedule
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationInput
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLayout
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingBlock
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationStage
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedSequence
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePublicFrames
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Public capacity for each physical visit and the propagated width

The arithmetic tests in the actual driver yield a numerical bound even before a history
is selected. The propagated width has an explicit bit bound linear in the iteration depth.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Capacity

open WordRAM Geometry SixPartyLayout ShrinkVertexStep RefreshNumbering ForbiddenRows

variable {K D : Type} [Fintype D]

def largest {ι : Type} [Fintype ι] (f : ι → ℕ) := Finset.univ.sup f

theorem entry {ι : Type} [Fintype ι] {f : ι → ℕ} {w : ℕ} (fit : Fits w (largest f)) (i : ι) :
    Fits w (f i) := fit.of_le (Finset.le_sup (f := f) (Finset.mem_univ i))

def arithmetic (S : ShrinkGrid K) (n j r out R base : ℕ) : Fin 9 → ℕ :=
  let q := quarter (2 ^ j)
  let a := arena n j r out base
  let W := (R + 1) * S.fieldFactor
  let D := 4 * R ^ 2
  ![q * R, 2 ^ shrinkBits j r, 4 * (3 * q), NativePairedDarts.wordEnvelope n j r out a.rankBase,
    W, D, 31 * S.rate.den * (82 * W ^ 2) + 80 * (-S.rate.num).toNat * D,
    80 * S.rate.num.toNat * D + 80 * S.rate.den * S.allowance, a.motifs * (41 * W ^ 2)]

theorem arithmetic_fits (S : ShrinkGrid K) (n j r out R base w : ℕ)
    (h : Fits w (largest (arithmetic S n j r out R base))) : Arithmetic S w n j r out R base :=
  ⟨entry h 0, entry h 1, entry h 2, entry h 3, entry h 4, entry h 5, entry h 6, entry h 7,
    entry h 8⟩

def room (S : ShrinkGrid K) (port suffix : ℕ) : List ℕ → ℕ → ℕ → Cursor → ℕ
  | [], n, j, c =>
    let a := arena n j (port + suffix) (2 ^ port) c.base
    max (largest (arithmetic S n j (port + suffix) (2 ^ port) c.widthBound c.base))
      (a.routes + a.count)
  | next :: js, n, j, c =>
    let tail := laneBits port suffix js
    let d := advance S c n j next tail
    max (largest (arithmetic S n j (shrinkBits next tail) (2 ^ next) c.widthBound c.base))
      (max d.base (max (2 ^ tagBits (2 ^ next)) (room S port suffix js
        (n * 2 ^ tagBits (2 ^ j)) next d)))

theorem room_fits (S : ShrinkGrid K) (port suffix w : ℕ) (js : List ℕ) (n j : ℕ) (c : Cursor)
    (h : Fits w (room S port suffix js n j c)) : Room S w port suffix js n j c := by
  induction js generalizing n j c with
  | nil =>
    exact ⟨arithmetic_fits _ _ _ _ _ _ _ _ (h.of_le (le_max_left ..)), h.of_le (le_max_right ..)⟩
  | cons next js ih =>
    have rest := h.of_le (le_max_right ..)
    have tail := rest.of_le (le_max_right ..)
    exact ⟨arithmetic_fits _ _ _ _ _ _ _ _ (h.of_le (le_max_left ..)), rest.of_le (le_max_left ..),
      tail.of_le (le_max_left ..), ih _ _ _ (tail.of_le (le_max_right ..))⟩

def stage (T : BlockTables K D) (i t : Params) (s : FrameLayout) : Fin 8 → ℕ :=
  ![80, T.grid.power * T.grid.resolution,
    room T.grid T.port s.suffix T.degrees.tail s.n (T.degrees.headD T.port) s.cursor,
    largest (s.shrinkWords T i t),
    NativeShape.wordEnvelope (s.work T).arrays (s.nodes T) T.port s.suffix T.degree
      (Fintype.card D) T.resolution T.power
      ((T.grid.fieldFactor + 1) ^ (T.degrees.tail.length + 1) *
        (s.cursor.widthBound + 1)), s.cursor.base,
    2 ^ shrinkBits (T.degrees.headD T.port) (laneBits T.port s.suffix T.degrees.tail),
    2 ^ tagBits T.degree]

theorem stage_fits [Field K] [DecidableEq D] (T : BlockTables K D) (enc : T.Encoding)
    (i t : Params) (s : FrameLayout) {w : ℕ} (h : Fits w (largest (stage T i t s))) :
    s.WordLimits T i t w :=
  ⟨⟨entry h 0, enc.gridResolution, enc.gridPower, entry h 1⟩, room_fits _ _ _ _ _ _ _ _ (entry h 2),
    fun j => entry (f := s.shrinkWords T i t) (entry h 3) j,
    Nat.ne_of_gt (Nat.mul_pos enc.power enc.resolution), entry h 4, entry h 5, entry h 6, entry h 7⟩

def visits (T : BlockTables K D) (i t : Params) (xs : List FrameLayout) :=
  xs.foldr (fun s v => max (largest (stage T i t s)) v) 0

theorem visits_fits [Field K] [DecidableEq D] (T : BlockTables K D) (enc : T.Encoding)
    (i t : Params) {xs : List FrameLayout} {w : ℕ} (fit : Fits w (visits T i t xs)) :
    ∀ s ∈ xs, s.WordLimits T i t w := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | tail
    · exact stage_fits T enc i t _ (fit.of_le (le_max_left ..))
    · exact ih (fit.of_le (le_max_right ..)) s tail

def width (T : BlockTables K D) (depth initial : ℕ) :=
  (T.fieldGrowth + 1) ^ depth * (initial + 1)

/-- At most one factor of `fieldGrowth + 1` per public visit, including its outgoing width. -/
theorem widths_le (T : BlockTables K D) (suffix shapes depth n : ℕ) (c : Cursor) (raw : ℕ) :
    ∀ x ∈ publicLayouts T suffix shapes depth n c raw,
      T.fieldGrowth * (x.cursor.widthBound + 1) ≤ width T depth c.widthBound := by
  induction depth generalizing n c raw with
  | zero => simp [publicLayouts]
  | succ k ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | tail
    · have factor : T.fieldGrowth ≤ (T.fieldGrowth + 1) ^ (k + 1) := by
        rw [pow_succ]
        exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
      exact Nat.mul_le_mul_right _ factor
    · apply (ih _ _ _ _ tail).trans
      change (T.fieldGrowth + 1) ^ k * (T.fieldGrowth * (c.widthBound + 1) + 1) ≤ _
      dsimp only [width]
      rw [pow_succ, Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- An explicit number of bits sufficient for the width bound at every depth. -/
theorem width_fits (T : BlockTables K D) (depth initial : ℕ) :
    Fits (depth * (Nat.log 2 (T.fieldGrowth + 1) + 1) + (Nat.log 2 (initial + 1) + 1))
      (width T depth initial) := by
  change _ < 2 ^ (_ + _)
  rw [pow_add, Nat.mul_comm depth, pow_mul]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.lt_pow_succ_log_self Nat.one_lt_two (T.fieldGrowth + 1)).le _)).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self Nat.one_lt_two (initial + 1))
      (by positivity))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Capacity
