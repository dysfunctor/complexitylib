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

end Stage

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
