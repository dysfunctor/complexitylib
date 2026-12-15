/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedInput
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedInput

/-!
# Decoding the two flat private input intervals

The first interval contains all shrinking rows, and the second contains all refresh indices.
Their physical order gives a bijection with the dependent sequence of block choices before any
admission test. The empty depth uses exactly zero words in each interval.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open Geometry ShrinkVertexStep BlockTables

variable {K D : Type} [Fintype D] (T : BlockTables K D)

abbrev PrivateTapes (r depth n : ℕ) :=
  (Fin (guessSize T r depth n) → ℕ) × (Fin (indexSize T r depth n) → ℕ)

private def joinWords (a b : ℕ) : ((Fin a → ℕ) × (Fin b → ℕ)) ≃ (Fin (a + b) → ℕ) where
  toFun w := Fin.append w.1 w.2
  invFun w := (w ∘ Fin.castAdd b, w ∘ Fin.natAdd a)
  left_inv _ := Prod.ext (funext fun _ => Fin.append_left ..) (funext fun _ => Fin.append_right ..)
  right_inv w := Fin.append_castAdd_natAdd (f := w)

private def emptyTapes : Unit ≃ ((Fin 0 → ℕ) × (Fin 0 → ℕ)) where
  toFun _ := (Fin.elim0, Fin.elim0)
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun x => x.elim0) (funext fun x => x.elim0)

/-- Flatten two independently numbered axes into one row-major word tape. -/
@[expose] def matrixWords {X Y : Type} {n m : ℕ} (rows : X ≃ Fin n) (cols : Y ≃ Fin m) :
    (X → Y → ℕ) ≃ (Fin (n * m) → ℕ) :=
  (Equiv.curry X Y ℕ).symm.trans
    (Equiv.arrowCongr ((rows.prodCongr cols).trans finProdFinEquiv) (Equiv.refl ℕ))

/-- Bijection in the same region, lane, port and edge order used by the physical refresh. -/
def rawIndexWords (e : D ≃ Fin (Fintype.card D)) (n r p : ℕ) :
    ((Fin n × BitString r) → (Fin (2 ^ p) × D) → ℕ) ≃
      (Fin (n * 2 ^ r * (2 ^ p * Fintype.card D)) → ℕ) :=
  matrixWords (((Equiv.refl (Fin n)).prodCongr (BitString.equivFin r)).trans finProdFinEquiv)
    (((Equiv.refl (Fin (2 ^ p))).prodCongr e).trans finProdFinEquiv)

theorem rawIndexWords_read (e : D ≃ Fin (Fintype.card D)) (n r p : ℕ) (w)
    (v : Fin n) (g : BitString r) (a : Fin (2 ^ p)) (d : D) :
    rawIndexWords e n r p w (finProdFinEquiv
      (finProdFinEquiv (v, BitString.equivFin r g), finProdFinEquiv (a, e d))) =
        w (v, g) (a, d) := by
  simp [rawIndexWords, matrixWords]

/-- Every pair of flat input tapes, including a malformed pair, has exactly one structured form. -/
def selectionTapeEquiv [Field K] [DecidableEq D] (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    (r : ℕ) : (depth n : ℕ) → T.IterationTape r depth n ≃ PrivateTapes T r depth n
  | 0, _ => emptyTapes
  | k + 1, n =>
    let suffix := T.inputLanes r k
    let counted := congrArg (fun js => guessRows T.port suffix js n) (degrees_cons v)
    let shrink := matrixWords (finCongr counted) (Equiv.refl (Fin 8))
    let refresh := rawIndexWords e (beforeRefresh T.degrees n) suffix T.port
    let head := shrink.prodCongr refresh
    let tail := selectionTapeEquiv v e r k (T.nextBases n)
    (head.prodCongr tail).trans ((Equiv.prodProdProdComm ..).trans
      ((joinWords ..).prodCongr (joinWords ..)))

/-- Decode actual flat input words using the weighted family's own enumeration. -/
noncomputable def flatDecoder [Field K] [DecidableEq D] (v : T.Valid)
    (e : D ≃ Fin (Fintype.card D)) {r depth n : ℕ} {I : Type}
    (a : SelectionDecoder (T.IterationTape r depth n) I) :
    SelectionDecoder (PrivateTapes T r depth n) I where
  write i := selectionTapeEquiv T v e r depth n (a.write i)
  read w := a.read ((selectionTapeEquiv T v e r depth n).symm w)
  read_write i := by simp [a.read_write]
  write_read w i ok := (congrArg (selectionTapeEquiv T v e r depth n) (a.write_read _ _ ok)).trans
    ((selectionTapeEquiv T v e r depth n).apply_symm_apply w)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
