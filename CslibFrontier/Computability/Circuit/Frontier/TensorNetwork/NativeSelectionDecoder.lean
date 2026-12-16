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

private def emptyTapes : Unit ≃ ((Fin 0 → ℕ) × (Fin 0 → ℕ)) where
  toFun _ := (Fin.elim0, Fin.elim0)
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun x => x.elim0) (funext fun x => x.elim0)

/-- Number the two parts of one block in the physical order used by both decoders. -/
@[expose] def blockTapeEquiv [Field K] [DecidableEq D] (v : T.Valid)
    (e : D ≃ Fin (Fintype.card D)) (r n : ℕ) :
    T.SelectionTape n r ≃
      (Fin (BitInput.gCount T r n) → ℕ) × (Fin (BitInput.iCount T r n) → ℕ) :=
  let counted := congrArg (fun js => guessRows T.port r js n) (degrees_cons v)
  let shrink := matrixWords (finCongr counted) (Equiv.refl (Fin 8))
  shrink.prodCongr (rawIndexWords e (beforeRefresh T.degrees n) r T.port)

/-- Every pair of flat input tapes, including a malformed pair, has exactly one structured form. -/
def selectionTapeEquiv [Field K] [DecidableEq D] (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    (r : ℕ) : (depth n : ℕ) → T.IterationTape r depth n ≃ PrivateTapes T r depth n
  | 0, _ => emptyTapes
  | k + 1, n =>
    let head := blockTapeEquiv T v e (T.inputLanes r k) n
    let tail := selectionTapeEquiv v e r k (T.nextBases n)
    (head.prodCongr tail).trans ((Equiv.prodProdProdComm ..).trans
      ((Fin.appendEquiv ..).prodCongr (Fin.appendEquiv ..)))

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
