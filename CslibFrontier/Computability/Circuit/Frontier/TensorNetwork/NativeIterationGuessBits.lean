/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecodedInput
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionBitCharge
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecodedInput
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionDecoder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords

/-!
# Encode an entire selected iteration in its charged number of bits

Each physical block uses a width determined by the public schedule. Every possible binary string
decodes to numerical candidates, while the supplied selection decoder tests their legality.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open Geometry ShrinkVertexStep BlockTables WordRAM

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D}
  (v : T.Valid) (e : D ≃ Fin (Fintype.card D))

/-- Flatten one block in shrinking-row order followed by region and labeled arc. -/
def visitOrder (r n : ℕ) : T.SelectionTape n r ≃ (Fin (headWords T r n) → ℕ) :=
  let counted := congrArg (fun js => guessRows T.port r js n) (degrees_cons v)
  let shrink := matrixWords (finCongr counted) (Equiv.refl (Fin 8))
  (shrink.prodCongr (rawIndexWords e (beforeRefresh T.degrees n) r T.port)).trans
    (Fin.appendEquiv ..)

/-- Numeric range needed to encode each block of an iteration at its own public width. -/
def TapeFits (r : ℕ) : (k n W : ℕ) → T.IterationTape r k n → Prop
  | 0, _, _, _ => True
  | k + 1, n, W, t =>
    (∀ i, Fits (stageBits T W) (visitOrder v e (T.inputLanes r k) n t.1 i)) ∧
      TapeFits r k (T.nextBases n) (T.fieldGrowth * (W + 1)) t.2

def blockBits (r n W : ℕ) :
    {t : T.SelectionTape n r // ∀ j, Fits (stageBits T W) (visitOrder v e r n t j)} ≃
      BitString (headWords T r n * stageBits T W) :=
  let b := stageBits T W
  let order := visitOrder v e r n
  let words := Equiv.subtypeEquivOfSubtype (p := fun f : Fin (headWords T r n) → ℕ =>
    ∀ j, Fits b (f j)) order
  let finite : {f : Fin (headWords T r n) → ℕ // ∀ j, Fits b (f j)} ≃
      (Fin (headWords T r n) → Fin (2 ^ b)) :=
    ⟨fun f i => ⟨f.val i, f.property i⟩, fun f => ⟨fun i => (f i).val, fun i => (f i).isLt⟩,
      fun _ => rfl, fun _ => rfl⟩
  (words.trans finite).trans (SelectionDecoder.bitFields (Equiv.refl _) b)

/-- Bijection with literal fixed-length bit tapes, including the zero-depth case. -/
def iterationBits (r : ℕ) : (k n W : ℕ) →
    {t : T.IterationTape r k n // TapeFits v e r k n W t} ≃ BitString (guessBitCharge T r k n W)
  | 0, _, _ => ⟨fun _ => Fin.elim0, fun _ => ⟨(), trivial⟩, fun _ => rfl,
      fun _ => funext fun j => j.elim0⟩
  | k + 1, n, W =>
    let head := blockBits v e (T.inputLanes r k) n W
    let tail := iterationBits r k (T.nextBases n) (T.fieldGrowth * (W + 1))
    Equiv.subtypeProdEquivProd.trans ((head.prodCongr tail).trans (Fin.appendEquiv ..))

/-- A weighted family's round-trip law also holds on the exact charged binary interval. -/
noncomputable def chargedDecoder {r k n W : ℕ} {I : Type}
    (a : SelectionDecoder (T.IterationTape r k n) I)
    (bound : ∀ i, TapeFits v e r k n W (a.write i)) :
    SelectionDecoder (BitString (guessBitCharge T r k n W)) I where
  write i := iterationBits v e r k n W ⟨a.write i, bound i⟩
  read t := a.read (((iterationBits v e r k n W).symm t).val)
  read_write i := by simp only [Equiv.symm_apply_apply, a.read_write]
  write_read t i ok := by
    apply (iterationBits v e r k n W).symm.injective
    rw [Equiv.symm_apply_apply]
    exact Subtype.ext (a.write_read _ _ ok)

private theorem visit_fit {r n W : ℕ} {s : Stage T v} {w : T.SelectionTape n r}
    (hn : s.n = n) (hr : s.suffix = r) (hg : HEq s.tape w.1) (hw : HEq s.rawWords w.2)
    (gs : ∀ j, Fits (stageBits T W) (s.guesses.get j))
    (rs : ∀ j, Fits (stageBits T W) ((s.indices e).get j)) :
    ∀ i, Fits (stageBits T W) (visitOrder v e r n w i) := by
  have ns : s.nodes = beforeRefresh T.degrees n := by
    rw [degrees_cons v]
    change beforeRefresh T.degrees.tail (s.n * 2 ^ tagBits T.degree) = _
    rw [hn]
    rfl
  have count := congrArg (fun js => guessRows T.port r js n) (degrees_cons v)
  have eqCount : guessRows T.port s.suffix ((T.degrees.headD T.port) :: T.degrees.tail) s.n =
      guessRows T.port r ((T.degrees.headD T.port) :: T.degrees.tail) n := by rw [hr, hn]
  have head₁ := guessImage eqCount count.symm hg
  have head₂ := rawImage e ns hr hw
  change s.guesses = _ at head₁
  change s.indices e = _ at head₂
  rw [head₁] at gs
  rw [head₂] at rs
  let shrink := matrixWords (finCongr count) (Equiv.refl (Fin 8)) w.1
  let refresh := rawIndexWords e (beforeRefresh T.degrees n) r T.port w.2
  change ∀ j, Fits (stageBits T W) (Fin.append shrink refresh j)
  intro j
  refine Fin.addCases (motive := fun l => Fits (stageBits T W) (Fin.append shrink refresh l))
    (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]
    exact gs i
  · rw [Fin.append_right]
    exact rs i

/-- Every stage of an actual selected history fits the public bit schedule of the decoder. -/
theorem WordTrace.tapeFits {r k n W : ℕ} {t : T.IterationTape r k n} {xs : List (Stage T v)}
    (h : WordTrace v r k n t xs) (packed : PackedInputs xs)
    (start : ∀ s ss, xs = s :: ss → s.cursor.widthBound = W)
    (fields : ∀ s ∈ xs, (∀ j, Fits (stageBits T s.cursor.widthBound) (s.guesses.get j)) ∧
      ∀ j, Fits (stageBits T s.cursor.widthBound) ((s.indices e).get j)) :
    TapeFits v e r k n W t := by
  induction k generalizing n W xs with
  | zero => trivial
  | succ k ih =>
    cases xs with
    | nil => exact False.elim h
    | cons s ss =>
      obtain ⟨hn, hr, hg, hw, rest⟩ := h
      have cap := start s ss rfl
      have localFit := fields s List.mem_cons_self
      rw [cap] at localFit
      refine ⟨visit_fit v e hn hr hg hw localFit.1 localFit.2, ?_⟩
      have tail : PackedInputs ss := by
        cases ss with
        | nil => trivial
        | cons u us => exact packed.2.2.2
      apply ih rest tail _ (fun u hu => fields u (List.mem_cons_of_mem s hu))
      intro u us eq
      subst ss
      have cur := packed.1
      rw [cur]
      exact congrArg (fun z => T.fieldGrowth * (z + 1)) cap

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
