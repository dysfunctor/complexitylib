/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeLayout
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords

/-!
# The hidden word and the received bits of one shrinking stage

A local recipe reads a hidden word and the received bits of its position. For a numbered level
the received bits of a position are the words of its oriented half-wires, departures before
arrivals, concatenated (`BinaryLane.levelRec`). This convention is used both for the received
bits of a stage and for the bits handed to the owners of the preceding stage.

The hidden choice of a shrinking stage is a pair: the half-wires of the old tensors in the fiber
and the absorbed private supply words. `ShrinkVertexStep.hiddenWord` lays out the old tensors in
a given owner order, each as its departures and arrivals, followed by the private words in a
given order. The read lemmas locate every half-wire and every private word in this word.

## Main definitions

* `Geometry.slotWidth`, `Geometry.oldArgsWordEquiv`: the half-wires of one old tensor as one word.
* `BinaryLane.levelRec`: the received bits of a numbered position.
* `BinaryLane.ShrinkVertexStep.hiddenWord`: the hidden word of a shrinking stage.

## Main results

* `BinaryLane.read_levelRec`: the received bits of one oriented half-wire.
* `BinaryLane.ShrinkVertexStep.read_hiddenWord_half`,
  `BinaryLane.ShrinkVertexStep.read_hiddenWord_private`: the hidden bits of one half-wire and
  of one private word.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open Recipe SixPartyLayout

section Lists

/-- A window inside the left part of an append. -/
theorem drop_take_append_left {α : Type} (l₁ l₂ : List α) {a b : ℕ}
    (h : a + b ≤ l₁.length) : ((l₁ ++ l₂).drop a).take b = (l₁.drop a).take b := by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

/-- A window inside the right part of an append. -/
theorem drop_take_append_right {α : Type} (l₁ l₂ : List α) (a b : ℕ) :
    ((l₁ ++ l₂).drop (l₁.length + a)).take b = (l₂.drop a).take b := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
    Nat.add_sub_cancel_left]

end Lists

namespace Geometry

variable {X T L : Type} {d : ℕ} (G : Geometry X T L d) [AddGroup T] (w : Dart X T L d → ℕ)
  (u : OldPosition X T L d)

/-- The width of each oriented half-wire of an old tensor: departures, then arrivals. -/
def slotWidth : Fin d ⊕ Fin d → ℕ :=
  Sum.elim (fun i => w (incidentDart u i)) (fun i => w (G.move.symm (incidentDart u i)))

/-- The half-wire words of an old tensor, indexed by oriented slot. -/
def oldSlot (x : G.OldArgs w u) : (s : Fin d ⊕ Fin d) → BitString (G.slotWidth w u s) :=
  (Equiv.sumPiEquivProdPi fun s => BitString (G.slotWidth w u s)).symm x

/-- The half-wires of an old tensor as one word: departures, then arrivals. -/
def oldArgsWordEquiv :
    G.OldArgs w u ≃ BitString (∑ i : Fin (d + d), G.slotWidth w u (finSumFinEquiv.symm i)) :=
  (Equiv.sumPiEquivProdPi fun s => BitString (G.slotWidth w u s)).symm.trans
    ((Equiv.piCongrLeft (fun s => BitString (G.slotWidth w u s)) finSumFinEquiv.symm).symm.trans
      (sliceFields fun i => G.slotWidth w u (finSumFinEquiv.symm i)).symm)

omit [AddGroup T] in
theorem oldArgsWordEquiv_apply (x : G.OldArgs w u) :
    G.oldArgsWordEquiv w u x = (sliceFields fun i => G.slotWidth w u (finSumFinEquiv.symm i)).symm
      (fun i => G.oldSlot w u x (finSumFinEquiv.symm i)) :=
  rfl

omit [AddGroup T] in
/-- One oriented half-wire inside the word of its old tensor. -/
theorem read_oldArgsWordEquiv (x : G.OldArgs w u) (s : Fin d ⊕ Fin d) :
    ((List.ofFn (G.oldArgsWordEquiv w u x)).drop (Packing.offset
        (fun i => G.slotWidth w u (finSumFinEquiv.symm i)) id (finSumFinEquiv s))).take
      (G.slotWidth w u (finSumFinEquiv.symm (finSumFinEquiv s))) =
      List.ofFn (G.oldSlot w u x s) := by
  rw [oldArgsWordEquiv_apply]
  refine Eq.trans (drop_take_ofFn_sliceFields_symm_block
    (fun i => G.slotWidth w u (finSumFinEquiv.symm i)) _ (finSumFinEquiv s)) ?_
  exact ofFn_congr_dep (G.oldSlot w u x) (Equiv.symm_apply_apply _ _)

end Geometry

namespace BinaryLane

variable {n d r : ℕ} (L : Level n d r) {w : Arc n d r → ℕ} (u : NumberedPosition n r)

/-- The width of each oriented half-wire of a numbered position: departures, then arrivals. -/
def levelRecWidth (w : Arc n d r → ℕ) (i : Fin (d + d)) : ℕ :=
  w (L.halfArc u (finSumFinEquiv.symm i))

/-- The received bits of a numbered position: its departures, then its arrivals. -/
def levelRec (bits : (e : Arc n d r) → BitString (w e)) : List Bool :=
  (List.ofFn fun i : Fin (d + d) => List.ofFn (bits (L.halfArc u (finSumFinEquiv.symm i)))).flatten

variable (bits : (e : Arc n d r) → BitString (w e))

theorem length_levelRec : (levelRec L u bits).length = ∑ i, levelRecWidth L u w i := by
  simp [levelRec, List.length_flatten, List.sum_ofFn, levelRecWidth]

/-- The received bits of one oriented half-wire. -/
theorem read_levelRec (s : Fin d ⊕ Fin d) :
    ((levelRec L u bits).drop (Packing.offset (levelRecWidth L u w) id (finSumFinEquiv s))).take
      (levelRecWidth L u w (finSumFinEquiv s)) = List.ofFn (bits (L.halfArc u s)) := by
  have hw : (fun i => (List.ofFn (bits (L.halfArc u (finSumFinEquiv.symm i)))).length) =
      levelRecWidth L u w := funext fun i => List.length_ofFn
  have := drop_take_flatten_ofFn_block
    (fun i => List.ofFn (bits (L.halfArc u (finSumFinEquiv.symm i)))) (finSumFinEquiv s)
  rw [hw, List.length_ofFn] at this
  unfold levelRec
  refine Eq.trans this ?_
  exact ofFn_congr_dep (fun t => bits (L.halfArc u t)) (Equiv.symm_apply_apply _ _)

/-- The received bits of one oriented half-wire end within the received bits. -/
theorem levelRec_end (s : Fin d ⊕ Fin d) :
    Packing.offset (levelRecWidth L u w) id (finSumFinEquiv s) +
      levelRecWidth L u w (finSumFinEquiv s) ≤ (levelRec L u bits).length := by
  rw [length_levelRec]
  exact Packing.offset_add_le_sum _ id _

namespace ShrinkVertexStep

open Geometry

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  {oc pc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
  (privOrder : ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
    Private step.layout a.val.2) ≃ Fin pc)

/-- The physical old tensor with owner number `o`. -/
def ownerAt (o : Fin oc) :
    {u // step.geometry.relocate step.layout u = step.outputNumbering.nodes.symm v} :=
  step.fiberEquiv v (owners.symm o)

/-- The width of half-wire `i` of the owner with number `o`. -/
def halfWidth (o : Fin oc) (i : Fin (2 ^ j + 2 ^ j)) : ℕ :=
  step.geometry.slotWidth (step.inputNetwork N).width (step.ownerAt v owners o).val
    (finSumFinEquiv.symm i)

/-- The width of all half-wires of the owner with number `o`. -/
def ownerWidth (o : Fin oc) : ℕ := ∑ i, step.halfWidth N v owners o i

/-- The width of the half-wires of the whole fiber. -/
def fiberWidth : ℕ := ∑ o, step.ownerWidth N v owners o

/-- The width of the private word with number `i`. -/
def privWidth (i : Fin pc) : ℕ :=
  term.width (privOrder.symm i).1.val.1 (privOrder.symm i).2.val

/-- The width of all private words. -/
def privateWidth : ℕ := ∑ i, step.privWidth N term v privOrder i

/-- The half-wires of the fiber in owner order, as one word. -/
def fiberWordEquiv :
    step.geometry.FiberArgs (step.inputNetwork N).width step.layout
      (step.outputNumbering.nodes.symm v) ≃ BitString (step.fiberWidth N v owners) :=
  (Equiv.piCongrLeft (fun a => step.geometry.OldArgs (step.inputNetwork N).width a.val)
    (owners.symm.trans (step.fiberEquiv v))).symm.trans
    ((Equiv.piCongrRight fun o =>
      step.geometry.oldArgsWordEquiv (step.inputNetwork N).width
        (step.ownerAt v owners o).val).trans
      (sliceFields (step.ownerWidth N v owners)).symm)

/-- The private words in the given order, as one word. -/
def privWordEquiv :
    step.geometry.LocalPrivateFields step.layout term.width (step.outputNumbering.nodes.symm v) ≃
      BitString (step.privateWidth N term v privOrder) :=
  (Equiv.piCurry fun (a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v))
    (e : Private step.layout a.val.2) => BitString (term.width a.val.1 e.val)).symm.trans
    ((Equiv.piCongrLeft (fun x : (a : step.geometry.LocalSite step.layout
      (step.outputNumbering.nodes.symm v)) × Private step.layout a.val.2 =>
        BitString (term.width x.1.val.1 x.2.val)) privOrder.symm).symm.trans
      (sliceFields (step.privWidth N term v privOrder)).symm)

/-- The hidden word of a shrinking stage: the half-wires of the fiber in owner order, then the
private words in the given order. -/
def hiddenWord : step.PreparedHidden N term v ≃
    BitString (step.fiberWidth N v owners + step.privateWidth N term v privOrder) :=
  ((step.fiberWordEquiv N v owners).prodCongr (step.privWordEquiv N term v privOrder)).trans
    (Fin.appendEquiv _ _)

variable (z : step.PreparedHidden N term v)

omit [Field K] in
theorem fiberWordEquiv_apply (x : step.geometry.FiberArgs (step.inputNetwork N).width step.layout
      (step.outputNumbering.nodes.symm v)) :
    step.fiberWordEquiv N v owners x = (sliceFields (step.ownerWidth N v owners)).symm
      (fun o => step.geometry.oldArgsWordEquiv (step.inputNetwork N).width
        (step.ownerAt v owners o).val (x (step.ownerAt v owners o))) :=
  rfl

omit [Field K] in
theorem privWordEquiv_apply (y : step.geometry.LocalPrivateFields step.layout term.width
      (step.outputNumbering.nodes.symm v)) :
    step.privWordEquiv N term v privOrder y = (sliceFields (step.privWidth N term v privOrder)).symm
      (fun i => y (privOrder.symm i).1 (privOrder.symm i).2) :=
  rfl

omit [Field K] in
theorem length_hiddenWord :
    (List.ofFn (step.hiddenWord N term v owners privOrder z)).length =
      step.fiberWidth N v owners + step.privateWidth N term v privOrder :=
  List.length_ofFn

omit [Field K] in
private theorem ofFn_hiddenWord :
    List.ofFn (step.hiddenWord N term v owners privOrder z) =
      List.ofFn (step.fiberWordEquiv N v owners z.1) ++
        List.ofFn (step.privWordEquiv N term v privOrder z.2) :=
  List.ofFn_fin_append _ _

/-- The hidden offset of half-wire `i` of the owner with number `o`. -/
def halfOffset (o : Fin oc) (i : Fin (2 ^ j + 2 ^ j)) : ℕ :=
  Packing.offset (step.ownerWidth N v owners) id o +
    Packing.offset (step.halfWidth N v owners o) id i

/-- The hidden offset of the private word with number `i`. -/
def privOffset (i : Fin pc) : ℕ :=
  step.fiberWidth N v owners + Packing.offset (step.privWidth N term v privOrder) id i

omit [Field K] in
theorem halfOffset_end (o : Fin oc) (i : Fin (2 ^ j + 2 ^ j)) :
    step.halfOffset N v owners o i + step.halfWidth N v owners o i ≤
      step.fiberWidth N v owners := by
  have inner := Packing.offset_add_le_sum (step.halfWidth N v owners o) id i
  have outer := Packing.offset_add_le_sum (step.ownerWidth N v owners) id o
  have own : ∑ i, step.halfWidth N v owners o i = step.ownerWidth N v owners o := rfl
  rw [own] at inner
  unfold halfOffset fiberWidth
  omega

omit [Field K] in
theorem privOffset_end (i : Fin pc) :
    step.privOffset N term v owners privOrder i + step.privWidth N term v privOrder i ≤
      step.fiberWidth N v owners + step.privateWidth N term v privOrder := by
  have := Packing.offset_add_le_sum (step.privWidth N term v privOrder) id i
  unfold privOffset privateWidth
  omega

omit [Field K] in
/-- The hidden bits of one half-wire of the owner with number `o`. -/
theorem read_hiddenWord_half (o : Fin oc) (i : Fin (2 ^ j + 2 ^ j)) :
    ((List.ofFn (step.hiddenWord N term v owners privOrder z)).drop
        (step.halfOffset N v owners o i)).take (step.halfWidth N v owners o i) =
      List.ofFn (step.geometry.oldSlot (step.inputNetwork N).width _
        (z.1 (step.ownerAt v owners o)) (finSumFinEquiv.symm i)) := by
  rw [ofFn_hiddenWord, drop_take_append_left _ _ (by
    rw [List.length_ofFn]; exact step.halfOffset_end N v owners o i)]
  unfold halfOffset
  rw [fiberWordEquiv_apply]
  refine Eq.trans (drop_take_ofFn_sliceFields_symm (step.ownerWidth N v owners)
    (fun o => step.geometry.oldArgsWordEquiv (step.inputNetwork N).width
      (step.ownerAt v owners o).val (z.1 (step.ownerAt v owners o))) o
    (Packing.offset_add_le_sum (step.halfWidth N v owners o) id i)) ?_
  have := step.geometry.read_oldArgsWordEquiv (step.inputNetwork N).width
    (step.ownerAt v owners o).val (z.1 (step.ownerAt v owners o)) (finSumFinEquiv.symm i)
  simp only [Equiv.apply_symm_apply] at this
  exact this

omit [Field K] in
/-- The hidden bits of the private word with number `i`. -/
theorem read_hiddenWord_private (i : Fin pc) :
    ((List.ofFn (step.hiddenWord N term v owners privOrder z)).drop
        (step.privOffset N term v owners privOrder i)).take
        (step.privWidth N term v privOrder i) =
      List.ofFn (z.2 (privOrder.symm i).1 (privOrder.symm i).2) := by
  have hlen : (List.ofFn (step.fiberWordEquiv N v owners z.1)).length =
      step.fiberWidth N v owners := List.length_ofFn
  have split := drop_take_append_right (List.ofFn (step.fiberWordEquiv N v owners z.1))
    (List.ofFn (step.privWordEquiv N term v privOrder z.2))
    (Packing.offset (step.privWidth N term v privOrder) id i)
    (step.privWidth N term v privOrder i)
  rw [hlen] at split
  rw [ofFn_hiddenWord, privOffset, split, privWordEquiv_apply]
  exact drop_take_ofFn_sliceFields_symm_block _ _ i

end ShrinkVertexStep

end BinaryLane

end Cslib.Circuits.Frontier.ShrinkPacking
