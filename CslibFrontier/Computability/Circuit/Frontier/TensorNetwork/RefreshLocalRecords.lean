/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshConversion
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshRouting
public import CslibFrontier.Computability.WordRAM.Record

/-!
# Addressing records at a restored port

Each port holds one old tensor, with one outgoing and one incoming field for every
old slot. Its new local map and two exterior bundles precede these fields. The
remaining records describe the restored slots and the two argument families of
`RefreshTable.entry`, namely the dense tie ends and incident expander arcs.

The slot numbering is a bijection from `Slot D pad`, so the restored degree includes
one external slot, the expander darts and any padding. The old tensor itself belongs
to the inherited records after this immediate block.

## Main definitions

* `RefreshRecord` distinguishes the roles at a port.
* `refreshRecordOrder` assigns each record its exact ordinal in the immediate block.

## Main results

* `refreshRecordOrder_half` locates the two consecutive banks of old half-fields.
* `writeWords_refreshHalves` reads back each field after a contiguous write to those
  banks and shows that the remaining records are unchanged.
-/

public section

namespace Cslib.RotationMap

open Circuits.Frontier.PortRefresh WordRAM

variable {D : Type} {ports pad degree edges : ℕ} (G : RotationMap (Fin ports) D)
  (v : Fin ports)

/-- One record of the immediate block at a restored port. -/
inductive RefreshRecord (pad : ℕ) (v : Fin ports) where
  /-- The grouped local map. -/
  | localMap
  /-- Outgoing or incoming exterior bundle. -/
  | bundle (side : Fin 2)
  /-- One outgoing or incoming half-field of the old tensor at this port. -/
  | half (side : Fin 2) (slot : Fin ports)
  /-- One oriented slot in the restored routing. -/
  | restored (side : Fin 2) (slot : Slot D pad)
  /-- One end of a dense tie, distinguishing both ends of a self-pair. -/
  | tie (e : RefreshTie (Fin ports)) (j : {j : Fin 2 // ![tieSrc e, tieDst e] j = v})
  /-- An incident arc of the expander supplying the grouped map. -/
  | arc (e : G.PortArcs v)

/-- Number of immediate records per port for a given restored degree and expander degree. -/
@[expose] def refreshRecordCount (ports degree edges : ℕ) : ℕ :=
  3 + 6 * ports + 2 * degree + 2 * edges

private def recordBanks : G.RefreshRecord pad v ≃
    Unit ⊕ Fin 2 ⊕ (Fin 2 × Fin ports) ⊕ (Fin 2 × Slot D pad) ⊕
      ((e : RefreshTie (Fin ports)) × {j : Fin 2 // ![tieSrc e, tieDst e] j = v}) ⊕
      G.PortArcs v where
  toFun
    | .localMap => .inl ()
    | .bundle s => .inr (.inl s)
    | .half s i => .inr (.inr (.inl (s, i)))
    | .restored s i => .inr (.inr (.inr (.inl (s, i))))
    | .tie e j => .inr (.inr (.inr (.inr (.inl ⟨e, j⟩))))
    | .arc e => .inr (.inr (.inr (.inr (.inr e))))
  invFun
    | .inl () => .localMap
    | .inr (.inl s) => .bundle s
    | .inr (.inr (.inl (s, i))) => .half s i
    | .inr (.inr (.inr (.inl (s, i)))) => .restored s i
    | .inr (.inr (.inr (.inr (.inl ⟨e, j⟩)))) => .tie e j
    | .inr (.inr (.inr (.inr (.inr e)))) => .arc e
  left_inv := by intro r; cases r <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _ | _) <;> rfl

/-- With finitely many expander directions, a port has finitely many immediate records. -/
instance [Finite D] : Finite (G.RefreshRecord pad v) :=
  Finite.of_equiv _ (G.recordBanks v).symm

variable (loopless : ∀ i, G.neighbor v i ≠ v)
  (slots : Slot D pad ≃ Fin degree) (darts : D ≃ Fin edges)

/-- Number the banks in evaluation order. The outgoing bank precedes the incoming bank
for each pair of oriented fields. Both supplied numberings are used in the inverse. -/
def refreshRecordOrder : G.RefreshRecord pad v ≃ Fin (refreshRecordCount ports degree edges) :=
  let join {A B : Type} {a b : ℕ} (x : A ≃ Fin a) (y : B ≃ Fin b) :
      A ⊕ B ≃ Fin (a + b) := (x.sumCongr y).trans finSumFinEquiv
  let ties := (tieEndNumbers v).symm.trans
    (((Equiv.refl (Fin 2)).prodCongr finSumFinEquiv).trans finProdFinEquiv)
  let arcs := (G.portArcNumbers v loopless).symm.trans (join darts darts)
  let restored := ((Equiv.refl (Fin 2)).prodCongr slots).trans finProdFinEquiv
  let order := join finOneEquiv.symm (join (Equiv.refl (Fin 2))
    (join (finProdFinEquiv (m := 2) (n := ports)) (join restored (join ties arcs))))
  (G.recordBanks v).trans (order.trans (finCongr (by unfold refreshRecordCount; omega)))

/-- The grouped map is the first record in the block. -/
theorem refreshRecordOrder_localMap :
    (G.refreshRecordOrder v loopless slots darts .localMap).val = 0 := by rfl

/-- Exterior bundle addresses immediately follow the grouped map. -/
theorem refreshRecordOrder_bundle (side : Fin 2) :
    (G.refreshRecordOrder v loopless slots darts (.bundle side)).val = 1 + side.val := by rfl

/-- The outgoing and incoming half-fields have consecutive addresses starting at three. -/
theorem refreshRecordOrder_half (side : Fin 2) (i : Fin ports) :
    (G.refreshRecordOrder v loopless slots darts (.half side i)).val =
      3 + (finProdFinEquiv (side, i)).val := by
  exact (Nat.add_assoc 1 2 (finProdFinEquiv (side, i)).val).symm

/-- Restored slots follow both half-field banks in the prescribed slot order. -/
theorem refreshRecordOrder_restored (side : Fin 2) (i : Slot D pad) :
    (G.refreshRecordOrder v loopless slots darts (.restored side i)).val =
      3 + 2 * ports + (finProdFinEquiv (side, slots i)).val := by
  change 1 + (2 + (2 * ports + (finProdFinEquiv (side, slots i)).val)) = _
  rw [← Nat.add_assoc, ← Nat.add_assoc]

/-- Write the two banks of old half-fields as a consecutive block of fixed-width records.
Every word of every other record retains its previous value. For three-word references,
`base` points at the local map and the write begins nine words later. -/
theorem writeWords_refreshHalves (mem : ℕ → ℕ) (base : ℕ) {width : ℕ}
    (words : Fin (2 * ports * width) → ℕ) (r : G.RefreshRecord pad v) (j : Fin width) :
    let address := base + width * (G.refreshRecordOrder v loopless slots darts r).val + j.val
    writeWords mem (base + width * 3) words address =
      match r with
      | .half side i => words (finProdFinEquiv (finProdFinEquiv (side, i), j))
      | _ => mem address := by
  let number := G.refreshRecordOrder v loopless slots darts
  intro address
  by_cases h : ∃ side i, r = .half side i
  · obtain ⟨side, i, rfl⟩ := h
    have ha : address = base + width * 3 +
        (finProdFinEquiv (finProdFinEquiv (side, i), j)).val := by
      unfold address
      rw [refreshRecordOrder_half]
      change _ = _ + (j.val + width * (finProdFinEquiv (side, i)).val)
      ring
    rw [ha, writeWords_add_fin]
  · have outside : (number r).val < 3 ∨ 3 + 2 * ports ≤ (number r).val := by
      by_contra! hin
      let k : Fin (2 * ports) := ⟨(number r).val - 3, by omega⟩
      obtain ⟨⟨side, i⟩, hk⟩ := finProdFinEquiv.surjective k
      refine h ⟨side, i, number.injective (Fin.ext ?_)⟩
      rw [show (number (.half side i)).val = _ from
        G.refreshRecordOrder_half v loopless slots darts side i, hk]
      dsimp [k]
      omega
    have untouched : writeWords mem (base + width * 3) words address = mem address := by
      apply writeWords_of_not_owns
      change ¬(base + width * 3 ≤ base + width * (number r).val + j.val ∧
        base + width * (number r).val + j.val < base + width * 3 + 2 * ports * width)
      rcases outside with before | after
      · have := Nat.mul_le_mul_left width before
        rw [Nat.mul_succ] at this
        omega
      · have := Nat.mul_le_mul_left width after
        rw [Nat.mul_add, Nat.mul_comm width (2 * ports)] at this
        omega
    cases r <;> first | exact untouched | exact (h ⟨_, _, rfl⟩).elim

end Cslib.RotationMap
