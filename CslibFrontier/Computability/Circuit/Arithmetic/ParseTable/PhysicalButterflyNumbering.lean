/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketHistoryOccurrence
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketHistoryOccurrence
import CslibFrontier.Foundations.Data.BitString.Binary
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyNetwork

/-!
# The four physical arcs in the padded butterfly numbering

Use the cursor as the numbered base and the binary lane as the free coordinate.
Slots zero and one carry the stay and flip arcs. The padded level preserves the
slot number on arrival. This identifies the four numbered half-fields with the
four physical words used by the weighted bucket's native request.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly.NativeWeightedBucket
open ShrinkVertexStep

/-- The stay and flip slots are numbers zero and one in the padded degree. -/
@[expose] def butterflyPortSlot {d : ℕ} (hd : 2 ≤ d) : Bool ↪ Fin d where
  toFun b := ⟨b.toNat, (Bool.toNat_lt b).trans_le hd⟩
  inj' := by
    intro a b e
    have same := congrArg Fin.val e
    cases a <;> cases b <;> first | rfl | contradiction

/-- A cyclic rotation on at least two positions has no fixed point. -/
private theorem cyclic_ne {n : ℕ} (hn : 2 ≤ n) (j : Fin n) : finRotate n j ≠ j := by
  intro he
  have : NeZero n := ⟨by omega⟩
  rw [finRotate_apply, add_eq_left] at he
  have hv := congrArg Fin.val he
  rw [Fin.val_one', Nat.mod_eq_of_lt hn, Fin.val_zero] at hv
  contradiction

/-- A padded degree gives a loop-free initial level when the butterfly has
at least two cursor positions. Every extra slot advances the cursor with zero
lane displacement. -/
def paddedButterflyLevel {h : ℕ} (hh : 2 ≤ h) (d : ℕ) : Level h d h where
  base := (finRotate h).prodCongr (Equiv.refl _)
  loopless := fun a => cyclic_ne hh a.1
  shift := fun (cursor, slot) =>
    if slot.val = 1 then
      (BitString.equivFin h).symm
        ⟨2 ^ cursor.val, Nat.pow_lt_pow_right Nat.one_lt_two cursor.isLt⟩
    else 0

/-- The original lane number becomes the corresponding free binary coordinate. -/
@[expose] def numberedButterflyPosition (h : ℕ) :
    Butterfly.Position h ≃ NumberedPosition h h :=
  (Equiv.refl _).prodCongr (BitString.equivFin h).symm

/-- Each actual butterfly dart embeds into the padded slots of the numbered level. -/
@[expose] def numberedButterflyArc {h d : ℕ} (hd : 2 ≤ d) :
    Butterfly.Arc h ↪ Arc h d h where
  toFun := fun ((cursor, lane), side) =>
    ((cursor, butterflyPortSlot hd side), (BitString.equivFin h).symm lane)
  inj' := by
    rintro ⟨⟨c, x⟩, b⟩ ⟨⟨c', x'⟩, b'⟩ equal
    obtain ⟨baseEq, laneEq⟩ := Prod.mk.inj equal
    obtain ⟨rfl, slotEq⟩ := Prod.mk.inj baseEq
    obtain rfl := (BitString.equivFin h).symm.injective laneEq
    obtain rfl := (butterflyPortSlot hd).injective slotEq
    rfl

/-- Routing an embedded physical arc reaches the actual destination cursor and
lane, with the same numbered slot at its arrival. -/
theorem paddedButterfly_route_arc {h d : ℕ} (hh : 2 ≤ h) (hd : 2 ≤ d)
    (v : Butterfly.Position h) (b : Bool) :
    let dest := numberedButterflyPosition h (Butterfly.target (v, b))
    (paddedButterflyLevel hh d).route (numberedButterflyArc hd (v, b)) =
      ((dest.1, butterflyPortSlot hd b), dest.2) := by
  obtain ⟨c, lane⟩ := v
  change ((finRotate h c, butterflyPortSlot hd b),
      (BitString.equivFin h).symm lane + (paddedButterflyLevel hh d).shift
        (c, butterflyPortSlot hd b)) =
    ((finRotate h c, butterflyPortSlot hd b),
      (BitString.equivFin h).symm (Butterfly.across c lane b))
  cases b
  · change ((finRotate h c, butterflyPortSlot hd false),
        (BitString.equivFin h).symm lane + 0) =
      ((finRotate h c, butterflyPortSlot hd false), (BitString.equivFin h).symm lane)
    rw [add_zero]
  · refine Prod.ext rfl ?_
    let mask : Fin (2 ^ h) := ⟨2 ^ c.val, Nat.pow_lt_pow_right Nat.one_lt_two c.isLt⟩
    change (BitString.equivFin h).symm lane + (BitString.equivFin h).symm mask =
      (BitString.equivFin h).symm (Butterfly.across c lane true)
    apply (BitString.equivFin h).injective
    apply Fin.ext
    simp only [BitString.val_equivFin_add, Equiv.apply_symm_apply]
    rfl

/-- Inverse routing at a named arrival slot reads the embedded incoming
butterfly arc. -/
theorem paddedButterfly_arrival_arc {h d : ℕ} (hh : 2 ≤ h) (hd : 2 ≤ d)
    (v : Butterfly.Position h) (b : Bool) :
    let dest := numberedButterflyPosition h v
    (paddedButterflyLevel hh d).route.symm ((dest.1, butterflyPortSlot hd b), dest.2) =
      numberedButterflyArc hd (Butterfly.incoming v b) := by
  intro dest
  apply (paddedButterflyLevel hh d).route.injective
  rw [Equiv.apply_symm_apply]
  cases incoming_eq : Butterfly.incoming v b with
  | mk src side =>
    have hSide : side = b := by simpa only [Butterfly.incoming] using
      (congrArg Prod.snd incoming_eq).symm
    subst side
    rw [paddedButterfly_route_arc]
    rw [← incoming_eq, Butterfly.target_incoming]

/-- Select the source dart of a numbered departure or arrival half-wire at
one original butterfly position. -/
def paddedButterflyHalfArc {h d : ℕ} (hh : 2 ≤ h) (v : Butterfly.Position h) :
    Fin d ⊕ Fin d → Arc h d h :=
  let source := numberedButterflyPosition h v
  Sum.elim (fun e => ((source.1, e), source.2))
    (fun e => (paddedButterflyLevel hh d).route.symm ((source.1, e), source.2))

/-- The four selected half-keys use exactly the weighted verifier's physical
arc order: outgoing stay, outgoing flip, incoming stay and incoming flip. -/
theorem paddedButterfly_bucket_arcs {h d : ℕ} (hh : 2 ≤ h) (hd : 2 ≤ d)
    (v : Butterfly.Position h) (i : Fin 4) :
    let slots := butterflyPortSlot hd
    paddedButterflyHalfArc hh v (bucketHalfSlot slots slots i) =
      numberedButterflyArc hd (packetArc v i) := by
  intro slots
  fin_cases i
  · rfl
  · rfl
  · exact paddedButterfly_arrival_arc hh hd v false
  · exact paddedButterfly_arrival_arc hh hd v true

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
