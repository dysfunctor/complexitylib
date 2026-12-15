/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkTerminalJobFrame
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalFieldTape

/-!
# Materialize the fixed job tape of a selected shrinking map

The first eight records follow the fixed native supply order, and the final
record is its padded demand in copy-major order. Nonincident supplies have
zero width. Every descriptor reference is determined by the widths before
the tape is filled.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid

open Cslib.WordRAM Finset SixPartyLayout NativeMotifInput NativeMotifLayout

variable {K : Type} (S : ShrinkGrid K) {u : ℕ}
  (old : Demand → ℕ) (z : Demand → Fin (S.resolution + 1))
  (fits : ∀ p, targetWidth old p ≤ ∑ _ : Fin u, targetWidth (fun e => S.power * (z e).val) p)
  (payload : PayloadVector u (S.shape z).bound) (p : Party)

/-- Place the demand after the eight native supply columns. -/
def argumentOrder : Supply ⊕ Unit ≃ Fin 9 :=
  let one : Unit ≃ Fin 1 :=
    ⟨fun _ => 0, fun _ => (), fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  (NativeAdmission.supplyOrder.symm.sumCongr one).trans finSumFinEquiv

/-- The native argument keys, with exact widths at each incident supply and at the demand. -/
def argumentLayout : FieldTape (Supply ⊕ Unit) 9 where
  order := argumentOrder
  width
    | .inl e => if supplySrc e = p ∨ supplyTgt e = p then u * S.power + (payload e).val else 0
    | .inr () => u * targetWidth (fun e => S.power * (z e).val) p

/-- At an incident supply, the tape occupies the selected header and payload width. -/
theorem argumentWidth_supply (e : Incident p) :
    (S.argumentLayout z payload p).width (.inl e.val) = u * S.power + (payload e.val).val :=
  ite_eq_left e.property

/-- Materialize one local supply reference in the selected tape. -/
def argumentSupply (e : Incident p) :
    FieldRef 0 (S.argumentLayout z payload p).extent (u * S.power + (payload e.val).val) :=
  (S.argumentLayout z payload p).internalRefOfWidth (.inl e.val)
    (S.argumentWidth_supply z payload p e)

/-- The demand reference uses the last field of the same tape. -/
def argumentTarget :
    FieldRef 0 (S.argumentLayout z payload p).extent
      (u * targetWidth (fun e => S.power * (z e).val) p) :=
  (S.argumentLayout z payload p).internalRef (.inr ())

/-- The actual derived words indexed by their spill slots before physical packing. -/
def argumentWords (x : BitString (targetWidth old p))
    (input : SourceFields (fun e => u * S.power + (payload e).val) p) :
    (a : Supply ⊕ Unit) → BitString ((S.argumentLayout z payload p).width a)
  | .inl e => if h : supplySrc e = p ∨ supplyTgt e = p then
      (S.argumentWidth_supply z payload p ⟨e, h⟩).symm ▸ input ⟨e, h⟩
    else fun _ => false
  | .inr () => S.frameTarget old z p x

/-- The derived argument tape for the fixed native processor. -/
def argumentTape (x : BitString (targetWidth old p))
    (input : SourceFields (fun e => u * S.power + (payload e).val) p) :
    BitString (S.argumentLayout z payload p).extent :=
  (S.argumentLayout z payload p).pack (S.argumentWords old z payload p x input)

private theorem restore_width {w x : ℕ} (h : w = x) (bits : BitString x) :
    (h ▸ (h.symm ▸ bits : BitString w) : BitString x) = bits := by
  cases h
  rfl

/-- Read back the exact addressed supply word, with the declared width. -/
theorem read_argumentSupply (x : BitString (targetWidth old p))
    (input : SourceFields (fun e => u * S.power + (payload e).val) p) (e : Incident p) :
    FieldRef.read (fun _ => false) (S.argumentTape old z payload p x input)
      (S.argumentSupply z payload p e) = input e := by
  rw [argumentTape, argumentSupply, FieldTape.read_internalRefOfWidth]
  simp only [argumentWords, dite_eq_left e.property]
  exact restore_width (S.argumentWidth_supply z payload p e) (input e)

/-- Read back the exact copy-major demand word. -/
theorem read_argumentTarget (x : BitString (targetWidth old p))
    (input : SourceFields (fun e => u * S.power + (payload e).val) p) :
    FieldRef.read (fun _ => false) (S.argumentTape old z payload p x input)
      (S.argumentTarget z payload p) = S.frameTarget old z p x :=
  (S.argumentLayout z payload p).read_internalRef _ _ (.inr ())

/-- Nine native records suffice, with each nonincident supply charged zero bits. -/
theorem argumentExtent_le (W : ℕ)
    (supplies : ∀ e : Incident p, u * S.power + (payload e.val).val ≤ W)
    (target : u * targetWidth (fun e => S.power * (z e).val) p ≤ W) :
    (S.argumentLayout z payload p).extent ≤ 9 * W := by
  apply FieldTape.extent_le
  rintro (e | _)
  · by_cases h : supplySrc e = p ∨ supplyTgt e = p
    · exact (S.argumentWidth_supply z payload p ⟨e, h⟩).symm ▸ supplies ⟨e, h⟩
    · simp only [argumentLayout, ite_eq_right h, Nat.zero_le]
  · exact target

/-- Build the fixed native descriptor using the selected map's physical argument slots. -/
def packedDescriptor {cap count : ℕ} (bound : ∀ e, (payload e).val ≤ u * cap)
    (claim : Fin count → ℕ) :
    Descriptor (S.frameSizes (u := u) z p cap count) p 0 (S.argumentLayout z payload p).extent :=
  S.frameDescriptor z payload p bound (S.argumentSupply z payload p)
    (S.argumentTarget z payload p) claim

/-- The compiled fixed frame on the physically packed tape has the exact grid verdict. -/
theorem packedFrame_exec {cap count w : ℕ}
    (bound : ∀ e, (payload e).val ≤ u * cap) (claim : Fin count → ℕ)
    (x : BitString (targetWidth old p))
    (input : SourceFields (fun e => u * S.power + (payload e).val) p)
    (shape : NativeScalar.Shape (S.shape z).width (fun e => S.power * (z e).val))
    (index : EntryIndex (S.shape z).width (fun e => S.power * (z e).val) ≃ Fin count)
    (hShape : shape.bits = cap) (hCap : cap ≤ w) (hPower : S.power ≤ w)
    (hEndpoint : Fits w (S.frameSizes (u := u) z p cap count).endpoint)
    (hFits : InputFits w (words (S.packedDescriptor z payload p bound claim) (fun _ => false)
      (S.argumentTape old z payload p x input) shape index)) :
    let D := S.packedDescriptor z payload p bound claim
    let guess := S.argumentTape old z payload p x input
    ∃ b ticks : ℕ, b ≤ 1 ∧
      ticks ≤ 41 * (u * S.power) + 99 * (u * cap) + 394 * u + 14 * count + 849 ∧
      Executes w NativeRawLocalJob.processor
        (.init (frameWords (compileFrame D (fun _ => false) shape index, List.ofFn guess)))
        b ticks ∧
      (b = 1 ↔ ∃ labels, S.partyEntryLabels old z fits payload p x input = some labels ∧
        ∀ e, claim (index e) = exponent labels e) :=
  S.frame_exec old z fits payload p bound (S.argumentSupply z payload p)
    (S.argumentTarget z payload p) claim _ _ x input
    (S.read_argumentSupply old z payload p x input)
    (S.read_argumentTarget old z payload p x input)
    shape index hShape hCap hPower hEndpoint hFits

end Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid
