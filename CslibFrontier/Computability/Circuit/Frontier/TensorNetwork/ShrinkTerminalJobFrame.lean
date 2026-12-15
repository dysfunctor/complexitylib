/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifFrame
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGridNetwork

/-!
# The fixed native frame for an actual shrinking grid entry

Supply references address the selector header and payload as one word. The
native target reference addresses the zero-padded old exterior argument in
copy order. These exact words make the fixed frame select the scalar entries
in the actual grid map, including rejection for a malformed selector.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid

open Cslib.WordRAM Finset SixPartyLayout
open NativeMotifInput NativeMotifLayout

variable {K : Type} (S : ShrinkGrid K) {u outside hidden : ℕ}
  (old : Demand → ℕ) (z : Demand → Fin (S.resolution + 1))
  (fits : ∀ p, targetWidth old p ≤ ∑ _ : Fin u, targetWidth (fun e => S.power * (z e).val) p)
  (payload : PayloadVector u (S.shape z).bound) (p : Party)

/-- The actual target slices of the map, packed in the native copy-major order. -/
def frameTarget (x : BitString (targetWidth old p)) :
    BitString (u * targetWidth (fun e => S.power * (z e).val) p) :=
  fun i =>
    let j := finProdFinEquiv.symm i
    sliceFields (fun _ : Fin u => targetWidth (fun e => S.power * (z e).val) p)
      (BitString.zeroExtend x) j.1 j.2

/-- The fixed native coordinates of this selected grid occurrence. -/
abbrev frameSizes (cap count : ℕ) : Sizes :=
  ⟨(S.shape z).count, u, S.power, cap, targetWidth (fun e => S.power * (z e).val) p, count⟩

/-- Install physical tape references of the known target and supply widths. -/
def frameDescriptor {cap count : ℕ}
    (bound : ∀ e, (payload e).val ≤ u * cap)
    (supply : (e : Incident p) → FieldRef outside hidden (u * S.power + (payload e.val).val))
    (target : FieldRef outside hidden (u * targetWidth (fun e => S.power * (z e).val) p))
    (claim : Fin count → ℕ) : Descriptor (frameSizes (u := u) S z p cap count) p outside hidden :=
  ⟨fun e => (payload e).val, bound, supply, target, claim⟩

private theorem fields_read {cap count : ℕ}
    (D : Descriptor (frameSizes (u := u) S z p cap count) p outside hidden)
    (pub : BitString outside) (guess : BitString hidden) (e : Incident p) :
    D.fields pub guess e = (SelectorField.equivBits u S.power (D.payload e.val)).symm
      (FieldRef.read pub guess (D.supply e)) := by
  unfold Descriptor.fields SelectorField.equivBits
  apply congrArg₂ SelectorField.mk
  · funext i j
    apply congrArg (FieldRef.read pub guess (D.supply e))
    apply Fin.ext
    change i.val * S.power + j.val = j.val + S.power * i.val
    ac_rfl
  · rfl

/-- A matching native input selects exactly the actual grid-entry labels. -/
theorem frameLabels_eq {cap count : ℕ}
    (bound : ∀ e, (payload e).val ≤ u * cap)
    (supply : (e : Incident p) → FieldRef outside hidden (u * S.power + (payload e.val).val))
    (target : FieldRef outside hidden (u * targetWidth (fun e => S.power * (z e).val) p))
    (claim : Fin count → ℕ) (pub : BitString outside) (guess : BitString hidden)
    (x : BitString (targetWidth old p)) (input : SourceFields (fun e => u * S.power +
      (payload e).val) p)
    (hSupply : ∀ e, FieldRef.read pub guess (supply e) = input e)
    (hTarget : FieldRef.read pub guess target = frameTarget S old z p x) :
    let D := frameDescriptor S z payload p bound supply target claim
    localEntry (S.shape z).width (fun e => S.power * (z e).val) p D.payload (D.fields pub guess)
      (D.demandField pub guess _ rfl) = S.partyEntryLabels old z fits payload p x input := by
  let D := frameDescriptor S z payload p bound supply target claim
  change localEntry (S.shape z).width (fun e => S.power * (z e).val) p
    (fun e => (payload e).val) (D.fields pub guess) (D.demandField pub guess _ rfl) = _
  have sources (e : Incident p) : D.fields pub guess e =
      (SelectorField.equivBits u S.power (payload e.val).val).symm (input e) :=
    (fields_read S z p D pub guess e).trans (congrArg _ (hSupply e))
  have targets (i : Fin u) (j : Fin (targetWidth (fun e => S.power * (z e).val) p)) :
      D.demandField pub guess _ rfl i j =
        sliceFields (fun _ : Fin u => targetWidth (fun e => S.power * (z e).val) p)
          (BitString.zeroExtend x) i j := by
    calc
      _ = FieldRef.read pub guess target (finProdFinEquiv (i, j)) := by
        unfold Descriptor.demandField Descriptor.output
        apply congrArg (FieldRef.read pub guess target)
        apply Fin.ext
        change i.val * targetWidth (fun e => S.power * (z e).val) p + j.val =
          j.val + targetWidth (fun e => S.power * (z e).val) p * i.val
        ac_rfl
      _ = _ := by
        rw [hTarget]
        simp only [frameTarget, finProdFinEquiv.symm_apply_apply]
  unfold partyEntryLabels
  rw [funext sources, funext fun i => funext (targets i)]

/-- The scalar selected from the fixed frame is the actual installed grid value. -/
theorem frameEntry_eq [Field K] {cap count : ℕ}
    (bound : ∀ e, (payload e).val ≤ u * cap)
    (supply : (e : Incident p) → FieldRef outside hidden (u * S.power + (payload e.val).val))
    (target : FieldRef outside hidden (u * targetWidth (fun e => S.power * (z e).val) p))
    (claim : Fin count → ℕ) (pub : BitString outside) (guess : BitString hidden)
    (x : BitString (targetWidth old p))
    (input : SourceFields (fun e => u * S.power + (payload e).val) p)
    (hSupply : ∀ e, FieldRef.read pub guess (supply e) = input e)
    (hTarget : FieldRef.read pub guess target = frameTarget S old z p x) :
    let D := frameDescriptor S z payload p bound supply target claim
    evalEntry (S.scalar z)
      (localEntry (S.shape z).width (fun e => S.power * (z e).val) p D.payload
        (D.fields pub guess) (D.demandField pub guess _ rfl)) =
      S.partyEntry old z fits payload p x input := by
  exact congrArg (evalEntry (S.scalar z))
    (frameLabels_eq S old z fits payload p bound supply target claim pub guess x input
      hSupply hTarget)

/-- The native frame runs the checked fixed processor with the admission and
exponent verdict of the actual shrinking entry on those same words. -/
theorem frame_exec {cap count w : ℕ}
    (bound : ∀ e, (payload e).val ≤ u * cap)
    (supply : (e : Incident p) → FieldRef outside hidden (u * S.power + (payload e.val).val))
    (target : FieldRef outside hidden (u * targetWidth (fun e => S.power * (z e).val) p))
    (claim : Fin count → ℕ) (pub : BitString outside) (guess : BitString hidden)
    (x : BitString (targetWidth old p))
    (input : SourceFields (fun e => u * S.power + (payload e).val) p)
    (hSupply : ∀ e, FieldRef.read pub guess (supply e) = input e)
    (hTarget : FieldRef.read pub guess target = frameTarget S old z p x)
    (shape : NativeScalar.Shape (S.shape z).width (fun e => S.power * (z e).val))
    (index : EntryIndex (S.shape z).width (fun e => S.power * (z e).val) ≃ Fin count)
    (hShape : shape.bits = cap) (hCap : cap ≤ w) (hPower : S.power ≤ w)
    (hEndpoint : Fits w (frameSizes (u := u) S z p cap count).endpoint)
    (hFits : InputFits w (words (frameDescriptor S z payload p bound supply target claim)
      pub guess shape index)) :
    let D := frameDescriptor S z payload p bound supply target claim
    ∃ b ticks : ℕ, b ≤ 1 ∧
      ticks ≤ 41 * (u * S.power) + 99 * (u * cap) + 394 * u + 14 * count + 849 ∧
      Executes w NativeRawLocalJob.processor
        (.init (frameWords (compileFrame D pub shape index, List.ofFn guess))) b ticks ∧
      (b = 1 ↔ ∃ labels, S.partyEntryLabels old z fits payload p x input = some labels ∧
        ∀ e, claim (index e) = exponent labels e) := by
  let D := frameDescriptor S z payload p bound supply target claim
  obtain ⟨b, ticks, hBit, hTicks, hRun, hVerdict⟩ :=
    processor_exec D pub guess shape index hShape rfl hCap hPower hEndpoint hFits
  have hLabels := frameLabels_eq S old z fits payload p bound supply target claim
    pub guess x input hSupply hTarget
  refine ⟨b, ticks, hBit, hTicks, ?_, ?_⟩
  · exact (frameWords_compile D pub guess shape index).symm ▸ hRun
  · exact hVerdict.trans (Iff.of_eq (congrArg (fun selected => ∃ labels,
      selected = some labels ∧ ∀ e, claim (index e) = exponent labels e) hLabels))

end Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid
