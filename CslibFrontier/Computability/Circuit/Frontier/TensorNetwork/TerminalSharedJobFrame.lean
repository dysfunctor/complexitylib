/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkTerminalJobFrame
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalGatheredTape

/-!
# Run a fixed map job from the gathered terminal tape

An occurrence names its argument records by keys, with exact widths. The
same native tape can supply any number of such occurrences. The processor
uses its fixed frame after the runtime gather has filled that tape.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

variable {A : Type} {n : ℕ} (layout : FieldTape A n)
  (p : Party) (supplyWidth : Supply → ℕ) (targetWidth : ℕ)

/-- A map's actual supply and demand fields in the common record family. -/
structure FieldTape.FrameFields where
  /-- Record key of each incident supply. -/
  supplyKey : Incident p → A
  /-- Key of the padded demand. -/
  targetKey : A
  /-- The physical record width equals the exact supply field width. -/
  supplyWidth_eq : ∀ e, layout.width (supplyKey e) = supplyWidth e.val
  /-- The physical record width equals the exact padded demand width. -/
  targetWidth_eq : layout.width targetKey = targetWidth

namespace FieldTape.FrameFields

variable {layout p supplyWidth targetWidth}
  (keys : layout.FrameFields p supplyWidth targetWidth)

/-- The supply slice of the shared tape. -/
def supplyRef (e : Incident p) : FieldRef 0 layout.extent (supplyWidth e.val) :=
  layout.internalRefOfWidth (keys.supplyKey e) (keys.supplyWidth_eq e)

/-- The padded demand slice of the shared tape. -/
def targetRef : FieldRef 0 layout.extent targetWidth :=
  layout.internalRefOfWidth keys.targetKey keys.targetWidth_eq

/-- Read the value of an incident supply record at its declared width. -/
def supplyWord (words : (a : A) → BitString (layout.width a))
    (e : Incident p) : BitString (supplyWidth e.val) :=
  keys.supplyWidth_eq e ▸ words (keys.supplyKey e)

/-- Read the value of the padded demand record. -/
def targetWord (words : (a : A) → BitString (layout.width a)) : BitString targetWidth :=
  keys.targetWidth_eq ▸ words keys.targetKey

/-- The frame's literal supply reference agrees with the record value. -/
theorem read_supplyRef (words : (a : A) → BitString (layout.width a)) (e : Incident p) :
    FieldRef.read (fun _ => false) (layout.pack words) (keys.supplyRef e) =
      keys.supplyWord words e :=
  layout.read_internalRefOfWidth _ words (keys.supplyKey e) (keys.supplyWidth_eq e)

/-- The frame's literal demand reference agrees with the record value. -/
theorem read_targetRef (words : (a : A) → BitString (layout.width a)) :
    FieldRef.read (fun _ => false) (layout.pack words) keys.targetRef = keys.targetWord words :=
  layout.read_internalRefOfWidth _ words keys.targetKey keys.targetWidth_eq

end FieldTape.FrameFields

end Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

namespace Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid

open Cslib.WordRAM Finset SixPartyLayout NativeMotifInput
open NativeMotifInput.TerminalRecordGather

variable {A K : Type} {n u : ℕ} (S : ShrinkGrid K)
  (old : Demand → ℕ) (z : Demand → Fin (S.resolution + 1))
  (fits : ∀ p, targetWidth old p ≤ ∑ _ : Fin u, targetWidth (fun e => S.power * (z e).val) p)
  (payload : PayloadVector u (S.shape z).bound) (p : Party)
  (layout : FieldTape A n) (keys : layout.FrameFields p (fun e => u * S.power + (payload e).val)
    (u * targetWidth (fun e => S.power * (z e).val) p))

/-- The descriptor points directly into the shared physical tape. -/
def sharedDescriptor {cap count : ℕ} (bound : ∀ e, (payload e).val ≤ u * cap)
    (claim : Fin count → ℕ) :
    Descriptor (S.frameSizes (u := u) z p cap count) p 0 layout.extent :=
  S.frameDescriptor z payload p bound keys.supplyRef keys.targetRef claim

/-- Gather the declared shared fields, then use their physical readback in the
fixed native frame. The two executions share the very same packed words. -/
theorem gatheredFrame_exec {cap count w rows dst : ℕ}
    (bound : ∀ e, (payload e).val ≤ u * cap) (claim : Fin count → ℕ)
    (x : BitString (targetWidth old p))
    (words : (key : A) → BitString (layout.width key))
    (demand : keys.targetWord words = S.frameTarget old z p x)
    (mem : ℕ → ℕ) (source : Fin n → ℕ) (image : RowImage layout rows dst mem source)
    (sourceWords : ∀ i (j : Fin (layout.lengths i)),
      mem (source i + j.val) = (words (layout.order.symm i) j).toNat)
    (hOne : Fits w 1) (hGatherEnd : Fits w (dst + layout.extent))
    (shape : NativeScalar.Shape (S.shape z).width (fun e => S.power * (z e).val))
    (index : EntryIndex (S.shape z).width (fun e => S.power * (z e).val) ≃ Fin count)
    (hShape : shape.bits = cap) (hCap : cap ≤ w) (hPower : S.power ≤ w)
    (hEndpoint : Fits w (S.frameSizes (u := u) z p cap count).endpoint)
    (hFits : InputFits w (NativeMotifInput.words
      (S.sharedDescriptor z payload p layout keys bound claim) (fun _ => false)
      (layout.pack words) shape index)) :
    ∃ y, ExecWithin w code (initial rows n mem) y (7 * layout.extent + 13 * n + 2) ∧
      readTape layout dst y.mem = layout.pack words ∧
      (∀ q, q < dst ∨ dst + layout.extent ≤ q → y.mem q = mem q) ∧
      ∃ b ticks : ℕ, b ≤ 1 ∧
        ticks ≤ 41 * (u * S.power) + 99 * (u * cap) + 394 * u + 14 * count + 849 ∧
        Executes w NativeRawLocalJob.processor (.init (frameWords
          (compileFrame (S.sharedDescriptor z payload p layout keys bound claim)
            (fun _ => false) shape index, List.ofFn (readTape layout dst y.mem)))) b ticks ∧
        (b = 1 ↔ ∃ labels, S.partyEntryLabels old z fits payload p x
          (keys.supplyWord words) = some labels ∧ ∀ e, claim (index e) = exponent labels e) := by
  obtain ⟨y, gather, readback, frame⟩ :=
    gather_packed_exec layout mem source image words sourceWords hOne hGatherEnd
  refine ⟨y, gather, readback, frame, ?_⟩
  rw [readback]
  exact S.frame_exec old z fits payload p bound keys.supplyRef keys.targetRef claim (fun _ => false)
    (layout.pack words) x (keys.supplyWord words) (keys.read_supplyRef words)
    ((keys.read_targetRef words).trans demand) shape index hShape hCap hPower hEndpoint hFits

end Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid
