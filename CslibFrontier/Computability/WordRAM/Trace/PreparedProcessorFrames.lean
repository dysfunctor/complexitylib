/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativeLiteralHeader
import all CslibFrontier.Computability.WordRAM.Trace.ProcessorPinBaseline
import all CslibFrontier.Computability.WordRAM.Trace.ProcessorFrames

/-!
# Complete native preparation of checker and private word rectangles

One fixed code writes the signed header and initializes every checker baseline
slot. The private code also emits its three size fields and each reserved
record tag before filling the destination rectangle. Both constructions start
from arbitrary memory and preserve every address outside the reserved regions.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.PinBaseline

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

private abbrev prefixBank (r : ℕ) : Fin r ↪ Fin (r + 13) := Fin.castAddEmb 13
private abbrev frameBank (r : ℕ) : Fin 13 ↪ Fin (r + 13) := Fin.natAddEmb r

private def followedByFrames {r : ℕ} (prefixCode : Code .exact r) : Code .exact (r + 13) :=
  .seq (prefixCode.rename (prefixBank r)) (code.rename (frameBank r))

private def withFrameRegisters {r : ℕ} (prefixData : Data r) (L : Layout) : Data (r + 13) :=
  ⟨Fin.append prefixData.regs (initial L prefixData.mem).regs, prefixData.mem⟩

private theorem prefix_view {r : ℕ} (m : Data r) (L : Layout) :
    (withFrameRegisters m L).comap (prefixBank r) = m := by
  ext i : 2
  · simp [withFrameRegisters, Fin.castAddEmb]
  · rfl

private theorem frame_view {r : ℕ} (m : Data r) (L : Layout) :
    (withFrameRegisters m L).comap (frameBank r) = initial L m.mem := by
  ext i : 2
  · exact Fin.append_right _ _ _
  · rfl

private theorem banks_disjoint {r : ℕ} (i : Fin r) (j : Fin 13) :
    prefixBank r i ≠ frameBank r j := by
  intro he
  have h := congrArg Fin.val he
  change i.val = r + j.val at h
  have := i.isLt
  omega

private theorem frame_exec {r w T : ℕ} {pre : Code .exact r} {x y : Data r}
    (hp : ExecWithin w pre x y T) (L : Layout) (hw : 0 < L.width) (h2 : Fits w 2)
    (hsep : L.source + L.prefixLen ≤ L.target) (hf : Fits w (L.target + L.cells)) :
    ∃ result, ExecWithin w (followedByFrames pre) (withFrameRegisters x L) result
      (T + (13 * L.cells + 2)) ∧
      (∀ (i : Fin L.count) (j : Fin L.width),
        result.mem (L.target + i.val * L.width + j.val) = L.field y.mem j.val) ∧
      ∀ a, a < L.target ∨ L.target + L.cells ≤ a → result.mem a = y.mem a := by
  let start := withFrameRegisters x L
  let middle := y.extend (prefixBank r) start
  have h₁ : ExecWithin w (pre.rename (prefixBank r)) start middle T :=
    ExecWithin.rename (prefixBank r).injective (by rwa [prefix_view])
  have hm : middle.comap (frameBank r) = initial L y.mem := by
    ext j : 2
    · change Function.extend (prefixBank r) y.regs start.regs (frameBank r j) = _
      rw [Function.extend_apply' _ _ _ (fun ⟨i, he⟩ => banks_disjoint i j he)]
      exact congrArg (fun d : Data 13 => d.regs j) (frame_view x L)
    · rfl
  obtain ⟨z, hz, hwords, hframe⟩ := code_rows w L y.mem hw h2 hsep hf
  have h₂ : ExecWithin w (code.rename (frameBank r)) middle (z.extend (frameBank r) middle)
      (13 * L.cells + 2) :=
    ExecWithin.rename (frameBank r).injective (by rwa [hm])
  exact ⟨z.extend (frameBank r) middle, h₁.seq h₂, hwords, hframe⟩

/-- Generate every empty checker word from the fixed signed checker description. -/
def prepareCheckerFrames (program : Desc) : Code .exact 16 :=
  followedByFrames (literalCode (delimit (eDesc program)))

/-- Initialize the native checker frame program at the reserved prefix and rectangle addresses. -/
def prepareCheckerInitial (program : Desc) (width count src dst : ℕ) (m : ℕ → ℕ) : Data 16 :=
  withFrameRegisters (literalInitial src m) (checkerLayout program width count src dst)

/-- The native checker preparation writes the literal signed header and a fully zeroed
checker baseline in each processor word from arbitrary initial memory. -/
theorem prepareCheckerFrames_exec (w : ℕ) (program : Desc) (width count src dst : ℕ)
    (m : ℕ → ℕ) (hw : 0 < width) (h2 : Fits w 2)
    (hsep : src + (delimit (eDesc program)).length ≤ dst) (hf : Fits w (dst + count * width)) :
    ∃ result, ExecWithin w (prepareCheckerFrames program)
      (prepareCheckerInitial program width count src dst m) result
      (3 * (delimit (eDesc program)).length + 1 + (13 * (count * width) + 2)) ∧
      (∀ (p : Fin count) (j : Fin width), result.mem (dst + p.val * width + j.val) =
        ((vertexWord program width [])[j.val]?.getD false).toNat) ∧
      ∀ a, (a < src ∨ src + (delimit (eDesc program)).length ≤ a) →
        (a < dst ∨ dst + count * width ≤ a) → result.mem a = m a := by
  obtain ⟨pre, hp, hi, hpFrame⟩ := literalCode_exec w (delimit (eDesc program)) src m h2
    (hf.of_le (hsep.trans (Nat.le_add_right ..)))
  obtain ⟨result, hrun, hrows, hframe⟩ :=
    frame_exec hp (checkerLayout program width count src dst) hw h2 hsep hf
  refine ⟨result, hrun, ?_, fun a ha hb => (hframe a hb).trans (hpFrame a ha)⟩
  intro p j
  exact (hrows p j).trans (checkerLayout_field program width count src dst pre.mem hi j)

/-- Generate the complete literal private frames from the fixed signed program and size data. -/
def preparePrivateFrames (program : Desc) : Code .exact 40 :=
  followedByFrames (privatePrefixCode program)

/-- Initialize the native private frame program at its reserved prefix and rectangle addresses. -/
def preparePrivateInitial (program : Desc) (width count src dst : ℕ) (m : ℕ → ℕ) : Data 40 :=
  withFrameRegisters (privatePrefixInitial program width src m)
    (privateLayout program width count src dst)

/-- The fixed native private preparation writes the exact padded template of every reserved
processor word. It preserves all memory outside its prefix and rectangle. -/
theorem preparePrivateFrames_exec (w : ℕ) (program : Desc) (width count src dst : ℕ)
    (m : ℕ → ℕ) (hw : 0 < width) (h2 : Fits w 2)
    (hsep : src + (processorSlotPrefix program width).length ≤ dst)
    (hf : Fits w (dst + count * width)) :
    let blank := (processorSlots program width).map (Sum.elim id (fun _ => false))
    ∃ result, ExecWithin w (preparePrivateFrames program)
      (preparePrivateInitial program width count src dst m) result
      ((3 * (delimit (eDesc program)).length + 1 +
        (20 * (headerWidth width + width.sqrt + width / 8) + 30)) + (13 * (count * width) + 2)) ∧
      (∀ (p : Fin count) (j : Fin width), result.mem (dst + p.val * width + j.val) =
        (blank[j.val]?.getD false).toNat) ∧
      ∀ a, (a < src ∨ src + (processorSlotPrefix program width).length ≤ a) →
        (a < dst ∨ dst + count * width ≤ a) → result.mem a = m a := by
  obtain ⟨pre, hp, hi, hpFrame⟩ := privatePrefixCode_exec w program width src m h2
    (hf.of_le (hsep.trans (Nat.le_add_right ..)))
  obtain ⟨result, hrun, hrows, hframe⟩ :=
    frame_exec hp (privateLayout program width count src dst) hw h2 hsep hf
  refine ⟨result, hrun, ?_, fun a ha hb => (hframe a hb).trans (hpFrame a ha)⟩
  intro p j
  exact (hrows p j).trans (privateLayout_field program width count src dst pre.mem hi j)

end Cslib.WordRAM.RegisterTrace.Jobs.PinBaseline
